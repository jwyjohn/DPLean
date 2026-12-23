import DPLean.Allocation.Main
import DPLean.Allocation.SymmetricInequality

/-!
# Allocation to `k` out of `T` steps has the larger curve for each `ε ≤ 0` (remove direction)

One epoch of `T` steps with Gaussian noise `σ > 0`. Compare the allocation of the record to a uniform set of `k` steps, `1 ≤ k < T`, with
Poisson sampling at the same rate `k / T`.

* `poisson_lt_uniform_of_nonpos`: in the remove direction the allocation has the strictly larger curve for each `ε ≤ 0`. For
  `ε = 0` this is the total variation distance.
* `poisson_lt_uniform_add`: so in the add direction the allocation has the strictly larger curve for **each** `ε ≥ 0`.
* `poisson_lt_uniform_near_zero`: in the remove direction this is also true on an interval `[0, ε₀]` with `ε₀ > 0`.
* `uniform_lt_poisson_exists`: at some `ε > 0` the allocation has the strictly smaller curve (remove direction). This `ε` is larger than
  the `ε₀` of the preceding theorem. The theorem says nothing about the other values of `ε`. Che and Xu (arXiv 2609.01944, Theorem 6.2)
  prove the strict order for all sufficiently large `ε`.

Known before. Che and Xu: with `q = k / T`, the strict order in the add direction for `ε ≥ T log (1 / (1 - q))` (Proposition 5.1), and in the remove
direction for small `σ` at a fixed `ε ≥ 0` (Proposition 5.3). For `k = 1`: the order of the Rényi divergences in the add direction for arbitrary
noise (Vats, Zenodo 25511848, Theorem 4.4).
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Gaussian noise with a shift -/

/-- Gaussian noise with the mean `m`. -/
private noncomputable def shiftedNoise (σ : ℝ≥0) (m : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun j => gaussianReal (m j) (σ ^ 2)

/-- For `σ > 0`: the density of `shiftedNoise σ m` with respect to the noise. -/
private noncomputable def shiftDens (σ : ℝ≥0) (m x : ι → ℝ) : ℝ :=
  ∏ j, Real.exp (m j * x j / (σ : ℝ) ^ 2 - m j ^ 2 / (2 * (σ : ℝ) ^ 2))

/-- The mean of the noise if the example takes part in the steps `S`. -/
private def indVec (S : Finset ι) (j : ι) : ℝ := if j ∈ S then 1 else 0

private instance (σ : ℝ≥0) (m : ι → ℝ) : IsProbabilityMeasure (shiftedNoise σ m) := by
  unfold shiftedNoise; infer_instance

private instance (σ : ℝ≥0) : IsProbabilityMeasure (noisePi fun _ : ι => σ) := by
  unfold noisePi; infer_instance

omit [DecidableEq ι] in
private lemma shiftDens_pos (σ : ℝ≥0) (m x : ι → ℝ) : 0 < shiftDens σ m x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

private lemma gaussianReal_density' {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) : gaussianReal m v = (gaussianReal 0 v).withDensity
    fun y => ENNReal.ofReal (Real.exp (m * y / v - m ^ 2 / (2 * v))) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma integrable_gauss_ratio' (v : ℝ≥0) (m : ℝ) :
    Integrable (fun y : ℝ => Real.exp (m * y / v - m ^ 2 / (2 * v))) (gaussianReal 0 v) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (m / v)).mul_const
    (Real.exp (-(m ^ 2 / (2 * v))))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add]; congr 1; ring

omit [DecidableEq ι] in
private lemma integrable_shiftDens (σ : ℝ≥0) (m : ι → ℝ) : Integrable (shiftDens σ m) (noisePi fun _ => σ) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 (σ ^ 2)) fun j => integrable_gauss_ratio' (σ ^ 2) (m j)
  unfold shiftDens noisePi
  simpa using h

omit [DecidableEq ι] in
private lemma shiftedNoise_eq {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ι → ℝ) :
    shiftedNoise σ m = (noisePi fun _ => σ).withDensity fun x => ENNReal.ofReal (shiftDens σ m x) := by
  have hs2 : σ ^ 2 ≠ 0 := by positivity
  refine Measure.pi_eq fun t ht => ?_
  have hi : ∀ j, Integrable (fun x : ℝ => Real.exp (m j * x / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0))))
      ((gaussianReal 0 (σ ^ 2)).restrict (t j)) := fun j => (integrable_gauss_ratio' _ _).restrict
  have hd : ∀ x : ι → ℝ, shiftDens σ m x
      = ∏ j, Real.exp (m j * x j / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0))) := fun x => by simp [shiftDens]
  simp_rw [hd]
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), noisePi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun j x => Real.exp (m j * x / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0)))),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_density' hs2 (m j), withDensity_apply _ (ht j),
    ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ fun x => (Real.exp_pos _).le)]

omit [DecidableEq ι] in
private lemma measurable_shiftDens (σ : ℝ≥0) (m : ι → ℝ) : Measurable (shiftDens σ m) := by
  unfold shiftDens; fun_prop

omit [DecidableEq ι] in
/-- Change of measure. -/
private lemma integral_shiftedNoise {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ x, g x ∂(shiftedNoise σ m) = ∫ x, g x * shiftDens σ m x ∂(noisePi fun _ => σ) := by
  rw [shiftedNoise_eq hσ, integral_withDensity_eq_integral_toReal_smul
    (measurable_shiftDens σ m).ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (shiftDens_pos σ m x).le, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- Translation. -/
private lemma integral_shiftedNoise' (σ : ℝ≥0) (m : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(shiftedNoise σ m) = ∫ x, g (fun j => x j + m j) ∂(noisePi fun _ => σ) := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 (σ ^ 2)) (f := fun j x => x + m j)
    fun j => by fun_prop
  simp only [gaussianReal_map_add_const, zero_add] at h
  have hm : Measurable fun (x : ι → ℝ) j => x j + m j := by fun_prop
  rw [shiftedNoise, ← h, integral_map hm.aemeasurable hg.aestronglyMeasurable]
  rfl

/-! ### The Poisson log likelihood ratio -/

/-- For `σ > 0`: the likelihood ratio of one step, with the mean one against the mean zero. -/
private noncomputable def stepLR (σ : ℝ≥0) (t : ℝ) : ℝ := Real.exp (t / (σ : ℝ) ^ 2 - 1 / (2 * (σ : ℝ) ^ 2))

private lemma stepLR_pos (σ : ℝ≥0) (t : ℝ) : 0 < stepLR σ t := Real.exp_pos _

private lemma continuous_stepLR (σ : ℝ≥0) : Continuous (stepLR σ) := by unfold stepLR; fun_prop

private lemma mix_pos' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (t : ℝ) : 0 < 1 - q + q * stepLR σ t := by
  have := mul_nonneg hq0 (stepLR_pos σ t).le
  linarith

omit [DecidableEq ι] in
private lemma poissonLogLR_eq (q : ℝ) (σ : ℝ≥0) (x : ι → ℝ) :
    poissonLogLR q σ x = ∑ i, Real.log (1 - q + q * stepLR σ (x i)) := rfl

omit [DecidableEq ι] in
private lemma continuous_logLR {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) :
    Continuous (poissonLogLR q σ : (ι → ℝ) → ℝ) := by
  have : (poissonLogLR q σ : (ι → ℝ) → ℝ) = fun x => ∑ i, Real.log (1 - q + q * stepLR σ (x i)) := rfl
  rw [this]
  have := continuous_stepLR σ
  exact continuous_finsetSum _ fun i _ => Continuous.log (by fun_prop) fun x => (mix_pos' hq0 hq1 σ _).ne'

/-- For `σ > 0`: the derivative of `log (1 - q + q * stepLR σ t)` with respect to `t`. -/
private noncomputable def stepD (q : ℝ) (σ : ℝ≥0) (t : ℝ) : ℝ :=
  q / (σ : ℝ) ^ 2 * (stepLR σ t / (1 - q + q * stepLR σ t))

private lemma continuous_stepD {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) : Continuous (stepD q σ) := by
  have := continuous_stepLR σ
  unfold stepD
  exact continuous_const.mul (this.div (by fun_prop) fun x => (mix_pos' hq0 hq1 σ _).ne')

private lemma stepD_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (t : ℝ) : 0 ≤ stepD q σ t := by
  have := mix_pos' hq0 hq1 σ t
  have := stepLR_pos σ t
  unfold stepD; positivity

private lemma stepD_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (t : ℝ) : stepD q σ t ≤ 1 / (σ : ℝ) ^ 2 := by
  have h1 := mix_pos' hq0 hq1 σ t
  have h : q * stepLR σ t / (1 - q + q * stepLR σ t) ≤ 1 := by
    rw [div_le_one h1]; linarith
  calc stepD q σ t = 1 / (σ : ℝ) ^ 2 * (q * stepLR σ t / (1 - q + q * stepLR σ t)) := by unfold stepD; ring
    _ ≤ 1 / (σ : ℝ) ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

private lemma hasDerivAt_logStep {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun t => Real.log (1 - q + q * stepLR σ t)) (stepD q σ t) t := by
  have h1 : HasDerivAt (stepLR σ) (stepLR σ t * (1 / (σ : ℝ) ^ 2)) t :=
    (((hasDerivAt_id t).div_const _).sub_const _).exp
  have h2 := ((h1.const_mul q).const_add (1 - q)).log (mix_pos' hq0 hq1 σ t).ne'
  convert h2 using 1
  unfold stepD; ring

private lemma hasDerivAt_logLR {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (x : ι → ℝ) (i : ι) (s : ℝ) :
    HasDerivAt (fun s => poissonLogLR q σ (fun j => x j + s * (Pi.single i 1 : ι → ℝ) j)) (stepD q σ (x i + s)) s := by
  have h : ∀ j ∈ (univ : Finset ι), HasDerivAt
      (fun s => Real.log (1 - q + q * stepLR σ (x j + s * (Pi.single i 1 : ι → ℝ) j)))
      (stepD q σ (x j + s * (Pi.single i 1 : ι → ℝ) j) * (Pi.single i 1 : ι → ℝ) j) s := by
    intro j _
    have h1 : HasDerivAt (fun s => x j + s * (Pi.single i 1 : ι → ℝ) j) ((Pi.single i 1 : ι → ℝ) j) s := by
      simpa using ((hasDerivAt_id s).mul_const ((Pi.single i 1 : ι → ℝ) j)).const_add (x j)
    exact (hasDerivAt_logStep hq0 hq1 σ _).comp s h1
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-! ### One more step -/

/-- The factor of the weights that comes from the Gaussian shift. -/
private noncomputable def shiftJ (σ : ℝ≥0) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, u ^ s * Real.exp (s * (1 - s) / (2 * (σ : ℝ) ^ 2))

private lemma continuous_shiftJ_integrand (σ : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Continuous fun s : ℝ => u ^ s * Real.exp (s * (1 - s) / (2 * (σ : ℝ) ^ 2)) :=
  (continuous_const.rpow continuous_id fun _ => Or.inl hu.ne').mul (by fun_prop)

private lemma shiftJ_pos (σ : ℝ≥0) {u : ℝ} (hu : 0 < u) : 0 < shiftJ σ u :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_shiftJ_integrand σ hu).intervalIntegrable _ _)
    (fun s _ => mul_pos (Real.rpow_pos_of_pos hu s) (Real.exp_pos _)) zero_lt_one

private lemma shiftJ_mono (σ : ℝ≥0) : MonotoneOn (shiftJ σ) (Set.Ioi 0) := by
  intro u hu v hv huv
  refine intervalIntegral.integral_mono_on zero_le_one ((continuous_shiftJ_integrand σ hu).intervalIntegrable _ _)
    ((continuous_shiftJ_integrand σ hv).intervalIntegrable _ _) fun s hs => ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Set.mem_Ioi.1 hu).le huv hs.1) (Real.exp_pos _).le

omit [Fintype ι] in
private lemma indVec_insert {S : Finset ι} {i : ι} (hi : i ∉ S) :
    indVec (insert i S) = fun j => indVec S j + (Pi.single i 1 : ι → ℝ) j := by
  ext j
  by_cases h : j = i
  · subst h; simp [indVec, hi]
  · simp [indVec, h]

/-- The density for a shift on `S` and a partial shift of the coordinate `i`. -/
private lemma shiftDens_partial {σ : ℝ≥0} (hσ : σ ≠ 0) {S : Finset ι} {i : ι} (hi : i ∉ S) (s : ℝ) (x : ι → ℝ) :
    shiftDens σ (fun j => indVec S j + s * (Pi.single i 1 : ι → ℝ) j) x
      = (∏ l ∈ S, stepLR σ (x l)) * (stepLR σ (x i) ^ s * Real.exp (s * (1 - s) / (2 * (σ : ℝ) ^ 2))) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  rw [shiftDens, ← Finset.prod_subset (Finset.subset_univ (insert i S)), Finset.prod_insert hi, mul_comm]
  · congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [indVec, hj, hji, stepLR]
    · rw [stepLR, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      simp only [indVec, hi, ite_false, Pi.single_eq_same]
      field_simp
      ring
  · intro j _ hj
    rw [Finset.mem_insert, not_or] at hj
    simp [indVec, hj.1, hj.2]

/-- The mean of `H (poissonLogLR)` changes by an integral with the weights of `delMean` if one step is added. -/
private lemma integral_insert_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {H h : ℝ → ℝ}
    (hH : ∀ t, HasDerivAt H (h t) t) (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {B : ℝ} (hB : ∀ t, h t ≤ B)
    {B' : ℝ} (hB' : ∀ t, ‖H t‖ ≤ B') {S : Finset ι} {i : ι} (hi : i ∉ S) :
    Integrable (fun x : ι → ℝ => h (poissonLogLR q σ x) * (stepD q σ (x i) * shiftJ σ (stepLR σ (x i)) *
      ∏ l ∈ S, stepLR σ (x l))) (noisePi fun _ => σ) ∧
    ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec (insert i S)))
        - ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S))
      = ∫ x, h (poissonLogLR q σ x) * (stepD q σ (x i) * shiftJ σ (stepLR σ (x i)) *
          ∏ l ∈ S, stepLR σ (x l)) ∂(noisePi fun _ => σ) := by
  set N := noisePi fun _ : ι => σ with hN
  have hL := continuous_logLR (ι := ι) hq0 hq1 σ
  have hD := continuous_stepD hq0 hq1 σ
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH t).continuousAt
  have hBnn : 0 ≤ B := (h0 0).trans (hB 0)
  -- the partial derivative
  set D : (ι → ℝ) → ℝ := fun x => h (poissonLogLR q σ x) * stepD q σ (x i) with hDdef
  have hDc : Continuous D := (hh.comp hL).mul (hD.comp (continuous_apply i))
  have hD0 : ∀ x, 0 ≤ D x := fun x => mul_nonneg (h0 _) (stepD_nonneg hq0 hq1 σ _)
  have hDB : ∀ x, ‖D x‖ ≤ B * (1 / (σ : ℝ) ^ 2) := fun x => by
    rw [Real.norm_of_nonneg (hD0 x)]
    exact mul_le_mul (hB _) (stepD_le hq0 hq1 σ _) (stepD_nonneg hq0 hq1 σ _) hBnn
  -- the shift at the time `s`
  set m : ℝ → ι → ℝ := fun s j => indVec S j + s * (Pi.single i 1 : ι → ℝ) j with hm
  have hmc : Continuous fun p : ℝ × (ι → ℝ) => fun j => p.2 j + m p.1 j := by simp only [hm]; fun_prop
  -- the fundamental theorem of calculus
  have hftc : ∀ x : ι → ℝ, H (poissonLogLR q σ fun j => x j + indVec (insert i S) j)
      - H (poissonLogLR q σ fun j => x j + indVec S j) = ∫ s in (0 : ℝ)..1, D fun j => x j + m s j := by
    intro x
    have h1 : ∀ s : ℝ, HasDerivAt (fun s => H (poissonLogLR q σ fun j => x j + m s j)) (D fun j => x j + m s j) s := by
      intro s
      have h2 := (hH _).comp s (hasDerivAt_logLR hq0 hq1 σ (fun j => x j + indVec S j) i s)
      convert h2 using 1
      · funext s; simp only [hm, Function.comp, add_assoc]
      · simp only [hDdef, hm, add_assoc, Pi.single_eq_same, mul_one]
    have hc : Continuous fun s : ℝ => D fun j => x j + m s j :=
      hDc.comp (hmc.comp (by fun_prop : Continuous fun s : ℝ => (s, x)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) (hc.intervalIntegrable _ _)]
    simp [hm, indVec_insert hi]
  have hHint : ∀ m' : ι → ℝ, Integrable (fun x : ι → ℝ => H (poissonLogLR q σ fun j => x j + m' j)) N := fun m' =>
    Integrable.of_bound ((hHc.comp (hL.comp (by fun_prop))).aestronglyMeasurable) B' (ae_of_all _ fun x => hB' _)
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := ⟨by simp [Set.uIoc_of_le]⟩
  have hI1 : Integrable (Function.uncurry fun (s : ℝ) (x : ι → ℝ) => D fun j => x j + m s j)
      ((volume.restrict (Set.uIoc 0 1)).prod N) :=
    Integrable.of_bound ((hDc.comp hmc).aestronglyMeasurable) _ (ae_of_all _ fun p => hDB _)
  have hdensc : Continuous fun p : ℝ × (ι → ℝ) => shiftDens σ (m p.1) p.2 := by
    simp only [shiftDens, hm]; fun_prop
  have hI2 : Integrable (Function.uncurry fun (s : ℝ) (x : ι → ℝ) => D x * shiftDens σ (m s) x)
      ((volume.restrict (Set.uIoc 0 1)).prod N) := by
    refine (integrable_prod_iff ?_).2 ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((hDc.comp continuous_snd).mul hdensc).aestronglyMeasurable
    · exact (integrable_shiftDens σ (m s)).bdd_mul hDc.aestronglyMeasurable (ae_of_all _ hDB)
    · refine hI1.integral_prod_left.congr (ae_of_all _ fun s => ?_)
      simp only [Function.uncurry]
      rw [← integral_shiftedNoise' σ (m s) hDc.measurable, integral_shiftedNoise hσ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (hD0 x) (shiftDens_pos σ _ x).le)).symm
  have hinner : ∀ x : ι → ℝ, ∫ s in (0 : ℝ)..1, D x * shiftDens σ (m s) x
      = h (poissonLogLR q σ x) * (stepD q σ (x i) * shiftJ σ (stepLR σ (x i)) * ∏ l ∈ S, stepLR σ (x l)) := by
    intro x
    simp only [hm, shiftDens_partial hσ hi]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← shiftJ]
    simp only [hDdef]; ring
  refine ⟨?_, ?_⟩
  · refine hI2.integral_prod_right.congr (ae_of_all _ fun x => ?_)
    refine Eq.trans ?_ (hinner x)
    rw [intervalIntegral.integral_of_le zero_le_one, Set.uIoc_of_le zero_le_one]
    rfl
  · have hG : Measurable fun x : ι → ℝ => H (poissonLogLR q σ x) := (hHc.comp hL).measurable
    rw [integral_shiftedNoise' σ _ hG, integral_shiftedNoise' σ _ hG, ← integral_sub (hHint _) (hHint _)]
    simp_rw [hftc]
    rw [← intervalIntegral_integral_swap hI1]
    have hcm : ∀ s : ℝ, ∫ x, D (fun j => x j + m s j) ∂N = ∫ x, D x * shiftDens σ (m s) x ∂N := fun s => by
      rw [← integral_shiftedNoise' σ (m s) hDc.measurable, integral_shiftedNoise hσ]
    simp_rw [hcm]
    rw [intervalIntegral_integral_swap hI2]
    exact integral_congr_ae (ae_of_all _ hinner)

/-! ### The mean over the sets of one size -/

/-- The number of steps times the increment of the means, from the sets of size `j` to size `j + 1`, is an integral of `delMean`. -/
private lemma sizeMean_succ_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {H h : ℝ → ℝ}
    (hH : ∀ t, HasDerivAt H (h t) t) (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t) {B : ℝ} (hB : ∀ t, h t ≤ B)
    {B' : ℝ} (hB' : ∀ t, ‖H t‖ ≤ B') {j : ℕ} (hj : j < Fintype.card ι) :
    Integrable (fun x : ι → ℝ => h (poissonLogLR q σ x) *
      delMean (fun i => stepD q σ (x i) * shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j) (noisePi fun _ => σ) ∧
    Fintype.card ι * (sizeMean (fun S : Finset ι => ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S))) (j + 1)
        - sizeMean (fun S : Finset ι => ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S))) j)
      = ∫ x : ι → ℝ, h (poissonLogLR q σ x) *
          delMean (fun i => stepD q σ (x i) * shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j ∂(noisePi fun _ => σ) := by
  set T := Fintype.card ι with hT
  set a : Finset ι → ℝ := fun S => ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S)) with ha
  set F : Finset ι → ι → (ι → ℝ) → ℝ := fun S i x => h (poissonLogLR q σ x) *
    (stepD q σ (x i) * shiftJ σ (stepLR σ (x i)) * ∏ l ∈ S, stepLR σ (x l)) with hF
  have key : ∀ S ∈ powersetCard j (univ : Finset ι), ∀ i ∈ Sᶜ, Integrable (F S i) (noisePi fun _ => σ) ∧
      a (insert i S) - a S = ∫ x, F S i x ∂(noisePi fun _ => σ) := fun S _ i hi =>
    integral_insert_sub hq0 hq1 hσ hH hh h0 hB hB' (mem_compl.1 hi)
  have hC : ((T - 1).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  -- the sum of the weights is `delMean`
  have hsum : ∀ x : ι → ℝ, ∑ S ∈ powersetCard j univ, ∑ i ∈ Sᶜ, F S i x = (T - 1).choose j * (h (poissonLogLR q σ x) *
      delMean (fun i => stepD q σ (x i) * shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j) := by
    intro x
    rw [delMean, mul_left_comm, ← hT, mul_div_cancel₀ _ hC, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := univ) (s' := fun i => (univ.erase i).powersetCard j)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    · intro S i
      simp only [mem_powersetCard, subset_univ, true_and, mem_compl, mem_univ, and_true, Finset.subset_erase]
      tauto
  have hint : Integrable (fun x => ∑ S ∈ powersetCard j univ, ∑ i ∈ Sᶜ, F S i x) (noisePi fun _ => σ) :=
    integrable_finsetSum _ fun S hS => integrable_finsetSum _ fun i hi => (key S hS i hi).1
  refine ⟨?_, ?_⟩
  · refine (hint.const_mul ((T - 1).choose j : ℝ)⁻¹).congr (ae_of_all _ fun x => ?_)
    simp only [hsum x]
    rw [inv_mul_cancel_left₀ hC]
  -- double counting
  have h1 : ∑ S ∈ powersetCard j (univ : Finset ι), ∑ i ∈ Sᶜ, (a (insert i S) - a S)
      = (j + 1) * (T.choose (j + 1) * sizeMean a (j + 1)) - (T - j) * (T.choose j * sizeMean a j) := by
    simp only [Finset.sum_sub_distrib]
    rw [sum_powersetCard_compl_insert j fun S _ => a S, hT, ← sum_powersetCard_eq_sizeMean a (by omega : j + 1 ≤ _),
      ← sum_powersetCard_eq_sizeMean a (by omega : j ≤ _), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.1 hS).2]; push_cast; ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ S), (mem_powersetCard.1 hS).2]
  have h2 : ∑ S ∈ powersetCard j (univ : Finset ι), ∑ i ∈ Sᶜ, (a (insert i S) - a S)
      = (T - 1).choose j * ∫ x : ι → ℝ, h (poissonLogLR q σ x) *
          delMean (fun i => stepD q σ (x i) * shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j ∂(noisePi fun _ => σ) := by
    rw [← integral_const_mul]
    simp_rw [← hsum]
    rw [integral_finsetSum _ fun S hS => integrable_finsetSum _ fun i hi => (key S hS i hi).1]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [integral_finsetSum _ fun i hi => (key S hS i hi).1]
    exact Finset.sum_congr rfl fun i hi => (key S hS i hi).2
  have c1 : (T.choose (j + 1) : ℝ) * (j + 1) = T.choose j * (T - j) := by
    have := Nat.choose_succ_right_eq T j
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast this
  have c2 : (T.choose j : ℝ) * (T - j) = T * (T - 1).choose j := by
    obtain ⟨n, hn⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq n j
    rw [← c1, hn, Nat.add_sub_cancel]
    exact_mod_cast this.symm
  refine mul_left_cancel₀ hC ?_
  rw [← h2, h1]
  linear_combination (-sizeMean a (j + 1)) * c1 + (sizeMean a j - sizeMean a (j + 1)) * c2

/-- **The comparison for functions `H` of the Poisson log likelihood ratio.** The function `H` is bounded, nondecreasing and continuously
differentiable. Its derivative is bounded, and it is zero on `(0, ∞)`. -/
private lemma poisson_smooth_le {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {q : ℝ} (hq : q = (k : ℝ) / Fintype.card ι)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hh : Continuous h) (h0 : ∀ t, 0 ≤ h t)
    {B : ℝ} (hB : ∀ t, h t ≤ B) {B' : ℝ} (hB' : ∀ t, ‖H t‖ ≤ B') (hsupp : ∀ t, 0 < t → h t = 0) :
    ∑ S : Finset ι, poissonSampler (fun _ => q) S * ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S))
      ≤ ∑ S : Finset ι, uniformSampler ι k S * ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S)) := by
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hT0]; exact_mod_cast hk
  have hstep := fun j (hj : j < Fintype.card ι) => sizeMean_succ_sub (ι := ι) hq0.le hq1 hσ hH hh h0 hB hB' hj
  set T := Fintype.card ι with hT
  set a : Finset ι → ℝ := fun S => ∫ x, H (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S)) with ha
  set D : ℕ → (ι → ℝ) → ℝ := fun j x =>
    delMean (fun i => stepD q σ (x i) * shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j with hD
  -- the sum of the increments
  have htel : ∀ n ≤ T, Integrable (fun x : ι → ℝ => h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x) (noisePi fun _ => σ) ∧
      T * (sizeMean a n - sizeMean a 0) = ∫ x, h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x ∂(noisePi fun _ => σ) := by
    intro n hn
    have hi : ∀ j ∈ range n, Integrable (fun x : ι → ℝ => h (poissonLogLR q σ x) * D j x) (noisePi fun _ => σ) :=
      fun j hj => (hstep j ((mem_range.1 hj).trans_le hn)).1
    simp_rw [Finset.mul_sum]
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi, ← Finset.sum_range_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (hstep j ((mem_range.1 hj).trans_le hn)).2
  -- the pointwise inequality
  set b : ℕ → ℝ := fun n => T.choose n * q ^ n * (1 - q) ^ (T - n) with hb
  have hpt : ∀ x : ι → ℝ, ∑ n ∈ range (T + 1), b n * (h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x)
      ≤ h (poissonLogLR q σ x) * ∑ j ∈ range k, D j x := by
    intro x
    rcases (h0 (poissonLogLR q σ x)).eq_or_lt with h1 | h1
    · simp [← h1]
    have hL : poissonLogLR q σ x ≤ 0 := by
      by_contra hcon
      exact h1.ne' (hsupp _ (not_le.1 hcon))
    have hprod : ∏ i, (1 - q + q * stepLR σ (x i)) ≤ 1 := by
      rw [poissonLogLR_eq, ← Real.log_prod fun i _ => (mix_pos' hq0.le hq1 σ _).ne'] at hL
      exact (Real.log_nonpos_iff (Finset.prod_nonneg fun i _ => (mix_pos' hq0.le hq1 σ _).le)).1 hL
    have hσ0 : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (NNReal.coe_ne_zero.2 hσ).symm
    have hw : ∀ i, 0 < stepD q σ (x i) * shiftJ σ (stepLR σ (x i)) := fun i => by
      have := mix_pos' hq0.le hq1 σ (x i)
      have := stepLR_pos σ (x i)
      have := shiftJ_pos σ (stepLR_pos σ (x i))
      unfold stepD; positivity
    have h2 := delMean_le_zero hk1 hk hq (ξ := fun i => stepLR σ (x i)) (fun i => stepLR_pos σ _) hprod
      (shiftJ_mono σ) fun u hu => shiftJ_pos σ hu
    have hscale : ∀ j, D j x = q / (σ : ℝ) ^ 2 * delMean (fun i => stepLR σ (x i) / (1 - q + q * stepLR σ (x i)) *
        shiftJ σ (stepLR σ (x i))) (fun i => stepLR σ (x i)) j := by
      intro j
      simp only [hD, delMean, stepD]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : D k x ≤ D 0 x := by
      rw [hscale, hscale]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 := sum_delMean_le hw (fun i => stepLR_pos σ (x i)) hk1 hk h3 hq
    calc _ = h (poissonLogLR q σ x) * ∑ n ∈ range (T + 1), b n * ∑ j ∈ range n, D j x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 h1.le
  have hint : ∀ n ∈ range (T + 1), Integrable (fun x : ι → ℝ => b n * (h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x))
      (noisePi fun _ => σ) := fun n hn => (htel n (by simpa [Nat.lt_succ_iff] using hn)).1.const_mul _
  have hmain := integral_mono (integrable_finsetSum _ hint) (htel k hk.le).1 hpt
  rw [integral_finsetSum _ hint, ← (htel k hk.le).2] at hmain
  have h5 : ∑ n ∈ range (T + 1), ∫ x, b n * (h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x) ∂(noisePi fun _ => σ)
      = T * (∑ n ∈ range (T + 1), b n * sizeMean a n - sizeMean a 0) := by
    have hb1 : ∑ n ∈ range (T + 1), b n = 1 := by
      have := add_pow q (1 - q) T
      rw [add_sub_cancel, one_pow] at this
      rw [this]
      exact Finset.sum_congr rfl fun n _ => by simp only [hb]; ring
    have : ∀ n ∈ range (T + 1), ∫ x, b n * (h (poissonLogLR q σ x) * ∑ j ∈ range n, D j x) ∂(noisePi fun _ => σ)
        = T * (b n * sizeMean a n) - T * sizeMean a 0 * b n := by
      intro n hn
      rw [integral_const_mul, ← (htel n (by simpa [Nat.lt_succ_iff] using hn)).2]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb1]
    ring
  rw [h5] at hmain
  have h6 := le_of_mul_le_mul_left hmain hT0
  -- the two samplers
  have hU : ∑ S : Finset ι, uniformSampler ι k S * a S = sizeMean a k := by rw [sum_uniformSampler_mul, sizeMean]
  have hP : ∑ S : Finset ι, poissonSampler (fun _ => q) S * a S = ∑ n ∈ range (T + 1), b n * sizeMean a n := by
    rw [← powerset_univ, Finset.sum_powerset, card_univ]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnT : n ≤ Fintype.card ι := by simpa [Nat.lt_succ_iff] using hn
    have h7 : b n * sizeMean a n = q ^ n * (1 - q) ^ (T - n) * (T.choose n * sizeMean a n) := by simp only [hb]; ring
    rw [h7, hT, ← sum_powersetCard_eq_sizeMean a hnT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have h1 : #S = n := (mem_powersetCard.1 hS).2
    simp [poissonSampler, card_compl, h1]
  rw [hU, hP]
  linarith

/-! ### From smooth functions to regions -/

omit [DecidableEq ι] in
private lemma shiftedNoise_eq_map (σ : ℝ≥0) (m : ι → ℝ) :
    shiftedNoise σ m = (noisePi fun _ => σ).map fun x j => x j + m j := by
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 (σ ^ 2)) (f := fun j x => x + m j)
    fun j => by fun_prop
  simp only [gaussianReal_map_add_const, zero_add] at h
  exact h.symm

omit [DecidableEq ι] in
private lemma shiftedNoise_null {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ι → ℝ) {A : Set (ι → ℝ)} :
    shiftedNoise σ m A = 0 ↔ (noisePi fun _ : ι => σ) A = 0 := by
  rw [shiftedNoise_eq hσ]
  refine ⟨fun h => withDensity_absolutelyContinuous' (measurable_shiftDens σ m).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (shiftDens_pos σ m x)).ne') h,
    fun h => withDensity_absolutelyContinuous _ _ h⟩

omit [DecidableEq ι] in
/-- The ratio grows strictly if all coordinates grow. -/
private lemma logLR_strictMono [Nonempty ι] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (x : ι → ℝ) :
    StrictMono fun t : ℝ => poissonLogLR q σ fun j => x j + t := by
  intro s t hst
  have hσ0 : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (NNReal.coe_ne_zero.2 hσ).symm
  simp only [poissonLogLR_eq]
  refine Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
  refine Real.log_lt_log (mix_pos' hq0.le hq1 σ _) ?_
  have : stepLR σ (x i + s) < stepLR σ (x i + t) := by
    unfold stepLR
    gcongr
  gcongr

omit [DecidableEq ι] in
/-- The level sets of the ratio are null: the translates in the direction `(1, …, 1)` are disjoint. -/
private lemma level_null [Nonempty ι] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (c : ℝ) :
    (noisePi fun _ : ι => σ) {x | poissonLogLR q σ x = c} = 0 := by
  by_contra hne
  have hLm := (continuous_logLR (ι := ι) hq0.le hq1 σ).measurable
  have hA : MeasurableSet {x : ι → ℝ | poissonLogLR q σ x = c} := hLm (measurableSet_singleton c)
  set As : ℝ → Set (ι → ℝ) := fun t => (fun x j => x j + t) ⁻¹' {x | poissonLogLR q σ x = c} with hAs
  have hm : ∀ t : ℝ, Measurable fun (x : ι → ℝ) j => x j + t := fun t => by fun_prop
  have hdisj : Pairwise (Function.onFun Disjoint As) := by
    intro s t hst
    refine Set.disjoint_left.2 fun x hs ht => hst ?_
    exact (logLR_strictMono hq0 hq1 hσ x).injective (hs.trans ht.symm)
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := noisePi fun _ : ι => σ) (fun t => hm t hA) hdisj
  have huniv : {t : ℝ | 0 < (noisePi fun _ : ι => σ) (As t)} = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    rw [Set.mem_ofPred_eq, pos_iff_ne_zero]
    have h1 := (shiftedNoise_null hσ (fun _ => t)).not.2 hne
    rwa [shiftedNoise_eq_map, Measure.map_apply (hm t) hA] at h1
  rw [huniv] at hcount
  exact Cardinal.not_countable_real hcount

private lemma samplerLaw_eq_sum (σ : ℝ≥0) (π : Finset ι → ℝ) (A : Set (ι → ℝ)) :
    samplerLaw (1 : Matrix ι ι ℝ) σ π A = ∑ S, ENNReal.ofReal (π S) * shiftedNoise σ (indVec S) A := by
  simp [samplerLaw, Matrix.one_apply, indVec, shiftedNoise]

private lemma samplerLaw_eq_ofReal (σ : ℝ≥0) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (A : Set (ι → ℝ)) :
    samplerLaw (1 : Matrix ι ι ℝ) σ π A = ENNReal.ofReal (∑ S, π S * (shiftedNoise σ (indVec S)).real A) := by
  rw [samplerLaw_eq_sum, ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hπ S) measureReal_nonneg]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_mul (hπ S), ofReal_measureReal]

/-- The derivative of the smooth step is bounded and is zero outside `[0, 1]`. -/
private lemma deriv_smoothTransition :
    Continuous (deriv Real.smoothTransition) ∧ (∀ t, 0 ≤ deriv Real.smoothTransition t) ∧
      (∀ t, 1 < t → deriv Real.smoothTransition t = 0) ∧ ∃ B, ∀ t, deriv Real.smoothTransition t ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have h1 : ∀ t, 1 < t → deriv Real.smoothTransition t = 0 := fun t ht => by
    have : Real.smoothTransition =ᶠ[nhds t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht] with s hs using Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq, deriv_const]
  have h0 : ∀ t, t < 0 → deriv Real.smoothTransition t = 0 := fun t ht => by
    have : Real.smoothTransition =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine ⟨hc, fun t => Real.smoothTransition.monotone.deriv_nonneg, h1, B, fun t => ?_⟩
  rcases lt_or_ge t 0 with h | h
  · rw [h0 t h]; exact hB0
  rcases lt_or_ge 1 t with h' | h'
  · rw [h1 t h']; exact hB0
  exact (le_abs_self _).trans (hB t ⟨h, h'⟩)

/-- The rejection region of the Poisson pair has at least the same mass for the allocation, for each threshold `c ≤ 0` of the
log likelihood ratio. -/
theorem poisson_region_le {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) {c : ℝ} (hc : c ≤ 0) :
    samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι)
        {x | c < poissonLogLR ((k : ℝ) / Fintype.card ι) σ x}
      ≤ samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k) {x | c < poissonLogLR ((k : ℝ) / Fintype.card ι) σ x} := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set q : ℝ := (k : ℝ) / Fintype.card ι with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hT0]; exact_mod_cast hk
  have hL := continuous_logLR (ι := ι) hq0.le hq1 σ
  rw [samplerLaw_eq_ofReal σ (isSampler_poisson (fun _ => hq0.le) fun _ => hq1.le).1,
    samplerLaw_eq_ofReal σ (isSampler_uniform hk.le).1]
  refine ENNReal.ofReal_le_ofReal ?_
  -- replace `c < L` by `c ≤ L`
  have hset : ∀ S : Finset ι, (shiftedNoise σ (indVec S)).real {x | c < poissonLogLR q σ x}
      = (shiftedNoise σ (indVec S)).real {x | c ≤ poissonLogLR q σ x} := by
    intro S
    refine measureReal_congr ?_
    have h0 : ∀ᵐ x ∂(shiftedNoise σ (indVec S)), poissonLogLR q σ x ≠ c :=
      measure_eq_zero_iff_ae_notMem.1 ((shiftedNoise_null hσ (indVec S)).2 (level_null (ι := ι) hq0 hq1 hσ c))
    filter_upwards [h0] with x hx
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
  simp_rw [hset]
  -- the smooth steps
  obtain ⟨hdc, hd0, hd1, B, hB⟩ := deriv_smoothTransition
  set H : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition ((n + 1) * (t - c) + 1) with hH
  have hlim : ∀ S : Finset ι, Filter.Tendsto (fun n => ∫ x, H n (poissonLogLR q σ x) ∂(shiftedNoise σ (indVec S)))
      Filter.atTop (nhds ((shiftedNoise σ (indVec S)).real {x | c ≤ poissonLogLR q σ x})) := by
    intro S
    have hAm : MeasurableSet {x : ι → ℝ | c ≤ poissonLogLR q σ x} := measurableSet_le measurable_const hL.measurable
    rw [← integral_indicator_one hAm]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (Real.smoothTransition.continuous.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · by_cases hx : c ≤ poissonLogLR q σ x
      · rw [Set.indicator_of_mem (by exact hx)]
        refine tendsto_const_nhds.congr fun n => ?_
        refine (Real.smoothTransition.one_of_one_le ?_).symm
        have : 0 ≤ ((n : ℝ) + 1) * (poissonLogLR q σ x - c) := mul_nonneg (by positivity) (sub_nonneg.2 hx)
        linarith
      · rw [Set.indicator_of_notMem (by exact hx)]
        have hpos : 0 < c - poissonLogLR q σ x := sub_pos.2 (not_le.1 hx)
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (c - poissonLogLR q σ x))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
        refine (Real.smoothTransition.zero_of_nonpos ?_).symm
        have h1 : 1 / (c - poissonLogLR q σ x) < (n : ℝ) + 1 := by
          have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [div_lt_iff₀ hpos] at h1
        linarith
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun S _ => (hlim S).const_mul _)
    (tendsto_finsetSum _ fun S _ => (hlim S).const_mul _) fun n => ?_
  refine poisson_smooth_le (B := B * (n + 1)) (B' := 1) hk1 hk hq hσ (H := H n)
    (h := fun t => deriv Real.smoothTransition ((n + 1) * (t - c) + 1) * (n + 1)) (fun t => ?_) (by fun_prop)
    (fun t => mul_nonneg (hd0 _) (by positivity)) (fun t => by gcongr; exact hB _) (fun t => ?_) fun t ht => ?_
  · have h1 : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1) * (t - c) + 1) (n + 1) t := by
      simpa using (((hasDerivAt_id t).sub_const c).const_mul ((n : ℝ) + 1)).add_const 1
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((n + 1) * (t - c) + 1))
        (((n : ℝ) + 1) * (t - c) + 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
    exact h2.comp t h1
  · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have : 0 < ((n : ℝ) + 1) * (t - c) := mul_pos (by positivity) (by linarith)
    simp only [hd1 _ (by linarith : 1 < ((n : ℝ) + 1) * (t - c) + 1), zero_mul]

/-! ### Strictness -/

/-- For `σ > 0` and the weights `π` of a sampler: the density of the output law with respect to the noise. -/
private noncomputable def samplerRatio (σ : ℝ≥0) (π : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S, π S * ∏ l ∈ S, stepLR σ (x l)

private lemma shiftDens_indVec (σ : ℝ≥0) (S : Finset ι) (x : ι → ℝ) :
    shiftDens σ (indVec S) x = ∏ l ∈ S, stepLR σ (x l) := by
  rw [shiftDens, ← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun j hj => by simp [indVec, hj, stepLR]
  · intro j _ hj; simp [indVec, hj]

omit [DecidableEq ι] in
private lemma continuous_samplerRatio (σ : ℝ≥0) (π : Finset ι → ℝ) : Continuous (samplerRatio σ π) := by
  have := continuous_stepLR σ
  unfold samplerRatio; fun_prop

private lemma samplerLaw_density {σ : ℝ≥0} (hσ : σ ≠ 0) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) :
    samplerLaw (1 : Matrix ι ι ℝ) σ π
      = (noisePi fun _ => σ).withDensity fun x => ENNReal.ofReal (samplerRatio σ π x) := by
  ext A hA
  rw [samplerLaw_eq_sum, withDensity_apply _ hA]
  have h1 : ∀ x : ι → ℝ, ENNReal.ofReal (samplerRatio σ π x)
      = ∑ S, ENNReal.ofReal (π S) * ENNReal.ofReal (shiftDens σ (indVec S) x) := fun x => by
    rw [samplerRatio, ENNReal.ofReal_sum_of_nonneg fun S _ =>
      mul_nonneg (hπ S) (Finset.prod_nonneg fun l _ => (stepLR_pos σ _).le)]
    exact Finset.sum_congr rfl fun S _ => by rw [ENNReal.ofReal_mul (hπ S), shiftDens_indVec]
  simp_rw [h1]
  rw [lintegral_finsetSum _ fun S _ => (measurable_shiftDens σ _).ennreal_ofReal.const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [lintegral_const_mul _ (measurable_shiftDens σ _).ennreal_ofReal, shiftedNoise_eq hσ, withDensity_apply _ hA]

private lemma samplerRatio_poisson {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (x : ι → ℝ) :
    samplerRatio σ (poissonSampler fun _ => q) x = Real.exp (poissonLogLR q σ x) := by
  have hexp : Real.exp (poissonLogLR q σ x) = ∏ j, (q * stepLR σ (x j) + (1 - q)) := by
    rw [poissonLogLR_eq, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.exp_log (mix_pos' hq0 hq1 σ _), add_comm]
  rw [hexp, Finset.prod_add, Finset.powerset_univ, samplerRatio]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [poissonSampler, Finset.prod_mul_distrib, ← Finset.compl_eq_univ_sdiff]
  ring

omit [DecidableEq ι] in
private lemma samplerRatio_uniform (σ : ℝ≥0) (k : ℕ) (x : ι → ℝ) :
    samplerRatio σ (uniformSampler ι k) x
      = ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k univ, ∏ l ∈ S, stepLR σ (x l) :=
  sum_uniformSampler_mul k fun S => ∏ l ∈ S, stepLR σ (x l)

/-- A point where the Poisson ratio is above `e^ε` and the ratio of the allocation is below `e^ε`. -/
private lemma exists_ratio_point {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {q : ℝ} (hq : q = (k : ℝ) / Fintype.card ι)
    {ε : ℝ} (hε : k = 1 → ε < 0) :
    ∃ ξ : ι → ℝ, (∀ i, 0 < ξ i) ∧ Real.exp ε < ∏ i, (1 - q + q * ξ i) ∧
      ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k univ, ∏ l ∈ S, ξ l < Real.exp ε := by
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hT0]; exact_mod_cast hk
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rcases hk1.eq_or_lt with h | h
  · -- `k = 1`: all coordinates equal to `t`, a little below `e^ε`
    subst h
    have hε0 := hε rfl
    have he1 : Real.exp ε < 1 := Real.exp_lt_one_iff.2 hε0
    have hT1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hk
    have hbern : Real.exp ε < (1 - q + q * Real.exp ε) ^ Fintype.card ι := by
      have h1 := one_add_mul_self_lt_rpow_one_add (s := q * (Real.exp ε - 1)) (by nlinarith [Real.exp_pos ε])
        (mul_ne_zero hq0.ne' (by linarith)) hT1
      rw [Real.rpow_natCast] at h1
      have h2 : (Fintype.card ι : ℝ) * (q * (Real.exp ε - 1)) = Real.exp ε - 1 := by
        rw [hq]; push_cast; field_simp
      rw [h2] at h1
      calc Real.exp ε = 1 + (Real.exp ε - 1) := by ring
        _ < _ := h1
        _ = _ := by congr 1; ring
    have hcont : Continuous fun t : ℝ => (1 - q + q * t) ^ Fintype.card ι := by fun_prop
    have hev : ∀ᶠ t in nhdsWithin (Real.exp ε) (Set.Iio (Real.exp ε)),
        Real.exp ε < (1 - q + q * t) ^ Fintype.card ι ∧ 0 < t ∧ t < Real.exp ε :=
      ((eventually_nhdsWithin_of_eventually_nhds (hcont.continuousAt.eventually (lt_mem_nhds hbern))).and
        ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (Real.exp_pos ε))).and self_mem_nhdsWithin))
    obtain ⟨t, ht1, ht0, ht2⟩ := hev.exists
    refine ⟨fun _ => t, fun _ => ht0, by simpa using ht1, ?_⟩
    simp only [Finset.prod_const]
    rw [Finset.sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2, pow_one], Finset.sum_const, card_powersetCard,
      card_univ, nsmul_eq_mul, Nat.choose_one_right, inv_mul_cancel_left₀ hT0.ne']
    exact ht2
  · -- `k ≥ 2`: one large coordinate
    obtain ⟨i⟩ := hne
    have hb : 0 < 1 - q := by linarith
    set M : ℝ := Real.exp ε / (1 - q) ^ (Fintype.card ι - 1) / q with hM
    have hM0 : 0 < M := by positivity
    set ξ : ℝ → ι → ℝ := fun δ j => if j = i then M else δ with hξ
    have hξc : ∀ j, Continuous fun δ => ξ δ j := fun j => by
      simp only [hξ]; split_ifs <;> fun_prop
    have hc1 : Continuous fun δ => ∏ j, (1 - q + q * ξ δ j) := by fun_prop
    have hc2 : Continuous fun δ =>
        ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k (univ : Finset ι), ∏ l ∈ S, ξ δ l := by fun_prop
    have h1 : Real.exp ε < ∏ j, (1 - q + q * ξ 0 j) := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
      have : ∏ j ∈ univ.erase i, (1 - q + q * ξ 0 j) = (1 - q) ^ (Fintype.card ι - 1) := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - q) fun j hj => by simp [hξ, (mem_erase.1 hj).1], Finset.prod_const,
          card_erase_of_mem (mem_univ i), card_univ]
      rw [this]
      simp only [hξ, ite_true]
      have h2 : q * M * (1 - q) ^ (Fintype.card ι - 1) = Real.exp ε := by rw [hM]; field_simp
      have h3 := mul_pos hb (pow_pos hb (Fintype.card ι - 1))
      linarith
    have h2 : ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k (univ : Finset ι), ∏ l ∈ S, ξ 0 l < Real.exp ε := by
      rw [Finset.sum_eq_zero, mul_zero]
      · exact Real.exp_pos ε
      · intro S hS
        have hS2 : 1 < #S := by rw [(mem_powersetCard.1 hS).2]; exact h
        obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hS2 i
        exact Finset.prod_eq_zero hj (by simp [hξ, hji])
    have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.exp ε < ∏ j, (1 - q + q * ξ δ j) ∧
        ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k (univ : Finset ι), ∏ l ∈ S, ξ δ l < Real.exp ε ∧ 0 < δ :=
      ((eventually_nhdsWithin_of_eventually_nhds (hc1.continuousAt.eventually (lt_mem_nhds h1))).and
        ((eventually_nhdsWithin_of_eventually_nhds (hc2.continuousAt.eventually (gt_mem_nhds h2))).and self_mem_nhdsWithin))
    obtain ⟨δ, hδ1, hδ2, hδ0⟩ := hev.exists
    refine ⟨ξ δ, fun j => ?_, hδ1, hδ2⟩
    simp only [hξ]; split_ifs <;> assumption

private lemma exists_stepLR_eq {σ : ℝ≥0} (hσ : σ ≠ 0) {u : ℝ} (hu : 0 < u) : ∃ t, stepLR σ t = u := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  refine ⟨(σ : ℝ) ^ 2 * Real.log u + 1 / 2, ?_⟩
  have : ((σ : ℝ) ^ 2 * Real.log u + 1 / 2) / (σ : ℝ) ^ 2 - 1 / (2 * (σ : ℝ) ^ 2) = Real.log u := by
    field_simp; ring
  rw [stepLR, this, Real.exp_log hu]

omit [DecidableEq ι] in
private lemma isOpenPos_noise {σ : ℝ≥0} (hσ : σ ≠ 0) : (noisePi fun _ : ι => σ).IsOpenPosMeasure := by
  have : (gaussianReal 0 (σ ^ 2)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by positivity)).isOpenPosMeasure
  unfold noisePi; infer_instance

private lemma isProbabilityMeasure_samplerLaw (σ : ℝ≥0) {π : Finset ι → ℝ} (hπ : IsSampler π) :
    IsProbabilityMeasure (samplerLaw (1 : Matrix ι ι ℝ) σ π) := by
  constructor
  rw [samplerLaw_eq_ofReal σ hπ.1]
  simp [hπ.2]

/-- **Remove direction, each `ε ≤ 0`.** The allocation has the strictly larger curve. -/
theorem poisson_lt_uniform_of_nonpos {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : ε ≤ 0) :
    hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι)) (noisePi fun _ => σ)
      < hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) (noisePi fun _ => σ) := by
  by_cases h1 : k = 1 ∧ ε = 0
  · obtain ⟨rfl, rfl⟩ := h1
    simpa using tv_poisson_lt (ι := ι) (by omega) hσ
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hreg := poisson_region_le hk1 hk hσ hε
  set q : ℝ := (k : ℝ) / Fintype.card ι with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hT0]; exact_mod_cast hk
  have hL := continuous_logLR (ι := ι) hq0.le hq1 σ
  have hPs := isSampler_poisson (ι := ι) (fun _ => hq0.le) fun _ => hq1.le
  have hUs := isSampler_uniform (ι := ι) hk.le
  have hPp := isProbabilityMeasure_samplerLaw σ hPs
  have hUp := isProbabilityMeasure_samplerLaw σ hUs
  have hPd := samplerLaw_density hσ hPs.1
  have hUd := samplerLaw_density hσ hUs.1
  simp_rw [samplerRatio_poisson hq0.le hq1] at hPd
  set P := samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => q) with hP
  set U := samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k) with hU
  set N := noisePi fun _ : ι => σ with hN
  set A : Set (ι → ℝ) := {x | ε < poissonLogLR q σ x} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hL.measurable
  set β := ENNReal.ofReal (Real.exp ε) with hβ
  -- Neyman-Pearson: `A` is optimal for Poisson sampling
  have key : ∀ {B : Set (ι → ℝ)}, MeasurableSet B → P B + β * N A ≤ β * N B + P A := by
    intro B hB
    have h := neymanPearson_optimal (μ := N) (hL.measurable.exp.ennreal_ofReal) (measurable_const (a := (1 : ℝ≥0∞))) 1 β hB
    have hset : {x : ι → ℝ | β * (fun _ => (1 : ℝ≥0∞)) x < 1 * ENNReal.ofReal (Real.exp (poissonLogLR q σ x))} = A := by
      ext x
      simp only [hβ, hA, Set.mem_ofPred_eq, mul_one, one_mul]
      rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
    rw [hset, ← hPd] at h
    simpa [withDensity_const] using h
  have hβf : β ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : β * N A ≤ P A := by simpa using key MeasurableSet.empty
  have hPle : hockeyStick ε P N ≤ P A - β * N A := by
    refine iSup₂_le fun B hB => ?_
    rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hβf (measure_ne_top N A))]
    calc _ ≤ β * N B + P A := key hB
      _ ≤ β * N B + (P A - β * N A + β * N A) := by gcongr; exact le_tsub_add
      _ = _ := by ring
  -- the open set where the ratio of the allocation is too small
  set V : Set (ι → ℝ) := {x | ε < poissonLogLR q σ x ∧ samplerRatio σ (uniformSampler ι k) x < Real.exp ε} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const hL).inter (isOpen_lt (continuous_samplerRatio σ _) continuous_const)
  have hVA : V ⊆ A := fun x hx => hx.1
  have hVne : V.Nonempty := by
    obtain ⟨ξ, hξ0, hξ1, hξ2⟩ := exists_ratio_point hk1 hk hq (ε := ε) fun h => lt_of_le_of_ne hε fun h' => h1 ⟨h, h'⟩
    choose x hx using fun i => exists_stepLR_eq hσ (hξ0 i)
    refine ⟨x, ?_, ?_⟩
    · rw [← Real.exp_lt_exp, poissonLogLR_eq, Real.exp_sum]
      refine hξ1.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
      rw [Real.exp_log (mix_pos' hq0.le hq1 σ _), hx]
    · rw [samplerRatio_uniform]
      simpa only [hx] using hξ2
  have := isOpenPos_noise (ι := ι) hσ
  have hNV : N V ≠ 0 := (hVo.measure_pos N hVne).ne'
  have hUV : U V < β * N V := by
    have h2 : U V = ∫⁻ x in V, ENNReal.ofReal (samplerRatio σ (uniformSampler ι k) x) ∂N := by
      rw [hUd, withDensity_apply _ hVo.measurableSet]
    rw [h2, ← setLIntegral_const]
    refine setLIntegral_strict_mono hVo.measurableSet hNV measurable_const (h2 ▸ measure_ne_top U V)
      (ae_of_all _ fun x hx => ?_)
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 hx.2
  -- `A \ V` is better than `A` for the allocation
  have hreal : ∀ (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] (B : Set (ι → ℝ)),
      Q B - β * N B = ENNReal.ofReal (Q.real B - Real.exp ε * N.real B) := by
    intro Q _ B
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal, ofReal_measureReal]
  have hUVr : U.real V < Real.exp ε * N.real V := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_measureReal, ofReal_measureReal]
    exact hUV
  have h3 : U.real (A \ V) = U.real A - U.real V := measureReal_sdiff hVA hVo.measurableSet
  have h4 : N.real (A \ V) = N.real A - N.real V := measureReal_sdiff hVA hVo.measurableSet
  have h5 : Real.exp ε * N.real A ≤ U.real A := by
    have := ENNReal.toReal_mono (measure_ne_top U A) (hle.trans hreg)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  calc hockeyStick ε P N ≤ P A - β * N A := hPle
    _ ≤ U A - β * N A := tsub_le_tsub_right hreg _
    _ < U (A \ V) - β * N (A \ V) := by
        rw [hreal, hreal, h3, h4]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ ≤ hockeyStick ε U N :=
        le_iSup₂ (f := fun (B : Set (ι → ℝ)) (_ : MeasurableSet B) => U B - β * N B) _ (hAm.diff hVo.measurableSet)

/-! ### The other statements -/

/-- **Add direction, each `ε ≥ 0`.** The allocation has the strictly larger curve. -/
theorem poisson_lt_uniform_add {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi fun _ => σ) (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι))
      < hockeyStick ε (noisePi fun _ => σ) (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) := by
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have := isProbabilityMeasure_samplerLaw σ (isSampler_poisson (ι := ι) (q := fun _ => (k : ℝ) / Fintype.card ι)
    (fun _ => by positivity) fun _ => ((div_lt_one hT0).2 (by exact_mod_cast hk)).le)
  have := isProbabilityMeasure_samplerLaw σ (isSampler_uniform (ι := ι) hk.le)
  have h := poisson_lt_uniform_of_nonpos hk1 hk hσ (neg_nonpos.2 hε)
  have hf : ∀ (P Q : Measure (ι → ℝ)) [IsProbabilityMeasure P] (ε : ℝ), hockeyStick ε P Q ≠ ∞ := fun P Q _ ε =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one ε)
  rw [← ENNReal.toReal_lt_toReal (hf _ _ _) (hf _ _ _)] at h ⊢
  rw [toReal_hockeyStick_swap, toReal_hockeyStick_swap (P := samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k))]
  gcongr

/-- **Remove direction, near `ε = 0`.** There is an `ε₀ > 0` such that the allocation has the strictly larger curve for each `ε ≤ ε₀`. The
value `ε₀` can depend on `T`, `k` and `σ`. -/
theorem poisson_lt_uniform_near_zero {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀,
      hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι)) (noisePi fun _ => σ)
        < hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) (noisePi fun _ => σ) := by
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have := isProbabilityMeasure_samplerLaw σ (isSampler_poisson (ι := ι) (q := fun _ => (k : ℝ) / Fintype.card ι)
    (fun _ => by positivity) fun _ => ((div_lt_one hT0).2 (by exact_mod_cast hk)).le)
  have := isProbabilityMeasure_samplerLaw σ (isSampler_uniform (ι := ι) hk.le)
  have hnonpos := fun ε (hε : ε ≤ 0) => poisson_lt_uniform_of_nonpos hk1 hk hσ hε
  have h := hnonpos 0 le_rfl
  set P := samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι) with hP
  set R := samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k) with hR
  set N := noisePi fun _ : ι => σ with hN
  have hPf : hockeyStick 0 P N ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one 0)
  have hRf : hockeyStick 0 R N ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hockeyStick_le_one 0)
  set g := (hockeyStick 0 R N).toReal - (hockeyStick 0 P N).toReal with hg
  have hgpos : 0 < g := sub_pos.2 ((ENNReal.toReal_lt_toReal hPf hRf).2 h)
  refine ⟨Real.log (1 + g / 2), Real.log_pos (by linarith), fun ε hε => ?_⟩
  rcases le_total ε 0 with hε0 | hε0
  · exact hnonpos ε hε0
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hexp2 : Real.exp ε - 1 < g := by
    have := (Real.le_log_iff_exp_le (by linarith : 0 < 1 + g / 2)).1 hε
    linarith
  -- the curve of Poisson sampling decreases
  have h1 : hockeyStick ε P N ≤ hockeyStick 0 P N := by
    unfold hockeyStick
    refine iSup₂_mono fun S _ => tsub_le_tsub_left ?_ _
    gcongr
  -- the curve of the allocation decreases slowly
  have h2 : hockeyStick 0 R N ≤ hockeyStick ε R N + ENNReal.ofReal (Real.exp ε - 1) := by
    refine iSup₂_le fun S hS => ?_
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, tsub_le_iff_right]
    calc R S ≤ ENNReal.ofReal (Real.exp ε) * N S + hockeyStick ε R N := apply_le_hockeyStick ε R N hS
      _ = (ENNReal.ofReal (Real.exp ε - 1) * N S + N S) + hockeyStick ε R N := by
          congr 1
          nth_rewrite 1 [show Real.exp ε = (Real.exp ε - 1) + 1 by ring]
          rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp ε - 1) * 1 + N S) + hockeyStick ε R N := by gcongr; exact prob_le_one
      _ = _ := by rw [mul_one]; ring
  refine h1.trans_lt ?_
  by_contra hcon
  have h3 := h2.trans (add_le_add_left (not_lt.1 hcon) _)
  rw [← ENNReal.toReal_le_toReal hRf (ENNReal.add_ne_top.2 ⟨hPf, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hPf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
  linarith

/-- **Remove direction, the opposite order.** At some `ε > 0` the allocation has the strictly smaller curve. The theorem does not give the
order at the other values of `ε`. -/
theorem uniform_lt_poisson_exists {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ ε > 0, hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) (noisePi fun _ => σ)
      < hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => (k : ℝ) / Fintype.card ι)) (noisePi fun _ => σ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hT0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hPs := isSampler_poisson (ι := ι) (q := fun _ => (k : ℝ) / Fintype.card ι)
    (fun _ => by positivity) fun _ => ((div_lt_one hT0).2 (by exact_mod_cast hk)).le
  obtain ⟨ε₀, h0, hlt⟩ := poisson_lt_uniform_near_zero hk1 hk hσ
  -- the integrated curve of the allocation is not larger
  have hint := integrated_curve_le (C := (1 : Matrix ι ι ℝ)) (fun i j => by
    rw [transpose_one, one_mul, one_apply]; split_ifs <;> norm_num) hσ (isSampler_uniform hk.le) hPs
    (uniform_le_poisson hk.le) zero_le_one
  by_contra! hcon
  have hanti : Antitone fun ε => hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) (noisePi fun _ => σ) := by
    intro a b hab
    simp only [hockeyStick]
    gcongr
  have hmeas : Measurable fun t =>
      hockeyStick (Real.log t) (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι k)) (noisePi fun _ => σ) :=
    hanti.measurable.comp Real.measurable_log
  have hexp : (1 : ℝ) < Real.exp ε₀ := Real.one_lt_exp_iff.2 h0
  refine hint.not_gt ?_
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable (integrated_curve_ne_top _ hσ hPs zero_le_one)
    ?_ (s := Set.Ioo 1 (Real.exp ε₀)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hcon _ (Real.log_pos ht)
  · rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 fun t ht => ht.1, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hexp)).ne'
  · refine ae_of_all _ fun t ht => hlt _ ?_
    exact ((Real.log_lt_iff_lt_exp (zero_lt_one.trans ht.1)).2 ht.2).le

end DPLean
