import DPLean.OneDirection.RandomShift

/-!
# The substitution conjecture (end of Section 8 of Lebeda et al.) is false

Source: C. J. Lebeda, M. Regehr, G. Kamath, T. Steinke, *Avoiding Pitfalls for Privacy
Accounting of Subsampled Mechanisms under Composition*, IEEE SaTML 2025, arXiv 2405.20769,
Section 8, last paragraph. The authors conjecture that, for sampling without replacement and
the Gaussian mechanism on data in `[-1, 1]`, the privacy curve of the composed mechanism under
substitution is equal to the curve under the remove relation for each `ε ≥ 0`.

This file refutes it with two steps (`k = 2`). For each noise `σ > 0` and each large `n`, with
batch size `n - 1`, the neighbouring data sets `(0, …, 0, 1)` and `(0, …, 0, -1)` have a larger
divergence than the remove pair, at `ε = 0` and at each small `ε > 0`.

Idea. Write `h = 1 - b / n` for the probability that the record is not in the batch. At
`h = 0` both pairs are `N(1, σ²)²` against `N(-1, σ²)²`. At first order in `h` the remove pair
loses `2 h (Φ(√2/σ) - 1/2)` and the substitution pair loses `4 h (Φ(√2/σ) - Φ(1/(√2 σ)))`.
The second loss is smaller, because `Φ` is strictly concave on `[0, ∞)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- One step of the Gaussian sum mechanism with sampling without replacement: draw a uniform
subset `B` of `Fin n` with `b` elements, and add `N(0, σ²)` to the sum of the records in `B`. -/
noncomputable def worStep {n : ℕ} (b : ℕ) (σ : ℝ≥0) (D : Fin n → ℝ) : Measure ℝ :=
  (n.choose b : ℝ≥0∞)⁻¹ •
    ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b, gaussianReal (∑ i ∈ B, D i) (σ ^ 2)

/-- The remove pair of sampling without replacement (Proposition 9 of the source): the first
measure is `(1 - γ) N(-1, σ²) + γ N(1, σ²)`, the second is `N(-1, σ²)`. -/
noncomputable def worRemoveP (γ : ℝ≥0∞) (σ : ℝ≥0) : Measure ℝ :=
  mix γ (gaussianReal (-1) (σ ^ 2)) (gaussianReal 1 (σ ^ 2))

/-- The data set `(0, …, 0, x)` with `m + 1` records. -/
def lastRecord (m : ℕ) (x : ℝ) : Fin (m + 1) → ℝ := fun i => if i = Fin.last m then x else 0

/-- The subsets of `Fin (m + 1)` with `m` elements are the complements of the singletons. -/
private lemma powersetCard_eq_image (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))).powersetCard m
      = Finset.univ.image fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))ᶜ := by
  ext B
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
    Finset.mem_univ]
  constructor
  · intro hB
    have hc : Bᶜ.card = 1 := by rw [Finset.card_compl, hB, Fintype.card_fin]; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
    exact ⟨i, by rw [← hi, compl_compl]⟩
  · rintro ⟨i, rfl⟩
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega

/-- `1 - m / (m + 1) = 1 / (m + 1)` in `ℝ≥0∞`. -/
private lemma one_sub_div_succ (m : ℕ) :
    (1 : ℝ≥0∞) - (m : ℝ≥0∞) / (m + 1) = ((m : ℝ≥0∞) + 1)⁻¹ := by
  have h0 : (m : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have ht : (m : ℝ≥0∞) + 1 ≠ ⊤ := by finiteness
  refine ENNReal.sub_eq_of_eq_add_rev (by finiteness) ?_
  calc (1 : ℝ≥0∞) = ((m : ℝ≥0∞) + 1) * ((m : ℝ≥0∞) + 1)⁻¹ := (ENNReal.mul_inv_cancel h0 ht).symm
    _ = _ := by rw [add_mul, one_mul, div_eq_mul_inv]

/-- With batch size `m` out of `m + 1` records, the step on `(0, …, 0, x)` is a mixture. -/
theorem worStep_lastRecord (m : ℕ) (σ : ℝ≥0) (x : ℝ) :
    worStep m σ (lastRecord m x) =
      mix ((m : ℝ≥0∞) / (m + 1)) (gaussianReal 0 (σ ^ 2)) (gaussianReal x (σ ^ 2)) := by
  have hinj : Function.Injective fun i : Fin (m + 1) => ({i} : Finset (Fin (m + 1)))ᶜ :=
    fun i j h => Finset.singleton_injective (compl_injective h)
  -- the sum of the records is `x`, except when the last record is not in the batch
  have hsum : ∀ i : Fin (m + 1), ∑ j ∈ ({i} : Finset (Fin (m + 1)))ᶜ, lastRecord m x j
      = if i = Fin.last m then 0 else x := by
    intro i
    simp only [lastRecord, Finset.sum_ite_eq', Finset.mem_compl, Finset.mem_singleton]
    by_cases h : i = Fin.last m
    · simp [h]
    · simp [h, Ne.symm h]
  have hchoose : (m + 1).choose m = m + 1 := by simp
  rw [worStep, powersetCard_eq_image, Finset.sum_image hinj.injOn, hchoose]
  simp only [hsum]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [mix, one_sub_div_succ, smul_add, add_comm, div_eq_mul_inv, mul_comm (m : ℝ≥0∞), mul_smul,
    Nat.cast_smul_eq_nsmul]
  push_cast
  rfl

/-- The square of a measure on the line, as a product of two copies. -/
private lemma hockeyStick_pi_two (ε : ℝ) (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν] :
    hockeyStick ε (Measure.pi fun _ : Fin 2 => μ) (Measure.pi fun _ : Fin 2 => ν)
      = hockeyStick ε (μ.prod μ) (ν.prod ν) := by
  rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℝ),
    (measurePreserving_piFinTwo fun _ : Fin 2 => μ).map_eq,
    (measurePreserving_piFinTwo fun _ : Fin 2 => ν).map_eq]

/-- The half plane `x + y > 0`. -/
private def halfPlane : Set (ℝ × ℝ) := {z | 0 < z.1 + z.2}

private lemma measurableSet_halfPlane : MeasurableSet halfPlane :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The mass of the half plane under a product of two Gaussians. -/
private lemma gaussian_prod_halfPlane {σ : ℝ≥0} (hσ : σ ≠ 0) (m m' : ℝ) :
    ((gaussianReal m (σ ^ 2)).prod (gaussianReal m' (σ ^ 2))).real halfPlane
      = Phi ((m + m') / (√2 * σ)) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hs : (0 : ℝ) < √2 * σ := by positivity
  have h1 : ((gaussianReal m (σ ^ 2)).prod (gaussianReal m' (σ ^ 2))) halfPlane
      = gaussianReal (m + m') (σ ^ 2 + σ ^ 2) (Ioi 0) := by
    rw [← gaussianReal_conv_gaussianReal, Measure.conv,
      Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  have h2 : gaussianReal (m + m') (σ ^ 2 + σ ^ 2)
      = (gaussianReal 0 1).map fun x => (-(√2 * σ)) * x + (m + m') := by
    have hc : (fun x : ℝ => (-(√2 * σ)) * x + (m + m'))
        = (fun x => x + (m + m')) ∘ fun x => (-(√2 * σ)) * x := rfl
    rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      push_cast
      rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
  have h3 : (fun x : ℝ => (-(√2 * σ)) * x + (m + m')) ⁻¹' Ioi 0
      = Iio ((m + m') / (√2 * σ)) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio, lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_def, h1, h2, Measure.map_apply (by fun_prop) measurableSet_Ioi, h3,
    measure_congr Iio_ae_eq_Iic]
  rfl

/-- The integral form of `gaussian_prod_halfPlane`. -/
private lemma integral_pdf_halfPlane {σ : ℝ≥0} (hσ : σ ≠ 0) (m m' : ℝ) :
    ∫ z in halfPlane, gaussianPDFReal m (σ ^ 2) z.1 * gaussianPDFReal m' (σ ^ 2) z.2
      = Phi ((m + m') / (√2 * σ)) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [← gaussian_prod_halfPlane hσ, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), measureReal_def,
    withDensity_apply _ measurableSet_halfPlane, ← Measure.volume_eq_prod,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z =>
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (by fun_prop)]
  simp only [gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-! ### The remove pair -/

/-- The density of `N(m, σ²)`. -/
private noncomputable def dens (σ : ℝ≥0) (m x : ℝ) : ℝ := gaussianPDFReal m (σ ^ 2) x

/-- The density of `P_h² - Q²`, with `P_h = h N(-1) + (1 - h) N(1)` and `Q = N(-1)`. -/
private noncomputable def remF (σ : ℝ≥0) (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (h * dens σ (-1) z.1 + (1 - h) * dens σ 1 z.1) * (h * dens σ (-1) z.2 + (1 - h) * dens σ 1 z.2)
    - dens σ (-1) z.1 * dens σ (-1) z.2

/-- The upper bound for the remove pair: the integral of the positive part. -/
private noncomputable def remG (σ : ℝ≥0) (h : ℝ) : ℝ := ∫ z, max (remF σ h z) 0

private lemma dens_nonneg (σ : ℝ≥0) (m x : ℝ) : 0 ≤ dens σ m x := gaussianPDFReal_nonneg _ _ _

@[fun_prop] private lemma measurable_dens (σ : ℝ≥0) (m : ℝ) : Measurable (dens σ m) :=
  measurable_gaussianPDFReal _ _

private lemma measurable_remF (σ : ℝ≥0) (h : ℝ) : Measurable (remF σ h) := by
  unfold remF; fun_prop

private lemma integrable_dens_mul (σ : ℝ≥0) (m m' : ℝ) :
    Integrable fun z : ℝ × ℝ => dens σ m z.1 * dens σ m' z.2 :=
  (integrable_gaussianPDFReal m (σ ^ 2)).mul_prod (integrable_gaussianPDFReal m' (σ ^ 2))

private lemma integrable_remF (σ : ℝ≥0) (h : ℝ) : Integrable (remF σ h) := by
  have e : remF σ h = fun z => h ^ 2 * (dens σ (-1) z.1 * dens σ (-1) z.2)
      + h * (1 - h) * (dens σ (-1) z.1 * dens σ 1 z.2)
      + h * (1 - h) * (dens σ 1 z.1 * dens σ (-1) z.2)
      + (1 - h) ^ 2 * (dens σ 1 z.1 * dens σ 1 z.2)
      - dens σ (-1) z.1 * dens σ (-1) z.2 := by
    funext z; unfold remF; ring
  rw [e]
  have i := integrable_dens_mul σ
  exact ((((i _ _).const_mul _).add ((i _ _).const_mul _)).add ((i _ _).const_mul _)).add
    ((i _ _).const_mul _) |>.sub (i _ _)

/-- The remove measure has a density. -/
private lemma worRemoveP_eq {σ : ℝ≥0} (hσ : σ ≠ 0) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    worRemoveP (ENNReal.ofReal (1 - h)) σ = volume.withDensity
      fun x => ENNReal.ofReal (h * dens σ (-1) x + (1 - h) * dens σ 1 x) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h1' : 0 ≤ 1 - h := by linarith
  have e : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - h) = ENNReal.ofReal h := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1']; congr 1; ring
  rw [worRemoveP, mix, e, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_smul _ (measurable_gaussianPDF _ _),
    ← withDensity_smul _ (measurable_gaussianPDF _ _),
    ← withDensity_add_left ((measurable_gaussianPDF _ _).const_smul _)]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [ENNReal.ofReal_add (mul_nonneg h0 (dens_nonneg _ _ _)) (mul_nonneg h1' (dens_nonneg _ _ _)),
    ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1']
  rfl

private lemma hockeyStick_remove_le {σ : ℝ≥0} (hσ : σ ≠ 0) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    hockeyStick 0
        (Measure.pi fun _ : Fin 2 => worRemoveP (ENNReal.ofReal (1 - h)) σ)
        (Measure.pi fun _ : Fin 2 => gaussianReal (-1) (σ ^ 2)) ≤ ENNReal.ofReal (remG σ h) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have h1' : 0 ≤ 1 - h := by linarith
  have : IsProbabilityMeasure (worRemoveP (ENNReal.ofReal (1 - h)) σ) :=
    mix_isProbabilityMeasure _ (by rw [ENNReal.ofReal_le_one]; linarith) _ _
  rw [hockeyStick_pi_two, worRemoveP_eq hσ h0 h1, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (by fun_prop) (by fun_prop),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  refine iSup₂_le fun S hS => ?_
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, tsub_le_iff_left, withDensity_apply _ hS,
    withDensity_apply _ hS, remG,
    ofReal_integral_eq_lintegral_ofReal (integrable_remF σ h).pos_part
      (ae_of_all _ fun z => le_max_right _ _)]
  have hm : Measurable fun z => ENNReal.ofReal (max (remF σ h z) 0) :=
    ((measurable_remF σ h).max measurable_const).ennreal_ofReal
  calc _ ≤ ∫⁻ z in S, (gaussianPDF (-1) (σ ^ 2) z.1 * gaussianPDF (-1) (σ ^ 2) z.2
          + ENNReal.ofReal (max (remF σ h z) 0)) := by
        refine lintegral_mono fun z => ?_
        have hn : ∀ x, 0 ≤ h * dens σ (-1) x + (1 - h) * dens σ 1 x := fun x =>
          add_nonneg (mul_nonneg h0 (dens_nonneg _ _ _)) (mul_nonneg h1' (dens_nonneg _ _ _))
        simp only [gaussianPDF]
        rw [← ENNReal.ofReal_mul (hn _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
          ← ENNReal.ofReal_add (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
            (gaussianPDFReal_nonneg _ _ _)) (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := le_max_left (remF σ h z) 0
        unfold remF dens at *
        linarith
    _ = (∫⁻ z in S, gaussianPDF (-1) (σ ^ 2) z.1 * gaussianPDF (-1) (σ ^ 2) z.2)
          + ∫⁻ z in S, ENNReal.ofReal (max (remF σ h z) 0) := lintegral_add_right _ hm
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- The density ratio of the two centres. -/
private lemma dens_one_eq {σ : ℝ≥0} (hσ : σ ≠ 0) (x : ℝ) :
    dens σ 1 x = dens σ (-1) x * Real.exp (2 * x / σ ^ 2) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  unfold dens
  rw [gaussianPDFReal, gaussianPDFReal, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  push_cast
  field_simp
  ring

private lemma dens_pos {σ : ℝ≥0} (hσ : σ ≠ 0) (m x : ℝ) : 0 < dens σ m x :=
  gaussianPDFReal_pos _ _ _ (pow_ne_zero 2 hσ)

private lemma remF_zero_eq {σ : ℝ≥0} (hσ : σ ≠ 0) (z : ℝ × ℝ) :
    remF σ 0 z = dens σ (-1) z.1 * dens σ (-1) z.2
      * (Real.exp (2 / σ ^ 2 * (z.1 + z.2)) - 1) := by
  have e : Real.exp (2 / σ ^ 2 * (z.1 + z.2))
      = Real.exp (2 * z.1 / σ ^ 2) * Real.exp (2 * z.2 / σ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold remF
  rw [dens_one_eq hσ z.1, dens_one_eq hσ z.2, e]
  ring

private lemma ae_add_ne_zero : ∀ᵐ z : ℝ × ℝ, z.1 + z.2 ≠ 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = 0} = {-x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp only [this, Pi.zero_apply, measure_singleton]

/-- The derivative of the density at `h = 0`. -/
private noncomputable def remF' (σ : ℝ≥0) (z : ℝ × ℝ) : ℝ :=
  dens σ (-1) z.1 * dens σ 1 z.2 + dens σ 1 z.1 * dens σ (-1) z.2
    - 2 * (dens σ 1 z.1 * dens σ 1 z.2)

private lemma hasDerivAt_remF (σ : ℝ≥0) (z : ℝ × ℝ) :
    HasDerivAt (fun h => remF σ h z) (remF' σ z) 0 := by
  have h1 : ∀ x, HasDerivAt (fun h : ℝ => h * dens σ (-1) x + (1 - h) * dens σ 1 x)
      (1 * dens σ (-1) x + (0 - 1) * dens σ 1 x) 0 := fun x =>
    ((hasDerivAt_id (0 : ℝ)).mul_const _).add
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const _)
  refine (((h1 z.1).mul (h1 z.2)).sub_const _).congr_deriv ?_
  unfold remF'
  ring

/-- `remG` has the derivative `1 - 2 Φ(√2 / σ)` at `h = 0`: only the change on the half
plane counts, because the density at `h = 0` is not zero almost everywhere. -/
private lemma hasDerivAt_remG {σ : ℝ≥0} (hσ : σ ≠ 0) :
    HasDerivAt (remG σ) (1 - 2 * Phi (2 / (√2 * σ))) 0 := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hc : (0 : ℝ) < 2 / σ ^ 2 := by positivity
  have key := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure (ℝ × ℝ)))
    (F := fun h z => max (remF σ h z) 0) (F' := halfPlane.indicator (remF' σ)) (x₀ := (0 : ℝ))
    (s := Icc (-1) 1)
    (bound := fun z => 4 * ((dens σ (-1) z.1 + dens σ 1 z.1) * (dens σ (-1) z.2 + dens σ 1 z.2)))
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun h =>
      ((measurable_remF σ h).max measurable_const).aestronglyMeasurable)
    (integrable_remF σ 0).pos_part ?_ ?_ ?_ ?_).2
  · refine key.congr_deriv ?_
    rw [integral_indicator measurableSet_halfPlane]
    have i := fun m m' => (integrable_dens_mul σ m m').integrableOn (s := halfPlane)
    have e : ∫ z in halfPlane, remF' σ z
        = (∫ z in halfPlane, dens σ (-1) z.1 * dens σ 1 z.2)
          + (∫ z in halfPlane, dens σ 1 z.1 * dens σ (-1) z.2)
          - 2 * ∫ z in halfPlane, dens σ 1 z.1 * dens σ 1 z.2 := by
      rw [← integral_add (i _ _) (i _ _), ← integral_const_mul]
      exact integral_sub ((i _ _).add (i _ _)) ((i _ _).const_mul _)
    rw [e]
    unfold dens
    rw [integral_pdf_halfPlane hσ, integral_pdf_halfPlane hσ, integral_pdf_halfPlane hσ]
    have h0 : Phi 0 = 1 / 2 := by
      have := Phi_neg 0
      rw [neg_zero] at this; linarith
    norm_num [h0]
  · refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ measurableSet_halfPlane)
    unfold remF'; fun_prop
  · refine ae_of_all _ fun z => LipschitzOnWith.of_dist_le_mul fun h hh h' hh' => ?_
    have a1 := dens_nonneg σ (-1) z.1
    have a2 := dens_nonneg σ 1 z.1
    have a3 := dens_nonneg σ (-1) z.2
    have a4 := dens_nonneg σ 1 z.2
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg (add_nonneg a1 a2) (add_nonneg a3 a4)))]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    unfold remF
    generalize dens σ (-1) z.1 = q1 at *
    generalize dens σ 1 z.1 = p1 at *
    generalize dens σ (-1) z.2 = q2 at *
    generalize dens σ 1 z.2 = p2 at *
    have e : (h * q1 + (1 - h) * p1) * (h * q2 + (1 - h) * p2) - q1 * q2
        - ((h' * q1 + (1 - h') * p1) * (h' * q2 + (1 - h') * p2) - q1 * q2)
        = ((q1 - p1) * p2 + p1 * (q2 - p2) + (h + h') * ((q1 - p1) * (q2 - p2))) * (h - h') := by
      ring
    have b1 : |q1 - p1| ≤ q1 + p1 := abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |q2 - p2| ≤ q2 + p2 := abs_le.2 ⟨by linarith, by linarith⟩
    have b3 : |h + h'| ≤ 2 := abs_le.2 ⟨by linarith [hh.1, hh'.1], by linarith [hh.2, hh'.2]⟩
    rw [e, abs_mul]
    gcongr
    calc _ ≤ |q1 - p1| * p2 + p1 * |q2 - p2| + |h + h'| * (|q1 - p1| * |q2 - p2|) := by
          refine (abs_add_three _ _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg a2, abs_of_nonneg a4]
      _ ≤ (q1 + p1) * (q2 + p2) + (q1 + p1) * (q2 + p2) + 2 * ((q1 + p1) * (q2 + p2)) := by
          gcongr <;> linarith
      _ = _ := by ring
  · have i := integrable_dens_mul σ
    refine (((((i (-1) (-1)).add (i (-1) 1)).add (i 1 (-1))).add (i 1 1)).const_mul 4).congr
      (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]; ring
  · filter_upwards [ae_add_ne_zero] with z hz
    have hd := hasDerivAt_remF σ z
    have hq := mul_pos (dens_pos hσ (-1) z.1) (dens_pos hσ (-1) z.2)
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hneg : remF σ 0 z < 0 := by
        rw [remF_zero_eq hσ]
        refine mul_neg_of_pos_of_neg hq (sub_neg.2 (Real.exp_lt_one_iff.2 ?_))
        exact mul_neg_of_pos_of_neg hc hlt
      rw [indicator_of_notMem (by simpa [halfPlane] using hlt.le)]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hneg)] with h hh
      exact max_eq_right hh.le
    · have hpos : 0 < remF σ 0 z := by
        rw [remF_zero_eq hσ]
        exact mul_pos hq (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hc hgt)))
      rw [indicator_of_mem (by simpa [halfPlane] using hgt)]
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hpos)] with h hh
      exact max_eq_left hh.le

/-- The value of `remG` at `h = 0`. -/
private lemma remG_zero {σ : ℝ≥0} (hσ : σ ≠ 0) : remG σ 0 = 2 * Phi (2 / (√2 * σ)) - 1 := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hc : (0 : ℝ) < 2 / σ ^ 2 := by positivity
  have e : (fun z => max (remF σ 0 z) 0) = halfPlane.indicator fun z =>
      dens σ 1 z.1 * dens σ 1 z.2 - dens σ (-1) z.1 * dens σ (-1) z.2 := by
    funext z
    have hq := mul_pos (dens_pos hσ (-1) z.1) (dens_pos hσ (-1) z.2)
    by_cases hz : z ∈ halfPlane
    · rw [indicator_of_mem hz, max_eq_left]
      · unfold remF; ring
      · rw [remF_zero_eq hσ]
        exact mul_nonneg hq.le (sub_nonneg.2 (Real.one_le_exp (mul_pos hc hz).le))
    · rw [indicator_of_notMem hz, max_eq_right]
      rw [remF_zero_eq hσ]
      refine mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.2 (Real.exp_le_one_iff.2 ?_))
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hz)
  have i := fun m m' => (integrable_dens_mul σ m m').integrableOn (s := halfPlane)
  rw [remG, e, integral_indicator measurableSet_halfPlane, integral_sub (i _ _) (i _ _)]
  unfold dens
  rw [integral_pdf_halfPlane hσ, integral_pdf_halfPlane hσ]
  have h2 : ((-1 : ℝ) + -1) / (√2 * σ) = -(2 / (√2 * σ)) := by ring
  rw [h2, Phi_neg]
  norm_num
  ring

/-! ### The substitution pair -/

/-- The half-plane mass of the square of a mixture `h N(0) + (1 - h) N(x)`. -/
private lemma mix_prod_halfPlane {σ : ℝ≥0} (hσ : σ ≠ 0) (x : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ((mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal x (σ ^ 2))).prod
      (mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal x (σ ^ 2)))) halfPlane
      = ENNReal.ofReal (h ^ 2 * Phi 0 + 2 * h * (1 - h) * Phi (x / (√2 * σ))
          + (1 - h) ^ 2 * Phi (2 * x / (√2 * σ))) := by
  have h1' : 0 ≤ 1 - h := by linarith
  have e : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - h) = ENNReal.ofReal h := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1']; congr 1; ring
  have g : ∀ m m' : ℝ, ((gaussianReal m (σ ^ 2)).prod (gaussianReal m' (σ ^ 2))) halfPlane
      = ENNReal.ofReal (Phi ((m + m') / (√2 * σ))) := fun m m' => by
    rw [← gaussian_prod_halfPlane hσ, ofReal_measureReal]
  have p := fun x => (Phi_pos x).le
  rw [mix, e, Measure.prod_add, Measure.add_prod, Measure.add_prod]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, g]
  have q := fun (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    show ENNReal.ofReal a * (ENNReal.ofReal b * ENNReal.ofReal (Phi x))
      = ENNReal.ofReal (a * (b * Phi x)) by
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have n := fun (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) => mul_nonneg ha (mul_nonneg hb (p x))
  rw [q _ _ _ h0 h0, q _ _ _ h0 h1', q _ _ _ h1' h0, q _ _ _ h1' h1',
    ← ENNReal.ofReal_add (n _ _ _ h0 h0) (n _ _ _ h0 h1'),
    ← ENNReal.ofReal_add (n _ _ _ h1' h0) (n _ _ _ h1' h1'),
    ← ENNReal.ofReal_add (add_nonneg (n _ _ _ h0 h0) (n _ _ _ h0 h1'))
      (add_nonneg (n _ _ _ h1' h0) (n _ _ _ h1' h1'))]
  congr 1
  rw [add_zero, zero_add, zero_div, add_zero, ← two_mul]
  ring

/-- The lower bound for the substitution pair: the excess mass of the half plane. -/
private noncomputable def subG (σ : ℝ≥0) (h : ℝ) : ℝ :=
  2 * h * (1 - h) * (2 * Phi (1 / (√2 * σ)) - 1) + (1 - h) ^ 2 * (2 * Phi (2 / (√2 * σ)) - 1)

private lemma le_hockeyStick_substitution {σ : ℝ≥0} (hσ : σ ≠ 0) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) :
    ENNReal.ofReal (subG σ h) ≤ hockeyStick 0
        (Measure.pi fun _ : Fin 2 =>
          mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)))
        (Measure.pi fun _ : Fin 2 =>
          mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal (-1) (σ ^ 2))) := by
  have h1' : 0 ≤ 1 - h := by linarith
  have hq : ENNReal.ofReal (1 - h) ≤ 1 := by rw [ENNReal.ofReal_le_one]; linarith
  have i1 := mix_isProbabilityMeasure _ hq (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2))
  have i2 := mix_isProbabilityMeasure _ hq (gaussianReal 0 (σ ^ 2)) (gaussianReal (-1) (σ ^ 2))
  rw [hockeyStick_pi_two]
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le halfPlane measurableSet_halfPlane le_rfl)
  have p := fun x => (Phi_pos x).le
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, mix_prod_halfPlane hσ 1 h0 h1,
    mix_prod_halfPlane hσ (-1) h0 h1, ← ENNReal.ofReal_sub]
  · have e1 : (-1 : ℝ) / (√2 * σ) = -(1 / (√2 * σ)) := by ring
    have e2 : 2 * (-1 : ℝ) / (√2 * σ) = -(2 / (√2 * σ)) := by ring
    rw [e1, e2, Phi_neg, Phi_neg, mul_one, subG]
    congr 1
    ring
  · exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (p _))
      (mul_nonneg (mul_nonneg (by linarith) h1') (p _))) (mul_nonneg (sq_nonneg _) (p _))

private lemma hasDerivAt_subG (σ : ℝ≥0) :
    HasDerivAt (subG σ)
      (2 * (2 * Phi (1 / (√2 * σ)) - 1) - 2 * (2 * Phi (2 / (√2 * σ)) - 1)) 0 := by
  have a := hasDerivAt_id (0 : ℝ)
  have b := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub a
  refine ((((a.const_mul 2).mul b).mul_const (2 * Phi (1 / (√2 * σ)) - 1)).add
    ((b.pow 2).mul_const (2 * Phi (2 / (√2 * σ)) - 1))).congr_deriv ?_
  simp
  ring

/-- `Φ` is strictly concave on `[0, ∞)`: here at the points `0`, `b`, `2 b`. -/
private lemma Phi_two_mul_lt {b : ℝ} (hb : 0 < b) : 2 * Phi (2 * b) + 1 < 4 * Phi b := by
  have hP0 : Phi 0 = 1 / 2 := by
    have := Phi_neg 0
    rw [neg_zero] at this; linarith
  -- the mean value theorem on `[0, b]` and on `[b, 2 b]`
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope Phi phi hb continuous_Phi.continuousOn
    fun y _ => hasDerivAt_Phi y
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope Phi phi (by linarith : b < 2 * b)
    continuous_Phi.continuousOn fun y _ => hasDerivAt_Phi y
  have hlt : phi y < phi x := by
    rw [phi_eq, phi_eq]
    have hxy : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ (hx.2.trans hy.1) hx.1.le two_ne_zero
    gcongr
  rw [hx', hy', sub_zero, show 2 * b - b = b by ring, div_lt_div_iff_of_pos_right hb] at hlt
  linarith

/-- **The substitution pair beats the remove pair** at `ε = 0`, for each `σ > 0`, if the
probability `h` of a miss is small and positive. -/
theorem substitution_beats_remove {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      hockeyStick 0
          (Measure.pi fun _ : Fin 2 => worRemoveP (ENNReal.ofReal (1 - h)) σ)
          (Measure.pi fun _ : Fin 2 => gaussianReal (-1) (σ ^ 2))
        < hockeyStick 0
          (Measure.pi fun _ : Fin 2 =>
            mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)))
          (Measure.pi fun _ : Fin 2 =>
            mix (ENNReal.ofReal (1 - h)) (gaussianReal 0 (σ ^ 2)) (gaussianReal (-1) (σ ^ 2))) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hb : (0 : ℝ) < 1 / (√2 * σ) := by positivity
  have h2b : (2 : ℝ) / (√2 * σ) = 2 * (1 / (√2 * σ)) := by ring
  -- `subG - remG` is `0` at `h = 0` and has a positive derivative there
  have hd := (hasDerivAt_subG σ).sub (hasDerivAt_remG hσ)
  have hpos : 0 < 2 * (2 * Phi (1 / (√2 * σ)) - 1) - 2 * (2 * Phi (2 / (√2 * σ)) - 1)
      - (1 - 2 * Phi (2 / (√2 * σ))) := by
    have := Phi_two_mul_lt hb
    rw [h2b]; linarith
  have hzero : (subG σ - remG σ) 0 = 0 := by
    rw [Pi.sub_apply, remG_zero hσ, subG]; ring
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) => hx.ne') |>.eventually (lt_mem_nhds hpos)
  filter_upwards [hev, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh hI
  have hlt : remG σ h < subG σ h := by
    rw [slope_def_field, hzero, sub_zero, sub_zero, Pi.sub_apply] at hh
    have := (div_pos_iff_of_pos_right hI.1).1 hh
    linarith
  have hnn : 0 ≤ remG σ h := integral_nonneg fun z => le_max_right _ _
  exact (hockeyStick_remove_le hσ hI.1.le hI.2.le).trans_lt
    (((ENNReal.ofReal_lt_ofReal_iff (hnn.trans_lt hlt)).2 hlt).trans_le
      (le_hockeyStick_substitution hσ hI.1.le hI.2.le))

/-- The hockey-stick divergence is antitone in `ε`. -/
private lemma hockeyStick_le_zero {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (P Q : Measure Ω) : hockeyStick ε P Q ≤ hockeyStick 0 P Q :=
  iSup₂_mono fun S _ => by gcongr

/-- **The conjecture is false.** For each `σ > 0` and each large `m` (data sets with `m + 1`
records, batch size `m`), there is `ε₀ > 0` such that for each `ε ∈ [0, ε₀)` two steps on the
neighbouring data sets `(0, …, 0, 1)` and `(0, …, 0, -1)` have a hockey-stick divergence that is
larger than the remove curve. -/
theorem substitution_conjecture_false {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      hockeyStick ε
          (Measure.pi fun _ : Fin 2 => worRemoveP ((m : ℝ≥0∞) / (m + 1)) σ)
          (Measure.pi fun _ : Fin 2 => gaussianReal (-1) (σ ^ 2))
        < hockeyStick ε
          (Measure.pi fun _ : Fin 2 => worStep m σ (lastRecord m 1))
          (Measure.pi fun _ : Fin 2 => worStep m σ (lastRecord m (-1))) := by
  -- the probability of a miss is `h = 1 / (m + 1)`
  have ht : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun m => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  filter_upwards [ht.eventually (substitution_beats_remove hσ)] with m hm
  have hq : ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) = (m : ℝ≥0∞) / (m + 1) := by
    have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have e : 1 - 1 / ((m : ℝ) + 1) = m / (m + 1) := by field_simp; ring
    rw [e, ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hq, ← worStep_lastRecord, ← worStep_lastRecord] at hm
  set P := Measure.pi fun _ : Fin 2 => worStep m σ (lastRecord m 1)
  set Q := Measure.pi fun _ : Fin 2 => worStep m σ (lastRecord m (-1)) with hQ
  have hle : (m : ℝ≥0∞) / (m + 1) ≤ 1 := by
    rw [← hq, ENNReal.ofReal_le_one]
    have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have : IsProbabilityMeasure (worStep m σ (lastRecord m (-1))) := by
    rw [worStep_lastRecord]; exact mix_isProbabilityMeasure _ hle _ _
  -- one event `S` shows the gap at `ε = 0`, and its excess mass is continuous in `ε`
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 hm
  obtain ⟨hSm, hS⟩ := lt_iSup_iff.1 hS
  have hcont : Tendsto (fun ε : ℝ => P S - ENNReal.ofReal (Real.exp ε) * Q S) (𝓝 0)
      (𝓝 (P S - ENNReal.ofReal (Real.exp 0) * Q S)) := by
    refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inr (by finiteness))
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr (by finiteness))
    exact ENNReal.tendsto_ofReal (Real.continuous_exp.tendsto 0)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hS))
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  have h2 := hball (show dist ε 0 < ε₀ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0])
  exact (hockeyStick_le_zero h0 _ _).trans_lt
    (h2.trans_le (le_iSup₂_of_le (f := fun S (_ : MeasurableSet S) =>
      P S - ENNReal.ofReal (Real.exp ε) * Q S) S hSm le_rfl))

end DPLean
