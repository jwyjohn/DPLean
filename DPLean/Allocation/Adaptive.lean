import DPLean.Allocation.Patient
import DPLean.OneDirection.Kahane
import DPLean.OneDirection.GroupStep
import DPLean.OneDirection.Dominate
import DPLean.OneDirection.PatientSGD
import DPLean.Nested.TwoMixture

/-!
# Adaptive DP-SGD with random allocation, at the patient level

A patient (or another protected group) owns the records `R`. The training has the epochs `κ` and in each epoch the slots `ι`. In
each epoch each record is allocated to a uniform set of `k` slots, independently of the other records (`k = 1`: balls-in-bins).
The run has `T` steps, and step `t` uses the slot `e t`. The order `e` can use a slot again, and it can omit slots.

The gradients are vectors in a finite dimensional real inner product space `E`. The gradients of the patient have norm at most
`C`. All gradients can depend measurably on all outputs before and on a finite outside state. This state is independent of the
allocation of the patient.

* `adaptive_mixture_le`: the reduction to scalar means. The two curves of an adaptive Gaussian mechanism whose means depend on a
  hidden scenario `j` are at most the curves for the scalar means `c t j`, if `‖m t h j‖ ≤ c t j`. **This is known**: Lemma 4.5 of
  Choquette-Choo, Ganesh, Steinke and Thakurta, *Privacy Amplification for Matrix Mechanisms* (arXiv 2310.15526). The proof here
  uses Kahane's inequality, step by step from the last step to the first one.
* `patient_allocation_adaptive`: the combination with the comparison theorem for random allocation. The bound for the two-sided
  privacy curve of the patient is the scaled integral of `patient_allocation_symIndist`, for scalar means. The Poisson rate is
  `k / #ι`, where `#ι` is the number of slots in one epoch.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One step: the mean `f h` plus Gaussian noise. The mean depends on the history `h`. -/
noncomputable def meanKernel {X : Type*} [MeasurableSpace X] (σ : ℝ≥0) (f : X → E) (hf : Measurable f) : Kernel X E where
  toFun h := (stdGaussian E).map fun z => f h + (σ : ℝ) • z
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm : Measurable fun p : X × E => f p.1 + (σ : ℝ) • p.2 := by fun_prop
    have h1 : ∀ h, (stdGaussian E).map (fun z => f h + (σ : ℝ) • z) s = stdGaussian E (Prod.mk h ⁻¹' ((fun p : X × E => f p.1 + (σ : ℝ) • p.2) ⁻¹' s)) :=
      fun h => Measure.map_apply (by fun_prop) hs
    simp only [h1]
    exact measurable_measure_prodMk_left (hm hs)

/-- The transcript of `T` adaptive steps with the means `f t`. -/
noncomputable def meanRun (σ : ℝ≥0) (f : ∀ t : ℕ, (Fin t → E) → E) (hf : ∀ t, Measurable (f t)) (T : ℕ) : Measure (Fin T → E) :=
  adaptiveRun (fun t => meanKernel σ (f t) (hf t)) T

/-! ### The likelihood ratio of an adaptive run -/

section Reduction

/-- The density of the standard Gaussian moved by `v`. -/
private noncomputable def expV (v x : E) : ℝ := Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma expV_pos (v x : E) : 0 < expV v x := Real.exp_pos _

private lemma measurable_expV_uncurry : Measurable fun p : E × E => expV p.1 p.2 := by
  unfold expV; fun_prop

private lemma measurable_expV (v : E) : Measurable (expV v) := by
  unfold expV; fun_prop

/-- **Cameron–Martin** for the standard Gaussian (the same proof as in `DPLean.OneDirection.Kahane`). -/
private lemma stdGaussian_map_add (v : E) :
    (stdGaussian E).map (fun x => v + x)
      = (stdGaussian E).withDensity fun x => ENNReal.ofReal (expV v x) := by
  set b := stdOrthonormalBasis ℝ E
  set w : Fin (Module.finrank ℝ E) → ℝ := fun i => ⟪b i, v⟫ with hw
  set T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i with hT
  have hTm : Measurable T := by fun_prop
  have hstd : stdGaussian E = (stdPi _).map T := rfl
  have hv : v = ∑ i, w i • b i := (b.sum_repr' v).symm
  have hshift : (stdPi (Fin (Module.finrank ℝ E))).map (fun x => w + x)
      = (stdPi _).withDensity fun x => ENNReal.ofReal (Real.exp (expo w x)) := by
    rw [← pi_gaussian_eq_withDensity]
    have h := Measure.pi_map_pi (μ := fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)
      (f := fun i y => w i + y) fun i => (measurable_const_add (w i)).aemeasurable
    simp_rw [gaussianReal_map_const_add, zero_add] at h
    exact h
  have hexpo : ∀ x, Real.exp (expo w x) = expV v (T x) := by
    intro x
    have h1 : ⟪v, T x⟫ = ∑ i, w i * x i := by
      rw [hT]; simp only [inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => by rw [hw, real_inner_comm, mul_comm]
    have h2 : ‖v‖ ^ 2 = ∑ i, w i ^ 2 := (b.sum_sq_inner_right v).symm
    rw [expV, h1, h2, expo, Finset.sum_sub_distrib, Finset.sum_div]
  have hcomp : (fun x => v + x) ∘ T = T ∘ fun x => w + x := by
    funext x
    simp only [Function.comp_apply, hT, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hv]
  rw [hstd, Measure.map_map (by fun_prop) hTm, hcomp,
    ← Measure.map_map hTm (by fun_prop), hshift]
  ext S hS
  rw [Measure.map_apply hTm hS, withDensity_apply _ (hTm hS), withDensity_apply _ hS,
    setLIntegral_map hS (measurable_expV v).ennreal_ofReal hTm]
  simp_rw [hexpo]

/-- A translation of the noise under the integral. -/
private lemma lintegral_stdGaussian_add (v : E) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (v + z) ∂(stdGaussian E) = ∫⁻ z, ENNReal.ofReal (expV v z) * F z ∂(stdGaussian E) := by
  rw [← lintegral_map (g := fun z => v + z) hF (by fun_prop), stdGaussian_map_add,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expV v).ennreal_ofReal hF]
  rfl

instance isMarkovKernel_meanKernel {X : Type*} [MeasurableSpace X] (σ : ℝ≥0) (f : X → E) (hf : Measurable f) :
    IsMarkovKernel (meanKernel σ f hf) :=
  ⟨fun h => (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance⟩

instance isProbabilityMeasure_meanRun (σ : ℝ≥0) (f : ∀ t : ℕ, (Fin t → E) → E) (hf : ∀ t, Measurable (f t)) (T : ℕ) :
    IsProbabilityMeasure (meanRun σ f hf T) := adaptiveRun_isProbabilityMeasure _ T

/-- Condition on the history of the last step. -/
private lemma lintegral_meanRun_succ (σ : ℝ≥0) {f : ∀ t : ℕ, (Fin t → E) → E} (hf : ∀ t, Measurable (f t)) (T : ℕ)
    {F : (Fin (T + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun σ f hf (T + 1))
      = ∫⁻ h, ∫⁻ z, F (Fin.snoc (α := fun _ => E) h (f T h + (σ : ℝ) • z)) ∂(stdGaussian E) ∂(meanRun σ f hf T) := by
  have hm : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 p.2) := hF.comp measurable_snoc
  rw [meanRun, adaptiveRun, lintegral_map hF measurable_snoc, Measure.lintegral_compProd hm]
  refine lintegral_congr fun h => ?_
  change ∫⁻ y, _ ∂((stdGaussian E).map fun z => f T h + (σ : ℝ) • z) = _
  exact lintegral_map (f := fun y => F (Fin.snoc (α := fun _ => E) h y)) (hm.comp measurable_prodMk_left) (by fun_prop)

/-- The likelihood ratio of the run with the means `b + m` to the run with the means `b`. -/
private noncomputable def runLR (σ : ℝ≥0) (b m : ∀ t : ℕ, (Fin t → E) → E) : ∀ T : ℕ, (Fin T → E) → ℝ
  | 0, _ => 1
  | T + 1, y => runLR σ b m T (fun i => y i.castSucc) *
      expV ((σ : ℝ)⁻¹ • m T fun i => y i.castSucc) ((σ : ℝ)⁻¹ • (y (Fin.last T) - b T fun i => y i.castSucc))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma runLR_snoc {σ : ℝ≥0} (hσ : σ ≠ 0) (b m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (h : Fin T → E) (z : E) :
    runLR σ b m (T + 1) (Fin.snoc (α := fun _ => E) h (b T h + (σ : ℝ) • z)) = runLR σ b m T h * expV ((σ : ℝ)⁻¹ • m T h) z := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  simp only [runLR, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_left, inv_smul_smul₀ hσ']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma runLR_pos (σ : ℝ≥0) (b m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (y : Fin T → E) : 0 < runLR σ b m T y := by
  induction T with
  | zero => exact one_pos
  | succ T ih => exact mul_pos (ih _) (expV_pos _ _)

private lemma measurable_runLR (σ : ℝ≥0) {b m : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t))
    (hm : ∀ t, Measurable (m t)) (T : ℕ) : Measurable (runLR σ b m T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have h1 : Measurable fun (y : Fin (T + 1) → E) (i : Fin T) => y i.castSucc := by fun_prop
    have h2 := (hm T).comp h1
    have h3 := (hb T).comp h1
    refine (ih.comp h1).mul (measurable_expV_uncurry.comp ((h2.const_smul (σ : ℝ)⁻¹).prodMk ?_))
    exact ((measurable_pi_apply _).sub h3).const_smul (σ : ℝ)⁻¹

/-- The change of the means under the integral. -/
private lemma lintegral_meanRun_add {σ : ℝ≥0} (hσ : σ ≠ 0) {b m : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t))
    (hm : ∀ t, Measurable (m t)) (T : ℕ) {F : (Fin T → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun σ (fun t h => b t h + m t h) (fun t => (hb t).add (hm t)) T)
      = ∫⁻ y, ENNReal.ofReal (runLR σ b m T y) * F y ∂(meanRun σ b hb T) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  induction T with
  | zero => simp [runLR, meanRun, adaptiveRun]
  | succ T ih =>
    have hF' : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 (b T p.1 + (σ : ℝ) • p.2)) := by
      refine hF.comp (measurable_snoc.comp (measurable_fst.prodMk ?_))
      exact ((hb T).comp measurable_fst).add (measurable_snd.const_smul _)
    have hF'' : Measurable fun p : (Fin T → E) × E =>
        F (Fin.snoc (α := fun _ => E) p.1 (b T p.1 + m T p.1 + (σ : ℝ) • p.2)) := by
      refine hF.comp (measurable_snoc.comp (measurable_fst.prodMk ?_))
      exact (((hb T).comp measurable_fst).add ((hm T).comp measurable_fst)).add (measurable_snd.const_smul _)
    have hR : Measurable fun y => ENNReal.ofReal (runLR σ b m (T + 1) y) * F y := (measurable_runLR σ hb hm _).ennreal_ofReal.mul hF
    rw [lintegral_meanRun_succ σ _ T hF, ih hF''.lintegral_prod_right', lintegral_meanRun_succ σ hb T hR]
    refine lintegral_congr fun h => ?_
    simp only [runLR_snoc hσ]
    have h1 := lintegral_stdGaussian_add ((σ : ℝ)⁻¹ • m T h)
      (F := fun z => F (Fin.snoc (α := fun _ => E) h (b T h + (σ : ℝ) • z))) (hF'.comp measurable_prodMk_left)
    simp only [smul_add, smul_inv_smul₀ hσ', ← add_assoc] at h1
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (runLR_pos _ _ _ _ _).le, mul_assoc]

/-- The density of a mixture of runs. -/
private lemma mixture_eq_withDensity {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) :
    ∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T
      = (meanRun σ b hb T).withDensity fun y => ENNReal.ofReal (∑ j, p j * runLR σ b (m j) T y) := by
  ext S hS
  have h0 : ∀ j y, 0 ≤ p j * runLR σ b (m j) T y := fun j y => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le
  have hmeas := fun j => measurable_runLR σ hb (hm j) T
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ hS]
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j _]
  rw [lintegral_finsetSum _ fun j _ => ((hmeas j).const_mul _).ennreal_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ENNReal.ofReal_mul (hp j)]
  rw [lintegral_const_mul _ (hmeas j).ennreal_ofReal]
  congr 1
  have h1 := lintegral_meanRun_add hσ hb (hm j) T (F := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  rw [h1, ← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S <;> simp [hy]

/-- **The comparison, step by step.** The payoff `φ` satisfies Kahane's inequality for one step. Then it satisfies it for the run. -/
private lemma lintegral_runLR_le {J : Type*} [Fintype J] {σ : ℝ≥0} (hσ : σ ≠ 0) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hK : ∀ (p : J → ℝ) (a : J → E) (c : J → ℝ), (∀ j, 0 ≤ p j) → (∀ i j, ⟪a i, a j⟫ ≤ ⟪c i, c j⟫) →
      ∫⁻ x, φ (mixLR p a x) ∂(stdGaussian E) ≤ ∫⁻ x, φ (mixLR p c x) ∂(stdGaussian ℝ))
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) {c : J → ℕ → ℝ} (T : ℕ) (hc : ∀ j, ∀ t < T, ∀ h, ‖m j t h‖ ≤ c j t)
    {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∫⁻ y, φ (∑ j, p j * runLR σ b (m j) T y) ∂(meanRun σ b hb T)
      ≤ ∫⁻ y, φ (∑ j, p j * runLR σ (fun _ _ => (0 : ℝ)) (fun t _ => c j t) T y)
        ∂(meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) T) := by
  induction T generalizing p with
  | zero => simp [runLR]
  | succ T ih =>
    have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
    have hm1 := fun j => measurable_runLR σ hb (hm j)
    have hm2 := fun j => measurable_runLR (E := ℝ) σ (b := fun _ _ => (0 : ℝ)) (m := fun t _ => c j t)
      (fun _ => measurable_const) (fun _ => measurable_const)
    have hR1 : Measurable fun y => φ (∑ j, p j * runLR σ b (m j) (T + 1) y) :=
      hφ.comp (Finset.measurable_fun_sum _ fun j _ => (hm1 j _).const_mul _)
    have hR2 : Measurable fun y => φ (∑ j, p j * runLR σ (fun _ _ => (0 : ℝ)) (fun t _ => c j t) (T + 1) y) :=
      hφ.comp (Finset.measurable_fun_sum _ fun j _ => (hm2 j _).const_mul _)
    rw [lintegral_meanRun_succ σ hb T hR1, lintegral_meanRun_succ σ _ T hR2]
    simp only [runLR_snoc hσ]
    have e1 : ∀ (h : Fin T → E) (x : ℝ), ∑ j, p j * (runLR σ b (m j) T h * expV ((σ : ℝ)⁻¹ • c j T) x)
        = ∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) x) * runLR σ b (m j) T h :=
      fun h x => Finset.sum_congr rfl fun j _ => by ring
    have hG : Measurable fun q : (Fin T → E) × ℝ =>
        φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) q.2) * runLR σ b (m j) T q.1) :=
      hφ.comp (Finset.measurable_fun_sum _ fun j _ =>
        (((measurable_expV _).comp measurable_snd).const_mul _).mul ((hm1 j T).comp measurable_fst))
    have hG' : Measurable fun q : (Fin T → ℝ) × ℝ =>
        φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) q.2) * runLR σ (fun _ _ => (0 : ℝ)) (fun t _ => c j t) T q.1) :=
      hφ.comp (Finset.measurable_fun_sum _ fun j _ =>
        (((measurable_expV _).comp measurable_snd).const_mul _).mul ((hm2 j T).comp measurable_fst))
    calc ∫⁻ h, ∫⁻ z, φ (∑ j, p j * (runLR σ b (m j) T h * expV ((σ : ℝ)⁻¹ • m j T h) z)) ∂(stdGaussian E) ∂(meanRun σ b hb T)
        ≤ ∫⁻ h, ∫⁻ x, φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) x) * runLR σ b (m j) T h) ∂(stdGaussian ℝ)
            ∂(meanRun σ b hb T) := by
          -- Kahane for the last step
          refine lintegral_mono fun h => ?_
          have h1 := hK (fun j => p j * runLR σ b (m j) T h) (fun j => (σ : ℝ)⁻¹ • m j T h) (fun j => (σ : ℝ)⁻¹ • c j T)
            (fun j => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le) fun i j => ?_
          · simp only [← e1, ← mul_assoc]
            exact h1
          · refine (real_inner_le_norm _ _).trans ?_
            have hi := hc i T T.lt_succ_self h
            have hj := hc j T T.lt_succ_self h
            have hci := (norm_nonneg _).trans hi
            rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_of_nonneg (by positivity)]
            have h2 : ⟪c i T, c j T⟫ = c i T * c j T := by simp [mul_comm]
            rw [h2]
            calc _ = ((σ : ℝ)⁻¹ * (σ : ℝ)⁻¹) * (‖m i T h‖ * ‖m j T h‖) := by ring
              _ ≤ ((σ : ℝ)⁻¹ * (σ : ℝ)⁻¹) * (c i T * c j T) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hi hj (norm_nonneg _) hci) (mul_self_nonneg _)
              _ = _ := by ring
      _ = ∫⁻ x, ∫⁻ h, φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) x) * runLR σ b (m j) T h) ∂(meanRun σ b hb T)
            ∂(stdGaussian ℝ) := lintegral_lintegral_swap hG.aemeasurable
      _ ≤ ∫⁻ x, ∫⁻ h, φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) x) * runLR σ (fun _ _ => (0 : ℝ)) (fun t _ => c j t) T h)
            ∂(meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) T) ∂(stdGaussian ℝ) :=
          lintegral_mono fun x => ih (fun j t ht => hc j t (by omega)) fun j => mul_nonneg (hp j) (expV_pos _ _).le
      _ = ∫⁻ h, ∫⁻ x, φ (∑ j, (p j * expV ((σ : ℝ)⁻¹ • c j T) x) * runLR σ (fun _ _ => (0 : ℝ)) (fun t _ => c j t) T h)
            ∂(stdGaussian ℝ) ∂(meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) T) :=
          (lintegral_lintegral_swap hG'.aemeasurable).symm
      _ = _ := by
          refine lintegral_congr fun h => lintegral_congr fun x => ?_
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring

/-- A scalar run with constant means has independent steps. -/
private lemma meanRun_const (σ : ℝ≥0) (c : ℕ → ℝ) (T : ℕ) :
    meanRun σ (fun t _ => c t) (fun _ => measurable_const) T = Measure.pi fun t : Fin T => gaussianReal (c t) (σ ^ 2) := by
  have hstd : stdGaussian ℝ = gaussianReal 0 1 := by
    have h := isoGaussian_map_inner (E := ℝ) 1 (e := 1) (by simp)
    simpa [isoGaussian] using h
  have hk : ∀ (t : ℕ) (h : Fin t → ℝ), meanKernel σ (fun _ : Fin t → ℝ => c t) measurable_const h = gaussianReal (c t) (σ ^ 2) := by
    intro t h
    change (stdGaussian ℝ).map (fun z => c t + (σ : ℝ) • z) = _
    have h1 : (fun z : ℝ => c t + (σ : ℝ) • z) = (fun y => c t + y) ∘ fun z => (σ : ℝ) * z := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hstd, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  have h := SGD.adaptiveRun_map_eq_pi (fun t => meanKernel σ (fun _ : Fin t → ℝ => c t) measurable_const)
    measurable_id (fun t => gaussianReal (c t) (σ ^ 2)) (fun t hist => by rw [Measure.map_id, hk]) T
  simpa [meanRun] using h

variable {J : Type*} [Fintype J]

private lemma lintegral_call_eq (p : J → ℝ) (a : J → E) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (mixLR p a x - c) ∂(stdGaussian E)
      = ENNReal.ofReal (∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E)) := by
  have hi : Integrable (fun x => max (mixLR p a x - c) 0) (stdGaussian E) :=
    ((integrable_mixLR p a).sub (integrable_const c)).pos_part
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

private lemma lintegral_put_eq (p : J → ℝ) (a : J → E) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (1 - c * mixLR p a x) ∂(stdGaussian E)
      = ENNReal.ofReal (c * ∫ x, max (c⁻¹ - mixLR p a x) 0 ∂(stdGaussian E)) := by
  have hi : Integrable (fun x => max (c⁻¹ - mixLR p a x) 0) (stdGaussian E) :=
    ((integrable_const c⁻¹).sub (integrable_mixLR p a)).pos_part
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
    (ae_of_all _ fun x => mul_nonneg hc.le (le_max_right _ _))]
  refine lintegral_congr fun x => ?_
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, mul_sub,
    mul_inv_cancel₀ hc.ne']

/-- The two curves of a mixture of runs as integrals over the run without the shifts. -/
private lemma hockeyStick_mixture {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
        (meanRun σ b hb T)
      = ∫⁻ y, ENNReal.ofReal (∑ j, p j * runLR σ b (m j) T y - Real.exp ε) ∂(meanRun σ b hb T) ∧
    hockeyStick ε (meanRun σ b hb T)
        (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
      = ∫⁻ y, ENNReal.ofReal (1 - Real.exp ε * ∑ j, p j * runLR σ b (m j) T y) ∂(meanRun σ b hb T) := by
  have hL : Measurable fun y => ∑ j, p j * runLR σ b (m j) T y :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_runLR σ hb (hm j) T).const_mul _
  have h0 : ∀ y, 0 ≤ ∑ j, p j * runLR σ b (m j) T y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (runLR_pos _ _ _ _ _).le
  have hd := mixture_eq_withDensity hp hσ hb hm T
  have hi : Integrable (fun y => ∑ j, p j * runLR σ b (m j) T y) (meanRun σ b hb T) := by
    refine ⟨hL.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hd]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.ofReal_lt_top
  have h1 : (meanRun σ b hb T).withDensity (fun _ => ENNReal.ofReal 1) = meanRun σ b hb T := by simp
  rw [hd]
  constructor
  · have h := TwoMix.hockeyStick_densities (μ := meanRun σ b hb T) hL (r := fun _ => 1) measurable_const (fun _ => zero_le_one)
      (integrable_const _) ε
    simpa only [h1, mul_one] using h
  · have h := TwoMix.hockeyStick_densities (μ := meanRun σ b hb T) (p := fun _ => 1) measurable_const hL h0 hi ε
    simpa only [h1] using h

end Reduction

set_option linter.unusedVariables false in
/-- **Reduction to scalar means** (known, see the header). The hidden scenario `j` has the probability `p j`. The baseline `b` is
the same for all scenarios. -/
theorem adaptive_mixture_le {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {b : ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ t, Measurable (b t)) {m : J → ∀ t : ℕ, (Fin t → E) → E}
    (hm : ∀ j t, Measurable (m j t)) (T : ℕ) {c : Fin T → J → ℝ} (hc : ∀ (t : Fin T) h j, ‖m j t h‖ ≤ c t j) (ε : ℝ) :
    hockeyStick ε (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
        (meanRun σ b hb T)
      ≤ hockeyStick ε (∑ j, ENNReal.ofReal (p j) • Measure.pi fun t : Fin T => gaussianReal (c t j) (σ ^ 2)) (noisePi fun _ => σ) ∧
    hockeyStick ε (meanRun σ b hb T)
        (∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t h => b t h + m j t h) (fun t => (hb t).add (hm j t)) T)
      ≤ hockeyStick ε (noisePi fun _ => σ) (∑ j, ENNReal.ofReal (p j) • Measure.pi fun t : Fin T => gaussianReal (c t j) (σ ^ 2)) := by
  -- the scalar means as a run in `ℝ`
  set c' : J → ℕ → ℝ := fun j t => if h : t < T then c ⟨t, h⟩ j else 0 with hc'
  have hcc : ∀ j, ∀ t < T, ∀ h, ‖m j t h‖ ≤ c' j t := fun j t ht h => by
    simp only [hc', ht, dite_true]
    exact hc ⟨t, ht⟩ h j
  have hN : (noisePi fun _ : Fin T => σ) = meanRun σ (fun _ _ => (0 : ℝ)) (fun _ => measurable_const) T :=
    (meanRun_const σ (fun _ => 0) T).symm
  have hM : ∑ j, ENNReal.ofReal (p j) • (Measure.pi fun t : Fin T => gaussianReal (c t j) (σ ^ 2))
      = ∑ j, ENNReal.ofReal (p j) • meanRun σ (fun t _ => (0 : ℝ) + c' j t) (fun _ => measurable_const.add measurable_const) T := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := meanRun_const σ (fun t => 0 + c' j t) T
    rw [h]
    simp [hc']
  have h1 := hockeyStick_mixture hp hσ hb hm T ε
  have h2 := hockeyStick_mixture (E := ℝ) hp hσ (b := fun _ _ => (0 : ℝ)) (fun _ => measurable_const) (m := fun j t _ => c' j t)
    (fun _ _ => measurable_const) T ε
  rw [hM, hN, h1.1, h1.2, h2.1, h2.2]
  constructor
  · refine lintegral_runLR_le hσ (φ := fun r => ENNReal.ofReal (r - Real.exp ε)) (by fun_prop) (fun q a d hq had => ?_) hb hm T hcc hp
    rw [lintegral_call_eq, lintegral_call_eq]
    exact ENNReal.ofReal_le_ofReal (kahane_call hq had _)
  · refine lintegral_runLR_le hσ (φ := fun r => ENNReal.ofReal (1 - Real.exp ε * r)) (by fun_prop) (fun q a d hq had => ?_)
      hb hm T hcc hp
    rw [lintegral_put_eq q a (Real.exp_pos ε), lintegral_put_eq q d (Real.exp_pos ε)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (kahane_put hq had _) (Real.exp_pos ε).le)

variable {R κ ι O : Type*} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype O]

/-- The sum of the gradients of the patient in one step. `S` is the allocation of the records of the patient, and the training step
is the step `y.2` of the epoch `y.1`. -/
noncomputable def patientSum (g : R → E) (S : Finset ((R × κ) × ι)) (y : κ × ι) : E :=
  ∑ r : R, if ((r, y.1), y.2) ∈ S then g r else 0

/-- The training with the patient. The order of the steps is `e`. The outside state `o` has the weights `w o` and is independent
of the allocation of the patient. An example is the random allocation of the other records. `b o t h` is the sum of their
gradients in step `t`, and `g o t h r` is the gradient of the record `r` of the patient. Both can depend on the history `h`. They
have no direct access to the allocation of the patient. -/
noncomputable def allocationSGD (σ : ℝ≥0) {T : ℕ} (e : ℕ → κ × ι) (w : O → ℝ) (π : Finset ((R × κ) × ι) → ℝ)
    (b : O → ∀ t : ℕ, (Fin t → E) → E) (hb : ∀ o t, Measurable (b o t)) (g : O → ∀ t : ℕ, (Fin t → E) → R → E)
    (hg : ∀ o t r, Measurable fun h => g o t h r) : Measure (Fin T → E) :=
  ∑ o, ENNReal.ofReal (w o) • ∑ S, ENNReal.ofReal (π S) •
    meanRun σ (fun t h => b o t h + patientSum (g o t h) S (e t))
      (fun t => (hb o t).add (Finset.measurable_fun_sum _ fun r _ => by split_ifs; exacts [hg o t r, measurable_const])) T

/-- The training without the patient. -/
noncomputable def allocationSGDWithout (σ : ℝ≥0) {T : ℕ} (w : O → ℝ) (b : O → ∀ t : ℕ, (Fin t → E) → E)
    (hb : ∀ o t, Measurable (b o t)) : Measure (Fin T → E) :=
  ∑ o, ENNReal.ofReal (w o) • meanRun σ (b o) (hb o) T

/-- The strategy matrix of plain DP-SGD: step `t` sees the column `e t`, with the factor `C`. -/
def stepMatrix (C : ℝ) {T : ℕ} (e : ℕ → κ × ι) : Matrix (Fin T) (κ × ι) ℝ := fun t y => if e t = y then C else 0

set_option linter.unusedSectionVars false in
theorem stepMatrix_gram_nonneg (C : ℝ) {T : ℕ} (e : ℕ → κ × ι) (i j : κ × ι) :
    0 ≤ ((stepMatrix C e : Matrix (Fin T) (κ × ι) ℝ)ᵀ * (stepMatrix C e : Matrix (Fin T) (κ × ι) ℝ)) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun t _ => ?_
  -- each product of two entries is `0` or `C * C`
  simp only [Matrix.transpose_apply, stepMatrix]
  split_ifs <;> simp [mul_self_nonneg]

/-- The scalar mean of the step `t`: `C` times the number of records of the patient in the step. -/
private lemma sum_patientMatrix_stepMatrix (C : ℝ) {T : ℕ} (e : ℕ → κ × ι)
    (S : Finset ((R × κ) × ι)) (t : Fin T) :
    ∑ x ∈ S, patientMatrix R (stepMatrix C e) t x = C * #(univ.filter fun r : R => ((r, (e t).1), (e t).2) ∈ S) := by
  rw [patient_mean_eq, Finset.sum_eq_single (e t)]
  · simp [stepMatrix]
  · intro y _ hy; simp [stepMatrix, hy.symm]
  · simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_patientSum_le {C : ℝ} {g : R → E} (hg : ∀ r, ‖g r‖ ≤ C) (S : Finset ((R × κ) × ι)) {T : ℕ} (e : ℕ → κ × ι)
    (t : Fin T) : ‖patientSum g S (e t)‖ ≤ ∑ x ∈ S, patientMatrix R (stepMatrix C e) t x := by
  rw [sum_patientMatrix_stepMatrix, patientSum]
  calc _ ≤ ∑ r : R, if ((r, (e t).1), (e t).2) ∈ S then C else 0 := norm_sum_le_of_le _ fun r _ => by
        split_ifs; exacts [hg r, by simp]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The hockey-stick divergence of two mixtures with the same weights is at most the bound for the parts. -/
private lemma hockeyStick_sum_le {Ω : Type*} [MeasurableSpace Ω] {w : O → ℝ} (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    {M N : O → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} (h : ∀ o, hockeyStick ε (M o) (N o) ≤ δ) :
    hockeyStick ε (∑ o, ENNReal.ofReal (w o) • M o) (∑ o, ENNReal.ofReal (w o) • N o) ≤ δ := by
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  calc ∑ o, ENNReal.ofReal (w o) * M o S
      ≤ ∑ o, (ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (w o) * N o S) + ENNReal.ofReal (w o) * δ) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [mul_left_comm, ← mul_add]
        gcongr
        exact (apply_le_hockeyStick ε (M o) (N o) hS).trans (by gcongr; exact h o)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun o _ => hw o, hw1,
          ENNReal.ofReal_one, one_mul]

/-- **Reduction for the patient**, for each joint sampler `π` of the records of the patient. Only the gradients of the patient
need the norm bound `C`. -/
theorem allocationSGD_le {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (e : ℕ → κ × ι) {w : O → ℝ} (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1)
    {π : Finset ((R × κ) × ι) → ℝ} (hπ : IsSampler π) {b : O → ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ o t, Measurable (b o t))
    {g : O → ∀ t : ℕ, (Fin t → E) → R → E} (hg : ∀ o t r, Measurable fun h => g o t h r) {C : ℝ} (hC : ∀ o t h r, ‖g o t h r‖ ≤ C)
    (ε : ℝ) :
    hockeyStick ε (allocationSGD (T := T) σ e w π b hb g hg) (allocationSGDWithout σ w b hb)
      ≤ hockeyStick ε (samplerLaw (patientMatrix R (stepMatrix C e)) σ π) (noisePi fun _ : Fin T => σ) ∧
    hockeyStick ε (allocationSGDWithout σ w b hb) (allocationSGD (T := T) σ e w π b hb g hg)
      ≤ hockeyStick ε (noisePi fun _ : Fin T => σ) (samplerLaw (patientMatrix R (stepMatrix C e)) σ π) := by
  have h := fun o => adaptive_mixture_le hπ.1 hπ.2 hσ (hb o) (m := fun S t h => patientSum (g o t h) S (e t))
    (fun S t => Finset.measurable_fun_sum _ fun r _ => by split_ifs; exacts [hg o t r, measurable_const]) T
    (c := fun t S => ∑ x ∈ S, patientMatrix R (stepMatrix C e) t x)
    (fun t h S => norm_patientSum_le (hC o t h) S e t) ε
  exact ⟨hockeyStick_sum_le hw hw1 fun o => (h o).1, hockeyStick_sum_le hw hw1 fun o => (h o).2⟩

set_option linter.unusedVariables false in
/-- **Patient-level bound for adaptive DP-SGD with random allocation.** The Poisson rate is `k / #ι`, where `#ι` is the number of
slots in one epoch. The bound is true for each order `e` of the steps, also if `e` uses a slot more than once. If the `T` steps
use different slots, the Poisson side is a product of independent one-dimensional steps with binomial counts
(`samplerLaw_poisson_eq_pi`). The proof does not use `hC0`. This hypothesis only says that `C` is a clipping bound. -/
theorem patient_allocation_adaptive [Nonempty ι] {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (e : ℕ → κ × ι) {w : O → ℝ} (hw : ∀ o, 0 ≤ w o)
    (hw1 : ∑ o, w o = 1) {k : ℕ} (hk : k ≤ Fintype.card ι) {b : O → ∀ t : ℕ, (Fin t → E) → E} (hb : ∀ o t, Measurable (b o t))
    {g : O → ∀ t : ℕ, (Fin t → E) → R → E} (hg : ∀ o t r, Measurable fun h => g o t h r) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ o t h r, ‖g o t h r‖ ≤ C) {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ} (hs : 0 < s) (hsε : s ≤ Real.exp ε) :
    max (hockeyStick ε (allocationSGD (T := T) σ e w (blockSampler fun _ : R × κ => uniformSampler ι k) b hb g hg)
          (allocationSGDWithout σ w b hb))
        (hockeyStick ε (allocationSGDWithout σ w b hb)
          (allocationSGD (T := T) σ e w (blockSampler fun _ : R × κ => uniformSampler ι k) b hb g hg))
      ≤ ENNReal.ofReal (1 / (2 * s)) * ∫⁻ t in Set.Ioi (Real.exp ε - s),
        hockeyStick (Real.log t) (samplerLaw (patientMatrix R (stepMatrix C e)) σ
          (poissonSampler fun _ : (R × κ) × ι => (k : ℝ) / Fintype.card ι)) (noisePi fun _ : Fin T => σ) := by
  have h := allocationSGD_le (T := T) hσ e hw hw1 (isSampler_block fun _ : R × κ => isSampler_uniform hk) hb hg hC ε
  exact (max_le_max h.1 h.2).trans (patient_allocation_symIndist (stepMatrix_gram_nonneg C e) hσ hk hε hs hsε)

/-! ### The Poisson side is a product -/

/-- An allocation is a family of sets of records, one set for each step. -/
private def stepEquiv (R κ ι : Type*) [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] :
    Finset ((R × κ) × ι) ≃ (κ × ι → Finset R) where
  toFun S y := univ.filter fun r => ((r, y.1), y.2) ∈ S
  invFun s := univ.filter fun x => x.1.1 ∈ s (x.1.2, x.2)
  left_inv S := by ext x; simp
  right_inv s := by ext y r; simp

private lemma poissonSampler_stepEquiv (q : ℝ) (S : Finset ((R × κ) × ι)) :
    poissonSampler (fun _ => q) S = ∏ y, poissonSampler (fun _ : R => q) (stepEquiv R κ ι S y) := by
  simp only [poissonSampler_eq_prod, stepEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Fintype.prod_prod_type' fun (y : κ × ι) (r : R) => if ((r, y.1), y.2) ∈ S then q else 1 - q]
  exact Fintype.prod_equiv ((Equiv.prodAssoc R κ ι).trans (Equiv.prodComm R (κ × ι))) _ _ fun x => rfl

/-- One step of the patient as a sum over the sets of the sampled records. -/
private lemma patientStep_apply {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (C : ℝ) (σ : ℝ≥0) {s : Set ℝ} (hs : MeasurableSet s) :
    patientStep (ENNReal.ofReal q) (fun _ : Fin (Fintype.card R) => C) σ s
      = ENNReal.ofReal (∑ A : Finset R, poissonSampler (fun _ => q) A * (gaussianReal (C * #A) (σ ^ 2)).real s) := by
  have hP : ∀ A : Finset R, 0 ≤ poissonSampler (fun _ => q) A := poissonSampler_nonneg (fun _ => hq0) fun _ => hq1
  have hprob : IsProbabilityMeasure (mix (ENNReal.ofReal q) (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.2 hq1) _ _
  -- the masks are the sets
  let f : Finset R ≃ (Fin (Fintype.card R) → Bool) :=
    { toFun := fun A j => decide ((Fintype.equivFin R).symm j ∈ A)
      invFun := fun b => univ.filter fun r => b (Fintype.equivFin R r) = true
      left_inv := fun A => by ext r; simp
      right_inv := fun b => by funext j; simp }
  have hbit : ∀ x : Bool, mix (ENNReal.ofReal q) (Measure.dirac false) (Measure.dirac true) {x}
      = ENNReal.ofReal (if x = true then q else 1 - q) := by
    intro x
    rw [mix_apply]
    cases x <;> simp [ENNReal.ofReal_sub _ hq0]
  have hmask : ∀ A : Finset R, bernoulliMask (Fin (Fintype.card R)) (ENNReal.ofReal q) {f A}
      = ENNReal.ofReal (poissonSampler (fun _ => q) A) := by
    intro A
    rw [bernoulliMask, Measure.pi_singleton, poissonSampler_eq_prod, ENNReal.ofReal_prod_of_nonneg fun r _ => by
      split_ifs <;> linarith]
    simp only [hbit]
    rw [← (Fintype.equivFin R).symm.prod_comp]
    simp [f]
  have hsum : ∀ A : Finset R, (∑ j, if f A j then C else 0) = C * #A := by
    intro A
    rw [← (Fintype.equivFin R).sum_comp]
    simp [f, mul_comm]
  rw [patientStep, Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_fintype, ← f.sum_comp,
    ENNReal.ofReal_sum_of_nonneg fun A _ => mul_nonneg (hP A) measureReal_nonneg]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [hmask, hsum, ENNReal.ofReal_mul (hP A), ofReal_measureReal, mul_comm]

/-- If the `T` steps use different slots (`he`), the Poisson side is a product: in step `t` the number of records of the patient
is binomial, independently for the steps. Here `patientStep` is the one-step law of `DPLean.OneDirection.GroupStep`. The `T` steps
do not need to use all slots. -/
theorem samplerLaw_poisson_eq_pi {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {T : ℕ} (e : ℕ → κ × ι)
    (he : Function.Injective fun t : Fin T => e t) (C : ℝ) (σ : ℝ≥0) :
    samplerLaw (patientMatrix R (stepMatrix C e)) σ (poissonSampler fun _ : (R × κ) × ι => q)
      = Measure.pi fun _ : Fin T => patientStep (ENNReal.ofReal q) (fun _ : Fin (Fintype.card R) => C) σ := by
  have hP : ∀ S : Finset ((R × κ) × ι), 0 ≤ poissonSampler (fun _ => q) S :=
    poissonSampler_nonneg (fun _ => hq0) fun _ => hq1
  have hprob : IsProbabilityMeasure (patientStep (ENNReal.ofReal q) (fun _ : Fin (Fintype.card R) => C) σ) :=
    SGD.isProbabilityMeasure_patientStep (ENNReal.ofReal_le_one.2 hq1) _ σ
  refine (Measure.pi_eq fun s hs => ?_).symm
  -- the probability of the event of step `t`, if the records `A` are in the step
  set G : Fin T → Finset R → ℝ := fun t A => (gaussianReal (C * #A) (σ ^ 2)).real (s t) with hG
  have hG0 : ∀ t A, 0 ≤ G t A := fun t A => measureReal_nonneg
  have hP' : ∀ A : Finset R, 0 ≤ poissonSampler (fun _ => q) A := poissonSampler_nonneg (fun _ => hq0) fun _ => hq1
  simp only [patientStep_apply hq0 hq1 C σ (hs _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun t _ => Finset.sum_nonneg fun A _ => mul_nonneg (hP' A) (hG0 t A)]
  have h1 : samplerLaw (patientMatrix R (stepMatrix C e)) σ (poissonSampler fun _ : (R × κ) × ι => q) (Set.univ.pi s)
      = ENNReal.ofReal (∑ S : Finset ((R × κ) × ι), poissonSampler (fun _ => q) S * ∏ t : Fin T, G t (stepEquiv R κ ι S (e t))) := by
    simp only [samplerLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
    rw [ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hP S) (Finset.prod_nonneg fun t _ => hG0 t _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.ofReal_mul (hP S), ENNReal.ofReal_prod_of_nonneg fun t _ => hG0 t _]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [sum_patientMatrix_stepMatrix, hG, ofReal_measureReal]
    rfl
  rw [h1]
  congr 1
  -- group the steps `t` by the pair `e t`
  let F : κ × ι → Finset (Fin T) := fun y => univ.filter fun t : Fin T => e t = y
  have hfib : ∀ a : Fin T → κ × ι → ℝ, ∏ t, a t (e t) = ∏ y, ∏ t ∈ F y, a t y := by
    intro a
    rw [← Finset.prod_fiberwise univ (fun t : Fin T => e t)]
    exact Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  calc ∑ S : Finset ((R × κ) × ι), poissonSampler (fun _ => q) S * ∏ t : Fin T, G t (stepEquiv R κ ι S (e t))
      = ∑ u : κ × ι → Finset R, ∏ y, (poissonSampler (fun _ => q) (u y) * ∏ t ∈ F y, G t (u y)) := by
        rw [← (stepEquiv R κ ι).sum_comp]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [poissonSampler_stepEquiv, Finset.prod_mul_distrib, hfib fun t y => G t (stepEquiv R κ ι S y)]
    _ = ∏ y : κ × ι, ∑ A : Finset R, poissonSampler (fun _ => q) A * ∏ t ∈ F y, G t A :=
        (Fintype.prod_sum fun y A => poissonSampler (fun _ => q) A * ∏ t ∈ F y, G t A).symm
    _ = ∏ y : κ × ι, ∏ t ∈ F y, ∑ A : Finset R, poissonSampler (fun _ => q) A * G t A := by
        refine Finset.prod_congr rfl fun y _ => ?_
        by_cases hy : ∃ t : Fin T, e t = y
        · obtain ⟨t, rfl⟩ := hy
          have h2 : F (e t) = {t} := by
            ext t'
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => he h, fun h => by rw [h]⟩
          simp only [h2, Finset.prod_singleton]
        · have h2 : F y = ∅ :=
            Finset.filter_eq_empty_iff.2 fun t _ ht => hy ⟨t, ht⟩
          simp only [h2, Finset.prod_empty, mul_one, sum_poissonSampler]
    _ = _ := (hfib fun t _ => ∑ A : Finset R, poissonSampler (fun _ => q) A * G t A).symm

end DPLean
