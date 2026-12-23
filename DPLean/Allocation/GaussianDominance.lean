import DPLean.Allocation.Dominance
import DPLean.OneDirection.Kahane
import DPLean.OneDirection.StrictCrossing

/-!
# Random allocation against Poisson sampling, for the Gaussian matrix mechanism

The experiment is `C 1_S + Z` against `Z`: the strategy `C` adds the column `i` of `C` for each step `i` of the example. The noise
`Z` has independent coordinates with the variance `σ²`, and `σ > 0`. The condition is that all entries of the Gram matrix `Cᵀ C`
are nonnegative. It includes DP-SGD (`C = 1`) and each `C` with nonnegative entries. The matrix `C` can be rectangular or
singular. If `C` is invertible, the release of `1_S + C⁻¹ Z` is equivalent. This release has correlated noise.

* `integrated_curve_le`: `∫_γ^∞ δ_π (log t) dt ≤ ∫_γ^∞ δ_π' (log t) dt` for each `γ ≥ 0`, if `π ≤ π'` in the supermodular order.
* `curve_le_integrated`: `δ_π (ε) ≤ (1 / (2 h)) ∫_{e^ε - h}^∞ δ_π' (log t) dt` for `0 < h ≤ e^ε`.
* `allocation_symIndist`: the two-sided `(ε, δ)` guarantee of random allocation in each epoch from the Poisson curve with the same rate.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Translation of the standard Gaussian -/

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The density of the standard Gaussian moved by `v`. -/
private noncomputable def expV (v x : E) : ℝ := Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)

private lemma measurable_expV (v : E) : Measurable (expV v) := by
  unfold expV; fun_prop

private lemma measurable_ofReal_expV (v : E) : Measurable fun x => ENNReal.ofReal (expV v x) :=
  (measurable_expV v).ennreal_ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma expV_pos (v x : E) : 0 < expV v x := Real.exp_pos _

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
    setLIntegral_map hS (measurable_ofReal_expV v) hTm]
  simp_rw [hexpo]

/-- Change of variables: a translation under the integral. -/
private lemma integral_mul_expV (v : E) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f x * expV v x ∂(stdGaussian E) = ∫ x, f (v + x) ∂(stdGaussian E) := by
  rw [← integral_map (φ := fun x => v + x) (by fun_prop) hf.aestronglyMeasurable,
    stdGaussian_map_add, integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_expV v)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (expV_pos v x).le, smul_eq_mul, mul_comm]

private lemma integrable_mul_expV (v : E) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (v + x)) (stdGaussian E)) : Integrable (fun x => f x * expV v x) (stdGaussian E) := by
  have h : Integrable f ((stdGaussian E).map fun x => v + x) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 hi
  rw [stdGaussian_map_add, integrable_withDensity_iff_integrable_smul' (measurable_ofReal_expV v)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (expV_pos v x).le, smul_eq_mul, mul_comm]

private lemma integrable_expV (v : E) : Integrable (expV v) (stdGaussian E) := by
  have h := integrable_mul_expV v (f := fun _ => (1 : ℝ)) measurable_const (integrable_const _)
  simpa using h

/-! ### Moments of a Gaussian mixture -/

variable {J : Type*} [Fintype J]

private lemma measurable_mixLR (p : J → ℝ) (a : J → E) : Measurable (mixLR p a) := by
  unfold mixLR; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mixLR_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a : J → E) (x : E) : 0 ≤ mixLR p a x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A translation changes only the weights. -/
private lemma mixLR_add (p : J → ℝ) (a : J → E) (v x : E) :
    mixLR p a (v + x) = mixLR (fun j => p j * Real.exp ⟪a j, v⟫) a x := by
  unfold mixLR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_right, mul_assoc, ← Real.exp_add, add_sub_assoc]

private lemma memLp_expV (v : E) {r : ℝ} (hr : 0 < r) : MemLp (expV v) (ENNReal.ofReal r) (stdGaussian E) := by
  rw [← integrable_norm_rpow_iff (measurable_expV v).aestronglyMeasurable (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  refine ((integrable_expV (r • v)).const_mul (Real.exp ((r ^ 2 - r) * ‖v‖ ^ 2 / 2))).congr (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (expV_pos v x).le, expV, expV, ← Real.exp_mul, ← Real.exp_add, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg hr.le]
  congr 1
  ring

/-- A Gaussian mixture has all moments. -/
private lemma memLp_mixLR (p : J → ℝ) (a : J → E) {r : ℝ} (hr : 0 < r) :
    MemLp (mixLR p a) (ENNReal.ofReal r) (stdGaussian E) :=
  memLp_finsetSum _ fun j _ => (memLp_expV (a j) hr).const_mul (p j)

private lemma memLp_mixCall (p : J → ℝ) (a : J → E) (c : ℝ) :
    MemLp (fun x => max (mixLR p a x - c) 0) 2 (stdGaussian E) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := memLp_mixLR p a (r := 2) two_pos
  rw [h2] at h
  exact (h.sub (memLp_const c)).pos_part

/-! ### The comparison for a general function -/

/-- The mixtures of all finite sums of the shifts `a i`. The Gram matrix of the shifts has nonnegative entries. -/
private lemma mixLR_le {a : ι → E} (ha : ∀ i j, 0 ≤ ⟪a i, a j⟫) {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S)
    (hπ' : ∀ S, 0 ≤ π' S) (h : SupermodularLE π π') {φ ψ : ℝ → ℝ} (hφ : SecondOrderConvex φ ψ) (hψm : Measurable ψ)
    (hi : ∀ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) →
      Integrable (fun x => φ (mixLR p (fun S => ∑ i ∈ S, a i) x)) (stdGaussian E))
    (hψi : ∀ p : Finset ι → ℝ, (∀ S, 0 ≤ p S) →
      Integrable (fun x => ψ (mixLR p (fun S => ∑ i ∈ S, a i) x)) (stdGaussian E)) :
    ∫ x, φ (mixLR π (fun S => ∑ i ∈ S, a i) x) ∂(stdGaussian E)
      ≤ ∫ x, φ (mixLR π' (fun S => ∑ i ∈ S, a i) x) ∂(stdGaussian E) := by
  set A : Finset ι → E := fun S => ∑ i ∈ S, a i with hA
  have hm : Measurable fun x => ψ (mixLR π A x) := hψm.comp (measurable_mixLR π A)
  have hsh : ∀ v, Integrable (fun x => ψ (mixLR π A (v + x))) (stdGaussian E) := by
    intro v
    simp only [mixLR_add]
    exact hψi _ fun S => mul_nonneg (hπ S) (Real.exp_pos _).le
  refine hφ.integral_mixture_le (e := fun S x => expV (A S) x) (fun S x => (expV_pos _ _).le) hπ hπ' h (hi π hπ) (hi π' hπ')
    (fun S => integrable_mul_expV (A S) hm (hsh _)) (supermodular_of_pairs fun S i j hiS hjS hij => ?_)
  change ∫ x, ψ (mixLR π A x) * expV (A (insert i S)) x ∂_ + ∫ x, ψ (mixLR π A x) * expV (A (insert j S)) x ∂_
    ≤ ∫ x, ψ (mixLR π A x) * expV (A (insert i (insert j S))) x ∂_ + ∫ x, ψ (mixLR π A x) * expV (A S) x ∂_
  rw [integral_mul_expV _ hm, integral_mul_expV _ hm, integral_mul_expV _ hm, integral_mul_expV _ hm,
    ← integral_add (hsh _) (hsh _), ← integral_add (hsh _) (hsh _)]
  refine integral_mono ((hsh _).add (hsh _)) ((hsh _).add (hsh _)) fun x => ?_
  -- after the translation, the mixture is a sum of products of factors that are at least `1`
  have hijS : i ∉ insert j S := by simp [hij, hiS]
  have hAR : ∀ R k, 0 ≤ ⟪A R, a k⟫ := by
    intro R k
    simp only [hA, sum_inner]
    exact Finset.sum_nonneg fun l _ => ha l k
  have hm1 : ∀ R k, 1 ≤ Real.exp ⟪A R, a k⟫ := fun R k => Real.one_le_exp (hAR R k)
  have hins : ∀ R T k, k ∉ T → Real.exp ⟪A R, A (insert k T)⟫ = Real.exp ⟪A R, a k⟫ * Real.exp ⟪A R, A T⟫ := by
    intro R T k hk
    rw [← Real.exp_add, ← inner_add_right]
    simp only [hA, Finset.sum_insert hk]
  have hval : ∀ T, mixLR π A (A T + x) = ∑ R, (π R * expV (A R) x) * Real.exp ⟪A R, A T⟫ := by
    intro T
    rw [mixLR_add]
    unfold mixLR expV
    exact Finset.sum_congr rfl fun R _ => by ring
  have hw : ∀ R, 0 ≤ π R * expV (A R) x := fun R => mul_nonneg (hπ R) (expV_pos _ _).le
  have hmix := hφ.mixed (a := mixLR π A (A S + x)) (b := mixLR π A (A (insert i S) + x))
    (c := mixLR π A (A (insert j S) + x)) (d := mixLR π A (A (insert i (insert j S)) + x))
    (mixLR_nonneg hπ _ _) ?_ ?_ ?_
  · simp only
    linarith
  · rw [hval, hval]
    refine Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hw R)
    rw [hins R S i hiS]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (hm1 R i)
  · rw [hval, hval]
    refine Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hw R)
    rw [hins R S j hjS]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (hm1 R j)
  · rw [hval, hval, hval, hval, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw R)
    rw [hins R _ i hijS, hins R S i hiS, hins R S j hjS]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hm1 R i)) (sub_nonneg.2 (hm1 R j))) (Real.exp_pos ⟪A R, A S⟫).le]

end Gauss

/-- The comparison in a Euclidean space, for `(x - c)₊²`. -/
theorem mixLR_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a : ι → E} (ha : ∀ i j, 0 ≤ ⟪a i, a j⟫) {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S)
    (h : SupermodularLE π π') (c : ℝ) :
    ∫ x, max (mixLR π (fun S => ∑ i ∈ S, a i) x - c) 0 ^ 2 ∂(stdGaussian E)
      ≤ ∫ x, max (mixLR π' (fun S => ∑ i ∈ S, a i) x - c) 0 ^ 2 ∂(stdGaussian E) := by
  refine mixLR_le ha hπ hπ' h (secondOrderConvex_sq c) (by fun_prop) (fun p _ => (memLp_mixCall p _ c).integrable_sq)
    fun p _ => ((memLp_mixCall p _ c).integrable one_le_two).const_mul 2

/-- The comparison in a Euclidean space, for the moments of each real order `α ≥ 2`. For probability samplers this compares the
Rényi divergences of order `α`. -/
theorem mixLR_rpow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {a : ι → E} (ha : ∀ i j, 0 ≤ ⟪a i, a j⟫) {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S)
    (h : SupermodularLE π π') {α : ℝ} (hα : 2 ≤ α) :
    ∫ x, mixLR π (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E)
      ≤ ∫ x, mixLR π' (fun S => ∑ i ∈ S, a i) x ^ α ∂(stdGaussian E) := by
  refine mixLR_le ha hπ hπ' h (secondOrderConvex_rpow hα) ((measurable_id.pow_const _).const_mul _)
    (fun p hp => integrable_rpow_of_memLp (mixLR_nonneg hp _) (by linarith) (memLp_mixLR p _ (by linarith)))
    fun p hp => (integrable_rpow_of_memLp (mixLR_nonneg hp _) (by linarith) (memLp_mixLR p _ (by linarith))).const_mul α

/-! ### The privacy curve of a sampler -/

/-- The shift of a sampler: the sum of the columns of the selected steps. -/
private noncomputable def samplerShift (C : Matrix κ ι ℝ) (π : Finset ι → ℝ) : Measure (κ → ℝ) :=
  ∑ S, ENNReal.ofReal (π S) • Measure.dirac fun t => ∑ i ∈ S, C t i

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma isProbabilityMeasure_samplerShift (C : Matrix κ ι ℝ) {π : Finset ι → ℝ} (hπ : IsSampler π) :
    IsProbabilityMeasure (samplerShift C π) := by
  constructor
  simp only [samplerShift, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => hπ.1 S, hπ.2, ENNReal.ofReal_one]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma samplerLaw_eq_shiftMix (C : Matrix κ ι ℝ) (σ : ℝ≥0) (π : Finset ι → ℝ) :
    samplerLaw C σ π = shiftMix (samplerShift C π) fun _ => σ := by
  ext B hB
  rw [shiftMix_apply _ _ hB, samplerShift, lintegral_finsetSum_measure]
  simp only [samplerLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, lintegral_smul_measure,
    lintegral_dirac]

omit [DecidableEq κ] in
private lemma expo_eq_inner (v x : κ → ℝ) :
    expo v x = ⟪(WithLp.toLp 2 v : EuclideanSpace ℝ κ), WithLp.toLp 2 x⟫ - ‖(WithLp.toLp 2 v : EuclideanSpace ℝ κ)‖ ^ 2 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, expo, Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma lr_samplerShift (C : Matrix κ ι ℝ) (σ : ℝ≥0) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (x : κ → ℝ) :
    lr ((samplerShift C π).map fun v t => v t / (σ : ℝ)) x
      = mixLR π (fun S => (WithLp.toLp 2 fun t => (∑ i ∈ S, C t i) / (σ : ℝ) : EuclideanSpace ℝ κ)) (WithLp.toLp 2 x) := by
  rw [lr, integral_map (Measurable.aemeasurable (by fun_prop)) (measurable_exp_expo x).aestronglyMeasurable, samplerShift,
    integral_finsetSum_measure fun S _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hπ S), smul_eq_mul, expo_eq_inner]

set_option linter.unusedSectionVars false in
/-- The curve of a sampler is an integral of the call payoff of its likelihood ratio. -/
theorem hockeyStick_samplerLaw (C : Matrix κ ι ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {π : Finset ι → ℝ} (hπ : IsSampler π) (ε : ℝ) :
    hockeyStick ε (samplerLaw C σ π) (noisePi fun _ => σ) =
      ENNReal.ofReal (∫ x, max (mixLR π (fun S => WithLp.toLp 2 fun t => (∑ i ∈ S, C t i) / (σ : ℝ)) x - Real.exp ε) 0
        ∂(stdGaussian (EuclideanSpace ℝ κ))) := by
  have := isProbabilityMeasure_samplerShift C hπ
  have hs : ∀ _ : κ, σ ≠ 0 := fun _ => hσ
  have hprob : IsProbabilityMeasure ((samplerShift C π).map fun v t => v t / (σ : ℝ)) := inferInstance
  rw [samplerLaw_eq_shiftMix, noisePi_eq_map _ hs, shiftMix_eq_map _ _ hs, hockeyStick_map_equiv, hockeyStick_one_eq,
    ← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop))
      (((measurable_mixLR _ _).sub_const _).max measurable_const).aestronglyMeasurable]
  simp only [lr_samplerShift C σ hπ.1]
  rfl

/-- The column `i` of `C` in units of the noise. -/
private noncomputable def col (C : Matrix κ ι ℝ) (σ : ℝ≥0) (i : ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun t => C t i / (σ : ℝ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private lemma sum_col (C : Matrix κ ι ℝ) (σ : ℝ≥0) :
    (fun S : Finset ι => (WithLp.toLp 2 fun t => (∑ i ∈ S, C t i) / (σ : ℝ) : EuclideanSpace ℝ κ))
      = fun S => ∑ i ∈ S, col C σ i := by
  funext S
  ext t
  simp [col, Finset.sum_div]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma inner_col {C : Matrix κ ι ℝ} (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) (σ : ℝ≥0) (i j : ι) :
    0 ≤ ⟪col C σ i, col C σ j⟫ := by
  have h : ⟪col C σ i, col C σ j⟫ = (Cᵀ * C) i j / (σ : ℝ) ^ 2 := by
    rw [PiLp.inner_apply, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [col, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [h]
  exact div_nonneg (hC i j) (sq_nonneg _)

/-- `∫_γ^∞ (z - t)₊ dt = (z - γ)₊² / 2`. -/
private lemma lintegral_call (γ z : ℝ) :
    ∫⁻ t in Set.Ioi γ, ENNReal.ofReal (max (z - t) 0) = ENNReal.ofReal (max (z - γ) 0 ^ 2 / 2) := by
  rcases le_total z γ with h | h
  · rw [max_eq_right (by linarith), setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => ?_]
    · simp
    · have : z - t ≤ 0 := by have := Set.mem_Ioi.1 ht; linarith
      simp only [max_eq_right this, ENNReal.ofReal_zero]
  · rw [← Set.Ioc_union_Ioi_eq_Ioi h, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
      setLIntegral_congr_fun (s := Set.Ioi z) (g := fun _ => 0) measurableSet_Ioi fun t ht => ?_]
    · rw [lintegral_zero, add_zero, setLIntegral_congr_fun (g := fun t => ENNReal.ofReal (z - t)) measurableSet_Ioc
        fun t ht => ?_]
      · rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le h, max_eq_left (by linarith)]
        · congr 1
          rw [intervalIntegral.integral_sub (by simp) (by simp), intervalIntegral.integral_const, integral_id, smul_eq_mul]
          ring
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (Continuous.intervalIntegrable (by fun_prop) _ _)
        · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
          simp only [Pi.zero_apply]
          linarith [ht.2]
      · simp only [max_eq_left (sub_nonneg.2 ht.2)]
    · have : z - t ≤ 0 := by have := Set.mem_Ioi.1 ht; linarith
      simp only [max_eq_right this, ENNReal.ofReal_zero]

/-- **The integrated curve** is the mean of `(L - γ)₊² / 2`. -/
private lemma integrated_curve_eq (C : Matrix κ ι ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {π : Finset ι → ℝ} (hπ : IsSampler π) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∫⁻ t in Set.Ioi γ, hockeyStick (Real.log t) (samplerLaw C σ π) (noisePi fun _ => σ)
      = ENNReal.ofReal ((∫ x, max (mixLR π (fun S => ∑ i ∈ S, col C σ i) x - γ) 0 ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ κ))) / 2) := by
  set L : EuclideanSpace ℝ κ → ℝ := mixLR π fun S => ∑ i ∈ S, col C σ i with hL
  have hLm : Measurable L := measurable_mixLR _ _
  have h1 : ∫⁻ t in Set.Ioi γ, hockeyStick (Real.log t) (samplerLaw C σ π) (noisePi fun _ => σ)
      = ∫⁻ t in Set.Ioi γ, ∫⁻ x, ENNReal.ofReal (max (L x - t) 0) ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only
    rw [hockeyStick_samplerLaw C hσ hπ, sum_col, Real.exp_log (hγ.trans_lt ht),
      ofReal_integral_eq_lintegral_ofReal ((memLp_mixCall π _ t).integrable one_le_two)
        (ae_of_all _ fun x => le_max_right _ _)]
  have hm : Measurable fun p : ℝ × EuclideanSpace ℝ κ => ENNReal.ofReal (max (L p.2 - p.1) 0) := by fun_prop
  rw [h1, lintegral_lintegral_swap hm.aemeasurable]
  simp only [lintegral_call]
  rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((memLp_mixCall π _ γ).integrable_sq.div_const 2)
    (ae_of_all _ fun x => by positivity)]

theorem integrated_curve_ne_top (C : Matrix κ ι ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {π : Finset ι → ℝ} (hπ : IsSampler π) {γ : ℝ}
    (hγ : 0 ≤ γ) : ∫⁻ t in Set.Ioi γ, hockeyStick (Real.log t) (samplerLaw C σ π) (noisePi fun _ => σ) ≠ ∞ := by
  rw [integrated_curve_eq C hσ hπ hγ]
  exact ENNReal.ofReal_ne_top

/-- **The integrated privacy curves are ordered.** -/
theorem integrated_curve_le {C : Matrix κ ι ℝ} (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) {σ : ℝ≥0} (hσ : σ ≠ 0) {π π' : Finset ι → ℝ}
    (hπ : IsSampler π) (hπ' : IsSampler π') (h : SupermodularLE π π') {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫⁻ t in Set.Ioi γ, hockeyStick (Real.log t) (samplerLaw C σ π) (noisePi fun _ => σ)
      ≤ ∫⁻ t in Set.Ioi γ, hockeyStick (Real.log t) (samplerLaw C σ π') (noisePi fun _ => σ) := by
  rw [integrated_curve_eq C hσ hπ hγ, integrated_curve_eq C hσ hπ' hγ]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mixLR_sq_le (inner_col hC σ) hπ.1 hπ'.1 h γ) zero_le_two)

/-- **A bound for the curve** by the integrated curve of the larger sampler. There is no change of the rate. -/
theorem curve_le_integrated {C : Matrix κ ι ℝ} (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) {σ : ℝ≥0} (hσ : σ ≠ 0) {π π' : Finset ι → ℝ}
    (hπ : IsSampler π) (hπ' : IsSampler π') (h : SupermodularLE π π') (ε : ℝ) {s : ℝ} (hs : 0 < s) (hsε : s ≤ Real.exp ε) :
    hockeyStick ε (samplerLaw C σ π) (noisePi fun _ => σ)
      ≤ ENNReal.ofReal (1 / (2 * s)) *
        ∫⁻ t in Set.Ioi (Real.exp ε - s), hockeyStick (Real.log t) (samplerLaw C σ π') (noisePi fun _ => σ) := by
  rw [integrated_curve_eq C hσ hπ' (sub_nonneg.2 hsε), hockeyStick_samplerLaw C hσ hπ, sum_col,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mixLR_sq_le (inner_col hC σ) hπ.1 hπ'.1 h (Real.exp ε - s)
  have h2 : (∫ x, max (mixLR π (fun S => ∑ i ∈ S, col C σ i) x - Real.exp ε) 0 ∂(stdGaussian (EuclideanSpace ℝ κ))) * (4 * s)
      ≤ ∫ x, max (mixLR π (fun S => ∑ i ∈ S, col C σ i) x - (Real.exp ε - s)) 0 ^ 2 ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [← integral_mul_const]
    exact integral_mono (((memLp_mixCall π _ _).integrable one_le_two).mul_const _) (memLp_mixCall π _ _).integrable_sq
      fun x => call_le_sq _ _ hs.le
  calc _ ≤ (∫ x, max (mixLR π' (fun S => ∑ i ∈ S, col C σ i) x - (Real.exp ε - s)) 0 ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ κ))) / (4 * s) := (le_div_iff₀ (by positivity)).2 (h2.trans h1)
    _ = _ := by field_simp; ring

/-- **Random allocation of `k` out of `T` steps in each epoch**, for the output `C 1_S + Z`. The noise `Z` has independent
coordinates, and `Cᵀ C` has nonnegative entries over all steps and epochs. For `ε ≥ 0` the bound holds for both directions, add
and remove. -/
theorem allocation_symIndist [Nonempty ι] {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {C : Matrix ρ (κ × ι) ℝ}
    (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) {σ : ℝ≥0} (hσ : σ ≠ 0) {k : ℕ} (hk : k ≤ Fintype.card ι) {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ}
    (hs : 0 < s) (hsε : s ≤ Real.exp ε) :
    max (hockeyStick ε (samplerLaw C σ (blockSampler fun _ : κ => uniformSampler ι k)) (noisePi fun _ => σ))
        (hockeyStick ε (noisePi fun _ => σ) (samplerLaw C σ (blockSampler fun _ : κ => uniformSampler ι k)))
      ≤ ENNReal.ofReal (1 / (2 * s)) * ∫⁻ t in Set.Ioi (Real.exp ε - s),
        hockeyStick (Real.log t) (samplerLaw C σ (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι))
          (noisePi fun _ => σ) := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hU : IsSampler (blockSampler fun _ : κ => uniformSampler ι k) := isSampler_block fun _ => isSampler_uniform hk
  have hP : IsSampler (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) :=
    isSampler_poisson (fun _ => by positivity) fun _ => (div_le_one hcard).2 (by exact_mod_cast hk)
  have h1 := curve_le_integrated hC hσ hU hP (blocks_le_poisson hk) ε hs hsε
  refine max_le h1 (le_trans ?_ h1)
  -- for Gaussian noise and `ε ≥ 0`, the direction "remove" is the larger one
  have := isProbabilityMeasure_samplerShift C hU
  rw [samplerLaw_eq_shiftMix]
  exact hockeyStick_shiftMix _ _ (fun _ => hσ) hε

end DPLean
