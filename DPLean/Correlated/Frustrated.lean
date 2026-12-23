import DPLean.Allocation.Adaptive
import DPLean.Renyi.Basic
import DPLean.OneDirection.Probit

/-!
# Sampling and correlated noise: adaptive inputs can be worse than every fixed input sequence

Three steps. The strategy matrix is `C = [[1, 0, 0], [-1, 1, 0], [1/2, 1/2, 1]]` and the noise is standard normal. One record takes
part in exactly one step, and each step has the probability `1/3`. In step `c` the record has the input `x_c` with `‖x_c‖ ≤ 1`. If
the record takes part in step `c`, the means of the three outputs are column `c` of `C` times `x_c`. The Gram matrix `Cᵀ C` has the
entries `-3/4`, `1/2`, `1/2` off the diagonal: no choice of signs makes all three of them nonnegative.

* Fixed inputs: `x₁`, `x₂`, `x₃` are constants. `frus_fixed_moment` is the exact Rényi moment of order 2, and `frus_fixed_renyi`
  bounds it by `frusFixedBound`, in each dimension.
* Adaptive inputs: `x₂` can depend on the first output and `x₃` on the first two outputs. For the policy `x₁ = 1`, `x₂ = -1`,
  `x₃ = 1` if `y₁ ≥ 1/2` and `x₃ = -1` if not, the moment is `frusAdaptValue` (`frus_adapt_moment`).
* `frusFixedBound_lt_adaptValue`, `frus_adapt_not_renyi`: the adaptive moment is larger than the moment of each fixed sequence. So
  for a mechanism with sampling and a strategy matrix with mixed signs, an analysis with fixed inputs does not give the Rényi
  divergence of the adaptive mechanism.

Sources. Che and Xu (arXiv 2609.01944) reduce fixed sequences to a Gram matrix (their Lemma 2.1) and say that the adaptive
reduction is open. For strategy matrices with nonnegative entries the adaptive case is known to reduce to scalar inputs (Lemma 4.5
of Choquette-Choo, Ganesh, Steinke and Thakurta, arXiv 2310.15526; `DPLean.adaptive_mixture_le`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The means of the outputs if the record takes part in step 1 with the input `x₁`: column 1 of `C` times `x₁`. -/
noncomputable def frusMean₁ (x₁ : E) : ∀ t : ℕ, (Fin t → E) → E
  | 0, _ => x₁
  | 1, _ => -x₁
  | 2, _ => (1 / 2 : ℝ) • x₁
  | _, _ => 0

/-- The means if the record takes part in step 2. Its input `x₂` can depend on the first output. -/
noncomputable def frusMean₂ (x₂ : E → E) : ∀ t : ℕ, (Fin t → E) → E
  | 1, h => x₂ (h 0)
  | 2, h => (1 / 2 : ℝ) • x₂ (h 0)
  | _, _ => 0

/-- The means if the record takes part in step 3. Its input `x₃` can depend on the first two outputs. -/
noncomputable def frusMean₃ (x₃ : E → E → E) : ∀ t : ℕ, (Fin t → E) → E
  | 2, h => x₃ (h 0) (h 1)
  | _, _ => 0

theorem measurable_frusMean₁ (x₁ : E) (t : ℕ) : Measurable (frusMean₁ x₁ t) := by
  match t with
  | 0 | 1 | 2 | _ + 3 => exact measurable_const

theorem measurable_frusMean₂ {x₂ : E → E} (h₂ : Measurable x₂) (t : ℕ) : Measurable (frusMean₂ x₂ t) := by
  match t with
  | 0 | _ + 3 => exact measurable_const
  | 1 => exact h₂.comp (measurable_pi_apply 0)
  | 2 => exact (h₂.comp (measurable_pi_apply 0)).const_smul (1 / 2 : ℝ)

theorem measurable_frusMean₃ {x₃ : E → E → E} (h₃ : Measurable (Function.uncurry x₃)) (t : ℕ) : Measurable (frusMean₃ x₃ t) := by
  match t with
  | 0 | 1 | _ + 3 => exact measurable_const
  | 2 =>
    have h : Measurable fun h : Fin 2 → E => (h 0, h 1) := by fun_prop
    exact h₃.comp h

/-- The three outputs with the record. The record takes part in exactly one step, with the probability `1/3` for each step. -/
noncomputable def frusWith (x₁ : E) {x₂ : E → E} (h₂ : Measurable x₂) {x₃ : E → E → E} (h₃ : Measurable (Function.uncurry x₃)) :
    Measure (Fin 3 → E) :=
  (3 : ℝ≥0∞)⁻¹ • (meanRun 1 (frusMean₁ x₁) (measurable_frusMean₁ x₁) 3 + meanRun 1 (frusMean₂ x₂) (measurable_frusMean₂ h₂) 3
    + meanRun 1 (frusMean₃ x₃) (measurable_frusMean₃ h₃) 3)

variable (E) in
/-- The three outputs without the record: noise only. -/
noncomputable def frusWithout : Measure (Fin 3 → E) := meanRun 1 (fun _ _ => (0 : E)) (fun _ => measurable_const) 3

/-- The outputs with the record for fixed inputs. -/
noncomputable def frusFixed (x₁ x₂ x₃ : E) : Measure (Fin 3 → E) :=
  frusWith x₁ (x₂ := fun _ => x₂) measurable_const (x₃ := fun _ _ => x₃) measurable_const

/-! ### The likelihood ratio of a run to pure noise

The first helpers are the case `σ = 1`, baseline `0` of the private helpers in `DPLean.Allocation.Adaptive`. -/

section Density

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

/-- The exponential weight has the integral 1. -/
private lemma lintegral_expV (v : E) : ∫⁻ z, ENNReal.ofReal (expV v z) ∂(stdGaussian E) = 1 := by
  have h := lintegral_stdGaussian_add v (F := fun _ => 1) measurable_const
  simpa using h.symm

/-- The one-step integral of a product of two weights. -/
private lemma lintegral_expV_mul (u v : E) :
    ∫⁻ z, ENNReal.ofReal (expV u z * expV v z) ∂(stdGaussian E) = ENNReal.ofReal (Real.exp ⟪u, v⟫) := by
  have h : ∀ z, expV u z * expV v z = Real.exp ⟪u, v⟫ * expV (u + v) z := fun z => by
    simp only [expV, ← Real.exp_add, inner_add_left, norm_add_sq_real]
    congr 1; ring
  simp only [h, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (measurable_expV _).ennreal_ofReal, lintegral_expV, mul_one]

variable (E) in
/-- `T` steps of pure noise. -/
private noncomputable def noiseRun (T : ℕ) : Measure (Fin T → E) := meanRun 1 (fun _ _ => (0 : E)) (fun _ => measurable_const) T

/-- Condition on the history of the last step. -/
private lemma lintegral_run_succ {f : ∀ t : ℕ, (Fin t → E) → E} (hf : ∀ t, Measurable (f t)) (T : ℕ)
    {F : (Fin (T + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun 1 f hf (T + 1))
      = ∫⁻ h, ∫⁻ z, F (Fin.snoc (α := fun _ => E) h (f T h + z)) ∂(stdGaussian E) ∂(meanRun 1 f hf T) := by
  have hm : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 p.2) := hF.comp measurable_snoc
  rw [meanRun, adaptiveRun, lintegral_map hF measurable_snoc, Measure.lintegral_compProd hm]
  refine lintegral_congr fun h => ?_
  change ∫⁻ y, _ ∂((stdGaussian E).map fun z => f T h + ((1 : ℝ≥0) : ℝ) • z) = _
  simp only [NNReal.coe_one, one_smul]
  exact lintegral_map (f := fun y => F (Fin.snoc (α := fun _ => E) h y)) (hm.comp measurable_prodMk_left) (by fun_prop)

private lemma lintegral_noise_succ (T : ℕ) {F : (Fin (T + 1) → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(noiseRun E (T + 1))
      = ∫⁻ h, ∫⁻ z, F (Fin.snoc (α := fun _ => E) h z) ∂(stdGaussian E) ∂(noiseRun E T) := by
  have h := lintegral_run_succ (f := fun _ _ => (0 : E)) (fun _ => measurable_const) T hF
  simp only [zero_add] at h
  exact h

/-- The likelihood ratio of the run with the means `m` to pure noise. -/
private noncomputable def noiseLR (m : ∀ t : ℕ, (Fin t → E) → E) : ∀ T : ℕ, (Fin T → E) → ℝ
  | 0, _ => 1
  | T + 1, y => noiseLR m T (fun i => y i.castSucc) * expV (m T fun i => y i.castSucc) (y (Fin.last T))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma noiseLR_snoc (m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (h : Fin T → E) (z : E) :
    noiseLR m (T + 1) (Fin.snoc (α := fun _ => E) h z) = noiseLR m T h * expV (m T h) z := by
  simp only [noiseLR, Fin.snoc_castSucc, Fin.snoc_last]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma noiseLR_pos (m : ∀ t : ℕ, (Fin t → E) → E) (T : ℕ) (y : Fin T → E) : 0 < noiseLR m T y := by
  induction T with
  | zero => exact one_pos
  | succ T ih => exact mul_pos (ih _) (expV_pos _ _)

private lemma measurable_noiseLR {m : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t)) (T : ℕ) :
    Measurable (noiseLR m T) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have h1 : Measurable fun (y : Fin (T + 1) → E) (i : Fin T) => y i.castSucc := by fun_prop
    exact (ih.comp h1).mul (measurable_expV_uncurry.comp (((hm T).comp h1).prodMk (measurable_pi_apply _)))

/-- The change of the means under the integral. -/
private lemma lintegral_run_eq {m : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t)) (T : ℕ)
    {F : (Fin T → E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(meanRun 1 m hm T) = ∫⁻ y, ENNReal.ofReal (noiseLR m T y) * F y ∂(noiseRun E T) := by
  induction T with
  | zero => simp [noiseLR, noiseRun, meanRun, adaptiveRun]
  | succ T ih =>
    have hF' : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 p.2) := hF.comp measurable_snoc
    have hF'' : Measurable fun p : (Fin T → E) × E => F (Fin.snoc (α := fun _ => E) p.1 (m T p.1 + p.2)) :=
      hF.comp (measurable_snoc.comp (measurable_fst.prodMk (((hm T).comp measurable_fst).add measurable_snd)))
    rw [lintegral_run_succ hm T hF, ih hF''.lintegral_prod_right',
      lintegral_noise_succ T (F := fun y => ENNReal.ofReal (noiseLR m (T + 1) y) * F y)
        ((measurable_noiseLR hm _).ennreal_ofReal.mul hF)]
    refine lintegral_congr fun h => ?_
    simp only [noiseLR_snoc]
    rw [lintegral_stdGaussian_add (m T h) (F := fun z => F (Fin.snoc (α := fun _ => E) h z)) (hF'.comp measurable_prodMk_left),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (noiseLR_pos _ _ _).le, mul_assoc]

private lemma meanRun_eq_withDensity {m : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t)) (T : ℕ) :
    meanRun 1 m hm T = (noiseRun E T).withDensity fun y => ENNReal.ofReal (noiseLR m T y) := by
  ext S hS
  have h1 := lintegral_run_eq hm T (F := S.indicator 1) (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  rw [withDensity_apply _ hS, h1, ← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S <;> simp [hy]

/-- Integrate the last step of a product of two likelihood ratios. The weight `g` depends on the steps before. -/
private lemma lintegral_noiseLR_mul_succ {m m' : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) (T : ℕ) {g : (Fin T → E) → ℝ} (hg : Measurable g) (hg0 : ∀ h, 0 ≤ g h) :
    ∫⁻ y, ENNReal.ofReal (noiseLR m (T + 1) y * noiseLR m' (T + 1) y * g fun i => y i.castSucc) ∂(noiseRun E (T + 1))
      = ∫⁻ h, ENNReal.ofReal (noiseLR m T h * noiseLR m' T h * (g h * Real.exp ⟪m T h, m' T h⟫)) ∂(noiseRun E T) := by
  have h1 : Measurable fun (y : Fin (T + 1) → E) (i : Fin T) => y i.castSucc := by fun_prop
  rw [lintegral_noise_succ T
    (F := fun y => ENNReal.ofReal (noiseLR m (T + 1) y * noiseLR m' (T + 1) y * g fun i => y i.castSucc))
    (((measurable_noiseLR hm _).mul (measurable_noiseLR hm' _)).mul (hg.comp h1)).ennreal_ofReal]
  refine lintegral_congr fun h => ?_
  have h0 : 0 ≤ noiseLR m T h * noiseLR m' T h * g h :=
    mul_nonneg (mul_pos (noiseLR_pos _ _ _) (noiseLR_pos _ _ _)).le (hg0 h)
  simp only [noiseLR_snoc, Fin.snoc_castSucc]
  rw [← mul_assoc, ENNReal.ofReal_mul h0, ← lintegral_expV_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul h0]
  congr 1; ring

/-- The pair integral if the inner products of the means do not depend on the history. -/
private lemma lintegral_noiseLR_mul_const {m m' : ∀ t : ℕ, (Fin t → E) → E} (hm : ∀ t, Measurable (m t))
    (hm' : ∀ t, Measurable (m' t)) {c : ℕ → ℝ} (T : ℕ) (hc : ∀ t < T, ∀ h, ⟪m t h, m' t h⟫ = c t) :
    ∫⁻ y, ENNReal.ofReal (noiseLR m T y * noiseLR m' T y) ∂(noiseRun E T)
      = ENNReal.ofReal (Real.exp (∑ t ∈ range T, c t)) := by
  induction T with
  | zero => simp [noiseLR, noiseRun, meanRun, adaptiveRun]
  | succ T ih =>
    have h := lintegral_noiseLR_mul_succ hm hm' T (g := fun _ => 1) measurable_const fun _ => zero_le_one
    simp only [mul_one, one_mul, hc T T.lt_succ_self] at h
    rw [h]
    simp only [ENNReal.ofReal_mul (mul_pos (noiseLR_pos m T _) (noiseLR_pos m' T _)).le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ih fun t ht => hc t (by omega), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, sum_range_succ]

private lemma frusWith_eq_withDensity (x₁ : E) {x₂ : E → E} (h₂ : Measurable x₂) {x₃ : E → E → E}
    (h₃ : Measurable (Function.uncurry x₃)) :
    frusWith x₁ h₂ h₃ = (frusWithout E).withDensity fun y => ENNReal.ofReal
      ((noiseLR (frusMean₁ x₁) 3 y + noiseLR (frusMean₂ x₂) 3 y + noiseLR (frusMean₃ x₃) 3 y) / 3) := by
  have m₁ := (measurable_noiseLR (measurable_frusMean₁ x₁) 3).ennreal_ofReal
  have m₂ := (measurable_noiseLR (measurable_frusMean₂ h₂) 3).ennreal_ofReal
  have m₃ := (measurable_noiseLR (measurable_frusMean₃ h₃) 3).ennreal_ofReal
  rw [frusWith, meanRun_eq_withDensity, meanRun_eq_withDensity, meanRun_eq_withDensity,
    ← withDensity_add_left m₁, ← withDensity_add_left (m₁.add m₂), ← withDensity_smul _ ((m₁.add m₂).add m₃)]
  change (noiseRun E 3).withDensity _ = (noiseRun E 3).withDensity _
  congr 1
  funext y
  have p₁ := noiseLR_pos (frusMean₁ x₁) 3 y
  have p₂ := noiseLR_pos (frusMean₂ x₂) 3 y
  have p₃ := noiseLR_pos (frusMean₃ x₃) 3 y
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_add p₁.le p₂.le, ← ENNReal.ofReal_add (by positivity) p₃.le, div_eq_inv_mul,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma frusWith_ac (x₁ : E) {x₂ : E → E} (h₂ : Measurable x₂) {x₃ : E → E → E}
    (h₃ : Measurable (Function.uncurry x₃)) : frusWith x₁ h₂ h₃ ≪ frusWithout E := by
  rw [frusWith_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

private lemma ofReal_nine {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    ENNReal.ofReal ((a + b + c + 2 * (d + e + f)) / 9)
      = ENNReal.ofReal (1 / 9) * (ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c
        + ENNReal.ofReal 2 * (ENNReal.ofReal d + ENNReal.ofReal e + ENNReal.ofReal f)) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) hc, ← ENNReal.ofReal_add hd he,
    ← ENNReal.ofReal_add (by positivity) hf, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The moment of order 2 is the mean of the nine pair integrals. -/
private lemma frusWith_moment (x₁ : E) {x₂ : E → E} (h₂ : Measurable x₂) {x₃ : E → E → E}
    (h₃ : Measurable (Function.uncurry x₃)) {a₁₁ a₂₂ a₃₃ a₁₂ a₁₃ a₂₃ : ℝ}
    (p₁₁ : 0 ≤ a₁₁) (p₂₂ : 0 ≤ a₂₂) (p₃₃ : 0 ≤ a₃₃) (p₁₂ : 0 ≤ a₁₂) (p₁₃ : 0 ≤ a₁₃) (p₂₃ : 0 ≤ a₂₃)
    (e₁₁ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₁ x₁) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₁₁)
    (e₂₂ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₂ x₂) 3 y * noiseLR (frusMean₂ x₂) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₂₂)
    (e₃₃ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₃ x₃) 3 y * noiseLR (frusMean₃ x₃) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₃₃)
    (e₁₂ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₂ x₂) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₁₂)
    (e₁₃ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₃ x₃) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₁₃)
    (e₂₃ : ∫⁻ y, ENNReal.ofReal (noiseLR (frusMean₂ x₂) 3 y * noiseLR (frusMean₃ x₃) 3 y) ∂(noiseRun E 3) = ENNReal.ofReal a₂₃) :
    ∫⁻ y, (frusWith x₁ h₂ h₃).rnDeriv (frusWithout E) y ^ (2 : ℝ) ∂(frusWithout E)
      = ENNReal.ofReal ((a₁₁ + a₂₂ + a₃₃ + 2 * (a₁₂ + a₁₃ + a₂₃)) / 9) := by
  have m₁ := measurable_noiseLR (measurable_frusMean₁ x₁) 3
  have m₂ := measurable_noiseLR (measurable_frusMean₂ h₂) 3
  have m₃ := measurable_noiseLR (measurable_frusMean₃ h₃) 3
  have : IsProbabilityMeasure (frusWithout E) := isProbabilityMeasure_meanRun _ _ _ _
  have hd : (frusWith x₁ h₂ h₃).rnDeriv (frusWithout E) =ᵐ[frusWithout E] fun y => ENNReal.ofReal
      ((noiseLR (frusMean₁ x₁) 3 y + noiseLR (frusMean₂ x₂) 3 y + noiseLR (frusMean₃ x₃) 3 y) / 3) := by
    rw [frusWith_eq_withDensity x₁ h₂ h₃]
    exact Measure.rnDeriv_withDensity _ (((m₁.add m₂).add m₃).div_const 3).ennreal_ofReal
  rw [lintegral_congr_ae (hd.mono fun y hy => by rw [hy])]
  change ∫⁻ y, _ ∂(noiseRun E 3) = _
  have key : ∀ y, ENNReal.ofReal ((noiseLR (frusMean₁ x₁) 3 y + noiseLR (frusMean₂ x₂) 3 y + noiseLR (frusMean₃ x₃) 3 y) / 3) ^ (2 : ℝ)
      = ENNReal.ofReal (1 / 9) * (ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₁ x₁) 3 y)
        + ENNReal.ofReal (noiseLR (frusMean₂ x₂) 3 y * noiseLR (frusMean₂ x₂) 3 y)
        + ENNReal.ofReal (noiseLR (frusMean₃ x₃) 3 y * noiseLR (frusMean₃ x₃) 3 y)
        + ENNReal.ofReal 2 * (ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₂ x₂) 3 y)
          + ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₃ x₃) 3 y)
          + ENNReal.ofReal (noiseLR (frusMean₂ x₂) 3 y * noiseLR (frusMean₃ x₃) 3 y))) := by
    intro y
    have p₁ := noiseLR_pos (frusMean₁ x₁) 3 y
    have p₂ := noiseLR_pos (frusMean₂ x₂) 3 y
    have p₃ := noiseLR_pos (frusMean₃ x₃) 3 y
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ofReal_nine (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)]
    congr 1
    rw [Real.rpow_two]; ring
  simp only [key]
  have mm : ∀ {f g : (Fin 3 → E) → ℝ}, Measurable f → Measurable g → Measurable fun y => ENNReal.ofReal (f y * g y) :=
    fun hf hg => (hf.mul hg).ennreal_ofReal
  have hs : Measurable fun y => ENNReal.ofReal 2 * (ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₂ x₂) 3 y)
      + ENNReal.ofReal (noiseLR (frusMean₁ x₁) 3 y * noiseLR (frusMean₃ x₃) 3 y)
      + ENNReal.ofReal (noiseLR (frusMean₂ x₂) 3 y * noiseLR (frusMean₃ x₃) 3 y)) :=
    (((mm m₁ m₂).add (mm m₁ m₃)).add (mm m₂ m₃)).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right _ hs, lintegral_add_right _ (mm m₃ m₃),
    lintegral_add_right _ (mm m₂ m₂), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (mm m₂ m₃),
    lintegral_add_right _ (mm m₁ m₃), e₁₁, e₂₂, e₃₃, e₁₂, e₁₃, e₂₃, ofReal_nine p₁₁ p₂₂ p₃₃ p₁₂ p₁₃ p₂₃]

end Density

/-- The sum of the three diagonal terms for inputs of norm 1. -/
noncomputable def frusDiag : ℝ := Real.exp (9 / 4) + Real.exp (5 / 4) + Real.exp 1

/-- An upper bound for the moment of each fixed input sequence (numerically 2.7539). -/
noncomputable def frusFixedBound : ℝ := (frusDiag + 2 * (Real.exp (3 / 4) + Real.exp (1 / 2) + Real.exp (-(1 / 4)))) / 9

/-- The moment of the adaptive policy (numerically 2.8043). -/
noncomputable def frusAdaptValue : ℝ :=
  (frusDiag + 2 * (Real.exp (3 / 4) + 2 * (Real.exp (1 / 2) * Phi (1 / 2) + Real.exp (-(1 / 2)) * (1 - Phi (1 / 2))))) / 9

/-- **The moment of a fixed input sequence**, in each dimension. The exponents are the entries of `Cᵀ C` times the inner products. -/
theorem frus_fixed_moment (x₁ x₂ x₃ : E) :
    ∫⁻ y, (frusFixed x₁ x₂ x₃).rnDeriv (frusWithout E) y ^ (2 : ℝ) ∂(frusWithout E)
      = ENNReal.ofReal ((Real.exp (9 / 4 * ‖x₁‖ ^ 2) + Real.exp (5 / 4 * ‖x₂‖ ^ 2) + Real.exp (‖x₃‖ ^ 2)
          + 2 * (Real.exp (-(3 / 4) * ⟪x₁, x₂⟫) + Real.exp (1 / 2 * ⟪x₁, x₃⟫) + Real.exp (1 / 2 * ⟪x₂, x₃⟫))) / 9) := by
  have m₁ := measurable_frusMean₁ x₁
  have m₂ := measurable_frusMean₂ (x₂ := fun _ => x₂) measurable_const
  have m₃ := measurable_frusMean₃ (x₃ := fun _ _ => x₃) measurable_const
  refine frusWith_moment x₁ _ _ (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (Real.exp_pos _).le ?_ ?_ ?_ ?_ ?_ ?_
  · rw [lintegral_noiseLR_mul_const m₁ m₁ (c := fun t => match t with
      | 0 | 1 => ‖x₁‖ ^ 2 | _ => 1 / 4 * ‖x₁‖ ^ 2) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₁, norm_smul] <;> ring
  · rw [lintegral_noiseLR_mul_const m₂ m₂ (c := fun t => match t with
      | 0 => 0 | 1 => ‖x₂‖ ^ 2 | _ => 1 / 4 * ‖x₂‖ ^ 2) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₂, norm_smul] <;> ring
  · rw [lintegral_noiseLR_mul_const m₃ m₃ (c := fun t => match t with
      | 0 | 1 => 0 | _ => ‖x₃‖ ^ 2) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₃]
  · rw [lintegral_noiseLR_mul_const m₁ m₂ (c := fun t => match t with
      | 0 => 0 | 1 => -⟪x₁, x₂⟫ | _ => 1 / 4 * ⟪x₁, x₂⟫) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₁, frusMean₂, real_inner_smul_left, real_inner_smul_right] <;> ring
  · rw [lintegral_noiseLR_mul_const m₁ m₃ (c := fun t => match t with
      | 0 | 1 => 0 | _ => 1 / 2 * ⟪x₁, x₃⟫) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₁, frusMean₃, real_inner_smul_left]
  · rw [lintegral_noiseLR_mul_const m₂ m₃ (c := fun t => match t with
      | 0 | 1 => 0 | _ => 1 / 2 * ⟪x₂, x₃⟫) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; ring
    · interval_cases t <;> simp [frusMean₂, frusMean₃, real_inner_smul_left]

/-- The bound for the three pair terms as a statement on real numbers. -/
private lemma pair_exp_le {A D G : ℝ} (hA : A ≤ 1) (hD : D ≤ 1) (hG : G ≤ 1) (hS : A + D + G ≤ 3 / 2) :
    Real.exp (3 / 4 * A) + Real.exp (1 / 2 * D) + Real.exp (1 / 2 * G)
      ≤ Real.exp (3 / 4) + Real.exp (1 / 2) + Real.exp (-(1 / 4)) := by
  -- move the sum `D + G` to one of the two exponentials
  have h1 : Real.exp (1 / 2 * D) + Real.exp (1 / 2 * G) ≤ Real.exp (1 / 2) + Real.exp ((D + G - 1) / 2) := by
    have a : Real.exp (1 / 2 * D) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have b : Real.exp ((G - 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have c : Real.exp (1 / 2) * Real.exp ((G - 1) / 2) = Real.exp (1 / 2 * G) := by rw [← Real.exp_add]; congr 1; ring
    have d : Real.exp (1 / 2 * D) * Real.exp ((G - 1) / 2) = Real.exp ((D + G - 1) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)]
  have h2 : Real.exp (-(3 / 8)) ≤ Real.exp (-(1 / 4)) := Real.exp_le_exp.2 (by norm_num)
  have h3 : Real.exp (1 / 2) ≤ Real.exp (3 / 4) := Real.exp_le_exp.2 (by norm_num)
  rcases le_total (-(1 / 2)) A with h | h
  · -- convexity on `[-1/2, 1]`
    have h4 : Real.exp ((D + G - 1) / 2) ≤ Real.exp (1 / 4 - A / 2) := Real.exp_le_exp.2 (by linarith)
    have t0 : 0 ≤ (2 * A + 1) / 3 := by linarith
    have t1 : 0 ≤ (2 - 2 * A) / 3 := by linarith
    have c1 := convexOn_exp.2 (Set.mem_univ (-(3 / 8) : ℝ)) (Set.mem_univ (3 / 4 : ℝ)) t1 t0 (by ring)
    have c2 := convexOn_exp.2 (Set.mem_univ (1 / 2 : ℝ)) (Set.mem_univ (-(1 / 4) : ℝ)) t1 t0 (by ring)
    simp only [smul_eq_mul] at c1 c2
    rw [show (2 - 2 * A) / 3 * (-(3 / 8)) + (2 * A + 1) / 3 * (3 / 4) = 3 / 4 * A by ring] at c1
    rw [show (2 - 2 * A) / 3 * (1 / 2) + (2 * A + 1) / 3 * (-(1 / 4)) = 1 / 4 - A / 2 by ring] at c2
    nlinarith [mul_le_mul_of_nonneg_left h2 t1, mul_le_mul_of_nonneg_left h3 t1]
  · have h4 : Real.exp (3 / 4 * A) ≤ Real.exp (-(3 / 8)) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp ((D + G - 1) / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    linarith

/-- The bound for the pair terms: `‖x₁ + x₂ - x₃‖² ≥ 0` and convexity. -/
theorem frus_fixed_le {x₁ x₂ x₃ : E} (h₁ : ‖x₁‖ ≤ 1) (h₂ : ‖x₂‖ ≤ 1) (h₃ : ‖x₃‖ ≤ 1) :
    (Real.exp (9 / 4 * ‖x₁‖ ^ 2) + Real.exp (5 / 4 * ‖x₂‖ ^ 2) + Real.exp (‖x₃‖ ^ 2)
      + 2 * (Real.exp (-(3 / 4) * ⟪x₁, x₂⟫) + Real.exp (1 / 2 * ⟪x₁, x₃⟫) + Real.exp (1 / 2 * ⟪x₂, x₃⟫))) / 9
      ≤ frusFixedBound := by
  have s₁ : ‖x₁‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₁
  have s₂ : ‖x₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₂
  have s₃ : ‖x₃‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h₃
  have d₁ : Real.exp (9 / 4 * ‖x₁‖ ^ 2) ≤ Real.exp (9 / 4) := Real.exp_le_exp.2 (by linarith)
  have d₂ : Real.exp (5 / 4 * ‖x₂‖ ^ 2) ≤ Real.exp (5 / 4) := Real.exp_le_exp.2 (by linarith)
  have d₃ : Real.exp (‖x₃‖ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.2 s₃
  have cs : ∀ {u v : E}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → |⟪u, v⟫| ≤ 1 := fun {u v} hu hv =>
    (abs_real_inner_le_norm u v).trans ((mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hS : -⟪x₁, x₂⟫ + ⟪x₁, x₃⟫ + ⟪x₂, x₃⟫ ≤ 3 / 2 := by
    have h := sq_nonneg ‖x₁ + x₂ - x₃‖
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left] at h
    linarith
  have hp := pair_exp_le (neg_le.1 (abs_le.1 (cs h₁ h₂)).1) (abs_le.1 (cs h₁ h₃)).2 (abs_le.1 (cs h₂ h₃)).2 hS
  rw [show 3 / 4 * -⟪x₁, x₂⟫ = -(3 / 4) * ⟪x₁, x₂⟫ by ring] at hp
  rw [frusFixedBound, frusDiag]
  linarith

private lemma frusFixedBound_pos : 0 < frusFixedBound := by
  unfold frusFixedBound frusDiag; positivity

/-- **Each fixed input sequence** has a Rényi divergence of order 2 of at most `log frusFixedBound`. -/
theorem frus_fixed_renyi {x₁ x₂ x₃ : E} (h₁ : ‖x₁‖ ≤ 1) (h₂ : ‖x₂‖ ≤ 1) (h₃ : ‖x₃‖ ≤ 1) :
    RenyiLE 2 (Real.log frusFixedBound) (frusFixed x₁ x₂ x₃) (frusWithout E) := by
  refine ⟨frusWith_ac _ _ _, ?_⟩
  rw [frus_fixed_moment, show ((2 : ℝ) - 1) * Real.log frusFixedBound = Real.log frusFixedBound by ring,
    Real.exp_log frusFixedBound_pos]
  exact ENNReal.ofReal_le_ofReal (frus_fixed_le h₁ h₂ h₃)

/-- The adaptive policy for the third input: a test of the first output. -/
noncomputable def frusPolicy (y₁ _y₂ : ℝ) : ℝ := if 1 / 2 ≤ y₁ then 1 else -1

theorem measurable_frusPolicy : Measurable (Function.uncurry frusPolicy) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const

theorem abs_frusPolicy (y₁ y₂ : ℝ) : |frusPolicy y₁ y₂| = 1 := by
  unfold frusPolicy; split_ifs <;> simp

/-- The outputs with the record for the adaptive policy `x₁ = 1`, `x₂ = -1`, `x₃ = frusPolicy`. -/
noncomputable def frusAdapt : Measure (Fin 3 → ℝ) :=
  frusWith (1 : ℝ) (x₂ := fun _ => -1) measurable_const measurable_frusPolicy

private lemma stdGaussian_real' : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := isoGaussian_map_inner (E := ℝ) 1 (e := 1) (by simp)
  simpa [isoGaussian] using h

/-- The mean of a function of the policy after a shift by `v` of the first output. -/
private lemma lintegral_policy (v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ z, ENNReal.ofReal (expV v z * if 1 / 2 ≤ z then a else b) ∂(stdGaussian ℝ)
      = ENNReal.ofReal (a * (1 - Phi (1 / 2 - v)) + b * Phi (1 / 2 - v)) := by
  have hF : Measurable fun z : ℝ => ENNReal.ofReal (if 1 / 2 ≤ z then a else b) :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).ennreal_ofReal
  simp only [ENNReal.ofReal_mul (expV_pos v _).le]
  rw [← lintegral_stdGaussian_add v hF, stdGaussian_real']
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hs : MeasurableSet (Set.Iio (1 / 2 - v)) := measurableSet_Iio
  have hP : gaussianReal 0 1 (Set.Iio (1 / 2 - v)) = ENNReal.ofReal (Phi (1 / 2 - v)) := by
    rw [Phi, ofReal_measureReal, measure_congr Iio_ae_eq_Iic]
  have hP' : gaussianReal 0 1 (Set.Iio (1 / 2 - v))ᶜ = ENNReal.ofReal (1 - Phi (1 / 2 - v)) := by
    rw [prob_compl_eq_one_sub hs, hP, ENNReal.ofReal_sub _ (Phi_pos _).le, ENNReal.ofReal_one]
  have p0 := (Phi_pos (1 / 2 - v)).le
  have p1 := sub_nonneg.2 (Phi_lt_one (1 / 2 - v)).le
  rw [← lintegral_add_compl _ hs, setLIntegral_congr_fun hs (g := fun _ => ENNReal.ofReal b) fun z hz => ?_,
    setLIntegral_congr_fun hs.compl (g := fun _ => ENNReal.ofReal a) fun z hz => ?_, setLIntegral_const, setLIntegral_const, hP, hP',
    ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  · have : 1 / 2 ≤ v + z := by have := not_lt.1 fun h => hz (Set.mem_Iio.2 h); linarith
    simp only [ite_eq_left this]
  · have : ¬ 1 / 2 ≤ v + z := by have := Set.mem_Iio.1 hz; linarith
    simp only [ite_eq_right this]

/-- The pair integral of a mode with constant means and mode 3 with the policy. -/
private lemma lintegral_policy_pair {m : ∀ t : ℕ, (Fin t → ℝ) → ℝ} (hm : ∀ t, Measurable (m t)) {u c : ℝ}
    (h0 : ∀ h, m 0 h = u) (h2 : ∀ h, m 2 h = c) :
    ∫⁻ y, ENNReal.ofReal (noiseLR m 3 y * noiseLR (frusMean₃ frusPolicy) 3 y) ∂(noiseRun ℝ 3)
      = ENNReal.ofReal (Real.exp c * (1 - Phi (1 / 2 - u)) + Real.exp (-c) * Phi (1 / 2 - u)) := by
  have m₃ := measurable_frusMean₃ measurable_frusPolicy
  let k : (Fin 1 → ℝ) → ℝ := fun h => if 1 / 2 ≤ h 0 then Real.exp c else Real.exp (-c)
  have hk : Measurable k :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0)) measurable_const measurable_const
  have hk0 : ∀ h, 0 ≤ k h := fun h => by simp only [k]; split_ifs <;> positivity
  -- the third step
  have s3 := lintegral_noiseLR_mul_succ hm m₃ 2 (g := fun _ => 1) measurable_const fun _ => zero_le_one
  have e3 : ∀ h : Fin 2 → ℝ, (1 : ℝ) * Real.exp ⟪m 2 h, frusMean₃ frusPolicy 2 h⟫ = k fun i => h i.castSucc := fun h => by
    change 1 * Real.exp ⟪m 2 h, frusPolicy (h 0) (h 1)⟫ = if 1 / 2 ≤ h 0 then Real.exp c else Real.exp (-c)
    rw [h2, one_mul, frusPolicy]
    split_ifs <;> simp
  simp only [e3, mul_one] at s3
  -- the second step
  have s2 := lintegral_noiseLR_mul_succ hm m₃ 1 hk hk0
  have e2 : ∀ h : Fin 1 → ℝ, Real.exp ⟪m 1 h, frusMean₃ frusPolicy 1 h⟫ = 1 := fun h => by simp [frusMean₃]
  simp only [e2, mul_one] at s2
  -- the first step
  have hF : Measurable fun h => ENNReal.ofReal (noiseLR m 1 h * noiseLR (frusMean₃ frusPolicy) 1 h * k h) :=
    (((measurable_noiseLR hm 1).mul (measurable_noiseLR m₃ 1)).mul hk).ennreal_ofReal
  rw [s3, s2, lintegral_noise_succ 0 hF, ← lintegral_policy u _ _ (Real.exp_pos _).le (Real.exp_pos _).le]
  have e1 : ∀ (h : Fin 0 → ℝ) (z : ℝ), noiseLR m 1 (Fin.snoc (α := fun _ => ℝ) h z)
      * noiseLR (frusMean₃ frusPolicy) 1 (Fin.snoc (α := fun _ => ℝ) h z) * k (Fin.snoc (α := fun _ => ℝ) h z)
      = expV u z * if 1 / 2 ≤ z then Real.exp c else Real.exp (-c) := fun h z => by
    have : (Fin.snoc (α := fun _ => ℝ) h z : Fin 1 → ℝ) 0 = z := Fin.snoc_last (α := fun _ => ℝ) z h
    simp only [k, this, noiseLR_snoc, h0]
    simp [noiseLR, frusMean₃, expV]
  simp only [e1]
  rw [lintegral_const, noiseRun, measure_univ, mul_one]

/-- **The moment of the adaptive policy.** -/
theorem frus_adapt_moment :
    ∫⁻ y, frusAdapt.rnDeriv (frusWithout ℝ) y ^ (2 : ℝ) ∂(frusWithout ℝ) = ENNReal.ofReal frusAdaptValue := by
  have m₁ := measurable_frusMean₁ (1 : ℝ)
  have m₂ := measurable_frusMean₂ (x₂ := fun _ => (-1 : ℝ)) measurable_const
  have m₃ := measurable_frusMean₃ measurable_frusPolicy
  have hP0 := (Phi_pos (1 / 2)).le
  have hP1 := sub_nonneg.2 (Phi_lt_one (1 / 2)).le
  have hv : 0 ≤ Real.exp (1 / 2) * Phi (1 / 2) + Real.exp (-(1 / 2)) * (1 - Phi (1 / 2)) := by positivity
  have hneg : Phi (1 / 2 - 1) = 1 - Phi (1 / 2) := by rw [← Phi_neg]; norm_num
  refine (frusWith_moment (1 : ℝ) _ measurable_frusPolicy (Real.exp_pos (9 / 4)).le (Real.exp_pos (5 / 4)).le (Real.exp_pos 1).le
    (Real.exp_pos (3 / 4)).le hv hv ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · rw [lintegral_noiseLR_mul_const m₁ m₁ (c := fun t => match t with
      | 0 | 1 => 1 | _ => 1 / 4) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; norm_num
    · interval_cases t <;> norm_num [frusMean₁]
  · rw [lintegral_noiseLR_mul_const m₂ m₂ (c := fun t => match t with
      | 0 => 0 | 1 => 1 | _ => 1 / 4) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; norm_num
    · interval_cases t <;> norm_num [frusMean₂]
  · rw [lintegral_noiseLR_mul_const m₃ m₃ (c := fun t => match t with
      | 0 | 1 => 0 | _ => 1) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; norm_num
    · interval_cases t
      · simp [frusMean₃]
      · simp [frusMean₃]
      · simp only [frusMean₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_frusPolicy, one_pow]
  · rw [lintegral_noiseLR_mul_const m₁ m₂ (c := fun t => match t with
      | 0 => 0 | 1 => 1 | _ => -(1 / 4)) 3 fun t ht h => ?_]
    · congr 2; simp only [sum_range_succ, sum_range_zero]; norm_num
    · interval_cases t <;> norm_num [frusMean₁, frusMean₂]
  · rw [lintegral_policy_pair m₁ (u := 1) (c := 1 / 2) (fun _ => rfl) (fun _ => by simp [frusMean₁]), hneg]
    congr 1; ring
  · rw [lintegral_policy_pair m₂ (u := 0) (c := -(1 / 2)) (fun _ => rfl) (fun _ => by simp [frusMean₂]), sub_zero, neg_neg]
    congr 1; ring
  · congr 1; rw [frusAdaptValue, frusDiag]; ring

/-- A lower bound for `Phi (1/2)` (the value is about 0.6915). -/
private lemma Phi_half_ge : 1 / 2 + 7 / 48 ≤ Phi (1 / 2) := by
  have h0 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Phi phi (by norm_num : (0 : ℝ) < 1 / 2) continuous_Phi.continuousOn
    fun x _ => hasDerivAt_Phi x
  have h1 : 7 / 24 ≤ phi c := by
    have hs : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
    have hs0 : 0 < √(2 * Real.pi) := by positivity
    have hi : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by rw [one_div]; exact inv_anti₀ hs0 hs
    have he : 7 / 8 ≤ Real.exp (-c ^ 2 / 2) := by
      have := Real.add_one_le_exp (-c ^ 2 / 2)
      nlinarith [hc.1, hc.2]
    rw [phi_eq]
    calc (7 / 24 : ℝ) = 1 / 3 * (7 / 8) := by norm_num
      _ ≤ _ := mul_le_mul hi he (by norm_num) (by positivity)
  rw [h, h0, le_div_iff₀ (by norm_num)] at h1
  linarith

/-- The adaptive value is larger than the bound for fixed sequences. -/
theorem frusFixedBound_lt_adaptValue : frusFixedBound < frusAdaptValue := by
  have hP := Phi_half_ge
  -- `a = exp (-1/4)`: `a - a² ≤ 1/4`
  have ha : Real.exp (-(1 / 2)) = Real.exp (-(1 / 4)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (-(1 / 4)) - Real.exp (-(1 / 2)) ≤ 1 / 4 := by
    rw [ha]; nlinarith [sq_nonneg (Real.exp (-(1 / 4)) - 1 / 2)]
  have h2 : 13 / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h3 : Real.exp (-(1 / 2)) ≤ 8 / 13 := by
    rw [Real.exp_neg, show (8 / 13 : ℝ) = (13 / 8)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h2
  have h4 : 1 / 4 < (Real.exp (1 / 2) - Real.exp (-(1 / 2))) * (2 * Phi (1 / 2) - 1) :=
    calc (1 / 4 : ℝ) < (13 / 8 - 8 / 13) * (7 / 24) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  unfold frusFixedBound frusAdaptValue
  linarith

/-- **The adaptive policy is outside the bound of all fixed sequences.** -/
theorem frus_adapt_not_renyi : ¬ RenyiLE 2 (Real.log frusFixedBound) frusAdapt (frusWithout ℝ) := by
  rintro ⟨-, h⟩
  rw [frus_adapt_moment, show ((2 : ℝ) - 1) * Real.log frusFixedBound = Real.log frusFixedBound by ring,
    Real.exp_log frusFixedBound_pos, ENNReal.ofReal_le_ofReal_iff frusFixedBound_pos.le] at h
  exact absurd h (not_le.2 frusFixedBound_lt_adaptValue)

end DPLean
