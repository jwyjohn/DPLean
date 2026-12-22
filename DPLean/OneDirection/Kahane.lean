import DPLean.OneDirection.Probit
import DPLean.OneDirection.RandomShift
import DPLean.Core.GaussianMulti

/-!
# Kahane's convexity inequality for finite Gaussian mixtures

Let `a j` and `b j` be two finite families of shifts with `⟪a i, a j⟫ ≤ ⟪b i, b j⟫` for all
`i, j`, and let the weights be nonnegative. The file compares the call and put prices of
`mixLR p a` and `mixLR p b` for each real strike: the family with the larger inner products has the
larger price. If the weights have the sum `1`, `mixLR` is a likelihood ratio, and the result is a
comparison in the convex order. (J.-P. Kahane, *Une inégalité du type de Slepian et
Gordon sur les processus gaussiens*, 1986.)

In private training: for a comparison with centred noise, the worst case for a group of units is
the case in which all the contributions of the group point in the same direction.

The proof uses the path `cos θ • a j + sin θ • b j` in the product space, but no derivative and
no integration by parts. For a small step of the path, the tangent inequality of a smooth convex
payoff and two translations of the Gaussian show that the price loses at most `C h²` in a step of
length `h` (`softCall_step`). The sum of the losses goes to `0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace DPLean

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The likelihood ratio of the mixture `∑ j, p j • N(a j, I)` to `N(0, I)`, if the weights `p j`
are nonnegative with the sum `1`. -/
noncomputable def mixLR {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) (x : E) : ℝ :=
  ∑ j, p j * Real.exp (⟪a j, x⟫ - ‖a j‖ ^ 2 / 2)

/-! ### Translation of the standard Gaussian -/

/-- The density of the standard Gaussian moved by `v`. -/
private noncomputable def expV (v x : E) : ℝ := Real.exp (⟪v, x⟫ - ‖v‖ ^ 2 / 2)

private lemma measurable_expV (v : E) : Measurable (expV v) := by
  unfold expV; fun_prop

private lemma measurable_ofReal_expV (v : E) : Measurable fun x => ENNReal.ofReal (expV v x) :=
  (measurable_expV v).ennreal_ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma expV_pos (v x : E) : 0 < expV v x := Real.exp_pos _

/-- **Cameron–Martin** for the standard Gaussian: the translate by `v` has the density
`exp (⟪v, x⟫ - ‖v‖² / 2)`. -/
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

private lemma integrable_expV (v : E) : Integrable (expV v) (stdGaussian E) := by
  refine ⟨(measurable_expV v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (expV_pos v x).le),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← stdGaussian_map_add]
  exact measure_lt_top _ _

private lemma integral_expV (v : E) : ∫ x, expV v x ∂(stdGaussian E) = 1 := by
  have h := integral_mul_expV v (f := fun _ => (1 : ℝ)) measurable_const
  simpa using h

private lemma measurable_mixLR {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) :
    Measurable (mixLR p a) := by
  unfold mixLR; fun_prop

theorem integrable_mixLR {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) :
    Integrable (mixLR p a) (stdGaussian E) :=
  integrable_finsetSum _ fun j _ => (integrable_expV (a j)).const_mul (p j)

theorem integral_mixLR {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) :
    ∫ x, mixLR p a x ∂(stdGaussian E) = ∑ j, p j := by
  have h := integral_finsetSum (μ := stdGaussian E) (f := fun j x => p j * expV (a j) x)
    Finset.univ fun j _ => (integrable_expV (a j)).const_mul (p j)
  simp only [integral_const_mul, integral_expV, mul_one] at h
  exact h

/-! ### A smooth call payoff -/

/-- The slope of the smooth payoff: `0` below `c`, `1` above `c + η`, linear between. -/
private noncomputable def ramp (c η z : ℝ) : ℝ := max 0 (min 1 ((z - c) / η))

/-- The smooth call payoff, `sup_{t ∈ [0,1]} (t (z - c) - η t² / 2)`. -/
private noncomputable def softCall (c η z : ℝ) : ℝ :=
  ramp c η z * (z - c) - η * ramp c η z ^ 2 / 2

section Soft

variable {c η : ℝ}

private lemma measurable_ramp : Measurable (ramp c η) := by unfold ramp; fun_prop

private lemma measurable_softCall : Measurable (softCall c η) := by
  unfold softCall
  exact (measurable_ramp.mul (by fun_prop)).sub
    (((measurable_ramp.pow_const 2).const_mul η).div_const 2)

private lemma ramp_nonneg (z : ℝ) : 0 ≤ ramp c η z := le_max_left _ _

private lemma ramp_le_one (z : ℝ) : ramp c η z ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma ramp_mono (hη : 0 < η) : Monotone (ramp c η) := by
  intro x y hxy; unfold ramp; gcongr

/-- The slope is Lipschitz with the constant `1 / η`. -/
private lemma ramp_sub_le (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    ramp c η y - ramp c η x ≤ (y - x) / η := by
  have h1 : (y - c) / η = (x - c) / η + (y - x) / η := by ring
  have h2 : 0 ≤ (y - x) / η := div_nonneg (by linarith) hη.le
  unfold ramp
  rw [h1]
  generalize (x - c) / η = u at *
  generalize (y - x) / η = w at *
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The three cases of the slope. -/
private lemma ramp_cases (hη : 0 < η) (z : ℝ) :
    (ramp c η z = 0 ∧ z - c ≤ 0) ∨ (ramp c η z = 1 ∧ η ≤ z - c) ∨
      (η * ramp c η z = z - c) := by
  unfold ramp
  rcases le_total ((z - c) / η) 0 with h | h
  · left
    refine ⟨max_eq_left ((min_le_right _ _).trans h), ?_⟩
    rw [div_le_iff₀ hη] at h; linarith
  · rcases le_total 1 ((z - c) / η) with h' | h'
    · right; left
      refine ⟨by rw [min_eq_left h', max_eq_right zero_le_one], ?_⟩
      rw [le_div_iff₀ hη] at h'; linarith
    · right; right
      rw [min_eq_right h', max_eq_right h, mul_div_cancel₀ _ hη.ne']

/-- The tangent inequality: the smooth payoff is convex with slope `ramp`. -/
private lemma softCall_tangent (hη : 0 < η) (x y : ℝ) :
    softCall c η x + ramp c η x * (y - x) ≤ softCall c η y := by
  have h0 := ramp_nonneg (c := c) (η := η) x
  have h1 := ramp_le_one (c := c) (η := η) x
  unfold softCall
  generalize ramp c η x = t at *
  rcases ramp_cases (c := c) hη y with ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · rw [h]; nlinarith [mul_nonneg h0 (neg_nonneg.2 h'), mul_nonneg hη.le (sq_nonneg t)]
  · rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h'),
      mul_nonneg hη.le (sq_nonneg (1 - t))]
  · have hyx : y - x = (y - c) - (x - c) := by ring
    rw [hyx, ← h]; nlinarith [mul_nonneg hη.le (sq_nonneg (ramp c η y - t))]

private lemma softCall_le (hη : 0 < η) (z : ℝ) : softCall c η z ≤ max (z - c) 0 := by
  have h0 := ramp_nonneg (c := c) (η := η) z
  have h1 := ramp_le_one (c := c) (η := η) z
  unfold softCall
  have h2 : ramp c η z * (z - c) ≤ max (z - c) 0 := by
    rcases le_total (z - c) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h h1).trans (le_max_left _ _)
  nlinarith [mul_nonneg hη.le (sq_nonneg (ramp c η z))]

private lemma le_softCall (hη : 0 < η) (z : ℝ) : max (z - c) 0 - η / 2 ≤ softCall c η z := by
  unfold softCall
  rcases ramp_cases (c := c) hη z with ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · rw [h, max_eq_right h']; linarith
  · rw [h, max_eq_left (by linarith)]; linarith
  · have h0 := ramp_nonneg (c := c) (η := η) z
    rw [← h, max_eq_left (mul_nonneg hη.le h0)]
    nlinarith [mul_nonneg hη.le (sq_nonneg (1 - ramp c η z))]

private lemma integrable_mixCall {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) (c : ℝ) :
    Integrable (fun x => max (mixLR p a x - c) 0) (stdGaussian E) :=
  ((integrable_mixLR p a).sub (integrable_const c)).pos_part

private lemma integrable_softCall (hη : 0 < η) {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) :
    Integrable (fun x => softCall c η (mixLR p a x)) (stdGaussian E) := by
  refine ((integrable_mixCall p a c).add (integrable_const (η / 2))).mono'
    (measurable_softCall.comp (measurable_mixLR p a)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h2 := softCall_le (c := c) hη (mixLR p a x)
  have h3 := le_softCall (c := c) hη (mixLR p a x)
  have h4 := le_max_right (mixLR p a x - c) 0
  simp only [Pi.add_apply]
  constructor <;> linarith

end Soft

/-! ### One small step of the interpolation -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mixLR_add {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) (v x : E) :
    mixLR p a (v + x) = ∑ i, p i * Real.exp ⟪a i, v⟫ * expV (a i) x := by
  unfold mixLR expV
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_right, mul_assoc, ← Real.exp_add, add_sub_assoc]

private lemma integrable_mul_expV (v : E) {f : E → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Integrable (fun x => f x * expV v x) (stdGaussian E) :=
  (integrable_expV v).bdd_mul hf.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)

/-- If `⟪a i, a' j⟫ ≥ ⟪a i, a j⟫ - δ` for all `i, j`, then the smooth call price of `a'` is at
least the price of `a`, up to an error of order `δ`. The proof uses the tangent inequality and
two translations; it uses no derivative. -/
private lemma softCall_step {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    {a a' : J → E} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, ⟪a i, a j⟫ - δ ≤ ⟪a i, a' j⟫) (c : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫ x, softCall c η (mixLR p a x) ∂(stdGaussian E)
        - δ / η * ∑ j, p j * ∑ i, p i * Real.exp ⟪a i, a j⟫
      ≤ ∫ x, softCall c η (mixLR p a' x) ∂(stdGaussian E) := by
  set r : E → ℝ := fun x => ramp c η (mixLR p a x) with hr
  have hrm : Measurable r := measurable_ramp.comp (measurable_mixLR p a)
  have hI : ∀ v, Integrable (fun x => r x * expV v x) (stdGaussian E) := fun v =>
    integrable_mul_expV v hrm (fun x => ramp_nonneg _) (fun x => ramp_le_one _)
  have hIt : ∀ v, Integrable (fun x => r (v + x)) (stdGaussian E) := fun v =>
    Integrable.of_bound (hrm.comp (measurable_const_add v)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (ramp_nonneg _)]; exact ramp_le_one _)
  -- the tangent inequality, integrated
  have h1 : ∫ x, (∑ j, p j * (r x * expV (a' j) x) - ∑ j, p j * (r x * expV (a j) x))
      ∂(stdGaussian E) ≤ ∫ x, softCall c η (mixLR p a' x) ∂(stdGaussian E)
        - ∫ x, softCall c η (mixLR p a x) ∂(stdGaussian E) := by
    rw [← integral_sub (integrable_softCall hη p a') (integrable_softCall hη p a)]
    refine integral_mono ((integrable_finsetSum _ fun j _ => (hI _).const_mul _).sub
      (integrable_finsetSum _ fun j _ => (hI _).const_mul _))
      ((integrable_softCall hη p a').sub (integrable_softCall hη p a)) fun x => ?_
    have ht := softCall_tangent (c := c) hη (mixLR p a x) (mixLR p a' x)
    have e : ∀ b : J → E, ∑ j, p j * (r x * expV (b j) x) = r x * mixLR p b x := by
      intro b
      rw [mixLR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [expV]; ring
    simp only [e, ← mul_sub]
    simp only [hr]
    linarith
  -- translations
  have h2 : ∫ x, (∑ j, p j * (r x * expV (a' j) x) - ∑ j, p j * (r x * expV (a j) x))
      ∂(stdGaussian E) = ∑ j, p j * ∫ x, (r (a' j + x) - r (a j + x)) ∂(stdGaussian E) := by
    rw [integral_sub (integrable_finsetSum _ fun j _ => (hI _).const_mul _)
      (integrable_finsetSum _ fun j _ => (hI _).const_mul _),
      integral_finsetSum _ fun j _ => (hI _).const_mul _,
      integral_finsetSum _ fun j _ => (hI _).const_mul _, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_mul_expV _ hrm, integral_mul_expV _ hrm,
      integral_sub (hIt _) (hIt _), mul_sub]
  -- the pointwise bound after the translations
  have h3 : ∀ j, -(δ / η * ∑ i, p i * Real.exp ⟪a i, a j⟫)
      ≤ ∫ x, (r (a' j + x) - r (a j + x)) ∂(stdGaussian E) := by
    intro j
    have hZ : ∫ x, mixLR p a (a j + x) ∂(stdGaussian E) = ∑ i, p i * Real.exp ⟪a i, a j⟫ := by
      simp_rw [mixLR_add]
      rw [integral_finsetSum _ fun i _ => (integrable_expV (a i)).const_mul _]
      simp only [integral_const_mul, integral_expV, mul_one]
    have hZi : Integrable (fun x => mixLR p a (a j + x)) (stdGaussian E) := by
      simp_rw [mixLR_add]
      exact integrable_finsetSum _ fun i _ => (integrable_expV (a i)).const_mul _
    rw [← hZ, ← integral_const_mul, ← integral_neg]
    refine integral_mono (hZi.const_mul _).neg ((hIt _).sub (hIt _)) fun x => ?_
    have hpos : 0 ≤ mixLR p a (a j + x) := by
      rw [mixLR_add]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) (expV_pos _ _).le
    have hle : (1 - δ) * mixLR p a (a j + x) ≤ mixLR p a (a' j + x) := by
      rw [mixLR_add, mixLR_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h4 : (1 - δ) * Real.exp ⟪a i, a j⟫ ≤ Real.exp ⟪a i, a' j⟫ := by
        calc (1 - δ) * Real.exp ⟪a i, a j⟫ ≤ Real.exp (-δ) * Real.exp ⟪a i, a j⟫ := by
              gcongr; linarith [Real.add_one_le_exp (-δ)]
          _ = Real.exp (⟪a i, a j⟫ - δ) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ _ := Real.exp_le_exp.2 (h i j)
      calc (1 - δ) * (p i * Real.exp ⟪a i, a j⟫ * expV (a i) x)
          = p i * ((1 - δ) * Real.exp ⟪a i, a j⟫) * expV (a i) x := by ring
        _ ≤ p i * Real.exp ⟪a i, a' j⟫ * expV (a i) x := by
            have := hp i
            have := (expV_pos (a i) x).le
            gcongr
    have h5 := ramp_mono (c := c) hη hle
    have h6 := ramp_sub_le (c := c) hη
      (x := (1 - δ) * mixLR p a (a j + x)) (y := mixLR p a (a j + x)) (by nlinarith)
    have h7 : (mixLR p a (a j + x) - (1 - δ) * mixLR p a (a j + x)) / η
        = δ / η * mixLR p a (a j + x) := by ring
    rw [h7] at h6
    simp only [hr]
    linarith
  have h4 : -(δ / η * ∑ j, p j * ∑ i, p i * Real.exp ⟪a i, a j⟫)
      ≤ ∑ j, p j * ∫ x, (r (a' j + x) - r (a j + x)) ∂(stdGaussian E) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    calc _ = p j * -(δ / η * ∑ i, p i * Real.exp ⟪a i, a j⟫) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3 j) (hp j)
  linarith

/-! ### The path -/

/-- A function that loses at most `C h²` in a step of length `h` does not decrease. -/
private lemma le_of_quadratic_loss {G : ℝ → ℝ} {L C : ℝ} (hL : 0 ≤ L)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → G s - C * (t - s) ^ 2 ≤ G t) : G 0 ≤ G L := by
  have hN : ∀ n : ℕ, G 0 - C * L ^ 2 * (1 / ((n : ℝ) + 1)) ≤ G L := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : ∀ k : ℕ, k ≤ n + 1 →
        G 0 - k * (C * (L / (n + 1)) ^ 2) ≤ G (k * (L / (n + 1))) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
        have hd : 0 ≤ L / (n + 1) := by positivity
        have h1 := h (k * (L / (n + 1))) ((k + 1 : ℕ) * (L / (n + 1))) (by positivity)
          (by push_cast; nlinarith) (by
            push_cast
            calc ((k : ℝ) + 1) * (L / (n + 1)) ≤ (n + 1) * (L / (n + 1)) := by gcongr
              _ = L := by field_simp)
        have h2 := ih (by omega)
        have h3 : ((k + 1 : ℕ) : ℝ) * (L / (n + 1)) - k * (L / (n + 1)) = L / (n + 1) := by
          push_cast; ring
        rw [h3] at h1
        push_cast at h1 ⊢
        linarith
    have h1 := key (n + 1) le_rfl
    have h2 : ((n + 1 : ℕ) : ℝ) * (L / (n + 1)) = L := by push_cast; field_simp
    have h3 : ((n + 1 : ℕ) : ℝ) * (C * (L / (n + 1)) ^ 2) = C * L ^ 2 * (1 / ((n : ℝ) + 1)) := by
      push_cast; field_simp
    rwa [h2, h3] at h1
  have hlim : Tendsto (fun n : ℕ => G 0 - C * L ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (G 0)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * L ^ 2)
    simpa using this.const_sub (G 0)
  exact le_of_tendsto' hlim hN

/-- Kahane's inequality for the smooth payoff, when both families are in one space and are
orthogonal to each other. The path is `cos θ • a j + sin θ • b j`. -/
private lemma softCall_le_of_orthogonal {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    {a b : J → E} (horth : ∀ i j, ⟪a i, b j⟫ = 0) (hab : ∀ i j, ⟪a i, a j⟫ ≤ ⟪b i, b j⟫) (c : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫ x, softCall c η (mixLR p a x) ∂(stdGaussian E)
      ≤ ∫ x, softCall c η (mixLR p b x) ∂(stdGaussian E) := by
  set w : ℝ → J → E := fun θ j => Real.cos θ • a j + Real.sin θ • b j with hw
  have hin : ∀ s t i j, ⟪w s i, w t j⟫
      = Real.cos s * Real.cos t * ⟪a i, a j⟫ + Real.sin s * Real.sin t * ⟪b i, b j⟫ := by
    intro s t i j
    have h1 : ⟪b i, a j⟫ = 0 := by rw [real_inner_comm, horth]
    simp only [hw, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, h1]
    ring
  -- a common bound `M` for the inner products
  set M : ℝ := ∑ i, ∑ j, (|⟪a i, a j⟫| + |⟪b i, b j⟫|) with hM
  have hMij : ∀ i j, |⟪a i, a j⟫| + |⟪b i, b j⟫| ≤ M := by
    intro i j
    refine (Finset.single_le_sum (f := fun j => |⟪a i, a j⟫| + |⟪b i, b j⟫|)
      (fun j _ => by positivity) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (|⟪a i, a j⟫| + |⟪b i, b j⟫|))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  set K : ℝ := ∑ j, p j * ∑ i, p i * Real.exp M with hK
  set G : ℝ → ℝ := fun θ => ∫ x, softCall c η (mixLR p (w θ) x) ∂(stdGaussian E) with hG
  have hmain : G 0 ≤ G (Real.pi / 2) := by
    refine le_of_quadratic_loss (C := M / 2 / η * K) (by positivity) fun s t hs hst ht => ?_
    have hstep := softCall_step hp (a := w s) (a' := w t) (δ := (t - s) ^ 2 / 2 * M)
      (by positivity) (fun i j => ?_) c hη
    · refine le_trans ?_ hstep
      have hKs : ∑ j, p j * ∑ i, p i * Real.exp ⟪w s i, w s j⟫ ≤ K := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp i))
          (hp j)
        rw [hin]
        refine le_trans ?_ (hMij i j)
        have h1 := le_abs_self ⟪a i, a j⟫
        have h2 := le_abs_self ⟪b i, b j⟫
        have h3 := abs_nonneg ⟪a i, a j⟫
        have h4 := abs_nonneg ⟪b i, b j⟫
        have h5 := Real.sin_sq_add_cos_sq s
        nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.cos s)),
          mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sin s)),
          mul_nonneg (sq_nonneg (Real.cos s)) h4, mul_nonneg (sq_nonneg (Real.sin s)) h3]
      have h6 : (t - s) ^ 2 / 2 * M / η * ∑ j, p j * ∑ i, p i * Real.exp ⟪w s i, w s j⟫
          ≤ (t - s) ^ 2 / 2 * M / η * K := by gcongr
      have h7 : (t - s) ^ 2 / 2 * M / η * K = M / 2 / η * K * (t - s) ^ 2 := by ring
      rw [h7] at h6
      simp only [hG]
      linarith
    · -- the cross products lose at most `(1 - cos (t - s)) |⟪a i, a j⟫|`
      rw [hin, hin]
      have hsin0 : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith [Real.pi_pos])
      have hsin : Real.sin s ≤ Real.sin t :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht hst
      have hcos : 1 - (t - s) ^ 2 / 2 ≤ Real.cos (t - s) := Real.one_sub_sq_div_two_le_cos
      have hcos1 : Real.cos (t - s) ≤ 1 := Real.cos_le_one _
      have hcs : Real.cos (t - s) = Real.cos t * Real.cos s + Real.sin t * Real.sin s :=
        Real.cos_sub t s
      have hsq := Real.sin_sq_add_cos_sq s
      have hD := sub_nonneg.2 (hab i j)
      have hA : |⟪a i, a j⟫| ≤ M := by linarith [hMij i j, abs_nonneg ⟪b i, b j⟫]
      have e : Real.cos s * Real.cos t * ⟪a i, a j⟫ + Real.sin s * Real.sin t * ⟪b i, b j⟫
          - (Real.cos s * Real.cos s * ⟪a i, a j⟫ + Real.sin s * Real.sin s * ⟪b i, b j⟫)
          = Real.sin s * (Real.sin t - Real.sin s) * (⟪b i, b j⟫ - ⟪a i, a j⟫)
            - (1 - Real.cos (t - s)) * ⟪a i, a j⟫ := by
        rw [hcs]; linear_combination (-⟪a i, a j⟫) * hsq
      have h8 : 0 ≤ Real.sin s * (Real.sin t - Real.sin s) * (⟪b i, b j⟫ - ⟪a i, a j⟫) :=
        mul_nonneg (mul_nonneg hsin0 (sub_nonneg.2 hsin)) hD
      have h9 : (1 - Real.cos (t - s)) * ⟪a i, a j⟫ ≤ (t - s) ^ 2 / 2 * M :=
        calc (1 - Real.cos (t - s)) * ⟪a i, a j⟫ ≤ (1 - Real.cos (t - s)) * M :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hM0
      linarith
  have hw0 : w 0 = a := by funext j; simp [hw]
  have hw1 : w (Real.pi / 2) = b := by funext j; simp [hw]
  simp only [hG, hw0, hw1] at hmain
  exact hmain

/-! ### Reduction to the orthogonal case -/

/-- If `g` is an isometry with the adjoint `f`, then `f` maps the standard Gaussian to the
standard Gaussian. -/
private lemma stdGaussian_map_adjoint {f : E → F} (hf : Measurable f) {g : F → E}
    (hfg : ∀ x t, ⟪f x, t⟫ = ⟪x, g t⟫) (hg : ∀ t, ‖g t‖ = ‖t‖) :
    (stdGaussian E).map f = stdGaussian F := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hf.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [hfg]
  rw [← charFun_apply, charFun_stdGaussian, hg]

/-- The law of `mixLR p a` does not change under an isometric embedding of the shifts. -/
private lemma integral_mixLR_embed {f : E → F} (hf : Measurable f) {g : F → E}
    (hfg : ∀ x t, ⟪f x, t⟫ = ⟪x, g t⟫) (hg : ∀ t, ‖g t‖ = ‖t‖) {J : Type*} [Fintype J]
    (p : J → ℝ) (a : J → F) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (mixLR p (fun j => g (a j)) x) ∂(stdGaussian E)
      = ∫ y, φ (mixLR p a y) ∂(stdGaussian F) := by
  have hm : Measurable fun y => φ (mixLR p a y) := hφ.comp (measurable_mixLR p a)
  rw [← stdGaussian_map_adjoint hf hfg hg, integral_map hf.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : mixLR p (fun j => g (a j)) x = mixLR p a (f x) := by
    unfold mixLR
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, real_inner_comm, ← hfg, real_inner_comm]
  simp only [h]

private lemma softCall_mono {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {a : J → E}
    {b : J → F} (hab : ∀ i j, ⟪a i, a j⟫ ≤ ⟪b i, b j⟫) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ x, softCall c η (mixLR p a x) ∂(stdGaussian E)
      ≤ ∫ y, softCall c η (mixLR p b y) ∂(stdGaussian F) := by
  have h1 := integral_mixLR_embed (E := WithLp 2 (E × F)) (F := E) (f := fun x => x.fst)
    (by fun_prop) (g := fun t => WithLp.toLp 2 (t, 0))
    (fun x t => by simp [WithLp.prod_inner_apply]) (fun t => by simp) p a
    (measurable_softCall (c := c) (η := η))
  have h2 := integral_mixLR_embed (E := WithLp 2 (E × F)) (F := F) (f := fun x => x.snd)
    (by fun_prop) (g := fun t => WithLp.toLp 2 (0, t))
    (fun x t => by simp [WithLp.prod_inner_apply]) (fun t => by simp) p b
    (measurable_softCall (c := c) (η := η))
  rw [← h1, ← h2]
  exact softCall_le_of_orthogonal hp (fun i j => by simp [WithLp.prod_inner_apply])
    (fun i j => by simpa [WithLp.prod_inner_apply] using hab i j) c hη

/-! ### The inequality -/

/-- **Kahane's inequality** for the call payoff. -/
theorem kahane_call {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {a : J → E}
    {b : J → F} (hab : ∀ i j, ⟪a i, a j⟫ ≤ ⟪b i, b j⟫) (c : ℝ) :
    ∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E) ≤
      ∫ y, max (mixLR p b y - c) 0 ∂(stdGaussian F) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 : ∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E) - η / 2
      ≤ ∫ x, softCall c η (mixLR p a x) ∂(stdGaussian E) := by
    have h : ∫ x, (max (mixLR p a x - c) 0 - η / 2) ∂(stdGaussian E)
        = ∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E) - η / 2 := by
      rw [integral_sub (integrable_mixCall p a c) (integrable_const _)]; simp
    rw [← h]
    exact integral_mono ((integrable_mixCall p a c).sub (integrable_const _))
      (integrable_softCall hη p a) fun x => le_softCall hη _
  have h2 : ∫ x, softCall c η (mixLR p b x) ∂(stdGaussian F)
      ≤ ∫ x, max (mixLR p b x - c) 0 ∂(stdGaussian F) :=
    integral_mono (integrable_softCall hη p b) (integrable_mixCall p b c) fun x => softCall_le hη _
  linarith [softCall_mono hp hab c hη]

/-- Put-call parity: the mean of `mixLR p a` is `∑ j, p j`. -/
private lemma integral_put_eq {J : Type*} [Fintype J] (p : J → ℝ) (a : J → E) (c : ℝ) :
    ∫ x, max (c - mixLR p a x) 0 ∂(stdGaussian E)
      = ∫ x, max (mixLR p a x - c) 0 ∂(stdGaussian E) - ∑ j, p j + c := by
  have parity : ∀ z : ℝ, max (c - z) 0 = max (z - c) 0 - z + c := by
    intro z
    rcases le_total z c with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have h1 : Integrable (fun x => max (mixLR p a x - c) 0 - mixLR p a x) (stdGaussian E) :=
    (integrable_mixCall p a c).sub (integrable_mixLR p a)
  simp_rw [parity]
  rw [integral_add h1 (integrable_const c),
    integral_sub (integrable_mixCall p a c) (integrable_mixLR p a), integral_mixLR]
  simp

/-- Kahane's inequality for the put payoff. -/
theorem kahane_put {J : Type*} [Fintype J] {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {a : J → E}
    {b : J → F} (hab : ∀ i j, ⟪a i, a j⟫ ≤ ⟪b i, b j⟫) (c : ℝ) :
    ∫ x, max (c - mixLR p a x) 0 ∂(stdGaussian E) ≤
      ∫ y, max (c - mixLR p b y) 0 ∂(stdGaussian F) := by
  rw [integral_put_eq, integral_put_eq]
  linarith [kahane_call hp hab c]

end DPLean
