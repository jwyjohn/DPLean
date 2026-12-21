import DPLean.Core.Sensitivity

/-!
# Additive noise mechanisms

A `ShiftNoise` is a noise distribution `ν` on a normed space together with a
*shift law*: a curve `curve Δ` that bounds the distribution shifted by a vector
of norm at most `Δ`.

The main theorem `ShiftNoise.dp_of_sens` turns a sensitivity bound into a DP
guarantee. Because the theorem holds for each adjacency relation separately, one
noise draw gives one guarantee for each grouping (`ShiftNoise.dp_family`).

Instances of the interface:
* Gaussian-type noise (`IsGDPNoise`): a shift by `v` costs `‖v‖ / σ` in GDP.
  We prove this for the real Gaussian (`gaussianReal_isGDPNoise`).
* Laplace noise on `ℝ` (`laplaceNoise`): a shift by `v` costs `|v| / b` in pure DP.

Conventions:
* The space `E` has measurable addition (`MeasurableAdd E`). Then each shift map is
  measurable, and `Measure.map` gives the true law of the shifted noise.
* The interface accepts any measure `ν`. A mechanism that can give samples needs a
  probability measure. `ShiftNoise.mech` of a probability measure is a probability
  measure (instance below). The Gaussian and Laplace noises are probability measures.
* `IsGDPNoise` uses the norm of `E`. The isotropic normal distribution has this property
  for the *Euclidean* norm (use `EuclideanSpace` or `PiLp 2`, not a plain product,
  which has the maximum norm).
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean

/-- Additive noise with a shift law. -/
structure ShiftNoise (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] where
  /-- The noise distribution. -/
  ν : Measure E
  /-- The curve that bounds a shift of norm at most `Δ`. -/
  curve : ℝ → Curve
  /-- The shift law. -/
  shift_indist : ∀ (v : E) (Δ : ℝ), ‖v‖ ≤ Δ → Indist (curve Δ) ν (ν.map (fun z => z + v))

namespace ShiftNoise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {D : Type*}

/-- The additive noise mechanism: release `f a + z` with `z` drawn from the noise. -/
noncomputable def mech (N : ShiftNoise E) (f : D → E) (a : D) : Measure E :=
  N.ν.map (fun z => f a + z)

/-- The mechanism of a probability noise is a probability measure. -/
instance mech_isProbabilityMeasure (N : ShiftNoise E) [IsProbabilityMeasure N.ν] (f : D → E)
    (a : D) : IsProbabilityMeasure (N.mech f a) := by
  unfold mech; infer_instance

/-- Two outputs at distance at most `Δ` give `curve Δ`-close noisy outputs. -/
theorem indist_of_dist_le (N : ShiftNoise E) {x y : E} {Δ : ℝ}
    (h : dist x y ≤ Δ) :
    Indist (N.curve Δ) (N.ν.map (fun z => x + z)) (N.ν.map (fun z => y + z)) := by
  have hv : ‖y - x‖ ≤ Δ := by rw [norm_sub_rev, ← dist_eq_norm]; exact h
  have h1 := (N.shift_indist (y - x) Δ hv).map (measurable_const_add x)
  rw [Measure.map_map (measurable_const_add x) (measurable_add_const _)] at h1
  convert h1 using 2
  funext z
  simp only [Function.comp]
  abel

/-- **Sensitivity gives privacy.** If `f` has sensitivity `Δ`, then `f` plus noise is
`curve Δ`-DP. -/
theorem dp_of_sens (N : ShiftNoise E) {Adj : D → D → Prop} {Δ : ℝ}
    {f : D → E} (h : Sens Adj Δ f) : DP Adj (N.curve Δ) (N.mech f) :=
  fun _ _ hab => N.indist_of_dist_le (h hab)

/-- **One noise, many guarantees.** Let `Adj j` be a family of adjacency relations
(one for each grouping) and let `f` have sensitivity `Δ j` for `Adj j`.
Then the *same* mechanism is `curve (Δ j)`-DP for each `j`. The guarantees share the
noise. They do not add. -/
theorem dp_family (N : ShiftNoise E) {J : Type*} {Adj : J → D → D → Prop}
    {Δ : J → ℝ} {f : D → E} (h : ∀ j, Sens (Adj j) (Δ j) f) :
    ∀ j, DP (Adj j) (N.curve (Δ j)) (N.mech f) :=
  fun j => N.dp_of_sens (h j)

end ShiftNoise

/-! ### Gaussian-type noise -/

/-- `ν` is noise of Gaussian type with scale `σ`: a shift by `v` is `(‖v‖ / σ)`-GDP.
The normal distribution `N(0, σ² I)` has this property for the Euclidean norm, in each
finite dimension (`gaussianReal_isGDPNoise` for dimension 1 and
`stdGaussian_isGDPNoise` in `Core/GaussianMulti.lean` for an inner product space). -/
structure IsGDPNoise {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (ν : Measure E) (σ : ℝ) : Prop where
  /-- A shift by `v` is `(‖v‖ / σ)`-GDP. -/
  shift : ∀ v : E, Indist (Curve.gdp (‖v‖ / σ)) ν (ν.map (fun z => z + v))

/-- Gaussian-type noise as a `ShiftNoise`: a shift of norm at most `Δ` is `(Δ / σ)`-GDP. -/
noncomputable def ShiftNoise.ofGDP {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (ν : Measure E) (σ : ℝ) (hσ : 0 < σ) (h : IsGDPNoise ν σ) : ShiftNoise E where
  ν := ν
  curve Δ := Curve.gdp (Δ / σ)
  shift_indist v _ hv :=
    (h.shift v).mono (Curve.gdp_mono (div_le_div_of_nonneg_right hv hσ.le))

@[simp] theorem ShiftNoise.ofGDP_curve {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (ν : Measure E) (σ : ℝ) (hσ : 0 < σ) (h : IsGDPNoise ν σ) (Δ : ℝ) :
    (ShiftNoise.ofGDP ν σ hσ h).curve Δ = Curve.gdp (Δ / σ) := rfl

/-- **The Gaussian mechanism.** If `f` has sensitivity `Δ` and the noise is of Gaussian
type with scale `σ`, the mechanism is `(Δ / σ)`-GDP. -/
theorem gaussian_mechanism_gdp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] {D : Type*} (ν : Measure E) (σ : ℝ) (hσ : 0 < σ) (h : IsGDPNoise ν σ)
    {Adj : D → D → Prop} {Δ : ℝ} {f : D → E} (hf : Sens Adj Δ f) :
    DP Adj (Curve.gdp (Δ / σ)) ((ShiftNoise.ofGDP ν σ hσ h).mech f) :=
  (ShiftNoise.ofGDP ν σ hσ h).dp_of_sens hf

section GaussianNP

open ProbabilityTheory

/-- Neyman–Pearson in `ℝ≥0∞` form. -/
private theorem np_le {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P]
    {A S : Set Ω} (hA : MeasurableSet A) (hS : MeasurableSet S) (k : ℝ≥0∞)
    (h1 : ∀ T, MeasurableSet T → T ⊆ Aᶜ → Q T ≤ k * P T)
    (h2 : ∀ T, MeasurableSet T → T ⊆ A → k * P T ≤ Q T) (hPS : P S ≤ P A) : Q S ≤ Q A := by
  have hPd : P (S \ A) ≤ P (A \ S) := by
    have e1 := measure_inter_add_sdiff S hA (μ := P)
    have e2 := measure_inter_add_sdiff A hS (μ := P)
    rw [Set.inter_comm] at e2
    rw [← e1, ← e2] at hPS
    exact (ENNReal.add_le_add_iff_left (measure_ne_top P _)).mp hPS
  rw [← measure_inter_add_sdiff S hA, ← measure_inter_add_sdiff A hS, Set.inter_comm A S]
  refine add_le_add le_rfl ?_
  calc Q (S \ A) ≤ k * P (S \ A) :=
        h1 _ (hS.diff hA) (fun x hx => hx.2)
    _ ≤ k * P (A \ S) := by gcongr
    _ ≤ Q (A \ S) := h2 _ (hA.diff hS) (fun x hx => hx.1)

/-- The density ratio of two Gaussians with the same variance. -/
private theorem gaussianPDF_shift (v : ℝ) (s : ℝ≥0) (x : ℝ) :
    gaussianPDF v s x =
      ENNReal.ofReal (Real.exp ((2 * v * x - v ^ 2) / (2 * s))) * gaussianPDF 0 s x := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The CDF of `N(m, σ²)` in terms of the standard normal CDF. -/
private theorem gaussianReal_Iic (m : ℝ) (σ : ℝ≥0) (hσ : σ ≠ 0) (c : ℝ) :
    gaussianReal m (σ ^ 2) (Set.Iic c) = Curve.stdNormalCDF ((c - m) / σ) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have h : (gaussianReal 0 1).map (fun x => (σ : ℝ) * x + m) = gaussianReal m (σ ^ 2) := by
    have e : (fun x : ℝ => (σ : ℝ) * x + m) = (fun x => x + m) ∘ (fun x => (σ : ℝ) * x) := rfl
    rw [e, ← Measure.map_map (measurable_add_const m) (measurable_const_mul (σ : ℝ)),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hσ']
  constructor <;> intro hx <;> linarith

/-- The main case `v ≤ 0` of the Gaussian shift bound. -/
private theorem gaussian_shift_nonpos (σ : ℝ≥0) (hσ : σ ≠ 0) {v : ℝ} (hv : v ≤ 0)
    {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ)
    (ht : gaussianReal 0 (σ ^ 2) S ≤ Curve.stdNormalCDF t) :
    gaussianReal v (σ ^ 2) S ≤ Curve.stdNormalCDF (t + |v| / σ) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hs : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  set c : ℝ := σ * t with hc
  have hPA : gaussianReal 0 (σ ^ 2) (Set.Iic c) = Curve.stdNormalCDF t := by
    rw [gaussianReal_Iic 0 σ hσ, hc]; congr 1; field_simp; ring
  have hQA : gaussianReal v (σ ^ 2) (Set.Iic c) = Curve.stdNormalCDF (t + |v| / σ) := by
    rw [gaussianReal_Iic v σ hσ, hc, abs_of_nonpos hv]; congr 1; field_simp; ring
  rw [← hQA]
  rw [← hPA] at ht
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((2 * v * c - v ^ 2) / (2 * ((σ ^ 2 : ℝ≥0) : ℝ))))
  have hden : (0 : ℝ) < 2 * ((σ ^ 2 : ℝ≥0) : ℝ) := by positivity
  refine np_le measurableSet_Iic hS k (fun T hT hTA => ?_) (fun T hT hTA => ?_) ht
  · rw [gaussianReal_apply _ hs, gaussianReal_apply _ hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_shift v]
    gcongr
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : c < x := by simpa using hTA hx
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith
  · rw [gaussianReal_apply _ hs, gaussianReal_apply _ hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_shift v]
    gcongr
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : x ≤ c := by simpa using hTA hx
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith

/-- **Neyman–Pearson for the real Gaussian.** The normal distribution `N(0, σ²)` on `ℝ`
is noise of Gaussian type with scale `σ`. -/
theorem gaussianReal_isGDPNoise (σ : ℝ≥0) (hσ : σ ≠ 0) :
    IsGDPNoise (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) (σ : ℝ) := by
  refine ⟨fun v S hS => ?_⟩
  rw [gaussianReal_map_add_const, zero_add, Curve.le_gdp_iff, Real.norm_eq_abs]
  refine ⟨fun t ht => ?_, prob_le_one.trans (le_max_right _ _)⟩
  rcases le_or_gt v 0 with hv | hv
  · exact gaussian_shift_nonpos σ hσ hv hS t ht
  · -- reflect by `x ↦ -x`
    have hneg : ∀ m : ℝ, gaussianReal m (σ ^ 2) S = gaussianReal (-m) (σ ^ 2) (-S) := by
      intro m
      rw [← gaussianReal_map_neg, Measure.map_apply measurable_neg hS.neg]
      congr 1; ext x; simp
    rw [hneg] at ht ⊢
    rw [← abs_neg]
    exact gaussian_shift_nonpos σ hσ (by linarith) hS.neg t (by simpa using ht)

end GaussianNP

/-! ### Laplace noise on the real line -/

/-- The Laplace distribution on `ℝ` with scale `b`. -/
noncomputable def laplaceMeasure (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)))

/-- The Laplace distribution with a positive scale is a probability measure. -/
theorem laplaceMeasure_isProbabilityMeasure {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (laplaceMeasure b) := by
  set g : ℝ → ℝ := fun x => Real.exp (-|x| / b) / (2 * b) with hg
  -- the density integrates to `1`: fold the line onto `(0, ∞)`, then integrate `exp`
  have hint : ∫ x, g x = 1 := by
    have h1 := integral_comp_abs (f := fun y : ℝ => Real.exp (-y / b) / (2 * b))
    rw [hg, h1, integral_div]
    have h2 : ∫ x in Set.Ioi (0:ℝ), Real.exp (-x / b) = b := by
      have : (fun x : ℝ => Real.exp (-x / b)) = fun x => Real.exp ((-1 / b) * x) := by
        funext x; congr 1; ring
      rw [this, integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) hb) 0]
      simp
    rw [h2]; field_simp
  -- a function with a nonzero integral is integrable
  have hI : Integrable g := Integrable.of_integral_ne_zero (by rw [hint]; norm_num)
  constructor
  rw [laplaceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun x => by
      simp only [hg]; positivity), hint, ENNReal.ofReal_one]

/-- A shift of the Laplace distribution by `v` costs `|v| / b` in pure DP. -/
theorem laplace_shift_indist {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Indist (Curve.pureDP (|v| / b)) (laplaceMeasure b) ((laplaceMeasure b).map (fun z => z + v)) := by
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) with hf
  have fm : Measurable f := by fun_prop
  rw [indist_pureDP_iff]
  intro S hS
  rw [Measure.map_apply (measurable_add_const v) hS, laplaceMeasure, withDensity_apply _ hS,
    withDensity_apply _ (measurable_add_const v hS)]
  -- change of variables
  have key : ∫⁻ x in (fun z => z + v) ⁻¹' S, f x = ∫⁻ y in S, f (y - v) := by
    rw [← lintegral_indicator (measurable_add_const v hS), ← lintegral_indicator hS]
    conv_rhs => rw [← lintegral_add_right_eq_self _ v]
    congr 1; funext y
    simp only [Set.indicator, Set.mem_preimage, add_sub_cancel_right]
    rfl
  rw [key, ← lintegral_const_mul _ fm]
  refine setLIntegral_mono (by fun_prop) fun y _ => ?_
  simp only [hf]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, ← Real.exp_add]
  gcongr
  have h2 : |y| - |y - v| ≤ |v| := by
    have := abs_sub_abs_le_abs_sub y (y - v); simp at this; linarith
  rw [← add_div, div_le_div_iff_of_pos_right hb]
  linarith

/-- Laplace noise as a `ShiftNoise`: a shift of size at most `Δ` is `(Δ / b)`-pure DP. -/
noncomputable def laplaceNoise (b : ℝ) (hb : 0 < b) : ShiftNoise ℝ where
  ν := laplaceMeasure b
  curve Δ := Curve.pureDP (Δ / b)
  shift_indist v Δ hv :=
    (laplace_shift_indist hb v).mono
      (Curve.approx_mono (div_le_div_of_nonneg_right (by simpa using hv) hb.le) le_rfl)

/-- **The Laplace mechanism.** A real query with sensitivity `Δ` plus Laplace noise of
scale `b` is `(Δ / b)`-pure DP. -/
theorem laplace_mechanism {D : Type*} {b : ℝ} (hb : 0 < b) {Adj : D → D → Prop} {Δ : ℝ}
    {f : D → ℝ} (hf : Sens Adj Δ f) :
    DP Adj (Curve.pureDP (Δ / b)) ((laplaceNoise b hb).mech f) :=
  (laplaceNoise b hb).dp_of_sens hf

end DPLean
