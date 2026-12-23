import DPLean.Allocation.Balanced.Core
import DPLean.Allocation.Balanced.Tilt
import DPLean.Allocation.OrderSharpK

/-!
# The exact Rényi order for balanced random allocation

Fix `k ≥ 1`, `T = 2k` and a positive finite number of independent epochs. In each epoch,
allocation selects a uniform subset of `k` steps. Poisson sampling selects each step
independently with probability `1/2`. The noise coordinates are independent standard
Gaussians, and each selected coordinate has the same shift `a`. The least `r ≥ 1`
such that the allocation remove moment is at most the Poisson remove moment for
every real `p ≥ r` and every `a > 0` is `1 + (T − k)/(2k(T − 1)) = 1 + 1/(2(2k − 1))`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Changes of the measure -/

/-- The density of a shifted Gaussian law. -/
private lemma gaussianReal_density₁ (t : ℝ) :
    gaussianReal t 1 = (gaussianReal 0 1).withDensity fun z => ENNReal.ofReal (Real.exp (t * z - t ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one]
  ring

/-- **The tilt and the translation of one coordinate.** The factor does not depend on `h`. -/
private lemma integral_tilt {a : ℝ} {b : ℝ≥0} (hb : (b : ℝ) = a ^ 2 / 4) (p : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ z, Real.exp (p * (a / 2 * z - b)) * h (a / 2 * z - p * b) ∂(gaussianReal 0 1)
      = Real.exp (p ^ 2 * b / 2 - p * b) * ∫ y, h y ∂(gaussianReal 0 b) := by
  have h1 : (gaussianReal (p * a / 2) 1).map (fun z => a / 2 * z - p * b) = gaussianReal 0 b := by
    have e : (fun z : ℝ => a / 2 * z - p * b) = (fun z => z - p * b) ∘ fun z => a / 2 * z := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_sub_const]
    congr 1
    · rw [hb]; ring
    · ext; push_cast; rw [hb]; simp; ring
  have h2 : Measurable fun z : ℝ => a / 2 * z - p * b := by fun_prop
  rw [← h1, integral_map h2.aemeasurable hh.aestronglyMeasurable, gaussianReal_density₁ (p * a / 2),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  rw [hb]; ring

omit [DecidableEq ι] in
/-- The change of the measure to a positive density `g / ∫ g`, for one coordinate and for all coordinates. -/
private lemma exists_tilted_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) (hpos : ∀ x, 0 < g x) (hi : Integrable g μ) :
    0 < ∫ x, g x ∂μ ∧ ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧
      (∀ f : Ω → ℝ, ∫ x, f x ∂ν = (∫ x, g x ∂μ)⁻¹ * ∫ x, g x * f x ∂μ) ∧
      ∀ F : (ι → Ω) → ℝ, ∫ z, (∏ i, g (z i)) * F z ∂(Measure.pi fun _ : ι => μ)
        = (∫ x, g x ∂μ) ^ Fintype.card ι * ∫ z, F z ∂(Measure.pi fun _ : ι => ν) := by
  have hM : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi]
    have h : Function.support g = Set.univ := by ext x; simp [(hpos x).ne']
    rw [h]; simp
  set M := ∫ x, g x ∂μ with hMd
  have hn : ∀ x, 0 ≤ M⁻¹ * g x := fun x => mul_nonneg (inv_nonneg.2 hM.le) (hpos x).le
  have hi' : Integrable (fun x => M⁻¹ * g x) μ := hi.const_mul _
  set ν := μ.withDensity fun x => ENNReal.ofReal (M⁻¹ * g x) with hν
  have hP : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn), integral_const_mul,
      inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]⟩
  refine ⟨hM, ν, hP, fun f => ?_, fun F => ?_⟩
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hn x)]; ring
  · have hpi : Measure.pi (fun _ : ι => ν)
        = (Measure.pi fun _ : ι => μ).withDensity fun z => ENNReal.ofReal (∏ i, M⁻¹ * g (z i)) := by
      refine Measure.pi_eq fun t ht => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi ht), Measure.restrict_pi_pi,
        ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i => hi'.restrict)
          (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hn _),
        integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => M⁻¹ * g x),
        ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => hn _]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hν, withDensity_apply _ (ht j), ofReal_integral_eq_lintegral_ofReal hi'.restrict (ae_of_all _ hn)]
    rw [hpi, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hn _), Finset.prod_mul_distrib, prod_const, card_univ,
      inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_pos hM _).ne']

/-! ### The label score -/

private lemma measurable_tanh : Measurable Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]; fun_prop

/-- For measurable odd `f`, symmetry gives `coshMean b p f = 0` under Lean's convention
for the Bochner integral. The score functions used below are bounded. -/
private lemma coshMean_odd (b : ℝ≥0) (p : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (hodd : ∀ x, f (-x) = -f x) :
    coshMean b p f = 0 := by
  have h : ∫ x, f x * Real.cosh x ^ p ∂(gaussianReal 0 b) = -∫ x, f x * Real.cosh x ^ p ∂(gaussianReal 0 b) := by
    conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg]
    rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [hodd, Real.cosh_neg, neg_mul])
  rw [coshMean, show ∫ x, f x * Real.cosh x ^ p ∂(gaussianReal 0 b) = 0 by linarith, zero_div]

/-- For `p ≥ 0`, bound `cosh(y)^p` by a sum of two exponentials integrable under a Gaussian law. -/
private lemma cosh_rpow_le {p : ℝ} (hp : 0 ≤ p) (y : ℝ) :
    Real.cosh y ^ p ≤ Real.exp (p * y) + Real.exp (p * -y) := by
  have h : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp x := fun x hx => by
    rw [Real.cosh_eq]
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
    linarith
  rcases le_total 0 y with hy | hy
  · calc Real.cosh y ^ p ≤ Real.exp y ^ p := Real.rpow_le_rpow (Real.cosh_pos _).le (h y hy) hp
      _ = Real.exp (p * y) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le
  · calc Real.cosh y ^ p = Real.cosh (-y) ^ p := by rw [Real.cosh_neg]
      _ ≤ Real.exp (-y) ^ p := Real.rpow_le_rpow (Real.cosh_pos _).le (h _ (by linarith)) hp
      _ = Real.exp (p * -y) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le

/-! ### One epoch -/

/-- Factor the balanced likelihood ratio using a common translation of the arguments
of `cosh` and `tanh`. The translation cancels in each exponential term because each
sign vector has exactly `k` entries of each sign. -/
private lemma samplerLR_balanced_eq {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) {a b : ℝ} (hb : b = a ^ 2 / 4) (c : ℝ)
    (z : ι → ℝ) :
    samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z
      = (∏ i, Real.exp (a / 2 * z i - b) * Real.cosh (a / 2 * z i - (1 + c) * b))
        * balW k (fun i => Real.tanh (a / 2 * z i - (1 + c) * b)) := by
  rw [samplerLR, sum_uniformSampler_mul, balW_eq_average hk hι, hι, mul_left_comm]
  refine congrArg ((((2 * k).choose k : ℕ) : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSk : #S = k := (mem_powersetCard.1 hS).2
  have hSc : #Sᶜ = k := by rw [card_compl, hι, hSk]; omega
  have e1 : ∀ y, Real.cosh y * (1 + Real.tanh y) = Real.exp y := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_div_cancel₀ _ (Real.cosh_pos y).ne', mul_one, Real.cosh_add_sinh]
  have e2 : ∀ y, Real.cosh y * (1 - Real.tanh y) = Real.exp (-y) := fun y => by
    rw [Real.tanh_eq_sinh_div_cosh, mul_sub, mul_div_cancel₀ _ (Real.cosh_pos y).ne', mul_one, Real.cosh_sub_sinh]
  set F : ι → ℝ := fun i => Real.exp (a / 2 * z i - b) * Real.cosh (a / 2 * z i - (1 + c) * b)
    * (if i ∈ S then 1 + Real.tanh (a / 2 * z i - (1 + c) * b) else 1 - Real.tanh (a / 2 * z i - (1 + c) * b)) with hF
  have p1 : ∏ i ∈ S, F i = (∏ i ∈ S, stepRatio a (z i)) * Real.exp (-(c * b)) ^ k := by
    rw [← hSk, ← prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hF, hi, ite_true]
    rw [mul_assoc, e1, stepRatio, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [hb]; ring
  have p2 : ∏ i ∈ Sᶜ, F i = Real.exp (c * b) ^ k := by
    rw [← hSc, ← prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hF, mem_compl.1 hi, ite_false]
    rw [mul_assoc, e2, ← Real.exp_add]
    congr 1; ring
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl S F, p1, p2, mul_assoc, ← mul_pow, ← Real.exp_add]
  simp

/-- The conditional likelihood ratio is nonnegative. -/
private lemma balW_nonneg' {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    0 ≤ balW k z := by
  rw [balW_eq_average hk hι]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => ?_)
  have := abs_le.1 (hz i)
  split_ifs <;> linarith

/-- The likelihood ratio of Poisson sampling at the rate `1/2`. -/
private lemma samplerLR_half_eq {a b : ℝ} (hb : b = a ^ 2 / 4) (z : ι → ℝ) :
    samplerLR (poissonSampler fun _ : ι => (1 / 2 : ℝ)) (fun _ : ι => stepRatio a) z
      = ∏ i, Real.exp (a / 2 * z i - b) * Real.cosh (a / 2 * z i - b) := by
  have h := Fintype.prod_add (fun i => 1 / 2 * stepRatio a (z i)) fun _ : ι => (1 - 1 / 2 : ℝ)
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, 1 / 2 * stepRatio a (z i)) * ∏ i ∈ Sᶜ, (1 - 1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by
        rw [← h]
        refine Finset.prod_congr rfl fun i _ => ?_
        have e1 : stepRatio a (z i) = Real.exp (a / 2 * z i - b) * Real.exp (a / 2 * z i - b) := by
          rw [stepRatio, ← Real.exp_add]; congr 1; rw [hb]; ring
        have e2 : Real.exp (a / 2 * z i - b) * Real.exp (-(a / 2 * z i - b)) = 1 := by rw [← Real.exp_add]; simp
        rw [Real.cosh_eq, e1]
        linear_combination (-1 / 2) * e2

/-- For `k ≥ 2` and `a > 0`, compare the remove moments of one epoch at order `p = 1 + α`
for `1/(2(2k − 1)) ≤ α ≤ 1/2`, including both endpoints. -/
theorem balanced_epoch_le {k : ℕ} (hk : 2 ≤ k) (hι : Fintype.card ι = 2 * k) {a α : ℝ} (ha : 0 < a)
    (hα0 : 1 / (2 * (2 * k - 1)) ≤ α) (hα1 : α ≤ 1 / 2) :
    ∫ x, samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) x ^ (1 + α) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫ x, samplerLR (poissonSampler fun _ : ι => (k : ℝ) / Fintype.card ι) (fun _ : ι => stepRatio a) x ^ (1 + α)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hαp : 0 < α := lt_of_lt_of_le (one_div_pos.2 (by linarith)) hα0
  have hrate : (k : ℝ) / Fintype.card ι = 1 / 2 := by rw [hι]; push_cast; field_simp
  rw [hrate]
  set b : ℝ≥0 := ⟨a ^ 2 / 4, by positivity⟩ with hbd
  have hb : (b : ℝ) = a ^ 2 / 4 := rfl
  have hb0 : b ≠ 0 := by
    intro h
    have : (b : ℝ) = 0 := by rw [h]; rfl
    rw [hb] at this
    have := pow_pos ha 2
    linarith
  set p : ℝ := 1 + α with hp
  have hp0 : 0 < p := by linarith
  -- the shifted coordinate, its density and the score
  set y : ℝ → ℝ := fun z => a / 2 * z - p * b with hy
  have hym : Measurable y := by fun_prop
  set g : ℝ → ℝ := fun z => (Real.exp (a / 2 * z - b) * Real.cosh (y z)) ^ p with hg
  have hgv : ∀ z, g z = Real.exp (p * (a / 2 * z - b)) * Real.cosh (y z) ^ p := fun z => by
    rw [hg]; simp only
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.cosh_pos _).le, ← Real.exp_mul, mul_comm p]
  have hg0 : ∀ z, 0 < g z := fun z => Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _)) _
  have hgm : Measurable g := by fun_prop
  have hexp : ∀ s t : ℝ, Integrable (fun z => Real.exp (s * z + t)) (gaussianReal 0 1) := fun s t => by
    simp only [Real.exp_add]
    exact (integrable_exp_mul_gaussianReal s).mul_const _
  have hgi : Integrable g (gaussianReal 0 1) := by
    refine ((hexp (p * a) (-(p * b) - p * (p * b))).add (hexp 0 (-(p * b) + p * (p * b)))).mono' hgm.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hg0 z).le, hgv]
    refine (mul_le_mul_of_nonneg_left (cosh_rpow_le hp0.le (y z)) (Real.exp_pos _).le).trans_eq ?_
    simp only [Pi.add_apply]
    rw [mul_add, ← Real.exp_add, ← Real.exp_add, hy]
    congr 2 <;> ring
  obtain ⟨hM, ν, hν, hν1, hνn⟩ := exists_tilted_pi (ι := ι) hgm hg0 hgi
  set M := ∫ z, g z ∂(gaussianReal 0 1) with hMd
  -- the moments of the score
  have hmean : ∀ f : ℝ → ℝ, Measurable f → ∫ z, f (y z) ∂ν = coshMean b p f := fun f hf => by
    have h1 : M = Real.exp (p ^ 2 * b / 2 - p * b) * ∫ x, Real.cosh x ^ p ∂(gaussianReal 0 b) := by
      rw [← integral_tilt hb p (h := fun x => Real.cosh x ^ p) (by fun_prop), hMd]
      exact integral_congr_ae (ae_of_all _ hgv)
    have h2 : ∫ z, g z * f (y z) ∂(gaussianReal 0 1)
        = Real.exp (p ^ 2 * b / 2 - p * b) * ∫ x, f x * Real.cosh x ^ p ∂(gaussianReal 0 b) := by
      rw [← integral_tilt hb p (h := fun x => f x * Real.cosh x ^ p) (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [hgv, hy]; ring)
    rw [hν1, h2, h1, coshMean, ← div_eq_inv_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have htm := measurable_tanh
  set t : ℝ → ℝ := fun z => Real.tanh (y z) with ht
  have htm' : Measurable t := htm.comp hym
  have ht1 : ∀ z, |t z| ≤ 1 := fun z => (Real.abs_tanh_lt_one _).le
  have m1 : ∫ z, t z ∂ν = 0 := by
    rw [ht, hmean Real.tanh htm]; exact coshMean_odd b p htm Real.tanh_neg
  have m3 : ∫ z, t z ^ 3 ∂ν = 0 := by
    rw [ht, hmean (fun x => Real.tanh x ^ 3) (htm.pow_const 3)]
    exact coshMean_odd b p (htm.pow_const 3) fun x => by rw [Real.tanh_neg]; ring
  have m2 : ∫ z, t z ^ 2 ∂ν = coshMean b p fun x => Real.tanh x ^ 2 := hmean _ (htm.pow_const 2)
  have m4 : ∫ z, t z ^ 4 ∂ν = coshMean b p fun x => Real.tanh x ^ 4 := hmean _ (htm.pow_const 4)
  obtain ⟨b1, b2, b3, b4⟩ := coshMean_basic hb0 p
  have hcore := balanced_core hk hι htm' ht1 m1 m2 m3 m4 b1 b2 b3 b4 (coshMean_fourth hb0 hp0.le) hα0 hα1
    (coshMean_log hb0 hαp hα1)
  -- balanced allocation
  have hL : ∫ x, samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) x ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = M ^ (2 * k) * ∫ x, balW k (fun i => t (x i)) ^ p ∂(Measure.pi fun _ : ι => ν) := by
    rw [← hι, ← hνn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [samplerLR_balanced_eq hk1 hι hb α x, Real.mul_rpow (Finset.prod_nonneg fun i _ =>
        (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le) (balW_nonneg' hk1 hι fun i => (Real.abs_tanh_lt_one _).le),
      ← Real.finsetProd_rpow _ _ fun i _ => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le]
  -- Poisson sampling
  have hR : ∫ x, samplerLR (poissonSampler fun _ : ι => (1 / 2 : ℝ)) (fun _ : ι => stepRatio a) x ^ p
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = (∫ z, (Real.exp (a / 2 * z - b) * Real.cosh (a / 2 * z - b)) ^ p ∂(gaussianReal 0 1)) ^ (2 * k) := by
    rw [← hι, ← integral_fintype_prod_eq_pow (ι := ι) fun z => (Real.exp (a / 2 * z - b) * Real.cosh (a / 2 * z - b)) ^ p]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [samplerLR_half_eq hb, Real.finsetProd_rpow _ _ fun i _ => (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le]
  -- the inequality of Jensen for one step
  have hJ : M * Real.cosh (α * b) ^ p
      ≤ ∫ z, (Real.exp (a / 2 * z - b) * Real.cosh (a / 2 * z - b)) ^ p ∂(gaussianReal 0 1) := by
    set f : ℝ → ℝ := fun z => Real.cosh (α * b) + t z * Real.sinh (α * b) with hf
    have hfm : Measurable f := by fun_prop
    have hsb : |Real.sinh (α * b)| ≤ Real.cosh (α * b) :=
      abs_le.2 ⟨by linarith [Real.exp_pos (α * b), Real.cosh_add_sinh (α * b)], (Real.sinh_lt_cosh _).le⟩
    have hts : ∀ z, |t z * Real.sinh (α * b)| ≤ Real.cosh (α * b) := fun z => by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ht1 z)).trans hsb
    have hf0 : ∀ z, 0 ≤ f z := fun z => by have := (abs_le.1 (hts z)).1; rw [hf]; simp only; linarith
    have hf1 : ∀ z, f z ≤ 2 * Real.cosh (α * b) := fun z => by
      have := (abs_le.1 (hts z)).2; rw [hf]; simp only; linarith
    have hfi : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable (2 * Real.cosh (α * b))
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf0 z)]; exact hf1 z)
    have hfpi : Integrable (fun z => f z ^ p) ν :=
      Integrable.of_bound (hfm.pow_const _).aestronglyMeasurable ((2 * Real.cosh (α * b)) ^ p) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 z) _)]
        exact Real.rpow_le_rpow (hf0 z) (hf1 z) hp0.le)
    have hti : Integrable t ν := Integrable.of_bound htm'.aestronglyMeasurable 1 (ae_of_all _ ht1)
    have hfv : ∫ z, f z ∂ν = Real.cosh (α * b) := by
      rw [hf, integral_add (integrable_const _) (hti.mul_const _), integral_mul_const, m1]
      simp
    have h := (convexOn_rpow (p := p) (by linarith)).map_integral_le (μ := ν) (f := f)
      (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici (ae_of_all _ hf0) hfi hfpi
    rw [hfv, hν1] at h
    have e : ∀ z, g z * f z ^ p = (Real.exp (a / 2 * z - b) * Real.cosh (a / 2 * z - b)) ^ p := fun z => by
      rw [hg]; simp only
      rw [← Real.mul_rpow (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le (hf0 z)]
      congr 1
      have e1 : a / 2 * z - b = y z + α * b := by rw [hy, hp]; ring
      have e2 : Real.cosh (y z) * t z = Real.sinh (y z) := by
        rw [ht]; simp only
        rw [Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne']
      rw [show Real.cosh (a / 2 * z - b) = Real.cosh (y z + α * b) by rw [e1], Real.cosh_add, ← e2, hf]
      ring
    simp only [e] at h
    rwa [← div_eq_inv_mul, le_div_iff₀ hM, mul_comm] at h
  rw [hL, hR]
  calc _ ≤ M ^ (2 * k) * (Real.cosh (α * b) ^ p) ^ (2 * k) := mul_le_mul_of_nonneg_left hcore (pow_pos hM _).le
    _ = (M * Real.cosh (α * b) ^ p) ^ (2 * k) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hM.le (Real.rpow_nonneg (Real.cosh_pos _).le _)) hJ _

/-! ### All epochs -/

omit [DecidableEq ι] in
private lemma samplerLR_nonneg₂ {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ℝ) (z : ι → ℝ) :
    0 ≤ samplerLR π (fun _ : ι => stepRatio a) z :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- For every real shift `a`, every finite number of independent epochs and every order
at or above the critical order, the balanced remove moment is at most the Poisson
remove moment at rate `1/2`. -/
theorem balanced_moment_le [Nonempty ι] {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) (a : ℝ) {p : ℝ}
    (hp : 1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1)) ≤ p) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a p
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a p := by
  have hkT : k ≤ Fintype.card ι := by omega
  rcases le_or_gt (3 / 2) p with h32 | h32
  · exact uniform_moment_le hkT a h32
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the critical order for `T = 2k`
  have hcrit : ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1)) = 1 / (2 * (2 * k - 1)) := by
    have h1 : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
    have h2 : (k : ℝ) ≠ 0 := by linarith
    rw [hι]; push_cast; field_simp; ring
  rw [hcrit] at hp
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this; norm_num at hp; linarith
    · exact h
  obtain ⟨α, rfl⟩ : ∃ α, p = 1 + α := ⟨p - 1, by ring⟩
  have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (by omega)
  have hP := (isSampler_poisson (ι := ι) (q := fun _ => (k : ℝ) / Fintype.card ι) (fun _ => by positivity)
    fun _ => (div_le_one hT).2 (Nat.cast_le.2 hkT))
  have hU := isSampler_uniform (ι := ι) hkT
  have e : samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a (1 + α)
      = samplerMoment (blockSampler fun _ : κ => poissonSampler fun _ : ι => (k : ℝ) / Fintype.card ι) a (1 + α) := by
    congr 1
    exact (blockSampler_poisson fun (_ : κ) (_ : ι) => (k : ℝ) / Fintype.card ι).symm
  rw [e, samplerMoment_block hP.1, samplerMoment_block hU.1]
  refine pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg (samplerLR_nonneg₂ hU.1 a z) _) ?_ _
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · -- the sign of the signal has no effect
    have hs : ∀ π : Finset ι → ℝ,
        ∫ z, samplerLR π (fun _ : ι => stepRatio a) z ^ (1 + α) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
          = ∫ z, samplerLR π (fun _ : ι => stepRatio (-a)) z ^ (1 + α) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := fun π => by
      rw [← gaussMoment_sq (1 + α) π fun _ => a, ← gaussMoment_sq (1 + α) π fun _ => -a]
      simp only [neg_sq]
    rw [hs, hs]
    exact balanced_epoch_le hk2 hι (neg_pos.2 ha) (by linarith) (by linarith)
  · -- no signal
    have h0 : ∀ z, stepRatio 0 z = 1 := fun z => by simp [stepRatio]
    simp only [samplerLR, h0, prod_const_one, mul_one, hU.2, hP.2, le_refl]
  · exact balanced_epoch_le hk2 hι ha (by linarith) (by linarith)

/-- **Both directions** of balanced allocation are at most the remove direction of Poisson sampling, from the critical order on. -/
theorem balanced_two_sided [Nonempty ι] {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) (a : ℝ) {p : ℝ}
    (hp : 1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1)) ≤ p) :
    max (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a p)
        (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - p))
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a p := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : (Fintype.card ι : ℝ) = 2 * k := by rw [hι]; push_cast; ring
  have hp1 : 1 ≤ p := by
    refine le_trans (le_add_of_nonneg_right ?_) hp
    rw [hT]; exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h := balanced_moment_le (κ := κ) hk hι a hp
  exact max_le h ((uniform_add_moment_le (by omega) a hp1).trans h)

/-- For `k ≥ 1`, `T = 2k` and a positive finite number of independent epochs,
`1 + (T − k)/(2k(T − 1))` is the least `r ≥ 1` such that the balanced remove moment
is at most the Poisson remove moment at rate `1/2` for every real `p ≥ r` and every
common shift `a > 0`. -/
theorem balanced_order_isLeast [Nonempty ι] [Nonempty κ] {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) :
    IsLeast {r : ℝ | 1 ≤ r ∧ ∀ p, r ≤ p → ∀ a : ℝ, 0 < a →
        samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a p
          ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a p}
      (1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1))) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : (Fintype.card ι : ℝ) = 2 * k := by rw [hι]; push_cast; ring
  have hc : 0 < ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1)) := by
    rw [hT]; exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  refine ⟨⟨by linarith, fun p hp a _ => balanced_moment_le hk hι a hp⟩, fun r hr => ?_⟩
  by_contra! hlt
  -- an order between `r` and the critical one
  set s := 1 + ((Fintype.card ι : ℝ) - k) / (2 * k * ((Fintype.card ι : ℝ) - 1)) with hs
  have h1 := hr.1
  obtain ⟨a₀, ha₀, h⟩ := poisson_lt_uniform_moment (κ := κ) (ι := ι) hk (by omega) (p := (r + s) / 2) (by linarith) (by linarith)
  exact absurd (hr.2 ((r + s) / 2) (by linarith) a₀ ha₀) (not_le.2 (h a₀ ha₀ le_rfl))

end DPLean
