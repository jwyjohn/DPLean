import DPLean.Allocation.NegDep
import DPLean.Allocation.ScalarCurvature

/-!
# The moment of a sampler as a function of the variances

`gaussMoment p π t` is the moment of the order `p` of the likelihood ratio of the sampler `π`, if the step `i` has the squared signal `t i`.
A change of `t i` and a change of the weight of the coordinate `i` are related by a heat equation (`gaussMoment_heat`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

/-! ### Gaussian integration by parts -/

private lemma integrable_exp_abs (c : ℝ) : Integrable (fun y : ℝ => Real.exp (c * |y|)) (gaussianReal 0 1) :=
  integrable_exp_mul_abs (X := id) (integrable_exp_mul_gaussianReal c) (integrable_exp_mul_gaussianReal (-c))

private lemma integrable_mul_pdf {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun y => f y * gaussianPDFReal 0 1 y) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa only [toReal_gaussianPDF] using hf

private lemma hasDerivAt_pdf (y : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-(y * gaussianPDFReal 0 1 y)) y := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-y) y := by
    have := (((hasDerivAt_id y).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp only [id, NNReal.coe_one]
    norm_num
    ring
  have h2 := h.exp.const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  unfold gaussianPDFReal
  refine h2.congr_deriv ?_
  ring

/-- Gaussian integration by parts. -/
private lemma integral_id_mul_gaussian {h h' : ℝ → ℝ} (hd : ∀ y, HasDerivAt h (h' y) y)
    (h1 : Integrable h (gaussianReal 0 1)) (h2 : Integrable (fun y => y * h y) (gaussianReal 0 1))
    (h3 : Integrable h' (gaussianReal 0 1)) :
    ∫ y, y * h y ∂(gaussianReal 0 1) = ∫ y, h' y ∂(gaussianReal 0 1) := by
  have h4 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := h) (u' := h') (v := gaussianPDFReal 0 1)
    (v' := fun y => -(y * gaussianPDFReal 0 1 y)) (fun y _ => hd y) (fun y _ => hasDerivAt_pdf y)
    ((integrable_mul_pdf h2).neg.congr (ae_of_all _ fun y => by simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (integrable_mul_pdf h3) (integrable_mul_pdf h1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  calc ∫ y, gaussianPDFReal 0 1 y * (y * h y) = -∫ y, h y * -(y * gaussianPDFReal 0 1 y) := by
        rw [← integral_neg]; congr 1; ext y; ring
    _ = ∫ y, gaussianPDFReal 0 1 y * h' y := by
        rw [h4, neg_neg]; congr 1; ext y; ring

/-! ### The heat equation for functions with an exponential bound -/

section Heat

variable {M : Type*} [MeasurableSpace M] {ν : Measure M} [SFinite ν] {F F₁ F₂ : M → ℝ → ℝ} {G : M → ℝ} {c : ℝ}

private lemma exp_shift_le (hc : 0 ≤ c) (x a b y : ℝ) :
    Real.exp (c * |x + (a * y - b)|) ≤ Real.exp (c * (|x| + |b|)) * Real.exp (c * |a| * |y|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |x + (a * y - b)| ≤ |x| + (|a| * |y| + |b|) :=
    (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans (by rw [abs_mul])))
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

omit [MeasurableSpace M] in
private lemma nonneg_of_bound (hb : ∀ w u, |F w u| ≤ G w * Real.exp (c * |u|)) (w : M) : 0 ≤ G w :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb w 0)) (Real.exp_pos _)

omit [SFinite ν] in
private lemma integrable_shift (hc : 0 ≤ c) (hG : Integrable G ν) (hF : Measurable (Function.uncurry F))
    (hb : ∀ w u, |F w u| ≤ G w * Real.exp (c * |u|)) (x a b : ℝ) :
    Integrable (fun q : M × ℝ => F q.1 (x + (a * q.2 - b))) (ν.prod (gaussianReal 0 1)) := by
  refine Integrable.mono' (hG.mul_prod ((integrable_exp_abs (c * |a|)).const_mul (Real.exp (c * (|x| + |b|)))))
    (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · have h : Measurable fun q : M × ℝ => x + (a * q.2 - b) := by fun_prop
    exact hF.comp (measurable_fst.prodMk h)
  · rw [Real.norm_eq_abs]
    exact (hb _ _).trans (mul_le_mul_of_nonneg_left (exp_shift_le hc _ _ _ _) (nonneg_of_bound hb _))

omit [SFinite ν] in
/-- The derivative with respect to the shift. -/
private lemma hasDerivAt_shift (hc : 0 ≤ c) (hG : Integrable G ν) (hF : Measurable (Function.uncurry F))
    (hF₁ : Measurable (Function.uncurry F₁)) (hd : ∀ w u, HasDerivAt (F w) (F₁ w u) u)
    (hb : ∀ w u, |F w u| ≤ G w * Real.exp (c * |u|)) (hb₁ : ∀ w u, |F₁ w u| ≤ G w * Real.exp (c * |u|)) (a b x : ℝ) :
    HasDerivAt (fun x => ∫ q : M × ℝ, F q.1 (x + (a * q.2 - b)) ∂(ν.prod (gaussianReal 0 1)))
      (∫ q : M × ℝ, F₁ q.1 (x + (a * q.2 - b)) ∂(ν.prod (gaussianReal 0 1))) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x one_pos)
    (bound := fun q => G q.1 * (Real.exp (c * (|x| + 1 + |b|)) * Real.exp (c * |a| * |q.2|)))
    (F := fun x (q : M × ℝ) => F q.1 (x + (a * q.2 - b))) (F' := fun x (q : M × ℝ) => F₁ q.1 (x + (a * q.2 - b)))
    (Filter.Eventually.of_forall fun x => (integrable_shift hc hG hF hb x a b).aestronglyMeasurable)
    (integrable_shift hc hG hF hb x a b) (integrable_shift hc hG hF₁ hb₁ x a b).aestronglyMeasurable
    (ae_of_all _ fun q x' hx' => ?_) (hG.mul_prod ((integrable_exp_abs _).const_mul _)) (ae_of_all _ fun q x' _ => ?_)).2
  · rw [Real.norm_eq_abs]
    refine (hb₁ _ _).trans (mul_le_mul_of_nonneg_left ((exp_shift_le hc _ _ _ _).trans ?_) (nonneg_of_bound hb _))
    have h1 : |x'| ≤ |x| + 1 := by
      have := abs_sub_abs_le_abs_sub x' x
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      linarith
    gcongr
  · exact (hd q.1 (x' + (a * q.2 - b))).comp_add_const x' _

/-- The derivative with respect to the variance. -/
private lemma hasDerivAt_variance (hc : 0 ≤ c) (hG : Integrable G ν) (hF : Measurable (Function.uncurry F))
    (hF₁ : Measurable (Function.uncurry F₁)) (hF₂ : Measurable (Function.uncurry F₂))
    (hd : ∀ w u, HasDerivAt (F w) (F₁ w u) u) (hd₁ : ∀ w u, HasDerivAt (F₁ w) (F₂ w u) u)
    (hb : ∀ w u, |F w u| ≤ G w * Real.exp (c * |u|)) (hb₁ : ∀ w u, |F₁ w u| ≤ G w * Real.exp (c * |u|))
    (hb₂ : ∀ w u, |F₂ w u| ≤ G w * Real.exp (c * |u|)) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => ∫ q : M × ℝ, F q.1 (x + (√r * q.2 - r / 2)) ∂(ν.prod (gaussianReal 0 1)))
      ((∫ q : M × ℝ, F₂ q.1 (x + (√s * q.2 - s / 2)) ∂(ν.prod (gaussianReal 0 1))
        - ∫ q : M × ℝ, F₁ q.1 (x + (√s * q.2 - s / 2)) ∂(ν.prod (gaussianReal 0 1))) / 2) s := by
  have hG0 := nonneg_of_bound hb
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  set K : ℝ := 1 / (2 * √(s / 2)) + 1 / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hyexp : ∀ y : ℝ, |y| ≤ Real.exp |y| := fun y => by linarith [Real.add_one_le_exp |y|]
  have h1exp : ∀ y : ℝ, 1 ≤ Real.exp |y| := fun y => Real.one_le_exp (abs_nonneg y)
  -- the derivative of the integrand
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.prod (gaussianReal 0 1))
    (Ioo_mem_nhds (show s / 2 < s by linarith) (show s < 2 * s by linarith))
    (bound := fun q : M × ℝ => G q.1 * (Real.exp (c * (|x| + s)) * K * Real.exp ((c * √(2 * s) + 1) * |q.2|)))
    (F := fun r (q : M × ℝ) => F q.1 (x + (√r * q.2 - r / 2)))
    (F' := fun r (q : M × ℝ) => F₁ q.1 (x + (√r * q.2 - r / 2)) * (1 / (2 * √r) * q.2 - 1 / 2))
    (Filter.Eventually.of_forall fun r => (integrable_shift hc hG hF hb x √r (r / 2)).aestronglyMeasurable)
    (integrable_shift hc hG hF hb x √s (s / 2))
    ((integrable_shift hc hG hF₁ hb₁ x √s (s / 2)).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop)))
    (ae_of_all _ fun q r hr => ?_) (hG.mul_prod ((integrable_exp_abs _).const_mul _)) (ae_of_all _ fun q r hr => ?_)).2
  · -- the value of the derivative
    refine key.congr_deriv ?_
    have hi1 := integrable_shift hc hG hF₁ hb₁ x √s (s / 2)
    have hi2 := integrable_shift hc hG hF₂ hb₂ x √s (s / 2)
    have hiy : Integrable (fun q : M × ℝ => q.2 * F₁ q.1 (x + (√s * q.2 - s / 2))) (ν.prod (gaussianReal 0 1)) := by
      refine Integrable.mono' (hG.mul_prod ((integrable_exp_abs (c * |√s| + 1)).const_mul
        (Real.exp (c * (|x| + |s / 2|))))) (measurable_snd.aestronglyMeasurable.mul hi1.aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |q.2| * |F₁ q.1 (x + (√s * q.2 - s / 2))|
          ≤ Real.exp |q.2| * (G q.1 * (Real.exp (c * (|x| + |s / 2|)) * Real.exp (c * |√s| * |q.2|))) := by
            refine mul_le_mul (hyexp _) ((hb₁ _ _).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_shift_le hc _ _ _ _) (hG0 _)
        _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
    have hstein : ∫ q : M × ℝ, q.2 * F₁ q.1 (x + (√s * q.2 - s / 2)) ∂(ν.prod (gaussianReal 0 1))
        = √s * ∫ q : M × ℝ, F₂ q.1 (x + (√s * q.2 - s / 2)) ∂(ν.prod (gaussianReal 0 1)) := by
      rw [← integral_const_mul, integral_prod _ hiy, integral_prod _ (hi2.const_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [hiy.prod_right_ae, hi1.prod_right_ae, hi2.prod_right_ae] with w hw hw1 hw2
      refine integral_id_mul_gaussian (fun y => ?_) hw1 hw (hw2.const_mul _)
      have h1 : HasDerivAt (fun y => x + (√s * y - s / 2)) √s y := by
        simpa using (((hasDerivAt_id y).const_mul √s).sub_const (s / 2)).const_add x
      exact ((hd₁ w _).comp y h1).congr_deriv (mul_comm _ _)
    have : ∀ q : M × ℝ, F₁ q.1 (x + (√s * q.2 - s / 2)) * (1 / (2 * √s) * q.2 - 1 / 2)
        = 1 / (2 * √s) * (q.2 * F₁ q.1 (x + (√s * q.2 - s / 2))) - 1 / 2 * F₁ q.1 (x + (√s * q.2 - s / 2)) :=
      fun q => by ring
    simp only [this]
    rw [integral_sub (hiy.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul, hstein]
    field_simp
  · -- the bound
    have hr0 : 0 < r := by linarith [hr.1]
    have hrs : 0 < √r := Real.sqrt_pos.2 hr0
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : |F₁ q.1 (x + (√r * q.2 - r / 2))| ≤ G q.1 * (Real.exp (c * (|x| + s)) * Real.exp (c * √(2 * s) * |q.2|)) := by
      refine (hb₁ _ _).trans (mul_le_mul_of_nonneg_left ((exp_shift_le hc _ _ _ _).trans ?_) (hG0 _))
      rw [abs_of_pos hrs, abs_of_pos (half_pos hr0)]
      have := hr.2
      gcongr
      linarith
    have e2 : |1 / (2 * √r) * q.2 - 1 / 2| ≤ K * Real.exp |q.2| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * √r)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hK, add_mul]
      have h3 : 1 / (2 * √r) ≤ 1 / (2 * √(s / 2)) := by
        have := hr.1
        have : 0 < √(s / 2) := Real.sqrt_pos.2 (by linarith)
        gcongr
      refine add_le_add (mul_le_mul h3 (hyexp _) (abs_nonneg _) (by positivity)) ?_
      nlinarith [h1exp q.2]
    refine (mul_le_mul e1 e2 (abs_nonneg _) ((abs_nonneg _).trans e1)).trans (le_of_eq ?_)
    rw [add_mul _ (1 : ℝ) |q.2|, one_mul, Real.exp_add]; ring
  · -- the chain rule
    have hr0 : 0 < r := by linarith [hr.1]
    have h1 : HasDerivAt (fun r => x + (√r * q.2 - r / 2)) (1 / (2 * √r) * q.2 - 1 / 2) r :=
      (((Real.hasDerivAt_sqrt hr0.ne').mul_const q.2).sub ((hasDerivAt_id r).div_const 2)).const_add x
    exact (hd q.1 _).comp r h1

end Heat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The moment of the order `p`. The step `i` has the signal `√(t i)`, so it is zero for `t i ≤ 0`. If `π` is a sampler, the integral is finite for
each real `p`. -/
noncomputable def gaussMoment (p : ℝ) (π : Finset ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∫ z, samplerLR π (fun i => stepRatio √(t i)) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)

/-- The mean of the power `p - 1` of the likelihood ratio, if the set of the steps is `S`. The definition also applies if `π S = 0`. -/
noncomputable def shiftMoment (p : ℝ) (π : Finset ι → ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  ∫ z, (∏ i ∈ S, stepRatio √(t i) (z i)) * samplerLR π (fun i => stepRatio √(t i)) z ^ (p - 1)
    ∂(Measure.pi fun _ : ι => gaussianReal 0 1)

/-! ### Bounds for the likelihood ratio -/

omit [DecidableEq ι] in
private lemma integrable_expSum (c : ℝ) :
    Integrable (fun z : ι → ℝ => Real.exp (c * ∑ i, |z i|)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ y => Real.exp (c * |y|))
    fun _ => integrable_exp_abs c
  simpa only [← Real.exp_sum, ← Finset.mul_sum] using h

private lemma stepRatio_pos' (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma stepRatio_zero' (z : ℝ) : stepRatio 0 z = 1 := by simp [stepRatio]

private lemma stepRatio_le {a c : ℝ} (h : |a| ≤ c) (z : ℝ) : stepRatio a z ≤ Real.exp (c * |z|) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : a * z ≤ |a| * |z| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg z), sq_nonneg a]

private lemma integrable_stepRatio' (a : ℝ) : Integrable (stepRatio a) (gaussianReal 0 1) := by
  have h : stepRatio a = fun z => Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := by
    ext z; rw [stepRatio, ← Real.exp_add]; congr 1; ring
  rw [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integral_stepRatio' (a : ℝ) : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simp only [mgf, id] at h
  have h1 : stepRatio a = fun z => Real.exp (-(a ^ 2 / 2)) * Real.exp (a * z) := by
    ext z; rw [stepRatio, ← Real.exp_add]; congr 1; ring
  rw [h1, integral_const_mul, h, ← Real.exp_add, ← Real.exp_zero]
  congr 1; push_cast; ring

omit [Fintype ι] [DecidableEq ι] in
private lemma prod_stepRatio_nonneg (a : ι → ℝ) (S : Finset ι) (z : ι → ℝ) : 0 ≤ ∏ i ∈ S, stepRatio (a i) (z i) :=
  Finset.prod_nonneg fun _ _ => (stepRatio_pos' _ _).le

omit [DecidableEq ι] in
private lemma prod_stepRatio_le {a : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |a i| ≤ c) (S : Finset ι) (z : ι → ℝ) :
    ∏ i ∈ S, stepRatio (a i) (z i) ≤ Real.exp (c * ∑ i, |z i|) := by
  refine (Finset.prod_le_prod₀ (fun i _ => (stepRatio_pos' _ _).le) fun i _ => stepRatio_le (h i) (z i)).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

omit [DecidableEq ι] in
private lemma LR_nonneg {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a z : ι → ℝ) :
    0 ≤ samplerLR π (fun i => stepRatio (a i)) z :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (prod_stepRatio_nonneg a S z)

omit [DecidableEq ι] in
private lemma LR_pos {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (h0 : 0 < ∑ S, π S) (a z : ι → ℝ) :
    0 < samplerLR π (fun i => stepRatio (a i)) z := by
  obtain ⟨S, hS, h⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ : Finset ι => (0 : ℝ)) (g := π) (by simpa using h0)
  exact Finset.sum_pos' (fun S _ => mul_nonneg (hπ S) (prod_stepRatio_nonneg a S z))
    ⟨S, hS, mul_pos h (Finset.prod_pos fun _ _ => stepRatio_pos' _ _)⟩

omit [DecidableEq ι] in
private lemma LR_le {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) {a : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |a i| ≤ c)
    (z : ι → ℝ) : samplerLR π (fun i => stepRatio (a i)) z ≤ (∑ S, π S) * Real.exp (c * ∑ i, |z i|) := by
  rw [samplerLR, Finset.sum_mul]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (prod_stepRatio_le hc h S z) (hπ S)

omit [DecidableEq ι] in
private lemma LR_rpow_le {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) {a : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |a i| ≤ c)
    {r : ℝ} (hr : 0 ≤ r) (z : ι → ℝ) :
    samplerLR π (fun i => stepRatio (a i)) z ^ r ≤ (∑ S, π S) ^ r * Real.exp (c * r * ∑ i, |z i|) := by
  refine (Real.rpow_le_rpow (LR_nonneg hπ a z) (LR_le hπ hc h z) hr).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Finset.sum_nonneg fun S _ => hπ S) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; ring

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_prod_stepRatio (a : ι → ℝ) (S : Finset ι) :
    Continuous fun z : ι → ℝ => ∏ i ∈ S, stepRatio (a i) (z i) := by
  unfold stepRatio; fun_prop

omit [DecidableEq ι] in
private lemma continuous_LR (π : Finset ι → ℝ) (a : ι → ℝ) : Continuous (samplerLR π fun i => stepRatio (a i)) :=
  continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_prod_stepRatio a S)

omit [DecidableEq ι] in
private lemma abs_le_sum_abs (a : ι → ℝ) (i : ι) : |a i| ≤ ∑ i, |a i| :=
  Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

omit [DecidableEq ι] in
private lemma integrable_prod_mul_LR {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ι → ℝ) (S : Finset ι) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => (∏ i ∈ S, stepRatio (a i) (z i)) * samplerLR π (fun i => stepRatio (a i)) z ^ r)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set c := ∑ i, |a i| with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Integrable.mono' ((integrable_expSum (c + c * r)).const_mul ((∑ S, π S) ^ r))
    ((continuous_prod_stepRatio a S).measurable.mul
      ((continuous_LR π a).measurable.pow_const r)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (prod_stepRatio_nonneg a S z) (Real.rpow_nonneg (LR_nonneg hπ a z) _))]
  refine (mul_le_mul (prod_stepRatio_le hc0 (abs_le_sum_abs a) S z) (LR_rpow_le hπ hc0 (abs_le_sum_abs a) hr z)
    (Real.rpow_nonneg (LR_nonneg hπ a z) _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [add_mul, Real.exp_add]; ring

omit [DecidableEq ι] in
private lemma integrable_LR_rpow {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => samplerLR π (fun i => stepRatio (a i)) z ^ r) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  simpa using integrable_prod_mul_LR hπ a ∅ hr

/-! ### One coordinate against the others -/

/-- A new independent value for the coordinate `j` does not change the law. -/
private lemma measurePreserving_update' (j : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hm : Measurable (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2) := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h1 : (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s j Set.univ)) ×ˢ (s j) := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h'
      · simpa [Function.update_of_ne hi] using h i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), h1, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← Finset.prod_erase_mul (a := j) (s := univ) (f := fun i =>
      gaussianReal 0 1 (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma integral_update {f : (ι → ℝ) → ℝ} (hf : Measurable f) (j : ι) :
    ∫ z, f z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ q : (ι → ℝ) × ℝ, f (Function.update q.1 j q.2) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hm := measurePreserving_update' (ι := ι) j
  conv_lhs => rw [← hm.map_eq]
  exact integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable

/-- The part of the likelihood ratio without the coordinate `i`. -/
private noncomputable def partA (π : Finset ι → ℝ) (ρ : ι → ℝ → ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  ∑ S, if i ∈ S then 0 else π S * ∏ l ∈ S, ρ l (z l)

/-- The factor of the coordinate `i` in the likelihood ratio. -/
private noncomputable def partB (π : Finset ι → ℝ) (ρ : ι → ℝ → ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  ∑ S, if i ∈ S then π S * ∏ l ∈ S.erase i, ρ l (z l) else 0

omit [Fintype ι] in
private lemma prod_update_erase {ρ ρ' : ι → ℝ → ℝ} {i : ι} (h : ∀ l, l ≠ i → ρ' l = ρ l) {S : Finset ι} (hS : i ∈ S)
    (z : ι → ℝ) (y : ℝ) :
    ∏ l ∈ S, ρ' l (Function.update z i y l) = ρ' i y * ∏ l ∈ S.erase i, ρ l (z l) := by
  rw [← Finset.mul_prod_erase S _ hS, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), h l (Finset.ne_of_mem_erase hl)]

private lemma mul_partB {ρ ρ' : ι → ℝ → ℝ} {i : ι} (h : ∀ l, l ≠ i → ρ' l = ρ l) (π : Finset ι → ℝ) (z : ι → ℝ) (y : ℝ) :
    ρ' i y * partB π ρ i z = ∑ S, if i ∈ S then π S * ∏ l ∈ S, ρ' l (Function.update z i y l) else 0 := by
  rw [partB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · rw [prod_update_erase h hS]; ring
  · simp

private lemma LR_update {ρ ρ' : ι → ℝ → ℝ} {i : ι} (h : ∀ l, l ≠ i → ρ' l = ρ l) (π : Finset ι → ℝ) (x : ℝ) (z : ι → ℝ)
    (y : ℝ) : samplerLR (tiltAt π i x) ρ' (Function.update z i y)
      = partA π ρ i z + Real.exp x * ρ' i y * partB π ρ i z := by
  rw [mul_assoc, mul_partB h, partA, Finset.mul_sum, ← Finset.sum_add_distrib, samplerLR]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold tiltAt
  split_ifs with hS
  · ring
  · rw [mul_zero, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl' : l ≠ i := fun e => hS (e ▸ hl)
    rw [Function.update_of_ne hl', h l hl']

omit [Fintype ι] in
private lemma tiltAt_zero (π : Finset ι → ℝ) (i : ι) : tiltAt π i 0 = π := by
  ext S; simp [tiltAt]

private lemma LR_update_zero {ρ ρ' : ι → ℝ → ℝ} {i : ι} (h : ∀ l, l ≠ i → ρ' l = ρ l) (π : Finset ι → ℝ) (z : ι → ℝ)
    (y : ℝ) : samplerLR π ρ' (Function.update z i y) = partA π ρ i z + ρ' i y * partB π ρ i z := by
  have := LR_update h π 0 z y
  rwa [tiltAt_zero, Real.exp_zero, one_mul] at this

private lemma partA_nonneg {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ι → ℝ) (i : ι) (z : ι → ℝ) :
    0 ≤ partA π (fun l => stepRatio (a l)) i z :=
  Finset.sum_nonneg fun S _ => by
    split_ifs
    exacts [le_rfl, mul_nonneg (hπ S) (prod_stepRatio_nonneg a S z)]

private lemma partB_nonneg {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ι → ℝ) (i : ι) (z : ι → ℝ) :
    0 ≤ partB π (fun l => stepRatio (a l)) i z :=
  Finset.sum_nonneg fun S _ => by
    split_ifs
    exacts [mul_nonneg (hπ S) (prod_stepRatio_nonneg a _ z), le_rfl]

private lemma continuous_partA (π : Finset ι → ℝ) (a : ι → ℝ) (i : ι) :
    Continuous (partA π (fun l => stepRatio (a l)) i) :=
  continuous_finsetSum _ fun S _ => by
    split_ifs
    exacts [continuous_const, continuous_const.mul (continuous_prod_stepRatio a S)]

private lemma continuous_partB (π : Finset ι → ℝ) (a : ι → ℝ) (i : ι) :
    Continuous (partB π (fun l => stepRatio (a l)) i) :=
  continuous_finsetSum _ fun S _ => by
    split_ifs
    exacts [continuous_const.mul (continuous_prod_stepRatio a _), continuous_const]

/-- The sum of the two parts is the likelihood ratio without a signal in the step `i`. -/
private lemma partA_add_partB (π : Finset ι → ℝ) (a : ι → ℝ) (i : ι) (z : ι → ℝ) :
    partA π (fun l => stepRatio (a l)) i z + partB π (fun l => stepRatio (a l)) i z
      = samplerLR π (fun l => stepRatio (Function.update a i 0 l)) z := by
  have h := LR_update_zero (ρ := fun l => stepRatio (a l)) (ρ' := fun l => stepRatio (Function.update a i 0 l)) (i := i)
    (fun l hl => by simp only [Function.update_of_ne hl]) π z (z i)
  rw [Function.update_eq_self] at h
  simp only [Function.update_self, stepRatio_zero', one_mul] at h
  exact h.symm

/-! ### The function of the log weight -/

section Power

variable {A B p : ℝ}

private lemma power_hasDerivAt (hB : 0 ≤ B) (hA : 0 ≤ A) (hAB : 0 < A + B) (r u : ℝ) :
    HasDerivAt (fun u => (A + Real.exp u * B) ^ r) (Real.exp u * B * r * (A + Real.exp u * B) ^ (r - 1)) u := by
  have hV : 0 < A + Real.exp u * B := by
    rcases hB.eq_or_lt with h | h
    · simpa [← h] using hAB
    · have := mul_pos (Real.exp_pos u) h; linarith
  exact (((Real.hasDerivAt_exp u).mul_const B).const_add A).rpow_const (Or.inl hV.ne')

private lemma power_bounds (hp : 1 ≤ p) (hB : 0 ≤ B) (hA : 0 ≤ A) (hAB : 0 < A + B) (u : ℝ) :
    |(A + Real.exp u * B) ^ p| ≤ p ^ 2 * (A + B) ^ p * Real.exp (p * |u|) ∧
    |Real.exp u * B * p * (A + Real.exp u * B) ^ (p - 1)| ≤ p ^ 2 * (A + B) ^ p * Real.exp (p * |u|) ∧
    |Real.exp u * B * p * (A + Real.exp u * B) ^ (p - 1)
      + Real.exp u * B * p * (Real.exp u * B * (p - 1) * (A + Real.exp u * B) ^ (p - 1 - 1))|
        ≤ p ^ 2 * (A + B) ^ p * Real.exp (p * |u|) := by
  have he : 0 ≤ Real.exp u * B := mul_nonneg (Real.exp_pos u).le hB
  have hV : 0 < A + Real.exp u * B := by
    rcases hB.eq_or_lt with h | h
    · simpa [← h] using hAB
    · have := mul_pos (Real.exp_pos u) h; linarith
  have h1 : (A + Real.exp u * B) ^ p ≤ (A + B) ^ p * Real.exp (p * |u|) := by
    have h2 : A + Real.exp u * B ≤ (A + B) * Real.exp |u| := by
      have h3 : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
      have h4 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.2 (le_abs_self u)
      nlinarith [mul_le_mul_of_nonneg_right h4 hB, mul_le_mul_of_nonneg_left h3 hA]
    refine (Real.rpow_le_rpow hV.le h2 (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hAB.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm p]
  rw [Real.rpow_sub_one hV.ne' (p - 1), Real.rpow_sub_one hV.ne' p]
  set V := A + Real.exp u * B with hVdef
  set e := Real.exp u * B with hedef
  have hθ0 : 0 ≤ e / V := div_nonneg he hV.le
  have hθ1 : e / V ≤ 1 := (div_le_one hV).2 (by linarith)
  have hP : 0 ≤ V ^ p := Real.rpow_nonneg hV.le _
  have key : ∀ k : ℝ, 0 ≤ k → k ≤ p ^ 2 → |V ^ p * k| ≤ p ^ 2 * (A + B) ^ p * Real.exp (p * |u|) := fun k hk hk2 => by
    rw [abs_of_nonneg (mul_nonneg hP hk)]
    calc V ^ p * k ≤ V ^ p * p ^ 2 := mul_le_mul_of_nonneg_left hk2 hP
      _ ≤ ((A + B) ^ p * Real.exp (p * |u|)) * p ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
      _ = _ := by ring
  have hpp : p ≤ p ^ 2 := by nlinarith
  refine ⟨by simpa using key 1 zero_le_one (by nlinarith), ?_, ?_⟩
  · have h5 : e * p * (V ^ p / V) = V ^ p * (p * (e / V)) := by ring
    rw [h5]
    exact key _ (by positivity) (by nlinarith)
  · have h5 : e * p * (V ^ p / V) + e * p * (e * (p - 1) * (V ^ p / V / V))
        = V ^ p * (p * (e / V) * (1 + (p - 1) * (e / V))) := by ring
    rw [h5]
    have h6 : 0 ≤ (p - 1) * (e / V) := mul_nonneg (by linarith) hθ0
    have h7 : (p - 1) * (e / V) ≤ p - 1 := by nlinarith
    refine key _ (by positivity) ?_
    calc p * (e / V) * (1 + (p - 1) * (e / V)) ≤ p * 1 * (1 + (p - 1)) := by gcongr
      _ = p ^ 2 := by ring

end Power

theorem continuousOn_gaussMoment {p : ℝ} (hp : 1 ≤ p) :
    ContinuousOn (fun x : (Finset ι → ℝ) × (ι → ℝ) => gaussMoment p x.1 x.2) {x | ∀ S, 0 ≤ x.1 S} := by
  intro x₀ hx₀
  have hp0 : 0 ≤ p := by linarith
  -- a neighborhood with uniform bounds
  set c : ℝ := ∑ i, (√(x₀.2 i) + 1) with hc
  have hci : ∀ i, √(x₀.2 i) + 1 ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => √(x₀.2 i) + 1) (fun i _ => by positivity) (Finset.mem_univ i)
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => by positivity
  have h1 : ∀ᶠ x : (Finset ι → ℝ) × (ι → ℝ) in nhds x₀, ∀ i, √(x.2 i) < √(x₀.2 i) + 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have h : Continuous fun x : (Finset ι → ℝ) × (ι → ℝ) => √(x.2 i) := by fun_prop
    exact (h.tendsto x₀).eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ x : (Finset ι → ℝ) × (ι → ℝ) in nhds x₀, ∑ S, x.1 S < ∑ S, x₀.1 S + 1 := by
    have h : Continuous fun x : (Finset ι → ℝ) × (ι → ℝ) => ∑ S, x.1 S := by fun_prop
    exact (h.tendsto x₀).eventually_lt_const (lt_add_one _)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (∑ S, x₀.1 S + 1) ^ p * Real.exp (c * p * ∑ i, |z i|)) ?_ ?_ ((integrable_expSum _).const_mul _) ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((continuous_LR x.1 fun i => √(x.2 i)).measurable.pow_const p).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx hx1 hx2
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (LR_nonneg hx _ z) _)]
    refine (LR_rpow_le hx hc0 (fun i => ?_) hp0 z).trans ?_
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (hx1 i).le.trans (hci i)
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Finset.sum_nonneg fun S _ => hx S) hx2.le hp0) (Real.exp_pos _).le
  · refine ae_of_all _ fun z => ?_
    have h : Continuous fun x : (Finset ι → ℝ) × (ι → ℝ) => samplerLR x.1 (fun i => stepRatio √(x.2 i)) z := by
      unfold samplerLR stepRatio; fun_prop
    exact ((h.rpow_const fun _ => Or.inr hp0).tendsto x₀).mono_left nhdsWithin_le_nhds

theorem gaussMoment_pos {p : ℝ} (hp : 1 ≤ p) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (h0 : 0 < ∑ S, π S) (t : ι → ℝ) :
    0 < gaussMoment p π t := by
  have h : ∀ z, 0 < samplerLR π (fun i => stepRatio √(t i)) z ^ p := fun z => Real.rpow_pos_of_pos (LR_pos hπ h0 _ z) _
  refine (integral_pos_iff_support_of_nonneg (fun z => (h z).le) (integrable_LR_rpow hπ _ (by linarith))).2 ?_
  rw [Function.support_eq_univ fun z => (h z).ne', measure_univ]
  exact one_pos

theorem gaussMoment_const_mul (p : ℝ) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) {c : ℝ} (hc : 0 ≤ c) (t : ι → ℝ) :
    gaussMoment p (fun S => c * π S) t = c ^ p * gaussMoment p π t := by
  rw [gaussMoment, gaussMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : samplerLR (fun S => c * π S) (fun i => stepRatio √(t i)) z = c * samplerLR π (fun i => stepRatio √(t i)) z := by
    simp only [samplerLR, Finset.mul_sum, mul_assoc]
  simp only [h]
  exact Real.mul_rpow hc (LR_nonneg hπ _ z)

/-- No signal. -/
theorem gaussMoment_zero (p : ℝ) {π : Finset ι → ℝ} (hs : IsSampler π) : gaussMoment p π 0 = 1 := by
  have h : ∀ z, samplerLR π (fun i => stepRatio √((0 : ι → ℝ) i)) z = 1 := fun z => by
    simp [samplerLR, stepRatio_zero', hs.2]
  simp only [gaussMoment, h, Real.one_rpow]
  simp

/-- The signal is `√s` in the step `j` and zero in the other steps. -/
theorem gaussMoment_single (p : ℝ) {π : Finset ι → ℝ} (hs : IsSampler π) (j : ι) (s : ℝ) :
    gaussMoment p π (Function.update 0 j s) = stepMoment √s p (incl π j) := by
  have h : ∀ z : ι → ℝ, samplerLR π (fun i => stepRatio √((Function.update 0 j s : ι → ℝ) i)) z
      = 1 - incl π j + incl π j * stepRatio √s (z j) := fun z => by
    have h1 : ∀ S : Finset ι, ∏ i ∈ S, stepRatio √((Function.update 0 j s : ι → ℝ) i) (z i)
        = if j ∈ S then stepRatio √s (z j) else 1 := fun S => by
      have h2 : ∀ i, stepRatio √((Function.update 0 j s : ι → ℝ) i) (z i) = if j = i then stepRatio √s (z j) else 1 := by
        intro i
        by_cases hi : j = i
        · subst hi; simp
        · simp [Function.update_of_ne (Ne.symm hi), hi, stepRatio_zero']
      simp only [h2, Finset.prod_ite_eq]
    simp only [samplerLR, h1]
    have h3 : 1 - incl π j = ∑ S, π S - incl π j := by rw [hs.2]
    rw [h3, incl, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp only [gaussMoment, h, stepMoment]
  refine integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := j)
    (f := fun y => (1 - incl π j + incl π j * stepRatio √s y) ^ p) (Measurable.aestronglyMeasurable ?_)
  unfold stepRatio
  exact Measurable.pow_const (by fun_prop) _

/-- The signs of the signals have no effect. If `π` is a sampler, both integrals are finite for each real `p`. -/
theorem gaussMoment_sq (p : ℝ) (π : Finset ι → ℝ) (a : ι → ℝ) :
    gaussMoment p π (fun i => a i ^ 2)
      = ∫ z, samplerLR π (fun i => stepRatio (a i)) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  -- change the sign of the coordinates with `a i < 0`
  set e : ι → ℝ := fun i => if a i < 0 then -1 else 1 with he
  have hm : MeasurePreserving (fun (z : ι → ℝ) i => e i * z i) (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    refine measurePreserving_pi (fun _ : ι => gaussianReal 0 1) (fun _ : ι => gaussianReal 0 1)
      (f := fun i y => e i * y) fun i => ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    have h2 : e i ^ 2 = 1 := by simp only [he]; split_ifs <;> norm_num
    congr 1
    · simp
    · ext; simp [h2]
  have h : ∀ z : ι → ℝ, samplerLR π (fun i => stepRatio √(a i ^ 2)) z
      = samplerLR π (fun i => stepRatio (a i)) (fun i => e i * z i) := fun z => by
    unfold samplerLR
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Real.sqrt_sq_eq_abs, stepRatio, sq_abs]
    congr 2
    simp only [he]
    split_ifs with h1
    · rw [abs_of_neg h1]; ring
    · rw [abs_of_nonneg (not_lt.1 h1)]; ring
  simp only [gaussMoment, h]
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable ((continuous_LR π a).measurable.pow_const p).aestronglyMeasurable).symm

/-- One more step. -/
private lemma shiftMoment_le_insert {p : ℝ} (hp : 1 ≤ p) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (t : ι → ℝ) (S : Finset ι)
    {i : ι} (hi : i ∉ S) : shiftMoment p π t S ≤ shiftMoment p π t (insert i S) := by
  have hp1 : 0 ≤ p - 1 := by linarith
  set ρ : ι → ℝ → ℝ := fun l => stepRatio √(t l) with hρ
  set A := partA π ρ i with hA
  set B := partB π ρ i with hB
  have hA0 : ∀ z, 0 ≤ A z := partA_nonneg hπ (fun l => √(t l)) i
  have hB0 : ∀ z, 0 ≤ B z := partB_nonneg hπ (fun l => √(t l)) i
  have hi1 := integrable_prod_mul_LR hπ (fun l => √(t l)) S hp1
  have hi2 := integrable_prod_mul_LR hπ (fun l => √(t l)) (insert i S) hp1
  have hm := measurePreserving_update' (ι := ι) i
  -- the difference is an integral over the coordinate `i` and the other coordinates
  rw [← sub_nonneg, shiftMoment, shiftMoment, ← integral_sub hi2 hi1]
  have hi3 := hm.integrable_comp_of_integrable (hi2.sub hi1)
  have hmeas : Measurable fun z : ι → ℝ => (∏ l ∈ insert i S, stepRatio √(t l) (z l)) * samplerLR π (fun l => stepRatio √(t l)) z ^ (p - 1)
      - (∏ l ∈ S, stepRatio √(t l) (z l)) * samplerLR π (fun l => stepRatio √(t l)) z ^ (p - 1) :=
    ((continuous_prod_stepRatio _ _).measurable.mul ((continuous_LR π _).measurable.pow_const _)).sub
      ((continuous_prod_stepRatio _ _).measurable.mul ((continuous_LR π _).measurable.pow_const _))
  rw [integral_update hmeas i]
  -- a lower bound with the integral `0`
  have hint : Integrable (fun z => (∏ l ∈ S, stepRatio √(t l) (z l)) * (A z + B z) ^ (p - 1))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    have h1 := integrable_prod_mul_LR hπ (Function.update (fun l => √(t l)) i 0) S hp1
    refine h1.congr (ae_of_all _ fun z => ?_)
    simp only [hA, hB, hρ, partA_add_partB π (fun l => √(t l)) i z]
    congr 1
    exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)]
  have hstep : Integrable (fun y => stepRatio √(t i) y - 1) (gaussianReal 0 1) :=
    (integrable_stepRatio' _).sub (integrable_const 1)
  have hzero : ∫ q : (ι → ℝ) × ℝ, ((∏ l ∈ S, stepRatio √(t l) (q.1 l)) * (A q.1 + B q.1) ^ (p - 1)) * (stepRatio √(t i) q.2 - 1)
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
    rw [integral_prod_mul (fun z : ι → ℝ => (∏ l ∈ S, stepRatio √(t l) (z l)) * (A z + B z) ^ (p - 1))
      fun y => stepRatio √(t i) y - 1, integral_sub (integrable_stepRatio' _) (integrable_const 1), integral_stepRatio']
    simp
  refine hzero.symm.trans_le (integral_mono (hint.mul_prod hstep) hi3 fun q => ?_)
  have h1 : ∏ l ∈ S, stepRatio √(t l) (Function.update q.1 i q.2 l) = ∏ l ∈ S, stepRatio √(t l) (q.1 l) :=
    Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)]
  have h2 : samplerLR π (fun l => stepRatio √(t l)) (Function.update q.1 i q.2) = A q.1 + stepRatio √(t i) q.2 * B q.1 :=
    LR_update_zero (ρ := ρ) (ρ' := ρ) (fun _ _ => rfl) π q.1 q.2
  simp only [Finset.prod_insert hi, Function.update_self, h1, h2]
  have h3 : 0 ≤ ∏ l ∈ S, stepRatio √(t l) (q.1 l) := prod_stepRatio_nonneg _ S q.1
  generalize ∏ l ∈ S, stepRatio √(t l) (q.1 l) = P at h3 ⊢
  have h4 := stepRatio_pos' √(t i) q.2
  generalize stepRatio √(t i) q.2 = r at h4 ⊢
  have h5 : 0 ≤ (r - 1) * ((A q.1 + r * B q.1) ^ (p - 1) - (A q.1 + B q.1) ^ (p - 1)) := by
    rcases le_total 1 r with h | h
    · refine mul_nonneg (by linarith) (sub_nonneg.2 (Real.rpow_le_rpow (add_nonneg (hA0 _) (hB0 _)) ?_ hp1))
      nlinarith [hB0 q.1]
    · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 (Real.rpow_le_rpow
        (add_nonneg (hA0 _) (mul_nonneg h4.le (hB0 _))) ?_ hp1))
      nlinarith [hB0 q.1]
  nlinarith [mul_nonneg h3 h5]

theorem shiftMoment_mono {p : ℝ} (hp : 1 ≤ p) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (t : ι → ℝ) : Monotone (shiftMoment p π t) :=
  Finset.monotone_iff_forall_le_insert.2 fun S _ hi => shiftMoment_le_insert hp hπ t S hi

/-- A shift in a step with `t i ≤ 0` has no effect. -/
theorem shiftMoment_inter (p : ℝ) (π : Finset ι → ℝ) (t : ι → ℝ) (S : Finset ι) :
    shiftMoment p π t S = shiftMoment p π t (S ∩ univ.filter fun i => 0 < t i) := by
  unfold shiftMoment
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : ∏ i ∈ S ∩ univ.filter (fun i => 0 < t i), stepRatio √(t i) (z i) = ∏ i ∈ S, stepRatio √(t i) (z i) := by
    refine Finset.prod_subset Finset.inter_subset_left fun i hi hi' => ?_
    have h1 : t i ≤ 0 := not_lt.1 fun h => hi' (by simp [hi, h])
    rw [Real.sqrt_eq_zero_of_nonpos h1, stepRatio_zero']
  simp only [h]

theorem sum_shiftMoment {p : ℝ} (hp : 1 ≤ p) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (t : ι → ℝ) :
    ∑ S, π S * shiftMoment p π t S = gaussMoment p π t := by
  have hp1 : 0 ≤ p - 1 := by linarith
  simp only [shiftMoment, gaussMoment, ← integral_const_mul]
  rw [← integral_finsetSum _ fun S _ => (integrable_prod_mul_LR hπ (fun l => √(t l)) S hp1).const_mul (π S)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : ∑ S, π S * ((∏ i ∈ S, stepRatio √(t i) (z i)) * samplerLR π (fun i => stepRatio √(t i)) z ^ (p - 1))
      = samplerLR π (fun i => stepRatio √(t i)) z * samplerLR π (fun i => stepRatio √(t i)) z ^ (p - 1) := by
    conv_rhs => enter [1]; rw [samplerLR]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp only [h]
  have hL := LR_nonneg hπ (fun i => √(t i)) z
  generalize samplerLR π (fun i => stepRatio √(t i)) z = L at hL ⊢
  rcases hL.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_sub_one h0.ne']; field_simp

/-- **The heat equation.** Here `D` is the derivative with respect to the log weight `x` of the coordinate `i`. -/
theorem gaussMoment_heat {p : ℝ} (hp : 1 ≤ p) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (h0 : 0 < ∑ S, π S) {t : ι → ℝ} {i : ι}
    (hi : 0 < t i) :
    ∃ (D : ℝ → ℝ) (d₂ : ℝ), (∀ x, HasDerivAt (fun x => gaussMoment p (tiltAt π i x) t) (D x) x) ∧ HasDerivAt D d₂ 0 ∧
      HasDerivAt (fun s => gaussMoment p π (Function.update t i s)) ((d₂ - D 0) / 2) (t i) ∧
      D 0 = p * ∑ S, if i ∈ S then π S * shiftMoment p π t S else 0 := by
  have hp0 : 0 ≤ p := by linarith
  set ρ : ι → ℝ → ℝ := fun l => stepRatio √(t l) with hρ
  set A := partA π ρ i with hA
  set B := partB π ρ i with hB
  have hA0 : ∀ z, 0 ≤ A z := partA_nonneg hπ (fun l => √(t l)) i
  have hB0 : ∀ z, 0 ≤ B z := partB_nonneg hπ (fun l => √(t l)) i
  have hAm : Measurable A := (continuous_partA π (fun l => √(t l)) i).measurable
  have hBm : Measurable B := (continuous_partB π (fun l => √(t l)) i).measurable
  have hABe : ∀ z, A z + B z = samplerLR π (fun l => stepRatio (Function.update (fun l => √(t l)) i 0 l)) z :=
    partA_add_partB π (fun l => √(t l)) i
  have hAB : ∀ z, 0 < A z + B z := fun z => by rw [hABe]; exact LR_pos hπ h0 _ z
  -- the integrand and its derivatives with respect to the log weight
  set F : (ι → ℝ) → ℝ → ℝ := fun z u => (A z + Real.exp u * B z) ^ p with hF
  set F₁ : (ι → ℝ) → ℝ → ℝ := fun z u => Real.exp u * B z * p * (A z + Real.exp u * B z) ^ (p - 1) with hF₁
  set F₂ : (ι → ℝ) → ℝ → ℝ := fun z u => Real.exp u * B z * p * (A z + Real.exp u * B z) ^ (p - 1)
    + Real.exp u * B z * p * (Real.exp u * B z * (p - 1) * (A z + Real.exp u * B z) ^ (p - 1 - 1)) with hF₂
  have hVm : ∀ r : ℝ, Measurable fun q : (ι → ℝ) × ℝ => (A q.1 + Real.exp q.2 * B q.1) ^ r := fun r =>
    Measurable.pow_const (by fun_prop) r
  have hem : Measurable fun q : (ι → ℝ) × ℝ => Real.exp q.2 * B q.1 := by fun_prop
  have mF : Measurable (Function.uncurry F) := hVm p
  have mF₁ : Measurable (Function.uncurry F₁) := (hem.mul_const p).mul (hVm _)
  have mF₂ : Measurable (Function.uncurry F₂) :=
    ((hem.mul_const p).mul (hVm _)).add ((hem.mul_const p).mul ((hem.mul_const (p - 1)).mul (hVm _)))
  have dF : ∀ z u, HasDerivAt (F z) (F₁ z u) u := fun z u => power_hasDerivAt (hB0 z) (hA0 z) (hAB z) p u
  have dF₁ : ∀ z u, HasDerivAt (F₁ z) (F₂ z u) u := fun z u =>
    (((Real.hasDerivAt_exp u).mul_const (B z)).mul_const p).mul (power_hasDerivAt (hB0 z) (hA0 z) (hAB z) (p - 1) u)
  have hb := fun z u => power_bounds hp (hB0 z) (hA0 z) (hAB z) u
  have hG : Integrable (fun z => p ^ 2 * (A z + B z) ^ p) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    simp only [hABe]
    exact (integrable_LR_rpow hπ _ hp0).const_mul _
  -- the moment as an integral of `F`
  have hexp : ∀ {s : ℝ}, 0 ≤ s → ∀ x y, Real.exp x * stepRatio √s y = Real.exp (x + (√s * y - s / 2)) := fun hs x y => by
    rw [stepRatio, Real.sq_sqrt hs, ← Real.exp_add]
  have hmom : ∀ {s : ℝ}, 0 ≤ s → ∀ x, gaussMoment p (tiltAt π i x) (Function.update t i s)
      = ∫ q : (ι → ℝ) × ℝ, F q.1 (x + (√s * q.2 - s / 2)) ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    intro s hs x
    rw [gaussMoment, integral_update ((continuous_LR _ fun l => √(Function.update t i s l)).measurable.pow_const p) i]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h := LR_update (ρ := ρ) (ρ' := fun l => stepRatio √(Function.update t i s l)) (i := i)
      (fun l hl => by simp only [hρ, Function.update_of_ne hl]) π x q.1 q.2
    simp only [Function.update_self, hexp hs] at h
    simp only [h, hF, hA, hB]
  refine ⟨fun x => ∫ q : (ι → ℝ) × ℝ, F₁ q.1 (x + (√(t i) * q.2 - t i / 2))
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)),
    ∫ q : (ι → ℝ) × ℝ, F₂ q.1 (0 + (√(t i) * q.2 - t i / 2))
      ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)), fun x => ?_, ?_, ?_, ?_⟩
  · have h1 : (fun x => gaussMoment p (tiltAt π i x) t) = fun x => ∫ q : (ι → ℝ) × ℝ, F q.1 (x + (√(t i) * q.2 - t i / 2))
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      ext x
      rw [← hmom hi.le x, Function.update_eq_self]
    rw [h1]
    exact hasDerivAt_shift hp0 hG mF mF₁ dF (fun z u => (hb z u).1) (fun z u => (hb z u).2.1) _ _ x
  · exact hasDerivAt_shift hp0 hG mF₁ mF₂ dF₁ (fun z u => (hb z u).2.1) (fun z u => (hb z u).2.2) _ _ 0
  · refine (hasDerivAt_variance hp0 hG mF mF₁ mF₂ dF dF₁ (fun z u => (hb z u).1) (fun z u => (hb z u).2.1)
      (fun z u => (hb z u).2.2) 0 hi).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hi] with s hs
    rw [← hmom hs.le 0, tiltAt_zero]
  · -- the first derivative as a sum
    have hp1 : 0 ≤ p - 1 := by linarith
    have hint : ∀ S, Integrable (fun z => if i ∈ S then π S * ((∏ l ∈ S, stepRatio √(t l) (z l))
        * samplerLR π (fun l => stepRatio √(t l)) z ^ (p - 1)) else 0) (Measure.pi fun _ : ι => gaussianReal 0 1) := fun S => by
      split_ifs
      exacts [(integrable_prod_mul_LR hπ (fun l => √(t l)) S hp1).const_mul (π S), integrable_zero _ _ _]
    have h1 : (∑ S, if i ∈ S then π S * shiftMoment p π t S else 0)
        = ∫ z, ∑ S, (if i ∈ S then π S * ((∏ l ∈ S, stepRatio √(t l) (z l))
          * samplerLR π (fun l => stepRatio √(t l)) z ^ (p - 1)) else 0) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
      rw [integral_finsetSum _ fun S _ => hint S]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [integral_const_mul, shiftMoment]
      · simp
    have hmeas : Measurable fun z : ι → ℝ => ∑ S, (if i ∈ S then π S * ((∏ l ∈ S, stepRatio √(t l) (z l))
          * samplerLR π (fun l => stepRatio √(t l)) z ^ (p - 1)) else 0) :=
      Finset.measurable_fun_sum _ fun S _ => by
        split_ifs
        exacts [((continuous_prod_stepRatio _ S).measurable.mul ((continuous_LR π _).measurable.pow_const _)).const_mul _,
          measurable_const]
    rw [h1, integral_update hmeas i, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h2 := LR_update_zero (ρ := ρ) (ρ' := ρ) (i := i) (fun _ _ => rfl) π q.1 q.2
    have h3 := mul_partB (ρ := ρ) (ρ' := ρ) (i := i) (fun _ _ => rfl) π q.1 q.2
    have h4 : ρ i q.2 = Real.exp (0 + (√(t i) * q.2 - t i / 2)) := by rw [← hexp hi.le, Real.exp_zero, one_mul]
    have h5 : (∑ S, if i ∈ S then π S * ((∏ l ∈ S, stepRatio √(t l) (Function.update q.1 i q.2 l))
          * samplerLR π (fun l => stepRatio √(t l)) (Function.update q.1 i q.2) ^ (p - 1)) else 0)
        = (ρ i q.2 * B q.1) * (A q.1 + ρ i q.2 * B q.1) ^ (p - 1) := by
      rw [← h2, h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    simp only [h5, hF₁, ← h4]
    ring

end DPLean
