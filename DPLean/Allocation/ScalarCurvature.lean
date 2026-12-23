import DPLean.Allocation.OrderThreshold

/-!
# The moment of one step as a function of the sampling rate

`stepMoment a p r = E (1 - r + r ξ) ^ p` for the likelihood ratio `ξ = exp (a z - a ^ 2 / 2)` of one Gaussian step. For each order
`p ≥ 3/2` its derivatives satisfy `r m'' r ≤ 2 (p - 1) m' r`.
-/

open MeasureTheory ProbabilityTheory

namespace DPLean

/-- The moment of the order `p` of the likelihood ratio of one Poisson step with the rate `r` and the signal `a`. For `0 ≤ r ≤ 1` the integral
is finite for each real `p`. -/
noncomputable def stepMoment (a p r : ℝ) : ℝ := ∫ z, (1 - r + r * stepRatio a z) ^ p ∂(gaussianReal 0 1)

/-! ### The powers of the likelihood ratio -/

private lemma curv_ratio_pos (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma curv_measurable (a : ℝ) : Measurable (stepRatio a) := by unfold stepRatio; fun_prop

private lemma curv_ratio_rpow (a s z : ℝ) :
    stepRatio a z ^ s = Real.exp (-(s * a ^ 2 / 2)) * Real.exp (s * a * z) := by
  rw [stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring

private lemma curv_integrable_rpow (a s : ℝ) :
    Integrable (fun z => stepRatio a z ^ s) (gaussianReal 0 1) := by
  simp only [curv_ratio_rpow]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma curv_integral_rpow (a s : ℝ) :
    ∫ z, stepRatio a z ^ s ∂(gaussianReal 0 1) = Real.exp (a ^ 2 * (s ^ 2 - s) / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * a)
  simp only [mgf, id] at h
  simp only [curv_ratio_rpow]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma curv_integrable_pow_mul (a : ℝ) (n : ℕ) : ∀ s : ℝ,
    Integrable (fun z => (stepRatio a z - 1) ^ n * stepRatio a z ^ s) (gaussianReal 0 1) := by
  induction n with
  | zero => intro s; simpa using curv_integrable_rpow a s
  | succ n ih =>
    intro s
    refine ((ih (s + 1)).sub (ih s)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    rw [Real.rpow_add_one (curv_ratio_pos a z).ne']
    ring

/-! ### The mixed moments `E (ξ - 1) ^ n (1 - r + r ξ) ^ s` -/

private lemma curv_base_pos {r v : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : 0 < v) : 0 < 1 - r + r * v := by
  rcases hr.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h hv
    linarith [hr.2]

/-- The base is between `1` and `v`, so each real power of it is at most the sum of the two powers. -/
private lemma curv_base_rpow_le {r v : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hv : 0 < v) (s : ℝ) :
    (1 - r + r * v) ^ s ≤ 1 + v ^ s := by
  have hp := curv_base_pos hr hv
  have h0 := (Real.rpow_pos_of_pos hv s).le
  obtain ⟨hr0, hr1⟩ := hr
  have key : (1 - r + r * v) ^ s ≤ 1 ^ s ∨ (1 - r + r * v) ^ s ≤ v ^ s := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 1 v with h | h
    · exact Or.inr (Real.rpow_le_rpow hp.le (by nlinarith) hs)
    · exact Or.inl (Real.rpow_le_rpow hp.le (by nlinarith) hs)
    · exact Or.inl (Real.rpow_le_rpow_of_nonpos one_pos (by nlinarith) hs)
    · exact Or.inr (Real.rpow_le_rpow_of_nonpos hv (by nlinarith) hs)
  rw [Real.one_rpow] at key
  rcases key with h | h <;> linarith

/-- The mixed moment. -/
private noncomputable def curvT (a : ℝ) (n : ℕ) (s r : ℝ) : ℝ :=
  ∫ z, (stepRatio a z - 1) ^ n * (1 - r + r * stepRatio a z) ^ s ∂(gaussianReal 0 1)

private lemma curv_meas (a : ℝ) (n : ℕ) (s r : ℝ) :
    AEStronglyMeasurable (fun z => (stepRatio a z - 1) ^ n * (1 - r + r * stepRatio a z) ^ s) (gaussianReal 0 1) :=
  ((((curv_measurable a).sub_const 1).pow_const n).mul
    ((((curv_measurable a).const_mul r).const_add (1 - r)).pow_const s)).aestronglyMeasurable

/-- The bound for all rates in `[0, 1]` at once. -/
private noncomputable def curvBd (a : ℝ) (n : ℕ) (s z : ℝ) : ℝ :=
  ‖(stepRatio a z - 1) ^ n * stepRatio a z ^ (0 : ℝ)‖ + ‖(stepRatio a z - 1) ^ n * stepRatio a z ^ s‖

private lemma curv_bd_integrable (a : ℝ) (n : ℕ) (s : ℝ) : Integrable (curvBd a n s) (gaussianReal 0 1) :=
  (curv_integrable_pow_mul a n 0).norm.add (curv_integrable_pow_mul a n s).norm

private lemma curv_norm_le (a : ℝ) (n : ℕ) (s z : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖(stepRatio a z - 1) ^ n * (1 - r + r * stepRatio a z) ^ s‖ ≤ curvBd a n s z := by
  have hv := curv_ratio_pos a z
  rw [curvBd, norm_mul, norm_mul, norm_mul, Real.rpow_zero, norm_one, ← mul_add,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (curv_base_pos hr hv) s).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hv s).le]
  exact mul_le_mul_of_nonneg_left (curv_base_rpow_le hr hv s) (norm_nonneg _)

private lemma curv_integrable (a : ℝ) (n : ℕ) (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z => (stepRatio a z - 1) ^ n * (1 - r + r * stepRatio a z) ^ s) (gaussianReal 0 1) :=
  (curv_bd_integrable a n s).mono' (curv_meas a n s r) (ae_of_all _ fun z => curv_norm_le a n s z hr)

private lemma curvT_continuousOn (a : ℝ) (n : ℕ) (s : ℝ) : ContinuousOn (curvT a n s) (Set.Icc 0 1) := by
  refine MeasureTheory.continuousOn_of_dominated (bound := curvBd a n s) (fun r _ => curv_meas a n s r)
    (fun r hr => ae_of_all _ fun z => curv_norm_le a n s z hr) (curv_bd_integrable a n s) (ae_of_all _ fun z => ?_)
  refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun r hr => ?_)
  exact Or.inl (curv_base_pos hr (curv_ratio_pos a z)).ne'

/-- The derivative with respect to the rate. -/
private lemma curvT_hasDerivAt (a : ℝ) (n : ℕ) (s : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (curvT a n s) (s * curvT a (n + 1) (s - 1) r) r := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (x₀ := r) (s := Set.Ioo 0 1)
    (F := fun y z => (stepRatio a z - 1) ^ n * (1 - y + y * stepRatio a z) ^ s)
    (F' := fun y z => s * ((stepRatio a z - 1) ^ (n + 1) * (1 - y + y * stepRatio a z) ^ (s - 1)))
    (bound := fun z => |s| * curvBd a (n + 1) (s - 1) z) (Ioo_mem_nhds hr.1 hr.2)
    (Filter.Eventually.of_forall fun y => curv_meas a n s y) (curv_integrable a n s (Set.Ioo_subset_Icc_self hr))
    ((curv_meas a (n + 1) (s - 1) r).const_mul s) (ae_of_all _ fun z y hy => ?_)
    ((curv_bd_integrable a (n + 1) (s - 1)).const_mul _) (ae_of_all _ fun z y hy => ?_)).2
  · rw [integral_const_mul] at h
    exact h
  · rw [norm_mul, Real.norm_eq_abs s]
    exact mul_le_mul_of_nonneg_left (curv_norm_le a (n + 1) (s - 1) z (Set.Ioo_subset_Icc_self hy)) (abs_nonneg s)
  · have hp := (curv_base_pos (Set.Ioo_subset_Icc_self hy) (curv_ratio_pos a z)).ne'
    have h0 : HasDerivAt (fun y : ℝ => 1 - y + y * stepRatio a z) (-1 + 1 * stepRatio a z) y :=
      ((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_id y).mul_const _)
    refine ((h0.rpow_const (p := s) (Or.inl hp)).const_mul ((stepRatio a z - 1) ^ n)).congr_deriv ?_
    ring

/-- `r (ξ - 1)` is the base minus `1`. -/
private lemma curvT_succ (a : ℝ) (n : ℕ) (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r * curvT a (n + 1) s r = curvT a n (s + 1) r - curvT a n s r := by
  unfold curvT
  rw [← integral_const_mul, ← integral_sub (curv_integrable a n (s + 1) hr) (curv_integrable a n s hr)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Real.rpow_add_one (curv_base_pos hr (curv_ratio_pos a z)).ne']
  ring

private lemma curv_mean (a : ℝ) : ∫ z, (stepRatio a z - 1) ∂(gaussianReal 0 1) = 0 := by
  have h1 : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by simpa using curv_integral_rpow a 1
  have h2 : Integrable (stepRatio a) (gaussianReal 0 1) := by simpa using curv_integrable_rpow a 1
  rw [integral_sub h2 (integrable_const _), h1]; simp

/-- The covariance of `ξ` and an increasing function of `ξ`. -/
private lemma curvT_one_nonneg (a : ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ curvT a 1 s r := by
  rw [← curv_mean a, curvT]
  have h2 : Integrable (stepRatio a) (gaussianReal 0 1) := by simpa using curv_integrable_rpow a 1
  refine integral_mono (h2.sub (integrable_const 1)) (curv_integrable a 1 s hr) fun z => ?_
  have hv := curv_ratio_pos a z
  have hp := curv_base_pos hr hv
  obtain ⟨hr0, hr1⟩ := hr
  dsimp only
  rw [pow_one]
  rcases le_total 1 (stepRatio a z) with h | h
  · have : 1 ≤ (1 - r + r * stepRatio a z) ^ s := Real.one_le_rpow (by nlinarith) hs
    nlinarith
  · have : (1 - r + r * stepRatio a z) ^ s ≤ 1 := Real.rpow_le_one hp.le (by nlinarith) hs
    nlinarith

private lemma curvT_even_nonneg (a : ℝ) {n : ℕ} (hn : Even n) (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ curvT a n s r :=
  integral_nonneg fun z => mul_nonneg (hn.pow_nonneg _) (Real.rpow_nonneg (curv_base_pos hr (curv_ratio_pos a z)).le _)

private lemma curvT_at_one (a s : ℝ) (n : ℕ) :
    curvT a n s 1 = ∫ z, (stepRatio a z - 1) ^ n * stepRatio a z ^ s ∂(gaussianReal 0 1) := by
  simp [curvT]

/-- The case `1/2 ≤ α < 1`, where `α = p - 1`. -/
private lemma curv_low (a : ℝ) {α : ℝ} (h1 : 1 / 2 ≤ α) (h2 : α < 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    α * (r * curvT a 2 (α - 1) r) ≤ curvT a 1 α r := by
  set G : ℝ → ℝ := fun x => curvT a 1 α x - α * (x * curvT a 2 (α - 1) x) with hG
  have hIoo : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  -- the derivative of `G`
  have hGd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (α * (1 - α) * x * curvT a 3 (α - 2) x) x := by
    intro x hx
    have d1 := curvT_hasDerivAt a 1 α hx
    have d2 := (((hasDerivAt_id x).mul (curvT_hasDerivAt a 2 (α - 1) hx))).const_mul α
    refine (d1.sub d2).congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]
    simp only [id, Nat.reduceAdd]
    ring
  have hGc : ContinuousOn G (Set.Icc 0 1) :=
    (curvT_continuousOn a 1 α).sub (continuousOn_const.mul (continuousOn_id.mul (curvT_continuousOn a 2 (α - 1))))
  -- the third moment decreases
  have h3 : AntitoneOn (curvT a 3 (α - 2)) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) (curvT_continuousOn a 3 (α - 2))
      (f' := fun x => (α - 2) * curvT a 4 (α - 2 - 1) x) ?_ ?_
    · rw [hIoo]; exact fun x hx => (curvT_hasDerivAt a 3 (α - 2) hx).hasDerivWithinAt
    · rw [hIoo]; exact fun x hx => mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (curvT_even_nonneg a (by decide) _ (Set.Ioo_subset_Icc_self hx))
  have hrI := Set.Ioo_subset_Icc_self hr
  have hα : 0 ≤ α * (1 - α) := mul_nonneg (by linarith) (by linarith)
  suffices h : 0 ≤ G r by simp only [hG] at h; linarith
  rcases le_total 0 (curvT a 3 (α - 2) r) with h | h
  · -- `G` increases on `[0, r]` and is zero at `0`
    have hsub : Set.Icc 0 r ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hr.2.le
    have hm : MonotoneOn G (Set.Icc 0 r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) (hGc.mono hsub)
        (f' := fun x => α * (1 - α) * x * curvT a 3 (α - 2) x) ?_ ?_
      · rw [interior_Icc]; exact fun x hx => (hGd x ⟨hx.1, hx.2.trans hr.2⟩).hasDerivWithinAt
      · rw [interior_Icc]; exact fun x hx => mul_nonneg (mul_nonneg hα hx.1.le)
          (h.trans (h3 (hsub (Set.Ioo_subset_Icc_self hx)) hrI hx.2.le))
    have h0 : G 0 = 0 := by
      simp only [hG, curvT, zero_mul, mul_zero, sub_zero, add_zero, Real.one_rpow, mul_one, pow_one]
      exact curv_mean a
    rw [← h0]
    exact hm (Set.left_mem_Icc.2 hr.1.le) (Set.right_mem_Icc.2 hr.1.le) hr.1.le
  · -- `G` decreases on `[r, 1]` and is not negative at `1`
    have hsub : Set.Icc r 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hr.1.le
    have hm : AntitoneOn G (Set.Icc r 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r 1) (hGc.mono hsub)
        (f' := fun x => α * (1 - α) * x * curvT a 3 (α - 2) x) ?_ ?_
      · rw [interior_Icc]; exact fun x hx => (hGd x ⟨hr.1.trans hx.1, hx.2⟩).hasDerivWithinAt
      · rw [interior_Icc]; exact fun x hx => mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hα (hr.1.trans hx.1).le) ((h3 hrI (hsub (Set.Ioo_subset_Icc_self hx)) hx.1.le).trans h)
    refine le_trans ?_ (hm (Set.left_mem_Icc.2 hr.2.le) (Set.right_mem_Icc.2 hr.2.le) hr.2.le)
    have e : G 1 = (1 - α) * Real.exp (a ^ 2 * ((α + 1) ^ 2 - (α + 1)) / 2)
        + (2 * α - 1) * Real.exp (a ^ 2 * (α ^ 2 - α) / 2)
        - α * Real.exp (a ^ 2 * ((α - 1) ^ 2 - (α - 1)) / 2) := by
      have i12 : Integrable (fun z => (1 - α) * stepRatio a z ^ (α + 1) + (2 * α - 1) * stepRatio a z ^ α)
          (gaussianReal 0 1) := ((curv_integrable_rpow a _).const_mul _).add ((curv_integrable_rpow a _).const_mul _)
      simp only [hG, one_mul, curvT_at_one]
      rw [← curv_integral_rpow, ← curv_integral_rpow, ← curv_integral_rpow, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (curv_integrable_pow_mul a 1 α) ((curv_integrable_pow_mul a 2 (α - 1)).const_mul α),
        ← integral_add ((curv_integrable_rpow a _).const_mul _) ((curv_integrable_rpow a _).const_mul _),
        ← integral_sub i12 ((curv_integrable_rpow a _).const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hv := (curv_ratio_pos a z).ne'
      have e1 : stepRatio a z ^ α = stepRatio a z ^ (α - 1) * stepRatio a z := by
        rw [← Real.rpow_add_one hv]; congr 1; ring
      dsimp only
      rw [Real.rpow_add_one hv, e1]
      ring
    -- the convexity of `exp`
    have hα0 : 0 < α := by linarith
    have hc := convexOn_exp.2 (Set.mem_univ (a ^ 2 * α)) (Set.mem_univ (0 : ℝ))
      (div_nonneg (by linarith) hα0.le : 0 ≤ (1 - α) / α) (div_nonneg (by linarith) hα0.le : 0 ≤ (2 * α - 1) / α)
      (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hα0.le
    have e2 : (1 - α) / α * (a ^ 2 * α) = a ^ 2 * (1 - α) := by field_simp
    have e3 : α * ((1 - α) / α * Real.exp (a ^ 2 * α) + (2 * α - 1) / α)
        = (1 - α) * Real.exp (a ^ 2 * α) + (2 * α - 1) := by field_simp
    rw [e2, e3] at hc'
    have f1 : Real.exp (a ^ 2 * ((α + 1) ^ 2 - (α + 1)) / 2)
        = Real.exp (a ^ 2 * (α ^ 2 - α) / 2) * Real.exp (a ^ 2 * α) := by
      rw [← Real.exp_add]; congr 1; ring
    have f2 : Real.exp (a ^ 2 * ((α - 1) ^ 2 - (α - 1)) / 2)
        = Real.exp (a ^ 2 * (α ^ 2 - α) / 2) * Real.exp (a ^ 2 * (1 - α)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, f1, f2]
    have := mul_nonneg (Real.exp_pos (a ^ 2 * (α ^ 2 - α) / 2)).le (sub_nonneg.2 hc')
    linarith

private lemma stepMoment_eq_curvT (a p : ℝ) : stepMoment a p = curvT a 0 p := by
  funext r; simp [stepMoment, curvT]

/-! ### The results -/

theorem stepMoment_zero (a p : ℝ) : stepMoment a p 0 = 1 := by
  simp [stepMoment]

/-- If the signal is zero, the likelihood ratio is `1`. (The noise is always the standard Gaussian.) -/
theorem stepMoment_zero_noise (p r : ℝ) : stepMoment 0 p r = 1 := by
  simp [stepMoment, stepRatio]

/-- The sign of `a` has no effect. For `0 ≤ r ≤ 1` both integrals are finite. -/
theorem stepMoment_abs (a p r : ℝ) : stepMoment |a| p r = stepMoment a p r := by
  rcases abs_choice a with h | h
  · rw [h]
  · rw [h]
    have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hmeas : Measurable fun z => (1 - r + r * stepRatio a z) ^ p :=
      (((curv_measurable a).const_mul r).const_add (1 - r)).pow_const p
    unfold stepMoment
    conv_rhs => rw [← hm]
    rw [integral_map measurable_neg.aemeasurable hmeas.aestronglyMeasurable]
    simp [stepRatio]

theorem continuousOn_stepMoment (a : ℝ) {p : ℝ} (hp : 1 ≤ p) : ContinuousOn (stepMoment a p) (Set.Icc 0 1) := by
  have _ := hp
  rw [stepMoment_eq_curvT]
  exact curvT_continuousOn a 0 p

theorem stepMoment_nonneg (a p : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ stepMoment a p r :=
  integral_nonneg fun z => Real.rpow_nonneg (curv_base_pos hr (curv_ratio_pos a z)).le _

/-- **The curvature.** For `p ≥ 3/2` and `0 < r < 1`, the first two derivatives of `m = stepMoment a p` in the rate are at least zero, and
`r * m'' r ≤ 2 * (p - 1) * m' r`. -/
theorem exists_stepMoment_deriv (a : ℝ) {p : ℝ} (hp : 3 / 2 ≤ p) :
    ∃ m₁ m₂ : ℝ → ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (stepMoment a p) (m₁ r) r ∧ HasDerivAt m₁ (m₂ r) r ∧
      0 ≤ m₁ r ∧ 0 ≤ m₂ r ∧ r * m₂ r ≤ 2 * (p - 1) * m₁ r := by
  refine ⟨fun r => p * curvT a 1 (p - 1) r, fun r => p * ((p - 1) * curvT a 2 (p - 1 - 1) r), fun r hr => ?_⟩
  have hrI := Set.Ioo_subset_Icc_self hr
  have hp0 : 0 ≤ p := by linarith
  have h1 : 0 ≤ curvT a 1 (p - 1) r := curvT_one_nonneg a (by linarith) hrI
  have h2 : 0 ≤ curvT a 2 (p - 1 - 1) r := curvT_even_nonneg a even_two _ hrI
  refine ⟨?_, (curvT_hasDerivAt a 1 (p - 1) hr).const_mul p, mul_nonneg hp0 h1,
    mul_nonneg hp0 (mul_nonneg (by linarith) h2), ?_⟩
  · rw [stepMoment_eq_curvT]
    exact curvT_hasDerivAt a 0 p hr
  have key : (p - 1) * (r * curvT a 2 (p - 1 - 1) r) ≤ 2 * (p - 1) * curvT a 1 (p - 1) r := by
    rcases lt_or_ge p 2 with h | h
    · have := curv_low a (α := p - 1) (by linarith) (by linarith) hr
      nlinarith
    · have e := curvT_succ a 1 (p - 1 - 1) hrI
      rw [sub_add_cancel] at e
      have h3 : 0 ≤ curvT a 1 (p - 1 - 1) r := curvT_one_nonneg a (by linarith) hrI
      have h4 : (0 : ℝ) ≤ p - 1 := by linarith
      norm_num at e
      rw [e]
      nlinarith [mul_nonneg h4 h3, mul_nonneg h4 h1]
  have := mul_le_mul_of_nonneg_left key hp0
  dsimp only
  linarith

end DPLean
