import Mathlib

/-!
# Two bounds for the KL divergence from the line between two laws

Let `P = h N` with `a ≤ h ≤ b`, `0 < a`, and `P_t = (1 - t) N + t P`. Then
`KL(P ‖ N) = ∫₀¹ (1 - t) F_t dt`, `F_t = ∫ (dP - dN)² / dP_t`.

* `klDiv_le_of_dual`: an upper bound for `F_t` in dual form gives an upper bound for the KL divergence.
* `le_klDiv_of_secondMoment`: a statistic with a small second moment under each `P_t` gives a lower bound.
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace DPLean

private lemma one_add_mul_pos {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    0 < 1 + t * (x - 1) := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos h hx, ht.2]

/-- `klFun` as an integral over the segment from `1` to `x`. -/
theorem klFun_eq_integral {x : ℝ} (hx : 0 < x) :
    klFun x = ∫ t in (0 : ℝ)..1, (1 - t) * ((x - 1) ^ 2 / (1 + t * (x - 1))) := by
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < 1 + t * (x - 1) := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact one_add_mul_pos ht hx
  -- an antiderivative
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => x * Real.log (1 + t * (x - 1)) - t * (x - 1))
      ((1 - t) * ((x - 1) ^ 2 / (1 + t * (x - 1)))) t := fun t ht => by
    have h0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => 1 + t * (x - 1)) (x - 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (x - 1)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => t * (x - 1)) (x - 1) t := by
      simpa using (hasDerivAt_id t).mul_const (x - 1)
    refine (((h1.log h0).const_mul x).sub h2).congr_deriv ?_
    rw [mul_div_assoc', mul_div_assoc', div_sub' h0, div_left_inj' h0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, klFun_apply]
  · simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun t ht => (hpos t ht).ne'

variable {Ω : Type*} [MeasurableSpace Ω] {P N : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure N]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure N] in
/-- An integral with respect to a law with a density. -/
private lemma integral_of_density {h : Ω → ℝ} (hh : Measurable h) (hh0 : ∀ ω, 0 ≤ h ω)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) (g : Ω → ℝ) :
    ∫ ω, g ω ∂P = ∫ ω, h ω * g ω ∂N := by
  rw [hP, integral_withDensity_eq_integral_toReal_smul hh.ennreal_ofReal
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (hh0 ω), smul_eq_mul]

/-- The denominator is at least `min a 1`. -/
private lemma min_le_one_add_mul {t x a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : a ≤ x) :
    min a 1 ≤ 1 + t * (x - 1) := by
  have h1 := min_le_left a 1
  have h2 := min_le_right a 1
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans hx) ht.1,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ht.2)]

/-- The divergence as an integral over the line between the two laws. -/
private lemma klDiv_eq_line {h : Ω → ℝ} (hh : Measurable h) {a b : ℝ} (ha : 0 < a)
    (hah : ∀ ω, a ≤ h ω) (hhb : ∀ ω, h ω ≤ b)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) :
    klDiv P N = ENNReal.ofReal
        (∫ t in (0 : ℝ)..1, (1 - t) * ∫ ω, (h ω - 1) ^ 2 / (1 + t * (h ω - 1)) ∂N) ∧
      IntervalIntegrable (fun t => (1 - t) * ∫ ω, (h ω - 1) ^ 2 / (1 + t * (h ω - 1)) ∂N)
        volume 0 1 := by
  have hh0 : ∀ ω, 0 < h ω := fun ω => ha.trans_le (hah ω)
  have hc : 0 < min a 1 := lt_min ha one_pos
  have hac : P ≪ N := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  -- the integrand is bounded on the product space
  have hint : Integrable (Function.uncurry fun (t : ℝ) ω =>
      (1 - t) * ((h ω - 1) ^ 2 / (1 + t * (h ω - 1)))) ((volume.restrict (Ioc 0 1)).prod N) := by
    refine Integrable.of_bound (C := (max 1 b) ^ 2 / min a 1) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold Function.uncurry
      fun_prop
    · have h1 : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod N), p.1 ∈ Ioc (0 : ℝ) 1 := by
        have : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_fst.ae this
      filter_upwards [h1] with p hp
      have hp' : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
      have h2 := min_le_one_add_mul hp' (hah p.2)
      have h3 : |h p.2 - 1| ≤ max 1 b := by
        rw [abs_le]
        constructor
        · linarith [le_max_left 1 b, hh0 p.2]
        · linarith [le_max_right 1 b, hhb p.2]
      have h4 : (h p.2 - 1) ^ 2 ≤ (max 1 b) ^ 2 := by
        rw [← sq_abs]; gcongr
      have h5 : (h p.2 - 1) ^ 2 / (1 + p.1 * (h p.2 - 1)) ≤ (max 1 b) ^ 2 / min a 1 := by
        gcongr
      have h6 : 0 ≤ (h p.2 - 1) ^ 2 / (1 + p.1 * (h p.2 - 1)) :=
        div_nonneg (sq_nonneg _) (hc.le.trans h2)
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hp.2]) h6)]
      nlinarith [hp.1]
  have hint' : Integrable (Function.uncurry fun (t : ℝ) ω =>
      (1 - t) * ((h ω - 1) ^ 2 / (1 + t * (h ω - 1)))) ((volume.restrict (uIoc 0 1)).prod N) := by
    rwa [uIoc_of_le zero_le_one]
  constructor
  · have h1 : (fun ω => ENNReal.ofReal (klFun (P.rnDeriv N ω).toReal))
        =ᵐ[N] fun ω => ENNReal.ofReal (klFun (h ω)) := by
      have h2 : P.rnDeriv N =ᵐ[N] fun ω => ENNReal.ofReal (h ω) := by
        conv_lhs => rw [hP]
        exact Measure.rnDeriv_withDensity _ hh.ennreal_ofReal
      filter_upwards [h2] with ω hω
      rw [hω, ENNReal.toReal_ofReal (hh0 ω).le]
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      continuous_klFun.continuousOn
    have h3 : Integrable (fun ω => klFun (h ω)) N :=
      Integrable.of_bound (measurable_klFun.comp hh).aestronglyMeasurable D
        (ae_of_all _ fun ω => hD _ ⟨hah ω, hhb ω⟩)
    rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_congr_ae h1,
      ← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun ω => klFun_nonneg (hh0 ω).le)]
    congr 1
    simp_rw [← integral_const_mul]
    rw [intervalIntegral_integral_swap hint']
    exact integral_congr_ae (ae_of_all _ fun ω => klFun_eq_integral (hh0 ω))
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (hint.integral_prod_left).congr (ae_of_all _ fun t => ?_)
    simp only [Function.uncurry]
    rw [integral_const_mul]

private lemma integral_one_sub_mul_const (c : ℝ) : ∫ t in (0 : ℝ)..1, (1 - t) * c = c / 2 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

/-- A bounded measurable function is integrable. -/
private lemma integrable_of_abs_le {M : Measure Ω} [IsFiniteMeasure M] {φ : Ω → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) : Integrable φ M :=
  Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)

omit [IsProbabilityMeasure P] in
/-- The integral with respect to the mixture `(1 - t) N + t P`. -/
private lemma line_integral_eq {h : Ω → ℝ} (hh : Measurable h) {b : ℝ}
    (hh0 : ∀ ω, 0 ≤ h ω) (hhb : ∀ ω, h ω ≤ b)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) {φ : Ω → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) (t : ℝ) :
    (1 - t) * (∫ ω, φ ω ∂N) + t * ∫ ω, φ ω ∂P = ∫ ω, (1 + t * (h ω - 1)) * φ ω ∂N := by
  have i1 : Integrable φ N := integrable_of_abs_le hφ hC
  have i2 : Integrable (fun ω => h ω * φ ω) N := by
    refine i1.bdd_mul hh.aestronglyMeasurable (c := b) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hh0 ω)]; exact hhb ω
  rw [integral_of_density hh hh0 hP, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

omit [IsProbabilityMeasure P] in
/-- The difference of the integrals. -/
private lemma sub_integral_eq {h : Ω → ℝ} (hh : Measurable h) {b : ℝ}
    (hh0 : ∀ ω, 0 ≤ h ω) (hhb : ∀ ω, h ω ≤ b)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) {φ : Ω → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) :
    (∫ ω, φ ω ∂P) - ∫ ω, φ ω ∂N = ∫ ω, (h ω - 1) * φ ω ∂N := by
  have i1 : Integrable φ N := integrable_of_abs_le hφ hC
  have i2 : Integrable (fun ω => h ω * φ ω) N := by
    refine i1.bdd_mul hh.aestronglyMeasurable (c := b) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hh0 ω)]; exact hhb ω
  rw [integral_of_density hh hh0 hP, ← integral_sub i2 i1]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

theorem klDiv_le_of_dual {h : Ω → ℝ} (hh : Measurable h) {a b : ℝ} (ha : 0 < a)
    (hah : ∀ ω, a ≤ h ω) (hhb : ∀ ω, h ω ≤ b)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) {W : ℝ} (hW : 0 ≤ W)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, ∀ φ : Ω → ℝ, Measurable φ → (∃ C, ∀ ω, |φ ω| ≤ C) →
      ((∫ ω, φ ω ∂P) - ∫ ω, φ ω ∂N) ^ 2
        ≤ W * ((1 - t) * (∫ ω, φ ω ^ 2 ∂N) + t * ∫ ω, φ ω ^ 2 ∂P)) :
    klDiv P N ≤ ENNReal.ofReal (W / 2) := by
  have hh0 : ∀ ω, 0 < h ω := fun ω => ha.trans_le (hah ω)
  have hc : 0 < min a 1 := lt_min ha one_pos
  obtain ⟨h1, h2⟩ := klDiv_eq_line hh ha hah hhb hP
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_one_sub_mul_const W]
  refine intervalIntegral.integral_mono_on zero_le_one h2
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  -- the optimal test function
  set F := ∫ ω, (h ω - 1) ^ 2 / (1 + t * (h ω - 1)) ∂N with hF
  set φ : Ω → ℝ := fun ω => (h ω - 1) / (1 + t * (h ω - 1)) with hφ
  have hφm : Measurable φ := by rw [hφ]; fun_prop
  have hpos : ∀ ω, 0 < 1 + t * (h ω - 1) := fun ω => one_add_mul_pos ht (hh0 ω)
  have hφC : ∀ ω, |φ ω| ≤ max 1 b / min a 1 := fun ω => by
    have h3 : |h ω - 1| ≤ max 1 b := by
      rw [abs_le]
      constructor
      · linarith [le_max_left 1 b, hh0 ω]
      · linarith [le_max_right 1 b, hhb ω]
    rw [hφ]
    simp only [abs_div, abs_of_pos (hpos ω)]
    have := min_le_one_add_mul ht (hah ω)
    gcongr
  have hφC2 : ∀ ω, |φ ω ^ 2| ≤ (max 1 b / min a 1) ^ 2 := fun ω => by
    rw [abs_pow]
    have := hφC ω
    gcongr
  have e1 : (∫ ω, φ ω ∂P) - ∫ ω, φ ω ∂N = F := by
    rw [sub_integral_eq hh (fun ω => (hh0 ω).le) hhb hP hφm hφC]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hφ]; ring)
  have e2 : (1 - t) * (∫ ω, φ ω ^ 2 ∂N) + t * ∫ ω, φ ω ^ 2 ∂P = F := by
    rw [line_integral_eq hh (fun ω => (hh0 ω).le) hhb hP (hφm.pow_const 2) hφC2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := (hpos ω).ne'
    simp only [hφ]
    field_simp
  have key := H t ht φ hφm ⟨_, hφC⟩
  rw [e1, e2] at key
  by_contra hlt
  push Not at hlt
  nlinarith [hW.trans_lt hlt]

theorem le_klDiv_of_secondMoment {h : Ω → ℝ} (hh : Measurable h) {a b : ℝ} (ha : 0 < a)
    (hah : ∀ ω, a ≤ h ω) (hhb : ∀ ω, h ω ≤ b)
    (hP : P = N.withDensity fun ω => ENNReal.ofReal (h ω)) {L : Ω → ℝ} (hL : Measurable L)
    {C : ℝ} (hC : ∀ ω, |L ω| ≤ C) {W : ℝ} (hW : 0 < W)
    (H : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * (∫ ω, L ω ^ 2 ∂N) + t * (∫ ω, L ω ^ 2 ∂P) ≤ W) :
    ENNReal.ofReal (((∫ ω, L ω ∂P) - ∫ ω, L ω ∂N) ^ 2 / (2 * W)) ≤ klDiv P N := by
  have hh0 : ∀ ω, 0 < h ω := fun ω => ha.trans_le (hah ω)
  have hc : 0 < min a 1 := lt_min ha one_pos
  obtain ⟨h1, h2⟩ := klDiv_eq_line hh ha hah hhb hP
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  set D := (∫ ω, L ω ∂P) - ∫ ω, L ω ∂N with hD
  rw [show D ^ 2 / (2 * W) = (D ^ 2 / W) / 2 by field_simp, ← integral_one_sub_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) h2 fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  have hpos : ∀ ω, 0 < 1 + t * (h ω - 1) := fun ω => one_add_mul_pos ht (hh0 ω)
  have hC2 : ∀ ω, |L ω ^ 2| ≤ C ^ 2 := fun ω => by
    rw [abs_pow]
    have := hC ω
    gcongr
  have H' := H t ht
  rw [line_integral_eq hh (fun ω => (hh0 ω).le) hhb hP (hL.pow_const 2) hC2] at H'
  have hhC : ∀ ω, |h ω - 1| ≤ max 1 b := fun ω => by
    rw [abs_le]
    constructor
    · linarith [le_max_left 1 b, hh0 ω]
    · linarith [le_max_right 1 b, hhb ω]
  -- the inequality `2 x y ≤ x² + y²` at each point, with the best scale
  set l := D / W with hl
  have i1 : Integrable (fun ω => (h ω - 1) ^ 2 / (1 + t * (h ω - 1))) N := by
    refine integrable_of_abs_le (by fun_prop) (C := (max 1 b) ^ 2 / min a 1) fun ω => ?_
    have h3 := min_le_one_add_mul ht (hah ω)
    have h4 := hhC ω
    rw [abs_div, abs_of_pos (hpos ω), abs_pow]
    gcongr
  have i2 : Integrable (fun ω => (h ω - 1) * L ω) N := by
    refine integrable_of_abs_le (by fun_prop) (C := max 1 b * C) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (hhC ω) (hC ω) (abs_nonneg _) (by positivity)
  have i3 : Integrable (fun ω => (1 + t * (h ω - 1)) * L ω ^ 2) N := by
    refine integrable_of_abs_le (by fun_prop) (C := (1 + 1 * max 1 b) * C ^ 2) fun ω => ?_
    rw [abs_mul]
    refine mul_le_mul ?_ (hC2 ω) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg ht.1]
    have := hhC ω
    have := ht.2
    gcongr
  have key : ∫ ω, (2 * l * ((h ω - 1) * L ω) - l ^ 2 * ((1 + t * (h ω - 1)) * L ω ^ 2)) ∂N
      ≤ ∫ ω, (h ω - 1) ^ 2 / (1 + t * (h ω - 1)) ∂N := by
    refine integral_mono ((i2.const_mul _).sub (i3.const_mul _)) i1 fun ω => ?_
    simp only
    rw [le_div_iff₀ (hpos ω)]
    nlinarith [sq_nonneg ((h ω - 1) - l * L ω * (1 + t * (h ω - 1)))]
  rw [integral_sub (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
    ← sub_integral_eq hh (fun ω => (hh0 ω).le) hhb hP hL hC, ← hD] at key
  refine le_trans ?_ key
  have h5 := mul_le_mul_of_nonneg_left H' (sq_nonneg l)
  have h6 : D ^ 2 / W = 2 * l * D - l ^ 2 * W := by
    rw [hl]; field_simp; ring
  rw [h6]
  linarith

end DPLean
