import DPLean.Nested.TwoMixture

/-!
# Two mixtures with three norm bounds

This file extends `TwoMixture.lean` to the pairs `mixStep q 1 v`, `mixStep q 1 v'` with three
different bounds `‖v‖ ≤ a`, `‖v'‖ ≤ b`, `‖v - v'‖ ≤ c`. The case `a = b = s` is the family of
`TwoMixture.lean`. The case `a = 2`, `b = c = 1` is the family in Section 3.2 of Ganesh,
*Tighter Privacy Analysis for Truncated Poisson Sampling* (arXiv 2508.15089): zero-out adjacency
with a truncated or fixed batch. The paper conjectures (1) that no tightly dominating pair exists,
and (2) that the worst case is one of the scalar pairs `(2, 1)` and `(0, 1)`.

* Part (2) is true in this reading: put the law with the real record first; then the worst divergence is
  the larger one of the two scalar pairs. `(2, 1)` is the worst case for `ε ≥ 0` and `(0, 1)` is the worst
  case for `ε ≤ 0` (`zeroOut_pair_worst_case`). For one step and `ε ≥ 0` the pair `(2, 1)` alone bounds
  both orders (`zeroOut_pair_single`). The reading "each one of the two pairs is enough" is false:
  `(0, 1)` alone is not enough.
* Part (1) is false with the usual definition (a pair of laws whose divergence is the supremum of the
  family for each `ε`): the combined pair of this file has this property (`glue_isGreatest`). Part (1) is
  true if the pair must be one pair of shifts (`no_worst_shift_pair` in `FixedBatchNotTight.lean`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The density of the first law of the combined pair on `ℝ × Bool`. The copy `true` of the line
has the part of the line pair `(a, a - c)` with ratio larger than `1`. The copy `false` has the part
of the line pair `(b - c, b)` with ratio smaller than `1`. On the rest both laws agree. -/
noncomputable def glueDensP (q a b c : ℝ) (z : ℝ × Bool) : ℝ :=
  if z.2 then
    (if a - c / 2 < z.1 then mixDens q a z.1 else if -(b - c / 2) < z.1 then 1 - q else 0)
  else if b - c / 2 < z.1 then mixDens q (b - c) z.1 else 0

/-- The density of the second law of the combined pair. -/
noncomputable def glueDensQ (q a b c : ℝ) (z : ℝ × Bool) : ℝ :=
  if z.2 then
    (if a - c / 2 < z.1 then mixDens q (a - c) z.1 else if -(b - c / 2) < z.1 then 1 - q else 0)
  else if b - c / 2 < z.1 then mixDens q b z.1 else 0

/-- The first law of the combined pair. -/
noncomputable def glueP (q a b c : ℝ) : Measure (ℝ × Bool) :=
  ((gaussianReal 0 1).prod Measure.count).withDensity fun z => ENNReal.ofReal (glueDensP q a b c z)

/-- The second law of the combined pair. -/
noncomputable def glueQ (q a b c : ℝ) : Measure (ℝ × Bool) :=
  ((gaussianReal 0 1).prod Measure.count).withDensity fun z => ENNReal.ofReal (glueDensQ q a b c z)

open TwoMix

/-! ### Helpers -/

/-- The common shape of the two densities. The cut points are `A` for the copy `true` and `B` for
the copy `false`; the shifts are `u` and `w`. -/
private noncomputable def glueDens (q A B u w : ℝ) (z : ℝ × Bool) : ℝ :=
  if z.2 then (if A < z.1 then mixDens q u z.1 else if -B < z.1 then 1 - q else 0)
  else if B < z.1 then mixDens q w z.1 else 0

private noncomputable def glueLaw (q A B u w : ℝ) : Measure (ℝ × Bool) :=
  ((gaussianReal 0 1).prod Measure.count).withDensity fun z =>
    ENNReal.ofReal (glueDens q A B u w z)

private lemma glueP_eq (q a b c : ℝ) :
    glueP q a b c = glueLaw q (a - c / 2) (b - c / 2) a (b - c) := rfl

private lemma glueQ_eq (q a b c : ℝ) :
    glueQ q a b c = glueLaw q (a - c / 2) (b - c / 2) (a - c) b := rfl

private lemma glueDens_true (q A B u w x : ℝ) : glueDens q A B u w (x, true)
    = if A < x then mixDens q u x else if -B < x then 1 - q else 0 := rfl

private lemma glueDens_false (q A B u w x : ℝ) : glueDens q A B u w (x, false)
    = if B < x then mixDens q w x else 0 := rfl

private lemma measurable_glueDens (q A B u w : ℝ) : Measurable (glueDens q A B u w) := by
  unfold glueDens
  have h2 : MeasurableSet {z : ℝ × Bool | z.2 = true} := measurable_snd (measurableSet_singleton _)
  exact Measurable.ite h2
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_mixDens q u).comp measurable_fst)
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        measurable_const measurable_const))
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_mixDens q w).comp measurable_fst) measurable_const)

private lemma glueDens_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A B u w : ℝ) (z : ℝ × Bool) :
    0 ≤ glueDens q A B u w z := by
  unfold glueDens
  split_ifs
  exacts [mixDens_nonneg hq0 hq1 _ _, by linarith, le_rfl, mixDens_nonneg hq0 hq1 _ _, le_rfl]

/-- The total mass is `1` if the two half lines have complementary masses under the shifts. -/
private lemma glueLaw_univ {q A B u w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hAB : 0 ≤ A + B)
    (huw : (u - A) + (w - B) = 0) : glueLaw q A B u w univ = 1 := by
  have hq1' : 0 ≤ 1 - q := by linarith
  have hpt : ∀ x,
      ENNReal.ofReal (glueDens q A B u w (x, true)) + ENNReal.ofReal (glueDens q A B u w (x, false))
      = (Ioi A).indicator (fun x => ENNReal.ofReal (mixDens q u x)) x
        + (Ioi B).indicator (fun x => ENNReal.ofReal (mixDens q w x)) x
        + (Ioc (-B) A).indicator (fun _ => ENNReal.ofReal (1 - q)) x := by
    intro x
    rw [glueDens_true, glueDens_false]
    by_cases hx : A < x
    · by_cases hB : B < x <;> simp [indicator, hx, hB, not_le.2 hx]
    · by_cases hB : B < x <;> by_cases hx' : -B < x <;>
        simp [indicator, hx, hx', hB, not_lt.1 hx, add_comm]
  have hIoc : (gaussianReal 0 1).real (Ioc (-B) A) = Phi B - Phi (-A) := by
    have h := measureReal_sdiff (μ := gaussianReal 0 1) (Ioi_subset_Ioi (by linarith : -B ≤ A))
      measurableSet_Ioi
    rw [Ioi_sdiff_Ioi, gaussianReal_real_Ioi, gaussianReal_real_Ioi] at h
    simpa using h
  rw [glueLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod_count_bool (measurable_glueDens q A B u w).ennreal_ofReal]
  simp_rw [hpt]
  have hma := ((measurable_mixDens q u).ennreal_ofReal).indicator (measurableSet_Ioi (a := A))
  have hmb := ((measurable_mixDens q w).ennreal_ofReal).indicator (measurableSet_Ioi (a := B))
  rw [lintegral_add_left (by exact hma.add hmb), lintegral_add_left hma,
    lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi,
    lintegral_indicator measurableSet_Ioc,
    lintegral_mixDens_Ioi hq0 hq1, lintegral_mixDens_Ioi hq0 hq1, setLIntegral_const,
    ← ofReal_measureReal, hIoc, ← ENNReal.ofReal_mul hq1']
  have h1 := Phi_neg B
  have h2 : Phi (w - B) = 1 - Phi (u - A) := by
    rw [← Phi_neg]; congr 1; linarith
  have p1 := (Phi_pos (-A)).le
  have p1' := (Phi_pos (-B)).le
  have p2 := (Phi_pos (u - A)).le
  have p3 := (Phi_pos (w - B)).le
  have p4 : 0 ≤ Phi B - Phi (-A) := sub_nonneg.2 (Phi_strictMono.monotone (by linarith))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  rw [h2, h1]; ring

/-- The divergence of two laws with the same cut points, as an integral over the line. -/
private lemma hockeyStick_glueLaw {q A B : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (u w : ℝ) {u' w' : ℝ}
    (h : glueLaw q A B u' w' univ = 1) (ε : ℝ) :
    hockeyStick ε (glueLaw q A B u w) (glueLaw q A B u' w')
      = ∫⁻ x, (ENNReal.ofReal
            (glueDens q A B u w (x, true) - Real.exp ε * glueDens q A B u' w' (x, true))
          + ENNReal.ofReal
            (glueDens q A B u w (x, false) - Real.exp ε * glueDens q A B u' w' (x, false)))
          ∂(gaussianReal 0 1) := by
  have hint : Integrable (glueDens q A B u' w') ((gaussianReal 0 1).prod Measure.count) := by
    refine ⟨(measurable_glueDens _ _ _ _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (glueDens_nonneg hq0 hq1 _ _ _ _)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    change glueLaw q A B u' w' univ < ∞
    rw [h]
    exact ENNReal.one_lt_top
  rw [glueLaw, glueLaw, hockeyStick_densities (measurable_glueDens _ _ _ _ _)
    (measurable_glueDens _ _ _ _ _) (glueDens_nonneg hq0 hq1 _ _ _ _) hint]
  exact lintegral_prod_count_bool (f := fun z => ENNReal.ofReal
      (glueDens q A B u w z - Real.exp ε * glueDens q A B u' w' z))
      ((measurable_glueDens _ _ _ _ _).sub
        ((measurable_glueDens _ _ _ _ _).const_mul _)).ennreal_ofReal

/-- The divergence of the line pair as a Lebesgue integral. -/
private lemma hockeyStick_line_lintegral {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b ε : ℝ) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 b)
      = ∫⁻ x, ENNReal.ofReal (mixDens q a x - Real.exp ε * mixDens q b x) ∂(gaussianReal 0 1) := by
  have hi : Integrable (fun x => max (mixDens q a x - Real.exp ε * mixDens q b x) 0)
      (gaussianReal 0 1) :=
    ((integrable_mixDens q a).sub ((integrable_mixDens q b).const_mul _)).pos_part
  rw [hockeyStick_line_eq hq0 hq1,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- A positive part is `0` if the first density is at most the second one and `t ≥ 1`. -/
private lemma ofReal_sub_mul_eq_zero {t y z : ℝ} (ht : 1 ≤ t) (hz : 0 ≤ z) (h : y ≤ z) :
    ENNReal.ofReal (y - t * z) = 0 :=
  ENNReal.ofReal_of_nonpos (by nlinarith)

/-- For `ε ≥ 0` and the first order of the pair, only the copy `true` contributes. -/
private lemma hockeyStick_glueLaw_true {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (h3 : c ≤ a + b) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (glueP q a b c) (glueQ q a b c)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 (a - c)) := by
  have ht : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hn := mixDens_nonneg hq0 hq1
  have hq1' : 0 ≤ 1 - q := by linarith
  rw [glueP_eq, glueQ_eq, hockeyStick_glueLaw hq0 hq1 _ _
    (glueLaw_univ hq0 hq1 (by linarith) (by ring)), hockeyStick_line_lintegral hq0 hq1]
  refine lintegral_congr fun x => ?_
  simp only [glueDens_true, glueDens_false]
  have hf : ENNReal.ofReal ((if b - c / 2 < x then mixDens q (b - c) x else 0)
      - Real.exp ε * if b - c / 2 < x then mixDens q b x else 0) = 0 := by
    split_ifs with hx
    · exact ofReal_sub_mul_eq_zero ht (hn _ _) (mixDens_le_mixDens hq0 (by nlinarith))
    · simp
  rw [hf, add_zero]
  by_cases hx : a - c / 2 < x
  · simp only [hx, ite_true]
  · rw [ofReal_sub_mul_eq_zero (y := mixDens q a x) ht (hn _ _)
      (mixDens_le_mixDens hq0 (by nlinarith))]
    simp only [hx, ite_false]
    split_ifs
    · exact ofReal_sub_mul_eq_zero ht hq1' le_rfl
    · simp

/-- For `ε ≥ 0` and the other order of the pair, only the copy `false` contributes. -/
private lemma hockeyStick_glueLaw_false {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (h3 : c ≤ a + b) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (glueQ q a b c) (glueP q a b c)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 b) (mixStep (ENNReal.ofReal q) 1 (b - c)) := by
  have ht : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hn := mixDens_nonneg hq0 hq1
  have hq1' : 0 ≤ 1 - q := by linarith
  rw [glueP_eq, glueQ_eq, hockeyStick_glueLaw hq0 hq1 _ _
    (glueLaw_univ hq0 hq1 (by linarith) (by ring)), hockeyStick_line_lintegral hq0 hq1]
  refine lintegral_congr fun x => ?_
  simp only [glueDens_true, glueDens_false]
  have hf : ENNReal.ofReal
      ((if a - c / 2 < x then mixDens q (a - c) x else if -(b - c / 2) < x then 1 - q else 0)
        - Real.exp ε *
          if a - c / 2 < x then mixDens q a x else if -(b - c / 2) < x then 1 - q else 0) = 0 := by
    split_ifs with hx
    · exact ofReal_sub_mul_eq_zero ht (hn _ _) (mixDens_le_mixDens hq0 (by nlinarith))
    · exact ofReal_sub_mul_eq_zero ht hq1' le_rfl
    · simp
  rw [hf, zero_add]
  by_cases hx : b - c / 2 < x
  · simp only [hx, ite_true]
  · rw [ofReal_sub_mul_eq_zero (y := mixDens q b x) ht (hn _ _)
      (mixDens_le_mixDens hq0 (by nlinarith))]
    simp [hx]

private lemma isProbabilityMeasure_mix {q : ℝ} (hq1 : q ≤ 1) (v : E) :
    IsProbabilityMeasure (mixStep (ENNReal.ofReal q) 1 v) :=
  mixStep_isProbabilityMeasure (by simpa using ENNReal.ofReal_le_ofReal hq1) 1 v

/-- The mixture with the shift `0` is the standard normal law. -/
private lemma mixStep_zero {q : ℝ} (hq1 : q ≤ 1) :
    mixStep (ENNReal.ofReal q) 1 (0 : ℝ) = gaussianReal 0 1 := by
  have hq : ENNReal.ofReal q ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hq1
  have h := isoGaussian_map_inner (E := ℝ) 1 (e := 1) (by simp)
  simp only [one_pow] at h
  have h1 : isoGaussian ℝ ((1 : ℝ≥0) : ℝ) = gaussianReal 0 1 := by
    rw [← h]
    conv_lhs => rw [← Measure.map_id (μ := isoGaussian ℝ ((1 : ℝ≥0) : ℝ))]
    congr 1
    funext x
    simp
  ext S _
  rw [mixStep, mix_apply]
  simp only [zero_add, Measure.map_id']
  rw [← add_mul, tsub_add_cancel_of_le hq, one_mul, h1]

/-! ### The combined pair -/

theorem glue_isProbabilityMeasure {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (h3 : c ≤ a + b) :
    IsProbabilityMeasure (glueP q a b c) ∧ IsProbabilityMeasure (glueQ q a b c) := by
  have _ := hc
  exact ⟨⟨glueLaw_univ hq0 hq1 (by linarith) (by ring)⟩,
    ⟨glueLaw_univ hq0 hq1 (by linarith) (by ring)⟩⟩

/-- For `ε ≥ 0` the combined pair has the divergence of the line pair `(a, a - c)`. -/
theorem hockeyStick_glue {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (h3 : c ≤ a + b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (glueP q a b c) (glueQ q a b c)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 (a - c)) := by
  exact hockeyStick_glueLaw_true hq0 hq1 hc h3 hε

/-- For `ε ≤ 0` the combined pair has the divergence of the line pair `(b - c, b)`. -/
theorem hockeyStick_glue_of_nonpos {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (h3 : c ≤ a + b) {ε : ℝ} (hε : ε ≤ 0) :
    hockeyStick ε (glueP q a b c) (glueQ q a b c)
      = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (b - c)) (mixStep (ENNReal.ofReal q) 1 b) := by
  obtain ⟨i1, i2⟩ := glue_isProbabilityMeasure hq0 hq1 hc h3
  have i3 := isProbabilityMeasure_mix hq1 b
  have i4 := isProbabilityMeasure_mix hq1 (b - c)
  -- reverse both sides, then use the case `-ε ≥ 0`
  have h := hockeyStick_glueLaw_false hq0 hq1 hc h3 (neg_nonneg.2 hε)
  exact le_antisymm (hockeyStick_le_of_reverse h.le) (hockeyStick_le_of_reverse h.ge)

/-- **The two-mixture theorem with three norm bounds.** The combined pair dominates each pair
of the family. By `hockeyStick_glue` and `hockeyStick_glue_of_nonpos` the bound is reached for each
real `ε` if `a ≤ b + c` and `b ≤ a + c` (then `|a - c| ≤ b` and `|b - c| ≤ a`). -/
theorem dominates_mixStep_three {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h3 : c ≤ a + b) {v v' : E} (hv : ‖v‖ ≤ a) (hv' : ‖v'‖ ≤ b)
    (hvv : ‖v - v'‖ ≤ c) :
    Dominates (glueP q a b c) (glueQ q a b c)
      (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v') := by
  have i1 := isProbabilityMeasure_mix hq1 v
  have i2 := isProbabilityMeasure_mix hq1 v'
  obtain ⟨i3, i4⟩ := glue_isProbabilityMeasure hq0 hq1 hc h3
  intro ε
  rcases le_total 0 ε with hε | hε
  · rw [hockeyStick_glue hq0 hq1 hc h3 hε]
    exact hockeyStick_mixStep_le_line hq0 hq1 ha hc hv hvv hε
  · -- reverse the pair and use the line pair `(b, b - c)` for `(v', v)`
    refine hockeyStick_le_of_reverse ?_
    rw [hockeyStick_glueLaw_false hq0 hq1 hc h3 (neg_nonneg.2 hε)]
    exact hockeyStick_mixStep_le_line hq0 hq1 hb hc hv' (by rwa [norm_sub_rev])
      (neg_nonneg.2 hε)

/-- **The combined pair is tight.** For each real `ε` its divergence is the supremum of the
divergences of the family `‖v‖ ≤ a`, `‖v'‖ ≤ b`, `‖v - v'‖ ≤ c`, and the supremum is reached. -/
theorem glue_isGreatest [Nontrivial E] {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h3 : c ≤ a + b) (hab : a ≤ b + c) (hba : b ≤ a + c) (ε : ℝ) :
    IsGreatest {x | ∃ v v' : E, ‖v‖ ≤ a ∧ ‖v'‖ ≤ b ∧ ‖v - v'‖ ≤ c ∧
        x = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')}
      (hockeyStick ε (glueP q a b c) (glueQ q a b c)) := by
  have hq : ENNReal.ofReal q ≤ 1 := by simpa using hq1
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hn : ∀ x : ℝ, ‖x • e‖ = |x| := fun x => by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    rcases le_total 0 ε with hε | hε
    · refine ⟨a • e, (a - c) • e, ?_, ?_, ?_, ?_⟩
      · rw [hn, abs_of_pos ha]
      · rw [hn, abs_le]; constructor <;> linarith
      · rw [← sub_smul, hn, sub_sub_cancel, abs_of_pos hc]
      · rw [hockeyStick_glue hq0 hq1 hc h3 hε, hockeyStick_mixStep_smul hq a (a - c) he]
    · refine ⟨(b - c) • e, b • e, ?_, ?_, ?_, ?_⟩
      · rw [hn, abs_le]; constructor <;> linarith
      · rw [hn, abs_of_pos hb]
      · rw [← sub_smul, hn, sub_sub_cancel_left, abs_neg, abs_of_pos hc]
      · rw [hockeyStick_glue_of_nonpos hq0 hq1 hc h3 hε, hockeyStick_mixStep_smul hq (b - c) b he]
  · rintro x ⟨v, v', hv, hv', hvv, rfl⟩
    exact dominates_mixStep_three hq0 hq1 ha hb hc h3 hv hv' hvv ε

/-- **Part (2) of the conjecture in Section 3.2 of arXiv 2508.15089** (law with the real record first;
the file header gives the reading). Let `‖v'‖ ≤ 1` and
`‖v - v'‖ ≤ 1`. If the scalar pair `(2, 1)` has divergence at most `δ₁` at `ε ≥ 0`, so has the pair
`(v, v')`. If the scalar pair `(1, 0)` has divergence at most `δ₂` at `ε ≥ 0`, so has the pair
`(v', v)`. -/
theorem zeroOut_pair_worst_case {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v v' : E} (hv' : ‖v'‖ ≤ 1)
    (hvv : ‖v - v'‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
        ≤ hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (2 : ℝ)) (mixStep (ENNReal.ofReal q) 1 (1 : ℝ)) ∧
      hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v') (mixStep (ENNReal.ofReal q) 1 v)
        ≤ hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (1 : ℝ)) (gaussianReal 0 1) := by
  have hv : ‖v‖ ≤ 2 := by
    have h := norm_add_le (v - v') v'
    rw [sub_add_cancel] at h
    linarith
  constructor
  · have h := hockeyStick_mixStep_le_line hq0 hq1 two_pos one_pos hv hvv hε
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
  · have h := hockeyStick_mixStep_le_line hq0 hq1 one_pos one_pos hv'
      (by rwa [norm_sub_rev] : ‖v' - v‖ ≤ 1) hε
    rwa [sub_self, mixStep_zero hq1] at h

/-- For `ε ≥ 0` the scalar pair `(2, 1)` alone bounds both directions. -/
theorem zeroOut_pair_single {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v v' : E} (hv' : ‖v'‖ ≤ 1)
    (hvv : ‖v - v'‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    max (hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v'))
        (hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v') (mixStep (ENNReal.ofReal q) 1 v))
      ≤ hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (2 : ℝ))
          (mixStep (ENNReal.ofReal q) 1 (1 : ℝ)) := by
  obtain ⟨h1, h2⟩ := zeroOut_pair_worst_case hq0 hq1 hv' hvv hε
  refine max_le h1 (h2.trans ?_)
  have h := (zeroOut_pair_worst_case (E := ℝ) hq0 hq1 (v := 1) (v' := 0) (by simp) (by simp) hε).1
  rwa [mixStep_zero hq1] at h

end DPLean
