import DPLean.Core.Curve

/-!
# The standard normal CDF and the exact values of the GDP curve

`Core/Curve.lean` defines the GDP curve `gdp μ` with an infimum. This module proves the
basic facts about the standard normal CDF `Φ` (it is continuous and strictly monotone,
and its range is the open interval `(0, 1)`), and then the *exact* values of the curve:

* `gdp μ (Φ t) = Φ (t + μ)` (`gdp_stdNormalCDF`);
* `gdp μ 0 = 0`, `gdp μ 1 = 1`, and `gdp μ p = p` for `1 ≤ p`.

Consequences:

* the composition of GDP curves is exact: `gdp μ₁ * gdp μ₂ = gdp (μ₁ + μ₂)` (`gdp_mul`);
* the order of GDP curves is the order of the parameters (`gdp_le_gdp_iff`);
* a representation of the curve as a Gaussian measure (`gdp_eq_measure`). The proof of
  the GDP composition theorem uses this representation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

namespace Curve

/-! ### The standard normal CDF -/

/-- The standard normal CDF as the CDF of `N(0, 1)`. -/
private theorem stdNormalCDF_eq_ofReal_cdf (t : ℝ) :
    stdNormalCDF t = ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
  (ofReal_cdf _ t).symm

/-- The real CDF of `N(0, 1)` is continuous. -/
private theorem continuous_cdf_gaussReal : Continuous (cdf (gaussianReal 0 1)) := by
  rw [continuous_iff_continuousAt]
  intro a
  set F := cdf (gaussianReal 0 1)
  have hleft : Function.leftLim F a = F a := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h := F.measure_singleton a
    rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h
    have := F.mono.leftLim_le (le_refl a)
    linarith
  have hl : ContinuousWithinAt F (Set.Iio a) a :=
    (F.mono.continuousWithinAt_Iio_iff_leftLim_eq).2 hleft
  exact continuousAt_iff_continuous_left_right.2
    ⟨continuousWithinAt_Iio_iff_Iic.1 hl, F.right_continuous a⟩

/-- A set of positive Lebesgue measure has positive standard normal measure. -/
private theorem gauss_ne_zero_of_volume_ne_zero {s : Set ℝ} (h : volume s ≠ 0) :
    gaussianReal 0 1 s ≠ 0 :=
  fun h0 => h (gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)

theorem stdNormalCDF_le_one (t : ℝ) : stdNormalCDF t ≤ 1 := by
  unfold stdNormalCDF; exact prob_le_one

/-- The normal CDF is positive. -/
theorem stdNormalCDF_pos (t : ℝ) : 0 < stdNormalCDF t := by
  refine pos_iff_ne_zero.mpr (gauss_ne_zero_of_volume_ne_zero ?_)
  simp [Real.volume_Iic]

/-- The normal CDF is less than `1`. -/
theorem stdNormalCDF_lt_one (t : ℝ) : stdNormalCDF t < 1 := by
  have hpos : gaussianReal 0 1 (Set.Ioi t) ≠ 0 :=
    gauss_ne_zero_of_volume_ne_zero (by simp [Real.volume_Ioi])
  have h := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Ioi (a := t))
  rw [Set.compl_Ioi] at h
  rw [stdNormalCDF, h]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos

/-- The normal CDF is strictly monotone. -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro s t hst
  have hpos : gaussianReal 0 1 (Set.Ioc s t) ≠ 0 :=
    gauss_ne_zero_of_volume_ne_zero (by simp [Real.volume_Ioc, hst])
  have hU : Set.Iic t = Set.Iic s ∪ Set.Ioc s t := (Set.Iic_union_Ioc_eq_Iic hst.le).symm
  unfold stdNormalCDF
  rw [hU, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact ENNReal.lt_add_right (measure_ne_top _ _) hpos

theorem stdNormalCDF_le_iff {s t : ℝ} : stdNormalCDF s ≤ stdNormalCDF t ↔ s ≤ t :=
  stdNormalCDF_strictMono.le_iff_le

theorem stdNormalCDF_lt_iff {s t : ℝ} : stdNormalCDF s < stdNormalCDF t ↔ s < t :=
  stdNormalCDF_strictMono.lt_iff_lt

/-- The normal CDF is continuous. -/
theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have hΦ : stdNormalCDF = fun t => ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
    funext stdNormalCDF_eq_ofReal_cdf
  rw [hΦ]
  exact ENNReal.continuous_ofReal.comp continuous_cdf_gaussReal

theorem measurable_stdNormalCDF : Measurable stdNormalCDF :=
  continuous_stdNormalCDF.measurable

/-- The normal CDF goes to `0` at `-∞`. -/
theorem tendsto_stdNormalCDF_atBot : Filter.Tendsto stdNormalCDF Filter.atBot (nhds 0) := by
  have hΦ : stdNormalCDF = fun t => ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
    funext stdNormalCDF_eq_ofReal_cdf
  rw [hΦ, ← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_cdf_atBot (μ := gaussianReal 0 1))

/-- The normal CDF goes to `1` at `+∞`. -/
theorem tendsto_stdNormalCDF_atTop : Filter.Tendsto stdNormalCDF Filter.atTop (nhds 1) := by
  have hΦ : stdNormalCDF = fun t => ENNReal.ofReal (cdf (gaussianReal 0 1) t) :=
    funext stdNormalCDF_eq_ofReal_cdf
  rw [hΦ, ← ENNReal.ofReal_one]
  exact ENNReal.tendsto_ofReal (tendsto_cdf_atTop (μ := gaussianReal 0 1))

/-- Each probability strictly between `0` and `1` is a value of the normal CDF. -/
theorem exists_stdNormalCDF_eq {p : ℝ≥0∞} (h0 : 0 < p) (h1 : p < 1) :
    ∃ t, stdNormalCDF t = p := by
  have hptop : p ≠ ⊤ := ne_top_of_lt h1
  have hy0 : 0 < p.toReal := ENNReal.toReal_pos h0.ne' hptop
  have hy1 : p.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hptop ENNReal.one_ne_top).2 h1
    simpa using this
  -- intermediate value theorem for the real CDF
  have hrange : p.toReal ∈ Set.range (cdf (gaussianReal 0 1)) := by
    refine mem_range_of_exists_le_of_exists_ge continuous_cdf_gaussReal ?_ ?_
    · obtain ⟨a, ha⟩ :=
        ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (gt_mem_nhds hy0)).exists
      exact ⟨a, ha.le⟩
    · obtain ⟨b, hb⟩ :=
        ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually (lt_mem_nhds hy1)).exists
      exact ⟨b, hb.le⟩
  obtain ⟨t, ht⟩ := hrange
  exact ⟨t, by rw [stdNormalCDF_eq_ofReal_cdf, ht, ENNReal.ofReal_toReal hptop]⟩

/-- The symmetry of the normal distribution: `Φ (-t) = 1 - Φ t`. -/
theorem stdNormalCDF_neg (t : ℝ) : stdNormalCDF (-t) = 1 - stdNormalCDF t := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext x; simp
  have hIci : gaussianReal 0 1 (Set.Ici t) = gaussianReal 0 1 (Set.Ioi t) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_congr Ioi_ae_eq_Ici.symm
  have hc := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := t))
  rw [Set.compl_Iic] at hc
  rw [stdNormalCDF, ← hmap, Measure.map_apply measurable_neg measurableSet_Iic, hpre, hIci, hc,
    stdNormalCDF]

/-! ### Exact values of the GDP curve -/

/-- **The exact value of the GDP curve**: `gdp μ (Φ t) = Φ (t + μ)`. -/
theorem gdp_stdNormalCDF (μ t : ℝ) : gdp μ (stdNormalCDF t) = stdNormalCDF (t + μ) := by
  apply le_antisymm
  · exact (gdp_le_shift μ _).trans (shift_apply_le le_rfl)
  · rw [le_gdp_iff]
    refine ⟨fun t' ht' => stdNormalCDF_mono ?_, ?_⟩
    · have := stdNormalCDF_le_iff.mp ht'
      linarith
    · exact (stdNormalCDF_le_one _).trans (le_max_right _ _)

theorem gdp_apply_zero (μ : ℝ) : gdp μ 0 = 0 := by
  refine le_antisymm ?_ (zero_le)
  -- `gdp μ 0 ≤ Φ (t + μ)` for all `t`; let `t → -∞`
  have hb : ∀ t, gdp μ 0 ≤ stdNormalCDF (t + μ) := fun t =>
    (gdp_le_shift μ 0).trans (shift_apply_le (zero_le))
  have ht : Filter.Tendsto (fun t => stdNormalCDF (t + μ)) Filter.atBot (nhds 0) :=
    tendsto_stdNormalCDF_atBot.comp
      (Filter.tendsto_atBot_add_const_right _ μ Filter.tendsto_id)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall hb)

theorem gdp_apply_one (μ : ℝ) : gdp μ 1 = 1 := by
  -- no `t` has `1 ≤ Φ t`, so the shift curve is `⊤` at `1`
  have hs : shift stdNormalCDF μ 1 = ⊤ :=
    eq_top_iff.mpr (le_shift_iff.mpr fun t ht => absurd ht (not_le.mpr (stdNormalCDF_lt_one t)))
  rw [gdp_apply, hs, max_self]
  exact top_inf_eq 1

/-- Above `1` the GDP curve is the identity. (This range has no meaning for
probability measures.) -/
theorem gdp_apply_of_one_le (μ : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) : gdp μ p = p := by
  -- no `t` has `p ≤ Φ t`, so the shift curve is `⊤` at `p`
  have hs : shift stdNormalCDF μ p = ⊤ :=
    eq_top_iff.mpr (le_shift_iff.mpr fun t ht =>
      absurd (hp.trans ht) (not_le.mpr (stdNormalCDF_lt_one t)))
  rw [gdp_apply, hs, max_eq_left hp]
  exact top_inf_eq p

/-- Each `p` is `0`, a value of the normal CDF, or at least `1`. -/
private theorem cases_stdNormalCDF (p : ℝ≥0∞) :
    p = 0 ∨ (∃ t, stdNormalCDF t = p) ∨ 1 ≤ p := by
  rcases eq_or_ne p 0 with h0 | h0
  · exact Or.inl h0
  rcases lt_or_ge p 1 with h1 | h1
  · exact Or.inr (Or.inl (exists_stdNormalCDF_eq (pos_iff_ne_zero.mpr h0) h1))
  · exact Or.inr (Or.inr h1)

/-- The GDP curve with parameter `0` is the identity curve. -/
theorem gdp_zero : gdp 0 = 1 := by
  ext p
  rw [one_apply]
  rcases cases_stdNormalCDF p with rfl | ⟨t, rfl⟩ | hp
  · exact gdp_apply_zero 0
  · rw [gdp_stdNormalCDF, add_zero]
  · exact gdp_apply_of_one_le 0 hp

/-- **GDP curves compose exactly**: the parameters add. This is the exact form of
`gdp_mul_le`. -/
theorem gdp_mul (μ₁ μ₂ : ℝ) : gdp μ₁ * gdp μ₂ = gdp (μ₁ + μ₂) := by
  ext p
  rw [mul_apply]
  rcases cases_stdNormalCDF p with rfl | ⟨t, rfl⟩ | hp
  · rw [gdp_apply_zero, gdp_apply_zero, gdp_apply_zero]
  · rw [gdp_stdNormalCDF, gdp_stdNormalCDF, gdp_stdNormalCDF]
    congr 1
    ring
  · rw [gdp_apply_of_one_le _ hp, gdp_apply_of_one_le _ hp, gdp_apply_of_one_le _ hp]

/-- `n` GDP steps of size `μ` are exactly one GDP step of size `n * μ`. This is the
exact form of `gdp_pow_le`. -/
theorem gdp_pow (μ : ℝ) (n : ℕ) : gdp μ ^ n = gdp (n * μ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, gdp_zero]
  | succ n ih =>
    rw [pow_succ, ih, gdp_mul]
    congr 1
    push_cast
    ring

/-- To compare a GDP curve with a curve `c` on all probabilities, it is sufficient to
compare them on the values of the normal CDF (and at `1`). -/
theorem gdp_le_of_forall_stdNormalCDF {μ : ℝ} {c : Curve} (h1 : (1 : ℝ≥0∞) ≤ c 1)
    (h : ∀ t, stdNormalCDF (t + μ) ≤ c (stdNormalCDF t)) : ∀ p ≤ 1, gdp μ p ≤ c p := by
  intro p hp
  rcases cases_stdNormalCDF p with rfl | ⟨t, rfl⟩ | hp1
  · rw [gdp_apply_zero]; exact zero_le
  · rw [gdp_stdNormalCDF]; exact h t
  · obtain rfl : p = 1 := le_antisymm hp hp1
    rw [gdp_apply_one]; exact h1

/-- A comparison of two GDP curves on the probabilities gives the comparison of the
parameters. -/
theorem le_of_gdp_le {μ μ' : ℝ} (h : ∀ p ≤ 1, gdp μ p ≤ gdp μ' p) : μ ≤ μ' := by
  have h0 := h (stdNormalCDF 0) (stdNormalCDF_le_one 0)
  rw [gdp_stdNormalCDF, gdp_stdNormalCDF, stdNormalCDF_le_iff] at h0
  linarith

/-- **The order of the GDP curves is the order of the parameters.** So a smaller
parameter is a strictly stronger guarantee. -/
theorem gdp_le_gdp_iff {μ μ' : ℝ} : gdp μ ≤ gdp μ' ↔ μ ≤ μ' :=
  ⟨fun h => le_of_gdp_le fun p _ => h p, gdp_mono⟩

/-- **The GDP curve as a Gaussian measure.** For a probability `x`, the value
`gdp μ x` is the standard normal measure of the set `{z | Φ (z - μ) ≤ x}`. -/
theorem gdp_eq_measure (μ : ℝ) {x : ℝ≥0∞} (hx : x ≤ 1) :
    gdp μ x = gaussianReal 0 1 {z : ℝ | stdNormalCDF (z - μ) ≤ x} := by
  rcases cases_stdNormalCDF x with rfl | ⟨t₀, rfl⟩ | hx1
  · -- `x = 0`: the set is empty, because `Φ > 0`
    have hE : {z : ℝ | stdNormalCDF (z - μ) ≤ 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact stdNormalCDF_pos _
    rw [gdp_apply_zero, hE, measure_empty]
  · -- `x = Φ t₀`: the set is `Iic (t₀ + μ)`
    have hE : {z : ℝ | stdNormalCDF (z - μ) ≤ stdNormalCDF t₀} = Set.Iic (t₀ + μ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, stdNormalCDF_le_iff]
      constructor <;> intro hz <;> linarith
    rw [gdp_stdNormalCDF, hE, stdNormalCDF]
  · -- `x = 1`: the set is `univ`
    obtain rfl : x = 1 := le_antisymm hx hx1
    have hE : {z : ℝ | stdNormalCDF (z - μ) ≤ 1} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact stdNormalCDF_le_one _
    rw [gdp_apply_one, hE, measure_univ]

end Curve

end DPLean
