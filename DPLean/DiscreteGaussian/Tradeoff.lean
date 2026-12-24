import DPLean.DiscreteGaussian.Basic
import DPLean.Core.NormalCDF
import DPLean.Core.Indist

/-!
# The discrete Gaussian mechanism and Gaussian differential privacy: the reduction to the cells

`dgMeasure a` is the discrete Gaussian law on the integers (`a = 1 / σ`), and `dgShift a D` is the law of `X + D`. Two neighbouring
data sets whose query values differ by the integer `D` give this pair of output laws (after the subtraction of the common query
value).

* `indist_gdp_dgShift_iff`: for `μ ≥ 0` and a natural number `D ≥ 1`, the pair `(X, X + D)` satisfies `μ`-Gaussian differential
  privacy if and only if each window
  of `D` cells has a length of at most `μ`: `dgLevel a j - dgLevel a (j - D) ≤ μ` for each `j`. The likelihood ratio is monotone,
  so the tests "the output is larger than `j`" are the best tests, and the Gaussian curve is concave.
  **The reduction follows in a few lines from the known trade-off function of this pair** (Su, Su, Wang, arXiv 2410.09296, Theorem A.7).
* `not_indist_gdp_dgShift_one`: the shift by `1` does not satisfy `μ`-GDP for `μ < dgMuStar a`. With `lt_dgMuStar`: it does not
  satisfy `(1/σ)`-GDP, for each `σ > 0` (`not_indist_gdp_inv_sigma`). So the GDP parameter `1 / σ` of the continuous Gaussian
  mechanism is not a valid GDP parameter for the discrete Gaussian mechanism with the same `σ` (the zCDP bound of Canonne, Kamath
  and Steinke is not affected). Awan and Ramasethu (JMLR 25, 2024, Examples 8 and 10) state this failure and check it by numbers
  for `σ = 1`; the theorem here is a proof for each `σ > 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The discrete Gaussian law as a measure on the integers. -/
noncomputable def dgMeasure (a : ℝ) : Measure ℤ := Measure.sum fun k : ℤ => ENNReal.ofReal (dgMass a k) • Measure.dirac k

/-- The law of `X + D` for a discrete Gaussian number `X`. -/
noncomputable def dgShift (a : ℝ) (D : ℤ) : Measure ℤ := (dgMeasure a).map fun x => x + D

private theorem summable_dgMass {a : ℝ} (ha : 0 < a) : Summable (dgMass a) := (hasSum_dgMass ha).summable

/-- The probability of a set is the sum of the masses of its elements. -/
theorem dgMeasure_apply {a : ℝ} (ha : 0 < a) (S : Set ℤ) :
    dgMeasure a S = ENNReal.ofReal (∑' k, S.indicator (dgMass a) k) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => indicator_nonneg (fun k _ => (dgMass_pos ha k).le) i)
    ((summable_dgMass ha).indicator S), dgMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ S <;> simp [hk]

/-- The same for the shifted law: the mass of `k` is `dgMass a (k - D)`. -/
theorem dgShift_apply {a : ℝ} (ha : 0 < a) (D : ℤ) (S : Set ℤ) :
    dgShift a D S = ENNReal.ofReal (∑' k, S.indicator (fun k => dgMass a (k - D)) k) := by
  rw [dgShift, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    dgMeasure_apply ha, ← (Equiv.addRight D).tsum_eq (S.indicator fun k => dgMass a (k - D))]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : k + D ∈ S <;> simp [indicator, hk]

/-- The discrete Gaussian law is even. -/
private theorem dgMeasure_map_neg {a : ℝ} (ha : 0 < a) :
    (dgMeasure a).map (fun x => -x) = dgMeasure a := by
  ext S hS
  rw [Measure.map_apply (measurable_of_countable _) hS, dgMeasure_apply ha, dgMeasure_apply ha,
    ← (Equiv.neg ℤ).tsum_eq (S.indicator (dgMass a))]
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : -k ∈ S <;> simp [indicator, hk, dgMass_neg]

private theorem one_sub_dgCDF {a : ℝ} (ha : 0 < a) (j : ℤ) : 1 - dgCDF a j = Phi (-dgLevel a j) := by
  rw [Phi_neg, Phi_dgLevel ha]

theorem dgMeasure_singleton {a : ℝ} (ha : 0 < a) (k : ℤ) : dgMeasure a {k} = ENNReal.ofReal (dgMass a k) := by
  have h : ∑' i, ({k} : Set ℤ).indicator (dgMass a) i = ({k} : Set ℤ).indicator (dgMass a) k :=
    tsum_eq_single k fun b hb => indicator_of_notMem (by simpa using hb) _
  rw [dgMeasure_apply ha, h, indicator_of_mem (mem_singleton k)]

theorem isProbabilityMeasure_dgMeasure {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (dgMeasure a) := by
  refine ⟨?_⟩
  rw [dgMeasure_apply ha, indicator_univ, (hasSum_dgMass ha).tsum_eq, ENNReal.ofReal_one]

theorem isProbabilityMeasure_dgShift {a : ℝ} (ha : 0 < a) (D : ℤ) : IsProbabilityMeasure (dgShift a D) := by
  have := isProbabilityMeasure_dgMeasure ha
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this

theorem dgMeasure_Iic {a : ℝ} (ha : 0 < a) (j : ℤ) : dgMeasure a (Set.Iic j) = ENNReal.ofReal (dgCDF a j) := by
  rw [dgMeasure_apply ha, dgCDF]
  simp only [indicator, mem_Iic]

theorem dgMeasure_Ioi {a : ℝ} (ha : 0 < a) (j : ℤ) : dgMeasure a (Set.Ioi j) = ENNReal.ofReal (1 - dgCDF a j) := by
  have := isProbabilityMeasure_dgMeasure ha
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, dgMeasure_Iic ha,
    ENNReal.ofReal_sub _ (dgCDF_pos ha j).le, ENNReal.ofReal_one]

theorem dgShift_Ioi {a : ℝ} (ha : 0 < a) (D j : ℤ) : dgShift a D (Set.Ioi j) = ENNReal.ofReal (1 - dgCDF a (j - D)) := by
  have h : (fun x : ℤ => x + D) ⁻¹' Ioi j = Ioi (j - D) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    omega
  rw [dgShift, Measure.map_apply (measurable_of_countable _) measurableSet_Ioi, h, dgMeasure_Ioi ha]

/-- The mirror image `x ↦ D - x` exchanges the two laws of the pair. -/
theorem dgMeasure_map_sub {a : ℝ} (ha : 0 < a) (D : ℤ) :
    (dgMeasure a).map (fun x => D - x) = dgShift a D ∧ (dgShift a D).map (fun x => D - x) = dgMeasure a := by
  have h1 : (dgMeasure a).map (fun x => D - x) = dgShift a D := by
    have h : (fun x : ℤ => D - x) = (fun x => x + D) ∘ fun x => -x := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [h, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      dgMeasure_map_neg ha, dgShift]
  refine ⟨h1, ?_⟩
  rw [← h1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : ((fun x : ℤ => D - x) ∘ fun x => D - x) = id := by
    funext x
    simp
  rw [h, Measure.map_id]

/-- The sum of the masses above `j`. -/
private theorem tsum_Ioi {a : ℝ} (ha : 0 < a) (j : ℤ) :
    ∑' k, (Ioi j).indicator (dgMass a) k = 1 - dgCDF a j := by
  have h := dgMeasure_Ioi ha j
  rw [dgMeasure_apply ha] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun i => indicator_nonneg (fun k _ => (dgMass_pos ha k).le) i)
    (sub_nonneg.2 (dgCDF_lt_one ha j).le)).1 h

private theorem tsum_shift_Ioi {a : ℝ} (ha : 0 < a) (D j : ℤ) :
    ∑' k, (Ioi j).indicator (fun k => dgMass a (k - D)) k = 1 - dgCDF a (j - D) := by
  have h := dgShift_Ioi ha D j
  rw [dgShift_apply ha] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun i => indicator_nonneg (fun k _ => (dgMass_pos ha (k - D)).le) i)
    (sub_nonneg.2 (dgCDF_lt_one ha (j - D)).le)).1 h

/-- The likelihood ratio at `k` is `exp (a² (2 k D - D²) / 2)`. -/
private theorem dgMass_sub {a : ℝ} (ha : 0 < a) (k D : ℤ) :
    dgMass a (k - D) = Real.exp (a ^ 2 * (2 * k * D - D ^ 2) / 2) * dgMass a k := by
  rw [sub_eq_add_neg, dgMass_mul_exp ha, mul_comm]
  congr 2
  push_cast
  ring

/-- **Neyman-Pearson for the pair**: with the slope `c` equal to the likelihood ratio at `j`, the test `Ioi j` has the largest
value of `Q S - c * P S`. -/
private theorem line_bound {a : ℝ} (ha : 0 < a) {D : ℕ} (S : Set ℤ) (j : ℤ) :
    ∑' k, S.indicator (fun k => dgMass a (k - D)) k
        - Real.exp (a ^ 2 * (2 * j * (D : ℤ) - (D : ℤ) ^ 2) / 2) * ∑' k, S.indicator (dgMass a) k
      ≤ (1 - dgCDF a (j - D))
        - Real.exp (a ^ 2 * (2 * j * (D : ℤ) - (D : ℤ) ^ 2) / 2) * (1 - dgCDF a j) := by
  set c := Real.exp (a ^ 2 * (2 * j * (D : ℤ) - (D : ℤ) ^ 2) / 2) with hc
  have hp := summable_dgMass ha
  have hq : Summable fun k : ℤ => dgMass a (k - D) := (Equiv.subRight (D : ℤ)).summable_iff.2 hp
  rw [← tsum_Ioi ha j, ← tsum_shift_Ioi ha D j]
  have hsum : ∀ T : Set ℤ, HasSum
      (fun k => T.indicator (fun k => dgMass a (k - D)) k - c * T.indicator (dgMass a) k)
      (∑' k, T.indicator (fun k => dgMass a (k - D)) k - c * ∑' k, T.indicator (dgMass a) k) :=
    fun T => (hq.indicator T).hasSum.sub ((hp.indicator T).hasSum.mul_left c)
  refine hasSum_le (fun k => ?_) (hsum S) (hsum (Ioi j))
  have hD0 : (0 : ℝ) ≤ ((D : ℤ) : ℝ) := by positivity
  have hpk := dgMass_pos ha k
  by_cases hkj : j < k
  · -- above `j` the ratio is at least `c`
    have h1 : c * dgMass a k ≤ dgMass a (k - D) := by
      rw [dgMass_sub ha, hc]
      have : (j : ℝ) ≤ k := by exact_mod_cast hkj.le
      gcongr
    by_cases hk : k ∈ S <;> simp [indicator, hk, hkj, h1]
  · -- at `j` and below `j` the ratio is at most `c`
    have h1 : dgMass a (k - D) ≤ c * dgMass a k := by
      rw [dgMass_sub ha, hc]
      have : (k : ℝ) ≤ j := by exact_mod_cast not_lt.1 hkj
      gcongr
    by_cases hk : k ∈ S <;> simp [indicator, hk, hkj, h1]

/-- Each `x` in `(0, 1)` is between two adjacent knots `1 - F j` and `1 - F (j - 1)`. -/
private theorem exists_knot {a : ℝ} (ha : 0 < a) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ j : ℤ, 1 - dgCDF a j ≤ x ∧ x ≤ 1 - dgCDF a (j - 1) := by
  have := isProbabilityMeasure_dgMeasure ha
  have hmono : ∀ i j : ℤ, i ≤ j → dgCDF a i ≤ dgCDF a j := fun i j hij => by
    rw [← Phi_dgLevel ha, ← Phi_dgLevel ha]
    exact Phi_strictMono.monotone ((dgLevel_strictMono ha).monotone hij)
  have htop : ∃ j : ℤ, 1 - dgCDF a j ≤ x := by
    have h := tendsto_measure_Iic_atTop (dgMeasure a)
    rw [measure_univ] at h
    have h1 : ENNReal.ofReal (1 - x) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      linarith
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds h1)).exists
    rw [dgMeasure_Iic ha, ENNReal.ofReal_lt_ofReal_iff (dgCDF_pos ha j)] at hj
    exact ⟨j, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x < 1 - dgCDF a m := by
    -- the mirror image of a cut near `1`
    have h := tendsto_measure_Iic_atTop (dgMeasure a)
    rw [measure_univ] at h
    have h1 : ENNReal.ofReal x < 1 := by rwa [ENNReal.ofReal_lt_one]
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds h1)).exists
    rw [dgMeasure_Iic ha, ENNReal.ofReal_lt_ofReal_iff (dgCDF_pos ha j)] at hj
    exact ⟨-1 - j, by rw [dgCDF_neg ha]; linarith⟩
  obtain ⟨j, hj, hmin⟩ := Int.exists_least_of_bdd (P := fun j => 1 - dgCDF a j ≤ x)
    ⟨m, fun z hz => by
      by_contra hlt
      have := hmono z m (not_le.1 hlt).le
      linarith⟩ htop
  refine ⟨j, hj, ?_⟩
  by_contra hlt
  have := hmin (j - 1) (not_le.1 hlt).le
  omega

/-- The real form of the direction `⇐` of the reduction: the point `(P S, Q S)` is below the Gaussian curve. -/
private theorem tsum_shift_le_Phi {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {D : ℕ}
    (h : ∀ j : ℤ, dgLevel a j - dgLevel a (j - D) ≤ μ) (S : Set ℤ)
    (hx0 : 0 < ∑' k, S.indicator (dgMass a) k) (hx1 : ∑' k, S.indicator (dgMass a) k < 1) :
    ∑' k, S.indicator (fun k => dgMass a (k - D)) k
      ≤ Phi (probit (∑' k, S.indicator (dgMass a) k) + μ) := by
  obtain ⟨j, hj1, hj2⟩ := exists_knot ha hx0 hx1
  have hline := line_bound ha (D := D) S j
  have hratio := dgMass_sub ha j D
  set x := ∑' k, S.indicator (dgMass a) k
  set c := Real.exp (a ^ 2 * (2 * j * (D : ℤ) - (D : ℤ) ^ 2) / 2)
  have hp := dgMass_pos ha j
  have hF := dgCDF_sub ha j
  have hFD := dgCDF_sub ha (j - D)
  -- the curve is above each knot
  have hknot : ∀ i : ℤ, 1 - dgCDF a (i - D) ≤ Phi (probit (1 - dgCDF a i) + μ) := fun i => by
    rw [one_sub_dgCDF ha, one_sub_dgCDF ha, probit_Phi]
    refine Phi_strictMono.monotone ?_
    linarith [h i]
  have hmem : ∀ i : ℤ, 1 - dgCDF a i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [dgCDF_lt_one ha i], by linarith [dgCDF_pos ha i]⟩
  -- `x` is the convex combination of the two knots with the weight `t`
  set t := (x - (1 - dgCDF a j)) / dgMass a j with ht
  have htp : t * dgMass a j = x - (1 - dgCDF a j) := div_mul_cancel₀ _ hp.ne'
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).2 (by linarith)
  have hconc := (concaveOn_Phi_probit_add hμ).2 (hmem j) (hmem (j - 1))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hcomb : (1 - t) * (1 - dgCDF a j) + t * (1 - dgCDF a (j - 1)) = x := by
    linear_combination htp + t * hF
  rw [hcomb] at hconc
  have hk1 := mul_le_mul_of_nonneg_left (hknot j) (sub_nonneg.2 ht1)
  have hk2 := mul_le_mul_of_nonneg_left (hknot (j - 1)) ht0
  have hj' : j - 1 - (D : ℤ) = j - D - 1 := by ring
  rw [hj'] at hk2
  -- the line through the two knots has the slope `c`
  have hval : (1 - t) * (1 - dgCDF a (j - D)) + t * (1 - dgCDF a (j - D - 1))
      = (1 - dgCDF a (j - D)) + c * (x - (1 - dgCDF a j)) := by
    linear_combination t * hFD + t * hratio + c * htp
  linarith

/-- **The reduction.** The pair `(X, X + D)` satisfies `μ`-GDP if and only if each window of `D` cells has a length of at most `μ`. -/
theorem indist_gdp_dgShift_iff {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {D : ℕ} (_hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (dgMeasure a) (dgShift a D) ↔ ∀ j : ℤ, dgLevel a j - dgLevel a (j - D) ≤ μ := by
  constructor
  · -- the test "the output is larger than `j`"
    intro h j
    have h1 := h (measurableSet_Ioi (a := j))
    rw [dgShift_Ioi ha, dgMeasure_Ioi ha, one_sub_dgCDF ha, one_sub_dgCDF ha, ofReal_Phi,
      ofReal_Phi, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff] at h1
    linarith
  · intro h S _
    have := isProbabilityMeasure_dgMeasure ha
    have := isProbabilityMeasure_dgShift ha D
    -- the two trivial cases
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    rcases eq_or_ne (dgMeasure a S) 1 with h1 | h1
    · rw [h1, Curve.gdp_apply_one]
      exact prob_le_one
    -- the probability of `S` is in `(0, 1)`
    set x : ℝ := ∑' k, S.indicator (dgMass a) k with hx
    have hP : dgMeasure a S = ENNReal.ofReal x := dgMeasure_apply ha S
    have hx0 : 0 < x := by
      refine ((summable_dgMass ha).indicator S).tsum_pos
        (fun i => indicator_nonneg (fun k _ => (dgMass_pos ha k).le) i) k ?_
      rw [indicator_of_mem hk]
      exact dgMass_pos ha k
    have hx1 : x < 1 := by
      have h2 : dgMeasure a S < 1 := lt_of_le_of_ne prob_le_one h1
      rwa [hP, ENNReal.ofReal_lt_one] at h2
    have h2 := tsum_shift_le_Phi ha hμ h S hx0 hx1
    rw [hP, dgShift_apply ha, ← Phi_probit hx0 hx1, ofReal_Phi, Curve.gdp_stdNormalCDF,
      ← ofReal_Phi]
    exact ENNReal.ofReal_le_ofReal h2

/-- The reversed pair has the same condition. -/
theorem indist_gdp_dgShift_iff' {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {D : ℕ} (hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (dgShift a D) (dgMeasure a) ↔ ∀ j : ℤ, dgLevel a j - dgLevel a (j - D) ≤ μ := by
  rw [← indist_gdp_dgShift_iff ha hμ hD]
  obtain ⟨h1, h2⟩ := dgMeasure_map_sub ha (D : ℤ)
  constructor
  · intro h
    have h3 := h.map (measurable_of_countable fun x : ℤ => (D : ℤ) - x)
    rwa [h1, h2] at h3
  · intro h
    have h3 := h.map (measurable_of_countable fun x : ℤ => (D : ℤ) - x)
    rwa [h1, h2] at h3

/-- The test "the output is positive" shows that the shift by `1` does not satisfy `μ`-GDP for `μ < dgMuStar a`. -/
theorem not_indist_gdp_dgShift_one {a μ : ℝ} (ha : 0 < a) (hμ : μ < dgMuStar a) :
    ¬ Indist (Curve.gdp μ) (dgMeasure a) (dgShift a 1) := by
  intro h
  have h1 := h (measurableSet_Ioi (a := (0 : ℤ)))
  have h2 : dgLevel a (0 - 1) = -dgLevel a 0 := by
    rw [← dgLevel_neg ha 0]
    norm_num
  have h3 : dgMuStar a = 2 * dgLevel a 0 := by rw [dgMuStar, dgLevel, dgCDF_zero ha]
  rw [dgShift_Ioi ha, dgMeasure_Ioi ha, one_sub_dgCDF ha, one_sub_dgCDF ha, ofReal_Phi,
    ofReal_Phi, Curve.gdp_stdNormalCDF, Curve.stdNormalCDF_le_iff, h2] at h1
  linarith

/-- **For each `σ > 0`, the discrete Gaussian mechanism with sensitivity `1` does not satisfy `(1/σ)`-GDP** (`a = 1 / σ`). The failure
was stated before (Awan and Ramasethu, JMLR 2024, Example 8, with numbers for `σ = 1`). -/
theorem not_indist_gdp_inv_sigma {a : ℝ} (ha : 0 < a) : ¬ Indist (Curve.gdp a) (dgMeasure a) (dgShift a 1) := by
  exact not_indist_gdp_dgShift_one ha (lt_dgMuStar ha)

end DPLean
