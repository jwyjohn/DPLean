import DPLean.DiscreteGaussian.Shift
import DPLean.Core.GaussianComposition

/-!
# The discrete Gaussian mechanism for a vector of integers

A query returns a vector of `d` integers. The mechanism adds an independent discrete Gaussian number with the parameter `σ`
(`a = 1 / σ`) to each coordinate. Two neighbouring inputs change the query by an integer vector `D`.

`DPLean.DiscreteGaussian.Shift` gives the exact Gaussian-DP parameter `dgMuShift a n` of one coordinate with the shift `n`. This
file combines the coordinates with the composition theorem of Gaussian DP.

* `indist_gdp_pi`: a general lemma. If the pairs `(P i, Q i)` are `μ i`-GDP, then the product pair is `√(∑ μ i²)`-GDP.
* `symIndist_gdp_dgVecShift`: the pair `(X, X + D)` is `dgMuVec a D`-GDP, where
  `dgMuVec a D = √(∑ i, dgMuShift a |D i| ²)`.
* `dgMuVec_le`: `dgMuVec a D ≤ ‖D‖₂ · μ*`, with equality if each `|D i| ≤ 1` (`dgMuVec_eq_of_natAbs_le_one`) and a strict
  inequality if some `|D i| ≥ 2` (`dgMuVec_lt`). So a query with the `ℓ₂` sensitivity `Δ` is `(Δ · μ*)`-GDP
  (`symIndist_gdp_dgVecShift_of_norm_le`).
* `norm_mul_lt_dgMuVec`: for `D ≠ 0` the bound `dgMuVec a D` is strictly larger than the value `‖D‖₂ / σ` of the continuous
  Gaussian mechanism. This is a statement about the bound. It is not a lower bound for the privacy parameter.
* `dgMuShift_le_of_symIndist_dgVecShift`: a lower bound. If the pair is `μ`-GDP, then `μ` is at least the exact parameter of each
  coordinate. `symIndist_gdp_dgVecShift_single_iff`: for a shift in one coordinate the parameter `dgMuShift a |n|` is exact.

Limits. For a shift in two or more coordinates, `dgMuVec a D` is an upper bound. This file does not give the exact parameter of
the vector pair. `DPLean.DiscreteGaussian.VectorStrict` shows that the bound is then not the exact parameter
(`exists_lt_dgMuVec_symIndist`), and that the pair is not `(‖D‖₂ / σ)`-GDP for each `D ≠ 0`
(`norm_mul_lt_of_indist_dgVecShift`). Sums of discrete Gaussian numbers, modular arithmetic and sampling are not covered.

In a search on 23 December 2026 we did not find the constant `Δ · μ*` for vectors in the literature. The step from one coordinate
to vectors is the usual composition theorem of Gaussian DP (Dong, Roth and Su, arXiv 1905.02383).
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The pair of the products, by induction on the number of coordinates. -/
private theorem indist_gdp_pi_aux {Ω : Type*} [MeasurableSpace Ω] : ∀ (d : ℕ) (P Q : Fin d → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] (μ : Fin d → ℝ)
    (_ : ∀ i, Indist (Curve.gdp (μ i)) (P i) (Q i)),
    Indist (Curve.gdp (Real.sqrt (∑ i, μ i ^ 2))) (Measure.pi P) (Measure.pi Q)
  | 0, P, Q, _, _, μ, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Curve.gdp_zero, Measure.pi_of_empty,
      Measure.pi_of_empty]
    exact Indist.refl _
  | d + 1, P, Q, _, _, μ, h => by
    have ih := indist_gdp_pi_aux d (fun i => P i.succ) (fun i => Q i.succ) (fun i => μ i.succ)
      fun i => h i.succ
    have hP := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove P 0)
    have hQ := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove Q 0)
    have hc := (gdp_composes (μ 0) (Real.sqrt (∑ i : Fin d, μ i.succ ^ 2))).comp (P 0) (Q 0)
      (Kernel.const Ω (Measure.pi fun i : Fin d => P i.succ))
      (Kernel.const Ω (Measure.pi fun i : Fin d => Q i.succ)) (h 0)
      (fun ω => by simpa only [Kernel.const_apply] using ih)
    rw [Measure.compProd_const, Measure.compProd_const,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Fin.sum_univ_succ fun i => μ i ^ 2] at hc
    rw [← hP.map_eq, ← hQ.map_eq]
    exact hc.map (MeasurableEquiv.measurable _)

/-- **Products of Gaussian-DP pairs.** If the pair `(P i, Q i)` is `μ i`-GDP for each `i`, then the pair of the product measures
is `√(∑ i, μ i ²)`-GDP. -/
theorem indist_gdp_pi {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P Q : Fin d → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] (μ : Fin d → ℝ)
    (h : ∀ i, Indist (Curve.gdp (μ i)) (P i) (Q i)) :
    Indist (Curve.gdp (Real.sqrt (∑ i, μ i ^ 2))) (Measure.pi P) (Measure.pi Q) := by
  exact indist_gdp_pi_aux d P Q μ h

/-- The law of a vector of `d` independent discrete Gaussian numbers. -/
noncomputable def dgVec (a : ℝ) (d : ℕ) : Measure (Fin d → ℤ) := Measure.pi fun _ => dgMeasure a

/-- The law of `X + D` for a vector `X` of independent discrete Gaussian numbers and an integer vector `D`. -/
noncomputable def dgVecShift (a : ℝ) {d : ℕ} (D : Fin d → ℤ) : Measure (Fin d → ℤ) := (dgVec a d).map fun x => x + D

/-- The coordinates of `X + D` are independent, and the coordinate `i` has the law `dgShift a (D i)`. -/
theorem dgVecShift_eq_pi {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    dgVecShift a D = Measure.pi fun i => dgShift a (D i) := by
  have (i : Fin d) : IsProbabilityMeasure ((dgMeasure a).map fun x => x + D i) :=
    isProbabilityMeasure_dgShift ha (D i)
  exact Measure.pi_map_pi (μ := fun _ : Fin d => dgMeasure a) (f := fun i x => x + D i)
    fun i => (measurable_of_countable _).aemeasurable

/-- The bound for a vector shift: the square root of the sum of the squares of the exact parameters of the coordinates. -/
noncomputable def dgMuVec (a : ℝ) {d : ℕ} (D : Fin d → ℤ) : ℝ := Real.sqrt (∑ i, dgMuShift a (D i).natAbs ^ 2)

/-- A shift by `0` has the parameter `0`. -/
private theorem dgMuShift_zero (a : ℝ) : dgMuShift a 0 = 0 := by simp [dgMuShift]

private theorem dgMuShift_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ dgMuShift a n := by
  rw [← dgMuShift_zero a]
  exact (dgMuShift_strictMono ha).monotone n.zero_le

private theorem dgMuStar_pos {a : ℝ} (ha : 0 < a) : 0 < dgMuStar a := ha.trans (lt_dgMuStar ha)

/-- The parameter of one coordinate is at most `|n| · μ*`. -/
private theorem dgMuShift_le_mul {a : ℝ} (ha : 0 < a) (n : ℕ) : dgMuShift a n ≤ n * dgMuStar a := by
  rcases n with _ | _ | n
  · simp [dgMuShift_zero]
  · simp [dgMuShift_one ha]
  · exact (dgMuShift_lt_mul ha (by omega)).le

/-- A factor `c ≥ 0` moves into the `ℓ₂` norm. -/
private theorem norm_mul_eq {d : ℕ} (D : Fin d → ℤ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (∑ i, (D i : ℝ) ^ 2) * c = Real.sqrt (∑ i, (((D i).natAbs : ℝ) * c) ^ 2) := by
  have h (i : Fin d) : (((D i).natAbs : ℝ) * c) ^ 2 = (D i : ℝ) ^ 2 * c ^ 2 := by
    rw [mul_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  simp_rw [h]
  rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq hc]

/-- **The vector bound.** The pair `(X, X + D)` is `dgMuVec a D`-GDP in both directions. -/
theorem symIndist_gdp_dgVecShift {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    SymIndist (Curve.gdp (dgMuVec a D)) (dgVec a d) (dgVecShift a D) := by
  have := isProbabilityMeasure_dgMeasure ha
  have (i : Fin d) := isProbabilityMeasure_dgShift ha (D i)
  -- each coordinate has its exact parameter
  have h (i : Fin d) : SymIndist (Curve.gdp (dgMuShift a (D i).natAbs)) (dgMeasure a) (dgShift a (D i)) := by
    by_cases hi : D i = 0
    · have h0 : dgShift a 0 = dgMeasure a := by simp [dgShift]
      rw [hi, h0, Int.natAbs_zero, dgMuShift_zero, Curve.gdp_zero]
      exact SymIndist.refl _
    · exact (symIndist_gdp_dgShift_iff_dgMuShift ha (dgMuShift_nonneg ha _) hi).2 le_rfl
  rw [dgVecShift_eq_pi ha]
  exact ⟨indist_gdp_pi _ _ _ fun i => (h i).1, indist_gdp_pi _ _ _ fun i => (h i).2⟩

/-- The bound is at most the `ℓ₂` norm of the shift times the exact parameter `μ*` of a shift by `1`. -/
theorem dgMuVec_le {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) :
    dgMuVec a D ≤ Real.sqrt (∑ i, (D i : ℝ) ^ 2) * dgMuStar a := by
  rw [norm_mul_eq D (dgMuStar_pos ha).le, dgMuVec]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (dgMuShift_nonneg ha _) (dgMuShift_le_mul ha _) 2)

/-- Equality if each coordinate changes by at most `1`. -/
theorem dgMuVec_eq_of_natAbs_le_one {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : ∀ i, (D i).natAbs ≤ 1) :
    dgMuVec a D = Real.sqrt (∑ i, (D i : ℝ) ^ 2) * dgMuStar a := by
  rw [norm_mul_eq D (dgMuStar_pos ha).le, dgMuVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain h | h : (D i).natAbs = 0 ∨ (D i).natAbs = 1 := by have := hD i; omega
  · simp [h, dgMuShift_zero]
  · simp [h, dgMuShift_one ha]

/-- A strict inequality if some coordinate changes by `2` or more. -/
theorem dgMuVec_lt {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : ∃ i, 2 ≤ (D i).natAbs) :
    dgMuVec a D < Real.sqrt (∑ i, (D i : ℝ) ^ 2) * dgMuStar a := by
  obtain ⟨j, hj⟩ := hD
  rw [norm_mul_eq D (dgMuStar_pos ha).le, dgMuVec]
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.sum_lt_sum (fun i _ =>
    pow_le_pow_left₀ (dgMuShift_nonneg ha _) (dgMuShift_le_mul ha _) 2) ⟨j, Finset.mem_univ j, ?_⟩)
  exact pow_lt_pow_left₀ (dgMuShift_lt_mul ha hj) (dgMuShift_nonneg ha _) two_ne_zero

/-- For a nonzero shift, the bound is strictly larger than the value `‖D‖₂ / σ` of the continuous Gaussian mechanism. -/
theorem norm_mul_lt_dgMuVec {a : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ) (hD : ∃ i, D i ≠ 0) :
    Real.sqrt (∑ i, (D i : ℝ) ^ 2) * a < dgMuVec a D := by
  obtain ⟨j, hj⟩ := hD
  rw [norm_mul_eq D ha.le, dgMuVec]
  have hlt (i : Fin d) (hi : D i ≠ 0) :
      (((D i).natAbs : ℝ) * a) ^ 2 < dgMuShift a (D i).natAbs ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_dgMuShift ha (by omega)) (by positivity) two_ne_zero
  refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, hlt j hj⟩)
  by_cases hi : D i = 0
  · simp [hi, dgMuShift_zero]
  · exact (hlt i hi).le

/-- **Sensitivity form.** If the `ℓ₂` norm of the shift is at most `Δ`, the pair is `(Δ · μ*)`-GDP in both directions. -/
theorem symIndist_gdp_dgVecShift_of_norm_le {a Δ : ℝ} (ha : 0 < a) {d : ℕ} (D : Fin d → ℤ)
    (hΔ : Real.sqrt (∑ i, (D i : ℝ) ^ 2) ≤ Δ) :
    SymIndist (Curve.gdp (Δ * dgMuStar a)) (dgVec a d) (dgVecShift a D) := by
  exact (symIndist_gdp_dgVecShift ha D).mono (Curve.gdp_mono
    ((dgMuVec_le ha D).trans (mul_le_mul_of_nonneg_right hΔ (dgMuStar_pos ha).le)))

/-- **A lower bound.** If the pair `(X, X + D)` is `μ`-GDP in both directions, then `μ` is at least the exact parameter of each
coordinate that changes. -/
theorem dgMuShift_le_of_symIndist_dgVecShift {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {d : ℕ} (D : Fin d → ℤ) (i : Fin d)
    (hi : D i ≠ 0) (h : SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a D)) :
    dgMuShift a (D i).natAbs ≤ μ := by
  have := isProbabilityMeasure_dgMeasure ha
  have (i : Fin d) := isProbabilityMeasure_dgShift ha (D i)
  -- project both laws to the coordinate `i`
  have h1 := h.map (measurable_pi_apply i)
  rw [dgVecShift_eq_pi ha, dgVec] at h1
  have e1 := (measurePreserving_eval (fun _ : Fin d => dgMeasure a) i).map_eq
  have e2 := (measurePreserving_eval (fun i : Fin d => dgShift a (D i)) i).map_eq
  unfold Function.eval at e1 e2
  rw [e1, e2] at h1
  exact (symIndist_gdp_dgShift_iff_dgMuShift ha hμ hi).1 h1

/-- For a shift in one coordinate the vector bound is the exact parameter of that coordinate. -/
private theorem dgMuVec_single {a : ℝ} (ha : 0 < a) {d : ℕ} (i : Fin d) (n : ℤ) :
    dgMuVec a (Pi.single i n) = dgMuShift a n.natAbs := by
  rw [dgMuVec, Finset.sum_eq_single i, Pi.single_eq_same, Real.sqrt_sq (dgMuShift_nonneg ha _)]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Int.natAbs_zero, dgMuShift_zero]
    norm_num
  · simp

/-- **One coordinate changes.** For a shift by `n ≠ 0` in one coordinate, the exact parameter is `dgMuShift a |n|`. -/
theorem symIndist_gdp_dgVecShift_single_iff {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {d : ℕ} (i : Fin d) {n : ℤ} (hn : n ≠ 0) :
    SymIndist (Curve.gdp μ) (dgVec a d) (dgVecShift a (Pi.single i n)) ↔ dgMuShift a n.natAbs ≤ μ := by
  constructor
  · intro h
    have hi : (Pi.single i n : Fin d → ℤ) i ≠ 0 := by rwa [Pi.single_eq_same]
    simpa only [Pi.single_eq_same] using dgMuShift_le_of_symIndist_dgVecShift ha hμ _ i hi h
  · intro h
    refine (symIndist_gdp_dgVecShift ha _).mono (Curve.gdp_mono ?_)
    rwa [dgMuVec_single ha]

end DPLean
