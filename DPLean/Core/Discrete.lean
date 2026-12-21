import DPLean.Core.Subsampling

/-!
# Discrete mechanisms

Tools for mechanisms with a finite or countable output space.

* `indist_pureDP_of_singleton`: on a countable space, pure DP follows from a bound on
  the probability of each single outcome.
* `rr ε b`: binary randomized response. It reports the bit `b` with probability
  `e^ε / (1 + e^ε)` and the other bit otherwise.
* `rrVec ε b`: independent randomized response on each bit of a vector.
  `rrVec_indist` and `rrVec_tight` show that its pure-DP parameter between two
  vectors is exactly `ε` times the number of bits that differ. The group-privacy
  bound is tight for local randomizers.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean

/-- On a countable space, a pure-DP bound on singletons gives the bound on all events. -/
theorem indist_pureDP_of_singleton {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {ε : ℝ} {P Q : Measure Ω}
    (h : ∀ ω, Q {ω} ≤ ENNReal.ofReal (Real.exp ε) * P {ω}) :
    Indist (Curve.pureDP ε) P Q := by
  rw [indist_pureDP_iff]
  intro S hS
  rw [← Measure.tsum_indicator_apply_singleton Q S hS,
    ← Measure.tsum_indicator_apply_singleton P S hS, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ω => ?_
  by_cases hω : ω ∈ S
  · simp [Set.indicator_of_mem hω, h ω]
  · simp [Set.indicator_of_notMem hω]

/-- A pure-DP bound applies to each singleton. -/
theorem Indist.pureDP_singleton {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ε : ℝ} {P Q : Measure Ω} (h : Indist (Curve.pureDP ε) P Q) (ω : Ω) :
    Q {ω} ≤ ENNReal.ofReal (Real.exp ε) * P {ω} := by
  simpa using h (measurableSet_singleton ω)

/-! ### Randomized response -/

/-- Binary randomized response with parameter `ε`: report `b` with probability
`e^ε / (1 + e^ε)` and `!b` with probability `1 / (1 + e^ε)`. -/
noncomputable def rr (ε : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε)) • Measure.dirac b +
    ENNReal.ofReal (1 / (1 + Real.exp ε)) • Measure.dirac (!b)

private theorem rr_sum (ε : ℝ) :
    Real.exp ε / (1 + Real.exp ε) + 1 / (1 + Real.exp ε) = 1 := by
  have : 0 < 1 + Real.exp ε := by positivity
  field_simp; ring

instance rr_isProbabilityMeasure (ε : ℝ) (b : Bool) : IsProbabilityMeasure (rr ε b) := by
  constructor
  simp only [rr, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), rr_sum, ENNReal.ofReal_one]

/-- The probability that randomized response reports `a` when the true bit is `b`. -/
theorem rr_singleton (ε : ℝ) (b a : Bool) :
    rr ε b {a} = if a = b then ENNReal.ofReal (Real.exp ε / (1 + Real.exp ε))
      else ENNReal.ofReal (1 / (1 + Real.exp ε)) := by
  cases a <;> cases b <;> simp [rr]

/-- Randomized response is `ε`-pure DP between any two input bits (for `ε ≥ 0`). -/
theorem rr_indist {ε : ℝ} (hε : 0 ≤ ε) (b b' : Bool) :
    Indist (Curve.pureDP ε) (rr ε b) (rr ε b') := by
  apply indist_pureDP_of_singleton
  intro a
  have hpos : 0 < 1 + Real.exp ε := by positivity
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  simp only [rr_singleton]
  split_ifs <;> rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le] <;> apply ENNReal.ofReal_le_ofReal
  · nlinarith [div_nonneg (Real.exp_pos ε).le hpos.le]
  · rw [mul_one_div]
  · rw [mul_div_assoc']; gcongr; nlinarith
  · nlinarith [div_nonneg zero_le_one hpos.le]

/-- The parameter `ε` of randomized response is tight for two different bits: each
pure-DP parameter `ε'` that holds is at least `ε`. Together with `rr_indist` (which
needs `0 ≤ ε`), the best parameter is exactly `ε`. -/
theorem rr_tight {ε ε' : ℝ} {b b' : Bool} (hb : b ≠ b')
    (h : Indist (Curve.pureDP ε') (rr ε b) (rr ε b')) : ε ≤ ε' := by
  have := (indist_pureDP_iff.1 h) {b'} (measurableSet_singleton _)
  rw [rr_singleton, rr_singleton] at this
  simp only [Ne.symm hb, ↓reduceIte] at this
  rw [← ENNReal.ofReal_mul (Real.exp_pos ε').le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have hpos : 0 < 1 + Real.exp ε := by positivity
  rw [mul_one_div, div_le_div_iff_of_pos_right hpos, Real.exp_le_exp] at this
  exact this

/-- Independent randomized response on each bit of a vector of `k` bits. -/
noncomputable def rrVec {k : ℕ} (ε : ℝ) (b : Fin k → Bool) : Measure (Fin k → Bool) :=
  Measure.pi fun i => rr ε (b i)

/-- The number of positions where two bit vectors differ. -/
def hammingDist' {k : ℕ} (b b' : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i => b i ≠ b' i).card

/-- The probability of one outcome vector under vector randomized response. -/
theorem rrVec_singleton {k : ℕ} (ε : ℝ) (b a : Fin k → Bool) :
    rrVec ε b {a} = ∏ i, rr ε (b i) {a i} := by
  simp [rrVec]

/-- The factor `e^ε` at each differing position, `1` elsewhere. -/
private noncomputable def rrFactor {k : ℕ} (ε : ℝ) (b b' : Fin k → Bool) (i : Fin k) : ℝ≥0∞ :=
  if b i ≠ b' i then ENNReal.ofReal (Real.exp ε) else 1

private theorem prod_rrFactor {k : ℕ} (ε : ℝ) (b b' : Fin k → Bool) :
    ∏ i, rrFactor ε b b' i = ENNReal.ofReal (Real.exp (hammingDist' b b' * ε)) := by
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos ε).le]
  simp only [rrFactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- Vector randomized response is `(d * ε)`-pure DP between two vectors that differ in
`d` positions. -/
theorem rrVec_indist {k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (b b' : Fin k → Bool) :
    Indist (Curve.pureDP (hammingDist' b b' * ε)) (rrVec ε b) (rrVec ε b') := by
  apply indist_pureDP_of_singleton
  intro a
  rw [rrVec_singleton, rrVec_singleton, ← prod_rrFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  simp only [rrFactor]
  split_ifs with h
  · exact (rr_indist hε _ _).pureDP_singleton (a i)
  · rw [not_not] at h; simp [h]

/-- **The bound `d * ε` is tight.** No smaller pure-DP parameter holds between two
vectors that differ in `d` positions. Together with `rrVec_indist` (which needs
`0 ≤ ε`), the best parameter is exactly `d * ε`. -/
theorem rrVec_tight {k : ℕ} {ε ε' : ℝ} (b b' : Fin k → Bool)
    (h : Indist (Curve.pureDP ε') (rrVec ε b) (rrVec ε b')) : hammingDist' b b' * ε ≤ ε' := by
  have hpos : 0 < 1 + Real.exp ε := by positivity
  have hb := h.pureDP_singleton b'
  rw [rrVec_singleton, rrVec_singleton] at hb
  -- each factor of the left side is `rrFactor * (factor of the right side)`
  have key : ∀ i, rr ε (b' i) {b' i} = rrFactor ε b b' i * rr ε (b i) {b' i} := by
    intro i
    simp only [rrFactor, rr_singleton]
    by_cases hi : b i = b' i
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte, Ne.symm hi]
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le, mul_one_div]
  simp only [key] at hb
  rw [Finset.prod_mul_distrib, prod_rrFactor] at hb
  have hR0 : ∏ i, rr ε (b i) {b' i} ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [rr_singleton]
    split_ifs <;> simp <;> positivity
  have hRt : ∏ i, rr ε (b i) {b' i} ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
  have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
  rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this

end DPLean
