import DPLean.DiscreteGaussian.Centre

/-!
# The exact Gaussian-DP parameter of the discrete Gaussian mechanism for each integer shift

`DPLean.DiscreteGaussian.Centre` gives the exact parameter for a shift by `1` and the upper bound `|D| μ*` for a shift by `D`.
This file gives the exact parameter for each integer shift `D ≠ 0`.

Let `a = 1 / σ > 0`, `μ ≥ 0`, and `n = |D| ≥ 1`. After a translation, and a reversal of the pair when `D < 0`, the pair
`(X, X + D)` satisfies `μ`-GDP if and only if each window of `n` cells in a row has total length at most `μ`
(`indist_gdp_dgShift_iff`, for a natural number `n ≥ 1`). The cells get shorter away from the centre (`dgStep_succ_lt`) and they
are symmetric (`dgStep_neg`). So the longest window is the window around the centre, `dgMuShift a n`:

* `dgLevel_sub_le_dgMuShift`: each window of `n` cells is at most `dgMuShift a n`.
* `indist_gdp_dgShift_iff_dgMuShift` (a natural number `D ≥ 1`), `symIndist_gdp_dgShift_iff_dgMuShift` (an integer `D ≠ 0`, both
  directions of the pair): the pair satisfies `μ`-GDP **if and only if** `μ ≥ dgMuShift a |D|`.
* `dgMuShift_odd`, `dgMuShift_even`: `dgMuShift a (2r + 1) = 2 g(r)` and `dgMuShift a (2r) = g(r) + g(r − 1)`, where `g = dgLevel a`.
* `mul_lt_dgMuShift`, `dgMuShift_lt_mul`: `n / σ < dgMuShift a n` for `n ≥ 1`, and `dgMuShift a n < n μ*` for `n ≥ 2`.

So the cost of a shift by `n ≥ 2` is strictly between the cost `n / σ` of the continuous Gaussian mechanism and `n` times the
cost of a shift by `1`. For `n = 1` it is `μ*`.

In a search on 23 December 2026 we did not find this formula in the literature. It follows in a few lines from the reduction to
windows (known: Su, Su and Wang, arXiv 2410.09296, Theorem A.7) and from the fact that the cells get shorter away from the centre
(`DPLean.DiscreteGaussian.Centre`).

Limits: one discrete Gaussian number; a query with one coordinate, integer values and a fixed shift `D`. Vectors, sums of
discrete Gaussian numbers and sampling are not covered.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The total length of the window of `D` cells around the centre: `g(⌊D/2⌋) − g(⌊D/2⌋ − D)`. -/
noncomputable def dgMuShift (a : ℝ) (D : ℕ) : ℝ := dgLevel a ((D / 2 : ℕ) : ℤ) - dgLevel a (((D / 2 : ℕ) : ℤ) - (D : ℤ))

/-- A shift by `1`: the central cell. -/
theorem dgMuShift_one {a : ℝ} (ha : 0 < a) : dgMuShift a 1 = dgMuStar a := by
  simp [dgMuShift, ← dgStep_zero ha, dgStep]

/-- An odd shift. -/
theorem dgMuShift_odd {a : ℝ} (ha : 0 < a) (r : ℕ) : dgMuShift a (2 * r + 1) = 2 * dgLevel a (r : ℤ) := by
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (r : ℤ) - ((2 * r + 1 : ℕ) : ℤ) = -1 - r := by push_cast; ring
  rw [dgMuShift, h1, h2, dgLevel_neg ha]
  ring

/-- An even shift. -/
theorem dgMuShift_even {a : ℝ} (ha : 0 < a) (r : ℕ) :
    dgMuShift a (2 * r) = dgLevel a (r : ℤ) + dgLevel a ((r : ℤ) - 1) := by
  have h1 : 2 * r / 2 = r := by omega
  have h2 : (r : ℤ) - ((2 * r : ℕ) : ℤ) = -1 - ((r : ℤ) - 1) := by push_cast; ring
  rw [dgMuShift, h1, h2, dgLevel_neg ha]
  ring

/-- A cell that is farther from the centre is not longer. -/
private lemma dgStep_le_of_natAbs_le {a : ℝ} (ha : 0 < a) {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    dgStep a y ≤ dgStep a x := by
  have anti : Antitone fun n : ℕ => dgStep a n := antitone_nat_of_succ_le fun n => by
    push_cast
    exact (dgStep_succ_lt ha (Int.natCast_nonneg n)).le
  have abs (z : ℤ) : dgStep a z = dgStep a (z.natAbs : ℤ) := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · simp
    · rw [dgStep_neg ha]; simp
  rw [abs x, abs y]
  exact anti h

/-- **The window around the centre is the longest window.** -/
theorem dgLevel_sub_le_dgMuShift {a : ℝ} (ha : 0 < a) (j : ℤ) (D : ℕ) :
    dgLevel a j - dgLevel a (j - D) ≤ dgMuShift a D := by
  obtain ⟨c, hc⟩ : ∃ c, c = D / 2 := ⟨_, rfl⟩
  rw [dgMuShift, ← hc]
  -- to the right of the centre the windows get shorter
  have up (n : ℕ) : dgLevel a ((c : ℤ) + n) - dgLevel a ((c : ℤ) + n - D) ≤
      dgLevel a (c : ℤ) - dgLevel a ((c : ℤ) - D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := dgStep_le_of_natAbs_le ha (x := (c : ℤ) + n + 1 - D) (y := (c : ℤ) + n + 1) (by omega)
      rw [dgStep, dgStep, add_sub_cancel_right,
        show (c : ℤ) + n + 1 - D - 1 = c + n - D by ring] at h
      push_cast
      rw [← add_assoc]
      linarith
  -- to the left of the centre the windows get shorter
  have down (n : ℕ) : dgLevel a ((c : ℤ) - n) - dgLevel a ((c : ℤ) - n - D) ≤
      dgLevel a (c : ℤ) - dgLevel a ((c : ℤ) - D) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := dgStep_le_of_natAbs_le ha (x := (c : ℤ) - n) (y := (c : ℤ) - n - D) (by omega)
      rw [dgStep, dgStep, show (c : ℤ) - n - D - 1 = c - n - 1 - D by ring] at h
      push_cast
      rw [← sub_sub]
      linarith
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (j - c)
  · rw [show j = (c : ℤ) + n by omega]; exact up n
  · rw [show j = (c : ℤ) - n by omega]; exact down n

/-- The exact parameter is larger than the parameter `D / σ` of the continuous Gaussian mechanism. -/
theorem mul_lt_dgMuShift {a : ℝ} (ha : 0 < a) {D : ℕ} (hD : 1 ≤ D) : (D : ℝ) * a < dgMuShift a D := by
  rw [dgMuShift, dgLevel_sub_eq_sum]
  calc (D : ℝ) * a = ∑ _i ∈ Finset.range D, a := by simp
    _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega))
        fun i _ => lt_dgStep ha _

/-- For `D ≥ 2` the exact parameter is smaller than `D` times the parameter of a shift by `1`. -/
theorem dgMuShift_lt_mul {a : ℝ} (ha : 0 < a) {D : ℕ} (hD : 2 ≤ D) : dgMuShift a D < (D : ℝ) * dgMuStar a := by
  rw [dgMuShift, dgLevel_sub_eq_sum]
  calc _ < ∑ _i ∈ Finset.range D, dgMuStar a :=
        Finset.sum_lt_sum (fun i _ => dgStep_le_dgMuStar ha _)
          ⟨0, Finset.mem_range.2 (by omega), dgStep_lt_dgMuStar ha (by omega)⟩
    _ = (D : ℝ) * dgMuStar a := by simp

/-- The exact parameter increases with the shift. -/
theorem dgMuShift_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (dgMuShift a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [dgMuShift_even ha, dgMuShift_odd ha]
    linarith [dgLevel_strictMono ha (show (r : ℤ) - 1 < r by omega)]
  · rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, dgMuShift_even ha, dgMuShift_odd ha]
    push_cast
    rw [add_sub_cancel_right]
    linarith [dgLevel_strictMono ha (show (r : ℤ) < r + 1 by omega)]

/-- **The exact Gaussian-DP parameter for a shift by `D ≥ 1`.** -/
theorem indist_gdp_dgShift_iff_dgMuShift {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {D : ℕ} (hD : 1 ≤ D) :
    Indist (Curve.gdp μ) (dgMeasure a) (dgShift a D) ↔ dgMuShift a D ≤ μ := by
  rw [indist_gdp_dgShift_iff ha hμ hD]
  exact ⟨fun h => h _, fun h j => (dgLevel_sub_le_dgMuShift ha j D).trans h⟩

/-- **The exact Gaussian-DP parameter for each integer shift `D ≠ 0`, both directions of the pair.** -/
theorem symIndist_gdp_dgShift_iff_dgMuShift {a μ : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) {D : ℤ} (hD : D ≠ 0) :
    SymIndist (Curve.gdp μ) (dgMeasure a) (dgShift a D) ↔ dgMuShift a D.natAbs ≤ μ := by
  have key (n : ℕ) (hn : n ≠ 0) :
      SymIndist (Curve.gdp μ) (dgMeasure a) (dgShift a n) ↔ dgMuShift a n ≤ μ := by
    have hn1 := Nat.one_le_iff_ne_zero.2 hn
    rw [SymIndist, indist_gdp_dgShift_iff' ha hμ hn1, ← indist_gdp_dgShift_iff ha hμ hn1, and_self,
      indist_gdp_dgShift_iff_dgMuShift ha hμ hn1]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg D
  · simpa using key n (by simpa using hD)
  · rw [Int.natAbs_neg, Int.natAbs_natCast, ← key n (by simpa using hD)]
    -- the translations by `n` and `-n` exchange the pair of the shift `-n` and the reversed pair of `n`
    have e (m : ℤ) : (dgShift a m).map (fun x : ℤ => x + -m) = dgMeasure a := by
      rw [dgShift, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    constructor <;> intro h
    · have h1 := (h.map (f := fun x : ℤ => x + -(-(n : ℤ))) (by fun_prop)).symm
      rw [e] at h1
      simpa [dgShift] using h1
    · have h1 := (h.map (f := fun x : ℤ => x + -(n : ℤ)) (by fun_prop)).symm
      rw [e] at h1
      simpa [dgShift] using h1

end DPLean
