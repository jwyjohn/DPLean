import DPLean.Allocation.GaussianDominance

/-!
# Random allocation for a patient with many records

A patient (or any other protected group) owns the records `R`. In each epoch `e : κ` each record is allocated to `k` of the `T` steps,
independently of the other records. The matrix mechanism uses the strategy `C`, whose Gram matrix has nonnegative entries.
Step `s` of epoch `e` adds the column `(e, s)` of `C` once for each record of the patient in this step (`patient_mean_eq`).

`patient_allocation_symIndist`: the two-sided privacy curve of the patient at `ε ≥ 0` is at most `1 / (2 s)` times an integral,
for each `0 < s ≤ e^ε`. The integral is over `t` from `e^ε - s` to `∞`. The integrand is the curve at `log t` (remove direction)
for Poisson sampling of the records with the same rate `k / T`.

The finite set `R` is arbitrary, and the theorem is for one group. It can be applied to each group of a family of overlapping
groups separately. It makes no statement about all groups together.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

namespace DPLean

variable {R κ ι ρ : Type*} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype ρ]
  [DecidableEq ρ]

/-- The strategy matrix for the participations of the records: each record uses the same columns. -/
def patientMatrix (R : Type*) (C : Matrix ρ (κ × ι) ℝ) : Matrix ρ ((R × κ) × ι) ℝ := fun t x => C t (x.1.2, x.2)

omit [Fintype ρ] [DecidableEq ρ] in
/-- The mean of the output is `C` times the vector of the numbers of records in the steps. -/
theorem patient_mean_eq (C : Matrix ρ (κ × ι) ℝ) (S : Finset ((R × κ) × ι)) (t : ρ) :
    ∑ x ∈ S, patientMatrix R C t x = ∑ y : κ × ι, C t y * #(univ.filter fun r : R => ((r, y.1), y.2) ∈ S) := by
  have h : ∀ y : κ × ι, C t y * #(univ.filter fun r : R => ((r, y.1), y.2) ∈ S)
      = ∑ r : R, if ((r, y.1), y.2) ∈ S then C t y else 0 := by
    intro y
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [h]
  calc ∑ x ∈ S, patientMatrix R C t x = ∑ x : (R × κ) × ι, if x ∈ S then C t (x.1.2, x.2) else 0 := by
        rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
    _ = ∑ y : κ × ι, ∑ r : R, if ((r, y.1), y.2) ∈ S then C t y else 0 := by
        simp only [Fintype.sum_prod_type]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem patient_gram_nonneg {C : Matrix ρ (κ × ι) ℝ} (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) (i j : (R × κ) × ι) :
    0 ≤ ((patientMatrix R C)ᵀ * patientMatrix R C) i j := hC (i.1.2, i.2) (j.1.2, j.2)

/-- **Patient-level bound for random allocation**, for one finite set `R` of records. The two laws are the noise with and without
the shift by the record counts. -/
theorem patient_allocation_symIndist [Nonempty ι] {C : Matrix ρ (κ × ι) ℝ} (hC : ∀ i j, 0 ≤ (Cᵀ * C) i j) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {k : ℕ} (hk : k ≤ Fintype.card ι) {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ} (hs : 0 < s) (hsε : s ≤ Real.exp ε) :
    max (hockeyStick ε (samplerLaw (patientMatrix R C) σ (blockSampler fun _ : R × κ => uniformSampler ι k)) (noisePi fun _ => σ))
        (hockeyStick ε (noisePi fun _ => σ) (samplerLaw (patientMatrix R C) σ (blockSampler fun _ : R × κ => uniformSampler ι k)))
      ≤ ENNReal.ofReal (1 / (2 * s)) * ∫⁻ t in Set.Ioi (Real.exp ε - s),
        hockeyStick (Real.log t) (samplerLaw (patientMatrix R C) σ (poissonSampler fun _ : (R × κ) × ι => (k : ℝ) / Fintype.card ι))
          (noisePi fun _ => σ) :=
  allocation_symIndist (patient_gram_nonneg hC) hσ hk hε hs hsε

end DPLean
