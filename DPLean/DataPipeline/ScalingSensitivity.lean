import Mathlib

/-!
# Standard scaling: one replaced record can change the other records by more than the printed bound

This file treats one example for Proposition 6 of arXiv 2403.13041, version 4 (21 June 2024). Standard scaling subtracts the mean from each
record and divides by the standard deviation. The proposition prints an equality for the largest change of a common
record if one record is replaced. This file tests the part `≤`. The records
are in the closed unit ball. For `n` records the printed bound is `2 / (s³ n) + 2 / (n s)`. Here `s` is the smaller standard deviation of
the two data sets. The file uses the formula of Appendix C.4, without clipping after the scaling.

**The inequality as printed fails for these parameters and this reading:** the dimension 1 and `n = 1000`, with 100 records at `-1` and 900
records at `1`. One record moves from `1` to `-1`. The smaller standard deviation is `0.6` for the divisor `n` of the variance. For the
divisor `n - 1` it is approximately `0.6003` (numerical, not in Lean). For both divisors the printed bound is less than `0.0126`, and the change of a common record at `-1` is more than `0.0162`
(`scaling_change_gt_printed`). The data are constructed. They are not the data of an experiment of the paper (not in Lean).

**What stays valid.** The definition of standard scaling. The example says nothing about a scaling with clipping after it, about a standard
deviation of zero, or about the privacy of a later training. Numerical, not in Lean: the example has
the change `0.016547` and the printed bound `0.012593` for the divisor `n`, and `0.016539` and `0.012577` for the divisor `n - 1`.

**A corrected bound (not in Lean).** Appendix C.4 of the paper uses `2/n` for the largest change of the variance and cites arXiv 1607.08554.
That source (Appendix E, equation (E.1)) gives `(c₁ - c₀)²/n` for records in `[c₀, c₁]` and the divisor `n - 1`. For `[-1, 1]` this is `4/n`.
With this value, the calculation of the paper gives the bound `4 / (s³ n) + 2 / (n s)` in dimension 1, for both divisors. For the example
this is approximately `0.02185` and `0.02182` (numerical). We do not say that this bound is the best one.

## Modelling choices

| Choice here | Relation to the paper |
|---|---|
| Dimension 1, records in `[-1, 1]` | the closed unit ball of the dimension 1 |
| No clipping after the scaling | the formula of Appendix C.4. The scaled records can be outside the unit ball: in the example a value is `-3`. Section 3.2 of the paper defines the processing as a map into the unit ball or the empty value, so this point needs a separate treatment |
| One record is replaced | as in the paper |
| The divisor of the variance is `1000` or `999` | the paper says "sample variances" and gives no formula. The theorem holds for both divisors |
| `s` is the minimum over the two data sets | the paper takes the minimum over a collection `L` of data sets. Here `L` contains the two data sets only, and the definition of the paper permits this |
| The changed value is that of a common record | as in the paper. The replaced record is not used |

## Limits

The theorem is one example. It is not a statement about all standard deviations. The largest possible change and a general upper bound are
not in Lean.

## Earlier work

We did not find this example in earlier work. The corrected bound above follows easily from the sensitivity of the variance in
arXiv 1607.08554.
-/

namespace DPLean.ScalingSensitivity

open Finset

variable {ι : Type*} [Fintype ι]

/-- The mean of the records. -/
noncomputable def scalingMean (D : ι → ℝ) : ℝ := (∑ i, D i) / Fintype.card ι

/-- The standard deviation of the records. The variance has the divisor `r`, for example the number `n` of the records or `n - 1`. -/
noncomputable def scalingSd (r : ℝ) (D : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (D i - scalingMean D) ^ 2) / r)

/-- Standard scaling of the record `i`. -/
noncomputable def standardScale (r : ℝ) (D : ι → ℝ) (i : ι) : ℝ :=
  (D i - scalingMean D) / scalingSd r D

/-- The printed bound of Proposition 6 for `n` records and the smaller standard deviation `s`. -/
noncomputable def printedScaling (n : ℕ) (s : ℝ) : ℝ := 2 / (s ^ 3 * n) + 2 / (n * s)

/-- The 1000 records of the example: 100 records at `-1`, the record that is replaced, and 899 records at `1`. -/
abbrev ScalingIndex : Type := Fin 100 ⊕ Unit ⊕ Fin 899

/-- The data set before the change. -/
def scalingData : ScalingIndex → ℝ := Sum.elim (fun _ => -1) (Sum.elim (fun _ => 1) fun _ => 1)

/-- The data set after the change: the replaced record is `-1`. -/
def scalingData' : ScalingIndex → ℝ :=
  Sum.elim (fun _ => -1) (Sum.elim (fun _ => -1) fun _ => 1)

/-- The example has 1000 records. -/
theorem card_scalingIndex : Fintype.card ScalingIndex = 1000 := by
  simp [ScalingIndex]

/-- The mean before the change is `0.8`. -/
theorem scalingMean_before : scalingMean scalingData = 0.8 := by
  rw [scalingMean, card_scalingIndex]
  simp only [Fintype.sum_sum_type, scalingData, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_unit]
  norm_num

/-- The mean after the change is `0.798`. -/
theorem scalingMean_after : scalingMean scalingData' = 0.798 := by
  rw [scalingMean, card_scalingIndex]
  simp only [Fintype.sum_sum_type, scalingData', Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_unit]
  norm_num

/-- The standard deviation before the change. For the divisor `1000` it is `0.6`. -/
theorem scalingSd_before (r : ℝ) : scalingSd r scalingData = Real.sqrt (360 / r) := by
  rw [scalingSd, scalingMean_before]
  congr 2
  simp only [Fintype.sum_sum_type, scalingData, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_unit]
  norm_num

/-- The standard deviation after the change. -/
theorem scalingSd_after (r : ℝ) : scalingSd r scalingData' = Real.sqrt (363.196 / r) := by
  rw [scalingSd, scalingMean_after]
  congr 2
  simp only [Fintype.sum_sum_type, scalingData', Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, Fintype.card_unit]
  norm_num

/-- For the divisor `1000` the standard deviation before the change is `0.6`. -/
theorem scalingSd_before_thousand : scalingSd 1000 scalingData = 0.6 := by
  rw [scalingSd_before, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

/-- The numerical step: bounds for the two standard deviations give the two inequalities of the example. -/
private theorem scaling_aux {s s' h l : ℝ} (h1 : 0.5999 < s) (h2 : s < h) (h3 : l < s')
    (hl : 0 < l) (hnum : 0.0162 < 1.8 / h - 1.798 / l) :
    printedScaling 1000 s < 0.0126 ∧ 0.0162 < |(-1 - 0.8) / s - (-1 - 0.798) / s'| := by
  have hs : 0 < s := lt_trans (by norm_num) h1
  constructor
  · have b1 : 2 / (s ^ 3 * 1000) < 2 / (0.5999 ^ 3 * 1000) := by gcongr
    have b2 : 2 / (1000 * s) < 2 / (1000 * 0.5999) := by gcongr
    rw [printedScaling]
    norm_num at b1 b2 ⊢
    linarith
  · have b1 : 1.8 / h < 1.8 / s := div_lt_div_of_pos_left (by norm_num) hs h2
    have b2 : 1.798 / s' < 1.798 / l := div_lt_div_of_pos_left (by norm_num) hl h3
    have e : ((-1 : ℝ) - 0.8) / s - (-1 - 0.798) / s' = 1.798 / s' - 1.8 / s := by ring
    rw [e, abs_sub_comm, lt_abs]
    left
    linarith

/-- **The inequality of Proposition 6 as printed fails for these data**, for the divisor `n = 1000` and for the divisor `n - 1 = 999` of the
variance. All records are in `[-1, 1]`, and the data sets differ in one record. The printed bound for the smaller standard deviation is less
than `0.0126`. The scaled value of the common record `inl 0` changes by more than `0.0162`. -/
theorem scaling_change_gt_printed {r : ℝ} (hr : r = 1000 ∨ r = 999) :
    (∀ i, |scalingData i| ≤ 1 ∧ |scalingData' i| ≤ 1) ∧
      (∀ i, i ≠ Sum.inr (Sum.inl ()) → scalingData i = scalingData' i) ∧
      printedScaling (Fintype.card ScalingIndex)
        (min (scalingSd r scalingData) (scalingSd r scalingData')) < 0.0126 ∧
      0.0162 < |standardScale r scalingData (Sum.inl 0) -
        standardScale r scalingData' (Sum.inl 0)| := by
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> norm_num
  have hmin : min (scalingSd r scalingData) (scalingSd r scalingData') = Real.sqrt (360 / r) := by
    rw [scalingSd_before, scalingSd_after]
    exact min_eq_left (Real.sqrt_le_sqrt (by gcongr; norm_num))
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i | i) <;> simp [scalingData, scalingData']
  · rintro (i | i | i) h
    · rfl
    · exact absurd rfl h
    · rfl
  · rw [hmin, card_scalingIndex, standardScale, standardScale, scalingMean_before,
      scalingMean_after, scalingSd_before, scalingSd_after]
    simp only [scalingData, scalingData', Sum.elim_inl]
    rcases hr with rfl | rfl
    · exact scaling_aux (h := 0.60001) (l := 0.6026) (Real.lt_sqrt_of_sq_lt (by norm_num))
        ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)) (Real.lt_sqrt_of_sq_lt (by norm_num))
        (by norm_num) (by norm_num)
    · exact scaling_aux (h := 0.600301) (l := 0.60295) (Real.lt_sqrt_of_sq_lt (by norm_num))
        ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)) (Real.lt_sqrt_of_sq_lt (by norm_num))
        (by norm_num) (by norm_num)

end DPLean.ScalingSensitivity
