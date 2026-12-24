import DPLean.Auditing.UserLevel

/-!
# The recursion of user-level auditing for two users and two canaries

`DPLean.Auditing.UserLevel` bounds the probability of at least `v` correct guesses by the recursion `auditRec ε k v U 0`.
This file computes the recursion for two users (`U = 2`), two canaries for each user (`k = 2`) and a general `ε ≥ 0`. It
compares the result with the exact maximum of the probability. Write `E = e^ε`. The exact maxima are:

* `v = 1`: `1 - 1 / (1 + 3 E)²`;
* `v = 2`: `(E² + 10 E) / (E² + 10 E + 5)`;
* `v = 3`: `5 E² / (5 E² + 10 E + 1)`;
* `v = 4`: `E² / (3 + E)²`.

The theorems are:

* `auditRec_two_users_one`, `auditRec_two_users_four`: for `v = 1` and `v = 4` the recursion is equal to the exact maximum.
* `auditRec_two_users_two`: the closed form `recTwoTwo E` for `v = 2`. It has two cases, `E ≤ 5` and `5 < E`.
* `auditRec_two_users_three`: the closed form `recTwoThree E` for `v = 3`. It is one rational function.
* `le_auditRec_two_users_two`, `auditRec_two_users_two_eq_iff`: for `v = 2` the recursion is at least the exact maximum. For
  `ε > 0` the two are equal if and only if `E = 5`.
* `lt_auditRec_two_users_three`: for `v = 3` and `ε > 0` the recursion is larger than the exact maximum.
* `auditRec_two_users_two_log_five`: at `E = 5` and `v = 2` the recursion is `15/16`.
* `auditRec_three_canaries_log_two`: for three canaries for each user, `v = 5` and `E = 2`, the recursion is
  `7 E² / (7 E² + 41 E + 16) = 2/9`.

Limit: two users, two canaries each; the exact maxima are proved in `DPLean.Auditing.OverlappingUnits`. In this file they are
only explicit real expressions. The last theorem has three canaries for each user. This file does not prove that its value is
an exact maximum.
-/

open Finset

namespace DPLean

/-! ### One step of the recursion -/

/-- `thresholdMax` for two canaries is the maximum of three numbers. This lemma identifies the maximum. -/
private lemma thresholdMax_two_canaries {ε E m : ℝ} (hE : Real.exp ε = E) {h : ℕ → ℝ}
    (h0 : (h 0 + 2 * h 1 + h 2) / 4 ≤ m) (h1 : (h 0 + 2 * E * h 1 + E * h 2) / (1 + 3 * E) ≤ m)
    (h2 : (h 0 + 2 * h 1 + E * h 2) / (3 + E) ≤ m)
    (hm : m = (h 0 + 2 * E * h 1 + E * h 2) / (1 + 3 * E) ∨ m = (h 0 + 2 * h 1 + E * h 2) / (3 + E)) :
    thresholdMax ε 2 h = m := by
  have hE0 : 0 < E := hE ▸ Real.exp_pos ε
  have v0 : thresholdVal ε 2 h 0 = (h 0 + 2 * h 1 + h 2) / 4 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    field_simp
    ring
  have v1 : thresholdVal ε 2 h 1 = (h 0 + 2 * E * h 1 + E * h 2) / (1 + 3 * E) := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    field_simp
    ring
  have v2 : thresholdVal ε 2 h 2 = (h 0 + 2 * h 1 + E * h 2) / (3 + E) := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    field_simp
    ring
  have v3 : thresholdVal ε 2 h 3 = (h 0 + 2 * h 1 + h 2) / 4 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) ?_
  · have ht : t < 4 := mem_range.1 ht
    interval_cases t
    · exact v0.trans_le h0
    · exact v1.trans_le h1
    · exact v2.trans_le h2
    · exact v3.trans_le h0
  · rcases hm with hm | hm
    · rw [hm, ← v1]
      exact thresholdVal_le_thresholdMax _ 2 h (by norm_num)
    · rw [hm, ← v2]
      exact thresholdVal_le_thresholdMax _ 2 h (by norm_num)

/-- One user is left and enough guesses are already correct. -/
private lemma auditRec_one_done (ε : ℝ) {v s : ℕ} (h : v ≤ s) : auditRec ε 2 v 1 s = 1 := by
  have e : (fun c => auditRec ε 2 v 0 (s + c)) = fun _ => 1 := by
    funext c
    simp only [auditRec]
    exact ite_eq_left (by omega)
  exact (congrArg (thresholdMax ε 2) e).trans (thresholdMax_const ε 2 1)

/-- One user is left and too few guesses are correct. -/
private lemma auditRec_one_zero (ε : ℝ) {v s : ℕ} (h : s + 3 ≤ v) : auditRec ε 2 v 1 s = 0 := by
  refine le_antisymm ?_ (auditRec_nonneg ε 2 v 1 s)
  change (range (2 + 2)).sup' nonempty_range_add_one (thresholdVal ε 2 fun c => auditRec ε 2 v 0 (s + c)) ≤ 0
  refine sup'_le _ _ fun t _ => le_of_eq ?_
  have a0 : ¬ v ≤ s := by omega
  have a1 : ¬ v ≤ s + 1 := by omega
  have a2 : ¬ v ≤ s + 2 := by omega
  simp [thresholdVal, sum_range_succ, auditRec, a0, a1, a2]

/-- One user is left and one more correct guess is necessary. -/
private lemma auditRec_one_need_one {ε E : ℝ} (hE : Real.exp ε = E) (h1 : 1 ≤ E) (s : ℕ) :
    auditRec ε 2 (s + 1) 1 s = 3 * E / (1 + 3 * E) := by
  have hE0 : 0 < E := by linarith
  refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inl ?_) <;> simp [auditRec]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · ring

/-- One user is left and two more correct guesses are necessary. -/
private lemma auditRec_one_need_two {ε E : ℝ} (hE : Real.exp ε = E) (h1 : 1 ≤ E) (s : ℕ) :
    auditRec ε 2 (s + 2) 1 s = E / (3 + E) := by
  have hE0 : 0 < E := by linarith
  refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inr ?_) <;> simp [auditRec]
  · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-! ### The cases in which the recursion is exact -/

/-- **At least one correct guess.** The recursion is equal to the exact maximum. -/
theorem auditRec_two_users_one {ε : ℝ} (hε : 0 ≤ ε) :
    auditRec ε 2 1 2 0 = 1 - 1 / (1 + 3 * Real.exp ε) ^ 2 := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize hE : Real.exp ε = E at h1 ⊢
  have hE1 : 0 ≤ E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  have r0 : auditRec ε 2 1 1 0 = 3 * E / (1 + 3 * E) := auditRec_one_need_one hE h1 0
  have r1 : auditRec ε 2 1 1 1 = 1 := auditRec_one_done ε (by norm_num)
  have r2 : auditRec ε 2 1 1 2 = 1 := auditRec_one_done ε (by norm_num)
  refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inl ?_) <;> simp only [zero_add, r0, r1, r2]
  · have e : 1 - 1 / (1 + 3 * E) ^ 2 - (3 * E / (1 + 3 * E) + 2 * 1 + 1) / 4 =
        3 * (E - 1) / (4 * (1 + 3 * E) ^ 2) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (by linarith) (by positivity))
  · exact le_of_eq (by field_simp; ring)
  · have e : 1 - 1 / (1 + 3 * E) ^ 2 - (3 * E / (1 + 3 * E) + 2 * 1 + E * 1) / (3 + E) =
        2 * (E - 1) / ((3 + E) * (1 + 3 * E) ^ 2) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (by linarith) (by positivity))
  · field_simp; ring

/-- **All four guesses correct.** The recursion is equal to the exact maximum. -/
theorem auditRec_two_users_four {ε : ℝ} (hε : 0 ≤ ε) :
    auditRec ε 2 4 2 0 = Real.exp ε ^ 2 / (3 + Real.exp ε) ^ 2 := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize hE : Real.exp ε = E at h1 ⊢
  have hE1 : 0 ≤ E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  have r0 : auditRec ε 2 4 1 0 = 0 := auditRec_one_zero ε (by norm_num)
  have r1 : auditRec ε 2 4 1 1 = 0 := auditRec_one_zero ε (by norm_num)
  have r2 : auditRec ε 2 4 1 2 = E / (3 + E) := auditRec_one_need_two hE h1 2
  refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inr ?_) <;> simp only [zero_add, r0, r1, r2]
  · have e : E ^ 2 / (3 + E) ^ 2 - (2 * 0 + E / (3 + E)) / 4 =
        3 * E * (E - 1) / (4 * (3 + E) ^ 2) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) hE1) (by positivity))
  · have e : E ^ 2 / (3 + E) ^ 2 - (2 * E * 0 + E * (E / (3 + E))) / (1 + 3 * E) =
        2 * E ^ 2 * (E - 1) / ((3 + E) ^ 2 * (1 + 3 * E)) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) hE1) (by positivity))
  · exact le_of_eq (by field_simp; ring)
  · field_simp; ring

/-! ### At least two correct guesses -/

/-- The value of the recursion for two users, two canaries each and `v = 2`, as a function of `E = e^ε`. -/
noncomputable def recTwoTwo (E : ℝ) : ℝ :=
  if E ≤ 5 then E * (9 * E ^ 2 + 31 * E + 4) / ((3 + E) * (1 + 3 * E) ^ 2)
  else E * (3 * E ^ 2 + 19 * E + 22) / ((3 + E) ^ 2 * (1 + 3 * E))

/-- **The closed form for `v = 2`.** -/
theorem auditRec_two_users_two {ε : ℝ} (hε : 0 ≤ ε) : auditRec ε 2 2 2 0 = recTwoTwo (Real.exp ε) := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize hE : Real.exp ε = E at h1 ⊢
  have hE1 : 0 ≤ E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  have r0 : auditRec ε 2 2 1 0 = E / (3 + E) := auditRec_one_need_two hE h1 0
  have r1 : auditRec ε 2 2 1 1 = 3 * E / (1 + 3 * E) := auditRec_one_need_one hE h1 1
  have r2 : auditRec ε 2 2 1 2 = 1 := auditRec_one_done ε le_rfl
  unfold recTwoTwo
  split_ifs with h5
  · have h5' : 0 ≤ 5 - E := by linarith
    refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inl ?_) <;> simp only [zero_add, r0, r1, r2]
    · have e : E * (9 * E ^ 2 + 31 * E + 4) / ((3 + E) * (1 + 3 * E) ^ 2) -
          (E / (3 + E) + 2 * (3 * E / (1 + 3 * E)) + 1) / 4 =
          (E - 1) * (25 * E + 3) / (4 * (3 + E) * (1 + 3 * E) ^ 2) := by field_simp; ring
      exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg hE1 (by positivity)) (by positivity))
    · exact le_of_eq (by field_simp; ring)
    · have e : E * (9 * E ^ 2 + 31 * E + 4) / ((3 + E) * (1 + 3 * E) ^ 2) -
          (E / (3 + E) + 2 * (3 * E / (1 + 3 * E)) + E * 1) / (3 + E) =
          2 * E * ((5 - E) * (E - 1)) / ((3 + E) ^ 2 * (1 + 3 * E) ^ 2) := by field_simp; ring
      exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) (mul_nonneg h5' hE1)) (by positivity))
    · field_simp; ring
  · have h5' : 0 ≤ E - 5 := by linarith
    refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inr ?_) <;> simp only [zero_add, r0, r1, r2]
    · have e : E * (3 * E ^ 2 + 19 * E + 22) / ((3 + E) ^ 2 * (1 + 3 * E)) -
          (E / (3 + E) + 2 * (3 * E / (1 + 3 * E)) + 1) / 4 =
          (E - 1) * (11 * E + 9) / (4 * (3 + E) ^ 2 * (1 + 3 * E)) := by field_simp; ring
      exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg hE1 (by positivity)) (by positivity))
    · have e : E * (3 * E ^ 2 + 19 * E + 22) / ((3 + E) ^ 2 * (1 + 3 * E)) -
          (E / (3 + E) + 2 * E * (3 * E / (1 + 3 * E)) + E * 1) / (1 + 3 * E) =
          2 * E * ((E - 5) * (E - 1)) / ((3 + E) ^ 2 * (1 + 3 * E) ^ 2) := by field_simp; ring
      exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) (mul_nonneg h5' hE1)) (by positivity))
    · exact le_of_eq (by field_simp; ring)
    · field_simp; ring

/-- The difference between the closed form and the exact maximum is `|E - 5| (E - 1)` times a positive number. -/
private lemma recTwoTwo_sub {E : ℝ} (hE0 : 0 < E) :
    ∃ c, 0 < c ∧ recTwoTwo E - (E ^ 2 + 10 * E) / (E ^ 2 + 10 * E + 5) = c * (|E - 5| * (E - 1)) := by
  unfold recTwoTwo
  split_ifs with h5
  · refine ⟨2 * E * (E + 1) / ((3 + E) * (1 + 3 * E) ^ 2 * (E ^ 2 + 10 * E + 5)), by positivity, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    field_simp
    ring
  · refine ⟨4 * E / ((3 + E) ^ 2 * (1 + 3 * E) * (E ^ 2 + 10 * E + 5)), by positivity, ?_⟩
    rw [abs_of_pos (by linarith)]
    field_simp
    ring

/-- **At least two correct guesses.** The recursion is at least the exact maximum. -/
theorem le_auditRec_two_users_two {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp ε ^ 2 + 10 * Real.exp ε) / (Real.exp ε ^ 2 + 10 * Real.exp ε + 5) ≤ auditRec ε 2 2 2 0 := by
  obtain ⟨c, hc, h⟩ := recTwoTwo_sub (Real.exp_pos ε)
  have h1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 (Real.one_le_exp hε)
  rw [auditRec_two_users_two hε, ← sub_nonneg, h]
  positivity

/-- **At least two correct guesses.** For `ε > 0` the recursion is equal to the exact maximum if and only if `e^ε = 5`. -/
theorem auditRec_two_users_two_eq_iff {ε : ℝ} (hε : 0 < ε) :
    (Real.exp ε ^ 2 + 10 * Real.exp ε) / (Real.exp ε ^ 2 + 10 * Real.exp ε + 5) = auditRec ε 2 2 2 0 ↔
      Real.exp ε = 5 := by
  obtain ⟨c, hc, h⟩ := recTwoTwo_sub (Real.exp_pos ε)
  have h1 : Real.exp ε - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hε)).ne'
  rw [auditRec_two_users_two hε.le, eq_comm, ← sub_eq_zero, h]
  simp [hc.ne', h1, sub_eq_zero]

/-- At `e^ε = 5` and `v = 2` the recursion is `15/16`. -/
theorem auditRec_two_users_two_log_five : auditRec (Real.log 5) 2 2 2 0 = 15 / 16 := by
  rw [auditRec_two_users_two (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  norm_num [recTwoTwo]

/-! ### At least three correct guesses -/

/-- The value of the recursion for two users, two canaries each and `v = 3`, as a function of `E = e^ε`. -/
noncomputable def recTwoThree (E : ℝ) : ℝ :=
  E * (3 * E ^ 2 + 15 * E + 2) / ((3 + E) ^ 2 * (1 + 3 * E))

/-- **The closed form for `v = 3`.** For `E ≥ 1` the same threshold is always the best, so there is only one case. -/
theorem auditRec_two_users_three {ε : ℝ} (hε : 0 ≤ ε) : auditRec ε 2 3 2 0 = recTwoThree (Real.exp ε) := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize hE : Real.exp ε = E at h1 ⊢
  have hE1 : 0 ≤ E - 1 := by linarith
  have hE0 : 0 < E := by linarith
  have h5 : 0 ≤ 5 * E - 1 := by linarith
  have r0 : auditRec ε 2 3 1 0 = 0 := auditRec_one_zero ε le_rfl
  have r1 : auditRec ε 2 3 1 1 = E / (3 + E) := auditRec_one_need_two hE h1 1
  have r2 : auditRec ε 2 3 1 2 = 3 * E / (1 + 3 * E) := auditRec_one_need_one hE h1 2
  unfold recTwoThree
  refine thresholdMax_two_canaries hE ?_ ?_ ?_ (Or.inr ?_) <;> simp only [zero_add, r0, r1, r2]
  · have e : E * (3 * E ^ 2 + 15 * E + 2) / ((3 + E) ^ 2 * (1 + 3 * E)) -
        (2 * (E / (3 + E)) + 3 * E / (1 + 3 * E)) / 4 =
        E * (3 * E + 25) * (E - 1) / (4 * (3 + E) ^ 2 * (1 + 3 * E)) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) hE1) (by positivity))
  · have e : E * (3 * E ^ 2 + 15 * E + 2) / ((3 + E) ^ 2 * (1 + 3 * E)) -
        (2 * E * (E / (3 + E)) + E * (3 * E / (1 + 3 * E))) / (1 + 3 * E) =
        2 * E * ((5 * E - 1) * (E - 1)) / ((3 + E) ^ 2 * (1 + 3 * E) ^ 2) := by field_simp; ring
    exact sub_nonneg.1 (e ▸ div_nonneg (mul_nonneg (by positivity) (mul_nonneg h5 hE1)) (by positivity))
  · exact le_of_eq (by field_simp; ring)
  · field_simp; ring

/-- **At least three correct guesses.** For `ε > 0` the recursion is larger than the exact maximum. -/
theorem lt_auditRec_two_users_three {ε : ℝ} (hε : 0 < ε) :
    5 * Real.exp ε ^ 2 / (5 * Real.exp ε ^ 2 + 10 * Real.exp ε + 1) < auditRec ε 2 3 2 0 := by
  rw [auditRec_two_users_three hε.le]
  have h1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  generalize Real.exp ε = E at h1 ⊢
  have hE0 : 0 < E := by linarith
  have e : recTwoThree E - 5 * E ^ 2 / (5 * E ^ 2 + 10 * E + 1) =
      2 * E * (E + 1) * ((5 * E - 1) * (E - 1)) /
        ((3 + E) ^ 2 * (1 + 3 * E) * (5 * E ^ 2 + 10 * E + 1)) := by
    unfold recTwoThree
    field_simp
    ring
  exact sub_pos.1 (e ▸ div_pos (mul_pos (by positivity) (mul_pos (by linarith) (by linarith))) (by positivity))

/-! ### Three canaries for each user, at least five correct guesses, `e^ε = 2` -/

/-- `thresholdMax` for three canaries and `e^ε = 2`, as a maximum of four numbers. -/
private lemma thresholdMax_three_eq {h : ℕ → ℝ} {m : ℝ}
    (h0 : (h 0 + 3 * h 1 + 3 * h 2 + h 3) / 8 ≤ m) (h1 : (h 0 + 6 * h 1 + 6 * h 2 + 2 * h 3) / 15 ≤ m)
    (h2 : (h 0 + 3 * h 1 + 6 * h 2 + 2 * h 3) / 12 ≤ m) (h3 : (h 0 + 3 * h 1 + 3 * h 2 + 2 * h 3) / 9 ≤ m)
    (hm : m = (h 0 + 3 * h 1 + 6 * h 2 + 2 * h 3) / 12 ∨ m = (h 0 + 3 * h 1 + 3 * h 2 + 2 * h 3) / 9) :
    thresholdMax (Real.log 2) 3 h = m := by
  have hE : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have v0 : thresholdVal (Real.log 2) 3 h 0 = (h 0 + 3 * h 1 + 3 * h 2 + h 3) / 8 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v1 : thresholdVal (Real.log 2) 3 h 1 = (h 0 + 6 * h 1 + 6 * h 2 + 2 * h 3) / 15 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v2 : thresholdVal (Real.log 2) 3 h 2 = (h 0 + 3 * h 1 + 6 * h 2 + 2 * h 3) / 12 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v3 : thresholdVal (Real.log 2) 3 h 3 = (h 0 + 3 * h 1 + 3 * h 2 + 2 * h 3) / 9 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v4 : thresholdVal (Real.log 2) 3 h 4 = (h 0 + 3 * h 1 + 3 * h 2 + h 3) / 8 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) ?_
  · have ht : t < 5 := mem_range.1 ht
    interval_cases t
    · exact v0.trans_le h0
    · exact v1.trans_le h1
    · exact v2.trans_le h2
    · exact v3.trans_le h3
    · exact v4.trans_le h0
  · rcases hm with hm | hm
    · rw [hm, ← v2]
      exact thresholdVal_le_thresholdMax _ 3 h (by norm_num)
    · rw [hm, ← v3]
      exact thresholdVal_le_thresholdMax _ 3 h (by norm_num)

/-- Two users, three canaries each, `v = 5`, `e^ε = 2`: the recursion is `7 E² / (7 E² + 41 E + 16)` at `E = 2`, which is
`2/9`. -/
theorem auditRec_three_canaries_log_two :
    auditRec (Real.log 2) 3 5 2 0 = 7 * 4 / (7 * 4 + 82 + 16) := by
  have r0 : auditRec (Real.log 2) 3 5 1 0 = 0 := by
    refine thresholdMax_three_eq ?_ ?_ ?_ ?_ (Or.inl ?_) <;> norm_num [auditRec]
  have r1 : auditRec (Real.log 2) 3 5 1 1 = 0 := by
    refine thresholdMax_three_eq ?_ ?_ ?_ ?_ (Or.inl ?_) <;> norm_num [auditRec]
  have r2 : auditRec (Real.log 2) 3 5 1 2 = 2 / 9 := by
    refine thresholdMax_three_eq ?_ ?_ ?_ ?_ (Or.inr ?_) <;> norm_num [auditRec]
  have r3 : auditRec (Real.log 2) 3 5 1 3 = 2 / 3 := by
    refine thresholdMax_three_eq ?_ ?_ ?_ ?_ (Or.inl ?_) <;> norm_num [auditRec]
  refine thresholdMax_three_eq ?_ ?_ ?_ ?_ (Or.inl ?_) <;> simp only [zero_add, r0, r1, r2, r3] <;> norm_num

end DPLean
