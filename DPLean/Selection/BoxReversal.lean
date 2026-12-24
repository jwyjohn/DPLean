import DPLean.Selection.BoxPermuteFlip

/-!
# Softmax sampling against permute-and-flip at equal exact privacy parameters

McKenna and Sheldon (arXiv 2010.12603, Theorem 2) prove that the expected error of permute-and-flip is never larger than that of the
exponential mechanism (softmax sampling) **at the same temperature**. Then the two mechanisms have the same usual privacy bound.
On clipped scores, for `V ≥ 2` items and `0 < b ≤ a`, the two exact privacy parameters at a common temperature are different
(`boxEps_lt_pfEps`). This file compares the mechanisms at the same
**exact** parameter, for the case where one input can change each score by the full clip range (`b = a`).

The score vector gives the item `i₀` the score `0` and each other item the largest score. The expected loss of a mechanism on this
vector is the clip range times the probability of `i₀`.

* `exists_boxEps_eq`, `exists_pfEps_eq`: for `V ≥ 2` and each `ε > 0` there is a temperature for each mechanism with the exact
  parameter `ε`.
* `softmax_lt_pfLaw_of_eps_eq`: for `V ≥ 3` items and equal exact parameters, softmax sampling returns the bad item `i₀` with a
  strictly smaller probability than permute-and-flip. For `V = 2` the two probabilities on this score vector are equal
  (`softmax_eq_pfLaw_of_eps_eq`).

This is one score vector. It shows that permute-and-flip does not dominate softmax sampling at equal exact parameters. It does not
show that softmax sampling is better on all score vectors, and it does not contradict the theorem of McKenna and Sheldon.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas

With `V = m + 2` and `y = 1 - e^(-B)`, the budget of permute-and-flip is `e^ε = G(y)`, where `G(y) = (∑_{k < V} y^k) / (1 - y)` is
strictly increasing on `[0, 1)`. With `X = e^A` and `z = 1 - V p`, where `p` is the softmax probability of the bad item, the
comparison of the two probabilities is the comparison of `y` and `z`. -/

/-- The function `G` that gives the budget of permute-and-flip. -/
private noncomputable def revG (m : ℕ) (y : ℝ) : ℝ := (∑ k ∈ range (m + 2), y ^ k) / (1 - y)

private theorem revG_lt {m : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) (hz : z < 1) : revG m y < revG m z := by
  have h1 : ∑ k ∈ range (m + 2), y ^ k ≤ ∑ k ∈ range (m + 2), z ^ k :=
    sum_le_sum fun k _ => pow_le_pow_left₀ hy hyz.le k
  have h2 : 0 < ∑ k ∈ range (m + 2), z ^ k :=
    sum_pos (fun k _ => pow_pos (hy.trans_lt hyz) k) ⟨0, by simp⟩
  unfold revG
  calc _ ≤ (∑ k ∈ range (m + 2), z ^ k) / (1 - y) := div_le_div_of_nonneg_right h1 (by linarith)
    _ < _ := div_lt_div_of_pos_left h2 (by linarith) (by linarith)

private theorem exp_pfEps {m : ℕ} {B : ℝ} (hB : 0 < B) :
    Real.exp (pfEps (m + 2) B B) = revG m (1 - Real.exp (-B)) := by
  have hr0 := Real.exp_pos (-B)
  have hr1 : Real.exp (-B) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpow : (1 - Real.exp (-B)) ^ (m + 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hE : Real.exp (2 * B) = 1 / Real.exp (-B) ^ 2 := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hg := mul_neg_geom_sum (1 - Real.exp (-B)) (m + 2)
  rw [pfEps, ite_eq_right (by linarith), show B - 2 * B = -B by ring, Real.exp_add, Real.exp_log (by linarith), hE, revG, ← hg]
  field_simp
  ring

private theorem exp_boxEps (m : ℕ) (A : ℝ) : Real.exp (boxEps (m + 2) A A) =
    (1 + ((m : ℝ) + 1) * Real.exp A) / (1 + ((m : ℝ) + 1) / Real.exp A) := by
  have h := Real.exp_pos A
  have hc : ((m + 2 : ℕ) : ℝ) - 1 = m + 1 := by
    push_cast
    ring
  rw [boxEps, hc, show A - 2 * A = -A by ring, Real.exp_neg, ← div_eq_mul_inv, Real.exp_log (by positivity)]

/-- The value of `G` at `z`, minus the budget of softmax sampling, has the sign of `∑_{k < m} z^(k+2) - m z^(m+2)`. -/
private theorem revG_sub {m : ℕ} {X z : ℝ} (hX : 1 < X) (hz : z = ((m : ℝ) + 1) * (X - 1) / (1 + ((m : ℝ) + 1) * X)) :
    revG m z - (1 + ((m : ℝ) + 1) * X) / (1 + ((m : ℝ) + 1) / X) =
      (1 + ((m : ℝ) + 1) * X) ^ 2 / (((m : ℝ) + 1) * (m + 2) * (X + (m + 1))) *
        (∑ k ∈ range m, z ^ (k + 2) - m * z ^ (m + 2)) := by
  have hX0 : 0 < X := by linarith
  have hD : 0 < 1 + ((m : ℝ) + 1) * X := by positivity
  have hzD : z * (1 + ((m : ℝ) + 1) * X) = (m + 1) * (X - 1) := by rw [hz, div_mul_cancel₀ _ hD.ne']
  have h1z : 1 - z = ((m : ℝ) + 2) / (1 + ((m : ℝ) + 1) * X) := by
    rw [eq_div_iff hD.ne']
    linarith
  have hS : ∑ k ∈ range (m + 2), z ^ k = ∑ k ∈ range m, z ^ (k + 2) + z + 1 := by
    rw [sum_range_succ', sum_range_succ']
    simp
  have hg := geom_sum_mul_neg z (m + 2)
  rw [revG, h1z]
  set S := ∑ k ∈ range (m + 2), z ^ k
  have hT : ∑ k ∈ range m, z ^ (k + 2) - m * z ^ (m + 2) = S * (1 + m * (1 - z)) - z - 1 - m := by
    linear_combination -hS - (m : ℝ) * hg
  rw [hT]
  have hkey : (1 + ((m : ℝ) + 1) * X) * (S * (1 + m * (1 - z)) - z - 1 - m) =
      (m + 1) * (S * (X + (m + 1)) - (m + 2) * X) := by
    linear_combination (-(S * m) - 1) * hzD
  have h3 : 1 + ((m : ℝ) + 1) / X = (X + (m + 1)) / X := by
    field_simp
  rw [h3, pow_two, mul_div_right_comm, mul_assoc, hkey]
  field_simp

/-- The softmax probability of the bad item and the point `z`. -/
private theorem softmax_point {m : ℕ} {X z : ℝ} (hX : 1 < X)
    (hz : z = ((m : ℝ) + 1) * (X - 1) / (1 + ((m : ℝ) + 1) * X)) :
    0 < z ∧ z < 1 ∧ 1 / (1 + ((m : ℝ) + 1) * X) = (1 - z) / (m + 2) := by
  have hX0 : 0 < X := by linarith
  have hD : 0 < 1 + ((m : ℝ) + 1) * X := by positivity
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    exact div_pos (mul_pos (by linarith) (by linarith)) hD
  · rw [hz, div_lt_one hD]
    linarith
  · rw [hz]
    field_simp
    ring

/-- The probability of the bad item under softmax sampling. `A` is the clip range divided by the temperature. -/
theorem softmax_bad (i₀ : ι) (A : ℝ) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ = 1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp A) := by
  have h : ∑ j, Real.exp (if j = i₀ then 0 else A) = 1 + ((Fintype.card ι : ℝ) - 1) * Real.exp A := by
    rw [← add_sum_erase _ _ (mem_univ i₀), sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]]
    rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩)]
    simp
  simp only [softmax, h]
  simp

/-- The probability of the bad item under permute-and-flip. -/
theorem pfLaw_bad (hV : 2 ≤ Fintype.card ι) (i₀ : ι) {B : ℝ} (hB : 0 ≤ B) :
    pfLaw (fun i => if i = i₀ then 0 else B) i₀ = Real.exp (-B) / Fintype.card ι := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hV
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  -- the largest score is `B`
  have hsup : ⨆ j, (if j = i₀ then 0 else B) = B := by
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · split_ifs <;> linarith
    · have := le_ciSup (f := fun j => if j = i₀ then 0 else B) (Set.finite_range _).bddAbove i₁
      simpa [hi₁] using this
  -- all other items are accepted with probability one, so only the first draw counts
  rw [pfLaw, permuteFlip_of_mem _ (mem_univ i₀), sum_eq_zero, card_univ]
  · simp [pfAccept, hsup]
  · intro j hj
    simp [pfAccept, hsup, ne_of_mem_erase hj]

/-- Each positive value is the exact parameter of softmax sampling for one temperature. -/
theorem exists_boxEps_eq {V : ℕ} (hV : 2 ≤ V) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ boxEps V A A = ε := by
  have hV1 : (0 : ℝ) ≤ (V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have hpos : ∀ x : ℝ, 0 < 1 + ((V : ℝ) - 1) * Real.exp x := fun x => by positivity
  have hcont : Continuous fun A : ℝ => boxEps V A A := by
    unfold boxEps
    refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) fun A => (hpos _).ne') fun A => ?_
    exact (div_pos (hpos _) (hpos _)).ne'
  have h0 : boxEps V 0 0 = 0 := by
    simp only [boxEps, mul_zero, sub_zero, div_self (hpos 0).ne', Real.log_one]
  obtain ⟨A, hA, hAε⟩ := intermediate_value_Icc hε.le hcont.continuousOn
    (show ε ∈ Set.Icc (boxEps V 0 0) (boxEps V ε ε) from ⟨h0.le.trans hε.le, le_boxEps hV hε.le le_rfl⟩)
  refine ⟨A, hA.1.lt_of_ne ?_, hAε⟩
  rintro rfl
  exact hε.ne (h0.symm.trans hAε)

/-- Each positive value is the exact parameter of permute-and-flip for one temperature. -/
theorem exists_pfEps_eq {V : ℕ} (hV : 2 ≤ V) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 < B ∧ pfEps V B B = ε := by
  -- for `B ≥ 0` the argument of the logarithm is at least `e^(-B)`
  have harg : ∀ B : ℝ, 0 ≤ B → Real.exp (-B) ≤ 1 - (1 - Real.exp (-B)) ^ V := fun B hB => by
    have h1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := pow_le_of_le_one (a := 1 - Real.exp (-B)) (by linarith) (by linarith [Real.exp_pos (-B)])
      (show V ≠ 0 by omega)
    linarith
  set h : ℝ → ℝ := fun B => 2 * B + Real.log (1 - (1 - Real.exp (-B)) ^ V) with hh
  have hcont : ContinuousOn h (Set.Icc 0 ε) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.log (by fun_prop) fun B hB => ?_)
    exact ((Real.exp_pos _).trans_le (harg B hB.1)).ne'
  have h0 : h 0 = 0 := by
    simp [hh, show V ≠ 0 by omega]
  have h1 : ε ≤ h ε := by
    have := Real.log_le_log (Real.exp_pos _) (harg ε hε.le)
    rw [Real.log_exp] at this
    simp only [hh]
    linarith
  obtain ⟨B, hB, hBε⟩ := intermediate_value_Icc hε.le hcont (show ε ∈ Set.Icc (h 0) (h ε) from ⟨h0.le.trans hε.le, h1⟩)
  have hB0 : 0 < B := by
    refine hB.1.lt_of_ne ?_
    rintro rfl
    exact hε.ne (h0.symm.trans hBε)
  refine ⟨B, hB0, ?_⟩
  rw [pfEps, ite_eq_right (by linarith), show B - 2 * B = -B by ring]
  exact hBε

/-- **The reversal.** With at least three items and equal exact privacy parameters, softmax sampling returns the bad item with a
strictly smaller probability than permute-and-flip. -/
theorem softmax_lt_pfLaw_of_eps_eq (hV : 3 ≤ Fintype.card ι) (i₀ : ι) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : boxEps (Fintype.card ι) A A = pfEps (Fintype.card ι) B B) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ < pfLaw (fun i => if i = i₀ then 0 else B) i₀ := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  rw [softmax_bad, pfLaw_bad (by omega) i₀ hB.le]
  have hX : 1 < Real.exp A := Real.one_lt_exp_iff.2 hA
  obtain ⟨z, hz⟩ : ∃ z, z = ((m : ℝ) + 1) * (Real.exp A - 1) / (1 + ((m : ℝ) + 1) * Real.exp A) := ⟨_, rfl⟩
  obtain ⟨hz0, hz1, hp⟩ := softmax_point hX hz
  have hG := revG_sub hX hz
  rw [hm] at h
  rw [← exp_boxEps, h, exp_pfEps hB] at hG
  have hy0 : 0 < 1 - Real.exp (-B) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hy1 : 1 - Real.exp (-B) < 1 := by linarith [Real.exp_pos (-B)]
  have hc : ((m + 2 : ℕ) : ℝ) = m + 2 := by push_cast; rfl
  rw [hm, hc, show (m : ℝ) + 2 - 1 = m + 1 by ring, hp]
  -- each of the `m ≥ 1` powers `z^(k+2)`, `k < m`, is larger than `z^(m+2)`
  have hsum : (m : ℝ) * z ^ (m + 2) < ∑ k ∈ range m, z ^ (k + 2) := by
    have := sum_lt_sum_of_nonempty (s := range m) (f := fun _ => z ^ (m + 2)) (g := fun k => z ^ (k + 2))
      ⟨0, mem_range.2 (by omega)⟩ fun k hk => pow_lt_pow_right_of_lt_one₀ hz0 hz1 (by have := mem_range.1 hk; omega)
    simpa using this
  have hpos : revG m (1 - Real.exp (-B)) < revG m z := by
    rw [← sub_pos, hG]
    exact mul_pos (by positivity) (sub_pos.2 hsum)
  have hyz : 1 - Real.exp (-B) < z := by
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with he | hl
    · exact hpos.ne (by rw [he])
    · exact (revG_lt hz0.le hl hy1).not_gt hpos
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- With two items the two probabilities are equal. -/
theorem softmax_eq_pfLaw_of_eps_eq (hV : Fintype.card ι = 2) (i₀ : ι) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : boxEps (Fintype.card ι) A A = pfEps (Fintype.card ι) B B) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ = pfLaw (fun i => if i = i₀ then 0 else B) i₀ := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  rw [softmax_bad, pfLaw_bad (by omega) i₀ hB.le]
  have hX : 1 < Real.exp A := Real.one_lt_exp_iff.2 hA
  obtain ⟨z, hz⟩ : ∃ z, z = ((m : ℝ) + 1) * (Real.exp A - 1) / (1 + ((m : ℝ) + 1) * Real.exp A) := ⟨_, rfl⟩
  obtain ⟨hz0, hz1, hp⟩ := softmax_point hX hz
  have hG := revG_sub hX hz
  rw [hm] at h
  rw [← exp_boxEps, h, exp_pfEps hB] at hG
  have hy0 : 0 < 1 - Real.exp (-B) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hy1 : 1 - Real.exp (-B) < 1 := by linarith [Real.exp_pos (-B)]
  have hc : ((m + 2 : ℕ) : ℝ) = m + 2 := by push_cast; rfl
  rw [hm, hc, show (m : ℝ) + 2 - 1 = m + 1 by ring, hp]
  obtain rfl : m = 0 := by omega
  have heq : revG 0 z = revG 0 (1 - Real.exp (-B)) := by
    rw [← sub_eq_zero, hG]
    simp
  have hyz : z = 1 - Real.exp (-B) := by
    rcases lt_trichotomy z (1 - Real.exp (-B)) with hl | he | hl
    · exact absurd heq (revG_lt hz0.le hl hy1).ne
    · exact he
    · exact absurd heq (revG_lt hy0.le hl hz1).ne'
  rw [hyz, sub_sub_cancel]

end DPLean
