import Mathlib

/-!
# Permute-and-flip against the exponential mechanism

McKenna and Sheldon, *Permute-and-Flip: A new mechanism for differentially private selection*, NeurIPS 2020 (arXiv 2010.12603),
show that the expected error of permute-and-flip is never larger than the expected error of the exponential mechanism on the same
scores. They ask if the ratio of the two errors can be larger than `2`. This file shows that it cannot.

`expMech_score_error_lt_two_mul`: let `ε > 0` and `Δ > 0`, and let the scores on a finite set be not all equal. Then the expected
score loss of the exponential mechanism is strictly less than `2` times the expected score loss of permute-and-flip. For equal
scores both losses are zero, and there is no ratio.

Notation: `p i = exp (-ε (q* - q i) / (2 Δ))`, where `q*` is the best score. So `0 < p i ≤ 1`, and `p i = 1` for a best item. The
exponential mechanism selects the item `i` of the set `S` with probability `p i / ∑ j ∈ S, p j`. Permute-and-flip takes the items
in a random order, accepts item `i` with probability `p i`, and stops at an accepted item. It returns this item.
-/

open Finset

namespace DPLean

variable {ι : Type*} [DecidableEq ι]

/-- The probability that permute-and-flip on the item set `S` returns `i`. The mechanism draws `j` uniformly from `S`. If `j` is
not accepted, the mechanism continues with `S \ {j}`. These weights are probabilities if `0 ≤ p i ≤ 1` on `S` and `p i = 1` for
some item of `S`. The weight is zero outside `S`. -/
noncomputable def permuteFlip (p : ι → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then (p i + ∑ j ∈ (S.erase i).attach, (1 - p j) * permuteFlip p (S.erase j) i) / #S else 0
termination_by #S
decreasing_by
  exact card_erase_lt_of_mem (mem_of_mem_erase j.2)

/-- The probability that the exponential mechanism on the item set `S` returns `i`. These weights are probabilities if
`0 ≤ p i ≤ 1` on `S` and `p i = 1` for some item of `S`. The weight is zero outside `S`. -/
noncomputable def expMech (p : ι → ℝ) (S : Finset ι) (i : ι) : ℝ := if i ∈ S then p i / ∑ j ∈ S, p j else 0

/-- The recursion without `attach`. -/
theorem permuteFlip_of_mem (p : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    permuteFlip p S i = (p i + ∑ j ∈ S.erase i, (1 - p j) * permuteFlip p (S.erase j) i) / #S := by
  rw [permuteFlip, ite_eq_left hi, sum_attach (S.erase i) fun j => (1 - p j) * permuteFlip p (S.erase j) i]

/-- The weights of permute-and-flip on `S` have the sum one, if some item of `S` has `p i = 1`. -/
theorem sum_permuteFlip {p : ι → ℝ} {S : Finset ι} (h1 : ∃ i ∈ S, p i = 1) : ∑ i ∈ S, permuteFlip p S i = 1 := by
  induction hm : #S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
  subst hm
  obtain ⟨a, ha, ha1⟩ := h1
  have hm0 : (#S : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨a, ha⟩).ne'
  rw [sum_congr rfl fun i hi => permuteFlip_of_mem p hi, ← sum_div, div_eq_iff hm0, one_mul, sum_add_distrib]
  -- exchange the first item `j` and the returned item `i`
  have hswap : ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - p j) * permuteFlip p (S.erase j) i =
      ∑ j ∈ S, ∑ i ∈ S.erase j, (1 - p j) * permuteFlip p (S.erase j) i := by
    refine sum_comm' fun i j => ?_
    simp only [mem_erase]
    tauto
  have hinner : ∀ j ∈ S, ∑ i ∈ S.erase j, (1 - p j) * permuteFlip p (S.erase j) i = 1 - p j := by
    intro j hj
    rw [← mul_sum]
    by_cases hj1 : p j = 1
    · rw [hj1, sub_self, zero_mul]
    · have haj : a ≠ j := fun h => hj1 (h ▸ ha1)
      rw [ih _ (card_erase_lt_of_mem hj) ⟨a, mem_erase.2 ⟨haj, ha⟩, ha1⟩ rfl, mul_one]
  rw [hswap, sum_congr rfl hinner, ← sum_add_distrib]
  simp

/-- **Lower bound for each item**: `p i / (1 + ∑_{j ≠ i} p j)`. -/
theorem le_permuteFlip {p : ι → ℝ} {S : Finset ι} (hp : ∀ i ∈ S, 0 < p i ∧ p i ≤ 1) {i : ι} (hi : i ∈ S) :
    p i / (1 + ∑ j ∈ S.erase i, p j) ≤ permuteFlip p S i := by
  induction hm : #S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
  subst hm
  set σ := ∑ j ∈ S.erase i, p j with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg fun j hj => (hp j (mem_of_mem_erase hj)).1.le
  have hm0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  have hpi := (hp i hi).1
  have hcard : (#(S.erase i) : ℝ) = #S - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩), Nat.cast_one]
  rw [permuteFlip_of_mem p hi, le_div_iff₀ hm0]
  -- each term of the recursion, with the induction hypothesis and the convexity bound
  have hterm : ∀ j ∈ S.erase i, p i * (1 - (σ + p j) / (1 + σ)) ≤ (1 - p j) * permuteFlip p (S.erase j) i := by
    intro j hj
    have hjS := mem_of_mem_erase hj
    have hji : j ≠ i := ne_of_mem_erase hj
    obtain ⟨hj0, hj1⟩ := hp j hjS
    have h := ih _ (card_erase_lt_of_mem hjS) (fun l hl => hp l (mem_of_mem_erase hl))
      (mem_erase.2 ⟨hji.symm, hi⟩) rfl
    have hs : ∑ l ∈ (S.erase j).erase i, p l = σ - p j := by
      rw [erase_right_comm, hσ, ← add_sum_erase _ _ hj]
      ring
    have hle : p j ≤ σ := single_le_sum (f := p) (fun l hl => (hp l (mem_of_mem_erase hl)).1.le) hj
    rw [hs] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
    have h1 : 0 < 1 + (σ - p j) := by linarith
    have h2 : 0 < 1 + σ := by linarith
    have h3 : 1 - (σ + p j) / (1 + σ) ≤ (1 - p j) / (1 + (σ - p j)) := by
      rw [sub_le_iff_le_add, div_add_div _ _ h1.ne' h2.ne', le_div_iff₀ (by positivity)]
      nlinarith
    calc p i * (1 - (σ + p j) / (1 + σ)) ≤ p i * ((1 - p j) / (1 + (σ - p j))) :=
          mul_le_mul_of_nonneg_left h3 hpi.le
      _ = _ := by ring
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, ← hσ] at hsum
  simp only [sum_const, nsmul_eq_mul, mul_one, hcard] at hsum
  refine le_trans (le_of_eq ?_) (add_le_add_right hsum (p i))
  have h2 : (1 : ℝ) + σ ≠ 0 := by linarith
  field_simp
  ring

/-- For each item of `S`, the ratio of the probabilities is at most `2 / (1 + p i)`. For a best item this bound is `1`. -/
theorem expMech_le {p : ι → ℝ} {S : Finset ι} (hp : ∀ i ∈ S, 0 < p i ∧ p i ≤ 1) (h1 : ∃ i ∈ S, p i = 1) {i : ι} (hi : i ∈ S) :
    expMech p S i ≤ 2 / (1 + p i) * permuteFlip p S i := by
  rcases (hp i hi).2.eq_or_lt with h | hlt
  · -- a best item: the lower bound for permute-and-flip is the weight of the exponential mechanism
    rw [expMech, ite_eq_left hi, ← add_sum_erase _ _ hi]
    have hb := le_permuteFlip hp hi
    rw [h] at hb ⊢
    norm_num at hb ⊢
    exact hb
  obtain ⟨a, ha, ha1⟩ := h1
  have hpi := (hp i hi).1
  have hai : a ≠ i := fun h => hlt.ne (h ▸ ha1)
  have hσ : 1 ≤ ∑ j ∈ S.erase i, p j := by
    rw [← ha1]
    exact single_le_sum (f := p) (fun l hl => (hp l (mem_of_mem_erase hl)).1.le) (mem_erase.2 ⟨hai, ha⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_permuteFlip hp hi) (by positivity))
  rw [expMech, ite_eq_left hi, ← add_sum_erase _ _ hi]
  set σ := ∑ j ∈ S.erase i, p j
  rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
  have h : 0 ≤ p i * ((1 - p i) * (σ - 1)) :=
    mul_nonneg hpi.le (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **The ratio of the expected errors is always less than `2`.** `loss i` is any nonnegative loss that is positive for some item,
for example `q* - q i`. The loss of a best item can also be positive. -/
theorem expMech_error_lt_two_mul {p loss : ι → ℝ} {S : Finset ι} (hp : ∀ i ∈ S, 0 < p i ∧ p i ≤ 1) (h1 : ∃ i ∈ S, p i = 1)
    (hl : ∀ i ∈ S, 0 ≤ loss i) (hpos : ∃ i ∈ S, 0 < loss i) :
    ∑ i ∈ S, expMech p S i * loss i < 2 * ∑ i ∈ S, permuteFlip p S i * loss i := by
  have hpos' : ∀ i ∈ S, 0 < permuteFlip p S i := fun i hi =>
    lt_of_lt_of_le (div_pos (hp i hi).1 (by
      have : 0 ≤ ∑ j ∈ S.erase i, p j := sum_nonneg fun j hj => (hp j (mem_of_mem_erase hj)).1.le
      linarith)) (le_permuteFlip hp hi)
  -- the strict inequality for each item
  have hlt : ∀ i ∈ S, expMech p S i < 2 * permuteFlip p S i := by
    intro i hi
    refine (expMech_le hp h1 hi).trans_lt (mul_lt_mul_of_pos_right ?_ (hpos' i hi))
    have := (hp i hi).1
    exact div_lt_self two_pos (by linarith)
  rw [mul_sum]
  refine sum_lt_sum (fun i hi => ?_) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlt i hi).le (hl i hi)
  · obtain ⟨i, hi, h⟩ := hpos
    refine ⟨i, hi, ?_⟩
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (hlt i hi) h

/-- The statement in terms of scores, the privacy parameter `ε > 0` and the sensitivity `Δ > 0`. The best score is `qmax`, and
some item has a different score. -/
theorem expMech_score_error_lt_two_mul {q : ι → ℝ} {S : Finset ι} {ε Δ qmax : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (hmax : ∀ i ∈ S, q i ≤ qmax) (hatt : ∃ i ∈ S, q i = qmax) (hne : ∃ i ∈ S, q i ≠ qmax) :
    ∑ i ∈ S, expMech (fun i => Real.exp (-(ε * (qmax - q i)) / (2 * Δ))) S i * (qmax - q i) <
      2 * ∑ i ∈ S, permuteFlip (fun i => Real.exp (-(ε * (qmax - q i)) / (2 * Δ))) S i * (qmax - q i) := by
  have h2 : (0 : ℝ) < 2 * Δ := by positivity
  refine expMech_error_lt_two_mul (p := fun i => Real.exp (-(ε * (qmax - q i)) / (2 * Δ)))
    (loss := fun i => qmax - q i) (fun i hi => ⟨Real.exp_pos _, ?_⟩) ?_ (fun i hi => sub_nonneg.2 (hmax i hi))
    ?_
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg hε.le (sub_nonneg.2 (hmax i hi)))) h2.le
  · obtain ⟨i, hi, h⟩ := hatt
    exact ⟨i, hi, by simp [h]⟩
  · obtain ⟨i, hi, h⟩ := hne
    exact ⟨i, hi, sub_pos.2 ((hmax i hi).lt_of_ne h)⟩

/-- **The constant `2` is the best one**: with two items, each smaller constant is wrong for some `p`. In the proof `p` has the
values `1` and `x` with `0 < x < 1`, and the ratio is `2 / (1 + x)`. The scores `0` and `2 Δ log x / ε` give these values. -/
theorem two_sharp {c : ℝ} (hc : c < 2) :
    ∃ p : Bool → ℝ, (∀ i, 0 < p i ∧ p i ≤ 1) ∧ p true = 1 ∧ p false < 1 ∧
      c * permuteFlip p univ false < expMech p univ false := by
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ c * (1 + x) < 2 := by
    refine ⟨min (1 / 2) ((2 - c) / 4), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h0 : 0 < min (1 / 2) ((2 - c) / 4) := lt_min (by norm_num) (by linarith)
    have h1 := min_le_right (1 / 2) ((2 - c) / 4)
    rcases le_total c 0 with h | h <;> nlinarith
  refine ⟨fun i => if i then 1 else x, fun i => ?_, by simp, by simpa using hx1, ?_⟩
  · cases i
    · simpa using ⟨hx0, hx1.le⟩
    · simp
  · have he : (univ : Finset Bool).erase false = {true} := by decide
    rw [permuteFlip_of_mem _ (mem_univ _), expMech, ite_eq_left (mem_univ false), he]
    simp only [sum_singleton, Fintype.sum_bool, card_univ, Fintype.card_bool]
    norm_num
    rw [lt_div_iff₀ (by linarith)]
    nlinarith

end DPLean
