import DPLean.Selection.PermuteFlip

/-!
# Softmax sampling from clipped scores: the exact privacy parameter

A decoder selects one item from a fixed finite nonempty set of `V` candidates. Each item `i` has a score. The scores are clipped to
the interval `[0, R]`, and two neighbouring inputs change each score by at most `D`, `0 ≤ D ≤ R`. The temperature is `τ > 0`. The decoder samples the item `i` with a probability in proportion to
`exp (score i / τ)` (softmax sampling with the temperature `τ`; this is the exponential mechanism). Write `s i = score i / τ`,
`a = R / τ` and `b = D / τ`. `BoxAdj a b s s'` says that `s` and `s'` are two such neighbouring score vectors.

The usual bound for the pure differential privacy parameter is `2 b`. It does not use the clip range.

* `softmax_box_iff`: the smallest parameter `ε` that is correct for all neighbouring pairs in the box is
  `boxEps V a b = log ((1 + (V - 1) e^a) / (1 + (V - 1) e^(a - 2 b)))`. The value is attained (`softmax_attains`).
* `le_boxEps`: `b ≤ boxEps V a b` for `V ≥ 2` and `0 ≤ b ≤ a`. `boxEps_lt_two_mul`: `boxEps V a b < 2 b` for `V ≥ 1` and `b > 0`.
* `prod_softmax_le`: for each fixed sequence of `T` output tokens, and score vectors that are neighbours at each step, the ratio of
  the two probabilities of the sequence is at most `exp (T * boxEps V a b)`. The scores of each step are free inputs, so they can
  depend on the earlier tokens.
* `prod_softmax_attains`: there are score arrays, chosen by the theorem, for which the constant sequence of one item attains this
  value. The two theorems do not build the joint law of the `T` tokens, and they do not say that each fixed decoder attains the
  value.

Earlier work. For `b = a` the value `boxEps V a a` is an upper bound in Weggenmann and Kerschbaum (arXiv 1805.00904, Theorem 3.4),
who also discuss when it is attained. The formula for `b < a` uses the same argument with the two constraints together. So we do
not claim the softmax formula as a new idea; the file is the base for the comparison with permute-and-flip.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Softmax sampling: the probability of the item `i` for the scaled scores `s`. -/
noncomputable def softmax (s : ι → ℝ) (i : ι) : ℝ := Real.exp (s i) / ∑ j, Real.exp (s j)

/-- Softmax sampling is the exponential mechanism of `DPLean.Selection.PermuteFlip` with the weights `exp (s j)`. -/
theorem softmax_eq_expMech (s : ι → ℝ) (i : ι) : softmax s i = expMech (fun j => Real.exp (s j)) univ i := by
  simp [softmax, expMech]

omit [DecidableEq ι] in
theorem softmax_pos (s : ι → ℝ) (i : ι) : 0 < softmax s i := by
  have : Nonempty ι := ⟨i⟩
  exact div_pos (Real.exp_pos _) (sum_pos (fun j _ => Real.exp_pos _) univ_nonempty)

omit [DecidableEq ι] in
theorem sum_softmax [Nonempty ι] (s : ι → ℝ) : ∑ i, softmax s i = 1 := by
  have h : 0 < ∑ j, Real.exp (s j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  simp only [softmax]
  rw [← sum_div, div_self h.ne']

omit [DecidableEq ι] in
/-- A common shift of all scores does not change the law. -/
theorem softmax_add_const (s : ι → ℝ) (c : ℝ) (i : ι) : softmax (fun j => s j + c) i = softmax s i := by
  simp only [softmax, Real.exp_add]
  rw [← sum_mul, mul_div_mul_right _ _ (Real.exp_pos c).ne']

/-- Two neighbouring vectors of scaled scores: all scores are in `[0, a]`, and each score changes by at most `b`. -/
def BoxAdj (a b : ℝ) (s s' : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ a) ∧ (∀ i, 0 ≤ s' i ∧ s' i ≤ a) ∧ ∀ i, |s i - s' i| ≤ b

omit [Fintype ι] [DecidableEq ι] in
theorem BoxAdj.symm {a b : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') : BoxAdj a b s' s := by
  exact ⟨h.2.1, h.1, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩

/-- The exact pure differential privacy parameter of softmax sampling in the box. -/
noncomputable def boxEps (V : ℕ) (a b : ℝ) : ℝ :=
  Real.log ((1 + ((V : ℝ) - 1) * Real.exp a) / (1 + ((V : ℝ) - 1) * Real.exp (a - 2 * b)))

/-- The largest odds against one item in the box are nonnegative. -/
private theorem boxOdds_nonneg {V : ℕ} (hV : 1 ≤ V) (x : ℝ) : 0 ≤ ((V : ℝ) - 1) * Real.exp x :=
  mul_nonneg (sub_nonneg.2 (by exact_mod_cast hV)) (Real.exp_pos x).le

private theorem exp_boxEps {V : ℕ} (hV : 1 ≤ V) (a b : ℝ) :
    Real.exp (boxEps V a b) = (1 + ((V : ℝ) - 1) * Real.exp a) / (1 + ((V : ℝ) - 1) * Real.exp (a - 2 * b)) := by
  have h1 := boxOdds_nonneg hV a
  have h2 := boxOdds_nonneg hV (a - 2 * b)
  exact Real.exp_log (by positivity)

/-- The softmax probability of `i` in terms of the odds against `i`. -/
private theorem softmax_eq_inv (s : ι → ℝ) (i : ι) :
    softmax s i = (1 + ∑ j ∈ univ.erase i, Real.exp (s j - s i))⁻¹ := by
  have hi := (Real.exp_pos (s i)).ne'
  simp only [Real.exp_sub]
  rw [softmax, ← add_sum_erase _ _ (mem_univ i), ← sum_div, one_add_div hi, inv_div]

private theorem sum_erase_const (i : ι) (c : ℝ) : ∑ _j ∈ univ.erase i, c = ((Fintype.card ι : ℝ) - 1) * c := by
  have hV : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub hV, Nat.cast_one]

/-- A second form: the usual bound `2 b` minus a positive correction. -/
theorem boxEps_eq {V : ℕ} (hV : 1 ≤ V) (a b : ℝ) :
    boxEps V a b = 2 * b - Real.log (1 + (Real.exp (2 * b) - 1) / (1 + ((V : ℝ) - 1) * Real.exp a)) := by
  have hA := boxOdds_nonneg hV a
  have he := Real.exp_pos (2 * b)
  have h1 : 0 < 1 + (Real.exp (2 * b) - 1) / (1 + ((V : ℝ) - 1) * Real.exp a) := by
    rw [one_add_div (by positivity)]
    apply div_pos <;> linarith
  rw [boxEps, Real.exp_sub]
  nth_rw 2 [← Real.log_exp (2 * b)]
  rw [← Real.log_div he.ne' h1.ne']
  congr 1
  rw [one_add_div (by positivity)]
  have h2 : 1 + ((V : ℝ) - 1) * Real.exp a + (Real.exp (2 * b) - 1) ≠ 0 := by linarith
  have h3 : 1 + ((V : ℝ) - 1) * (Real.exp a / Real.exp (2 * b)) ≠ 0 := by
    rw [← mul_div_assoc]; positivity
  field_simp
  ring

theorem boxEps_nonneg {V : ℕ} (hV : 1 ≤ V) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ boxEps V a b := by
  have hA := boxOdds_nonneg hV (a - 2 * b)
  have hV' : (0 : ℝ) ≤ (V : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hV)
  refine Real.log_nonneg ((one_le_div (by linarith)).2 ?_)
  have : Real.exp (a - 2 * b) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith)
  gcongr

/-- The exact parameter is smaller than the usual bound `2 b`. -/
theorem boxEps_lt_two_mul {V : ℕ} (hV : 1 ≤ V) (a : ℝ) {b : ℝ} (hb : 0 < b) : boxEps V a b < 2 * b := by
  have hA := boxOdds_nonneg hV a
  rw [boxEps_eq hV]
  have h1 : 0 < Real.exp (2 * b) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  have h2 : 0 < (Real.exp (2 * b) - 1) / (1 + ((V : ℝ) - 1) * Real.exp a) := by positivity
  linarith [Real.log_pos (show 1 < 1 + (Real.exp (2 * b) - 1) / (1 + ((V : ℝ) - 1) * Real.exp a) by linarith)]

/-- The exact parameter is at least `b`. -/
theorem le_boxEps {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : b ≤ boxEps V a b := by
  have hV1 : 1 ≤ V := by omega
  have hV' : (1 : ℝ) ≤ (V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have hA := boxOdds_nonneg hV1 (a - 2 * b)
  rw [← Real.exp_le_exp, exp_boxEps hV1, le_div_iff₀ (by linarith)]
  -- with `B = (V - 1) e^(a - b) ≥ 1` the claim is `(e^b - 1) (B - 1) ≥ 0`
  have e1 : Real.exp b * Real.exp (a - 2 * b) = Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb1 : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hab : 1 ≤ Real.exp (a - b) := Real.one_le_exp (by linarith)
  have hB : 1 ≤ ((V : ℝ) - 1) * Real.exp (a - b) := one_le_mul_of_one_le_of_one_le hV' hab
  have key := mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hB)
  calc Real.exp b * (1 + ((V : ℝ) - 1) * Real.exp (a - 2 * b))
      = Real.exp b + ((V : ℝ) - 1) * (Real.exp b * Real.exp (a - 2 * b)) := by ring
    _ = Real.exp b + ((V : ℝ) - 1) * Real.exp (a - b) := by rw [e1]
    _ ≤ 1 + ((V : ℝ) - 1) * (Real.exp b * Real.exp (a - b)) := by linarith
    _ = 1 + ((V : ℝ) - 1) * Real.exp a := by rw [← e2]

/-- **The upper bound.** For two neighbouring score vectors in the box, the probability of each item changes by a factor of at most
`exp (boxEps V a b)`. -/
theorem softmax_le_of_boxAdj {a b : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') (i : ι) :
    softmax s i ≤ Real.exp (boxEps (Fintype.card ι) a b) * softmax s' i := by
  have hV : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 i)
  rw [exp_boxEps hV, softmax_eq_inv s, softmax_eq_inv s']
  have hA' := boxOdds_nonneg hV (a - 2 * b)
  have hA := boxOdds_nonneg hV a
  have hc : Real.exp (a - 2 * b) = Real.exp (-(2 * b)) * Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have hc1 : Real.exp (-(2 * b)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the odds against `i` for `s'` are at most `(V - 1) e^a`
  have hx : ∑ j ∈ univ.erase i, Real.exp (s' j - s' i) ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp a := by
    rw [← sum_erase_const i]
    refine sum_le_sum fun j _ => Real.exp_le_exp.2 ?_
    linarith [(h.2.1 j).2, (h.2.1 i).1]
  -- the odds change by a factor of at least `e^(-2b)`
  have hxt : Real.exp (-(2 * b)) * ∑ j ∈ univ.erase i, Real.exp (s' j - s' i) ≤
      ∑ j ∈ univ.erase i, Real.exp (s j - s i) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.1 (h.2.2 j)).1, (abs_le.1 (h.2.2 i)).2]
  have hx0 : 0 ≤ ∑ j ∈ univ.erase i, Real.exp (s' j - s' i) := sum_nonneg fun j _ => (Real.exp_pos _).le
  have hxt0 : 0 ≤ ∑ j ∈ univ.erase i, Real.exp (s j - s i) := sum_nonneg fun j _ => (Real.exp_pos _).le
  rw [hc] at hA' ⊢
  set x := ∑ j ∈ univ.erase i, Real.exp (s' j - s' i)
  set y := ∑ j ∈ univ.erase i, Real.exp (s j - s i)
  set c := Real.exp (-(2 * b))
  set v := (Fintype.card ι : ℝ) - 1
  set e := Real.exp a
  rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (by linarith) (by positivity)]
  have k1 : 0 ≤ (v * e - x) * (1 - c) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (1 + v * e) * (y - c * x) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The same bound for each set of items. -/
theorem sum_softmax_le_of_boxAdj {a b : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') (S : Finset ι) :
    ∑ i ∈ S, softmax s i ≤ Real.exp (boxEps (Fintype.card ι) a b) * ∑ i ∈ S, softmax s' i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => softmax_le_of_boxAdj h i

/-- **The bound is attained.** One vector gives the item `i₀` the score `0` and all other items the score `a`. The other vector
gives `i₀` the score `b` and all other items the score `a - b`. -/
theorem softmax_attains {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (i₀ : ι) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ softmax s i₀ = Real.exp (boxEps (Fintype.card ι) a b) * softmax s' i₀ := by
  have hV : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  refine ⟨fun j => if j = i₀ then b else a - b, fun j => if j = i₀ then 0 else a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> constructor <;> linarith
  · intro i
    dsimp only
    split_ifs <;> constructor <;> linarith
  · intro i
    dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hA := boxOdds_nonneg hV a
    rw [exp_boxEps hV, softmax_eq_inv, softmax_eq_inv]
    have h1 : ∑ j ∈ univ.erase i₀, Real.exp ((if j = i₀ then b else a - b) - if i₀ = i₀ then b else a - b) =
        ((Fintype.card ι : ℝ) - 1) * Real.exp (a - 2 * b) := by
      rw [← sum_erase_const i₀]
      refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (ne_of_mem_erase hj), ite_eq_left rfl]
      congr 1; ring
    have h2 : ∑ j ∈ univ.erase i₀, Real.exp ((if j = i₀ then 0 else a) - if i₀ = i₀ then 0 else a) =
        ((Fintype.card ι : ℝ) - 1) * Real.exp a := by
      rw [← sum_erase_const i₀]
      refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (ne_of_mem_erase hj), ite_eq_left rfl, sub_zero]
    rw [h1, h2, div_mul_eq_mul_div, mul_inv_cancel₀ (by linarith), one_div]

/-- **The exact pure differential privacy parameter of softmax sampling from clipped scores.** -/
theorem softmax_box_iff [Nonempty ι] {a b ε : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (∀ s s' : ι → ℝ, BoxAdj a b s s' → ∀ i, softmax s i ≤ Real.exp ε * softmax s' i) ↔
      boxEps (Fintype.card ι) a b ≤ ε := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨s, s', hs, he⟩ := softmax_attains hb hba i₀
    have h1 := h s s' hs i₀
    rw [he] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 (softmax_pos s' i₀))
  · intro h s s' hs i
    exact (softmax_le_of_boxAdj hs i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (softmax_pos s' i).le)

/-- `T` tokens. `s t` and `s' t` are the score vectors of step `t` along one output sequence `y`; they can depend on the earlier
tokens of `y`. The probability of the sequence changes by a factor of at most `exp (T * boxEps V a b)`. -/
theorem prod_softmax_le {T : ℕ} {a b : ℝ} {s s' : Fin T → ι → ℝ} (h : ∀ t, BoxAdj a b (s t) (s' t)) (y : Fin T → ι) :
    ∏ t, softmax (s t) (y t) ≤ Real.exp (T * boxEps (Fintype.card ι) a b) * ∏ t, softmax (s' t) (y t) := by
  calc ∏ t, softmax (s t) (y t)
      ≤ ∏ t, Real.exp (boxEps (Fintype.card ι) a b) * softmax (s' t) (y t) :=
        prod_le_prod₀ (fun t _ => (softmax_pos _ _).le) fun t _ => softmax_le_of_boxAdj (h t) (y t)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul]

/-- The bound for `T` tokens is attained. -/
theorem prod_softmax_attains (T : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (i₀ : ι) :
    ∃ s s' : Fin T → ι → ℝ, (∀ t, BoxAdj a b (s t) (s' t)) ∧
      ∏ t, softmax (s t) i₀ = Real.exp (T * boxEps (Fintype.card ι) a b) * ∏ t, softmax (s' t) i₀ := by
  obtain ⟨s, s', hs, he⟩ := softmax_attains hb hba i₀
  refine ⟨fun _ => s, fun _ => s', fun _ => hs, ?_⟩
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [he, mul_pow, Real.exp_nat_mul]

end DPLean
