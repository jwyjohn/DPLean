import DPLean.Selection.BoxReversalRatio

/-!
# Permute-and-flip against softmax sampling at equal exact privacy parameters: the threshold one half

`R > 0` is the clip range of the scores, `D` is the largest change of one score between neighbouring inputs, and `ρ = D / R`.
The number `A` is the clip range divided by the temperature of softmax sampling, and `B` is the same for permute-and-flip.
The two mechanisms have equal exact privacy parameters when `boxEps V A (ρ * A) = pfEps V B (ρ * B)`.
A score vector is `s : ι → ℝ` with values in `[0, 1]` (scores in units of the clip range).

* `sum_pfLaw_le_sum_softmax_of_eps_eq`: for `V ≥ 2` items, `0 < ρ ≤ 1/2` and each score vector, permute-and-flip returns an item
  with a score `≤ c` with a probability that is not larger than that of softmax sampling, for each `c`. So the selected score of
  permute-and-flip is not smaller in the usual stochastic order (a weak inequality: for constant scores the two mechanisms are
  equal).
* `sum_softmax_mul_le_sum_pfLaw_mul_of_eps_eq`: so the expected selected score of permute-and-flip is not smaller.
* `pf_dominates_iff`: for `V ≥ 3` items and `0 < ρ ≤ 1`, permute-and-flip has an expected selected score that is not smaller on each
  score vector, at each pair of temperatures with equal exact parameters, if and only if `ρ ≤ 1/2`.

At equal temperatures, McKenna and Sheldon (arXiv 2010.12603, Theorem 2) prove that permute-and-flip is never worse. The comparison
here is at equal exact parameters on clipped scores; then the temperatures are different.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas

Notation in the comments: `m = V - 1`, `X = e^A`, `Y = e^B`, `γ = A / B`. The acceptance probability of the item `j` is `e^(y j)`. -/

/-- Equal exact parameters give `V Y ≥ 1 + m X`. The proof uses that `z ↦ z^(1 - 2ρ)` is concave. -/
private theorem dom_budget {m ρ A B : ℝ} (hm : 0 < m) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (h : Real.exp (2 * (ρ * B)) = (1 + m * Real.exp A) / (1 + m * Real.exp (A - 2 * (ρ * A)))) :
    1 + m * Real.exp A ≤ (m + 1) * Real.exp B := by
  have hX := Real.exp_pos A
  have hX' := Real.exp_pos (A - 2 * (ρ * A))
  have hY := Real.exp_pos (2 * (ρ * B))
  set W : ℝ := (1 + m * Real.exp A) / (m + 1) with hW
  have hWpos : 0 < W := by positivity
  have hJ : (1 + m * Real.exp (A - 2 * (ρ * A))) / (m + 1) ≤ W ^ (1 - 2 * ρ) := by
    have := (Real.concaveOn_rpow (p := 1 - 2 * ρ) (by linarith) (by linarith)).2
      (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hX.le)
      (show 0 ≤ 1 / (m + 1) by positivity) (show 0 ≤ m / (m + 1) by positivity) (by field_simp; ring)
    simp only [smul_eq_mul, Real.one_rpow, ← Real.exp_mul] at this
    convert this using 1
    · rw [show A * (1 - 2 * ρ) = A - 2 * (ρ * A) by ring]
      ring
    · rw [hW]
      congr 1
      ring
  have h1 : W = Real.exp (2 * (ρ * B)) * ((1 + m * Real.exp (A - 2 * (ρ * A))) / (m + 1)) := by
    rw [h, hW]
    field_simp
  have h2 : W ≤ Real.exp (2 * (ρ * B)) * W ^ (1 - 2 * ρ) := by
    nth_rw 1 [h1]
    gcongr
  have h3 : Real.log W ≤ B := by
    rw [Real.rpow_def_of_pos hWpos, ← Real.exp_add] at h2
    have := (Real.log_le_iff_le_exp hWpos).2 h2
    nlinarith
  have h4 := (Real.log_le_iff_le_exp hWpos).1 h3
  rw [hW, div_le_iff₀ (by positivity)] at h4
  linarith

/-- The chord of the convex function `v ↦ v^γ` on `[1, Y]`, in exponential form. -/
private theorem dom_chord {m A B d : ℝ} (hm : 0 < m) (hB : 0 < B) (hAB : B ≤ A)
    (hW : 1 + m * Real.exp A ≤ (m + 1) * Real.exp B) (hd0 : 0 ≤ d) (hdB : d ≤ B) :
    Real.exp (A / B * d) ≤ Real.exp d + (Real.exp d - 1) / m := by
  have hv1 : 1 ≤ Real.exp d := Real.one_le_exp hd0
  have hvY : Real.exp d ≤ Real.exp B := Real.exp_le_exp.2 hdB
  have hmem : Real.exp d ∈ segment ℝ 1 (Real.exp B) := by
    rw [segment_eq_Icc (hv1.trans hvY)]
    exact ⟨hv1, hvY⟩
  obtain ⟨a, b, ha, hb, hab, hv⟩ := hmem
  have hc := (convexOn_rpow (p := A / B) ((one_le_div hB).2 hAB)).2
    (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (Real.exp_pos B).le) ha hb hab
  rw [hv] at hc
  simp only [smul_eq_mul, Real.one_rpow, ← Real.exp_mul] at hc hv
  rw [show B * (A / B) = A by field_simp, mul_comm d] at hc
  refine hc.trans ?_
  have h2 : Real.exp A ≤ Real.exp B + (Real.exp B - 1) / m := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hm]
    linarith
  calc a * 1 + b * Real.exp A ≤ a * 1 + b * (Real.exp B + (Real.exp B - 1) / m) := by gcongr
    _ = _ := by
      rw [← hv, show a = 1 - b by linarith]
      ring

/-- For `0 ≤ t` the function `x ↦ e^(c x) / (1 - t e^x)` is convex where `t e^x < 1`: it is a sum of the convex functions
`t^n e^((c + n) x)`. -/
private theorem dom_convex {c t x y a b : ℝ} (ht : 0 ≤ t) (hx : t * Real.exp x < 1) (hy : t * Real.exp y < 1)
    (hz : t * Real.exp (a * x + b * y) < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (c * (a * x + b * y)) * (1 - t * Real.exp (a * x + b * y))⁻¹ ≤
      a * (Real.exp (c * x) * (1 - t * Real.exp x)⁻¹) + b * (Real.exp (c * y) * (1 - t * Real.exp y)⁻¹) := by
  have hs : ∀ w : ℝ, t * Real.exp w < 1 →
      HasSum (fun n : ℕ => Real.exp (c * w) * (t * Real.exp w) ^ n) (Real.exp (c * w) * (1 - t * Real.exp w)⁻¹) :=
    fun w hw => (hasSum_geometric_of_lt_one (mul_nonneg ht (Real.exp_pos w).le) hw).mul_left _
  refine hasSum_le (fun n => ?_) (hs _ hz) (((hs x hx).mul_left a).add ((hs y hy).mul_left b))
  have e : ∀ w : ℝ, Real.exp (c * w) * (t * Real.exp w) ^ n = t ^ n * Real.exp ((c + n) * w) := fun w => by
    rw [mul_pow, ← Real.exp_nat_mul, add_mul, Real.exp_add]
    ring
  rw [e, e, e]
  have := convexOn_exp.2 (Set.mem_univ ((c + n) * x)) (Set.mem_univ ((c + n) * y)) ha hb hab
  simp only [smul_eq_mul] at this
  rw [show (c + n) * (a * x + b * y) = a * ((c + n) * x) + b * ((c + n) * y) by ring]
  calc _ ≤ t ^ n * (a * Real.exp ((c + n) * x) + b * Real.exp ((c + n) * y)) := by gcongr
    _ = _ := by ring

/-- The probability ratio of permute-and-flip and softmax sampling at the item `k`, without the normalising sum. -/
private noncomputable def domR (c : ℝ) (y : ι → ℝ) (k : ι) : ℝ :=
  Real.exp (c * y k) * ∫ t in (0 : ℝ)..1, ∏ j ∈ univ.erase k, (1 - t * Real.exp (y j))

/-- The ratio is a convex function of `y k` along the items. -/
private theorem domR_convex (c : ℝ) {y : ι → ℝ} (hy : ∀ j, y j ≤ 0) {i k l : ι} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hk : y k = a * y i + b * y l) : domR c y k ≤ a * domR c y i + b * domR c y l := by
  have hint : ∀ j, IntervalIntegrable (fun t : ℝ => ∏ n ∈ univ.erase j, (1 - t * Real.exp (y n)))
      MeasureTheory.volume 0 1 := fun j => Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [domR, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (((hint i).const_mul _).const_mul _) (((hint l).const_mul _).const_mul _)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hint k).const_mul _)
    ((((hint i).const_mul _).const_mul _).add (((hint l).const_mul _).const_mul _)) fun t ht => ?_
  have hlt : ∀ j, t * Real.exp (y j) < 1 := fun j => by
    have h1 : Real.exp (y j) ≤ 1 := Real.exp_le_one_iff.2 (hy j)
    nlinarith [ht.1, ht.2, Real.exp_pos (y j)]
  have hpos : ∀ j, 0 < 1 - t * Real.exp (y j) := fun j => by linarith [hlt j]
  have hH : 0 ≤ ∏ j, (1 - t * Real.exp (y j)) := prod_nonneg fun j _ => (hpos j).le
  have e : ∀ j, ∏ n ∈ univ.erase j, (1 - t * Real.exp (y n)) =
      (∏ n, (1 - t * Real.exp (y n))) * (1 - t * Real.exp (y j))⁻¹ := fun j => by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    field_simp [(hpos j).ne']
  have := dom_convex (c := c) ht.1.le (hlt i) (hlt l) (hk ▸ hlt k) ha hb hab
  rw [← hk] at this
  rw [e, e, e]
  calc _ = (∏ n, (1 - t * Real.exp (y n))) * (Real.exp (c * y k) * (1 - t * Real.exp (y k))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hH
    _ = _ := by ring

/-- The inequality of the arithmetic and the geometric mean for a product over a finite set. -/
private theorem dom_amgm {κ : Type*} (T : Finset κ) (hT : T.Nonempty) {z : κ → ℝ} (hz : ∀ j ∈ T, 0 ≤ z j) :
    ∏ j ∈ T, z j ≤ ((∑ j ∈ T, z j) / #T) ^ #T := by
  have hc : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted T (fun _ => 1 / (#T : ℝ)) z (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) hz
  rw [Real.finsetProd_rpow T z hz, ← mul_sum] at h
  have h0 : 0 ≤ ∏ j ∈ T, z j := prod_nonneg hz
  calc ∏ j ∈ T, z j = ((∏ j ∈ T, z j) ^ (1 / (#T : ℝ))) ^ #T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div_mul_cancel hc.ne', Real.rpow_one]
    _ ≤ (1 / (#T : ℝ) * ∑ j ∈ T, z j) ^ #T := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h _
    _ = _ := by rw [one_div_mul_eq_div]

/-- With `P` the sum of the other acceptance probabilities: the integral is at most `m / ((m + 1) P)`. -/
private theorem dom_integral_le {κ : Type*} (T : Finset κ) (hT : T.Nonempty) {p : κ → ℝ}
    (hp : ∀ j ∈ T, 0 < p j ∧ p j ≤ 1) :
    ∫ t in (0 : ℝ)..1, ∏ j ∈ T, (1 - t * p j) ≤ (((#T : ℝ) + 1) * ((∑ j ∈ T, p j) / #T))⁻¹ := by
  have hc : (0 : ℝ) < #T := by exact_mod_cast hT.card_pos
  set r : ℝ := (∑ j ∈ T, p j) / #T with hr
  have hr0 : 0 < r := div_pos (sum_pos (fun j hj => (hp j hj).1) hT) hc
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hc]
    calc ∑ j ∈ T, p j ≤ ∑ _j ∈ T, (1 : ℝ) := sum_le_sum fun j hj => (hp j hj).2
      _ = _ := by simp
  have h1 : ∫ t in (0 : ℝ)..1, ∏ j ∈ T, (1 - t * p j) ≤ ∫ t in (0 : ℝ)..1, (1 - t * r) ^ #T := by
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    refine (dom_amgm T hT fun j hj => ?_).trans_eq ?_
    · nlinarith [ht.1, ht.2, hp j hj]
    · congr 1
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hr]
      field_simp
  have h2 : ∫ t in (0 : ℝ)..1, (1 - t * r) ^ #T =
      -(1 - 1 * r) ^ (#T + 1) / (((#T : ℝ) + 1) * r) - -(1 - 0 * r) ^ (#T + 1) / (((#T : ℝ) + 1) * r) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(1 - t * r) ^ (#T + 1) / (((#T : ℝ) + 1) * r)) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have := ((((hasDerivAt_id t).mul_const r).const_sub 1).pow (#T + 1)).neg.div_const (((#T : ℝ) + 1) * r)
    refine this.congr_deriv ?_
    push_cast
    simp only [id]
    field_simp
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : 0 ≤ (1 - 1 * r) ^ (#T + 1) / (((#T : ℝ) + 1) * r) :=
    div_nonneg (pow_nonneg (by linarith) _) (by positivity)
  rw [neg_div, neg_div, zero_mul, sub_zero, one_pow, one_div]
  linarith

/-- At an item with the smallest score the ratio is at most one. -/
private theorem domR_min_le {A B : ℝ} (hV : 2 ≤ Fintype.card ι) (hB : 0 < B) (hAB : B ≤ A)
    (hW : 1 + ((Fintype.card ι : ℝ) - 1) * Real.exp A ≤ Fintype.card ι * Real.exp B)
    {y : ι → ℝ} (hy : ∀ j, y j ≤ 0) {i : ι} (hi : ∀ j, y i ≤ y j) (hiB : -B ≤ y i) :
    domR (1 - A / B) y i ≤ (∑ j, Real.exp (A / B * y j))⁻¹ := by
  have hcard : ((#(univ.erase i) : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hT : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ]
    omega
  have hm : 0 < (Fintype.card ι : ℝ) - 1 := by
    rw [← hcard]
    exact_mod_cast hT.card_pos
  have hI := dom_integral_le (univ.erase i) hT (p := fun j => Real.exp (y j))
    fun j _ => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (hy j)⟩
  rw [hcard] at hI
  set m : ℝ := (Fintype.card ι : ℝ) - 1 with hmdef
  have hP : 0 < ∑ j ∈ univ.erase i, Real.exp (y j) := sum_pos (fun j _ => Real.exp_pos _) hT
  have hS : 0 < ∑ j, Real.exp (A / B * y j) := sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_univ i⟩
  -- the chord bound, summed over the items
  have hterm : ∀ j, Real.exp ((1 - A / B) * y i) * Real.exp (A / B * y j) ≤
      Real.exp (y j) + (Real.exp (y j) - Real.exp (y i)) / m := fun j => by
    have hc := dom_chord (d := y j - y i) hm hB hAB (by rw [hmdef]; linarith) (by linarith [hi j])
      (by linarith [hy j])
    have := mul_le_mul_of_nonneg_left hc (Real.exp_pos (y i)).le
    have e1 : Real.exp (y i) * Real.exp (y j - y i) = Real.exp (y j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc _ = Real.exp (y i) * Real.exp (A / B * (y j - y i)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := this
      _ = _ := by
          rw [← e1]
          ring
  have hsum : Real.exp ((1 - A / B) * y i) * ∑ j, Real.exp (A / B * y j) ≤
      (m + 1) * ((∑ j ∈ univ.erase i, Real.exp (y j)) / m) := by
    rw [mul_sum, ← add_sum_erase _ _ (mem_univ i)]
    refine (add_le_add (hterm i) (sum_le_sum fun j _ => hterm j)).trans_eq ?_
    rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  rw [domR, ← one_div, le_div_iff₀ hS]
  calc _ = (Real.exp ((1 - A / B) * y i) * ∑ j, Real.exp (A / B * y j)) *
        ∫ t in (0 : ℝ)..1, ∏ j ∈ univ.erase i, (1 - t * Real.exp (y j)) := by ring
    _ ≤ (Real.exp ((1 - A / B) * y i) * ∑ j, Real.exp (A / B * y j)) *
        ((m + 1) * ((∑ j ∈ univ.erase i, Real.exp (y j)) / m))⁻¹ := by gcongr
    _ ≤ ((m + 1) * ((∑ j ∈ univ.erase i, Real.exp (y j)) / m)) *
        ((m + 1) * ((∑ j ∈ univ.erase i, Real.exp (y j)) / m))⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- **One sign change.** If permute-and-flip gives the item `k` a larger probability than softmax sampling, then it does so for
each item with a score that is not smaller. -/
private theorem softmax_lt_pfLaw_mono (hV : 2 ≤ Fintype.card ι) {ρ A B : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hA : 0 < A) (hB : 0 < B) (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B))
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) {k l : ι} (hkl : s k ≤ s l)
    (hk : softmax (fun j => A * s j) k < pfLaw (fun j => B * s j) k) :
    softmax (fun j => A * s j) l < pfLaw (fun j => B * s j) l := by
  have : Nonempty ι := ⟨k⟩
  have hV1 : 1 ≤ Fintype.card ι := by omega
  have hm : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hV
    linarith
  -- the equal parameters
  have hpf : pfEps (Fintype.card ι) B (ρ * B) = 2 * (ρ * B) := by
    rw [pfEps, ite_eq_left (by nlinarith), add_zero]
  rw [hpf] at h
  have hAB : B ≤ A := by
    have := boxEps_lt_two_mul hV1 A (mul_pos hρ0 hA)
    rw [h] at this
    nlinarith
  have hW : 1 + ((Fintype.card ι : ℝ) - 1) * Real.exp A ≤ Fintype.card ι * Real.exp B := by
    have := dom_budget (B := B) (A := A) hm hρ0 hρ (by
      rw [← h, boxEps, Real.exp_log (by positivity)])
    linarith
  -- the logarithms of the acceptance probabilities
  set M : ℝ := ⨆ j, B * s j with hM
  set y : ι → ℝ := fun j => B * s j - M with hydef
  have hy0 : ∀ j, y j ≤ 0 := fun j => sub_nonpos.2 (le_ciSup (Set.finite_range fun j => B * s j).bddAbove j)
  have hMB : M ≤ B := ciSup_le fun j => by nlinarith [hs j]
  have hmono : ∀ {a b : ι}, s a ≤ s b → y a ≤ y b := fun hab =>
    sub_le_sub_right (mul_le_mul_of_nonneg_left hab hB.le) _
  set S : ℝ := ∑ j, Real.exp (A / B * y j) with hS
  have hSpos : 0 < S := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have hsm : ∀ j, softmax (fun j => A * s j) j = Real.exp (A / B * y j) * S⁻¹ := fun j => by
    rw [← softmax_add_const _ (-(A / B * M)), softmax, div_eq_mul_inv, hS]
    have e : ∀ n, A * s n + -(A / B * M) = A / B * y n := fun n => by
      simp only [hydef]
      field_simp
      ring
    simp only [e]
  have hpl : ∀ j, pfLaw (fun j => B * s j) j = Real.exp (A / B * y j) * domR (1 - A / B) y j := fun j => by
    rw [pfLaw, permuteFlip_eq_integral _ (mem_univ j), domR, ← mul_assoc, ← Real.exp_add,
      show A / B * y j + (1 - A / B) * y j = y j by ring]
    rfl
  rw [hsm, hpl, mul_lt_mul_iff_right₀ (Real.exp_pos _)] at hk ⊢
  -- an item with the smallest score
  obtain ⟨i, hi⟩ := Finite.exists_min s
  have hmin := domR_min_le hV hB hAB hW hy0 (fun j => hmono (hi j))
    (by simp only [hydef]; nlinarith [hs i])
  have hseg : y k ∈ segment ℝ (y i) (y l) := by
    rw [segment_eq_Icc (hmono (hi l))]
    exact ⟨hmono (hi k), hmono hkl⟩
  obtain ⟨a, b, ha, hb, hab, hyk⟩ := hseg
  have hconv := domR_convex (1 - A / B) hy0 ha hb hab (by simpa using hyk.symm)
  by_contra hcon
  have h1 := mul_le_mul_of_nonneg_left hmin ha
  have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hb
  have h3 : a * S⁻¹ + b * S⁻¹ = S⁻¹ := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Dominance below the threshold.** For `0 < ρ ≤ 1/2`, equal exact privacy parameters and each score vector in `[0, 1]`:
for each `c`, permute-and-flip selects an item with a score `≤ c` with a probability that is not larger than that of softmax
sampling. -/
theorem sum_pfLaw_le_sum_softmax_of_eps_eq (hV : 2 ≤ Fintype.card ι) {ρ A B : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hA : 0 < A) (hB : 0 < B) (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B))
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : ℝ) :
    ∑ i ∈ univ.filter (fun i => s i ≤ c), pfLaw (fun j => B * s j) i ≤
      ∑ i ∈ univ.filter (fun i => s i ≤ c), softmax (fun j => A * s j) i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  by_cases hex : ∃ k, s k ≤ c ∧ softmax (fun j => A * s j) k < pfLaw (fun j => B * s j) k
  · obtain ⟨k, hkc, hk⟩ := hex
    -- above `c` permute-and-flip has the larger probabilities
    have hup : ∑ i ∈ univ.filter (fun i => ¬ s i ≤ c), softmax (fun j => A * s j) i ≤
        ∑ i ∈ univ.filter (fun i => ¬ s i ≤ c), pfLaw (fun j => B * s j) i := by
      refine sum_le_sum fun l hl => (softmax_lt_pfLaw_mono hV hρ0 hρ hA hB h hs ?_ hk).le
      exact hkc.trans (not_le.1 (mem_filter.1 hl).2).le
    have h1 := sum_filter_add_sum_filter_not univ (fun i => s i ≤ c) (softmax fun j => A * s j)
    have h2 := sum_filter_add_sum_filter_not univ (fun i => s i ≤ c) (pfLaw fun j => B * s j)
    rw [sum_softmax] at h1
    rw [sum_pfLaw] at h2
    linarith
  · push Not at hex
    exact sum_le_sum fun k hk => hex k (mem_filter.1 hk).2

/-- For `0 < ρ ≤ 1/2`, equal exact privacy parameters and each score vector in `[0, 1]`: the expected selected score of
permute-and-flip is not smaller than that of softmax sampling. -/
theorem sum_softmax_mul_le_sum_pfLaw_mul_of_eps_eq (hV : 2 ≤ Fintype.card ι) {ρ A B : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hA : 0 < A) (hB : 0 < B) (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B))
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    ∑ i, softmax (fun j => A * s j) i * s i ≤ ∑ i, pfLaw (fun j => B * s j) i * s i := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- a level `c` such that the difference of the laws has the sign of `s k - c`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ k, 0 ≤ (pfLaw (fun j => B * s j) k - softmax (fun j => A * s j) k) * (s k - c) := by
    set T := univ.filter fun k => softmax (fun j => A * s j) k < pfLaw (fun j => B * s j) k with hT
    rcases T.eq_empty_or_nonempty with hE | hne
    · refine ⟨1, fun k => mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith [hs k])⟩
      have : k ∉ T := by simp [hE]
      rw [hT, mem_filter] at this
      push Not at this
      linarith [this (mem_univ k)]
    · obtain ⟨n, hn, hmin⟩ := T.exists_min_image s hne
      refine ⟨s n, fun k => ?_⟩
      rcases le_or_gt (s n) (s k) with hnk | hkn
      · have := softmax_lt_pfLaw_mono hV hρ0 hρ hA hB h hs hnk (mem_filter.1 hn).2
        exact mul_nonneg (by linarith) (by linarith)
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)
        by_contra hcon
        exact absurd (hmin k (mem_filter.2 ⟨mem_univ k, by linarith⟩)) (not_le.2 hkn)
  have h0 := sum_nonneg fun k (_ : k ∈ univ) => hc k
  have e : ∑ k, (pfLaw (fun j => B * s j) k - softmax (fun j => A * s j) k) * (s k - c) =
      (∑ k, pfLaw (fun j => B * s j) k * s k - ∑ k, softmax (fun j => A * s j) k * s k) -
        (∑ k, pfLaw (fun j => B * s j) k - ∑ k, softmax (fun j => A * s j) k) * c := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e, sum_pfLaw, sum_softmax] at h0
  linarith

/-- **The threshold is one half.** With at least three items and `0 < ρ ≤ 1`: permute-and-flip has an expected selected score
that is not smaller than that of softmax sampling, on each score vector in `[0, 1]` and at each pair of temperatures with equal
exact privacy parameters, if and only if `ρ ≤ 1/2`. -/
theorem pf_dominates_iff (hV : 3 ≤ Fintype.card ι) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∀ A B : ℝ, 0 < A → 0 < B → boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B) →
      ∀ s : ι → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
        ∑ i, softmax (fun j => A * s j) i * s i ≤ ∑ i, pfLaw (fun j => B * s j) i * s i) ↔ ρ ≤ 1 / 2 := by
  have hV2 : 2 ≤ Fintype.card ι := by omega
  refine ⟨fun H => ?_, fun hρ A B hA hB h s hs => sum_softmax_mul_le_sum_pfLaw_mul_of_eps_eq hV2 hρ0 hρ hA hB h hs⟩
  by_contra hcon
  have hhalf := not_le.1 hcon
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := this
  have : Nonempty ι := ⟨i₀⟩
  have hε : 0 < boxEps (Fintype.card ι) 1 (ρ * 1) :=
    lt_of_lt_of_le (by linarith) (le_boxEps hV2 (by linarith) (by linarith))
  obtain ⟨B, hB, hBe⟩ := exists_pfEps_mul_eq hV2 hρ0 hρ1 hε
  have hlt := softmax_lt_pfLaw_of_eps_eq_of_half_lt hV i₀ hhalf hρ1 one_pos hB hBe.symm
  -- the score vector with one bad item
  have hle := H 1 B one_pos hB hBe.symm (fun i => if i = i₀ then 0 else 1) fun i => by split_ifs <;> norm_num
  have e : ∀ C : ℝ, (fun j => C * (if j = i₀ then (0 : ℝ) else 1)) = fun j => if j = i₀ then 0 else C := fun C => by
    funext j
    split_ifs <;> simp
  have hval : ∀ f : ι → ℝ, ∑ i, f i = 1 → ∑ i, f i * (if i = i₀ then (0 : ℝ) else 1) = 1 - f i₀ := fun f hf => by
    have e1 : ∀ i, f i * (if i = i₀ then (0 : ℝ) else 1) = f i - if i = i₀ then f i else 0 := fun i => by
      split_ifs <;> simp
    simp only [e1, sum_sub_distrib, hf, sum_ite_eq', mem_univ, ite_true]
  rw [e, e, hval _ (sum_softmax _), hval _ (sum_pfLaw _)] at hle
  linarith

end DPLean
