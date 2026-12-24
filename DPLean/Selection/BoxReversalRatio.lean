import DPLean.Selection.BoxReversal

/-!
# The reversal for each ratio above one half

`DPLean.Selection.BoxReversal` compares softmax sampling with permute-and-flip at equal exact privacy parameters, for the case
where one input can change each score by the full clip range. This file treats each ratio `ρ = D / R` with `1/2 < ρ ≤ 1`.
Here `R > 0` is the clip range of the scores and `D` is the largest change of one score between neighbouring inputs.
The number `A` is the clip range divided by the temperature of softmax sampling, and `B` is the same for permute-and-flip.
So the exact parameters are `boxEps V A (ρ * A)` and `pfEps V B (ρ * B)`.

* `exists_boxEps_mul_eq`, `exists_pfEps_mul_eq`: for `V ≥ 2` items, each `ε > 0` and each ratio `0 < ρ ≤ 1`, each mechanism has a
  temperature with the exact parameter `ε`.
* `softmax_lt_pfLaw_of_eps_eq_of_half_lt`: for `1/2 < ρ ≤ 1`, `V ≥ 3` items and equal exact parameters, softmax sampling returns
  the bad item with a strictly smaller probability than permute-and-flip.
* `softmax_lt_pfLaw_of_eps_eq_two`: the same for `V = 2` items and `1/2 < ρ < 1`. (For `V = 2`, `ρ = 1` the two probabilities are
  equal, `softmax_eq_pfLaw_of_eps_eq`.)

The score vector is the same as in `BoxReversal`: the item `i₀` has the score `0`, each other item has the largest score.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas

Write `t = 2 ρ - 1`, `V = n + 2`, `w = 1 - e^(-t B)` and `S = ∑_{k < V} w^k`. The budget of permute-and-flip is `e^B * S`. If the
softmax probability of the bad item is not smaller, then `1 + (V - 1) e^A ≤ V e^B`, and the budget of softmax sampling is smaller
than `e^B * S`. -/

/-- The inequality of Bernoulli for a real exponent, in exponential form. -/
private theorem exp_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℝ) :
    Real.exp (t * z) ≤ 1 + t * (Real.exp z - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0) ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at h
  linarith

/-- The strict form of `exp_mul_le`. -/
private theorem exp_mul_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {z : ℝ} (hz : z ≠ 0) :
    Real.exp (t * z) < 1 + t * (Real.exp z - 1) := by
  have h := strictConvexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0) hz ht0 (sub_pos.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero] at h
  linarith

/-- The exponential of the exact parameter of softmax sampling. -/
private theorem exp_boxEps_ratio (n : ℕ) (ρ A : ℝ) : Real.exp (boxEps (n + 2) A (ρ * A)) =
    (1 + ((n : ℝ) + 1) * Real.exp A) / (1 + ((n : ℝ) + 1) * Real.exp (-((2 * ρ - 1) * A))) := by
  have hc : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by
    push_cast
    ring
  rw [boxEps, hc, show A - 2 * (ρ * A) = -((2 * ρ - 1) * A) by ring, Real.exp_log (by positivity)]

/-- The exponential of the exact parameter of permute-and-flip, for a ratio above one half. -/
private theorem exp_pfEps_ratio (n : ℕ) {ρ B : ℝ} (hρ : 1 / 2 < ρ) (hB : 0 < B) :
    Real.exp (pfEps (n + 2) B (ρ * B)) =
      Real.exp B * ∑ k ∈ range (n + 2), (1 - Real.exp (-((2 * ρ - 1) * B))) ^ k := by
  have htB : 0 < (2 * ρ - 1) * B := mul_pos (by linarith) hB
  have hr0 := Real.exp_pos (-((2 * ρ - 1) * B))
  have hr1 : Real.exp (-((2 * ρ - 1) * B)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpow : (1 - Real.exp (-((2 * ρ - 1) * B))) ^ (n + 2) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hE : Real.exp (2 * (ρ * B)) * Real.exp (-((2 * ρ - 1) * B)) = Real.exp B := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hg := mul_neg_geom_sum (1 - Real.exp (-((2 * ρ - 1) * B))) (n + 2)
  rw [pfEps, ite_eq_right (by linarith), show B - 2 * (ρ * B) = -((2 * ρ - 1) * B) by ring, Real.exp_add,
    Real.exp_log (by linarith), ← hg, ← hE]
  ring

/-- The polynomial identity for the sum of the powers of `w`. -/
private theorem geom_identity (n : ℕ) (w : ℝ) : ((n : ℝ) + 1 - n * w) * ∑ k ∈ range (n + 2), w ^ k - (n + 1 + w) =
    ∑ k ∈ range n, w ^ (k + 2) - n * w ^ (n + 2) := by
  have hS : ∑ k ∈ range (n + 2), w ^ k = ∑ k ∈ range n, w ^ (k + 2) + w + 1 := by
    rw [sum_range_succ', sum_range_succ']
    simp
  linear_combination hS + (n : ℝ) * geom_sum_mul_neg w (n + 2)

/-- The common proof: three or more items, or a ratio below one. -/
private theorem softmax_lt_pfLaw_ratio {n : ℕ} (hn : Fintype.card ι = n + 2) (i₀ : ι) {ρ A B : ℝ} (hρ : 1 / 2 < ρ)
    (hρ1 : ρ ≤ 1) (hstrict : 0 < n ∨ ρ < 1) (hB : 0 < B)
    (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B)) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ < pfLaw (fun i => if i = i₀ then 0 else B) i₀ := by
  rw [softmax_bad, pfLaw_bad (by omega) i₀ hB.le]
  rw [hn] at h ⊢
  have hE := congrArg Real.exp h
  rw [exp_boxEps_ratio, exp_pfEps_ratio n hρ hB, div_eq_iff (by positivity)] at hE
  have hgeom := geom_identity n (1 - Real.exp (-((2 * ρ - 1) * B)))
  have ht0 : 0 < 2 * ρ - 1 := by linarith
  have ht1 : 2 * ρ - 1 ≤ 1 := by linarith
  have ht : ρ < 1 → 2 * ρ - 1 < 1 := fun _ => by linarith
  generalize 2 * ρ - 1 = t at *
  have hc : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; rfl
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hw1 : Real.exp (-(t * B)) < 1 := Real.exp_lt_one_iff.2 (by linarith [mul_pos ht0 hB])
  have hw0 := Real.exp_pos (-(t * B))
  have hY := Real.exp_pos B
  have hx1 : Real.exp (-B) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hYx : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  rw [hc, show (n : ℝ) + 2 - 1 = n + 1 by ring, Real.exp_neg, inv_eq_one_div, div_div]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  by_contra hcon
  rw [not_lt] at hcon
  -- `X ≤ Y (1 + x / m)` with `x = 1 - 1 / Y` and `m = n + 1`
  set c : ℝ := 1 + (1 - Real.exp (-B)) / (n + 1) with hcdef
  have hc1 : 1 < c := by
    have : 0 < (1 - Real.exp (-B)) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
    linarith
  have hmc : ((n : ℝ) + 1) * (c - 1) = 1 - Real.exp (-B) := by
    rw [hcdef]
    field_simp
    ring
  have hXc : Real.exp A ≤ Real.exp (B + Real.log c) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n + 1 by positivity)
    have : ((n : ℝ) + 1) * (Real.exp B * c) = (n + 2) * Real.exp B - 1 := by
      linear_combination Real.exp B * hmc - hYx
    linarith
  have hAB : A ≤ B + Real.log c := Real.exp_le_exp.1 hXc
  -- two uses of the inequality of Bernoulli
  have hb1 := exp_mul_le ht0.le ht1 (-B)
  rw [mul_neg] at hb1
  have hb2 : Real.exp (t * Real.log c) ≤ 1 + t * (c - 1) := by
    simpa [Real.exp_log (show 0 < c by linarith)] using exp_mul_le ht0.le ht1 (Real.log c)
  have hb2' : ρ < 1 → Real.exp (t * Real.log c) < 1 + t * (c - 1) := fun hlt => by
    simpa [Real.exp_log (show 0 < c by linarith)] using exp_mul_lt ht0 (ht hlt) (Real.log_pos hc1).ne'
  -- the lower bound for `q = e^(-t A)`
  have hq : Real.exp (-(t * B)) ≤ Real.exp (-(t * A)) * Real.exp (t * Real.log c) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hAB ht0.le]
  have hq0 := Real.exp_pos (-(t * A))
  generalize Real.exp (-(t * A)) = q at *
  generalize Real.exp (-(t * B)) = r at *
  have hm : (0 : ℝ) < n + 1 := by positivity
  have hmb : ((n : ℝ) + 1) * (1 + t * (c - 1)) ≤ n + 1 + (1 - r) := by
    have : ((n : ℝ) + 1) * (1 + t * (c - 1)) = n + 1 + t * (1 - Real.exp (-B)) := by
      linear_combination t * hmc
    linarith
  have hq1 : ((n : ℝ) + 1) * r ≤ q * (n + 1 + (1 - r)) :=
    calc ((n : ℝ) + 1) * r ≤ (n + 1) * (q * Real.exp (t * Real.log c)) := by gcongr
      _ ≤ (n + 1) * (q * (1 + t * (c - 1))) := by gcongr
      _ = q * ((n + 1) * (1 + t * (c - 1))) := by ring
      _ ≤ _ := by gcongr
  have hq1' : ρ < 1 → ((n : ℝ) + 1) * r < q * (n + 1 + (1 - r)) := fun hlt =>
    calc ((n : ℝ) + 1) * r ≤ (n + 1) * (q * Real.exp (t * Real.log c)) := by gcongr
      _ < (n + 1) * (q * (1 + t * (c - 1))) := by gcongr; exact hb2' hlt
      _ = q * ((n + 1) * (1 + t * (c - 1))) := by ring
      _ ≤ _ := by gcongr
  -- the sum of the powers of `w = 1 - r`
  have hS0 : 0 < ∑ k ∈ range (n + 2), (1 - r) ^ k :=
    sum_pos (fun k _ => pow_pos (by linarith) k) ⟨0, by simp⟩
  have hT : (n : ℝ) * (1 - r) ^ (n + 2) ≤ ∑ k ∈ range n, (1 - r) ^ (k + 2) := by
    have := sum_le_sum (s := range n) (f := fun _ => (1 - r) ^ (n + 2)) (g := fun k => (1 - r) ^ (k + 2))
      fun k hk => pow_le_pow_of_le_one (by linarith) (by linarith) (by have := mem_range.1 hk; omega)
    simpa using this
  have hT' : 0 < n → (n : ℝ) * (1 - r) ^ (n + 2) < ∑ k ∈ range n, (1 - r) ^ (k + 2) := fun hpos => by
    have := sum_lt_sum_of_nonempty (s := range n) (f := fun _ => (1 - r) ^ (n + 2)) (g := fun k => (1 - r) ^ (k + 2))
      ⟨0, mem_range.2 hpos⟩ fun k hk =>
        pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) (by have := mem_range.1 hk; omega)
    simpa using this
  generalize ∑ k ∈ range (n + 2), (1 - r) ^ k = S at *
  -- the hypothesis gives `(1 + m q) S ≤ V`
  have hle : (1 + ((n : ℝ) + 1) * q) * S ≤ n + 2 := by
    refine le_of_mul_le_mul_left ?_ hY
    linarith
  have h1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ (n : ℝ) + 1 + (1 - r) by linarith)
  -- the two bounds give the opposite inequality
  have h2 : ((n : ℝ) + 1 + (1 - r)) * ((1 + (n + 1) * q) * S) - (n + 1 + (1 - r)) * (n + 2) =
      (n + 1) * S * (q * (n + 1 + (1 - r)) - (n + 1) * r) +
        (n + 2) * (((n : ℝ) + 1 - n * (1 - r)) * S - (n + 1 + (1 - r))) := by ring
  have hmS : 0 < ((n : ℝ) + 1) * S := by positivity
  rcases hstrict with hpos | hlt
  · have h3 := mul_nonneg hmS.le (sub_nonneg.2 hq1)
    have h4 := mul_pos (show (0 : ℝ) < n + 2 by positivity) (sub_pos.2 (hT' hpos))
    rw [← hgeom] at h4
    linarith
  · have h3 := mul_pos hmS (sub_pos.2 (hq1' hlt))
    have h4 := mul_nonneg (show (0 : ℝ) ≤ n + 2 by positivity) (sub_nonneg.2 hT)
    rw [← hgeom] at h4
    linarith

/-- Each positive value is the exact parameter of softmax sampling for one temperature, for each ratio `0 < ρ ≤ 1`. -/
theorem exists_boxEps_mul_eq {V : ℕ} (hV : 2 ≤ V) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ boxEps V A (ρ * A) = ε := by
  have hV1 : (0 : ℝ) ≤ (V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have hpos : ∀ x : ℝ, 0 < 1 + ((V : ℝ) - 1) * Real.exp x := fun x => by positivity
  have hcont : Continuous fun A : ℝ => boxEps V A (ρ * A) := by
    unfold boxEps
    refine Continuous.log (Continuous.div (by fun_prop) (by fun_prop) fun A => (hpos _).ne') fun A => ?_
    exact (div_pos (hpos _) (hpos _)).ne'
  have h0 : boxEps V 0 (ρ * 0) = 0 := by
    simp only [boxEps, mul_zero, sub_zero, div_self (hpos 0).ne', Real.log_one]
  -- at `A = ε / ρ` the value is at least `ρ A = ε`
  have hA0 : 0 < ε / ρ := div_pos hε hρ0
  have h1 : ε ≤ boxEps V (ε / ρ) (ρ * (ε / ρ)) := by
    have := le_boxEps hV (mul_pos hρ0 hA0).le (mul_le_of_le_one_left hA0.le hρ1)
    rwa [mul_div_cancel₀ ε hρ0.ne'] at this ⊢
  obtain ⟨A, hA, hAε⟩ := intermediate_value_Icc hA0.le hcont.continuousOn
    (show ε ∈ Set.Icc (boxEps V 0 (ρ * 0)) (boxEps V (ε / ρ) (ρ * (ε / ρ))) from ⟨h0.le.trans hε.le, h1⟩)
  refine ⟨A, hA.1.lt_of_ne ?_, hAε⟩
  rintro rfl
  exact hε.ne (h0.symm.trans hAε)

/-- Each positive value is the exact parameter of permute-and-flip for one temperature, for each ratio `0 < ρ ≤ 1`. -/
theorem exists_pfEps_mul_eq {V : ℕ} (hV : 2 ≤ V) {ρ : ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ pfEps V B (ρ * B) = ε := by
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · -- the first branch: the value is `2 ρ B`
    have hB : 0 < ε / (2 * ρ) := by positivity
    refine ⟨ε / (2 * ρ), hB, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hρ hB.le
    rw [pfEps, ite_eq_left (by linarith)]
    field_simp
    ring
  -- the second branch: for `B ≥ 0` the argument of the logarithm is at least `e^(-(2 ρ - 1) B)`
  have harg : ∀ B : ℝ, 0 ≤ B →
      Real.exp (-((2 * ρ - 1) * B)) ≤ 1 - (1 - Real.exp (-((2 * ρ - 1) * B))) ^ V := fun B hB => by
    have h0 : 0 ≤ (2 * ρ - 1) * B := mul_nonneg (by linarith) hB
    have h1 : Real.exp (-((2 * ρ - 1) * B)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := pow_le_of_le_one (a := 1 - Real.exp (-((2 * ρ - 1) * B))) (by linarith)
      (by linarith [Real.exp_pos (-((2 * ρ - 1) * B))]) (show V ≠ 0 by omega)
    linarith
  set g : ℝ → ℝ := fun B => 2 * (ρ * B) + Real.log (1 - (1 - Real.exp (-((2 * ρ - 1) * B))) ^ V) with hg
  have hcont : ContinuousOn g (Set.Icc 0 ε) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.log (by fun_prop) fun B hB => ?_)
    exact ((Real.exp_pos _).trans_le (harg B hB.1)).ne'
  have h0 : g 0 = 0 := by
    simp [hg, show V ≠ 0 by omega]
  have h1 : ε ≤ g ε := by
    have := Real.log_le_log (Real.exp_pos _) (harg ε hε.le)
    rw [Real.log_exp] at this
    simp only [hg]
    linarith
  obtain ⟨B, hB, hBε⟩ := intermediate_value_Icc hε.le hcont (show ε ∈ Set.Icc (g 0) (g ε) from ⟨h0.le.trans hε.le, h1⟩)
  have hB0 : 0 < B := by
    refine hB.1.lt_of_ne ?_
    rintro rfl
    exact hε.ne (h0.symm.trans hBε)
  refine ⟨B, hB0, ?_⟩
  have h2 := mul_lt_mul_of_pos_right hρ hB0
  rw [pfEps, ite_eq_right (by linarith), show B - 2 * (ρ * B) = -((2 * ρ - 1) * B) by ring]
  exact hBε

/-- **The reversal for each ratio above one half.** With at least three items, `1/2 < ρ ≤ 1` and equal exact privacy parameters,
softmax sampling returns the bad item with a strictly smaller probability than permute-and-flip. -/
theorem softmax_lt_pfLaw_of_eps_eq_of_half_lt (hV : 3 ≤ Fintype.card ι) (i₀ : ι) {ρ A B : ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ ≤ 1)
    (_hA : 0 < A) (hB : 0 < B) (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B)) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ < pfLaw (fun i => if i = i₀ then 0 else B) i₀ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 2 := ⟨Fintype.card ι - 2, by omega⟩
  exact softmax_lt_pfLaw_ratio hn i₀ hρ hρ1 (Or.inl (by omega)) hB h

/-- With two items the reversal is strict for `1/2 < ρ < 1`. -/
theorem softmax_lt_pfLaw_of_eps_eq_two (hV : Fintype.card ι = 2) (i₀ : ι) {ρ A B : ℝ} (hρ : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (_hA : 0 < A) (hB : 0 < B) (h : boxEps (Fintype.card ι) A (ρ * A) = pfEps (Fintype.card ι) B (ρ * B)) :
    softmax (fun i => if i = i₀ then 0 else A) i₀ < pfLaw (fun i => if i = i₀ then 0 else B) i₀ := by
  exact softmax_lt_pfLaw_ratio (n := 0) hV i₀ hρ hρ1.le (Or.inr hρ1) hB h

end DPLean
