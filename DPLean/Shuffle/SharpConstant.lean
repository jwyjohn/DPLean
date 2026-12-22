import Mathlib

/-!
# The sharp constant for the mutual information of the shuffle model

`sharpConst e`, for `e = exp ε₀`, is the supremum of the χ²-type information
`E_d χ²(K d ‖ R) - χ²(E_d K d ‖ R)` over all finite `ε₀`-DP randomizers `K`, all laws of the input `d` and all
reference laws `R = K x₀`. The formula changes at `e = 3`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace DPLean

/-- The sharp constant as a function of `e = exp ε₀`. -/
noncomputable def sharpConst (e : ℝ) : ℝ :=
  if e ≤ 3 then ((e ^ 2 - 1) / (4 * e)) ^ 2 else ((e - 1) / (1 + √(1 + e))) ^ 2

/-- The slope of the tangent line in `sharpConst_certificate`. -/
noncomputable def sharpSlope (e : ℝ) : ℝ :=
  if e ≤ 3 then (e - 1) ^ 2 / (2 * e) else (e - 1) * (√(1 + e) - 1) ^ 2 / e

/-- The first formula. -/
private lemma sharpConst_of_le {e : ℝ} (h : e ≤ 3) :
    sharpConst e = ((e ^ 2 - 1) / (4 * e)) ^ 2 := ite_eq_left h

/-- The parameter `w = √(1 + e)` for `e > 3`, and the two formulas in terms of `w`. -/
private lemma exists_root {e : ℝ} (h : 3 < e) :
    ∃ w : ℝ, 2 < w ∧ w = √(1 + e) ∧ e = w ^ 2 - 1 ∧
      sharpConst e = ((w ^ 2 - 2) / (1 + w)) ^ 2 ∧
      sharpSlope e = (w ^ 2 - 2) * (w - 1) / (w + 1) := by
  have h0 : (0 : ℝ) ≤ 1 + e := by linarith
  have hsq : √(1 + e) ^ 2 = 1 + e := Real.sq_sqrt h0
  have h2 : 2 < √(1 + e) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨√(1 + e), h2, rfl, by linarith, ?_, ?_⟩
  · rw [sharpConst, ite_eq_right (not_le.2 h), show √(1 + e) ^ 2 - 2 = e - 1 by linarith]
  · rw [sharpSlope, ite_eq_right (not_le.2 h)]
    generalize √(1 + e) = w at hsq h2
    obtain rfl : e = w ^ 2 - 1 := by linarith
    have h3 : w ^ 2 - 1 ≠ 0 := by nlinarith
    have h4 : w + 1 ≠ 0 := by linarith
    field_simp
    ring

lemma sharpConst_nonneg (e : ℝ) : 0 ≤ sharpConst e := by
  unfold sharpConst
  split_ifs <;> positivity

lemma sharpConst_pos {e : ℝ} (he : 1 < e) : 0 < sharpConst e := by
  unfold sharpConst
  split_ifs
  · have : 0 < e ^ 2 - 1 := by nlinarith
    positivity
  · have : 0 < e - 1 := by linarith
    positivity

/-- For `e = exp ε₀ ≤ 3` the constant is `sinh(ε₀)² / 4`. -/
lemma sharpConst_exp_of_le {ε₀ : ℝ} (h : Real.exp ε₀ ≤ 3) :
    sharpConst (Real.exp ε₀) = Real.sinh ε₀ ^ 2 / 4 := by
  rw [sharpConst_of_le h, Real.sinh_eq, Real.exp_neg]
  have := Real.exp_pos ε₀
  field_simp
  ring

/-- The two formulas agree at `e = 3`. -/
lemma sharpConst_three : ((3 - 1 : ℝ) / (1 + √(1 + 3))) ^ 2 = sharpConst 3 := by
  rw [sharpConst_of_le le_rfl, show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `e > 1` it is strictly smaller. -/
theorem sharpConst_lt {e : ℝ} (he : 1 < e) : sharpConst e < (√e - 1) ^ 2 := by
  have h0 : 0 ≤ e := by linarith
  have hu : √e ^ 2 = e := Real.sq_sqrt h0
  have hu1 : 1 < √e := by rw [Real.lt_sqrt zero_le_one]; linarith
  rcases le_or_gt e 3 with h | h
  · rw [sharpConst_of_le h]
    generalize √e = u at hu hu1
    subst hu
    have hu2 : u < 2 := by nlinarith
    have h1 : 0 < u - 1 := by linarith
    refine pow_lt_pow_left₀ ?_ (div_nonneg (by nlinarith) (by positivity)) two_ne_zero
    rw [div_lt_iff₀ (by positivity)]
    have h2 : 0 < 1 + 2 * u - u ^ 2 := by nlinarith
    nlinarith [mul_pos (mul_pos h1 h1) h2]
  · obtain ⟨w, hw2, hw, hew, hC, -⟩ := exists_root h
    rw [hC]
    have hlt : √e < w := by rw [hw]; exact Real.sqrt_lt_sqrt h0 (by linarith)
    refine pow_lt_pow_left₀ ?_ (div_nonneg (by nlinarith) (by linarith)) two_ne_zero
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- The sharp constant is at most the constant `(√e - 1)²` of the earlier bound. -/
theorem sharpConst_le {e : ℝ} (he : 1 ≤ e) : sharpConst e ≤ (√e - 1) ^ 2 := by
  rcases he.eq_or_lt with rfl | he
  · rw [sharpConst_of_le (by norm_num)]; norm_num
  · exact (sharpConst_lt he).le

/-- **The certificate.** `m` is the lower end of the range of the relative densities at one output,
`x` is their mean. -/
theorem sharpConst_certificate {e m x : ℝ} (he : 1 ≤ e) (hm : 1 / e ≤ m) (hm1 : m ≤ 1)
    (hx : m ≤ x) :
    (e + 1) * m * x - e * m ^ 2 - x ^ 2 ≤ sharpConst e + sharpSlope e * (x - 1) := by
  have he0 : 0 < e := by linarith
  rcases le_or_gt e 3 with h | h
  · rw [sharpConst_of_le h, sharpSlope, ite_eq_left h]
    -- the difference is a square plus a product of nonnegative factors
    have h1 : 0 ≤ (e - 1) ^ 2 / 4 * ((1 - m) * (m - 1 / e)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have h2 : ((e ^ 2 - 1) / (4 * e)) ^ 2 + (e - 1) ^ 2 / (2 * e) * (x - 1)
        - ((e + 1) * m * x - e * m ^ 2 - x ^ 2)
        = (x - ((e + 1) * m - (e - 1) ^ 2 / (2 * e)) / 2) ^ 2
          + (e - 1) ^ 2 / 4 * ((1 - m) * (m - 1 / e)) := by
      field_simp
      ring
    linarith [sq_nonneg (x - ((e + 1) * m - (e - 1) ^ 2 / (2 * e)) / 2)]
  · obtain ⟨w, hw2, -, hew, hC, hS⟩ := exists_root h
    rw [hC, hS]
    have hw1 : 0 < w + 1 := by linarith
    have hw3 : 0 < w ^ 2 - 2 := by nlinarith
    rcases le_total ((w - 1) / (w + 1)) m with hm2 | hm2
    · -- the maximum over `x` is in the interior
      have h1 : 0 ≤ (w ^ 2 - 2) ^ 2 / 4 * (1 - m) * (m - (w - 1) / (w + 1)) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      have h1' : 0 ≤ (w ^ 2 - 2) * w * (w - 2) * (1 - m) / (2 * (w + 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hw3.le (by linarith)) (by linarith))
          (by linarith)) (by linarith)
      have h2 : ((w ^ 2 - 2) / (1 + w)) ^ 2 + (w ^ 2 - 2) * (w - 1) / (w + 1) * (x - 1)
          - ((e + 1) * m * x - e * m ^ 2 - x ^ 2)
          = (x - ((e + 1) * m - (w ^ 2 - 2) * (w - 1) / (w + 1)) / 2) ^ 2
            + (w ^ 2 - 2) ^ 2 / 4 * (1 - m) * (m - (w - 1) / (w + 1))
            + (w ^ 2 - 2) * w * (w - 2) * (1 - m) / (2 * (w + 1)) := by
        subst hew
        rw [add_comm 1 w]
        field_simp
        ring
      linarith [sq_nonneg (x - ((e + 1) * m - (w ^ 2 - 2) * (w - 1) / (w + 1)) / 2)]
    · -- the maximum over `x ≥ m` is at `x = m`
      have h1 : 0 ≤ (w ^ 2 - 2) * ((w - 1) / (w + 1) - m) * (x - m) :=
        mul_nonneg (mul_nonneg hw3.le (by linarith)) (by linarith)
      have h1' : 0 ≤ (w ^ 2 - 2) * (w - 1) / (w + 1) * (m - 1 / e) :=
        mul_nonneg (div_nonneg (mul_nonneg hw3.le (by linarith)) hw1.le) (by linarith)
      have h2 : ((w ^ 2 - 2) / (1 + w)) ^ 2 + (w ^ 2 - 2) * (w - 1) / (w + 1) * (x - 1)
          - ((e + 1) * m * x - e * m ^ 2 - x ^ 2)
          = (x - m) ^ 2 + (w ^ 2 - 2) * ((w - 1) / (w + 1) - m) * (x - m)
            + (w ^ 2 - 2) * (w - 1) / (w + 1) * (m - 1 / e) := by
        have h3 : w ^ 2 - 1 ≠ 0 := by nlinarith
        subst hew
        rw [add_comm 1 w]
        field_simp
        ring
      linarith [sq_nonneg (x - m)]

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q]

/-- **The extremal problem.** `ρ` is the density of the reference law and `s` is the density of the
mean law of the input, with respect to the normalised common part `Q`. -/
theorem integral_sharpConst_le {e γ : ℝ} (he : 1 ≤ e) (hγ : 0 < γ) {ρ s : Z → ℝ}
    (hρm : Measurable ρ) (hsm : Measurable s) (hρl : ∀ z, γ ≤ ρ z) (hρu : ∀ z, ρ z ≤ e * γ)
    (hsl : ∀ z, γ ≤ s z) (hsu : ∀ z, s z ≤ e * γ) (hρ1 : ∫ z, ρ z ∂Q = 1)
    (hs1 : ∫ z, s z ∂Q = 1) :
    ∫ z, ((e + 1) * γ * s z - e * γ ^ 2 - s z ^ 2) / ρ z ∂Q ≤ sharpConst e := by
  have he0 : 0 < e := by linarith
  have hbd : ∀ {f : Z → ℝ}, Measurable f → (∀ z, γ ≤ f z) → (∀ z, f z ≤ e * γ) →
      Integrable f Q := by
    intro f hf h1 h2
    refine Integrable.of_bound hf.aestronglyMeasurable (e * γ) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hγ.le.trans (h1 z))]
    exact h2 z
  have hρi := hbd hρm hρl hρu
  have hsi := hbd hsm hsl hsu
  have hdi : Integrable (fun z => s z - ρ z) Q := hsi.sub hρi
  -- the certificate at each `z`
  have hpt : ∀ z, ((e + 1) * γ * s z - e * γ ^ 2 - s z ^ 2) / ρ z
      ≤ sharpConst e * ρ z + sharpSlope e * (s z - ρ z) := by
    intro z
    have hρ0 : 0 < ρ z := hγ.trans_le (hρl z)
    have h := sharpConst_certificate (e := e) (m := γ / ρ z) (x := s z / ρ z) he
      (by rw [div_le_div_iff₀ he0 hρ0]; linarith [hρu z])
      ((div_le_one hρ0).2 (hρl z)) (div_le_div_of_nonneg_right (hsl z) hρ0.le)
    have h' := mul_le_mul_of_nonneg_right h hρ0.le
    refine le_of_eq_of_le ?_ (h'.trans_eq ?_) <;> field_simp
  have hRi : Integrable (fun z => sharpConst e * ρ z + sharpSlope e * (s z - ρ z)) Q :=
    (hρi.const_mul _).add (hdi.const_mul _)
  have hLi : Integrable (fun z => ((e + 1) * γ * s z - e * γ ^ 2 - s z ^ 2) / ρ z) Q := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (((e + 1) * γ * (e * γ) + e * γ ^ 2 + (e * γ) ^ 2) / γ) (ae_of_all _ fun z => ?_)
    have hρ0 : 0 < ρ z := hγ.trans_le (hρl z)
    have hs0 : 0 ≤ s z := hγ.le.trans (hsl z)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hρ0]
    refine div_le_div₀ (by positivity) ?_ hγ (hρl z)
    have h1 : (e + 1) * γ * s z ≤ (e + 1) * γ * (e * γ) :=
      mul_le_mul_of_nonneg_left (hsu z) (by positivity)
    have h2 : s z ^ 2 ≤ (e * γ) ^ 2 := pow_le_pow_left₀ hs0 (hsu z) 2
    have h3 : 0 ≤ (e + 1) * γ * s z := by positivity
    have h4 : 0 ≤ e * γ ^ 2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s z)]
  refine (integral_mono hLi hRi hpt).trans_eq ?_
  rw [integral_add (hρi.const_mul _) (hdi.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hsi hρi, hρ1, hs1]
  ring

/-- The value of the design with two classes of symbols, as a function of the two class means. -/
noncomputable def designValue (e a b : ℝ) : ℝ :=
  (1 - a) * (b - 1) * (a - 1 / e + e - b) / (b - a)

/-- The optimal class means. They are in the range of the design, and the value is `sharpConst e`. -/
private lemma exists_optimum {e : ℝ} (he : 1 < e) :
    ∃ a b : ℝ, 1 / e ≤ a ∧ a < 1 ∧ 1 < b ∧ b ≤ e ∧ designValue e a b = sharpConst e := by
  have he0 : 0 < e := by linarith
  have h1 : 0 < e - 1 := by linarith
  rcases le_or_gt e 3 with h | h
  · refine ⟨(1 + 1 / e - (e - 1) ^ 2 / (2 * e)) / 2, (e + 1 - (e - 1) ^ 2 / (2 * e)) / 2,
      ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ (e - 1) * (3 - e) / (4 * e) :=
        div_nonneg (mul_nonneg h1.le (by linarith)) (by positivity)
      have h2 : (1 + 1 / e - (e - 1) ^ 2 / (2 * e)) / 2 - 1 / e
          = (e - 1) * (3 - e) / (4 * e) := by field_simp; ring
      linarith
    · have : 0 < (e - 1) * (e + 1) / (4 * e) := by positivity
      have h2 : 1 - (1 + 1 / e - (e - 1) ^ 2 / (2 * e)) / 2
          = (e - 1) * (e + 1) / (4 * e) := by field_simp; ring
      linarith
    · have : 0 < (e - 1) * (e + 1) / (4 * e) := by positivity
      have h2 : (e + 1 - (e - 1) ^ 2 / (2 * e)) / 2 - 1
          = (e - 1) * (e + 1) / (4 * e) := by field_simp; ring
      linarith
    · have : 0 ≤ (e - 1) ^ 2 / (2 * e) := by positivity
      linarith
    · rw [designValue, sharpConst_of_le h]
      have h2 : (e + 1 - (e - 1) ^ 2 / (2 * e)) / 2 - (1 + 1 / e - (e - 1) ^ 2 / (2 * e)) / 2
          = (e - 1) * (e + 1) / (2 * e) := by field_simp; ring
      have h3 : (e - 1) * (e + 1) / (2 * e) ≠ 0 := by positivity
      rw [h2, div_eq_iff h3]
      field_simp
      ring
  · obtain ⟨w, hw2, -, hew, hC, -⟩ := exists_root h
    have hw3 : 0 < w ^ 2 - 2 := by nlinarith
    have hw4 : 0 < w ^ 2 - 1 := by nlinarith
    refine ⟨1 / e, (1 + (e - 1) * w) / e, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [div_lt_one he0]; exact he
    · rw [lt_div_iff₀ he0]; nlinarith
    · rw [div_le_iff₀ he0, hew]
      nlinarith [mul_nonneg hw3.le (by nlinarith : 0 ≤ w ^ 2 - w)]
    · rw [designValue, hC]
      subst hew
      have h2 : (1 + (w ^ 2 - 1 - 1) * w) / (w ^ 2 - 1) - 1 / (w ^ 2 - 1)
          = (w ^ 2 - 2) * w / (w ^ 2 - 1) := by field_simp; ring
      have h3 : (w ^ 2 - 2) * w / (w ^ 2 - 1) ≠ 0 := by positivity
      have h5 : 1 + w ≠ 0 := by linarith
      rw [h2, div_eq_iff h3]
      field_simp
      ring

/-- Rational fractions `i / k`, `j / k` of high values bring the design value above each `c < sharpConst e`. -/
theorem exists_design {e c : ℝ} (he : 1 < e) (hc : c < sharpConst e) :
    ∃ k i j : ℕ, 0 < k ∧ i ≤ k ∧ j ≤ k ∧
      1 / e + (1 - 1 / e) * (i / k) < 1 ∧ 1 < 1 + (e - 1) * (j / k : ℝ) ∧
      c < designValue e (1 / e + (1 - 1 / e) * (i / k)) (1 + (e - 1) * (j / k)) := by
  obtain ⟨a, b, ha, ha1, hb1, hb, hab⟩ := exists_optimum he
  have he0 : 0 < e := by linarith
  have hA : 0 < 1 - 1 / e := by
    rw [sub_pos, div_lt_one he0]; exact he
  have hB : 0 < e - 1 := by linarith
  -- the optimal fractions
  set p := (a - 1 / e) / (1 - 1 / e) with hp
  set q := (b - 1) / (e - 1) with hq
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hA.le
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hB.le
  have hp1 : p ≤ 1 := (div_le_one hA).2 (by linarith)
  have hq1 : q ≤ 1 := (div_le_one hB).2 (by linarith)
  have hpa : 1 / e + (1 - 1 / e) * p = a := by rw [hp, mul_div_cancel₀ _ hA.ne']; ring
  have hqb : 1 + (e - 1) * q = b := by rw [hq, mul_div_cancel₀ _ hB.ne']; ring
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : ∀ {r : ℝ}, 0 ≤ r → Tendsto (fun k : ℕ => (⌊r * k⌋₊ : ℝ) / k) atTop (𝓝 r) :=
    fun hr => (tendsto_nat_floor_mul_div_atTop hr).comp hk
  have hta : Tendsto (fun k : ℕ => 1 / e + (1 - 1 / e) * ((⌊p * k⌋₊ : ℝ) / k)) atTop (𝓝 a) := by
    have := ((hl hp0).const_mul (1 - 1 / e)).const_add (1 / e)
    rwa [hpa] at this
  have htb : Tendsto (fun k : ℕ => 1 + (e - 1) * ((⌊q * k⌋₊ : ℝ) / k)) atTop (𝓝 b) := by
    have := ((hl hq0).const_mul (e - 1)).const_add 1
    rwa [hqb] at this
  have htv := ((((hta.const_sub 1).mul (htb.sub_const 1)).mul
    (((hta.sub_const (1 / e)).add_const e).sub htb)).div (htb.sub hta) (by linarith))
  have hc' : c < (1 - a) * (b - 1) * (a - 1 / e + e - b) / (b - a) := by
    rw [← hab] at hc; exact hc
  obtain ⟨k, ⟨⟨hk1, hk2⟩, hk3⟩, hk0⟩ := (((hta.eventually_lt_const ha1).and
    (htb.eventually_const_lt hb1)).and (htv.eventually_const_lt hc')).and
      (eventually_gt_atTop 0) |>.exists
  have hfl : ∀ {r : ℝ}, r ≤ 1 → ⌊r * k⌋₊ ≤ k := fun hr =>
    Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact ⟨k, ⌊p * k⌋₊, ⌊q * k⌋₊, hk0, hfl hp1, hfl hq1, hk1, hk2, hk3⟩

end DPLean
