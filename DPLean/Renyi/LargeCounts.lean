import DPLean.Renyi.LargerGroups

/-!
# Algorithm 1 of the open problem on larger groups: the exact budget for large counts

Fix `σ, r > 0`. `DPLean.Renyi.LargerGroups` shows that the budget of Algorithm 1 is at least `1 / (4 σ²)` for each count `n ≥ 0`. This
file shows that `1 / (4 σ²)` is sufficient for each sufficiently large `n` (`algOne_budget_eventually`). So the least budget for the change
between the counts `n` and `n + 1`, in both directions, is `1 / (4 σ²)` (`algOne_budget_isLeast`). This is `ρ / 2`, where
`ρ = 1 / (2 σ²)` is the budget of the first draw alone. So for a large count the second noise gains the factor `2`, and no more.

The threshold for "sufficiently large" depends on `σ` and `r`. The proof does not give a useful value for it. The theorems do not give the
least budget for small counts.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean

/-! ### The distance from the mean on a hyperbola -/

/-- Each point of a hyperbola has a partner `(w, v)` with `|v| ≤ w` that is not farther from `(a, b)`. -/
private lemma exists_partner {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (X Y : ℝ) :
    ∃ w v : ℝ, w * v = X * Y ∧ |v| ≤ w ∧
      (w - a) ^ 2 + (v - b) ^ 2 ≤ (X - a) ^ 2 + (Y - b) ^ 2 ∧
      ((w = X ∧ v = Y) ∨ (w = -X ∧ v = -Y) ∨ (w = Y ∧ v = X) ∨ (w = -Y ∧ v = -X)) := by
  rcases le_total |Y| |X| with h | h
  · rcases le_total 0 X with hX | hX
    · rw [abs_of_nonneg hX] at h
      exact ⟨X, Y, rfl, h, le_rfl, by simp⟩
    · rw [abs_of_nonpos hX] at h
      refine ⟨-X, -Y, by ring, by rwa [abs_neg], ?_, by simp⟩
      have := abs_le.1 h
      nlinarith [mul_nonneg hb (by linarith : 0 ≤ -X + -Y), mul_nonneg (sub_nonneg.2 hab)
        (by linarith : 0 ≤ -X)]
  · rcases le_total 0 Y with hY | hY
    · rw [abs_of_nonneg hY] at h
      refine ⟨Y, X, by ring, h, ?_, by simp⟩
      have := abs_le.1 h
      nlinarith [mul_nonneg (sub_nonneg.2 hab) (by linarith : 0 ≤ Y - X)]
    · rw [abs_of_nonpos hY] at h
      refine ⟨-Y, -X, by ring, by rwa [abs_neg], ?_, by simp⟩
      have := abs_le.1 h
      nlinarith [mul_nonneg (by linarith : 0 ≤ a + b) (by linarith : 0 ≤ -Y + -X)]

/-- A stationary point of the distance on the hyperbola `x y = z`. -/
private lemma exists_stationary {a b z : ℝ} (hb : 0 ≤ b) (hab : b < a) (hz : 1 ≤ |z|) :
    ∃ x y : ℝ, 1 < x ∧ |y| < x ∧ x * y = z ∧ x * (x - a) = y * (y - b) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √|z| := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 hz
  have hs2 : s * s = |z| := by rw [hs]; exact Real.mul_self_sqrt (abs_nonneg z)
  have hs0 : 0 < s := by linarith
  let g : ℝ → ℝ := fun x => x * (x - a) - z / x * (z / x - b)
  have hle : s ≤ s + a + b := by linarith
  have hcont : ContinuousOn g (Set.Icc s (s + a + b)) := by
    have h0 : ∀ x ∈ Set.Icc s (s + a + b), x ≠ 0 := fun x hx => by
      exact (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have h1 : ContinuousOn (fun x : ℝ => z / x) (Set.Icc s (s + a + b)) :=
      continuousOn_const.div continuousOn_id h0
    exact ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const))).sub
      (h1.mul (h1.sub continuousOn_const))
  have habs : ∀ x, s ≤ x → |z / x| ≤ s := by
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0, ← hs2]
    gcongr
  have hgs : g s < 0 := by
    have h2 : z / s * (z / s) = s * s := by
      have : z * z = (s * s) * (s * s) := by rw [hs2, ← abs_mul_abs_self z]
      field_simp
      nlinarith
    have h3 := abs_le.1 (habs s le_rfl)
    simp only [g]
    nlinarith [mul_le_mul_of_nonneg_left h3.2 hb, mul_pos hs0 (sub_pos.2 hab)]
  have hgM : 0 < g (s + a + b) := by
    have h3 := habs (s + a + b) hle
    have h4 : z / (s + a + b) * (z / (s + a + b) - b) ≤ s * (s + b) := by
      have h5 := abs_le.1 h3
      nlinarith [abs_mul_abs_self (z / (s + a + b)), abs_nonneg (z / (s + a + b))]
    simp only [g]
    nlinarith [mul_pos (by linarith : 0 < a) hs0]
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hle hcont (Set.mem_Icc.2 ⟨hgs.le, hgM.le⟩)
  have hxs : s < x := lt_of_le_of_ne hx.1 (fun h => by rw [← h] at hgx; exact hgs.ne hgx)
  have hx0 : 0 < x := by linarith
  refine ⟨x, z / x, by linarith, (habs x hx.1).trans_lt hxs, by field_simp, ?_⟩
  simp only [g] at hgx
  linarith

/-- The distance on the hyperbola around a stationary point. -/
private lemma stationary_identity {a b x y w : ℝ} (hx : x ≠ 0) (hw : w ≠ 0)
    (hst : x * (x - a) = y * (y - b)) :
    (w - a) ^ 2 + (x * y / w - b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 + (w - x) ^ 2
      + (x * y / w - y) ^ 2 + 2 * (x * (x - a)) * ((w - x) ^ 2 / (w * x)) := by
  have h1 : (w - a) ^ 2 + (x * y / w - b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 + (w - x) ^ 2
      + (x * y / w - y) ^ 2 + 2 * (w - x) * (x - a) - 2 * ((w - x) / w) * (y * (y - b)) := by
    field_simp
    ring
  rw [h1, ← hst]
  field_simp
  ring

/-- From the stationary point `x` to the point `w`, the squared distance increases by at least `(w - x)² / 2`. -/
private lemma stationary_lower {a b x y w : ℝ} (ha : b ^ 2 / 4 + b ^ 2 ≤ a)
    (hx : 1 < x) (hw : 1 ≤ w) (hst : x * (x - a) = y * (y - b)) :
    (x - a) ^ 2 + (y - b) ^ 2 + (w - x) ^ 2 / 2 ≤ (w - a) ^ 2 + (x * y / w - b) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : -(b ^ 2 / 4) ≤ x * (x - a) := by
    rw [hst]
    nlinarith [sq_nonneg (y - b / 2)]
  have h2 : b ^ 2 ≤ x := by
    by_contra h
    push Not at h
    nlinarith
  have h3 : -(1 / 2) * (w - x) ^ 2 ≤ 2 * (x * (x - a)) * ((w - x) ^ 2 / (w * x)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h4 : b ^ 2 ≤ w * x := by nlinarith
    nlinarith [sq_nonneg (w - x), mul_nonneg (sq_nonneg (w - x)) (sub_nonneg.2 h4),
      mul_nonneg (sq_nonneg (w - x)) (by linarith : 0 ≤ x * (x - a) + b ^ 2 / 4)]
  rw [stationary_identity hx0.ne' hw0.ne' hst]
  nlinarith [sq_nonneg (x * y / w - y), sq_nonneg (w - x)]

/-- On `[x, x + 1]` the squared distance increases by at most `4`. -/
private lemma stationary_upper {a b x y w : ℝ} (ha : 0 ≤ a) (hx : 1 < x) (hy : |y| < x)
    (hw : x ≤ w) (hw1 : w ≤ x + 1) (hst : x * (x - a) = y * (y - b)) :
    (w - a) ^ 2 + (x * y / w - b) ^ 2 ≤ (x - a) ^ 2 + (y - b) ^ 2 + 4 := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : (w - x) ^ 2 ≤ 1 := by nlinarith
  have h2 : (x * y / w - y) ^ 2 ≤ 1 := by
    have h3 : x * y / w - y = y / w * (x - w) := by field_simp
    have h4 : (y / w) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      nlinarith [abs_le.1 hy.le]
    rw [h3, mul_pow]
    nlinarith [sq_nonneg (y / w), sq_nonneg (x - w)]
  have h3 : 2 * (x * (x - a)) * ((w - x) ^ 2 / (w * x)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h5 : x * (x - a) ≤ w * x := by nlinarith
    have h6 : 0 < w * x := by positivity
    rcases le_total 0 (x * (x - a)) with h | h
    · nlinarith [mul_le_mul h5 h1 (sq_nonneg _) h6.le]
    · nlinarith [mul_nonneg (neg_nonneg.2 h) (sq_nonneg (w - x))]
  rw [stationary_identity hx0.ne' hw0.ne' hst]
  linarith

/-- The first coordinate of the stationary point uses strictly less than the fraction `1 / √2` of the distance. -/
private lemma stationary_gap {a b x y L R : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hab : 2 * b ≤ a)
    (haL : L ≤ a) (hRL : L ≤ R) (hR : R ^ 2 = (x - a) ^ 2 + (y - b) ^ 2)
    (hx : 1 < x) (hy : |y| < x) (hst : x * (x - a) = y * (y - b)) :
    √2 * |x - a| + L / 64 ≤ R := by
  have hx0 : 0 < x := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = |x - a| := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = |y - b| := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = |y| := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ abs_nonneg _
  have hβ0 : 0 ≤ β := hβ ▸ abs_nonneg _
  have hu0 : 0 ≤ u := hu ▸ abs_nonneg _
  have h1 : x * α = u * β := by
    rw [hα, hβ, hu, ← abs_mul, ← hst, abs_mul, abs_of_pos hx0]
  have h2 : R ^ 2 = α ^ 2 + β ^ 2 := by rw [hα, hβ, sq_abs, sq_abs, hR]
  have hux : u < x := hu ▸ hy
  have h3 : x * (a / 2) ≤ x ^ 2 - u ^ 2 := by
    have h4 : x ^ 2 - u ^ 2 = a * x - b * y := by rw [hu, sq_abs]; linarith
    rw [h4]
    have h5 := (abs_le.1 hy.le).2
    have h6 := mul_le_mul_of_nonneg_right (by linarith : b ≤ a / 2) hx0.le
    linarith [mul_le_mul_of_nonneg_left h5 hb]
  have hαβ : α ≤ β := by
    by_contra h
    push Not at h
    have h4 := mul_lt_mul_of_pos_left h hx0
    have h5 := mul_le_mul_of_nonneg_right hux.le hβ0
    linarith
  have hαR : α ≤ R := by nlinarith only [h2, hα0, hR0, sq_nonneg β]
  have hxR : x ≤ a + R := by
    have := le_abs_self (x - a)
    linarith
  have h5 : R ^ 2 / 2 ≤ β ^ 2 := by nlinarith only [h2, hα0, hαβ]
  -- `β² - α² ≥ R L / 8`
  have h6 : R * L / 8 ≤ β ^ 2 - α ^ 2 := by
    have h7 : x ^ 2 * (β ^ 2 - α ^ 2) = (x ^ 2 - u ^ 2) * β ^ 2 := by
      have : (x * α) ^ 2 = (u * β) ^ 2 := by rw [h1]
      linear_combination -this
    have ha0 : 0 < a := by linarith
    have h8 : x * (a / 2) * (R ^ 2 / 2) ≤ x ^ 2 * (β ^ 2 - α ^ 2) := by
      rw [h7]
      exact mul_le_mul h3 h5 (by positivity) (le_trans (by positivity) h3)
    have h9 : a * R ^ 2 / 4 ≤ x * (β ^ 2 - α ^ 2) := by
      refine le_of_mul_le_mul_left (a := x) ?_ hx0
      linarith only [h8]
    have h10 : x * (R * L / 8) ≤ a * R ^ 2 / 4 := by
      have h11 : (a + R) * L ≤ 2 * (a * R) := by
        linarith only [mul_le_mul_of_nonneg_left haL hR0.le, mul_le_mul_of_nonneg_left hRL ha0.le]
      have h12 : x * L ≤ (a + R) * L := by gcongr
      have h13 := mul_le_mul_of_nonneg_left (h12.trans h11) hR0.le
      linarith only [h13]
    exact le_of_mul_le_mul_left (h10.trans h9) hx0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = √2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg 2
  have hS2 : S * S = 2 := by rw [hS]; exact Real.mul_self_sqrt (by norm_num)
  have hS3 : S ≤ 2 := by nlinarith only [hS0, hS2]
  have h13 : (S * α + L / 64) ^ 2 ≤ R ^ 2 := by
    have h14 : (S * α + L / 64) ^ 2 = 2 * α ^ 2 + S * α * (L / 32) + (L / 64) ^ 2 := by
      linear_combination α ^ 2 * hS2
    have h15 : S * α * (L / 32) ≤ 2 * R * (L / 32) := by gcongr
    have h16 : L * L ≤ R * L := by gcongr
    rw [h14]
    linarith
  rw [← hα, ← hS]
  exact le_of_sq_le_sq h13 hR0.le

/-! ### The density of the product -/

/-- The Gaussian density in the plane with the mean `(a, b)`, without the factor `1 / (2 π)`. -/
private noncomputable def gE (a b : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((p.1 - a) ^ 2 + (p.2 - b) ^ 2) / 2))

/-- The part of the plane with `|y| ≤ x`. -/
private def cone : Set (ℝ × ℝ) := {p | |p.2| ≤ p.1}

/-- The density of the product of the coordinates for a density `h` in the plane. -/
private noncomputable def fib (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, h (x, z / x) * ENNReal.ofReal |x⁻¹|

private lemma measurable_gE (a b : ℝ) : Measurable (gE a b) := by
  unfold gE
  fun_prop

private lemma measurableSet_cone : MeasurableSet cone :=
  measurableSet_le (by fun_prop) (by fun_prop)

private lemma measurable_fib {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) : Measurable (fib h) := by
  have h1 : Measurable fun q : ℝ × ℝ => h (q.2, q.1 / q.2) * ENNReal.ofReal |q.2⁻¹| := by fun_prop
  exact h1.lintegral_prod_right'

/-- The law of the product of the coordinates has the density `fib h`. -/
private lemma setLIntegral_fib {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ z in S, fib h z = ∫⁻ p : ℝ × ℝ, (S.indicator 1 (p.1 * p.2) : ℝ≥0∞) * h p := by
  have hind : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hS
  have hm : Measurable fun q : ℝ × ℝ => S.indicator (1 : ℝ → ℝ≥0∞) q.2 * (h (q.1, q.2 / q.1) * ENNReal.ofReal |q.1⁻¹|) := by
    fun_prop
  calc ∫⁻ z in S, fib h z = ∫⁻ z, ∫⁻ x, S.indicator (1 : ℝ → ℝ≥0∞) z * (h (x, z / x) * ENNReal.ofReal |x⁻¹|) := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        by_cases hz : z ∈ S <;> simp [hz, fib]
    _ = ∫⁻ x, ∫⁻ z, S.indicator (1 : ℝ → ℝ≥0∞) z * (h (x, z / x) * ENNReal.ofReal |x⁻¹|) :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ = ∫⁻ x, ∫⁻ y, S.indicator (1 : ℝ → ℝ≥0∞) (x * y) * h (x, y) := by
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx
        have hx0 : x ≠ 0 := hx
        have h1 : ∀ y, S.indicator (1 : ℝ → ℝ≥0∞) (x * y) * h (x, y) =
            (fun z => S.indicator (1 : ℝ → ℝ≥0∞) z * h (x, z / x)) (x * y) := fun y => by
          simp [hx0]
        simp_rw [h1]
        rw [← lintegral_map (f := fun z => S.indicator (1 : ℝ → ℝ≥0∞) z * h (x, z / x)) (by fun_prop)
          (measurable_const_mul x), Real.map_volume_mul_left hx0, lintegral_smul_measure, smul_eq_mul, mul_comm,
          ← lintegral_mul_const _ (by fun_prop)]
        simp_rw [mul_assoc]
    _ = _ := by
        rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]

/-- The part of the plane with `|y| ≤ x` gives at least one quarter of the density. -/
private lemma fib_le_cone {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    ∀ᵐ z, fib (gE a b) z ≤ 4 * fib (cone.indicator (gE a b)) z := by
  have hmE := measurable_gE a b
  have hmC : Measurable (cone.indicator (gE a b)) := hmE.indicator measurableSet_cone
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_fib hmE) fun S hS _ => ?_
  have hind : Measurable (S.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hS
  rw [lintegral_const_mul _ (measurable_fib hmC), setLIntegral_fib hmE hS, setLIntegral_fib hmC hS]
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ≥0∞,
      F = fun p => (S.indicator 1 (p.1 * p.2) : ℝ≥0∞) * cone.indicator (gE a b) p := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; fun_prop
  have h1 : ∀ p : ℝ × ℝ, (S.indicator 1 (p.1 * p.2) : ℝ≥0∞) * gE a b p ≤
      F p + F (-p) + F p.swap + F (-p.swap) := by
    rintro ⟨X, Y⟩
    obtain ⟨w, v, h2, h3, h4, h5⟩ := exists_partner hb hab X Y
    have h6 : (S.indicator 1 (X * Y) : ℝ≥0∞) * gE a b (X, Y) ≤ F (w, v) := by
      have h7 : (w, v) ∈ cone := h3
      simp only [hF, h2, Set.indicator_of_mem h7, gE]
      gcongr
    refine h6.trans ?_
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [add_assoc, add_assoc]
      exact le_self_add
    · rw [add_assoc, add_right_comm]
      exact le_add_self (a := F (-X, -Y))
    · rw [add_right_comm]
      exact le_add_self (a := F (w, v))
    · exact le_add_self (a := F (-Y, -X))
  have h2 : ∫⁻ p, F (-p) = ∫⁻ p, F p := lintegral_neg_eq_self F
  have h3 : ∀ G : ℝ × ℝ → ℝ≥0∞, ∫⁻ p : ℝ × ℝ, G p.swap = ∫⁻ p, G p := fun G => by
    rw [Measure.volume_eq_prod, lintegral_prod_swap]
  calc _ ≤ ∫⁻ p, F p + F (-p) + F p.swap + F (-p.swap) := lintegral_mono h1
    _ = 4 * ∫⁻ p, F p := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
          h3 (fun p => F (-p)), h3 F, h2]
        ring
    _ = _ := by rw [hF]

/-- The law of the product of two independent Gaussian variables with the means `a`, `b` and the variance `1`. -/
private noncomputable def prodLaw (a b : ℝ) : Measure ℝ :=
  ((gaussianReal a 1).prod (gaussianReal b 1)).map fun p : ℝ × ℝ => p.1 * p.2

private instance (a b : ℝ) : IsProbabilityMeasure (prodLaw a b) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma gaussian_prod_eq (a b : ℝ) : (gaussianReal a 1).prod (gaussianReal b 1) =
    ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure (ℝ × ℝ)).withDensity (gE a b) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← withDensity_smul _ (measurable_gE a b), Measure.volume_eq_prod]
  congr 1
  funext p
  simp only [gaussianPDF, gaussianPDFReal, gE, Pi.smul_apply, smul_eq_mul, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h2 : -((p.1 - a) ^ 2 + (p.2 - b) ^ 2) / 2 = -(p.1 - a) ^ 2 / 2 + -(p.2 - b) ^ 2 / 2 := by ring
  rw [h2, Real.exp_add, ← h1]
  ring

private lemma prodLaw_eq (a b : ℝ) :
    prodLaw a b = ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.withDensity (fib (gE a b)) := by
  rw [prodLaw, gaussian_prod_eq, Measure.map_smul]
  swap
  · exact (measurable_fst.mul measurable_snd).aemeasurable
  congr 1
  ext S hS
  have hT : MeasurableSet ((fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' S) := measurable_fst.mul measurable_snd hS
  rw [Measure.map_apply (by fun_prop) hS, withDensity_apply _ hS, setLIntegral_fib (measurable_gE a b) hS,
    withDensity_apply _ hT, ← lintegral_indicator hT]
  refine lintegral_congr fun p => ?_
  by_cases hp : p.1 * p.2 ∈ S <;> simp [hp, Set.indicator]

/-! ### Two-sided bounds for the densities -/

/-- A Gaussian integral with a linear factor. -/
private lemma exists_gauss_const : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ,
    ∫⁻ w, ENNReal.ofReal ((1 + |w - x|) * Real.exp (-(w - x) ^ 2 / 4)) ≤ ENNReal.ofReal K := by
  have h1 : Integrable fun v : ℝ => 4 * Real.exp (-(1 / 8) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
  refine ⟨max 1 (∫ v : ℝ, 4 * Real.exp (-(1 / 8) * v ^ 2)), le_max_left _ _, fun x => ?_⟩
  rw [lintegral_sub_right_eq_self (fun v : ℝ => ENNReal.ofReal ((1 + |v|) * Real.exp (-v ^ 2 / 4))) x]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun v => by positivity)]
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  have h2 : 1 + |v| ≤ 4 * Real.exp (v ^ 2 / 8) := by
    have h3 := Real.add_one_le_exp (v ^ 2 / 8)
    nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  calc (1 + |v|) * Real.exp (-v ^ 2 / 4) ≤ 4 * Real.exp (v ^ 2 / 8) * Real.exp (-v ^ 2 / 4) := by gcongr
    _ = 4 * Real.exp (-(1 / 8) * v ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- A point of the cone on the hyperbola `w v = z`. -/
private lemma cone_fiber {z w : ℝ} (h : (w, z / w) ∈ cone) (hw : w ≠ 0) :
    0 < w ∧ |z| ≤ w ^ 2 := by
  have h1 : |z / w| ≤ w := h
  have h2 : 0 < w := lt_of_le_of_ne ((abs_nonneg _).trans h1) hw.symm
  rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at h1
  exact ⟨h2, by nlinarith⟩

/-- Upper bound for the density at `|z| ≥ 1`. -/
private lemma fib_cone_upper {K : ℝ} (hK : ∀ x : ℝ,
    ∫⁻ w, ENNReal.ofReal ((1 + |w - x|) * Real.exp (-(w - x) ^ 2 / 4)) ≤ ENNReal.ofReal K)
    {a b x y : ℝ} (ha : b ^ 2 / 4 + b ^ 2 ≤ a) (hx : 1 < x) (hz : 1 ≤ |x * y|)
    (hst : x * (x - a) = y * (y - b)) :
    fib (cone.indicator (gE a b)) (x * y) ≤
      ENNReal.ofReal (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2) / x * K) := by
  have hx0 : 0 < x := by linarith
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (hK x) _)
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun w => ?_
  by_cases hw : w = 0
  · simp [hw]
  by_cases hc : (w, x * y / w) ∈ cone
  swap
  · simp [hc]
  obtain ⟨hw0, hw2⟩ := cone_fiber hc hw
  have hw1 : 1 ≤ w := by nlinarith
  rw [Set.indicator_of_mem hc, gE, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := stationary_lower ha hx hw1 hst
  have h2 : |w⁻¹| ≤ (1 + |w - x|) / x := by
    rw [abs_of_pos (by positivity), inv_eq_one_div, div_le_div_iff₀ hw0 hx0]
    have := neg_abs_le (w - x)
    nlinarith [abs_nonneg (w - x)]
  calc Real.exp (-((w - a) ^ 2 + (x * y / w - b) ^ 2) / 2) * |w⁻¹|
      ≤ Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2 + -(w - x) ^ 2 / 4) * ((1 + |w - x|) / x) := by
        gcongr
        linarith
    _ = _ := by
        rw [Real.exp_add]
        ring

/-- Lower bound for the density of the neighbour. -/
private lemma fib_lower {d a a' b x y : ℝ} (ha : 0 ≤ a) (hd : |a' - a| ≤ d) (hx : 1 < x) (hy : |y| < x)
    (hst : x * (x - a) = y * (y - b)) :
    ENNReal.ofReal (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2 - (d * |x - a| + d + d ^ 2 / 2 + 2)) / (x + 1)) ≤
      fib (gE a' b) (x * y) := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have h1 : ∀ w ∈ Set.Icc x (x + 1),
      ENNReal.ofReal (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2 - (d * |x - a| + d + d ^ 2 / 2 + 2)) / (x + 1)) ≤
        gE a' b (w, x * y / w) * ENNReal.ofReal |w⁻¹| := by
    rintro w ⟨hw1, hw2⟩
    have hw0 : 0 < w := by linarith
    rw [gE, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := stationary_upper ha hx hy hw1 hw2 hst
    have h3 : (w - a') ^ 2 ≤ (w - a) ^ 2 + 2 * d * (|x - a| + 1) + d ^ 2 := by
      have h4 : (w - a') ^ 2 = (w - a) ^ 2 - 2 * ((a' - a) * (w - a)) + (a' - a) ^ 2 := by ring
      have h5 : |w - a| ≤ |x - a| + 1 := by
        have := abs_add_le (w - x) (x - a)
        rw [abs_of_nonneg (by linarith : 0 ≤ w - x)] at this
        rw [show w - a = w - x + (x - a) by ring]
        linarith
      have h6 : |(a' - a) * (w - a)| ≤ d * (|x - a| + 1) := by
        rw [abs_mul]
        gcongr
      have h7 : (a' - a) ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith [abs_le.1 hd]) (abs_le.1 hd).2
      have h8 := neg_abs_le ((a' - a) * (w - a))
      rw [h4]
      linarith
    rw [div_eq_mul_inv, abs_of_pos (inv_pos.2 hw0)]
    gcongr
    simp only
    linarith
  calc _ = ∫⁻ _ in Set.Icc x (x + 1), ENNReal.ofReal (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2
          - (d * |x - a| + d + d ^ 2 / 2 + 2)) / (x + 1)) := by
        rw [setLIntegral_const, Real.volume_Icc]
        simp
    _ ≤ ∫⁻ w in Set.Icc x (x + 1), gE a' b (w, x * y / w) * ENNReal.ofReal |w⁻¹| :=
        setLIntegral_mono' measurableSet_Icc h1
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The ratio of the densities for `|z| ≥ 1`**: it is bounded, or it is at most `e^(q H)` with `q = d / √2` and the distance `H` of
a generating pair from the mean. -/
private lemma ratio_outer {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) : ∃ C A : ℝ, 1 ≤ C ∧ ∀ a a' : ℝ, A ≤ a → |a' - a| ≤ d →
    ∀ X Y : ℝ, 1 ≤ |X * Y| →
      4 * fib (cone.indicator (gE a b)) (X * Y) ≤
        ENNReal.ofReal (max C (Real.exp (d / √2 * √((X - a) ^ 2 + (Y - b) ^ 2)))) * fib (gE a' b) (X * Y) := by
  obtain ⟨K, hK1, hK⟩ := exists_gauss_const
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 8 * K * Real.exp (d + d ^ 2 / 2 + 2) := ⟨_, rfl⟩
  have hC₂1 : 1 ≤ C₂ := by
    have : 1 ≤ Real.exp (d + d ^ 2 / 2 + 2) := Real.one_le_exp (by positivity)
    rw [hC₂]
    nlinarith
  have hs2 : 0 < √(2 : ℝ) := by positivity
  -- the distance from which the gap covers the constant
  obtain ⟨L, hL⟩ : ∃ L, L = 64 * √2 * Real.log C₂ / d + 1 := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂1
  have hL0 : 0 < L := by rw [hL]; positivity
  refine ⟨C₂ * Real.exp (d * L), max (b ^ 2 / 4 + b ^ 2) (max (2 * b + 1) L), ?_, ?_⟩
  · have : 1 ≤ Real.exp (d * L) := Real.one_le_exp (by positivity)
    nlinarith
  intro a a' ha haa' X Y hXY
  have ha1 : b ^ 2 / 4 + b ^ 2 ≤ a := (le_max_left _ _).trans ha
  have ha2 : 2 * b + 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha3 : L ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  obtain ⟨x, y, hx, hy, hxy, hst⟩ := exists_stationary (a := a) hb (by linarith) hXY
  have hx0 : 0 < x := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = √((x - a) ^ 2 + (y - b) ^ 2) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  -- the stationary point is nearest
  have hRH : R ≤ √((X - a) ^ 2 + (Y - b) ^ 2) := by
    obtain ⟨w, v, h1, h2, h3, -⟩ := exists_partner hb (by linarith : b ≤ a) X Y
    rw [hR]
    refine Real.sqrt_le_sqrt (le_trans ?_ h3)
    have hw0 : 0 ≤ w := (abs_nonneg _).trans h2
    have hw1 : 1 ≤ w := by
      rw [← h1, abs_mul, abs_of_nonneg hw0] at hXY
      nlinarith
    have h4 := stationary_lower ha1 hx hw1 hst
    have h5 : x * y / w = v := by
      rw [hxy, ← h1]
      field_simp
    rw [h5] at h4
    nlinarith [sq_nonneg (w - x)]
  -- the ratio in terms of the stationary point
  have h1 : 4 * fib (cone.indicator (gE a b)) (X * Y) ≤
      ENNReal.ofReal (C₂ * Real.exp (d * |x - a|)) * fib (gE a' b) (X * Y) := by
    have hu := fib_cone_upper hK ha1 hx (by rwa [hxy]) hst
    have hl := fib_lower (d := d) (a' := a') (by linarith) haa' hx hy hst
    rw [hxy] at hu hl
    refine le_trans ?_ (mul_le_mul_right hl _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2) / x * K) := by
          rw [show ENNReal.ofReal 4 = 4 by simp]
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : C₂ * Real.exp (d * |x - a|) * (Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2
              - (d * |x - a| + d + d ^ 2 / 2 + 2)) / (x + 1)) =
              8 * K * Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2) / (x + 1) := by
            rw [hC₂, Real.exp_sub, show d * |x - a| + d + d ^ 2 / 2 + 2 =
              (d + d ^ 2 / 2 + 2) + d * |x - a| by ring, Real.exp_add _ (d * |x - a|)]
            field_simp
          rw [h2, ← mul_div_right_comm, ← mul_div_assoc, div_le_div_iff₀ hx0 (by linarith)]
          have h3 : 0 < Real.exp (-((x - a) ^ 2 + (y - b) ^ 2) / 2) * K := by positivity
          nlinarith
  refine h1.trans ?_
  gcongr
  rcases le_total R L with hRL | hRL
  · refine le_max_of_le_left ?_
    have h2 : |x - a| ≤ R := by
      rw [hR, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y - b)])
    gcongr
    exact h2.trans hRL
  · refine le_max_of_le_right ?_
    have h2 := stationary_gap hb hL0 (by linarith) ha3 hRL hR2 hx hy hst
    rw [← Real.exp_log (by linarith : 0 < C₂), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc Real.log C₂ + d * |x - a| ≤ d / √2 * (√2 * |x - a| + L / 64) := by
          have h3 : d / √2 * (√2 * |x - a| + L / 64) = d * |x - a| + Real.log C₂ + d / √2 / 64 := by
            rw [hL]
            field_simp
            ring
          have h4 : 0 ≤ d / √2 / 64 := by positivity
          rw [h3]
          linarith
      _ ≤ d / √2 * R := by gcongr
      _ ≤ _ := by gcongr

/-- **Logarithmic upper bounds for `0 < |z| < 1`**, for the ratio of the densities and for the density. By `fib_le_cone` the left side
is an upper bound for the density. -/
private lemma ratio_inner {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ a a' : ℝ, 1 ≤ a → 1 ≤ a' → |a' - a| ≤ d → ∀ z : ℝ, z ≠ 0 → |z| < 1 →
      4 * fib (cone.indicator (gE a b)) z ≤ ENNReal.ofReal (C * (1 - Real.log z)) * fib (gE a' b) z ∧
      4 * fib (cone.indicator (gE a b)) z ≤ ENNReal.ofReal (C * (1 - Real.log z)) := by
  obtain ⟨K, hK1, hK⟩ := exists_gauss_const
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((1 + (1 + b) ^ 2) / 2) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  refine ⟨4 * (K + 2) * (2 + d) * E, ?_, ?_⟩
  · have h1 : 1 ≤ 4 * (K + 2) * (2 + d) := by nlinarith
    nlinarith
  intro a a' ha ha' haa' z hz hz1
  have hz0 : 0 < |z| := abs_pos.2 hz
  have ha0 : 0 < a := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = - Real.log z := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM, ← Real.log_abs]
    exact neg_nonneg.2 (Real.log_nonpos hz0.le hz1.le)
  have hM1 : 1 - Real.log z = 1 + M := by rw [hM]; ring
  rw [hM1]
  -- the integral of `1 / w` on `[|z|, 1]`
  have hinv : ∫⁻ w in Set.Icc |z| 1, ENNReal.ofReal w⁻¹ = ENNReal.ofReal M := by
    have h1 : IntegrableOn (fun w : ℝ => w⁻¹) (Set.Icc |z| 1) :=
      (continuousOn_inv₀.mono fun w hw => (hz0.trans_le hw.1).ne').integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_iff' measurableSet_Icc).2
      (ae_of_all _ fun w hw => inv_nonneg.2 (hz0.le.trans hw.1)))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz1.le, integral_inv_of_pos hz0 one_pos,
      hM, one_div, Real.log_inv, Real.log_abs]
  have hupper : fib (cone.indicator (gE a b)) z ≤ ENNReal.ofReal ((K + 2) * (1 + M) / a) := by
    have h1 : ∀ w : ℝ, cone.indicator (gE a b) (w, z / w) * ENNReal.ofReal |w⁻¹| ≤
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal ((1 + |w - a|) * Real.exp (-(w - a) ^ 2 / 4)) +
        (Set.Icc |z| 1).indicator (fun w => ENNReal.ofReal (2 / a) * ENNReal.ofReal w⁻¹) w := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      by_cases hc : (w, z / w) ∈ cone
      swap
      · simp [hc]
      obtain ⟨hw0, hw2⟩ := cone_fiber hc hw
      rw [Set.indicator_of_mem hc, gE, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 hw0)]
      rcases le_total 1 w with hw1 | hw1
      · refine le_add_right ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : w⁻¹ ≤ a⁻¹ * (1 + |w - a|) := by
          rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hw0 ha0]
          have := neg_abs_le (w - a)
          nlinarith [abs_nonneg (w - a)]
        have h3 : Real.exp (-((w - a) ^ 2 + (z / w - b) ^ 2) / 2) ≤ Real.exp (-(w - a) ^ 2 / 4) :=
          Real.exp_le_exp.2 (by nlinarith [sq_nonneg (w - a), sq_nonneg (z / w - b)])
        calc _ ≤ Real.exp (-(w - a) ^ 2 / 4) * (a⁻¹ * (1 + |w - a|)) := by gcongr
          _ = _ := by ring
      · have hw3 : w ∈ Set.Icc |z| 1 := ⟨by nlinarith, hw1⟩
        refine le_add_left ?_
        rw [Set.indicator_of_mem hw3, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        have h3 : Real.exp (-((w - a) ^ 2 + (z / w - b) ^ 2) / 2) ≤ Real.exp (-((a - 1) ^ 2 / 2)) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith [sq_nonneg (z / w - b), mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 ha)]
        refine h3.trans ?_
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) ha0]
        have h4 := Real.add_one_le_exp ((a - 1) ^ 2 / 2)
        nlinarith [sq_nonneg (a - 3 / 2)]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_indicator measurableSet_Icc,
      lintegral_const_mul _ (by fun_prop), hinv]
    calc _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal K + ENNReal.ofReal (2 / a) * ENNReal.ofReal M := by
          gcongr
          exact hK a
      _ = ENNReal.ofReal (a⁻¹ * K + 2 / a * M) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ ha0]
          have h5 : (a⁻¹ * K + 2 / a * M) * a = K + 2 * M := by field_simp
          rw [h5]
          nlinarith
  have hlower : ENNReal.ofReal (E⁻¹ / (a' + 1)) ≤ fib (gE a' b) z := by
    have h1 : ∀ w ∈ Set.Icc a' (a' + 1),
        ENNReal.ofReal (E⁻¹ / (a' + 1)) ≤ gE a' b (w, z / w) * ENNReal.ofReal |w⁻¹| := by
      rintro w ⟨hw1, hw2⟩
      have hw0 : 0 < w := by linarith
      rw [gE, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (inv_pos.2 hw0), hE, ← Real.exp_neg, div_eq_mul_inv]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      simp only
      have h2 : |z / w| ≤ 1 := by
        rw [abs_div, abs_of_pos hw0, div_le_one hw0]
        linarith
      have h3 : (z / w - b) ^ 2 ≤ (1 + b) ^ 2 := by
        have := abs_le.1 h2
        exact sq_le_sq' (by linarith) (by linarith)
      have h4 : (w - a') ^ 2 ≤ 1 := by nlinarith
      linarith
    calc _ = ∫⁻ _ in Set.Icc a' (a' + 1), ENNReal.ofReal (E⁻¹ / (a' + 1)) := by
          rw [setLIntegral_const, Real.volume_Icc]
          simp
      _ ≤ ∫⁻ w in Set.Icc a' (a' + 1), gE a' b (w, z / w) * ENNReal.ofReal |w⁻¹| :=
          setLIntegral_mono' measurableSet_Icc h1
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h4 : 4 * fib (cone.indicator (gE a b)) z ≤ ENNReal.ofReal (4 * ((K + 2) * (1 + M) / a)) := by
    rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by simp]
    gcongr
  have hpos : 0 ≤ (K + 2) * (1 + M) := by positivity
  constructor
  · refine h4.trans (le_trans ?_ (mul_le_mul_right hlower _))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : a' + 1 ≤ (2 + d) * a := by nlinarith [(abs_le.1 haa').2]
    have h6 : 4 * (K + 2) * (2 + d) * E * (1 + M) * (E⁻¹ / (a' + 1)) =
        4 * ((K + 2) * (1 + M)) * (2 + d) / (a' + 1) := by
      field_simp
    rw [h6, ← mul_div_assoc, div_le_div_iff₀ ha0 (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h5 hpos]
  · refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 : (K + 2) * (1 + M) / a ≤ (K + 2) * (1 + M) := div_le_self hpos ha
    have h8 : 1 ≤ (2 + d) * E := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hpos]

/-! ### Moments of the bounds -/

/-- The exponential moment of the distance of a Gaussian point in the plane from its mean. -/
private lemma gauss_norm_moment : ∃ K : ℝ, 1 ≤ K ∧ ∀ a b κ : ℝ, 0 ≤ κ →
    ∫⁻ p, ENNReal.ofReal (Real.exp (κ * √((p.1 - a) ^ 2 + (p.2 - b) ^ 2)))
      ∂((gaussianReal a 1).prod (gaussianReal b 1)) ≤ ENNReal.ofReal (K * (1 + κ) * Real.exp (κ ^ 2 / 2)) := by
  obtain ⟨K, hK1, hK⟩ := exists_gauss_const
  refine ⟨K, hK1, fun a b κ hκ => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → ℝ≥0∞, f = fun p =>
      ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2 + κ * √(p.1 ^ 2 + p.2 ^ 2))) := ⟨_, rfl⟩
  have h1 : ∫⁻ p, f p ≤ ENNReal.ofReal (2 * Real.pi) *
      ENNReal.ofReal (K * (1 + κ) * Real.exp (κ ^ 2 / 2)) := by
    rw [← lintegral_comp_polarCoord_symm]
    have h2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • f (polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + κ) * Real.exp (κ ^ 2 / 2)) *
          ENNReal.ofReal ((1 + |p.1 - κ|) * Real.exp (-(p.1 - κ) ^ 2 / 4)) := by
      rintro ⟨ρ, θ⟩ hp
      have hρ : 0 < ρ := by
        rw [polarCoord_target] at hp
        exact hp.1
      have h3 : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      simp only [polarCoord_symm_apply, hf, h3, Real.sqrt_sq hρ.le, smul_eq_mul]
      rw [← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : ρ ≤ (1 + κ) * (1 + |ρ - κ|) := by
        have := le_abs_self (ρ - κ)
        nlinarith [mul_nonneg hκ (abs_nonneg (ρ - κ))]
      have h5 : Real.exp (-ρ ^ 2 / 2 + κ * ρ) ≤ Real.exp (κ ^ 2 / 2) * Real.exp (-(ρ - κ) ^ 2 / 4) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [sq_nonneg (ρ - κ)]
      calc _ ≤ (1 + κ) * (1 + |ρ - κ|) * (Real.exp (κ ^ 2 / 2) * Real.exp (-(ρ - κ) ^ 2 / 4)) :=
            mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    refine (setLIntegral_mono' polarCoord.open_target.measurableSet h2).trans ?_
    rw [lintegral_const_mul _ (by fun_prop), polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const _ (by fun_prop)]
    calc _ ≤ ENNReal.ofReal ((1 + κ) * Real.exp (κ ^ 2 / 2)) * (ENNReal.ofReal K * ENNReal.ofReal (Real.pi - -Real.pi)) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans (hK κ)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have h6 : ∀ p : ℝ × ℝ, gE a b p * ENNReal.ofReal (Real.exp (κ * √((p.1 - a) ^ 2 + (p.2 - b) ^ 2))) =
      f (p - (a, b)) := fun p => by
    rw [gE, hf, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    rfl
  rw [gaussian_prod_eq, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gE a b) (by fun_prop)]
  simp only [Pi.mul_apply, h6]
  rw [lintegral_sub_right_eq_self f (a, b), smul_eq_mul]
  calc _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal (2 * Real.pi) *
      ENNReal.ofReal (K * (1 + κ) * Real.exp (κ ^ 2 / 2))) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- The powers of the logarithmic singularity. -/
private lemma log_moment : ∃ K : ℝ, 1 ≤ K ∧ ∀ C t : ℝ, 1 ≤ C → 0 ≤ t →
    ∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal ((C * (1 - Real.log z)) ^ (t + 1)) ≤
      ENNReal.ofReal (K * (C * (2 * t + 3)) ^ (t + 1)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun z => z ^ (-(1 / 2) : ℝ) := ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hg]; fun_prop
  have hgi : IntegrableOn g (Set.Ioc 0 1) := by
    rw [hg]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine ⟨max 1 (2 * ∫ z in Set.Ioc 0 1, g z), le_max_left _ _, fun C t hC ht => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ≥0∞, G = (Set.Ioc 0 1).indicator fun z => ENNReal.ofReal (g z) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact (by fun_prop : Measurable fun z => ENNReal.ofReal (g z)).indicator measurableSet_Ioc
  have hGi : ∫⁻ z, G z = ENNReal.ofReal (∫ z in Set.Ioc 0 1, g z) := by
    rw [hG, lintegral_indicator measurableSet_Ioc, ofReal_integral_eq_lintegral_ofReal hgi]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz => ?_)
    rw [hg]
    exact Real.rpow_nonneg hz.1.le _
  have hP : 0 ≤ (C * (2 * t + 3)) ^ (t + 1) := by positivity
  have hset : MeasurableSet {z : ℝ | |z| < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 : ∀ z : ℝ, z ≠ 0 → |z| < 1 → ENNReal.ofReal ((C * (1 - Real.log z)) ^ (t + 1)) ≤
      ENNReal.ofReal ((C * (2 * t + 3)) ^ (t + 1)) * (G z + G (-z)) := by
    intro z hz hz1
    have hz0 : 0 < |z| := abs_pos.2 hz
    have h2 : ENNReal.ofReal (g |z|) ≤ G z + G (-z) := by
      rw [hG]
      rcases lt_or_gt_of_ne hz with h | h
      · rw [abs_of_neg h] at hz1 ⊢
        refine le_add_left ?_
        rw [Set.indicator_of_mem (show -z ∈ Set.Ioc (0 : ℝ) 1 from ⟨by linarith, hz1.le⟩)]
      · rw [abs_of_pos h] at hz1 ⊢
        refine le_add_right ?_
        rw [Set.indicator_of_mem (show z ∈ Set.Ioc (0 : ℝ) 1 from ⟨h, hz1.le⟩)]
    refine le_trans ?_ (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul hP]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (t + 1)) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    have h3 : 1 - Real.log z ≤ (2 * t + 3) * |z|⁻¹ ^ ε := by
      have h4 := Real.log_le_rpow_div (inv_nonneg.2 hz0.le) hε0
      rw [Real.log_inv, Real.log_abs] at h4
      have h5 : 1 ≤ |z|⁻¹ ^ ε := Real.one_le_rpow ((one_le_inv₀ hz0).2 hz1.le) hε0.le
      have h6 : |z|⁻¹ ^ ε / ε = 2 * (t + 1) * |z|⁻¹ ^ ε := by
        rw [hε]
        field_simp
      linarith
    have h7 : 0 ≤ 1 - Real.log z := by
      have := Real.log_nonpos hz0.le hz1.le
      rw [Real.log_abs] at this
      linarith
    calc (C * (1 - Real.log z)) ^ (t + 1) ≤ (C * (2 * t + 3) * |z|⁻¹ ^ ε) ^ (t + 1) := by
          rw [mul_assoc]
          gcongr
      _ = (C * (2 * t + 3)) ^ (t + 1) * g |z| := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), hg]
          congr 1
          simp only
          rw [Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le, hε]
          congr 1
          field_simp
  calc _ ≤ ∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal ((C * (2 * t + 3)) ^ (t + 1)) * (G z + G (-z)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hset).2 ?_)
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with z hz hz1
        exact h1 z hz hz1
    _ ≤ ∫⁻ z, ENNReal.ofReal ((C * (2 * t + 3)) ^ (t + 1)) * (G z + G (-z)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((C * (2 * t + 3)) ^ (t + 1)) * ENNReal.ofReal (2 * ∫ z in Set.Ioc 0 1, g z) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hGm, lintegral_neg_eq_self G, hGi,
          ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp, two_mul (ENNReal.ofReal _)]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hP, mul_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact le_max_right _ _

/-- For large orders the target is larger than the sum of the three bounds. -/
private lemma large_order_arith {C K K' C' q : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hK' : 1 ≤ K') (hC' : 1 ≤ C')
    (hq : 0 < q) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      C ^ t + K * (1 + q * t) * Real.exp ((q * t) ^ 2 / 2) + K' * (C' * (2 * t + 3)) ^ (t + 1) ≤
        Real.exp (q ^ 2 / 2 * (t * (t + 1))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = q ^ 2 / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * C + 3 * K * (1 + q) + 15 * K' * C' := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨max 1 (2 * B / θ ^ 2), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  -- `B t ≤ e^(θ t)`
  have h1 : B * t ≤ Real.exp (θ * t) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ θ * t)
    have h3 : 2 * B ≤ t * θ ^ 2 := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans ht)
    nlinarith [mul_le_mul_of_nonneg_right h3 ht0.le, mul_pos hθ0 ht0]
  have hexp : Real.exp (q ^ 2 / 2 * (t * (t + 1))) = Real.exp (θ * t) ^ (t + 1) := by
    rw [← Real.exp_mul, ← hθ]
    congr 1
    ring
  have hKq : 0 < K * (1 + q) := by positivity
  have hKC : 1 ≤ K' * C' := by nlinarith
  have hBt : ∀ u : ℝ, 0 ≤ u → u ≤ B → u * t ≤ Real.exp (θ * t) := fun u _ hu => by
    refine le_trans ?_ h1
    gcongr
  have hone : 1 ≤ Real.exp (θ * t) := Real.one_le_exp (by positivity)
  have p1 : C ^ t ≤ Real.exp (θ * t) ^ (t + 1) / 3 := by
    have h4 : 3 * C ≤ Real.exp (θ * t) := by
      refine le_trans ?_ (hBt (3 * C) (by positivity) (by rw [hB]; nlinarith))
      nlinarith
    have h5 : (3 * C) ^ (t + 1) ≤ Real.exp (θ * t) ^ (t + 1) := by gcongr
    have h6 : (3 : ℝ) ≤ 3 ^ (t + 1) := Real.self_le_rpow_of_one_le (by norm_num) (by linarith)
    have h7 : C ^ t ≤ C ^ (t + 1) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
    have h8 : 0 < C ^ t := by positivity
    nlinarith
  have p2 : K * (1 + q * t) * Real.exp ((q * t) ^ 2 / 2) ≤ Real.exp (θ * t) ^ (t + 1) / 3 := by
    have h4 := hBt (3 * K * (1 + q)) (by positivity) (by rw [hB]; nlinarith)
    have h5 : Real.exp (θ * t) ^ (t + 1) = Real.exp (θ * t) * Real.exp ((q * t) ^ 2 / 2) := by
      rw [← Real.exp_mul, ← Real.exp_add, hθ]
      congr 1
      ring
    have h6 : 3 * (K * (1 + q * t)) ≤ Real.exp (θ * t) := by
      refine le_trans ?_ h4
      nlinarith
    rw [h5]
    nlinarith [Real.exp_pos ((q * t) ^ 2 / 2)]
  have p3 : K' * (C' * (2 * t + 3)) ^ (t + 1) ≤ Real.exp (θ * t) ^ (t + 1) / 3 := by
    have h4 := hBt (15 * K' * C') (by positivity) (by rw [hB]; nlinarith)
    have h5 : 3 * K' * (C' * (2 * t + 3)) ≤ Real.exp (θ * t) := by
      refine le_trans ?_ h4
      nlinarith [mul_pos (by linarith : 0 < K') (by linarith : 0 < C')]
    have h6 : (3 * K' * (C' * (2 * t + 3))) ^ (t + 1) ≤ Real.exp (θ * t) ^ (t + 1) := by gcongr
    have h7 : 3 * K' ≤ (3 * K') ^ (t + 1) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h6
    have h8 : 0 < (C' * (2 * t + 3)) ^ (t + 1) := by positivity
    nlinarith
  rw [hexp]
  linarith

/-! ### Large orders -/

/-- The likelihood ratio of two output laws. -/
private noncomputable def ratio (a a' b : ℝ) (z : ℝ) : ℝ≥0∞ := fib (gE a b) z / fib (gE a' b) z

private lemma measurable_ratio (a a' b : ℝ) : Measurable (ratio a a' b) :=
  (measurable_fib (measurable_gE a b)).div (measurable_fib (measurable_gE a' b))

private lemma lintegral_prodLaw (a b : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ z in S, f z ∂(prodLaw a b) = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ z in S, fib (gE a b) z * f z := by
  rw [prodLaw_eq, Measure.restrict_smul, lintegral_smul_measure, restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_fib (measurable_gE a b)) hf]
  rfl

private lemma prodLaw_ac (a b : ℝ) : prodLaw a b ≪ volume := by
  rw [prodLaw_eq]
  exact (withDensity_absolutelyContinuous _ _).smul_left _

/-- **Large orders, uniformly for large means.** -/
private lemma large_orders {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) : ∃ T A : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    ∀ a a' : ℝ, A ≤ a → A ≤ a' → |a' - a| ≤ d →
      ∫⁻ z, ratio a a' b z ^ t ∂(prodLaw a b) ≤ ENNReal.ofReal (Real.exp (d ^ 2 / 4 * (t * (t + 1)))) := by
  obtain ⟨C, A, hC, hout⟩ := ratio_outer hb hd
  obtain ⟨C', hC', hin⟩ := ratio_inner hb hd
  obtain ⟨K, hK, hmom⟩ := gauss_norm_moment
  obtain ⟨K', hK', hlog⟩ := log_moment
  obtain ⟨q, hq⟩ : ∃ q, q = d / √2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq2 : q ^ 2 / 2 = d ^ 2 / 4 := by
    rw [hq, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨T, hT, harith⟩ := large_order_arith hC hK hK' hC' hq0
  refine ⟨T, max (max A 1) b, hT, fun t ht a a' ha ha' haa' => ?_⟩
  have haA : A ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have ha1 : 1 ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have ha1' : 1 ≤ a' := (le_max_right _ _).trans ((le_max_left _ _).trans ha')
  have hab : b ≤ a := (le_max_right _ _).trans ha
  have ht0 : 0 < t := by linarith
  have hmC : Measurable (fib (cone.indicator (gE a b))) :=
    measurable_fib ((measurable_gE a b).indicator measurableSet_cone)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ≥0∞, J = fun z => 4 * fib (cone.indicator (gE a b)) z / fib (gE a' b) z := ⟨_, rfl⟩
  have hJm : Measurable J := by
    rw [hJ]
    exact (hmC.const_mul 4).div (measurable_fib (measurable_gE a' b))
  have hJt : Measurable fun z => J z ^ t := hJm.pow_const t
  have hcone := fib_le_cone hb hab
  have hS : MeasurableSet {z : ℝ | |z| < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 : ∫⁻ z, ratio a a' b z ^ t ∂(prodLaw a b) ≤ ∫⁻ z, J z ^ t ∂(prodLaw a b) := by
    refine lintegral_mono_ae ?_
    filter_upwards [(prodLaw_ac a b).ae_le hcone] with z hz
    refine ENNReal.rpow_le_rpow ?_ ht0.le
    rw [hJ]
    exact ENNReal.div_le_div_right hz _
  -- the part `|z| < 1`
  have h2 : ∫⁻ z in {z : ℝ | |z| < 1}, J z ^ t ∂(prodLaw a b) ≤
      ENNReal.ofReal (K' * (C' * (2 * t + 3)) ^ (t + 1)) := by
    rw [lintegral_prodLaw a b hJt hS]
    have h3 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    refine (mul_le_mul_left h3 _).trans ?_
    rw [one_mul]
    refine le_trans ?_ (hlog C' t hC' ht0.le)
    refine lintegral_mono_ae ((ae_restrict_iff' hS).2 ?_)
    filter_upwards [hcone, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with z hz hz0 hz1
    obtain ⟨h4, h5⟩ := hin a a' ha1 ha1' haa' z hz0 hz1
    have h6 : 0 ≤ C' * (1 - Real.log z) := by
      have := Real.log_nonpos (abs_nonneg z) (le_of_lt hz1)
      rw [Real.log_abs] at this
      nlinarith
    have h7 : J z ≤ ENNReal.ofReal (C' * (1 - Real.log z)) := by
      rw [hJ]
      exact ENNReal.div_le_of_le_mul h4
    rw [← ENNReal.ofReal_rpow_of_nonneg h6 (by linarith), ENNReal.rpow_add_of_nonneg _ _ ht0.le zero_le_one,
      ENNReal.rpow_one, mul_comm]
    exact mul_le_mul' (ENNReal.rpow_le_rpow h7 ht0.le) (hz.trans h5)
  -- the part `|z| ≥ 1`
  have h3 : ∫⁻ z in {z : ℝ | |z| < 1}ᶜ, J z ^ t ∂(prodLaw a b) ≤
      ENNReal.ofReal (C ^ t + K * (1 + q * t) * Real.exp ((q * t) ^ 2 / 2)) := by
    rw [prodLaw, Measure.restrict_map (by fun_prop) hS.compl, lintegral_map hJt (by fun_prop)]
    have hE : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (q * t * √((p.1 - a) ^ 2 + (p.2 - b) ^ 2))) := by
      fun_prop
    calc _ ≤ ∫⁻ p in (fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' {z : ℝ | |z| < 1}ᶜ, (ENNReal.ofReal (C ^ t) +
          ENNReal.ofReal (Real.exp (q * t * √((p.1 - a) ^ 2 + (p.2 - b) ^ 2))))
          ∂((gaussianReal a 1).prod (gaussianReal b 1)) := by
          refine setLIntegral_mono' ((measurable_fst.mul measurable_snd) hS.compl) ?_
          rintro ⟨X, Y⟩ hp
          have hp1 : 1 ≤ |X * Y| := not_lt.1 hp
          have h4 : J (X * Y) ≤ ENNReal.ofReal (max C (Real.exp (q * √((X - a) ^ 2 + (Y - b) ^ 2)))) := by
            rw [hJ, hq]
            exact ENNReal.div_le_of_le_mul (hout a a' haA haa' X Y hp1)
          refine (ENNReal.rpow_le_rpow h4 ht0.le).trans ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le]
          rcases max_cases C (Real.exp (q * √((X - a) ^ 2 + (Y - b) ^ 2))) with ⟨h5, -⟩ | ⟨h5, -⟩
          · rw [h5]
            exact le_self_add
          · rw [h5, ← Real.exp_mul]
            refine le_add_left (le_of_eq ?_)
            congr 2
            ring
      _ ≤ ∫⁻ p, (ENNReal.ofReal (C ^ t) +
          ENNReal.ofReal (Real.exp (q * t * √((p.1 - a) ^ 2 + (p.2 - b) ^ 2))))
          ∂((gaussianReal a 1).prod (gaussianReal b 1)) := setLIntegral_le_lintegral _ _
      _ ≤ _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          gcongr
          exact hmom a b (q * t) (by positivity)
  calc _ ≤ ∫⁻ z, J z ^ t ∂(prodLaw a b) := h1
    _ = _ + _ := (lintegral_add_compl _ hS).symm
    _ ≤ _ := add_le_add h2 h3
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← hq2]
        refine ENNReal.ofReal_le_ofReal ?_
        have := harith t ht
        linarith

/-- The density of the product, without the factor `1 / (2 π)`, is positive and finite Lebesgue almost everywhere. -/
private lemma fib_pos_fin (a b : ℝ) : ∀ᵐ z, fib (gE a b) z ≠ 0 ∧ fib (gE a b) z ≠ ∞ := by
  have h1 : ∀ᵐ z, fib (gE a b) z < ∞ := by
    refine ae_lt_top (measurable_fib (measurable_gE a b)) ?_
    have h2 := lintegral_prodLaw a b (measurable_const (a := (1 : ℝ≥0∞))) MeasurableSet.univ
    simp only [Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at h2
    intro h3
    rw [h3, ENNReal.mul_top (by simp [Real.pi_pos])] at h2
    exact ENNReal.one_ne_top h2
  filter_upwards [h1] with z hz
  refine ⟨?_, hz.ne⟩
  have hm : Measurable fun x : ℝ => gE a b (x, z / x) * ENNReal.ofReal |x⁻¹| :=
    ((measurable_gE a b).comp (by fun_prop)).mul (by fun_prop)
  rw [fib, Ne, lintegral_eq_zero_iff hm]
  intro h2
  have h3 : ∀ᵐ x : ℝ, False := by
    filter_upwards [h2, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x hx hx0
    have hx1 : x ≠ 0 := hx0
    have : 0 < |x|⁻¹ := by positivity
    simp only [gE, Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.2 (Real.exp_pos _), false_or, abs_inv] at hx
    linarith
  obtain ⟨_, h4⟩ := h3.exists
  exact h4

/-- The ratio is the density of the first law with respect to the second law. -/
private lemma prodLaw_eq_withDensity (a a' b : ℝ) :
    prodLaw a b = (prodLaw a' b).withDensity (ratio a a' b) := by
  ext S hS
  rw [withDensity_apply _ hS, lintegral_prodLaw a' b (measurable_ratio a a' b) hS, ← setLIntegral_one,
    lintegral_prodLaw a b measurable_const hS]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [fib_pos_fin a' b] with z hz
  rw [ratio, mul_one, ENNReal.mul_div_cancel hz.1 hz.2]

/-! ### Bounded orders: the two laws are near -/

/-- A small change of the scale of a Gaussian variable, on a bounded set. -/
private lemma gauss_scale {b M ε c c' : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hc : 0 < c) (hc' : 0 < c')
    (h1 : |c' / c - 1| ≤ 1 / 2) (h2 : |c' / c - 1| ≤ ε / 2) (h3 : |c' / c - 1| * (2 * M * (3 * M + 2 * b)) ≤ ε)
    {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal b 1 {y | c * y ∈ S ∧ |y| ≤ M} ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal b 1 {y | c' * y ∈ S} := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c' / c := ⟨_, rfl⟩
  rw [← hρ] at h1 h2 h3
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hcρ : c * ρ = c' := by rw [hρ]; field_simp
  have hm0 : MeasurableSet {y : ℝ | |y| ≤ M} := measurableSet_le (by fun_prop) (by fun_prop)
  have hm1 : MeasurableSet {y : ℝ | c * y ∈ S ∧ |y| ≤ M} := ((measurable_const_mul c) hS).inter hm0
  have hm2 : MeasurableSet {y : ℝ | c' * y ∈ S} := (measurable_const_mul c') hS
  have hF : Measurable ({y : ℝ | c * y ∈ S ∧ |y| ≤ M}.indicator (gaussianPDF b 1)) :=
    (measurable_gaussianPDF _ _).indicator hm1
  have hsub : ∫⁻ y, {y : ℝ | c * y ∈ S ∧ |y| ≤ M}.indicator (gaussianPDF b 1) y =
      ∫⁻ v, ENNReal.ofReal ρ * {y : ℝ | c * y ∈ S ∧ |y| ≤ M}.indicator (gaussianPDF b 1) (ρ * v) := by
    rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map hF (measurable_const_mul ρ),
      Real.map_volume_mul_left hρ0.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul hρ0.le, abs_of_pos (inv_pos.2 hρ0), mul_inv_cancel₀ hρ0.ne', ENNReal.ofReal_one, one_mul]
  rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero, ← lintegral_indicator hm1,
    ← lintegral_indicator hm2, hsub, ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).indicator hm2)]
  refine lintegral_mono fun v => ?_
  by_cases hv : ρ * v ∈ {y : ℝ | c * y ∈ S ∧ |y| ≤ M}
  swap
  · simp [hv]
  have hv' : v ∈ {y : ℝ | c' * y ∈ S} := by
    have := hv.1
    rwa [← mul_assoc, hcρ] at this
  rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv', gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul hρ0.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  have hvM : |ρ * v| ≤ M := hv.2
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  have h6 : ρ ≤ Real.exp (ε / 2) := by linarith [Real.add_one_le_exp (ε / 2)]
  have h7 : |v| ≤ 2 * M := by
    rw [abs_mul, abs_of_pos hρ0] at hvM
    nlinarith [abs_nonneg v]
  have h8 : (v - b) ^ 2 - (ρ * v - b) ^ 2 ≤ ε := by
    have h9 : (v - b) ^ 2 - (ρ * v - b) ^ 2 = -((ρ - 1) * (v * (v + ρ * v - 2 * b))) := by ring
    have h10 : |v + ρ * v - 2 * b| ≤ 3 * M + 2 * b := by
      have h11 := abs_le.1 h7
      have h12 := abs_le.1 hvM
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h13 : |(ρ - 1) * (v * (v + ρ * v - 2 * b))| ≤ |ρ - 1| * (2 * M * (3 * M + 2 * b)) := by
      rw [abs_mul, abs_mul]
      gcongr
    rw [h9]
    have := neg_abs_le ((ρ - 1) * (v * (v + ρ * v - 2 * b)))
    linarith
  calc ρ * ((√(2 * Real.pi))⁻¹ * Real.exp (-(ρ * v - b) ^ 2 / 2))
      ≤ Real.exp (ε / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (ε / 2 + -(v - b) ^ 2 / 2)) := by
        gcongr
        linarith
    _ = _ := by
        have h14 : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [Real.exp_add, h14]
        ring

/-- A probability measure on the line is almost concentrated on a bounded interval. -/
private lemma exists_tail (μ : Measure ℝ) [IsFiniteMeasure μ] {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, μ {y | M < |y|} ≤ δ := by
  have h1 : Filter.Tendsto (fun M : ℝ => μ {y | M < |y|}) Filter.atTop (nhds (μ (⋂ M : ℝ, {y | M < |y|}))) := by
    refine tendsto_measure_iInter_atTop (fun M => MeasurableSet.nullMeasurableSet ?_) ?_ ⟨0, measure_ne_top _ _⟩
    · exact measurableSet_lt measurable_const (by fun_prop)
    intro M M' h y hy
    exact lt_of_le_of_lt h hy
  have h2 : (⋂ M : ℝ, {y : ℝ | M < |y|}) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨|y|, le_rfl⟩
  rw [h2, measure_empty] at h1
  exact Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hδ))

private lemma prodLaw_apply (a b : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    prodLaw a b S = ∫⁻ ξ, gaussianReal b 1 {y | (a + ξ) * y ∈ S} ∂(gaussianReal 0 1) := by
  have hm : MeasurableSet ((fun p : ℝ × ℝ => p.1 * p.2) ⁻¹' S) := (measurable_fst.mul measurable_snd) hS
  have h1 : gaussianReal a 1 = (gaussianReal 0 1).map (fun ξ => a + ξ) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [prodLaw, Measure.map_apply (by fun_prop) hS, Measure.prod_apply hm, h1,
    lintegral_map (measurable_measure_prodMk_left hm) (by fun_prop)]
  rfl

/-- **The two output laws are near for large means.** -/
private lemma prodLaw_near {b d ε δ : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ a a' : ℝ, A ≤ a → A ≤ a' → |a' - a| ≤ d → ∀ S : Set ℝ, MeasurableSet S →
      prodLaw a b S ≤ ENNReal.ofReal (Real.exp ε) * prodLaw a' b S + ENNReal.ofReal δ := by
  have hδ2 : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨M₁, hM₁⟩ := exists_tail (gaussianReal b 1) hδ2
  obtain ⟨M₂, hM₂⟩ := exists_tail (gaussianReal 0 1) hδ2
  obtain ⟨M, hM⟩ : ∃ M, M = max (max M₁ M₂) 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  have hMb := hM₁ M (hM ▸ (le_max_left _ _).trans (le_max_left _ _))
  have hMx := hM₂ M (hM ▸ (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * M * (3 * M + 2 * b) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨M + d * (2 + 2 / ε + B / ε) + 1, fun a a' ha ha' haa' S hS => ?_⟩
  have hD : 0 ≤ d * (2 + 2 / ε + B / ε) := by positivity
  have key : ∀ ξ : ℝ, |ξ| ≤ M → gaussianReal b 1 {y | (a + ξ) * y ∈ S} ≤
      ENNReal.ofReal (Real.exp ε) * gaussianReal b 1 {y | (a' + ξ) * y ∈ S} + ENNReal.ofReal (δ / 2) := by
    intro ξ hξ
    have h1 := abs_le.1 hξ
    have hc : d * (2 + 2 / ε + B / ε) < a + ξ := by linarith
    have hc0 : 0 < a + ξ := by linarith
    have h2 : |(a' + ξ) / (a + ξ) - 1| ≤ d / (a + ξ) := by
      rw [div_sub_one hc0.ne', abs_div, abs_of_pos hc0]
      gcongr
      rwa [show a' + ξ - (a + ξ) = a' - a by ring]
    have h3 : ∀ u : ℝ, 0 ≤ u → u ≤ 2 + 2 / ε + B / ε → d / (a + ξ) * u ≤ 1 := by
      intro u hu0 hu
      rw [div_mul_eq_mul_div, div_le_one hc0]
      exact (mul_le_mul_of_nonneg_left hu hd.le).trans hc.le
    have he1 : 0 ≤ 2 / ε := by positivity
    have he2 : 0 ≤ B / ε := by positivity
    have h4 := h3 2 (by norm_num) (by linarith)
    have h5 := h3 (2 / ε) he1 (by linarith)
    have h6 := h3 (B / ε) he2 (by linarith)
    refine (measure_mono (t := {y | (a + ξ) * y ∈ S ∧ |y| ≤ M} ∪ {y | M < |y|}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (gauss_scale hb hM0 hc0 (by linarith) ?_ ?_ ?_ hS) hMb))
    · intro y hy
      rcases le_or_gt |y| M with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    · linarith
    · rw [← mul_div_assoc, div_le_one hε] at h5
      linarith
    · rw [← mul_div_assoc, div_le_one hε] at h6
      rw [← hB]
      exact (mul_le_mul_of_nonneg_right h2 hB0).trans h6
  have hT : MeasurableSet {ξ : ℝ | |ξ| ≤ M} := measurableSet_le (by fun_prop) (by fun_prop)
  have hTc : {ξ : ℝ | |ξ| ≤ M}ᶜ = {ξ | M < |ξ|} := by
    ext ξ
    simp
  have hmeas : Measurable fun ξ : ℝ => gaussianReal b 1 {y | (a' + ξ) * y ∈ S} :=
    measurable_measure_prodMk_left (ν := gaussianReal b 1) (s := (fun p : ℝ × ℝ => (a' + p.1) * p.2) ⁻¹' S)
      ((by fun_prop : Measurable fun p : ℝ × ℝ => (a' + p.1) * p.2) hS)
  rw [prodLaw_apply a b hS, prodLaw_apply a' b hS, ← lintegral_add_compl _ hT, hTc]
  calc _ ≤ ∫⁻ ξ in {ξ : ℝ | |ξ| ≤ M}, (ENNReal.ofReal (Real.exp ε) * gaussianReal b 1 {y | (a' + ξ) * y ∈ S} +
          ENNReal.ofReal (δ / 2)) ∂(gaussianReal 0 1) + ∫⁻ ξ in {ξ : ℝ | M < |ξ|}, 1 ∂(gaussianReal 0 1) :=
        add_le_add (setLIntegral_mono' hT key) (lintegral_mono fun ξ => prob_le_one)
    _ ≤ ∫⁻ ξ, (ENNReal.ofReal (Real.exp ε) * gaussianReal b 1 {y | (a' + ξ) * y ∈ S} +
          ENNReal.ofReal (δ / 2)) ∂(gaussianReal 0 1) + ENNReal.ofReal (δ / 2) := by
        gcongr
        · exact Measure.restrict_le_self
        · rwa [setLIntegral_one]
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas, lintegral_const, measure_univ, mul_one,
          add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### All orders, and Algorithm 1 -/

/-- The moment of a lower order from the moment of a higher order. -/
private lemma moment_mono {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ≥0∞} (hf : Measurable f) {t T : ℝ}
    (ht : 0 < t) (hT : t ≤ T) : ∫⁻ z, f z ^ t ∂μ ≤ (∫⁻ z, f z ^ T ∂μ) ^ (t / T) := by
  have hT0 : 0 < T := by linarith
  have h1 : t / T ≤ 1 := (div_le_one hT0).2 hT
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun z => f z ^ T) (g := fun _ => 1)
    (hf.pow_const T).aemeasurable aemeasurable_const (p := t / T) (q := 1 - t / T) (by positivity) (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ, ← ENNReal.rpow_mul,
    mul_div_cancel₀ t hT0.ne'] at h2
  exact h2

/-- The moment of the order `T` for two near laws, from the moment of the order `2 T`. -/
private lemma moment_near {a a' b T ε δ M g : ℝ} (hT : 0 < T) (hε : 0 < ε) (hM : 0 < M) (hg : 0 < g)
    (hδ : δ = (1 - Real.exp (-ε)) * (g ^ 2 / M))
    (hnear : ∀ S : Set ℝ, MeasurableSet S →
      prodLaw a b S ≤ ENNReal.ofReal (Real.exp ε) * prodLaw a' b S + ENNReal.ofReal δ)
    (hmom : ∫⁻ z, ratio a a' b z ^ (2 * T) ∂(prodLaw a b) ≤ ENNReal.ofReal M) :
    ∫⁻ z, ratio a a' b z ^ T ∂(prodLaw a b) ≤ ENNReal.ofReal (Real.exp (2 * ε * T) + g) := by
  have hJ := measurable_ratio a a' b
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {z | ENNReal.ofReal (Real.exp (2 * ε)) < ratio a a' b z} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by rw [hS]; exact measurableSet_lt measurable_const hJ
  have he : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- the set of large ratios is small
  have hp : prodLaw a b S ≤ ENNReal.ofReal (g ^ 2 / M) := by
    have h1 : ENNReal.ofReal (Real.exp (2 * ε)) * prodLaw a' b S ≤ prodLaw a b S := by
      rw [prodLaw_eq_withDensity a a' b, withDensity_apply _ hSm, ← setLIntegral_const]
      refine setLIntegral_mono' hSm fun z hz => ?_
      rw [hS] at hz
      exact le_of_lt hz
    have h2 := hnear S hSm
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at h1
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      have : 0 < 1 - Real.exp (-ε) := by linarith
      positivity
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) hδ0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp ε * (prodLaw a' b).real S ≤ Real.exp (-ε) * (prodLaw a b).real S := by
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ε)).le
      rwa [← mul_assoc, ← Real.exp_add, show -ε + 2 * ε = ε by ring] at h4
    rw [hδ] at h2
    refine le_of_mul_le_mul_left (a := 1 - Real.exp (-ε)) ?_ (by linarith)
    linarith
  have h1 : ∫⁻ z in Sᶜ, ratio a a' b z ^ T ∂(prodLaw a b) ≤ ENNReal.ofReal (Real.exp (2 * ε * T)) := by
    calc _ ≤ ∫⁻ _ in Sᶜ, ENNReal.ofReal (Real.exp (2 * ε * T)) ∂(prodLaw a b) := by
          refine setLIntegral_mono' hSm.compl fun z hz => ?_
          rw [hS] at hz
          have h2 : ratio a a' b z ≤ ENNReal.ofReal (Real.exp (2 * ε)) := not_lt.1 hz
          rw [Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
          exact ENNReal.rpow_le_rpow h2 hT.le
      _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right' prob_le_one
  have h2 : ∫⁻ z in S, ratio a a' b z ^ T ∂(prodLaw a b) ≤ ENNReal.ofReal g := by
    have h3 := ENNReal.lintegral_mul_norm_pow_le (μ := (prodLaw a b).restrict S)
      (f := fun z => ratio a a' b z ^ (2 * T)) (g := fun _ => 1)
      (hJ.pow_const _).aemeasurable aemeasurable_const (p := 1 / 2) (q := 1 / 2) (by positivity) (by positivity)
      (by norm_num)
    simp only [ENNReal.one_rpow, mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ, ← ENNReal.rpow_mul,
      show 2 * T * (1 / 2) = T by ring] at h3
    refine h3.trans ?_
    calc _ ≤ ENNReal.ofReal M ^ (1 / 2 : ℝ) * ENNReal.ofReal (g ^ 2 / M) ^ (1 / 2 : ℝ) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hmom
      _ = _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul hM.le, mul_div_cancel₀ _ hM.ne',
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hg.le]
  rw [← lintegral_add_compl _ hSm, add_comm, ENNReal.ofReal_add (Real.exp_pos _).le hg.le]
  exact add_le_add h1 h2

/-- **All orders, uniformly for large means.** -/
private lemma all_orders {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) : ∃ A : ℝ, ∀ t : ℝ, 0 < t →
    ∀ a a' : ℝ, A ≤ a → A ≤ a' → |a' - a| ≤ d →
      ∫⁻ z, ratio a a' b z ^ t ∂(prodLaw a b) ≤ ENNReal.ofReal (Real.exp (d ^ 2 / 4 * (t * (t + 1)))) := by
  obtain ⟨T, A₁, hT, hlarge⟩ := large_orders hb hd
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d ^ 2 / 4 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hT0 : 0 < T := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (θ * (2 * T * (2 * T + 1))) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (θ * T) - Real.exp (2 * (θ / 4) * T) := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg, sub_pos, Real.exp_lt_exp]
    nlinarith [mul_pos hθ0 hT0]
  have hM0 : 0 < M := hM ▸ Real.exp_pos _
  have he : Real.exp (-(θ / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hδ0 : 0 < (1 - Real.exp (-(θ / 4))) * (g ^ 2 / M) := mul_pos (by linarith) (by positivity)
  obtain ⟨A₂, hnear⟩ := prodLaw_near hb hd (by positivity : 0 < θ / 4) hδ0
  refine ⟨max A₁ A₂, fun t ht a a' ha ha' haa' => ?_⟩
  have ha1 := (le_max_left _ _).trans ha
  have ha1' := (le_max_left _ _).trans ha'
  rcases le_total T t with h | h
  · exact hlarge t h a a' ha1 ha1' haa'
  have h1 := hlarge (2 * T) (by linarith) a a' ha1 ha1' haa'
  rw [← hθ, ← hM] at h1
  have h2 := moment_near hT0 (by positivity) hM0 hg0 rfl
    (hnear a a' ((le_max_right _ _).trans ha) ((le_max_right _ _).trans ha') haa') h1
  rw [hg, add_sub_cancel] at h2
  refine (moment_mono (measurable_ratio a a' b) ht h).trans ((ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← hθ]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 : θ * T * (t / T) = θ * t := by field_simp
  rw [h3]
  nlinarith [mul_pos hθ0 ht, mul_pos (mul_pos hθ0 ht) ht]

/-- The Rényi bound from the moment of the ratio. -/
private lemma prodLaw_renyiLE {a a' b α v : ℝ} (hα : 1 < α)
    (h : ∫⁻ z, ratio a a' b z ^ (α - 1) ∂(prodLaw a b) ≤ ENNReal.ofReal (Real.exp (v * ((α - 1) * (α - 1 + 1))))) :
    RenyiLE α (α * v) (prodLaw a b) (prodLaw a' b) := by
  have hJ := measurable_ratio a a' b
  refine ⟨by rw [prodLaw_eq_withDensity a a' b]; exact withDensity_absolutelyContinuous _ _, ?_⟩
  have h1 : (prodLaw a b).rnDeriv (prodLaw a' b) =ᵐ[prodLaw a' b] ratio a a' b := by
    conv_lhs => rw [prodLaw_eq_withDensity a a' b]
    exact Measure.rnDeriv_withDensity _ hJ
  calc _ = ∫⁻ z, ratio a a' b z ^ α ∂(prodLaw a' b) := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with z hz
        rw [hz]
    _ = ∫⁻ z, ratio a a' b z ^ (α - 1) ∂(prodLaw a b) := by
        conv_rhs => rw [prodLaw_eq_withDensity a a' b]
        rw [lintegral_withDensity_eq_lintegral_mul _ hJ (hJ.pow_const _)]
        refine lintegral_congr fun z => ?_
        rw [Pi.mul_apply, mul_comm]
        conv_rhs => rw [← ENNReal.rpow_one (ratio a a' b z), ← ENNReal.rpow_mul, one_mul]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
    _ ≤ _ := by
        refine h.trans (le_of_eq ?_)
        congr 2
        ring

/-- An injective map keeps the Rényi bound. -/
private lemma renyiLE_map {α ε : ℝ} {P Q : Measure ℝ} [SigmaFinite P] [SigmaFinite Q] {f : ℝ → ℝ}
    (hf : MeasurableEmbedding f) (h : RenyiLE α ε P Q) : RenyiLE α ε (P.map f) (Q.map f) := by
  refine ⟨h.1.map hf.measurable, ?_⟩
  rw [hf.lintegral_map]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h.2
  filter_upwards [hf.rnDeriv_map P Q] with z hz
  rw [hz]

/-- Algorithm 1 in the normalized form. -/
private lemma algOne_eq_prodLaw (n : ℝ) {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) :
    algOne n σ r = (prodLaw (n / σ) (1 / r)).map fun z => (σ * r : ℝ) * z := by
  have hσ' : (σ : ℝ) ≠ 0 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have h1 : gaussianReal n (σ ^ 2) = (gaussianReal (n / σ) 1).map fun x => (σ : ℝ) * x := by
    rw [gaussianReal_map_const_mul, mul_div_cancel₀ _ hσ', mul_one]
    congr 1
  have h2 : gaussianReal 0 1 = (gaussianReal (1 / r) 1).map fun y => y - 1 / (r : ℝ) := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [algOne_eq_map, h1, h2, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), prodLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map]
  field_simp
  ring

/-- The budget `v` (in the sense of zero-concentrated differential privacy) covers the change between the counts `n` and `n + 1`, in both
directions. -/
def AlgOneBudget (n : ℝ) (σ r : ℝ≥0) (v : ℝ) : Prop :=
  ∀ α : ℝ, 1 < α → RenyiLE α (α * v) (algOne (n + 1) σ r) (algOne n σ r) ∧ RenyiLE α (α * v) (algOne n σ r) (algOne (n + 1) σ r)

/-- **For large counts the budget `ρ / 2` is sufficient**, for all orders at the same time. -/
theorem algOne_budget_eventually {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) :
    ∃ A : ℝ, ∀ n ≥ A, AlgOneBudget n σ r (1 / (4 * (σ : ℝ) ^ 2)) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have hr' : (0 : ℝ) < r := by positivity
  obtain ⟨A, hA⟩ := all_orders (b := 1 / r) (d := 1 / σ) (by positivity) (by positivity)
  refine ⟨A * σ, fun n hn α hα => ?_⟩
  have h1 : A ≤ n / σ := (le_div_iff₀ hσ').2 hn
  have h2 : (n + 1) / σ - n / σ = 1 / σ := by ring
  have h3 : A ≤ (n + 1) / σ := h1.trans (by gcongr; linarith)
  have h4 : |(n + 1) / σ - n / σ| ≤ 1 / σ := by rw [h2, abs_of_pos (by positivity)]
  have hv : (1 / (σ : ℝ)) ^ 2 / 4 = 1 / (4 * (σ : ℝ) ^ 2) := by field_simp
  have hemb : MeasurableEmbedding fun z : ℝ => (σ * r : ℝ) * z :=
    (Homeomorph.mulLeft₀ (σ * r : ℝ) (by positivity)).measurableEmbedding
  rw [algOne_eq_prodLaw n hσ hr, algOne_eq_prodLaw (n + 1) hσ hr]
  constructor
  · refine renyiLE_map hemb (prodLaw_renyiLE hα ?_)
    rw [← hv]
    exact hA (α - 1) (by linarith) _ _ h3 h1 (by rwa [abs_sub_comm])
  · refine renyiLE_map hemb (prodLaw_renyiLE hα ?_)
    rw [← hv]
    exact hA (α - 1) (by linarith) _ _ h1 h3 h4

/-- **The exact budget for large counts is `ρ / 2`.** For each sufficiently large `n`, the least budget for the change between the counts
`n` and `n + 1`, in both directions, is `1 / (4 σ²)`. -/
theorem algOne_budget_isLeast {σ r : ℝ≥0} (hσ : σ ≠ 0) (hr : r ≠ 0) :
    ∃ A : ℝ, ∀ n ≥ A, IsLeast {v | AlgOneBudget n σ r v} (1 / (4 * (σ : ℝ) ^ 2)) := by
  obtain ⟨A, hA⟩ := algOne_budget_eventually hσ hr
  refine ⟨max A 0, fun n hn => ⟨hA n ((le_max_left _ _).trans hn), fun v hv => ?_⟩⟩
  exact algOne_budget_lower ((le_max_right _ _).trans hn) hσ hr fun α hα => (hv α hα).1

end DPLean
