import DPLean.OneDirection.HeatFlow

/-!
# Ehrhard's inequality on the line, functional form

The proof is Borell's maximum principle for the heat flow in the probit scale.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Calculus lemmas for the minimum point -/

/-- First-order condition at the right end of an interval: if `f` on `[0, t₀]` has its minimum
at `t₀ > 0`, then the derivative at `t₀` is nonpositive. -/
private theorem deriv_nonpos_of_min_right {f : ℝ → ℝ} {f' t₀ : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have h1 : Tendsto (slope f t₀) (𝓝[<] t₀) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono _ fun t (ht : t < t₀) => ht.ne)
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin t ⟨ht.1.le, ht.2.le⟩))
    (sub_nonpos.2 ht.2.le)

/-- Second-order necessary condition at a global minimum. -/
private theorem second_deriv_nonneg_of_min {g g1 : ℝ → ℝ} {g2 : ℝ}
    (h1 : ∀ r, HasDerivAt g (g1 r) r) (h2 : HasDerivAt g1 g2 0) (hmin : ∀ r, g 0 ≤ g r) :
    0 ≤ g2 := by
  by_contra hneg
  push Not at hneg
  have hd : deriv g = g1 := funext fun r => (h1 r).deriv
  have hmin' : IsLocalMin g 0 := Eventually.of_forall hmin
  have hmax : IsLocalMax g 0 := by
    refine isLocalMax_of_deriv_deriv_neg ?_ hmin'.deriv_eq_zero (h1 0).continuousAt
    rw [hd, h2.deriv]
    exact hneg
  -- `g` is constant near `0`, so the second derivative is `0`.
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax] with r hr using le_antisymm hr (hmin r)
  have h3 : deriv g =ᶠ[𝓝 0] fun _ => 0 := by
    simpa using hconst.deriv
  have h4 : deriv (deriv g) 0 = 0 := by
    rw [h3.deriv_eq]
    simp
  rw [hd, h2.deriv] at h4
  exact hneg.ne h4

/-! ### Linear growth of the flow -/

/-- The flow has linear growth in `x`, uniformly for `t ∈ [0, 1]`. -/
private theorem exists_flow_growth {h : ℝ → ℝ} {Λ : ℝ≥0} (hh : LipschitzWith Λ h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |flow h t x| ≤ B * (1 + |x|) := by
  have hc : Continuous fun t : ℝ => flow h t 0 :=
    (continuous_flow hh).comp (by fun_prop : Continuous fun t : ℝ => (t, (0 : ℝ)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M + Λ, by positivity, fun t ht x => ?_⟩
  have h1 : |flow h t 0| ≤ M := hM t ht
  have h2 : |flow h t x - flow h t 0| ≤ Λ * |x| := by
    simpa [Real.dist_eq] using (lipschitzWith_flow hh t).dist_le_mul x 0
  have h3 : |flow h t x| ≤ |flow h t x - flow h t 0| + |flow h t 0| := by
    simpa using abs_add_le (flow h t x - flow h t 0) (flow h t 0)
  have h4 : 0 ≤ M * |x| := by positivity
  have h5 : (0 : ℝ) ≤ Λ := Λ.2
  nlinarith

/-! ### The estimate at the minimum point -/

/-- One cross term: if `a (ps - p) + 2 e x = 0`, then
`a u (ps² - p²) ≤ 4 L B e (|x| + x²)`. -/
private theorem cross_term_le {a e x u p ps L B : ℝ} (he : 0 < e) (hB : 0 ≤ B)
    (h : a * (ps - p) + 2 * e * x = 0) (hps : |ps| ≤ L) (hp : |p| ≤ L)
    (hu : |u| ≤ B * (1 + |x|)) :
    a * u * (ps ^ 2 - p ^ 2) ≤ 4 * L * B * e * (|x| + x ^ 2) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hp
  have h1 : a * u * (ps ^ 2 - p ^ 2) = 2 * e * (-(x * u * (ps + p))) := by
    linear_combination u * (ps + p) * h
  have h2 : -(x * u * (ps + p)) ≤ |x| * (B * (1 + |x|)) * (2 * L) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 : |ps + p| ≤ 2 * L := (abs_add_le _ _).trans (by linarith)
    gcongr
  have h4 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  rw [h1]
  calc 2 * e * (-(x * u * (ps + p))) ≤ 2 * e * (|x| * (B * (1 + |x|)) * (2 * L)) := by gcongr
    _ = 4 * L * B * e * (|x| + x ^ 2) := by rw [← h4]; ring

/-- The conditions at a negative minimum point are contradictory. -/
private theorem min_point_false {s e x y us u0 u1 ps p0 p1 us2 u02 u12 L B : ℝ}
    (he : 0 < e) (hB : 0 ≤ B)
    (hx : (1 - s) * (ps - p0) + 2 * e * x = 0) (hy : s * (ps - p1) + 2 * e * y = 0)
    (hxx : 0 ≤ us2 - (1 - s) * u02 - s * u12 + 4 * e)
    (ht : (us2 - us * ps ^ 2) / 2 - (1 - s) * ((u02 - u0 * p0 ^ 2) / 2)
      - s * ((u12 - u1 * p1 ^ 2) / 2) + (3 + 4 * L * B) * e * (1 + x ^ 2 + y ^ 2) ≤ 0)
    (hC : us - (1 - s) * u0 - s * u1 ≤ 0)
    (hps : |ps| ≤ L) (hp0 : |p0| ≤ L) (hp1 : |p1| ≤ L)
    (hu0 : |u0| ≤ B * (1 + |x|)) (hu1 : |u1| ≤ B * (1 + |y|)) : False := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hp0
  have h1 := cross_term_le he hB hx hps hp0 hu0
  have h2 := cross_term_le he hB hy hps hp1 hu1
  have h3 : (us - (1 - s) * u0 - s * u1) * ps ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)
  have hxa : |x| ≤ (1 + x ^ 2) / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hya : |y| ≤ (1 + y ^ 2) / 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have h4 : 4 * L * B * e * (|x| + x ^ 2) + 4 * L * B * e * (|y| + y ^ 2)
      ≤ 8 * L * B * e * (1 + x ^ 2 + y ^ 2) := by
    have h5 : |x| + x ^ 2 + (|y| + y ^ 2) ≤ 2 * (1 + x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    have h6 : 0 ≤ 4 * L * B * e := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have h7 : 0 ≤ e * (x ^ 2 + y ^ 2) := by positivity
  nlinarith

/-! ### The maximum principle -/

/-- The perturbed defect `W = C + η e^{K t} (1 + x² + y²)` of the proof. -/
private noncomputable def defect (h₀ h₁ hₛ : ℝ → ℝ) (s η K t x y : ℝ) : ℝ :=
  flow hₛ t ((1 - s) * x + s * y) - (1 - s) * flow h₀ t x - s * flow h₁ t y
    + η * Real.exp (K * t) * (1 + x ^ 2 + y ^ 2)

variable {h₀ h₁ hₛ : ℝ → ℝ} {Λ : ℝ≥0}

private theorem continuous_defect (H₀ : LipschitzWith Λ h₀) (H₁ : LipschitzWith Λ h₁)
    (Hₛ : LipschitzWith Λ hₛ) (s η K : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ => defect h₀ h₁ hₛ s η K p.1 p.2.1 p.2.2 := by
  have c0 : Continuous fun p : ℝ × ℝ × ℝ => flow h₀ p.1 p.2.1 :=
    (continuous_flow H₀).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
  have c1 : Continuous fun p : ℝ × ℝ × ℝ => flow h₁ p.1 p.2.2 :=
    (continuous_flow H₁).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.2))
  have cs : Continuous fun p : ℝ × ℝ × ℝ => flow hₛ p.1 ((1 - s) * p.2.1 + s * p.2.2) :=
    (continuous_flow Hₛ).comp
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, (1 - s) * p.2.1 + s * p.2.2))
  unfold defect
  fun_prop

/-- A continuous function on `[0,1] × ℝ²` that is negative only in a bounded region and is
negative somewhere has a negative global minimum. -/
private theorem exists_neg_min {W : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous fun p : ℝ × ℝ × ℝ => W p.1 p.2.1 p.2.2) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, W t x y < 0 → |x| ≤ R ∧ |y| ≤ R)
    {t₁ x₁ y₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hneg : W t₁ x₁ y₁ < 0) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ x₀ y₀, W t₀ x₀ y₀ < 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, W t₀ x₀ y₀ ≤ W t x y := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, W t x y < 0 →
      ((t, x, y) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) :=
    fun t ht x y hW => ⟨ht, abs_le.1 (hR t ht x y hW).1, abs_le.1 (hR t ht x y hW).2⟩
  obtain ⟨⟨t₀, x₀, y₀⟩, hp, hmin⟩ :=
    hS.exists_isMinOn ⟨_, hmem t₁ ht₁ x₁ y₁ hneg⟩ hc.continuousOn
  have h0 : W t₀ x₀ y₀ < 0 := lt_of_le_of_lt (hmin (hmem t₁ ht₁ x₁ y₁ hneg)) hneg
  refine ⟨t₀, hp.1, x₀, y₀, h0, fun t ht x y => ?_⟩
  by_cases hW : W t x y < 0
  · exact hmin (hmem t ht x y hW)
  · exact h0.le.trans (not_lt.1 hW)

/-- The perturbed defect is nonnegative on `[0, 1] × ℝ²`. -/
private theorem defect_nonneg (H₀ : LipschitzWith Λ h₀)
    (H₁ : LipschitzWith Λ h₁) (Hₛ : LipschitzWith Λ hₛ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hle : ∀ x y, (1 - s) * h₀ x + s * h₁ y ≤ hₛ ((1 - s) * x + s * y))
    {B : ℝ} (hB : 0 ≤ B)
    (B0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |flow h₀ t x| ≤ B * (1 + |x|))
    (B1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |flow h₁ t x| ≤ B * (1 + |x|))
    (Bs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |flow hₛ t x| ≤ B * (1 + |x|))
    {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    0 ≤ defect h₀ h₁ hₛ s η (3 + 4 * Λ * B) t x y := by
  by_contra hcon
  push Not at hcon
  set K : ℝ := 3 + 4 * Λ * B with hK
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  have hK0 : 0 ≤ K := by positivity
  -- `W < 0` only in a bounded region
  have hR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, defect h₀ h₁ hₛ s η K t x y < 0 →
      |x| ≤ 1 + 6 * B / η + 8 * (B / η) ^ 2 ∧ |y| ≤ 1 + 6 * B / η + 8 * (B / η) ^ 2 := by
    intro t ht x y hW
    have hz : |(1 - s) * x + s * y| ≤ |x| + |y| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos (sub_pos.2 hs1)]
      nlinarith [abs_nonneg x, abs_nonneg y]
    have hexp : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK0 ht.1)
    have e0 : (1 - s) * flow h₀ t x ≤ B * (1 + |x|) := by
      have h1 := (le_abs_self _).trans (B0 t ht x)
      have h2 : 0 ≤ B * (1 + |x|) := by positivity
      nlinarith
    have e1 : s * flow h₁ t y ≤ B * (1 + |y|) := by
      have h1 := (le_abs_self _).trans (B1 t ht y)
      have h2 : 0 ≤ B * (1 + |y|) := by positivity
      nlinarith
    have es : -(B * (1 + (|x| + |y|))) ≤ flow hₛ t ((1 - s) * x + s * y) := by
      have h1 := (abs_le.1 (Bs t ht ((1 - s) * x + s * y))).1
      have h2 : B * (1 + |(1 - s) * x + s * y|) ≤ B * (1 + (|x| + |y|)) := by gcongr
      linarith
    have eη : η * (1 + x ^ 2 + y ^ 2) ≤ η * Real.exp (K * t) * (1 + x ^ 2 + y ^ 2) := by
      have : η * 1 ≤ η * Real.exp (K * t) := by gcongr
      have h2 : 0 ≤ 1 + x ^ 2 + y ^ 2 := by positivity
      nlinarith
    have hlt : η * (1 + x ^ 2 + y ^ 2) < B * (3 + 2 * |x| + 2 * |y|) := by
      unfold defect at hW
      nlinarith
    -- divide by `η`
    set b := B / η with hb
    have hBb : B = b * η := by rw [hb]; field_simp
    have hlt' : 1 + x ^ 2 + y ^ 2 < b * (3 + 2 * |x| + 2 * |y|) := by
      rw [hBb] at hlt
      have : η * (1 + x ^ 2 + y ^ 2) < η * (b * (3 + 2 * |x| + 2 * |y|)) := by linarith
      exact lt_of_mul_lt_mul_left this hη.le
    have h6 : 6 * B / η = 6 * b := by rw [hb]; ring
    rw [h6]
    have qx := sq_nonneg (|x| - 2 * b)
    have qy := sq_nonneg (|y| - 2 * b)
    have qx1 := sq_nonneg (|x| - 1)
    have qy1 := sq_nonneg (|y| - 1)
    have sx := sq_abs x
    have sy := sq_abs y
    constructor <;> nlinarith
  obtain ⟨t₀, ht₀, x₀, y₀, hneg, hmin⟩ :=
    exists_neg_min (continuous_defect H₀ H₁ Hₛ s η K) hR ht hcon
  -- the minimum is not at time `0`
  have ht₀pos : 0 < t₀ := by
    rcases ht₀.1.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at hneg
      unfold defect at hneg
      rw [flow_zero, flow_zero, flow_zero] at hneg
      have h1 := hle x₀ y₀
      have h2 : 0 ≤ η * Real.exp (K * 0) * (1 + x₀ ^ 2 + y₀ ^ 2) := by positivity
      linarith
    · exact h0
  set z₀ := (1 - s) * x₀ + s * y₀ with hz₀
  set e := η * Real.exp (K * t₀) with he
  have he0 : 0 < e := by positivity
  have d0 : ∀ x, HasDerivAt (flow h₀ t₀) (deriv (flow h₀ t₀) x) x := fun x =>
    (differentiable_flow H₀ ht₀pos x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (flow h₁ t₀) (deriv (flow h₁ t₀) x) x := fun x =>
    (differentiable_flow H₁ ht₀pos x).hasDerivAt
  have ds : ∀ x, HasDerivAt (flow hₛ t₀) (deriv (flow hₛ t₀) x) x := fun x =>
    (differentiable_flow Hₛ ht₀pos x).hasDerivAt
  have dd0 := (differentiable_deriv_flow H₀ ht₀pos x₀).hasDerivAt
  have dd1 := (differentiable_deriv_flow H₁ ht₀pos y₀).hasDerivAt
  have dds := (differentiable_deriv_flow Hₛ ht₀pos z₀).hasDerivAt
  -- first-order condition in `x`
  have hx : (1 - s) * (deriv (flow hₛ t₀) z₀ - deriv (flow h₀ t₀) x₀) + 2 * e * x₀ = 0 := by
    have lin : HasDerivAt (fun x => (1 - s) * x + s * y₀) (1 - s) x₀ := by
      simpa using ((hasDerivAt_id x₀).const_mul (1 - s)).add_const (s * y₀)
    have hd : HasDerivAt (fun x => defect h₀ h₁ hₛ s η K t₀ x y₀)
        (deriv (flow hₛ t₀) z₀ * (1 - s) - (1 - s) * deriv (flow h₀ t₀) x₀
          + e * (2 * x₀)) x₀ := by
      have q : HasDerivAt (fun x : ℝ => 1 + x ^ 2 + y₀ ^ 2) (2 * x₀) x₀ := by
        simpa using ((hasDerivAt_pow 2 x₀).const_add 1).add_const (y₀ ^ 2)
      exact ((((ds z₀).comp x₀ lin).sub ((d0 x₀).const_mul (1 - s))).sub_const _).add
        (q.const_mul e)
    have hm : IsLocalMin (fun x => defect h₀ h₁ hₛ s η K t₀ x y₀) x₀ :=
      Eventually.of_forall fun x => hmin t₀ ht₀ x y₀
    linarith [hm.hasDerivAt_eq_zero hd]
  -- first-order condition in `y`
  have hy : s * (deriv (flow hₛ t₀) z₀ - deriv (flow h₁ t₀) y₀) + 2 * e * y₀ = 0 := by
    have lin : HasDerivAt (fun y => (1 - s) * x₀ + s * y) s y₀ := by
      simpa using ((hasDerivAt_id y₀).const_mul s).const_add ((1 - s) * x₀)
    have hd : HasDerivAt (fun y => defect h₀ h₁ hₛ s η K t₀ x₀ y)
        (deriv (flow hₛ t₀) z₀ * s - s * deriv (flow h₁ t₀) y₀ + e * (2 * y₀)) y₀ := by
      have q : HasDerivAt (fun y : ℝ => 1 + x₀ ^ 2 + y ^ 2) (2 * y₀) y₀ := by
        simpa using (hasDerivAt_pow 2 y₀).const_add (1 + x₀ ^ 2)
      exact ((((ds z₀).comp y₀ lin).sub_const _).sub ((d1 y₀).const_mul s)).add
        (q.const_mul e)
    have hm : IsLocalMin (fun y => defect h₀ h₁ hₛ s η K t₀ x₀ y) y₀ :=
      Eventually.of_forall fun y => hmin t₀ ht₀ x₀ y
    linarith [hm.hasDerivAt_eq_zero hd]
  -- second-order condition along the diagonal
  have hxx : 0 ≤ deriv (deriv (flow hₛ t₀)) z₀ - (1 - s) * deriv (deriv (flow h₀ t₀)) x₀
      - s * deriv (deriv (flow h₁ t₀)) y₀ + 4 * e := by
    have sh : ∀ a r : ℝ, HasDerivAt (fun r => a + r) 1 r := fun a r => by
      simpa using (hasDerivAt_id r).const_add a
    have lin : ∀ r : ℝ, HasDerivAt (fun r => (1 - s) * (x₀ + r) + s * (y₀ + r)) 1 r := by
      intro r
      convert ((sh x₀ r).const_mul (1 - s)).add ((sh y₀ r).const_mul s) using 1
      ring
    refine second_deriv_nonneg_of_min
      (g := fun r => defect h₀ h₁ hₛ s η K t₀ (x₀ + r) (y₀ + r))
      (g1 := fun r => deriv (flow hₛ t₀) ((1 - s) * (x₀ + r) + s * (y₀ + r))
        - (1 - s) * deriv (flow h₀ t₀) (x₀ + r) - s * deriv (flow h₁ t₀) (y₀ + r)
        + e * (2 * (x₀ + r) + 2 * (y₀ + r))) ?_ ?_ ?_
    · intro r
      have q : HasDerivAt (fun r : ℝ => 1 + (x₀ + r) ^ 2 + (y₀ + r) ^ 2)
          (2 * (x₀ + r) + 2 * (y₀ + r)) r := by
        convert (((sh x₀ r).pow 2).const_add 1).add ((sh y₀ r).pow 2) using 1
        norm_num
      have a0 := (d0 (x₀ + r)).comp r (sh x₀ r)
      have a1 := (d1 (y₀ + r)).comp r (sh y₀ r)
      have as := (ds ((1 - s) * (x₀ + r) + s * (y₀ + r))).comp r (lin r)
      rw [mul_one] at a0 a1 as
      exact ((as.sub (a0.const_mul (1 - s))).sub (a1.const_mul s)).add (q.const_mul e)
    · have q : HasDerivAt (fun r : ℝ => 2 * (x₀ + r) + 2 * (y₀ + r)) 4 0 := by
        convert ((sh x₀ 0).const_mul 2).add ((sh y₀ 0).const_mul 2) using 1
        norm_num
      have ex : x₀ + 0 = x₀ := add_zero _
      have ey : y₀ + 0 = y₀ := add_zero _
      have ez : (1 - s) * (x₀ + 0) + s * (y₀ + 0) = z₀ := by rw [ex, ey]
      rw [← ex] at dd0
      rw [← ey] at dd1
      rw [← ez] at dds
      have a0 := dd0.comp (0 : ℝ) (sh x₀ 0)
      have a1 := dd1.comp (0 : ℝ) (sh y₀ 0)
      have as := dds.comp (0 : ℝ) (lin 0)
      rw [ex] at a0
      rw [ey] at a1
      rw [ez] at as
      rw [mul_one] at a0 a1 as
      rw [mul_comm 4 e]
      exact ((as.sub (a0.const_mul (1 - s))).sub (a1.const_mul s)).add (q.const_mul e)
    · intro r
      simpa using hmin t₀ ht₀ (x₀ + r) (y₀ + r)
  -- one-sided condition in time
  have htime := deriv_nonpos_of_min_right ht₀pos
    (f := fun t => defect h₀ h₁ hₛ s η K t x₀ y₀)
    (f' := (deriv (deriv (flow hₛ t₀)) z₀ - flow hₛ t₀ z₀ * (deriv (flow hₛ t₀) z₀) ^ 2) / 2
      - (1 - s) * ((deriv (deriv (flow h₀ t₀)) x₀
        - flow h₀ t₀ x₀ * (deriv (flow h₀ t₀) x₀) ^ 2) / 2)
      - s * ((deriv (deriv (flow h₁ t₀)) y₀
        - flow h₁ t₀ y₀ * (deriv (flow h₁ t₀) y₀) ^ 2) / 2)
      + K * e * (1 + x₀ ^ 2 + y₀ ^ 2))
    (by
      have q : HasDerivAt (fun t => η * Real.exp (K * t)) (K * e) t₀ := by
        have h1 : HasDerivAt (fun t => K * t) K t₀ := by
          simpa using (hasDerivAt_id t₀).const_mul K
        convert h1.exp.const_mul η using 1
        rw [he]; ring
      exact (((hasDerivAt_flow_time Hₛ ht₀pos z₀).sub
        ((hasDerivAt_flow_time H₀ ht₀pos x₀).const_mul (1 - s))).sub
        ((hasDerivAt_flow_time H₁ ht₀pos y₀).const_mul s)).add (q.mul_const _))
    (fun t ht => hmin t ⟨ht.1, ht.2.trans ht₀.2⟩ x₀ y₀)
  have hC : flow hₛ t₀ z₀ - (1 - s) * flow h₀ t₀ x₀ - s * flow h₁ t₀ y₀ ≤ 0 := by
    have h1 : 0 ≤ e * (1 + x₀ ^ 2 + y₀ ^ 2) := by positivity
    have h2 : flow hₛ t₀ z₀ - (1 - s) * flow h₀ t₀ x₀ - s * flow h₁ t₀ y₀
        + e * (1 + x₀ ^ 2 + y₀ ^ 2) < 0 := hneg
    linarith
  exact min_point_false he0 hB hx hy hxx htime hC (abs_deriv_flow_le Hₛ t₀ z₀)
    (abs_deriv_flow_le H₀ t₀ x₀) (abs_deriv_flow_le H₁ t₀ y₀) (B0 t₀ ht₀ x₀) (B1 t₀ ht₀ y₀)

/-- **Ehrhard's inequality on the line**, for Lipschitz functions. If
`(1 - s) h₀ x + s h₁ y ≤ hₛ ((1 - s) x + s y)` for all `x, y`, then the same inequality
holds for the probit means under the standard Gaussian measure. -/
theorem ehrhard_line {h₀ h₁ hₛ : ℝ → ℝ} {Λ : ℝ≥0} (H₀ : LipschitzWith Λ h₀)
    (H₁ : LipschitzWith Λ h₁) (Hₛ : LipschitzWith Λ hₛ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hle : ∀ x y, (1 - s) * h₀ x + s * h₁ y ≤ hₛ ((1 - s) * x + s * y)) :
    (1 - s) * probitMean (gaussianReal 0 1) h₀ + s * probitMean (gaussianReal 0 1) h₁
      ≤ probitMean (gaussianReal 0 1) hₛ := by
  obtain ⟨b0, hb0, B0⟩ := exists_flow_growth H₀
  obtain ⟨b1, hb1, B1⟩ := exists_flow_growth H₁
  obtain ⟨bs, hbs, Bs⟩ := exists_flow_growth Hₛ
  -- a common growth constant
  set B := b0 + b1 + bs with hBdef
  have hB : 0 ≤ B := by positivity
  have mono : ∀ {b : ℝ}, b ≤ B → ∀ x : ℝ, b * (1 + |x|) ≤ B * (1 + |x|) := fun hb x => by
    gcongr
  have key : ∀ η : ℝ, 0 < η →
      (1 - s) * flow h₀ 1 0 + s * flow h₁ 1 0
        ≤ flow hₛ 1 0 + η * Real.exp (3 + 4 * Λ * B) := by
    intro η hη
    have := defect_nonneg H₀ H₁ Hₛ hs0 hs1 hle hB
      (fun t ht x => (B0 t ht x).trans (mono (by linarith) x))
      (fun t ht x => (B1 t ht x).trans (mono (by linarith) x))
      (fun t ht x => (Bs t ht x).trans (mono (by linarith) x))
      hη (t := 1) (by simp) 0 0
    simp only [defect, mul_zero, add_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at this
    linarith
  rw [← flow_one_zero h₀, ← flow_one_zero h₁, ← flow_one_zero hₛ]
  -- let `η → 0`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hexp := Real.exp_pos (3 + 4 * Λ * B)
  have := key (ε / Real.exp (3 + 4 * Λ * B)) (by positivity)
  rwa [div_mul_cancel₀ _ hexp.ne'] at this

end DPLean
