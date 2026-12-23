import DPLean.Extraction.Attain
import DPLean.OneDirection.Probit

/-!
# Extraction of a secret under Gaussian differential privacy: the closed form

For `μ`-Gaussian differential privacy the curve is `g a = Φ (Φ⁻¹ a + μ)` (`gdpCurve`). The closed form needs `μ > 0`, a prior with
`π z > 0` for each `z`, a list budget `m ≥ 1` and `k ≥ 1` copies. The best allocation has the levels
`t z = log (π z) / μ - L - μ / 2`, where the number `L` uses the whole list budget: `∑ z, Φ (t z) = m`. So the largest extraction risk
is `∑ z, π z * Φ (log (π z) / μ - L + μ / 2)`, and a mechanism attains it (`isGreatest_ext_gdp`). If the secret occurs in `k` records,
`μ` becomes `k μ`. A finite solution `L` of the equation exists for `1 ≤ m` below the number of secrets (`exists_gdp_level`).
-/

open Finset

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The curve of `μ`-Gaussian differential privacy as a function on the real numbers: `Φ (Φ⁻¹ a + μ)` for `0 < a < 1`, with the
values `0` and `1` at the ends. -/
noncomputable def gdpCurve (μ : ℝ) (a : ℝ) : ℝ := if a ≤ 0 then 0 else if 1 ≤ a then 1 else Phi (probit a + μ)

theorem gdpCurve_Phi (μ t : ℝ) : gdpCurve μ (Phi t) = Phi (t + μ) := by
  simp [gdpCurve, (Phi_pos t).not_ge, (Phi_lt_one t).not_ge]

theorem gdpCurve_zero (μ : ℝ) : gdpCurve μ 0 = 0 := by
  simp [gdpCurve]

theorem gdpCurve_one (μ : ℝ) : gdpCurve μ 1 = 1 := by
  simp [gdpCurve]

/-- Each point of `[0, 1]` is `0`, `1` or a value of `Phi`. -/
private lemma eq_zero_or_one_or_Phi {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : y = 0 ∨ y = 1 ∨ ∃ s, y = Phi s := by
  rcases hy.1.eq_or_lt with h | h0
  · exact Or.inl h.symm
  rcases hy.2.eq_or_lt with h | h1
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨probit y, (Phi_probit h0 h1).symm⟩)

/-- The function `s ↦ Φ (s + μ) - exp (-(μ t) - μ² / 2) * Φ s` has its maximum at `s = t`: its derivative is
`φ s * (exp (-(μ s) - μ² / 2) - exp (-(μ t) - μ² / 2))`. -/
private lemma Phi_add_sub_le {μ : ℝ} (hμ : 0 ≤ μ) (t s : ℝ) :
    Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s ≤
      Phi (t + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi t := by
  have hphi : ∀ x, phi (x + μ) = phi x * Real.exp (-(μ * x) - μ ^ 2 / 2) := fun x => by
    rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hd : ∀ x, HasDerivAt (fun s => Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s)
      (phi x * (Real.exp (-(μ * x) - μ ^ 2 / 2) - Real.exp (-(μ * t) - μ ^ 2 / 2))) x := fun x => by
    refine (((hasDerivAt_Phi (x + μ)).comp_add_const x μ).sub
      ((hasDerivAt_Phi x).const_mul _)).congr_deriv ?_
    rw [hphi]
    ring
  have hc : Continuous fun s => Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hdiff : Differentiable ℝ fun s => Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s :=
    fun x => (hd x).differentiableAt
  rcases le_total s t with hst | hst
  · refine monotoneOn_of_deriv_nonneg (convex_Iic t) hc.continuousOn hdiff.differentiableOn ?_
      (Set.mem_Iic.2 hst) (Set.mem_Iic.2 le_rfl) hst
    intro x hx
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [(hd x).deriv]
    refine mul_nonneg (phi_pos x).le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    linarith [mul_le_mul_of_nonneg_left hx.le hμ]
  · refine antitoneOn_of_deriv_nonpos (convex_Ici t) hc.continuousOn hdiff.differentiableOn ?_
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hst) hst
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hd x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (phi_pos x).le (sub_nonpos.2 (Real.exp_le_exp.2 ?_))
    linarith [mul_le_mul_of_nonneg_left hx.le hμ]

/-- The tangent line of the curve at the level `t` is above the curve on `[0, 1]`. Its slope is `exp (-(μ t) - μ² / 2)`. -/
theorem gdpCurve_le_tangent {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gdpCurve μ y ≤ Phi (t + μ) + Real.exp (-(μ * t) - μ ^ 2 / 2) * (y - Phi t) := by
  have key := Phi_add_sub_le hμ t
  rcases eq_zero_or_one_or_Phi hy with rfl | rfl | ⟨s, rfl⟩
  · -- the limit at `-∞`
    have hl : Filter.Tendsto (fun s => Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s) Filter.atBot
        (nhds (0 - Real.exp (-(μ * t) - μ ^ 2 / 2) * 0)) :=
      (tendsto_Phi_atBot.comp (Filter.tendsto_atBot_add_const_right _ μ Filter.tendsto_id)).sub
        (tendsto_Phi_atBot.const_mul _)
    have h := le_of_tendsto' hl key
    rw [gdpCurve_zero]
    linarith
  · -- the limit at `+∞`
    have hl : Filter.Tendsto (fun s => Phi (s + μ) - Real.exp (-(μ * t) - μ ^ 2 / 2) * Phi s) Filter.atTop
        (nhds (1 - Real.exp (-(μ * t) - μ ^ 2 / 2) * 1)) :=
      (tendsto_Phi_atTop.comp (Filter.tendsto_atTop_add_const_right _ μ Filter.tendsto_id)).sub
        (tendsto_Phi_atTop.const_mul _)
    have h := le_of_tendsto' hl key
    rw [gdpCurve_one]
    linarith
  · rw [gdpCurve_Phi]
    linarith [key s]

/-- The curve of Gaussian differential privacy satisfies the conditions of a symmetric trade-off function. -/
theorem isTradeoff_gdpCurve {μ : ℝ} (hμ : 0 ≤ μ) : IsTradeoff (gdpCurve μ) := by
  refine ⟨⟨convex_Icc 0 1, ?_⟩, (gdpCurve_zero μ).ge, ?_, gdpCurve_one μ, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hz : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    simp only [smul_eq_mul] at hz ⊢
    obtain rfl : b = 1 - a := by linarith
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with hb | hb
    · obtain rfl : a = 1 := by linarith
      simp
    rcases eq_zero_or_one_or_Phi hz with h | h | ⟨t, h⟩
    · -- the end point `0`
      have h1 := mul_nonneg ha.le hx.1
      have h2 := mul_nonneg hb.le hy.1
      obtain rfl : x = 0 := (mul_eq_zero.1 (by linarith : a * x = 0)).resolve_left ha.ne'
      obtain rfl : y = 0 := (mul_eq_zero.1 (by linarith : (1 - a) * y = 0)).resolve_left hb.ne'
      simp [gdpCurve_zero]
    · -- the end point `1`
      have h1 := mul_nonneg ha.le (sub_nonneg.2 hx.2)
      have h2 := mul_nonneg hb.le (sub_nonneg.2 hy.2)
      have hx1 := (mul_eq_zero.1 (by linarith : a * (1 - x) = 0)).resolve_left ha.ne'
      have hy1 := (mul_eq_zero.1 (by linarith : (1 - a) * (1 - y) = 0)).resolve_left hb.ne'
      obtain rfl : x = 1 := by linarith
      obtain rfl : y = 1 := by linarith
      simp [gdpCurve_one]
    · -- the tangent line at an interior point
      have h1 := mul_le_mul_of_nonneg_left (gdpCurve_le_tangent hμ t hx) ha.le
      have h2 := mul_le_mul_of_nonneg_left (gdpCurve_le_tangent hμ t hy) hb.le
      rw [h, gdpCurve_Phi]
      generalize Real.exp (-(μ * t) - μ ^ 2 / 2) = c at h1 h2
      have h3 : c * (a * x + (1 - a) * y) = c * Phi t := by rw [h]
      linarith
  · intro b hb
    rcases eq_zero_or_one_or_Phi hb with rfl | rfl | ⟨t, rfl⟩
    · simp [gdpCurve_zero]
    · simp [gdpCurve_one]
    · rw [gdpCurve_Phi]
      exact (Phi_lt_one _).le
  · intro b hb
    rcases eq_zero_or_one_or_Phi hb with rfl | rfl | ⟨t, rfl⟩
    · simp [gdpCurve_zero, gdpCurve_one]
    · simp [gdpCurve_zero, gdpCurve_one]
    · rw [gdpCurve_Phi, ← Phi_neg, ← Phi_neg, gdpCurve_Phi]
      exact (congrArg Phi (by ring)).le

/-- `k` records: the `k`-fold iterate of the curve for `μ` is the curve for `k μ`. -/
theorem gdpCurve_iterate (μ : ℝ) (k : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : (gdpCurve μ)^[k] a = gdpCurve (k * μ) a := by
  rcases eq_zero_or_one_or_Phi ha with rfl | rfl | ⟨t, rfl⟩
  · rw [gdpCurve_zero]
    exact Function.iterate_fixed (gdpCurve_zero μ) k
  · rw [gdpCurve_one]
    exact Function.iterate_fixed (gdpCurve_one μ) k
  · rw [gdpCurve_Phi]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, gdpCurve_Phi]
      congr 1
      push_cast
      ring

/-- **The best allocation under Gaussian differential privacy.** If the levels `t z = log (π z) / μ - L - μ / 2` use the whole
budget, then no feasible allocation gives more than `∑ z, π z * Φ (t z + μ)`. -/
theorem gdp_alloc_le {μ : ℝ} (hμ : 0 < μ) {π : Z → ℝ} (hπ : ∀ z, 0 < π z) {m : ℕ} {a : Z → ℝ} (ha : Feasible m a) {L : ℝ}
    (hL : ∑ z, Phi (Real.log (π z) / μ - L - μ / 2) = m) :
    ∑ z, π z * gdpCurve μ (a z) ≤ ∑ z, π z * Phi (Real.log (π z) / μ - L + μ / 2) := by
  have h := alloc_le_of_slope (g := gdpCurve μ) (fun z => (hπ z).le) ha hL
    (s := fun z => Real.exp (-(μ * (Real.log (π z) / μ - L - μ / 2)) - μ ^ 2 / 2)) (Real.exp_pos (μ * L)).le
    (fun z y hy => by
      rw [gdpCurve_Phi]
      exact gdpCurve_le_tangent hμ.le _ hy)
    (fun z => by
      have he : -(μ * (Real.log (π z) / μ - L - μ / 2)) - μ ^ 2 / 2 = μ * L - Real.log (π z) := by
        field_simp
        ring
      simp only [he]
      rw [Real.exp_sub, Real.exp_log (hπ z), mul_div_cancel₀ _ (hπ z).ne'])
  refine h.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
  rw [gdpCurve_Phi]
  congr 2
  ring

/-- The number `L` exists when the list budget is at least `1` and smaller than the number of secrets. -/
theorem exists_gdp_level {μ : ℝ} (hμ : 0 < μ) (π : Z → ℝ) {m : ℕ} (hm : 1 ≤ m) (hmN : m < Fintype.card Z) :
    ∃ L : ℝ, ∑ z, Phi (Real.log (π z) / μ - L - μ / 2) = m := by
  have hc : Continuous fun L : ℝ => ∑ z, Phi (Real.log (π z) / μ - L - μ / 2) :=
    continuous_finsetSum _ fun z _ => continuous_Phi.comp (by fun_prop)
  -- the limits of each level
  have hbot : ∀ z, Filter.Tendsto (fun L : ℝ => Real.log (π z) / μ - L - μ / 2) Filter.atTop Filter.atBot := by
    intro z
    have h := Filter.tendsto_atBot_add_const_left Filter.atTop (Real.log (π z) / μ - μ / 2)
      Filter.tendsto_neg_atTop_atBot
    exact h.congr fun L => by ring
  have htop : ∀ z, Filter.Tendsto (fun L : ℝ => Real.log (π z) / μ - L - μ / 2) Filter.atBot Filter.atTop := by
    intro z
    have h := Filter.tendsto_atTop_add_const_left Filter.atBot (Real.log (π z) / μ - μ / 2)
      Filter.tendsto_neg_atBot_atTop
    exact h.congr fun L => by ring
  have h0 : Filter.Tendsto (fun L : ℝ => ∑ z, Phi (Real.log (π z) / μ - L - μ / 2)) Filter.atTop
      (nhds (∑ _z : Z, (0 : ℝ))) :=
    tendsto_finsetSum _ fun z _ => tendsto_Phi_atBot.comp (hbot z)
  have h1 : Filter.Tendsto (fun L : ℝ => ∑ z, Phi (Real.log (π z) / μ - L - μ / 2)) Filter.atBot
      (nhds (∑ _z : Z, (1 : ℝ))) :=
    tendsto_finsetSum _ fun z _ => tendsto_Phi_atTop.comp (htop z)
  have hm0 : ∑ _z : Z, (0 : ℝ) < m := by
    rw [sum_const_zero]
    exact_mod_cast hm
  have hm1 : (m : ℝ) < ∑ _z : Z, (1 : ℝ) := by
    simpa using hmN
  obtain ⟨L₂, h2⟩ := (h0.eventually (gt_mem_nhds hm0)).exists
  obtain ⟨L₁, h3⟩ := (h1.eventually (lt_mem_nhds hm1)).exists
  exact mem_range_of_exists_le_of_exists_ge hc ⟨L₂, h2.le⟩ ⟨L₁, h3.le⟩

/-- **The exact extraction risk under Gaussian differential privacy.** The secret has the prior `π` and occurs in `k ≥ 1` records.
The attacker gives a list with at most `m ≥ 1` entries. Over all mechanisms that are `μ`-GDP for add/remove of one record, the largest
probability that the list contains the secret is `∑ z, π z * Φ (log (π z) / (k μ) - L + k μ / 2)`, and a mechanism attains it. -/
theorem isGreatest_ext_gdp {μ : ℝ} (hμ : 0 < μ) {π : Z → ℝ} (hπ : ∀ z, 0 < π z) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : ∑ z, Phi (Real.log (π z) / (k * μ) - L - k * μ / 2) = m) :
    IsGreatest {x : ℝ | ∃ (M : Multiset Z → Finset Z → ℝ) (D₀ : Multiset Z), IsMechanism (gdpCurve μ) m M ∧ x = ext π M D₀ k}
      (∑ z, π z * Phi (Real.log (π z) / (k * μ) - L + k * μ / 2)) := by
  have hν : 0 < (k : ℝ) * μ := mul_pos (by exact_mod_cast hk) hμ
  have hg := isTradeoff_gdpCurve hμ.le
  constructor
  · -- the mechanism for the best allocation
    have ha : Feasible m fun z => Phi (Real.log (π z) / (k * μ) - L - k * μ / 2) :=
      ⟨fun z => ⟨(Phi_pos _).le, (Phi_lt_one _).le⟩, hL.le⟩
    obtain ⟨M, hM, -, hk'⟩ := exists_mechanism hg hm ha
    refine ⟨M, 0, hM, sum_congr rfl fun z _ => ?_⟩
    rw [add_zero, hk', gdpCurve_iterate μ k (ha.1 z), gdpCurve_Phi]
    congr 2
    ring
  · rintro _ ⟨M, D₀, hM, rfl⟩
    obtain ⟨hf, hle⟩ := ext_le hg (fun z => (hπ z).le) hM D₀ k
    refine hle.trans (le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (gdp_alloc_le hν hπ hf hL))
    rw [gdpCurve_iterate μ k (hf.1 z)]

/-- The uniform prior on `N` secrets: the exact value is `Φ (Φ⁻¹ (m / N) + k μ)`, the bound of the source at `κ = m / N`. -/
theorem isGreatest_ext_gdp_uniform {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : 1 ≤ m) (hmN : m < Fintype.card Z) {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest {x : ℝ | ∃ (M : Multiset Z → Finset Z → ℝ) (D₀ : Multiset Z), IsMechanism (gdpCurve μ) m M ∧
        x = ext (fun _ => 1 / (Fintype.card Z : ℝ)) M D₀ k}
      (Phi (probit ((m : ℝ) / Fintype.card Z) + k * μ)) := by
  have hN : (0 : ℝ) < Fintype.card Z := by exact_mod_cast (Nat.zero_le m).trans_lt hmN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hP : Phi (probit ((m : ℝ) / Fintype.card Z)) = (m : ℝ) / Fintype.card Z :=
    Phi_probit (div_pos hm0 hN) ((div_lt_one hN).2 (by exact_mod_cast hmN))
  -- each level is `Φ⁻¹ (m / N)`
  have h := isGreatest_ext_gdp (Z := Z) hμ (π := fun _ => 1 / (Fintype.card Z : ℝ)) (fun _ => one_div_pos.2 hN) hm hk
    (L := Real.log (1 / (Fintype.card Z : ℝ)) / (k * μ) - k * μ / 2 - probit ((m : ℝ) / Fintype.card Z)) (by
      rw [sum_congr rfl fun z _ => (congrArg Phi (by ring)).trans hP, sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hN.ne')
  convert h using 1
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
  congr 1
  ring

end Extraction

end DPLean
