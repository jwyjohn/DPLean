import DPLean.Renyi.Basic

/-!
# Sharp group privacy for Rényi differential privacy

Mironov (CSF 2017), Proposition 2: for `α ≥ 2^(c+1)`, a mechanism with `(α, ε)`-RDP for one record has `(α / 2^c, 3^c ε)`-RDP for
a group of `2^c` records. This file gives the sharp form for each `α > 1` and each group size `k ≥ 1`. Put `p = α / (α - 1)`, the
conjugate exponent of `α`.

* `groupOrder α k`: the critical order `β` with `1 - 1/β = (1 - 1/α)^k`;
* `groupFactor α k = 1 + p + ⋯ + p^(k-1) = (α - 1) (p^k - 1)`.

Results: the mechanism has `(β, groupFactor α k * ε)`-RDP for groups of `k` records for each order `1 < β ≤ groupOrder α k`
(`renyi_group`). Now let `ε > 0`. Then the factor is the best one at the order `groupOrder α k` (`renyi_group_sharp`). For each
larger order there is no finite bound that is true for all mechanisms (`renyi_group_order_sharp`).
-/

open MeasureTheory
open scoped ENNReal

namespace DPLean

/-- The critical order of the group guarantee. For `α > 1`, `k ≥ 1` and a positive budget it is the largest order with a finite
bound for all mechanisms. -/
noncomputable def groupOrder (α : ℝ) (k : ℕ) : ℝ := 1 / (1 - (1 - 1 / α) ^ k)

/-- The factor of the group guarantee. For `α > 1`, `k ≥ 1` and a positive budget it is sharp at the critical order. -/
noncomputable def groupFactor (α : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (α / (α - 1)) ^ i

theorem groupFactor_eq {α : ℝ} (hα : 1 < α) (k : ℕ) :
    groupFactor α k = (α - 1) * ((α / (α - 1)) ^ k - 1) := by
  have h1 : α - 1 ≠ 0 := by linarith
  have hc : α / (α - 1) - 1 = 1 / (α - 1) := by field_simp; ring
  have hc0 : α / (α - 1) ≠ 1 := by
    intro h
    rw [h, sub_self] at hc
    exact one_div_ne_zero h1 hc.symm
  rw [groupFactor, geom_sum_eq hc0, hc]
  field_simp

private theorem ratio_mem {α : ℝ} (hα : 1 < α) : 0 < 1 - 1 / α ∧ 1 - 1 / α < 1 := by
  have h0 : 0 < 1 / α := by positivity
  have h1 : 1 / α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  constructor <;> linarith

private theorem one_sub_ratio_pow {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - (1 - 1 / α) ^ k ∧ 1 - (1 - 1 / α) ^ k < 1 := by
  obtain ⟨h0, h1⟩ := ratio_mem hα
  have h2 := pow_pos h0 k
  have h3 := pow_lt_one₀ h0.le h1 (by omega : k ≠ 0)
  constructor <;> linarith

/-- Bernoulli's inequality for `(1 - 1/α)^k`. -/
private theorem bernoulli_ratio {α : ℝ} (hα : 1 < α) (k : ℕ) : 1 - k / α ≤ (1 - 1 / α) ^ k := by
  obtain ⟨h0, h1⟩ := ratio_mem hα
  have h := one_add_mul_le_pow (a := -(1 / α)) (by linarith) k
  calc 1 - k / α = 1 + (k : ℝ) * -(1 / α) := by ring
    _ ≤ (1 + -(1 / α)) ^ k := h
    _ = _ := by rw [← sub_eq_add_neg]

theorem one_lt_groupOrder {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) : 1 < groupOrder α k := by
  obtain ⟨h0, h1⟩ := one_sub_ratio_pow hα hk
  rw [groupOrder, lt_div_iff₀ h0, one_mul]
  exact h1

/-- Comparison with the old order: `α / k ≤ groupOrder α k`. -/
theorem div_le_groupOrder {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) : α / k ≤ groupOrder α k := by
  obtain ⟨h0, -⟩ := one_sub_ratio_pow hα hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hα0 : 0 < α := by linarith
  have h := bernoulli_ratio hα k
  have h2 : 1 - (1 - 1 / α) ^ k ≤ k / α := by linarith
  calc α / k = 1 / (k / α) := by rw [one_div_div]
    _ ≤ groupOrder α k := one_div_le_one_div_of_le h0 h2

/-- Comparison with the old factor: `groupFactor α (2^c) ≤ 3^c` if `2^c ≤ α / 2`, which is the condition in Mironov's
Proposition 2 (`α ≥ 2^(c+1)`). -/
theorem groupFactor_le_three_pow {α : ℝ} {c : ℕ} (hα : 2 ^ (c + 1) ≤ α) : groupFactor α (2 ^ c) ≤ 3 ^ c := by
  induction c with
  | zero => simp [groupFactor]
  | succ c ih =>
    have hpos : (0 : ℝ) < 2 ^ c := by positivity
    have hα' : 2 * 2 ^ (c + 1) ≤ α := by rw [← pow_succ']; exact hα
    have h2k : (2 : ℝ) ^ (c + 1) ≤ α := by
      have : (0 : ℝ) < 2 ^ (c + 1) := by positivity
      linarith
    have hα1 : 1 < α := by
      have : (1 : ℝ) < 2 ^ (c + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hα0 : 0 < α := by linarith
    -- the ratio `(α / (α - 1)) ^ (2 ^ c)` is at most `2`, by Bernoulli's inequality
    have hhalf : (1 : ℝ) / 2 ≤ (1 - 1 / α) ^ (2 ^ c) := by
      refine le_trans ?_ (bernoulli_ratio hα1 (2 ^ c))
      have : ((2 ^ c : ℕ) : ℝ) / α ≤ 1 / 2 := by
        push_cast
        rw [div_le_div_iff₀ hα0 (by norm_num)]
        rw [pow_succ] at h2k
        linarith
      linarith
    have hratio : (α / (α - 1)) ^ (2 ^ c) ≤ 2 := by
      have he : α / (α - 1) = (1 - 1 / α)⁻¹ := by
        rw [one_sub_div hα0.ne', inv_div]
      rw [he, inv_pow]
      calc ((1 - 1 / α) ^ (2 ^ c))⁻¹ ≤ ((1 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hhalf
        _ = 2 := by norm_num
    -- split the sum into two halves
    have hsplit : groupFactor α (2 ^ (c + 1))
        = (1 + (α / (α - 1)) ^ (2 ^ c)) * groupFactor α (2 ^ c) := by
      have h2 : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by ring
      rw [groupFactor, h2, Finset.sum_range_add, groupFactor, add_mul, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => pow_add _ _ _
    have h0 : 0 ≤ groupFactor α (2 ^ c) := by
      have : 0 ≤ α / (α - 1) := div_nonneg hα0.le (by linarith)
      exact Finset.sum_nonneg fun i _ => pow_nonneg this i
    calc groupFactor α (2 ^ (c + 1))
        = (1 + (α / (α - 1)) ^ (2 ^ c)) * groupFactor α (2 ^ c) := hsplit
      _ ≤ 3 * groupFactor α (2 ^ c) := mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ 3 * 3 ^ c := by have := ih h2k; linarith
      _ = 3 ^ (c + 1) := by ring

/-- The Rényi divergence is monotone in the order. -/
private theorem renyiLE_mono_order {Ω : Type*} [MeasurableSpace Ω] {α β t : ℝ} (hβ : 1 < β)
    (hβα : β ≤ α) {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : RenyiLE α t P Q) : RenyiLE β t P Q := by
  have hα1 : 0 < α - 1 := by linarith
  refine ⟨h.1, ?_⟩
  have hm := Measure.measurable_rnDeriv P Q
  have hu : 0 ≤ (β - 1) / (α - 1) := div_nonneg (by linarith) hα1.le
  have hs : 0 ≤ (α - β) / (α - 1) := div_nonneg (by linarith) hα1.le
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := Q) (f := P.rnDeriv Q)
    (g := fun x => P.rnDeriv Q x ^ α) hm.aemeasurable (hm.pow_const α).aemeasurable hs hu
    (by field_simp; ring)
  have hleft : ∀ x, P.rnDeriv Q x ^ β
      = P.rnDeriv Q x ^ ((α - β) / (α - 1)) * (P.rnDeriv Q x ^ α) ^ ((β - 1) / (α - 1)) := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hs
      (mul_nonneg (by linarith) hu)]
    congr 1
    field_simp
    ring
  simp_rw [hleft]
  refine hhold.trans ?_
  rw [Measure.lintegral_rnDeriv h.1, measure_univ, ENNReal.one_rpow, one_mul]
  refine (ENNReal.rpow_le_rpow h.2 hu).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  field_simp

/-- **Two steps.** Hölder's inequality for a pair of divergences, at the critical order `β`. -/
private theorem renyiLE_two_step {Ω : Type*} [MeasurableSpace Ω] {α β β' A ε : ℝ} (hα : 1 < α)
    (hβ : 1 < β) (hβ' : 1 < β') (hrel : 1 - 1 / β = (1 - 1 / β') * (1 - 1 / α))
    {P R Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (h1 : RenyiLE β' A P R) (h2 : RenyiLE α ε R Q) :
    RenyiLE β (α / (α - 1) * A + ε) P Q := by
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ0' : 0 < β' := by linarith
  refine ⟨h1.1.trans h2.1, ?_⟩
  -- the weights of Hölder's inequality
  have hrel' : (β - 1) * (β' * α) = β * ((β' - 1) * (α - 1)) := by
    field_simp at hrel
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = (β - 1) / (α - 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = β / β' := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hα1.le
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have htα : t * (α - 1) = β - 1 := by rw [ht]; field_simp
  have hsβ : s * β' = β := by rw [hs]; field_simp
  have hst : s + t = 1 := by
    have : (s + t - 1) * (β' * (α - 1)) = 0 := by
      have e1 : (s + t - 1) * (β' * (α - 1))
        = (s * β') * (α - 1) + (t * (α - 1)) * β' - β' * (α - 1) := by ring
      rw [e1, htα, hsβ]
      nlinarith
    have h3 : β' * (α - 1) ≠ 0 := by positivity
    have := (mul_eq_zero.mp this).resolve_right h3
    linarith
  have hsum : s + α * t = β := by linarith
  have hu := Measure.measurable_rnDeriv P R
  have hv := Measure.measurable_rnDeriv R Q
  have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := Q)
    (f := fun x => R.rnDeriv Q x * P.rnDeriv R x ^ β') (g := fun x => R.rnDeriv Q x ^ α)
    (hv.mul (hu.pow_const β')).aemeasurable (hv.pow_const α).aemeasurable hs0 ht0 hst
  have hleft : ∫⁻ x, P.rnDeriv Q x ^ β ∂Q
      = ∫⁻ x, (R.rnDeriv Q x * P.rnDeriv R x ^ β') ^ s * (R.rnDeriv Q x ^ α) ^ t ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) h1.1] with x hx
    rw [← hx, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hβ0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hs0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm β' s, hsβ, mul_comm (R.rnDeriv Q x ^ s), mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hs0 (by positivity), hsum]
  rw [hleft]
  refine hhold.trans ?_
  rw [lintegral_rnDeriv_mul h2.1 (hu.pow_const β').aemeasurable]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h1.2 hs0)
    (ENNReal.rpow_le_rpow h2.2 ht0)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add]
  congr 2
  have e2 : (β' - 1) * s = (β - 1) * (α / (α - 1)) := by
    have : (β' - 1) * s = α * t := by linarith
    rw [this, ht]; ring
  calc (β' - 1) * A * s + (α - 1) * ε * t
      = ((β' - 1) * s) * A + (t * (α - 1)) * ε := by ring
    _ = (β - 1) * (α / (α - 1) * A + ε) := by rw [e2, htα]; ring

private theorem one_sub_inv_groupOrder (α : ℝ) (k : ℕ) :
    1 - 1 / groupOrder α k = (1 - 1 / α) ^ k := by
  rw [groupOrder, one_div_one_div]; ring

/-- The chain at the critical order. -/
private theorem renyi_chain_critical {Ω : Type*} [MeasurableSpace Ω] {α ε : ℝ} (hα : 1 < α)
    {k : ℕ} (hk : 1 ≤ k) (P : ℕ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (h : ∀ i < k, RenyiLE α ε (P i) (P (i + 1))) :
    RenyiLE (groupOrder α k) (groupFactor α k * ε) (P 0) (P k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : groupOrder α 1 = α := by simp [groupOrder]
    have h2 : groupFactor α 1 = 1 := by simp [groupFactor]
    rw [h1, h2, one_mul]
    exact h 0 (by omega)
  | succ k hk ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := renyiLE_two_step hα (one_lt_groupOrder hα (by omega : 1 ≤ k + 1))
      (one_lt_groupOrder hα hk)
      (by rw [one_sub_inv_groupOrder, one_sub_inv_groupOrder, pow_succ]) h1 (h k (by omega))
    have h3 : groupFactor α (k + 1) * ε = α / (α - 1) * (groupFactor α k * ε) + ε := by
      have : groupFactor α (k + 1) = α / (α - 1) * groupFactor α k + 1 := by
        rw [groupFactor, geom_sum_succ, groupFactor]
      rw [this]; ring
    rw [h3]
    exact h2

/-- **A chain of `k` steps.** If `D_α (P i ‖ P (i+1)) ≤ ε` for each step, then `D_β (P 0 ‖ P k) ≤ groupFactor α k * ε` for each
order `1 < β ≤ groupOrder α k`. The hypothesis is only for this direction of each step. -/
theorem renyi_chain {Ω : Type*} [MeasurableSpace Ω] {α ε β : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k)
    (P : ℕ → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (h : ∀ i < k, RenyiLE α ε (P i) (P (i + 1)))
    (hβ : 1 < β) (hβk : β ≤ groupOrder α k) : RenyiLE β (groupFactor α k * ε) (P 0) (P k) :=
  renyiLE_mono_order hβ hβk (renyi_chain_critical hα hk P h)

/-- **Group privacy.** The data set `x` has records with values in `X`. If the mechanism `M` has `(α, ε)`-RDP for the replacement
of one record, then it has `(β, groupFactor α k * ε)`-RDP for the replacement of the records in a nonempty set `G` with `k`
elements, for each order `1 < β ≤ groupOrder α k`. The data sets `x` and `y` are equal outside `G`, and they can also agree on a
part of `G`. The number of records does not change. -/
theorem renyi_group {Ω I X : Type*} [MeasurableSpace Ω] [DecidableEq I] {α ε β : ℝ} (hα : 1 < α)
    (M : (I → X) → Measure Ω) [∀ x, IsProbabilityMeasure (M x)]
    (h : ∀ x i a, RenyiLE α ε (M x) (M (Function.update x i a))) {G : Finset I} (hG : G.Nonempty)
    (hβ : 1 < β) (hβk : β ≤ groupOrder α G.card) {x y : I → X} (hxy : ∀ i ∉ G, x i = y i) :
    RenyiLE β (groupFactor α G.card * ε) (M x) (M y) := by
  classical
  -- `z n` is the data set after the change of the first `n` records of `G`
  let e := G.equivFin
  let z : ℕ → I → X := fun n j => if hj : j ∈ G then (if (e ⟨j, hj⟩ : ℕ) < n then y j else x j)
    else x j
  have hz0 : z 0 = x := by
    funext j
    simp [z]
  have hzk : z G.card = y := by
    funext j
    by_cases hj : j ∈ G
    · simp [z, hj]
    · simp [z, hj, hxy j hj]
  have hstep : ∀ i < G.card, RenyiLE α ε (M (z i)) (M (z (i + 1))) := by
    intro i hi
    have hup : z (i + 1) = Function.update (z i) (e.symm ⟨i, hi⟩ : I) (y (e.symm ⟨i, hi⟩)) := by
      funext j
      by_cases hj : j = (e.symm ⟨i, hi⟩ : I)
      · subst hj
        simp [z]
      · rw [Function.update_of_ne hj]
        by_cases hjG : j ∈ G
        · have hne : (e ⟨j, hjG⟩ : ℕ) ≠ i := by
            intro hcon
            apply hj
            have : e ⟨j, hjG⟩ = ⟨i, hi⟩ := Fin.ext hcon
            rw [← this, Equiv.symm_apply_apply]
          have : (e ⟨j, hjG⟩ : ℕ) < i + 1 ↔ (e ⟨j, hjG⟩ : ℕ) < i := by omega
          simp only [z, hjG, dite_eq_left, this]
        · simp [z, hjG]
    rw [hup]
    exact h _ _ _
  have := renyi_chain hα (Finset.card_pos.mpr hG) (fun n => M (z n)) hstep hβ hβk
  simpa only [hz0, hzk] using this

/-! ### The mechanism for the sharpness results -/

/-- The law of one bit that is `true` with probability `p`. -/
private noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem bern_true (p : ℝ) : bern p {true} = ENNReal.ofReal p := by
  simp [bern]

private theorem bern_false (p : ℝ) : bern p {false} = ENNReal.ofReal (1 - p) := by
  simp [bern]

private theorem bern_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bern p) := by
  constructor
  simp only [bern, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

private theorem lintegral_bern (p : ℝ) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bern p) = f true * ENNReal.ofReal p + f false * ENNReal.ofReal (1 - p) := by
  simp [bern, lintegral_add_measure, lintegral_smul_measure, mul_comm]

/-- The Rényi divergence of two laws of one bit. -/
private theorem renyiLE_bern_iff {β t p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (hq1 : q < 1) :
    RenyiLE β t (bern p) (bern q) ↔
      p ^ β * q ^ (1 - β) + (1 - p) ^ β * (1 - q) ^ (1 - β) ≤ Real.exp ((β - 1) * t) := by
  have hp' : 0 < 1 - p := by linarith
  have hq' : 0 < 1 - q := by linarith
  have := bern_prob hq.le hq1.le
  let f : Bool → ℝ≥0∞ := fun b => ENNReal.ofReal (if b then p / q else (1 - p) / (1 - q))
  have hf : Measurable f := measurable_of_countable f
  have hdens : bern p = (bern q).withDensity f := by
    refine Measure.ext_of_singleton fun b => ?_
    rw [withDensity_apply _ (measurableSet_singleton b), lintegral_singleton]
    cases b
    · simp only [f, bern_false, Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq'.ne']
    · simp only [f, bern_true, ite_true]
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq.ne']
  have hac : bern p ≪ bern q := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hrn : (bern p).rnDeriv (bern q) =ᵐ[bern q] f := by
    rw [hdens]; exact Measure.rnDeriv_withDensity _ hf
  have hterm : ∀ a b : ℝ, 0 < a → 0 < b →
      ENNReal.ofReal (a / b) ^ β * ENNReal.ofReal b = ENNReal.ofReal (a ^ β * b ^ (1 - β)) := by
    intro a b ha hb
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.div_rpow ha.le hb.le, Real.rpow_sub hb, Real.rpow_one]
    congr 1
    field_simp
  have hmom : ∫⁻ x, (bern p).rnDeriv (bern q) x ^ β ∂(bern q)
      = ENNReal.ofReal (p ^ β * q ^ (1 - β) + (1 - p) ^ β * (1 - q) ^ (1 - β)) := by
    have h1 : ∫⁻ x, (bern p).rnDeriv (bern q) x ^ β ∂(bern q) = ∫⁻ x, f x ^ β ∂(bern q) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with x hx
      rw [hx]
    rw [h1, lintegral_bern]
    simp only [f, Bool.false_eq_true, ite_false, ite_true]
    rw [hterm p q hp hq, hterm _ _ hp' hq', ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [RenyiLE, hmom, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  exact ⟨fun h => h.2, fun h => ⟨hac, h⟩⟩

/-- The logarithm of the success probability after `j` changes, for the start value `-T`. It solves
`α * ell j + (1 - α) * ell (j + 1) = L`. -/
private noncomputable def ell (α L T : ℝ) (j : ℕ) : ℝ :=
  -((α / (α - 1)) ^ j * T) - L / (α - 1) * groupFactor α j

private theorem ell_zero (α L T : ℝ) : ell α L T 0 = -T := by
  simp [ell, groupFactor]

private theorem ell_step {α : ℝ} (hα : 1 < α) (L T : ℝ) (j : ℕ) :
    α * ell α L T j + (1 - α) * ell α L T (j + 1) = L := by
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : groupFactor α (j + 1) = α / (α - 1) * groupFactor α j + 1 := by
    rw [groupFactor, geom_sum_succ, groupFactor]
  rw [ell, ell, h2, pow_succ]
  field_simp
  ring

private theorem tendsto_ell {α : ℝ} (hα : 1 < α) (L : ℝ) (j : ℕ) :
    Filter.Tendsto (fun T => ell α L T j) Filter.atTop Filter.atBot := by
  have hc : 0 < (α / (α - 1)) ^ j := pow_pos (div_pos (by linarith) (by linarith)) j
  have h1 : Filter.Tendsto (fun T : ℝ => (α / (α - 1)) ^ j * T) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  exact Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_neg_atTop_atBot.comp h1)

private theorem tendsto_exp_ell {α : ℝ} (hα : 1 < α) (L : ℝ) (j : ℕ) :
    Filter.Tendsto (fun T => Real.exp (ell α L T j)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_ell hα L j)

/-- The part of the moment from the output `false` tends to `1`. -/
private theorem tendsto_false_part {α : ℝ} (hα : 1 < α) (L a b : ℝ) (i j : ℕ) :
    Filter.Tendsto (fun T => (1 - Real.exp (ell α L T i)) ^ a * (1 - Real.exp (ell α L T j)) ^ b)
      Filter.atTop (nhds 1) := by
  have h : ∀ (n : ℕ) (z : ℝ), Filter.Tendsto (fun T => (1 - Real.exp (ell α L T n)) ^ z)
      Filter.atTop (nhds 1) := by
    intro n z
    have h1 : Filter.Tendsto (fun T => 1 - Real.exp (ell α L T n)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_exp_ell hα L n).const_sub 1
    simpa using h1.rpow_const (p := z) (Or.inl one_ne_zero)
  simpa using (h i a).mul (h j b)

private theorem exp_lt_one_of_neg {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  simpa using Real.exp_lt_exp.mpr hx

private theorem exp_part (x y β : ℝ) :
    Real.exp x ^ β * Real.exp y ^ (1 - β) = Real.exp (β * x + (1 - β) * y) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1; ring

/-- For large `T`, each forward step and each backward step has divergence at most `ε`. -/
private theorem eventually_steps {α ε L : ℝ} (hα : 1 < α)
    (hL : Real.exp L + 1 < Real.exp ((α - 1) * ε)) (j : ℕ) :
    ∀ᶠ T in Filter.atTop,
      RenyiLE α ε (bern (Real.exp (ell α L T j))) (bern (Real.exp (ell α L T (j + 1)))) ∧
      RenyiLE α ε (bern (Real.exp (ell α L T (j + 1)))) (bern (Real.exp (ell α L T j))) := by
  have hE : 1 < Real.exp ((α - 1) * ε) := by linarith [Real.exp_pos L]
  -- the forward moment tends to `e^L + 1`
  have hfw : Filter.Tendsto (fun T => Real.exp L
      + (1 - Real.exp (ell α L T j)) ^ α * (1 - Real.exp (ell α L T (j + 1))) ^ (1 - α))
      Filter.atTop (nhds (Real.exp L + 1)) := (tendsto_false_part hα L _ _ _ _).const_add _
  -- the backward moment tends to `1`
  have hexpo : Filter.Tendsto (fun T => α * ell α L T (j + 1) + (1 - α) * ell α L T j)
      Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' _ ?_ (Filter.tendsto_atBot_add_const_right _ (-L)
      (tendsto_ell hα L (j + 1)))
    filter_upwards [(tendsto_ell hα L j).eventually_le_atBot 0,
      (tendsto_ell hα L (j + 1)).eventually_le_atBot 0] with T h1 h2
    have h3 := ell_step hα L T j
    nlinarith
  have hbw : Filter.Tendsto (fun T => Real.exp (α * ell α L T (j + 1) + (1 - α) * ell α L T j)
      + (1 - Real.exp (ell α L T (j + 1))) ^ α * (1 - Real.exp (ell α L T j)) ^ (1 - α))
      Filter.atTop (nhds 1) := by
    simpa using (Real.tendsto_exp_atBot.comp hexpo).add (tendsto_false_part hα L α (1 - α) (j + 1) j)
  filter_upwards [hfw.eventually_lt_const hL, hbw.eventually_lt_const hE,
    (tendsto_ell hα L j).eventually_lt_atBot 0,
    (tendsto_ell hα L (j + 1)).eventually_lt_atBot 0] with T h1 h2 h3 h4
  constructor
  · rw [renyiLE_bern_iff (Real.exp_pos _) (exp_lt_one_of_neg h3) (Real.exp_pos _)
      (exp_lt_one_of_neg h4), exp_part, ell_step hα]
    exact h1.le
  · rw [renyiLE_bern_iff (Real.exp_pos _) (exp_lt_one_of_neg h4) (Real.exp_pos _)
      (exp_lt_one_of_neg h3), exp_part]
    exact h2.le

/-- The number of records with the value `true`. -/
private def count {k : ℕ} (x : Fin k → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

private theorem count_le {k : ℕ} (x : Fin k → Bool) : count x ≤ k := by
  simpa [count] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun i => x i = true

private theorem count_false (k : ℕ) : count (fun _ : Fin k => false) = 0 := by
  simp [count]

private theorem count_true (k : ℕ) : count (fun _ : Fin k => true) = k := by
  simp [count]

private theorem count_update_true {k : ℕ} (x : Fin k → Bool) (i : Fin k) (hx : x i = false) :
    count (Function.update x i true) = count x + 1 := by
  have h : (Finset.univ.filter fun j => Function.update x i true j = true)
      = insert i (Finset.univ.filter fun j => x j = true) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [count, h, Finset.card_insert_of_notMem (by simp [hx]), count]

private theorem count_update {k : ℕ} (x : Fin k → Bool) (i : Fin k) (a : Bool) :
    Function.update x i a = x ∨ count (Function.update x i a) = count x + 1 ∨
      count x = count (Function.update x i a) + 1 := by
  by_cases ha : a = x i
  · left; rw [ha, Function.update_eq_self]
  · right
    cases a
    · right
      have hx : x i = true := by simpa using Ne.symm ha
      have h := count_update_true (Function.update x i false) i (by simp)
      rwa [Function.update_idem, ← hx, Function.update_eq_self] at h
    · left
      exact count_update_true x i (by simpa using Ne.symm ha)

/-- The mechanism that publishes one bit, with a success probability that depends on the number of
records with the value `true`. -/
private noncomputable def mech (α L T : ℝ) (k : ℕ) (x : Fin k → Bool) : Measure Bool :=
  bern (Real.exp (ell α L T (count x)))

/-- For large `T` the mechanism has `(α, ε)`-RDP for the change of one record, and all the success
probabilities are smaller than `1`. -/
private theorem eventually_mech {α ε L : ℝ} (hα : 1 < α)
    (hL : Real.exp L + 1 < Real.exp ((α - 1) * ε)) (k : ℕ) :
    ∀ᶠ T in Filter.atTop, (∀ j ≤ k, ell α L T j < 0) ∧
      (∀ x, IsProbabilityMeasure (mech α L T k x)) ∧
      ∀ x i a, RenyiLE α ε (mech α L T k x) (mech α L T k (Function.update x i a)) := by
  have h1 : ∀ᶠ T in Filter.atTop, ∀ j ∈ Finset.range (k + 1), ell α L T j < 0 :=
    (Filter.eventually_all_finset _).mpr fun j _ => (tendsto_ell hα L j).eventually_lt_atBot 0
  have h2 := (Filter.eventually_all_finset (Finset.range (k + 1))).mpr
    fun j _ => eventually_steps hα hL j
  filter_upwards [h1, h2] with T hT1 hT2
  have hneg : ∀ j ≤ k, ell α L T j < 0 := fun j hj => hT1 j (Finset.mem_range.mpr (by omega))
  refine ⟨hneg, fun x => bern_prob (Real.exp_pos _).le
    (exp_lt_one_of_neg (hneg _ (count_le x))).le, fun x i a => ?_⟩
  rcases count_update x i a with h | h | h
  · -- no change: the moment is `1`
    rw [h, mech]
    have hp := exp_lt_one_of_neg (hneg _ (count_le x))
    have hp0 := Real.exp_pos (ell α L T (count x))
    rw [renyiLE_bern_iff hp0 hp hp0 hp, ← Real.rpow_add hp0, ← Real.rpow_add (by linarith)]
    simp only [add_sub_cancel, Real.rpow_one]
    linarith [Real.exp_pos L]
  · rw [mech, mech, h]
    exact (hT2 _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le x)))).1
  · rw [mech, mech, h]
    exact (hT2 _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (count_le (Function.update x i a))))).2

/-- The exponent of the moment for the change of all the records. -/
private theorem ell_total (α L T β : ℝ) (k : ℕ) :
    β * ell α L T 0 + (1 - β) * ell α L T k
      = ((β - 1) * (α / (α - 1)) ^ k - β) * T
        + (β - 1) * groupFactor α k * (L / (α - 1)) := by
  rw [ell_zero, ell]; ring

private theorem groupOrder_mul_pow {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    (groupOrder α k - 1) * (α / (α - 1)) ^ k = groupOrder α k := by
  have h0 : 0 < groupOrder α k := by linarith [one_lt_groupOrder hα hk]
  have h1 : groupOrder α k - 1 = groupOrder α k * (1 - 1 / α) ^ k := by
    rw [← one_sub_inv_groupOrder]; field_simp
  have h2 : (1 - 1 / α) * (α / (α - 1)) = 1 := by
    have : α - 1 ≠ 0 := by linarith
    have : α ≠ 0 := by linarith
    field_simp
  rw [h1, mul_assoc, ← mul_pow, h2, one_pow, mul_one]

private theorem groupOrder_mul_factor {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    (groupOrder α k - 1) * groupFactor α k = α - 1 := by
  have h := groupOrder_mul_pow hα hk
  rw [groupFactor_eq hα]
  calc (groupOrder α k - 1) * ((α - 1) * ((α / (α - 1)) ^ k - 1))
      = (α - 1) * ((groupOrder α k - 1) * (α / (α - 1)) ^ k - (groupOrder α k - 1)) := by ring
    _ = α - 1 := by rw [h]; ring

/-- The parameter `L` for a privacy level `ε' < ε`. -/
private theorem exists_param {α ε ε' : ℝ} (hα : 1 < α) (hε' : 0 < ε') (h : ε' < ε) :
    ∃ L, Real.exp L + 1 = Real.exp ((α - 1) * ε') ∧ Real.exp L + 1 < Real.exp ((α - 1) * ε) := by
  have hα1 : 0 < α - 1 := by linarith
  have h1 : 0 < Real.exp ((α - 1) * ε') - 1 := by
    have := Real.one_lt_exp_iff.mpr (mul_pos hα1 hε'); linarith
  refine ⟨Real.log (Real.exp ((α - 1) * ε') - 1), ?_, ?_⟩
  · rw [Real.exp_log h1]; ring
  · rw [Real.exp_log h1, sub_add_cancel]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hα1)

/-- The moment for the change of all the records decides the claim on the group. -/
private theorem not_renyiLE_mech {α L T β t : ℝ} {k : ℕ} (hneg : ∀ j ≤ k, ell α L T j < 0)
    (h : Real.exp ((β - 1) * t) < Real.exp (β * ell α L T 0 + (1 - β) * ell α L T k)
      + (1 - Real.exp (ell α L T 0)) ^ β * (1 - Real.exp (ell α L T k)) ^ (1 - β)) :
    ¬ RenyiLE β t (mech α L T k fun _ => false) (mech α L T k fun _ => true) := by
  rw [mech, mech, count_false, count_true,
    renyiLE_bern_iff (Real.exp_pos _) (exp_lt_one_of_neg (hneg 0 (Nat.zero_le k))) (Real.exp_pos _)
      (exp_lt_one_of_neg (hneg k le_rfl)), exp_part]
  exact not_le.mpr h

/-- **The factor is sharp.** Fix `α > 1`, `ε > 0` and `k ≥ 1`. For each `t < groupFactor α k * ε` there is a mechanism on `k` bits
with one output bit that has `(α, ε)`-RDP for the change of one record, and `D_β (M 0 ‖ M 1) > t` at the order
`β = groupOrder α k`. The mechanism depends on `t`. -/
theorem renyi_group_sharp {α ε t : ℝ} (hα : 1 < α) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) (ht : t < groupFactor α k * ε) :
    ∃ M : (Fin k → Bool) → Measure Bool, (∀ x, IsProbabilityMeasure (M x)) ∧
      (∀ x i a, RenyiLE α ε (M x) (M (Function.update x i a))) ∧
      ¬ RenyiLE (groupOrder α k) t (M fun _ => false) (M fun _ => true) := by
  have hα1 : 0 < α - 1 := by linarith
  have hβ1 : 0 < groupOrder α k - 1 := by linarith [one_lt_groupOrder hα hk]
  have hmf := groupOrder_mul_factor hα hk
  have hκ : 0 < groupFactor α k := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hβ1.le (not_lt.mp hcon)
    linarith
  -- a privacy level `ε' < ε` with `t < groupFactor α k * ε'`
  obtain ⟨ε', h1, h2⟩ := exists_between (max_lt hε ((div_lt_iff₀' hκ).mpr ht))
  have hε' : 0 < ε' := (le_max_left _ _).trans_lt h1
  have htε' : t < groupFactor α k * ε' := (div_lt_iff₀' hκ).mp ((le_max_right _ _).trans_lt h1)
  obtain ⟨L, hL1, hL2⟩ := exists_param hα hε' h2
  -- the moment tends to `e^((α - 1) ε')`
  have hexpo : ∀ T, groupOrder α k * ell α L T 0 + (1 - groupOrder α k) * ell α L T k = L := by
    intro T
    rw [ell_total, groupOrder_mul_pow hα hk, hmf]
    field_simp
    ring
  have hlim := (tendsto_false_part hα L (groupOrder α k) (1 - groupOrder α k) 0 k).const_add
    (Real.exp L)
  have hlt : Real.exp ((groupOrder α k - 1) * t) < Real.exp L + 1 := by
    rw [hL1, ← hmf, mul_assoc]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htε' hβ1)
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ :=
    ((hlim.eventually_const_lt hlt).and (eventually_mech hα hL2 k)).exists
  exact ⟨mech α L T k, hT3, hT4, not_renyiLE_mech hT2 (by rw [hexpo]; exact hT1)⟩

/-- **The order is sharp.** Fix `α > 1`, `ε > 0` and `k ≥ 1`. For each order `β > groupOrder α k` and each number `t` there is a
mechanism on `k` bits that has `(α, ε)`-RDP for the change of one record, and `D_β (M 0 ‖ M 1) > t`. The mechanism depends on `β`
and `t`. -/
theorem renyi_group_order_sharp {α ε β : ℝ} (hα : 1 < α) (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hβ : groupOrder α k < β) (t : ℝ) :
    ∃ M : (Fin k → Bool) → Measure Bool, (∀ x, IsProbabilityMeasure (M x)) ∧
      (∀ x i a, RenyiLE α ε (M x) (M (Function.update x i a))) ∧
      ¬ RenyiLE β t (M fun _ => false) (M fun _ => true) := by
  obtain ⟨L, -, hL2⟩ := exists_param hα (half_pos hε) (half_lt_self hε)
  -- the coefficient of `T` in the exponent is positive
  have hcoef : 0 < (β - 1) * (α / (α - 1)) ^ k - β := by
    have h1 := groupOrder_mul_pow hα hk
    have h2 : 1 < (α / (α - 1)) ^ k := by
      refine one_lt_pow₀ ?_ (by omega)
      rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith [mul_pos (sub_pos.mpr hβ) (sub_pos.mpr h2)]
  have hexpo : Filter.Tendsto (fun T => β * ell α L T 0 + (1 - β) * ell α L T k)
      Filter.atTop Filter.atTop := by
    simp_rw [ell_total]
    exact Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_id.const_mul_atTop hcoef)
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ :=
    ((hexpo.eventually_gt_atTop ((β - 1) * t)).and (eventually_mech hα hL2 k)).exists
  refine ⟨mech α L T k, hT3, hT4, not_renyiLE_mech hT2 ?_⟩
  have h0 := exp_lt_one_of_neg (hT2 0 (Nat.zero_le k))
  have hk1 := exp_lt_one_of_neg (hT2 k le_rfl)
  have h3 : 0 ≤ (1 - Real.exp (ell α L T 0)) ^ β * (1 - Real.exp (ell α L T k)) ^ (1 - β) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  linarith [Real.exp_lt_exp.mpr hT1]

end DPLean
