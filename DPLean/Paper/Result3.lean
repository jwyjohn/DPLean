import DPLean.Core.Capacity

/-!
# Paper, Result 3: utility is a linear program; dual variables are shadow prices

Source: "多重分组差分隐私", section "结果 3".

With `v = w / σ`, the signal-to-noise ratio is `Σ_i v_i`, and the privacy targets are
the capacities `Σ_{i ∈ u} v_i ≤ μ_j`. `Core/Capacity.lean` has the LP (`Feasible`),
its dual (`FracCover`) and weak duality. This file gives the conclusions of the paper.
-/

open Finset

namespace DPLean.Paper

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U]

/-! ### Conclusion 1: shadow prices -/

omit [Fintype U] in
/-- The feasible set grows with the budgets. So the best SNR is monotone in `μ`. -/
theorem feasible_mono_cap (G : Grouping ι U) {cap cap' : U → ℝ} (h : ∀ u, cap u ≤ cap' u)
    {v : ι → ℝ} (hv : G.Feasible cap v) : G.Feasible cap' v := by
  exact ⟨hv.nonneg, fun u => (hv.le_cap u).trans (h u)⟩

omit [Fintype U] in
/-- A nonnegative combination of feasible vectors is feasible for the same combination
of the budgets. So the best SNR is a concave function of `μ`. -/
theorem feasible_combination (G : Grouping ι U) {cap cap' : U → ℝ} {v v' : ι → ℝ}
    (hv : G.Feasible cap v) (hv' : G.Feasible cap' v') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Feasible (fun u => a * cap u + b * cap' u) (fun i => a * v i + b * v' i) := by
  classical
  -- the weight of a group is linear in the weight vector
  have hw : ∀ u, G.weight (fun i => a * v i + b * v' i) u =
      a * G.weight v u + b * G.weight v' u := by
    intro u
    simp only [Grouping.weight, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ G.records u
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hv.nonneg i)) (mul_nonneg hb (hv'.nonneg i)),
    fun u => ?_⟩
  rw [hw]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv.le_cap u) ha)
    (mul_le_mul_of_nonneg_left (hv'.le_cap u) hb)

/-- **Shadow price.** Let `v` be optimal for the budgets `cap` with the dual certificate
`y`. For any other budgets `cap'`, the best SNR is at most the old SNR plus
`Σ_u (cap' u - cap u) * y u`. So `y u` bounds the gain of one more unit of budget for
group `u`: it is the shadow price (a supergradient of the concave value function). -/
theorem shadow_price (G : Grouping ι U) {cap cap' : U → ℝ} {v v' : ι → ℝ} {y : U → ℝ}
    (hy : G.FracCover y) (heq : ∑ i, v i = ∑ u, cap u * y u) (hv' : G.Feasible cap' v') :
    ∑ i, v' i ≤ ∑ i, v i + ∑ u, (cap' u - cap u) * y u := by
  have h := G.weak_duality hv' hy
  have hsplit : ∑ u, cap' u * y u = ∑ u, cap u * y u + ∑ u, (cap' u - cap u) * y u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [heq]
  linarith

/-- **Shadow price, with the optimal value.** Let `v` be feasible for the budgets `cap`
and let `y` be a dual certificate with the same value. Then the value of `v` is the
best SNR for `cap`. For any other budgets `cap'`, each feasible SNR is at most this
best value plus `Σ_u (cap' u - cap u) * y u`. -/
theorem shadow_price_value (G : Grouping ι U) {cap : U → ℝ} {v : ι → ℝ} {y : U → ℝ}
    (hv : G.Feasible cap v) (hy : G.FracCover y) (heq : ∑ i, v i = ∑ u, cap u * y u) :
    IsGreatest {s | ∃ v₀, G.Feasible cap v₀ ∧ s = ∑ i, v₀ i} (∑ i, v i) ∧
      ∀ (cap' : U → ℝ) (v' : ι → ℝ), G.Feasible cap' v' →
        ∑ i, v' i ≤ ∑ i, v i + ∑ u, (cap' u - cap u) * y u := by
  refine ⟨⟨⟨v, hv, rfl⟩, ?_⟩, fun cap' v' hv' => shadow_price G hy heq hv'⟩
  rintro s ⟨v₀, h₀, rfl⟩
  exact (G.weak_duality h₀ hy).trans_eq heq.symm

/-! ### Conclusion 2: the bottleneck principle -/

/-- **Bottleneck principle.** If the grouping covers all records and each group has the
budget `μ`, then `SNR ≤ N * μ`, where `N` is the number of groups. -/
theorem bottleneck (G : Grouping ι U) (hcov : ∀ i, ∃ u, G.mem i u) {μ : ℝ} {v : ι → ℝ}
    (hv : G.Feasible (fun _ => μ) v) : ∑ i, v i ≤ Fintype.card U * μ := by
  have h := G.total_le_card_mul hv Finset.univ
    (fun i => let ⟨u, hu⟩ := hcov i; ⟨u, Finset.mem_univ _, hu⟩) (fun _ _ => le_rfl)
  simpa using h

/-- **Bottleneck principle for two groupings.** `SNR ≤ min (N₁ μ₁, N₂ μ₂)`. -/
theorem bottleneck_min {U₂ : Type*} [Fintype U₂] (G₁ : Grouping ι U) (G₂ : Grouping ι U₂)
    (hcov₁ : ∀ i, ∃ u, G₁.mem i u) (hcov₂ : ∀ i, ∃ u, G₂.mem i u) {μ₁ μ₂ : ℝ} {v : ι → ℝ}
    (hv : (G₁.sum G₂).Feasible (Sum.elim (fun _ => μ₁) (fun _ => μ₂)) v) :
    ∑ i, v i ≤ min (Fintype.card U * μ₁) (Fintype.card U₂ * μ₂) := by
  have h := (G₁.feasible_sum_iff G₂ _ _ v).1 hv
  exact le_min (bottleneck G₁ hcov₁ h.1) (bottleneck G₂ hcov₂ h.2)

/-- **Balanced grid.** For `A × B` records (one record in each cell), with the record
budget `μ₀`, the row budget `μ₁` and the column budget `μ₂`, the best SNR is exactly
`min (|A| |B| μ₀, |A| μ₁, |B| μ₂)`. -/
theorem grid_optimum {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {μ₀ μ₁ μ₂ : ℝ} (h0 : 0 ≤ μ₀) (h1 : 0 ≤ μ₁) (h2 : 0 ≤ μ₂) :
    IsGreatest {s : ℝ | ∃ v : A × B → ℝ, (∀ c, 0 ≤ v c) ∧ (∀ c, v c ≤ μ₀) ∧
        (∀ a, ∑ b, v (a, b) ≤ μ₁) ∧ (∀ b, ∑ a, v (a, b) ≤ μ₂) ∧ s = ∑ c, v c}
      (min (Fintype.card A * Fintype.card B * μ₀)
        (min (Fintype.card A * μ₁) (Fintype.card B * μ₂))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hw0, hwμ, hrow, hcol, hsum⟩ := grid_attained (A := A) (B := B) h0 h1 h2
    exact ⟨fun _ => min μ₀ (min (μ₁ / Fintype.card B) (μ₂ / Fintype.card A)),
      fun _ => hw0, fun _ => hwμ, hrow, hcol, hsum.symm⟩
  · rintro s ⟨v, -, hrec, hrow, hcol, rfl⟩
    exact grid_upper hrec hrow hcol

/-! ### Conclusion 3: known methods are special cases -/

section UserRecord

variable [DecidableEq U] (user : ι → U)

/-- **User + record.** With the record budget `μ₀` and the user budget `μ₁`, the best
SNR is exactly `Σ_u min (n_u μ₀, μ₁)`. -/
theorem user_record_optimum {μ₀ μ₁ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) :
    IsGreatest {s : ℝ | ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ μ₀) ∧
        (∀ u, ∑ i ∈ univ.filter (fun i => user i = u), v i ≤ μ₁) ∧ s = ∑ i, v i}
      (∑ u, min (numRecords user u * μ₀) μ₁) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hw0, hwμ, huser, hsum⟩ := userRecord_attained user hμ₀ hμ₁
    exact ⟨userRecordWeight user μ₀ μ₁, hw0, hwμ, huser, hsum.symm⟩
  · rintro s ⟨v, -, hrec, huser, rfl⟩
    exact userRecord_upper user hrec huser

/-- **The group size of ELS is a record budget.** With `μ₀ = μ₁ / k`, the best SNR is
`μ₀ * Σ_u min (n_u, k)`: each user gives at most `k` records. So a contribution bound
`k` is the same as the record-level budget `μ₀ = μ₁ / k`. -/
theorem els_group_size {μ₁ k : ℝ} (hμ₁ : 0 < μ₁) (hk : 0 < k) :
    ∑ u, min (numRecords user u * (μ₁ / k)) μ₁ =
      (μ₁ / k) * ∑ u, min (numRecords user u : ℝ) k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [min_mul_eq_mul_min (div_pos hμ₁ hk)]
  congr 2
  field_simp

/-- **Only a user target (ULS).** If the record budget does not bind (`μ₁ ≤ μ₀`) and
each user has a record, the best SNR is `N_users * μ₁`: each user has the total mass
`μ₁`. -/
theorem user_only_optimum {μ₀ μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) (h : μ₁ ≤ μ₀)
    (hne : ∀ u, 0 < numRecords user u) :
    ∑ u, min (numRecords user u * μ₀) μ₁ = Fintype.card U * μ₁ := by
  have hterm : ∀ u, min (numRecords user u * μ₀) μ₁ = μ₁ := fun u => by
    apply min_eq_right
    have h1 : (1 : ℝ) ≤ numRecords user u := by exact_mod_cast hne u
    nlinarith
  rw [Finset.sum_congr rfl fun u _ => hterm u]
  simp [Finset.sum_const, nsmul_eq_mul]

end UserRecord

/-! ### Conclusion 4: the joint problem is at least as hard as each single problem -/

/-- A vector that is feasible for two groupings together is feasible for each of them.
So the joint best SNR is at most each single best SNR. -/
theorem joint_feasible_single {U₂ : Type*} [Fintype U₂] (G₁ : Grouping ι U)
    (G₂ : Grouping ι U₂) {c₁ : U → ℝ} {c₂ : U₂ → ℝ} {v : ι → ℝ}
    (hv : (G₁.sum G₂).Feasible (Sum.elim c₁ c₂) v) : G₁.Feasible c₁ v ∧ G₂.Feasible c₂ v :=
  (G₁.feasible_sum_iff G₂ c₁ c₂ v).1 hv

end DPLean.Paper
