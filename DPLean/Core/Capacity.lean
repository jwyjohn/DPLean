import DPLean.Core.Sensitivity

/-!
# Capacity: the linear program of record weights

Each record `i` gets a weight `v i ≥ 0` (in units of signal for each unit of noise).
Each group `u` has a capacity `cap u` (its privacy budget `μ`). A weight vector is
*feasible* when the total weight of each group is at most its capacity.
The utility is the total weight `Σ_i v i`.

To work with several groupings at once, put the groups of all groupings in one type
(see `Grouping.sum`) and give each group the budget of its grouping.

* `weak_duality`: each fractional cover `y` gives the upper bound `Σ_u cap u * y u`.
* `total_le_card_mul`: the bottleneck principle `Σ v ≤ N_j * μ_j`.
* `optimal_of_certificate`: a feasible `v` and a cover `y` with equal values are both
  optimal. This lets us verify an optimum without a general duality theorem.
* closed forms: user + record (`userRecord_*`), balanced grid (`grid_*`).
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U]

namespace Grouping

/-- The set of groups that contain record `i`. -/
def groupsOf (G : Grouping ι U) (i : ι) : Set U := {u | G.mem i u}

/-- The weight vector `v` is feasible for the capacities `cap`. -/
structure Feasible (G : Grouping ι U) (cap : U → ℝ) (v : ι → ℝ) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ i, 0 ≤ v i
  /-- The weight of each group is at most its capacity. -/
  le_cap : ∀ u, G.weight v u ≤ cap u

/-- `y` is a fractional cover: nonnegative prices on the groups such that the prices
of the groups of each record sum to at least 1. This is the dual of the weight LP. -/
structure FracCover (G : Grouping ι U) (y : U → ℝ) : Prop where
  /-- Prices are nonnegative. -/
  nonneg : ∀ u, 0 ≤ y u
  /-- The groups of each record have total price at least 1. -/
  cover : ∀ i, 1 ≤ ∑ u, (G.groupsOf i).indicator y u

/-- **Weak duality.** The total weight of a feasible vector is at most the cost
`Σ_u cap u * y u` of each fractional cover. The prices `y u` are the shadow prices of
the budgets. -/
theorem weak_duality (G : Grouping ι U) {cap : U → ℝ} {v : ι → ℝ} {y : U → ℝ}
    (hv : G.Feasible cap v) (hy : G.FracCover y) : ∑ i, v i ≤ ∑ u, cap u * y u := by
  classical
  -- each record: `v i ≤ v i * (price of its groups) = Σ_u y u * [i ∈ u] v i`
  have key : ∀ i, v i ≤ ∑ u, y u * (G.records u).indicator v i := by
    intro i
    have h1 := hy.cover i
    have heq : ∑ u, y u * (G.records u).indicator v i
        = v i * ∑ u, (G.groupsOf i).indicator y u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Set.indicator_apply, groupsOf, records, Set.mem_ofPred_eq]
      split_ifs <;> ring
    rw [heq]
    nlinarith [hv.nonneg i]
  calc ∑ i, v i ≤ ∑ i, ∑ u, y u * (G.records u).indicator v i :=
        Finset.sum_le_sum fun i _ => key i
    _ = ∑ u, y u * G.weight v u := by
        rw [Finset.sum_comm]; simp only [weight, Finset.mul_sum]
    _ ≤ ∑ u, cap u * y u := Finset.sum_le_sum fun u _ => by
        rw [mul_comm (cap u)]
        exact mul_le_mul_of_nonneg_left (hv.le_cap u) (hy.nonneg u)


/-- **Certificate of optimality.** If a feasible `v` and a fractional cover `y` have
the same value, then `v` has the largest total weight among all feasible vectors. -/
theorem optimal_of_certificate (G : Grouping ι U) {cap : U → ℝ} {v : ι → ℝ} {y : U → ℝ}
    (_hv : G.Feasible cap v) (hy : G.FracCover y) (heq : ∑ i, v i = ∑ u, cap u * y u)
    {v' : ι → ℝ} (hv' : G.Feasible cap v') : ∑ i, v' i ≤ ∑ i, v i := by
  rw [heq]
  exact G.weak_duality hv' hy

/-- **Certificate of optimality, dual side.** With the same certificate, the fractional
cover `y` has the smallest cost among all fractional covers. So `y` gives the shadow
prices of the budgets. -/
theorem dual_optimal_of_certificate (G : Grouping ι U) {cap : U → ℝ} {v : ι → ℝ} {y : U → ℝ}
    (hv : G.Feasible cap v) (heq : ∑ i, v i = ∑ u, cap u * y u) {y' : U → ℝ}
    (hy' : G.FracCover y') : ∑ u, cap u * y u ≤ ∑ u, cap u * y' u := by
  rw [← heq]
  exact G.weak_duality hv hy'

/-- **Bottleneck principle.** If the groups in `T` cover all records and each has
capacity at most `μ`, the total weight is at most `|T| * μ`. For a grouping `j` with
`N_j` groups and budget `μ_j` this reads `SNR ≤ N_j * μ_j`. -/
theorem total_le_card_mul (G : Grouping ι U) {cap : U → ℝ} {v : ι → ℝ}
    (hv : G.Feasible cap v) (T : Finset U) (hcov : ∀ i, ∃ u ∈ T, G.mem i u) {μ : ℝ}
    (hcap : ∀ u ∈ T, cap u ≤ μ) : ∑ i, v i ≤ T.card * μ := by
  classical
  -- the indicator of `T` is a fractional cover
  let y : U → ℝ := fun u => if u ∈ T then 1 else 0
  have hy : G.FracCover y := by
    refine ⟨fun u => by simp only [y]; split_ifs <;> norm_num, fun i => ?_⟩
    obtain ⟨u₀, hu₀T, hu₀⟩ := hcov i
    have hnn : ∀ u ∈ (univ : Finset U), 0 ≤ (G.groupsOf i).indicator y u := fun u _ =>
      Set.indicator_nonneg (fun u _ => by simp only [y]; split_ifs <;> norm_num) u
    have h := Finset.single_le_sum hnn (mem_univ u₀)
    have hval : (G.groupsOf i).indicator y u₀ = 1 := by
      rw [Set.indicator_of_mem (show u₀ ∈ G.groupsOf i from hu₀)]
      simp [y, hu₀T]
    linarith
  calc ∑ i, v i ≤ ∑ u, cap u * y u := G.weak_duality hv hy
    _ = ∑ u ∈ T, cap u := by
        simp only [y, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        congr 1
        ext u; simp
    _ ≤ T.card * μ := by
        have := Finset.sum_le_card_nsmul T cap μ hcap
        simpa [nsmul_eq_mul] using this


/-- The disjoint union of two groupings of the same records. Use it to put several
groupings into one capacity problem. -/
def sum {U₁ U₂ : Type*} (G₁ : Grouping ι U₁) (G₂ : Grouping ι U₂) : Grouping ι (U₁ ⊕ U₂) :=
  ⟨fun i u => Sum.elim (G₁.mem i) (G₂.mem i) u⟩

/-- Feasibility for a union of groupings is feasibility for both. -/
theorem feasible_sum_iff {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] (G₁ : Grouping ι U₁)
    (G₂ : Grouping ι U₂) (c₁ : U₁ → ℝ) (c₂ : U₂ → ℝ) (v : ι → ℝ) :
    (G₁.sum G₂).Feasible (Sum.elim c₁ c₂) v ↔ G₁.Feasible c₁ v ∧ G₂.Feasible c₂ v := by
  have h₁ : ∀ u, (G₁.sum G₂).weight v (Sum.inl u) = G₁.weight v u := fun _ => rfl
  have h₂ : ∀ u, (G₁.sum G₂).weight v (Sum.inr u) = G₂.weight v u := fun _ => rfl
  constructor
  · rintro ⟨hn, hc⟩
    exact ⟨⟨hn, fun u => by simpa [h₁] using hc (Sum.inl u)⟩,
      ⟨hn, fun u => by simpa [h₂] using hc (Sum.inr u)⟩⟩
  · rintro ⟨⟨hn, hc₁⟩, ⟨_, hc₂⟩⟩
    refine ⟨hn, ?_⟩
    rintro (u | u)
    · simpa [h₁] using hc₁ u
    · simpa [h₂] using hc₂ u

end Grouping

/-! ### Closed form: one user grouping and a record-level cap -/

section UserRecord

variable [DecidableEq U] (user : ι → U)

/-- The number of records of user `u`. -/
def numRecords (u : U) : ℕ := (univ.filter fun i => user i = u).card

/-- **User + record: upper bound.** With a cap `μ₀` on each record and a budget `μ₁`
for each user, the total weight is at most `Σ_u min (n_u * μ₀, μ₁)`. -/
theorem userRecord_upper {μ₀ μ₁ : ℝ} {v : ι → ℝ} (hrec : ∀ i, v i ≤ μ₀)
    (huser : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), v i ≤ μ₁) :
    ∑ i, v i ≤ ∑ u, min (numRecords user u * μ₀) μ₁ := by
  rw [← Finset.sum_fiberwise univ user v]
  refine Finset.sum_le_sum fun u _ => le_min ?_ (huser u)
  have := Finset.sum_le_card_nsmul (univ.filter fun i => user i = u) v μ₀ (fun i _ => hrec i)
  simpa [numRecords, nsmul_eq_mul] using this


/-- The optimal weights for user + record: `min (μ₀, μ₁ / n_u)` for a record of user `u`.
When the record budget does not bind (`μ₁ ≤ μ₀`), each record of user `u` has the
weight `μ₁ / n_u`. This is the user average of ULS. -/
noncomputable def userRecordWeight (μ₀ μ₁ : ℝ) (i : ι) : ℝ :=
  min μ₀ (μ₁ / numRecords user (user i))

omit [Fintype U] in
/-- The total weight of one user under `userRecordWeight`. -/
private theorem userRecord_fiber (μ₀ μ₁ : ℝ) (u : U) :
    ∑ i ∈ univ.filter (fun i => user i = u), userRecordWeight user μ₀ μ₁ i
      = numRecords user u * min μ₀ (μ₁ / numRecords user u) := by
  rw [Finset.sum_congr rfl (g := fun _ => min μ₀ (μ₁ / numRecords user u))]
  · simp [numRecords, nsmul_eq_mul]
  · intro i hi
    simp only [userRecordWeight, (Finset.mem_filter.1 hi).2]

/-- **User + record: the bound is attained.** -/
theorem userRecord_attained {μ₀ μ₁ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) :
    (∀ i, 0 ≤ userRecordWeight user μ₀ μ₁ i) ∧
    (∀ i, userRecordWeight user μ₀ μ₁ i ≤ μ₀) ∧
    (∀ u, ∑ i ∈ univ.filter (fun i => user i = u), userRecordWeight user μ₀ μ₁ i ≤ μ₁) ∧
    ∑ i, userRecordWeight user μ₀ μ₁ i = ∑ u, min (numRecords user u * μ₀) μ₁ := by
  -- closed form of one user's total
  have hfib : ∀ u, numRecords user u * min μ₀ (μ₁ / numRecords user u)
      = min (numRecords user u * μ₀) μ₁ := by
    intro u
    rcases Nat.eq_zero_or_pos (numRecords user u) with h0 | hpos
    · simp [h0, hμ₁]
    · have hn : (0 : ℝ) < numRecords user u := by exact_mod_cast hpos
      rw [mul_min_of_nonneg _ _ hn.le, mul_div_cancel₀ _ hn.ne']
  refine ⟨fun i => le_min hμ₀ (div_nonneg hμ₁ (Nat.cast_nonneg _)),
    fun i => min_le_left _ _, fun u => ?_, ?_⟩
  · rw [userRecord_fiber, hfib]; exact min_le_right _ _
  · rw [← Finset.sum_fiberwise univ user]
    exact Finset.sum_congr rfl fun u _ => by rw [userRecord_fiber, hfib]


/-- The contribution cap of ELS: with `k = μ₁ / μ₀`, a user contributes
`μ₀ * min (n_u, k)`. A group size `k` in ELS is the same as a record budget
`μ₀ = μ₁ / k`. -/
theorem min_mul_eq_mul_min {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (n : ℕ) :
    min (n * μ₀) μ₁ = μ₀ * min (n : ℝ) (μ₁ / μ₀) := by
  rw [mul_min_of_nonneg _ _ hμ₀.le, mul_div_cancel₀ _ hμ₀.ne', mul_comm]

end UserRecord

/-! ### Closed form: the balanced grid -/

section Grid

variable {A : Type*} {B : Type*} [Fintype A] [Fintype B]

/-- **Balanced grid: upper bound.** Records are the cells of a grid `A × B` (for
example user × topic, one record in each cell). With budgets `μ₀` (record), `μ₁` (row)
and `μ₂` (column), the total weight is at most
`min (|A| |B| μ₀, |A| μ₁, |B| μ₂)`. -/
theorem grid_upper {μ₀ μ₁ μ₂ : ℝ} {v : A × B → ℝ} (hrec : ∀ c, v c ≤ μ₀)
    (hrow : ∀ a, ∑ b, v (a, b) ≤ μ₁) (hcol : ∀ b, ∑ a, v (a, b) ≤ μ₂) :
    ∑ c, v c ≤ min (Fintype.card A * Fintype.card B * μ₀)
      (min (Fintype.card A * μ₁) (Fintype.card B * μ₂)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · have := Finset.sum_le_card_nsmul (univ : Finset (A × B)) v μ₀ (fun c _ => hrec c)
    simpa [nsmul_eq_mul, Fintype.card_prod, mul_assoc] using this
  · rw [Fintype.sum_prod_type]
    have := Finset.sum_le_card_nsmul (univ : Finset A) _ μ₁ (fun a _ => hrow a)
    simpa [nsmul_eq_mul] using this
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have := Finset.sum_le_card_nsmul (univ : Finset B) _ μ₂ (fun b _ => hcol b)
    simpa [nsmul_eq_mul] using this


/-- **Balanced grid: the bound is attained** by the constant weight
`min (μ₀, μ₁ / |B|, μ₂ / |A|)`. So on a balanced grid the joint problem is exactly as
hard as its hardest single budget. -/
theorem grid_attained [Nonempty A] [Nonempty B] {μ₀ μ₁ μ₂ : ℝ} (h0 : 0 ≤ μ₀) (h1 : 0 ≤ μ₁)
    (h2 : 0 ≤ μ₂) :
    let w : ℝ := min μ₀ (min (μ₁ / Fintype.card B) (μ₂ / Fintype.card A))
    0 ≤ w ∧ w ≤ μ₀ ∧ (∀ _a : A, ∑ _b : B, w ≤ μ₁) ∧ (∀ _b : B, ∑ _a : A, w ≤ μ₂) ∧
    ∑ _c : A × B, w = min (Fintype.card A * Fintype.card B * μ₀)
      (min (Fintype.card A * μ₁) (Fintype.card B * μ₂)) := by
  intro w
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hw0 : 0 ≤ w := le_min h0 (le_min (div_nonneg h1 hB.le) (div_nonneg h2 hA.le))
  have hw1 : w ≤ μ₁ / Fintype.card B := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ μ₂ / Fintype.card A := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hw0, min_le_left _ _, fun _ => ?_, fun _ => ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card B : ℝ) * w ≤ Fintype.card B * (μ₁ / Fintype.card B) := by gcongr
      _ = μ₁ := mul_div_cancel₀ _ hB.ne'
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card A : ℝ) * w ≤ Fintype.card A * (μ₂ / Fintype.card A) := by gcongr
      _ = μ₂ := mul_div_cancel₀ _ hA.ne'
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Nat.cast_mul, w]
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    congr 2
    · field_simp
    · field_simp

end Grid

end DPLean
