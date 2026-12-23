import DPLean.Correlated.Participation

/-!
# Problem 4.6 has an optimal solution, if its constraints have a solution

Assume that the workload is invertible, that each step is in a pattern, and that the equality constraints have a solution.
Then a minimizer exists (`exists_isOptimalEq`). The reason: the feasible set is bounded, because each step is in a pattern.
The objective is large near the singular matrices.

The third assumption is necessary: `equality_infeasible` gives a schema that covers all steps and has no feasible matrix.
-/

open Matrix Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The objective bounds the quadratic form of `M` from below: `‖A x‖² ≤ tr (A M⁻¹ Aᵀ) · xᵀ M x`. -/
private theorem mulVec_sq_le (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ partObjective A M * (x ⬝ᵥ M *ᵥ x) := by
  set y := A *ᵥ x with hy
  have h := trace_sq_le_partObjective_mul A (vecMulVec y x) hM
  have h1 : (A * (vecMulVec y x)ᵀ).trace = y ⬝ᵥ y := by
    rw [transpose_vecMulVec, mul_vecMulVec, trace_vecMulVec]
  have h2 : ((vecMulVec y x)ᵀ * vecMulVec y x * M).trace = (y ⬝ᵥ y) * (x ⬝ᵥ M *ᵥ x) := by
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec,
      smul_vecMul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x M x, dotProduct_comm x]
  rw [h1, h2] at h
  have hy0 : 0 ≤ y ⬝ᵥ y := by
    simpa using dotProduct_star_self_nonneg y
  rcases hy0.eq_or_lt with h0 | h0
  · rw [← h0]
    have := hM.posSemidef.dotProduct_mulVec_nonneg x
    have h3 : 0 ≤ partObjective A M := by
      have := (hM.inv.posSemidef.mul_mul_conjTranspose_same A).trace_nonneg
      simpa [partObjective] using this
    exact mul_nonneg h3 (by simpa using this)
  · have : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (y ⬝ᵥ y) * (partObjective A M * (x ⬝ᵥ M *ᵥ x)) := by
      nlinarith
    exact le_of_mul_le_mul_left this h0

/-- The objective is continuous at each invertible matrix. -/
private theorem continuousAt_partObjective (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) :
    ContinuousAt (partObjective A) M := by
  have h1 : ContinuousAt (fun M : Matrix ι ι ℝ => M⁻¹) M := by
    have : (fun M : Matrix ι ι ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
      ext M : 1
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [this]
    have hdet : Continuous fun M : Matrix ι ι ℝ => M.det := by fun_prop
    have hadj : Continuous fun M : Matrix ι ι ℝ => M.adjugate := by fun_prop
    exact (hdet.continuousAt.inv₀ hM).smul hadj.continuousAt
  have h2 : Continuous fun X : Matrix ι ι ℝ => (A * X * Aᵀ).trace := by fun_prop
  exact h2.continuousAt.comp h1

/-- The entries of a positive definite matrix are at most the bound of its diagonal entries. -/
private theorem abs_apply_le_one {M : Matrix ι ι ℝ} (hM : M.PosDef) (h : ∀ t, M t t ≤ 1) (t τ : ι) :
    |M t τ| ≤ 1 := by
  have hs : M τ t = M t τ := by simpa using hM.isHermitian.apply t τ
  have key : ∀ e : ℝ, e ^ 2 = 1 → 0 ≤ M t t + 2 * e * M t τ + M τ τ := by
    intro e he
    have := hM.posSemidef.dotProduct_mulVec_nonneg (Pi.single t 1 + Pi.single τ e)
    simp [mulVec_add, add_dotProduct, dotProduct_add, hs] at this
    linear_combination this + (M τ τ) * he
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  have := h t
  have := h τ
  rw [abs_le]
  constructor <;> linarith

/-- If each step is in a pattern, the workload is invertible and the constraints have a solution, then Problem 4.6
has an optimal solution. -/
theorem exists_isOptimalEq {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {S : Set (Finset ι)}
    (hcover : ∀ t, ∃ π ∈ S, t ∈ π) (hne : ∃ M, EqFeasible S M) : ∃ M, IsOptimalEq A S M := by
  obtain ⟨M₀, hM₀⟩ := hne
  set v := partObjective A M₀ with hv
  -- The compact set contains each feasible matrix that is not worse than `M₀`.
  let K : Set (Matrix ι ι ℝ) := {M | (∀ t τ, |M t τ| ≤ 1) ∧ (∀ t τ, M τ t = M t τ) ∧
    (∀ x : ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ v * (x ⬝ᵥ M *ᵥ x)) ∧
    (∀ π ∈ S, ∑ t ∈ π, M t t = 1) ∧ ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → M t τ = 0}
  have hK : ∀ M, EqFeasible S M → partObjective A M ≤ v → M ∈ K := by
    intro M hM hle
    refine ⟨abs_apply_le_one hM.posDef fun t => ?_, fun t τ => ?_, fun x => ?_, hM.diag, hM.orth⟩
    · obtain ⟨π, hπ, ht⟩ := hcover t
      rw [← hM.diag π hπ]
      exact single_le_sum (f := fun t => M t t) (fun i _ => hM.posDef.posSemidef.diag_nonneg) ht
    · simpa using hM.posDef.isHermitian.apply t τ
    · refine (mulVec_sq_le A hM.posDef x).trans (mul_le_mul_of_nonneg_right hle ?_)
      simpa using hM.posDef.posSemidef.dotProduct_mulVec_nonneg x
  have hK' : ∀ M ∈ K, EqFeasible S M := by
    rintro M ⟨-, h2, h3, h4, h5⟩
    refine ⟨.of_dotProduct_mulVec_pos (by ext t τ; simpa using h2 t τ) fun x hx => ?_, h4, h5⟩
    have h0 : A *ᵥ x ≠ 0 := by
      intro h
      have hinj := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 hA)
      exact hx (hinj (by simpa using h))
    have h1 : 0 < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      simpa using dotProduct_star_self_pos_iff.2 h0
    have h6 := h1.trans_le (h3 x)
    have hv0 : 0 ≤ v := by
      have := (hM₀.posDef.inv.posSemidef.mul_mul_conjTranspose_same A).trace_nonneg
      simpa [partObjective, hv] using this
    simpa using pos_of_mul_pos_right h6 hv0
  have hclosed : IsClosed K := by
    have e : ∀ t τ, Continuous fun M : Matrix ι ι ℝ => M t τ := fun t τ => by fun_prop
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun t => isClosed_iInter fun τ =>
      isClosed_le (e t τ).abs continuous_const).inter ((isClosed_iInter fun t => isClosed_iInter
      fun τ => isClosed_eq (e τ t) (e t τ)).inter ((isClosed_iInter fun x => isClosed_le
      continuous_const ?_).inter ((isClosed_iInter fun π => isClosed_iInter fun _ => isClosed_eq
      (continuous_finsetSum _ fun t _ => e t t) continuous_const).inter (isClosed_iInter fun π =>
      isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter
      fun τ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (e t τ)
      continuous_const))))
    fun_prop
  have hcompact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι =>
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    exact hbox.of_isClosed_subset hclosed fun M hM t _ τ _ => abs_le.1 (hM.1 t τ)
  obtain ⟨M, hM, hmin⟩ := hcompact.exists_isMinOn ⟨M₀, hK M₀ hM₀ le_rfl⟩
    (f := partObjective A) fun M hM =>
      (continuousAt_partObjective A (hK' M hM).posDef.det_pos.ne').continuousWithinAt
  refine ⟨M, hK' M hM, fun M' hM' => ?_⟩
  rcases le_total (partObjective A M') v with h | h
  · exact hmin (hK M' hM' h)
  · exact (hmin (hK M₀ hM₀ le_rfl)).trans h

end DPLean
