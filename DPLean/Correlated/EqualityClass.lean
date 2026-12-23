import DPLean.Correlated.Existence

/-!
# When does the constraint `∑ M t t = 1` lose nothing?

Conjecture 4.7 of arXiv 2506.08201 says that `= 1` can be replaced by `≤ 1` in Problem 4.6 without a change of the optimum.
`equality_not_optimal` shows that this is false in general. Question 5.6 of the same text asks for conditions on the schema. This
file gives the exact condition for "each workload" (`equality_lossless_iff`), for a schema that covers all steps. The condition is
`TightCoverRigid`: each positive vector `x` with all pattern sums `≤ 1`, for which the patterns with the sum `1` cover all steps,
has all pattern sums equal to `1`. So the case "all invertible workloads together" of Question 5.6 has an answer. The question for
one given workload is not treated here.
-/

open Matrix Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The combinatorial condition: if the tight patterns cover all steps, all patterns are tight. The condition is for all patterns
of `S`, not only for the maximal patterns. For example, an empty pattern does not change the sensitivity, but its sum is never
`1`. -/
def TightCoverRigid (S : Set (Finset ι)) : Prop :=
  ∀ x : ι → ℝ, (∀ t, 0 < x t) → (∀ π ∈ S, ∑ t ∈ π, x t ≤ 1) → (∀ t, ∃ π ∈ S, t ∈ π ∧ ∑ τ ∈ π, x τ = 1) →
    ∀ π ∈ S, ∑ t ∈ π, x t = 1

/-! ### A minimizer for the constraints `≤ 1`

The first three lemmas are private in `Existence.lean`, so they are repeated here. -/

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

/-- The problem with the constraints `≤ 1` has a minimizer that is not worse than a given feasible matrix. -/
private theorem exists_ineq_minimizer {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {S : Set (Finset ι)}
    (hcover : ∀ t, ∃ π ∈ S, t ∈ π) {M₀ : Matrix ι ι ℝ} (hM₀ : IneqFeasible S M₀) :
    ∃ M, IneqFeasible S M ∧ ∀ M', IneqFeasible S M' → partObjective A M ≤ partObjective A M' := by
  set v := partObjective A M₀ with hv
  -- The compact set contains each feasible matrix that is not worse than `M₀`.
  let K : Set (Matrix ι ι ℝ) := {M | (∀ t τ, |M t τ| ≤ 1) ∧ (∀ t τ, M τ t = M t τ) ∧
    (∀ x : ι → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ v * (x ⬝ᵥ M *ᵥ x)) ∧
    (∀ π ∈ S, ∑ t ∈ π, M t t ≤ 1) ∧ ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → M t τ = 0}
  have hK : ∀ M, IneqFeasible S M → partObjective A M ≤ v → M ∈ K := by
    intro M hM hle
    refine ⟨abs_apply_le_one hM.posDef fun t => ?_, fun t τ => ?_, fun x => ?_, hM.diag, hM.orth⟩
    · obtain ⟨π, hπ, ht⟩ := hcover t
      refine le_trans ?_ (hM.diag π hπ)
      exact single_le_sum (f := fun t => M t t) (fun i _ => hM.posDef.posSemidef.diag_nonneg) ht
    · simpa using hM.posDef.isHermitian.apply t τ
    · refine (mulVec_sq_le A hM.posDef x).trans (mul_le_mul_of_nonneg_right hle ?_)
      simpa using hM.posDef.posSemidef.dotProduct_mulVec_nonneg x
  have hK' : ∀ M ∈ K, IneqFeasible S M := by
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
      continuous_const ?_).inter ((isClosed_iInter fun π => isClosed_iInter fun _ => isClosed_le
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

/-! ### The minimizer has tight patterns at each step -/

/-- A larger diagonal entry gives a strictly smaller objective. (The certificate at `M` with `R = A M'⁻¹`.) -/
private theorem partObjective_add_diagonal_lt {A M : Matrix ι ι ℝ} (hA : IsUnit A.det) (hM : M.PosDef)
    (t : ι) {η : ℝ} (hη : 0 < η) (hM' : (M + diagonal (Pi.single t η)).PosDef) :
    partObjective A (M + diagonal (Pi.single t η)) < partObjective A M := by
  have : Nonempty ι := ⟨t⟩
  set M' := M + diagonal (Pi.single t η) with hdef
  have hdet : IsUnit M'.det := isUnit_iff_ne_zero.2 hM'.det_pos.ne'
  have hsymm : M'⁻¹ᵀ = M'⁻¹ := by
    have := hM'.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set R := A * M'⁻¹ with hR
  have h := trace_sq_le_partObjective_mul A R hM
  have h1 : (A * Rᵀ).trace = partObjective A M' := by
    rw [hR, transpose_mul, hsymm, partObjective, Matrix.mul_assoc]
  have h2 : (Rᵀ * R * M').trace = partObjective A M' := by
    rw [← h1, hR, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul M' hdet, Matrix.mul_one,
      trace_mul_comm]
  have h3 : (Rᵀ * R * M).trace = partObjective A M' - (Rᵀ * R) t t * η := by
    have : (Rᵀ * R * diagonal (Pi.single t η)).trace = (Rᵀ * R) t t * η := by
      simp [Matrix.trace, Matrix.mul_diagonal, Pi.single_apply]
    rw [← h2, ← this, hdef, Matrix.mul_add, trace_add, add_sub_cancel_right]
  have h4 : 0 < (Rᵀ * R) t t := by
    have hRu : IsUnit R := (isUnit_iff_isUnit_det R).2 (by
      rw [hR, det_mul]; exact hA.mul (isUnit_nonsing_inv_det M' hdet))
    have : (Rᴴ * R).PosDef := PosDef.conjTranspose_mul_self R (mulVec_injective_iff_isUnit.2 hRu)
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.diag_pos
  have h5 := partObjective_pos hA hM
  have h6 := partObjective_pos hA hM'
  rw [h1, h3] at h
  have h7 : 0 < partObjective A M * ((Rᵀ * R) t t * η) := by positivity
  nlinarith

/-- At a minimizer of the problem with the constraints `≤ 1`, each step is in a tight pattern. -/
private theorem exists_tight_of_minimizer {A M : Matrix ι ι ℝ} (hA : IsUnit A.det) {S : Set (Finset ι)}
    (hcover : ∀ t, ∃ π ∈ S, t ∈ π) (hM : IneqFeasible S M)
    (hmin : ∀ M', IneqFeasible S M' → partObjective A M ≤ partObjective A M') (t : ι) :
    ∃ π ∈ S, t ∈ π ∧ ∑ τ ∈ π, M τ τ = 1 := by
  classical
  by_contra! hcon
  -- the pattern with the largest sum gives the free space `η`
  obtain ⟨π₁, hπ₁, hmax⟩ := (S.toFinite.toFinset.filter (t ∈ ·)).exists_max_image
    (fun π => ∑ τ ∈ π, M τ τ) (by
      obtain ⟨π, hπ, ht⟩ := hcover t
      exact ⟨π, by simp [hπ, ht]⟩)
  simp only [mem_filter, Set.Finite.mem_toFinset, and_imp] at hπ₁ hmax
  have hη : 0 < 1 - ∑ τ ∈ π₁, M τ τ :=
    sub_pos.2 (lt_of_le_of_ne (hM.diag π₁ hπ₁.1) (hcon π₁ hπ₁.1 hπ₁.2))
  set η := 1 - ∑ τ ∈ π₁, M τ τ with hηdef
  have hpos : (M + diagonal (Pi.single t η)).PosDef := by
    refine hM.posDef.add_posSemidef (PosSemidef.diagonal fun τ => ?_)
    by_cases h : τ = t
    · subst h; simpa using hη.le
    · simp [h]
  refine absurd (hmin _ ⟨hpos, fun π hπ => ?_, fun π hπ i hi j hj hij => ?_⟩)
    (not_le.2 (partObjective_add_diagonal_lt hA hM.posDef t hη hpos))
  · have hsum : ∑ τ ∈ π, (M + diagonal (Pi.single t η)) τ τ =
        ∑ τ ∈ π, M τ τ + if t ∈ π then η else 0 := by
      simp [sum_add_distrib, Pi.single_apply]
    rw [hsum]
    split_ifs with ht
    · have := hmax π hπ ht
      linarith
    · rw [add_zero]; exact hM.diag π hπ
  · rw [Matrix.add_apply, diagonal_apply_ne _ hij, add_zero, hM.orth π hπ i hi j hj hij]

/-! ### The condition is necessary -/

/-- For a diagonal workload, the objective is at least the objective of the diagonal part of `M`. -/
private theorem sum_sq_div_le_partObjective (a : ι → ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∑ t, a t ^ 2 / M t t ≤ partObjective (diagonal a) M := by
  have hm : ∀ t, 0 < M t t := fun t => hM.diag_pos
  have h := trace_sq_le_partObjective_mul (diagonal a) (diagonal fun t => a t / M t t) hM
  have h1 : (diagonal a * (diagonal fun t => a t / M t t)ᵀ).trace = ∑ t, a t ^ 2 / M t t := by
    rw [diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun t _ => by ring
  have h2 : ((diagonal fun t => a t / M t t)ᵀ * (diagonal fun t => a t / M t t) * M).trace =
      ∑ t, a t ^ 2 / M t t := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine sum_congr rfl fun t _ => ?_
    have := (hm t).ne'
    field_simp
  rw [h1, h2] at h
  have h0 : 0 ≤ ∑ t, a t ^ 2 / M t t := sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (hm t).le
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3]
    have := (hM.inv.posSemidef.mul_mul_conjTranspose_same (diagonal a)).trace_nonneg
    simpa [partObjective] using this
  · rw [sq] at h
    exact le_of_mul_le_mul_right h h3

/-- If `= 1` loses nothing for each workload, then the schema satisfies the combinatorial condition. -/
private theorem tightCoverRigid_of_lossless {S : Set (Finset ι)}
    (H : ∀ A : Matrix ι ι ℝ, IsUnit A.det → ∀ M, IneqFeasible S M →
      ∃ M₀, EqFeasible S M₀ ∧ partObjective A M₀ ≤ partObjective A M) : TightCoverRigid S := by
  classical
  intro x hx hle htight
  -- the tight patterns, and the number `w t` of tight patterns that contain `t`
  set T : Finset (Finset ι) := S.toFinite.toFinset.filter fun π => ∑ τ ∈ π, x τ = 1 with hT
  have hTS : ∀ π ∈ T, π ∈ S ∧ ∑ τ ∈ π, x τ = 1 := fun π hπ => by simpa [hT] using hπ
  set w : ι → ℝ := fun t => ∑ π ∈ T, if t ∈ π then 1 else 0 with hw
  have hw0 : ∀ t, 0 < w t := by
    intro t
    obtain ⟨π, hπ, ht, h1⟩ := htight t
    refine sum_pos' (fun π _ => by positivity) ⟨π, by simp [hT, hπ, h1], by simp [ht]⟩
  -- double count
  have hcount : ∀ f : ι → ℝ, ∑ t, w t * f t = ∑ π ∈ T, ∑ t ∈ π, f t := by
    intro f
    simp only [hw, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    simp [ite_mul, sum_ite_mem]
  have hKx : ∑ t, w t * x t = #T := by
    rw [hcount, sum_congr rfl fun π hπ => (hTS π hπ).2]; simp
  set a : ι → ℝ := fun t => x t * √(w t) with ha
  have hasq : ∀ t, a t ^ 2 = w t * x t ^ 2 := fun t => by
    rw [ha, mul_pow, Real.sq_sqrt (hw0 t).le, mul_comm]
  have hA : IsUnit (diagonal a).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun t _ =>
      (mul_pos (hx t) (Real.sqrt_pos.2 (hw0 t))).ne')
  have hD : IneqFeasible S (diagonal x) :=
    ⟨PosDef.diagonal hx, fun π hπ => by simpa using hle π hπ,
      fun π _ t _ τ _ h => diagonal_apply_ne _ h⟩
  have hDobj : partObjective (diagonal a) (diagonal x) = ∑ t, w t * x t := by
    have hinv : (diagonal x)⁻¹ = diagonal fun t => (x t)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext t; exact mul_inv_cancel₀ (hx t).ne'
    rw [partObjective, hinv, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
      trace_diagonal]
    refine sum_congr rfl fun t _ => ?_
    have h1 := hasq t
    have h2 := (hx t).ne'
    field_simp
    linarith
  obtain ⟨M, hM, hMle⟩ := H _ hA _ hD
  have hm : ∀ t, 0 < M t t := fun t => hM.posDef.diag_pos
  have hKm : ∑ t, w t * M t t = #T := by
    rw [hcount, sum_congr rfl fun π hπ => hM.diag π (hTS π hπ).1]; simp
  have h1 := (sum_sq_div_le_partObjective a hM.posDef).trans hMle
  rw [hDobj] at h1
  -- `∑ w (x - m)² / m ≤ 0`
  have h2 : ∑ t, w t * ((x t - M t t) ^ 2 / M t t) =
      ∑ t, a t ^ 2 / M t t - 2 * ∑ t, w t * x t + ∑ t, w t * M t t := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have := (hm t).ne'
    rw [hasq t]
    field_simp
    ring
  have h3 : ∀ t ∈ univ, 0 ≤ w t * ((x t - M t t) ^ 2 / M t t) := fun t _ =>
    mul_nonneg (hw0 t).le (div_nonneg (sq_nonneg _) (hm t).le)
  have h4 := (sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm (by linarith) (sum_nonneg h3))
  have h5 : ∀ t, x t = M t t := by
    intro t
    have := h4 t (mem_univ t)
    simpa [(hw0 t).ne', (hm t).ne', sub_eq_zero] using this
  intro π hπ
  rw [sum_congr rfl fun t _ => h5 t]
  exact hM.diag π hπ

/-- **Classification of the schemas for which `= 1` loses nothing for all invertible workloads together.** Each step is in a
pattern. This answers Question 5.6 of arXiv 2506.08201 for the class of all invertible workloads. -/
theorem equality_lossless_iff {S : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ S, t ∈ π) :
    (∀ A : Matrix ι ι ℝ, IsUnit A.det → ∀ M, IneqFeasible S M →
        ∃ M₀, EqFeasible S M₀ ∧ partObjective A M₀ ≤ partObjective A M) ↔ TightCoverRigid S := by
  refine ⟨tightCoverRigid_of_lossless, fun hS A hA M hM => ?_⟩
  obtain ⟨M₀, hM₀, hmin⟩ := exists_ineq_minimizer hA hcover hM
  have h := hS (fun t => M₀ t t) (fun t => hM₀.posDef.diag_pos) hM₀.diag
    (exists_tight_of_minimizer hA hcover hM₀ hmin)
  exact ⟨M₀, ⟨hM₀.posDef, h, hM₀.orth⟩, hmin M hM⟩

end DPLean
