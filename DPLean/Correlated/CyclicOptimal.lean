import DPLean.Correlated.Existence

/-!
# Disjoint patterns: the restrictions of Problem 4.6 lose nothing

Let the patterns be the nonempty classes of a partition of the steps. This is the case for cyclic participation (a fixed
order of the batches in each epoch). Let the dimension of the model space be at least the size of the largest class. Then
for each invertible workload the solution of Problem 4.6 of arXiv 2506.08201 is optimal among **all** invertible square
strategies: neither the constraint that the columns of one pattern are orthogonal nor the constraint `∑ M t t = 1` costs
anything. The condition on the dimension is sufficient. This file does not determine the smallest possible dimension.

The reason: at the solution `M`, the matrix `N = M⁻¹ Aᵀ A M⁻¹` is zero between different patterns, and its diagonal is
constant on each pattern. So on each pattern `N` is a multiple of a matrix of inner products of unit vectors, and these
unit vectors are possible contributions of one unit.

A related result: Kalinin, McKenna, Pagh and Lampert, arXiv 2601.22334 (version 3), Theorem 4, for one pattern that
contains all steps and the prefix-sum workload.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The schema of the classes of `c : ι → κ`. -/
def classSchema (c : ι → κ) : Set (Finset ι) := {π | ∃ s, π = univ.filter fun t => c t = c s}

theorem exists_eqFeasible_classSchema (c : ι → κ) : ∃ M, EqFeasible (classSchema c) M := by
  -- the diagonal matrix with the entries `1 / (size of the class)`
  refine ⟨diagonal fun t => (#(univ.filter fun τ => c τ = c t) : ℝ)⁻¹, ?_, ?_, ?_⟩
  · refine PosDef.diagonal fun t => inv_pos.2 ?_
    exact_mod_cast card_pos.2 ⟨t, by simp⟩
  · rintro π ⟨s, rfl⟩
    have h0 : (#(univ.filter fun τ => c τ = c s) : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.2 ⟨s, by simp⟩).ne'
    rw [sum_congr rfl (g := fun _ => (#(univ.filter fun τ => c τ = c s) : ℝ)⁻¹)]
    · simp [h0]
    · intro t ht
      rw [diagonal_apply_eq, (mem_filter.1 ht).2]
  · intro π _ t _ τ _ h
    exact diagonal_apply_ne _ h

/-! ### First-order conditions -/

/-- `x ⬝ x ≤ tr M⁻¹ · xᵀ M x`. -/
private theorem dotProduct_self_le {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    x ⬝ᵥ x ≤ partObjective 1 M * (x ⬝ᵥ M *ᵥ x) := by
  have h := trace_sq_le_partObjective_mul 1 (vecMulVec x x) hM
  have h1 : ((1 : Matrix ι ι ℝ) * (vecMulVec x x)ᵀ).trace = x ⬝ᵥ x := by
    rw [transpose_vecMulVec, mul_vecMulVec, trace_vecMulVec, one_mulVec]
  have h2 : ((vecMulVec x x)ᵀ * vecMulVec x x * M).trace = (x ⬝ᵥ x) * (x ⬝ᵥ M *ᵥ x) := by
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec,
      smul_vecMul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec x M x, dotProduct_comm x (x ᵥ* M)]
  rw [h1, h2] at h
  have hx0 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  rcases hx0.eq_or_lt with h0 | h0
  · have : x = 0 := by simpa using dotProduct_star_self_eq_zero.1 (by simpa using h0.symm)
    simp [this]
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

omit [DecidableEq ι] in
/-- The quadratic form of a matrix is at most the sum of the absolute values times `x ⬝ x`. -/
private theorem abs_quadForm_le (D : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ D *ᵥ x| ≤ (∑ i, ∑ j, |D i j|) * (x ⬝ᵥ x) := by
  have hx : ∀ i, x i ^ 2 ≤ x ⬝ᵥ x := fun i => by
    rw [dotProduct, pow_two]
    exact single_le_sum (f := fun i => x i * x i) (fun j _ => mul_self_nonneg _) (mem_univ i)
  have e : x ⬝ᵥ D *ᵥ x = ∑ i, ∑ j, x i * (D i j * x j) := by
    simp only [dotProduct, mulVec, mul_sum]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [hx i, hx j, sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]

/-- A small symmetric change of a positive definite matrix is positive definite. -/
private theorem eventually_posDef {M D : Matrix ι ι ℝ} (hM : M.PosDef) (hD : Dᵀ = D) :
    ∀ᶠ s : ℝ in nhds 0, (M + s • D).PosDef := by
  set v := partObjective 1 M
  set K := ∑ i, ∑ j, |D i j|
  have hc : ContinuousAt (fun s : ℝ => |v| * (|s| * K)) 0 := by fun_prop
  have hev : ∀ᶠ s : ℝ in nhds 0, |v| * (|s| * K) < 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  filter_upwards [hev] with s hs
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  refine .of_dotProduct_mulVec_pos (by simp [IsHermitian, hMs, hD]) fun x hx => ?_
  have h1 := dotProduct_self_le hM x
  have h2 := abs_quadForm_le D x
  have h0 : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.2 hx
  have h3 : 0 < x ⬝ᵥ M *ᵥ x := by simpa using hM.dotProduct_mulVec_pos hx
  have h4 : x ⬝ᵥ x ≤ |v| * (x ⬝ᵥ M *ᵥ x) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self v) h3.le)
  have h5 : |s * (x ⬝ᵥ D *ᵥ x)| ≤ |s| * K * (x ⬝ᵥ x) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
  have hK : 0 ≤ |s| * K := mul_nonneg (abs_nonneg s) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    abs_nonneg _)
  have h6 : |s| * K * (x ⬝ᵥ x) < x ⬝ᵥ M *ᵥ x := by
    calc |s| * K * (x ⬝ᵥ x) ≤ |s| * K * (|v| * (x ⬝ᵥ M *ᵥ x)) := mul_le_mul_of_nonneg_left h4 hK
      _ = |v| * (|s| * K) * (x ⬝ᵥ M *ᵥ x) := by ring
      _ < 1 * (x ⬝ᵥ M *ᵥ x) := mul_lt_mul_of_pos_right hs h3
      _ = _ := one_mul _
  have h7 := (abs_le.1 h5).1
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

open scoped Matrix.Norms.Operator in
/-- The derivative of the objective in the direction `D`. -/
private theorem hasDerivAt_partObjective (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (D : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ => partObjective A (M + s • D))
      (-(M⁻¹ * (Aᵀ * A) * M⁻¹ * D).trace) 0 := by
  obtain ⟨U, rfl⟩ := hM
  have h1 : HasDerivAt (fun s : ℝ => (U : Matrix ι ι ℝ) + s • D) D 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (U : Matrix ι ι ℝ)
    rw [one_smul] at this
    exact this
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  have h3 : HasDerivAt (fun s : ℝ => Ring.inverse ((U : Matrix ι ι ℝ) + s • D))
      (-((↑U⁻¹ : Matrix ι ι ℝ) * D * (↑U⁻¹ : Matrix ι ι ℝ))) 0 := by
    have h2' : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) ↑U⁻¹ ↑U⁻¹)
        ((U : Matrix ι ι ℝ) + (0 : ℝ) • D) := by simpa using h2
    exact h2'.comp_hasDerivAt (0 : ℝ) h1
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X => (A * X * Aᵀ).trace
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => by simp }
  have h4 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have h5 : (U : Matrix ι ι ℝ)⁻¹ = ↑U⁻¹ := by simp
  have h6 : (A * ((U : Matrix ι ι ℝ)⁻¹ * D * (U : Matrix ι ι ℝ)⁻¹) * Aᵀ).trace =
      ((U : Matrix ι ι ℝ)⁻¹ * (Aᵀ * A) * (U : Matrix ι ι ℝ)⁻¹ * D).trace := by
    generalize (U : Matrix ι ι ℝ)⁻¹ = V
    calc (A * (V * D * V) * Aᵀ).trace = ((A * V) * D * (V * Aᵀ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((V * Aᵀ) * (A * V) * D).trace := trace_mul_cycle _ _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have h7 : L (-((↑U⁻¹ : Matrix ι ι ℝ) * D * (↑U⁻¹ : Matrix ι ι ℝ))) =
      -((U : Matrix ι ι ℝ)⁻¹ * (Aᵀ * A) * (U : Matrix ι ι ℝ)⁻¹ * D).trace := by
    rw [← h6, ← h5, map_neg]
    rfl
  rw [← h7]
  have h8 : (fun s : ℝ => partObjective A ((U : Matrix ι ι ℝ) + s • D)) =
      fun s => L (Ring.inverse ((U : Matrix ι ι ℝ) + s • D)) := by
    ext s
    rw [partObjective, nonsing_inv_eq_ringInverse]
    rfl
  rw [h8]
  exact h4

/-- First-order condition: the gradient is orthogonal to each admissible direction. -/
private theorem IsOptimalEq.trace_grad_mul_eq_zero {A : Matrix ι ι ℝ} {S : Set (Finset ι)}
    {M D : Matrix ι ι ℝ} (h : IsOptimalEq A S M) (hD : Dᵀ = D)
    (hdiag : ∀ π ∈ S, ∑ t ∈ π, D t t = 0)
    (horth : ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → D t τ = 0) :
    (M⁻¹ * (Aᵀ * A) * M⁻¹ * D).trace = 0 := by
  have hmin : IsLocalMin (fun s : ℝ => partObjective A (M + s • D)) 0 := by
    filter_upwards [eventually_posDef h.1.posDef hD] with s hs
    simp only [zero_smul, add_zero]
    refine h.2 _ ⟨hs, fun π hπ => ?_, fun π hπ t ht τ hτ hne => ?_⟩
    · simp [sum_add_distrib, ← mul_sum, hdiag π hπ, h.1.diag π hπ]
    · simp [h.1.orth π hπ t ht τ hτ hne, horth π hπ t ht τ hτ hne]
  simpa using hmin.hasDerivAt_eq_zero (hasDerivAt_partObjective A h.1.posDef.isUnit D)

/-- The gradient is symmetric. -/
private theorem grad_transpose (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (M⁻¹ * (Aᵀ * A) * M⁻¹)ᵀ = M⁻¹ * (Aᵀ * A) * M⁻¹ := by
  have hMs : Mᵀ = M := by simpa using hM.isHermitian.eq
  simp [transpose_mul, transpose_nonsing_inv, hMs, Matrix.mul_assoc]

/-- First-order conditions, part 1: `M⁻¹ Aᵀ A M⁻¹` is zero between different classes. -/
theorem IsOptimalEq.grad_eq_zero {A : Matrix ι ι ℝ} {c : ι → κ} {M : Matrix ι ι ℝ}
    (h : IsOptimalEq A (classSchema c) M) {t τ : ι} (hc : c t ≠ c τ) :
    (M⁻¹ * (Aᵀ * A) * M⁻¹) t τ = 0 := by
  have hne : t ≠ τ := fun h => hc (congrArg c h)
  have h1 := h.trace_grad_mul_eq_zero (D := single t τ 1 + single τ t 1)
    (by simp [transpose_add, add_comm]) ?_ ?_
  · have h2 : (M⁻¹ * (Aᵀ * A) * M⁻¹) τ t = (M⁻¹ * (Aᵀ * A) * M⁻¹) t τ :=
      congrFun (congrFun (grad_transpose A h.1.posDef) t) τ
    rw [Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single] at h1
    simp only [MulOpposite.op_one, one_smul, h2] at h1
    linarith
  · rintro π -
    refine sum_eq_zero fun i _ => ?_
    simp only [Matrix.add_apply, single_apply]
    grind
  · rintro π ⟨s, rfl⟩ i hi j hj -
    simp only [mem_filter, mem_univ, true_and] at hi hj
    simp only [Matrix.add_apply, single_apply]
    grind

/-- First-order conditions, part 2: the diagonal of `M⁻¹ Aᵀ A M⁻¹` is constant on each class. -/
theorem IsOptimalEq.grad_diag_eq {A : Matrix ι ι ℝ} {c : ι → κ} {M : Matrix ι ι ℝ}
    (h : IsOptimalEq A (classSchema c) M) {t τ : ι} (hc : c t = c τ) :
    (M⁻¹ * (Aᵀ * A) * M⁻¹) t t = (M⁻¹ * (Aᵀ * A) * M⁻¹) τ τ := by
  have h1 := h.trace_grad_mul_eq_zero (D := single t t 1 - single τ τ 1)
    (by simp [transpose_sub]) ?_ ?_
  · rw [Matrix.mul_sub, trace_sub, trace_mul_single, trace_mul_single] at h1
    simp only [MulOpposite.op_one, one_smul] at h1
    linarith
  · rintro π ⟨s, rfl⟩
    simp [single_apply, sum_sub_distrib, hc]
  · rintro π - i _ j _ hij
    simp only [Matrix.sub_apply, single_apply]
    grind

/-! ### Unit vectors in the model space -/

/-- The columns of a matrix with the same norm on a class, moved into the model space: if the class has at most
`dim E` elements, there are unit vectors in `E` with the same normalized inner products. -/
theorem exists_unit_vectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : Matrix ι ι ℝ}
    (hN : N.PosSemidef) (π : Finset ι) (hE : (#π : Cardinal) ≤ Module.rank ℝ E) {l : ℝ} (hl : 0 < l)
    (hdiag : ∀ t ∈ π, N t t = l) :
    ∃ u : ι → E, (∀ t, ‖u t‖ ≤ 1) ∧ ∀ t ∈ π, ∀ τ ∈ π, N t τ = l * ⟪u t, u τ⟫ := by
  -- an orthonormal family in `E` with `#π` elements
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hE
  have he := InnerProductSpace.gramSchmidtNormed_orthonormal hf
  set e := InnerProductSpace.gramSchmidtNormed ℝ f
  -- the block of `N` on `π` is a Gram matrix
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin #π) (Fin #π) ℝ,
      N.submatrix (fun k => (π.equivFin.symm k : ι)) (fun k => (π.equivFin.symm k : ι)) = Xᵀ * X := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
      (hN.submatrix fun k => (π.equivFin.symm k : ι)).nonneg
    exact ⟨X, by simpa [star_eq_conjTranspose] using hX⟩
  let w : Fin #π → E := fun k => (√l)⁻¹ • ∑ i, X i k • e i
  have hw : ∀ k m, N (π.equivFin.symm k) (π.equivFin.symm m) = l * ⟪w k, w m⟫ := by
    intro k m
    have h1 := congrFun (congrFun hX k) m
    have h2 : ⟪∑ i, X i k • e i, ∑ i, X i m • e i⟫ = ∑ i, X i k * X i m := by
      simpa using he.inner_sum (fun i => X i k) (fun i => X i m) univ
    have h3 : (√l)⁻¹ * (√l)⁻¹ = l⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hl.le]
    simp only [w, real_inner_smul_left, real_inner_smul_right, h2]
    rw [submatrix_apply, mul_apply] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, mul_assoc l, h3, mul_inv_cancel₀ hl.ne', one_mul]
    rfl
  refine ⟨fun t => if ht : t ∈ π then w (π.equivFin ⟨t, ht⟩) else 0, fun t => ?_,
    fun t ht τ hτ => ?_⟩
  · dsimp only
    split_ifs with ht
    · have h1 := hw (π.equivFin ⟨t, ht⟩) (π.equivFin ⟨t, ht⟩)
      simp only [Equiv.symm_apply_apply, hdiag t ht, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖w (π.equivFin ⟨t, ht⟩)‖ ^ 2 = 1 := by
        have := mul_left_cancel₀ hl.ne' (h1.symm.trans (mul_one l).symm)
        exact this
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2.le
    · simp
  · have h1 := hw (π.equivFin ⟨t, ht⟩) (π.equivFin ⟨τ, hτ⟩)
    simpa [ht, hτ] using h1

/-! ### Optimality among all strategies -/

omit [DecidableEq ι] in
/-- If `N` is zero between different classes, the trace of `N X` is a sum over the classes. -/
private theorem trace_mul_eq_sum_classes {c : ι → κ} {N : Matrix ι ι ℝ}
    (hN : ∀ t τ, c t ≠ c τ → N t τ = 0) (X : Matrix ι ι ℝ) :
    (N * X).trace = ∑ k ∈ univ.image c, ∑ t ∈ univ.filter fun t => c t = k,
      ∑ τ ∈ univ.filter fun τ => c τ = k, N t τ * X τ t := by
  rw [trace, ← sum_fiberwise_of_maps_to (g := c) (t := univ.image c) (by simp)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun t ht => ?_
  rw [diag_apply, mul_apply, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  split_ifs with h
  · rfl
  · rw [hN t τ fun h' => h (h'.symm.trans (mem_filter.1 ht).2), zero_mul]

/-- The squared loss is the squared sensitivity times the objective. -/
private theorem partLoss_sq_eq_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} (hC : IsUnit C.det) (S : Set (Finset ι)) :
    partLoss A C S E ^ 2 = partSens C S E ^ 2 * partObjective A (Cᵀ * C) := by
  have h0 : 0 ≤ ∑ i, ∑ j, (A * C⁻¹) i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [partLoss, mul_pow, Real.sq_sqrt h0, sum_sq_eq_partObjective A hC]

private theorem posDef_transpose_mul_self {C : Matrix ι ι ℝ} (hC : IsUnit C.det) :
    (Cᵀ * C).PosDef := by
  simpa using PosDef.conjTranspose_mul_self C
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det C).2 hC))

/-- **Disjoint patterns.** Let the dimension of `E` be at least the size of the largest class. Then each solution `M` of
Problem 4.6 is optimal among all strategies: the squared loss of each invertible square strategy `C` is at least the
objective at `M`. A strategy with the Gram matrix `M` attains this value (`partLoss_sq_eq`). -/
theorem partObjective_le_partLoss_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {c : ι → κ}
    (hE : ∀ s, (#(univ.filter fun t => c t = c s) : Cardinal) ≤ Module.rank ℝ E) {M : Matrix ι ι ℝ}
    (hM : IsOptimalEq A (classSchema c) M) {C : Matrix ι ι ℝ} (hC : IsUnit C.det) :
    partObjective A M ≤ partLoss A C (classSchema c) E ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : partObjective A M = 0 := by simp [partObjective, trace]
    rw [this]
    exact sq_nonneg _
  have hMs : Mᵀ = M := by simpa using hM.1.posDef.isHermitian.eq
  have hMu : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM.1.posDef.isUnit
  have hv := partObjective_pos hA hM.1.posDef
  set v := partObjective A M with hv'
  set N := M⁻¹ * (Aᵀ * A) * M⁻¹ with hN
  -- the dual matrix `R = A M⁻¹` with `Rᵀ R = N`
  have hR : (A * M⁻¹)ᵀ * (A * M⁻¹) = N := by
    rw [transpose_mul, transpose_nonsing_inv, hMs, hN]
    simp only [Matrix.mul_assoc]
  have hNpos : N.PosDef := by
    rw [← hR]
    refine posDef_transpose_mul_self ?_
    rw [det_mul]
    exact hA.mul (isUnit_nonsing_inv_det M hMu)
  have hcert := trace_sq_le_partObjective_mul A (A * M⁻¹) (posDef_transpose_mul_self hC)
  have h1 : (A * (A * M⁻¹)ᵀ).trace = v := by
    rw [transpose_mul, transpose_nonsing_inv, hMs, ← Matrix.mul_assoc, hv', partObjective]
  have h2 : (N * M).trace = v := by
    rw [hN, Matrix.mul_assoc, nonsing_inv_mul M hMu, Matrix.mul_one, hv', partObjective,
      Matrix.trace_mul_comm M⁻¹, trace_mul_comm (A * M⁻¹), ← Matrix.mul_assoc]
  -- the trace of `N Cᵀ C` is at most `sens² · v`
  have h3 : (N * (Cᵀ * C)).trace ≤ partSens C (classSchema c) E ^ 2 * v := by
    have hzero : ∀ t τ, c t ≠ c τ → N t τ = 0 := fun t τ h => hM.grad_eq_zero h
    rw [← h2, trace_mul_eq_sum_classes hzero, trace_mul_eq_sum_classes hzero, mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨s, -, rfl⟩ := mem_image.1 hk
    set π := univ.filter fun t => c t = c s with hπ
    have hπS : π ∈ classSchema c := ⟨s, rfl⟩
    have hdiag : ∀ t ∈ π, N t t = N s s := fun t ht => hM.grad_diag_eq (mem_filter.1 ht).2
    have hl : 0 < N s s := hNpos.diag_pos
    obtain ⟨u, hu, hNu⟩ := exists_unit_vectors hNpos.posSemidef π (hE s) hl hdiag
    have hG : ∀ t τ, (Cᵀ * C) τ t = (Cᵀ * C) t τ := fun t τ =>
      congrFun (congrFun (by simp [transpose_mul] : (Cᵀ * C)ᵀ = Cᵀ * C) t) τ
    have e1 : ∑ t ∈ π, ∑ τ ∈ π, N t τ * (Cᵀ * C) τ t =
        N s s * ∑ t ∈ π, ∑ τ ∈ π, (Cᵀ * C) t τ * ⟪u t, u τ⟫ := by
      simp only [mul_sum]
      refine sum_congr rfl fun t ht => sum_congr rfl fun τ hτ => ?_
      rw [hNu t ht τ hτ, hG t τ]
      ring
    have e2 : ∑ t ∈ π, ∑ τ ∈ π, N t τ * M τ t = N s s := by
      rw [← mul_one (N s s), ← hM.1.diag π hπS, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [sum_eq_single t, hdiag t ht]
      · intro τ hτ hne
        rw [hM.1.orth π hπS τ hτ t ht hne, mul_zero]
      · exact fun h => absurd ht h
    rw [e1, e2, mul_comm]
    exact mul_le_mul_of_nonneg_right (gram_le_partSens_sq C hπS hu) hl.le
  rw [h1, hR] at hcert
  have hP := (partObjective_pos hA (posDef_transpose_mul_self hC)).le
  rw [partLoss_sq_eq_mul A hC]
  refine le_of_mul_le_mul_right ?_ hv
  calc v * v = v ^ 2 := (pow_two v).symm
    _ ≤ partObjective A (Cᵀ * C) * (partSens C (classSchema c) E ^ 2 * v) :=
      hcert.trans (mul_le_mul_of_nonneg_left h3 hP)
    _ = _ := by ring

private theorem isUnit_det_of_posDef {C : Matrix ι ι ℝ} (hC : (Cᵀ * C).PosDef) : IsUnit C.det := by
  have h := hC.det_pos
  rw [det_mul, det_transpose] at h
  exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h

/-- The strategies with the Gram matrix `M` have the loss of Problem 4.6. -/
theorem partLoss_sq_eq [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {A : Matrix ι ι ℝ} {c : ι → κ} {C : Matrix ι ι ℝ} (hC : EqFeasible (classSchema c) (Cᵀ * C)) :
    partLoss A C (classSchema c) E ^ 2 = partObjective A (Cᵀ * C) := by
  have hne : (classSchema c).Nonempty := ⟨_, Classical.arbitrary ι, rfl⟩
  rw [partLoss_sq_eq_mul A (isUnit_det_of_posDef hC.posDef),
    partSens_sq_eq_one_of_eqFeasible hne hC, one_mul]

/-- **Conjecture 4.7 of arXiv 2506.08201 is true for the classes of a partition and an invertible workload**: the constraint
`∑ M t t ≤ 1` does not permit a smaller objective than the constraint `∑ M t t = 1`. The dimension of the model space has no
condition here. (`equality_not_optimal` shows that the conjecture is false in general.) -/
theorem IsOptimalEq.le_of_ineqFeasible {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {c : ι → κ} {M M' : Matrix ι ι ℝ}
    (hM : IsOptimalEq A (classSchema c) M) (hM' : IneqFeasible (classSchema c) M') :
    partObjective A M ≤ partObjective A M' := by
  obtain ⟨C, rfl⟩ : ∃ C : Matrix ι ι ℝ, M' = Cᵀ * C := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM'.posDef.posSemidef.nonneg
    exact ⟨C, by simpa [star_eq_conjTranspose] using hC⟩
  have hC := isUnit_det_of_posDef hM'.posDef
  have hrank : ∀ s, (#(univ.filter fun t => c t = c s) : Cardinal) ≤
      Module.rank ℝ (EuclideanSpace ℝ ι) := by
    intro s
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast card_le_univ _
  have h1 := partObjective_le_partLoss_sq hA hrank hM hC
  have h2 : partSens C (classSchema c) (EuclideanSpace ℝ ι) ^ 2 ≤ 1 := by
    refine partSens_sq_le_of_abs C zero_le_one fun π hπ => ?_
    refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) (hM'.diag π hπ)
    rw [sum_eq_single t, abs_of_nonneg hM'.posDef.posSemidef.diag_nonneg]
    · intro τ hτ hne
      rw [hM'.orth π hπ t ht τ hτ hne.symm, abs_zero]
    · exact fun h => absurd ht h
  rw [partLoss_sq_eq_mul A hC] at h1
  have hP : 0 ≤ partObjective A (Cᵀ * C) := by
    simpa [partObjective] using
      (hM'.posDef.inv.posSemidef.mul_mul_conjTranspose_same A).trace_nonneg
  exact h1.trans (mul_le_of_le_one_left hP h2)

/-- A positive definite matrix is `Cᵀ C` for an invertible lower triangular `C`. -/
theorem exists_lowerTriangular_gram {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i < j → C i j = 0) ∧ IsUnit C.det ∧ Cᵀ * C = M := by
  -- the LDL decomposition of `M⁻¹`: `D = P M⁻¹ Pᵀ` with a lower triangular `P`, so `M = Pᵀ D⁻¹ P`
  set P := LDL.lowerInv hM.inv with hP
  set d := LDL.diagEntries hM.inv with hd
  have hPinv : Invertible P := LDL.invertibleLowerInv hM.inv
  have hPu : IsUnit P.det := (isUnit_iff_isUnit_det P).1 (isUnit_of_invertible P)
  have hD : diagonal d = P * M⁻¹ * Pᵀ := by
    simpa [LDL.diag] using LDL.diag_eq_lowerInv_conj hM.inv
  have hdpos : ∀ i, 0 < d i := by
    have h1 : (diagonal d).PosDef := by
      rw [hD]
      simpa using hM.inv.mul_mul_conjTranspose_same (B := P)
        (vecMul_injective_iff_isUnit.2 (isUnit_of_invertible P))
    exact posDef_diagonal_iff.1 h1
  have hMu : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM.isUnit
  have hCC : (diagonal (fun i => √(d i)⁻¹) * P)ᵀ * (diagonal (fun i => √(d i)⁻¹) * P) = M := by
    have h2 : (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := by
      refine inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg _ (funext fun i => mul_inv_cancel₀ (hdpos i).ne')
    have h3 : diagonal (fun i => √(d i)⁻¹) * diagonal (fun i => √(d i)⁻¹) = (diagonal d)⁻¹ := by
      rw [h2, diagonal_mul_diagonal]
      exact congrArg _ (funext fun i => Real.mul_self_sqrt (inv_nonneg.2 (hdpos i).le))
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), h3,
      hD, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv M hMu, Matrix.mul_assoc,
      Matrix.mul_assoc, nonsing_inv_mul P hPu, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv Pᵀ (by rwa [det_transpose]), Matrix.one_mul]
  refine ⟨diagonal (fun i => √(d i)⁻¹) * P, fun i j hij => ?_, isUnit_det_of_posDef ?_, hCC⟩
  · have h4 : P i j = 0 := LDL.isLowerTriangular_lowerInv hM.inv (by simpa using hij)
    rw [diagonal_mul, h4, mul_zero]
  · rwa [hCC]

/-- **Cyclic participation.** For each invertible workload there is a lower triangular strategy `C` that satisfies all
constraints of Problem 4.6 and has the smallest loss among all invertible strategies. The dimension of the model space is
at least the size of the largest residue class. For `b ≥ 1` and `n = b k` the schema is Eq. (3.16) of arXiv 2506.08201. The
theorem also includes an incomplete last epoch, and the partition into single steps for `b = 0`. -/
theorem cyclic_optimal {n b : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : ∀ s : Fin n, (#(univ.filter fun t : Fin n => (t : ℕ) % b = s % b) : Cardinal) ≤ Module.rank ℝ E)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i < j → C i j = 0) ∧ IsUnit C.det ∧
      EqFeasible (cyclicSchema n b) (Cᵀ * C) ∧
      ∀ C' : Matrix (Fin n) (Fin n) ℝ, IsUnit C'.det →
        partLoss A C (cyclicSchema n b) E ≤ partLoss A C' (cyclicSchema n b) E := by
  let c : Fin n → ℕ := fun t => (t : ℕ) % b
  have hS : cyclicSchema n b = classSchema c := rfl
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    have h0 : 0 < #(univ.filter fun t : Fin n => (t : ℕ) % b = (0 : Fin n) % b) :=
      card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact lt_of_lt_of_le (Nat.cast_pos.2 h0) (hE 0)
  obtain ⟨M, hM⟩ := exists_isOptimalEq hA (S := classSchema c)
    (fun t => ⟨_, ⟨t, rfl⟩, by simp⟩) (exists_eqFeasible_classSchema c)
  obtain ⟨C, hlow, hC, rfl⟩ := exists_lowerTriangular_gram hM.1.posDef
  refine ⟨C, hlow, hC, hM.1, fun C' hC' => ?_⟩
  have h1 := partObjective_le_partLoss_sq hA hE hM hC'
  rw [← partLoss_sq_eq (E := E) (A := A) hM.1] at h1
  exact (sq_le_sq₀ (mul_nonneg (partSens_nonneg _ _) (Real.sqrt_nonneg _))
    (mul_nonneg (partSens_nonneg _ _) (Real.sqrt_nonneg _))).1 h1

end DPLean
