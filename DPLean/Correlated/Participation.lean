import Mathlib

/-!
# Correlated noise with several participations: definitions and the dual certificate

A stream has the steps `ι`. A *pattern* `π : Finset ι` is a set of steps in which one unit takes part. A *schema* is a
set of patterns. In each step of its pattern, the unit contributes a vector of norm at most `1` in the model space `E`.
The mechanism releases `C G + noise`; the strategy `C` is an invertible matrix. For the workload `A`, the loss is the
sensitivity of `C` times the Frobenius norm of `A C⁻¹`.

The definitions follow Pillutla et al., *Correlated Noise Mechanisms for Differentially Private Learning*,
arXiv 2506.08201 (Definition 3.12, Lemma 3.15, Problem 4.6).
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The values `‖C (G - G')‖_F` for two streams `G`, `G'` that differ in one unit: there is a pattern `π` of the schema
such that `G - G'` has rows of norm at most `1` on `π` and rows `0` outside `π`. -/
def sensValues (C : Matrix ι ι ℝ) (S : Set (Finset ι)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Set ℝ :=
  {r | ∃ π ∈ S, ∃ u : ι → E, (∀ t, ‖u t‖ ≤ 1) ∧ r = √(∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2)}

/-- The sensitivity of the strategy `C` for the schema `S` and the model space `E`. -/
noncomputable def partSens (C : Matrix ι ι ℝ) (S : Set (Finset ι)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ℝ :=
  sSup (sensValues C S E)

/-- The loss of the strategy `C` for the workload `A`, without the constant factor of the root mean square. -/
noncomputable def partLoss (A C : Matrix ι ι ℝ) (S : Set (Finset ι)) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ℝ :=
  partSens C S E * √(∑ i, ∑ j, (A * C⁻¹) i j ^ 2)

/-- The constraints of Problem 4.6 of arXiv 2506.08201 for the Gram matrix `M = Cᵀ C`. -/
structure EqFeasible (S : Set (Finset ι)) (M : Matrix ι ι ℝ) : Prop where
  posDef : M.PosDef
  diag : ∀ π ∈ S, ∑ t ∈ π, M t t = 1
  orth : ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → M t τ = 0

/-- The same constraints with `≤ 1` in place of `= 1`. -/
structure IneqFeasible (S : Set (Finset ι)) (M : Matrix ι ι ℝ) : Prop where
  posDef : M.PosDef
  diag : ∀ π ∈ S, ∑ t ∈ π, M t t ≤ 1
  orth : ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → M t τ = 0

/-- The objective `tr (A M⁻¹ Aᵀ)` of Problem 4.6. -/
noncomputable def partObjective (A M : Matrix ι ι ℝ) : ℝ := (A * M⁻¹ * Aᵀ).trace

/-- `M` solves Problem 4.6 for the workload `A` and the schema `S`. -/
def IsOptimalEq (A : Matrix ι ι ℝ) (S : Set (Finset ι)) (M : Matrix ι ι ℝ) : Prop :=
  EqFeasible S M ∧ ∀ M', EqFeasible S M' → partObjective A M ≤ partObjective A M'

omit [Fintype ι] [DecidableEq ι] in
theorem EqFeasible.ineqFeasible {S : Set (Finset ι)} {M : Matrix ι ι ℝ} (h : EqFeasible S M) :
    IneqFeasible S M :=
  ⟨h.posDef, fun π hπ => (h.diag π hπ).le, h.orth⟩

/-! ### The sensitivity in terms of the Gram matrix -/

section Sens

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖C U‖_F² = ∑ (Cᵀ C) t τ ⟪u t, u τ⟫`, where the sum is over the pattern. -/
theorem sum_norm_sq_eq_gram (C : Matrix ι ι ℝ) (π : Finset ι) (u : ι → E) :
    ∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2 = ∑ t ∈ π, ∑ τ ∈ π, (Cᵀ * C) t τ * ⟪u t, u τ⟫ := by
  have h1 : ∀ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2 =
      ∑ t ∈ π, ∑ τ ∈ π, C i t * C i τ * ⟪u t, u τ⟫ := by
    intro i
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun t _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  rfl

theorem bddAbove_sensValues (C : Matrix ι ι ℝ) (S : Set (Finset ι)) : BddAbove (sensValues C S E) := by
  refine ⟨√(∑ i, (∑ t, |C i t|) ^ 2), ?_⟩
  rintro r ⟨π, -, u, hu, rfl⟩
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖∑ t ∈ π, C i t • u t‖ ≤ ∑ t ∈ π, ‖C i t • u t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ π, |C i t| := by
        refine sum_le_sum fun t _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hu t)
    _ ≤ ∑ t, |C i t| := sum_le_univ_sum_of_nonneg fun t => abs_nonneg _

theorem partSens_nonneg (C : Matrix ι ι ℝ) (S : Set (Finset ι)) : 0 ≤ partSens C S E := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨π, -, u, -, rfl⟩
  exact Real.sqrt_nonneg _

/-- Each admissible family of contributions gives a lower bound for the squared sensitivity. -/
theorem gram_le_partSens_sq (C : Matrix ι ι ℝ) {S : Set (Finset ι)} {π : Finset ι} (hπ : π ∈ S)
    {u : ι → E} (hu : ∀ t, ‖u t‖ ≤ 1) :
    ∑ t ∈ π, ∑ τ ∈ π, (Cᵀ * C) t τ * ⟪u t, u τ⟫ ≤ partSens C S E ^ 2 := by
  rw [← sum_norm_sq_eq_gram]
  have h0 : 0 ≤ ∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2 := sum_nonneg fun i _ => by positivity
  have h1 : √(∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2) ≤ partSens C S E :=
    le_csSup (bddAbove_sensValues C S) ⟨π, hπ, u, hu, rfl⟩
  calc ∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2 = √(∑ i, ‖∑ t ∈ π, C i t • u t‖ ^ 2) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ partSens C S E ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

/-- The sum of the absolute values of the Gram matrix gives an upper bound. -/
theorem partSens_sq_le_of_abs (C : Matrix ι ι ℝ) {S : Set (Finset ι)} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ π ∈ S, ∑ t ∈ π, ∑ τ ∈ π, |(Cᵀ * C) t τ| ≤ K) : partSens C S E ^ 2 ≤ K := by
  have h1 : partSens C S E ≤ √K := by
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro r ⟨π, hπ, u, hu, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    rw [sum_norm_sq_eq_gram]
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun τ _ => ?_) (h π hπ)
    have h2 : |⟪u t, u τ⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hu τ))
    calc (Cᵀ * C) t τ * ⟪u t, u τ⟫ ≤ |(Cᵀ * C) t τ * ⟪u t, u τ⟫| := le_abs_self _
      _ = |(Cᵀ * C) t τ| * |⟪u t, u τ⟫| := abs_mul _ _
      _ ≤ |(Cᵀ * C) t τ| := mul_le_of_le_one_right (abs_nonneg _) h2
  calc partSens C S E ^ 2 ≤ √K ^ 2 := pow_le_pow_left₀ (partSens_nonneg C S) h1 2
    _ = K := Real.sq_sqrt hK

omit [Fintype ι] in
/-- For a symmetric matrix `M` there are signs `s` such that the quadratic form of `M` at `s`, restricted to `π`, is at
least the sum of the diagonal entries over `π`. The induction chooses one sign after the other. -/
private theorem exists_signs_sum_diag_le (M : Matrix ι ι ℝ) (hM : ∀ t τ, M t τ = M τ t) (π : Finset ι) :
    ∃ s : ι → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∑ t ∈ π, M t t ≤ ∑ t ∈ π, ∑ τ ∈ π, M t τ * (s t * s τ) := by
  induction π using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | insert a π ha ih =>
    obtain ⟨s, hs, hle⟩ := ih
    -- the sign of the cross term
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * ∑ τ ∈ π, M a τ * s τ := by
      rcases le_total 0 (∑ τ ∈ π, M a τ * s τ) with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    refine ⟨Function.update s a σ, fun t => ?_, ?_⟩
    · by_cases h : t = a
      · subst h; simpa using hσ
      · simpa [h] using hs t
    · have hne : ∀ t ∈ π, Function.update s a σ t = s t := fun t ht =>
        Function.update_of_ne (ne_of_mem_of_not_mem ht ha) _ _
      have h1 : ∑ τ ∈ π, M a τ * (σ * Function.update s a σ τ) =
          σ * ∑ τ ∈ π, M a τ * s τ := by
        rw [mul_sum]
        refine sum_congr rfl fun τ hτ => ?_
        rw [hne τ hτ]; ring
      have h2 : ∑ t ∈ π, M t a * (Function.update s a σ t * σ) =
          σ * ∑ τ ∈ π, M a τ * s τ := by
        rw [mul_sum]
        refine sum_congr rfl fun τ hτ => ?_
        rw [hne τ hτ, hM τ a]; ring
      have h3 : ∑ t ∈ π, ∑ τ ∈ π, M t τ * (Function.update s a σ t * Function.update s a σ τ) =
          ∑ t ∈ π, ∑ τ ∈ π, M t τ * (s t * s τ) :=
        sum_congr rfl fun t ht => sum_congr rfl fun τ hτ => by rw [hne t ht, hne τ hτ]
      have h4 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
      simp only [sum_insert ha, sum_add_distrib, Function.update_self]
      rw [h1, h2, h3, h4]
      linarith

/-- For each strategy and each nontrivial model space, the squared sensitivity is at least the sum of the diagonal
entries of the Gram matrix over a pattern. (Choose random signs.) -/
theorem sum_diag_le_partSens_sq [Nontrivial E] (C : Matrix ι ι ℝ) {S : Set (Finset ι)} {π : Finset ι}
    (hπ : π ∈ S) : ∑ t ∈ π, (Cᵀ * C) t t ≤ partSens C S E ^ 2 := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hsymm : ∀ t τ, (Cᵀ * C) t τ = (Cᵀ * C) τ t := by
    intro t τ
    simp only [Matrix.mul_apply, transpose_apply, mul_comm]
  obtain ⟨s, hs, hle⟩ := exists_signs_sum_diag_le (Cᵀ * C) hsymm π
  have hu : ∀ t, ‖s t • e‖ ≤ 1 := by
    intro t
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    rcases hs t with h | h <;> simp [h]
  refine hle.trans (le_trans (le_of_eq ?_) (gram_le_partSens_sq C hπ hu))
  refine sum_congr rfl fun t _ => sum_congr rfl fun τ _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- For a nonempty schema and a nontrivial model space `E`, the squared sensitivity is `1` for each strategy with an
equality-feasible Gram matrix. -/
theorem partSens_sq_eq_one_of_eqFeasible [Nontrivial E] {C : Matrix ι ι ℝ} {S : Set (Finset ι)}
    (hS : S.Nonempty) (h : EqFeasible S (Cᵀ * C)) : partSens C S E ^ 2 = 1 := by
  refine le_antisymm (partSens_sq_le_of_abs C zero_le_one fun π hπ => ?_) ?_
  · -- in a pattern, only the diagonal entries are different from zero
    rw [← h.diag π hπ]
    refine sum_le_sum fun t ht => ?_
    rw [sum_eq_single_of_mem t ht fun τ hτ hne => by
      rw [h.orth π hπ t ht τ hτ hne.symm, abs_zero]]
    exact (abs_of_pos h.posDef.diag_pos).le
  · obtain ⟨π, hπ⟩ := hS
    rw [← h.diag π hπ]
    exact sum_diag_le_partSens_sq C hπ

end Sens

/-! ### The dual certificate -/

omit [DecidableEq ι] in
/-- `tr (X Yᵀ)` is the entrywise inner product of `X` and `Y`. -/
private theorem trace_mul_transpose_eq_sum (X Y : Matrix ι ι ℝ) :
    (X * Yᵀ).trace = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]

/-- The squared Frobenius norm of `A C⁻¹` is the objective at the Gram matrix `Cᵀ C`. The proof does not use `hC`. For a
singular `C`, Lean puts `C⁻¹ = 0`, and the identity has no meaning for a strategy. -/
theorem sum_sq_eq_partObjective (A : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} (hC : IsUnit C.det) :
    ∑ i, ∑ j, (A * C⁻¹) i j ^ 2 = partObjective A (Cᵀ * C) := by
  have h : A * (Cᵀ * C)⁻¹ * Aᵀ = (A * C⁻¹) * (A * C⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, transpose_mul, transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  rw [partObjective, h, trace_mul_transpose_eq_sum]
  simp only [sq]

open scoped MatrixOrder in
/-- A positive definite matrix is `Cᵀ C` for an invertible matrix `C` (the positive square root). -/
private theorem exists_eq_transpose_mul_self {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ C : Matrix ι ι ℝ, IsUnit C.det ∧ M = Cᵀ * C := by
  have h0 : (0 : Matrix ι ι ℝ) ≤ M := hM.posSemidef.nonneg
  have hs : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    have := (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hm : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M h0
  refine ⟨CFC.sqrt M, ?_, by rw [hs, hm]⟩
  have hd : (CFC.sqrt M).det * (CFC.sqrt M).det = M.det := by rw [← det_mul, hm]
  refine isUnit_iff_ne_zero.2 fun h => hM.det_pos.ne' ?_
  rw [← hd, h, mul_zero]

/-- **Certificate.** `(tr (A Rᵀ))² ≤ tr (A M⁻¹ Aᵀ) · tr (Rᵀ R M)` for each matrix `R` and each positive definite `M`
(the Cauchy–Schwarz inequality). -/
theorem trace_sq_le_partObjective_mul (A R : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (A * Rᵀ).trace ^ 2 ≤ partObjective A M * (Rᵀ * R * M).trace := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_transpose_mul_self hM
  -- both sides in terms of `X = A C⁻¹` and `Y = R Cᵀ`
  have h1 : A * Rᵀ = (A * C⁻¹) * (R * Cᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹,
      nonsing_inv_mul C hC, Matrix.one_mul]
  have h2 : (Rᵀ * R * (Cᵀ * C)).trace = ∑ i, ∑ j, (R * Cᵀ) i j ^ 2 := by
    have : (Rᵀ * R * (Cᵀ * C)).trace = ((R * Cᵀ) * (R * Cᵀ)ᵀ).trace := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this, trace_mul_transpose_eq_sum]
    simp only [sq]
  rw [← sum_sq_eq_partObjective A hC, h1, h2, trace_mul_transpose_eq_sum]
  simp only [← Fintype.sum_prod_type']
  exact sum_mul_sq_le_sq_mul_sq univ (fun p : ι × ι => (A * C⁻¹) p.1 p.2)
    fun p : ι × ι => (R * Cᵀ) p.1 p.2

theorem partObjective_pos [Nonempty ι] {A M : Matrix ι ι ℝ} (hA : IsUnit A.det) (hM : M.PosDef) :
    0 < partObjective A M := by
  have h : (A * M⁻¹ * Aᴴ).PosDef := hM.inv.mul_mul_conjTranspose_same
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det A).2 hA))
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.trace_pos

/-! ### Schemas on `Fin n` -/

/-- The prefix-sum workload. -/
def prefixSum (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then 1 else 0

/-- Participation with minimum separation `b` and at most `k` participations (Definition 3.14 of arXiv 2506.08201). -/
def minSep (n b k : ℕ) : Set (Finset (Fin n)) :=
  {π | #π ≤ k ∧ ∀ t ∈ π, ∀ τ ∈ π, t < τ → (t : ℕ) + b ≤ τ}

/-- The patterns of a schema that are maximal for the inclusion. They give the same sensitivity
(`partSens_maximalPatterns`). -/
def maximalPatterns {α : Type*} (S : Set (Finset α)) : Set (Finset α) := {π | Maximal (· ∈ S) π}

/-- Cyclic participation: the steps in one pattern are the steps with the same remainder modulo `b`. For `b ≥ 1` and
`n = b k` this is Eq. (3.16) of arXiv 2506.08201. For another `n` the last epoch is incomplete. For `b = 0` each pattern
has one step, because `t % 0 = t` in Lean. -/
def cyclicSchema (n b : ℕ) : Set (Finset (Fin n)) :=
  {π | ∃ s : Fin n, π = univ.filter fun t : Fin n => (t : ℕ) % b = s % b}

theorem partSens_maximalPatterns {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Matrix ι ι ℝ) (S : Set (Finset ι)) :
    partSens C (maximalPatterns S) E = partSens C S E := by
  have h : sensValues C (maximalPatterns S) E ⊆ sensValues C S E := by
    rintro r ⟨π, hπ, u, hu, rfl⟩
    exact ⟨π, hπ.prop, u, hu, rfl⟩
  have h' : sensValues C S E ⊆ sensValues C (maximalPatterns S) E := by
    rintro r ⟨π, hπ, u, hu, rfl⟩
    obtain ⟨π', hle, hmax⟩ := (Set.toFinite S).exists_le_maximal hπ
    -- extend the contributions by zero
    refine ⟨π', hmax, fun t => if t ∈ π then u t else 0, fun t => ?_, ?_⟩
    · by_cases ht : t ∈ π
      · simpa [ht] using hu t
      · simp [ht]
    · congr 1
      refine sum_congr rfl fun i _ => ?_
      congr 2
      rw [← sum_subset hle fun t _ ht => by simp [ht]]
      exact sum_congr rfl fun t ht => by simp [ht]
  rw [partSens, partSens, h.antisymm h']

theorem prefixSum_isUnit_det (n : ℕ) : IsUnit (prefixSum n).det := by
  have h : (prefixSum n).IsLowerTriangular := by
    intro i j hij
    have hij' : ¬ j ≤ i := not_le.2 hij
    simp [prefixSum, hij']
  rw [det_of_isLowerTriangular _ h]
  simp [prefixSum]

end DPLean
