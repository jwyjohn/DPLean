import DPLean.Correlated.Participation

/-!
# Participation with minimum separation: three counterexamples

The workload is the prefix sum. All statements have a small number of steps and explicit rational matrices.

* `equality_not_optimal`: the constraint `∑ M t t = 1` of Problem 4.6 of arXiv 2506.08201 is not harmless. For `5` steps,
  separation `2` and `2` participations, the constraint `∑ M t t ≤ 1` permits a strictly smaller objective.
* `equality_infeasible`: for `5` steps, separation `2` and `3` participations, no positive definite `M` satisfies the
  equality constraints of the maximal patterns, but the inequality constraints have solutions.
* `banded_not_optimal_four`, `banded_not_optimal_six`: a lower triangular strategy of bandwidth `b` is not always
  optimal for minimum separation `b` and `k = n / b` participations. The examples have `4` and `6` steps. They refute the
  exact statement of the conjecture in Section 4 of Kalinin et al., arXiv 2505.12128 (version 3). They do not contradict
  the asymptotic results of that paper.

A related conjecture is in Appendix C of Choquette-Choo et al., arXiv 2306.08153 (version 2): the optimal matrices for the
prefix sum are "k-banded". The sentence does not name the schema. The numbers there (`k = 6`, `b = 342`) agree with `b` bands.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

/-- The lower triangular matrices of bandwidth `b`. -/
structure IsLowerBanded {n : ℕ} (b : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : Prop where
  lower : ∀ i j, i < j → C i j = 0
  band : ∀ i j : Fin n, (j : ℕ) + b ≤ i → C i j = 0

/-- The Gram matrix of a strategy of bandwidth `b` is zero at distance `b` or more. -/
theorem IsLowerBanded.gram_eq_zero {n b : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (h : IsLowerBanded b C)
    {t τ : Fin n} (hd : (t : ℕ) + b ≤ τ) : (Cᵀ * C) t τ = 0 ∧ (Cᵀ * C) τ t = 0 := by
  have h1 : (Cᵀ * C) t τ = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [transpose_apply]
    by_cases hi : i < τ
    · rw [h.lower i τ hi, mul_zero]
    · rw [h.band i t (by have : (τ : ℕ) ≤ i := not_lt.mp hi; omega), zero_mul]
  refine ⟨h1, ?_⟩
  rw [← h1, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [transpose_apply]; ring

/-- The off-diagonal entries of a positive semidefinite matrix are at most the mean of the diagonal entries. -/
private theorem abs_le_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (t u : Fin n) :
    |M t u| ≤ (M t t + M u u) / 2 := by
  have hs : M u t = M t u := by simpa using hM.1.apply t u
  have key : ∀ c : ℝ, 0 ≤ M t t + c * M t u + (c * M t u + c * c * M u u) := by
    intro c
    have h := hM.dotProduct_mulVec_nonneg (Pi.single t 1 + c • Pi.single u 1)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_single_one, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, single_one_dotProduct, col_apply, smul_eq_mul, hs] at h
    linarith
  have h1 := key 1
  have h2 := key (-1)
  rw [abs_le]
  constructor <;> linarith

/-- The steps at distance less than `b` from `t`. -/
private abbrev near {n : ℕ} (b : ℕ) (t : Fin n) : Finset (Fin n) :=
  univ.filter fun u : Fin n => (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b

/-- The trace of `N M` for a symmetric `N` and a positive semidefinite `M` that is zero at distance `b` or more. -/
private theorem trace_mul_le_near {n b : ℕ} {N M : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ t u, N t u = N u t)
    (hM : M.PosSemidef) (hz : ∀ t u : Fin n, (t : ℕ) + b ≤ u → M t u = 0) :
    (N * M).trace ≤ ∑ t, M t t * ∑ u ∈ near b t, |N t u| := by
  have hs : ∀ t u, M u t = M t u := fun t u => by simpa using hM.1.apply t u
  -- each term is at most the mean of two diagonal terms
  have h1 : (N * M).trace ≤ ∑ t : Fin n, ∑ u : Fin n, if (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b then
      |N t u| * ((M t t + M u u) / 2) else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
    split_ifs with h
    · calc N t u * M u t ≤ |N t u * M u t| := le_abs_self _
        _ = |N t u| * |M t u| := by rw [abs_mul, hs]
        _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le_diag hM t u) (abs_nonneg _)
    · have : M u t = 0 := by
        by_cases h' : (t : ℕ) < (u : ℕ) + b
        · rw [hs]; exact hz t u (by omega)
        · exact hz u t (by omega)
      rw [this, mul_zero]
  refine h1.trans (le_of_eq ?_)
  -- the two halves are equal, because `N` is symmetric
  have h2 : ∀ t u : Fin n, (if (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b then
      |N t u| * ((M t t + M u u) / 2) else 0) =
      (if (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b then M t t * |N t u| else 0) / 2 +
      (if (u : ℕ) < (t : ℕ) + b ∧ (t : ℕ) < (u : ℕ) + b then M u u * |N u t| else 0) / 2 := by
    intro t u
    rw [hN u t]
    by_cases h : (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' => h h'.symm]; ring
  simp only [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun t u : Fin n =>
    (if (u : ℕ) < (t : ℕ) + b ∧ (t : ℕ) < (u : ℕ) + b then M u u * |N u t| else 0) / 2)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by ring

private theorem gram_symm {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (t u : Fin n) :
    (Rᵀ * R) t u = (Rᵀ * R) u t := by
  simp only [Matrix.mul_apply, transpose_apply, mul_comm]

private theorem gram_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hdet : IsUnit C.det) :
    (Cᵀ * C).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self C
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det C).2 hdet))
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- The square of the loss. -/
private theorem partLoss_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A C : Matrix (Fin n) (Fin n) ℝ) (S : Set (Finset (Fin n))) :
    partLoss A C S E ^ 2 = partSens C S E ^ 2 * ∑ i, ∑ j, (A * C⁻¹) i j ^ 2 := by
  rw [partLoss, mul_pow, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- **Lower bound for all banded strategies** from one matrix `R` and weights `w` on the patterns. The weights must
cover, in each step `t`, the number `∑ |(Rᵀ R) t u|` over the steps `u` at distance less than `b`. -/
theorem banded_lower_bound {n b k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (A R : Matrix (Fin n) (Fin n) ℝ) (P : Finset (Finset (Fin n))) (hP : ∀ π ∈ P, π ∈ minSep n b k)
    (w : Finset (Fin n) → ℝ) (hw : ∀ π ∈ P, 0 ≤ w π)
    (hcov : ∀ t : Fin n, ∑ u ∈ univ.filter fun u : Fin n => (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b,
      |(Rᵀ * R) t u| ≤ ∑ π ∈ P.filter fun π => t ∈ π, w π)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C) (hdet : IsUnit C.det) :
    (A * Rᵀ).trace ^ 2 ≤ (∑ π ∈ P, w π) * partLoss A C (minSep n b k) E ^ 2 := by
  set M := Cᵀ * C with hMdef
  have hM : M.PosDef := gram_posDef hdet
  have hobj : 0 ≤ partObjective A M := by
    rw [hMdef, ← sum_sq_eq_partObjective A hdet]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the trace of `Rᵀ R M` is at most the total weight times the squared sensitivity
  have htr : (Rᵀ * R * M).trace ≤ (∑ π ∈ P, w π) * partSens C (minSep n b k) E ^ 2 := by
    calc (Rᵀ * R * M).trace ≤ ∑ t, M t t * ∑ u ∈ near b t, |(Rᵀ * R) t u| :=
          trace_mul_le_near (gram_symm R) hM.posSemidef fun t u h => (hC.gram_eq_zero h).1
      _ ≤ ∑ t, M t t * ∑ π ∈ P.filter fun π => t ∈ π, w π := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hcov t) ?_
          exact hM.posSemidef.diag_nonneg
      _ = ∑ π ∈ P, w π * ∑ t ∈ π, M t t := by
          simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ ≤ ∑ π ∈ P, w π * partSens C (minSep n b k) E ^ 2 :=
          Finset.sum_le_sum fun π hπ =>
            mul_le_mul_of_nonneg_left (sum_diag_le_partSens_sq C (hP π hπ)) (hw π hπ)
      _ = _ := by rw [Finset.sum_mul]
  calc (A * Rᵀ).trace ^ 2 ≤ partObjective A M * (Rᵀ * R * M).trace := trace_sq_le_partObjective_mul A R hM
    _ ≤ partObjective A M * ((∑ π ∈ P, w π) * partSens C (minSep n b k) E ^ 2) :=
        mul_le_mul_of_nonneg_left htr hobj
    _ = _ := by rw [partLoss_sq, sum_sq_eq_partObjective A hdet]; ring

/-! ### Rational certificates

The numerical data are matrices over `ℚ`. The kernel checks the finite conditions over `ℚ`; the lemmas below transfer
them to `ℝ`. -/

private instance (n b k : ℕ) (π : Finset (Fin n)) : Decidable (π ∈ minSep n b k) :=
  inferInstanceAs (Decidable (#π ≤ k ∧ ∀ t ∈ π, ∀ τ ∈ π, t < τ → (t : ℕ) + b ≤ τ))

private theorem mem_maximalPatterns_iff {n b k : ℕ} {π : Finset (Fin n)} :
    π ∈ maximalPatterns (minSep n b k) ↔
      π ∈ minSep n b k ∧ ∀ ρ : Finset (Fin n), ρ ∈ minSep n b k → π ⊆ ρ → ρ ⊆ π :=
  ⟨fun h => ⟨h.1, fun _ hρ hle => h.2 hρ hle⟩, fun h => ⟨h.1, fun _ hρ hle => h.2 _ hρ hle⟩⟩

private instance (n b k : ℕ) (π : Finset (Fin n)) : Decidable (π ∈ maximalPatterns (minSep n b k)) :=
  decidable_of_iff _ mem_maximalPatterns_iff.symm

/-- The real matrix with the entries of a rational matrix. -/
private def toReal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ := fun i j => (Q i j : ℝ)

/-- The prefix-sum workload over `ℚ`. -/
private def prefixSumQ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if j ≤ i then 1 else 0

private theorem toReal_prefixSumQ (n : ℕ) : toReal (prefixSumQ n) = prefixSum n := by
  ext i j
  simp only [toReal, prefixSumQ, prefixSum]
  split_ifs <;> simp

private theorem toReal_lower {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ} (h : ∀ i j, i < j → |Q i j| = 0) :
    ∀ i j, i < j → toReal Q i j = 0 := fun i j hij => by
  simp [toReal, abs_eq_zero.1 (h i j hij)]

private theorem toReal_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℚ) : toReal (P * Q) = toReal P * toReal Q := by
  ext i j
  simp [toReal, Matrix.mul_apply]

private theorem toReal_gram {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    (toReal Q)ᵀ * toReal Q = toReal (Qᵀ * Q) := by
  rw [toReal_mul]; rfl

private theorem trace_toReal {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℚ) :
    (toReal P * (toReal Q)ᵀ).trace = ((P * Qᵀ).trace : ℚ) := by
  have : toReal P * (toReal Q)ᵀ = toReal (P * Qᵀ) := by rw [toReal_mul]; rfl
  rw [this]
  simp [toReal, Matrix.trace]

/-- A left factor `X` with `X C = A` shows that `C` is invertible and gives `A C⁻¹ = X`. -/
private theorem isUnit_det_of_cert {n : ℕ} {C X : Matrix (Fin n) (Fin n) ℚ} (hX : X * C = prefixSumQ n) :
    IsUnit (toReal C).det := by
  have h : toReal X * toReal C = prefixSum n := by rw [← toReal_mul, hX, toReal_prefixSumQ]
  have h2 := prefixSum_isUnit_det n
  rw [← h, Matrix.det_mul] at h2
  exact isUnit_of_mul_isUnit_right h2

private theorem sum_sq_of_cert {n : ℕ} {C X : Matrix (Fin n) (Fin n) ℚ} (hX : X * C = prefixSumQ n) :
    ∑ i, ∑ j, (prefixSum n * (toReal C)⁻¹) i j ^ 2 = ((∑ i, ∑ j, X i j ^ 2 : ℚ) : ℝ) := by
  have h : toReal X * toReal C = prefixSum n := by rw [← toReal_mul, hX, toReal_prefixSumQ]
  rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_of_cert hX), Matrix.mul_one]
  simp [toReal]

/-- **Certificate for a gap** between the strategy `C` and all strategies of bandwidth `b`. All conditions are finite
conditions over `ℚ`. -/
private theorem banded_gap {n b k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (C X R : Matrix (Fin n) (Fin n) ℚ) (P : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℚ) (s l T W : ℚ)
    (hX : X * C = prefixSumQ n) (hs : 0 ≤ s)
    (habs : ∀ π : Finset (Fin n), π ∈ minSep n b k → ∑ t ∈ π, ∑ τ ∈ π, |(Cᵀ * C) t τ| ≤ s)
    (hl : ∑ i, ∑ j, X i j ^ 2 ≤ l)
    (hP : ∀ π ∈ P, π ∈ minSep n b k) (hw : ∀ π ∈ P, 0 ≤ w π)
    (hcov : ∀ t : Fin n, ∑ u ∈ univ.filter fun u : Fin n => (t : ℕ) < (u : ℕ) + b ∧ (u : ℕ) < (t : ℕ) + b,
      |(Rᵀ * R) t u| ≤ ∑ π ∈ P.filter fun π => t ∈ π, w π)
    (hT : (prefixSumQ n * Rᵀ).trace = T) (hW : ∑ π ∈ P, w π = W) (hW0 : 0 < W) (hgap : W * (s * l) < T ^ 2)
    {C' : Matrix (Fin n) (Fin n) ℝ} (hC' : IsLowerBanded b C') (hdet : IsUnit C'.det) :
    partLoss (prefixSum n) (toReal C) (minSep n b k) E < partLoss (prefixSum n) C' (minSep n b k) E := by
  have hloss0 : 0 ≤ partLoss (prefixSum n) C' (minSep n b k) E :=
    mul_nonneg (partSens_nonneg _ _) (Real.sqrt_nonneg _)
  refine lt_of_pow_lt_pow_left₀ 2 hloss0 ?_
  -- the upper bound for `C`
  have hsens : partSens (toReal C) (minSep n b k) E ^ 2 ≤ (s : ℝ) := by
    refine partSens_sq_le_of_abs _ (by exact_mod_cast hs) fun π hπ => ?_
    rw [toReal_gram]
    simp only [toReal]
    exact_mod_cast habs π hπ
  have hup : partLoss (prefixSum n) (toReal C) (minSep n b k) E ^ 2 ≤ s * l := by
    rw [partLoss_sq, sum_sq_of_cert hX]
    refine mul_le_mul hsens (by exact_mod_cast hl) ?_ (by exact_mod_cast hs)
    exact_mod_cast Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j)
  -- the lower bound for `C'`
  have hlow := banded_lower_bound (E := E) (prefixSum n) (toReal R) P hP (fun π => (w π : ℝ))
    (fun π hπ => by exact_mod_cast hw π hπ)
    (fun t => by rw [toReal_gram]; simp only [toReal]; exact_mod_cast hcov t) hC' hdet
  rw [← toReal_prefixSumQ, trace_toReal, hT, toReal_prefixSumQ, ← Rat.cast_sum, hW] at hlow
  have hgap' : (W : ℝ) * (s * l) < (T : ℝ) ^ 2 := by exact_mod_cast hgap
  have hW0' : (0 : ℝ) < W := by exact_mod_cast hW0
  exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_left hup hW0'.le).trans_lt (hgap'.trans_le hlow)) hW0'.le

private def C5 : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
  (!![618, 0, 0, 0, 0; 395, 678, 0, 0, 0; 0, 279, 613, 0, 0; 0, 0, 294, 643, 0; 0, 0, 0, 219, 680] i j : ℚ) * 5 / 5001

private def X5 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1667/1030, 0, 0, 0, 0;
    471761/698340, 1667/1130, 0, 0, 0;
    118225307/107020605, 278389/346345, 5001/3065, 0, 0;
    125032119757/137628498030, 247372798/222699835, 1745349/1970795, 5001/3215, 0;
    18187214663923/18717475732080, 153240763691/151435887800, 754415853/670070300, 2305461/2186200, 5001/3400]

private def R5 : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
  (!![2859, -1695, 715, -325, 106; 1164, 1650, -696, 316, -103; 1879, 238, 2352, -1068, 347;
    1554, 879, 968, 1797, -584; 1660, 671, 1418, 865, 1719] i j : ℚ) / 1000

private theorem X5_mul_C5 : X5 * C5 = prefixSumQ 5 := by decide +kernel

private theorem C5_diag : ∀ π : Finset (Fin 5), π ∈ minSep 5 2 2 → ∑ t ∈ π, (C5ᵀ * C5) t t ≤ 1 := by
  decide +kernel

private theorem C5_orth : ∀ t τ : Fin 5, (t : ℕ) + 2 ≤ τ → (C5ᵀ * C5) t τ = 0 ∧ (C5ᵀ * C5) τ t = 0 := by
  decide +kernel

private theorem X5_sum : ∑ i, ∑ j, X5 i j ^ 2 ≤ 21555139/1000000 := by decide +kernel

private theorem R5_trace : (prefixSumQ 5 * R5ᵀ).trace = 21673/1000 := by decide +kernel

private theorem R5_near : ∑ t : Fin 5, ∑ u ∈ univ.filter (fun u : Fin 5 => (t : ℕ) < (u : ℕ) + 2 ∧
    (u : ℕ) < (t : ℕ) + 2), |(R5ᵀ * R5) t u| = 2 * (10838197/500000) := by decide +kernel

/-- **`= 1` is not harmless.** With `5` steps, separation `2` and `2` participations, some `M` that satisfies the
constraints with `≤ 1` has a strictly smaller objective than each `M'` that satisfies them with `= 1`. The patterns are
the maximal patterns. This refutes Conjecture 4.7 of arXiv 2506.08201. -/
theorem equality_not_optimal :
    ∃ M, IneqFeasible (maximalPatterns (minSep 5 2 2)) M ∧
      ∀ M', EqFeasible (maximalPatterns (minSep 5 2 2)) M' →
        partObjective (prefixSum 5) M + 1 / 10 < partObjective (prefixSum 5) M' := by
  have hdet := isUnit_det_of_cert X5_mul_C5
  refine ⟨(toReal C5)ᵀ * toReal C5, ⟨gram_posDef hdet, fun π hπ => ?_, fun π hπ t ht τ hτ hne => ?_⟩,
    fun M' hM' => ?_⟩
  · rw [toReal_gram]
    simp only [toReal]
    exact_mod_cast C5_diag π hπ.1
  · rw [toReal_gram]
    simp only [toReal]
    rcases lt_or_gt_of_ne hne with h | h
    · exact_mod_cast (C5_orth t τ (hπ.1.2 t ht τ hτ h)).1
    · exact_mod_cast (C5_orth τ t (hπ.1.2 τ hτ t ht h)).2
  -- the objective of `M`
  have hobj : partObjective (prefixSum 5) ((toReal C5)ᵀ * toReal C5) ≤ 21555139/1000000 := by
    rw [← sum_sq_eq_partObjective _ hdet, sum_sq_of_cert X5_mul_C5]
    have := (Rat.cast_le (K := ℝ)).2 X5_sum
    push_cast at this ⊢
    exact this
  -- the equality constraints give `M' t t = 1 / 2`
  have hpair : ∀ t τ : Fin 5, t ≠ τ → {t, τ} ∈ maximalPatterns (minSep 5 2 2) → M' t t + M' τ τ = 1 := by
    intro t τ hne h
    have := hM'.diag _ h
    rwa [Finset.sum_pair hne] at this
  have h02 := hpair 0 2 (by decide) (by decide +kernel)
  have h03 := hpair 0 3 (by decide) (by decide +kernel)
  have h04 := hpair 0 4 (by decide) (by decide +kernel)
  have h13 := hpair 1 3 (by decide) (by decide +kernel)
  have h24 := hpair 2 4 (by decide) (by decide +kernel)
  have hdiag : ∀ t, M' t t = 1 / 2 := by
    intro t
    fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hfar : ∀ t u : Fin 5, (t : ℕ) + 2 ≤ u → {t, u} ∈ maximalPatterns (minSep 5 2 2) := by decide +kernel
  have hzero : ∀ t u : Fin 5, (t : ℕ) + 2 ≤ u → M' t u = 0 := fun t u h =>
    hM'.orth _ (hfar t u h) t (by simp) u (by simp) (by rintro rfl; omega)
  -- the trace bound
  have htr : ((toReal R5)ᵀ * toReal R5 * M').trace ≤ 10838197/500000 := by
    refine (trace_mul_le_near (gram_symm _) hM'.posDef.posSemidef hzero).trans (le_of_eq ?_)
    simp only [hdiag, ← Finset.mul_sum]
    have := congrArg (Rat.cast : ℚ → ℝ) R5_near
    rw [toReal_gram]
    simp only [toReal]
    push_cast at this ⊢
    rw [this]
    norm_num
  have hcs := trace_sq_le_partObjective_mul (prefixSum 5) (toReal R5) hM'.posDef
  have hpos := partObjective_pos (prefixSum_isUnit_det 5) hM'.posDef
  rw [← toReal_prefixSumQ, trace_toReal, R5_trace, toReal_prefixSumQ] at hcs
  have h := hcs.trans (mul_le_mul_of_nonneg_left htr hpos.le)
  push_cast at h
  linarith

/-- In this example the constraints with `= 1` have a solution. -/
theorem equality_feasible_five_two_two : ∃ M, EqFeasible (maximalPatterns (minSep 5 2 2)) M := by
  refine ⟨(1 / 2 : ℝ) • 1, Matrix.PosDef.one.smul (by norm_num), fun π hπ => ?_, fun π _ t _ τ _ hne => ?_⟩
  · have hcard : ∀ π : Finset (Fin 5), π ∈ maximalPatterns (minSep 5 2 2) → #π = 2 := by decide +kernel
    simp [hcard π hπ]
  · simp [Matrix.one_apply_ne hne]

/-- **The equality constraints can have no solution.** With `5` steps, separation `2` and `3` participations, the
patterns `{0, 3}`, `{1, 3}`, `{1, 4}`, `{0, 2, 4}` force `M 2 2 = 0`. -/
theorem equality_infeasible :
    (¬ ∃ M, EqFeasible (maximalPatterns (minSep 5 2 3)) M) ∧
      ∃ M, IneqFeasible (maximalPatterns (minSep 5 2 3)) M := by
  constructor
  · rintro ⟨M, hM⟩
    have h03 := hM.diag {0, 3} (by decide +kernel)
    have h13 := hM.diag {1, 3} (by decide +kernel)
    have h14 := hM.diag {1, 4} (by decide +kernel)
    have h024 := hM.diag {0, 2, 4} (by decide +kernel)
    rw [Finset.sum_pair (by decide)] at h03 h13 h14
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h024
    have h2 : 0 < M 2 2 := hM.posDef.diag_pos
    linarith
  · refine ⟨(1 / 3 : ℝ) • 1, Matrix.PosDef.one.smul (by norm_num), fun π hπ => ?_, fun π _ t _ τ _ hne => ?_⟩
    · have hcard : (#π : ℝ) ≤ 3 := by exact_mod_cast hπ.1.1
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
      linarith
    · simp [Matrix.one_apply_ne hne]

private def C4 : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  (!![66449, 0, 0, 0; 37850, 71821, 0, 0; -154, 27240, 60216, 0; 405, 0, 22927, 64029] i j : ℚ) / 100000

private def X4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![100000/66449, 0, 0, 0;
    3397100000/4772433629, 100000/71821, 0, 0;
    38596152125000/35922107925483, 137400000/180198889, 12500/7527, 0;
    2150727620794150000/2300056648360751007, 11399799100000/11537954663781, 513775000/481946283, 100000/64029]

private def R4 : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  (!![226224, -120067, 54376, -19471; 106157, 138808, -62864, 22510; 160534, 21567, 267560, -95805;
    141063, 63548, 149245, 188330] i j : ℚ) / 100000

private def w4 (π : Finset (Fin 4)) : ℚ :=
  if π = {0, 2} then 2519283/250000 else if π = {0, 3} then 367267/500000 else 477343/125000

/-- **Bandwidth `b` is not optimal for separation `b`**: `4` steps, separation `2`, at most `2 = 4 / 2` participations. An
invertible lower triangular strategy is strictly better than each invertible strategy of bandwidth `2`. -/
theorem banded_not_optimal_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ C : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, i < j → C i j = 0) ∧ IsUnit C.det ∧
      ∀ C' : Matrix (Fin 4) (Fin 4) ℝ, IsLowerBanded 2 C' → IsUnit C'.det →
        partLoss (prefixSum 4) C (minSep 4 2 2) E < partLoss (prefixSum 4) C' (minSep 4 2 2) E := by
  have hX : X4 * C4 = prefixSumQ 4 := by decide +kernel
  refine ⟨toReal C4, toReal_lower (by decide +kernel), isUnit_det_of_cert hX, fun C' hC' hdet => ?_⟩
  exact banded_gap C4 X4 R4 {{0, 2}, {0, 3}, {1, 3}} w4 (19999973/20000000) (14629991/1000000)
    (365759/25000) (1463041/100000) hX (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) hC' hdet

private def C6 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (!![5399, 0, 0, 0, 0, 0; 3517, 5970, 0, 0, 0, 0; -20, 2489, 5173, 0, 0, 0; 39, -125, 2669, 5491, 0, 0;
    0, 323, -46, 2127, 4658, 0; 0, 0, 125, 0, 1697, 4834] i j : ℚ) / 10000

private def X6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![10000/5399, 0, 0, 0, 0, 0;
    2453000/3223203, 1000/597, 0, 0, 0, 0;
    21562582000/16673629119, 2684000/3088281, 10000/5173, 0, 0, 0;
    91238922550000/91554897492429, 22027610000/16957750971, 1660000/1670879, 10000/5491, 0, 0;
    86211969162692500/71077118753289047, 12882631992500/13164867337153, 5610125000/3891477191,
      12655000/12788539, 5000/2329, 0;
    578880596338615696250/515380188080098879797, 106138646619861250/95458453061696403,
      11609733977500/9405700370647, 39610932500/30909898763, 7842500/5629193, 5000/2417]

private def R6 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  (!![3451, -2077, 1023, -508, 245, -86; 1375, 2014, -992, 493, -238, 84; 2398, -1, 3720, -1848, 892, -314;
    1889, 1000, 1379, 2747, -1326, 467; 2135, 517, 2509, 529, 4460, -1570;
    2048, 687, 2111, 1310, 2423, 3278] i j : ℚ) / 1000

private def w6 (π : Finset (Fin 6)) : ℚ :=
  if π = {0, 2, 4} then 56877/2000 else if π = {0, 2, 5} then 54/625 else
    if π = {0, 3, 5} then 3349/1000 else 101127/10000

/-- The same for `6` steps, separation `2` and at most `3 = 6 / 2` participations: an invertible lower triangular strategy is
strictly better than each invertible strategy of bandwidth `2`. -/
theorem banded_not_optimal_six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ C : Matrix (Fin 6) (Fin 6) ℝ, (∀ i j, i < j → C i j = 0) ∧ IsUnit C.det ∧
      ∀ C' : Matrix (Fin 6) (Fin 6) ℝ, IsLowerBanded 2 C' → IsUnit C'.det →
        partLoss (prefixSum 6) C (minSep 6 2 3) E < partLoss (prefixSum 6) C' (minSep 6 2 3) E := by
  have hX : X6 * C6 = prefixSumQ 6 := by decide +kernel
  refine ⟨toReal C6, toReal_lower (by decide +kernel), isUnit_det_of_cert hX, fun C' hC' hdet => ?_⟩
  exact banded_gap C6 X6 R6 {{0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {1, 3, 5}} w6 (100003963/100000000)
    (8388741/200000) (41979/1000) (209933/5000) hX (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)
    (by norm_num) hC' hdet

end DPLean
