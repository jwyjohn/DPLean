import DPLean.Correlated.CyclicOptimal

/-!
# When does orthogonality inside the patterns lose nothing?

Problem 4.6 of arXiv 2506.08201 has the simplification that the columns of one pattern are orthogonal. This file gives the
exact condition on the schema for "each workload". Assume that each step is in a pattern, that the model space `E` is
nontrivial, and that no pattern has more steps than the dimension of `E`.

* `orthogonal_lossless_iff`: orthogonality loses nothing for each invertible workload **if and only if** different maximal
  patterns are disjoint.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In each pattern, the columns of `C` are orthogonal. -/
def PatternOrthogonal (S : Set (Finset ι)) (C : Matrix ι ι ℝ) : Prop :=
  ∀ π ∈ S, ∀ t ∈ π, ∀ τ ∈ π, t ≠ τ → (Cᵀ * C) t τ = 0

/-- Orthogonality loses nothing for the workload `A`: for each strategy there is an orthogonal strategy that is at least as
good. -/
def OrthogonalLossless (S : Set (Finset ι)) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix ι ι ℝ) : Prop :=
  ∀ C : Matrix ι ι ℝ, IsUnit C.det →
    ∃ C₀ : Matrix ι ι ℝ, IsUnit C₀.det ∧ PatternOrthogonal S C₀ ∧ partLoss A C₀ S E ≤ partLoss A C S E

/-! ### Weights for two maximal patterns that intersect -/

/-- A positive vector with pattern sums at most `1` can be enlarged such that the tight patterns cover all steps. (Raise one
coordinate after the other to the largest possible value.) -/
private theorem exists_tight_cover {T : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ T, t ∈ π) {x : ι → ℝ}
    (hx : ∀ π ∈ T, ∑ t ∈ π, x t ≤ 1) :
    ∃ x' : ι → ℝ, (∀ t, x t ≤ x' t) ∧ (∀ π ∈ T, ∑ t ∈ π, x' t ≤ 1) ∧
      ∀ t, ∃ π ∈ T, t ∈ π ∧ ∑ τ ∈ π, x' τ = 1 := by
  suffices H : ∀ s : Finset ι, ∃ x' : ι → ℝ, (∀ t, x t ≤ x' t) ∧ (∀ π ∈ T, ∑ t ∈ π, x' t ≤ 1) ∧
      ∀ t ∈ s, ∃ π ∈ T, t ∈ π ∧ ∑ τ ∈ π, x' τ = 1 by
    obtain ⟨x', h1, h2, h3⟩ := H univ
    exact ⟨x', h1, h2, fun t => h3 t (mem_univ t)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, fun _ => le_rfl, hx, by simp⟩
  | insert a s _ ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    -- the pattern through `a` with the smallest slack
    obtain ⟨R, ⟨hR, haR⟩, hmin⟩ := Set.exists_min_image {π | π ∈ T ∧ a ∈ π}
      (fun π => 1 - ∑ t ∈ π, z t) (Set.toFinite _) (hcover a)
    set v := 1 - ∑ t ∈ R, z t with hv
    have hv0 : 0 ≤ v := sub_nonneg.2 (h2 R hR)
    have hsum : ∀ π : Finset ι, ∑ t ∈ π, (z t + if t = a then v else 0) =
        ∑ t ∈ π, z t + if a ∈ π then v else 0 := fun π => by
      rw [sum_add_distrib, sum_ite_eq']
    have hle : ∀ π ∈ T, ∑ t ∈ π, (z t + if t = a then v else 0) ≤ 1 := by
      intro π hπ
      rw [hsum]
      split_ifs with ha
      · have : v ≤ 1 - ∑ t ∈ π, z t := hmin π ⟨hπ, ha⟩
        linarith
      · simpa using h2 π hπ
    have hge : ∀ t, z t ≤ z t + if t = a then v else 0 := fun t => by
      split_ifs <;> linarith
    refine ⟨fun t => z t + if t = a then v else 0, fun t => (h1 t).trans (hge t), hle, fun t ht => ?_⟩
    rcases mem_insert.1 ht with rfl | ht
    · refine ⟨R, hR, haR, ?_⟩
      rw [hsum, ite_eq_left haR, hv]
      ring
    · obtain ⟨π, hπ, htπ, h4⟩ := h3 t ht
      exact ⟨π, hπ, htπ, le_antisymm (hle π hπ) (h4 ▸ sum_le_sum fun τ _ => hge τ)⟩

/-- If two maximal patterns intersect, there is a positive vector with pattern sums at most `1` such that two different
maximal patterns that intersect are tight. -/
private theorem exists_two_tight {S : Set (Finset ι)}
    (h : ∃ π ∈ maximalPatterns S, ∃ π' ∈ maximalPatterns S, π ≠ π' ∧ ¬ Disjoint π π') :
    ∃ x : ι → ℝ, (∀ t, 0 < x t) ∧ (∀ π ∈ maximalPatterns S, ∑ t ∈ π, x t ≤ 1) ∧
      ∃ P ∈ maximalPatterns S, ∃ R ∈ maximalPatterns S, P ≠ R ∧ ¬ Disjoint P R ∧
        ∑ t ∈ P, x t = 1 ∧ ∑ t ∈ R, x t = 1 := by
  obtain ⟨P, hP, P', hP', hne, hdisj⟩ := h
  -- two different maximal patterns do not contain each other
  have hanti : ∀ π ∈ maximalPatterns S, ∀ π' ∈ maximalPatterns S, π ⊆ π' → π = π' :=
    fun π hπ π' hπ' hle => le_antisymm hle (hπ.2 hπ'.prop hle)
  obtain ⟨a, haP, haP'⟩ := not_disjoint_iff.1 hdisj
  have hK : (0 : ℝ) < #P := by exact_mod_cast card_pos.2 ⟨a, haP⟩
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  set K : ℝ := ((#P : ℕ) : ℝ) with hKdef
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hndef
  -- the start vector: `1 / #P` on `P`, very small outside `P`
  set e : ℝ := 1 / (2 * K * n) with he
  have he0 : 0 < e := by positivity
  have hne' : n * e = 1 / (2 * K) := by rw [he]; field_simp
  have hhalf : 1 / (2 * K) < 1 / K := by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) hK]; linarith
  set z : ι → ℝ := fun t => if t ∈ P then 1 / K else e with hz
  have hz0 : ∀ t, 0 < z t := fun t => by
    simp only [hz]
    split_ifs <;> positivity
  have hzsum : ∀ π : Finset ι, ∑ t ∈ π, z t ≤ #(π.filter (· ∈ P)) / K + 1 / (2 * K) := by
    intro π
    have h1 : (#(π.filter (· ∉ P)) : ℝ) ≤ n := by
      rw [hndef]; exact_mod_cast card_le_univ _
    simp only [hz]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hne', mul_one_div]
    gcongr
  have hzP : ∑ t ∈ P, z t = 1 := by
    simp only [hz]
    rw [sum_congr rfl fun t ht => ite_eq_left ht, sum_const, nsmul_eq_mul, ← hKdef]
    field_simp
  have hzle : ∀ π ∈ maximalPatterns S, ∑ t ∈ π, z t ≤ 1 := by
    intro π hπ
    by_cases hπP : π = P
    · rw [hπP, hzP]
    · have hlt : #(π.filter (· ∈ P)) < #P := by
        refine card_lt_card ⟨fun t ht => (mem_filter.1 ht).2, fun hsub => hπP ?_⟩
        exact (hanti P hP π hπ fun t ht => (mem_filter.1 (hsub ht)).1).symm
      have h1 : (#(π.filter (· ∈ P)) : ℝ) ≤ K - 1 := by
        rw [hKdef, le_sub_iff_add_le]; exact_mod_cast hlt
      calc ∑ t ∈ π, z t ≤ #(π.filter (· ∈ P)) / K + 1 / (2 * K) := hzsum π
        _ ≤ (K - 1) / K + 1 / K := by gcongr
        _ = 1 := by field_simp; ring
  -- raise a step `b` of `P'` outside `P`
  obtain ⟨b, hbP', hbP⟩ : ∃ b ∈ P', b ∉ P := by
    by_contra hcon
    push Not at hcon
    exact hne (hanti P' hP' P hP hcon).symm
  obtain ⟨R, ⟨hR, hbR⟩, hmin⟩ := Set.exists_min_image {π | π ∈ maximalPatterns S ∧ b ∈ π}
    (fun π => 1 - ∑ t ∈ π, z t) (Set.toFinite _) ⟨P', hP', hbP'⟩
  set v := 1 - ∑ t ∈ R, z t with hv
  have hv0 : 0 ≤ v := sub_nonneg.2 (hzle R hR)
  have hsum : ∀ π : Finset ι, ∑ t ∈ π, (z t + if t = b then v else 0) =
      ∑ t ∈ π, z t + if b ∈ π then v else 0 := fun π => by
    rw [sum_add_distrib, sum_ite_eq']
  refine ⟨fun t => z t + if t = b then v else 0, fun t => ?_, fun π hπ => ?_, P, hP, R, hR, ?_, ?_, ?_, ?_⟩
  · have := hz0 t
    dsimp only
    split_ifs <;> linarith
  · rw [hsum]
    split_ifs with hb
    · have : v ≤ 1 - ∑ t ∈ π, z t := hmin π ⟨hπ, hb⟩
      linarith
    · simpa using hzle π hπ
  · rintro rfl
    exact hbP hbR
  · -- a pattern that does not meet `P` has more slack than `P'`
    intro hPR
    have h1 : R.filter (· ∈ P) = ∅ :=
      filter_eq_empty_iff.2 fun t htR htP => disjoint_left.1 hPR htP htR
    have h2 := hzsum R
    rw [h1, card_empty, Nat.cast_zero, zero_div, zero_add] at h2
    have h3 : v ≤ 1 - ∑ t ∈ P', z t := hmin P' ⟨hP', hbP'⟩
    have h4 : z a ≤ ∑ t ∈ P', z t := single_le_sum (fun t _ => (hz0 t).le) haP'
    have h5 : z a = 1 / K := ite_eq_left haP
    linarith
  · rw [hsum, ite_eq_right hbP, hzP, add_zero]
  · rw [hsum, ite_eq_left hbR, hv]
    ring

/-- Let each step be in a pattern. If two different maximal patterns intersect, there are a positive diagonal `x` and pattern
weights `y` such that the patterns with a positive weight are tight and cover all steps, and the total weights of two steps `i`,
`j` of one pattern are different. -/
theorem exists_unbalanced_weights {S : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ S, t ∈ π)
    (h : ∃ π ∈ maximalPatterns S, ∃ π' ∈ maximalPatterns S, π ≠ π' ∧ ¬ Disjoint π π') :
    ∃ (x : ι → ℝ) (y : Finset ι → ℝ), (∀ t, 0 < x t) ∧ (∀ π ∈ maximalPatterns S, ∑ t ∈ π, x t ≤ 1) ∧
      (∀ π, 0 ≤ y π) ∧ (∀ π, y π ≠ 0 → π ∈ maximalPatterns S ∧ ∑ t ∈ π, x t = 1) ∧
      (∀ t, 0 < ∑ π ∈ univ.filter fun π : Finset ι => t ∈ π, y π) ∧
      ∃ π ∈ maximalPatterns S, ∃ i ∈ π, ∃ j ∈ π,
        ∑ π ∈ univ.filter (fun π : Finset ι => j ∈ π), y π < ∑ π ∈ univ.filter (fun π : Finset ι => i ∈ π), y π := by
  classical
  obtain ⟨x₀, hx0, hx1, P, hP, R, hR, hne, hdisj, hPt, hRt⟩ := exists_two_tight h
  have hcover' : ∀ t, ∃ π ∈ maximalPatterns S, t ∈ π := by
    intro t
    obtain ⟨π, hπ, ht⟩ := hcover t
    obtain ⟨π', hle, hmax⟩ := (Set.toFinite S).exists_le_maximal hπ
    exact ⟨π', hmax, hle ht⟩
  obtain ⟨x, hle, hx, htight⟩ := exists_tight_cover hcover' hx1
  have hstay : ∀ π ∈ maximalPatterns S, ∑ t ∈ π, x₀ t = 1 → ∑ t ∈ π, x t = 1 := fun π hπ h1 =>
    le_antisymm (hx π hπ) (h1 ▸ sum_le_sum fun t _ => hle t)
  obtain ⟨i, hiP, hiR⟩ := not_disjoint_iff.1 hdisj
  obtain ⟨j, hjP, hjR⟩ : ∃ j ∈ P, j ∉ R := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm hcon (hP.2 hR.prop hcon))
  -- the weight `1` on each tight pattern, and a large additional weight on `R`
  set l : ℝ := ((Fintype.card (Finset ι) : ℕ) : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  let y : Finset ι → ℝ := fun π =>
    if π ∈ maximalPatterns S ∧ ∑ t ∈ π, x t = 1 then (if π = R then 1 + l else 1) else 0
  have hy0 : ∀ π, 0 ≤ y π := fun π => by
    simp only [y]
    split_ifs <;> linarith
  have hy1 : ∀ π ∈ maximalPatterns S, ∑ t ∈ π, x t = 1 → 1 ≤ y π := fun π h1 h2 => by
    simp only [y, ite_eq_left (And.intro h1 h2)]
    split_ifs <;> linarith
  have hyR : y R = 1 + l := by
    simp only [y, ite_eq_left (And.intro hR (hstay R hR hRt)), ite_true]
  have hy2 : ∀ π, π ≠ R → y π ≤ 1 := fun π h1 => by
    simp only [y, ite_eq_right h1]
    split_ifs <;> linarith
  refine ⟨x, y, fun t => (hx0 t).trans_le (hle t), hx, hy0, fun π hπ => ?_, fun t => ?_,
    P, hP, i, hiP, j, hjP, ?_⟩
  · by_contra hcon
    exact hπ (ite_eq_right hcon)
  · obtain ⟨π, hπ, ht, h1⟩ := htight t
    calc (0 : ℝ) < y π := one_pos.trans_le (hy1 π hπ h1)
      _ ≤ _ := single_le_sum (fun π _ => hy0 π) (mem_filter.2 ⟨mem_univ π, ht⟩)
  · calc ∑ π ∈ univ.filter (fun π : Finset ι => j ∈ π), y π
        ≤ ∑ π ∈ univ.filter (fun π : Finset ι => j ∈ π), 1 := sum_le_sum fun π hπ =>
          hy2 π fun hπR => hjR (hπR ▸ (mem_filter.1 hπ).2)
      _ ≤ l := by
          rw [sum_const, nsmul_eq_mul, mul_one, hl]
          exact_mod_cast card_le_univ _
      _ < y R := by rw [hyR]; linarith
      _ ≤ _ := single_le_sum (fun π _ => hy0 π) (mem_filter.2 ⟨mem_univ R, hiR⟩)

/-! ### The workload -/

/-- A positive definite matrix is `Cᵀ C` for an invertible matrix `C`. -/
private theorem exists_gram_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ C : Matrix ι ι ℝ, IsUnit C.det ∧ Cᵀ * C = M := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix ι ι ℝ, M = Cᵀ * C := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.posSemidef.nonneg
    exact ⟨C, by simpa [star_eq_conjTranspose] using hC⟩
  refine ⟨C, isUnit_iff_ne_zero.2 fun h0 => hM.det_pos.ne' ?_, hC.symm⟩
  rw [hC, det_mul, h0, mul_zero]

private theorem posDef_gram {C : Matrix ι ι ℝ} (hC : IsUnit C.det) : (Cᵀ * C).PosDef := by
  simpa using PosDef.conjTranspose_mul_self C
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det C).2 hC))

/-- The squared loss is the squared sensitivity times the objective. -/
private theorem partLoss_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} (hC : IsUnit C.det) (S : Set (Finset ι)) :
    partLoss A C S E ^ 2 = partSens C S E ^ 2 * partObjective A (Cᵀ * C) := by
  have h0 : 0 ≤ ∑ i, ∑ j, (A * C⁻¹) i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [partLoss, mul_pow, Real.sq_sqrt h0, sum_sq_eq_partObjective A hC]

private theorem partLoss_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A C : Matrix ι ι ℝ) (S : Set (Finset ι)) : 0 ≤ partLoss A C S E :=
  mul_nonneg (partSens_nonneg _ _) (Real.sqrt_nonneg _)

/-- The diagonal matrix `d` with the additional entry `e` at the places `(i, j)` and `(j, i)`. -/
private def pairMatrix (d : ι → ℝ) (i j : ι) (e : ℝ) : Matrix ι ι ℝ :=
  diagonal d + (single i j e + single j i e)

omit [Fintype ι] in
private theorem pairMatrix_transpose (d : ι → ℝ) (i j : ι) (e : ℝ) :
    (pairMatrix d i j e)ᵀ = pairMatrix d i j e := by
  simp [pairMatrix, add_comm]

private theorem trace_pairMatrix_mul (d : ι → ℝ) (i j : ι) (e : ℝ) (X : Matrix ι ι ℝ) :
    (pairMatrix d i j e * X).trace = ∑ t, d t * X t t + e * (X j i + X i j) := by
  rw [pairMatrix, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, trace_single_mul,
    trace_single_mul]
  simp [trace, diagonal_mul, mul_add]

private theorem posDef_pairMatrix {d : ι → ℝ} (hd : ∀ t, 0 < d t) {i j : ι} (hij : i ≠ j) {e : ℝ}
    (he : e ^ 2 < d i * d j) : (pairMatrix d i j e).PosDef := by
  refine .of_dotProduct_mulVec_pos (by simpa [IsHermitian] using pairMatrix_transpose d i j e)
    fun x hx => ?_
  have h1 : star x ⬝ᵥ pairMatrix d i j e *ᵥ x = ∑ t, d t * x t ^ 2 + 2 * e * (x i * x j) := by
    have h2 : star x ⬝ᵥ pairMatrix d i j e *ᵥ x = (pairMatrix d i j e * vecMulVec x x).trace := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, star_trivial]
    rw [h2, trace_pairMatrix_mul]
    simp only [vecMulVec_apply]
    congr 1
    · exact sum_congr rfl fun t _ => by ring
    · ring
  rw [h1, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  have hrest : 0 ≤ ∑ t ∈ (univ.erase i).erase j, d t * x t ^ 2 :=
    sum_nonneg fun t _ => mul_nonneg (hd t).le (sq_nonneg _)
  have hi := hd i
  have hj := hd j
  -- `d i` times the form of the block is a sum of two squares
  have hsq : d i * (d i * x i ^ 2 + d j * x j ^ 2 + 2 * e * (x i * x j)) =
      (d i * x i + e * x j) ^ 2 + (d i * d j - e ^ 2) * x j ^ 2 := by ring
  have hdet : 0 < d i * d j - e ^ 2 := sub_pos.2 he
  by_cases hj0 : x j = 0
  · by_cases hi0 : x i = 0
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
      have hk0 : x k ≠ 0 := by simpa using hk
      have hkm : k ∈ (univ.erase i).erase j := by
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_univ k⟩⟩
        · rintro rfl; exact hk0 hj0
        · rintro rfl; exact hk0 hi0
      have h3 : d k * x k ^ 2 ≤ ∑ t ∈ (univ.erase i).erase j, d t * x t ^ 2 :=
        single_le_sum (f := fun t => d t * x t ^ 2)
          (fun t _ => mul_nonneg (hd t).le (sq_nonneg _)) hkm
      have h4 : 0 < d k * x k ^ 2 := mul_pos (hd k) (by positivity)
      simp only [hi0, hj0]
      linarith
    · have : 0 < d i * x i ^ 2 := by positivity
      simp only [hj0]
      linarith
  · have h5 : 0 < d i * (d i * x i ^ 2 + d j * x j ^ 2 + 2 * e * (x i * x j)) := by
      rw [hsq]
      have : 0 < (d i * d j - e ^ 2) * x j ^ 2 := by positivity
      positivity
    have h6 := pos_of_mul_pos_right h5 hi.le
    linarith

omit [Fintype ι] in
/-- The sum of the absolute values of a pattern block of `pairMatrix`. -/
private theorem sum_abs_pairMatrix_le {d : ι → ℝ} (hd : ∀ t, 0 < d t) {i j : ι} {e : ℝ}
    (he : 0 ≤ e) (π : Finset ι) :
    ∑ t ∈ π, ∑ τ ∈ π, |pairMatrix d i j e t τ| ≤ ∑ t ∈ π, d t + if j ∈ π then 2 * e else 0 := by
  have h1 : ∀ t τ, |pairMatrix d i j e t τ| = (if t = τ then d t else 0) +
      ((if i = t ∧ j = τ then e else 0) + if j = t ∧ i = τ then e else 0) := by
    intro t τ
    simp only [pairMatrix, Matrix.add_apply, diagonal_apply, single_apply]
    refine abs_of_nonneg ?_
    have := (hd t).le
    split_ifs <;> positivity
  simp only [h1, sum_add_distrib, ite_and, sum_ite_eq]
  by_cases hi : i ∈ π <;> by_cases hj : j ∈ π <;> simp [hi, hj, he]
  linarith

/-- **Overlap costs.** Let each step be in a pattern. If two different maximal patterns intersect, there is an invertible workload
for which one strategy is strictly better than each orthogonal strategy. The model space can have any positive dimension. -/
theorem exists_workload_orthogonal_worse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {S : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ S, t ∈ π)
    (h : ∃ π ∈ maximalPatterns S, ∃ π' ∈ maximalPatterns S, π ≠ π' ∧ ¬ Disjoint π π') :
    ∃ A C : Matrix ι ι ℝ, IsUnit A.det ∧ IsUnit C.det ∧
      ∀ C₀ : Matrix ι ι ℝ, IsUnit C₀.det → PatternOrthogonal S C₀ → partLoss A C S E < partLoss A C₀ S E := by
  obtain ⟨x, y, hx0, hx1, hy0, hy1, hg0, P, hP, i, hi, j, hj, hlt⟩ := exists_unbalanced_weights hcover h
  set g : ι → ℝ := fun t => ∑ π ∈ univ.filter (fun π : Finset ι => t ∈ π), y π with hg
  have hg0' : ∀ t, 0 < g t := hg0
  have hgij : g j < g i := hlt
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  -- the weighted sum of a vector is a sum over the patterns
  have hswap : ∀ w : ι → ℝ, ∑ t, g t * w t = ∑ π, y π * ∑ t ∈ π, w t := by
    intro w
    simp only [hg, sum_mul, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext t
    simp
  set Y := ∑ π, y π with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun π _ => hy0 π
  have hgx : ∑ t, g t * x t = Y := by
    rw [hswap]
    refine sum_congr rfl fun π _ => ?_
    by_cases hπ : y π = 0
    · rw [hπ, zero_mul]
    · rw [(hy1 π hπ).2, mul_one]
  -- the number `c` between `g j` and the geometric mean of `g i` and `g j`
  obtain ⟨c, hc1, hc2⟩ : ∃ c, g j < c ∧ c ^ 2 < g i * g j := by
    have h1 : g j < √(g i * g j) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [hg0' j])
    obtain ⟨c, h2, h3⟩ := exists_between h1
    refine ⟨c, h2, ?_⟩
    have := (Real.lt_sqrt ((hg0' j).le.trans h2.le)).1 h3
    exact this
  -- a small number `θ`
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ 2 * θ < x j ∧ θ ^ 2 < x i * (x j - 2 * θ) := by
    have hi0 := hx0 i
    have hj0 := hx0 j
    refine ⟨x i * x j / (2 * (x i + x j)), by positivity, ?_, ?_⟩
    · rw [← sub_pos]
      have : x j - 2 * (x i * x j / (2 * (x i + x j))) = x j ^ 2 / (x i + x j) := by
        field_simp; ring
      rw [this]; positivity
    · rw [← sub_pos]
      have : x i * (x j - 2 * (x i * x j / (2 * (x i + x j)))) -
          (x i * x j / (2 * (x i + x j))) ^ 2 =
          x i * x j ^ 2 * (3 * x i + 4 * x j) / (4 * (x i + x j) ^ 2) := by
        field_simp; ring
      rw [this]; positivity
  -- the Gram matrix `M` of the good strategy and the dual matrix `N`
  let d : ι → ℝ := fun t => x t - if t = j then 2 * θ else 0
  have hd0 : ∀ t, 0 < d t := fun t => by
    simp only [d]
    split_ifs with ht
    · rw [ht]; linarith
    · simpa using hx0 t
  have hdi : d i = x i := by simp [d, hij]
  have hdj : d j = x j - 2 * θ := by simp [d]
  have hM : (pairMatrix d i j θ).PosDef := posDef_pairMatrix hd0 hij (by rw [hdi, hdj]; exact hθ2)
  have hN : (pairMatrix g i j c).PosDef := posDef_pairMatrix hg0' hij hc2
  set M := pairMatrix d i j θ with hMdef
  set N := pairMatrix g i j c with hNdef
  obtain ⟨R, hR, hRN⟩ := exists_gram_eq hN
  obtain ⟨C, hC, hCM⟩ := exists_gram_eq hM
  have hMs : Mᵀ = M := pairMatrix_transpose _ _ _ _
  have hMu : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM.isUnit
  -- the workload is `A = R M`; the value `p` is larger than `Y`
  set p := (N * M).trace with hp
  have hpY : p = Y + 2 * θ * (c - g j) := by
    have h1 : M j i = θ := by
      simp [hMdef, pairMatrix, hij, hij.symm]
    have h2 : M i j = θ := by
      simp [hMdef, pairMatrix, hij, hij.symm]
    have h3 : ∀ t, M t t = d t := fun t => by
      have h4 : ¬(i = t ∧ j = t) := fun h => hij (h.1.trans h.2.symm)
      have h5 : ¬(j = t ∧ i = t) := fun h => hij (h.2.trans h.1.symm)
      simp [hMdef, pairMatrix, h4, h5]
    rw [hp, hNdef, trace_pairMatrix_mul, h1, h2]
    simp only [h3, d, mul_sub, sum_sub_distrib, hgx, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have hYp : Y < p := by
    have := mul_pos hθ (sub_pos.2 hc1)
    rw [hpY]; linarith
  have htr : (R * M * Rᵀ).trace = p := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hRN]
  have hobj : partObjective (R * M) M = p := by
    rw [partObjective, transpose_mul, hMs, Matrix.mul_assoc R, mul_nonsing_inv M hMu, Matrix.mul_one,
      ← Matrix.mul_assoc, htr]
  have hdiag : ∀ π ∈ S, ∑ t ∈ π, x t ≤ 1 := by
    intro π hπ
    obtain ⟨π', hle, hmax⟩ := (Set.toFinite S).exists_le_maximal hπ
    exact (sum_le_sum_of_subset_of_nonneg hle fun t _ _ => (hx0 t).le).trans (hx1 π' hmax)
  refine ⟨R * M, C, by rw [det_mul]; exact hR.mul hMu, hC, fun C₀ hC₀ horth => ?_⟩
  -- the good strategy
  have hgood : partLoss (R * M) C S E ^ 2 ≤ p := by
    have h1 : partSens C S E ^ 2 ≤ 1 := by
      refine partSens_sq_le_of_abs C zero_le_one fun π hπ => ?_
      rw [hCM]
      refine (sum_abs_pairMatrix_le hd0 hθ.le π).trans (le_trans (le_of_eq ?_) (hdiag π hπ))
      simp only [d, sum_sub_distrib, sum_ite_eq']
      ring
    rw [partLoss_sq _ hC, hCM, hobj]
    exact mul_le_of_le_one_left (hY0.trans hYp.le) h1
  -- each orthogonal strategy
  have hbad : p ^ 2 ≤ Y * partLoss (R * M) C₀ S E ^ 2 := by
    have h1 := trace_sq_le_partObjective_mul (R * M) R (posDef_gram hC₀)
    have h2 : (N * (C₀ᵀ * C₀)).trace ≤ Y * partSens C₀ S E ^ 2 := by
      rw [hNdef, trace_pairMatrix_mul, horth P hP.prop j hj i hi hij.symm,
        horth P hP.prop i hi j hj hij, add_zero, mul_zero, add_zero, hswap, hY, sum_mul]
      refine sum_le_sum fun π _ => ?_
      by_cases hπ : y π = 0
      · rw [hπ, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (sum_diag_le_partSens_sq C₀ (hy1 π hπ).1.prop) (hy0 π)
    rw [htr, hRN] at h1
    have h3 : 0 ≤ partObjective (R * M) (C₀ᵀ * C₀) := by
      simpa [partObjective] using
        ((posDef_gram hC₀).inv.posSemidef.mul_mul_conjTranspose_same (R * M)).trace_nonneg
    rw [partLoss_sq _ hC₀]
    calc p ^ 2 ≤ _ := h1
      _ ≤ partObjective (R * M) (C₀ᵀ * C₀) * (Y * partSens C₀ S E ^ 2) :=
        mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  by_contra hcon
  have h1 : partLoss (R * M) C₀ S E ^ 2 ≤ p :=
    (pow_le_pow_left₀ (partLoss_nonneg _ _ _) (not_lt.1 hcon) 2).trans hgood
  have h2 : p ^ 2 ≤ Y * p := hbad.trans (mul_le_mul_of_nonneg_left h1 hY0)
  have hp0 : 0 < p := hY0.trans_lt hYp
  nlinarith

/-- Let each step be in a pattern, and let no pattern have more steps than the dimension of `E`. If different maximal patterns are
disjoint, orthogonality loses nothing for each invertible workload. -/
theorem orthogonal_lossless_of_disjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ S, t ∈ π) (hE : ∀ π ∈ S, (#π : Cardinal) ≤ Module.rank ℝ E)
    (h : ∀ π ∈ maximalPatterns S, ∀ π' ∈ maximalPatterns S, π ≠ π' → Disjoint π π') {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) : OrthogonalLossless S E A := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact fun C hC => ⟨C, hC, fun π _ t => isEmptyElim t, le_rfl⟩
  have hcover' : ∀ t, ∃ π ∈ maximalPatterns S, t ∈ π := by
    intro t
    obtain ⟨π, hπ, ht⟩ := hcover t
    obtain ⟨π', hle, hmax⟩ := (Set.toFinite S).exists_le_maximal hπ
    exact ⟨π', hmax, hle ht⟩
  -- the maximal patterns are the classes of the map `c`
  choose c hcS hct using hcover'
  have huniq : ∀ π ∈ maximalPatterns S, ∀ t ∈ π, c t = π := fun π hπ t ht => by
    by_contra hne
    exact disjoint_left.1 (h _ (hcS t) π hπ hne) (hct t) ht
  have hclass : ∀ s, (univ.filter fun t => c t = c s) = c s := by
    intro s
    ext t
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 => h1 ▸ hct t, fun h1 => huniq _ (hcS s) t h1⟩
  have hS : classSchema c = maximalPatterns S := by
    ext π
    constructor
    · rintro ⟨s, rfl⟩
      rw [hclass]
      exact hcS s
    · intro hπ
      obtain ⟨s, hs⟩ : π.Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        let t := Classical.arbitrary ι
        have h1 : c t ⊆ π := hπ.2 (hcS t).prop (by simp [hempty])
        exact notMem_empty t (hempty ▸ h1 (hct t))
      exact ⟨s, by rw [hclass, huniq π hπ s hs]⟩
  have hrank : ∀ s, (#(univ.filter fun t => c t = c s) : Cardinal) ≤ Module.rank ℝ E := fun s => by
    rw [hclass]
    exact hE _ (hcS s).prop
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    let t := Classical.arbitrary ι
    exact lt_of_lt_of_le (Nat.cast_pos.2 (card_pos.2 ⟨t, hct t⟩)) (hE _ (hcS t).prop)
  have hloss : ∀ C : Matrix ι ι ℝ, partLoss A C S E = partLoss A C (classSchema c) E := fun C => by
    rw [partLoss, partLoss, hS, partSens_maximalPatterns]
  -- the solution of Problem 4.6 for the classes
  obtain ⟨M, hM⟩ := exists_isOptimalEq hA (S := classSchema c)
    (fun t => ⟨_, ⟨t, rfl⟩, by simp⟩) (exists_eqFeasible_classSchema c)
  obtain ⟨C₀, hC₀, rfl⟩ := exists_gram_eq hM.1.posDef
  intro C hC
  refine ⟨C₀, hC₀, fun π hπ t ht τ hτ hne => ?_, ?_⟩
  · obtain ⟨π', hle, hmax⟩ := (Set.toFinite S).exists_le_maximal hπ
    exact hM.1.orth π' (hS ▸ hmax) t (hle ht) τ (hle hτ) hne
  · have h1 := partObjective_le_partLoss_sq hA hrank hM hC
    rw [← partLoss_sq_eq (E := E) (A := A) hM.1] at h1
    rw [hloss, hloss]
    exact (sq_le_sq₀ (partLoss_nonneg _ _ _) (partLoss_nonneg _ _ _)).1 h1

/-- **Classification of the schemas for which orthogonality loses nothing for each invertible workload.** Each step is in a
pattern, and the model space has at least as many dimensions as the largest pattern has steps. -/
theorem orthogonal_lossless_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {S : Set (Finset ι)} (hcover : ∀ t, ∃ π ∈ S, t ∈ π) (hE : ∀ π ∈ S, (#π : Cardinal) ≤ Module.rank ℝ E) :
    (∀ A : Matrix ι ι ℝ, IsUnit A.det → OrthogonalLossless S E A) ↔
      ∀ π ∈ maximalPatterns S, ∀ π' ∈ maximalPatterns S, π ≠ π' → Disjoint π π' := by
  refine ⟨fun hall => ?_, fun h A hA => orthogonal_lossless_of_disjoint hcover hE h hA⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨A, C, hA, hC, hworse⟩ := exists_workload_orthogonal_worse (E := E) hcover hcon
  obtain ⟨C₀, hC₀, horth, hle⟩ := hall A hA C hC
  exact absurd hle (not_le.2 (hworse C₀ hC₀ horth))

end DPLean
