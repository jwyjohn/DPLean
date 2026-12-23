import Mathlib

/-!
# A weighted form of Newton's inequality

Let `T` be the number of indices. For weights `w i ≥ 0` and numbers `x i ≥ 0`, let `D_j = delMean w x j` be the weighted sum over `i`
of the mean of the products `∏_{l ∈ S} x l` over the sets `S` with `j` elements that do not contain `i`. The weights need not have the
sum one. The numbers `D_j` are log-concave in `j` (`weighted_newton`). For equal weights this is Newton's inequality. The weighted form is
classical (it is the Alexandrov inequality for mixed discriminants of diagonal matrices; it also follows from real-rooted polynomials).

The consequence for the comparison of samplers is `sum_delMean_le`. It has the assumption `D_k ≤ D_0`.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum over the deleted index `i` of the elementary symmetric mean of degree `j`, with the weight `w i`. The weights need not have
the sum one. If `j` is at least the number of indices, the value is zero. -/
noncomputable def delMean (w x : ι → ℝ) (j : ℕ) : ℝ :=
  (∑ i, w i * ∑ S ∈ (univ.erase i).powersetCard j, ∏ l ∈ S, x l) / ((Fintype.card ι - 1).choose j)

/-- At the degree zero the value is the sum of the weights. -/
theorem delMean_zero (w x : ι → ℝ) : delMean w x 0 = ∑ i, w i := by
  simp [delMean]

/-! ### Newton's inequality for nonnegative numbers -/

section Newton

variable {κ : Type*}

/-- The elementary symmetric sum of degree `j` over the index set `s`. -/
private noncomputable def esum (y : κ → ℝ) (s : Finset κ) (j : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard j, ∏ l ∈ S, y l

private lemma esum_zero (y : κ → ℝ) (s : Finset κ) : esum y s 0 = 1 := by
  simp [esum]

private lemma esum_nonneg {y : κ → ℝ} (hy : ∀ l, 0 ≤ y l) (s : Finset κ) (j : ℕ) :
    0 ≤ esum y s j :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hy l

private lemma esum_of_card_lt (y : κ → ℝ) {s : Finset κ} {j : ℕ} (h : s.card < j) :
    esum y s j = 0 := by
  simp [esum, powersetCard_eq_empty.2 h]

private lemma esum_insert [DecidableEq κ] (y : κ → ℝ) {a : κ} {s : Finset κ} (ha : a ∉ s) (j : ℕ) :
    esum y (insert a s) (j + 1) = esum y s (j + 1) + y a * esum y s j := by
  unfold esum
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [prod_insert fun h => ha ((mem_powersetCard.1 hS).1 h)]
  · intro S hS S' hS' h
    have h1 : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
    have h2 : a ∉ S' := fun h => ha ((mem_powersetCard.1 hS').1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨S', -, rfl⟩ := mem_image.1 hS'
    exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self a S'))

/-- The elementary symmetric mean. -/
private noncomputable def emean (y : κ → ℝ) (s : Finset κ) (j : ℕ) : ℝ :=
  esum y s j / (s.card.choose j)

private lemma emean_nonneg {y : κ → ℝ} (hy : ∀ l, 0 ≤ y l) (s : Finset κ) (j : ℕ) :
    0 ≤ emean y s j :=
  div_nonneg (esum_nonneg hy s j) (Nat.cast_nonneg _)

private lemma emean_zero (y : κ → ℝ) (s : Finset κ) : emean y s 0 = 1 := by
  simp [emean, esum_zero]

private lemma emean_mul_choose (y : κ → ℝ) (s : Finset κ) (j : ℕ) :
    esum y s j = emean y s j * (s.card.choose j) := by
  unfold emean
  rcases lt_or_ge s.card j with h | h
  · simp [esum_of_card_lt y h]
  · have : ((s.card.choose j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    field_simp

private lemma emean_insert [DecidableEq κ] (y : κ → ℝ) {a : κ} {s : Finset κ} (ha : a ∉ s) (j : ℕ) :
    ((s.card : ℝ) + 1) * emean y (insert a s) (j + 1)
      = ((s.card : ℝ) - j) * emean y s (j + 1) + (j + 1) * y a * emean y s j := by
  rcases lt_or_ge s.card j with h | h
  · have h1 : (insert a s).card < j + 1 := by rw [card_insert_of_notMem ha]; omega
    simp [emean, esum_of_card_lt y h1, esum_of_card_lt y h, esum_of_card_lt y (h.trans j.lt_succ_self)]
  have hc : (0 : ℝ) < s.card.choose j := by exact_mod_cast Nat.choose_pos h
  have hc' : (0 : ℝ) < (s.card + 1).choose (j + 1) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ s.card + 1)
  -- the two rules for the binomial coefficients
  have e1 : ((s.card : ℝ) + 1) * s.card.choose j = (s.card + 1).choose (j + 1) * (j + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq s.card j
  have e2 : (s.card.choose (j + 1) : ℝ) * (j + 1) = s.card.choose j * ((s.card : ℝ) - j) := by
    have := Nat.choose_succ_right_eq s.card j
    rw [← Nat.cast_sub h]
    exact_mod_cast this
  have h3 := emean_mul_choose y (insert a s) (j + 1)
  rw [esum_insert y ha, emean_mul_choose y s, emean_mul_choose y s, card_insert_of_notMem ha] at h3
  have hj : (0 : ℝ) < j + 1 := by positivity
  apply mul_left_cancel₀ hc.ne'
  calc _ = (((s.card : ℝ) + 1) * s.card.choose j) * emean y (insert a s) (j + 1) := by ring
    _ = (j + 1) * (emean y (insert a s) (j + 1) * (s.card + 1).choose (j + 1)) := by rw [e1]; ring
    _ = emean y s (j + 1) * ((s.card.choose (j + 1) : ℝ) * (j + 1))
          + (j + 1) * y a * emean y s j * s.card.choose j := by rw [← h3]; ring
    _ = _ := by rw [e2]; ring

private lemma emean_eq_zero_succ {y : κ → ℝ} (hy : ∀ l, 0 ≤ y l) (s : Finset κ) (j : ℕ)
    (h : emean y s j = 0) : emean y s (j + 1) = 0 := by
  classical
  have h0 : esum y s j = 0 := by rw [emean_mul_choose, h, zero_mul]
  have h1 := (sum_eq_zero_iff_of_nonneg fun S _ => prod_nonneg fun l _ => hy l).1 h0
  have : esum y s (j + 1) = 0 := by
    refine sum_eq_zero fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    obtain ⟨a, haS⟩ : S.Nonempty := card_pos.1 (by omega)
    rw [← mul_prod_erase S y haS, h1 (S.erase a) (mem_powersetCard.2
      ⟨(erase_subset a S).trans hS1, by rw [card_erase_of_mem haS]; omega⟩), mul_zero]
  rw [emean, this, zero_div]

/-- Newton's inequality for nonnegative numbers, by induction on the number of variables. -/
private lemma newton [DecidableEq κ] {y : κ → ℝ} (hy : ∀ l, 0 ≤ y l) (s : Finset κ) :
    ∀ j, emean y s j * emean y s (j + 2) ≤ emean y s (j + 1) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    intro j
    have : emean y ∅ (j + 2) = 0 := by simp [emean]
    rw [this, mul_zero]; positivity
  | insert a s ha ih =>
    intro j
    set N : ℝ := (s.card : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hya := hy a
    rcases lt_or_ge (s.card) (j + 1) with hlt | hge
    · have h1 : (insert a s).card < j + 2 := by rw [card_insert_of_notMem ha]; omega
      have : emean y (insert a s) (j + 2) = 0 := by simp [emean, esum_of_card_lt y h1]
      rw [this, mul_zero]; positivity
    have hge' : (j : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hge
    have r2 := emean_insert y ha (j + 1)
    have r1 := emean_insert y ha j
    rw [← hN] at r1 r2
    push_cast at r2
    have hNN : 0 < (N + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hNN
    rcases j with _ | i
    · -- the first window
      have i0 := ih 0
      simp only [zero_add, emean_zero, one_mul, Nat.cast_zero, sub_zero, mul_one] at *
      have e : (N + 1) ^ 2 * emean y (insert a s) 1 ^ 2 - (N + 1) ^ 2 * emean y (insert a s) 2
          = (emean y s 1 - y a) ^ 2 + (N + 1) * (N - 1) * (emean y s 1 ^ 2 - emean y s 2) := by
        have : (N + 1) ^ 2 * emean y (insert a s) 1 ^ 2 = (N * emean y s 1 + y a) ^ 2 := by
          rw [← r1]; ring
        have h2 : (N + 1) ^ 2 * emean y (insert a s) 2
          = (N + 1) * ((N - 1) * emean y s 2 + 2 * y a * emean y s 1) := by
          linear_combination (N + 1) * r2
        rw [this, h2]; ring
      have : 0 ≤ (N + 1) * (N - 1) * (emean y s 1 ^ 2 - emean y s 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith [sq_nonneg (emean y s 1 - y a)]
    · have r0 := emean_insert y ha i
      rw [← hN] at r0
      push_cast at *
      have i0 := ih i
      have i1 := ih (i + 1)
      have p0 := emean_nonneg hy s i
      have p1 := emean_nonneg hy s (i + 1)
      have p2 := emean_nonneg hy s (i + 2)
      have p3 := emean_nonneg hy s (i + 3)
      have z1 := emean_eq_zero_succ hy s (i + 1)
      have z2 := emean_eq_zero_succ hy s (i + 2)
      simp only [add_assoc, Nat.reduceAdd] at *
      set a0 := emean y s i
      set a1 := emean y s (i + 1)
      set a2 := emean y s (i + 2)
      set a3 := emean y s (i + 3)
      -- the outer product is at most the inner product
      have i2 : a0 * a3 ≤ a1 * a2 := by
        rcases p2.eq_or_lt with h | h
        · rw [z2 h.symm, ← h]; simp
        rcases p1.eq_or_lt with h' | h'
        · exact absurd (z1 h'.symm) h.ne'
        have : (a1 * a2) * (a0 * a3) ≤ (a1 * a2) * (a1 * a2) := by
          nlinarith [mul_le_mul i0 i1 (mul_nonneg p1 p3) (sq_nonneg a1)]
        exact le_of_mul_le_mul_left this (mul_pos h' h)
      set K : ℝ := (i : ℝ)
      have hK : 0 ≤ K := Nat.cast_nonneg _
      have e : (N + 1) ^ 2 * emean y (insert a s) (i + 2) ^ 2
          - (N + 1) ^ 2 * (emean y (insert a s) (i + 1) * emean y (insert a s) (i + 3))
          = (a2 - a1 * y a) ^ 2 + (N - K) * (N - K - 2) * (a2 ^ 2 - a1 * a3)
            + (K + 1) * (K + 3) * y a ^ 2 * (a1 ^ 2 - a0 * a2)
            + (K + 1) * (N - K - 2) * y a * (a1 * a2 - a0 * a3) := by
        have h1 : (N + 1) ^ 2 * emean y (insert a s) (i + 2) ^ 2
            = ((N + 1) * emean y (insert a s) (i + 2)) ^ 2 := by ring
        have h2 : (N + 1) ^ 2 * (emean y (insert a s) (i + 1) * emean y (insert a s) (i + 3))
            = ((N + 1) * emean y (insert a s) (i + 1)) * ((N + 1) * emean y (insert a s) (i + 3)) := by
          ring
        rw [h1, h2, r0, r1, r2]; ring
      have t1 : 0 ≤ (N - K) * (N - K - 2) * (a2 ^ 2 - a1 * a3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have t2 : 0 ≤ (K + 1) * (K + 3) * y a ^ 2 * (a1 ^ 2 - a0 * a2) :=
        mul_nonneg (by positivity) (by linarith)
      have t3 : 0 ≤ (K + 1) * (N - K - 2) * y a * (a1 * a2 - a0 * a3) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hya) (by linarith)
      nlinarith [sq_nonneg (a2 - a1 * y a)]

end Newton

/-! ### The reduction to equal weights

For weights with the sum `W > 0`, the polynomial `∑ i, w i * ∏_{l ≠ i} (1 + t x l)` is `W * det (1 + t B)`, where `B` is the
compression of the diagonal matrix of `x` to the orthogonal complement of the unit vector `√(w i / W)`. The matrix `B` is positive
semidefinite. Its eigenvalues `y l ≥ 0` give `delMean w x j = W * emean y univ j`. -/

open Matrix in
/-- For a positive semidefinite matrix, `det (1 + t B)` is a product of linear factors. -/
private lemma det_one_add_smul {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosSemidef) :
    ∃ y : Fin m → ℝ, (∀ l, 0 ≤ y l) ∧ ∀ t : ℝ, (1 + t • B).det = ∏ l, (1 + t * y l) := by
  refine ⟨hB.1.eigenvalues, hB.eigenvalues_nonneg, fun t => ?_⟩
  set U : Matrix (Fin m) (Fin m) ℝ := (hB.1.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h2 : B = U * diagonal hB.1.eigenvalues * star U := by
    have := hB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have h3 : 1 + t • B = U * diagonal (fun l => 1 + t * hB.1.eigenvalues l) * star U := by
    have : diagonal (fun l => 1 + t * hB.1.eigenvalues l)
        = (1 : Matrix (Fin m) (Fin m) ℝ) + t • diagonal hB.1.eigenvalues := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [this, mul_add, add_mul, mul_one, h1]
    conv_lhs => rw [h2]
    simp
  rw [h3, det_mul, det_mul, mul_right_comm, ← det_mul, h1, det_one, one_mul, det_diagonal]

open Matrix in
/-- The weighted sum of the products with one deleted factor is a product of linear factors
(the characteristic polynomial of a compression of a diagonal matrix). -/
private lemma exists_factors {m : ℕ} {w x : Fin (m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hW : 0 < ∑ i, w i) :
    ∃ y : Fin m → ℝ, (∀ l, 0 ≤ y l) ∧
      ∀ t : ℝ, ∑ i, w i * ∏ l ∈ univ.erase i, (1 + t * x l) = (∑ i, w i) * ∏ l, (1 + t * y l) := by
  set W := ∑ i, w i with hWdef
  -- a unit vector with the squares `w i / W`, and an orthonormal basis that starts with it
  let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i => √(w i / W)
  have hu2 : ∀ i, u i * u i = w i / W := fun i => Real.mul_self_sqrt (div_nonneg (hw i) hW.le)
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    calc ∑ i, ‖u i‖ ^ 2 = ∑ i, w i / W := by
          refine sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs, sq, hu2]
      _ = 1 := by rw [← sum_div, div_self hW.ne']
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (m + 1))) (ι := Fin (m + 1)) (by simp)
    (v := fun _ => u) (s := {0}) (by
      constructor
      · intro i; simpa using hu
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  have hb0 : b 0 = u := hb 0 rfl
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i k => b k i
  have hUU : Uᵀ * U = 1 := by
    ext k k'
    have := b.inner_eq_ite k k'
    rw [PiLp.inner_apply] at this
    simp only [mul_apply, transpose_apply, U, of_apply, one_apply]
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hdet : U.det * U.det = 1 := by
    have := congrArg det hUU
    rwa [det_mul, det_transpose, det_one] at this
  have hadj : adjugate U = U.det • Uᵀ := by
    have h : adjugate U * U = (U.det • Uᵀ) * U := by rw [adjugate_mul, smul_mul_assoc, hUU]
    have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
    calc adjugate U = adjugate U * (U * Uᵀ) := by rw [hU', mul_one]
      _ = _ := by rw [← mul_assoc, h, mul_assoc, hU', mul_one]
  have hadj' : adjugate Uᵀ = U.det • U := by
    rw [← adjugate_transpose, hadj, transpose_smul, transpose_transpose]
  -- the compression
  have hB : ((Uᵀ * diagonal x * U).submatrix Fin.succ Fin.succ).PosSemidef := by
    refine PosSemidef.submatrix ?_ _
    have := (PosSemidef.diagonal (n := Fin (m + 1)) (d := x) hx).conjTranspose_mul_mul_same U
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  obtain ⟨y, hy, hyt⟩ := det_one_add_smul hB
  refine ⟨y, hy, fun t => ?_⟩
  have e1 : (1 : Matrix (Fin m) (Fin m) ℝ) + t • (Uᵀ * diagonal x * U).submatrix Fin.succ Fin.succ
      = (Uᵀ * diagonal (fun l => 1 + t * x l) * U).submatrix
          (Fin.succAbove 0) (Fin.succAbove 0) := by
    have : diagonal (fun l => 1 + t * x l)
        = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • diagonal x := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [this, mul_add, add_mul, mul_one, hUU]
    ext i j
    simp [one_apply]
  have e2 := adjugate_fin_succ_eq_det_submatrix (Uᵀ * diagonal (fun l => 1 + t * x l) * U) 0 0
  rw [← e1, hyt t, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_diagonal, hadj, hadj'] at e2
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at e2
  rw [← e2]
  have e3 : (U.det • Uᵀ * ((diagonal fun i => ∏ l ∈ univ.erase i, (1 + t * x l)) * (U.det • U)))
      = Uᵀ * (diagonal fun i => ∏ l ∈ univ.erase i, (1 + t * x l)) * U := by
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, hdet, one_smul, mul_assoc]
  rw [e3, mul_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  have e4 : U i 0 = u i := by simp only [U, of_apply, hb0]
  rw [e4, mul_right_comm, hu2]
  field_simp

open Polynomial in
private lemma coeff_prod_one_add {κ : Type*} (y : κ → ℝ) (s : Finset κ) (j : ℕ) :
    (∏ l ∈ s, (1 + X * C (y l))).coeff j = esum y s j := by
  classical
  rw [prod_one_add, finsetSum_coeff, esum, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_mul_C, coeff_X_pow]
  by_cases h : S.card = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The numbers `delMean w x j` are multiples of the elementary symmetric means of nonnegative numbers. -/
private lemma delMean_eq_emean {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hW : 0 < ∑ i, w i) :
    ∃ y : Fin (Fintype.card ι - 1) → ℝ, (∀ l, 0 ≤ y l) ∧
      ∀ j, delMean w x j = (∑ i, w i) * emean y univ j := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hW
  have hcard : Fintype.card ι = (Fintype.card ι - 1) + 1 := by
    have := Fintype.card_pos (α := ι); omega
  let e : Fin (Fintype.card ι - 1 + 1) ≃ ι := (finCongr hcard.symm).trans (Fintype.equivFin ι).symm
  have hWe : ∑ i, w (e i) = ∑ i, w i := Equiv.sum_comp e w
  obtain ⟨y, hy, h⟩ := exists_factors (w := fun i => w (e i)) (x := fun i => x (e i))
    (fun i => hw _) (fun i => hx _) (by rw [hWe]; exact hW)
  refine ⟨y, hy, fun j => ?_⟩
  rw [hWe] at h
  -- the identity of the polynomials
  have hp : ∑ i, Polynomial.C (w i) * ∏ l ∈ univ.erase i, (1 + Polynomial.X * Polynomial.C (x l))
      = Polynomial.C (∑ i, w i) * ∏ l, (1 + Polynomial.X * Polynomial.C (y l)) := by
    refine Polynomial.funext fun t => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    rw [← h t, ← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    refine (prod_equiv e (fun l => ?_) fun l _ => rfl).symm
    simp
  have hc := congrArg (fun p => Polynomial.coeff p j) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_prod_one_add] at hc
  have : delMean w x j = (∑ i, w i * esum x (univ.erase i) j) / ((Fintype.card ι - 1).choose j) := rfl
  rw [this, hc, emean, card_univ, Fintype.card_fin, mul_div_assoc]

/-- **Weighted Newton inequality.** Let `T` be the number of indices. The important case is `j + 2 ≤ T - 1`. For a larger `j` the left side
is zero. -/
theorem weighted_newton {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) {j : ℕ} :
    delMean w x j * delMean w x (j + 2) ≤ delMean w x (j + 1) ^ 2 := by
  rcases (sum_nonneg fun i (_ : i ∈ univ) => hw i).eq_or_lt with h | hW
  · -- all weights are zero
    have h0 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ univ) => hw i).1 h.symm
    have : ∀ j, delMean w x j = 0 := fun j => by
      rw [delMean, sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul], zero_div]
    simp [this]
  · obtain ⟨y, hy, h⟩ := delMean_eq_emean hw hx hW
    rw [h, h, h]
    nlinarith [mul_le_mul_of_nonneg_left (newton hy univ j) (sq_nonneg (∑ i, w i))]

private lemma delMean_pos {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {j : ℕ} (hj : j < Fintype.card ι) :
    0 < delMean w x j := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine div_pos (sum_pos (fun i _ => mul_pos (hw i) (sum_pos (fun S _ => prod_pos fun l _ => hx l) ?_)) univ_nonempty)
    (by exact_mod_cast Nat.choose_pos (by omega))
  rw [powersetCard_nonempty, card_erase_of_mem (mem_univ i), card_univ]
  omega

/-- If one step does not increase the value, then no later step increases it (for degrees less than the number of indices). -/
private lemma delMean_step {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < Fintype.card ι) (h : delMean w x (a + 1) ≤ delMean w x a) :
    delMean w x (b + 1) ≤ delMean w x b := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have h1 := ih (by omega)
    have h2 := weighted_newton (fun i => (hw i).le) (fun i => (hx i).le) (j := n)
    have p0 := delMean_pos hw hx (j := n) (by omega)
    have p1 := delMean_pos hw hx (j := n + 1) (by omega)
    refine le_of_mul_le_mul_left ?_ p0
    calc _ ≤ delMean w x (n + 1) ^ 2 := h2
      _ = delMean w x (n + 1) * delMean w x (n + 1) := sq _
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 p1.le

/-- Let `D_j = delMean w x j`, and let `T` be the number of indices. If `D_k ≤ D_0`, then `D_j ≥ D_k` for `j < k`, and `D_j ≤ D_k` for
`k ≤ j < T`. -/
theorem delMean_crossing {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι)
    (h : delMean w x k ≤ delMean w x 0) :
    (∀ j < k, delMean w x k ≤ delMean w x j) ∧ ∀ j, k ≤ j → j < Fintype.card ι → delMean w x j ≤ delMean w x k := by
  -- a descent at `a` gives an antitone sequence after `a`
  have anti : ∀ a, delMean w x (a + 1) ≤ delMean w x a → ∀ b, a ≤ b → ∀ c, b ≤ c → c < Fintype.card ι →
      delMean w x c ≤ delMean w x b := by
    intro a ha b hab c hbc
    induction c, hbc using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hn ih => exact fun hc => (delMean_step hw hx (hab.trans hn) hc ha).trans (ih (by omega))
  -- without a descent before `j`, the sequence ascends up to `j`
  have mono : ∀ j, (∀ a < j, delMean w x a < delMean w x (a + 1)) → delMean w x 0 ≤ delMean w x j ∧
      (1 ≤ j → delMean w x 0 < delMean w x j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨le_rfl, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hj
      have := (ih fun a ha => hj a (by omega)).1.trans_lt (hj n (by omega))
      exact ⟨this.le, fun _ => this⟩
  constructor
  · intro j hj
    by_cases hd : ∃ a < j, delMean w x (a + 1) ≤ delMean w x a
    · obtain ⟨a, haj, ha⟩ := hd
      exact anti a ha j haj.le k hj.le hk
    · push Not at hd
      exact h.trans (mono j hd).1
  · intro j hkj hj
    by_cases hd : ∃ a < k, delMean w x (a + 1) ≤ delMean w x a
    · obtain ⟨a, hak, ha⟩ := hd
      exact anti a ha k hak.le j hkj hj
    · push Not at hd
      exact absurd h (not_le.2 ((mono k hd).2 hk1))

/-- Let `D_j = delMean w x j`, and let `T` be the number of indices. Assume `D_k ≤ D_0`. For a binomial variable `B ~ Bin(T, k / T)`, the
expectation of `∑_{j < B} D_j` is at most `∑_{j < k} D_j`. -/
theorem sum_delMean_le {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι)
    (h : delMean w x k ≤ delMean w x 0) {q : ℝ} (hq : q = (k : ℝ) / Fintype.card ι) :
    ∑ n ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose n * q ^ n * (1 - q) ^ (Fintype.card ι - n)) * ∑ j ∈ range n, delMean w x j
      ≤ ∑ j ∈ range k, delMean w x j := by
  obtain ⟨hlo, hhi⟩ := delMean_crossing hw hx hk1 hk h
  set T := Fintype.card ι with hT
  set D := delMean w x with hD
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hT0]; exact_mod_cast hk.le
  have hTq : (T : ℝ) * q = k := by rw [hq]; field_simp
  -- the partial sums are below the tangent line at `k`
  have tangent : ∀ n ≤ T, ∑ j ∈ range n, D j ≤ ∑ j ∈ range k, D j + ((n : ℝ) - k) * D k := by
    intro n hn
    rcases le_total n k with hnk | hkn
    · have h1 : ∑ j ∈ range k, D j = ∑ j ∈ range n, D j + ∑ j ∈ Ico n k, D j :=
        (sum_range_add_sum_Ico _ hnk).symm
      have h2 : ((k : ℝ) - n) * D k ≤ ∑ j ∈ Ico n k, D j := by
        have := card_nsmul_le_sum (Ico n k) D (D k) fun j hj => hlo j (mem_Ico.1 hj).2
        rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnk] at this
      linarith
    · have h1 : ∑ j ∈ range n, D j = ∑ j ∈ range k, D j + ∑ j ∈ Ico k n, D j :=
        (sum_range_add_sum_Ico _ hkn).symm
      have h2 : ∑ j ∈ Ico k n, D j ≤ ((n : ℝ) - k) * D k := by
        have := sum_le_card_nsmul (Ico k n) D (D k) fun j hj =>
          hhi j (mem_Ico.1 hj).1 ((mem_Ico.1 hj).2.trans_le hn)
        rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkn] at this
      linarith
  -- the total mass and the mean of the binomial law
  have mass : ∑ n ∈ range (T + 1), ((T.choose n : ℝ) * q ^ n * (1 - q) ^ (T - n)) = 1 := by
    have := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ T)
    simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using this
  have mean : ∑ n ∈ range (T + 1), ((T.choose n : ℝ) * q ^ n * (1 - q) ^ (T - n)) * n = k := by
    have := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_smul ℝ T)
    rw [← hTq]
    simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, mul_comm] using this
  calc _ ≤ ∑ n ∈ range (T + 1), ((T.choose n : ℝ) * q ^ n * (1 - q) ^ (T - n))
          * (∑ j ∈ range k, D j + ((n : ℝ) - k) * D k) := by
        refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (tangent n ?_) ?_
        · exact Nat.lt_succ_iff.1 (mem_range.1 hn)
        · have : 0 ≤ 1 - q := by linarith
          positivity
    _ = (∑ n ∈ range (T + 1), ((T.choose n : ℝ) * q ^ n * (1 - q) ^ (T - n))) * (∑ j ∈ range k, D j - k * D k)
          + (∑ n ∈ range (T + 1), ((T.choose n : ℝ) * q ^ n * (1 - q) ^ (T - n)) * n) * D k := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun n _ => by ring
    _ = _ := by rw [mass, mean]; ring

end DPLean
