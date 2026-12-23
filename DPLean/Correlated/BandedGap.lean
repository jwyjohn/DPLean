import DPLean.Correlated.MinSep

/-!
# The price of a small bandwidth

For the prefix sum and participation with separation `b ≥ 1` and at most `k ≥ 1` participations, in a nontrivial model space:

* each invertible strategy of bandwidth `b` has a squared loss of at least `n (n + 1) / (2 (2 b - 1))`;
* the square-root strategy has a squared loss of at most `k² n (1 + log n)²`.

So for fixed `b` and `k` the ratio of the losses has no upper bound for `n → ∞`. The square-root factorization is from
Fichtenberger, Henzinger and Upadhyay (ICML 2023) and Henzinger, Upadhyay and Upadhyay (SODA 2023).
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

/-- `∑_{i < m} (i + 1) = m (m + 1) / 2`. -/
private theorem sum_range_add_one_eq (m : ℕ) : ∑ i ∈ range m, ((i : ℝ) + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sq_sqrt_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    √(∑ i, ∑ j, M i j ^ 2) ^ 2 = ∑ i, ∑ j, M i j ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- An entry of the Gram matrix is at most the largest diagonal entry. -/
private theorem abs_gram_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (h : ∀ t, (Cᵀ * C) t t ≤ s)
    (t u : Fin n) : |(Cᵀ * C) t u| ≤ s := by
  have ht := h t
  have hu := h u
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at ht hu ⊢
  calc |∑ l, C l t * C l u| ≤ ∑ l, |C l t * C l u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, (C l t * C l t + C l u * C l u) / 2 := by
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|C l t| - |C l u|), abs_mul_abs_self (C l t), abs_mul_abs_self (C l u)]
    _ = (∑ l, C l t * C l t + ∑ l, C l u * C l u) / 2 := by rw [← sum_add_distrib, sum_div]
    _ ≤ s := by linarith

/-- A step has at most `2 b - 1` neighbours at distance less than `b`. -/
private theorem card_near_le {n b : ℕ} (t : Fin n) :
    #(univ.filter fun u : Fin n => (t : ℕ) < u + b ∧ (u : ℕ) < t + b) ≤ 2 * b - 1 := by
  have h := card_le_card_of_injOn (s := univ.filter fun u : Fin n => (t : ℕ) < u + b ∧ (u : ℕ) < t + b)
    (t := Icc 1 (2 * b - 1)) (fun u => (u : ℕ) + b - t)
    (by
      intro u hu
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [coe_Icc, Set.mem_Icc]
      omega)
    (by
      intro u hu v hv huv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      ext
      simp only at huv
      omega)
  simpa using h

/-- Row `i` of `A C⁻¹` for the prefix sum `A` and a banded strategy `C` (Cauchy–Schwarz inequality). -/
private theorem prefix_row_le {n b : ℕ} (hb : 1 ≤ b) {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C)
    (hdet : IsUnit C.det) {s : ℝ} (hs : ∀ t, (Cᵀ * C) t t ≤ s) (i : Fin n) :
    ((i : ℝ) + 1) ≤ (2 * b - 1) * s * ∑ j, (prefixSum n * C⁻¹) i j ^ 2 := by
  have hb' : ((2 * b - 1 : ℕ) : ℝ) = 2 * b - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (abs_gram_le C hs i i)
  have hcard : (#(Iic i) : ℝ) = i + 1 := by rw [Fin.card_Iic]; push_cast; ring
  -- `y ⬝ z = i + 1` for the row `y` of `A C⁻¹` and `z = C a`, where `a` is row `i` of `A`
  have hyz : ∑ l, (prefixSum n * C⁻¹) i l * (C * (prefixSum n)ᵀ) l i = i + 1 := by
    rw [← Matrix.mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hdet, Matrix.mul_apply,
      ← hcard]
    simp [prefixSum, ← ite_and, Finset.filter_ge_eq_Iic]
  -- `‖z‖² = aᵀ M a`
  have hz : ∑ l, (C * (prefixSum n)ᵀ) l i ^ 2 = ∑ t ∈ Iic i, ∑ u ∈ Iic i, (Cᵀ * C) t u := by
    have h1 : ∀ l, (C * (prefixSum n)ᵀ) l i = ∑ t ∈ Iic i, C l t := by
      intro l
      simp [Matrix.mul_apply, prefixSum, sum_ite, Finset.filter_ge_eq_Iic]
    simp only [h1, Matrix.mul_apply, Matrix.transpose_apply, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_comm
  have hz' : ∑ l, (C * (prefixSum n)ᵀ) l i ^ 2 ≤ (i + 1) * ((2 * b - 1) * s) := by
    rw [hz, ← hcard, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun t _ => ?_
    calc ∑ u ∈ Iic i, (Cᵀ * C) t u ≤ ∑ u ∈ Iic i, |(Cᵀ * C) t u| := sum_le_sum fun u _ => le_abs_self _
      _ ≤ ∑ u, |(Cᵀ * C) t u| := sum_le_univ_sum_of_nonneg fun u => abs_nonneg _
      _ = ∑ u ∈ univ.filter fun u : Fin n => (t : ℕ) < u + b ∧ (u : ℕ) < t + b, |(Cᵀ * C) t u| := by
          symm
          refine sum_subset (filter_subset _ _) fun u _ hu => ?_
          simp only [mem_filter, mem_univ, true_and, not_and_or, not_lt] at hu
          rcases hu with hu | hu
          · rw [(hC.gram_eq_zero hu).2, abs_zero]
          · rw [(hC.gram_eq_zero hu).1, abs_zero]
      _ ≤ #(univ.filter fun u : Fin n => (t : ℕ) < u + b ∧ (u : ℕ) < t + b) • s :=
          sum_le_card_nsmul _ _ _ fun u _ => abs_gram_le C hs t u
      _ ≤ (2 * b - 1) * s := by
          rw [nsmul_eq_mul, ← hb']
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near_le t) hs0
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun l => (prefixSum n * C⁻¹) i l)
    (fun l => (C * (prefixSum n)ᵀ) l i)
  rw [hyz] at hcs
  have hi : (0 : ℝ) < i + 1 := by positivity
  have hB : 0 ≤ ∑ j, (prefixSum n * C⁻¹) i j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have h2 := hcs.trans (mul_le_mul_of_nonneg_left hz' hB)
  refine le_of_mul_le_mul_left ?_ hi
  calc ((i : ℝ) + 1) * (i + 1) = (i + 1) ^ 2 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Lower bound for bandwidth `b`**, for the squared loss of each invertible strategy. -/
theorem banded_loss_lower {n b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C)
    (hdet : IsUnit C.det) :
    (n * (n + 1) : ℝ) / (2 * (2 * b - 1)) ≤ partLoss (prefixSum n) C (minSep n b k) E ^ 2 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hD : (0 : ℝ) < 2 * (2 * b - 1) := by linarith
  -- each diagonal entry of the Gram matrix is at most the squared sensitivity
  have hdiag : ∀ t, (Cᵀ * C) t t ≤ partSens C (minSep n b k) E ^ 2 := by
    intro t
    have hmem : ({t} : Finset (Fin n)) ∈ minSep n b k := by
      refine ⟨by simpa using hk, ?_⟩
      intro x hx y hy hxy
      rw [mem_singleton] at hx hy
      subst hx; subst hy
      exact absurd hxy (lt_irrefl _)
    simpa using sum_diag_le_partSens_sq (E := E) C hmem
  have hrow := fun i => prefix_row_le hb hC hdet hdiag i
  have hsum : ∑ i : Fin n, ((i : ℝ) + 1) = n * (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1) n, sum_range_add_one_eq]
  have htot : (n * (n + 1) / 2 : ℝ) ≤ (2 * b - 1) * partLoss (prefixSum n) C (minSep n b k) E ^ 2 := by
    rw [← hsum, partLoss, mul_pow, sq_sqrt_frobenius, ← mul_assoc, mul_sum]
    exact sum_le_sum fun i _ => hrow i
  rw [div_le_iff₀ hD]
  linarith

/-- The coefficients `binom(2 j, j) / 4 ^ j` of `(1 - x) ^ (-1/2)`. -/
noncomputable def sqrtCoeff (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4 ^ j

/-- The recursion `2 (j + 1) r_{j+1} = (2 j + 1) r_j`. -/
private theorem sqrtCoeff_succ (j : ℕ) :
    2 * ((j : ℝ) + 1) * sqrtCoeff (j + 1) = (2 * j + 1) * sqrtCoeff j := by
  have h : ((j : ℝ) + 1) * (j + 1).centralBinom = 2 * (2 * j + 1) * j.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold sqrtCoeff
  rw [pow_succ]
  field_simp
  linarith

theorem sqrtCoeff_sq_le (j : ℕ) : sqrtCoeff j ^ 2 ≤ 1 / (2 * j + 1) := by
  induction j with
  | zero => simp [sqrtCoeff]
  | succ j ih =>
    have h := sqrtCoeff_succ j
    have hr : sqrtCoeff (j + 1) = sqrtCoeff j * ((2 * j + 1) / (2 * j + 2)) := by
      field_simp
      linarith
    rw [hr, mul_pow]
    calc sqrtCoeff j ^ 2 * ((2 * j + 1) / (2 * j + 2) : ℝ) ^ 2
        ≤ 1 / (2 * j + 1) * ((2 * j + 1) / (2 * j + 2) : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith

/-- The coefficients are the convolution square root of the constant sequence `1`. -/
theorem sum_sqrtCoeff_mul (m : ℕ) : ∑ j ∈ range (m + 1), sqrtCoeff j * sqrtCoeff (m - j) = 1 := by
  -- the weighted sum, by the symmetry `j ↔ m - j`
  have hsym : ∀ m : ℕ, 2 * ∑ j ∈ range (m + 1), (j : ℝ) * (sqrtCoeff j * sqrtCoeff (m - j)) =
      m * ∑ j ∈ range (m + 1), sqrtCoeff j * sqrtCoeff (m - j) := by
    intro m
    have h := sum_range_reflect (fun j => (j : ℝ) * (sqrtCoeff j * sqrtCoeff (m - j))) (m + 1)
    rw [two_mul]
    nth_rewrite 1 [← h]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e1 : m + 1 - 1 - j = m - j := by omega
    have e2 : m - (m - j) = j := by omega
    simp only [e1, e2]
    rw [Nat.cast_sub hj']
    ring
  induction m with
  | zero => simp [sqrtCoeff]
  | succ m ih =>
    have h1 := hsym (m + 1)
    have h0 := hsym m
    rw [ih] at h0
    -- shift the index and use the recursion
    have h2 : 2 * ∑ j ∈ range (m + 1 + 1), (j : ℝ) * (sqrtCoeff j * sqrtCoeff (m + 1 - j)) =
        2 * ∑ j ∈ range (m + 1), (j : ℝ) * (sqrtCoeff j * sqrtCoeff (m - j)) + 1 := by
      rw [sum_range_succ', ← ih]
      simp only [Nat.cast_zero, zero_mul, add_zero, mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have e : m + 1 - (j + 1) = m - j := by omega
      rw [e]
      push_cast
      linear_combination sqrtCoeff (m - j) * sqrtCoeff_succ j
    rw [h2, h0] at h1
    push_cast at h1
    have hm : (0 : ℝ) < m + 1 := by positivity
    refine mul_left_cancel₀ hm.ne' ?_
    linarith

/-- The square root of the prefix-sum matrix. -/
noncomputable def sqrtStrategy (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then sqrtCoeff (i - j) else 0

theorem sqrtStrategy_mul_self (n : ℕ) : sqrtStrategy n * sqrtStrategy n = prefixSum n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [sqrtStrategy, prefixSum, Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun l => (if l ≤ (i : ℕ) then sqrtCoeff (i - l) else 0) *
    (if (j : ℕ) ≤ l then sqrtCoeff (l - j) else 0)) n]
  have hs : ∑ l ∈ range n, (if l ≤ (i : ℕ) then sqrtCoeff (i - l) else 0) *
      (if (j : ℕ) ≤ l then sqrtCoeff (l - j) else 0) =
      ∑ l ∈ Ico (j : ℕ) (i + 1), sqrtCoeff (i - l) * sqrtCoeff (l - j) := by
    symm
    refine sum_subset_zero_on_sdiff (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    · rw [mem_Ico] at hl
      exact mem_range.mpr (by omega)
    · simp only [mem_sdiff, mem_range, mem_Ico, not_and_or, not_le, not_lt] at hl
      rcases hl.2 with h | h
      · rw [ite_eq_right (by omega : ¬ (j : ℕ) ≤ l), mul_zero]
      · rw [ite_eq_right (by omega : ¬ l ≤ (i : ℕ)), zero_mul]
    · rw [mem_Ico] at hl
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rw [hs]
  split_ifs with hij
  · rw [sum_Ico_eq_sum_range, ← sum_sqrtCoeff_mul (i - j : ℕ)]
    have e : (i : ℕ) + 1 - j = i - j + 1 := by omega
    rw [e]
    refine sum_congr rfl fun l _ => ?_
    have e1 : (i : ℕ) - (j + l) = i - j - l := by omega
    have e2 : (j : ℕ) + l - j = l := by omega
    rw [e1, e2, mul_comm]
  · rw [Ico_eq_empty (by omega), sum_empty]

theorem sqrtStrategy_isUnit_det (n : ℕ) : IsUnit (sqrtStrategy n).det := by
  have h := prefixSum_isUnit_det n
  rw [← sqrtStrategy_mul_self, Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- `∑_{j < n} r_j² ≤ 1 + log n`. -/
private theorem sum_sqrtCoeff_sq_le (n : ℕ) : ∑ j ∈ range n, sqrtCoeff j ^ 2 ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic]
  push_cast
  refine sum_le_sum fun j _ => (sqrtCoeff_sq_le j).trans ?_
  rw [← one_div]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem sqrtStrategy_row_le {n : ℕ} (i : Fin n) :
    ∑ j, sqrtStrategy n i j ^ 2 ≤ 1 + Real.log n := by
  refine le_trans ?_ (sum_sqrtCoeff_sq_le n)
  have h : ∑ j, sqrtStrategy n i j ^ 2 =
      ∑ l ∈ (univ.filter fun j : Fin n => j ≤ i).image (fun j : Fin n => (i : ℕ) - j), sqrtCoeff l ^ 2 := by
    rw [sum_image, sum_filter]
    · refine sum_congr rfl fun j _ => ?_
      unfold sqrtStrategy
      split_ifs <;> simp
    · intro x hx y hy hxy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.le_def] at hx hy
      ext
      simp only at hxy
      omega
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => sq_nonneg _
  obtain ⟨j, _, rfl⟩ := mem_image.mp hl
  exact mem_range.mpr (by omega)

private theorem sqrtStrategy_col_le {n : ℕ} (j : Fin n) :
    ∑ i, sqrtStrategy n i j ^ 2 ≤ 1 + Real.log n := by
  refine le_trans ?_ (sum_sqrtCoeff_sq_le n)
  have h : ∑ i, sqrtStrategy n i j ^ 2 =
      ∑ l ∈ (univ.filter fun i : Fin n => j ≤ i).image (fun i : Fin n => (i : ℕ) - j), sqrtCoeff l ^ 2 := by
    rw [sum_image, sum_filter]
    · refine sum_congr rfl fun i _ => ?_
      unfold sqrtStrategy
      split_ifs <;> simp
    · intro x hx y hy hxy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.le_def] at hx hy
      ext
      simp only at hxy
      omega
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => sq_nonneg _
  obtain ⟨i, _, rfl⟩ := mem_image.mp hl
  exact mem_range.mpr (by omega)

private theorem le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (le_abs_self x).trans (abs_le_of_sq_le_sq h hy)

/-- **Upper bound for the square-root strategy**, for the loss (not squared). -/
theorem sqrtStrategy_loss_le (n b k : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    partLoss (prefixSum n) (sqrtStrategy n) (minSep n b k) E ≤ k * √n * (1 + Real.log n) := by
  set L : ℝ := 1 + Real.log n with hL
  have hL0 : 0 ≤ L := by have := Real.log_natCast_nonneg n; linarith
  -- the workload times the inverse is again the square root
  have hinv : prefixSum n * (sqrtStrategy n)⁻¹ = sqrtStrategy n := by
    rw [← sqrtStrategy_mul_self, Matrix.mul_nonsing_inv_cancel_right _ _ (sqrtStrategy_isUnit_det n)]
  have hF : ∑ i, ∑ j, sqrtStrategy n i j ^ 2 ≤ n * L := by
    calc ∑ i, ∑ j, sqrtStrategy n i j ^ 2 ≤ ∑ _i : Fin n, L := sum_le_sum fun i _ => sqrtStrategy_row_le i
      _ = n * L := by simp
  have hgram : ∀ t τ, |((sqrtStrategy n)ᵀ * sqrtStrategy n) t τ| ≤ L := by
    refine abs_gram_le _ fun t => ?_
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using sqrtStrategy_col_le t
  have hS : partSens (sqrtStrategy n) (minSep n b k) E ^ 2 ≤ k ^ 2 * L := by
    refine partSens_sq_le_of_abs _ (by positivity) fun π hπ => ?_
    have hc : (#π : ℝ) ≤ k := by exact_mod_cast hπ.1
    calc ∑ t ∈ π, ∑ τ ∈ π, |((sqrtStrategy n)ᵀ * sqrtStrategy n) t τ| ≤ ∑ _t ∈ π, ∑ _τ ∈ π, L :=
          sum_le_sum fun t _ => sum_le_sum fun τ _ => hgram t τ
      _ = (#π : ℝ) ^ 2 * L := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ k ^ 2 * L := by gcongr
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [partLoss, hinv, mul_pow, sq_sqrt_frobenius]
  calc _ ≤ (k ^ 2 * L) * (n * L) :=
        mul_le_mul hS hF (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) (by positivity)
    _ = (k * √n * L) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- `(1 + log n)²` grows more slowly than `n`. -/
private theorem exists_log_sq_le (D : ℝ) (hD : 0 ≤ D) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, D * (1 + Real.log n) ^ 2 ≤ (n : ℝ) + 1 := by
  have hc : (0 : ℝ) < 1 / (4 * D + 1) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hc
  have h' := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (h.and (Filter.eventually_ge_atTop (4 * D)))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h'
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ)))] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  have h3 : (1 + Real.log n) ^ 2 ≤ 2 + 2 * Real.log n ^ 2 := by nlinarith [sq_nonneg (1 - Real.log n)]
  have h4 := mul_le_mul_of_nonneg_left h3 hD
  nlinarith [sq_nonneg (Real.log n)]

/-- **The gap has no upper bound.** Fix `b ≥ 1`, `k ≥ 1` and a nontrivial model space. For each factor `K > 0` there is a number
`n₀` such that for all `n ≥ n₀` some invertible lower triangular strategy has at most `1 / K` times the loss of each
invertible strategy of bandwidth `b`. -/
theorem banded_gap_unbounded {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) (K : ℝ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i < j → C i j = 0) ∧ IsUnit C.det ∧
      ∀ C' : Matrix (Fin n) (Fin n) ℝ, IsLowerBanded b C' → IsUnit C'.det →
        K * partLoss (prefixSum n) C (minSep n b k) E ≤ partLoss (prefixSum n) C' (minSep n b k) E := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨n₀, hn₀⟩ := exists_log_sq_le (K ^ 2 * k ^ 2 * (2 * (2 * b - 1)))
    (mul_nonneg (by positivity) (by linarith))
  refine ⟨n₀, fun n hn => ⟨sqrtStrategy n, fun i j hij => ite_eq_right (not_le.mpr hij), sqrtStrategy_isUnit_det n,
    fun C' hC' hdet' => ?_⟩⟩
  have hD : (0 : ℝ) < 2 * (2 * b - 1) := by linarith
  have hlow := banded_loss_lower (E := E) hb hk hC' hdet'
  have hup := sqrtStrategy_loss_le n b k (E := E)
  have h0 : ∀ C : Matrix (Fin n) (Fin n) ℝ, 0 ≤ partLoss (prefixSum n) C (minSep n b k) E := fun C =>
    mul_nonneg (partSens_nonneg _ _) (Real.sqrt_nonneg _)
  refine le_of_sq_le_sq (le_trans ?_ hlow) (h0 C')
  rw [le_div_iff₀ hD, mul_pow]
  calc K ^ 2 * partLoss (prefixSum n) (sqrtStrategy n) (minSep n b k) E ^ 2 * (2 * (2 * b - 1))
      ≤ K ^ 2 * (k * √n * (1 + Real.log n)) ^ 2 * (2 * (2 * b - 1)) := by
        have := h0 (sqrtStrategy n)
        gcongr
    _ = n * (K ^ 2 * k ^ 2 * (2 * (2 * b - 1)) * (1 + Real.log n) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    _ ≤ n * (n + 1) := mul_le_mul_of_nonneg_left (hn₀ n hn) (Nat.cast_nonneg n)

end DPLean
