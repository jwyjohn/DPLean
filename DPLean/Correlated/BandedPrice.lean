import DPLean.Correlated.BandedGap
import DPLean.Correlated.CyclicOptimal

/-!
# The price of a small bandwidth, with the number of participations

`banded_loss_lower` does not depend on the number `k` of participations. This file gives the bound with `k`. Fix `b ≥ 1`, `k ≥ 1`
and a nontrivial model space, and let `n → ∞`. Then the smallest squared loss for bandwidth `b` has the leading term
`k n² / (2 b)` (`banded_loss_lower_closed`, and `exists_banded_loss_le` with `η = 1 / √n`).

The square-root strategy has the squared loss `k² n (1 + log n)²` or less. So the ratio of the smallest squared loss for bandwidth
`b` to the smallest squared loss of all strategies is at least of order `n / (b k log² n)`. This is a lower bound for the ratio.
There is no upper bound for the ratio here.
-/

open Matrix Finset
open scoped RealInnerProductSpace

namespace DPLean

/-- The square of the loss. -/
private theorem partLoss_sq' {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A C : Matrix (Fin n) (Fin n) ℝ) (S : Set (Finset (Fin n))) :
    partLoss A C S E ^ 2 = partSens C S E ^ 2 * ∑ i, ∑ j, (A * C⁻¹) i j ^ 2 := by
  rw [partLoss, mul_pow, Real.sq_sqrt]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

/-- `∑_{i < m} (i + 1) = m (m + 1) / 2`. -/
private theorem sum_range_succ_cast (m : ℕ) : ∑ i ∈ range m, ((i : ℝ) + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- A window of `b` consecutive steps has at most `b` members. -/
private theorem card_window_le {n b : ℕ} (l : ℕ) :
    #(univ.filter fun t : Fin n => (t : ℕ) ≤ l ∧ l < t + b) ≤ b := by
  have h := card_le_card_of_injOn (s := univ.filter fun t : Fin n => (t : ℕ) ≤ l ∧ l < t + b)
    (t := range b) (fun t => l - (t : ℕ))
    (by
      intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
      simp only [coe_range, Set.mem_Iio]
      omega)
    (by
      intro t ht u hu htu
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht hu
      ext
      simp only at htu
      omega)
  simpa using h

/-- The steps `t` with `t / (b k) = u` and `t % b = w`, and a further condition, are a pattern. -/
private theorem group_mem_minSep {n b k : ℕ} (hk : 1 ≤ k) (q : Fin n → Prop) [DecidablePred q] (u w : ℕ) :
    (univ.filter q).filter (fun t : Fin n => ((t : ℕ) / b / k, (t : ℕ) % b) = (u, w)) ∈ minSep n b k := by
  constructor
  · have h := card_le_card_of_injOn
      (s := (univ.filter q).filter fun t : Fin n => ((t : ℕ) / b / k, (t : ℕ) % b) = (u, w))
      (t := range k) (fun t => (t : ℕ) / b % k)
      (by
        intro t _
        simp only [coe_range, Set.mem_Iio]
        exact Nat.mod_lt _ hk)
      (by
        intro t ht τ hτ h
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at ht hτ h
        have h1 : (t : ℕ) / b = τ / b := by
          rw [← Nat.div_add_mod ((t : ℕ) / b) k, ← Nat.div_add_mod ((τ : ℕ) / b) k, h, ht.2.1, hτ.2.1]
        ext
        rw [← Nat.div_add_mod (t : ℕ) b, ← Nat.div_add_mod (τ : ℕ) b, h1, ht.2.2, hτ.2.2])
    simpa using h
  · intro t ht τ hτ hlt
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at ht hτ
    have hlt' : (t : ℕ) < τ := hlt
    have hmod : (t : ℕ) ≡ τ [MOD b] := ht.2.2.trans hτ.2.2.symm
    have hdvd := (Nat.modEq_iff_dvd' hlt'.le).1 hmod
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- The sum of the diagonal of the Gram matrix over the first `m` steps is at most `(m / k + b)` times the squared
sensitivity. (Split the steps into the classes modulo `b`, and each class into groups of at most `k` steps.) -/
theorem sum_diag_prefix_le {n b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (C : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    ∑ t ∈ univ.filter (fun t : Fin n => (t : ℕ) < m), (Cᵀ * C) t t
      ≤ ((m : ℝ) / k + b) * partSens C (minSep n b k) E ^ 2 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the group of the step `t` is `(t / (b k), t % b)`
  have hmaps : ∀ t ∈ univ.filter (fun t : Fin n => (t : ℕ) < m),
      ((t : ℕ) / b / k, (t : ℕ) % b) ∈ range (m / b / k + 1) ×ˢ range b := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right ht.le)), Nat.mod_lt _ hb⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hgroup : ∀ g ∈ range (m / b / k + 1) ×ˢ range b,
      ∑ t ∈ (univ.filter (fun t : Fin n => (t : ℕ) < m)).filter
        (fun t : Fin n => ((t : ℕ) / b / k, (t : ℕ) % b) = g), (Cᵀ * C) t t ≤
      partSens C (minSep n b k) E ^ 2 := by
    rintro ⟨u, w⟩ _
    exact sum_diag_le_partSens_sq C (group_mem_minSep hk _ u w)
  refine (sum_le_card_nsmul _ _ _ hgroup).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  -- the number of groups
  rw [card_product, card_range, card_range]
  push_cast
  have h1 : ((m / b / k : ℕ) : ℝ) ≤ m / b / k :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le hk0.le)
  calc (((m / b / k : ℕ) : ℝ) + 1) * b ≤ ((m : ℝ) / b / k + 1) * b := by gcongr
    _ = m / k + b := by field_simp

/-- Row `i` of `A C⁻¹` for the prefix sum `A` and a banded strategy `C` (Cauchy–Schwarz inequality). -/
private theorem prefix_row_sq_le {n b : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C)
    (hdet : IsUnit C.det) (i : Fin n) :
    ((i : ℝ) + 1) ^ 2 ≤ (∑ j, (prefixSum n * C⁻¹) i j ^ 2) *
      (b * ∑ t ∈ univ.filter (fun t : Fin n => (t : ℕ) < i + 1), (Cᵀ * C) t t) := by
  have hfilter : univ.filter (fun t : Fin n => (t : ℕ) < i + 1) = Iic i := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    omega
  rw [hfilter]
  have hcard : (#(Iic i) : ℝ) = i + 1 := by rw [Fin.card_Iic]; push_cast; ring
  -- `y ⬝ z = i + 1` for the row `y` of `A C⁻¹` and `z = C a`, where `a` is row `i` of `A`
  have hyz : ∑ l, (prefixSum n * C⁻¹) i l * (C * (prefixSum n)ᵀ) l i = i + 1 := by
    rw [← Matrix.mul_apply, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hdet, Matrix.mul_apply,
      ← hcard]
    simp [prefixSum, ← ite_and, Finset.filter_ge_eq_Iic]
  have hz : ∀ l, (C * (prefixSum n)ᵀ) l i = ∑ t ∈ Iic i, C l t := by
    intro l
    simp [Matrix.mul_apply, prefixSum, sum_ite, Finset.filter_ge_eq_Iic]
  -- each row of `C` has at most `b` nonzero entries
  have hrow : ∀ l, (C * (prefixSum n)ᵀ) l i ^ 2 ≤ b * ∑ t ∈ Iic i, C l t ^ 2 := by
    intro l
    set W := univ.filter fun t : Fin n => (t : ℕ) ≤ l ∧ (l : ℕ) < t + b with hW
    have h0 : ∀ t, t ∉ W → C l t = 0 := by
      intro t ht
      simp only [hW, mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt] at ht
      rcases ht with ht | ht
      · exact hC.lower l t ht
      · exact hC.band l t ht
    have h1 : ∑ t ∈ Iic i, C l t = ∑ t ∈ (Iic i).filter (· ∈ W), C l t := by
      symm
      refine sum_filter_of_ne fun t _ ht => ?_
      by_contra h
      exact ht (h0 t h)
    have h2 : (#((Iic i).filter (· ∈ W)) : ℝ) ≤ b := by
      have : #((Iic i).filter (· ∈ W)) ≤ #W := card_le_card fun t ht => (mem_filter.1 ht).2
      exact_mod_cast this.trans (card_window_le (l : ℕ))
    have h3 : 0 ≤ ∑ t ∈ (Iic i).filter (· ∈ W), C l t ^ 2 := sum_nonneg fun t _ => sq_nonneg _
    rw [hz, h1]
    calc (∑ t ∈ (Iic i).filter (· ∈ W), C l t) ^ 2
        ≤ #((Iic i).filter (· ∈ W)) * ∑ t ∈ (Iic i).filter (· ∈ W), C l t ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ b * ∑ t ∈ (Iic i).filter (· ∈ W), C l t ^ 2 := mul_le_mul_of_nonneg_right h2 h3
      _ ≤ b * ∑ t ∈ Iic i, C l t ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => sq_nonneg _
  have hz' : ∑ l, (C * (prefixSum n)ᵀ) l i ^ 2 ≤ b * ∑ t ∈ Iic i, (Cᵀ * C) t t := by
    refine (sum_le_sum fun l _ => hrow l).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun l => (prefixSum n * C⁻¹) i l)
    (fun l => (C * (prefixSum n)ᵀ) l i)
  rw [hyz] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hz' (sum_nonneg fun j _ => sq_nonneg _))

/-- **Lower bound for bandwidth `b` with `k` participations.** -/
theorem banded_loss_lower_sum {n b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C)
    (hdet : IsUnit C.det) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 / (b * (((i : ℝ) + 1) / k + b)) ≤ partLoss (prefixSum n) C (minSep n b k) E ^ 2 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) ^ 2 / (b * (((i : ℝ) + 1) / k + b))) n, partLoss_sq',
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hD : (0 : ℝ) < b * (((i : ℝ) + 1) / k + b) := by positivity
  rw [div_le_iff₀ hD]
  have h1 := sum_diag_prefix_le hb hk (E := E) C ((i : ℕ) + 1)
  push_cast at h1
  have hB : 0 ≤ ∑ j, (prefixSum n * C⁻¹) i j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  calc ((i : ℝ) + 1) ^ 2 ≤ _ := prefix_row_sq_le hC hdet i
    _ ≤ (∑ j, (prefixSum n * C⁻¹) i j ^ 2) *
        (b * ((((i : ℝ) + 1) / k + b) * partSens C (minSep n b k) E ^ 2)) := by gcongr
    _ = _ := by ring

/-- A weaker bound in closed form: `k n (n + 1) / (2 b) - k² n`. It has no content for `n + 1 ≤ 2 b k`, because it is not positive
there. -/
theorem banded_loss_lower_closed {n b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsLowerBanded b C)
    (hdet : IsUnit C.det) :
    (k : ℝ) * n * (n + 1) / (2 * b) - (k : ℝ) ^ 2 * n ≤ partLoss (prefixSum n) C (minSep n b k) E ^ 2 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_trans ?_ (banded_loss_lower_sum hb hk (E := E) hC hdet)
  have hterm : ∀ i ∈ range n, (k : ℝ) / b * ((i : ℝ) + 1) - (k : ℝ) ^ 2 ≤
      ((i : ℝ) + 1) ^ 2 / (b * (((i : ℝ) + 1) / k + b)) := by
    intro i _
    have hx : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set x : ℝ := (i : ℝ) + 1
    rw [le_div_iff₀ (by positivity)]
    have h : ((k : ℝ) / b * x - (k : ℝ) ^ 2) * (b * (x / k + b)) = x ^ 2 - ((k : ℝ) * b) ^ 2 := by
      field_simp
      ring
    rw [h]
    linarith [sq_nonneg ((k : ℝ) * b)]
  refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
  rw [sum_sub_distrib, ← mul_sum, sum_range_succ_cast]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The lower triangular factor of a banded Gram matrix is banded: `C = (C⁻¹)ᵀ (Cᵀ C)`, and `(C⁻¹)ᵀ` is upper
triangular. -/
private theorem isLowerBanded_of_gram {n b : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hlow : ∀ i j, i < j → C i j = 0)
    (hdet : IsUnit C.det) (hM : ∀ s t : Fin n, (t : ℕ) + b ≤ s → (Cᵀ * C) s t = 0) : IsLowerBanded b C := by
  refine ⟨hlow, fun i j hij => ?_⟩
  have hinv : Invertible C := C.invertibleOfIsUnitDet hdet
  have htri : BlockTriangular C OrderDual.toDual := fun i j h => hlow i j h
  have htri' : BlockTriangular C⁻¹ OrderDual.toDual := blockTriangular_inv_of_blockTriangular htri
  have h : C = (C⁻¹)ᵀ * (Cᵀ * C) := by
    rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv C hdet, transpose_one, Matrix.one_mul]
  rw [h, Matrix.mul_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [transpose_apply]
  by_cases hl : l < i
  · rw [htri' (show OrderDual.toDual i < OrderDual.toDual l from hl), zero_mul]
  · rw [hM l j (hij.trans (not_lt.1 hl)), mul_zero]

/-- The incidence matrix of the steps and the windows: window `w` contains the steps `t` with `t ≤ w < t + b`. -/
private def windowMat (n b : ℕ) : Matrix (Fin n) (Fin (n + b)) ℝ :=
  fun t w => if (t : ℕ) ≤ w ∧ (w : ℕ) < t + b then 1 else 0

/-- The mixture of the Fejér matrix and the identity. -/
private noncomputable def fejerMix (n b : ℕ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 - η) / b) • (windowMat n b * (windowMat n b)ᵀ) + η • 1

private theorem fejerMix_posDef (n b : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : (fejerMix n b η).PosDef := by
  have h1 : (windowMat n b * (windowMat n b)ᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose (windowMat n b)
  have h2 : 0 ≤ (1 - η) / (b : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg b)
  exact PosDef.posSemidef_add (h1.smul h2) (PosDef.one.smul hη0)

/-- A sum over the windows is a sum over a set of natural numbers. -/
private theorem sum_window_ite {N : ℕ} (p : ℕ → Prop) [DecidablePred p] (s : Finset ℕ)
    (h : ∀ w, w ∈ s ↔ w < N ∧ p w) : ∑ w : Fin N, (if p w then (1 : ℝ) else 0) = #s := by
  rw [Fin.sum_univ_eq_sum_range (fun w => if p w then (1 : ℝ) else 0) N, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one]
  congr 2
  ext w
  rw [mem_filter, mem_range, h]

private theorem fejerMix_diag {n b : ℕ} (hb : 1 ≤ b) (η : ℝ) (t : Fin n) : fejerMix n b η t t = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h : (windowMat n b * (windowMat n b)ᵀ) t t = b := by
    simp only [Matrix.mul_apply, transpose_apply, windowMat, mul_ite, mul_one, mul_zero, ← ite_and, and_self]
    rw [sum_window_ite (fun w => (t : ℕ) ≤ w ∧ w < t + b) (Ico (t : ℕ) (t + b)) fun w => by
      rw [mem_Ico]; have := t.2; omega]
    simp
  rw [fejerMix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h, one_apply_eq, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem fejerMix_far {n b : ℕ} (hb : 1 ≤ b) (η : ℝ) {s t : Fin n} (h : (t : ℕ) + b ≤ s) :
    fejerMix n b η s t = 0 ∧ fejerMix n b η t s = 0 := by
  have hne : s ≠ t := by rintro rfl; omega
  have h1 : (windowMat n b * (windowMat n b)ᵀ) s t = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun w _ => ?_
    simp only [transpose_apply, windowMat]
    split_ifs <;> first | omega | simp
  have h2 : (windowMat n b * (windowMat n b)ᵀ) t s = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun w _ => ?_
    simp only [transpose_apply, windowMat]
    split_ifs <;> first | omega | simp
  constructor
  · simp [fejerMix, h1, one_apply_ne hne]
  · simp [fejerMix, h2, one_apply_ne hne.symm]

/-- The quadratic form of the mixture. -/
private theorem fejerMix_quad (n b : ℕ) (η : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (fejerMix n b η *ᵥ x) = (1 - η) / b * ∑ w, ((windowMat n b)ᵀ *ᵥ x) w ^ 2 + η * ∑ t, x t ^ 2 := by
  rw [fejerMix, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul,
    dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, smul_eq_mul, sq]

/-- The part of the prefix `{t ≤ i}` that the windows `0, …, i` do not cover. -/
private noncomputable def prefixRest (n b : ℕ) (i t : Fin n) : ℝ :=
  prefixSum n i t - (∑ w : Fin (n + b), windowMat n b t w * (if (w : ℕ) ≤ i then 1 else 0)) / b

private theorem prefixRest_sq_le {n b : ℕ} (hb : 1 ≤ b) (i t : Fin n) :
    prefixRest n b i t ^ 2 ≤ if (t : ℕ) ≤ i ∧ (i : ℕ) < t + b then 1 else 0 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : ∑ w : Fin (n + b), windowMat n b t w * (if (w : ℕ) ≤ i then (1 : ℝ) else 0) =
      #(Ico (t : ℕ) (min (t + b) (i + 1))) := by
    simp only [windowMat, mul_ite, mul_one, mul_zero, ← ite_and]
    refine sum_window_ite (fun w => w ≤ (i : ℕ) ∧ (t : ℕ) ≤ w ∧ w < t + b) _ fun w => ?_
    rw [mem_Ico]
    have := i.2
    omega
  rw [prefixRest, hs, Nat.card_Ico]
  by_cases h1 : t ≤ i
  · have h1' : (t : ℕ) ≤ i := h1
    simp only [prefixSum, ite_eq_left h1]
    by_cases h2 : (i : ℕ) < t + b
    · rw [ite_eq_left ⟨h1', h2⟩]
      have h3 : ((min ((t : ℕ) + b) (i + 1) - t : ℕ) : ℝ) ≤ b := by
        exact_mod_cast (by omega : min ((t : ℕ) + b) (i + 1) - t ≤ b)
      have h4 : ((min ((t : ℕ) + b) (i + 1) - t : ℕ) : ℝ) / b ≤ 1 := (div_le_one hb0).2 h3
      have h5 : 0 ≤ ((min ((t : ℕ) + b) (i + 1) - t : ℕ) : ℝ) / b := by positivity
      exact pow_le_one₀ (by linarith) (by linarith)
    · have h3 : min ((t : ℕ) + b) (i + 1) - t = b := by omega
      rw [h3, div_self hb0.ne', ite_eq_right fun h => h2 h.2]
      norm_num
  · have h1' : ¬ (t : ℕ) ≤ i := h1
    have h3 : min ((t : ℕ) + b) (i + 1) - t = 0 := by omega
    simp only [prefixSum, ite_eq_right h1]
    rw [h3, ite_eq_right fun h => h1' h.1]
    norm_num

/-- `2 u v ≤ u² / c + c v²`. -/
private theorem two_mul_le_div_add {c : ℝ} (hc : 0 < c) (u v : ℝ) : 2 * (u * v) ≤ u ^ 2 / c + c * v ^ 2 := by
  have h : u ^ 2 / c + c * v ^ 2 - 2 * (u * v) = (u - c * v) ^ 2 / c := by
    field_simp
    ring
  have := div_nonneg (sq_nonneg (u - c * v)) hc.le
  linarith

/-- Row `i` of `A C⁻¹` for a strategy with the Gram matrix `fejerMix`. -/
private theorem fejer_row_le {n b : ℕ} (hb : 1 ≤ b) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {C : Matrix (Fin n) (Fin n) ℝ} (hdet : IsUnit C.det) (hC : Cᵀ * C = fejerMix n b η) (i : Fin n) :
    ∑ j, (prefixSum n * C⁻¹) i j ^ 2 ≤ ((i : ℝ) + 1) / (b * (1 - η)) + b / η := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hη1' : 0 < 1 - η := by linarith
  set β : Fin n → ℝ := (prefixSum n * C⁻¹) i with hβ
  set x : Fin n → ℝ := C⁻¹ *ᵥ β with hx
  set g : Fin (n + b) → ℝ := (windowMat n b)ᵀ *ᵥ x with hg
  have hCx : C *ᵥ x = β := by rw [hx, mulVec_mulVec, mul_nonsing_inv C hdet, one_mulVec]
  -- `‖β‖² = xᵀ M x`
  have hquad : ∑ j, β j ^ 2 = (1 - η) / b * ∑ w, g w ^ 2 + η * ∑ t, x t ^ 2 := by
    rw [hg, ← fejerMix_quad, ← hC, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      hCx]
    simp only [dotProduct, sq]
  -- `‖β‖² = aᵀ x`
  have hlin : ∑ j, β j ^ 2 = ∑ t, prefixSum n i t * x t := by
    have h : β ⬝ᵥ β = prefixSum n i ⬝ᵥ x := by
      have h1 : β = prefixSum n i ᵥ* C⁻¹ := by
        ext j
        rw [hβ, Matrix.mul_apply]
        rfl
      nth_rewrite 1 [h1]
      rw [← dotProduct_mulVec]
    simpa only [dotProduct, sq] using h
  -- the decomposition of the prefix into windows and a rest
  have hdec : ∑ t, prefixSum n i t * x t =
      (∑ w : Fin (n + b), (if (w : ℕ) ≤ i then 1 else 0) * g w) / b + ∑ t, prefixRest n b i t * x t := by
    have h1 : ∑ w : Fin (n + b), (if (w : ℕ) ≤ i then (1 : ℝ) else 0) * g w =
        ∑ t, (∑ w : Fin (n + b), windowMat n b t w * (if (w : ℕ) ≤ i then 1 else 0)) * x t := by
      simp only [hg, mulVec, dotProduct, transpose_apply, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun w _ => by ring
    rw [h1, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [prefixRest]
    ring
  have hY : ∑ w : Fin (n + b), (if (w : ℕ) ≤ i then (1 : ℝ) else 0) ^ 2 = (i : ℝ) + 1 := by
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [sum_window_ite (fun w => w ≤ (i : ℕ)) (range (i + 1)) fun w => by
      rw [mem_range]; have := i.2; omega]
    simp
  have hV : ∑ t, prefixRest n b i t ^ 2 ≤ b := by
    refine (sum_le_sum fun t _ => prefixRest_sq_le hb i t).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_window_le (n := n) (b := b) (i : ℕ)
  -- `2 u v ≤ u² / c + c v²` in both parts
  have h1 : 2 * ∑ w : Fin (n + b), (if (w : ℕ) ≤ i then (1 : ℝ) else 0) * g w ≤
      ((i : ℝ) + 1) / (1 - η) + (1 - η) * ∑ w, g w ^ 2 := by
    rw [← hY, mul_sum, sum_div, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun w _ => two_mul_le_div_add hη1' _ _
  have h2 : 2 * ∑ t, prefixRest n b i t * x t ≤ b / η + η * ∑ t, x t ^ 2 := by
    refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right hV hη0.le) _)
    rw [mul_sum, sum_div, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ => two_mul_le_div_add hη0 _ _
  have h3 := div_le_div_of_nonneg_right h1 hb0.le
  have h4 : (((i : ℝ) + 1) / (1 - η) + (1 - η) * ∑ w, g w ^ 2) / b =
      ((i : ℝ) + 1) / (b * (1 - η)) + (1 - η) / b * ∑ w, g w ^ 2 := by
    field_simp
  rw [h4, mul_div_assoc] at h3
  have h5 := hlin.trans hdec
  change ∑ j, β j ^ 2 ≤ _
  linarith

/-- **The leading term is correct.** For `0 < η < 1` some strategy of bandwidth `b` has the squared loss
`k (n (n + 1) / (2 b (1 - η)) + b n / η)` or less. The proof uses a Gram matrix that is a mixture of a Fejér matrix and the
identity. -/
theorem exists_banded_loss_le {n b k : ℕ} (hb : 1 ≤ b) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ C : Matrix (Fin n) (Fin n) ℝ, IsLowerBanded b C ∧ IsUnit C.det ∧
      partLoss (prefixSum n) C (minSep n b k) E ^ 2 ≤ k * ((n : ℝ) * (n + 1) / (2 * b * (1 - η)) + b * n / η) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hη1' : 0 < 1 - η := by linarith
  obtain ⟨C, hlow, hdet, hC⟩ := exists_lowerTriangular_gram (fejerMix_posDef n b hη0 hη1)
  refine ⟨C, isLowerBanded_of_gram hlow hdet fun s t h => ?_, hdet, ?_⟩
  · rw [hC]
    exact (fejerMix_far hb η h).1
  -- in a pattern, the columns are orthogonal and have norm `1`
  have hS : partSens C (minSep n b k) E ^ 2 ≤ k := by
    refine partSens_sq_le_of_abs C (Nat.cast_nonneg k) fun π hπ => ?_
    rw [hC]
    have h1 : ∀ t ∈ π, ∑ τ ∈ π, |fejerMix n b η t τ| = 1 := by
      intro t ht
      rw [sum_eq_single_of_mem t ht, fejerMix_diag hb, abs_one]
      intro τ hτ hne
      rcases lt_or_gt_of_ne hne with h | h
      · rw [(fejerMix_far hb η (hπ.2 τ hτ t ht h)).1, abs_zero]
      · rw [(fejerMix_far hb η (hπ.2 t ht τ hτ h)).2, abs_zero]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hπ.1
  have hF : ∑ i, ∑ j, (prefixSum n * C⁻¹) i j ^ 2 ≤ (n : ℝ) * (n + 1) / (2 * b * (1 - η)) + b * n / η := by
    refine (sum_le_sum fun i _ => fejer_row_le hb hη0 hη1 hdet hC i).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_div, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1) n, sum_range_succ_cast]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [partLoss_sq']
  exact mul_le_mul hS hF (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg k)

end DPLean
