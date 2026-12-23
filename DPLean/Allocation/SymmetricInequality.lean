import DPLean.Allocation.WeightedNewton

/-!
# An inequality for elementary symmetric sums under a product constraint

Let `q = k / T` with `1 ≤ k < T`, and let `x i ≥ 0` with `∏ (1 + x i) ≤ (1 - q)^(-T)`. Write `m i = x i / (1 + x i)` and `M = ∑ m i`.
For `M > 0`, the mean of `e_k (x without x i)` with the weights `m i / M` is largest at the point where all `x i` are equal to
`q / (1 - q)`. The theorem `weighted_esymm_le` multiplies both sides by `M`, so it includes the case `M = 0`. The consequence for
likelihood ratios is `delMean_le_zero`.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The elementary symmetric sum of degree `j` over the index set `A`. -/
private def symE (x : ι → ℝ) (A : Finset ι) (j : ℕ) : ℝ := ∑ S ∈ A.powersetCard j, ∏ l ∈ S, x l

omit [Fintype ι] [DecidableEq ι] in
private lemma symE_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (A : Finset ι) (j : ℕ) :
    0 ≤ symE x A j :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hx l

omit [Fintype ι] [DecidableEq ι] in
private lemma symE_congr {x y : ι → ℝ} {A : Finset ι} (h : ∀ i ∈ A, x i = y i) (j : ℕ) :
    symE x A j = symE y A j :=
  sum_congr rfl fun _ hS => prod_congr rfl fun l hl => h l ((mem_powersetCard.1 hS).1 hl)

omit [Fintype ι] [DecidableEq ι] in
private lemma symE_zero (x : ι → ℝ) (A : Finset ι) : symE x A 0 = 1 := by
  simp [symE]

omit [Fintype ι] in
private lemma symE_insert (x : ι → ℝ) {A : Finset ι} {a : ι} (ha : a ∉ A) (j : ℕ) :
    symE x (insert a A) (j + 1) = symE x A (j + 1) + x a * symE x A j := by
  unfold symE
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [prod_insert fun h => ha ((mem_powersetCard.1 hS).1 h)]
  · intro S hS S' hS' h
    have h1 : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
    have h2 : a ∉ S' := fun h => ha ((mem_powersetCard.1 hS').1 h)
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun s => s.erase a) h
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨S', _, rfl⟩ := mem_image.1 hS'
    exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self _ _))

/-- The symmetric sum of degree `j - 1`, with the value `0` at `j = 0`. -/
private def symD (x : ι → ℝ) (A : Finset ι) : ℕ → ℝ
  | 0 => 0
  | j + 1 => symE x A j

omit [Fintype ι] in
private lemma symE_insert' (x : ι → ℝ) {A : Finset ι} {a : ι} (ha : a ∉ A) (j : ℕ) :
    symE x (insert a A) j = symE x A j + x a * symD x A j := by
  cases j with
  | zero => simp [symE_zero, symD]
  | succ j => exact symE_insert x ha j

omit [Fintype ι] in
/-- Deleting one index at a time counts each set of size `j` exactly `|A| - j` times. -/
private lemma sum_symE_erase (x : ι → ℝ) (A : Finset ι) (j : ℕ) :
    ∑ i ∈ A, symE x (A.erase i) j = ((A.card : ℝ) - j) * symE x A j := by
  unfold symE
  rw [sum_comm' (t' := A.powersetCard j) (s' := fun S => A \ S), mul_sum]
  · refine sum_congr rfl fun S hS => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset h1, Nat.cast_sub (card_le_card h1), h2]
  · intro i S
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

omit [Fintype ι] in
private lemma symE_erase_split (x : ι → ℝ) {A : Finset ι} {a b : ι} (hab : a ≠ b) (hb : b ∈ A)
    (j : ℕ) : symE x (A.erase a) (j + 1)
      = symE x ((A.erase a).erase b) (j + 1) + x b * symE x ((A.erase a).erase b) j := by
  rw [← symE_insert x (notMem_erase b _), insert_erase (mem_erase.2 ⟨hab.symm, hb⟩)]

/-- If `x a ≤ x b`, then the symmetric sum without `x a` is at least the symmetric sum without `x b`. -/
private lemma symE_erase_anti {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {a b : ι} (h : x a ≤ x b) (j : ℕ) :
    symE x (univ.erase b) j ≤ symE x (univ.erase a) j := by
  cases j with
  | zero => simp [symE_zero]
  | succ j =>
    by_cases hab : a = b
    · rw [hab]
    rw [symE_erase_split x hab (mem_univ b), symE_erase_split x (Ne.symm hab) (mem_univ a),
      erase_right_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h (symE_nonneg hx _ j)) _

/-- The linear form of the inequality. -/
private noncomputable def symF (lam : ℝ) (k : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i / (1 + x i) * (symE x (univ.erase i) k - lam)

/-- The dependence of `symF` on two coordinates. -/
private lemma symF_pair (lam : ℝ) (j : ℕ) (x : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    symF lam (j + 1) x
      = x a / (1 + x a) * (symE x ((univ.erase a).erase b) (j + 1)
            + x b * symE x ((univ.erase a).erase b) j - lam)
        + x b / (1 + x b) * (symE x ((univ.erase a).erase b) (j + 1)
            + x a * symE x ((univ.erase a).erase b) j - lam)
        + (∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
              * (symE x (((univ.erase a).erase b).erase i) (j + 1) - lam)
          + (x a + x b) * ∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
              * symE x (((univ.erase a).erase b).erase i) j
          + x a * x b * ∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
              * symD x (((univ.erase a).erase b).erase i) j) := by
  unfold symF
  rw [← add_sum_erase univ _ (mem_univ a),
    ← add_sum_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩), ← add_assoc]
  congr 1
  · rw [symE_erase_split x hab (mem_univ b), symE_erase_split x hab.symm (mem_univ a),
      erase_right_comm (a := b)]
  · rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hib : i ≠ b := (mem_erase.1 hi).1
    have hia : i ≠ a := (mem_erase.1 (mem_erase.1 hi).2).1
    have hset : univ.erase i = insert a (insert b (((univ.erase a).erase b).erase i)) := by
      ext l
      simp only [mem_erase, mem_insert, mem_univ, and_true]
      constructor
      · intro h; tauto
      · rintro (h | h | h)
        · rw [h]; exact hia.symm
        · rw [h]; exact hib.symm
        · exact h.1
    rw [hset, symE_insert x (by simp [hab]), symE_insert x (by simp), symE_insert' x (by simp)]
    ring

omit [Fintype ι] in
/-- The two sums over the remaining coordinates in closed form. -/
private lemma sum_rest {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (R : Finset ι) (j : ℕ) :
    ∑ i ∈ R, x i / (1 + x i) * symE x (R.erase i) j - ∑ i ∈ R, x i / (1 + x i) * symD x (R.erase i) j
      = symE x R j * ((R.card : ℝ) - j - ∑ i ∈ R, 1 / (1 + x i)) := by
  rw [mul_sub, mul_comm _ ((R.card : ℝ) - j), ← sum_symE_erase, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h1 : symE x R j = symE x (R.erase i) j + x i * symD x (R.erase i) j := by
    rw [← symE_insert' x (notMem_erase i _), insert_erase hi]
  have h2 : (1 + x i) ≠ 0 := by linarith [hx i]
  rw [h1]
  field_simp
  ring

/-- The two selected terms as a function of the sum and the product of the two coordinates. -/
private lemma pair_terms {u v : ℝ} (hu : 0 < 1 + u) (hv : 0 < 1 + v) (A B lam : ℝ) :
    u / (1 + u) * (A + v * B - lam) + v / (1 + v) * (A + u * B - lam)
      = ((u + v + 2 * (u * v)) * (A - lam) + u * v * (2 + (u + v)) * B)
          / ((1 + u) * (1 + v)) := by
  field_simp
  ring

/-- The effect of an equalising step, as an inequality between real numbers. -/
private lemma step_real {u v u' v' A B lam S₁ S₂ S₃ h σ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (hB : 0 ≤ B) (hlam : lam < A + u * B)
    (hG : (1 + u') * (1 + v') = (1 + u) * (1 + v)) (hσ : σ = u + v - (u' + v')) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hS : S₂ - S₃ = B * h) (hh : h ≤ 1 / (1 + u) + 1 / (1 + v) - 1) :
    u / (1 + u) * (A + v * B - lam) + v / (1 + v) * (A + u * B - lam)
        + (S₁ + (u + v) * S₂ + u * v * S₃)
      < u' / (1 + u') * (A + v' * B - lam) + v' / (1 + v') * (A + u' * B - lam)
        + (S₁ + (u' + v') * S₂ + u' * v' * S₃) := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 + v := by linarith
  have hG0 : 0 < (1 + u) * (1 + v) := mul_pos h1 h2
  rw [pair_terms h1 h2, pair_terms (by linarith) (by linarith), hG]
  have hs : u' + v' = u + v - σ := by linarith
  have hp : u' * v' = u * v + σ := by linarith
  rw [hs, hp]
  have hh' : (1 + u) * (1 + v) * h ≤ 1 - u * v := by
    have : 1 / (1 + u) + 1 / (1 + v) - 1 = (1 - u * v) / ((1 + u) * (1 + v)) := by
      field_simp
      ring
    rw [this, le_div_iff₀ hG0] at hh
    linarith
  have hkey : 0 < σ * (A - lam + B * (2 + (u + v) - u * v - σ)
      - (1 + u) * (1 + v) * (B * h)) := by
    refine mul_pos hσ0 ?_
    have h3 := mul_le_mul_of_nonneg_left hh' hB
    have h4 : 0 ≤ B * (1 + v - σ) := mul_nonneg hB (by linarith)
    linarith
  rw [← sub_pos]
  have hid : ((u + v - σ + 2 * (u * v + σ)) * (A - lam)
        + (u * v + σ) * (2 + (u + v - σ)) * B) / ((1 + u) * (1 + v))
        + (S₁ + (u + v - σ) * S₂ + (u * v + σ) * S₃)
      - (((u + v + 2 * (u * v)) * (A - lam) + u * v * (2 + (u + v)) * B) / ((1 + u) * (1 + v))
        + (S₁ + (u + v) * S₂ + u * v * S₃))
      = σ * (A - lam + B * (2 + (u + v) - u * v - σ) - (1 + u) * (1 + v) * (B * h))
          / ((1 + u) * (1 + v)) := by
    rw [← hS]
    field_simp
    ring
  rw [hid]
  exact div_pos hkey hG0

/-- At a point with a positive value that is not constant, a small equalising step increases the value. -/
private lemma symF_step {lam : ℝ} {j : ℕ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hM : (Fintype.card ι : ℝ) - (j + 1) ≤ ∑ i, 1 / (1 + x i)) (hpos : 0 < symF lam (j + 1) x)
    {a b : ι} (hb : ∀ i, x b ≤ x i) (hab : x b < x a) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∏ i, (1 + y i) = ∏ i, (1 + x i)
      ∧ symF lam (j + 1) x < symF lam (j + 1) y := by
  have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  -- the value `lam` is smaller than the largest symmetric sum
  have hlam : lam < symE x (univ.erase b) (j + 1) := by
    by_contra hcon
    push Not at hcon
    refine absurd hpos (not_lt.2 (sum_nonpos fun i _ => ?_))
    have h1 := symE_erase_anti hx (hb i) (j + 1)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx i) (by linarith [hx i])) (by linarith)
  rw [symE_erase_split x hne.symm (mem_univ a), erase_right_comm] at hlam
  have hcard : (((univ.erase a).erase b).card : ℝ) = Fintype.card ι - 2 := by
    have h1 := card_erase_add_one (mem_univ a)
    have h2 := card_erase_add_one (mem_erase.2 ⟨hne.symm, mem_univ b⟩)
    rw [← Finset.card_univ, ← h1, ← h2]
    push_cast
    ring
  have hH := sum_rest hx ((univ.erase a).erase b) j
  rw [← add_sum_erase univ _ (mem_univ a),
    ← add_sum_erase (univ.erase a) _ (mem_erase.2 ⟨hne.symm, mem_univ b⟩)] at hM
  have hB := symE_nonneg hx ((univ.erase a).erase b) j
  have hu := hx a
  have hv := hx b
  -- the step
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < x a - x b ∧ δ * (x a - x b) < 1 := by
    have hd : 0 < x a - x b := by linarith
    refine ⟨(x a - x b) / (1 + (x a - x b) ^ 2), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [pow_pos hd 3]
    · rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
  set v' : ℝ := x b + δ with hv'
  set u' : ℝ := (1 + x a) * (1 + x b) / (1 + v') - 1 with hu'
  have hv'0 : 0 < 1 + v' := by linarith
  have hG : (1 + u') * (1 + v') = (1 + x a) * (1 + x b) := by
    rw [hu']; field_simp; ring
  have hu'0 : 0 ≤ u' := by
    rw [hu', sub_nonneg, le_div_iff₀ hv'0]
    nlinarith
  -- the decrease of the sum of the two coordinates
  have hσ : (x a + x b - (u' + v')) * (1 + v') = δ * (x a - x b - δ) := by
    have : u' * (1 + v') = (1 + x a) * (1 + x b) - (1 + v') := by linarith
    have h2 : (x a + x b - (u' + v')) * (1 + v')
      = (x a + x b - v') * (1 + v') - u' * (1 + v') := by ring
    rw [h2, this, hv']; ring
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = x a + x b - (u' + v') := ⟨_, rfl⟩
  rw [← hσd] at hσ
  have hσ0 : 0 < σ := by
    have : 0 < σ * (1 + v') := by rw [hσ]; exact mul_pos hδ0 (by linarith)
    exact (mul_pos_iff_of_pos_right hv'0).1 this
  have hσ1 : σ < 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  -- the new point
  set y : ι → ℝ := Function.update (Function.update x a u') b v' with hy
  have hya : y a = u' := by rw [hy, Function.update_of_ne hne, Function.update_self]
  have hyb : y b = v' := by rw [hy, Function.update_self]
  have hyi : ∀ i, i ≠ a → i ≠ b → y i = x i := fun i h1 h2 => by
    rw [hy, Function.update_of_ne h2, Function.update_of_ne h1]
  have hyR : ∀ i ∈ (univ.erase a).erase b, y i = x i := fun i hi =>
    hyi i (mem_erase.1 (mem_erase.1 hi).2).1 (mem_erase.1 hi).1
  refine ⟨y, fun i => ?_, ?_, ?_⟩
  · by_cases h1 : i = b
    · rw [h1, hyb]; linarith
    by_cases h2 : i = a
    · rw [h2, hya]; exact hu'0
    rw [hyi i h2 h1]; exact hx i
  · rw [← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hne.symm, mem_univ b⟩),
      ← mul_prod_erase univ (fun i => 1 + x i) (mem_univ a),
      ← mul_prod_erase (univ.erase a) (fun i => 1 + x i) (mem_erase.2 ⟨hne.symm, mem_univ b⟩),
      ← mul_assoc, ← mul_assoc, hya, hyb, hG]
    congr 1
    exact prod_congr rfl fun i hi => by rw [hyR i hi]
  · have hyRi : ∀ i, ∀ l ∈ ((univ.erase a).erase b).erase i, y l = x l := fun i l hl =>
      hyR l (mem_erase.1 hl).2
    have hD : ∀ i, symD y (((univ.erase a).erase b).erase i) j
        = symD x (((univ.erase a).erase b).erase i) j := fun i => by
      cases j with
      | zero => rfl
      | succ j => exact symE_congr (hyRi i) j
    have e1 : ∑ i ∈ (univ.erase a).erase b, y i / (1 + y i)
          * (symE y (((univ.erase a).erase b).erase i) (j + 1) - lam)
        = ∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
          * (symE x (((univ.erase a).erase b).erase i) (j + 1) - lam) :=
      sum_congr rfl fun i hi => by rw [hyR i hi, symE_congr (hyRi i)]
    have e2 : ∑ i ∈ (univ.erase a).erase b, y i / (1 + y i)
          * symE y (((univ.erase a).erase b).erase i) j
        = ∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
          * symE x (((univ.erase a).erase b).erase i) j :=
      sum_congr rfl fun i hi => by rw [hyR i hi, symE_congr (hyRi i)]
    have e3 : ∑ i ∈ (univ.erase a).erase b, y i / (1 + y i)
          * symD y (((univ.erase a).erase b).erase i) j
        = ∑ i ∈ (univ.erase a).erase b, x i / (1 + x i)
          * symD x (((univ.erase a).erase b).erase i) j :=
      sum_congr rfl fun i hi => by rw [hyR i hi, hD i]
    rw [symF_pair lam j x hne, symF_pair lam j y hne, hya, hyb, symE_congr hyR, symE_congr hyR,
      e1, e2, e3]
    refine step_real hu hv hu'0 (by linarith) hB hlam hG hσd hσ0 hσ1 hH ?_
    rw [hcard]
    linarith

omit [DecidableEq ι] in
/-- The constraint on the product gives a lower bound for the sum of the reciprocals. -/
private lemma sum_inv_ge {q : ℝ} (hq1 : q < 1) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hprod : (∏ i, (1 + x i)) * (1 - q) ^ Fintype.card ι ≤ 1) :
    (Fintype.card ι : ℝ) * (1 - q) ≤ ∑ i, 1 / (1 + x i) := by
  have hq' : 0 < 1 - q := by linarith
  have hx' : ∀ i, 0 < 1 + x i := fun i => by linarith [hx i]
  have hP : (∏ i, (1 + x i)) * (1 - q) ^ Fintype.card ι = ∏ i, ((1 + x i) * (1 - q)) := by
    rw [prod_mul_distrib, prod_const, Finset.card_univ]
  have h1 : 0 ≤ ∑ i, Real.log (1 / ((1 + x i) * (1 - q))) := by
    rw [← Real.log_prod fun i _ => (div_pos one_pos (mul_pos (hx' i) hq')).ne']
    refine Real.log_nonneg ?_
    simp only [one_div, prod_inv_distrib]
    rw [← hP]
    exact (one_le_inv₀ (mul_pos (prod_pos fun i _ => hx' i) (pow_pos hq' _))).2 hprod
  have h2 : ∑ i, Real.log (1 / ((1 + x i) * (1 - q)))
      ≤ ∑ i, (1 / ((1 + x i) * (1 - q)) - 1) :=
    sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (hx' i) hq'))
  rw [sum_sub_distrib, sum_const, Finset.card_univ, nsmul_one] at h2
  have h3 : ∑ i, 1 / ((1 + x i) * (1 - q)) = (∑ i, 1 / (1 + x i)) / (1 - q) := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [div_div]
  rw [h3] at h2
  exact (le_div_iff₀ hq').1 (by linarith)

omit [Fintype ι] [DecidableEq ι] in
private lemma symE_const (t : ℝ) (A : Finset ι) (j : ℕ) :
    symE (fun _ => t) A j = A.card.choose j * t ^ j := by
  unfold symE
  rw [sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.1 hS).2], sum_const,
    card_powersetCard, nsmul_eq_mul]

/-- The set of admissible points is compact. -/
private lemma isCompact_adm {c : ℝ} (hc : 0 < c) :
    IsCompact {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∏ i, (1 + x i)) * c ≤ 1} := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => 1 / c)).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : ι → ℝ | (0 : ι → ℝ) ≤ x} := isClosed_Ici
    have h2 : IsClosed {x : ι → ℝ | (∏ i, (1 + x i)) * c ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · rintro x ⟨h1, h2⟩
    refine ⟨h1, fun i => ?_⟩
    rw [le_div_iff₀ hc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hc.le) h2
    rw [← mul_prod_erase univ _ (mem_univ i)]
    have h3 : 1 ≤ ∏ l ∈ univ.erase i, (1 + x l) :=
      one_le_prod₀ fun l _ => by linarith [h1 l]
    nlinarith [h1 i]

/-- **The key inequality.** Both sides contain the total weight `M = ∑ x i / (1 + x i)`. If all `x i` are zero, both sides are zero. If all
`x i` are equal to `q / (1 - q)`, both sides are equal. -/
theorem weighted_esymm_le {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {q : ℝ} (hq : q = (k : ℝ) / Fintype.card ι) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hprod : (∏ i, (1 + x i)) * (1 - q) ^ Fintype.card ι ≤ 1) :
    ∑ i, x i / (1 + x i) * ∑ S ∈ (univ.erase i).powersetCard k, ∏ l ∈ S, x l
      ≤ (Fintype.card ι - 1).choose k * (q / (1 - q)) ^ k * ∑ i, x i / (1 + x i) := by
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hq0 : 0 < q := by rw [hq]; exact div_pos (by exact_mod_cast hk1) hT
  have hq1 : q < 1 := by rw [hq, div_lt_one hT]; exact_mod_cast hk
  have hq' : 0 < 1 - q := by linarith
  have hTq : (Fintype.card ι : ℝ) * (1 - q) = Fintype.card ι - k := by
    rw [hq]; field_simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set lam : ℝ := (Fintype.card ι - 1).choose (j + 1) * (q / (1 - q)) ^ (j + 1) with hlam
  suffices h : symF lam (j + 1) x ≤ 0 by
    unfold symF symE at h
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
    linarith
  by_contra hcon
  push Not at hcon
  -- a maximum point of the linear form
  have hcont : ContinuousOn (symF (ι := ι) lam (j + 1))
      {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∏ i, (1 + x i)) * (1 - q) ^ Fintype.card ι ≤ 1} := by
    unfold symF symE
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    linarith [hx.1 i]
  obtain ⟨z, ⟨hz0, hzP⟩, hzmax⟩ :=
    (isCompact_adm (ι := ι) (pow_pos hq' (Fintype.card ι))).exists_isMaxOn ⟨x, hx, hprod⟩ hcont
  have hzpos : 0 < symF lam (j + 1) z := lt_of_lt_of_le hcon (hzmax ⟨hx, hprod⟩)
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b, hb⟩ := Finite.exists_min z
  -- all coordinates are equal at the maximum point
  have hconst : ∀ a, z a = z b := by
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    have hM := sum_inv_ge hq1 hz0 hzP
    rw [hTq] at hM
    push_cast at hM
    obtain ⟨y, hy0, hyP, hylt⟩ := symF_step hz0 hM hzpos hb (lt_of_le_of_ne (hb a) (Ne.symm ha))
    exact absurd (hzmax ⟨hy0, by rw [hyP]; exact hzP⟩) (not_le.2 hylt)
  obtain ⟨t, ht⟩ : ∃ t, t = z b := ⟨_, rfl⟩
  have hzt : z = fun _ => t := funext fun a => by rw [hconst a, ht]
  have ht0 : 0 ≤ t := ht ▸ hz0 b
  have htq : t ≤ q / (1 - q) := by
    rw [hzt, prod_const, Finset.card_univ, ← mul_pow] at hzP
    have h1 : (1 + t) * (1 - q) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (by positivity) (by omega)).1 hzP
    rw [le_div_iff₀ hq']
    linarith
  refine absurd hzpos (not_lt.2 ?_)
  rw [hzt]
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [symE_const, card_erase_of_mem (mem_univ i), Finset.card_univ, hlam, sub_nonpos]
  gcongr

omit [DecidableEq ι] in
/-- A weighted form of Chebyshev's sum inequality for two sequences in opposite order. -/
private lemma chebyshev_weighted {n J e : ι → ℝ} (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i l, (J i - J l) * (e i - e l) ≤ 0) :
    (∑ i, n i * J i * e i) * ∑ i, n i ≤ (∑ i, n i * J i) * ∑ i, n i * e i := by
  have h1 : ∑ i, ∑ l, n i * n l * ((J i - J l) * (e i - e l)) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun l _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hn i) (hn l)) (h i l)
  have h2 : ∑ i, ∑ l, n i * n l * ((J i - J l) * (e i - e l))
      = (∑ i, n i * J i * e i) * (∑ l, n l) - (∑ i, n i * J i) * (∑ l, n l * e l)
        - (∑ i, n i * e i) * (∑ l, n l * J l) + (∑ i, n i) * (∑ l, n l * J l * e l) := by
    simp only [sum_mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  linarith [mul_comm (∑ i, n i * e i) (∑ l, n l * J l), mul_comm (∑ i, n i) (∑ l, n l * J l * e l)]

/-- The form for likelihood ratios `ξ i > 0`. The weights contain an additional factor `J (ξ i)`, where `J` is positive and nondecreasing on
`(0, ∞)`. The value of `delMean` at the degree `k` is at most its value at the degree zero. -/
theorem delMean_le_zero {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {q : ℝ} (hq : q = (k : ℝ) / Fintype.card ι) {ξ : ι → ℝ}
    (hξ : ∀ i, 0 < ξ i) (hprod : ∏ i, (1 - q + q * ξ i) ≤ 1) {J : ℝ → ℝ} (hJ : MonotoneOn J (Set.Ioi 0))
    (hJ0 : ∀ u, 0 < u → 0 < J u) :
    delMean (fun i => ξ i / (1 - q + q * ξ i) * J (ξ i)) ξ k ≤ delMean (fun i => ξ i / (1 - q + q * ξ i) * J (ξ i)) ξ 0 := by
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hq0 : 0 < q := by rw [hq]; exact div_pos (by exact_mod_cast hk1) hT
  have hq1 : q < 1 := by rw [hq, div_lt_one hT]; exact_mod_cast hk
  have hq' : 0 < 1 - q := by linarith
  have hden : ∀ i, 0 < 1 - q + q * ξ i := fun i => by have := hξ i; positivity
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hC : (0 : ℝ) < (Fintype.card ι - 1).choose k := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- the inequality without the factor `J`
  have h1 : ∑ i, ξ i / (1 - q + q * ξ i) * symE ξ (univ.erase i) k
      ≤ (Fintype.card ι - 1).choose k * ∑ i, ξ i / (1 - q + q * ξ i) := by
    have h := weighted_esymm_le hk1 hk hq (x := fun i => q / (1 - q) * ξ i)
      (fun i => (mul_pos (div_pos hq0 hq') (hξ i)).le) (by
        rw [← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
        refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_)) hprod
        field_simp)
    have hm : ∀ i, q / (1 - q) * ξ i / (1 + q / (1 - q) * ξ i)
        = q * (ξ i / (1 - q + q * ξ i)) := fun i => by
      have := hden i
      have h2 : 1 + q / (1 - q) * ξ i = (1 - q + q * ξ i) / (1 - q) := by field_simp
      rw [h2]
      field_simp
    have he : ∀ i, ∑ S ∈ (univ.erase i).powersetCard k, ∏ l ∈ S, q / (1 - q) * ξ l
        = (q / (1 - q)) ^ k * symE ξ (univ.erase i) k := fun i => by
      unfold symE
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2]
    simp only [hm, he] at h
    have hr : 0 < q * (q / (1 - q)) ^ k := by positivity
    refine le_of_mul_le_mul_left ?_ hr
    calc q * (q / (1 - q)) ^ k * ∑ i, ξ i / (1 - q + q * ξ i) * symE ξ (univ.erase i) k
        = ∑ i, q * (ξ i / (1 - q + q * ξ i)) * ((q / (1 - q)) ^ k * symE ξ (univ.erase i) k) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := h
      _ = _ := by rw [← mul_sum]; ring
  -- the factor `J` and the symmetric sums have opposite order
  have h2 := chebyshev_weighted (n := fun i => ξ i / (1 - q + q * ξ i)) (J := fun i => J (ξ i))
    (e := fun i => symE ξ (univ.erase i) k) (fun i => (div_pos (hξ i) (hden i)).le) (by
      intro i l
      rcases le_total (ξ i) (ξ l) with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hJ (hξ i) (hξ l) h))
          (sub_nonneg.2 (symE_erase_anti (fun i => (hξ i).le) h k))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hJ (hξ l) (hξ i) h))
          (sub_nonpos.2 (symE_erase_anti (fun i => (hξ i).le) h k)))
  have h3 : 0 < ∑ i, ξ i / (1 - q + q * ξ i) :=
    sum_pos (fun i _ => div_pos (hξ i) (hden i)) univ_nonempty
  have h4 : 0 ≤ ∑ i, ξ i / (1 - q + q * ξ i) * J (ξ i) :=
    sum_nonneg fun i _ => (mul_pos (div_pos (hξ i) (hden i)) (hJ0 _ (hξ i))).le
  rw [delMean_zero, delMean, div_le_iff₀ hC]
  refine le_of_mul_le_mul_right (h2.trans ?_) h3
  calc _ ≤ (∑ i, ξ i / (1 - q + q * ξ i) * J (ξ i))
        * ((Fintype.card ι - 1).choose k * ∑ i, ξ i / (1 - q + q * ξ i)) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ = _ := by ring

end DPLean
