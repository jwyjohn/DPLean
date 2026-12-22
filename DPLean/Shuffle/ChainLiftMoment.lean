import DPLean.Shuffle.ChainLift

/-!
# The second moment of the score of the lift with three steps
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

open private integral_densLaw isProbabilityMeasure_slotLaws IsBdd isBdd_one isBdd_div abs_sub_le
  slotProd integrable_slotProd_mul integral_slotProd_mul integral_slotProd_mul_eq_zero
  integral_sum_mul_sum integral_sub_div_densLaw integral_g_slotLaws integral_sub_div_sq_le
  integral_div_sq_le from DPLean.Shuffle.SignedLiftMoment

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- A bound for the χ²-type distance `∫ (ρ i - q)² / ρ j`. -/
noncomputable def ratioChi (e : ℝ) : ℝ := 2 * (e - 1) ^ 2 / (e + 1)

/-- The relative error of the lift with three steps, for `e ≥ 1` and `m ≥ 3`. -/
noncomputable def chainError (e : ℝ) (m : ℕ) : ℝ :=
  2 * ratioChi e / (m - 1) + 6 * ratioChi e ^ 2 * e / ((m - 1) * (m - 2))

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ g : Fin (m + 1) → Z → ℝ} {q : Z → ℝ}
  {e γ C : ℝ} {i₀ : Fin (m + 1)}

/-! ### Sums of functions that are orthogonal for different supports -/

/-- If terms with different supports are orthogonal, and each support has at most `c` terms, then the
mean square of the sum is at most `c` times the sum of the mean squares. -/
private lemma integral_sum_mul_sum_le_class {Ω ι α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {M : Measure Ω} (T : Finset ι) (f : ι → Ω → ℝ) (supp : ι → Finset α) (c : ℕ)
    (hint : ∀ p ∈ T, ∀ p' ∈ T, Integrable (fun ω => f p ω * f p' ω) M)
    (horth : ∀ p ∈ T, ∀ p' ∈ T, supp p ≠ supp p' → ∫ ω, f p ω * f p' ω ∂M = 0)
    (hc : ∀ p ∈ T, (T.filter fun p' => supp p' = supp p).card ≤ c) :
    ∫ ω, (∑ p ∈ T, f p ω) * ∑ p ∈ T, f p ω ∂M ≤ c * ∑ p ∈ T, ∫ ω, f p ω * f p ω ∂M := by
  set N : ι → ℝ := fun p => ∫ ω, f p ω * f p ω ∂M with hN
  have hN0 : ∀ p, 0 ≤ N p := fun p => integral_nonneg fun z => mul_self_nonneg _
  have hle : ∀ p ∈ T, ∀ p' ∈ T, ∫ ω, f p ω * f p' ω ∂M
      ≤ (if supp p' = supp p then N p / 2 else 0) + if supp p = supp p' then N p' / 2 else 0 := by
    intro p hp p' hp'
    by_cases h : supp p = supp p'
    · rw [ite_eq_left h, ite_eq_left h.symm, ← add_div]
      simp only [hN]
      rw [← integral_add (hint p hp p hp) (hint p' hp' p' hp'), ← integral_div]
      refine integral_mono (hint p hp p' hp')
        (((hint p hp p hp).add (hint p' hp' p' hp')).div_const 2) fun z => ?_
      have := sq_nonneg (f p z - f p' z)
      simp only
      nlinarith
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), horth p hp p' hp' h, add_zero]
  have hrow : ∑ p ∈ T, ∑ p' ∈ T, (if supp p' = supp p then N p / 2 else 0)
      ≤ ∑ p ∈ T, c * (N p / 2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((T.filter fun p' => supp p' = supp p).card : ℝ) ≤ c := by exact_mod_cast hc p hp
    exact mul_le_mul_of_nonneg_right h1 (by have := hN0 p; positivity)
  rw [(integral_sum_mul_sum T T f f hint).2]
  calc ∑ p ∈ T, ∑ p' ∈ T, ∫ ω, f p ω * f p' ω ∂M
      ≤ ∑ p ∈ T, ∑ p' ∈ T, ((if supp p' = supp p then N p / 2 else 0)
          + if supp p = supp p' then N p' / 2 else 0) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hle p hp p' hp'
    _ = (∑ p ∈ T, ∑ p' ∈ T, (if supp p' = supp p then N p / 2 else 0))
          + ∑ p ∈ T, ∑ p' ∈ T, (if supp p' = supp p then N p / 2 else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ (∑ p ∈ T, c * (N p / 2)) + ∑ p ∈ T, c * (N p / 2) := add_le_add hrow hrow
    _ = c * ∑ p ∈ T, N p := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring

/-! ### Slot families with a support -/

/-- A family of bounded one-slot functions. The factors in the slots of `S` are centred. The factors in
the other slots are `1`, except in the slot `i₀`. -/
private structure IsSlotTerm (K : Fin (m + 1) → Measure Z) (i₀ : Fin (m + 1))
    (F : Fin (m + 1) → Z → ℝ) (S : Finset (Fin (m + 1))) : Prop where
  bdd : ∀ k, IsBdd (F k)
  base : i₀ ∉ S
  centred : ∀ k ∈ S, ∫ z, F k z ∂(K k) = 0
  one : ∀ k ∉ S, k ≠ i₀ → F k = fun _ => 1

/-- Terms with different supports are orthogonal. -/
private lemma IsSlotTerm.orth {K : Fin (m + 1) → Measure Z} [∀ k, IsProbabilityMeasure (K k)]
    {F H : Fin (m + 1) → Z → ℝ} {S T : Finset (Fin (m + 1))} (hF : IsSlotTerm K i₀ F S)
    (hH : IsSlotTerm K i₀ H T) (hST : S ≠ T) :
    ∫ z, slotProd F z * slotProd H z ∂(Measure.pi K) = 0 := by
  have key : (∃ k, k ∈ S ∧ k ∉ T) ∨ ∃ k, k ∈ T ∧ k ∉ S := by
    by_contra h
    push Not at h
    exact hST (Finset.Subset.antisymm h.1 h.2)
  rcases key with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · exact integral_slotProd_mul_eq_zero K k (hF.centred k h1)
      (hH.one k h2 fun h => hF.base (h ▸ h1))
  · have := integral_slotProd_mul_eq_zero K (F := H) (H := F) k (hH.centred k h1)
      (hF.one k h2 fun h => hH.base (h ▸ h1))
    simpa only [mul_comm] using this

/-! ### The families of the three kinds of terms -/

/-- The family of `g i (z i)`. -/
private def fam₁ (g : Fin (m + 1) → Z → ℝ) (i l : Fin (m + 1)) : Z → ℝ :=
  if l = i then g i else fun _ => 1

/-- The family of the terms with two steps. -/
private noncomputable def fam₂ (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ)
    (i j l : Fin (m + 1)) : Z → ℝ :=
  if l = i then g i else if l = j then fun z => (ρ i z - q z) / ρ j z else fun _ => 1

/-- The family of the terms with three steps. -/
private noncomputable def fam₃ (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ)
    (i₀ i j k l : Fin (m + 1)) : Z → ℝ :=
  if l = i then g i else if l = j then fun z => (ρ i z - q z) / ρ j z
  else if l = k then fun z => (ρ j z - q z) / ρ k z
  else if l = i₀ then fun z => ρ k z / q z else fun _ => 1

omit [MeasurableSpace Z] in
private lemma slotProd_fam₁ (i : Fin (m + 1)) (z : Fin (m + 1) → Z) :
    slotProd (fam₁ g i) z = g i (z i) := by
  rw [slotProd, Finset.prod_eq_single i]
  · simp [fam₁]
  · intro k _ hk; simp [fam₁, hk]
  · simp

omit [MeasurableSpace Z] in
private lemma slotProd_fam₂ {i j : Fin (m + 1)} (hij : j ≠ i) (z : Fin (m + 1) → Z) :
    slotProd (fam₂ ρ g q i j) z = g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) := by
  rw [slotProd, ← Finset.prod_subset (Finset.subset_univ {i, j}), Finset.prod_pair hij.symm]
  · simp [fam₂, hij]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [fam₂, hk.1, hk.2]

/-- The product over the slots `i`, `j`, `k`, `i₀`. -/
private lemma prod_four {i j k : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀) (hk : k ≠ i₀)
    (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) (f : Fin (m + 1) → ℝ)
    (hf : ∀ l, l ≠ i → l ≠ j → l ≠ k → l ≠ i₀ → f l = 1) :
    ∏ l, f l = f i * (f j * (f k * f i₀)) := by
  rw [← Finset.prod_subset (Finset.subset_univ {i, j, k, i₀}),
    Finset.prod_insert (by simp [hij.symm, hik.symm, hi]),
    Finset.prod_insert (by simp [hjk.symm, hj]), Finset.prod_pair hk]
  intro l _ hl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact hf l hl.1 hl.2.1 hl.2.2.1 hl.2.2.2

omit [MeasurableSpace Z] in
private lemma slotProd_fam₃ {i j k : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀) (hk : k ≠ i₀)
    (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) (z : Fin (m + 1) → Z) :
    slotProd (fam₃ ρ g q i₀ i j k) z = g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j))
      * ((ρ j (z k) - q (z k)) / ρ k (z k)) * (ρ k (z i₀) / q (z i₀)) := by
  rw [slotProd, prod_four hi hj hk hij hik hjk]
  · simp [fam₃, hij, hik, hjk, hi.symm, hj.symm, hk.symm, mul_assoc]
  · intro l h1 h2 h3 h4
    simp [fam₃, h1, h2, h3, h4]

omit [IsProbabilityMeasure Q] in
private lemma isSlotTerm_fam₁ (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) {i : Fin (m + 1)} (hi : i ≠ i₀) :
    IsSlotTerm (slotLaws Q ρ i₀ q) i₀ (fam₁ g i) {i} where
  bdd l := by
    unfold fam₁
    split_ifs
    · exact ⟨hg i, C, hgC i⟩
    · exact isBdd_one
  base := by simpa using hi.symm
  centred l hl := by
    obtain rfl := Finset.mem_singleton.1 hl
    simpa only [fam₁, ite_true] using integral_g_slotLaws (q := q) hγ hρ hg0 hi
  one l hl _ := by simp [fam₁, Finset.mem_singleton.not.1 hl]

private lemma isSlotTerm_fam₂ (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) {i j : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀)
    (hij : j ≠ i) :
    IsSlotTerm (slotLaws Q ρ i₀ q) i₀ (fam₂ ρ g q i j) {i, j} where
  bdd l := by
    unfold fam₂
    split_ifs
    · exact ⟨hg i, C, hgC i⟩
    · exact isBdd_div hγ ((hρ i).meas.sub hq.meas) (abs_sub_le hγ (hρ i) hq) (hρ j)
    · exact isBdd_one
  base := by simp [hi.symm, hj.symm]
  centred l hl := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simpa only [fam₂, ite_true] using integral_g_slotLaws (q := q) hγ hρ hg0 hi
    · simp only [fam₂, ite_eq_right hij, ite_true, slotLaws, Function.update_of_ne hj]
      exact integral_sub_div_densLaw hγ (hρ i) hq (hρ l)
  one l hl _ := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [fam₂, hl.1, hl.2]

private lemma isSlotTerm_fam₃ (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) {i j k : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀)
    (hk : k ≠ i₀) (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) :
    IsSlotTerm (slotLaws Q ρ i₀ q) i₀ (fam₃ ρ g q i₀ i j k) {i, j, k} where
  bdd l := by
    unfold fam₃
    split_ifs
    · exact ⟨hg i, C, hgC i⟩
    · exact isBdd_div hγ ((hρ i).meas.sub hq.meas) (abs_sub_le hγ (hρ i) hq) (hρ j)
    · exact isBdd_div hγ ((hρ j).meas.sub hq.meas) (abs_sub_le hγ (hρ j) hq) (hρ k)
    · refine isBdd_div hγ (hρ k).meas (D := e * γ) (fun z => ?_) hq
      rw [abs_of_pos (hγ.trans_le ((hρ k).lower z))]; exact (hρ k).upper z
    · exact isBdd_one
  base := by simp [hi.symm, hj.symm, hk.symm]
  centred l hl := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simpa only [fam₃, ite_true] using integral_g_slotLaws (q := q) hγ hρ hg0 hi
    · simp only [fam₃, ite_eq_right hij, ite_true, slotLaws, Function.update_of_ne hj]
      exact integral_sub_div_densLaw hγ (hρ i) hq (hρ l)
    · simp only [fam₃, ite_eq_right hik, ite_eq_right hjk, ite_true, slotLaws,
        Function.update_of_ne hk]
      exact integral_sub_div_densLaw hγ (hρ j) hq (hρ l)
  one l hl h0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [fam₃, hl.1, hl.2.1, hl.2.2, h0]

/-! ### The mean squares of the terms -/

omit [IsProbabilityMeasure Q] in
private lemma integral_g_sq (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) {i : Fin (m + 1)}
    (hi : i ≠ i₀) :
    ∫ z, g i z * g i z ∂(slotLaws Q ρ i₀ q i) = ∫ z, g i z ^ 2 * ρ i z ∂Q := by
  rw [slotLaws, Function.update_of_ne hi, integral_densLaw (hρ i) hγ]
  simp only [sq]

private lemma ratioChi_nonneg (he : 1 ≤ e) : 0 ≤ ratioChi e := by
  have : 0 < e + 1 := by linarith
  unfold ratioChi; positivity

private lemma integral_fam₁_sq (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) {i : Fin (m + 1)} (hi : i ≠ i₀) :
    ∫ z, slotProd (fam₁ g i) z * slotProd (fam₁ g i) z ∂(Measure.pi (slotLaws Q ρ i₀ q))
      = ∫ z, g i z ^ 2 * ρ i z ∂Q := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  rw [integral_slotProd_mul, Finset.prod_eq_single i]
  · simp only [fam₁, ite_true]
    exact integral_g_sq hγ hρ hi
  · intro k _ hk; simp [fam₁, hk]
  · simp

private lemma integral_fam₂_sq_le (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ) {i j : Fin (m + 1)}
    (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : j ≠ i) :
    ∫ z, slotProd (fam₂ ρ g q i j) z * slotProd (fam₂ ρ g q i j) z
        ∂(Measure.pi (slotLaws Q ρ i₀ q))
      ≤ (∫ z, g i z ^ 2 * ρ i z ∂Q) * ratioChi e := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  have hv : 0 ≤ ∫ z, g i z ^ 2 * ρ i z ∂Q := integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (hγ.le.trans ((hρ i).lower z))
  rw [integral_slotProd_mul, ← Finset.prod_subset (Finset.subset_univ {i, j}),
    Finset.prod_pair hij.symm]
  · simp only [fam₂, ite_eq_right hij, ite_true]
    rw [integral_g_sq hγ hρ hi, slotLaws, Function.update_of_ne hj]
    exact mul_le_mul_of_nonneg_left (integral_sub_div_sq_le he hγ (hρ i) hq (hρ j)) hv
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [fam₂, hk.1, hk.2]

private lemma integral_fam₃_sq_le (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ) {i j k : Fin (m + 1)}
    (hi : i ≠ i₀) (hj : j ≠ i₀) (hk : k ≠ i₀) (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) :
    ∫ z, slotProd (fam₃ ρ g q i₀ i j k) z * slotProd (fam₃ ρ g q i₀ i j k) z
        ∂(Measure.pi (slotLaws Q ρ i₀ q))
      ≤ (∫ z, g i z ^ 2 * ρ i z ∂Q) * (ratioChi e * (ratioChi e * e)) := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  have hv : 0 ≤ ∫ z, g i z ^ 2 * ρ i z ∂Q := integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (hγ.le.trans ((hρ i).lower z))
  have hL := ratioChi_nonneg he
  rw [integral_slotProd_mul, prod_four hi hj hk hij hik hjk]
  · have e1 : ∫ z, fam₃ ρ g q i₀ i j k i z * fam₃ ρ g q i₀ i j k i z ∂(slotLaws Q ρ i₀ q i)
        = ∫ z, g i z ^ 2 * ρ i z ∂Q := by
      simp only [fam₃, ite_true]; exact integral_g_sq hγ hρ hi
    have e2 : ∫ z, fam₃ ρ g q i₀ i j k j z * fam₃ ρ g q i₀ i j k j z ∂(slotLaws Q ρ i₀ q j)
        ≤ ratioChi e := by
      simp only [fam₃, ite_eq_right hij, ite_true, slotLaws, Function.update_of_ne hj]
      exact integral_sub_div_sq_le he hγ (hρ i) hq (hρ j)
    have e3 : ∫ z, fam₃ ρ g q i₀ i j k k z * fam₃ ρ g q i₀ i j k k z ∂(slotLaws Q ρ i₀ q k)
        ≤ ratioChi e := by
      simp only [fam₃, ite_eq_right hik, ite_eq_right hjk, ite_true, slotLaws,
        Function.update_of_ne hk]
      exact integral_sub_div_sq_le he hγ (hρ j) hq (hρ k)
    have e4 : ∫ z, fam₃ ρ g q i₀ i j k i₀ z * fam₃ ρ g q i₀ i j k i₀ z ∂(slotLaws Q ρ i₀ q i₀)
        ≤ e := by
      simp only [fam₃, ite_eq_right hi.symm, ite_eq_right hj.symm, ite_eq_right hk.symm, ite_true,
        slotLaws, Function.update_self]
      exact integral_div_sq_le hγ (hρ k) hq he
    rw [e1]
    have h0 : ∀ l, 0 ≤ ∫ z, fam₃ ρ g q i₀ i j k l z * fam₃ ρ g q i₀ i j k l z
        ∂(slotLaws Q ρ i₀ q l) := fun l => integral_nonneg fun z => mul_self_nonneg _
    exact mul_le_mul_of_nonneg_left (mul_le_mul e2 (mul_le_mul e3 e4 (h0 _) hL)
      (mul_nonneg (h0 _) (h0 _)) hL) hv
  · intro l h1 h2 h3 h4
    have h5 : fam₃ ρ g q i₀ i j k l = fun _ => 1 := by simp [fam₃, h1, h2, h3, h4]
    rw [h5]; simp

/-! ### The index sets -/

/-- The pairs of different users of `S`. -/
private def pairs (S : Finset (Fin (m + 1))) : Finset ((_ : Fin (m + 1)) × Fin (m + 1)) :=
  S.sigma fun i => S.erase i

/-- The triples of different users of `S`. -/
private def triples (S : Finset (Fin (m + 1))) :
    Finset ((_ : Fin (m + 1)) × (_ : Fin (m + 1)) × Fin (m + 1)) :=
  S.sigma fun i => (S.erase i).sigma fun j => (S.erase i).erase j

private lemma mem_pairs {S : Finset (Fin (m + 1))} {p : (_ : Fin (m + 1)) × Fin (m + 1)} :
    p ∈ pairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.2 ≠ p.1 := by
  simp only [pairs, Finset.mem_sigma, Finset.mem_erase]; tauto

private lemma mem_triples {S : Finset (Fin (m + 1))}
    {p : (_ : Fin (m + 1)) × (_ : Fin (m + 1)) × Fin (m + 1)} :
    p ∈ triples S ↔ p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S ∧ p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1
      ∧ p.2.2 ≠ p.2.1 := by
  simp only [triples, Finset.mem_sigma, Finset.mem_erase]; tauto

private lemma card_pairs (S : Finset (Fin (m + 1))) : (pairs S).card = S.card * (S.card - 1) := by
  rw [pairs, Finset.card_sigma, Finset.sum_congr rfl fun i hi => Finset.card_erase_of_mem hi,
    Finset.sum_const, smul_eq_mul]

private lemma card_triples (S : Finset (Fin (m + 1))) :
    (triples S).card = S.card * ((S.card - 1) * (S.card - 1 - 1)) := by
  rw [triples, Finset.card_sigma]
  have h : ∀ i ∈ S, ((S.erase i).sigma fun j => (S.erase i).erase j).card
      = (S.card - 1) * (S.card - 1 - 1) := fun i hi => by
    have := card_pairs (S.erase i)
    rwa [pairs, Finset.card_erase_of_mem hi] at this
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

/-- At most two pairs have the same support. -/
private lemma card_pairs_class (S : Finset (Fin (m + 1)))
    {p : (_ : Fin (m + 1)) × Fin (m + 1)} (hp : p ∈ pairs S) :
    ((pairs S).filter fun p' => ({p'.1, p'.2} : Finset (Fin (m + 1))) = {p.1, p.2}).card ≤ 2 := by
  obtain ⟨_, _, h⟩ := mem_pairs.1 hp
  set U : Finset (Fin (m + 1)) := {p.1, p.2} with hU
  have hc : U.card = 2 := Finset.card_pair h.symm
  calc _ ≤ (pairs U).card := Finset.card_le_card fun p' hp' => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp'
        rw [mem_pairs, ← h2]
        exact ⟨by simp, by simp, (mem_pairs.1 h1).2.2⟩
    _ = 2 := by rw [card_pairs, hc]

/-- At most six triples have the same support. -/
private lemma card_triples_class (S : Finset (Fin (m + 1)))
    {p : (_ : Fin (m + 1)) × (_ : Fin (m + 1)) × Fin (m + 1)} (hp : p ∈ triples S) :
    ((triples S).filter fun p' =>
      ({p'.1, p'.2.1, p'.2.2} : Finset (Fin (m + 1))) = {p.1, p.2.1, p.2.2}).card ≤ 6 := by
  obtain ⟨_, _, _, h1, h2, h3⟩ := mem_triples.1 hp
  set U : Finset (Fin (m + 1)) := {p.1, p.2.1, p.2.2} with hU
  have hc : U.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, h1.symm, h2.symm, h3.symm, hU⟩
  calc _ ≤ (triples U).card := Finset.card_le_card fun p' hp' => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp'
        rw [mem_triples, ← h2]
        exact ⟨by simp, by simp, by simp, (mem_triples.1 h1).2.2.2⟩
    _ = 6 := by rw [card_triples, hc]

/-- **The second moment of the score.** -/
theorem integral_chainScore_sq_le (hm : 3 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ)
    (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) :
    ∫ z, chainScore ρ g q i₀ z ^ 2 ∂(Measure.pi (slotLaws Q ρ i₀ q))
      ≤ (∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / m ^ 2 * (1 + chainError e m) := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  set P := Measure.pi (slotLaws Q ρ i₀ q) with hP
  change _ ≤ (∑ i ∈ others i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / m ^ 2 * (1 + chainError e m)
  set S := others i₀ with hS
  set v : Fin (m + 1) → ℝ := fun i => ∫ z, g i z ^ 2 * ρ i z ∂Q with hv
  have hSne : ∀ {i}, i ∈ S → i ≠ i₀ := fun hi => (Finset.mem_erase.1 hi).1
  have hSc : S.card = m := by
    rw [hS, others, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  -- the three kinds of terms
  set A : Fin (m + 1) → (Fin (m + 1) → Z) → ℝ := fun i => slotProd (fam₁ g i) with hA
  set B : (_ : Fin (m + 1)) × Fin (m + 1) → (Fin (m + 1) → Z) → ℝ :=
    fun p => slotProd (fam₂ ρ g q p.1 p.2) with hB
  set D : (_ : Fin (m + 1)) × (_ : Fin (m + 1)) × Fin (m + 1) → (Fin (m + 1) → Z) → ℝ :=
    fun p => slotProd (fam₃ ρ g q i₀ p.1 p.2.1 p.2.2) with hD
  have tA : ∀ i ∈ S, IsSlotTerm (slotLaws Q ρ i₀ q) i₀ (fam₁ g i) {i} := fun i hi =>
    isSlotTerm_fam₁ hγ hρ hg hgC hg0 (hSne hi)
  have tB : ∀ p ∈ pairs S,
      IsSlotTerm (slotLaws Q ρ i₀ q) i₀ (fam₂ ρ g q p.1 p.2) {p.1, p.2} := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
    exact isSlotTerm_fam₂ hγ hρ hq hg hgC hg0 (hSne h1) (hSne h2) h3
  have tD : ∀ p ∈ triples S, IsSlotTerm (slotLaws Q ρ i₀ q) i₀
      (fam₃ ρ g q i₀ p.1 p.2.1 p.2.2) {p.1, p.2.1, p.2.2} := fun p hp => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_triples.1 hp
    exact isSlotTerm_fam₃ hγ hρ hq hg hgC hg0 (hSne h1) (hSne h2) (hSne h3) h4 h5 h6
  have cB : ∀ p ∈ pairs S, ({p.1, p.2} : Finset (Fin (m + 1))).card = 2 := fun p hp =>
    Finset.card_pair (mem_pairs.1 hp).2.2.symm
  have cD : ∀ p ∈ triples S, ({p.1, p.2.1, p.2.2} : Finset (Fin (m + 1))).card = 3 :=
    fun p hp => by
      obtain ⟨_, _, _, h4, h5, h6⟩ := mem_triples.1 hp
      exact Finset.card_eq_three.2 ⟨_, _, _, h4.symm, h5.symm, h6.symm, rfl⟩
  -- the products are integrable
  have iAA : ∀ i ∈ S, ∀ i' ∈ S, Integrable (fun z => A i z * A i' z) P := fun i hi i' hi' =>
    integrable_slotProd_mul _ (tA i hi).bdd (tA i' hi').bdd
  have iAB : ∀ i ∈ S, ∀ p ∈ pairs S, Integrable (fun z => A i z * B p z) P := fun i hi p hp =>
    integrable_slotProd_mul _ (tA i hi).bdd (tB p hp).bdd
  have iAD : ∀ i ∈ S, ∀ p ∈ triples S, Integrable (fun z => A i z * D p z) P := fun i hi p hp =>
    integrable_slotProd_mul _ (tA i hi).bdd (tD p hp).bdd
  have iBB : ∀ p ∈ pairs S, ∀ p' ∈ pairs S, Integrable (fun z => B p z * B p' z) P :=
    fun p hp p' hp' => integrable_slotProd_mul _ (tB p hp).bdd (tB p' hp').bdd
  have iBD : ∀ p ∈ pairs S, ∀ p' ∈ triples S, Integrable (fun z => B p z * D p' z) P :=
    fun p hp p' hp' => integrable_slotProd_mul _ (tB p hp).bdd (tD p' hp').bdd
  have iDD : ∀ p ∈ triples S, ∀ p' ∈ triples S, Integrable (fun z => D p z * D p' z) P :=
    fun p hp p' hp' => integrable_slotProd_mul _ (tD p hp).bdd (tD p' hp').bdd
  have jAA := (integral_sum_mul_sum S S A A iAA).1
  obtain ⟨jAB, eAB⟩ := integral_sum_mul_sum S (pairs S) A B iAB
  obtain ⟨jAD, eAD⟩ := integral_sum_mul_sum S (triples S) A D iAD
  have jBB := (integral_sum_mul_sum (pairs S) (pairs S) B B iBB).1
  obtain ⟨jBD, eBD⟩ := integral_sum_mul_sum (pairs S) (triples S) B D iBD
  have jDD := (integral_sum_mul_sum (triples S) (triples S) D D iDD).1
  -- terms of different order are orthogonal
  have zAB : ∫ z, (∑ i ∈ S, A i z) * ∑ p ∈ pairs S, B p z ∂P = 0 := by
    rw [eAB]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun p hp =>
      (tA i hi).orth (tB p hp) fun h => ?_
    have := cB p hp
    rw [← h, Finset.card_singleton] at this
    omega
  have zAD : ∫ z, (∑ i ∈ S, A i z) * ∑ p ∈ triples S, D p z ∂P = 0 := by
    rw [eAD]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun p hp =>
      (tA i hi).orth (tD p hp) fun h => ?_
    have := cD p hp
    rw [← h, Finset.card_singleton] at this
    omega
  have zBD : ∫ z, (∑ p ∈ pairs S, B p z) * ∑ p ∈ triples S, D p z ∂P = 0 := by
    rw [eBD]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' =>
      (tB p hp).orth (tD p' hp') fun h => ?_
    have := cD p' hp'
    rw [← h, cB p hp] at this
    omega
  -- casts
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm2 : ((m - 1 - 1 : ℕ) : ℝ) = m - 2 := by
    rw [Nat.cast_sub (by omega), hm1, Nat.cast_one]; ring
  -- the three mean squares
  have bA : ∫ z, (∑ i ∈ S, A i z) * ∑ i ∈ S, A i z ∂P ≤ ∑ i ∈ S, v i := by
    refine (integral_sum_mul_sum_le_class S A (fun i => ({i} : Finset (Fin (m + 1)))) 1 iAA
      (fun i hi i' hi' h => (tA i hi).orth (tA i' hi') h) fun i hi => ?_).trans ?_
    · refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.singleton_injective (Finset.mem_filter.1 ha).2,
        Finset.singleton_injective (Finset.mem_filter.1 hb).2]
    · rw [Nat.cast_one, one_mul]
      exact (Finset.sum_congr rfl fun i hi => integral_fam₁_sq hγ hρ hq (hSne hi)).le
  have bB : ∫ z, (∑ p ∈ pairs S, B p z) * ∑ p ∈ pairs S, B p z ∂P
      ≤ 2 * ((m - 1) * ratioChi e * ∑ i ∈ S, v i) := by
    refine (integral_sum_mul_sum_le_class (pairs S) B
      (fun p => ({p.1, p.2} : Finset (Fin (m + 1)))) 2 iBB
      (fun p hp p' hp' h => (tB p hp).orth (tB p' hp') h)
      fun p hp => card_pairs_class S hp).trans ?_
    rw [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [pairs, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc _ ≤ ∑ j ∈ S.erase i, v i * ratioChi e := Finset.sum_le_sum fun j hj =>
          integral_fam₂_sq_le he hγ hρ hq (hSne hi) (hSne (Finset.mem_erase.1 hj).2)
            (Finset.mem_erase.1 hj).1
      _ = _ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, hSc, nsmul_eq_mul, hm1]; ring
  have bD : ∫ z, (∑ p ∈ triples S, D p z) * ∑ p ∈ triples S, D p z ∂P
      ≤ 6 * ((m - 1) * (m - 2) * (ratioChi e ^ 2 * e) * ∑ i ∈ S, v i) := by
    refine (integral_sum_mul_sum_le_class (triples S) D
      (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin (m + 1)))) 6 iDD
      (fun p hp p' hp' h => (tD p hp).orth (tD p' hp') h)
      fun p hp => card_triples_class S hp).trans ?_
    rw [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [triples, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc _ ≤ ∑ p ∈ pairs (S.erase i), v i * (ratioChi e * (ratioChi e * e)) :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨h1, h2, h3⟩ := mem_pairs.1 hp
            obtain ⟨h1, h1'⟩ := Finset.mem_erase.1 h1
            obtain ⟨h2, h2'⟩ := Finset.mem_erase.1 h2
            exact integral_fam₃_sq_le he hγ hρ hq (hSne hi) (hSne h1') (hSne h2') h1 h2 h3
      _ = _ := by
          rw [Finset.sum_const, card_pairs, Finset.card_erase_of_mem hi, hSc, nsmul_eq_mul,
            Nat.cast_mul, hm1, hm2]
          ring
  -- the square of the score
  have hscore : ∀ z, chainScore ρ g q i₀ z = 1 / (m : ℝ) * ∑ i ∈ S, A i z
      + 1 / ((m : ℝ) * (m - 1)) * ∑ p ∈ pairs S, B p z
      + 1 / ((m : ℝ) * (m - 1) * (m - 2)) * ∑ p ∈ triples S, D p z := by
    intro z
    have h1 : ∑ i ∈ S, A i z = ∑ i ∈ S, g i (z i) :=
      Finset.sum_congr rfl fun i _ => slotProd_fam₁ i z
    have h2 : ∑ p ∈ pairs S, B p z = ∑ i ∈ S, ∑ j ∈ S.erase i,
        g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) := by
      rw [pairs, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
        slotProd_fam₂ (Finset.mem_erase.1 hj).1 z
    have h3 : ∑ p ∈ triples S, D p z = ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
        g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * ((ρ j (z k) - q (z k)) / ρ k (z k))
          * (ρ k (z i₀) / q (z i₀)) := by
      rw [triples, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
      obtain ⟨k2, k3⟩ := Finset.mem_erase.1 k2
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
      exact slotProd_fam₃ (hSne hi) (hSne j2) (hSne k3) j1 k2 k1 z
    rw [h1, h2, h3, chainScore]
    ring
  set a : ℝ := 1 / (m : ℝ) with ha
  set b : ℝ := 1 / ((m : ℝ) * (m - 1)) with hb
  set d : ℝ := 1 / ((m : ℝ) * (m - 1) * (m - 2)) with hd
  have hexp : ∀ z, chainScore ρ g q i₀ z ^ 2
      = a ^ 2 * ((∑ i ∈ S, A i z) * ∑ i ∈ S, A i z)
        + b ^ 2 * ((∑ p ∈ pairs S, B p z) * ∑ p ∈ pairs S, B p z)
        + d ^ 2 * ((∑ p ∈ triples S, D p z) * ∑ p ∈ triples S, D p z)
        + 2 * a * b * ((∑ i ∈ S, A i z) * ∑ p ∈ pairs S, B p z)
        + 2 * a * d * ((∑ i ∈ S, A i z) * ∑ p ∈ triples S, D p z)
        + 2 * b * d * ((∑ p ∈ pairs S, B p z) * ∑ p ∈ triples S, D p z) := by
    intro z; rw [hscore]; ring
  have k1 := jAA.const_mul (a ^ 2)
  have k2 := k1.add (jBB.const_mul (b ^ 2))
  have k3 := k2.add (jDD.const_mul (d ^ 2))
  have k4 := k3.add (jAB.const_mul (2 * a * b))
  have k5 := k4.add (jAD.const_mul (2 * a * d))
  have hval : ∫ z, chainScore ρ g q i₀ z ^ 2 ∂P
      = a ^ 2 * (∫ z, (∑ i ∈ S, A i z) * ∑ i ∈ S, A i z ∂P)
        + b ^ 2 * (∫ z, (∑ p ∈ pairs S, B p z) * ∑ p ∈ pairs S, B p z ∂P)
        + d ^ 2 * (∫ z, (∑ p ∈ triples S, D p z) * ∑ p ∈ triples S, D p z ∂P) := by
    simp only [hexp]
    refine (integral_add k5 (jBD.const_mul (2 * b * d))).trans ?_
    rw [integral_const_mul, zBD, mul_zero, add_zero]
    refine (integral_add k4 (jAD.const_mul (2 * a * d))).trans ?_
    rw [integral_const_mul, zAD, mul_zero, add_zero]
    refine (integral_add k3 (jAB.const_mul (2 * a * b))).trans ?_
    rw [integral_const_mul, zAB, mul_zero, add_zero]
    refine (integral_add k2 (jDD.const_mul (d ^ 2))).trans ?_
    rw [integral_const_mul]
    congr 1
    refine (integral_add k1 (jBB.const_mul (b ^ 2))).trans ?_
    rw [integral_const_mul, integral_const_mul]
  rw [hval]
  calc _ ≤ a ^ 2 * (∑ i ∈ S, v i) + b ^ 2 * (2 * ((m - 1) * ratioChi e * ∑ i ∈ S, v i))
        + d ^ 2 * (6 * ((m - 1) * (m - 2) * (ratioChi e ^ 2 * e) * ∑ i ∈ S, v i)) := by
        gcongr
    _ = (∑ i ∈ S, v i) / m ^ 2 * (1 + chainError e m) := by
        have h0 : (m : ℝ) ≠ 0 := by linarith
        have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
        rw [chainError, ha, hb, hd]
        field_simp
        ring

end DPLean
