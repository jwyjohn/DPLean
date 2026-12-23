import DPLean.Allocation.Balanced.Defs

/-!
# The mixed moments of the conditional likelihood ratio

For `k ≥ 1` and `2k` steps, the scores are independent copies of a measurable
random variable `z` with `|z| ≤ 1`, `E[z] = E[z³] = 0`, `E[z²] = r` and
`E[z⁴] = r² + τ`. We compute the moments of `balW` and `balU` used in the
fractional moment bound.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma balCoef_zero (k : ℕ) : balCoef k 0 = 1 := by simp [balCoef]

private lemma balCoef_odd (k : ℕ) {l : ℕ} (h : ¬ Even l) : balCoef k l = 0 := by simp [balCoef, h]

private lemma balCoef_big {k l : ℕ} (h : 2 * k < l) : balCoef k l = 0 := by
  simp [balCoef, Nat.choose_eq_zero_of_lt h]

/-- The two step recurrence of the coefficients. -/
private lemma balCoef_rec {k l : ℕ} (h : l < 2 * k) :
    (2 * k - l - 1 : ℝ) * balCoef k (l + 2) = -(l + 1) * balCoef k l := by
  by_cases he : Even l
  · obtain ⟨j, rfl⟩ := he
    have hj : j < k := by omega
    have e1 : Even (j + j) := ⟨j, rfl⟩
    have e2 : Even (j + j + 2) := ⟨j + 1, by ring⟩
    have d1 : (j + j) / 2 = j := by omega
    have d2 : (j + j + 2) / 2 = j + 1 := by omega
    simp only [balCoef, e1, e2, ite_true, d1, d2]
    have c0 : ((2 * k).choose (j + j) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have c2 : ((2 * k).choose (j + j + 2) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have r1 : ((k.choose (j + 1) : ℝ)) * (j + 1) = k.choose j * (k - j) := by
      have := Nat.choose_succ_right_eq k j
      have h2 : ((k - j : ℕ) : ℝ) = k - j := by push_cast [Nat.cast_sub hj.le]; ring
      rw [← h2]; exact_mod_cast this
    have r2 : ((2 * k).choose (j + j + 1) : ℝ) * (2 * j + 1) = (2 * k).choose (j + j) * (2 * k - 2 * j) := by
      have := Nat.choose_succ_right_eq (2 * k) (j + j)
      have h2 : ((2 * k - (j + j) : ℕ) : ℝ) = 2 * k - 2 * j := by
        push_cast [Nat.cast_sub (show j + j ≤ 2 * k by omega)]; ring
      rw [← h2]
      have h3 : (2 * j + 1 : ℝ) = ((j + j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h3]; exact_mod_cast this
    have r3 : ((2 * k).choose (j + j + 2) : ℝ) * (2 * j + 2)
        = (2 * k).choose (j + j + 1) * (2 * k - 2 * j - 1) := by
      have := Nat.choose_succ_right_eq (2 * k) (j + j + 1)
      have h2 : ((2 * k - (j + j + 1) : ℕ) : ℝ) = 2 * k - 2 * j - 1 := by
        push_cast [Nat.cast_sub (show j + j + 1 ≤ 2 * k by omega)]; ring
      rw [← h2]
      have h3 : (2 * j + 2 : ℝ) = ((j + j + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h3]; exact_mod_cast this
    have hkj : (0 : ℝ) < k - j := by
      have : (j : ℝ) < k := by exact_mod_cast hj
      linarith
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hj2 : (0 : ℝ) < 2 * j + 1 := by positivity
    have q1 : (k.choose (j + 1) : ℝ) = k.choose j * (k - j) / (j + 1) := by
      field_simp; linarith
    have q2 : ((2 * k).choose (j + j) : ℝ) * ((2 * k - 2 * j) * (2 * k - 2 * j - 1))
        = (2 * k).choose (j + j + 2) * ((2 * j + 1) * (2 * j + 2)) := by
      linear_combination (-(2 * k - 2 * j - 1 : ℝ)) * r2 - (2 * j + 1 : ℝ) * r3
    rw [q1, pow_succ]
    push_cast
    field_simp
    have hkj' : (k - j : ℝ) ≠ 0 := hkj.ne'
    linear_combination (-(k.choose j : ℝ) / 2) * q2
  · have : ¬ Even (l + 2) := by simpa [Nat.even_add] using he
    simp [balCoef_odd, he, this]

open Polynomial in
/-- The signed count `[y ^ k] (y - 1) ^ l (y + 1) ^ (2 k - l)`. -/
private lemma coeff_signs {k : ℕ} (hk : 1 ≤ k) : ∀ l ≤ 2 * k,
    ((X - 1 : ℝ[X]) ^ l * (X + 1) ^ (2 * k - l)).coeff k = ((2 * k).choose k : ℝ) * balCoef k l := by
  intro l
  induction l using Nat.twoStepInduction with
  | zero => intro _; simp [balCoef_zero, coeff_X_add_one_pow]
  | one =>
    intro _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : ¬ Even 1 := by decide
    rw [balCoef_odd _ this, pow_one, sub_mul, coeff_sub, coeff_X_mul, one_mul,
      coeff_X_add_one_pow, coeff_X_add_one_pow, mul_zero, sub_eq_zero]
    have : 2 * (m + 1) - 1 = m + (m + 1) := by omega
    rw [this, Nat.choose_symm_add]
  | more l ih _ =>
    intro hl
    have ih := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, 2 * k = l + 2 + m := ⟨2 * k - (l + 2), by omega⟩
    have hR := balCoef_rec (k := k) (l := l) (by omega)
    have hm' : (2 * k : ℝ) = l + 2 + m := by exact_mod_cast hm
    have e1 : 2 * k - l = m + 2 := by omega
    have e2 : 2 * k - (l + 2) = m := by omega
    rw [e1] at ih
    rw [e2]
    set q : ℝ[X] := (X - 1) ^ (l + 1) * (X + 1) ^ (m + 1) with hq
    have hd : derivative q = C (l + 1 : ℝ) * ((X - 1) ^ l * (X + 1) ^ (m + 1))
        + C (m + 1 : ℝ) * ((X - 1) ^ (l + 1) * (X + 1) ^ m) := by
      rw [hq, derivative_mul, derivative_pow_succ, derivative_pow_succ]
      simp only [derivative_sub, derivative_add, derivative_X, derivative_one]
      ring
    have key : C (l + 1 : ℝ) * ((X - 1) ^ l * (X + 1) ^ (m + 2))
        + C (m + 1 : ℝ) * ((X - 1) ^ (l + 2) * (X + 1) ^ m)
        = 2 * (derivative q * X) - C (2 * k : ℝ) * q := by
      rw [hd, hq, hm']
      simp only [C_add, C_1, map_natCast, map_ofNat]
      ring
    have hc := congrArg (fun p => coeff p k) key
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h2 : (2 : ℝ[X]) = C 2 := rfl
    simp only [coeff_add, coeff_sub, coeff_C_mul, h2, coeff_mul_X, coeff_derivative] at hc
    rw [ih] at hc
    have hne : (m + 1 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    push_cast at hc hR hm' ⊢
    have h4 : (2 * (j + 1) - l - 1 : ℝ) = m + 1 := by linarith
    rw [h4] at hR
    linear_combination hc - ((2 * (j + 1)).choose (j + 1) : ℝ) * hR

/-- `balW` is the mean of `∏ (1 ± z i)` over the balanced signs. -/
theorem balW_eq_average {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) (z : ι → ℝ) :
    balW k z = ((2 * k).choose k : ℝ)⁻¹
      * ∑ S ∈ powersetCard k (univ : Finset ι), ∏ i, (if i ∈ S then 1 + z i else 1 - z i) := by
  have hc : ((2 * k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  -- the signed count for a fixed set `A`
  have count : ∀ A : Finset ι, ∑ S ∈ powersetCard k (univ : Finset ι),
      ∏ i ∈ A, (if i ∈ S then (1 : ℝ) else -1) = ((2 * k).choose k : ℝ) * balCoef k #A := by
    intro A
    have hA : #A ≤ 2 * k := hι ▸ card_le_univ A
    rw [← coeff_signs hk _ hA]
    have h1 : (Polynomial.X - 1 : Polynomial ℝ) ^ #A * (Polynomial.X + 1) ^ (2 * k - #A)
        = ∏ i : ι, (Polynomial.X + Polynomial.C (if i ∈ A then (-1 : ℝ) else 1)) := by
      rw [← prod_mul_prod_compl A, prod_congr rfl (g := fun _ => (Polynomial.X - 1 : Polynomial ℝ)),
        prod_congr rfl (s₁ := Aᶜ) (g := fun _ => (Polynomial.X + 1 : Polynomial ℝ))]
      · simp [card_compl, hι]
      · intro i hi; simp [mem_compl.1 hi]
      · intro i hi; simp [hi, sub_eq_add_neg]
    rw [h1, prod_add, Polynomial.finsetSum_coeff]
    rw [powerset_univ, ← sum_filter_add_sum_filter_not univ (fun S : Finset ι => #S = k)]
    rw [sum_eq_zero (s := univ.filter fun S : Finset ι => ¬ #S = k), add_zero]
    · have : univ.filter (fun S : Finset ι => #S = k) = powersetCard k univ := by
        ext S; simp [mem_powersetCard]
      rw [this]
      refine sum_congr rfl fun S hS => ?_
      have hS := (mem_powersetCard.1 hS).2
      rw [prod_const, ← map_prod, hS, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl]
      simp only [tsub_self, Polynomial.coeff_C_zero]
      rw [prod_ite, prod_ite, prod_const_one, prod_const_one, one_mul, mul_one]
      congr 1
      ext i
      simp [and_comm]
    · intro S hS
      have hS : #S ≠ k := by simpa using hS
      rw [prod_const, ← map_prod, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
        ite_eq_right (Ne.symm hS), zero_mul]
  have expand : ∀ S : Finset ι, ∏ i, (if i ∈ S then 1 + z i else 1 - z i)
      = ∑ A : Finset ι, (∏ i ∈ A, z i) * ∏ i ∈ A, (if i ∈ S then (1 : ℝ) else -1) := by
    intro S
    rw [prod_congr rfl (g := fun i => 1 + z i * (if i ∈ S then (1 : ℝ) else -1)), prod_one_add,
      powerset_univ]
    · exact sum_congr rfl fun A _ => prod_mul_distrib
    · intro i _; split_ifs <;> ring
  simp_rw [expand]
  rw [sum_comm, balW, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum, count]
  ring

/-- The orthogonal functions `1, y, y² - r` of one score. -/
private noncomputable def orth (r y : ℝ) : Fin 3 → ℝ := ![1, y, y ^ 2 - r]

/-- The number of coordinates of type `j`. -/
private def cnt (t : ι → Fin 3) (j : Fin 3) : ℕ := #{i | t i = j}

/-- The combination `∑ t, a (cnt t 1) (cnt t 2) ∏ i, orth r (z i) (t i)`. -/
private noncomputable def comb (a : ℕ → ℕ → ℝ) (r : ℝ) (z : ι → ℝ) : ℝ :=
  ∑ t : ι → Fin 3, a (cnt t 1) (cnt t 2) * ∏ i, orth r (z i) (t i)

omit [DecidableEq ι] in
private lemma prod_cnt {M : Type*} [CommMonoid M] (f : Fin 3 → M) (t : ι → Fin 3) :
    ∏ i, f (t i) = f 0 ^ cnt t 0 * f 1 ^ cnt t 1 * f 2 ^ cnt t 2 := by
  rw [← Finset.prod_fiberwise' univ t f, Fin.prod_univ_three]
  simp only [prod_const, cnt]

omit [DecidableEq ι] in
private lemma cnt_add (t : ι → Fin 3) : cnt t 0 + cnt t 1 + cnt t 2 = Fintype.card ι := by
  have := Finset.card_eq_sum_card_fiberwise (f := t) (s := univ) (t := univ) (by simp)
  rw [Fin.sum_univ_three] at this
  simpa [cnt] using this.symm

/-- Counting the assignments by the numbers of types `1` and `2`. -/
private lemma sum_cnt (f : ℕ → ℕ → ℝ) :
    ∑ t : ι → Fin 3, f (cnt t 1) (cnt t 2) = ∑ l ∈ range (Fintype.card ι + 1),
      ((Fintype.card ι).choose l : ℝ) * ∑ b ∈ range (Fintype.card ι - l + 1),
        ((Fintype.card ι - l).choose b : ℝ) * f l b := by
  have h1 : ∑ t : ι → Fin 3, f (cnt t 1) (cnt t 2)
      = ∑ A ∈ (univ : Finset ι).powerset, ∑ B ∈ (Aᶜ).powerset, f #A #B := by
    rw [sum_sigma']
    refine sum_bij' (fun t _ => ⟨univ.filter fun i => t i = 1, univ.filter fun i => t i = 2⟩)
      (fun p _ i => if i ∈ p.1 then 1 else if i ∈ p.2 then 2 else 0) ?_ ?_ ?_ ?_ ?_
    · intro t _
      simp only [mem_sigma, mem_powerset, subset_univ, true_and]
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_compl] at hi ⊢
      simp [hi]
    · intro p _; exact mem_univ _
    · intro t _
      funext i
      simp only [mem_filter, mem_univ, true_and]
      generalize t i = j
      fin_cases j <;> simp
    · rintro ⟨A, B⟩ hp
      simp only [mem_sigma, mem_powerset, subset_univ, true_and] at hp
      have h : ∀ i, i ∈ B → i ∉ A := fun i hi => mem_compl.1 (hp hi)
      simp only [Sigma.mk.injEq, heq_eq_eq]
      constructor
      · ext i
        by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
      · ext i
        by_cases hB : i ∈ B
        · simp [h i hB, hB]
        · by_cases hA : i ∈ A <;> simp [hA, hB]
    · intro t _; rfl
  rw [h1]
  have h2 : ∀ A : Finset ι, ∑ B ∈ (Aᶜ).powerset, f #A #B
      = ∑ b ∈ range (Fintype.card ι - #A + 1), ((Fintype.card ι - #A).choose b : ℝ) * f #A b := by
    intro A
    rw [sum_powerset_apply_card (fun b => f #A b), card_compl]
    simp [nsmul_eq_mul]
  simp_rw [h2]
  rw [sum_powerset_apply_card (fun l => ∑ b ∈ range (Fintype.card ι - l + 1),
    ((Fintype.card ι - l).choose b : ℝ) * f l b)]
  simp [nsmul_eq_mul]

section integral

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {z : Ω → ℝ}

private lemma bdd_integrable {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

private lemma pow_integrable (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) (m : ℕ) :
    Integrable (fun x => z x ^ m) ν :=
  bdd_integrable (hz.pow_const m) 1 fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hz1 x)

private lemma orth_mul_integrable (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) (r : ℝ)
    (i j : Fin 3) : Integrable (fun x => orth r (z x) i * orth r (z x) j) ν := by
  have p := fun m => pow_integrable (ν := ν) hz hz1 m
  have p1 : Integrable z ν := by simpa using p 1
  have e1 : ∀ x, z x * (z x ^ 2 - r) = z x ^ 3 - r * z x := fun x => by ring
  have e2 : ∀ x, (z x ^ 2 - r) * z x = z x ^ 3 - r * z x := fun x => by ring
  have e3 : ∀ x, (z x ^ 2 - r) * (z x ^ 2 - r) = z x ^ 4 - 2 * r * z x ^ 2 + r ^ 2 :=
    fun x => by ring
  have e4 : ∀ x, z x * z x = z x ^ 2 := fun x => by ring
  fin_cases i <;> fin_cases j <;> simp [orth, e1, e2, e3, e4]
  · exact p1
  · exact (p 2).sub (integrable_const _)
  · exact p1
  · exact p 2
  · exact (p 3).sub (p1.const_mul _)
  · exact (p 2).sub (integrable_const _)
  · exact (p 3).sub (p1.const_mul _)
  · exact (p 4).sub ((p 2).const_mul _)

/-- Orthogonality in one coordinate. -/
private lemma orth_integral (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) {r τ : ℝ}
    (m1 : ∫ x, z x ∂ν = 0) (m2 : ∫ x, z x ^ 2 ∂ν = r) (m3 : ∫ x, z x ^ 3 ∂ν = 0)
    (m4 : ∫ x, z x ^ 4 ∂ν = r ^ 2 + τ) (i j : Fin 3) :
    ∫ x, orth r (z x) i * orth r (z x) j ∂ν
      = if i = j then (![1, r, τ] : Fin 3 → ℝ) i else 0 := by
  have p := fun m => pow_integrable (ν := ν) hz hz1 m
  have p1 : Integrable z ν := by simpa using p 1
  have e1 : ∀ x, z x * (z x ^ 2 - r) = z x ^ 3 - r * z x := fun x => by ring
  have e2 : ∀ x, (z x ^ 2 - r) * z x = z x ^ 3 - r * z x := fun x => by ring
  have e3 : ∀ x, (z x ^ 2 - r) * (z x ^ 2 - r) = z x ^ 4 - 2 * r * z x ^ 2 + r ^ 2 :=
    fun x => by ring
  have e4 : ∀ x, z x * z x = z x ^ 2 := fun x => by ring
  have i2 : ∫ x, (z x ^ 2 - r) ∂ν = 0 := by
    rw [integral_sub (p 2) (integrable_const _), m2]; simp
  have i3 : ∫ x, (z x ^ 3 - r * z x) ∂ν = 0 := by
    rw [integral_sub (p 3) (p1.const_mul _), integral_const_mul, m3, m1]; simp
  have i4 : ∫ x, (z x ^ 4 - 2 * r * z x ^ 2 + r ^ 2) ∂ν = τ := by
    have h : Integrable (fun x => z x ^ 4 - 2 * r * z x ^ 2) ν := (p 4).sub ((p 2).const_mul _)
    rw [integral_add h (integrable_const _), integral_sub (p 4) ((p 2).const_mul _), integral_const_mul, m4, m2]
    simp; ring
  fin_cases i <;> fin_cases j <;> simp [orth, e1, e2, e3, e4, m1, m2, i2, i3, i4]

/-- Parseval for the combinations `comb`. -/
private lemma integral_comb_mul (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) {r τ : ℝ}
    (m1 : ∫ x, z x ∂ν = 0) (m2 : ∫ x, z x ^ 2 ∂ν = r) (m3 : ∫ x, z x ^ 3 ∂ν = 0)
    (m4 : ∫ x, z x ^ 4 ∂ν = r ^ 2 + τ) (a b : ℕ → ℕ → ℝ) :
    ∫ x, comb a r (fun i => z (x i)) * comb b r (fun i => z (x i)) ∂(Measure.pi fun _ : ι => ν)
      = ∑ l ∈ range (Fintype.card ι + 1), ((Fintype.card ι).choose l : ℝ) *
        ∑ m ∈ range (Fintype.card ι - l + 1), ((Fintype.card ι - l).choose m : ℝ)
          * (a l m * b l m * r ^ l * τ ^ m) := by
  have e : ∀ x : ι → Ω, comb a r (fun i => z (x i)) * comb b r (fun i => z (x i))
      = ∑ t : ι → Fin 3, ∑ s : ι → Fin 3, (a (cnt t 1) (cnt t 2) * b (cnt s 1) (cnt s 2)) *
        ∏ i, (orth r (z (x i)) (t i) * orth r (z (x i)) (s i)) := by
    intro x
    rw [comb, comb, sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib]; ring
  have hi : ∀ t s : ι → Fin 3, Integrable
      (fun x : ι → Ω => ∏ i, (orth r (z (x i)) (t i) * orth r (z (x i)) (s i)))
      (Measure.pi fun _ : ι => ν) := fun t s =>
    Integrable.fintype_prod (f := fun i y => orth r (z y) (t i) * orth r (z y) (s i))
      fun i => orth_mul_integrable hz hz1 r (t i) (s i)
  simp_rw [e]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => (hi t s).const_mul _]
  rw [← sum_cnt (ι := ι) fun l m => a l m * b l m * r ^ l * τ ^ m]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun s _ => (hi t s).const_mul _]
  have hv : ∀ s : ι → Fin 3, ∫ x : ι → Ω, ∏ i, (orth r (z (x i)) (t i) * orth r (z (x i)) (s i))
      ∂(Measure.pi fun _ : ι => ν) = if t = s then r ^ cnt t 1 * τ ^ cnt t 2 else 0 := by
    intro s
    rw [integral_fintype_prod_eq_prod
      (f := fun i y => orth r (z y) (t i) * orth r (z y) (s i))]
    simp_rw [orth_integral hz hz1 m1 m2 m3 m4]
    rw [Fintype.prod_ite_zero, prod_cnt]
    simp [funext_iff]
  simp_rw [integral_const_mul, hv]
  simp
  ring

end integral

section expansion

open Polynomial

/-- `∑ S, c #S ∏ i ∈ S, z i`. -/
private noncomputable def esum (c : ℕ → ℝ) (z : ι → ℝ) : ℝ := ∑ S : Finset ι, c #S * ∏ i ∈ S, z i

/-- The linear functional sending `s^l` to `c l` for `l ≤ N` and to zero for `l > N`. -/
private noncomputable def lin (c : ℕ → ℝ) (N : ℕ) (q : ℝ[X]) : ℝ :=
  ∑ l ∈ Finset.range (N + 1), q.coeff l * c l

private lemma lin_add (c : ℕ → ℝ) (N : ℕ) (p q : ℝ[X]) :
    lin c N (p + q) = lin c N p + lin c N q := by
  simp only [lin, coeff_add, add_mul, sum_add_distrib]

private lemma lin_monomial {c : ℕ → ℝ} {N : ℕ} (hc : ∀ l, N < l → c l = 0) (a : ℝ) (j : ℕ) :
    lin c N (C a * X ^ j) = a * c j := by
  simp only [lin, coeff_C_mul, coeff_X_pow]
  by_cases hj : j ≤ N
  · rw [sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · rw [hc j (by omega), mul_zero]
    refine sum_eq_zero fun l hl => ?_
    have : l ≠ j := by have := Finset.mem_range.1 hl; omega
    simp [this]

/-- The linear functional sending `s^l y^j` to `c l` when `l ≤ N` and `j = m`,
and to zero otherwise. -/
private noncomputable def fnl (c : ℕ → ℝ) (N m : ℕ) (Q : ℝ[X][X]) : ℝ := lin c N (Q.coeff m)

private lemma fnl_sum (c : ℕ → ℝ) (N m : ℕ) {α : Type*} (s : Finset α) (Q : α → ℝ[X][X]) :
    fnl c N m (∑ i ∈ s, Q i) = ∑ i ∈ s, fnl c N m (Q i) := by
  simp only [fnl, lin, finsetSum_coeff, sum_mul]
  exact sum_comm

private lemma fnl_mul_C (c : ℕ → ℝ) (N m : ℕ) (a : ℝ) (Q : ℝ[X][X]) :
    fnl c N m (Q * C (C a)) = fnl c N m Q * a := by
  simp only [fnl, lin, coeff_mul_C, sum_mul]
  exact sum_congr rfl fun l _ => by ring

/-- The three factors `1 + r s y`, `s + y` and `s y`. -/
private noncomputable def fac (r : ℝ) : Fin 3 → ℝ[X][X] :=
  ![1 + C (C r * X) * X, C X + X, C X * X]

/-- The coefficient of a type pattern in `esum c z * e_m z`. -/
private noncomputable def pat (c : ℕ → ℝ) (r : ℝ) (N m l b : ℕ) : ℝ :=
  fnl c N m (fac r 0 ^ (N - l - b) * fac r 1 ^ l * fac r 2 ^ b)

private lemma esum_mul_eq (c : ℕ → ℝ) (hc : ∀ l, Fintype.card ι < l → c l = 0) (r : ℝ) (m : ℕ)
    (z : ι → ℝ) : esum c z * ∑ P ∈ powersetCard m (univ : Finset ι), ∏ i ∈ P, z i
      = comb (pat c r (Fintype.card ι) m) r z := by
  set Q : ℝ[X][X] := ∏ i, ((1 + C X * C (C (z i))) * (1 + X * C (C (z i)))) with hQ
  have h1 : Q = ∑ S : Finset ι, ∑ P : Finset ι,
      C (X ^ #S) * X ^ #P * C (C ((∏ i ∈ S, z i) * ∏ i ∈ P, z i)) := by
    rw [hQ, prod_mul_distrib, prod_one_add, prod_one_add, powerset_univ, sum_mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun P _ => ?_
    simp only [prod_mul_distrib, prod_const, map_mul, map_prod, C_pow]
    ring
  have h2 : Q = ∑ t : ι → Fin 3, (∏ i, fac r (t i)) * C (C (∏ i, orth r (z i) (t i))) := by
    have : ∀ i, (1 + C X * C (C (z i))) * (1 + X * C (C (z i)))
        = ∑ j : Fin 3, fac r j * C (C (orth r (z i) j)) := by
      intro i
      simp only [Fin.sum_univ_three, fac, orth, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        C_1, C_mul, C_sub, C_pow]
      ring
    rw [hQ]
    simp_rw [this]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_mul_distrib, map_prod, map_prod]
  have h3 : fnl c (Fintype.card ι) m Q
      = esum c z * ∑ P ∈ powersetCard m (univ : Finset ι), ∏ i ∈ P, z i := by
    rw [h1, fnl_sum, esum, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [fnl_sum, mul_sum, powersetCard_eq_filter, powerset_univ, sum_filter]
    refine sum_congr rfl fun P _ => ?_
    rw [fnl_mul_C]
    split_ifs with hP
    · have : (C (X ^ #S) * X ^ #P : ℝ[X][X]).coeff m = C 1 * X ^ #S := by
        rw [coeff_C_mul, coeff_X_pow, ite_eq_left hP.symm]; simp
      rw [fnl, this, lin_monomial hc]
      ring
    · have : fnl c (Fintype.card ι) m (C (X ^ #S) * X ^ #P) = 0 := by
        simp only [fnl, lin, coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hP)]
        simp
      rw [this, zero_mul]
  rw [← h3, h2, fnl_sum, comb]
  refine sum_congr rfl fun t _ => ?_
  rw [fnl_mul_C, prod_cnt, pat]
  have := cnt_add t
  rw [show Fintype.card ι - cnt t 1 - cnt t 2 = cnt t 0 by omega]

private lemma fac0_coeff (r : ℝ) (a j : ℕ) :
    (fac r 0 ^ a).coeff j = C ((a.choose j : ℝ) * r ^ j) * X ^ j := by
  have : fac r 0 ^ a = ((1 + X : ℝ[X][X]) ^ a).comp (C (C r * X) * X) := by simp [fac]
  rw [this, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  simp only [C_mul, C_pow, mul_pow, map_natCast]
  ring

private lemma fac1_coeff (r : ℝ) (l j : ℕ) :
    (fac r 1 ^ l).coeff j = C (l.choose j : ℝ) * X ^ (l - j) := by
  have : fac r 1 = X + C X := by simp [fac, add_comm]
  rw [this, coeff_X_add_C_pow]
  simp only [map_natCast]
  ring

private lemma fac2_pow (r : ℝ) (b : ℕ) : fac r 2 ^ b = C (X ^ b) * X ^ b := by
  simp [fac, mul_pow]

variable {c : ℕ → ℝ} {N : ℕ}

private lemma pat_zero (hc : ∀ l, N < l → c l = 0) (r : ℝ) (l b : ℕ) :
    pat c r N 0 l b = if b = 0 then c l else 0 := by
  have h : (fac r 0 ^ (N - l - b) * fac r 1 ^ l * fac r 2 ^ b).coeff 0
      = C (if b = 0 then (1 : ℝ) else 0) * X ^ l := by
    rw [mul_coeff_zero, mul_coeff_zero, fac0_coeff, fac1_coeff, fac2_pow, coeff_C_mul,
      coeff_X_pow]
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb, Ne.symm hb]
  rw [pat, fnl, h, lin_monomial hc]
  split_ifs <;> simp

private lemma pat_two_zero (hc : ∀ l, N < l → c l = 0) (r : ℝ) (l : ℕ) :
    pat c r N 2 l 0 = (l.choose 2 : ℝ) * c (l - 2) + l * ((N - l : ℕ) : ℝ) * r * c l
      + ((N - l).choose 2 : ℝ) * r ^ 2 * c (l + 2) := by
  have h : (fac r 0 ^ (N - l - 0) * fac r 1 ^ l * fac r 2 ^ 0).coeff 2
      = C (l.choose 2 : ℝ) * X ^ (l - 2) + C (l * ((N - l : ℕ) : ℝ) * r) * X ^ l
        + C (((N - l).choose 2 : ℝ) * r ^ 2) * X ^ (l + 2) := by
    rw [pow_zero, mul_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, fac0_coeff, fac1_coeff]
    rcases l with _ | l
    · simp
    · simp
      ring
  rw [pat, fnl, h, lin_add, lin_add, lin_monomial hc, lin_monomial hc, lin_monomial hc]

private lemma pat_two_one (hc : ∀ l, N < l → c l = 0) (r : ℝ) (l : ℕ) :
    pat c r N 2 l 1 = l * c l + ((N - l - 1 : ℕ) : ℝ) * r * c (l + 2) := by
  have h : (fac r 0 ^ (N - l - 1) * fac r 1 ^ l * fac r 2 ^ 1).coeff 2
      = C (l : ℝ) * X ^ l + C (((N - l - 1 : ℕ) : ℝ) * r) * X ^ (l + 2) := by
    rw [fac2_pow, pow_one, pow_one, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, fac0_coeff, fac1_coeff]
    rcases l with _ | l
    · simp
      ring
    · simp
      ring
  rw [pat, fnl, h, lin_add, lin_monomial hc, lin_monomial hc]

private lemma pat_two_two (hc : ∀ l, N < l → c l = 0) (r : ℝ) (l : ℕ) :
    pat c r N 2 l 2 = c (l + 2) := by
  have h : (fac r 0 ^ (N - l - 2) * fac r 1 ^ l * fac r 2 ^ 2).coeff 2
      = C 1 * X ^ (l + 2) := by
    rw [fac2_pow, ← mul_assoc, coeff_mul_X_pow', ite_eq_left le_rfl, coeff_mul_C, Nat.sub_self,
      mul_coeff_zero, fac0_coeff, fac1_coeff]
    simp [pow_add]
  rw [pat, fnl, h, lin_monomial hc, one_mul]

private lemma pat_two_big (r : ℝ) (l : ℕ) {b : ℕ} (hb : 3 ≤ b) : pat c r N 2 l b = 0 := by
  rw [pat, fnl, fac2_pow, ← mul_assoc, coeff_mul_X_pow', ite_eq_right (by omega)]
  simp [lin]

/-- Only the first three terms of a binomial sum. -/
private lemma sum_three (N : ℕ) (f : ℕ → ℝ) (hf : ∀ b, 3 ≤ b → f b = 0) :
    ∑ b ∈ Finset.range (N + 1), (N.choose b : ℝ) * f b
      = f 0 + N * f 1 + (N.choose 2 : ℝ) * f 2 := by
  have h : ∑ b ∈ Finset.range (N + 1), (N.choose b : ℝ) * f b
      = ∑ b ∈ Finset.range (N + 3), (N.choose b : ℝ) * f b := by
    refine sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hb)]; simp
  rw [h, add_comm N 3, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, sum_eq_zero fun b _ => by rw [hf _ (by omega), mul_zero]]
  simp

end expansion

section coefficients

/-- The coefficient without squares. -/
private lemma coef_zero {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ 2 * k) (r : ℝ) :
    -(1 / (2 * k - 1 : ℝ)) * pat (balCoef k) r (2 * k) 2 l 0 = balD k l r * balCoef k l := by
  have hx : (2 * k - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [pat_two_zero fun _ => balCoef_big]
  have e1 : (l.choose 2 : ℝ) * balCoef k (l - 2) = -(l * (2 * k - l + 1) / 2) * balCoef k l := by
    rw [Nat.cast_choose_two]
    rcases l with _ | _ | l
    · simp
    · simp [balCoef_odd k (l := 1) (by decide)]
    · have := balCoef_rec (k := k) (l := l) (by omega)
      rw [show l + 1 + 1 - 2 = l by omega]
      push_cast
      linear_combination ((l + 2 : ℝ) / 2) * this
  have e2 : ((2 * k - l).choose 2 : ℝ) * balCoef k (l + 2)
      = -((2 * k - l) * (l + 1) / 2) * balCoef k l := by
    rw [Nat.cast_choose_two, Nat.cast_sub hl]
    push_cast
    rcases hl.eq_or_lt with h | h
    · have : (l : ℝ) = 2 * k := by exact_mod_cast h
      rw [this]; ring
    · linear_combination ((2 * k - l : ℝ) / 2) * balCoef_rec h
  have e3 : ((2 * k - l : ℕ) : ℝ) = 2 * k - l := by rw [Nat.cast_sub hl]; push_cast; ring
  rw [e1, mul_right_comm _ (r ^ 2), e2, e3, balD]
  field_simp
  ring

/-- The sum of the squared coefficients of one degree. -/
private lemma coef_sq {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ 2 * k) (r τ : ℝ) :
    (1 / (2 * k - 1 : ℝ)) ^ 2 * (((2 * k - l : ℕ) : ℝ) * pat (balCoef k) r (2 * k) 2 l 1 ^ 2 * τ
      + ((2 * k - l).choose 2 : ℝ) * pat (balCoef k) r (2 * k) 2 l 2 ^ 2 * τ ^ 2)
      = balCoef k l ^ 2 * balV k l r τ := by
  rw [pat_two_one fun _ => balCoef_big, pat_two_two fun _ => balCoef_big]
  rcases hl.eq_or_lt with h | h
  · have : (l : ℝ) = 2 * k := by exact_mod_cast h
    rw [balV, this, h]; simp
  · have e3 : ((2 * k - l : ℕ) : ℝ) = 2 * k - l := by rw [Nat.cast_sub hl]; push_cast; ring
    have e4 : ((2 * k - l - 1 : ℕ) : ℝ) = 2 * k - l - 1 := by
      rw [Nat.cast_sub (by omega), e3]; simp
    have hR := balCoef_rec h
    have hx : (2 * k - 1 : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have g1 : l * balCoef k l + (2 * k - l - 1) * r * balCoef k (l + 2)
        = balCoef k l * (l - (l + 1) * r) := by linear_combination r * hR
    rw [Nat.cast_choose_two, e3, e4, g1, balV]
    by_cases h1 : l + 1 = 2 * k
    · have c0 : balCoef k l = 0 := balCoef_odd k fun he => by
        obtain ⟨j, hj⟩ := he; omega
      have c2 : balCoef k (l + 2) = 0 := balCoef_big (by omega)
      rw [c0, c2]; ring
    · have hne : (2 * k - l - 1 : ℝ) ≠ 0 := by
        have : (l + 1 + 1 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : l + 1 + 1 ≤ 2 * k)
        linarith
      have c2 : balCoef k (l + 2) = -(l + 1) * balCoef k l / (2 * k - l - 1) := by
        rw [eq_div_iff hne]; linarith
      rw [c2]
      field_simp

end coefficients

/-- **The mixed moments.** -/
theorem balanced_moments {k : ℕ} (hk : 1 ≤ k) (hι : Fintype.card ι = 2 * k) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {z : Ω → ℝ} (hz : Measurable z) (hz1 : ∀ x, |z x| ≤ 1) {r τ : ℝ} (m1 : ∫ x, z x ∂ν = 0)
    (m2 : ∫ x, z x ^ 2 ∂ν = r) (m3 : ∫ x, z x ^ 3 ∂ν = 0) (m4 : ∫ x, z x ^ 4 ∂ν = r ^ 2 + τ) :
    ∫ x, balW k (fun i => z (x i)) ∂(Measure.pi fun _ : ι => ν) = 1 ∧
    ∫ x, balW k (fun i => z (x i)) ^ 2 ∂(Measure.pi fun _ : ι => ν) = balK k r ∧
    ∫ x, balW k (fun i => z (x i)) * (balW k (fun i => z (x i)) - 1) * balU k (fun i => z (x i))
      ∂(Measure.pi fun _ : ι => ν) = balM k r ∧
    ∫ x, balW k (fun i => z (x i)) * balU k (fun i => z (x i)) ^ 2 ∂(Measure.pi fun _ : ι => ν) = balN k r ∧
    ∫ x, balW k (fun i => z (x i)) ^ 2 * balU k (fun i => z (x i)) ^ 2 ∂(Measure.pi fun _ : ι => ν) = balZ k r τ := by
  have hx : (2 * k - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set x₀ : ℝ := 1 / (2 * k - 1 : ℝ) with hx₀
  have hcB : ∀ l, 2 * k < l → balCoef k l = 0 := fun _ => balCoef_big
  -- `esum c` in the orthogonal functions, and its product with the quadratic part
  have lin0 : ∀ c : ℕ → ℝ, (∀ l, 2 * k < l → c l = 0) → ∀ y : ι → ℝ,
      esum c y = comb (pat c r (2 * k) 0) r y := by
    intro c hc y
    have := esum_mul_eq c (by rwa [hι]) r 0 y
    rw [hι] at this
    rw [← this]; simp
  have quad : ∀ y : ι → ℝ, balW k y * balU k y = -x₀ * comb (pat (balCoef k) r (2 * k) 2) r y := by
    intro y
    have := esum_mul_eq (balCoef k) (by rwa [hι]) r 2 y
    rw [hι] at this
    rw [← this, balU, balW, esum]; ring
  -- the inner products
  have inner0 : ∀ (c : ℕ → ℝ) (b : ℕ → ℕ → ℝ), (∀ l, 2 * k < l → c l = 0) →
      ∫ x, comb (pat c r (2 * k) 0) r (fun i => z (x i)) * comb b r (fun i => z (x i))
        ∂(Measure.pi fun _ : ι => ν)
      = ∑ l ∈ range (2 * k + 1), ((2 * k).choose l : ℝ) * (c l * b l 0 * r ^ l) := by
    intro c b hc
    rw [integral_comb_mul hz hz1 m1 m2 m3 m4, hι]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_three _ _ fun b hb => by rw [pat_zero hc, ite_eq_right (by omega)]; ring]
    simp [pat_zero hc]
  have W0 : ∀ y : ι → ℝ, balW k y = comb (pat (balCoef k) r (2 * k) 0) r y := lin0 _ hcB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the mean
    let d : ℕ → ℝ := fun l => if l = 0 then 1 else 0
    have hd : ∀ l, 2 * k < l → d l = 0 := fun l hl => by simp [d]; omega
    have one : ∀ y : ι → ℝ, comb (pat d r (2 * k) 0) r y = 1 := by
      intro y
      rw [← lin0 d hd, esum, sum_eq_single ∅]
      · simp [d]
      · intro S _ hS; simp [d, hS]
      · simp
    have : ∀ y : ι → ℝ, balW k y
        = comb (pat d r (2 * k) 0) r y * comb (pat (balCoef k) r (2 * k) 0) r y := by
      intro y; rw [one, W0, one_mul]
    simp_rw [this]
    rw [inner0 _ _ hd, sum_eq_single 0]
    · simp [d, pat_zero hcB, balCoef_zero]
    · intro l _ hl; simp [d, hl]
    · simp
  · -- the second moment
    simp_rw [W0, sq]
    rw [inner0 _ _ hcB, balK]
    refine sum_congr rfl fun l _ => ?_
    rw [pat_zero hcB, balA]; simp; ring
  · -- the mixed moment with `W - 1`
    let d : ℕ → ℝ := fun l => if l = 0 then 0 else balCoef k l
    have hd : ∀ l, 2 * k < l → d l = 0 := fun l hl => by simp [d, hcB l hl]
    have sub : ∀ y : ι → ℝ, balW k y - 1 = comb (pat d r (2 * k) 0) r y := by
      intro y
      rw [← lin0 d hd, balW, esum, ← add_sum_erase _ _ (mem_univ (∅ : Finset ι)),
        ← add_sum_erase _ (fun S : Finset ι => d #S * ∏ i ∈ S, y i) (mem_univ (∅ : Finset ι))]
      have : ∀ S ∈ univ.erase (∅ : Finset ι), d #S * ∏ i ∈ S, y i = balCoef k #S * ∏ i ∈ S, y i := by
        intro S hS
        have : S ≠ ∅ := (mem_erase.1 hS).1
        simp [d, this]
      rw [sum_congr rfl this]
      simp [d, balCoef_zero]
    have : ∀ y : ι → ℝ, balW k y * (balW k y - 1) * balU k y = -x₀
        * (comb (pat d r (2 * k) 0) r y * comb (pat (balCoef k) r (2 * k) 2) r y) := by
      intro y; rw [← sub]; linear_combination (balW k y - 1) * quad y
    simp_rw [this]
    rw [integral_const_mul, inner0 _ _ hd, balM, mul_sum]
    symm
    apply sum_subset_zero_on_sdiff
    · intro l hl; have := mem_Icc.1 hl; exact mem_range.2 (by omega)
    · intro l hl
      have hl' : l = 0 ∨ l = 1 := by
        simp only [mem_sdiff, mem_range, mem_Icc] at hl; omega
      rcases hl' with rfl | rfl
      · simp [d]
      · simp [d, balCoef_odd k (l := 1) (by decide)]
    · intro l hl
      have hl := mem_Icc.1 hl
      have h0 : l ≠ 0 := by omega
      simp only [d, h0, ite_false, balA]
      linear_combination (-((2 * k).choose l : ℝ) * balCoef k l * r ^ l) * coef_zero hk hl.2 r
  · -- the mixed moment with `U ^ 2`
    let d : ℕ → ℝ := fun l => if l = 2 then -x₀ else 0
    have hd : ∀ l, 2 * k < l → d l = 0 := fun l hl => by simp [d]; omega
    have U0 : ∀ y : ι → ℝ, balU k y = comb (pat d r (2 * k) 0) r y := by
      intro y
      rw [← lin0 d hd, balU, esum, powersetCard_eq_filter, powerset_univ, sum_filter, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S = 2 <;> simp [d, hS, hx₀]
    have : ∀ y : ι → ℝ, balW k y * balU k y ^ 2 = -x₀
        * (comb (pat d r (2 * k) 0) r y * comb (pat (balCoef k) r (2 * k) 2) r y) := by
      intro y; rw [← U0]; linear_combination balU k y * quad y
    simp_rw [this]
    have c2 : balCoef k 2 = -x₀ := by
      have h := balCoef_rec (k := k) (l := 0) (by omega)
      rw [balCoef_zero] at h
      rw [hx₀, ← neg_div, eq_div_iff hx]
      push_cast at h
      linarith
    rw [integral_const_mul, inner0 _ _ hd, sum_eq_single 2]
    · have := coef_zero (l := 2) hk (by omega) r
      simp only [d, ite_true, balN, balA]
      rw [c2] at this ⊢
      linear_combination (-((2 * k).choose 2 : ℝ) * x₀ * r ^ 2) * this
    · intro l _ hl; simp [d, hl]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · -- the moment of `W ^ 2 * U ^ 2`
    have : ∀ y : ι → ℝ, balW k y ^ 2 * balU k y ^ 2 = x₀ ^ 2
        * (comb (pat (balCoef k) r (2 * k) 2) r y * comb (pat (balCoef k) r (2 * k) 2) r y) := by
      intro y; rw [← mul_pow, quad]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_comb_mul hz hz1 m1 m2 m3 m4, hι, balZ, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl : l ≤ 2 * k := by have := mem_range.1 hl; omega
    rw [sum_three _ _ fun b hb => by rw [pat_two_big r l hb]; ring]
    have h0 := congrArg (· ^ 2) (coef_zero hk hl r)
    have h1 := coef_sq hk hl r τ
    simp only [← hx₀] at h0 h1
    rw [balA]
    linear_combination ((2 * k).choose l * r ^ l : ℝ) * (h0 + h1)

end DPLean
