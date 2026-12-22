import Mathlib

/-!
# The mean of a likelihood ratio over a random number of samples

`r` is the density of a law `P` with respect to a law `Q`. `N` independent samples come from `Q`.
The likelihood ratio of "one sample at a hidden position comes from `P`" is the mean of `r` over
the `N` samples. This file bounds the mean of `klFun` of this ratio (this is a KL divergence), and
then its mean over `N - 1 ∼ Bin(m, γ)`.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory

namespace DPLean

/-- The mean of `r` over the samples with an index in `T`. It is `0` for the empty set. -/
noncomputable def sampleMean {ι Z : Type*} (r : Z → ℝ) (T : Finset ι) (u : ι → Z) : ℝ :=
  (∑ i ∈ T, r (u i)) / T.card

/-- Take a set of `m` indices, here all indices but one, and put each index into `S` with
probability `γ`, independently. This is the probability of the result `S`. -/
noncomputable def binWeight (γ : ℝ) (m : ℕ) (S : Finset (Fin (m + 1))) : ℝ :=
  γ ^ S.card * (1 - γ) ^ (m - S.card)

section Moments

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] {Q : Measure Z}
  [IsProbabilityMeasure Q] {t : Z → ℝ}

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] in
private lemma abs_sum_le {C : ℝ} (hC : ∀ z, |t z| ≤ C) (T : Finset ι) (u : ι → Z) :
    |∑ i ∈ T, t (u i)| ≤ T.card * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hC (u i)).trans ?_
  simp

omit [DecidableEq ι] in
lemma integrable_sum_pow (ht : Measurable t) {C : ℝ} (hC : ∀ z, |t z| ≤ C)
    (T : Finset ι) (a : ℕ) :
    Integrable (fun u : ι → Z => (∑ i ∈ T, t (u i)) ^ a) (Measure.pi fun _ : ι => Q) := by
  refine Integrable.of_bound (C := (T.card * C) ^ a)
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  gcongr
  exact abs_sum_le hC T u

omit [DecidableEq ι] in
private lemma integrable_sum_pow_mul (ht : Measurable t) {C : ℝ} (hC : ∀ z, |t z| ≤ C)
    (T : Finset ι) (j : ι) (a b : ℕ) :
    Integrable (fun u : ι → Z => (∑ i ∈ T, t (u i)) ^ a * t (u j) ^ b)
      (Measure.pi fun _ : ι => Q) := by
  refine Integrable.of_bound (C := (T.card * C) ^ a * C ^ b)
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have := abs_sum_le hC T u
  have h0 := (abs_nonneg _).trans this
  gcongr
  exact hC _

omit [DecidableEq ι] in
/-- The sum over `T` and a coordinate outside `T` are independent. -/
private lemma integral_sum_pow_mul (ht : Measurable t) {T : Finset ι} {j : ι} (hj : j ∉ T)
    (a b : ℕ) :
    ∫ u, (∑ i ∈ T, t (u i)) ^ a * t (u j) ^ b ∂(Measure.pi fun _ : ι => Q)
      = (∫ u, (∑ i ∈ T, t (u i)) ^ a ∂(Measure.pi fun _ : ι => Q)) * ∫ z, t z ^ b ∂Q := by
  have hind : iIndepFun (fun (i : ι) (u : ι → Z) => t (u i)) (Measure.pi fun _ : ι => Q) :=
    iIndepFun_pi (μ := fun _ : ι => Q) (X := fun _ => t) fun _ => ht.aemeasurable
  have h1 := hind.indepFun_finsetSum_of_notMem (fun i => by fun_prop) hj
  have h2 := h1.comp (φ := fun x => x ^ a) (ψ := fun x => x ^ b) (by fun_prop) (by fun_prop)
  have h3 := h2.integral_fun_mul_eq_mul_integral
    (Measurable.aestronglyMeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop))
  have h4 : ∫ u, t (u j) ^ b ∂(Measure.pi fun _ : ι => Q) = ∫ z, t z ^ b ∂Q :=
    integral_comp_eval (μ := fun _ : ι => Q) (i := j) (f := fun z => t z ^ b)
      (ht.pow_const b).aestronglyMeasurable
  simpa [Finset.sum_apply, h4] using h3

/-- The binomial recursion for the moments of the sum. -/
private lemma integral_sum_insert_pow (ht : Measurable t) {C : ℝ} (hC : ∀ z, |t z| ≤ C)
    {T : Finset ι} {j : ι} (hj : j ∉ T) (k : ℕ) :
    ∫ u, (∑ i ∈ insert j T, t (u i)) ^ k ∂(Measure.pi fun _ : ι => Q)
      = ∑ a ∈ Finset.range (k + 1),
          (∫ u, (∑ i ∈ T, t (u i)) ^ a ∂(Measure.pi fun _ : ι => Q)) * (∫ z, t z ^ (k - a) ∂Q)
            * (k.choose a) := by
  simp_rw [Finset.sum_insert hj, add_comm (t _), add_pow]
  rw [integral_finsetSum _ fun a _ => (integrable_sum_pow_mul ht hC T j a (k - a)).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, integral_sum_pow_mul ht hj]

/-- The first four moments of the sum. -/
lemma pi_sum_moments (ht : Measurable t) {C : ℝ} (hC : ∀ z, |t z| ≤ C) (h0 : ∫ z, t z ∂Q = 0)
    (T : Finset ι) :
    ∫ u, (∑ i ∈ T, t (u i)) ∂(Measure.pi fun _ : ι => Q) = 0 ∧
    ∫ u, (∑ i ∈ T, t (u i)) ^ 2 ∂(Measure.pi fun _ : ι => Q) = T.card * ∫ z, t z ^ 2 ∂Q ∧
    ∫ u, (∑ i ∈ T, t (u i)) ^ 3 ∂(Measure.pi fun _ : ι => Q) = T.card * ∫ z, t z ^ 3 ∂Q ∧
    ∫ u, (∑ i ∈ T, t (u i)) ^ 4 ∂(Measure.pi fun _ : ι => Q) = T.card * ∫ z, t z ^ 4 ∂Q
      + 3 * (T.card * (T.card - 1)) * (∫ z, t z ^ 2 ∂Q) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 := integral_sum_insert_pow (Q := Q) ht hC hj 1
    have e2 := integral_sum_insert_pow (Q := Q) ht hC hj 2
    have e3 := integral_sum_insert_pow (Q := Q) ht hC hj 3
    have e4 := integral_sum_insert_pow (Q := Q) ht hC hj 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, h1, h2, h3, h4,
      Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.choose, h0, integral_const,
      probReal_univ, smul_eq_mul, Nat.reduceAdd] at e1 e2 e3 e4
    rw [Finset.card_insert_of_notMem hj]
    push_cast at e1 e2 e3 e4 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; ring
    · rw [e2]; ring
    · rw [e3]; ring
    · rw [e4]; ring

end Moments

section Binomial

variable {γ : ℝ}

/-- A part of the binomial expansion of `(γ + (1 - γ)) ^ (m + j)`. -/
private lemma binom_part_le_one (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (m j : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      ((m + j).choose (k + j) : ℝ) * (γ ^ (k + j) * (1 - γ) ^ (m - k)) ≤ 1 := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  have h := add_pow γ (1 - γ) (m + j)
  rw [add_sub_cancel, one_pow, show m + j + 1 = j + (m + 1) by ring, Finset.sum_range_add] at h
  refine le_of_le_of_eq ?_ h.symm
  have h0 : 0 ≤ ∑ x ∈ Finset.range j, γ ^ x * (1 - γ) ^ (m + j - x) * ((m + j).choose x : ℝ) :=
    Finset.sum_nonneg fun x _ => by positivity
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left h0)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show m + j - (j + k) = m - k by omega, add_comm j k]
  ring

private lemma sum_binWeight_eq (γ : ℝ) {m : ℕ} (i₀ : Fin (m + 1)) (f : ℕ → ℝ) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S * f S.card
      = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (γ ^ k * (1 - γ) ^ (m - k) * f k) := by
  have hc : (Finset.univ.erase i₀).card = m := by simp
  have h := Finset.sum_powerset_apply_card
    (fun k => γ ^ k * (1 - γ) ^ (m - k) * f k) (x := Finset.univ.erase i₀)
  rw [hc] at h
  simpa [binWeight, nsmul_eq_mul] using h

private lemma sum_binWeight_one (γ : ℝ) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S = 1 := by
  have h := sum_binWeight_eq γ i₀ fun _ => 1
  simp only [mul_one] at h
  rw [h]
  have h2 := add_pow γ (1 - γ) m
  rw [add_sub_cancel, one_pow] at h2
  refine Eq.trans ?_ h2.symm
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma choose_step (m k : ℕ) :
    ((m : ℝ) + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq m k

private lemma sum_binWeight_inv_one (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S * (1 / ((S.card : ℝ) + 1))
      ≤ 1 / ((m + 1) * γ) := by
  rw [sum_binWeight_eq γ i₀ fun k => 1 / ((k : ℝ) + 1), le_div_iff₀ (by positivity),
    Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (binom_part_le_one hγ0 hγ1 m 1)
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := choose_step m k
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e : (m.choose k : ℝ) * ((m : ℝ) + 1) / (k + 1) = (m + 1).choose (k + 1) := by
    rw [div_eq_iff hk.ne']; linarith
  rw [← e, pow_succ]
  field_simp

private lemma sum_binWeight_inv_two (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S *
        (1 / (((S.card : ℝ) + 1) * (S.card + 2)))
      ≤ 1 / ((m + 1) * (m + 2) * γ ^ 2) := by
  rw [sum_binWeight_eq γ i₀ fun k => 1 / (((k : ℝ) + 1) * (k + 2)), le_div_iff₀ (by positivity),
    Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (binom_part_le_one hγ0 hγ1 m 2)
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := choose_step m k
  have h2 := choose_step (m + 1) (k + 1)
  push_cast at h2
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have e : (m.choose k : ℝ) * (((m : ℝ) + 1) * (m + 2)) / ((k + 1) * (k + 2))
      = (m + 2).choose (k + 2) := by
    rw [div_eq_iff (by positivity)]
    linear_combination ((m : ℝ) + 2) * h1 + ((k : ℝ) + 1) * h2
  rw [← e, pow_add]
  field_simp

private lemma sum_binWeight_inv_three (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S *
        (1 / (((S.card : ℝ) + 1) * (S.card + 2) * (S.card + 3)))
      ≤ 1 / ((m + 1) * (m + 2) * (m + 3) * γ ^ 3) := by
  rw [sum_binWeight_eq γ i₀ fun k => 1 / (((k : ℝ) + 1) * (k + 2) * (k + 3)),
    le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (le_of_eq ?_) (binom_part_le_one hγ0 hγ1 m 3)
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := choose_step m k
  have h2 := choose_step (m + 1) (k + 1)
  have h3 := choose_step (m + 2) (k + 2)
  push_cast at h2 h3
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have e : (m.choose k : ℝ) * (((m : ℝ) + 1) * (m + 2) * (m + 3)) / ((k + 1) * (k + 2) * (k + 3))
      = (m + 3).choose (k + 3) := by
    rw [div_eq_iff (by positivity)]
    linear_combination ((m : ℝ) + 2) * (m + 3) * h1 + ((k : ℝ) + 1) * (m + 3) * h2
      + ((k : ℝ) + 1) * (k + 2) * h3
  rw [← e, pow_add]
  field_simp

private lemma binWeight_nonneg (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ} (S : Finset (Fin (m + 1))) :
    0 ≤ binWeight γ m S := by
  have h1γ : 0 ≤ 1 - γ := by linarith
  unfold binWeight
  positivity

end Binomial

section Pointwise

/-- The tangent line of `log` at `a`, for `klFun`. -/
private lemma klFun_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    klFun x ≤ x * (Real.log a - 2) + x ^ 2 / a + 1 := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (x / a) = x ^ 2 / a := by ring
  nlinarith

private lemma log_one_add_le {s : ℝ} (hs : -1 < s) :
    Real.log (1 + s) ≤ s - s ^ 2 / 2 + s ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx' : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log hx'
    have h2 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub h1
    refine h2.congr_deriv ?_
    field_simp
    push_cast
    ring
  have hg0 : g 0 = 0 := by simp [g]
  suffices h : 0 ≤ g s by simp only [g] at h; linarith
  rw [← hg0]
  rcases le_total 0 s with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_ self_mem_Ici h h
    · exact fun x hx => (hd x (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (by linarith [mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 := mem_Ioi.1 hx
      rw [(hd x (by linarith)).deriv]
      positivity
  · refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) ?_ ?_ ?_ ⟨hs, h⟩ ⟨by norm_num, le_rfl⟩ h
    · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd x hx.1).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hx.1])
      exact (Odd.pow_nonpos (by decide) hx.2.le)

private lemma klFun_one_add_le {s : ℝ} (hs : -1 ≤ s) :
    klFun (1 + s) ≤ s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 3 := by
  rcases hs.eq_or_lt with rfl | hs
  · norm_num [klFun_apply]
  rw [klFun_apply]
  have h := mul_le_mul_of_nonneg_left (log_one_add_le hs) (by linarith : 0 ≤ 1 + s)
  nlinarith

end Pointwise

section Parameters

variable {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q] {r : Z → ℝ}
  {e γ : ℝ}

omit [MeasurableSpace Z] in
private lemma abs_sub_one_le (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hrl : ∀ z, γ ≤ r z)
    (hru : ∀ z, r z ≤ e * γ) (z : Z) : |r z - 1| ≤ e := by
  have h1 := hrl z
  have h2 := hru z
  rw [abs_le]
  constructor <;> nlinarith

private lemma integrable_pow (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (k : ℕ) :
    Integrable (fun z => (r z - 1) ^ k) Q := by
  refine Integrable.of_bound (C := e ^ k) (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  gcongr
  exact abs_sub_one_le he hγ0 hγ1 hrl hru z

private lemma integral_sub_one (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1) :
    ∫ z, (r z - 1) ∂Q = 0 := by
  have h := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 1
  simp only [pow_one] at h
  have hi : Integrable r Q := 
    (h.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun z => by simp)
  rw [integral_sub hi (integrable_const _), hmean]
  simp

/-- The upper end of the range of `r` is not below its mean. -/
private lemma one_le_mul (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1) : 1 ≤ e * γ := by
  have h := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 1
  simp only [pow_one] at h
  have h1 := integral_mono (μ := Q) h (integrable_const (e * γ - 1))
    fun z => sub_le_sub_right (hru z) 1
  rw [integral_sub_one hr he hγ0 hγ1 hrl hru hmean] at h1
  simp at h1
  linarith

/-- The variance of a function with values in `[γ, e γ]` and mean `1`. -/
private lemma variance_le_mul (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1) :
    ∫ z, (r z - 1) ^ 2 ∂Q ≤ (e * γ - 1) * (1 - γ) := by
  have h2 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 2
  have h1 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 1
  simp only [pow_one] at h1
  have h := integral_mono (μ := Q) h2
    ((h1.const_mul (e * γ + γ - 2)).add (integrable_const ((e * γ - 1) * (1 - γ)))) fun z => by
      have := mul_nonneg (sub_nonneg.2 (hrl z)) (sub_nonneg.2 (hru z))
      simp only [Pi.add_apply]
      nlinarith
  simp only [Pi.add_apply] at h
  rw [integral_add (h1.const_mul _) (integrable_const _), integral_const_mul,
    integral_sub_one hr he hγ0 hγ1 hrl hru hmean] at h
  simpa only [mul_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, zero_add] using h

/-- The variance is at most `γ (√e - 1)²`. -/
private lemma variance_le (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1) :
    ∫ z, (r z - 1) ^ 2 ∂Q ≤ γ * (√e - 1) ^ 2 := by
  have h := variance_le_mul hr he hγ0 hγ1 hrl hru hmean
  have hs : √e ^ 2 = e := Real.sq_sqrt (by linarith)
  have hsq : γ * (√e - 1) ^ 2 - (e * γ - 1) * (1 - γ) = (√e * γ - 1) ^ 2 := by
    linear_combination (γ - γ ^ 2) * hs
  linarith [sq_nonneg (√e * γ - 1)]

private lemma neg_third_le (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) :
    -∫ z, (r z - 1) ^ 3 ∂Q ≤ (1 - γ) * ∫ z, (r z - 1) ^ 2 ∂Q := by
  have h2 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 2
  have h3 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 3
  rw [← integral_neg, ← integral_const_mul]
  refine integral_mono h3.neg (h2.const_mul _) fun z => ?_
  have := mul_nonneg (sub_nonneg.2 (hrl z)) (sq_nonneg (r z - 1))
  simp only
  nlinarith

private lemma fourth_le (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (heγ : 1 ≤ e * γ) :
    ∫ z, (r z - 1) ^ 4 ∂Q ≤ (γ * (e - 1)) ^ 2 * ∫ z, (r z - 1) ^ 2 ∂Q := by
  have h2 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 2
  have h4 := integrable_pow (Q := Q) hr he hγ0 hγ1 hrl hru 4
  rw [← integral_const_mul]
  refine integral_mono h4 (h2.const_mul _) fun z => ?_
  have h1 := hrl z
  have h2 := hru z
  have h3 : (r z - 1) ^ 2 ≤ (γ * (e - 1)) ^ 2 := by
    apply sq_le_sq' <;> nlinarith
  have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (r z - 1))
  simp only
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [MeasurableSpace Z] [Fintype ι] [DecidableEq ι] in
lemma sampleMean_eq (r : Z → ℝ) {T : Finset ι} (hT : T.Nonempty) (u : ι → Z) :
    sampleMean r T u = 1 + (T.card : ℝ)⁻¹ * ∑ i ∈ T, (r (u i) - 1) := by
  have hN : (T.card : ℝ) ≠ 0 := by simpa using hT.ne_empty
  simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp
  ring

omit [MeasurableSpace Z] [Fintype ι] [DecidableEq ι] in
lemma sampleMean_nonneg (hr0 : ∀ z, 0 ≤ r z) (T : Finset ι) (u : ι → Z) :
    0 ≤ sampleMean r T u :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hr0 _) (Nat.cast_nonneg _)

/-- A bound by the second moment, for a fixed set of samples. -/
private lemma integral_klFun_le_tangent (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1)
    {T : Finset ι} (hT : T.Nonempty) {a : ℝ} (ha : 0 < a) :
    ∫ u, klFun (sampleMean r T u) ∂(Measure.pi fun _ : ι => Q)
      ≤ Real.log a - 1 + (1 + (∫ z, (r z - 1) ^ 2 ∂Q) / T.card) / a := by
  have hN : (T.card : ℝ) ≠ 0 := by simpa using hT.ne_empty
  have ht : Measurable fun z => r z - 1 := by fun_prop
  have hC := abs_sub_one_le he hγ0 hγ1 hrl hru
  obtain ⟨m1, m2, -, -⟩ := pi_sum_moments (Q := Q) ht hC
    (integral_sub_one hr he hγ0 hγ1 hrl hru hmean) T
  have i1 := integrable_sum_pow (Q := Q) ht hC T 1
  have i2 := integrable_sum_pow (Q := Q) ht hC T 2
  simp only [pow_one] at i1
  set c : ℝ := (T.card : ℝ)⁻¹ with hc
  have hr0 := fun u => sampleMean_nonneg (r := r) (fun z => hγ0.le.trans (hrl z)) T u
  have j1 : Integrable (fun u : ι → Z => Real.log a - 1 + 1 / a
      + (c * (Real.log a - 2) + 2 * c / a) * ∑ i ∈ T, (r (u i) - 1)) (Measure.pi fun _ : ι => Q) :=
    (integrable_const _).add (i1.const_mul _)
  have j2 := i2.const_mul (c ^ 2 / a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun u => klFun_nonneg (hr0 u)) (j1.add j2)
    (ae_of_all _ fun u => ?_)).trans (le_of_eq ?_)
  · refine (klFun_le_tangent ha (hr0 u)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [sampleMean_eq r hT u, ← hc]
    field_simp
    ring
  · simp only [Pi.add_apply]
    rw [integral_add j1 j2, integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, m1, m2, hc]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    field_simp
    ring

/-- A bound by the first four moments, for a fixed set of samples. -/
private lemma integral_klFun_le_moments (hr : Measurable r) (he : 1 ≤ e) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ) (hmean : ∫ z, r z ∂Q = 1)
    {T : Finset ι} (hT : T.Nonempty) :
    ∫ u, klFun (sampleMean r T u) ∂(Measure.pi fun _ : ι => Q)
      ≤ (∫ z, (r z - 1) ^ 2 ∂Q) / 2 * (1 / T.card)
        + (-∫ z, (r z - 1) ^ 3 ∂Q) / 6 * (1 / (T.card : ℝ) ^ 2)
        + (∫ z, (r z - 1) ^ 4 ∂Q) / 3 * (1 / (T.card : ℝ) ^ 3)
        + (∫ z, (r z - 1) ^ 2 ∂Q) ^ 2 * ((T.card - 1) / (T.card : ℝ) ^ 3) := by
  have hN : (T.card : ℝ) ≠ 0 := by simpa using hT.ne_empty
  have ht : Measurable fun z => r z - 1 := by fun_prop
  have hC := abs_sub_one_le he hγ0 hγ1 hrl hru
  obtain ⟨-, m2, m3, m4⟩ := pi_sum_moments (Q := Q) ht hC
    (integral_sub_one hr he hγ0 hγ1 hrl hru hmean) T
  have i2 := integrable_sum_pow (Q := Q) ht hC T 2
  have i3 := integrable_sum_pow (Q := Q) ht hC T 3
  have i4 := integrable_sum_pow (Q := Q) ht hC T 4
  set c : ℝ := (T.card : ℝ)⁻¹ with hc
  have hr0 := fun u => sampleMean_nonneg (r := r) (fun z => hγ0.le.trans (hrl z)) T u
  have j2 := i2.const_mul (c ^ 2 / 2)
  have j3 := i3.const_mul (-(c ^ 3 / 6))
  have j4 := i4.const_mul (c ^ 4 / 3)
  have j23 : Integrable (fun u : ι → Z => c ^ 2 / 2 * (∑ i ∈ T, (r (u i) - 1)) ^ 2
      + -(c ^ 3 / 6) * (∑ i ∈ T, (r (u i) - 1)) ^ 3) (Measure.pi fun _ : ι => Q) := j2.add j3
  refine (integral_mono_of_nonneg (ae_of_all _ fun u => klFun_nonneg (hr0 u)) (j23.add j4)
    (ae_of_all _ fun u => ?_)).trans (le_of_eq ?_)
  · have h := hr0 u
    simp only [Pi.add_apply]
    rw [sampleMean_eq r hT u, ← hc] at h ⊢
    refine (klFun_one_add_le (by linarith)).trans (le_of_eq ?_)
    ring
  · simp only [Pi.add_apply]
    rw [integral_add j23 j4, integral_add j2 j3, integral_const_mul, integral_const_mul,
      integral_const_mul, m2, m3, m4, hc]
    field_simp
    ring

end Parameters

/-- First bound: for each `n = m + 1`. The function `r` takes values in `[γ, e γ]`. -/
theorem sum_binWeight_klFun_le_log {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    [IsProbabilityMeasure Q] {r : Z → ℝ} (hr : Measurable r) {e γ : ℝ} (he : 1 ≤ e)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ)
    (hmean : ∫ z, r z ∂Q = 1) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S *
        ∫ u, klFun (sampleMean r (insert i₀ S) u) ∂(Measure.pi fun _ : Fin (m + 1) => Q)
      ≤ Real.log (1 + (√e - 1) ^ 2 / (m + 1)) := by
  set v : ℝ := (√e - 1) ^ 2 with hv
  set s : ℝ := ∫ z, (r z - 1) ^ 2 ∂Q with hs
  have hv0 : 0 ≤ v := sq_nonneg _
  have hs0 : 0 ≤ s := integral_nonneg fun z => sq_nonneg _
  have hsv : s ≤ γ * v := variance_le hr he hγ0 hγ1 hrl hru hmean
  have hn : (0 : ℝ) < m + 1 := by positivity
  set a : ℝ := 1 + v / (m + 1) with ha
  have ha0 : 0 < a := by positivity
  -- the tangent line at `a` for each set, then the sum over the sets
  calc _ ≤ ∑ S ∈ (Finset.univ.erase i₀).powerset,
        ((Real.log a - 1 + 1 / a) * binWeight γ m S
          + s / a * (binWeight γ m S * (1 / ((S.card : ℝ) + 1)))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hi : i₀ ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
        have h := integral_klFun_le_tangent hr he hγ0 hγ1 hrl hru hmean
          (Finset.insert_nonempty i₀ S) ha0
        rw [Finset.card_insert_of_notMem hi, ← hs] at h
        push_cast at h
        refine (mul_le_mul_of_nonneg_left h (binWeight_nonneg hγ0 hγ1 S)).trans (le_of_eq ?_)
        ring
    _ = (Real.log a - 1 + 1 / a) + s / a * ∑ S ∈ (Finset.univ.erase i₀).powerset,
          binWeight γ m S * (1 / ((S.card : ℝ) + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_binWeight_one, mul_one]
    _ ≤ (Real.log a - 1 + 1 / a) + (γ * v) / a * (1 / ((m + 1) * γ)) := by
        have := sum_binWeight_inv_one hγ0 hγ1 i₀
        have h0 : 0 ≤ ∑ S ∈ (Finset.univ.erase i₀).powerset,
            binWeight γ m S * (1 / ((S.card : ℝ) + 1)) :=
          Finset.sum_nonneg fun S _ => mul_nonneg (binWeight_nonneg hγ0 hγ1 S) (by positivity)
        gcongr
    _ = Real.log a := by
        have h1 : (γ * v) / a * (1 / ((m + 1) * γ)) = (v / (m + 1)) / a := by
          field_simp
        have h2 : v / (m + 1) = a - 1 := by rw [ha]; ring
        rw [h1, h2]
        field_simp
        ring

/-- Second bound: the leading constant is one half of the constant of the first bound. -/
theorem sum_binWeight_klFun_le_half {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    [IsProbabilityMeasure Q] {r : Z → ℝ} (hr : Measurable r) {e γ : ℝ} (he : 1 ≤ e)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hrl : ∀ z, γ ≤ r z) (hru : ∀ z, r z ≤ e * γ)
    (hmean : ∫ z, r z ∂Q = 1) {m : ℕ} (i₀ : Fin (m + 1)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S *
        ∫ u, klFun (sampleMean r (insert i₀ S) u) ∂(Measure.pi fun _ : Fin (m + 1) => Q)
      ≤ (√e - 1) ^ 2 / (2 * (m + 1))
        * (1 + 2 * ((e - 1) / (m + 2)) + 4 * ((e - 1) / (m + 2)) ^ 2) := by
  have heγ : 1 ≤ e * γ := one_le_mul hr he hγ0 hγ1 hrl hru hmean
  have hsv : ∫ z, (r z - 1) ^ 2 ∂Q ≤ γ * (√e - 1) ^ 2 := variance_le hr he hγ0 hγ1 hrl hru hmean
  have hsm := variance_le_mul hr he hγ0 hγ1 hrl hru hmean
  have hk := neg_third_le (Q := Q) hr he hγ0 hγ1 hrl hru
  have hμ := fourth_le (Q := Q) hr he hγ0 hγ1 hrl hru heγ
  have hs0 : 0 ≤ ∫ z, (r z - 1) ^ 2 ∂Q := integral_nonneg fun z => sq_nonneg _
  have hv0 : 0 ≤ (√e - 1) ^ 2 := sq_nonneg _
  have hF := fun S : Finset (Fin (m + 1)) => integral_klFun_le_moments hr he hγ0 hγ1 hrl hru hmean
    (Finset.insert_nonempty i₀ S)
  set v : ℝ := (√e - 1) ^ 2 with hv
  set s : ℝ := ∫ z, (r z - 1) ^ 2 ∂Q with hs
  have hE : 0 ≤ e - 1 := by linarith
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hn : (0 : ℝ) < m + 1 := by positivity
  -- the moments bound for each set, then the sum over the sets
  calc _ ≤ ∑ S ∈ (Finset.univ.erase i₀).powerset,
        (s / 2 * (binWeight γ m S * (1 / ((S.card : ℝ) + 1)))
          + ((1 - γ) * s / 3 + s ^ 2)
            * (binWeight γ m S * (1 / (((S.card : ℝ) + 1) * (S.card + 2))))
          + 2 * ((γ * (e - 1)) ^ 2 * s)
            * (binWeight γ m S * (1 / (((S.card : ℝ) + 1) * (S.card + 2) * (S.card + 3))))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hi : i₀ ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
        have h := hF S
        rw [Finset.card_insert_of_notMem hi] at h
        push_cast at h
        set k : ℝ := (S.card : ℝ) with hkdef
        have hk0 : 0 ≤ k := Nat.cast_nonneg _
        have b2 : 1 / (k + 1) ^ 2 ≤ 2 * (1 / ((k + 1) * (k + 2))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have b3 : 1 / (k + 1) ^ 3 ≤ 6 * (1 / ((k + 1) * (k + 2) * (k + 3))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ (k + 1) * (6 * (k + 1) ^ 2 - (k + 2) * (k + 3)) := by
            apply mul_nonneg (by positivity); nlinarith
          nlinarith
        have b4 : (k + 1 - 1) / (k + 1) ^ 3 ≤ 1 / ((k + 1) * (k + 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_nonneg (by positivity : 0 ≤ k + 1) 2]
        have hw := binWeight_nonneg hγ0 hγ1 S
        have h' : ∫ u, klFun (sampleMean r (insert i₀ S) u) ∂(Measure.pi fun _ : Fin (m + 1) => Q)
            ≤ s / 2 * (1 / (k + 1)) + ((1 - γ) * s) / 6 * (2 * (1 / ((k + 1) * (k + 2))))
              + ((γ * (e - 1)) ^ 2 * s) / 3 * (6 * (1 / ((k + 1) * (k + 2) * (k + 3))))
              + s ^ 2 * (1 / ((k + 1) * (k + 2))) := by
          refine h.trans ?_
          gcongr
        refine (mul_le_mul_of_nonneg_left h' hw).trans (le_of_eq ?_)
        ring
    _ ≤ s / 2 * (1 / ((m + 1) * γ))
          + ((1 - γ) * s / 3 + s ^ 2) * (1 / ((m + 1) * (m + 2) * γ ^ 2))
          + 2 * ((γ * (e - 1)) ^ 2 * s) * (1 / ((m + 1) * (m + 2) * (m + 3) * γ ^ 3)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
        have t1 := sum_binWeight_inv_one hγ0 hγ1 i₀
        have t2 := sum_binWeight_inv_two hγ0 hγ1 i₀
        have t3 := sum_binWeight_inv_three hγ0 hγ1 i₀
        gcongr
    _ ≤ (γ * v) / 2 * (1 / ((m + 1) * γ))
          + ((γ * v) * (γ * (e - 1)))
            * (1 / ((m + 1) * (m + 2) * γ ^ 2))
          + 2 * ((γ * (e - 1)) ^ 2 * (γ * v)) * (1 / ((m + 1) * (m + 2) * (m + 2) * γ ^ 3)) := by
        have h1 : (1 - γ) / 3 + s ≤ γ * (e - 1) := by
          nlinarith [mul_nonneg h1γ (sub_nonneg.2 heγ), mul_nonneg h1γ hγ0.le,
            mul_nonneg (sub_nonneg.2 heγ) hγ0.le]
        have h2 : (1 - γ) * s / 3 + s ^ 2 ≤ (γ * v) * (γ * (e - 1)) := by
          rw [show (1 - γ) * s / 3 + s ^ 2 = s * ((1 - γ) / 3 + s) by ring]
          exact mul_le_mul hsv h1 (by positivity) (by positivity)
        have h3 : (m : ℝ) + 2 ≤ m + 3 := by linarith
        gcongr
    _ = _ := by
        field_simp
        ring

end DPLean
