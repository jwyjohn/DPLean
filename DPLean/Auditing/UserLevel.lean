import DPLean.Auditing.OneRun

/-!
# Privacy auditing with one training run: several canaries for each user

The main analysis of Steinke, Nasr and Jagielski (arXiv 2305.08846) is for a record-level guarantee: each canary has one secret
bit, and the mechanism is differentially private for the change of one bit. This file is about a **user-level** guarantee. There are `U` users (the type `υ`).
Each user has `k` canaries, each with a uniform independent secret bit. The mechanism is `ε`-DP (pure DP) for the replacement of
**all** bits of one user (`UserSecretDP`). This is replacement, not the insertion or deletion of a user. The auditor sees the output and guesses all bits. `userCorrect s g u` is the number of correct
guesses for the user `u`.

For a function `h` of the number of correct guesses, `thresholdMax ε k h` is the largest mean of `h` under a law that has, with
respect to the binomial law `Bin(k, 1/2)`, a density with the two values `c` and `e^ε c`, the larger value on a set `{j ≥ t}`.
For `ε ≥ 0` and a nondecreasing `h` this is the largest mean of `h` under each law whose density with respect to `Bin(k, 1/2)` has
a largest value of at most `e^ε` times its smallest value. For a function `h` that is not nondecreasing this is false: `k = 1`,
`e^ε = 3`, `h 0 = 1`, `h 1 = 0` gives `1/2`, and the reversed randomized response gives `3/4`. So this optimality
and `thresholdMax_one` need a nondecreasing `h`; the product bound also needs `h u ≥ 0`. The attainment theorem holds for each `h`.

* `userAudit_prod_le`: for nondecreasing functions `h u ≥ 0`, the mean of the product `∏ u, h u (C u)` is at most the product of
  the numbers `thresholdMax ε k (h u)`. The bound is attained (`userAudit_prod_attained`; the mechanism in its proof treats the
  users independently, but the statement of the theorem does not say this).
* `userAudit_tail_le`: the probability of at least `v` correct guesses in total is at most `auditRec ε k v U 0`, a recursion with
  one step for each user. `userAudit_tail_le_chernoff` is a bound from the moment generating function, for each `l ≥ 0`.
* `thresholdMax_one`: for one canary for each user and a nondecreasing `h`, the number is the mean under randomized response, as
  in the record-level audit.

For the tail probability the recursion is a valid bound, not the exact value (`DPLean.Auditing.UserLevelExample`).

Earlier work. The two bounds follow in a few lines from two known sources: the method of proof of Proposition 5.1 of Steinke, Nasr
and Jagielski (condition on the output and on the earlier secrets, then use induction), and the extreme laws of Delbaen
(arXiv 1307.5881, Theorems 3 and 4) for one user. We do not claim them as new.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

variable {υ : Type*} [Fintype υ] [DecidableEq υ] {k : ℕ}

/-- The number of correct guesses for the user `u`. `s` are the secret bits and `g` the guesses. -/
def userCorrect (s g : υ → Fin k → Bool) (u : υ) : ℕ := #(univ.filter fun i : Fin k => g u i = s u i)

/-- `ε`-DP for the replacement of all secret bits of one user. The definition is only the inequality for the events. -/
def UserSecretDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (M : (υ → Fin k → Bool) → Measure Ω) : Prop :=
  ∀ s u (a : Fin k → Bool) S, MeasurableSet S → (M s).real S ≤ Real.exp ε * (M (Function.update s u a)).real S

/-- The mean of `F secrets guesses` for uniform independent secret bits. The laws `M s` must be probability laws and the guess
`G` must be measurable. -/
noncomputable def auditMean {Ω : Type*} [MeasurableSpace Ω] (M : (υ → Fin k → Bool) → Measure Ω)
    (G : Ω → υ → Fin k → Bool) (F : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ) : ℝ :=
  (∑ s : υ → Fin k → Bool, ∑ g : υ → Fin k → Bool, (M s).real (G ⁻¹' {g}) * F s g) / Fintype.card (υ → Fin k → Bool)

/-- `P[Bin(k, 1/2) = j]`. -/
noncomputable def binHalf (k j : ℕ) : ℝ := (k.choose j : ℝ) / 2 ^ k

/-- The mean of `h` under the law with the density `e^ε c` on `{j ≥ t}` and `c` on `{j < t}` with respect to `Bin(k, 1/2)`. -/
noncomputable def thresholdVal (ε : ℝ) (k : ℕ) (h : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ j ∈ range (k + 1), binHalf k j * h j * (if t ≤ j then Real.exp ε else 1)) /
    ∑ j ∈ range (k + 1), binHalf k j * (if t ≤ j then Real.exp ε else 1)

/-- The largest value of `thresholdVal` over the thresholds `t = 0, …, k + 1`. -/
noncomputable def thresholdMax (ε : ℝ) (k : ℕ) (h : ℕ → ℝ) : ℝ :=
  (range (k + 2)).sup' nonempty_range_add_one (thresholdVal ε k h)

private lemma boost_pos (ε : ℝ) (t j : ℕ) : 0 < (if t ≤ j then Real.exp ε else 1 : ℝ) := by
  split_ifs <;> positivity

private lemma binHalf_nonneg (k j : ℕ) : 0 ≤ binHalf k j := by unfold binHalf; positivity

/-- The denominator of `thresholdVal` is positive. -/
private lemma thresholdDen_pos (ε : ℝ) (k t : ℕ) :
    0 < ∑ j ∈ range (k + 1), binHalf k j * (if t ≤ j then Real.exp ε else 1) := by
  refine sum_pos (fun j hj => mul_pos ?_ (boost_pos ε t j)) nonempty_range_add_one
  have : 0 < k.choose j := Nat.choose_pos (by have := mem_range.1 hj; omega)
  unfold binHalf
  positivity

theorem thresholdVal_le_thresholdMax (ε : ℝ) (k : ℕ) (h : ℕ → ℝ) {t : ℕ} (ht : t ≤ k + 1) :
    thresholdVal ε k h t ≤ thresholdMax ε k h := by
  exact le_sup' (thresholdVal ε k h) (mem_range.2 (by omega))

theorem thresholdMax_mono (ε : ℝ) (k : ℕ) {h h' : ℕ → ℝ} (hh : ∀ j, h j ≤ h' j) :
    thresholdMax ε k h ≤ thresholdMax ε k h' := by
  refine sup'_mono_fun fun t _ => ?_
  unfold thresholdVal
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (thresholdDen_pos ε k t).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh j) (binHalf_nonneg k j))
    (boost_pos ε t j).le

theorem thresholdMax_nonneg (ε : ℝ) (k : ℕ) {h : ℕ → ℝ} (h0 : ∀ j, 0 ≤ h j) : 0 ≤ thresholdMax ε k h := by
  refine le_trans ?_ (thresholdVal_le_thresholdMax ε k h (Nat.zero_le _))
  unfold thresholdVal
  refine div_nonneg (sum_nonneg fun j _ => ?_) (thresholdDen_pos ε k 0).le
  exact mul_nonneg (mul_nonneg (binHalf_nonneg k j) (h0 j)) (boost_pos ε 0 j).le

theorem thresholdMax_const (ε : ℝ) (k : ℕ) (c : ℝ) : thresholdMax ε k (fun _ => c) = c := by
  have h : ∀ t, thresholdVal ε k (fun _ => c) t = c := by
    intro t
    unfold thresholdVal
    rw [div_eq_iff (thresholdDen_pos ε k t).ne', mul_sum]
    exact sum_congr rfl fun j _ => by ring
  unfold thresholdMax
  simp only [funext h, sup'_const]

/-- One canary for each user: the mean under randomized response with the probability `e^ε / (1 + e^ε)`. -/
theorem thresholdMax_one {ε : ℝ} (hε : 0 ≤ ε) {h : ℕ → ℝ} (hh : Monotone h) :
    thresholdMax ε 1 h = (h 0 + Real.exp ε * h 1) / (1 + Real.exp ε) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h01 : h 0 ≤ h 1 := hh (Nat.zero_le 1)
  have e1 : thresholdVal ε 1 h 1 = (h 0 + Real.exp ε * h 1) / (1 + Real.exp ε) := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero]
    norm_num
    field_simp
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) ?_
  · have ht : t < 3 := mem_range.1 ht
    interval_cases t
    · simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 hE)) (Real.exp_pos ε).le]
    · exact e1.le
    · simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero]
      norm_num
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 hE)]
  · rw [← e1]
    exact thresholdVal_le_thresholdMax ε 1 h (by norm_num)

/-- The number of vectors with a given number of agreements with `y` is a binomial coefficient. -/
private lemma sum_agree (y : Fin k → Bool) (F : ℕ → ℝ) :
    ∑ a : Fin k → Bool, F (#(univ.filter fun i : Fin k => y i = a i)) =
      2 ^ k * ∑ j ∈ range (k + 1), binHalf k j * F j := by
  have hinj : Function.Injective fun a : Fin k → Bool => univ.filter fun i : Fin k => y i = a i := by
    intro a b hab
    funext i
    have h1 := Finset.ext_iff.1 hab i
    simp only [mem_filter, mem_univ, true_and] at h1
    revert h1
    cases y i <;> cases a i <;> cases b i <;> simp
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  have h1 := hbij.sum_comp fun S : Finset (Fin k) => F #S
  have h2 := sum_powerset_apply_card F (x := (univ : Finset (Fin k)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  rw [h1, h2, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, binHalf]
  field_simp

/-- **The key inequality for one user.** Let the weights `w` of the `2^k` secret vectors of one user differ by a factor of at most
`e^ε`. Then the weighted mean of a nondecreasing function of the number of correct guesses is at most `thresholdMax ε k h`. -/
theorem sum_weight_le_thresholdMax {ε : ℝ} (_hε : 0 ≤ ε) {w : (Fin k → Bool) → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hw : ∀ a a', w a ≤ Real.exp ε * w a') {h : ℕ → ℝ} (hh : Monotone h) (y : Fin k → Bool) :
    ∑ a, w a * h (#(univ.filter fun i : Fin k => y i = a i)) ≤ thresholdMax ε k h * ∑ a, w a := by
  set lam := thresholdMax ε k h with hlam
  -- the threshold: the first point with `lam ≤ h`
  have hex : ∃ t, k + 1 ≤ t ∨ lam ≤ h t := ⟨k + 1, Or.inl le_rfl⟩
  obtain ⟨t, ht, hge, hlt⟩ : ∃ t, t ≤ k + 1 ∧ (∀ j ≤ k, t ≤ j → lam ≤ h j) ∧ ∀ j < t, h j < lam := by
    classical
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun j hj htj => ?_, fun j hj => ?_⟩
    · rcases Nat.find_spec hex with h1 | h1
      · omega
      · exact h1.trans (hh htj)
    · have := Nat.find_min hex hj
      push Not at this
      exact this.2
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ w univ_nonempty
  -- the threshold weights are the worst weights
  have hpt : ∀ a, w a * (h (#(univ.filter fun i : Fin k => y i = a i)) - lam) ≤
      w a₀ * ((if t ≤ #(univ.filter fun i : Fin k => y i = a i) then Real.exp ε else 1) *
        (h (#(univ.filter fun i : Fin k => y i = a i)) - lam)) := by
    intro a
    have hc : #(univ.filter fun i : Fin k => y i = a i) ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)
    split_ifs with hta
    · have h1 := hge _ hc hta
      have h2 := mul_le_mul_of_nonneg_right (hw a a₀) (sub_nonneg.2 h1)
      linarith
    · have h1 := hlt _ (not_le.1 hta)
      have h2 := mul_le_mul_of_nonpos_right (ha₀ a (mem_univ a)) (sub_nonpos.2 h1.le)
      linarith
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hpt a
  rw [← mul_sum, sum_agree y fun j => (if t ≤ j then Real.exp ε else 1) * (h j - lam)] at hsum
  have hval := thresholdVal_le_thresholdMax ε k h ht
  rw [← hlam, thresholdVal, div_le_iff₀ (thresholdDen_pos ε k t), mul_sum] at hval
  have hneg : ∑ j ∈ range (k + 1), binHalf k j * ((if t ≤ j then Real.exp ε else 1) * (h j - lam)) ≤ 0 := by
    rw [← sub_nonpos, ← sum_sub_distrib] at hval
    refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) hval
    ring
  have h3 : w a₀ * (2 ^ k * ∑ j ∈ range (k + 1),
      binHalf k j * ((if t ≤ j then Real.exp ε else 1) * (h j - lam))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw0 a₀) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
  have h4 := hsum.trans h3
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h4
  linarith

omit [Fintype υ] in
private lemma userCorrect_update_self (s g : υ → Fin k → Bool) (x : υ) (a : Fin k → Bool) :
    userCorrect (Function.update s x a) g x = #(univ.filter fun i : Fin k => g x i = a i) := by
  simp [userCorrect]

omit [Fintype υ] in
private lemma userCorrect_update_of_ne (s g : υ → Fin k → Bool) {x u : υ} (a : Fin k → Bool) (h : u ≠ x) :
    userCorrect (Function.update s x a) g u = userCorrect s g u := by
  simp [userCorrect, Function.update_of_ne h]

/-- Each vector of secrets is counted once for each value of the bits of the user `x`. -/
private lemma sum_update_user (x : υ) (f : (υ → Fin k → Bool) → ℝ) :
    ∑ s, ∑ a, f (Function.update s x a) = Fintype.card (Fin k → Bool) * ∑ s, f s := by
  let e : ((υ → Fin k → Bool) × (Fin k → Bool)) → ((υ → Fin k → Bool) × (Fin k → Bool)) :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have he : Function.Involutive e := fun p => by simp [e]
  have h1 := Equiv.sum_comp he.toPerm fun p => f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  refine Eq.trans h1 ?_
  simp [mul_sum]

/-- **The step for one user**, for one vector `g` of guesses. The function `H s` does not depend on the bits of the user `x`. -/
private lemma one_user_step {ε : ℝ} (hε : 0 ≤ ε) (x : υ) {g : υ → Fin k → Bool}
    {W : (υ → Fin k → Bool) → ℝ} (hW0 : ∀ s, 0 ≤ W s)
    (hW : ∀ s a, W s ≤ Real.exp ε * W (Function.update s x a))
    {H : (υ → Fin k → Bool) → ℕ → ℝ} (hH : ∀ s, Monotone (H s))
    (hHx : ∀ s a, H (Function.update s x a) = H s) :
    ∑ s, W s * H s (userCorrect s g x) ≤ ∑ s, W s * thresholdMax ε k (H s) := by
  have hN : (0 : ℝ) < Fintype.card (Fin k → Bool) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  rw [← sum_update_user x, ← sum_update_user x]
  refine sum_le_sum fun s _ => ?_
  simp only [hHx, userCorrect_update_self]
  rw [← sum_mul, mul_comm _ (thresholdMax ε k (H s))]
  refine sum_weight_le_thresholdMax hε (fun a => hW0 _) (fun a a' => ?_) (hH s) (g x)
  have := hW (Function.update s x a) a'
  rwa [Function.update_idem] at this

/-- The guesses give a partition of the outcomes. -/
private lemma sum_guess_real {Ω : Type*} [MeasurableSpace Ω]
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    ∑ g : υ → Fin k → Bool, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (υ → Fin k → Bool) := by
  have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := by
    intro s
    rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
    simp
  rw [sum_comm]
  simp [h1]

/-- **The product bound.** -/
theorem userAudit_prod_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    {h : υ → ℕ → ℝ} (hh : ∀ u, Monotone (h u)) (h0 : ∀ u c, 0 ≤ h u c) :
    auditMean M G (fun s g => ∏ u, h u (userCorrect s g u)) ≤ ∏ u, thresholdMax ε k (h u) := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have key : ∀ A : Finset υ,
      ∑ g : υ → Fin k → Bool, ∑ s, (M s).real (G ⁻¹' {g}) * ∏ u ∈ A, h u (userCorrect s g u) ≤
        (∏ u ∈ A, thresholdMax ε k (h u)) * Fintype.card (υ → Fin k → Bool) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using (sum_guess_real M G hG).le
    | insert x A hx ih =>
      rw [prod_insert hx, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (thresholdMax_nonneg ε k (h0 x)))
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      have hinv : ∀ s a, ∏ u ∈ A, h u (userCorrect (Function.update s x a) g u) =
          ∏ u ∈ A, h u (userCorrect s g u) := fun s a =>
        prod_congr rfl fun u hu => by rw [userCorrect_update_of_ne s g a (ne_of_mem_of_not_mem hu hx)]
      have hA : ∀ s, 0 ≤ ∏ u ∈ A, h u (userCorrect s g u) := fun s => prod_nonneg fun u _ => h0 u _
      have := one_user_step hε x (g := g)
        (W := fun s => (M s).real (G ⁻¹' {g}) * ∏ u ∈ A, h u (userCorrect s g u))
        (fun s => mul_nonneg measureReal_nonneg (hA s))
        (fun s a => by
          rw [hinv, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM s x a _ (hG g)) (hA s))
        (H := fun _ => h x) (fun _ => hh x) (fun _ _ => rfl)
      rw [mul_sum]
      calc _ = ∑ s, (M s).real (G ⁻¹' {g}) * (∏ u ∈ A, h u (userCorrect s g u)) *
            h x (userCorrect s g x) := sum_congr rfl fun s _ => by rw [prod_insert hx]; ring
        _ ≤ _ := this
        _ = _ := sum_congr rfl fun s _ => by ring
  rw [sum_comm]
  exact key univ

/-- The law of the guesses `y` for one user with the secret bits `a`, for the threshold `t`. -/
private noncomputable def userKernel (ε : ℝ) (t : ℕ) (a y : Fin k → Bool) : ℝ :=
  (if t ≤ #(univ.filter fun i : Fin k => y i = a i) then Real.exp ε else 1) /
    (2 ^ k * ∑ j ∈ range (k + 1), binHalf k j * (if t ≤ j then Real.exp ε else 1))

private lemma userKernel_pos (ε : ℝ) (t : ℕ) (a y : Fin k → Bool) : 0 < userKernel ε t a y :=
  div_pos (boost_pos ε t _) (mul_pos (by positivity) (thresholdDen_pos ε k t))

private lemma userKernel_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) (a a' y : Fin k → Bool) :
    userKernel ε t a y ≤ Real.exp ε * userKernel ε t a' y := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  unfold userKernel
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (by positivity) (thresholdDen_pos ε k t)).le
  split_ifs <;> nlinarith

private lemma userKernel_mean (ε : ℝ) (t : ℕ) (a : Fin k → Bool) (h : ℕ → ℝ) :
    ∑ y, userKernel ε t a y * h (#(univ.filter fun i : Fin k => y i = a i)) = thresholdVal ε k h t := by
  have h1 := sum_agree a fun j => (if t ≤ j then Real.exp ε else 1) * h j
  simp only [eq_comm (a := a _)] at h1
  simp only [userKernel, div_mul_eq_mul_div]
  rw [← sum_div, h1, mul_div_mul_left _ _ (by positivity), thresholdVal]
  congr 1
  exact sum_congr rfl fun j _ => by ring

private lemma userKernel_sum (ε : ℝ) (t : ℕ) (a : Fin k → Bool) : ∑ y, userKernel ε t a y = 1 := by
  have h1 := userKernel_mean ε t a fun _ => 1
  simp only [mul_one] at h1
  rw [h1, thresholdVal]
  simp only [mul_one]
  exact div_self (thresholdDen_pos ε k t).ne'

/-- A finite sum of point masses. -/
private lemma real_sum_pointMass {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- **The product bound is attained**, by a mechanism that treats the users independently. This holds for all functions `h u`;
the bound `userAudit_prod_le` needs nondecreasing functions with values `≥ 0`. -/
theorem userAudit_prod_attained {ε : ℝ} (hε : 0 ≤ ε) (h : υ → ℕ → ℝ) :
    letI : MeasurableSpace (υ → Fin k → Bool) := ⊤
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
      auditMean M id (fun s g => ∏ u, h u (userCorrect s g u)) = ∏ u, thresholdMax ε k (h u) := by
  classical
  let _ : MeasurableSpace (υ → Fin k → Bool) := ⊤
  have : DiscreteMeasurableSpace (υ → Fin k → Bool) := ⟨fun _ => trivial⟩
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  -- the best threshold for each user
  have ht : ∀ u, ∃ t, thresholdMax ε k (h u) = thresholdVal ε k (h u) t := fun u => by
    obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k + 1)) (thresholdVal ε k (h u))
    exact ⟨t, ht⟩
  choose t ht using ht
  let w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ := fun s g => ∏ u, userKernel ε (t u) (s u) (g u)
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => prod_nonneg fun u _ => (userKernel_pos ε (t u) _ _).le
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    simp only [w]
    rw [← Fintype.prod_sum fun u y => userKernel ε (t u) (s u) y]
    exact prod_eq_one fun u _ => userKernel_sum ε (t u) (s u)
  have hdp : ∀ s u a g, w s g ≤ Real.exp ε * w (Function.update s u a) g := by
    intro s u a g
    simp only [w]
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
      (fun v => userKernel ε (t v) (Function.update s u a v) (g v)) (mem_univ u), ← mul_assoc]
    have e : ∏ v ∈ univ.erase u, userKernel ε (t v) (Function.update s u a v) (g v) =
        ∏ v ∈ univ.erase u, userKernel ε (t v) (s v) (g v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [e, Function.update_self]
    exact mul_le_mul_of_nonneg_right (userKernel_le hε (t u) _ _ _)
      (prod_nonneg fun v _ => (userKernel_pos ε (t v) _ _).le)
  let M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S =>
    real_sum_pointMass (h0w s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0w s g, h1w, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdp s u a g
    · simp
  · have hN : (Fintype.card (υ → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    -- the mean is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * ∏ u, h u (userCorrect s g u) =
        ∏ u, thresholdMax ε k (h u) := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, w, ← prod_mul_distrib, userCorrect]
      rw [← Fintype.prod_sum fun u y => userKernel ε (t u) (s u) y *
        h u (#(univ.filter fun i : Fin k => y i = s u i))]
      exact prod_congr rfl fun u _ => by rw [userKernel_mean, ht]
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- The recursion for the tail probability: `n` users are left, and `s` guesses are already correct. -/
noncomputable def auditRec (ε : ℝ) (k v : ℕ) : ℕ → ℕ → ℝ
  | 0, s => if v ≤ s then 1 else 0
  | n + 1, s => thresholdMax ε k fun c => auditRec ε k v n (s + c)

theorem auditRec_nonneg (ε : ℝ) (k v n s : ℕ) : 0 ≤ auditRec ε k v n s := by
  induction n generalizing s with
  | zero => unfold auditRec; split_ifs <;> norm_num
  | succ n ih => exact thresholdMax_nonneg ε k fun c => ih (s + c)

theorem auditRec_mono (ε : ℝ) (k v n : ℕ) : Monotone (auditRec ε k v n) := by
  induction n with
  | zero =>
    intro a b hab
    unfold auditRec
    split_ifs
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  | succ n ih => exact fun a b hab => thresholdMax_mono ε k fun c => ih (Nat.add_le_add_right hab c)

/-- **The tail bound.** The probability of at least `v` correct guesses in total. -/
theorem userAudit_tail_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (v : ℕ) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ auditRec ε k v (Fintype.card υ) 0 := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have key : ∀ (A : Finset υ) (n : ℕ),
      ∑ g : υ → Fin k → Bool, ∑ s, (M s).real (G ⁻¹' {g}) * auditRec ε k v n (∑ u ∈ A, userCorrect s g u) ≤
        auditRec ε k v (n + #A) 0 * Fintype.card (υ → Fin k → Bool) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro n
      simp only [sum_empty, ← sum_mul, card_empty, add_zero]
      rw [sum_guess_real M G hG, mul_comm]
    | insert x A hx ih =>
      intro n
      have h1 := ih (n + 1)
      rw [card_insert_of_notMem hx, show n + (#A + 1) = n + 1 + #A by ring]
      refine le_trans (sum_le_sum fun g _ => ?_) h1
      have := one_user_step hε x (g := g) (W := fun s => (M s).real (G ⁻¹' {g}))
        (fun s => measureReal_nonneg) (fun s a => hM s x a _ (hG g))
        (H := fun s c => auditRec ε k v n (∑ u ∈ A, userCorrect s g u + c))
        (fun s a b hab => auditRec_mono ε k v n (Nat.add_le_add_left hab _))
        (fun s a => by
          have e : ∑ u ∈ A, userCorrect (Function.update s x a) g u = ∑ u ∈ A, userCorrect s g u :=
            sum_congr rfl fun u hu => userCorrect_update_of_ne s g a (ne_of_mem_of_not_mem hu hx)
          simp only [e])
      refine le_of_eq_of_le (sum_congr rfl fun s _ => ?_) this
      rw [sum_insert hx, add_comm]
  have h1 := key univ 0
  rw [zero_add, card_univ] at h1
  rw [sum_comm]
  exact h1

/-- The bound from the moment generating function. It is weaker than the recursion. -/
theorem userAudit_tail_le_chernoff {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (v : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ≤
      Real.exp (-(l * v)) * thresholdMax ε k (fun c => Real.exp (l * c)) ^ Fintype.card υ := by
  have h1 := userAudit_prod_le hε M hM G hG (h := fun _ c => Real.exp (l * c))
    (fun _ a b hab => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hab) hl))
    (fun _ c => (Real.exp_pos _).le)
  rw [prod_const, card_univ] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  unfold auditMean
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun s _ => ?_) (Nat.cast_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  -- Markov's inequality, pointwise
  beta_reduce
  rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum, ← Nat.cast_sum]
  split_ifs with hv
  · refine Real.one_le_exp ?_
    have : (v : ℝ) ≤ (∑ u, userCorrect s g u : ℕ) := Nat.cast_le.2 hv
    nlinarith [mul_le_mul_of_nonneg_left this hl]
  · exact (Real.exp_pos _).le

end DPLean
