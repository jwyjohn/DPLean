import DPLean.Auditing.UserLevel

/-!
# User-level auditing: conditionally independent guesses are not the worst case for the tail

Two users, two canaries for each user, `e^ε = 3`, and the event "at least `2` of the `4` guesses are correct". Here a mechanism
treats the users independently when, given the secrets, the guesses for the two users are independent, and the law of the guess
for each user depends only on the bits of this user: the joint probability is `P₁(g₁ | s₁) P₂(g₂ | s₂)`. It is not enough that
each guess reads only the bits of its own user: with one hidden random seed for both users such a mechanism can reach `39/44`
(a remark on paper, not a Lean theorem).

* `IsChannel3 P`: `P a g` is the probability of the guess `g` for the secret bits `a` of one user; the probabilities of each
  guess change by a factor of at most `3` between two secrets.
* `indepMech P`: the mechanism that uses the channel `P u` for the user `u`, independently. It is `ε`-DP for the replacement of all
  bits of one user (`userSecretDP_indepMech`).
* `indep_tail_two_le`: for each such mechanism the probability of the event is at most `87/100`.
* `indep_tail_two_attained`: one such mechanism has the probability `87/100`.

`DPLean.Auditing.UserLevelExample` shows that the largest probability over all mechanisms is `39/44 > 87/100`.
-/

open MeasureTheory Finset

namespace DPLean

/-- A guessing channel for one user with two canaries and `e^ε = 3`. -/
structure IsChannel3 (P : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) : Prop where
  nonneg : ∀ a g, 0 ≤ P a g
  sum_one : ∀ a, ∑ g, P a g = 1
  dp : ∀ a a' g, P a g ≤ 3 * P a' g

/-- The mechanism that uses the channel `P u` for the user `u`, independently. Its output is the guess. -/
noncomputable def indepMech (P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) (s : Fin 2 → Fin 2 → Bool) :
    Measure (Fin 2 → Fin 2 → Bool) :=
  ∑ g : Fin 2 → Fin 2 → Bool, ENNReal.ofReal (∏ u, P u (s u) (g u)) • Measure.dirac g

/-- A finite sum of point masses. -/
private lemma indep_real_sum_pointMass {w : (Fin 2 → Fin 2 → Bool) → ℝ} (hw : ∀ g, 0 ≤ w g)
    (S : Set (Fin 2 → Fin 2 → Bool)) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

private lemma indep_prod_nonneg {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u))
    (s g : Fin 2 → Fin 2 → Bool) : 0 ≤ ∏ u, P u (s u) (g u) :=
  prod_nonneg fun u _ => (hP u).nonneg _ _

theorem isProbabilityMeasure_indepMech {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u))
    (s : Fin 2 → Fin 2 → Bool) : IsProbabilityMeasure (indepMech P s) := by
  have h1 : ∑ g : Fin 2 → Fin 2 → Bool, ∏ u, P u (s u) (g u) = 1 := by
    rw [← Fintype.prod_sum fun u y => P u (s u) y]
    exact prod_eq_one fun u _ => (hP u).sum_one (s u)
  refine ⟨?_⟩
  rw [indepMech, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => indep_prod_nonneg hP s g, h1, ENNReal.ofReal_one]

/-- The probability of one guess. -/
theorem indepMech_real_singleton {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u))
    (s g : Fin 2 → Fin 2 → Bool) : (indepMech P s).real {g} = ∏ u, P u (s u) (g u) := by
  classical
  rw [indepMech, indep_real_sum_pointMass (indep_prod_nonneg hP s)]
  simp

theorem userSecretDP_indepMech {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u)) :
    UserSecretDP (Real.log 3) (indepMech P) := by
  classical
  intro s u a S _
  rw [Real.exp_log (by norm_num), indepMech, indepMech, indep_real_sum_pointMass (indep_prod_nonneg hP _),
    indep_real_sum_pointMass (indep_prod_nonneg hP _), mul_sum]
  refine sum_le_sum fun g _ => ?_
  split_ifs
  · -- only the factor of the user `u` changes
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
      (fun v => P v (Function.update s u a v) (g v)) (mem_univ u), ← mul_assoc]
    have e : ∏ v ∈ univ.erase u, P v (Function.update s u a v) (g v) = ∏ v ∈ univ.erase u, P v (s v) (g v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [e, Function.update_self]
    exact mul_le_mul_of_nonneg_right ((hP u).dp _ _ _) (prod_nonneg fun v _ => (hP v).nonneg _ _)
  · simp

/-- One-user sums: the total weight of the pairs (secret, guess), with a factor `h` of the number of correct bits. -/
private noncomputable def userSum (Q : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ a, ∑ y, Q a y * h (#(univ.filter fun i : Fin 2 => y i = a i))

private lemma sum_bool_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ a, f a = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have h : (univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- The expansion of `userSum` by the number of correct bits. -/
private lemma userSum_eq (Q : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) (h : ℕ → ℝ) :
    userSum Q h =
      (Q ![true, true] ![false, false] + Q ![true, false] ![false, true] +
        Q ![false, true] ![true, false] + Q ![false, false] ![true, true]) * h 0 +
      (Q ![true, false] ![false, false] + Q ![false, true] ![false, false] +
        Q ![true, true] ![false, true] + Q ![false, false] ![false, true] +
        Q ![true, true] ![true, false] + Q ![false, false] ![true, false] +
        Q ![true, false] ![true, true] + Q ![false, true] ![true, true]) * h 1 +
      (Q ![false, false] ![false, false] + Q ![false, true] ![false, true] +
        Q ![true, false] ![true, false] + Q ![true, true] ![true, true]) * h 2 := by
  have c : ∀ a b a' b' : Bool, #(univ.filter fun i : Fin 2 => (![a, b] : Fin 2 → Bool) i = ![a', b'] i) =
      (if a = a' then 1 else 0) + (if b = b' then 1 else 0) := by decide
  simp only [userSum, sum_bool_two, c]
  norm_num
  ring

/-- The mean of a product of one-user functions factorises. -/
private lemma sum_sum_indep (P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) (h₀ h₁ : ℕ → ℝ) :
    ∑ s : Fin 2 → Fin 2 → Bool, ∑ g : Fin 2 → Fin 2 → Bool,
      (∏ u, P u (s u) (g u)) * (h₀ (userCorrect s g 0) * h₁ (userCorrect s g 1)) =
      userSum (P 0) h₀ * userSum (P 1) h₁ := by
  let h : Fin 2 → ℕ → ℝ := ![h₀, h₁]
  let f : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun u a y =>
    P u a y * h u (#(univ.filter fun i : Fin 2 => y i = a i))
  have e : ∏ u, ∑ a, ∑ y, f u a y = userSum (P 0) h₀ * userSum (P 1) h₁ := by
    rw [Fin.prod_univ_two]; rfl
  rw [← e, Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [Fin.prod_univ_two, f, h, userCorrect, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def ind (j c : ℕ) : ℝ := if c = j then 1 else 0

/-- The probability of the event is one minus the probability of at most one correct guess. -/
private lemma auditMean_indep {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u)) :
    auditMean (indepMech P) id (fun s g => if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) =
      (userSum (P 0) (fun _ => 1) * userSum (P 1) (fun _ => 1) -
        (userSum (P 0) (ind 0) * userSum (P 1) (ind 0) + userSum (P 0) (ind 0) * userSum (P 1) (ind 1) +
          userSum (P 0) (ind 1) * userSum (P 1) (ind 0))) / 16 := by
  have hc : (Fintype.card (Fin 2 → Fin 2 → Bool) : ℝ) = 16 := by simp
  rw [auditMean, hc]
  congr 1
  simp only [← sum_sum_indep, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun g _ => ?_
  rw [Set.preimage_id, indepMech_real_singleton hP, ← mul_add, ← mul_add, ← mul_sub, Fin.sum_univ_two]
  congr 1
  generalize userCorrect s g 0 = m
  generalize userCorrect s g 1 = n
  unfold ind
  rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp
  omega

/-- The inequality for the count weights of two users. The proof is a nonnegative combination of products of the constraints. -/
private lemma fail_ge {a b c x y z : ℝ} (h1 : c ≤ 3 * a) (h2 : b ≤ 6 * a) (h3 : b ≤ 6 * c) (h4 : 2 * c ≤ 3 * b)
    (k1 : z ≤ 3 * x) (k2 : y ≤ 6 * x) (k3 : y ≤ 6 * z) (k4 : 2 * z ≤ 3 * y) :
    13 / 100 * ((a + b + c) * (x + y + z)) ≤ a * x + a * y + b * x := by
  rw [← sub_nonneg] at h1 h2 h3 h4 k1 k2 k3 k4
  linarith [mul_nonneg h1 k3, mul_nonneg h1 k4, mul_nonneg h2 k1, mul_nonneg h2 k2, mul_nonneg h2 k4,
    mul_nonneg h3 k1, mul_nonneg h4 k1, mul_nonneg h4 k2]

/-- The constraints on the count weights of one user. -/
private lemma userSum_constraints {Q : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hQ : IsChannel3 Q) :
    userSum Q (fun _ => 1) = 4 ∧ userSum Q (ind 0) + userSum Q (ind 1) + userSum Q (ind 2) = 4 ∧
      userSum Q (ind 2) ≤ 3 * userSum Q (ind 0) ∧ userSum Q (ind 1) ≤ 6 * userSum Q (ind 0) ∧
      userSum Q (ind 1) ≤ 6 * userSum Q (ind 2) ∧ 2 * userSum Q (ind 2) ≤ 3 * userSum Q (ind 1) := by
  have h1 : userSum Q (fun _ => 1) = 4 := by
    simp only [userSum, mul_one, hQ.sum_one]
    simp
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]
    simp only [userSum_eq, ind]
    norm_num
  all_goals
    simp only [userSum_eq, ind]
    norm_num
    have d := hQ.dp
    have d1 := fun a a' => d a a' ![false, false]
    have d2 := fun a a' => d a a' ![false, true]
    have d3 := fun a a' => d a a' ![true, false]
    have d4 := fun a a' => d a a' ![true, true]
    generalize ![false, false] = A at *
    generalize ![false, true] = B at *
    generalize ![true, false] = C at *
    generalize ![true, true] = D at *
    linarith [d1 A D, d1 C D, d1 B D, d1 C A, d1 B A, d1 A C, d1 A B,
      d2 B C, d2 D C, d2 A C, d2 D B, d2 A B, d2 B D, d2 B A,
      d3 C B, d3 D B, d3 A B, d3 D C, d3 A C, d3 C D, d3 C A,
      d4 D A, d4 C A, d4 B A, d4 C D, d4 B D, d4 D C, d4 D B]

/-- **Independent users reach at most `87/100`.** -/
theorem indep_tail_two_le {P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ} (hP : ∀ u, IsChannel3 (P u)) :
    auditMean (indepMech P) id (fun s g => if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ 87 / 100 := by
  rw [auditMean_indep hP]
  obtain ⟨t, s, h1, h2, h3, h4⟩ := userSum_constraints (hP 0)
  obtain ⟨t', s', k1, k2, k3, k4⟩ := userSum_constraints (hP 1)
  have h := fail_ge h1 h2 h3 h4 k1 k2 k3 k4
  rw [s, s'] at h
  rw [t, t']
  linarith

/-- **The value `87/100` is attained** by independent users. -/
theorem indep_tail_two_attained :
    ∃ P : Fin 2 → (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ, (∀ u, IsChannel3 (P u)) ∧
      auditMean (indepMech P) id (fun s g => if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) = 87 / 100 := by
  let Q : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ := fun a y =>
    if #(univ.filter fun i : Fin 2 => y i = a i) = 0 then 1 / 10 else 3 / 10
  have c : ∀ a b a' b' : Bool, #(univ.filter fun i : Fin 2 => (![a, b] : Fin 2 → Bool) i = ![a', b'] i) =
      (if a = a' then 1 else 0) + (if b = b' then 1 else 0) := by decide
  have hQ : IsChannel3 Q := by
    refine ⟨fun a g => ?_, fun a => ?_, fun a a' g => ?_⟩
    · simp only [Q]; split_ifs <;> norm_num
    · obtain ⟨x, y, rfl⟩ : ∃ x y, a = ![x, y] := ⟨a 0, a 1, by ext i; fin_cases i <;> rfl⟩
      simp only [sum_bool_two, Q, c]
      cases x <;> cases y <;> norm_num
    · simp only [Q]; split_ifs <;> norm_num
  refine ⟨fun _ => Q, fun _ => hQ, ?_⟩
  rw [auditMean_indep fun _ => hQ, (userSum_constraints hQ).1]
  simp only [userSum_eq, Q, c, ind]
  norm_num

end DPLean
