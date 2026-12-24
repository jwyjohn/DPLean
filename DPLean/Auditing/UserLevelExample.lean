import DPLean.Auditing.UserLevel

/-!
# User-level auditing: an exact example with two users and two canaries

`DPLean.Auditing.UserLevel` gives a recursion that bounds the probability of at least `v` correct guesses. This file computes one
case exactly: two users, two canaries for each user, `e^ε = 3`, and the event "at least `2` of the `4` guesses are correct".

* `userAudit_tail_two_le`: for each mechanism that is `ε`-DP for the replacement of all bits of one user, the probability is at
  most `39/44`.
* `userAudit_tail_two_attained`: one mechanism has the probability `39/44`.
* `auditRec_two`: the recursion of `userAudit_tail_le` gives `89/100` in this case. So the recursion is a valid bound, but it is
  not the exact value (`userAudit_tail_two_lt_auditRec`).

`DPLean.Auditing.UserLevelIndependent` shows that mechanisms in which the guesses for the two users are conditionally independent
(a product of two channels) reach only `87/100`. So, for the tail probability, such mechanisms are not the worst case:
`87/100 < 39/44 < 89/100`.
-/

open MeasureTheory Finset

namespace DPLean

/-- The secrets whose agreement with the guesses `g` is given by the four bits `a b` (first user) and `c d` (second user). -/
private def secOf (g : Fin 2 → Fin 2 → Bool) (a b c d : Bool) : Fin 2 → Fin 2 → Bool :=
  ![![g 0 0 == a, g 0 1 == b], ![g 1 0 == c, g 1 1 == d]]

private lemma secOf_update_zero (g : Fin 2 → Fin 2 → Bool) (a b c d a' b' : Bool) :
    Function.update (secOf g a b c d) 0 ![g 0 0 == a', g 0 1 == b'] = secOf g a' b' c d := by
  funext u i
  fin_cases u <;> simp [secOf]

private lemma secOf_update_one (g : Fin 2 → Fin 2 → Bool) (a b c d c' d' : Bool) :
    Function.update (secOf g a b c d) 1 ![g 1 0 == c', g 1 1 == d'] = secOf g a b c' d' := by
  funext u i
  fin_cases u <;> simp [secOf]

private lemma userCorrect_secOf_zero (g : Fin 2 → Fin 2 → Bool) (a b c d : Bool) :
    userCorrect (secOf g a b c d) g 0 = a.toNat + b.toNat := by
  have h : ∀ x y : Bool, (if x = (x == y) then 1 else 0) = y.toNat := by decide
  rw [userCorrect, card_filter, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (h (g 0 0) a) (h (g 0 1) b)

private lemma userCorrect_secOf_one (g : Fin 2 → Fin 2 → Bool) (a b c d : Bool) :
    userCorrect (secOf g a b c d) g 1 = c.toNat + d.toNat := by
  have h : ∀ x y : Bool, (if x = (x == y) then 1 else 0) = y.toNat := by decide
  rw [userCorrect, card_filter, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (h (g 1 0) c) (h (g 1 1) d)

private lemma userCorrect_comm (s g : Fin 2 → Fin 2 → Bool) (u : Fin 2) : userCorrect s g u = userCorrect g s u := by
  simp only [userCorrect, eq_comm]

private lemma userCorrect_le_two (s g : Fin 2 → Fin 2 → Bool) (u : Fin 2) : userCorrect s g u ≤ 2 :=
  (card_le_univ _).trans_eq (Fintype.card_fin 2)

/-- A sum over the secrets is a sum over the four agreement bits. -/
private lemma sum_secOf (g : Fin 2 → Fin 2 → Bool) (f : (Fin 2 → Fin 2 → Bool) → ℝ) :
    ∑ s, f s = ∑ a, ∑ b, ∑ c, ∑ d, f (secOf g a b c d) := by
  have hb : ∀ x y : Bool, (x == (x == y)) = y := by decide
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 2 → Fin 2 → Bool) :=
    { toFun := fun p => secOf g p.1 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun s => (g 0 0 == s 0 0, g 0 1 == s 0 1, g 1 0 == s 1 0, g 1 1 == s 1 1)
      left_inv := fun p => by simp [secOf, hb]
      right_inv := fun s => by
        funext u i
        fin_cases u <;> fin_cases i <;> simp [secOf, hb] }
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_prod_type]
  rfl

/-- **The linear inequality** for one vector of guesses. The bits say which guesses are correct. The proof is an explicit
nonnegative combination of the inequalities of differential privacy. -/
private lemma tail_two_linear {x : Bool → Bool → Bool → Bool → ℝ}
    (h0 : ∀ a b c d a' b', x a b c d ≤ 3 * x a' b' c d) (h1 : ∀ a b c d c' d', x a b c d ≤ 3 * x a b c' d') :
    ∑ a, ∑ b, ∑ c, ∑ d, x a b c d * (if 2 ≤ a.toNat + b.toNat + (c.toNat + d.toNat) then 1 else 0) ≤
      39 / 44 * ∑ a, ∑ b, ∑ c, ∑ d, x a b c d := by
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false]
  norm_num
  -- all guesses correct: compare with two correct guesses for one user
  have g1 := h0 true true true true false false
  have g2 := h1 true true true true false false
  -- two correct guesses for one user, none for the other user
  have c1 := h1 false false true true false false
  have c2 := h1 false false true true true false
  have c3 := h1 false false true true false true
  have c4 := h0 true true false false false false
  have c5 := h0 true true false false true false
  have c6 := h0 true true false false false true
  -- one correct guess for each user
  have d1 := h0 true false true false false false
  have d2 := h0 true false false true false false
  have d3 := h0 false true true false false false
  have d4 := h0 false true false true false false
  have d5 := h1 true false true false false false
  have d6 := h1 true false false true false false
  have d7 := h1 false true true false false false
  have d8 := h1 false true false true false false
  -- three correct guesses
  have f1 := h1 true false true true false false
  have f2 := h1 false true true true false false
  have f3 := h0 true true true false false false
  have f4 := h0 true true false true false false
  linarith

/-- **The exact bound.** Two users, two canaries for each user, `e^ε = 3`: at least two correct guesses have a probability of at
most `39/44`. -/
theorem userAudit_tail_two_le {Ω : Type*} [MeasurableSpace Ω]
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP (Real.log 3) M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ 39 / 44 := by
  have hE : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin 2 → Fin 2 → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_secOf g, sum_secOf g]
  simp only [Fin.sum_univ_two, userCorrect_secOf_zero, userCorrect_secOf_one]
  refine tail_two_linear (x := fun a b c d => (M (secOf g a b c d)).real (G ⁻¹' {g})) ?_ ?_
  · intro a b c d a' b'
    have := hM (secOf g a b c d) 0 ![g 0 0 == a', g 0 1 == b'] _ (hG g)
    rwa [hE, secOf_update_zero] at this
  · intro a b c d c' d'
    have := hM (secOf g a b c d) 1 ![g 1 0 == c', g 1 1 == d'] _ (hG g)
    rwa [hE, secOf_update_one] at this

/-- The probability of one vector of guesses with `i` and `j` correct guesses for the two users, in the worst mechanism. -/
private noncomputable def worstProb (i j : ℕ) : ℝ := if i + j ≤ 1 then 1 / 44 else if i + j = 4 then 9 / 44 else 3 / 44

private lemma worstProb_nonneg (i j : ℕ) : 0 ≤ worstProb i j := by
  unfold worstProb
  split_ifs <;> norm_num

private lemma worstProb_comm (i j : ℕ) : worstProb i j = worstProb j i := by
  simp only [worstProb, add_comm]

private lemma worstProb_le {i i' j : ℕ} (hi : i ≤ 2) (hi' : i' ≤ 2) (hj : j ≤ 2) :
    worstProb i j ≤ 3 * worstProb i' j := by
  unfold worstProb
  split_ifs <;> first | omega | norm_num

/-- A finite sum of point masses. -/
private lemma real_sum_pointMass' {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- **The bound `39/44` is attained.** -/
theorem userAudit_tail_two_attained :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP (Real.log 3) M ∧
      auditMean M id (fun s g => if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) = 39 / 44 := by
  classical
  have : DiscreteMeasurableSpace (Fin 2 → Fin 2 → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  have hE : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  let w : (Fin 2 → Fin 2 → Bool) → (Fin 2 → Fin 2 → Bool) → ℝ := fun s g =>
    worstProb (userCorrect s g 0) (userCorrect s g 1)
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => worstProb_nonneg _ _
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    simp only [w, userCorrect_comm s]
    rw [sum_secOf s]
    simp only [userCorrect_secOf_zero, userCorrect_secOf_one, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false,
      worstProb]
    norm_num
  have hdp : ∀ s u a g, w s g ≤ 3 * w (Function.update s u a) g := by
    intro s u a g
    have hne : ∀ v, v ≠ u → userCorrect (Function.update s u a) g v = userCorrect s g v := fun v hv => by
      simp [userCorrect, Function.update_of_ne hv]
    simp only [w]
    fin_cases u
    · rw [hne 1 (by decide)]
      exact worstProb_le (userCorrect_le_two _ _ _) (userCorrect_le_two _ _ _) (userCorrect_le_two _ _ _)
    · rw [hne 0 (by decide), worstProb_comm, worstProb_comm (userCorrect s g 0)]
      exact worstProb_le (userCorrect_le_two _ _ _) (userCorrect_le_two _ _ _) (userCorrect_le_two _ _ _)
  let M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass' (h0w s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0w s g, h1w, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM, mul_sum, hE]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdp s u a g
    · simp
  · -- the probability is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * (if 2 ≤ ∑ u, userCorrect s g u then 1 else 0) = (39 / 44 : ℝ) := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, w, userCorrect_comm s, Fin.sum_univ_two]
      rw [sum_secOf s]
      simp only [userCorrect_secOf_zero, userCorrect_secOf_one, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false,
        worstProb]
      norm_num
    have hN : (Fintype.card (Fin 2 → Fin 2 → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- `thresholdMax` for two canaries and `e^ε = 3`, as a maximum of four numbers. -/
private lemma thresholdMax_two_eq {h : ℕ → ℝ} {m : ℝ}
    (h0 : (h 0 + 2 * h 1 + h 2) / 4 ≤ m) (h1 : (h 0 + 6 * h 1 + 3 * h 2) / 10 ≤ m)
    (h2 : (h 0 + 2 * h 1 + 3 * h 2) / 6 ≤ m)
    (hm : m = (h 0 + 6 * h 1 + 3 * h 2) / 10 ∨ m = (h 0 + 2 * h 1 + 3 * h 2) / 6) :
    thresholdMax (Real.log 3) 2 h = m := by
  have hE : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have v0 : thresholdVal (Real.log 3) 2 h 0 = (h 0 + 2 * h 1 + h 2) / 4 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v1 : thresholdVal (Real.log 3) 2 h 1 = (h 0 + 6 * h 1 + 3 * h 2) / 10 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v2 : thresholdVal (Real.log 3) 2 h 2 = (h 0 + 2 * h 1 + 3 * h 2) / 6 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  have v3 : thresholdVal (Real.log 3) 2 h 3 = (h 0 + 2 * h 1 + h 2) / 4 := by
    simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero, hE]
    norm_num [Nat.choose]
    ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) ?_
  · have ht : t < 4 := mem_range.1 ht
    interval_cases t
    · exact v0.trans_le h0
    · exact v1.trans_le h1
    · exact v2.trans_le h2
    · exact v3.trans_le h0
  · rcases hm with hm | hm
    · rw [hm, ← v1]
      exact thresholdVal_le_thresholdMax _ 2 h (by norm_num)
    · rw [hm, ← v2]
      exact thresholdVal_le_thresholdMax _ 2 h (by norm_num)

/-- The recursion of `userAudit_tail_le` gives `89/100` in this case. -/
theorem auditRec_two : auditRec (Real.log 3) 2 2 2 0 = 89 / 100 := by
  -- one user is left, and `0`, `1` or `2` guesses are already correct
  have r0 : auditRec (Real.log 3) 2 2 1 0 = 1 / 2 := by
    refine thresholdMax_two_eq ?_ ?_ ?_ (Or.inr ?_) <;> norm_num [auditRec]
  have r1 : auditRec (Real.log 3) 2 2 1 1 = 9 / 10 := by
    refine thresholdMax_two_eq ?_ ?_ ?_ (Or.inl ?_) <;> norm_num [auditRec]
  have r2 : auditRec (Real.log 3) 2 2 1 2 = 1 := by
    refine thresholdMax_two_eq ?_ ?_ ?_ (Or.inl ?_) <;> norm_num [auditRec]
  refine thresholdMax_two_eq ?_ ?_ ?_ (Or.inl ?_) <;> simp only [zero_add, r0, r1, r2] <;> norm_num

/-- So the recursion is not the exact value. -/
theorem userAudit_tail_two_lt_auditRec : (39 : ℝ) / 44 < auditRec (Real.log 3) 2 2 2 0 := by
  rw [auditRec_two]; norm_num

end DPLean
