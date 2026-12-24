import DPLean.Auditing.OverlappingUnits
import DPLean.Auditing.TwoUsersExact

/-!
# One-run auditing with two overlapping privacy units: the exact bounds for a 2 × 3 grid

The setting. This is the setting of `DPLean.Auditing.OverlappingUnits` with one more hospital. There are two users and three
hospitals, and one canary for each pair (user, hospital). So there are six independent uniform secret bits `s u h`. The mechanism
is `ε₁`-DP for the replacement of the three bits of one user (`UserSecretDP`), and `ε₂`-DP for the replacement of the two bits of
one hospital (`ColSecretDP`). Write `a = e^ε₁`, `b = e^ε₂`, and `W` for the number of correct guesses (`gridCorrect`).

The results. The exact maxima over all mechanisms with both guarantees and all auditors:

* `P[W ≥ 6]`: `gridTwoThreeTail6 a b`, for `ε₁ ≤ ε₂ ≤ 2 ε₁` (`gridTwoThree_tail6_le`, `gridTwoThree_tail6_attained`);
* `P[W ≥ 1]`: `gridTwoThreeTail1 a b`, for `ε₁ ≤ ε₂ ≤ 2 ε₁` (`gridTwoThree_tail1_le`, `gridTwoThree_tail1_attained`);
* the mean of `W`: `gridTwoThreeMean a`, for `ε₁ = ε₂` (`gridTwoThree_mean_le`, `gridTwoThree_mean_attained`). There are two
  formulas, one for `a ≤ 5` and one for `a ≥ 5`;
* `P[W ≥ v]` for `v = 2, 3, 4, 5`: `gridTwoThreeTail2 a`, ..., `gridTwoThreeTail5 a`, for `ε₁ = ε₂` (`gridTwoThree_tail2_le`,
  `gridTwoThree_tail2_attained`, and the theorems with `3`, `4`, `5`).

At equal budgets the two extreme values are `a² / (a² + 17 a + 46)` and `(46 a² + 17 a) / (46 a² + 17 a + 1)`
(`gridTwoThreeTail6_self`, `gridTwoThreeTail1_self`). The numbers `1, 17, 46` count the patterns at distance `0, 1, 2`.

Does the hospital guarantee change the maximum? We compare with the maximum for the user guarantee alone. For a tail this is
`twoUserMax ε 3 v` of `DPLean.Auditing.TwoUsersExact`; for the mean it is `gridTwoThreeMeanUser a` (`userAudit_gridTwoThree_mean_le`,
`userAudit_gridTwoThree_mean_attained`).

* `v = 1` and `v = 6`: it gives a strictly smaller maximum if `b < a²` (`gridTwoThreeTail1_lt_twoUserMax`,
  `gridTwoThreeTail6_lt_twoUserMax`). At `b = a²` the values are the same (`twoUserMax_three_one`, `twoUserMax_three_six`).
* `v = 2` and `v = 5`: it does not change the maximum if `ε₂ ≥ ε₁` (`twoUserMax_three_two`, `twoUserMax_three_five`). The upper
  bounds use only the user guarantee, and they are attained by mechanisms that are also `ε₁`-DP for one hospital.
* `v = 3`: at equal budgets it gives a strictly smaller maximum if `1 < a < 14` (`gridTwoThreeTail3_lt_twoUserMax`). For `a ≥ 14`
  it does not change the maximum (`twoUserMax_three_three`).
* `v = 4`: at equal budgets it gives a strictly smaller maximum if `a > 1` (`gridTwoThreeTail4_lt_twoUserMax`).
* The mean: at equal budgets it gives a strictly smaller maximum if `a > 1` and `a ≠ 5` (`gridTwoThreeMean_lt_user`). At `a = 5`
  the two maxima are both `4` (`gridTwoThreeMean_five`).

The proof. Fix the guesses. The likelihoods of the 64 secrets are 64 numbers, one for each pattern of correct guesses. The
permutations of the users and of the hospitals give 13 orbits of patterns. The means over the orbits satisfy the inequalities of
differential privacy (`GridTwoThreeIneq`). Each upper bound is a sum of these inequalities with explicit weights. For
`v = 2`, for `v = 5`, and for `v = 3` with `a ≥ 14`, the upper bound comes from the theorem for two users, `twoUserAudit_tail_le`. The mechanisms output a
vector of guesses. For equal budgets the weight of a pattern of correct guesses is a power of `a` with the exponent `0`, `1` or `2`:
the exponent is `twoUserLevel v t` for a threshold `t`, or it comes from the smallest number of users and hospitals that cover the
pattern (`coverClass`). For the two extreme tails with unequal budgets the weights contain `b`: the mechanism for "at least one
correct guess" uses the weights `1, a, b, a²` on the patterns of correct guesses, and the mechanism for "all correct" uses the
reciprocal weights on the patterns of errors.

Limits. Pure DP only. One grid size: two users, three hospitals, one canary for each cell. The bounds are for uniform independent
secret bits. The mean and the tails `v = 3, 4` have exact values only for equal budgets `ε₁ = ε₂` (for `v = 3` and `a ≥ 14` the
value is also exact for `ε₂ ≥ ε₁`). The extreme tails have exact values for `ε₁ ≤ ε₂ ≤ 2 ε₁`; for `ε₂ > 2 ε₁` the hospital
guarantee follows from the user guarantee, and the exact values are the values at `b = a²`. So the open range is
`ε₁ < ε₂ < 2 ε₁`, for the mean, for `v = 4`, and for `v = 3` with `a < 14`.

Earlier work. One-run auditing is from Steinke, Nasr and Jagielski (arXiv 2305.08846). Training with records that belong to
several users is the model of Ganesh, McKenna and McMahan (arXiv 2503.03622). The two extreme values follow from a known distance
argument (Alvim et al., arXiv 1109.6761): for equal budgets directly, for unequal budgets by the same argument with the costs
`1, a, b, a²` and the multiplicities `1, 14, 3, 46`. Xu and Zhao (arXiv 2511.10226) describe the extreme points of the feasible
posteriors of pure DP. In a search on 24 December 2026 we did not find the seven formulas together.
-/

open MeasureTheory Finset

namespace DPLean

/-! ### The seven formulas -/

/-- The bound for the probability of six correct guesses, with `a = e^ε₁` (user) and `b = e^ε₂` (hospital). It is an upper bound for
all budgets, and the exact maximum for `1 ≤ a ≤ b ≤ a²`. -/
noncomputable def gridTwoThreeTail6 (a b : ℝ) : ℝ := 1 / (1 + 14 / a + 3 / b + 46 / a ^ 2)

/-- The bound for the probability of at least one correct guess. It is an upper bound for all budgets, and the exact maximum for
`1 ≤ a ≤ b ≤ a²`. -/
noncomputable def gridTwoThreeTail1 (a b : ℝ) : ℝ := 1 - 1 / (1 + 14 * a + 3 * b + 46 * a ^ 2)

/-- The largest mean of the number of correct guesses for equal budgets. The two formulas agree at `a = 5`. -/
noncomputable def gridTwoThreeMean (a : ℝ) : ℝ :=
  if a ≤ 5 then 12 * (3 * a ^ 2 + 11 * a + 2) / (7 * a ^ 2 + 41 * a + 16)
  else 6 * (a ^ 2 + 12 * a + 19) / (a ^ 2 + 17 * a + 46)

/-- The largest probability of at least two correct guesses. -/
noncomputable def gridTwoThreeTail2 (a : ℝ) : ℝ := (16 * a ^ 2 + 41 * a) / (16 * a ^ 2 + 41 * a + 7)

/-- The largest probability of at least three correct guesses, for equal budgets. -/
noncomputable def gridTwoThreeTail3 (a : ℝ) : ℝ := (a ^ 2 + 41 * a) / (a ^ 2 + 41 * a + 22)

/-- The largest probability of at least four correct guesses, for equal budgets. -/
noncomputable def gridTwoThreeTail4 (a : ℝ) : ℝ := 22 * a ^ 2 / (22 * a ^ 2 + 41 * a + 1)

/-- The largest probability of at least five correct guesses. -/
noncomputable def gridTwoThreeTail5 (a : ℝ) : ℝ := 7 * a ^ 2 / (7 * a ^ 2 + 41 * a + 16)

/-- The largest mean of the number of correct guesses for the user guarantee alone. -/
noncomputable def gridTwoThreeMeanUser (a : ℝ) : ℝ :=
  if a ≤ 5 then 3 * (1 + 3 * a) / (2 * (1 + a)) else 6 * (3 + a) / (7 + a)

private lemma tail6_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gridTwoThreeTail6 a b = a ^ 2 * b / (a ^ 2 * b + 14 * a * b + 3 * a ^ 2 + 46 * b) := by
  unfold gridTwoThreeTail6
  field_simp

/-- Equal budgets: the numbers of patterns at distance `0, 1, 2` are `1, 17, 46`. -/
theorem gridTwoThreeTail6_self {a : ℝ} (ha : 0 < a) : gridTwoThreeTail6 a a = a ^ 2 / (a ^ 2 + 17 * a + 46) := by
  rw [tail6_eq ha ha, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gridTwoThreeTail1_self {a : ℝ} (ha : 0 < a) :
    gridTwoThreeTail1 a a = (46 * a ^ 2 + 17 * a) / (46 * a ^ 2 + 17 * a + 1) := by
  unfold gridTwoThreeTail1
  rw [one_sub_div (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gridTwoThreeTail6_sq {a : ℝ} (ha : 0 < a) : gridTwoThreeTail6 a (a ^ 2) = a ^ 2 / (7 + a) ^ 2 := by
  rw [tail6_eq ha (by positivity), div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gridTwoThreeTail1_sq (a : ℝ) : gridTwoThreeTail1 a (a ^ 2) = 1 - 1 / (1 + 7 * a) ^ 2 := by
  unfold gridTwoThreeTail1
  congr 2
  ring

theorem gridTwoThreeMean_three : gridTwoThreeMean 3 = 372 / 101 := by
  norm_num [gridTwoThreeMean]

/-- At `a = 5` the hospital guarantee does not change the maximum of the mean. -/
theorem gridTwoThreeMean_five : gridTwoThreeMean 5 = 4 ∧ gridTwoThreeMeanUser 5 = 4 := by
  norm_num [gridTwoThreeMean, gridTwoThreeMeanUser]

/-- For `a > 1` with `a ≠ 5`, a hospital guarantee that is as strong as the user guarantee gives a strictly smaller mean. -/
theorem gridTwoThreeMean_lt_user {a : ℝ} (ha : 1 < a) (h5 : a ≠ 5) : gridTwoThreeMean a < gridTwoThreeMeanUser a := by
  have ha0 : 0 < a := by linarith
  unfold gridTwoThreeMean gridTwoThreeMeanUser
  split_ifs with h
  · have h' : a < 5 := lt_of_le_of_ne h h5
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < 9 * a * ((a - 1) * (5 - a)) := mul_pos (by positivity) (mul_pos (sub_pos.2 ha) (sub_pos.2 h'))
    nlinarith
  · have h' : 5 < a := not_le.1 h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 h')]

/-! ### The reduction to 13 orbits -/

private lemma exp_two_mul_eq' (ε : ℝ) : Real.exp (2 * ε) = Real.exp ε ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

/-- The secrets whose agreement with the guesses `g` is given by the bits `a b c` (first user) and `d e f` (second user). -/
private def sec (g : Fin 2 → Fin 3 → Bool) (a b c d e f : Bool) : Fin 2 → Fin 3 → Bool :=
  ![![g 0 0 == a, g 0 1 == b, g 0 2 == c], ![g 1 0 == d, g 1 1 == e, g 1 2 == f]]

private lemma sec_user_zero (g : Fin 2 → Fin 3 → Bool) (a b c d e f a' b' c' : Bool) :
    Function.update (sec g a b c d e f) 0 ![g 0 0 == a', g 0 1 == b', g 0 2 == c'] = sec g a' b' c' d e f := by
  funext u i
  fin_cases u <;> simp [sec]

private lemma sec_user_one (g : Fin 2 → Fin 3 → Bool) (a b c d e f d' e' f' : Bool) :
    Function.update (sec g a b c d e f) 1 ![g 1 0 == d', g 1 1 == e', g 1 2 == f'] = sec g a b c d' e' f' := by
  funext u i
  fin_cases u <;> simp [sec]

private lemma sec_col_zero (g : Fin 2 → Fin 3 → Bool) (a b c d e f a' d' : Bool) :
    (fun u => Function.update (sec g a b c d e f u) 0 ((![g 0 0 == a', g 1 0 == d'] : Fin 2 → Bool) u)) =
      sec g a' b c d' e f := by
  funext u i
  fin_cases u <;> fin_cases i <;> simp [sec]

private lemma sec_col_one (g : Fin 2 → Fin 3 → Bool) (a b c d e f b' e' : Bool) :
    (fun u => Function.update (sec g a b c d e f u) 1 ((![g 0 1 == b', g 1 1 == e'] : Fin 2 → Bool) u)) =
      sec g a b' c d e' f := by
  funext u i
  fin_cases u <;> fin_cases i <;> simp [sec]

private lemma sec_col_two (g : Fin 2 → Fin 3 → Bool) (a b c d e f c' f' : Bool) :
    (fun u => Function.update (sec g a b c d e f u) 2 ((![g 0 2 == c', g 1 2 == f'] : Fin 2 → Bool) u)) =
      sec g a b c' d e f' := by
  funext u i
  fin_cases u <;> fin_cases i <;> simp [sec]

private lemma gridCorrect_sec (g : Fin 2 → Fin 3 → Bool) (a b c d e f : Bool) :
    gridCorrect (sec g a b c d e f) g = a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat) := by
  have h : ∀ x y : Bool, (if x = (x == y) then 1 else 0) = y.toNat := by decide
  rw [gridCorrect, Fin.sum_univ_two, userCorrect, userCorrect, card_filter, card_filter, Fin.sum_univ_three,
    Fin.sum_univ_three]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h (g 0 0) a) (h (g 0 1) b)) (h (g 0 2) c))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h (g 1 0) d) (h (g 1 1) e)) (h (g 1 2) f))

private lemma gridCorrect_symm (s g : Fin 2 → Fin 3 → Bool) : gridCorrect s g = gridCorrect g s := by
  simp only [gridCorrect, userCorrect, eq_comm]

/-- A sum over the secrets is a sum over the six agreement bits. -/
private lemma sum_sec (g : Fin 2 → Fin 3 → Bool) (F : (Fin 2 → Fin 3 → Bool) → ℝ) :
    ∑ s, F s = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F (sec g a b c d e f) := by
  have hb : ∀ x y : Bool, (x == (x == y)) = y := by decide
  let E : (Bool × Bool × Bool × Bool × Bool × Bool) ≃ (Fin 2 → Fin 3 → Bool) :=
    { toFun := fun p => sec g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      invFun := fun s => (g 0 0 == s 0 0, g 0 1 == s 0 1, g 0 2 == s 0 2, g 1 0 == s 1 0, g 1 1 == s 1 1, g 1 2 == s 1 2)
      left_inv := fun p => by simp [sec, hb]
      right_inv := fun s => by
        funext u i
        fin_cases u <;> fin_cases i <;> simp [sec, hb] }
  rw [← Equiv.sum_comp E F]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The inequalities of differential privacy (`a` for a user, `b` for a hospital) between the means over the orbits of patterns
of correct guesses. The name `xij` is for `i` correct guesses of one user and `j` of the other user. If this does not fix the
orbit, a third digit gives the number of hospitals with two correct guesses. The orbits `x00, x10, x20, x30, x110, x111, x210,
x211, x31, x221, x222, x32, x33` have `1, 6, 6, 2, 6, 3, 6, 12, 6, 6, 3, 6, 1` patterns. -/
private structure GridTwoThreeIneq (a b x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 : ℝ) : Prop where
  x10_00 : x10 ≤ a * x00
  x110_10 : x110 ≤ a * x10
  x111_00 : x111 ≤ b * x00
  x20_00 : x20 ≤ a * x00
  x20_10 : x20 ≤ a * x10
  x210_10 : x210 ≤ a * x10
  x210_110 : x210 ≤ a * x110
  x210_111 : x210 ≤ a * x111
  x211_10 : x211 ≤ a * x10
  x211_110 : x211 ≤ a * x110
  x211_20 : x211 ≤ a * x20
  x221_110 : x221 ≤ b * x110
  x221_20 : x221 ≤ a * x20
  x221_211 : x221 ≤ a * x211
  x222_111 : x222 ≤ b * x111
  x222_20 : x222 ≤ a * x20
  x30_00 : x30 ≤ a * x00
  x30_10 : x30 ≤ a * x10
  x30_20 : x30 ≤ a * x20
  x31_10 : x31 ≤ a * x10
  x31_110 : x31 ≤ a * x110
  x31_111 : x31 ≤ a * x111
  x31_210 : x31 ≤ a * x210
  x31_211 : x31 ≤ a * x211
  x32_20 : x32 ≤ a * x20
  x32_210 : x32 ≤ a * x210
  x32_211 : x32 ≤ a * x211
  x32_221 : x32 ≤ a * x221
  x32_30 : x32 ≤ a * x30
  x33_222 : x33 ≤ b * x222
  x33_30 : x33 ≤ a * x30
  x33_31 : x33 ≤ a * x31
  x33_32 : x33 ≤ a * x32

/-- **The reduction.** A linear inequality between the 13 orbit means gives a bound for the audit. -/
private lemma audit_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33,
      GridTwoThreeIneq (Real.exp ε₁) (Real.exp ε₂) x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 →
      f 0 * x00 + f 1 * (6 * x10) + f 2 * (6 * x20 + 6 * x110 + 3 * x111) + f 3 * (2 * x30 + 6 * x210 + 12 * x211) +
          f 4 * (6 * x31 + 6 * x221 + 3 * x222) + f 5 * (6 * x32) + f 6 * x33 ≤
        m * (x00 + 6 * x10 + (6 * x20 + 6 * x110 + 3 * x111) + (2 * x30 + 6 * x210 + 12 * x211) +
          (6 * x31 + 6 * x221 + 3 * x222) + 6 * x32 + x33)) :
    auditMean M G (fun s g => f (gridCorrect s g)) ≤ m := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin 2 → Fin 3 → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_sec g, sum_sec g]
  simp only [gridCorrect_sec]
  obtain ⟨x, hx⟩ : ∃ x : Bool → Bool → Bool → Bool → Bool → Bool → ℝ,
      ∀ a b c d e f, (M (sec g a b c d e f)).real (G ⁻¹' {g}) = x a b c d e f := ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have u0 : ∀ a b c d e f a' b' c', x a b c d e f ≤ Real.exp ε₁ * x a' b' c' d e f := by
    intro a b c d e f a' b' c'
    have := hU (sec g a b c d e f) 0 ![g 0 0 == a', g 0 1 == b', g 0 2 == c'] _ (hG g)
    rwa [sec_user_zero, hx, hx] at this
  have u1 : ∀ a b c d e f d' e' f', x a b c d e f ≤ Real.exp ε₁ * x a b c d' e' f' := by
    intro a b c d e f d' e' f'
    have := hU (sec g a b c d e f) 1 ![g 1 0 == d', g 1 1 == e', g 1 2 == f'] _ (hG g)
    rwa [sec_user_one, hx, hx] at this
  have v0 : ∀ a b c d e f a' d', x a b c d e f ≤ Real.exp ε₂ * x a' b c d' e f := by
    intro a b c d e f a' d'
    have := hH (sec g a b c d e f) 0 ![g 0 0 == a', g 1 0 == d'] _ (hG g)
    rwa [sec_col_zero, hx, hx] at this
  have v1 : ∀ a b c d e f b' e', x a b c d e f ≤ Real.exp ε₂ * x a b' c d e' f := by
    intro a b c d e f b' e'
    have := hH (sec g a b c d e f) 1 ![g 0 1 == b', g 1 1 == e'] _ (hG g)
    rwa [sec_col_one, hx, hx] at this
  have v2 : ∀ a b c d e f c' f', x a b c d e f ≤ Real.exp ε₂ * x a b c' d e f' := by
    intro a b c d e f c' f'
    have := hH (sec g a b c d e f) 2 ![g 0 2 == c', g 1 2 == f'] _ (hG g)
    rwa [sec_col_two, hx, hx] at this
  simp only [hx, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd]
  have key := hf (x false false false false false false)
    (1 / 6 * (x true false false false false false + x false true false false false false +
      x false false true false false false + x false false false true false false +
      x false false false false true false + x false false false false false true))
    (1 / 6 * (x true true false false false false + x true false true false false false +
      x false true true false false false + x false false false true true false +
      x false false false true false true + x false false false false true true))
    (1 / 2 * (x true true true false false false + x false false false true true true))
    (1 / 6 * (x true false false false true false + x true false false false false true +
      x false true false true false false + x false true false false false true +
      x false false true true false false + x false false true false true false))
    (1 / 3 * (x true false false true false false + x false true false false true false +
      x false false true false false true))
    (1 / 6 * (x true true false false false true + x true false true false true false +
      x false true true true false false + x false false true true true false +
      x false true false true false true + x true false false false true true))
    (1 / 12 * (x true true false true false false + x true true false false true false +
      x true false true true false false + x true false true false false true +
      x false true true false true false + x false true true false false true +
      x true false false true true false + x false true false true true false +
      x true false false true false true + x false false true true false true +
      x false true false false true true + x false false true false true true))
    (1 / 6 * (x true true true true false false + x true true true false true false +
      x true true true false false true + x true false false true true true +
      x false true false true true true + x false false true true true true))
    (1 / 6 * (x true true false true false true + x true true false false true true +
      x true false true true true false + x true false true false true true +
      x false true true true true false + x false true true true false true))
    (1 / 3 * (x true true false true true false + x true false true true false true +
      x false true true false true true))
    (1 / 6 * (x true true true true true false + x true true true true false true +
      x true true true false true true + x true true false true true true +
      x true false true true true true + x false true true true true true))
    (x true true true true true true)
    {
      x10_00 := by
        linear_combination (1 / 6) * (u1 false false false false false true false false false +
          u1 false false false false true false false false false +
          u1 false false false true false false false false false +
          u0 false false true false false false false false false +
          u0 false true false false false false false false false +
          u0 true false false false false false false false false)
      x110_10 := by
        linear_combination (1 / 12) * (u0 false false true false true false false false false +
          u1 false false true false true false false false false +
          u0 false false true true false false false false false +
          u1 false false true true false false false false false +
          u0 false true false false false true false false false +
          u1 false true false false false true false false false +
          u0 false true false true false false false false false +
          u1 false true false true false false false false false +
          u0 true false false false false true false false false +
          u1 true false false false false true false false false +
          u0 true false false false true false false false false +
          u1 true false false false true false false false false)
      x111_00 := by
        linear_combination (1 / 3) * (v2 false false true false false true false false +
          v1 false true false false true false false false + v0 true false false true false false false false)
      x20_00 := by
        linear_combination (1 / 6) * (u1 false false false false true true false false false +
          u1 false false false true false true false false false +
          u1 false false false true true false false false false +
          u0 false true true false false false false false false +
          u0 true false true false false false false false false +
          u0 true true false false false false false false false)
      x20_10 := by
        linear_combination (1 / 6) * (u1 false false false false true true true false false +
          u1 false false false true false true false true false +
          u1 false false false true true false false false true +
          u0 false true true false false false true false false +
          u0 true false true false false false false true false +
          u0 true true false false false false false false true)
      x210_10 := by
        linear_combination (1 / 6) * (u1 false false true true true false false false false +
          u1 false true false true false true false false false +
          u0 false true true true false false false false false +
          u1 true false false false true true false false false +
          u0 true false true false true false false false false +
          u0 true true false false false true false false false)
      x210_110 := by
        linear_combination (1 / 12) * (u1 false false true true true false false true false +
          u1 false false true true true false true false false +
          u1 false true false true false true false false true +
          u1 false true false true false true true false false +
          u0 false true true true false false false false true +
          u0 false true true true false false false true false +
          u1 true false false false true true false false true +
          u1 true false false false true true false true false +
          u0 true false true false true false false false true +
          u0 true false true false true false true false false +
          u0 true true false false false true false true false + u0 true true false false false true true false false)
      x210_111 := by
        linear_combination (1 / 6) * (u1 false false true true true false false false true +
          u1 false true false true false true false true false +
          u0 false true true true false false true false false +
          u1 true false false false true true true false false +
          u0 true false true false true false false true false + u0 true true false false false true false false true)
      x211_10 := by
        linear_combination (1 / 12) * (u1 false false true false true true false false false +
          u1 false false true true false true false false false +
          u1 false true false false true true false false false +
          u1 false true false true true false false false false +
          u0 false true true false false true false false false +
          u0 false true true false true false false false false +
          u1 true false false true false true false false false +
          u1 true false false true true false false false false +
          u0 true false true false false true false false false +
          u0 true false true true false false false false false +
          u0 true true false false true false false false false +
          u0 true true false true false false false false false)
      x211_110 := by
        linear_combination (1 / 12) * (u1 false false true false true true false true false +
          u1 false false true true false true true false false +
          u1 false true false false true true false false true +
          u1 false true false true true false true false false +
          u0 false true true false false true false true false +
          u0 false true true false true false false false true +
          u1 true false false true false true false false true +
          u1 true false false true true false false true false +
          u0 true false true false false true true false false +
          u0 true false true true false false false false true +
          u0 true true false false true false true false false + u0 true true false true false false false true false)
      x211_20 := by
        linear_combination (1 / 12) * (u0 false false true false true true false false false +
          u0 false false true true false true false false false +
          u0 false true false false true true false false false +
          u0 false true false true true false false false false +
          u1 false true true false false true false false false +
          u1 false true true false true false false false false +
          u0 true false false true false true false false false +
          u0 true false false true true false false false false +
          u1 true false true false false true false false false +
          u1 true false true true false false false false false +
          u1 true true false false true false false false false +
          u1 true true false true false false false false false)
      x221_110 := by
        linear_combination (1 / 6) * (v2 false true true true false true false false +
          v1 false true true true true false false false + v2 true false true false true true false false +
          v0 true false true true true false false false + v1 true true false false true true false false +
          v0 true true false true false true false false)
      x221_20 := by
        linear_combination (1 / 12) * (u0 false true true true false true false false false +
          u1 false true true true false true false false false +
          u0 false true true true true false false false false +
          u1 false true true true true false false false false +
          u0 true false true false true true false false false +
          u1 true false true false true true false false false +
          u0 true false true true true false false false false +
          u1 true false true true true false false false false +
          u0 true true false false true true false false false +
          u1 true true false false true true false false false +
          u0 true true false true false true false false false + u1 true true false true false true false false false)
      x221_211 := by
        linear_combination (1 / 12) * (u0 false true true true false true false false true +
          u1 false true true true false true false false true + u0 false true true true true false false true false +
          u1 false true true true true false false true false + u0 true false true false true true false false true +
          u1 true false true false true true false false true + u0 true false true true true false true false false +
          u1 true false true true true false true false false + u0 true true false false true true false true false +
          u1 true true false false true true false true false + u0 true true false true false true true false false +
          u1 true true false true false true true false false)
      x222_111 := by
        linear_combination (1 / 6) * (v1 false true true false true true false false +
          v2 false true true false true true false false + v0 true false true true false true false false +
          v2 true false true true false true false false + v0 true true false true true false false false +
          v1 true true false true true false false false)
      x222_20 := by
        linear_combination (1 / 6) * (u0 false true true false true true false false false +
          u1 false true true false true true false false false +
          u0 true false true true false true false false false +
          u1 true false true true false true false false false +
          u0 true true false true true false false false false + u1 true true false true true false false false false)
      x30_00 := by
        linear_combination (1 / 2) * (u1 false false false true true true false false false +
          u0 true true true false false false false false false)
      x30_10 := by
        linear_combination (1 / 6) * (u1 false false false true true true false false true +
          u1 false false false true true true false true false +
          u1 false false false true true true true false false +
          u0 true true true false false false false false true +
          u0 true true true false false false false true false + u0 true true true false false false true false false)
      x30_20 := by
        linear_combination (1 / 6) * (u1 false false false true true true false true true +
          u1 false false false true true true true false true + u1 false false false true true true true true false +
          u0 true true true false false false false true true + u0 true true true false false false true false true +
          u0 true true true false false false true true false)
      x31_10 := by
        linear_combination (1 / 6) * (u1 false false true true true true false false false +
          u1 false true false true true true false false false +
          u1 true false false true true true false false false +
          u0 true true true false false true false false false +
          u0 true true true false true false false false false + u0 true true true true false false false false false)
      x31_110 := by
        linear_combination (1 / 12) * (u1 false false true true true true false true false +
          u1 false false true true true true true false false + u1 false true false true true true false false true +
          u1 false true false true true true true false false + u1 true false false true true true false false true +
          u1 true false false true true true false true false + u0 true true true false false true false true false +
          u0 true true true false false true true false false + u0 true true true false true false false false true +
          u0 true true true false true false true false false + u0 true true true true false false false false true +
          u0 true true true true false false false true false)
      x31_111 := by
        linear_combination (1 / 6) * (u1 false false true true true true false false true +
          u1 false true false true true true false true false + u1 true false false true true true true false false +
          u0 true true true false false true false false true + u0 true true true false true false false true false +
          u0 true true true true false false true false false)
      x31_210 := by
        linear_combination (1 / 6) * (u1 false false true true true true true true false +
          u1 false true false true true true true false true + u1 true false false true true true false true true +
          u0 true true true false false true true true false + u0 true true true false true false true false true +
          u0 true true true true false false false true true)
      x31_211 := by
        linear_combination (1 / 12) * (u1 false false true true true true false true true +
          u1 false false true true true true true false true + u1 false true false true true true false true true +
          u1 false true false true true true true true false + u1 true false false true true true true false true +
          u1 true false false true true true true true false + u0 true true true false false true false true true +
          u0 true true true false false true true false true + u0 true true true false true false false true true +
          u0 true true true false true false true true false + u0 true true true true false false true false true +
          u0 true true true true false false true true false)
      x32_20 := by
        linear_combination (1 / 6) * (u1 false true true true true true false false false +
          u1 true false true true true true false false false + u1 true true false true true true false false false +
          u0 true true true false true true false false false + u0 true true true true false true false false false +
          u0 true true true true true false false false false)
      x32_210 := by
        linear_combination (1 / 6) * (u1 false true true true true true true false false +
          u1 true false true true true true false true false + u1 true true false true true true false false true +
          u0 true true true false true true true false false + u0 true true true true false true false true false +
          u0 true true true true true false false false true)
      x32_211 := by
        linear_combination (1 / 12) * (u1 false true true true true true false false true +
          u1 false true true true true true false true false + u1 true false true true true true false false true +
          u1 true false true true true true true false false + u1 true true false true true true false true false +
          u1 true true false true true true true false false + u0 true true true false true true false false true +
          u0 true true true false true true false true false + u0 true true true true false true false false true +
          u0 true true true true false true true false false + u0 true true true true true false false true false +
          u0 true true true true true false true false false)
      x32_221 := by
        linear_combination (1 / 12) * (u1 false true true true true true true false true +
          u1 false true true true true true true true false + u1 true false true true true true false true true +
          u1 true false true true true true true true false + u1 true true false true true true false true true +
          u1 true true false true true true true false true + u0 true true true false true true true false true +
          u0 true true true false true true true true false + u0 true true true true false true false true true +
          u0 true true true true false true true true false + u0 true true true true true false false true true +
          u0 true true true true true false true false true)
      x32_30 := by
        linear_combination (1 / 6) * (u0 false true true true true true false false false +
          u0 true false true true true true false false false + u0 true true false true true true false false false +
          u1 true true true false true true false false false + u1 true true true true false true false false false +
          u1 true true true true true false false false false)
      x33_222 := by
        linear_combination (1 / 3) * (v0 true true true true true true false false +
          v1 true true true true true true false false + v2 true true true true true true false false)
      x33_30 := by
        linear_combination (1 / 2) * (u0 true true true true true true false false false +
          u1 true true true true true true false false false)
      x33_31 := by
        linear_combination (1 / 6) * (u0 true true true true true true false false true +
          u0 true true true true true true false true false + u0 true true true true true true true false false +
          u1 true true true true true true false false true + u1 true true true true true true false true false +
          u1 true true true true true true true false false)
      x33_32 := by
        linear_combination (1 / 6) * (u0 true true true true true true false true true +
          u0 true true true true true true true false true + u0 true true true true true true true true false +
          u1 true true true true true true false true true + u1 true true true true true true true false true +
          u1 true true true true true true true true false)
    }
  linear_combination key

/-! ### The upper bounds -/

/-- **Six correct guesses.** -/
theorem gridTwoThree_tail6_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 6 ≤ gridCorrect s g then 1 else 0) ≤
      gridTwoThreeTail6 (Real.exp ε₁) (Real.exp ε₂) := by
  refine audit_le M hU hH G hG (fun n => if 6 ≤ n then 1 else 0) _ ?_
  intro x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 H
  have ha0 : 0 < Real.exp ε₁ := Real.exp_pos ε₁
  have hb0 : 0 < Real.exp ε₂ := Real.exp_pos ε₂
  rw [tail6_eq ha0 hb0]
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  -- first make one user completely correct, then the other user
  have k0 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ 2 * a * b + 13 * b by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.x33_31 (show 0 ≤ 6 * a * b + 27 * b by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.x33_32 (show 0 ≤ 6 * a * b + 6 * b by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.x33_222 (show 0 ≤ 3 * a ^ 2 by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ a * b by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.x30_10 (show 0 ≤ 6 * a * b by positivity)
  have k6 := mul_le_mul_of_nonneg_left H.x30_20 (show 0 ≤ 6 * a * b by positivity)
  have k7 := mul_le_mul_of_nonneg_left H.x31_110 (show 0 ≤ 6 * a * b by positivity)
  have k8 := mul_le_mul_of_nonneg_left H.x31_111 (show 0 ≤ 3 * a * b by positivity)
  have k9 := mul_le_mul_of_nonneg_left H.x31_210 (show 0 ≤ 6 * a * b by positivity)
  have k10 := mul_le_mul_of_nonneg_left H.x31_211 (show 0 ≤ 12 * a * b by positivity)
  have k11 := mul_le_mul_of_nonneg_left H.x32_221 (show 0 ≤ 6 * a * b by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11

/-- **At least one correct guess.** -/
theorem gridTwoThree_tail1_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) ≤
      gridTwoThreeTail1 (Real.exp ε₁) (Real.exp ε₂) := by
  refine audit_le M hU hH G hG (fun n => if 1 ≤ n then 1 else 0) _ ?_
  intro x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 H
  have ha0 : 0 < Real.exp ε₁ := Real.exp_pos ε₁
  have hb0 : 0 < Real.exp ε₂ := Real.exp_pos ε₂
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  have hD : 0 < 1 + 14 * a + 3 * b + 46 * a ^ 2 := by positivity
  rw [gridTwoThreeTail1, one_sub_div hD.ne', div_mul_eq_mul_div, le_div_iff₀ hD]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.x10_00 (show 0 ≤ 6 + 30 * a by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.x20_00 (show 0 ≤ 6 + 15 * a by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ 2 + a by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.x111_00 (show 0 ≤ (3 : ℝ) by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.x110_10 (show 0 ≤ (6 : ℝ) by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.x210_10 (show 0 ≤ (6 : ℝ) by positivity)
  have k6 := mul_le_mul_of_nonneg_left H.x211_10 (show 0 ≤ (12 : ℝ) by positivity)
  have k7 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ (6 : ℝ) by positivity)
  have k8 := mul_le_mul_of_nonneg_left H.x221_20 (show 0 ≤ (6 : ℝ) by positivity)
  have k9 := mul_le_mul_of_nonneg_left H.x222_20 (show 0 ≤ (3 : ℝ) by positivity)
  have k10 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ (6 : ℝ) by positivity)
  have k11 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ (1 : ℝ) by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11

/-- **The mean**, for equal budgets. -/
theorem gridTwoThree_mean_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε M) (hH : ColSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ gridTwoThreeMean (Real.exp ε) := by
  refine audit_le M hU hH G hG (fun n => (n : ℝ)) _ ?_
  intro x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 H
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = a - 1 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  unfold gridTwoThreeMean
  split_ifs with h
  · obtain ⟨z, hz⟩ : ∃ z, z = 5 - a := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_num
    have k0 := mul_le_mul_of_nonneg_left H.x20_10 (show 0 ≤ 6 * a ^ 2 * z * (a * y + 16) by positivity)
    have k1 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ 12 * a * (3 * a ^ 2 + 11 * a + 2) by positivity)
    have k2 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ 6 * a * (a ^ 2 * ((a - 3) ^ 2 + 41) + 11 * a + 8) by positivity)
    have k3 := mul_le_mul_of_nonneg_left H.x31_110 (show 0 ≤ 12 * a * y * (a * y + 3 * a ^ 2 + 4) by positivity)
    have k4 := mul_le_mul_of_nonneg_left H.x222_111 (show 0 ≤ 6 * a * (11 * a ^ 2 + 21 * a + 4 * y) by positivity)
    have k5 := mul_le_mul_of_nonneg_left H.x221_110 (show 0 ≤ 48 * a ^ 2 * z * (a + 1) by positivity)
    have k6 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ 6 * a * (a ^ 2 * (z + 23) + 29 * a + 72) by positivity)
    have k7 := mul_le_mul_of_nonneg_left H.x32_211 (show 0 ≤ 36 * a * y * (5 * a + 8) by positivity)
    have k8 := mul_le_mul_of_nonneg_left H.x32_210 (show 0 ≤ 18 * a * y * (5 * a + 8) by positivity)
    have k9 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ 6 * (5 * a ^ 3 + 9 * a ^ 2 + 14 * a + 4) by positivity)
    have k10 := mul_le_mul_of_nonneg_left H.x33_31 (show 0 ≤ 6 * a * y * (a ^ 2 + 11 * a + 19) by positivity)
    have k11 := mul_le_mul_of_nonneg_left H.x33_222 (show 0 ≤ 6 * y * (a * y + 3 * a ^ 2 + 4) by positivity)
    -- the certificate is for the claim multiplied by `a ^ 2`
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    subst hy hz
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11
  · obtain ⟨z, hz⟩ : ∃ z, z = a - 5 := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    norm_num
    have k0 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ 6 * a * (a ^ 2 + 12 * a + 19) by positivity)
    have k1 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ 6 * a * (5 * a ^ 2 + 55 * a + 68) by positivity)
    have k2 := mul_le_mul_of_nonneg_left H.x31_110 (show 0 ≤ 12 * a * (2 * a ^ 2 + 19 * a + 11) by positivity)
    have k3 := mul_le_mul_of_nonneg_left H.x222_111 (show 0 ≤ 6 * a * (2 * a ^ 2 + 19 * a + 11) by positivity)
    have k4 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ 12 * a * (2 * a ^ 2 + 19 * a + 11) by positivity)
    have k5 := mul_le_mul_of_nonneg_left H.x32_211 (show 0 ≤ 36 * a * y * (a + 8) by positivity)
    have k6 := mul_le_mul_of_nonneg_left H.x32_210 (show 0 ≤ 18 * a * y * (a + 8) by positivity)
    have k7 := mul_le_mul_of_nonneg_left H.x32_221 (show 0 ≤ 12 * a * z * (a + 7) by positivity)
    have k8 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ 6 * (a ^ 3 + 8 * a ^ 2 + 4 * a + 19) by positivity)
    have k9 := mul_le_mul_of_nonneg_left H.x33_31 (show 0 ≤ 6 * (2 * a ^ 3 + 13 * a ^ 2 + 23 * a + 90) by positivity)
    have k10 := mul_le_mul_of_nonneg_left H.x33_222 (show 0 ≤ 6 * y * (a ^ 2 + 2 * a + 3 * z + 4) by positivity)
    have k11 := mul_le_mul_of_nonneg_left H.x33_32 (show 0 ≤ 6 * z * (a ^ 2 + 7 * a + 24) by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    subst hy hz
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11

/-- **At least three correct guesses**, for equal budgets. -/
theorem gridTwoThree_tail3_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε M) (hH : ColSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) ≤ gridTwoThreeTail3 (Real.exp ε) := by
  refine audit_le M hU hH G hG (fun n => if 3 ≤ n then 1 else 0) _ ?_
  intro x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 H
  have ha0 : 0 < Real.exp ε := Real.exp_pos ε
  generalize Real.exp ε = a at *
  rw [gridTwoThreeTail3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  -- two sets of weights are necessary, but the bound is the same
  rcases le_total a (37 / 5) with h | h
  · obtain ⟨z, hz⟩ : ∃ z, z = 37 / 5 - a := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by linarith
    have k0 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ a + 41 by positivity)
    have k1 := mul_le_mul_of_nonneg_left H.x30_10 (show 0 ≤ 3 * (7 * a + 1) by positivity)
    have k2 := mul_le_mul_of_nonneg_left H.x211_10 (show 0 ≤ 15 * z by positivity)
    have k3 := mul_le_mul_of_nonneg_left H.x211_20 (show 0 ≤ 6 * (a + 19) by positivity)
    have k4 := mul_le_mul_of_nonneg_left H.x211_110 (show 0 ≤ 3 * (3 * a + 13) by positivity)
    have k5 := mul_le_mul_of_nonneg_left H.x210_111 (show 0 ≤ 3 * (a + 19) by positivity)
    have k6 := mul_le_mul_of_nonneg_left H.x210_110 (show 0 ≤ 3 * (z + 88 / 5) by positivity)
    have k7 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ (132 : ℝ) by positivity)
    have k8 := mul_le_mul_of_nonneg_left H.x222_111 (show 0 ≤ (66 : ℝ) by positivity)
    have k9 := mul_le_mul_of_nonneg_left H.x221_110 (show 0 ≤ (132 : ℝ) by positivity)
    have k10 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ (132 : ℝ) by positivity)
    have k11 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ (22 : ℝ) by positivity)
    subst hz
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11
  · obtain ⟨z, hz⟩ : ∃ z, z = a - 3 := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by linarith
    have k0 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ a * (a + 41) by positivity)
    have k1 := mul_le_mul_of_nonneg_left H.x211_10 (show 0 ≤ 264 * a by positivity)
    have k2 := mul_le_mul_of_nonneg_left H.x210_111 (show 0 ≤ 132 * a by positivity)
    have k3 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ 6 * a * z by positivity)
    have k4 := mul_le_mul_of_nonneg_left H.x31_110 (show 0 ≤ 6 * a * (a + 19) by positivity)
    have k5 := mul_le_mul_of_nonneg_left H.x222_20 (show 0 ≤ 6 * a * (a + 19) by positivity)
    have k6 := mul_le_mul_of_nonneg_left H.x222_111 (show 0 ≤ 3 * a * z by positivity)
    have k7 := mul_le_mul_of_nonneg_left H.x221_110 (show 0 ≤ 132 * a by positivity)
    have k8 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ 132 * a by positivity)
    have k9 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ z by positivity)
    have k10 := mul_le_mul_of_nonneg_left H.x33_31 (show 0 ≤ 12 * z by positivity)
    have k11 := mul_le_mul_of_nonneg_left H.x33_222 (show 0 ≤ 3 * (3 * a + 13) by positivity)
    -- the certificate is for the claim multiplied by `a`
    refine le_of_mul_le_mul_left ?_ ha0
    subst hz
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11

/-- **At least four correct guesses**, for equal budgets. -/
theorem gridTwoThree_tail4_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε M) (hH : ColSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) ≤ gridTwoThreeTail4 (Real.exp ε) := by
  refine audit_le M hU hH G hG (fun n => if 4 ≤ n then 1 else 0) _ ?_
  intro x00 x10 x20 x30 x110 x111 x210 x211 x31 x221 x222 x32 x33 H
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = a - 1 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  rw [gridTwoThreeTail4, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.x30_00 (show 0 ≤ 22 * a by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.x31_10 (show 0 ≤ 132 * a by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.x31_111 (show 0 ≤ 66 * a by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.x31_210 (show 0 ≤ 6 * (8 * a + 1) by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.x222_20 (show 0 ≤ 3 * (41 * a + 1) by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.x221_110 (show 0 ≤ 132 * a by positivity)
  have k6 := mul_le_mul_of_nonneg_left H.x221_211 (show 0 ≤ 6 * (19 * a + 1) by positivity)
  have k7 := mul_le_mul_of_nonneg_left H.x32_20 (show 0 ≤ 3 * (3 * y + 2) by positivity)
  have k8 := mul_le_mul_of_nonneg_left H.x32_30 (show 0 ≤ 3 * (a + 7) by positivity)
  have k9 := mul_le_mul_of_nonneg_left H.x32_211 (show 0 ≤ 6 * (24 * a + y) by positivity)
  have k10 := mul_le_mul_of_nonneg_left H.x32_210 (show 0 ≤ 6 * (13 * a + y) by positivity)
  have k11 := mul_le_mul_of_nonneg_left H.x33_30 (show 0 ≤ 41 * a + 1 by positivity)
  subst hy
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11

/-! ### The user guarantee alone: the tails `v = 2, 3, 5` -/

/-- For at least two correct guesses, the maximum for the user guarantee alone is `gridTwoThreeTail2`. So a hospital guarantee
with `ε₂ ≥ ε₁` does not change the maximum. -/
theorem twoUserMax_three_two {ε : ℝ} (hε : 0 ≤ ε) : twoUserMax ε 3 2 = gridTwoThreeTail2 (Real.exp ε) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 ≤ y := by have := Real.one_le_exp hε; linarith
  have e : twoUserVal ε 3 2 2 = gridTwoThreeTail2 (Real.exp ε) := by
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail2, sum_range_succ, sum_range_zero, hy]
    norm_num [Nat.choose]
    congr 1 <;> ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax ε 3 2 (by norm_num))
  have ht : t < 5 := mem_range.1 ht
  rw [hy]
  interval_cases t <;>
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail2, sum_range_succ, sum_range_zero, hy] <;>
    norm_num [Nat.choose] <;> rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg] <;>
    ring_nf <;> positivity

/-- For at least five correct guesses, the maximum for the user guarantee alone is `gridTwoThreeTail5`. So a hospital guarantee
with `ε₂ ≥ ε₁` does not change the maximum. -/
theorem twoUserMax_three_five {ε : ℝ} (hε : 0 ≤ ε) : twoUserMax ε 3 5 = gridTwoThreeTail5 (Real.exp ε) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 ≤ y := by have := Real.one_le_exp hε; linarith
  have e : twoUserVal ε 3 5 2 = gridTwoThreeTail5 (Real.exp ε) := by
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail5, sum_range_succ, sum_range_zero, hy]
    norm_num [Nat.choose]
    congr 1 <;> ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax ε 3 5 (by norm_num))
  have ht : t < 5 := mem_range.1 ht
  rw [hy]
  interval_cases t <;>
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail5, sum_range_succ, sum_range_zero, hy] <;>
    norm_num [Nat.choose] <;> rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg] <;>
    ring_nf <;> positivity

/-- For at least three correct guesses and `e^ε ≥ 14`, the maximum for the user guarantee alone is `gridTwoThreeTail3`. So a
hospital guarantee with `ε₂ ≥ ε₁` does not change the maximum. -/
theorem twoUserMax_three_three {ε : ℝ} (hε : 14 ≤ Real.exp ε) :
    twoUserMax ε 3 3 = gridTwoThreeTail3 (Real.exp ε) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 14 + y := ⟨Real.exp ε - 14, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have e : twoUserVal ε 3 3 3 = gridTwoThreeTail3 (Real.exp ε) := by
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail3, sum_range_succ, sum_range_zero, hy]
    norm_num [Nat.choose]
    congr 1 <;> ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax ε 3 3 (by norm_num))
  have ht : t < 5 := mem_range.1 ht
  rw [hy]
  interval_cases t <;>
    simp only [twoUserVal, twoUserLevel, gridTwoThreeTail3, sum_range_succ, sum_range_zero, hy] <;>
    norm_num [Nat.choose] <;> rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg] <;>
    ring_nf <;> positivity

/-- **At least two correct guesses.** The bound uses only the user guarantee. -/
theorem gridTwoThree_tail2_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) ≤ gridTwoThreeTail2 (Real.exp ε) :=
  (twoUserAudit_tail_le hε M hU G hG 2).trans_eq (twoUserMax_three_two hε)

/-- **At least five correct guesses.** The bound uses only the user guarantee. -/
theorem gridTwoThree_tail5_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 5 ≤ gridCorrect s g then 1 else 0) ≤ gridTwoThreeTail5 (Real.exp ε) :=
  (twoUserAudit_tail_le hε M hU G hG 5).trans_eq (twoUserMax_three_five hε)

/-- At least three correct guesses, for `e^ε ≥ 14`: the bound uses only the user guarantee. -/
theorem gridTwoThree_tail3_le_of_user {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 14 ≤ Real.exp ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) ≤ gridTwoThreeTail3 (Real.exp ε) :=
  (twoUserAudit_tail_le (Real.one_le_exp_iff.1 (by linarith)) M hU G hG 3).trans_eq (twoUserMax_three_three hε)

/-! ### The bounds are attained -/

/-- A finite sum of point masses. -/
private lemma real_sum_pointMass23 {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- The inequalities of differential privacy for a weight function: `A` for a user and `B` for a hospital. -/
private structure Feas (A B : ℝ) (v : Bool → Bool → Bool → Bool → Bool → Bool → ℝ) : Prop where
  u0 : ∀ a b c d e f a' b' c', v a b c d e f ≤ A * v a' b' c' d e f
  u1 : ∀ a b c d e f d' e' f', v a b c d e f ≤ A * v a b c d' e' f'
  v0 : ∀ a b c d e f a' d', v a b c d e f ≤ B * v a' b c d' e f
  v1 : ∀ a b c d e f b' e', v a b c d e f ≤ B * v a b' c d e' f
  v2 : ∀ a b c d e f c' f', v a b c d e f ≤ B * v a b c' d e f'

/-- **The mechanism of a weight function.** -/
private lemma attained {ε₁ ε₂ A B : ℝ} (hA : Real.exp ε₁ = A) (hB : Real.exp ε₂ = B)
    (v : Bool → Bool → Bool → Bool → Bool → Bool → ℝ) (hv : ∀ a b c d e f, 0 < v a b c d e f) (H : Feas A B v)
    (h : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => h (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
            v a b c d e f * h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, v a b c d e f := by
  classical
  subst hA hB
  have : DiscreteMeasurableSpace (Fin 2 → Fin 3 → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, v a b c d e f := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact sum_pos (fun a _ => sum_pos (fun b _ => sum_pos (fun c _ => sum_pos (fun d _ => sum_pos (fun e _ =>
      sum_pos (fun f _ => hv a b c d e f) univ_nonempty) univ_nonempty) univ_nonempty) univ_nonempty)
      univ_nonempty) univ_nonempty
  rw [← hN]
  let w : (Fin 2 → Fin 3 → Bool) → (Fin 2 → Fin 3 → Bool) → ℝ := fun s g =>
    v (s 0 0 == g 0 0) (s 0 1 == g 0 1) (s 0 2 == g 0 2) (s 1 0 == g 1 0) (s 1 1 == g 1 1) (s 1 2 == g 1 2) / N
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => (div_pos (hv _ _ _ _ _ _) hN0).le
  have hws : ∀ s a b c d e f, w s (sec s a b c d e f) = v a b c d e f / N := by
    have hb : ∀ x y : Bool, (x == (x == y)) = y := by decide
    intro s a b c d e f
    simp [w, sec, hb]
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    rw [sum_sec s]
    simp only [hws, ← sum_div]
    rw [← hN, div_self hN0.ne']
  have hdiv : ∀ {p q r : ℝ}, p ≤ r * q → p / N ≤ r * (q / N) := fun {p q r} h => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hN0.le
  have hdpU : ∀ s u a g, w s g ≤ Real.exp ε₁ * w (Function.update s u a) g := by
    intro s u a g
    fin_cases u
    · exact hdiv (H.u0 _ _ _ _ _ _ _ _ _)
    · exact hdiv (H.u1 _ _ _ _ _ _ _ _ _)
  have hdpH : ∀ s h (a : Fin 2 → Bool) g, w s g ≤ Real.exp ε₂ * w (fun u => Function.update (s u) h (a u)) g := by
    intro s h a g
    fin_cases h
    · exact hdiv (H.v0 _ _ _ _ _ _ _ _)
    · exact hdiv (H.v1 _ _ _ _ _ _ _ _)
    · exact hdiv (H.v2 _ _ _ _ _ _ _ _)
  let M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass23 (h0w s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0w s g, h1w, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdpU s u a g
    · simp
  · intro s h a S _
    refine (hM s S).trans_le (le_of_le_of_eq ?_
      (congrArg (Real.exp ε₂ * ·) (hM (fun u => Function.update (s u) h (a u)) S)).symm)
    simp only [mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdpH s h a g
    · simp
  · -- the conditional mean is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * h (gridCorrect s g) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          v a b c d e f * h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) / N := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, gridCorrect_symm s]
      rw [sum_sec s]
      simp only [hws, gridCorrect_sec, div_mul_eq_mul_div, ← sum_div]
    have hc : (Fintype.card (Fin 2 → Fin 3 → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hc

/-! #### Mechanisms with the levels `twoUserLevel` -/

/-- The level of a pattern: `twoUserLevel v t` at the numbers of correct guesses of the two users. -/
private def lev (v t : ℕ) (a b c d e f : Bool) : ℕ :=
  twoUserLevel v t (a.toNat + b.toNat + c.toNat) (d.toNat + e.toNat + f.toNat)

/-- The replacement of one hospital changes the level by at most one. -/
private def LevOK (v t : ℕ) : Prop :=
  (∀ a b c d e f a' d', lev v t a b c d e f ≤ lev v t a' b c d' e f + 1) ∧
    (∀ a b c d e f b' e', lev v t a b c d e f ≤ lev v t a b' c d e' f + 1) ∧
    ∀ a b c d e f c' f', lev v t a b c d e f ≤ lev v t a b c' d e f' + 1

private instance (v t : ℕ) : Decidable (LevOK v t) := by unfold LevOK; infer_instance

private lemma twoUserLevel_left (v t i i' j : ℕ) : twoUserLevel v t i j ≤ twoUserLevel v t i' j + 1 := by
  unfold twoUserLevel
  split_ifs <;> omega

private lemma twoUserLevel_right (v t i j j' : ℕ) : twoUserLevel v t i j ≤ twoUserLevel v t i j' + 1 := by
  unfold twoUserLevel
  split_ifs <;> omega

/-- The mechanism with the weights `a ^ lev v t`. -/
private lemma attained_lev {ε : ℝ} (hε : 0 ≤ ε) (v t : ℕ) (hL : LevOK v t) (h : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => h (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, Real.exp ε ^ lev v t a b c d e f *
            h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, Real.exp ε ^ lev v t a b c d e f := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have key : ∀ {m n : ℕ}, m ≤ n + 1 → Real.exp ε ^ m ≤ Real.exp ε * Real.exp ε ^ n := fun {m n} hmn => by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hA hmn
  exact attained rfl rfl (fun a b c d e f => Real.exp ε ^ lev v t a b c d e f)
    (fun _ _ _ _ _ _ => pow_pos (Real.exp_pos ε) _)
    ⟨fun _ _ _ _ _ _ _ _ _ => key (twoUserLevel_left _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ _ => key (twoUserLevel_right _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => key (hL.1 _ _ _ _ _ _ _ _), fun _ _ _ _ _ _ _ _ => key (hL.2.1 _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => key (hL.2.2 _ _ _ _ _ _ _ _)⟩ h

/-- The bound for at least two correct guesses is attained by a mechanism that is also `ε`-DP for the replacement of one
hospital. -/
theorem gridTwoThree_tail2_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) = gridTwoThreeTail2 (Real.exp ε) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_lev hε 2 2 (by decide +kernel) (fun n => if 2 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  simp only [Fintype.sum_bool, lev, twoUserLevel, Bool.toNat_true, Bool.toNat_false, gridTwoThreeTail2]
  norm_num
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The bound for at least three correct guesses is attained, for equal budgets. -/
theorem gridTwoThree_tail3_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) = gridTwoThreeTail3 (Real.exp ε) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_lev hε 3 3 (by decide +kernel) (fun n => if 3 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  simp only [Fintype.sum_bool, lev, twoUserLevel, Bool.toNat_true, Bool.toNat_false, gridTwoThreeTail3]
  norm_num
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The bound for at least four correct guesses is attained, for equal budgets. -/
theorem gridTwoThree_tail4_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) = gridTwoThreeTail4 (Real.exp ε) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_lev hε 4 1 (by decide +kernel) (fun n => if 4 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  simp only [Fintype.sum_bool, lev, twoUserLevel, Bool.toNat_true, Bool.toNat_false, gridTwoThreeTail4]
  norm_num
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The bound for at least five correct guesses is attained by a mechanism that is also `ε`-DP for the replacement of one
hospital. -/
theorem gridTwoThree_tail5_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 5 ≤ gridCorrect s g then 1 else 0) = gridTwoThreeTail5 (Real.exp ε) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_lev hε 5 2 (by decide +kernel) (fun n => if 5 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  simp only [Fintype.sum_bool, lev, twoUserLevel, Bool.toNat_true, Bool.toNat_false, gridTwoThreeTail5]
  norm_num
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! #### Mechanisms from the distance -/

/-- The cheapest cover of a set of cells: `0` for the empty set, `1` if the cells of one user are sufficient, `2` if one hospital is
sufficient (and one user is not), and `3` in all other cases (then one user or one hospital is not sufficient, and two users are
always sufficient). -/
private def coverClass (a b c d e f : Bool) : ℕ :=
  if a.toNat + b.toNat + c.toNat = 0 ∧ d.toNat + e.toNat + f.toNat = 0 then 0
  else if a.toNat + b.toNat + c.toNat = 0 ∨ d.toNat + e.toNat + f.toNat = 0 then 1
  else if (b || c || e || f) = false ∨ (a || c || d || f) = false ∨ (a || b || d || e) = false then 2
  else 3

/-- The pairs of classes that a replacement of one user can give. -/
private def okU (m n : ℕ) : Prop := m ≤ 3 ∧ n ≤ 3 ∧ (m = 0 → n ≤ 1) ∧ (n = 0 → m ≤ 1)

/-- The pairs of classes that a replacement of one hospital can give. -/
private def okH (m n : ℕ) : Prop := m ≤ 3 ∧ n ≤ 3 ∧ (m = 0 → n ≤ 2) ∧ (n = 0 → m ≤ 2)

private instance (m n : ℕ) : Decidable (okU m n) := by unfold okU; infer_instance

private instance (m n : ℕ) : Decidable (okH m n) := by unfold okH; infer_instance

private lemma coverClass_u0 : ∀ a b c d e f a' b' c', okU (coverClass a b c d e f) (coverClass a' b' c' d e f) := by
  decide +kernel

private lemma coverClass_u1 : ∀ a b c d e f d' e' f', okU (coverClass a b c d e f) (coverClass a b c d' e' f') := by
  decide +kernel

private lemma coverClass_v0 : ∀ a b c d e f a' d', okH (coverClass a b c d e f) (coverClass a' b c d' e f) := by
  decide +kernel

private lemma coverClass_v1 : ∀ a b c d e f b' e', okH (coverClass a b c d e f) (coverClass a b' c d e' f) := by
  decide +kernel

private lemma coverClass_v2 : ∀ a b c d e f c' f', okH (coverClass a b c d e f) (coverClass a b c' d e f') := by
  decide +kernel

/-- The weight of a class for the event "at least one correct guess": the exponential of the distance. -/
private noncomputable def upW (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | 2 => b
  | _ => a ^ 2

/-- The weight of a class for the event "all guesses are correct": the exponential of the negative distance, times `a² b`. -/
private noncomputable def downW (a b : ℝ) : ℕ → ℝ
  | 0 => a ^ 2 * b
  | 1 => a * b
  | 2 => a ^ 2
  | _ => b

private lemma upW_dp {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a ^ 2) :
    (∀ m n, okU m n → upW a b m ≤ a * upW a b n) ∧ ∀ m n, okH m n → upW a b m ≤ b * upW a b n := by
  have ha0 : 0 < a := by linarith
  have e1 : a ≤ a * a := le_mul_of_one_le_left ha0.le ha
  have e2 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab ha0.le
  have e3 : a * a ≤ a * (a * a) := mul_le_mul_of_nonneg_left e1 ha0.le
  have e4 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab (by linarith)
  have e5 : a * (a * a) ≤ b * (a * a) := mul_le_mul_of_nonneg_right hab (by positivity)
  constructor <;> rintro m n ⟨hm, hn, h1, h2⟩ <;> interval_cases m <;> interval_cases n <;> simp at h1 h2 <;>
    simp only [upW] <;> nlinarith

private lemma downW_dp {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a ^ 2) :
    (∀ m n, okU m n → downW a b m ≤ a * downW a b n) ∧ ∀ m n, okH m n → downW a b m ≤ b * downW a b n := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e0 : b ≤ a * b := le_mul_of_one_le_left hb0.le ha
  have e1 : a ≤ a * a := le_mul_of_one_le_left ha0.le ha
  have e2 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab ha0.le
  have e3 : a * b ≤ a * (a * b) := mul_le_mul_of_nonneg_left e0 ha0.le
  have e4 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb0.le
  have e5 : a * (a * b) ≤ a * (a * (a * b)) := mul_le_mul_of_nonneg_left e3 ha0.le
  have e6 : a * (a * b) ≤ b * (a * b) := mul_le_mul_of_nonneg_right hab (by positivity)
  have e7 : a * (a * b) ≤ b * (a * (a * b)) := le_mul_of_one_le_left (by positivity) (by linarith)
  have e8 : a * b ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hba ha0.le
  have e9 : a * a ^ 2 ≤ b * a ^ 2 := mul_le_mul_of_nonneg_right hab (by positivity)
  constructor <;> rintro m n ⟨hm, hn, h1, h2⟩ <;> interval_cases m <;> interval_cases n <;> simp at h1 h2 <;>
    simp only [downW] <;> nlinarith

private lemma exp_range {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    1 ≤ Real.exp ε₁ ∧ Real.exp ε₁ ≤ Real.exp ε₂ ∧ Real.exp ε₂ ≤ Real.exp ε₁ ^ 2 :=
  ⟨Real.one_le_exp h1, Real.exp_le_exp.2 h12, by rw [← exp_two_mul_eq']; exact Real.exp_le_exp.2 h21⟩

private lemma attained_up {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) (h : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => h (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, upW (Real.exp ε₁) (Real.exp ε₂) (coverClass a b c d e f) *
            h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, upW (Real.exp ε₁) (Real.exp ε₂) (coverClass a b c d e f) := by
  obtain ⟨hA, hAB, hBA⟩ := exp_range h1 h12 h21
  obtain ⟨hu, hv⟩ := upW_dp hA hAB hBA
  refine attained rfl rfl (fun a b c d e f => upW (Real.exp ε₁) (Real.exp ε₂) (coverClass a b c d e f)) ?_
    ⟨fun _ _ _ _ _ _ _ _ _ => hu _ _ (coverClass_u0 _ _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ _ => hu _ _ (coverClass_u1 _ _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v0 _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v1 _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v2 _ _ _ _ _ _ _ _)⟩ h
  intro a b c d e f
  have := Real.exp_pos ε₁
  have := Real.exp_pos ε₂
  unfold upW
  split <;> positivity

/-- The cells are now the wrong guesses. -/
private lemma attained_down {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) (h : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => h (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, downW (Real.exp ε₁) (Real.exp ε₂) (coverClass (!a) (!b) (!c) (!d) (!e) (!f)) *
            h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, downW (Real.exp ε₁) (Real.exp ε₂) (coverClass (!a) (!b) (!c) (!d) (!e) (!f)) := by
  obtain ⟨hA, hAB, hBA⟩ := exp_range h1 h12 h21
  obtain ⟨hu, hv⟩ := downW_dp hA hAB hBA
  refine attained rfl rfl
    (fun a b c d e f => downW (Real.exp ε₁) (Real.exp ε₂) (coverClass (!a) (!b) (!c) (!d) (!e) (!f))) ?_
    ⟨fun _ _ _ _ _ _ _ _ _ => hu _ _ (coverClass_u0 _ _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ _ => hu _ _ (coverClass_u1 _ _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v0 _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v1 _ _ _ _ _ _ _ _),
      fun _ _ _ _ _ _ _ _ => hv _ _ (coverClass_v2 _ _ _ _ _ _ _ _)⟩ h
  intro a b c d e f
  have := Real.exp_pos ε₁
  have := Real.exp_pos ε₂
  unfold downW
  split <;> positivity

/-- The bound for at least one correct guess is attained, for `ε₁ ≤ ε₂ ≤ 2 ε₁`. -/
theorem gridTwoThree_tail1_attained {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) =
        gridTwoThreeTail1 (Real.exp ε₁) (Real.exp ε₂) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_up h1 h12 h21 (fun n => if 1 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε₁
  have hb0 := Real.exp_pos ε₂
  have hD : 0 < 1 + 14 * Real.exp ε₁ + 3 * Real.exp ε₂ + 46 * Real.exp ε₁ ^ 2 := by positivity
  rw [gridTwoThreeTail1, one_sub_div hD.ne']
  simp only [Fintype.sum_bool, coverClass, upW, Bool.toNat_true, Bool.toNat_false]
  norm_num [upW]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The bound for six correct guesses is attained, for `ε₁ ≤ ε₂ ≤ 2 ε₁`. -/
theorem gridTwoThree_tail6_attained {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if 6 ≤ gridCorrect s g then 1 else 0) =
        gridTwoThreeTail6 (Real.exp ε₁) (Real.exp ε₂) := by
  obtain ⟨M, hM, hU, hC, h⟩ := attained_down h1 h12 h21 (fun n => if 6 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  have ha0 := Real.exp_pos ε₁
  have hb0 := Real.exp_pos ε₂
  rw [tail6_eq ha0 hb0]
  simp only [Fintype.sum_bool, coverClass, downW, Bool.toNat_true, Bool.toNat_false]
  norm_num [downW]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The bound for the mean is attained, for equal budgets. -/
theorem gridTwoThree_mean_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = gridTwoThreeMean (Real.exp ε) := by
  have ha0 := Real.exp_pos ε
  unfold gridTwoThreeMean
  split_ifs with h5
  · obtain ⟨M, hM, hU, hC, h⟩ := attained_lev hε 5 2 (by decide +kernel) (fun n => (n : ℝ))
    refine ⟨M, hM, hU, hC, h.trans ?_⟩
    simp only [Fintype.sum_bool, lev, twoUserLevel, Bool.toNat_true, Bool.toNat_false]
    norm_num
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · obtain ⟨M, hM, hU, hC, h⟩ := attained_down hε le_rfl (by linarith) (fun n => (n : ℝ))
    refine ⟨M, hM, hU, hC, h.trans ?_⟩
    simp only [Fintype.sum_bool, coverClass, downW, Bool.toNat_true, Bool.toNat_false]
    norm_num [downW]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

/-! ### The comparison with the user guarantee alone -/

/-- With the user guarantee alone, the maximum for at least one correct guess is the value at `b = a²`. -/
theorem twoUserMax_three_one {ε : ℝ} (hε : 0 ≤ ε) :
    twoUserMax ε 3 1 = gridTwoThreeTail1 (Real.exp ε) (Real.exp ε ^ 2) := by
  apply le_antisymm
  · obtain ⟨M, hM, hU, h⟩ := twoUserAudit_tail_max_attained hε 3 1
    rw [← h, ← exp_two_mul_eq']
    exact gridTwoThree_tail1_le M hU hU.colSecretDP id fun g => (Set.toFinite _).measurableSet
  · obtain ⟨M, hM, hU, -, h⟩ := gridTwoThree_tail1_attained hε (by linarith) (le_refl (2 * ε))
    rw [← exp_two_mul_eq', ← h]
    exact twoUserAudit_tail_le hε M hU id (fun g => (Set.toFinite _).measurableSet) 1

/-- With the user guarantee alone, the maximum for six correct guesses is the value at `b = a²`. -/
theorem twoUserMax_three_six {ε : ℝ} (hε : 0 ≤ ε) :
    twoUserMax ε 3 6 = gridTwoThreeTail6 (Real.exp ε) (Real.exp ε ^ 2) := by
  apply le_antisymm
  · obtain ⟨M, hM, hU, h⟩ := twoUserAudit_tail_max_attained hε 3 6
    rw [← h, ← exp_two_mul_eq']
    exact gridTwoThree_tail6_le M hU hU.colSecretDP id fun g => (Set.toFinite _).measurableSet
  · obtain ⟨M, hM, hU, -, h⟩ := gridTwoThree_tail6_attained hε (by linarith) (le_refl (2 * ε))
    rw [← exp_two_mul_eq', ← h]
    exact twoUserAudit_tail_le hε M hU id (fun g => (Set.toFinite _).measurableSet) 6

/-- `v = 1`: a hospital guarantee with `ε₂ < 2 ε₁` gives a strictly smaller maximum. -/
theorem gridTwoThreeTail1_lt_twoUserMax {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h21 : ε₂ < 2 * ε₁) :
    gridTwoThreeTail1 (Real.exp ε₁) (Real.exp ε₂) < twoUserMax ε₁ 3 1 := by
  rw [twoUserMax_three_one h1, ← exp_two_mul_eq']
  have ha0 := Real.exp_pos ε₁
  have hb0 := Real.exp_pos ε₂
  have hb := Real.exp_lt_exp.2 h21
  unfold gridTwoThreeTail1
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) 1

/-- `v = 6`: a hospital guarantee with `ε₂ < 2 ε₁` gives a strictly smaller maximum. -/
theorem gridTwoThreeTail6_lt_twoUserMax {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h21 : ε₂ < 2 * ε₁) :
    gridTwoThreeTail6 (Real.exp ε₁) (Real.exp ε₂) < twoUserMax ε₁ 3 6 := by
  rw [twoUserMax_three_six h1, ← exp_two_mul_eq']
  have ha0 := Real.exp_pos ε₁
  have hb0 := Real.exp_pos ε₂
  have hb := div_lt_div_of_pos_left (zero_lt_three' ℝ) hb0 (Real.exp_lt_exp.2 h21)
  have hb' := Real.exp_pos (2 * ε₁)
  unfold gridTwoThreeTail6
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `v = 3`: for `1 < e^ε < 14`, a hospital guarantee that is as strong as the user guarantee gives a strictly smaller maximum. -/
theorem gridTwoThreeTail3_lt_twoUserMax {ε : ℝ} (hε : 0 < ε) (h14 : Real.exp ε < 14) :
    gridTwoThreeTail3 (Real.exp ε) < twoUserMax ε 3 3 := by
  have hA : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  refine lt_of_lt_of_le ?_ (twoUserVal_le_twoUserMax ε 3 3 (t := 2) (by norm_num))
  simp only [twoUserVal, twoUserLevel, gridTwoThreeTail3, sum_range_succ, sum_range_zero]
  generalize Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  norm_num [Nat.choose]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < 6 * a * ((14 - a) * (a - 1)) := mul_pos (by positivity) (mul_pos (sub_pos.2 h14) (sub_pos.2 hA))
  linear_combination this

/-- `v = 4`: for `e^ε > 1`, a hospital guarantee that is as strong as the user guarantee gives a strictly smaller maximum. -/
theorem gridTwoThreeTail4_lt_twoUserMax {ε : ℝ} (hε : 0 < ε) :
    gridTwoThreeTail4 (Real.exp ε) < twoUserMax ε 3 4 := by
  have hA : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  refine lt_of_lt_of_le ?_ (twoUserVal_le_twoUserMax ε 3 4 (t := 2) (by norm_num))
  simp only [twoUserVal, twoUserLevel, gridTwoThreeTail4, sum_range_succ, sum_range_zero]
  generalize Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  norm_num [Nat.choose]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < 6 * a * ((a - 1) * (14 * a - 1)) := mul_pos (by positivity) (mul_pos (sub_pos.2 hA) (by linarith))
  linear_combination this

/-! ### The mean for the user guarantee alone -/

private lemma thresholdMax_id {ε : ℝ} (hε : 0 ≤ ε) :
    2 * thresholdMax ε 3 (fun n => (n : ℝ)) ≤ gridTwoThreeMeanUser (Real.exp ε) := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [← le_div_iff₀' (by norm_num)]
  refine sup'_le _ _ fun t ht => ?_
  have ht : t < 5 := mem_range.1 ht
  unfold gridTwoThreeMeanUser
  by_cases h : Real.exp ε ≤ 5
  · rw [ite_eq_left h]
    interval_cases t <;> simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero] <;>
      generalize Real.exp ε = a at * <;> have ha0 : 0 < a := by linarith
    all_goals
      norm_num [Nat.choose]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 h), mul_nonneg ha0.le (sub_nonneg.2 hA)]
  · rw [ite_eq_right h]
    have h := (not_le.1 h).le
    interval_cases t <;> simp only [thresholdVal, binHalf, sum_range_succ, sum_range_zero] <;>
      generalize Real.exp ε = a at * <;> have ha0 : 0 < a := by linarith
    all_goals
      norm_num [Nat.choose]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 h), mul_nonneg ha0.le (sub_nonneg.2 hA)]

/-- With the user guarantee alone, the mean of the number of correct guesses is at most `gridTwoThreeMeanUser (e^ε)`. -/
theorem userAudit_gridTwoThree_mean_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 3 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 3 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ gridTwoThreeMeanUser (Real.exp ε) := by
  have h0 := userAudit_prod_le hε M hU G hG (h := ![fun n => (n : ℝ), fun _ => 1])
    (by intro u; fin_cases u; exacts [Nat.mono_cast, monotone_const])
    (by intro u c; fin_cases u; exacts [Nat.cast_nonneg c, zero_le_one])
  have h1 := userAudit_prod_le hε M hU G hG (h := ![fun _ => 1, fun n => (n : ℝ)])
    (by intro u; fin_cases u; exacts [monotone_const, Nat.mono_cast])
    (by intro u c; fin_cases u; exacts [zero_le_one, Nat.cast_nonneg c])
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, thresholdMax_const, one_mul, mul_one]
    at h0 h1
  have e : auditMean M G (fun s g => (gridCorrect s g : ℝ)) =
      auditMean M G (fun s g => (userCorrect s g 0 : ℝ)) + auditMean M G (fun s g => (userCorrect s g 1 : ℝ)) := by
    simp only [auditMean, ← add_div, ← sum_add_distrib, ← mul_add, gridCorrect, Fin.sum_univ_two, Nat.cast_add]
  rw [e]
  linarith [thresholdMax_id hε]

/-- The weight for the user guarantee alone: the product of the threshold weights of the two users. -/
private noncomputable def prodW (A : ℝ) (t : ℕ) (a b c d e f : Bool) : ℝ :=
  (if t ≤ a.toNat + b.toNat + c.toNat then A else 1) * if t ≤ d.toNat + e.toNat + f.toNat then A else 1

private lemma attained_prod {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) (h : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧
      auditMean M id (fun s g => h (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, prodW (Real.exp ε) t a b c d e f *
            h (a.toNat + b.toNat + c.toNat + (d.toNat + e.toNat + f.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, prodW (Real.exp ε) t a b c d e f := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h1 : ∀ m : ℕ, 1 ≤ (if t ≤ m then Real.exp ε else 1 : ℝ) := fun m => by split_ifs <;> linarith
  have h2 : ∀ m : ℕ, (if t ≤ m then Real.exp ε else 1 : ℝ) ≤ Real.exp ε := fun m => by split_ifs <;> linarith
  have hpos : ∀ a b c d e f, 1 ≤ prodW (Real.exp ε) t a b c d e f := fun _ _ _ _ _ _ =>
    one_le_mul_of_one_le_of_one_le (h1 _) (h1 _)
  have hle : ∀ a b c d e f, prodW (Real.exp ε) t a b c d e f ≤ Real.exp (2 * ε) := fun _ _ _ _ _ _ => by
    rw [exp_two_mul_eq', sq]
    exact mul_le_mul (h2 _) (h2 _) (zero_le_one.trans (h1 _)) (Real.exp_pos ε).le
  have hcol : ∀ a b c d e f a' b' c' d' e' f', prodW (Real.exp ε) t a b c d e f ≤
      Real.exp (2 * ε) * prodW (Real.exp ε) t a' b' c' d' e' f' := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    (hle _ _ _ _ _ _).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hpos _ _ _ _ _ _))
  have hone : ∀ m n : ℕ, (if t ≤ m then Real.exp ε else 1 : ℝ) ≤
      Real.exp ε * (if t ≤ n then Real.exp ε else 1 : ℝ) := fun m n =>
    (h2 m).trans (le_mul_of_one_le_right (Real.exp_pos _).le (h1 n))
  obtain ⟨M, hM, hU, -, hm⟩ := attained (ε₁ := ε) (ε₂ := 2 * ε) rfl rfl (prodW (Real.exp ε) t)
    (fun _ _ _ _ _ _ => zero_lt_one.trans_le (hpos _ _ _ _ _ _))
    ⟨fun _ _ _ _ _ _ _ _ _ => by
        unfold prodW
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hone _ _) (zero_le_one.trans (h1 _)),
      fun _ _ _ _ _ _ _ _ _ => by
        unfold prodW
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hone _ _) (zero_le_one.trans (h1 _)),
      fun _ _ _ _ _ _ _ _ => hcol _ _ _ _ _ _ _ _ _ _ _ _, fun _ _ _ _ _ _ _ _ => hcol _ _ _ _ _ _ _ _ _ _ _ _,
      fun _ _ _ _ _ _ _ _ => hcol _ _ _ _ _ _ _ _ _ _ _ _⟩ h
  exact ⟨M, hM, hU, hm⟩

/-- The bound for the mean with the user guarantee alone is attained. -/
theorem userAudit_gridTwoThree_mean_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = gridTwoThreeMeanUser (Real.exp ε) := by
  have ha0 := Real.exp_pos ε
  unfold gridTwoThreeMeanUser
  split_ifs with h5
  · obtain ⟨M, hM, hU, h⟩ := attained_prod hε 2 (fun n => (n : ℝ))
    refine ⟨M, hM, hU, h.trans ?_⟩
    simp only [Fintype.sum_bool, prodW, Bool.toNat_true, Bool.toNat_false]
    norm_num
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  · obtain ⟨M, hM, hU, h⟩ := attained_prod hε 3 (fun n => (n : ℝ))
    refine ⟨M, hM, hU, h.trans ?_⟩
    simp only [Fintype.sum_bool, prodW, Bool.toNat_true, Bool.toNat_false]
    norm_num
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

end DPLean
