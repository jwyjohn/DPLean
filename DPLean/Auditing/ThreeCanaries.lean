import DPLean.Auditing.TwoUsersExact

/-!
# User-level auditing with three canaries: no fixed offset makes the all-correct product optimal

The setting is the one of `DPLean.Auditing.UserLevel`. There are `U` users. Each user has `k` canaries, each with a uniform
independent secret bit. The mechanism is `ε`-DP (pure DP) for the replacement of all bits of one user (`UserSecretDP`). The auditor
sees one private output and makes a measurable guess for each bit. The auditor wins if the total number of correct guesses is at
least `v`. The set `auditTailValues` uses only mechanisms that release the guesses directly. This does not change the optimum: the
map from the output to the guesses keeps the guarantee and the success probability (`auditMean_mem_auditTailValues`).

The mechanism `thrMech ε k t U` treats the users independently. For each user, a vector of guesses with at least `t` correct bits
has the weight `e^ε`, and each other vector has the weight `1`. For `t = k` this is the **all-correct product**.

For `k = 2` the all-correct product is optimal for each `v ≥ U + 2` (`DPLean.Auditing.ManyUsersTwo`). For `k = 3` we consider the
conjecture that some fixed integer `C` makes the all-correct product optimal for each `U` and each `v ≥ 2 U + C`. This question
arose in the internal research notes of this project. The conjecture fails at `e^ε = 3`. No claim of a published paper is
challenged here.

The results (`k = 3` and `e^ε = 3` in all items except the first)

* `userSecretDP_thrMech`, `thrMech_tail`: for all `k`, `t`, `U` and `ε ≥ 0` the mechanism is pure `ε`-DP for the replacement of the
  whole bit vector of any one user. Its probability of at least `v` correct guesses is `thrTail ε k t U v`.
* `thrGen_two`, `thrGen_three`: the generating functions of one user are `(1 + 3 z + 9 z² + 3 z³) / 16` for the threshold `2`
  and `(1 + 3 z + 3 z² + 3 z³) / 10` for the threshold `3`.
* `thrTail_three_lt_two`: for `U ≥ 50000` and `2 U ≤ v ≤ 2.01 U` the all-correct product is strictly worse than the product with
  the threshold `2`. So the offset `v - 2 U` can even grow linearly in `U`.
* `thrTail_three_lt_two_offset`: the case `v = 2 U + C`, for each natural number `C` and each `U ≥ max (50000, 100 C)`.
* `no_fixed_offset_allCorrect`: there is no integer `C` (also no negative one) such that the all-correct product is optimal for
  each `U` and each `v ≥ 2 U + C`. With `D = max (C, 0)`, the counterexample is `U = 50000 + 100 D` and `v = 2 U + D`.
* `isGreatest_two_users_five`: for two users and `v = 5` the exact optimum is `63/202`, and it is attained. The best product of two
  equal threshold channels has the value `27/100` (`sup_thrTail_two_users_five`, for the thresholds `0, …, 4`; each larger
  threshold gives the same uniform channel as the threshold `4`).
* `thrTail_four_users_nine`: for four users and `v = 9` the threshold `3` gives `2619/10000` and the threshold `2` gives
  `17523/65536`, which is larger.

The proof of the comparison. Let `P` and `Q` be the generating functions for the thresholds `2` and `3`. For `x ≥ 1`, Chernoff's
inequality gives the upper bound `Q(x)^U x^(-v)` for the all-correct product. The lower bound for the threshold `2`
(`le_pow_mul_thrTail`) uses three points `w ≤ x ≤ y`: from `P(x)^U` we subtract a Chernoff bound for the counts below `v` and one
for the counts above a number `v' ≥ v`. The rest is at most `x^v'` times the tail. The formal proof uses the rational points
`w = 253/200`, `x = 51/40`, `y = 257/200` and `v' = 2 U + ⌊U / 50⌋`. Then `P(x)^U` is larger than the sum of `Q(x)^U x^(v' - v)`
and the two subtracted terms. No limit theorem is necessary.

The reason for these points is a calculation that is not in Lean. Both generating functions have the tilted mean `2` at the same
point, the positive root of `3 z³ = 2 + 3 z` (numerically about `1.240`), and `P > Q` there. The rational points are a little above
this root.

Limits. The bound `U ≥ 50000` is sufficient. It comes from explicit rational estimates. We did not find the smallest sufficient
number of users. A separate exact numerical convolution outside Lean gives the same strict inequality for `U = 100` at each integer
`v` from `200` to `201`, and for `U = 1000` at each integer `v` from `2000` to `2010`. The theorem for large `U` is about a very small
probability: a calculation of the audit report, outside Lean, gives a value below `10^(-286)` for the threshold `2` at `U = 50000`
and `v ≥ 2 U`. The examples with two and four users show the failure at larger probabilities. The file does not find the optimal
mechanism for general `U` and `v`; this is open in the referee report. The results for large `U` are only for `e^ε = 3`.

Earlier work. The mathematics is in the referee report `reviews/codex_scan8_audit_check.md` (Sections 1, 6.6 and 7). It has a proof
with the central limit theorem for fixed `C`, and the numbers for two users. The verdicts below are the ones of the audit report
`reviews/codex_scan9_lean_audit_c2.md`, with the sources that it names.

* Known: the audit with one training run (Steinke, Nasr and Jagielski, arXiv 2305.08846).
* Known: inequalities for the guesses of independent secrets from an alphabet (Mahloujifar, Melis and Chaudhuri,
  arXiv 2410.22235v1). Their main statistic counts the secrets that are guessed correctly. Here the statistic counts single
  correct bits in vectors that are protected together.
* Known in this library: the theorem for two canaries (`DPLean.Auditing.ManyUsersTwo`) and the exact theorem for two users
  (`DPLean.Auditing.TwoUsersExact`).
* Follows easily: the value `63/202`. It is the formula `twoUserMax_three_five` of `DPLean.Auditing.GridTwoThree` at `e^ε = 3`.
* Related: arXiv 2606.09161v2 (extreme points of approximate local-DP channels for restricted input sizes) and arXiv 2605.02319v2
  (structure and symmetry reductions for pure local DP).
* Not found: a published result that excludes each fixed offset `C` for the all-correct product with three canaries. We did not find
  one in the sources that we examined.

Chernoff's inequality and the change of measure are standard.
-/

open MeasureTheory Finset

namespace DPLean

/-! ### The product mechanism with a threshold -/

/-- The normalising constant `∑ j ≤ k, C(k, j) (e^ε if t ≤ j, else 1)`. -/
noncomputable def thrNorm (ε : ℝ) (k t : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (if t ≤ j then Real.exp ε else 1)

/-- The law of the number of correct guesses of one user: the weight of `j` is `C(k, j)`, times `e^ε` if `t ≤ j`. -/
noncomputable def thrLaw (ε : ℝ) (k t j : ℕ) : ℝ :=
  (k.choose j : ℝ) * (if t ≤ j then Real.exp ε else 1) / thrNorm ε k t

/-- **The product value**: the probability of `v ≤ C₁ + … + C_U` for independent numbers `C_u` with the law `thrLaw ε k t`. -/
noncomputable def thrTail (ε : ℝ) (k t U v : ℕ) : ℝ :=
  ∑ c : Fin U → Fin (k + 1), if v ≤ ∑ u, (c u : ℕ) then ∏ u, thrLaw ε k t (c u) else 0

/-- The channel for one user: the probability of the guesses `y` for the secret bits `a`. A vector with at least `t` correct
bits has the weight `e^ε`, each other vector has the weight `1`. -/
noncomputable def thrChannel (ε : ℝ) (k t : ℕ) (a y : Fin k → Bool) : ℝ :=
  (if t ≤ #(univ.filter fun i : Fin k => y i = a i) then Real.exp ε else 1) / thrNorm ε k t

/-- The mechanism that uses `thrChannel ε k t` for each user, independently. Its output is the vector of guesses. -/
noncomputable def thrMech (ε : ℝ) (k t U : ℕ) (s : Fin U → Fin k → Bool) : Measure (Fin U → Fin k → Bool) :=
  ∑ g : Fin U → Fin k → Bool, ENNReal.ofReal (∏ u, thrChannel ε k t (s u) (g u)) • Measure.dirac g

private lemma weight_pos (ε : ℝ) (t j : ℕ) : 0 < (if t ≤ j then Real.exp ε else 1 : ℝ) := by
  split_ifs <;> positivity

theorem thrNorm_pos (ε : ℝ) (k t : ℕ) : 0 < thrNorm ε k t :=
  sum_pos (fun j hj => mul_pos (by exact_mod_cast Nat.choose_pos (by have := mem_range.1 hj; omega))
    (weight_pos ε t j)) nonempty_range_add_one

theorem thrLaw_nonneg (ε : ℝ) (k t j : ℕ) : 0 ≤ thrLaw ε k t j :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos ε t j).le) (thrNorm_pos ε k t).le

theorem thrChannel_pos (ε : ℝ) (k t : ℕ) (a y : Fin k → Bool) : 0 < thrChannel ε k t a y :=
  div_pos (weight_pos ε t _) (thrNorm_pos ε k t)

theorem thrChannel_le {ε : ℝ} (hε : 0 ≤ ε) (k t : ℕ) (a a' y : Fin k → Bool) :
    thrChannel ε k t a y ≤ Real.exp ε * thrChannel ε k t a' y := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  unfold thrChannel
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (thrNorm_pos ε k t).le
  split_ifs <;> nlinarith

/-- A sum over the guesses of one user, by the number of correct guesses. -/
private lemma sum_correct {k : ℕ} (a : Fin k → Bool) (f : ℕ → ℝ) :
    ∑ y : Fin k → Bool, f (#(univ.filter fun i : Fin k => y i = a i)) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * f j := by
  have h1 : ∑ y : Fin k → Bool, f (#(univ.filter fun i : Fin k => y i = a i)) =
      ∑ S : Finset (Fin k), f #S := by
    refine sum_bij' (fun y _ => univ.filter fun i => y i = a i) (fun S _ i => if i ∈ S then a i else !(a i))
      (by simp) (by simp) ?_ ?_ (by simp)
    · intro y _
      funext i
      by_cases h : y i = a i
      · simp [h]
      · simp only [mem_filter, mem_univ, true_and, h, ite_false]
        cases hy : y i <;> cases ha : a i <;> simp_all
    · intro S _
      ext i
      by_cases h : i ∈ S <;> simp [h]
  rw [h1, ← powerset_univ, sum_powerset_apply_card]
  simp [nsmul_eq_mul]

/-- The law of the number of correct guesses of one user is `thrLaw`. -/
private lemma thrChannel_mean (ε : ℝ) (k t : ℕ) (a : Fin k → Bool) (f : ℕ → ℝ) :
    ∑ y, thrChannel ε k t a y * f (#(univ.filter fun i : Fin k => y i = a i)) =
      ∑ j : Fin (k + 1), thrLaw ε k t j * f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => thrLaw ε k t j * f j)]
  unfold thrChannel thrLaw
  rw [sum_correct a fun j => (if t ≤ j then Real.exp ε else 1) / thrNorm ε k t * f j]
  exact sum_congr rfl fun j _ => by ring

theorem thrLaw_sum (ε : ℝ) (k t : ℕ) : ∑ j : Fin (k + 1), thrLaw ε k t j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => thrLaw ε k t j)]
  unfold thrLaw
  rw [← sum_div]
  exact div_self (thrNorm_pos ε k t).ne'

theorem thrChannel_sum (ε : ℝ) (k t : ℕ) (a : Fin k → Bool) : ∑ y, thrChannel ε k t a y = 1 := by
  have := thrChannel_mean ε k t a fun _ => 1
  simpa [thrLaw_sum] using this

/-- One step of a sum over independent coordinates. -/
private lemma sum_cons {α : Type*} [Fintype α] {U : ℕ} (p : Fin (U + 1) → α → ℝ) (f : Fin (U + 1) → α → ℕ)
    (φ : ℕ → ℝ) :
    ∑ g : Fin (U + 1) → α, (∏ u, p u (g u)) * φ (∑ u, f u (g u)) =
      ∑ a, p 0 a * ∑ g : Fin U → α, (∏ u, p u.succ (g u)) * φ (f 0 a + ∑ u, f u.succ (g u)) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]

/-- If each coordinate has the same law of its count, then the sums over all coordinates agree. -/
private lemma sum_transfer {α β : Type*} [Fintype α] [Fintype β] (q : β → ℝ) (d : β → ℕ) :
    ∀ (U : ℕ) (p : Fin U → α → ℝ) (f : Fin U → α → ℕ)
      (_ : ∀ u (φ : ℕ → ℝ), ∑ a, p u a * φ (f u a) = ∑ b, q b * φ (d b)) (φ : ℕ → ℝ),
      ∑ g : Fin U → α, (∏ u, p u (g u)) * φ (∑ u, f u (g u)) =
        ∑ c : Fin U → β, (∏ u, q (c u)) * φ (∑ u, d (c u))
  | 0, _, _, _, φ => by simp
  | U + 1, p, f, h, φ => by
    rw [sum_cons, sum_cons (fun _ => q) (fun _ => d)]
    refine (sum_congr rfl fun a _ => congrArg (p 0 a * ·) (sum_transfer q d U (fun u => p u.succ)
      (fun u => f u.succ) (fun u => h u.succ) fun n => φ (f 0 a + n))).trans ?_
    exact h 0 fun m => ∑ c : Fin U → β, (∏ u, q (c u)) * φ (m + ∑ u, d (c u))

private lemma thrTail_eq (ε : ℝ) (k t U v : ℕ) :
    thrTail ε k t U v = ∑ c : Fin U → Fin (k + 1), (∏ u, thrLaw ε k t (c u)) *
      (if v ≤ ∑ u, (c u : ℕ) then 1 else 0) :=
  sum_congr rfl fun c _ => by split_ifs <;> simp

private lemma thrProd_nonneg (ε : ℝ) (k t : ℕ) {U : ℕ} (s g : Fin U → Fin k → Bool) :
    0 ≤ ∏ u, thrChannel ε k t (s u) (g u) := prod_nonneg fun _ _ => (thrChannel_pos ε k t _ _).le

/-- The probability of an event. -/
private lemma thrMech_real (ε : ℝ) (k t : ℕ) {U : ℕ} (s : Fin U → Fin k → Bool) (S : Set (Fin U → Fin k → Bool))
    [DecidablePred (· ∈ S)] :
    (thrMech ε k t U s).real S = ∑ g, if g ∈ S then ∏ u, thrChannel ε k t (s u) (g u) else 0 := by
  rw [thrMech, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, thrProd_nonneg ε k t s g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- The probability of one vector of guesses is a product: the users are independent. -/
theorem thrMech_real_singleton (ε : ℝ) (k t : ℕ) {U : ℕ} (s g : Fin U → Fin k → Bool) :
    (thrMech ε k t U s).real {g} = ∏ u, thrChannel ε k t (s u) (g u) := by
  classical
  rw [thrMech_real]
  simp

instance isProbabilityMeasure_thrMech (ε : ℝ) (k t U : ℕ) (s : Fin U → Fin k → Bool) :
    IsProbabilityMeasure (thrMech ε k t U s) := by
  have h1 : ∑ g : Fin U → Fin k → Bool, ∏ u, thrChannel ε k t (s u) (g u) = 1 := by
    rw [← Fintype.prod_sum fun u y => thrChannel ε k t (s u) y]
    exact prod_eq_one fun u _ => thrChannel_sum ε k t (s u)
  refine ⟨?_⟩
  rw [thrMech, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => thrProd_nonneg ε k t s g, h1, ENNReal.ofReal_one]

/-- The product mechanism is `ε`-DP for the replacement of all bits of one user, for each threshold `t`. -/
theorem userSecretDP_thrMech {ε : ℝ} (hε : 0 ≤ ε) (k t U : ℕ) : UserSecretDP ε (thrMech ε k t U) := by
  classical
  intro s u a S _
  rw [thrMech_real, thrMech_real, mul_sum]
  refine sum_le_sum fun g _ => ?_
  split_ifs
  · -- only the factor of the user `u` changes
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
      (fun v => thrChannel ε k t (Function.update s u a v) (g v)) (mem_univ u), ← mul_assoc]
    have e : ∏ v ∈ univ.erase u, thrChannel ε k t (Function.update s u a v) (g v) =
        ∏ v ∈ univ.erase u, thrChannel ε k t (s v) (g v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [e, Function.update_self]
    exact mul_le_mul_of_nonneg_right (thrChannel_le hε k t _ _ _)
      (prod_nonneg fun v _ => (thrChannel_pos ε k t _ _).le)
  · simp

/-- **The value of the product mechanism** is `thrTail ε k t U v`, for all `k`, `t`, `U`, `v`. -/
theorem thrMech_tail (ε : ℝ) (k t U v : ℕ) :
    auditMean (thrMech ε k t U) id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = thrTail ε k t U v := by
  -- the probability is the same for all secrets
  have hs : ∀ s, ∑ g, (thrMech ε k t U s).real (id ⁻¹' {g}) * (if v ≤ ∑ u, userCorrect s g u then 1 else 0) =
      thrTail ε k t U v := by
    intro s
    simp only [Set.preimage_id, thrMech_real_singleton, userCorrect]
    rw [thrTail_eq]
    exact sum_transfer (fun j : Fin (k + 1) => thrLaw ε k t j) (fun j => (j : ℕ)) U
      (fun u y => thrChannel ε k t (s u) y) (fun u y => #(univ.filter fun i : Fin k => y i = s u i))
      (fun u φ => thrChannel_mean ε k t (s u) φ) fun n => if v ≤ n then 1 else 0
  have hN : (Fintype.card (Fin U → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold auditMean
  simp only [hs, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- No user is left. -/
theorem thrTail_zero (ε : ℝ) (k t v : ℕ) : thrTail ε k t 0 v = if v = 0 then 1 else 0 := by
  simp [thrTail]

/-- One step of the convolution: the number of correct guesses of one user is `j`. -/
theorem thrTail_succ (ε : ℝ) (k t U v : ℕ) :
    thrTail ε k t (U + 1) v = ∑ j ∈ range (k + 1), thrLaw ε k t j * thrTail ε k t U (v - j) := by
  rw [thrTail_eq, sum_cons (fun _ (j : Fin (k + 1)) => thrLaw ε k t j) (fun _ j => (j : ℕ))
    (fun n => if v ≤ n then 1 else 0), ← Fin.sum_univ_eq_sum_range (fun j => thrLaw ε k t j * thrTail ε k t U (v - j))]
  refine sum_congr rfl fun j _ => ?_
  rw [thrTail_eq]
  simp only [tsub_le_iff_left]

/-! ### Two bounds from the generating function -/

/-- The probability generating function of the number of correct guesses of one user. -/
noncomputable def thrGen (ε : ℝ) (k t : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range (k + 1), thrLaw ε k t j * z ^ j

private lemma thrGen_pow (ε : ℝ) (k t U : ℕ) (z : ℝ) :
    ∑ c : Fin U → Fin (k + 1), (∏ u, thrLaw ε k t (c u)) * z ^ (∑ u, (c u : ℕ)) = thrGen ε k t z ^ U := by
  rw [thrGen, ← Fin.sum_univ_eq_sum_range (fun j => thrLaw ε k t j * z ^ j), Fintype.sum_pow]
  exact sum_congr rfl fun c _ => by rw [prod_mul_distrib, prod_pow_eq_pow_sum]

/-- Chernoff's inequality for the product value. -/
theorem pow_mul_thrTail_le (ε : ℝ) (k t U v : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ v * thrTail ε k t U v ≤ thrGen ε k t x ^ U := by
  rw [← thrGen_pow, thrTail_eq, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun u _ => thrLaw_nonneg ε k t _)
  split_ifs with h
  · rw [mul_one]; exact pow_le_pow_right₀ hx h
  · rw [mul_zero]; positivity

/-- **A lower bound for the product value** from three values of the generating function, `w ≤ x ≤ y`. The two subtracted terms
bound the contribution of the counts below `v` and above `v'` to `thrGen x ^ U`. -/
theorem le_pow_mul_thrTail (ε : ℝ) (k t U : ℕ) {v v' : ℕ} {w x y : ℝ} (hw : 0 < w) (hwx : w ≤ x) (hxy : x ≤ y)
    (hx : 1 ≤ x) :
    thrGen ε k t x ^ U - (x / w) ^ v * thrGen ε k t w ^ U - (x / y) ^ v' * thrGen ε k t y ^ U ≤
      x ^ v' * thrTail ε k t U v := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := by linarith
  rw [← thrGen_pow, ← thrGen_pow, ← thrGen_pow, thrTail_eq, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  have hp : 0 ≤ ∏ u, thrLaw ε k t (c u) := prod_nonneg fun u _ => thrLaw_nonneg ε k t _
  generalize ∑ u, (c u : ℕ) = n
  have h1 : 0 ≤ (x / w) ^ v * w ^ n := by positivity
  have h2 : 0 ≤ (x / y) ^ v' * y ^ n := by positivity
  have key : x ^ n - (x / w) ^ v * w ^ n - (x / y) ^ v' * y ^ n ≤ x ^ v' * (if v ≤ n then 1 else 0) := by
    split_ifs with h
    · rcases le_total n v' with h' | h'
      · have := pow_le_pow_right₀ hx h'
        linarith
      · have h3 : x ^ n = (x / y) ^ n * y ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hy.ne']
        have h4 : (x / y) ^ n ≤ (x / y) ^ v' :=
          pow_le_pow_of_le_one (by positivity) ((div_le_one hy).2 hxy) h'
        have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos hy n).le
        have : 0 < x ^ v' := by positivity
        linarith
    · have h3 : x ^ n = (x / w) ^ n * w ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hw.ne']
      have h4 : (x / w) ^ n ≤ (x / w) ^ v := pow_le_pow_right₀ ((one_le_div hw).2 hwx) (by omega)
      have h5 := mul_le_mul_of_nonneg_right h4 (pow_pos hw n).le
      linarith
  have := mul_le_mul_of_nonneg_left key hp
  linarith

/-! ### Three canaries, `e^ε = 3` -/

private lemma exp_log_three : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)

/-- The generating function for the threshold `2`. -/
theorem thrGen_two (z : ℝ) : thrGen (Real.log 3) 3 2 z = (1 + 3 * z + 9 * z ^ 2 + 3 * z ^ 3) / 16 := by
  simp only [thrGen, thrLaw, thrNorm, sum_range_succ, sum_range_zero, exp_log_three]
  norm_num [Nat.choose]
  ring

/-- The generating function for the threshold `3` (the all-correct product). -/
theorem thrGen_three (z : ℝ) : thrGen (Real.log 3) 3 3 z = (1 + 3 * z + 3 * z ^ 2 + 3 * z ^ 3) / 10 := by
  simp only [thrGen, thrLaw, thrNorm, sum_range_succ, sum_range_zero, exp_log_three]
  norm_num [Nat.choose]
  ring

/-- Bernoulli's inequality as a bound for a power of a number below `1`. -/
private lemma pow_le_of_bernoulli {r a B : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : r * (1 + a) ≤ 1)
    (hB : 1 ≤ B * (1 + 50000 * a)) {U : ℕ} (hU : 50000 ≤ U) : r ^ U ≤ B := by
  have hU' : (50000 : ℝ) ≤ U := by exact_mod_cast hU
  have h1 : 1 + (U : ℝ) * a ≤ (1 + a) ^ U := one_add_mul_le_pow (by linarith) U
  have h2 : r ^ U * (1 + a) ^ U ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h
  have h3 : 1 + 50000 * a ≤ (1 + a) ^ U := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr U)
  have h5 : 0 < 1 + 50000 * a := by positivity
  exact le_of_mul_le_mul_right (by linarith) h5

private lemma split_pow {D : ℝ} (hD : D ≠ 0) (a b : ℝ) (U : ℕ) : a ^ U * b ^ U = D ^ U * (a * b / D) ^ U := by
  rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ hD]

/-- **The comparison.** Three canaries for each user and `e^ε = 3`. For each number of users `U ≥ 50000` and each threshold `v`
with `2 U ≤ v ≤ 2.01 U`, the all-correct product (threshold `3`) has a strictly smaller probability of at least `v` correct
guesses than the product with the threshold `2`. -/
theorem thrTail_three_lt_two {U v : ℕ} (hU : 50000 ≤ U) (hv : 2 * U ≤ v) (hv' : 100 * v ≤ 201 * U) :
    thrTail (Real.log 3) 3 3 U v < thrTail (Real.log 3) 3 2 U v := by
  set P := thrGen (Real.log 3) 3 2 with hP
  set Q := thrGen (Real.log 3) 3 3 with hQ
  have hPx : P (51 / 40) = (1 + 3 * (51 / 40) + 9 * (51 / 40) ^ 2 + 3 * (51 / 40) ^ 3) / 16 := thrGen_two _
  have hPw : P (253 / 200) = (1 + 3 * (253 / 200) + 9 * (253 / 200) ^ 2 + 3 * (253 / 200) ^ 3) / 16 := thrGen_two _
  have hPy : P (257 / 200) = (1 + 3 * (257 / 200) + 9 * (257 / 200) ^ 2 + 3 * (257 / 200) ^ 3) / 16 := thrGen_two _
  have hQx : Q (51 / 40) = (1 + 3 * (51 / 40) + 3 * (51 / 40) ^ 2 + 3 * (51 / 40) ^ 3) / 10 := thrGen_three _
  have hD0 : 0 < P (51 / 40) := by rw [hPx]; norm_num
  have hw0 : 0 < P (253 / 200) := by rw [hPw]; norm_num
  have hy0 : 0 < P (257 / 200) := by rw [hPy]; norm_num
  have hQ0 : 0 < Q (51 / 40) := by rw [hQx]; norm_num
  have hD : 0 < P (51 / 40) ^ U := pow_pos hD0 U
  -- the counts below `v`
  have T1 : ((51 / 40 : ℝ) / (253 / 200)) ^ v * P (253 / 200) ^ U ≤ P (51 / 40) ^ U * (45 / 100) := by
    have e1 : ((51 / 40 : ℝ) / (253 / 200)) ^ v ≤
        (((51 / 40 : ℝ) / (253 / 200)) ^ 2 * (1000079 / 1000000)) ^ U := by
      calc ((51 / 40 : ℝ) / (253 / 200)) ^ v ≤ ((51 / 40 : ℝ) / (253 / 200)) ^ (2 * U + U / 100) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (((51 / 40 : ℝ) / (253 / 200)) ^ 2) ^ U * ((51 / 40 : ℝ) / (253 / 200)) ^ (U / 100) := by
            rw [pow_add, pow_mul]
        _ ≤ (((51 / 40 : ℝ) / (253 / 200)) ^ 2) ^ U * ((1000079 / 1000000 : ℝ) ^ 100) ^ (U / 100) := by
            gcongr; norm_num
        _ ≤ (((51 / 40 : ℝ) / (253 / 200)) ^ 2) ^ U * (1000079 / 1000000 : ℝ) ^ U := by
            rw [← pow_mul (1000079 / 1000000 : ℝ)]
            gcongr
            · norm_num
            · omega
        _ = _ := by rw [mul_pow]
    have e2 : (((51 / 40 : ℝ) / (253 / 200)) ^ 2 * (1000079 / 1000000) * P (253 / 200) / P (51 / 40)) ^ U ≤
        45 / 100 := by
      refine pow_le_of_bernoulli (a := 245 / 10 ^ 7) (by positivity) (by norm_num) ?_ (by norm_num) hU
      rw [hPx, hPw]; norm_num
    calc _ ≤ (((51 / 40 : ℝ) / (253 / 200)) ^ 2 * (1000079 / 1000000)) ^ U * P (253 / 200) ^ U := by gcongr
      _ = P (51 / 40) ^ U *
          (((51 / 40 : ℝ) / (253 / 200)) ^ 2 * (1000079 / 1000000) * P (253 / 200) / P (51 / 40)) ^ U :=
          split_pow hD0.ne' _ _ U
      _ ≤ _ := by gcongr
  -- the counts above `v' = 2 U + ⌊U / 50⌋`
  have T2 : ((51 / 40 : ℝ) / (257 / 200)) ^ (2 * U + U / 50) * P (257 / 200) ^ U ≤
      P (51 / 40) ^ U * (52 / 100) := by
    have e1 : ((51 / 40 : ℝ) / (257 / 200)) ^ (2 * U + U / 50) ≤
        (((51 / 40 : ℝ) / (257 / 200)) ^ 2 * (249961 / 250000)) ^ U * (100 / 99) := by
      calc ((51 / 40 : ℝ) / (257 / 200)) ^ (2 * U + U / 50)
          = (((51 / 40 : ℝ) / (257 / 200)) ^ 2) ^ U * ((51 / 40 : ℝ) / (257 / 200)) ^ (U / 50) := by
            rw [pow_add, pow_mul]
        _ ≤ (((51 / 40 : ℝ) / (257 / 200)) ^ 2) ^ U * ((249961 / 250000 : ℝ) ^ 50) ^ (U / 50) := by
            gcongr; norm_num
        _ ≤ (((51 / 40 : ℝ) / (257 / 200)) ^ 2) ^ U * ((249961 / 250000 : ℝ) ^ U * (100 / 99)) := by
            gcongr
            rw [← pow_mul]
            have h1 : (249961 / 250000 : ℝ) ^ (50 * (U / 50) + 49) ≤ (249961 / 250000 : ℝ) ^ U :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h2 : (99 / 100 : ℝ) ≤ (249961 / 250000 : ℝ) ^ 49 := by norm_num
            have h3 : 0 ≤ (249961 / 250000 : ℝ) ^ (50 * (U / 50)) := by positivity
            rw [pow_add] at h1
            nlinarith
        _ = _ := by rw [mul_pow]; ring
    have e2 : (((51 / 40 : ℝ) / (257 / 200)) ^ 2 * (249961 / 250000) * P (257 / 200) / P (51 / 40)) ^ U ≤
        51 / 100 := by
      refine pow_le_of_bernoulli (a := 197 / 10 ^ 7) (by positivity) (by norm_num) ?_ (by norm_num) hU
      rw [hPx, hPy]; norm_num
    calc _ ≤ (((51 / 40 : ℝ) / (257 / 200)) ^ 2 * (249961 / 250000)) ^ U * (100 / 99) * P (257 / 200) ^ U := by
          gcongr
      _ = P (51 / 40) ^ U *
          (((51 / 40 : ℝ) / (257 / 200)) ^ 2 * (249961 / 250000) * P (257 / 200) / P (51 / 40)) ^ U *
            (100 / 99) := by
          rw [← split_pow hD0.ne' _ _ U]
          ring
      _ ≤ P (51 / 40) ^ U * (51 / 100) * (100 / 99) := by gcongr
      _ ≤ _ := by nlinarith
  -- the all-correct product
  have T3 : (51 / 40 : ℝ) ^ (U / 50) * Q (51 / 40) ^ U ≤ P (51 / 40) ^ U * (1 / 100) := by
    have e1 : (51 / 40 : ℝ) ^ (U / 50) ≤ (1004871 / 1000000 : ℝ) ^ U := by
      calc (51 / 40 : ℝ) ^ (U / 50) ≤ ((1004871 / 1000000 : ℝ) ^ 50) ^ (U / 50) := by gcongr; norm_num
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (1004871 / 1000000 * Q (51 / 40) / P (51 / 40)) ^ U ≤ 1 / 100 := by
      refine pow_le_of_bernoulli (a := 3 / 1000) (by positivity) (by norm_num) ?_ (by norm_num) hU
      rw [hPx, hQx]; norm_num
    calc _ ≤ (1004871 / 1000000 : ℝ) ^ U * Q (51 / 40) ^ U := by gcongr
      _ = P (51 / 40) ^ U * (1004871 / 1000000 * Q (51 / 40) / P (51 / 40)) ^ U :=
          split_pow hD0.ne' _ _ U
      _ ≤ _ := by gcongr
  have L := le_pow_mul_thrTail (Real.log 3) 3 2 U (v := v) (v' := 2 * U + U / 50) (w := 253 / 200)
    (x := 51 / 40) (y := 257 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R := pow_mul_thrTail_le (Real.log 3) 3 3 U v (x := 51 / 40) (by norm_num)
  have R' : (51 / 40 : ℝ) ^ (2 * U + U / 50) * thrTail (Real.log 3) 3 3 U v ≤ P (51 / 40) ^ U * (1 / 100) := by
    calc _ = (51 / 40 : ℝ) ^ (2 * U + U / 50 - v) * ((51 / 40 : ℝ) ^ v * thrTail (Real.log 3) 3 3 U v) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
      _ ≤ (51 / 40 : ℝ) ^ (2 * U + U / 50 - v) * Q (51 / 40) ^ U := by gcongr
      _ ≤ (51 / 40 : ℝ) ^ (U / 50) * Q (51 / 40) ^ U := by
          gcongr
          · norm_num
          · omega
      _ ≤ _ := T3
  refine lt_of_mul_lt_mul_left (a := (51 / 40 : ℝ) ^ (2 * U + U / 50)) ?_ (by positivity)
  linarith

/-- The probabilities of at least `v` correct guesses that `ε`-DP mechanisms with the guesses as output can have. -/
def auditTailValues (ε : ℝ) (k U v : ℕ) : Set ℝ :=
  {r : ℝ | ∃ M : (Fin U → Fin k → Bool) → Measure (Fin U → Fin k → Bool),
    (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
      auditMean M id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = r}

theorem thrTail_mem_auditTailValues {ε : ℝ} (hε : 0 ≤ ε) (k t U v : ℕ) :
    thrTail ε k t U v ∈ auditTailValues ε k U v :=
  ⟨thrMech ε k t U, inferInstance, userSecretDP_thrMech hε k t U, thrMech_tail ε k t U v⟩

/-- In the range of `thrTail_three_lt_two` the all-correct product is not optimal. -/
theorem not_isGreatest_allCorrect {U v : ℕ} (hU : 50000 ≤ U) (hv : 2 * U ≤ v) (hv' : 100 * v ≤ 201 * U) :
    ¬ IsGreatest (auditTailValues (Real.log 3) 3 U v) (thrTail (Real.log 3) 3 3 U v) := fun h =>
  (thrTail_three_lt_two hU hv hv').not_ge
    (h.2 (thrTail_mem_auditTailValues (Real.log_nonneg (by norm_num)) 3 2 U v))

/-- **For each offset `C` the threshold `2` is better for all large `U`** at the threshold `v = 2 U + C`. -/
theorem thrTail_three_lt_two_offset (C : ℕ) {U : ℕ} (hU : 50000 ≤ U) (hC : 100 * C ≤ U) :
    thrTail (Real.log 3) 3 3 U (2 * U + C) < thrTail (Real.log 3) 3 2 U (2 * U + C) :=
  thrTail_three_lt_two hU (by omega) (by omega)

/-- **No fixed offset.** For three canaries and `e^ε = 3` there is no integer `C` such that the all-correct product is optimal for
each number of users `U` and each threshold `v ≥ 2 U + C`. -/
theorem no_fixed_offset_allCorrect :
    ¬ ∃ C : ℤ, ∀ U v : ℕ, 2 * (U : ℤ) + C ≤ v →
      IsGreatest (auditTailValues (Real.log 3) 3 U v) (thrTail (Real.log 3) 3 3 U v) := by
  rintro ⟨C, h⟩
  exact not_isGreatest_allCorrect (U := 50000 + 100 * C.toNat) (v := 2 * (50000 + 100 * C.toNat) + C.toNat)
    (by omega) (by omega) (by omega) (h _ _ (by omega))

/-! ### Exact numbers for few users -/

/-- Two users, `v = 5`: the values of the products with the thresholds `0, 1, 2, 3, 4`. -/
theorem thrTail_two_users_five :
    thrTail (Real.log 3) 3 0 2 5 = 7 / 64 ∧ thrTail (Real.log 3) 3 1 2 5 = 63 / 484 ∧
      thrTail (Real.log 3) 3 2 2 5 = 63 / 256 ∧ thrTail (Real.log 3) 3 3 2 5 = 27 / 100 ∧
        thrTail (Real.log 3) 3 4 2 5 = 7 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [thrTail_succ, thrTail_zero, thrLaw, thrNorm, sum_range_succ, exp_log_three, Nat.choose]

/-- Two users, `v = 5`: the best product of two equal threshold channels has the value `27/100`. -/
theorem sup_thrTail_two_users_five :
    (range 5).sup' nonempty_range_add_one (fun t => thrTail (Real.log 3) 3 t 2 5) = 27 / 100 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := thrTail_two_users_five
  refine le_antisymm (sup'_le _ _ fun t ht => ?_)
    (h3 ▸ le_sup' (fun t => thrTail (Real.log 3) 3 t 2 5) (mem_range.2 (by norm_num : 3 < 5)))
  have ht : t < 5 := mem_range.1 ht
  interval_cases t <;> simp only [h0, h1, h2, h3, h4] <;> norm_num

/-- Two users, three canaries each, `v = 5`, `e^ε = 3`: the exact optimum of `DPLean.Auditing.TwoUsersExact` is `63/202`. -/
theorem twoUserMax_three_five_log_three : twoUserMax (Real.log 3) 3 5 = 63 / 202 := by
  have e : twoUserVal (Real.log 3) 3 5 2 = 63 / 202 := by
    norm_num [twoUserVal, twoUserLevel, sum_range_succ, exp_log_three, Nat.choose]
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax _ 3 5 (by norm_num))
  have ht : t < 5 := mem_range.1 ht
  interval_cases t <;> norm_num [twoUserVal, twoUserLevel, sum_range_succ, exp_log_three, Nat.choose]

/-- **The exact optimum for two users**, `v = 5`, `e^ε = 3`, is `63/202`. It is attained. -/
theorem isGreatest_two_users_five : IsGreatest (auditTailValues (Real.log 3) 3 2 5) (63 / 202) :=
  twoUserMax_three_five_log_three ▸ twoUserAudit_tail_isGreatest (Real.log_nonneg (by norm_num)) 3 5

/-- The all-correct product is not optimal for two users and `v = 5 = 2 U + 1`: its value `27/100` is smaller than `63/202`. -/
theorem allCorrect_lt_two_users_five :
    thrTail (Real.log 3) 3 3 2 5 = 27 / 100 ∧ thrTail (Real.log 3) 3 3 2 5 < 63 / 202 := by
  rw [thrTail_two_users_five.2.2.2.1]
  norm_num

/-- Four users, `v = 9 = 2 U + 1`: the product with the threshold `2` is better than the all-correct product. -/
theorem thrTail_four_users_nine :
    thrTail (Real.log 3) 3 3 4 9 = 2619 / 10000 ∧ thrTail (Real.log 3) 3 2 4 9 = 17523 / 65536 ∧
      thrTail (Real.log 3) 3 3 4 9 < thrTail (Real.log 3) 3 2 4 9 := by
  have h3 : thrTail (Real.log 3) 3 3 4 9 = 2619 / 10000 := by
    norm_num [thrTail_succ, thrTail_zero, thrLaw, thrNorm, sum_range_succ, exp_log_three, Nat.choose]
  have h2 : thrTail (Real.log 3) 3 2 4 9 = 17523 / 65536 := by
    norm_num [thrTail_succ, thrTail_zero, thrLaw, thrNorm, sum_range_succ, exp_log_three, Nat.choose]
  refine ⟨h3, h2, ?_⟩
  rw [h3, h2]
  norm_num

/-! ### Mechanisms with other outputs -/

/-- Each measurable auditor of each `ε`-DP mechanism has a success probability in `auditTailValues`, for each outcome space. The proof
releases the guesses instead of the output. So `auditTailValues` does not exclude a better auditor. -/
theorem auditMean_mem_auditTailValues {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {k U : ℕ}
    (M : (Fin U → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → Fin U → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (v : ℕ) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ∈ auditTailValues ε k U v := by
  have hGm : Measurable G := measurable_to_countable' hG
  refine ⟨fun s => (M s).map G, fun s => (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance,
    fun s u a S hS => ?_, ?_⟩
  · rw [map_measureReal_apply hGm hS, map_measureReal_apply hGm hS]
    exact hM s u a _ (hGm hS)
  · unfold auditMean
    simp only [Set.preimage_id, map_measureReal_apply hGm (Set.toFinite _).measurableSet]

end DPLean
