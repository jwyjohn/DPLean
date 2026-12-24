import DPLean.Auditing.OverlappingUnits

/-!
# One-run auditing with two overlapping privacy units: when does the second guarantee lower the mean?

The setting. There are `K` users (the finite type `υ`) and `k` hospitals (`Fin k`), and one canary for each pair (user, hospital).
Each canary has one independent uniform secret bit `s u h`. The auditor guesses all bits. The mechanism is `ε₁`-DP for the
replacement of all bits of one user (`UserSecretDP`) and `ε₂`-DP for the replacement of all bits of one hospital (`ColSecretDP`).
Write `a = e^ε₁` and `b = e^ε₂`. The statistic is the mean of the number of correct guesses (`gridCorrect`). A user has `k` bits,
one for each hospital. A hospital has `K` bits, one for each user.

The results, for all `K` and all `k ≥ 1`.

* The user guarantee alone. The largest mean is `K μ` with `μ = gridUserMean ε₁ k`, the largest mean for one user
  (`userAudit_mean_le`, `userAudit_mean_attained`). The number `μ` is the unique solution of
  `a ∑ C(k, j) (j - μ)₊ = ∑ C(k, j) (μ - j)₊` (`gridUserMean_eq_iff`). If `a > 1` then `k / 2 < μ < k` (`half_lt_gridUserMean`,
  `gridUserMean_lt`).
* The critical budget `gridCritical ε₁ K k`. If `μ` is not an integer, the critical value of `b` is `a^K`. If `μ` is an integer
  (the tie case), it is `a^(K/2)` (`exp_gridCritical_of_not_tie`, `exp_gridCritical_of_tie`).
* The main theorem, for `a > 1`. If `b` is at least the critical value, a mechanism with both guarantees attains `K μ`
  (`grid_mean_attained_of_critical_le`). If `b` is below it, one number `c < K μ` bounds the mean for all mechanisms with both
  guarantees and all auditors (`grid_mean_strict`). `grid_mean_attained_iff` and `grid_mean_strict_iff` are the two equivalences.
* The exponent is the number `K` of users. The number `k` of hospitals has an effect only on `μ`, and so on the tie case.
* With three or more users and `ε₁ > 0`, a hospital guarantee with `ε₂ = ε₁` always lowers the largest mean
  (`lt_gridCritical_of_three_le`).
* Two hospitals and `ε₁ > 0`: `μ = 2 (1 + a) / (3 + a)`, there is no tie, and the critical value is `a^K` (`gridUserMean_two`,
  `gridCritical_two_hospitals`). For `K = 2` this agrees with `gridMean_sq` and `gridMean_lt` of
  `DPLean.Auditing.OverlappingUnits` (`grid_two_two_agree`).
* Two users and three hospitals: at `a = 2` the mean is `7/2` and the critical value is `b = 4` (`grid_two_three_example`). At
  `a = 5` there is a tie: the mean is `4` and the critical value is `b = 5` (`grid_two_three_tie`). So at `a = b = 5` the
  hospital guarantee does not help.

The proof. For one user, the distance from the optimum is a sum over all pairs (`p` with more than `μ` correct guesses, `q` with
fewer) of a positive multiplier times the slack of the privacy inequality `x p ≤ a x q` (`one_user_pair`). So a mechanism that is
near the optimum has nearly `x p = a x q` for each such pair. Take a chain that moves all users, one after the other, from a low
pattern to a high pattern: the weight changes by nearly `a^K` (`grid_chain`). If `μ` is not an integer, one hospital replacement
does the same change, so `b ≥ a^K`. If `μ = m` is an integer, one bit cannot go from below `m` to above `m`. Two hospital
replacements are necessary, so `b² ≥ a^K`. The proof gives an explicit gap and does not use compactness. For the other direction,
the mechanism treats the users independently, with the weight `1`, `√a` or `a` if the number of correct guesses is below, at or
above `μ`.

Limits. Pure DP only. One canary for each cell. Uniform independent bits. All users have the same budget. The theorems are for the
mean only, not for the tail probabilities. Below the critical value this file gives no formula for the largest mean; the gap in the
proof is not sharp.

Earlier work. One-run auditing is from Steinke, Nasr and Jagielski (arXiv 2305.08846). Training with records that belong to several
users is the model of Ganesh, McKenna and McMahan (arXiv 2503.03622). The problem for one user is close to the optimization with a
bounded density ratio in Delbaen (arXiv 1307.5881). Alvim et al. (arXiv 1109.6761) use the distance in the graph of neighbours for
the probability that all guesses are correct. DPolicy (arXiv 2505.06747, Theorem V.1) says when one guarantee follows from another
one; here the hospital guarantee does not follow from the user guarantee, for example, in the tie case with `a^(K/2) ≤ b < a^K`,
but it does not change the mean. In a search on 24 December 2026 we did not find the critical value for the mean, in particular the
exponent `K/2` in the tie case.
-/

open MeasureTheory Finset

namespace DPLean

variable {υ : Type*} [Fintype υ] [DecidableEq υ] {k : ℕ}

/-! ### The largest mean for one user -/

/-- The largest mean number of correct guesses for one user with `k` secret bits, under `ε`-DP for the replacement of all bits of
this user. It is `thresholdMax` for the function `j ↦ j`. The equation `gridUserMean_eq_iff` characterizes it. -/
noncomputable def gridUserMean (ε : ℝ) (k : ℕ) : ℝ := thresholdMax ε k fun j => (j : ℝ)

/-- `∑ C(k, j) max (j - x, a (j - x))`: the difference of the two sides of the equation for the mean. -/
private noncomputable def meanGap (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - x) (a * (j - x))

private lemma choose_pos' {k j : ℕ} (hj : j ∈ range (k + 1)) : (0 : ℝ) < k.choose j := by
  exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))

private lemma meanGap_strictAnti {a : ℝ} (ha : 0 < a) (k : ℕ) : StrictAnti (meanGap a k) := by
  intro x y hxy
  refine sum_lt_sum_of_nonempty nonempty_range_add_one fun j hj => ?_
  refine mul_lt_mul_of_pos_left ?_ (choose_pos' hj)
  exact max_lt_max (by linarith) (mul_lt_mul_of_pos_left (by linarith) ha)

private lemma max_split {a : ℝ} (ha : 1 ≤ a) (t : ℝ) : max t (a * t) = a * max t 0 - max (-t) 0 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_right (by nlinarith), max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by nlinarith), max_eq_right h, max_eq_left (by linarith)]; ring

private lemma meanGap_eq {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (x : ℝ) :
    meanGap a k x = a * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - x) 0 -
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (x - j) 0 := by
  rw [meanGap, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [max_split ha, neg_sub]
  ring

private lemma thresholdDen_pos' (ε : ℝ) (k t : ℕ) :
    0 < ∑ j ∈ range (k + 1), binHalf k j * (if t ≤ j then Real.exp ε else 1) := by
  refine sum_pos (fun j hj => mul_pos (div_pos (choose_pos' hj) (by positivity)) ?_) nonempty_range_add_one
  split_ifs <;> positivity

private lemma meanGap_gridUserMean {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) : meanGap (Real.exp ε) k (gridUserMean ε k) = 0 := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  set μ := gridUserMean ε k with hμ
  -- the difference `value - μ` for the threshold `t`, without the denominator
  have hval : ∀ t, ∑ j ∈ range (k + 1), binHalf k j * j * (if t ≤ j then Real.exp ε else 1) -
      μ * ∑ j ∈ range (k + 1), binHalf k j * (if t ≤ j then Real.exp ε else 1) =
        (∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((if t ≤ j then Real.exp ε else 1) * (j - μ))) / 2 ^ k := by
    intro t
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [binHalf]
    ring
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  apply le_antisymm
  · -- the threshold at `μ` gives at most `μ`
    have ht : min ⌈μ⌉₊ (k + 1) ≤ k + 1 := min_le_right _ _
    have h := thresholdVal_le_thresholdMax ε k (fun j => (j : ℝ)) ht
    change _ ≤ μ at h
    rw [thresholdVal, div_le_iff₀ (thresholdDen_pos' ε k _), ← sub_nonpos, hval, div_nonpos_iff] at h
    have h' : ∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * ((if min ⌈μ⌉₊ (k + 1) ≤ j then Real.exp ε else 1) * (j - μ)) ≤ 0 := by
      rcases h with h | h
      · linarith [h.2]
      · exact h.1
    refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_) h'
    have hjk := mem_range.1 hj
    congr 1
    split_ifs with hc
    · have : μ ≤ j := Nat.ceil_le.1 (by omega)
      exact max_eq_right (by nlinarith)
    · have : (j : ℝ) < μ := Nat.lt_ceil.1 (by omega)
      rw [one_mul]
      exact max_eq_left (by nlinarith)
  · obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k + 1))
      (thresholdVal ε k fun j => (j : ℝ))
    have h : μ = thresholdVal ε k (fun j => (j : ℝ)) t := ht
    rw [thresholdVal, eq_div_iff (thresholdDen_pos' ε k t).ne'] at h
    have h3 := hval t
    rw [← h, sub_self, eq_comm, div_eq_zero_iff, or_iff_left h2.ne'] at h3
    rw [← h3]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (choose_pos' hj).le
    split_ifs
    · exact le_max_right _ _
    · rw [one_mul]; exact le_max_left _ _

/-- **The equation for the mean of one user** (equation (D1) of the report). For `ε ≥ 0`, `gridUserMean ε k` is the unique number
`x` with `e^ε ∑ C(k, j) (j - x)₊ = ∑ C(k, j) (x - j)₊`. -/
theorem gridUserMean_eq_iff {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (x : ℝ) :
    gridUserMean ε k = x ↔ Real.exp ε * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - x) 0 =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (x - j) 0 := by
  have h0 := meanGap_gridUserMean hε k
  rw [← sub_eq_zero (b := ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (x - j) 0),
    ← meanGap_eq (Real.one_le_exp hε)]
  constructor
  · rintro rfl
    exact h0
  · intro h
    exact (meanGap_strictAnti (Real.exp_pos ε) k).injective (h0.trans h.symm)

private lemma sum_choose_sub_half (k : ℕ) : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((j : ℝ) - k / 2) = 0 := by
  have h := sum_range_reflect (fun j => (k.choose j : ℝ) * ((j : ℝ) - k / 2)) (k + 1)
  have h2 : ∑ j ∈ range (k + 1), (k.choose (k + 1 - 1 - j) : ℝ) * (((k + 1 - 1 - j : ℕ) : ℝ) - k / 2) =
      -∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((j : ℝ) - k / 2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [Nat.add_sub_cancel, Nat.choose_symm hj', Nat.cast_sub hj']
    ring
  linarith

/-- For `ε > 0` and at least one bit, the mean is more than the value `k / 2` of random guesses. -/
theorem half_lt_gridUserMean {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) : (k : ℝ) / 2 < gridUserMean ε k := by
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← (meanGap_strictAnti (Real.exp_pos ε) k).lt_iff_gt, meanGap_gridUserMean hε.le, ← sum_choose_sub_half k]
  refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (le_max_left _ _) (choose_pos' hj).le)
    ⟨k, self_mem_range_succ k, ?_⟩
  refine mul_lt_mul_of_pos_left (lt_max_of_lt_right ?_) (choose_pos' (self_mem_range_succ k))
  nlinarith

/-- The mean is less than the number of bits. -/
theorem gridUserMean_lt {ε : ℝ} (hε : 0 ≤ ε) (hk : 0 < k) : gridUserMean ε k < k := by
  have hE := Real.exp_pos ε
  rw [← (meanGap_strictAnti hE k).lt_iff_gt, meanGap_gridUserMean hε]
  have hle : ∀ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - k) (Real.exp ε * (j - k)) ≤ 0 := by
    intro j hj
    have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact mul_nonpos_of_nonneg_of_nonpos (choose_pos' hj).le (max_le (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)))
  have h0 : (0 : ℕ) ∈ range (k + 1) := by simp
  refine sum_neg' hle ⟨0, h0, ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine mul_neg_of_pos_of_neg (choose_pos' h0) (max_lt (by simpa using hk') ?_)
  push_cast
  nlinarith

/-! ### The critical budget -/

/-- The contribution of one user to the critical hospital budget of the mean problem: `ε / 2` in the tie case (the mean of one
user is an integer), `ε` in all other cases. This is not a privacy cost of each mechanism with the user guarantee; it belongs to
the mechanism that attains the optimal mean. -/
noncomputable def gridBitCost (ε : ℝ) (k : ℕ) : ℝ :=
  open Classical in if ∃ m : ℕ, gridUserMean ε k = m then ε / 2 else ε

/-- **The critical hospital budget** for `K` users and `k` hospitals: `K ε / 2` in the tie case and `K ε` in all other cases. With
`a = e^ε` the critical value of `b = e^ε₂` is `a^(K/2)` or `a^K` (`exp_gridCritical_of_tie`, `exp_gridCritical_of_not_tie`). -/
noncomputable def gridCritical (ε : ℝ) (K k : ℕ) : ℝ := K * gridBitCost ε k

theorem gridCritical_of_tie {ε : ℝ} {k : ℕ} (K : ℕ) (h : ∃ m : ℕ, gridUserMean ε k = m) :
    gridCritical ε K k = K * ε / 2 := by
  rw [gridCritical, gridBitCost, ite_eq_left h, mul_div_assoc]

theorem gridCritical_of_not_tie {ε : ℝ} {k : ℕ} (K : ℕ) (h : ¬∃ m : ℕ, gridUserMean ε k = m) :
    gridCritical ε K k = K * ε := by
  rw [gridCritical, gridBitCost, ite_eq_right h]

theorem exp_gridCritical_of_tie {ε : ℝ} {k : ℕ} (K : ℕ) (h : ∃ m : ℕ, gridUserMean ε k = m) :
    Real.exp (gridCritical ε K k) = Real.sqrt (Real.exp ε ^ K) := by
  rw [gridCritical_of_tie K h, ← Real.exp_nat_mul, Real.exp_half]

theorem exp_gridCritical_of_not_tie {ε : ℝ} {k : ℕ} (K : ℕ) (h : ¬∃ m : ℕ, gridUserMean ε k = m) :
    Real.exp (gridCritical ε K k) = Real.exp ε ^ K := by
  rw [gridCritical_of_not_tie K h, ← Real.exp_nat_mul]

/-- With at least three users and a positive budget, the critical budget is larger than the user budget. So a hospital guarantee
with the same budget always gives a strictly smaller bound for the mean. -/
theorem lt_gridCritical_of_three_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 3 ≤ K) (k : ℕ) : ε < gridCritical ε K k := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  by_cases h : ∃ m : ℕ, gridUserMean ε k = m
  · rw [gridCritical_of_tie K h]; nlinarith
  · rw [gridCritical_of_not_tie K h]; nlinarith

/-! ### The number of agreements of two vectors -/

/-- The number of agreements. -/
private def agr (y a : Fin k → Bool) : ℕ := #(univ.filter fun i : Fin k => y i = a i)

private lemma agr_comm (y a : Fin k → Bool) : agr y a = agr a y := by simp only [agr, eq_comm]

private lemma sum_agr (y : Fin k → Bool) (F : ℕ → ℝ) :
    ∑ a, F (agr y a) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * F j := by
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
  simp only [agr]
  rw [h1, h2]
  exact sum_congr rfl fun j _ => nsmul_eq_mul _ _

private lemma agr_update_le (y a : Fin k → Bool) (h : Fin k) (b : Bool) :
    agr y (Function.update a h b) ≤ agr y a + 1 := by
  refine le_trans (card_le_card (t := insert h (univ.filter fun i : Fin k => y i = a i)) ?_) (card_insert_le _ _)
  intro i hi
  by_cases hih : i = h
  · simp [hih]
  · simpa [hih] using hi

private lemma agr_le_update (y a : Fin k → Bool) (h : Fin k) (b : Bool) :
    agr y a ≤ agr y (Function.update a h b) + 1 := by
  have := agr_update_le y (Function.update a h b) h (a h)
  simpa using this

/-- The secret bits of one user that agree with the guesses `y` exactly on the set `P`. -/
private def secOn (y : Fin k → Bool) (P : Finset (Fin k)) : Fin k → Bool := fun i => if i ∈ P then y i else !y i

private lemma agr_secOn (y : Fin k → Bool) (P : Finset (Fin k)) : agr y (secOn y P) = #P := by
  rw [agr]
  congr 1
  ext i
  by_cases h : i ∈ P <;> simp [secOn, h]

private lemma secOn_insert (y : Fin k → Bool) {P : Finset (Fin k)} {h : Fin k} (hP : h ∉ P) :
    Function.update (secOn y (insert h P)) h (!y h) = secOn y P := by
  funext i
  by_cases hi : i = h
  · subst hi; simp [secOn, hP]
  · simp [secOn, hi]

/-! ### The upper bound -/

/-- `∑ C(k, j) (μ - j)₊`, the common value of the two sides of the equation for `μ` (up to the factor `e^ε`). -/
private noncomputable def lowMass (ε : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (gridUserMean ε k - j) 0

private lemma lowMass_pos {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) : 0 < lowMass ε k := by
  have hμ : 0 < gridUserMean ε k := lt_of_le_of_lt (by positivity) (half_lt_gridUserMean hε hk)
  refine sum_pos' (fun j _ => by positivity) ⟨0, by simp, ?_⟩
  simpa using hμ

/-- **The multipliers.** Identity (D2) of the report as an inequality for one pair: `p` is a high pattern and `q` a low pattern. -/
private lemma one_user_pair {ε : ℝ} (hε : 0 ≤ ε) {w : (Fin k → Bool) → ℝ}
    (hw : ∀ a a', w a ≤ Real.exp ε * w a') (y p q : Fin k → Bool) :
    max ((agr y p : ℝ) - gridUserMean ε k) 0 * max (gridUserMean ε k - agr y q) 0 * (Real.exp ε * w q - w p) ≤
      lowMass ε k * ∑ a, w a * (gridUserMean ε k - agr y a) := by
  set μ := gridUserMean ε k with hμ
  have h1 := (gridUserMean_eq_iff hε k μ).1 rfl
  rw [← sum_agr y fun j => max ((j : ℝ) - μ) 0, ← sum_agr y fun j => max (μ - (j : ℝ)) 0] at h1
  have hS : lowMass ε k = ∑ a, max (μ - (agr y a : ℝ)) 0 := (sum_agr y fun j => max (μ - (j : ℝ)) 0).symm
  have key : ∑ p, ∑ q, max ((agr y p : ℝ) - μ) 0 * max (μ - agr y q) 0 * (Real.exp ε * w q - w p) =
      lowMass ε k * ∑ a, w a * (μ - agr y a) := by
    have e1 : ∀ p, ∑ q, max ((agr y p : ℝ) - μ) 0 * max (μ - agr y q) 0 * (Real.exp ε * w q - w p) =
        max ((agr y p : ℝ) - μ) 0 * (Real.exp ε * ∑ q, max (μ - (agr y q : ℝ)) 0 * w q) -
          (max ((agr y p : ℝ) - μ) 0 * w p) * lowMass ε k := by
      intro p
      rw [hS, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ => by ring
    have e2 : ∀ a, w a * (μ - agr y a) = max (μ - (agr y a : ℝ)) 0 * w a - max ((agr y a : ℝ) - μ) 0 * w a := by
      intro a
      rcases le_total μ (agr y a) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp only [e1, e2, sum_sub_distrib, ← sum_mul]
    rw [hS]
    linear_combination (∑ q, max (μ - (agr y q : ℝ)) 0 * w q) * h1
  rw [← key]
  have hnn : ∀ p q, 0 ≤ max ((agr y p : ℝ) - μ) 0 * max (μ - agr y q) 0 * (Real.exp ε * w q - w p) := fun p q =>
    mul_nonneg (by positivity) (sub_nonneg.2 (hw p q))
  exact (single_le_sum (fun q _ => hnn p q) (mem_univ q)).trans
    (single_le_sum (f := fun p => ∑ q, max ((agr y p : ℝ) - μ) 0 * max (μ - agr y q) 0 * (Real.exp ε * w q - w p))
      (fun p _ => sum_nonneg fun q _ => hnn p q) (mem_univ p))

/-- Each vector of secrets is counted once for each value of the bits of the user `x`. -/
private lemma sum_update_user' (x : υ) (f : (υ → Fin k → Bool) → ℝ) :
    ∑ s, ∑ a, f (Function.update s x a) = Fintype.card (Fin k → Bool) * ∑ s, f s := by
  let e : ((υ → Fin k → Bool) × (Fin k → Bool)) → ((υ → Fin k → Bool) × (Fin k → Bool)) :=
    fun p => (Function.update p.1 x p.2, p.1 x)
  have he : Function.Involutive e := fun p => by simp [e]
  have h1 := Equiv.sum_comp he.toPerm fun p => f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  refine Eq.trans h1 ?_
  simp [mul_sum]

/-- The same for the full grid: one pair of one user `x`, with fixed bits of the other users. -/
private lemma grid_pair {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) {W : (υ → Fin k → Bool) → ℝ}
    (hW : ∀ s u a, W s ≤ Real.exp ε * W (Function.update s u a)) (g : υ → Fin k → Bool)
    (s : υ → Fin k → Bool) (x : υ) (p q : Fin k → Bool) :
    max ((agr (g x) p : ℝ) - gridUserMean ε k) 0 * max (gridUserMean ε k - agr (g x) q) 0 *
        (Real.exp ε * W (Function.update s x q) - W (Function.update s x p)) ≤
      lowMass ε k * ∑ s, W s * (gridUserMean ε k - agr (g x) (s x)) := by
  set μ := gridUserMean ε k with hμ
  let d : (υ → Fin k → Bool) → ℝ := fun s => ∑ a, W (Function.update s x a) * (μ - agr (g x) a)
  have hfib : ∀ s a a', W (Function.update s x a) ≤ Real.exp ε * W (Function.update s x a') := by
    intro s a a'
    have := hW (Function.update s x a) x a'
    rwa [Function.update_idem] at this
  have hpair := fun s p q => one_user_pair hε.le (w := fun a => W (Function.update s x a)) (hfib s) (g x) p q
  have hS := lowMass_pos hε hk
  have hd0 : ∀ s, 0 ≤ d s := by
    intro s
    refine nonneg_of_mul_nonneg_right (le_trans ?_ (hpair s p q)) hS
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hfib s p q))
  have hdu : ∀ a, d (Function.update s x a) = d s := fun a => by simp only [d, Function.update_idem]
  have h1 := sum_update_user' x fun s => W s * (μ - agr (g x) (s x))
  simp only [Function.update_self] at h1
  have h2 : (Fintype.card (Fin k → Bool) : ℝ) * d s ≤ ∑ s, d s := by
    have e : (Fintype.card (Fin k → Bool) : ℝ) * d s = ∑ t ∈ univ.image fun a => Function.update s x a, d t := by
      rw [sum_image (Function.update_injective s x).injOn]
      simp [hdu]
    rw [e]
    exact sum_le_univ_sum_of_nonneg hd0
  have hN : (0 : ℝ) < Fintype.card (Fin k → Bool) := by exact_mod_cast Fintype.card_pos
  have h3 : d s ≤ ∑ s, W s * (μ - agr (g x) (s x)) := le_of_mul_le_mul_left (h2.trans_eq h1) hN
  exact (hpair s p q).trans (mul_le_mul_of_nonneg_left h3 hS.le)

omit [Fintype υ] in
private lemma le_pow_piecewise {A : ℝ} (hA : 0 ≤ A) {W : (υ → Fin k → Bool) → ℝ}
    (hW : ∀ s u a, W s ≤ A * W (Function.update s u a)) (s t : υ → Fin k → Bool) (T : Finset υ) :
    W s ≤ A ^ #T * W (T.piecewise t s) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [card_insert_of_notMem hx, piecewise_insert, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (hW _ _ _) (pow_nonneg hA _))

/-- **The chain.** If all users go from a low pattern `q` to a high pattern `p`, then the weight changes by the factor `a^K`, up
to an error that the distance from the optimum controls. -/
private lemma grid_chain {ε δ : ℝ} (hε : 0 < ε) (hk : 0 < k) (hδ : 0 < δ) {W : (υ → Fin k → Bool) → ℝ}
    (hW : ∀ s u a, W s ≤ Real.exp ε * W (Function.update s u a)) (g p q : υ → Fin k → Bool)
    (hpq : ∀ u, δ * lowMass ε k ≤
      max ((agr (g u) (p u) : ℝ) - gridUserMean ε k) 0 * max (gridUserMean ε k - agr (g u) (q u)) 0)
    (T : Finset υ) :
    δ * (Real.exp ε ^ #T * W q - W (T.piecewise p q)) ≤
      Real.exp ε ^ #T * ∑ u ∈ T, ∑ s, W s * (gridUserMean ε k - agr (g u) (s u)) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  have hS := lowMass_pos hε hk
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [card_insert_of_notMem hx, piecewise_insert, sum_insert hx, pow_succ]
    set D := ∑ s, W s * (gridUserMean ε k - agr (g x) (s x)) with hD
    have hq : Function.update (T.piecewise p q) x (q x) = T.piecewise p q := by
      rw [Function.update_eq_self_iff, piecewise_eq_of_notMem _ _ _ hx]
    have h1 := grid_pair hε hk hW g (T.piecewise p q) x (p x) (q x)
    have hsl := sub_nonneg.2 (hW (Function.update (T.piecewise p q) x (p x)) x (q x))
    rw [Function.update_idem, hq] at hsl
    rw [hq, ← hD] at h1
    have h2 : δ * (Real.exp ε * W (T.piecewise p q) - W (Function.update (T.piecewise p q) x (p x))) ≤ D := by
      refine le_of_mul_le_mul_left ?_ hS
      refine le_trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (hpq x) hsl)) h1
    have hD0 : 0 ≤ D := (mul_nonneg hδ.le hsl).trans h2
    have h3 := mul_le_mul_of_nonneg_left ih (Real.exp_pos ε).le
    have h4 : D ≤ Real.exp ε ^ #T * Real.exp ε * D := by
      rw [← pow_succ]
      exact le_mul_of_one_le_left hD0 (one_le_pow₀ hE)
    linarith

omit [Fintype υ] [DecidableEq υ] in
private lemma userCorrect_eq_agr (s g : υ → Fin k → Bool) (u : υ) : userCorrect s g u = agr (g u) (s u) := rfl

private lemma sum_deficit (W : (υ → Fin k → Bool) → ℝ) (g : υ → Fin k → Bool) (μ : ℝ) :
    ∑ u, ∑ s, W s * (μ - agr (g u) (s u)) = Fintype.card υ * μ * ∑ s, W s - ∑ s, W s * (gridCorrect s g : ℝ) := by
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_sub_distrib, gridCorrect]
  simp only [userCorrect_eq_agr, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- The guesses give a partition of the outcomes, so a bound for each vector of guesses gives a bound for the audit. -/
private lemma auditMean_le_of {Ω : Type*} [MeasurableSpace Ω]
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (F : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ)
    (c : ℝ) (h : ∀ g, ∑ s, (M s).real (G ⁻¹' {g}) * F s g ≤ c * ∑ s, (M s).real (G ⁻¹' {g})) :
    auditMean M G F ≤ c := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (υ → Fin k → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  exact sum_le_sum fun g _ => h g

/-- **The user guarantee alone: the upper bound.** With `K` users the mean number of correct guesses is at most
`K * gridUserMean ε k`. -/
theorem userAudit_mean_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ Fintype.card υ * gridUserMean ε k := by
  refine auditMean_le_of M G hG _ _ fun g => ?_
  rw [← sub_nonneg, ← sum_deficit]
  refine sum_nonneg fun u _ => ?_
  have hN : (0 : ℝ) < Fintype.card (Fin k → Bool) := by exact_mod_cast Fintype.card_pos
  refine nonneg_of_mul_nonneg_right ?_ hN
  rw [← sum_update_user' u]
  refine sum_nonneg fun s _ => ?_
  simp only [Function.update_self]
  have h := sum_weight_le_thresholdMax hε (w := fun a => (M (Function.update s u a)).real (G ⁻¹' {g}))
    (fun a => measureReal_nonneg) (fun a a' => by
      have := hU (Function.update s u a) u a' _ (hG g)
      rwa [Function.update_idem] at this) (h := fun j => (j : ℝ)) Nat.mono_cast (g u)
  change _ ≤ gridUserMean ε k * _ at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, agr]
  linarith

/-- If all users go from a low to a high pattern at a price `B < a^K`, then the bound is strictly smaller. -/
private lemma strict_of_price {ε B : ℝ} (hε : 0 < ε) (hk : 0 < k) (hB : B < Real.exp ε ^ Fintype.card υ)
    {P P' : Finset (Fin k)} (hP : (#P : ℝ) < gridUserMean ε k) (hP' : gridUserMean ε k < #P') :
    ∃ c < Fintype.card υ * gridUserMean ε k, ∀ (W : (υ → Fin k → Bool) → ℝ) (g : υ → Fin k → Bool),
      (∀ s u a, W s ≤ Real.exp ε * W (Function.update s u a)) →
      W (fun u => secOn (g u) P') ≤ B * W (fun u => secOn (g u) P) →
      ∑ s, W s * (gridCorrect s g : ℝ) ≤ c * ∑ s, W s := by
  set μ := gridUserMean ε k with hμ
  set E := Real.exp ε ^ Fintype.card υ with hEdef
  have hE : 0 < E := pow_pos (Real.exp_pos ε) _
  have hS := lowMass_pos hε hk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (#P' - μ) * (μ - #P) / lowMass ε k := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ div_pos (mul_pos (sub_pos.2 hP') (sub_pos.2 hP)) hS
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (υ → Fin k → Bool) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card υ * μ - δ * (E - B) / (E * E * N), sub_lt_self _
    (div_pos (mul_pos hδ0 (sub_pos.2 hB)) (by positivity)), fun W g hW hWB => ?_⟩
  have h1 := grid_chain hε hk hδ0 hW g (fun u => secOn (g u) P') (fun u => secOn (g u) P) (fun u => by
    rw [agr_secOn, agr_secOn, max_eq_left (sub_nonneg.2 hP'.le), max_eq_left (sub_nonneg.2 hP.le), hδ,
      div_mul_cancel₀ _ hS.ne']) univ
  rw [piecewise_univ, sum_deficit, card_univ, ← hEdef, ← hμ] at h1
  -- all weights are at most `E` times the weight of the low configuration
  have h2 : ∑ s, W s ≤ N * (E * W (fun u => secOn (g u) P)) := by
    refine (sum_le_card_nsmul univ W (E * W (fun u => secOn (g u) P)) fun s _ => ?_).trans_eq ?_
    · have := le_pow_piecewise (Real.exp_pos ε).le hW s (fun u => secOn (g u) P) univ
      rwa [piecewise_univ, card_univ] at this
    · rw [card_univ, nsmul_eq_mul, hN]
  set q := W (fun u => secOn (g u) P)
  set D := (Fintype.card υ : ℝ) * μ * ∑ s, W s - ∑ s, W s * (gridCorrect s g : ℝ) with hD
  have h3 : δ * (E - B) * q ≤ E * D := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_left hWB hδ0.le
    linarith
  have h4 : δ * (E - B) / (E * E * N) * ∑ s, W s ≤ D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_pos hδ0 (sub_pos.2 hB)).le
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_pos hN0 hE).le
    linarith
  rw [sub_mul]
  linarith

omit [Fintype υ] [DecidableEq υ] in
private lemma col_step {Ω : Type*} [MeasurableSpace Ω] {ε₂ : ℝ} {M : (υ → Fin k → Bool) → Measure Ω}
    (hH : ColSecretDP ε₂ M) (g : υ → Fin k → Bool) {S : Set Ω} (hS : MeasurableSet S) {P : Finset (Fin k)} {h : Fin k}
    (hP : h ∉ P) : (M fun u => secOn (g u) (insert h P)).real S ≤ Real.exp ε₂ * (M fun u => secOn (g u) P).real S := by
  have := hH (fun u => secOn (g u) (insert h P)) h (fun u => !g u h) S hS
  simpa only [secOn_insert _ hP] using this

/-- **Below the critical budget the bound is strictly smaller.** If `ε₂ < gridCritical ε₁ K k`, then there is one number
`c < K * gridUserMean ε₁ k` that bounds the mean for all mechanisms with both guarantees and for all auditors. -/
theorem grid_mean_strict {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (hk : 0 < k) (h2 : ε₂ < gridCritical ε₁ (Fintype.card υ) k) :
    ∃ c < Fintype.card υ * gridUserMean ε₁ k, ∀ (Ω : Type*) [MeasurableSpace Ω]
      (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (_ : UserSecretDP ε₁ M)
      (_ : ColSecretDP ε₂ M) (G : Ω → υ → Fin k → Bool) (_ : ∀ g, MeasurableSet (G ⁻¹' {g})),
      auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ c := by
  have hlt := gridUserMean_lt h1.le hk
  have hpos : 0 < gridUserMean ε₁ k := lt_of_le_of_lt (by positivity) (half_lt_gridUserMean h1 hk)
  by_cases ht : ∃ m : ℕ, gridUserMean ε₁ k = m
  · -- the tie case: two hospital replacements
    rw [gridCritical_of_tie _ ht] at h2
    obtain ⟨m, hm⟩ := ht
    have hmk : m < k := by rw [hm] at hlt; exact_mod_cast hlt
    have hm0 : 0 < m := by rw [hm] at hpos; exact_mod_cast hpos
    obtain ⟨P', -, hP'⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := m + 1) (by simp; omega)
    obtain ⟨j', hj'⟩ := card_pos.1 (by omega : 0 < #P')
    obtain ⟨j, hj⟩ := card_pos.1 (by rw [card_erase_of_mem hj']; omega : 0 < #(P'.erase j'))
    have hc : #((P'.erase j').erase j) = m - 1 := by rw [card_erase_of_mem hj, card_erase_of_mem hj']; omega
    have hB : Real.exp ε₂ * Real.exp ε₂ < Real.exp ε₁ ^ Fintype.card υ := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      exact Real.exp_lt_exp.2 (by linarith)
    obtain ⟨c, hc1, hc2⟩ := strict_of_price (υ := υ) h1 hk hB (P := (P'.erase j').erase j) (P' := P')
      (by rw [hc, hm]; exact_mod_cast (by omega : m - 1 < m)) (by rw [hP', hm]; exact_mod_cast Nat.lt_succ_self m)
    refine ⟨c, hc1, fun Ω _ M _ hU hH G hG => auditMean_le_of M G hG _ _ fun g =>
      hc2 (fun s => (M s).real (G ⁻¹' {g})) g (fun s u a => hU s u a _ (hG g)) ?_⟩
    have s1 := col_step hH g (hG g) (notMem_erase j' P')
    have s2 := col_step hH g (hG g) (notMem_erase j (P'.erase j'))
    rw [insert_erase hj'] at s1
    rw [insert_erase hj] at s2
    rw [mul_assoc]
    exact s1.trans (mul_le_mul_of_nonneg_left s2 (Real.exp_pos ε₂).le)
  · -- one hospital replacement
    rw [gridCritical_of_not_tie _ ht] at h2
    have hfl : (⌊gridUserMean ε₁ k⌋₊ : ℝ) < gridUserMean ε₁ k :=
      lt_of_le_of_ne (Nat.floor_le hpos.le) fun h => ht ⟨_, h.symm⟩
    have hfk : ⌊gridUserMean ε₁ k⌋₊ < k := by exact_mod_cast hfl.trans hlt
    obtain ⟨P', -, hP'⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
      (n := ⌊gridUserMean ε₁ k⌋₊ + 1) (by simp; omega)
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #P')
    have hc : #(P'.erase j) = ⌊gridUserMean ε₁ k⌋₊ := by rw [card_erase_of_mem hj]; omega
    have hB : Real.exp ε₂ < Real.exp ε₁ ^ Fintype.card υ := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_lt_exp.2 h2
    obtain ⟨c, hc1, hc2⟩ := strict_of_price (υ := υ) h1 hk hB (P := P'.erase j) (P' := P')
      (by rwa [hc]) (by rw [hP']; push_cast; exact Nat.lt_floor_add_one _)
    refine ⟨c, hc1, fun Ω _ M _ hU hH G hG => auditMean_le_of M G hG _ _ fun g =>
      hc2 (fun s => (M s).real (G ⁻¹' {g})) g (fun s u a => hU s u a _ (hG g)) ?_⟩
    have s1 := col_step hH g (hG g) (notMem_erase j P')
    rwa [insert_erase hj] at s1

/-! ### The mechanism -/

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

/-- The mechanism of a family of probability weights. -/
private lemma exists_mechanism {ε₁ ε₂ : ℝ} (w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ)
    (h0 : ∀ s g, 0 ≤ w s g) (h1 : ∀ s, ∑ g, w s g = 1)
    (hU : ∀ s u a g, w s g ≤ Real.exp ε₁ * w (Function.update s u a) g)
    (hH : ∀ s h (a : υ → Bool) g, w s g ≤ Real.exp ε₂ * w (fun u => Function.update (s u) h (a u)) g)
    (F : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ) (c : ℝ) (hF : ∀ s, ∑ g, w s g * F s g = c) :
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧ auditMean M id F = c := by
  classical
  have : DiscreteMeasurableSpace (υ → Fin k → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  let M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass' (h0 s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 s g, h1, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hU s u a g
    · simp
  · intro s h a S _
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hH s h a g
    · simp
  · have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * F s g = c := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, hF]
    have hN : (Fintype.card (υ → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN

/-- The weight of a user with `j` correct guesses: `1` below the mean, `√a` at the mean, `a` above the mean. -/
private noncomputable def level (ε : ℝ) (k j : ℕ) : ℝ :=
  if (j : ℝ) < gridUserMean ε k then 1 else if (j : ℝ) = gridUserMean ε k then Real.exp (ε / 2) else Real.exp ε

private lemma level_bounds {ε : ℝ} (hε : 0 ≤ ε) (k j : ℕ) : 1 ≤ level ε k j ∧ level ε k j ≤ Real.exp ε := by
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h2 : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
  have h3 : Real.exp (ε / 2) ≤ Real.exp ε := Real.exp_le_exp.2 (by linarith)
  unfold level
  split_ifs <;> constructor <;> linarith

private lemma level_step {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) {i j : ℕ} (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) :
    level ε k i ≤ Real.exp (gridBitCost ε k) * level ε k j := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  by_cases ht : ∃ m : ℕ, gridUserMean ε k = m
  · rw [gridBitCost, ite_eq_left ht]
    obtain ⟨m, hm⟩ := ht
    have h3 : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
    have h4 : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by rw [← Real.exp_add]; ring_nf
    simp only [level, hm, Nat.cast_lt, Nat.cast_inj, h4]
    split_ifs <;> first | omega | nlinarith
  · rw [gridBitCost, ite_eq_right ht]
    obtain ⟨-, h3⟩ := level_bounds hε k i
    obtain ⟨h4, -⟩ := level_bounds hε k j
    nlinarith

private lemma level_mean {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (level ε k j * j) =
      gridUserMean ε k * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * level ε k j := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [← sub_eq_zero, ← meanGap_gridUserMean hε k, mul_sum, ← sum_sub_distrib, meanGap]
  refine sum_congr rfl fun j _ => ?_
  have h : max ((j : ℝ) - gridUserMean ε k) (Real.exp ε * (j - gridUserMean ε k)) =
      level ε k j * (j - gridUserMean ε k) := by
    unfold level
    split_ifs with h1 h2
    · rw [one_mul]; exact max_eq_left (by nlinarith)
    · rw [h2]; simp
    · exact max_eq_right (by nlinarith [not_lt.1 h1])
  rw [h]
  ring

/-- **At or above the critical budget the hospital guarantee does not help.** If `gridCritical ε₁ K k ≤ ε₂`, then a mechanism
with both guarantees attains the largest mean `K * gridUserMean ε₁ k` of the user guarantee alone. The mechanism treats the users
independently. -/
theorem grid_mean_attained_of_critical_le {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : gridCritical ε₁ (Fintype.card υ) k ≤ ε₂) :
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = Fintype.card υ * gridUserMean ε₁ k := by
  set μ := gridUserMean ε₁ k with hμ
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * level ε₁ k j := ⟨_, rfl⟩
  have hl0 : ∀ j, 0 < level ε₁ k j := fun j => one_pos.trans_le (level_bounds h1 k j).1
  have hZ0 : 0 < Z := hZ ▸ sum_pos (fun j hj => mul_pos (choose_pos' hj) (hl0 j)) nonempty_range_add_one
  -- the law of the guesses for one user
  let κ : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun a y => level ε₁ k (agr y a) / Z
  have hκ0 : ∀ a y, 0 < κ a y := fun a y => div_pos (hl0 _) hZ0
  have hκ1 : ∀ a, ∑ y, κ a y = 1 := by
    intro a
    simp only [κ, agr_comm _ a]
    rw [← sum_div, sum_agr a, ← hZ, div_self hZ0.ne']
  have hκμ : ∀ a, ∑ y, κ a y * (agr y a : ℝ) = μ := by
    intro a
    simp only [κ, agr_comm _ a, div_mul_eq_mul_div]
    rw [← sum_div, sum_agr a fun j => level ε₁ k j * j, level_mean h1, ← hZ, mul_div_cancel_right₀ _ hZ0.ne']
  have hκle : ∀ {r : ℝ} {a a' y}, level ε₁ k (agr y a) ≤ r * level ε₁ k (agr y a') → κ a y ≤ r * κ a' y := by
    intro r a a' y h
    simp only [κ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hZ0.le
  refine exists_mechanism (fun s g => ∏ u, κ (s u) (g u)) (fun s g => prod_nonneg fun u _ => (hκ0 _ _).le) ?_ ?_ ?_ _ _ ?_
  · intro s
    rw [← Fintype.prod_sum fun u y => κ (s u) y]
    exact prod_eq_one fun u _ => hκ1 _
  · intro s u a g
    rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
      (fun v => κ (Function.update s u a v) (g v)) (mem_univ u), ← mul_assoc]
    have e : ∏ v ∈ univ.erase u, κ (Function.update s u a v) (g v) = ∏ v ∈ univ.erase u, κ (s v) (g v) :=
      prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [e, Function.update_self]
    refine mul_le_mul_of_nonneg_right (hκle ?_) (prod_nonneg fun v _ => (hκ0 _ _).le)
    have h3 := (level_bounds h1 k (agr (g u) (s u))).2
    have h4 := (level_bounds h1 k (agr (g u) a)).1
    nlinarith [Real.exp_pos ε₁]
  · intro s h a g
    have h3 : ∏ u, κ (s u) (g u) ≤ ∏ u, Real.exp (gridBitCost ε₁ k) * κ (Function.update (s u) h (a u)) (g u) :=
      prod_le_prod₀ (fun u _ => (hκ0 _ _).le) fun u _ =>
        hκle (level_step h1 k (agr_le_update _ _ _ _) (agr_update_le _ _ _ _))
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (prod_nonneg fun u _ => (hκ0 _ _).le))
  · intro s
    have hu : ∀ u, ∑ g : υ → Fin k → Bool, (∏ v, κ (s v) (g v)) * (agr (g u) (s u) : ℝ) = μ := by
      intro u
      have e : ∀ g : υ → Fin k → Bool, (∏ v, κ (s v) (g v)) * (agr (g u) (s u) : ℝ) =
          ∏ v, κ (s v) (g v) * (if v = u then (agr (g v) (s v) : ℝ) else 1) := by
        intro g
        rw [prod_mul_distrib, prod_ite_eq' univ u]
        simp
      simp only [e]
      rw [← Fintype.prod_sum fun v y => κ (s v) y * (if v = u then (agr y (s v) : ℝ) else 1)]
      have e2 : ∀ v, ∑ y, κ (s v) y * (if v = u then (agr y (s v) : ℝ) else 1) = if v = u then μ else 1 := by
        intro v
        split_ifs
        · exact hκμ _
        · simpa using hκ1 (s v)
      simp only [e2]
      simp
    simp only [gridCorrect, userCorrect_eq_agr]
    push_cast
    simp only [mul_sum]
    rw [sum_comm]
    simp [hu]

/-- **The user guarantee alone: the bound is attained.** -/
theorem userAudit_mean_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = Fintype.card υ * gridUserMean ε k := by
  obtain ⟨M, hM, hU, -, h⟩ := grid_mean_attained_of_critical_le (υ := υ) (k := k) hε le_rfl
  exact ⟨M, hM, hU, h⟩

/-! ### The main theorem -/

/-- **The critical budget, first form.** A mechanism with both guarantees attains the largest mean of the user guarantee alone if
and only if `ε₂` is at least the critical budget. -/
theorem grid_mean_attained_iff {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (hk : 0 < k) :
    (∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = Fintype.card υ * gridUserMean ε₁ k) ↔
      gridCritical ε₁ (Fintype.card υ) k ≤ ε₂ := by
  refine ⟨fun ⟨M, hM, hU, hH, h⟩ => ?_, grid_mean_attained_of_critical_le h1.le⟩
  by_contra hlt
  obtain ⟨c, hc, hb⟩ := grid_mean_strict (υ := υ) h1 hk (not_le.1 hlt)
  have := hb _ M hU hH id fun g => (Set.toFinite _).measurableSet
  linarith

universe v in
/-- **The critical budget, second form.** The hospital guarantee gives a strictly smaller bound for the mean, for all mechanisms
and all auditors together, if and only if `ε₂` is below the critical budget. -/
theorem grid_mean_strict_iff {υ : Type v} [Fintype υ] [DecidableEq υ] {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (hk : 0 < k) :
    (∃ c < Fintype.card υ * gridUserMean ε₁ k, ∀ (Ω : Type v) [MeasurableSpace Ω]
      (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (_ : UserSecretDP ε₁ M)
      (_ : ColSecretDP ε₂ M) (G : Ω → υ → Fin k → Bool) (_ : ∀ g, MeasurableSet (G ⁻¹' {g})),
      auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ c) ↔ ε₂ < gridCritical ε₁ (Fintype.card υ) k := by
  refine ⟨fun ⟨c, hc, hb⟩ => ?_, fun h2 => grid_mean_strict h1 hk h2⟩
  by_contra hle
  obtain ⟨M, hM, hU, hH, h⟩ := grid_mean_attained_of_critical_le (υ := υ) (k := k) h1.le (not_lt.1 hle)
  have := hb _ M hU hH id fun g => (Set.toFinite _).measurableSet
  linarith

/-! ### Two hospitals, and the agreement with the `2 × 2` file -/

/-- The mean of one user with two bits. -/
theorem gridUserMean_two {ε : ℝ} (hε : 0 ≤ ε) : gridUserMean ε 2 = 2 * (1 + Real.exp ε) / (3 + Real.exp ε) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [gridUserMean_eq_iff hε]
  generalize Real.exp ε = a at *
  have ha : 0 < 3 + a := by linarith
  have h1 : 1 ≤ 2 * (1 + a) / (3 + a) := by rw [le_div_iff₀ ha]; linarith
  have h2 : 2 * (1 + a) / (3 + a) ≤ 2 := by rw [div_le_iff₀ ha]; linarith
  have h3 : 2 * (1 + a) / (3 + a) * (3 + a) = 2 * (1 + a) := div_mul_cancel₀ _ ha.ne'
  generalize 2 * (1 + a) / (3 + a) = x at *
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right]
  push_cast
  rw [max_eq_right (by linarith : 0 - x ≤ 0), max_eq_right (by linarith : 1 - x ≤ 0),
    max_eq_left (by linarith : 0 ≤ 2 - x), max_eq_left (by linarith : 0 ≤ x - 0), max_eq_left (by linarith : 0 ≤ x - 1),
    max_eq_right (by linarith : x - 2 ≤ 0)]
  linarith

/-- With two hospitals and `ε > 0` there is no tie, so the critical budget is `K ε` for each number `K` of users. (At `ε = 0` the
mean of one user is `1`, an integer.) -/
theorem gridCritical_two_hospitals {ε : ℝ} (hε : 0 < ε) (K : ℕ) : gridCritical ε K 2 = K * ε := by
  refine gridCritical_of_not_tie K ?_
  rintro ⟨m, hm⟩
  have h1 := half_lt_gridUserMean hε (k := 2) (by norm_num)
  have h2 := gridUserMean_lt hε.le (k := 2) (by norm_num)
  rw [hm] at h1 h2
  norm_num at h1 h2
  omega

/-- **Agreement with `OverlappingUnits`.** For two users and two hospitals: the largest mean of the user guarantee alone is
`gridMean a (a²)`, the critical value of `b` is `a²`, and `gridMean a b` is below `gridMean a (a²)` exactly if `ε₂` is below the
critical budget. -/
theorem grid_two_two_agree {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) :
    Fintype.card (Fin 2) * gridUserMean ε₁ 2 = gridMean (Real.exp ε₁) (Real.exp ε₁ ^ 2) ∧
      Real.exp (gridCritical ε₁ (Fintype.card (Fin 2)) 2) = Real.exp ε₁ ^ 2 ∧
      (ε₂ ≤ 2 * ε₁ → (gridMean (Real.exp ε₁) (Real.exp ε₂) < gridMean (Real.exp ε₁) (Real.exp ε₁ ^ 2) ↔
        ε₂ < gridCritical ε₁ (Fintype.card (Fin 2)) 2)) := by
  have hc : gridCritical ε₁ (Fintype.card (Fin 2)) 2 = 2 * ε₁ := by
    rw [gridCritical_two_hospitals h1]; simp
  have he : Real.exp (2 * ε₁) = Real.exp ε₁ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  refine ⟨?_, by rw [hc, he], fun h => ?_⟩
  · rw [gridUserMean_two h1.le, gridMean_sq (Real.exp_pos ε₁), Fintype.card_fin]
    push_cast
    ring
  · rw [hc]
    constructor
    · intro hlt
      refine lt_of_le_of_ne h fun e => ?_
      rw [e, he] at hlt
      exact lt_irrefl _ hlt
    · intro hlt
      refine gridMean_lt (Real.one_lt_exp_iff.2 h1) (Real.exp_pos ε₂) ?_
      rw [← he]
      exact Real.exp_lt_exp.2 hlt

/-! ### Three hospitals: worked cases -/

/-- The mean of one user with three bits, for `a = e^ε ≤ 5`. -/
theorem gridUserMean_three {ε : ℝ} (hε : 0 ≤ ε) (h5 : Real.exp ε ≤ 5) :
    gridUserMean ε 3 = 3 * (1 + 3 * Real.exp ε) / (4 * (1 + Real.exp ε)) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [gridUserMean_eq_iff hε]
  generalize Real.exp ε = a at *
  have ha : 0 < 4 * (1 + a) := by linarith
  have h1 : 1 ≤ 3 * (1 + 3 * a) / (4 * (1 + a)) := by rw [le_div_iff₀ ha]; linarith
  have h2 : 3 * (1 + 3 * a) / (4 * (1 + a)) ≤ 2 := by rw [div_le_iff₀ ha]; linarith
  have h3 : 3 * (1 + 3 * a) / (4 * (1 + a)) * (4 * (1 + a)) = 3 * (1 + 3 * a) := div_mul_cancel₀ _ ha.ne'
  generalize 3 * (1 + 3 * a) / (4 * (1 + a)) = x at *
  have hch : Nat.choose 3 2 = 3 := rfl
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, hch]
  push_cast
  rw [max_eq_right (by linarith : 0 - x ≤ 0), max_eq_right (by linarith : 1 - x ≤ 0),
    max_eq_left (by linarith : 0 ≤ 2 - x), max_eq_left (by linarith : 0 ≤ 3 - x), max_eq_left (by linarith : 0 ≤ x - 0),
    max_eq_left (by linarith : 0 ≤ x - 1), max_eq_right (by linarith : x - 2 ≤ 0), max_eq_right (by linarith : x - 3 ≤ 0)]
  linarith

/-- **Two users, three hospitals, `a = 2`.** The largest mean of the user guarantee alone is `7/2`, and a mechanism with both
guarantees attains it if and only if `b ≥ 4`. -/
theorem grid_two_three_example {b : ℝ} (hb : 0 < b) :
    Fintype.card (Fin 2) * gridUserMean (Real.log 2) 3 = 7 / 2 ∧
      ((∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
        UserSecretDP (Real.log 2) M ∧ ColSecretDP (Real.log b) M ∧
        auditMean M id (fun s g => (gridCorrect s g : ℝ)) = 7 / 2) ↔ 4 ≤ b) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hμ : gridUserMean (Real.log 2) 3 = 7 / 4 := by
    rw [gridUserMean_three hl.le (by rw [he]; norm_num), he]; norm_num
  have hm : Fintype.card (Fin 2) * gridUserMean (Real.log 2) 3 = 7 / 2 := by
    rw [hμ, Fintype.card_fin]; norm_num
  have ht : ¬∃ m : ℕ, gridUserMean (Real.log 2) 3 = m := by
    rintro ⟨m, h⟩
    rw [hμ, div_eq_iff (by norm_num)] at h
    have : 7 = m * 4 := by exact_mod_cast h
    omega
  refine ⟨hm, ?_⟩
  rw [← hm, grid_mean_attained_iff hl (by norm_num), ← Real.exp_le_exp, exp_gridCritical_of_not_tie _ ht, he,
    Real.exp_log hb, Fintype.card_fin]
  norm_num

/-- **The tie case: two users, three hospitals, `a = 5`.** The largest mean of the user guarantee alone is `4`, and a mechanism
with both guarantees attains it if and only if `b ≥ 5`. So here a hospital guarantee with the same budget does not help. -/
theorem grid_two_three_tie {b : ℝ} (hb : 0 < b) :
    Fintype.card (Fin 2) * gridUserMean (Real.log 5) 3 = 4 ∧
      ((∃ M : (Fin 2 → Fin 3 → Bool) → Measure (Fin 2 → Fin 3 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
        UserSecretDP (Real.log 5) M ∧ ColSecretDP (Real.log b) M ∧
        auditMean M id (fun s g => (gridCorrect s g : ℝ)) = 4) ↔ 5 ≤ b) := by
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have he : Real.exp (Real.log 5) = 5 := Real.exp_log (by norm_num)
  have hμ : gridUserMean (Real.log 5) 3 = 2 := by
    rw [gridUserMean_three hl.le he.le, he]; norm_num
  have hm : Fintype.card (Fin 2) * gridUserMean (Real.log 5) 3 = 4 := by
    rw [hμ, Fintype.card_fin]; norm_num
  have ht : ∃ m : ℕ, gridUserMean (Real.log 5) 3 = m := ⟨2, by rw [hμ]; norm_num⟩
  refine ⟨hm, ?_⟩
  rw [← hm, grid_mean_attained_iff hl (by norm_num), ← Real.exp_le_exp, exp_gridCritical_of_tie _ ht, he,
    Real.exp_log hb, Fintype.card_fin, Real.sqrt_sq (by norm_num)]

end DPLean
