import DPLean.Auditing.TwoUsersExact
import DPLean.Auditing.OverlappingUnits

/-!
# One-run auditing with two overlapping privacy units: when does the second guarantee change the tail? (two users, `L` hospitals)

The setting. There are two users and `L` hospitals, and one canary for each pair (user, hospital). So there are `2 L` independent
uniform secret bits. The mechanism is `ε₁`-DP for the replacement of the `L` bits of one user (`UserSecretDP`) and `ε₂`-DP for the
replacement of the two bits of one hospital (`ColSecretDP`). `W` is the number of correct guesses (`gridCorrect`). Write
`E = e^ε₁`. With the user guarantee alone, the largest value of `P[W ≥ v]` is `twoUserMax ε₁ L v`, the largest of the values
`twoUserVal ε₁ L v t` over the thresholds `t = 0, …, L + 1` (`DPLean.Auditing.TwoUsersExact`). The number `⌈v / 2⌉ = (v + 1) / 2` is
the middle threshold. `HospitalRedundant ε₁ L v` says that some threshold different from the middle one is optimal. Ties are
permitted: the middle threshold can be optimal at the same time.

The results.

* `twoRows_attained`: for each threshold `t ≠ ⌈v / 2⌉`, one mechanism has both guarantees with the same `ε` and has exactly the
  probability `twoUserVal ε L v t`.
* `twoRows_isGreatest_of_redundant`: if `HospitalRedundant ε₁ L v` and `ε₁ ≤ ε₂`, then `twoUserMax ε₁ L v` is also the greatest
  probability with both guarantees. The hospital guarantee gives no help to the auditor's bound.
* `twoRows_likelihood_unique`: if `ε₁ > 0`, `1 ≤ v ≤ 2 L` and only the middle threshold is optimal, then the optimal likelihood for the
  user guarantee alone is unique up to a factor.
* `twoRows_exists_lt_of_not_redundant`: if `HospitalRedundant ε₁ L v` is false, `ε₁ > 0`, `1 ≤ v ≤ 2 L` and `ε₂ < 2 ε₁`, then one number
  `c < twoUserMax ε₁ L v` is an upper bound for all mechanisms with both guarantees and all auditors.
* `twoRowsSup_eq_iff`: the criterion. For `0 < ε₁ ≤ ε₂ < 2 ε₁` and `1 ≤ v ≤ 2 L`, the supremum with both guarantees is equal to
  `twoUserMax ε₁ L v` if and only if `HospitalRedundant ε₁ L v`.
* `hospitalRedundant_two_iff`: for `L = 2`, `ε₁ > 0` and `1 ≤ v ≤ 4` the guarantee is redundant exactly for `v = 2, 3`. This agrees with
  `DPLean.Auditing.OverlappingUnits`; `twoUserMax_two_eq_gridTail` identifies the four values.
* `hospitalRedundant_three_iff`: for `L = 3`, `ε₁ > 0` and `1 ≤ v ≤ 6` it is redundant exactly for `v = 2`, for `v = 5`, and for `v = 3` if `E ≥ 14`. At `E = 14`
  there is a tie. `hospitalRedundant_three_log_three` is the table for `E = 3`.

The proof. A replacement at one hospital changes each user's number of correct guesses by at most one. So it changes the level of
`twoUserLevel v t` by two only from `(t - 1, t - 1)` to `(t, t)`, and only if `2 t - 2 < v ≤ 2 t`, that is `t = ⌈v / 2⌉`. This gives the
redundant direction. For the other direction, take a likelihood with the optimal value. Then the upper estimate in
`DPLean.Auditing.TwoUsersExact` is an equality for each level set (`minMaxForm_level_optimal`), so each pair of level sets is optimal.
The union and the intersection of the row set and the column set are optimal too. For a set that is optimal with itself, the rows with
a nonnegative gain and the rows with a positive gain are threshold sets, and they are also optimal. If only one threshold is optimal, all
these sets are equal. So the likelihood is `E ^ level` up to a factor, and one replacement at a hospital has the ratio `E²`. Compactness
gives the uniform gap.

Limits. Pure DP, two users, one canary for each cell, uniform independent bits. For `ε₂ ≥ 2 ε₁` the hospital guarantee follows from
the user guarantee (`UserSecretDP.colSecretDP`), so it is always redundant. When the guarantee is not redundant, this file does not
give the exact maximum with both guarantees for a general `L`.

Earlier work. One-run auditing is from Steinke, Nasr and Jagielski (arXiv 2305.08846). Records that belong to several users are the
model of Ganesh, McKenna and McMahan (arXiv 2503.03622). Xu and Zhao (arXiv 2511.10226) describe the extreme points of the feasible
posteriors of pure DP; the reduction to integer levels is known. We did not find an earlier criterion that connects the set of optimal
thresholds to the redundancy of a second privacy relation.
-/

open MeasureTheory Finset

namespace DPLean

open private minMaxForm minMaxForm_comm minMaxForm_add_const minMaxForm_le_of_sets minMaxForm_sets_le sum_level_eq
  numTrue numTrue_le secPat secPat_update_zero secPat_update_one userCorrect_secPat_zero userCorrect_secPat_one
  userCorrect_symm sum_secPat levelZ levelZ_pos twoUserVal_eq twoUserVal_nonneg twoUserLevel_le twoUserLevel_comm real_sum_dirac
  from DPLean.Auditing.TwoUsersExact

/-- Some threshold different from the middle one `⌈v / 2⌉` is optimal for the user guarantee alone. By `twoRowsSup_eq_iff` this is the
exact condition for a hospital guarantee with `ε ≤ ε₂ < 2 ε` to have no effect on the largest `P[W ≥ v]`. -/
def HospitalRedundant (ε : ℝ) (L v : ℕ) : Prop :=
  ∃ t ≤ L + 1, t ≠ (v + 1) / 2 ∧ twoUserVal ε L v t = twoUserMax ε L v

/-- It is sufficient to compare the other thresholds with the middle one. -/
theorem hospitalRedundant_iff_le (ε : ℝ) (L v : ℕ) :
    HospitalRedundant ε L v ↔
      ∃ t ≤ L + 1, t ≠ (v + 1) / 2 ∧ twoUserVal ε L v ((v + 1) / 2) ≤ twoUserVal ε L v t := by
  constructor
  · rintro ⟨t, ht, hne, h⟩
    by_cases hm : (v + 1) / 2 ≤ L + 1
    · exact ⟨t, ht, hne, h ▸ twoUserVal_le_twoUserMax ε L v hm⟩
    · -- a middle threshold above `L + 1` has the same value as `L + 1`
      refine ⟨t, ht, hne, h ▸ le_of_eq_of_le ?_ (twoUserVal_le_twoUserMax ε L v le_rfl)⟩
      have e : ∀ i ∈ range (L + 1), ∀ j ∈ range (L + 1),
          twoUserLevel v ((v + 1) / 2) i j = twoUserLevel v (L + 1) i j := by
        intro i hi j hj
        have hi := mem_range.1 hi
        have hj := mem_range.1 hj
        unfold twoUserLevel
        split_ifs <;> omega
      unfold twoUserVal
      congr 1 <;> exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [e i hi j hj]
  · rintro ⟨t, ht, hne, h⟩
    obtain ⟨s, hs, hs'⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := L + 1)) (twoUserVal ε L v)
    have hs1 : s ≤ L + 1 := by have := mem_range.1 hs; omega
    by_cases hst : s = (v + 1) / 2
    · refine ⟨t, ht, hne, le_antisymm (twoUserVal_le_twoUserMax ε L v ht) ?_⟩
      rw [twoUserMax, hs', hst]
      exact h
    · exact ⟨s, hs1, hst, hs'.symm⟩

/-! ### The redundant direction -/

/-- A hospital replacement changes the level by at most one if the threshold is not the middle one. -/
private lemma twoUserLevel_col_le {v t i j i' j' : ℕ} (ht : t ≠ (v + 1) / 2) (hi : i ≤ i' + 1) (hj : j ≤ j' + 1) :
    twoUserLevel v t i j ≤ twoUserLevel v t i' j' + 1 := by
  unfold twoUserLevel
  split_ifs <;> omega

variable {L : ℕ}

/-- The replacement of one bit changes the number of correct guesses by at most one. -/
private lemma userCorrect_le_update (s g : Fin 2 → Fin L → Bool) (h : Fin L) (a : Fin 2 → Bool) (u : Fin 2) :
    userCorrect s g u ≤ userCorrect (fun u => Function.update (s u) h (a u)) g u + 1 := by
  unfold userCorrect
  refine (card_le_card (t := insert h (univ.filter fun i => g u i = Function.update (s u) h (a u) i)) fun i hi => ?_).trans
    (card_insert_le _ _)
  by_cases hih : i = h
  · simp [hih]
  · simpa [hih] using hi

/-- **Each threshold that is not the middle one is attained with both guarantees.** The outputs are the guesses. -/
theorem twoRows_attained {ε : ℝ} (hε : 0 ≤ ε) (L v : ℕ) {t : ℕ} (ht : t ≠ (v + 1) / 2) :
    ∃ M : (Fin 2 → Fin L → Bool) → Measure (Fin 2 → Fin L → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if v ≤ gridCorrect s g then 1 else 0) = twoUserVal ε L v t := by
  classical
  have : DiscreteMeasurableSpace (Fin 2 → Fin L → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hZ := levelZ_pos ε L v t
  let w : (Fin 2 → Fin L → Bool) → (Fin 2 → Fin L → Bool) → ℝ := fun s g =>
    Real.exp ε ^ twoUserLevel v t (userCorrect s g 0) (userCorrect s g 1) / levelZ ε L v t
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => by positivity
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    simp only [w, userCorrect_symm s]
    rw [sum_secPat s]
    simp only [userCorrect_secPat_zero, userCorrect_secPat_one, ← sum_div]
    exact div_self hZ.ne'
  have hlev : ∀ m n : ℕ, m ≤ n + 1 → Real.exp ε ^ m / levelZ ε L v t ≤ Real.exp ε * (Real.exp ε ^ n / levelZ ε L v t) := by
    intro m n hmn
    rw [← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hE hmn) hZ.le
  have hdpU : ∀ s u a g, w s g ≤ Real.exp ε * w (Function.update s u a) g := by
    intro s u a g
    have hne : ∀ v, v ≠ u → userCorrect (Function.update s u a) g v = userCorrect s g v := fun v hv => by
      simp [userCorrect, Function.update_of_ne hv]
    simp only [w]
    fin_cases u
    · rw [hne 1 (by decide)]
      exact hlev _ _ (twoUserLevel_le _ _ _ _ _)
    · rw [hne 0 (by decide), twoUserLevel_comm, twoUserLevel_comm v t (userCorrect s g 0)]
      exact hlev _ _ (twoUserLevel_le _ _ _ _ _)
  have hdpH : ∀ s h (a : Fin 2 → Bool) g, w s g ≤ Real.exp ε * w (fun u => Function.update (s u) h (a u)) g :=
    fun s h a g => hlev _ _ (twoUserLevel_col_le ht (userCorrect_le_update s g h a 0) (userCorrect_le_update s g h a 1))
  let M : (Fin 2 → Fin L → Bool) → Measure (Fin 2 → Fin L → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_dirac (h0w s) S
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
      (congrArg (Real.exp ε * ·) (hM (fun u => Function.update (s u) h (a u)) S)).symm)
    simp only [mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdpH s h a g
    · simp
  · -- the probability is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * (if v ≤ gridCorrect s g then 1 else 0) = twoUserVal ε L v t := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, w, gridCorrect, userCorrect_symm s, Fin.sum_univ_two]
      rw [sum_secPat s, twoUserVal_eq]
      simp only [userCorrect_secPat_zero, userCorrect_secPat_one, div_mul_eq_mul_div, ← sum_div]
    have hN : (Fintype.card (Fin 2 → Fin L → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN

/-- **Redundant: attainment.** One mechanism with both guarantees, also for `ε₂ = ε₁`, has the largest probability for the user
guarantee alone. -/
theorem twoRows_max_attained_of_redundant {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) {v : ℕ}
    (h : HospitalRedundant ε₁ L v) :
    ∃ M : (Fin 2 → Fin L → Bool) → Measure (Fin 2 → Fin L → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if v ≤ gridCorrect s g then 1 else 0) = twoUserMax ε₁ L v := by
  obtain ⟨t, -, hne, ht⟩ := h
  obtain ⟨M, hP, hU, hC, hM⟩ := twoRows_attained h1 L v hne
  exact ⟨M, hP, hU, hC.mono h12, hM.trans ht⟩

/-- The values of `P[W ≥ v]` for the mechanisms that output the guesses and have both guarantees. -/
def twoRowsValues (ε₁ ε₂ : ℝ) (L v : ℕ) : Set ℝ :=
  {r | ∃ M : (Fin 2 → Fin L → Bool) → Measure (Fin 2 → Fin L → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
    UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if v ≤ gridCorrect s g then 1 else 0) = r}

/-- `twoUserMax ε₁ L v` is an upper bound with both guarantees; it uses only the user guarantee. -/
theorem twoRowsValues_le {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) {v : ℕ} {r : ℝ} (hr : r ∈ twoRowsValues ε₁ ε₂ L v) :
    r ≤ twoUserMax ε₁ L v := by
  obtain ⟨M, hP, hU, -, rfl⟩ := hr
  exact twoUserAudit_tail_le h1 M hU id (fun g => (Set.toFinite _).measurableSet) v

/-- **The redundant direction.** The greatest probability with both guarantees is the one for the user guarantee alone. By
`twoUserAudit_tail_le`, a mechanism with a different output space and a measurable guess does not have a larger probability. -/
theorem twoRows_isGreatest_of_redundant {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) {v : ℕ}
    (h : HospitalRedundant ε₁ L v) : IsGreatest (twoRowsValues ε₁ ε₂ L v) (twoUserMax ε₁ L v) :=
  ⟨twoRows_max_attained_of_redundant h1 h12 h, fun _ hr => twoRowsValues_le h1 hr⟩

/-! ### Optimal pairs of sets -/

section Form

variable {α : Type*} [Fintype α]

/-- **Equality in the layer-cake bound.** If the bound for functions is an equality, then each pair of level sets is optimal. -/
private lemma minMaxForm_level_optimal {c : α → ℕ} {v : ℕ} {P l K d : ℝ}
    (hK : ∀ S T : α → Prop, ∀ [DecidablePred S] [DecidablePred T],
      minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤ K)
    {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ d) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ d)
    (heq : d * K ≤ minMaxForm c v P l f g) {z : ℝ} (hz0 : 0 ≤ z) (hzd : z < d) :
    K ≤ minMaxForm c v P l (fun a => if z < f a then 1 else 0) (fun b => if z < g b then 1 else 0) := by
  classical
  -- the next value above `z`
  obtain ⟨y, hzy, hyd, hyf, hyg⟩ : ∃ y, z < y ∧ y ≤ d ∧ (∀ a, z < f a → y ≤ f a) ∧ ∀ a, z < g a → y ≤ g a := by
    let V : Finset ℝ := (insert d (univ.image f ∪ univ.image g)).filter (z < ·)
    have hV : V.Nonempty := ⟨d, by simp [V, hzd]⟩
    refine ⟨V.min' hV, (mem_filter.1 (V.min'_mem hV)).2, V.min'_le _ (by simp [V, hzd]), fun a ha => V.min'_le _ ?_,
      fun a ha => V.min'_le _ ?_⟩ <;> simp [V, ha]
  -- remove the layer from `z` to `y`
  let cut : ℝ → ℝ := fun r => if z < r then r - (y - z) else r
  have hcut : ∀ r, 0 ≤ r ∧ r ≤ d → (z < r → y ≤ r) → 0 ≤ cut r ∧ cut r ≤ d - (y - z) := by
    intro r hr h
    simp only [cut]
    split_ifs with h1
    · have := h h1
      constructor <;> linarith [hr.2]
    · exact ⟨hr.1, by linarith⟩
  have h1 := minMaxForm_le_of_sets (d := d - (y - z)) (by linarith) hK (fun a => hcut _ (hf a) (hyf a))
    (fun a => hcut _ (hg a) (hyg a))
  have h2 : minMaxForm c v P l f g = minMaxForm c v P l (fun a => cut (f a)) (fun a => cut (g a)) +
      (y - z) * minMaxForm c v P l (fun a => if z < f a then 1 else 0) (fun b => if z < g b then 1 else 0) := by
    unfold minMaxForm
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have ha := hyf a
    have hb := hyg b
    simp only [cut]
    by_cases hfa : z < f a <;> by_cases hgb : z < g b
    · simp only [hfa, hgb, ite_true, min_sub_sub_right, max_sub_sub_right, min_self, max_self]
      split_ifs <;> ring
    · have hb' := not_lt.1 hgb
      have ha' := ha hfa
      simp only [hfa, hgb, ite_true, ite_false, min_eq_right (hb'.trans hfa.le), max_eq_left (hb'.trans hfa.le),
        min_eq_right (show g b ≤ f a - (y - z) by linarith), max_eq_left (show g b ≤ f a - (y - z) by linarith)]
      norm_num
      split_ifs <;> ring
    · have ha' := not_lt.1 hfa
      have hb' := hb hgb
      simp only [hfa, hgb, ite_true, ite_false, min_eq_left (ha'.trans hgb.le), max_eq_right (ha'.trans hgb.le),
        min_eq_left (show f a ≤ g b - (y - z) by linarith), max_eq_right (show f a ≤ g b - (y - z) by linarith)]
      norm_num
      split_ifs <;> ring
    · simp only [hfa, hgb, ite_false]
      norm_num
  have h3 : (y - z) * K ≤
      (y - z) * minMaxForm c v P l (fun a => if z < f a then 1 else 0) (fun b => if z < g b then 1 else 0) := by
    linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The union and the intersection of the row set and the column set are at least as good on average. -/
private lemma minMaxForm_union_inter (c : α → ℕ) (v : ℕ) {P l : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l) (S T : α → Prop)
    [DecidablePred S] [DecidablePred T] :
    2 * minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤
      minMaxForm c v P l (fun a => if S a ∨ T a then 1 else 0) (fun b => if S b ∨ T b then 1 else 0) +
      minMaxForm c v P l (fun a => if S a ∧ T a then 1 else 0) (fun b => if S b ∧ T b then 1 else 0) := by
  rw [two_mul]
  nth_rewrite 2 [minMaxForm_comm]
  unfold minMaxForm
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases h : v ≤ c a + c b <;> by_cases h1 : S a <;> by_cases h2 : S b <;> by_cases h3 : T a <;>
    by_cases h4 : T b <;> simp [h, h1, h2, h3, h4, hP, hl]

/-- For a fixed column set, the form is a constant plus the sum of the gains of the rows. The gain of a row is a nondecreasing
function of its number of correct guesses. -/
private lemma exists_gain (c : α → ℕ) (v : ℕ) {P l : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l) (T : α → Prop) [DecidablePred T] :
    ∃ β : ℕ → ℝ, Monotone β ∧ ∃ F₀ : ℝ, ∀ S : α → Prop, ∀ [DecidablePred S],
      minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) =
        F₀ + ∑ a, if S a then β (c a) else 0 := by
  refine ⟨fun n => ∑ b, if v ≤ n + c b then P * (if T b then 1 else 0) else -(l * (if T b then 0 else 1)), ?_,
    minMaxForm c v P l (fun _ => 0) (fun b => if T b then 1 else 0), fun S _ => ?_⟩
  · intro n n' hn
    refine sum_le_sum fun b _ => ?_
    by_cases h1 : v ≤ n + c b
    · have h2 : v ≤ n' + c b := by omega
      simp [h1, h2]
    · by_cases h2 : v ≤ n' + c b <;> by_cases h3 : T b <;> simp [h1, h2, h3, hP, hl]
  · unfold minMaxForm
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases hS : S a
    · simp only [hS, ite_true, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases h1 : v ≤ c a + c b <;> by_cases h3 : T b <;> simp [h1, h3]
    · simp [hS]

/-- An increasing condition on `{0, …, k}` is a threshold condition. -/
private lemma exists_threshold (k : ℕ) (Q : ℕ → Prop) (hQ : ∀ m n, m ≤ n → Q m → Q n) :
    ∃ p ≤ k + 1, ∀ n ≤ k, p ≤ n ↔ Q n := by
  classical
  have hex : ∃ p, k + 1 ≤ p ∨ Q p := ⟨k + 1, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun n hn => ⟨fun h => ?_, fun h => Nat.find_min' hex (Or.inr h)⟩⟩
  rcases Nat.find_spec hex with h1 | h1
  · omega
  · exact hQ _ _ h h1

/-- **Uniqueness for sets.** If only one common threshold is optimal, then only one pair of sets is optimal. -/
private lemma optimal_sets_unique {c : α → ℕ} {k : ℕ} (hc : ∀ a, c a ≤ k) {v : ℕ} {P l K : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l)
    (hK : ∀ t ≤ k + 1,
      minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if t ≤ c b then 1 else 0) ≤ K)
    {t₀ : ℕ} (huniq : ∀ t ≤ k + 1,
      K ≤ minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if t ≤ c b then 1 else 0) → t = t₀)
    (S T : α → Prop) [DecidablePred S] [DecidablePred T]
    (hST : K ≤ minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0)) (a : α) :
    (S a ↔ t₀ ≤ c a) ∧ (T a ↔ t₀ ≤ c a) := by
  have hall : ∀ S T : α → Prop, ∀ [DecidablePred S] [DecidablePred T],
      minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤ K :=
    fun S T _ _ => minMaxForm_sets_le hc v hP hl hK S T
  have hUI : ∀ S T : α → Prop, ∀ [DecidablePred S] [DecidablePred T],
      K ≤ minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) →
      K ≤ minMaxForm c v P l (fun a => if S a ∨ T a then 1 else 0) (fun b => if S b ∨ T b then 1 else 0) ∧
      K ≤ minMaxForm c v P l (fun a => if S a ∧ T a then 1 else 0) (fun b => if S b ∧ T b then 1 else 0) := by
    intro S T _ _ h
    have h1 := minMaxForm_union_inter c v hP hl S T
    have h2 := hall (fun a => S a ∨ T a) (fun a => S a ∨ T a)
    have h3 := hall (fun a => S a ∧ T a) (fun a => S a ∧ T a)
    constructor <;> linarith
  -- a set that is optimal with itself is the threshold set
  have hdiag : ∀ S : α → Prop, ∀ [DecidablePred S], K ≤ minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if S b then 1 else 0) →
      ∀ a, S a ↔ t₀ ≤ c a := by
    intro S _ h
    obtain ⟨β, hβ, F₀, hF⟩ := exists_gain c v hP hl S
    -- a threshold set with at least the gain of `S` in each row
    have hrow : ∀ p : ℕ, (∀ a, (if S a then β (c a) else 0) ≤ if p ≤ c a then β (c a) else 0) →
        K ≤ minMaxForm c v P l (fun a => if p ≤ c a then 1 else 0) (fun b => if S b then 1 else 0) := by
      intro p hp
      rw [hF] at h ⊢
      linarith [sum_le_sum fun a (_ : a ∈ univ) => hp a]
    -- `S` has all rows with a positive gain and no row with a negative gain
    have hgain : ∀ a, (0 < β (c a) → S a) ∧ (S a → 0 ≤ β (c a)) := by
      have h1 : ∀ a, (if S a then β (c a) else 0) ≤ if 0 ≤ β (c a) then β (c a) else 0 := by
        intro a
        split_ifs <;> linarith
      have h2 := hall (fun a => 0 ≤ β (c a)) S
      rw [hF] at h h2
      have h3 := (sum_eq_sum_iff_of_le fun a (_ : a ∈ univ) => h1 a).1
        (le_antisymm (sum_le_sum fun a _ => h1 a) (by linarith))
      intro a
      have h4 := h3 a (mem_univ a)
      constructor
      · intro h5
        by_contra h6
        rw [ite_eq_right h6, ite_eq_left h5.le] at h4
        linarith
      · intro h5
        by_contra h6
        rw [ite_eq_left h5, ite_eq_right h6] at h4
        linarith
    obtain ⟨p, hp, hp'⟩ := exists_threshold k (fun n => 0 ≤ β n) fun m n hmn h => h.trans (hβ hmn)
    obtain ⟨q, hq, hq'⟩ := exists_threshold k (fun n => 0 < β n) fun m n hmn h => h.trans_le (hβ hmn)
    have hSp : ∀ a, S a → p ≤ c a := fun a ha => (hp' _ (hc a)).2 ((hgain a).2 ha)
    have hqS : ∀ a, q ≤ c a → S a := fun a ha => (hgain a).1 ((hq' _ (hc a)).1 ha)
    have ep : p = t₀ := by
      refine huniq p hp ?_
      have h1 := (hUI (fun a => p ≤ c a) S (hrow p fun a => ?_)).1
      · have e : ∀ a, (p ≤ c a ∨ S a) ↔ p ≤ c a := fun a => ⟨fun h => h.elim id (hSp a), Or.inl⟩
        simpa only [e] using h1
      · have h2 := hp' _ (hc a)
        have h3 := hSp a
        by_cases h4 : S a
        · rw [ite_eq_left h4, ite_eq_left (h3 h4)]
        · rw [ite_eq_right h4]
          split_ifs with h5
          · exact h2.1 h5
          · exact le_rfl
    have eq : q = t₀ := by
      refine huniq q hq ?_
      have h1 := (hUI (fun a => q ≤ c a) S (hrow q fun a => ?_)).2
      · have e : ∀ a, (q ≤ c a ∧ S a) ↔ q ≤ c a := fun a => ⟨And.left, fun h => ⟨h, hqS a h⟩⟩
        simpa only [e] using h1
      · have h2 := hq' _ (hc a)
        have h3 := hqS a
        by_cases h4 : q ≤ c a
        · rw [ite_eq_left h4, ite_eq_left (h3 h4)]
        · rw [ite_eq_right h4]
          have : β (c a) ≤ 0 := not_lt.1 fun h => h4 (h2.2 h)
          split_ifs <;> linarith
    exact fun a => ⟨fun h => ep ▸ hSp a h, fun h => hqS a (eq ▸ h)⟩
  have h1 := hdiag _ (hUI S T hST).1 a
  have h2 := hdiag _ (hUI S T hST).2 a
  tauto

/-- **Uniqueness of the likelihood.** If only the threshold `t₀` is optimal, an optimal likelihood is `E ^ level` up to a factor. -/
private lemma tail_unique {c : α → ℕ} {k : ℕ} (hc : ∀ a, c a ≤ k) {v : ℕ} {E l : ℝ} (hE : 1 < E)
    (hl0 : 0 < l) (hl1 : l < 1)
    (hlev : ∀ t ≤ k + 1,
      ∑ a, ∑ b, E ^ twoUserLevel v t (c a) (c b) * ((if v ≤ c a + c b then 1 else 0) - l) ≤ 0)
    {t₀ : ℕ} (huniq : ∀ t ≤ k + 1,
      0 ≤ ∑ a, ∑ b, E ^ twoUserLevel v t (c a) (c b) * ((if v ≤ c a + c b then 1 else 0) - l) → t = t₀)
    {x : α → α → ℝ} (hx : ∀ a b, 0 < x a b) (h0 : ∀ a a' b, x a b ≤ E * x a' b) (h1 : ∀ a b b', x a b ≤ E * x a b')
    (hopt : 0 ≤ ∑ a, ∑ b, x a b * ((if v ≤ c a + c b then 1 else 0) - l)) :
    ∃ m : ℝ, ∀ a b, x a b = m * E ^ twoUserLevel v t₀ (c a) (c b) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨0, fun a => isEmptyElim a⟩
  have hE2 : 0 < E - 1 := by linarith
  have hP : 0 ≤ (1 - l) * E := mul_nonneg (by linarith) (by linarith)
  -- row minima, column minima and the global minimum
  choose p hp using fun a => Finite.exists_min (x a)
  choose q hq using fun b => Finite.exists_min fun a => x a b
  obtain ⟨⟨a₀, b₀⟩, hm⟩ := Finite.exists_min fun z : α × α => x z.1 z.2
  have hm : ∀ a b, x a₀ b₀ ≤ x a b := fun a b => hm (a, b)
  set m := x a₀ b₀ with hmdef
  have hm0 : 0 < m := hx _ _
  let R : α → ℝ := fun a => x a (p a) - m
  let C : α → ℝ := fun b => x (q b) b - m
  have hpt : ∀ a b, x a b * ((if v ≤ c a + c b then 1 else 0) - l) ≤
      if v ≤ c a + c b then (1 - l) * E * min (m + R a) (m + C b) else -(l * max (m + R a) (m + C b)) := by
    intro a b
    simp only [R, C, add_sub_cancel]
    split_ifs
    · have h2 : x a b ≤ E * min (x a (p a)) (x (q b) b) := by
        rcases min_cases (x a (p a)) (x (q b) b) with h | h
        · rw [h.1]; exact h1 _ _ _
        · rw [h.1]; exact h0 _ _ _
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hl1.le)]
    · have h2 : max (x a (p a)) (x (q b) b) ≤ x a b := max_le (hp a b) (hq b a)
      nlinarith [mul_le_mul_of_nonneg_left h2 hl0.le]
  have hR : ∀ a, 0 ≤ R a ∧ R a ≤ (E - 1) * m := fun a =>
    ⟨sub_nonneg.2 (hm _ _), by have := (hp a b₀).trans (h0 a a₀ b₀); simp only [R]; linarith⟩
  have hC : ∀ b, 0 ≤ C b ∧ C b ≤ (E - 1) * m := fun b =>
    ⟨sub_nonneg.2 (hm _ _), by have := (hq b a₀).trans (h1 a₀ b b₀); simp only [C]; linarith⟩
  set F := ∑ a, ∑ b, if v ≤ c a + c b then (1 - l) * E else -l with hF
  simp only [sum_level_eq, ← hF] at hlev huniq
  have hd : 0 < (E - 1) * m := mul_pos hE2 hm0
  have hK1 : ∀ t ≤ k + 1, minMaxForm c v ((1 - l) * E) l (fun a => if t ≤ c a then 1 else 0)
      (fun b => if t ≤ c b then 1 else 0) ≤ -F / (E - 1) := by
    intro t ht
    rw [le_div_iff₀ hE2]
    linarith [hlev t ht]
  have hK2 : ∀ t ≤ k + 1, -F / (E - 1) ≤ minMaxForm c v ((1 - l) * E) l (fun a => if t ≤ c a then 1 else 0)
      (fun b => if t ≤ c b then 1 else 0) → t = t₀ := by
    intro t ht h
    rw [div_le_iff₀ hE2] at h
    exact huniq t ht (by linarith)
  have hK : ∀ S T : α → Prop, ∀ [DecidablePred S] [DecidablePred T],
      minMaxForm c v ((1 - l) * E) l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤ -F / (E - 1) :=
    fun S T _ _ => minMaxForm_sets_le hc v hP hl0.le hK1 S T
  have h2 := minMaxForm_le_of_sets hd.le hK hR hC
  have h3 : (E - 1) * m * (-F / (E - 1)) = -(m * F) := by field_simp
  have h4 := minMaxForm_add_const c v ((1 - l) * E) l m R C
  rw [← hF] at h4
  -- the total of the estimate is zero, so all estimates are equalities
  have h5 : ∑ a, ∑ b, x a b * ((if v ≤ c a + c b then 1 else 0) - l) ≤
      minMaxForm c v ((1 - l) * E) l (fun a => m + R a) (fun b => m + C b) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => hpt a b
  have heq : ∀ a b, x a b * ((if v ≤ c a + c b then 1 else 0) - l) =
      if v ≤ c a + c b then (1 - l) * E * min (m + R a) (m + C b) else -(l * max (m + R a) (m + C b)) := by
    have h6 := (sum_eq_sum_iff_of_le fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => hpt a b).1
      (le_antisymm h5 (by unfold minMaxForm at h4 h2; linarith))
    exact fun a b => (sum_eq_sum_iff_of_le fun b (_ : b ∈ univ) => hpt a b).1 (h6 a (mem_univ a)) b (mem_univ b)
  have hsets := fun (z : ℝ) (hz0 : 0 ≤ z) (hzd : z < (E - 1) * m) =>
    optimal_sets_unique hc hP hl0.le hK1 hK2 (fun a => z < R a) (fun b => z < C b)
      (minMaxForm_level_optimal hK hR hC (by linarith) hz0 hzd)
  -- the row minima and the column minima have only two values
  have hval : ∀ f : α → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ (E - 1) * m) →
      (∀ z, 0 ≤ z → z < (E - 1) * m → ∀ a, z < f a ↔ t₀ ≤ c a) →
      ∀ a, m + f a = m * if t₀ ≤ c a then E else 1 := by
    intro f hf h a
    split_ifs with ha
    · have : (E - 1) * m ≤ f a := by
        by_contra h7
        exact lt_irrefl _ ((h (f a) (hf a).1 (not_le.1 h7) a).2 ha)
      linarith [(hf a).2]
    · have : ¬ 0 < f a := fun h7 => ha ((h 0 le_rfl hd a).1 h7)
      linarith [(hf a).1]
  have hR' := hval R hR fun z hz0 hzd a => (hsets z hz0 hzd a).1
  have hC' := hval C hC fun z hz0 hzd a => (hsets z hz0 hzd a).2
  refine ⟨m, fun a b => ?_⟩
  have h7 := heq a b
  have hmE : m * 1 ≤ m * E := mul_le_mul_of_nonneg_left hE.le hm0.le
  have e : ∀ n, n < t₀ ↔ ¬ t₀ ≤ n := fun n => not_le.symm
  rw [hR', hC'] at h7
  by_cases h : v ≤ c a + c b
  · have h8 : x a b = E * min (m * if t₀ ≤ c a then E else 1) (m * if t₀ ≤ c b then E else 1) := by
      simp only [h, ite_true] at h7
      refine mul_right_cancel₀ (sub_pos.2 hl1).ne' ?_
      linarith
    rw [h8]
    simp only [twoUserLevel, e]
    by_cases h9 : t₀ ≤ c a <;> by_cases h10 : t₀ ≤ c b <;>
      simp only [h, h9, h10, ite_true, ite_false, min_self, min_eq_left hmE, min_eq_right hmE] <;>
      simp <;> ring
  · have h8 : x a b = max (m * if t₀ ≤ c a then E else 1) (m * if t₀ ≤ c b then E else 1) := by
      simp only [h, ite_false] at h7
      refine mul_right_cancel₀ hl0.ne' ?_
      linarith
    rw [h8]
    simp only [twoUserLevel, e]
    by_cases h9 : t₀ ≤ c a <;> by_cases h10 : t₀ ≤ c b <;>
      simp only [h, h9, h10, ite_true, ite_false, max_self, max_eq_left hmE, max_eq_right hmE] <;>
      simp

end Form

/-! ### The bound is strict if only the middle threshold is optimal -/

private lemma twoUserMax_pos {ε : ℝ} {v : ℕ} (hv : v ≤ 2 * L) : 0 < twoUserMax ε L v := by
  refine lt_of_lt_of_le ?_ (twoUserVal_le_twoUserMax ε L v (Nat.zero_le _))
  rw [twoUserVal_eq]
  have hn : numTrue (fun _ : Fin L => true) = L := by simp [numTrue]
  have h0 : ∀ a b : Fin L → Bool, 0 ≤ Real.exp ε ^ twoUserLevel v 0 (numTrue a) (numTrue b) *
      (if v ≤ numTrue a + numTrue b then 1 else 0) := fun a b => by positivity
  refine div_pos (sum_pos' (fun a _ => sum_nonneg fun b _ => h0 a b)
    ⟨fun _ => true, mem_univ _, sum_pos' (fun b _ => h0 _ b) ⟨fun _ => true, mem_univ _, ?_⟩⟩) (levelZ_pos ε L v 0)
  rw [hn, ite_eq_left (by omega : v ≤ L + L), mul_one]
  positivity

private lemma twoUserMax_lt_one {ε : ℝ} {v : ℕ} (hv : 1 ≤ v) : twoUserMax ε L v < 1 := by
  refine (sup'_lt_iff _).2 fun t _ => ?_
  rw [twoUserVal_eq, div_lt_one (levelZ_pos ε L v t), levelZ]
  have hn : numTrue (fun _ : Fin L => false) = 0 := by simp [numTrue]
  have h0 : ∀ a b : Fin L → Bool, Real.exp ε ^ twoUserLevel v t (numTrue a) (numTrue b) *
      (if v ≤ numTrue a + numTrue b then 1 else 0) ≤ Real.exp ε ^ twoUserLevel v t (numTrue a) (numTrue b) :=
    fun a b => mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)
  refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => h0 a b)
    ⟨fun _ => false, mem_univ _, sum_lt_sum (fun b _ => h0 _ b) ⟨fun _ => false, mem_univ _, ?_⟩⟩
  rw [hn, ite_eq_right (by omega : ¬ v ≤ 0 + 0), mul_zero]
  positivity

/-- **The optimal likelihood is unique.** Let `x a b` be the likelihood of the patterns `a` and `b` of correct guesses of the two
users, with the inequalities of the user guarantee. If only the middle threshold is optimal and `x` has the optimal value, then `x`
is `E ^ level` up to a factor. -/
theorem twoRows_likelihood_unique {ε : ℝ} (hε : 0 < ε) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2 * L)
    (h : ¬ HospitalRedundant ε L v) {x : (Fin L → Bool) → (Fin L → Bool) → ℝ} (hx : ∀ a b, 0 ≤ x a b)
    (h0 : ∀ a a' b, x a b ≤ Real.exp ε * x a' b) (h1 : ∀ a b b', x a b ≤ Real.exp ε * x a b')
    (hopt : twoUserMax ε L v * ∑ a, ∑ b, x a b ≤
      ∑ a, ∑ b, x a b * (if v ≤ #(univ.filter fun i => a i = true) + #(univ.filter fun i => b i = true) then 1 else 0)) :
    ∃ m : ℝ, ∀ a b, x a b = m * Real.exp ε ^
      twoUserLevel v ((v + 1) / 2) #(univ.filter fun i => a i = true) #(univ.filter fun i => b i = true) := by
  by_cases hpos : ∀ a b, 0 < x a b
  · refine tail_unique (c := numTrue (k := L)) numTrue_le (Real.one_lt_exp_iff.2 hε) (twoUserMax_pos (ε := ε) hv2)
      (twoUserMax_lt_one hv1) (fun t ht => ?_) (fun t ht h2 => ?_) hpos h0 h1 ?_
    · have h2 := twoUserVal_le_twoUserMax ε L v ht
      rw [twoUserVal_eq, div_le_iff₀ (levelZ_pos ε L v t), levelZ] at h2
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      linarith
    · by_contra hne
      refine h ⟨t, ht, hne, le_antisymm (twoUserVal_le_twoUserMax ε L v ht) ?_⟩
      rw [twoUserVal_eq, le_div_iff₀ (levelZ_pos ε L v t), levelZ]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h2
      linarith
    · simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      unfold numTrue
      linarith
  · -- one zero entry gives only zero entries
    push Not at hpos
    obtain ⟨a₀, b₀, h2⟩ := hpos
    refine ⟨0, fun a b => ?_⟩
    rw [zero_mul]
    have h3 : x a₀ b = 0 := le_antisymm ((h1 a₀ b b₀).trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ε).le h2)) (hx _ _)
    exact le_antisymm ((h0 a a₀ b).trans (by rw [h3, mul_zero])) (hx _ _)

/-- The patterns with the first `n` bits equal to `true`. -/
private def firstBits (L n : ℕ) : Fin L → Bool := fun i => decide (i.val < n)

private lemma numTrue_firstBits {n : ℕ} (hn : n ≤ L) : numTrue (firstBits L n) = n := by
  simp [numTrue, firstBits, Fin.card_filter_val_lt, hn]

/-- **The gap.** With both guarantees the likelihood is below the optimal value, with a uniform relative gap. -/
private lemma exists_gap {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 2 * L)
    (h : ¬ HospitalRedundant ε₁ L v) :
    ∃ δ > 0, ∀ x : (Fin L → Bool) → (Fin L → Bool) → ℝ, (∀ a b, 0 ≤ x a b) →
      (∀ a a' b, x a b ≤ Real.exp ε₁ * x a' b) → (∀ a b b', x a b ≤ Real.exp ε₁ * x a b') →
      (∀ a b i p q, x a b ≤ Real.exp ε₂ * x (Function.update a i p) (Function.update b i q)) →
      ∑ a, ∑ b, x a b * (if v ≤ numTrue a + numTrue b then 1 else 0) ≤ (twoUserMax ε₁ L v - δ) * ∑ a, ∑ b, x a b := by
  let K : Set ((Fin L → Bool) → (Fin L → Bool) → ℝ) := {x | (∀ a b, 0 ≤ x a b) ∧
      (∀ a a' b, x a b ≤ Real.exp ε₁ * x a' b) ∧ (∀ a b b', x a b ≤ Real.exp ε₁ * x a b') ∧
      (∀ a b i p q, x a b ≤ Real.exp ε₂ * x (Function.update a i p) (Function.update b i q)) ∧ ∑ a, ∑ b, x a b = 1}
  let φ : ((Fin L → Bool) → (Fin L → Bool) → ℝ) → ℝ := fun x =>
    ∑ a, ∑ b, x a b * (if v ≤ numTrue a + numTrue b then 1 else 0)
  have hφ : Continuous φ := by fun_prop
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := (0 : (Fin L → Bool) → (Fin L → Bool) → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · simp only [K, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
      · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
          isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
          isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun i => isClosed_iInter fun p =>
          isClosed_iInter fun q => isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro x ⟨hx, -, -, -, hs⟩
      refine ⟨fun a b => hx a b, fun a b => ?_⟩
      calc x a b ≤ ∑ b, x a b := single_le_sum (fun b _ => hx a b) (mem_univ b)
        _ ≤ ∑ a, ∑ b, x a b := single_le_sum (f := fun a => ∑ b, x a b) (fun a _ => sum_nonneg fun b _ => hx a b) (mem_univ a)
        _ = 1 := hs
  -- on the compact set, the value is strictly smaller
  have hlt : ∀ x ∈ K, φ x < twoUserMax ε₁ L v := by
    rintro x ⟨hx, hx0, hx1, hxc, hs⟩
    by_contra hge
    obtain ⟨m, hm⟩ := twoRows_likelihood_unique h1 hv1 hv2 h hx hx0 hx1 (by rw [hs, mul_one]; exact not_lt.1 hge)
    have hm0 : 0 < m := by
      by_contra hm0
      have : ∑ a, ∑ b, x a b ≤ 0 := sum_nonpos fun a _ => sum_nonpos fun b _ => by
        rw [hm]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hm0) (by positivity)
      linarith
    set t := (v + 1) / 2 with ht
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ L := by omega
    -- both users change the bit of the same hospital
    have e : Function.update (firstBits L t) ⟨t - 1, by omega⟩ false = firstBits L (t - 1) := by
      funext i
      by_cases hi : i = ⟨t - 1, by omega⟩
      · subst hi
        simp [firstBits]
      · have hi' : i.val ≠ t - 1 := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi]
        simp only [firstBits, decide_eq_decide]
        omega
    have h3 := hxc (firstBits L t) (firstBits L t) ⟨t - 1, by omega⟩ false false
    have e1 : x (firstBits L t) (firstBits L t) = m * Real.exp ε₁ ^ twoUserLevel v t t t := by
      have h4 := hm (firstBits L t) (firstBits L t)
      have h5 := numTrue_firstBits ht2
      unfold numTrue at h5
      rwa [h5] at h4
    have e2 : x (firstBits L (t - 1)) (firstBits L (t - 1)) = m * Real.exp ε₁ ^ twoUserLevel v t (t - 1) (t - 1) := by
      have h4 := hm (firstBits L (t - 1)) (firstBits L (t - 1))
      have h5 := numTrue_firstBits (L := L) (n := t - 1) (by omega)
      unfold numTrue at h5
      rwa [h5] at h4
    have l1 : twoUserLevel v t t t = 2 := by
      unfold twoUserLevel
      split_ifs <;> omega
    have l2 : twoUserLevel v t (t - 1) (t - 1) = 0 := by
      unfold twoUserLevel
      split_ifs <;> omega
    rw [e, e1, e2, l1, l2, pow_zero, mul_one] at h3
    have h6 : Real.exp ε₂ < Real.exp ε₁ ^ 2 := by
      rw [sq, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by linarith)
    nlinarith [mul_lt_mul_of_pos_left h6 hm0]
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ K, φ x ≤ twoUserMax ε₁ L v - δ := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, fun x hx => by simp [hK] at hx⟩
    · obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hK hφ.continuousOn
      exact ⟨twoUserMax ε₁ L v - φ x, sub_pos.2 (hlt x hx), fun y hy => by rw [sub_sub_cancel]; exact hmax hy⟩
  refine ⟨δ, hδ, fun x hx hx0 hx1 hxc => ?_⟩
  rcases (sum_nonneg fun a (_ : a ∈ univ) => sum_nonneg fun b (_ : b ∈ univ) => hx a b).eq_or_lt with hs | hs
  · -- the zero likelihood
    rw [← hs, mul_zero]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_).trans hs.symm.le
    exact mul_le_of_le_one_right (hx a b) (by split_ifs <;> norm_num)
  · set Z := ∑ a, ∑ b, x a b with hZ
    have hscale : ∀ {p q r : ℝ}, p ≤ r * q → p / Z ≤ r * (q / Z) := fun {p q r} h => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h hs.le
    have h2 := hδK (fun a b => x a b / Z) ⟨fun a b => div_nonneg (hx a b) hs.le, fun a a' b => hscale (hx0 a a' b),
      fun a b b' => hscale (hx1 a b b'), fun a b i p q => hscale (hxc a b i p q), by
        simp only [← sum_div]
        exact div_self hs.ne'⟩
    simp only [φ, div_mul_eq_mul_div, ← sum_div] at h2
    exact (div_le_iff₀ hs).1 h2

/-- **The useful direction.** If only the middle threshold is optimal, then one number below `twoUserMax ε₁ L v` is a bound for all
mechanisms with both guarantees and all auditors. The theorem needs only `ε₂ < 2 ε₁`; the case `ε₂ < ε₁` is included. -/
theorem twoRows_exists_lt_of_not_redundant {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v)
    (hv2 : v ≤ 2 * L) (h : ¬ HospitalRedundant ε₁ L v) :
    ∃ c < twoUserMax ε₁ L v, ∀ {Ω : Type*} [MeasurableSpace Ω] (M : (Fin 2 → Fin L → Bool) → Measure Ω)
      [∀ s, IsProbabilityMeasure (M s)], UserSecretDP ε₁ M → ColSecretDP ε₂ M →
      ∀ G : Ω → Fin 2 → Fin L → Bool, (∀ g, MeasurableSet (G ⁻¹' {g})) →
        auditMean M G (fun s g => if v ≤ gridCorrect s g then 1 else 0) ≤ c := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap h1 h21 hv1 hv2 h
  refine ⟨twoUserMax ε₁ L v - δ, by linarith, fun {Ω} _ M _ hU hC G hG => ?_⟩
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin 2 → Fin L → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_secPat g, sum_secPat g]
  simp only [gridCorrect, Fin.sum_univ_two, userCorrect_secPat_zero, userCorrect_secPat_one]
  refine hgap (fun a b => (M (secPat g a b)).real (G ⁻¹' {g})) (fun _ _ => measureReal_nonneg) (fun a a' b => ?_)
    (fun a b b' => ?_) fun a b i p q => ?_
  · have := hU (secPat g a b) 0 (fun i => g 0 i == a' i) _ (hG g)
    rwa [secPat_update_zero] at this
  · have := hU (secPat g a b) 1 (fun i => g 1 i == b' i) _ (hG g)
    rwa [secPat_update_one] at this
  · have := hC (secPat g a b) i ![g 0 i == p, g 1 i == q] _ (hG g)
    have e : (fun u => Function.update (secPat g a b u) i ((![g 0 i == p, g 1 i == q] : Fin 2 → Bool) u)) =
        secPat g (Function.update a i p) (Function.update b i q) := by
      funext u j
      by_cases hj : j = i
      · subst hj
        fin_cases u <;> simp [secPat]
      · fin_cases u <;> simp [secPat, hj]
    rwa [e] at this

/-! ### The criterion -/

/-- The supremum of `P[W ≥ v]` for the mechanisms that output the guesses and have both guarantees. -/
noncomputable def twoRowsSup (ε₁ ε₂ : ℝ) (L v : ℕ) : ℝ := sSup (twoRowsValues ε₁ ε₂ L v)

/-- **The criterion.** For `0 < ε₁ ≤ ε₂ < 2 ε₁` and `1 ≤ v ≤ 2 L`, the hospital guarantee does not change the largest probability of
at least `v` correct guesses if and only if some threshold different from `⌈v / 2⌉` is optimal for the user guarantee alone. -/
theorem twoRowsSup_eq_iff {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v)
    (hv2 : v ≤ 2 * L) : twoRowsSup ε₁ ε₂ L v = twoUserMax ε₁ L v ↔ HospitalRedundant ε₁ L v := by
  refine ⟨fun h => ?_, fun h => (twoRows_isGreatest_of_redundant h1.le h12 h).csSup_eq⟩
  by_contra hn
  obtain ⟨c, hc, hbound⟩ := twoRows_exists_lt_of_not_redundant h1 h21 hv1 hv2 hn
  refine (lt_of_le_of_lt (csSup_le ?_ ?_) hc).ne h
  · obtain ⟨M, hP, hU, hC, hM⟩ := twoRows_attained h1.le L v (t := 0) (by omega)
    exact ⟨_, M, hP, hU, hC.mono h12, hM⟩
  · rintro r ⟨M, hP, hU, hC, rfl⟩
    exact hbound M hU hC id fun g => (Set.toFinite _).measurableSet

/-- If the hospital guarantee is not redundant, the supremum with both guarantees is strictly smaller. -/
theorem twoRowsSup_lt_iff {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v)
    (hv2 : v ≤ 2 * L) : twoRowsSup ε₁ ε₂ L v < twoUserMax ε₁ L v ↔ ¬ HospitalRedundant ε₁ L v := by
  rw [← twoRowsSup_eq_iff h1 h12 h21 hv1 hv2]
  refine ⟨fun h => h.ne, fun h => lt_of_le_of_ne (csSup_le ?_ fun r hr => twoRowsValues_le h1.le hr) h⟩
  obtain ⟨M, hP, hU, hC, hM⟩ := twoRows_attained h1.le L v (t := 0) (by omega)
  exact ⟨_, M, hP, hU, hC.mono h12, hM⟩

/-! ### The cases `L = 2` and `L = 3` -/

private lemma not_redundant_of_lt {ε : ℝ} {v : ℕ}
    (h : ∀ t ≤ L + 1, t ≠ (v + 1) / 2 → twoUserVal ε L v t < twoUserVal ε L v ((v + 1) / 2)) :
    ¬ HospitalRedundant ε L v := by
  rw [hospitalRedundant_iff_le]
  rintro ⟨t, ht, hne, h2⟩
  exact absurd h2 (not_le.2 (h t ht hne))

/-- Compute two values for given `L`, `v` and thresholds, and compare them with `E = 1 + y`, `y > 0`. -/
local macro "compare_vals" hy:ident : tactic =>
  `(tactic| (
    simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, $hy:ident]
    norm_num [Nat.choose]
    first
      | (rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]; ring_nf; positivity)
      | (rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]; ring_nf; positivity)))

/-- **Two hospitals.** For `ε > 0` and `1 ≤ v ≤ 4`, the hospital guarantee is redundant exactly for `v = 2` and `v = 3`. Compare `grid_tail2_attained`,
`grid_tail3_attained`, `gridTail1_lt` and `gridTail4_lt`. -/
theorem hospitalRedundant_two_iff {ε : ℝ} (hε : 0 < ε) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 4) :
    HospitalRedundant ε 2 v ↔ v = 2 ∨ v = 3 := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 < y := by have := Real.one_lt_exp_iff.2 hε; linarith
  interval_cases v
  · refine iff_of_false (not_redundant_of_lt fun t ht hne => ?_) (by norm_num)
    interval_cases t <;> first | exact absurd rfl hne | compare_vals hy
  · exact iff_of_true ((hospitalRedundant_iff_le _ _ _).2 ⟨2, by norm_num, by norm_num, by compare_vals hy⟩) (by norm_num)
  · exact iff_of_true ((hospitalRedundant_iff_le _ _ _).2 ⟨1, by norm_num, by norm_num, by compare_vals hy⟩) (by norm_num)
  · refine iff_of_false (not_redundant_of_lt fun t ht hne => ?_) (by norm_num)
    interval_cases t <;> first | exact absurd rfl hne | compare_vals hy

/-- For two hospitals the largest probabilities with the user guarantee alone are the values of `DPLean.Auditing.OverlappingUnits`
(at `b = a²` for `v = 1` and `v = 4`). -/
theorem twoUserMax_two_eq_gridTail {ε : ℝ} (hε : 0 ≤ ε) :
    twoUserMax ε 2 1 = gridTail1 (Real.exp ε) (Real.exp ε ^ 2) ∧ twoUserMax ε 2 2 = gridTail2 (Real.exp ε) ∧
      twoUserMax ε 2 3 = gridTail3 (Real.exp ε) ∧ twoUserMax ε 2 4 = gridTail4 (Real.exp ε) (Real.exp ε ^ 2) := by
  refine ⟨?_, twoUserMax_two_two hε, twoUserMax_two_three hε, ?_⟩
  · refine le_antisymm ?_ ?_
    · obtain ⟨M, hP, hU, hM⟩ := twoUserAudit_tail_max_attained hε 2 1
      rw [← hM, gridTail1_sq]
      exact userAudit_grid_tail1_le M hU id fun g => (Set.toFinite _).measurableSet
    · obtain ⟨M, hP, hU, hM⟩ := (userAudit_grid_attained hε).2.1
      rw [gridTail1_sq, ← hM]
      exact twoUserAudit_tail_le hε M hU id (fun g => (Set.toFinite _).measurableSet) 1
  · refine le_antisymm ?_ ?_
    · obtain ⟨M, hP, hU, hM⟩ := twoUserAudit_tail_max_attained hε 2 4
      rw [← hM, gridTail4_sq (Real.exp_pos ε)]
      exact userAudit_grid_tail4_le M hU id fun g => (Set.toFinite _).measurableSet
    · obtain ⟨M, hP, hU, hM⟩ := (userAudit_grid_attained hε).2.2
      rw [gridTail4_sq (Real.exp_pos ε), ← hM]
      exact twoUserAudit_tail_le hε M hU id (fun g => (Set.toFinite _).measurableSet) 4

/-- **Three hospitals.** For `ε > 0` and `1 ≤ v ≤ 6`, the hospital guarantee is redundant exactly for `v = 2`, for `v = 5`, and for
`v = 3` if `e^ε ≥ 14`. -/
theorem hospitalRedundant_three_iff {ε : ℝ} (hε : 0 < ε) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 6) :
    HospitalRedundant ε 3 v ↔ v = 2 ∨ v = 5 ∨ (v = 3 ∧ 14 ≤ Real.exp ε) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 < y := by have := Real.one_lt_exp_iff.2 hε; linarith
  interval_cases v
  · refine iff_of_false (not_redundant_of_lt fun t ht hne => ?_) (by norm_num)
    interval_cases t <;> first | exact absurd rfl hne | compare_vals hy
  · exact iff_of_true ((hospitalRedundant_iff_le _ _ _).2 ⟨2, by norm_num, by norm_num, by compare_vals hy⟩) (by norm_num)
  · -- the threshold `3` against the middle threshold `2`
    have key : twoUserVal ε 3 3 2 ≤ twoUserVal ε 3 3 3 ↔ 14 ≤ Real.exp ε := by
      simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, hy]
      norm_num [Nat.choose]
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
      have hp : 0 < (1 + y) * y := by positivity
      constructor
      · intro h
        by_contra h2
        nlinarith [mul_pos hp (sub_pos.2 (not_le.1 h2))]
      · intro h
        nlinarith [mul_nonneg hp.le (sub_nonneg.2 h)]
    constructor
    · intro h
      by_contra h2
      have h3 : ¬ 14 ≤ Real.exp ε := fun h4 => h2 (Or.inr (Or.inr ⟨rfl, h4⟩))
      refine not_redundant_of_lt (fun t ht hne => ?_) h
      interval_cases t
      · compare_vals hy
      · compare_vals hy
      · exact absurd rfl hne
      · exact not_le.1 fun h5 => h3 (key.1 h5)
      · compare_vals hy
    · intro h
      exact (hospitalRedundant_iff_le _ _ _).2 ⟨3, by norm_num, by norm_num, key.2 (by simpa using h)⟩
  · refine iff_of_false (not_redundant_of_lt fun t ht hne => ?_) (by norm_num)
    interval_cases t <;> first | exact absurd rfl hne | compare_vals hy
  · exact iff_of_true ((hospitalRedundant_iff_le _ _ _).2 ⟨2, by norm_num, by norm_num, by compare_vals hy⟩) (by norm_num)
  · refine iff_of_false (not_redundant_of_lt fun t ht hne => ?_) (by norm_num)
    interval_cases t <;> first | exact absurd rfl hne | compare_vals hy

/-- The table for `L = 3` and `e^ε = 3`: redundant for `v = 2, 5`, not redundant for `v = 1, 3, 4, 6`. -/
theorem hospitalRedundant_three_log_three {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ 6) :
    HospitalRedundant (Real.log 3) 3 v ↔ v = 2 ∨ v = 5 := by
  rw [hospitalRedundant_three_iff (Real.log_pos (by norm_num)) hv1 hv2, Real.exp_log (by norm_num)]
  norm_num

/-- The criterion for the 2 × 2 grid, for the supremum itself. -/
theorem twoRowsSup_two_eq_iff {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v)
    (hv2 : v ≤ 4) : twoRowsSup ε₁ ε₂ 2 v = twoUserMax ε₁ 2 v ↔ v = 2 ∨ v = 3 := by
  rw [twoRowsSup_eq_iff h1 h12 h21 hv1 hv2, hospitalRedundant_two_iff h1 hv1 hv2]

/-- The criterion for the 2 × 3 grid, for the supremum itself. -/
theorem twoRowsSup_three_eq_iff {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ < 2 * ε₁) {v : ℕ} (hv1 : 1 ≤ v)
    (hv2 : v ≤ 6) : twoRowsSup ε₁ ε₂ 3 v = twoUserMax ε₁ 3 v ↔ v = 2 ∨ v = 5 ∨ (v = 3 ∧ 14 ≤ Real.exp ε₁) := by
  rw [twoRowsSup_eq_iff h1 h12 h21 hv1 hv2, hospitalRedundant_three_iff h1 hv1 hv2]

end DPLean
