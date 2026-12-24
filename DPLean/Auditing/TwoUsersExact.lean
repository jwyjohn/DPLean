import DPLean.Auditing.UserLevel

/-!
# User-level auditing: the exact tail for two users

The setting is the one of `DPLean.Auditing.UserLevel`. There are two users. Each user has `k` canaries, each with a uniform
independent secret bit. The mechanism is `ε`-DP (pure DP) for the replacement of all bits of one user (`UserSecretDP`). The auditor
guesses all bits. This file computes the largest probability of at least `v` correct guesses in total. Write `E = e^ε`.

For a threshold `t`, `twoUserLevel v t i j` is a level in `{0, 1, 2}` for the numbers `i` and `j` of correct guesses of the two
users. The number `twoUserVal ε k v t` is the probability of `v ≤ i + j` when the pair `(i, j)` has a weight proportional to
`C(k, i) C(k, j) E ^ level`. The number `twoUserMax ε k v` is the largest of these values over `t = 0, …, k + 1`.

* `twoUserAudit_tail_le`: for each `ε`-DP mechanism the probability is at most `twoUserMax ε k v`.
* `twoUserAudit_tail_attained`: for each threshold `t`, one mechanism has exactly the probability `twoUserVal ε k v t`.
* `twoUserAudit_tail_max_attained`: one mechanism has the probability `twoUserMax ε k v`.
* `twoUserAudit_tail_isGreatest`: `twoUserMax ε k v` is the greatest value for mechanisms that output the guesses.
* `twoUserMax_two_two`, `twoUserMax_two_three`: closed forms for `k = 2` and `v = 2, 3`. For `e^ε = 3` they are `39/44` and
  `45/76` (`twoUserMax_two_two_log_three`, `twoUserMax_two_three_log_three`).

The proof of the upper bound. Fix one vector of guesses. The likelihood is a matrix `x a b`, where `a` and `b` are the patterns of
correct guesses of the two users. A success entry is at most `E` times the smaller one of its row minimum and its column minimum.
A failure entry is at least the larger one of the two minima. All these minima are in an interval `[m, E m]`. This upper estimate is an integral over
sets of rows and columns (the layer-cake formula). For the sets, the best choice of rows is `{t ≤ correct guesses}`, and the same
is true for columns. An exchange argument then gives the same threshold for the two users.

Limits: pure DP, two users, uniform bits.

Earlier work: Steinke, Nasr, Jagielski (arXiv 2305.08846) for the record level; Xu and Zhao (arXiv 2511.10226) for the
extreme points of the feasible posteriors of pure DP (with a uniform prior: of the normalised likelihood vectors); the case k = 2, e^ε = 3, v = 2 is `DPLean.Auditing.UserLevelExample`.
-/

open MeasureTheory Finset

namespace DPLean

/-- The level of the pair `(i, j)` of numbers of correct guesses, for the threshold `t`. If both numbers are below `t`, the level
is `1` for `v ≤ i + j` and `0` otherwise. If exactly one number is at least `t`, the level is `1`. If both numbers are at least
`t`, the level is `2` for `v ≤ i + j` and `1` otherwise. -/
def twoUserLevel (v t i j : ℕ) : ℕ :=
  if i < t ∧ j < t then (if v ≤ i + j then 1 else 0)
  else if t ≤ i ∧ t ≤ j then 1 + (if v ≤ i + j then 1 else 0)
  else 1

/-- The probability of `v ≤ i + j` for the weights `C(k, i) C(k, j) (e^ε) ^ level`. -/
noncomputable def twoUserVal (ε : ℝ) (k v t : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
      if v ≤ i + j then (k.choose i : ℝ) * k.choose j * Real.exp ε ^ twoUserLevel v t i j else 0) /
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), (k.choose i : ℝ) * k.choose j * Real.exp ε ^ twoUserLevel v t i j

/-- The largest value of `twoUserVal` over the thresholds `t = 0, …, k + 1`. -/
noncomputable def twoUserMax (ε : ℝ) (k v : ℕ) : ℝ :=
  (range (k + 2)).sup' nonempty_range_add_one (twoUserVal ε k v)

theorem twoUserVal_le_twoUserMax (ε : ℝ) (k v : ℕ) {t : ℕ} (ht : t ≤ k + 1) :
    twoUserVal ε k v t ≤ twoUserMax ε k v :=
  le_sup' (twoUserVal ε k v) (mem_range.2 (by omega))

/-! ### A sum of weighted minima and maxima -/

section Form

variable {α : Type*} [Fintype α]

/-- Success entries have the weight `P` and the smaller value, failure entries the weight `-l` and the larger value. -/
private noncomputable def minMaxForm (c : α → ℕ) (v : ℕ) (P l : ℝ) (f g : α → ℝ) : ℝ :=
  ∑ a, ∑ b, if v ≤ c a + c b then P * min (f a) (g b) else -(l * max (f a) (g b))

private lemma minMaxForm_comm (c : α → ℕ) (v : ℕ) (P l : ℝ) (f g : α → ℝ) :
    minMaxForm c v P l f g = minMaxForm c v P l g f := by
  unfold minMaxForm
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [add_comm (c b), min_comm, max_comm]

private lemma minMaxForm_add_const (c : α → ℕ) (v : ℕ) (P l m : ℝ) (f g : α → ℝ) :
    minMaxForm c v P l (fun a => m + f a) (fun b => m + g b) =
      m * (∑ a, ∑ b, if v ≤ c a + c b then P else -l) + minMaxForm c v P l f g := by
  unfold minMaxForm
  simp only [mul_sum, ← sum_add_distrib, min_add_add_left, max_add_add_left]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

private lemma integral_lt_ite {r d : ℝ} (h0 : 0 ≤ r) (hd : r ≤ d) :
    ∫ z in (0 : ℝ)..d, (if z < r then (1 : ℝ) else 0) = r := by
  have e : (fun z : ℝ => if z < r then (1 : ℝ) else 0) = (Set.Iio r).indicator fun _ => 1 := by
    funext z
    simp [Set.indicator_apply]
  have hs : Set.Ioc 0 d ∩ Set.Iio r = Set.Ioo 0 r := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hd⟩, h.2⟩⟩
  rw [intervalIntegral.integral_of_le (h0.trans hd), e, setIntegral_indicator measurableSet_Iio, hs]
  simp [h0]

private lemma intervalIntegrable_lt_ite (r d : ℝ) :
    IntervalIntegrable (fun z : ℝ => if z < r then (1 : ℝ) else 0) volume 0 d := by
  refine Antitone.intervalIntegrable fun x y hxy => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hxy.trans_lt h1) h2
  · norm_num
  · exact le_rfl

/-- **Layer cake.** A bound for all pairs of sets gives a bound for all functions with values in `[0, d]`. -/
private lemma minMaxForm_le_of_sets {c : α → ℕ} {v : ℕ} {P l K d : ℝ} (hd : 0 ≤ d)
    (hK : ∀ S T : α → Prop, ∀ [DecidablePred S] [DecidablePred T],
      minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤ K)
    {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ d) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ d) :
    minMaxForm c v P l f g ≤ d * K := by
  classical
  let κ : α → α → ℝ := fun a b => if v ≤ c a + c b then P else -l
  let r : α → α → ℝ := fun a b => if v ≤ c a + c b then min (f a) (g b) else max (f a) (g b)
  have hr : ∀ a b, 0 ≤ r a b ∧ r a b ≤ d := by
    intro a b
    simp only [r]
    split_ifs
    · exact ⟨le_min (hf a).1 (hg b).1, (min_le_left _ _).trans (hf a).2⟩
    · exact ⟨(hf a).1.trans (le_max_left _ _), max_le (hf a).2 (hg b).2⟩
  have e1 : minMaxForm c v P l f g = ∑ a, ∑ b, κ a b * r a b := by
    unfold minMaxForm
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [κ, r]
    split_ifs <;> ring
  have e2 : ∀ z : ℝ, ∑ a, ∑ b, κ a b * (if z < r a b then (1 : ℝ) else 0) =
      minMaxForm c v P l (fun a => if z < f a then 1 else 0) (fun b => if z < g b then 1 else 0) := by
    intro z
    unfold minMaxForm
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [κ, r]
    by_cases h : v ≤ c a + c b <;> by_cases h1 : z < f a <;> by_cases h2 : z < g b <;>
      simp [h, h1, h2]
  have hi : ∀ a b, IntervalIntegrable (fun z : ℝ => κ a b * (if z < r a b then (1 : ℝ) else 0)) volume 0 d :=
    fun a b => (intervalIntegrable_lt_ite _ _).const_mul _
  have hi' : ∀ a, IntervalIntegrable (fun z : ℝ => ∑ b, κ a b * (if z < r a b then (1 : ℝ) else 0)) volume 0 d :=
    fun a => by
      have h := IntervalIntegrable.sum univ fun b (_ : b ∈ univ) => hi a b
      rwa [sum_fn] at h
  have hi'' : IntervalIntegrable (fun z : ℝ => ∑ a, ∑ b, κ a b * (if z < r a b then (1 : ℝ) else 0)) volume 0 d := by
    have h := IntervalIntegrable.sum univ fun a (_ : a ∈ univ) => hi' a
    rwa [sum_fn] at h
  have e3 : ∑ a, ∑ b, κ a b * r a b =
      ∫ z in (0 : ℝ)..d, ∑ a, ∑ b, κ a b * (if z < r a b then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun a _ => hi' a]
    refine sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finsetSum fun b _ => hi a b]
    refine sum_congr rfl fun b _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_lt_ite (hr a b).1 (hr a b).2]
  rw [e1, e3]
  refine (intervalIntegral.integral_mono_on hd hi'' intervalIntegrable_const fun z _ => ?_).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  rw [e2 z]
  exact hK _ _

/-- For a fixed set of columns, the best set of rows is given by a threshold. -/
private lemma exists_row_threshold {c : α → ℕ} {k : ℕ} (hc : ∀ a, c a ≤ k) (v : ℕ) {P l : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l)
    (T : α → Prop) [DecidablePred T] : ∃ t ≤ k + 1, ∀ S : α → Prop, ∀ [DecidablePred S],
      minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤
        minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if T b then 1 else 0) := by
  classical
  -- the gain from one more row with `n` correct guesses
  let β : ℕ → ℝ := fun n => ∑ b, if v ≤ n + c b then P * (if T b then 1 else 0) else -(l * (if T b then 0 else 1))
  have hβ : Monotone β := by
    intro n n' hn
    refine sum_le_sum fun b _ => ?_
    by_cases h1 : v ≤ n + c b
    · have h2 : v ≤ n' + c b := by omega
      simp [h1, h2]
    · by_cases h2 : v ≤ n' + c b <;> by_cases h3 : T b <;> simp [h1, h2, h3, hP, hl]
  have hrow : ∀ a, (∑ b, if v ≤ c a + c b then P * min (1 : ℝ) (if T b then 1 else 0)
        else -(l * max (1 : ℝ) (if T b then 1 else 0))) =
      (∑ b, if v ≤ c a + c b then P * min (0 : ℝ) (if T b then 1 else 0)
        else -(l * max (0 : ℝ) (if T b then 1 else 0))) + β (c a) := by
    intro a
    simp only [β, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : v ≤ c a + c b <;> by_cases h3 : T b <;> simp [h1, h3]
  have hex : ∃ t, k + 1 ≤ t ∨ 0 ≤ β t := ⟨k + 1, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun S _ => ?_⟩
  unfold minMaxForm
  refine sum_le_sum fun a _ => ?_
  have ha := hc a
  have hr := hrow a
  by_cases hS : S a <;> by_cases ht : Nat.find hex ≤ c a
  · simp only [hS, ht, ite_true]; exact le_rfl
  · have h1 := Nat.find_min hex (not_le.1 ht)
    push Not at h1
    simp only [hS, ht, ite_true, ite_false]
    linarith [h1.2]
  · have h1 : 0 ≤ β (c a) := by
      rcases Nat.find_spec hex with h | h
      · omega
      · exact h.trans (hβ ht)
    simp only [hS, ht, ite_true, ite_false]
    linarith
  · simp only [hS, ht, ite_false]; exact le_rfl

/-- The exchange step: two different thresholds are not better than one common threshold. -/
private lemma minMaxForm_exchange (c : α → ℕ) (v : ℕ) {P l : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l) (t t' : ℕ) :
    2 * minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if t' ≤ c b then 1 else 0) ≤
      minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if t ≤ c b then 1 else 0) +
      minMaxForm c v P l (fun a => if t' ≤ c a then 1 else 0) (fun b => if t' ≤ c b then 1 else 0) := by
  rw [two_mul]
  nth_rewrite 2 [minMaxForm_comm]
  unfold minMaxForm
  simp only [← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases h : v ≤ c a + c b <;> by_cases h1 : t ≤ c a <;> by_cases h2 : t ≤ c b <;> by_cases h3 : t' ≤ c a <;>
    by_cases h4 : t' ≤ c b <;> first | omega | simp [h, h1, h2, h3, h4, hP, hl]

/-- A bound for the common thresholds gives a bound for all pairs of sets. -/
private lemma minMaxForm_sets_le {c : α → ℕ} {k : ℕ} (hc : ∀ a, c a ≤ k) (v : ℕ) {P l K : ℝ} (hP : 0 ≤ P) (hl : 0 ≤ l)
    (hK : ∀ t ≤ k + 1,
      minMaxForm c v P l (fun a => if t ≤ c a then 1 else 0) (fun b => if t ≤ c b then 1 else 0) ≤ K)
    (S T : α → Prop) [DecidablePred S] [DecidablePred T] :
    minMaxForm c v P l (fun a => if S a then 1 else 0) (fun b => if T b then 1 else 0) ≤ K := by
  obtain ⟨t, ht, h1⟩ := exists_row_threshold hc v hP hl T
  obtain ⟨t', ht', h2⟩ := exists_row_threshold hc v hP hl fun a => t ≤ c a
  have h3 := h1 S
  have h4 := h2 T
  rw [minMaxForm_comm, minMaxForm_comm c v P l (fun a => if t' ≤ c a then 1 else 0)] at h4
  have h5 := minMaxForm_exchange c v hP hl t t'
  linarith [hK t ht, hK t' ht']

/-- The threshold weights `E ^ level` in terms of the form. -/
private lemma sum_level_eq (c : α → ℕ) (v : ℕ) (E l : ℝ) (t : ℕ) :
    ∑ a, ∑ b, E ^ twoUserLevel v t (c a) (c b) * ((if v ≤ c a + c b then 1 else 0) - l) =
      (∑ a, ∑ b, if v ≤ c a + c b then (1 - l) * E else -l) + (E - 1) *
        minMaxForm c v ((1 - l) * E) l (fun a => if t ≤ c a then 1 else 0) (fun b => if t ≤ c b then 1 else 0) := by
  unfold minMaxForm
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold twoUserLevel
  by_cases h : v ≤ c a + c b <;> by_cases h1 : t ≤ c a <;> by_cases h2 : t ≤ c b <;>
    simp [h, h1, h2, not_lt.2, not_le.1] <;> ring

/-- **The linear inequality** for one vector of guesses. -/
private lemma tail_linear [Nonempty α] {c : α → ℕ} {k : ℕ} (hc : ∀ a, c a ≤ k) (v : ℕ) {E l : ℝ} (hE : 1 ≤ E)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hlev : ∀ t ≤ k + 1,
      ∑ a, ∑ b, E ^ twoUserLevel v t (c a) (c b) * ((if v ≤ c a + c b then 1 else 0) - l) ≤ 0)
    {x : α → α → ℝ} (hx : ∀ a b, 0 ≤ x a b) (h0 : ∀ a a' b, x a b ≤ E * x a' b) (h1 : ∀ a b b', x a b ≤ E * x a b') :
    ∑ a, ∑ b, x a b * ((if v ≤ c a + c b then 1 else 0) - l) ≤ 0 := by
  classical
  have hP : 0 ≤ (1 - l) * E := mul_nonneg (by linarith) (by linarith)
  -- row minima, column minima and the global minimum
  choose p hp using fun a => Finite.exists_min (x a)
  choose q hq using fun b => Finite.exists_min fun a => x a b
  obtain ⟨⟨a₀, b₀⟩, hm⟩ := Finite.exists_min fun z : α × α => x z.1 z.2
  have hm : ∀ a b, x a₀ b₀ ≤ x a b := fun a b => hm (a, b)
  set m := x a₀ b₀ with hmdef
  have hm0 : 0 ≤ m := hx _ _
  let R : α → ℝ := fun a => x a (p a) - m
  let C : α → ℝ := fun b => x (q b) b - m
  have s1 : ∑ a, ∑ b, x a b * ((if v ≤ c a + c b then 1 else 0) - l) ≤
      minMaxForm c v ((1 - l) * E) l (fun a => m + R a) (fun b => m + C b) := by
    unfold minMaxForm
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    simp only [R, C, add_sub_cancel]
    split_ifs
    · have h2 : x a b ≤ E * min (x a (p a)) (x (q b) b) := by
        rcases min_cases (x a (p a)) (x (q b) b) with h | h
        · rw [h.1]; exact h1 _ _ _
        · rw [h.1]; exact h0 _ _ _
      nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hl1)]
    · have h2 : max (x a (p a)) (x (q b) b) ≤ x a b := max_le (hp a b) (hq b a)
      nlinarith [mul_le_mul_of_nonneg_left h2 hl0]
  have hR : ∀ a, 0 ≤ R a ∧ R a ≤ (E - 1) * m := fun a =>
    ⟨sub_nonneg.2 (hm _ _), by have := (hp a b₀).trans (h0 a a₀ b₀); simp only [R]; linarith⟩
  have hC : ∀ b, 0 ≤ C b ∧ C b ≤ (E - 1) * m := fun b =>
    ⟨sub_nonneg.2 (hm _ _), by have := (hq b a₀).trans (h1 a₀ b b₀); simp only [C]; linarith⟩
  refine s1.trans ?_
  rw [minMaxForm_add_const]
  set F := ∑ a, ∑ b, if v ≤ c a + c b then (1 - l) * E else -l with hF
  simp only [sum_level_eq, ← hF] at hlev
  rcases hE.eq_or_lt with hE1 | hE1
  · -- `E = 1`: the likelihood is constant
    have hR0 : R = fun _ => 0 := funext fun a => le_antisymm (by simpa [← hE1] using (hR a).2) (hR a).1
    have hC0 : C = fun _ => 0 := funext fun a => le_antisymm (by simpa [← hE1] using (hC a).2) (hC a).1
    have h2 := hlev 0 (Nat.zero_le _)
    rw [← hE1, sub_self, zero_mul, add_zero] at h2
    have h3 : minMaxForm c v ((1 - l) * E) l R C = 0 := by simp [minMaxForm, hR0, hC0]
    rw [h3, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hm0 h2
  · have hE2 : 0 < E - 1 := by linarith
    have h2 : minMaxForm c v ((1 - l) * E) l R C ≤ (E - 1) * m * (-F / (E - 1)) := by
      refine minMaxForm_le_of_sets (mul_nonneg hE2.le hm0) (fun S T _ _ => ?_) hR hC
      refine minMaxForm_sets_le hc v hP hl0 (fun t ht => ?_) S T
      rw [le_div_iff₀ hE2]
      linarith [hlev t ht]
    have h3 : (E - 1) * m * (-F / (E - 1)) = -(m * F) := by field_simp
    linarith

end Form

/-! ### Patterns of correct guesses -/

variable {k : ℕ}

/-- The number of correct guesses in a pattern. -/
private def numTrue (a : Fin k → Bool) : ℕ := #(univ.filter fun i => a i = true)

private lemma numTrue_le (a : Fin k → Bool) : numTrue a ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)

/-- The secrets for which the guesses `g` have the patterns `a` and `b` of correct guesses. -/
private def secPat (g : Fin 2 → Fin k → Bool) (a b : Fin k → Bool) : Fin 2 → Fin k → Bool :=
  ![fun i => g 0 i == a i, fun i => g 1 i == b i]

private lemma secPat_update_zero (g : Fin 2 → Fin k → Bool) (a b a' : Fin k → Bool) :
    Function.update (secPat g a b) 0 (fun i => g 0 i == a' i) = secPat g a' b := by
  funext u i
  fin_cases u <;> simp [secPat]

private lemma secPat_update_one (g : Fin 2 → Fin k → Bool) (a b b' : Fin k → Bool) :
    Function.update (secPat g a b) 1 (fun i => g 1 i == b' i) = secPat g a b' := by
  funext u i
  fin_cases u <;> simp [secPat]

private lemma eq_beq_iff (x y : Bool) : x = (x == y) ↔ y = true := by revert x y; decide

private lemma userCorrect_secPat_zero (g : Fin 2 → Fin k → Bool) (a b : Fin k → Bool) :
    userCorrect (secPat g a b) g 0 = numTrue a := by
  simp [userCorrect, numTrue, secPat, eq_beq_iff]

private lemma userCorrect_secPat_one (g : Fin 2 → Fin k → Bool) (a b : Fin k → Bool) :
    userCorrect (secPat g a b) g 1 = numTrue b := by
  simp [userCorrect, numTrue, secPat, eq_beq_iff]

private lemma userCorrect_symm (s g : Fin 2 → Fin k → Bool) (u : Fin 2) : userCorrect s g u = userCorrect g s u := by
  simp only [userCorrect, eq_comm]

/-- A sum over the secrets is a sum over the two patterns. -/
private lemma sum_secPat (g : Fin 2 → Fin k → Bool) (f : (Fin 2 → Fin k → Bool) → ℝ) :
    ∑ s, f s = ∑ a, ∑ b, f (secPat g a b) := by
  let e : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin 2 → Fin k → Bool) :=
    { toFun := fun p => secPat g p.1 p.2
      invFun := fun s => (fun i => g 0 i == s 0 i, fun i => g 1 i == s 1 i)
      left_inv := fun p => by simp [secPat]
      right_inv := fun s => by
        funext u i
        fin_cases u <;> simp [secPat] }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

/-- The number of patterns with `j` correct guesses is a binomial coefficient. -/
private lemma sum_numTrue (F : ℕ → ℝ) :
    ∑ a : Fin k → Bool, F (numTrue a) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * F j := by
  have hinj : Function.Injective fun a : Fin k → Bool => univ.filter fun i : Fin k => a i = true := by
    intro a b hab
    funext i
    have h1 := Finset.ext_iff.1 hab i
    simp only [mem_filter, mem_univ, true_and] at h1
    exact Bool.eq_iff_iff.2 h1
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  have h1 := hbij.sum_comp fun S : Finset (Fin k) => F #S
  have h2 := sum_powerset_apply_card F (x := (univ : Finset (Fin k)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  unfold numTrue
  rw [h1, h2]
  exact sum_congr rfl fun j _ => nsmul_eq_mul _ _

private lemma sum_numTrue_two (F : ℕ → ℕ → ℝ) :
    ∑ a : Fin k → Bool, ∑ b : Fin k → Bool, F (numTrue a) (numTrue b) =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), (k.choose i : ℝ) * k.choose j * F i j := by
  have h : ∀ a : Fin k → Bool, ∑ b : Fin k → Bool, F (numTrue a) (numTrue b) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * F (numTrue a) j := fun a => sum_numTrue fun j => F (numTrue a) j
  simp only [h]
  rw [sum_numTrue fun i => ∑ j ∈ range (k + 1), (k.choose j : ℝ) * F i j]
  simp only [mul_sum, mul_assoc]

/-! ### The value for one threshold -/

/-- The sum of the weights of all patterns. -/
private noncomputable def levelZ (ε : ℝ) (k v t : ℕ) : ℝ :=
  ∑ a : Fin k → Bool, ∑ b : Fin k → Bool, Real.exp ε ^ twoUserLevel v t (numTrue a) (numTrue b)

private lemma levelZ_pos (ε : ℝ) (k v t : ℕ) : 0 < levelZ ε k v t :=
  sum_pos (fun _ _ => sum_pos (fun _ _ => by positivity) univ_nonempty) univ_nonempty

private lemma twoUserVal_eq (ε : ℝ) (k v t : ℕ) :
    twoUserVal ε k v t = (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
      Real.exp ε ^ twoUserLevel v t (numTrue a) (numTrue b) * (if v ≤ numTrue a + numTrue b then 1 else 0)) /
        levelZ ε k v t := by
  rw [twoUserVal, levelZ, sum_numTrue_two fun i j => Real.exp ε ^ twoUserLevel v t i j,
    sum_numTrue_two fun i j => Real.exp ε ^ twoUserLevel v t i j * (if v ≤ i + j then 1 else 0)]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma twoUserVal_nonneg (ε : ℝ) (k v t : ℕ) : 0 ≤ twoUserVal ε k v t := by
  rw [twoUserVal_eq]
  refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) (levelZ_pos ε k v t).le
  split_ifs <;> positivity

private lemma twoUserVal_le_one (ε : ℝ) (k v t : ℕ) : twoUserVal ε k v t ≤ 1 := by
  rw [twoUserVal_eq, div_le_one (levelZ_pos ε k v t)]
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
  refine mul_le_of_le_one_right (by positivity) ?_
  split_ifs <;> norm_num

/-- **The upper bound.** Two users, `k` canaries for each user: the probability of at least `v` correct guesses in total is at most
`twoUserMax ε k v`. -/
theorem twoUserAudit_tail_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (v : ℕ) :
    auditMean M G (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) ≤ twoUserMax ε k v := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  set l := twoUserMax ε k v with hl
  have hl0 : 0 ≤ l := (twoUserVal_nonneg ε k v 0).trans (twoUserVal_le_twoUserMax ε k v (Nat.zero_le _))
  have hl1 : l ≤ 1 := sup'_le _ _ fun t _ => twoUserVal_le_one ε k v t
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin 2 → Fin k → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_secPat g, sum_secPat g]
  simp only [Fin.sum_univ_two, userCorrect_secPat_zero, userCorrect_secPat_one]
  have key := tail_linear (c := numTrue (k := k)) numTrue_le v (Real.one_le_exp hε) hl0 hl1
    (fun t ht => by
      have h1 := twoUserVal_le_twoUserMax ε k v ht
      rw [← hl, twoUserVal_eq, div_le_iff₀ (levelZ_pos ε k v t), levelZ] at h1
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      linarith)
    (x := fun a b => (M (secPat g a b)).real (G ⁻¹' {g})) (fun _ _ => measureReal_nonneg)
    (fun a a' b => by
      have := hM (secPat g a b) 0 (fun i => g 0 i == a' i) _ (hG g)
      rwa [secPat_update_zero] at this)
    (fun a b b' => by
      have := hM (secPat g a b) 1 (fun i => g 1 i == b' i) _ (hG g)
      rwa [secPat_update_one] at this)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at key
  linarith

/-! ### Attainment -/

private lemma twoUserLevel_comm (v t i j : ℕ) : twoUserLevel v t i j = twoUserLevel v t j i := by
  simp only [twoUserLevel, add_comm i j, and_comm]

private lemma twoUserLevel_le (v t i i' j : ℕ) : twoUserLevel v t i j ≤ twoUserLevel v t i' j + 1 := by
  unfold twoUserLevel
  split_ifs <;> omega

/-- A finite sum of point masses. -/
private lemma real_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- **Each value is attained.** For each threshold `t` there is a mechanism with the probability `twoUserVal ε k v t`. The outputs
are the guesses. The theorem needs no bound on `t`. -/
theorem twoUserAudit_tail_attained {ε : ℝ} (hε : 0 ≤ ε) (k v t : ℕ) :
    ∃ M : (Fin 2 → Fin k → Bool) → Measure (Fin 2 → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧
      auditMean M id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = twoUserVal ε k v t := by
  classical
  have : DiscreteMeasurableSpace (Fin 2 → Fin k → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hZ := levelZ_pos ε k v t
  let w : (Fin 2 → Fin k → Bool) → (Fin 2 → Fin k → Bool) → ℝ := fun s g =>
    Real.exp ε ^ twoUserLevel v t (userCorrect s g 0) (userCorrect s g 1) / levelZ ε k v t
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => by positivity
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    simp only [w, userCorrect_symm s]
    rw [sum_secPat s]
    simp only [userCorrect_secPat_zero, userCorrect_secPat_one, ← sum_div]
    exact div_self hZ.ne'
  have hlev : ∀ i i' j, Real.exp ε ^ twoUserLevel v t i j / levelZ ε k v t ≤
      Real.exp ε * (Real.exp ε ^ twoUserLevel v t i' j / levelZ ε k v t) := by
    intro i i' j
    rw [← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hE (twoUserLevel_le v t i i' j)) hZ.le
  have hdp : ∀ s u a g, w s g ≤ Real.exp ε * w (Function.update s u a) g := by
    intro s u a g
    have hne : ∀ v, v ≠ u → userCorrect (Function.update s u a) g v = userCorrect s g v := fun v hv => by
      simp [userCorrect, Function.update_of_ne hv]
    simp only [w]
    fin_cases u
    · rw [hne 1 (by decide)]
      exact hlev _ _ _
    · rw [hne 0 (by decide), twoUserLevel_comm, twoUserLevel_comm v t (userCorrect s g 0)]
      exact hlev _ _ _
  let M : (Fin 2 → Fin k → Bool) → Measure (Fin 2 → Fin k → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_dirac (h0w s) S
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
  · -- the probability is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * (if v ≤ ∑ u, userCorrect s g u then 1 else 0) =
        twoUserVal ε k v t := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, w, userCorrect_symm s, Fin.sum_univ_two]
      rw [sum_secPat s, twoUserVal_eq]
      simp only [userCorrect_secPat_zero, userCorrect_secPat_one, div_mul_eq_mul_div, ← sum_div]
    have hN : (Fintype.card (Fin 2 → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **The bound is attained.** One mechanism has the probability `twoUserMax ε k v`. -/
theorem twoUserAudit_tail_max_attained {ε : ℝ} (hε : 0 ≤ ε) (k v : ℕ) :
    ∃ M : (Fin 2 → Fin k → Bool) → Measure (Fin 2 → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧
      auditMean M id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = twoUserMax ε k v := by
  obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k + 1)) (twoUserVal ε k v)
  rw [twoUserMax, ht]
  exact twoUserAudit_tail_attained hε k v t

/-- `twoUserMax ε k v` is the greatest probability for the mechanisms that output the guesses. By `twoUserAudit_tail_le`, a
mechanism with a different output space and a measurable guess does not have a larger probability. -/
theorem twoUserAudit_tail_isGreatest {ε : ℝ} (hε : 0 ≤ ε) (k v : ℕ) :
    IsGreatest {r : ℝ | ∃ M : (Fin 2 → Fin k → Bool) → Measure (Fin 2 → Fin k → Bool),
      (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => if v ≤ ∑ u, userCorrect s g u then 1 else 0) = r} (twoUserMax ε k v) := by
  refine ⟨twoUserAudit_tail_max_attained hε k v, ?_⟩
  rintro r ⟨M, hP, hM, rfl⟩
  exact twoUserAudit_tail_le hε M hM id (fun g => (Set.toFinite _).measurableSet) v

/-! ### Two canaries for each user -/

/-- Two canaries for each user, at least two correct guesses. -/
theorem twoUserMax_two_two {ε : ℝ} (hε : 0 ≤ ε) :
    twoUserMax ε 2 2 = (Real.exp ε ^ 2 + 10 * Real.exp ε) / (Real.exp ε ^ 2 + 10 * Real.exp ε + 5) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 ≤ y := by have := Real.one_le_exp hε; linarith
  have e : twoUserVal ε 2 2 2 =
      (Real.exp ε ^ 2 + 10 * Real.exp ε) / (Real.exp ε ^ 2 + 10 * Real.exp ε + 5) := by
    simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, hy]
    norm_num [Nat.choose]
    congr 1 <;> ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax ε 2 2 (by norm_num))
  have ht : t < 4 := mem_range.1 ht
  rw [hy]
  interval_cases t <;> simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, hy] <;>
    norm_num [Nat.choose] <;> rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg] <;>
    ring_nf <;> positivity

/-- Two canaries for each user, at least three correct guesses. -/
theorem twoUserMax_two_three {ε : ℝ} (hε : 0 ≤ ε) :
    twoUserMax ε 2 3 = 5 * Real.exp ε ^ 2 / (5 * Real.exp ε ^ 2 + 10 * Real.exp ε + 1) := by
  obtain ⟨y, hy⟩ : ∃ y, Real.exp ε = 1 + y := ⟨Real.exp ε - 1, by ring⟩
  have hy0 : 0 ≤ y := by have := Real.one_le_exp hε; linarith
  have e : twoUserVal ε 2 3 1 =
      5 * Real.exp ε ^ 2 / (5 * Real.exp ε ^ 2 + 10 * Real.exp ε + 1) := by
    simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, hy]
    norm_num [Nat.choose]
    congr 1 <;> ring
  refine le_antisymm (sup'_le _ _ fun t ht => ?_) (e ▸ twoUserVal_le_twoUserMax ε 2 3 (by norm_num))
  have ht : t < 4 := mem_range.1 ht
  rw [hy]
  interval_cases t <;> simp only [twoUserVal, twoUserLevel, sum_range_succ, sum_range_zero, hy] <;>
    norm_num [Nat.choose] <;> rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg] <;>
    ring_nf <;> positivity

/-- The value of `DPLean.Auditing.UserLevelExample`. -/
theorem twoUserMax_two_two_log_three : twoUserMax (Real.log 3) 2 2 = 39 / 44 := by
  rw [twoUserMax_two_two (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  norm_num

theorem twoUserMax_two_three_log_three : twoUserMax (Real.log 3) 2 3 = 45 / 76 := by
  rw [twoUserMax_two_three (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  norm_num

end DPLean
