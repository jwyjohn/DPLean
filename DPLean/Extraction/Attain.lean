import DPLean.Extraction.Basic

/-!
# Extraction of a secret: the upper bound is attained

For each feasible allocation `a` and each list budget `m ≥ 1` there is one mechanism for which, for each secret `z` and each number
`k` of copies at the same time, the list contains `z` with the probability `g^[k] (a z)` when the data are `k` records with the
secret `z` (`exists_mechanism`). With the upper bound `ext_le` this gives the equality of the upper bounds of the extraction risk and
of the allocation problem, for each prior, each list budget `m ≥ 1` and each number of copies (`upperBounds_ext_eq`).
`exists_isGreatest_ext` (file `DPLean.Extraction.Maximum`) shows that the maximum is attained. The best allocation can depend on
`k`. For `m = 0` the risk is `0` and the formula is false if `k ≥ 1` and `g 0 > 0`. The source (arXiv 2608.27782, Section 9) lists the extremal
value for a prior that is not uniform as an open problem.
-/

open Finset

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### Mixtures and point masses -/

private lemma hit_mix (P P' : Finset Z → ℝ) (u v : ℝ) (z : Z) :
    hit (fun S => u * P S + v * P' S) z = u * hit P z + v * hit P' z := by
  simp only [hit, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

private lemma isLaw_mix {Ω : Type*} [Fintype Ω] {P P' : Ω → ℝ} (hP : IsLaw P) (hP' : IsLaw P')
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    IsLaw (fun S => u * P S + v * P' S) := by
  refine ⟨fun S => add_nonneg (mul_nonneg hu (hP.1 S)) (mul_nonneg hv (hP'.1 S)), ?_⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hP.2, hP'.2, mul_one, mul_one, huv]

omit [Fintype Z] [DecidableEq Z] in
private lemma budget_mix {m : ℕ} {P P' : Finset Z → ℝ} (hP : Budget m P) (hP' : Budget m P')
    {u v : ℝ} : Budget m (fun S => u * P S + v * P' S) := by
  intro S hS
  by_cases h : P S = 0
  · by_cases h' : P' S = 0
    · simp [h, h'] at hS
    · exact hP' S h'
  · exact hP S h

/-- The point mass at the list `S₀`. -/
private noncomputable def point (S₀ : Finset Z) (S : Finset Z) : ℝ := if S = S₀ then 1 else 0

private lemma isLaw_point (S₀ : Finset Z) : IsLaw (point S₀) :=
  ⟨fun S => by unfold point; split_ifs <;> norm_num, by simp [point]⟩

omit [Fintype Z] in
private lemma budget_point {m : ℕ} {S₀ : Finset Z} (h : S₀.card ≤ m) : Budget m (point S₀) := by
  intro S hS
  by_cases e : S = S₀
  · exact e ▸ h
  · simp [point, e] at hS

private lemma hit_point (S₀ : Finset Z) (z : Z) : hit (point S₀) z = if z ∈ S₀ then 1 else 0 := by
  unfold hit point
  rw [sum_eq_single S₀]
  · simp
  · intro S _ hS; simp [hS]
  · simp

/-- Raise the fractional coordinate `z₁` and lower the fractional coordinate `z₂` by the same amount until one of the two is `0`
or `1`. -/
private lemma exists_shift {m : ℕ} {a : Z → ℝ} (ha : Feasible m a) {z₁ z₂ : Z} (hne : z₁ ≠ z₂)
    (h1 : 0 < a z₁ ∧ a z₁ < 1) (h2 : 0 < a z₂ ∧ a z₂ < 1) :
    ∃ t : ℝ, 0 < t ∧
      Feasible m (fun z => a z + t * (if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0)) ∧
      (univ.filter fun z =>
        0 < a z + t * (if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0) ∧
        a z + t * (if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0) < 1).card <
      (univ.filter fun z => 0 < a z ∧ a z < 1).card := by
  have ht : 0 < min (1 - a z₁) (a z₂) := lt_min (by linarith) h2.1
  have ht1 := min_le_left (1 - a z₁) (a z₂)
  have ht2 := min_le_right (1 - a z₁) (a z₂)
  have ht3 := min_choice (1 - a z₁) (a z₂)
  generalize min (1 - a z₁) (a z₂) = t at *
  refine ⟨t, ht, ⟨fun z => ?_, ?_⟩, card_lt_card ?_⟩
  · have := ha.1 z
    by_cases e1 : z = z₁
    · subst e1; simp only [ite_true]; constructor <;> linarith
    · by_cases e2 : z = z₂
      · subst e2; simp only [e1, ite_true, ite_false]; constructor <;> linarith
      · simpa [e1, e2] using this
  · have h0 : ∑ z, (if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0) = 0 := by
      have : ∀ z, (if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0)
          = (if z = z₁ then 1 else 0) - (if z = z₂ then 1 else 0) := by
        intro z
        by_cases e1 : z = z₁
        · subst e1; simp [hne]
        · by_cases e2 : z = z₂
          · subst e2; simp [hne.symm]
          · simp [e1, e2]
      simp [this]
    rw [sum_add_distrib, ← mul_sum, h0]
    simpa using ha.2
  · rw [ssubset_iff_of_subset]
    · rcases ht3 with e | e
      · exact ⟨z₁, by simp [h1], by simp [e]⟩
      · exact ⟨z₂, by simp [h2], by simp [hne.symm, e]⟩
    · intro z
      simp only [mem_filter, mem_univ, true_and]
      by_cases e1 : z = z₁
      · subst e1; intro _; exact h1
      · by_cases e2 : z = z₂
        · subst e2; intro _; exact h2
        · simp [e1, e2]

/-- **Lists with given inclusion probabilities.** Each feasible allocation is the vector of inclusion probabilities of a random list
with at most `m` entries. -/
theorem exists_lists {m : ℕ} {a : Z → ℝ} (ha : Feasible m a) :
    ∃ Q : Finset Z → ℝ, IsLaw Q ∧ Budget m Q ∧ ∀ z, hit Q z = a z := by
  induction hn : (univ.filter fun z => 0 < a z ∧ a z < 1).card using Nat.strong_induction_on
    generalizing a with
  | _ n ih =>
  subst hn
  by_cases h2 : ∃ z₁ z₂, z₁ ≠ z₂ ∧ (0 < a z₁ ∧ a z₁ < 1) ∧ (0 < a z₂ ∧ a z₂ < 1)
  · -- two fractional coordinates: move mass between them in the two directions
    obtain ⟨z₁, z₂, hne, h1, h2⟩ := h2
    obtain ⟨t, ht, hf, hc⟩ := exists_shift ha hne h1 h2
    obtain ⟨s, hs, hf', hc'⟩ := exists_shift ha hne.symm h2 h1
    obtain ⟨P, hP, hPm, hPa⟩ := ih _ hc hf rfl
    obtain ⟨P', hP', hPm', hPa'⟩ := ih _ hc' hf' rfl
    have hts : 0 < t + s := by linarith
    refine ⟨fun S => s / (t + s) * P S + t / (t + s) * P' S,
      isLaw_mix hP hP' (by positivity) (by positivity) (by field_simp; ring),
      budget_mix hPm hPm', fun z => ?_⟩
    rw [hit_mix, hPa, hPa']
    have : (if z = z₂ then (1 : ℝ) else if z = z₁ then -1 else 0)
        = -(if z = z₁ then (1 : ℝ) else if z = z₂ then -1 else 0) := by
      by_cases e1 : z = z₁
      · subst e1; simp [hne]
      · by_cases e2 : z = z₂ <;> simp [e1, e2, hne.symm]
    rw [this]
    field_simp
    ring
  · push Not at h2
    have hbox : ∀ z, ¬ (0 < a z ∧ a z < 1) → a z ≠ 1 → a z = 0 := by
      intro z hz hz1
      by_contra h0
      exact hz ⟨lt_of_le_of_ne (ha.1 z).1 (Ne.symm h0), lt_of_le_of_ne (ha.1 z).2 hz1⟩
    by_cases h1 : ∃ z₀, 0 < a z₀ ∧ a z₀ < 1
    · -- one fractional coordinate
      obtain ⟨z₀, hz₀⟩ := h1
      have hoth : ∀ z, z ≠ z₀ → a z ≠ 1 → a z = 0 := fun z hz =>
        hbox z fun h => absurd h.2 (not_lt.2 (h2 z₀ z hz.symm hz₀ h.1))
      have ha' : ∀ z, a z = (if z ∈ univ.filter (fun z => a z = 1) then 1 else 0)
          + if z = z₀ then a z₀ else 0 := by
        intro z
        by_cases e : z = z₀
        · subst e; simp [hz₀.2.ne]
        · by_cases e1 : a z = 1
          · simp [e, e1]
          · simp [e, hoth z e e1]
      have hsum : ((univ.filter fun z => a z = 1).card : ℝ) + a z₀ ≤ m := by
        have := ha.2
        rw [sum_congr rfl fun z _ => ha' z, sum_add_distrib] at this
        simpa using this
      have hcard : (univ.filter fun z => a z = 1).card + 1 ≤ m := by
        have : ((univ.filter fun z => a z = 1).card : ℝ) < m := by linarith [hz₀.1]
        exact_mod_cast this
      refine ⟨fun S => a z₀ * point (insert z₀ (univ.filter fun z => a z = 1)) S
          + (1 - a z₀) * point (univ.filter fun z => a z = 1) S,
        isLaw_mix (isLaw_point _) (isLaw_point _) hz₀.1.le (by linarith [hz₀.2]) (by ring),
        budget_mix (budget_point ((card_insert_le _ _).trans hcard)) (budget_point (by omega)),
        fun z => ?_⟩
      rw [hit_mix, hit_point, hit_point]
      by_cases e : z = z₀
      · subst e; simp [hz₀.2.ne]
      · by_cases e1 : a z = 1
        · simp [e1]
        · simp [e, hoth z e e1]
    · -- no fractional coordinate
      push Not at h1
      have h01 : ∀ z, a z ≠ 1 → a z = 0 := fun z => hbox z fun h => absurd h.2 (not_lt.2 (h1 z h.1))
      have ha' : ∀ z, a z = if z ∈ univ.filter (fun z => a z = 1) then 1 else 0 := by
        intro z
        by_cases e1 : a z = 1
        · simp [e1]
        · simp [h01 z e1]
      have hcard : (univ.filter fun z => a z = 1).card ≤ m := by
        have := ha.2
        rw [sum_congr rfl fun z _ => ha' z] at this
        simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one] at this
        exact_mod_cast this
      exact ⟨point (univ.filter fun z => a z = 1), isLaw_point _, budget_point hcard,
        fun z => by rw [hit_point]; exact (ha' z).symm⟩

/-- Concavity of `g` at the three points `1`, `b`, `0` with the weights `q`, `p - q`, `1 - p`. -/
private lemma three_point_le {g : ℝ → ℝ} (hg : IsTradeoff g) {b p q : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) : q + (p - q) * g b ≤ g (q + (p - q) * b) := by
  have h := hg.concave.le_map_sum (t := (univ : Finset (Fin 3))) (w := ![q, p - q, 1 - p])
    (p := ![1, b, 0])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three])
    (by intro i _; fin_cases i <;> simp [hb.1, hb.2])
  simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hg.one, mul_one, mul_zero, add_zero] at h
  nlinarith [mul_nonneg (sub_nonneg.2 hp) hg.nonneg]

/-- **The two-point family.** `ν₁` and `ν₀` are laws on a finite type. `R b = b ν₁ + (1 - b) ν₀`. If `b' ≤ g b` and
`1 - b' ≤ g (1 - b)`, then `R b' A ≤ g (R b A)` for each event `A`. -/
theorem two_point_curveLE {Ω : Type*} [Fintype Ω] {g : ℝ → ℝ} (hg : IsTradeoff g) {ν₁ ν₀ : Ω → ℝ} (h₁ : IsLaw ν₁) (h₀ : IsLaw ν₀)
    {b b' : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hb' : b' ∈ Set.Icc (0 : ℝ) 1) (h : b' ≤ g b) (h' : 1 - b' ≤ g (1 - b)) :
    CurveLE g (fun ω => b' * ν₁ ω + (1 - b') * ν₀ ω) (fun ω => b * ν₁ ω + (1 - b) * ν₀ ω) := by
  intro A
  have hp0 : 0 ≤ ∑ ω ∈ A, ν₁ ω := sum_nonneg fun ω _ => h₁.1 ω
  have hq0 : 0 ≤ ∑ ω ∈ A, ν₀ ω := sum_nonneg fun ω _ => h₀.1 ω
  have hp1 : ∑ ω ∈ A, ν₁ ω ≤ 1 :=
    h₁.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ => h₁.1 ω
  have hq1 : ∑ ω ∈ A, ν₀ ω ≤ 1 :=
    h₀.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ => h₀.1 ω
  simp only [sum_add_distrib, ← mul_sum]
  generalize ∑ ω ∈ A, ν₁ ω = p at *
  generalize ∑ ω ∈ A, ν₀ ω = q at *
  rcases le_total q p with hqp | hpq
  · have h3 := three_point_le hg hb hq0 hqp hp1
    have e : q + (p - q) * b = b * p + (1 - b) * q := by ring
    rw [e] at h3
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hqp)]
  · have h3 := three_point_le hg (b := 1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ hp0 hpq hq1
    have e : p + (q - p) * (1 - b) = b * p + (1 - b) * q := by ring
    rw [e] at h3
    nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.2 hpq)]

/-- The pair with the weights `b` and `g b` satisfies the guarantee in both directions. -/
theorem two_point_curveClose {Ω : Type*} [Fintype Ω] {g : ℝ → ℝ} (hg : IsTradeoff g) {ν₁ ν₀ : Ω → ℝ} (h₁ : IsLaw ν₁) (h₀ : IsLaw ν₀)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    CurveClose g (fun ω => g b * ν₁ ω + (1 - g b) * ν₀ ω) (fun ω => b * ν₁ ω + (1 - b) * ν₀ ω) := by
  have hgb := hg.mapsTo hb
  have hb1 : 1 - b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h1 := hg.le_self hb
  exact ⟨two_point_curveLE hg h₁ h₀ hb hgb le_rfl (by linarith [hg.le_self hb1]),
    two_point_curveLE hg h₁ h₀ hgb hb (h1.trans (hg.le_self hgb)) (hg.symm b hb)⟩

/-! ### The mechanism -/

/-- The law `Q` under the condition that the list contains `z`. -/
private noncomputable def condIn (Q : Finset Z → ℝ) (a : Z → ℝ) (z : Z) : Finset Z → ℝ :=
  if 0 < a z then fun S => (if z ∈ S then Q S else 0) / a z else point {z}

/-- The law `Q` under the condition that the list does not contain `z`. -/
private noncomputable def condOut (Q : Finset Z → ℝ) (a : Z → ℝ) (z : Z) : Finset Z → ℝ :=
  if a z < 1 then fun S => (if z ∈ S then 0 else Q S) / (1 - a z) else point ∅

/-- The mixture of the two conditional laws in which `z` has the inclusion probability `b`. -/
private noncomputable def mixAt (Q : Finset Z → ℝ) (a : Z → ℝ) (z : Z) (b : ℝ) : Finset Z → ℝ :=
  fun S => b * condIn Q a z S + (1 - b) * condOut Q a z S

private lemma sum_out {Q : Finset Z → ℝ} (hQ : IsLaw Q) (z : Z) :
    ∑ S, (if z ∈ S then 0 else Q S) = 1 - hit Q z := by
  rw [← hQ.2, hit, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

private lemma isLaw_condIn {Q : Finset Z → ℝ} (hQ : IsLaw Q) {a : Z → ℝ} {z : Z}
    (hz : hit Q z = a z) : IsLaw (condIn Q a z) := by
  unfold condIn
  split_ifs with h
  · refine ⟨fun S => div_nonneg (by split_ifs; exacts [hQ.1 S, le_rfl]) h.le, ?_⟩
    rw [← sum_div]
    change hit Q z / a z = 1
    rw [hz, div_self h.ne']
  · exact isLaw_point _

private lemma isLaw_condOut {Q : Finset Z → ℝ} (hQ : IsLaw Q) {a : Z → ℝ} {z : Z}
    (hz : hit Q z = a z) (_h1 : a z ≤ 1) : IsLaw (condOut Q a z) := by
  unfold condOut
  split_ifs with h
  · refine ⟨fun S => div_nonneg (by split_ifs; exacts [le_rfl, hQ.1 S]) (by linarith), ?_⟩
    rw [← sum_div, sum_out hQ, hz, div_self (by linarith)]
  · exact isLaw_point _

private lemma hit_condIn {Q : Finset Z → ℝ} {a : Z → ℝ} {z : Z}
    (hz : hit Q z = a z) : hit (condIn Q a z) z = 1 := by
  unfold condIn
  split_ifs with h
  · have : hit (fun S => (if z ∈ S then Q S else 0) / a z) z = hit Q z / a z := by
      unfold hit
      rw [sum_div]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : z ∈ S <;> simp [hS]
    rw [this, hz, div_self h.ne']
  · simp [hit_point]

private lemma hit_condOut {Q : Finset Z → ℝ} {a : Z → ℝ} {z : Z} :
    hit (condOut Q a z) z = 0 := by
  unfold condOut
  split_ifs with h
  · refine sum_eq_zero fun S _ => ?_
    by_cases hS : z ∈ S <;> simp [hS]
  · simp [hit_point]

omit [Fintype Z] in
private lemma budget_condIn {Q : Finset Z → ℝ} {a : Z → ℝ} {z : Z} {m : ℕ} (hm : 1 ≤ m)
    (hQ : Budget m Q) : Budget m (condIn Q a z) := by
  unfold condIn
  split_ifs with h
  · exact fun S hS => hQ S fun h0 => hS (by simp [h0])
  · exact budget_point (by simpa using hm)

omit [Fintype Z] in
private lemma budget_condOut {Q : Finset Z → ℝ} {a : Z → ℝ} {z : Z} {m : ℕ}
    (hQ : Budget m Q) : Budget m (condOut Q a z) := by
  unfold condOut
  split_ifs with h
  · exact fun S hS => hQ S fun h0 => hS (by simp [h0])
  · exact budget_point (by simp)

/-- With the original weight `a z` the mixture is `Q`. -/
private lemma mixAt_self {Q : Finset Z → ℝ} (hQ : IsLaw Q) {a : Z → ℝ} {z : Z}
    (hz : hit Q z = a z) (h01 : a z ∈ Set.Icc (0 : ℝ) 1) : mixAt Q a z (a z) = Q := by
  have e1 : ∀ S, a z * condIn Q a z S = if z ∈ S then Q S else 0 := by
    intro S
    unfold condIn
    split_ifs with h hS hS
    · beta_reduce; rw [ite_eq_left hS, mul_div_cancel₀ _ h.ne']
    · beta_reduce; rw [ite_eq_right hS, zero_div, mul_zero]
    all_goals have h0 : a z = 0 := le_antisymm (not_lt.1 h) h01.1
    · have := (sum_eq_zero_iff_of_nonneg (fun S _ => by
        split_ifs; exacts [hQ.1 S, le_rfl])).1 (hz.trans h0) S (mem_univ S)
      rw [ite_eq_left hS] at this
      rw [h0, this, zero_mul]
    · rw [h0, zero_mul]
  have e0 : ∀ S, (1 - a z) * condOut Q a z S = if z ∈ S then 0 else Q S := by
    intro S
    unfold condOut
    split_ifs with h hS hS
    · beta_reduce; rw [ite_eq_left hS, zero_div, mul_zero]
    · beta_reduce; rw [ite_eq_right hS, mul_div_cancel₀ _ (by linarith)]
    all_goals have h0 : 1 - a z = 0 := by linarith [not_lt.1 h, h01.2]
    · rw [h0, zero_mul]
    · have := (sum_eq_zero_iff_of_nonneg (fun S _ => by
        split_ifs; exacts [le_rfl, hQ.1 S])).1 ((sum_out hQ z).trans (by rw [hz, h0])) S
        (mem_univ S)
      rw [ite_eq_right hS] at this
      rw [h0, this, zero_mul]
  funext S
  unfold mixAt
  rw [e1, e0]
  split_ifs <;> simp

/-- The number of records with the secret `z` minus the number of the other records. -/
private def margin (D : Multiset Z) (z : Z) : ℤ := 2 * (D.count z : ℤ) - D.card

omit [Fintype Z] in
private lemma margin_cons_self (D : Multiset Z) (x : Z) :
    margin (x ::ₘ D) x = margin D x + 1 := by
  simp only [margin, Multiset.count_cons_self, Multiset.card_cons]
  push_cast
  ring

omit [Fintype Z] in
private lemma margin_cons_of_ne {D : Multiset Z} {x z : Z} (h : z ≠ x) :
    margin (x ::ₘ D) z = margin D z - 1 := by
  simp only [margin, Multiset.count_cons_of_ne h, Multiset.card_cons]
  push_cast
  ring

omit [Fintype Z] in
/-- The margins of two different secrets have a sum of at most `0`. -/
private lemma margin_add_le (D : Multiset Z) {z w : Z} (h : z ≠ w) :
    margin D z + margin D w ≤ 0 := by
  induction D using Multiset.induction_on with
  | empty => simp [margin]
  | cons x D ih =>
    by_cases hz : z = x
    · subst hz
      rw [margin_cons_self, margin_cons_of_ne h.symm]
      linarith
    · rw [margin_cons_of_ne hz]
      by_cases hw : w = x
      · subst hw
        rw [margin_cons_self]
        linarith
      · rw [margin_cons_of_ne hw]
        linarith

open Classical in
/-- The mechanism: if the secret `z` has the positive margin `j`, then the inclusion probability of `z` is `g^[j] (a z)`. If no
secret has a positive margin, then the law is `Q`. -/
private noncomputable def mech (g : ℝ → ℝ) (Q : Finset Z → ℝ) (a : Z → ℝ) (D : Multiset Z) :
    Finset Z → ℝ :=
  if h : ∃ z, 0 < margin D z then
    mixAt Q a h.choose (g^[(margin D h.choose).toNat] (a h.choose)) else Q

/-- The formula for the mechanism holds for each secret with a margin of at least `0`. -/
private lemma mech_eq {g : ℝ → ℝ} {Q : Finset Z → ℝ} {a : Z → ℝ}
    (hmix : ∀ z, mixAt Q a z (a z) = Q) {D : Multiset Z} {z : Z} (hz : 0 ≤ margin D z) :
    mech g Q a D = mixAt Q a z (g^[(margin D z).toNat] (a z)) := by
  unfold mech
  split_ifs with h
  · have e : h.choose = z := by
      by_contra hne
      have := margin_add_le D hne
      have := h.choose_spec
      omega
    rw [e]
  · push Not at h
    have : margin D z = 0 := le_antisymm (h z) hz
    rw [this]
    simp [hmix]

/-- **The upper bound is attained.** For each feasible allocation `a` and each list budget `m ≥ 1` there is one mechanism such that,
for each number `k` of copies and each secret `z`, the list contains `z` with the probability `g^[k] (a z)`. -/
theorem exists_mechanism {g : ℝ → ℝ} (hg : IsTradeoff g) {m : ℕ} (hm : 1 ≤ m) {a : Z → ℝ} (ha : Feasible m a) :
    ∃ M : Multiset Z → Finset Z → ℝ, IsMechanism g m M ∧ (∀ z, hit (M 0) z = a z) ∧
      ∀ (k : ℕ) (z : Z), hit (M (Multiset.replicate k z)) z = g^[k] (a z) := by
  obtain ⟨Q, hQ, hQm, hQa⟩ := exists_lists ha
  have ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1 := fun z => ha.1 z
  have h1 := fun z => isLaw_condIn hQ (hQa z)
  have h0 := fun z => isLaw_condOut hQ (hQa z) (ha01 z).2
  have hmix : ∀ z, mixAt Q a z (a z) = Q := fun z => mixAt_self hQ (hQa z) (ha01 z)
  have hit' : ∀ z b, hit (mixAt Q a z b) z = b := fun z b => by
    unfold mixAt
    rw [hit_mix, hit_condIn (hQa z), hit_condOut]
    ring
  refine ⟨mech g Q a, ⟨fun D => ?_, fun D => ?_, fun D x => ?_⟩, fun z => ?_, fun k z => ?_⟩
  · -- each output is a law
    by_cases h : ∃ z, 0 < margin D z
    · obtain ⟨z, hz⟩ := h
      have hb := hg.iterate_mem (margin D z).toNat (ha01 z)
      rw [mech_eq hmix hz.le]
      exact isLaw_mix (h1 z) (h0 z) hb.1 (by linarith [hb.2]) (by ring)
    · rw [mech, dite_eq_right h]; exact hQ
  · -- the list budget
    by_cases h : ∃ z, 0 < margin D z
    · obtain ⟨z, hz⟩ := h
      rw [mech_eq hmix hz.le]
      exact budget_mix (budget_condIn hm hQm) (budget_condOut hQm)
    · rw [mech, dite_eq_right h]; exact hQm
  · -- one more record
    by_cases hx : 0 ≤ margin D x
    · -- the margin of `x` goes from `j` to `j + 1`
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hx
      have hj' : margin (x ::ₘ D) x = ((j + 1 : ℕ) : ℤ) := by
        rw [margin_cons_self, hj]; push_cast; ring
      rw [mech_eq hmix hx, mech_eq hmix (z := x) (by rw [hj']; positivity), hj, hj',
        Int.toNat_natCast, Int.toNat_natCast, Function.iterate_succ_apply']
      exact two_point_curveClose hg (h1 x) (h0 x) (hg.iterate_mem j (ha01 x))
    · by_cases h : ∃ z, 0 < margin D z
      · -- the margin of the leader `z ≠ x` goes from `j + 1` to `j`
        obtain ⟨z, hz⟩ := h
        have hzx : z ≠ x := by rintro rfl; exact hx hz.le
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ margin D z - 1 by omega)
        have hj' : margin D z = ((j + 1 : ℕ) : ℤ) := by push_cast; linarith
        have hj'' : margin (x ::ₘ D) z = (j : ℤ) := by rw [margin_cons_of_ne hzx, hj]
        rw [mech_eq hmix hz.le, mech_eq hmix (z := z) (by rw [hj'']; positivity), hj', hj'',
          Int.toNat_natCast, Int.toNat_natCast, Function.iterate_succ_apply']
        exact (two_point_curveClose hg (h1 z) (h0 z) (hg.iterate_mem j (ha01 z))).symm
      · -- no leader before and after
        have h' : ¬ ∃ z, 0 < margin (x ::ₘ D) z := by
          push Not at h hx ⊢
          intro z
          by_cases hzx : z = x
          · subst hzx; rw [margin_cons_self]; omega
          · rw [margin_cons_of_ne hzx]; linarith [h z]
        rw [mech, mech, dite_eq_right h, dite_eq_right h']
        have : CurveLE g Q Q := fun A => hg.le_self
          ⟨sum_nonneg fun S _ => hQ.1 S,
            hQ.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ A) fun S _ _ => hQ.1 S⟩
        exact ⟨this, this⟩
  · rw [mech_eq hmix (z := z) (by simp [margin]), hit']
    simp [margin]
  · have : margin (Multiset.replicate k z) z = (k : ℤ) := by simp [margin]; ring
    rw [mech_eq hmix (z := z) (by rw [this]; positivity), hit', this, Int.toNat_natCast]

/-- **The exact extraction risk.** For each prior `π`, each list budget `m ≥ 1` and each number `k` of copies of the secret, the
probabilities that an attacker can reach over all mechanisms and the numbers `∑ z, π z * g^[k] (a z)` over all feasible allocations
`a` have the same upper bounds. So their suprema are equal. -/
theorem upperBounds_ext_eq {g : ℝ → ℝ} (hg : IsTradeoff g) {π : Z → ℝ} (hπ : ∀ z, 0 ≤ π z) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    upperBounds {x : ℝ | ∃ (M : Multiset Z → Finset Z → ℝ) (D₀ : Multiset Z), IsMechanism g m M ∧ x = ext π M D₀ k} =
      upperBounds {y : ℝ | ∃ a : Z → ℝ, Feasible m a ∧ y = ∑ z, π z * g^[k] (a z)} := by
  ext v
  constructor
  · rintro hv _ ⟨a, ha, rfl⟩
    obtain ⟨M, hM, -, hk⟩ := exists_mechanism hg hm ha
    refine hv ⟨M, 0, hM, ?_⟩
    simp only [ext, add_zero, hk]
  · rintro hv _ ⟨M, D₀, hM, rfl⟩
    obtain ⟨hf, hle⟩ := ext_le hg hπ hM D₀ k
    exact hle.trans (hv ⟨_, hf, rfl⟩)

/-- The exact value is at most the bound `g κ` of the source, where `κ` bounds the prior mass of each list with at most `m`
entries. -/
theorem alloc_le_baseline {g : ℝ → ℝ} (hg : IsTradeoff g) {π : Z → ℝ} (hπ : IsLaw π) {m : ℕ} {a : Z → ℝ} (ha : Feasible m a)
    {κ : ℝ} (hκ1 : κ ≤ 1) (hκ : ∀ S : Finset Z, S.card ≤ m → ∑ z ∈ S, π z ≤ κ) : ∑ z, π z * g (a z) ≤ g κ := by
  obtain ⟨Q, hQ, hQm, hQa⟩ := exists_lists ha
  have hJ := hg.concave.le_map_sum (t := univ) (w := π) (p := a) (fun z _ => hπ.1 z) hπ.2
    (fun z _ => ha.1 z)
  simp only [smul_eq_mul] at hJ
  have h0 : 0 ≤ ∑ z, π z * a z := sum_nonneg fun z _ => mul_nonneg (hπ.1 z) (ha.1 z).1
  have hle : ∑ z, π z * a z ≤ κ := by
    have e : ∑ z, π z * a z = ∑ S, Q S * ∑ z ∈ S, π z := by
      simp only [← hQa, hit, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ S)]
      rw [sum_congr rfl (g := fun z => Q S * π z)
        (fun z hz => by rw [ite_eq_left (mem_filter.1 hz).2, mul_comm]),
        sum_eq_zero (s := univ.filter fun z => ¬ z ∈ S)
        (fun z hz => by rw [ite_eq_right (mem_filter.1 hz).2, mul_zero])]
      simp
    rw [e]
    calc ∑ S, Q S * ∑ z ∈ S, π z ≤ ∑ S, Q S * κ := by
          refine sum_le_sum fun S _ => ?_
          by_cases h : Q S = 0
          · simp [h]
          · exact mul_le_mul_of_nonneg_left (hκ S (hQm S h)) (hQ.1 S)
      _ = κ := by rw [← sum_mul, hQ.2, one_mul]
  exact hJ.trans (hg.monotoneOn ⟨h0, hle.trans hκ1⟩ ⟨h0.trans hle, hκ1⟩ hle)

end Extraction

end DPLean
