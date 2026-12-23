import DPLean.Extraction.Basic

/-!
# One guess under replace-one `(ε, δ)`-differential privacy: the exact value for each prior

The secret `z` has the prior `π`. The attacker gives one guess. After post-processing, the mechanism is a channel `p`: `p z y` is the
probability of the guess `y` when the secret is `z`. Replace-one adjacency makes each pair of rows `(ε, δ)`-close.

For `δ = 0` the largest probability of a correct guess is `max_S e^ε π(S) / (e^ε + |S| - 1)` (Ghazi, Golowich, Kumar, Manurangsi and
Zhang, arXiv 2102.06062, Theorem 3, "RRWithPrior"). This file gives the value for `δ > 0`:
`δ + (1 - δ) max_S e^ε π(S) / (e^ε + |S| - 1)`. The upper bound is `oneGuess_le`. For each nonempty set `S`, `exists_oneGuess` gives a channel with the value of `S`; a set with the
largest value gives the optimum (`isGreatest_oneGuess`). The conditions are `ε ≥ 0` and `0 ≤ δ ≤ 1`.
-/

open Finset

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The channel `p` is `(ε, δ)`-differentially private under replace-one adjacency: each pair of rows is `(ε, δ)`-close. -/
def ReplaceDP (ε δ : ℝ) (p : Z → Z → ℝ) : Prop :=
  ∀ z z' : Z, ∀ A : Finset Z, ∑ y ∈ A, p z y ≤ Real.exp ε * ∑ y ∈ A, p z' y + δ

/-- The value of the set `S` of candidates: `e^ε π(S) / (e^ε + |S| - 1)`. -/
noncomputable def rrValue (ε : ℝ) (π : Z → ℝ) (S : Finset Z) : ℝ := Real.exp ε * (∑ z ∈ S, π z) / (Real.exp ε + S.card - 1)

omit [DecidableEq Z] in
/-- The value of a nonempty set is nonnegative. -/
private lemma rrValue_nonneg {ε : ℝ} {π : Z → ℝ} (hπ : IsLaw π) {S : Finset Z} (hS : S.Nonempty) :
    0 ≤ rrValue ε π S := by
  have hk : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hr := Real.exp_pos ε
  exact div_nonneg (mul_nonneg hr.le (sum_nonneg fun z _ => hπ.1 z)) (by linarith)

omit [DecidableEq Z] in
/-- There is a nonempty set with the largest value. -/
private lemma exists_max_rrValue [Nonempty Z] (ε : ℝ) (π : Z → ℝ) :
    ∃ S : Finset Z, S.Nonempty ∧ ∀ T : Finset Z, T.Nonempty → rrValue ε π T ≤ rrValue ε π S := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset Z)).filter Finset.Nonempty) (rrValue ε π)
    ⟨univ, by simp⟩
  exact ⟨S, (mem_filter.1 hS).2, fun T hT => hmax T (mem_filter.2 ⟨mem_univ _, hT⟩)⟩

/-- The linear program, by removal of layers: if `r π(S) ≤ c (r + |S| - 1)` for each nonempty `S`, then
`r ∑ π u ≤ c ((r - 1) M + ∑ u)` for each `u` with `0 ≤ u ≤ M`. -/
private lemma layer_bound {r c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) {π : Z → ℝ}
    (hS : ∀ S : Finset Z, S.Nonempty → r * ∑ z ∈ S, π z ≤ c * (r + S.card - 1)) (n : ℕ) :
    ∀ (u : Z → ℝ) (M : ℝ), (univ.filter fun z => 0 < u z).card = n → 0 ≤ M → (∀ z, 0 ≤ u z) →
      (∀ z, u z ≤ M) → r * ∑ z, π z * u z ≤ c * ((r - 1) * M + ∑ z, u z) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u M hn hM hu huM
    rcases (univ.filter fun z => 0 < u z).eq_empty_or_nonempty with he | hne
    · -- all entries are zero
      have h0 : ∀ z, u z = 0 := fun z => le_antisymm
        (not_lt.1 fun hz => filter_eq_empty_iff.1 he (mem_univ z) hz) (hu z)
      simp only [h0, mul_zero, sum_const_zero, add_zero]
      exact mul_nonneg hc (mul_nonneg (by linarith) hM)
    · -- remove the least positive value `u a` from each positive entry
      obtain ⟨a, ha, hmin⟩ := exists_min_image _ u hne
      set T := univ.filter fun z => 0 < u z with hT
      have ha0 : 0 < u a := (mem_filter.1 ha).2
      have hoff : ∀ z, z ∉ T → u z = 0 := fun z hz =>
        le_antisymm (not_lt.1 fun h => hz (mem_filter.2 ⟨mem_univ z, h⟩)) (hu z)
      let v : Z → ℝ := fun z => u z - if z ∈ T then u a else 0
      have hv0 : ∀ z, 0 ≤ v z := by
        intro z
        by_cases hz : z ∈ T
        · simpa [v, hz] using hmin z hz
        · simpa [v, hz] using hu z
      have hvM : ∀ z, v z ≤ M - u a := by
        intro z
        by_cases hz : z ∈ T
        · simpa [v, hz] using huM z
        · simpa [v, hz, hoff z hz] using huM a
      have hlt : (univ.filter fun z => 0 < v z).card < n := by
        rw [← hn]
        refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨a, ha, by simp [v, ha]⟩)
        intro z hz
        by_contra hzT
        have := (mem_filter.1 hz).2
        simp [v, hzT, hoff z hzT] at this
      have key := ih _ hlt v (M - u a) rfl (by linarith [huM a]) hv0 hvM
      have e1 : ∑ z, π z * v z = ∑ z, π z * u z - u a * ∑ z ∈ T, π z := by
        simp only [v, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_mem, univ_inter,
          mul_sum]
        congr 1
        exact sum_congr rfl fun z _ => mul_comm _ _
      have e2 : ∑ z, v z = ∑ z, u z - T.card * u a := by
        simp only [v, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rw [e1, e2] at key
      have := mul_le_mul_of_nonneg_left (hS T hne) ha0.le
      linarith

/-- **The upper bound.** There is a set `S` of candidates such that the probability of a correct guess is at most
`δ + (1 - δ) e^ε π(S) / (e^ε + |S| - 1)`. -/
theorem oneGuess_le [Nonempty Z] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {π : Z → ℝ} (hπ : IsLaw π) {p : Z → Z → ℝ}
    (hp : ∀ z, IsLaw (p z)) (h : ReplaceDP ε δ p) :
    ∃ S : Finset Z, S.Nonempty ∧ ∑ z, π z * p z z ≤ δ + (1 - δ) * rrValue ε π S := by
  obtain ⟨S, hSne, hmax⟩ := exists_max_rrValue ε π
  refine ⟨S, hSne, ?_⟩
  have hr : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hc := rrValue_nonneg (ε := ε) hπ hSne
  set r := Real.exp ε with hrdef
  set c := rrValue ε π S with hcdef
  have hr0 : 0 < r := by linarith
  have hT : ∀ T : Finset Z, T.Nonempty → r * ∑ z ∈ T, π z ≤ c * (r + T.card - 1) := by
    intro T hT
    have hk : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    exact (div_le_iff₀ (by linarith)).1 (hmax T hT)
  let u : Z → ℝ := fun z => max (p z z - δ) 0
  have hu0 : ∀ z, 0 ≤ u z := fun z => le_max_right _ _
  -- singletons
  have hsing : ∀ z y, u y ≤ r * p z y := by
    intro z y
    have := h y z {y}
    simp only [sum_singleton] at this
    exact max_le (by linarith) (mul_nonneg hr0.le ((hp z).1 y))
  obtain ⟨i, -, hi⟩ := exists_max_image univ u univ_nonempty
  -- the row of the largest entry
  have hrow : (r - 1) * u i + ∑ z, u z ≤ r * (1 - δ) := by
    rcases le_total (p i i - δ) 0 with hle | hge
    · have hui : u i = 0 := max_eq_right hle
      have hz : ∀ z, u z = 0 := fun z => le_antisymm (hui ▸ hi z (mem_univ z)) (hu0 z)
      simp only [hz, mul_zero, sum_const_zero, add_zero]
      exact mul_nonneg hr0.le (by linarith)
    · have hui : u i = p i i - δ := max_eq_left hge
      have h1 := (hp i).2
      rw [← add_sum_erase _ _ (mem_univ i)] at h1 ⊢
      have h2 : ∑ y ∈ univ.erase i, u y ≤ r * ∑ y ∈ univ.erase i, p i y := by
        rw [mul_sum]
        exact sum_le_sum fun y _ => hsing i y
      have h3 : ∑ y ∈ univ.erase i, p i y = 1 - p i i := by linarith
      rw [h3] at h2
      rw [hui]
      linarith
  have hlp := layer_bound hr hc hT _ u (u i) rfl (hu0 i) hu0 fun z => hi z (mem_univ z)
  have h4 : ∑ z, π z * u z ≤ (1 - δ) * c := by
    refine le_of_mul_le_mul_left ?_ hr0
    have := mul_le_mul_of_nonneg_left hrow hc
    linarith
  calc ∑ z, π z * p z z ≤ ∑ z, (π z * δ + π z * u z) := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (p z z - δ) 0]) (hπ.1 z)
    _ = δ + ∑ z, π z * u z := by rw [sum_add_distrib, ← sum_mul, hπ.2, one_mul]
    _ ≤ δ + (1 - δ) * c := by linarith

/-- **The bound is attained.** For each nonempty set `S` of candidates there is a channel that is `(ε, δ)`-differentially private
and gives a correct guess with the probability `δ + (1 - δ) e^ε π(S) / (e^ε + |S| - 1)`. -/
theorem exists_oneGuess {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {π : Z → ℝ} (hπ : IsLaw π) {S : Finset Z}
    (hS : S.Nonempty) :
    ∃ p : Z → Z → ℝ, (∀ z, IsLaw (p z)) ∧ ReplaceDP ε δ p ∧ ∑ z, π z * p z z = δ + (1 - δ) * rrValue ε π S := by
  have hr : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hk : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  unfold rrValue
  set r := Real.exp ε with hrdef
  set k : ℝ := (S.card : ℝ) with hkdef
  have hD : 0 < r + k - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  -- randomized response on `S`; a secret outside `S` gives a uniform guess in `S`
  let R : Z → Z → ℝ := fun z y =>
    if z ∈ S then (if y ∈ S then 1 / (r + k - 1) else 0) + (if y = z then (r - 1) / (r + k - 1) else 0)
    else if y ∈ S then 1 / k else 0
  have hR0 : ∀ z y, 0 ≤ R z y := by
    intro z y
    have h1 : 0 ≤ (r - 1) / (r + k - 1) := div_nonneg (by linarith) hD.le
    simp only [R]
    split_ifs <;> positivity
  have hR1 : ∀ z, ∑ y, R z y = 1 := by
    intro z
    by_cases hz : z ∈ S
    · simp only [R, hz, ite_true, sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
        nsmul_eq_mul, sum_ite_eq', mem_univ, ← hkdef]
      field_simp
      ring
    · simp only [R, hz, ite_false, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hkdef]
      field_simp
  -- each entry in a column of `S` is between `m = 1 / D` and `r m`
  have hlow : ∀ z y, y ∈ S → 1 / (r + k - 1) ≤ R z y := by
    intro z y hy
    have h1 : 0 ≤ (r - 1) / (r + k - 1) := div_nonneg (by linarith) hD.le
    simp only [R, hy, ite_true]
    split_ifs
    · linarith
    · linarith
    · exact one_div_le_one_div_of_le hk0 (by linarith)
  have hup : ∀ z y, y ∈ S → R z y ≤ r * (1 / (r + k - 1)) := by
    intro z y hy
    have h1 : r * (1 / (r + k - 1)) = 1 / (r + k - 1) + (r - 1) / (r + k - 1) := by ring
    have h2 : 0 ≤ (r - 1) / (r + k - 1) := div_nonneg (by linarith) hD.le
    simp only [R, hy, ite_true]
    split_ifs
    · linarith
    · linarith
    · rw [mul_one_div, div_le_div_iff₀ hk0 hD]
      nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hk)]
  have hratio : ∀ z z' y, R z y ≤ r * R z' y := by
    intro z z' y
    by_cases hy : y ∈ S
    · exact (hup z y hy).trans (mul_le_mul_of_nonneg_left (hlow z' y hy) hr0.le)
    · have h0 : R z y = 0 := by
        by_cases hz : z ∈ S
        · have : y ≠ z := fun e => hy (e ▸ hz)
          simp [R, hz, hy, this]
        · simp [R, hz, hy]
      rw [h0]
      exact mul_nonneg hr0.le (hR0 z' y)
  have hδ' : 0 ≤ 1 - δ := by linarith
  refine ⟨fun z y => δ * (if y = z then 1 else 0) + (1 - δ) * R z y, fun z => ⟨fun y => ?_, ?_⟩,
    fun z z' A => ?_, ?_⟩
  · have := hR0 z y
    have h1 : (0 : ℝ) ≤ if y = z then 1 else 0 := by split_ifs <;> norm_num
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hR1]
    simp
  · simp only [sum_add_distrib, ← mul_sum]
    have h1 : ∑ y ∈ A, (if y = z then (1 : ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split_ifs <;> norm_num
    have h2 : 0 ≤ ∑ y ∈ A, (if y = z' then (1 : ℝ) else 0) :=
      sum_nonneg fun y _ => by split_ifs <;> norm_num
    have h3 : ∑ y ∈ A, R z y ≤ r * ∑ y ∈ A, R z' y := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => hratio z z' y
    have h4 := mul_le_mul_of_nonneg_left h1 hδ
    have h5 := mul_le_mul_of_nonneg_left h3 hδ'
    have h6 := mul_nonneg hr0.le (mul_nonneg hδ h2)
    linarith
  · have hdiag : ∀ z, π z * R z z = if z ∈ S then π z * (r / (r + k - 1)) else 0 := by
      intro z
      by_cases hz : z ∈ S
      · simp only [R, hz, ite_true]
        ring
      · simp [R, hz]
    have e : ∀ z, π z * (δ * (if z = z then 1 else 0) + (1 - δ) * R z z)
        = π z * δ + (1 - δ) * (π z * R z z) := by
      intro z
      simp only [ite_true]
      ring
    refine (sum_congr rfl fun z _ => e z).trans ?_
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hπ.2, hdiag, sum_ite_mem, univ_inter]
    ring

/-- **The exact value.** The largest probability of a correct guess is `δ + (1 - δ) max_S e^ε π(S) / (e^ε + |S| - 1)`. -/
theorem isGreatest_oneGuess [Nonempty Z] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {π : Z → ℝ} (hπ : IsLaw π) :
    ∃ S : Finset Z, S.Nonempty ∧
      IsGreatest {x : ℝ | ∃ p : Z → Z → ℝ, (∀ z, IsLaw (p z)) ∧ ReplaceDP ε δ p ∧ x = ∑ z, π z * p z z}
        (δ + (1 - δ) * rrValue ε π S) := by
  obtain ⟨S, hSne, hmax⟩ := exists_max_rrValue ε π
  refine ⟨S, hSne, ?_, ?_⟩
  · obtain ⟨p, hp, hdp, hv⟩ := exists_oneGuess hε hδ hδ1 hπ hSne
    exact ⟨p, hp, hdp, hv.symm⟩
  · rintro x ⟨p, hp, hdp, rfl⟩
    obtain ⟨T, hT, hle⟩ := oneGuess_le hε hδ hδ1 hπ hp hdp
    have := mul_le_mul_of_nonneg_left (hmax T hT) (sub_nonneg.2 hδ1)
    linarith

end Extraction

end DPLean
