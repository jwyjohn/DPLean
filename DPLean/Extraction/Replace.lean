import DPLean.Extraction.Basic

/-!
# Extraction of a secret under replace-one adjacency

Under replace-one adjacency, two datasets that differ in the secret of one record are neighbours. So the output laws `P z` and `P z'`
satisfy the guarantee directly. The upper bound `replace_ext_le`: `x (1 - κ) ≤ g (κ (1 - x))` for the probability `x` that the
attacker wins and a bound `κ ≤ 1` for the prior mass of each list that can occur. For the uniform prior on `N` secrets and lists
of `m < N` entries there is another condition, which can be strictly stronger: `x (N - m) / (N - 1) ≤ g (m (1 - x) / (N - 1))`. It is necessary
(`replace_uniform_le`, for lists with exactly `m` entries; `replace_uniform_le_of_budget` in `DPLean.Extraction.Maximum` for at
most `m` entries), and each `x ≥ m / N` that satisfies it is attained (`exists_replace_uniform`). So the general bound is in general
not sharp for the uniform prior (for the identity curve the two conditions agree). The source (arXiv 2608.27782, Remark 5.4) asks a
related question: the threshold that is safe for all priors.

The last part is the link to discoverable extraction: the secrets that `n` samples of a model find with the probability `p` are a
list with at most `1 / (1 - (1 - p) ^ (1 / n))` entries.
-/

open Finset

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-! ### Averages over pairs of secrets -/

/-- The lists that contain `z` and do not contain `z'`. -/
private def sepLists (z z' : Z) : Finset (Finset Z) := univ.filter fun S => z ∈ S ∧ z' ∉ S

/-- Jensen's inequality for the events "the list contains `z` and does not contain `z'`", averaged with the weights `W z z'`. -/
private lemma pair_jensen {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z))
    (h : ∀ z z', CurveLE g (P z) (P z')) {W : Z → Z → ℝ} (hW : ∀ z z', 0 ≤ W z z') (hW1 : ∑ z, ∑ z', W z z' = 1) :
    ∑ z, ∑ z', W z z' * ∑ S ∈ sepLists z z', P z S ≤ g (∑ z, ∑ z', W z z' * ∑ S ∈ sepLists z z', P z' S) := by
  have key := hg.le_map_sum (t := (univ : Finset (Z × Z))) (w := fun q => W q.1 q.2)
    (p := fun q => ∑ S ∈ sepLists q.1 q.2, P q.2 S) (fun q _ => hW _ _)
    (by rw [Fintype.sum_prod_type]; exact hW1)
    (fun q _ => ⟨sum_nonneg fun S _ => (hP _).1 S, by
      rw [← (hP q.2).2]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => (hP _).1 S⟩)
  simp only [smul_eq_mul, Fintype.sum_prod_type] at key
  refine le_trans ?_ key
  exact sum_le_sum fun z _ => sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (h z z' _) (hW _ _)

private lemma pair_sum_left (P : Z → Finset Z → ℝ) (W : Z → Z → ℝ) :
    ∑ z, ∑ z', W z z' * ∑ S ∈ sepLists z z', P z S =
      ∑ z, ∑ S, (if z ∈ S then P z S else 0) * ∑ z', if z' ∉ S then W z z' else 0 := by
  refine sum_congr rfl fun z _ => ?_
  simp only [sepLists, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun z' _ => ?_
  by_cases h1 : z ∈ S <;> by_cases h2 : z' ∈ S <;> simp [h1, h2, mul_comm]

private lemma pair_sum_right (P : Z → Finset Z → ℝ) (W : Z → Z → ℝ) :
    ∑ z, ∑ z', W z z' * ∑ S ∈ sepLists z z', P z' S =
      ∑ z', ∑ S, (if z' ∉ S then P z' S else 0) * ∑ z, if z ∈ S then W z z' else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun z' _ => ?_
  simp only [sepLists, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun z _ => ?_
  by_cases h1 : z ∈ S <;> by_cases h2 : z' ∈ S <;> simp [h1, h2, mul_comm]

private lemma sum_not_mem_eq {P : Finset Z → ℝ} (hP : IsLaw P) (z : Z) :
    ∑ S, (if z ∉ S then P S else 0) = 1 - hit P z := by
  rw [← hP.2, hit, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : z ∈ S <;> simp [h]

private lemma sum_ite_not_mem (S : Finset Z) (f : Z → ℝ) :
    ∑ z, (if z ∉ S then f z else 0) = ∑ z, f z - ∑ z ∈ S, f z := by
  have h : ∑ z ∈ S, f z = ∑ z, if z ∈ S then f z else 0 := by simp
  rw [h, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ S <;> simp [h]

/-- `x = ∑ z, π z * hit (P z) z` is a probability. -/
private lemma win_mem {π : Z → ℝ} (hπ : IsLaw π) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z)) :
    0 ≤ ∑ z, π z * hit (P z) z ∧ ∑ z, π z * hit (P z) z ≤ 1 := by
  refine ⟨sum_nonneg fun z _ => mul_nonneg (hπ.1 z) (hit_nonneg (hP z) z), ?_⟩
  rw [← hπ.2]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (hπ.1 z) (hit_le_one (hP z) z)

omit [DecidableEq Z] in
/-- Some list can occur, so its prior mass shows `0 ≤ κ`. -/
private lemma kappa_nonneg {π : Z → ℝ} (hπ : IsLaw π) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z)) {κ : ℝ}
    (hκ : ∀ z S, P z S ≠ 0 → ∑ y ∈ S, π y ≤ κ) : 0 ≤ κ := by
  obtain ⟨z, -, -⟩ : ∃ z ∈ (univ : Finset Z), π z ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero; rw [hπ.2]; exact one_ne_zero
  obtain ⟨S, -, hS⟩ : ∃ S ∈ (univ : Finset (Finset Z)), P z S ≠ 0 := by
    apply exists_ne_zero_of_sum_ne_zero; rw [(hP z).2]; exact one_ne_zero
  exact (sum_nonneg fun y _ => hπ.1 y).trans (hκ z S hS)

/-! ### The uniform construction -/

/-- A concave function that is above an affine function at both ends of a segment is above it on the segment. -/
private lemma seg_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g) {c d c' d' t : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hcd : c + d ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h0 : c' ≤ g c) (h1 : c' + d' ≤ g (c + d)) :
    c' + d' * t ≤ g (c + d * t) := by
  have := hg.2 hc hcd (sub_nonneg.2 ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - t) * c + t * (c + d) = c + d * t by ring] at this
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h1 ht.1]

/-- The guarantee for the laws of the uniform construction: a check at 8 corners. -/
private lemma corner_le {g : ℝ → ℝ} (hg : IsTradeoff g) {u v s a b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (huv1 : u + v ≤ 1)
    (hv : v ≤ g u) (hs : 0 ≤ s) (hs1 : s ≤ 1 - u - v) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    s + v * a + u * b ≤ g (s + u * a + v * b) := by
  have hself : ∀ y, 0 ≤ y → y ≤ 1 → y ≤ g y := fun y h0 h1 => hg.le_self ⟨h0, h1⟩
  have hgu : g u ≤ 1 := hg.le_one u ⟨hu, by linarith⟩
  have hsym : 1 - u ≤ g (1 - v) := (hg.symm u ⟨hu, by linarith⟩).trans
    (hg.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  -- the corners in `s`
  have key : ∀ p q, p ∈ Set.Icc 0 (u + v) → q ≤ g p → q + (1 - u - v) ≤ g (p + (1 - u - v)) →
      q + s ≤ g (p + s) := by
    intro p q hp h0 h1
    rcases eq_or_lt_of_le huv1 with h | h
    · have : s = 0 := by linarith
      simpa [this] using h0
    · have hd : 0 < 1 - u - v := by linarith
      have := seg_le hg.concave (t := s / (1 - u - v)) ⟨hp.1, by linarith [hp.2]⟩
        ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by positivity, (div_le_one hd).2 hs1⟩ h0 h1
      rwa [mul_div_cancel₀ _ hd.ne'] at this
  have k00 := key 0 0 ⟨le_rfl, by linarith⟩ hg.nonneg
    (by simpa using hself (1 - u - v) (by linarith) (by linarith))
  have k10 := key u v ⟨hu, by linarith⟩ hv
    (by rw [show v + (1 - u - v) = 1 - u by ring, show u + (1 - u - v) = 1 - v by ring]; exact hsym)
  have k01 := key v u ⟨by linarith, by linarith⟩ (huv.trans (hself v (by linarith) (by linarith)))
    (by
      rw [show u + (1 - u - v) = 1 - v by ring, show v + (1 - u - v) = 1 - u by ring]
      linarith [hself (1 - u) (by linarith) (by linarith)])
  have k11 := key (u + v) (u + v) ⟨by linarith, le_rfl⟩ (hself _ (by linarith) huv1)
    (by rw [show u + v + (1 - u - v) = 1 by ring, hg.one])
  -- the corners in `a`
  have l0 := seg_le hg.concave (c := s) (d := u) (c' := s) (d' := v) ⟨hs, by linarith⟩
    ⟨by linarith, by linarith⟩ ha (by simpa using k00) (by simpa [add_comm] using k10)
  have l1 := seg_le hg.concave (c := s + v) (d := u) (c' := s + u) (d' := v) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ha (by simpa [add_comm] using k01)
    (by rw [show s + v + u = u + v + s by ring]; linarith)
  have hua : u * a ≤ u := mul_le_of_le_one_right hu ha.2
  have hua0 : 0 ≤ u * a := mul_nonneg hu ha.1
  exact seg_le hg.concave (c := s + u * a) (d := v) (c' := s + v * a) (d' := u) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ hb l0 (by rw [show s + u * a + v = s + v + u * a by ring]; linarith)

private lemma card_not_mem (m : ℕ) (z : Z) :
    (univ.filter fun S : Finset Z => S.card = m ∧ z ∉ S).card = (Fintype.card Z - 1).choose m := by
  have : (univ.filter fun S : Finset Z => S.card = m ∧ z ∉ S) = powersetCard m (univ.erase z) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_erase, subset_univ]
    tauto
  rw [this, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]

/-- The number of the `(k + 1)`-subsets of `insert z U` that contain `z`. -/
private lemma card_filter_mem {U : Finset Z} {z : Z} (hz : z ∉ U) (k : ℕ) :
    ((powersetCard (k + 1) (insert z U)).filter fun S => z ∈ S).card = U.card.choose k := by
  have h1 := card_filter_add_card_filter_not (s := powersetCard (k + 1) (insert z U)) (fun S => z ∈ S)
  have h2 : (powersetCard (k + 1) (insert z U)).filter (fun S => ¬ z ∈ S) = powersetCard (k + 1) U := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h, hc⟩, hn⟩
      exact ⟨(subset_insert_iff_of_notMem hn).1 h, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨⟨h.trans (subset_insert _ _), hc⟩, fun hn => hz (h hn)⟩
  rw [h2, card_powersetCard, card_powersetCard, card_insert_of_notMem hz, Nat.choose_succ_succ'] at h1
  omega

private lemma card_mem {m : ℕ} (hm : 1 ≤ m) (z : Z) :
    (univ.filter fun S : Finset Z => S.card = m ∧ z ∈ S).card = (Fintype.card Z - 1).choose (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := card_filter_mem (notMem_erase z univ) k
  rw [insert_erase (mem_univ z), card_erase_of_mem (mem_univ _), card_univ] at this
  rw [Nat.add_sub_cancel, ← this]
  congr 1
  ext S
  simp [mem_powersetCard]

/-- The lists with `m` entries that contain `z` and do not contain `z'`. -/
private def sepCard (m : ℕ) (z z' : Z) : Finset (Finset Z) := univ.filter fun S => S.card = m ∧ z ∈ S ∧ z' ∉ S

private lemma card_sepCard {m : ℕ} (hm : 1 ≤ m) {z z' : Z} (hne : z ≠ z') :
    (sepCard m z z').card = (Fintype.card Z - 2).choose (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hz : z ∈ univ.erase z' := mem_erase.2 ⟨hne, mem_univ _⟩
  have := card_filter_mem (notMem_erase z (univ.erase z')) k
  rw [insert_erase hz, card_erase_of_mem hz, card_erase_of_mem (mem_univ _), card_univ, Nat.sub_sub] at this
  rw [Nat.add_sub_cancel, ← this]
  congr 1
  ext S
  simp only [sepCard, mem_filter, mem_univ, true_and, mem_powersetCard, subset_erase, subset_univ]
  tauto

/-- The law of the uniform construction: the mass `α₁` on each list with `m` entries that contains `z`, the mass `α₀` on each other
list with `m` entries, and the mass `0` on all other lists. -/
private noncomputable def unifLaw (m : ℕ) (α₁ α₀ : ℝ) (z : Z) (S : Finset Z) : ℝ :=
  if S.card = m then (if z ∈ S then α₁ else α₀) else 0

/-- The mass of `A` on the lists with `m` entries that contain both or none of `z`, `z'`. -/
private noncomputable def common (m : ℕ) (α₁ α₀ : ℝ) (z z' : Z) (A : Finset (Finset Z)) : ℝ :=
  ∑ S ∈ A, if S.card = m ∧ (z ∈ S ↔ z' ∈ S) then (if z ∈ S then α₁ else α₀) else 0

private lemma sum_unifLaw_left (m : ℕ) (α₁ α₀ : ℝ) (z z' : Z) (A : Finset (Finset Z)) :
    ∑ S ∈ A, unifLaw m α₁ α₀ z S =
      common m α₁ α₀ z z' A + α₁ * (A ∩ sepCard m z z').card + α₀ * (A ∩ sepCard m z' z).card := by
  have h : ∀ (c : ℝ) (y y' : Z), c * (A ∩ sepCard m y y').card =
      ∑ S ∈ A, if S.card = m ∧ y ∈ S ∧ y' ∉ S then c else 0 := by
    intro c y y'
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext S; simp [sepCard]
  rw [h, h, common, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h0 : S.card = m <;> by_cases h1 : z ∈ S <;> by_cases h2 : z' ∈ S <;> simp [unifLaw, h0, h1, h2]

omit [Fintype Z] in
private lemma common_comm (m : ℕ) (α₁ α₀ : ℝ) (z z' : Z) (A : Finset (Finset Z)) :
    common m α₁ α₀ z z' A = common m α₁ α₀ z' z A := by
  refine sum_congr rfl fun S _ => ?_
  by_cases h1 : z ∈ S <;> by_cases h2 : z' ∈ S <;> simp [h1, h2]

private lemma hit_unifLaw {m : ℕ} (hm : 1 ≤ m) (α₁ α₀ : ℝ) (z : Z) :
    hit (unifLaw m α₁ α₀ z) z = α₁ * (Fintype.card Z - 1).choose (m - 1) := by
  rw [← card_mem hm z, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter, hit]
  refine sum_congr rfl fun S _ => ?_
  by_cases h0 : S.card = m <;> by_cases h1 : z ∈ S <;> simp [unifLaw, h0, h1]

private lemma sum_unifLaw {m : ℕ} (hm : 1 ≤ m) (α₁ α₀ : ℝ) (z : Z) :
    ∑ S, unifLaw m α₁ α₀ z S =
      α₁ * (Fintype.card Z - 1).choose (m - 1) + α₀ * (Fintype.card Z - 1).choose m := by
  rw [← hit_unifLaw hm α₁ α₀ z, ← card_not_mem m z, mul_comm α₀, ← nsmul_eq_mul, ← sum_const, sum_filter, hit,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h0 : S.card = m <;> by_cases h1 : z ∈ S <;> simp [unifLaw, h0, h1]

/-- **The upper bound under replace-one adjacency.** `P z` is the law of the list when the secret is `z`. Each pair of these laws
satisfies the guarantee `g`. Each list that can occur has the prior mass at most `κ`. Then `x (1 - κ) ≤ g (κ (1 - x))` for
`x = ∑ z, π z * hit (P z) z`. -/
theorem replace_ext_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g) (hmono : MonotoneOn g (Set.Icc 0 1)) {π : Z → ℝ}
    (hπ : IsLaw π) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z)) (h : ∀ z z', CurveLE g (P z) (P z')) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hκ : ∀ z S, P z S ≠ 0 → ∑ y ∈ S, π y ≤ κ) :
    (∑ z, π z * hit (P z) z) * (1 - κ) ≤ g (κ * (1 - ∑ z, π z * hit (P z) z)) := by
  obtain ⟨hx0, hx1⟩ := win_mem hπ hP
  have hκ0 := kappa_nonneg hπ hP hκ
  have hW1 : ∑ z, ∑ z', π z * π z' = 1 := by simp only [← mul_sum, hπ.2, mul_one]
  have hW0 : ∀ z z', 0 ≤ π z * π z' := fun z z' => mul_nonneg (hπ.1 z) (hπ.1 z')
  have key := pair_jensen hg hP h hW0 hW1
  have hnn : 0 ≤ ∑ z, ∑ z', π z * π z' * ∑ S ∈ sepLists z z', P z' S :=
    sum_nonneg fun z _ => sum_nonneg fun z' _ => mul_nonneg (hW0 z z') (sum_nonneg fun S _ => (hP z').1 S)
  -- the average of `p₁`
  have h1 : (∑ z, π z * hit (P z) z) * (1 - κ) ≤ ∑ z, ∑ z', π z * π z' * ∑ S ∈ sepLists z z', P z S := by
    rw [pair_sum_left P (fun z z' => π z * π z'), sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [hit, mul_sum, sum_mul]
    refine sum_le_sum fun S _ => ?_
    rw [sum_ite_not_mem, ← mul_sum, ← mul_sum, hπ.2]
    by_cases hz : z ∈ S
    · by_cases h0 : P z S = 0
      · simp [h0]
      · simp only [hz, ite_true]
        have := mul_le_mul_of_nonneg_left (hκ z S h0) (mul_nonneg (hπ.1 z) ((hP z).1 S))
        linarith
    · simp [hz]
  -- the average of `p₀`
  have h2 : ∑ z, ∑ z', π z * π z' * ∑ S ∈ sepLists z z', P z' S ≤ κ * (1 - ∑ z, π z * hit (P z) z) := by
    rw [pair_sum_right P (fun z z' => π z * π z')]
    have : κ * (1 - ∑ z, π z * hit (P z) z) = ∑ z, κ * π z * ∑ S, (if z ∉ S then P z S else 0) := by
      nth_rewrite 1 [← hπ.2]
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_not_mem_eq (hP z)]; ring
    rw [this]
    refine sum_le_sum fun z _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    have h3 : ∑ y, (if y ∈ S then π y * π z else 0) = (∑ y ∈ S, π y) * π z := by simp [sum_mul]
    rw [h3]
    by_cases hz : z ∈ S
    · simp [hz]
    · by_cases h0 : P z S = 0
      · simp [h0]
      · simp only [hz, not_false_eq_true, ite_true]
        have := mul_le_mul_of_nonneg_left (hκ z S h0) (mul_nonneg (hπ.1 z) ((hP z).1 S))
        linarith
  have h3 : κ * (1 - ∑ z, π z * hit (P z) z) ≤ 1 := by nlinarith
  exact h1.trans (key.trans (hmono ⟨hnn, h2.trans h3⟩ ⟨hnn.trans h2, h3⟩ h2))

/-- **The bound is attained for the uniform prior.** There are `N` secrets and the list has `m < N` entries. If `m / N ≤ x ≤ 1` and
`x (N - m) / (N - 1) ≤ g (m (1 - x) / (N - 1))`, then there are laws `P z` on the lists with `m` entries such that each pair satisfies
the guarantee `g` and the list contains the secret with the probability `x`. -/
theorem exists_replace_uniform {g : ℝ → ℝ} (hg : IsTradeoff g) {m : ℕ} (hm : 1 ≤ m) (hmN : m < Fintype.card Z) {x : ℝ}
    (hx : (m : ℝ) / Fintype.card Z ≤ x) (hx1 : x ≤ 1)
    (h : x * (Fintype.card Z - m) / (Fintype.card Z - 1) ≤ g (m * (1 - x) / (Fintype.card Z - 1))) :
    ∃ P : Z → Finset Z → ℝ, (∀ z, IsLaw (P z)) ∧ (∀ z S, P z S ≠ 0 → S.card = m) ∧ (∀ z z', CurveLE g (P z) (P z')) ∧
      ∀ z, hit (P z) z = x := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Z = n + 2 := ⟨Fintype.card Z - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hkn : k ≤ n := by omega
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  -- the binomial coefficients
  have c1 : (0 : ℝ) < (n + 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (0 : ℝ) < (n + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have c3 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have e1 : (n.choose k : ℝ) * (n + 1) = (n + 1).choose k * (n + 1 - k) := by
    have := Nat.choose_mul_succ_eq n k
    have h' : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h']; exact_mod_cast this
  have e2 : ((n : ℝ) + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  set α₁ : ℝ := x / (n + 1).choose k with hα₁
  set α₀ : ℝ := (1 - x) / (n + 1).choose (k + 1) with hα₀
  have hα₁0 : 0 ≤ α₁ := by positivity
  have hα₀0 : 0 ≤ α₀ := div_nonneg (by linarith) c2.le
  have hcard : Fintype.card Z - 1 = n + 1 := by omega
  have hcard2 : Fintype.card Z - 2 = n := by omega
  have hnn : ∀ z S, 0 ≤ unifLaw (Z := Z) (k + 1) α₁ α₀ z S := by
    intro z S; unfold unifLaw; split_ifs <;> first | assumption | exact le_rfl
  have hsum : ∀ z : Z, ∑ S, unifLaw (k + 1) α₁ α₀ z S = 1 := by
    intro z
    rw [sum_unifLaw hm, hcard, Nat.add_sub_cancel, hα₁, hα₀, div_mul_cancel₀ _ c1.ne', div_mul_cancel₀ _ c2.ne']
    ring
  refine ⟨unifLaw (k + 1) α₁ α₀, fun z => ⟨hnn z, hsum z⟩, ?_, ?_, ?_⟩
  · intro z S hS
    by_contra hc
    exact hS (if_neg hc)
  · intro z z' A
    have hA0 : ∀ z, 0 ≤ ∑ S ∈ A, unifLaw (Z := Z) (k + 1) α₁ α₀ z S := fun z => sum_nonneg fun S _ => hnn z S
    have hA1 : ∀ z, ∑ S ∈ A, unifLaw (Z := Z) (k + 1) α₁ α₀ z S ≤ 1 := fun z => by
      rw [← hsum z]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hnn z S
    by_cases hne : z = z'
    · subst hne; exact hg.le_self ⟨hA0 z, hA1 z⟩
    have hE : ((sepCard (k + 1) z z').card : ℝ) = n.choose k := by
      rw [card_sepCard hm hne, hcard2, Nat.add_sub_cancel]
    have hE' : ((sepCard (k + 1) z' z).card : ℝ) = n.choose k := by
      rw [card_sepCard hm (Ne.symm hne), hcard2, Nat.add_sub_cancel]
    -- the masses of the two exchanged blocks
    have hv : α₁ * n.choose k = x * (n + 1 - k) / (n + 1) := by
      rw [hα₁]; field_simp; linear_combination x * e1
    have hu : α₀ * n.choose k = (k + 1) * (1 - x) / (n + 1) := by
      rw [hα₀]; field_simp; linear_combination (1 - x) * e2
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have huv : α₀ * n.choose k ≤ α₁ * n.choose k := by
      rw [hu, hv]
      gcongr ?_ / _
      rw [hn, div_le_iff₀ (by positivity)] at hx
      push_cast at hx
      linarith
    have hvg : α₁ * n.choose k ≤ g (α₀ * n.choose k) := by
      rw [hu, hv]
      rw [hn] at h
      push_cast at h
      convert h using 2
      · ring
      · ring
      · congr 1; ring
    -- the common mass
    have hterm : ∀ S : Finset Z, 0 ≤ if S.card = k + 1 ∧ (z ∈ S ↔ z' ∈ S) then (if z ∈ S then α₁ else α₀) else 0 := by
      intro S; split_ifs <;> first | assumption | exact le_rfl
    have hs0 : 0 ≤ common (k + 1) α₁ α₀ z z' A := sum_nonneg fun S _ => hterm S
    have htot := sum_unifLaw_left (k + 1) α₁ α₀ z z' univ
    rw [hsum z, univ_inter, univ_inter, hE, hE'] at htot
    have hsle : common (k + 1) α₁ α₀ z z' A ≤ common (k + 1) α₁ α₀ z z' univ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hterm S
    have hfrac : ∀ y y' : Z, ((sepCard (k + 1) y y').card : ℝ) = n.choose k →
        ((A ∩ sepCard (k + 1) y y').card : ℝ) / n.choose k ∈ Set.Icc (0 : ℝ) 1 := by
      intro y y' hy
      refine ⟨div_nonneg (Nat.cast_nonneg _) c3.le, (div_le_one c3).2 ?_⟩
      rw [← hy]
      exact_mod_cast card_le_card inter_subset_right
    have hfin := corner_le hg (mul_nonneg hα₀0 c3.le) huv (by linarith) hvg hs0 (by linarith)
      (hfrac z z' hE) (hfrac z' z hE')
    rw [sum_unifLaw_left (k + 1) α₁ α₀ z z' A, sum_unifLaw_left (k + 1) α₁ α₀ z' z A,
      common_comm (k + 1) α₁ α₀ z' z A]
    have hd : ∀ a i : ℝ, a * n.choose k * (i / n.choose k) = a * i := by
      intro a i; field_simp
    simp only [hd] at hfin
    convert hfin using 2
    ring
  · intro z
    rw [hit_unifLaw hm, hcard, Nat.add_sub_cancel, hα₁, div_mul_cancel₀ _ c1.ne']

/-- The bound of `replace_ext_le` for the uniform prior, in the same form as `exists_replace_uniform`. -/
theorem replace_uniform_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g) (hmono : MonotoneOn g (Set.Icc 0 1)) {m : ℕ}
    (hmN : m < Fintype.card Z) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z)) (hm : ∀ z S, P z S ≠ 0 → S.card = m)
    (h : ∀ z z', CurveLE g (P z) (P z')) {x : ℝ} (hx : x = ∑ z, hit (P z) z / Fintype.card Z) :
    x * (Fintype.card Z - m) / (Fintype.card Z - 1) ≤ g (m * (1 - x) / (Fintype.card Z - 1)) := by
  rcases Nat.lt_or_ge (Fintype.card Z) 2 with hN | hN
  · -- one secret: `m = 0`, and both sides are divisions by zero
    have h1 : Fintype.card Z = 1 := by omega
    have h0 : m = 0 := by omega
    obtain ⟨z⟩ : Nonempty Z := Fintype.card_pos_iff.1 (by omega)
    have := h z z ∅
    rw [h1, h0, Nat.cast_one, Nat.cast_zero, sub_self, div_zero, div_zero]
    exact this
  have hN' : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < Fintype.card Z - 1 := by linarith
  have hN0 : (0 : ℝ) < Fintype.card Z := by linarith
  set N : ℝ := (Fintype.card Z : ℝ) with hNdef
  set c : ℝ := 1 / (N * (N - 1)) with hc
  have hc0 : 0 < c := by positivity
  have hW1 : ∑ z : Z, ∑ z' : Z, (if z = z' then 0 else c) = 1 := by
    have : ∀ z : Z, ∑ z' : Z, (if z = z' then 0 else c) = (N - 1) * c := by
      intro z
      have h1 : ∀ z' : Z, (if z = z' then 0 else c) = c - if z = z' then c else 0 := by
        intro z'; split_ifs <;> simp
      simp only [h1, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
      ring
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    rw [← hNdef, hc]; field_simp
  have key := pair_jensen hg hP h (W := fun z z' => if z = z' then 0 else c)
    (fun z z' => by split_ifs <;> linarith) hW1
  rw [pair_sum_left P (fun z z' => if z = z' then 0 else c),
    pair_sum_right P (fun z z' => if z = z' then 0 else c)] at key
  have hxs : ∑ z, hit (P z) z = x * N := by
    rw [hx, ← sum_div, div_mul_cancel₀ _ hN0.ne']
  -- the average of `p₁`
  have h1 : ∑ z, ∑ S, (if z ∈ S then P z S else 0) * ∑ z', (if z' ∉ S then (if z = z' then 0 else c) else 0) =
      x * (N - m) / (N - 1) := by
    have : ∀ z, ∑ S, (if z ∈ S then P z S else 0) * ∑ z', (if z' ∉ S then (if z = z' then 0 else c) else 0) =
        hit (P z) z * ((N - m) * c) := by
      intro z
      rw [hit, sum_mul]
      refine sum_congr rfl fun S _ => ?_
      by_cases hz : z ∈ S
      · by_cases h0 : P z S = 0
        · simp [h0]
        · have h4 : ∑ z', (if z' ∉ S then (if z = z' then 0 else c) else 0) = ∑ z', if z' ∉ S then c else 0 := by
            refine sum_congr rfl fun z' _ => ?_
            by_cases hz' : z' ∈ S
            · simp [hz']
            · have : z ≠ z' := fun e => hz' (e ▸ hz)
              simp [hz', this]
          rw [h4, sum_ite_not_mem, sum_const, sum_const, hm z S h0, card_univ, nsmul_eq_mul, nsmul_eq_mul]
          ring
      · simp [hz]
    rw [sum_congr rfl fun z _ => this z, ← sum_mul, hxs, hc]
    field_simp
  -- the average of `p₀`
  have h2 : ∑ z', ∑ S, (if z' ∉ S then P z' S else 0) * ∑ z, (if z ∈ S then (if z = z' then 0 else c) else 0) =
      m * (1 - x) / (N - 1) := by
    have : ∀ z', ∑ S, (if z' ∉ S then P z' S else 0) * ∑ z, (if z ∈ S then (if z = z' then 0 else c) else 0) =
        (1 - hit (P z') z') * (m * c) := by
      intro z'
      rw [← sum_not_mem_eq (hP z'), sum_mul]
      refine sum_congr rfl fun S _ => ?_
      by_cases hz : z' ∈ S
      · simp [hz]
      · by_cases h0 : P z' S = 0
        · simp [h0]
        · have h4 : ∑ z, (if z ∈ S then (if z = z' then 0 else c) else 0) = ∑ z ∈ S, c := by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            refine sum_congr rfl fun z hz' => ?_
            have : z ≠ z' := fun e => hz (e ▸ hz')
            simp [this]
          rw [h4, sum_const, hm z' S h0, nsmul_eq_mul]
    rw [sum_congr rfl fun z _ => this z, ← sum_mul, sum_sub_distrib, hxs, sum_const, card_univ, nsmul_eq_mul, ← hNdef, hc]
    field_simp
  rw [h1, h2] at key
  exact key

/-- For pure `ε`-differential privacy the bound is `x ≤ e^ε κ / (1 - κ + e^ε κ)`. -/
theorem replace_ext_le_pure {ε : ℝ} (hε : 0 ≤ ε) {π : Z → ℝ} (hπ : IsLaw π) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z))
    (h : ∀ z z', CurveLE (approxCurve ε 0) (P z) (P z')) {κ : ℝ} (hκ1 : κ ≤ 1) (hκ : ∀ z S, P z S ≠ 0 → ∑ y ∈ S, π y ≤ κ) :
    ∑ z, π z * hit (P z) z ≤ Real.exp ε * κ / (1 - κ + Real.exp ε * κ) := by
  have hT := isTradeoff_approxCurve (δ := 0) hε le_rfl zero_le_one
  have key := replace_ext_le hT.concave hT.monotoneOn hπ hP h hκ1 hκ
  have hκ0 := kappa_nonneg hπ hP hκ
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h1 : approxCurve ε 0 (κ * (1 - ∑ z, π z * hit (P z) z)) ≤
      Real.exp ε * (κ * (1 - ∑ z, π z * hit (P z) z)) + 0 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 := key.trans h1
  have hpos : 0 < 1 - κ + Real.exp ε * κ := by nlinarith
  rw [le_div_iff₀ hpos]
  linarith

/-! ### Discoverable extraction -/

/-- The secret `z` is `(n, p)`-discoverable in the model `q`: `n` independent samples from `q` give `z` at least once with the
probability at least `p`. -/
def Discoverable (n : ℕ) (p : ℝ) (q : Z → ℝ) (z : Z) : Prop := p ≤ 1 - (1 - q z) ^ n

/-- The discoverable secrets are a list with at most `1 / q₀` entries, `q₀ = 1 - (1 - p) ^ (1 / n)`. -/
theorem card_discoverable_mul_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {q : Z → ℝ} (hq : IsLaw q) (S : Finset Z) (hS : ∀ z ∈ S, Discoverable n p q z) :
    (S.card : ℝ) * (1 - (1 - p) ^ (1 / (n : ℝ))) ≤ 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  calc (S.card : ℝ) * (1 - (1 - p) ^ (1 / (n : ℝ))) = ∑ _z ∈ S, (1 - (1 - p) ^ (1 / (n : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ S, q z := by
        refine sum_le_sum fun z hz => ?_
        have hq1 : q z ≤ 1 := by
          rw [← hq.2]; exact single_le_sum (fun y _ => hq.1 y) (mem_univ z)
        have h1 : (1 - q z) ^ n ≤ 1 - p := by have := hS z hz; unfold Discoverable at this; linarith
        have h0 : 0 ≤ 1 - q z := by linarith
        have h2 := Real.rpow_le_rpow (pow_nonneg h0 n) h1 (by positivity : 0 ≤ 1 / (n : ℝ))
        rw [one_div, Real.pow_rpow_inv_natCast h0 hn.ne'] at h2
        rw [one_div]
        linarith
    _ ≤ ∑ z, q z := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hq.1 y
    _ = 1 := hq.2

/-- Each list with at most `1 / q₀` entries is the set of the discoverable secrets of a model: the uniform law on the list. -/
theorem discoverable_uniform {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (S : Finset Z) (hS : S.Nonempty)
    (hcard : (S.card : ℝ) * (1 - (1 - p) ^ (1 / (n : ℝ))) ≤ 1) :
    ∀ z ∈ S, Discoverable n p (fun y => if y ∈ S then 1 / (S.card : ℝ) else 0) z := by
  intro z hz
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hc0 : (0 : ℝ) < S.card := by linarith
  have h0 : 0 ≤ 1 - 1 / (S.card : ℝ) := by
    rw [sub_nonneg, div_le_one hc0]; exact hc
  have h1 : 1 - 1 / (S.card : ℝ) ≤ (1 - p) ^ (1 / (n : ℝ)) := by
    have : 1 - (1 - p) ^ (1 / (n : ℝ)) ≤ 1 / (S.card : ℝ) := by
      rw [le_div_iff₀ hc0]; linarith
    linarith
  have h2 := pow_le_pow_left₀ h0 h1 n
  rw [one_div (n : ℝ), Real.rpow_inv_natCast_pow (by linarith) hn.ne'] at h2
  simp only [Discoverable, hz, ite_true]
  linarith

end Extraction

end DPLean
