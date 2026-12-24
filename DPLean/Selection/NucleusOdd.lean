import DPLean.Selection.Nucleus

/-!
# Nucleus (top-p) sampling with an odd number of candidates: when complete failure is possible

The setting is the setting of `DPLean.Selection.Nucleus`. A decoder has scaled scores in the box `[0, a]`. Two neighbouring
inputs change each score by at most `b`. The decoder keeps a nucleus of the softmax law for the target mass `π`. If two
neighbouring inputs have disjoint nuclei, an observer can tell the two inputs apart with certainty.

The even case is `DPLean.Selection.Nucleus`: there the sharp threshold is `nucleusThreshold b = e^b / (1 + e^b)`. This file treats
an odd number of candidates `V = 2 m + 1` with `m ≥ 1`. Write `E = e^b` and `T = e^a`. For two disjoint nuclei, the odds
`π / (1 - π)` of the target mass are at most

* `R₁ = m T E / (m T + E)` (`oddOddsOutside`), if at least one candidate is outside both nuclei;
* `R₂ = min (E, m T / (m + 1), m E² / (m + 1))` (`oddOddsCover`), if the two nuclei cover all candidates.

Two constructions give disjoint nuclei up to each of the two bounds.

With `R = max (R₁, R₂)` the threshold is `oddThreshold m a b = R / (1 + R)`.

Main results.

* `exists_disjoint_nuclei_odd_iff`: for `V = 2 m + 1`, `m ≥ 1` and `0 < b ≤ a`, neighbouring score vectors in the box with
  disjoint nuclei exist **if and only if** `π ≤ oddThreshold m a b`.
* `le_oddThreshold_of_disjoint`: the upper bound alone. `exists_disjoint_nuclei_of_le_oddThreshold`: the examples alone.
* `oddThreshold_le_nucleusThreshold`: the odd threshold is at most the even threshold.
* `oddThreshold_eq_nucleusThreshold_iff`: the two thresholds are equal if and only if `b ≥ log ((m + 1) / m)` and
  `a - b ≥ log ((m + 1) / m)`.
* `oddThreshold_one_log_two`, `oddThreshold_lt_nucleusThreshold_example`: for `V = 3` and `a = b = log 2` the odd threshold is
  `1 / 2`, and the even formula gives `2 / 3`.
* `not_disjoint_nuclei_of_card_eq_one`: for one candidate and `π > 0`, two nuclei are never disjoint.

Limits. `IsNucleus` allows each order inside ties, and the main theorem says that some nuclei `N`, `N'` are disjoint. For a fixed
tie rule the example at the boundary can fail. The theorem is a worst case over all score vectors in the box. It says when
complete failure is possible. It does not say that sampling is private above the threshold. For `π ≤ 0` both sides of the main
theorem are true for a trivial reason: the empty set is a nucleus.

Earlier work: the even case is `DPLean.Selection.Nucleus`. See the references there.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The threshold -/

/-- The largest odds `m T E / (m T + E)` if some candidate is outside both nuclei (`T = e^a`, `E = e^b`). -/
noncomputable def oddOddsOutside (m : ℕ) (a b : ℝ) : ℝ :=
  m * Real.exp a * Real.exp b / (m * Real.exp a + Real.exp b)

/-- The largest odds `min (E, m T / (m + 1), m E² / (m + 1))` if the two nuclei cover all `2 m + 1` candidates. -/
noncomputable def oddOddsCover (m : ℕ) (a b : ℝ) : ℝ :=
  min (Real.exp b) (min (m * Real.exp a / (m + 1)) (m * Real.exp b ^ 2 / (m + 1)))

/-- The threshold `R / (1 + R)` for `2 m + 1` candidates, with `R = max (R₁, R₂)`. -/
noncomputable def oddThreshold (m : ℕ) (a b : ℝ) : ℝ :=
  max (oddOddsOutside m a b) (oddOddsCover m a b) / (1 + max (oddOddsOutside m a b) (oddOddsCover m a b))

theorem oddOddsOutside_nonneg (m : ℕ) (a b : ℝ) : 0 ≤ oddOddsOutside m a b := by
  unfold oddOddsOutside
  positivity

theorem oddOddsOutside_lt (m : ℕ) (a b : ℝ) : oddOddsOutside m a b < Real.exp b := by
  have h := Real.exp_pos b
  rw [oddOddsOutside, div_lt_iff₀ (by positivity)]
  nlinarith

theorem oddOddsCover_le (m : ℕ) (a b : ℝ) : oddOddsCover m a b ≤ Real.exp b := min_le_left _ _

private theorem max_odds_nonneg (m : ℕ) (a b : ℝ) : 0 ≤ max (oddOddsOutside m a b) (oddOddsCover m a b) :=
  (oddOddsOutside_nonneg m a b).trans (le_max_left _ _)

theorem oddThreshold_nonneg (m : ℕ) (a b : ℝ) : 0 ≤ oddThreshold m a b := by
  have h := max_odds_nonneg m a b
  unfold oddThreshold
  positivity

/-- The threshold in terms of odds. -/
private theorem le_oddThreshold_iff {m : ℕ} {a b π : ℝ} :
    π ≤ oddThreshold m a b ↔ π ≤ max (oddOddsOutside m a b) (oddOddsCover m a b) * (1 - π) := by
  have h := max_odds_nonneg m a b
  rw [oddThreshold, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The odd threshold is at most the even threshold. -/
theorem oddThreshold_le_nucleusThreshold (m : ℕ) (a b : ℝ) : oddThreshold m a b ≤ nucleusThreshold b := by
  have h := max_odds_nonneg m a b
  have h1 : max (oddOddsOutside m a b) (oddOddsCover m a b) ≤ Real.exp b :=
    max_le (oddOddsOutside_lt m a b).le (oddOddsCover_le m a b)
  rw [oddThreshold, nucleusThreshold, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **When the even threshold stays sharp.** The two thresholds are equal if and only if `b` and `a - b` are both at least
`log ((m + 1) / m)`. -/
theorem oddThreshold_eq_nucleusThreshold_iff {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    oddThreshold m a b = nucleusThreshold b ↔
      Real.log (((m : ℝ) + 1) / m) ≤ b ∧ Real.log (((m : ℝ) + 1) / m) ≤ a - b := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := max_odds_nonneg m a b
  have hE := Real.exp_pos b
  have h1 : oddThreshold m a b = nucleusThreshold b ↔ Real.exp b ≤ oddOddsCover m a b := by
    have h2 : oddThreshold m a b = nucleusThreshold b ↔
        max (oddOddsOutside m a b) (oddOddsCover m a b) = Real.exp b := by
      rw [oddThreshold, nucleusThreshold, div_eq_div_iff (by positivity) (by positivity)]
      constructor <;> intro h <;> linarith
    rw [h2]
    constructor
    · intro h3
      rcases le_max_iff.1 h3.ge with h4 | h4
      · exact absurd h4 (not_le.2 (oddOddsOutside_lt m a b))
      · exact h4
    · intro h3
      exact le_antisymm (max_le (oddOddsOutside_lt m a b).le (oddOddsCover_le m a b)) (le_max_of_le_right h3)
  rw [h1, oddOddsCover, le_min_iff, le_min_iff, Real.log_le_iff_le_exp (by positivity),
    Real.log_le_iff_le_exp (by positivity), Real.exp_sub, div_le_div_iff₀ hm0 hE, div_le_iff₀ hm0,
    le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨-, h3, h4⟩
    refine ⟨le_of_mul_le_mul_left (a := Real.exp b) ?_ hE, ?_⟩ <;> linarith
  · rintro ⟨h3, h4⟩
    refine ⟨le_rfl, by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left h3 hE.le
    linarith

/-- For three candidates and `a = b = log 2` the threshold is `1 / 2`. -/
theorem oddThreshold_one_log_two : oddThreshold 1 (Real.log 2) (Real.log 2) = 1 / 2 := by
  have h : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  rw [oddThreshold, oddOddsOutside, oddOddsCover, h]
  norm_num

/-- For `b = log 2` the even formula gives `2 / 3`. -/
theorem nucleusThreshold_log_two : nucleusThreshold (Real.log 2) = 2 / 3 := by
  rw [nucleusThreshold, Real.exp_log (by norm_num)]
  norm_num

/-- The odd threshold can be strictly smaller than the even threshold. -/
theorem oddThreshold_lt_nucleusThreshold_example :
    oddThreshold 1 (Real.log 2) (Real.log 2) < nucleusThreshold (Real.log 2) := by
  rw [oddThreshold_one_log_two, nucleusThreshold_log_two]
  norm_num

/-! ### Masses and odds -/

/-- A set has softmax mass at least `π` if and only if its weight is large enough against the weight of its complement. -/
private theorem le_sum_softmax_iff [Nonempty ι] {s : ι → ℝ} {π : ℝ} {N : Finset ι} :
    π ≤ ∑ i ∈ N, softmax s i ↔ π * ∑ i ∈ Nᶜ, Real.exp (s i) ≤ (1 - π) * ∑ i ∈ N, Real.exp (s i) := by
  have hZ : 0 < ∑ j, Real.exp (s j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  simp only [softmax]
  rw [← sum_div, le_div_iff₀ hZ, ← sum_add_sum_compl N]
  constructor <;> intro h <;> linarith

/-- If all items of a set `G` are at least as probable as all other items, and `G` has mass at least `π`, then some nucleus is
inside `G`. -/
theorem exists_isNucleus_subset {p : ι → ℝ} {π : ℝ} {G : Finset ι} (htop : ∀ i ∈ G, ∀ j ∉ G, p j ≤ p i)
    (hG : π ≤ ∑ i ∈ G, p i) : ∃ N ⊆ G, IsNucleus p π N := by
  classical
  obtain ⟨N, hN, hmin⟩ := exists_min_image
    (univ.filter fun N : Finset ι => N ⊆ G ∧ (∀ i ∈ N, ∀ j ∉ N, p j ≤ p i) ∧ π ≤ ∑ i ∈ N, p i) card
    ⟨G, mem_filter.2 ⟨mem_univ _, Subset.rfl, htop, hG⟩⟩
  obtain ⟨-, hsub, htopN, hmass⟩ := mem_filter.1 hN
  refine ⟨N, hsub, htopN, hmass, fun i hi => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  -- remove the least probable item
  obtain ⟨l, hl, hlle⟩ := exists_min_image N p ⟨i, hi⟩
  have hmem : N.erase l ∈ univ.filter fun N : Finset ι =>
      N ⊆ G ∧ (∀ i ∈ N, ∀ j ∉ N, p j ≤ p i) ∧ π ≤ ∑ i ∈ N, p i := by
    refine mem_filter.2 ⟨mem_univ _, (erase_subset l N).trans hsub, fun x hx j hj => ?_, ?_⟩
    · have hxN := mem_of_mem_erase hx
      by_cases hjN : j ∈ N
      · have hjl : j = l := by
          by_contra hne
          exact hj (mem_erase.2 ⟨hne, hjN⟩)
        rw [hjl]
        exact hlle x hxN
      · exact htopN x hxN j hjN
    · have h1 := add_sum_erase N p hi
      have h2 := add_sum_erase N p hl
      have h3 := hlle i hi
      linarith
  have h4 := hmin _ hmem
  have h5 := card_erase_lt_of_mem hl
  omega

/-! ### The upper bound -/

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_exp_le {b : ℝ} {s s' : ι → ℝ} (h : ∀ i, |s i - s' i| ≤ b) (S : Finset ι) :
    ∑ i ∈ S, Real.exp (s i) ≤ Real.exp b * ∑ i ∈ S, Real.exp (s' i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h i)).2])

/-- The bound for the smaller nucleus `A`, if some candidate is outside both nuclei. The numbers `X` and `Y` are the weights of
the two nuclei. -/
private theorem odds_outside_aux {m : ℕ} {a b π X Y : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hX0 : 0 < X)
    (hXm : X ≤ m * Real.exp a) (hXY : X ≤ Y) (h : π * (Y / Real.exp b + 1) ≤ (1 - π) * X) :
    π ≤ oddOddsOutside m a b * (1 - π) := by
  have hE := Real.exp_pos b
  have hM : 0 < m * Real.exp a := hX0.trans_le hXm
  have hq : 0 < 1 - π := by linarith
  -- first replace `Y` by `X`
  have h1 : π * (X + Real.exp b) ≤ (1 - π) * (X * Real.exp b) := by
    have h2 : π * (X / Real.exp b + 1) ≤ (1 - π) * X :=
      (mul_le_mul_of_nonneg_left (by gcongr) hπ0.le).trans h
    have h3 := mul_le_mul_of_nonneg_right h2 hE.le
    have h4 : π * (X / Real.exp b + 1) * Real.exp b = π * (X + Real.exp b) := by field_simp
    linarith
  -- then replace `X` by its largest value
  have h5 : X * Real.exp b / (X + Real.exp b) ≤ oddOddsOutside m a b := by
    rw [oddOddsOutside, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hXm (mul_pos hE hE).le
    linarith
  have h6 : π ≤ X * Real.exp b / (X + Real.exp b) * (1 - π) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  exact h6.trans (mul_le_mul_of_nonneg_right h5 hq.le)

/-- The upper bound if the first nucleus is not larger than the second one. -/
private theorem upper_aux {m : ℕ} {a b π : ℝ} (hV : Fintype.card ι = 2 * m + 1) {s s' : ι → ℝ}
    (hadj : BoxAdj a b s s') {A B : Finset ι} (hA : IsNucleus (softmax s) π A) (hB : IsNucleus (softmax s') π B)
    (hd : Disjoint A B) (hAB : A.card ≤ B.card) (hπ0 : 0 < π) : π ≤ oddThreshold m a b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hE := Real.exp_pos b
  have hne : ∀ {t : ι → ℝ} {N : Finset ι}, IsNucleus (softmax t) π N → N.Nonempty := by
    intro t N hN
    by_contra h0
    have h1 := hN.2.1
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at h1
    linarith
  have hA0 := hne hA
  have hB0 := hne hB
  have hcard : A.card + B.card ≤ 2 * m + 1 := by
    rw [← card_union_of_disjoint hd, ← hV]
    exact card_le_univ _
  have hX0 : 0 < ∑ i ∈ A, Real.exp (s i) := sum_pos (fun i _ => Real.exp_pos _) hA0
  have hY0 : 0 < ∑ i ∈ B, Real.exp (s' i) := sum_pos (fun i _ => Real.exp_pos _) hB0
  have hBA : B ⊆ Aᶜ := fun i hi => mem_compl.2 (disjoint_right.1 hd hi)
  have hAcB : A ⊆ Bᶜ := fun i hi => mem_compl.2 (disjoint_left.1 hd hi)
  have mA := le_sum_softmax_iff.1 hA.2.1
  have mB := le_sum_softmax_iff.1 hB.2.1
  have hπ1 : π < 1 := by
    have h1 : 0 < ∑ i ∈ Aᶜ, Real.exp (s i) := sum_pos (fun i _ => Real.exp_pos _) (hB0.mono hBA)
    by_contra hcon
    have h2 := mul_pos hπ0 h1
    have h3 := mul_nonneg (sub_nonneg.2 (not_lt.1 hcon)) hX0.le
    linarith
  have hq : 0 < 1 - π := by linarith
  have hkm : (A.card : ℝ) ≤ m := by exact_mod_cast (by omega : A.card ≤ m)
  have hXA : ∑ i ∈ A, Real.exp (s i) ≤ A.card * Real.exp a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => Real.exp_le_exp.2 (hadj.1 i).2
  have hXm : ∑ i ∈ A, Real.exp (s i) ≤ m * Real.exp a :=
    hXA.trans (mul_le_mul_of_nonneg_right hkm (Real.exp_pos a).le)
  have hYB := sum_exp_le hadj.symm.2.2 B
  have hXB := sum_exp_le hadj.2.2 A
  rw [le_oddThreshold_iff]
  by_cases hr : ∃ c, c ∉ A ∧ c ∉ B
  · -- case 1: the candidate `c` is outside both nuclei
    obtain ⟨c, hcA, hcB⟩ := hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
    have hrest : ∀ {t : ι → ℝ} (_ : ∀ i, 0 ≤ t i ∧ t i ≤ a) {M N : Finset ι}, M ⊆ Nᶜ → c ∉ M → c ∉ N →
        ∑ i ∈ M, Real.exp (t i) + 1 ≤ ∑ i ∈ Nᶜ, Real.exp (t i) := by
      intro t ht M N hMN hM hN
      have h1 : ∑ i ∈ insert c M, Real.exp (t i) ≤ ∑ i ∈ Nᶜ, Real.exp (t i) :=
        sum_le_sum_of_subset_of_nonneg (insert_subset (mem_compl.2 hN) hMN) fun i _ _ => (Real.exp_pos _).le
      rw [sum_insert hM] at h1
      linarith [Real.one_le_exp (ht c).1]
    have o1 : π * ((∑ i ∈ B, Real.exp (s' i)) / Real.exp b + 1) ≤ (1 - π) * ∑ i ∈ A, Real.exp (s i) := by
      refine (mul_le_mul_of_nonneg_left ?_ hπ0.le).trans mA
      refine le_trans ?_ (hrest hadj.1 hBA hcB hcA)
      have := (div_le_iff₀' hE).2 hYB
      linarith
    have o2 : π * ((∑ i ∈ A, Real.exp (s i)) / Real.exp b + 1) ≤ (1 - π) * ∑ i ∈ B, Real.exp (s' i) := by
      refine (mul_le_mul_of_nonneg_left ?_ hπ0.le).trans mB
      refine le_trans ?_ (hrest hadj.2.1 hAcB hcA hcB)
      have := (div_le_iff₀' hE).2 hXB
      linarith
    rcases le_total (∑ i ∈ A, Real.exp (s i)) (∑ i ∈ B, Real.exp (s' i)) with hle | hle
    · exact odds_outside_aux hπ0 hπ1 hX0 hXm hle o1
    · exact odds_outside_aux hπ0 hπ1 hY0 (hle.trans hXm) hle o2
  · -- case 2: the two nuclei cover all candidates
    have hcov : Aᶜ = B := by
      refine Subset.antisymm (fun i hi => ?_) hBA
      by_contra hiB
      exact hr ⟨i, mem_compl.1 hi, hiB⟩
    have hcardB : m + 1 ≤ B.card := by
      have h1 := card_add_card_compl A
      rw [hcov, hV] at h1
      omega
    have hl : (m : ℝ) + 1 ≤ B.card := by exact_mod_cast hcardB
    have hW0 : 0 < ∑ i ∈ B, Real.exp (s i) := sum_pos (fun i _ => Real.exp_pos _) hB0
    rw [hcov] at mA
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
    -- a bound on the weight of `A` against the weight of `B` gives a bound on `π`
    have hconv : ∀ {C : ℝ}, (B.card : ℝ) * ∑ i ∈ A, Real.exp (s i) ≤ A.card * C * ∑ i ∈ B, Real.exp (s i) →
        0 ≤ C → π ≤ m * C / (m + 1) * (1 - π) := by
      intro C hC hC0
      have h1 : ((m : ℝ) + 1) * ∑ i ∈ A, Real.exp (s i) ≤ m * C * ∑ i ∈ B, Real.exp (s i) :=
        (mul_le_mul_of_nonneg_right hl hX0.le).trans (hC.trans (by gcongr))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hW0
      have h2 := mul_le_mul_of_nonneg_left h1 hq.le
      have h3 := mul_le_mul_of_nonneg_left mA (by positivity : (0 : ℝ) ≤ m + 1)
      linarith
    rw [← div_le_iff₀ hq, oddOddsCover, le_min_iff, le_min_iff, div_le_iff₀ hq, div_le_iff₀ hq, div_le_iff₀ hq]
    refine ⟨?_, hconv ?_ (Real.exp_pos a).le, hconv ?_ (by positivity)⟩
    · -- the bound of the even file
      by_contra hcon
      have h1 : nucleusThreshold b < π := by
        rw [nucleusThreshold, div_lt_iff₀ (by positivity)]
        linarith
      have h2 := nucleus_inter_nonempty hadj.2.2 h1 hA.2.1 hB.2.1
      rw [disjoint_iff_inter_eq_empty.1 hd] at h2
      exact not_nonempty_empty h2
    · -- the box bound
      have h1 : (B.card : ℝ) ≤ ∑ i ∈ B, Real.exp (s i) := by
        rw [card_eq_sum_ones, Nat.cast_sum]
        exact sum_le_sum fun i _ => by simpa using (hadj.1 i).1
      calc _ ≤ (∑ i ∈ B, Real.exp (s i)) * (A.card * Real.exp a) := mul_le_mul h1 hXA hX0.le hW0.le
        _ = _ := by ring
    · -- the ranking bound: `s i - s j ≤ 2 b` for `i` in `A` and `j` in `B`
      have h1 : ∀ i ∈ A, ∀ j ∈ B, Real.exp (s i) ≤ Real.exp b ^ 2 * Real.exp (s j) := by
        intro i hi j hj
        have h2 := hB.1 j hj i (disjoint_left.1 hd hi)
        have hZ : 0 < ∑ l, Real.exp (s' l) := sum_pos (fun l _ => Real.exp_pos _) univ_nonempty
        rw [softmax, softmax, div_le_div_iff_of_pos_right hZ, Real.exp_le_exp] at h2
        rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith [(abs_le.1 (hadj.2.2 i)).2, (abs_le.1 (hadj.2.2 j)).1]
      calc (B.card : ℝ) * ∑ i ∈ A, Real.exp (s i) = ∑ i ∈ A, ∑ _j ∈ B, Real.exp (s i) := by
            simp only [sum_const, nsmul_eq_mul, mul_sum]
        _ ≤ ∑ _i ∈ A, ∑ j ∈ B, Real.exp b ^ 2 * Real.exp (s j) :=
            sum_le_sum fun i hi => sum_le_sum fun j hj => h1 i hi j hj
        _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_sum]; ring

/-- **The upper bound.** For `2 m + 1` candidates: if two neighbouring score vectors in the box have disjoint nuclei for the
target mass `π`, then `π ≤ oddThreshold m a b`. -/
theorem le_oddThreshold_of_disjoint {m : ℕ} {a b π : ℝ} (hV : Fintype.card ι = 2 * m + 1) {s s' : ι → ℝ}
    (hadj : BoxAdj a b s s') {N N' : Finset ι} (hN : IsNucleus (softmax s) π N) (hN' : IsNucleus (softmax s') π N')
    (hd : Disjoint N N') : π ≤ oddThreshold m a b := by
  rcases le_or_gt π 0 with hπ | hπ
  · exact hπ.trans (oddThreshold_nonneg m a b)
  · rcases le_total N.card N'.card with h | h
    · exact upper_aux hV hadj hN hN' hd h hπ
    · exact upper_aux hV hadj.symm hN' hN hd.symm h hπ

/-! ### The examples -/

/-- The scores `x` on `G`, `y` on `H` and `0` on the other items. -/
private noncomputable def groupScore (G H : Finset ι) (x y : ℝ) (i : ι) : ℝ :=
  if i ∈ G then x else if i ∈ H then y else 0

omit [Fintype ι] in
private theorem sum_groupScore_left (G H : Finset ι) (x y : ℝ) :
    ∑ i ∈ G, Real.exp (groupScore G H x y i) = G.card * Real.exp x := by
  rw [sum_congr rfl fun i hi => by rw [groupScore, ite_eq_left hi], sum_const, nsmul_eq_mul]

omit [Fintype ι] in
private theorem sum_groupScore_right {G H : Finset ι} (hd : Disjoint G H) (x y : ℝ) :
    ∑ i ∈ H, Real.exp (groupScore G H x y i) = H.card * Real.exp y := by
  rw [sum_congr rfl fun i hi => by rw [groupScore, ite_eq_right (disjoint_right.1 hd hi), ite_eq_left hi], sum_const,
    nsmul_eq_mul]

/-- A group with the largest scores and enough weight contains a nucleus. -/
private theorem exists_nucleus_of_group [Nonempty ι] {s : ι → ℝ} {π : ℝ} {G : Finset ι}
    (htop : ∀ i ∈ G, ∀ j ∉ G, s j ≤ s i)
    (h : π * ∑ i ∈ Gᶜ, Real.exp (s i) ≤ (1 - π) * ∑ i ∈ G, Real.exp (s i)) :
    ∃ N ⊆ G, IsNucleus (softmax s) π N := by
  refine exists_isNucleus_subset (fun i hi j hj => ?_) (le_sum_softmax_iff.2 h)
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (htop i hi j hj))
    (sum_nonneg fun l _ => (Real.exp_pos _).le)

/-- Attainment of `R₁`: groups of sizes `m`, `m` and `1`. -/
private theorem attain_outside {m : ℕ} {a b π : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hV : Fintype.card ι = 2 * m + 1) (hπ : π ≤ oddOddsOutside m a b * (1 - π)) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι,
        IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧ Disjoint N N' := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨G, -, hG⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := m) (by rw [card_univ]; omega)
  obtain ⟨H, hHG, hH⟩ := exists_subset_card_eq (s := Gᶜ) (n := m) (by rw [card_compl]; omega)
  have hd : Disjoint G H := disjoint_of_subset_right hHG disjoint_compl_right
  -- one input: each of two disjoint groups of size `m` can have the large scores
  have key : ∀ {K L : Finset ι}, K.card = m → L.card = m → Disjoint K L →
      ∃ N ⊆ K, IsNucleus (softmax (groupScore K L a (a - b))) π N := by
    intro K L hK hL hKL
    refine exists_nucleus_of_group (fun i hi j hj => ?_) ?_
    · rw [groupScore, groupScore, ite_eq_left hi, ite_eq_right hj]
      split_ifs <;> linarith
    · have hLK : L ⊆ Kᶜ := fun i hi => mem_compl.2 (disjoint_right.1 hKL hi)
      have hrest : ∑ i ∈ Kᶜ \ L, Real.exp (groupScore K L a (a - b) i) = 1 := by
        have h1 : (Kᶜ \ L).card = 1 := by
          rw [card_sdiff_of_subset hLK, card_compl]
          omega
        rw [sum_congr rfl fun i hi => by
          rw [groupScore, ite_eq_right (mem_compl.1 (mem_sdiff.1 hi).1), ite_eq_right (mem_sdiff.1 hi).2, Real.exp_zero],
          sum_const, h1, one_smul]
      rw [← sum_sdiff hLK, hrest, sum_groupScore_right hKL, sum_groupScore_left, hK, hL, Real.exp_sub]
      have hE := Real.exp_pos b
      rw [oddOddsOutside, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hπ
      refine le_of_mul_le_mul_right ?_ hE
      have h2 : π * (1 + m * (Real.exp a / Real.exp b)) * Real.exp b = π * (m * Real.exp a + Real.exp b) := by
        field_simp
        ring
      linarith
  obtain ⟨N, hNG, hN⟩ := key hG hH hd
  obtain ⟨N', hNH, hN'⟩ := key hH hG hd.symm
  refine ⟨_, _, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, N, N', hN, hN',
    disjoint_of_subset_left hNG (disjoint_of_subset_right hNH hd)⟩
  · unfold groupScore
    split_ifs <;> constructor <;> linarith
  · unfold groupScore
    split_ifs <;> constructor <;> linarith
  · unfold groupScore
    by_cases h1 : i ∈ G
    · have h2 := disjoint_left.1 hd h1
      simp [h1, h2, abs_of_nonneg hb]
    · by_cases h2 : i ∈ H
      · simp [h1, h2, abs_of_nonneg hb]
      · simp [h1, h2, hb]

/-- Attainment of `R₂`: groups of sizes `m` and `m + 1`. If `u = 2 b`, the second input has a tie between the two groups; the
nucleus takes the second group first. -/
private theorem attain_cover {m : ℕ} (hm : 1 ≤ m) {a b π : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hπ1 : π ≤ 1)
    (hV : Fintype.card ι = 2 * m + 1) (hπ : π ≤ oddOddsCover m a b * (1 - π)) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι,
        IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧ Disjoint N N' := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 ≤ 1 - π := by linarith
  have hE := Real.exp_pos b
  obtain ⟨G, -, hG⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := m) (by rw [card_univ]; omega)
  have hGc : Gᶜ.card = m + 1 := by
    rw [card_compl]
    omega
  -- the score `u = min (a, 2 b, b + log ((m + 1) / m))`, defined by its exponential
  obtain ⟨u, hu⟩ : ∃ u, Real.exp u = oddOddsCover m a b * ((m + 1) / m) := by
    refine ⟨_, Real.exp_log ?_⟩
    unfold oddOddsCover
    positivity
  have hdiv : ∀ x : ℝ, m * x / (m + 1) * ((m + 1) / m) = x := fun x => by field_simp
  have hf : (1 : ℝ) ≤ (m + 1) / m := by
    rw [le_div_iff₀ hm0]
    linarith
  have hua : u ≤ a := by
    rw [← Real.exp_le_exp, hu, ← hdiv (Real.exp a)]
    gcongr
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hu2 : u ≤ 2 * b := by
    rw [← Real.exp_le_exp, hu, two_mul, Real.exp_add, ← sq, ← hdiv (Real.exp b ^ 2)]
    gcongr
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hbu : b ≤ u := by
    rw [← Real.exp_le_exp, hu, ← div_le_iff₀ (by positivity), oddOddsCover, le_min_iff, le_min_iff,
      div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), hdiv, hdiv]
    refine ⟨le_mul_of_one_le_right hE.le hf, Real.exp_le_exp.2 hba, ?_⟩
    have := Real.one_le_exp hb
    nlinarith
  obtain ⟨N, hNG, hN⟩ : ∃ N ⊆ G, IsNucleus (softmax (groupScore G Gᶜ u 0)) π N := by
    refine exists_nucleus_of_group (fun i hi j hj => ?_) ?_
    · rw [groupScore, groupScore, ite_eq_left hi, ite_eq_right hj]
      split_ifs <;> linarith
    · rw [sum_groupScore_right disjoint_compl_right, sum_groupScore_left, hG, hGc, hu, Real.exp_zero]
      have h1 : (m : ℝ) * (oddOddsCover m a b * ((m + 1) / m)) = (m + 1) * oddOddsCover m a b := by field_simp
      rw [h1]
      push_cast
      have := mul_le_mul_of_nonneg_left hπ (by positivity : (0 : ℝ) ≤ m + 1)
      linarith
  obtain ⟨N', hNH, hN'⟩ : ∃ N ⊆ Gᶜ, IsNucleus (softmax (groupScore G Gᶜ (u - b) b)) π N := by
    refine exists_nucleus_of_group (fun i hi j hj => ?_) ?_
    · rw [groupScore, groupScore, ite_eq_right (mem_compl.1 hi), ite_eq_left hi, ite_eq_left (by simpa using hj)]
      linarith
    · rw [compl_compl, sum_groupScore_right disjoint_compl_right, sum_groupScore_left, hG, hGc, Real.exp_sub, hu]
      have h1 : (m : ℝ) * (oddOddsCover m a b * ((m + 1) / m) / Real.exp b) =
          (m + 1) * (oddOddsCover m a b / Real.exp b) := by field_simp
      rw [h1]
      push_cast
      have h2 : oddOddsCover m a b / Real.exp b ≤ 1 := (div_le_one hE).2 (oddOddsCover_le m a b)
      have h3 : 0 ≤ oddOddsCover m a b / Real.exp b := by
        unfold oddOddsCover
        positivity
      have h4 : π * (oddOddsCover m a b / Real.exp b) ≤ (1 - π) * Real.exp b := by
        rcases le_or_gt π 0 with h0 | h0
        · exact (mul_nonpos_of_nonpos_of_nonneg h0 h3).trans (mul_nonneg hq hE.le)
        · calc _ ≤ π := mul_le_of_le_one_right h0.le h2
            _ ≤ _ := hπ
            _ ≤ Real.exp b * (1 - π) := mul_le_mul_of_nonneg_right (oddOddsCover_le m a b) hq
            _ = _ := mul_comm _ _
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ m + 1)
      linarith
  refine ⟨_, _, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, N, N', hN, hN',
    disjoint_of_subset_left hNG (disjoint_of_subset_right hNH disjoint_compl_right)⟩
  · unfold groupScore
    split_ifs <;> constructor <;> linarith
  · unfold groupScore
    split_ifs <;> constructor <;> linarith
  · unfold groupScore
    by_cases h1 : i ∈ G
    · simp [h1, abs_of_nonneg hb]
    · simp [h1, abs_of_nonneg hb]

/-- **The examples.** For `2 m + 1` candidates, `m ≥ 1`, `0 ≤ b ≤ a` and `π ≤ oddThreshold m a b`, there are neighbouring score
vectors in the box with disjoint nuclei. -/
theorem exists_disjoint_nuclei_of_le_oddThreshold {m : ℕ} (hm : 1 ≤ m) {a b π : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hV : Fintype.card ι = 2 * m + 1) (hπ : π ≤ oddThreshold m a b) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι,
        IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧ Disjoint N N' := by
  have hπ1 : π ≤ 1 := hπ.trans ((oddThreshold_le_nucleusThreshold m a b).trans (nucleusThreshold_lt_one b).le)
  rw [le_oddThreshold_iff] at hπ
  rcases max_choice (oddOddsOutside m a b) (oddOddsCover m a b) with h | h
  · rw [h] at hπ
    exact attain_outside hb hba hV hπ
  · rw [h] at hπ
    exact attain_cover hm hb hba hπ1 hV hπ

/-- **The sharp threshold for an odd number of candidates.** For `2 m + 1` candidates, `m ≥ 1` and `0 < b ≤ a`: there are
neighbouring score vectors in the box with disjoint nuclei if and only if `π ≤ oddThreshold m a b`. The case of interest is
`0 < π ≤ 1`. (For `π ≤ 0` both sides are true for a trivial reason: the empty set is a nucleus.) -/
theorem exists_disjoint_nuclei_odd_iff {m : ℕ} (hm : 1 ≤ m) {a b π : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hV : Fintype.card ι = 2 * m + 1) :
    (∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι,
        IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧ Disjoint N N') ↔ π ≤ oddThreshold m a b := by
  constructor
  · rintro ⟨s, s', hadj, N, N', hN, hN', hd⟩
    exact le_oddThreshold_of_disjoint hV hadj hN hN' hd
  · exact exists_disjoint_nuclei_of_le_oddThreshold hm hb.le hba hV

/-- **One candidate.** For one candidate and `π > 0`, two nuclei are never disjoint. The laws `p` and `p'` are arbitrary. -/
theorem not_disjoint_nuclei_of_card_eq_one (hV : Fintype.card ι = 1) {p p' : ι → ℝ} {π : ℝ} (hπ : 0 < π)
    {N N' : Finset ι} (hN : IsNucleus p π N) (hN' : IsNucleus p' π N') : ¬ Disjoint N N' := by
  have hne : ∀ {q : ι → ℝ} {M : Finset ι}, IsNucleus q π M → M.Nonempty := by
    intro q M hM
    by_contra h0
    have h1 := hM.2.1
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at h1
    linarith
  obtain ⟨x, hx⟩ := hne hN
  obtain ⟨y, hy⟩ := hne hN'
  have hxy : x = y := (Fintype.card_le_one_iff.1 hV.le) x y
  exact not_disjoint_iff.2 ⟨x, hx, hxy ▸ hy⟩

end DPLean
