import DPLean.PostTraining.Pate

/-!
# The split trade-off: load of one block and spread of a group

A split `π` sends each record to a block (a teacher or a stage). A group has the
records `R`.

* The **load** of a block is the number of records of the group in the block. With a
  small load, one block holds few records of the group.
* The **spread** is the number of blocks that hold a record of the group. A small
  spread is good for group-level DP: the group changes few teacher votes or stages.

`card_le_spread_mul_load` says `load × spread ≥ |R|`. So the two goals are in conflict.

* A sticky split (aligned with the grouping) has spread `1` and load `|R|`.
* A round-robin split over `n` blocks has load `⌈T / n⌉` and spread `min n T`.
  This is optimal up to rounding (`roundRobin_near_optimal`).
* `capped_split_sens_lower`: for each split with load at most `L` there is a teacher
  ensemble with record-level sensitivity `1` and group-level change at least `⌈|R| / L⌉`.
-/

open Finset

namespace DPLean.PostTraining

section Counting

variable {ι : Type*} {K : Type*} [DecidableEq K]

/-- **Load × spread ≥ size.** If each block holds at most `L` records of the group, the
group has at most `spread * L` records. -/
theorem card_le_spread_mul_load (R : Finset ι) (π : ι → K) {L : ℕ}
    (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) : R.card ≤ (R.image π).card * L := by
  rw [Nat.mul_comm]
  exact Finset.card_le_mul_card_image R L fun a _ => hL a

/-- A load cap `L` forces the spread to be at least `⌈|R| / L⌉`. -/
theorem spread_ge_ceil (R : Finset ι) (π : ι → K) {L : ℕ} (hL0 : 0 < L)
    (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) :
    (R.card + L - 1) / L ≤ (R.image π).card := by
  have h : R.card ≤ L * (R.image π).card := by
    rw [Nat.mul_comm]; exact card_le_spread_mul_load R π hL
  rw [Nat.div_le_iff_le_mul_add_pred hL0]
  omega

/-- A spread cap `τ` forces the load to be at least `⌈|R| / τ⌉`: each bound `L` on the
loads satisfies `⌈|R| / τ⌉ ≤ L`. -/
theorem load_ge_ceil (R : Finset ι) (π : ι → K) {τ : ℕ} (hτ0 : 0 < τ)
    (hτ : (R.image π).card ≤ τ) {L : ℕ} (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) :
    (R.card + τ - 1) / τ ≤ L := by
  have h2 : R.card ≤ τ * L :=
    (card_le_spread_mul_load R π hL).trans (Nat.mul_le_mul_right L hτ)
  rw [Nat.div_le_iff_le_mul_add_pred hτ0]
  omega

/-- A sticky split (all records of the group in one block) has spread at most `1`. -/
theorem sticky_spread (R : Finset ι) (π : ι → K) (h : ∀ i ∈ R, ∀ i' ∈ R, π i = π i') :
    (R.image π).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_image] at ha hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨i', hi', rfl⟩ := hb
  exact h i hi i' hi'

end Counting

/-! ### Round-robin splits -/

/-- **Spread of round-robin.** `T` consecutive records over `n` blocks touch exactly
`min n T` blocks. -/
theorem roundRobin_spread {n : ℕ} (hn : 0 < n) (T o : ℕ) :
    ((range T).image fun j => (o + j) % n).card = min n T := by
  rcases le_or_gt n T with h | h
  · rw [min_eq_left h]
    -- the image is all of `range n`
    have himg : (range T).image (fun j => (o + j) % n) = range n := by
      ext ρ
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨j, -, rfl⟩
        exact Nat.mod_lt _ hn
      · intro hρ
        refine ⟨(ρ + (n - o % n)) % n, (Nat.mod_lt _ hn).trans_le h, ?_⟩
        rw [Nat.add_mod_mod]
        have ho := Nat.mod_add_div o n
        have hlt := Nat.mod_lt o hn
        have he : o + (ρ + (n - o % n)) = ρ + n * (o / n + 1) := by
          rw [Nat.mul_add, mul_one]; omega
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    rw [himg, card_range]
  · rw [min_eq_right h.le, card_image_of_injOn, card_range]
    -- the map is injective on `range T` since `T < n`
    intro j hj j' hj' he
    simp only [coe_range, Set.mem_Iio] at hj hj'
    have hm : j ≡ j' [MOD n] := Nat.ModEq.add_left_cancel' o he
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt (hj.trans h), Nat.mod_eq_of_lt (hj'.trans h)] at hm

/-- **Round-robin is optimal up to rounding.** Its load `⌈T / n⌉` and spread `min n T`
satisfy `load × spread ≤ T + n - 1`, and each split has `load × spread ≥ T`.

This is a bound on the product only. It does not say that round-robin has the smallest
spread for its load: for `T = 6` and `n = 4` it uses four blocks with load 2, and three
blocks are sufficient for this load. -/
theorem roundRobin_near_optimal {n : ℕ} (hn : 0 < n) (T : ℕ) :
    min n T * ((T + n - 1) / n) ≤ T + n - 1 := by
  rcases le_or_gt n T with h | h
  · rw [min_eq_left h]
    exact Nat.mul_div_le _ _
  · rw [min_eq_right h.le]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have h1 : (T + n - 1) / n ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hn]; omega
      calc T * ((T + n - 1) / n) ≤ T * 1 := Nat.mul_le_mul_left _ h1
        _ ≤ T + n - 1 := by omega

/-! ### The cost of a small load for group-level DP -/

section Lower

variable {ι : Type*} {K : Type*} [Fintype K] [DecidableEq K]

/-- The witness teacher ensemble: teacher `k` votes `true` iff some record of `R` in
block `k` is `true`. -/
private noncomputable def indVote (π : ι → K) (R : Finset ι) (k : K) (D : ι → Bool) : Bool :=
  by classical exact decide (∃ i ∈ R, π i = k ∧ D i = true)

/-- **The spread is the true group-level sensitivity in the worst case.** For each
split `π` and each group `R` there is a teacher ensemble (teacher `k` reads only block
`k`) whose aggregate has record-level sensitivity `1`, and two data sets that differ
only in `R` whose aggregates differ by exactly the spread of `R`.

`Sens … 1` reads: the record-level sensitivity is at most 1. The statement is about the
sensitivity of the aggregate, not about the privacy of a noisy output. -/
theorem pate_sens_lower (π : ι → K) (R : Finset ι) :
    ∃ vote : K → (ι → Bool) → Bool,
      (∀ k, ReadsOnly (α := fun _ : ι => Bool) (block π k) (vote k)) ∧
        Sens ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => Bool))) 1
          (pateAgg (α := fun _ : ι => Bool) vote fun b : Bool => if b then (1 : ℝ) else 0) ∧
        ∃ D D' : ι → Bool, (∀ i, i ∉ R → D i = D' i) ∧
          dist
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D)
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D')
            = (R.image π).card := by
  classical
  have hread : ∀ k, ReadsOnly (α := fun _ : ι => Bool) (block π k) (indVote π R k) := by
    intro k D D' hDD
    simp only [indVote, decide_eq_decide]
    exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun hk => by
      rw [hDD i hk]
  refine ⟨indVote π R, hread, ?_, fun _ => false, fun i => decide (i ∈ R), ?_, ?_⟩
  · have hs := pate_sens (Grouping.record ι) (RecRel.replace (α := fun _ : ι => Bool)) π
      (indVote π R) hread (fun b : Bool => if b then (1 : ℝ) else 0) (Δ₁ := 1) zero_le_one
      (by intro c c'; cases c <;> cases c' <;> norm_num) (τ := 1)
      (fun u => ⟨{π u}, by simp, fun i hi => by
        rw [show i = u from hi]; exact Finset.mem_singleton_self _⟩)
    rwa [Nat.cast_one, one_mul] at hs
  · intro i hi
    simp [hi]
  · have h0 : pateAgg (α := fun _ : ι => Bool) (indVote π R)
        (fun b : Bool => if b then (1 : ℝ) else 0) (fun _ => false) = 0 := by
      simp [pateAgg, indVote]
    have h1 : pateAgg (α := fun _ : ι => Bool) (indVote π R)
        (fun b : Bool => if b then (1 : ℝ) else 0) (fun i => decide (i ∈ R))
          = (R.image π).card := by
      calc ∑ k, (if indVote π R k (fun i => decide (i ∈ R)) then (1 : ℝ) else 0)
          = ∑ k, if k ∈ R.image π then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun k _ => by
              simp only [indVote, Finset.mem_image, decide_eq_true_eq]
              congr 1
              exact propext ⟨fun ⟨i, hi, hk, _⟩ => ⟨i, hi, hk⟩,
                fun ⟨i, hi, hk⟩ => ⟨i, hi, hk, hi⟩⟩
        _ = (R.image π).card := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h0, h1, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- **A load cap costs group-level sensitivity.** If each block holds at most `L`
records of the group `R`, there is a teacher ensemble with record-level sensitivity `1`
whose aggregate changes by at least `⌈|R| / L⌉` when the group changes. -/
theorem capped_split_sens_lower (π : ι → K) (R : Finset ι) {L : ℕ} (hL0 : 0 < L)
    (hL : ∀ k, (R.filter fun i => π i = k).card ≤ L) :
    ∃ vote : K → (ι → Bool) → Bool,
      (∀ k, ReadsOnly (α := fun _ : ι => Bool) (block π k) (vote k)) ∧
        Sens ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => Bool))) 1
          (pateAgg (α := fun _ : ι => Bool) vote fun b : Bool => if b then (1 : ℝ) else 0) ∧
        ∃ D D' : ι → Bool, (∀ i, i ∉ R → D i = D' i) ∧
          (((R.card + L - 1) / L : ℕ) : ℝ) ≤ dist
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D)
            (pateAgg (α := fun _ : ι => Bool) vote (fun b : Bool => if b then (1 : ℝ) else 0) D')
    := by
  obtain ⟨vote, hr, hs, D, D', hD, hdist⟩ := pate_sens_lower π R
  exact ⟨vote, hr, hs, D, D', hD, by
    rw [hdist]; exact Nat.cast_le.2 (spread_ge_ceil R π hL0 hL)⟩

end Lower

end DPLean.PostTraining
