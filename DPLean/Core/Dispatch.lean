import DPLean.Core.Grouping

/-!
# Dispatch: how a split of the records meets a grouping

Many mechanisms split the records into blocks with a map `π : ι → B`:

* PATE: block = teacher;
* a pipeline with stages on disjoint data: block = stage.

The cost for a group depends on how many blocks the group touches (its *spread*).

* `Grouping.AlignedWith`: each group is inside one block (spread 1).
* `aligned_const_of_linked`: a split that is aligned with two groupings is constant
  on each connected component of the two groupings. For crossed groupings with a
  connected structure this forces a single block.
* `ReadsOnly`: a map that reads only the records of a set. A group that does not
  touch the set does not change the output.
* `card_roundRobin_le`: a round-robin split puts at most `⌈T / n⌉` of `T` consecutive
  items in each of `n` blocks.
-/

open Finset

namespace DPLean

variable {ι : Type*} {U : Type*} {U₁ : Type*} {U₂ : Type*} {B : Type*}

namespace Grouping

/-- The split `π` is aligned with the grouping `G`: all records of a group are in the
same block. -/
def AlignedWith (G : Grouping ι U) (π : ι → B) : Prop :=
  ∀ u i i', G.mem i u → G.mem i' u → π i = π i'

/-- The blocks that group `u` touches. -/
def touched (G : Grouping ι U) (π : ι → B) (u : U) : Set B := π '' G.records u

/-- A group of an aligned grouping touches at most one block. -/
theorem AlignedWith.touched_subsingleton {G : Grouping ι U} {π : ι → B}
    (h : G.AlignedWith π) (u : U) : (G.touched π u).Subsingleton := by
  rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩
  exact h u i i' hi hi'

/-- Two records share a group of `G`. -/
def Shares (G : Grouping ι U) (i i' : ι) : Prop := ∃ u, G.mem i u ∧ G.mem i' u

/-- Two records are linked by a chain of shared groups of `G₁` or `G₂`. -/
def Linked (G₁ : Grouping ι U₁) (G₂ : Grouping ι U₂) : ι → ι → Prop :=
  Relation.ReflTransGen fun i i' => G₁.Shares i i' ∨ G₂.Shares i i'

/-- **A split aligned with two groupings is constant on linked records.** -/
theorem aligned_const_of_linked {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} {π : ι → B}
    (h₁ : G₁.AlignedWith π) (h₂ : G₂.AlignedWith π) {i i' : ι} (h : Linked G₁ G₂ i i') :
    π i = π i' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨u, ha, hb⟩ | ⟨u, ha, hb⟩
    · exact ih.trans (h₁ u _ _ ha hb)
    · exact ih.trans (h₂ u _ _ ha hb)

/-- **No joint alignment for connected crossed groupings.** If all records are linked,
a split aligned with both groupings puts all records in one block. -/
theorem aligned_const_of_connected {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} {π : ι → B}
    (h₁ : G₁.AlignedWith π) (h₂ : G₂.AlignedWith π) (hconn : ∀ i i', Linked G₁ G₂ i i')
    (i i' : ι) : π i = π i' :=
  aligned_const_of_linked h₁ h₂ (hconn i i')

end Grouping

/-! ### Maps that read only a part of the data -/

/-- `F` reads only the records in `S`: two data sets that agree on `S` give the same
output. -/
def ReadsOnly {α : ι → Type*} {X : Type*} (S : Set ι) (F : (∀ i, α i) → X) : Prop :=
  ∀ D D' : ∀ i, α i, (∀ i ∈ S, D i = D' i) → F D = F D'

/-- If `F` reads only `S` and the two data sets agree outside a group that does not
meet `S`, the outputs are equal. -/
theorem ReadsOnly.eq_of_disjoint {α : ι → Type*} {X : Type*} {S : Set ι}
    {F : (∀ i, α i) → X} (hF : ReadsOnly S F) (G : Grouping ι U) (u : U)
    (hdisj : ∀ i ∈ S, ¬ G.mem i u) {D D' : ∀ i, α i} (h : ∀ i, ¬ G.mem i u → D i = D' i) :
    F D = F D' :=
  hF D D' fun i hi => h i (hdisj i hi)

/-- The block `b` of the split `π`, as a set of records. -/
def block (π : ι → B) (b : B) : Set ι := {i | π i = b}

/-! ### Counting for round-robin splits -/

/-- **Round-robin count.** Among the `T` consecutive indices `o, o+1, ..., o+T-1`,
at most `⌈T / n⌉` have the remainder `i` modulo `n`. Here `i` is a remainder, so the
statement has content for `i < n` (for `i ≥ n` the count is zero). -/
theorem card_roundRobin_le (n T o i : ℕ) (hn : 0 < n) :
    ((range T).filter fun j => (o + j) % n = i).card ≤ (T + n - 1) / n := by
  -- `j ↦ j / n` is injective on the set and maps into `range ⌈T / n⌉`
  have h := Finset.card_le_card_of_injOn (s := (range T).filter fun j => (o + j) % n = i)
    (t := range ((T + n - 1) / n)) (fun j => j / n)
    ?maps ?inj
  · simpa using h
  case maps =>
    intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at hj ⊢
    -- `(j / n + 1) * n ≤ j + n ≤ T + n - 1`
    have hle : j / n + 1 ≤ (T + n - 1) / n := by
      rw [Nat.le_div_iff_mul_le hn, Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self j n
      omega
    omega
  case inj =>
    intro j hj j' hj' hdiv
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj hj'
    have hmod : j % n = j' % n := by
      have : o + j ≡ o + j' [MOD n] := by
        unfold Nat.ModEq; rw [hj.2, hj'.2]
      exact Nat.ModEq.add_left_cancel' o this
    simp only at hdiv
    rw [← Nat.mod_add_div j n, ← Nat.mod_add_div j' n, hmod, hdiv]


/-- A set `S` of blocks gets at most `|S| * ⌈T / n⌉` of the `T` items. -/
theorem card_roundRobin_set_le (n T o : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    ((range T).filter fun j => (o + j) % n ∈ S).card ≤ S.card * ((T + n - 1) / n) := by
  calc ((range T).filter fun j => (o + j) % n ∈ S).card
      ≤ (S.biUnion fun s => (range T).filter fun j => (o + j) % n = s).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [mem_filter, mem_biUnion] at hj ⊢
        exact ⟨_, hj.2, hj.1, rfl⟩
    _ ≤ ∑ s ∈ S, ((range T).filter fun j => (o + j) % n = s).card := Finset.card_biUnion_le
    _ ≤ S.card * ((T + n - 1) / n) := by
        have := Finset.sum_le_card_nsmul S _ ((T + n - 1) / n)
          (fun s _ => card_roundRobin_le n T o s hn)
        simpa using this


/-- With a uniform offset, each item lands in a fixed set `S ⊆ {0, ..., n-1}` of blocks
for exactly `|S|` of the `n` offsets. -/
theorem card_offsets_mem (n j : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : ∀ s ∈ S, s < n) :
    ((range n).filter fun o => (o + j) % n ∈ S).card = S.card := by
  -- `j = r + m` with `r = j % n < n` and `m = n * (j / n)`
  have hr : j % n < n := Nat.mod_lt j hn
  have hj : j % n + n * (j / n) = j := Nat.mod_add_div j n
  -- adding `j` and then `n - j % n` adds a multiple of `n`
  have back : ∀ s, ((s + (n - j % n)) % n + j) % n = s % n := by
    intro s
    rw [Nat.mod_add_mod]
    have : s + (n - j % n) + j = s + n * (j / n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      generalize j % n = r at hr hj ⊢
      generalize n * (j / n) = m at hj ⊢
      omega
    rw [this, Nat.add_mul_mod_self_left]
  have fwd : ∀ o, ((o + j) % n + (n - j % n)) % n = o % n := by
    intro o
    rw [Nat.mod_add_mod]
    have : o + j + (n - j % n) = o + n * (j / n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      generalize j % n = r at hr hj ⊢
      generalize n * (j / n) = m at hj ⊢
      omega
    rw [this, Nat.add_mul_mod_self_left]
  refine Finset.card_nbij' (fun o => (o + j) % n) (fun s => (s + (n - j % n)) % n)
    ?_ ?_ ?_ ?_
  · intro o ho
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ho
    exact ho.2
  · intro s hs
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_coe] at hs ⊢
    exact ⟨Nat.mod_lt _ hn, by rw [back, Nat.mod_eq_of_lt (hS s hs)]; exact hs⟩
  · intro o ho
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ho
    simp only
    rw [fwd, Nat.mod_eq_of_lt ho.1]
  · intro s hs
    simp only [mem_coe] at hs
    simp only
    rw [back, Nat.mod_eq_of_lt (hS s hs)]

end DPLean
