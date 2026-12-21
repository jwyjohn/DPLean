import DPLean.Core.Indist

/-!
# Groupings, adjacency and the transfer theorem

A *data set* is a function `D : ∀ i, α i` on a fixed index type `ι` of records.
The index type and the membership of records in groups are public and fixed.
(This is the "fixed graph" or "structure is public" setting.)
An index `i` can be a whole record, or one cell of a record (for example its label).

A *grouping* `G : Grouping ι U` says which records belong to which group `u : U`.
A record can belong to zero, one or many groups, so a grouping can be a partition
(user-level with one user per record) or a cover (several users per record).

Two data sets are `G`-adjacent when they agree outside one group.
A *record relation* `r` restricts how one record can change (replace, zero-out,
label change, ...).

The main result is `Grouping.transfer`: a guarantee for `G`-adjacent data sets gives
a guarantee for every pair of data sets, with a parameter that depends on the number
of groups needed to cover the records that differ.
-/

namespace DPLean

/-- A grouping of the records `ι` into groups `U`. `mem i u` says that record `i`
belongs to group `u`. -/
structure Grouping (ι : Type*) (U : Type*) where
  /-- Record `i` belongs to group `u`. -/
  mem : ι → U → Prop

/-- A record relation: the allowed changes of one record. -/
abbrev RecRel {ι : Type*} (α : ι → Type*) := ∀ i, α i → α i → Prop

namespace RecRel

variable {ι : Type*} {α : ι → Type*}

/-- Replace adjacency: a record can change to any value. -/
def replace : RecRel α := fun _ _ _ => True

/-- Zero-out adjacency: a record stays the same, or one of the two values is the
null value `z i`.

This relation is *coordinatewise*: in one group, one record can go to the null value
while a different record comes from the null value. So it is larger than "remove the
whole group" (`Grouping.AdjRemove`), and a guarantee for it is stronger. -/
def zeroOut (z : ∀ i, α i) : RecRel α := fun i a b => a = b ∨ a = z i ∨ b = z i

/-- A record relation is reflexive. -/
def IsRefl (r : RecRel α) : Prop := ∀ i a, r i a a

/-- A record relation is symmetric. -/
def IsSymm (r : RecRel α) : Prop := ∀ i a b, r i a b → r i b a

theorem replace_isRefl : (replace : RecRel α).IsRefl := fun _ _ => trivial

theorem zeroOut_isRefl (z : ∀ i, α i) : (zeroOut z).IsRefl := fun _ _ => Or.inl rfl

theorem replace_isSymm : (replace : RecRel α).IsSymm := fun _ _ _ _ => trivial

theorem zeroOut_isSymm (z : ∀ i, α i) : (zeroOut z).IsSymm := fun _ _ _ h =>
  h.elim (fun h => Or.inl h.symm) fun h => h.elim (fun h => Or.inr (Or.inr h))
    fun h => Or.inr (Or.inl h)

end RecRel

namespace Grouping

variable {ι : Type*} {U : Type*} {α : ι → Type*}

/-- The set of records of group `u`. -/
def records (G : Grouping ι U) (u : U) : Set ι := {i | G.mem i u}

@[simp] theorem mem_records {G : Grouping ι U} {u : U} {i : ι} : i ∈ G.records u ↔ G.mem i u :=
  Iff.rfl

/-- `D` and `D'` are `G`-adjacent for the record relation `r`: all records are
`r`-related, and the two data sets agree outside one group `u`. -/
def Adj (G : Grouping ι U) (r : RecRel α) (D D' : ∀ i, α i) : Prop :=
  ∃ u, (∀ i, r i (D i) (D' i)) ∧ ∀ i, ¬ G.mem i u → D i = D' i

/-- Adjacency for a smaller record relation implies adjacency for a larger one. -/
theorem Adj.mono_rel {G : Grouping ι U} {r r' : RecRel α} (h : ∀ i a b, r i a b → r' i a b)
    {D D' : ∀ i, α i} (hadj : G.Adj r D D') : G.Adj r' D D' := by
  obtain ⟨u, h1, h2⟩ := hadj
  exact ⟨u, fun i => h i _ _ (h1 i), h2⟩

/-- Group adjacency for a symmetric record relation is symmetric. So `DP` for it is the
usual two-sided definition (`DP.symIndist`). -/
theorem Adj.symm {G : Grouping ι U} {r : RecRel α} (hr : r.IsSymm) {D D' : ∀ i, α i}
    (h : G.Adj r D D') : G.Adj r D' D := by
  obtain ⟨u, h1, h2⟩ := h
  exact ⟨u, fun i => hr i _ _ (h1 i), fun i hi => (h2 i hi).symm⟩

/-- Whole-group removal: `D'` is `D` with all records of one group `u` set to the null
value, or the reverse. This is the add/remove adjacency of user-level DP. -/
def AdjRemove (G : Grouping ι U) (z : ∀ i, α i) (D D' : ∀ i, α i) : Prop :=
  ∃ u, (∀ i, ¬ G.mem i u → D i = D' i) ∧
    ((∀ i, G.mem i u → D' i = z i) ∨ (∀ i, G.mem i u → D i = z i))

/-- Whole-group removal is a special case of zero-out adjacency. So a guarantee for
zero-out adjacency gives the guarantee for whole-group removal. -/
theorem AdjRemove.adj_zeroOut {G : Grouping ι U} {z : ∀ i, α i} {D D' : ∀ i, α i}
    (h : G.AdjRemove z D D') : G.Adj (RecRel.zeroOut z) D D' := by
  classical
  obtain ⟨u, hout, hin⟩ := h
  refine ⟨u, fun i => ?_, hout⟩
  by_cases hi : G.mem i u
  · rcases hin with h | h
    · exact Or.inr (Or.inr (h i hi))
    · exact Or.inr (Or.inl (h i hi))
  · exact Or.inl (hout i hi)

/-- The record-level grouping: each record is its own group. -/
def record (ι : Type*) : Grouping ι ι := ⟨fun i u => i = u⟩

/-- The grouping given by a key function, for example the user id of a record.
This grouping is a partition. -/
def ofFun (g : ι → U) : Grouping ι U := ⟨fun i u => g i = u⟩

/-- The grouping given by a set of groups for each record (a cover: one record can
belong to several groups). -/
def ofSets (A : ι → Set U) : Grouping ι U := ⟨fun i u => u ∈ A i⟩

@[simp] theorem record_mem {i u : ι} : (record ι).mem i u ↔ i = u := Iff.rfl

@[simp] theorem ofFun_mem {g : ι → U} {i : ι} {u : U} : (ofFun g).mem i u ↔ g i = u := Iff.rfl

@[simp] theorem ofSets_mem {A : ι → Set U} {i : ι} {u : U} : (ofSets A).mem i u ↔ u ∈ A i :=
  Iff.rfl

/-! ### The transfer theorem -/

/-- **Transfer theorem (cover number).**
Let `F` be `p`-private for `G`-adjacent data sets. Let `D` and `D'` be two data sets
whose records are `r`-related, and let the list of groups `us` cover all records on
which `D` and `D'` differ. Then `F D` and `F D'` are `p ^ us.length`-close.

The space `X` can be a space of measures (group privacy) or a metric space
(sensitivity). -/
theorem transfer {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {p : Par} {F : (∀ i, α i) → X}
    (hF : Private (G.Adj r) p F) (us : List U) :
    ∀ {D D' : ∀ i, α i}, (∀ i, r i (D i) (D' i)) →
      (∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) →
      IndistSpace.close (p ^ us.length) (F D) (F D') := by
  classical
  induction us with
  | nil =>
    intro D D' _ hcov
    have hDD : D = D' := by
      funext i
      by_contra hne
      obtain ⟨u, hu, _⟩ := hcov i hne
      simp at hu
    subst hDD
    simpa using IndistSpace.close_refl (Par := Par) (F D)
  | cons u us ih =>
    intro D D' hrel hcov
    -- the intermediate data set: take `D'` on group `u` and `D` elsewhere
    let D₁ : ∀ i, α i := fun i => if G.mem i u then D' i else D i
    have h1 : G.Adj r D D₁ := by
      refine ⟨u, fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : G.mem i u
        · simpa [D₁, hi] using hrel i
        · simpa [D₁, hi] using hr i (D i)
      · simp [D₁, hi]
    have hrel₁ : ∀ i, r i (D₁ i) (D' i) := by
      intro i
      by_cases hi : G.mem i u
      · simpa [D₁, hi] using hr i (D' i)
      · simpa [D₁, hi] using hrel i
    have hcov₁ : ∀ i, D₁ i ≠ D' i → ∃ u' ∈ us, G.mem i u' := by
      intro i hne
      by_cases hi : G.mem i u
      · exact absurd (by simp [D₁, hi]) hne
      · have hne' : D i ≠ D' i := by simpa [D₁, hi] using hne
        obtain ⟨u', hu', hmem⟩ := hcov i hne'
        rcases List.mem_cons.mp hu' with rfl | hu'
        · exact absurd hmem hi
        · exact ⟨u', hu', hmem⟩
    have step1 := hF h1
    have step2 := ih hrel₁ hcov₁
    have := IndistSpace.close_trans step1 step2
    rwa [List.length_cons, pow_succ]

/-! ### Nested groupings -/

variable {U₁ : Type*} {U₂ : Type*}

/-- `G₁` refines `G₂`: each group of `G₁` is inside a group of `G₂`.
Example: records refine users, and users refine organizations. -/
def Refines (G₁ : Grouping ι U₁) (G₂ : Grouping ι U₂) : Prop :=
  ∀ u₁, ∃ u₂, ∀ i, G₁.mem i u₁ → G₂.mem i u₂

/-- Adjacency for the fine grouping implies adjacency for the coarse grouping. -/
theorem Adj.of_refines {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} (h : G₁.Refines G₂)
    {r : RecRel α} {D D' : ∀ i, α i} (hadj : G₁.Adj r D D') : G₂.Adj r D D' := by
  obtain ⟨u₁, h1, h2⟩ := hadj
  obtain ⟨u₂, hu⟩ := h u₁
  exact ⟨u₂, h1, fun i hi => h2 i fun hmem => hi (hu i hmem)⟩

/-- **Coarse implies fine.** A guarantee for the coarse grouping gives the same
guarantee for each finer grouping (cover number 1). -/
theorem private_of_refines {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} (h : G₁.Refines G₂) {r : RecRel α} {p : Par}
    {F : (∀ i, α i) → X} (hF : Private (G₂.Adj r) p F) : Private (G₁.Adj r) p F :=
  fun _ _ hadj => hF (hadj.of_refines h)

/-- Each group of `G₂` is covered by a list of `k` groups of `G₁`. -/
def CoveredBy (G₂ : Grouping ι U₂) (G₁ : Grouping ι U₁) (k : ℕ) : Prop :=
  ∀ u₂, ∃ us : List U₁, us.length = k ∧ ∀ i, G₂.mem i u₂ → ∃ u ∈ us, G₁.mem i u

/-- **Fine implies coarse, at a price.** If each coarse group is covered by `k` fine
groups, a `p` guarantee for the fine grouping gives a `p ^ k` guarantee for the coarse
grouping. -/
theorem private_of_coveredBy {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} {k : ℕ} (h : G₂.CoveredBy G₁ k)
    {r : RecRel α} (hr : r.IsRefl) {p : Par} {F : (∀ i, α i) → X}
    (hF : Private (G₁.Adj r) p F) : Private (G₂.Adj r) (p ^ k) F := by
  intro D D' hadj
  obtain ⟨u₂, h1, h2⟩ := hadj
  obtain ⟨us, hlen, hcov⟩ := h u₂
  have := transfer G₁ hr hF us h1 (fun i hne => hcov i (by
    by_contra hmem
    exact hne (h2 i hmem)))
  rwa [hlen] at this

/-- Each record is in some group. -/
def Covering (G : Grouping ι U) : Prop := ∀ i, ∃ u, G.mem i u

/-- The record-level grouping refines each covering grouping. -/
theorem record_refines {G : Grouping ι U} (h : G.Covering) : (record ι).Refines G := by
  intro i
  obtain ⟨u, hu⟩ := h i
  exact ⟨u, fun j hj => by rw [record_mem] at hj; subst hj; exact hu⟩

/-- A key function that factors through another gives a coarser partition. -/
theorem ofFun_refines_comp {V : Type*} (g : ι → U) (f : U → V) :
    (ofFun g).Refines (ofFun (f ∘ g)) := by
  intro u
  exact ⟨f u, fun i hi => by simp only [ofFun_mem] at hi ⊢; simp [hi]⟩

end Grouping

/-! ### Several groupings at once -/

/-- A family of groupings of the same records, with index type `J`.
Each grouping `j` has its own type of groups `U j`. -/
structure MultiGrouping (ι : Type*) (J : Type*) where
  /-- The type of groups of grouping `j`. -/
  U : J → Type*
  /-- The grouping with index `j`. -/
  grouping : (j : J) → Grouping ι (U j)

namespace MultiGrouping

variable {ι : Type*} {J : Type*} {α : ι → Type*}

/-- A group of some grouping of the family. -/
abbrev Group (𝒢 : MultiGrouping ι J) := Σ j, 𝒢.U j

/-- Record `i` is in the group `g`. -/
def memGroup (𝒢 : MultiGrouping ι J) (i : ι) (g : 𝒢.Group) : Prop := (𝒢.grouping g.1).mem i g.2

/-- The parameter of a cover: the product of the parameters of its groups
(the first group of the list is the innermost factor). -/
def coverParam {Par : Type*} [Monoid Par] (𝒢 : MultiGrouping ι J) (p : J → Par) :
    List 𝒢.Group → Par
  | [] => 1
  | g :: gs => coverParam 𝒢 p gs * p g.1

/-- `F` is private for all groupings of the family at the same time, with parameter
`p j` for grouping `j`. We call `p` the *budget vector*. -/
def MultiPrivate {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    (𝒢 : MultiGrouping ι J) (r : RecRel α) (p : J → Par) (F : (∀ i, α i) → X) : Prop :=
  ∀ j, Private ((𝒢.grouping j).Adj r) (p j) F

/-- **Transfer theorem for several groupings (weighted set cover).**
If `F` has budget vector `p`, then for each pair of data sets and each cover of the
records that differ by groups of any of the groupings, `F D` and `F D'` are close
with the product of the parameters of the cover. -/
theorem transfer {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    (𝒢 : MultiGrouping ι J) {r : RecRel α} (hr : r.IsRefl) {p : J → Par}
    {F : (∀ i, α i) → X} (hF : 𝒢.MultiPrivate r p F) (cover : List 𝒢.Group) :
    ∀ {D D' : ∀ i, α i}, (∀ i, r i (D i) (D' i)) →
      (∀ i, D i ≠ D' i → ∃ g ∈ cover, 𝒢.memGroup i g) →
      IndistSpace.close (𝒢.coverParam p cover) (F D) (F D') := by
  classical
  induction cover with
  | nil =>
    intro D D' _ hcov
    have hDD : D = D' := by
      funext i
      by_contra hne
      obtain ⟨g, hg, _⟩ := hcov i hne
      simp at hg
    subst hDD
    simpa [coverParam] using IndistSpace.close_refl (Par := Par) (F D)
  | cons g gs ih =>
    intro D D' hrel hcov
    -- the intermediate data set: take `D'` on group `g` and `D` elsewhere
    let D₁ : ∀ i, α i := fun i => if 𝒢.memGroup i g then D' i else D i
    have h1 : (𝒢.grouping g.1).Adj r D D₁ := by
      refine ⟨g.2, fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : 𝒢.memGroup i g
        · simpa [D₁, hi] using hrel i
        · simpa [D₁, hi] using hr i (D i)
      · have hi' : ¬ 𝒢.memGroup i g := hi
        simp [D₁, hi']
    have hrel₁ : ∀ i, r i (D₁ i) (D' i) := by
      intro i
      by_cases hi : 𝒢.memGroup i g
      · simpa [D₁, hi] using hr i (D' i)
      · simpa [D₁, hi] using hrel i
    have hcov₁ : ∀ i, D₁ i ≠ D' i → ∃ g' ∈ gs, 𝒢.memGroup i g' := by
      intro i hne
      by_cases hi : 𝒢.memGroup i g
      · exact absurd (by simp [D₁, hi]) hne
      · have hne' : D i ≠ D' i := by simpa [D₁, hi] using hne
        obtain ⟨g', hg', hmem⟩ := hcov i hne'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact absurd hmem hi
        · exact ⟨g', hg', hmem⟩
    have step1 := hF g.1 h1
    have step2 := ih hrel₁ hcov₁
    exact IndistSpace.close_trans step1 step2

/-- In a commutative parameter monoid the cover parameter is the product over the list. -/
theorem coverParam_eq_prod {Par : Type*} [CommMonoid Par] (𝒢 : MultiGrouping ι J)
    (p : J → Par) (cover : List 𝒢.Group) :
    𝒢.coverParam p cover = (cover.map fun g => p g.1).prod := by
  induction cover with
  | nil => rfl
  | cons g gs ih => simp [coverParam, ih, mul_comm]

end MultiGrouping

end DPLean
