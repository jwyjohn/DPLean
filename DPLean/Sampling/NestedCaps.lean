import DPLean.Core.Sensitivity

/-!
# Contribution caps for notes with three owners: patient, clinician, hospital

## The setting

A clinical note has three owners: a patient, a clinician and a hospital. Before a private release, a cap limits how
many notes of each owner are used. The question is how much the released sum changes when all notes of one owner are
removed (or added). The file has two algorithms.

**The greedy sum** (`NoteTable.greedy`, `NoteTable.cappedSum`). Each note `e` has an identifier in a linear order and a
weight. Sort the notes by decreasing weight. Resolve ties by the order of the identifiers. This order of the common notes
is the same before and after a removal (`NoteTable.Before`). The capacities are `r(p)` for the patient `p`, `s(d)` for the
clinician `d` and `h(x)` for the hospital `x`. They are called uniform if all owners of one kind have the same capacity.
Scan the list once. Accept a note exactly when the remaining capacities of its three owners are positive, and then decrease
each of the three by one. `F(E)` is the sum of the accepted weights of the data set `E`.

**Two passes** (`sequentialCaps`). First keep the first `r` notes of each patient in the order of the identifiers. In the
result, keep the first `s` notes of each clinician. Release the sum of the vectors of the selected notes.

The neighbouring data set has no notes of one owner; all other notes and weights are the same, and the algorithm runs
again on it. All statements are about the difference of the two results, so they are for add and for remove.

## The results

*Nested ownership: all notes of each clinician in `E` belong to one hospital* (`NoteTable.Nested`). The weights of the notes in
`E` are in `[0, C]`. The first three bounds are for arbitrary capacity functions.

* `NoteTable.nestedCaps_patient`: `0 ≤ F(E) - F(E - p) ≤ r(p) C`.
* `NoteTable.nestedCaps_hospital`: `0 ≤ F(E) - F(E - x) ≤ h(x) C`.
* `NoteTable.nestedCaps_clinician`: let the notes of the clinician `d` in `E` belong to the hospital `x`. Then
  `|F(E) - F(E - d)| ≤ min(s(d), h(x)) C`. The capacity `h(x)` is that of the hospital of this clinician.
* `NoteTable.patientChanges_exact`, `NoteTable.hospitalChanges_exact`, `NoteTable.clinicianChanges_exact`: fix positive uniform
  capacities `r`, `s`, `h` and `C ≥ 0`. Over all finite data sets with nested ownership, these endpoints are attained
  (`IsGreatest`, `IsLeast`). The two endpoints for a clinician are `min(s, h) C` and `-min(s, h) C`: the removal of a clinician
  can increase the sum.
* `NoteTable.signedSum_patient`, `NoteTable.signedSum_clinician`, `NoteTable.signedSum_hospital`: for signed weights in
  `[-C, C]`, use one greedy scan for the positive notes and a second scan, with fresh capacities, for the absolute values of
  the negative notes. The difference of the two sums changes by at most `r(p) C`, `2 min(s(d), h(x)) C` and `h(x) C`. These
  bounds need nested ownership and bounded weights only on `E`.
* `NoteTable.signedChanges_isGreatest`: for `C > 0` and positive uniform capacities, the three constants `r C`,
  `2 min(s, h) C` and `h C` are attained.
* `NoteTable.signedSum_sens`: the same bounds as statements `Sens` of the library, for uniform capacities. This theorem
  needs nested ownership and bounded weights for ALL identifiers of the table, because `Sens` is about all finite data sets
  from this table.

*Arbitrary ownership: a clinician can work in several hospitals.* All three capacities and all weights are `1`. The theorems
are about the removal of one PATIENT.

* `NoteTable.sevenNotes_change`: seven notes. The accepted sum is `5` with patient `0` and `2` without this patient. So the
  change is `3`. The patient has one note and the capacity `1`. (The theorem states the two accepted sets and the two sums.
  The difference and the number of notes of the patient are direct numerical evaluations.)
* `NoteTable.crossing_family`: for each `k` a data set with `3 k + 1` notes. The removed patient has ONE note, and the sum
  changes from `2 k + 1` to `k`. So the change is `k + 1`. No bound that depends only on the capacities, or only on the number
  of notes of the removed patient, is possible. Numerical example (not a separate theorem): `k = 170` gives `511` notes and
  the change `171`.
* `NoteTable.crossing_bound`, `NoteTable.crossingChanges_isGreatest`: among all data sets with exactly `n ≥ 1` notes and
  arbitrary ownership, the largest absolute change of the sum is `⌈n / 3⌉`. The set of these data sets includes the nested data
  sets. A data set in which the removed patient has one note attains the maximum.

*Two passes, patient cap and then clinician cap.* The vectors have norm at most `C`, with `C ≥ 0`. No condition on the
ownership.

* `sequentialCaps_patient`, `sequentialCaps_patient_norm`: the removal of a patient changes at most `2 r` selections (the
  symmetric difference), so the sum changes by at most `2 r C`.
* `sequentialCaps_clinician`, `sequentialCaps_clinician_norm`: let `N` be the number of notes of the clinician BEFORE the
  caps. The removal of the clinician changes at most `min(N, s) + 2 N` selections, so the sum changes by at most
  `(min(N, s) + 2 N) C`.
* `seqPatientChanges_isGreatest`, `seqClinicianChanges_isGreatest`: in each real normed space that is not trivial, for fixed
  `r, s ≥ 1` and `C ≥ 0`, the largest change for a patient is `2 r C`, and for each `N` the largest change for a clinician
  with `N` notes is `(min(N, s) + 2 N) C`.
* `seqClinician_unbounded`: let `C > 0`, `r, s ≥ 1`, and let the space be not trivial. Then the sensitivity for a clinician has
  no finite bound if `N` has no bound, although each clinician has at most `s` selected notes.

The upper bounds are for any two maps from notes to owners. So the reverse order of the passes exchanges the two roles.

## The proof

*Nested greedy sum.* Compare two scans of the same list whose remaining capacities differ by one unit. Until the first
different decision they do the same. At this note, of weight `w`, the scan with more capacity accepts and the other scan
rejects. After it, the second scan has the additional units, and all later weights are at most `w`. A joint induction over
the list proves three facts: one more unit for a patient, for a hospital, or for a clinician together with the
hospital of this clinician, changes the sum by an amount in `[0, M]`, where `M` bounds the weights. The important point:
when a hospital is full, the capacities of its clinicians have no effect. This uses that the ownership is nested. One
more unit for a clinician alone gives `w - z₁ - z₂` with `z₁, z₂ ∈ [0, w]`, so an amount in `[-M, M]`. The removal of an owner
is the same as the capacity zero. Add the unit steps. For a clinician, a capacity above `h` has no additional effect.

*Evaluation of the examples.* `NoteTable.accepted_eq_iff` describes the accepted set without a scan: it respects the
capacities, and each rejected note has an owner that earlier accepted notes fill.

*Arbitrary ownership.* The example is a chain. Note `3 i` blocks note `3 i + 1` through the clinician. Note `3 i + 1` blocks
note `3 i + 2` through the hospital and note `3 i + 3` through the patient. With the patient of note `0`, the notes `3 i` and
`3 i + 2` are accepted; without this patient, the notes `3 i + 1`. For the upper bound, let `x` and `y` be the numbers of notes
that are accepted only with and only without the patient. Each such note, except at most one, is blocked in the other
scan by an earlier note of the other kind, and each note blocks at most two. So `x ≤ 2 y + 1`, `y ≤ 2 x` and `x + y ≤ n`.

*Two passes.* If `A ⊆ B`, each note of `A` that is among the first `k` notes of `B` is also among the first `k` notes of `A`.
So `n` more notes give at most `n` more selected notes and displace at most `n` selected notes.

## Limits

* The bounds for the greedy sum are for one real number for each note. For a vector with `d` coordinates and one scan for
  each coordinate, the elementary bound for the Euclidean norm has an additional factor `√d` (a written argument, not in
  Lean). A bound on the norm of a gradient alone does not establish a bound without the dimension: different coordinates
  can select different notes.
* The two scans of the signed sum have separate capacities. So an owner can have twice the number of notes in the union.
  One scan that keeps both signs is a different algorithm.
* The set of accepted notes is a different output. A release of this set needs its own analysis (not in Lean).
* Each account of a clinician must be the protected unit. If one person has several accounts in several hospitals, the
  results are for one account.
* The attainment theorems use as many different owners as the example needs. They take the maximum over data sets whose
  identifiers and owners have types in the universe `Type`. The upper bounds are for all universes.
* The exact value `⌈n / 3⌉` is for unit capacities, unit weights and the removal of a patient. The file has no exact value for
  other capacities or weights without nested ownership.
* The file shows that this greedy algorithm fails for crossing ownership. It does not say that no other algorithm works.
* The weights are real numbers without rounding. The file has sensitivities only, no noise mechanism.

## Earlier work: PARTLY KNOWN

The sources are the referee report `reviews/codex_scan9_units_check.md`, Sections 1 and 4, and the audit report
`reviews/codex_scan10_lean_audit_d2.md`, Section 3.7. We did not read the papers for this file. The verdicts are those of the
reports.

*Greedy selection and signed sums.*

* The signed construction with two scans: PARTLY KNOWN. Bobocea and Smith, arXiv 2611.38585 (Theorem 4, Appendix A), prove
  monotonicity for graphs and use separate positive and negative scans for graph queries. They name the difficulty with
  hypergraphs.
* The greedy scan by decreasing weight: PARTLY KNOWN. Aden-Ali et al., arXiv 2611.33672 (Section 4, Algorithm 3, Theorem 4.2,
  Corollary 4.3), use decreasing edge weights, a consistent tie rule and remaining degree capacities, mainly for simple graphs.
  They give the extension to hypergraphs as an open problem. Their argument with alternating paths is the closest proof
  technique.
* The test of the capacities of all owners in one greedy pass: KNOWN as a procedure. Ganesh et al., arXiv 2503.03622
  (Algorithm 2), use it for data with several owners. They sort by the number of owners, and their privacy setting has a fixed
  attribution graph.
* Related: Jain, Smith and Wagaman, arXiv 2403.04630, compare degree tests in the original stream and in the projected stream.
  arXiv 1904.10210 is about maximum cardinality with nested capacities; the reports found no stability result there.
* NOT FOUND: the sensitivity bounds for three nested owners, the sharp constants `min(s, h) C` and `2 min(s, h) C` for a
  clinician, and the exact value `⌈n / 3⌉` for this greedy rule with arbitrary ownership.

*Instability of contribution bounds, and caps one after the other.*

* The instability of contribution bounds in general: PARTLY KNOWN. Hu, Ding and Dong, arXiv 2511.20125 (Section 4.2), keep the
  edges that are in the initial segment of both endpoints and give an example on a cycle with linear instability.
* The audit report names a submission with the title "Node-Private Learning from Multi-Attribution Data via Stable Contribution
  Bounding". It read the public abstract and the public discussion. The part that overlaps is the general warning: the
  abstract reports that exact contribution bounding can change the selected SET by a linear amount, also for degree two. It
  characterizes the problem by the number of selected examples that change after a removal, and it describes a selector with
  regularization and randomized rounding. The theorem here is about the scalar SUM: a large change of the selected set is
  possible with almost no change of the sum. NOT FOUND in the abstract and in the discussion: the constants for a clinician, the
  factor two for signed weights, the value `⌈n / 3⌉`, and the constants for the two passes. The full text is unchecked, so a
  larger overlap is possible.
* Related selection procedures: Cohen-Addad et al., arXiv 2507.23432 (Algorithm 1), and arXiv 2512.03238 (Section 7.2).
* NOT FOUND: the exact constants for the two passes, their attainment, and the difference between the two orders.
-/

open Finset

namespace DPLean

/-! ### Identifiers for the constructions -/

/-- Identifiers for the constructions: a group `g` and two indices `i`, `j`, in the lexicographic order. -/
@[ext] structure NoteId where
  /-- The group of notes. The groups come one after the other. -/
  g : ℕ
  /-- The index in the group. -/
  i : ℕ
  /-- The index in the block `i` of the group. -/
  j : ℕ
  deriving DecidableEq

namespace NoteId

/-- The lexicographic order of `(g, i, j)`. -/
instance : LinearOrder NoteId :=
  LinearOrder.lift' (fun x : NoteId => toLex (x.g, toLex (x.i, x.j))) fun x y h => by
    simpa [NoteId.ext_iff] using h

private theorem lt_iff {x y : NoteId} :
    x < y ↔ x.g < y.g ∨ x.g = y.g ∧ (x.i < y.i ∨ x.i = y.i ∧ x.j < y.j) := by
  change toLex (x.g, toLex (x.i, x.j)) < toLex (y.g, toLex (y.i, y.j)) ↔ _
  simp [Prod.Lex.toLex_lt_toLex]

/-- The notes `(g, i, j)` with `i < m` and `j < n`. -/
def block (g m n : ℕ) : Finset NoteId := (range m ×ˢ range n).image fun q => ⟨g, q.1, q.2⟩

private theorem mem_block {g m n : ℕ} {e : NoteId} : e ∈ block g m n ↔ e.g = g ∧ e.i < m ∧ e.j < n := by
  simp only [block, mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨e.i, e.j, h, rfl⟩

private theorem card_block (g m n : ℕ) : #(block g m n) = m * n := by
  rw [block, card_image_of_injective _ fun a b h => by simpa [Prod.ext_iff] using h]
  simp

/-- A sum over a block. -/
private theorem sum_block {V : Type*} [AddCommMonoid V] (g m n : ℕ) (f : NoteId → V) :
    ∑ e ∈ block g m n, f e = ∑ i ∈ range m, ∑ j ∈ range n, f ⟨g, i, j⟩ := by
  rw [block, sum_image fun a _ b _ h => by simpa [Prod.ext_iff] using h, sum_product]

end NoteId

/-! ### The greedy scan -/

/-- A table of notes. `ι` is the type of the identifiers. Each note has a patient, a clinician, a hospital and a real
weight. A data set is a finite set of identifiers. Several notes can have the same patient and the same clinician. -/
structure NoteTable (ι P D H : Type*) where
  /-- The patient of the note. -/
  patient : ι → P
  /-- The clinician of the note. -/
  clinician : ι → D
  /-- The hospital of the note. -/
  hospital : ι → H
  /-- The weight of the note. -/
  weight : ι → ℝ

namespace NoteTable

section Greedy

variable {ι P D H : Type*} [DecidableEq P] [DecidableEq D] [DecidableEq H]

/-- One unit of the capacity of the owner `x` is used. -/
def useOne {X : Type*} [DecidableEq X] (A : X → ℕ) (x : X) : X → ℕ := Function.update A x (A x - 1)

/-- The greedy scan of a list with the remaining capacities `A` (patients), `B` (clinicians) and `J` (hospitals). A note is
accepted exactly when the capacities of its three owners are positive. Then each of the three decreases by one. A rejected
note changes nothing. The result is the list of the accepted notes. -/
def greedy (T : NoteTable ι P D H) : List ι → (P → ℕ) → (D → ℕ) → (H → ℕ) → List ι
  | [], _, _, _ => []
  | e :: L, A, B, J =>
    if 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e) then
      e :: T.greedy L (useOne A (T.patient e)) (useOne B (T.clinician e)) (useOne J (T.hospital e))
    else T.greedy L A B J

/-- The sum of the accepted weights of a list. -/
def greedySum (T : NoteTable ι P D H) (L : List ι) (A : P → ℕ) (B : D → ℕ) (J : H → ℕ) : ℝ :=
  ((T.greedy L A B J).map T.weight).sum

variable (T : NoteTable ι P D H)

@[simp] private theorem greedySum_nil (A : P → ℕ) (B : D → ℕ) (J : H → ℕ) : T.greedySum [] A B J = 0 := by
  simp [greedySum, greedy]

private theorem greedySum_accept {e : ι} {L : List ι} {A : P → ℕ} {B : D → ℕ} {J : H → ℕ}
    (h : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)) :
    T.greedySum (e :: L) A B J = T.weight e +
      T.greedySum L (useOne A (T.patient e)) (useOne B (T.clinician e)) (useOne J (T.hospital e)) := by
  simp [greedySum, greedy, h]

private theorem greedySum_reject {e : ι} {L : List ι} {A : P → ℕ} {B : D → ℕ} {J : H → ℕ}
    (h : ¬ (0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e))) :
    T.greedySum (e :: L) A B J = T.greedySum L A B J := by
  simp only [greedySum, greedy, h, ite_false]

/-- One more unit of capacity for the owner `x`. -/
private def bump {X : Type*} [DecidableEq X] (A : X → ℕ) (x : X) : X → ℕ :=
  Function.update A x (A x + 1)

section Cap
variable {X : Type*} [DecidableEq X] (A : X → ℕ) (x y : X)

private theorem bump_self : bump A x x = A x + 1 := by simp [bump]
private theorem bump_ne (h : y ≠ x) : bump A x y = A y := by simp [bump, h]
private theorem le_bump : A y ≤ bump A x y := by
  by_cases h : y = x
  · subst h; simp [bump]
  · simp [bump, h]
private theorem bump_useOne (h : 0 < A x) : bump (useOne A x) x = A := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [bump, useOne]; omega
  · simp [bump, useOne, hz]
private theorem useOne_bump : useOne (bump A x) x = A := by
  funext z
  by_cases hz : z = x
  · subst hz; simp [bump, useOne]
  · simp [bump, useOne, hz]
private theorem useOne_bump_comm (h : 0 < A y) : useOne (bump A x) y = bump (useOne A y) x := by
  by_cases hxy : y = x
  · subst hxy; rw [useOne_bump, bump_useOne A y h]
  · funext z
    by_cases hz : z = x
    · subst hz; simp [bump, useOne, Ne.symm hxy]
    · by_cases hz' : z = y
      · subst hz'; simp [bump, useOne, hz]
      · simp [bump, useOne, hz, hz']
end Cap

/-- The capacity of a clinician has no effect when no capacity is left in the hospital. -/
private theorem greedySum_congr_clinician {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) {h : H} :
    ∀ {A : P → ℕ} {B B' : D → ℕ} {J : H → ℕ}, J h = 0 → (∀ d, b d ≠ h → B d = B' d) →
      T.greedySum L A B J = T.greedySum L A B' J := by
  induction L with
  | nil => intros; simp
  | cons e L ih =>
    intro A B B' J hJ hB
    have ih' := @ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
    have hbe := hb e List.mem_cons_self
    by_cases hh : b (T.clinician e) = h
    · have hz : J (T.hospital e) = 0 := by rw [hbe, hh, hJ]
      rw [greedySum_reject T (by simp [hz]), greedySum_reject T (by simp [hz])]
      exact ih' hJ hB
    · have hBe := hB _ hh
      by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T hc, greedySum_accept T (hBe ▸ hc)]
        congr 1
        refine ih' ?_ ?_
        · have : h ≠ T.hospital e := by rw [hbe]; exact Ne.symm hh
          simp [useOne, this, hJ]
        · intro d hd
          by_cases hde : d = T.clinician e
          · subst hde; simp [useOne, hBe]
          · simp [useOne, hde, hB d hd]
      · rw [greedySum_reject T hc, greedySum_reject T (by rwa [hBe] at hc)]
        exact ih' hJ hB

/-- **The joint induction.** The weights are nonincreasing and in `[0, M]`. One more unit for a patient, for a hospital, or for a
clinician together with the hospital of this clinician, changes the sum by an amount in `[0, M]`. -/
private theorem greedySum_bump {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (h0 : ∀ e ∈ L, 0 ≤ T.weight e)
    (hsort : L.Pairwise fun e e' => T.weight e' ≤ T.weight e) :
    ∀ {M : ℝ}, 0 ≤ M → (∀ e ∈ L, T.weight e ≤ M) → ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
      (∀ p, 0 ≤ T.greedySum L (bump A p) B J - T.greedySum L A B J ∧
        T.greedySum L (bump A p) B J - T.greedySum L A B J ≤ M) ∧
      (∀ h, 0 ≤ T.greedySum L A B (bump J h) - T.greedySum L A B J ∧
        T.greedySum L A B (bump J h) - T.greedySum L A B J ≤ M) ∧
      (∀ d, 0 ≤ T.greedySum L A (bump B d) (bump J (b d)) - T.greedySum L A B J ∧
        T.greedySum L A (bump B d) (bump J (b d)) - T.greedySum L A B J ≤ M) := by
  induction L with
  | nil => intro M hM _ A B J; simp [hM]
  | cons e L ih =>
    intro M hM hwM A B J
    have hbL : ∀ e' ∈ L, T.hospital e' = b (T.clinician e') :=
      fun e' he' => hb e' (List.mem_cons_of_mem _ he')
    have ih' := @ih hbL (fun e' he' => h0 e' (List.mem_cons_of_mem _ he')) hsort.of_cons
    have hbe := hb e List.mem_cons_self
    have hw0 := h0 e List.mem_cons_self
    have hwe := hwM e List.mem_cons_self
    -- the bound `M` for equal decisions, the bound `w e` after different decisions
    have ihM := ih' hM (fun e' he' => hwM e' (List.mem_cons_of_mem _ he'))
    have ihw := ih' hw0 (fun e' he' => List.rel_of_pairwise_cons hsort he')
    refine ⟨fun p => ?_, fun h => ?_, fun d => ?_⟩
    · -- one more unit for a patient
      by_cases hV : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · have hU : 0 < bump A p (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e) :=
          ⟨hV.1.trans_le (le_bump _ _ _), hV.2⟩
        rw [greedySum_accept T hU, greedySum_accept T hV, useOne_bump_comm _ _ _ hV.1,
          add_sub_add_left_eq_sub]
        exact (ihM _ _ _).1 p
      · by_cases hU : 0 < bump A p (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
        · have hA : A (T.patient e) = 0 := by
            by_contra hA; exact hV ⟨Nat.pos_of_ne_zero hA, hU.2⟩
          have hp : T.patient e = p := by
            by_contra hp; rw [bump_ne _ _ _ hp, hA] at hU; exact lt_irrefl _ hU.1
          rw [greedySum_accept T hU, greedySum_reject T hV, ← hp, useOne_bump]
          have key := (ihw A (useOne B (T.clinician e)) (useOne J (T.hospital e))).2.2 (T.clinician e)
          rw [← hbe, bump_useOne _ _ hU.2.1, bump_useOne _ _ hU.2.2] at key
          constructor <;> linarith [key.1, key.2]
        · rw [greedySum_reject T hU, greedySum_reject T hV]
          exact (ihM _ _ _).1 p
    · -- one more unit for a hospital
      by_cases hV : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · have hU : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < bump J h (T.hospital e) :=
          ⟨hV.1, hV.2.1, hV.2.2.trans_le (le_bump _ _ _)⟩
        rw [greedySum_accept T hU, greedySum_accept T hV, useOne_bump_comm _ _ _ hV.2.2,
          add_sub_add_left_eq_sub]
        exact (ihM _ _ _).2.1 h
      · by_cases hU : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < bump J h (T.hospital e)
        · have hJ : J (T.hospital e) = 0 := by
            by_contra hJ; exact hV ⟨hU.1, hU.2.1, Nat.pos_of_ne_zero hJ⟩
          have hh : T.hospital e = h := by
            by_contra hh; rw [bump_ne _ _ _ hh, hJ] at hU; exact lt_irrefl _ hU.2.2
          rw [greedySum_accept T hU, greedySum_reject T hV, ← hh, useOne_bump]
          have hirr : T.greedySum L (useOne A (T.patient e)) (useOne B (T.clinician e)) J =
              T.greedySum L (useOne A (T.patient e)) B J := by
            refine greedySum_congr_clinician T hbL hJ fun d hd => ?_
            have : d ≠ T.clinician e := by rintro rfl; exact hd hbe.symm
            simp [useOne, this]
          have key := (ihw (useOne A (T.patient e)) B J).1 (T.patient e)
          rw [bump_useOne _ _ hU.1] at key
          rw [hirr]
          constructor <;> linarith [key.1, key.2]
        · rw [greedySum_reject T hU, greedySum_reject T hV]
          exact (ihM _ _ _).2.1 h
    · -- one more unit for a clinician and for the hospital of this clinician
      by_cases hV : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · have hU : 0 < A (T.patient e) ∧ 0 < bump B d (T.clinician e) ∧
            0 < bump J (b d) (T.hospital e) :=
          ⟨hV.1, hV.2.1.trans_le (le_bump _ _ _), hV.2.2.trans_le (le_bump _ _ _)⟩
        rw [greedySum_accept T hU, greedySum_accept T hV, useOne_bump_comm _ _ _ hV.2.2,
          useOne_bump_comm _ _ _ hV.2.1, add_sub_add_left_eq_sub]
        exact (ihM _ _ _).2.2 d
      · by_cases hU : 0 < A (T.patient e) ∧ 0 < bump B d (T.clinician e) ∧
            0 < bump J (b d) (T.hospital e)
        · rw [greedySum_accept T hU, greedySum_reject T hV]
          have key := (ihw (useOne A (T.patient e)) B J).1 (T.patient e)
          rw [bump_useOne _ _ hU.1] at key
          -- the note is in the hospital of `d`
          have hh : T.hospital e = b d := by
            by_contra hh
            have hd : T.clinician e ≠ d := by rintro rfl; exact hh hbe
            rw [bump_ne _ _ _ hh, bump_ne _ _ _ hd] at hU
            exact hV hU
          rw [← hh, useOne_bump]
          have hrest : T.greedySum L (useOne A (T.patient e)) (useOne (bump B d) (T.clinician e)) J =
              T.greedySum L (useOne A (T.patient e)) B J := by
            by_cases hd : T.clinician e = d
            · rw [← hd, useOne_bump]
            · have hBe : 0 < B (T.clinician e) := by
                have := hU.2.1; rwa [bump_ne _ _ _ hd] at this
              have hJ : J (T.hospital e) = 0 := by
                by_contra hJ; exact hV ⟨hU.1, hBe, Nat.pos_of_ne_zero hJ⟩
              refine greedySum_congr_clinician T hbL hJ fun d' hd' => ?_
              have h1 : d' ≠ T.clinician e := by rintro rfl; exact hd' hbe.symm
              have h2 : d' ≠ d := by rintro rfl; exact hd' hh.symm
              simp [useOne, bump, h1, h2]
          rw [hrest]
          constructor <;> linarith [key.1, key.2]
        · rw [greedySum_reject T hU, greedySum_reject T hV]
          exact (ihM _ _ _).2.2 d

/-- One more unit for a clinician only: the change is in `[-M, M]`, and it can have both signs. -/
private theorem greedySum_bump_clinician {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (h0 : ∀ e ∈ L, 0 ≤ T.weight e)
    (hsort : L.Pairwise fun e e' => T.weight e' ≤ T.weight e) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ e ∈ L, T.weight e ≤ M) (d : D) : ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
      |T.greedySum L A (bump B d) J - T.greedySum L A B J| ≤ M := by
  induction L with
  | nil => intro A B J; simp [hM]
  | cons e L ih =>
    intro A B J
    have hbL : ∀ e' ∈ L, T.hospital e' = b (T.clinician e') :=
      fun e' he' => hb e' (List.mem_cons_of_mem _ he')
    have h0L : ∀ e' ∈ L, 0 ≤ T.weight e' := fun e' he' => h0 e' (List.mem_cons_of_mem _ he')
    have ih' := ih hbL h0L hsort.of_cons (fun e' he' => hwM e' (List.mem_cons_of_mem _ he'))
    have hw0 := h0 e List.mem_cons_self
    have hwe := hwM e List.mem_cons_self
    by_cases hV : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
    · have hU : 0 < A (T.patient e) ∧ 0 < bump B d (T.clinician e) ∧ 0 < J (T.hospital e) :=
        ⟨hV.1, hV.2.1.trans_le (le_bump _ _ _), hV.2.2⟩
      rw [greedySum_accept T hU, greedySum_accept T hV, useOne_bump_comm _ _ _ hV.2.1,
        add_sub_add_left_eq_sub]
      exact ih' _ _ _
    · by_cases hU : 0 < A (T.patient e) ∧ 0 < bump B d (T.clinician e) ∧ 0 < J (T.hospital e)
      · have hB : B (T.clinician e) = 0 := by
          by_contra hB; exact hV ⟨hU.1, Nat.pos_of_ne_zero hB, hU.2.2⟩
        have hd : T.clinician e = d := by
          by_contra hd; rw [bump_ne _ _ _ hd, hB] at hU; exact lt_irrefl _ hU.2.1
        rw [greedySum_accept T hU, greedySum_reject T hV, ← hd, useOne_bump]
        have ihw := greedySum_bump T hbL h0L hsort.of_cons hw0
          (fun e' he' => List.rel_of_pairwise_cons hsort he')
        -- the intermediate execution has one more unit for the patient only
        have k1 := (ihw (useOne A (T.patient e)) B (useOne J (T.hospital e))).1 (T.patient e)
        have k2 := (ihw A B (useOne J (T.hospital e))).2.1 (T.hospital e)
        rw [bump_useOne _ _ hU.1] at k1
        rw [bump_useOne _ _ hU.2.2] at k2
        rw [abs_le]
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
      · rw [greedySum_reject T hU, greedySum_reject T hV]
        exact ih' _ _ _

/-- Deletion of the notes of a patient is the same as the capacity zero for this patient. -/
private theorem greedySum_filter_patient (p : P) {L : List ι} : ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
    T.greedySum (L.filter fun e => T.patient e ≠ p) A B J = T.greedySum L (Function.update A p 0) B J := by
  induction L with
  | nil => intros; simp
  | cons e L ih =>
    intro A B J
    by_cases hp : T.patient e = p
    · rw [List.filter_cons_of_neg (by simp [hp]), greedySum_reject T (by simp [hp]), ih]
    · rw [List.filter_cons_of_pos (by simp [hp])]
      have hA : Function.update A p 0 (T.patient e) = A (T.patient e) := by simp [hp]
      by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T hc, greedySum_accept T (hA.symm ▸ hc), ih]
        congr 2
        simp only [useOne, hA]
        rw [Function.update_comm (Ne.symm hp)]
      · rw [greedySum_reject T hc, greedySum_reject T (by rwa [hA]), ih]

/-- Deletion of the notes of a clinician is the same as the capacity zero for this clinician. -/
private theorem greedySum_filter_clinician (d : D) {L : List ι} :
    ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
    T.greedySum (L.filter fun e => T.clinician e ≠ d) A B J =
      T.greedySum L A (Function.update B d 0) J := by
  induction L with
  | nil => intros; simp
  | cons e L ih =>
    intro A B J
    by_cases hp : T.clinician e = d
    · rw [List.filter_cons_of_neg (by simp [hp]), greedySum_reject T (by simp [hp]), ih]
    · rw [List.filter_cons_of_pos (by simp [hp])]
      have hB : Function.update B d 0 (T.clinician e) = B (T.clinician e) := by simp [hp]
      by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T hc, greedySum_accept T (hB.symm ▸ hc), ih]
        congr 2
        simp only [useOne, hB]
        rw [Function.update_comm (Ne.symm hp)]
      · rw [greedySum_reject T hc, greedySum_reject T (by rwa [hB]), ih]

/-- Deletion of the notes of a hospital is the same as the capacity zero for this hospital. -/
private theorem greedySum_filter_hospital (h : H) {L : List ι} :
    ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
    T.greedySum (L.filter fun e => T.hospital e ≠ h) A B J =
      T.greedySum L A B (Function.update J h 0) := by
  induction L with
  | nil => intros; simp
  | cons e L ih =>
    intro A B J
    by_cases hp : T.hospital e = h
    · rw [List.filter_cons_of_neg (by simp [hp]), greedySum_reject T (by simp [hp]), ih]
    · rw [List.filter_cons_of_pos (by simp [hp])]
      have hJ : Function.update J h 0 (T.hospital e) = J (T.hospital e) := by simp [hp]
      by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T hc, greedySum_accept T (hJ.symm ▸ hc), ih]
        congr 2
        simp only [useOne, hJ]
        rw [Function.update_comm (Ne.symm hp)]
      · rw [greedySum_reject T hc, greedySum_reject T (by rwa [hJ]), ih]

private theorem useOne_ne {X : Type*} [DecidableEq X] (A : X → ℕ) (x y : X) (h : y ≠ x) :
    useOne A x y = A y := by simp [useOne, h]

private theorem update_succ {X : Type*} [DecidableEq X] (A : X → ℕ) (x : X) (n : ℕ) :
    Function.update A x (n + 1) = bump (Function.update A x n) x := by simp [bump]

/-- A clinician capacity above the capacity of the hospital has no additional effect. -/
private theorem greedySum_congr_large {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (d : D) :
    ∀ {A : P → ℕ} {B B' : D → ℕ} {J : H → ℕ}, (∀ d', d' ≠ d → B d' = B' d') →
      J (b d) ≤ B d → J (b d) ≤ B' d → T.greedySum L A B J = T.greedySum L A B' J := by
  induction L with
  | nil => intros; simp
  | cons e L ih =>
    intro A B B' J hne h1 h2
    have ih' := @ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
    have hbe := hb e List.mem_cons_self
    by_cases hd : T.clinician e = d
    · have hJd : J (T.hospital e) = J (b d) := by rw [hbe, hd]
      by_cases hc : 0 < A (T.patient e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T ⟨hc.1, by rw [hd]; omega, hc.2⟩,
          greedySum_accept T ⟨hc.1, by rw [hd]; omega, hc.2⟩]
        congr 1
        refine ih' ?_ ?_ ?_
        · intro d' hd'; simp [useOne, hd, hd', hne d' hd']
        · simp only [useOne, hd, hbe, Function.update_self]; omega
        · simp only [useOne, hd, hbe, Function.update_self]; omega
      · rw [greedySum_reject T (fun h => hc ⟨h.1, h.2.2⟩), greedySum_reject T (fun h => hc ⟨h.1, h.2.2⟩)]
        exact ih' hne h1 h2
    · have hBe := hne _ hd
      by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
      · rw [greedySum_accept T hc, greedySum_accept T (hBe ▸ hc)]
        congr 1
        have hJ : useOne J (T.hospital e) (b d) ≤ J (b d) := by
          unfold useOne
          by_cases h : b d = T.hospital e
          · rw [h, Function.update_self]; omega
          · rw [Function.update_of_ne h]
        refine ih' ?_ ?_ ?_
        · intro d' hd'
          by_cases h : d' = T.clinician e
          · subst h; simp [useOne, hBe]
          · simp [useOne, h, hne d' hd']
        · rw [useOne_ne _ _ _ (Ne.symm hd)]; omega
        · rw [useOne_ne _ _ _ (Ne.symm hd)]; omega
      · rw [greedySum_reject T hc, greedySum_reject T (by rwa [hBe] at hc)]
        exact ih' hne h1 h2

/-- The sum over the unit steps for a patient. -/
private theorem greedySum_patient {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (h0 : ∀ e ∈ L, 0 ≤ T.weight e)
    (hsort : L.Pairwise fun e e' => T.weight e' ≤ T.weight e) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ e ∈ L, T.weight e ≤ M) (p : P) (A : P → ℕ) (B : D → ℕ) (J : H → ℕ) :
    0 ≤ T.greedySum L A B J - T.greedySum (L.filter fun e => T.patient e ≠ p) A B J ∧
      T.greedySum L A B J - T.greedySum (L.filter fun e => T.patient e ≠ p) A B J ≤ A p * M := by
  have key : ∀ n : ℕ, 0 ≤ T.greedySum L (Function.update A p n) B J -
        T.greedySum L (Function.update A p 0) B J ∧
      T.greedySum L (Function.update A p n) B J - T.greedySum L (Function.update A p 0) B J ≤ n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (greedySum_bump T hb h0 hsort hM hwM (Function.update A p n) B J).1 p
      rw [update_succ]
      push_cast
      constructor <;> linarith [h.1, h.2, ih.1, ih.2]
  rw [greedySum_filter_patient]
  simpa using key (A p)

/-- The sum over the unit steps for a hospital. -/
private theorem greedySum_hospital {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (h0 : ∀ e ∈ L, 0 ≤ T.weight e)
    (hsort : L.Pairwise fun e e' => T.weight e' ≤ T.weight e) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ e ∈ L, T.weight e ≤ M) (h : H) (A : P → ℕ) (B : D → ℕ) (J : H → ℕ) :
    0 ≤ T.greedySum L A B J - T.greedySum (L.filter fun e => T.hospital e ≠ h) A B J ∧
      T.greedySum L A B J - T.greedySum (L.filter fun e => T.hospital e ≠ h) A B J ≤ J h * M := by
  have key : ∀ n : ℕ, 0 ≤ T.greedySum L A B (Function.update J h n) -
        T.greedySum L A B (Function.update J h 0) ∧
      T.greedySum L A B (Function.update J h n) - T.greedySum L A B (Function.update J h 0) ≤ n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (greedySum_bump T hb h0 hsort hM hwM A B (Function.update J h n)).2.1 h
      rw [update_succ]
      push_cast
      constructor <;> linarith [h.1, h.2, ih.1, ih.2]
  rw [greedySum_filter_hospital]
  simpa using key (J h)

/-- The sum over the unit steps for a clinician. -/
private theorem greedySum_clinician {b : D → H} {L : List ι}
    (hb : ∀ e ∈ L, T.hospital e = b (T.clinician e)) (h0 : ∀ e ∈ L, 0 ≤ T.weight e)
    (hsort : L.Pairwise fun e e' => T.weight e' ≤ T.weight e) {M : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ e ∈ L, T.weight e ≤ M) (d : D) (A : P → ℕ) (B : D → ℕ) (J : H → ℕ) :
    |T.greedySum L A B J - T.greedySum (L.filter fun e => T.clinician e ≠ d) A B J| ≤
      (min (B d) (J (b d)) : ℕ) * M := by
  have key : ∀ n : ℕ, |T.greedySum L A (Function.update B d n) J -
      T.greedySum L A (Function.update B d 0) J| ≤ n * M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := greedySum_bump_clinician T hb h0 hsort hM hwM d A (Function.update B d n) J
      rw [update_succ]
      push_cast
      rw [abs_le] at *
      constructor <;> linarith [h.1, h.2, ih.1, ih.2]
  rw [greedySum_filter_clinician]
  rcases le_total (B d) (J (b d)) with hle | hle
  · rw [min_eq_left hle]
    simpa using key (B d)
  · rw [min_eq_right hle]
    have : T.greedySum L A B J = T.greedySum L A (Function.update B d (J (b d))) J :=
      greedySum_congr_large T hb d (fun d' hd' => by simp [hd']) hle (by simp)
    rw [this]
    exact key _

end Greedy

/-! ### The finite set of notes -/

section Scan

variable {ι P D H : Type*} [LinearOrder ι]

/-- **The processing order.** `T.Before e e'`: the note `e` has a larger weight than `e'`, or the weights are equal and the
identifier of `e` is not larger. It does not depend on the data set. So a removal does not change the order of the other
notes. -/
def Before (T : NoteTable ι P D H) (e e' : ι) : Prop :=
  T.weight e' < T.weight e ∨ (T.weight e = T.weight e' ∧ e ≤ e')

instance (T : NoteTable ι P D H) : IsTrans ι T.Before where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (h3.trans h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

instance (T : NoteTable ι P D H) : Std.Antisymm T.Before where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    · exact absurd h1 h3.not_gt
    · exact absurd h3 h1.ne
    · exact absurd h1 h3.ne
    · exact le_antisymm h2 h4

instance (T : NoteTable ι P D H) : Std.Total T.Before where
  total a b := by
    rcases lt_trichotomy (T.weight a) (T.weight b) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)

noncomputable instance (T : NoteTable ι P D H) : DecidableRel T.Before := Classical.decRel _

/-- The notes of `E` in the processing order. -/
noncomputable def scan (T : NoteTable ι P D H) (E : Finset ι) : List ι := E.sort T.Before

variable (T : NoteTable ι P D H)

private theorem mem_scan {E : Finset ι} {e : ι} : e ∈ T.scan E ↔ e ∈ E := by simp [scan]

private theorem scan_nodup (E : Finset ι) : (T.scan E).Nodup := Finset.sort_nodup _ _

private theorem scan_pairwise (E : Finset ι) : (T.scan E).Pairwise T.Before := Finset.pairwise_sort _ _

private theorem scan_weight (E : Finset ι) :
    (T.scan E).Pairwise fun e e' => T.weight e' ≤ T.weight e :=
  (T.scan_pairwise E).imp fun h => h.elim le_of_lt fun h => h.1.ge

private theorem scan_filter (E : Finset ι) (q : ι → Prop) [DecidablePred q] :
    T.scan (E.filter q) = (T.scan E).filter fun e => q e := by
  refine List.Perm.eq_of_pairwise' (scan_pairwise T _) ((scan_pairwise T _).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (scan_nodup T _) ((scan_nodup T _).filter _)).2 fun e => ?_
  simp [mem_scan]

variable [DecidableEq P] [DecidableEq D] [DecidableEq H]

/-- The set of the notes of `E` that the greedy scan accepts, with the capacities `r`, `s`, `h` of the owners. -/
noncomputable def accepted (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (E : Finset ι) : Finset ι :=
  (T.greedy (T.scan E) r s h).toFinset

/-- **The capped sum `F(E)`**: the sum of the weights of the accepted notes. -/
noncomputable def cappedSum (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (E : Finset ι) : ℝ :=
  ∑ e ∈ T.accepted r s h E, T.weight e

omit [LinearOrder ι] in
private theorem greedy_sublist (L : List ι) : ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
    (T.greedy L A B J).Sublist L := by
  induction L with
  | nil => intros; simp [greedy]
  | cons e L ih =>
    intro A B J
    rw [greedy]
    split
    · exact (ih _ _ _).cons_cons _
    · exact (ih _ _ _).cons _

private theorem cappedSum_eq (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (E : Finset ι) :
    T.cappedSum r s h E = T.greedySum (T.scan E) r s h := by
  rw [cappedSum, accepted, List.sum_toFinset _ ((scan_nodup T E).sublist (greedy_sublist T _ _ _ _)),
    greedySum]

/-- The data set without all notes of the patient `p`. -/
def removePatient (E : Finset ι) (p : P) : Finset ι := {e ∈ E | T.patient e ≠ p}
/-- The data set without all notes of the clinician `d`. -/
def removeClinician (E : Finset ι) (d : D) : Finset ι := {e ∈ E | T.clinician e ≠ d}
/-- The data set without all notes of the hospital `x`. -/
def removeHospital (E : Finset ι) (x : H) : Finset ι := {e ∈ E | T.hospital e ≠ x}

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
/-- Nested ownership: each clinician of the data set works in one hospital. -/
def Nested (E : Finset ι) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, T.clinician e = T.clinician e' → T.hospital e = T.hospital e'

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem Nested.exists_map {T : NoteTable ι P D H} {E : Finset ι} (hE : T.Nested E) {d : D} {x : H}
    (hd : ∀ e ∈ E, T.clinician e = d → T.hospital e = x) :
    ∃ b : D → H, b d = x ∧ ∀ e ∈ E, T.hospital e = b (T.clinician e) := by
  classical
  refine ⟨fun d' => if h : ∃ e ∈ E, T.clinician e = d' then T.hospital h.choose else x, ?_, ?_⟩
  · dsimp only
    split
    · next h => exact hd _ h.choose_spec.1 h.choose_spec.2
    · rfl
  · intro e he
    have h : ∃ e' ∈ E, T.clinician e' = T.clinician e := ⟨e, he, rfl⟩
    simp only [h, dite_true]
    exact hE _ he _ h.choose_spec.1 h.choose_spec.2.symm

/-- **Removal of a patient, nested ownership.** The weights are in `[0, M]`. The sum decreases by an amount between `0` and
`r p * M`, where `r p` is the capacity of the patient. -/
theorem nestedCaps_patient {E : Finset ι} (hE : T.Nested E) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ M) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (p : P) :
    0 ≤ T.cappedSum r s h E - T.cappedSum r s h (T.removePatient E p) ∧
      T.cappedSum r s h E - T.cappedSum r s h (T.removePatient E p) ≤ r p * M := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simpa [removePatient] using mul_nonneg (Nat.cast_nonneg (r p)) hM
  · obtain ⟨b, -, hb⟩ := hE.exists_map (d := T.clinician e) (x := T.hospital e)
      fun e' he' hd => hE _ he' _ he hd
    rw [cappedSum_eq, cappedSum_eq, removePatient, scan_filter]
    exact greedySum_patient T (fun e he => hb e ((mem_scan T).1 he))
      (fun e he => (hw e ((mem_scan T).1 he)).1) (scan_weight T E) hM
      (fun e he => (hw e ((mem_scan T).1 he)).2) p r s h

/-- **Removal of a hospital, nested ownership.** The weights are in `[0, M]`. The sum decreases by an amount between `0` and
`h x * M`, where `h x` is the capacity of the hospital. -/
theorem nestedCaps_hospital {E : Finset ι} (hE : T.Nested E) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ M) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (x : H) :
    0 ≤ T.cappedSum r s h E - T.cappedSum r s h (T.removeHospital E x) ∧
      T.cappedSum r s h E - T.cappedSum r s h (T.removeHospital E x) ≤ h x * M := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simpa [removeHospital] using mul_nonneg (Nat.cast_nonneg (h x)) hM
  · obtain ⟨b, -, hb⟩ := hE.exists_map (d := T.clinician e) (x := T.hospital e)
      fun e' he' hd => hE _ he' _ he hd
    rw [cappedSum_eq, cappedSum_eq, removeHospital, scan_filter]
    exact greedySum_hospital T (fun e he => hb e ((mem_scan T).1 he))
      (fun e he => (hw e ((mem_scan T).1 he)).1) (scan_weight T E) hM
      (fun e he => (hw e ((mem_scan T).1 he)).2) x r s h

/-- **Removal of a clinician, nested ownership.** The weights are in `[0, M]`, and all notes of the clinician `d` in `E` belong
to the hospital `x`. The sum changes by at most `min (s d) (h x) * M`, where `h x` is the capacity of this hospital. It can
increase or decrease. -/
theorem nestedCaps_clinician {E : Finset ι} (hE : T.Nested E) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ M) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) {d : D} {x : H}
    (hd : ∀ e ∈ E, T.clinician e = d → T.hospital e = x) :
    |T.cappedSum r s h E - T.cappedSum r s h (T.removeClinician E d)| ≤ (min (s d) (h x) : ℕ) * M := by
  obtain ⟨b, rfl, hb⟩ := hE.exists_map hd
  rw [cappedSum_eq, cappedSum_eq, removeClinician, scan_filter]
  exact greedySum_clinician T (fun e he => hb e ((mem_scan T).1 he))
    (fun e he => (hw e ((mem_scan T).1 he)).1) (scan_weight T E) hM
    (fun e he => (hw e ((mem_scan T).1 he)).2) d r s h

/-! ### A certificate for the accepted set -/

omit [LinearOrder ι] in
private theorem countP_fits {X : Type*} [DecidableEq X] {S : ι → Prop} [DecidablePred S] (own : ι → X)
    {A : X → ℕ} {e : ι} {L : List ι} (he : S e)
    (h : ∀ x, (e :: L).countP (fun e => S e ∧ own e = x) ≤ A x) :
    0 < A (own e) ∧ ∀ x, L.countP (fun e => S e ∧ own e = x) ≤ useOne A (own e) x := by
  refine ⟨?_, fun x => ?_⟩
  · have := h (own e)
    rw [List.countP_cons_of_pos (by simp [he])] at this
    omega
  · have := h x
    by_cases hx : x = own e
    · subst hx
      rw [List.countP_cons_of_pos (by simp [he])] at this
      simp only [useOne, Function.update_self]
      omega
    · rw [useOne_ne _ _ _ hx]
      rwa [List.countP_cons_of_neg (by simp [Ne.symm hx])] at this

omit [LinearOrder ι] in
private theorem countP_full {X : Type*} [DecidableEq X] {S : ι → Prop} [DecidablePred S] (own : ι → X)
    {A : X → ℕ} {e e' : ι} {L : List ι} (he : S e)
    (h : A (own e') ≤ (e :: L).countP (fun a => S a ∧ own a = own e')) :
    useOne A (own e) (own e') ≤ L.countP (fun a => S a ∧ own a = own e') := by
  by_cases hx : own e' = own e
  · rw [List.countP_cons_of_pos (by simp [he, hx])] at h
    rw [← hx]
    simp only [useOne, Function.update_self]
    omega
  · rw [useOne_ne _ _ _ hx]
    rwa [List.countP_cons_of_neg (by simp [Ne.symm hx])] at h

omit [LinearOrder ι] in
/-- The certificate for a list: `S` respects the capacities, and an owner of each other note is full. -/
private theorem greedy_eq_filter (S : ι → Prop) [DecidablePred S] (L : List ι) :
    ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
      (∀ x, L.countP (fun e => S e ∧ T.patient e = x) ≤ A x) →
      (∀ x, L.countP (fun e => S e ∧ T.clinician e = x) ≤ B x) →
      (∀ x, L.countP (fun e => S e ∧ T.hospital e = x) ≤ J x) →
      (∀ L₁ e L₂, L = L₁ ++ e :: L₂ → ¬ S e →
        A (T.patient e) ≤ L₁.countP (fun e' => S e' ∧ T.patient e' = T.patient e) ∨
        B (T.clinician e) ≤ L₁.countP (fun e' => S e' ∧ T.clinician e' = T.clinician e) ∨
        J (T.hospital e) ≤ L₁.countP (fun e' => S e' ∧ T.hospital e' = T.hospital e)) →
      T.greedy L A B J = L.filter fun e => S e := by
  induction L with
  | nil => intros; simp [greedy]
  | cons e L ih =>
    intro A B J hA hB hJ hrej
    by_cases he : S e
    · obtain ⟨hA0, hA⟩ := countP_fits T.patient he hA
      obtain ⟨hB0, hB⟩ := countP_fits T.clinician he hB
      obtain ⟨hJ0, hJ⟩ := countP_fits T.hospital he hJ
      rw [greedy, List.filter_cons_of_pos (by simpa using he)]
      simp only [hA0, hB0, hJ0, and_self, ite_true]
      congr 1
      refine ih _ _ _ hA hB hJ fun L₁ e' L₂ hL he' => ?_
      exact (hrej (e :: L₁) e' L₂ (by rw [hL]; rfl) he').imp (countP_full T.patient he)
        (Or.imp (countP_full T.clinician he) (countP_full T.hospital he))
    · have h0 : ¬ (0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)) := by
        have := hrej [] e L rfl he
        simp only [List.countP_nil] at this
        omega
      rw [greedy, List.filter_cons_of_neg (by simpa using he)]
      simp only [h0, ite_false]
      refine ih _ _ _ (fun x => ?_) (fun x => ?_) (fun x => ?_) fun L₁ e' L₂ hL he' => ?_
      · simpa [List.countP_cons, he] using hA x
      · simpa [List.countP_cons, he] using hB x
      · simpa [List.countP_cons, he] using hJ x
      · simpa [List.countP_cons, he] using hrej (e :: L₁) e' L₂ (by rw [hL]; rfl) he'

/-- The certificate for a data set. -/
private theorem accepted_eq {r : P → ℕ} {s : D → ℕ} {h : H → ℕ} {E S : Finset ι} (hS : S ⊆ E)
    (hr : ∀ x, #{e ∈ S | T.patient e = x} ≤ r x) (hs : ∀ x, #{e ∈ S | T.clinician e = x} ≤ s x)
    (hh : ∀ x, #{e ∈ S | T.hospital e = x} ≤ h x)
    (hrej : ∀ e ∈ E, e ∉ S →
      r (T.patient e) ≤ #{e' ∈ S | T.patient e' = T.patient e ∧ T.Before e' e} ∨
      s (T.clinician e) ≤ #{e' ∈ S | T.clinician e' = T.clinician e ∧ T.Before e' e} ∨
      h (T.hospital e) ≤ #{e' ∈ S | T.hospital e' = T.hospital e ∧ T.Before e' e}) :
    T.accepted r s h E = S := by
  classical
  have hcount : ∀ (q : ι → Prop) [DecidablePred q], (T.scan E).countP (fun e => e ∈ S ∧ q e) = #{e ∈ S | q e} := by
    intro q _
    rw [List.countP_eq_length_filter, ← scan_filter, scan, Finset.length_sort]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h.1, h⟩⟩
  have hpre : ∀ (q : ι → Prop) [DecidablePred q] {L₁ L₂ : List ι} {e : ι}, T.scan E = L₁ ++ e :: L₂ → e ∉ S →
      #{e' ∈ S | q e' ∧ T.Before e' e} ≤ L₁.countP (fun e' => e' ∈ S ∧ q e') := by
    intro q _ L₁ L₂ e hL he
    rw [List.countP_eq_length_filter]
    refine le_trans (card_le_card ?_) (List.toFinset_card_le _)
    intro e' he'
    simp only [mem_filter] at he'
    have hmem : e' ∈ T.scan E := (mem_scan T).2 (hS he'.1)
    have hpw := T.scan_pairwise E
    rw [hL] at hmem hpw
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨?_, he'.1, he'.2.1⟩
    rcases List.mem_append.1 hmem with h | h
    · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd he'.1 he
      · have h1 := List.rel_of_pairwise_cons (List.pairwise_append.1 hpw).2.1 h
        exact absurd (antisymm_of T.Before h1 he'.2.2 ▸ he'.1) he
  have key := T.greedy_eq_filter (fun e => e ∈ S) (T.scan E) r s h
    (fun x => (hcount _).trans_le (hr x)) (fun x => (hcount _).trans_le (hs x))
    (fun x => (hcount _).trans_le (hh x)) fun L₁ e L₂ hL he => by
      have heE : e ∈ E := (mem_scan T).1 (by rw [hL]; simp)
      exact (hrej e heE he).imp (fun h => h.trans (hpre _ hL he))
        (Or.imp (fun h => h.trans (hpre _ hL he)) fun h => h.trans (hpre _ hL he))
  rw [accepted, key]
  ext e
  simp only [List.mem_toFinset, List.mem_filter, mem_scan, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

/-- If the data set respects all capacities, all notes are accepted. -/
theorem accepted_eq_self {r : P → ℕ} {s : D → ℕ} {h : H → ℕ} {E : Finset ι}
    (hr : ∀ x, #{e ∈ E | T.patient e = x} ≤ r x) (hs : ∀ x, #{e ∈ E | T.clinician e = x} ≤ s x)
    (hh : ∀ x, #{e ∈ E | T.hospital e = x} ≤ h x) : T.accepted r s h E = E :=
  T.accepted_eq subset_rfl hr hs hh fun _ he he' => absurd he he'

omit [LinearOrder ι] in
private theorem countP_cons_le {X : Type*} [DecidableEq X] (own : ι → X) {A : X → ℕ} {e : ι} {G : List ι}
    (h0 : 0 < A (own e)) (h : ∀ x, G.countP (fun e => own e = x) ≤ useOne A (own e) x) (x : X) :
    (e :: G).countP (fun e => own e = x) ≤ A x := by
  have := h x
  by_cases hx : x = own e
  · subst hx
    rw [List.countP_cons_of_pos (by simp)]
    simp only [useOne, Function.update_self] at this
    omega
  · rw [List.countP_cons_of_neg (by simp [Ne.symm hx])]
    rwa [useOne_ne _ _ _ hx] at this

omit [LinearOrder ι] in
private theorem countP_blocked {X : Type*} [DecidableEq X] [DecidableEq ι] (own : ι → X) {A : X → ℕ}
    {e e' : ι} {G L : List ι}
    (h : useOne A (own e) (own e') ≤ L.countP (fun a => a ∈ G ∧ own a = own e')) :
    A (own e') ≤ (e :: L).countP (fun a => a ∈ e :: G ∧ own a = own e') := by
  have h1 : L.countP (fun a => a ∈ G ∧ own a = own e') ≤ L.countP (fun a => a ∈ e :: G ∧ own a = own e') :=
    List.countP_mono_left fun a _ ha => by
      simp only [decide_eq_true_eq, List.mem_cons] at ha ⊢; exact ⟨Or.inr ha.1, ha.2⟩
  by_cases hx : own e' = own e
  · rw [List.countP_cons_of_pos (by simp [hx])]
    rw [← hx] at h
    simp only [useOne, Function.update_self] at h
    omega
  · rw [List.countP_cons_of_neg (by simp [Ne.symm hx])]
    rw [useOne_ne _ _ _ hx] at h
    omega

omit [LinearOrder ι] in
/-- The converse for a list: the greedy scan respects the capacities, and an owner of each rejected note is full. -/
private theorem greedy_spec [DecidableEq ι] (L : List ι) : ∀ (A : P → ℕ) (B : D → ℕ) (J : H → ℕ),
    (∀ x, (T.greedy L A B J).countP (fun e => T.patient e = x) ≤ A x) ∧
    (∀ x, (T.greedy L A B J).countP (fun e => T.clinician e = x) ≤ B x) ∧
    (∀ x, (T.greedy L A B J).countP (fun e => T.hospital e = x) ≤ J x) ∧
    ∀ L₁ e L₂, L = L₁ ++ e :: L₂ → e ∉ T.greedy L A B J →
      A (T.patient e) ≤ L₁.countP (fun e' => e' ∈ T.greedy L A B J ∧ T.patient e' = T.patient e) ∨
      B (T.clinician e) ≤ L₁.countP (fun e' => e' ∈ T.greedy L A B J ∧ T.clinician e' = T.clinician e) ∨
      J (T.hospital e) ≤ L₁.countP (fun e' => e' ∈ T.greedy L A B J ∧ T.hospital e' = T.hospital e) := by
  induction L with
  | nil => intro A B J; simp [greedy]
  | cons e L ih =>
    intro A B J
    by_cases hc : 0 < A (T.patient e) ∧ 0 < B (T.clinician e) ∧ 0 < J (T.hospital e)
    · obtain ⟨hA, hB, hJ, hrej⟩ :=
        ih (useOne A (T.patient e)) (useOne B (T.clinician e)) (useOne J (T.hospital e))
      rw [greedy]
      simp only [hc, and_self, ite_true]
      generalize T.greedy L (useOne A (T.patient e)) (useOne B (T.clinician e))
        (useOne J (T.hospital e)) = G at hA hB hJ hrej
      refine ⟨countP_cons_le _ hc.1 hA, countP_cons_le _ hc.2.1 hB, countP_cons_le _ hc.2.2 hJ, ?_⟩
      intro L₁ e' L₂ hL he'
      rcases L₁ with _ | ⟨a, L₁⟩
      · simp only [List.nil_append, List.cons.injEq] at hL
        exact absurd (by rw [hL.1]; simp) he'
      · simp only [List.cons_append, List.cons.injEq] at hL
        obtain ⟨rfl, hL⟩ := hL
        have h1 := hrej L₁ e' L₂ hL fun h => he' (List.mem_cons_of_mem _ h)
        exact h1.imp (countP_blocked _) (Or.imp (countP_blocked _) (countP_blocked _))
    · obtain ⟨hA, hB, hJ, hrej⟩ := ih A B J
      rw [greedy]
      simp only [hc, ite_false]
      refine ⟨hA, hB, hJ, fun L₁ e' L₂ hL he' => ?_⟩
      rcases L₁ with _ | ⟨a, L₁⟩
      · simp only [List.nil_append, List.cons.injEq] at hL
        obtain ⟨rfl, -⟩ := hL
        simp only [List.countP_nil]
        omega
      · simp only [List.cons_append, List.cons.injEq] at hL
        have h1 := hrej L₁ e' L₂ hL.2 he'
        have h2 : ∀ q : ι → Bool, L₁.countP q ≤ (a :: L₁).countP q := fun q =>
          (List.sublist_cons_self a L₁).countP_le
        exact h1.imp (fun h => h.trans (h2 _)) (Or.imp (fun h => h.trans (h2 _)) fun h => h.trans (h2 _))

/-- **The accepted set, without a scan.** `S` is the accepted set of `E` if and only if `S` is a part of `E`, `S` respects all
capacities, and each note of `E` that is not in `S` has an owner whose capacity is filled by earlier notes of `S`. -/
theorem accepted_eq_iff {r : P → ℕ} {s : D → ℕ} {h : H → ℕ} {E S : Finset ι} :
    T.accepted r s h E = S ↔ S ⊆ E ∧
      (∀ x, #{e ∈ S | T.patient e = x} ≤ r x) ∧ (∀ x, #{e ∈ S | T.clinician e = x} ≤ s x) ∧
      (∀ x, #{e ∈ S | T.hospital e = x} ≤ h x) ∧
      ∀ e ∈ E, e ∉ S →
        r (T.patient e) ≤ #{e' ∈ S | T.patient e' = T.patient e ∧ T.Before e' e} ∨
        s (T.clinician e) ≤ #{e' ∈ S | T.clinician e' = T.clinician e ∧ T.Before e' e} ∨
        h (T.hospital e) ≤ #{e' ∈ S | T.hospital e' = T.hospital e ∧ T.Before e' e} := by
  classical
  refine ⟨?_, fun ⟨h1, h2, h3, h4, h5⟩ => T.accepted_eq h1 h2 h3 h4 h5⟩
  rintro rfl
  obtain ⟨hA, hB, hJ, hrej⟩ := T.greedy_spec (T.scan E) r s h
  have hsub := T.greedy_sublist (T.scan E) r s h
  have hmem : ∀ {e}, e ∈ T.accepted r s h E ↔ e ∈ T.greedy (T.scan E) r s h := by simp [accepted]
  have hcard : ∀ (q : ι → Prop) [DecidablePred q],
      #{e ∈ T.accepted r s h E | q e} ≤ (T.greedy (T.scan E) r s h).countP fun e => q e := by
    intro q _
    rw [List.countP_eq_length_filter]
    refine le_trans (card_le_card fun e he => ?_) (List.toFinset_card_le _)
    simpa [hmem] using he
  refine ⟨fun e he => (mem_scan T).1 (hsub.subset (hmem.1 he)), fun x => (hcard _).trans (hA x),
    fun x => (hcard _).trans (hB x), fun x => (hcard _).trans (hJ x), fun e he he' => ?_⟩
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem ((mem_scan T).2 he)
  have hpw := T.scan_pairwise E
  have hnd := T.scan_nodup E
  rw [hL] at hpw hnd
  have key : ∀ (q : ι → Prop) [DecidablePred q],
      L₁.countP (fun e' => e' ∈ T.greedy (T.scan E) r s h ∧ q e') ≤
        #{e' ∈ T.accepted r s h E | q e' ∧ T.Before e' e} := by
    intro q _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_append.1 hnd).1.filter _)]
    refine card_le_card fun a ha => ?_
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
    exact mem_filter.2 ⟨hmem.2 ha.2.1, ha.2.2, (List.pairwise_append.1 hpw).2.2 a ha.1 e (by simp)⟩
  exact (hrej L₁ e L₂ hL fun h => he' (hmem.2 h)).imp (fun h => h.trans (key _))
    (Or.imp (fun h => h.trans (key _)) fun h => h.trans (key _))

omit [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem before_const {T : NoteTable ι P D H} {C : ℝ}
    (hT : ∀ e, T.weight e = C) {e e' : ι} : T.Before e e' ↔ e ≤ e' := by
  simp [Before, hT]

end Scan

/-! ### Attainment for nested ownership -/

/-- All values of `F(E) - F(E - p)`: over all finite data sets with nested ownership and weights in `[0, C]`, and all patients
`p`. Each patient has the capacity `r`, each clinician `s`, each hospital `h`. -/
def patientChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (p : P),
    T.Nested E ∧ (∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ C) ∧
    x = T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removePatient E p)}

/-- All values of `F(E) - F(E - d)` for clinicians `d`, for the same data sets as in `patientChanges`. -/
def clinicianChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (d : D),
    T.Nested E ∧ (∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ C) ∧
    x = T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removeClinician E d)}

/-- All values of `F(E) - F(E - x₀)` for hospitals `x₀`, for the same data sets as in `patientChanges`. -/
def hospitalChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (x₀ : H),
    T.Nested E ∧ (∀ e ∈ E, 0 ≤ T.weight e ∧ T.weight e ≤ C) ∧
    x = T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removeHospital E x₀)}

private theorem cappedSum_empty {ι P D H : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq D]
    [DecidableEq H] (T : NoteTable ι P D H) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) :
    T.cappedSum r s h ∅ = 0 := by
  simp [cappedSum, accepted, scan, greedy]

private theorem card_filter_eq_le_one {ι : Type*} [DecidableEq ι] (E : Finset ι) (x : ι) :
    #{e ∈ E | e = x} ≤ 1 :=
  card_le_one.2 fun a ha b hb => by simp_all

/-- One patient, a different clinician and a different hospital for each note. -/
private def onePatient (C : ℝ) : NoteTable ℕ ℕ ℕ ℕ := ⟨fun _ => 0, id, id, fun _ => C⟩
/-- One hospital, a different patient and a different clinician for each note. -/
private def oneHospital (C : ℝ) : NoteTable ℕ ℕ ℕ ℕ := ⟨id, id, fun _ => 0, fun _ => C⟩
/-- One clinician in one hospital, a different patient for each note. -/
private def oneClinician (C : ℝ) : NoteTable ℕ ℕ ℕ ℕ := ⟨id, fun _ => 0, fun _ => 0, fun _ => C⟩

private theorem onePatient_sum {r s h : ℕ} (hs : 0 < s) (hh : 0 < h) (C : ℝ) :
    (onePatient C).cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (range r) = r * C := by
  rw [cappedSum, accepted_eq_self]
  · simp [onePatient]
  · intro x; exact (card_filter_le _ _).trans (by simp)
  · intro x; exact (card_filter_eq_le_one _ x).trans hs
  · intro x; exact (card_filter_eq_le_one _ x).trans hh

private theorem oneHospital_sum {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (C : ℝ) :
    (oneHospital C).cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (range h) = h * C := by
  rw [cappedSum, accepted_eq_self]
  · simp [oneHospital]
  · intro x; exact (card_filter_eq_le_one _ x).trans hr
  · intro x; exact (card_filter_eq_le_one _ x).trans hs
  · intro x; exact (card_filter_le _ _).trans (by simp)

private theorem oneClinician_sum {r s h : ℕ} (hr : 0 < r) (C : ℝ) :
    (oneClinician C).cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (range (min s h)) = (min s h : ℕ) * C := by
  rw [cappedSum, accepted_eq_self]
  · simp [oneClinician]
  · intro x; exact (card_filter_eq_le_one _ x).trans hr
  · intro x; exact (card_filter_le _ _).trans (by simp)
  · intro x; exact (card_filter_le _ _).trans (by simp)

private theorem onePatient_remove (C : ℝ) (n : ℕ) : (onePatient C).removePatient (range n) 0 = ∅ := by
  simp [removePatient, onePatient]
private theorem oneHospital_remove (C : ℝ) (n : ℕ) : (oneHospital C).removeHospital (range n) 0 = ∅ := by
  simp [removeHospital, oneHospital]
private theorem oneClinician_remove (C : ℝ) (n : ℕ) : (oneClinician C).removeClinician (range n) 0 = ∅ := by
  simp [removeClinician, oneClinician]

/-- **Exact range for a patient.** The smallest change is `0` and the largest change is `r C`. Both are attained. -/
theorem patientChanges_exact {r s h : ℕ} (hs : 0 < s) (hh : 0 < h) {C : ℝ} (hC : 0 ≤ C) :
    IsLeast (patientChanges r s h C) 0 ∧ IsGreatest (patientChanges r s h C) (r * C) := by
  have bound : ∀ x ∈ patientChanges r s h C, 0 ≤ x ∧ x ≤ r * C := by
    rintro x ⟨ι, P, D, H, _, _, _, _, T, E, p, hE, hw, rfl⟩
    exact T.nestedCaps_patient hE hC hw _ _ _ p
  refine ⟨⟨?_, fun x hx => (bound x hx).1⟩, ⟨?_, fun x hx => (bound x hx).2⟩⟩
  · refine ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨id, id, id, fun _ => C⟩, ∅, 0, by simp [Nested], by simp, ?_⟩
    simp [removePatient, cappedSum_empty]
  · exact ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      onePatient C, range r, 0, fun e _ e' _ h => h, fun _ _ => ⟨hC, le_rfl⟩, by
        rw [onePatient_remove, cappedSum_empty, onePatient_sum hs hh, sub_zero]⟩

/-- **Exact range for a hospital.** The smallest change is `0` and the largest change is `h C`. Both are attained. -/
theorem hospitalChanges_exact {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) :
    IsLeast (hospitalChanges r s h C) 0 ∧ IsGreatest (hospitalChanges r s h C) (h * C) := by
  have bound : ∀ x ∈ hospitalChanges r s h C, 0 ≤ x ∧ x ≤ h * C := by
    rintro x ⟨ι, P, D, H, _, _, _, _, T, E, p, hE, hw, rfl⟩
    exact T.nestedCaps_hospital hE hC hw _ _ _ p
  refine ⟨⟨?_, fun x hx => (bound x hx).1⟩, ⟨?_, fun x hx => (bound x hx).2⟩⟩
  · refine ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨id, id, id, fun _ => C⟩, ∅, 0, by simp [Nested], by simp, ?_⟩
    simp [removeHospital, cappedSum_empty]
  · exact ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      oneHospital C, range h, 0, fun e _ e' _ h => rfl, fun _ _ => ⟨hC, le_rfl⟩, by
        rw [oneHospital_remove, cappedSum_empty, oneHospital_sum hr hs, sub_zero]⟩

open NoteId in
/-- **The construction for the negative endpoint of a clinician.** All notes have the weight `C`. The patient label `(9, i, 0)` is
the shared patient `p_i`. The clinician label `(9, 0, 0)` is the protected clinician `v`, and the hospital label `(9, 0, 0)` is the
shared hospital `H₀`. All other owners have one note, and their label is the identifier of this note. -/
def exchangeTable (C : ℝ) : NoteTable NoteId NoteId NoteId NoteId where
  patient e := if e.g = 1 ∨ e.g = 2 ∨ e.g = 4 then ⟨9, e.i, 0⟩ else e
  clinician e := if e.g = 2 then ⟨9, 0, 0⟩ else e
  hospital e := if e.g = 0 ∨ e.g = 2 ∨ e.g = 3 then ⟨9, 0, 0⟩ else e
  weight _ := C

open NoteId in
/-- The five groups of the construction, with `k = min s h`, in this order:
`0`: `h - k` notes in `H₀`; `1`: `r - 1` notes of each `p_i`, `i < k`; `2`: one note of `v` in `H₀` for each `p_i`;
`3`: `k` notes in `H₀`; `4`: one more note of each `p_i`. -/
def exchangeNotes (r s h : ℕ) : Finset NoteId :=
  block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1) ∪ block 2 (min s h) 1 ∪ block 3 (min s h) 1 ∪
    block 4 (min s h) 1

open NoteId

private theorem mem_exchangeNotes {r s h : ℕ} {e : NoteId} : e ∈ exchangeNotes r s h ↔
    (e.g = 0 ∧ e.i < h - min s h ∧ e.j < 1) ∨ (e.g = 1 ∧ e.i < min s h ∧ e.j < r - 1) ∨
    (e.g = 2 ∧ e.i < min s h ∧ e.j < 1) ∨ (e.g = 3 ∧ e.i < min s h ∧ e.j < 1) ∨
    (e.g = 4 ∧ e.i < min s h ∧ e.j < 1) := by
  simp only [exchangeNotes, mem_union, NoteId.mem_block, or_assoc]

private theorem exchangeTable_nested (r s h : ℕ) (C : ℝ) : (exchangeTable C).Nested (exchangeNotes r s h) := by
  intro e he e' he' hc
  rw [mem_exchangeNotes] at he he'
  simp only [exchangeTable] at hc ⊢
  split_ifs at hc ⊢ <;> simp only [NoteId.ext_iff] at * <;> omega

/-- The notes of one patient in the exchange construction: at most `r - 1` in group 1 and one in the group `g`. -/
private theorem card_patient_exchange {r g : ℕ} (hr : 0 < r) (hg : g = 2 ∨ g = 4) {S : Finset NoteId}
    (hS : ∀ e ∈ S, (e.g = 1 ∧ e.j < r - 1) ∨ (e.g = g ∧ e.j < 1) ∨ e.g = 0 ∨ e.g = 3) (C : ℝ) (x : NoteId) :
    #{e ∈ S | (exchangeTable C).patient e = x} ≤ r := by
  by_cases hx : x.g = 9
  · have hc : #(insert (⟨g, x.i, 0⟩ : NoteId) ((range (r - 1)).image fun j => (⟨1, x.i, j⟩ : NoteId))) ≤ r := by
      refine (card_insert_le _ _).trans ?_
      have := card_image_le (s := range (r - 1)) (f := fun j => (⟨1, x.i, j⟩ : NoteId))
      rw [card_range] at this
      omega
    refine (card_le_card fun e he => ?_).trans hc
    rw [mem_filter] at he
    have h1 := hS e he.1
    have h2 := he.2
    simp only [exchangeTable] at h2
    simp only [mem_insert, mem_image, mem_range, NoteId.ext_iff]
    split_ifs at h2 with h4
    · simp only [NoteId.ext_iff] at h2
      by_cases h3 : e.g = 1
      · exact Or.inr ⟨e.j, by omega, by omega⟩
      · left; omega
    · rw [h2] at h1; omega
  · refine le_trans (card_le_one.2 fun a ha b hb => ?_) hr
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hb).2
    simp only [exchangeTable] at h1 h2
    split_ifs at h1 h2
    · subst h1; simp at hx
    · subst h1; simp at hx
    · subst h2; simp at hx
    · exact h1.trans h2.symm

/-- The hospital in the exchange construction: `h - k` notes of group 0 and `k` notes of the group `g`. -/
private theorem card_hospital_exchange {s h g : ℕ} (hh : 0 < h) {S : Finset NoteId}
    (hS : ∀ e ∈ S, e ∈ block 0 (h - min s h) 1 ∪ block g (min s h) 1 ∨ e.g = 1 ∨ e.g = 4) (C : ℝ) (x : NoteId) :
    #{e ∈ S | (exchangeTable C).hospital e = x} ≤ h := by
  by_cases hx : x.g = 9
  · have hc : #(block 0 (h - min s h) 1 ∪ block g (min s h) 1) ≤ h := by
      refine (card_union_le _ _).trans ?_
      rw [card_block, card_block]; omega
    refine (card_le_card fun e he => ?_).trans hc
    rw [mem_filter] at he
    rcases hS e he.1 with h1 | h1
    · exact h1
    · have h2 := he.2
      simp only [exchangeTable] at h2
      rw [ite_eq_right (by omega)] at h2
      rw [h2] at h1; omega
  · refine le_trans (card_le_one.2 fun a ha b hb => ?_) hh
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hb).2
    simp only [exchangeTable] at h1 h2
    split_ifs at h1 h2
    · subst h1; simp at hx
    · subst h1; simp at hx
    · subst h2; simp at hx
    · exact h1.trans h2.symm

/-- The clinician `v` has the `k` notes of group 2, each other clinician has at most one note. -/
private theorem card_clinician_exchange {s h : ℕ} (hs : 0 < s) {S : Finset NoteId}
    (hS : ∀ e ∈ S, e.g < 9 ∧ (e.g = 2 → e ∈ block 2 (min s h) 1)) (C : ℝ) (x : NoteId) :
    #{e ∈ S | (exchangeTable C).clinician e = x} ≤ s := by
  by_cases hx : x.g = 9
  · have hc : #(block 2 (min s h) 1) ≤ s := by rw [card_block]; omega
    refine (card_le_card fun e he => ?_).trans hc
    rw [mem_filter] at he
    have h1 := hS e he.1
    have h2 := he.2
    simp only [exchangeTable] at h2
    split_ifs at h2 with h3
    · exact h1.2 h3
    · rw [h2] at h1; omega
  · refine le_trans (card_le_one.2 fun a ha b hb => ?_) hs
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hb).2
    simp only [exchangeTable] at h1 h2
    split_ifs at h1 h2
    · subst h1; simp at hx
    · subst h1; simp at hx
    · subst h2; simp at hx
    · exact h1.trans h2.symm

/-- With the clinician `v`: the groups 0, 1, 2 are accepted. -/
private theorem exchange_accepted {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (C : ℝ) :
    (exchangeTable C).accepted (fun _ => r) (fun _ => s) (fun _ => h) (exchangeNotes r s h) =
      block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1) ∪ block 2 (min s h) 1 := by
  refine accepted_eq _ (fun e he => ?_) (card_patient_exchange hr (Or.inl rfl) (fun e he => ?_) C)
    (card_clinician_exchange (h := h) hs (fun e he => ?_) C)
    (card_hospital_exchange (s := s) (g := 2) hh (fun e he => ?_) C) fun e he he' => ?_
  · simp only [mem_exchangeNotes, mem_union, mem_block] at he ⊢; omega
  · simp only [mem_union, mem_block] at he; omega
  · simp only [mem_union, mem_block] at he ⊢; omega
  · simp only [mem_union, mem_block] at he ⊢; omega
  · simp only [mem_exchangeNotes, mem_union, mem_block] at he he'
    simp only [before_const (fun _ => rfl : ∀ e, (exchangeTable C).weight e = C)]
    have h34 : e.g = 3 ∨ e.g = 4 := by omega
    rcases h34 with h3 | h4
    · -- group 3: the hospital is full
      right; right
      have hc : #(block 0 (h - min s h) 1 ∪ block 2 (min s h) 1) = h := by
        rw [card_union_of_disjoint, card_block, card_block]
        · omega
        · rw [disjoint_left]; intro a ha hb; rw [mem_block] at ha hb; omega
      rw [← hc]
      refine card_le_card fun a ha => ?_
      simp only [mem_union, mem_block] at ha
      simp only [mem_filter, mem_union, mem_block, exchangeTable, h3]
      refine ⟨by omega, by rw [ite_eq_left (by omega)]; simp, le_of_lt (lt_iff.2 (by omega))⟩
    · -- group 4: the patient is full
      left
      have hc : #(insert (⟨2, e.i, 0⟩ : NoteId) ((range (r - 1)).image fun j => (⟨1, e.i, j⟩ : NoteId))) = r := by
        rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by simpa using h),
          card_range]
        omega
      refine hc.symm.trans_le (card_le_card fun a ha => ?_)
      simp only [mem_insert, mem_image, mem_range] at ha
      simp only [mem_filter, mem_union, mem_block, exchangeTable, h4]
      rcases ha with rfl | ⟨j, hj, rfl⟩
      · exact ⟨by simp; omega, by simp, le_of_lt (lt_iff.2 (by simp; omega))⟩
      · exact ⟨by simp; omega, by simp, le_of_lt (lt_iff.2 (by simp; omega))⟩

/-- Without the clinician `v`: the groups 0, 1, 3, 4 are accepted. -/
private theorem exchange_accepted_remove {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (C : ℝ) :
    (exchangeTable C).accepted (fun _ => r) (fun _ => s) (fun _ => h)
      ((exchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩) =
      block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1) ∪ (block 3 (min s h) 1 ∪ block 4 (min s h) 1) := by
  have hE : (exchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩ =
      block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1) ∪ (block 3 (min s h) 1 ∪ block 4 (min s h) 1) := by
    ext e
    rw [removeClinician, mem_filter, mem_exchangeNotes]
    simp only [mem_union, mem_block, exchangeTable]
    by_cases h2 : e.g = 2
    · simp [h2]
    · rw [ite_eq_right h2]
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega, fun h' => by rw [h'] at h; simp at h⟩
  rw [hE]
  refine accepted_eq_self _ (card_patient_exchange hr (Or.inr rfl) (fun e he => ?_) C)
    (card_clinician_exchange (h := h) hs (fun e he => ?_) C)
    (card_hospital_exchange (s := s) (g := 3) hh (fun e he => ?_) C)
  · simp only [mem_union, mem_block] at he; omega
  · simp only [mem_union, mem_block] at he ⊢; omega
  · simp only [mem_union, mem_block] at he ⊢; omega

/-- With `v` the groups 0, 1, 2 are accepted. Without `v` the groups 0, 1, 3, 4 are accepted. So the removal of `v`
increases the sum by `min(s, h) C`. -/
theorem exchange_change {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (C : ℝ) :
    (exchangeTable C).cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (exchangeNotes r s h) -
      (exchangeTable C).cappedSum (fun _ => r) (fun _ => s) (fun _ => h)
        ((exchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩) = -((min s h : ℕ) * C) := by
  rw [cappedSum, cappedSum, exchange_accepted hr hs hh, exchange_accepted_remove hr hs hh]
  have hd1 : Disjoint (block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1)) (block 2 (min s h) 1) := by
    rw [disjoint_left]; intro a ha hb; simp only [mem_union, mem_block] at ha hb; omega
  have hd2 : Disjoint (block 0 (h - min s h) 1 ∪ block 1 (min s h) (r - 1))
      (block 3 (min s h) 1 ∪ block 4 (min s h) 1) := by
    rw [disjoint_left]; intro a ha hb; simp only [mem_union, mem_block] at ha hb; omega
  have hd3 : Disjoint (block 3 (min s h) 1) (block 4 (min s h) 1) := by
    rw [disjoint_left]; intro a ha hb; simp only [mem_block] at ha hb; omega
  rw [sum_union hd1, sum_union hd2, sum_union hd3]
  simp only [exchangeTable, sum_const, card_block, nsmul_eq_mul, mul_one]
  ring

/-- **Exact range for a clinician.** The smallest change is `-min(s, h) C` and the largest change is `min(s, h) C`. Both are
attained. So the sensitivity is `min(s, h) C`, and the sum is not monotone in the notes of a clinician. -/
theorem clinicianChanges_exact {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {C : ℝ} (hC : 0 ≤ C) :
    IsLeast (clinicianChanges r s h C) (-((min s h : ℕ) * C)) ∧
      IsGreatest (clinicianChanges r s h C) ((min s h : ℕ) * C) := by
  have bound : ∀ x ∈ clinicianChanges r s h C, |x| ≤ (min s h : ℕ) * C := by
    rintro x ⟨ι, P, D, H, _, _, _, _, T, E, d, hE, hw, rfl⟩
    by_cases hd : ∃ e ∈ E, T.clinician e = d
    · obtain ⟨e, he, hed⟩ := hd
      exact T.nestedCaps_clinician hE hC hw _ _ _ (x := T.hospital e) fun e' he' hd' =>
        hE _ he' _ he (hd'.trans hed.symm)
    · have : T.removeClinician E d = E := filter_true_of_mem fun e he h => hd ⟨e, he, h⟩
      rw [this, sub_self, abs_zero]
      positivity
  refine ⟨⟨?_, fun x hx => (abs_le.1 (bound x hx)).1⟩, ⟨?_, fun x hx => (abs_le.1 (bound x hx)).2⟩⟩
  · exact ⟨NoteId, NoteId, NoteId, NoteId, inferInstance, inferInstance, inferInstance, inferInstance,
      exchangeTable C, exchangeNotes r s h, ⟨9, 0, 0⟩, exchangeTable_nested r s h C,
      fun _ _ => ⟨hC, le_rfl⟩, (exchange_change hr hs hh C).symm⟩
  · exact ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      oneClinician C, range (min s h), 0, fun e _ e' _ h => rfl, fun _ _ => ⟨hC, le_rfl⟩, by
        rw [oneClinician_remove, cappedSum_empty, oneClinician_sum hr, sub_zero]⟩

/-! ### Signed values -/

section Signed

variable {ι P D H : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H]

/-- The same notes with the opposite values. -/
def neg (T : NoteTable ι P D H) : NoteTable ι P D H := { T with weight := fun e => -T.weight e }

/-- **The signed sum.** One greedy scan for the notes with a positive weight, and one greedy scan for the absolute weights of the
notes with a negative weight. Each scan starts with all capacities. The result is the difference of the two sums. -/
noncomputable def signedSum (T : NoteTable ι P D H) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (E : Finset ι) : ℝ :=
  T.cappedSum r s h {e ∈ E | 0 < T.weight e} - T.neg.cappedSum r s h {e ∈ E | T.weight e < 0}

variable (T : NoteTable ι P D H)

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem Nested.filter {T : NoteTable ι P D H} {E : Finset ι} (hE : T.Nested E) (q : ι → Prop)
    [DecidablePred q] : T.Nested {e ∈ E | q e} :=
  fun e he e' he' => hE e (mem_filter.1 he).1 e' (mem_filter.1 he').1

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem signed_weights {E : Finset ι} {C : ℝ} (hw : ∀ e ∈ E, |T.weight e| ≤ C) :
    (∀ e ∈ ({e ∈ E | 0 < T.weight e} : Finset ι), 0 ≤ T.weight e ∧ T.weight e ≤ C) ∧
      ∀ e ∈ ({e ∈ E | T.weight e < 0} : Finset ι), 0 ≤ T.neg.weight e ∧ T.neg.weight e ≤ C := by
  constructor <;> intro e he <;> rw [mem_filter] at he <;> have := abs_le.1 (hw e he.1)
  · exact ⟨he.2.le, this.2⟩
  · simp only [neg]; constructor <;> linarith

omit [LinearOrder ι] [DecidableEq D] [DecidableEq H] in
private theorem removePatient_filter (E : Finset ι) (q : ι → Prop) [DecidablePred q] (p : P) :
    T.removePatient {e ∈ E | q e} p = {e ∈ T.removePatient E p | q e} := filter_comm _ _ _
omit [LinearOrder ι] [DecidableEq D] [DecidableEq H] in
private theorem removePatient_neg (E : Finset ι) (p : P) : T.neg.removePatient E p = T.removePatient E p := rfl
omit [LinearOrder ι] [DecidableEq P] [DecidableEq H] in
private theorem removeClinician_filter (E : Finset ι) (q : ι → Prop) [DecidablePred q] (d : D) :
    T.removeClinician {e ∈ E | q e} d = {e ∈ T.removeClinician E d | q e} := filter_comm _ _ _
omit [LinearOrder ι] [DecidableEq P] [DecidableEq H] in
private theorem removeClinician_neg (E : Finset ι) (d : D) : T.neg.removeClinician E d = T.removeClinician E d := rfl
omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] in
private theorem removeHospital_filter (E : Finset ι) (q : ι → Prop) [DecidablePred q] (x : H) :
    T.removeHospital {e ∈ E | q e} x = {e ∈ T.removeHospital E x | q e} := filter_comm _ _ _
omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] in
private theorem removeHospital_neg (E : Finset ι) (x : H) : T.neg.removeHospital E x = T.removeHospital E x := rfl

/-- Signed sum, nested ownership, removal of a patient: the change is at most `r p * C`. -/
theorem signedSum_patient {E : Finset ι} (hE : T.Nested E) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ e ∈ E, |T.weight e| ≤ C) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (p : P) :
    |T.signedSum r s h E - T.signedSum r s h (T.removePatient E p)| ≤ r p * C := by
  have h1 := T.nestedCaps_patient (hE.filter _) hC (signed_weights T hw).1 r s h p
  have h2 := T.neg.nestedCaps_patient (hE.filter _) hC (signed_weights T hw).2 r s h p
  rw [removePatient_filter] at h1 h2
  rw [removePatient_neg] at h2
  rw [signedSum, signedSum, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Signed sum, nested ownership, removal of a hospital: the change is at most `h x * C`. -/
theorem signedSum_hospital {E : Finset ι} (hE : T.Nested E) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ e ∈ E, |T.weight e| ≤ C) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) (x : H) :
    |T.signedSum r s h E - T.signedSum r s h (T.removeHospital E x)| ≤ h x * C := by
  have h1 := T.nestedCaps_hospital (hE.filter _) hC (signed_weights T hw).1 r s h x
  have h2 := T.neg.nestedCaps_hospital (hE.filter _) hC (signed_weights T hw).2 r s h x
  rw [removeHospital_filter] at h1 h2
  rw [removeHospital_neg] at h2
  rw [signedSum, signedSum, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Signed sum, nested ownership, removal of a clinician `d` in the hospital `x`: the change is at most `2 min (s d) (h x) * C`. -/
theorem signedSum_clinician {E : Finset ι} (hE : T.Nested E) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ e ∈ E, |T.weight e| ≤ C) (r : P → ℕ) (s : D → ℕ) (h : H → ℕ) {d : D} {x : H}
    (hd : ∀ e ∈ E, T.clinician e = d → T.hospital e = x) :
    |T.signedSum r s h E - T.signedSum r s h (T.removeClinician E d)| ≤ 2 * (min (s d) (h x) : ℕ) * C := by
  have h1 := T.nestedCaps_clinician (hE.filter _) hC (signed_weights T hw).1 r s h (d := d) (x := x)
    fun e he => hd e (mem_filter.1 he).1
  have h2 := T.neg.nestedCaps_clinician (hE.filter _) hC (signed_weights T hw).2 r s h (d := d) (x := x)
    fun e he => hd e (mem_filter.1 he).1
  rw [removeClinician_filter, abs_le] at h1 h2
  rw [removeClinician_neg] at h2
  rw [signedSum, signedSum, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Two tables that agree on the data set give the same sum. -/
private theorem cappedSum_congr {T T' : NoteTable ι P D H} {E : Finset ι}
    (h : ∀ e ∈ E, T.patient e = T'.patient e ∧ T.clinician e = T'.clinician e ∧
      T.hospital e = T'.hospital e ∧ T.weight e = T'.weight e) (r : P → ℕ) (s : D → ℕ) (c : H → ℕ) :
    T.cappedSum r s c E = T'.cappedSum r s c E := by
  have hscan : T.scan E = T'.scan E := by
    refine List.Perm.eq_of_pairwise' ((scan_pairwise T E).imp_of_mem fun {a b} ha hb hab => ?_)
      (scan_pairwise T' E) ((sort_perm_toList _ _).trans (sort_perm_toList _ _).symm)
    simpa only [Before, (h a ((mem_scan T).1 ha)).2.2.2, (h b ((mem_scan T).1 hb)).2.2.2] using hab
  have hgreedy : ∀ L : List ι, (∀ e ∈ L, e ∈ E) → ∀ A B J, T.greedy L A B J = T'.greedy L A B J := by
    intro L
    induction L with
    | nil => intros; simp [greedy]
    | cons e L ih =>
      intro hL A B J
      obtain ⟨h1, h2, h3, -⟩ := h e (hL e List.mem_cons_self)
      have ih' := ih fun e' he' => hL e' (List.mem_cons_of_mem _ he')
      simp only [greedy, h1, h2, h3, ih']
  have hacc : T.accepted r s c E = T'.accepted r s c E := by
    rw [accepted, accepted, hscan, hgreedy _ fun e he => (mem_scan T').1 he]
  rw [cappedSum, cappedSum, hacc]
  exact sum_congr rfl fun e he => (h e (((accepted_eq_iff T').1 rfl).1 he)).2.2.2

private theorem signedSum_of_pos {E : Finset ι} (hw : ∀ e ∈ E, 0 < T.weight e) (r : P → ℕ) (s : D → ℕ)
    (h : H → ℕ) : T.signedSum r s h E = T.cappedSum r s h E := by
  rw [signedSum, filter_true_of_mem hw, filter_false_of_mem fun e he => (hw e he).not_gt, cappedSum_empty, sub_zero]

end Signed

/-- The construction for a clinician and signed values. The groups 0 to 4 are those of `exchangeTable`. The group 5 has
notes of the protected clinician with fresh patients and the value `-C`. -/
def signedExchangeTable (C : ℝ) : NoteTable NoteId NoteId NoteId NoteId where
  patient e := if e.g = 1 ∨ e.g = 2 ∨ e.g = 4 then ⟨9, e.i, 0⟩ else e
  clinician e := if e.g = 2 ∨ e.g = 5 then ⟨9, 0, 0⟩ else e
  hospital e := if e.g = 0 ∨ e.g = 2 ∨ e.g = 3 ∨ e.g = 5 then ⟨9, 0, 0⟩ else e
  weight e := if e.g = 5 then -C else C

private theorem signedExchange_agree {C : ℝ} {e : NoteId} (he : e.g ≠ 5) :
    (signedExchangeTable C).patient e = (exchangeTable C).patient e ∧
      (signedExchangeTable C).clinician e = (exchangeTable C).clinician e ∧
      (signedExchangeTable C).hospital e = (exchangeTable C).hospital e ∧
      (signedExchangeTable C).weight e = (exchangeTable C).weight e := by
  simp [signedExchangeTable, exchangeTable, he]

private theorem signedExchange_nested (r s h : ℕ) (C : ℝ) :
    (signedExchangeTable C).Nested (exchangeNotes r s h ∪ block 5 (min s h) 1) := by
  intro e he e' he' hc
  rw [mem_union, mem_exchangeNotes, mem_block] at he he'
  simp only [signedExchangeTable] at hc ⊢
  split_ifs at hc ⊢ <;> simp only [NoteId.ext_iff] at * <;> omega

/-- The removal of the protected clinician increases the positive sum by `min(s, h) C` and decreases the negative sum by the same
amount. -/
theorem signedExchange_change {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {C : ℝ} (hC : 0 < C) :
    (signedExchangeTable C).signedSum (fun _ => r) (fun _ => s) (fun _ => h)
        (exchangeNotes r s h ∪ block 5 (min s h) 1) -
      (signedExchangeTable C).signedSum (fun _ => r) (fun _ => s) (fun _ => h)
        ((signedExchangeTable C).removeClinician (exchangeNotes r s h ∪ block 5 (min s h) 1) ⟨9, 0, 0⟩) =
      -(2 * (min s h : ℕ) * C) := by
  have hg : ∀ e ∈ exchangeNotes r s h, e.g ≠ 5 := by
    intro e he; rw [mem_exchangeNotes] at he; omega
  have hpos : ({e ∈ exchangeNotes r s h ∪ block 5 (min s h) 1 | 0 < (signedExchangeTable C).weight e} :
      Finset NoteId) = exchangeNotes r s h := by
    ext e
    rw [mem_filter, mem_union, mem_block]
    simp only [signedExchangeTable]
    by_cases h5 : e.g = 5
    · simp only [h5, ite_true, Left.neg_pos_iff, hC.not_gt, and_false, false_iff]
      exact fun he => hg e he h5
    · simp [h5, hC]
  have hneg : ({e ∈ exchangeNotes r s h ∪ block 5 (min s h) 1 | (signedExchangeTable C).weight e < 0} :
      Finset NoteId) = block 5 (min s h) 1 := by
    ext e
    rw [mem_filter, mem_union, mem_block]
    simp only [signedExchangeTable]
    by_cases h5 : e.g = 5
    · simp only [h5, ite_true, Left.neg_neg_iff, hC, and_true, true_and, or_iff_right_iff_imp]
      exact fun he => absurd h5 (hg e he)
    · simp [h5, hC.not_gt]
  -- the negative execution accepts all notes of the clinician, and it is empty after the deletion
  have hrem : (signedExchangeTable C).removeClinician (block 5 (min s h) 1) ⟨9, 0, 0⟩ = ∅ := by
    refine filter_false_of_mem fun e he => ?_
    rw [mem_block] at he
    simp [signedExchangeTable, he.1]
  have hN : (signedExchangeTable C).neg.cappedSum (fun _ => r) (fun _ => s) (fun _ => h) (block 5 (min s h) 1) =
      (min s h : ℕ) * C := by
    rw [cappedSum, accepted_eq_self]
    · rw [sum_block]; simp [neg, signedExchangeTable]
    · intro x
      refine le_trans (card_le_one.2 fun a ha b hb => ?_) hr
      rw [mem_filter, mem_block] at ha hb
      have h1 := ha.2
      have h2 := hb.2
      simp only [neg, signedExchangeTable] at h1 h2
      rw [ite_eq_right (by omega)] at h1 h2
      exact h1.trans h2.symm
    · intro x; exact (card_filter_le _ _).trans (by rw [card_block]; omega)
    · intro x; exact (card_filter_le _ _).trans (by rw [card_block]; omega)
  have hP : (signedExchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩ =
      (exchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩ :=
    filter_congr fun e he => by rw [(signedExchange_agree (hg e he)).2.1]
  rw [signedSum, signedSum, ← removeClinician_filter, ← removeClinician_filter, hpos, hneg, hrem, cappedSum_empty,
    hN, hP, cappedSum_congr (fun e he => signedExchange_agree (hg e he)),
    cappedSum_congr (E := (exchangeTable C).removeClinician (exchangeNotes r s h) ⟨9, 0, 0⟩)
      (fun e he => signedExchange_agree (hg e (filter_subset _ _ he)))]
  linarith [exchange_change hr hs hh C]

/-- All values of `|S(E) - S(E - p)|` for the signed sum `S`: over all finite data sets with nested ownership and weights in
`[-C, C]`, and all patients `p`. -/
def signedPatientChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (p : P), T.Nested E ∧ (∀ e ∈ E, |T.weight e| ≤ C) ∧
    x = |T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removePatient E p)|}

/-- All values of `|S(E) - S(E - d)|` for clinicians `d`, for the same data sets as in `signedPatientChanges`. -/
def signedClinicianChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (d : D), T.Nested E ∧ (∀ e ∈ E, |T.weight e| ≤ C) ∧
    x = |T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removeClinician E d)|}

/-- All values of `|S(E) - S(E - x₀)|` for hospitals `x₀`, for the same data sets as in `signedPatientChanges`. -/
def signedHospitalChanges (r s h : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (x₀ : H), T.Nested E ∧ (∀ e ∈ E, |T.weight e| ≤ C) ∧
    x = |T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removeHospital E x₀)|}

/-- **The exact constants for signed weights**, for `C > 0` and positive uniform capacities: `r C` for a patient,
`2 min(s, h) C` for a clinician, `h C` for a hospital. All three are attained. -/
theorem signedChanges_isGreatest {r s h : ℕ} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {C : ℝ} (hC : 0 < C) :
    IsGreatest (signedPatientChanges r s h C) (r * C) ∧
      IsGreatest (signedClinicianChanges r s h C) (2 * (min s h : ℕ) * C) ∧
      IsGreatest (signedHospitalChanges r s h C) (h * C) := by
  have hC' : |C| ≤ C := (abs_of_pos hC).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      onePatient C, range r, 0, fun e _ e' _ h => h, fun _ _ => hC', ?_⟩
    rw [onePatient_remove, signedSum_of_pos _ (fun _ _ => hC), signedSum_of_pos _ (by simp), cappedSum_empty,
      onePatient_sum hs hh, sub_zero, abs_of_nonneg (by positivity)]
  · rintro x ⟨ι, P, D, H, _, _, _, _, T, E, p, hE, hw, rfl⟩
    exact T.signedSum_patient hE hC.le hw _ _ _ p
  · refine ⟨NoteId, NoteId, NoteId, NoteId, inferInstance, inferInstance, inferInstance, inferInstance,
      signedExchangeTable C, exchangeNotes r s h ∪ block 5 (min s h) 1, ⟨9, 0, 0⟩, signedExchange_nested r s h C,
      fun e _ => ?_, ?_⟩
    · simp only [signedExchangeTable]
      split_ifs <;> simp [abs_of_pos hC]
    · rw [signedExchange_change hr hs hh hC, abs_neg, abs_of_nonneg (by positivity)]
  · rintro x ⟨ι, P, D, H, _, _, _, _, T, E, d, hE, hw, rfl⟩
    by_cases hd : ∃ e ∈ E, T.clinician e = d
    · obtain ⟨e, he, hed⟩ := hd
      exact T.signedSum_clinician hE hC.le hw _ _ _ (x := T.hospital e) fun e' he' hd' =>
        hE _ he' _ he (hd'.trans hed.symm)
    · have : T.removeClinician E d = E := filter_true_of_mem fun e he h => hd ⟨e, he, h⟩
      rw [this, sub_self, abs_zero]
      positivity
  · refine ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      oneHospital C, range h, 0, fun e _ e' _ h => rfl, fun _ _ => hC', ?_⟩
    rw [oneHospital_remove, signedSum_of_pos _ (fun _ _ => hC), signedSum_of_pos _ (by simp), cappedSum_empty,
      oneHospital_sum hr hs, sub_zero, abs_of_nonneg (by positivity)]
  · rintro x ⟨ι, P, D, H, _, _, _, _, T, E, x₀, hE, hw, rfl⟩
    exact T.signedSum_hospital hE hC.le hw _ _ _ x₀

/-- **The three sensitivities in the form of the library.** The neighbours differ by the addition or the removal of all notes of
one owner. The conditions are for the whole table and not only for one data set: each clinician works in one hospital, and
each weight is in `[-C, C]`. The conclusion is for all finite data sets from this table. The capacities are uniform. -/
theorem signedSum_sens {ι P D H : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H]
    (T : NoteTable ι P D H) (hT : ∀ e e', T.clinician e = T.clinician e' → T.hospital e = T.hospital e')
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ e, |T.weight e| ≤ C) (r s h : ℕ) :
    Sens (fun E E' => ∃ p, E' = T.removePatient E p ∨ E = T.removePatient E' p) (r * C)
        (T.signedSum (fun _ => r) (fun _ => s) (fun _ => h)) ∧
      Sens (fun E E' => ∃ d, E' = T.removeClinician E d ∨ E = T.removeClinician E' d) (2 * (min s h : ℕ) * C)
        (T.signedSum (fun _ => r) (fun _ => s) (fun _ => h)) ∧
      Sens (fun E E' => ∃ x, E' = T.removeHospital E x ∨ E = T.removeHospital E' x) (h * C)
        (T.signedSum (fun _ => r) (fun _ => s) (fun _ => h)) := by
  have hN : ∀ E, T.Nested E := fun E e _ e' _ => hT e e'
  have hd : ∀ (E : Finset ι) (d : D), |T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) E -
      T.signedSum (fun _ => r) (fun _ => s) (fun _ => h) (T.removeClinician E d)| ≤ 2 * (min s h : ℕ) * C := by
    intro E d
    by_cases hd : ∃ e, T.clinician e = d
    · obtain ⟨e, he⟩ := hd
      exact T.signedSum_clinician (hN E) hC (fun e _ => hw e) _ _ _ (x := T.hospital e)
        fun e' _ hd' => hT _ _ (hd'.trans he.symm)
    · have : T.removeClinician E d = E := filter_true_of_mem fun e _ h => hd ⟨e, h⟩
      rw [this, sub_self, abs_zero]
      positivity
  refine ⟨?_, ?_, ?_⟩
  · rintro E E' ⟨p, rfl | rfl⟩
    · exact T.signedSum_patient (hN E) hC (fun e _ => hw e) _ _ _ p
    · rw [dist_comm]; exact T.signedSum_patient (hN E') hC (fun e _ => hw e) _ _ _ p
  · rintro E E' ⟨d, rfl | rfl⟩
    · exact hd E d
    · rw [dist_comm]; exact hd E' d
  · rintro E E' ⟨x, rfl | rfl⟩
    · exact T.signedSum_hospital (hN E) hC (fun e _ => hw e) _ _ _ x
    · rw [dist_comm]; exact T.signedSum_hospital (hN E') hC (fun e _ => hw e) _ _ _ x

/-! ### Crossing ownership -/

section Crossing

variable {ι P D H : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H]

/-- Two notes have a common owner of the kind `t`: patient, clinician, hospital. -/
private def Share (T : NoteTable ι P D H) : Fin 3 → ι → ι → Prop
  | 0, e, e' => T.patient e = T.patient e'
  | 1, e, e' => T.clinician e = T.clinician e'
  | 2, e, e' => T.hospital e = T.hospital e'

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem Share.symm {T : NoteTable ι P D H} : ∀ {t : Fin 3} {a b : ι}, T.Share t a b → T.Share t b a
  | 0, _, _, h => Eq.symm h
  | 1, _, _, h => Eq.symm h
  | 2, _, _, h => Eq.symm h

omit [LinearOrder ι] [DecidableEq P] [DecidableEq D] [DecidableEq H] in
private theorem Share.trans {T : NoteTable ι P D H} :
    ∀ {t : Fin 3} {a b c : ι}, T.Share t a b → T.Share t b c → T.Share t a c
  | 0, _, _, _, h, h' => Eq.trans h h'
  | 1, _, _, _, h, h' => Eq.trans h h'
  | 2, _, _, _, h, h' => Eq.trans h h'

omit [LinearOrder ι] in
private theorem card_fiber_le_one_iff {X : Type*} [DecidableEq X] (own : ι → X) (S : Finset ι) :
    (∀ x, #{e ∈ S | own e = x} ≤ 1) ↔ ∀ e ∈ S, ∀ e' ∈ S, own e = own e' → e = e' := by
  simp only [card_le_one, mem_filter, and_imp]
  exact ⟨fun h e he e' he' hee => h _ e he hee e' he' rfl,
    fun h x a ha hax b hb hbx => h a ha b hb (hax.trans hbx.symm)⟩

/-- Unit capacities and equal weights: the accepted set is the set in which no two notes have a common owner, and
each other note has a common owner with an earlier accepted note. -/
theorem accepted_unit_iff {T : NoteTable ι P D H} {C : ℝ} (hw : ∀ e, T.weight e = C) {E S : Finset ι} :
    T.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) E = S ↔ S ⊆ E ∧
      (∀ e ∈ S, ∀ e' ∈ S, T.patient e = T.patient e' ∨ T.clinician e = T.clinician e' ∨
        T.hospital e = T.hospital e' → e = e') ∧
      ∀ e ∈ E, e ∉ S → ∃ e' ∈ S, e' < e ∧ (T.patient e' = T.patient e ∨ T.clinician e' = T.clinician e ∨
        T.hospital e' = T.hospital e) := by
  rw [accepted_eq_iff]
  simp only [card_fiber_le_one_iff, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos,
    before_const hw]
  refine and_congr_right fun hS => ?_
  rw [← and_assoc, ← and_assoc, and_congr_left_iff.2 fun _ => ?_]
  · refine and_congr_right fun _ => forall₂_congr fun e he => forall_congr' fun he' => ?_
    have h1 : ∀ {q : ι → Prop} [DecidablePred q], ({e' ∈ S | q e' ∧ e' ≤ e}).Nonempty ↔
        ∃ e' ∈ S, e' < e ∧ q e' := by
      intro q _
      simp only [Finset.Nonempty, mem_filter]
      exact exists_congr fun a => ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2.2 (by rintro rfl; exact he' h.1), h.2.1⟩,
        fun h => ⟨h.1, h.2.2, h.2.1.le⟩⟩
    simp only [h1]
    constructor
    · rintro (⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩)
      exacts [⟨a, h1, h2, Or.inl h3⟩, ⟨a, h1, h2, Or.inr (Or.inl h3)⟩, ⟨a, h1, h2, Or.inr (Or.inr h3)⟩]
    · rintro ⟨a, h1, h2, h3 | h3 | h3⟩
      exacts [Or.inl ⟨a, h1, h2, h3⟩, Or.inr (Or.inl ⟨a, h1, h2, h3⟩), Or.inr (Or.inr ⟨a, h1, h2, h3⟩)]
  · constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ e he e' he' (h | h | h)
      exacts [h1 e he e' he' h, h2 e he e' he' h, h3 e he e' he' h]
    · intro h
      exact ⟨⟨fun e he e' he' h' => h e he e' he' (Or.inl h'),
        fun e he e' he' h' => h e he e' he' (Or.inr (Or.inl h'))⟩,
        fun e he e' he' h' => h e he e' he' (Or.inr (Or.inr h'))⟩

omit [DecidableEq P] [DecidableEq D] [DecidableEq H] in
/-- The bound for the numbers of blocked notes: `Y` has at most twice as many notes as `X`, if no two notes of `Y`
have a common owner, each note of `Y` is blocked by an earlier note of `X`, and each note of `X` has one kind of
owner that cannot block a note of `Y`. -/
private theorem card_le_two_mul (T : NoteTable ι P D H) {X Y : Finset ι}
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ t, T.Share t y y' → y = y')
    (hblock : ∀ y ∈ Y, ∃ x ∈ X, ∃ t, T.Share t x y ∧ x < y)
    (hX : ∀ x ∈ X, ∃ t, ∀ y ∈ Y, T.Share t x y → ¬ x < y) : #Y ≤ 2 * #X := by
  choose! f hf t ht using hblock
  choose! t₀ ht₀ using hX
  have hmaps : ∀ y ∈ Y, (⟨f y, t y⟩ : (_ : ι) × Fin 3) ∈ X.sigma fun x => univ.erase (t₀ x) := by
    intro y hy
    refine mem_sigma.2 ⟨hf y hy, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
    exact ht₀ (f y) (hf y hy) y hy (h ▸ (ht y hy).1) (ht y hy).2
  have hinj : Set.InjOn (fun y => (⟨f y, t y⟩ : (_ : ι) × Fin 3)) Y := by
    intro y hy y' hy' h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    have h1 := (ht y hy).1
    have h2 := (ht y' hy').1
    rw [← h.1, ← h.2] at h2
    exact hY y hy y' hy' _ (h1.symm.trans h2)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [card_sigma]
  simp [mul_comm]

/-- **Upper bound for crossing ownership.** All capacities and weights are `1`. There is no condition on the ownership. The
removal of one patient changes the sum by at most `⌈n / 3⌉`, where `n` is the number of notes. -/
theorem crossing_bound (T : NoteTable ι P D H) (hw : ∀ e, T.weight e = 1) (E : Finset ι) (p : P) :
    |T.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) E -
      T.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (T.removePatient E p)| ≤ (#E ⌈/⌉ 3 : ℕ) := by
  obtain ⟨S, hS⟩ : ∃ S, T.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) E = S := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S, T.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) (T.removePatient E p) = S := ⟨_, rfl⟩
  rw [cappedSum, cappedSum, hS, hS']
  obtain ⟨hsub, hind, hrej⟩ := (accepted_unit_iff hw).1 hS
  obtain ⟨hsub', hind', hrej'⟩ := (accepted_unit_iff hw).1 hS'
  have share : ∀ {a b : ι}, (T.patient a = T.patient b ∨ T.clinician a = T.clinician b ∨
      T.hospital a = T.hospital b) ↔ ∃ t, T.Share t a b := by
    intro a b
    simp [Fin.exists_fin_succ, Share]
  simp only [share] at hind hrej hind' hrej'
  have hE' : ∀ e, e ∈ T.removePatient E p ↔ e ∈ E ∧ T.patient e ≠ p := fun e => mem_filter
  -- the notes that are accepted in one execution only
  have h1 : #(S' \ S) ≤ 2 * #(S \ S') := by
    refine T.card_le_two_mul (fun y hy y' hy' t h => ?_) (fun y hy => ?_) fun x hx => ?_
    · exact hind' y (mem_sdiff.1 hy).1 y' (mem_sdiff.1 hy').1 ⟨t, h⟩
    · obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      obtain ⟨x, hx, hxy, t, ht⟩ := hrej y ((hE' y).1 (hsub' hy1)).1 hy2
      refine ⟨x, mem_sdiff.2 ⟨hx, fun hx' => ?_⟩, t, ht, hxy⟩
      exact hxy.ne (hind' x hx' y hy1 ⟨t, ht⟩)
    · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      by_cases hp : T.patient x = p
      · refine ⟨0, fun y hy h _ => ?_⟩
        exact ((hE' y).1 (hsub' (mem_sdiff.1 hy).1)).2 (Eq.trans (Eq.symm h) hp)
      · obtain ⟨y₀, hy₀, hlt, t, ht⟩ := hrej' x ((hE' x).2 ⟨hsub hx1, hp⟩) hx2
        refine ⟨t, fun y hy h hxy => ?_⟩
        have := hind' y₀ hy₀ y (mem_sdiff.1 hy).1 ⟨t, ht.trans h⟩
        exact absurd (hlt.trans hxy) (this ▸ lt_irrefl _)
  have h2 : #{e ∈ S \ S' | T.patient e ≠ p} ≤ 2 * #(S' \ S) := by
    refine T.card_le_two_mul (fun y hy y' hy' t h => ?_) (fun y hy => ?_) fun x hx => ?_
    · exact hind y (mem_sdiff.1 (mem_filter.1 hy).1).1 y' (mem_sdiff.1 (mem_filter.1 hy').1).1 ⟨t, h⟩
    · obtain ⟨hy0, hp⟩ := mem_filter.1 hy
      obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy0
      obtain ⟨x, hx, hxy, t, ht⟩ := hrej' y ((hE' y).2 ⟨hsub hy1, hp⟩) hy2
      refine ⟨x, mem_sdiff.2 ⟨hx, fun hx' => ?_⟩, t, ht, hxy⟩
      exact hxy.ne (hind x hx' y hy1 ⟨t, ht⟩)
    · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨y₀, hy₀, hlt, t, ht⟩ := hrej x ((hE' x).1 (hsub' hx1)).1 hx2
      refine ⟨t, fun y hy h hxy => ?_⟩
      have := hind y₀ hy₀ y (mem_sdiff.1 (mem_filter.1 hy).1).1 ⟨t, ht.trans h⟩
      exact absurd (hlt.trans hxy) (this ▸ lt_irrefl _)
  -- at most one accepted note belongs to the patient `p`
  have h3 : #{e ∈ S \ S' | ¬ T.patient e ≠ p} ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, not_not, mem_sdiff] at ha hb
    exact hind a ha.1.1 b hb.1.1 ⟨0, Eq.trans ha.2 hb.2.symm⟩
  have h4 := card_filter_add_card_filter_not (s := S \ S') (fun e => T.patient e ≠ p)
  have h5 : #(S \ S') + #(S' \ S) ≤ #E := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun a ha hb => (mem_sdiff.1 hb).2 (mem_sdiff.1 ha).1)]
    refine card_le_card (union_subset (sdiff_subset.trans hsub) (sdiff_subset.trans (hsub'.trans ?_)))
    exact filter_subset _ _
  have h6 := card_sdiff_add_card_inter S S'
  have h7 := card_sdiff_add_card_inter S' S
  rw [inter_comm] at h7
  have h8 : #S ≤ #S' + #E ⌈/⌉ 3 ∧ #S' ≤ #S + #E ⌈/⌉ 3 := by
    rw [Nat.ceilDiv_eq_add_pred_div]; omega
  simp only [hw, sum_const, nsmul_eq_mul, mul_one]
  rw [abs_le]
  have h9 : (#S : ℝ) ≤ #S' + (#E ⌈/⌉ 3 : ℕ) := by exact_mod_cast h8.1
  have h10 : (#S' : ℝ) ≤ #S + (#E ⌈/⌉ 3 : ℕ) := by exact_mod_cast h8.2
  constructor <;> linarith

end Crossing

/-- The alternating chain. The notes `0, …, 3 k`: note `3 i` shares the clinician with note `3 i + 1`, and note `3 i + 1`
shares the hospital with note `3 i + 2` and the patient with note `3 i + 3`. All other owners have one note. All weights are `1`. -/
def chainTable (k : ℕ) : NoteTable ℕ ℕ ℕ ℕ where
  patient e := if e % 3 = 0 ∧ e ≤ 3 * k then e - 2 else e
  clinician e := if e % 3 = 1 ∧ e ≤ 3 * k then e - 1 else e
  hospital e := if e % 3 = 2 ∧ e ≤ 3 * k then e - 1 else e
  weight _ := 1

/-- With the patient `0`: all notes of the chain except the notes `3 i + 1` are accepted. The notes after `3 k` have no common
owner with another note, and they are accepted. -/
theorem chain_accepted (k n : ℕ) :
    (chainTable k).accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) (range n) =
      {e ∈ range n | e % 3 ≠ 1 ∨ 3 * k < e} := by
  refine (accepted_unit_iff (C := 1) fun _ => rfl).2 ⟨filter_subset _ _, ?_, ?_⟩
  · intro e he e' he' h
    simp only [mem_filter, mem_range, chainTable] at he he' h
    split_ifs at h <;> omega
  · intro e he he'
    simp only [mem_filter, mem_range, chainTable] at he he' ⊢
    refine ⟨e - 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
    split_ifs <;> omega

/-- Without the patient `0`: only the notes `3 i + 1` of the chain are accepted, and the notes after `3 k`. -/
theorem chain_accepted_remove {k n : ℕ} (hn : 3 * k < n) :
    (chainTable k).accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) ((chainTable k).removePatient (range n) 0) =
      {e ∈ range n | e % 3 = 1 ∨ 3 * k < e} := by
  have hp : ∀ e, (chainTable k).patient e = 0 ↔ e = 0 := by
    intro e; simp only [chainTable]; split_ifs <;> omega
  have hE : (chainTable k).removePatient (range n) 0 = {e ∈ range n | e ≠ 0} := by
    ext e; simp [removePatient, hp]
  rw [hE]
  refine (accepted_unit_iff (C := 1) fun _ => rfl).2 ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [mem_filter, mem_range] at he ⊢; omega
  · intro e he e' he' h
    simp only [mem_filter, mem_range, chainTable] at he he' h
    split_ifs at h <;> omega
  · intro e he he'
    simp only [mem_filter, mem_range, chainTable] at he he' ⊢
    by_cases h2 : e % 3 = 2
    · refine ⟨e - 1, by omega, by omega, Or.inr (Or.inr ?_)⟩
      split_ifs <;> omega
    · refine ⟨e - 2, by omega, by omega, Or.inl ?_⟩
      split_ifs <;> omega

private theorem card_chain (k : ℕ) : #{e ∈ range (3 * k + 1) | e % 3 ≠ 1} = 2 * k + 1 ∧
    #{e ∈ range (3 * k + 1) | e % 3 = 1} = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 := by ring
    rw [h]
    simp only [range_add_one (n := 3 * k + 1 + 1 + 1), range_add_one (n := 3 * k + 1 + 1),
      range_add_one (n := 3 * k + 1), filter_insert]
    have h1 : (3 * k + 1) % 3 = 1 := by omega
    have h2 : (3 * k + 1 + 1) % 3 = 2 := by omega
    have h3 : (3 * k + 1 + 1 + 1) % 3 = 0 := by omega
    simp only [h1, h2, h3]
    norm_num
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp)]
    simp only [ne_eq] at ih
    omega

private theorem card_chain_extra {k n : ℕ} (hn : 3 * k < n) (q : ℕ → Prop) [DecidablePred q] :
    #{e ∈ range n | q e ∨ 3 * k < e} = #{e ∈ range (3 * k + 1) | q e} + (n - (3 * k + 1)) := by
  have h : ({e ∈ range n | q e ∨ 3 * k < e} : Finset ℕ) =
      {e ∈ range (3 * k + 1) | q e} ∪ Ico (3 * k + 1) n := by
    ext e
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    by_cases hq : q e <;>
      simp only [hq, true_or, false_or, and_true, and_false] <;> omega
  rw [h, card_union_of_disjoint, Nat.card_Ico]
  rw [disjoint_left]
  intro a ha hb
  simp only [mem_filter, mem_range, mem_Ico] at ha hb
  omega

/-- The two sums for the chain and `n - (3 k + 1)` additional notes. -/
theorem chain_sums {k n : ℕ} (hn : 3 * k < n) :
    (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (range n) = 2 * k + 1 + (n - (3 * k + 1) : ℕ) ∧
    (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) ((chainTable k).removePatient (range n) 0) =
      k + (n - (3 * k + 1) : ℕ) := by
  rw [cappedSum, cappedSum, chain_accepted, chain_accepted_remove hn]
  have hw : ∀ e, (chainTable k).weight e = 1 := fun _ => rfl
  simp only [hw, sum_const, nsmul_eq_mul, mul_one, card_chain_extra hn, card_chain]
  push_cast
  exact ⟨rfl, rfl⟩

/-- **The family for crossing ownership.** `3 k + 1` notes, all capacities and weights `1`. The patient `0` has one note. The sum is
`2 k + 1` with this patient and `k` without this patient. The change `k + 1` has no bound. -/
theorem crossing_family (k : ℕ) :
    #{e ∈ range (3 * k + 1) | (chainTable k).patient e = 0} = 1 ∧
    (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (range (3 * k + 1)) = 2 * k + 1 ∧
    (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1)
      ((chainTable k).removePatient (range (3 * k + 1)) 0) = k ∧
    (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (range (3 * k + 1)) -
      (chainTable k).cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1)
        ((chainTable k).removePatient (range (3 * k + 1)) 0) = k + 1 := by
  obtain ⟨h1, h2⟩ := chain_sums (k := k) (n := 3 * k + 1) (by omega)
  refine ⟨?_, by simpa using h1, by simpa using h2, by rw [h1, h2]; ring⟩
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext e
  rw [mem_filter, mem_range, mem_singleton]
  simp only [chainTable]
  split_ifs <;> omega

/-- All values of `|F(E) - F(E - p)|`: over all data sets with `n` notes of weight `1`, with any ownership, unit capacities, and
all patients `p`. -/
def crossingChanges (n : ℕ) : Set ℝ :=
  {x | ∃ (ι P D H : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (_ : DecidableEq H)
    (T : NoteTable ι P D H) (E : Finset ι) (p : P), (∀ e, T.weight e = 1) ∧ #E = n ∧
    x = |T.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) E -
      T.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (T.removePatient E p)|}

/-- **The exact constant for arbitrary ownership**, with unit capacities and unit weights. For `n ≥ 1` notes the largest
absolute change of the sum by the removal of one patient is `⌈n / 3⌉`, and it is attained. The maximum is over all ownership
maps, so nested data sets are included. For `n = 1` no data set has crossing ownership, and the maximum is `1`. -/
theorem crossingChanges_isGreatest {n : ℕ} (hn : 0 < n) :
    IsGreatest (crossingChanges n) (n ⌈/⌉ 3 : ℕ) := by
  constructor
  · refine ⟨ℕ, ℕ, ℕ, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
      chainTable ((n - 1) / 3), range n, 0, fun _ => rfl, card_range n, ?_⟩
    obtain ⟨h1, h2⟩ := chain_sums (k := (n - 1) / 3) (n := n) (by omega)
    have h3 : n ⌈/⌉ 3 = (n - 1) / 3 + 1 := by rw [Nat.ceilDiv_eq_add_pred_div]; omega
    rw [h1, h2, h3, Nat.cast_add_one, eq_comm]
    have h4 : ∀ a b : ℝ, 2 * a + 1 + b - (a + b) = a + 1 := fun a b => by ring
    rw [h4]
    exact abs_of_nonneg (by positivity)
  · rintro x ⟨ι, P, D, H, _, _, _, _, T, E, p, hw, rfl, rfl⟩
    exact T.crossing_bound hw E p

/-- Seven notes with crossing ownership. The identifiers of the report are `1, …, 7`; here they are `0, …, 6`. For example,
the clinician `0` has the note `0` in the hospital `0` and the note `1` in the hospital `1`. -/
def sevenNotes : NoteTable (Fin 7) (Fin 5) (Fin 5) (Fin 5) where
  patient := ![0, 1, 2, 1, 3, 2, 4]
  clinician := ![0, 0, 1, 2, 3, 4, 1]
  hospital := ![0, 1, 0, 2, 1, 3, 4]
  weight _ := 1

/-- **A concrete example.** All capacities are `1`. With the patient `0` (who has one note) the sum is `5`. Without this patient the sum
is `2`. The change is `3`. -/
theorem sevenNotes_change :
    sevenNotes.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) univ = {0, 3, 4, 5, 6} ∧
    sevenNotes.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) (sevenNotes.removePatient univ 0) = {1, 2} ∧
    sevenNotes.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) univ = 5 ∧
    sevenNotes.cappedSum (fun _ => 1) (fun _ => 1) (fun _ => 1) (sevenNotes.removePatient univ 0) = 2 := by
  have h1 : sevenNotes.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) univ = {0, 3, 4, 5, 6} :=
    (accepted_unit_iff (C := 1) fun _ => rfl).2 (by decide)
  have h2 : sevenNotes.accepted (fun _ => 1) (fun _ => 1) (fun _ => 1) (sevenNotes.removePatient univ 0) =
      {1, 2} := (accepted_unit_iff (C := 1) fun _ => rfl).2 (by decide)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [cappedSum, h1]; simp [sevenNotes]
  · rw [cappedSum, h2]; simp [sevenNotes]

end NoteTable

/-! ### Two caps one after the other -/

section Sequential

variable {ι P D : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq D]

/-- The first `k` notes of each owner, in the order of the identifiers: a note stays if fewer than `k` notes of the same owner are
before it. -/
def firstNotes {X : Type*} [DecidableEq X] (k : ℕ) (own : ι → X) (E : Finset ι) : Finset ι :=
  {e ∈ E | #{e' ∈ E | own e' = own e ∧ e' < e} < k}

/-- **Two passes.** First the first `r` notes of each patient. Then, in the result, the first `s` notes of each clinician. -/
def sequentialCaps (pat : ι → P) (cli : ι → D) (r s : ℕ) (E : Finset ι) : Finset ι :=
  firstNotes s cli (firstNotes r pat E)

section First

variable {X : Type*} [DecidableEq X] (k : ℕ) (own : ι → X)

private theorem mem_firstNotes {E : Finset ι} {e : ι} :
    e ∈ firstNotes k own E ↔ e ∈ E ∧ #{e' ∈ E | own e' = own e ∧ e' < e} < k := mem_filter

private theorem firstNotes_subset (E : Finset ι) : firstNotes k own E ⊆ E := filter_subset _ _

/-- The ordered-prefix lemma: a selected note of a larger set stays selected in a smaller set that contains it. -/
theorem firstNotes_inter_subset {A B : Finset ι} (h : A ⊆ B) :
    firstNotes k own B ∩ A ⊆ firstNotes k own A := by
  intro e he
  rw [mem_inter, mem_firstNotes] at he
  rw [mem_firstNotes]
  exact ⟨he.2, (card_le_card (filter_subset_filter _ h)).trans_lt he.1.2⟩

/-- Each owner keeps `min k n` of the `n` notes. -/
theorem card_firstNotes_owner (E : Finset ι) (x : X) :
    #{e ∈ firstNotes k own E | own e = x} = min k #{e ∈ E | own e = x} := by
  induction E using Finset.induction_on_max with
  | empty => simp [firstNotes]
  | insert a E ha ih =>
    have haE : a ∉ E := fun h => lt_irrefl _ (ha a h)
    -- the predecessors of the earlier notes do not change
    have h1 : ∀ e ∈ E, ({e' ∈ insert a E | own e' = own e ∧ e' < e} : Finset ι) =
        {e' ∈ E | own e' = own e ∧ e' < e} := by
      intro e he
      rw [filter_insert, ite_eq_right fun h => lt_asymm h.2 (ha e he)]
    have h2 : ({e' ∈ insert a E | own e' = own a ∧ e' < a} : Finset ι) = {e' ∈ E | own e' = own a} := by
      ext e'
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, h3, h4⟩
        · exact absurd h4 (lt_irrefl _)
        · exact ⟨h, h3⟩
      · rintro ⟨h, h3⟩; exact ⟨Or.inr h, h3, ha _ h⟩
    have h3 : firstNotes k own (insert a E) =
        if #{e' ∈ E | own e' = own a} < k then insert a (firstNotes k own E) else firstNotes k own E := by
      have h4 : ({e ∈ E | #{e' ∈ insert a E | own e' = own e ∧ e' < e} < k} : Finset ι) = firstNotes k own E :=
        filter_congr fun e he => by rw [h1 e he]
      rw [firstNotes, filter_insert, h2, h4]
    have haF : a ∉ firstNotes k own E := fun h => haE (firstNotes_subset k own E h)
    rw [h3, filter_insert]
    by_cases hx : own a = x
    · subst hx
      rw [ite_eq_left rfl, card_insert_of_notMem (by simp [haE])]
      split_ifs with h5
      · rw [filter_insert, ite_eq_left rfl, card_insert_of_notMem (by simp [haF]), ih]; omega
      · rw [ih]; omega
    · rw [ite_eq_right hx]
      split_ifs with h5
      · rw [filter_insert, ite_eq_right hx, ih]
      · exact ih

private theorem card_firstNotes_mono {A B : Finset ι} (h : A ⊆ B) :
    #(firstNotes k own A) ≤ #(firstNotes k own B) := by
  have key : ∀ E ⊆ B, #(firstNotes k own E) = ∑ x ∈ B.image own, min k #{e ∈ E | own e = x} := by
    intro E hE
    rw [card_eq_sum_card_fiberwise (f := own) (t := B.image own)]
    · exact sum_congr rfl fun x _ => card_firstNotes_owner k own E x
    · intro e he
      exact mem_image_of_mem _ (hE (firstNotes_subset k own E he))
  rw [key A h, key B subset_rfl]
  exact sum_le_sum fun x _ => min_le_min le_rfl (card_le_card (filter_subset_filter _ h))

/-- `#(B \ A)` more notes add at most `#(B \ A)` selected notes. -/
theorem card_firstNotes_sdiff_le {A B : Finset ι} (h : A ⊆ B) :
    #(firstNotes k own B \ firstNotes k own A) ≤ #(B \ A) := by
  refine card_le_card fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_sdiff.1 he
  exact mem_sdiff.2 ⟨firstNotes_subset _ _ _ h1,
    fun hA => h2 (firstNotes_inter_subset k own h (mem_inter.2 ⟨h1, hA⟩))⟩

/-- `#(B \ A)` more notes displace at most `#(B \ A)` selected notes. -/
theorem card_firstNotes_sdiff_le' {A B : Finset ι} (h : A ⊆ B) :
    #(firstNotes k own A \ firstNotes k own B) ≤ #(B \ A) := by
  refine le_trans ?_ (card_firstNotes_sdiff_le k own h)
  have h1 := card_sdiff_add_card_inter (firstNotes k own A) (firstNotes k own B)
  have h2 := card_sdiff_add_card_inter (firstNotes k own B) (firstNotes k own A)
  have h3 := card_firstNotes_mono k own h
  rw [inter_comm] at h2
  omega

/-- The notes of one owner have no effect on the selection for the other owners. -/
private theorem firstNotes_remove_owner (E : Finset ι) (x : X) :
    firstNotes k own {e ∈ E | own e ≠ x} = {e ∈ firstNotes k own E | own e ≠ x} := by
  ext e
  simp only [mem_firstNotes, mem_filter]
  have h : own e ≠ x → ({e' ∈ {e ∈ E | own e ≠ x} | own e' = own e ∧ e' < e} : Finset ι) =
      {e' ∈ E | own e' = own e ∧ e' < e} := by
    intro hx
    ext e'
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1 ▸ hx⟩, h.2⟩⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h h2 ▸ h3⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, (h h3).symm ▸ h2⟩

private theorem firstNotes_eq_self {E : Finset ι} (h : ∀ x, #{e ∈ E | own e = x} ≤ k) :
    firstNotes k own E = E := by
  refine filter_true_of_mem fun e he => lt_of_lt_of_le (card_lt_card ?_) (h (own e))
  refine (ssubset_iff_of_subset fun e' he' => ?_).2 ⟨e, by simp [he], by simp⟩
  simp only [mem_filter] at he' ⊢
  exact ⟨he'.1, he'.2.1⟩

end First

variable (pat : ι → P) (cli : ι → D) (r s : ℕ) (E : Finset ι)

/-- **Two passes, removal of a patient.** At most `2 r` selections change. -/
theorem sequentialCaps_patient (p : P) :
    #(symmDiff (sequentialCaps pat cli r s E) (sequentialCaps pat cli r s {e ∈ E | pat e ≠ p})) ≤ 2 * r := by
  have hsub : firstNotes r pat {e ∈ E | pat e ≠ p} ⊆ firstNotes r pat E := by
    rw [firstNotes_remove_owner]; exact filter_subset _ _
  have hcard : #(firstNotes r pat E \ firstNotes r pat {e ∈ E | pat e ≠ p}) ≤ r := by
    rw [firstNotes_remove_owner]
    have h := card_firstNotes_owner r pat E p
    refine le_trans (card_le_card fun e he => ?_) (h.trans_le (min_le_left _ _))
    simp only [mem_sdiff, mem_filter, not_and, not_not] at he ⊢
    exact ⟨he.1, he.2 he.1⟩
  have h1 := card_firstNotes_sdiff_le s cli hsub
  have h2 := card_firstNotes_sdiff_le' s cli hsub
  rw [symmDiff_def, sup_eq_union]
  refine (card_union_le _ _).trans ?_
  simp only [sequentialCaps]
  omega

/-- **Two passes, removal of a clinician.** `N = #{e ∈ E | cli e = d}` is the number of notes of the clinician before the caps. At
most `min N s + 2 N` selections change. -/
theorem sequentialCaps_clinician (d : D) :
    #(symmDiff (sequentialCaps pat cli r s E) (sequentialCaps pat cli r s {e ∈ E | cli e ≠ d})) ≤
      min #{e ∈ E | cli e = d} s + 2 * #{e ∈ E | cli e = d} := by
  obtain ⟨A, hA⟩ : ∃ A, firstNotes r pat E = A := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A, firstNotes r pat {e ∈ E | cli e ≠ d} = A := ⟨_, rfl⟩
  have hAE : A ⊆ E := hA ▸ firstNotes_subset _ _ _
  -- the notes of the other clinicians after the first pass stay
  have hQ : {e ∈ A | cli e ≠ d} ⊆ A' := by
    intro e he
    rw [mem_filter] at he
    rw [← hA']
    refine firstNotes_inter_subset r pat (filter_subset _ E) (mem_inter.2 ⟨hA ▸ he.1, ?_⟩)
    exact mem_filter.2 ⟨hAE he.1, he.2⟩
  have ha : #{e ∈ A | cli e = d} ≤ #{e ∈ E | cli e = d} := card_le_card (filter_subset_filter _ hAE)
  -- the first pass has at most as many additional notes as it loses
  have hnew : #(A' \ {e ∈ A | cli e ≠ d}) ≤ #{e ∈ A | cli e = d} := by
    have h1 : #A' ≤ #A := by
      rw [← hA, ← hA']; exact card_firstNotes_mono r pat (filter_subset _ _)
    have h2 := card_sdiff_add_card_eq_card hQ
    have h3 := card_filter_add_card_filter_not (s := A) (fun e => cli e = d)
    simp only [ne_eq] at h2 ⊢
    omega
  have h1 := card_firstNotes_sdiff_le s cli hQ
  have h2 := card_firstNotes_sdiff_le' s cli hQ
  have h3 := card_firstNotes_owner s cli A d
  have hsplit : symmDiff (firstNotes s cli A) (firstNotes s cli A') ⊆
      {e ∈ firstNotes s cli A | cli e = d} ∪
        (firstNotes s cli {e ∈ A | cli e ≠ d} \ firstNotes s cli A' ∪
          firstNotes s cli A' \ firstNotes s cli {e ∈ A | cli e ≠ d}) := by
    intro e he
    rw [firstNotes_remove_owner]
    simp only [mem_symmDiff, mem_union, mem_sdiff, mem_filter] at he ⊢
    tauto
  simp only [sequentialCaps, hA, hA']
  have h4 := (card_le_card hsplit).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  omega

/-- The change of a sum of vectors is at most `C` for each note in the symmetric difference. -/
private theorem norm_sum_sub_sum_le {V : Type*} [SeminormedAddCommGroup V] {v : ι → V} {C : ℝ} {A B : Finset ι}
    (hA : ∀ e ∈ A, ‖v e‖ ≤ C) (hB : ∀ e ∈ B, ‖v e‖ ≤ C) :
    ‖∑ e ∈ A, v e - ∑ e ∈ B, v e‖ ≤ #(symmDiff A B) * C := by
  have h1 : ∑ e ∈ A, v e - ∑ e ∈ B, v e = ∑ e ∈ A \ B, v e - ∑ e ∈ B \ A, v e := by
    rw [← sum_sdiff_sub_sum_sdiff]
  have h2 : #(symmDiff A B) = #(A \ B) + #(B \ A) := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
    exact disjoint_left.2 fun a ha hb => (mem_sdiff.1 hb).2 (mem_sdiff.1 ha).1
  have h3 : ‖∑ e ∈ A \ B, v e‖ ≤ #(A \ B) * C := by
    simpa using norm_sum_le_of_le (A \ B) fun e he => hA e (mem_sdiff.1 he).1
  have h4 : ‖∑ e ∈ B \ A, v e‖ ≤ #(B \ A) * C := by
    simpa using norm_sum_le_of_le (B \ A) fun e he => hB e (mem_sdiff.1 he).1
  rw [h1, h2]
  push_cast
  linarith [norm_sub_le (∑ e ∈ A \ B, v e) (∑ e ∈ B \ A, v e)]

private theorem sequentialCaps_subset : sequentialCaps pat cli r s E ⊆ E :=
  (firstNotes_subset _ _ _).trans (firstNotes_subset _ _ _)

variable {V : Type*} [SeminormedAddCommGroup V] {v : ι → V} {C : ℝ}

/-- **Two passes, removal of a patient, sum of vectors.** The sensitivity is at most `2 r C`. -/
theorem sequentialCaps_patient_norm (hC : 0 ≤ C) (hv : ∀ e ∈ E, ‖v e‖ ≤ C) (p : P) :
    ‖∑ e ∈ sequentialCaps pat cli r s E, v e - ∑ e ∈ sequentialCaps pat cli r s {e ∈ E | pat e ≠ p}, v e‖ ≤
      2 * r * C := by
  refine (norm_sum_sub_sum_le (fun e he => hv e (sequentialCaps_subset _ _ _ _ _ he))
    fun e he => hv e (filter_subset _ _ (sequentialCaps_subset _ _ _ _ _ he))).trans ?_
  have h : (#(symmDiff (sequentialCaps pat cli r s E) (sequentialCaps pat cli r s {e ∈ E | pat e ≠ p})) : ℝ) ≤
      2 * r := by exact_mod_cast sequentialCaps_patient pat cli r s E p
  gcongr

/-- **Two passes, removal of a clinician, sum of vectors.** The change is at most `(min(N, s) + 2 N) C`. -/
theorem sequentialCaps_clinician_norm (hC : 0 ≤ C) (hv : ∀ e ∈ E, ‖v e‖ ≤ C) (d : D) :
    ‖∑ e ∈ sequentialCaps pat cli r s E, v e - ∑ e ∈ sequentialCaps pat cli r s {e ∈ E | cli e ≠ d}, v e‖ ≤
      (min #{e ∈ E | cli e = d} s + 2 * #{e ∈ E | cli e = d} : ℕ) * C := by
  refine (norm_sum_sub_sum_le (fun e he => hv e (sequentialCaps_subset _ _ _ _ _ he))
    fun e he => hv e (filter_subset _ _ (sequentialCaps_subset _ _ _ _ _ he))).trans ?_
  have h := sequentialCaps_clinician pat cli r s E d
  gcongr

end Sequential

/-! ### Attainment for the two passes -/

section SequentialExact

open NoteId

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All changes of the released sum (as norms in `V`) for the removal of one patient: over all finite data sets with vectors of
norm at most `C`. -/
def seqPatientChanges (r s : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (pat : ι → P) (cli : ι → D)
    (v : ι → V) (E : Finset ι) (p : P), (∀ e ∈ E, ‖v e‖ ≤ C) ∧
    x = ‖∑ e ∈ sequentialCaps pat cli r s E, v e - ∑ e ∈ sequentialCaps pat cli r s {e ∈ E | pat e ≠ p}, v e‖}

/-- All changes of the released sum (as norms in `V`) for the removal of one clinician with exactly `N` notes before the caps: over
all finite data sets with vectors of norm at most `C`. -/
def seqClinicianChanges (r s N : ℕ) (C : ℝ) : Set ℝ :=
  {x | ∃ (ι P D : Type) (_ : LinearOrder ι) (_ : DecidableEq P) (_ : DecidableEq D) (pat : ι → P) (cli : ι → D)
    (v : ι → V) (E : Finset ι) (d : D), #{e ∈ E | cli e = d} = N ∧ (∀ e ∈ E, ‖v e‖ ≤ C) ∧
    x = ‖∑ e ∈ sequentialCaps pat cli r s E, v e - ∑ e ∈ sequentialCaps pat cli r s {e ∈ E | cli e ≠ d}, v e‖}

/-- The notes `(g, i, 0), …, (g, i, n - 1)`. -/
private def row (g i n : ℕ) : Finset NoteId := (range n).image fun j => ⟨g, i, j⟩

private theorem mem_row {g i n : ℕ} {e : NoteId} : e ∈ row g i n ↔ e.g = g ∧ e.i = i ∧ e.j < n := by
  simp only [row, mem_image, mem_range, NoteId.ext_iff]
  exact ⟨fun ⟨a, h1, h2, h3, h4⟩ => by omega, fun h => ⟨e.j, h.2.2, h.1.symm, h.2.1.symm, rfl⟩⟩

private theorem card_row (g i n : ℕ) : #(row g i n) = n := by
  rw [row, card_image_of_injective _ fun a b h => by simpa using h, card_range]

/-- The first construction. Group 0: `r` early notes of the protected patient `(9, 0, 0)`, each from a different clinician
`(9, i, 0)`. Group 1: `s` later notes for each of these clinicians, from different patients. -/
private def patOne (e : NoteId) : NoteId := if e.g = 0 then ⟨9, 0, 0⟩ else e
private def cliOne (e : NoteId) : NoteId := ⟨9, e.i, 0⟩
private def valOne (u : V) (s : ℕ) (e : NoteId) : V := if e.g = 0 then u else if e.j + 1 = s then -u else 0

variable {V}

private theorem seqOne_with {r s : ℕ} (hs : 0 < s) (u : V) :
    ∑ e ∈ sequentialCaps patOne cliOne r s (block 0 r 1 ∪ block 1 r s), valOne V u s e = (r : ℝ) • u := by
  have h1 : firstNotes r patOne (block 0 r 1 ∪ block 1 r s) = block 0 r 1 ∪ block 1 r s := by
    refine firstNotes_eq_self _ _ fun x => ?_
    by_cases hx : x.g = 9
    · refine le_trans (card_le_card fun e he => ?_) ((card_block 0 r 1).trans (mul_one r)).le
      rw [mem_filter, mem_union, mem_block, mem_block] at he
      rw [mem_block]
      simp only [patOne] at he
      split_ifs at he with h
      · omega
      · obtain ⟨he, rfl⟩ := he; omega
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [block]
      · refine le_trans (card_le_one.2 fun a ha b hb => ?_) hr
        have h1 := (mem_filter.1 ha).2
        have h2 := (mem_filter.1 hb).2
        simp only [patOne] at h1 h2
        split_ifs at h1 h2
        · subst h1; simp at hx
        · subst h1; simp at hx
        · subst h2; simp at hx
        · exact h1.trans h2.symm
  have hmem : ∀ e, e ∈ firstNotes s cliOne (block 0 r 1 ∪ block 1 r s) ↔
      e ∈ block 0 r 1 ∪ block 1 r (s - 1) := by
    intro e
    rw [mem_firstNotes]
    constructor
    · rintro ⟨he, hlt⟩
      by_contra hne
      simp only [mem_union, mem_block] at he hne
      refine hlt.not_ge ?_
      have hc : #(row 0 e.i 1 ∪ row 1 e.i (s - 1)) = s := by
        rw [card_union_of_disjoint, card_row, card_row]
        · omega
        · rw [disjoint_left]; intro a ha hb; rw [mem_row] at ha hb; omega
      refine hc.symm.trans_le (card_le_card fun a ha => ?_)
      simp only [mem_union, mem_row] at ha
      rw [mem_filter, mem_union, mem_block, mem_block]
      exact ⟨by omega, by simp only [cliOne, NoteId.mk.injEq, true_and, and_true]; omega, lt_iff.2 (by omega)⟩
    · intro he
      simp only [mem_union, mem_block] at he
      refine ⟨by simp only [mem_union, mem_block]; omega, ?_⟩
      have hc : #(row 0 e.i 1 ∪ row 1 e.i (s - 1)) ≤ s := by
        refine (card_union_le _ _).trans ?_
        rw [card_row, card_row]; omega
      refine lt_of_lt_of_le (card_lt_card ?_) hc
      refine (ssubset_iff_of_subset fun a ha => ?_).2 ⟨e, ?_, ?_⟩
      · rw [mem_filter, mem_union, mem_block, mem_block, lt_iff] at ha
        simp only [cliOne, NoteId.mk.injEq, true_and, and_true] at ha
        simp only [mem_union, mem_row]; omega
      · simp only [mem_union, mem_row, true_and]; omega
      · simp
  have hS : sequentialCaps patOne cliOne r s (block 0 r 1 ∪ block 1 r s) = block 0 r 1 ∪ block 1 r (s - 1) := by
    rw [sequentialCaps, h1]; exact Finset.ext hmem
  rw [hS, sum_union, sum_block, sum_block]
  · have h2 : ∀ i ∈ range r, ∑ j ∈ range (s - 1), valOne V u s ⟨1, i, j⟩ = 0 := by
      intro i _
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj
      simp only [valOne]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [sum_congr rfl h2]
    simp [valOne, ← Nat.cast_smul_eq_nsmul ℝ]
  · rw [disjoint_left]; intro a ha hb; rw [mem_block] at ha hb; omega

private theorem seqOne_without {r s : ℕ} (hs : 0 < s) (u : V) :
    ∑ e ∈ sequentialCaps patOne cliOne r s
      {e ∈ block 0 r 1 ∪ block 1 r s | patOne e ≠ ⟨9, 0, 0⟩}, valOne V u s e = -((r : ℝ) • u) := by
  have hE : ({e ∈ block 0 r 1 ∪ block 1 r s | patOne e ≠ ⟨9, 0, 0⟩} : Finset NoteId) = block 1 r s := by
    ext e
    rw [mem_filter, mem_union, mem_block, mem_block]
    simp only [patOne]
    by_cases h : e.g = 0
    · simp [h]
    · rw [ite_eq_right h]
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega, fun h' => by rw [h'] at h; simp at h⟩
  have h1 : firstNotes r patOne (block 1 r s) = block 1 r s := by
    refine firstNotes_eq_self _ _ fun x => ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [block]
    · refine le_trans (card_le_one.2 fun a ha b hb => ?_) hr
      rw [mem_filter, mem_block] at ha hb
      simp only [patOne] at ha hb
      rw [ite_eq_right (by omega)] at ha hb
      exact ha.2.trans hb.2.symm
  have h2 : firstNotes s cliOne (block 1 r s) = block 1 r s := by
    refine firstNotes_eq_self _ _ fun x => ?_
    refine (card_le_card fun e he => ?_).trans (card_row 1 x.i s).le
    simp only [mem_filter, mem_block, cliOne, NoteId.ext_iff] at he
    rw [mem_row]; omega
  rw [hE, sequentialCaps, h1, h2, sum_block]
  have h3 : ∀ i ∈ range r, ∑ j ∈ range s, valOne V u s ⟨1, i, j⟩ = -u := by
    intro i _
    rw [sum_eq_single (s - 1)]
    · simp only [valOne]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · intro j _ hj
      simp only [valOne]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  rw [sum_congr rfl h3]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

variable (V)

/-- **The exact constant for a patient.** The largest change is `2 r C`, and it is attained. -/
theorem seqPatientChanges_isGreatest [Nontrivial V] {r s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (seqPatientChanges V r s C) (2 * r * C) := by
  constructor
  · obtain ⟨u, hu⟩ := exists_norm_eq V hC
    refine ⟨NoteId, NoteId, NoteId, inferInstance, inferInstance, inferInstance, patOne, cliOne, valOne V u s,
      block 0 r 1 ∪ block 1 r s, ⟨9, 0, 0⟩, fun e _ => ?_, ?_⟩
    · simp only [valOne]
      split_ifs <;> simp [hu, hC]
    · rw [seqOne_with hs, seqOne_without hs, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_smul, hu]
      simp [mul_assoc]
  · rintro x ⟨ι, P, D, _, _, _, pat, cli, v, E, p, hv, rfl⟩
    exact sequentialCaps_patient_norm pat cli r s E hC hv p

end SequentialExact

section SequentialExactClinician

open NoteId

/-- The second construction. The protected clinician `v` is `(8, 0, 0)`. Group 0: one early note of `v` for each of `N` patients
`(9, i, 0)`. Group 1: `r - 1` notes of each of these patients, from different clinicians. Group 2: one more note of each of these
patients, from the clinician `(9, i, 0)`. Group 3: `s` later notes of each clinician `(9, i, 0)`, from different patients. -/
private def patTwo (e : NoteId) : NoteId := if e.g = 3 then e else ⟨9, e.i, 0⟩
private def cliTwo (e : NoteId) : NoteId := if e.g = 0 then ⟨8, 0, 0⟩ else if e.g = 1 then e else ⟨9, e.i, 0⟩
private def valTwo {V : Type*} [AddGroup V] (u : V) (s : ℕ) (e : NoteId) : V :=
  if e.g = 0 then u else if e.g = 2 then -u else if e.g = 3 ∧ e.j + 1 = s then u else 0

private theorem patTwo_eq_iff {a e : NoteId} (ha : a.g < 4) (he : e.g < 4) :
    patTwo a = patTwo e ↔ (a.g = 3 ∧ a = e) ∨ (a.g ≠ 3 ∧ e.g ≠ 3 ∧ a.i = e.i) := by
  simp only [patTwo]
  split_ifs <;> simp only [NoteId.ext_iff, true_and, and_true] <;> omega

private theorem cliTwo_eq_iff {a e : NoteId} (ha : a.g < 4) (he : e.g < 4) :
    cliTwo a = cliTwo e ↔ (a.g = 0 ∧ e.g = 0) ∨ (a.g = 1 ∧ a = e) ∨ (2 ≤ a.g ∧ 2 ≤ e.g ∧ a.i = e.i) := by
  simp only [cliTwo]
  split_ifs <;> simp only [NoteId.ext_iff, true_and, and_true, true_iff] <;> omega

/-- To find the selected set, it is sufficient to know the set of the earlier notes of the same owner. -/
private theorem firstNotes_eq_of {ι X : Type*} [LinearOrder ι] [DecidableEq X] {k : ℕ} {own : ι → X}
    {E S : Finset ι} (hS : S ⊆ E) (R : ι → Finset ι)
    (hR : ∀ e ∈ E, ∀ a, a ∈ R e ↔ a ∈ E ∧ own a = own e ∧ a < e)
    (h : ∀ e ∈ E, #(R e) < k ↔ e ∈ S) : firstNotes k own E = S := by
  ext e
  rw [mem_firstNotes]
  constructor
  · rintro ⟨he, hlt⟩
    refine (h e he).1 ?_
    rwa [show R e = {a ∈ E | own a = own e ∧ a < e} from Finset.ext fun a => by rw [hR e he, mem_filter]]
  · intro he
    refine ⟨hS he, ?_⟩
    have := (h e (hS he)).2 he
    rwa [show R e = {a ∈ E | own a = own e ∧ a < e} from Finset.ext fun a => by
      rw [hR e (hS he), mem_filter]] at this

private theorem card_row_union {g g' i i' m n : ℕ} (h : g ≠ g') : #(row g i m ∪ row g' i' n) = m + n := by
  rw [card_union_of_disjoint, card_row, card_row]
  rw [disjoint_left]; intro a ha hb; rw [mem_row] at ha hb; omega

private theorem sum_split {V : Type*} [AddCommMonoid V] {f : NoteId → V} {a b c m m' m'' n n' n'' : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ e ∈ block a m n ∪ block b m' n' ∪ block c m'' n'', f e =
      ∑ i ∈ range m, ∑ j ∈ range n, f ⟨a, i, j⟩ + ∑ i ∈ range m', ∑ j ∈ range n', f ⟨b, i, j⟩ +
        ∑ i ∈ range m'', ∑ j ∈ range n'', f ⟨c, i, j⟩ := by
  rw [sum_union, sum_union, sum_block, sum_block, sum_block]
  · rw [disjoint_left]; intro x h1 h2; rw [mem_block] at h1 h2; omega
  · rw [disjoint_left]; intro x h1 h2; rw [mem_union, mem_block, mem_block] at h1; rw [mem_block] at h2; omega

/-- The notes of the second construction. -/
private def notesTwo (N r s : ℕ) : Finset NoteId :=
  block 0 N 1 ∪ block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N s

private theorem mem_notesTwo {N r s : ℕ} {e : NoteId} : e ∈ notesTwo N r s ↔
    (e.g = 0 ∧ e.i < N ∧ e.j < 1) ∨ (e.g = 1 ∧ e.i < N ∧ e.j < r - 1) ∨ (e.g = 2 ∧ e.i < N ∧ e.j < 1) ∨
      (e.g = 3 ∧ e.i < N ∧ e.j < s) := by
  simp only [notesTwo, mem_union, mem_block, or_assoc]

private theorem seqTwo_with {N r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    sequentialCaps patTwo cliTwo r s (notesTwo N r s) =
      block 0 (min N s) 1 ∪ block 1 N (r - 1) ∪ block 3 N s := by
  have h1 : firstNotes r patTwo (notesTwo N r s) = block 0 N 1 ∪ block 1 N (r - 1) ∪ block 3 N s := by
    refine firstNotes_eq_of (fun e he => ?_) (fun e => if e.g = 0 ∨ e.g = 3 then ∅ else
      row 0 e.i 1 ∪ row 1 e.i (if e.g = 1 then e.j else r - 1)) (fun e he a => ?_) fun e he => ?_
    · simp only [mem_union, mem_block] at he; rw [mem_notesTwo]; omega
    · rw [mem_notesTwo] at he ⊢
      by_cases ha : a.g < 4
      · rw [patTwo_eq_iff ha (by omega), lt_iff, NoteId.ext_iff]
        split_ifs with h2 h3
        · simp only [notMem_empty, false_iff]; omega
        · simp only [mem_union, mem_row]; omega
        · simp only [mem_union, mem_row]; omega
      · refine iff_of_false ?_ fun h => by have := h.1; omega
        split_ifs <;> simp only [mem_union, mem_row, notMem_empty, not_false_eq_true] <;> omega
    · rw [mem_notesTwo] at he
      simp only [mem_union, mem_block]
      split_ifs with h2 h3
      · rw [card_empty]; omega
      · rw [card_row_union (by omega)]; omega
      · rw [card_row_union (by omega)]; omega
  rw [sequentialCaps, h1]
  refine firstNotes_eq_of (fun e he => ?_) (fun e => if e.g = 0 then block 0 e.i 1 else
    if e.g = 1 then ∅ else row 3 e.i e.j) (fun e he a => ?_) fun e he => ?_
  · simp only [mem_union, mem_block] at he ⊢; omega
  · simp only [mem_union, mem_block] at he ⊢
    by_cases ha : a.g < 4
    · rw [cliTwo_eq_iff ha (by omega), lt_iff, NoteId.ext_iff]
      split_ifs with h2 h3
      · rw [mem_block]; omega
      · simp only [notMem_empty, false_iff]; omega
      · rw [mem_row]; omega
    · refine iff_of_false ?_ fun h => by have := h.1; omega
      split_ifs <;> simp only [mem_row, mem_block, notMem_empty, not_false_eq_true] <;> omega
  · simp only [mem_union, mem_block] at he ⊢
    split_ifs with h2 h3
    · rw [card_block]; omega
    · rw [card_empty]; omega
    · rw [card_row]; omega

private theorem removeTwo {N r s : ℕ} :
    ({e ∈ notesTwo N r s | cliTwo e ≠ ⟨8, 0, 0⟩} : Finset NoteId) =
      block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N s := by
  ext e
  rw [mem_filter, mem_notesTwo]
  simp only [mem_union, mem_block, cliTwo]
  split_ifs with h0 h1
  · simp only [ne_eq, not_true_eq_false, and_false, false_iff]; omega
  · rw [ne_eq, NoteId.ext_iff]; simp only; omega
  · rw [ne_eq, NoteId.ext_iff]; simp only; omega

private theorem seqTwo_without {N r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    sequentialCaps patTwo cliTwo r s (block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N s) =
      block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N (s - 1) := by
  have h1 : firstNotes r patTwo (block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N s) =
      block 1 N (r - 1) ∪ block 2 N 1 ∪ block 3 N s := by
    refine firstNotes_eq_of subset_rfl (fun e => if e.g = 3 then ∅ else
      row 1 e.i (if e.g = 1 then e.j else r - 1)) (fun e he a => ?_) fun e he => ?_
    · simp only [mem_union, mem_block] at he ⊢
      by_cases ha : a.g < 4
      · rw [patTwo_eq_iff ha (by omega), lt_iff, NoteId.ext_iff]
        split_ifs with h2 h3
        · simp only [notMem_empty, false_iff]; omega
        · rw [mem_row]; omega
        · rw [mem_row]; omega
      · refine iff_of_false ?_ fun h => by have := h.1; omega
        split_ifs <;> simp only [mem_row, notMem_empty, not_false_eq_true] <;> omega
    · refine iff_of_true ?_ he
      simp only [mem_union, mem_block] at he
      split_ifs with h2 h3
      · rw [card_empty]; omega
      · rw [card_row]; omega
      · rw [card_row]; omega
  rw [sequentialCaps, h1]
  refine firstNotes_eq_of (fun e he => ?_) (fun e => if e.g = 3 then row 2 e.i 1 ∪ row 3 e.i e.j else ∅)
    (fun e he a => ?_) fun e he => ?_
  · simp only [mem_union, mem_block] at he ⊢; omega
  · simp only [mem_union, mem_block] at he ⊢
    by_cases ha : a.g < 4
    · rw [cliTwo_eq_iff ha (by omega), lt_iff, NoteId.ext_iff]
      split_ifs with h2
      · simp only [mem_union, mem_row]; omega
      · simp only [notMem_empty, false_iff]; omega
    · refine iff_of_false ?_ fun h => by have := h.1; omega
      split_ifs <;> simp only [mem_union, mem_row, notMem_empty, not_false_eq_true]
      omega
  · simp only [mem_union, mem_block] at he ⊢
    split_ifs with h2
    · rw [card_row_union (by omega)]; omega
    · rw [card_empty]; omega

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The exact constant for a clinician.** `N` is the number of notes of the clinician before the caps. The largest change is
`(min(N, s) + 2 N) C`, and it is attained. -/
theorem seqClinicianChanges_isGreatest [Nontrivial V] {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (N : ℕ)
    {C : ℝ} (hC : 0 ≤ C) : IsGreatest (seqClinicianChanges V r s N C) ((min N s + 2 * N : ℕ) * C) := by
  constructor
  · obtain ⟨u, hu⟩ := exists_norm_eq V hC
    refine ⟨NoteId, NoteId, NoteId, inferInstance, inferInstance, inferInstance, patTwo, cliTwo, valTwo u s,
      notesTwo N r s, ⟨8, 0, 0⟩, ?_, fun e _ => ?_, ?_⟩
    · rw [show ({e ∈ notesTwo N r s | cliTwo e = ⟨8, 0, 0⟩} : Finset NoteId) = block 0 N 1 by
        ext e
        rw [mem_filter, mem_notesTwo]
        simp only [mem_block, cliTwo]
        split_ifs with h0 h1
        · simp only [and_true]; omega
        · rw [NoteId.ext_iff]; simp only; omega
        · rw [NoteId.ext_iff]; simp only; omega, card_block, mul_one]
    · simp only [valTwo]
      split_ifs <;> simp [hu, hC]
    · have hin : ∀ i ∈ range N, ∑ j ∈ range s, valTwo u s ⟨3, i, j⟩ = u := by
        intro i _
        rw [sum_eq_single (s - 1)]
        · simp [valTwo, Nat.sub_add_cancel hs]
        · intro j _ hj
          simp only [valTwo]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · intro h; exact absurd (mem_range.2 (by omega)) h
      have hout : ∀ i ∈ range N, ∑ j ∈ range (s - 1), valTwo u s ⟨3, i, j⟩ = 0 := by
        intro i _
        refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        simp only [valTwo]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [removeTwo, seqTwo_with hr hs, seqTwo_without hr hs, sum_split (by omega) (by omega) (by omega),
        sum_split (by omega) (by omega) (by omega), sum_congr rfl hin, sum_congr rfl hout]
      have h4 : ∀ m : ℕ, ∑ i ∈ range m, ∑ j ∈ range 1, valTwo u s ⟨0, i, j⟩ = (m : ℝ) • u := by
        intro m; simp [valTwo, ← Nat.cast_smul_eq_nsmul ℝ]
      have h5 : ∑ i ∈ range N, ∑ j ∈ range (r - 1), valTwo u s ⟨1, i, j⟩ = 0 := by simp [valTwo]
      have h6 : ∑ i ∈ range N, ∑ j ∈ range 1, valTwo u s ⟨2, i, j⟩ = -((N : ℝ) • u) := by
        simp [valTwo, ← Nat.cast_smul_eq_nsmul ℝ]
      have h7 : ∑ i ∈ range N, u = (N : ℝ) • u := by simp [← Nat.cast_smul_eq_nsmul ℝ]
      have h8 : ((min N s : ℕ) : ℝ) • u + 0 + (N : ℝ) • u - (0 + -((N : ℝ) • u) + ∑ i ∈ range N, (0 : V)) =
          ((min N s + 2 * N : ℕ) : ℝ) • u := by
        rw [sum_const_zero]; push_cast; module
      rw [h4, h5, h6, h7, h8, norm_smul, hu, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  · rintro x ⟨ι, P, D, _, _, _, pat, cli, v, E, d, rfl, hv, rfl⟩
    exact sequentialCaps_clinician_norm pat cli r s E hC hv d

/-- For all `r, s ≥ 1`, each `C > 0` and each space that is not trivial, the sensitivity for a clinician has no finite bound
if the number `N` of notes has no bound. -/
theorem seqClinician_unbounded [Nontrivial V] {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {C : ℝ} (hC : 0 < C) (B : ℝ) :
    ∃ N, ∃ x ∈ seqClinicianChanges V r s N C, B < x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / C)
  refine ⟨N, _, (seqClinicianChanges_isGreatest V hr hs N hC.le).1, ?_⟩
  rw [div_lt_iff₀ hC] at hN
  refine hN.trans_le ?_
  gcongr
  omega

end SequentialExactClinician

end DPLean
