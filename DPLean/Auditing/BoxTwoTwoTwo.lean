import DPLean.Auditing.OverlappingUnits

/-!
# One-run auditing with three overlapping privacy units: the exact bounds for a 2 × 2 × 2 box

A clinical note belongs to a patient, to a hospital and to an annotator. A model card can state one guarantee for each of these
three units. This file computes what an auditor can test in one training run when the three guarantees hold together, in the
smallest case.

The setting. There are two patients, two hospitals and two annotators, and one canary for each triple. So there are eight
independent uniform secret bits. The mechanism is `ε₁`-DP for the replacement of the four bits of one patient (`PatientDP`),
`ε₂`-DP for the four bits of one hospital (`HospitalDP`) and `ε₃`-DP for the four bits of one annotator (`AnnotatorDP`). Write
`a = e^ε₁`, `b = e^ε₂`, `c = e^ε₃`, and `W` for the number of correct guesses among the eight.

The encoding. A secret is a function `Fin 2 × Fin 2 → Fin 2 → Bool` (`BoxSecret`): the row is the pair (patient, hospital) and
the column is the annotator. So `auditMean`, `gridCorrect` and `ColSecretDP` (one column, here one annotator) are the
definitions of the library. One patient or one hospital is a group of rows; `GroupSecretDP` is the relation for such a group,
and it is `UserSecretDP` if each group has one row (`groupSecretDP_id_iff`).

The results. Each upper bound is for every mechanism with the three guarantees and every auditor, and for each bound there is a
mechanism that attains it.

* Three budgets with `0 ≤ ε₁ ≤ ε₂ ≤ ε₃ ≤ 2 ε₁` (the upper bounds do not need this range):
  `P[W = 8]` has the maximum `1 / (1 + 30/a + 18/b + 14/c + 193/a²)` (`box_all_le`, `box_all_attained`);
  `P[W ≥ 1]` has the maximum `1 - 1 / (1 + 30 a + 18 b + 14 c + 193 a²)` (`box_some_le`, `box_some_attained`).
  A smaller `b` or `c` gives a strictly smaller value (`boxAll_lt`, `boxSome_lt`). The patient guarantee alone gives the other two
  with `2 ε₁` (`PatientDP.hospitalDP`, `PatientDP.annotatorDP`), and the values at `b = c = a²` are `boxAll_sq`, `boxSome_sq`.
* Three equal budgets, each `ε ≥ 0`: the maxima of `P[W ≥ v]` for `v = 2, …, 7` are `boxTail2 a`, …, `boxTail7 a`
  (`box_tail2_le`, `box_tail2_attained`, and so on). The extreme tails are `boxSome_equal` and `boxAll_equal`.
* Three equal budgets, each `ε ≥ 0`: the maximum of the mean of `W` is `boxMean a`, the largest of five rational functions
  (`box_mean_le`, `box_mean_attained`). The regimes are `boxMean_eq_one`, …, `boxMean_eq_five`. The changes are at the root
  `3.8193…` of `20 a³ - 131 a² + 334 a - 479`, at the root `4.4697…` of `2 a³ - 145 a² + 816 a - 929`, at the root `13.9569…` of
  `2 a³ - 53 a² + 472 a - 1701`, and at `7 + 2 √73 = 24.088…`. For `a = 3` the value is `1348 / 289` (`boxMean_three`).

The proof. For fixed guesses, a secret is given by the pattern of the correct guesses, a number below `256` (one bit for each
cell). For the two extreme tails the proof is a distance argument. Classify the patterns by a cheapest cover, with the priority
patient, hospital, annotator at equal cost: one patient (`30` patterns), or else one hospital (`18`), or else one annotator
(`14`). The other `193` patterns need at least two replacements; in the stated range of budgets two patients always attain the
smallest cost. With the empty pattern these are all `256` patterns. The numbers count patterns, not paths. The kernel counts all
five classes on the numbers below `256` (`cls_card`). For equal
budgets, the symmetries of the box give `22` orbits of patterns. A double count of the pairs of neighbours gives one inequality
for each pair of adjacent orbits, and each bound is a sum of such inequalities with polynomial multipliers (a certificate from
linear programming). For equal budgets, the mechanisms that attain these bounds give a pattern the weight `1`, `a` or `a²`.

Limits. The smallest box only, pure DP only, one canary for each cell, uniform independent bits, and an auditor who guesses all
bits. With three different budgets this file has only the two extreme tails, and it proves that they are attained only for
`0 ≤ ε₁ ≤ ε₂ ≤ ε₃ ≤ 2 ε₁` (it has no converse). Each of the two bounds has its own mechanism. One mechanism does not attain both
in general: for `a = b = c = 3` this is not possible (the audit `reviews/codex_scan7_lean_audit_b2.md` has the argument; it is not
in this file). A different order of the units needs a new name for the units; this file has no theorem for that step.
Outside the range the upper bounds stay true, but they can be not sharp.

Earlier work. One-run auditing is from Steinke, Nasr and Jagielski (arXiv 2305.08846). Training with records that belong to
several users is the model of Ganesh, McKenna and McMahan (arXiv 2503.03622). The distance argument for the extreme tails is known
for equal budgets: Theorems 3 and 4 of Alvim et al. (arXiv 1109.6761) give the optimal mechanism for exact reconstruction on
suitable symmetric graphs; for different budgets the same argument works with weighted distances. DPolicy (arXiv 2505.06747,
Theorem 5.1) treats the question when one privacy rule follows from another rule with a coarser unit. In a search on 24 December
2026 we did not find the exact maxima for three crossing families of units.
-/

open MeasureTheory Finset

namespace DPLean

section defs

variable {υ κ : Type*} [DecidableEq κ] {k : ℕ}

/-- `ε`-DP for the replacement of all secret bits of one group of rows: the rows `u` with `f u = i`, for one fixed `i`. For
`f = id` this is `UserSecretDP`. The definition is only the inequality for the events. -/
def GroupSecretDP {Ω : Type*} [MeasurableSpace Ω] (f : υ → κ) (ε : ℝ) (M : (υ → Fin k → Bool) → Measure Ω) : Prop :=
  ∀ s (i : κ) (r : υ → Fin k → Bool) S, MeasurableSet S →
    (M s).real S ≤ Real.exp ε * (M fun u => if f u = i then r u else s u).real S

theorem groupSecretDP_id_iff [DecidableEq υ] {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    {M : (υ → Fin k → Bool) → Measure Ω} : GroupSecretDP id ε M ↔ UserSecretDP ε M := by
  have e : ∀ (s r : υ → Fin k → Bool) (i : υ),
      (fun u => if id u = i then r u else s u) = Function.update s i (r i) := by
    intro s r i
    funext u
    by_cases h : u = i
    · subst h; simp
    · simp [h]
  constructor
  · intro h s u a S hS
    have := h s u (fun _ => a) S hS
    rwa [e] at this
  · intro h s i r S hS
    rw [e]
    exact h s i (r i) S hS

end defs

/-- The secrets of the box: the bit `s (i, j) l` belongs to the patient `i`, the hospital `j` and the annotator `l`. -/
abbrev BoxSecret := Fin 2 × Fin 2 → Fin 2 → Bool

/-- `ε`-DP for the replacement of the four bits of one patient. -/
abbrev PatientDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (M : BoxSecret → Measure Ω) : Prop := GroupSecretDP Prod.fst ε M

/-- `ε`-DP for the replacement of the four bits of one hospital. -/
abbrev HospitalDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (M : BoxSecret → Measure Ω) : Prop := GroupSecretDP Prod.snd ε M

/-- `ε`-DP for the replacement of the four bits of one annotator (a column in the sense of `ColSecretDP`). -/
abbrev AnnotatorDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (M : BoxSecret → Measure Ω) : Prop := ColSecretDP ε M

/-! ### Patterns as numbers below 256 -/

/-- The position of the cell `(i, j, l)` in the binary code of a pattern. -/
private def cellIdx (u : Fin 2 × Fin 2) (l : Fin 2) : ℕ := 4 * u.1.val + 2 * u.2.val + l.val

/-- The secrets that agree with the guesses `g` exactly in the cells of the pattern `n`. -/
private def boxSec (g : BoxSecret) (n : ℕ) : BoxSecret := fun u l => g u l == n.testBit (cellIdx u l)

/-- The code of the set of the cells where `s` and `g` agree. -/
private def boxCode (s g : BoxSecret) : ℕ :=
  Nat.ofBits fun k : Fin 8 => s (⟨k.val / 4, by omega⟩, ⟨k.val / 2 % 2, by omega⟩) ⟨k.val % 2, by omega⟩ ==
    g (⟨k.val / 4, by omega⟩, ⟨k.val / 2 % 2, by omega⟩) ⟨k.val % 2, by omega⟩

/-- The number of cells of a pattern. -/
private def popc (n : ℕ) : ℕ := ((n.testBit 0).toNat + (n.testBit 1).toNat) + ((n.testBit 2).toNat + (n.testBit 3).toNat) +
  (((n.testBit 4).toNat + (n.testBit 5).toNat) + ((n.testBit 6).toNat + (n.testBit 7).toNat))

private lemma cellIdx_lt (u : Fin 2 × Fin 2) (l : Fin 2) : cellIdx u l < 8 := by
  unfold cellIdx
  omega

private lemma exists_cell {k : ℕ} (h : k < 8) : ∃ u l, cellIdx u l = k :=
  ⟨(⟨k / 4, by omega⟩, ⟨k / 2 % 2, by omega⟩), ⟨k % 2, by omega⟩, by simp only [cellIdx]; omega⟩

private lemma boxCode_lt (s g : BoxSecret) : boxCode s g < 256 := Nat.ofBits_lt_two_pow _

private lemma testBit_boxCode (s g : BoxSecret) (u : Fin 2 × Fin 2) (l : Fin 2) :
    (boxCode s g).testBit (cellIdx u l) = (s u l == g u l) := by
  rw [boxCode, Nat.testBit_ofBits_lt _ _ (cellIdx_lt u l)]
  obtain ⟨i, j⟩ := u
  fin_cases i <;> fin_cases j <;> fin_cases l <;> rfl

private lemma code_ext {n m : ℕ} (hn : n < 256) (hm : m < 256)
    (h : ∀ u l, n.testBit (cellIdx u l) = m.testBit (cellIdx u l)) : n = m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < 8
  · obtain ⟨u, l, rfl⟩ := exists_cell hk
    exact h u l
  · have : (256 : ℕ) ≤ 2 ^ k := (by norm_num : (256 : ℕ) = 2 ^ 8) ▸ Nat.pow_le_pow_right (by norm_num) (not_lt.1 hk)
    rw [Nat.testBit_lt_two_pow (hn.trans_le this), Nat.testBit_lt_two_pow (hm.trans_le this)]

private lemma bool_beq : ∀ x y : Bool, ((x == y) == x) = y := by decide

private lemma bool_beq' : ∀ x y : Bool, (x == (y == x)) = y := by decide

private lemma boxCode_boxSec (g : BoxSecret) {n : ℕ} (hn : n < 256) : boxCode (boxSec g n) g = n :=
  code_ext (boxCode_lt _ _) hn fun u l => by rw [testBit_boxCode, boxSec, bool_beq]

private lemma boxSec_boxCode (s g : BoxSecret) : boxSec g (boxCode s g) = s := by
  funext u l
  rw [boxSec, testBit_boxCode, bool_beq']

private lemma boxCode_comm (s g : BoxSecret) : boxCode s g = boxCode g s :=
  code_ext (boxCode_lt _ _) (boxCode_lt _ _) fun u l => by
    rw [testBit_boxCode, testBit_boxCode]
    exact Bool.beq_comm

private lemma sum_boxSec (g : BoxSecret) (f : BoxSecret → ℝ) : ∑ s, f s = ∑ n ∈ range 256, f (boxSec g n) :=
  sum_nbij' (fun s => boxCode s g) (boxSec g) (fun s _ => mem_range.2 (boxCode_lt s g)) (fun _ _ => mem_univ _)
    (fun s _ => boxSec_boxCode s g) (fun _ hn => boxCode_boxSec g (mem_range.1 hn)) (fun s _ => by rw [boxSec_boxCode])

private lemma gridCorrect_eq_popc (s g : BoxSecret) : gridCorrect s g = popc (boxCode s g) := by
  have h : ∀ u l, (if g u l = s u l then 1 else 0) = ((boxCode s g).testBit (cellIdx u l)).toNat := fun u l => by
    rw [testBit_boxCode]
    cases g u l <;> cases s u l <;> rfl
  simp only [gridCorrect, userCorrect, card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, h]
  rfl

/-! ### The inequalities of differential privacy on the patterns

The cells of the patient 0 are the bits 0 to 3 (the mask 15), and so on. Two patterns that agree outside one patient have the
same bits in the mask of the other patient. -/

/-- The two patterns agree outside one patient. -/
private def relP (n m : ℕ) : Prop := n &&& 240 = m &&& 240 ∨ n &&& 15 = m &&& 15
/-- The two patterns agree outside one hospital. -/
private def relH (n m : ℕ) : Prop := n &&& 204 = m &&& 204 ∨ n &&& 51 = m &&& 51
/-- The two patterns agree outside one annotator. -/
private def relA (n m : ℕ) : Prop := n &&& 170 = m &&& 170 ∨ n &&& 85 = m &&& 85

private instance (n m : ℕ) : Decidable (relP n m) := inferInstanceAs (Decidable (_ ∨ _))
private instance (n m : ℕ) : Decidable (relH n m) := inferInstanceAs (Decidable (_ ∨ _))
private instance (n m : ℕ) : Decidable (relA n m) := inferInstanceAs (Decidable (_ ∨ _))

/-- The inequalities of the three guarantees for a function on the patterns. -/
private structure BoxFeas (a b c : ℝ) (w : ℕ → ℝ) : Prop where
  p : ∀ n m, n < 256 → m < 256 → relP n m → w n ≤ a * w m
  h : ∀ n m, n < 256 → m < 256 → relH n m → w n ≤ b * w m
  l : ∀ n m, n < 256 → m < 256 → relA n m → w n ≤ c * w m

/-- Equal bits in a mask, seen on the cells. -/
private lemma land_eq {n m K : ℕ} (h : n &&& K = m &&& K) {k : ℕ} (hk : K.testBit k = true) : n.testBit k = m.testBit k := by
  have := congrArg (Nat.testBit · k) h
  simpa [Nat.testBit_land, hk] using this

private lemma land_eq_of {n m K : ℕ} (hn : n < 256) (hm : m < 256)
    (h : ∀ u l, K.testBit (cellIdx u l) = true → n.testBit (cellIdx u l) = m.testBit (cellIdx u l)) :
    n &&& K = m &&& K := by
  refine code_ext (Nat.and_le_left.trans_lt hn) (Nat.and_le_left.trans_lt hm) fun u l => ?_
  rw [Nat.testBit_land, Nat.testBit_land]
  cases hK : K.testBit (cellIdx u l)
  · simp
  · rw [h u l hK]

private lemma relP_boxCode (s g : BoxSecret) (i : Fin 2) (r : BoxSecret) :
    relP (boxCode s g) (boxCode (fun u => if u.1 = i then r u else s u) g) := by
  fin_cases i
  · refine Or.inl (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases i
    · exact absurd hK (by fin_cases j <;> fin_cases l <;> decide)
    · simp
  · refine Or.inr (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases i
    · simp
    · exact absurd hK (by fin_cases j <;> fin_cases l <;> decide)

private lemma relH_boxCode (s g : BoxSecret) (i : Fin 2) (r : BoxSecret) :
    relH (boxCode s g) (boxCode (fun u => if u.2 = i then r u else s u) g) := by
  fin_cases i
  · refine Or.inl (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases j
    · exact absurd hK (by fin_cases i <;> fin_cases l <;> decide)
    · simp
  · refine Or.inr (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases j
    · simp
    · exact absurd hK (by fin_cases i <;> fin_cases l <;> decide)

private lemma relA_boxCode (s g : BoxSecret) (i : Fin 2) (r : Fin 2 × Fin 2 → Bool) :
    relA (boxCode s g) (boxCode (fun u => Function.update (s u) i (r u)) g) := by
  fin_cases i
  · refine Or.inl (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases l
    · exact absurd hK (by fin_cases i <;> fin_cases j <;> decide)
    · simp
  · refine Or.inr (land_eq_of (boxCode_lt _ _) (boxCode_lt _ _) fun u l hK => ?_)
    rw [testBit_boxCode, testBit_boxCode]
    obtain ⟨i, j⟩ := u
    fin_cases l
    · simp
    · exact absurd hK (by fin_cases i <;> fin_cases j <;> decide)

/-- A replacement of one patient connects two patterns that agree outside this patient. -/
private lemma boxSec_relP (g : BoxSecret) {n m : ℕ} (h : relP n m) :
    ∃ i : Fin 2, (fun u : Fin 2 × Fin 2 => if u.1 = i then boxSec g m u else boxSec g n u) = boxSec g m := by
  rcases h with h | h
  · refine ⟨0, funext fun u => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases i
    · simp
    · funext l
      have hK : (240 : ℕ).testBit (cellIdx (1, j) l) = true := by fin_cases j <;> fin_cases l <;> decide
      simp [boxSec, land_eq h hK]
  · refine ⟨1, funext fun u => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases i
    · funext l
      have hK : (15 : ℕ).testBit (cellIdx (0, j) l) = true := by fin_cases j <;> fin_cases l <;> decide
      simp [boxSec, land_eq h hK]
    · simp

private lemma boxSec_relH (g : BoxSecret) {n m : ℕ} (h : relH n m) :
    ∃ i : Fin 2, (fun u : Fin 2 × Fin 2 => if u.2 = i then boxSec g m u else boxSec g n u) = boxSec g m := by
  rcases h with h | h
  · refine ⟨0, funext fun u => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases j
    · simp
    · funext l
      have hK : (204 : ℕ).testBit (cellIdx (i, 1) l) = true := by fin_cases i <;> fin_cases l <;> decide
      simp [boxSec, land_eq h hK]
  · refine ⟨1, funext fun u => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases j
    · funext l
      have hK : (51 : ℕ).testBit (cellIdx (i, 0) l) = true := by fin_cases i <;> fin_cases l <;> decide
      simp [boxSec, land_eq h hK]
    · simp

private lemma boxSec_relA (g : BoxSecret) {n m : ℕ} (h : relA n m) :
    ∃ i : Fin 2, (fun u : Fin 2 × Fin 2 => Function.update (boxSec g n u) i (boxSec g m u i)) = boxSec g m := by
  rcases h with h | h
  · refine ⟨0, funext fun u => funext fun l => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases l
    · simp
    · have hK : (170 : ℕ).testBit (cellIdx (i, j) 1) = true := by fin_cases i <;> fin_cases j <;> decide
      simp [boxSec, land_eq h hK]
  · refine ⟨1, funext fun u => funext fun l => ?_⟩
    obtain ⟨i, j⟩ := u
    fin_cases l
    · have hK : (85 : ℕ).testBit (cellIdx (i, j) 0) = true := by fin_cases i <;> fin_cases j <;> decide
      simp [boxSec, land_eq h hK]
    · simp

/-- **The reduction.** An inequality for all feasible functions on the 256 patterns gives a bound for the audit. -/
private lemma box_audit_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ ε₃ : ℝ}
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε₁ M) (hH : HospitalDP ε₂ M) (hA : AnnotatorDP ε₃ M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → BoxFeas (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) w →
      ∑ n ∈ range 256, w n * f (popc n) ≤ m * ∑ n ∈ range 256, w n) :
    auditMean M G (fun s g => f (gridCorrect s g)) ≤ m := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card BoxSecret := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_boxSec g, sum_boxSec g]
  have key := hf (fun n => (M (boxSec g n)).real (G ⁻¹' {g})) (fun n => measureReal_nonneg)
    { p := fun n m _ _ h => by
        obtain ⟨i, hi⟩ := boxSec_relP g h
        have := hP (boxSec g n) i (boxSec g m) _ (hG g)
        rwa [hi] at this
      h := fun n m _ _ h => by
        obtain ⟨i, hi⟩ := boxSec_relH g h
        have := hH (boxSec g n) i (boxSec g m) _ (hG g)
        rwa [hi] at this
      l := fun n m _ _ h => by
        obtain ⟨i, hi⟩ := boxSec_relA g h
        have := hA (boxSec g n) i (fun u => boxSec g m u i) _ (hG g)
        rwa [hi] at this }
  refine le_of_eq_of_le (sum_congr rfl fun n hn => ?_) key
  rw [gridCorrect_eq_popc, boxCode_boxSec g (mem_range.1 hn)]

/-- A finite sum of point masses. -/
private lemma real_sum_pointMass_box {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- **The mechanism of a weight function.** With the secrets `s` it gives the guesses `g` with a probability proportional to
the weight of the pattern of the correct guesses. -/
private lemma box_attained {ε₁ ε₂ ε₃ A B C : ℝ} (hA : Real.exp ε₁ = A) (hB : Real.exp ε₂ = B) (hC : Real.exp ε₃ = C)
    (v : ℕ → ℝ) (hv : ∀ n, 0 < v n) (H : BoxFeas A B C v) (f : ℕ → ℝ) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε₁ M ∧ HospitalDP ε₂ M ∧ AnnotatorDP ε₃ M ∧
      auditMean M id (fun s g => f (gridCorrect s g)) =
        (∑ n ∈ range 256, v n * f (popc n)) / ∑ n ∈ range 256, v n := by
  classical
  subst hA hB hC
  have : DiscreteMeasurableSpace BoxSecret := ⟨fun S => S.toFinite.measurableSet⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ n ∈ range 256, v n := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact sum_pos (fun n _ => hv n) ⟨0, by simp⟩
  rw [← hN]
  let w : BoxSecret → BoxSecret → ℝ := fun s g => v (boxCode s g) / N
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => (div_pos (hv _) hN0).le
  -- a sum over the guesses is a sum over the patterns
  have hws : ∀ s (F : ℕ → ℝ), ∑ g, w s g * F (boxCode s g) = (∑ n ∈ range 256, v n * F n) / N := by
    intro s F
    rw [sum_boxSec s, sum_div]
    refine sum_congr rfl fun n hn => ?_
    simp only [w]
    rw [boxCode_comm, boxCode_boxSec s (mem_range.1 hn)]
    ring
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    have := hws s fun _ => 1
    simp only [mul_one] at this
    rw [this, ← hN, div_self hN0.ne']
  have hdiv : ∀ {p q r : ℝ}, p ≤ r * q → p / N ≤ r * (q / N) := fun {p q r} h => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hN0.le
  let M : BoxSecret → Measure BoxSecret := fun s => ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass_box (h0w s) S
  have hdp : ∀ (E : ℝ) s s', (∀ g, w s g ≤ E * w s' g) → ∀ S, (M s).real S ≤ E * (M s').real S := by
    intro E s s' h S
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact h g
    · simp
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0w s g, h1w, ENNReal.ofReal_one]
  · intro s i r S _
    exact hdp _ _ _ (fun g => hdiv (H.p _ _ (boxCode_lt _ _) (boxCode_lt _ _) (relP_boxCode s g i r))) S
  · intro s i r S _
    exact hdp _ _ _ (fun g => hdiv (H.h _ _ (boxCode_lt _ _) (boxCode_lt _ _) (relH_boxCode s g i r))) S
  · intro s i r S _
    exact hdp _ _ _ (fun g => hdiv (H.l _ _ (boxCode_lt _ _) (boxCode_lt _ _) (relA_boxCode s g i r))) S
  · have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * f (gridCorrect s g) = (∑ n ∈ range 256, v n * f (popc n)) / N := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, gridCorrect_eq_popc]
      exact hws s fun n => f (popc n)
    have hc : (Fintype.card BoxSecret : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hc

/-! ### The two extreme tails with three budgets -/

/-- The cheapest way to change exactly the cells of the pattern `m`: `0` nothing to change, `1` one patient, `2` one hospital
(and not one patient), `3` one annotator (and not one patient or one hospital), `4` two patients. -/
private def cls (m : ℕ) : ℕ :=
  if m = 0 then 0 else if m &&& 240 = 0 ∨ m &&& 15 = 0 then 1 else if m &&& 204 = 0 ∨ m &&& 51 = 0 then 2
  else if m &&& 170 = 0 ∨ m &&& 85 = 0 then 3 else 4

/-- The cost of a class. -/
private def clsCost (a b c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => a ^ 2

private lemma cls_lt (m : ℕ) : cls m < 5 := by
  unfold cls
  split_ifs <;> norm_num

/-- The multiplicities `1, 30, 18, 14, 193` of the five classes. -/
private lemma cls_card : ∀ k < 5, #{m ∈ range 256 | cls m = k} = [1, 30, 18, 14, 193].getD k 0 := by
  decide +kernel

private lemma sum_cls (F : ℕ → ℝ) :
    ∑ m ∈ range 256, F (cls m) = F 0 + 30 * F 1 + 18 * F 2 + 14 * F 3 + 193 * F 4 := by
  have h := sum_fiberwise_of_maps_to (s := range 256) (t := range 5) (g := cls) (fun m _ => mem_range.2 (cls_lt m))
    fun m => F (cls m)
  have h2 : ∀ k ∈ range 5, ∑ m ∈ range 256 with cls m = k, F (cls m) = ([1, 30, 18, 14, 193].getD k 0 : ℕ) * F k := by
    intro k hk
    rw [← cls_card k (mem_range.1 hk), ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
  rw [← h, sum_congr rfl h2]
  simp [sum_range_succ]

private lemma xor_255_lt {n : ℕ} (h : n < 256) : n ^^^ 255 < 256 := Nat.xor_lt_two_pow (n := 8) h (by norm_num)

private lemma sum_xor_255 (F : ℕ → ℝ) : ∑ n ∈ range 256, F (n ^^^ 255) = ∑ n ∈ range 256, F n :=
  sum_nbij' (· ^^^ 255) (· ^^^ 255) (fun _ h => mem_range.2 (xor_255_lt (mem_range.1 h)))
    (fun _ h => mem_range.2 (xor_255_lt (mem_range.1 h))) (fun n _ => by simp)
    (fun n _ => by simp) (fun _ _ => rfl)

private lemma land_eq_of_xor {n m K : ℕ} (h : (n ^^^ m) &&& K = 0) : n &&& K = m &&& K := by
  rwa [Nat.and_xor_distrib_right, Nat.xor_eq_zero_iff] at h

/-- **The distance inequality.** The class of the difference of two patterns bounds the ratio of the weights. -/
private lemma BoxFeas.dist {a b c : ℝ} {w : ℕ → ℝ} (H : BoxFeas a b c w) (ha : 0 ≤ a) {n m : ℕ} (hn : n < 256)
    (hm : m < 256) : w n ≤ clsCost a b c (cls (n ^^^ m)) * w m := by
  unfold cls
  split_ifs with h0 h1 h2 h3
  · rw [Nat.xor_eq_zero_iff.1 h0]
    simp [clsCost]
  · exact H.p n m hn hm (h1.imp land_eq_of_xor land_eq_of_xor)
  · exact H.h n m hn hm (h2.imp land_eq_of_xor land_eq_of_xor)
  · exact H.l n m hn hm (h3.imp land_eq_of_xor land_eq_of_xor)
  · -- two patients: the point in the middle has the patient 0 of `n` and the patient 1 of `m`
    have hk : (n &&& 15) ||| (m &&& 240) < 256 :=
      Nat.or_lt_two_pow (n := 8) (Nat.and_le_left.trans_lt hn) (Nat.and_le_left.trans_lt hm)
    have e1 := H.p n ((n &&& 15) ||| (m &&& 240)) hn hk
      (Or.inr (by simp [Nat.and_or_distrib_right, Nat.and_assoc]))
    have e2 := H.p ((n &&& 15) ||| (m &&& 240)) m hk hm
      (Or.inl (by simp [Nat.and_or_distrib_right, Nat.and_assoc]))
    have := mul_le_mul_of_nonneg_left e2 ha
    simp only [clsCost]
    linarith

private lemma clsCost_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) : 0 < clsCost a b c k := by
  unfold clsCost
  split <;> positivity

/-- The bound for the probability that all eight guesses are correct, with `a = e^ε₁` (patient), `b = e^ε₂` (hospital) and
`c = e^ε₃` (annotator). It is an upper bound for all budgets, and the attained maximum for `1 ≤ a ≤ b ≤ c ≤ a²`. -/
noncomputable def boxAll (a b c : ℝ) : ℝ := 1 / (1 + 30 / a + 18 / b + 14 / c + 193 / a ^ 2)

/-- The bound for the probability of at least one correct guess. It is an upper bound for all budgets, and the attained maximum
for `1 ≤ a ≤ b ≤ c ≤ a²`. -/
noncomputable def boxSome (a b c : ℝ) : ℝ := 1 - 1 / (1 + 30 * a + 18 * b + 14 * c + 193 * a ^ 2)

private lemma popc_all : ∀ n < 256, (8 ≤ popc n ↔ n = 255) := by decide +kernel

private lemma popc_some : ∀ n < 256, (1 ≤ popc n ↔ n ≠ 0) := by decide +kernel

private lemma sum_all (w : ℕ → ℝ) : ∑ n ∈ range 256, w n * (if 8 ≤ popc n then 1 else 0) = w 255 := by
  rw [sum_congr rfl fun n hn => by rw [if_congr (popc_all n (mem_range.1 hn)) rfl rfl]]
  simp

private lemma sum_some (w : ℕ → ℝ) :
    ∑ n ∈ range 256, w n * (if 1 ≤ popc n then 1 else 0) = ∑ n ∈ range 256, w n - w 0 := by
  have h : ∀ n ∈ range 256, w n * (if 1 ≤ popc n then 1 else 0) = w n - if n = 0 then w 0 else 0 := fun n hn => by
    rw [if_congr (popc_some n (mem_range.1 hn)) rfl rfl]
    by_cases h0 : n = 0 <;> simp [h0]
  rw [sum_congr rfl h, sum_sub_distrib]
  simp

/-- **All eight guesses are correct: the upper bound with three budgets.** -/
theorem box_all_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ ε₃ : ℝ}
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε₁ M) (hH : HospitalDP ε₂ M) (hA : AnnotatorDP ε₃ M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 8 ≤ gridCorrect s g then 1 else 0) ≤
      boxAll (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) := by
  refine box_audit_le M hP hH hA G hG (fun n => if 8 ≤ n then 1 else 0) _ fun w _ H => ?_
  have ha := Real.exp_pos ε₁
  have hb := Real.exp_pos ε₂
  have hc := Real.exp_pos ε₃
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  generalize Real.exp ε₃ = c at *
  have h1 : w 255 * ∑ n ∈ range 256, (clsCost a b c (cls (n ^^^ 255)))⁻¹ ≤ ∑ n ∈ range 256, w n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have := H.dist ha.le (n := 255) (m := n) (by norm_num) (mem_range.1 hn)
    rw [Nat.xor_comm] at this
    rwa [← div_eq_mul_inv, div_le_iff₀' (clsCost_pos ha hb hc _)]
  rw [sum_xor_255 fun n => (clsCost a b c (cls n))⁻¹, sum_cls fun k => (clsCost a b c k)⁻¹] at h1
  have hZ : 0 < 1 + 30 / a + 18 / b + 14 / c + 193 / a ^ 2 := by positivity
  rw [sum_all, boxAll, div_mul_eq_mul_div, one_mul, le_div_iff₀ hZ]
  refine le_of_eq_of_le ?_ h1
  simp only [clsCost, div_eq_mul_inv, inv_one]

/-- **At least one correct guess: the upper bound with three budgets.** -/
theorem box_some_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ ε₃ : ℝ}
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε₁ M) (hH : HospitalDP ε₂ M) (hA : AnnotatorDP ε₃ M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) ≤
      boxSome (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) := by
  refine box_audit_le M hP hH hA G hG (fun n => if 1 ≤ n then 1 else 0) _ fun w _ H => ?_
  have ha := Real.exp_pos ε₁
  have hb := Real.exp_pos ε₂
  have hc := Real.exp_pos ε₃
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  generalize Real.exp ε₃ = c at *
  have h1 : ∑ n ∈ range 256, w n ≤ (∑ n ∈ range 256, clsCost a b c (cls n)) * w 0 := by
    rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    have := H.dist ha.le (n := n) (m := 0) (mem_range.1 hn) (by norm_num)
    rwa [Nat.xor_zero] at this
  rw [sum_cls fun k => clsCost a b c k] at h1
  simp only [clsCost] at h1
  have hZ : 0 < 1 + 30 * a + 18 * b + 14 * c + 193 * a ^ 2 := by positivity
  have h2 := (div_le_iff₀' hZ).2 h1
  rw [sum_some, boxSome, sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

/-! ### The two bounds are attained -/

private lemma cls_of_relP {n m : ℕ} (h : relP n m) (hm : m = 0) : cls n ≤ 1 := by
  subst hm
  have h : n &&& 240 = 0 ∨ n &&& 15 = 0 := by simpa [relP] using h
  unfold cls
  split_ifs <;> norm_num

private lemma cls_of_relH {n m : ℕ} (h : relH n m) (hm : m = 0) : cls n ≤ 2 := by
  subst hm
  have h : n &&& 204 = 0 ∨ n &&& 51 = 0 := by simpa [relH] using h
  unfold cls
  split_ifs <;> norm_num

private lemma cls_of_relA {n m : ℕ} (h : relA n m) (hm : m = 0) : cls n ≤ 3 := by
  subst hm
  have h : n &&& 170 = 0 ∨ n &&& 85 = 0 := by simpa [relA] using h
  unfold cls
  split_ifs <;> norm_num

private lemma cls_eq_zero {m : ℕ} (h : cls m = 0) : m = 0 := by
  unfold cls at h
  split_ifs at h
  assumption

private lemma xor_land {n m K : ℕ} (h : n &&& K = m &&& K) : (n ^^^ 255) &&& K = (m ^^^ 255) &&& K := by
  rw [Nat.and_xor_distrib_right, Nat.and_xor_distrib_right, h]

/-- The step of one guarantee with the parameter `e`: only the class `0` needs an argument. -/
private lemma clsCost_step {a b c e : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a ^ 2) (hae : a ≤ e)
    {k k' : ℕ} (h0 : k' = 0 → clsCost a b c k ≤ e) : clsCost a b c k ≤ e * clsCost a b c k' := by
  have hu : clsCost a b c k ≤ a ^ 2 := by unfold clsCost; split <;> nlinarith
  rcases Nat.eq_zero_or_pos k' with h | h
  · have := h0 h
    subst h
    simpa [clsCost] using this
  · have hl : a ≤ clsCost a b c k' := by unfold clsCost; split <;> first | omega | nlinarith
    calc _ ≤ a ^ 2 := hu
      _ = a * a := sq a
      _ ≤ _ := mul_le_mul hae hl (by linarith) (by linarith)

private lemma clsCost_le {a b c e : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ 3)
    (he : clsCost a b c j ≤ e) : clsCost a b c k ≤ e := by
  refine le_trans ?_ he
  interval_cases j <;> interval_cases k <;> simp only [clsCost] <;> linarith

private lemma feas_cls {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ a ^ 2) :
    BoxFeas a b c fun n => clsCost a b c (cls n) where
  p n m _ _ h := clsCost_step ha hab hbc hca le_rfl fun h0 =>
    clsCost_le ha hab hbc (cls_of_relP h (cls_eq_zero h0)) (by norm_num) le_rfl
  h n m _ _ h := clsCost_step ha hab hbc hca hab fun h0 =>
    clsCost_le ha hab hbc (cls_of_relH h (cls_eq_zero h0)) (by norm_num) le_rfl
  l n m _ _ h := clsCost_step ha hab hbc hca (hab.trans hbc) fun h0 =>
    clsCost_le ha hab hbc (cls_of_relA h (cls_eq_zero h0)) (by norm_num) le_rfl

private lemma BoxFeas.inv_xor {a b c : ℝ} {w : ℕ → ℝ} (H : BoxFeas a b c w) (hw : ∀ n, 0 < w n) :
    BoxFeas a b c fun n => (w (n ^^^ 255))⁻¹ := by
  have key : ∀ {x y e : ℝ}, 0 < x → 0 < y → x ≤ e * y → y⁻¹ ≤ e * x⁻¹ := fun {x y e} hx hy h => by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ hy]
    linarith
  exact
    { p := fun n m hn hm h => key (hw _) (hw _) (H.p _ _ (xor_255_lt hm) (xor_255_lt hn)
        (h.imp (fun h => (xor_land h).symm) (fun h => (xor_land h).symm)))
      h := fun n m hn hm h => key (hw _) (hw _) (H.h _ _ (xor_255_lt hm) (xor_255_lt hn)
        (h.imp (fun h => (xor_land h).symm) (fun h => (xor_land h).symm)))
      l := fun n m hn hm h => key (hw _) (hw _) (H.l _ _ (xor_255_lt hm) (xor_255_lt hn)
        (h.imp (fun h => (xor_land h).symm) (fun h => (xor_land h).symm))) }

private lemma exp_sq (ε : ℝ) : Real.exp ε ^ 2 = Real.exp (2 * ε) := by
  rw [two_mul, Real.exp_add, sq]

/-- **The bound for all eight guesses is attained**, for `0 ≤ ε₁ ≤ ε₂ ≤ ε₃ ≤ 2 ε₁`. -/
theorem box_all_attained {ε₁ ε₂ ε₃ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h23 : ε₂ ≤ ε₃) (h31 : ε₃ ≤ 2 * ε₁) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε₁ M ∧ HospitalDP ε₂ M ∧ AnnotatorDP ε₃ M ∧
      auditMean M id (fun s g => if 8 ≤ gridCorrect s g then 1 else 0) =
        boxAll (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) := by
  have hF := feas_cls (Real.one_le_exp h1) (Real.exp_le_exp.2 h12) (Real.exp_le_exp.2 h23)
    ((Real.exp_le_exp.2 h31).trans_eq (exp_sq ε₁).symm)
  have hpos := clsCost_pos (Real.exp_pos ε₁) (Real.exp_pos ε₂) (Real.exp_pos ε₃)
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_attained rfl rfl rfl _ (fun n => inv_pos.2 (hpos _))
    (hF.inv_xor fun n => hpos _) (fun n => if 8 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  rw [sum_all, sum_xor_255 fun n => (clsCost (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) (cls n))⁻¹,
    sum_cls fun k => (clsCost (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) k)⁻¹]
  simp [clsCost, cls, boxAll, div_eq_mul_inv]

/-- **The bound for at least one correct guess is attained**, for `0 ≤ ε₁ ≤ ε₂ ≤ ε₃ ≤ 2 ε₁`. -/
theorem box_some_attained {ε₁ ε₂ ε₃ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h23 : ε₂ ≤ ε₃) (h31 : ε₃ ≤ 2 * ε₁) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε₁ M ∧ HospitalDP ε₂ M ∧ AnnotatorDP ε₃ M ∧
      auditMean M id (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) =
        boxSome (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) := by
  have hF := feas_cls (Real.one_le_exp h1) (Real.exp_le_exp.2 h12) (Real.exp_le_exp.2 h23)
    ((Real.exp_le_exp.2 h31).trans_eq (exp_sq ε₁).symm)
  have hpos := clsCost_pos (Real.exp_pos ε₁) (Real.exp_pos ε₂) (Real.exp_pos ε₃)
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_attained rfl rfl rfl _ (fun n => hpos _) hF (fun n => if 1 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  rw [sum_some, sum_cls fun k => clsCost (Real.exp ε₁) (Real.exp ε₂) (Real.exp ε₃) k]
  have ha := Real.exp_pos ε₁
  have hb := Real.exp_pos ε₂
  have hc := Real.exp_pos ε₃
  simp only [clsCost, cls, ite_true, boxSome]
  rw [sub_div, div_self (by positivity)]

/-! ### What each guarantee adds -/

/-- The patient guarantee alone gives each of the other two guarantees with `2 ε₁`; the values are then those of two independent
patients. -/
theorem boxAll_sq {a : ℝ} (ha : 0 < a) : boxAll a (a ^ 2) (a ^ 2) = (a / (a + 15)) ^ 2 := by
  unfold boxAll
  field_simp
  ring

theorem boxSome_sq (a : ℝ) : boxSome a (a ^ 2) (a ^ 2) = 1 - 1 / (1 + 15 * a) ^ 2 := by
  unfold boxSome
  congr 2
  ring

/-- A smaller hospital or annotator budget gives a strictly smaller value of `boxAll`. In the range `1 ≤ a ≤ b ≤ c ≤ a²`, where
`boxAll` is the maximum, this is a strictly smaller maximum. -/
theorem boxAll_lt {a b c b' c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbb : b ≤ b') (hcc : c ≤ c')
    (h : b < b' ∨ c < c') : boxAll a b c < boxAll a b' c' := by
  have hb' := hb.trans_le hbb
  have hc' := hc.trans_le hcc
  unfold boxAll
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have e1 : 18 / b' ≤ 18 / b := div_le_div_of_nonneg_left (by norm_num) hb hbb
  have e2 : 14 / c' ≤ 14 / c := div_le_div_of_nonneg_left (by norm_num) hc hcc
  rcases h with h | h
  · have : 18 / b' < 18 / b := div_lt_div_of_pos_left (by norm_num) hb h
    linarith
  · have : 14 / c' < 14 / c := div_lt_div_of_pos_left (by norm_num) hc h
    linarith

theorem boxSome_lt {a b c b' c' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hbb : b ≤ b') (hcc : c ≤ c')
    (h : b < b' ∨ c < c') : boxSome a b c < boxSome a b' c' := by
  unfold boxSome
  refine sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) ?_) 1
  rcases h with h | h <;> linarith

/-- For two patients, a guarantee for one patient gives a guarantee with `2 ε` for each replacement, so also for one hospital. -/
theorem PatientDP.hospitalDP {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {M : BoxSecret → Measure Ω} (h : PatientDP ε M) :
    HospitalDP (2 * ε) M := by
  intro s j r S hS
  have h1 := h s 0 (fun u => if u.2 = j then r u else s u) S hS
  have h2 := h (fun u => if u.1 = 0 then (if u.2 = j then r u else s u) else s u) 1
    (fun u => if u.2 = j then r u else s u) S hS
  have e : (fun u : Fin 2 × Fin 2 => if u.1 = 1 then (if u.2 = j then r u else s u) else
      if u.1 = 0 then (if u.2 = j then r u else s u) else s u) = fun u => if u.2 = j then r u else s u := by
    funext u
    obtain ⟨i, j'⟩ := u
    fin_cases i <;> simp
  rw [e] at h2
  rw [two_mul, Real.exp_add, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le)

theorem PatientDP.annotatorDP {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {M : BoxSecret → Measure Ω} (h : PatientDP ε M) :
    AnnotatorDP (2 * ε) M := by
  intro s l r S hS
  have h1 := h s 0 (fun u => Function.update (s u) l (r u)) S hS
  have h2 := h (fun u => if u.1 = 0 then Function.update (s u) l (r u) else s u) 1
    (fun u => Function.update (s u) l (r u)) S hS
  have e : (fun u : Fin 2 × Fin 2 => if u.1 = 1 then Function.update (s u) l (r u) else
      if u.1 = 0 then Function.update (s u) l (r u) else s u) = fun u => Function.update (s u) l (r u) := by
    funext u
    obtain ⟨i, j'⟩ := u
    fin_cases i <;> simp
  rw [e] at h2
  rw [two_mul, Real.exp_add, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le)

/-! ### Equal budgets: the 22 orbits

The symmetries of the box have 22 orbits on the patterns. With equal budgets, the sums over the orbits are enough. -/

/-- The table of the orbit numbers: five bits for each pattern. -/
private def orbTable : ℕ := 0xad28fa3e4ca49ec7b185a3e4c932279b9ca72964a49ec9b9ca9458772d447b1857296472d446a522a4a6e7b1ca945cb61d447b1ca6156472da951122945cb72da98c1665992361d44511225992348d01a4e4e93a2b7b98a628e493a2b8ae06735695a4c37b98a7356962ca452482628e45a4c3524824a0617b9cd6296962d492908262969390c3525282086162d49525283988320c41290822086120c4110420

/-- The number of the orbit of a pattern. -/
private def orb (n : ℕ) : ℕ := (orbTable >>> (5 * n)) % 32

/-- One pattern in each orbit. -/
private def orbRep (i : ℕ) : ℕ :=
  [0, 1, 3, 6, 7, 15, 22, 23, 24, 25, 27, 30, 31, 60, 61, 63, 105, 107, 111, 126, 127, 255].getD i 0

/-- The number of patterns in each orbit. -/
private def orbMult (i : ℕ) : ℕ := [1, 8, 12, 12, 24, 6, 8, 8, 4, 24, 24, 24, 24, 6, 24, 12, 2, 8, 12, 4, 8, 1].getD i 0

/-- The number of correct guesses in each orbit. -/
private def orbPop (i : ℕ) : ℕ := [0, 1, 2, 2, 3, 4, 3, 4, 2, 3, 4, 4, 5, 4, 5, 6, 4, 5, 6, 6, 7, 8].getD i 0

/-- The 62 nonempty sets of cells inside one patient, one hospital or one annotator. -/
private def faceSets : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 40, 42, 48, 49, 50, 51, 64, 65,
    68, 69, 72, 76, 80, 81, 84, 85, 96, 112, 128, 130, 132, 136, 138, 140, 144, 160, 162, 168, 170, 176, 192, 196, 200, 204,
    208, 224, 240]

/-- The number of neighbours of the pattern `n` in the orbit `j`. -/
private def nbCount (n j : ℕ) : ℕ := faceSets.countP fun m => orb (n ^^^ m) == j

/-- Two orbits with a pair of neighbours. -/
private def orbAdj (i j : ℕ) : Bool := nbCount (orbRep i) j != 0

private lemma faceSets_spec : ∀ m < 256, (m ∈ faceSets ↔ cls m = 1 ∨ cls m = 2 ∨ cls m = 3) := by decide +kernel

private lemma orb_lt : ∀ n < 256, orb n < 22 := by decide +kernel

private lemma orb_pop : ∀ n < 256, popc n = orbPop (orb n) := by decide +kernel

private lemma orb_card : ∀ i < 22, #{n ∈ range 256 | orb n = i} = orbMult i := by decide +kernel

/-- The numbers of neighbours in all orbits, as the digits of one number in the base 64. -/
private def nbHash (n : ℕ) : ℕ := (faceSets.map fun m => 64 ^ orb (n ^^^ m)).sum

private lemma nbHash_eq : ∀ n < 256, nbHash n = nbHash (orbRep (orb n)) := by decide +kernel

private lemma faceSets_lt : ∀ m ∈ faceSets, m < 256 := by decide

private lemma orbRep_lt : ∀ i < 22, orbRep i < 256 := by decide

private lemma nbHash_digits {n : ℕ} (hn : n < 256) : nbHash n = ∑ j ∈ range 22, nbCount n j * 64 ^ j := by
  suffices key : ∀ L : List ℕ, (∀ m ∈ L, m < 256) → (L.map fun m => 64 ^ orb (n ^^^ m)).sum =
      ∑ j ∈ range 22, (L.countP fun m => orb (n ^^^ m) == j) * 64 ^ j from key faceSets faceSets_lt
  intro L h
  induction L with
  | nil => simp
  | cons m L ih =>
    have hm : orb (n ^^^ m) ∈ range 22 :=
      mem_range.2 (orb_lt _ (Nat.xor_lt_two_pow (n := 8) hn (h m (by simp))))
    rw [List.map_cons, List.sum_cons, ih fun k hk => h k (by simp [hk])]
    simp only [List.countP_cons, add_mul, sum_add_distrib, beq_iff_eq, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left hm, add_comm]

/-- The digits of a number are unique. -/
private lemma digits_unique {K : ℕ} : ∀ {c d : ℕ → ℕ}, (∀ j, c j < 64) → (∀ j, d j < 64) →
    ∑ j ∈ range K, c j * 64 ^ j = ∑ j ∈ range K, d j * 64 ^ j → ∀ j < K, c j = d j := by
  induction K with
  | zero => intro c d _ _ _ j hj; omega
  | succ K ih =>
    intro c d hc hd h j hj
    rw [sum_range_succ', sum_range_succ'] at h
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one] at h
    have h0 := hc 0
    have h1 := hd 0
    cases j with
    | zero => omega
    | succ j => exact ih (fun j => hc (j + 1)) (fun j => hd (j + 1)) (by omega) j (by omega)

/-- The number of neighbours in an orbit depends only on the orbit. -/
private lemma nbCount_eq {n j : ℕ} (hn : n < 256) (hj : j < 22) : nbCount n j = nbCount (orbRep (orb n)) j := by
  have hc : ∀ n j, nbCount n j < 64 := fun n j => List.countP_le_length.trans_lt (by decide)
  have h := nbHash_eq n hn
  rw [nbHash_digits hn, nbHash_digits (orbRep_lt _ (orb_lt n hn))] at h
  exact digits_unique (hc _) (hc _) h j hj

/-- The number of pairs of neighbours, counted from the two sides. -/
private lemma nbCount_symm : ∀ i < 22, ∀ j < 22,
    orbMult i * nbCount (orbRep i) j = orbMult j * nbCount (orbRep j) i := by decide +kernel

/-- The mean weight of an orbit. -/
private noncomputable def orbAvg (w : ℕ → ℝ) (i : ℕ) : ℝ := (∑ n ∈ range 256 with orb n = i, w n) / orbMult i

private lemma orbMult_pos : ∀ i < 22, 0 < orbMult i := by decide

private lemma BoxFeas.face {a : ℝ} {w : ℕ → ℝ} (H : BoxFeas a a a w) (ha : 0 ≤ a) {n m : ℕ} (hn : n < 256)
    (hm : m ∈ faceSets) : w n ≤ a * w (n ^^^ m) := by
  have hm' := faceSets_lt m hm
  have h := H.dist ha hn (Nat.xor_lt_two_pow (n := 8) hn hm')
  rw [Nat.xor_xor_cancel_left] at h
  rcases (faceSets_spec m hm').1 hm with e | e | e <;> simpa [e, clsCost] using h

/-- **The inequality between two orbits**, from a double count of the pairs of neighbours. -/
private lemma BoxFeas.orbAvg_le {a : ℝ} {w : ℕ → ℝ} (H : BoxFeas a a a w) (ha : 0 ≤ a) {i j : ℕ} (hi : i < 22)
    (hj : j < 22) (hij : orbAdj i j = true) : orbAvg w i ≤ a * orbAvg w j := by
  -- the sum over the pairs of neighbours, seen from the first point
  have count : ∀ i < 22, ∀ j < 22, ∑ n ∈ range 256, ∑ m ∈ faceSets.toFinset,
      (if orb n = i ∧ orb (n ^^^ m) = j then w n else 0) =
        nbCount (orbRep i) j * ∑ n ∈ range 256 with orb n = i, w n := by
    intro i hi j hj
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    by_cases h : orb n = i
    · have e : nbCount n j = #{m ∈ faceSets.toFinset | orb (n ^^^ m) = j} := by
        rw [nbCount, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((by decide : faceSets.Nodup).filter _),
          List.toFinset_filter]
        simp
      simp only [h, true_and, ite_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← e, nbCount_eq (mem_range.1 hn) hj, h]
    · simp [h]
  have h1 := count i hi j hj
  have h2 := count j hj i hi
  have hle : ∑ n ∈ range 256, ∑ m ∈ faceSets.toFinset, (if orb n = i ∧ orb (n ^^^ m) = j then w n else 0) ≤
      a * ∑ n ∈ range 256, ∑ m ∈ faceSets.toFinset, (if orb n = j ∧ orb (n ^^^ m) = i then w n else 0) := by
    have e : ∑ n ∈ range 256, ∑ m ∈ faceSets.toFinset, (if orb n = j ∧ orb (n ^^^ m) = i then w n else 0) =
        ∑ n ∈ range 256, ∑ m ∈ faceSets.toFinset, (if orb n = i ∧ orb (n ^^^ m) = j then w (n ^^^ m) else 0) := by
      rw [sum_comm, sum_comm (s := range 256)]
      refine sum_congr rfl fun m hm => ?_
      have hm := faceSets_lt m (List.mem_toFinset.1 hm)
      refine sum_nbij' (· ^^^ m) (· ^^^ m)
        (fun n h => mem_range.2 (Nat.xor_lt_two_pow (n := 8) (mem_range.1 h) hm))
        (fun n h => mem_range.2 (Nat.xor_lt_two_pow (n := 8) (mem_range.1 h) hm))
        (fun n _ => Nat.xor_xor_cancel_right n m) (fun n _ => Nat.xor_xor_cancel_right n m) fun n _ => ?_
      rw [Nat.xor_xor_cancel_right]
      exact if_congr and_comm rfl rfl
    rw [e, mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    split_ifs
    · exact H.face ha (mem_range.1 hn) (List.mem_toFinset.1 hm)
    · simp
  rw [h1, h2] at hle
  have hs : (orbMult i : ℝ) * nbCount (orbRep i) j = orbMult j * nbCount (orbRep j) i := by
    exact_mod_cast nbCount_symm i hi j hj
  have hc : (0 : ℝ) < nbCount (orbRep i) j := by
    have : nbCount (orbRep i) j ≠ 0 := by simpa [orbAdj] using hij
    exact_mod_cast Nat.pos_of_ne_zero this
  have hmi : (0 : ℝ) < orbMult i := by exact_mod_cast orbMult_pos i hi
  have hmj : (0 : ℝ) < orbMult j := by exact_mod_cast orbMult_pos j hj
  have ei : ∑ n ∈ range 256 with orb n = i, w n = orbMult i * orbAvg w i := by
    unfold orbAvg; field_simp
  have ej : ∑ n ∈ range 256 with orb n = j, w n = orbMult j * orbAvg w j := by
    unfold orbAvg; field_simp
  rw [ei, ej] at hle
  refine le_of_mul_le_mul_left ?_ (mul_pos hmi hc)
  linear_combination hle - a * orbAvg w j * hs

private lemma sum_orb (w : ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ range 256, w n * f (popc n) = ∑ i ∈ range 22, orbMult i * (f (orbPop i) * orbAvg w i) := by
  rw [← sum_fiberwise_of_maps_to (s := range 256) (t := range 22) (g := orb)
    fun n hn => mem_range.2 (orb_lt n (mem_range.1 hn))]
  refine sum_congr rfl fun i hi => ?_
  have hmi : (0 : ℝ) < orbMult i := by exact_mod_cast orbMult_pos i (mem_range.1 hi)
  have e : (orbMult i : ℝ) * (f (orbPop i) * orbAvg w i) = f (orbPop i) * ∑ n ∈ range 256 with orb n = i, w n := by
    unfold orbAvg; field_simp
  rw [e, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn, h⟩ := mem_filter.1 hn
  rw [orb_pop n (mem_range.1 hn), h, mul_comm]

/-- The sum of the means of the orbits with the values `f`. -/
private noncomputable def orbSum (f t : ℕ → ℝ) : ℝ := ∑ i ∈ range 22, orbMult i * (f (orbPop i) * t i)

/-- The sum over the 22 orbits in full. -/
private lemma sum_orb_expand (f t : ℕ → ℝ) : orbSum f t =
    f 0 * t 0 + f 1 * (8 * t 1) + f 2 * (12 * t 2 + 12 * t 3 + 4 * t 8) + f 3 * (24 * t 4 + 8 * t 6 + 24 * t 9) +
    f 4 * (6 * t 5 + 8 * t 7 + 24 * t 10 + 24 * t 11 + 6 * t 13 + 2 * t 16) +
    f 5 * (24 * t 12 + 24 * t 14 + 8 * t 17) + f 6 * (12 * t 15 + 12 * t 18 + 4 * t 19) + f 7 * (8 * t 20) + f 8 * t 21 := by
  simp only [orbSum, sum_range_succ, sum_range_zero, orbMult, orbPop, List.getD_cons_succ, List.getD_cons_zero]
  push_cast
  ring

/-- The inequalities between the orbits, for equal budgets with `a = e^ε`. -/
private def OrbFeas (a : ℝ) (t : ℕ → ℝ) : Prop := ∀ i j, i < 22 → j < 22 → orbAdj i j = true → t i ≤ a * t j

/-- **The reduction for equal budgets.** -/
private lemma box_equal_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ t : ℕ → ℝ, OrbFeas (Real.exp ε) t → orbSum f t ≤ m * orbSum (fun _ => 1) t) :
    auditMean M G (fun s g => f (gridCorrect s g)) ≤ m := by
  refine box_audit_le M hP hH hA G hG f m fun w _ H => ?_
  have h := hf (orbAvg w) fun i j hi hj hij => H.orbAvg_le (Real.exp_pos ε).le hi hj hij
  rw [orbSum, orbSum, ← sum_orb, ← sum_orb w fun _ => 1] at h
  simpa using h

/-- **The mechanism with integer levels**: the weight of a pattern in the orbit `i` is `a ^ L i`. -/
private lemma box_equal_attained {ε : ℝ} (hε : 0 ≤ ε) (L : ℕ → ℕ)
    (hL : ∀ i < 22, ∀ j < 22, orbAdj i j = true → L i ≤ L j + 1) (f : ℕ → ℝ) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => f (gridCorrect s g)) =
        orbSum f (fun i => Real.exp ε ^ L i) / orbSum (fun _ => 1) fun i => Real.exp ε ^ L i := by
  have hE := Real.one_le_exp hε
  generalize ha : Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  have key : ∀ n m, n < 256 → m < 256 → n ^^^ m ∈ faceSets ∨ n = m → a ^ L (orb n) ≤ a * a ^ L (orb m) := by
    intro n m hn hm h
    rw [← pow_succ']
    refine pow_le_pow_right₀ hE ?_
    rcases h with h | h
    · refine hL _ (orb_lt n hn) _ (orb_lt m hm) ?_
      have : 0 < nbCount n (orb m) := List.countP_pos_iff.2 ⟨n ^^^ m, h, by simp⟩
      rw [nbCount_eq hn (orb_lt m hm)] at this
      simpa [orbAdj] using this.ne'
    · rw [h]; omega
  have hcls : ∀ n m, n < 256 → m < 256 → cls (n ^^^ m) ≤ 3 → n ^^^ m ∈ faceSets ∨ n = m := by
    intro n m hn hm h
    rcases Nat.eq_zero_or_pos (cls (n ^^^ m)) with h0 | h0
    · exact Or.inr (Nat.xor_eq_zero_iff.1 (cls_eq_zero h0))
    · exact Or.inl ((faceSets_spec _ (Nat.xor_lt_two_pow (n := 8) hn hm)).2 (by omega))
  have hx : ∀ {n m K : ℕ}, n &&& K = m &&& K → (n ^^^ m) &&& K = 0 &&& K := fun {n m K} h => by
    rw [Nat.and_xor_distrib_right, h, Nat.xor_self, Nat.zero_and]
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_attained ha ha ha (fun n => a ^ L (orb n)) (fun n => pow_pos ha0 _)
    { p := fun n m hn hm h => key n m hn hm (hcls n m hn hm ((cls_of_relP (h.imp hx hx) rfl).trans (by norm_num)))
      h := fun n m hn hm h => key n m hn hm (hcls n m hn hm ((cls_of_relH (h.imp hx hx) rfl).trans (by norm_num)))
      l := fun n m hn hm h => key n m hn hm (hcls n m hn hm (cls_of_relA (h.imp hx hx) rfl)) } f
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  -- the mean of a constant function on an orbit
  have hav : ∀ i ∈ range 22, orbAvg (fun n => a ^ L (orb n)) i = a ^ L i := by
    intro i hi
    have hi := mem_range.1 hi
    have hmi : (0 : ℝ) < orbMult i := by exact_mod_cast orbMult_pos i hi
    rw [orbAvg, sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2], sum_const, orb_card i hi, nsmul_eq_mul]
    field_simp
  have e : ∀ F : ℕ → ℝ, ∑ n ∈ range 256, a ^ L (orb n) * F (popc n) = orbSum F fun i => a ^ L i := by
    intro F
    rw [sum_orb (fun n => a ^ L (orb n)) F, orbSum]
    exact sum_congr rfl fun i hi => by rw [hav i hi]
  have e1 := e fun _ => 1
  simp only [mul_one] at e1
  rw [e, e1]

/-! ### The middle tails for equal budgets

In each proof, `k0`, `k1`, … are the inequalities between the orbits with the multipliers of the dual linear program. -/

/-- The largest probability of at least two correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail2 (a : ℝ) : ℝ := 1 - 9 / (77 * a ^ 2 + 170 * a + 9)

/-- The largest probability of at least three correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail3 (a : ℝ) : ℝ := 1 - 37 / (13 * a ^ 2 + 206 * a + 37)

/-- The largest probability of at least four correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail4 (a : ℝ) : ℝ := 1 - 93 / (a ^ 2 + 162 * a + 93)

/-- The largest probability of at least five correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail5 (a : ℝ) : ℝ := 93 * a ^ 2 / (93 * a ^ 2 + 162 * a + 1)

/-- The largest probability of at least six correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail6 (a : ℝ) : ℝ := 37 * a ^ 2 / (37 * a ^ 2 + 206 * a + 13)

/-- The largest probability of at least seven correct guesses, for three equal budgets with `a = e^ε`. -/
noncomputable def boxTail7 (a : ℝ) : ℝ := 9 * a ^ 2 / (9 * a ^ 2 + 170 * a + 77)

private lemma cert_tail2 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 2 ≤ n then 1 else 0) t ≤ boxTail2 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail2 a = (77 * a ^ 2 + 170 * a) / (77 * a ^ 2 + 170 * a + 9) := by
    unfold boxTail2
    field_simp
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have hL := h1
  have q0 : 0 ≤ 101 * a - 4 := by
    have hu := sub_nonneg.2 hL
    have e : 101 * a - 4 = 101 * (a - 1) ^ 1 + 97 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 2 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 2 * a ^ 2 * (101 * a + 50) from mul_nonneg (by positivity) (by positivity))
  have k1 := mul_le_mul_of_nonneg_left (H 3 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 2 from by positivity)
  have k2 := mul_le_mul_of_nonneg_left (H 4 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 36 * a ^ 2 * (7 * a + 6) from mul_nonneg (by positivity) (by positivity))
  have k3 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (77 * a + 62) from mul_nonneg (by positivity) (by positivity))
  have k4 := mul_le_mul_of_nonneg_left (H 6 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 18 * a ^ 2 * (a + 4) from mul_nonneg (by positivity) (by positivity))
  have k5 := mul_le_mul_of_nonneg_left (H 7 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 from by positivity)
  have k6 := mul_le_mul_of_nonneg_left (H 8 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 36 * a ^ 2 from by positivity)
  have k7 := mul_le_mul_of_nonneg_left (H 9 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 * (a + 3) from mul_nonneg (by positivity) (by positivity))
  have k8 := mul_le_mul_of_nonneg_left (H 10 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 * (a + 3) from mul_nonneg (by positivity) (by positivity))
  have k9 := mul_le_mul_of_nonneg_left (H 11 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 216 * a ^ 2 from by positivity)
  have k10 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 216 * a ^ 2 from by positivity)
  have k11 := mul_le_mul_of_nonneg_left (H 13 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 54 * a ^ 2 from by positivity)
  have k12 := mul_le_mul_of_nonneg_left (H 14 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 2 * a ^ 1 * (101 * a - 4) from mul_nonneg (by positivity) q0)
  have k13 := mul_le_mul_of_nonneg_left (H 14 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 2 * a ^ 1 * (7 * a + 4) from mul_nonneg (by positivity) (by positivity))
  have k14 := mul_le_mul_of_nonneg_left (H 15 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 2 from by positivity)
  have k15 := mul_le_mul_of_nonneg_left (H 16 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 18 * a ^ 2 from by positivity)
  have k16 := mul_le_mul_of_nonneg_left (H 17 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 from by positivity)
  have k17 := mul_le_mul_of_nonneg_left (H 18 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 2 from by positivity)
  have k18 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 36 * a ^ 2 from by positivity)
  have k19 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 from by positivity)
  have k20 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 9 * a ^ 2 from by positivity)
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- **At least two correct guesses**, equal budgets: the upper bound. -/
theorem box_tail2_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) ≤ boxTail2 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 2 ≤ n then 1 else 0) _ fun _ H => cert_tail2 (Real.one_le_exp hε) H

/-- The upper bound `box_tail2_le` is attained. -/
theorem box_tail2_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) = boxTail2 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => if 2 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail2]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_tail3 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 3 ≤ n then 1 else 0) t ≤ boxTail3 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail3 a = (13 * a ^ 2 + 206 * a) / (13 * a ^ 2 + 206 * a + 37) := by
    unfold boxTail3
    field_simp
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  rcases le_total a (164 / 13) with hR | hL
  · have hL := h1
    have q0 : 0 ≤ 164 - 13 * a := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 164 - 13 * a = 13 * ((a - 1) ^ 0 * ((164 / 13) - a) ^ 1) := by ring
      rw [e]
      positivity
    have k0 := mul_le_mul_of_nonneg_left (H 4 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (164 - 13 * a) from mul_nonneg (by positivity) q0)
    have k1 := mul_le_mul_of_nonneg_left (H 4 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (13 * a + 58) from mul_nonneg (by positivity) (by positivity))
    have k2 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 1 * a ^ 2 * (13 * a + 206) from mul_nonneg (by positivity) (by positivity))
    have k3 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (3 * a + 2) from mul_nonneg (by positivity) (by positivity))
    have k4 := mul_le_mul_of_nonneg_left (H 6 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k5 := mul_le_mul_of_nonneg_left (H 7 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k6 := mul_le_mul_of_nonneg_left (H 9 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k7 := mul_le_mul_of_nonneg_left (H 10 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k8 := mul_le_mul_of_nonneg_left (H 11 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k9 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 44 * a ^ 2 * (3 * a + 2) from mul_nonneg (by positivity) (by positivity))
    have k10 := mul_le_mul_of_nonneg_left (H 12 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2 * a ^ 2 * (4 * a + 15) from mul_nonneg (by positivity) (by positivity))
    have k11 := mul_le_mul_of_nonneg_left (H 12 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2 * a ^ 2 * (78 * a + 385) from mul_nonneg (by positivity) (by positivity))
    have k12 := mul_le_mul_of_nonneg_left (H 13 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 222 * a ^ 2 from by positivity)
    have k13 := mul_le_mul_of_nonneg_left (H 14 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 148 * a ^ 2 * (a + 6) from mul_nonneg (by positivity) (by positivity))
    have k14 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 444 * a ^ 2 from by positivity)
    have k15 := mul_le_mul_of_nonneg_left (H 16 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 74 * a ^ 2 from by positivity)
    have k16 := mul_le_mul_of_nonneg_left (H 17 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k17 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 444 * a ^ 2 from by positivity)
    have k18 := mul_le_mul_of_nonneg_left (H 19 14 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 148 * a ^ 2 from by positivity)
    have k19 := mul_le_mul_of_nonneg_left (H 20 12 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k20 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 37 * a ^ 2 from by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
        + k17 + k18 + k19 + k20
  · have q0 : 0 ≤ 13 * a - 16 := by
      have hu := sub_nonneg.2 hL
      have e : 13 * a - 16 = 13 * (a - (164 / 13)) ^ 1 + 148 * (a - (164 / 13)) ^ 0 := by ring
      rw [e]
      positivity
    have k0 := mul_le_mul_of_nonneg_left (H 4 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 16 * a ^ 2 * (5 * a + 28) from mul_nonneg (by positivity) (by positivity))
    have k1 := mul_le_mul_of_nonneg_left (H 4 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (2 * a + 63) from mul_nonneg (by positivity) (by positivity))
    have k2 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 1 * a ^ 2 * (13 * a + 206) from mul_nonneg (by positivity) (by positivity))
    have k3 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (3 * a + 2) from mul_nonneg (by positivity) (by positivity))
    have k4 := mul_le_mul_of_nonneg_left (H 6 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k5 := mul_le_mul_of_nonneg_left (H 7 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k6 := mul_le_mul_of_nonneg_left (H 9 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k7 := mul_le_mul_of_nonneg_left (H 10 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (35 * a + 159) from mul_nonneg (by positivity) (by positivity))
    have k8 := mul_le_mul_of_nonneg_left (H 10 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 12 * a ^ 2 * (13 * a + 21) from mul_nonneg (by positivity) (by positivity))
    have k9 := mul_le_mul_of_nonneg_left (H 11 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k10 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (13 * a + 206) from mul_nonneg (by positivity) (by positivity))
    have k11 := mul_le_mul_of_nonneg_left (H 13 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 222 * a ^ 2 from by positivity)
    have k12 := mul_le_mul_of_nonneg_left (H 14 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 888 * a ^ 2 from by positivity)
    have k13 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 444 * a ^ 2 from by positivity)
    have k14 := mul_le_mul_of_nonneg_left (H 16 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 74 * a ^ 2 from by positivity)
    have k15 := mul_le_mul_of_nonneg_left (H 17 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k16 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 444 * a ^ 2 from by positivity)
    have k17 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 32 * a ^ 1 * (3 * a + 2) from mul_nonneg (by positivity) (by positivity))
    have k18 := mul_le_mul_of_nonneg_left (H 19 12 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 1 * (13 * a - 16) from mul_nonneg (by positivity) q0)
    have k19 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 296 * a ^ 2 from by positivity)
    have k20 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 37 * a ^ 2 from by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
        + k17 + k18 + k19 + k20

/-- **At least three correct guesses**, equal budgets: the upper bound. -/
theorem box_tail3_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) ≤ boxTail3 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 3 ≤ n then 1 else 0) _ fun _ H => cert_tail3 (Real.one_le_exp hε) H

/-- The upper bound `box_tail3_le` is attained. -/
theorem box_tail3_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) = boxTail3 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => if 3 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail3]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_tail4 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 4 ≤ n then 1 else 0) t ≤ boxTail4 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail4 a = (a ^ 2 + 162 * a) / (a ^ 2 + 162 * a + 93) := by
    unfold boxTail4
    field_simp
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  rcases le_total a (223 / 8) with hR | hL
  · have hL := h1
    have q0 : 0 ≤ 223 - 8 * a := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 223 - 8 * a = 8 * ((a - 1) ^ 0 * ((223 / 8) - a) ^ 1) := by ring
      rw [e]
      positivity
    have q1 : 0 ≤ 213 - 5 * a := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 213 - 5 * a = (589 / 215) * ((a - 1) ^ 1 * ((223 / 8) - a) ^ 0) + (1664 / 215) * ((a
          - 1) ^ 0 * ((223 / 8) - a) ^ 1) := by ring
      rw [e]
      positivity
    have q2 : 0 ≤ 117 - a := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 117 - a = (713 / 215) * ((a - 1) ^ 1 * ((223 / 8) - a) ^ 0) + (928 / 215) * ((a
          - 1) ^ 0 * ((223 / 8) - a) ^ 1) := by ring
      rw [e]
      positivity
    have q3 : 0 ≤ 519 - 10 * a := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 519 - 10 * a = (1922 / 215) * ((a - 1) ^ 1 * ((223 / 8) - a) ^ 0) + (4072 / 215) * ((a
          - 1) ^ 0 * ((223 / 8) - a) ^ 1) := by ring
      rw [e]
      positivity
    have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 1 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
    have k1 := mul_le_mul_of_nonneg_left (H 5 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (23 * a + 99) from mul_nonneg (by positivity) (by positivity))
    have k2 := mul_le_mul_of_nonneg_left (H 7 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 744 * a ^ 2 from by positivity)
    have k3 := mul_le_mul_of_nonneg_left (H 10 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 6 * a ^ 2 * (223 - 8 * a) from mul_nonneg (by positivity) q0)
    have k4 := mul_le_mul_of_nonneg_left (H 10 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
    have k5 := mul_le_mul_of_nonneg_left (H 10 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2 * a ^ 2 * (22 * a + 123) from mul_nonneg (by positivity) (by positivity))
    have k6 := mul_le_mul_of_nonneg_left (H 11 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2232 * a ^ 2 from by positivity)
    have k7 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (a + 69) from mul_nonneg (by positivity) (by positivity))
    have k8 := mul_le_mul_of_nonneg_left (H 12 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 12 * a ^ 2 * (a + 69) from mul_nonneg (by positivity) (by positivity))
    have k9 := mul_le_mul_of_nonneg_left (H 12 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 4 * a ^ 2 * (213 - 5 * a) from mul_nonneg (by positivity) q1)
    have k10 := mul_le_mul_of_nonneg_left (H 13 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 558 * a ^ 2 from by positivity)
    have k11 := mul_le_mul_of_nonneg_left (H 14 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (117 - a) from mul_nonneg (by positivity) q2)
    have k12 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
    have k13 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 1116 * a ^ 2 from by positivity)
    have k14 := mul_le_mul_of_nonneg_left (H 16 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 186 * a ^ 2 from by positivity)
    have k15 := mul_le_mul_of_nonneg_left (H 17 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 744 * a ^ 2 from by positivity)
    have k16 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2 * a ^ 2 * (10 * a + 39) from mul_nonneg (by positivity) (by positivity))
    have k17 := mul_le_mul_of_nonneg_left (H 18 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 2 * a ^ 2 * (519 - 10 * a) from mul_nonneg (by positivity) q3)
    have k18 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 372 * a ^ 2 from by positivity)
    have k19 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 744 * a ^ 2 from by positivity)
    have k20 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 93 * a ^ 2 from by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
        + k17 + k18 + k19 + k20
  · rcases le_total a (561 / 4) with hR | hL
    · have q0 : 0 ≤ 396 - a := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : 396 - a = (66 / 29) * ((a - (223 / 8)) ^ 1 * ((561 / 4) - a) ^ 0) + (95 / 29) * ((a
            - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have q1 : 0 ≤ 327 - 2 * a := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : 327 - 2 * a = (12 / 29) * ((a - (223 / 8)) ^ 1 * ((561 / 4) - a) ^ 0) + (70 / 29) * ((a
            - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have q2 : 0 ≤ 11 * a - 78 := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : 11 * a - 78 = (378 / 29) * ((a - (223 / 8)) ^ 1 * ((561 / 4) - a) ^ 0) + (59 / 29) * ((a
            - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have q3 : 0 ≤ 561 - 4 * a := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : 561 - 4 * a = 4 * ((a - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have q4 : 0 ≤ a - 24 := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : a - 24 = (30 / 29) * ((a - (223 / 8)) ^ 1 * ((561 / 4) - a) ^ 0) + (1 / 29) * ((a
            - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have q5 : 0 ≤ 5 * a - 58 := by
        have hu := sub_nonneg.2 hL
        have hw := sub_nonneg.2 hR
        have e : 5 * a - 58 = (166 / 29) * ((a - (223 / 8)) ^ 1 * ((561 / 4) - a) ^ 0) + (21 / 29) * ((a
            - (223 / 8)) ^ 0 * ((561 / 4) - a) ^ 1) := by ring
        rw [e]
        positivity
      have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k1 := mul_le_mul_of_nonneg_left (H 5 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1 * a ^ 2 * (396 - a) from mul_nonneg (by positivity) q0)
      have k2 := mul_le_mul_of_nonneg_left (H 7 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k3 := mul_le_mul_of_nonneg_left (H 10 2 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 6 * a ^ 2 * (2 * a + 45) from mul_nonneg (by positivity) (by positivity))
      have k4 := mul_le_mul_of_nonneg_left (H 10 9 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 6 * a ^ 2 * (327 - 2 * a) from mul_nonneg (by positivity) q1)
      have k5 := mul_le_mul_of_nonneg_left (H 11 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2232 * a ^ 2 from by positivity)
      have k6 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 8 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k7 := mul_le_mul_of_nonneg_left (H 12 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 3 * a ^ 2 * (11 * a - 78) from mul_nonneg (by positivity) q2)
      have k8 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 4 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k9 := mul_le_mul_of_nonneg_left (H 13 2 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 558 * a ^ 2 from by positivity)
      have k10 := mul_le_mul_of_nonneg_left (H 14 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2 * a ^ 2 * (561 - 4 * a) from mul_nonneg (by positivity) q3)
      have k11 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2 * a ^ 2 * (4 * a + 555) from mul_nonneg (by positivity) (by positivity))
      have k12 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1116 * a ^ 2 from by positivity)
      have k13 := mul_le_mul_of_nonneg_left (H 16 6 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 186 * a ^ 2 from by positivity)
      have k14 := mul_le_mul_of_nonneg_left (H 17 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k15 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 12 * a ^ 2 * (a - 24) from mul_nonneg (by positivity) q4)
      have k16 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 18 * a ^ 2 * (2 * a + 107) from mul_nonneg (by positivity) (by positivity))
      have k17 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 372 * a ^ 2 from by positivity)
      have k18 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k19 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 9 * a ^ 1 * (5 * a - 58) from mul_nonneg (by positivity) q5)
      have k20 := mul_le_mul_of_nonneg_left (H 21 18 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 6 * a ^ 1 * (8 * a + 87) from mul_nonneg (by positivity) (by positivity))
      refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
      linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
          + k17 + k18 + k19 + k20
    · have q0 : 0 ≤ a - 55 := by
        have hu := sub_nonneg.2 hL
        have e : a - 55 = 1 * (a - (561 / 4)) ^ 1 + (341 / 4) * (a - (561 / 4)) ^ 0 := by ring
        rw [e]
        positivity
      have q1 : 0 ≤ a - 117 := by
        have hu := sub_nonneg.2 hL
        have e : a - 117 = 1 * (a - (561 / 4)) ^ 1 + (93 / 4) * (a - (561 / 4)) ^ 0 := by ring
        rw [e]
        positivity
      have q2 : 0 ≤ 4 * a - 3 := by
        have hu := sub_nonneg.2 hL
        have e : 4 * a - 3 = 4 * (a - (561 / 4)) ^ 1 + 558 * (a - (561 / 4)) ^ 0 := by ring
        rw [e]
        positivity
      have q3 : 0 ≤ 13 * a - 1056 := by
        have hu := sub_nonneg.2 hL
        have e : 13 * a - 1056 = 13 * (a - (561 / 4)) ^ 1 + (3069 / 4) * (a - (561 / 4)) ^ 0 := by ring
        rw [e]
        positivity
      have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k1 := mul_le_mul_of_nonneg_left (H 5 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 12 * a ^ 2 * (a - 55) from mul_nonneg (by positivity) q0)
      have k2 := mul_le_mul_of_nonneg_left (H 7 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k3 := mul_le_mul_of_nonneg_left (H 10 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2232 * a ^ 2 from by positivity)
      have k4 := mul_le_mul_of_nonneg_left (H 11 1 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2232 * a ^ 2 from by positivity)
      have k5 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 8 * a ^ 2 * (a - 117) from mul_nonneg (by positivity) q1)
      have k6 := mul_le_mul_of_nonneg_left (H 12 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 6 * a ^ 2 * (4 * a - 3) from mul_nonneg (by positivity) q2)
      have k7 := mul_le_mul_of_nonneg_left (H 12 6 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 8 * a ^ 2 * (a - 117) from mul_nonneg (by positivity) q1)
      have k8 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 4 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k9 := mul_le_mul_of_nonneg_left (H 12 9 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 6 * a ^ 2 * (4 * a + 617) from mul_nonneg (by positivity) (by positivity))
      have k10 := mul_le_mul_of_nonneg_left (H 13 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 558 * a ^ 2 from by positivity)
      have k11 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 2232 * a ^ 2 from by positivity)
      have k12 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 12 * a ^ 2 * (a + 162) from mul_nonneg (by positivity) (by positivity))
      have k13 := mul_le_mul_of_nonneg_left (H 16 9 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 186 * a ^ 2 from by positivity)
      have k14 := mul_le_mul_of_nonneg_left (H 17 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k15 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1116 * a ^ 2 from by positivity)
      have k16 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 372 * a ^ 2 from by positivity)
      have k17 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 744 * a ^ 2 from by positivity)
      have k18 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 1 * a ^ 1 * (13 * a - 1056) from mul_nonneg (by positivity) q3)
      have k19 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 4 * a ^ 1 * (17 * a + 57) from mul_nonneg (by positivity) (by positivity))
      have k20 := mul_le_mul_of_nonneg_left (H 21 15 (by norm_num) (by norm_num) (by decide))
        (show 0 ≤ 12 * a ^ 1 * (a + 69) from mul_nonneg (by positivity) (by positivity))
      refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
      linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
          + k17 + k18 + k19 + k20

/-- **At least four correct guesses**, equal budgets: the upper bound. -/
theorem box_tail4_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) ≤ boxTail4 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 4 ≤ n then 1 else 0) _ fun _ H => cert_tail4 (Real.one_le_exp hε) H

/-- The upper bound `box_tail4_le` is attained. -/
theorem box_tail4_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) = boxTail4 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2].getD i 0)
    (by decide +kernel) (fun n => if 4 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail4]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_tail5 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 5 ≤ n then 1 else 0) t ≤ boxTail5 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail5 a = (93 * a ^ 2) / (93 * a ^ 2 + 162 * a + 1) := by
    rw [boxTail5]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have hL := h1
  have q0 : 0 ≤ 117 * a - 1 := by
    have hu := sub_nonneg.2 hL
    have e : 117 * a - 1 = 117 * (a - 1) ^ 1 + 116 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have q1 : 0 ≤ 99 * a - 8 := by
    have hu := sub_nonneg.2 hL
    have e : 99 * a - 8 = 99 * (a - 1) ^ 1 + 91 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have q2 : 0 ≤ 17 * a - 2 := by
    have hu := sub_nonneg.2 hL
    have e : 17 * a - 2 = 17 * (a - 1) ^ 1 + 15 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have q3 : 0 ≤ 396 * a - 1 := by
    have hu := sub_nonneg.2 hL
    have e : 396 * a - 1 = 396 * (a - 1) ^ 1 + 395 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 93 * a ^ 3 from by positivity)
  have k1 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 744 * a ^ 3 from by positivity)
  have k2 := mul_le_mul_of_nonneg_left (H 12 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1116 * a ^ 3 from by positivity)
  have k3 := mul_le_mul_of_nonneg_left (H 12 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1116 * a ^ 3 from by positivity)
  have k4 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 372 * a ^ 3 from by positivity)
  have k5 := mul_le_mul_of_nonneg_left (H 12 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 12 * a ^ 2 * (45 * a + 2) from mul_nonneg (by positivity) (by positivity))
  have k6 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 744 * a ^ 3 from by positivity)
  have k7 := mul_le_mul_of_nonneg_left (H 14 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (183 * a + 4) from mul_nonneg (by positivity) (by positivity))
  have k8 := mul_le_mul_of_nonneg_left (H 14 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (117 * a - 1) from mul_nonneg (by positivity) q0)
  have k9 := mul_le_mul_of_nonneg_left (H 14 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 558 * a ^ 3 from by positivity)
  have k10 := mul_le_mul_of_nonneg_left (H 14 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 186 * a ^ 3 from by positivity)
  have k11 := mul_le_mul_of_nonneg_left (H 15 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (99 * a + 23) from mul_nonneg (by positivity) (by positivity))
  have k12 := mul_le_mul_of_nonneg_left (H 15 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 744 * a ^ 3 from by positivity)
  have k13 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (99 * a - 8) from mul_nonneg (by positivity) q1)
  have k14 := mul_le_mul_of_nonneg_left (H 15 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 2 * (17 * a - 2) from mul_nonneg (by positivity) q2)
  have k15 := mul_le_mul_of_nonneg_left (H 17 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (162 * a + 1) from mul_nonneg (by positivity) (by positivity))
  have k16 := mul_le_mul_of_nonneg_left (H 18 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (396 * a - 1) from mul_nonneg (by positivity) q3)
  have k17 := mul_le_mul_of_nonneg_left (H 18 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (45 * a + 2) from mul_nonneg (by positivity) (by positivity))
  have k18 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (162 * a + 1) from mul_nonneg (by positivity) (by positivity))
  have k19 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (162 * a + 1) from mul_nonneg (by positivity) (by positivity))
  have k20 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (162 * a + 1) from mul_nonneg (by positivity) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- **At least five correct guesses**, equal budgets: the upper bound. -/
theorem box_tail5_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 5 ≤ gridCorrect s g then 1 else 0) ≤ boxTail5 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 5 ≤ n then 1 else 0) _ fun _ H => cert_tail5 (Real.one_le_exp hε) H

/-- The upper bound `box_tail5_le` is attained. -/
theorem box_tail5_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 5 ≤ gridCorrect s g then 1 else 0) = boxTail5 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => if 5 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail5]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_tail6 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 6 ≤ n then 1 else 0) t ≤ boxTail6 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail6 a = (37 * a ^ 2) / (37 * a ^ 2 + 206 * a + 13) := by
    rw [boxTail6]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have hL := h1
  have q0 : 0 ≤ 16 * a - 13 := by
    have hu := sub_nonneg.2 hL
    have e : 16 * a - 13 = 16 * (a - 1) ^ 1 + 3 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have q1 : 0 ≤ 282 * a - 169 := by
    have hu := sub_nonneg.2 hL
    have e : 282 * a - 169 = 282 * (a - 1) ^ 1 + 113 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 2 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 37 * a ^ 3 from by positivity)
  have k1 := mul_le_mul_of_nonneg_left (H 2 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 148 * a ^ 3 from by positivity)
  have k2 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 296 * a ^ 3 from by positivity)
  have k3 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 37 * a ^ 2 * (12 * a + 5) from mul_nonneg (by positivity) (by positivity))
  have k4 := mul_le_mul_of_nonneg_left (H 15 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 74 * a ^ 2 * (3 * a + 4) from mul_nonneg (by positivity) (by positivity))
  have k5 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 888 * a ^ 3 from by positivity)
  have k6 := mul_le_mul_of_nonneg_left (H 15 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 25 * a ^ 2 * (16 * a - 13) from mul_nonneg (by positivity) q0)
  have k7 := mul_le_mul_of_nonneg_left (H 15 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 222 * a ^ 3 from by positivity)
  have k8 := mul_le_mul_of_nonneg_left (H 15 17 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 296 * a ^ 3 from by positivity)
  have k9 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 444 * a ^ 3 from by positivity)
  have k10 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 296 * a ^ 3 from by positivity)
  have k11 := mul_le_mul_of_nonneg_left (H 18 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (488 * a + 325) from mul_nonneg (by positivity) (by positivity))
  have k12 := mul_le_mul_of_nonneg_left (H 18 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (282 * a - 169) from mul_nonneg (by positivity) q1)
  have k13 := mul_le_mul_of_nonneg_left (H 18 14 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 888 * a ^ 3 from by positivity)
  have k14 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 74 * a ^ 3 from by positivity)
  have k15 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (206 * a + 13) from mul_nonneg (by positivity) (by positivity))
  have k16 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (16 * a - 13) from mul_nonneg (by positivity) q0)
  have k17 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 296 * a ^ 3 from by positivity)
  have k18 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 888 * a ^ 3 from by positivity)
  have k19 := mul_le_mul_of_nonneg_left (H 20 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 4 * a ^ 2 * (100 * a + 39) from mul_nonneg (by positivity) (by positivity))
  have k20 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (206 * a + 13) from mul_nonneg (by positivity) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- **At least six correct guesses**, equal budgets: the upper bound. -/
theorem box_tail6_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 6 ≤ gridCorrect s g then 1 else 0) ≤ boxTail6 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 6 ≤ n then 1 else 0) _ fun _ H => cert_tail6 (Real.one_le_exp hε) H

/-- The upper bound `box_tail6_le` is attained. -/
theorem box_tail6_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 6 ≤ gridCorrect s g then 1 else 0) = boxTail6 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => if 6 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail6]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_tail7 {a : ℝ} (h1 : 1 ≤ a) {t : ℕ → ℝ} (H : OrbFeas a t) :
    orbSum (fun n => if 7 ≤ n then 1 else 0) t ≤ boxTail7 a * orbSum (fun _ => 1) t := by
  have ha0 : 0 < a := by linarith
  have e : boxTail7 a = (9 * a ^ 2) / (9 * a ^ 2 + 170 * a + 77) := by
    rw [boxTail7]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have hL := h1
  have q0 : 0 ≤ 154 * a - 59 := by
    have hu := sub_nonneg.2 hL
    have e : 154 * a - 59 = 154 * (a - 1) ^ 1 + 95 * (a - 1) ^ 0 := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 4 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 9 * a ^ 3 from by positivity)
  have k1 := mul_le_mul_of_nonneg_left (H 4 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 3 from by positivity)
  have k2 := mul_le_mul_of_nonneg_left (H 4 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 36 * a ^ 3 from by positivity)
  have k3 := mul_le_mul_of_nonneg_left (H 5 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 3 from by positivity)
  have k4 := mul_le_mul_of_nonneg_left (H 5 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 54 * a ^ 3 from by positivity)
  have k5 := mul_le_mul_of_nonneg_left (H 10 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 3 from by positivity)
  have k6 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 3 from by positivity)
  have k7 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 216 * a ^ 3 from by positivity)
  have k8 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 18 * a ^ 3 from by positivity)
  have k9 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 9 * a ^ 2 * (24 * a + 13) from mul_nonneg (by positivity) (by positivity))
  have k10 := mul_le_mul_of_nonneg_left (H 20 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 54 * a ^ 2 * (a + 3) from mul_nonneg (by positivity) (by positivity))
  have k11 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 3 from by positivity)
  have k12 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 2 * (2 * a + 1) from mul_nonneg (by positivity) (by positivity))
  have k13 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 216 * a ^ 3 from by positivity)
  have k14 := mul_le_mul_of_nonneg_left (H 20 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (154 * a - 59) from mul_nonneg (by positivity) q0)
  have k15 := mul_le_mul_of_nonneg_left (H 20 14 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 2 * (3 * a + 1) from mul_nonneg (by positivity) (by positivity))
  have k16 := mul_le_mul_of_nonneg_left (H 20 15 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 108 * a ^ 2 * (a + 2) from mul_nonneg (by positivity) (by positivity))
  have k17 := mul_le_mul_of_nonneg_left (H 20 17 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 72 * a ^ 3 from by positivity)
  have k18 := mul_le_mul_of_nonneg_left (H 20 19 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 36 * a ^ 3 from by positivity)
  have k19 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 1 * a ^ 2 * (62 * a + 59) from mul_nonneg (by positivity) (by positivity))
  have k20 := mul_le_mul_of_nonneg_left (H 21 18 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 18 * a ^ 2 * (6 * a + 1) from mul_nonneg (by positivity) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- **At least seven correct guesses**, equal budgets: the upper bound. -/
theorem box_tail7_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 7 ≤ gridCorrect s g then 1 else 0) ≤ boxTail7 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => if 7 ≤ n then 1 else 0) _ fun _ H => cert_tail7 (Real.one_le_exp hε) H

/-- The upper bound `box_tail7_le` is attained. -/
theorem box_tail7_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => if 7 ≤ gridCorrect s g then 1 else 0) = boxTail7 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 2, 2].getD i 0)
    (by decide +kernel) (fun n => if 7 ≤ n then 1 else 0)
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxTail7]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

/-! ### The mean for equal budgets -/

/-- The mean of the mechanism of the regime 1, for three equal budgets with `a = e^ε`. -/
noncomputable def boxMean1 (a : ℝ) : ℝ := 8 * (49 * a ^ 2 + 77 * a + 2) / (69 * a ^ 2 + 174 * a + 13)

/-- The mean of the mechanism of the regime 2, for three equal budgets with `a = e^ε`. -/
noncomputable def boxMean2 (a : ℝ) : ℝ := 8 * (a ^ 2 + 66 * a + 61) / (a ^ 2 + 98 * a + 157)

/-- The mean of the mechanism of the regime 3, for three equal budgets with `a = e^ε`. -/
noncomputable def boxMean3 (a : ℝ) : ℝ := 8 * (11 * a ^ 2 + 93 * a + 24) / (13 * a ^ 2 + 166 * a + 77)

/-- The mean of the mechanism of the regime 4, for three equal budgets with `a = e^ε`. -/
noncomputable def boxMean4 (a : ℝ) : ℝ := 8 * (a ^ 2 + 46 * a + 81) / ((a + 3) * (a + 63))

/-- The mean of the mechanism of the regime 5, for three equal budgets with `a = e^ε`. -/
noncomputable def boxMean5 (a : ℝ) : ℝ := 8 * (a ^ 2 + 43 * a + 84) / (a ^ 2 + 62 * a + 193)

private lemma cert_mean1 {a : ℝ} (h1 : 1 ≤ a) (hs : 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479 ≤ 0)
    {t : ℕ → ℝ} (H : OrbFeas a t) : orbSum (fun n => (n : ℝ)) t ≤ boxMean1 a * orbSum (fun _ => 1) t := by
  have hL := h1
  have hR : a ≤ 39 / 10 := by
    by_contra hc
    have hc := (not_le.1 hc).le
    have hL := hc
    have h : 0 ≤ 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 480 := by
      have hu := sub_nonneg.2 hL
      have e : 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 480 = 20 * (a - (39 / 10)) ^ 3 + 103 * (a - (39 / 10)) ^ 2
          + (1124 / 5) * (a - (39 / 10)) ^ 1 + (1647 / 100) * (a - (39 / 10)) ^ 0 := by ring
      rw [e]
      positivity
    linarith
  have hs : 0 ≤ -20 * a ^ 3 + 131 * a ^ 2 - 334 * a + 479 := by linarith
  have ha0 : 0 < a := by linarith
  have e : boxMean1 a = (392 * a ^ 2 + 616 * a + 16) / (69 * a ^ 2 + 174 * a + 13) := by
    rw [boxMean1, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have q0 : 0 ≤ 127 * a ^ 2 + 134 * a - 5 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 127 * a ^ 2 + 134 * a - 5 = (244927 / 841) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 0)
        + (163720 / 841) * ((a - 1) ^ 1 * ((39 / 10) - a) ^ 1) + (25600 / 841) * ((a - 1) ^ 0 * ((39 / 10)
        - a) ^ 2) := by ring
    rw [e]
    positivity
  have q1 : 0 ≤ -19 * a ^ 3 - 105 * a ^ 2 + 771 * a - 135 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -19 * a ^ 3 - 105 * a ^ 2 + 771 * a - 135 = (147789 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (3096780 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (2997600 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (512000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q2 : 0 ≤ 185 * a ^ 2 + 94 * a - 23 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 185 * a ^ 2 + 94 * a - 23 = (315745 / 841) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 0)
        + (185760 / 841) * ((a - 1) ^ 1 * ((39 / 10) - a) ^ 1) + (25600 / 841) * ((a - 1) ^ 0 * ((39 / 10)
        - a) ^ 2) := by ring
    rw [e]
    positivity
  have q3 : 0 ≤ a - 1 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a - 1 = 1 * ((a - 1) ^ 1 * ((39 / 10) - a) ^ 0) := by ring
    rw [e]
    positivity
  have q4 : 0 ≤ -61 * a ^ 2 + 280 * a - 79 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -61 * a ^ 2 + 280 * a - 79 = (8519 / 841) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 0) + (73820 / 841) * ((a
        - 1) ^ 1 * ((39 / 10) - a) ^ 1) + (14000 / 841) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q5 : 0 ≤ 19 * a ^ 3 + 486 * a ^ 2 - 369 * a + 120 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 19 * a ^ 3 + 486 * a ^ 2 - 369 * a + 120 = (7200021 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (9162630 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (2682000 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (256000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q6 : 0 ≤ 14 * a ^ 3 + 69 * a ^ 2 + 522 * a - 93 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 14 * a ^ 3 + 69 * a ^ 2 + 522 * a - 93 = (3822756 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (6541110 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (3571800 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (512000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q7 : 0 ≤ -47 * a ^ 3 + 225 * a ^ 2 + 69 * a + 9 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -47 * a ^ 3 + 225 * a ^ 2 + 69 * a + 9 = (912357 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (3666840 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (1864200 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (256000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q8 : 0 ≤ 11 * a ^ 2 + 98 * a - 5 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 11 * a ^ 2 + 98 * a - 5 = (54451 / 841) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 0) + (55600 / 841) * ((a
        - 1) ^ 1 * ((39 / 10) - a) ^ 1) + (10400 / 841) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q9 : 0 ≤ -11 * a ^ 3 + 341 * a ^ 2 + 251 * a - 69 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -11 * a ^ 3 + 341 * a ^ 2 + 251 * a - 69 = (5444001 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (9346280 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (4146000 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (512000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q10 : 0 ≤ 61 * a ^ 2 - 106 * a + 133 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 61 * a ^ 2 - 106 * a + 133 = (64741 / 841) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 0) + (22240 / 841) * ((a
        - 1) ^ 1 * ((39 / 10) - a) ^ 1) + (8800 / 841) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q12 : 0 ≤ 87 * a ^ 3 - 11 * a ^ 2 + 50 * a + 2 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 87 * a ^ 3 - 11 * a ^ 2 + 50 * a + 2 = (5190443 / 24389) * ((a - 1) ^ 3 * ((39 / 10) - a) ^ 0)
        + (4162700 / 24389) * ((a - 1) ^ 2 * ((39 / 10) - a) ^ 1) + (1222100 / 24389) * ((a - 1) ^ 1 * ((39 / 10)
        - a) ^ 2) + (128000 / 24389) * ((a - 1) ^ 0 * ((39 / 10) - a) ^ 3) := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (49 * a ^ 2 + 77 * a + 2) from mul_nonneg (by positivity) (by positivity))
  have k1 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (323 * a ^ 2 + 442 * a + 3) from mul_nonneg (by positivity) (by positivity))
  have k2 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (127 * a ^ 2 + 134 * a - 5) from mul_nonneg (by positivity) q0)
  have k3 := mul_le_mul_of_nonneg_left (H 14 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-19 * a ^ 3 - 105 * a ^ 2 + 771 * a - 135) from mul_nonneg (by positivity) q1)
  have k4 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (185 * a ^ 2 + 94 * a - 23) from mul_nonneg (by positivity) q2)
  have k5 := mul_le_mul_of_nonneg_left (H 14 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 1 * (a - 1) * (-61 * a ^ 2 + 280 * a - 79) from mul_nonneg (mul_nonneg (by positivity) q3) q4)
  have k6 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (19 * a ^ 3 + 486 * a ^ 2 - 369 * a + 120) from mul_nonneg (by positivity) q5)
  have k7 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (14 * a ^ 3 + 69 * a ^ 2 + 522 * a - 93) from mul_nonneg (by positivity) q6)
  have k8 := mul_le_mul_of_nonneg_left (H 15 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (29 * a + 9) from mul_nonneg (mul_nonneg (by positivity) q3) (by positivity))
  have k9 := mul_le_mul_of_nonneg_left (H 17 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-47 * a ^ 3 + 225 * a ^ 2 + 69 * a + 9) from mul_nonneg (by positivity) q7)
  have k10 := mul_le_mul_of_nonneg_left (H 17 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a - 1) * (29 * a + 9) from mul_nonneg (mul_nonneg (by positivity) q3) (by positivity))
  have k11 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (127 * a ^ 2 + 134 * a - 5) from mul_nonneg (by positivity) q0)
  have k12 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (11 * a ^ 2 + 98 * a - 5) from mul_nonneg (mul_nonneg (by positivity) q3) q8)
  have k13 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (11 * a ^ 2 + 214 * a + 31) from mul_nonneg (by positivity) (by positivity))
  have k14 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-11 * a ^ 3 + 341 * a ^ 2 + 251 * a - 69) from mul_nonneg (by positivity) q9)
  have k15 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 32 * a ^ 1 * (a - 1) * (29 * a + 9) from mul_nonneg (mul_nonneg (by positivity) q3) (by positivity))
  have k16 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 96 * a ^ 1 * (a - 1) * (29 * a + 9) from mul_nonneg (mul_nonneg (by positivity) q3) (by positivity))
  have k17 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 1 * (a - 1) * (61 * a ^ 2 - 106 * a + 133) from mul_nonneg (mul_nonneg (by positivity) q3) q10)
  have k18 := mul_le_mul_of_nonneg_left (H 20 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-20 * a ^ 3 + 131 * a ^ 2 - 334 * a + 479) from mul_nonneg (by positivity) hs)
  have k19 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (87 * a ^ 3 - 11 * a ^ 2 + 50 * a + 2) from mul_nonneg (by positivity) q12)
  have k20 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 0 * (a - 1) * (10 * a ^ 3 + 15 * a ^ 2 + 26 * a + 1)
        from mul_nonneg (mul_nonneg (by positivity) q3) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- A mechanism with the mean `boxMean1`, for each `ε ≥ 0`. -/
theorem box_mean1_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean1 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => (n : ℝ))
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxMean1]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_mean2 {a : ℝ} (h1 : 0 ≤ 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479) (h5 : a ≤ 5)
    (hs : 0 ≤ 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929)
    {t : ℕ → ℝ} (H : OrbFeas a t) : orbSum (fun n => (n : ℝ)) t ≤ boxMean2 a * orbSum (fun _ => 1) t := by
  have hL : 19 / 5 ≤ a := by
    by_contra hc
    have hu := (sub_pos.2 (not_le.1 hc)).le
    have e : -20 * a ^ 3 + 131 * a ^ 2 - 334 * a + 479 = ((19 / 5) - a) * (20 * ((19 / 5) - a - (97 / 40)) ^ 2
        + (1395 / 16)) + 4 := by ring
    have e2 : 0 ≤ ((19 / 5) - a) * (20 * ((19 / 5) - a - (97 / 40)) ^ 2 + (1395 / 16)) := by positivity
    linarith
  have hR : a ≤ 9 / 2 := by
    by_contra hc
    have hL := (not_le.1 hc).le
    have hR := h5
    have h : 0 ≤ -2 * a ^ 3 + 145 * a ^ 2 - 816 * a + 928 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -2 * a ^ 3 + 145 * a ^ 2 - 816 * a + 928 = 1784 * ((a - (9 / 2)) ^ 3 * (5 - a) ^ 0) + 3416 * ((a
          - (9 / 2)) ^ 2 * (5 - a) ^ 1) + 1710 * ((a - (9 / 2)) ^ 1 * (5 - a) ^ 2) + 80 * ((a - (9 / 2)) ^ 0 * (5
          - a) ^ 3) := by ring
      rw [e]
      positivity
    linarith
  have ha0 : 0 < a := by linarith
  have e : boxMean2 a = (8 * a ^ 2 + 528 * a + 488) / (a ^ 2 + 98 * a + 157) := by
    rw [boxMean2, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have q1 : 0 ≤ -3 * a ^ 2 - 38 * a + 297 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -3 * a ^ 2 - 38 * a + 297 = (6525 / 49) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 0)
        + (17600 / 49) * ((a - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 1) + (10928 / 49) * ((a - (19 / 5)) ^ 0 * ((9 / 2)
        - a) ^ 2) := by ring
    rw [e]
    positivity
  have q3 : 0 ≤ -5 * a ^ 3 + 226 * a ^ 2 - 633 * a + 668 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -5 * a ^ 3 + 226 * a ^ 2 - 633 * a + 668 = (1940375 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (5053050 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (4362640 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (1251680 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q4 : 0 ≤ -17 * a ^ 3 + 178 * a ^ 2 - 133 * a + 740 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -17 * a ^ 3 + 178 * a ^ 2 - 133 * a + 740 = (2196875 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (6285250 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (5954640 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (1872096 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q5 : 0 ≤ 14 * a ^ 3 - 97 * a ^ 2 + 444 * a - 617 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 14 * a ^ 3 - 97 * a ^ 2 + 444 * a - 617 = (692500 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (1782450 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (1532480 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (437728 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q6 : 0 ≤ a - 1 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a - 1 = 5 * ((a - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 0) + 4 * ((a - (19 / 5)) ^ 0 * ((9 / 2)
        - a) ^ 1) := by ring
    rw [e]
    positivity
  have q7 : 0 ≤ -a ^ 2 + 30 * a + 227 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -a ^ 2 + 30 * a + 227 = (34175 / 49) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 0) + (66880 / 49) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 1) + (32656 / 49) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q8 : 0 ≤ -a ^ 3 + 80 * a ^ 2 - 57 * a + 490 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -a ^ 3 + 80 * a ^ 2 - 57 * a + 490 = (1762375 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (4865550 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (4476560 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (1373728 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q9 : 0 ≤ a ^ 3 - 18 * a ^ 2 + 181 * a - 420 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a ^ 3 - 18 * a ^ 2 + 181 * a - 420 = (121125 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (307550 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (249520 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (62752 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have q10 : 0 ≤ 3 * a ^ 3 + 103 * a ^ 2 - 39 * a + 61 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 3 * a ^ 3 + 103 * a ^ 2 - 39 * a + 61 = (2244625 / 343) * ((a - (19 / 5)) ^ 3 * ((9 / 2) - a) ^ 0)
        + (5984700 / 343) * ((a - (19 / 5)) ^ 2 * ((9 / 2) - a) ^ 1) + (5305840 / 343) * ((a
        - (19 / 5)) ^ 1 * ((9 / 2) - a) ^ 2) + (1564736 / 343) * ((a - (19 / 5)) ^ 0 * ((9 / 2) - a) ^ 3) := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 2 + 66 * a + 61) from mul_nonneg (by positivity) (by positivity))
  have k1 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (7 * a ^ 2 + 430 * a + 331) from mul_nonneg (by positivity) (by positivity))
  have k2 := mul_le_mul_of_nonneg_left (H 12 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479) from mul_nonneg (by positivity) h1)
  have k3 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (3 * a ^ 2 + 166 * a + 87) from mul_nonneg (by positivity) (by positivity))
  have k4 := mul_le_mul_of_nonneg_left (H 14 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 2 * (-3 * a ^ 2 - 38 * a + 297) from mul_nonneg (by positivity) q1)
  have k5 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 166 * a + 87) from mul_nonneg (by positivity) (by positivity))
  have k6 := mul_le_mul_of_nonneg_left (H 15 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929) from mul_nonneg (by positivity) hs)
  have k7 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-5 * a ^ 3 + 226 * a ^ 2 - 633 * a + 668) from mul_nonneg (by positivity) q3)
  have k8 := mul_le_mul_of_nonneg_left (H 17 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (-3 * a ^ 2 - 38 * a + 297) from mul_nonneg (by positivity) q1)
  have k9 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (-17 * a ^ 3 + 178 * a ^ 2 - 133 * a + 740) from mul_nonneg (by positivity) q4)
  have k10 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (5 * a ^ 2 + 234 * a + 17) from mul_nonneg (by positivity) (by positivity))
  have k11 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (14 * a ^ 3 - 97 * a ^ 2 + 444 * a - 617) from mul_nonneg (by positivity) q5)
  have k12 := mul_le_mul_of_nonneg_left (H 18 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (a + 35) from mul_nonneg (mul_nonneg (by positivity) q6) (by positivity))
  have k13 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a - 1) * (a + 35) from mul_nonneg (mul_nonneg (by positivity) q6) (by positivity))
  have k14 := mul_le_mul_of_nonneg_left (H 19 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (-a ^ 2 + 30 * a + 227) from mul_nonneg (by positivity) q7)
  have k15 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 1 * (-a ^ 3 + 80 * a ^ 2 - 57 * a + 490) from mul_nonneg (by positivity) q8)
  have k16 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 32 * a ^ 1 * (a - 1) * (a + 35) from mul_nonneg (mul_nonneg (by positivity) q6) (by positivity))
  have k17 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 96 * a ^ 1 * (a - 1) * (a + 35) from mul_nonneg (mul_nonneg (by positivity) q6) (by positivity))
  have k18 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 3 - 18 * a ^ 2 + 181 * a - 420) from mul_nonneg (by positivity) q9)
  have k19 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (3 * a ^ 3 + 103 * a ^ 2 - 39 * a + 61) from mul_nonneg (by positivity) q10)
  have k20 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (a - 1) * (29 * a ^ 2 + 22 * a + 61)
        from mul_nonneg (mul_nonneg (by positivity) q6) (by positivity))
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- A mechanism with the mean `boxMean2`, for each `ε ≥ 0`. -/
theorem box_mean2_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean2 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 2].getD i 0)
    (by decide +kernel) (fun n => (n : ℝ))
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxMean2]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

set_option maxHeartbeats 400000 in
private lemma cert_mean3 {a : ℝ} (h4 : 4 ≤ a) (h1 : 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929 ≤ 0)
    (hs : 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701 ≤ 0)
    {t : ℕ → ℝ} (H : OrbFeas a t) : orbSum (fun n => (n : ℝ)) t ≤ boxMean3 a * orbSum (fun _ => 1) t := by
  have hR : a ≤ 14 := by
    by_contra hc
    have hc := (not_le.1 hc).le
    have hL := hc
    have h : 0 ≤ 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1702 := by
      have hu := sub_nonneg.2 hL
      have e : 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1702 = 2 * (a - 14) ^ 3 + 31 * (a - 14) ^ 2 + 164 * (a - 14) ^ 1
          + 6 * (a - 14) ^ 0 := by ring
      rw [e]
      positivity
    linarith
  have hL : 22 / 5 ≤ a := by
    by_contra hc
    have hR := (not_le.1 hc).le
    have hL := h4
    have h : 0 ≤ 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 930 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 930 = (1473 / 4) * ((a - 4) ^ 3 * ((22 / 5) - a) ^ 0)
          + (13015 / 4) * ((a - 4) ^ 2 * ((22 / 5) - a) ^ 1) + (20425 / 4) * ((a - 4) ^ 1 * ((22 / 5) - a) ^ 2)
          + (8875 / 4) * ((a - 4) ^ 0 * ((22 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    linarith
  have h1 : 0 ≤ -2 * a ^ 3 + 145 * a ^ 2 - 816 * a + 929 := by linarith
  have hs : 0 ≤ -2 * a ^ 3 + 53 * a ^ 2 - 472 * a + 1701 := by linarith
  have ha0 : 0 < a := by linarith
  have e : boxMean3 a = (88 * a ^ 2 + 744 * a + 192) / (13 * a ^ 2 + 166 * a + 77) := by
    rw [boxMean3, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  rcases le_total (23 * a ^ 2 - 86 * a - 193) 0 with hq | hq
  · have hR : a ≤ 27 / 5 := by
      by_contra hc
      have hc := not_le.1 hc
      nlinarith
    have hq : 0 ≤ -23 * a ^ 2 + 86 * a + 193 := by linarith
    have q1 : 0 ≤ 2 * a ^ 4 - 145 * a ^ 3 + 891 * a ^ 2 - 351 * a + 115 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 2 * a ^ 4 - 145 * a ^ 3 + 891 * a ^ 2 - 351 * a + 115 = (1918432 / 625) * ((a
          - (22 / 5)) ^ 4 * ((27 / 5) - a) ^ 0) + (9019408 / 625) * ((a - (22 / 5)) ^ 3 * ((27 / 5) - a) ^ 1)
          + (14855082 / 625) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 2) + (10389293 / 625) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 3) + (2636437 / 625) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 4) := by ring
      rw [e]
      positivity
    have q2 : 0 ≤ a - 1 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : a - 1 = (22 / 5) * ((a - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 0) + (17 / 5) * ((a
          - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 1) := by ring
      rw [e]
      positivity
    have q3 : 0 ≤ 61 * a ^ 2 - 280 * a + 79 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 61 * a ^ 2 - 280 * a + 79 = (8644 / 25) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 0)
          + (7818 / 25) * ((a - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 1) + (699 / 25) * ((a - (22 / 5)) ^ 0 * ((27 / 5)
          - a) ^ 2) := by ring
      rw [e]
      positivity
    have q5 : 0 ≤ -19 * a ^ 3 + 172 * a ^ 2 - 40 * a + 15 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -19 * a ^ 3 + 172 * a ^ 2 - 40 * a + 15 = (227838 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5) - a) ^ 0)
          + (664079 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (627669 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (193803 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q6 : 0 ≤ 23 * a ^ 3 - 59 * a ^ 2 - 133 * a - 87 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 23 * a ^ 3 - 59 * a ^ 2 - 133 * a - 87 = (137004 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5) - a) ^ 0)
          + (255782 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (139752 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (18099 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q7 : 0 ≤ -122 * a ^ 3 + 775 * a ^ 2 - 100 * a + 215 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -122 * a ^ 3 + 775 * a ^ 2 - 100 * a + 215 = (382924 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5)
          - a) ^ 0) + (1449092 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (1599237 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (548319 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q8 : 0 ≤ 69 * a ^ 3 - 209 * a ^ 2 - 333 * a - 39 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 69 * a ^ 3 - 209 * a ^ 2 - 333 * a - 39 = (366672 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5) - a) ^ 0)
          + (669276 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (352136 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (40907 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q9 : 0 ≤ 38 * a ^ 3 - 197 * a ^ 2 + 818 * a - 147 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 38 * a ^ 3 - 197 * a ^ 2 + 818 * a - 147 = (563664 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5)
          - a) ^ 0) + (1439162 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (1239657 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (359409 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q10 : 0 ≤ -5 * a ^ 2 + 126 * a + 135 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -5 * a ^ 2 + 126 * a + 135 = (3348 / 5) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 0)
          + (6336 / 5) * ((a - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 1) + (2963 / 5) * ((a - (22 / 5)) ^ 0 * ((27 / 5)
          - a) ^ 2) := by ring
      rw [e]
      positivity
    have q11 : 0 ≤ 5 * a ^ 3 + 21 * a ^ 2 + 603 * a - 117 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 5 * a ^ 3 + 21 * a ^ 2 + 603 * a - 117 = (113472 / 25) * ((a - (22 / 5)) ^ 3 * ((27 / 5) - a) ^ 0)
          + (308736 / 25) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (279606 / 25) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (84217 / 25) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have q12 : 0 ≤ -2 * a ^ 3 + 253 * a ^ 2 - 576 * a + 581 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -2 * a ^ 3 + 253 * a ^ 2 - 576 * a + 581 = (566644 / 125) * ((a - (22 / 5)) ^ 3 * ((27 / 5)
          - a) ^ 0) + (1452252 / 125) * ((a - (22 / 5)) ^ 2 * ((27 / 5) - a) ^ 1) + (1232147 / 125) * ((a
          - (22 / 5)) ^ 1 * ((27 / 5) - a) ^ 2) + (346789 / 125) * ((a - (22 / 5)) ^ 0 * ((27 / 5) - a) ^ 3) := by ring
      rw [e]
      positivity
    have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (11 * a ^ 2 + 93 * a + 24) from mul_nonneg (by positivity) (by positivity))
    have k1 := mul_le_mul_of_nonneg_left (H 11 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (-2 * a ^ 3 + 145 * a ^ 2 - 816 * a + 929) from mul_nonneg (by positivity) h1)
    have k2 := mul_le_mul_of_nonneg_left (H 12 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (2 * a ^ 4 - 145 * a ^ 3 + 891 * a ^ 2 - 351 * a + 115) from mul_nonneg (by positivity) q1)
    have k3 := mul_le_mul_of_nonneg_left (H 12 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 16 * a ^ 1 * (a - 1) * (61 * a ^ 2 - 280 * a + 79) from mul_nonneg (mul_nonneg (by positivity) q2) q3)
    have k4 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (31 * a ^ 2 + 206 * a + 19) from mul_nonneg (by positivity) (by positivity))
    have k5 := mul_le_mul_of_nonneg_left (H 14 6 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 2 * (-23 * a ^ 2 + 86 * a + 193) from mul_nonneg (by positivity) hq)
    have k6 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (31 * a ^ 2 + 206 * a + 19) from mul_nonneg (by positivity) (by positivity))
    have k7 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 16 * a ^ 1 * (-19 * a ^ 3 + 172 * a ^ 2 - 40 * a + 15) from mul_nonneg (by positivity) q5)
    have k8 := mul_le_mul_of_nonneg_left (H 15 13 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (23 * a ^ 3 - 59 * a ^ 2 - 133 * a - 87) from mul_nonneg (by positivity) q6)
    have k9 := mul_le_mul_of_nonneg_left (H 17 13 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (-23 * a ^ 2 + 86 * a + 193) from mul_nonneg (by positivity) hq)
    have k10 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (-122 * a ^ 3 + 775 * a ^ 2 - 100 * a + 215) from mul_nonneg (by positivity) q7)
    have k11 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (69 * a ^ 3 - 209 * a ^ 2 - 333 * a - 39) from mul_nonneg (by positivity) q8)
    have k12 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (38 * a ^ 3 - 197 * a ^ 2 + 818 * a - 147) from mul_nonneg (by positivity) q9)
    have k13 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k14 := mul_le_mul_of_nonneg_left (H 19 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (-5 * a ^ 2 + 126 * a + 135) from mul_nonneg (by positivity) q10)
    have k15 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (5 * a ^ 3 + 21 * a ^ 2 + 603 * a - 117) from mul_nonneg (by positivity) q11)
    have k16 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 32 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k17 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 96 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k18 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (-2 * a ^ 3 + 253 * a ^ 2 - 576 * a + 581) from mul_nonneg (by positivity) q12)
    have k19 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 0 * (27 * a ^ 3 + 71 * a ^ 2 + 6 * a + 24) from mul_nonneg (by positivity) (by positivity))
    have k20 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 16 * a ^ 0 * (a - 1) * (a ^ 3 + 24 * a ^ 2 + 15 * a + 12)
          from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
        + k17 + k18 + k19 + k20
  · have hL : 53 / 10 ≤ a := by nlinarith
    have q0 : 0 ≤ 2 * a ^ 4 - 53 * a ^ 3 + 547 * a ^ 2 - 1123 * a + 115 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 2 * a ^ 4 - 53 * a ^ 3 + 547 * a ^ 2 - 1123 * a + 115 = (230050000 / 57289761) * ((a
          - (53 / 10)) ^ 4 * (14 - a) ^ 0) + (486853000 / 57289761) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 1)
          + (196550900 / 19096587) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 2) + (250429630 / 57289761) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 3) + (32159452 / 57289761) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 4) := by ring
      rw [e]
      positivity
    have q2 : 0 ≤ a - 1 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : a - 1 = (130 / 87) * ((a - (53 / 10)) ^ 1 * (14 - a) ^ 0) + (43 / 87) * ((a - (53 / 10)) ^ 0 * (14
          - a) ^ 1) := by ring
      rw [e]
      positivity
    have q3 : 0 ≤ -5 * a ^ 2 + 81 * a - 10 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -5 * a ^ 2 + 81 * a - 10 = (1600 / 841) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 0)
          + (26710 / 2523) * ((a - (53 / 10)) ^ 1 * (14 - a) ^ 1) + (9295 / 2523) * ((a - (53 / 10)) ^ 0 * (14
          - a) ^ 2) := by ring
      rw [e]
      positivity
    have q4 : 0 ≤ 49 * a ^ 2 + 246 * a - 39 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 49 * a ^ 2 + 246 * a - 39 = (1300900 / 7569) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 0)
          + (1194140 / 7569) * ((a - (53 / 10)) ^ 1 * (14 - a) ^ 1) + (264121 / 7569) * ((a - (53 / 10)) ^ 0 * (14
          - a) ^ 2) := by ring
      rw [e]
      positivity
    have q5 : 0 ≤ 5 * a ^ 3 - 37 * a ^ 2 + 337 * a - 49 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 5 * a ^ 3 - 37 * a ^ 2 + 337 * a - 49 = (11137000 / 658503) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 0)
          + (4638100 / 219501) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 1) + (2503990 / 219501) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 2) + (1442155 / 658503) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 3) := by ring
      rw [e]
      positivity
    have q6 : 0 ≤ -5 * a ^ 2 + 126 * a + 135 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -5 * a ^ 2 + 126 * a + 135 = (91900 / 7569) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 0)
          + (195980 / 7569) * ((a - (53 / 10)) ^ 1 * (14 - a) ^ 1) + (66235 / 7569) * ((a - (53 / 10)) ^ 0 * (14
          - a) ^ 2) := by ring
      rw [e]
      positivity
    have q7 : 0 ≤ -2 * a ^ 3 + 161 * a ^ 2 - 232 * a + 1353 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : -2 * a ^ 3 + 161 * a ^ 2 - 232 * a + 1353 = (24173000 / 658503) * ((a - (53 / 10)) ^ 3 * (14
          - a) ^ 0) + (1687000 / 24389) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 1) + (8135710 / 219501) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 2) + (4348136 / 658503) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 3) := by ring
      rw [e]
      positivity
    have q8 : 0 ≤ 5 * a ^ 3 - 18 * a ^ 2 + 105 * a - 348 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 5 * a ^ 3 - 18 * a ^ 2 + 105 * a - 348 = (11314000 / 658503) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 0)
          + (3945100 / 219501) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 1) + (1420360 / 219501) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 2) + (447265 / 658503) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 3) := by ring
      rw [e]
      positivity
    have q10 : 0 ≤ 2 * a ^ 4 - 26 * a ^ 3 + 618 * a ^ 2 - 1117 * a + 139 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 2 * a ^ 4 - 26 * a ^ 3 + 618 * a ^ 2 - 1117 * a + 139 = (370390000 / 19096587) * ((a
          - (53 / 10)) ^ 4 * (14 - a) ^ 0) + (818881000 / 19096587) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 1)
          + (236040800 / 6365529) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 2) + (252390940 / 19096587) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 3) + (30952714 / 19096587) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 4) := by ring
      rw [e]
      positivity
    have q11 : 0 ≤ 69 * a ^ 3 - 227 * a ^ 2 - 373 * a + 19 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 69 * a ^ 3 - 227 * a ^ 2 - 373 * a + 19 = (46547000 / 219501) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 0)
          + (4610700 / 24389) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 1) + (3580310 / 73167) * ((a
          - (53 / 10)) ^ 1 * (14 - a) ^ 2) + (646061 / 219501) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 3) := by ring
      rw [e]
      positivity
    have q12 : 0 ≤ 15 * a ^ 3 - 169 * a ^ 2 + 745 * a - 79 := by
      have hu := sub_nonneg.2 hL
      have hw := sub_nonneg.2 hR
      have e : 15 * a ^ 3 - 169 * a ^ 2 + 745 * a - 79 = (681000 / 24389) * ((a - (53 / 10)) ^ 3 * (14 - a) ^ 0)
          + (485700 / 24389) * ((a - (53 / 10)) ^ 2 * (14 - a) ^ 1) + (662210 / 73167) * ((a - (53 / 10)) ^ 1 * (14
          - a) ^ 2) + (150605 / 73167) * ((a - (53 / 10)) ^ 0 * (14 - a) ^ 3) := by ring
      rw [e]
      positivity
    have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (11 * a ^ 2 + 93 * a + 24) from mul_nonneg (by positivity) (by positivity))
    have k1 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (2 * a ^ 4 - 53 * a ^ 3 + 547 * a ^ 2 - 1123 * a + 115) from mul_nonneg (by positivity) q0)
    have k2 := mul_le_mul_of_nonneg_left (H 10 1 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (-2 * a ^ 3 + 53 * a ^ 2 - 472 * a + 1701) from mul_nonneg (by positivity) hs)
    have k3 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (31 * a ^ 2 + 206 * a + 19) from mul_nonneg (by positivity) (by positivity))
    have k4 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (31 * a ^ 2 + 206 * a + 19) from mul_nonneg (by positivity) (by positivity))
    have k5 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (a - 1) * (-5 * a ^ 2 + 81 * a - 10) from mul_nonneg (mul_nonneg (by positivity) q2) q3)
    have k6 := mul_le_mul_of_nonneg_left (H 15 13 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k7 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (31 * a ^ 2 + 206 * a + 19) from mul_nonneg (by positivity) (by positivity))
    have k8 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (49 * a ^ 2 + 246 * a - 39) from mul_nonneg (by positivity) q4)
    have k9 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (5 * a ^ 3 - 37 * a ^ 2 + 337 * a - 49) from mul_nonneg (by positivity) q5)
    have k10 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k11 := mul_le_mul_of_nonneg_left (H 19 11 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 2 * (-5 * a ^ 2 + 126 * a + 135) from mul_nonneg (by positivity) q6)
    have k12 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (49 * a ^ 2 + 246 * a - 39) from mul_nonneg (by positivity) q4)
    have k13 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 32 * a ^ 1 * (a - 1) * (9 * a + 29) from mul_nonneg (mul_nonneg (by positivity) q2) (by positivity))
    have k14 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (-2 * a ^ 3 + 161 * a ^ 2 - 232 * a + 1353) from mul_nonneg (by positivity) q7)
    have k15 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (5 * a ^ 3 - 18 * a ^ 2 + 105 * a - 348) from mul_nonneg (by positivity) q8)
    have k16 := mul_le_mul_of_nonneg_left (H 20 14 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 24 * a ^ 1 * (23 * a ^ 2 - 86 * a - 193) from mul_nonneg (by positivity) hq)
    have k17 := mul_le_mul_of_nonneg_left (H 20 17 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 1 * (23 * a ^ 2 - 86 * a - 193) from mul_nonneg (by positivity) hq)
    have k18 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 0 * (2 * a ^ 4 - 26 * a ^ 3 + 618 * a ^ 2 - 1117 * a + 139) from mul_nonneg (by positivity) q10)
    have k19 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 8 * a ^ 0 * (69 * a ^ 3 - 227 * a ^ 2 - 373 * a + 19) from mul_nonneg (by positivity) q11)
    have k20 := mul_le_mul_of_nonneg_left (H 21 18 (by norm_num) (by norm_num) (by decide))
      (show 0 ≤ 16 * a ^ 0 * (15 * a ^ 3 - 169 * a ^ 2 + 745 * a - 79) from mul_nonneg (by positivity) q12)
    refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
    linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
        + k17 + k18 + k19 + k20

/-- A mechanism with the mean `boxMean3`, for each `ε ≥ 0`. -/
theorem box_mean3_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean3 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 2, 2, 2].getD i 0)
    (by decide +kernel) (fun n => (n : ℝ))
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxMean3]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_mean4 {a : ℝ} (h1 : 0 ≤ 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701) (hs : a ^ 2 - 14 * a - 243 ≤ 0)
    {t : ℕ → ℝ} (H : OrbFeas a t) : orbSum (fun n => (n : ℝ)) t ≤ boxMean4 a * orbSum (fun _ => 1) t := by
  have hL : 139 / 10 ≤ a := by
    by_contra hc
    have hu := (sub_pos.2 (not_le.1 hc)).le
    have e : -2 * a ^ 3 + 53 * a ^ 2 - 472 * a + 1701 = ((139 / 10) - a) * (2 * ((139 / 10) - a - (38 / 5)) ^ 2
        + (2117 / 50)) + (2273 / 250) := by ring
    have e2 : 0 ≤ ((139 / 10) - a) * (2 * ((139 / 10) - a - (38 / 5)) ^ 2 + (2117 / 50)) := by positivity
    linarith
  have hR : a ≤ 241 / 10 := by
    by_contra hc
    have hc := (not_le.1 hc).le
    have hL := hc
    have h : 0 ≤ a ^ 2 - 14 * a - 243001/1000 := by
      have hu := sub_nonneg.2 hL
      have e : a ^ 2 - 14 * a - 243001/1000 = 1 * (a - (241 / 10)) ^ 2 + (171 / 5) * (a - (241 / 10)) ^ 1
          + (409 / 1000) * (a - (241 / 10)) ^ 0 := by ring
      rw [e]
      positivity
    linarith
  have hs : 0 ≤ -a ^ 2 + 14 * a + 243 := by linarith
  have ha0 : 0 < a := by linarith
  have e : boxMean4 a = (8 * a ^ 2 + 368 * a + 648) / (a ^ 2 + 66 * a + 189) := by
    rw [boxMean4, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have q0 : 0 ≤ a - 1 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a - 1 = (77 / 34) * ((a - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 0) + (43 / 34) * ((a
        - (139 / 10)) ^ 0 * ((241 / 10) - a) ^ 1) := by ring
    rw [e]
    positivity
  have q3 : 0 ≤ a ^ 2 - 8 * a - 81 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a ^ 2 - 8 * a - 81 = (30701 / 10404) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 0)
        + (10199 / 5202) * ((a - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 1) + (101 / 10404) * ((a
        - (139 / 10)) ^ 0 * ((241 / 10) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q4 : 0 ≤ a ^ 3 - 2 * a ^ 2 + 69 * a - 324 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : a ^ 3 - 2 * a ^ 2 + 69 * a - 324 = (14174801 / 1061208) * ((a - (139 / 10)) ^ 3 * ((241 / 10)
        - a) ^ 0) + (2781233 / 117912) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 1) + (4950601 / 353736) * ((a
        - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 2) + (2934299 / 1061208) * ((a - (139 / 10)) ^ 0 * ((241 / 10)
        - a) ^ 3) := by ring
    rw [e]
    positivity
  have q5 : 0 ≤ -a ^ 3 + 31 * a ^ 2 - 179 * a + 405 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : -a ^ 3 + 31 * a ^ 2 - 179 * a + 405 = (98689 / 1061208) * ((a - (139 / 10)) ^ 3 * ((241 / 10)
        - a) ^ 0) + (1551271 / 353736) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 1) + (1571569 / 353736) * ((a
        - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 2) + (1220791 / 1061208) * ((a - (139 / 10)) ^ 0 * ((241 / 10)
        - a) ^ 3) := by ring
    rw [e]
    positivity
  have q6 : 0 ≤ 3 * a ^ 2 + 38 * a - 297 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 3 * a ^ 2 + 38 * a - 297 = (236123 / 10404) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 0)
        + (142997 / 5202) * ((a - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 1) + (81083 / 10404) * ((a
        - (139 / 10)) ^ 0 * ((241 / 10) - a) ^ 2) := by ring
    rw [e]
    positivity
  have q7 : 0 ≤ 5 * a ^ 3 + 45 * a ^ 2 + 1171 * a - 837 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 5 * a ^ 3 + 45 * a ^ 2 + 1171 * a - 837 = (41169385 / 353736) * ((a - (139 / 10)) ^ 3 * ((241 / 10)
        - a) ^ 0) + (82530845 / 353736) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 1) + (55650955 / 353736) * ((a
        - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 2) + (4173605 / 117912) * ((a - (139 / 10)) ^ 0 * ((241 / 10)
        - a) ^ 3) := by ring
    rw [e]
    positivity
  have q8 : 0 ≤ 9 * a ^ 3 + 117 * a ^ 2 - 773 * a + 135 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 9 * a ^ 3 + 117 * a ^ 2 - 773 * a + 135 = (175438159 / 1061208) * ((a - (139 / 10)) ^ 3 * ((241 / 10)
        - a) ^ 0) + (11730449 / 39304) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 1) + (62333759 / 353736) * ((a
        - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 2) + (36166441 / 1061208) * ((a - (139 / 10)) ^ 0 * ((241 / 10)
        - a) ^ 3) := by ring
    rw [e]
    positivity
  have q9 : 0 ≤ 3 * a ^ 3 - 27 * a ^ 2 - 199 * a + 351 := by
    have hu := sub_nonneg.2 hL
    have hw := sub_nonneg.2 hR
    have e : 3 * a ^ 3 - 27 * a ^ 2 - 199 * a + 351 = (21865793 / 1061208) * ((a - (139 / 10)) ^ 3 * ((241 / 10)
        - a) ^ 0) + (3064789 / 117912) * ((a - (139 / 10)) ^ 2 * ((241 / 10) - a) ^ 1) + (3108673 / 353736) * ((a
        - (139 / 10)) ^ 1 * ((241 / 10) - a) ^ 2) + (425087 / 1061208) * ((a - (139 / 10)) ^ 0 * ((241 / 10)
        - a) ^ 3) := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 2 + 46 * a + 81) from mul_nonneg (by positivity) (by positivity))
  have k1 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (7 * a ^ 2 + 302 * a + 459) from mul_nonneg (by positivity) (by positivity))
  have k2 := mul_le_mul_of_nonneg_left (H 5 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 118 * a + 135) from mul_nonneg (by positivity) (by positivity))
  have k3 := mul_le_mul_of_nonneg_left (H 5 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (a + 27) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k4 := mul_le_mul_of_nonneg_left (H 5 14 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701) from mul_nonneg (by positivity) h1)
  have k5 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (3 * a ^ 2 + 118 * a + 135) from mul_nonneg (by positivity) (by positivity))
  have k6 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 2 * (-a ^ 2 + 14 * a + 243) from mul_nonneg (by positivity) hs)
  have k7 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 118 * a + 135) from mul_nonneg (by positivity) (by positivity))
  have k8 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (5 * a ^ 2 + 170 * a + 81) from mul_nonneg (by positivity) (by positivity))
  have k9 := mul_le_mul_of_nonneg_left (H 18 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (a ^ 2 - 8 * a - 81) from mul_nonneg (mul_nonneg (by positivity) q0) q3)
  have k10 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a - 1) * (a + 27) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k11 := mul_le_mul_of_nonneg_left (H 19 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 2 * (-a ^ 2 + 14 * a + 243) from mul_nonneg (by positivity) hs)
  have k12 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (5 * a ^ 2 + 170 * a + 81) from mul_nonneg (by positivity) (by positivity))
  have k13 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 32 * a ^ 1 * (a - 1) * (a + 27) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k14 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 96 * a ^ 1 * (a - 1) * (a + 27) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k15 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 3 - 2 * a ^ 2 + 69 * a - 324) from mul_nonneg (by positivity) q4)
  have k16 := mul_le_mul_of_nonneg_left (H 20 14 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 1 * (-a ^ 3 + 31 * a ^ 2 - 179 * a + 405) from mul_nonneg (by positivity) q5)
  have k17 := mul_le_mul_of_nonneg_left (H 20 17 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (3 * a ^ 2 + 38 * a - 297) from mul_nonneg (by positivity) q6)
  have k18 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (5 * a ^ 3 + 45 * a ^ 2 + 1171 * a - 837) from mul_nonneg (by positivity) q7)
  have k19 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (9 * a ^ 3 + 117 * a ^ 2 - 773 * a + 135) from mul_nonneg (by positivity) q8)
  have k20 := mul_le_mul_of_nonneg_left (H 21 18 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 16 * a ^ 0 * (3 * a ^ 3 - 27 * a ^ 2 - 199 * a + 351) from mul_nonneg (by positivity) q9)
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- A mechanism with the mean `boxMean4`, for each `ε ≥ 0`. -/
theorem box_mean4_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean4 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 2].getD i 0)
    (by decide +kernel) (fun n => (n : ℝ))
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxMean4]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

private lemma cert_mean5 {a : ℝ} (h1 : 1 ≤ a) (hs : 0 ≤ a ^ 2 - 14 * a - 243)
    {t : ℕ → ℝ} (H : OrbFeas a t) : orbSum (fun n => (n : ℝ)) t ≤ boxMean5 a * orbSum (fun _ => 1) t := by
  have hL : 24 ≤ a := by nlinarith
  have ha0 : 0 < a := by linarith
  have e : boxMean5 a = (8 * a ^ 2 + 344 * a + 672) / (a ^ 2 + 62 * a + 193) := by
    rw [boxMean5, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity), sum_orb_expand, sum_orb_expand]
  norm_num
  have q0 : 0 ≤ a - 1 := by
    have hu := sub_nonneg.2 hL
    have e : a - 1 = 1 * (a - 24) ^ 1 + 23 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have q1 : 0 ≤ 3 * a ^ 2 + 34 * a - 293 := by
    have hu := sub_nonneg.2 hL
    have e : 3 * a ^ 2 + 34 * a - 293 = 3 * (a - 24) ^ 2 + 178 * (a - 24) ^ 1 + 2251 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have q3 : 0 ≤ 9 * a ^ 3 + 105 * a ^ 2 - 769 * a + 143 := by
    have hu := sub_nonneg.2 hL
    have e : 9 * a ^ 3 + 105 * a ^ 2 - 769 * a + 143 = 9 * (a - 24) ^ 3 + 753 * (a - 24) ^ 2 + 19823 * (a - 24) ^ 1
        + 166583 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have q4 : 0 ≤ 3 * a ^ 3 - 12 * a ^ 2 + 181 * a + 340 := by
    have hu := sub_nonneg.2 hL
    have e : 3 * a ^ 3 - 12 * a ^ 2 + 181 * a + 340 = 3 * (a - 24) ^ 3 + 204 * (a - 24) ^ 2 + 4789 * (a - 24) ^ 1
        + 39244 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have q5 : 0 ≤ 3 * a ^ 2 - 23 * a - 254 := by
    have hu := sub_nonneg.2 hL
    have e : 3 * a ^ 2 - 23 * a - 254 = 3 * (a - 24) ^ 2 + 121 * (a - 24) ^ 1 + 922 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have q6 : 0 ≤ a ^ 3 - 38 * a ^ 2 + 569 * a - 1300 := by
    have hu := sub_nonneg.2 hL
    have e : a ^ 3 - 38 * a ^ 2 + 569 * a - 1300 = 1 * (a - 24) ^ 3 + 34 * (a - 24) ^ 2 + 473 * (a - 24) ^ 1
        + 4292 * (a - 24) ^ 0 := by ring
    rw [e]
    positivity
  have k0 := mul_le_mul_of_nonneg_left (H 5 0 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 2 + 43 * a + 84) from mul_nonneg (by positivity) (by positivity))
  have k1 := mul_le_mul_of_nonneg_left (H 5 1 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (7 * a ^ 2 + 282 * a + 479) from mul_nonneg (by positivity) (by positivity))
  have k2 := mul_le_mul_of_nonneg_left (H 12 8 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (3 * a ^ 2 + 110 * a + 143) from mul_nonneg (by positivity) (by positivity))
  have k3 := mul_le_mul_of_nonneg_left (H 15 2 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 110 * a + 143) from mul_nonneg (by positivity) (by positivity))
  have k4 := mul_le_mul_of_nonneg_left (H 15 9 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a + 31) * (5 * a + 3)
        from mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
  have k5 := mul_le_mul_of_nonneg_left (H 15 13 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a - 1) * (a + 25) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k6 := mul_le_mul_of_nonneg_left (H 15 17 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (3 * a ^ 2 + 34 * a - 293) from mul_nonneg (by positivity) q1)
  have k7 := mul_le_mul_of_nonneg_left (H 18 3 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 110 * a + 143) from mul_nonneg (by positivity) (by positivity))
  have k8 := mul_le_mul_of_nonneg_left (H 18 6 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a + 31) * (5 * a + 3)
        from mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
  have k9 := mul_le_mul_of_nonneg_left (H 18 16 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a - 1) * (a + 25) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k10 := mul_le_mul_of_nonneg_left (H 18 19 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 1 * (a ^ 2 - 14 * a - 243) from mul_nonneg (by positivity) hs)
  have k11 := mul_le_mul_of_nonneg_left (H 20 4 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (a + 31) * (5 * a + 3)
        from mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
  have k12 := mul_le_mul_of_nonneg_left (H 20 7 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 32 * a ^ 1 * (a - 1) * (a + 25) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k13 := mul_le_mul_of_nonneg_left (H 20 10 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 96 * a ^ 1 * (a - 1) * (a + 25) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k14 := mul_le_mul_of_nonneg_left (H 20 11 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 96 * a ^ 1 * (a - 1) * (a + 25) from mul_nonneg (mul_nonneg (by positivity) q0) (by positivity))
  have k15 := mul_le_mul_of_nonneg_left (H 20 14 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 24 * a ^ 1 * (3 * a ^ 2 + 34 * a - 293) from mul_nonneg (by positivity) q1)
  have k16 := mul_le_mul_of_nonneg_left (H 21 5 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (3 * a ^ 3 + 80 * a ^ 2 + 250 * a + 563) from mul_nonneg (by positivity) (by positivity))
  have k17 := mul_le_mul_of_nonneg_left (H 21 12 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (9 * a ^ 3 + 105 * a ^ 2 - 769 * a + 143) from mul_nonneg (by positivity) q3)
  have k18 := mul_le_mul_of_nonneg_left (H 21 15 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (3 * a ^ 3 - 12 * a ^ 2 + 181 * a + 340) from mul_nonneg (by positivity) q4)
  have k19 := mul_le_mul_of_nonneg_left (H 21 18 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (a - 1) * (3 * a ^ 2 - 23 * a - 254) from mul_nonneg (mul_nonneg (by positivity) q0) q5)
  have k20 := mul_le_mul_of_nonneg_left (H 21 20 (by norm_num) (by norm_num) (by decide))
    (show 0 ≤ 8 * a ^ 0 * (a ^ 3 - 38 * a ^ 2 + 569 * a - 1300) from mul_nonneg (by positivity) q6)
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linear_combination k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9 + k10 + k11 + k12 + k13 + k14 + k15 + k16
      + k17 + k18 + k19 + k20

/-- A mechanism with the mean `boxMean5`, for each `ε ≥ 0`. -/
theorem box_mean5_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean5 (Real.exp ε) := by
  obtain ⟨M, hM, hP, hH, hA, h⟩ := box_equal_attained hε
    (fun i => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2].getD i 0)
    (by decide +kernel) (fun n => (n : ℝ))
  refine ⟨M, hM, hP, hH, hA, h.trans ?_⟩
  have ha0 := Real.exp_pos ε
  rw [sum_orb_expand, sum_orb_expand, boxMean5]
  generalize Real.exp ε = a at *
  norm_num
  field_simp
  ring

/-- **The largest mean of the number of correct guesses**, for three equal budgets with `a = e^ε`: the largest of the five
rational functions. `boxMean_eq_one` and the four theorems after it say which one it is. -/
noncomputable def boxMean (a : ℝ) : ℝ :=
  max (boxMean1 a) (max (boxMean2 a) (max (boxMean3 a) (max (boxMean4 a) (boxMean5 a))))

section MeanUpper

variable {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}

/-- **The mean, regime 1** (`1 ≤ a ≤ 3.8193…`). -/
theorem box_mean1_le (hε : 0 ≤ ε) (hs : 20 * Real.exp ε ^ 3 - 131 * Real.exp ε ^ 2 + 334 * Real.exp ε - 479 ≤ 0)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean1 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => (n : ℝ)) _ fun _ H => cert_mean1 (Real.one_le_exp hε) hs H

/-- **The mean, regime 2** (`3.8193… ≤ a ≤ 4.4697…`). -/
theorem box_mean2_le (h1 : 0 ≤ 20 * Real.exp ε ^ 3 - 131 * Real.exp ε ^ 2 + 334 * Real.exp ε - 479)
    (h5 : Real.exp ε ≤ 5) (hs : 0 ≤ 2 * Real.exp ε ^ 3 - 145 * Real.exp ε ^ 2 + 816 * Real.exp ε - 929)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean2 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => (n : ℝ)) _ fun _ H => cert_mean2 h1 h5 hs H

/-- **The mean, regime 3** (`4.4697… ≤ a ≤ 13.9569…`). -/
theorem box_mean3_le (h4 : 4 ≤ Real.exp ε)
    (h1 : 2 * Real.exp ε ^ 3 - 145 * Real.exp ε ^ 2 + 816 * Real.exp ε - 929 ≤ 0)
    (hs : 2 * Real.exp ε ^ 3 - 53 * Real.exp ε ^ 2 + 472 * Real.exp ε - 1701 ≤ 0)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean3 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => (n : ℝ)) _ fun _ H => cert_mean3 h4 h1 hs H

/-- **The mean, regime 4** (`13.9569… ≤ a ≤ 7 + 2 √73`). -/
theorem box_mean4_le (h1 : 0 ≤ 2 * Real.exp ε ^ 3 - 53 * Real.exp ε ^ 2 + 472 * Real.exp ε - 1701)
    (hs : Real.exp ε ^ 2 - 14 * Real.exp ε - 243 ≤ 0)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean4 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => (n : ℝ)) _ fun _ H => cert_mean4 h1 hs H

/-- **The mean, regime 5** (`a ≥ 7 + 2 √73 = 24.088…`). -/
theorem box_mean5_le (hε : 0 ≤ ε) (hs : 0 ≤ Real.exp ε ^ 2 - 14 * Real.exp ε - 243)
    (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean5 (Real.exp ε) :=
  box_equal_le M hP hH hA G hG (fun n => (n : ℝ)) _ fun _ H => cert_mean5 (Real.one_le_exp hε) hs H

/-- The five regimes cover all budgets. -/
private lemma mean_regimes {a : ℝ} (ha : 1 ≤ a) : 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479 ≤ 0 ∨
    (0 ≤ 20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479 ∧ a ≤ 5 ∧ 0 ≤ 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929) ∨
    (4 ≤ a ∧ 2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929 ≤ 0 ∧ 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701 ≤ 0) ∨
    (0 ≤ 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701 ∧ a ^ 2 - 14 * a - 243 ≤ 0) ∨ 0 ≤ a ^ 2 - 14 * a - 243 := by
  rcases le_total (20 * a ^ 3 - 131 * a ^ 2 + 334 * a - 479) 0 with h1 | h1
  · exact Or.inl h1
  refine Or.inr ?_
  rcases le_total (2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701) 0 with h3 | h3
  · have h14 : a ≤ 14 := by
      by_contra hc
      have hu := (sub_pos.2 (not_le.1 hc)).le
      have e : 2 * a ^ 3 - 53 * a ^ 2 + 472 * a - 1701 =
        2 * (a - 14) ^ 3 + 31 * (a - 14) ^ 2 + 164 * (a - 14) + 7 := by ring
      have e2 : 0 ≤ 2 * (a - 14) ^ 3 + 31 * (a - 14) ^ 2 + 164 * (a - 14) := by positivity
      linarith
    rcases le_total (2 * a ^ 3 - 145 * a ^ 2 + 816 * a - 929) 0 with h2 | h2
    · by_cases h4 : 4 ≤ a
      · exact Or.inr (Or.inl ⟨h4, h2, h3⟩)
      · -- for `3 ≤ a ≤ 4` the second polynomial is positive, and for `a ≤ 3` the first one is negative
        exfalso
        have h4 := (not_le.1 h4).le
        by_cases h3' : 3 ≤ a
        · nlinarith [mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 h4), mul_nonneg (mul_nonneg (sub_nonneg.2 h3')
            (sub_nonneg.2 h4)) (sub_nonneg.2 h3')]
        · nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 (not_le.1 h3').le), mul_nonneg (mul_nonneg
            (sub_nonneg.2 ha) (sub_nonneg.2 (not_le.1 h3').le)) (sub_nonneg.2 ha)]
    · refine Or.inl ⟨h1, ?_, h2⟩
      by_contra h5
      have h5 := (not_le.1 h5).le
      nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h14), mul_nonneg (mul_nonneg (sub_nonneg.2 h5)
        (sub_nonneg.2 h14)) (sub_nonneg.2 h5)]
  · rcases le_total (a ^ 2 - 14 * a - 243) 0 with h4 | h4
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h4⟩))
    · exact Or.inr (Or.inr (Or.inr h4))

/-- **The mean, equal budgets: the upper bound** for each `ε ≥ 0`. -/
theorem box_mean_le (hε : 0 ≤ ε) (M : BoxSecret → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hP : PatientDP ε M) (hH : HospitalDP ε M) (hA : AnnotatorDP ε M)
    (G : Ω → BoxSecret) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ boxMean (Real.exp ε) := by
  rcases mean_regimes (Real.one_le_exp hε) with h | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h'⟩ | h
  · exact (box_mean1_le hε h M hP hH hA G hG).trans (by simp [boxMean])
  · exact (box_mean2_le h h' h'' M hP hH hA G hG).trans (by simp [boxMean])
  · exact (box_mean3_le h h' h'' M hP hH hA G hG).trans (by simp [boxMean])
  · exact (box_mean4_le h h' M hP hH hA G hG).trans (by simp [boxMean])
  · exact (box_mean5_le hε h M hP hH hA G hG).trans (by simp [boxMean])

end MeanUpper

/-- **The bound for the mean is attained** for each `ε ≥ 0`. -/
theorem box_mean_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) ∧
      PatientDP ε M ∧ HospitalDP ε M ∧ AnnotatorDP ε M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = boxMean (Real.exp ε) := by
  unfold boxMean
  rcases max_choice (boxMean1 (Real.exp ε)) (max (boxMean2 (Real.exp ε)) (max (boxMean3 (Real.exp ε))
    (max (boxMean4 (Real.exp ε)) (boxMean5 (Real.exp ε))))) with h | h <;> rw [h]
  · exact box_mean1_attained hε
  rcases max_choice (boxMean2 (Real.exp ε)) (max (boxMean3 (Real.exp ε))
    (max (boxMean4 (Real.exp ε)) (boxMean5 (Real.exp ε)))) with h | h <;> rw [h]
  · exact box_mean2_attained hε
  rcases max_choice (boxMean3 (Real.exp ε)) (max (boxMean4 (Real.exp ε)) (boxMean5 (Real.exp ε))) with h | h <;> rw [h]
  · exact box_mean3_attained hε
  rcases max_choice (boxMean4 (Real.exp ε)) (boxMean5 (Real.exp ε)) with h | h <;> rw [h]
  · exact box_mean4_attained hε
  · exact box_mean5_attained hε

/-- An upper bound for all mechanisms is an upper bound for `boxMean`. -/
private lemma boxMean_le_of {ε m : ℝ} (hε : 0 ≤ ε)
    (h : ∀ M : BoxSecret → Measure BoxSecret, (∀ s, IsProbabilityMeasure (M s)) → PatientDP ε M → HospitalDP ε M →
      AnnotatorDP ε M → auditMean M id (fun s g => (gridCorrect s g : ℝ)) ≤ m) : boxMean (Real.exp ε) ≤ m := by
  obtain ⟨M, hM, hP, hH, hA, e⟩ := box_mean_attained hε
  exact e ▸ h M hM hP hH hA

private lemma measurable_guess (g : BoxSecret) : MeasurableSet ((id : BoxSecret → BoxSecret) ⁻¹' {g}) :=
  (Set.toFinite _).measurableSet

/-- The value of the exact mean in the regime `1 ≤ a ≤ 3.8193…`. -/
theorem boxMean_eq_one {ε : ℝ} (hε : 0 ≤ ε)
    (hs : 20 * Real.exp ε ^ 3 - 131 * Real.exp ε ^ 2 + 334 * Real.exp ε - 479 ≤ 0) :
    boxMean (Real.exp ε) = boxMean1 (Real.exp ε) :=
  le_antisymm (boxMean_le_of hε fun M _ hP hH hA => box_mean1_le hε hs M hP hH hA id measurable_guess) (by simp [boxMean])

/-- The value of the exact mean in the regime `3.8193… ≤ a ≤ 4.4697…`. -/
theorem boxMean_eq_two {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : 0 ≤ 20 * Real.exp ε ^ 3 - 131 * Real.exp ε ^ 2 + 334 * Real.exp ε - 479)
    (h5 : Real.exp ε ≤ 5) (hs : 0 ≤ 2 * Real.exp ε ^ 3 - 145 * Real.exp ε ^ 2 + 816 * Real.exp ε - 929) :
    boxMean (Real.exp ε) = boxMean2 (Real.exp ε) :=
  le_antisymm (boxMean_le_of hε fun M _ hP hH hA => box_mean2_le h1 h5 hs M hP hH hA id measurable_guess)
    (by simp [boxMean])

/-- The value of the exact mean in the regime `4.4697… ≤ a ≤ 13.9569…`. -/
theorem boxMean_eq_three {ε : ℝ} (h4 : 4 ≤ Real.exp ε)
    (h1 : 2 * Real.exp ε ^ 3 - 145 * Real.exp ε ^ 2 + 816 * Real.exp ε - 929 ≤ 0)
    (hs : 2 * Real.exp ε ^ 3 - 53 * Real.exp ε ^ 2 + 472 * Real.exp ε - 1701 ≤ 0) :
    boxMean (Real.exp ε) = boxMean3 (Real.exp ε) :=
  le_antisymm (boxMean_le_of (Real.one_le_exp_iff.1 (by linarith)) fun M _ hP hH hA =>
    box_mean3_le h4 h1 hs M hP hH hA id measurable_guess) (by simp [boxMean])

/-- The value of the exact mean in the regime `13.9569… ≤ a ≤ 7 + 2 √73`. -/
theorem boxMean_eq_four {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : 0 ≤ 2 * Real.exp ε ^ 3 - 53 * Real.exp ε ^ 2 + 472 * Real.exp ε - 1701)
    (hs : Real.exp ε ^ 2 - 14 * Real.exp ε - 243 ≤ 0) : boxMean (Real.exp ε) = boxMean4 (Real.exp ε) :=
  le_antisymm (boxMean_le_of hε fun M _ hP hH hA => box_mean4_le h1 hs M hP hH hA id measurable_guess)
    (by simp [boxMean])

/-- The value of the exact mean in the regime `a ≥ 7 + 2 √73`. -/
theorem boxMean_eq_five {ε : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ Real.exp ε ^ 2 - 14 * Real.exp ε - 243) :
    boxMean (Real.exp ε) = boxMean5 (Real.exp ε) :=
  le_antisymm (boxMean_le_of hε fun M _ hP hH hA => box_mean5_le hε hs M hP hH hA id measurable_guess)
    (by simp [boxMean])

/-! ### The extreme tails at equal budgets, and the values at `a = 3` -/

theorem boxAll_equal {a : ℝ} (ha : 0 < a) : boxAll a a a = a ^ 2 / (a ^ 2 + 62 * a + 193) := by
  unfold boxAll
  field_simp
  ring

theorem boxSome_equal (a : ℝ) : boxSome a a a = 1 - 1 / (193 * a ^ 2 + 62 * a + 1) := by
  unfold boxSome
  congr 2
  ring

theorem boxAll_three : boxAll 3 3 3 = 9 / 388 := by norm_num [boxAll]

/-- At `e^ε = 3` the largest mean is `1348 / 289 = 4.664…` (eight blind guesses have the mean `4`). -/
theorem boxMean_three : boxMean 3 = 1348 / 289 := by
  have e : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have h := boxMean_eq_one (ε := Real.log 3) (Real.log_nonneg (by norm_num)) (by rw [e]; norm_num)
  rw [e] at h
  rw [h]
  norm_num [boxMean1]

end DPLean
