import DPLean.Core.Sensitivity

/-!
# Hierarchical clipping: clip trees

A *clip tree* is an expression that reads records and applies sums, weights and
clipping. It models nested clipping (record inside user inside organization), with
any depth. The clipping can depend on the data.

Main results, for a tree that reads each record at most once and whose weights have
absolute value at most 1:

* `ClipTree.norm_eval_sub_le_of_sub`: a change of the data inside a subtree `n` changes
  the output of the full tree by at most the change of the output of `n`.
* `ClipTree.norm_eval_sub_le_replace`: if `n` is a clip node with radius `C`, any change
  of the data inside `n` changes the output by at most `2 * C`.
* `ClipTree.norm_eval_sub_le_remove`: if one of the two data sets is null inside `n`,
  the change is at most `C`.

These bounds hold for all clip nodes of the tree at the same time.
-/

namespace DPLean

/-- A clip tree over the records `ι`. -/
inductive ClipTree (ι : Type*) where
  /-- The constant zero. -/
  | zero : ClipTree ι
  /-- Read record `i`. -/
  | leaf (i : ι) : ClipTree ι
  /-- The sum of two trees. -/
  | add (s t : ClipTree ι) : ClipTree ι
  /-- Multiply by the weight `w`. -/
  | scale (w : ℝ) (t : ClipTree ι) : ClipTree ι
  /-- Clip to radius `C`. -/
  | clip (C : ℝ) (t : ClipTree ι) : ClipTree ι

namespace ClipTree

variable {ι : Type*}

/-- The records that the tree reads. -/
def leaves : ClipTree ι → Set ι
  | zero => ∅
  | leaf i => {i}
  | add s t => leaves s ∪ leaves t
  | scale _ t => leaves t
  | clip _ t => leaves t

/-- The tree reads each record at most once: the two parts of each sum read disjoint
sets of records. -/
def ReadsOnce : ClipTree ι → Prop
  | zero => True
  | leaf _ => True
  | add s t => Disjoint (leaves s) (leaves t) ∧ ReadsOnce s ∧ ReadsOnce t
  | scale _ t => ReadsOnce t
  | clip _ t => ReadsOnce t

/-- The tree does not expand distances: each clip radius is nonnegative and each weight
has absolute value at most 1. -/
def Nonexpansive : ClipTree ι → Prop
  | zero => True
  | leaf _ => True
  | add s t => Nonexpansive s ∧ Nonexpansive t
  | scale w t => |w| ≤ 1 ∧ Nonexpansive t
  | clip C t => 0 ≤ C ∧ Nonexpansive t

/-- `IsSub n t`: the tree `n` is a subtree of `t`. -/
inductive IsSub (n : ClipTree ι) : ClipTree ι → Prop
  | refl : IsSub n n
  | addL {s t : ClipTree ι} : IsSub n s → IsSub n (add s t)
  | addR {s t : ClipTree ι} : IsSub n t → IsSub n (add s t)
  | scale {w : ℝ} {t : ClipTree ι} : IsSub n t → IsSub n (scale w t)
  | clip {C : ℝ} {t : ClipTree ι} : IsSub n t → IsSub n (clip C t)

/-- The sum of a list of trees. -/
def sum : List (ClipTree ι) → ClipTree ι
  | [] => zero
  | t :: ts => add t (sum ts)

/-- A subtree reads a subset of the records. -/
theorem IsSub.leaves_subset {n t : ClipTree ι} (h : IsSub n t) : n.leaves ⊆ t.leaves := by
  induction h with
  | refl => exact subset_rfl
  | addL _ ih => exact ih.trans Set.subset_union_left
  | addR _ ih => exact ih.trans Set.subset_union_right
  | scale _ ih => exact ih
  | clip _ ih => exact ih

/-- A member of a list is a subtree of the sum of the list. -/
theorem isSub_sum_of_mem {t : ClipTree ι} {ts : List (ClipTree ι)} (h : t ∈ ts) :
    IsSub t (sum ts) := by
  induction ts with
  | nil => simp at h
  | cons a ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact IsSub.addL IsSub.refl
    · exact IsSub.addR (ih h)

theorem IsSub.trans {a b c : ClipTree ι} (h₁ : IsSub a b) (h₂ : IsSub b c) : IsSub a c := by
  induction h₂ with
  | refl => exact h₁
  | addL _ ih => exact IsSub.addL ih
  | addR _ ih => exact IsSub.addR ih
  | scale _ ih => exact IsSub.scale ih
  | clip _ ih => exact IsSub.clip ih

/-- The records that a sum of a list reads. -/
theorem leaves_sum (ts : List (ClipTree ι)) :
    (sum ts).leaves = {i | ∃ t ∈ ts, i ∈ t.leaves} := by
  induction ts with
  | nil => simp [sum, leaves]
  | cons a ts ih =>
    ext i
    simp only [sum, leaves, ih, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro (h | ⟨t, ht, hi⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, hi⟩
    · rintro ⟨t, rfl | ht, hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨t, ht, hi⟩

/-- A sum of a list reads each record at most once if each member does and the members
read pairwise disjoint sets of records. -/
theorem readsOnce_sum {ts : List (ClipTree ι)} (h : ∀ t ∈ ts, t.ReadsOnce)
    (hd : ts.Pairwise fun s t => Disjoint s.leaves t.leaves) : (sum ts).ReadsOnce := by
  induction ts with
  | nil => trivial
  | cons a ts ih =>
    rw [List.pairwise_cons] at hd
    refine ⟨?_, h a (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) hd.2⟩
    rw [leaves_sum, Set.disjoint_left]
    rintro i hi ⟨t, ht, hit⟩
    exact Set.disjoint_left.mp (hd.1 t ht) hi hit

theorem nonexpansive_sum {ts : List (ClipTree ι)} (h : ∀ t ∈ ts, t.Nonexpansive) :
    (sum ts).Nonexpansive := by
  induction ts with
  | nil => trivial
  | cons a ts ih =>
    exact ⟨h a (List.mem_cons_self ..), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩

section Eval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The output of a clip tree for the data `x`. -/
noncomputable def eval (x : ι → E) : ClipTree ι → E
  | zero => 0
  | leaf i => x i
  | add s t => eval x s + eval x t
  | scale w t => w • eval x t
  | clip C t => DPLean.clip C (eval x t)

/-- The output depends only on the records that the tree reads. -/
theorem eval_congr {x x' : ι → E} (t : ClipTree ι) (h : ∀ i ∈ t.leaves, x i = x' i) :
    eval x t = eval x' t := by
  induction t with
  | zero => rfl
  | leaf i => exact h i rfl
  | add s t ihs iht =>
    simp only [eval]
    rw [ihs (fun i hi => h i (Or.inl hi)), iht (fun i hi => h i (Or.inr hi))]
  | scale w t ih => simp only [eval]; rw [ih h]
  | clip C t ih => simp only [eval]; rw [ih h]

/-- If all records that the tree reads are null, the output is zero. -/
theorem eval_eq_zero {x : ι → E} (t : ClipTree ι) (h : ∀ i ∈ t.leaves, x i = 0) :
    eval x t = 0 := by
  induction t with
  | zero => rfl
  | leaf i => exact h i rfl
  | add s t ihs iht =>
    simp only [eval]
    rw [ihs (fun i hi => h i (Or.inl hi)), iht (fun i hi => h i (Or.inr hi)), add_zero]
  | scale w t ih => simp only [eval]; rw [ih h, smul_zero]
  | clip C t ih => simp only [eval]; rw [ih h, clip_zero]

/-- The output of a clip node has norm at most its radius. -/
theorem norm_eval_clip_le {C : ℝ} (hC : 0 ≤ C) (x : ι → E) (t : ClipTree ι) :
    ‖eval x (clip C t)‖ ≤ C := by
  exact norm_clip_le hC _

theorem eval_sum (x : ι → E) (ts : List (ClipTree ι)) :
    eval x (sum ts) = (ts.map (eval x)).sum := by
  induction ts with
  | nil => simp [sum, eval]
  | cons a ts ih => simp [sum, eval, ih]

end Eval

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A change inside a subtree does not grow on its way to the root.**
Let `n` be a subtree of `t`. If two data sets agree outside the records of `n`, the
outputs of `t` differ by at most the difference of the outputs of `n`. -/
theorem norm_eval_sub_le_of_sub {t n : ClipTree ι} (ht : t.Nonexpansive) (hr : t.ReadsOnce)
    (hsub : IsSub n t) {x x' : ι → E} (h : ∀ i, i ∉ n.leaves → x i = x' i) :
    ‖eval x t - eval x' t‖ ≤ ‖eval x n - eval x' n‖ := by
  induction hsub with
  | refl => exact le_rfl
  | @addL s t' hs ih =>
    obtain ⟨hns, hnt⟩ := ht
    obtain ⟨hd, hrs, hrt⟩ := hr
    -- the right summand does not read the records of `n`
    have he : eval x t' = eval x' t' := eval_congr t' fun i hi =>
      h i fun hin => Set.disjoint_left.mp hd (hs.leaves_subset hin) hi
    simp only [eval]
    rw [he, add_sub_add_right_eq_sub]
    exact ih hns hrs
  | @addR s t' hs ih =>
    obtain ⟨hns, hnt⟩ := ht
    obtain ⟨hd, hrs, hrt⟩ := hr
    have he : eval x s = eval x' s := eval_congr s fun i hi =>
      h i fun hin => Set.disjoint_left.mp hd hi (hs.leaves_subset hin)
    simp only [eval]
    rw [he, add_sub_add_left_eq_sub]
    exact ih hnt hrt
  | @scale w t' _ ih =>
    obtain ⟨hw, hnt⟩ := ht
    simp only [eval]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |w| * ‖eval x t' - eval x' t'‖ ≤ 1 * ‖eval x t' - eval x' t'‖ := by gcongr
      _ = _ := one_mul _
      _ ≤ _ := ih hnt hr
  | @clip C t' _ ih =>
    obtain ⟨hC, hnt⟩ := ht
    simp only [eval]
    exact (norm_clip_sub_clip_le hC _ _).trans (ih hnt hr)

/-- A subtree of a nonexpansive tree is nonexpansive. -/
theorem IsSub.nonexpansive {n t : ClipTree ι} (h : IsSub n t) (ht : t.Nonexpansive) :
    n.Nonexpansive := by
  induction h with
  | refl => exact ht
  | addL _ ih => exact ih ht.1
  | addR _ ih => exact ih ht.2
  | scale _ ih => exact ih ht.2
  | clip _ ih => exact ih ht.2

/-- **Hierarchical clipping, replace adjacency.** If `clip C s` is a subtree of `t`, any
change of the data inside this node changes the output of `t` by at most `2 * C`. -/
theorem norm_eval_sub_le_replace {t s : ClipTree ι} {C : ℝ} (ht : t.Nonexpansive)
    (hr : t.ReadsOnce) (hsub : IsSub (clip C s) t) {x x' : ι → E}
    (h : ∀ i, i ∉ s.leaves → x i = x' i) :
    ‖eval x t - eval x' t‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (hsub.nonexpansive ht).1
  calc ‖eval x t - eval x' t‖ ≤ ‖eval x (clip C s) - eval x' (clip C s)‖ :=
        norm_eval_sub_le_of_sub ht hr hsub h
    _ ≤ ‖eval x (clip C s)‖ + ‖eval x' (clip C s)‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (norm_eval_clip_le hC x s) (norm_eval_clip_le hC x' s)
    _ = 2 * C := by ring

/-- **Hierarchical clipping, removal of the node.** If the second data set is null on
all records of the node `clip C s`, the output of `t` changes by at most `C`. -/
theorem norm_eval_sub_le_remove {t s : ClipTree ι} {C : ℝ} (ht : t.Nonexpansive)
    (hr : t.ReadsOnce) (hsub : IsSub (clip C s) t) {x x' : ι → E}
    (h : ∀ i, i ∉ s.leaves → x i = x' i) (h0 : ∀ i ∈ s.leaves, x' i = 0) :
    ‖eval x t - eval x' t‖ ≤ C := by
  have hC : 0 ≤ C := (hsub.nonexpansive ht).1
  have h0' : eval x' (clip C s) = 0 := eval_eq_zero _ h0
  calc ‖eval x t - eval x' t‖ ≤ ‖eval x (clip C s) - eval x' (clip C s)‖ :=
        norm_eval_sub_le_of_sub ht hr hsub h
    _ = ‖eval x (clip C s)‖ := by rw [h0', sub_zero]
    _ ≤ C := norm_eval_clip_le hC x s

/-- **Sensitivity of a clip tree for a grouping (replace adjacency).** If the records
of each group are inside a clip node with radius at most `C`, the tree has sensitivity
`2 * C` for this grouping. -/
theorem sens_replace {U : Type*} (G : Grouping ι U) {t : ClipTree ι} (ht : t.Nonexpansive)
    (hr : t.ReadsOnce) {C : ℝ}
    (hnode : ∀ u, ∃ (C' : ℝ) (s : ClipTree ι), C' ≤ C ∧ IsSub (clip C' s) t ∧
      ∀ i, G.mem i u → i ∈ s.leaves) :
    Sens (G.Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C) (fun x => eval x t) := by
  rintro x x' ⟨u, -, hout⟩
  obtain ⟨C', s, hC', hsub, hmem⟩ := hnode u
  rw [dist_eq_norm]
  calc ‖eval x t - eval x' t‖ ≤ 2 * C' :=
        norm_eval_sub_le_replace ht hr hsub fun i hi => hout i fun hm => hi (hmem i hm)
    _ ≤ 2 * C := by linarith

/-- **Sensitivity of a clip tree for a grouping (removal of a whole group).** If the
records of each group are exactly the records of a clip node with radius at most `C`,
the tree has sensitivity `C` for whole-group removal. -/
theorem sens_remove {U : Type*} (G : Grouping ι U) {t : ClipTree ι} (ht : t.Nonexpansive)
    (hr : t.ReadsOnce) {C : ℝ}
    (hnode : ∀ u, ∃ (C' : ℝ) (s : ClipTree ι), C' ≤ C ∧ IsSub (clip C' s) t ∧
      ∀ i, G.mem i u ↔ i ∈ s.leaves) :
    Sens (G.AdjRemove (fun _ : ι => (0 : E))) C (fun x => eval x t) := by
  rintro x x' ⟨u, hout, hin⟩
  obtain ⟨C', s, hC', hsub, hmem⟩ := hnode u
  have hout' : ∀ i, i ∉ s.leaves → x i = x' i := fun i hi => hout i fun hm => hi ((hmem i).1 hm)
  rw [dist_eq_norm]
  rcases hin with h0 | h0
  · calc ‖eval x t - eval x' t‖ ≤ C' :=
          norm_eval_sub_le_remove ht hr hsub hout' fun i hi => h0 i ((hmem i).2 hi)
      _ ≤ C := hC'
  · rw [norm_sub_rev]
    calc ‖eval x' t - eval x t‖ ≤ C' :=
          norm_eval_sub_le_remove ht hr hsub (fun i hi => (hout' i hi).symm)
            fun i hi => h0 i ((hmem i).2 hi)
      _ ≤ C := hC'

end Inner

end ClipTree

end DPLean
