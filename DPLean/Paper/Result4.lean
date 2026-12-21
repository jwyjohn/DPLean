import DPLean.Core.Hierarchy
import DPLean.Core.GaussianMulti

/-!
# Paper, Result 4: nested groupings permit hierarchical clipping

Source: "多重分组差分隐私", section "结果 4".

Proposition 4: with `s_node = Π_{C_ℓ} (Σ_child s_child)`, a change of any data inside
one node of level `ℓ` changes the root output by at most `C_ℓ` (removal) or `2 C_ℓ`
(replace). This holds for all levels at the same time.

`Core/Hierarchy.lean` proves this for clip trees of any depth. This file gives the
three-level tree of the paper (record inside user inside organization), and the point
that is easy to miss: user-level clipping alone gives no better record-level bound.
-/

open MeasureTheory

namespace DPLean.Paper

open ClipTree

variable {ι : Type*}

/-- The three-level tree of the paper. `orgs` is the list of organizations, each
organization is a list of users, each user is a list of records.
A record is clipped to `C₀`, the sum of a user to `C₁`, the sum of an organization to
`C₂`. The root is the sum over the organizations. -/
def threeLevel (C₀ C₁ C₂ : ℝ) (orgs : List (List (List ι))) : ClipTree ι :=
  ClipTree.sum (orgs.map fun users =>
    ClipTree.clip C₂ (ClipTree.sum (users.map fun recs =>
      ClipTree.clip C₁ (ClipTree.sum (recs.map fun i => ClipTree.clip C₀ (ClipTree.leaf i))))))

/-! ### Helper lemmas about `threeLevel` -/

/-- The user node (before the user clip): the sum of the clipped records. -/
private abbrev userSum (C₀ : ℝ) (recs : List ι) : ClipTree ι :=
  ClipTree.sum (recs.map fun i => ClipTree.clip C₀ (ClipTree.leaf i))

/-- The organization node (before the organization clip). -/
private abbrev orgSum (C₀ C₁ : ℝ) (users : List (List ι)) : ClipTree ι :=
  ClipTree.sum (users.map fun recs => ClipTree.clip C₁ (userSum C₀ recs))

private theorem threeLevel_eq (C₀ C₁ C₂ : ℝ) (orgs : List (List (List ι))) :
    threeLevel C₀ C₁ C₂ orgs =
      ClipTree.sum (orgs.map fun users => ClipTree.clip C₂ (orgSum C₀ C₁ users)) := rfl

private theorem leaves_userSum (C₀ : ℝ) (recs : List ι) :
    (userSum C₀ recs).leaves = {i | i ∈ recs} := by
  rw [leaves_sum]
  ext i
  simp [leaves]

private theorem leaves_orgSum (C₀ C₁ : ℝ) (users : List (List ι)) :
    (orgSum C₀ C₁ users).leaves = {i | i ∈ users.flatten} := by
  rw [leaves_sum]
  ext i
  simp only [List.mem_map, Set.mem_ofPred_eq, List.mem_flatten]
  constructor
  · rintro ⟨t, ⟨recs, hr, rfl⟩, hi⟩
    simp only [leaves, leaves_userSum, Set.mem_ofPred_eq] at hi
    exact ⟨recs, hr, hi⟩
  · rintro ⟨recs, hr, hi⟩
    refine ⟨_, ⟨recs, hr, rfl⟩, ?_⟩
    simp only [leaves, leaves_userSum, Set.mem_ofPred_eq]
    exact hi

private theorem nonexpansive_userSum {C₀ : ℝ} (h0 : 0 ≤ C₀) (recs : List ι) :
    (userSum C₀ recs).Nonexpansive := by
  apply nonexpansive_sum
  intro t ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact ⟨h0, trivial⟩

private theorem nonexpansive_orgSum {C₀ C₁ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁)
    (users : List (List ι)) : (orgSum C₀ C₁ users).Nonexpansive := by
  apply nonexpansive_sum
  intro t ht
  obtain ⟨recs, -, rfl⟩ := List.mem_map.mp ht
  exact ⟨h1, nonexpansive_userSum h0 recs⟩

theorem threeLevel_nonexpansive {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (orgs : List (List (List ι))) : (threeLevel C₀ C₁ C₂ orgs).Nonexpansive := by
  rw [threeLevel_eq]
  apply nonexpansive_sum
  intro t ht
  obtain ⟨users, -, rfl⟩ := List.mem_map.mp ht
  exact ⟨h2, nonexpansive_orgSum h0 h1 users⟩

private theorem readsOnce_userSum (C₀ : ℝ) {recs : List ι} (hn : recs.Nodup) :
    (userSum C₀ recs).ReadsOnce := by
  apply readsOnce_sum
  · intro t ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    trivial
  · rw [List.pairwise_map]
    refine hn.imp ?_
    intro a b hab
    simpa [leaves] using hab

private theorem readsOnce_orgSum (C₀ C₁ : ℝ) {users : List (List ι)}
    (hn : users.flatten.Nodup) : (orgSum C₀ C₁ users).ReadsOnce := by
  rw [List.nodup_flatten] at hn
  apply readsOnce_sum
  · intro t ht
    obtain ⟨recs, hr, rfl⟩ := List.mem_map.mp ht
    exact readsOnce_userSum C₀ (hn.1 recs hr)
  · rw [List.pairwise_map]
    refine hn.2.imp ?_
    intro a b hab
    simp only [leaves, leaves_userSum]
    rw [Set.disjoint_left]
    intro i ha hb
    exact List.disjoint_left.mp hab ha hb

theorem threeLevel_readsOnce (C₀ C₁ C₂ : ℝ) {orgs : List (List (List ι))}
    (hnodup : orgs.flatten.flatten.Nodup) : (threeLevel C₀ C₁ C₂ orgs).ReadsOnce := by
  rw [List.flatten_flatten, List.nodup_flatten] at hnodup
  rw [threeLevel_eq]
  apply readsOnce_sum
  · intro t ht
    obtain ⟨users, hu, rfl⟩ := List.mem_map.mp ht
    exact readsOnce_orgSum C₀ C₁ (hnodup.1 _ (List.mem_map_of_mem hu))
  · rw [List.pairwise_map]
    have := hnodup.2
    rw [List.pairwise_map] at this
    refine this.imp ?_
    intro a b hab
    simp only [leaves, leaves_orgSum]
    rw [Set.disjoint_left]
    intro i ha hb
    exact List.disjoint_left.mp hab ha hb

/-- The organization node is a subtree of the tree. -/
private theorem isSub_org (C₀ C₁ C₂ : ℝ) {orgs : List (List (List ι))}
    {users : List (List ι)} (hu : users ∈ orgs) :
    IsSub (ClipTree.clip C₂ (orgSum C₀ C₁ users)) (threeLevel C₀ C₁ C₂ orgs) := by
  rw [threeLevel_eq]
  exact isSub_sum_of_mem (List.mem_map.mpr ⟨users, hu, rfl⟩)

/-- The user node is a subtree of the tree. -/
private theorem isSub_user (C₀ C₁ C₂ : ℝ) {orgs : List (List (List ι))}
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users) :
    IsSub (ClipTree.clip C₁ (userSum C₀ recs)) (threeLevel C₀ C₁ C₂ orgs) :=
  IsSub.trans (IsSub.clip (isSub_sum_of_mem (List.mem_map.mpr ⟨recs, hr, rfl⟩)))
    (isSub_org C₀ C₁ C₂ hu)

/-- The record node is a subtree of the tree. -/
private theorem isSub_record (C₀ C₁ C₂ : ℝ) {orgs : List (List (List ι))}
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    {i : ι} (hi : i ∈ recs) :
    IsSub (ClipTree.clip C₀ (ClipTree.leaf i)) (threeLevel C₀ C₁ C₂ orgs) :=
  IsSub.trans (IsSub.clip (isSub_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)))
    (isSub_user C₀ C₁ C₂ hu hr)

section Prop4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C₀ C₁ C₂ : ℝ} {orgs : List (List (List ι))}

/-- **Proposition 4, record level (replace).** A change of one record changes the root
by at most `2 C₀`. -/
theorem prop4_record (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {recs : List ι} (hr : recs ∈ users) {i : ι} (hi : i ∈ recs) {x x' : ι → E}
    (h : ∀ i', i' ≠ i → x i' = x' i') :
    ‖eval x (threeLevel C₀ C₁ C₂ orgs) - eval x' (threeLevel C₀ C₁ C₂ orgs)‖ ≤ 2 * C₀ := by
  refine norm_eval_sub_le_replace (threeLevel_nonexpansive h0 h1 h2 orgs)
    (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (isSub_record C₀ C₁ C₂ hu hr hi) ?_
  intro i' hi'
  exact h i' (by simpa [leaves] using hi')

/-- **Proposition 4, user level (replace).** A change of any records of one user changes
the root by at most `2 C₁`. -/
theorem prop4_user (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {recs : List ι} (hr : recs ∈ users) {x x' : ι → E} (h : ∀ i, i ∉ recs → x i = x' i) :
    ‖eval x (threeLevel C₀ C₁ C₂ orgs) - eval x' (threeLevel C₀ C₁ C₂ orgs)‖ ≤ 2 * C₁ := by
  refine norm_eval_sub_le_replace (threeLevel_nonexpansive h0 h1 h2 orgs)
    (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (isSub_user C₀ C₁ C₂ hu hr) ?_
  intro i hi
  rw [leaves_userSum] at hi
  exact h i hi

/-- **Proposition 4, organization level (replace).** A change of any records of one
organization changes the root by at most `2 C₂`. -/
theorem prop4_org (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {x x' : ι → E} (h : ∀ i, i ∉ users.flatten → x i = x' i) :
    ‖eval x (threeLevel C₀ C₁ C₂ orgs) - eval x' (threeLevel C₀ C₁ C₂ orgs)‖ ≤ 2 * C₂ := by
  refine norm_eval_sub_le_replace (threeLevel_nonexpansive h0 h1 h2 orgs)
    (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (isSub_org C₀ C₁ C₂ hu) ?_
  intro i hi
  rw [leaves_orgSum] at hi
  exact h i hi

/-- **Proposition 4, user level (removal).** If the second data set has no data for the
user (all records null), the root changes by at most `C₁`. -/
theorem prop4_user_remove (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {recs : List ι} (hr : recs ∈ users) {x x' : ι → E} (h : ∀ i, i ∉ recs → x i = x' i)
    (hz : ∀ i ∈ recs, x' i = 0) :
    ‖eval x (threeLevel C₀ C₁ C₂ orgs) - eval x' (threeLevel C₀ C₁ C₂ orgs)‖ ≤ C₁ := by
  refine norm_eval_sub_le_remove (threeLevel_nonexpansive h0 h1 h2 orgs)
    (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (isSub_user C₀ C₁ C₂ hu hr) ?_ ?_
  · intro i hi
    rw [leaves_userSum] at hi
    exact h i hi
  · intro i hi
    rw [leaves_userSum] at hi
    exact hz i hi

/-- **Proposition 4, organization level (removal).** -/
theorem prop4_org_remove (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {x x' : ι → E} (h : ∀ i, i ∉ users.flatten → x i = x' i)
    (hz : ∀ i ∈ users.flatten, x' i = 0) :
    ‖eval x (threeLevel C₀ C₁ C₂ orgs) - eval x' (threeLevel C₀ C₁ C₂ orgs)‖ ≤ C₂ := by
  refine norm_eval_sub_le_remove (threeLevel_nonexpansive h0 h1 h2 orgs)
    (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (isSub_org C₀ C₁ C₂ hu) ?_ ?_
  · intro i hi
    rw [leaves_orgSum] at hi
    exact h i hi
  · intro i hi
    rw [leaves_orgSum] at hi
    exact hz i hi

end Prop4

/-! ### All levels at once: the GDP parameters `μ_ℓ = 2 C_ℓ / (noise scale)` -/

section GDP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Each clip node gives a GDP guarantee, with one noise.** Let `G` be a grouping
whose groups are inside clip nodes of radius at most `C`. The tree output plus
`N(0, s² I)` is `(2 C / s)`-GDP for `G` with replace adjacency.
Apply the theorem to the record, user and organization groupings: the same mechanism
has the parameters `2 C₀ / s`, `2 C₁ / s` and `2 C₂ / s` at the same time. -/
theorem clipTree_gdp {U : Type*} (G : Grouping ι U) {t : ClipTree ι} (ht : t.Nonexpansive)
    (hr : t.ReadsOnce) {C : ℝ}
    (hnode : ∀ u, ∃ (C' : ℝ) (s : ClipTree ι), C' ≤ C ∧ IsSub (ClipTree.clip C' s) t ∧
      ∀ i, G.mem i u → i ∈ s.leaves) {s : ℝ} (hs : 0 < s) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp (2 * C / s))
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x t)) :=
  gaussian_mechanism_gdp_iso hs (ClipTree.sens_replace G ht hr hnode)

/-- **Each clip node gives a GDP guarantee for whole-group removal, with one noise.**
Let each group of `G` be exactly the set of records of a clip node of radius at most
`C`. The tree output plus `N(0, s² I)` is `(C / s)`-GDP for the removal of a whole
group. The factor 2 of replace adjacency is absent.

This bound needs the removal of the *whole* node. A partial removal can change the
output by `2 C` (`ClipTree.sens_replace`), so for the coordinatewise zero-out relation
the parameter is `2 C / s`. -/
theorem clipTree_gdp_remove {U : Type*} (G : Grouping ι U) {t : ClipTree ι}
    (ht : t.Nonexpansive) (hr : t.ReadsOnce) {C : ℝ}
    (hnode : ∀ u, ∃ (C' : ℝ) (s : ClipTree ι), C' ≤ C ∧ IsSub (ClipTree.clip C' s) t ∧
      ∀ i, G.mem i u ↔ i ∈ s.leaves) {s : ℝ} (hs : 0 < s) :
    DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp (C / s))
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x t)) :=
  gaussian_mechanism_gdp_iso hs (ClipTree.sens_remove G ht hr hnode)

end GDP

/-! ### The point that is easy to miss -/

/-- **User-level clipping alone gives no better record-level bound.** Take one user
with one record and clip only the user sum to `C₁` (no record-level clip). A change of
this one record can change the output by the full `2 C₁`. To get a smaller
record-level bound, a record-level clip with `C₀ < C₁` is necessary. -/
theorem user_clip_no_record_gain {C₁ : ℝ} (hC : 0 ≤ C₁) :
    ∃ x x' : Unit → ℝ,
      ‖eval x (ClipTree.clip C₁ (ClipTree.leaf ())) -
        eval x' (ClipTree.clip C₁ (ClipTree.leaf ()))‖ = 2 * C₁ := by
  refine ⟨fun _ => C₁, fun _ => -C₁, ?_⟩
  have hp : DPLean.clip C₁ C₁ = C₁ :=
    clip_of_norm_le (by rw [Real.norm_eq_abs, abs_of_nonneg hC])
  have hm : DPLean.clip C₁ (-C₁) = -C₁ :=
    clip_of_norm_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hC])
  simp only [ClipTree.eval, hp, hm]
  rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]

/-- **A partial removal can cost `2 C`.** One user has three records and the user sum
is clipped to `C`. The records are `(C, C, -C)`. The removal of the first two records
gives `(0, 0, -C)`. The clipped sum changes from `C` to `-C`. So the bound `C` needs
the removal of the *whole* node (`clipTree_gdp_remove`), and the coordinatewise
zero-out relation has the bound `2 C` for a clip node. -/
theorem partial_removal_two_C {C : ℝ} (hC : 0 ≤ C) :
    ‖eval (![C, C, -C] : Fin 3 → ℝ) (ClipTree.clip C
          (ClipTree.add (ClipTree.leaf 0) (ClipTree.add (ClipTree.leaf 1) (ClipTree.leaf 2)))) -
        eval (![0, 0, -C] : Fin 3 → ℝ) (ClipTree.clip C
          (ClipTree.add (ClipTree.leaf 0) (ClipTree.add (ClipTree.leaf 1) (ClipTree.leaf 2))))‖
      = 2 * C := by
  have hp : DPLean.clip C C = C :=
    clip_of_norm_le (by rw [Real.norm_eq_abs, abs_of_nonneg hC])
  have hm : DPLean.clip C (-C) = -C :=
    clip_of_norm_le (by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hC])
  have e1 : (C + (C + -C) : ℝ) = C := by ring
  have e2 : ((0 : ℝ) + (0 + -C)) = -C := by ring
  simp only [ClipTree.eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, e1, e2, hp, hm]
  rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]

end DPLean.Paper
