import DPLean.Paper.Tight
import DPLean.Paper.Result5

/-!
# Paper: more bounds of Results 2, 4 and 5 are the best possible

This file continues `Tight.lean`. It shows that more upper bounds of the paper cannot be
made smaller. The noise is the isotropic Gaussian `N(0, s² I)` on a real inner product
space `E` of finite dimension with `E ≠ 0`. The tool is again
`gaussian_mechanism_gdp_lower` / `gaussian_mechanism_gdp_iff`
(`Core/GaussianTight.lean`): an adjacent pair at distance `Δ` forces `Δ / s ≤ μ`.

* Result 2, the least noise level: `prop2_min_noise` (the least `σ` is the maximum of
  the single-target levels `W j / μ j`).
* Result 2, `T` steps: `prop2_T_steps_attained` (the sensitivity `C * B` of
  `prop2_T_steps_sens` is reached) and `prop2_T_steps_iff` (exact parameter `B / σ`).
* Result 4, removal of a whole user or organization in the three-level tree:
  `threeLevel_user_remove_lower`, `threeLevel_user_remove_iff`,
  `threeLevel_org_remove_lower`, `threeLevel_org_remove_iff` (`C₁ / s` and `C₂ / s`).
* Result 5, the primary grouping: `primary_sens_replace_attained`,
  `primary_sens_remove_attained`, `primary_replace_gdp_iff`, `primary_remove_gdp_iff`.
* Result 5, the secondary groupings, replace adjacency: `secondary_sens_replace_attained`,
  `secondary_sens_replace_isGreatest`, `secondary_replace_gdp_iff`.
* Result 5, the secondary groupings, zero-out adjacency: `secondary_zeroOut_attained`
  (an exact value for each instance), `secondary_zeroOut_attained_half`,
  `secondary_sens_zeroOut_isGreatest` (the bound is reached when the users have enough
  weight outside the group), `secondary_zeroOut_gdp_iff`, and the counterexample
  `secondary_sens_zeroOut_not_attained` (the bound is not reached on each instance).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

/-! ### Helpers on unit vectors and clipping -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖C • e‖ = C` for a unit vector `e` and `C ≥ 0`. -/
private theorem norm_smul_unit {C : ℝ} (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) : ‖C • e‖ = C := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC]

/-- Clipping a nonnegative multiple of a unit vector. -/
private theorem clip_smul_unit {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) :
    clip C (c • e) = min c C • e := by
  by_cases hcC : c ≤ C
  · rw [clip_of_norm_le (by rw [norm_smul_unit hc he]; exact hcC), min_eq_left hcC]
  · rw [not_le] at hcC
    have hc0 : 0 < c := hC.trans_lt hcC
    unfold clip
    rw [norm_smul_unit hc he, min_eq_right (by rw [div_le_one hc0]; exact hcC.le),
      min_eq_right hcC.le, smul_smul, div_mul_cancel₀ _ hc0.ne']

/-- Clipping `a • e` for a unit vector `e` and `a ≥ -C`. -/
private theorem clip_smul_unit_ge {a C : ℝ} (hC : 0 ≤ C) (ha : -C ≤ a) {e : E}
    (he : ‖e‖ = 1) : clip C (a • e) = min a C • e := by
  rcases le_or_gt 0 a with h | h
  · exact clip_smul_unit h hC he
  · rw [clip_of_norm_le, min_eq_left (h.le.trans hC)]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg h]
    linarith

/-- Clipping commutes with the negation. -/
private theorem clip_neg (C : ℝ) (v : E) : clip C (-v) = -clip C v := by
  simp [clip, norm_neg, smul_neg]

end Helpers

/-! ### Result 2: the least noise level -/

section MinNoise

variable {ι : Type*} [Fintype ι] {J : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Result 2, the least noise level.** The setting of `prop2_max_noise_iff`, with a
finite nonempty set `J` of groupings. The least `σ > 0` such that the mechanism with
the noise `N(0, (σ C)² I)` is `μ j`-GDP for each grouping `j` is the maximum
`max_j W j / μ j`. So the needed noise is the maximum over the groupings, not the sum. -/
theorem prop2_min_noise [Nontrivial E] [Fintype J] [Nonempty J] (𝒢 : MultiGrouping ι J)
    {C : ℝ} (hC : 0 < C) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W μ : J → ℝ}
    (hW : ∀ j u, (𝒢.grouping j).weight w u ≤ W j)
    (hWu : ∀ j, ∃ u, (𝒢.grouping j).weight w u = W j) (hW0 : ∀ j, 0 < W j)
    (hμ : ∀ j, 0 < μ j) :
    IsLeast {σ : ℝ | ∃ hσ : 0 < σ, ∀ j,
        DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (μ j))
          ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
            (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C))}
      (Finset.univ.sup' Finset.univ_nonempty fun j => W j / μ j) := by
  have hle : ∀ j, W j / μ j ≤ Finset.univ.sup' Finset.univ_nonempty fun j => W j / μ j :=
    fun j => Finset.le_sup' (fun j => W j / μ j) (Finset.mem_univ j)
  have hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun j => W j / μ j := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact (div_pos (hW0 j) (hμ j)).trans_le (hle j)
  refine ⟨⟨hpos, (prop2_max_noise_iff 𝒢 hpos hC hw hW hWu hW0 hμ).2 hle⟩, ?_⟩
  rintro σ ⟨hσ, h⟩
  exact Finset.sup'_le _ _ fun j _ => (prop2_max_noise_iff 𝒢 hσ hC hw hW hWu hW0 hμ).1 h j

end MinNoise

/-! ### Result 2: `T` steps -/

section TSteps

variable {ι : Type*} [Fintype ι] {U : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℕ}

/-- The witness data: the vector `v` on the records of group `u`, zero elsewhere. -/
private noncomputable def onGroup (G : Grouping ι U) (u : U) (v : E) : ι → E :=
  open Classical in fun i => if G.mem i u then v else 0

/-- The clipped sum of the witness data: the group weight times `v`. -/
private theorem clipSum_onGroup (G : Grouping ι U) (w : ι → ℝ) {C : ℝ} (u : U) {v : E}
    (hv : ‖v‖ ≤ C) : clipSum w C (onGroup G u v) = G.weight w u • v := by
  classical
  unfold clipSum onGroup Grouping.weight
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : G.mem i u
  · simp only [hi, ↓reduceIte]
    rw [clip_of_norm_le hv, Set.indicator_of_mem (by simpa using hi)]
  · simp only [hi, ↓reduceIte]
    rw [clip_zero, smul_zero, Set.indicator_of_notMem (by simpa using hi), zero_smul]

/-- The `T`-step witness pair: in each step, `C • e` on group `u` against zero. -/
private theorem stacked_witness (G : Grouping ι U) (w : Fin T → ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (u : U) (hu : ∀ t, 0 ≤ G.weight (w t) u) {e : E} (he : ‖e‖ = 1) :
    G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))
        (fun i _ => onGroup G u (C • e) i) (fun _ => 0) ∧
      dist (stackedClipSum w C (fun i _ => onGroup G u (C • e) i))
          (stackedClipSum w C fun _ => 0) =
        C * Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) := by
  classical
  refine ⟨⟨u, fun i => Or.inr (Or.inr rfl), fun i hi => funext fun t => by
    simp [onGroup, hi]⟩, ?_⟩
  have hn : ‖C • e‖ = C := norm_smul_unit hC he
  rw [PiLp.dist_eq_of_L2]
  have hstep : ∀ t, dist ((stackedClipSum w C (fun i _ => onGroup G u (C • e) i)).ofLp t)
      ((stackedClipSum w C fun _ => (0 : Fin T → E)).ofLp t) = C * G.weight (w t) u := by
    intro t
    simp only [stackedClipSum, WithLp.ofLp_toLp]
    rw [clipSum_onGroup G (w t) u hn.le, dist_eq_norm]
    simp only [clipSum, Pi.zero_apply, clip_zero, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [norm_smul, hn, Real.norm_of_nonneg (hu t), mul_comm]
  simp_rw [hstep, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- **Result 2, `T` steps, the sensitivity is reached.** For each group `u`, a
zero-out adjacent pair changes the stacked query of `prop2_T_steps_sens` by exactly
`C * sqrt (Σ_t W_u(t)²)`. The pair puts `C • e` on each record of `u` in each step,
against zero. -/
theorem prop2_T_steps_attained [Nontrivial E] (G : Grouping ι U) {w : Fin T → ι → ℝ}
    (hw : ∀ t i, 0 ≤ w t i) {C : ℝ} (hC : 0 ≤ C) (u : U) :
    ∃ x x' : ι → Fin T → E, G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E)) x x' ∧
      dist (stackedClipSum w C x) (stackedClipSum w C x') =
        C * Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hu : ∀ t, 0 ≤ G.weight (w t) u := fun t =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw t i) i
  exact ⟨_, _, stacked_witness G w hC u hu he⟩

/-- **Result 2, `T` steps, the exact parameter.** The mechanism of `prop2_T_steps` with
the isotropic Gaussian noise `N(0, (σ C)² I)` on the stacked output space. Let
`B > 0` be the largest value of `sqrt (Σ_t W_u(t)²)`, reached by a group. The mechanism
is `μ`-GDP for the grouping (zero-out adjacency) if and only if `B / σ ≤ μ`. -/
theorem prop2_T_steps_iff [Nontrivial E] [FiniteDimensional ℝ E]
    [MeasurableSpace (PiLp 2 (fun _ : Fin T => E))] [BorelSpace (PiLp 2 (fun _ : Fin T => E))]
    (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C) {w : Fin T → ι → ℝ}
    (hw : ∀ t i, 0 ≤ w t i) {B : ℝ} (hB : ∀ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) ≤ B)
    (hBu : ∃ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) = B) (hB0 : 0 < B) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : Fin T → E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin T => E)) (σ * C)) (σ * C)
          (mul_pos hσ hC) (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech
          (stackedClipSum w C)) ↔
      B / σ ≤ μ := by
  obtain ⟨u, hu⟩ := hBu
  obtain ⟨x, x', hadj, hd⟩ := prop2_T_steps_attained (E := E) G hw hC.le u
  have := gaussian_mechanism_gdp_iff (mul_pos hσ hC) (mul_pos hC hB0)
    (prop2_T_steps_sens G hw hC.le hB) ⟨x, x', hadj, by rw [hd, hu]⟩ (μ := μ)
  have e : C * B / (σ * C) = B / σ := by field_simp
  rwa [e] at this

end TSteps

/-! ### Result 4: removal of a whole user or organization in the three-level tree -/

section ThreeLevelRemove

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open ClipTree

/-- The user node of `threeLevel` (before the user clip). -/
private abbrev uNode (C₀ : ℝ) (recs : List ι) : ClipTree ι :=
  ClipTree.sum (recs.map fun i => ClipTree.clip C₀ (ClipTree.leaf i))

/-- The organization node of `threeLevel` (before the organization clip). -/
private abbrev oNode (C₀ C₁ : ℝ) (users : List (List ι)) : ClipTree ι :=
  ClipTree.sum (users.map fun recs => ClipTree.clip C₁ (uNode C₀ recs))

private theorem isSub_readsOnce {n t : ClipTree ι} (h : IsSub n t) (ht : t.ReadsOnce) :
    n.ReadsOnce := by
  induction h with
  | refl => exact ht
  | addL _ ih => exact ih ht.2.1
  | addR _ ih => exact ih ht.2.2
  | scale _ ih => exact ih ht
  | clip _ ih => exact ih ht

/-- If the data are zero outside the records of one summand, the sum gives the output
of this summand. -/
private theorem eval_sum_eq_of_mem {x : ι → E} {ts : List (ClipTree ι)}
    (hr : (ClipTree.sum ts).ReadsOnce) {t₀ : ClipTree ι} (ht₀ : t₀ ∈ ts)
    (hx : ∀ j, j ∉ t₀.leaves → x j = 0) : eval x (ClipTree.sum ts) = eval x t₀ := by
  classical
  induction ts with
  | nil => simp at ht₀
  | cons a rest ih =>
    obtain ⟨hd, -, hrr⟩ := hr
    change eval x a + eval x (ClipTree.sum rest) = eval x t₀
    by_cases hm : t₀ ∈ rest
    · have hsub := (isSub_sum_of_mem hm).leaves_subset
      have ha : eval x a = 0 := eval_eq_zero a fun j hj =>
        hx j fun hj' => Set.disjoint_left.mp hd hj (hsub hj')
      rw [ha, zero_add, ih hrr hm]
    · have he : t₀ = a := by
        rcases List.mem_cons.mp ht₀ with h | h
        · exact h
        · exact absurd h hm
      subst he
      have hz : eval x (ClipTree.sum rest) = 0 := eval_eq_zero _ fun j hj =>
        hx j fun hj' => Set.disjoint_left.mp hd hj' hj
      rw [hz, add_zero]

/-- The record node is a subtree of the user node. -/
private theorem isSub_rec_user {C₀ C₁ : ℝ} {recs : List ι} {i : ι} (hi : i ∈ recs) :
    IsSub (ClipTree.clip C₀ (ClipTree.leaf i)) (ClipTree.clip C₁ (uNode C₀ recs)) :=
  IsSub.clip (isSub_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩))

/-- The user node is a subtree of the organization node. -/
private theorem isSub_user_org {C₀ C₁ C₂ : ℝ} {users : List (List ι)} {recs : List ι}
    (hr : recs ∈ users) :
    IsSub (ClipTree.clip C₁ (uNode C₀ recs)) (ClipTree.clip C₂ (oNode C₀ C₁ users)) :=
  IsSub.clip (isSub_sum_of_mem (List.mem_map.mpr ⟨recs, hr, rfl⟩))

/-- The organization node is a subtree of the tree. -/
private theorem isSub_org_tree {C₀ C₁ C₂ : ℝ} {orgs : List (List (List ι))}
    {users : List (List ι)} (hu : users ∈ orgs) :
    IsSub (ClipTree.clip C₂ (oNode C₀ C₁ users)) (threeLevel C₀ C₁ C₂ orgs) :=
  isSub_sum_of_mem (List.mem_map.mpr ⟨users, hu, rfl⟩)

/-- The tree output through the organization node. -/
private theorem eval_tree_org {C₀ C₁ C₂ : ℝ} {orgs : List (List (List ι))}
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {x : ι → E} (hx : ∀ j, j ∉ users.flatten → x j = 0) :
    eval x (threeLevel C₀ C₁ C₂ orgs) = clip C₂ (eval x (oNode C₀ C₁ users)) := by
  refine eval_sum_eq_of_mem (threeLevel_readsOnce C₀ C₁ C₂ hnodup)
    (List.mem_map.mpr ⟨users, hu, rfl⟩) fun j hj => hx j fun hm => hj ?_
  obtain ⟨recs, hr, hi⟩ := List.mem_flatten.mp hm
  exact ((isSub_rec_user (C₁ := C₁) hi).trans (isSub_user_org (C₂ := C₂) hr)).leaves_subset
    (by simp [leaves])

/-- The tree output through the user node. -/
private theorem eval_tree_user {C₀ C₁ C₂ : ℝ} {orgs : List (List (List ι))}
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    {recs : List ι} (hr : recs ∈ users) {x : ι → E} (hx : ∀ j, j ∉ recs → x j = 0) :
    eval x (threeLevel C₀ C₁ C₂ orgs) = clip C₂ (clip C₁ (eval x (uNode C₀ recs))) := by
  rw [eval_tree_org hnodup hu fun j hj => hx j fun hm => hj (List.mem_flatten.mpr ⟨_, hr, hm⟩)]
  congr 1
  have hro : (ClipTree.clip C₂ (oNode C₀ C₁ users)).ReadsOnce :=
    isSub_readsOnce (isSub_org_tree hu) (threeLevel_readsOnce C₀ C₁ C₂ hnodup)
  refine eval_sum_eq_of_mem (ts := users.map fun recs => ClipTree.clip C₁ (uNode C₀ recs)) hro
    (List.mem_map.mpr ⟨recs, hr, rfl⟩) fun j hj => hx j ?_
  intro hm
  exact hj ((isSub_rec_user (C₁ := C₁) hm).leaves_subset (by simp [leaves]))

/-- The user node, when each record of the user is `C₀ • e`. -/
private theorem eval_uNode {C₀ : ℝ} (h0 : 0 ≤ C₀) {e : E} (he : ‖e‖ = 1) (recs : List ι)
    {x : ι → E} (hx : ∀ j ∈ recs, x j = C₀ • e) :
    eval x (uNode C₀ recs) = ((recs.length : ℝ) * C₀) • e := by
  induction recs with
  | nil => simp [uNode, ClipTree.sum, eval]
  | cons a rest ih =>
    change clip C₀ (x a) + eval x (uNode C₀ rest) = _
    rw [ih fun j hj => hx j (List.mem_cons_of_mem a hj), hx a List.mem_cons_self,
      clip_of_norm_le (norm_smul_unit h0 he).le, List.length_cons, Nat.cast_succ,
      ← add_smul]
    congr 1
    ring

/-- The organization node, when each record of the organization is `C₀ • e`. -/
private theorem eval_oNode {C₀ C₁ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) {e : E} (he : ‖e‖ = 1)
    (users : List (List ι)) {x : ι → E} (hx : ∀ j ∈ users.flatten, x j = C₀ • e) :
    eval x (oNode C₀ C₁ users) =
      (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum • e := by
  induction users with
  | nil => simp [oNode, ClipTree.sum, eval]
  | cons a rest ih =>
    change clip C₁ (eval x (uNode C₀ a)) + eval x (oNode C₀ C₁ rest) = _
    rw [ih fun j hj => hx j (List.mem_flatten.mpr ?_),
      eval_uNode h0 he a fun j hj => hx j (List.mem_flatten.mpr ⟨a, List.mem_cons_self, hj⟩),
      clip_smul_unit (by positivity) h1 he, List.map_cons, List.sum_cons, add_smul]
    obtain ⟨r, hr, hj'⟩ := List.mem_flatten.mp hj
    exact ⟨r, List.mem_cons_of_mem a hr, hj'⟩

/-- The user witness: `‖eval x tree‖ = C₁` for the data `C₀ • e` on the records of the
user, if these records fill the user clip (`C₁ ≤ |recs| C₀`). -/
private theorem norm_eval_user {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) {recs : List ι}
    (hC : C₁ ≤ (recs.length : ℝ) * C₀) (h12 : C₁ ≤ C₂) {orgs : List (List (List ι))}
    (hnodup : orgs.flatten.flatten.Nodup) {users : List (List ι)} (hu : users ∈ orgs)
    (hr : recs ∈ users) {e : E} (he : ‖e‖ = 1) [DecidableEq ι] :
    ‖eval (fun j => if j ∈ recs then C₀ • e else 0) (threeLevel C₀ C₁ C₂ orgs)‖ = C₁ := by
  rw [eval_tree_user hnodup hu hr fun j hj => by simp [hj],
    eval_uNode h0 he recs fun j hj => by simp [hj], clip_smul_unit (by positivity) h1 he,
    min_eq_right hC, clip_of_norm_le ((norm_smul_unit h1 he).le.trans h12),
    norm_smul_unit h1 he]

/-- The organization witness: `‖eval x tree‖ = C₂` for the data `C₀ • e` on the records
of the organization, if the clipped user sums fill the organization clip. -/
private theorem norm_eval_org {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    {users : List (List ι)}
    (hC : C₂ ≤ (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup) (hu : users ∈ orgs)
    {e : E} (he : ‖e‖ = 1) [DecidableEq ι] :
    ‖eval (fun j => if j ∈ users.flatten then C₀ • e else 0) (threeLevel C₀ C₁ C₂ orgs)‖ =
      C₂ := by
  rw [eval_tree_org hnodup hu fun j hj => by simp [hj],
    eval_oNode h0 h1 he users fun j hj => by simp [hj],
    clip_smul_unit (h2.trans hC) h2 he, min_eq_right hC, norm_smul_unit h2 he]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The lower bound from the pair `x` and `0` (removal of group `u`), for a tree with
Gaussian noise. -/
private theorem tree_lower_remove {U : Type*} (G : Grouping ι U) (t : ClipTree ι) {u : U}
    {x : ι → E} (hx : ∀ j, ¬ G.mem j u → x j = 0) (hpos : 0 < ‖eval x t‖) {s : ℝ}
    (hs : 0 < s) {μ : ℝ}
    (h : DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x t))) :
    ‖eval x t‖ / s ≤ μ := by
  have hadj : G.AdjRemove (fun _ : ι => (0 : E)) x (fun _ => 0) :=
    ⟨u, fun j hj => hx j hj, Or.inl fun _ _ => rfl⟩
  have hz : eval (fun _ => (0 : E)) t = 0 := eval_eq_zero t fun _ _ => rfl
  have hne : eval x t ≠ eval (fun _ => (0 : E)) t := by
    rw [hz]; exact norm_pos_iff.mp hpos
  have := gaussian_mechanism_gdp_lower hs hadj hne h
  rwa [hz, dist_zero_right] at this

/-- **Result 4, removal of a user, the lower bound.** The three-level tree with radii
`0 < C₁ ≤ C₂` and `C₀ ≥ 0`. Let the user `recs` fill its clip: `C₁ ≤ |recs| C₀`. Let
group `u` of `G` contain the records of this user. If the tree output plus `N(0, s² I)`
is `μ`-GDP for whole-group removal in `G`, then `C₁ / s ≤ μ`. The witness sets each
record of the user to `C₀ • e`, against the data with the group removed (all zero). -/
theorem threeLevel_user_remove_lower [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 < C₁) (h12 : C₁ ≤ C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    (hC : C₁ ≤ (recs.length : ℝ) * C₀) (hG : ∀ j ∈ recs, G.mem j u)
    {s : ℝ} (hs : 0 < s) {μ : ℝ}
    (h : DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x (threeLevel C₀ C₁ C₂ orgs)))) :
    C₁ / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hn := norm_eval_user h0 h1.le hC h12 hnodup hu hr he
  have := tree_lower_remove G (threeLevel C₀ C₁ C₂ orgs) (u := u)
    (x := fun j => if j ∈ recs then C₀ • e else 0)
    (fun j hj => by simp only [ite_eq_right_iff]; exact fun hm => absurd (hG j hm) hj)
    (by rw [hn]; exact h1) hs h
  rwa [hn] at this

/-- **Result 4, removal of a user, the exact parameter.** With the conditions of
`threeLevel_user_remove_lower`, and the condition of `clipTree_gdp_remove` for radius
`C₁` (each group of `G` is exactly the set of records of a clip node of radius at most
`C₁`): the tree output plus `N(0, s² I)` is `μ`-GDP for whole-group removal in `G` if
and only if `C₁ / s ≤ μ`. -/
theorem threeLevel_user_remove_iff [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 < C₁) (h12 : C₁ ≤ C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    (hC : C₁ ≤ (recs.length : ℝ) * C₀) (hG : ∀ j ∈ recs, G.mem j u)
    (hnode : ∀ u, ∃ (C' : ℝ) (t : ClipTree ι), C' ≤ C₁ ∧
      IsSub (ClipTree.clip C' t) (threeLevel C₀ C₁ C₂ orgs) ∧ ∀ i, G.mem i u ↔ i ∈ t.leaves)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => eval x (threeLevel C₀ C₁ C₂ orgs))) ↔
      C₁ / s ≤ μ :=
  ⟨threeLevel_user_remove_lower G h0 h1 h12 hnodup hu hr hC hG hs, fun hle =>
    DP.mono (clipTree_gdp_remove G (threeLevel_nonexpansive h0 h1.le (h1.le.trans h12) orgs)
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup) hnode hs) (Curve.gdp_mono hle)⟩

/-- **Result 4, removal of an organization, the lower bound.** The three-level tree with
radii `C₀, C₁ ≥ 0` and `C₂ > 0`. Let the clipped user sums of the organization `users`
fill its clip: `C₂ ≤ Σ_users min (|recs| C₀) C₁`. Let group `u` of `G` contain the
records of this organization. If the tree output plus `N(0, s² I)` is `μ`-GDP for
whole-group removal in `G`, then `C₂ / s ≤ μ`. -/
theorem threeLevel_org_remove_lower [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 < C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs)
    (hC : C₂ ≤ (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum)
    (hG : ∀ j ∈ users.flatten, G.mem j u) {s : ℝ} (hs : 0 < s) {μ : ℝ}
    (h : DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x (threeLevel C₀ C₁ C₂ orgs)))) :
    C₂ / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hn := norm_eval_org h0 h1 h2.le hC hnodup hu he
  have := tree_lower_remove G (threeLevel C₀ C₁ C₂ orgs) (u := u)
    (x := fun j => if j ∈ users.flatten then C₀ • e else 0)
    (fun j hj => by simp only [ite_eq_right_iff]; exact fun hm => absurd (hG j hm) hj)
    (by rw [hn]; exact h2) hs h
  rwa [hn] at this

/-- **Result 4, removal of an organization, the exact parameter.** With the conditions
of `threeLevel_org_remove_lower`, and the condition of `clipTree_gdp_remove` for radius
`C₂`: the tree output plus `N(0, s² I)` is `μ`-GDP for whole-group removal in `G` if and
only if `C₂ / s ≤ μ`. -/
theorem threeLevel_org_remove_iff [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 < C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs)
    (hC : C₂ ≤ (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum)
    (hG : ∀ j ∈ users.flatten, G.mem j u)
    (hnode : ∀ u, ∃ (C' : ℝ) (t : ClipTree ι), C' ≤ C₂ ∧
      IsSub (ClipTree.clip C' t) (threeLevel C₀ C₁ C₂ orgs) ∧ ∀ i, G.mem i u ↔ i ∈ t.leaves)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => eval x (threeLevel C₀ C₁ C₂ orgs))) ↔
      C₂ / s ≤ μ :=
  ⟨threeLevel_org_remove_lower G h0 h1 h2 hnodup hu hC hG hs, fun hle =>
    DP.mono (clipTree_gdp_remove G (threeLevel_nonexpansive h0 h1 h2.le orgs)
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup) hnode hs) (Curve.gdp_mono hle)⟩

end ThreeLevelRemove

/-! ### Result 5: the primary and the secondary sensitivities are reached -/

section PrimarySecondary

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U] [DecidableEq U] {T : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight of the records of user `u` outside the secondary group `t`. -/
noncomputable def cellOutWeight (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ) (u : U)
    (t : T) : ℝ :=
  ∑ i ∈ univ.filter (fun i => user i = u), (G₂.records t)ᶜ.indicator w i

omit [Fintype U] in
private theorem cellWeight_nonneg (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u : U) (t : T) : 0 ≤ cellWeight user G₂ w u t :=
  Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw i) i

omit [Fintype U] in
private theorem cellOutWeight_nonneg (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u : U) (t : T) : 0 ≤ cellOutWeight user G₂ w u t :=
  Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw i) i

/-- Negating the data negates the output. -/
private theorem primaryClip_neg (user : ι → U) (w : ι → ℝ) (c₀ C₁ : ℝ) (x : ι → E) :
    primaryClip user w c₀ C₁ (fun i => -x i) = -primaryClip user w c₀ C₁ x := by
  simp only [primaryClip, clip_neg, smul_neg, Finset.sum_neg_distrib]

private theorem primaryClip_zero (user : ι → U) (w : ι → ℝ) (c₀ C₁ : ℝ) :
    primaryClip user w c₀ C₁ (fun _ => (0 : E)) = 0 := by
  simp [primaryClip]

/-- The output for data along one unit vector: record `i` is `a i • e` with
`|a i| ≤ c₀`, and each user sum is at least `-C₁`. -/
private theorem primaryClip_smul (user : ι → U) (w : ι → ℝ) {c₀ C₁ : ℝ} (hC : 0 ≤ C₁)
    {a : ι → ℝ} (ha : ∀ i, |a i| ≤ c₀)
    (hs : ∀ u, -C₁ ≤ ∑ i ∈ univ.filter (fun i => user i = u), w i * a i) {e : E}
    (he : ‖e‖ = 1) :
    primaryClip user w c₀ C₁ (fun i => a i • e) =
      (∑ u, min (∑ i ∈ univ.filter (fun i => user i = u), w i * a i) C₁) • e := by
  unfold primaryClip
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsum : ∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (a i • e) =
      (∑ i ∈ univ.filter (fun i => user i = u), w i * a i) • e := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clip_of_norm_le (by rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact ha i),
      smul_smul]
  rw [hsum, clip_smul_unit_ge hC (hs u) he]

omit [Fintype U] in
/-- The user sums of the data `c₀` on the records of `t` and `b` elsewhere. -/
private theorem userSum_cell (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ) (t : T)
    (c₀ : ℝ) (b : U → ℝ) (u : U) [DecidablePred fun i => G₂.mem i t] :
    ∑ i ∈ univ.filter (fun i => user i = u), w i * (if G₂.mem i t then c₀ else b (user i)) =
      c₀ * cellWeight user G₂ w u t + b u * cellOutWeight user G₂ w u t := by
  rw [cellWeight, cellOutWeight, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]
  by_cases h : G₂.mem i t
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_mem (show i ∈ G₂.records t from h),
      Set.indicator_of_notMem (show i ∉ (G₂.records t)ᶜ from fun h' => h' h)]
    ring
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_notMem (show i ∉ G₂.records t from h),
      Set.indicator_of_mem (show i ∈ (G₂.records t)ᶜ from h)]
    ring

/-- `‖S • e‖ = S` for `S ≥ 0`, applied to the difference of two outputs. -/
private theorem norm_sub_smul {S S' : ℝ} (h : 0 ≤ S - S') {e : E} (he : ‖e‖ = 1) :
    ‖S • e - S' • e‖ = S - S' := by
  rw [← sub_smul, norm_smul_unit h he]

/-! #### The secondary sensitivity for replace adjacency -/

/-- **Result 5, the secondary sensitivity (replace) is reached.** For `w ≥ 0`,
`c₀, C₁ ≥ 0` and a unit vector `e`, there are data `x x'` that differ only on the
records of the secondary group `t`, with
`‖primaryClip x - primaryClip x'‖ = Σ_u min (2 c₀ W_{u∩t}) (2 C₁)`. This is the bound of
`secondary_sens_replace`. The pair is `c₀ • e` on the records of `t` (zero elsewhere)
and its negation. -/
theorem secondary_sens_replace_attained (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ =
        ∑ u, min (2 * c₀ * cellWeight user G₂ w u t) (2 * C₁) := by
  classical
  set a : ι → ℝ := fun i => if G₂.mem i t then c₀ else (fun _ : U => (0 : ℝ)) (user i)
  have ha : ∀ i, |a i| ≤ c₀ := fun i => by
    by_cases h : G₂.mem i t <;> simp [a, h, abs_of_nonneg hc, hc]
  have hsum : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), w i * a i =
      c₀ * cellWeight user G₂ w u t := fun u => by
    rw [userSum_cell user G₂ w t c₀ (fun _ => 0) u, zero_mul, add_zero]
  have hW := cellWeight_nonneg user G₂ hw (t := t)
  refine ⟨fun i => a i • e, fun i => -(a i • e), fun i hi => ?_, ?_⟩
  · simp [a, hi]
  · rw [primaryClip_neg, sub_neg_eq_add, ← two_smul ℝ,
      primaryClip_smul user w hC ha (fun u => by rw [hsum u]; nlinarith [hW u]) he]
    simp_rw [hsum]
    have hS : 0 ≤ ∑ u, min (c₀ * cellWeight user G₂ w u t) C₁ :=
      Finset.sum_nonneg fun u _ => le_min (mul_nonneg hc (hW u)) hC
    rw [smul_smul, norm_smul_unit (by positivity) he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_min_of_nonneg _ _ zero_le_two, mul_assoc]

/-- **Result 5, the secondary sensitivity (replace) is the largest change.** In a
nontrivial space, `Σ_u min (2 c₀ W_{u∩t}) (2 C₁)` is the largest value of
`‖primaryClip x - primaryClip x'‖` over the data `x x'` that differ only on the records
of the secondary group `t`. -/
theorem secondary_sens_replace_isGreatest [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) :
    IsGreatest {d : ℝ | ∃ x x' : ι → E, (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
        ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ = d}
      (∑ u, min (2 * c₀ * cellWeight user G₂ w u t) (2 * C₁)) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨secondary_sens_replace_attained user G₂ hw hc hC t he, ?_⟩
  rintro d ⟨x, x', h, rfl⟩
  exact secondary_sens_replace user G₂ hw hc hC t h

/-! #### The secondary sensitivity for zero-out adjacency -/

/-- **Result 5, an exact zero-out change for each instance.** Let `V_u` be the weight of
user `u` outside the secondary group `t` (`cellOutWeight`). For `w ≥ 0`,
`c₀, C₁ ≥ 0` and a unit vector `e`, there is a zero-out pair `x x'` that differs only on
the records of `t`, with
`‖primaryClip x - primaryClip x'‖ = Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)`.
The records of `t` are `c₀ • e` in `x` and zero in `x'`; the other records of user `u`
give the user sum the offset `-min (c₀ V_u) C₁` in both data sets. -/
theorem secondary_zeroOut_attained (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i)) ∧
      (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ =
        ∑ u, min (c₀ * cellWeight user G₂ w u t)
          (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) := by
  classical
  set V := fun u => cellOutWeight user G₂ w u t
  set W := fun u => cellWeight user G₂ w u t
  have hV : ∀ u, 0 ≤ V u := fun u => cellOutWeight_nonneg user G₂ hw u t
  have hW : ∀ u, 0 ≤ W u := fun u => cellWeight_nonneg user G₂ hw u t
  -- the offset of each record outside `t`
  set r : U → ℝ := fun u => min c₀ (C₁ / V u)
  have hr0 : ∀ u, 0 ≤ r u := fun u => le_min hc (div_nonneg hC (hV u))
  have hrc : ∀ u, r u ≤ c₀ := fun u => min_le_left _ _
  have hrV : ∀ u, r u * V u = min (c₀ * V u) C₁ := fun u => by
    rcases (hV u).eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero, min_eq_left hC]
    · rw [min_mul_of_nonneg _ _ (hV u), div_mul_cancel₀ _ h.ne']
  set m : U → ℝ := fun u => min (c₀ * V u) C₁
  have hm0 : ∀ u, 0 ≤ m u := fun u => le_min (mul_nonneg hc (hV u)) hC
  have hm1 : ∀ u, m u ≤ C₁ := fun u => min_le_right _ _
  set a : ι → ℝ := fun i => if G₂.mem i t then c₀ else (fun u => -r u) (user i)
  set a' : ι → ℝ := fun i => if G₂.mem i t then 0 else (fun u => -r u) (user i)
  have ha : ∀ i, |a i| ≤ c₀ := fun i => by
    by_cases h : G₂.mem i t
    · simp [a, h, abs_of_nonneg hc]
    · simp only [a, h, ↓reduceIte, abs_neg, abs_of_nonneg (hr0 _)]; exact hrc _
  have ha' : ∀ i, |a' i| ≤ c₀ := fun i => by
    by_cases h : G₂.mem i t
    · simp [a', h, hc]
    · simp only [a', h, ↓reduceIte, abs_neg, abs_of_nonneg (hr0 _)]; exact hrc _
  have hs : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), w i * a i = c₀ * W u - m u :=
    fun u => by
      rw [userSum_cell user G₂ w t c₀ (fun u => -r u) u, neg_mul, hrV]; ring
  have hs' : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), w i * a' i = -m u :=
    fun u => by
      rw [userSum_cell user G₂ w t 0 (fun u => -r u) u, neg_mul, hrV]; ring
  refine ⟨fun i => a i • e, fun i => a' i • e, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : G₂.mem i t
    · exact Or.inr (Or.inr (by simp [a', h]))
    · exact Or.inl (by simp [a, a', h])
  · simp [a, a', hi]
  · rw [primaryClip_smul user w hC ha (fun u => by
        rw [hs u]; nlinarith [hW u, hm1 u, mul_nonneg hc (hW u)]) he,
      primaryClip_smul user w hC ha' (fun u => by rw [hs' u]; linarith [hm1 u]) he]
    simp_rw [hs, hs']
    have hterm : ∀ u, min (c₀ * W u - m u) C₁ - min (-m u) C₁ =
        min (c₀ * W u) (C₁ + m u) := fun u => by
      rw [min_eq_left (show -m u ≤ C₁ by linarith [hm0 u]), sub_neg_eq_add,
        ← min_add_add_right, sub_add_cancel]
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    exact norm_smul_unit (Finset.sum_nonneg fun u _ =>
      le_min (mul_nonneg hc (hW u)) (by linarith [hm0 u])) he

/-- **Result 5, zero-out: half of the bound is always reached.** For `w ≥ 0`,
`c₀, C₁ ≥ 0` and a unit vector `e`, there is a zero-out pair that differs only on the
records of the secondary group `t`, with
`‖primaryClip x - primaryClip x'‖ = Σ_u min (c₀ W_{u∩t}) C₁`. The pair is `c₀ • e` on
the records of `t` (zero elsewhere) against zero. -/
theorem secondary_zeroOut_attained_half (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i)) ∧
      (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ =
        ∑ u, min (c₀ * cellWeight user G₂ w u t) C₁ := by
  classical
  set a : ι → ℝ := fun i => if G₂.mem i t then c₀ else (fun _ : U => (0 : ℝ)) (user i)
  have ha : ∀ i, |a i| ≤ c₀ := fun i => by
    by_cases h : G₂.mem i t <;> simp [a, h, abs_of_nonneg hc, hc]
  have hsum : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), w i * a i =
      c₀ * cellWeight user G₂ w u t := fun u => by
    rw [userSum_cell user G₂ w t c₀ (fun _ => 0) u, zero_mul, add_zero]
  have hW := cellWeight_nonneg user G₂ hw (t := t)
  refine ⟨fun i => a i • e, fun _ => 0, fun i => Or.inr (Or.inr rfl), fun i hi => ?_, ?_⟩
  · simp [a, hi]
  · rw [primaryClip_zero, sub_zero,
      primaryClip_smul user w hC ha (fun u => by rw [hsum u]; nlinarith [hW u]) he]
    simp_rw [hsum]
    exact norm_smul_unit (Finset.sum_nonneg fun u _ => le_min (mul_nonneg hc (hW u)) hC) he

/-- **Result 5, zero-out: the bound is the largest change when the users have weight
outside the group.** Let each user `u` that meets the secondary group `t`
(`W_{u∩t} > 0`) have enough weight outside `t`: `C₁ ≤ c₀ V_u`. Then, in a nontrivial
space, the bound `Σ_u min (c₀ W_{u∩t}) (2 C₁)` of `secondary_sens_zeroOut` is the
largest value of `‖primaryClip x - primaryClip x'‖` over the zero-out pairs `x x'`
that differ only on the records of `t`. -/
theorem secondary_sens_zeroOut_isGreatest [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T)
    (hfill : ∀ u, 0 < cellWeight user G₂ w u t → C₁ ≤ c₀ * cellOutWeight user G₂ w u t) :
    IsGreatest {d : ℝ | ∃ x x' : ι → E,
        (∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i)) ∧
        (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
        ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ = d}
      (∑ u, min (c₀ * cellWeight user G₂ w u t) (2 * C₁)) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨?_, ?_⟩
  · obtain ⟨x, x', hz, h, hd⟩ := secondary_zeroOut_attained user G₂ hw hc hC t he
    refine ⟨x, x', hz, h, hd.trans (Finset.sum_congr rfl fun u _ => ?_)⟩
    rcases (cellWeight_nonneg user G₂ hw u t).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, min_eq_left (by
        linarith [le_min (mul_nonneg hc (cellOutWeight_nonneg user G₂ hw u t)) hC]),
        min_eq_left (by linarith)]
    · rw [min_eq_right (hfill u h0), two_mul]
  · rintro d ⟨x, x', hz, h, rfl⟩
    exact secondary_sens_zeroOut user G₂ hw hc hC t hz h

/-- **Result 5, zero-out: the bound is not reached on each instance.** One record, one
user, one secondary group, `w = 1`, `c₀ = 2`, `C₁ = 1`. The bound
`Σ_u min (c₀ W_{u∩t}) (2 C₁)` of `secondary_sens_zeroOut` is `2`, but each zero-out pair
changes the output by at most `1`. -/
theorem secondary_sens_zeroOut_not_attained :
    (∑ u : Unit, min (2 * cellWeight (fun _ : Unit => ()) (Grouping.ofFun fun _ : Unit => ())
        (fun _ => 1) u ()) (2 * 1) = (2 : ℝ)) ∧
      ∀ x x' : Unit → E, (∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i)) →
        ‖primaryClip (fun _ : Unit => ()) (fun _ => 1) 2 1 x -
          primaryClip (fun _ : Unit => ()) (fun _ => 1) 2 1 x'‖ ≤ 1 := by
  refine ⟨by simp [cellWeight, Grouping.records], ?_⟩
  intro x x' hz
  have hP : ∀ y : Unit → E, ‖primaryClip (fun _ : Unit => ()) (fun _ => 1) 2 1 y‖ ≤ 1 := by
    intro y
    simp only [primaryClip, Finset.univ_unique, Finset.sum_singleton]
    exact norm_clip_le zero_le_one _
  rcases hz () with h | h | h
  · have : x = x' := funext fun i => by cases i; exact h
    rw [this, sub_self, norm_zero]; exact zero_le_one
  · have : x = fun _ => 0 := funext fun i => by cases i; exact h
    rw [this, primaryClip_zero, zero_sub, norm_neg]; exact hP x'
  · have : x' = fun _ => 0 := funext fun i => by cases i; exact h
    rw [this, primaryClip_zero, sub_zero]; exact hP x

/-! #### The primary sensitivities -/

/-- The output for the data `c₀ • e` on the records of user `u₀`, zero elsewhere, when
the user fills its clip. -/
private theorem primaryClip_user (user : ι → U) {w : ι → ℝ} {c₀ C₁ : ℝ} (hc : 0 ≤ c₀)
    (hC : 0 ≤ C₁) {u₀ : U} (hfill : C₁ ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i)
    {e : E} (he : ‖e‖ = 1) :
    primaryClip user w c₀ C₁ (fun i => (if user i = u₀ then c₀ else 0) • e) = C₁ • e := by
  have ha : ∀ i, |(if user i = u₀ then c₀ else 0 : ℝ)| ≤ c₀ := fun i => by
    by_cases h : user i = u₀ <;> simp [h, abs_of_nonneg hc, hc]
  have hsum : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u),
      w i * (if user i = u₀ then c₀ else 0) =
        if u = u₀ then c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i else 0 := by
    intro u
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
    by_cases h : u = u₀
    · subst h; simp only [↓reduceIte]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp [h]
  have hpos : 0 ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i := hC.trans hfill
  rw [primaryClip_smul user w hC ha (fun u => by
    rw [hsum u]; split_ifs <;> linarith) he]
  simp_rw [hsum]
  rw [Finset.sum_eq_single u₀ (fun u _ hu => by simp [hu, hC]) (fun h => absurd
    (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  rw [min_eq_right hfill]

/-- **Result 5, the primary sensitivity (replace) is reached.** Let user `u₀` fill its
clip: `C₁ ≤ c₀ W_{u₀}`, where `W_{u₀}` is the weight of the user. For `c₀, C₁ ≥ 0` and a
unit vector `e`, there is a pair of data, adjacent for the primary grouping with replace
adjacency, whose outputs differ by exactly `2 C₁` (the bound of
`primary_sens_replace`). The pair is `c₀ • e` on the records of `u₀` and its negation. -/
theorem primary_sens_replace_attained (user : ι → U) {w : ι → ℝ} {c₀ C₁ : ℝ} (hc : 0 ≤ c₀)
    (hC : 0 ≤ C₁) {u₀ : U}
    (hfill : C₁ ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (Grouping.ofFun user).Adj (RecRel.replace (α := fun _ : ι => E)) x x' ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ = 2 * C₁ := by
  refine ⟨fun i => (if user i = u₀ then c₀ else 0) • e,
    fun i => -((if user i = u₀ then c₀ else 0) • e), ⟨u₀, fun _ => trivial, fun i hi => ?_⟩,
    ?_⟩
  · rw [Grouping.ofFun_mem] at hi
    simp [hi]
  · rw [primaryClip_neg, primaryClip_user user hc hC hfill he, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul, norm_smul_unit (by positivity) he]

/-- **Result 5, the primary sensitivity (removal) is reached.** With the conditions of
`primary_sens_replace_attained`, there is a pair of data, adjacent for the removal of a
whole user of the primary grouping, whose outputs differ by exactly `C₁` (the bound of
`primary_sens_remove`). The pair is `c₀ • e` on the records of `u₀` against zero. -/
theorem primary_sens_remove_attained (user : ι → U) {w : ι → ℝ} {c₀ C₁ : ℝ} (hc : 0 ≤ c₀)
    (hC : 0 ≤ C₁) {u₀ : U}
    (hfill : C₁ ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (Grouping.ofFun user).AdjRemove (fun _ : ι => (0 : E)) x x' ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ = C₁ := by
  refine ⟨fun i => (if user i = u₀ then c₀ else 0) • e, fun _ => 0,
    ⟨u₀, fun i hi => ?_, Or.inl fun _ _ => rfl⟩, ?_⟩
  · rw [Grouping.ofFun_mem] at hi
    simp [hi]
  · rw [primaryClip_zero, sub_zero, primaryClip_user user hc hC hfill he,
      norm_smul_unit hC he]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Result 5, the primary grouping (replace), the exact parameter.** Let `C₁ > 0`,
`c₀ ≥ 0`, and let some user `u₀` fill its clip (`C₁ ≤ c₀ W_{u₀}`). The output of
`primaryClip` plus `N(0, s² I)` is `μ`-GDP for the primary grouping with replace
adjacency if and only if `2 C₁ / s ≤ μ`. -/
theorem primary_replace_gdp_iff [Nontrivial E] (user : ι → U) {w : ι → ℝ} {c₀ C₁ : ℝ}
    (hc : 0 ≤ c₀) (hC : 0 < C₁)
    (hfill : ∃ u₀, C₁ ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP ((Grouping.ofFun user).Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (primaryClip user w c₀ C₁)) ↔
      2 * C₁ / s ≤ μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨u₀, hu₀⟩ := hfill
  obtain ⟨x, x', hadj, hd⟩ := primary_sens_replace_attained user hc hC.le hu₀ he
  exact gaussian_mechanism_gdp_iff hs (by positivity) (primary_sens_replace user w c₀ hC.le)
    ⟨x, x', hadj, by rw [dist_eq_norm, hd]⟩

/-- **Result 5, the primary grouping (removal), the exact parameter.** With the
conditions of `primary_replace_gdp_iff`: the output of `primaryClip` plus `N(0, s² I)`
is `μ`-GDP for the removal of a whole user if and only if `C₁ / s ≤ μ`. -/
theorem primary_remove_gdp_iff [Nontrivial E] (user : ι → U) {w : ι → ℝ} {c₀ C₁ : ℝ}
    (hc : 0 ≤ c₀) (hC : 0 < C₁)
    (hfill : ∃ u₀, C₁ ≤ c₀ * ∑ i ∈ univ.filter (fun i => user i = u₀), w i)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP ((Grouping.ofFun user).AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (primaryClip user w c₀ C₁)) ↔
      C₁ / s ≤ μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨u₀, hu₀⟩ := hfill
  obtain ⟨x, x', hadj, hd⟩ := primary_sens_remove_attained user hc hC.le hu₀ he
  exact gaussian_mechanism_gdp_iff hs hC (primary_sens_remove user w c₀ hC.le)
    ⟨x, x', hadj, by rw [dist_eq_norm, hd]⟩

/-- **Result 5, a secondary grouping (replace), the exact parameter.** Let `Δ > 0` be the
largest value over the secondary groups `t` of `Σ_u min (2 c₀ W_{u∩t}) (2 C₁)`, reached
by a group. The output of `primaryClip` plus `N(0, s² I)` is `μ`-GDP for the secondary
grouping `G₂` with replace adjacency if and only if `Δ / s ≤ μ`. -/
theorem secondary_replace_gdp_iff [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) {Δ : ℝ}
    (hΔ : ∀ t, ∑ u, min (2 * c₀ * cellWeight user G₂ w u t) (2 * C₁) ≤ Δ)
    (hΔt : ∃ t, ∑ u, min (2 * c₀ * cellWeight user G₂ w u t) (2 * C₁) = Δ) (hΔ0 : 0 < Δ)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G₂.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (primaryClip user w c₀ C₁)) ↔
      Δ / s ≤ μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨t, ht⟩ := hΔt
  obtain ⟨x, x', h, hd⟩ := secondary_sens_replace_attained user G₂ hw hc hC t he
  refine gaussian_mechanism_gdp_iff hs hΔ0 ?_ ⟨x, x', ⟨t, fun _ => trivial, h⟩,
    by rw [dist_eq_norm, hd, ht]⟩
  rintro y y' ⟨t', -, hout⟩
  rw [dist_eq_norm]
  exact (secondary_sens_replace user G₂ hw hc hC t' hout).trans (hΔ t')

/-- **Result 5, a secondary grouping (zero-out), the exact parameter.** Let `Δ > 0` be
the largest value over the secondary groups `t` of `Σ_u min (c₀ W_{u∩t}) (2 C₁)`,
reached by a group `t` in which each user `u` with `W_{u∩t} > 0` has enough weight
outside `t` (`C₁ ≤ c₀ V_u`). The output of `primaryClip` plus `N(0, s² I)` is `μ`-GDP
for the secondary grouping `G₂` with zero-out adjacency if and only if `Δ / s ≤ μ`. -/
theorem secondary_zeroOut_gdp_iff [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) {Δ : ℝ}
    (hΔ : ∀ t, ∑ u, min (c₀ * cellWeight user G₂ w u t) (2 * C₁) ≤ Δ)
    (hΔt : ∃ t, ∑ u, min (c₀ * cellWeight user G₂ w u t) (2 * C₁) = Δ ∧
      ∀ u, 0 < cellWeight user G₂ w u t → C₁ ≤ c₀ * cellOutWeight user G₂ w u t)
    (hΔ0 : 0 < Δ) {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G₂.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (primaryClip user w c₀ C₁)) ↔
      Δ / s ≤ μ := by
  obtain ⟨t, ht, hfill⟩ := hΔt
  obtain ⟨⟨x, x', hz, h, hd⟩, -⟩ :=
    secondary_sens_zeroOut_isGreatest (E := E) user G₂ hw hc hC t hfill
  refine gaussian_mechanism_gdp_iff hs hΔ0 ?_ ⟨x, x', ⟨t, hz, h⟩,
    by rw [dist_eq_norm, hd, ht]⟩
  rintro y y' ⟨t', hz', hout⟩
  rw [dist_eq_norm]
  exact (secondary_sens_zeroOut user G₂ hw hc hC t' hz' hout).trans (hΔ t')

end PrimarySecondary

end DPLean.Paper
