import DPLean.Paper.Tight2

/-!
# Paper, Result 5: the exact secondary sensitivity for whole-group removal

`secondary_sens_zeroOut` (`Result5.lean`) bounds the change of `primaryClip` for zero-out
pairs of a secondary group `t` by `Σ_u min (c₀ W_{u∩t}) (2 C₁)`. This bound is not exact
on each instance (`secondary_sens_zeroOut_not_attained`).

Here the adjacency is the removal of a whole secondary group `t` (`Grouping.AdjRemove`):
all records of `t` are zero in one of the two data sets, and the other records are
equal. Let `W_{u∩t}` be the weight of the records of user `u` in `t` (`cellWeight`) and
`V_u` the weight of the records of user `u` outside `t` (`cellOutWeight`). For each user,
with `a` the weighted sum of the clipped records of `u` in `t` and `o` the weighted sum
of its other clipped records:

* `‖clip (a + o) - clip o‖ ≤ ‖a‖ ≤ c₀ W_{u∩t}` (the clip is `1`-Lipschitz);
* `‖clip (a + o) - clip o‖ ≤ C₁ + ‖clip o‖ ≤ C₁ + min (c₀ V_u) C₁`.

So the change is at most `Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)`
(`secondary_sens_remove`).

* `secondary_sens_remove_isGreatest`: for nonnegative weights, `c₀, C₁ ≥ 0` and a
  nontrivial space `E`, each fixed secondary group `t` has a removal pair that reaches
  the bound. There is no fill hypothesis. (In a zero-dimensional space the change is
  always `0`, so nontriviality is needed.)
* `secondary_sens_remove_le_zeroOut`, `secondary_sens_remove_lt_zeroOut_example`: for a
  fixed grouping and fixed weights the bound is at most the zero-out bound, and it is
  strictly smaller in one instance. The size of the gain depends on `W` and `V_u`.
* `secondary_remove_gdp_iff`: in a finite-dimensional nontrivial space, if the largest
  value `Δ` of the bound over the groups is positive and a group reaches it, and
  `s > 0`, the Gaussian mechanism is `μ`-GDP for whole-group removal if and only if
  `Δ / s ≤ μ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

/-! ### Result 5, secondary grouping, whole-group removal -/

section PrimarySecondaryRemove

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U] [DecidableEq U] {T : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! #### Helpers (copies of private helpers of `Tight2.lean`) -/

private theorem rm_norm_smul_unit {C : ℝ} (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) :
    ‖C • e‖ = C := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC]

private theorem rm_clip_smul_unit {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) {e : E}
    (he : ‖e‖ = 1) : clip C (c • e) = min c C • e := by
  by_cases hcC : c ≤ C
  · rw [clip_of_norm_le (by rw [rm_norm_smul_unit hc he]; exact hcC), min_eq_left hcC]
  · rw [not_le] at hcC
    have hc0 : 0 < c := hC.trans_lt hcC
    unfold clip
    rw [rm_norm_smul_unit hc he, min_eq_right (by rw [div_le_one hc0]; exact hcC.le),
      min_eq_right hcC.le, smul_smul, div_mul_cancel₀ _ hc0.ne']

private theorem rm_clip_smul_unit_ge {a C : ℝ} (hC : 0 ≤ C) (ha : -C ≤ a) {e : E}
    (he : ‖e‖ = 1) : clip C (a • e) = min a C • e := by
  rcases le_or_gt 0 a with h | h
  · exact rm_clip_smul_unit h hC he
  · rw [clip_of_norm_le, min_eq_left (h.le.trans hC)]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_neg h]
    linarith

omit [Fintype U] in
private theorem rm_cellWeight_nonneg (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u : U) (t : T) : 0 ≤ cellWeight user G₂ w u t :=
  Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw i) i

omit [Fintype U] in
private theorem rm_cellOutWeight_nonneg (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (u : U) (t : T) : 0 ≤ cellOutWeight user G₂ w u t :=
  Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun i _ => hw i) i

/-- The output for data along one unit vector. -/
private theorem rm_primaryClip_smul (user : ι → U) (w : ι → ℝ) {c₀ C₁ : ℝ} (hC : 0 ≤ C₁)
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
  rw [hsum, rm_clip_smul_unit_ge hC (hs u) he]

omit [Fintype U] in
private theorem rm_userSum_cell (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ) (t : T)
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

omit [Fintype U] in
/-- The bound for one user, when the records of `t` are zero in `x'`. -/
private theorem rm_user_term (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) (u : U)
    {x x' : ι → E} (hout : ∀ i, ¬ G₂.mem i t → x i = x' i)
    (hin : ∀ i, G₂.mem i t → x' i = 0) :
    ‖clip C₁ (∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (x i)) -
        clip C₁ (∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (x' i))‖ ≤
      min (c₀ * cellWeight user G₂ w u t)
        (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) := by
  refine le_min ?_ ?_
  · -- the clip is `1`-Lipschitz, and only the records of `t` change
    refine (norm_clip_sub_clip_le hC _ _).trans ?_
    rw [← Finset.sum_sub_distrib, cellWeight, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
    by_cases hi : G₂.mem i t
    · rw [Set.indicator_of_mem (show i ∈ G₂.records t from hi), hin i hi, clip_zero,
        sub_zero, mul_comm c₀]
      exact mul_le_mul_of_nonneg_left (norm_clip_le hc _) (hw i)
    · rw [Set.indicator_of_notMem (show i ∉ G₂.records t from hi), hout i hi, sub_self,
        norm_zero, mul_zero, mul_zero]
  · -- the two clipped sums have norms at most `C₁` and `min (c₀ V_u) C₁`
    refine (norm_sub_le _ _).trans (add_le_add (norm_clip_le hC _) (le_min ?_
      (norm_clip_le hC _)))
    refine (norm_clip_le_norm hC _).trans ?_
    rw [cellOutWeight, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw i)]
    by_cases hi : G₂.mem i t
    · rw [Set.indicator_of_notMem (show i ∉ (G₂.records t)ᶜ from fun h => h hi), hin i hi,
        clip_zero, norm_zero, mul_zero, mul_zero]
    · rw [Set.indicator_of_mem (show i ∈ (G₂.records t)ᶜ from hi), mul_comm c₀]
      exact mul_le_mul_of_nonneg_left (norm_clip_le hc _) (hw i)

/-! #### The upper bound -/

/-- **Result 5, secondary sensitivity for whole-group removal.** Let `w ≥ 0`,
`c₀, C₁ ≥ 0`, and let `x x'` agree outside the secondary group `t`, with all records of
`t` zero in `x'` or all zero in `x`. Then
`‖primaryClip x - primaryClip x'‖ ≤ Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)`. -/
theorem secondary_sens_remove (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {x x' : ι → E}
    (hout : ∀ i, ¬ G₂.mem i t → x i = x' i)
    (hin : (∀ i, G₂.mem i t → x' i = 0) ∨ (∀ i, G₂.mem i t → x i = 0)) :
    ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ ≤
      ∑ u, min (c₀ * cellWeight user G₂ w u t)
        (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) := by
  unfold primaryClip
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rcases hin with h | h
  · exact rm_user_term user G₂ hw hc hC t u hout h
  · rw [norm_sub_rev]
    exact rm_user_term user G₂ hw hc hC t u (fun i hi => (hout i hi).symm) h

/-- **Result 5, secondary sensitivity for whole-group removal, `Sens` form.** If `Δ` is at
least the bound of `secondary_sens_remove` for each secondary group, then `primaryClip`
has sensitivity at most `Δ` for the removal of a whole secondary group. -/
theorem secondary_sens_remove_sens (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) {Δ : ℝ}
    (hΔ : ∀ t, ∑ u, min (c₀ * cellWeight user G₂ w u t)
      (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) ≤ Δ) :
    Sens (G₂.AdjRemove fun _ : ι => (0 : E)) Δ (primaryClip user w c₀ C₁) := by
  rintro x x' ⟨t, hout, hin⟩
  rw [dist_eq_norm]
  exact (secondary_sens_remove user G₂ hw hc hC t hout hin).trans (hΔ t)

/-! #### Comparison with the zero-out bound -/

/-- **The removal bound is at most the zero-out bound.** For all data and parameters:
`Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁) ≤ Σ_u min (c₀ W_{u∩t}) (2 C₁)`. -/
theorem secondary_sens_remove_le_zeroOut (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ)
    (c₀ C₁ : ℝ) (t : T) :
    ∑ u, min (c₀ * cellWeight user G₂ w u t)
        (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) ≤
      ∑ u, min (c₀ * cellWeight user G₂ w u t) (2 * C₁) :=
  Finset.sum_le_sum fun u _ =>
    min_le_min_left _ (by linarith [min_le_right (c₀ * cellOutWeight user G₂ w u t) C₁])

/-- **The removal bound can be strictly smaller.** One record, one user, one secondary
group, `w = 1`, `c₀ = 2`, `C₁ = 1`. The removal bound is `1`, the zero-out bound is `2`. -/
theorem secondary_sens_remove_lt_zeroOut_example :
    (∑ u : Unit, min (2 * cellWeight (fun _ : Unit => ()) (Grouping.ofFun fun _ : Unit => ())
        (fun _ => 1) u ()) (1 + min (2 * cellOutWeight (fun _ : Unit => ())
          (Grouping.ofFun fun _ : Unit => ()) (fun _ => 1) u ()) 1) = (1 : ℝ)) ∧
      (∑ u : Unit, min (2 * cellWeight (fun _ : Unit => ()) (Grouping.ofFun fun _ : Unit => ())
        (fun _ => 1) u ()) (2 * 1) = (2 : ℝ)) := by
  refine ⟨?_, ?_⟩ <;> norm_num [cellWeight, cellOutWeight, Grouping.records]

/-! #### The bound is exact on every instance -/

/-- **The removal bound is reached.** For `w ≥ 0`, `c₀, C₁ ≥ 0` and a unit vector `e`,
there is a pair `x x'` that agree outside the secondary group `t`, with all records of
`t` zero in `x'`, and with
`‖primaryClip x - primaryClip x'‖ = Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)`.
The records of `t` are `c₀ • e` in `x`; the other records of user `u` give the user sum
the offset `-min (c₀ V_u) C₁` in both data sets. -/
theorem secondary_remove_attained (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {e : E}
    (he : ‖e‖ = 1) :
    ∃ x x' : ι → E, (∀ i, ¬ G₂.mem i t → x i = x' i) ∧ (∀ i, G₂.mem i t → x' i = 0) ∧
      ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ =
        ∑ u, min (c₀ * cellWeight user G₂ w u t)
          (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) := by
  classical
  set V := fun u => cellOutWeight user G₂ w u t
  set W := fun u => cellWeight user G₂ w u t
  have hV : ∀ u, 0 ≤ V u := fun u => rm_cellOutWeight_nonneg user G₂ hw u t
  have hW : ∀ u, 0 ≤ W u := fun u => rm_cellWeight_nonneg user G₂ hw u t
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
      rw [rm_userSum_cell user G₂ w t c₀ (fun u => -r u) u, neg_mul, hrV]; ring
  have hs' : ∀ u, ∑ i ∈ univ.filter (fun i => user i = u), w i * a' i = -m u :=
    fun u => by
      rw [rm_userSum_cell user G₂ w t 0 (fun u => -r u) u, neg_mul, hrV]; ring
  refine ⟨fun i => a i • e, fun i => a' i • e, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp [a, a', hi]
  · simp [a', hi]
  · rw [rm_primaryClip_smul user w hC ha (fun u => by
        rw [hs u]; nlinarith [hW u, hm1 u, mul_nonneg hc (hW u)]) he,
      rm_primaryClip_smul user w hC ha' (fun u => by rw [hs' u]; linarith [hm1 u]) he]
    simp_rw [hs, hs']
    have hterm : ∀ u, min (c₀ * W u - m u) C₁ - min (-m u) C₁ =
        min (c₀ * W u) (C₁ + m u) := fun u => by
      rw [min_eq_left (show -m u ≤ C₁ by linarith [hm0 u]), sub_neg_eq_add,
        ← min_add_add_right, sub_add_cancel]
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    simp_rw [hterm]
    exact rm_norm_smul_unit (Finset.sum_nonneg fun u _ =>
      le_min (mul_nonneg hc (hW u)) (by linarith [hm0 u])) he

/-- **The removal bound is the largest change, on every instance.** In a nontrivial
space, for `w ≥ 0` and `c₀, C₁ ≥ 0`, the bound
`Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)` is the largest value of
`‖primaryClip x - primaryClip x'‖` over the pairs `x x'` that agree outside the secondary
group `t` and have all records of `t` zero in `x'` or all zero in `x`. -/
theorem secondary_sens_remove_isGreatest [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) :
    IsGreatest {d : ℝ | ∃ x x' : ι → E, (∀ i, ¬ G₂.mem i t → x i = x' i) ∧
        ((∀ i, G₂.mem i t → x' i = 0) ∨ (∀ i, G₂.mem i t → x i = 0)) ∧
        ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ = d}
      (∑ u, min (c₀ * cellWeight user G₂ w u t)
        (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁)) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨?_, ?_⟩
  · obtain ⟨x, x', hout, hin, hd⟩ := secondary_remove_attained user G₂ hw hc hC t he
    exact ⟨x, x', hout, Or.inl hin, hd⟩
  · rintro d ⟨x, x', hout, hin, rfl⟩
    exact secondary_sens_remove user G₂ hw hc hC t hout hin

/-! #### Two readable special cases of one term -/

omit [Fintype U] in
/-- **A user with no records outside the group.** If `V_u = 0` (and `C₁ ≥ 0`), the term
of user `u` is `min (c₀ W_{u∩t}) C₁`. -/
theorem secondary_remove_term_of_out_eq_zero (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ)
    (c₀ : ℝ) {C₁ : ℝ} (hC : 0 ≤ C₁) (u : U) (t : T)
    (hV : cellOutWeight user G₂ w u t = 0) :
    min (c₀ * cellWeight user G₂ w u t) (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) =
      min (c₀ * cellWeight user G₂ w u t) C₁ := by
  rw [hV, mul_zero, min_eq_left hC, add_zero]

omit [Fintype U] in
/-- **A user with enough weight outside the group.** If `C₁ ≤ c₀ V_u`, the term of user
`u` is `min (c₀ W_{u∩t}) (2 C₁)`, the term of the zero-out bound. -/
theorem secondary_remove_term_of_le_out (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ)
    (c₀ C₁ : ℝ) (u : U) (t : T) (hV : C₁ ≤ c₀ * cellOutWeight user G₂ w u t) :
    min (c₀ * cellWeight user G₂ w u t) (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) =
      min (c₀ * cellWeight user G₂ w u t) (2 * C₁) := by
  rw [min_eq_right hV, two_mul]

/-! #### The exact Gaussian parameter -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Result 5, a secondary grouping (whole-group removal), the exact parameter.** Let
`w ≥ 0`, `c₀, C₁ ≥ 0`, and let `Δ > 0` be the largest value over the secondary groups `t`
of `Σ_u min (c₀ W_{u∩t}) (C₁ + min (c₀ V_u) C₁)`, reached by a group. The output of
`primaryClip` plus `N(0, s² I)` is `μ`-GDP for the removal of a whole group of `G₂` if
and only if `Δ / s ≤ μ`. There is no condition on the data. -/
theorem secondary_remove_gdp_iff [Nontrivial E] (user : ι → U) (G₂ : Grouping ι T)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) {Δ : ℝ}
    (hΔ : ∀ t, ∑ u, min (c₀ * cellWeight user G₂ w u t)
      (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) ≤ Δ)
    (hΔt : ∃ t, ∑ u, min (c₀ * cellWeight user G₂ w u t)
      (C₁ + min (c₀ * cellOutWeight user G₂ w u t) C₁) = Δ)
    (hΔ0 : 0 < Δ) {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G₂.AdjRemove fun _ : ι => (0 : E)) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (primaryClip user w c₀ C₁)) ↔
      Δ / s ≤ μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨t, ht⟩ := hΔt
  obtain ⟨x, x', hout, hin, hd⟩ := secondary_remove_attained user G₂ hw hc hC t he
  exact gaussian_mechanism_gdp_iff hs hΔ0 (secondary_sens_remove_sens user G₂ hw hc hC hΔ)
    ⟨x, x', ⟨t, hout, Or.inl hin⟩, by rw [dist_eq_norm, hd, ht]⟩

end PrimarySecondaryRemove

end DPLean.Paper
