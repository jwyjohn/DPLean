import DPLean.Core.Hierarchy

/-!
# Paper, Result 5: crossed groupings have an interference problem

Source: "多重分组差分隐私", section "结果 5".

* Interference: for crossed groupings, data-dependent clipping in both directions makes
  the change of one group go outside the group. We give two exact counterexamples.
* Primary + secondary grouping: the sensitivity formulas of the paper.
* Coherence gain: the algebra of `Gain(k) = sqrt ((1 + r) / (1 + r / k))`.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace DPLean.Paper

/-! ### The interference problem -/

section Interference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- "Scale by topic, then clip by user", for one topic with two users and one record
for each user. First each record is multiplied by the topic factor
`min 1 (C₂ / ‖x_u + x_v‖)`. Then the record of each user is clipped to `C₁`. -/
noncomputable def topicThenUser (C₁ C₂ : ℝ) (xu xv : E) : E :=
  clip C₁ ((min 1 (C₂ / ‖xu + xv‖)) • xu) + clip C₁ ((min 1 (C₂ / ‖xu + xv‖)) • xv)

/-- **Interference by scaling.** With `C₁ = C₂ = 1`, user `v` has the record `e₁` and
user `u` has the record `(24/7) e₂` (`e₁`, `e₂` orthonormal). The removal of user `u`
changes the output by exactly `6/5`.

In this example each user is one record inside one topic, so the two groupings are
nested. The example shows the interference of two clip steps. It is not a statement
about all crossed groupings. -/
theorem interference_scaling {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (horth : inner ℝ e₁ e₂ = 0) :
    ‖topicThenUser 1 1 ((24 / 7 : ℝ) • e₂) e₁ - topicThenUser 1 1 0 e₁‖ = 6 / 5 := by
  -- the squared norm of a combination of the two orthonormal vectors
  have hsq : ∀ a b : ℝ, ‖a • e₂ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, real_inner_comm, horth,
      norm_smul, norm_smul, h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]
    simp [sq_abs]
  have hnorm : ∀ a b c : ℝ, 0 ≤ c → a ^ 2 + b ^ 2 = c ^ 2 → ‖a • e₂ + b • e₁‖ = c := by
    intro a b c hc habc
    exact (sq_eq_sq₀ (norm_nonneg _) hc).1 (by rw [hsq, habc])
  have hn1 : ‖(24 / 7 : ℝ) • e₂ + e₁‖ = 25 / 7 := by
    have := hnorm (24 / 7) 1 (25 / 7) (by norm_num) (by norm_num)
    rwa [one_smul] at this
  have hf1 : min 1 ((1 : ℝ) / (25 / 7)) = 7 / 25 := by norm_num
  have hc1 : clip 1 ((7 / 25 : ℝ) • (24 / 7 : ℝ) • e₂) = (7 / 25 : ℝ) • (24 / 7 : ℝ) • e₂ := by
    apply clip_of_norm_le
    rw [norm_smul, norm_smul, h2]; norm_num
  have hc2 : clip 1 ((7 / 25 : ℝ) • e₁) = (7 / 25 : ℝ) • e₁ := by
    apply clip_of_norm_le
    rw [norm_smul, h1]; norm_num
  have hc3 : clip 1 e₁ = e₁ := clip_of_norm_le h1.le
  unfold topicThenUser
  rw [hn1, hf1, hc1, hc2, zero_add, h1, div_one, min_self, one_smul, one_smul,
    clip_zero, zero_add, hc3]
  have heq : (7 / 25 : ℝ) • (24 / 7 : ℝ) • e₂ + (7 / 25 : ℝ) • e₁ - e₁ =
      (24 / 25 : ℝ) • e₂ + (-18 / 25 : ℝ) • e₁ := by
    module
  rw [heq]
  exact hnorm _ _ _ (by norm_num) (by norm_num)

/-- The change `6/5` is larger than the user radius `C₁ = 1`. A pure user-level clip
has the removal bound `C₁` (`ClipTree.norm_eval_sub_le_remove`). So the topic factor
breaks the user-level bound: the removal of `u` also changes the term of user `v`. -/
theorem interference_scaling_exceeds {e₁ e₂ : E} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (horth : inner ℝ e₁ e₂ = 0) :
    (1 : ℝ) < ‖topicThenUser 1 1 ((24 / 7 : ℝ) • e₂) e₁ - topicThenUser 1 1 0 e₁‖ := by
  rw [interference_scaling h1 h2 horth]; norm_num

/-- Selection with a cap of one record for a topic: take the first record that is
present (not null). -/
noncomputable def selectFirst (x₁ x₂ : E) : E :=
  open Classical in if x₁ ≠ 0 then x₁ else x₂

/-- **Interference by selection.** A topic has the cap of one record. The first record
is from user `u`, the second from user `v`. The removal of user `u` frees the place and
the record of `v` comes in. The output changes by `2 c₀`, not by the bound `c₀` of one
removed record. -/
theorem interference_selection {c₀ : ℝ} (hc : 0 < c₀) {a : E} (ha : ‖a‖ = c₀) :
    ‖clip c₀ (selectFirst a (-a)) - clip c₀ (selectFirst 0 (-a))‖ = 2 * c₀ := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; linarith
  have hs1 : selectFirst a (-a) = a := by simp [selectFirst, ha0]
  have hs2 : selectFirst (0 : E) (-a) = -a := by simp [selectFirst]
  rw [hs1, hs2, clip_of_norm_le ha.le, clip_of_norm_le (by rw [norm_neg]; exact ha.le),
    sub_neg_eq_add, ← two_smul ℝ a, norm_smul, ha]
  norm_num

end Interference

/-! ### Primary grouping + secondary groupings -/

section PrimarySecondary

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U] [DecidableEq U] {T : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mechanism with a primary grouping. Each record is clipped to `c₀` and gets the
weight `w i`. The sum of each user (the primary grouping, a partition) is clipped to
`C₁`. The output is the sum over the users. -/
noncomputable def primaryClip (user : ι → U) (w : ι → ℝ) (c₀ C₁ : ℝ) (x : ι → E) : E :=
  ∑ u, clip C₁ (∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (x i))

/-- The weight of the cell `u ∩ t`: the records of user `u` in the secondary group `t`. -/
noncomputable def cellWeight (user : ι → U) (G₂ : Grouping ι T) (w : ι → ℝ) (u : U) (t : T) : ℝ :=
  ∑ i ∈ univ.filter (fun i => user i = u), (G₂.records t).indicator w i

/-- If two data sets agree outside user `u₀`, the outputs differ only in the term of `u₀`. -/
private theorem primaryClip_sub_eq (user : ι → U) (w : ι → ℝ) (c₀ C₁ : ℝ) (u₀ : U)
    {x x' : ι → E} (h : ∀ i, user i ≠ u₀ → x i = x' i) :
    primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x' =
      clip C₁ (∑ i ∈ univ.filter (fun i => user i = u₀), w i • clip c₀ (x i)) -
        clip C₁ (∑ i ∈ univ.filter (fun i => user i = u₀), w i • clip c₀ (x' i)) := by
  unfold primaryClip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single u₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)
  have hs : ∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (x i) =
      ∑ i ∈ univ.filter (fun i => user i = u), w i • clip c₀ (x' i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [h i (hi.2 ▸ hu)]
  rw [hs, sub_self]

/-- The common bound of the two secondary sensitivities: each record of group `t` changes
its clipped value by at most `K`, the other records do not change. -/
private theorem secondary_aux (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ K : ℝ} (hC : 0 ≤ C₁) (t : T) {x x' : ι → E}
    (hrec : ∀ i, ‖clip c₀ (x i) - clip c₀ (x' i)‖ ≤ (G₂.records t).indicator (fun _ => K) i) :
    ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ ≤
      ∑ u, min (K * cellWeight user G₂ w u t) (2 * C₁) := by
  unfold primaryClip
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine le_min ?_ (norm_clip_sub_clip_le_two hC _ _)
  refine (norm_clip_sub_clip_le hC _ _).trans ?_
  rw [← Finset.sum_sub_distrib, cellWeight, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw i)]
  have hi' := hrec i
  by_cases hi : i ∈ G₂.records t
  · rw [Set.indicator_of_mem hi] at hi' ⊢
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left hi' (hw i)
  · rw [Set.indicator_of_notMem hi] at hi' ⊢
    have := norm_nonneg (clip c₀ (x i) - clip c₀ (x' i))
    nlinarith [hw i]

/-- **Primary sensitivity (replace).** `Δ_primary ≤ 2 C₁`. -/
theorem primary_sens_replace (user : ι → U) (w : ι → ℝ) (c₀ : ℝ) {C₁ : ℝ} (hC : 0 ≤ C₁) :
    Sens ((Grouping.ofFun user).Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C₁)
      (primaryClip user w c₀ C₁) := by
  rintro D D' ⟨u₀, -, hout⟩
  rw [dist_eq_norm, primaryClip_sub_eq user w c₀ C₁ u₀ (fun i hi => hout i hi)]
  exact norm_clip_sub_clip_le_two hC _ _

/-- **Primary sensitivity (removal of a user).** `Δ_primary ≤ C₁`. -/
theorem primary_sens_remove (user : ι → U) (w : ι → ℝ) (c₀ : ℝ) {C₁ : ℝ} (hC : 0 ≤ C₁) :
    Sens ((Grouping.ofFun user).AdjRemove (fun _ : ι => (0 : E))) C₁
      (primaryClip user w c₀ C₁) := by
  rintro D D' ⟨u₀, hout, hin⟩
  rw [dist_eq_norm, primaryClip_sub_eq user w c₀ C₁ u₀ (fun i hi => hout i hi)]
  -- the sum of the removed user is zero
  have hzero : ∀ y : ι → E, (∀ i, (Grouping.ofFun user).mem i u₀ → y i = 0) →
      clip C₁ (∑ i ∈ univ.filter (fun i => user i = u₀), w i • clip c₀ (y i)) = 0 := by
    intro y hy
    rw [Finset.sum_eq_zero (fun i hi => ?_), clip_zero]
    rw [Finset.mem_filter] at hi
    rw [hy i hi.2, clip_zero, smul_zero]
  rcases hin with h | h
  · rw [hzero D' h, sub_zero]; exact norm_clip_le hC _
  · rw [hzero D h, zero_sub, norm_neg]; exact norm_clip_le hC _

/-- **Secondary sensitivity (zero-out).** For a group `t` of a secondary grouping:
`Δ_secondary(t) ≤ Σ_u min (c₀ W_{u ∩ t}, 2 C₁)`. A user that does not meet `t` has
`W_{u ∩ t} = 0` and adds nothing. -/
theorem secondary_sens_zeroOut (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {x x' : ι → E}
    (hz : ∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i))
    (h : ∀ i, ¬ G₂.mem i t → x i = x' i) :
    ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ ≤
      ∑ u, min (c₀ * cellWeight user G₂ w u t) (2 * C₁) := by
  refine secondary_aux user G₂ hw hC t (fun i => ?_)
  by_cases hi : G₂.mem i t
  · rw [Set.indicator_of_mem (show i ∈ G₂.records t from hi)]
    have hzi := hz i
    simp only [RecRel.zeroOut] at hzi
    rcases hzi with he | he | he
    · rw [he, sub_self, norm_zero]; exact hc
    · rw [he, clip_zero, zero_sub, norm_neg]; exact norm_clip_le hc _
    · rw [he, clip_zero, sub_zero]; exact norm_clip_le hc _
  · rw [Set.indicator_of_notMem (show i ∉ G₂.records t from hi), h i hi, sub_self, norm_zero]

/-- **Secondary sensitivity (replace).**
`Δ_secondary(t) ≤ Σ_u min (2 c₀ W_{u ∩ t}, 2 C₁)`. -/
theorem secondary_sens_replace (user : ι → U) (G₂ : Grouping ι T) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {c₀ C₁ : ℝ} (hc : 0 ≤ c₀) (hC : 0 ≤ C₁) (t : T) {x x' : ι → E}
    (h : ∀ i, ¬ G₂.mem i t → x i = x' i) :
    ‖primaryClip user w c₀ C₁ x - primaryClip user w c₀ C₁ x'‖ ≤
      ∑ u, min (2 * c₀ * cellWeight user G₂ w u t) (2 * C₁) := by
  refine secondary_aux user G₂ hw hC t (fun i => ?_)
  by_cases hi : G₂.mem i t
  · rw [Set.indicator_of_mem (show i ∈ G₂.records t from hi)]
    exact norm_clip_sub_clip_le_two hc _ _
  · rw [Set.indicator_of_notMem (show i ∉ G₂.records t from hi), h i hi, sub_self, norm_zero]

end PrimarySecondary

/-! ### The coherence gain -/

section Gain

/-- The coherence gain for `k` records in a group, with noise-to-signal ratio `r`. -/
noncomputable def gain (r k : ℝ) : ℝ := Real.sqrt ((1 + r) / (1 + r / k))

/-- The gain is the ratio of the worst-case bound `k * sqrt (‖m‖² + s²)` and the
coherent norm `sqrt (k² ‖m‖² + k s²)`, with `r = s² / ‖m‖²`. -/
theorem gain_eq_ratio {M s2 k : ℝ} (hM : 0 < M) (hs : 0 ≤ s2) (hk : 0 < k) :
    k * Real.sqrt (M + s2) / Real.sqrt (k ^ 2 * M + k * s2) = gain (s2 / M) k := by
  have hkey : (1 + s2 / M) / (1 + s2 / M / k) = k ^ 2 * (M + s2) / (k ^ 2 * M + k * s2) := by
    field_simp
  rw [gain, hkey, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hk.le]

/-- With no noise part (`r = 0`) there is no gain. -/
theorem gain_zero {k : ℝ} : gain 0 k = 1 := by
  simp [gain]

/-- The gain is at least 1. -/
theorem one_le_gain {r k : ℝ} (hr : 0 ≤ r) (hk : 1 ≤ k) : 1 ≤ gain r k := by
  have hk0 : 0 < k := by linarith
  have hrk : r / k ≤ r := div_le_self hr hk
  have hpos : 0 < 1 + r / k := by positivity
  rw [gain, Real.one_le_sqrt, one_le_div hpos]
  linarith

/-- The gain is less than `sqrt k`. -/
theorem gain_lt_sqrt {r k : ℝ} (hr : 0 ≤ r) (hk : 1 < k) : gain r k < Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hpos : 0 < 1 + r / k := by positivity
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_iff₀ hpos, mul_add, mul_div_cancel₀ _ hk0.ne']
  linarith

/-- The gain grows with the ratio `r`: more spread inside the group gives more gain. -/
theorem gain_mono {r r' k : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (hk : 1 ≤ k) :
    gain r k ≤ gain r' k := by
  have hk0 : 0 < k := by linarith
  have hr' : 0 ≤ r' := hr.trans hrr
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + r) * (1 + r' / k) = ((1 + r) * (k + r')) / k := by field_simp
  have h2 : (1 + r') * (1 + r / k) = ((1 + r') * (k + r)) / k := by field_simp
  rw [h1, h2, div_le_div_iff_of_pos_right hk0]
  nlinarith

/-- The gain goes to `sqrt k` when `r` goes to infinity. -/
theorem gain_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r => gain r k) atTop (𝓝 (Real.sqrt k)) := by
  have hlim : Tendsto (fun r : ℝ => k - k * (k - 1) / (k + r)) atTop (𝓝 k) := by
    have h := tendsto_const_nhds (x := k) |>.sub
      ((tendsto_const_nhds (x := k * (k - 1))).div_atTop
        (tendsto_atTop_add_const_left atTop k tendsto_id))
    simpa using h
  have heq : (fun r : ℝ => k - k * (k - 1) / (k + r)) =ᶠ[atTop]
      (fun r => (1 + r) / (1 + r / k)) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have : 0 < k + r := by linarith
    field_simp
    ring
  exact (Real.continuous_sqrt.tendsto k).comp (hlim.congr' heq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- **The coherent norm.** Let the gradients of a group be `g_i = m + ξ_i`, where the
noise parts `ξ_i` have mean zero in the direction `m`, are pairwise uncorrelated, and
have `E ‖ξ_i‖² = s²`. Then `E ‖Σ_i g_i‖² = k² ‖m‖² + k s²`.

This is a statement about the second moment. The gain is a ratio of root-mean-square
values. It is not a bound for each realization. -/
theorem coherent_sq_norm (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (m : E)
    (ξ : Fin k → Ω → E)
    (hint : ∀ i j, Integrable (fun ω => inner ℝ (ξ i ω) (ξ j ω)) P)
    (hmint : ∀ i, Integrable (fun ω => inner ℝ m (ξ i ω)) P)
    (hmean : ∀ i, ∫ ω, inner ℝ m (ξ i ω) ∂P = 0)
    (hunc : ∀ i j, i ≠ j → ∫ ω, inner ℝ (ξ i ω) (ξ j ω) ∂P = 0)
    {s2 : ℝ} (hvar : ∀ i, ∫ ω, ‖ξ i ω‖ ^ 2 ∂P = s2) :
    ∫ ω, ‖∑ i, (m + ξ i ω)‖ ^ 2 ∂P = (k : ℝ) ^ 2 * ‖m‖ ^ 2 + k * s2 := by
  -- pointwise expansion of the squared norm
  have hpt : ∀ ω, ‖∑ i, (m + ξ i ω)‖ ^ 2 = (k : ℝ) ^ 2 * ‖m‖ ^ 2 +
      2 * k * ∑ i, inner ℝ m (ξ i ω) + ∑ i, ∑ j, inner ℝ (ξ i ω) (ξ j ω) := by
    intro ω
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, norm_add_sq_real, norm_smul, inner_smul_left,
      ← real_inner_self_eq_norm_sq (∑ i, ξ i ω), inner_sum, sum_inner]
    simp_rw [inner_sum]
    simp [mul_pow]
    ring
  simp_rw [hpt]
  have hI1 : Integrable (fun ω => 2 * (k : ℝ) * ∑ i, inner ℝ m (ξ i ω)) P :=
    (integrable_finsetSum _ fun i _ => hmint i).const_mul _
  have hI2 : Integrable (fun ω => ∑ i, ∑ j, inner ℝ (ξ i ω) (ξ j ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hI0 : Integrable (fun ω => (k : ℝ) ^ 2 * ‖m‖ ^ 2 +
      2 * (k : ℝ) * ∑ i, inner ℝ m (ξ i ω)) P := (integrable_const _).add hI1
  rw [integral_add hI0 hI2, integral_add (integrable_const _) hI1,
    integral_const, integral_const_mul, integral_finsetSum _ fun i _ => hmint i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have hdiag : ∀ i, ∫ ω, ∑ j, inner ℝ (ξ i ω) (ξ j ω) ∂P = s2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_eq_single i
      (fun j _ hj => hunc i j (Ne.symm hj)) (fun h => absurd (mem_univ _) h)]
    rw [← hvar i]
    exact integral_congr_ae (Eventually.of_forall fun ω => real_inner_self_eq_norm_sq _)
  simp [hmean, hdiag]

end Gain

end DPLean.Paper
