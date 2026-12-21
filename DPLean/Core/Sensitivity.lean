import DPLean.Core.Grouping

/-!
# Sensitivity and clipping

* `Sens Adj Δ f`: the function `f` changes by at most `Δ` between adjacent inputs.
  This is `Private` in a metric space, so the transfer theorem also applies to it.
* `clip C x`: the projection of `x` onto the ball of radius `C`.
* `clipSum w C x`: the weighted sum of clipped vectors, the query of DP-SGD.
* Group sensitivity of `clipSum` for replace and zero-out adjacency.
-/

open scoped NNReal

namespace DPLean

/-! ### Sensitivity as closeness in a metric space -/

/-- A pseudo-metric space is an `IndistSpace`. The parameter is a real number with
addition as the monoid operation: `close r x y ↔ dist x y ≤ r`. -/
instance instIndistSpaceDist {E : Type*} [PseudoMetricSpace E] :
    IndistSpace (Multiplicative ℝ) E where
  close r x y := dist x y ≤ Multiplicative.toAdd r
  close_refl x := by simp
  close_trans {p q x y z} h₁ h₂ := by
    have := dist_triangle x y z
    simp only [toAdd_mul]
    linarith

/-- `f` has sensitivity at most `Δ` for the adjacency relation `Adj`. -/
def Sens {D : Type*} {E : Type*} [PseudoMetricSpace E] (Adj : D → D → Prop) (Δ : ℝ)
    (f : D → E) : Prop :=
  ∀ ⦃a b : D⦄, Adj a b → dist (f a) (f b) ≤ Δ

theorem sens_iff_private {D : Type*} {E : Type*} [PseudoMetricSpace E] {Adj : D → D → Prop}
    {Δ : ℝ} {f : D → E} : Sens Adj Δ f ↔ Private Adj (Multiplicative.ofAdd Δ) f :=
  Iff.rfl

namespace Sens

variable {D : Type*} {E : Type*} [PseudoMetricSpace E] {Adj : D → D → Prop}

/-- A larger bound also holds. -/
theorem mono {Δ Δ' : ℝ} {f : D → E} (h : Sens Adj Δ f) (hΔ : Δ ≤ Δ') : Sens Adj Δ' f :=
  fun _ _ hab => (h hab).trans hΔ

/-- A `K`-Lipschitz map of the output scales the sensitivity by `K`. -/
theorem comp_lipschitz {E' : Type*} [PseudoMetricSpace E'] {Δ : ℝ} {f : D → E}
    (h : Sens Adj Δ f) {K : ℝ≥0} {g : E → E'} (hg : LipschitzWith K g) :
    Sens Adj (K * Δ) (g ∘ f) := by
  intro a b hab
  calc dist (g (f a)) (g (f b)) ≤ K * dist (f a) (f b) := hg.dist_le_mul _ _
    _ ≤ K * Δ := by gcongr; exact h hab

end Sens

/-- **Transfer of sensitivity.** If `f` has sensitivity `Δ` for `G`-adjacent data sets,
and `κ` groups cover the records on which `D` and `D'` differ, then
`dist (f D) (f D') ≤ κ * Δ`. -/
theorem Grouping.sens_transfer {ι : Type*} {U : Type*} {α : ι → Type*} {E : Type*}
    [PseudoMetricSpace E] (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {Δ : ℝ}
    {f : (∀ i, α i) → E} (hf : Sens (G.Adj r) Δ f) (us : List U) {D D' : ∀ i, α i}
    (hrel : ∀ i, r i (D i) (D' i)) (hcov : ∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) :
    dist (f D) (f D') ≤ us.length * Δ := by
  have h := G.transfer hr (sens_iff_private.mp hf) us hrel hcov
  have h' : dist (f D) (f D') ≤ Multiplicative.toAdd ((Multiplicative.ofAdd Δ) ^ us.length) := h
  simpa [toAdd_pow, nsmul_eq_mul] using h'

/-! ### Clipping -/

section Clip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clipping to radius `C`: scale `x` so that its norm is at most `C`.
`clip C x = min 1 (C / ‖x‖) • x`. The radius must be nonnegative: the lemmas that use
the meaning of clipping take `0 ≤ C` as a hypothesis. -/
noncomputable def clip (C : ℝ) (x : E) : E := (min 1 (C / ‖x‖)) • x

@[simp] theorem clip_zero (C : ℝ) : clip C (0 : E) = 0 := by simp [clip]

/-- A clipped vector has norm at most `C`. -/
theorem norm_clip_le {C : ℝ} (hC : 0 ≤ C) (x : E) : ‖clip C x‖ ≤ C := by
  unfold clip
  rw [norm_smul]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hC
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h0 : 0 ≤ min 1 (C / ‖x‖) := le_min zero_le_one (div_nonneg hC hpos.le)
    rw [Real.norm_of_nonneg h0]
    calc min 1 (C / ‖x‖) * ‖x‖ ≤ (C / ‖x‖) * ‖x‖ := by gcongr; exact min_le_right _ _
      _ = C := div_mul_cancel₀ _ hpos.ne'

/-- Clipping does not change a vector with norm at most `C`. -/
theorem clip_of_norm_le {C : ℝ} {x : E} (h : ‖x‖ ≤ C) : clip C x = x := by
  unfold clip
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : 1 ≤ C / ‖x‖ := by rw [le_div_iff₀ hpos]; linarith
    simp [min_eq_left h1]

/-- Clipping never makes a vector longer. -/
theorem norm_clip_le_norm {C : ℝ} (hC : 0 ≤ C) (x : E) : ‖clip C x‖ ≤ ‖x‖ := by
  unfold clip
  rw [norm_smul]
  have h0 : 0 ≤ min 1 (C / ‖x‖) := le_min zero_le_one (div_nonneg hC (norm_nonneg _))
  rw [Real.norm_of_nonneg h0]
  calc min 1 (C / ‖x‖) * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact min_le_left _ _
    _ = ‖x‖ := one_mul _

/-- Two clipped vectors are at distance at most `2 * C`. -/
theorem norm_clip_sub_clip_le_two {C : ℝ} (hC : 0 ≤ C) (x y : E) :
    ‖clip C x - clip C y‖ ≤ 2 * C := by
  calc ‖clip C x - clip C y‖ ≤ ‖clip C x‖ + ‖clip C y‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (norm_clip_le hC x) (norm_clip_le hC y)
    _ = 2 * C := by ring

end Clip

section ClipInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational inequality of the projection onto the ball: for `‖z‖ ≤ C`,
`⟪x - clip C x, z - clip C x⟫ ≤ 0`. -/
private theorem inner_sub_clip_le {C : ℝ} (x z : E) (hz : ‖z‖ ≤ C) :
    inner ℝ (x - clip C x) (z - clip C x) ≤ 0 := by
  by_cases hx : ‖x‖ ≤ C
  · rw [clip_of_norm_le hx]; simp
  · rw [not_le] at hx
    have hC : 0 ≤ C := (norm_nonneg z).trans hz
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt hC hx
    set t := C / ‖x‖ with ht
    have ht1 : t < 1 := by rw [ht, div_lt_one hpos]; exact hx
    have hcl : clip C x = t • x := by unfold clip; rw [min_eq_right ht1.le]
    rw [hcl]
    have e1 : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
    rw [e1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hxz : inner ℝ x z ≤ ‖x‖ * C :=
      (real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have htx : t * ‖x‖ ^ 2 = ‖x‖ * C := by rw [ht]; field_simp
    have h1t : 0 < 1 - t := by linarith
    nlinarith

/-- **Clipping is 1-Lipschitz** in an inner product space. (It is the metric
projection onto a closed ball.) This fact makes hierarchical clipping work. -/
theorem norm_clip_sub_clip_le {C : ℝ} (hC : 0 ≤ C) (x y : E) :
    ‖clip C x - clip C y‖ ≤ ‖x - y‖ := by
  set p := clip C x
  set q := clip C y
  have h1 : inner ℝ (x - p) (q - p) ≤ 0 := inner_sub_clip_le x q (norm_clip_le hC y)
  have h2 : inner ℝ (y - q) (p - q) ≤ 0 := inner_sub_clip_le y p (norm_clip_le hC x)
  have e : x - y = (x - p) - (y - q) + (p - q) := by abel
  have e2 : q - p = -(p - q) := by abel
  rw [e2, inner_neg_right] at h1
  have key : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ := by
    have hle := real_inner_le_norm (x - y) (p - q)
    rw [e, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq] at hle
    rw [← e] at hle
    linarith
  have hn := norm_nonneg (p - q)
  have hn' := norm_nonneg (x - y)
  nlinarith

theorem lipschitzWith_clip {C : ℝ} (hC : 0 ≤ C) : LipschitzWith 1 (clip C : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_eq_norm] using norm_clip_sub_clip_le hC x y

end ClipInner

/-! ### The weighted clipped sum and its group sensitivity -/

section ClipSum

variable {ι : Type*} [Fintype ι] {U : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The total weight of the records of group `u`. -/
noncomputable def Grouping.weight (G : Grouping ι U) (w : ι → ℝ) (u : U) : ℝ :=
  ∑ i, (G.records u).indicator w i

/-- The query of one DP-SGD step with record weights: `Σ_i w i • clip C (x i)`.
The weights depend only on the public structure, not on the content of the records. -/
noncomputable def clipSum (w : ι → ℝ) (C : ℝ) (x : ι → E) : E := ∑ i, w i • clip C (x i)

/-- If two data sets agree outside group `u`, the clipped sums differ by at most
`2 * C * W_u`, where `W_u` is the weight of the group. -/
theorem norm_clipSum_sub_le_replace (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hC : 0 ≤ C) (u : U) {x x' : ι → E} (h : ∀ i, ¬ G.mem i u → x i = x' i) :
    ‖clipSum w C x - clipSum w C x'‖ ≤ 2 * C * G.weight w u := by
  classical
  have hsub : clipSum w C x - clipSum w C x' = ∑ i, w i • (clip C (x i) - clip C (x' i)) := by
    simp only [clipSum, smul_sub, Finset.sum_sub_distrib]
  rw [hsub, Grouping.weight, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : G.mem i u
  · rw [Set.indicator_of_mem (by simpa using hi), norm_smul, Real.norm_of_nonneg (hw i)]
    have := norm_clip_sub_clip_le_two hC (x i) (x' i)
    nlinarith [hw i]
  · rw [Set.indicator_of_notMem (by simpa using hi), h i hi]
    simp

/-- If two data sets agree outside group `u` and are zero-out related inside it, the
clipped sums differ by at most `C * W_u`. -/
theorem norm_clipSum_sub_le_zeroOut (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hC : 0 ≤ C) (u : U) {x x' : ι → E}
    (hz : ∀ i, RecRel.zeroOut (fun _ => (0 : E)) i (x i) (x' i))
    (h : ∀ i, ¬ G.mem i u → x i = x' i) :
    ‖clipSum w C x - clipSum w C x'‖ ≤ C * G.weight w u := by
  classical
  have hsub : clipSum w C x - clipSum w C x' = ∑ i, w i • (clip C (x i) - clip C (x' i)) := by
    simp only [clipSum, smul_sub, Finset.sum_sub_distrib]
  rw [hsub, Grouping.weight, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : G.mem i u
  · rw [Set.indicator_of_mem (by simpa using hi), norm_smul, Real.norm_of_nonneg (hw i)]
    -- one of the two values is zero, or they are equal
    have hterm : ‖clip C (x i) - clip C (x' i)‖ ≤ C := by
      have hzi := hz i
      simp only [RecRel.zeroOut] at hzi
      rcases hzi with he | he | he
      · rw [he, sub_self, norm_zero]; exact hC
      · rw [he, clip_zero, zero_sub, norm_neg]; exact norm_clip_le hC _
      · rw [he, clip_zero, sub_zero]; exact norm_clip_le hC _
    nlinarith [hw i]
  · rw [Set.indicator_of_notMem (by simpa using hi), h i hi]
    simp

/-- **Group sensitivity, replace adjacency.** If each group has weight at most `W`,
the clipped sum has sensitivity `2 * C * W`. -/
theorem sens_clipSum_replace (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {C : ℝ}
    (hC : 0 ≤ C) {W : ℝ} (hW : ∀ u, G.weight w u ≤ W) :
    Sens (G.Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C * W) (clipSum w C) := by
  intro x x' hadj
  obtain ⟨u, -, h⟩ := hadj
  rw [dist_eq_norm]
  refine (norm_clipSum_sub_le_replace G hw hC u h).trans ?_
  have := hW u
  nlinarith

/-- **Group sensitivity, zero-out adjacency.** If each group has weight at most `W`,
the clipped sum has sensitivity `C * W`. -/
theorem sens_clipSum_zeroOut (G : Grouping ι U) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {C : ℝ}
    (hC : 0 ≤ C) {W : ℝ} (hW : ∀ u, G.weight w u ≤ W) :
    Sens (G.Adj (RecRel.zeroOut (fun _ : ι => (0 : E)))) (C * W) (clipSum w C) := by
  intro x x' hadj
  obtain ⟨u, hz, h⟩ := hadj
  rw [dist_eq_norm]
  refine (norm_clipSum_sub_le_zeroOut G hw hC u hz h).trans ?_
  have := hW u
  nlinarith

end ClipSum

end DPLean
