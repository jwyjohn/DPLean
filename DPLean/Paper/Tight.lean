import DPLean.Paper.Result1
import DPLean.Paper.Result2
import DPLean.Paper.Result4
import DPLean.Core.GaussianTight

/-!
# Paper: the Gaussian bounds of Results 1, 2 and 4 are the best possible

The files `Result1.lean`, `Result2.lean` and `Result4.lean` prove upper bounds: a
mechanism is `μ`-GDP for some explicit `μ`. This file proves that these values of `μ`
cannot be made smaller, for the Gaussian noise `N(0, s² I)` on a real inner product
space `E` of finite dimension with `E ≠ 0`.

The tool is `gaussian_mechanism_gdp_lower` (`Core/GaussianTight.lean`): one adjacent
pair at distance `Δ` forces `Δ / s ≤ μ`. Each theorem below builds such a pair.

* Result 2 (one step, zero-out adjacency), the parameter `C W / (σ C) = W / σ`:
  `prop2_one_step_lower`, `prop2_one_step_iff`, `prop2_one_step_approx_iff`.
* Result 2, the noise level: `prop2_max_noise_iff` (the noise must be at least each
  single-target noise level `W j / μ j`; this is necessary, not only sufficient).
* Result 2, replace adjacency: `prop2_one_step_replace_lower`,
  `prop2_one_step_replace_iff` (`2 W / σ`).
* Result 1 (group privacy): `prop1_record_iff`, `prop1_group_iff`, `prop1_gdp_tight`.
  The factor `k` of `prop1_gdp` is reached.
* Result 4: one clip node (`clipNode_replace_iff`, `clipNode_remove_iff`), and the
  three-level tree of the paper (`threeLevel_record_iff`, `threeLevel_user_lower`,
  `threeLevel_user_iff`, `threeLevel_org_lower`, `threeLevel_org_iff`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Paper

/-! ### Result 2: the clipped weighted sum -/

section ClipSum

variable {ι : Type*} [Fintype ι] {U : Type*} {J : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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
    rw [clip_zero, smul_zero, Set.indicator_of_notMem (by simpa using hi),
      zero_smul]

private theorem clipSum_zero (w : ι → ℝ) (C : ℝ) : clipSum w C (fun _ => (0 : E)) = 0 := by
  simp [clipSum]

/-- A unit vector of a nontrivial space. -/
private theorem exists_unit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] : ∃ e : E, ‖e‖ = 1 :=
  exists_norm_eq E zero_le_one

/-- The zero-out witness pair: `C • e` on group `u` against zero. -/
private theorem zeroOut_witness (G : Grouping ι U) (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (u : U)
    (hu : 0 ≤ G.weight w u) {e : E} (he : ‖e‖ = 1) :
    G.Adj (RecRel.zeroOut fun _ : ι => (0 : E)) (onGroup G u (C • e)) (fun _ => 0) ∧
      dist (clipSum w C (onGroup G u (C • e))) (clipSum w C (fun _ => (0 : E))) =
        C * G.weight w u := by
  classical
  refine ⟨⟨u, fun i => Or.inr (Or.inr rfl), fun i hi => by simp [onGroup, hi]⟩, ?_⟩
  have hn : ‖C • e‖ = C := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC]
  rw [clipSum_onGroup G w u hn.le, clipSum_zero, dist_zero_right, norm_smul, hn,
    Real.norm_of_nonneg hu, mul_comm]

/-- The replace witness pair: `C • e` on group `u` against `-(C • e)` on group `u`. -/
private theorem replace_witness (G : Grouping ι U) (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (u : U)
    (hu : 0 ≤ G.weight w u) {e : E} (he : ‖e‖ = 1) :
    G.Adj (RecRel.replace (α := fun _ : ι => E)) (onGroup G u (C • e))
        (onGroup G u (-(C • e))) ∧
      dist (clipSum w C (onGroup G u (C • e))) (clipSum w C (onGroup G u (-(C • e)))) =
        2 * C * G.weight w u := by
  classical
  refine ⟨⟨u, fun _ => trivial, fun i hi => by simp [onGroup, hi]⟩, ?_⟩
  have hn : ‖C • e‖ = C := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC]
  have hn' : ‖-(C • e)‖ ≤ C := by rw [norm_neg, hn]
  rw [clipSum_onGroup G w u hn.le, clipSum_onGroup G w u hn', dist_eq_norm, smul_neg,
    sub_neg_eq_add, ← two_smul ℝ, smul_smul, norm_smul, hn, Real.norm_of_nonneg (by positivity)]
  ring

/-- `C W / (σ C) = W / σ`. -/
private theorem ratio_eq {σ C : ℝ} (hC : C ≠ 0) (W : ℝ) : C * W / (σ * C) = W / σ := by
  rw [mul_comm σ C, mul_div_mul_left _ _ hC]

/-- `2 C W / (σ C) = 2 W / σ`. -/
private theorem ratio2_eq {σ C : ℝ} (hC : C ≠ 0) (W : ℝ) :
    2 * C * W / (σ * C) = 2 * W / σ := by
  rw [show 2 * C * W = C * (2 * W) by ring, ratio_eq hC]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Result 2, one step, the lower bound (zero-out adjacency).** The mechanism of
`prop2_one_step` with the Gaussian noise `N(0, (σ C)² I)`. Let group `u` have positive
weight. If the mechanism is `μ`-GDP for the grouping, then `G.weight w u / σ ≤ μ`. -/
theorem prop2_one_step_lower [Nontrivial E] (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) {w : ι → ℝ} {u : U} (hu : 0 < G.weight w u) {μ : ℝ}
    (h : DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
        (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C))) :
    G.weight w u / σ ≤ μ := by
  obtain ⟨e, he⟩ := exists_unit E
  obtain ⟨hadj, hd⟩ := zeroOut_witness G w hC.le u hu.le he
  have hne : clipSum w C (onGroup G u (C • e)) ≠ clipSum w C (fun _ => (0 : E)) := by
    intro heq
    rw [heq, dist_self] at hd
    exact (mul_pos hC hu).ne' hd.symm
  have := gaussian_mechanism_gdp_lower (mul_pos hσ hC) hadj hne h
  rwa [hd, ratio_eq hC.ne'] at this

/-- **Result 2, one step, the exact parameter (zero-out adjacency).** Let `W` be the
largest group weight, reached by a group, with `W > 0`. The mechanism of
`prop2_one_step` with the noise `N(0, (σ C)² I)` is `μ`-GDP for the grouping if and only
if `W / σ ≤ μ`. -/
theorem prop2_one_step_iff [Nontrivial E] (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : ∀ u, G.weight w u ≤ W)
    (hWu : ∃ u, G.weight w u = W) (hW0 : 0 < W) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C)) ↔
      W / σ ≤ μ := by
  obtain ⟨e, he⟩ := exists_unit E
  obtain ⟨u, hu⟩ := hWu
  obtain ⟨hadj, hd⟩ := zeroOut_witness G w hC.le u (hu ▸ hW0.le) he
  have := gaussian_mechanism_gdp_iff (mul_pos hσ hC) (mul_pos hC hW0)
    (sens_clipSum_zeroOut G hw hC.le hW) ⟨_, _, hadj, by rw [hd, hu]⟩ (μ := μ)
  rwa [ratio_eq hC.ne'] at this

/-- **Result 2, one step, the exact `δ` (zero-out adjacency).** With the same
conditions as `prop2_one_step_iff`, for `ε ≥ 0` the mechanism is `(ε, δ)`-DP for the
grouping if and only if `δ_Gauss(ε; W / σ) ≤ δ`. -/
theorem prop2_one_step_approx_iff [Nontrivial E] (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : ∀ u, G.weight w u ≤ W)
    (hWu : ∃ u, G.weight w u = W) (hW0 : 0 < W) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.approx ε δ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C)) ↔
      deltaGauss ε (W / σ) ≤ δ := by
  obtain ⟨e, he⟩ := exists_unit E
  obtain ⟨u, hu⟩ := hWu
  obtain ⟨hadj, hd⟩ := zeroOut_witness G w hC.le u (hu ▸ hW0.le) he
  have := gaussian_mechanism_approx_iff (mul_pos hσ hC) (mul_pos hC hW0)
    (sens_clipSum_zeroOut G hw hC.le hW) ⟨_, _, hadj, by rw [hd, hu]⟩ hε (δ := δ)
  rwa [ratio_eq hC.ne'] at this

/-- **Result 2, the noise level is exact.** This is the converse of `prop2_max_noise`.
Let the targets be `μ j > 0`, and let `W j > 0` be the largest group weight of grouping
`j`, reached by a group. The mechanism with the noise `N(0, (σ C)² I)` is `μ j`-GDP for
each grouping `j` if and only if `W j / μ j ≤ σ` for each `j`. So `σ` must be a common
upper bound of the single-target noise levels; this is necessary, not only sufficient.
(The index type `J` can be infinite, so this statement does not use a maximum.) -/
theorem prop2_max_noise_iff [Nontrivial E] (𝒢 : MultiGrouping ι J) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W μ : J → ℝ}
    (hW : ∀ j u, (𝒢.grouping j).weight w u ≤ W j)
    (hWu : ∀ j, ∃ u, (𝒢.grouping j).weight w u = W j) (hW0 : ∀ j, 0 < W j)
    (hμ : ∀ j, 0 < μ j) :
    (∀ j, DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (μ j))
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C))) ↔
      ∀ j, W j / μ j ≤ σ := by
  refine forall_congr' fun j => ?_
  rw [prop2_one_step_iff (𝒢.grouping j) hσ hC hw (hW j) (hWu j) (hW0 j), div_le_iff₀ hσ,
    div_le_iff₀ (hμ j), mul_comm]

/-- **Result 2, one step, the lower bound (replace adjacency).** The mechanism of
`prop2_one_step_replace` with the noise `N(0, (σ C)² I)`. Let group `u` have positive
weight. If the mechanism is `μ`-GDP for the grouping with replace adjacency, then
`2 * G.weight w u / σ ≤ μ`. The witness changes each record of `u` from `C • e` to
`-(C • e)`. -/
theorem prop2_one_step_replace_lower [Nontrivial E] (G : Grouping ι U) {σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) {w : ι → ℝ} {u : U} (hu : 0 < G.weight w u) {μ : ℝ}
    (h : DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
        (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C))) :
    2 * G.weight w u / σ ≤ μ := by
  obtain ⟨e, he⟩ := exists_unit E
  obtain ⟨hadj, hd⟩ := replace_witness G w hC.le u hu.le he
  have hne : clipSum w C (onGroup G u (C • e)) ≠ clipSum w C (onGroup G u (-(C • e))) := by
    intro heq
    rw [heq, dist_self] at hd
    have : 0 < 2 * C * G.weight w u := by positivity
    exact this.ne' hd.symm
  have := gaussian_mechanism_gdp_lower (mul_pos hσ hC) hadj hne h
  rwa [hd, ratio2_eq hC.ne'] at this

/-- **Result 2, one step, the exact parameter (replace adjacency).** Let `W > 0` be the
largest group weight, reached by a group. The mechanism of `prop2_one_step_replace`
with the noise `N(0, (σ C)² I)` is `μ`-GDP for the grouping with replace adjacency if
and only if `2 W / σ ≤ μ`. -/
theorem prop2_one_step_replace_iff [Nontrivial E] (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 < C) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : ∀ u, G.weight w u ≤ W)
    (hWu : ∃ u, G.weight w u = W) (hW0 : 0 < W) {μ : ℝ} :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum w C)) ↔
      2 * W / σ ≤ μ := by
  obtain ⟨e, he⟩ := exists_unit E
  obtain ⟨u, hu⟩ := hWu
  obtain ⟨hadj, hd⟩ := replace_witness G w hC.le u (hu ▸ hW0.le) he
  have := gaussian_mechanism_gdp_iff (mul_pos hσ hC) (by positivity : (0 : ℝ) < 2 * C * W)
    (sens_clipSum_replace G hw hC.le hW) ⟨_, _, hadj, by rw [hd, hu]⟩ (μ := μ)
  rwa [ratio2_eq hC.ne'] at this

/-! ### Result 1: the factor `k` of group privacy is reached -/

/-- With weight 1 for each record, the weight of a group is its number of records. -/
private theorem weight_one (G : Grouping ι U) (u : U) :
    G.weight (fun _ => (1 : ℝ)) u = (G.records u).ncard := by
  classical
  rw [Grouping.weight, Set.ncard_eq_toFinset_card']
  simp [Set.indicator_apply, Finset.sum_boole]

/-- In the record grouping, the weight of a group is the weight of its record. -/
private theorem weight_record (w : ι → ℝ) (u : ι) : (Grouping.record ι).weight w u = w u := by
  classical
  simp [Grouping.weight, Grouping.records, Set.indicator_apply]

/-- **Result 1, record level.** The mechanism of Result 2 with weight 1 for each record
and the noise `N(0, (σ C)² I)` is `μ`-GDP for the record grouping (zero-out adjacency)
if and only if `1 / σ ≤ μ`. -/
theorem prop1_record_iff [Nontrivial E] [Nonempty ι] {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    {μ : ℝ} :
    DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum (fun _ => 1) C)) ↔
      1 / σ ≤ μ :=
  prop2_one_step_iff (Grouping.record ι) hσ hC (fun _ => zero_le_one)
    (fun u => (weight_record _ u).le)
    ⟨Classical.arbitrary ι, weight_record _ _⟩ one_pos

/-- **Result 1, group level.** Let the largest group of `G` have exactly `k ≥ 1`
records. The same mechanism is `μ`-GDP for `G` (zero-out adjacency) if and only if
`k / σ ≤ μ`. -/
theorem prop1_group_iff [Nontrivial E] (G : Grouping ι U) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    {k : ℕ} (hk : 1 ≤ k) (hG : ∀ u, (G.records u).ncard ≤ k)
    (hGk : ∃ u, (G.records u).ncard = k) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum (fun _ => 1) C)) ↔
      (k : ℝ) / σ ≤ μ := by
  refine prop2_one_step_iff G hσ hC (fun _ => zero_le_one) (fun u => ?_) ?_
    (by exact_mod_cast hk) (μ := μ)
  · rw [weight_one]; exact_mod_cast hG u
  · obtain ⟨u, hu⟩ := hGk
    exact ⟨u, by rw [weight_one, hu]⟩

/-- **Result 1: group privacy for GDP is exact.** The same mechanism is `(1 / σ)`-GDP
for the record grouping. Proposition 1 (`prop1_gdp`) turns this into `k * (1 / σ)` for
a grouping whose groups have at most `k` records. For a grouping whose largest group
has exactly `k ≥ 1` records, `k * (1 / σ)` is the best GDP parameter: the mechanism is
`μ`-GDP for this grouping if and only if `k * (1 / σ) ≤ μ`. So the factor `k` of
Proposition 1 cannot be made smaller. -/
theorem prop1_gdp_tight [Nontrivial E] [Nonempty ι] (G : Grouping ι U) {σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) (hG : ∀ u, (G.records u).ncard ≤ k)
    (hGk : ∃ u, (G.records u).ncard = k) :
    DP ((Grouping.record ι).Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp (1 / σ))
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum (fun _ => 1) C)) ∧
      ∀ μ : ℝ, (DP (G.Adj (RecRel.zeroOut fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E (σ * C)) (σ * C) (mul_pos hσ hC)
          (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech (clipSum (fun _ => 1) C)) ↔
        (k : ℝ) * (1 / σ) ≤ μ) := by
  refine ⟨(prop1_record_iff hσ hC).2 le_rfl, fun μ => ?_⟩
  rw [mul_one_div]
  exact prop1_group_iff G hσ hC hk hG hGk

end ClipSum

/-- **The reason for the factor `k`.** The GDP curves compose exactly:
`gdp μ ^ k = gdp (k μ)` (this is `Curve.gdp_pow`). The transfer theorem multiplies the
curve of one group `k` times, so Proposition 1 gives `k μ` and loses nothing. -/
theorem prop1_gdp_pow (μ : ℝ) (k : ℕ) : Curve.gdp μ ^ k = Curve.gdp (k * μ) :=
  Curve.gdp_pow μ k

/-! ### Result 4: one clip node -/

section ClipNode

variable {ι : Type*} {U : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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

/-- Clipping commutes with the negation. -/
private theorem clip_neg (C : ℝ) (v : E) : clip C (-v) = -clip C v := by
  simp [clip, norm_neg, smul_neg]

/-- A clip tree is odd: negating the data negates the output. -/
private theorem eval_neg (x : ι → E) (t : ClipTree ι) :
    ClipTree.eval (fun j => -x j) t = -ClipTree.eval x t := by
  induction t with
  | zero => simp [ClipTree.eval]
  | leaf i => rfl
  | add s t ihs iht => simp only [ClipTree.eval, ihs, iht, neg_add]
  | scale w t ih => simp only [ClipTree.eval, ih, smul_neg]
  | clip C t ih => simp only [ClipTree.eval, ih, clip_neg]

/-- The data `x` and `-x` give outputs at distance `2 ‖eval x t‖`. -/
private theorem dist_eval_neg (x : ι → E) (t : ClipTree ι) :
    dist (ClipTree.eval x t) (ClipTree.eval (fun j => -x j) t) = 2 * ‖ClipTree.eval x t‖ := by
  rw [eval_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_two]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Result 4, one clip node, replace adjacency.** The tree `clip C (leaf i₀)` reads
one record `i₀` and clips it to radius `C > 0`. Let `i₀` be in some group of `G`. The
tree output plus `N(0, s² I)` is `μ`-GDP for `G` with replace adjacency if and only if
`2 C / s ≤ μ`. This is the parameter of `clipTree_gdp`. -/
theorem clipNode_replace_iff [Nontrivial E] (G : Grouping ι U) {i₀ : ι} {u₀ : U}
    (hmem : G.mem i₀ u₀) {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => ClipTree.eval x (ClipTree.clip C (ClipTree.leaf i₀)))) ↔
      2 * C / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hsens : Sens (G.Adj (RecRel.replace (α := fun _ : ι => E))) (2 * C)
      (fun x => ClipTree.eval x (ClipTree.clip C (ClipTree.leaf i₀))) := by
    intro x x' _
    rw [dist_eq_norm]
    exact norm_clip_sub_clip_le_two hC.le _ _
  let x : ι → E := fun j => if j = i₀ then C • e else 0
  refine gaussian_mechanism_gdp_iff hs (by positivity) hsens
    ⟨x, fun j => -x j, ⟨u₀, fun _ => trivial, fun j hj => ?_⟩, ?_⟩
  · have : j ≠ i₀ := fun h => hj (h ▸ hmem)
    simp [x, this]
  · rw [dist_eval_neg]
    simp only [ClipTree.eval, x, ↓reduceIte]
    rw [clip_of_norm_le (norm_smul_unit hC.le he).le, norm_smul_unit hC.le he]

/-- **Result 4, one clip node, removal.** The same tree. The tree output plus
`N(0, s² I)` is `μ`-GDP for whole-group removal in `G` if and only if `C / s ≤ μ`.
This is the parameter of `clipTree_gdp_remove`. -/
theorem clipNode_remove_iff [Nontrivial E] (G : Grouping ι U) {i₀ : ι} {u₀ : U}
    (hmem : G.mem i₀ u₀) {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.AdjRemove (fun _ : ι => (0 : E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => ClipTree.eval x (ClipTree.clip C (ClipTree.leaf i₀)))) ↔
      C / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hsens : Sens (G.AdjRemove (fun _ : ι => (0 : E))) C
      (fun x => ClipTree.eval x (ClipTree.clip C (ClipTree.leaf i₀))) := by
    rintro x x' ⟨u, hout, hin⟩
    simp only [ClipTree.eval]
    rw [dist_eq_norm]
    by_cases hu : G.mem i₀ u
    · rcases hin with h0 | h0
      · rw [h0 i₀ hu, clip_zero, sub_zero]; exact norm_clip_le hC.le _
      · rw [h0 i₀ hu, clip_zero, zero_sub, norm_neg]; exact norm_clip_le hC.le _
    · rw [hout i₀ hu, sub_self, norm_zero]; exact hC.le
  let x : ι → E := fun j => if j = i₀ then C • e else 0
  refine gaussian_mechanism_gdp_iff hs hC hsens
    ⟨x, fun _ => 0, ⟨u₀, fun j hj => ?_, Or.inl fun _ _ => rfl⟩, ?_⟩
  · have : j ≠ i₀ := fun h => hj (h ▸ hmem)
    simp [x, this]
  · simp only [ClipTree.eval, x, ↓reduceIte, clip_zero, dist_zero_right]
    rw [clip_of_norm_le (norm_smul_unit hC.le he).le, norm_smul_unit hC.le he]

end ClipNode

/-! ### Result 4: the three-level tree -/

section ThreeLevel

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

/-- The record witness: `‖eval x tree‖ = C₀` for the data `C₀ • e` on record `i`. -/
private theorem norm_eval_record {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h01 : C₀ ≤ C₁)
    (h12 : C₁ ≤ C₂) {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    {i : ι} (hi : i ∈ recs) {e : E} (he : ‖e‖ = 1) [DecidableEq ι] :
    ‖eval (fun j => if j = i then C₀ • e else 0) (threeLevel C₀ C₁ C₂ orgs)‖ = C₀ := by
  set x : ι → E := fun j => if j = i then C₀ • e else 0
  have hx : ∀ j, j ≠ i → x j = 0 := fun j hj => by simp [x, hj]
  rw [eval_tree_user hnodup hu hr fun j hj => hx j fun h => hj (h ▸ hi)]
  have hro : (ClipTree.clip C₁ (uNode C₀ recs)).ReadsOnce :=
    isSub_readsOnce ((isSub_user_org (C₂ := C₂) hr).trans (isSub_org_tree hu))
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup)
  have hrec : eval x (uNode C₀ recs) = eval x (ClipTree.clip C₀ (ClipTree.leaf i)) :=
    eval_sum_eq_of_mem (ts := recs.map fun i => ClipTree.clip C₀ (ClipTree.leaf i)) hro
      (List.mem_map.mpr ⟨i, hi, rfl⟩) fun j hj => hx j fun h => hj (by simp [leaves, h])
  have hn := norm_smul_unit h0 he
  rw [hrec]
  simp only [eval, x, ↓reduceIte]
  rw [clip_of_norm_le hn.le, clip_of_norm_le (hn.le.trans h01),
    clip_of_norm_le (hn.le.trans (h01.trans h12)), hn]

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

/-- The lower bound from the pair `x` and `-x`, for a tree with Gaussian noise. -/
private theorem tree_lower {U : Type*} (G : Grouping ι U) (t : ClipTree ι) {u : U}
    {x : ι → E} (hx : ∀ j, ¬ G.mem j u → x j = 0) (hpos : 0 < ‖eval x t‖) {s : ℝ}
    (hs : 0 < s) {μ : ℝ}
    (h : DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x t))) :
    2 * ‖eval x t‖ / s ≤ μ := by
  have hadj : G.Adj (RecRel.replace (α := fun _ : ι => E)) x (fun j => -x j) :=
    ⟨u, fun _ => trivial, fun j hj => by show x j = -x j; rw [hx j hj, neg_zero]⟩
  have hd := dist_eval_neg x t
  have hne : eval x t ≠ eval (fun j => -x j) t := by
    intro heq
    have h2 : dist (eval x t) (eval (fun j => -x j) t) = 0 := by rw [heq, dist_self]
    rw [hd] at h2
    linarith
  have := gaussian_mechanism_gdp_lower hs hadj hne h
  rwa [hd] at this

/-- **Result 4, record level, the exact parameter.** The three-level tree of the paper
with radii `0 < C₀ ≤ C₁ ≤ C₂`, where each record of `ι` appears exactly once in the
tree. The tree output plus `N(0, s² I)` is `μ`-GDP for the record grouping with replace
adjacency if and only if `2 C₀ / s ≤ μ`. The upper bound is `clipTree_gdp`; the
witness changes one record from `C₀ • e` to `-(C₀ • e)`. -/
theorem threeLevel_record_iff [Nontrivial E] [Nonempty ι] {C₀ C₁ C₂ : ℝ} (h0 : 0 < C₀)
    (h01 : C₀ ≤ C₁) (h12 : C₁ ≤ C₂) {orgs : List (List (List ι))}
    (hnodup : orgs.flatten.flatten.Nodup) (hall : ∀ i : ι, i ∈ orgs.flatten.flatten)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => eval x (threeLevel C₀ C₁ C₂ orgs))) ↔
      2 * C₀ / s ≤ μ := by
  classical
  -- each record lies in a record node of the tree
  have hloc : ∀ i : ι, ∃ users ∈ orgs, ∃ recs ∈ users, i ∈ recs := by
    intro i
    obtain ⟨recs, hrecs, hi⟩ := List.mem_flatten.mp (hall i)
    obtain ⟨users, hu, hr⟩ := List.mem_flatten.mp hrecs
    exact ⟨users, hu, recs, hr, hi⟩
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨users, hu, recs, hr, hi⟩ := hloc (Classical.arbitrary ι)
    have hn := norm_eval_record h0.le h01 h12 hnodup hu hr hi he
    have := tree_lower (Grouping.record ι) (threeLevel C₀ C₁ C₂ orgs)
      (u := Classical.arbitrary ι)
      (x := fun j => if j = Classical.arbitrary ι then C₀ • e else 0)
      (fun j hj => by rw [Grouping.record_mem] at hj; simp [hj]) (by rw [hn]; exact h0) hs h
    rwa [hn] at this
  · intro hle
    refine DP.mono (clipTree_gdp (Grouping.record ι)
      (threeLevel_nonexpansive h0.le (h0.le.trans h01) (h0.le.trans (h01.trans h12)) orgs)
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup) (fun u => ?_) hs) (Curve.gdp_mono hle)
    obtain ⟨users, hu, recs, hr, hi⟩ := hloc u
    exact ⟨C₀, ClipTree.leaf u, le_rfl,
      (isSub_rec_user hi).trans ((isSub_user_org hr).trans (isSub_org_tree hu)),
      fun i hi' => by simp [leaves, show i = u from hi']⟩

/-- **Result 4, user level, the lower bound.** The three-level tree with radii
`0 < C₁ ≤ C₂` and `C₀ ≥ 0`. Let the user `recs` have enough records to fill its clip:
`C₁ ≤ |recs| C₀`. Let group `u` of `G` contain the records of this user. If the tree
output plus `N(0, s² I)` is `μ`-GDP for `G` with replace adjacency, then
`2 C₁ / s ≤ μ`. The witness sets each record of the user to `C₀ • e`, then to
`-(C₀ • e)`. -/
theorem threeLevel_user_lower [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 < C₁) (h12 : C₁ ≤ C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    (hC : C₁ ≤ (recs.length : ℝ) * C₀) (hG : ∀ j ∈ recs, G.mem j u)
    {s : ℝ} (hs : 0 < s) {μ : ℝ}
    (h : DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x (threeLevel C₀ C₁ C₂ orgs)))) :
    2 * C₁ / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hn := norm_eval_user h0 h1.le hC h12 hnodup hu hr he
  have := tree_lower G (threeLevel C₀ C₁ C₂ orgs) (u := u)
    (x := fun j => if j ∈ recs then C₀ • e else 0)
    (fun j hj => by simp only [ite_eq_right_iff]; exact fun hm => absurd (hG j hm) hj)
    (by rw [hn]; exact h1) hs h
  rwa [hn] at this

/-- **Result 4, user level, the exact parameter.** With the conditions of
`threeLevel_user_lower`, and the condition of `clipTree_gdp` for radius `C₁` (each group
of `G` lies inside a clip node of radius at most `C₁`): the tree output plus
`N(0, s² I)` is `μ`-GDP for `G` with replace adjacency if and only if `2 C₁ / s ≤ μ`. -/
theorem threeLevel_user_iff [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 < C₁) (h12 : C₁ ≤ C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs) {recs : List ι} (hr : recs ∈ users)
    (hC : C₁ ≤ (recs.length : ℝ) * C₀) (hG : ∀ j ∈ recs, G.mem j u)
    (hnode : ∀ u, ∃ (C' : ℝ) (t : ClipTree ι), C' ≤ C₁ ∧
      IsSub (ClipTree.clip C' t) (threeLevel C₀ C₁ C₂ orgs) ∧ ∀ i, G.mem i u → i ∈ t.leaves)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => eval x (threeLevel C₀ C₁ C₂ orgs))) ↔
      2 * C₁ / s ≤ μ :=
  ⟨threeLevel_user_lower G h0 h1 h12 hnodup hu hr hC hG hs, fun hle =>
    DP.mono (clipTree_gdp G (threeLevel_nonexpansive h0 h1.le (h1.le.trans h12) orgs)
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup) hnode hs) (Curve.gdp_mono hle)⟩

/-- **Result 4, organization level, the lower bound.** The three-level tree with radii
`C₀, C₁ ≥ 0` and `C₂ > 0`. Let the clipped user sums of the organization `users` fill
its clip: `C₂ ≤ Σ_users min (|recs| C₀) C₁`. Let group `u` of `G` contain the records
of this organization. If the tree output plus `N(0, s² I)` is `μ`-GDP for `G` with
replace adjacency, then `2 C₂ / s ≤ μ`. -/
theorem threeLevel_org_lower [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 < C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs)
    (hC : C₂ ≤ (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum)
    (hG : ∀ j ∈ users.flatten, G.mem j u) {s : ℝ} (hs : 0 < s) {μ : ℝ}
    (h : DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
        (fun x => eval x (threeLevel C₀ C₁ C₂ orgs)))) :
    2 * C₂ / s ≤ μ := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hn := norm_eval_org h0 h1 h2.le hC hnodup hu he
  have := tree_lower G (threeLevel C₀ C₁ C₂ orgs) (u := u)
    (x := fun j => if j ∈ users.flatten then C₀ • e else 0)
    (fun j hj => by simp only [ite_eq_right_iff]; exact fun hm => absurd (hG j hm) hj)
    (by rw [hn]; exact h2) hs h
  rwa [hn] at this

/-- **Result 4, organization level, the exact parameter.** With the conditions of
`threeLevel_org_lower`, and the condition of `clipTree_gdp` for radius `C₂`: the tree
output plus `N(0, s² I)` is `μ`-GDP for `G` with replace adjacency if and only if
`2 C₂ / s ≤ μ`. -/
theorem threeLevel_org_iff [Nontrivial E] {U : Type*} (G : Grouping ι U) {u : U}
    {C₀ C₁ C₂ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) (h2 : 0 < C₂)
    {orgs : List (List (List ι))} (hnodup : orgs.flatten.flatten.Nodup)
    {users : List (List ι)} (hu : users ∈ orgs)
    (hC : C₂ ≤ (users.map fun recs => min ((recs.length : ℝ) * C₀) C₁).sum)
    (hG : ∀ j ∈ users.flatten, G.mem j u)
    (hnode : ∀ u, ∃ (C' : ℝ) (t : ClipTree ι), C' ≤ C₂ ∧
      IsSub (ClipTree.clip C' t) (threeLevel C₀ C₁ C₂ orgs) ∧ ∀ i, G.mem i u → i ∈ t.leaves)
    {s : ℝ} (hs : 0 < s) {μ : ℝ} :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => E))) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E s) s hs (isoGaussian_isGDPNoise hs)).mech
          (fun x => eval x (threeLevel C₀ C₁ C₂ orgs))) ↔
      2 * C₂ / s ≤ μ :=
  ⟨threeLevel_org_lower G h0 h1 h2 hnodup hu hC hG hs, fun hle =>
    DP.mono (clipTree_gdp G (threeLevel_nonexpansive h0 h1 h2.le orgs)
      (threeLevel_readsOnce C₀ C₁ C₂ hnodup) hnode hs) (Curve.gdp_mono hle)⟩

end ThreeLevel

end DPLean.Paper
