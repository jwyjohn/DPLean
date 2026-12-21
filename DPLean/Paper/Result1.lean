import DPLean.Core.Grouping
import DPLean.Core.Sensitivity

/-!
# Paper, Result 1: implications are set by cover numbers

Source: "多重分组差分隐私", section "结果 1：蕴含关系由覆盖数决定".

* Proposition 1 (transfer) for pure DP, `(ε, δ)`-DP and GDP.
* Corollary: the weighted set-cover bound for several groupings.
* Nested groupings and the redundancy criterion.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean.Paper

variable {ι : Type*} {U : Type*} {α : ι → Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- **Proposition 1, pure DP.** If `M` is `ε`-DP for `G`-adjacent data sets and `κ`
groups cover the records that differ, then `M D` and `M D'` are `κ ε`-close. -/
theorem prop1_pure (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {ε : ℝ}
    {M : (∀ i, α i) → Measure Ω} (hM : DP (G.Adj r) (Curve.pureDP ε) M) (us : List U)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) :
    Indist (Curve.pureDP (us.length * ε)) (M D) (M D') := by
  have h := G.transfer hr hM us hrel hcov
  rw [Curve.pureDP_pow] at h
  exact h

/-- **Proposition 1, `(ε, δ)`-DP (exact form).** With cover number `κ` the result is
`(κ ε, δ * Σ_{i<κ} e^{iε})`. -/
theorem prop1_approx (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {ε : ℝ} {δ : ℝ≥0∞}
    {M : (∀ i, α i) → Measure Ω} (hM : DP (G.Adj r) (Curve.approx ε δ) M) (us : List U)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) :
    Indist (Curve.approx (us.length * ε)
      (δ * ∑ i ∈ Finset.range us.length, ENNReal.ofReal (Real.exp (i * ε)))) (M D) (M D') := by
  have h := G.transfer hr hM us hrel hcov
  rw [Curve.approx_pow] at h
  exact h

/-- **Proposition 1, `(ε, δ)`-DP (closed form of the paper).** For `ε > 0` the result
is `(κ ε, δ (e^{κε} - 1) / (e^ε - 1))`. -/
theorem prop1_approx_closed (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {ε : ℝ}
    (hε : 0 < ε) {δ : ℝ} (hδ : 0 ≤ δ) {M : (∀ i, α i) → Measure Ω}
    (hM : DP (G.Adj r) (Curve.approx ε (ENNReal.ofReal δ)) M) (us : List U)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) :
    Indist (Curve.approx (us.length * ε)
      (ENNReal.ofReal (δ * (Real.exp (us.length * ε) - 1) / (Real.exp ε - 1)))) (M D) (M D') := by
  have h := prop1_approx G hr hM us hrel hcov
  refine h.mono (Curve.approx_mono le_rfl (le_of_eq ?_))
  -- the finite geometric sum in `ℝ≥0∞` is the closed form in `ℝ`
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul hδ, Curve.geom_sum_exp ε hε.ne', mul_div_assoc]

/-- **Proposition 1, Gaussian DP.** If `M` is `μ`-GDP for `G`-adjacent data sets and `κ`
groups cover the records that differ, then `M D` and `M D'` are `κ μ`-GDP close.
The GDP parameter adds along the chain, with no loss in `δ`. -/
theorem prop1_gdp (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {μ : ℝ}
    {M : (∀ i, α i) → Measure Ω} (hM : DP (G.Adj r) (Curve.gdp μ) M) (us : List U)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ u ∈ us, G.mem i u) :
    Indist (Curve.gdp (us.length * μ)) (M D) (M D') :=
  (G.transfer hr hM us hrel hcov).mono (Curve.gdp_pow_le μ us.length)

/-- **Corollary (weighted set cover), Gaussian DP.** Let `M` be `μ j`-GDP for each
grouping `j`. For each cover of the records that differ by groups of any grouping,
`M D` and `M D'` are GDP-close with the sum of the `μ` values of the cover.
So the guarantee of a secret set is at most the value of a weighted set cover, where
a group of grouping `j` has price `μ j`. -/
theorem cor_weighted_cover_gdp {J : Type*} (𝒢 : MultiGrouping ι J) {r : RecRel α}
    (hr : r.IsRefl) {μ : J → ℝ} {M : (∀ i, α i) → Measure Ω}
    (hM : ∀ j, DP ((𝒢.grouping j).Adj r) (Curve.gdp (μ j)) M) (cover : List 𝒢.Group)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ g ∈ cover, 𝒢.memGroup i g) :
    Indist (Curve.gdp (cover.map fun g => μ g.1).sum) (M D) (M D') := by
  -- the parameter of a cover is bounded by the GDP curve of the sum of its prices
  have key : ∀ l : List 𝒢.Group,
      𝒢.coverParam (fun j => Curve.gdp (μ j)) l ≤ Curve.gdp (l.map fun g => μ g.1).sum := by
    intro l
    induction l with
    | nil => simpa [MultiGrouping.coverParam] using Curve.one_le_gdp_zero
    | cons g gs ih =>
      simp only [MultiGrouping.coverParam, List.map_cons, List.sum_cons]
      refine (Curve.mul_mono ih le_rfl).trans ((Curve.gdp_mul_le _ _).trans (le_of_eq ?_))
      rw [add_comm]
  have h := 𝒢.transfer hr (p := fun j => Curve.gdp (μ j)) (F := M) hM cover hrel hcov
  exact (close_measure_iff.1 h).mono (key cover)

/-- **Corollary (weighted set cover), pure DP.** -/
theorem cor_weighted_cover_pure {J : Type*} (𝒢 : MultiGrouping ι J) {r : RecRel α}
    (hr : r.IsRefl) {ε : J → ℝ} {M : (∀ i, α i) → Measure Ω}
    (hM : ∀ j, DP ((𝒢.grouping j).Adj r) (Curve.pureDP (ε j)) M) (cover : List 𝒢.Group)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i))
    (hcov : ∀ i, D i ≠ D' i → ∃ g ∈ cover, 𝒢.memGroup i g) :
    Indist (Curve.pureDP (cover.map fun g => ε g.1).sum) (M D) (M D') := by
  -- the parameter of a cover is the pure curve of the sum of its prices
  have key : ∀ l : List 𝒢.Group,
      𝒢.coverParam (fun j => Curve.pureDP (ε j)) l = Curve.pureDP (l.map fun g => ε g.1).sum := by
    intro l
    induction l with
    | nil => simp [MultiGrouping.coverParam, Curve.pureDP_zero]
    | cons g gs ih =>
      simp only [MultiGrouping.coverParam, List.map_cons, List.sum_cons]
      rw [ih, Curve.pureDP_mul_pureDP, add_comm]
  have h := 𝒢.transfer hr (p := fun j => Curve.pureDP (ε j)) (F := M) hM cover hrel hcov
  rw [key cover] at h
  exact close_measure_iff.1 h

/-- **Mutual reinforcement.** A second grouping gives a cheaper cover. Example of the
paper: a topic whose records come from `n` users. With only the user-level guarantee
`μ₁`, the topic has the guarantee `n μ₁`. With a topic-level guarantee `μ₂` it has `μ₂`.
Here both bounds hold, so the smaller one holds. -/
theorem topic_guarantee_min {U₁ U₂ : Type*} (G₁ : Grouping ι U₁) (G₂ : Grouping ι U₂)
    {r : RecRel α} (hr : r.IsRefl) {μ₁ μ₂ : ℝ} {M : (∀ i, α i) → Measure Ω}
    (h₁ : DP (G₁.Adj r) (Curve.gdp μ₁) M) (h₂ : DP (G₂.Adj r) (Curve.gdp μ₂) M)
    (t : U₂) (users : List U₁) (hcov : ∀ i, G₂.mem i t → ∃ u ∈ users, G₁.mem i u)
    {D D' : ∀ i, α i} (hrel : ∀ i, r i (D i) (D' i)) (hdiff : ∀ i, ¬ G₂.mem i t → D i = D' i) :
    Indist (Curve.gdp (min (users.length * μ₁) μ₂)) (M D) (M D') := by
  -- bound from the topic-level guarantee: `D` and `D'` are `G₂`-adjacent via `t`
  have hA : Indist (Curve.gdp μ₂) (M D) (M D') := h₂ ⟨t, hrel, hdiff⟩
  -- bound from the user-level guarantee: the users cover the records that differ
  have hB : Indist (Curve.gdp (users.length * μ₁)) (M D) (M D') :=
    prop1_gdp G₁ hr h₁ users hrel fun i hi =>
      hcov i (by_contra fun h => hi (hdiff i h))
  rcases le_total (users.length * μ₁ : ℝ) μ₂ with h | h
  · rw [min_eq_left h]; exact hB
  · rw [min_eq_right h]; exact hA

/-- **Nested groupings, coarse to fine.** A guarantee for the coarse grouping gives the
same guarantee for a finer grouping (cover number 1). -/
theorem nested_coarse_to_fine {U₁ U₂ : Type*} {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂}
    (h : G₁.Refines G₂) {r : RecRel α} {c : Curve} {M : (∀ i, α i) → Measure Ω}
    (hM : DP (G₂.Adj r) c M) : DP (G₁.Adj r) c M :=
  Grouping.private_of_refines h hM

/-- **Nested groupings, fine to coarse.** If each coarse group is covered by `k` fine
groups, a `μ` guarantee for the fine grouping gives `k μ` for the coarse grouping. -/
theorem nested_fine_to_coarse_gdp {U₁ U₂ : Type*} {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂}
    {k : ℕ} (h : G₂.CoveredBy G₁ k) {r : RecRel α} (hr : r.IsRefl) {μ : ℝ}
    {M : (∀ i, α i) → Measure Ω} (hM : DP (G₁.Adj r) (Curve.gdp μ) M) :
    DP (G₂.Adj r) (Curve.gdp (k * μ)) M :=
  DP.mono (Grouping.private_of_coveredBy h hr hM) (Curve.gdp_pow_le μ k)

/-- **Redundancy criterion.** If each group of grouping `j` is covered by `κ` groups of
grouping `l` and `κ * μ_l ≤ μ_j`, then the target `μ_j` for grouping `j` holds
automatically. The target can be deleted. -/
theorem redundancy_gdp {U₁ U₂ : Type*} {G_l : Grouping ι U₁} {G_j : Grouping ι U₂} {κ : ℕ}
    (h : G_j.CoveredBy G_l κ) {r : RecRel α} (hr : r.IsRefl) {μ_l μ_j : ℝ}
    {M : (∀ i, α i) → Measure Ω} (hM : DP (G_l.Adj r) (Curve.gdp μ_l) M)
    (hle : κ * μ_l ≤ μ_j) : DP (G_j.Adj r) (Curve.gdp μ_j) M :=
  DP.mono (nested_fine_to_coarse_gdp h hr hM) (Curve.gdp_mono hle)

end DPLean.Paper
