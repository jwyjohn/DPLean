import DPLean.Core.Dispatch
import DPLean.Core.GaussianMulti

/-!
# Post-training DP: teacher ensembles (PATE) for general groupings

Source: the survey `dp-posttraining-survey` (PATE family, gap B3).

The data is split into blocks by `π : ι → K`. Teacher `k` reads only block `k` and
gives a vote. The aggregate is the sum of the encoded votes, plus noise.

For record-level privacy one record changes one vote. For a group (a patient, an
annotator) the records can be in several blocks.

* `pate_sens`: if each group touches at most `τ` teachers, the sensitivity for the
  grouping is `τ` times the change of one vote.
* `pate_sens_aligned`: if the split is aligned with the grouping (each group in one
  block), the group-level sensitivity is the same as the record-level sensitivity.
* `pate_gdp_multi`: one noise gives a guarantee for each grouping, with its own `τ`.
* `pate_crossed`: no split with data in two blocks is aligned with two crossed
  groupings.
* `pate_spread_tight`: the factor `τ` cannot be made smaller in general.
-/

open MeasureTheory Finset

namespace DPLean.PostTraining

variable {ι : Type*} {U : Type*} {K : Type*} [Fintype K] {α : ι → Type*} {Cls : Type*}

section Sens

variable {E : Type*} [NormedAddCommGroup E]

/-- The PATE aggregate: the sum over the teachers of the encoded votes. With the
one-hot encoding this is the histogram of the votes. -/
noncomputable def pateAgg (vote : K → (∀ i, α i) → Cls) (h : Cls → E) (D : ∀ i, α i) : E :=
  ∑ k, h (vote k D)

/-- **Teacher spread.** If each group has records in at most `τ` blocks, the aggregate
has sensitivity `τ * Δ₁` for the grouping, where `Δ₁` bounds the change of one vote. -/
theorem pate_sens (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) (h : Cls → E)
    {Δ₁ : ℝ} (hΔ0 : 0 ≤ Δ₁) (hΔ : ∀ c c', ‖h c - h c'‖ ≤ Δ₁) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) :
    Sens (G.Adj r) (τ * Δ₁) (pateAgg vote h) := by
  classical
  rintro D D' ⟨u, -, hout⟩
  obtain ⟨S, hS, hmem⟩ := hτ u
  -- teachers outside `S` see the same data
  have hsame : ∀ k, k ∉ S → vote k D = vote k D' := fun k hk =>
    hread k D D' fun i hi => hout i fun hm => hk (hi ▸ hmem i hm)
  have hterm : ∀ k, ‖h (vote k D) - h (vote k D')‖ ≤ if k ∈ S then Δ₁ else 0 := by
    intro k
    split_ifs with hk
    · exact hΔ _ _
    · simp [hsame k hk]
  calc dist (pateAgg vote h D) (pateAgg vote h D')
      = ‖∑ k, (h (vote k D) - h (vote k D'))‖ := by
        rw [dist_eq_norm, pateAgg, pateAgg, Finset.sum_sub_distrib]
    _ ≤ ∑ k, ‖h (vote k D) - h (vote k D')‖ := norm_sum_le _ _
    _ ≤ ∑ k, (if k ∈ S then Δ₁ else 0) := Finset.sum_le_sum fun k _ => hterm k
    _ = S.card * Δ₁ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ τ * Δ₁ := by gcongr

/-- **Aligned split.** If each group is inside one block, the group-level sensitivity
is the change of one vote: group-level PATE has the cost of record-level PATE.

The value `Δ₁` is an upper bound for both levels. The exact sensitivities of the two
levels can differ. -/
theorem pate_sens_aligned (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (hal : G.AlignedWith π) (vote : K → (∀ i, α i) → Cls)
    (hread : ∀ k, ReadsOnly (block π k) (vote k)) (h : Cls → E) {Δ₁ : ℝ} (hΔ0 : 0 ≤ Δ₁)
    (hΔ : ∀ c c', ‖h c - h c'‖ ≤ Δ₁) :
    Sens (G.Adj r) Δ₁ (pateAgg vote h) := by
  classical
  have := pate_sens G r π vote hread h hΔ0 hΔ (τ := 1) fun u => by
    by_cases hu : ∃ i₀, G.mem i₀ u
    · obtain ⟨i₀, hi₀⟩ := hu
      exact ⟨{π i₀}, by simp, fun i hi => by simp [hal u i i₀ hi hi₀]⟩
    · exact ⟨∅, by simp, fun i hi => (hu ⟨i, hi⟩).elim⟩
  simpa using this

end Sens

/-- Two one-hot vectors differ by at most `sqrt 2` in the Euclidean norm. So the vote
histogram has `Δ₁ = sqrt 2`. -/
theorem norm_oneHot_sub_le [Fintype Cls] [DecidableEq Cls] (c c' : Cls) :
    ‖(EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ Cls) - EuclideanSpace.single c' 1‖ ≤
      Real.sqrt 2 := by
  by_cases hc : c = c'
  · subst hc; simp
  · rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_eq_add (c) (c') hc]
    · simp [hc, Ne.symm hc]
      norm_num
    · intro b _ hb
      simp [hb.1, hb.2]
    all_goals simp

section GDP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **PATE with Gaussian noise, one grouping.** The mechanism is `(τ Δ₁ / σ)`-GDP. -/
theorem pate_gdp (G : Grouping ι U) (r : RecRel α) (π : ι → K) (vote : K → (∀ i, α i) → Cls)
    (hread : ∀ k, ReadsOnly (block π k) (vote k)) (h : Cls → E) {Δ₁ : ℝ} (hΔ0 : 0 ≤ Δ₁)
    (hΔ : ∀ c c', ‖h c - h c'‖ ≤ Δ₁) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) {σ : ℝ} (hσ : 0 < σ) :
    DP (G.Adj r) (Curve.gdp (τ * Δ₁ / σ))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote h)) := by
  exact gaussian_mechanism_gdp_iso hσ (pate_sens G r π vote hread h hΔ0 hΔ hτ)

/-- **PATE with Gaussian noise, several groupings.** One noise draw gives a guarantee
for each grouping `j`, with the teacher spread `τ j` of that grouping:
`μ_j = τ_j Δ₁ / σ`. -/
theorem pate_gdp_multi {J : Type*} (𝒢 : MultiGrouping ι J) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) (h : Cls → E)
    {Δ₁ : ℝ} (hΔ0 : 0 ≤ Δ₁) (hΔ : ∀ c c', ‖h c - h c'‖ ≤ Δ₁) (τ : J → ℕ)
    (hτ : ∀ j u, ∃ S : Finset K, S.card ≤ τ j ∧ ∀ i, (𝒢.grouping j).mem i u → π i ∈ S)
    {σ : ℝ} (hσ : 0 < σ) (j : J) :
    DP ((𝒢.grouping j).Adj r) (Curve.gdp (τ j * Δ₁ / σ))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (pateAgg vote h)) := by
  exact pate_gdp (𝒢.grouping j) r π vote hread h hΔ0 hΔ (hτ j) hσ

end GDP

omit [Fintype K] in
/-- **Crossed groupings.** If a split is aligned with two groupings, and each two
records are linked by a chain of shared groups (for example patient × annotator), the
split puts all records in one block: only one teacher gets data. So a teacher
ensemble cannot have spread 1 for two crossed groupings.

The link condition is necessary: two separate grids can use two blocks and stay aligned
with both groupings. -/
theorem pate_crossed {U₁ U₂ : Type*} {G₁ : Grouping ι U₁} {G₂ : Grouping ι U₂} {π : ι → K}
    (h₁ : G₁.AlignedWith π) (h₂ : G₂.AlignedWith π)
    (hconn : ∀ i i', Grouping.Linked G₁ G₂ i i') (i i' : ι) : π i = π i' := by
  exact Grouping.aligned_const_of_connected h₁ h₂ hconn i i'

/-- **The factor `τ` is necessary.** `τ` teachers, one record for each teacher, one
group that has all records, and each teacher votes its own record. A change of the
group changes the aggregate by exactly `τ` (with `Δ₁ = 1`).

This is one concrete pair of data sets. The general statement, with the record-level
sensitivity and for each split and each group, is `pate_sens_lower` in `Tradeoff.lean`. -/
theorem pate_spread_tight (τ : ℕ) :
    dist
      (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
        (fun b : Bool => if b then (1 : ℝ) else 0) (fun _ => false))
      (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
        (fun b : Bool => if b then (1 : ℝ) else 0) (fun _ => true)) = τ := by
  simp [pateAgg, Real.dist_eq]

end DPLean.PostTraining
