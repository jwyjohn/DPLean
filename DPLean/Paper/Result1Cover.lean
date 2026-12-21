import DPLean.Paper.Result1Tight
import DPLean.Core.GDPTest

/-!
# Paper, Result 1: the weighted cover bound is exact for each family of groupings

`cor_weighted_cover_gdp` and `cor_weighted_cover_pure` (`DPLean/Paper/Result1.lean`) say:
if a mechanism is `μ j`-DP for each grouping `j`, then two data sets are close with the
price of each cover of the records where they differ. `cover_gdp_tight` and
`cover_pure_tight` (`DPLean/Paper/Result1Tight.lean`) show that this bound is reached for
singleton groupings. This file shows that it is reached for each family of groupings
with finitely many groups, nonnegative prices, replace adjacency, and each pair of data
sets whose differing records can be covered.

Fix a family `𝒢`, prices `μ j ≥ 0` and a base data set `D₀`. The base `D₀` is fixed and
public: the witness mechanism depends on it. This is the right form for tightness of a
bound between two data sets: for a fixed `D₀`, one mechanism works for all `D` that have
a cover.

* `Covers 𝒢 D₀ l D`: the list `l` of groups covers each record `i` with `D₀ i ≠ D i`.
  `HasCover 𝒢 D₀ D`: some list covers it. If each record is in some group, each data set
  has a cover when the records are finite (`hasCover_of_forall_mem`).
* `coverCost 𝒢 μ D₀ D`: the infimum of the prices of the covers (`0` if there is no cover).
  Basic facts: `coverCost_nonneg`, `coverCost_base`, `coverCost_le`, `le_coverCost`, and
  `exists_cheapest_cover` (with finitely many groups, a cheapest cover exists).
* `coverCost_sens`: `coverCost` has sensitivity `μ j` for the replace adjacency of
  grouping `j`. A cover of one data set plus the changed group covers the other one.
* `coverMech`: the Gaussian mechanism `D ↦ N(coverCost D, 1)`.
  `coverMech_dp`: it is `μ j`-GDP for grouping `j`. `coverMech_exact`: `M D₀` and `M D`
  are `μ'`-GDP close if and only if `coverCost D ≤ μ'`.
* `weighted_cover_exact`: with finitely many groups, there is a mechanism that is
  `μ j`-GDP for each grouping `j`, and for which the best GDP parameter of `(D₀, D)` is the
  price of a cheapest cover. So `cor_weighted_cover_gdp` with a cheapest cover cannot be
  improved.
* `coverLapMech`, `coverLapMech_dp`, `coverLapMech_exact`, `weighted_cover_exact_pure`:
  the same for pure DP, with Laplace noise of scale `1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Paper

variable {ι : Type*} {J : Type*} {α : ι → Type*}

/-! ### Covers and the cheapest cover -/

/-- The list `l` of groups covers the records where `D₀` and `D` differ. -/
def Covers (𝒢 : MultiGrouping ι J) (D₀ : ∀ i, α i) (l : List 𝒢.Group) (D : ∀ i, α i) :
    Prop :=
  ∀ i, D₀ i ≠ D i → ∃ g ∈ l, 𝒢.memGroup i g

/-- Some list of groups covers the records where `D₀` and `D` differ. -/
def HasCover (𝒢 : MultiGrouping ι J) (D₀ : ∀ i, α i) (D : ∀ i, α i) : Prop :=
  ∃ l, Covers 𝒢 D₀ l D

/-- The price of a list of groups: a group of grouping `j` costs `μ j`. -/
def coverPrice (𝒢 : MultiGrouping ι J) (μ : J → ℝ) (l : List 𝒢.Group) : ℝ :=
  (l.map fun g => μ g.1).sum

/-- The cost of the cheapest cover: the infimum of the prices of the lists that cover the
records where `D₀` and `D` differ. It is `0` if no list covers them. -/
noncomputable def coverCost (𝒢 : MultiGrouping ι J) (μ : J → ℝ) (D₀ : ∀ i, α i)
    (D : ∀ i, α i) : ℝ :=
  sInf {c | ∃ l, Covers 𝒢 D₀ l D ∧ coverPrice 𝒢 μ l = c}

variable {𝒢 : MultiGrouping ι J} {μ : J → ℝ} {D₀ : ∀ i, α i}

theorem coverPrice_nonneg (hμ : ∀ j, 0 ≤ μ j) (l : List 𝒢.Group) : 0 ≤ coverPrice 𝒢 μ l :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx
    exact hμ _

/-- If each record is in some group and there are finitely many records, each data set
has a cover. So the hypothesis `HasCover` of the theorems below holds for all pairs in
this case. If some record is in no group, a pair that differs there has no cover, and
no bound of cover type applies to it. -/
theorem hasCover_of_forall_mem [Finite ι] (h : ∀ i, ∃ g, 𝒢.memGroup i g) (D : ∀ i, α i) :
    HasCover 𝒢 D₀ D := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact ⟨l.map fun i => (h i).choose, fun i _ =>
    ⟨(h i).choose, List.mem_map.2 ⟨i, hl i, rfl⟩, (h i).choose_spec⟩⟩

/-- The base data set has the empty cover. -/
theorem covers_nil_base : Covers 𝒢 D₀ [] D₀ := fun _ h => absurd rfl h

/-- `coverCost` is nonnegative. -/
theorem coverCost_nonneg (hμ : ∀ j, 0 ≤ μ j) (D : ∀ i, α i) : 0 ≤ coverCost 𝒢 μ D₀ D :=
  Real.sInf_nonneg fun _ ⟨l, _, hl⟩ => hl ▸ coverPrice_nonneg hμ l

/-- `coverCost` is at most the price of each cover. -/
theorem coverCost_le (hμ : ∀ j, 0 ≤ μ j) {l : List 𝒢.Group} {D : ∀ i, α i}
    (hl : Covers 𝒢 D₀ l D) : coverCost 𝒢 μ D₀ D ≤ coverPrice 𝒢 μ l :=
  csInf_le ⟨0, fun _ ⟨l', _, hl'⟩ => hl' ▸ coverPrice_nonneg hμ l'⟩ ⟨l, hl, rfl⟩

/-- A lower bound for all covers is a lower bound for `coverCost`. -/
theorem le_coverCost {D : ∀ i, α i} (hD : HasCover 𝒢 D₀ D) {c : ℝ}
    (h : ∀ l, Covers 𝒢 D₀ l D → c ≤ coverPrice 𝒢 μ l) : c ≤ coverCost 𝒢 μ D₀ D := by
  obtain ⟨l, hl⟩ := hD
  exact le_csInf ⟨_, l, hl, rfl⟩ fun _ ⟨l', hl', e⟩ => e ▸ h l' hl'

/-- The base data set has cost `0`. -/
theorem coverCost_base (hμ : ∀ j, 0 ≤ μ j) : coverCost 𝒢 μ D₀ D₀ = 0 :=
  le_antisymm ((coverCost_le hμ covers_nil_base).trans (by simp [coverPrice]))
    (coverCost_nonneg hμ D₀)

/-- The price of a list is at least the price of its set of groups. -/
private theorem sum_toFinset_le (hμ : ∀ j, 0 ≤ μ j) [DecidableEq 𝒢.Group]
    (l : List 𝒢.Group) : ∑ g ∈ l.toFinset, μ g.1 ≤ coverPrice 𝒢 μ l := by
  induction l with
  | nil => simp [coverPrice]
  | cons a l ih =>
    rw [List.toFinset_cons, coverPrice, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have := hμ a.1
      exact ih.trans (by rw [coverPrice]; linarith)
    · rw [Finset.sum_insert ha]
      exact add_le_add le_rfl ih

/-- **A cheapest cover exists** when there are finitely many groups: a cover whose price
is `coverCost`, and no cover is cheaper. -/
theorem exists_cheapest_cover [Finite 𝒢.Group] (hμ : ∀ j, 0 ≤ μ j) {D : ∀ i, α i}
    (hD : HasCover 𝒢 D₀ D) :
    ∃ l, Covers 𝒢 D₀ l D ∧ coverPrice 𝒢 μ l = coverCost 𝒢 μ D₀ D ∧
      ∀ l', Covers 𝒢 D₀ l' D → coverPrice 𝒢 μ l ≤ coverPrice 𝒢 μ l' := by
  classical
  -- the covers by finite sets of groups
  set S : Set (Finset 𝒢.Group) := {s | ∀ i, D₀ i ≠ D i → ∃ g ∈ s, 𝒢.memGroup i g}
  obtain ⟨l₀, hl₀⟩ := hD
  have hne : S.Nonempty := ⟨l₀.toFinset, fun i hi => by
    obtain ⟨g, hg, hmem⟩ := hl₀ i hi
    exact ⟨g, List.mem_toFinset.2 hg, hmem⟩⟩
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image S (fun s => ∑ g ∈ s, μ g.1) S.toFinite hne
  have hprice : coverPrice 𝒢 μ s.toList = ∑ g ∈ s, μ g.1 := Finset.sum_map_toList s _
  have hcov : Covers 𝒢 D₀ s.toList D := fun i hi => by
    obtain ⟨g, hg, hmem⟩ := hs i hi
    exact ⟨g, Finset.mem_toList.2 hg, hmem⟩
  -- each list cover costs at least the price of `s`
  have hlow : ∀ l', Covers 𝒢 D₀ l' D → coverPrice 𝒢 μ s.toList ≤ coverPrice 𝒢 μ l' := by
    intro l' hl'
    rw [hprice]
    refine (hmin l'.toFinset fun i hi => ?_).trans (sum_toFinset_le hμ l')
    obtain ⟨g, hg, hmem⟩ := hl' i hi
    exact ⟨g, List.mem_toFinset.2 hg, hmem⟩
  refine ⟨s.toList, hcov, le_antisymm ?_ (coverCost_le hμ hcov), hlow⟩
  exact le_coverCost ⟨_, hcov⟩ hlow

/-! ### Sensitivity of `coverCost` -/

/-- One direction of the sensitivity bound: a cover of `D` plus the changed group covers
`D'`. -/
private theorem coverCost_le_add (hμ : ∀ j, 0 ≤ μ j) {j : J} {D D' : ∀ i, α i}
    (hadj : (𝒢.grouping j).Adj RecRel.replace D D') (hD : HasCover 𝒢 D₀ D) :
    HasCover 𝒢 D₀ D' ∧ coverCost 𝒢 μ D₀ D' ≤ coverCost 𝒢 μ D₀ D + μ j := by
  obtain ⟨u, -, hu⟩ := hadj
  -- the new cover
  have hext : ∀ l, Covers 𝒢 D₀ l D → Covers 𝒢 D₀ (⟨j, u⟩ :: l) D' := by
    intro l hl i hi
    by_cases hm : (𝒢.grouping j).mem i u
    · exact ⟨⟨j, u⟩, List.mem_cons_self, hm⟩
    · rw [← hu i hm] at hi
      obtain ⟨g, hg, hmem⟩ := hl i hi
      exact ⟨g, List.mem_cons_of_mem _ hg, hmem⟩
  obtain ⟨l₀, hl₀⟩ := hD
  refine ⟨⟨_, hext l₀ hl₀⟩, ?_⟩
  rw [← sub_le_iff_le_add]
  refine le_coverCost ⟨l₀, hl₀⟩ fun l hl => ?_
  have := coverCost_le hμ (hext l hl)
  rw [coverPrice, List.map_cons, List.sum_cons] at this
  rw [coverPrice]
  linarith

/-- **Sensitivity of the cheapest cover.** For each grouping `j`, `coverCost` changes by at
most `μ j` between data sets that differ inside one group of grouping `j`. -/
theorem coverCost_sens (hμ : ∀ j, 0 ≤ μ j) (j : J) :
    Sens ((𝒢.grouping j).Adj RecRel.replace) (μ j) (coverCost 𝒢 μ D₀) := by
  intro D D' hadj
  have hadj' := hadj.symm RecRel.replace_isSymm
  rw [Real.dist_eq, abs_le]
  by_cases hD : HasCover 𝒢 D₀ D
  · obtain ⟨hD', h1⟩ := coverCost_le_add hμ hadj hD
    have h2 := (coverCost_le_add hμ hadj' hD').2
    constructor <;> linarith
  · -- no cover for `D`, so none for `D'`: both costs are `0`
    have hD' : ¬ HasCover 𝒢 D₀ D' := fun h => hD (coverCost_le_add hμ hadj' h).1
    have e : ∀ E : ∀ i, α i, ¬ HasCover 𝒢 D₀ E → coverCost 𝒢 μ D₀ E = 0 := by
      intro E hE
      have : {c | ∃ l, Covers 𝒢 D₀ l E ∧ coverPrice 𝒢 μ l = c} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨l, hl, _⟩ => hE ⟨l, hl⟩
      rw [coverCost, this, Real.sInf_empty]
    rw [e D hD, e D' hD']
    have := hμ j
    constructor <;> linarith

/-! ### The Gaussian mechanism -/

/-- The cover mechanism: `D ↦ N(coverCost D, 1)`. -/
noncomputable def coverMech (𝒢 : MultiGrouping ι J) (μ : J → ℝ) (D₀ : ∀ i, α i) :
    (∀ i, α i) → Measure ℝ :=
  gaussNoise.mech (coverCost 𝒢 μ D₀)

theorem coverMech_apply (D : ∀ i, α i) :
    coverMech 𝒢 μ D₀ D = gaussianReal (coverCost 𝒢 μ D₀ D) 1 := by
  simp [coverMech, gaussNoise, ShiftNoise.mech, ShiftNoise.ofGDP, gaussianReal_map_const_add]

/-- **The cover mechanism is private.** For each grouping `j`, it is `μ j`-GDP for the
replace adjacency of grouping `j`. -/
theorem coverMech_dp (hμ : ∀ j, 0 ≤ μ j) (j : J) :
    DP ((𝒢.grouping j).Adj RecRel.replace) (Curve.gdp (μ j)) (coverMech 𝒢 μ D₀) := by
  have h := gaussian_mechanism_gdp (gaussianReal 0 (1 ^ 2)) ((1 : ℝ≥0) : ℝ) (by simp)
    (gaussianReal_isGDPNoise 1 one_ne_zero) (coverCost_sens (𝒢 := 𝒢) (D₀ := D₀) hμ j)
  have e : μ j / ((1 : ℝ≥0) : ℝ) = μ j := by simp
  rw [e] at h
  exact h

/-- **The exact price of a pair.** For each data set `D`, `M D₀` and `M D` are `μ'`-GDP
close if and only if `coverCost D ≤ μ'`. (For a data set with no cover, `coverCost D = 0`
and `M D = M D₀`.) -/
theorem coverMech_exact (hμ : ∀ j, 0 ≤ μ j) (D : ∀ i, α i) (μ' : ℝ) :
    Indist (Curve.gdp μ') (coverMech 𝒢 μ D₀ D₀) (coverMech 𝒢 μ D₀ D) ↔
      coverCost 𝒢 μ D₀ D ≤ μ' := by
  rw [coverMech_apply, coverMech_apply, gaussianReal_gdp_iff one_ne_zero, coverCost_base hμ,
    sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, abs_of_nonneg (coverCost_nonneg hμ D)]

/-- **The weighted cover bound is exact for every grouping structure (GDP).** Let `𝒢` be
any family of groupings with finitely many groups, `μ j ≥ 0` the prices, and `D₀`, `D`
two data sets such that some list of groups covers the records where they differ. Then
there is a mechanism `M` and a cover `cover` such that:
* `M` is `μ j`-GDP for the replace adjacency of each grouping `j`;
* `cover` is a cheapest cover of the records where `D₀` and `D` differ;
* `M D₀` and `M D` are `μ'`-GDP close if and only if the price of `cover` is at most `μ'`.

The `←` direction is `cor_weighted_cover_gdp` with `cover`. So the bound of
`cor_weighted_cover_gdp` with a cheapest cover cannot be made smaller. -/
theorem weighted_cover_exact (𝒢 : MultiGrouping ι J) [Finite 𝒢.Group] {μ : J → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) (D₀ D : ∀ i, α i) (hD : HasCover 𝒢 D₀ D) :
    ∃ M : (∀ i, α i) → Measure ℝ, ∃ cover : List 𝒢.Group,
      (∀ j, DP ((𝒢.grouping j).Adj RecRel.replace) (Curve.gdp (μ j)) M) ∧
      Covers 𝒢 D₀ cover D ∧
      (∀ l, Covers 𝒢 D₀ l D → coverPrice 𝒢 μ cover ≤ coverPrice 𝒢 μ l) ∧
      ∀ μ' : ℝ, Indist (Curve.gdp μ') (M D₀) (M D) ↔ coverPrice 𝒢 μ cover ≤ μ' := by
  obtain ⟨cover, hcov, hprice, hmin⟩ := exists_cheapest_cover hμ hD
  refine ⟨coverMech 𝒢 μ D₀, cover, coverMech_dp hμ, hcov, hmin, fun μ' => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · rw [hprice]
    exact (coverMech_exact hμ D μ').1 h
  · exact (cor_weighted_cover_gdp 𝒢 RecRel.replace_isRefl (coverMech_dp hμ) cover
      (fun _ => trivial) hcov).mono (Curve.gdp_mono h)

/-! ### The Laplace mechanism (pure DP) -/

/-- The Laplace cover mechanism: `coverCost D` plus Laplace noise of scale `1`. -/
noncomputable def coverLapMech (𝒢 : MultiGrouping ι J) (μ : J → ℝ) (D₀ : ∀ i, α i) :
    (∀ i, α i) → Measure ℝ :=
  (laplaceNoise 1 one_pos).mech (coverCost 𝒢 μ D₀)

/-- **The Laplace cover mechanism is private.** For each grouping `j`, it is `μ j`-pure DP
for the replace adjacency of grouping `j`. -/
theorem coverLapMech_dp (hμ : ∀ j, 0 ≤ μ j) (j : J) :
    DP ((𝒢.grouping j).Adj RecRel.replace) (Curve.pureDP (μ j)) (coverLapMech 𝒢 μ D₀) := by
  have h := laplace_mechanism one_pos (coverCost_sens (𝒢 := 𝒢) (D₀ := D₀) hμ j)
  rw [div_one] at h
  exact h

/-- **The exact pure DP price of a pair.** For each data set `D`, `M D₀` and `M D` are
`ε'`-pure DP close if and only if `coverCost D ≤ ε'`. -/
theorem coverLapMech_exact (hμ : ∀ j, 0 ≤ μ j) (D : ∀ i, α i) (ε' : ℝ) :
    Indist (Curve.pureDP ε') (coverLapMech 𝒢 μ D₀ D₀) (coverLapMech 𝒢 μ D₀ D) ↔
      coverCost 𝒢 μ D₀ D ≤ ε' := by
  have e1 : coverLapMech 𝒢 μ D₀ D₀ = laplaceMeasure 1 := by
    simp [coverLapMech, ShiftNoise.mech, laplaceNoise, coverCost_base hμ]
  have e2 : coverLapMech 𝒢 μ D₀ D =
      (laplaceMeasure 1).map fun z => z + coverCost 𝒢 μ D₀ D := by
    simp only [coverLapMech, ShiftNoise.mech, laplaceNoise]
    congr 1
    funext z
    ring
  rw [e1, e2, laplace_shift_iff one_pos, div_one, abs_of_nonneg (coverCost_nonneg hμ D)]

/-- **The weighted cover bound is exact for every grouping structure (pure DP).** The same
as `weighted_cover_exact`, with `μ j`-pure DP for each grouping `j` and Laplace noise. The
`←` direction is `cor_weighted_cover_pure` with a cheapest cover. -/
theorem weighted_cover_exact_pure (𝒢 : MultiGrouping ι J) [Finite 𝒢.Group] {ε : J → ℝ}
    (hε : ∀ j, 0 ≤ ε j) (D₀ D : ∀ i, α i) (hD : HasCover 𝒢 D₀ D) :
    ∃ M : (∀ i, α i) → Measure ℝ, ∃ cover : List 𝒢.Group,
      (∀ j, DP ((𝒢.grouping j).Adj RecRel.replace) (Curve.pureDP (ε j)) M) ∧
      Covers 𝒢 D₀ cover D ∧
      (∀ l, Covers 𝒢 D₀ l D → coverPrice 𝒢 ε cover ≤ coverPrice 𝒢 ε l) ∧
      ∀ ε' : ℝ, Indist (Curve.pureDP ε') (M D₀) (M D) ↔ coverPrice 𝒢 ε cover ≤ ε' := by
  obtain ⟨cover, hcov, hprice, hmin⟩ := exists_cheapest_cover hε hD
  refine ⟨coverLapMech 𝒢 ε D₀, cover, coverLapMech_dp hε, hcov, hmin, fun ε' => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · rw [hprice]
    exact (coverLapMech_exact hε D ε').1 h
  · exact (cor_weighted_cover_pure 𝒢 RecRel.replace_isRefl (coverLapMech_dp hε) cover
      (fun _ => trivial) hcov).mono (Curve.approx_mono h le_rfl)

end DPLean.Paper
