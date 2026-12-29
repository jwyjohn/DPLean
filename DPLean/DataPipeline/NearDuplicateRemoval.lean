import DPLean.Core.Sensitivity
import DPLean.Core.GaussianTight

/-!
# Removal of near duplicates: one new point can return many removed points

This file studies the sensitivity of the removal of near duplicates in arXiv 2403.13041, version 4 (21 June 2024), Section 4.1. The printed
statements are Proposition 3 and its footnote 5.

**The rule.** `S` is a finite set of points of a metric space and `η > 0`. A point `c` of `S` is a good centre if the closed balls of the
radius `η` and `3 η` around `c` contain the same points of `S`. These points are a good cluster. The paper supports two readings of the
rule. In both, each good cluster keeps one of its good centres, and the rule removes the other points of the good clusters. In the *main
reading* of this file, the rule keeps each point that is in no good cluster (Section 5.1 and Appendix C.1 of the paper). In the *literal
reading* of Section 4.1, it removes these points also. All statements below use the main reading if they do not name the literal one.

**The printed statement.** For a collection `L` of data sets, the paper gives a formula for the largest number of common records whose status
changes between two neighbours in `L`. It prints an equality. This file tests the part `≤`. Proposition 3 prints `max_{S ∈ L} max_B 2 |B|` if one record is replaced. Footnote 5 prints `max |B|` if one record is
added or removed. `B` goes through the good clusters of `S`. The records are in the closed Euclidean unit ball.

**The inequality as printed fails for these parameters and the main reading of the rule:**

* Footnote 5 in the Euclidean unit ball, the space of the paper: each dimension `d ≥ 2`, each `M ≥ 2` and each `η` in `(0, 1/3]`. For a
  data set and a new point the printed value is `M`, and exactly `2 d (M - 1) > M` records change (`euclidean_printed_lt`). `M` is the size
  of the largest good cluster.
* Footnote 5 on the line: `η = 10 u`, the six points `-29 u, -20 u, -11 u, 11 u, 20 u, 29 u` and the new point `0`. The printed value is 3.
  Exactly 4 records change, for each valid output before and after (`line_add_one`). For `u = 1` the points are integers (`lineSet_one`).
  For `u = 1/300` all points are in `[-1, 1]`.
* Proposition 3 on the line: `η = 10 u`, these six points together with their shift by `200 u`, and the point `0` replaced by `200 u`. The
  printed value is 6. Exactly 8 records change, for each valid output (`line_replace_one`). For `u = 1/300` all points are in `[-1, 1]`.
* Footnote 5 on the line for each `M ≥ 3` (`real_printed_lt`), and for the sup norm on `ℝ^d` for each `d ≥ 2` and `M ≥ 2`
  (`sup_printed_lt`). These two theorems are for each `η > 0` in the full space. For `η ≤ 1/3` the points are in the unit ball of the norm.
  The paper uses the Euclidean norm, so the sup norm is an extension.

The collection `L` of each example has two data sets. The configurations are constructed examples. In the Euclidean space of a dimension
`d ≥ 2` and for `M ≥ 2` the star set of this file is not the largest case. Not in Lean: in the plane with `η = 1/3`, five arms in the
directions of a regular pentagon with norms from `0.9` to `1` give `5 (M - 1)` changes for each `M ≥ 2`, because points of different arms
have a distance of at least `1.8 sin(π/5) > 1.05`. The star set gives `4 (M - 1)`. For `d > 2`, the `2 (d - 2)` other coordinate directions
can be added, and this gives `(2 d + 1) (M - 1)`. The paper has no experiment with the removal of duplicates, so the examples say nothing
about an experiment of the paper.

**Points outside the good clusters.** The paper states the rule in two ways. Section 4.1 says that the rule keeps only the centre of each
good cluster and removes "all other points". Read literally, this also removes the points that are in no good cluster. But the example in
Section 5.1 keeps them: there a data set without a good cluster stays unchanged. The proof in Appendix C.1 also keeps them, in Case I and
in Case II. So the main reading here keeps them. For the literal reading, `IsLiteralOutput` permits any one member of each good cluster and no
other point. This class contains the rule that keeps one good centre. For the literal reading the
printed value of footnote 5 also fails, for other data: in the Euclidean unit ball the printed value is `M` and exactly `2 d`
records change, for `1 ≤ M < 2 d` and `η` in `(0, 1/3]` (`euclidean_literal_printed_lt`). The six points on the line do not contradict the
printed value for the literal reading: there 2 records change, and the printed value is 3 (numerical, not in Lean). Proposition 3 also fails
for the literal reading: the points `-20, 20, 180, 220` with `η = 10` and the point `0` replaced by `200` have 4 changes, and the printed
value is 2. If all coordinates and `η` are divided by 300, the points are in `[-1, 1]` (numerical, not in Lean).

**Why more records change.** The new point can be at a distance in `(η, 3 η]` from the centres of many good clusters. Then none of these
centres is a good centre with the new point (`not_isGoodCentre_insert`). A cluster can stay good with a different good centre. If it has no
good centre left, its removed points can return. The printed proof counts only the points within `η` of the new point (this remark about the
proof is not in Lean).

**What stays valid.** The rule is well defined: good clusters are equal or disjoint (`IsGoodCluster.eq_of_mem`), and an output exists for
each data set (`exists_isCentreOutput`). The examples are about the sensitivity only. Theorem 2 of the paper takes the sensitivities as
parameters, and it also assumes RDP and smooth RDP of the private algorithm. Its proof uses these guarantees for the processed data sets and
for an intermediate data set. So a correct sensitivity is necessary there, but it is not the only condition. This file does not check the
other conditions, and it does not prove the guarantee of the complete pipeline.

## The results

`N` is a packing bound: each finite set in the closed unit ball with pairwise distances more than 1 has at most `N` points
(`IsPackingBound`). `M` bounds the size of the good clusters of the two data sets, before and after the change.

There are two types of rule. A *member rule* (`dedup rep`) selects a member from the cluster alone. This member is possibly not a good
centre. A *local rule* (`IsLocalRule`) can also use the set of the good centres of the cluster. The rule of the paper with a fixed choice
between the good centres (`dedupCentre sel`) is a local rule. In general it is not a member rule: for `η = 1/4` the cluster `{0, 1/4}` has the
only good centre `1/4` in the data set `{-3/4, 0, 1/4}`, and the only good centre `0` in the data set `{0, 1/4, 1}` (not in Lean).

* `card_changed_dedup_le`: in a real normed space, at most `N (M - 1)` records change if one point is added. This is for a member rule.
* `card_changed_le`: for each local rule at most `N max(M - 1, 2)` records change if one point is added. For `M ≥ 3`
  this is again `N (M - 1)` (`card_changed_le_of_three_le`). For `M = 2` the larger value is necessary: `real_centreRule_two` has 4 changes
  on the line, and `2 (M - 1) = 2`. For `M = 1` nothing changes, and the bound is not sharp (not in Lean).
* `card_changed_replace_dedup_le`: for a member rule at most `2 N (M - 1)` records change if one point is replaced. `M` bounds the good clusters of the two
  data sets only, as in the paper. The common part can have a larger good cluster. The example `line_replace_one` reaches this value for
  `N = 2` and `M = 3`. For each local rule the bound is `2 N max(M - 1, 2)` (`card_changed_replace_le`).
* `real_isGreatest`: on the line, for each fixed member rule and `M ≥ 1`, the largest number of changes for one new point is exactly
  `2 (M - 1)`. For each local rule this holds for `M ≥ 3` (`real_isGreatest_localRule`). The packing bound is `isPackingBound_real`.
* `sup_isGreatest`: in `Fin d → ℝ` with the sup norm and `d ≥ 1`, for each fixed member rule and `M ≥ 1`, it is exactly `2 ^ d (M - 1)`. For
  each local rule this holds for `M ≥ 3` (`sup_isGreatest_localRule`). The packing bound is `isPackingBound_sup`.
* `euclidean_mem_changeCounts`: in the Euclidean space of the dimension `d ≥ 1`, `2 d (M - 1)` changes occur. This is a lower bound only.
* These maxima are over all finite sets in the full space. There is no bound on the number of records.
* `dist_le_of_mem_changed` (repair): in each metric space and for each local rule, each record that changes is within `4 η` of the new point. So the number of
  points in the balls of the radius `4 η` bounds the changes (`card_changed_le_nbhd`, `card_changed_replace_le_nbhd`,
  `card_changed_replace_le_of_nbhd_le`). This bound has no packing number and no condition on the clusters.
* `sens_dedupClipSum`: for a member rule, if one point is added or removed, the sum of the clipped vectors of the kept records changes by at
  most `(N (M - 1) + 1) C`. The vector of a record is fixed: it depends on the record only. One release of the sum with isotropic Gaussian
  noise of the standard deviation `σ > 0` is `(N (M - 1) + 1) C / σ`-GDP (`training_gdp`). On the line this parameter is the best one if all
  records have the same vector of the norm `C > 0` and `M ≥ 1` (`real_training_gdp_iff`). These theorems are for one sum, not for a training
  with many steps, and not for a local rule that is not a member rule.

## The proof

A new point `z` changes nothing for a cluster whose good centres are all at a distance more than `3 η` from `z` (`centres_insert_eq`). If
`z` is a good centre, only the points within `η` of `z` can change. If not, different affected clusters have centres at pairwise distances
more than `3 η`, and all these centres are within `3 η` of `z`. After scaling by `3 η` there are at most `N` of them
(`card_clusters_near_le`). For one cluster there are three cases. The cluster also contains `z` after the change, and then it had at most
`M - 1` points. Or all its points are kept after the change, and one of them was kept before (`card_changed_inter_le`). Or it is again a
good cluster with the same points, and then only the old and the new kept member can change (`card_changed_inter_le_two`). The member rule
has no change in the third case.

If `z₁` is replaced by `z₂`, both data sets are compared with the common part. A good cluster of the common part with more than `M` points
is no problem: all its points are kept in both data sets (`mem_of_lt_card`).

For the equality, take vectors `t i` of the norm 1 in directions that are far from each other (`IsStarFrame`), and the points
`3 η (1 - j / (4 M)) t i` for `j < M` (`starSet`). Each arm is a good cluster with `M` points. With the point `0` there is no good cluster,
so all points are kept.

## Modelling choices

| Choice here | Relation to the paper |
|---|---|
| A data set is a `Finset` of points | the paper gives the status of a record as a function on points. So equal copies have one status, and the bounds do not count them with multiplicity. The records of the examples are different points |
| The space is a metric space or a normed space | the paper takes the closed Euclidean unit ball. An upper bound for the full space also holds there. A star set and the point `0` are in the unit ball for `η ≤ 1/3` (`norm_le_of_mem_star`) |
| Closed balls that count only points of the data set | as in the definition of the paper |
| Points in no good cluster are kept | Section 5.1 and Appendix C.1 (Cases I and II). The words of Section 4.1 also permit the literal reading, which removes them; see above |
| `IsCentreOutput`: one good centre of each good cluster is kept | the rule of the paper, for each choice between several good centres |
| `IsOutput`: one member of each good cluster is kept | weaker than the rule of the paper. The counterexamples hold for all such outputs |
| No processing order | the paper takes larger clusters first. Here the good clusters are those of the original data set. They are equal or disjoint, so the order has no effect (this is not in Lean). A rule that computes the clusters again after each removal is not treated |
| `dedup rep`: the kept member depends on the cluster only | it is possibly not a good centre |
| `dedupCentre sel`: the kept good centre depends on the set of good centres of the cluster only | the rule of the paper with a local choice |
| `IsLocalRule` | a hypothesis of the upper bounds. A choice that can use the full data set has no bound of this type: a far new point can then change the kept member of each cluster (not in Lean) |
| `changed S K K'` counts points of the common part | as in the paper. The replaced or new point is not counted |
| The collection `L` contains the two neighbours only | permitted by the definition of the paper |
| `M` bounds the clusters of both data sets | as the maximum over `L` |

## Limits

* Theorem 17 of the paper combines the sensitivities with mechanisms. This theorem and its privacy bounds are not formalized here.
* The variant that replaces each point by the mean of its cluster (quantization) is not treated.
* For a general normed space the file has the upper bound. The equality theorems assume a star frame with `N` vectors. This
  is sufficient, not necessary.
* The exact maximum for the Euclidean space of a dimension `d ≥ 2` is not in Lean. Not in Lean: it follows easily from the upper bound and
  from known packing numbers, if the arms are sufficiently short. For a member rule and `M ≥ 1`, and for each local rule and `M ≥ 3`, the
  maximum is `5 (M - 1)` in the plane and `12 (M - 1)` in dimension 3.
* On `ℝ^d` with the sup norm the exact value `2 ^ d (M - 1)` is exponential in `d`. For a high dimension it can be more than the number of
  records. The bound with the radius `4 η` can be smaller for a given data set (not in Lean).

## Earlier work

* These counterexamples with two radii, and the exact values for the stated choice rules: we did not find an earlier statement.
* PARTLY KNOWN. The effect that one record connects many others (a star) under a similarity threshold is in arXiv 2309.05610, Section 3.1.1
  and Figure 2. The number of leaves of an induced star as a sensitivity for node privacy of graphs is in arXiv 2304.05890, Lemma 1.7. These
  sources do not treat the rule with the radii `η` and `3 η`. The packing numbers (strict Hadwiger numbers) of the disk and of the ball in
  dimension 3 are in arXiv math/0603394, Section 1.
* Section 5.1 of arXiv 2403.13041 also has a star: all points are within `η` of the new point. If the other points have pairwise distances
  strictly more than `η`, the new cluster contains all points, and the example agrees with footnote 5 (not in Lean).
-/

namespace DPLean.NearDuplicateRemoval

open Finset

/-! ### The rule -/

section Rule

variable {E : Type*} [PseudoMetricSpace E]

open scoped Classical in
/-- The points of the data set `S` in the closed ball of the radius `r` around `c`. The paper writes `B(c, r; S)`. -/
noncomputable def nbhd (S : Finset E) (c : E) (r : ℝ) : Finset E := S.filter fun x => dist x c ≤ r

/-- `c` is the centre of a good cluster of `S`: the balls of the radius `η` and `3 η` contain the same points of `S`. -/
def IsGoodCentre (S : Finset E) (η : ℝ) (c : E) : Prop :=
  c ∈ S ∧ nbhd S c η = nbhd S c (3 * η)

/-- `B` is a good cluster of `S`: the points of `S` within `η` of a good centre. -/
def IsGoodCluster (S : Finset E) (η : ℝ) (B : Finset E) : Prop :=
  ∃ c, IsGoodCentre S η c ∧ nbhd S c η = B

/-- `K` is an output of the rule in a weak sense: it keeps each point that is in no good cluster, and exactly one member of each good
cluster. There is no condition on the choice of the member. -/
structure IsOutput (S : Finset E) (η : ℝ) (K : Finset E) : Prop where
  subset : K ⊆ S
  keep : ∀ x ∈ S, (∀ B, IsGoodCluster S η B → x ∉ B) → x ∈ K
  one : ∀ B, IsGoodCluster S η B → ∃! c, c ∈ K ∧ c ∈ B

/-- `K` is an output of the rule of the paper: an output that keeps a good centre of each good cluster. There is no condition on the choice
between several good centres. -/
structure IsCentreOutput (S : Finset E) (η : ℝ) (K : Finset E) : Prop extends
    IsOutput S η K where
  centre : ∀ B, IsGoodCluster S η B → ∃ c ∈ K, IsGoodCentre S η c ∧ nbhd S c η = B

open scoped Classical in
/-- The points of `S` that have a different status in the outputs `K` and `K'`. -/
noncomputable def changed (S K K' : Finset E) : Finset E := S.filter fun x => ¬(x ∈ K ↔ x ∈ K')

/-- Each good cluster of `S` has at most `M` points. -/
def ClustersLE (S : Finset E) (η : ℝ) (M : ℕ) : Prop := ∀ B, IsGoodCluster S η B → B.card ≤ M

open scoped Classical in
/-- The size of the largest good cluster of `S` (0 if there is no good cluster). The paper writes `max_B |B|`. -/
noncomputable def maxCluster (S : Finset E) (η : ℝ) : ℕ :=
  (S.filter fun c => IsGoodCentre S η c).sup fun c => (nbhd S c η).card

open scoped Classical in
/-- The good centres of the cluster `B`. -/
noncomputable def centres (S : Finset E) (η : ℝ) (B : Finset E) : Finset E :=
  S.filter fun c => IsGoodCentre S η c ∧ nbhd S c η = B

open scoped Classical in
/-- The rule that keeps the member `rep B` of each good cluster `B`. The choice depends on the cluster only. -/
noncomputable def dedup (rep : Finset E → E) (S : Finset E) (η : ℝ) : Finset E :=
  S.filter fun x => ∀ B, IsGoodCluster S η B → x ∈ B → x = rep B

open scoped Classical in
/-- The rule that keeps a good centre of each good cluster. The choice `sel` depends on the set of the good centres of the cluster only, for
example the smallest good centre in a fixed order. -/
noncomputable def dedupCentre (sel : Finset E → E) (S : Finset E) (η : ℝ) : Finset E :=
  S.filter fun x => ∀ B, IsGoodCluster S η B → x ∈ B → x = sel (centres S η B)

variable {S S' K K' B B' : Finset E} {η r : ℝ} {c c' x y z : E}

@[simp] theorem mem_nbhd : x ∈ nbhd S c r ↔ x ∈ S ∧ dist x c ≤ r := by
  classical simp [nbhd]

omit [PseudoMetricSpace E] in
@[simp] theorem mem_changed : x ∈ changed S K K' ↔ x ∈ S ∧ ¬(x ∈ K ↔ x ∈ K') := by
  classical simp [changed]

@[simp] theorem mem_centres :
    c ∈ centres S η B ↔ IsGoodCentre S η c ∧ nbhd S c η = B := by
  classical
  simp only [centres, mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1.1

/-- `B` is a good cluster if and only if it has a good centre. -/
theorem isGoodCluster_iff_centres : IsGoodCluster S η B ↔ (centres S η B).Nonempty := by
  simp [IsGoodCluster, Finset.Nonempty]

/-- A good centre is in its own cluster. -/
theorem IsGoodCentre.self_mem (hη : 0 ≤ η) (h : IsGoodCentre S η c) : c ∈ nbhd S c η := by
  simp [h.1, hη]

/-- The points within `η` of a good centre are a good cluster. -/
theorem IsGoodCentre.isGoodCluster (h : IsGoodCentre S η c) : IsGoodCluster S η (nbhd S c η) :=
  ⟨c, h, rfl⟩

/-- A good cluster is not empty. -/
theorem IsGoodCluster.nonempty (hη : 0 ≤ η) (h : IsGoodCluster S η B) : B.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc.self_mem hη⟩

/-- A good cluster is a part of the data set. -/
theorem IsGoodCluster.subset (h : IsGoodCluster S η B) : B ⊆ S := by
  obtain ⟨c, hc, rfl⟩ := h
  exact fun x hx => (mem_nbhd.1 hx).1

/-- One inclusion of `nbhd_eq_of_dist_le`. -/
private theorem nbhd_subset_of_dist_le (hc : IsGoodCentre S η c)
    (hc' : IsGoodCentre S η c') (h : dist c' c ≤ 3 * η) :
    nbhd S c' η ⊆ nbhd S c η := by
  have h1 : c' ∈ nbhd S c η := by rw [hc.2]; exact mem_nbhd.2 ⟨hc'.1, h⟩
  intro u hu
  rw [hc.2]
  rw [mem_nbhd] at hu h1 ⊢
  exact ⟨hu.1, by linarith [dist_triangle u c' c, hu.2, h1.2]⟩

/-- Two good centres within `3 η` of each other have the same cluster. -/
theorem nbhd_eq_of_dist_le (hc : IsGoodCentre S η c) (hc' : IsGoodCentre S η c')
    (h : dist c c' ≤ 3 * η) : nbhd S c η = nbhd S c' η :=
  (nbhd_subset_of_dist_le hc' hc h).antisymm
    (nbhd_subset_of_dist_le hc hc' (by rwa [dist_comm]))

/-- **Two good clusters are equal or disjoint.** -/
theorem IsGoodCluster.eq_of_mem (hη : 0 ≤ η) (hB : IsGoodCluster S η B)
    (hB' : IsGoodCluster S η B') (hy : y ∈ B) (hy' : y ∈ B') : B = B' := by
  obtain ⟨c, hc, rfl⟩ := hB
  obtain ⟨c', hc', rfl⟩ := hB'
  refine nbhd_eq_of_dist_le hc hc' ?_
  rw [mem_nbhd] at hy hy'
  linarith [dist_triangle_left c c' y, hy.2, hy'.2]

/-- `maxCluster` bounds the size of each good cluster. -/
theorem clustersLE_maxCluster (S : Finset E) (η : ℝ) : ClustersLE S η (maxCluster S η) := by
  classical
  rintro B ⟨c, hc, rfl⟩
  exact Finset.le_sup (f := fun c => (nbhd S c η).card) (by simpa using ⟨hc.1, hc⟩)

/-- `maxCluster` is the smallest bound for the size of the good clusters. -/
theorem maxCluster_le_iff {M : ℕ} : maxCluster S η ≤ M ↔ ClustersLE S η M := by
  classical
  refine ⟨fun h B hB => (clustersLE_maxCluster S η B hB).trans h, fun h => ?_⟩
  exact Finset.sup_le fun c hc => h _ (mem_filter.1 hc).2.isGoodCluster

/-- The points that the member rule keeps. -/
theorem mem_dedup {rep : Finset E → E} :
    x ∈ dedup rep S η ↔ x ∈ S ∧ ∀ B, IsGoodCluster S η B → x ∈ B → x = rep B := by
  classical simp [dedup]

/-- The points that the centre rule keeps. -/
theorem mem_dedupCentre {sel : Finset E → E} :
    x ∈ dedupCentre sel S η ↔
      x ∈ S ∧ ∀ B, IsGoodCluster S η B → x ∈ B → x = sel (centres S η B) := by
  classical simp [dedupCentre]

/-- In a good cluster `B`, the member rule keeps `rep B` only. -/
theorem mem_dedup_of_mem (hη : 0 ≤ η) {rep : Finset E → E} (hB : IsGoodCluster S η B)
    (hx : x ∈ B) : x ∈ dedup rep S η ↔ x = rep B := by
  refine ⟨fun h => (mem_dedup.1 h).2 B hB hx, fun h => mem_dedup.2 ⟨hB.subset hx, ?_⟩⟩
  intro C hC hxC
  rw [hC.eq_of_mem hη hB hxC hx, h]

/-- The member rule gives an output in the weak sense. -/
theorem dedup_isOutput (hη : 0 ≤ η) {rep : Finset E → E} (hrep : ∀ B, B.Nonempty → rep B ∈ B)
    (S : Finset E) : IsOutput S η (dedup rep S η) where
  subset _ hx := (mem_dedup.1 hx).1
  keep x hx h := mem_dedup.2 ⟨hx, fun B hB hxB => absurd hxB (h B hB)⟩
  one B hB := by
    have hr := hrep B (hB.nonempty hη)
    refine ⟨rep B, ⟨mem_dedup.2 ⟨hB.subset hr, fun B' hB' h => ?_⟩, hr⟩, fun x hx => ?_⟩
    · rw [hB.eq_of_mem hη hB' hr h]
    · exact (mem_dedup.1 hx.1).2 B hB hx.2

/-- In a good cluster `B`, the centre rule keeps the selected good centre only. -/
theorem mem_dedupCentre_of_mem (hη : 0 ≤ η) {sel : Finset E → E} (hB : IsGoodCluster S η B)
    (hx : x ∈ B) : x ∈ dedupCentre sel S η ↔ x = sel (centres S η B) := by
  refine ⟨fun h => (mem_dedupCentre.1 h).2 B hB hx,
    fun h => mem_dedupCentre.2 ⟨hB.subset hx, ?_⟩⟩
  intro C hC hxC
  rw [hC.eq_of_mem hη hB hxC hx, h]

/-- The centre rule gives an output of the rule of the paper. -/
theorem dedupCentre_isCentreOutput (hη : 0 ≤ η) {sel : Finset E → E}
    (hsel : ∀ C, C.Nonempty → sel C ∈ C) (S : Finset E) :
    IsCentreOutput S η (dedupCentre sel S η) := by
  have key : ∀ B, IsGoodCluster S η B → sel (centres S η B) ∈ B ∧
      sel (centres S η B) ∈ dedupCentre sel S η ∧ IsGoodCentre S η (sel (centres S η B)) ∧
      nbhd S (sel (centres S η B)) η = B := by
    intro B hB
    have h1 := mem_centres.1 (hsel _ (isGoodCluster_iff_centres.1 hB))
    have h2 : sel (centres S η B) ∈ B := by
      have := h1.1.self_mem hη
      rwa [h1.2] at this
    refine ⟨h2, mem_dedupCentre.2 ⟨h1.1.1, fun B' hB' h => ?_⟩, h1⟩
    rw [hB.eq_of_mem hη hB' h2 h]
  refine ⟨⟨fun x hx => (mem_dedupCentre.1 hx).1,
    fun x hx h => mem_dedupCentre.2 ⟨hx, fun B hB hxB => absurd hxB (h B hB)⟩,
    fun B hB => ⟨_, ⟨(key B hB).2.1, (key B hB).1⟩, fun x hx => ?_⟩⟩,
    fun B hB => ⟨_, (key B hB).2.1, (key B hB).2.2⟩⟩
  exact (mem_dedupCentre.1 hx.1).2 B hB hx.2

/-- **Each data set has an output of the rule of the paper.** So the statements about all outputs are not empty. -/
theorem exists_isCentreOutput (hη : 0 ≤ η) (S : Finset E) : ∃ K, IsCentreOutput S η K := by
  classical
  rcases isEmpty_or_nonempty E with h | ⟨⟨e⟩⟩
  · exact ⟨S, ⟨⟨subset_rfl, fun x => (h.false x).elim, fun B hB =>
      (h.false (hB.nonempty hη).choose).elim⟩, fun B hB =>
      (h.false (hB.nonempty hη).choose).elim⟩⟩
  · exact ⟨_, dedupCentre_isCentreOutput hη
      (sel := fun C => if h : C.Nonempty then h.choose else e)
      (fun C hC => by rw [dite_eq_left hC]; exact hC.choose_spec) S⟩

end Rule

/-! ### One new point -/

section OnePoint

variable {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
  {S K K' B : Finset E} {η r : ℝ} {c x y z : E} {M : ℕ}

/-- A new point outside the ball does not change the ball. -/
theorem nbhd_insert_far (h : r < dist z c) : nbhd (insert z S) c r = nbhd S c r := by
  ext x
  simp only [mem_nbhd, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h1⟩
    · exact absurd h1 (not_le.2 h)
    · exact ⟨hx, h1⟩
  · exact fun hx => ⟨Or.inr hx.1, hx.2⟩

/-- A new point inside the ball joins the ball. -/
theorem nbhd_insert_near (h : dist z c ≤ r) :
    nbhd (insert z S) c r = insert z (nbhd S c r) := by
  ext x
  simp only [mem_nbhd, mem_insert]
  constructor
  · rintro ⟨rfl | hx, h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h1⟩
  · rintro (rfl | hx)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr hx.1, hx.2⟩

/-- A new point at a distance more than `3 η` does not change a good centre. -/
theorem isGoodCentre_insert_far (hη : 0 ≤ η) (hc : c ∈ S) (h : 3 * η < dist z c) :
    IsGoodCentre (insert z S) η c ↔ IsGoodCentre S η c := by
  simp only [IsGoodCentre, nbhd_insert_far h, nbhd_insert_far (by linarith : η < dist z c),
    mem_insert, hc, or_true]

/-- A new point within `η` of a good centre joins its cluster. -/
theorem IsGoodCentre.insert_near (hη : 0 ≤ η) (hc : IsGoodCentre S η c) (h : dist z c ≤ η) :
    IsGoodCentre (insert z S) η c :=
  ⟨mem_insert_of_mem hc.1, by
    rw [nbhd_insert_near h, nbhd_insert_near (by linarith : dist z c ≤ 3 * η), hc.2]⟩

/-- **A new point at a distance in `(η, 3 η]` destroys a good centre.** The cluster can stay good with a different good centre. -/
theorem not_isGoodCentre_insert (h1 : η < dist z c) (h2 : dist z c ≤ 3 * η) :
    ¬IsGoodCentre (insert z S) η c := by
  rintro ⟨-, h⟩
  have : z ∈ nbhd (insert z S) c η := by
    rw [h]; exact mem_nbhd.2 ⟨mem_insert_self _ _, h2⟩
  exact absurd (mem_nbhd.1 this).2 (not_le.2 h1)

/-- A point of `S` that is a good centre with the new point is a good centre without it. -/
theorem IsGoodCentre.of_insert (hc : c ∈ S) (h : IsGoodCentre (insert z S) η c) :
    IsGoodCentre S η c := by
  refine ⟨hc, ?_⟩
  ext x
  have h1 := Finset.ext_iff.1 h.2 x
  simp only [mem_nbhd, mem_insert] at h1 ⊢
  tauto

/-- A cluster around `y` keeps all its good centres if the new point is more than `3 η` away from them, and `y` is not in a good cluster
around the new point. -/
theorem centres_insert_eq (hη : 0 ≤ η)
    (h1 : ∀ c, IsGoodCentre S η c → dist y c ≤ η → 3 * η < dist z c)
    (h2 : IsGoodCentre (insert z S) η z → η < dist y z) (hyB : y ∈ B) :
    centres S η B = centres (insert z S) η B := by
  ext c
  rw [mem_centres, mem_centres]
  constructor
  · rintro ⟨hc, rfl⟩
    have h3 := h1 c hc (mem_nbhd.1 hyB).2
    exact ⟨(isGoodCentre_insert_far hη hc.1 h3).2 hc, nbhd_insert_far (by linarith)⟩
  · rintro ⟨hc, rfl⟩
    have h3 := (mem_nbhd.1 hyB).2
    rcases mem_insert.1 hc.1 with rfl | hcS
    · exact absurd h3 (not_le.2 (h2 hc))
    · have hc' := hc.of_insert hcS
      exact ⟨hc', (nbhd_insert_far (by linarith [h1 c hc' h3])).symm⟩

/-- The choices in `S` and `S'` agree: if `B` is a good cluster with the same good centres in both data sets, the outputs `K` and `K'` keep
the same member of `B`. -/
def TiesAgree (S S' : Finset E) (η : ℝ) (K K' : Finset E) : Prop :=
  ∀ B, IsGoodCluster S η B → centres S η B = centres S' η B → ∀ x ∈ B, (x ∈ K ↔ x ∈ K')

omit [DecidableEq E] in
/-- A common point has the same status in both outputs if the choices agree (`TiesAgree`) and each possible cluster that contains the point has
the same good centres in both data sets. -/
theorem mem_iff_of_centres_eq {S' : Finset E} (hK : IsOutput S η K) (hK' : IsOutput S' η K')
    (hA : TiesAgree S S' η K K') (hy : y ∈ S) (hy' : y ∈ S')
    (h : ∀ B, y ∈ B → centres S η B = centres S' η B) : y ∈ K ↔ y ∈ K' := by
  by_cases hB : ∃ B, IsGoodCluster S η B ∧ y ∈ B
  · obtain ⟨B, hB, hyB⟩ := hB
    exact hA B hB (h B hyB) y hyB
  · push Not at hB
    refine iff_of_true (hK.keep y hy hB) (hK'.keep y hy' fun B hB' hyB => hB B ?_ hyB)
    rw [isGoodCluster_iff_centres] at hB' ⊢
    rwa [h B hyB]

/-- A rule `out` with a local choice: it gives an output for each data set, and the kept member of a good cluster depends on the cluster and
its good centres only. -/
structure IsLocalRule (η : ℝ) (out : Finset E → Finset E) : Prop where
  isOutput : ∀ S, IsOutput S η (out S)
  agree : ∀ S S', TiesAgree S S' η (out S) (out S')

omit [DecidableEq E] in
/-- The member rule is a local rule. -/
theorem dedup_isLocalRule (hη : 0 ≤ η) {rep : Finset E → E} (hrep : ∀ B, B.Nonempty → rep B ∈ B) :
    IsLocalRule η fun S => dedup rep S η where
  isOutput := dedup_isOutput hη hrep
  agree S S' B hB hc x hx := by
    rw [mem_dedup_of_mem hη hB hx, mem_dedup_of_mem hη ?_ hx]
    rw [isGoodCluster_iff_centres] at hB ⊢
    rwa [← hc]

omit [DecidableEq E] in
/-- The centre rule is a local rule. -/
theorem dedupCentre_isLocalRule (hη : 0 ≤ η) {sel : Finset E → E}
    (hsel : ∀ C, C.Nonempty → sel C ∈ C) : IsLocalRule η fun S => dedupCentre sel S η where
  isOutput S := (dedupCentre_isCentreOutput hη hsel S).toIsOutput
  agree S S' B hB hc x hx := by
    have hB' : IsGoodCluster S' η B := by
      rw [isGoodCluster_iff_centres] at hB ⊢
      rwa [← hc]
    rw [mem_dedupCentre_of_mem hη hB hx, mem_dedupCentre_of_mem hη hB' hx, hc]

variable {out : Finset E → Finset E}

/-- **Repair without a packing number.** If one point `z` is added, each record that changes is within `4 η` of `z`. This holds in each
metric space and for each local rule. -/
theorem dist_le_of_mem_changed (hη : 0 ≤ η) (hout : IsLocalRule η out)
    (hy : y ∈ changed S (out S) (out (insert z S))) : dist y z ≤ 4 * η := by
  rw [mem_changed] at hy
  by_contra! hlt
  refine hy.2 (mem_iff_of_centres_eq (hout.isOutput _) (hout.isOutput _) (hout.agree _ _) hy.1
    (mem_insert_of_mem hy.1) fun B hyB => ?_)
  refine centres_insert_eq hη (fun c _ hyc => ?_) (fun _ => by linarith) hyB
  linarith [dist_triangle_right y z c]

/-- If one point `z` is added, the number of changes is at most the number of points of `S` within `4 η` of `z`. -/
theorem card_changed_le_nbhd (hη : 0 ≤ η) (hout : IsLocalRule η out) (S : Finset E) (z : E) :
    (changed S (out S) (out (insert z S))).card ≤ (nbhd S z (4 * η)).card :=
  card_le_card fun _ hy =>
    mem_nbhd.2 ⟨(mem_changed.1 hy).1, dist_le_of_mem_changed hη hout hy⟩

omit [PseudoMetricSpace E] in
/-- The number of changes satisfies the triangle inequality. -/
theorem card_changed_triangle (S K₀ K₁ K₂ : Finset E) :
    (changed S K₁ K₂).card ≤ (changed S K₀ K₁).card + (changed S K₀ K₂).card := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  simp only [mem_union, mem_changed] at hx ⊢
  tauto

/-- The repair if the point `z₁` is replaced by `z₂`. -/
theorem card_changed_replace_le_nbhd (hη : 0 ≤ η) (hout : IsLocalRule η out) (S : Finset E)
    (z₁ z₂ : E) :
    (changed S (out (insert z₁ S)) (out (insert z₂ S))).card ≤
      (nbhd S z₁ (4 * η)).card + (nbhd S z₂ (4 * η)).card :=
  (card_changed_triangle S (out S) _ _).trans
    (add_le_add (card_changed_le_nbhd hη hout S z₁) (card_changed_le_nbhd hη hout S z₂))

/-- The new point itself is in its ball. -/
private theorem card_nbhd_add_one_le (hη : 0 ≤ η) (hz : z ∉ S) {m : ℕ}
    (hm : (nbhd (insert z S) z (4 * η)).card ≤ m) : (nbhd S z (4 * η)).card + 1 ≤ m := by
  rwa [nbhd_insert_near (by rw [dist_self]; linarith),
    card_insert_of_notMem fun h => hz (mem_nbhd.1 h).1] at hm

/-- The repair with the numbers of points in the two data sets: if the balls of the radius `4 η` around the replaced points have at most `m`
points, then at most `2 (m - 1)` common records change. -/
theorem card_changed_replace_le_of_nbhd_le (hη : 0 ≤ η) (hout : IsLocalRule η out)
    {z₁ z₂ : E} (h₁ : z₁ ∉ S) (h₂ : z₂ ∉ S) {m : ℕ}
    (hm₁ : (nbhd (insert z₁ S) z₁ (4 * η)).card ≤ m)
    (hm₂ : (nbhd (insert z₂ S) z₂ (4 * η)).card ≤ m) :
    (changed S (out (insert z₁ S)) (out (insert z₂ S))).card ≤ 2 * (m - 1) := by
  have h3 := card_changed_replace_le_nbhd hη hout S z₁ z₂
  have h4 := card_nbhd_add_one_le hη h₁ hm₁
  have h5 := card_nbhd_add_one_le hη h₂ hm₂
  omega

/-- **Changes in one cluster**, if the new point is not a good centre. At most `M - 1` records of a good cluster `B` with at most `M` points
change, or `B` is also a good cluster with the new point. -/
theorem card_changed_inter_le (hη : 0 ≤ η) (hz : z ∉ S) (hK : IsOutput S η K)
    (hK' : IsOutput (insert z S) η K') (hM' : ClustersLE (insert z S) η M)
    (hzg : ¬IsGoodCentre (insert z S) η z) (hB : IsGoodCluster S η B) (hBM : B.card ≤ M) :
    ((changed S K K').filter (· ∈ B)).card ≤ M - 1 ∨ IsGoodCluster (insert z S) η B := by
  have hsub : (changed S K K').filter (· ∈ B) ⊆ B := fun x hx => (mem_filter.1 hx).2
  by_cases h1 : ∃ c, IsGoodCentre S η c ∧ nbhd S c η = B ∧ dist z c ≤ η
  · left
    obtain ⟨c, hc, rfl, hzc⟩ := h1
    have h2 := hM' _ (hc.insert_near hη hzc).isGoodCluster
    rw [nbhd_insert_near hzc, card_insert_of_notMem (fun h => hz (mem_nbhd.1 h).1)] at h2
    have := card_le_card hsub
    omega
  push Not at h1
  refine or_iff_not_imp_right.2 fun h2 => ?_
  obtain ⟨a, ha, -⟩ := hK.one B hB
  have h3 : ∀ y ∈ B, y ∈ K' := by
    intro y hy
    refine hK'.keep y (mem_insert_of_mem (hB.subset hy)) fun C hC hyC => h2 ?_
    obtain ⟨c, hc, rfl⟩ := hC
    rcases mem_insert.1 hc.1 with rfl | hcS
    · exact absurd hc hzg
    have hcg := hc.of_insert hcS
    have hyc : y ∈ nbhd S c η := mem_nbhd.2 ⟨hB.subset hy, (mem_nbhd.1 hyC).2⟩
    have hcB : nbhd S c η = B := hcg.isGoodCluster.eq_of_mem hη hB hyc hy
    have h4 : η < dist z c := h1 c hcg hcB
    rw [← hcB, ← nbhd_insert_far h4]
    exact hc.isGoodCluster
  have h5 : (changed S K K').filter (· ∈ B) ⊆ B.erase a := by
    intro x hx
    rw [mem_filter, mem_changed] at hx
    refine mem_erase.2 ⟨?_, hx.2⟩
    rintro rfl
    exact hx.1.2 (iff_of_true ha.1 (h3 _ hx.2))
  have h6 := card_le_card h5
  rw [card_erase_of_mem ha.2] at h6
  omega

/-- If `B` is a good cluster of both data sets, at most two of its records change: the old and the new kept member. -/
theorem card_changed_inter_le_two {S' : Finset E} (hK : IsOutput S η K) (hK' : IsOutput S' η K')
    (hB : IsGoodCluster S η B) (hB' : IsGoodCluster S' η B) :
    ((changed S K K').filter (· ∈ B)).card ≤ 2 := by
  obtain ⟨a, ha, ha'⟩ := hK.one B hB
  obtain ⟨b, hb, hb'⟩ := hK'.one B hB'
  refine (card_le_card (t := {a, b}) fun x hx => ?_).trans card_le_two
  rw [mem_filter, mem_changed] at hx
  rw [mem_insert, mem_singleton]
  by_cases hxK : x ∈ K
  · exact Or.inl (ha' x ⟨hxK, hx.2⟩)
  · exact Or.inr (hb' x ⟨by tauto, hx.2⟩)

/-- **A good cluster that is too large for the data set with the new point is kept completely.** Let the good clusters of `insert z S` have
at most `M` points, and let the good cluster `B` of `S` have more. Then each output for `insert z S` keeps each point of `B`. The reason (in
the proof): all good centres of `B` are at a distance in `(η, 3 η]` from `z`, and so no point of `B` is in a good cluster of `insert z S`. -/
theorem mem_of_lt_card (hη : 0 ≤ η) (hK' : IsOutput (insert z S) η K')
    (hM' : ClustersLE (insert z S) η M) (hB : IsGoodCluster S η B) (hb : M < B.card)
    (hy : y ∈ B) : y ∈ K' := by
  have hz : z ∉ S := fun h => by
    rw [insert_eq_of_mem h] at hM'
    exact absurd (hM' B hB) (not_le.2 hb)
  have hcent : ∀ a, IsGoodCentre S η a → nbhd S a η = B → η < dist z a ∧ dist z a ≤ 3 * η := by
    intro a ha haB
    constructor
    · by_contra! h
      have h2 := hM' _ (ha.insert_near hη h).isGoodCluster
      rw [nbhd_insert_near h, card_insert_of_notMem (fun h => hz (mem_nbhd.1 h).1), haB] at h2
      omega
    · by_contra! h
      have h2 := hM' _ ((isGoodCentre_insert_far hη ha.1 h).2 ha).isGoodCluster
      rw [nbhd_insert_far (by linarith), haB] at h2
      omega
  refine hK'.keep y (mem_insert_of_mem (hB.subset hy)) fun C hC hyC => ?_
  obtain ⟨c, hc, rfl⟩ := hC
  rcases mem_insert.1 hc.1 with rfl | hcS
  · obtain ⟨a, ha, haB⟩ := hB
    have h1 := hcent a ha haB
    have h2 : a ∈ nbhd (insert c S) c η := by
      rw [hc.2]; exact mem_nbhd.2 ⟨mem_insert_of_mem ha.1, by rw [dist_comm]; exact h1.2⟩
    have h3 := (mem_nbhd.1 h2).2
    rw [dist_comm] at h3
    linarith [h1.1]
  · have hcg := hc.of_insert hcS
    have hyc : y ∈ nbhd S c η := mem_nbhd.2 ⟨hB.subset hy, (mem_nbhd.1 hyC).2⟩
    have h1 := hcent c hcg (hcg.isGoodCluster.eq_of_mem hη hB hyc hy)
    exact not_isGoodCentre_insert h1.1 h1.2 hc

end OnePoint

/-! ### The upper bound with a packing number -/

section Packing

variable {E : Type*} [NormedAddCommGroup E]

/-- `N` is a packing bound of `E`: a finite set in the closed unit ball with pairwise distances more than 1 has at most `N` points. -/
def IsPackingBound (E : Type*) [NormedAddCommGroup E] (N : ℕ) : Prop :=
  ∀ T : Finset E, (∀ t ∈ T, ‖t‖ ≤ 1) → (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 < ‖s - t‖) → T.card ≤ N

/-- A packing bound is at least 1, because of the point 0. -/
theorem IsPackingBound.one_le {N : ℕ} (h : IsPackingBound E N) : 1 ≤ N := by
  simpa using h {0} (by simp) (by simp)

variable [NormedSpace ℝ E] [DecidableEq E]
  {S K K' B : Finset E} {η r : ℝ} {c x y z : E} {M N : ℕ}

open scoped Classical in
/-- At most `N` good clusters have a good centre within `3 η` of `z`. -/
theorem card_clusters_near_le (hN : IsPackingBound E N) (hη : 0 < η) (S : Finset E) (z : E) :
    ((S.filter fun c => IsGoodCentre S η c ∧ dist z c ≤ 3 * η).image
      fun c => nbhd S c η).card ≤ N := by
  set 𝓑 := (S.filter fun c => IsGoodCentre S η c ∧ dist z c ≤ 3 * η).image fun c => nbhd S c η
  have h1 : ∀ B : 𝓑, ∃ c, IsGoodCentre S η c ∧ dist z c ≤ 3 * η ∧ nbhd S c η = B := by
    rintro ⟨B, hB⟩
    obtain ⟨c, hc, h⟩ := mem_image.1 hB
    exact ⟨c, (mem_filter.1 hc).2.1, (mem_filter.1 hc).2.2, h⟩
  choose g hg hgz hgB using h1
  have h3 : 0 < 3 * η := by linarith
  have hd : ∀ B C : 𝓑, B ≠ C → 1 < ‖(3 * η)⁻¹ • (g B - z) - (3 * η)⁻¹ • (g C - z)‖ := by
    intro B C hBC
    have h4 : 3 * η < dist (g B) (g C) := by
      by_contra! h
      exact hBC (Subtype.ext (by rw [← hgB B, ← hgB C, nbhd_eq_of_dist_le (hg B) (hg C) h]))
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, inv_mul_eq_div, one_lt_div h3]
    exact h4
  have hinj : Function.Injective fun B : 𝓑 => (3 * η)⁻¹ • (g B - z) := by
    intro B C h
    by_contra hBC
    have := hd B C hBC
    simp only at h
    rw [h, sub_self, norm_zero] at this
    linarith
  have h5 := hN (univ.image fun B : 𝓑 => (3 * η)⁻¹ • (g B - z)) ?_ ?_
  · rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at h5
  · intro t ht
    obtain ⟨B, -, rfl⟩ := mem_image.1 ht
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, inv_mul_eq_div,
      div_le_one h3, dist_comm]
    exact hgz B
  · intro s hs t ht hst
    obtain ⟨B, -, rfl⟩ := mem_image.1 hs
    obtain ⟨C, -, rfl⟩ := mem_image.1 ht
    exact hd B C fun h => hst (by rw [h])

/-- The common part of the upper bounds: `D` is a set of changed records, and `L` bounds the number of its records in one cluster. -/
private theorem card_le_of_clusters (hN : IsPackingBound E N) (hη : 0 < η) (hz : z ∉ S)
    (hK : IsOutput S η K) (hK' : IsOutput (insert z S) η K')
    (hA : TiesAgree S (insert z S) η K K') (hM' : ClustersLE (insert z S) η M) {D : Finset E}
    (hD : D ⊆ changed S K K') {L : ℕ} (hL : M - 1 ≤ L)
    (h : ¬IsGoodCentre (insert z S) η z → ∀ B, IsGoodCluster S η B →
      (D.filter (· ∈ B)).card ≤ L) :
    D.card ≤ N * L := by
  classical
  by_cases hzg : IsGoodCentre (insert z S) η z
  · -- the new point is a good centre: only its own cluster changes
    have h1 : D ⊆ (nbhd (insert z S) z η).erase z := by
      intro y hyD
      have hy := mem_changed.1 (hD hyD)
      have hyz : y ≠ z := fun h => hz (h ▸ hy.1)
      refine mem_erase.2 ⟨hyz, mem_nbhd.2 ⟨mem_insert_of_mem hy.1, ?_⟩⟩
      by_contra! hlt
      refine hy.2 (mem_iff_of_centres_eq hK hK' hA hy.1 (mem_insert_of_mem hy.1) fun B hyB =>
        centres_insert_eq hη.le (fun c hc hyc => ?_) (fun _ => hlt) hyB)
      by_contra! hzc
      have h2 : c ∈ nbhd (insert z S) z η := by
        rw [hzg.2]; exact mem_nbhd.2 ⟨mem_insert_of_mem hc.1, by rwa [dist_comm]⟩
      have h3 : y ∈ nbhd (insert z S) z η := by
        rw [hzg.2]
        refine mem_nbhd.2 ⟨mem_insert_of_mem hy.1, ?_⟩
        linarith [dist_triangle y c z, (mem_nbhd.1 h2).2]
      exact absurd (mem_nbhd.1 h3).2 (not_le.2 hlt)
    have h2 := card_le_card h1
    rw [card_erase_of_mem (hzg.self_mem hη.le)] at h2
    have h3 := hM' _ hzg.isGoodCluster
    calc D.card ≤ L := by omega
      _ ≤ N * L := Nat.le_mul_of_pos_left _ hN.one_le
  · have h1 : D ⊆ ((S.filter fun c => IsGoodCentre S η c ∧ dist z c ≤ 3 * η).image
        fun c => nbhd S c η).biUnion fun B => D.filter (· ∈ B) := by
      intro y hy
      have hy' := mem_changed.1 (hD hy)
      have h2 : ∃ c, IsGoodCentre S η c ∧ dist y c ≤ η ∧ dist z c ≤ 3 * η := by
        by_contra! hno
        exact hy'.2 (mem_iff_of_centres_eq hK hK' hA hy'.1 (mem_insert_of_mem hy'.1) fun B hyB =>
          centres_insert_eq hη.le hno (fun h => absurd h hzg) hyB)
      obtain ⟨c, hc, hyc, hzc⟩ := h2
      exact mem_biUnion.2 ⟨nbhd S c η, mem_image_of_mem _ (mem_filter.2 ⟨hc.1, hc, hzc⟩),
        mem_filter.2 ⟨hy, mem_nbhd.2 ⟨hy'.1, hyc⟩⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ L fun B hB => ?_).trans
      (Nat.mul_le_mul_right _ (card_clusters_near_le hN hη S z)))
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hB
    exact h hzg _ (mem_filter.1 hc).2.1.isGoodCluster

variable {out : Finset E → Finset E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Nothing changes if the point is already in the data set. -/
private theorem changed_eq_empty_of_mem (hz : z ∈ S) : changed S (out S) (out (insert z S)) = ∅ :=
  eq_empty_of_forall_notMem fun y hy => by
    rw [mem_changed, insert_eq_of_mem hz] at hy
    exact hy.2 Iff.rfl

open scoped Classical in
/-- The changes in the good clusters of `S` with at most `M` points and outside the good clusters. `M` bounds the good clusters with the new
point only, and `L` also bounds the changes in a cluster that is good in both data sets. -/
private theorem card_small_changed_le (hN : IsPackingBound E N) (hη : 0 < η)
    (hout : IsLocalRule η out) (hM' : ClustersLE (insert z S) η M) {L : ℕ} (hL : M - 1 ≤ L)
    (h : ∀ B, IsGoodCluster S η B → IsGoodCluster (insert z S) η B →
      ((changed S (out S) (out (insert z S))).filter (· ∈ B)).card ≤ L) :
    ((changed S (out S) (out (insert z S))).filter
      fun y => ∀ B, IsGoodCluster S η B → y ∈ B → B.card ≤ M).card ≤ N * L := by
  by_cases hz : z ∈ S
  · rw [changed_eq_empty_of_mem hz]; simp
  have hK := hout.isOutput S
  have hK' := hout.isOutput (insert z S)
  refine card_le_of_clusters hN hη hz hK hK' (hout.agree _ _) hM' (filter_subset _ _) hL
    fun hzg B hB => ?_
  by_cases hBM : B.card ≤ M
  · refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
    rcases card_changed_inter_le hη.le hz hK hK' hM' hzg hB hBM with h1 | h1
    · exact h1.trans hL
    · exact h B hB h1
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · intro x hx hxB
      rw [mem_filter] at hx
      exact hBM (hx.2 B hB hxB)

/-- The common part of the bounds for one new point. -/
private theorem card_changed_le_aux (hN : IsPackingBound E N) (hη : 0 < η)
    (hout : IsLocalRule η out) (hM : ClustersLE S η M) (hM' : ClustersLE (insert z S) η M) {L : ℕ}
    (hL : M - 1 ≤ L) (h : ∀ B, IsGoodCluster S η B → IsGoodCluster (insert z S) η B →
      ((changed S (out S) (out (insert z S))).filter (· ∈ B)).card ≤ L) :
    (changed S (out S) (out (insert z S))).card ≤ N * L := by
  classical
  have h1 := card_small_changed_le hN hη hout hM' hL h
  rwa [filter_true_of_mem fun y _ B hB _ => hM B hB] at h1

/-- The common part of the bounds for one replaced point. The good clusters of `S` with more than `M` points do not change. -/
private theorem card_changed_replace_le_aux (hN : IsPackingBound E N) (hη : 0 < η)
    (hout : IsLocalRule η out) {z₁ z₂ : E} (hM₁ : ClustersLE (insert z₁ S) η M)
    (hM₂ : ClustersLE (insert z₂ S) η M) {L : ℕ} (hL : M - 1 ≤ L)
    (h : ∀ z B, IsGoodCluster S η B → IsGoodCluster (insert z S) η B →
      ((changed S (out S) (out (insert z S))).filter (· ∈ B)).card ≤ L) :
    (changed S (out (insert z₁ S)) (out (insert z₂ S))).card ≤ 2 * (N * L) := by
  classical
  have e1 := card_small_changed_le hN hη hout hM₁ hL (h z₁)
  have e2 := card_small_changed_le hN hη hout hM₂ hL (h z₂)
  have hsub : changed S (out (insert z₁ S)) (out (insert z₂ S)) ⊆
      ((changed S (out S) (out (insert z₁ S))).filter
        fun y => ∀ B, IsGoodCluster S η B → y ∈ B → B.card ≤ M) ∪
      ((changed S (out S) (out (insert z₂ S))).filter
        fun y => ∀ B, IsGoodCluster S η B → y ∈ B → B.card ≤ M) := by
    intro y hy
    have hy' := mem_changed.1 hy
    have hs : ∀ B, IsGoodCluster S η B → y ∈ B → B.card ≤ M := by
      intro B hB hyB
      by_contra! hb
      exact hy'.2 (iff_of_true (mem_of_lt_card hη.le (hout.isOutput _) hM₁ hB hb hyB)
        (mem_of_lt_card hη.le (hout.isOutput _) hM₂ hB hb hyB))
    rw [mem_union, mem_filter, mem_filter, mem_changed, mem_changed]
    tauto
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  omega

omit [NormedSpace ℝ E] in
/-- The member rule changes no record of a cluster that is good in both data sets. -/
private theorem card_changed_dedup_inter (hη : 0 ≤ η) {rep : Finset E → E} {S' : Finset E}
    (hB : IsGoodCluster S η B) (hB' : IsGoodCluster S' η B) (L : ℕ) :
    ((changed S (dedup rep S η) (dedup rep S' η)).filter (· ∈ B)).card ≤ L := by
  rw [filter_eq_empty_iff.2, card_empty]
  · exact Nat.zero_le _
  · intro x hx hxB
    refine (mem_changed.1 hx).2 ?_
    rw [mem_dedup_of_mem hη hB hxB, mem_dedup_of_mem hη hB' hxB]

/-- **The upper bound for the member rule.** If one point is added, at most `N (M - 1)` records change. `N` is a packing bound, and `M`
bounds the size of the good clusters before and after. If `z` is already in `S`, nothing changes. -/
theorem card_changed_dedup_le (hN : IsPackingBound E N) (hη : 0 < η) {rep : Finset E → E}
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) (hM : ClustersLE S η M)
    (hM' : ClustersLE (insert z S) η M) :
    (changed S (dedup rep S η) (dedup rep (insert z S) η)).card ≤ N * (M - 1) :=
  card_changed_le_aux (out := fun S => dedup rep S η) hN hη (dedup_isLocalRule hη.le hrep) hM hM'
    le_rfl fun _ hB hB' => card_changed_dedup_inter hη.le hB hB' _

/-- **The upper bound for each local rule**, in particular for the rule of the paper with a local choice between several good centres. If
one point is added, at most `N max(M - 1, 2)` records change. -/
theorem card_changed_le (hN : IsPackingBound E N) (hη : 0 < η) (hout : IsLocalRule η out)
    (hM : ClustersLE S η M) (hM' : ClustersLE (insert z S) η M) :
    (changed S (out S) (out (insert z S))).card ≤ N * max (M - 1) 2 :=
  card_changed_le_aux hN hη hout hM hM' (le_max_left _ _) fun _ hB hB' =>
    (card_changed_inter_le_two (hout.isOutput _) (hout.isOutput _) hB hB').trans (le_max_right _ _)

/-- For `M ≥ 3` the bound for each local rule is also `N (M - 1)`. -/
theorem card_changed_le_of_three_le (hN : IsPackingBound E N) (hη : 0 < η)
    (hout : IsLocalRule η out) (h3 : 3 ≤ M) (hM : ClustersLE S η M)
    (hM' : ClustersLE (insert z S) η M) :
    (changed S (out S) (out (insert z S))).card ≤ N * (M - 1) := by
  have h := card_changed_le hN hη hout hM hM'
  rwa [max_eq_left (by omega)] at h

/-- **The upper bound for the member rule if one point is replaced**: at most `2 N (M - 1)` common records change. `M` bounds the good
clusters of the two data sets. There is no condition on the good clusters of the common part `S`. -/
theorem card_changed_replace_dedup_le (hN : IsPackingBound E N) (hη : 0 < η)
    {rep : Finset E → E} (hrep : ∀ B, B.Nonempty → rep B ∈ B) {z₁ z₂ : E}
    (hM₁ : ClustersLE (insert z₁ S) η M) (hM₂ : ClustersLE (insert z₂ S) η M) :
    (changed S (dedup rep (insert z₁ S) η) (dedup rep (insert z₂ S) η)).card ≤
      2 * (N * (M - 1)) :=
  card_changed_replace_le_aux (out := fun S => dedup rep S η) hN hη (dedup_isLocalRule hη.le hrep)
    hM₁ hM₂ le_rfl fun _ _ hB hB' => card_changed_dedup_inter hη.le hB hB' _

/-- **The upper bound for each local rule if one point is replaced**: at most `2 N max(M - 1, 2)` common records change. -/
theorem card_changed_replace_le (hN : IsPackingBound E N) (hη : 0 < η) (hout : IsLocalRule η out)
    {z₁ z₂ : E} (hM₁ : ClustersLE (insert z₁ S) η M) (hM₂ : ClustersLE (insert z₂ S) η M) :
    (changed S (out (insert z₁ S)) (out (insert z₂ S))).card ≤ 2 * (N * max (M - 1) 2) :=
  card_changed_replace_le_aux hN hη hout hM₁ hM₂ (le_max_left _ _) fun _ _ hB hB' =>
    (card_changed_inter_le_two (hout.isOutput _) (hout.isOutput _) hB hB').trans (le_max_right _ _)

end Packing

/-! ### Counting the changes, and the printed values -/

section Count

variable {E : Type*} [PseudoMetricSpace E] {S S₁ S₂ A K K' K₁ K₂ : Finset E} {η : ℝ}
  {𝓒 : Finset (Finset E)}

omit [PseudoMetricSpace E] in
/-- The changes are symmetric in the two outputs. -/
theorem changed_comm (S K K' : Finset E) : changed S K K' = changed S K' K := by
  ext x; simp only [mem_changed]; tauto

/-- **Exact count.** `A` is the union of the family `𝓒` of good clusters of `S₁`, and no good cluster of `S₂` meets `A`. Then all points of
`A` except one for each cluster change, for all outputs. -/
theorem card_changed_add_card_family (hη : 0 ≤ η) (h₁ : IsOutput S₁ η K₁)
    (h₂ : IsOutput S₂ η K₂) (hC : ∀ B ∈ 𝓒, IsGoodCluster S₁ η B)
    (hA : ∀ x, x ∈ A ↔ ∃ B ∈ 𝓒, x ∈ B) (hAS : A ⊆ S₂)
    (hno : ∀ B, IsGoodCluster S₂ η B → ∀ y ∈ A, y ∉ B) :
    (changed A K₁ K₂).card + 𝓒.card = A.card := by
  classical
  have hdisj : (𝓒 : Set (Finset E)).PairwiseDisjoint fun B => B.filter (· ∈ K₁) := by
    intro B hB C hC' hBC
    refine Finset.disjoint_left.2 fun x hx hx' => hBC ?_
    exact (hC B hB).eq_of_mem hη (hC C hC') (mem_filter.1 hx).1 (mem_filter.1 hx').1
  have h1 : A.filter (· ∈ K₁) = 𝓒.biUnion fun B => B.filter (· ∈ K₁) := by
    ext x
    simp only [mem_filter, hA, mem_biUnion]
    constructor
    · rintro ⟨⟨B, hB, hx⟩, h⟩; exact ⟨B, hB, hx, h⟩
    · rintro ⟨B, hB, hx, h⟩; exact ⟨⟨B, hB, hx⟩, h⟩
  have h2 : (A.filter (· ∈ K₁)).card = 𝓒.card := by
    rw [h1, card_biUnion hdisj, sum_congr rfl (g := fun _ => 1), sum_const, smul_eq_mul, mul_one]
    intro B hB
    obtain ⟨c, hc, hc'⟩ := h₁.one B (hC B hB)
    refine card_eq_one.2 ⟨c, ?_⟩
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun h => hc' x ⟨h.2, h.1⟩
    · rintro rfl; exact ⟨hc.2, hc.1⟩
  have h3 : changed A K₁ K₂ = A.filter (· ∉ K₁) := by
    ext x
    rw [mem_changed, mem_filter]
    refine and_congr_right fun hx => ?_
    have : x ∈ K₂ := h₂.keep x (hAS hx) fun B hB => hno B hB x hx
    tauto
  rw [h3, ← h2, add_comm]
  exact card_filter_add_card_filter_not _

/-- The value of footnote 5 (add or remove one record) for the collection `L = {S, S'}`: the size of the largest good cluster. -/
noncomputable def printedAddRemove (S S' : Finset E) (η : ℝ) : ℕ :=
  max (maxCluster S η) (maxCluster S' η)

/-- The value of Proposition 3 (replace one record) for the collection `L = {S, S'}`: two times the size of the largest good cluster. -/
noncomputable def printedReplace (S S' : Finset E) (η : ℝ) : ℕ :=
  max (2 * maxCluster S η) (2 * maxCluster S' η)

/-- A bound that is attained is the maximum. -/
private theorem maxCluster_eq {S : Finset E} {η : ℝ} {M : ℕ} (h : ClustersLE S η M)
    (h' : ∃ B, IsGoodCluster S η B ∧ B.card = M) : maxCluster S η = M := by
  obtain ⟨B, hB, hc⟩ := h'
  exact le_antisymm (maxCluster_le_iff.2 h) (hc ▸ clustersLE_maxCluster S η B hB)

end Count

/-! ### The examples on the line

The examples have a scale `u > 0` and `η = 10 u`. For `u = 1` the points are integers. For `u = 1 / 300` the points are in `[-1, 1]`. -/

section Line

/-- Six points around `a`: two good clusters with three points for `η = 10 u`. -/
private noncomputable def block (u a : ℝ) : Finset ℝ :=
  {a - 29 * u, a - 20 * u, a - 11 * u, a + 11 * u, a + 20 * u, a + 29 * u}

variable {u a b : ℝ} {R K₁ K₂ B : Finset ℝ}

private theorem mem_block {x : ℝ} : x ∈ block u a ↔ x = a - 29 * u ∨ x = a - 20 * u ∨
    x = a - 11 * u ∨ x = a + 11 * u ∨ x = a + 20 * u ∨ x = a + 29 * u := by simp [block]

private theorem card_block (hu : 0 < u) (a : ℝ) : (block u a).card = 6 := by
  unfold block
  repeat rw [card_insert_of_notMem]
  · simp
  all_goals
    simp only [mem_insert, mem_singleton, not_or]
    repeat' apply And.intro
    all_goals intro h; linarith

private theorem card_three {x y z : ℝ} (h1 : x < y) (h2 : y < z) :
    ({x, y, z} : Finset ℝ).card = 3 :=
  card_eq_three.2 ⟨x, y, z, h1.ne, (h1.trans h2).ne, h2.ne, rfl⟩

private theorem far_cases {x : ℝ} (hR : ∀ x ∈ R, 50 * u < |x - a|) (hx : x ∈ R) :
    50 * u < x - a ∨ x - a < -(50 * u) := by
  rcases lt_abs.1 (hR x hx) with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

private theorem nbhd_upper (hu : 0 < u) {r : ℝ} (h1 : 10 * u ≤ r) (h2 : r ≤ 3 * (10 * u))
    (hR : ∀ x ∈ R, 50 * u < |x - a|) :
    nbhd (block u a ∪ R) (a + 20 * u) r = {a + 11 * u, a + 20 * u, a + 29 * u} := by
  ext x
  simp only [mem_nbhd, mem_union, mem_block, mem_insert, mem_singleton, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl) | h, h3, h4⟩
    iterate 3 exfalso; linarith
    · simp
    · simp
    · simp
    · rcases far_cases hR h with h | h <;> exfalso <;> linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by linarith, by linarith⟩
    · exact ⟨by simp, by linarith, by linarith⟩
    · exact ⟨by simp, by linarith, by linarith⟩

private theorem nbhd_lower (hu : 0 < u) {r : ℝ} (h1 : 10 * u ≤ r) (h2 : r ≤ 3 * (10 * u))
    (hR : ∀ x ∈ R, 50 * u < |x - a|) :
    nbhd (block u a ∪ R) (a - 20 * u) r = {a - 29 * u, a - 20 * u, a - 11 * u} := by
  ext x
  simp only [mem_nbhd, mem_union, mem_block, mem_insert, mem_singleton, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl) | h, h3, h4⟩
    · simp
    · simp
    · simp
    iterate 3 exfalso; linarith
    · rcases far_cases hR h with h | h <;> exfalso <;> linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by linarith, by linarith⟩
    · exact ⟨by simp, by linarith, by linarith⟩
    · exact ⟨by simp, by linarith, by linarith⟩

private theorem good_upper (hu : 0 < u) (hR : ∀ x ∈ R, 50 * u < |x - a|) :
    IsGoodCluster (block u a ∪ R) (10 * u) {a + 11 * u, a + 20 * u, a + 29 * u} :=
  ⟨a + 20 * u, ⟨mem_union_left _ (mem_block.2 (by simp)), by
    rw [nbhd_upper hu le_rfl (by linarith) hR, nbhd_upper hu (by linarith) le_rfl hR]⟩,
    nbhd_upper hu le_rfl (by linarith) hR⟩

private theorem good_lower (hu : 0 < u) (hR : ∀ x ∈ R, 50 * u < |x - a|) :
    IsGoodCluster (block u a ∪ R) (10 * u) {a - 29 * u, a - 20 * u, a - 11 * u} :=
  ⟨a - 20 * u, ⟨mem_union_left _ (mem_block.2 (by simp)), by
    rw [nbhd_lower hu le_rfl (by linarith) hR, nbhd_lower hu (by linarith) le_rfl hR]⟩,
    nbhd_lower hu le_rfl (by linarith) hR⟩

private theorem block_eq (x : ℝ) : x ∈ block u a ↔
    ∃ B ∈ ({{a - 29 * u, a - 20 * u, a - 11 * u}, {a + 11 * u, a + 20 * u, a + 29 * u}} :
      Finset (Finset ℝ)), x ∈ B := by
  simp only [mem_block, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  tauto

/-- With the hub, no point of the block or the hub is a good centre. -/
private theorem hub_not_good (hu : 0 < u) {c : ℝ} (hc : c = a ∨ c ∈ block u a) :
    ¬IsGoodCentre (insert a (block u a ∪ R)) (10 * u) c := by
  rcases hc with rfl | hc
  · rintro ⟨-, h⟩
    have h1 : c + 11 * u ∈ nbhd (insert c (block u c ∪ R)) c (10 * u) := by
      rw [h, mem_nbhd, Real.dist_eq, abs_le]
      exact ⟨mem_insert_of_mem (mem_union_left _ (mem_block.2 (by simp))), by linarith,
        by linarith⟩
    rw [mem_nbhd, Real.dist_eq, abs_le] at h1
    linarith [h1.2.2]
  · refine not_isGoodCentre_insert ?_ ?_
    · rw [Real.dist_eq, lt_abs]
      rcases mem_block.1 hc with rfl | rfl | rfl | rfl | rfl | rfl
      iterate 3 left; linarith
      iterate 3 right; linarith
    · rw [Real.dist_eq, abs_le]
      rcases mem_block.1 hc with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith

/-- With the hub, no good cluster meets the block. -/
private theorem hub_cluster (hu : 0 < u) (hR : ∀ x ∈ R, 50 * u < |x - a|)
    (hB : IsGoodCluster (insert a (block u a ∪ R)) (10 * u) B) {y : ℝ} (hy : y ∈ block u a) :
    y ∉ B := by
  obtain ⟨c, hc, rfl⟩ := hB
  intro hyc
  have h1 := (mem_nbhd.1 hyc).2
  rw [Real.dist_eq, abs_le] at h1
  rcases mem_insert.1 hc.1 with h | h
  · exact hub_not_good hu (Or.inl h) hc
  rcases mem_union.1 h with h | h
  · exact hub_not_good hu (Or.inr h) hc
  · rcases far_cases hR h with h | h <;>
      rcases mem_block.1 hy with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- The block without its hub and the block with its hub: four records change. -/
private theorem block_changes (hu : 0 < u) {S₁ S₂ R' : Finset ℝ}
    (hR : ∀ x ∈ R, 50 * u < |x - a|) (hR' : ∀ x ∈ R', 50 * u < |x - a|)
    (h₁ : S₁ = block u a ∪ R) (h₂ : S₂ = insert a (block u a ∪ R'))
    (hK₁ : IsOutput S₁ (10 * u) K₁) (hK₂ : IsOutput S₂ (10 * u) K₂) :
    (changed (block u a) K₁ K₂).card = 4 := by
  subst h₁ h₂
  have h := card_changed_add_card_family (A := block u a)
    (𝓒 := {{a - 29 * u, a - 20 * u, a - 11 * u}, {a + 11 * u, a + 20 * u, a + 29 * u}})
    (by linarith) hK₁ hK₂ ?_ block_eq
    (fun x hx => mem_insert_of_mem (mem_union_left _ hx))
    (fun B hB y hy => hub_cluster hu hR' hB hy)
  · rw [card_block hu, card_pair] at h
    · omega
    · intro h
      have : a - 29 * u ∈ ({a + 11 * u, a + 20 * u, a + 29 * u} : Finset ℝ) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h <;> linarith
  · intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact good_lower hu hR
    · rw [mem_singleton.1 hB]; exact good_upper hu hR

/-- A good cluster that meets the block has three points. -/
private theorem card_of_meets (hu : 0 < u) (hR : ∀ x ∈ R, 50 * u < |x - a|)
    (hB : IsGoodCluster (block u a ∪ R) (10 * u) B) {y : ℝ} (hy : y ∈ block u a) (hyB : y ∈ B) :
    B.card = 3 := by
  obtain ⟨C, hC, hyC⟩ := (block_eq y).1 hy
  rcases mem_insert.1 hC with rfl | hC
  · rw [hB.eq_of_mem (by linarith) (good_lower hu hR) hyB hyC]
    exact card_three (by linarith) (by linarith)
  · rw [mem_singleton.1 hC] at hyC
    rw [hB.eq_of_mem (by linarith) (good_upper hu hR) hyB hyC]
    exact card_three (by linarith) (by linarith)

/-- The data set of the example for footnote 5 with the scale `u`: two good clusters with three points, one on each side of 0. -/
noncomputable def lineSet (u : ℝ) : Finset ℝ :=
  {-(29 * u), -(20 * u), -(11 * u), 11 * u, 20 * u, 29 * u}

/-- The common part of the example for Proposition 3 with the scale `u`: `lineSet u` and its shift by `200 u`. -/
noncomputable def lineSet₂ (u : ℝ) : Finset ℝ := lineSet u ∪ (lineSet u).image (· + 200 * u)

/-- For the scale 1 the data set has the integers `-29, -20, -11, 11, 20, 29`. -/
theorem lineSet_one : lineSet 1 = {-29, -20, -11, 11, 20, 29} := by
  simp only [lineSet, mul_one]

/-- For the scale 1 the common part has the integers `-29, -20, -11, 11, 20, 29, 171, 180, 189, 211, 220, 229`. -/
theorem lineSet₂_one :
    lineSet₂ 1 = {-29, -20, -11, 11, 20, 29, 171, 180, 189, 211, 220, 229} := by
  rw [lineSet₂, lineSet_one]
  ext x
  simp only [image_insert, image_singleton, mem_union, mem_insert, mem_singleton]
  norm_num
  tauto

private theorem lineSet_eq (u : ℝ) : lineSet u = block u 0 := by
  unfold lineSet block; simp only [zero_sub, zero_add]

private theorem lineSet₂_eq (u : ℝ) : lineSet₂ u = block u 0 ∪ block u (200 * u) := by
  rw [lineSet₂, lineSet_eq]
  congr 1
  ext x
  simp only [block, image_insert, image_singleton, mem_insert, mem_singleton]
  ring_nf

/-- The largest good cluster of the example has 3 points. -/
theorem maxCluster_lineSet (hu : 0 < u) : maxCluster (lineSet u) (10 * u) = 3 := by
  rw [lineSet_eq, ← union_empty (block u 0)]
  refine maxCluster_eq (fun B hB => ?_)
    ⟨_, good_upper hu (by simp), card_three (by linarith) (by linarith)⟩
  obtain ⟨y, hy⟩ := hB.nonempty (by linarith)
  exact (card_of_meets hu (by simp) hB (by simpa using hB.subset hy) hy).le

/-- With the point 0 there is no good cluster. -/
theorem maxCluster_lineSet_insert (hu : 0 < u) :
    maxCluster (insert 0 (lineSet u)) (10 * u) = 0 := by
  rw [lineSet_eq, ← union_empty (block u 0), ← Nat.le_zero, maxCluster_le_iff]
  rintro B ⟨c, hc, rfl⟩
  exact absurd hc (hub_not_good hu (by simpa using hc.1))

/-- **The inequality of footnote 5 as printed fails for this data set.** The point 0 is added to `lineSet u`, and `η = 10 u`. The printed
value is 3. For each output before and each output after, exactly 4 records change. For `u ≤ 1/300` all points are in `[-1, 1]`. -/
theorem line_add_one (hu : 0 < u) :
    (u ≤ 1 / 300 → ∀ x ∈ insert 0 (lineSet u), |x| ≤ 1) ∧
      printedAddRemove (lineSet u) (insert 0 (lineSet u)) (10 * u) = 3 ∧
      ∀ K K', IsOutput (lineSet u) (10 * u) K → IsOutput (insert 0 (lineSet u)) (10 * u) K' →
        (changed (lineSet u) K K').card = 4 := by
  refine ⟨fun h x hx => ?_, ?_, fun K K' hK hK' => ?_⟩
  · rw [lineSet_eq, mem_insert, mem_block] at hx
    rw [abs_le]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
  · rw [printedAddRemove, maxCluster_lineSet hu, maxCluster_lineSet_insert hu]; rfl
  · rw [lineSet_eq] at hK hK' ⊢
    exact block_changes hu (R := ∅) (R' := ∅) (by simp) (by simp) (union_empty _).symm
      (by rw [union_empty]) hK hK'

private theorem far_block (hu : 0 < u) (h : 100 * u < |a - b|) :
    ∀ x ∈ block u b, 50 * u < |x - a| := by
  intro x hx
  rw [lt_abs] at h ⊢
  rcases h with h | h
  · right; rcases mem_block.1 hx with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · left; rcases mem_block.1 hx with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

private theorem far_insert_block (hu : 0 < u) (h : 100 * u < |a - b|) :
    ∀ x ∈ insert b (block u b), 50 * u < |x - a| := by
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · rw [abs_sub_comm]; linarith
  · exact far_block hu h x hx

private theorem maxCluster_two (hu : 0 < u) (h : 100 * u < |a - b|) :
    maxCluster (insert a (block u a ∪ block u b)) (10 * u) = 3 := by
  have hR := far_insert_block hu (a := b) (b := a) (by rwa [abs_sub_comm])
  have he : insert a (block u a ∪ block u b) = block u b ∪ insert a (block u a) := by
    rw [union_insert, union_comm]
  refine maxCluster_eq ?_ ⟨_, he ▸ good_upper hu hR, card_three (by linarith) (by linarith)⟩
  intro B hB
  have hB' := hB
  obtain ⟨c, hc, rfl⟩ := hB'
  have hcb : c ∈ block u b := by
    rcases mem_insert.1 hc.1 with h | h
    · exact absurd hc (hub_not_good hu (Or.inl h))
    rcases mem_union.1 h with h | h
    · exact absurd hc (hub_not_good hu (Or.inr h))
    · exact h
  have := hc.self_mem (by linarith)
  rw [he] at hB this ⊢
  exact (card_of_meets hu hR hB hcb this).le

/-- **The inequality of Proposition 3 as printed fails for these data sets.** The point 0 is replaced by `200 u`, and `η = 10 u`. The
printed value is 6. For all outputs of the two data sets, exactly 8 common records change. For `u ≤ 1/300` all points are in `[-1, 1]`. -/
theorem line_replace_one (hu : 0 < u) :
    (u ≤ 1 / 300 → ∀ x ∈ insert 0 (insert (200 * u) (lineSet₂ u)), |x| ≤ 1) ∧
      printedReplace (insert 0 (lineSet₂ u)) (insert (200 * u) (lineSet₂ u)) (10 * u) = 6 ∧
      ∀ K₁ K₂, IsOutput (insert 0 (lineSet₂ u)) (10 * u) K₁ →
        IsOutput (insert (200 * u) (lineSet₂ u)) (10 * u) K₂ →
          (changed (lineSet₂ u) K₁ K₂).card = 8 := by
  have h2 : 100 * u < |200 * u - 0| := by rw [sub_zero, abs_of_pos (by linarith)]; linarith
  have h0 : 100 * u < |0 - 200 * u| := by rwa [abs_sub_comm]
  refine ⟨fun h x hx => ?_, ?_, fun K₁ K₂ h₁ h₂ => ?_⟩
  · rw [lineSet₂_eq, mem_insert, mem_insert, mem_union, mem_block, mem_block] at hx
    rw [abs_le]
    rcases hx with rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl) <;> constructor <;> linarith
  · rw [printedReplace, lineSet₂_eq, maxCluster_two hu h0, union_comm, maxCluster_two hu h2]
    rfl
  have e1 : (changed (block u 0) K₂ K₁).card = 4 := by
    refine block_changes hu (far_insert_block hu h0) (far_block hu h0) ?_ ?_ h₂ h₁
    · rw [lineSet₂_eq, union_insert]
    · rw [lineSet₂_eq]
  have e2 : (changed (block u (200 * u)) K₁ K₂).card = 4 := by
    refine block_changes hu (far_insert_block hu h2) (far_block hu h2) ?_ ?_ h₁ h₂
    · rw [lineSet₂_eq, union_insert, union_comm]
    · rw [lineSet₂_eq, union_comm]
  have e3 : changed (lineSet₂ u) K₁ K₂ =
      changed (block u 0) K₂ K₁ ∪ changed (block u (200 * u)) K₁ K₂ := by
    ext x
    simp only [lineSet₂_eq, mem_changed, mem_union]
    tauto
  rw [e3, card_union_of_disjoint, e1, e2]
  refine disjoint_left.2 fun x hx hx' => ?_
  have h4 := far_block hu h0 x (mem_changed.1 hx').1
  have h5 := mem_block.1 (mem_changed.1 hx).1
  rw [lt_abs] at h4
  rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h4 with h4 | h4 <;> linarith

end Line

/-! ### Star sets: the lower bound -/

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {ι : Type*}
  [Fintype ι] {η : ℝ} {M : ℕ}

/-- The factor `1 - j / (4 M)` of the point `j` of an arm. It is in `(3/4, 1]`. -/
private noncomputable def fac (M : ℕ) (j : Fin M) : ℝ := 1 - (j : ℝ) / (4 * M)

private theorem fac_le (j : Fin M) : fac M j ≤ 1 := by
  unfold fac; have : 0 ≤ (j : ℝ) / (4 * M) := by positivity
  linarith

private theorem lt_fac (j : Fin M) : 3 / 4 < fac M j := by
  have hM : (0 : ℝ) < M := by exact_mod_cast j.pos
  have h : (j : ℝ) < M := by exact_mod_cast j.2
  have : (j : ℝ) / (4 * M) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  unfold fac; linarith

private theorem fac_injective : Function.Injective (fac M) := by
  intro i j h
  have hM : (0 : ℝ) < M := by exact_mod_cast i.pos
  unfold fac at h
  have h1 : (i : ℝ) / (4 * M) = (j : ℝ) / (4 * M) := by linarith
  rw [div_left_inj' (by positivity)] at h1
  exact Fin.ext (by exact_mod_cast h1)

/-- The star set: the points `3 η (1 - j / (4 M)) t i` for each direction `i` and `j < M`. -/
noncomputable def starSet (t : ι → E) (η : ℝ) (M : ℕ) : Finset E :=
  univ.image fun q : ι × Fin M => (3 * η * (1 - (q.2 : ℝ) / (4 * M))) • t q.1

/-- The vectors `t i` have the norm 1, and multiples of two different vectors with factors in `(3/4, 1]` have a distance more than 1. -/
def IsStarFrame (t : ι → E) : Prop :=
  (∀ i, ‖t i‖ = 1) ∧ ∀ i j, i ≠ j → ∀ a b : ℝ, 3 / 4 < a → a ≤ 1 → 3 / 4 < b → b ≤ 1 →
    1 < ‖a • t i - b • t j‖

/-- The point `j` of the arm `i`. -/
private noncomputable def pt (t : ι → E) (η : ℝ) (M : ℕ) (i : ι) (j : Fin M) : E :=
  (3 * η * fac M j) • t i

variable {t : ι → E}

private theorem mem_star {x : E} : x ∈ starSet t η M ↔ ∃ i j, pt t η M i j = x := by
  simp [starSet, pt, fac]

omit [DecidableEq E] [Fintype ι] in
private theorem dist_pt_same (ht : IsStarFrame t) (hη : 0 < η) (i : ι) (j k : Fin M) :
    dist (pt t η M i j) (pt t η M i k) = 3 * η * |fac M j - fac M k| := by
  rw [dist_eq_norm, pt, pt, ← sub_smul, norm_smul, ht.1, mul_one, ← mul_sub, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by linarith : 0 < 3 * η)]

omit [DecidableEq E] [Fintype ι] in
private theorem dist_pt_ne (ht : IsStarFrame t) (hη : 0 < η) {i i' : ι} (h : i ≠ i')
    (j k : Fin M) : 3 * η < dist (pt t η M i j) (pt t η M i' k) := by
  have h1 := ht.2 i i' h _ _ (lt_fac j) (fac_le j) (lt_fac k) (fac_le k)
  have h3 : 0 < 3 * η := by linarith
  rw [dist_eq_norm, pt, pt, mul_smul (3 * η), mul_smul (3 * η), ← smul_sub, norm_smul,
    Real.norm_of_nonneg h3.le]
  nlinarith

omit [DecidableEq E] [Fintype ι] in
private theorem pt_injective (ht : IsStarFrame t) (hη : 0 < η) :
    Function.Injective fun q : ι × Fin M => pt t η M q.1 q.2 := by
  rintro ⟨i, j⟩ ⟨i', k⟩ h
  simp only at h
  by_cases hi : i = i'
  · subst hi
    have h1 := dist_pt_same ht hη i j k
    rw [h, dist_self] at h1
    have h2 : |fac M j - fac M k| = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · linarith
      · exact h
    rw [fac_injective (sub_eq_zero.1 (abs_eq_zero.1 h2))]
  · have := dist_pt_ne ht hη hi j k
    rw [h, dist_self] at this
    linarith

private theorem card_star (ht : IsStarFrame t) (hη : 0 < η) :
    (starSet t η M).card = Fintype.card ι * M := by
  have : starSet t η M = univ.image fun q : ι × Fin M => pt t η M q.1 q.2 := by
    ext x; simp [mem_star]
  rw [this, card_image_of_injective _ (pt_injective ht hη), card_univ, Fintype.card_prod,
    Fintype.card_fin]

/-- The arm `i` of the star set. -/
private noncomputable def arm (t : ι → E) (η : ℝ) (M : ℕ) (i : ι) : Finset E :=
  univ.image (pt t η M i)

omit [Fintype ι] in
private theorem card_arm (ht : IsStarFrame t) (hη : 0 < η) (i : ι) : (arm t η M i).card = M := by
  rw [arm, card_image_of_injective, card_univ, Fintype.card_fin]
  intro j k h
  have := pt_injective ht hη (a₁ := (i, j)) (a₂ := (i, k)) h
  exact (Prod.mk.inj this).2

/-- The ball around a point of an arm is the arm. -/
private theorem nbhd_star (ht : IsStarFrame t) (hη : 0 < η) (i : ι) (j : Fin M) {r : ℝ}
    (h1 : η ≤ r) (h2 : r ≤ 3 * η) : nbhd (starSet t η M) (pt t η M i j) r = arm t η M i := by
  ext x
  rw [mem_nbhd, mem_star, arm, mem_image]
  constructor
  · rintro ⟨⟨i', k, rfl⟩, h⟩
    by_cases hi : i' = i
    · subst hi; exact ⟨k, mem_univ _, rfl⟩
    · linarith [dist_pt_ne ht hη hi k j]
  · rintro ⟨k, -, rfl⟩
    refine ⟨⟨i, k, rfl⟩, ?_⟩
    rw [dist_pt_same ht hη]
    have : |fac M k - fac M j| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [lt_fac k, lt_fac j, fac_le k, fac_le j]
    nlinarith

private theorem good_pt (ht : IsStarFrame t) (hη : 0 < η) (i : ι) (j : Fin M) :
    IsGoodCentre (starSet t η M) η (pt t η M i j) :=
  ⟨mem_star.2 ⟨i, j, rfl⟩, by
    rw [nbhd_star ht hη i j le_rfl (by linarith), nbhd_star ht hη i j (by linarith) le_rfl]⟩

omit [DecidableEq E] [Fintype ι] in
private theorem dist_zero_pt (ht : IsStarFrame t) (hη : 0 < η) (i : ι) (j : Fin M) :
    dist 0 (pt t η M i j) = 3 * η * fac M j := by
  rw [dist_zero_left, pt, norm_smul, ht.1, mul_one, Real.norm_of_nonneg]
  have := lt_fac j
  nlinarith

/-- The point 0 is not in a star set. -/
theorem zero_notMem_star (ht : IsStarFrame t) (hη : 0 < η) : (0 : E) ∉ starSet t η M := by
  rw [mem_star]
  rintro ⟨i, j, h⟩
  have h1 := dist_zero_pt ht hη i j
  rw [h, dist_self] at h1
  nlinarith [lt_fac j]

/-- **A star set and the point 0 are in the closed ball of the radius `3 η`.** So they are in the unit ball for `η ≤ 1/3`. -/
theorem norm_le_of_mem_star (ht : IsStarFrame t) (hη : 0 < η) :
    ∀ x ∈ insert 0 (starSet t η M), ‖x‖ ≤ 3 * η := by
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · rw [norm_zero]; linarith
  · obtain ⟨i, j, rfl⟩ := mem_star.1 hx
    rw [← dist_zero_left, dist_zero_pt ht hη]
    nlinarith [fac_le j]

/-- The largest good cluster of a star set has `M` points. -/
theorem maxCluster_star [Nonempty ι] (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M) :
    maxCluster (starSet t η M) η = M := by
  refine maxCluster_eq ?_ ?_
  · rintro B ⟨c, hc, rfl⟩
    obtain ⟨i, j, rfl⟩ := mem_star.1 hc.1
    rw [nbhd_star ht hη i j le_rfl (by linarith), card_arm ht hη]
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨_, (good_pt ht hη i ⟨0, hM⟩).isGoodCluster, ?_⟩
    rw [nbhd_star ht hη i _ le_rfl (by linarith), card_arm ht hη]

/-- A star set with the point 0 has no good cluster. -/
theorem not_isGoodCluster_star_insert [Nonempty ι] (ht : IsStarFrame t) (hη : 0 < η)
    (hM : 1 ≤ M) (B : Finset E) : ¬IsGoodCluster (insert 0 (starSet t η M)) η B := by
  rintro ⟨c, hc, rfl⟩
  have h2 : ∀ i (j : Fin M), η < dist 0 (pt t η M i j) ∧ dist 0 (pt t η M i j) ≤ 3 * η := by
    intro i j
    rw [dist_zero_pt ht hη]
    constructor <;> nlinarith [lt_fac j, fac_le j]
  rcases mem_insert.1 hc.1 with rfl | h
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h3 := h2 i ⟨0, hM⟩
    have h4 : pt t η M i ⟨0, hM⟩ ∈ nbhd (insert 0 (starSet t η M)) 0 η := by
      rw [hc.2, mem_nbhd, dist_comm]
      exact ⟨mem_insert_of_mem (mem_star.2 ⟨_, _, rfl⟩), h3.2⟩
    rw [mem_nbhd, dist_comm] at h4
    linarith [h4.2]
  · obtain ⟨i, j, rfl⟩ := mem_star.1 h
    exact not_isGoodCentre_insert (h2 i j).1 (h2 i j).2 hc

/-- **If the point 0 is added to a star set, `M - 1` records of each arm change**, for all outputs. -/
theorem card_changed_star [Nonempty ι] (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M)
    {K K' : Finset E} (hK : IsOutput (starSet t η M) η K)
    (hK' : IsOutput (insert 0 (starSet t η M)) η K') :
    (changed (starSet t η M) K K').card = Fintype.card ι * (M - 1) := by
  have h := card_changed_add_card_family (A := starSet t η M) (𝓒 := univ.image (arm t η M)) hη.le
    hK hK' ?_ ?_ (subset_insert _ _)
    (fun B hB => absurd hB (not_isGoodCluster_star_insert ht hη hM B))
  · rw [card_star ht hη, card_image_of_injective, card_univ] at h
    · rw [Nat.mul_sub, mul_one]; omega
    · intro i i' h
      by_contra hi
      have h1 : pt t η M i ⟨0, hM⟩ ∈ arm t η M i' := by
        rw [← h]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨k, -, hk⟩ := mem_image.1 h1
      have h2 := dist_pt_ne ht hη hi ⟨0, hM⟩ k
      rw [hk, dist_self] at h2
      linarith
  · intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    rw [← nbhd_star ht hη i ⟨0, hM⟩ le_rfl (by linarith)]
    exact (good_pt ht hη i _).isGoodCluster
  · intro x
    simp only [mem_star, mem_image, mem_univ, true_and, exists_exists_eq_and, arm]

/-- The numbers of changes that occur for the rule `out` if one new point is added and all good clusters before and after have at most `M`
points. -/
def changeCounts (out : Finset E → Finset E) (η : ℝ) (M : ℕ) : Set ℕ :=
  {n | ∃ S z, z ∉ S ∧ ClustersLE S η M ∧ ClustersLE (insert z S) η M ∧
    n = (changed S (out S) (out (insert z S))).card}

/-- A star set gives a lower bound for the largest number of changes. -/
theorem star_mem_changeCounts [Nonempty ι] (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M)
    {out : Finset E → Finset E} (hout : ∀ S, IsOutput S η (out S)) :
    Fintype.card ι * (M - 1) ∈ changeCounts out η M :=
  ⟨starSet t η M, 0, zero_notMem_star ht hη, maxCluster_le_iff.1 (maxCluster_star ht hη hM).le,
    fun B hB => absurd hB (not_isGoodCluster_star_insert ht hη hM B),
    (card_changed_star ht hη hM (hout _) (hout _)).symm⟩

/-- **The exact value for the member rule**, if a star frame has as many vectors as the packing bound. -/
theorem isGreatest_dedup [Nonempty ι] (ht : IsStarFrame t)
    (hN : IsPackingBound E (Fintype.card ι)) (hη : 0 < η) (hM : 1 ≤ M) {rep : Finset E → E}
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) :
    IsGreatest (changeCounts (fun S => dedup rep S η) η M) (Fintype.card ι * (M - 1)) := by
  refine ⟨star_mem_changeCounts ht hη hM (dedup_isOutput hη.le hrep), ?_⟩
  rintro n ⟨S, z, -, h1, h2, rfl⟩
  exact card_changed_dedup_le hN hη hrep h1 h2

/-- **The exact value for each local rule and `M ≥ 3`**, if a star frame has as many vectors as the packing bound. -/
theorem isGreatest_localRule [Nonempty ι] (ht : IsStarFrame t)
    (hN : IsPackingBound E (Fintype.card ι)) (hη : 0 < η) (hM : 3 ≤ M)
    {out : Finset E → Finset E} (hout : IsLocalRule η out) :
    IsGreatest (changeCounts out η M) (Fintype.card ι * (M - 1)) := by
  refine ⟨star_mem_changeCounts ht hη (by omega) hout.isOutput, ?_⟩
  rintro n ⟨S, z, -, h1, h2, rfl⟩
  exact card_changed_le_of_three_le hN hη hout hM h1 h2

end Star

/-! ### The line, the sup norm and the Euclidean space -/

section Spaces

/-- **Packing on the line**: at most 2 points of `[-1, 1]` have pairwise distances more than 1. -/
theorem isPackingBound_real : IsPackingBound ℝ 2 := by
  classical
  intro T h1 h2
  have : T.card ≤ (univ : Finset Bool).card := by
    refine card_le_card_of_injOn (fun x => decide (0 ≤ x)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro s hs t ht hst
    by_contra hne
    have h3 := h2 s hs t ht hne
    have h4 := abs_le.1 (h1 s hs)
    have h5 := abs_le.1 (h1 t ht)
    simp only [decide_eq_decide] at hst
    rw [Real.norm_eq_abs, lt_abs] at h3
    by_cases h : 0 ≤ s
    · have := hst.1 h; rcases h3 with h3 | h3 <;> linarith [h4.2, h5.2]
    · have := not_le.1 fun h' => h (hst.2 h')
      rw [not_le] at h; rcases h3 with h3 | h3 <;> linarith [h4.1, h5.1]
  simpa using this

/-- **Packing for the sup norm**: at most `2 ^ d` points of the unit cube have pairwise distances more than 1. Two points with the same
signs have a distance of at most 1. -/
theorem isPackingBound_sup (d : ℕ) : IsPackingBound (Fin d → ℝ) (2 ^ d) := by
  classical
  intro T h1 h2
  have : T.card ≤ (univ : Finset (Fin d → Bool)).card := by
    refine card_le_card_of_injOn (fun x i => decide (0 ≤ x i)) (by simp) ?_
    intro s hs t ht hst
    by_contra hne
    refine absurd (h2 s hs t ht hne) (not_lt.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_))
    intro i
    have h4 := abs_le.1 ((norm_le_pi_norm s i).trans (h1 s hs))
    have h5 := abs_le.1 ((norm_le_pi_norm t i).trans (h1 t ht))
    have h6 := congrFun hst i
    simp only [decide_eq_decide] at h6
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    by_cases h : 0 ≤ s i
    · have := h6.1 h; constructor <;> linarith [h4.2, h5.2]
    · have := not_le.1 fun h' => h (h6.2 h')
      rw [not_le] at h; constructor <;> linarith [h4.1, h5.1]
  simpa using this

private theorem sign_sep {a b : ℝ} (ha : 3 / 4 < a) (hb : 3 / 4 < b) {p q : Bool} (h : p ≠ q) :
    1 < |a * (if p then 1 else -1) - b * (if q then 1 else -1)| := by
  rw [lt_abs]
  cases p <;> cases q <;> simp at h ⊢
  · right; linarith
  · left; linarith

private theorem abs_sign (p : Bool) : |(if p then 1 else -1 : ℝ)| = 1 := by
  cases p <;> simp

/-- The vectors `1` and `-1` are a star frame of the line. -/
theorem isStarFrame_real : IsStarFrame fun p : Bool => (if p then 1 else -1 : ℝ) := by
  refine ⟨fun p => by cases p <;> simp, fun p q h a b ha _ hb _ => ?_⟩
  simpa only [smul_eq_mul, Real.norm_eq_abs] using sign_sep ha hb h

/-- The `2 ^ d` sign vectors are a star frame for the sup norm. -/
theorem isStarFrame_sup (d : ℕ) [NeZero d] :
    IsStarFrame fun (s : Fin d → Bool) (i : Fin d) => (if s i then 1 else -1 : ℝ) := by
  refine ⟨fun s => ?_, fun s s' h a b ha _ hb _ => ?_⟩
  · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · exact (abs_sign (s i)).le
    · exact (abs_sign (s 0)).ge.trans (norm_le_pi_norm (fun i => (if s i then 1 else -1 : ℝ)) 0)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ i)
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using sign_sep ha hb hi

variable {η : ℝ} {M : ℕ}

/-- **The line.** For each fixed member rule `rep`, the largest number of changes for one new point is exactly `2 (M - 1)`. The value is
attained. -/
theorem real_isGreatest (hη : 0 < η) (hM : 1 ≤ M) {rep : Finset ℝ → ℝ}
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) :
    IsGreatest (changeCounts (fun S => dedup rep S η) η M) (2 * (M - 1)) := by
  simpa using isGreatest_dedup isStarFrame_real (by simpa using isPackingBound_real) hη hM hrep

/-- The line, for each local rule and `M ≥ 3`: the largest number of changes is exactly `2 (M - 1)`. -/
theorem real_isGreatest_localRule (hη : 0 < η) (hM : 3 ≤ M) {out : Finset ℝ → Finset ℝ}
    (hout : IsLocalRule η out) : IsGreatest (changeCounts out η M) (2 * (M - 1)) := by
  simpa using isGreatest_localRule isStarFrame_real (by simpa using isPackingBound_real) hη hM hout

/-- **The sup norm.** For each fixed member rule `rep`, the largest number of changes for one new point is exactly `2 ^ d (M - 1)`, and it is
attained. -/
theorem sup_isGreatest (d : ℕ) [NeZero d] (hη : 0 < η) (hM : 1 ≤ M)
    {rep : Finset (Fin d → ℝ) → (Fin d → ℝ)} (hrep : ∀ B, B.Nonempty → rep B ∈ B) :
    IsGreatest (changeCounts (fun S => dedup rep S η) η M) (2 ^ d * (M - 1)) := by
  simpa using isGreatest_dedup (isStarFrame_sup d) (by simpa using isPackingBound_sup d) hη hM hrep

/-- The sup norm, for each local rule and `M ≥ 3`. -/
theorem sup_isGreatest_localRule (d : ℕ) [NeZero d] (hη : 0 < η) (hM : 3 ≤ M)
    {out : Finset (Fin d → ℝ) → Finset (Fin d → ℝ)} (hout : IsLocalRule η out) :
    IsGreatest (changeCounts out η M) (2 ^ d * (M - 1)) := by
  simpa using
    isGreatest_localRule (isStarFrame_sup d) (by simpa using isPackingBound_sup d) hη hM hout

/-- The `2 d` vectors `± e_i` are a star frame of the Euclidean space. -/
theorem isStarFrame_euclidean (d : ℕ) :
    IsStarFrame fun q : Fin d × Bool =>
      EuclideanSpace.single q.1 (if q.2 then 1 else -1 : ℝ) := by
  refine ⟨fun q => by simpa using abs_sign q.2, ?_⟩
  rintro ⟨i, p⟩ ⟨j, q⟩ h a b ha _ hb _
  simp only
  by_cases hij : i = j
  · subst hij
    have hpq : p ≠ q := fun h' => h (by rw [h'])
    have h1 := sign_sep ha hb hpq
    refine h1.trans_le (le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ i))
    simp
  · have h1 : ‖a • EuclideanSpace.single i (if p then 1 else -1 : ℝ) -
        b • EuclideanSpace.single j (if q then 1 else -1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [@norm_sub_sq_real]
      have h0 : inner ℝ (a • EuclideanSpace.single i (if p then 1 else -1 : ℝ))
          (b • EuclideanSpace.single j (if q then 1 else -1 : ℝ)) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
        simp [hij]
      rw [h0, norm_smul, norm_smul]
      cases p <;> cases q <;> simp
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [h1]
    nlinarith

/-- **A lower bound for the Euclidean space**: `2 d (M - 1)` changes occur for one new point, for each rule. -/
theorem euclidean_mem_changeCounts (d : ℕ) [NeZero d] [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (hη : 0 < η) (hM : 1 ≤ M)
    {out : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d))}
    (hout : ∀ S, IsOutput S η (out S)) : 2 * d * (M - 1) ∈ changeCounts out η M := by
  have h := star_mem_changeCounts (isStarFrame_euclidean d) hη hM hout
  simpa [mul_comm] using h

end Spaces
/-! ### Footnote 5 for general parameters -/

section PrintedFails

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {ι : Type*}
  [Fintype ι] [Nonempty ι] {t : ι → E} {η : ℝ} {M : ℕ}

/-- The printed value of footnote 5 for a star set and the new point 0 is `M`. -/
theorem printedAddRemove_star (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M) :
    printedAddRemove (starSet t η M) (insert 0 (starSet t η M)) η = M := by
  rw [printedAddRemove, maxCluster_star ht hη hM, max_eq_left]
  exact maxCluster_le_iff.2 fun B hB => absurd hB (not_isGoodCluster_star_insert ht hη hM B)

/-- A star set has the printed value `M`, and `M - 1` records of each arm change for all outputs. -/
theorem exists_printed_star (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M) :
    ∃ S : Finset E, ∃ z ∉ S, (η ≤ 1 / 3 → ∀ x ∈ insert z S, ‖x‖ ≤ 1) ∧
      printedAddRemove S (insert z S) η = M ∧
      ∀ K K', IsOutput S η K → IsOutput (insert z S) η K' →
        (changed S K K').card = Fintype.card ι * (M - 1) :=
  ⟨starSet t η M, 0, zero_notMem_star ht hη,
    fun h x hx => (norm_le_of_mem_star ht hη x hx).trans (by linarith),
    printedAddRemove_star ht hη hM, fun _ _ => card_changed_star ht hη hM⟩

end General

variable {η : ℝ} {M : ℕ}

/-- **The inequality of footnote 5 as printed fails in the Euclidean unit ball**, the space of the paper, for each dimension `d ≥ 2`, each
`M ≥ 2` and each `η` in `(0, 1/3]`. For a data set and a new point in the unit ball, the printed value is `M`. For all outputs exactly
`2 d (M - 1)` records change, and this is more than `M`. -/
theorem euclidean_printed_lt (d : ℕ) (hd : 2 ≤ d) [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (hη : 0 < η) (h3 : η ≤ 1 / 3) (hM : 2 ≤ M) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), ∃ z ∉ S, (∀ x ∈ insert z S, ‖x‖ ≤ 1) ∧
      printedAddRemove S (insert z S) η = M ∧ M < 2 * d * (M - 1) ∧
      ∀ K K', IsOutput S η K → IsOutput (insert z S) η K' →
        (changed S K K').card = 2 * d * (M - 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S, z, hz, h1, h2, h4⟩ := exists_printed_star (isStarFrame_euclidean d) hη
    (by omega : 1 ≤ M)
  have h5 : Fintype.card (Fin d × Bool) = 2 * d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [h5] at h4
  refine ⟨S, z, hz, h1 h3, h2, ?_, h4⟩
  have := Nat.mul_le_mul_right (M - 1) (Nat.mul_le_mul_left 2 hd)
  omega

/-- **The inequality of footnote 5 as printed fails on the line for each `η > 0` and each `M ≥ 3`**: the printed value is `M`, and exactly
`2 (M - 1)` records change for all outputs. For `η ≤ 1/3` the points are in `[-1, 1]`. -/
theorem real_printed_lt (hη : 0 < η) (hM : 3 ≤ M) :
    ∃ S : Finset ℝ, ∃ z ∉ S, (η ≤ 1 / 3 → ∀ x ∈ insert z S, |x| ≤ 1) ∧
      printedAddRemove S (insert z S) η = M ∧ M < 2 * (M - 1) ∧
      ∀ K K', IsOutput S η K → IsOutput (insert z S) η K' →
        (changed S K K').card = 2 * (M - 1) := by
  obtain ⟨S, z, hz, h1, h2, h3⟩ := exists_printed_star isStarFrame_real hη (by omega : 1 ≤ M)
  rw [Fintype.card_bool] at h3
  exact ⟨S, z, hz, h1, h2, by omega, h3⟩

/-- The same for the sup norm on `ℝ^d`, for each `d ≥ 2` and `M ≥ 2`. Exactly `2 ^ d (M - 1)` records change. -/
theorem sup_printed_lt (d : ℕ) (hd : 2 ≤ d) (hη : 0 < η) (hM : 2 ≤ M) :
    ∃ S : Finset (Fin d → ℝ), ∃ z ∉ S, (η ≤ 1 / 3 → ∀ x ∈ insert z S, ‖x‖ ≤ 1) ∧
      printedAddRemove S (insert z S) η = M ∧ M < 2 ^ d * (M - 1) ∧
      ∀ K K', IsOutput S η K → IsOutput (insert z S) η K' →
        (changed S K K').card = 2 ^ d * (M - 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨S, z, hz, h1, h2, h3⟩ := exists_printed_star (isStarFrame_sup d) hη (by omega : 1 ≤ M)
  have h5 : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [h5] at h3
  refine ⟨S, z, hz, h1, h2, ?_, h3⟩
  have := Nat.mul_le_mul_right (M - 1) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hd)
  omega

end PrintedFails

/-! ### The literal reading: only one member of each good cluster is kept

The words of Section 4.1 of the paper, read literally, say this: the output has the centre of each good cluster and no other point. The
definition here is weaker: it permits any one member of each good cluster. -/

section Literal

/-- `K` is an output of the literal reading: one member of each good cluster, and no point outside the good clusters. -/
structure IsLiteralOutput {E : Type*} [PseudoMetricSpace E] (S : Finset E) (η : ℝ)
    (K : Finset E) : Prop where
  subset : K ⊆ S
  covered : ∀ x ∈ K, ∃ B, IsGoodCluster S η B ∧ x ∈ B
  one : ∀ B, IsGoodCluster S η B → ∃! c, c ∈ K ∧ c ∈ B

/-- Each data set has an output of the literal reading. -/
theorem exists_isLiteralOutput {E : Type*} [PseudoMetricSpace E] {η : ℝ} (hη : 0 ≤ η)
    (S : Finset E) : ∃ K, IsLiteralOutput S η K := by
  classical
  obtain ⟨K, hK⟩ := exists_isCentreOutput hη S
  refine ⟨K.filter fun x => ∃ B, IsGoodCluster S η B ∧ x ∈ B,
    (filter_subset _ _).trans hK.subset, fun x hx => (mem_filter.1 hx).2, fun B hB => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hK.one B hB
  exact ⟨c, ⟨mem_filter.2 ⟨hc.1, B, hB, hc.2⟩, hc.2⟩,
    fun x hx => hc' x ⟨(mem_filter.1 hx.1).1, hx.2⟩⟩

/-- For a star set and the new point 0, the literal reading removes the kept member of each arm. So one record of each arm changes. -/
theorem card_changed_star_literal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → E} {η : ℝ} {M : ℕ}
    (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M) {K K' : Finset E}
    (hK : IsLiteralOutput (starSet t η M) η K)
    (hK' : IsLiteralOutput (insert 0 (starSet t η M)) η K') :
    (changed (starSet t η M) K K').card = Fintype.card ι := by
  have hno := not_isGoodCluster_star_insert ht hη hM
  -- all points of a star set are in good clusters, so `K` is also an output of the other reading
  have hO : IsOutput (starSet t η M) η K := by
    refine ⟨hK.subset, fun x hx h => ?_, hK.one⟩
    obtain ⟨i, j, rfl⟩ := mem_star.1 hx
    exact absurd ((good_pt ht hη i j).self_mem hη.le) (h _ (good_pt ht hη i j).isGoodCluster)
  obtain ⟨L, hL⟩ := exists_isCentreOutput hη.le (insert 0 (starSet t η M))
  have h1 := card_changed_star ht hη hM hO hL.toIsOutput
  have h2 : changed (starSet t η M) K L = starSet t η M \ K := by
    ext x
    rw [mem_changed, mem_sdiff]
    refine and_congr_right fun hx => ?_
    have : x ∈ L := hL.keep x (mem_insert_of_mem hx) fun B hB => absurd hB (hno B)
    tauto
  have h3 : changed (starSet t η M) K K' = K := by
    ext x
    have : x ∉ K' := fun h => by
      obtain ⟨B, hB, -⟩ := hK'.covered x h
      exact hno B hB
    have := @hK.subset x
    rw [mem_changed]
    tauto
  have h4 := card_sdiff_add_card_eq_card hK.subset
  rw [← h2, h1, card_star ht hη] at h4
  rw [h3]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_add, mul_one] at h4
  omega

/-- **The printed value of footnote 5 also fails for the literal reading.** In the Euclidean unit ball of the dimension `d`, for `M < 2 d` and
`η` in `(0, 1/3]`: the printed value is `M`, and exactly `2 d` records change. For `d = 1` and `M = 1` this is 2 against 1. -/
theorem euclidean_literal_printed_lt (d : ℕ) [DecidableEq (EuclideanSpace ℝ (Fin d))] {η : ℝ}
    {M : ℕ} (hη : 0 < η) (h3 : η ≤ 1 / 3) (hM : 1 ≤ M) (hd : M < 2 * d) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)), ∃ z ∉ S, (∀ x ∈ insert z S, ‖x‖ ≤ 1) ∧
      printedAddRemove S (insert z S) η = M ∧
      ∀ K K', IsLiteralOutput S η K → IsLiteralOutput (insert z S) η K' →
        (changed S K K').card = 2 * d := by
  have : NeZero d := ⟨by omega⟩
  have ht := isStarFrame_euclidean d
  refine ⟨starSet _ η M, 0, zero_notMem_star ht hη,
    fun x hx => (norm_le_of_mem_star ht hη x hx).trans (by linarith),
    printedAddRemove_star ht hη hM, fun K K' hK hK' => ?_⟩
  rw [card_changed_star_literal ht hη hM hK hK', Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

end Literal

/-! ### Clusters of two points and the choice between good centres -/

section CentreRuleTwo

/-- Two pairs of points. Each point is a good centre for `η = 10`. -/
noncomputable def pairSet : Finset ℝ := {29, 31, -29, -31}

private theorem mem_pairSet {x : ℝ} : x ∈ pairSet ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (x = 29 * s ∨ x = 31 * s) := by
  simp only [pairSet, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by norm_num⟩
  · rintro ⟨s, rfl | rfl, rfl | rfl⟩ <;> norm_num

private theorem nbhd_pair {s : ℝ} (hs : s = 1 ∨ s = -1) {c r : ℝ} (hc : c = 29 * s ∨ c = 31 * s)
    (h1 : 10 ≤ r) (h2 : r ≤ 30) : nbhd pairSet c r = {29 * s, 31 * s} := by
  ext x
  rw [mem_nbhd, mem_pairSet, mem_insert, mem_singleton, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨⟨u, hu, hx⟩, h3, h4⟩
    rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hx with rfl | rfl <;> first | (left; rfl) | (right; rfl) | (exfalso; linarith)
  · intro hx
    refine ⟨⟨s, hs, hx⟩, ?_⟩
    rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;>
      constructor <;> linarith

private theorem good_pair {s : ℝ} (hs : s = 1 ∨ s = -1) {c : ℝ} (hc : c = 29 * s ∨ c = 31 * s) :
    IsGoodCentre pairSet 10 c :=
  ⟨mem_pairSet.2 ⟨s, hs, hc⟩, by
    rw [nbhd_pair hs hc le_rfl (by norm_num), nbhd_pair hs hc (by norm_num) (by norm_num)]⟩

private theorem far_pair {s : ℝ} (hs : s = 1 ∨ s = -1) : 3 * 10 < dist 0 (31 * s) := by
  rcases hs with rfl | rfl <;> norm_num [Real.dist_eq]

private theorem not_good_pair {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ¬IsGoodCentre (insert 0 pairSet) 10 (29 * s) := by
  apply not_isGoodCentre_insert <;> rcases hs with rfl | rfl <;> norm_num [Real.dist_eq]

private theorem not_good_zero : ¬IsGoodCentre (insert 0 pairSet) 10 0 := by
  rintro ⟨-, h⟩
  have h1 : (29 : ℝ) ∈ nbhd (insert 0 pairSet) 0 10 := by
    rw [h, mem_nbhd]
    exact ⟨mem_insert_of_mem (by simp [pairSet]), by norm_num [Real.dist_eq]⟩
  have := (mem_nbhd.1 h1).2
  norm_num [Real.dist_eq] at this

private theorem card_pair_le (s : ℝ) : ({29 * s, 31 * s} : Finset ℝ).card ≤ 2 := card_le_two

private theorem clustersLE_pairSet : ClustersLE pairSet 10 2 := by
  rintro B ⟨c, hc, rfl⟩
  obtain ⟨s, hs, h⟩ := mem_pairSet.1 hc.1
  rw [nbhd_pair hs h le_rfl (by norm_num)]
  exact card_pair_le s

private theorem clustersLE_pairSet_insert : ClustersLE (insert 0 pairSet) 10 2 := by
  rintro B ⟨c, hc, rfl⟩
  rcases mem_insert.1 hc.1 with rfl | h
  · exact absurd hc not_good_zero
  obtain ⟨s, hs, rfl | rfl⟩ := mem_pairSet.1 h
  · exact absurd hc (not_good_pair hs)
  · rw [nbhd_insert_far (by linarith [far_pair hs]), nbhd_pair hs (Or.inr rfl) le_rfl (by norm_num)]
    exact card_pair_le s

/-- **The value `N max(M - 1, 2)` is attained for `M = 2` on the line.** For `η = 10` there is a centre rule with the maximum 4. The rule of
the proof keeps a good centre with the smallest absolute value. With the point 0, the points `29` and `-29` are not good centres, but `31` and `-31` are. So both kept points change, and 4 records change.
-/
theorem real_centreRule_two :
    ∃ sel : Finset ℝ → ℝ, (∀ C, C.Nonempty → sel C ∈ C) ∧
      IsGreatest (changeCounts (fun S => dedupCentre sel S 10) 10 2) 4 := by
  classical
  have hex : ∀ C : Finset ℝ, ∃ x, C.Nonempty → x ∈ C ∧ ∀ y ∈ C, |x| ≤ |y| := by
    intro C
    by_cases hC : C.Nonempty
    · obtain ⟨x, hx, h⟩ := exists_min_image C (fun x => |x|) hC
      exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose sel hsel using hex
  have hsel' : ∀ C, C.Nonempty → sel C ∈ C := fun C hC => (hsel C hC).1
  refine ⟨sel, hsel', ⟨pairSet, 0, ?_, clustersLE_pairSet, clustersLE_pairSet_insert, ?_⟩, ?_⟩
  · norm_num [pairSet]
  · have hall : changed pairSet (dedupCentre sel pairSet 10)
        (dedupCentre sel (insert 0 pairSet) 10) = pairSet := by
      refine Subset.antisymm (fun x hx => (mem_changed.1 hx).1) fun x hx => ?_
      refine mem_changed.2 ⟨hx, ?_⟩
      obtain ⟨s, hs, hxs⟩ := mem_pairSet.1 hx
      set B : Finset ℝ := {29 * s, 31 * s} with hB
      have hxB : x ∈ B := by simpa [hB] using hxs
      have g1 : IsGoodCluster pairSet 10 B :=
        ⟨_, good_pair hs (Or.inl rfl), nbhd_pair hs (Or.inl rfl) le_rfl (by norm_num)⟩
      have g2 : IsGoodCentre (insert 0 pairSet) 10 (31 * s) :=
        (isGoodCentre_insert_far (by norm_num) (mem_pairSet.2 ⟨s, hs, Or.inr rfl⟩)
          (far_pair hs)).2 (good_pair hs (Or.inr rfl))
      have g2' : nbhd (insert 0 pairSet) (31 * s) 10 = B := by
        rw [nbhd_insert_far (by linarith [far_pair hs]),
          nbhd_pair hs (Or.inr rfl) le_rfl (by norm_num)]
      have h29 : 29 * s ∈ centres pairSet 10 B :=
        mem_centres.2 ⟨good_pair hs (Or.inl rfl), nbhd_pair hs (Or.inl rfl) le_rfl (by norm_num)⟩
      have c1 : sel (centres pairSet 10 B) = 29 * s := by
        have h1 := hsel _ ⟨_, h29⟩
        have h2 := h1.2 _ h29
        have h3 := (mem_centres.1 h1.1)
        have h4 : sel (centres pairSet 10 B) ∈ B := by
          have := h3.1.self_mem (by norm_num)
          rwa [h3.2] at this
        rcases mem_insert.1 h4 with h | h
        · exact h
        · rw [mem_singleton.1 h] at h2
          rcases hs with rfl | rfl <;> norm_num at h2
      have c2 : sel (centres (insert 0 pairSet) 10 B) = 31 * s := by
        have h31 : 31 * s ∈ centres (insert 0 pairSet) 10 B := mem_centres.2 ⟨g2, g2'⟩
        have h3 := mem_centres.1 (hsel _ ⟨_, h31⟩).1
        have h4 : sel (centres (insert 0 pairSet) 10 B) ∈ B := by
          have := h3.1.self_mem (by norm_num)
          rwa [h3.2] at this
        rcases mem_insert.1 h4 with h | h
        · exact absurd h3.1 (h ▸ not_good_pair hs)
        · exact mem_singleton.1 h
      rw [mem_dedupCentre_of_mem (by norm_num) g1 hxB,
        mem_dedupCentre_of_mem (by norm_num) ⟨_, g2, g2'⟩ hxB, c1, c2]
      have hne : 29 * s ≠ 31 * s := by rcases hs with rfl | rfl <;> norm_num
      rcases hxs with rfl | rfl
      · simp [hne]
      · simp [hne.symm]
    simp only [hall]
    unfold pairSet
    norm_num
  · rintro n ⟨S, z, -, h1, h2, rfl⟩
    have h3 : 2 * max (2 - 1) 2 = 4 := by norm_num
    exact h3 ▸ card_changed_le (out := fun S => dedupCentre sel S 10) isPackingBound_real
      (by norm_num) (dedupCentre_isLocalRule (by norm_num) hsel') h1 h2

end CentreRuleTwo

/-! ### Clipped sums after the removal -/

section Training

variable {E : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum of the clipped vectors `g x` of the records that the rule keeps. The vector of a record depends on the record only. -/
noncomputable def dedupClipSum (out : Finset E → Finset E) (C : ℝ) (g : E → V)
    (S : Finset E) : V := ∑ x ∈ out S, clip C (g x)

/-- Add or remove one point, for data sets whose good clusters have at most `M` points. This is the collection `L` of the paper for a bound
`M`. -/
def BoundedAdj [PseudoMetricSpace E] [DecidableEq E] (η : ℝ) (M : ℕ) (S S' : Finset E) : Prop :=
  ClustersLE S η M ∧ ClustersLE S' η M ∧
    ((∃ z ∉ S, S' = insert z S) ∨ ∃ z ∉ S', S = insert z S')

/-- The clipped sum changes by at most `C` for each changed record and for the new point. -/
theorem dist_dedupClipSum_le [PseudoMetricSpace E] [DecidableEq E] {η C : ℝ}
    {out : Finset E → Finset E} (hout : ∀ S, IsOutput S η (out S)) (hC : 0 ≤ C) (g : E → V)
    (S : Finset E) (z : E) :
    dist (dedupClipSum out C g S) (dedupClipSum out C g (insert z S)) ≤
      ((changed S (out S) (out (insert z S))).card + 1) * C := by
  have hsum : ∀ T : Finset E, ‖∑ x ∈ T, clip C (g x)‖ ≤ T.card * C := fun T =>
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => norm_clip_le hC _).trans
      (by rw [nsmul_eq_mul]))
  set K := out S
  set K' := out (insert z S)
  have h1 : (K \ K' ∪ K' \ K).card ≤ (changed S K K').card + 1 := by
    refine (card_le_card fun x hx => ?_).trans (card_insert_le z _)
    rw [mem_insert, mem_changed]
    rw [mem_union, mem_sdiff, mem_sdiff] at hx
    rcases hx with hx | hx
    · exact Or.inr ⟨(hout S).subset hx.1, by tauto⟩
    · rcases mem_insert.1 ((hout _).subset hx.1) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, by tauto⟩
  rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' =>
    (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1)] at h1
  have h2 : ((K \ K').card : ℝ) + (K' \ K).card ≤ (changed S K K').card + 1 := by
    exact_mod_cast h1
  rw [dist_eq_norm, dedupClipSum, dedupClipSum, ← sum_sdiff_sub_sum_sdiff]
  calc _ ≤ ‖∑ x ∈ K \ K', clip C (g x)‖ + ‖∑ x ∈ K' \ K, clip C (g x)‖ := norm_sub_le _ _
    _ ≤ (K \ K').card * C + (K' \ K).card * C := add_le_add (hsum _) (hsum _)
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h2 hC

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {rep : Finset E → E} {η C σ μ : ℝ} {M N : ℕ}

/-- **The sensitivity of the clipped sum after the removal** is at most `(N (M - 1) + 1) C`. -/
theorem sens_dedupClipSum (hN : IsPackingBound E N) (hη : 0 < η)
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) (hC : 0 ≤ C) (g : E → V) :
    Sens (BoundedAdj η M) (((N * (M - 1) : ℕ) + 1) * C)
      (dedupClipSum (fun S => dedup rep S η) C g) := by
  have key : ∀ S z, ClustersLE S η M → ClustersLE (insert z S) η M →
      dist (dedupClipSum (fun S => dedup rep S η) C g S)
        (dedupClipSum (fun S => dedup rep S η) C g (insert z S)) ≤
          ((N * (M - 1) : ℕ) + 1) * C := by
    intro S z h1 h2
    refine (dist_dedupClipSum_le (dedup_isOutput hη.le hrep) hC g S z).trans ?_
    have h3 : ((changed S (dedup rep S η) (dedup rep (insert z S) η)).card : ℝ) ≤
        (N * (M - 1) : ℕ) := by exact_mod_cast card_changed_dedup_le hN hη hrep h1 h2
    exact mul_le_mul_of_nonneg_right (by linarith) hC
  rintro S S' ⟨h1, h2, ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩⟩
  · exact key S z h1 h2
  · rw [dist_comm]; exact key S' z h2 h1

/-- A star set attains the sensitivity if all records have the same vector `u` of the norm `C`. -/
theorem dist_dedupClipSum_star {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → E}
    (ht : IsStarFrame t) (hη : 0 < η) (hM : 1 ≤ M) (hrep : ∀ B, B.Nonempty → rep B ∈ B)
    {u : V} (hu : ‖u‖ = C) :
    dist (dedupClipSum (fun S => dedup rep S η) C (fun _ => u) (starSet t η M))
      (dedupClipSum (fun S => dedup rep S η) C (fun _ => u) (insert 0 (starSet t η M))) =
        ((Fintype.card ι * (M - 1) : ℕ) + 1) * C := by
  set S := starSet t η M
  have hK := dedup_isOutput hη.le hrep S
  have hK' := dedup_isOutput hη.le hrep (insert 0 S)
  have h1 := card_changed_star ht hη hM hK hK'
  have h2 : dedup rep (insert 0 S) η = insert 0 S := hK'.subset.antisymm fun x hx =>
    hK'.keep x hx fun B hB => absurd hB (not_isGoodCluster_star_insert ht hη hM B)
  have h3 : changed S (dedup rep S η) (dedup rep (insert 0 S) η) = S \ dedup rep S η := by
    ext x
    rw [mem_changed, h2, mem_sdiff, mem_insert]
    tauto
  have h4 := card_sdiff_add_card_eq_card hK.subset
  rw [← h3, h1] at h4
  have h5 : ((insert 0 S).card : ℝ) =
      (Fintype.card ι * (M - 1) : ℕ) + (dedup rep S η).card + 1 := by
    rw [card_insert_of_notMem (zero_notMem_star ht hη), ← h4]; push_cast; ring
  simp only [dedupClipSum, sum_const, h2, clip_of_norm_le hu.le, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [dist_eq_norm, ← sub_smul, norm_smul, hu, h5, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
  · ring
  · have : (0 : ℝ) ≤ (Fintype.card ι * (M - 1) : ℕ) := Nat.cast_nonneg _
    linarith

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The clipped sum with Gaussian noise after the removal is `(N (M - 1) + 1) C / σ`-GDP. -/
theorem training_gdp (hN : IsPackingBound E N) (hη : 0 < η)
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) (hC : 0 ≤ C) (hσ : 0 < σ) (g : E → W) :
    DP (BoundedAdj η M) (Curve.gdp (((N * (M - 1) : ℕ) + 1) * C / σ))
      ((ShiftNoise.ofGDP (isoGaussian W σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (dedupClipSum (fun S => dedup rep S η) C g)) :=
  gaussian_mechanism_gdp_iso hσ (sens_dedupClipSum hN hη hrep hC g)

/-- If a star frame has as many vectors as the packing bound, the GDP parameter of `training_gdp` is the best one for equal vectors. -/
theorem training_gdp_iff {ι : Type*} [Fintype ι] [Nonempty ι] {t : ι → E} (ht : IsStarFrame t)
    (hN : IsPackingBound E (Fintype.card ι)) (hη : 0 < η) (hM : 1 ≤ M)
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) (hC : 0 < C) (hσ : 0 < σ) {u : W} (hu : ‖u‖ = C) :
    DP (BoundedAdj η M) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian W σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (dedupClipSum (fun S => dedup rep S η) C fun _ => u)) ↔
      ((Fintype.card ι * (M - 1) : ℕ) + 1) * C / σ ≤ μ := by
  refine gaussian_mechanism_gdp_iff hσ (by positivity) (sens_dedupClipSum hN hη hrep hC.le _)
    ⟨starSet t η M, insert 0 (starSet t η M), ⟨?_, ?_, Or.inl ⟨0, zero_notMem_star ht hη, rfl⟩⟩,
      dist_dedupClipSum_star ht hη hM hrep hu⟩
  · exact maxCluster_le_iff.1 (maxCluster_star ht hη hM).le
  · exact fun B hB => absurd hB (not_isGoodCluster_star_insert ht hη hM B)

/-- On the line, `(2 (M - 1) + 1) C / σ` is the best GDP parameter for equal vectors of the norm `C`. -/
theorem real_training_gdp_iff {rep : Finset ℝ → ℝ} (hη : 0 < η) (hM : 1 ≤ M)
    (hrep : ∀ B, B.Nonempty → rep B ∈ B) (hC : 0 < C) (hσ : 0 < σ) {u : W} (hu : ‖u‖ = C) :
    DP (BoundedAdj η M) (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian W σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (dedupClipSum (fun S => dedup rep S η) C fun _ => u)) ↔
      ((2 * (M - 1) : ℕ) + 1) * C / σ ≤ μ := by
  have h := training_gdp_iff (μ := μ) isStarFrame_real (by simpa using isPackingBound_real) hη hM
    hrep hC hσ hu
  rwa [Fintype.card_bool] at h

end Training

end DPLean.NearDuplicateRemoval
