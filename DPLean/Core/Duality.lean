import DPLean.Core.Capacity

/-!
# Strong duality for the capacity linear program

`DPLean.Core.Capacity` proves weak duality: the total weight `Σ_i v i` of a feasible
weight vector is at most the cost `Σ_u cap u * y u` of each fractional cover `y`.
This file proves that the bound is reached: there are a feasible `v` and a cover `y`
with the same value.

## Proof outline

1. The cover LP has a cheapest cover `y*` (`exists_min_cover`). We may cap the prices at
   `1` without a larger cost, so we minimize a continuous function on a compact set.
   Let `D` be its cost.
2. The set `O` of pairs `(b, τ)` such that some price vector `z ≥ 0` has
   `cover_i z > b i` for each record and cost `< τ` is open and convex. The point
   `(1, D)` is not in `O`, by the choice of `y*`.
3. Geometric Hahn–Banach gives a linear functional `(a, β)` that separates `O` from
   `(1, D)`. The price vector `z = 2` is strictly feasible (each record is in a group),
   so `β < 0` (a Slater argument on the cover side, which needs no condition on `cap`).
   Then `v = a / (-β)` is a feasible weight vector with `Σ v ≥ D`. Weak duality gives
   equality.

## Main results

* `Grouping.exists_min_cover`: a cheapest fractional cover exists.
* `Grouping.strong_duality`: a feasible `v` and a cover `y` with the same value.
* `Grouping.isGreatest_isLeast`: the largest total weight equals the smallest cover cost.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] {U : Type*} [Fintype U]

namespace Grouping

/-- The total price `Σ_{u ∋ i} y u` of the groups of record `i`. -/
private noncomputable def cov (G : Grouping ι U) (y : U → ℝ) (i : ι) : ℝ :=
  ∑ u, (G.groupsOf i).indicator y u

omit [Fintype ι] in
/-- The total price of the groups of a record is linear in the prices. -/
private theorem cov_add_smul (G : Grouping ι U) (y z : U → ℝ) (a b : ℝ) (i : ι) :
    G.cov (a • y + b • z) i = a * G.cov y i + b * G.cov z i := by
  classical
  simp only [cov, Set.indicator_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

omit [Fintype ι] in
/-- The total price of the groups of a record is continuous in the prices. -/
private theorem continuous_cov (G : Grouping ι U) (i : ι) :
    Continuous fun y : U → ℝ => G.cov y i := by
  refine continuous_finsetSum _ fun u _ => ?_
  by_cases h : u ∈ G.groupsOf i
  · simp only [Set.indicator_of_mem h]; exact continuous_apply u
  · simp only [Set.indicator_of_notMem h]; exact continuous_const

omit [Fintype ι] in
/-- With nonnegative prices, the total price of the groups of `i` is at least the price
of one of its groups. -/
private theorem le_cov (G : Grouping ι U) {y : U → ℝ} (hy : ∀ u, 0 ≤ y u) {i : ι} {u : U}
    (hiu : G.mem i u) : y u ≤ G.cov y i := by
  have hnn : ∀ u' ∈ (univ : Finset U), 0 ≤ (G.groupsOf i).indicator y u' := fun u' _ =>
    Set.indicator_nonneg (fun u' _ => hy u') u'
  have h := Finset.single_le_sum hnn (mem_univ u)
  rwa [Set.indicator_of_mem (show u ∈ G.groupsOf i from hiu)] at h

/-- Exchange of the order of summation: `Σ_i a i * cover_i y = Σ_u y u * weight_u a`. -/
private theorem sum_cov_mul(G : Grouping ι U) (y : U → ℝ) (a : ι → ℝ) :
    ∑ i, G.cov y i * a i = ∑ u, y u * G.weight a u := by
  classical
  simp only [cov, weight, Set.indicator_apply, groupsOf, records, Set.mem_ofPred_eq,
    sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

omit [Fintype U] in
/-- Dividing all weights by `γ` divides the weight of each group by `γ`. -/
private theorem weight_div (G : Grouping ι U) (a : ι → ℝ) (γ : ℝ) (u : U) :
    G.weight (fun i => a i / γ) u = G.weight a u / γ := by
  unfold weight
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ G.records u
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

omit [Fintype ι] in
/-- Capping the prices of a fractional cover at `1` gives a fractional cover. -/
private theorem fracCover_min_one (G : Grouping ι U) {y : U → ℝ} (hy : G.FracCover y) :
    G.FracCover fun u => min (y u) 1 := by
  refine ⟨fun u => le_min (hy.nonneg u) zero_le_one, fun i => ?_⟩
  by_cases h : ∃ u ∈ G.groupsOf i, 1 ≤ y u
  · obtain ⟨u, hu, h1⟩ := h
    have := G.le_cov (y := fun u => min (y u) 1)
      (fun u => le_min (hy.nonneg u) zero_le_one) (i := i) hu
    simp only [min_eq_right h1] at this
    exact this
  · push Not at h
    calc (1 : ℝ) ≤ ∑ u, (G.groupsOf i).indicator y u := hy.cover i
      _ = _ := by
        refine sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ G.groupsOf i
        · simp only [Set.indicator_of_mem hu, min_eq_left (h u hu).le]
        · simp only [Set.indicator_of_notMem hu]

omit [Fintype ι] in
/-- **A cheapest fractional cover exists.** If the capacities are nonnegative and each
record is in at least one group, some fractional cover has the smallest cost
`Σ_u cap u * y u` among all fractional covers. -/
theorem exists_min_cover (G : Grouping ι U) {cap : U → ℝ} (hcap : ∀ u, 0 ≤ cap u)
    (hcov : ∀ i, ∃ u, G.mem i u) :
    ∃ y, G.FracCover y ∧
      ∀ y', G.FracCover y' → ∑ u, cap u * y u ≤ ∑ u, cap u * y' u := by
  -- covers with prices in `[0, 1]` form a compact set
  let S : Set (U → ℝ) := Set.Icc 0 1 ∩ {y | ∀ i, 1 ≤ G.cov y i}
  have hS : IsCompact S := by
    refine isCompact_Icc.inter_right ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (G.continuous_cov i)
  have hmemS : ∀ y, G.FracCover y → (fun u => min (y u) 1) ∈ S := by
    intro y hy
    have h := G.fracCover_min_one hy
    exact ⟨⟨fun u => h.nonneg u, fun u => min_le_right _ _⟩, h.cover⟩
  have hone : G.FracCover fun _ => (1 : ℝ) := by
    refine ⟨fun _ => zero_le_one, fun i => ?_⟩
    obtain ⟨u, hu⟩ := hcov i
    exact G.le_cov (y := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hu
  have hcont : Continuous fun y : U → ℝ => ∑ u, cap u * y u := by fun_prop
  obtain ⟨y, hyS, hmin⟩ := hS.exists_isMinOn ⟨_, hmemS _ hone⟩ hcont.continuousOn
  have hyc : G.FracCover y := ⟨fun u => hyS.1.1 u, hyS.2⟩
  refine ⟨y, hyc, fun y' hy' => ?_⟩
  calc ∑ u, cap u * y u ≤ ∑ u, cap u * min (y' u) 1 := hmin (hmemS y' hy')
    _ ≤ ∑ u, cap u * y' u :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hcap u)

/-- **Strong duality for the capacity LP.** If the capacities are nonnegative and each
record is in at least one group, there are a feasible weight vector and a fractional
cover with the same value. So the bound of `weak_duality` is reached. -/
theorem strong_duality (G : Grouping ι U) {cap : U → ℝ} (hcap : ∀ u, 0 ≤ cap u)
    (hcov : ∀ i, ∃ u, G.mem i u) :
    ∃ (v : ι → ℝ) (y : U → ℝ), G.Feasible cap v ∧ G.FracCover y ∧
      ∑ i, v i = ∑ u, cap u * y u := by
  classical
  obtain ⟨y, hy, hmin⟩ := G.exists_min_cover hcap hcov
  set D := ∑ u, cap u * y u with hD
  -- Step 1: the open convex set `O` of pairs `(b, τ)` dominated by some price vector
  let O : Set ((ι → ℝ) × ℝ) := ⋃ z : {z : U → ℝ // ∀ u, 0 ≤ z u},
    {p | (∀ i, p.1 i < G.cov z.1 i) ∧ ∑ u, cap u * z.1 u < p.2}
  have hOopen : IsOpen O := by
    refine isOpen_iUnion fun z => ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  have hOconv : Convex ℝ O := by
    rw [convex_iff_forall_pos]
    intro p hp q hq s t hs ht hst
    simp only [O, Set.mem_iUnion, Set.mem_ofPred_eq] at hp hq ⊢
    obtain ⟨⟨z, hz⟩, hp1, hp2⟩ := hp
    obtain ⟨⟨w, hw⟩, hq1, hq2⟩ := hq
    refine ⟨⟨s • z + t • w, fun u => ?_⟩, fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs.le (hz u)) (mul_nonneg ht.le (hw u))
    · simp only [G.cov_add_smul, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have := hp1 i; have := hq1 i
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, sum_add_distrib]
      have e1 : ∑ u, cap u * (s * z u) = s * ∑ u, cap u * z u := by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      have e2 : ∑ u, cap u * (t * w u) = t * ∑ u, cap u * w u := by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      rw [e1, e2]
      nlinarith
  -- the point `(1, D)` is not in `O`, because `y` is a cheapest cover
  have hx : ((fun _ => (1 : ℝ)), D) ∉ O := by
    intro hmem
    simp only [O, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨⟨z, hz⟩, h1, h2⟩ := hmem
    have := hmin z ⟨hz, fun i => (h1 i).le⟩
    linarith
  -- Step 2: separation
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hOconv hOopen hx
  set a : ι → ℝ := fun i => f ((Pi.single i 1 : ι → ℝ), 0) with ha_def
  set β : ℝ := f (0, 1) with hβ_def
  have hfeq : ∀ (b : ι → ℝ) (τ : ℝ), f (b, τ) = ∑ i, b i * a i + τ * β := by
    intro b τ
    have hbτ : (b, τ) = ∑ i, b i • ((Pi.single i 1 : ι → ℝ), (0 : ℝ))
        + τ • ((0 : ι → ℝ), (1 : ℝ)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hbτ, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, a, β]
  have key : ∀ z : U → ℝ, (∀ u, 0 ≤ z u) → ∀ (b : ι → ℝ) (τ : ℝ),
      (∀ i, b i < G.cov z i) → ∑ u, cap u * z u < τ →
      ∑ i, b i * a i + τ * β < ∑ i, a i + D * β := by
    intro z hz b τ hb hτ
    have hmem : (b, τ) ∈ O := by
      simp only [O, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨⟨z, hz⟩, hb, hτ⟩
    have := hf _ hmem
    rw [hfeq, hfeq] at this
    simpa using this
  -- the strictly feasible price vector `2`
  let z₂ : U → ℝ := fun _ => 2
  have hz₂ : ∀ u, 0 ≤ z₂ u := fun _ => by norm_num [z₂]
  have hcov₂ : ∀ i, (1 : ℝ) < G.cov z₂ i := by
    intro i
    obtain ⟨u, hu⟩ := hcov i
    have := G.le_cov hz₂ hu
    simp only [z₂] at this
    linarith
  set C₂ := ∑ u, cap u * z₂ u
  -- Step 3: `β < 0`
  have hβ : β < 0 := by
    by_contra hβ
    push Not at hβ
    have h := key z₂ hz₂ (fun _ => 1) (max (C₂ + 1) (D + 1)) hcov₂
      (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hm : D + 1 ≤ max (C₂ + 1) (D + 1) := le_max_right _ _
    simp only [one_mul] at h
    nlinarith
  -- `a ≥ 0`
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    by_contra hai
    push Not at hai
    set t := |(D - (C₂ + 1)) * β| / (-a i) with ht
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (by linarith)
    have hta : t * a i = -|(D - (C₂ + 1)) * β| := by
      rw [ht, div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
    have h := key z₂ hz₂ (fun j => 1 - t * (if j = i then 1 else 0)) (C₂ + 1)
      (fun j => lt_of_le_of_lt (by split_ifs <;> nlinarith) (hcov₂ j)) (by linarith)
    have hsum : ∑ j, (1 - t * (if j = i then 1 else 0)) * a j = ∑ j, a j - t * a i := by
      simp only [sub_mul, one_mul, sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [hsum, hta] at h
    have := le_abs_self ((D - (C₂ + 1)) * β)
    nlinarith
  -- the separation inequality, closed form: for all `z ≥ 0`
  have hmain : ∀ z : U → ℝ, (∀ u, 0 ≤ z u) →
      ∑ i, G.cov z i * a i + (∑ u, cap u * z u) * β ≤ ∑ i, a i + D * β := by
    intro z hz
    have hK : 0 < ∑ i, a i - β := by
      have := sum_nonneg fun i (_ : i ∈ univ) => ha i
      linarith
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set ε' := ε / (∑ i, a i - β)
    have hε' : 0 < ε' := div_pos hε hK
    have h := key z hz (fun i => G.cov z i - ε') (∑ u, cap u * z u + ε')
      (fun i => by linarith) (by linarith)
    have hexp : ∑ i, (G.cov z i - ε') * a i + (∑ u, cap u * z u + ε') * β
        = ∑ i, G.cov z i * a i + (∑ u, cap u * z u) * β - ε' * (∑ i, a i - β) := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]; ring
    have hεK : ε' * (∑ i, a i - β) = ε := div_mul_cancel₀ _ hK.ne'
    rw [hexp, hεK] at h
    linarith
  -- Step 4: `v = a / (-β)` is feasible with total weight at least `D`
  have hz0 := hmain 0 (fun _ => le_rfl)
  rw [G.sum_cov_mul] at hz0
  simp only [Pi.zero_apply, zero_mul, mul_zero, sum_const_zero, zero_add] at hz0
  have hwa : ∀ u, G.weight a u ≤ -β * cap u := by
    intro u
    by_contra hwu
    push Not at hwu
    set q := G.weight a u + β * cap u with hq
    have hq0 : 0 < q := by rw [hq]; linarith
    set R := ∑ i, a i + D * β
    set t := (|R| + 1) / q with ht
    have htq : t * q = |R| + 1 := div_mul_cancel₀ _ hq0.ne'
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hq0.le
    have h := hmain (fun u' => t * (if u' = u then 1 else 0))
      (fun u' => mul_nonneg ht0 (by split_ifs <;> norm_num))
    rw [G.sum_cov_mul] at h
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true] at h
    have := le_abs_self R
    nlinarith
  refine ⟨fun i => a i / (-β), y, ⟨fun i => div_nonneg (ha i) (by linarith), fun u => ?_⟩,
    hy, le_antisymm (G.weak_duality ⟨fun i => div_nonneg (ha i) (by linarith), fun u => ?_⟩ hy)
    ?_⟩
  · rw [G.weight_div, div_le_iff₀ (by linarith)]; linarith [hwa u]
  · rw [G.weight_div, div_le_iff₀ (by linarith)]; linarith [hwa u]
  · rw [← sum_div, le_div_iff₀ (by linarith)]; linarith

/-- **The largest total weight equals the smallest cover cost.** If the capacities are
nonnegative and each record is in at least one group, one number `m` is both the largest
total weight `Σ_i v i` of a feasible weight vector and the smallest cost
`Σ_u cap u * y u` of a fractional cover. -/
theorem isGreatest_isLeast (G : Grouping ι U) {cap : U → ℝ} (hcap : ∀ u, 0 ≤ cap u)
    (hcov : ∀ i, ∃ u, G.mem i u) :
    ∃ m : ℝ, IsGreatest {s | ∃ v, G.Feasible cap v ∧ s = ∑ i, v i} m ∧
      IsLeast {c | ∃ y, G.FracCover y ∧ c = ∑ u, cap u * y u} m := by
  obtain ⟨v, y, hv, hy, heq⟩ := G.strong_duality hcap hcov
  refine ⟨∑ i, v i, ⟨⟨v, hv, rfl⟩, ?_⟩, ⟨⟨y, hy, heq⟩, ?_⟩⟩
  · rintro s ⟨v', hv', rfl⟩
    exact G.optimal_of_certificate hv hy heq hv'
  · rintro c ⟨y', hy', rfl⟩
    rw [heq]
    exact G.dual_optimal_of_certificate hv heq hy'

end Grouping

end DPLean
