import DPLean.Noise.ExpertCapacity
import DPLean.Core.GaussianMulti

/-!
# Sensitivity of a load balancing release

Interpretation (not in Lean). The theorems are about an abstract family: linear maps `J i`
applied to the mean of the load vectors. One loss of this form, for one layer, sums the load
of each expert times its mean gate. The load has no gradient. The balancing gradient, on the
scale of a sum, is then the sum of the router Jacobians applied to the mean load. A factor in
front of the loss, such as the loss weight times the number of experts, multiplies each value.
The mean gives each record the same weight. A loss that averages over all tokens of the batch
has this form only if all records have the same number of tokens. With different token counts
the values below do not apply (numerical, one program: for `n = 5`, `R = 1` and one record with
1000 tokens among records with one token, the change can be about `8.03`; `addValue 1 5` is
about `2.03`). Not in Lean (hand argument with numerical checks): take a loss that averages
both factors over the tokens of the batch. Each token gives weight `1/k` to `k` of `E` experts.
Each token map has norm at most `R` and vanishes on the all-ones vector. One patient adds a
share `a` of the tokens of the new batch. Then the release changes by at most
`2 R √(q a / (2 - a))` with `q = 1/k - 1/E`, for every overlap of the expert sets. The share
`a` is private, so a noise scale needs a public upper bound on it. A different loss needs its
own check. The operator norm bound on each `J i`
is an assumption: ordinary clipping of the task gradient does not give it. No printed privacy
guarantee is tested here.

## Choices for one step

| Item | Choice |
| --- | --- |
| Records | A finite set of indices. The load `l i`, Jacobian `J i` and task gradient `g i` depend only on index `i`. |
| Experts | A finite type `ι`. Each `IsLoad` vector has nonnegative coordinates summing to one, with the Euclidean norm. |
| Adjacency | Add `z ∉ B` to `n = #B ≥ 1` old records. For replacement add distinct `a,b ∉ B` to the same `r = #B ≥ 0` records in separate batches. |
| Observer | One sum. The joint bound counts the changes of both outputs. The Gaussian observer sees only the noisy balancing sum. |
| Sampling | Fixed batches before sampling and composition. |
| Construction | `balanceRelease` is separate from the clipped task sum. `clipBalanceSum` clips `g i + J i m` at radius `C` with batch mean load `m`. |

## Results

The output space `V` is real and normed. The operator norm bound is `R ≥ 0`.
The simplex results impose no token count. Write
`addValue R n = R (√(n² + 1) + √2 n)/(n + 1)`.

* `isGreatest_loadChanges` gives this largest change for every `n ≥ 1`, at least two
  experts and nontrivial `V`. It uses `ExpertCapacity.isGreatest_balance` on records
  indexed by `range n`. `perpendicular_attainment` gives maps attaining
  `addValue R n * q` for any two orthogonal vectors of equal norm `q` in the same
  insertion setting with nontrivial `V`. Distinct coordinate vectors give `q = 1`.
* `tendsto_addValue` gives the limit `R (1 + √2)` for `R ≥ 0`. For `R > 0`,
  `addValue_lt` gives strict inequality and `isLUB_loadChanges` gives the unattained
  supremum over positive sizes with at least two experts and nontrivial `V`.
* `clipBalanceSum_le` bounds the change by `C + √2 R n/(n + 1)` in any real inner
  product space, for `C ≥ 0` and arbitrary task gradients. Only old Jacobians need
  the bound. With at least two experts and a unit vector in that space,
  `exists_clipBalance_flip` gives change `(2n + 1) C` for every `C ≥ 0` with one
  common Jacobian of norm `√2 (n + 1) C` and a common task gradient.
  At this norm the bound of `clipBalanceSum_le` equals `(2n + 1) C`, so the example attains it.
  For larger `R` the trivial bound `(2n + 1) C` is smaller (not in Lean).
* `jointBalance_le` bounds the sum of the changes of the clipped task sum and the
  separate weighted balancing sum by `C + w (1 + √2) R` for `C,w ≥ 0`.
* `balanceRelease_gdp` gives `addValue R n / σ` Gaussian differential privacy for
  `loadAdj n` in both directions, where `n` is the size of the batch without the extra
  record, with `σ > 0` and noise `N(0, σ² I)` in any finite dimensional real inner
  product space with its Borel measurable structure. The parameter depends on `n`. The
  number `R (1 + √2)/σ` covers all `n ≥ 1` (this uniform form is not stated in Lean).
  No theorem here says that this parameter is the least one.
* `isGreatest_swapChanges` gives the largest replacement change
  `R (√2 r + (r + 1) + √(r² + 1))/(r + 1)` with at least two experts and nontrivial
  `V`. Each batch has `r + 1` records.
* `isGreatest_tokenLoadChanges` gives the largest insertion change `addValue R n / √k`
  for nontrivial `V`, `k ≥ 1` and at least `2k` experts. A record averages any
  positive number of tokens. Each token assigns weight `1/k` to each of `k` distinct
  experts. The witness uses one token per record.

## Proof

Adding load `y` changes the old mean `m` by `(y - m)/(n + 1)`.
The simplex has diameter at most `√2` and clipping is nonexpansive.
For the separate sum the two relevant lengths are `‖y - m‖` and `‖n m + y‖`.
Weighting their squares by `n` and one cancels the inner product. For equal weights
both input norms are at most `1/√k`. Disjoint requests and rank one maps give equality.
For replacement the numerator is affine in each of the common mean and the two
exchanged loads. It suffices to bound its norm at simplex vertices.

## Scope and earlier work (not in Lean)

The witnesses use free linear maps. If the gates of each record sum to one, each Jacobian maps
the all-ones vector to zero. The upper bounds still hold, but for a finite number of experts
the insertion value is then not attained (numerical, not in Lean: for two experts, `n = 1`
and `R = 1` the largest change is then about `0.707`, and `addValue 1 1 = √2`). The realization
by a trained router, the derivative of a particular implementation, sampling and composition
are outside these results.

The effect of shared routing at inference is known from arXiv 2402.05526 and 2410.22884.
The dependence across examples in the balancing loss is known. The DP training study
arXiv 2402.07334 (Section 4.1) omits that loss for this reason. The guide arXiv 2512.03238
(Section 7.3) advises against it in DP fine-tuning. RAPTOR (arXiv 2609.05770, Section 3.3)
freezes the router and omits the loss. For losses built from pairwise similarities,
arXiv 2310.03104 (Theorem 4.2) bounds the sensitivity for one added record. With
the terms `J i (l j)` as the pairwise gradients, its argument gives a bound below `3 R` for
the insertion change (hand argument, not in Lean). So a bound independent of `n` is partly
known. We did not find the exact values in the public sources searched (29 December 2026).
This is a small exact answer for an abstract model.
-/

open Finset Filter DPLean.ExpertCapacity
open scoped Topology

namespace DPLean.LoadBalanceRelease

noncomputable section

variable {ρ ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

/-- The value for `n ≥ 1` old records and operator norm bound `R ≥ 0`. -/
def addValue (R : ℝ) (n : ℕ) : ℝ :=
  R * ((Real.sqrt ((n : ℝ) ^ 2 + 1) + Real.sqrt 2 * n) / (n + 1))

section Extrema

variable [NormedSpace ℝ V]

/-- Index the old records by `range n` and add record `n`. Indices may carry identical data. -/
def loadChanges (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ (J : ℕ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ℕ → EuclideanSpace ℝ ι),
    (∀ i, ‖J i‖ ≤ R) ∧ (∀ i, IsLoad (l i)) ∧
    x = ‖balanceRelease J l (range (n + 1)) - balanceRelease J l (range n)‖}

/-- The fixed size result, using the two distinct expert loads of `isGreatest_balance`. -/
theorem isGreatest_loadChanges [Nontrivial ι] [Nontrivial V] {R : ℝ} (hR : 0 ≤ R)
    {n : ℕ} (hn : 0 < n) : IsGreatest (loadChanges ι V R n) (addValue R n) := by
  simpa only [loadChanges, addValue, range_add_one, card_range] using
    isGreatest_balance (ι := ι) (V := V) hR (notMem_range_self (n := n))
      (nonempty_range_iff.mpr hn.ne')

/-- Strictness requires a positive operator norm bound. -/
theorem addValue_lt {R : ℝ} (hR : 0 < R) (n : ℕ) :
    addValue R n < R * (1 + Real.sqrt 2) :=
  mul_lt_mul_of_pos_left (balance_value_lt n) hR

/-- The sequence of fixed size values converges as the number of old records grows. -/
theorem tendsto_addValue {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (addValue R) atTop (𝓝 (R * (1 + Real.sqrt 2))) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (R * (1 + Real.sqrt 2))
  rw [mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    have hs : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 1) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      linarith
    dsimp only [addValue]
    rw [mul_assoc, ← mul_div_assoc, add_mul, one_mul]
    gcongr
  · exact fun n => mul_le_mul_of_nonneg_left (balance_value_lt n).le hR

/-- The supremum over all positive sizes and all admissible records is never reached for `R > 0`. -/
theorem isLUB_loadChanges [Nontrivial ι] [Nontrivial V] {R : ℝ} (hR : 0 < R) :
    IsLUB (⋃ n > 0, loadChanges ι V R n) (R * (1 + Real.sqrt 2)) ∧
      R * (1 + Real.sqrt 2) ∉ ⋃ n > 0, loadChanges ι V R n := by
  have lt : ∀ x ∈ ⋃ n > 0, loadChanges ι V R n, x < R * (1 + Real.sqrt 2) := by
    intro x hx
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    exact ((isGreatest_loadChanges hR.le hn).2 hx).trans_lt (addValue_lt hR n)
  refine ⟨⟨fun x hx => (lt x hx).le, ?_⟩, fun hx => lt_irrefl _ (lt _ hx)⟩
  intro b hb
  apply le_of_tendsto (tendsto_addValue hR.le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hb (Set.mem_iUnion₂.mpr ⟨n, hn, (isGreatest_loadChanges hR.le hn).1⟩)

end Extrema

section Loads

variable {l : ρ → EuclideanSpace ℝ ι} {B : Finset ρ} {z : ρ}

/-- The load used in every summand of the batch. -/
def meanLoad (l : ρ → EuclideanSpace ℝ ι) (B : Finset ρ) : EuclideanSpace ℝ ι :=
  (#B : ℝ)⁻¹ • ∑ i ∈ B, l i

omit [Fintype ι] in
private theorem sum_load_eq (l : ρ → EuclideanSpace ℝ ι) (hB : B.Nonempty) :
    ∑ i ∈ B, l i = (#B : ℝ) • meanLoad l B := by
  have hn : (#B : ℝ) ≠ 0 := by simpa using hB.ne_empty
  rw [meanLoad, smul_inv_smul₀ hn]

omit [Fintype ι] in
private theorem meanLoad_insert [DecidableEq ρ] (l : ρ → EuclideanSpace ℝ ι)
    (hz : z ∉ B) (hB : B.Nonempty) :
    meanLoad l (insert z B) = (#B + 1 : ℝ)⁻¹ • ((#B : ℝ) • meanLoad l B + l z) := by
  rw [meanLoad, sum_insert hz, card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one,
    sum_load_eq l hB, add_comm (l z)]

omit [Fintype ι] in
private theorem meanLoad_delta [DecidableEq ρ] (l : ρ → EuclideanSpace ℝ ι)
    (hz : z ∉ B) (hB : B.Nonempty) :
    meanLoad l (insert z B) - meanLoad l B = (#B + 1 : ℝ)⁻¹ • (l z - meanLoad l B) := by
  rw [meanLoad_insert l hz hB, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub]
  have he : (#B : ℝ) • meanLoad l B + l z - (l z - meanLoad l B) =
      (#B + 1 : ℝ) • meanLoad l B := by rw [add_smul, one_smul]; abel
  rw [he, inv_smul_smul₀ (by positivity)]

private theorem load_sq_le {x : EuclideanSpace ℝ ι} (hx : IsLoad x) :
    ‖x‖ ^ 2 ≤ 1 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← hx.2]
  refine sum_le_sum fun i hi => ?_
  have h : x i ≤ 1 := hx.2 ▸ single_le_sum (f := fun e => x e) (fun j _ => hx.1 j) hi
  simpa [sq] using mul_le_of_le_one_right (hx.1 i) h

private theorem load_gap {x y : EuclideanSpace ℝ ι} (hx : IsLoad x) (hy : IsLoad y) :
    ‖x - y‖ ≤ Real.sqrt 2 := by
  have h : 0 ≤ inner ℝ x y := by
    rw [PiLp.inner_apply]
    exact sum_nonneg fun i _ => by simpa using mul_nonneg (hy.1 i) (hx.1 i)
  rw [Real.le_sqrt (norm_nonneg _) (by norm_num), norm_sub_sq_real]
  linarith [load_sq_le hx, load_sq_le hy]

private theorem meanLoad_gap [DecidableEq ρ] (hl : ∀ i, IsLoad (l i))
    (hz : z ∉ B) (hB : B.Nonempty) :
    ‖meanLoad l (insert z B) - meanLoad l B‖ ≤ Real.sqrt 2 / (#B + 1) := by
  have hn : 0 < (#B : ℝ) := by exact_mod_cast hB.card_pos
  have h : ‖l z - meanLoad l B‖ ≤ Real.sqrt 2 := by
    apply le_of_mul_le_mul_left _ hn
    rw [← Real.norm_of_nonneg hn.le, ← norm_smul, Real.norm_of_nonneg hn.le, smul_sub,
      ← sum_load_eq l hB, Nat.cast_smul_eq_nsmul, ← sum_const, ← sum_sub_distrib]
    simpa using norm_sum_le_of_le B fun i _ => load_gap (hl z) (hl i)
  rw [meanLoad_delta l hz hB, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  gcongr

end Loads

section Examples

open InnerProductSpace

private theorem load_axes [Nontrivial ι] :
    ∃ x y : EuclideanSpace ℝ ι, IsLoad x ∧ IsLoad y ∧
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℝ x y = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let e : ι → EuclideanSpace ℝ ι := fun a => EuclideanSpace.single a 1
  have he (a : ι) : IsLoad (e a) := by
    refine ⟨fun b => ?_, by simp [e]⟩
    simp only [e, PiLp.single_apply]
    split <;> norm_num
  exact ⟨e i, e j, he i, he j, by simp [e], by simp [e],
    by simp [e, hij, EuclideanSpace.inner_single_left]⟩

variable [DecidableEq ρ] {B : Finset ρ} {z : ρ}

omit [Fintype ι] in
private theorem common_mean (x y : EuclideanSpace ℝ ι) (hz : z ∉ B) (hB : B.Nonempty) :
    meanLoad (fun i => if i = z then y else x) B = x := by
  have hn : (#B : ℝ) ≠ 0 := by simpa using hB.ne_empty
  have hne : ∀ i ∈ B, i ≠ z := fun i hi h => hz (h ▸ hi)
  rw [meanLoad, sum_congr rfl fun i hi => ite_eq_right (hne i hi), sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

end Examples

section Clipped

open InnerProductSpace

variable [InnerProductSpace ℝ V]

/-- Add the balancing gradient to the task gradient of each record, then clip and sum. -/
def clipBalanceSum (C : ℝ) (g : ρ → V) (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V)
    (l : ρ → EuclideanSpace ℝ ι) (B : Finset ρ) : V :=
  ∑ i ∈ B, clip C (g i + J i (meanLoad l B))

variable [DecidableEq ρ] {B : Finset ρ} {z : ρ} {C R : ℝ}
  {J : ρ → EuclideanSpace ℝ ι →L[ℝ] V} {l : ρ → EuclideanSpace ℝ ι}

/-- The Jacobian bound is needed only on the old records. -/
theorem clipBalanceSum_le (hC : 0 ≤ C) (hR : 0 ≤ R) (g : ρ → V)
    (hJ : ∀ i ∈ B, ‖J i‖ ≤ R) (hl : ∀ i, IsLoad (l i)) (hz : z ∉ B) (hB : B.Nonempty) :
    ‖clipBalanceSum C g J l (insert z B) - clipBalanceSum C g J l B‖ ≤
      C + Real.sqrt 2 * R * #B / (#B + 1) := by
  rw [clipBalanceSum, clipBalanceSum, sum_insert hz, add_sub_assoc, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add (norm_clip_le hC _) ?_)
  have he : Real.sqrt 2 * R * #B / (#B + 1) =
      #B * (R * (Real.sqrt 2 / (#B + 1))) := by ring
  rw [he, ← nsmul_eq_mul, ← sum_const]
  apply norm_sum_le_of_le
  intro i hi
  refine (norm_clip_sub_clip_le hC _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact ((J i).le_opNorm _).trans
    (mul_le_mul (hJ i hi) (meanLoad_gap hl hz hB) (norm_nonneg _) hR)

/-- One common Jacobian and task gradient suffice. Every old record moves between
opposite points of the clipping ball, and the added record reaches the same endpoint. -/
theorem exists_clipBalance_flip [Nontrivial ι] (hC : 0 ≤ C) {v : V} (hv : ‖v‖ = 1)
    (hz : z ∉ B) (hB : B.Nonempty) :
    ∃ (J : EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι) (g : V),
      (∀ i, IsLoad (l i)) ∧ ‖J‖ = Real.sqrt 2 * (#B + 1) * C ∧
      clip C (g + J (meanLoad l B)) = (-C) • v ∧
      clip C (g + J (meanLoad l (insert z B))) = C • v ∧
      ‖clipBalanceSum C (fun _ => g) (fun _ => J) l (insert z B) -
        clipBalanceSum C (fun _ => g) (fun _ => J) l B‖ = (2 * #B + 1) * C := by
  obtain ⟨x, y, hx, hy, nx, ny, ho⟩ := load_axes (ι := ι)
  let l := fun i => if i = z then y else x
  let J := ((#B + 1 : ℝ) * C) • rankOne ℝ v (y - x)
  let g := (-C) • v - J x
  have hd : ‖y - x‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, real_inner_comm, ho, nx, ny]
    norm_num
  have hm : meanLoad l B = x := common_mean x y hz hB
  have hJ : J (meanLoad l (insert z B) - meanLoad l B) = (2 * C) • v := by
    rw [meanLoad_delta l hz hB, hm, show l z = y by simp [l], map_smul]
    simp only [J, smul_apply, rankOne_apply,
      real_inner_self_eq_norm_sq, hd, smul_smul]
    congr 1
    field_simp
  have hb : g + J (meanLoad l B) = (-C) • v := by rw [hm]; exact sub_add_cancel _ _
  have ha : g + J (meanLoad l (insert z B)) = C • v := by
    rw [map_sub, sub_eq_iff_eq_add] at hJ
    rw [hJ, add_left_comm, hb, ← add_smul]
    ring_nf
  have h₁ : clip C (g + J (meanLoad l B)) = (-C) • v := by
    rw [hb, clip_of_norm_le]
    simp [norm_smul, hv, abs_of_nonneg hC]
  have h₂ : clip C (g + J (meanLoad l (insert z B))) = C • v := by
    rw [ha, clip_of_norm_le]
    simp [norm_smul, hv, abs_of_nonneg hC]
  refine ⟨J, l, g, ?_, ?_, h₁, h₂, ?_⟩
  · intro i
    dsimp only [l]
    split <;> assumption
  · have hd' : ‖y - x‖ = Real.sqrt 2 := by rw [← hd, Real.sqrt_sq (norm_nonneg _)]
    dsimp only [J]
    rw [norm_smul, norm_rankOne, hv, hd', Real.norm_of_nonneg (by positivity)]
    ring
  · simp only [clipBalanceSum, h₁, h₂, sum_const, card_insert_of_notMem hz,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, smul_smul, ← sub_smul]
    rw [show (#B + 1 : ℝ) * C - #B * -C = (2 * #B + 1) * C by ring,
      norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]

end Clipped

section Gaussian

variable [DecidableEq ρ] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Either direction of a single insertion into a batch of size `n`. -/
def loadAdj (n : ℕ) (A B : Finset ρ) : Prop :=
  (#A = n ∧ ∃ z ∉ A, B = insert z A) ∨ (#B = n ∧ ∃ z ∉ B, A = insert z B)

/-- One observation of the separate balancing release with isotropic Gaussian noise. -/
theorem balanceRelease_gdp {n : ℕ} (hn : 0 < n) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    {J : ρ → EuclideanSpace ℝ ι →L[ℝ] V} {l : ρ → EuclideanSpace ℝ ι}
    (hJ : ∀ i, ‖J i‖ ≤ R) (hl : ∀ i, IsLoad (l i)) :
    DP (loadAdj n) (Curve.gdp (addValue R n / σ))
      ((ShiftNoise.ofGDP (isoGaussian V σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
        (balanceRelease J l)) := by
  apply gaussian_mechanism_gdp_iso hσ
  have hi {B : Finset ρ} (h : #B = n) {z : ρ} (hz : z ∉ B) :
      dist (balanceRelease J l (insert z B)) (balanceRelease J l B) ≤ addValue R n := by
    rw [dist_eq_norm, ← h]
    exact norm_balanceRelease_insert_sub_le hR hJ hl hz (card_pos.mp (h.symm ▸ hn))
  rintro A B (⟨h, z, hz, rfl⟩ | ⟨h, z, hz, rfl⟩)
  · rw [dist_comm]
    exact hi h hz
  · exact hi h hz

end Gaussian

section Separate

variable [NormedSpace ℝ V] [DecidableEq ρ] {B : Finset ρ} {z : ρ}
  {J : ρ → EuclideanSpace ℝ ι →L[ℝ] V} {l : ρ → EuclideanSpace ℝ ι}

/-- Joint change in the sum of the two output norms, with nonnegative loss weight `w`. -/
theorem jointBalance_le {C R w : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : 0 ≤ w) (g : ρ → V)
    (hJ : ∀ i, ‖J i‖ ≤ R) (hl : ∀ i, IsLoad (l i)) (hz : z ∉ B) (hB : B.Nonempty) :
    ‖(∑ i ∈ insert z B, clip C (g i)) - ∑ i ∈ B, clip C (g i)‖ +
      ‖w • balanceRelease J l (insert z B) - w • balanceRelease J l B‖ ≤
      C + w * (1 + Real.sqrt 2) * R := by
  rw [sum_insert hz, add_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg hw,
    mul_right_comm w, mul_assoc]
  exact add_le_add (norm_clip_le hC _) (mul_le_mul_of_nonneg_left
    ((norm_balanceRelease_insert_sub_le hR hJ hl hz hB).trans
      (mul_le_mul_of_nonneg_left (balance_value_lt #B).le hR)) hw)

open InnerProductSpace

omit [Fintype ι] in
private theorem inserted_release (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V)
    (l : ρ → EuclideanSpace ℝ ι) (hz : z ∉ B) :
    balanceRelease J l (insert z B) =
      (#B + 1 : ℝ)⁻¹ • (((∑ i ∈ B, J i) + J z) ((∑ i ∈ B, l i) + l z)) := by
  rw [balanceRelease, sum_insert hz, sum_insert hz, card_insert_of_notMem hz,
    Nat.cast_add, Nat.cast_one, map_smul, add_comm (J z), add_comm (l z)]

private theorem load_rank_one {R : ℝ} (hR : 0 ≤ R) {v : V} (hv : ‖v‖ = 1)
    (d : EuclideanSpace ℝ ι) :
    ∃ F : EuclideanSpace ℝ ι →L[ℝ] V, ‖F‖ ≤ R ∧ F d = (R * ‖d‖) • v := by
  refine ⟨(R * ‖d‖⁻¹) • rankOne ℝ v d, ?_, ?_⟩
  · rw [norm_smul, norm_rankOne, hv, one_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hR inv_mul_le_one
  · rw [smul_apply, rankOne_apply, real_inner_self_eq_norm_sq, smul_smul]
    congr 1
    rcases eq_or_ne ‖d‖ 0 with h | h
    · simp [h]
    · field_simp

private theorem perpendicular_loads {x y : EuclideanSpace ℝ ι} {q : ℝ}
    (hx : ‖x‖ = q) (hy : ‖y‖ = q) (ho : inner ℝ x y = 0) (r : ℝ) :
    ‖y - x‖ = Real.sqrt 2 * q ∧ ‖r • x + y‖ = Real.sqrt (r ^ 2 + 1) * q := by
  have hq : 0 ≤ q := hx ▸ norm_nonneg x
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, real_inner_comm, ho, hx, hy, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real, real_inner_smul_left, ho, norm_smul, hx, hy,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    ring

end Separate

section Replacement

variable [NormedSpace ℝ V]

private theorem load_center {l : ρ → EuclideanSpace ℝ ι} (hl : ∀ i, IsLoad (l i))
    (B : Finset ρ) (a : ρ) :
    ∃ m, IsLoad m ∧ ∑ i ∈ B, l i = (#B : ℝ) • m := by
  rcases B.eq_empty_or_nonempty with h | h
  · exact ⟨l a, hl a, by simp [h]⟩
  have he (j : ι) : meanLoad l B j = (#B : ℝ)⁻¹ * ∑ i ∈ B, l i j := by simp [meanLoad]
  refine ⟨meanLoad l B, ⟨?_, ?_⟩, sum_load_eq l h⟩
  · intro j
    rw [he]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => (hl i).1 j)
  · have hc : (#B : ℝ) ≠ 0 := by simpa using h.ne_empty
    simp only [he]
    rw [← mul_sum, sum_comm, sum_congr rfl fun i _ => (hl i).2]
    simp [hc]

variable [DecidableEq ι]

private def axisLoad (i : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single i 1

/-- An affine function of a simplex load lies in the ball if it does at all vertices. -/
private theorem affine_load_bound {x : EuclideanSpace ℝ ι} (hx : IsLoad x)
    (F : EuclideanSpace ℝ ι →L[ℝ] V) (c : V) {D : ℝ}
    (h : ∀ i, ‖F (axisLoad i) + c‖ ≤ D) : ‖F x + c‖ ≤ D := by
  have he : ∑ i, x i • axisLoad i = x := by
    ext j
    simp [axisLoad, Pi.single_apply]
  calc
    _ = ‖∑ i, x i • (F (axisLoad i) + c)‖ := by
      simp only [smul_add, sum_add_distrib, ← map_smul, ← map_sum, he, ← sum_smul, hx.2, one_smul]
    _ ≤ ∑ i, x i * D := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hx.1 i)]
      exact mul_le_mul_of_nonneg_left (h i) (hx.1 i)
    _ = D := by rw [← sum_mul, hx.2, one_mul]

private theorem axis_cost {r : ℝ} (hr : 0 ≤ r) (t i j : ι) :
    r * ‖axisLoad j - axisLoad i‖ + ‖r • axisLoad t + axisLoad j‖ +
      ‖r • axisLoad t + axisLoad i‖ ≤
      Real.sqrt 2 * r + (r + 1) + Real.sqrt (r ^ 2 + 1) := by
  have hn (a : ι) : ‖axisLoad a‖ = 1 := by simp [axisLoad]
  have hp {a b : ι} (h : a ≠ b) :=
    perpendicular_loads (hn a) (hn b)
      (by simp [axisLoad, EuclideanSpace.inner_single_left, h]) r
  have hb (a : ι) : ‖r • axisLoad t + axisLoad a‖ ≤ r + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hn, hn, Real.norm_of_nonneg hr, mul_one]
  by_cases hij : i = j
  · subst j
    rw [sub_self, norm_zero, mul_zero]
    have h₁ : 1 ≤ Real.sqrt 2 := by norm_num
    have h₂ : 1 ≤ Real.sqrt (r ^ 2 + 1) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    nlinarith [hb i]
  rw [(hp hij).1, mul_one]
  by_cases hti : t = i
  · rw [(hp (hti ▸ hij : t ≠ j)).2, mul_one]
    linarith [hb i]
  · rw [(hp hti).2, mul_one]
    linarith [hb j]

private theorem replace_numerator_bound {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {G A D : EuclideanSpace ℝ ι →L[ℝ] V}
    (hG : ‖G‖ ≤ r * R) (hA : ‖A‖ ≤ R) (hD : ‖D‖ ≤ R)
    {m x y : EuclideanSpace ℝ ι} (hm : IsLoad m) (hx : IsLoad x) (hy : IsLoad y) :
    ‖(G + D) (r • m + y) - (G + A) (r • m + x)‖ ≤
      R * (Real.sqrt 2 * r + (r + 1) + Real.sqrt (r ^ 2 + 1)) := by
  let F := r • (D - A)
  let P := -(G + A)
  let Q := G + D
  have he (u a b : EuclideanSpace ℝ ι) :
      (G + D) (r • u + b) - (G + A) (r • u + a) = F u + (P a + Q b) := by
    simp only [F, P, Q, add_apply, sub_apply, neg_apply, smul_apply, map_add, map_smul, smul_sub,
      smul_add]
    abel_nf
  rw [he]
  apply affine_load_bound hm
  intro t
  rw [add_left_comm]
  apply affine_load_bound hx
  intro i
  rw [← add_assoc, add_comm]
  apply affine_load_bound hy
  intro j
  let u := axisLoad t
  let a := axisLoad i
  let b := axisLoad j
  have e : Q b + (P a + F u) = G (b - a) + D (r • u + b) - A (r • u + a) := by
    simp only [F, P, Q, add_apply, sub_apply, neg_apply, smul_apply, map_sub, map_add,
      map_smul, smul_sub]
    abel_nf
  rw [e]
  calc
    _ ≤ r * R * ‖b - a‖ + R * ‖r • u + b‖ + R * ‖r • u + a‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · exact (G.le_opNorm _).trans (by gcongr)
      · exact (D.le_opNorm _).trans (by gcongr)
      · exact (A.le_opNorm _).trans (by gcongr)
    _ = R * (r * ‖b - a‖ + ‖r • u + b‖ + ‖r • u + a‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (axis_cost hr t i j) hR

end Replacement

section Swap

variable [NormedSpace ℝ V] [DecidableEq ρ] {B : Finset ρ} {a b : ρ} {R : ℝ}

/-- `r` counts the common records. Each batch has `r + 1` records. -/
def swapValue (R : ℝ) (r : ℕ) : ℝ :=
  R * (Real.sqrt 2 * r + (r + 1) + Real.sqrt ((r : ℝ) ^ 2 + 1)) / (r + 1)

/-- Two different indices extend the same finite set of records. -/
def swapChanges (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ) (B : Finset ρ) (a b : ρ) : Set ℝ :=
  {x | ∃ (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι),
    (∀ i, ‖J i‖ ≤ R) ∧ (∀ i, IsLoad (l i)) ∧
    x = ‖balanceRelease J l (insert b B) - balanceRelease J l (insert a B)‖}

omit [Fintype ι] in
private theorem swap_difference (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V)
    (l : ρ → EuclideanSpace ℝ ι) (ha : a ∉ B) (hb : b ∉ B) :
    balanceRelease J l (insert b B) - balanceRelease J l (insert a B) =
      (#B + 1 : ℝ)⁻¹ • ((∑ i ∈ B, J i) (l b - l a) + J b ((∑ i ∈ B, l i) + l b) -
        J a ((∑ i ∈ B, l i) + l a)) := by
  rw [inserted_release J l hb, inserted_release J l ha, ← smul_sub, add_apply, add_apply]
  simp only [map_add, map_sub]
  abel_nf

/-- The replacement bound is attained even when the set of common records is empty. -/
theorem isGreatest_swapChanges [Nontrivial ι] [Nontrivial V] (hR : 0 ≤ R)
    (ha : a ∉ B) (hb : b ∉ B) (hab : a ≠ b) :
    IsGreatest (swapChanges ι V R B a b) (swapValue R #B) := by
  classical
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
    obtain ⟨x, y, hx, hy, nx, ny, ho⟩ := load_axes (ι := ι)
    obtain ⟨hd, hs⟩ := perpendicular_loads nx ny ho (#B : ℝ)
    obtain ⟨G, hG, eG⟩ := load_rank_one hR hv (y - x)
    obtain ⟨D, hD, eD⟩ := load_rank_one hR hv ((#B : ℝ) • x + y)
    obtain ⟨A, hA, eA⟩ := load_rank_one hR hv x
    let l := fun i => if i = b then y else x
    let J := fun i => if i = b then D else if i = a then -A else G
    have hJ : ∑ i ∈ B, J i = (#B : ℝ) • G := by
      rw [Nat.cast_smul_eq_nsmul, ← sum_const]
      exact sum_congr rfl fun i hi => by
        simp [J, show i ≠ b from fun h => hb (h ▸ hi), show i ≠ a from fun h => ha (h ▸ hi)]
    have hl : ∑ i ∈ B, l i = (#B : ℝ) • x := by
      rw [Nat.cast_smul_eq_nsmul, ← sum_const]
      exact sum_congr rfl fun i hi => ite_eq_right (show i ≠ b from fun h => hb (h ▸ hi))
    refine ⟨J, l, ?_, ?_, ?_⟩
    · intro i
      dsimp only [J]
      split_ifs <;> simp [hD, hA, hG]
    · intro i
      dsimp only [l]
      split <;> assumption
    · rw [swap_difference J l ha hb, hJ, hl]
      simp only [J, l, ite_true, ite_eq_right hab, smul_apply, neg_apply, eG, eD, hd, hs,
        sub_neg_eq_add]
      simp only [map_add, map_smul, eA, nx, mul_one, smul_smul, ← add_smul]
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity), swapValue]
      ring
  · rintro d ⟨J, l, hJ, hl, rfl⟩
    obtain ⟨m, hm, hs⟩ := load_center hl B a
    have hg : ‖∑ i ∈ B, J i‖ ≤ #B * R := by simpa using norm_sum_le_of_le B fun i _ => hJ i
    rw [inserted_release J l hb, inserted_release J l ha, ← smul_sub, hs, norm_smul,
      Real.norm_of_nonneg (by positivity), swapValue, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (replace_numerator_bound (Nat.cast_nonneg _) hR hg (hJ a) (hJ b) hm (hl a) (hl b))
      (by positivity)

end Swap

section EqualWeights

open scoped Classical in
/-- Each expert in the requested set receives an equal share of this token. -/
def tokenShare (s : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun e => if e ∈ s then (#s : ℝ)⁻¹ else 0

/-- A record averages its positive number of tokens. Each token requests `k` distinct experts. -/
def IsTokenLoad (k : ℕ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∃ s : Fin T → Finset ι, (∀ t, #(s t) = k) ∧
    x = meanLoad (fun t => tokenShare (s t)) univ

private theorem tokenShare_facts {k : ℕ} (hk : 0 < k) {s : Finset ι} (hs : #s = k) :
    IsLoad (tokenShare s) ∧ ‖tokenShare s‖ = (Real.sqrt k)⁻¹ := by
  classical
  have h : (k : ℝ) ≠ 0 := by positivity
  have sum1 : ∑ e, tokenShare s e = 1 := by
    simp [tokenShare, hs, h]
  refine ⟨⟨fun e => ?_, sum1⟩, ?_⟩
  · simp only [tokenShare, WithLp.ofLp_toLp]
    split <;> positivity
  · rw [← Real.sqrt_inv, ← Real.sqrt_sq (norm_nonneg (tokenShare s))]
    congr 1
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    calc
      _ = ∑ e, tokenShare s e * (k : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ s <;> simp [tokenShare, he, hs, sq]
      _ = _ := by rw [← sum_mul, sum1, one_mul]

omit [Fintype ι] in
private theorem tokenShare_single {k : ℕ} {s : Finset ι} (hs : #s = k) :
    IsTokenLoad k (tokenShare s) := by
  refine ⟨1, Nat.zero_lt_one, fun _ => s, fun _ => hs, ?_⟩
  simp [meanLoad]

private theorem tokenShare_ortho {s t : Finset ι} (h : Disjoint s t) :
    inner ℝ (tokenShare s) (tokenShare t) = 0 := by
  classical
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro e _
  by_cases he : e ∈ s
  · simp [tokenShare, disjoint_left.mp h he]
  · simp [tokenShare, he]

private theorem meanLoad_bounds {l : ρ → EuclideanSpace ℝ ι} {B : Finset ρ}
    {q : ℝ} (hB : B.Nonempty) (h : ∀ i, IsLoad (l i) ∧ ‖l i‖ ≤ q) :
    IsLoad (meanLoad l B) ∧ ‖meanLoad l B‖ ≤ q := by
  have hn : 0 < (#B : ℝ) := by exact_mod_cast hB.card_pos
  obtain ⟨a, _⟩ := hB
  obtain ⟨m, hm, e⟩ := load_center (fun i => (h i).1) B a
  constructor
  · rw [meanLoad, e, inv_smul_smul₀ hn.ne']
    exact hm
  · rw [meanLoad, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn]
    simpa using norm_sum_le_of_le B fun i _ => (h i).2

private theorem tokenLoad_bounds {k : ℕ} (hk : 0 < k) {x : EuclideanSpace ℝ ι}
    (h : IsTokenLoad k x) : IsLoad x ∧ ‖x‖ ≤ (Real.sqrt k)⁻¹ := by
  obtain ⟨T, hT, s, hs, rfl⟩ := h
  apply meanLoad_bounds ⟨⟨0, hT⟩, mem_univ _⟩
  intro i
  exact ⟨(tokenShare_facts hk (hs i)).1, (tokenShare_facts hk (hs i)).2.le⟩

/-- The weighted sum of the two squared norms eliminates the inner product. -/
private theorem radius_bound {x y : EuclideanSpace ℝ ι} {n q : ℝ} (hn : 1 ≤ n)
    (hq : 0 < q) (hx : IsLoad x ∧ ‖x‖ ≤ q) (hy : IsLoad y ∧ ‖y‖ ≤ q) :
    n * ‖y - x‖ + ‖n • x + y‖ ≤ (Real.sqrt (n ^ 2 + 1) + Real.sqrt 2 * n) * q := by
  have hn₀ : 0 ≤ n := by linarith
  have hxy : 0 ≤ inner ℝ x y := by
    rw [PiLp.inner_apply]
    exact sum_nonneg fun i _ => by simpa using mul_nonneg (hy.1.1 i) (hx.1.1 i)
  have hx₂ := pow_le_pow_left₀ (norm_nonneg _) hx.2 2
  have hy₂ := pow_le_pow_left₀ (norm_nonneg _) hy.2 2
  let T := Real.sqrt 2 * q
  let A := Real.sqrt (n ^ 2 + 1) * q
  have hT : T ^ 2 = 2 * q ^ 2 := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hA : A ^ 2 = (n ^ 2 + 1) * q ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hTA : T ≤ A := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hq.le
  have hd : ‖y - x‖ ≤ T := by
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold T; positivity)).mp
    rw [hT, norm_sub_sq_real, real_inner_comm]
    linarith
  have hs : n * ‖y - x‖ ^ 2 + ‖n • x + y‖ ^ 2 ≤ n * T ^ 2 + A ^ 2 := by
    rw [hT, hA, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_comm,
      norm_smul, Real.norm_of_nonneg hn₀, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hx₂ (show 0 ≤ n ^ 2 + n by positivity),
      mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ n + 1 by positivity)]
  rw [add_mul, mul_assoc, mul_left_comm (Real.sqrt 2)]
  change n * ‖y - x‖ + ‖n • x + y‖ ≤ A + n * T
  apply le_of_mul_le_mul_left _ (show 0 < A by unfold A; positivity)
  nlinarith only [hs, sq_nonneg (‖n • x + y‖ - A),
    mul_nonneg hn₀ (sq_nonneg (‖y - x‖ - T)),
    mul_nonneg (mul_nonneg hn₀ (sub_nonneg.mpr hTA)) (sub_nonneg.mpr hd)]

end EqualWeights

section Attainment

variable [NormedSpace ℝ V] [DecidableEq ρ] {B : Finset ρ} {z : ρ} {R : ℝ}

omit [Fintype ι] in
private theorem load_difference (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V)
    (l : ρ → EuclideanSpace ℝ ι) (hz : z ∉ B) (hB : B.Nonempty) :
    balanceRelease J l (insert z B) - balanceRelease J l B =
      (#B + 1 : ℝ)⁻¹ • ((∑ i ∈ B, J i) (l z - meanLoad l B) +
        J z ((#B : ℝ) • meanLoad l B + l z)) := by
  have he : balanceRelease J l (insert z B) - balanceRelease J l B =
      (∑ i ∈ B, J i) (meanLoad l (insert z B) - meanLoad l B) + J z (meanLoad l (insert z B)) := by
    change (∑ i ∈ insert z B, J i) (meanLoad l (insert z B)) -
      (∑ i ∈ B, J i) (meanLoad l B) = _
    rw [sum_insert hz, add_apply, map_sub]
    abel
  rw [he, meanLoad_delta l hz hB, meanLoad_insert l hz hB, map_smul, map_smul, smul_add]

/-- Two orthogonal loads of the same norm `q`. All old records use `x`, the added record
uses `y`. Rank one maps in a common output direction attain `addValue R #B * q`. -/
theorem perpendicular_attainment [Nontrivial V] (hR : 0 ≤ R) (hz : z ∉ B) (hB : B.Nonempty)
    {x y : EuclideanSpace ℝ ι} {q : ℝ} (hx : ‖x‖ = q) (hy : ‖y‖ = q) (ho : inner ℝ x y = 0) :
    ∃ J : ρ → EuclideanSpace ℝ ι →L[ℝ] V, (∀ i, ‖J i‖ ≤ R) ∧
      ‖balanceRelease J (fun i => if i = z then y else x) (insert z B) -
        balanceRelease J (fun i => if i = z then y else x) B‖ = addValue R #B * q := by
  have hq : 0 ≤ q := hx ▸ norm_nonneg x
  obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
  obtain ⟨hd, hs⟩ := perpendicular_loads hx hy ho (#B : ℝ)
  obtain ⟨G, hG, eG⟩ := load_rank_one hR hv (y - x)
  obtain ⟨D, hD, eD⟩ := load_rank_one hR hv ((#B : ℝ) • x + y)
  refine ⟨fun i => if i = z then D else G, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> assumption
  · have hne : ∀ i ∈ B, i ≠ z := fun i hi h => hz (h ▸ hi)
    rw [load_difference _ _ hz hB, common_mean x y hz hB,
      sum_congr rfl fun i hi => ite_eq_right (hne i hi), sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [ite_true, smul_apply, eG, eD, hd, hs, smul_smul, ← add_smul]
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity), addValue]
    ring

/-- All insertions with an equal weight on each of the `k` requests per token. -/
def tokenLoadChanges (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ) (k : ℕ) (B : Finset ρ) (z : ρ) : Set ℝ :=
  {x | ∃ (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι),
    (∀ i, ‖J i‖ ≤ R) ∧ (∀ i, IsTokenLoad k (l i)) ∧
    x = ‖balanceRelease J l (insert z B) - balanceRelease J l B‖}

/-- Two disjoint sets of experts suffice. The upper bound permits any positive token
count in each record, and the attaining records have one token each. -/
theorem isGreatest_tokenLoadChanges [Nontrivial V] (hR : 0 ≤ R) {k : ℕ} (hk : 0 < k)
    (hι : 2 * k ≤ Fintype.card ι) (hz : z ∉ B) (hB : B.Nonempty) :
    IsGreatest (tokenLoadChanges ι V R k B z) (addValue R #B / Real.sqrt k) := by
  classical
  constructor
  · obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι))
      (show k ≤ #(@univ ι _) by rw [card_univ]; omega)
    obtain ⟨t, ht, ht'⟩ := exists_subset_card_eq (s := sᶜ) (show k ≤ #sᶜ by rw [card_compl]; omega)
    have ho := tokenShare_ortho (s := s) (t := t)
      (disjoint_left.mpr fun _ hi hj => (mem_compl.mp (ht hj)) hi)
    obtain ⟨J, hJ, eJ⟩ := perpendicular_attainment (V := V) hR hz hB
      (tokenShare_facts hk hs).2 (tokenShare_facts hk ht').2 ho
    refine ⟨J, fun i => if i = z then tokenShare t else tokenShare s, hJ, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact tokenShare_single ht'
      · exact tokenShare_single hs
    · rw [eJ, div_eq_mul_inv]
  · rintro d ⟨J, l, hJ, hl, rfl⟩
    have hn : (1 : ℝ) ≤ #B := by exact_mod_cast hB.card_pos
    have hg : ‖∑ i ∈ B, J i‖ ≤ #B * R := by simpa using norm_sum_le_of_le B fun i _ => hJ i
    have hm := meanLoad_bounds hB (fun i => tokenLoad_bounds hk (hl i))
    have hc := radius_bound hn (by positivity) hm (tokenLoad_bounds hk (hl z))
    let m := meanLoad l B
    rw [load_difference J l hz hB, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (#B + 1 : ℝ)⁻¹ * (#B * R * ‖l z - m‖ + R * ‖(#B : ℝ) • m + l z‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        · exact ((J z).le_opNorm _).trans (by gcongr; exact hJ z)
      _ = (#B + 1 : ℝ)⁻¹ * (R * (#B * ‖l z - m‖ + ‖(#B : ℝ) • m + l z‖)) := by ring
      _ ≤ (#B + 1 : ℝ)⁻¹ * (R * ((Real.sqrt ((#B : ℝ) ^ 2 + 1) + Real.sqrt 2 * #B) *
          (Real.sqrt k)⁻¹)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hR) (by positivity)
      _ = _ := by unfold addValue; ring

end Attainment

end

end DPLean.LoadBalanceRelease
