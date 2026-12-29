import DPLean.PostTraining.ObjectivePerturbationLabels
import DPLean.Nested.TwoMixture
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Finset.SymmDiff

/-!
# Laplace objective perturbation for Bradley-Terry scores

## A small exact answer for one unit

| Choice | Setting |
| :--- | :--- |
| Schedule | Finite vertices `V` and comparisons `ι`. Endpoints `a,b : ι → V` and ownership are public and fixed. Repeated pairs are allowed. |
| Adjacency | One unit owns `I : Finset ι`. Boolean labels agree outside `I` by `LabelAdj I`. |
| Sampling | One independent Laplace draw per vertex, all of scale `l > 0` (`lapVec_eq_pi`). |
| Observer | The full noisy statistic or the full unconstrained score vector, including its mean. |
| Construction | Sum the logistic losses with margins `θ (a e) - θ (b e)`, add `γ / 2 * ‖θ‖²` and the linear noise term, and minimise over Euclidean space. |

There is no size restriction on the finite types or on `I`.
`features_inner` gives the margins and `fit_isMin` gives the minimiser for `γ > 0`.
Write `S(y)` for the library label sum in coordinates (`scores`) and `W` for the noise.
`statistic` releases `W - S(y)` and `statisticPlus` releases `S(y) + W`.

* `scores_sensitivity` gives an attained L1 sensitivity of `2 * maxCut a b I`.
  `maxCut` counts comparisons across the largest cut of the unit, with multiplicity.
  A comparison with equal endpoints counts zero.
* For any real `ε` and `l > 0`, `statistic_pure_iff` and `statisticPlus_pure_iff` give
  pure DP exactly when `2 * maxCut a b I / l ≤ ε`. For every `γ > 0`,
  `ridgeLaw_pure_iff` gives the same threshold for the full minimiser.
* `maxCut_le_card` bounds the cut by the size of `I`. If a cut separates the endpoints
  of every owned comparison, `maxCut_eq_card` gives equality and `statistic_pure_all_cross`
  gives the sum of the single costs. For distinct endpoints on `I`, `card_le_twice_maxCut`
  and `statistic_half_cost` bound the saving by a factor of two.
  If each unordered pair of distinct vertices occurs once in `I`, `maxCut_allPairs`
  gives `n² / 4` with natural division for `n = Fintype.card V`.
* For `l > 0`, distinct endpoints on `I`, real `ε` and `δ : ℝ≥0∞`, `statistic_approx_iff`
  and `statisticPlus_approx_iff` give approximate DP exactly when each injective
  ranking `r : V → ℕ` gives `lapProfile l ε (rankedShift a b I r) ≤ δ`.
  For `γ > 0`, `ridgeLaw_approx_iff` gives the same test for the full minimiser.
  The shift points each comparison toward the higher rank. By `profile_eq_hockeyStick`,
  the test integrates the positive part of `p(x) - exp(ε) p(x - d)` for shift `d`.

## Proof

The signs of the coordinate changes give a cut. Only crossing edges contribute to the
signed sum, and complementary labels on a largest cut attain the bound.
The triangle inequality bounds the log density ratio. A zero integral of the continuous
positive part forces it to vanish everywhere, including at the origin. This gives necessity.
`ridgeLaw_dp_iff` transfers every privacy curve by measurable recovery of the linear
coefficient from the minimiser for `γ > 0`. Thus the penalty strength has no effect here.

For `l > 0`, `profile_exchange` uses a volume preserving reflection to compare the two
integrands when a nonnegative transfer goes from a smaller to a larger coordinate.
For distinct endpoints on `I`, `exists_rank_dominating` selects a shift of largest squared
length among the coefficient patterns in `{-1,0,1}` that dominate a given such pattern at
every budget. Any unused or misdirected comparison would admit a transfer that strictly
increases this length. One ranking therefore suffices for that pattern at all budgets.

## Limits (not in Lean)

The equalities for the fit use the full scores. Centring can reduce the cost.
For a star with 3 comparisons on 4 vertices, the cost of the full vector is `6 / l`. After
centring it is at most `4 / l`: the least L1 norm of the shift plus a constant vector, divided
by `l` (numerical, largest value over all label changes).
Ranks alone inherit the upper bound. The results do not cover adaptive schedules,
private assignments or changes of presence.

## Prior work (not in Lean)

PARTLY KNOWN. This statement was NOT FOUND in the search of 29 December 2026.
arXiv 2611.13485v1, mechanism (3.1), uses the full ridge estimator with at most one comparison
for each pair. It names privacy at user level as future work.
Proposition 1 stays valid for its adjacency, which includes addition, removal or a changed
outcome for one comparison. It gives pure privacy for `ε > 0`, `l > 8 / ε` and `γ > 1 / ε`.
The theorems here hold for every scale `l > 0` and every penalty `γ > 0`.
arXiv 2507.09388v1, Proposition 3.1, gives sufficient bounds `l ≥ 8 L κ₁ / ε` and
`γ ≥ 8 L κ₂ / ε` under its assumptions for an individual with `L` comparisons.
We did not find a graph dependent threshold there.
The shift argument is standard in objective perturbation. `ObjectivePerturbationLabels` has
the Gaussian version with the same recovery step. The identity behind `scores_sensitivity` is
KNOWN: arXiv 0908.1397, Proposition 2.1 with `p = 1`, gives `2 * maxcut` for the norm of the
incidence matrix from sup norm to L1, and the transposed matrix has the same norm.
For a fixed budget, the
ranking reduction also follows from log concavity of the overlap integral and the
classical correspondence of graphical zonotope vertices with acyclic orientations
described in arXiv 2111.12422.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace symmDiff

noncomputable section
namespace DPLean.ComparisonGraph
open LabelObjective

variable {V ι : Type*}

section Cuts

variable [DecidableEq V]

/-- Contribution of one comparison to a cut. -/
def crossing (i j : V) (S : Finset V) : ℕ :=
  if i ∈ S ↔ j ∈ S then 0 else 1

/-- The number of owned comparisons across the cut, counting each copy. -/
def cutSize (a b : ι → V) (I : Finset ι) (S : Finset V) : ℕ :=
  ∑ e ∈ I, crossing (a e) (b e) S

variable [Fintype V] (a b : ι → V) (I : Finset ι)

/-- The largest cut among the owned comparisons. -/
def maxCut : ℕ := Finset.univ.sup (cutSize a b I)

theorem cut_le_maxCut (S : Finset V) : cutSize a b I S ≤ maxCut a b I :=
  Finset.le_sup (f := cutSize a b I) (Finset.mem_univ S)

theorem exists_maxCut : ∃ S, cutSize a b I S = maxCut a b I := by
  obtain ⟨S, _, h⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (cutSize a b I)
  exact ⟨S, h.symm⟩

theorem maxCut_le_card : maxCut a b I ≤ I.card := by
  obtain ⟨S, h⟩ := exists_maxCut a b I
  rw [← h, cutSize]
  exact (Finset.sum_le_sum (g := fun _ => 1) fun e _ => by
    unfold crossing
    split <;> simp).trans (by simp)

theorem maxCut_eq_card (S : Finset V) (h : ∀ e ∈ I, ¬(a e ∈ S ↔ b e ∈ S)) :
    maxCut a b I = I.card := by
  refine le_antisymm (maxCut_le_card a b I) (le_trans ?_ (cut_le_maxCut a b I S))
  have hc : cutSize a b I S = ∑ _e ∈ I, 1 :=
    Finset.sum_congr rfl fun e he => by simp [crossing, h e he]
  simp [hc]

private theorem sum_crossing_twice {i j : V} (h : i ≠ j) :
    2 * (∑ S : Finset V, crossing i j S) = Fintype.card (Finset V) := by
  let flip : Finset V → Finset V := fun S => S ∆ {i}
  have hi : Function.Involutive flip := fun S => symmDiff_symmDiff_cancel_right _ _
  have he : ∑ S, crossing i j (flip S) = ∑ S, crossing i j S :=
    Fintype.sum_bijective flip hi.bijective _ _ fun _ => rfl
  have hp (S : Finset V) : crossing i j S + crossing i j (flip S) = 1 := by
    by_cases hs : i ∈ S <;> by_cases ht : j ∈ S <;>
      simp [crossing, flip, Finset.mem_symmDiff, h.symm, hs, ht]
  rw [two_mul]
  calc
    _ = ∑ S, (crossing i j S + crossing i j (flip S)) := by
      rw [Finset.sum_add_distrib, he]
    _ = _ := by simp [hp]

/-- Each comparison with distinct endpoints crosses half of the cuts. -/
theorem card_le_twice_maxCut (hne : ∀ e ∈ I, a e ≠ b e) :
    I.card ≤ 2 * maxCut a b I := by
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := Finset V))
  calc
    _ = 2 * ∑ S, cutSize a b I S := by
      unfold cutSize
      rw [Finset.sum_comm, Finset.mul_sum]
      symm
      exact (Finset.sum_congr rfl (fun e he => sum_crossing_twice (hne e he))).trans
        (by simp [mul_comm])
    _ ≤ 2 * ∑ _S : Finset V, maxCut a b I :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ => cut_le_maxCut a b I S)
    _ = _ := by simp [mul_left_comm]

end Cuts

/-- Sum of the absolute coordinate values. -/
def mass₁ [Fintype V] (d : V → ℝ) : ℝ := ∑ v, |d v|

section Labels

variable [DecidableEq V]

/-- Incidence vector of an ordered pair. -/
def edgeVec (i j : V) : V → ℝ := Pi.single i 1 - Pi.single j 1

variable (a b : ι → V) (I : Finset ι)

/-- Shift caused by changes of labels in the unit. -/
def comparisonShift (c : ι → ℝ) : V → ℝ := ∑ e ∈ I, c e • edgeVec (a e) (b e)

variable [Fintype V]

/-- Public feature vectors for the logistic objective. -/
def features (e : ι) : EuclideanSpace ℝ V := WithLp.toLp 2 (edgeVec (a e) (b e))

/-- The logistic margin is the difference of the two scores. -/
theorem features_inner (e : ι) (θ : EuclideanSpace ℝ V) :
    ⟪features a b e, θ⟫ = θ (a e) - θ (b e) := by
  change ⟪EuclideanSpace.single (a e) (1 : ℝ) - EuclideanSpace.single (b e) (1 : ℝ), θ⟫ = _
  simp [inner_sub_left, EuclideanSpace.inner_single_left]

private theorem edge_sum (i j : V) (s : V → ℝ) :
    ∑ v, s v * edgeVec i j v = s i - s j := by
  simp [edgeVec, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

private theorem shift_sum (s : V → ℝ) (c : ι → ℝ) :
    ∑ v, s v * comparisonShift a b I c v = ∑ e ∈ I, c e * (s (a e) - s (b e)) := by
  simp only [comparisonShift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← edge_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _

private def side (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else -1

omit [Fintype V] in
private theorem cut_sum (S : Finset V) :
    2 * (cutSize a b I S : ℝ) = ∑ e ∈ I, 2 * (crossing (a e) (b e) S : ℝ) := by
  simp [cutSize, Finset.mul_sum]

private theorem shift_upper (y z : ι → Bool) :
    mass₁ (comparisonShift a b I (fun e => labelVal (y e) - labelVal (z e))) ≤
      2 * (maxCut a b I : ℝ) := by
  let c := fun e => labelVal (y e) - labelVal (z e)
  let d := comparisonShift a b I c
  let S := Finset.univ.filter fun v => 0 ≤ d v
  have h : mass₁ d = ∑ v, side S v * d v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 ≤ d v
    · simp [side, S, hv, abs_of_nonneg hv]
    · simp [side, S, hv, abs_of_neg (lt_of_not_ge hv)]
  change mass₁ d ≤ _
  rw [h, show d = comparisonShift a b I c from rfl, shift_sum]
  refine le_trans (b := 2 * (cutSize a b I S : ℝ)) ?_ (by gcongr; exact cut_le_maxCut a b I S)
  rw [cut_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;>
    cases hy : y e <;> cases hz : z e <;> norm_num [c, side, crossing, ha, hb, labelVal, hy, hz]

private theorem shift_lower (S : Finset V) :
    2 * (cutSize a b I S : ℝ) ≤ mass₁ (comparisonShift a b I (fun e => side S (a e))) := by
  let c := fun e => side S (a e)
  refine le_trans (b := ∑ v, side S v * comparisonShift a b I c v) ?_ ?_
  · rw [shift_sum, cut_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;>
      norm_num [c, side, crossing, ha, hb]
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : v ∈ S
    · simpa [side, h, c] using le_abs_self (comparisonShift a b I c v)
    · simpa [side, h, c] using neg_le_abs (comparisonShift a b I c v)

variable [Fintype ι]

/-- Coordinates of the library label statistic for incidence features. -/
def scores (y : ι → Bool) : V → ℝ := WithLp.ofLp (labelSum (features a b) y)

private theorem scores_diff {y z : ι → Bool} (h : LabelAdj I y z) :
    scores a b y - scores a b z =
      comparisonShift a b I (fun e => labelVal (y e) - labelVal (z e)) := by
  simp only [scores, labelSum, WithLp.ofLp_sum, WithLp.ofLp_smul, features,
    comparisonShift, ← Finset.sum_sub_distrib, ← sub_smul]
  symm
  refine Finset.sum_subset (Finset.subset_univ I) fun e _ he => ?_
  rw [h e he, sub_self, zero_smul]

private theorem realize_signs (s : ι → Bool) :
    ∃ y z, LabelAdj I y z ∧ scores a b y - scores a b z =
      comparisonShift a b I (fun e => labelSign (s e)) := by
  classical
  have h : LabelAdj I s (fun e => if e ∈ I then !s e else s e) := fun e he => by simp [he]
  refine ⟨_, _, h, ?_⟩
  rw [scores_diff a b I h]
  refine Finset.sum_congr rfl fun e he => ?_
  cases hs : s e <;> simp [he, hs, labelVal, labelSign]

/-- An adjacent pair attains the L1 bound for every finite comparison schedule. -/
theorem scores_sensitivity :
    IsGreatest {t | ∃ y z, LabelAdj I y z ∧ mass₁ (scores a b y - scores a b z) = t}
      (2 * (maxCut a b I : ℝ)) := by
  have upper (y z : ι → Bool) (h : LabelAdj I y z) :
      mass₁ (scores a b y - scores a b z) ≤ 2 * (maxCut a b I : ℝ) := by
    rw [scores_diff a b I h]
    exact shift_upper a b I y z
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS⟩ := exists_maxCut a b I
    obtain ⟨y, z, h, he⟩ := realize_signs a b I fun e => decide (a e ∈ S)
    refine ⟨y, z, h, le_antisymm (upper y z h) ?_⟩
    rw [he, ← hS]
    simpa [labelSign, side] using shift_lower a b I S
  · rintro _ ⟨y, z, h, rfl⟩
    exact upper y z h

end Labels

section Noise

variable [Fintype V] {l ε : ℝ}

/-- Joint density with common Laplace scale `l`. -/
def lapDensity (l : ℝ) (z : V → ℝ) : ℝ :=
  Real.exp (-mass₁ z / l) / (2 * l) ^ Fintype.card V

/-- Laplace law on the finite coordinate space. -/
def lapVec (l : ℝ) : Measure (V → ℝ) :=
  volume.withDensity fun z => ENNReal.ofReal (lapDensity l z)

private theorem continuous_lapDensity (l : ℝ) : Continuous (lapDensity (V := V) l) := by
  unfold lapDensity mass₁
  fun_prop

private theorem lapDensity_pos (hl : 0 < l) (z : V → ℝ) : 0 < lapDensity l z := by
  unfold lapDensity
  positivity

/-- The coordinates are independent copies of the library Laplace law. -/
theorem lapVec_eq_pi (hl : 0 < l) :
    lapVec (V := V) l = Measure.pi (fun _ : V => laplaceMeasure l) := by
  let f : ℝ → ℝ := fun x => Real.exp (-|x| / l) / (2 * l)
  have hf (x : ℝ) : 0 ≤ f x := by unfold f; positivity
  have hp := laplaceMeasure_isProbabilityMeasure hl
  have hi : Integrable f volume := by
    refine ⟨(show Measurable f by fun_prop).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    exact measure_lt_top (laplaceMeasure l) _
  have hd : lapDensity (V := V) l = fun z => ∏ i, f (z i) := by
    funext z
    simp only [lapDensity, mass₁, f, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [lapVec, hd, withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => f) fun _ => hi.restrict)
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => hf _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => f x),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => integral_nonneg hf]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [laplaceMeasure, withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hf)]

theorem lapVec_probability (hl : 0 < l) : IsProbabilityMeasure (lapVec (V := V) l) := by
  have := laplaceMeasure_isProbabilityMeasure hl
  rw [lapVec_eq_pi hl]
  infer_instance

private theorem integrable_lapDensity (hl : 0 < l) :
    Integrable (lapDensity (V := V) l) volume := by
  have := lapVec_probability (V := V) hl
  refine ⟨(continuous_lapDensity l).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (lapDensity_pos hl x).le),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
  exact measure_lt_top (lapVec (V := V) l) _

private theorem lapVec_map_add (l : ℝ) (d : V → ℝ) :
    (lapVec l).map (fun x => x + d) =
      volume.withDensity fun x => ENNReal.ofReal (lapDensity l (x - d)) := by
  ext S hS
  rw [Measure.map_apply (measurable_add_const d) hS, lapVec,
    withDensity_apply _ (measurable_add_const d hS), withDensity_apply _ hS,
    ← lintegral_indicator (measurable_add_const d hS), ← lintegral_indicator hS]
  conv_rhs => rw [← lintegral_add_right_eq_self _ d]
  congr 1
  funext x
  simp only [Set.indicator, Set.mem_preimage, add_sub_cancel_right]
  rfl

/-- Positive part of the difference between the two scaled densities. -/
def lapExcess (l ε : ℝ) (d x : V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lapDensity l x - Real.exp ε * lapDensity l (x - d))

/-- The hockey-stick divergence against a translate. -/
def lapProfile (l ε : ℝ) (d : V → ℝ) : ℝ≥0∞ := ∫⁻ x, lapExcess l ε d x

private theorem continuous_excess (l ε : ℝ) (d : V → ℝ) :
    Continuous (lapExcess l ε d) := by
  exact ENNReal.continuous_ofReal.comp ((continuous_lapDensity l).sub
    (continuous_const.mul ((continuous_lapDensity l).comp (continuous_id.sub continuous_const))))

theorem profile_eq_hockeyStick (hl : 0 < l) (ε : ℝ) (d : V → ℝ) :
    lapProfile l ε d = hockeyStick ε (lapVec l) ((lapVec l).map fun x => x + d) := by
  rw [lapVec_map_add, lapVec]
  have hm := (continuous_lapDensity (V := V) l).measurable
  have hr : Measurable (fun x => lapDensity l (x - d)) := hm.comp (measurable_sub_const d)
  have hi := (integrable_lapDensity (V := V) hl).comp_sub_right d
  exact (TwoMix.hockeyStick_densities hm hr (fun x => (lapDensity_pos hl (x - d)).le)
    hi ε).symm

private theorem density_ratio_iff (hl : 0 < l) (d x : V → ℝ) :
    lapExcess l ε d x = 0 ↔ (mass₁ (x - d) - mass₁ x) / l ≤ ε := by
  rw [lapExcess, ENNReal.ofReal_eq_zero, sub_nonpos, lapDensity, lapDensity, ← mul_div_assoc,
    ← Real.exp_add, div_le_div_iff_of_pos_right (by positivity), Real.exp_le_exp]
  rw [sub_div, neg_div, neg_div]
  constructor <;> intro h <;> linarith

theorem profile_zero_iff (hl : 0 < l) (ε : ℝ) (d : V → ℝ) :
    lapProfile l ε d ≤ 0 ↔ mass₁ d / l ≤ ε := by
  have hc := continuous_excess l ε d
  rw [lapProfile, nonpos_iff_eq_zero, lintegral_eq_zero_iff hc.measurable,
    hc.ae_eq_iff_eq volume continuous_zero]
  constructor
  · intro h
    have h0 := (density_ratio_iff hl d 0).mp (congrFun h 0)
    simpa [mass₁] using h0
  · intro h
    funext x
    refine (density_ratio_iff hl d x).mpr (le_trans (div_le_div_of_nonneg_right ?_ hl.le) h)
    rw [mass₁, mass₁, mass₁, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => sub_le_iff_le_add.mpr
      (by simpa [add_comm] using abs_sub (x v) (d v))

end Noise

section Releases

variable [Fintype V] [DecidableEq V] [Fintype ι]
variable (a b : ι → V) (I : Finset ι) {l ε : ℝ} {δ : ℝ≥0∞}

/-- Linear coefficient of the objective in ordinary coordinates, `W - S(y)`. -/
def statistic (l : ℝ) (y : ι → Bool) : Measure (V → ℝ) :=
  (lapVec l).map fun w => w - scores a b y

private theorem statistic_indist_iff (hl : 0 < l) (y z : ι → Bool) :
    Indist (Curve.approx ε δ) (statistic a b l y) (statistic a b l z) ↔
      lapProfile l ε (scores a b z - scores a b y) ≤ δ := by
  rw [profile_eq_hockeyStick hl, hockeyStick_le_iff]
  have h := @indist_map_iff_of_recover _ _ _ _ _ (measurable_add_const (scores a b z))
    _ (measurable_sub_const (scores a b z)) (fun x => add_sub_cancel_right x _)
    (Curve.approx ε δ) (statistic a b l y) (statistic a b l z)
  rw [← h, statistic, statistic, Measure.map_map (measurable_add_const _) (measurable_sub_const _),
    Measure.map_map (measurable_add_const _) (measurable_sub_const _)]
  have he : (fun x => x + scores a b z) ∘ (fun x => x - scores a b y) =
      fun x => x + (scores a b z - scores a b y) := by
    funext x
    simp only [Function.comp_apply]
    abel
  rw [he, show (fun x => x + scores a b z) ∘ (fun x => x - scores a b z) = id by
    funext x; simp, Measure.map_id]

/-- Pure privacy of the statistic for any real budget and positive scale. -/
theorem statistic_pure_iff (hl : 0 < l) (ε : ℝ) :
    DP (LabelAdj I) (Curve.pureDP ε) (statistic a b l) ↔
      2 * (maxCut a b I : ℝ) / l ≤ ε := by
  rw [dp_iff, Curve.pureDP]
  simp_rw [statistic_indist_iff a b hl, profile_zero_iff hl]
  obtain ⟨⟨y, z, h, he⟩, hu⟩ := scores_sensitivity a b I
  constructor
  · intro hp
    rw [← he]
    exact hp z y fun i hi => (h i hi).symm
  · intro hp u v huv
    exact (div_le_div_of_nonneg_right (hu ⟨v, u, fun i hi => (huv i hi).symm, rfl⟩) hl.le).trans hp

/-- If all comparisons cross one cut, the costs add. -/
theorem statistic_pure_all_cross (hl : 0 < l) (ε : ℝ) (S : Finset V)
    (h : ∀ e ∈ I, ¬(a e ∈ S ↔ b e ∈ S)) :
    DP (LabelAdj I) (Curve.pureDP ε) (statistic a b l) ↔ 2 * (I.card : ℝ) / l ≤ ε := by
  rw [statistic_pure_iff a b I hl, maxCut_eq_card a b I S h]

/-- With distinct endpoints, privacy costs at least half of the sum of single costs. -/
theorem statistic_half_cost (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e)
    (h : DP (LabelAdj I) (Curve.pureDP ε) (statistic a b l)) : (I.card : ℝ) / l ≤ ε := by
  refine (div_le_div_of_nonneg_right ?_ hl.le).trans ((statistic_pure_iff a b I hl ε).mp h)
  exact_mod_cast card_le_twice_maxCut a b I hne

/-- Noisy label statistic with the positive sign. -/
def statisticPlus (l : ℝ) (y : ι → Bool) : Measure (V → ℝ) :=
  (lapVec l).map fun w => scores a b y + w

/-- A translation interchanges the two laws when the adjacent pair is reversed. -/
theorem statisticPlus_dp_iff (l : ℝ) (c : Curve) :
    DP (LabelAdj I) c (statisticPlus a b l) ↔ DP (LabelAdj I) c (statistic a b l) := by
  have he (y z : ι → Bool) : Indist c (statisticPlus a b l y) (statisticPlus a b l z) ↔
      Indist c (statistic a b l z) (statistic a b l y) := by
    let t := scores a b y + scores a b z
    have h := @indist_map_iff_of_recover _ _ _ _ _ (measurable_add_const t)
      _ (measurable_sub_const t) (fun x => add_sub_cancel_right x _) c
      (statistic a b l z) (statistic a b l y)
    have hy : (fun x => x + t) ∘ (fun w => w - scores a b z) = fun w => scores a b y + w := by
      funext w; simp only [Function.comp_apply, t]; abel
    have hz : (fun x => x + t) ∘ (fun w => w - scores a b y) = fun w => scores a b z + w := by
      funext w; simp only [Function.comp_apply, t]; abel
    rw [← h, statistic, statistic, Measure.map_map (measurable_add_const _) (measurable_sub_const _),
      Measure.map_map (measurable_add_const _) (measurable_sub_const _), hy, hz]
    rfl
  rw [dp_iff, dp_iff]
  exact ⟨fun h y z hyz => (he z y).mp (h z y fun k hk => (hyz k hk).symm),
    fun h y z hyz => (he y z).mpr (h z y fun k hk => (hyz k hk).symm)⟩

theorem statisticPlus_pure_iff (hl : 0 < l) (ε : ℝ) :
    DP (LabelAdj I) (Curve.pureDP ε) (statisticPlus a b l) ↔
      2 * (maxCut a b I : ℝ) / l ≤ ε :=
  (statisticPlus_dp_iff a b I l _).trans (statistic_pure_iff a b I hl ε)

end Releases

section Recovery

variable [Fintype V] [DecidableEq V] [Fintype ι]
variable (a b : ι → V) {γ l : ℝ} (hγ : 0 < γ)

/-- The unique minimiser of the public schedule's perturbed ridge objective. -/
def fit (y : ι → Bool) (w : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  (existsUnique_ridge_min (features a b) hγ y w).exists.choose

theorem fit_isMin (y : ι → Bool) (w : EuclideanSpace ℝ V) :
    IsMinOn (objective (features a b) (ridge γ) y w) Set.univ (fit a b hγ y w) :=
  (existsUnique_ridge_min (features a b) hγ y w).exists.choose_spec

/-- The full score vector, with its mean retained. -/
def ridgeLaw (l : ℝ) (y : ι → Bool) : Measure (EuclideanSpace ℝ V) :=
  (lapVec l).map fun w => fit a b hγ y (WithLp.toLp 2 w)

/-- Two measurable maps transfer any privacy curve between the coefficient and the fit. -/
theorem ridgeLaw_dp_iff (I : Finset ι) (l : ℝ) (c : Curve) :
    DP (LabelAdj I) c (ridgeLaw a b hγ l) ↔ DP (LabelAdj I) c (statistic a b l) := by
  let y₀ : ι → Bool := fun _ => false
  let g := fit a b hγ y₀
  have hz : labelSum (features a b) y₀ = 0 := by simp [labelSum, y₀, labelVal]
  have hg : Measurable g := measurable_ridge_min _ hγ (fit_isMin a b hγ) y₀
  have hj : Function.Injective g := by
    refine minimiser_injective (features a b) (differentiable_ridge γ) fun v η => ?_
    have h := isMinOn_iff.mp (fit_isMin a b hγ y₀ v) η (Set.mem_univ η)
    rwa [objective_eq, objective_eq, hz, sub_zero] at h
  let e : (V → ℝ) ≃ᵐ EuclideanSpace ℝ V := MeasurableEquiv.toLp 2 (V → ℝ)
  have hm := hg.comp e.measurable
  obtain ⟨r, hr, hr'⟩ := exists_recover hm (hj.comp e.injective)
  have hf (y : ι → Bool) : ridgeLaw a b hγ l y = (statistic a b l y).map (g ∘ e) := by
    rw [statistic, Measure.map_map hm (measurable_sub_const _), ridgeLaw]
    congr 1
    funext w
    apply ridge_min_unique (features a b) hγ y (WithLp.toLp 2 w) _ _ (fit_isMin a b hγ y _)
    have he : objective (features a b) (ridge γ) y (WithLp.toLp 2 w) =
        objective (features a b) (ridge γ) y₀ (e (w - scores a b y)) := by
      funext θ
      rw [objective_eq, objective_eq, hz, sub_zero]
      rfl
    rw [he]
    exact fit_isMin a b hγ y₀ _
  rw [dp_iff, dp_iff]
  simp_rw [hf, indist_map_iff_of_recover hm hr hr']

/-- The full ridge minimiser has the same pure cost for every positive penalty. -/
theorem ridgeLaw_pure_iff (I : Finset ι) (hl : 0 < l) (ε : ℝ) :
    DP (LabelAdj I) (Curve.pureDP ε) (ridgeLaw a b hγ l) ↔
      2 * (maxCut a b I : ℝ) / l ≤ ε :=
  (ridgeLaw_dp_iff a b hγ I l _).trans (statistic_pure_iff a b I hl ε)

end Recovery

variable [Fintype V]

section Reflection

variable [DecidableEq V] {i j : V} {l : ℝ}

private theorem pair_delta {f g : V → ℝ} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    (∑ k, f k) - ∑ k, g k = (f i + f j) - (g i + g j) := by
  rw [← Finset.sum_sub_distrib]
  have he : ∑ k ∈ ({i, j} : Finset V), (f k - g k) = ∑ k, (f k - g k) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact sub_eq_zero.mpr (h k hk.1 hk.2)
  rw [← he, Finset.sum_pair hij]
  ring

private theorem abs_pair_le {a b c d : ℝ} (hs : a + b = c + d) (hd : |a - b| ≤ |c - d|) :
    |a| + |b| ≤ |c| + |d| := by
  have h1 := (abs_add_le c d)
  have h2 := hd.trans (abs_sub c d)
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, hs]
    exact (le_abs_self _).trans h1
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, ← sub_eq_add_neg]
    exact (le_abs_self _).trans h2
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith [neg_le_abs (a - b)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith [neg_le_abs (c + d)]

private theorem density_pair_le (hl : 0 < l) (hij : i ≠ j) {x y : V → ℝ}
    (ho : ∀ k, k ≠ i → k ≠ j → x k = y k) (hs : x i + x j = y i + y j)
    (hd : |x i - x j| ≤ |y i - y j|) : lapDensity l y ≤ lapDensity l x := by
  have h : mass₁ x ≤ mass₁ y := by
    rw [mass₁, mass₁, ← sub_nonpos, pair_delta hij (fun k hi hj => congrArg abs (ho k hi hj))]
    exact sub_nonpos.mpr (abs_pair_le hs hd)
  unfold lapDensity
  gcongr

private theorem density_compare (hl : 0 < l) (hij : i ≠ j) {x y : V → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (ho : ∀ k, k ≠ i → k ≠ j → x k = y k) (hs : x i + x j = y i + y j)
    (hd : |y i - y j| = |2*r - (x i - x j)|) :
    (x i - x j ≤ r → lapDensity l y ≤ lapDensity l x) ∧
    (r ≤ x i - x j → lapDensity l x ≤ lapDensity l y) := by
  constructor
  · intro h
    apply density_pair_le hl hij ho hs
    rw [hd]
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_abs_self _) <;> linarith
  · intro h
    apply density_pair_le hl hij (fun k hi hj => (ho k hi hj).symm) hs.symm
    rw [hd]
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (le_abs_self _) <;> linarith

private def reflectPair (i j : V) (r : ℝ) (x : V → ℝ) : V → ℝ :=
  x ∘ Equiv.swap i j + r • edgeVec i j

private theorem reflect_preserving (i j : V) (r : ℝ) :
    MeasurePreserving (reflectPair i j r) volume volume := by
  have hm : MeasurePreserving (fun x : V → ℝ => x ∘ Equiv.swap i j) volume volume :=
    MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (Equiv.swap i j))
  exact (measurePreserving_add_right volume (r • edgeVec i j)).comp hm

private theorem reflect_density (hij : i ≠ j) (l : ℝ) (x d e : V → ℝ) (r : ℝ)
    (ho : ∀ k, k ≠ i → k ≠ j → d k = e k)
    (hi : r = d i - e j) (hj : r = e i - d j) :
    lapDensity l (reflectPair i j r x - d) = lapDensity l (x - e) := by
  have he : reflectPair i j r x - d = (x - e) ∘ Equiv.swap i j := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [reflectPair, edgeVec, hij, hi]
      ring
    by_cases hkj : k = j
    · subst k
      simp [reflectPair, edgeVec, hij.symm, hj]
      ring
    simp [reflectPair, edgeVec, hki, hkj,
      Equiv.swap_apply_of_ne_of_ne hki hkj, ho k hki hkj]
  have hs : mass₁ ((x - e) ∘ Equiv.swap i j) = mass₁ (x - e) :=
    Equiv.sum_comp (Equiv.swap i j) (fun k => |(x - e) k|)
  rw [he, lapDensity, hs, lapDensity]

private theorem positive_exchange {u v w z : ℝ} (hu : v ≤ u) (hw : z ≤ w) :
    ENNReal.ofReal (u - w) + ENNReal.ofReal (v - z) ≤
      ENNReal.ofReal (u - z) + ENNReal.ofReal (v - w) := by
  rcases le_total u w with h | h
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h), zero_add]
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right hu z)).trans (le_add_right le_rfl)
  rcases le_total v z with h' | h'
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h'), add_zero]
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left hw u)).trans (le_add_right le_rfl)
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) (sub_nonneg.mpr h'),
    show u - w + (v - z) = u - z + (v - w) by ring]
  exact ENNReal.ofReal_add_le

omit [Fintype V] in
private theorem move_coords (hij : i ≠ j) (d : V → ℝ) (t : ℝ) :
    let e := d + t • edgeVec i j
    e i = d i + t ∧ e j = d j - t ∧ ∀ k, k ≠ i → k ≠ j → d k = e k := by
  dsimp
  refine ⟨?_, ?_, fun k hi hj => ?_⟩
  · simp [edgeVec, hij]
  · simp [edgeVec, hij.symm, sub_eq_add_neg]
  · simp [edgeVec, hi, hj]

private theorem paired_excess (hl : 0 < l) (hij : i ≠ j) (ε : ℝ) (d x : V → ℝ)
    (hd : d j ≤ d i) {t : ℝ} (ht : 0 ≤ t) :
    let e := d + t • edgeVec i j
    let y := reflectPair i j (d i - d j + t) x
    lapExcess l ε d x + lapExcess l ε d y ≤ lapExcess l ε e x + lapExcess l ε e y := by
  let r := d i - d j + t
  let e := d + t • edgeVec i j
  let y := reflectPair i j r x
  have ⟨hi, hj, ho⟩ := move_coords hij d t
  have hi' : r = d i - e j := by unfold r e; rw [hj]; ring
  have hj' : r = e i - d j := by unfold r e; rw [hi]; ring
  have eq1 : lapDensity l (y - d) = lapDensity l (x - e) :=
    reflect_density hij l x d e r ho hi' hj'
  have eq2 : lapDensity l (y - e) = lapDensity l (x - d) :=
    reflect_density hij l x e d r (fun k h k' => (ho k h k').symm) hj' hi'
  have hyi : y i = x j + r := by simp [y, reflectPair, edgeVec, hij]
  have hyj : y j = x i - r := by simp [y, reflectPair, edgeVec, hij.symm, sub_eq_add_neg]
  have hxy := density_compare (x := x) (y := y) (r := r) hl hij (by unfold r; linarith)
    (fun k hki hkj => by
      simp [y, reflectPair, edgeVec, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj])
    (by rw [hyi, hyj]; ring) (by rw [hyi, hyj]; congr 1; ring)
  have hde := density_compare (x := x - d) (y := x - e) hl hij ht
    (fun k hki hkj => congrArg (fun z => x k - z) (ho k hki hkj))
    (by simp only [Pi.sub_apply, e, hi, hj]; ring)
    (by simp only [Pi.sub_apply, e, hi, hj]; rw [← abs_neg (2*t - _)]; congr 1; ring)
  change lapExcess l ε d x + lapExcess l ε d y ≤ lapExcess l ε e x + lapExcess l ε e y
  simp only [lapExcess, eq1, eq2]
  rcases le_total (x i - x j) r with h | h
  · apply positive_exchange (hxy.1 h)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact hde.1 (by simp only [Pi.sub_apply]; unfold r at h; linarith)
  · rw [add_comm, add_comm (ENNReal.ofReal (lapDensity l x - _))]
    apply positive_exchange (hxy.2 h)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact hde.2 (by simp only [Pi.sub_apply]; unfold r at h; linarith)

/-- Moving mass from a smaller coordinate to a larger one increases the profile weakly. -/
theorem profile_exchange (hl : 0 < l) (hij : i ≠ j) (ε : ℝ) (d : V → ℝ)
    (hd : d j ≤ d i) {t : ℝ} (ht : 0 ≤ t) :
    lapProfile l ε d ≤ lapProfile l ε (d + t • edgeVec i j) := by
  let R := reflectPair i j (d i - d j + t)
  have h (e : V → ℝ) :
      ∫⁻ x, (lapExcess l ε e x + lapExcess l ε e (R x)) = 2 * lapProfile l ε e := by
    have hm := (continuous_excess l ε e).measurable
    have hr : MeasurePreserving R volume volume := reflect_preserving _ _ _
    rw [lintegral_add_left hm, hr.lintegral_comp hm, two_mul]
    rfl
  refine (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp ?_
  rw [← h, ← h]
  exact lintegral_mono fun x => paired_excess hl hij ε d x hd ht

end Reflection

section Orders

private theorem energy_increases [DecidableEq V] {i j : V} (hij : i ≠ j)
    (d : V → ℝ) (hd : d j ≤ d i) {t : ℝ} (ht : 0 < t) :
    ∑ k, (d k)^2 < ∑ k, ((d + t • edgeVec i j) k)^2 := by
  obtain ⟨hi, hj, ho⟩ := move_coords hij d t
  rw [← sub_pos, pair_delta hij (fun k h h' => congrArg (fun z : ℝ => z^2) (ho k h h').symm),
    hi, hj]
  nlinarith [mul_le_mul_of_nonneg_left hd ht.le]

private theorem refine_order (d : V → ℝ) :
    ∃ r : V → ℕ, Function.Injective r ∧ ∀ i j, d i < d j → r i < r j := by
  classical
  let key := fun i => toLex (d i, Fintype.equivFin V i)
  let lower := fun i => Finset.univ.filter (fun j => key j < key i)
  let r := fun i => (lower i).card
  have hlt {i j : V} (h : key i < key j) : r i < r j := by
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
    · intro hsub
      have hi : i ∈ lower j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact lt_irrefl (key i) (Finset.mem_filter.mp (hsub hi)).2
  refine ⟨r, ?_, fun i j h => hlt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))⟩
  intro i j h
  rcases lt_trichotomy (key i) (key j) with hl | he | hg
  · exact absurd h (hlt hl).ne
  · exact (Fintype.equivFin V).injective (congrArg (fun v => (ofLex v).2) he)
  · exact absurd h (hlt hg).ne'

variable [DecidableEq V] (a b : ι → V) (I : Finset ι)

/-- Full reversal of a ranking, with positive sign toward the larger rank. -/
def rankedShift (r : V → ℕ) : V → ℝ :=
  comparisonShift a b I fun e => if r (b e) < r (a e) then 1 else -1

omit [Fintype V] in
private theorem shift_update [DecidableEq ι] (c : ι → ℝ) {e : ι} (he : e ∈ I) (u : ℝ) :
    comparisonShift a b I (Function.update c e u) =
      comparisonShift a b I c + (u - c e) • edgeVec (a e) (b e) := by
  apply sub_eq_iff_eq_add'.mp
  rw [comparisonShift, comparisonShift, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem e he]
  · rw [Function.update_self, sub_smul]
  · intro k _ hk
    rw [Function.update_of_ne hk, sub_self]

variable [Fintype ι] {l : ℝ}

/-- One injective ranking dominates the starting change at all budgets at once. -/
theorem exists_rank_dominating (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e)
    (c₀ : ι → ℝ) (hc₀ : ∀ e, c₀ e ∈ ({-1, 0, 1} : Finset ℝ)) :
    ∃ r : V → ℕ, Function.Injective r ∧
      ∀ ε, lapProfile l ε (comparisonShift a b I c₀) ≤ lapProfile l ε (rankedShift a b I r) := by
  classical
  let C := Fintype.piFinset (fun _ : ι => ({-1, 0, 1} : Finset ℝ))
  let B := C.filter fun c => ∀ ε,
    lapProfile l ε (comparisonShift a b I c₀) ≤ lapProfile l ε (comparisonShift a b I c)
  have h0 : c₀ ∈ B := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hc₀, fun _ => le_rfl⟩
  obtain ⟨c, hc, hmax⟩ :=
    B.exists_max_image (fun u => ∑ k, (comparisonShift a b I u k)^2) ⟨_, h0⟩
  obtain ⟨hc', hle⟩ := Finset.mem_filter.mp hc
  let d := comparisonShift a b I c
  have no_move (e : ι) (he : e ∈ I) (u : ℝ) (hu : u ∈ ({-1, 0, 1} : Finset ℝ))
      (i j : V) (hij : i ≠ j) (hd : d j ≤ d i) (t : ℝ) (ht : 0 < t)
      (heq : (u - c e) • edgeVec (a e) (b e) = t • edgeVec i j) : False := by
    have hmem : Function.update c e u ∈ C := by
      apply Fintype.mem_piFinset.mpr
      intro k
      by_cases h : k = e
      · subst k; rw [Function.update_self]; exact hu
      · rw [Function.update_of_ne h]; exact Fintype.mem_piFinset.mp hc' k
    have he' : comparisonShift a b I (Function.update c e u) = d + t • edgeVec i j := by
      rw [shift_update a b I c he, heq]
    have hB : Function.update c e u ∈ B := by
      refine Finset.mem_filter.mpr ⟨hmem, fun ε => ?_⟩
      rw [he']
      exact (hle ε).trans (profile_exchange hl hij ε d hd ht.le)
    have h := hmax _ hB
    rw [he'] at h
    exact (energy_increases hij d hd ht).not_ge h
  obtain ⟨r, hr, hsort⟩ := refine_order d
  have heq : comparisonShift a b I c = rankedShift a b I r := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hc1 := Fintype.mem_piFinset.mp hc' e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1
    have hp (h : d (b e) ≤ d (a e)) : c e = 1 := by
      by_contra hn
      exact no_move e he 1 (by simp) _ _ (hne e he) h (1 - c e)
        (by rcases hc1 with h1 | h1 | h1 <;> norm_num [h1]; exact hn h1) rfl
    have hm (h : d (a e) ≤ d (b e)) : c e = -1 := by
      by_contra hn
      refine no_move e he (-1) (by simp) _ _ (hne e he).symm h (c e + 1)
        (by rcases hc1 with h1 | h1 | h1 <;> norm_num [h1]; exact hn h1) ?_
      rw [show -1 - c e = -(c e + 1) by ring, neg_smul, ← smul_neg, edgeVec, edgeVec, neg_sub]
    rcases lt_trichotomy (d (b e)) (d (a e)) with h | h | h
    · simp [hsort _ _ h, hp h.le]
    · linarith [hp h.le, hm h.ge]
    · simp [(hsort _ _ h).not_gt, hm h.le]
  exact ⟨r, hr, fun ε => heq ▸ hle ε⟩

end Orders

section Profiles

variable [DecidableEq V] [Fintype ι]
variable (a b : ι → V) (I : Finset ι) {l γ : ℝ}

/-- It suffices to test full reversals of injective rankings. Each is attainable. -/
theorem statistic_approx_iff (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e) (ε : ℝ) (δ : ℝ≥0∞) :
    DP (LabelAdj I) (Curve.approx ε δ) (statistic a b l) ↔
      ∀ r : V → ℕ, Function.Injective r → lapProfile l ε (rankedShift a b I r) ≤ δ := by
  rw [dp_iff]
  simp_rw [statistic_indist_iff a b hl]
  constructor
  · intro h r _
    obtain ⟨y, z, hadj, he⟩ := realize_signs a b I fun e => decide (r (b e) < r (a e))
    have hp := h z y fun k hk => (hadj k hk).symm
    rw [he] at hp
    simpa [labelSign, rankedShift] using hp
  · intro h y z hadj
    rw [scores_diff a b I (show LabelAdj I z y from fun k hk => (hadj k hk).symm)]
    obtain ⟨r, hr, hp⟩ := exists_rank_dominating a b I hl hne
      (fun e => labelVal (z e) - labelVal (y e)) (by
        intro e
        cases z e <;> cases y e <;> norm_num [labelVal])
    exact (hp ε).trans (h r hr)

theorem statisticPlus_approx_iff (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e) (ε : ℝ) (δ : ℝ≥0∞) :
    DP (LabelAdj I) (Curve.approx ε δ) (statisticPlus a b l) ↔
      ∀ r : V → ℕ, Function.Injective r → lapProfile l ε (rankedShift a b I r) ≤ δ :=
  (statisticPlus_dp_iff a b I l _).trans (statistic_approx_iff a b I hl hne ε δ)

/-- The same ranking test gives the profile of the full minimiser. -/
theorem ridgeLaw_approx_iff (hγ : 0 < γ) (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e)
    (ε : ℝ) (δ : ℝ≥0∞) :
    DP (LabelAdj I) (Curve.approx ε δ) (ridgeLaw a b hγ l) ↔
      ∀ r : V → ℕ, Function.Injective r → lapProfile l ε (rankedShift a b I r) ≤ δ :=
  (ridgeLaw_dp_iff a b hγ I l _).trans (statistic_approx_iff a b I hl hne ε δ)

end Profiles

section Complete

variable [DecidableEq V] (a b : ι → V) (I : Finset ι)

/-- Each unordered pair of distinct vertices occurs once in the unit. -/
def AllPairs : Prop :=
  ∀ i j : V, i ≠ j → ∃! e, e ∈ I ∧ ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i))

private theorem cut_allPairs (h : AllPairs a b I) (S : Finset V) :
    cutSize a b I S = S.card * Sᶜ.card := by
  let f := fun e => if a e ∈ S then (a e, b e) else (b e, a e)
  have hf (e : ι) : crossing (a e) (b e) S =
      ∑ p ∈ S ×ˢ Sᶜ, if f e = p then 1 else 0 := by
    rw [Finset.sum_ite_eq]
    by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;> simp [crossing, f, ha, hb]
  have hp (p : V × V) (hp : p ∈ S ×ˢ Sᶜ) :
      (∑ e ∈ I, if f e = p then 1 else 0) = 1 := by
    rcases p with ⟨i, j⟩
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hn := Finset.mem_compl.mp hj
    obtain ⟨e, ⟨he, he'⟩, hu⟩ := h i j (by rintro rfl; contradiction)
    rw [Finset.sum_eq_single_of_mem e he]
    · rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [f, ha, hb, hi, hn]
    · intro k hk hke
      have hne : f k ≠ (i, j) := by
        intro heq
        apply hke
        refine hu k ⟨hk, ?_⟩
        by_cases hks : a k ∈ S
        · exact Or.inl (by simpa [f, hks] using heq)
        · exact Or.inr (by simpa [f, hks, and_comm] using heq)
      simp [hne]
  unfold cutSize
  simp_rw [hf]
  rw [Finset.sum_comm, Finset.sum_congr rfl hp]
  simp

/-- Every pair once gives the cut of a balanced partition, with natural division. -/
theorem maxCut_allPairs (h : AllPairs a b I) :
    maxCut a b I = (Fintype.card V)^2 / 4 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_maxCut a b I
    rw [← hS, cut_allPairs a b I h, Nat.le_div_iff_mul_le (by decide),
      ← Finset.card_add_card_compl S]
    have hp (x y : ℤ) : x * y * 4 ≤ (x + y)^2 := by nlinarith [sq_nonneg (x - y)]
    exact_mod_cast hp S.card Sᶜ.card
  · obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := V))
      (n := Fintype.card V / 2) (by rw [Finset.card_univ]; omega)
    refine le_trans ?_ (cut_le_maxCut a b I S)
    have ht := Finset.card_add_card_compl S
    have he : Sᶜ.card = S.card ∨ Sᶜ.card = S.card + 1 := by omega
    rw [cut_allPairs a b I h, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide), ← ht]
    rcases he with he | he <;> rw [he] <;> nlinarith

end Complete

end DPLean.ComparisonGraph
