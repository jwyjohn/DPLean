import DPLean.PostTraining.ComparisonGraphLaplace
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Privacy of centred comparison scores and their order

| Choice | Setting |
| :--- | :--- |
| Schedule | Finite public vertices `V`, finite comparisons `ι`, endpoints `a,b : ι → V` and owned set `I : Finset ι`. |
| Adjacency | One unit may change any Boolean labels in `I`. All labels outside it agree by `LabelAdj I`. |
| Sampling | Independent Laplace coefficients `W` of common scale `l > 0` on all vertices. The schedule is fixed for each comparison of laws. |
| Construction | Sum the logistic losses on score differences. Add a ridge penalty of strength `γ > 0` and the linear term with coefficient `W`. Minimise on the full space. |
| Observer | The centred coefficient `W - scores a b y`, the centred minimiser, or all strict comparisons of fitted scores. Centring subtracts the mean over all public vertices. |

## Theorems

Let `n` be the number of public vertices. Write `B` for `balancedCut a b I`.
For disjoint sides of equal size, assign sign one on one side, minus one on the
other and zero elsewhere. By `cutWeight_eq_sum`, the weight is the sum over
owned comparisons of the absolute difference of the signs. Repetitions count.
Loops have weight zero. The upper bound `cutWeight_le_balancedCut` holds for
all such sides. By `exists_full_balancedCut` some pair of sides attains it
with `⌊n/2⌋` vertices on each side.

* For every real `ε` and `l > 0`, `centredStatistic_pure_iff` gives pure privacy
  exactly when `B / l ≤ ε`. For every `γ > 0`, `centredLaw_pure_iff` gives the
  same threshold for the centred fit. This includes empty types, all owned
  sets, either parity and arbitrary endpoints. By `centredLaw_dp_iff` the
  two releases satisfy the same curves for every real scale and positive penalty.
* `balancedCut_le_twice_maxCut` gives `B ≤ 2 * maxCut`. By `balancedCut_of_room`
  equality holds when disjoint sides cover every owned endpoint, one gives a
  largest cut and both have at most `⌊n/2⌋` vertices. Untouched vertices can fill
  the sides. By `maxCut_lt_balancedCut`, the saving factor is strictly below
  two whenever the full cost is positive.
* `balancedCut_star` takes one comparison from a reference to each of `k` distinct
  other vertices. It gives `B = min (2k) n` and `maxCut = k`. A gain requires
  more than half of all vertices as leaves. For `n ≥ 2`, `balancedCut_full_star`
  gives `n` against `2(n - 1)` when every other vertex is a leaf.
  With one copy of each unordered pair of distinct vertices, `balancedCut_allPairs`
  gives `2⌊n²/4⌋`, the full cost numerator.
* For positive penalty and scale, distinct owned endpoints on each comparison,
  and any real budget, `uniformRanking_iff` gives the same threshold for the
  order uniformly over all finite public backgrounds with distinct endpoints
  per comparison. Pairs may repeat. `ranking_isLUB` gives the supremum of the
  log ratios of positive event probabilities and a sequence approaching it.
  For each fixed finite schedule, even allowing loops, `orderLaw_strict` gives
  a strictly smaller budget when `B > 0`.

## Proof

`median_signs` sorts the coordinate changes. Subtracting a median preserves
the centred image and leaves an L1 cost witnessed by balanced signs.
Complementary labels chosen by the signs attain their weight. For the converse,
integrate an exponential of the signed sum against both laws. At any rate
between zero and the reciprocal scale, a larger Laplace scale bounds the
integrand times the density up to a finite constant. The positive finite
moment cancels. Taking the rate up to the reciprocal scale gives the bound.
The objective splits into a centred part and a function of the mean.
Measurable recovery transfers the result to the minimiser.

On complete schedules with equal multiplicities, swapping vertices orders
the fit by the noisy win counts. Repeated copies give consecutive multiples
of one shift. Iterating privacy for the event that one side outranks the other
and bounding its exponential tail gives the uniform lower bound.
Equality on a positive event invariant under common translations would
force the density bound to be tight after both large positive and large
negative shifts. Their log ratios sum to zero. Finiteness of the possible
order events gives strictness for a fixed schedule.

## Scope and prior work (not in Lean)

This is a small completion of `ComparisonGraphLaplace` for the centred release.
PARTLY KNOWN. For even `n`, `B` is twice the maximum bisection of the owned
comparisons, a standard graph quantity. The balanced cut formula and the ranking supremum were NOT FOUND
in the search of 30 December 2026. Subtracting a median is standard.
Subspace Differential Privacy, arXiv 2108.11527, Corollary 17, gives a sufficient
guarantee for projected Laplace noise with the scale of the full L1 sensitivity.
Formal Privacy Guarantees with Invariant Statistics, arXiv 2410.17468,
Proposition 32, shows that projecting additive noise onto the span of the query
changes keeps the guarantee. We did not find an exact cost there. Optimal Differentially Private Ranking
from Pairwise Comparisons, arXiv 2507.09388v1, Proposition 3.1, gives sufficient
individual privacy conditions.

Nothing printed is contradicted. In arXiv 2611.13485v1, mechanism (3.1) fits
the unconstrained scores and (3.3) the scores with sum zero. By its Lemma 1 the
two fits differ by a common shift, the noise mean divided by `γ`. It obtains the
centred fit by postprocessing with the same guarantee and states no smaller cost.
Proposition 1 stays valid for its edge adjacency, including a change of presence
or outcome on one pair, with `ε > 0`, `l > 8 / ε` and `γ > 1 / ε`.
The parameters here range freely over positive scales and penalties and are
not tied to the experiments. That mechanism has at most one outcome per pair.
For fixed vertices this leaves finitely many schedules. Repeated pairs are
needed to approach the ranking supremum when `B > 0`.

A unit gains nothing when a largest cut can be balanced with vertices that it does
not touch. This holds for each unit that touches at most `⌊n/2⌋` vertices.
For independent isotropic Gaussian noise the mean is independent of the
centred noise and the label shift has sum zero, so centring gives no gain.
The results here do not treat private schedules, changes of presence or
approximate privacy thresholds.
-/

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section
namespace DPLean.CentredScores
open ComparisonGraph LabelObjective

variable {V ι : Type*}

section Projection

variable [Fintype V]

/-- Remove the mean over every public vertex. -/
def centre (x : V → ℝ) (i : V) : ℝ := x i - (∑ j, x j) / Fintype.card V

theorem measurable_centre : Measurable (centre (V := V)) := by
  unfold centre
  fun_prop

theorem centre_sub_const (x : V → ℝ) (c : ℝ) :
    centre (fun i => x i - c) = centre x := by
  funext i
  have : Nonempty V := ⟨i⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [centre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem weighted_centre (s x : V → ℝ) (hs : ∑ i, s i = 0) :
    ∑ i, s i * centre x i = ∑ i, s i * x i := by
  simp only [centre, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]

end Projection

section Signs

variable [DecidableEq V]

/-- A positive side, a negative side and zeros off both sides. -/
def sgn (S T : Finset V) (i : V) : ℝ :=
  (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)

private theorem sgn_abs_bound (S T : Finset V) (i : V) : |sgn S T i| ≤ 1 := by
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> norm_num [sgn, h, k]

variable [Fintype V]

private theorem sgn_total {S T : Finset V} (he : S.card = T.card) :
    ∑ i, sgn S T i = 0 := by
  simp [sgn, Finset.sum_sub_distrib, he]

omit [DecidableEq V] in
private theorem sorted_vertices (d : V → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, Monotone (d ∘ e) := by
  let f := (Fintype.equivFin V).symm
  exact ⟨(Tuple.sort (d ∘ f)).trans f, Tuple.monotone_sort (d ∘ f)⟩

/-- A median and a balanced witness for the sum of absolute deviations. -/
theorem median_signs (d : V → ℝ) :
    ∃ (c : ℝ) (S T : Finset V), Disjoint S T ∧ S.card = T.card ∧
      S.card = Fintype.card V / 2 ∧
      mass₁ (fun i => d i - c) = ∑ i, sgn S T i * d i := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨0, ∅, ∅, by simp [mass₁]⟩
  | inr h =>
    have hn := Fintype.card_pos (α := V)
    obtain ⟨e, he⟩ := sorted_vertices d
    let k : Fin (Fintype.card V) := ⟨Fintype.card V / 2, by omega⟩
    let S := (Finset.Ioi k.rev).map e.toEmbedding
    let T := (Finset.Iio k).map e.toEmbedding
    have hS (i : V) : i ∈ S ↔ k.rev < e.symm i := by simp [S, Finset.mem_map_equiv]
    have hT (i : V) : i ∈ T ↔ e.symm i < k := by simp [T, Finset.mem_map_equiv]
    have hk : k.val = Fintype.card V / 2 := rfl
    have hr := Fin.val_rev k
    have hcard : S.card = T.card := by
      simp only [S, T, Finset.card_map, Fin.card_Ioi, Fin.card_Iio]
      omega
    refine ⟨d (e k), S, T, Finset.disjoint_left.mpr ?_, hcard,
      by rw [hcard]; simp [T, Fin.card_Iio, hk], ?_⟩
    · intro i hi hj
      have := (hS i).mp hi
      have := (hT i).mp hj
      omega
    have hsum (c : ℝ) :
        ∑ i, sgn S T i * (d i - c) = ∑ i, sgn S T i * d i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sgn_total hcard,
        zero_mul, sub_zero]
    rw [← hsum (d (e k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [sgn, hS, hT, e.symm_apply_apply]
    by_cases hu : k.rev < j
    · have hj : k ≤ j := by omega
      have hle : d (e k) ≤ d (e j) := he hj
      simp [hu, hj.not_gt, abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hl : j < k
    · have hle : d (e j) ≤ d (e k) := he hl.le
      simp [hu, hl, abs_of_nonpos (sub_nonpos.mpr hle)]
    have hj : j = k := by omega
    simp [hj]

end Signs

section Graph

variable [DecidableEq V] (a b : ι → V) (I : Finset ι)

/-- The two cuts count a comparison twice if its signs are opposite. -/
def cutWeight (S T : Finset V) : ℕ := cutSize a b I S + cutSize a b I T

private theorem crossing_sum (S T : Finset V) (h : Disjoint S T) (i j : V) :
    ((crossing i j S + crossing i j T : ℕ) : ℝ) = |sgn S T i - sgn S T j| := by
  have hi : i ∈ S → i ∉ T := fun h' => Finset.disjoint_left.mp h h'
  have hj : j ∈ S → j ∉ T := fun h' => Finset.disjoint_left.mp h h'
  by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ T <;>
    by_cases h₃ : j ∈ S <;> by_cases h₄ : j ∈ T <;>
    norm_num [crossing, sgn, h₁, h₂, h₃, h₄] <;> tauto

theorem cutWeight_eq_sum (S T : Finset V) (h : Disjoint S T) :
    (cutWeight a b I S T : ℝ) = ∑ e ∈ I, |sgn S T (a e) - sgn S T (b e)| := by
  rw [cutWeight, cutSize, cutSize, ← Finset.sum_add_distrib, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => crossing_sum S T h _ _

variable [Fintype V]

/-- Disjoint equally sized sides, with all unused vertices assigned zero. -/
def balancedCut : ℕ :=
  (Finset.univ.filter (fun p : Finset V × Finset V =>
    Disjoint p.1 p.2 ∧ p.1.card = p.2.card)).sup fun p => cutWeight a b I p.1 p.2

theorem cutWeight_le_balancedCut {S T : Finset V} (h : Disjoint S T) (he : S.card = T.card) :
    cutWeight a b I S T ≤ balancedCut a b I :=
  Finset.le_sup (f := fun p : Finset V × Finset V => cutWeight a b I p.1 p.2)
    (b := (S,T)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩)

theorem exists_balancedCut :
    ∃ S T : Finset V, Disjoint S T ∧ S.card = T.card ∧
      cutWeight a b I S T = balancedCut a b I := by
  let P := Finset.univ.filter (fun p : Finset V × Finset V =>
    Disjoint p.1 p.2 ∧ p.1.card = p.2.card)
  have hm : (∅, ∅) ∈ P := by simp [P]
  obtain ⟨⟨S,T⟩, h, he⟩ := Finset.exists_mem_eq_sup P ⟨_, hm⟩
    (fun p => cutWeight a b I p.1 p.2)
  exact ⟨S, T, (Finset.mem_filter.mp h).2.1, (Finset.mem_filter.mp h).2.2, he.symm⟩

private theorem weighted_incidence (s : V → ℝ) (c : ι → ℝ) :
    ∑ v, s v * comparisonShift a b I c v = ∑ e ∈ I, c e * (s (a e) - s (b e)) := by
  simp only [comparisonShift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [edgeVec, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

variable [Fintype ι]

private theorem label_change {y z : ι → Bool} (h : LabelAdj I y z) :
    scores a b y - scores a b z =
      comparisonShift a b I (fun e => labelVal (y e) - labelVal (z e)) := by
  simp only [scores, labelSum, WithLp.ofLp_sum, WithLp.ofLp_smul, features,
    comparisonShift, ← Finset.sum_sub_distrib, ← sub_smul]
  symm
  refine Finset.sum_subset (Finset.subset_univ I) fun e _ he => ?_
  rw [h e he, sub_self, zero_smul]

private theorem weighted_upper {y z : ι → Bool} (h : LabelAdj I y z)
    {S T : Finset V} (hd : Disjoint S T) :
    ∑ i, sgn S T i * (scores a b y - scores a b z) i ≤ (cutWeight a b I S T : ℝ) := by
  rw [label_change a b I h, weighted_incidence, cutWeight_eq_sum a b I S T hd]
  refine Finset.sum_le_sum fun e _ => ?_
  cases y e <;> cases z e <;> simp [labelVal, le_abs_self]
  linarith [neg_le_abs (sgn S T (a e) - sgn S T (b e))]

private theorem attaining_labels (S T : Finset V) (hd : Disjoint S T) :
    ∃ y z, LabelAdj I y z ∧
      ∑ i, sgn S T i * (scores a b y - scores a b z) i = (cutWeight a b I S T : ℝ) := by
  classical
  let u := fun e => sgn S T (a e) - sgn S T (b e)
  let y := fun e => decide (0 ≤ u e)
  let z := fun e => if e ∈ I then !y e else y e
  have h : LabelAdj I y z := fun e he => by simp [z, he]
  refine ⟨y, z, h, ?_⟩
  rw [label_change a b I h, weighted_incidence, cutWeight_eq_sum a b I S T hd]
  refine Finset.sum_congr rfl fun e he => ?_
  change (labelVal (y e) - labelVal (z e)) * u e = |u e|
  by_cases hu : 0 ≤ u e
  · simp [z, y, he, hu, labelVal, abs_of_nonneg hu]
  · simp [z, y, he, hu, labelVal, abs_of_neg (lt_of_not_ge hu)]

end Graph

section Moments

variable [Fintype V] {l t : ℝ}

private def tilt (s : V → ℝ) (t : ℝ) (x : V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * ∑ i, s i * x i))

private theorem measurable_tilt (s : V → ℝ) (t : ℝ) : Measurable (tilt s t) := by
  unfold tilt
  fun_prop

private theorem tilt_finite (hl : 0 < l) (ht : 0 ≤ t) (ht' : t < 1 / l)
    (s : V → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    (∫⁻ w, tilt s t w ∂lapVec l) ≠ ∞ := by
  let r := (1 / l - t)⁻¹
  have hr : 0 < r := inv_pos.mpr (sub_pos.mpr ht')
  let K := (2 * r) ^ Fintype.card V / (2 * l) ^ Fintype.card V
  have hK : 0 < K := by unfold K; positivity
  have hp := lapVec_probability (V := V) hr
  have hmass : ∫⁻ w : V → ℝ, ENNReal.ofReal (lapDensity r w) = 1 := by
    have h := measure_univ (μ := lapVec (V := V) r)
    rwa [lapVec, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hd (u : ℝ) : Measurable (fun w : V → ℝ => ENNReal.ofReal (lapDensity u w)) := by
    unfold lapDensity mass₁
    fun_prop
  rw [lapVec, lintegral_withDensity_eq_lintegral_mul _ (hd l) (measurable_tilt s t)]
  refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ w, ENNReal.ofReal K *
    ENNReal.ofReal (lapDensity r (w : V → ℝ))) (lintegral_mono fun w => ?_) ?_)
  · have hdot : ∑ i, s i * w i ≤ mass₁ w := by
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs i)
    have hden : 0 ≤ lapDensity l w := by unfold lapDensity; positivity
    rw [Pi.mul_apply, tilt, ← ENNReal.ofReal_mul hden, ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have he : -mass₁ w / l + t * (∑ i, s i * w i) ≤ -mass₁ w / r := by
      rw [show -mass₁ w / r = -mass₁ w * (1 / l - t) by simp [r, div_eq_mul_inv]]
      rw [div_eq_mul_inv, one_div]
      linarith [mul_le_mul_of_nonneg_left hdot ht]
    rw [lapDensity, div_mul_eq_mul_div, ← Real.exp_add]
    refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)).trans_eq ?_
    unfold K lapDensity
    field_simp
  · rw [lintegral_const_mul _ (hd r), hmass, mul_one]
    exact ENNReal.ofReal_lt_top

private theorem tilt_positive (hl : 0 < l) (s : V → ℝ) (t : ℝ) :
    (∫⁻ w, tilt s t w ∂lapVec l) ≠ 0 := by
  have hp := lapVec_probability (V := V) hl
  have hs : Function.support (tilt s t) = Set.univ :=
    Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply ne_of_gt
  rw [lintegral_pos_iff_support (measurable_tilt s t), hs, measure_univ]
  exact zero_lt_one

end Moments

section Statistic

variable [Fintype V] [DecidableEq V] [Fintype ι]
variable (a b : ι → V) (I : Finset ι) {l ε : ℝ}

/-- The coefficient of the perturbed objective with its mean removed. -/
def centredStatistic (l : ℝ) (y : ι → Bool) : Measure (V → ℝ) :=
  (statistic a b l y).map centre

private theorem centred_upper (hl : 0 < l) (h : (balancedCut a b I : ℝ) / l ≤ ε) :
    DP (LabelAdj I) (Curve.pureDP ε) (centredStatistic a b l) := by
  intro y z hyz
  let d := scores a b z - scores a b y
  obtain ⟨c, S, T, hd, he, _, hm⟩ := median_signs d
  let u := fun i => d i - c
  have hb : mass₁ u / l ≤ ε := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hl.le) h
    rw [show mass₁ u = _ from hm]
    exact (weighted_upper a b I (y := z) (z := y) (fun i hi => (hyz i hi).symm) hd).trans
      (Nat.cast_le.mpr (cutWeight_le_balancedCut a b I hd he))
  have hp := (profile_zero_iff hl ε u).mpr hb
  rw [profile_eq_hockeyStick hl, hockeyStick_le_iff] at hp
  let f := fun x => centre (x - scores a b z)
  have hf : Measurable f := measurable_centre.comp (measurable_sub_const _)
  have hf' : f ∘ (fun x => x + u) = centre ∘ (fun x => x - scores a b y) := by
    funext x
    change centre (x + u - scores a b z) = centre (x - scores a b y)
    have hu : x + u - scores a b z = fun i => (x - scores a b y) i - c := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, u, d]
      ring
    rw [hu, centre_sub_const]
  have hmap := hp.map hf
  rw [Measure.map_map hf (measurable_add_const _), hf'] at hmap
  unfold centredStatistic statistic
  rw [Measure.map_map measurable_centre (measurable_sub_const _),
    Measure.map_map measurable_centre (measurable_sub_const _)]
  exact hmap

private theorem tilt_statistic (s : V → ℝ) (hs : ∑ i, s i = 0) (t : ℝ)
    (y : ι → Bool) :
    ∫⁻ x, tilt s t x ∂centredStatistic a b l y =
      ENNReal.ofReal (Real.exp (-(t * ∑ i, s i * scores a b y i))) *
        ∫⁻ w, tilt s t w ∂lapVec l := by
  rw [centredStatistic, statistic, Measure.map_map measurable_centre (measurable_sub_const _),
    lintegral_map (measurable_tilt s t) (measurable_centre.comp (measurable_sub_const _)),
    ← lintegral_const_mul _ (measurable_tilt s t)]
  refine lintegral_congr fun w => ?_
  simp only [Function.comp_apply, tilt, weighted_centre s _ hs, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem tilt_bound (hl : 0 < l)
    (hp : DP (LabelAdj I) (Curve.pureDP ε) (centredStatistic a b l))
    (s : V → ℝ) (hs : ∑ i, s i = 0) (hb : ∀ i, |s i| ≤ 1)
    {y z : ι → Bool} (hyz : LabelAdj I y z) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / l) :
    t * ∑ i, s i * (scores a b y - scores a b z) i ≤ ε := by
  have h := lintegral_mono' (indist_pureDP_iff_le.mp (hp hyz)) (le_refl (tilt s t))
  rw [lintegral_smul_measure, smul_eq_mul, tilt_statistic a b s hs,
    tilt_statistic a b s hs, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left (tilt_positive hl s t) (tilt_finite hl ht ht' s hb),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- For every finite schedule, all owned sets, positive scale and real budget. -/
theorem centredStatistic_pure_iff (hl : 0 < l) (ε : ℝ) :
    DP (LabelAdj I) (Curve.pureDP ε) (centredStatistic a b l) ↔
      (balancedCut a b I : ℝ) / l ≤ ε := by
  refine ⟨fun hp => ?_, centred_upper a b I hl⟩
  obtain ⟨S, T, hd, he, hmax⟩ := exists_balancedCut a b I
  obtain ⟨y, z, hyz, hw⟩ := attaining_labels a b I S T hd
  rw [← hmax, ← hw, div_eq_inv_mul, ← one_div]
  have htend : Tendsto (fun t : ℝ => t) (𝓝[<] (1 / l)) (𝓝 (1 / l)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (htend.mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (one_div_pos.mpr hl))] with t ht ht0
  exact tilt_bound a b I hl hp _ (sgn_total he) (sgn_abs_bound S T) hyz ht0.le ht

end Statistic

section Fit

variable [Fintype V]

private theorem centre_total (x : V → ℝ) : ∑ i, centre x i = 0 := by
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    simp [centre, Finset.sum_sub_distrib]
    field_simp
    ring

private theorem centre_fixed (x : V → ℝ) : centre (centre x) = centre x := by
  funext i
  rw [centre, centre_total, zero_div, sub_zero]

variable [DecidableEq V] [Fintype ι] (a b : ι → V) {γ : ℝ}

private def cost (γ : ℝ) (v x : V → ℝ) : ℝ :=
  publicPart (features a b) (ridge γ) (WithLp.toLp 2 x) +
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 x⟫

private theorem cost_translate (γ : ℝ) (v x : V → ℝ) (hx : ∑ i, x i = 0) (t : ℝ) :
    cost a b γ v (fun i => x i + t) = cost a b γ (centre v) x +
      γ / 2 * (Fintype.card V * t ^ 2) + t * ∑ i, v i := by
  simp only [cost, publicPart, features_inner, add_sub_add_right_eq_sub]
  simp only [ridge, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, centre, add_sq, add_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, hx]
  ring

private theorem cost_decompose (γ : ℝ) (v x : V → ℝ) :
    cost a b γ v x = cost a b γ (centre v) (centre x) +
      γ / 2 * (Fintype.card V * ((∑ i, x i) / Fintype.card V) ^ 2) +
      ((∑ i, x i) / Fintype.card V) * ∑ i, v i := by
  have h := cost_translate a b γ v (centre x) (centre_total x) ((∑ i, x i) / Fintype.card V)
  simpa only [centre, sub_add_cancel] using h

private theorem centre_min (hγ : 0 < γ) (v x : V → ℝ)
    (h : ∀ u, cost a b γ v x ≤ cost a b γ v u) (u : V → ℝ) :
    cost a b γ (centre v) (centre x) ≤ cost a b γ (centre v) u := by
  have hx := h (fun i => centre u i + (∑ j, x j) / Fintype.card V)
  rw [cost_decompose a b γ v x, cost_translate a b γ v (centre u) (centre_total u)] at hx
  refine le_trans (b := cost a b γ (centre v) (centre u)) (by linarith only [hx]) ?_
  rw [cost_decompose a b γ (centre v) u, centre_fixed, centre_total, mul_zero, add_zero]
  exact le_add_of_nonneg_right (by positivity)

variable (hγ : 0 < γ)

/-- The fitted scores in ordinary coordinates, with their mean removed. -/
def centredLaw (l : ℝ) (y : ι → Bool) : Measure (V → ℝ) :=
  (ridgeLaw a b hγ l y).map (fun x => centre (WithLp.ofLp x))

private theorem fit_centred (y : ι → Bool) (w : V → ℝ) :
    WithLp.toLp 2 (centre (WithLp.ofLp (fit a b hγ y (WithLp.toLp 2 w)))) =
      fit a b hγ (fun _ => false) (WithLp.toLp 2 (centre (w - scores a b y))) := by
  let v := w - scores a b y
  let x := fit a b hγ y (WithLp.toLp 2 w)
  have hx (u : V → ℝ) : cost a b γ v (WithLp.ofLp x) ≤ cost a b γ v u := by
    have h := isMinOn_iff.mp (fit_isMin a b hγ y (WithLp.toLp 2 w))
      (WithLp.toLp 2 u) (Set.mem_univ _)
    rw [objective_eq, objective_eq] at h
    exact h
  refine ridge_min_unique (features a b) hγ (fun _ => false) _ _ _ ?_
    (fit_isMin a b hγ _ _)
  apply isMinOn_iff.mpr
  intro η _
  have hz : labelSum (features a b) (fun _ => false) = 0 := by simp [labelSum, labelVal]
  rw [objective_eq, objective_eq, hz, sub_zero]
  exact centre_min a b hγ v _ hx (WithLp.ofLp η)

/-- Both releases satisfy the same curves for every positive ridge penalty. -/
theorem centredLaw_dp_iff (I : Finset ι) (l : ℝ) (c : Curve) :
    DP (LabelAdj I) c (centredLaw a b hγ l) ↔
      DP (LabelAdj I) c (centredStatistic a b l) := by
  let y₀ : ι → Bool := fun _ => false
  let g := fit a b hγ y₀
  let e : (V → ℝ) ≃ᵐ EuclideanSpace ℝ V := MeasurableEquiv.toLp 2 (V → ℝ)
  have hg : Measurable g := measurable_ridge_min _ hγ (fit_isMin a b hγ) y₀
  have hj : Function.Injective g := by
    refine minimiser_injective (features a b) (differentiable_ridge γ) fun v η => ?_
    have hz : labelSum (features a b) y₀ = 0 := by simp [labelSum, y₀, labelVal]
    have h := isMinOn_iff.mp (fit_isMin a b hγ y₀ v) η (Set.mem_univ η)
    rwa [objective_eq, objective_eq, hz, sub_zero] at h
  have hm := e.symm.measurable.comp (hg.comp e.measurable)
  obtain ⟨r, hr, hr'⟩ := exists_recover hm (e.symm.injective.comp (hj.comp e.injective))
  have hf (y : ι → Bool) :
      centredLaw a b hγ l y = (centredStatistic a b l y).map (e.symm ∘ g ∘ e) := by
    have hy : Measurable (fun w : V → ℝ => fit a b hγ y (WithLp.toLp 2 w)) :=
      (measurable_ridge_min _ hγ (fit_isMin a b hγ) y).comp e.measurable
    have hc : Measurable (fun x : EuclideanSpace ℝ V => centre (WithLp.ofLp x)) :=
      measurable_centre.comp e.symm.measurable
    rw [centredLaw, ridgeLaw, Measure.map_map hc hy, centredStatistic, statistic,
      Measure.map_map measurable_centre (measurable_sub_const _),
      Measure.map_map hm (measurable_centre.comp (measurable_sub_const _))]
    congr 1
    funext w
    exact congrArg WithLp.ofLp (fit_centred a b hγ y w)
  rw [dp_iff, dp_iff]
  simp_rw [hf, indist_map_iff_of_recover hm hr hr']

/-- The centred ridge minimiser for all positive scales and penalties and real budgets. -/
theorem centredLaw_pure_iff (I : Finset ι) {l : ℝ} (hl : 0 < l) (ε : ℝ) :
    DP (LabelAdj I) (Curve.pureDP ε) (centredLaw a b hγ l) ↔
      (balancedCut a b I : ℝ) / l ≤ ε :=
  (centredLaw_dp_iff a b hγ I l _).trans (centredStatistic_pure_iff a b I hl ε)

end Fit

section Consequences

variable [Fintype V] [DecidableEq V] (a b : ι → V) (I : Finset ι)

/-- An attaining pair can use half of all vertices on each side, rounded down. -/
theorem exists_full_balancedCut [Fintype ι] :
    ∃ S T : Finset V, Disjoint S T ∧ S.card = T.card ∧ S.card = Fintype.card V / 2 ∧
      cutWeight a b I S T = balancedCut a b I := by
  obtain ⟨P, Q, hd, he, hw⟩ := exists_balancedCut a b I
  obtain ⟨y, z, hyz, h⟩ := attaining_labels a b I P Q hd
  let d := scores a b y - scores a b z
  obtain ⟨c, S, T, hst, hc, hn, hm⟩ := median_signs d
  refine ⟨S, T, hst, hc, hn, le_antisymm (cutWeight_le_balancedCut a b I hst hc) ?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [← hw, ← h]
  refine le_trans (b := mass₁ (fun i => d i - c)) ?_ (hm.trans_le (weighted_upper a b I hyz hst))
  have hz : ∑ i, sgn P Q i * (d i - c) = ∑ i, sgn P Q i * d i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sgn_total he, zero_mul, sub_zero]
  refine hz.ge.trans (Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (sgn_abs_bound P Q i)

theorem balancedCut_le_twice_maxCut : balancedCut a b I ≤ 2 * maxCut a b I := by
  obtain ⟨S, T, _, _, h⟩ := exists_balancedCut a b I
  rw [← h, cutWeight, two_mul]
  exact Nat.add_le_add (cut_le_maxCut a b I S) (cut_le_maxCut a b I T)

/-- A largest cut on the touched vertices has room for balancing on both sides. -/
theorem balancedCut_of_room (S T : Finset V) (hd : Disjoint S T)
    (hs : S.card ≤ Fintype.card V / 2) (ht : T.card ≤ Fintype.card V / 2)
    (hc : ∀ e ∈ I, a e ∈ S ∪ T ∧ b e ∈ S ∪ T)
    (hm : cutSize a b I S = maxCut a b I) :
    balancedCut a b I = 2 * maxCut a b I := by
  obtain ⟨P, hsp, hpt, hp⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_compl_iff_disjoint_right.mpr hd) hs (by rw [Finset.card_compl]; omega)
  obtain ⟨Q, htq, hqp, hq⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_compl_comm.mp hpt) ht (by rw [Finset.card_compl]; omega)
  have hd' := Finset.subset_compl_iff_disjoint_left.mp hqp
  refine le_antisymm (balancedCut_le_twice_maxCut a b I) (le_trans ?_
    (cutWeight_le_balancedCut a b I hd' (hp.trans hq.symm)))
  have mem (i : V) (hi : i ∈ S ∪ T) : (i ∈ P ↔ i ∈ S) ∧ (i ∈ Q ↔ i ∉ S) := by
    rcases Finset.mem_union.mp hi with h | h
    · simp [h, hsp h, Finset.disjoint_left.mp hd' (hsp h)]
    · simp [htq h, Finset.disjoint_right.mp hd' (htq h), Finset.disjoint_right.mp hd h]
  rw [← hm, two_mul, cutWeight, cutSize, cutSize, cutSize, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨ha, hb⟩ := hc e he
  simp [crossing, (mem _ ha).1, (mem _ hb).1, (mem _ ha).2, (mem _ hb).2, not_iff_not]

/-- A positive full cost falls by a factor strictly below two. -/
theorem maxCut_lt_balancedCut (hpos : 0 < maxCut a b I) :
    maxCut a b I < balancedCut a b I := by
  obtain ⟨C, hm⟩ := exists_maxCut a b I
  obtain ⟨S, hs, hsize⟩ : ∃ S : Finset V, cutSize a b I S = maxCut a b I ∧
      S.card ≤ Sᶜ.card := by
    rcases le_total C.card Cᶜ.card with h | h
    · exact ⟨C, hm, h⟩
    · refine ⟨Cᶜ, ?_, by simpa using h⟩
      simp [cutSize, crossing, not_iff_not] at hm ⊢
      exact hm
  have hp : 0 < cutSize a b I S := hs.symm ▸ hpos
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  have cross : ¬ (a e ∈ S ↔ b e ∈ S) := by simpa [crossing] using hne
  obtain ⟨i, j, hi, hj, heq⟩ : ∃ i j, i ∈ S ∧ j ∉ S ∧
      ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)) := by
    by_cases ha : a e ∈ S
    · exact ⟨_, _, ha, fun hb => cross (iff_of_true ha hb), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b e, a e, of_not_not fun hb => cross (iff_of_false ha hb), ha, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨T, hjt, ht, he'⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hj))
    (by simpa using Finset.card_pos.mpr ⟨i, hi⟩) hsize
  have hd := Finset.subset_compl_iff_disjoint_left.mp ht
  have hit := Finset.disjoint_left.mp hd hi
  have hj' := Finset.singleton_subset_iff.mp hjt
  have hT : 0 < cutSize a b I T := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨e, he, ?_⟩
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [crossing, ha, hb, hit, hj']
  refine lt_of_lt_of_le ?_ (cutWeight_le_balancedCut a b I hd he'.symm)
  rw [cutWeight, hs]
  omega

end Consequences

section Stars

variable [Fintype V] [DecidableEq V] (r : V) (L : Finset V)

omit [Fintype V] in
private theorem spoke_count (S : Finset V) (hr : r ∉ S) (h : S ⊆ L) :
    cutSize (fun _ => r) id L S = S.card := by
  simp [cutSize, crossing, hr, Finset.inter_eq_right.mpr h]

private theorem star_bound (S : Finset V) :
    cutSize (fun _ => r) id L S ≤ if r ∈ S then Sᶜ.card else S.card := by
  refine (Finset.sum_le_sum_of_subset (f := fun j => crossing r (id j) S)
    (Finset.subset_univ L)).trans ?_
  by_cases hr : r ∈ S
  · simpa [cutSize, crossing, hr] using
      (spoke_count r Finset.univ Sᶜ (by simp [hr]) (Finset.subset_univ _)).le
  · simpa [hr, cutSize] using (spoke_count r Finset.univ S hr (Finset.subset_univ _)).le

/-- One comparison between the reference and each leaf, with all other vertices public. -/
theorem balancedCut_star (hr : r ∉ L) :
    balancedCut (fun _ => r) id L = min (2 * L.card) (Fintype.card V) ∧
      maxCut (fun _ => r) id L = L.card := by
  have hm := maxCut_eq_card (fun _ => r) id L L (by intro e he; simp [hr, he])
  refine ⟨le_antisymm (le_min ?_ ?_) ?_, hm⟩
  · rw [← hm]
    exact balancedCut_le_twice_maxCut _ _ _
  · obtain ⟨S, T, hd, hc, hw⟩ := exists_balancedCut (fun _ => r) id L
    rw [← hw, cutWeight]
    have hn := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hd] at hn
    have hs := star_bound r L S
    have ht := star_bound r L T
    have hs' := Finset.card_add_card_compl S
    have ht' := Finset.card_add_card_compl T
    by_cases h : r ∈ S
    · simp only [h, Finset.disjoint_left.mp hd h, ↓reduceIte] at hs ht
      omega
    · by_cases h' : r ∈ T <;> simp only [h, h', ↓reduceIte] at hs ht <;> omega
  · rcases le_total L.card Lᶜ.card with h | h
    · by_cases hem : L.card = 0
      · simp [hem]
      have hn := Finset.card_add_card_compl L
      have he := balancedCut_of_room (fun _ => r) id L L {r} (by simp [hr])
        (by omega) (by rw [Finset.card_singleton]; omega) (by intro e he; simp [he])
        ((spoke_count r L L hr (Finset.Subset.refl _)).trans hm.symm)
      rw [he, hm]
      exact min_le_left _ _
    · obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq h
      have hd : Disjoint Lᶜ T := Finset.disjoint_left.mpr fun _ hi hj =>
        Finset.mem_compl.mp hi (ht hj)
      refine le_trans (min_le_right _ _) (le_trans ?_
        (cutWeight_le_balancedCut (fun _ => r) id L hd hc.symm))
      have hh : cutSize (fun _ => r) id L Lᶜ = L.card := by
        have hcross (e : V) (he : e ∈ L) : crossing r (id e) Lᶜ = 1 := by
          simp [crossing, hr, he]
        rw [cutSize, Finset.sum_congr rfl hcross]
        simp
      rw [cutWeight, hh, spoke_count r L T (fun h => hr (ht h)) ht, hc,
        Finset.card_add_card_compl]

/-- A reference compared once with every other vertex, for either parity and at least two vertices. -/
theorem balancedCut_full_star (hn : 2 ≤ Fintype.card V) :
    balancedCut (fun _ => r) id (Finset.univ.erase r) = Fintype.card V ∧
      2 * maxCut (fun _ => r) id (Finset.univ.erase r) = 2 * (Fintype.card V - 1) := by
  obtain ⟨hb, hm⟩ := balancedCut_star r (Finset.univ.erase r) (by simp)
  rw [hb, hm, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

end Stars

section Complete

variable [Fintype V] [DecidableEq V] (a b : ι → V) (I : Finset ι)

private theorem complete_crossings (h : AllPairs a b I) (S : Finset V) :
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

/-- One copy of every unordered pair of distinct vertices, with natural division. -/
theorem balancedCut_allPairs (h : AllPairs a b I) :
    balancedCut a b I = 2 * ((Fintype.card V)^2 / 4) := by
  rw [← maxCut_allPairs a b I h]
  obtain ⟨_, S, T, hd, he, hn, _⟩ := median_signs (fun _ : V => 0)
  have side (P : Finset V) (hp : P.card = Fintype.card V / 2) :
      maxCut a b I ≤ cutSize a b I P := by
    have ht := Finset.card_add_card_compl P
    have hc : Pᶜ.card = P.card ∨ Pᶜ.card = P.card + 1 := by omega
    rw [maxCut_allPairs a b I h, complete_crossings a b I h, ← Nat.lt_succ_iff,
      Nat.div_lt_iff_lt_mul (by decide), ← ht]
    rcases hc with hc | hc <;> rw [hc] <;> nlinarith
  refine le_antisymm (balancedCut_le_twice_maxCut a b I) (le_trans ?_
    (cutWeight_le_balancedCut a b I hd he))
  rw [two_mul, cutWeight]
  exact Nat.add_le_add (side S hn) (side T (he.symm.trans hn))

end Complete

section Orders

variable [Fintype V] [DecidableEq V]

/-- Every strict comparison of fitted scores. Ties give false in both directions. -/
def orderBits (x : V → ℝ) (p : V × V) : Bool := if x p.2 < x p.1 then true else false

omit [DecidableEq V] [Fintype V] in
private theorem order_measurable : Measurable (orderBits (V := V)) := by
  refine Measurable.of_eval fun p => ?_
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const measurable_const

variable [Fintype ι] (a b : ι → V) {γ : ℝ} (hγ : 0 < γ)

/-- Law of the full strict order relation, including every pair of public vertices. -/
def orderLaw (l : ℝ) (y : ι → Bool) : Measure (V × V → Bool) :=
  (centredLaw a b hγ l y).map orderBits

private theorem cost_perm (hs : ∀ (x : V → ℝ) (p : Equiv.Perm V),
    publicPart (features a b) (ridge γ) (WithLp.toLp 2 (x ∘ p)) =
      publicPart (features a b) (ridge γ) (WithLp.toLp 2 x))
    (v x : V → ℝ) (p : Equiv.Perm V) :
    cost a b γ (v ∘ p) (x ∘ p) = cost a b γ v x := by
  rw [cost, cost, hs]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp p (fun i => ⟪v i, x i⟫)

private theorem swap_cost (γ : ℝ) (v x : V → ℝ) (i j : V) :
    cost a b γ v (x ∘ Equiv.swap i j) - cost a b γ (v ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) =
      (v i - v j) * (x j - x i) := by
  by_cases hij : i = j
  · subst j
    simp
  simp only [cost, add_sub_add_left_eq_sub, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset V)) (by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]), Finset.sum_pair hij]
  simp [Function.comp_apply]
  ring

include hγ in
private theorem order_from_cost
    (hs : ∀ (x : V → ℝ) (p : Equiv.Perm V),
      publicPart (features a b) (ridge γ) (WithLp.toLp 2 (x ∘ p)) =
        publicPart (features a b) (ridge γ) (WithLp.toLp 2 x))
    (v x : V → ℝ) (hx : ∀ u, cost a b γ v x ≤ cost a b γ v u) (i j : V) :
    x j < x i ↔ v i < v j := by
  let p := Equiv.swap i j
  have hm (u : V → ℝ) : cost a b γ (v ∘ p) (x ∘ p) ≤ cost a b γ (v ∘ p) u := by
    have h := hx (u ∘ p)
    rw [← cost_perm a b hs v x p, ← cost_perm a b hs v (u ∘ p) p] at h
    simpa [Function.comp_def, p] using h
  have hu (w z : V → ℝ) (hz : ∀ u, cost a b γ w z ≤ cost a b γ w u) :
      WithLp.toLp 2 z = fit a b hγ (fun _ => false) (WithLp.toLp 2 w) := by
    refine ridge_min_unique (features a b) hγ _ _ _ _ ?_ (fit_isMin a b hγ _ _)
    refine isMinOn_iff.mpr fun u _ => ?_
    rw [objective_eq, objective_eq]
    simp only [labelSum, labelVal, Bool.false_eq_true, ↓reduceIte, zero_smul,
      Finset.sum_const_zero, sub_zero]
    exact hz (WithLp.ofLp u)
  have hj : Function.Injective (fit a b hγ (fun _ => false)) := by
    refine minimiser_injective (features a b) (differentiable_ridge γ) fun w u => ?_
    have h := isMinOn_iff.mp (fit_isMin a b hγ (fun _ => false) w) u (Set.mem_univ _)
    simpa [objective_eq, labelSum, labelVal] using h
  have eq (u : V → ℝ) : u ∘ p = u ↔ u i = u j := by
    constructor
    · intro h
      simpa [p] using congrFun h j
    · intro h
      funext k
      by_cases hi : k = i
      · simp [p, hi, h]
      by_cases hk : k = j
      · simp [p, hk, h]
      simp [p, Equiv.swap_apply_of_ne_of_ne hi hk]
  have hiff : x i = x j ↔ v i = v j := by
    rw [← eq, ← eq]
    have h : Function.Injective (WithLp.toLp 2 : (V → ℝ) → EuclideanSpace ℝ V) :=
      (MeasurableEquiv.toLp 2 (V → ℝ)).injective
    rw [← h.eq_iff, hu _ _ hm, hu _ _ hx, hj.eq_iff, h.eq_iff]
  have h : 0 ≤ (v i - v j) * (x j - x i) := by
    rw [← swap_cost a b γ, cost_perm a b hs, sub_nonneg]
    exact hx _
  constructor
  · intro hxi
    rcases lt_trichotomy (v i) (v j) with h' | h' | h'
    · exact h'
    · exact absurd (hiff.mpr h') hxi.ne'
    · exact absurd h (not_le.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr h') (sub_neg.mpr hxi)))
  · intro hvi
    rcases lt_trichotomy (x j) (x i) with h' | h' | h'
    · exact h'
    · exact absurd (hiff.mp h'.symm) hvi.ne
    · exact absurd h (not_le.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hvi) (sub_pos.mpr h')))

private theorem order_of_symmetric
    (hs : ∀ (x : V → ℝ) (p : Equiv.Perm V),
      publicPart (features a b) (ridge γ) (WithLp.toLp 2 (x ∘ p)) =
        publicPart (features a b) (ridge γ) (WithLp.toLp 2 x))
    (l : ℝ) (y : ι → Bool) :
    orderLaw a b hγ l y = (lapVec l).map
      (fun w => orderBits (scores a b y - w)) := by
  let e := MeasurableEquiv.toLp 2 (V → ℝ)
  have hy : Measurable (fun w : V → ℝ => fit a b hγ y (WithLp.toLp 2 w)) :=
    (measurable_ridge_min _ hγ (fit_isMin a b hγ) y).comp e.measurable
  have hc : Measurable (fun x : EuclideanSpace ℝ V => centre (WithLp.ofLp x)) :=
    measurable_centre.comp e.symm.measurable
  rw [orderLaw, centredLaw, ridgeLaw, Measure.map_map hc hy,
    Measure.map_map order_measurable (hc.comp hy)]
  congr 1
  funext w p
  let x := WithLp.ofLp (fit a b hγ y (WithLp.toLp 2 w))
  have hx (u : V → ℝ) : cost a b γ (w - scores a b y) x ≤ cost a b γ (w - scores a b y) u := by
    have h := isMinOn_iff.mp (fit_isMin a b hγ y (WithLp.toLp 2 w))
      (WithLp.toLp 2 u) (Set.mem_univ _)
    rw [objective_eq, objective_eq] at h
    exact h
  change orderBits (centre x) p = _
  have ho := order_from_cost a b hγ hs _ _ hx p.1 p.2
  simp only [orderBits, centre, sub_lt_sub_iff_right, ho, ← neg_sub w (scores a b y),
    Pi.neg_apply, neg_lt_neg_iff]

end Orders

section Backgrounds

universe u v
variable {X : Type u} {E : Type v} [Fintype X] [DecidableEq X]
variable (a b : E → X) (I : Finset E) {γ : ℝ} (hγ : 0 < γ)

/-- All schedules of distinct endpoints on the same vertices that contain the unit via
an embedding. Every other label stays fixed within each adjacent pair. The public
comparisons may repeat. If the unit has a comparison with equal endpoints, no such
schedule exists and the condition holds trivially. -/
def uniformRanking (l ε : ℝ) : Prop :=
  ∀ (J : Type (max u v)) [Fintype J] (A B : J → X) (f : ↥I ↪ J),
    (∀ j, A j ≠ B j) → (∀ e, A (f e) = a e ∧ B (f e) = b e) →
    DP (LabelAdj (Finset.univ.map f)) (Curve.pureDP ε) (orderLaw A B hγ l)

private theorem rank_upper {l ε : ℝ} (hl : 0 < l)
    (h : (balancedCut a b I : ℝ) / l ≤ ε) : uniformRanking a b I hγ l ε := by
  intro J inst A B f _ hf
  have hcut (S : Finset X) : cutSize A B (Finset.univ.map f) S = cutSize a b I S := by
    rw [cutSize, Finset.sum_map, cutSize, Finset.sum_subtype I (fun _ => Iff.rfl)]
    exact Finset.sum_congr rfl fun e _ => by rw [(hf e).1, (hf e).2]
  have he : balancedCut A B (Finset.univ.map f) = balancedCut a b I := by
    simp only [balancedCut, cutWeight, hcut]
  have hp := (centredLaw_pure_iff A B hγ (Finset.univ.map f) hl ε).mpr (he.symm ▸ h)
  exact hp.postprocess order_measurable

private abbrev Arc (X : Type*) := {p : X × X // p.1 ≠ p.2}

private theorem complete_symmetry (K : Type*) [Fintype K] (γ : ℝ)
    (x : X → ℝ) (p : Equiv.Perm X) :
    let A := fun i : K × Arc X => i.2.val.1
    let B := fun i : K × Arc X => i.2.val.2
    publicPart (features A B) (ridge γ) (WithLp.toLp 2 (x ∘ p)) =
      publicPart (features A B) (ridge γ) (WithLp.toLp 2 x) := by
  let q : Equiv.Perm (Arc X) := (p.prodCongr p).subtypeEquiv fun ij =>
    show ij.1 ≠ ij.2 ↔ p ij.1 ≠ p ij.2 from p.injective.ne_iff.symm
  dsimp only
  simp only [publicPart, features_inner, ridge, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · exact Equiv.sum_comp ((Equiv.refl K).prodCongr q)
      (fun i => Real.log (1 + Real.exp (x i.2.val.1 - x i.2.val.2)))
  · rw [show ∑ i, (WithLp.toLp 2 (x ∘ p) i) ^ 2 = ∑ i, (WithLp.toLp 2 x i) ^ 2 from
      Equiv.sum_comp p (fun i => x i ^ 2)]

private def votes (p : Arc X) (s flip : Bool) (q : Arc X) : Bool :=
  if q = p then if flip then s else !s
  else if q = (⟨p.val.swap, p.property.symm⟩ : Arc X) then s else false

private theorem votes_sum (p : Arc X) (s flip : Bool) :
    ∑ q : Arc X, labelVal (votes p s flip q) • edgeVec q.val.1 q.val.2 =
      if flip then 0 else -(labelSign s • edgeVec p.val.1 p.val.2) := by
  let r : Arc X := ⟨p.val.swap, p.property.symm⟩
  have hne : p ≠ r := fun h => p.property (congrArg (fun q : Arc X => q.val.1) h)
  rw [← Finset.sum_subset (Finset.subset_univ ({p,r} : Finset (Arc X))) (by
    intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [votes, hq.1, show q ≠ (⟨p.val.swap, p.property.symm⟩ : Arc X) from hq.2, labelVal]),
    Finset.sum_pair hne]
  have hrev : edgeVec r.val.1 r.val.2 = -edgeVec p.val.1 p.val.2 := by
    simp [r, edgeVec]
  have hv : votes p s flip r = s := by
    unfold votes
    simp only [hne.symm, ↓reduceIte]
    exact ite_eq_left rfl
  rw [hrev, hv]
  cases s <;> cases flip <;> simp [votes, labelVal, labelSign]

private theorem repeated_order {l ε : ℝ} (hp : uniformRanking a b I hγ l ε)
    (hne : ∀ e ∈ I, a e ≠ b e) (s : E → Bool) (m : ℕ) :
    let d := comparisonShift a b I (fun e => labelSign (s e))
    let M := fun k : ℕ => (lapVec l).map (fun w => orderBits (-(k • d) - w))
    Indist (Curve.pureDP ε) (M (m + 1)) (M m) := by
  classical
  let K := Fin (m+1) × ↥I
  let J := K × Arc X
  let A := fun j : J => j.2.val.1
  let B := fun j : J => j.2.val.2
  let p := fun e : ↥I => (⟨(a e, b e), hne e e.property⟩ : Arc X)
  let f : ↥I ↪ J := ⟨fun e => ((0,e), p e), fun _ _ h => congrArg (fun j : J => j.1.2) h⟩
  let y := fun (flip : Bool) (j : J) =>
    votes (p j.1.2) (s j.1.2) (flip && decide (j.1.1 = 0)) j.2
  have hadj : LabelAdj (Finset.univ.map f) (y false) (y true) := by
    rintro ⟨⟨k,e⟩,q⟩ h
    by_cases hk : k = 0
    · have hq : q ≠ p e := by
        intro he
        exact h (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, by rw [hk, he]; rfl⟩)
      simp [y, votes, hq]
    · simp [y, hk]
  let d := comparisonShift a b I (fun e => labelSign (s e))
  have hsum (flip : Bool) : scores A B (y flip) = -((if flip then m else m + 1) • d) := by
    simp only [scores, labelSum, WithLp.ofLp_sum, WithLp.ofLp_smul, features, A, B, y]
    change (∑ j : (Fin (m+1) × ↥I) × Arc X, labelVal
      (votes (p j.1.2) (s j.1.2) (flip && decide (j.1.1 = 0)) j.2) •
      edgeVec j.2.val.1 j.2.val.2) = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hd : ∑ e : ↥I, labelSign (s e) • edgeVec (a e) (b e) = d :=
      (Finset.sum_subtype I (fun _ => Iff.rfl)
        (fun e => labelSign (s e) • edgeVec (a e) (b e))).symm
    trans ∑ k : Fin (m + 1), ∑ e : ↥I, if (flip && decide (k = 0)) then (0 : X → ℝ)
      else -(labelSign (s e) • edgeVec (a e) (b e))
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
      exact votes_sum (p e) (s e) (flip && decide (k = 0))
    rw [Fin.sum_univ_succ, ← hd]
    cases flip <;> simp [Finset.sum_neg_distrib, add_smul, add_comm]
  have h := hp J A B f (fun j => j.2.property) (fun _ => ⟨rfl,rfl⟩) hadj
  have hs := complete_symmetry (X := X) K γ
  rw [order_of_symmetric A B hγ hs, order_of_symmetric A B hγ hs, hsum, hsum] at h
  exact h

end Backgrounds

section Tails

private theorem tail_budget {ε b : ℝ} {K : ℝ≥0∞} (hK : K ≠ ∞) (p : ℕ → ℝ≥0∞)
    (hp : 0 < p 0) (hf : p 0 ≠ ∞)
    (step : ∀ m, p m ≤ ENNReal.ofReal (Real.exp ε) * p (m+1))
    (bound : ∀ m : ℕ, ENNReal.ofReal (Real.exp (m * b)) * p m ≤ K) : b ≤ ε := by
  have growth (m : ℕ) : ENNReal.ofReal (Real.exp (m * (b - ε))) * p 0 ≤
      ENNReal.ofReal (Real.exp (m * b)) * p m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        mul_right_comm]
      refine (mul_le_mul_of_nonneg_right ih zero_le).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (step m) zero_le)
        zero_le).trans_eq ?_
      rw [← mul_assoc, mul_right_comm _ (p (m+1)), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
      ring_nf
  by_contra! h
  have hp' := ENNReal.toReal_pos hp.ne' hf
  obtain ⟨m, hm⟩ := exists_nat_gt (K.toReal / (p 0).toReal / (b - ε))
  rw [div_lt_iff₀ (sub_pos.mpr h), div_lt_iff₀ hp'] at hm
  have hu := ENNReal.toReal_mono hK ((growth m).trans (bound m))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m * (b - ε))) hp'.le]

variable [Fintype V] [DecidableEq V]

private def above (S T : Finset V) : Set (V × V → Bool) :=
  {r | ∀ i ∈ S, ∀ j ∈ T, r (i,j) = true}

private theorem above_dot {S T : Finset V} (he : S.card = T.card) (x : V → ℝ)
    (h : orderBits x ∈ above S T) : 0 ≤ ∑ i, sgn S T i * x i := by
  let e : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simpa using he)
  simp only [sgn, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_mem_eq, sub_nonneg]
  rw [Finset.sum_subtype S (fun _ => Iff.rfl), Finset.sum_subtype T (fun _ => Iff.rfl),
    ← e.sum_comp (fun j => x j.val)]
  refine Finset.sum_le_sum fun i _ => le_of_lt ?_
  simpa [orderBits] using h i i.property (e i) (e i).property

private theorem above_pos {l : ℝ} (hl : 0 < l) {S T : Finset V} (hd : Disjoint S T) :
    0 < lapVec l {w : V → ℝ | orderBits (-w) ∈ above S T} := by
  let U := {w : V → ℝ | orderBits (-w) ∈ above S T}
  have hopen : IsOpen U := by
    have hu : U = ⋂ i ∈ S, ⋂ j ∈ T, {w : V → ℝ | w i < w j} := by
      ext w
      simp [U, above, orderBits]
    rw [hu]
    exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_apply _) (continuous_apply _)
  have hne : U.Nonempty := by
    refine ⟨fun i => if i ∈ S then 0 else 1, fun i hi j hj => ?_⟩
    simp [orderBits, hi, Finset.disjoint_right.mp hd hj]
  have hac : volume ≪ lapVec (V := V) l := by
    apply withDensity_absolutelyContinuous'
    · apply Measurable.aemeasurable
      unfold lapDensity mass₁
      fun_prop
    · exact ae_of_all _ fun w => (ENNReal.ofReal_pos.mpr (by unfold lapDensity; positivity)).ne'
  exact pos_iff_ne_zero.mpr fun h => (hopen.measure_pos volume hne).ne' (hac h)

private theorem rank_tail {l ε : ℝ} (hl : 0 < l) {S T : Finset V}
    (hd : Disjoint S T) (he : S.card = T.card) (d : V → ℝ)
    (hp : ∀ m : ℕ, Indist (Curve.pureDP ε)
      ((lapVec l).map (fun w => orderBits (-((m+1) • d) - w)))
      ((lapVec l).map (fun w => orderBits (-(m • d) - w)))) :
    (∑ i, sgn S T i * d i) / l ≤ ε := by
  let A := fun m : ℕ => {w : V → ℝ | orderBits (-(m • d) - w) ∈ above S T}
  have hp0 : 0 < lapVec l (A 0) := by simpa [A] using above_pos hl hd
  have step (m : ℕ) : lapVec l (A m) ≤ ENNReal.ofReal (Real.exp ε) * lapVec l (A (m+1)) := by
    have ha : MeasurableSet (above S T) := (Set.toFinite _).measurableSet
    have hm (k : ℕ) : Measurable (fun w => orderBits (-(k • d) - w)) :=
      order_measurable.comp (measurable_const.sub measurable_id)
    have h := indist_pureDP_iff.mp (hp m) _ ha
    rw [Measure.map_apply (hm m) ha, Measure.map_apply (hm (m+1)) ha] at h
    exact h
  let s := sgn S T
  have hh (m : ℕ) (w : V → ℝ) (hw : w ∈ A m) :
      (m : ℝ) * ∑ i, s i * d i ≤ ∑ i, (-s) i * w i := by
    have h := above_dot he (-(m • d) - w) hw
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at h
    simp only [nsmul_eq_mul, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h
    simp only [s, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    simp_rw [mul_left_comm (m : ℝ)]
    linarith
  rw [div_eq_inv_mul, ← one_div]
  have htend : Tendsto (fun t : ℝ => t) (𝓝[<] (1 / l)) (𝓝 (1 / l)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (htend.mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (one_div_pos.mpr hl))] with t ht ht0
  have hprob := lapVec_probability (V := V) hl
  have hk := tilt_finite hl ht0.le ht (-s) (fun i => by
    rw [Pi.neg_apply, abs_neg]; exact sgn_abs_bound _ _ i)
  refine tail_budget hk (fun m => lapVec l (A m)) hp0 (measure_ne_top _ _) step fun m => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) zero_le)
    (mul_meas_ge_le_lintegral (measurable_tilt (-s) t) _)
  intro w hw
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh m w hw) ht0.le

end Tails

section Ranking

variable [Fintype V] [DecidableEq V] (a b : ι → V) (I : Finset ι)
variable {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l)

include hl in
/-- The least uniform budget for the strict order, with distinct endpoints on the
unit and all finite public backgrounds of distinct endpoints, allowing repeats. -/
theorem uniformRanking_iff (hne : ∀ e ∈ I, a e ≠ b e) (ε : ℝ) :
    uniformRanking a b I hγ l ε ↔ (balancedCut a b I : ℝ) / l ≤ ε := by
  refine ⟨fun hp => ?_, rank_upper a b I hγ hl⟩
  obtain ⟨S, T, hd, he, hm⟩ := exists_balancedCut a b I
  let s := fun e => decide (sgn S T (b e) ≤ sgn S T (a e))
  have h := rank_tail hl hd he (comparisonShift a b I (fun e => labelSign (s e)))
    (repeated_order a b I hγ hp hne s)
  rw [weighted_incidence] at h
  rw [← hm, cutWeight_eq_sum a b I S T hd]
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ?_) hl.le) h
  by_cases hu : sgn S T (b e) ≤ sgn S T (a e)
  · simp [s, hu, labelSign, abs_of_nonneg (sub_nonneg.mpr hu)]
  · simp [s, hu, labelSign, abs_of_neg (sub_neg.mpr (lt_of_not_ge hu))]

end Ranking

section Supremum

private theorem ratio_iff {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0)
    (hf : p ≠ ∞) (hg : q ≠ ∞) (ε : ℝ) :
    Real.log (q.toReal / p.toReal) ≤ ε ↔ q ≤ ENNReal.ofReal (Real.exp ε) * p := by
  have hp' := ENNReal.toReal_pos hp hf
  rw [Real.log_le_iff_le_exp (div_pos (ENNReal.toReal_pos hq hg) hp'), div_le_iff₀ hp',
    ← ENNReal.toReal_le_toReal hg (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

variable [Fintype V] [DecidableEq V] [Fintype ι] (a b : ι → V) (I : Finset ι)
variable {γ l : ℝ} (hγ : 0 < γ)

/-- Log ratios of positive probabilities of the same ranking event on adjacent labels. -/
def orderLosses (l : ℝ) : Set ℝ :=
  {r | ∃ y z, LabelAdj I y z ∧ ∃ U, MeasurableSet U ∧
    orderLaw a b hγ l y U ≠ 0 ∧ orderLaw a b hγ l z U ≠ 0 ∧
    Real.log ((orderLaw a b hγ l z U).toReal / (orderLaw a b hγ l y U).toReal) = r}

private theorem orderLosses_bounds (hl : 0 < l) (ε : ℝ) :
    ε ∈ upperBounds (orderLosses a b I hγ l) ↔
      DP (LabelAdj I) (Curve.pureDP ε) (orderLaw a b hγ l) := by
  have hp := lapVec_probability (V := V) hl
  have hf (y : ι → Bool) (U : Set (V × V → Bool)) : orderLaw a b hγ l y U ≠ ∞ := by
    unfold orderLaw centredLaw ridgeLaw
    exact measure_ne_top _ _
  constructor
  · intro h y z hyz
    refine indist_pureDP_iff.mpr fun U hU => ?_
    by_cases hq : orderLaw a b hγ l z U = 0
    · rw [hq]; exact zero_le
    have hn : orderLaw a b hγ l y U ≠ 0 := by
      intro hz
      have hd := ((centredLaw_pure_iff a b hγ I hl _).mpr le_rfl).postprocess order_measurable
      have hx := indist_pureDP_iff.mp (hd hyz) U hU
      change orderLaw a b hγ l z U ≤ _ * orderLaw a b hγ l y U at hx
      rw [hz, mul_zero] at hx
      exact hq (nonpos_iff_eq_zero.mp hx)
    exact (ratio_iff hn hq (hf _ _) (hf _ _) ε).mp
      (h ⟨y,z,hyz,U,hU,hn,hq,rfl⟩)
  · rintro h _ ⟨y,z,hyz,U,hU,hn,hq,rfl⟩
    exact (ratio_iff hn hq (hf _ _) (hf _ _) ε).mpr (indist_pureDP_iff.mp (h hyz) U hU)

end Supremum

section UniformLoss

universe u v
variable {X : Type u} {E : Type v} [Fintype X] [DecidableEq X]
variable (a b : E → X) (I : Finset E) {γ l : ℝ} (hγ : 0 < γ)

/-- All log ratios as the finite schedule and fixed public labels vary. -/
def backgroundLosses (l : ℝ) : Set ℝ :=
  {r | ∃ (J : Type (max u v)) (_ : Fintype J) (A B : J → X) (f : ↥I ↪ J),
    (∀ j, A j ≠ B j) ∧ (∀ e, A (f e) = a e ∧ B (f e) = b e) ∧
    r ∈ orderLosses A B (Finset.univ.map f) hγ l}

/-- The supremum over finite public backgrounds with repeated pairs, and an
approaching sequence of log ratios, for positive scale and penalty and distinct
endpoints on the unit. -/
theorem ranking_isLUB (hl : 0 < l) (hne : ∀ e ∈ I, a e ≠ b e) :
    IsLUB (backgroundLosses a b I hγ l) ((balancedCut a b I : ℝ) / l) ∧
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ backgroundLosses a b I hγ l) ∧
      Tendsto u atTop (𝓝 ((balancedCut a b I : ℝ) / l)) := by
  have h : IsLUB (backgroundLosses a b I hγ l) ((balancedCut a b I : ℝ) / l) := by
    rw [isLUB_iff_le_iff]
    intro ε
    rw [← uniformRanking_iff a b I hγ hl hne]
    constructor
    · rintro hp _ ⟨J, inst, A, B, f, hn, he, hr⟩
      exact (orderLosses_bounds A B _ hγ hl ε).mpr (hp J A B f hn he) hr
    · intro hb J inst A B f hn he
      exact (orderLosses_bounds A B _ hγ hl ε).mp fun _ hr =>
        hb ⟨J, inst, A, B, f, hn, he, hr⟩
  obtain ⟨r, hr, _⟩ := (lt_isLUB_iff h).mp (sub_one_lt _)
  obtain ⟨u, _, _, hu, hm⟩ := h.exists_seq_monotone_tendsto ⟨r, hr⟩
  exact ⟨h, u, hm, hu⟩

end UniformLoss

section Strict

variable [Fintype V]

private theorem opposite_shifts (x d : V → ℝ) {n : ℝ} (hn : mass₁ x + mass₁ d < n) :
    let u := x + fun _ => n
    let v := x + fun _ => -n
    mass₁ (u - d) - mass₁ u + (mass₁ (v - d) - mass₁ v) = 0 := by
  dsimp only
  simp only [mass₁, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  have bound (z : V → ℝ) : |z i| ≤ mass₁ z :=
    Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h := (add_le_add (bound x) (bound d)).trans_lt hn
  have h₁ := le_abs_self (x i)
  have h₂ := neg_le_abs (x i)
  have h₃ := le_abs_self (d i)
  have h₄ := neg_le_abs (d i)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [abs_of_nonneg (show 0 ≤ x i + n - d i by linarith),
    abs_of_nonneg (show 0 ≤ x i + n by linarith),
    abs_of_nonpos (show x i + -n - d i ≤ 0 by linarith),
    abs_of_nonpos (show x i + -n ≤ 0 by linarith)]
  ring

private theorem invariant_null (d : V → ℝ) {B : ℝ} (hb : 0 < B)
    (A : Set (V → ℝ)) (ha : ∀ x ∈ A, ∀ c : ℝ, x + (fun _ => c) ∈ A)
    (he : ∀ᵐ x ∂volume, x ∈ A → B ≤ mass₁ (x - d) - mass₁ x) : volume A = 0 := by
  have h (c : ℝ) : ∀ᵐ x ∂volume, x ∈ A →
      B ≤ mass₁ (x + (fun _ => c) - d) - mass₁ (x + (fun _ => c)) := by
    filter_upwards [(measurePreserving_add_right volume (fun _ : V => c)).quasiMeasurePreserving.ae he]
      with x hx using fun hx' => hx (ha x hx' c)
  rw [← compl_mem_ae_iff]
  change ∀ᵐ x ∂volume, x ∉ A
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h n), ae_all_iff.mpr (fun n : ℕ => h (-n))]
    with x h₁ h₂
  intro hx
  obtain ⟨n, hn⟩ := exists_nat_gt (mass₁ x + mass₁ d)
  have hh := opposite_shifts x d hn
  dsimp only at hh
  linarith [h₁ n hx, h₂ n hx]

private theorem strict_event {l B : ℝ} (hl : 0 < l) (hb : 0 < B) (d : V → ℝ)
    (hd : mass₁ d ≤ B) (A : Set (V → ℝ)) (hm : MeasurableSet A)
    (ha : ∀ x ∈ A, ∀ c : ℝ, x + (fun _ => c) ∈ A) (hp : lapVec l A ≠ 0) :
    lapVec l A < ENNReal.ofReal (Real.exp (B/l)) * ((lapVec l).map (fun x => x + d)) A := by
  let f := fun x : V → ℝ => ENNReal.ofReal (lapDensity l x)
  let g := fun x : V → ℝ => ENNReal.ofReal (Real.exp (B/l)) * f (x - d)
  have hf : Measurable f := by unfold f lapDensity mass₁; fun_prop
  have hg : Measurable g := measurable_const.mul (hf.comp (measurable_sub_const _))
  have hlap (x : V → ℝ) : 0 < lapDensity l x := by unfold lapDensity; positivity
  have hle (x : V → ℝ) : f x ≤ g x := by
    have hmass : mass₁ (x - d) - mass₁ x ≤ B := by
      refine le_trans ?_ hd
      rw [mass₁, mass₁, mass₁, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add.mpr
        (by simpa [add_comm] using abs_sub (x i) (d i))
    unfold g f
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [lapDensity, lapDensity, ← mul_div_assoc, ← Real.exp_add,
      div_le_div_iff_of_pos_right (by positivity), Real.exp_le_exp, ← add_div,
      div_le_div_iff_of_pos_right hl]
    linarith
  have he : (∫⁻ x in A, g x) =
      ENNReal.ofReal (Real.exp (B/l)) * ((lapVec l).map (fun x => x + d)) A := by
    unfold g
    have hfd : Measurable (fun x => f (x - d)) := hf.comp (measurable_sub_const d)
    rw [lintegral_const_mul _ hfd,
      Measure.map_apply (measurable_add_const d) hm, lapVec,
      withDensity_apply _ (measurable_add_const d hm),
      ← lintegral_indicator hm, ← lintegral_indicator (measurable_add_const d hm)]
    congr 1
    conv_lhs => rw [← lintegral_add_right_eq_self _ d]
    congr 1
    funext x
    simp only [Set.indicator, Set.mem_preimage, add_sub_cancel_right]
    rfl
  have hprob := lapVec_probability (V := V) hl
  have hfin : (∫⁻ x in A, f x) ≠ ∞ := by
    have h := measure_ne_top (lapVec l) A
    rwa [lapVec, withDensity_apply _ hm] at h
  by_contra! h
  rw [← he, lapVec, withDensity_apply _ hm] at h
  have heq := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) hfin hg.aemeasurable h
  refine hp (withDensity_absolutelyContinuous _ _ (invariant_null d hb A ha ?_))
  refine (ae_restrict_iff' hm).mp ?_
  filter_upwards [heq] with x hx
  have hx' : g x ≤ f x := hx.ge
  unfold g f at hx'
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (hlap x).le,
    lapDensity, lapDensity, ← mul_div_assoc, ← Real.exp_add,
    div_le_div_iff_of_pos_right (by positivity), Real.exp_le_exp, ← add_div,
    div_le_div_iff_of_pos_right hl] at hx'
  linarith

variable [DecidableEq V] [Fintype ι] (a b : ι → V) (I : Finset ι)
variable {γ l : ℝ} (hγ : 0 < γ)

private theorem order_factor (l : ℝ) :
    ∃ g : (V → ℝ) → V × V → Bool, Measurable g ∧
      ∀ y, orderLaw a b hγ l y = (lapVec l).map
        (fun w => g (centre (w - scores a b y))) := by
  let e := MeasurableEquiv.toLp 2 (V → ℝ)
  let g := orderBits ∘ e.symm ∘ fit a b hγ (fun _ => false) ∘ e
  have hm (y : ι → Bool) : Measurable (fun w : V → ℝ => fit a b hγ y (WithLp.toLp 2 w)) :=
    (measurable_ridge_min _ hγ (fit_isMin a b hγ) y).comp e.measurable
  refine ⟨g, order_measurable.comp (e.symm.measurable.comp (hm _)), fun y => ?_⟩
  have hc : Measurable (fun x : EuclideanSpace ℝ V => centre (WithLp.ofLp x)) :=
    measurable_centre.comp e.symm.measurable
  rw [orderLaw, centredLaw, ridgeLaw, Measure.map_map hc (hm _),
    Measure.map_map order_measurable (hc.comp (hm _))]
  congr 1
  funext w
  exact congrArg (fun x => orderBits (WithLp.ofLp x)) (fit_centred a b hγ y w)

private theorem order_loss_lt (hl : 0 < l) (hb : 0 < balancedCut a b I)
    {r : ℝ} (hr : r ∈ orderLosses a b I hγ l) :
    r < (balancedCut a b I : ℝ) / l := by
  obtain ⟨y,z,hyz,U,hU,hn,hq,rfl⟩ := hr
  obtain ⟨g,hg,ho⟩ := order_factor a b hγ l
  let F := fun y (x : V → ℝ) => g (centre (x - scores a b y))
  have hf (y : ι → Bool) : Measurable (F y) :=
    hg.comp (measurable_centre.comp (measurable_sub_const _))
  let A := F z ⁻¹' U
  have ha (x : V → ℝ) (hx : x ∈ A) (c : ℝ) : x + (fun _ => c) ∈ A := by
    have he : x + (fun _ => c) - scores a b z = fun i => (x - scores a b z) i - -c := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    change g (centre (x + (fun _ => c) - scores a b z)) ∈ U
    rw [he, centre_sub_const]
    exact hx
  let d := scores a b z - scores a b y
  obtain ⟨c,S,T,hd,he,_,hm⟩ := median_signs d
  let u := fun i => d i - c
  have hu : mass₁ u ≤ (balancedCut a b I : ℝ) :=
    hm.trans_le ((weighted_upper a b I (y := z) (z := y)
      (fun i hi => (hyz i hi).symm) hd).trans
      (Nat.cast_le.mpr (cutWeight_le_balancedCut a b I hd he)))
  have hmap (w : ι → Bool) : orderLaw a b hγ l w = (lapVec l).map (F w) := ho w
  have hq' : orderLaw a b hγ l z U = lapVec l A := by
    rw [ho]
    exact Measure.map_apply (hf z) hU
  have hn' : orderLaw a b hγ l y U = ((lapVec l).map (fun x => x + u)) A := by
    rw [hmap, Measure.map_apply (hf y) hU, Measure.map_apply (measurable_add_const _) (hf z hU)]
    congr 1
    ext x
    have he' : x + u - scores a b z = fun i => (x - scores a b y) i - c := by
      funext i; simp only [u, d, Pi.sub_apply, Pi.add_apply]; ring
    change g (centre (x - scores a b y)) ∈ U ↔ g (centre (x + u - scores a b z)) ∈ U
    rw [he', centre_sub_const]
  rw [hq'] at hq ⊢
  rw [hn'] at hn ⊢
  have hp := lapVec_probability (V := V) hl
  have hf' := measure_ne_top ((lapVec l).map (fun x => x + u)) A
  have hqf := measure_ne_top (lapVec l) A
  have hlt := strict_event hl (by exact_mod_cast hb) u hu A (hf z hU) ha hq
  rw [Real.log_lt_iff_lt_exp
    (div_pos (ENNReal.toReal_pos hq hqf) (ENNReal.toReal_pos hn hf')),
    div_lt_iff₀ (ENNReal.toReal_pos hn hf')]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    (ENNReal.toReal_lt_toReal hqf (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf')).mpr hlt

/-- For each finite schedule with positive balanced cut, the ranking admits a
strictly smaller budget than the centred scores. -/
theorem orderLaw_strict (hl : 0 < l) (hb : 0 < balancedCut a b I) :
    ∃ ε < (balancedCut a b I : ℝ) / l, DP (LabelAdj I) (Curve.pureDP ε) (orderLaw a b hγ l) := by
  classical
  let L := orderLosses a b I hγ l
  have hf : L.Finite := by
    let f := fun p : (ι → Bool) × (ι → Bool) × Set (V × V → Bool) =>
      Real.log ((orderLaw a b hγ l p.2.1 p.2.2).toReal / (orderLaw a b hγ l p.1 p.2.2).toReal)
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨y,z,_,U,_,_,_,rfl⟩
    exact ⟨(y,z,U),rfl⟩
  by_cases hn : L.Nonempty
  · obtain ⟨r,hr,hu⟩ := hf.isCompact.exists_isGreatest hn
    exact ⟨r, order_loss_lt a b I hγ hl hb hr, (orderLosses_bounds a b I hγ hl r).mp hu⟩
  · refine ⟨0, by positivity, (orderLosses_bounds a b I hγ hl 0).mp ?_⟩
    exact fun _ h => (hn ⟨_,h⟩).elim

end Strict

end DPLean.CentredScores
