import DPLean.OneDirection.Kahane
import DPLean.OneDirection.ImpliedGDP
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The forward privacy profile and the second moment of a mixture estimator

## Interpretation (not in Lean)

| Choice | Setting |
| :--- | :--- |
| Adjacency | Removal of one record, conditional on a reduction to the pair below |
| Observer | The whole noisy vector, with the shift index hidden |
| Sampling | A finite index with positive probabilities πᵢ that sum to 1 |
| Pair constructed | Q = N(0,I) and P = ∑ᵢ πᵢ N(vᵢ,I), in units of the noise |
| Estimator constructed | Draw from R = ∑ᵢ πᵢ N(a vᵢ,I) and evaluate Y = (L − A)₊ / D |

Here L = dP/dQ, D = dR/dQ and A = exp ε. A reduction from a training protocol to this
pair is a separate hypothesis. No numbers of records, tokens or training steps enter the bounds.

## Bounds

For a finite family of positive xᵢ and positive weights of sum 1, write
L = ∑ᵢ πᵢ xᵢ, S = ∑ᵢ πᵢ xᵢᵃ, W = L² − ∑ᵢ (πᵢ xᵢ)² and g = max (L − A) 0.
Take A > 0. Write β = (a − 1)^(a − 1) / (a^a A^(a − 1)),
c = p^(a − 1) h^(−max(a − 1, a/2)) and d(t,m) = 27m / (256 A³ (1 − t)²).

* `excess_le_power` gives g ≤ β S for a > 1. With πᵢ ≤ p and 0 < h < 1,
  `excess_sq_le_split` gives g² ≤ β S (c g + d(h,W²)).
* `excess_le_components` gives g ≤ ∑ᵢ max (πᵢ xᵢ/r − A) 0 + d(r,W²) for 0 < r < 1.

For any measure Q, let the xᵢ be positive measurable functions and suppose L and W² are
integrable. Write δ = ∫ g dQ and M = ∫ W² dQ. Keep the same weights and A.

* `profile_le_components` bounds δ by U = ∑ᵢ ∫ max (πᵢ xᵢ/r − A) 0 dQ + d(r,M)
  for every 0 < r < 1.
* `secondMoment_le` takes a > 1, πᵢ ≤ p, 0 < h < 1, real k and measurable D > 0
  with D ≥ exp(−k) S everywhere. Then g²/D is integrable and its integral is at most
  min(Bδ, V), where B = exp(k) β and V = B (cδ + d(h,M)).

Let E be any finite dimensional real inner product space with its Borel sets, Q = `stdGaussian E`
and xᵢ(z) = exp(⟪vᵢ,z⟫ − ‖vᵢ‖²/2) for arbitrary shifts vᵢ.

* `crossMass_eq_pairs` and `gaussian_crossMoment` allow arbitrary real coefficients.
  W sums the products πᵢ xᵢ πⱼ xⱼ over ordered pairs i ≠ j. Its square is integrable.
  M is `gramCrossMoment`, the sum over i ≠ j and k ≠ l of πᵢ πⱼ πₖ πₗ times the exponential
  of the sum of the six inner products between positions in (i,j,k,l).
* With positive weights of sum 1, `hockeyStick_weightedShifts` identifies the forward
  divergence with δ at A = exp ε for every real ε. For 0 < r < 1,
  `hockeyStick_weightedShifts_le` bounds it by U with the Gram sum for M.
* With these weights, πᵢ ≤ p, ‖vᵢ‖² ≤ K, A > 0, a > 1 and 0 < h < 1,
  `forwardSample_sq_le` proves integrability of Y² under R and E_R Y² ≤ min(Bδ, V)
  with k = K a (a − 1)/2 and the same Gram sum.

## Proof

Put uᵢ = πᵢ xᵢ/L and H = ∑ᵢ uᵢ². For H ≥ h, a power mean with weights uᵢ when a ≥ 2,
or subadditivity of the power a/2 when a ≤ 2, gives Lᵃ ≤ c S. For H ≥ r, some uᵢ ≥ r.
Below either threshold t, W ≥ (1 − t)L² and g ≤ 27 L⁴/(256 A³).
For the Gaussian formula the square expands as a `mixLR` with the sums of four shifts.

## Sources and scope (not in Lean)

* Tractable Importance Sampling for Monte Carlo Privacy Accounting, arXiv 2611.17596v1,
  has the same forward proposal and estimator (Section 4), with vᵢ = cᵢ/σ and uniform weights.
  Lemma 1 bounds Y by B. The end of Section 7.2 states E_R Y² ≤ Bδ, and the sample count
  of the paper already has that rate. V is a bound of the kind requested there,
  a partial answer for the forward proposal. The support bound of Lemma 1 stays valid.
* A Randomized Approach to Tight Privacy Accounting, arXiv 2304.07927, Theorem 13,
  gives the count rule from a second moment. Theorem 23 gives a second moment bound for
  a different importance sampler under Poisson subsampling.
* Sampling-Free Privacy Accounting for Matrix Mechanisms under Random Allocation,
  arXiv 2601.21636, gives sampling-free accounting for the same mechanism. The Gram sum
  is a known type of moment expansion (v3, Lemma 3.2, and v4, Lemma 4.2).
* For random allocation with independent noise, arXiv 2502.08202 and arXiv 2602.17284 give
  accounting methods without sampling.
* In searches of arXiv, Zenodo and the open web on 30 December 2026 we did not
  find V or U as stated. U follows easily by separating a large component from the pair sum.
  The reverse direction, the count guarantee and numerical certificates are outside this file.

## Numerical comparison (not in Lean)

At ε = 10 the four-band rows use the geometric columns and the printed noise multipliers
of Table 1. The 256-band rows use the setting of Section 7.2 with an approximate column.
In each row a minimises B, and h and r are optimised numerically for V and U.
The inputs δ and E_R Y² are simulation estimates for the truncated columns. In the 256-band
rows the relative standard error is about 24 and 12 percent for δ and is larger for E_R Y².
The bounds use the circular extension for M, and U uses the norm 1/σ for each mode.
The 256-band row at σ = 0.40 uses d(0,M) = 8.3e−9.
The count ratio compares the KL count with the second moment rule at threshold δ,
with factor 2 and the same failure probability. Values below 1 indicate a loss.

| Bands | Modes | σ | δ | Bδ | V | E_R Y² | Bδ/V | Count ratio | U/δ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 4 | 10 | 0.44 | 2.6e−6 | 2.37e−9 | 3.28e−10 | 5.2e−11 | 7.22 | 7.66 | 2.56 |
| 4 | 10 | 0.57 | 7.4e−11 | 7.37e−17 | 2.88e−17 | 7.8e−20 | 2.56 | 3.62 | 7.47 |
| 4 | 100 | 0.40 | 7.3e−7 | 3.77e−9 | 8.16e−11 | 1.2e−11 | 46.2 | 50.6 | 1.71 |
| 4 | 100 | 0.49 | 9.7e−11 | 7.91e−15 | 1.28e−16 | 6.3e−19 | 62 | 87.8 | 2.39 |
| 4 | 1000 | 0.35 | 1.3e−6 | 4.51e−8 | 8.06e−10 | 1.3e−10 | 55.9 | 61.9 | 1.71 |
| 4 | 1000 | 0.42 | 4.71e−10 | 1.05e−12 | 1.72e−15 | 7e−17 | 606 | 769 | 1.43 |
| 256 | 7000 | 0.40 | 1.5e−9 | 7.75e−12 | 4.33e−11 | 2.5e−15 | 0.179 | 0.815 | 13.2 |
| 256 | 7000 | 0.35 | 4.1e−7 | 1.4e−8 | 2.3e−6 | 4.9e−11 | 0.006 | 0.815 | 240 |

Numerical, not in Lean. For 10, 100 and 1000 modes at σ = 0.32, 0.27 and 0.25 respectively,
there is also no gain. V can exceed Bδ when modes overlap strongly, as in the realistic
experiment with 256 bands, 7000 modes and σ = 0.40. There is no gain there.
For few bands and small δ the gain can be large. In the rows with count ratio at least 50,
U is about 1.4 to 2.4 times the estimated δ. The sampling-free bound is more useful there.
The practical importance of these bounds is medium.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace DPLean.MixtureSecondMoment

variable {ι : Type*} [Fintype ι]

/-- The weighted sum L. -/
def mixValue (π x : ι → ℝ) : ℝ := ∑ i, π i * x i

/-- The weighted sum S of real powers. -/
def mixPower (π x : ι → ℝ) (a : ℝ) : ℝ := ∑ i, π i * x i ^ a

/-- The pair sum W, written as a square minus the diagonal. -/
def crossMass (π x : ι → ℝ) : ℝ := mixValue π x ^ 2 - ∑ i, (π i * x i) ^ 2

/-- The excess g of L over A. -/
def mixExcess (π x : ι → ℝ) (A : ℝ) : ℝ := max (mixValue π x - A) 0

/-- The coefficient β, with real powers. -/
def powerCoeff (A a : ℝ) : ℝ := (a - 1) ^ (a - 1) / (a ^ a * A ^ (a - 1))

/-- The coefficient c, with real powers. -/
def splitCoeff (p a h : ℝ) : ℝ := p ^ (a - 1) * h ^ (-max (a - 1) (a / 2))

/-- The cost d(h,M) of the pair sum. -/
def crossCost (A h M : ℝ) : ℝ := 27 * M / (256 * A ^ 3 * (1 - h) ^ 2)

variable {π x : ι → ℝ} {A a p h r : ℝ}

private lemma powerCoeff_pos (hA : 0 < A) (ha : 1 < a) : 0 < powerCoeff A a := by
  have : 0 < a - 1 := sub_pos.mpr ha
  have : 0 < a := by linarith
  unfold powerCoeff
  positivity

private lemma scalar_excess_le {y : ℝ} (hy : 0 < y) (hA : 0 < A) (ha : 1 < a) :
    max (y - A) 0 ≤ powerCoeff A a * y ^ a := by
  have hb : 0 < a - 1 := sub_pos.mpr ha
  have ha0 : 0 < a := by linarith
  refine max_le ?_ (mul_nonneg (powerCoeff_pos hA ha).le (by positivity))
  let t := y * (a - 1) / (a * A)
  have ht : 0 < t := by unfold t; positivity
  have hB := one_add_mul_self_le_rpow_one_add (s := t - 1) (by linarith) ha.le
  rw [add_sub_cancel] at hB
  calc y - A = A / (a - 1) * (1 + a * (t - 1)) := by
          unfold t
          field_simp
          ring
    _ ≤ A / (a - 1) * t ^ a := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      rw [powerCoeff, Real.rpow_sub_one hb.ne', Real.rpow_sub_one hA.ne']
      unfold t
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hy.le hb.le, Real.mul_rpow ha0.le hA.le]
      field_simp

private lemma scalar_four_le {y : ℝ} (hy : 0 < y) (hA : 0 < A) :
    max (y - A) 0 ≤ 27 * y ^ 4 / (256 * A ^ 3) := by
  have h4 := scalar_excess_le hy hA (a := 4) (by norm_num)
  simp only [powerCoeff, show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat] at h4
  exact h4.trans_eq (by ring)

private lemma weight_support (hs : ∑ i, π i = 1) : (univ : Finset ι).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hs
  exact zero_ne_one hs

private lemma mixValue_pos (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hx : ∀ i, 0 < x i) : 0 < mixValue π x :=
  sum_pos (fun i _ => mul_pos (hw i) (hx i)) (weight_support hs)

/-- The range estimate before division by the proposal density. -/
theorem excess_le_power (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hx : ∀ i, 0 < x i) (hA : 0 < A) (ha : 1 < a) :
    mixExcess π x A ≤ powerCoeff A a * mixPower π x a :=
  (scalar_excess_le (mixValue_pos hw hs hx) hA ha).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_arith_mean_le_arith_mean_rpow univ π x
      (fun i _ => (hw i).le) hs (fun i _ => (hx i).le) ha.le) (powerCoeff_pos hA ha).le)

omit [Fintype ι] in
private lemma posterior_small_power {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (ha : 1 < a) (ha2 : a ≤ 2) (s : Finset ι) :
    (∑ i ∈ s, u i ^ 2) ^ (a / 2) ≤ ∑ i ∈ s, u i ^ a := by
  classical
  have ha0 : 0 < a / 2 := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow ha0.ne']
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine (Real.rpow_add_le_add_rpow (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      ha0.le (by linarith)).trans (add_le_add ?_ ih)
    rw [← Real.rpow_two, ← Real.rpow_mul (hu i).le, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma posterior_power {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hsu : ∑ i, u i = 1)
    (ha : 1 < a) (hh : 0 < h) (hH : h ≤ ∑ i, u i ^ 2) :
    h ^ max (a - 1) (a / 2) ≤ ∑ i, u i ^ a := by
  rcases le_total a 2 with h2 | h2
  · rw [max_eq_right (by linarith : a - 1 ≤ a / 2)]
    exact (Real.rpow_le_rpow hh.le hH (by linarith : 0 ≤ a / 2)).trans
      (posterior_small_power hu ha h2 univ)
  rw [max_eq_left (by linarith : a / 2 ≤ a - 1)]
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow univ u u
    (fun i _ => (hu i).le) hsu (fun i _ => (hu i).le) (by linarith : 1 ≤ a - 1)
  simp only [← sq] at hJ
  refine (Real.rpow_le_rpow hh.le hH (sub_nonneg.mpr ha.le)).trans (hJ.trans_eq ?_)
  exact sum_congr rfl fun i _ => by rw [Real.rpow_sub_one (hu i).ne', mul_div_cancel₀ _ (hu i).ne']

private def share (π x : ι → ℝ) (i : ι) : ℝ := π i * x i / mixValue π x

private lemma share_sum (hL : 0 < mixValue π x) : ∑ i, share π x i = 1 := by
  unfold share
  rw [← sum_div]
  exact div_self hL.ne'

private lemma concentrated_le (hw : ∀ i, 0 < π i) (hp : ∀ i, π i ≤ p)
    (hx : ∀ i, 0 < x i) (hL : 0 < mixValue π x) (ha : 1 < a)
    (hh : 0 < h) (hH : h ≤ ∑ i, share π x i ^ 2) :
    mixValue π x ^ a ≤ splitCoeff p a h * mixPower π x a := by
  have hu : ∀ i, 0 < share π x i := fun i => div_pos (mul_pos (hw i) (hx i)) hL
  rw [splitCoeff, Real.rpow_neg hh.le, mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hh _)]
  refine (mul_le_mul_of_nonneg_left (posterior_power hu (share_sum hL) ha hh hH)
    (Real.rpow_pos_of_pos hL a).le).trans ?_
  rw [mixPower, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc mixValue π x ^ a * share π x i ^ a
      = (π i * x i) ^ a := by
          rw [← Real.mul_rpow hL.le (hu i).le, share, mul_div_cancel₀ _ hL.ne']
    _ = π i ^ (a - 1) * (π i * x i ^ a) := by
          rw [Real.mul_rpow (hw i).le (hx i).le, ← mul_assoc, Real.rpow_sub_one (hw i).ne',
            div_mul_cancel₀ _ (hw i).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hw i).le (hp i) (sub_nonneg.mpr ha.le))
          (mul_nonneg (hw i).le (Real.rpow_pos_of_pos (hx i) a).le)

private lemma diffuse_le (hL : 0 < mixValue π x) (hA : 0 < A) (hh : h < 1)
    (hH : ∑ i, share π x i ^ 2 ≤ h) :
    mixExcess π x A ≤ crossCost A h (crossMass π x ^ 2) := by
  have h1 : 0 < 1 - h := sub_pos.mpr hh
  simp only [share, div_pow, ← sum_div] at hH
  rw [div_le_iff₀ (by positivity)] at hH
  have hW : (1 - h) * mixValue π x ^ 2 ≤ crossMass π x := by
    unfold crossMass
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hW 2
  refine (scalar_four_le hL hA).trans ?_
  rw [crossCost, ← div_div _ (256 * A ^ 3) ((1 - h) ^ 2), le_div_iff₀ (by positivity),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ = 27 * ((1 - h) * mixValue π x ^ 2) ^ 2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num)

private lemma crossCost_nonneg (hA : 0 < A) (h y : ℝ) : 0 ≤ crossCost A h (y ^ 2) := by
  unfold crossCost
  positivity

/-- The squared excess, split according to the sum of squared posterior weights. -/
theorem excess_sq_le_split (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hp : ∀ i, π i ≤ p) (hx : ∀ i, 0 < x i) (hA : 0 < A) (ha : 1 < a)
    (hh : 0 < h) (hh1 : h < 1) :
    mixExcess π x A ^ 2 ≤ powerCoeff A a * mixPower π x a *
      (splitCoeff p a h * mixExcess π x A + crossCost A h (crossMass π x ^ 2)) := by
  have hL := mixValue_pos hw hs hx
  have hg : 0 ≤ mixExcess π x A := le_max_right _ _
  have hbase := excess_le_power hw hs hx hA ha
  have hbs := hg.trans hbase
  rw [sq]
  rcases le_total h (∑ i, share π x i ^ 2) with hH | hH
  · have hstrong := (scalar_excess_le hL hA ha).trans (mul_le_mul_of_nonneg_left
      (concentrated_le hw hp hx hL ha hh hH) (powerCoeff_pos hA ha).le)
    refine (mul_le_mul_of_nonneg_right hstrong hg).trans ?_
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (mul_nonneg hbs (crossCost_nonneg hA _ _))
  · obtain ⟨i, _⟩ := weight_support hs
    have hp0 := (hw i).trans_le (hp i)
    have hc : 0 ≤ splitCoeff p a h := by unfold splitCoeff; positivity
    exact mul_le_mul hbase ((diffuse_le hL hA hh1 hH).trans
      (le_add_of_nonneg_left (mul_nonneg hc hg))) hg hbs

/-- The excess is controlled by the individual terms and the square of the pair sum. -/
theorem excess_le_components (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hx : ∀ i, 0 < x i) (hA : 0 < A) (hr : 0 < r) (hr1 : r < 1) :
    mixExcess π x A ≤ (∑ i, max (π i * x i / r - A) 0) +
      crossCost A r (crossMass π x ^ 2) := by
  have hL := mixValue_pos hw hs hx
  rcases le_total r (∑ i, share π x i ^ 2) with hH | hH
  · have hex : ∃ i, r ≤ share π x i := by
      by_contra! hlt
      have ht : ∑ i, share π x i ^ 2 < ∑ i, r * share π x i := by
        refine sum_lt_sum_of_nonempty (weight_support hs) fun i _ => ?_
        rw [sq]
        exact mul_lt_mul_of_pos_right (hlt i) (div_pos (mul_pos (hw i) (hx i)) hL)
      rw [← mul_sum, share_sum hL, mul_one] at ht
      exact ht.not_ge hH
    obtain ⟨i, hi⟩ := hex
    have hle : mixValue π x ≤ π i * x i / r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact (le_div_iff₀ hL).mp hi
    refine le_add_of_le_of_nonneg ?_ (crossCost_nonneg hA _ _)
    exact (max_le_max (sub_le_sub_right hle A) (le_refl (0 : ℝ))).trans
      (single_le_sum (f := fun i => max (π i * x i / r - A) 0)
        (fun _ _ => le_max_right _ _) (mem_univ i))
  · exact (diffuse_le hL hA hr1 hH).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => le_max_right _ _))

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  {X : Ω → ι → ℝ} {D : Ω → ℝ} {k : ℝ}

private lemma measurable_mixExcess (π : ι → ℝ) (A : ℝ)
    (hm : ∀ i, Measurable fun z => X z i) :
    Measurable fun z => mixExcess π (X z) A := by
  have h : Measurable fun z => mixValue π (X z) :=
    Finset.measurable_fun_sum univ fun i _ => (hm i).const_mul (π i)
  exact (h.sub_const A).max measurable_const

private lemma integrable_mixExcess (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hm : ∀ i, Measurable fun z => X z i) (hx : ∀ z i, 0 < X z i)
    (hA : 0 < A) (hL : Integrable (fun z => mixValue π (X z)) Q) :
    Integrable (fun z => mixExcess π (X z) A) Q :=
  hL.mono_nonneg (measurable_mixExcess π A hm).aestronglyMeasurable
    (ae_of_all _ fun _ => le_max_right _ _)
    (ae_of_all _ fun z => max_le (sub_le_self _ hA.le) (mixValue_pos hw hs (hx z)).le)

private lemma integrable_crossCost (A h : ℝ)
    (hW : Integrable (fun z => crossMass π (X z) ^ 2) Q) :
    Integrable (fun z => crossCost A h (crossMass π (X z) ^ 2)) Q :=
  (hW.const_mul 27).div_const (256 * A ^ 3 * (1 - h) ^ 2)

private lemma integral_crossCost (Q : Measure Ω) (π : ι → ℝ) (X : Ω → ι → ℝ) (A h : ℝ) :
    ∫ z, crossCost A h (crossMass π (X z) ^ 2) ∂Q =
      crossCost A h (∫ z, crossMass π (X z) ^ 2 ∂Q) := by
  unfold crossCost
  rw [integral_div, integral_const_mul]

private lemma proposal_div_le {d S g t : ℝ} (hd : 0 < d) (hdom : Real.exp (-k) * S ≤ d)
    (hA : 0 < A) (ha : 1 < a) (ht : 0 ≤ t) (hb : g ^ 2 ≤ powerCoeff A a * S * t) :
    g ^ 2 / d ≤ Real.exp k * powerCoeff A a * t := by
  rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at hdom
  rw [div_le_iff₀ hd]
  exact hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdom
    (powerCoeff_pos hA ha).le) ht).trans_eq (by ring))

/-- The forward second moment. The lower bound on the proposal works for any real k. -/
theorem secondMoment_le (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1) (hp : ∀ i, π i ≤ p)
    (hm : ∀ i, Measurable fun z => X z i) (hx : ∀ z i, 0 < X z i)
    (hA : 0 < A) (ha : 1 < a) (hh : 0 < h) (hh1 : h < 1)
    (hdm : Measurable D) (hd : ∀ z, 0 < D z)
    (hdom : ∀ z, Real.exp (-k) * mixPower π (X z) a ≤ D z)
    (hL : Integrable (fun z => mixValue π (X z)) Q)
    (hW : Integrable (fun z => crossMass π (X z) ^ 2) Q) :
    Integrable (fun z => mixExcess π (X z) A ^ 2 / D z) Q ∧
    (∫ z, mixExcess π (X z) A ^ 2 / D z ∂Q) ≤ Real.exp k * powerCoeff A a *
      min (∫ z, mixExcess π (X z) A ∂Q)
        (splitCoeff p a h * (∫ z, mixExcess π (X z) A ∂Q) +
          crossCost A h (∫ z, crossMass π (X z) ^ 2 ∂Q)) := by
  have hg := integrable_mixExcess hw hs hm hx hA hL
  have hg0 : ∀ z, 0 ≤ mixExcess π (X z) A := fun _ => le_max_right _ _
  let B := Real.exp k * powerCoeff A a
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (powerCoeff_pos hA ha).le
  have hbase : ∀ z, mixExcess π (X z) A ^ 2 / D z ≤ B * mixExcess π (X z) A := by
    intro z
    apply proposal_div_le (hd z) (hdom z) hA ha (hg0 z)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (excess_le_power hw hs (hx z) hA ha) (hg0 z)
  have hi : Integrable (fun z => mixExcess π (X z) A ^ 2 / D z) Q :=
    (hg.const_mul B).mono_nonneg (((measurable_mixExcess π A hm).pow_const 2).div hdm).aestronglyMeasurable
      (ae_of_all _ fun z => div_nonneg (sq_nonneg _) (hd z).le) (ae_of_all _ hbase)
  refine ⟨hi, ?_⟩
  rw [mul_min_of_nonneg _ _ hB]
  refine le_min ?_ ?_
  · rw [← integral_const_mul]
    exact integral_mono hi (hg.const_mul B) hbase
  · have hc := integrable_crossCost A h hW
    have ht := hg.const_mul (splitCoeff p a h)
    rw [← integral_const_mul (splitCoeff p a h), ← integral_crossCost, ← integral_add ht hc,
      ← integral_const_mul]
    refine integral_mono hi ((ht.add hc).const_mul B) fun z => ?_
    apply proposal_div_le (hd z) (hdom z) hA ha _ (excess_sq_le_split hw hs hp (hx z) hA ha hh hh1)
    obtain ⟨i, _⟩ := weight_support hs
    have hp0 := (hw i).trans_le (hp i)
    exact add_nonneg (mul_nonneg (by unfold splitCoeff; positivity) (hg0 z))
      (crossCost_nonneg hA _ _)

/-- A forward bound without sampling. It needs neither a proposal nor a bound on the weights. -/
theorem profile_le_components (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hm : ∀ i, Measurable fun z => X z i) (hx : ∀ z i, 0 < X z i)
    (hA : 0 < A) (hr : 0 < r) (hr1 : r < 1)
    (hL : Integrable (fun z => mixValue π (X z)) Q)
    (hW : Integrable (fun z => crossMass π (X z) ^ 2) Q) :
    (∫ z, mixExcess π (X z) A ∂Q) ≤ (∑ i, ∫ z, max (π i * X z i / r - A) 0 ∂Q) +
      crossCost A r (∫ z, crossMass π (X z) ^ 2 ∂Q) := by
  have hsng : ∀ i ∈ univ, Integrable (fun z => max (π i * X z i / r - A) 0) Q := by
    intro i _
    have hm' : Measurable fun z => max (π i * X z i / r - A) 0 :=
      ((((hm i).const_mul (π i)).div_const r).sub_const A).max measurable_const
    refine (hL.div_const r).mono_nonneg hm'.aestronglyMeasurable
      (ae_of_all _ fun _ => le_max_right _ _) (ae_of_all _ fun z => ?_)
    refine max_le ((sub_le_self _ hA.le).trans (div_le_div_of_nonneg_right ?_ hr.le))
      (div_nonneg (mixValue_pos hw hs (hx z)).le hr.le)
    exact single_le_sum (f := fun i => π i * X z i)
      (fun j _ => (mul_pos (hw j) (hx z j)).le) (mem_univ i)
  have ht := integrable_finsetSum univ hsng
  have hc := integrable_crossCost A r hW
  rw [← integral_finsetSum univ hsng, ← integral_crossCost, ← integral_add ht hc]
  exact integral_mono (integrable_mixExcess hw hs hm hx hA hL) (ht.add hc)
    fun z => excess_le_components hw hs (hx z) hA hr hr1

end Integrals

/-- The pair sum counts both orders of each pair of distinct indices. -/
theorem crossMass_eq_pairs (π x : ι → ℝ) :
    crossMass π x = ∑ s ∈ (univ : Finset ι).offDiag, (π s.1 * x s.1) * (π s.2 * x s.2) := by
  classical
  rw [crossMass, mixValue, sq, sum_mul_sum, ← sum_product', ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _), sum_diag]
  simp only [sq, add_sub_cancel_left]

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Component likelihood ratios with respect to standard Gaussian noise. -/
def shiftRatios (v : ι → E) (z : E) (i : ι) : ℝ :=
  Real.exp (⟪v i, z⟫ - ‖v i‖ ^ 2 / 2)

/-- Each of the six inner products uses a distinct pair of positions in the tuple. -/
def gramWeight (π : ι → ℝ) (v : ι → E) (s t : ι × ι) : ℝ :=
  π s.1 * π s.2 * π t.1 * π t.2 * Real.exp
    (⟪v s.1, v s.2⟫ + ⟪v s.1, v t.1⟫ + ⟪v s.1, v t.2⟫ +
      ⟪v s.2, v t.1⟫ + ⟪v s.2, v t.2⟫ + ⟪v t.1, v t.2⟫)

def gramCrossMoment (π : ι → ℝ) (v : ι → E) : ℝ :=
  ∑ s ∈ (univ : Finset ι).offDiag, ∑ t ∈ (univ : Finset ι).offDiag, gramWeight π v s t

omit [Fintype ι] in
private lemma shiftRatios_four (π : ι → ℝ) (v : ι → E) (z : E) (s t : ι × ι) :
    (π s.1 * shiftRatios v z s.1 * (π s.2 * shiftRatios v z s.2)) *
    (π t.1 * shiftRatios v z t.1 * (π t.2 * shiftRatios v z t.2)) =
      gramWeight π v s t * Real.exp (⟪v s.1 + v s.2 + v t.1 + v t.2, z⟫ -
        ‖v s.1 + v s.2 + v t.1 + v t.2‖ ^ 2 / 2) := by
  calc _ = π s.1 * π s.2 * π t.1 * π t.2 *
          (shiftRatios v z s.1 * shiftRatios v z s.2 * shiftRatios v z t.1 * shiftRatios v z t.2) := by
            ring
       _ = _ := by
          rw [gramWeight, mul_assoc (π s.1 * π s.2 * π t.1 * π t.2)]
          simp only [shiftRatios, ← Real.exp_add, inner_add_left, norm_add_sq_real]
          congr 2
          ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In any finite dimension, the integral of the squared pair sum is a finite Gram sum.
The identity holds for arbitrary real coefficients. -/
theorem gaussian_crossMoment (π : ι → ℝ) (v : ι → E) :
    Integrable (fun z => crossMass π (shiftRatios v z) ^ 2) (stdGaussian E) ∧
    (∫ z, crossMass π (shiftRatios v z) ^ 2 ∂stdGaussian E) = gramCrossMoment π v := by
  let J := (univ : Finset ι).offDiag
  let d : ↥(J ×ˢ J) → ℝ := fun q => gramWeight π v q.val.1 q.val.2
  let w : ↥(J ×ˢ J) → E := fun q =>
    v q.val.1.1 + v q.val.1.2 + v q.val.2.1 + v q.val.2.2
  have heq : (fun z => crossMass π (shiftRatios v z) ^ 2) = mixLR d w := by
    funext z
    rw [crossMass_eq_pairs, sq, sum_mul_sum, ← sum_product', ← sum_coe_sort, mixLR]
    exact sum_congr rfl fun q _ => shiftRatios_four π v z q.val.1 q.val.2
  rw [heq]
  refine ⟨integrable_mixLR d w, ?_⟩
  rw [integral_mixLR, gramCrossMoment, ← sum_product']
  exact sum_coe_sort (J ×ˢ J) fun q => gramWeight π v q.1 q.2

/-- Draw a hidden index and add its shift to standard Gaussian noise. -/
def weightedShifts (π : ι → ℝ) (v : ι → E) : Measure E :=
  ∑ i, ENNReal.ofReal (π i) • (stdGaussian E).map (fun z => v i + z)

private lemma translate_density (u : E) :
    (stdGaussian E).map (fun z => u + z) =
      (stdGaussian E).withDensity fun z => ENNReal.ofReal (Real.exp (⟪u, z⟫ - ‖u‖ ^ 2 / 2)) := by
  let b := stdOrthonormalBasis ℝ E
  let w : Fin (Module.finrank ℝ E) → ℝ := fun i => ⟪b i, u⟫
  let T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun y => ∑ i, y i • b i
  have hm : Measurable T := by unfold T; fun_prop
  have hu : u = ∑ i, w i • b i := (b.sum_repr' u).symm
  have hT : stdGaussian E = (stdPi _).map T := rfl
  have hpi : (stdPi (Fin (Module.finrank ℝ E))).map (fun y => w + y) =
      (stdPi _).withDensity fun y => ENNReal.ofReal (Real.exp (expo w y)) := by
    rw [← pi_gaussian_eq_withDensity]
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)
      (f := fun i y => w i + y) fun i => (measurable_const_add (w i)).aemeasurable
    simp_rw [gaussianReal_map_const_add, zero_add] at hmap
    exact hmap
  have he : ∀ y, expo w y = ⟪u, T y⟫ - ‖u‖ ^ 2 / 2 := by
    intro y
    have h1 : ⟪u, T y⟫ = ∑ i, w i * y i := by
      simp only [T, inner_sum, real_inner_smul_right]
      exact sum_congr rfl fun i _ => by rw [real_inner_comm, mul_comm]
    have h2 : ‖u‖ ^ 2 = ∑ i, w i ^ 2 := (b.sum_sq_inner_right u).symm
    rw [expo, sum_sub_distrib, h1, h2, sum_div]
  have hc : (fun z => u + z) ∘ T = T ∘ fun y => w + y := by
    funext y
    simp only [Function.comp_apply, T, Pi.add_apply, add_smul, sum_add_distrib]
    rw [← hu]
  rw [hT, Measure.map_map (by fun_prop) hm, hc, ← Measure.map_map hm (by fun_prop), hpi]
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    setLIntegral_map hS (by fun_prop) hm]
  simp_rw [he]

/-- The density of the mixture with respect to the centred noise. -/
theorem weightedShifts_density (hw : ∀ i, 0 < π i) (v : ι → E) :
    weightedShifts π v = (stdGaussian E).withDensity fun z => ENNReal.ofReal (mixLR π v z) := by
  ext S hS
  have hm : ∀ i, Measurable fun z => ENNReal.ofReal (shiftRatios v z i) := by
    intro i
    unfold shiftRatios
    fun_prop
  have he : ∀ z, ENNReal.ofReal (mixLR π v z) =
      ∑ i, ENNReal.ofReal (π i) * ENNReal.ofReal (shiftRatios v z i) := by
    intro z
    rw [mixLR, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i).le (Real.exp_pos _).le]
    exact sum_congr rfl fun i _ => ENNReal.ofReal_mul (hw i).le
  rw [weightedShifts, Measure.finsetSum_apply, withDensity_apply _ hS]
  simp only [he, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hm i), translate_density, withDensity_apply _ hS]
  rfl

/-- The removal profile of the mixture, at any real privacy parameter. -/
theorem hockeyStick_weightedShifts (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (v : ι → E) (ε : ℝ) :
    hockeyStick ε (weightedShifts π v) (stdGaussian E) =
      ENNReal.ofReal (∫ z, mixExcess π (shiftRatios v z) (Real.exp ε) ∂stdGaussian E) := by
  have hp : ∀ z, 0 < mixLR π v z := fun z =>
    mixValue_pos (x := shiftRatios v z) hw hs (fun _ => Real.exp_pos _)
  have hm : Measurable (mixLR π v) := by unfold mixLR; fun_prop
  have hi : Integrable (fun z => Real.exp (Real.log (mixLR π v z))) (stdGaussian E) := by
    simp only [Real.exp_log (hp _)]
    exact integrable_mixLR π v
  have he := le_antisymm (hockeyStick_withDensity_le hi ε) (le_hockeyStick_remove hm.log hi ε)
  simp only [Real.exp_log (hp _)] at he
  rw [weightedShifts_density hw]
  exact he

/-- A sampling-free upper bound on the removal profile using the finite Gram sum. -/
theorem hockeyStick_weightedShifts_le (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (v : ι → E) (ε : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    hockeyStick ε (weightedShifts π v) (stdGaussian E) ≤ ENNReal.ofReal
      ((∑ i, ∫ z, max (π i * shiftRatios v z i / r - Real.exp ε) 0 ∂stdGaussian E) +
        crossCost (Real.exp ε) r (gramCrossMoment π v)) := by
  obtain ⟨hi, he⟩ := gaussian_crossMoment π v
  rw [hockeyStick_weightedShifts hw hs, ← he]
  apply ENNReal.ofReal_le_ofReal
  exact profile_le_components (X := shiftRatios v) hw hs (by intro i; unfold shiftRatios; fun_prop)
    (fun _ _ => Real.exp_pos _) (Real.exp_pos ε) hr hr1 (integrable_mixLR π v) hi

/-- The forward estimator under the mixture with shifts scaled by a. -/
def forwardSample (π : ι → ℝ) (v : ι → E) (A a : ℝ) (z : E) : ℝ :=
  mixExcess π (shiftRatios v z) A / mixLR π (fun i => a • v i) z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma stretched_density_ge {v : ι → E} {K : ℝ} (hw : ∀ i, 0 < π i)
    (ha : 1 < a) (hK : ∀ i, ‖v i‖ ^ 2 ≤ K) (z : E) :
    Real.exp (-(K * a * (a - 1) / 2)) * mixPower π (shiftRatios v z) a ≤
      mixLR π (fun i => a • v i) z := by
  rw [mixPower, mul_sum, mixLR]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, shiftRatios, ← Real.exp_mul, ← Real.exp_add, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw i).le
  have ha0 : 0 ≤ a := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr (hK i)) (mul_nonneg ha0 (sub_nonneg.mpr ha.le))]

/-- The second moment under the stretched Gaussian proposal, for a squared norm cap K. -/
theorem forwardSample_sq_le {v : ι → E} {K : ℝ} (hw : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hp : ∀ i, π i ≤ p) (hK : ∀ i, ‖v i‖ ^ 2 ≤ K) (hA : 0 < A) (ha : 1 < a)
    (hh : 0 < h) (hh1 : h < 1) :
    let R := weightedShifts π (fun i => a • v i)
    let δ := ∫ z, mixExcess π (shiftRatios v z) A ∂stdGaussian E
    Integrable (fun z => forwardSample π v A a z ^ 2) R ∧
    (∫ z, forwardSample π v A a z ^ 2 ∂ R) ≤ Real.exp (K * a * (a - 1) / 2) * powerCoeff A a *
      min δ (splitCoeff p a h * δ + crossCost A h (gramCrossMoment π v)) := by
  dsimp only
  let D := mixLR π (fun i => a • v i)
  have hdm : Measurable D := by unfold D mixLR; fun_prop
  have hd : ∀ z, 0 < D z := fun z =>
    mixValue_pos (x := shiftRatios (fun i => a • v i) z) hw hs (fun _ => Real.exp_pos _)
  have htop : ∀ᵐ z ∂stdGaussian E, ENNReal.ofReal (D z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : ∀ z, (ENNReal.ofReal (D z)).toReal * forwardSample π v A a z ^ 2 =
      mixExcess π (shiftRatios v z) A ^ 2 / D z := by
    intro z
    rw [ENNReal.toReal_ofReal (hd z).le]
    change D z * (mixExcess π (shiftRatios v z) A / D z) ^ 2 = _
    have := hd z
    field_simp
  obtain ⟨hi, hM⟩ := gaussian_crossMoment π v
  rw [weightedShifts_density hw, integrable_withDensity_iff_integrable_smul' hdm.ennreal_ofReal htop,
    integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal htop, ← hM]
  simp only [smul_eq_mul, he]
  exact secondMoment_le (X := shiftRatios v) hw hs hp (by intro i; unfold shiftRatios; fun_prop)
    (fun _ _ => Real.exp_pos _) hA ha hh hh1 hdm hd (stretched_density_ge hw ha hK)
    (integrable_mixLR π v) hi

end Gaussian

end DPLean.MixtureSecondMoment
