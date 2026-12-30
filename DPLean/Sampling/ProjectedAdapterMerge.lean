import DPLean.Sampling.LocalStepsAggregation
import DPLean.DiscreteGaussian.Vector
import DPLean.Sampling.MergedLocalModels
import DPLean.OneDirection.ImpliedParameter

/-!
# Patient privacy of a projected adapter after one full batch

## Modelling choices

| Choice | Definition or hypothesis |
| --- | --- |
| Local inputs | Each of `K` hospitals has a sum `c i` in two real coordinates. |
| Adjacency | `SumAdj k c d` bounds the Euclidean distance at hospital `i` by the natural count `k i`. This models `k i` replaced records with vectors of norm at most `1/2`, or `k i` added or removed records of norm at most one. For replacement at norm one use `2 * k i`. |
| Sampling | All hospitals, one round, one full batch, one independent Gaussian draw per coordinate with standard deviation `σ`. |
| Direction | `IsRule w U` chooses a measurable leading unit vector of the sum of the line projectors with public weights `w`. A zero vector contributes zero. |
| Observer | `projMerge` releases only the projection of the noisy weighted sum with public coefficients `a` on this line. |
| Construction | `exists_leading_rule` gives a measurable rule for any `K,w`. `projMerge_sequence` constructs adjacent sums for every admissible rule. |

## Results in Lean

* Write `S = countEnergy k = ∑ i, (k i)²`. For `σ > 0`, `projMerge_gdp` gives the GDP parameter
  `√S/σ` for any measurable direction and real coefficients. For `ε ≥ 0` and `S > 0`, `projMerge_le` bounds
  the hockey-stick divergence of every ordered adjacent pair by `deltaGauss ε (√S/σ)`.
* `projMerge_iSup` proves that this value is the supremum for every `K ≥ 1`, `σ > 0`, `ε ≥ 0`,
  natural counts with `S > 0`, all strictly positive `w i` and `a i`, and every measurable leading
  rule, including all its choices at ties. The dimension is two and the projection has rank one.
  Under these conditions `projMerge_sequence` gives convergence of the divergences and
  `projMerge_gt` gives a pair above each smaller bound.
* `fedgsa_no_constant` takes each `C₀ > 0`, `ε > 0`, `0 < δ < 1`. For every sufficiently large
  `K`, set `w i = a i = 1/K`, change one record at hospital zero and none elsewhere, and use
  variance `fedaskVar C₀ ε δ 1 1 1 1 K = C₀ log²(2/δ)/(ε² K)`. For every such rule the projected
  release fails `(ε, δ)`-DP for these sums. The parameter `1/σ` tends to infinity and its Gaussian
  profile tends to one.
* `count_comparison` proves `(∑ i, k i)² ≤ K S` for any number of hospitals and any natural
  counts, with equality precisely when all counts agree.

## Proof in Lean

Composition of the two scalar Gaussian coordinates and then of all hospitals gives the upper
bound by post-processing. For the lower bound take `μ = √S/σ` and use the two thresholds
`t = -ε/μ ± μ/2`. At index `n > 0` the sums are
`(n wᵢ/(kᵢ + 1/n), -t σ kᵢ/√S)`. The vertical difference has magnitude `kᵢ`.

Let `g` be the difference of the diagonal entries of the projector sum and `p` twice its
off-diagonal entry. With `r = √(g² + p²)`, every leading direction `u` satisfies
`r (u₁² - u₂²) = g` and `r (2 u₁ u₂) = p` by a sum of squares. For fixed noise, eventually each
horizontal coordinate exceeds the absolute vertical coordinate. Then `g > 0`, the projection
is nonzero and the released coordinates have opposite signs precisely when `p < 0`.
Now `n p` tends to `2 σ √S (Z - t)` with `Z` standard normal. The boundary has probability zero.
The two event probabilities tend to the two normal CDF values in `deltaGauss`.

## Reading of arXiv 2608.03267v1 (not in Lean)

For Theorem 1, equation (18), of version v1
**the statement as printed fails for these parameters and this reading**.
The parameters are `q_D = q_K = m = T = 1` (one full-batch step), any `ε > 0` and `0 < δ < 1`,
weights `1/K` and every sufficiently large `K`. The reading is ours: the symbol `O` stands for one
constant that does not depend on `K`, the noise is on the clipped sum, the final factors are
observed, and one record is replaced with sensitivity one.
The source prints no constant, no definition of adjacency and no noise normalisation. Its
introduction speaks of record-level protection. Its clipping norm is one, so the gradients of
norm at most `1/2` below are permitted. The source evaluates `ε = 3` and `ε = 6` with
`δ = 10⁻⁵`. It does not print `K`, `m`, `q_D` or `q_K` for its experiments, and no reported
model is tested here.

Take rank one, two outputs, initial `B = 0` and fixed `A = e₁ᵀ`. Use linear losses with negative
gradients of norm at most `1/2`. For the two sums above use `kᵢ` replacements between opposite
vertical half-unit vectors. Split the common midpoint into sufficiently many equal records
of norm at most `1/2` and pad with zeros to a common public size `N`. With a unit step, symmetry
of the noise gives the noisy sum `vᵢ` divided by `N`. The local line is unchanged by this division.
The event of a zero noisy column has probability zero. Equations (6) to (17) reconstruct the
product of the final factors as `u uᵀ M̄` since the thin SVD preserves the reduced row. Its
column at `e₁` is the projected weighted sum divided by `N`. Multiplying by `N` recovers the
release for `a = w`. Thus an observer of the final factors can perform the test.

The post-processing argument and the guarantee with ordinary local accounting without the
factor `1/K` stay valid. This example gives no violation if the constant may depend on `K` or
if `σ²` denotes the variance of already averaged noise. Noise added after division by the batch
size is undecided here.

## Comparison and limits (not in Lean)

For the arithmetic mean the parameter at equal noise is `(∑ i, k i)/(σ √K)` for `K ≥ 1` and
`σ > 0`. See `MergedLocal.weightedMerge_gdp_iff` with positive counts and all hospitals allowed.
For zero counts, `MergedLocal.weightedMerge_law` still gives noise scale `σ/√K`. The shift
bound `(∑ i, k i)/K` is reached by parallel changes, with unchanged sums at zero counts.
By `count_comparison` and `gdpProfile_strictMonoOn`, unequal counts give a strictly larger
profile supremum for projection. This comparison is for equal weights. A weighted mean with
public weights `w i > 0` has the parameter `(∑ i, w i * k i)/(σ √(∑ i, (w i)²))`. It is at most
`√S/σ`, with equality when the weights are proportional to the counts. The comparison gives no
utility ranking.

The record interpretation is a supremum over data and public sizes. In the one-record
construction with several hospitals the sums become strongly unequal. The value is a worst case
over inputs, so it says nothing about typical data. Only rank one with two outputs is proved.
There is no claim about attainment, any fixed size, higher ranks or the privacy cost of a
trained model.
The record construction and the reduction from the final factors are written arguments.

## Prior art (not in Lean)

* The supremum for the projected merge was NOT FOUND in the search of 30 December 2026.
  The upper bound FOLLOWS EASILY from Gaussian composition and post-processing.
  In arXiv 2610.33712, Section 4, Theorem 10 gives a record guarantee for aggregation with
  projections on a manifold. It does not depend on the number of participating clients.
  In arXiv 2505.12805v2, Corollary 3.1 treats a server-side SVD of private adapters as
  post-processing, with a noise condition that does not contain the number of clients.
  Neither has a lower bound for the projected merge.
* The issue with the printed rate is PARTLY KNOWN. A public machine review of arXiv 2608.03267v1
  questions the noise condition and its dependence on the number of clients.
  `LocalStepsAggregation.lean` treats the same variance for another method in
  `fedask_no_constant`. There the division by `K` is valid for one local step
  (`fedAggregate_one_gdp`). Here one full-batch step and one changed record suffice for failure.
  This is a short companion result of medium importance.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace DPLean.ProjectedMerge
open LocalSteps

noncomputable section

variable {K : ℕ}

/-- The squared Euclidean displacement is bounded separately at each hospital. -/
def SumAdj (k : Fin K → ℕ) (c d : Fin K → ℝ × ℝ) : Prop :=
  ∀ i, ((c i).1 - (d i).1)^2 + ((c i).2 - (d i).2)^2 ≤ (k i : ℝ)^2

/-- Sum of the squared patient counts across hospitals. -/
def countEnergy (k : Fin K → ℕ) : ℝ := ∑ i, (k i : ℝ)^2

/-- The quadratic form of the weighted sum of projectors. A zero input contributes zero. -/
def projectorForm (w : Fin K → ℝ) (v : Fin K → ℝ × ℝ) (u : ℝ × ℝ) : ℝ :=
  ∑ i, w i * ((v i).1 * u.1 + (v i).2 * u.2)^2 / ((v i).1^2 + (v i).2^2)

/-- A unit vector that maximises the quadratic form on the unit circle. -/
def IsLead (w : Fin K → ℝ) (v : Fin K → ℝ × ℝ) (u : ℝ × ℝ) : Prop :=
  u.1^2 + u.2^2 = 1 ∧ ∀ t : ℝ × ℝ, t.1^2 + t.2^2 = 1 →
    projectorForm w v t ≤ projectorForm w v u

/-- A measurable choice of leading direction, including ties. -/
def IsRule (w : Fin K → ℝ) (U : (Fin K → ℝ × ℝ) → ℝ × ℝ) : Prop :=
  Measurable U ∧ ∀ v, IsLead w v (U v)

/-- The projection of the weighted sum onto the selected unit direction. -/
def projectedColumn (a : Fin K → ℝ) (U : (Fin K → ℝ × ℝ) → ℝ × ℝ)
    (v : Fin K → ℝ × ℝ) : ℝ × ℝ :=
  let s := (U v).1 * (∑ i, a i * (v i).1) + (U v).2 * (∑ i, a i * (v i).2)
  ((U v).1 * s, (U v).2 * s)

private def pairNoise (σ : ℝ) : Measure (ℝ × ℝ) :=
  (isoGaussian ℝ σ).prod (isoGaussian ℝ σ)

private def arrayNoise (K : ℕ) (σ : ℝ) : Measure (Fin K → ℝ × ℝ) :=
  Measure.pi fun _ => pairNoise σ

/-- Add independent Gaussian noise to the sums and release the projected column. -/
def projMerge (σ : ℝ) (a : Fin K → ℝ) (U : (Fin K → ℝ × ℝ) → ℝ × ℝ)
    (c : Fin K → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ((arrayNoise K σ).map fun z => c + z).map (projectedColumn a U)

variable {w a : Fin K → ℝ} {U : (Fin K → ℝ × ℝ) → ℝ × ℝ}
  {k : Fin K → ℕ} {σ ε : ℝ}

private lemma measurable_column (a : Fin K → ℝ) (hU : Measurable U) :
    Measurable (projectedColumn a U) := by
  unfold projectedColumn
  fun_prop

private instance pairNoiseProb (σ : ℝ) : IsProbabilityMeasure (pairNoise σ) := by
  unfold pairNoise
  infer_instance

private instance arrayNoiseProb (K : ℕ) (σ : ℝ) : IsProbabilityMeasure (arrayNoise K σ) := by
  unfold arrayNoise
  infer_instance

private lemma pair_gdp (hσ : 0 < σ) (x y : ℝ × ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hd : (x.1 - y.1)^2 + (x.2 - y.2)^2 ≤ b^2) :
    Indist (Curve.gdp (b / σ)) ((pairNoise σ).map fun z => x + z)
      ((pairNoise σ).map fun z => y + z) := by
  let P := fun r : ℝ => (isoGaussian ℝ σ).map fun z => r + z
  have hP : ∀ r, IsProbabilityMeasure (P r) := fun r => by unfold P; infer_instance
  have split (t : ℝ × ℝ) :
      (pairNoise σ).map (fun z => t + z) = (P t.1).prod (P t.2) :=
    (Measure.map_prod_map _ _ (measurable_const_add _) (measurable_const_add _)).symm
  rw [split, split, ← Measure.compProd_const, ← Measure.compProd_const]
  have h := (gdp_composes (|x.1 - y.1| / σ) (|x.2 - y.2| / σ)).comp (P x.1) (P y.1)
    (Kernel.const ℝ (P x.2)) (Kernel.const ℝ (P y.2))
    (gaussian_centres_gdp hσ le_rfl) (fun _ => gaussian_centres_gdp hσ le_rfl)
  refine h.mono (Curve.gdp_mono ?_)
  rw [div_pow, div_pow, sq_abs, sq_abs, ← add_div, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hσ.le]
  exact div_le_div_of_nonneg_right ((Real.sqrt_le_left hb).2 hd) hσ.le

/-- The joint local bound survives any measurable choice of direction. -/
theorem projMerge_gdp (hσ : 0 < σ) (hU : Measurable U) :
    DP (SumAdj k) (Curve.gdp (√(countEnergy k) / σ)) (projMerge σ a U) := by
  intro c d hcd
  have shifted (x : Fin K → ℝ × ℝ) :
      (arrayNoise K σ).map (fun z => x + z) =
        Measure.pi fun i => (pairNoise σ).map fun z => x i + z :=
    Measure.pi_map_pi (μ := fun _ : Fin K => pairNoise σ)
      (f := fun i z => x i + z) fun i => (measurable_const_add _).aemeasurable
  unfold projMerge
  rw [shifted, shifted]
  refine Indist.map ?_ (measurable_column a hU)
  have h := indist_gdp_pi (fun i => (pairNoise σ).map fun z => c i + z)
    (fun i => (pairNoise σ).map fun z => d i + z) (fun i => k i / σ)
    (fun i => pair_gdp hσ _ _ (Nat.cast_nonneg _) (hcd i))
  simp only [div_pow, ← Finset.sum_div, Real.sqrt_div' _ (sq_nonneg σ), Real.sqrt_sq hσ.le] at h
  exact h

private lemma adj_flip {c d : Fin K → ℝ × ℝ} (h : SumAdj k c d) : SumAdj k d c := by
  intro i
  rw [sub_sq_comm (d i).1, sub_sq_comm (d i).2]
  exact h i

/-- Upper bound for all adjacent sums. -/
theorem projMerge_le (hσ : 0 < σ) (hε : 0 ≤ ε) (hk : 0 < countEnergy k)
    (hU : Measurable U) {c d : Fin K → ℝ × ℝ} (h : SumAdj k c d) :
    hockeyStick ε (projMerge σ a U c) (projMerge σ a U d) ≤ deltaGauss ε (√(countEnergy k) / σ) :=
  hockeyStick_le_iff.2 ((dp_iff.1 (projMerge_gdp (a := a) hσ hU) d c (adj_flip h)).approx_of_gdp
    (by positivity) hε)

private def diagonalGap (w : Fin K → ℝ) (v : Fin K → ℝ × ℝ) : ℝ :=
  ∑ i, w i * ((v i).1^2 - (v i).2^2) / ((v i).1^2 + (v i).2^2)

private def crossTerm (w : Fin K → ℝ) (v : Fin K → ℝ × ℝ) : ℝ :=
  ∑ i, w i * (2 * (v i).1 * (v i).2) / ((v i).1^2 + (v i).2^2)

private def angularScore (g p : ℝ) (u : ℝ × ℝ) : ℝ :=
  g * (u.1^2 - u.2^2) + p * (2*u.1*u.2)

private lemma angularScore_eq (w : Fin K → ℝ) (v : Fin K → ℝ × ℝ) (u : ℝ × ℝ)
    (hu : u.1^2 + u.2^2 = 1) :
    angularScore (diagonalGap w v) (crossTerm w v) u = 2 * projectorForm w v u -
      ∑ i, w i * ((v i).1^2 + (v i).2^2) / ((v i).1^2 + (v i).2^2) := by
  simp only [angularScore, diagonalGap, crossTerm, projectorForm, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, ← sub_div]
  congr 1
  linear_combination -w i * ((v i).1^2 + (v i).2^2) * hu

private def axis (g p : ℝ) : ℝ × ℝ :=
  let r := √(g^2 + p^2)
  let d := √((r+g)^2 + p^2)
  if r + g = 0 then (0, 1) else ((r+g)/d, p/d)

private lemma axis_spec (g p : ℝ) :
    let r := √(g^2 + p^2)
    let u := axis g p
    u.1^2 + u.2^2 = 1 ∧ r * (u.1^2 - u.2^2) = g ∧ r * (2*u.1*u.2) = p := by
  dsimp only [axis]
  set r := √(g^2 + p^2)
  have hr : r^2 = g^2 + p^2 := Real.sq_sqrt (by positivity)
  split_ifs with h
  · rw [show r = -g by linarith, neg_sq] at hr
    have hp : p = 0 := by nlinarith
    simp only [hp]
    norm_num
    linarith
  have hd : 0 < (r+g)^2 + p^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  simp only [div_pow, ← add_div, ← sub_div, Real.sq_sqrt hd.le]
  refine ⟨div_self hd.ne', ?_, ?_⟩
  · rw [← mul_div_assoc, div_eq_iff hd.ne']
    linear_combination (r+g) * hr
  · rw [← mul_div_assoc 2, div_mul_div_comm, ← sq, Real.sq_sqrt hd.le,
      ← mul_div_assoc, div_eq_iff hd.ne']
    linear_combination p * hr

private lemma angle_identity (g p r x y : ℝ) (hr : r^2 = g^2 + p^2) (hu : x^2 + y^2 = 1) :
    (r * (x^2 - y^2) - g)^2 + (r * (2*x*y) - p)^2 =
      2*r*(r - (g * (x^2 - y^2) + p * (2*x*y))) := by
  linear_combination r^2*(x^2+y^2+1) * hu - hr

private lemma axis_max (g p : ℝ) (u : ℝ × ℝ) (hu : u.1^2 + u.2^2 = 1) :
    angularScore g p u ≤ angularScore g p (axis g p) := by
  set r := √(g^2 + p^2)
  obtain ⟨ht, h₁, h₂⟩ := axis_spec g p
  have hr : r^2 = g^2 + p^2 := Real.sq_sqrt (by positivity)
  have he := angle_identity _ _ _ _ _ hr ht
  rw [h₁, h₂, sub_self, sub_self] at he
  rcases (Real.sqrt_nonneg (g^2 + p^2)).eq_or_lt with h | h
  · change 0 = r at h
    rw [← h] at hr
    have hg : g = 0 := by nlinarith [sq_nonneg p]
    have hp : p = 0 := by nlinarith [sq_nonneg g]
    simp [angularScore, hg, hp]
  · refine le_of_mul_le_mul_left ?_ (show 0 < 2*r by exact mul_pos two_pos h)
    unfold angularScore
    nlinarith only [he, angle_identity _ _ _ _ _ hr hu,
      sq_nonneg (r * (u.1^2 - u.2^2) - g), sq_nonneg (r * (2*u.1*u.2) - p)]

/-- A measurable leading direction exists, including at zero and at a repeated eigenvalue. -/
theorem exists_leading_rule (w : Fin K → ℝ) : ∃ U, IsRule w U := by
  refine ⟨fun v => axis (diagonalGap w v) (crossTerm w v), ?_, fun v => ?_⟩
  · have hg : Measurable (diagonalGap w) := by unfold diagonalGap; fun_prop
    have hp : Measurable (crossTerm w) := by unfold crossTerm; fun_prop
    unfold axis
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      measurable_const (by fun_prop)
  · have ht := (axis_spec (diagonalGap w v) (crossTerm w v)).1
    refine ⟨ht, fun u hu => ?_⟩
    have h := axis_max (diagonalGap w v) (crossTerm w v) u hu
    rw [angularScore_eq w v u hu, angularScore_eq w v _ ht] at h
    linarith

private lemma leading_angle {v : Fin K → ℝ × ℝ} {u : ℝ × ℝ} (hu : IsLead w v u) :
    let g := diagonalGap w v
    let p := crossTerm w v
    let r := √(g^2 + p^2)
    r * (u.1^2 - u.2^2) = g ∧ r * (2*u.1*u.2) = p := by
  let g := diagonalGap w v
  let p := crossTerm w v
  let r := √(g^2 + p^2)
  have hr : r^2 = g^2 + p^2 := Real.sq_sqrt (by positivity)
  obtain ⟨ht, h₁, h₂⟩ := axis_spec g p
  have hm : angularScore g p u = angularScore g p (axis g p) := by
    refine le_antisymm (axis_max g p _ hu.1) ?_
    rw [angularScore_eq w v _ ht, angularScore_eq w v _ hu.1]
    linarith [hu.2 _ ht]
  have he := angle_identity _ _ _ _ _ hr ht
  rw [h₁, h₂, sub_self, sub_self] at he
  have hx := angle_identity _ _ _ _ _ hr hu.1
  unfold angularScore at hm
  rw [hm] at hx
  rw [← he] at hx
  norm_num at hx
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hx
  exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 ha), sub_eq_zero.1 (sq_eq_zero_iff.1 hb)⟩

private def opposite : Set (ℝ × ℝ) := {x | x.1 * x.2 < 0}

private lemma measurable_opposite : MeasurableSet opposite :=
  measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const

private lemma column_sign [Nonempty (Fin K)] (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    {v : Fin K → ℝ × ℝ} (hv : ∀ i, |(v i).2| < (v i).1) (hu : IsLead w v (U v)) :
    projectedColumn a U v ∈ opposite ↔ crossTerm w v < 0 := by
  have hg : 0 < diagonalGap w v := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have hx : 0 < (v i).1 := (abs_nonneg _).trans_lt (hv i)
    have hd : (v i).2^2 < (v i).1^2 := sq_lt_sq.2 (by rw [abs_of_pos hx]; exact hv i)
    exact div_pos (mul_pos (hw i) (sub_pos.2 hd)) (by positivity)
  set u := U v
  set r := √(diagonalGap w v ^ 2 + crossTerm w v ^ 2)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨h₁, h₂⟩ := leading_angle hu
  have hd : 0 < u.1^2 - u.2^2 :=
    pos_of_mul_pos_right (show 0 < r * (u.1^2 - u.2^2) by rw [h₁]; exact hg) hr.le
  have hlt : |u.2| < |u.1| := sq_lt_sq.1 (sub_pos.1 hd)
  let x := ∑ i, a i * (v i).1
  let y := ∑ i, a i * (v i).2
  have hy : |y| < x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_)
    rw [abs_mul, abs_of_pos (ha i)]
    exact mul_lt_mul_of_pos_left (hv i) (ha i)
  have hs : u.1*x + u.2*y ≠ 0 := by
    intro h
    have hxy : |u.2*y| < |u.1*x| := by
      rw [abs_mul, abs_mul, abs_of_pos ((abs_nonneg y).trans_lt hy)]
      exact (mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hy ((abs_nonneg _).trans_lt hlt))
    rw [show u.1*x = -(u.2*y) by linarith, abs_neg] at hxy
    exact lt_irrefl _ hxy
  set t := u.1*x + u.2*y
  change u.1 * t * (u.2 * t) < 0 ↔ crossTerm w v < 0
  have eq : r * 2 * (u.1 * u.2) = crossTerm w v := by
    rw [← h₂]
    change r * 2 * (u.1 * u.2) = r * (2*u.1*u.2)
    ring
  rw [show u.1 * t * (u.2 * t) = (u.1 * u.2) * t^2 by ring, ← eq]
  have left := mul_lt_mul_iff_left₀ (b := u.1*u.2) (c := 0) (sq_pos_of_ne_zero hs)
  have right := mul_lt_mul_iff_right₀ (b := u.1*u.2) (c := 0) (mul_pos hr two_pos)
  simpa only [zero_mul, mul_zero] using left.trans right.symm

private def baseX (w k : ℝ) (n : ℕ) := (n : ℝ)*w/(k + (n : ℝ)⁻¹)

private lemma baseX_top {b j : ℝ} (hb : 0 < b) (hj : 0 ≤ j) (z : ℝ) :
    Tendsto (fun n : ℕ => baseX b j n + z) atTop atTop := by
  apply tendsto_atTop_add_const_right
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hb).atTop_div_const
      (show 0 < j + 1 by linarith))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < j + (n : ℝ)⁻¹)
    (add_le_add_right (inv_le_one_of_one_le₀ hn') _)

private lemma cross_limit {b j : ℝ} (hb : 0 < b) (hj : 0 ≤ j) (z y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (b * (2 * (baseX b j n + z) * y) / ((baseX b j n + z)^2 + y^2)))
      atTop (𝓝 (2*j*y)) := by
  let x := fun n => baseX b j n + z
  have hx := baseX_top hb hj z
  have hj' : Tendsto (fun n : ℕ => j + (n : ℝ)⁻¹) atTop (𝓝 j) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.const_add j
  have hden : Tendsto (fun n : ℕ => b + z / n * (j + (n : ℝ)⁻¹)) atTop (𝓝 b) := by
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop z).mul hj').const_add b
  have hratio : Tendsto (fun n : ℕ => n / x n) atTop (𝓝 (j / b)) := by
    refine (hj'.div hden hb.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd : 0 < j + (n : ℝ)⁻¹ := by positivity
    change (j + (n : ℝ)⁻¹) / (b + z / n * (j + (n : ℝ)⁻¹)) =
      (n : ℝ) / ((n : ℝ)*b/(j + (n : ℝ)⁻¹) + z)
    rw [div_add' _ _ _ hd.ne', div_div_eq_mul_div]
    rw [show b + z / n * (j + (n : ℝ)⁻¹) =
      (n*b + z*(j + (n : ℝ)⁻¹)) / n by field_simp, div_div_eq_mul_div]
    ring
  have h := ((hratio.const_mul 2 |>.mul_const y).const_mul b).div
    (((hx.const_div_atTop y).pow 2).const_add 1) (by norm_num)
  rw [show b * (2 * (j/b) * y) / (1 + 0^2) = 2*j*y by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < x n at hn
  change b * (2 * (n / x n) * y) / (1 + (y / x n)^2) =
    n * (b * (2 * x n * y) / (x n^2 + y^2))
  field_simp

private def normalContrast (σ : ℝ) (k : Fin K → ℕ) (z : Fin K → ℝ × ℝ) : ℝ :=
  ∑ i, (k i / (σ * √(countEnergy k))) * (z i).2

private lemma statistic_law (hσ : 0 < σ) (hk : 0 < countEnergy k) :
    (arrayNoise K σ).map (normalContrast σ k) = gaussianReal 0 1 := by
  let b : Fin K → ℝ := fun i => k i / (σ * √(countEnergy k))
  have hvar : ∑ i, (b i * σ)^2 = 1 := by
    have h (i : Fin K) : (b i * σ)^2 = (k i : ℝ)^2 / countEnergy k := by
      unfold b
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hk.le]
      field_simp
    simp_rw [h, ← Finset.sum_div]
    exact div_self hk.ne'
  have snd : (pairNoise σ).map Prod.snd = isoGaussian ℝ σ := by
    rw [pairNoise, Measure.map_snd_prod, measure_univ, one_smul]
  have inst : SigmaFinite ((pairNoise σ).map Prod.snd) := by rw [snd]; infer_instance
  have hpi : (arrayNoise K σ).map (fun z i => (z i).2) =
      Measure.pi fun _ : Fin K => isoGaussian ℝ σ := by
    rw [arrayNoise, Measure.pi_map_pi (f := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)]
    simp_rw [snd]
  have hg := MergedLocal.weightedMerge_law b (fun _ => σ) (fun _ => (0 : ℝ))
  rw [hvar, Real.sqrt_one, sun_iso_real] at hg
  simp only [MergedLocal.weightedMerge, smul_eq_mul, zero_add, mul_zero, Finset.sum_const_zero,
    one_pow, Real.toNNReal_one, Measure.map_id'] at hg
  rw [← hg, ← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private def testCentres (w : Fin K → ℝ) (k : Fin K → ℕ) (σ t : ℝ) (n : ℕ) (i : Fin K) :
    ℝ × ℝ := (baseX (w i) (k i) n, -(t * σ / √(countEnergy k)) * k i)

private lemma centres_adj (w : Fin K → ℝ) (hσ : 0 < σ) (hk : 0 < countEnergy k)
    (t : ℝ) (n : ℕ) :
    let μ := √(countEnergy k) / σ
    SumAdj k (testCentres w k σ (t + μ/2) n) (testCentres w k σ (t - μ/2) n) := by
  intro μ i
  have h : -((t + μ/2) * σ / √(countEnergy k)) * k i -
      -((t - μ/2) * σ / √(countEnergy k)) * k i = -(k i : ℝ) := by
    unfold μ
    field_simp
    ring
  simp only [testCentres, sub_self, h, neg_sq, zero_pow two_ne_zero, zero_add, le_refl]

private lemma cross_array_limit (hw : ∀ i, 0 < w i) (hσ : 0 < σ) (hk : 0 < countEnergy k)
    (t : ℝ) (z : Fin K → ℝ × ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * crossTerm w (testCentres w k σ t n + z))
      atTop (𝓝 (2 * σ * √(countEnergy k) * (normalContrast σ k z - t))) := by
  let y := fun i => -(t * σ / √(countEnergy k)) * k i + (z i).2
  have hsum : ∑ i, 2 * (k i : ℝ) * y i =
      2 * σ * √(countEnergy k) * (normalContrast σ k z - t) := by
    have he (i : Fin K) : 2 * (k i : ℝ) * y i =
        2 * σ * √(countEnergy k) * (k i / (σ * √(countEnergy k)) * (z i).2) -
          (2 * t * σ / √(countEnergy k)) * (k i : ℝ)^2 := by
      unfold y
      field_simp
      ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub]
    congr 1
    change 2 * t * σ / √(countEnergy k) * countEnergy k = _
    field_simp
    rw [Real.sq_sqrt hk.le]
  rw [← hsum]
  simp only [crossTerm, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => cross_limit (hw i) (Nat.cast_nonneg (k i)) (z i).1 (y i)

private lemma eventually_test (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hU : IsRule w U)
    (hσ : 0 < σ) (hk : 0 < countEnergy k) (t : ℝ) (z : Fin K → ℝ × ℝ)
    (hz : normalContrast σ k z ≠ t) :
    ∀ᶠ n in atTop, projectedColumn a U (testCentres w k σ t n + z) ∈ opposite ↔
      normalContrast σ k z ≤ t := by
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · simp [countEnergy] at hk
  let v := fun n => testCentres w k σ t n + z
  have hv : ∀ᶠ n in atTop, ∀ i, |(v n i).2| < (v n i).1 := by
    refine eventually_all.2 fun i => ?_
    exact (baseX_top (hw i) (Nat.cast_nonneg (k i)) (z i).1).eventually
      (eventually_gt_atTop |-(t * σ / √(countEnergy k)) * k i + (z i).2|)
  have hlim := cross_array_limit hw hσ hk t z
  have hpos : 0 < 2 * σ * √(countEnergy k) := by positivity
  have hsign : ∀ᶠ n : ℕ in atTop, (n : ℝ) * crossTerm w (v n) < 0 ↔ normalContrast σ k z ≤ t := by
    rcases hz.lt_or_gt with h | h
    · filter_upwards [hlim.eventually_lt_const (mul_neg_of_pos_of_neg hpos (sub_neg.2 h))]
        with n hn using iff_of_true hn h.le
    · filter_upwards [hlim.eventually_const_lt (mul_pos hpos (sub_pos.2 h))]
        with n hn using iff_of_false (not_lt_of_ge hn.le) (not_le_of_gt h)
  filter_upwards [hv, hsign, eventually_gt_atTop 0] with n hn hs hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine (column_sign hw ha hn (hU.2 _)).trans ?_
  have e := mul_lt_mul_iff_right₀ (b := crossTerm w (v n)) (c := 0) hn'
  rw [mul_zero] at e
  exact e.symm.trans hs

private lemma opposite_limit (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hU : IsRule w U)
    (hσ : 0 < σ) (hk : 0 < countEnergy k) (t : ℝ) :
    Tendsto (fun n => projMerge σ a U (testCentres w k σ t n) opposite) atTop
      (𝓝 (Curve.stdNormalCDF t)) := by
  have hm : Measurable (normalContrast σ k) := by unfold normalContrast; fun_prop
  have hne : ∀ᵐ z ∂arrayNoise K σ, normalContrast σ k z ≠ t := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h := (gaussianReal 0 1).ae_ne t
    rw [← statistic_law hσ hk] at h
    exact ae_of_ae_map hm.aemeasurable h
  have hcol := measurable_column a hU.1
  simp_rw [projMerge, Measure.map_apply hcol measurable_opposite,
    Measure.map_apply (measurable_const_add _) (hcol measurable_opposite)]
  rw [Curve.stdNormalCDF, ← statistic_law hσ hk, Measure.map_apply hm measurableSet_Iic]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (hm measurableSet_Iic) (fun n => measurable_const_add _ (hcol measurable_opposite)) ?_
  exact hne.mono fun z hz => eventually_test hw ha hU hσ hk t z hz

/-- A sequence of adjacent sums whose divergences converge to the Gaussian bound. -/
theorem projMerge_sequence (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hU : IsRule w U)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hk : 0 < countEnergy k) :
    ∃ c d : ℕ → Fin K → ℝ × ℝ, (∀ n, SumAdj k (c n) (d n)) ∧
      Tendsto (fun n => hockeyStick ε (projMerge σ a U (c n)) (projMerge σ a U (d n)))
        atTop (𝓝 (deltaGauss ε (√(countEnergy k) / σ))) := by
  let μ := √(countEnergy k) / σ
  let t := -ε / μ
  have h := centres_adj w hσ hk t
  refine ⟨testCentres w k σ (t + μ/2), testCentres w k σ (t - μ/2), h, ?_⟩
  have hp := opposite_limit hw ha hU hσ hk (t + μ/2)
  have hq := opposite_limit hw ha hU hσ hk (t - μ/2)
  have hgap := ENNReal.Tendsto.sub hp (ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (Real.exp ε)) hq (Or.inr ENNReal.ofReal_ne_top))
    (Or.inl (show Curve.stdNormalCDF (t + μ/2) ≠ ∞ from measure_ne_top _ _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hgap tendsto_const_nhds
    (fun n => ?_) (fun n => projMerge_le hσ hε hk hU.1 (h n))
  exact tsub_le_iff_left.2 (apply_le_hockeyStick _ _ _ measurable_opposite)

/-- Supremum over all adjacent sums for a rank one projection in two dimensions. -/
theorem projMerge_iSup (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hU : IsRule w U)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hk : 0 < countEnergy k) :
    IsLUB {r | ∃ c d, SumAdj k c d ∧ r = hockeyStick ε (projMerge σ a U c) (projMerge σ a U d)}
      (deltaGauss ε (√(countEnergy k) / σ)) := by
  constructor
  · rintro _ ⟨c, d, h, rfl⟩
    exact projMerge_le hσ hε hk hU.1 h
  · intro r hr
    obtain ⟨c, d, h, hlim⟩ := projMerge_sequence hw ha hU hσ hε hk
    exact le_of_tendsto hlim (Eventually.of_forall fun n => hr ⟨c n, d n, h n, rfl⟩)

/-- Every smaller bound fails on a finite pair of adjacent sums. -/
theorem projMerge_gt (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hU : IsRule w U)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hk : 0 < countEnergy k)
    {r : ℝ≥0∞} (hr : r < deltaGauss ε (√(countEnergy k) / σ)) :
    ∃ c d, SumAdj k c d ∧ r < hockeyStick ε (projMerge σ a U c) (projMerge σ a U d) := by
  obtain ⟨_, ⟨c, d, h, rfl⟩, hgt, _⟩ :=
    (projMerge_iSup hw ha hU hσ hε hk).exists_between hr
  exact ⟨c, d, h, hgt⟩

private lemma single_count (hK : 0 < K) :
    countEnergy (fun i : Fin K => if i.val = 0 then 1 else 0) = 1 := by
  unfold countEnergy
  rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
  · simp
  · intro i _ hi
    have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [h]
  · simp

/-- One changed record, one full batch at every hospital, equal public weights.
For each fixed positive constant the printed variance fails for every sufficiently large K. -/
theorem fedgsa_no_constant {C₀ ε δ : ℝ} (hC : 0 < C₀) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ U, IsRule (fun _ : Fin K => 1 / (K : ℝ)) U →
      ¬ DP (SumAdj (fun i : Fin K => if i.val = 0 then 1 else 0))
        (Curve.approx ε (ENNReal.ofReal δ))
        (projMerge √(fedaskVar C₀ ε δ 1 1 1 1 K) (fun _ => 1 / (K : ℝ)) U) := by
  let b := C₀ * Real.log (2 / δ)^2 / ε^2
  have hl : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).2 (by linarith))
  have hb : 0 < b := by unfold b; positivity
  have ht : Tendsto (fun K : ℕ => √(K : ℝ) / √b) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_gdpProfile_atTop ε).comp ht).eventually_const_lt
    (ENNReal.ofReal_lt_one.2 hδ'))
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro K hK U hU hdp
  have hpos : 0 < K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hpos
  have hv : fedaskVar C₀ ε δ 1 1 1 1 K = b / K := by
    simp only [fedaskVar, Nat.cast_one, one_mul, mul_one, b, sq, div_div, ← mul_div_assoc]
  have hσ : 0 < √(fedaskVar C₀ ε δ 1 1 1 1 K) := by rw [hv]; positivity
  have hw : ∀ _ : Fin K, 0 < 1 / (K : ℝ) := fun _ => by positivity
  have hk := single_count hpos
  have hgt : ENNReal.ofReal δ < gdpProfile ε (√(K : ℝ) / √b) := hN K (by omega)
  rw [gdpProfile_of_pos (by positivity : 0 < √(K : ℝ) / √b)] at hgt
  obtain ⟨c, d, h, he⟩ := projMerge_gt hw hw hU hσ hε.le (zero_lt_one.trans_eq hk.symm)
    (r := ENNReal.ofReal δ) (by
      rw [hk, Real.sqrt_one, hv, Real.sqrt_div hb.le, div_div_eq_mul_div, one_mul]
      exact hgt)
  exact he.not_ge (hockeyStick_le_iff.2 (dp_iff.1 hdp d c (adj_flip h)))

/-- Comparison with the arithmetic mean, including zero counts. -/
theorem count_comparison (k : Fin K → ℕ) :
    (∑ i, (k i : ℝ))^2 ≤ K * countEnergy k ∧
      ((∑ i, (k i : ℝ))^2 = K * countEnergy k ↔ ∀ i j, k i = k j) := by
  have h : ∑ i, ∑ j, ((k i : ℝ) - k j)^2 =
      2 * (K * countEnergy k - (∑ i, (k i : ℝ))^2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      countEnergy]
    ring
  have hp (i : Fin K) : 0 ≤ ∑ j, ((k i : ℝ) - k j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i], ?_⟩
  constructor
  · intro he i j
    rw [he, sub_self, mul_zero] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).1 h i (Finset.mem_univ i)
    have hij := (Finset.sum_sq_eq_zero_iff _ _).1 hi j (Finset.mem_univ j)
    exact_mod_cast sub_eq_zero.1 hij
  · intro he
    have hz : ∑ i, ∑ j, ((k i : ℝ) - k j)^2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [he i j, sub_self, zero_pow two_ne_zero]
    linarith

end
end DPLean.ProjectedMerge
