import DPLean.Allocation.NegAssoc
import DPLean.Allocation.OrderLargeK

/-!
# Three moment comparisons with independent Bernoulli sampling

Each right side is the remove moment for independent sampling with the same
coordinate inclusion probabilities. Reference outputs have a product law.

* `samplerLR_neg_rpow_le_prod` bounds the add moment for a probability sampler
  satisfying `StrongNegDep`, with a fixed Gaussian shift per coordinate and
  real order `p ≥ 3/2`.
* `negAssoc_rpow_le` bounds the remove moment for independent epochs of
  negatively associated probability samplers at real order `α ≥ 2`. Each
  coordinate may have its own nonnegative likelihood ratio of mean one and
  finite moment of order α. This covers the independent coordinate remove
  comparison in the setting of problem O4 of arXiv 2609.01944.
* `uniform_rpow_le_of_order` bounds the remove moment for independent epochs
  of uniform allocation of k out of T steps. The step likelihood ratios are
  identically distributed, nonnegative and of mean one, with finite moment
  of order p. The order satisfies `p ≥ 2` or both `p > 1` and
  `p (p - 1) k (T - k) / T ≥ 2`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- For a probability sampler satisfying `StrongNegDep` and independent Gaussian
steps with fixed shifts `a i`, the add moment at real order `p ≥ 3/2` is at most
the remove moment of independent sampling with rates `incl π i`. -/
theorem samplerLR_neg_rpow_le_prod {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) (a : ι → ℝ) {p : ℝ} (hp : 3 / 2 ≤ p) :
    (∫ z, samplerLR π (fun i => stepRatio (a i)) z ^ (1 - p) ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
      ≤ ∏ i, stepMoment (a i) p (incl π i) := by
  let v : Finset ι → EuclideanSpace ℝ ι := fun S => WithLp.toLp 2 fun y => if y ∈ S then a y else 0
  have hz : ∀ z : ι → ℝ, mixLR π v (WithLp.toLp 2 z) = samplerLR π (fun i => stepRatio (a i)) z := by
    intro z
    rw [mixLR, samplerLR]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [stepRatio]
    rw [← Real.exp_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by simp [v, hy]]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [v, hy]
    ring
  have hm : Measurable (mixLR π v) := by unfold mixLR; fun_prop
  have hmap : ∀ s : ℝ, (∫ x, mixLR π v x ^ s ∂(stdGaussian (EuclideanSpace ℝ ι)))
      = ∫ z, samplerLR π (fun i => stepRatio (a i)) z ^ s ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro s
    rw [← map_pi_eq_stdGaussian,
        integral_map (Measurable.aemeasurable (by fun_prop)) (hm.pow_const s).aestronglyMeasurable]
    simp only [hz]
  refine le_trans ?_ (samplerLR_rpow_le_prod hp h hs a)
  rw [← hmap, ← hmap]
  exact mixLR_neg_rpow_le hs.1 hs.2 v (by linarith)

/-- For independent epochs with negatively associated probability samplers,
the remove moment at real order `α ≥ 2` is at most the matched Poisson remove
moment. Outputs are independent under the reference law and conditionally
independent given the sampled sets. Each step may use a different measurable
nonnegative likelihood ratio of mean one and finite moment of order α. -/
theorem negAssoc_rpow_le {Ω : κ × ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {ξ : ∀ i, Ω i → ℝ} {π : κ → Finset ι → ℝ} (h : ∀ e, NegAssoc (π e)) (hs : ∀ e, IsSampler (π e)) (hm : ∀ i, Measurable (ξ i))
    (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1) {α : ℝ} (hα : 2 ≤ α) (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal α) (Q i)) :
    (∫ z, samplerLR (blockSampler π) ξ z ^ α ∂(Measure.pi Q))
      ≤ ∫ z, samplerLR (poissonSampler fun y : κ × ι => incl (π y.1) y.2) ξ z ^ α ∂(Measure.pi Q) := by
  have hq : ∀ e, IsSampler (poissonSampler (incl (π e))) := fun e =>
    isSampler_poisson (fun i => (incl_mem_Icc (hs e) i).1) fun i => (incl_mem_Icc (hs e) i).2
  have hU : IsSampler (blockSampler π) := isSampler_block hs
  have hP : IsSampler (poissonSampler fun y : κ × ι => incl (π y.1) y.2) :=
    isSampler_poisson (fun y => (incl_mem_Icc (hs y.1) y.2).1) fun y => (incl_mem_Icc (hs y.1) y.2).2
  have hle := SupermodularLE.block hs hq fun e => (h e).le_poisson (hs e)
  rw [blockSampler_poisson fun e => incl (π e)] at hle
  generalize (poissonSampler fun y : κ × ι => incl (π y.1) y.2) = P at hP hle ⊢
  generalize blockSampler π = U at hU hle ⊢
  exact integral_samplerLR_rpow_le hm h0 h1 hU.1 hP.1 hle hα hL

/-- For any finite number of independent epochs, uniform allocation of k out of
T steps has remove moment at most the Poisson remove moment at rate `k / T`.
Under the reference product law each step uses the same measurable nonnegative
likelihood ratio of mean one and finite moment of order p. Assume `p ≥ 2` or
both `p > 1` and `p (p - 1) k (T - k) / T ≥ 2`. -/
theorem uniform_rpow_le_of_order [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hm : Measurable ξ) (h0 : ∀ x, 0 ≤ ξ x) (h1 : ∫ x, ξ x ∂μ = 1) {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ} (hp1 : 1 < p)
    (hp : Integrable (fun x => ξ x ^ p) μ)
    (hv : 2 ≤ p ∨ 2 ≤ p * (p - 1) * ((k : ℝ) * (Fintype.card ι - k) / Fintype.card ι)) :
    ∫ z, samplerLR (blockSampler fun _ : κ => uniformSampler ι k) (fun _ : κ × ι => ξ) z ^ p ∂(Measure.pi fun _ : κ × ι => μ)
      ≤ ∫ z, samplerLR (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) (fun _ : κ × ι => ξ) z ^ p
          ∂(Measure.pi fun _ : κ × ι => μ) := by
  rcases le_or_gt 2 p with h2 | h2
  · have hU : IsSampler (blockSampler fun _ : κ => uniformSampler ι k) := isSampler_block fun _ => isSampler_uniform hk
    have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have hP : IsSampler (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) :=
      isSampler_poisson (fun _ => by positivity) fun _ => (div_le_one hT).2 (Nat.cast_le.2 hk)
    have hle := blocks_le_poisson (κ := κ) (ι := ι) hk
    have hL : MemLp ξ (ENNReal.ofReal p) μ := by
      refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simpa using by linarith) ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal (by linarith)]
      simpa only [Real.norm_of_nonneg (h0 _)] using hp
    exact integral_samplerLR_rpow_le (fun _ => hm) (fun _ => h0) (fun _ => h1) hU.1 hP.1 hle h2 fun _ => hL
  · exact uniform_block_rpow_le_of_large hm h0 h1 hk hp1 h2.le hp (hv.resolve_left (not_le.2 h2))

end DPLean
