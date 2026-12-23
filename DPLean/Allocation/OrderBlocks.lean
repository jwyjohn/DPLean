import DPLean.Allocation.OrderThreshold

/-!
# Random allocation with several participations, for real Rényi orders `α ≥ 3/2`

In each epoch an example takes part in a uniform set of `k` of the `T` steps. The noise is Gaussian.

* `uniform_moment_le_coloring`: color the `T` steps with `k` colors, and use each color at least once. The moment of random allocation is at
  most the moment of the independent sampler with the rate `1 / m` for a step, where `m` is the number of steps with the same color.
* `uniform_moment_le_of_dvd`: if `k` divides `T`, all colors can have the same size `T / k`. So random allocation is at most Poisson
  sampling at the same rate `k / T`, for each real order `α ≥ 3/2` and each number of epochs.
* `uniform_two_sided_of_dvd`: the same for the worse of the two directions of random allocation.

The reduction to `k` groups is known (Feldman and Shenfeld, arXiv 2502.08202, Lemma 3.2): a random partition of the steps into `k` groups, and
one uniform step in each group, give a uniform set of `k` steps. The function `x ^ α` is convex, so the mean over the partitions is
outside. For one group use `ballsInBins_moment_le`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

/-! ### The step ratio -/

private lemma stepRatio_pos' (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma measurable_stepRatio' (a : ℝ) : Measurable (stepRatio a) := by unfold stepRatio; fun_prop

private lemma memLp_stepRatio' (a : ℝ) {r : ℝ} (hr : 0 < r) :
    MemLp (stepRatio a) (ENNReal.ofReal r) (gaussianReal 0 1) := by
  rw [← integrable_norm_rpow_iff (measurable_stepRatio' a).aestronglyMeasurable (by simpa using hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  have h : ∀ z, ‖stepRatio a z‖ ^ r = Real.exp (-(r * a ^ 2 / 2)) * Real.exp (r * a * z) := fun z => by
    rw [Real.norm_of_nonneg (stepRatio_pos' a z).le, stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp only [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

/-! ### The mean over the permutations -/

/-- The mean over the images of one set under all permutations is the mean over all sets of the same size. -/
private lemma sum_perm_map (F : Finset ι → ℝ) {k : ℕ} {S : Finset ι} (hS : #S = k) :
    ((Fintype.card ι).choose k : ℝ) * ∑ σ : Equiv.Perm ι, F (S.map σ.toEmbedding)
      = (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ R ∈ powersetCard k univ, F R := by
  -- the sum is the same for each set of the size `k`
  have h1 : ∀ R ∈ powersetCard k (univ : Finset ι),
      ∑ σ : Equiv.Perm ι, F (R.map σ.toEmbedding) = ∑ σ : Equiv.Perm ι, F (S.map σ.toEmbedding) := by
    intro R hR
    have hc : #S = #R := hS.trans (mem_powersetCard.1 hR).2.symm
    set τ : Equiv.Perm ι := (Finset.equivOfCardEq hc).extendSubtype with hτ
    have hm : S.map τ.toEmbedding = R := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_map, hc])
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact Equiv.extendSubtype_mem _ y hy
    rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm ι => F (S.map σ.toEmbedding)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hm, Finset.map_map]
    rfl
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at h2
  rw [← h2]
  -- a permutation permutes the sets of the size `k`
  have h3 : ∀ σ : Equiv.Perm ι, ∑ R ∈ powersetCard k (univ : Finset ι), F (R.map σ.toEmbedding)
      = ∑ R ∈ powersetCard k univ, F R := by
    intro σ
    refine Finset.sum_bij' (fun R _ => R.map σ.toEmbedding) (fun R _ => R.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
    · intro R hR; simpa [mem_powersetCard] using hR
    · intro R hR; simpa [mem_powersetCard] using hR
    · intro R _; ext x; simp
    · intro R _; ext x; simp
    · intro R _; rfl
  rw [Finset.sum_congr rfl fun σ _ => h3 σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mean of the steps with the color `b`. -/
private noncomputable def groupMean (c : ι → β) (f : ι → ℝ) (b : β) : ℝ :=
  1 / (Fintype.card {i // c i = b} : ℝ) * ∑ i : {i // c i = b}, f i

/-- A random partition into `k` groups and one uniform step in each group give a uniform set of `k` steps. -/
private lemma samplerLR_eq_mean {c : ι → β} (hc : Function.Surjective c) (ξ : ℝ → ℝ) (z : ι → ℝ) :
    samplerLR (uniformSampler ι (Fintype.card β)) (fun _ : ι => ξ) z
      = ∑ σ : Equiv.Perm ι, 1 / (Fintype.card (Equiv.Perm ι) : ℝ) * ∏ b, groupMean c (fun i => ξ (z (σ i))) b := by
  have hne : ∀ b, Nonempty {i // c i = b} := fun b => let ⟨i, hi⟩ := hc b; ⟨⟨i, hi⟩⟩
  have hm : ∀ b, (Fintype.card {i // c i = b} : ℝ) ≠ 0 := fun b => Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hP : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hC : ((Fintype.card ι).choose (Fintype.card β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Fintype.card_le_of_surjective c hc)).ne'
  set F : Finset ι → ℝ := fun S => ∏ i ∈ S, ξ (z i) with hF
  -- a section gives a set of `k` steps
  have hinj : ∀ s : ∀ b, {i // c i = b}, Function.Injective fun b => (s b : ι) := fun s b b' h => by
    rw [← (s b).2, ← (s b').2]; exact congrArg c h
  have h1 : ∀ s : ∀ b, {i // c i = b}, ∑ σ : Equiv.Perm ι, ∏ b, ξ (z (σ (s b)))
      = (Fintype.card (Equiv.Perm ι) : ℝ) * (((Fintype.card ι).choose (Fintype.card β) : ℝ)⁻¹
          * ∑ R ∈ powersetCard (Fintype.card β) univ, F R) := by
    intro s
    have h := sum_perm_map F (S := univ.map ⟨_, hinj s⟩) (k := Fintype.card β) (by simp)
    have h' : ∀ σ : Equiv.Perm ι, F ((univ.map ⟨_, hinj s⟩).map σ.toEmbedding) = ∏ b, ξ (z (σ (s b))) := fun σ => by
      simp [hF, Finset.prod_map]
    simp only [h'] at h
    rw [mul_left_comm, ← h, inv_mul_cancel_left₀ hC]
  have h2 : ∀ σ : Equiv.Perm ι, ∏ b, groupMean c (fun i => ξ (z (σ i))) b
      = (∏ b, 1 / (Fintype.card {i // c i = b} : ℝ)) * ∑ s : ∀ b, {i // c i = b}, ∏ b, ξ (z (σ (s b))) := fun σ => by
    unfold groupMean
    rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  rw [samplerLR, sum_uniformSampler_mul]
  simp only [h2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod]
  have h3 : (∏ b, 1 / (Fintype.card {i // c i = b} : ℝ)) * ∏ b, (Fintype.card {i // c i = b} : ℝ) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun b _ => one_div_mul_cancel (hm b)
  rw [← mul_assoc (∏ b, 1 / (Fintype.card {i // c i = b} : ℝ)), h3, one_mul, ← mul_assoc, one_div_mul_cancel hP, one_mul]

/-! ### The groups are independent -/

omit [DecidableEq ι] in
/-- New names for the coordinates do not change the law. -/
private lemma measurePreserving_reindex {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) :
    MeasurePreserving (fun (z : ι → ℝ) i => z (e i)) (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun _ : ι' => gaussianReal 0 1) := by
  have hm : Measurable fun (z : ι → ℝ) i => z (e i) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h1 : (fun (z : ι → ℝ) i => z (e i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => s (e.symm i) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h i => by simpa using h (e i)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), h1, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => gaussianReal 0 1 (s i)

omit [DecidableEq ι] in
/-- The groups of the coordinates are independent. -/
private lemma measurePreserving_groups (c : ι → β) :
    MeasurePreserving (fun (z : ι → ℝ) (b : β) (i : {i // c i = b}) => z i) (Measure.pi fun _ : ι => gaussianReal 0 1)
      (Measure.pi fun b : β => Measure.pi fun _ : {i // c i = b} => gaussianReal 0 1) := by
  have h1 := measurePreserving_reindex (Equiv.sigmaFiberEquiv c)
  have h := Measure.infinitePi_map_piCurry (fun (b : β) (_ : {i // c i = b}) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  have h2 : MeasurePreserving (MeasurableEquiv.piCurry fun (b : β) (_ : {i // c i = b}) => ℝ)
      (Measure.pi fun _ : (b : β) × {i // c i = b} => gaussianReal 0 1)
      (Measure.pi fun b : β => Measure.pi fun _ : {i // c i = b} => gaussianReal 0 1) := ⟨by fun_prop, h⟩
  exact h2.comp h1

/-! ### One group -/

omit [DecidableEq ι] in
private lemma integrable_mean_rpow (a : ℝ) {w : ℝ} (hw : 0 ≤ w) {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : ι → ℝ => (w * ∑ i, stepRatio a (y i)) ^ α) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine integrable_rpow_of_memLp
    (fun y => mul_nonneg hw (Finset.sum_nonneg fun i _ => (stepRatio_pos' a _).le)) hα (MemLp.const_mul ?_ w)
  exact memLp_finsetSum univ fun i _ =>
    (memLp_stepRatio' a hα).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

omit [DecidableEq ι] in
/-- The likelihood ratio of one uniform step is the mean of the step ratios. -/
private lemma samplerLR_uniform_one (ξ : ℝ → ℝ) (z : ι → ℝ) :
    samplerLR (uniformSampler ι 1) (fun _ : ι => ξ) z = 1 / (Fintype.card ι : ℝ) * ∑ i, ξ (z i) := by
  rw [samplerLR, sum_uniformSampler_mul, Finset.powersetCard_one, Finset.sum_map]
  simp

/-! ### The epochs -/

/-- The likelihood ratio of independent epochs is a product. -/
theorem samplerLR_block (π : Finset ι → ℝ) (ξ : ℝ → ℝ) (x : κ × ι → ℝ) :
    samplerLR (blockSampler fun _ : κ => π) (fun _ : κ × ι => ξ) x
      = ∏ e, samplerLR π (fun _ : ι => ξ) fun i => x (e, i) := by
  rw [samplerLR, sum_blockSampler_mul]
  have h1 : ∀ s : κ → Finset ι, ∏ y ∈ (epochEquiv κ ι).symm s, ξ (x y) = ∏ e, ∏ i ∈ s e, ξ (x (e, i)) := by
    intro s
    have h2 : (epochEquiv κ ι).symm s = univ.filter fun y : κ × ι => y.2 ∈ s y.1 := rfl
    rw [h2, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun e _ => by simp
  simp only [h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun e S => π S * ∏ i ∈ S, ξ (x (e, i))]
  rfl

omit [DecidableEq ι] in
private lemma measurable_samplerLR (π : Finset ι → ℝ) (a : ℝ) :
    Measurable fun z : ι → ℝ => samplerLR π (fun _ : ι => stepRatio a) z := by
  unfold samplerLR
  exact Finset.measurable_sum _ fun S _ => (Finset.measurable_prod _ fun i _ =>
    (measurable_stepRatio' a).comp (measurable_pi_apply i)).const_mul _

omit [DecidableEq ι] in
private lemma samplerLR_nonneg' {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a : ℝ) (z : ι → ℝ) :
    0 ≤ samplerLR π (fun _ : ι => stepRatio a) z :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (Finset.prod_nonneg fun _ _ => (stepRatio_pos' a _).le)

/-- The moment of independent epochs is a power of the moment of one epoch. -/
theorem samplerMoment_block {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (a α : ℝ) :
    samplerMoment (blockSampler fun _ : κ => π) a α
      = (∫ z, samplerLR π (fun _ : ι => stepRatio a) z ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ Fintype.card κ := by
  have h := Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  have hg := (measurable_samplerLR π a).pow_const α
  have hm : Measurable fun y : κ → ι → ℝ => ∏ e, samplerLR π (fun _ : ι => stepRatio a) (y e) ^ α :=
    Finset.measurable_prod _ fun e _ => hg.comp (measurable_pi_apply e)
  rw [← integral_fintype_prod_eq_pow (ι := κ) fun z => samplerLR π (fun _ : ι => stepRatio a) z ^ α, ← h,
    integral_map (by fun_prop) hm.aestronglyMeasurable, samplerMoment]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [samplerLR_block, ← Real.finsetProd_rpow _ _ fun e _ => samplerLR_nonneg' hπ a _]
  rfl

/-- The moment of Poisson sampling with one rate, for one epoch. -/
private lemma integral_poisson_rpow {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a α : ℝ) :
    ∫ z, samplerLR (poissonSampler fun _ : ι => r) (fun _ : ι => stepRatio a) z ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∏ _i : ι, ∫ z, (1 + r * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1) := by
  rw [← integral_fintype_prod_eq_prod fun (_ : ι) z => (1 + r * (stepRatio a z - 1)) ^ α]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.finsetProd_rpow _ _ fun i _ => by nlinarith [mul_nonneg h0 (stepRatio_pos' a (x i)).le]]
  congr 1
  have h := Fintype.prod_add (fun i => r * stepRatio a (x i)) fun _ : ι => 1 - r
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, r * stepRatio a (x i)) * ∏ i ∈ Sᶜ, (1 - r) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by rw [← h]; exact Finset.prod_congr rfl fun i _ => by ring

/-- The moment of Poisson sampling with one rate, for all epochs. -/
private lemma samplerMoment_poisson' {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a α : ℝ) :
    samplerMoment (poissonSampler fun _ : κ × ι => r) a α
      = (∏ _i : ι, ∫ z, (1 + r * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1)) ^ Fintype.card κ := by
  rw [← integral_poisson_rpow h0 h1, ← samplerMoment_block (isSampler_poisson (fun _ => h0) fun _ => h1).1]
  congr 1
  exact (blockSampler_poisson fun (_ : κ) (_ : ι) => r).symm

/-- One group: one uniform step is at most Poisson sampling. -/
private lemma mean_rpow_le [Nonempty ι] (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    ∫ z, (1 / (Fintype.card ι : ℝ) * ∑ i, stepRatio a (z i)) ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∏ _i : ι, ∫ z, (1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1) := by
  have hT : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have h := ballsInBins_moment_le (κ := Unit) (ι := ι) a hα
  rw [samplerMoment_block (isSampler_uniform Fintype.card_pos).1,
    samplerMoment_poisson' (by positivity) ((div_le_one (by linarith)).2 hT)] at h
  simpa only [Fintype.card_unit, pow_one, samplerLR_uniform_one] using h

/-! ### The main statements -/

/-- **One epoch, groups of any sizes.** -/
theorem uniform_moment_le_coloring {c : ι → β} (hc : Function.Surjective c) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    ∫ z, samplerLR (uniformSampler ι (Fintype.card β)) (fun _ : ι => stepRatio a) z ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∏ i, ∫ z, (1 + 1 / (#(univ.filter fun j => c j = c i) : ℝ) * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1) := by
  -- the moment of one partition
  set N : ℝ := (Fintype.card (Equiv.Perm ι) : ℝ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hα0 : 0 < α := by linarith
  set g : ∀ b, ({i // c i = b} → ℝ) → ℝ := fun b y =>
    (1 / (Fintype.card {i // c i = b} : ℝ) * ∑ i, stepRatio a (y i)) ^ α with hg
  have hG0 : ∀ (z : ι → ℝ) b, 0 ≤ groupMean c (fun i => stepRatio a (z i)) b := fun z b =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (stepRatio_pos' a _).le)
  set L : (ι → ℝ) → ℝ := fun z => (∏ b, groupMean c (fun i => stepRatio a (z i)) b) ^ α with hL
  have hLg : L = fun z => (fun y : ∀ b, {i // c i = b} → ℝ => ∏ b, g b (y b)) fun b i => z i := by
    funext z
    exact (Real.finsetProd_rpow _ _ (fun b _ => hG0 z b) α).symm
  have hgi : Integrable (fun y : ∀ b, {i // c i = b} → ℝ => ∏ b, g b (y b))
      (Measure.pi fun b : β => Measure.pi fun _ : {i // c i = b} => gaussianReal 0 1) :=
    Integrable.fintype_prod_dep fun b => integrable_mean_rpow a (by positivity) hα0
  have hΦ := measurePreserving_groups c
  have hLi : Integrable L (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    rw [hLg]; exact hΦ.integrable_comp_of_integrable hgi
  have hLv : ∫ z, L z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∏ b, ∫ y, g b y ∂(Measure.pi fun _ : {i // c i = b} => gaussianReal 0 1) := by
    rw [← integral_fintype_prod_eq_prod, ← hΦ.map_eq,
      integral_map hΦ.measurable.aemeasurable (by rw [hΦ.map_eq]; exact hgi.aestronglyMeasurable), hLg]
  -- each permutation gives the same moment
  have hσi : ∀ σ : Equiv.Perm ι, Integrable (fun z => L fun i => z (σ i)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    fun σ => (measurePreserving_reindex σ).integrable_comp_of_integrable hLi
  have hσv : ∀ σ : Equiv.Perm ι, ∫ z, L (fun i => z (σ i)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ z, L z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := fun σ => by
    have h := measurePreserving_reindex σ
    conv_rhs => rw [← h.map_eq]
    rw [integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hLi.aestronglyMeasurable)]
  have hw : ∑ _σ : Equiv.Perm ι, 1 / N = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_one_div_cancel hN0
  calc ∫ z, samplerLR (uniformSampler ι (Fintype.card β)) (fun _ : ι => stepRatio a) z ^ α
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫ z, ∑ σ : Equiv.Perm ι, 1 / N * L (fun i => z (σ i)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => Real.rpow_nonneg (samplerLR_nonneg' (isSampler_uniform
          (Fintype.card_le_of_surjective c hc)).1 a z) _)
          (integrable_finsetSum _ fun σ _ => (hσi σ).const_mul _) (ae_of_all _ fun z => ?_)
        simp only
        rw [samplerLR_eq_mean hc]
        exact Real.rpow_arith_mean_le_arith_mean_rpow univ _ _ (fun _ _ => by positivity) hw
          (fun σ _ => Finset.prod_nonneg fun b _ => hG0 (fun i => z (σ i)) b) (by linarith)
    _ = ∏ b, ∫ y, g b y ∂(Measure.pi fun _ : {i // c i = b} => gaussianReal 0 1) := by
        rw [integral_finsetSum _ fun σ _ => (hσi σ).const_mul _]
        simp only [integral_const_mul, hσv]
        rw [← Finset.sum_mul, hw, one_mul, hLv]
    _ ≤ ∏ b, ∏ i : {i // c i = b}, ∫ z, (1 + 1 / (#(univ.filter fun j => c j = c i) : ℝ) * (stepRatio a z - 1)) ^ α
          ∂(gaussianReal 0 1) := by
        refine Finset.prod_le_prod₀ (fun b _ => integral_nonneg fun y => Real.rpow_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (stepRatio_pos' a _).le)) _) fun b _ => ?_
        have hne : Nonempty {i // c i = b} := let ⟨i, hi⟩ := hc b; ⟨⟨i, hi⟩⟩
        refine (mean_rpow_le a hα).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
        rw [i.2, Fintype.card_subtype]
    _ = _ := Fintype.prod_fiberwise c fun i =>
        ∫ z, (1 + 1 / (#(univ.filter fun j => c j = c i) : ℝ) * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1)

/-- **Random allocation is at most Poisson sampling at the same rate** if `k` divides `T`, for each real order `α ≥ 3/2`. -/
theorem uniform_moment_le_of_dvd [Nonempty ι] {k : ℕ} (hk : 1 ≤ k) (hd : k ∣ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a α := by
  obtain ⟨m, hm⟩ := hd
  have hT : 0 < Fintype.card ι := Fintype.card_pos
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hm; omega
  have hkT : k ≤ Fintype.card ι := Nat.le_of_dvd hT ⟨m, hm⟩
  have hT' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hT
  rw [samplerMoment_block (isSampler_uniform hkT).1,
    samplerMoment_poisson' (by positivity) ((div_le_one hT').2 (Nat.cast_le.2 hkT))]
  refine pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg (samplerLR_nonneg' (isSampler_uniform hkT).1 a z) _) ?_ _
  -- `k` colors, and `m` steps for each color
  set e : ι ≃ Fin k × Fin m := (Fintype.equivFinOfCardEq hm).trans finProdFinEquiv.symm with he
  have hc : Function.Surjective fun i => (e i).1 := fun b => ⟨e.symm (b, ⟨0, hm0⟩), by simp⟩
  have hf : ∀ b, #(univ.filter fun j => (e j).1 = b) = m := fun b => by
    have h1 : (univ.filter fun j => (e j).1 = b) = (({b} : Finset (Fin k)) ×ˢ (univ : Finset (Fin m))).map e.symm.toEmbedding := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm, mem_product, mem_singleton, and_true]
    rw [h1, Finset.card_map, Finset.card_product]; simp
  have h := uniform_moment_le_coloring hc a hα
  have hr : (1 : ℝ) / m = k / Fintype.card ι := by
    have h1 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
    have h2 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hm, Nat.cast_mul]; field_simp
  simpa only [Fintype.card_fin, hf, hr] using h

/-- The add direction of random allocation is at most its remove direction. -/
theorem uniform_add_moment_le [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - α)
      ≤ samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α := by
  have hπ : IsSampler (blockSampler fun _ : κ => uniformSampler ι k) := isSampler_block fun _ => isSampler_uniform hk
  set π := blockSampler fun _ : κ => uniformSampler ι k with hπd
  -- the mean of the output for the set `S` of steps
  set v : Finset (κ × ι) → EuclideanSpace ℝ (κ × ι) := fun S => WithLp.toLp 2 fun y => if y ∈ S then a else 0 with hv
  have hL : ∀ z : κ × ι → ℝ, mixLR π v (WithLp.toLp 2 z) = samplerLR π (fun _ : κ × ι => stepRatio a) z := by
    intro z
    rw [mixLR, samplerLR]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [stepRatio]
    rw [← Real.exp_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by simp [hv, hy]]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [hv, hy]; ring
  have hm : Measurable (mixLR π v) := by unfold mixLR; fun_prop
  have hmap : ∀ s : ℝ, ∫ x, mixLR π v x ^ s ∂(stdGaussian (EuclideanSpace ℝ (κ × ι))) = samplerMoment π a s := by
    intro s
    rw [← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop)) (hm.pow_const s).aestronglyMeasurable,
      samplerMoment]
    simp only [hL]
  have h := mixLR_neg_rpow_le hπ.1 hπ.2 v hα
  rwa [hmap, hmap] at h

/-- **Both directions**, if `k` divides `T`. -/
theorem uniform_two_sided_of_dvd [Nonempty ι] {k : ℕ} (hk : 1 ≤ k) (hd : k ∣ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    max (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α)
        (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - α))
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a α :=
  max_le (uniform_moment_le_of_dvd hk hd a hα)
    ((uniform_add_moment_le (Nat.le_of_dvd Fintype.card_pos hd) a (by linarith)).trans (uniform_moment_le_of_dvd hk hd a hα))

end DPLean
