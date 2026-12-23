import DPLean.Allocation.BlockInequality
import DPLean.Allocation.OrderSharp
import DPLean.Allocation.RenyiTwoSided
import DPLean.Allocation.Dominance

/-!
# The exact Rényi order for random allocation against Poisson sampling: `3/2`

In each epoch an example takes part in exactly one of `T` steps, chosen uniformly (balls-in-bins). The epochs are independent. Compare the
remove direction of the Rényi divergence of the order `α > 1` with Poisson sampling at the same rate `1 / T`. The noise is independent and
Gaussian with the standard deviation `σ`.

Che and Xu (arXiv 2609.01944) prove these facts. For integer orders `α ≥ 2` the allocation has the smaller divergence. For fixed `σ` and
fixed `α` and for all large `T`, the allocation has the larger divergence if `1 < α < 3/2`, and the smaller one if `3/2 < α < 4`. They ask
for the comparison at all real orders (a part of problem O5). Vats (Zenodo 25511848) proves the comparison for integer orders and arbitrary noise
on finite sets, and notes that at the order `3/2` both orders of the two divergences occur for general noise.

* `order_threshold`: for each `T ≥ 2` and each positive number of epochs, the divergence of the allocation is at most the divergence of Poisson
  sampling for **all** `σ > 0` **if and only if** `α ≥ 3/2`.
* `order_threshold_two_sided`: the same threshold for the worse of the two directions of balls-in-bins.
* `sum_rpow_le_prod`: the inequality for `3/2 ≤ p < 2`, for steps with different rates and noise levels. The rates have a sum of at most
  `1`. The proof adds one step at a time (`block_rpow_le`). The condition on the moments of the orders `-1/2` and `3/2` is the theorem that
  the add direction is at most the remove direction (`mixLR_neg_rpow_le`).
* `prod_lt_sum_rpow` (file `OrderSharp.lean`): for `1 < p < 3/2` the opposite strict inequality is true if the noise is large.

Here `a = 1 / σ`. The Rényi divergence is `log M / (α - 1)`, where `M` is the moment in the statements.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### One step -/

private lemma stepRatio_pos (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma continuous_stepRatio (a : ℝ) : Continuous (stepRatio a) := by unfold stepRatio; fun_prop

private lemma stepRatio_rpow (a s z : ℝ) :
    stepRatio a z ^ s = Real.exp (-(s * a ^ 2 / 2)) * Real.exp (s * a * z) := by
  rw [stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring

private lemma integrable_stepRatio_rpow (a s : ℝ) :
    Integrable (fun z => stepRatio a z ^ s) (gaussianReal 0 1) := by
  simp only [stepRatio_rpow]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

private lemma integral_stepRatio_rpow (a s : ℝ) :
    ∫ z, stepRatio a z ^ s ∂(gaussianReal 0 1) = Real.exp (a ^ 2 * (s ^ 2 - s) / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (s * a)
  simp only [mgf, id] at h
  simp only [stepRatio_rpow]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma integrable_stepRatio (a : ℝ) : Integrable (stepRatio a) (gaussianReal 0 1) := by
  simpa using integrable_stepRatio_rpow a 1

private lemma integral_stepRatio (a : ℝ) : ∫ z, stepRatio a z ∂(gaussianReal 0 1) = 1 := by
  simpa using integral_stepRatio_rpow a 1

private lemma memLp_stepRatio (a : ℝ) {r : ℝ} (hr : 0 < r) :
    MemLp (stepRatio a) (ENNReal.ofReal r) (gaussianReal 0 1) := by
  rw [← integrable_norm_rpow_iff (continuous_stepRatio a).measurable.aestronglyMeasurable (by simpa using hr)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  simpa only [Real.norm_of_nonneg (stepRatio_pos a _).le] using integrable_stepRatio_rpow a r

private lemma isOpenPos_gauss : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

/-! ### A block of steps -/

/-- The likelihood ratio of the steps in `I`, as a function on all coordinates. -/
private noncomputable def blockLR (a q : ι → ℝ) (I : Finset ι) (z : ι → ℝ) : ℝ :=
  1 + ∑ i ∈ I, q i * (stepRatio (a i) (z i) - 1)

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_blockLR (a q : ι → ℝ) (I : Finset ι) : Continuous (blockLR a q I) := by
  unfold blockLR
  exact continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (((continuous_stepRatio _).comp (continuous_apply i)).sub continuous_const))

omit [Fintype ι] [DecidableEq ι] in
private lemma blockLR_ge (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (I : Finset ι) (z : ι → ℝ) :
    1 - ∑ i ∈ I, q i ≤ blockLR a q I z := by
  unfold blockLR
  have : ∑ i ∈ I, q i * (stepRatio (a i) (z i) - 1) = ∑ i ∈ I, q i * stepRatio (a i) (z i) - ∑ i ∈ I, q i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : 0 ≤ ∑ i ∈ I, q i * stepRatio (a i) (z i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (stepRatio_pos _ _).le
  linarith

omit [DecidableEq ι] in
private lemma memLp_blockLR (a q : ι → ℝ) (I : Finset ι) {r : ℝ} (hr : 0 < r) :
    MemLp (blockLR a q I) (ENNReal.ofReal r) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h : ∀ i, MemLp (fun z : ι → ℝ => q i * (stepRatio (a i) (z i) - 1)) (ENNReal.ofReal r)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i => by
    have h1 : MemLp (fun t => q i * (stepRatio (a i) t - 1)) (ENNReal.ofReal r) (gaussianReal 0 1) :=
      ((memLp_stepRatio (a i) hr).sub (memLp_const 1)).const_mul (q i)
    exact h1.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have h2 : MemLp (fun z : ι → ℝ => ∑ i ∈ I, q i * (stepRatio (a i) (z i) - 1)) (ENNReal.ofReal r)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := memLp_finsetSum I fun i _ => h i
  have h3 : MemLp (fun _ : ι → ℝ => (1 : ℝ)) (ENNReal.ofReal r) (Measure.pi fun _ : ι => gaussianReal 0 1) := memLp_const 1
  exact h3.add h2

omit [DecidableEq ι] in
/-- All real powers of a block that is bounded below are integrable. -/
private lemma integrable_blockLR_rpow (a q : ι → ℝ) {I : Finset ι} {c : ℝ} (hc : 0 < c) (h : ∀ z, c ≤ blockLR a q I z)
    (s : ℝ) : Integrable (fun z => blockLR a q I z ^ s) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  rcases lt_or_ge 0 s with hs | hs
  · exact integrable_rpow_of_memLp (fun z => hc.le.trans (h z)) hs (memLp_blockLR a q I hs)
  · refine Integrable.mono' (integrable_const (c ^ s))
      ((continuous_blockLR a q I).measurable.pow_const s).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hc.le.trans (h z)) _)]
    exact Real.rpow_le_rpow_of_nonpos hc (h z) hs

omit [DecidableEq ι] in
private lemma integral_blockLR (a q : ι → ℝ) (I : Finset ι) :
    ∫ z, blockLR a q I z ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 := by
  have hi : ∀ i, Integrable (fun z : ι → ℝ => stepRatio (a i) (z i)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    fun i => integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (integrable_stepRatio (a i))
  have h1 : ∀ i, ∫ z : ι → ℝ, stepRatio (a i) (z i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 1 := fun i => by
    rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (continuous_stepRatio (a i)).aestronglyMeasurable,
      integral_stepRatio]
  have hi' : ∀ i ∈ I, Integrable (fun z : ι → ℝ => q i * (stepRatio (a i) (z i) - 1))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i _ => ((hi i).sub (integrable_const 1)).const_mul (q i)
  unfold blockLR
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi'), integral_finsetSum _ hi']
  have h2 : ∀ i ∈ I, ∫ z : ι → ℝ, q i * (stepRatio (a i) (z i) - 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 :=
    fun i _ => by
      rw [integral_const_mul, integral_sub (hi i) (integrable_const _), h1 i]; simp
  rw [Finset.sum_eq_zero h2]; simp

/-- The add direction of a block is at most the remove direction: a block is the likelihood ratio of a mixture of Gaussian shifts. -/
private lemma blockLR_neg_moment_le (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {I : Finset ι} (hI : ∑ i ∈ I, q i ≤ 1) {α : ℝ}
    (hα : 1 ≤ α) :
    ∫ z, blockLR a q I z ^ (1 - α) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫ z, blockLR a q I z ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  -- the weights and the shifts
  set w : Option ι → ℝ := fun o => o.elim (1 - ∑ i ∈ I, q i) fun i => if i ∈ I then q i else 0 with hw
  set v : Option ι → EuclideanSpace ℝ ι := fun o => o.elim 0 fun i => EuclideanSpace.single i (a i) with hv
  have hw0 : ∀ o, 0 ≤ w o := by
    rintro (_ | i)
    · exact sub_nonneg.2 hI
    · simp only [hw, Option.elim]; split_ifs
      exacts [hq i, le_rfl]
  have hw1 : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]; simp [hw]
  have hL : ∀ z : ι → ℝ, mixLR w v (WithLp.toLp 2 z) = blockLR a q I z := by
    intro z
    rw [mixLR, Fintype.sum_option, blockLR]
    have h1 : ∀ i, w (some i) * Real.exp (inner ℝ (v (some i)) (WithLp.toLp 2 z) - ‖v (some i)‖ ^ 2 / 2)
        = if i ∈ I then q i * stepRatio (a i) (z i) else 0 := by
      intro i
      simp only [hw, hv, Option.elim, ite_mul, zero_mul, EuclideanSpace.inner_single_left, stepRatio]
      simp
    simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, mul_sub, Finset.sum_sub_distrib]
    simp [hw, hv]; ring
  have hm : Measurable (mixLR w v) := by unfold mixLR; fun_prop
  have h := mixLR_neg_rpow_le hw0 hw1 v hα
  have hmap : ∀ s : ℝ, ∫ x, mixLR w v x ^ s ∂(stdGaussian (EuclideanSpace ℝ ι))
      = ∫ z, blockLR a q I z ^ s ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
    intro s
    rw [← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop)) (hm.pow_const s).aestronglyMeasurable]
    simp only [hL]
  rwa [hmap, hmap] at h

/-- The condition on the moments of the orders `-1/2` and `3/2`. -/
private lemma blockLR_moments (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {I : Finset ι} (hI : ∑ i ∈ I, q i ≤ 1) :
    ∫ z, blockLR a q I z ^ (-(1 / 2) : ℝ) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∫ z, blockLR a q I z ^ (3 / 2 : ℝ) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h := blockLR_neg_moment_le a hq hI (α := 3 / 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- A new independent value for the coordinate `j` does not change the law. -/
private lemma measurePreserving_update (j : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2)
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hm : Measurable (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2) := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h1 : (fun z : (ι → ℝ) × ℝ => Function.update z.1 j z.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s j Set.univ)) ×ˢ (s j) := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h'
      · simpa [Function.update_of_ne hi] using h i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), h1, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← Finset.prod_erase_mul (a := j) (s := univ) (f := fun i =>
      gaussianReal 0 1 (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The moment of a block with one more step, as an integral over a product. -/
private lemma integral_blockLR_insert (a q : ι → ℝ) {I : Finset ι} {j : ι} (hj : j ∉ I) (p : ℝ) :
    ∫ z, blockLR a q (insert j I) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ z : (ι → ℝ) × ℝ, (blockLR a q I z.1 + q j * (stepRatio (a j) z.2 - 1)) ^ p
          ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hm := measurePreserving_update (ι := ι) j
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
    (((continuous_blockLR a q _).measurable.pow_const p).aestronglyMeasurable), hm.map_eq]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : blockLR a q (insert j I) (Function.update z.1 j z.2) = blockLR a q I z.1 + q j * (stepRatio (a j) z.2 - 1) := by
    unfold blockLR
    rw [Finset.sum_insert hj, Function.update_self]
    have : ∑ i ∈ I, q i * (stepRatio (a i) (Function.update z.1 j z.2 i) - 1)
        = ∑ i ∈ I, q i * (stepRatio (a i) (z.1 i) - 1) :=
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
    rw [this]; ring
  simp only [h]

/-- One more step, weak form. -/
private lemma blockLR_insert_le (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {I : Finset ι} {j : ι} (hj : j ∉ I)
    (hI : ∑ i ∈ insert j I, q i ≤ 1) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z, blockLR a q (insert j I) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ (∫ z, blockLR a q I z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
        * ∫ z, (1 + q j * (stepRatio (a j) z - 1)) ^ p ∂(gaussianReal 0 1) := by
  rw [Finset.sum_insert hj] at hI
  have hIs : 0 ≤ ∑ i ∈ I, q i := Finset.sum_nonneg fun i _ => hq i
  rcases (hq j).eq_or_lt with h0 | h0
  · -- the step has the rate `0`
    rw [integral_blockLR_insert a q hj, ← h0]
    simp only [zero_mul, add_zero, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [integral_fun_fst fun z => blockLR a q I z ^ p]; simp
  rcases (show q j ≤ 1 by linarith).eq_or_lt with h1 | h1
  · -- the step has the rate `1`, so the other rates are `0`
    have hz : ∀ i ∈ I, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hq i).1 (by linarith)
    have hB : ∀ z, blockLR a q I z = 1 := fun z => by
      unfold blockLR; rw [Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul], add_zero]
    rw [integral_blockLR_insert a q hj]
    simp only [hB, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]
    rw [integral_fun_snd fun t => (1 + q j * (stepRatio (a j) t - 1)) ^ p]; simp
  have hB : ∀ z, q j ≤ blockLR a q I z := fun z => by linarith [blockLR_ge a hq I z]
  rw [integral_blockLR_insert a q hj]
  refine block_rpow_le (continuous_stepRatio _).measurable (continuous_blockLR a q I).measurable (stepRatio_pos _)
    (integrable_stepRatio_rpow _) (integral_stepRatio _) ?_ h0 h1 hB (integrable_blockLR_rpow a q h0 hB)
    (integral_blockLR a q I) (blockLR_moments a hq (by linarith)) hp hp2
  rw [integral_stepRatio_rpow, integral_stepRatio_rpow]
  refine le_of_eq ?_
  congr 1; ring

/-- A step ratio is not constant. -/
private lemma stepRatio_one_ne {a : ℝ} (ha : a ≠ 0) : stepRatio a 1 ≠ stepRatio a 0 := by
  intro h
  have := Real.exp_injective h
  apply ha; linarith

/-- One more step, strict form. -/
private lemma blockLR_insert_lt (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {I : Finset ι} {i j : ι} (hj : j ∉ I) (hi : i ∈ I)
    (hI : ∑ i ∈ insert j I, q i ≤ 1) (hi0 : q i * a i ≠ 0) (hj0 : q j * a j ≠ 0) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z, blockLR a q (insert j I) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      < (∫ z, blockLR a q I z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1))
        * ∫ z, (1 + q j * (stepRatio (a j) z - 1)) ^ p ∂(gaussianReal 0 1) := by
  rw [Finset.sum_insert hj] at hI
  have := isOpenPos_gauss
  have hqi : 0 < q i := (hq i).lt_of_ne' (left_ne_zero_of_mul hi0)
  have h0 : 0 < q j := (hq j).lt_of_ne' (left_ne_zero_of_mul hj0)
  have hIs : q i ≤ ∑ i ∈ I, q i := Finset.single_le_sum (fun i _ => hq i) hi
  have h1 : q j < 1 := by linarith
  have hB : ∀ z, q j ≤ blockLR a q I z := fun z => by linarith [blockLR_ge a hq I z]
  rw [integral_blockLR_insert a q hj]
  refine block_rpow_lt (continuous_stepRatio _).measurable (continuous_blockLR a q I).measurable (stepRatio_pos _)
    (integrable_stepRatio_rpow _) (integral_stepRatio _) ?_ h0 h1 hB (integrable_blockLR_rpow a q h0 hB)
    (integral_blockLR a q I) (blockLR_moments a hq (by linarith)) ?_ ?_ hp hp2
  · rw [integral_stepRatio_rpow, integral_stepRatio_rpow]
    refine le_of_eq ?_
    congr 1; ring
  · intro h
    have h2 := (continuous_stepRatio (a j)).ae_eq_iff_eq _ continuous_const |>.1 h
    exact stepRatio_one_ne (right_ne_zero_of_mul hj0) ((congrFun h2 1).trans (congrFun h2 0).symm)
  · intro h
    have h2 := (continuous_blockLR a q I).ae_eq_iff_eq _ continuous_const |>.1 h
    have h3 := (congrFun h2 (Function.update 0 i 1)).trans (congrFun h2 0).symm
    unfold blockLR at h3
    rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi] at h3
    have h4 : ∑ k ∈ I.erase i, q k * (stepRatio (a k) (Function.update (0 : ι → ℝ) i 1 k) - 1)
        = ∑ k ∈ I.erase i, q k * (stepRatio (a k) ((0 : ι → ℝ) k) - 1) :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h4, Function.update_self] at h3
    refine stepRatio_one_ne (right_ne_zero_of_mul hi0) ?_
    have h5 : q i * (stepRatio (a i) 1 - stepRatio (a i) 0) = 0 := by
      simp only [Pi.zero_apply] at h3; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hqi.ne')

omit [Fintype ι] [DecidableEq ι] in
private lemma stepFactor_nonneg (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {i : ι} (h1 : q i ≤ 1) (p : ℝ) :
    0 ≤ ∫ z, (1 + q i * (stepRatio (a i) z - 1)) ^ p ∂(gaussianReal 0 1) :=
  integral_nonneg fun z => Real.rpow_nonneg (by nlinarith [mul_nonneg (hq i) (stepRatio_pos (a i) z).le]) _

private lemma blockLR_le_prod (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2)
    (I : Finset ι) (hI : ∑ i ∈ I, q i ≤ 1) :
    ∫ z, blockLR a q I z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∏ i ∈ I, ∫ z, (1 + q i * (stepRatio (a i) z - 1)) ^ p ∂(gaussianReal 0 1) := by
  induction I using Finset.induction_on with
  | empty => simp [blockLR]
  | insert j I hj ih =>
    refine (blockLR_insert_le a hq hj hI hp hp2).trans ?_
    rw [Finset.sum_insert hj] at hI
    have hIs : 0 ≤ ∑ i ∈ I, q i := Finset.sum_nonneg fun i _ => hq i
    rw [Finset.prod_insert hj, mul_comm]
    exact mul_le_mul_of_nonneg_left (ih (by linarith [hq j])) (stepFactor_nonneg a hq (by linarith) p)

/-- **The product inequality** for `3/2 ≤ p < 2`. -/
theorem sum_rpow_le_prod (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z, (1 + ∑ i, q i * (stepRatio (a i) (z i) - 1)) ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∏ i, ∫ z, (1 + q i * (stepRatio (a i) z - 1)) ^ p ∂(gaussianReal 0 1) :=
  blockLR_le_prod a hq hp hp2 univ hq1

/-- The strict form, if at least two steps count. -/
theorem sum_rpow_lt_prod (a : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i ≤ 1) {i j : ι} (hij : i ≠ j)
    (hi : q i * a i ≠ 0) (hj : q j * a j ≠ 0) {p : ℝ} (hp : 3 / 2 ≤ p) (hp2 : p < 2) :
    ∫ z, (1 + ∑ i, q i * (stepRatio (a i) (z i) - 1)) ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      < ∏ i, ∫ z, (1 + q i * (stepRatio (a i) z - 1)) ^ p ∂(gaussianReal 0 1) := by
  -- the step `j` is the last one
  have hu : insert j (univ.erase j) = univ := Finset.insert_erase (Finset.mem_univ j)
  have h1 := blockLR_insert_lt a hq (I := univ.erase j) (i := i) (Finset.notMem_erase j _)
    (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) (by rwa [hu]) hi hj hp hp2
  rw [hu] at h1
  have hs := Finset.sum_erase_add univ q (Finset.mem_univ j)
  have hs0 : 0 ≤ ∑ i ∈ univ.erase j, q i := Finset.sum_nonneg fun i _ => hq i
  have h2 := blockLR_le_prod a hq hp hp2 (univ.erase j) (by linarith [hq j])
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  exact h1.trans_le (mul_le_mul_of_nonneg_right h2 (stepFactor_nonneg a hq (by linarith) p))

/-! ### The epochs -/

/-- The moment of the order `α` for a sampler `π` of the steps `κ × ι` and the noise `σ = 1 / a`. -/
noncomputable def samplerMoment (π : Finset (κ × ι) → ℝ) (a α : ℝ) : ℝ :=
  ∫ x, samplerLR π (fun _ : κ × ι => stepRatio a) x ^ α ∂(Measure.pi fun _ : κ × ι => gaussianReal 0 1)

/-- The likelihood ratio of balls-in-bins is a product over the epochs. -/
private lemma samplerLR_ballsInBins (ξ : ℝ → ℝ) [Nonempty ι] (x : κ × ι → ℝ) :
    samplerLR (blockSampler fun _ : κ => uniformSampler ι 1) (fun _ : κ × ι => ξ) x
      = ∏ e, (1 + ∑ i, 1 / (Fintype.card ι : ℝ) * (ξ (x (e, i)) - 1)) := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [samplerLR, sum_blockSampler_mul]
  have h1 : ∀ s : κ → Finset ι, ∏ y ∈ (epochEquiv κ ι).symm s, ξ (x y) = ∏ e, ∏ i ∈ s e, ξ (x (e, i)) := by
    intro s
    have h2 : (epochEquiv κ ι).symm s = univ.filter fun y : κ × ι => y.2 ∈ s y.1 := rfl
    rw [h2, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun e _ => by simp
  simp only [h1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun e S => uniformSampler ι 1 S * ∏ i ∈ S, ξ (x (e, i))]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sum_uniformSampler_mul, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Nat.choose_one_right, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The likelihood ratio of Poisson sampling is a product over the steps. -/
private lemma samplerLR_poisson {ι : Type*} [Fintype ι] [DecidableEq ι] (ξ : ℝ → ℝ) (r : ℝ) (x : ι → ℝ) :
    samplerLR (poissonSampler fun _ : ι => r) (fun _ : ι => ξ) x = ∏ i, (1 + r * (ξ (x i) - 1)) := by
  have h := Fintype.prod_add (fun i => r * ξ (x i)) fun _ : ι => 1 - r
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, r * ξ (x i)) * ∏ i ∈ Sᶜ, (1 - r) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by rw [← h]; exact Finset.prod_congr rfl fun i _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- The epochs are independent. -/
private lemma integral_prod_epochs {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ x : κ × ι → ℝ, ∏ e, g (fun i => x (e, i)) ∂(Measure.pi fun _ : κ × ι => gaussianReal 0 1)
      = (∫ z, g z ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ Fintype.card κ := by
  have h := Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  have hm : Measurable fun y : κ → ι → ℝ => ∏ e, g (y e) :=
    Finset.measurable_prod _ fun e _ => hg.comp (measurable_pi_apply e)
  rw [← integral_fintype_prod_eq_pow (ι := κ) g, ← h, integral_map (by fun_prop) hm.aestronglyMeasurable]
  rfl

private lemma one_div_card_mem (ι : Type*) [Fintype ι] [Nonempty ι] :
    0 ≤ 1 / (Fintype.card ι : ℝ) ∧ 1 / (Fintype.card ι : ℝ) ≤ 1 := by
  have hT : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  exact ⟨by positivity, (div_le_one (by linarith)).2 hT⟩

omit [DecidableEq ι] in
private lemma mean_nonneg [Nonempty ι] (a : ℝ) (z : ι → ℝ) :
    0 ≤ 1 + ∑ i, 1 / (Fintype.card ι : ℝ) * (stepRatio a (z i) - 1) := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := blockLR_ge (fun _ : ι => a) (q := fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => (one_div_card_mem ι).1) univ z
  have h1 : ∑ _i : ι, 1 / (Fintype.card ι : ℝ) = 1 := by simp [hT]
  rw [h1, sub_self] at h
  exact h

/-- The moment of balls-in-bins is a power of the moment of one epoch. -/
private lemma samplerMoment_ballsInBins [Nonempty ι] (a α : ℝ) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a α
      = (∫ z, (1 + ∑ i : ι, 1 / (Fintype.card ι : ℝ) * (stepRatio a (z i) - 1)) ^ α
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) ^ Fintype.card κ := by
  rw [samplerMoment, ← integral_prod_epochs]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [samplerLR_ballsInBins, ← Real.finsetProd_rpow _ _ fun e _ => mean_nonneg a fun i => x (e, i)]
  · exact ((continuous_blockLR (fun _ : ι => a) (fun _ => 1 / (Fintype.card ι : ℝ)) univ).measurable).pow_const α

/-- The moment of Poisson sampling is a power of the product over the steps of one epoch. -/
private lemma samplerMoment_poisson [Nonempty ι] (a α : ℝ) :
    samplerMoment (poissonSampler fun _ : κ × ι => 1 / (Fintype.card ι : ℝ)) a α
      = (∏ _i : ι, ∫ z, (1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a z - 1)) ^ α ∂(gaussianReal 0 1)) ^ Fintype.card κ := by
  have h0 : ∀ z, 0 ≤ 1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a z - 1) := fun z => by
    nlinarith [one_div_card_mem ι, mul_nonneg (one_div_card_mem ι).1 (stepRatio_pos a z).le]
  rw [samplerMoment]
  calc _ = ∫ x : κ × ι → ℝ, ∏ y, (1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a (x y) - 1)) ^ α
          ∂(Measure.pi fun _ : κ × ι => gaussianReal 0 1) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [samplerLR_poisson, ← Real.finsetProd_rpow _ _ fun y _ => h0 (x y)]
    _ = _ := by
        rw [integral_fintype_prod_eq_pow (ι := κ × ι) fun z => (1 + 1 / (Fintype.card ι : ℝ) * (stepRatio a z - 1)) ^ α,
          Finset.prod_const, Finset.card_univ, ← pow_mul, Fintype.card_prod, mul_comm]

/-- **Balls-in-bins in each epoch**, for each real order `α ≥ 3/2`. -/
theorem ballsInBins_moment_le [Nonempty ι] (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a α
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => 1 / (Fintype.card ι : ℝ)) a α := by
  have hc := one_div_card_mem ι
  rcases lt_or_ge α 2 with h2 | h2
  · have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [samplerMoment_ballsInBins, samplerMoment_poisson]
    refine pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg (mean_nonneg a z) _) ?_ _
    exact sum_rpow_le_prod (fun _ => a) (q := fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => hc.1) (by simp [hT]) hα h2
  · have h := blocks_le_poisson (κ := κ) (ι := ι) (k := 1) Fintype.card_pos
    rw [Nat.cast_one] at h
    exact integral_samplerLR_rpow_le (fun _ => (continuous_stepRatio a).measurable) (fun _ z => (stepRatio_pos a z).le)
      (fun _ => integral_stepRatio a) (isSampler_block fun _ => isSampler_uniform Fintype.card_pos).1
      (isSampler_poisson (fun _ => hc.1) fun _ => hc.2).1 h h2 fun _ => memLp_stepRatio a (by linarith)

/-- The add direction of balls-in-bins is at most its remove direction. -/
theorem ballsInBins_add_moment_le [Nonempty ι] (a : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a (1 - α)
      ≤ samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a α := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [samplerMoment_ballsInBins, samplerMoment_ballsInBins]
  refine pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg (mean_nonneg a z) _) ?_ _
  exact blockLR_neg_moment_le (fun _ => a) (q := fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => (one_div_card_mem ι).1) (I := univ)
    (by simp [hT]) hα

/-- **The exact threshold is `3/2`**, for each number `T ≥ 2` of steps and each number of epochs. -/
theorem order_threshold [Nonempty κ] (hT : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 1 < α) :
    (∀ a : ℝ, 0 < a → samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a α
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => 1 / (Fintype.card ι : ℝ)) a α) ↔ 3 / 2 ≤ α := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun h => ?_, fun h a _ => ballsInBins_moment_le a h⟩
  by_contra! hlt
  obtain ⟨a, ha, h1⟩ := prod_lt_sum_rpow (ι := ι) hT hα hlt
  have h2 := h a ha
  rw [samplerMoment_ballsInBins, samplerMoment_poisson] at h2
  refine h2.not_gt (pow_lt_pow_left₀ (h1 a ha le_rfl) (Finset.prod_nonneg fun i _ => ?_) Fintype.card_ne_zero)
  exact stepFactor_nonneg (fun _ : ι => a) (q := fun _ => 1 / (Fintype.card ι : ℝ)) (fun _ => (one_div_card_mem ι).1)
    (i := i) (one_div_card_mem ι).2 α

/-- **The exact threshold for both directions.** The worse direction of balls-in-bins is at most the remove direction of Poisson sampling
for all `σ > 0` if and only if `α ≥ 3/2`. The moment of the add direction has the order `1 - α` under the same null law. -/
theorem order_threshold_two_sided [Nonempty κ] (hT : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 1 < α) :
    (∀ a : ℝ, 0 < a → max (samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a α)
        (samplerMoment (blockSampler fun _ : κ => uniformSampler ι 1) a (1 - α))
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => 1 / (Fintype.card ι : ℝ)) a α) ↔ 3 / 2 ≤ α := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [← order_threshold (κ := κ) hT hα]
  refine forall₂_congr fun a _ => ?_
  rw [max_eq_left (ballsInBins_add_moment_le a hα.le)]

end DPLean
