import DPLean.Core.Sampling
import DPLean.Core.GaussianTight
import DPLean.Paper.Result2Tight

/-!
# Group privacy when the records are sampled (example-level sampling)

Sources:

* A. Ganesh, "Tight Group-Level DP Guarantees for DP-SGD with Sampling via Mixture of
  Gaussians Mechanisms", arXiv 2401.10294 (2024), Theorem 3.1.
* Z. Charles, A. Ganesh, R. McKenna, H. B. McMahan, et al., "Fine-Tuning Large Language
  Models with User-Level Differential Privacy", arXiv 2407.07737, Theorem 1.
* J. Schuchardt, M. Stoian, A. Kosmala, S. Günnemann, "Unified Mechanism-Specific
  Amplification by Subsampling and Group Privacy Amplification", NeurIPS 2024,
  Theorems 3.7 and 3.8.
* Jiang et al., group privacy with subsampling, PVLDB 2025, Theorem 4.1.

Setting. The protected unit is a group (a user) with `k` records. Each record is in the
batch with probability `q`, independently of the others (Poisson sampling of records).
The batch is a mask `m : ι → Bool` drawn from `bernoulliMask ι q`. One DP-SGD step
releases the sum of the clipped vectors `clip C (x i)` of the sampled records, plus
isotropic Gaussian noise `N(0, σ² I)`.

The number of sampled records of the group is binomial `Bin(k, q)`. If `j` records of
the group are sampled, the two batch sums differ by at most `j C` (zero-out) or `2 j C`
(replace).

What this file proves.

1. `lintegral_mask_card` (E1): the count of sampled records of a group of `k` records has
   the law `Bin(k, q)`.
2. `Indist.group_sampled` (E2): **joint convexity.** If the two mechanisms are
   `(ε, δ j)`-close on each mask with `j` sampled records of the group, then the sampled
   mechanisms are `(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ j)`-close.
3. `groupSampledStep_zeroOut`, `groupSampledStep_replace` (E3): the Gaussian instance.
   The bound is `Σ_j C(k, j) q^j (1 - q)^(k - j) δ_Gauss(ε; j C / σ)` (zero-out) and the
   same with `2 j C / σ` (replace). This is the hockey-stick (`(ε, δ)`) form of the
   Rényi bound of Jiang et al., Theorem 4.1: both bounds come from joint convexity over
   the binomial count. It is an UPPER bound on the least valid `δ`. It needs `q ≤ 1`,
   `ε ≥ 0`, `C ≥ 0`, `σ > 0` and a fixed finite group `A` with `k` records. The data sets
   agree outside `A`. `groupSampledStep_zeroOut` needs `x' i = 0` for EVERY `i ∈ A`. So it
   is whole-group removal against a zero-padded data set. This is narrower than the
   coordinatewise zero-out relation of the library.
4. `groupSampledStep_ganesh`, `groupSampledStep_ganesh_real` (E4): the scalar instance.
   Every record of the group holds `C • e` (a unit vector `e`) in the first data set,
   and all other values are `0`. Then the two sampled outputs are EXACTLY Ganesh's pair
   for ONE step: `N(0, σ²)` and the binomial mixture
   `Σ_j C(k, j) q^j (1 - q)^(k - j) N(j C, σ²)`. So each valid privacy guarantee for this
   training step must hold for Ganesh's pair. (In the papers the pair is the `T`-fold
   product, with add/remove adjacency and unit sensitivity. To get unit sensitivity,
   divide by `C`; this needs `C > 0` and changes the noise standard deviation to
   `σ / C`. Charles et al. use the symmetric hockey-stick divergence.)
5. `ganesh_sandwich` (E5): for this instance, the least valid `δ` at `ε` is at most the
   binomial sum of E3. Each half-line event `[t, ∞)` gives a necessary condition on a
   valid `δ` (in the add direction `Q S ≤ e^ε P S + δ`, where `P` is the all-zero Gaussian
   and `Q` is the mixture). Any larger `δ` stays valid. The file does not claim that the
   two bounds are equal. There can be a gap between them.
6. `group_sampled_compose` (E6): two adaptive steps compose by the basic `(ε, δ)` law.

What this file does NOT prove. Ganesh's main theorem says that the mixture-of-Gaussians
pair DOMINATES every instance (every data set pair and every clipped gradient) in the
add/remove sampling model. That direction is the hard part of Theorem 3.1 of Ganesh and
of Theorem 1 of Charles et al. It is not proved here: no universal dominance is proved.
Here the pair is only shown to be one instance of one step (so it gives a lower bound),
and the upper bound is the weaker joint-convexity bound. The `T`-fold product is not
formalized. The missing dominance statement is about the add/remove model. It does not
cover unrestricted replacement.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-! ### E1. The count law of the mask -/

section Count

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One coordinate split of an integral over the mask: the bit of `a` is `false` with
probability `1 - q` and `true` with probability `q`. -/
private lemma lintegral_mask_split {q : ℝ≥0∞} (hq : q ≤ 1) (a : U)
    (G : (U → Bool) → ℝ≥0∞) :
    ∫⁻ m, G m ∂(bernoulliMask U q) =
      (1 - q) * ∫⁻ m, G (Function.update m a false) ∂(bernoulliMask U q) +
        q * ∫⁻ m, G (Function.update m a true) ∂(bernoulliMask U q) := by
  conv_lhs => rw [bernoulliMask_eq_mix hq a]
  rw [mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    bernoulliMaskSet, bernoulliMaskSet, lintegral_map .of_discrete .of_discrete,
    lintegral_map .of_discrete .of_discrete]
  rfl

/-- The count law as a sum over the subsets of `A`. -/
private lemma lintegral_mask_powerset {q : ℝ≥0∞} (hq : q ≤ 1) (A : Finset U) :
    ∀ g : ℕ → ℝ≥0∞, ∫⁻ m, g ((A.filter fun u => m u = true).card) ∂(bernoulliMask U q) =
      ∑ S ∈ A.powerset, q ^ S.card * (1 - q) ^ (A.card - S.card) * g S.card := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  induction A using Finset.induction_on with
  | empty => intro g; simp
  | insert a A ha ih =>
    intro g
    rw [lintegral_mask_split hq a]
    -- The count after forcing the bit of `a`.
    have hc : ∀ (m : U → Bool) (b : Bool),
        ((insert a A).filter fun u => Function.update m a b u = true).card =
          (A.filter fun u => m u = true).card + (if b then 1 else 0) := by
      intro m b
      have hA : (A.filter fun u => Function.update m a b u = true) =
          A.filter fun u => m u = true := by
        refine Finset.filter_congr fun u hu => ?_
        rw [Function.update_of_ne (by rintro rfl; exact ha hu)]
      rw [Finset.filter_insert, Function.update_self]
      cases b
      · simp [hA]
      · simp only [ite_true, hA]
        rw [Finset.card_insert_of_notMem (by simp [ha])]
    simp_rw [hc]
    simp only [Bool.false_eq_true, ite_false, add_zero, ite_true]
    rw [ih g, ih (fun j => g (j + 1)), Finset.sum_powerset_insert ha,
      Finset.card_insert_of_notMem ha, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSA : S.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.1 hS)
      rw [show A.card + 1 - S.card = (A.card - S.card) + 1 by omega, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSA : S ⊆ A := Finset.mem_powerset.1 hS
      have haS : a ∉ S := fun h => ha (hSA h)
      rw [Finset.card_insert_of_notMem haS,
        show A.card + 1 - (S.card + 1) = A.card - S.card by omega, pow_succ]
      ring

/-- **E1. The count of sampled records is binomial.** Let `A` be a group of `k` records.
Each record is sampled with probability `q ≤ 1`, independently. Then for each function
`g` of the number of sampled records of `A`, the mean of `g` is
`Σ_j C(k, j) q^j (1 - q)^(k - j) g j`. -/
theorem lintegral_mask_card {q : ℝ≥0∞} (hq : q ≤ 1) {A : Finset U} {k : ℕ} (hk : A.card = k)
    (g : ℕ → ℝ≥0∞) :
    ∫⁻ m, g ((A.filter fun u => m u = true).card) ∂(bernoulliMask U q) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * g j := by
  rw [lintegral_mask_powerset hq A g, Finset.sum_powerset_apply_card
    (fun j => q ^ j * (1 - q) ^ (A.card - j) * g j), hk]
  simp only [nsmul_eq_mul, mul_assoc]

end Count

/-! ### E2. Group amplification by joint convexity -/

section Convexity

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [MeasurableSpace Ω]

/-- **E2. Group privacy with sampled records, by joint convexity.** `K m` and `K' m` are
the outputs of the mechanism on the two data sets for the mask `m`. They are
`(ε, δ j)`-close when `j` records of the group `A` (with `k` records) are in the batch.
Then the sampled mechanisms are `(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ j)`-close. -/
theorem Indist.group_sampled {q : ℝ≥0∞} (hq : q ≤ 1) {A : Finset U} {k : ℕ}
    (hk : A.card = k) {ε : ℝ} (δ : ℕ → ℝ≥0∞) (K K' : Kernel (U → Bool) Ω)
    (h : ∀ m, Indist (Curve.approx ε (δ (A.filter fun u => m u = true).card)) (K m) (K' m)) :
    Indist (Curve.approx ε
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * δ j))
      ((bernoulliMask U q).bind K) ((bernoulliMask U q).bind K') := by
  intro S hS
  rw [Curve.approx_apply, Measure.bind_apply hS K'.aemeasurable,
    Measure.bind_apply hS K.aemeasurable, ← lintegral_mask_card hq hk δ]
  calc ∫⁻ m, K' m S ∂(bernoulliMask U q)
      ≤ ∫⁻ m, (ENNReal.ofReal (Real.exp ε) * K m S
          + δ (A.filter fun u => m u = true).card) ∂(bernoulliMask U q) :=
        lintegral_mono fun m => h m hS
    _ = _ := by
        rw [lintegral_add_left ((K.measurable_coe hS).const_mul _),
          lintegral_const_mul _ (K.measurable_coe hS)]

/-- The binomial mean of `δ` when `δ 0 = 0`: the term `j = 0` (no record of the group is
sampled) drops out. -/
theorem binomial_sum_of_zero {q : ℝ≥0∞} {k : ℕ} {δ : ℕ → ℝ≥0∞} (h0 : δ 0 = 0) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * δ j =
      ∑ j ∈ Finset.range k,
        (k.choose (j + 1) : ℝ≥0∞) * q ^ (j + 1) * (1 - q) ^ (k - (j + 1)) * δ (j + 1) := by
  rw [Finset.sum_range_succ', h0, mul_zero, add_zero]

/-- **E2 for one record (`k = 1`).** Assume `δ 0 = 0`: when the record is not sampled,
the two outputs satisfy the pure `ε`-inequality `K' m ≤ e^ε K m` (one direction only).
Then the bound is `q δ 1`. The premise `δ 0 = 0` does not mean that the unsampled laws are
equal. Equal unsampled laws are a special case for `ε ≥ 0`. This is the bound of
`Indist.sampled_carrier`. -/
theorem Indist.group_sampled_one {q : ℝ≥0∞} (hq : q ≤ 1) {A : Finset U} (hk : A.card = 1)
    {ε : ℝ} (δ : ℕ → ℝ≥0∞) (h0 : δ 0 = 0) (K K' : Kernel (U → Bool) Ω)
    (h : ∀ m, Indist (Curve.approx ε (δ (A.filter fun u => m u = true).card)) (K m) (K' m)) :
    Indist (Curve.approx ε (q * δ 1))
      ((bernoulliMask U q).bind K) ((bernoulliMask U q).bind K') := by
  have := Indist.group_sampled hq hk δ K K' h
  rwa [binomial_sum_of_zero h0, Finset.sum_range_one, Nat.choose_self, zero_add,
    Nat.sub_self, pow_zero, pow_one, mul_one, Nat.cast_one, one_mul] at this

end Convexity

/-! ### E3. The Gaussian instance: one DP-SGD step with sampled records -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The clipped batch sum: the sum of `clip C (x i)` over the records `i` in the batch
`m`. -/
noncomputable def groupBatchSum (C : ℝ) (x : ι → E) (m : ι → Bool) : E :=
  ∑ i ∈ Finset.univ.filter (fun i => m i = true), clip C (x i)

/-- One noisy step for a fixed batch `m`: the clipped batch sum plus `N(0, σ² I)`. -/
noncomputable def groupStepKernel (σ C : ℝ) (x : ι → E) : Kernel (ι → Bool) E :=
  Kernel.ofFunOfCountable fun m => (isoGaussian E σ).map fun z => groupBatchSum C x m + z

omit [BorelSpace E] [DecidableEq ι] in
theorem groupStepKernel_apply (σ C : ℝ) (x : ι → E) (m : ι → Bool) :
    groupStepKernel σ C x m = (isoGaussian E σ).map fun z => groupBatchSum C x m + z := rfl

omit [DecidableEq ι] in
instance groupStepKernel_isMarkovKernel (σ C : ℝ) (x : ι → E) :
    IsMarkovKernel (groupStepKernel σ C x) :=
  ⟨fun m => by rw [groupStepKernel_apply]; infer_instance⟩

/-- **One DP-SGD step with record-level Poisson sampling.** Each record is in the batch
with probability `q`, independently. The output is the clipped batch sum plus
`N(0, σ² I)`. -/
noncomputable def groupSampledStep (q : ℝ≥0∞) (σ C : ℝ) (x : ι → E) : Measure E :=
  (bernoulliMask ι q).bind (groupStepKernel σ C x)

/-- The Gaussian profile at `μ = 0` is zero for `ε ≥ 0`. -/
private theorem deltaGauss_zero' {ε : ℝ} (hε : 0 ≤ ε) : deltaGauss ε 0 = 0 := by
  simp only [deltaGauss, div_zero, zero_div, add_zero, sub_zero]
  refine tsub_eq_zero_of_le (le_mul_of_one_le_left zero_le ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)

omit [DecidableEq ι] in
/-- Two Gaussian outputs with means at distance at most `Δ ≥ 0` are
`(ε, δ_Gauss(ε; Δ / σ))`-close. For `Δ = 0` the means are equal. -/
private theorem iso_shift_approx {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) {a b : E} (h : dist a b ≤ Δ) :
    Indist (Curve.approx ε (deltaGauss ε (Δ / σ)))
      ((isoGaussian E σ).map fun z => a + z) ((isoGaussian E σ).map fun z => b + z) := by
  rcases hΔ.eq_or_lt with rfl | hΔ
  · have hab : a = b := dist_le_zero.1 h
    subst hab
    rw [zero_div, deltaGauss_zero' hε]
    exact (Indist.refl _).mono (Curve.approx_inflationary hε 0)
  · have := (ShiftNoise.ofGDP (isoGaussian E σ) σ hσ
      (isoGaussian_isGDPNoise hσ)).indist_of_dist_le h
    exact Indist.approx_of_gdp (div_pos hΔ hσ) hε this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
/-- If the data sets differ only on `A`, and each record of `A` changes its clipped
vector by at most `D`, the batch sums differ by at most `j D`, where `j` is the number of
sampled records of `A`. -/
private theorem dist_groupBatchSum_le {C D : ℝ} {A : Finset ι} {x x' : ι → E}
    (hout : ∀ i ∉ A, x' i = x i) (hin : ∀ i ∈ A, ‖clip C (x i) - clip C (x' i)‖ ≤ D)
    (m : ι → Bool) :
    dist (groupBatchSum C x m) (groupBatchSum C x' m) ≤
      (A.filter fun i => m i = true).card * D := by
  rw [dist_eq_norm, groupBatchSum, groupBatchSum, ← Finset.sum_sub_distrib, Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ A), ← Finset.sum_filter]
  · calc ‖∑ i ∈ A.filter (fun i => m i = true), (clip C (x i) - clip C (x' i))‖
        ≤ ∑ i ∈ A.filter (fun i => m i = true), ‖clip C (x i) - clip C (x' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ A.filter (fun i => m i = true), D :=
          Finset.sum_le_sum fun i hi => hin i (Finset.mem_filter.1 hi).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · intro i _ hi
    simp [hout i hi]

/-- **E3, general form.** The data sets `x` and `x'` differ only on the group `A` of `k`
records, and each record of `A` changes its clipped vector by at most `D ≥ 0`. Then one
sampled step is `(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ_Gauss(ε; j D / σ))`-close.
The term `j = 0` is `δ_Gauss(ε; 0) = 0`: the outputs are equal when no record of the
group is sampled. -/
theorem groupSampledStep_approx {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ} (hσ : 0 < σ) {C D : ℝ}
    (hD : 0 ≤ D) {ε : ℝ} (hε : 0 ≤ ε) {A : Finset ι} {k : ℕ} (hk : A.card = k)
    {x x' : ι → E} (hout : ∀ i ∉ A, x' i = x i)
    (hin : ∀ i ∈ A, ‖clip C (x i) - clip C (x' i)‖ ≤ D) :
    Indist (Curve.approx ε (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * deltaGauss ε (j * D / σ)))
      (groupSampledStep q σ C x) (groupSampledStep q σ C x') := by
  refine Indist.group_sampled hq hk (fun j => deltaGauss ε (j * D / σ)) _ _ fun m => ?_
  rw [groupStepKernel_apply, groupStepKernel_apply]
  exact iso_shift_approx hσ hε (by positivity) (dist_groupBatchSum_le hout hin m)

/-- **E3, whole-group zero-out.** The second data set sets EVERY record of the group `A`
(with `k` records) to `0` (`hzero`) and keeps the other records (`hout`). Then one sampled
step is `(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ_Gauss(ε; j C / σ))`-close, in both
directions. This is whole-group removal against a zero-padded data set. It is narrower
than the coordinatewise zero-out relation `RecRel.zeroOut` of the library, which also
allows records of the group to stay unchanged. The bound is an upper bound on the least
valid `δ`. -/
theorem groupSampledStep_zeroOut {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ} (hσ : 0 < σ) {C : ℝ}
    (hC : 0 ≤ C) {ε : ℝ} (hε : 0 ≤ ε) {A : Finset ι} {k : ℕ} (hk : A.card = k)
    {x x' : ι → E} (hout : ∀ i ∉ A, x' i = x i) (hzero : ∀ i ∈ A, x' i = 0) :
    SymIndist (Curve.approx ε (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * deltaGauss ε (j * C / σ)))
      (groupSampledStep q σ C x) (groupSampledStep q σ C x') := by
  refine ⟨groupSampledStep_approx hq hσ hC hε hk hout fun i hi => ?_,
    groupSampledStep_approx hq hσ hC hε hk (fun i hi => (hout i hi).symm) fun i hi => ?_⟩
  · rw [hzero i hi, clip_zero, sub_zero]; exact norm_clip_le hC _
  · rw [hzero i hi, clip_zero, zero_sub, norm_neg]; exact norm_clip_le hC _

/-- **E3, replace.** The two data sets differ only on the group `A` (with `k` records),
with any change there. Then one sampled step is
`(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ_Gauss(ε; 2 j C / σ))`-close, in both
directions. -/
theorem groupSampledStep_replace {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ} (hσ : 0 < σ) {C : ℝ}
    (hC : 0 ≤ C) {ε : ℝ} (hε : 0 ≤ ε) {A : Finset ι} {k : ℕ} (hk : A.card = k)
    {x x' : ι → E} (hout : ∀ i ∉ A, x' i = x i) :
    SymIndist (Curve.approx ε (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * deltaGauss ε (2 * j * C / σ)))
      (groupSampledStep q σ C x) (groupSampledStep q σ C x') := by
  have e : ∀ j : ℕ, (2 * j * C / σ) = (j * (2 * C) / σ) := fun j => by ring
  simp_rw [e]
  have h2C : 0 ≤ 2 * C := by positivity
  exact ⟨groupSampledStep_approx hq hσ h2C hε hk hout fun i _ => norm_clip_sub_clip_le_two hC _ _,
    groupSampledStep_approx hq hσ h2C hε hk (fun i hi => (hout i hi).symm)
      fun i _ => norm_clip_sub_clip_le_two hC _ _⟩

/-- At `q = 1` the binomial mean is the value at `j = k`. -/
theorem binomial_sum_q_one (k : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * 1 ^ j * (1 - 1) ^ (k - j) * f j =
      f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have : 0 < k - j := by
      have := Finset.mem_range.1 hj
      omega
    simp [zero_pow this.ne']
  · intro h; exact absurd (Finset.self_mem_range_succ k) h

/-- **E3 at `q = 1` (no sampling): group privacy of the Gaussian mechanism.** All records
are used. The zero-out bound is `δ_Gauss(ε; k C / σ)`. -/
theorem groupSampledStep_zeroOut_q_one {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ}
    (hε : 0 ≤ ε) {A : Finset ι} {k : ℕ} (hk : A.card = k) {x x' : ι → E}
    (hout : ∀ i ∉ A, x' i = x i) (hzero : ∀ i ∈ A, x' i = 0) :
    SymIndist (Curve.approx ε (deltaGauss ε (k * C / σ)))
      (groupSampledStep 1 σ C x) (groupSampledStep 1 σ C x') := by
  have := groupSampledStep_zeroOut le_rfl hσ hC hε hk hout hzero
  rwa [binomial_sum_q_one k (fun j => deltaGauss ε (j * C / σ))] at this

/-! ### E4. Ganesh's pair is an instance -/

/-- The data set of the scalar instance: each record of the group `A` holds `C • e`, and
every other record holds `0`. -/
noncomputable def ganeshData (A : Finset ι) (C : ℝ) (e : E) : ι → E :=
  fun i => if i ∈ A then C • e else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The batch sum of the scalar instance is `j C • e`, where `j` is the number of sampled
records of the group. -/
private theorem groupBatchSum_ganesh {A : Finset ι} {C : ℝ} (hC : 0 ≤ C) {e : E}
    (he : ‖e‖ = 1) (m : ι → Bool) :
    groupBatchSum C (ganeshData A C e) m =
      (((A.filter fun i => m i = true).card : ℝ) * C) • e := by
  have hclip : ∀ i, clip C (ganeshData A C e i) = ganeshData A C e i := fun i => by
    unfold ganeshData
    split_ifs
    · exact clip_of_norm_le (by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC])
    · exact clip_zero C
  rw [groupBatchSum]
  simp_rw [hclip]
  simp only [ganeshData]
  have hf : ((Finset.univ.filter fun i => m i = true).filter fun i => i ∈ A) =
      A.filter fun i => m i = true := by
    ext i; simp [and_comm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hf,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

omit [BorelSpace E] [DecidableEq ι] in
/-- The sampled step of the all-zero data set is the noise `N(0, σ² I)`. -/
theorem groupSampledStep_zero {q : ℝ≥0∞} (hq : q ≤ 1) (σ C : ℝ) :
    groupSampledStep q σ C (0 : ι → E) = isoGaussian E σ := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  ext S hS
  rw [groupSampledStep, Measure.bind_apply hS (Kernel.aemeasurable _)]
  have h0 : ∀ m : ι → Bool, groupStepKernel σ C (0 : ι → E) m = isoGaussian E σ := fun m => by
    rw [groupStepKernel_apply]
    simp [groupBatchSum]
  simp [h0]

omit [BorelSpace E] in
/-- **E4. Ganesh's pair is an instance.** In the scalar instance (`‖e‖ = 1`, `C ≥ 0`,
the group `A` has `k` records), the sampled step of `ganeshData A C e` is the binomial
mixture `Σ_j C(k, j) q^j (1 - q)^(k - j) N(j C e, σ² I)`. The sampled step of the
all-zero data set is `N(0, σ² I)` (`groupSampledStep_zero`). So the pair of outputs is
the one-step mixture-of-Gaussians pair of Ganesh, Theorem 3.1 (along the direction `e`).
The paper uses the `T`-fold product of this pair. -/
theorem groupSampledStep_ganesh {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {e : E} (he : ‖e‖ = 1) {A : Finset ι} {k : ℕ} (hk : A.card = k) :
    groupSampledStep q σ C (ganeshData A C e) =
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j)) •
        (isoGaussian E σ).map (fun z => ((j : ℝ) * C) • e + z) := by
  ext S hS
  rw [groupSampledStep, Measure.bind_apply hS (Kernel.aemeasurable _)]
  simp_rw [groupStepKernel_apply, groupBatchSum_ganesh hC he]
  rw [lintegral_mask_card hq hk
    (fun j => (isoGaussian E σ).map (fun z => ((j : ℝ) * C) • e + z) S)]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

omit [BorelSpace E] in
/-- **E4 for one record (`k = 1`).** The sampled step is `mix q N(0, σ² I) N(C e, σ² I)`. -/
theorem groupSampledStep_ganesh_one {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {e : E} (he : ‖e‖ = 1) {A : Finset ι} (hk : A.card = 1) :
    groupSampledStep q σ C (ganeshData A C e) =
      mix q (isoGaussian E σ) ((isoGaussian E σ).map (fun z => C • e + z)) := by
  rw [groupSampledStep_ganesh hq σ hC he hk, Finset.sum_range_succ, Finset.sum_range_one]
  simp [mix]

/-- **E4 in the real form.** On `E = ℝ` with `e = 1`, the two sampled outputs are
`N(0, σ²)` and `Σ_j C(k, j) q^j (1 - q)^(k - j) N(j C, σ²)`. This is exactly one step of
Ganesh's pair. To get the units of the paper (unit sensitivity), divide by `C`. This needs
`C > 0` and changes the noise standard deviation to `σ / C`. -/
theorem groupSampledStep_ganesh_real {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {A : Finset ι} {k : ℕ} (hk : A.card = k) :
    groupSampledStep q σ C (0 : ι → ℝ) = gaussianReal 0 (σ ^ 2).toNNReal ∧
      groupSampledStep q σ C (ganeshData A C (1 : ℝ)) =
        ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j)) •
          gaussianReal ((j : ℝ) * C) (σ ^ 2).toNNReal := by
  refine ⟨by rw [groupSampledStep_zero hq, Paper.isoGaussian_real], ?_⟩
  rw [groupSampledStep_ganesh hq σ hC (by simp) hk, Paper.isoGaussian_real]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_one, gaussianReal_map_const_add, zero_add]

/-! ### E5. The sandwich -/

/-- The mass of the half-line `[t, ∞)` under `N(μ, σ²)` is `Φ((μ - t) / σ)`. -/
private theorem gaussianReal_Ici {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    gaussianReal μ (σ ^ 2).toNNReal (Set.Ici t) = Curve.stdNormalCDF ((μ - t) / σ) := by
  have h2 := gaussianReal_map_const_sub (μ := 0) (v := (σ ^ 2).toNNReal) μ
  rw [sub_zero, ← Paper.isoGaussian_real, isoGaussian, Paper.stdGaussian_real,
    Measure.map_map (by fun_prop) (by fun_prop)] at h2
  rw [← h2, Measure.map_apply (by fun_prop) measurableSet_Ici, Curve.stdNormalCDF]
  congr 1
  ext z
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ici, Set.mem_Iic, smul_eq_mul]
  rw [le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- **E5. Sandwich for the scalar instance.** Let `P = N(0, σ²)` be the sampled step of the
all-zero data set and `Q` the sampled step of `ganeshData A C 1` (Ganesh's mixture). For
`ε ≥ 0`:

1. (upper bound, joint convexity) `P` and `Q` are
   `(ε, Σ_j C(k, j) q^j (1 - q)^(k - j) δ_Gauss(ε; j C / σ))`-close;
2. (lower bound, half-line events) if `P` and `Q` are `(ε, δ)`-close, then for each real
   `t`: `Σ_j C(k, j) q^j (1 - q)^(k - j) Φ((j C - t) / σ) ≤ e^ε Φ(-t / σ) + δ`.

So the least valid `δ` for this step is at most the joint-convexity bound, and at least
the supremum over `t` of `Σ_j w_j Φ((j C - t) / σ) - e^ε Φ(-t / σ)`. Any larger `δ` is
also valid. Part 2 is indexed by half-lines only. It proves no universal dominance. The
theorem does not claim that the two bounds are equal. There can be a gap. At `q = 1`
the two bounds coincide. At `q = 0` both optimal losses vanish. -/
theorem ganesh_sandwich {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 ≤ ε) {A : Finset ι} {k : ℕ} (hk : A.card = k) :
    Indist (Curve.approx ε (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * deltaGauss ε (j * C / σ)))
      (groupSampledStep q σ C (0 : ι → ℝ)) (groupSampledStep q σ C (ganeshData A C (1 : ℝ))) ∧
    ∀ δ : ℝ≥0∞, Indist (Curve.approx ε δ) (groupSampledStep q σ C (0 : ι → ℝ))
        (groupSampledStep q σ C (ganeshData A C (1 : ℝ))) →
      ∀ t : ℝ, ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) *
          Curve.stdNormalCDF (((j : ℝ) * C - t) / σ) ≤
        ENNReal.ofReal (Real.exp ε) * Curve.stdNormalCDF (-t / σ) + δ := by
  refine ⟨?_, fun δ h t => ?_⟩
  · -- The zero-out bound, in the direction "zero data set first".
    refine (groupSampledStep_zeroOut hq hσ hC hε hk (x := ganeshData A C (1 : ℝ))
      (x' := 0) (fun i hi => ?_) (fun i _ => rfl)).2
    simp [ganeshData, hi]
  · have h1 := h measurableSet_Ici (S := Set.Ici t)
    obtain ⟨hP, hQ⟩ := groupSampledStep_ganesh_real (ι := ι) hq σ hC hk
    rw [hP, hQ, Curve.approx_apply, gaussianReal_Ici hσ, zero_sub] at h1
    simpa only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      gaussianReal_Ici hσ] using h1

end Gaussian

/-! ### E6. Two adaptive steps -/

section Compose

universe u v

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **E6. Two adaptive steps compose.** The first outputs are `(ε₁, δ₁)`-close. From each
first output `ω`, the second step is a group-sampled mechanism (kernels `K ω`, `K' ω` on
the mask) that satisfies the hypothesis of `Indist.group_sampled` with `ε₂` and `δ`.
Then the joint outputs are `(ε₁ + ε₂, δ₁ + Σ_j C(k, j) q^j (1 - q)^(k - j) δ j)`-close.
For `T` steps, apply this step by step (or use `runStages_indist_approx`). -/
theorem group_sampled_compose {Ω₁ : Type u} {Ω₂ : Type v} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {q : ℝ≥0∞} (hq : q ≤ 1) {A : Finset U} {k : ℕ} (hk : A.card = k)
    {ε₁ ε₂ : ℝ} {δ₁ : ℝ≥0∞} (δ : ℕ → ℝ≥0∞)
    (P Q : Measure Ω₁) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel Ω₁ Ω₂) [IsMarkovKernel κ] [IsMarkovKernel η]
    (K K' : Ω₁ → Kernel (U → Bool) Ω₂)
    (hκ : ∀ ω, κ ω = (bernoulliMask U q).bind (K ω))
    (hη : ∀ ω, η ω = (bernoulliMask U q).bind (K' ω))
    (h₁ : Indist (Curve.approx ε₁ δ₁) P Q)
    (h₂ : ∀ ω m, Indist (Curve.approx ε₂ (δ (A.filter fun u => m u = true).card))
      (K ω m) (K' ω m)) :
    Indist (Curve.approx (ε₁ + ε₂) (δ₁ + ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ≥0∞) * q ^ j * (1 - q) ^ (k - j) * δ j))
      (P ⊗ₘ κ) (Q ⊗ₘ η) :=
  (approx_composes.{u, v} ε₁ ε₂ δ₁ _).comp P Q κ η h₁ fun ω => by
    rw [hκ ω, hη ω]
    exact Indist.group_sampled hq hk δ (K ω) (K' ω) (h₂ ω)

end Compose

end DPLean
