import DPLean.OneDirection.Conjecture12
import DPLean.Core.Sampling

/-!
# Corollaries for the training of language models: one direction is sufficient

`hockeyStick_shiftMix` holds for *any* joint law of the shift vector. This file states the
special cases that private training uses. In each case the output without the protected unit is
centred Gaussian noise, and the output with the unit is the same noise plus a random shift. The
result is always the same: for each `ε ≥ 0`, removal dominates addition. Thus an accountant
needs to compute only the remove direction.

* `remove_dominates_add_sampler`: the general form. A random choice `a` with any law `ρ`
  gives the shift vector `f a`.
* `remove_dominates_add_patient`: a patient with many records, Poisson sampling of records.
  `patientStep_of_unique` shows that one record gives the step of Conjecture 12.
* `remove_dominates_add_patient_vector`: the same with vector gradients and any sampler.
* `remove_dominates_add_correlated`: correlated noise (matrix mechanism, DP-FTRL).
* `remove_dominates_add_finite_mixture`, `remove_dominates_add_random_allocation`,
  `remove_dominates_add_patient_allocation`: finite mixtures and balls-and-bins sampling.
* `indist_add_of_indist_remove`, `symIndist_of_indist_remove`: the `(ε, δ)` form.

Limits of the results.

* The output without the protected unit must be centred Gaussian noise. So the other records must
  give no contribution, or their contribution must be a constant that one can subtract. If the
  other records are also sampled at random (for example batches of a fixed size with non-zero other
  records), the two outputs are both mixtures, and these results do not apply.
* The shifts are random, but they do not depend on the earlier outputs. For adaptive training,
  first find a pair of distributions of this form that dominates the mechanism. Then apply these
  results to that pair.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {ι : Type*} [Fintype ι]

/-! ### Helpers -/

/-- Gaussian noise with mean vector `v` is `v` plus the centred noise. -/
lemma pi_gaussian_eq_map (v : ι → ℝ) (s : ι → ℝ≥0) :
    (Measure.pi fun i => gaussianReal (v i) (s i ^ 2)) = (noisePi s).map fun z => v + z := by
  have h : (noisePi s).map (fun z i => v i + z i)
      = Measure.pi fun i => (gaussianReal 0 (s i ^ 2)).map (v i + ·) :=
    Measure.pi_map_pi fun i => (measurable_const_add (v i)).aemeasurable
  simp_rw [gaussianReal_map_const_add, zero_add] at h
  exact h.symm

instance noisePi_prob (s : ι → ℝ≥0) : IsProbabilityMeasure (noisePi s) := by
  unfold noisePi; infer_instance

/-- The law of a shifted noise vector `g v + z` is measurable in the parameter `v`. -/
lemma measurable_map_shift {ι A : Type*} [MeasurableSpace A] {g : A → ι → ℝ}
    (hg : Measurable g) {h : (ι → ℝ) → ι → ℝ} (hh : Measurable h) (μ : Measure (ι → ℝ))
    [SFinite μ] : Measurable fun a => μ.map fun z => g a + h z := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : ∀ a, (μ.map fun z => g a + h z) S = μ (Prod.mk a ⁻¹' {p | g p.1 + h p.2 ∈ S}) :=
    fun a => Measure.map_apply (measurable_const.add hh) hS
  simp_rw [e]
  exact measurable_measure_prodMk_left
    (((hg.comp measurable_fst).add (hh.comp measurable_snd)) hS)

lemma measurable_pi_gaussian' {A : Type*} [MeasurableSpace A] {f : A → ι → ℝ}
    (hf : Measurable f) (s : ι → ℝ≥0) :
    Measurable fun a => Measure.pi fun i => gaussianReal (f a i) (s i ^ 2) := by
  simp_rw [fun a => pi_gaussian_eq_map (f a) s]
  exact measurable_map_shift hf measurable_id (noisePi s)

/-- The sum of the sampled contributions is measurable in the sampling mask `b`. Coordinate `p`
of the output uses the row `t p` of the mask. -/
lemma measurable_sampledSum {τ κ J : Type*} [Fintype J] (t : κ → τ) (c : κ → J → ℝ) :
    Measurable fun (b : τ → J → Bool) (p : κ) => ∑ j, if b (t p) j then c p j else 0 :=
  .of_eval fun p => Finset.measurable_fun_sum _ fun j _ =>
    (Measurable.of_discrete (f := fun x : Bool => if x then c p j else 0)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply (t p)))

/-- A measurable map does not increase the hockey-stick divergence. -/
lemma hockeyStick_map_le' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → Ω'} (hf : Measurable f) (ε : ℝ) (P Q : Measure Ω) :
    hockeyStick ε (P.map f) (Q.map f) ≤ hockeyStick ε P Q := by
  refine iSup₂_le fun S hS => ?_
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact le_iSup₂_of_le (f ⁻¹' S) (hf hS) le_rfl

/-! ### The general sampler -/

/-- The output law of a sampled Gaussian mechanism. The random choice `a` (for example, the
sampled batches) has the law `ρ`. The choice `a` moves the output by the vector `f a`. The
noise is Gaussian with standard deviation `s i` in coordinate `i`. -/
noncomputable def shiftedGaussian {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    (f : A → ι → ℝ) (s : ι → ℝ≥0) : Measure (ι → ℝ) :=
  ρ.bind fun a => Measure.pi fun i => gaussianReal (f a i) (s i ^ 2)

/-- The output law of a sampled Gaussian mechanism is a random shift plus noise. -/
theorem shiftedGaussian_eq_shiftMix {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    {f : A → ι → ℝ} (hf : Measurable f) (s : ι → ℝ≥0) :
    shiftedGaussian ρ f s = shiftMix (ρ.map f) s := by
  have hκ : Measurable fun u : ι → ℝ => Measure.pi fun i => gaussianReal (u i) (s i ^ 2) :=
    measurable_pi_gaussian' measurable_id s
  ext S hS
  have hκS : Measurable fun u : ι → ℝ => Measure.pi (fun i => gaussianReal (u i) (s i ^ 2)) S :=
    (Measure.measurable_coe hS).comp hκ
  rw [shiftedGaussian, shiftMix,
    Measure.bind_apply hS (measurable_pi_gaussian' hf s).aemeasurable,
    Measure.bind_apply hS hκ.aemeasurable, lintegral_map hκS hf]

/-- **General sampler.** For any law `ρ` of the random choice and any shift `f a`, removal
dominates addition. The coordinates can be steps, or pairs of a step and a gradient
coordinate. The shifts of different steps can depend on each other. -/
theorem remove_dominates_add_sampler {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsProbabilityMeasure ρ] {f : A → ι → ℝ} (hf : Measurable f) (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (shiftedGaussian ρ f s)
      ≤ hockeyStick ε (shiftedGaussian ρ f s) (noisePi s) := by
  rw [shiftedGaussian_eq_shiftMix ρ hf s]
  exact hockeyStick_shiftMix _ s hs hε

/-! ### (a) Patient level: many records of one patient -/

section Patient

variable {J : Type*} [Fintype J]

/-- The output of one step: each record `j` of the patient is sampled independently with rate
`q` and then moves the sum by `a j`. The noise has standard deviation `σ`. -/
noncomputable def patientStep (q : ℝ≥0∞) (a : J → ℝ) (σ : ℝ≥0) : Measure ℝ :=
  (bernoulliMask J q).bind fun b => gaussianReal (∑ j, if b j then a j else 0) (σ ^ 2)

/-- For a patient with one record, one step is the Poisson mixture of two Gaussians. -/
theorem patientStep_of_unique [Unique J] {q : ℝ≥0∞} (hq : q ≤ 1) (a : J → ℝ) (σ : ℝ≥0) :
    patientStep q a σ = mix q (gaussianReal 0 (σ ^ 2)) (gaussianReal (a default) (σ ^ 2)) := by
  have hprob : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q hq _ _
  ext S hS
  have hF : Measurable fun x : Bool => gaussianReal (if x then a default else 0) (σ ^ 2) S :=
    .of_discrete
  have h := (measurePreserving_eval
    (fun _ : J => mix q (Measure.dirac false) (Measure.dirac true)) default).lintegral_comp hF
  rw [patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, bernoulliMask]
  simp only [Fintype.sum_unique]
  refine h.trans ?_
  rw [mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hF, lintegral_dirac' _ hF, mix_apply]
  simp

/-- **Patient level.** A patient has the records `j : J`. In step `t` each record is sampled
independently with rate `q t` and moves the (one-dimensional) sum by `a t j`. Then removal of
the whole patient dominates addition of the whole patient, for each number of steps `T` and
each `ε ≥ 0`. With one record this is the pipeline form of Conjecture 12
(`patientStep_of_unique`). -/
theorem remove_dominates_add_patient {T : ℕ} (q : Fin T → ℝ≥0∞) (hq : ∀ t, q t ≤ 1)
    (a : Fin T → J → ℝ) (σ : Fin T → ℝ≥0) (hσ : ∀ t, σ t ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (Measure.pi fun t => gaussianReal 0 (σ t ^ 2))
        (Measure.pi fun t => patientStep (q t) (a t) (σ t))
      ≤ hockeyStick ε (Measure.pi fun t => patientStep (q t) (a t) (σ t))
        (Measure.pi fun t => gaussianReal 0 (σ t ^ 2)) := by
  have hmask : ∀ t, IsProbabilityMeasure (bernoulliMask J (q t)) := fun t =>
    haveI : Fact (q t ≤ 1) := ⟨hq t⟩
    inferInstance
  -- One step is a Markov kernel applied to the law of the mask.
  let κ : Fin T → Kernel (J → Bool) ℝ := fun t =>
    ⟨fun b => gaussianReal (∑ j, if b j then a t j else 0) (σ t ^ 2), .of_discrete⟩
  have hκ : ∀ t, IsMarkovKernel (κ t) := fun t =>
    ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  have h : (Measure.pi fun t => patientStep (q t) (a t) (σ t))
      = shiftedGaussian (Measure.pi fun t => bernoulliMask J (q t))
        (fun b t => ∑ j, if b t j then a t j else 0) σ :=
    pi_bind_eq_bind_pi (fun t => bernoulliMask J (q t)) κ
  rw [h]
  refine remove_dominates_add_sampler _ ?_ σ hσ hε
  exact measurable_sampledSum id a

/-- **Patient level, vector gradients, any sampler.** The output of step `t` is a vector with
the coordinates `k : K`. Record `j` of the patient moves it by the gradient `g t j`. The law `ρ`
of the masks of the patient's records is arbitrary (Poisson sampling, shuffling, batches of a fixed
size, sampling of patients and then of records). No clipping norm and no alignment of the gradients
is necessary. The records of the other patients give no contribution here. -/
theorem remove_dominates_add_patient_vector {T : ℕ} {K : Type*} [Fintype K]
    (ρ : Measure (Fin T → J → Bool)) [IsProbabilityMeasure ρ] (g : Fin T → J → K → ℝ)
    (σ : Fin T → ℝ≥0) (hσ : ∀ t, σ t ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi fun p : Fin T × K => σ p.1)
        (shiftedGaussian ρ (fun b p => ∑ j, if b p.1 j then g p.1 j p.2 else 0) fun p => σ p.1)
      ≤ hockeyStick ε
        (shiftedGaussian ρ (fun b p => ∑ j, if b p.1 j then g p.1 j p.2 else 0) fun p => σ p.1)
        (noisePi fun p : Fin T × K => σ p.1) :=
  remove_dominates_add_sampler ρ (measurable_sampledSum Prod.fst fun p j => g p.1 j p.2) _
    (fun p => hσ p.1) hε

end Patient

/-! ### (b) Joint laws across the steps -/

/-- The output law of a mechanism with correlated noise. The contribution `x` of the unit in
all steps has the joint law `π`. The noise is `L z`, where `z` has independent Gaussian
coordinates. In the matrix mechanism with an invertible strategy matrix `C`, `L = C⁻¹`. -/
noncomputable def correlatedMech [DecidableEq ι] (π : Measure (ι → ℝ)) (L : Matrix ι ι ℝ)
    (s : ι → ℝ≥0) : Measure (ι → ℝ) :=
  π.bind fun x => (noisePi s).map fun z => x + L.mulVec z

/-- **Correlated noise** (non-adaptive matrix mechanism). For an invertible noise matrix `L` and
any joint law `π` of the contributions, removal dominates addition. -/
theorem remove_dominates_add_correlated [DecidableEq ι] (π : Measure (ι → ℝ))
    [IsProbabilityMeasure π] (L : Matrix ι ι ℝ) (hL : IsUnit L.det) (s : ι → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε ((noisePi s).map L.mulVec) (correlatedMech π L s)
      ≤ hockeyStick ε (correlatedMech π L s) ((noisePi s).map L.mulVec) := by
  have hm : ∀ B : Matrix ι ι ℝ, Measurable B.mulVec := fun B =>
    (Matrix.mulVecLin B).continuous_of_finiteDimensional.measurable
  -- The output is `L` applied to the mechanism with shift `L⁻¹ x` and independent noise.
  have hfwd : correlatedMech π L s = (shiftedGaussian π L⁻¹.mulVec s).map L.mulVec := by
    have hmeas := measurable_pi_gaussian' (hm L⁻¹) s
    have hout : Measurable fun x : ι → ℝ => (noisePi s).map fun z => x + L.mulVec z :=
      measurable_map_shift measurable_id (hm L) (noisePi s)
    ext S hS
    rw [Measure.map_apply (hm L) hS, correlatedMech, shiftedGaussian,
      Measure.bind_apply hS hout.aemeasurable, Measure.bind_apply (hm L hS) hmeas.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hadd : Measurable fun z => x + L.mulVec z := measurable_const.add (hm L)
    rw [pi_gaussian_eq_map, Measure.map_apply hadd hS,
      Measure.map_apply (measurable_const_add _) (hm L hS)]
    congr 1
    ext z
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL]
  have hinv : ∀ P : Measure (ι → ℝ), (P.map L.mulVec).map L⁻¹.mulVec = P := fun P => by
    rw [Measure.map_map (hm _) (hm _)]
    have : L⁻¹.mulVec ∘ L.mulVec = id := by
      ext z : 1
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL]
    rw [this, Measure.map_id]
  rw [hfwd]
  calc hockeyStick ε ((noisePi s).map L.mulVec) ((shiftedGaussian π L⁻¹.mulVec s).map L.mulVec)
      ≤ hockeyStick ε (noisePi s) (shiftedGaussian π L⁻¹.mulVec s) := hockeyStick_map_le' (hm L) ..
    _ ≤ hockeyStick ε (shiftedGaussian π L⁻¹.mulVec s) (noisePi s) :=
        remove_dominates_add_sampler π (hm _) s hs hε
    _ ≤ _ := by
        have := hockeyStick_map_le' (hm L⁻¹) ε ((shiftedGaussian π L⁻¹.mulVec s).map L.mulVec)
          ((noisePi s).map L.mulVec)
        rwa [hinv, hinv] at this

/-- **Finite mixtures.** With probability `w k` the unit moves the outputs of the steps by the
vector `v k`. Removal dominates addition. -/
theorem remove_dominates_add_finite_mixture {K : Type*} [Fintype K] (w : K → ℝ≥0∞)
    (hw : ∑ k, w k = 1) (v : K → ι → ℝ) (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (∑ k, w k • Measure.pi fun i => gaussianReal (v k i) (s i ^ 2))
      ≤ hockeyStick ε (∑ k, w k • Measure.pi fun i => gaussianReal (v k i) (s i ^ 2))
        (noisePi s) := by
  have hκ : Measurable fun u : ι → ℝ => Measure.pi fun i => gaussianReal (u i) (s i ^ 2) :=
    measurable_pi_gaussian' measurable_id s
  have hprob : IsProbabilityMeasure (∑ k, w k • Measure.dirac (v k)) := by
    constructor
    simp [Measure.finsetSum_apply, hw]
  have h : (∑ k, w k • Measure.pi fun i => gaussianReal (v k i) (s i ^ 2))
      = shiftMix (∑ k, w k • Measure.dirac (v k)) s := by
    ext S hS
    have hκS : Measurable fun u : ι → ℝ => Measure.pi (fun i => gaussianReal (u i) (s i ^ 2)) S :=
      (Measure.measurable_coe hS).comp hκ
    rw [shiftMix, Measure.bind_apply hS hκ.aemeasurable, lintegral_finsetSum_measure]
    simp [Measure.finsetSum_apply, lintegral_smul_measure, lintegral_dirac' _ hκS]
  rw [h]
  exact hockeyStick_shiftMix _ s hs hε

/-- **Random allocation** (balls-and-bins). The unit goes to exactly one uniformly chosen step
`t` and moves the output of this step by `a t`. Removal dominates addition. -/
theorem remove_dominates_add_random_allocation {T : ℕ} [NeZero T] (a : Fin T → ℝ)
    (s : Fin T → ℝ≥0) (hs : ∀ t, s t ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (∑ t : Fin T, (T : ℝ≥0∞)⁻¹ •
        Measure.pi fun i => gaussianReal (if i = t then a t else 0) (s i ^ 2))
      ≤ hockeyStick ε (∑ t : Fin T, (T : ℝ≥0∞)⁻¹ •
        Measure.pi fun i => gaussianReal (if i = t then a t else 0) (s i ^ 2)) (noisePi s) := by
  refine remove_dominates_add_finite_mixture (fun _ => (T : ℝ≥0∞)⁻¹) ?_
    (fun t i => if i = t then a t else 0) s hs hε
  simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne T)) (ENNReal.natCast_ne_top T)]

/-- **Random allocation of a patient.** Record `j` of the patient goes to the step `c j` and
moves the output of this step by `a j`. The law `ρ` of the allocation `c` is arbitrary. For
balls-and-bins sampling, `ρ` is the uniform law on `J → Fin T`. -/
theorem remove_dominates_add_patient_allocation {T : ℕ} {J : Type*} [Fintype J]
    (ρ : Measure (J → Fin T)) [IsProbabilityMeasure ρ] (a : J → ℝ) (s : Fin T → ℝ≥0)
    (hs : ∀ t, s t ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (noisePi s) (shiftedGaussian ρ (fun c t => ∑ j, if c j = t then a j else 0) s)
      ≤ hockeyStick ε (shiftedGaussian ρ (fun c t => ∑ j, if c j = t then a j else 0) s)
        (noisePi s) :=
  remove_dominates_add_sampler ρ .of_discrete s hs hε

/-! ### (c) The `(ε, δ)` form -/

/-- If removal dominates addition at `ε`, then an `(ε, δ)` bound for removal gives the
`(ε, δ)` bound for both directions. Here `N` is the output without the unit and `M` is the
output with the unit. -/
theorem symIndist_of_dominates {Ω : Type*} [MeasurableSpace Ω] {N M : Measure Ω} {ε : ℝ}
    (hdom : hockeyStick ε N M ≤ hockeyStick ε M N) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) N M) : SymIndist (Curve.approx ε δ) N M :=
  ⟨h, hockeyStick_le_iff.1 (hdom.trans (hockeyStick_le_iff.2 h))⟩

/-- **Addition from removal.** If removal of the unit is `(ε, δ)`, then addition of the unit
is `(ε, δ)` with the same `ε` and `δ`. -/
theorem indist_add_of_indist_remove (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (noisePi s) (shiftMix π s)) :
    Indist (Curve.approx ε δ) (shiftMix π s) (noisePi s) :=
  (symIndist_of_dominates (hockeyStick_shiftMix π s hs hε) h).2

/-- **One direction is sufficient.** The two-sided `(ε, δ)` guarantee for add and remove is
equivalent to the guarantee for the remove direction. -/
theorem symIndist_iff_indist_remove (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    SymIndist (Curve.approx ε δ) (noisePi s) (shiftMix π s)
      ↔ Indist (Curve.approx ε δ) (noisePi s) (shiftMix π s) :=
  ⟨fun h => h.1, symIndist_of_dominates (hockeyStick_shiftMix π s hs hε)⟩

/-- The two-sided `(ε, δ)` guarantee from the remove direction. -/
theorem symIndist_of_indist_remove (π : Measure (ι → ℝ)) [IsProbabilityMeasure π]
    (s : ι → ℝ≥0) (hs : ∀ i, s i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (noisePi s) (shiftMix π s)) :
    SymIndist (Curve.approx ε δ) (noisePi s) (shiftMix π s) :=
  (symIndist_iff_indist_remove π s hs hε).2 h

/-- **Patient level, `(ε, δ)` form.** If removal of the patient is `(ε, δ)` over all `T`
steps, then both removal and addition of the patient are `(ε, δ)`. -/
theorem symIndist_patient {J : Type*} [Fintype J] {T : ℕ} (q : Fin T → ℝ≥0∞)
    (hq : ∀ t, q t ≤ 1) (a : Fin T → J → ℝ) (σ : Fin T → ℝ≥0) (hσ : ∀ t, σ t ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (Measure.pi fun t => gaussianReal 0 (σ t ^ 2))
      (Measure.pi fun t => patientStep (q t) (a t) (σ t))) :
    SymIndist (Curve.approx ε δ) (Measure.pi fun t => gaussianReal 0 (σ t ^ 2))
      (Measure.pi fun t => patientStep (q t) (a t) (σ t)) :=
  symIndist_of_dominates (remove_dominates_add_patient q hq a σ hσ hε) h

end DPLean
