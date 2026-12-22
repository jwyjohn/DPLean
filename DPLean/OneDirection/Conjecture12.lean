import DPLean.OneDirection.RandomShift

/-!
# Conjecture 12 of Lebeda, Regehr, Kamath and Steinke

Source: C. J. Lebeda, M. Regehr, G. Kamath, T. Steinke, *Avoiding Pitfalls for Privacy
Accounting of Subsampled Mechanisms under Composition*, IEEE SaTML 2025, arXiv 2405.20769,
Conjecture 12.

For the Gaussian mechanism with Poisson subsampling, the pair of the remove relation is
`(P, Q)` with `P = (1 - q) N(0, σ²) + q N(1, σ²)` and `Q = N(0, σ²)`; the pair of the add
relation is `(Q, P)`. The conjecture says that for each number of steps `k`, each
`q ∈ [0, 1]`, each `σ > 0` and each `ε ≥ 0`, the hockey-stick divergence of `(Pᵏ, Qᵏ)` is
at least the hockey-stick divergence of `(Qᵏ, Pᵏ)`.

This file proves the inequality for the product pairs. `PaperConjectures.lean` states the
conjecture with the data sets and the privacy curves of the paper. `DPSGD.lean` has the form for
adaptive steps. The one-step case is Proposition 30 of Zhu, Dong and Wang (arXiv 2106.08567). The
Rényi form for Poisson sampling is known (Mironov, Talwar and Zhang, arXiv 1908.10530).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The product of finitely many Markov kernels is measurable in the joint parameter. -/
lemma measurable_measure_pi {ι : Type*} [Fintype ι] {V Ω : ι → Type*}
    [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSpace (Ω i)]
    (κ : ∀ i, Kernel (V i) (Ω i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun v : ∀ i, V i => Measure.pi fun i => κ i (v i)) := by
  -- Boxes generate the product σ-algebra, and on a box the measure is a finite product.
  refine Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ =>
      ((κ i).measurable_coe (hs i (mem_univ i))).comp (measurable_pi_apply i)
  · simp

/-- The integral of a product of one-coordinate functions over a product probability measure. -/
lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, MeasurableSpace (V i)]
    (π : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (π i)] {f : ∀ i, V i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ v, ∏ i, f i (v i) ∂(Measure.pi π) = ∏ i, ∫⁻ x, f i x ∂(π i) := by
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi π) Finset.univ
    (fun i v => f i (v i)) (iIndepFun_pi fun i => (hf i).aemeasurable)
    fun i => (hf i).comp (measurable_pi_apply i)
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (measurePreserving_eval π i).lintegral_comp (hf i)]

/-- A product of mixtures is the mixture over the product law. -/
theorem pi_bind_eq_bind_pi {ι : Type*} [Fintype ι] {V Ω : ι → Type*}
    [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSpace (Ω i)] (π : ∀ i, Measure (V i))
    [∀ i, IsProbabilityMeasure (π i)] (κ : ∀ i, Kernel (V i) (Ω i)) [∀ i, IsMarkovKernel (κ i)] :
    (Measure.pi fun i => (π i).bind (κ i))
      = (Measure.pi π).bind (fun v => Measure.pi fun i => κ i (v i)) := by
  have hprob : ∀ i, IsProbabilityMeasure ((π i).bind (κ i)) := fun i => by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (κ i).aemeasurable]
    simp
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (measurable_measure_pi κ).aemeasurable]
  simp only [Measure.pi_pi]
  rw [lintegral_pi_prod π fun i => (κ i).measurable_coe (hs i)]
  exact Finset.prod_congr rfl fun i _ => (Measure.bind_apply (hs i) (κ i).aemeasurable).symm

/-- The Gaussian law is measurable in its mean. -/
lemma measurable_gaussianReal_mean (v : ℝ≥0) :
    Measurable fun u : ℝ => gaussianReal u v := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h : ∀ u : ℝ, gaussianReal u v S = gaussianReal 0 v (Prod.mk u ⁻¹' {p | p.1 + p.2 ∈ S}) := by
    intro u
    rw [← zero_add u, ← gaussianReal_map_const_add u, Measure.map_apply (by fun_prop) hS, zero_add]
    rfl
  simp_rw [h]
  exact measurable_measure_prodMk_left (measurable_add hS)

/-- The Gaussian law with variance `v` as a Markov kernel of its mean. -/
noncomputable def gaussianMeanKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  ⟨fun u => gaussianReal u v, measurable_gaussianReal_mean v⟩

instance (v : ℝ≥0) : IsMarkovKernel (gaussianMeanKernel v) :=
  ⟨fun u => inferInstanceAs (IsProbabilityMeasure (gaussianReal u v))⟩

/-- A product of one-dimensional random shifts plus independent Gaussian noise is one joint
random shift: the shift has the product law. -/
theorem pi_bind_gaussian_eq_shiftMix {ι : Type*} [Fintype ι] (π : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (π i)] (s : ι → ℝ≥0) :
    (Measure.pi fun i => (π i).bind fun u => gaussianReal u (s i ^ 2))
      = shiftMix (Measure.pi π) s :=
  pi_bind_eq_bind_pi π fun i => gaussianMeanKernel (s i ^ 2)

/-- The Poisson mixture of two Gaussians is a two-point random shift plus Gaussian noise. -/
theorem mix_gaussian_eq_bind (q : ℝ≥0∞) (m : ℝ) (v : ℝ≥0) :
    mix q (gaussianReal 0 v) (gaussianReal m v)
      = (mix q (Measure.dirac 0) (Measure.dirac m)).bind fun u => gaussianReal u v := by
  have hm := measurable_gaussianReal_mean v
  ext S hS
  have hmS : Measurable fun u => gaussianReal u v S := (Measure.measurable_coe hS).comp hm
  rw [Measure.bind_apply hS hm.aemeasurable, mix, mix, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hmS,
    lintegral_dirac' _ hmS]
  simp

/-- **Heterogeneous form.** In step `i` the sampling rate is `q i`, the noise is `σ i` and the
shift is `m i` (sensitivity `|m i|`). This is a statement about the product pair with independent
noise. A pipeline with different stages (for example SFT, then RL, then distillation on the same
data) needs a domination result before this theorem applies: see `dpsgd_one_direction`. -/
theorem remove_dominates_add_pipeline {ι : Type*} [Fintype ι] (q : ι → ℝ≥0∞)
    (hq : ∀ i, q i ≤ 1) (m : ι → ℝ) (σ : ι → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (Measure.pi fun i => gaussianReal 0 (σ i ^ 2))
        (Measure.pi fun i => mix (q i) (gaussianReal 0 (σ i ^ 2)) (gaussianReal (m i) (σ i ^ 2)))
      ≤ hockeyStick ε
        (Measure.pi fun i => mix (q i) (gaussianReal 0 (σ i ^ 2)) (gaussianReal (m i) (σ i ^ 2)))
        (Measure.pi fun i => gaussianReal 0 (σ i ^ 2)) := by
  have hprob : ∀ i, IsProbabilityMeasure
      (mix (q i) (Measure.dirac (0 : ℝ)) (Measure.dirac (m i))) :=
    fun i => mix_isProbabilityMeasure (q i) (hq i) _ _
  simp_rw [mix_gaussian_eq_bind]
  rw [pi_bind_gaussian_eq_shiftMix]
  exact hockeyStick_shiftMix _ σ hσ hε

/-- **Conjecture 12** (Lebeda, Regehr, Kamath, Steinke, SaTML 2025). -/
theorem conjecture_twelve (k : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    hockeyStick ε (Measure.pi fun _ : Fin k => gaussianReal 0 (σ ^ 2))
        (Measure.pi fun _ : Fin k => mix q (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)))
      ≤ hockeyStick ε
        (Measure.pi fun _ : Fin k => mix q (gaussianReal 0 (σ ^ 2)) (gaussianReal 1 (σ ^ 2)))
        (Measure.pi fun _ : Fin k => gaussianReal 0 (σ ^ 2)) :=
  remove_dominates_add_pipeline (fun _ => q) (fun _ => hq) (fun _ => 1) (fun _ => σ)
    (fun _ => hσ) hε

end DPLean
