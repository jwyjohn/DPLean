import DPLean.OneDirection.Conjecture12
import DPLean.OneDirection.ImpliedGDP
import DPLean.OneDirection.SampledStep

/-!
# Adaptive DP-SGD: one direction gives the full privacy curve

The mechanism runs `T` adaptive steps on a data set `D` of units. A unit can be one example or
all data of one patient. In step `t` the contribution of the unit `u` is `g t hist u`; it can
depend on all earlier outputs `hist`, and its norm is at most `C t`. The step samples each unit
with rate `q t` and adds `N(0, σ t² I)`. The parameters can change from step to step, so the
steps can be SFT steps, then reward-model or RL steps, then distillation steps on the same data.

The main theorem joins `Conjecture12.lean`, `Dominate.lean` and `SampledStep.lean`: for each
`ε ≥ 0` the remove curve of a scalar product pair (`removeCurve`) bounds the mechanism in both
directions.

Limits.
* The outputs of an adaptive run can be dependent. The scalar product pair is not the law of the
  run. It is the worst case over all algorithms with the same rates, noise and norm bounds.
* For one fixed algorithm, its own add divergence can be larger than its own remove divergence.
  Both are at most `removeCurve`.
* The one-point results need a certified point of `removeCurve`, that is, a point from an
  accountant for the worst-case pair. An arbitrary valid `(ε₀, δ₀)` guarantee of one given run is
  not sufficient.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Helpers -/

/-- The law of `s h + x`, with `x` drawn from `μ`, depends measurably on `h`. -/
lemma SGD.measurable_map_add_left {A : Type*} [MeasurableSpace A] {s : A → E} (hs : Measurable s)
    (μ : Measure E) [SFinite μ] : Measurable fun a => μ.map fun x => s a + x := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : ∀ a, (μ.map fun x => s a + x) S = μ (Prod.mk a ⁻¹' {p | s p.1 + p.2 ∈ S}) :=
    fun a => Measure.map_apply (measurable_const_add _) hS
  simp_rw [e]
  exact measurable_measure_prodMk_left (((hs.comp measurable_fst).add measurable_snd) hS)

omit [DecidableEq U] in
/-- One sampled step depends measurably on a parameter of the contributions. -/
lemma SGD.measurable_sampledStep {A : Type*} [MeasurableSpace A] (q : ℝ≥0∞) (σ : ℝ) (D : Finset U)
    {g : A → U → E} (hg : ∀ u, Measurable fun a => g a u) :
    Measurable fun a => sampledStep q σ D (g a) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  -- The mask space is finite, so the mixture over the masks is a finite sum.
  have e : ∀ a, sampledStep q σ D (g a) S = ∑ b : U → Bool,
      ((isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g a u) + x) S
        * bernoulliMask U q {b} := fun a => by
    rw [sampledStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp_rw [e]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul_const ?_ _
  exact (Measure.measurable_coe hS).comp
    (SGD.measurable_map_add_left (Finset.measurable_fun_sum _ fun u _ => hg u) _)

omit [DecidableEq U] in
lemma SGD.isProbabilityMeasure_sampledStep {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) (D : Finset U)
    (g : U → E) : IsProbabilityMeasure (sampledStep q σ D g) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  constructor
  have h : ∀ b : U → Bool,
      ((isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g u) + x) univ = 1 := fun b => by
    rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ]
    simp
  rw [sampledStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp [h]

lemma SGD.isProbabilityMeasure_pairP {q : ℝ≥0∞} (hq : q ≤ 1) (C : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (pairP q C σ) :=
  mix_isProbabilityMeasure q hq _ _

/-- If a function `f` of the output of step `t` has the law `ν t` for each history, then the
values of `f` along the transcript are independent with the laws `ν t`. -/
theorem SGD.adaptiveRun_map_eq_pi {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)] {f : Y → Z}
    (hf : Measurable f) (ν : ℕ → Measure Z) [∀ t, IsProbabilityMeasure (ν t)]
    (h : ∀ t hist, (κ t hist).map f = ν t) (T : ℕ) :
    (adaptiveRun κ T).map (fun y i => f (y i)) = Measure.pi fun t : Fin T => ν t := by
  induction T with
  | zero =>
    refine (Measure.pi_eq fun s hs => ?_).symm
    have : univ.pi s = univ := by ext x; simp
    rw [this, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  | succ T ih =>
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hsnoc : Measurable fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using measurable_snd
      · simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
    have hF : Measurable fun (y : Fin T → Y) i => f (y i) := by fun_prop
    have hB : MeasurableSet (univ.pi fun i : Fin T => s i.castSucc) :=
      MeasurableSet.univ_pi fun i => hs _
    -- The preimage of a box is the product of a set of histories and a set of last outputs.
    have hpre : (fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) ⁻¹'
        ((fun (y : Fin (T + 1) → Y) i => f (y i)) ⁻¹' univ.pi s)
        = ((fun (y : Fin T → Y) i => f (y i)) ⁻¹' univ.pi fun i => s i.castSucc)
          ×ˢ (f ⁻¹' s (Fin.last T)) := by
      ext p
      simp [Fin.forall_fin_succ']
    have hlast : ∀ x, κ T x (f ⁻¹' s (Fin.last T)) = ν T (s (Fin.last T)) := fun x => by
      rw [← h T x, Measure.map_apply hf (hs _)]
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), adaptiveRun,
      Measure.map_apply hsnoc ((MeasurableSet.univ_pi hs).preimage (by fun_prop)), hpre,
      Measure.compProd_apply_prod (hF hB) (hf (hs _))]
    simp_rw [hlast]
    rw [setLIntegral_const, ← Measure.map_apply hF hB, ih, Measure.pi_pi, Fin.prod_univ_castSucc,
      mul_comm]
    simp

/-! ### The mechanism -/

/-- The step kernel of adaptive DP-SGD. -/
noncomputable def sgdKernel (q : ℕ → ℝ≥0∞) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (D : Finset U) (hg : ∀ t u, Measurable fun h => g t h u) (t : ℕ) : Kernel (Fin t → E) E where
  toFun h := sampledStep (q t) (σ t) D (g t h)
  measurable' := SGD.measurable_sampledStep (q t) (σ t) D (hg t)

omit [DecidableEq U] in
theorem isMarkovKernel_sgdKernel {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (σ : ℕ → ℝ≥0)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (D : Finset U)
    (hg : ∀ t u, Measurable fun h => g t h u) (t : ℕ) :
    IsMarkovKernel (sgdKernel q σ g D hg t) :=
  ⟨fun h => SGD.isProbabilityMeasure_sampledStep (hq t) (σ t) D (g t h)⟩

/-- The transcript of `T` steps of adaptive DP-SGD on the units of `D`. -/
noncomputable def dpsgd (q : ℕ → ℝ≥0∞) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) : Measure (Fin T → E) :=
  adaptiveRun (sgdKernel q σ g D hg) T

omit [DecidableEq U] in
theorem isProbabilityMeasure_dpsgd {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (σ : ℕ → ℝ≥0)
    {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ)
    (D : Finset U) : IsProbabilityMeasure (dpsgd q σ g hg T D) := by
  have := isMarkovKernel_sgdKernel hq σ g D hg
  exact adaptiveRun_isProbabilityMeasure _ T

/-- The remove curve of `T` steps: the hockey-stick divergence of the product pair. -/
noncomputable def removeCurve (q : ℕ → ℝ≥0∞) (C : ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (Measure.pi fun t : Fin T => pairP (q t) (C t) (σ t))
    (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))

/-- The remove pair of the mechanism is dominated by the product pair, for each real `ε`. -/
theorem dominates_dpsgd_remove {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ C t) :
    Dominates (Measure.pi fun t : Fin T => pairP (q t) (C t) (σ t))
      (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2)) (dpsgd q σ g hg T D)
      (dpsgd q σ g hg T (D.erase u₀)) := by
  have := isMarkovKernel_sgdKernel hq σ g D hg
  have := isMarkovKernel_sgdKernel hq σ g (D.erase u₀) hg
  have := fun t => SGD.isProbabilityMeasure_pairP (hq t) (C t) (σ t)
  have h : ∀ t hist, Dominates (pairP (q t) (C t) (σ t)) (gaussianReal 0 (σ t ^ 2))
      (sgdKernel q σ g D hg t hist) (sgdKernel q σ g (D.erase u₀) hg t hist) := fun t hist =>
    dominates_sampledStep_remove (hq t) (hσ t) D (g t hist) hu (hC t hist)
  exact dominates_adaptiveRun h T

/-- The add pair of the mechanism is dominated by the swapped product pair. -/
theorem dominates_dpsgd_add {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ C t) :
    Dominates (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
      (Measure.pi fun t : Fin T => pairP (q t) (C t) (σ t)) (dpsgd q σ g hg T (D.erase u₀))
      (dpsgd q σ g hg T D) := by
  have := isMarkovKernel_sgdKernel hq σ g D hg
  have := isMarkovKernel_sgdKernel hq σ g (D.erase u₀) hg
  have := fun t => SGD.isProbabilityMeasure_pairP (hq t) (C t) (σ t)
  have h : ∀ t hist, Dominates (gaussianReal 0 (σ t ^ 2)) (pairP (q t) (C t) (σ t))
      (sgdKernel q σ g (D.erase u₀) hg t hist) (sgdKernel q σ g D hg t hist) := fun t hist =>
    dominates_sampledStep_add (hq t) (hσ t) D (g t hist) hu (hC t hist)
  exact dominates_adaptiveRun h T

/-- The product of the scalar pairs is a random shift plus Gaussian noise. -/
theorem exists_pi_pairP_eq_shiftMix {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (C : ℕ → ℝ)
    (σ : ℕ → ℝ≥0) (T : ℕ) :
    ∃ π : Measure (Fin T → ℝ), IsProbabilityMeasure π ∧
      (Measure.pi fun t : Fin T => pairP (q t) (C t) (σ t)) = shiftMix π fun t => σ t := by
  have hprob : ∀ t : Fin T, IsProbabilityMeasure
      (mix (q t) (Measure.dirac (0 : ℝ)) (Measure.dirac (C t))) :=
    fun t => mix_isProbabilityMeasure (q t) (hq t) _ _
  refine ⟨Measure.pi fun t : Fin T => mix (q t) (Measure.dirac 0) (Measure.dirac (C t)),
    inferInstance, ?_⟩
  simp_rw [pairP, mix_gaussian_eq_bind]
  exact pi_bind_gaussian_eq_shiftMix _ _

/-- **One direction is enough (mechanism form of Conjecture 12).** For adaptive DP-SGD with any
schedule of rates, noise and clipping norms, and for each `ε ≥ 0`, the remove curve bounds the
divergence in the remove direction and in the add direction. -/
theorem dpsgd_one_direction {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0)
    {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u)
    (T : ℕ) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (hC : ∀ t h, ‖g t h u₀‖ ≤ C t) {ε : ℝ}
    (hε : 0 ≤ ε) :
    hockeyStick ε (dpsgd q σ g hg T D) (dpsgd q σ g hg T (D.erase u₀)) ≤ removeCurve q C σ T ε ∧
      hockeyStick ε (dpsgd q σ g hg T (D.erase u₀)) (dpsgd q σ g hg T D)
        ≤ removeCurve q C σ T ε :=
  ⟨dominates_dpsgd_remove hq hσ hg T D hu hC ε,
    (dominates_dpsgd_add hq hσ hg T D hu hC ε).trans
      (remove_dominates_add_pipeline (fun t : Fin T => q t) (fun t => hq t) (fun t => C t)
        (fun t => σ t) (fun t => hσ t) hε)⟩

/-- **The remove curve is reached.** One fixed algorithm `g` and one fixed pair of data sets reach
the remove curve at all `ε` at the same time. So, with `dpsgd_one_direction`, for `ε ≥ 0` the remove
curve is the exact worst case over all algorithms with the norm bounds `C t`. For one given
algorithm, its own privacy curve can be smaller. -/
theorem dpsgd_remove_reached [Nonempty U] {e : E} (he : ‖e‖ = 1) {q : ℕ → ℝ≥0∞}
    (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t)
    (T : ℕ) :
    ∃ (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t u, Measurable fun h => g t h u)
      (D : Finset U) (u₀ : U), u₀ ∈ D ∧ (∀ t h u, ‖g t h u‖ ≤ C t) ∧
      ∀ ε : ℝ, hockeyStick ε (dpsgd q σ g hg T D) (dpsgd q σ g hg T (D.erase u₀)) =
        removeCurve q C σ T ε := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hg : ∀ (t : ℕ) (u : U), Measurable fun _ : Fin t → E => C t • e := fun _ _ =>
    measurable_const
  have hC : ∀ (t : ℕ) (_ : Fin t → E) (_ : U), ‖C t • e‖ ≤ C t := fun t _ _ => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hC0 t)]
  have hu : u₀ ∈ ({u₀} : Finset U) := Finset.mem_singleton_self u₀
  refine ⟨fun t _ _ => C t • e, hg, {u₀}, u₀, hu, hC, fun ε => le_antisymm
    (dominates_dpsgd_remove hq hσ hg T {u₀} hu (fun t h => hC t h u₀) ε) ?_⟩
  -- The coordinates in the direction `e` of the two transcripts are the scalar product pair.
  have hf : Measurable fun x : E => inner ℝ e x := by fun_prop
  have := isMarkovKernel_sgdKernel hq σ (fun t _ _ => C t • e) {u₀} hg
  have := isMarkovKernel_sgdKernel hq σ (fun t _ _ => C t • e) (({u₀} : Finset U).erase u₀) hg
  have := fun t => SGD.isProbabilityMeasure_pairP (hq t) (C t) (σ t)
  have h1 := SGD.adaptiveRun_map_eq_pi (sgdKernel q σ (fun t _ _ => C t • e) {u₀} hg) hf
    (fun t => pairP (q t) (C t) (σ t))
    (fun t _ => (sampledStep_reaches (hq t) (hσ t) (C t) he u₀).1) T
  have h2 := SGD.adaptiveRun_map_eq_pi
    (sgdKernel q σ (fun t _ _ => C t • e) (({u₀} : Finset U).erase u₀) hg) hf
    (fun t => gaussianReal 0 (σ t ^ 2)) (fun t _ => by
      have h := (sampledStep_reaches (hq t) (hσ t) (C t) he u₀).2
      rwa [← Finset.erase_singleton u₀] at h) T
  rw [removeCurve, ← h1, ← h2]
  exact hockeyStick_map_le ε _ _ (by fun_prop)

/-- **One reported point certifies DP-SGD below it.** Let an accountant report `(ε₀, δ₀)` for the
scalar remove pair (a bound on `removeCurve`, not only on the given run), with `ε₀ ≥ 0` and `δ₀ ≤ δ_Gauss(ε₀; μ)`. Then for each `ε ∈ [0, ε₀]` the mechanism is
`(ε, δ_Gauss(ε; μ))`-DP in both directions. -/
theorem dpsgd_one_point {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0)
    {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u)
    (T : ℕ) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D) (hC : ∀ t h, ‖g t h u₀‖ ≤ C t) {μ : ℝ}
    (hμ : 0 < μ) {ε₀ ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀)
    (hcert : removeCurve q C σ T ε₀ ≤ deltaGauss ε₀ μ) :
    SymIndist (Curve.approx ε (deltaGauss ε μ)) (dpsgd q σ g hg T D)
      (dpsgd q σ g hg T (D.erase u₀)) := by
  obtain ⟨π, hπ, h⟩ := exists_pi_pairP_eq_shiftMix hq C σ T
  have hrem := dominates_dpsgd_remove hq hσ hg T D hu hC ε
  have hadd := dominates_dpsgd_add hq hσ hg T D hu hC ε
  rw [removeCurve, h] at hcert
  rw [h] at hrem hadd
  exact ⟨hockeyStick_le_iff.1 (hadd.trans
      (one_point_certificate_add π _ (fun t => hσ t) hμ (by linarith) hcert)),
    hockeyStick_le_iff.1 (hrem.trans
      (one_point_certificate π _ (fun t => hσ t) hμ hε₀ hcert))⟩

/-- **The attack bound from one reported point** of `removeCurve`. For a membership test `S` with false positive
rate at least `Φ(-ε₀/μ - μ/2)`, the true positive rate is at most the GDP power
`Φ(Φ⁻¹(FPR) + μ)`. -/
theorem dpsgd_attack_bound {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) (D : Finset U) {u₀ : U} (hu : u₀ ∈ D)
    (hC : ∀ t h, ‖g t h u₀‖ ≤ C t) {μ : ℝ} (hμ : 0 < μ) {ε₀ : ℝ}
    (hcert : removeCurve q C σ T ε₀ ≤ deltaGauss ε₀ μ) {S : Set (Fin T → E)}
    (hS : MeasurableSet S)
    (hfpr : Curve.stdNormalCDF (-ε₀ / μ - μ / 2) ≤ dpsgd q σ g hg T (D.erase u₀) S) :
    dpsgd q σ g hg T D S ≤ Curve.gdp μ (dpsgd q σ g hg T (D.erase u₀) S) := by
  obtain ⟨π, hπ, h⟩ := exists_pi_pairP_eq_shiftMix hq C σ T
  have hrem := dominates_dpsgd_remove hq hσ hg T D hu hC
  rw [removeCurve, h] at hcert
  rw [h] at hrem
  have := isProbabilityMeasure_dpsgd hq σ hg T
  exact roc_of_profile hμ (fun ε hε => (hrem ε).trans
    (one_point_certificate π _ (fun t => hσ t) hμ hε hcert)) hS hfpr

end DPLean
