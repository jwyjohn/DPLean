import DPLean.OneDirection.DPSGD
import DPLean.OneDirection.GroupStep

/-!
# Adaptive DP-SGD at the patient level

A patient (or a family, a hospital, any group) owns at most `n` records. The training samples
records, not patients. The theorems give the exact worst-case privacy curve of `T` adaptive
steps, show that the remove direction is the larger one for each `ε ≥ 0`, and give the
one-point certificate. As in `DPSGD.lean`, the certificate needs a point of the worst-case curve
`patientCurve`; a valid guarantee of one given run is not sufficient.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Helpers -/

/-- A copy of `SGD.adaptiveRun_map_eq_pi` from `DPSGD.lean`: if a function `f` of the output of
step `t` has the law `ν t` for each history, then the values of `f` along the transcript are
independent with the laws `ν t`. -/
private lemma SGD.adaptiveRun_map_eq_pi_aux {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z]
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

lemma SGD.isProbabilityMeasure_patientStep {J : Type*} [Fintype J] {q : ℝ≥0∞} (hq : q ≤ 1)
    (a : J → ℝ) (σ : ℝ≥0) : IsProbabilityMeasure (patientStep q a σ) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  constructor
  rw [patientStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp

/-- One patient step is a random scalar shift plus Gaussian noise. -/
lemma SGD.patientStep_eq_bind {J : Type*} [Fintype J] (q : ℝ≥0∞) (a : J → ℝ) (σ : ℝ≥0) :
    patientStep q a σ = ((bernoulliMask J q).map fun b => ∑ j, if b j then a j else 0).bind
      fun u => gaussianReal u (σ ^ 2) := by
  have hm := measurable_gaussianReal_mean (σ ^ 2)
  ext S hS
  have hmS : Measurable fun u => gaussianReal u (σ ^ 2) S := (Measure.measurable_coe hS).comp hm
  rw [patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS hm.aemeasurable, lintegral_map hmS .of_discrete]

/-- The product of the patient steps is a random shift plus Gaussian noise. -/
theorem exists_pi_patientStep_eq_shiftMix {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (n : ℕ)
    (C : ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ) :
    ∃ π : Measure (Fin T → ℝ), IsProbabilityMeasure π ∧
      (Measure.pi fun t : Fin T => patientStep (q t) (fun _ : Fin n => C t) (σ t))
        = shiftMix π fun t => σ t := by
  have hprob : ∀ t : Fin T, IsProbabilityMeasure ((bernoulliMask (Fin n) (q t)).map
      fun b => ∑ j, if b j then C t else 0) := fun t =>
    haveI : Fact (q t ≤ 1) := ⟨hq t⟩
    inferInstance
  refine ⟨Measure.pi fun t : Fin T => (bernoulliMask (Fin n) (q t)).map
    fun b => ∑ j, if b j then C t else 0, inferInstance, ?_⟩
  simp_rw [SGD.patientStep_eq_bind]
  exact pi_bind_gaussian_eq_shiftMix _ _

/-- The remove pair of the patient is dominated by the product pair, for each real `ε`. -/
theorem dominates_patient_remove {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) {n : ℕ} (D A : Finset U) (hA : A ⊆ D)
    (hn : A.card ≤ n) (hC : ∀ t h, ∀ u ∈ A, ‖g t h u‖ ≤ C t) :
    Dominates (Measure.pi fun t : Fin T => patientStep (q t) (fun _ : Fin n => C t) (σ t))
      (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2)) (dpsgd q σ g hg T D)
      (dpsgd q σ g hg T (D \ A)) := by
  have := isMarkovKernel_sgdKernel hq σ g D hg
  have := isMarkovKernel_sgdKernel hq σ g (D \ A) hg
  have := fun t => SGD.isProbabilityMeasure_patientStep (hq t) (fun _ : Fin n => C t) (σ t)
  have h : ∀ t hist, Dominates (patientStep (q t) (fun _ : Fin n => C t) (σ t))
      (gaussianReal 0 (σ t ^ 2)) (sgdKernel q σ g D hg t hist)
      (sgdKernel q σ g (D \ A) hg t hist) := fun t hist =>
    dominates_groupStep_remove (hq t) (hσ t) (hC0 t) D A hA hn (g t hist) (hC t hist)
  exact dominates_adaptiveRun h T

/-- The add pair of the patient is dominated by the swapped product pair. -/
theorem dominates_patient_add {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) {n : ℕ} (D A : Finset U) (hA : A ⊆ D)
    (hn : A.card ≤ n) (hC : ∀ t h, ∀ u ∈ A, ‖g t h u‖ ≤ C t) :
    Dominates (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
      (Measure.pi fun t : Fin T => patientStep (q t) (fun _ : Fin n => C t) (σ t))
      (dpsgd q σ g hg T (D \ A)) (dpsgd q σ g hg T D) := by
  have := isMarkovKernel_sgdKernel hq σ g D hg
  have := isMarkovKernel_sgdKernel hq σ g (D \ A) hg
  have := fun t => SGD.isProbabilityMeasure_patientStep (hq t) (fun _ : Fin n => C t) (σ t)
  have h : ∀ t hist, Dominates (gaussianReal 0 (σ t ^ 2))
      (patientStep (q t) (fun _ : Fin n => C t) (σ t)) (sgdKernel q σ g (D \ A) hg t hist)
      (sgdKernel q σ g D hg t hist) := fun t hist =>
    dominates_groupStep_add (hq t) (hσ t) (hC0 t) D A hA hn (g t hist) (hC t hist)
  exact dominates_adaptiveRun h T

/-! ### The patient-level curve -/

/-- The patient-level remove curve of `T` steps, for patients with at most `n` records. -/
noncomputable def patientCurve (n : ℕ) (q : ℕ → ℝ≥0∞) (C : ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (Measure.pi fun t : Fin T => patientStep (q t) (fun _ : Fin n => C t) (σ t))
    (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))

/-- **One direction is enough at the patient level.** -/
theorem patient_one_direction {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) {n : ℕ} (D A : Finset U) (hA : A ⊆ D)
    (hn : A.card ≤ n) (hC : ∀ t h, ∀ u ∈ A, ‖g t h u‖ ≤ C t) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (dpsgd q σ g hg T D) (dpsgd q σ g hg T (D \ A)) ≤ patientCurve n q C σ T ε ∧
      hockeyStick ε (dpsgd q σ g hg T (D \ A)) (dpsgd q σ g hg T D)
        ≤ patientCurve n q C σ T ε :=
  ⟨dominates_patient_remove hq hσ hC0 hg T D A hA hn hC ε,
    (dominates_patient_add hq hσ hC0 hg T D A hA hn hC ε).trans
      (remove_dominates_add_patient (fun t : Fin T => q t) (fun t => hq t)
        (fun t (_ : Fin n) => C t) (fun t => σ t) (fun t => hσ t) hε)⟩

/-- **The patient-level curve is reached** by a patient with `n` records. One fixed algorithm `g`
and one fixed pair of data sets reach the curve at all `ε` at the same time. So, with
`patient_one_direction`, for `ε ≥ 0` the curve is the exact worst case over all algorithms with the
norm bounds `C t`. For one given algorithm, its own privacy curve can be smaller. -/
theorem patient_remove_reached {e : E} (he : ‖e‖ = 1) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1)
    {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) (T : ℕ) {n : ℕ}
    (hn : n ≤ Fintype.card U) :
    ∃ (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t u, Measurable fun h => g t h u)
      (D A : Finset U), A ⊆ D ∧ A.card = n ∧ (∀ t h u, ‖g t h u‖ ≤ C t) ∧
      ∀ ε : ℝ, hockeyStick ε (dpsgd q σ g hg T D) (dpsgd q σ g hg T (D \ A)) =
        patientCurve n q C σ T ε := by
  obtain ⟨A, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset U)) hn
  have hg : ∀ (t : ℕ) (u : U), Measurable fun _ : Fin t → E => C t • e := fun _ _ =>
    measurable_const
  have hC : ∀ (t : ℕ) (_ : Fin t → E) (_ : U), ‖C t • e‖ ≤ C t := fun t _ _ => by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hC0 t)]
  refine ⟨fun t _ _ => C t • e, hg, A, A, Finset.Subset.refl A, rfl, hC, fun ε => le_antisymm
    (dominates_patient_remove hq hσ hC0 hg T A A (Finset.Subset.refl A) le_rfl
      (fun t h u _ => hC t h u) ε) ?_⟩
  -- The coordinates in the direction `e` of the two transcripts are the scalar product pair.
  have hf : Measurable fun x : E => inner ℝ e x := by fun_prop
  have := isMarkovKernel_sgdKernel hq σ (fun t _ _ => C t • e) A hg
  have := isMarkovKernel_sgdKernel hq σ (fun t _ _ => C t • e) (A \ A) hg
  have := fun t => SGD.isProbabilityMeasure_patientStep (hq t) (fun _ : Fin A.card => C t) (σ t)
  have h1 := SGD.adaptiveRun_map_eq_pi_aux (sgdKernel q σ (fun t _ _ => C t • e) A hg) hf
    (fun t => patientStep (q t) (fun _ : Fin A.card => C t) (σ t))
    (fun t _ => (groupStep_reaches (hq t) (hσ t) (C t) he A).1) T
  have h2 := SGD.adaptiveRun_map_eq_pi_aux
    (sgdKernel q σ (fun t _ _ => C t • e) (A \ A) hg) hf
    (fun t => gaussianReal 0 (σ t ^ 2)) (fun t _ => by
      have h := (groupStep_reaches (hq t) (hσ t) (C t) he A).2
      rwa [← Finset.sdiff_self A] at h) T
  rw [patientCurve, ← h1, ← h2]
  exact hockeyStick_map_le ε _ _ (by fun_prop)

/-- **One reported point of `patientCurve` certifies the patient level below it.** -/
theorem patient_one_point {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) {n : ℕ} (D A : Finset U) (hA : A ⊆ D)
    (hn : A.card ≤ n) (hC : ∀ t h, ∀ u ∈ A, ‖g t h u‖ ≤ C t) {μ : ℝ} (hμ : 0 < μ) {ε₀ ε : ℝ}
    (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (hcert : patientCurve n q C σ T ε₀ ≤ deltaGauss ε₀ μ) :
    SymIndist (Curve.approx ε (deltaGauss ε μ)) (dpsgd q σ g hg T D)
      (dpsgd q σ g hg T (D \ A)) := by
  obtain ⟨π, hπ, h⟩ := exists_pi_patientStep_eq_shiftMix hq n C σ T
  have hrem := dominates_patient_remove hq hσ hC0 hg T D A hA hn hC ε
  have hadd := dominates_patient_add hq hσ hC0 hg T D A hA hn hC ε
  rw [patientCurve, h] at hcert
  rw [h] at hrem hadd
  exact ⟨hockeyStick_le_iff.1 (hadd.trans
      (one_point_certificate_add π _ (fun t => hσ t) hμ (by linarith) hcert)),
    hockeyStick_le_iff.1 (hrem.trans
      (one_point_certificate π _ (fun t => hσ t) hμ hε₀ hcert))⟩

/-- **The patient-level attack bound from one reported point of `patientCurve`.** -/
theorem patient_attack_bound {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ} (hC0 : ∀ t, 0 ≤ C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) {n : ℕ} (D A : Finset U) (hA : A ⊆ D)
    (hn : A.card ≤ n) (hC : ∀ t h, ∀ u ∈ A, ‖g t h u‖ ≤ C t) {μ : ℝ} (hμ : 0 < μ) {ε₀ : ℝ}
    (hcert : patientCurve n q C σ T ε₀ ≤ deltaGauss ε₀ μ) {S : Set (Fin T → E)}
    (hS : MeasurableSet S)
    (hfpr : Curve.stdNormalCDF (-ε₀ / μ - μ / 2) ≤ dpsgd q σ g hg T (D \ A) S) :
    dpsgd q σ g hg T D S ≤ Curve.gdp μ (dpsgd q σ g hg T (D \ A) S) := by
  obtain ⟨π, hπ, h⟩ := exists_pi_patientStep_eq_shiftMix hq n C σ T
  have hrem := dominates_patient_remove hq hσ hC0 hg T D A hA hn hC
  rw [patientCurve, h] at hcert
  rw [h] at hrem
  have : ∀ D' : Finset U, IsProbabilityMeasure (dpsgd q σ g hg T D') := fun D' =>
    haveI := isMarkovKernel_sgdKernel hq σ g D' hg
    adaptiveRun_isProbabilityMeasure _ T
  exact roc_of_profile hμ (fun ε hε => (hrem ε).trans
    (one_point_certificate π _ (fun t => hσ t) hμ hε hcert)) hS hfpr

end DPLean
