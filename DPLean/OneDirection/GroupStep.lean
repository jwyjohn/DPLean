import DPLean.OneDirection.Dominate
import DPLean.OneDirection.SampledStep
import DPLean.OneDirection.Mixtures

/-!
# One step of DP-SGD for a group of units (patient level)

A patient owns the records of a finite set `A`. The step samples each record on its own. The
pair (all records, records without `A`) is dominated by the scalar pair in which each record of
the patient gives the same contribution `C`: the shift is `C` times a binomial variable
(`patientStep q (fun _ : Fin n => C) σ` against `N(0, σ²)`, with `card A ≤ n`).

The proof uses Neyman–Pearson for the isotropic Gaussian pair. For an event `S` in `E`, one half
line `T` in `ℝ` has the same probability as `S` under centred noise, and `T` is at least as
probable as `S` after each shift. The half line does not depend on the shift, so it serves the
whole mixture.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian mechanism with a random shift: draw `j` with law `ρ`, output `a j + σ Z`. -/
noncomputable def shiftedIso {J : Type*} [MeasurableSpace J] (ρ : Measure J) (a : J → E) (σ : ℝ) :
    Measure E :=
  ρ.bind fun j => (isoGaussian E σ).map fun x => a j + x

/-- **One scalar event for all shifts.** For an event `S` in `E` there is an event `T` in `ℝ`
with the same probability under centred noise. For each shift `v` and each `C ≥ ‖v‖`, the
probability of `T` after the shift `C` is at least the probability of `S` after the shift `v`.
The event `T` does not depend on `v`. -/
private lemma exists_uniform_event_ge {σ : ℝ≥0} (hσ : σ ≠ 0) {S : Set E} (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      ∀ (v : E) (C : ℝ), ‖v‖ ≤ C →
        ((isoGaussian E σ).map fun x => v + x) S ≤ gaussianReal C (σ ^ 2) T := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hshift : ∀ v : E, ((isoGaussian E σ).map fun x => v + x) S
      ≤ Curve.gdp (‖v‖ / σ) (isoGaussian E σ S) := by
    intro v
    have h := (isoGaussian_isGDPNoise (E := E) hσ').shift v hS
    simpa only [add_comm] using h
  have hprob : ∀ v : E, IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) :=
    fun v => inferInstance
  rcases eq_or_ne (isoGaussian E σ S) 0 with h0 | h0
  · refine ⟨∅, MeasurableSet.empty, by simp [h0], fun v C _ => ?_⟩
    have h := hshift v
    rwa [h0, Curve.gdp_apply_zero, ← measure_empty (μ := gaussianReal C (σ ^ 2))] at h
  rcases eq_or_ne (isoGaussian E σ S) 1 with h1 | h1
  · exact ⟨univ, MeasurableSet.univ, by simp [h1],
      fun v C _ => by rw [measure_univ]; exact prob_le_one⟩
  -- the threshold `t` with `Φ t = N(0, σ² I) S`
  obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0)
    (lt_of_le_of_ne prob_le_one h1)
  refine ⟨Ici (-(σ * t)), measurableSet_Ici, ?_, fun v C hv => ?_⟩
  · rw [gaussianReal_Ici_eq_stdNormalCDF hσ, zero_div, add_zero, ht]
  · have h := hshift v
    rw [← ht, Curve.gdp_stdNormalCDF] at h
    rw [gaussianReal_Ici_eq_stdNormalCDF hσ]
    refine h.trans (Curve.stdNormalCDF_mono ?_)
    gcongr

/-- The version of `exists_uniform_event_ge` with a smaller probability after the shift. -/
private lemma exists_uniform_event_le {σ : ℝ≥0} (hσ : σ ≠ 0) {S : Set E} (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      ∀ (v : E) (C : ℝ), ‖v‖ ≤ C →
        gaussianReal C (σ ^ 2) T ≤ ((isoGaussian E σ).map fun x => v + x) S := by
  obtain ⟨T, hT, h0, h1⟩ := exists_uniform_event_ge hσ hS.compl
  refine ⟨Tᶜ, hT.compl, ?_, fun v C hv => ?_⟩
  · rw [prob_compl_eq_one_sub hT, h0, ← prob_compl_eq_one_sub hS.compl, compl_compl]
  · have : IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) := inferInstance
    rw [prob_compl_eq_one_sub hT, ← compl_compl S, prob_compl_eq_one_sub hS.compl]
    exact tsub_le_tsub_left (h1 v C hv) 1

/-- **Aligned shifts are the worst case, remove direction.** If `‖a j‖ ≤ w j` for all `j`, then
the scalar shifts `w` dominate the vector shifts `a`. -/
theorem dominates_shiftedIso_remove {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (ρ : Measure J) [IsProbabilityMeasure ρ] {a : J → E} {w : J → ℝ}
    (h : ∀ j, ‖a j‖ ≤ w j) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    Dominates (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
      (shiftedIso ρ a σ) (isoGaussian E σ) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := exists_uniform_event_ge hσ hS
  calc shiftedIso ρ a σ S ≤ (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) T := by
        rw [shiftedIso, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
          Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
        exact lintegral_mono fun j => h1 _ _ (h j)
    _ ≤ _ := apply_le_hockeyStick ε _ (gaussianReal 0 (σ ^ 2)) hT
    _ = _ := by rw [h0]

/-- **Aligned shifts are the worst case, add direction.** -/
theorem dominates_shiftedIso_add {J : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] (ρ : Measure J) [IsProbabilityMeasure ρ] {a : J → E} {w : J → ℝ}
    (h : ∀ j, ‖a j‖ ≤ w j) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    Dominates (gaussianReal 0 (σ ^ 2)) (ρ.bind fun j => gaussianReal (w j) (σ ^ 2))
      (isoGaussian E σ) (shiftedIso ρ a σ) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := exists_uniform_event_le hσ hS
  have hle : (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) T ≤ shiftedIso ρ a σ S := by
    rw [shiftedIso, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun j => h1 _ _ (h j)
  calc isoGaussian E σ S = gaussianReal 0 (σ ^ 2) T := h0.symm
    _ ≤ _ := apply_le_hockeyStick ε _ (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) hT
    _ ≤ _ := by gcongr

/-! ### Conditioning on the bits outside the group -/

/-- An injective choice of coordinates of a mask is a mask with the same rate. -/
private lemma bernoulliMask_map_comp {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {q : ℝ≥0∞} (hq : q ≤ 1) {f : W → V} (hf : Function.Injective f) :
    (bernoulliMask V q).map (fun b w => b (f w)) = bernoulliMask W q := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q hq _ _
  unfold bernoulliMask
  have h1 := (iIndepFun_pi (μ := fun _ : V => mix q (Measure.dirac false) (Measure.dirac true))
    (X := fun _ x => x) fun _ => aemeasurable_id).precomp hf
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ => Measurable.of_discrete.aemeasurable] at h1
  rw [h1]
  congr 1
  funext w
  exact (measurePreserving_eval
    (fun _ : V => mix q (Measure.dirac false) (Measure.dirac true)) (f w)).map_eq

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The step on `D` is a mixture over the bits `b'` outside `A`. For fixed `b'` it is a random
shift that depends on `n` other bits (`f` gives each record of `A` its bit), plus a
translation. -/
private lemma sampledStep_eq_bind_group {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) {n : ℕ} {D A : Finset U}
    (hA : A ⊆ D) (g : U → E) (f : {u // u ∈ A} ↪ Fin n) :
    sampledStep q σ D g = (bernoulliMask U q).bind fun b' =>
      (shiftedIso (bernoulliMask (Fin n) q)
        (fun b => ∑ u : {u // u ∈ A}, if b (f u) = true then g u else 0) σ).map
          fun x => (∑ u ∈ D \ A with b' u = true, g u) + x := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure q hq _ _
  have : Fact (q ≤ 1) := ⟨hq⟩
  -- the bit of `u` is the bit `inr (f u)` for `u ∈ A` and the bit `inl u` for `u ∉ A`
  set ι : U → U ⊕ Fin n := fun u => if h : u ∈ A then .inr (f ⟨u, h⟩) else .inl u with hιdef
  have hι : Function.Injective ι := by
    intro u v huv
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hιdef, hu, hv] at huv
    · exact huv
    · exact huv
  have hsum : ∀ (b' : U → Bool) (b : Fin n → Bool),
      (∑ u ∈ D with (Sum.elim b' b (ι u)) = true, g u)
        = (∑ u ∈ D \ A with b' u = true, g u)
          + ∑ u : {u // u ∈ A}, if b (f u) = true then g u else 0 := by
    intro b' b
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sdiff hA]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp [hιdef, (Finset.mem_sdiff.1 hu).2]
    · rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [hιdef]
  have hprod : bernoulliMask U q = ((bernoulliMask U q).prod (bernoulliMask (Fin n) q)).map
      fun p u => Sum.elim p.1 p.2 (ι u) := by
    have h1 := (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : U ⊕ Fin n => mix q (Measure.dirac false) (Measure.dirac true))).map_eq
    have h2 := bernoulliMask_map_comp hq hι
    unfold bernoulliMask at h2 ⊢
    rw [← h1, Measure.map_map .of_discrete (MeasurableEquiv.measurable _)] at h2
    refine h2.symm.trans ?_
    congr 1
  have hadd : ∀ a : E, Measurable fun x : E => a + x := fun a => measurable_const_add a
  ext S hS
  rw [sampledStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  conv_lhs => rw [hprod]
  rw [lintegral_map .of_discrete .of_discrete, lintegral_prod _ Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b' => ?_
  rw [Measure.map_apply (hadd _) hS, shiftedIso,
    Measure.bind_apply (hadd _ hS) Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [hsum, Measure.map_apply (hadd _) hS, Measure.map_apply (hadd _) (hadd _ hS)]
  congr 1
  ext x
  simp [add_assoc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype U] [DecidableEq U] in
/-- The shift of the group is at most `C` times the number of bits. -/
private lemma norm_groupShift_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} {A : Finset U} {g : U → E}
    (hg : ∀ u ∈ A, ‖g u‖ ≤ C) (f : {u // u ∈ A} ↪ Fin n) (b : Fin n → Bool) :
    ‖∑ u : {u // u ∈ A}, if b (f u) = true then g u else 0‖ ≤ ∑ j, if b j then C else 0 := by
  calc ‖∑ u : {u // u ∈ A}, if b (f u) = true then g u else 0‖
      ≤ ∑ u : {u // u ∈ A}, if b (f u) = true then C else 0 := by
        refine norm_sum_le_of_le _ fun u _ => ?_
        split_ifs
        · exact hg u u.2
        · simp
    _ = ∑ j ∈ Finset.univ.map f, if b j = true then C else 0 := by rw [Finset.sum_map]
    _ ≤ ∑ j, if b j then C else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => by split_ifs <;> simp [hC]

omit [Fintype U] [DecidableEq U] in
/-- The records of a group of at most `n` records get different bits in `Fin n`. -/
private lemma exists_group_embedding {n : ℕ} {A : Finset U} (hn : A.card ≤ n) :
    Nonempty ({u // u ∈ A} ↪ Fin n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using hn)

/-- **One step, patient level, remove direction.** -/
theorem dominates_groupStep_remove {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    (hC : 0 ≤ C) {n : ℕ} (D A : Finset U) (hA : A ⊆ D) (hn : A.card ≤ n) (g : U → E)
    (hg : ∀ u ∈ A, ‖g u‖ ≤ C) :
    Dominates (patientStep q (fun _ : Fin n => C) σ) (gaussianReal 0 (σ ^ 2))
      (sampledStep q σ D g) (sampledStep q σ (D \ A) g) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨f⟩ := exists_group_embedding hn
  rw [sampledStep_eq_bind_group hq σ hA g f]
  exact Dominates.bind _ .of_discrete .of_discrete fun b' =>
    (dominates_shiftedIso_remove _ (norm_groupShift_le hC hg f) hσ).map_const_add _

/-- **One step, patient level, add direction.** -/
theorem dominates_groupStep_add {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    (hC : 0 ≤ C) {n : ℕ} (D A : Finset U) (hA : A ⊆ D) (hn : A.card ≤ n) (g : U → E)
    (hg : ∀ u ∈ A, ‖g u‖ ≤ C) :
    Dominates (gaussianReal 0 (σ ^ 2)) (patientStep q (fun _ : Fin n => C) σ)
      (sampledStep q σ (D \ A) g) (sampledStep q σ D g) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨f⟩ := exists_group_embedding hn
  rw [sampledStep_eq_bind_group hq σ hA g f]
  exact Dominates.bind _ .of_discrete .of_discrete fun b' =>
    (dominates_shiftedIso_add _ (norm_groupShift_le hC hg f) hσ).map_const_add _

/-- The scalar pair is reached by a patient with exactly `card A` records that all give the
contribution `C • e`. -/
theorem groupStep_reaches {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (C : ℝ) {e : E}
    (he : ‖e‖ = 1) (A : Finset U) :
    (sampledStep q σ A (fun _ => C • e)).map (fun x => inner ℝ e x)
        = patientStep q (fun _ : Fin A.card => C) σ ∧
      (sampledStep q σ (∅ : Finset U) (fun _ => C • e)).map (fun x => inner ℝ e x)
        = gaussianReal 0 (σ ^ 2) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  constructor
  · -- the bits of the records of `A` are the bits of `Fin A.card`
    have hinj : Function.Injective fun j : Fin A.card => (A.equivFin.symm j : U) :=
      Subtype.val_injective.comp A.equivFin.symm.injective
    have hshift : ∀ b : U → Bool,
        ((isoGaussian E σ).map fun x => (∑ u ∈ A with b u = true, C • e) + x).map
            (fun x => inner ℝ e x)
          = gaussianReal (∑ j : Fin A.card, if b (A.equivFin.symm j) then C else 0) (σ ^ 2) := by
      intro b
      have h1 : ∑ j : Fin A.card, (if b (A.equivFin.symm j) then C else 0)
          = inner ℝ e (∑ u ∈ A with b u = true, C • e) := by
        rw [Equiv.sum_comp A.equivFin.symm (fun u : {u // u ∈ A} => if b u then C else 0),
          Finset.sum_coe_sort A (fun u => if b u then C else 0), inner_sum, Finset.sum_filter]
        simp [real_inner_smul_right, he]
      have h2 : (fun x : E => inner ℝ e x) ∘ (fun x => (∑ u ∈ A with b u = true, C • e) + x)
          = (fun y : ℝ => inner ℝ e (∑ u ∈ A with b u = true, C • e) + y) ∘
            fun x : E => inner ℝ e x := by
        funext x
        simp only [Function.comp_apply, inner_add_right]
      rw [Measure.map_map hin (by fun_prop), h2, ← Measure.map_map (by fun_prop) hin,
        isoGaussian_map_inner σ he, gaussianReal_map_const_add, zero_add, h1]
    ext S hS
    rw [Measure.map_apply hin hS, sampledStep,
      Measure.bind_apply (hin hS) Measurable.of_discrete.aemeasurable, patientStep,
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      ← bernoulliMask_map_comp (V := U) hq hinj, lintegral_map .of_discrete .of_discrete]
    refine lintegral_congr fun b => ?_
    rw [← hshift b, Measure.map_apply hin hS]
  · simp only [sampledStep, Finset.filter_empty, Finset.sum_empty, zero_add, Measure.map_id',
      Measure.bind_const, measure_univ, one_smul]
    exact isoGaussian_map_inner σ he

end DPLean
