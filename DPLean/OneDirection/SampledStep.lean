import DPLean.OneDirection.Dominate
import DPLean.Core.GaussianMulti
import DPLean.Core.Sampling

/-!
# One step of DP-SGD with Poisson sampling

One step adds the clipped contributions `g u` of the sampled units `u`, and isotropic Gaussian
noise. The *remove* pair compares the step with the unit `u₀` in the data and the step without
it. The dominating pair is `((1 - q) N(0, σ²) + q N(C, σ²), N(0, σ²))`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One noisy step on the units of `D`: sample each unit with rate `q`, add the contributions
`g u` of the sampled units of `D`, add `N(0, σ² I)`. -/
noncomputable def sampledStep (q : ℝ≥0∞) (σ : ℝ) (D : Finset U) (g : U → E) : Measure E :=
  (bernoulliMask U q).bind fun b =>
    (isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g u) + x

/-- The remove pair of one step. -/
noncomputable def pairP (q : ℝ≥0∞) (C : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  mix q (gaussianReal 0 (σ ^ 2)) (gaussianReal C (σ ^ 2))

/-! ### Hockey-stick divergence: mixtures and translations -/

section HockeyStick

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

/-- **The hockey-stick divergence of a bind is at most the pointwise bound.** Both sides are
mixed over the same probability measure `ρ`. -/
theorem hockeyStick_bind_le (ρ : Measure A) [IsProbabilityMeasure ρ] {K L : A → Measure Ω}
    (hK : Measurable K) (hL : Measurable L) {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ a, hockeyStick ε (K a) (L a) ≤ δ) :
    hockeyStick ε (ρ.bind K) (ρ.bind L) ≤ δ :=
  hockeyStick_le_iff.2 <|
    Indist.approx_bind_congr ρ ⟨L, hL⟩ ⟨K, hK⟩ fun a => hockeyStick_le_iff.1 (h a)

/-- Domination is stable under mixtures over the same probability measure. -/
theorem Dominates.bind {Ω' : Type*} [MeasurableSpace Ω'] {P Q : Measure Ω'} (ρ : Measure A)
    [IsProbabilityMeasure ρ] {K L : A → Measure Ω} (hK : Measurable K) (hL : Measurable L)
    (h : ∀ a, Dominates P Q (K a) (L a)) : Dominates P Q (ρ.bind K) (ρ.bind L) :=
  fun ε => hockeyStick_bind_le ρ hK hL fun a => h a ε

/-- **Translation invariance** of the hockey-stick divergence. -/
theorem hockeyStick_map_const_add {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (ε : ℝ) (P Q : Measure G) (a : G) :
    hockeyStick ε (P.map fun x => a + x) (Q.map fun x => a + x) = hockeyStick ε P Q :=
  hockeyStick_map_equiv ε P Q (MeasurableEquiv.addLeft a)

/-- A common translation keeps domination. -/
theorem Dominates.map_const_add {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {P Q : Measure Ω} {M N : Measure G} (h : Dominates P Q M N) (a : G) :
    Dominates P Q (M.map fun x => a + x) (N.map fun x => a + x) :=
  fun ε => (hockeyStick_map_const_add ε M N a).trans_le (h ε)

/-- The image of a mixture is the mixture of the images. -/
theorem mix_map {Ω' : Type*} [MeasurableSpace Ω'] (q : ℝ≥0∞) (R P : Measure Ω) {f : Ω → Ω'}
    (hf : Measurable f) : (mix q R P).map f = mix q (R.map f) (P.map f) := by
  ext S hS
  rw [Measure.map_apply hf hS, mix_apply, mix_apply, Measure.map_apply hf hS,
    Measure.map_apply hf hS]

end HockeyStick

/-! ### Isotropic noise against scalar noise -/

section Threshold

/-- The mass of a half line under scalar Gaussian noise with mean `a`. -/
theorem gaussianReal_Ici_eq_stdNormalCDF {σ : ℝ≥0} (hσ : σ ≠ 0) (a t : ℝ) :
    gaussianReal a (σ ^ 2) (Ici (-(σ * t))) = Curve.stdNormalCDF (t + a / σ) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  -- `N(a, σ²)` is the law of `a - σ G`
  have h : (gaussianReal 0 1).map (fun x => a + (-(σ : ℝ)) * x) = gaussianReal a (σ ^ 2) := by
    have h1 : (fun x : ℝ => a + (-(σ : ℝ)) * x) = (fun x => a + x) ∘ fun x => (-(σ : ℝ)) * x := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ici, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [mem_preimage, mem_Ici, mem_Iic]
  rw [← sub_le_iff_le_add' (a := x), le_div_iff₀ hσ']
  constructor <;> intro hx <;> linarith

/-- **Events with the same null probability.** For an event `S` in `E` there is an event `T` in
`ℝ` with the same probability under centred noise, and with a larger probability after a shift
(`‖v‖ ≤ C`). -/
theorem exists_scalar_event_ge {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} {v : E} (hv : ‖v‖ ≤ C) {S : Set E}
    (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      ((isoGaussian E σ).map fun x => v + x) S ≤ gaussianReal C (σ ^ 2) T := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hshift : ((isoGaussian E σ).map fun x => v + x) S
      ≤ Curve.gdp (‖v‖ / σ) (isoGaussian E σ S) := by
    have h := (isoGaussian_isGDPNoise (E := E) hσ').shift v hS
    simpa only [add_comm] using h
  have : IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) :=
    inferInstance
  rcases eq_or_ne (isoGaussian E σ S) 0 with h0 | h0
  · refine ⟨∅, MeasurableSet.empty, by simp [h0], ?_⟩
    rwa [h0, Curve.gdp_apply_zero, ← measure_empty (μ := gaussianReal C (σ ^ 2))] at hshift
  rcases eq_or_ne (isoGaussian E σ S) 1 with h1 | h1
  · exact ⟨univ, MeasurableSet.univ, by simp [h1], by rw [measure_univ]; exact prob_le_one⟩
  obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0)
    (lt_of_le_of_ne prob_le_one h1)
  refine ⟨Ici (-(σ * t)), measurableSet_Ici, ?_, ?_⟩
  · rw [gaussianReal_Ici_eq_stdNormalCDF hσ, zero_div, add_zero, ht]
  · rw [gaussianReal_Ici_eq_stdNormalCDF hσ]
    rw [← ht, Curve.gdp_stdNormalCDF] at hshift
    refine hshift.trans (Curve.stdNormalCDF_mono ?_)
    gcongr

/-- The version of `exists_scalar_event_ge` with a smaller probability after the shift. -/
theorem exists_scalar_event_le {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} {v : E} (hv : ‖v‖ ≤ C) {S : Set E}
    (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      gaussianReal C (σ ^ 2) T ≤ ((isoGaussian E σ).map fun x => v + x) S := by
  have : IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) :=
    inferInstance
  obtain ⟨T, hT, h0, h1⟩ := exists_scalar_event_ge hσ hv hS.compl
  refine ⟨Tᶜ, hT.compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub hT, h0, ← prob_compl_eq_one_sub hS.compl, compl_compl]
  · rw [prob_compl_eq_one_sub hT, ← compl_compl S, prob_compl_eq_one_sub hS.compl]
    exact tsub_le_tsub_left h1 1

/-- One sampled shift, remove direction. No condition on `q` is needed. -/
theorem dominates_mix_shift_remove (q : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} {v : E}
    (hv : ‖v‖ ≤ C) :
    Dominates (pairP q C σ) (gaussianReal 0 (σ ^ 2))
      (mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => v + x)) (isoGaussian E σ) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := exists_scalar_event_ge hσ hv hS
  calc mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => v + x) S
      ≤ pairP q C σ T := by
        rw [pairP, mix_apply, mix_apply, h0]
        gcongr
    _ ≤ _ := apply_le_hockeyStick ε _ (gaussianReal 0 (σ ^ 2)) hT
    _ = _ := by rw [h0]

/-- One sampled shift, add direction. No condition on `q` is needed. -/
theorem dominates_mix_shift_add (q : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} {v : E}
    (hv : ‖v‖ ≤ C) :
    Dominates (gaussianReal 0 (σ ^ 2)) (pairP q C σ) (isoGaussian E σ)
      (mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => v + x)) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := exists_scalar_event_le hσ hv hS
  have hle : pairP q C σ T
      ≤ mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => v + x) S := by
    rw [pairP, mix_apply, mix_apply, h0]
    gcongr
  calc isoGaussian E σ S = gaussianReal 0 (σ ^ 2) T := h0.symm
    _ ≤ _ := apply_le_hockeyStick ε _ (pairP q C σ) hT
    _ ≤ _ := by gcongr

/-- A coordinate of isotropic noise is scalar noise with the same standard deviation. -/
theorem isoGaussian_map_inner (σ : ℝ≥0) {e : E} (he : ‖e‖ = 1) :
    (isoGaussian E σ).map (fun x => inner ℝ e x) = gaussianReal 0 (σ ^ 2) := by
  have h1 : (stdGaussian E).map (innerSL ℝ e) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  have h2 : (fun x : E => inner ℝ e x) ∘ (fun x => (σ : ℝ) • x)
      = (fun y : ℝ => (σ : ℝ) * y) ∘ (innerSL ℝ e) := by
    funext x
    simp [real_inner_smul_right]
  rw [isoGaussian, Measure.map_map (by fun_prop) (by fun_prop), h2,
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

end Threshold

/-! ### Conditioning on the bits of the other units -/

/-- The step is a mixture over the mask `b`. The bit of `u₀` gives the inner mixture, the bits of
the other units give a translation. -/
theorem sampledStep_eq_bind_mix {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) (D : Finset U) (g : U → E)
    {u₀ : U} (hu : u₀ ∈ D) :
    sampledStep q σ D g = (bernoulliMask U q).bind fun b =>
      (mix q (isoGaussian E σ) ((isoGaussian E σ).map fun x => g u₀ + x)).map
        fun x => (∑ u ∈ D.erase u₀ with b u = true, g u) + x := by
  set K : Kernel (U → Bool) E :=
    ⟨fun b => (isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g u) + x, .of_discrete⟩
    with hKdef
  have hK : ∀ b, K b = (isoGaussian E σ).map fun x => (∑ u ∈ D with b u = true, g u) + x :=
    fun _ => rfl
  -- the sum when the bit of `u₀` is forced
  have hsum : ∀ (b : U → Bool) (c : Bool),
      (∑ u ∈ D with Function.update b u₀ c u = true, g u)
        = (∑ u ∈ D.erase u₀ with b u = true, g u) + if c then g u₀ else 0 := by
    intro b c
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_erase_add _ _ hu]
    congr 1
    · refine Finset.sum_congr rfl fun u hu' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu')]
    · rw [Function.update_self]
  have hset : ∀ (c : Bool) {S : Set E}, MeasurableSet S →
      (bernoulliMaskSet q u₀ c).bind K S
        = ∫⁻ b, K (Function.update b u₀ c) S ∂(bernoulliMask U q) := by
    intro c S hS
    rw [Measure.bind_apply hS K.aemeasurable, bernoulliMaskSet,
      lintegral_map (K.measurable_coe hS) .of_discrete]
  change (bernoulliMask U q).bind K = _
  ext S hS
  rw [bernoulliMask_bind_eq_mix hq u₀ K, mix_apply, hset false hS, hset true hS,
    Measure.bind_apply hS (Measurable.of_discrete).aemeasurable,
    ← lintegral_const_mul _ .of_discrete, ← lintegral_const_mul _ .of_discrete,
    ← lintegral_add_left .of_discrete]
  refine lintegral_congr fun b => ?_
  have hadd : ∀ a : E, Measurable fun x : E => a + x := fun a => measurable_const_add a
  rw [mix_map _ _ _ (hadd _), mix_apply, hK, hK, hsum, hsum, Measure.map_map (hadd _) (hadd _)]
  simp [Function.comp_def, add_assoc]

/-! ### The dominating pair of one step -/

/-- **One step, remove direction.** For a unit `u₀ ∈ D` with `‖g u₀‖ ≤ C`, the pair (with `u₀`,
without `u₀`) is dominated by `(pairP q C σ, N(0, σ²))`. -/
theorem dominates_sampledStep_remove {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    (D : Finset U) (g : U → E) {u₀ : U} (hu : u₀ ∈ D) (hg : ‖g u₀‖ ≤ C) :
    Dominates (pairP q C σ) (gaussianReal 0 (σ ^ 2)) (sampledStep q σ D g)
      (sampledStep q σ (D.erase u₀) g) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  rw [sampledStep_eq_bind_mix hq σ D g hu]
  exact Dominates.bind _ .of_discrete .of_discrete fun b =>
    (dominates_mix_shift_remove q hσ hg).map_const_add _

/-- **One step, add direction.** -/
theorem dominates_sampledStep_add {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ}
    (D : Finset U) (g : U → E) {u₀ : U} (hu : u₀ ∈ D) (hg : ‖g u₀‖ ≤ C) :
    Dominates (gaussianReal 0 (σ ^ 2)) (pairP q C σ) (sampledStep q σ (D.erase u₀) g)
      (sampledStep q σ D g) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  rw [sampledStep_eq_bind_mix hq σ D g hu]
  exact Dominates.bind _ .of_discrete .of_discrete fun b =>
    (dominates_mix_shift_add q hσ hg).map_const_add _

/-- The pair is reached: one unit with the contribution `C • e` (norm `|C|`). The map is the
coordinate in the direction `e`. -/
theorem sampledStep_reaches {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (C : ℝ) {e : E}
    (he : ‖e‖ = 1) (u₀ : U) :
    (sampledStep q σ {u₀} (fun _ => C • e)).map (fun x => inner ℝ e x) = pairP q C σ ∧
      (sampledStep q σ (∅ : Finset U) (fun _ => C • e)).map (fun x => inner ℝ e x)
        = gaussianReal 0 (σ ^ 2) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  constructor
  · -- no other units: the outer mixture is trivial
    have h : (fun x : E => inner ℝ e x) ∘ (fun x => C • e + x)
        = (fun y : ℝ => C + y) ∘ fun x : E => inner ℝ e x := by
      funext x
      simp [inner_add_right, real_inner_smul_right, he]
    rw [sampledStep_eq_bind_mix hq σ {u₀} _ (Finset.mem_singleton_self u₀)]
    simp only [Finset.erase_singleton, Finset.filter_empty, Finset.sum_empty, zero_add,
      Measure.map_id', Measure.bind_const, measure_univ, one_smul]
    rw [mix_map _ _ _ hin, Measure.map_map hin (by fun_prop), h,
      ← Measure.map_map (by fun_prop) hin, isoGaussian_map_inner σ he,
      gaussianReal_map_const_add, zero_add, pairP]
  · simp only [sampledStep, Finset.filter_empty, Finset.sum_empty, zero_add, Measure.map_id',
      Measure.bind_const, measure_univ, one_smul]
    exact isoGaussian_map_inner σ he

end DPLean
