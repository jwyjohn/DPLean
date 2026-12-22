import DPLean.OneDirection.PatientSGD

/-!
# Multi-group accounting: one run, one valid curve for each grouping

The step samples each unit with rate `q t` and releases `F (sampled units) + N(0, σ² I)`. The
aggregation map `F` is arbitrary (flat clipping, nested clipping, clipping per patient and per
hospital, …) and can depend on the history. For a protected group `A`, a *sensitivity profile* `s`
bounds the change of `F` when the units of `A` leave the sample:
`‖F S - F (S \ A)‖ ≤ s (card (S ∩ A))`. The profile must be monotone; without this condition the
bound is false.

For each grouping `j` with groups of at most `K j` units and with the profile `s j`, the scalar
pair with the shift `s j (Binomial(K j, q))` gives a valid upper bound on the privacy curve, for
each aggregation map with this profile (`multigroup_one_direction`). By the one-direction theorem,
the remove direction of the scalar pair bounds both directions for each `ε ≥ 0`. So the accountant
needs one direction only, for each grouping, for each clipping rule.

When is the curve of the scalar pair exact? `multigroup_reached`: take one group `A` with exactly
`K` units and monotone profiles with `s t 0 = 0`. Then one fixed aggregation map with these
profiles for `A` has the divergences of the scalar pair for each real `ε`: the remove curve in the
remove direction, and the add curve in the add direction. So for each `ε ≥ 0` the remove curve is
the exact worst case over all aggregation maps with these profiles for `A`. Limits:
* The curve of one given aggregation map can be smaller.
* The map that reaches the curve is for one group `A`. The file does not state that one map
  reaches the curves of several groups or of several groupings at the same time.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Helpers for one step -/

/-- **One scalar event for all shifts.** For an event `S` in `E` there is an event `T` in `ℝ` with
the same probability under centred noise. For each shift `v` with `‖v‖ ≤ C`, the probability of
`S` after the shift `v` is at most the probability of `T` after the shift `C`. -/
private theorem Profile.exists_uniform_event_ge {σ : ℝ≥0} (hσ : σ ≠ 0) {S : Set E}
    (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      ∀ (C : ℝ) (v : E), ‖v‖ ≤ C →
        ((isoGaussian E σ).map fun x => v + x) S ≤ gaussianReal C (σ ^ 2) T := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hshift : ∀ v : E, ((isoGaussian E σ).map fun x => v + x) S
      ≤ Curve.gdp (‖v‖ / σ) (isoGaussian E σ S) := fun v => by
    have h := (isoGaussian_isGDPNoise (E := E) hσ').shift v hS
    simpa only [add_comm] using h
  have hprob : ∀ v : E, IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) :=
    fun v => inferInstance
  rcases eq_or_ne (isoGaussian E σ S) 0 with h0 | h0
  · refine ⟨∅, MeasurableSet.empty, by simp [h0], fun C v _ => ?_⟩
    have h := hshift v
    rwa [h0, Curve.gdp_apply_zero, ← measure_empty (μ := gaussianReal C (σ ^ 2))] at h
  rcases eq_or_ne (isoGaussian E σ S) 1 with h1 | h1
  · exact ⟨univ, MeasurableSet.univ, by simp [h1], fun C v _ => by
      rw [measure_univ]; exact prob_le_one⟩
  obtain ⟨t, ht⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0)
    (lt_of_le_of_ne prob_le_one h1)
  refine ⟨Ici (-(σ * t)), measurableSet_Ici, ?_, fun C v hv => ?_⟩
  · rw [gaussianReal_Ici_eq_stdNormalCDF hσ, zero_div, add_zero, ht]
  · have h := hshift v
    rw [gaussianReal_Ici_eq_stdNormalCDF hσ]
    rw [← ht, Curve.gdp_stdNormalCDF] at h
    refine h.trans (Curve.stdNormalCDF_mono ?_)
    gcongr

/-- The version of `Profile.exists_uniform_event_ge` with smaller probabilities after the shifts. -/
private theorem Profile.exists_uniform_event_le {σ : ℝ≥0} (hσ : σ ≠ 0) {S : Set E}
    (hS : MeasurableSet S) :
    ∃ T : Set ℝ, MeasurableSet T ∧ gaussianReal 0 (σ ^ 2) T = isoGaussian E σ S ∧
      ∀ (C : ℝ) (v : E), ‖v‖ ≤ C →
        gaussianReal C (σ ^ 2) T ≤ ((isoGaussian E σ).map fun x => v + x) S := by
  obtain ⟨T, hT, h0, h1⟩ := Profile.exists_uniform_event_ge hσ hS.compl
  refine ⟨Tᶜ, hT.compl, ?_, fun C v hv => ?_⟩
  · rw [prob_compl_eq_one_sub hT, h0, ← prob_compl_eq_one_sub hS.compl, compl_compl]
  · have : IsProbabilityMeasure ((isoGaussian E σ).map fun x => v + x) := inferInstance
    rw [prob_compl_eq_one_sub hT, ← compl_compl S, prob_compl_eq_one_sub hS.compl]
    exact tsub_le_tsub_left (h1 C v hv) 1

/-- **Random shifts, remove direction.** If `‖a j‖ ≤ w j` for each `j`, then the scalar shifts
`w` dominate the vector shifts `a`. -/
private theorem Profile.dominates_randomShift_remove {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] (ρ : Measure J) {a : J → E} {w : J → ℝ} (h : ∀ j, ‖a j‖ ≤ w j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    Dominates (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
      (ρ.bind fun j => (isoGaussian E σ).map fun x => a j + x) (isoGaussian E σ) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := Profile.exists_uniform_event_ge hσ hS
  calc (ρ.bind fun j => (isoGaussian E σ).map fun x => a j + x) S
      ≤ (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) T := by
        rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
          Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
        exact lintegral_mono fun j => h1 (w j) (a j) (h j)
    _ ≤ _ := apply_le_hockeyStick ε _ (gaussianReal 0 (σ ^ 2)) hT
    _ = _ := by rw [h0]

/-- **Random shifts, add direction.** -/
private theorem Profile.dominates_randomShift_add {J : Type*} [MeasurableSpace J]
    [DiscreteMeasurableSpace J] (ρ : Measure J) {a : J → E} {w : J → ℝ} (h : ∀ j, ‖a j‖ ≤ w j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    Dominates (gaussianReal 0 (σ ^ 2)) (ρ.bind fun j => gaussianReal (w j) (σ ^ 2))
      (isoGaussian E σ) (ρ.bind fun j => (isoGaussian E σ).map fun x => a j + x) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  obtain ⟨T, hT, h0, h1⟩ := Profile.exists_uniform_event_le hσ hS
  have hle : (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) T
      ≤ (ρ.bind fun j => (isoGaussian E σ).map fun x => a j + x) S := by
    rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hT Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun j => h1 (w j) (a j) (h j)
  calc isoGaussian E σ S = gaussianReal 0 (σ ^ 2) T := h0.symm
    _ ≤ _ := apply_le_hockeyStick ε _ (ρ.bind fun j => gaussianReal (w j) (σ ^ 2)) hT
    _ ≤ _ := by gcongr

/-- The set of sampled units of a mask. -/
def sampledSet {U : Type*} [Fintype U] (b : U → Bool) : Finset U :=
  Finset.univ.filter fun u => b u = true

/-- Join the bits of two masks: the units of `A` read their bit from the mask `d` (through the
map `e`), the other units read their bit from the mask `c`. -/
private def Profile.joinMask {K : ℕ} (A : Finset U) (e : A → Fin K) (c : U → Bool)
    (d : Fin K → Bool) : U → Bool :=
  fun u => if h : u ∈ A then d (e ⟨u, h⟩) else c u

/-- **The bits of the group come from an independent mask.** For an injection `e`, the joined
mask of two independent masks is a Bernoulli mask. -/
private theorem Profile.bernoulliMask_eq_map_joinMask {q : ℝ≥0∞} (hq : q ≤ 1) {K : ℕ} (A : Finset U)
    {e : A → Fin K} (he : Function.Injective e) :
    bernoulliMask U q = ((bernoulliMask U q).prod (bernoulliMask (Fin K) q)).map
      fun p => Profile.joinMask A e p.1 p.2 := by
  set β : Measure Bool := mix q (Measure.dirac false) (Measure.dirac true)
  have hβ : IsProbabilityMeasure β := mix_isProbabilityMeasure q hq _ _
  -- the position of the bit of `u` in the joint mask on `U ⊕ Fin K`
  let f : U → U ⊕ Fin K := fun u => if h : u ∈ A then Sum.inr (e ⟨u, h⟩) else Sum.inl u
  have hf : Function.Injective f := by
    intro u v huv
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp only [f, hu, hv, dite_true, dite_false,
      Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at huv
    · simpa using he huv
    · exact huv
  -- the coordinates `f u` of the joint mask are independent with the law `β`
  have hind : iIndepFun (fun (i : U ⊕ Fin K) (x : U ⊕ Fin K → Bool) => x i)
      (Measure.pi fun _ : U ⊕ Fin K => β) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun u => (measurable_pi_apply (f u)).aemeasurable)).1 (hind.precomp hf)
  simp only [(measurePreserving_eval (fun _ : U ⊕ Fin K => β) _).map_eq] at h1
  -- the joint mask is a pair of independent masks
  have h2 := (measurePreserving_sumPiEquivProdPi fun _ : U ⊕ Fin K => β).map_eq
  change Measure.pi (fun _ => β) = ((Measure.pi fun _ => β).prod (Measure.pi fun _ => β)).map _
  rw [← h2, Measure.map_map .of_discrete (MeasurableEquiv.measurable _), ← h1]
  congr 1
  funext x u
  by_cases hu : u ∈ A <;> simp [f, Profile.joinMask, hu, MeasurableEquiv.sumPiEquivProdPi]

private lemma Profile.mem_sampledSet {U : Type*} [Fintype U] {b : U → Bool} {u : U} :
    u ∈ sampledSet b ↔ b u = true := by
  simp [sampledSet]

/-- Outside the group, the joined mask samples the same units as `c`. -/
private lemma Profile.sampledSet_joinMask_sdiff {K : ℕ} (A : Finset U) (e : A → Fin K)
    (c : U → Bool) (d : Fin K → Bool) :
    sampledSet (Profile.joinMask A e c d) \ A = sampledSet c \ A := by
  ext u
  by_cases hu : u ∈ A <;> simp [Profile.mem_sampledSet, Profile.joinMask, hu]

/-- The joined mask samples at most `card d` units of the group. -/
private lemma Profile.card_sampledSet_joinMask_inter_le {K : ℕ} (A : Finset U) {e : A → Fin K}
    (he : Function.Injective e) (c : U → Bool) (d : Fin K → Bool) :
    (sampledSet (Profile.joinMask A e c d) ∩ A).card ≤ (sampledSet d).card := by
  -- the sampled units of the group, as a set of elements of `A`
  let B : Finset A := Finset.univ.filter fun u => d (e u) = true
  have h1 : sampledSet (Profile.joinMask A e c d) ∩ A = B.map (Function.Embedding.subtype _) := by
    ext u
    by_cases hu : u ∈ A <;> simp [Profile.mem_sampledSet, Profile.joinMask, hu, B]
  have h2 : B.map ⟨e, he⟩ ⊆ sampledSet d := by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hk
    exact Profile.mem_sampledSet.2 (Finset.mem_filter.1 hu).2
  rw [h1, Finset.card_map, ← Finset.card_map ⟨e, he⟩]
  exact Finset.card_le_card h2

/-- One noisy step with a general aggregation map `F`. -/
noncomputable def aggStep (q : ℝ≥0∞) (σ : ℝ) (F : Finset U → E) : Measure E :=
  (bernoulliMask U q).bind fun b => (isoGaussian E σ).map fun x => F (sampledSet b) + x

/-- The scalar pair of a group with `K` units and the sensitivity profile `s`: the shift is
`s` of a binomial variable. -/
noncomputable def profileStep (K : ℕ) (q : ℝ≥0∞) (s : ℕ → ℝ) (σ : ℝ≥0) : Measure ℝ :=
  (bernoulliMask (Fin K) q).bind fun b => gaussianReal (s (sampledSet b).card) (σ ^ 2)

/-- **Conditioning on the bits of the other units.** The step is a mixture over the mask `c` of
the other units. The inner mixture is over the bits `d` of the group. It is a random shift
relative to the aggregate `F (sampledSet c \ A)` without the group. -/
private theorem Profile.aggStep_eq_bind {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ) (F : Finset U → E)
    (A : Finset U) {K : ℕ} {e : A → Fin K} (he : Function.Injective e) :
    aggStep q σ F = (bernoulliMask U q).bind fun c =>
      ((bernoulliMask (Fin K) q).bind fun d => (isoGaussian E σ).map fun x =>
        (F (sampledSet (Profile.joinMask A e c d)) - F (sampledSet c \ A)) + x).map
          fun x => F (sampledSet c \ A) + x := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have hadd : ∀ a : E, Measurable fun x : E => a + x := fun a => measurable_const_add a
  ext S hS
  rw [aggStep, Profile.bernoulliMask_eq_map_joinMask hq A he, Measure.bind_apply hS
    Measurable.of_discrete.aemeasurable, lintegral_map .of_discrete .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable,
    ← Profile.bernoulliMask_eq_map_joinMask hq A he,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun c => ?_
  rw [Measure.map_apply (hadd _) hS, Measure.bind_apply (hadd _ hS)
    Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun d => ?_
  rw [← Measure.map_apply (hadd _) hS, Measure.map_map (hadd _) (hadd _)]
  simp [Function.comp_def, ← add_assoc]

omit [Fintype U] [DecidableEq U] in
/-- A group with at most `K` units has an injection into `Fin K`. -/
private lemma Profile.exists_group_injection (A : Finset U) {K : ℕ} (hK : A.card ≤ K) :
    ∃ e : A → Fin K, Function.Injective e :=
  ⟨fun u => Fin.castLE hK (A.equivFin u),
    (Fin.castLE_injective hK).comp A.equivFin.injective⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the shift by the group is at most the profile of the sampled bits. -/
private lemma Profile.norm_shift_le {F : Finset U → E} {A : Finset U} {K : ℕ} {s : ℕ → ℝ}
    (hs : Monotone s) (hF : ∀ S, ‖F S - F (S \ A)‖ ≤ s (S ∩ A).card) {e : A → Fin K}
    (he : Function.Injective e) (c : U → Bool) (d : Fin K → Bool) :
    ‖F (sampledSet (Profile.joinMask A e c d)) - F (sampledSet c \ A)‖ ≤ s (sampledSet d).card := by
  have h := hF (sampledSet (Profile.joinMask A e c d))
  rw [Profile.sampledSet_joinMask_sdiff] at h
  exact h.trans (hs (Profile.card_sampledSet_joinMask_inter_le A he c d))

/-- **One step, general aggregation, remove direction.** -/
theorem dominates_aggStep_remove {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (F : Finset U → E)
    (A : Finset U) {K : ℕ} (hK : A.card ≤ K) {s : ℕ → ℝ} (hs : Monotone s)
    (hF : ∀ S, ‖F S - F (S \ A)‖ ≤ s (S ∩ A).card) :
    Dominates (profileStep K q s σ) (gaussianReal 0 (σ ^ 2)) (aggStep q σ F)
      (aggStep q σ fun S => F (S \ A)) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨e, he⟩ := Profile.exists_group_injection A hK
  rw [Profile.aggStep_eq_bind hq σ F A he]
  exact Dominates.bind _ .of_discrete .of_discrete fun c =>
    (Profile.dominates_randomShift_remove _ (Profile.norm_shift_le hs hF he c) hσ).map_const_add _

/-- **One step, general aggregation, add direction.** -/
theorem dominates_aggStep_add {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (F : Finset U → E)
    (A : Finset U) {K : ℕ} (hK : A.card ≤ K) {s : ℕ → ℝ} (hs : Monotone s)
    (hF : ∀ S, ‖F S - F (S \ A)‖ ≤ s (S ∩ A).card) :
    Dominates (gaussianReal 0 (σ ^ 2)) (profileStep K q s σ) (aggStep q σ fun S => F (S \ A))
      (aggStep q σ F) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨e, he⟩ := Profile.exists_group_injection A hK
  rw [Profile.aggStep_eq_bind hq σ F A he]
  exact Dominates.bind _ .of_discrete .of_discrete fun c =>
    (Profile.dominates_randomShift_add _ (Profile.norm_shift_le hs hF he c) hσ).map_const_add _

/-! ### Helpers for the adaptive run -/

/-- The law of `s h + x`, with `x` drawn from `μ`, depends measurably on `h`. -/
private lemma Profile.measurable_map_shift_left {A : Type*} [MeasurableSpace A] {s : A → E}
    (hs : Measurable s) (μ : Measure E) [SFinite μ] :
    Measurable fun a => μ.map fun x => s a + x := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : ∀ a, (μ.map fun x => s a + x) S = μ (Prod.mk a ⁻¹' {p | s p.1 + p.2 ∈ S}) :=
    fun a => Measure.map_apply (measurable_const_add _) hS
  simp_rw [e]
  exact measurable_measure_prodMk_left (((hs.comp measurable_fst).add measurable_snd) hS)

omit [DecidableEq U] in
/-- One step depends measurably on a parameter of the aggregation map. -/
private lemma Profile.measurable_aggStep {A : Type*} [MeasurableSpace A] (q : ℝ≥0∞) (σ : ℝ)
    {F : A → Finset U → E} (hF : ∀ S, Measurable fun a => F a S) :
    Measurable fun a => aggStep q σ (F a) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  -- the mask space is finite, so the mixture over the masks is a finite sum
  have e : ∀ a, aggStep q σ (F a) S = ∑ b : U → Bool,
      ((isoGaussian E σ).map fun x => F a (sampledSet b) + x) S * bernoulliMask U q {b} :=
    fun a => by
      rw [aggStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp_rw [e]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul_const ?_ _
  exact (Measure.measurable_coe hS).comp (Profile.measurable_map_shift_left (hF (sampledSet b)) _)

omit [DecidableEq U] in
private lemma Profile.isProbabilityMeasure_aggStep {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ)
    (F : Finset U → E) : IsProbabilityMeasure (aggStep q σ F) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  constructor
  have h : ∀ b : U → Bool,
      ((isoGaussian E σ).map fun x => F (sampledSet b) + x) univ = 1 := fun b => by
    rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ]
    simp
  rw [aggStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp [h]

private lemma Profile.isProbabilityMeasure_profileStep (K : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) (s : ℕ → ℝ)
    (σ : ℝ≥0) : IsProbabilityMeasure (profileStep K q s σ) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  constructor
  rw [profileStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp

/-- The step kernel of adaptive training with a general aggregation map. `F t h S` is the
aggregate of the sample `S` at step `t` after the history `h`. -/
noncomputable def aggKernel (q : ℕ → ℝ≥0∞) (σ : ℕ → ℝ≥0) (F : ∀ t : ℕ, (Fin t → E) → Finset U → E)
    (hF : ∀ t S, Measurable fun h => F t h S) (t : ℕ) : Kernel (Fin t → E) E where
  toFun h := aggStep (q t) (σ t) (F t h)
  measurable' := Profile.measurable_aggStep (q t) (σ t) (hF t)

omit [DecidableEq U] in
private lemma Profile.isMarkovKernel_aggKernel {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (σ : ℕ → ℝ≥0)
    (F : ∀ t : ℕ, (Fin t → E) → Finset U → E) (hF : ∀ t S, Measurable fun h => F t h S) (t : ℕ) :
    IsMarkovKernel (aggKernel q σ F hF t) :=
  ⟨fun h => Profile.isProbabilityMeasure_aggStep (hq t) (σ t) (F t h)⟩

/-- The transcript of `T` adaptive steps with a general aggregation map. -/
noncomputable def aggSGD (q : ℕ → ℝ≥0∞) (σ : ℕ → ℝ≥0) (F : ∀ t : ℕ, (Fin t → E) → Finset U → E)
    (hF : ∀ t S, Measurable fun h => F t h S) (T : ℕ) : Measure (Fin T → E) :=
  adaptiveRun (aggKernel q σ F hF) T

/-- The aggregation map after the data of the group `A` are removed. -/
def dropGroup (F : ∀ t : ℕ, (Fin t → E) → Finset U → E) (A : Finset U) :
    ∀ t : ℕ, (Fin t → E) → Finset U → E :=
  fun t h S => F t h (S \ A)

/-- The remove curve of the scalar product pair for groups of at most `K` units with the profiles
`s t`. It is a valid upper bound for each aggregation map with these profiles
(`multigroup_one_direction`). `multigroup_reached` gives the case in which it is reached. -/
noncomputable def profileCurve (K : ℕ) (q : ℕ → ℝ≥0∞) (s : ℕ → ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
    (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))

/-- The product of the scalar pairs is a sampled Gaussian mechanism. The random choice is the
tuple of the masks of all steps. -/
private lemma Profile.pi_profileStep_eq_shiftedGaussian (K : ℕ) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1)
    (s : ℕ → ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ) :
    (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
      = shiftedGaussian (Measure.pi fun t : Fin T => bernoulliMask (Fin K) (q t))
        (fun (b : Fin T → Fin K → Bool) (t : Fin T) => s t (sampledSet (b t)).card)
        fun t => σ t := by
  have hmask : ∀ t : Fin T, IsProbabilityMeasure (bernoulliMask (Fin K) (q t)) := fun t =>
    haveI : Fact (q t ≤ 1) := ⟨hq t⟩
    inferInstance
  -- one step is a Markov kernel applied to the law of the mask
  let κ : Fin T → Kernel (Fin K → Bool) ℝ := fun t =>
    ⟨fun b => gaussianReal (s t (sampledSet b).card) (σ t ^ 2), .of_discrete⟩
  have hκ : ∀ t, IsMarkovKernel (κ t) := fun t =>
    ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  exact pi_bind_eq_bind_pi (fun t : Fin T => bernoulliMask (Fin K) (q t)) κ

/-- The product of the scalar pairs is a random shift plus Gaussian noise. -/
private lemma Profile.exists_pi_profileStep_eq_shiftMix (K : ℕ) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1)
    (s : ℕ → ℕ → ℝ) (σ : ℕ → ℝ≥0) (T : ℕ) :
    ∃ π : Measure (Fin T → ℝ), IsProbabilityMeasure π ∧
      (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
        = shiftMix π fun t => σ t := by
  have hmask : ∀ t : Fin T, IsProbabilityMeasure (bernoulliMask (Fin K) (q t)) := fun t =>
    haveI : Fact (q t ≤ 1) := ⟨hq t⟩
    inferInstance
  have hf : Measurable fun (b : Fin T → Fin K → Bool) (t : Fin T) =>
      s t (sampledSet (b t)).card := .of_discrete
  refine ⟨(Measure.pi fun t : Fin T => bernoulliMask (Fin K) (q t)).map _, inferInstance,
    (Profile.pi_profileStep_eq_shiftedGaussian K hq s σ T).trans
      (shiftedGaussian_eq_shiftMix _ hf _)⟩

/-- For the scalar pair, the add curve is at most the remove curve, for each `ε ≥ 0` and for any
profiles. -/
theorem profile_remove_dominates_add (K : ℕ) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) (s : ℕ → ℕ → ℝ)
    {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
        (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
      ≤ profileCurve K q s σ T ε := by
  obtain ⟨π, hπ, h⟩ := Profile.exists_pi_profileStep_eq_shiftMix K hq s σ T
  rw [profileCurve, h]
  exact hockeyStick_shiftMix π _ (fun t => hσ t) hε

/-- The remove pair of the run is dominated by the product of the scalar pairs, for each real
`ε`. -/
private theorem Profile.dominates_aggSGD_remove {A : Finset U} {K : ℕ} (hK : A.card ≤ K)
    {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0)
    {F : ∀ t : ℕ, (Fin t → E) → Finset U → E} (hF : ∀ t S, Measurable fun h => F t h S)
    {s : ℕ → ℕ → ℝ} (hs : ∀ t, Monotone (s t))
    (hprof : ∀ t h S, ‖F t h S - F t h (S \ A)‖ ≤ s t (S ∩ A).card) (T : ℕ) :
    Dominates (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
      (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2)) (aggSGD q σ F hF T)
      (aggSGD q σ (dropGroup F A) (fun t S => hF t (S \ A)) T) := by
  have := Profile.isMarkovKernel_aggKernel hq σ F hF
  have := Profile.isMarkovKernel_aggKernel hq σ (dropGroup F A) fun t S => hF t (S \ A)
  have := fun t => Profile.isProbabilityMeasure_profileStep K (hq t) (s t) (σ t)
  have h : ∀ t hist, Dominates (profileStep K (q t) (s t) (σ t)) (gaussianReal 0 (σ t ^ 2))
      (aggKernel q σ F hF t hist)
      (aggKernel q σ (dropGroup F A) (fun t S => hF t (S \ A)) t hist) := fun t hist =>
    dominates_aggStep_remove (hq t) (hσ t) (F t hist) A hK (hs t) (hprof t hist)
  exact dominates_adaptiveRun h T

/-- The add pair of the run is dominated by the swapped product pair. -/
private theorem Profile.dominates_aggSGD_add {A : Finset U} {K : ℕ} (hK : A.card ≤ K) {q : ℕ → ℝ≥0∞}
    (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0)
    {F : ∀ t : ℕ, (Fin t → E) → Finset U → E} (hF : ∀ t S, Measurable fun h => F t h S)
    {s : ℕ → ℕ → ℝ} (hs : ∀ t, Monotone (s t))
    (hprof : ∀ t h S, ‖F t h S - F t h (S \ A)‖ ≤ s t (S ∩ A).card) (T : ℕ) :
    Dominates (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
      (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t))
      (aggSGD q σ (dropGroup F A) (fun t S => hF t (S \ A)) T) (aggSGD q σ F hF T) := by
  have := Profile.isMarkovKernel_aggKernel hq σ F hF
  have := Profile.isMarkovKernel_aggKernel hq σ (dropGroup F A) fun t S => hF t (S \ A)
  have := fun t => Profile.isProbabilityMeasure_profileStep K (hq t) (s t) (σ t)
  have h : ∀ t hist, Dominates (gaussianReal 0 (σ t ^ 2)) (profileStep K (q t) (s t) (σ t))
      (aggKernel q σ (dropGroup F A) (fun t S => hF t (S \ A)) t hist)
      (aggKernel q σ F hF t hist) := fun t hist =>
    dominates_aggStep_add (hq t) (hσ t) (F t hist) A hK (hs t) (hprof t hist)
  exact dominates_adaptiveRun h T

/-- **One run, one valid curve for each grouping, one direction.** `J` is the set of groupings. The
groups of the grouping `j` are the members of `G j`, with at most `K j` units each and with the
sensitivity profiles `s j t`. Then the same run is `(ε, profileCurve j ε)`-DP in both directions
for each grouping `j`, each group of it and each `ε ≥ 0`. This is an upper bound: the curve of the
given aggregation map `F` can be smaller. -/
theorem multigroup_one_direction {J : Type*} {G : J → Set (Finset U)} {K : J → ℕ}
    (hK : ∀ j, ∀ A ∈ G j, A.card ≤ K j) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {F : ∀ t : ℕ, (Fin t → E) → Finset U → E}
    (hF : ∀ t S, Measurable fun h => F t h S) {s : J → ℕ → ℕ → ℝ} (hs : ∀ j t, Monotone (s j t))
    (hprof : ∀ j, ∀ A ∈ G j, ∀ t h S, ‖F t h S - F t h (S \ A)‖ ≤ s j t (S ∩ A).card) (T : ℕ)
    (j : J) {A : Finset U} (hA : A ∈ G j) {ε : ℝ} (hε : 0 ≤ ε) :
    SymIndist (Curve.approx ε (profileCurve (K j) q (s j) σ T ε)) (aggSGD q σ F hF T)
      (aggSGD q σ (dropGroup F A) (fun t S => hF t (S \ A)) T) := by
  have hrem := Profile.dominates_aggSGD_remove (hK j A hA) hq hσ hF (hs j) (hprof j A hA) T ε
  have hadd := Profile.dominates_aggSGD_add (hK j A hA) hq hσ hF (hs j) (hprof j A hA) T ε
  exact ⟨hockeyStick_le_iff.1 (hadd.trans (profile_remove_dominates_add (K j) hq (s j) hσ T hε)),
    hockeyStick_le_iff.1 hrem⟩

/-- **One reported point for each grouping.** If the accountant reports `(ε₀ j, δ₀ j)` for the
curve `profileCurve` of the grouping `j` and `δ₀ j ≤ δ_Gauss(ε₀ j; μ j)`, then for each `ε ∈ [0, ε₀ j]` the run is
`(ε, δ_Gauss(ε; μ j))`-DP for this grouping. This is an upper bound. -/
theorem multigroup_one_point {J : Type*} {G : J → Set (Finset U)} {K : J → ℕ}
    (hK : ∀ j, ∀ A ∈ G j, A.card ≤ K j) {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0}
    (hσ : ∀ t, σ t ≠ 0) {F : ∀ t : ℕ, (Fin t → E) → Finset U → E}
    (hF : ∀ t S, Measurable fun h => F t h S) {s : J → ℕ → ℕ → ℝ} (hs : ∀ j t, Monotone (s j t))
    (hprof : ∀ j, ∀ A ∈ G j, ∀ t h S, ‖F t h S - F t h (S \ A)‖ ≤ s j t (S ∩ A).card) (T : ℕ)
    {μ ε₀ : J → ℝ} (hμ : ∀ j, 0 < μ j)
    (hcert : ∀ j, profileCurve (K j) q (s j) σ T (ε₀ j) ≤ deltaGauss (ε₀ j) (μ j)) (j : J)
    {A : Finset U} (hA : A ∈ G j) {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀ j) :
    SymIndist (Curve.approx ε (deltaGauss ε (μ j))) (aggSGD q σ F hF T)
      (aggSGD q σ (dropGroup F A) (fun t S => hF t (S \ A)) T) := by
  obtain ⟨π, hπ, h⟩ := Profile.exists_pi_profileStep_eq_shiftMix (K j) hq (s j) σ T
  have hrem := Profile.dominates_aggSGD_remove (hK j A hA) hq hσ hF (hs j) (hprof j A hA) T ε
  have hadd := Profile.dominates_aggSGD_add (hK j A hA) hq hσ hF (hs j) (hprof j A hA) T ε
  have hc := hcert j
  rw [profileCurve, h] at hc
  rw [h] at hrem hadd
  exact ⟨hockeyStick_le_iff.1 (hadd.trans
      (one_point_certificate_add π _ (fun t => hσ t) (hμ j) (by linarith) hc)),
    hockeyStick_le_iff.1 (hrem.trans
      (one_point_certificate π _ (fun t => hσ t) (hμ j) hε₀ hc))⟩

/-! ### The scalar pair is reached -/

/-- If a function `f` of the output of step `t` has the law `ν t` for each history, then the
values of `f` along the transcript are independent with the laws `ν t`. -/
private theorem Profile.adaptiveRun_map_eq_pi {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)]
    {f : Y → Z} (hf : Measurable f) (ν : ℕ → Measure Z) [∀ t, IsProbabilityMeasure (ν t)]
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
    have hF : Measurable fun (y : Fin T → Y) i => f (y i) := by fun_prop
    have hB : MeasurableSet (univ.pi fun i : Fin T => s i.castSucc) :=
      MeasurableSet.univ_pi fun i => hs _
    -- the preimage of a box is the product of a set of histories and a set of last outputs
    have hpre : (fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) ⁻¹'
        ((fun (y : Fin (T + 1) → Y) i => f (y i)) ⁻¹' univ.pi s)
        = ((fun (y : Fin T → Y) i => f (y i)) ⁻¹' univ.pi fun i => s i.castSucc)
          ×ˢ (f ⁻¹' s (Fin.last T)) := by
      ext p
      simp [Fin.forall_fin_succ']
    have hlast : ∀ x, κ T x (f ⁻¹' s (Fin.last T)) = ν T (s (Fin.last T)) := fun x => by
      rw [← h T x, Measure.map_apply hf (hs _)]
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), adaptiveRun,
      Measure.map_apply measurable_snoc ((MeasurableSet.univ_pi hs).preimage (by fun_prop)), hpre,
      Measure.compProd_apply_prod (hF hB) (hf (hs _))]
    simp_rw [hlast]
    rw [setLIntegral_const, ← Measure.map_apply hF hB, ih, Measure.pi_pi, Fin.prod_univ_castSucc,
      mul_comm]
    simp

/-- For a bijection `e`, the joined mask samples exactly `card d` units of the group. -/
private lemma Profile.card_sampledSet_joinMask_inter_eq {K : ℕ} (A : Finset U) {e : A → Fin K}
    (he : Function.Bijective e) (c : U → Bool) (d : Fin K → Bool) :
    (sampledSet (Profile.joinMask A e c d) ∩ A).card = (sampledSet d).card := by
  -- the sampled units of the group, as a set of elements of `A`
  let B : Finset A := Finset.univ.filter fun u => d (e u) = true
  have h1 : sampledSet (Profile.joinMask A e c d) ∩ A = B.map (Function.Embedding.subtype _) := by
    ext u
    by_cases hu : u ∈ A <;> simp [Profile.mem_sampledSet, Profile.joinMask, hu, B]
  have h2 : B.map ⟨e, he.1⟩ = sampledSet d := by
    ext k
    obtain ⟨u, rfl⟩ := he.2 k
    simp [Profile.mem_sampledSet, B]
  rw [h1, Finset.card_map, ← h2, Finset.card_map]

/-- The number of sampled units of a group with exactly `K` units has the same law as the number
of sampled units of `Fin K`. So a mixture over it is a mixture over the mask of `Fin K`. -/
private lemma Profile.bind_card_inter_eq_profileStep {q : ℝ≥0∞} (hq : q ≤ 1) {A : Finset U}
    {K : ℕ} (hA : A.card = K) (s : ℕ → ℝ) (σ : ℝ≥0) :
    ((bernoulliMask U q).bind fun b => gaussianReal (s (sampledSet b ∩ A).card) (σ ^ 2))
      = profileStep K q s σ := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨e, he⟩ := Profile.exists_group_injection A hA.le
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simpa using hA⟩
  ext S hS
  rw [Profile.bernoulliMask_eq_map_joinMask hq A he, Measure.bind_apply hS
    Measurable.of_discrete.aemeasurable, lintegral_map .of_discrete .of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable, profileStep,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  simp only [Profile.card_sampledSet_joinMask_inter_eq A hbij, lintegral_const, measure_univ,
    mul_one]

/-- The aggregation map that reaches the curve: all units of the group `A` move the output in the
same direction `e`, and `k` sampled units of `A` move it by `s t k`. -/
noncomputable def alignedAgg (s : ℕ → ℕ → ℝ) (A : Finset U) (e : E) :
    ∀ t : ℕ, (Fin t → E) → Finset U → E :=
  fun t _ S => s t (S ∩ A).card • e

omit [FiniteDimensional ℝ E] [BorelSpace E] [Fintype U] in
theorem measurable_alignedAgg (s : ℕ → ℕ → ℝ) (A : Finset U) (e : E) (t : ℕ) (S : Finset U) :
    Measurable fun h : Fin t → E => alignedAgg s A e t h S :=
  measurable_const

omit [DecidableEq U] in
/-- The coordinate in the direction `e` of one step with aligned contributions. -/
private lemma Profile.aggStep_smul_map_inner (q : ℝ≥0∞) {σ : ℝ≥0} {e : E} (he : ‖e‖ = 1)
    (w : Finset U → ℝ) :
    (aggStep q σ fun S => w S • e).map (fun x => inner ℝ e x)
      = (bernoulliMask U q).bind fun b => gaussianReal (w (sampledSet b)) (σ ^ 2) := by
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  -- for a fixed mask, the coordinate is a shifted scalar Gaussian
  have h : ∀ a : ℝ, ((isoGaussian E σ).map fun x => a • e + x).map (fun x => inner ℝ e x)
      = gaussianReal a (σ ^ 2) := fun a => by
    have hc : (fun x : E => inner ℝ e x) ∘ (fun x => a • e + x)
        = (fun y : ℝ => a + y) ∘ fun x : E => inner ℝ e x := by
      funext x
      simp [inner_add_right, real_inner_smul_right, he]
    rw [Measure.map_map hin (measurable_const_add _), hc,
      ← Measure.map_map (measurable_const_add _) hin, isoGaussian_map_inner σ he,
      gaussianReal_map_const_add, zero_add]
  ext S hS
  rw [Measure.map_apply hin hS, aggStep, Measure.bind_apply (hin hS)
    Measurable.of_discrete.aemeasurable, Measure.bind_apply hS
    Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [← h, Measure.map_apply hin hS]

/-- **The scalar pair is reached.** Let `A` be a group with exactly `K` units, and let the
profiles be monotone with `s t 0 = 0`. The one fixed map `alignedAgg s A e` has the profiles `s t`
for the group `A`, and for each real `ε` its run has exactly the divergence of the scalar product
pair, in the remove direction and in the add direction. So with `multigroup_one_direction`, for
each `ε ≥ 0`, `profileCurve` is the exact worst case over all aggregation maps with these profiles
for `A`. The curve of one given aggregation map can be smaller. -/
theorem multigroup_reached {e : E} (he : ‖e‖ = 1) {A : Finset U} {K : ℕ} (hA : A.card = K)
    {q : ℕ → ℝ≥0∞} (hq : ∀ t, q t ≤ 1) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {s : ℕ → ℕ → ℝ}
    (hs0 : ∀ t, s t 0 = 0) (hs : ∀ t, Monotone (s t)) (T : ℕ) :
    (∀ t h S, ‖alignedAgg s A e t h S - alignedAgg s A e t h (S \ A)‖ ≤ s t (S ∩ A).card) ∧
      (∀ ε : ℝ,
        hockeyStick ε (aggSGD q σ (alignedAgg s A e) (measurable_alignedAgg s A e) T)
            (aggSGD q σ (dropGroup (alignedAgg s A e) A)
              (fun t S => measurable_alignedAgg s A e t (S \ A)) T)
          = profileCurve K q s σ T ε) ∧
      ∀ ε : ℝ,
        hockeyStick ε (aggSGD q σ (dropGroup (alignedAgg s A e) A)
              (fun t S => measurable_alignedAgg s A e t (S \ A)) T)
            (aggSGD q σ (alignedAgg s A e) (measurable_alignedAgg s A e) T)
          = hockeyStick ε (Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2))
            (Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t)) := by
  -- without the group, the aligned map is zero
  have hdrop : ∀ t h S, alignedAgg s A e t h (S \ A) = 0 := fun t h S => by
    rw [alignedAgg, Finset.sdiff_inter_self, Finset.card_empty, hs0, zero_smul]
  have hprof : ∀ t h S,
      ‖alignedAgg s A e t h S - alignedAgg s A e t h (S \ A)‖ ≤ s t (S ∩ A).card := by
    intro t h S
    have h0 : 0 ≤ s t (S ∩ A).card := (hs0 t).symm.trans_le (hs t (Nat.zero_le _))
    rw [hdrop, sub_zero, alignedAgg, norm_smul, he, mul_one, Real.norm_of_nonneg h0]
  have hF := measurable_alignedAgg (E := E) s A e
  have hf : Measurable fun x : E => inner ℝ e x := by fun_prop
  have := Profile.isMarkovKernel_aggKernel hq σ (alignedAgg s A e) hF
  have := Profile.isMarkovKernel_aggKernel hq σ (dropGroup (alignedAgg s A e) A)
    fun t S => hF t (S \ A)
  have := fun t => Profile.isProbabilityMeasure_profileStep K (hq t) (s t) (σ t)
  -- the coordinates in the direction `e` of the two transcripts are the scalar product pair
  have h1 : (aggSGD q σ (alignedAgg s A e) hF T).map (fun y i => inner ℝ e (y i))
      = Measure.pi fun t : Fin T => profileStep K (q t) (s t) (σ t) :=
    Profile.adaptiveRun_map_eq_pi _ hf (fun t => profileStep K (q t) (s t) (σ t))
      (fun t _ => (Profile.aggStep_smul_map_inner (q t) he fun S => s t (S ∩ A).card).trans
        (Profile.bind_card_inter_eq_profileStep (hq t) hA (s t) (σ t))) T
  have h2 : (aggSGD q σ (dropGroup (alignedAgg s A e) A) (fun t S => hF t (S \ A)) T).map
      (fun y i => inner ℝ e (y i)) = Measure.pi fun t : Fin T => gaussianReal 0 (σ t ^ 2) := by
    refine Profile.adaptiveRun_map_eq_pi _ hf (fun t => gaussianReal 0 (σ t ^ 2))
      (fun t hist => ?_) T
    have : Fact (q t ≤ 1) := ⟨hq t⟩
    have h0 : dropGroup (alignedAgg s A e) A t hist = fun _ => (0 : ℝ) • e := by
      funext S
      rw [dropGroup, hdrop, zero_smul]
    change (aggStep (q t) (σ t) (dropGroup (alignedAgg s A e) A t hist)).map _ = _
    rw [h0, Profile.aggStep_smul_map_inner (q t) he fun _ => 0, Measure.bind_const, measure_univ,
      one_smul]
  refine ⟨hprof, fun ε => le_antisymm
    (Profile.dominates_aggSGD_remove hA.le hq hσ hF hs hprof T ε) ?_, fun ε => le_antisymm
    (Profile.dominates_aggSGD_add hA.le hq hσ hF hs hprof T ε) ?_⟩
  · rw [profileCurve, ← h1, ← h2]
    exact hockeyStick_map_le ε _ _ (by fun_prop)
  · rw [← h1, ← h2]
    exact hockeyStick_map_le ε _ _ (by fun_prop)

end DPLean
