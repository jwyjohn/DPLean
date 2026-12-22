import DPLean.Shuffle.BlanketShuffle

/-!
# A signed lift of the difference of two shuffled laws

User `i₀` has a report with density `r` or with density `s`. Each other user `i` has a report with density
`ρ i`. All densities are with respect to one base law `Q`. Let `q` be one more density.
`liftScore` is a function on the reports in the original order. If the report of user `i₀` has density `q`,
then the signed measure with density `liftScore` has the same image under a random permutation as the difference of
the two laws (`integral_symm_mul_liftScore`).

The score has a main term, the mean of `g i (z i)`, and a correction with mean square of order `m⁻²`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

open private pi_map_perm from DPLean.Shuffle.BlanketShuffle

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- The law with density `f` with respect to `Q`. -/
noncomputable abbrev densLaw (Q : Measure Z) (f : Z → ℝ) : Measure Z :=
  Q.withDensity fun z => ENNReal.ofReal (f z)

/-- The slots: user `i₀` has the density `q`, each other user `i` has the density `ρ i`. -/
noncomputable abbrev slotLaws (Q : Measure Z) (ρ : Fin (m + 1) → Z → ℝ) (i₀ : Fin (m + 1))
    (q : Z → ℝ) : Fin (m + 1) → Measure Z :=
  Function.update (fun i => densLaw Q (ρ i)) i₀ (densLaw Q q)

/-- A density with values in `[γ, e γ]` and mean `1`. -/
structure IsRatioDensity (Q : Measure Z) (f : Z → ℝ) (e γ : ℝ) : Prop where
  meas : Measurable f
  lower : ∀ z, γ ≤ f z
  upper : ∀ z, f z ≤ e * γ
  mean : ∫ z, f z ∂Q = 1

/-- The correction term for the slots `i` and `j`. -/
noncomputable def liftTerm (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ) (i₀ i j : Fin (m + 1))
    (z : Fin (m + 1) → Z) : ℝ :=
  if j = i₀ then g i (z i) * ((ρ i (z i₀) - q (z i₀)) / q (z i₀))
  else g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * (ρ j (z i₀) / q (z i₀))

/-- The score of the lift. -/
noncomputable def liftScore (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ) (i₀ : Fin (m + 1))
    (z : Fin (m + 1) → Z) : ℝ :=
  (∑ i ∈ univ.erase i₀, g i (z i)) / m
    + (∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, liftTerm ρ g q i₀ i j z) / m ^ 2

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ g : Fin (m + 1) → Z → ℝ} {q r s : Z → ℝ}
  {e γ C : ℝ} {i₀ : Fin (m + 1)}

/-- The integral of a symmetric function under the shuffled law is the integral under the product law. -/
theorem integral_shuffleLaw_of_symm (K : Fin (m + 1) → Measure Z) [∀ i, IsProbabilityMeasure (K i)]
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z) :
    ∫ z, ψ z ∂(shuffleLaw K) = ∫ z, ψ z ∂(Measure.pi K) := by
  have hint : ∀ (N : Measure (Fin (m + 1) → Z)) [IsFiniteMeasure N], Integrable ψ N := fun N _ =>
    Integrable.of_bound hψ.aestronglyMeasurable C (ae_of_all _ fun z => by simpa using hψC z)
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)),
      ∫ z, ψ z ∂(Measure.pi fun t => K (π t)) = ∫ z, ψ z ∂(Measure.pi K) := fun π => by
    have hm : Measurable fun (y : Fin (m + 1) → Z) t => y (π t) := by fun_prop
    rw [← pi_map_perm K π, integral_map hm.aemeasurable hψ.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => hsymm π z)
  rw [shuffleLaw, integral_smul_measure, integral_finsetSum_measure fun π _ => hint _,
    Finset.sum_congr rfl fun π _ => hπ π]
  have h0 : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  simp [Fintype.card_perm, h0]

/-- The integral of `ψ` against a product of functions of the slots. -/
private noncomputable def slotInt (Q : Measure Z) (ψ : (Fin (m + 1) → Z) → ℝ)
    (f : Fin (m + 1) → Z → ℝ) : ℝ :=
  ∫ z, ψ z * ∏ k, f k (z k) ∂(Measure.pi fun _ => Q)

/-- A bounded measurable function. -/
private def BddMeas (f : Z → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ z, |f z| ≤ B

omit [MeasurableSpace Z] in
private lemma prod_update_slot (f : Fin (m + 1) → Z → ℝ) (i : Fin (m + 1)) (u : Z → ℝ)
    (z : Fin (m + 1) → Z) :
    ∏ k, Function.update f i u k (z k) = u (z i) * ∏ k ∈ univ.erase i, f k (z k) := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma BddMeas.update {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k)) {u : Z → ℝ}
    (hu : BddMeas u) (i k : Fin (m + 1)) : BddMeas (Function.update f i u k) := by
  rcases eq_or_ne k i with rfl | h
  · rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hf k

private lemma integrable_slotInt {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ)
    (hψC : ∀ z, |ψ z| ≤ C) {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k)) :
    Integrable (fun z => ψ z * ∏ k, f k (z k)) (Measure.pi fun _ : Fin (m + 1) => Q) := by
  have hm : ∀ k, Measurable (f k) := fun k => (hf k).1
  choose B hB using fun k => (hf k).2
  refine Integrable.of_bound (C := C * ∏ k, B k) (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact mul_le_mul (hψC z) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hB k _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hψC z))

/-- `slotInt` is additive in one slot. -/
private lemma slotInt_update_add {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ)
    (hψC : ∀ z, |ψ z| ≤ C) {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k)) (i : Fin (m + 1))
    {u v w : Z → ℝ} (hu : BddMeas u) (hv : BddMeas v) (hw : ∀ z, u z + v z = w z) :
    slotInt Q ψ (Function.update f i u) + slotInt Q ψ (Function.update f i v)
      = slotInt Q ψ (Function.update f i w) := by
  rw [slotInt, slotInt, slotInt, ← integral_add
    (integrable_slotInt hψ hψC (BddMeas.update hf hu i))
    (integrable_slotInt hψ hψC (BddMeas.update hf hv i))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [prod_update_slot, ← hw]
  ring

omit [IsProbabilityMeasure Q] in
/-- `slotInt` is homogeneous in one slot. -/
private lemma slotInt_update_mul (ψ : (Fin (m + 1) → Z) → ℝ) (f : Fin (m + 1) → Z → ℝ)
    (i : Fin (m + 1)) (c : ℝ) (u : Z → ℝ) :
    slotInt Q ψ (Function.update f i fun z => c * u z) = c * slotInt Q ψ (Function.update f i u) := by
  rw [slotInt, slotInt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [prod_update_slot]
  ring

private lemma slotInt_update_sum {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ)
    (hψC : ∀ z, |ψ z| ≤ C) {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k)) (i : Fin (m + 1))
    {ι : Type*} (S : Finset ι) {u : ι → Z → ℝ} (hu : ∀ a, BddMeas (u a)) :
    ∑ a ∈ S, slotInt Q ψ (Function.update f i (u a))
      = slotInt Q ψ (Function.update f i fun z => ∑ a ∈ S, u a z) := by
  simp only [slotInt]
  rw [← integral_finsetSum _ fun a _ => integrable_slotInt hψ hψC (BddMeas.update hf (hu a) i)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [prod_update_slot, Finset.sum_mul, Finset.mul_sum]

/-- `slotInt` of a symmetric function does not depend on the order of the slots. -/
private lemma slotInt_perm {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z)
    {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, Measurable (f k)) (σ : Equiv.Perm (Fin (m + 1))) :
    slotInt Q ψ (fun k => f (σ k)) = slotInt Q ψ f := by
  have h := pi_map_perm (fun _ : Fin (m + 1) => Q) σ
  have hm : Measurable fun (y : Fin (m + 1) → Z) t => y (σ t) := by fun_prop
  rw [slotInt, ← h, integral_map hm.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)), slotInt]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [hsymm σ z, Equiv.prod_comp σ fun k => f k (z k)]

/-- The product law of densities. -/
private lemma pi_densLaw {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k))
    (hf0 : ∀ k z, 0 ≤ f k z) :
    Measure.pi (fun k => densLaw Q (f k))
      = (Measure.pi fun _ => Q).withDensity fun z => ENNReal.ofReal (∏ k, f k (z k)) := by
  have hfin : ∀ k, IsFiniteMeasure (densLaw Q (f k)) := fun k => by
    obtain ⟨hm, B, hB⟩ := hf k
    exact isFiniteMeasure_withDensity_ofReal
      (Integrable.of_bound (μ := Q) hm.aestronglyMeasurable B (ae_of_all _ hB)).2
  refine Measure.pi_eq fun t ht => ?_
  have hX : ∀ k, Measurable ((t k).indicator fun x => ENNReal.ofReal (f k x)) := fun k =>
    (hf k).1.ennreal_ofReal.indicator (ht k)
  have hind := iIndepFun_pi (μ := fun _ : Fin (m + 1) => Q) fun k => (hX k).aemeasurable
  have h1 : ∀ z : Fin (m + 1) → Z,
      (univ.pi t).indicator (fun z => ENNReal.ofReal (∏ k, f k (z k))) z
        = ∏ k, (t k).indicator (fun x => ENNReal.ofReal (f k x)) (z k) := fun z => by
    by_cases hz : z ∈ univ.pi t
    · rw [indicator_of_mem hz, ENNReal.ofReal_prod_of_nonneg fun k _ => hf0 k _]
      exact Finset.prod_congr rfl fun k _ => by
        rw [indicator_of_mem (hz k (Set.mem_univ k))]
    · rw [indicator_of_notMem hz]
      obtain ⟨k, hk⟩ : ∃ k, z k ∉ t k := by simpa using hz
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht),
    ← lintegral_indicator (MeasurableSet.univ_pi ht), lintegral_congr h1,
    lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind fun k =>
      (hX k).comp (measurable_pi_apply k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [withDensity_apply _ (ht k), ← lintegral_indicator (ht k)]
  exact (measurePreserving_eval (fun _ : Fin (m + 1) => Q) k).lintegral_comp (hX k)

private lemma integral_pi_densLaw {f : Fin (m + 1) → Z → ℝ} (hf : ∀ k, BddMeas (f k))
    (hf0 : ∀ k z, 0 ≤ f k z) (G : (Fin (m + 1) → Z) → ℝ) :
    ∫ z, G z ∂(Measure.pi fun k => densLaw Q (f k))
      = ∫ z, G z * ∏ k, f k (z k) ∂(Measure.pi fun _ => Q) := by
  have hm : ∀ k, Measurable (f k) := fun k => (hf k).1
  rw [pi_densLaw hf hf0, integral_withDensity_eq_integral_toReal_smul
    (Measurable.ennreal_ofReal (by fun_prop)) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => hf0 k (z k)), smul_eq_mul]
  ring

omit [IsProbabilityMeasure Q] in
private lemma slotLaws_eq (ρ : Fin (m + 1) → Z → ℝ) (i₀ : Fin (m + 1)) (q : Z → ℝ) :
    slotLaws Q ρ i₀ q = fun k => densLaw Q (Function.update ρ i₀ q k) := by
  funext k
  rcases eq_or_ne k i₀ with rfl | h
  · simp [slotLaws]
  · simp [slotLaws, h]

omit [IsProbabilityMeasure Q] in
private lemma IsRatioDensity.bddMeas {f : Z → ℝ} (h : IsRatioDensity Q f e γ) (hγ : 0 < γ) :
    BddMeas f :=
  ⟨h.meas, e * γ, fun z => by
    rw [abs_of_nonneg (hγ.le.trans (h.lower z))]; exact h.upper z⟩

private lemma BddMeas.mul {f h : Z → ℝ} (hf : BddMeas f) (hh : BddMeas h) :
    BddMeas fun z => f z * h z := by
  obtain ⟨hf, A, hA⟩ := hf
  obtain ⟨hh, B, hB⟩ := hh
  refine ⟨hf.mul hh, A * B, fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA z) (hB z) (abs_nonneg _) ((abs_nonneg _).trans (hA z))

private lemma BddMeas.sub {f h : Z → ℝ} (hf : BddMeas f) (hh : BddMeas h) :
    BddMeas fun z => f z - h z := by
  obtain ⟨hf, A, hA⟩ := hf
  obtain ⟨hh, B, hB⟩ := hh
  exact ⟨hf.sub hh, A + B, fun z => (abs_sub _ _).trans (add_le_add (hA z) (hB z))⟩

omit [MeasurableSpace Z] in
/-- The main term changes the density of slot `i`. -/
private lemma main_mul_prod (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ) {i₀ i : Fin (m + 1)}
    (hi : i ≠ i₀) (z : Fin (m + 1) → Z) :
    g i (z i) * ∏ k, Function.update ρ i₀ q k (z k)
      = ∏ k, Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀ q k (z k) := by
  rw [Function.update_comm hi, prod_update_slot _ i,
    ← Finset.mul_prod_erase univ _ (Finset.mem_univ i), Function.update_of_ne hi]
  ring

omit [MeasurableSpace Z] in
/-- The correction term with `j = i₀` changes the densities of slots `i` and `i₀`. -/
private lemma liftTerm_self_mul_prod (ρ g : Fin (m + 1) → Z → ℝ) {q : Z → ℝ} (hq : ∀ x, q x ≠ 0)
    {i₀ i : Fin (m + 1)} (hi : i ≠ i₀) (z : Fin (m + 1) → Z) :
    liftTerm ρ g q i₀ i i₀ z * ∏ k, Function.update ρ i₀ q k (z k)
      = ∏ k, Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀
          (fun x => ρ i x - q x) k (z k) := by
  have h := main_mul_prod ρ g q hi z
  rw [prod_update_slot (Function.update ρ i _) i₀ q] at h
  rw [liftTerm, ite_eq_left rfl, prod_update_slot _ i₀ fun x => ρ i x - q x]
  have h0 := hq (z i₀)
  rw [mul_right_comm, h]
  field_simp

omit [MeasurableSpace Z] in
/-- The correction term with `j ≠ i₀` changes the densities of slots `i`, `j` and `i₀`. -/
private lemma liftTerm_mul_prod {ρ : Fin (m + 1) → Z → ℝ} (g : Fin (m + 1) → Z → ℝ) {q : Z → ℝ}
    (hρ : ∀ i x, ρ i x ≠ 0) (hq : ∀ x, q x ≠ 0)
    {i₀ i j : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀) (hji : j ≠ i) (z : Fin (m + 1) → Z) :
    liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k)
      = ∏ k, Function.update (Function.update (Function.update ρ i fun x => g i x * ρ i x) j
          fun x => ρ i x - q x) i₀ (ρ j) k (z k) := by
  have h := main_mul_prod ρ g q hi z
  rw [prod_update_slot (Function.update ρ i _) i₀ q,
    ← Finset.mul_prod_erase (univ.erase i₀) _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩),
    Function.update_of_ne hji] at h
  rw [liftTerm, ite_eq_right hj, Function.update_comm hj, prod_update_slot _ j,
    ← Finset.mul_prod_erase (univ.erase j) _ (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i₀⟩),
    Function.update_self, Finset.erase_right_comm]
  have h2 : ∏ k ∈ (univ.erase i₀).erase j,
      Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀ (ρ j) k (z k)
      = ∏ k ∈ (univ.erase i₀).erase j,
      Function.update ρ i (fun x => g i x * ρ i x) k (z k) :=
    Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
  rw [h2]
  have h0 := hq (z i₀)
  have h1 := hρ j (z j)
  calc _ = (ρ i (z j) - q (z j)) / ρ j (z j) * (ρ j (z i₀) / q (z i₀))
        * (g i (z i) * ∏ k, Function.update ρ i₀ q k (z k)) := by ring
    _ = _ := by
      rw [h]
      field_simp

/-- The main term and one correction term. -/
private lemma pair_identity (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, BddMeas (g i))
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z)
    {i j : Fin (m + 1)} (hi : i ≠ i₀) (hji : j ≠ i) :
    (∫ z, ψ z * g i (z i) * ∏ k, Function.update ρ i₀ q k (z k) ∂(Measure.pi fun _ => Q))
      + ∫ z, ψ z * liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k)
          ∂(Measure.pi fun _ => Q)
      = slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x) := by
  have hρb : ∀ k, BddMeas (ρ k) := fun k => (hρ k).bddMeas hγ
  have hqb : BddMeas q := hq.bddMeas hγ
  have hgρ : BddMeas fun x => g i x * ρ i x := (hg i).mul (hρb i)
  have hd : BddMeas fun x => ρ i x - q x := (hρb i).sub hqb
  have hρ0 : ∀ k x, ρ k x ≠ 0 := fun k x => (hγ.trans_le ((hρ k).lower x)).ne'
  have hq0 : ∀ x, q x ≠ 0 := fun x => (hγ.trans_le (hq.lower x)).ne'
  have hF := BddMeas.update hρb hgρ i
  set F := Function.update ρ i fun x => g i x * ρ i x with hFdef
  -- The main term.
  have h1 : (∫ z, ψ z * g i (z i) * ∏ k, Function.update ρ i₀ q k (z k) ∂(Measure.pi fun _ => Q))
      = slotInt Q ψ (Function.update F i₀ q) :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [mul_assoc, main_mul_prod ρ g q hi z])
  -- The correction term, after the exchange of the slots `j` and `i₀`.
  have h2 : (∫ z, ψ z * liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k)
      ∂(Measure.pi fun _ => Q)) = slotInt Q ψ (Function.update F i₀ fun x => ρ i x - q x) := by
    rcases eq_or_ne j i₀ with rfl | hj
    · exact integral_congr_ae (ae_of_all _ fun z => by
        dsimp only
        rw [mul_assoc, liftTerm_self_mul_prod ρ g hq0 hi z])
    · rw [← slotInt_perm hψ hsymm (fun k => (BddMeas.update hF hd i₀ k).1) (Equiv.swap j i₀)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [mul_assoc, liftTerm_mul_prod g hρ0 hq0 hi hj hji z]
      congr 1
      refine Finset.prod_congr rfl fun k _ => congrFun ?_ (z k)
      rcases eq_or_ne k i₀ with rfl | hk
      · rw [Function.update_self, Equiv.swap_apply_right, Function.update_of_ne hj, hFdef,
          Function.update_of_ne hji]
      rw [Function.update_of_ne hk]
      rcases eq_or_ne k j with rfl | hkj
      · rw [Function.update_self, Equiv.swap_apply_left, Function.update_self]
      · rw [Function.update_of_ne hkj, Equiv.swap_apply_of_ne_of_ne hkj hk,
          Function.update_of_ne hk]
  rw [h1, h2, slotInt_update_add hψ hψC hF i₀ hqb hd (w := ρ i) fun x => by ring,
    ← slotInt_perm hψ hsymm (fun k => (BddMeas.update hρb hgρ i₀ k).1) (Equiv.swap i i₀)]
  congr 1
  funext k
  rcases eq_or_ne k i₀ with rfl | hk
  · rw [Function.update_self, Equiv.swap_apply_right, Function.update_of_ne hi]
  rw [Function.update_of_ne hk, hFdef]
  rcases eq_or_ne k i with rfl | hki
  · rw [Function.update_self, Equiv.swap_apply_left, Function.update_self]
  · rw [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hk, Function.update_of_ne hk]

/-- The integrands of the two terms are integrable. -/
private lemma integrable_terms (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, BddMeas (g i))
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    {i j : Fin (m + 1)} (hi : i ≠ i₀) (hji : j ≠ i) :
    Integrable (fun z => ψ z * g i (z i) * ∏ k, Function.update ρ i₀ q k (z k))
        (Measure.pi fun _ => Q) ∧
      Integrable (fun z => ψ z * liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k))
        (Measure.pi fun _ => Q) := by
  have hρb : ∀ k, BddMeas (ρ k) := fun k => (hρ k).bddMeas hγ
  have hqb : BddMeas q := hq.bddMeas hγ
  have hF := BddMeas.update hρb ((hg i).mul (hρb i)) i
  have hd : BddMeas fun x => ρ i x - q x := (hρb i).sub hqb
  have hρ0 : ∀ k x, ρ k x ≠ 0 := fun k x => (hγ.trans_le ((hρ k).lower x)).ne'
  have hq0 : ∀ x, q x ≠ 0 := fun x => (hγ.trans_le (hq.lower x)).ne'
  refine ⟨?_, ?_⟩
  · simp only [mul_assoc, main_mul_prod ρ g q hi]
    exact integrable_slotInt hψ hψC (BddMeas.update hF hqb i₀)
  · rcases eq_or_ne j i₀ with rfl | hj
    · simp only [mul_assoc, liftTerm_self_mul_prod ρ g hq0 hi]
      exact integrable_slotInt hψ hψC (BddMeas.update hF hd j)
    · simp only [mul_assoc, liftTerm_mul_prod g hρ0 hq0 hi hj hji]
      exact integrable_slotInt hψ hψC (BddMeas.update (BddMeas.update hF hd j) (hρb j) i₀)

/-- **The lift identity.** -/
theorem integral_symm_mul_liftScore (hm : 1 ≤ m) (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ)
    (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, g i z * ρ i z = m * (r z - s z))
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z) :
    ∫ z, ψ z * liftScore ρ g q i₀ z ∂(Measure.pi (slotLaws Q ρ i₀ q))
      = (∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ r))) - ∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ s)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hm)
  have hρb : ∀ k, BddMeas (ρ k) := fun k => (hρ k).bddMeas hγ
  have hgb : ∀ k, BddMeas (g k) := fun k => ⟨hg k, C, hgC k⟩
  -- All laws are densities with respect to the common product law.
  have hlaw : ∀ {f : Z → ℝ}, IsRatioDensity Q f e γ → ∀ G : (Fin (m + 1) → Z) → ℝ,
      ∫ z, G z ∂(Measure.pi (slotLaws Q ρ i₀ f))
        = ∫ z, G z * ∏ k, Function.update ρ i₀ f k (z k) ∂(Measure.pi fun _ => Q) :=
    fun {f} hf G => by
      rw [slotLaws_eq]
      refine integral_pi_densLaw (BddMeas.update hρb (hf.bddMeas hγ) i₀) (fun k z => ?_) G
      rcases eq_or_ne k i₀ with rfl | hk
      · rw [Function.update_self]; exact hγ.le.trans (hf.lower z)
      · rw [Function.update_of_ne hk]; exact hγ.le.trans ((hρ k).lower z)
  rw [hlaw hq, hlaw hr, hlaw hs]
  change _ = slotInt Q ψ (Function.update ρ i₀ r) - slotInt Q ψ (Function.update ρ i₀ s)
  set A : Fin (m + 1) → ℝ := fun i =>
    ∫ z, ψ z * g i (z i) * ∏ k, Function.update ρ i₀ q k (z k) ∂(Measure.pi fun _ => Q) with hA
  set B : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j =>
    ∫ z, ψ z * liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k)
      ∂(Measure.pi fun _ => Q) with hB
  -- The integral of the score is a sum of the integrals of its terms.
  have hexp : ∫ z, ψ z * liftScore ρ g q i₀ z * ∏ k, Function.update ρ i₀ q k (z k)
      ∂(Measure.pi fun _ => Q)
      = (∑ i ∈ univ.erase i₀, A i) / m
        + (∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, B i j) / m ^ 2 := by
    have hI1 : ∀ i ∈ univ.erase i₀, Integrable
        (fun z => ψ z * g i (z i) * ∏ k, Function.update ρ i₀ q k (z k))
        (Measure.pi fun _ => Q) := fun i hi => by
      have hi' := Finset.ne_of_mem_erase hi
      exact (integrable_terms hγ hρ hq hgb hψ hψC hi' hi'.symm).1
    have hI2 : ∀ i ∈ univ.erase i₀, ∀ j ∈ univ.erase i, Integrable
        (fun z => ψ z * liftTerm ρ g q i₀ i j z * ∏ k, Function.update ρ i₀ q k (z k))
        (Measure.pi fun _ => Q) := fun i hi j hj =>
      (integrable_terms hγ hρ hq hgb hψ hψC (Finset.ne_of_mem_erase hi)
        (Finset.ne_of_mem_erase hj)).2
    have hI3 := fun i hi => integrable_finsetSum _ (hI2 i hi)
    have e2 : ∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, B i j
        = ∫ z, ∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, ψ z * liftTerm ρ g q i₀ i j z
          * ∏ k, Function.update ρ i₀ q k (z k) ∂(Measure.pi fun _ => Q) := by
      rw [integral_finsetSum _ hI3]
      exact Finset.sum_congr rfl fun i hi => (integral_finsetSum _ (hI2 i hi)).symm
    rw [e2, ← integral_finsetSum _ hI1, ← integral_div, ← integral_div, ← integral_add
      ((integrable_finsetSum _ hI1).div_const _) ((integrable_finsetSum _ hI3).div_const _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [liftScore, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  -- Each pair of the main term and a correction term gives the same integral.
  have hpair : ∀ i ∈ univ.erase i₀, m * A i + ∑ j ∈ univ.erase i, B i j
      = m * slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x) := fun i hi => by
    have hcard : ((univ.erase i : Finset (Fin (m + 1))).card : ℝ) = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
    have h : ∑ j ∈ univ.erase i, (A i + B i j) = ∑ _j ∈ univ.erase i,
        slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x) :=
      Finset.sum_congr rfl fun j hj => pair_identity hγ hρ hq hgb hψ hψC hsymm
        (Finset.ne_of_mem_erase hi) (Finset.ne_of_mem_erase hj)
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      hcard] at h
  -- The sum over `i` puts the density `m (r - s)` in slot `i₀`.
  have hfin : ∑ i ∈ univ.erase i₀, slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x)
      = m * (slotInt Q ψ (Function.update ρ i₀ r) - slotInt Q ψ (Function.update ρ i₀ s)) := by
    rw [slotInt_update_sum hψ hψC hρb i₀ _ fun i => (hgb i).mul (hρb i)]
    simp only [hsum]
    rw [slotInt_update_mul, ← slotInt_update_add hψ hψC hρb i₀ (hs.bddMeas hγ)
      ((hr.bddMeas hγ).sub (hs.bddMeas hγ)) (w := r) fun x => by ring]
    ring
  have hS : m * ∑ i ∈ univ.erase i₀, A i + ∑ i ∈ univ.erase i₀, ∑ j ∈ univ.erase i, B i j
      = m * (m * (slotInt Q ψ (Function.update ρ i₀ r) - slotInt Q ψ (Function.update ρ i₀ s))) := by
    rw [← hfin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpair
  rw [hexp]
  field_simp
  linarith

end DPLean
