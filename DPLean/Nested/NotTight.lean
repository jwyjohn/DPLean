import DPLean.Nested.TwoMixture
import DPLean.OneDirection.DPSGD
import DPLean.OneDirection.ImpliedParameter

/-!
# The product of a dominating pair is not tight for a group inside one sampled patient

`nestedRun` is the transcript of `T` adaptive steps with patient sampling. In step `t` the other
patients have the coins `b` (law `ρ t`) and move the output by `y t hist b`. The protected patient
is sampled with rate `q` and moves the output by `f t hist b`. All three can depend on the history.

A protected group inside this patient changes only `f`, to `f'`, with `‖f‖, ‖f'‖ ≤ s` and
`‖f - f'‖ ≤ c`.

Main results.
* `dominates_nestedRun`: the `T`-fold product of the symmetrised pair is a valid bound.
* `nested_product_not_tight`: if `0 < q < 1`, `0 < c < 2 s` and `T ≥ 2`, this bound is not tight,
  for each real `ε`. This is true for the product of each dominating pair of the family. So an
  accountant that composes one dominating pair cannot be exact for this problem.
* `nested_product_tight`: if `c = 2 s`, the product is tight.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Helpers: divergence of products -/

section ProductPairs

variable {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω]

/-- The hockey-stick divergence is nonincreasing in the level. -/
private lemma hockeyStick_antitone (P Q : Measure Ω) : Antitone fun ε => hockeyStick ε P Q := by
  intro ε₁ ε₂ h
  refine iSup₂_mono fun S _ => tsub_le_tsub_left ?_ _
  gcongr

/-- Domination is stable under products of `T` equal factors. -/
private lemma Dominates.pi_const {P Q : Measure Ω} {A B : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (h : Dominates P Q A B) (T : ℕ) :
    Dominates (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q)
      (Measure.pi fun _ : Fin T => A) (Measure.pi fun _ : Fin T => B) := by
  have e : ∀ (C : Measure Y) [IsProbabilityMeasure C],
      adaptiveRun (fun t : ℕ => Kernel.const (Fin t → Y) C) T = Measure.pi fun _ : Fin T => C := by
    intro C _
    have h := SGD.adaptiveRun_map_eq_pi (fun t : ℕ => Kernel.const (Fin t → Y) C) measurable_id
      (fun _ => C) (fun t hist => by simp) T
    simpa using h
  rw [← e A, ← e B]
  exact dominates_adaptiveRun (P := fun _ => P) (Q := fun _ => Q)
    (fun t hist => by simpa using h) T

/-- A law as a density with respect to a measure that dominates both laws of a pair. -/
private lemma exists_common_density (A B : Measure X) [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] : ∃ (μ : Measure X) (a b : X → ℝ≥0∞), Measurable a ∧
      Measurable b ∧ A = μ.withDensity a ∧ B = μ.withDensity b := by
  refine ⟨A + B, A.rnDeriv (A + B), B.rnDeriv (A + B), Measure.measurable_rnDeriv _ _,
    Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ ?_).symm,
    (Measure.withDensity_rnDeriv_eq _ _ ?_).symm⟩
  · exact Measure.AbsolutelyContinuous.rfl.add_right _
  · rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _

/-- The weights of the slice at `z`: `e^ε r' = r e^(ε + log (r' / r))`. -/
private lemma slice_weight {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (ε : ℝ) :
    ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal r'
      = ENNReal.ofReal r * ENNReal.ofReal (Real.exp (ε + Real.log (r' / r))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hr.le, Real.exp_add,
    Real.exp_log (div_pos hr' hr)]
  congr 1
  field_simp

private lemma measurable_slice_hockeyStick (A A' : Measure X) {r r' : Z → ℝ} (hr : Measurable r)
    (hr' : Measurable r') (ε : ℝ) : Measurable fun z =>
      ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) A A' := by
  have h : Measurable fun ε => hockeyStick ε A A' := (hockeyStick_antitone A A').measurable
  exact (ENNReal.measurable_ofReal.comp hr).mul (h.comp (by fun_prop))

/-- **The divergence of a product is a mixture of divergences of the first factor.** The second
factors have the densities `r` and `r'` with the same zeros. -/
private lemma hockeyStick_prod_withDensity (A A' : Measure X) [IsProbabilityMeasure A]
    [IsProbabilityMeasure A'] (ν : Measure Z) [SFinite ν] {r r' : Z → ℝ} (hr : Measurable r)
    (hr' : Measurable r') (h0 : ∀ z, 0 ≤ r z) (h0' : ∀ z, 0 ≤ r' z) (hz : ∀ z, r z = 0 ↔ r' z = 0)
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r z))]
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r' z))] (ε : ℝ) :
    hockeyStick ε (A.prod (ν.withDensity fun z => ENNReal.ofReal (r z)))
        (A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z)))
      = ∫⁻ z, ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) A A' ∂ν := by
  have mr : Measurable fun z => ENNReal.ofReal (r z) := by fun_prop
  have mr' : Measurable fun z => ENNReal.ofReal (r' z) := by fun_prop
  -- the probability of an event as an integral over the second coordinate
  have hform : ∀ (B : Measure X) [IsProbabilityMeasure B] {g : Z → ℝ≥0∞}, Measurable g →
      [SFinite (ν.withDensity g)] → ∀ {S : Set (X × Z)}, MeasurableSet S →
      (B.prod (ν.withDensity g)) S = ∫⁻ z, g z * B ((fun x => (x, z)) ⁻¹' S) ∂ν := by
    intro B _ g hg _ S hS
    rw [Measure.prod_apply_symm hS, lintegral_withDensity_eq_lintegral_mul _ hg
      (measurable_measure_prodMk_right hS)]
    rfl
  have mslice := measurable_slice_hockeyStick A A' hr hr' ε
  set c := ENNReal.ofReal (Real.exp ε) with hc
  refine le_antisymm ?_ ?_
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    rw [hform A mr hS, hform A' mr' hS,
      ← lintegral_const_mul _ (by exact mr'.mul (measurable_measure_prodMk_right hS)),
      ← lintegral_add_right _ mslice]
    refine lintegral_mono fun z => ?_
    rcases (h0 z).eq_or_lt with h | h
    · simp [← h]
    · have h' : 0 < r' z := lt_of_le_of_ne (h0' z) fun h1 => h.ne' ((hz z).2 h1.symm)
      rw [← mul_assoc, slice_weight h h', mul_assoc, ← mul_add]
      gcongr
      exact apply_le_hockeyStick _ _ _ (measurable_prodMk_right hS)
  · obtain ⟨μ, a, b, ha, hb, hA, hB⟩ := exists_common_density A A'
    -- the Neyman–Pearson set of the product pair
    let W : Set (X × Z) :=
      {p | c * ENNReal.ofReal (r' p.2) * b p.1 < ENNReal.ofReal (r p.2) * a p.1}
    have hW : MeasurableSet W := measurableSet_lt (by fun_prop) (by fun_prop)
    have hfin : c * (A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z))) W ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have hle : (∫⁻ z, ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) A A' ∂ν)
        + c * (A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z))) W
        ≤ (A.prod (ν.withDensity fun z => ENNReal.ofReal (r z))) W := by
      rw [hform A mr hW, hform A' mr' hW,
        ← lintegral_const_mul _ (by exact mr'.mul (measurable_measure_prodMk_right hW)),
        ← lintegral_add_left mslice]
      refine lintegral_mono fun z => ?_
      rcases (h0 z).eq_or_lt with h | h
      · simp [← h, (hz z).1 h.symm]
      · have h' : 0 < r' z := lt_of_le_of_ne (h0' z) fun h1 => h.ne' ((hz z).2 h1.symm)
        have hnp := fun {T : Set X} (hT : MeasurableSet T) =>
          neymanPearson_optimal (μ := μ) ha hb (ENNReal.ofReal (r z))
            (c * ENNReal.ofReal (r' z)) hT
        rw [← hA, ← hB] at hnp
        have hWz : (fun x => (x, z)) ⁻¹' W
            = {x | c * ENNReal.ofReal (r' z) * b x < ENNReal.ofReal (r z) * a x} := rfl
        rw [hWz]
        set V : Set X := {x | c * ENNReal.ofReal (r' z) * b x < ENNReal.ofReal (r z) * a x}
        have hVfin : c * ENNReal.ofReal (r' z) * A' V ≠ ∞ := ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
        have hV0 : c * ENNReal.ofReal (r' z) * A' V ≤ ENNReal.ofReal (r z) * A V := by
          simpa using hnp MeasurableSet.empty
        rw [← mul_assoc c]
        refine (add_le_add_left (?_ : _ ≤ ENNReal.ofReal (r z) * A V
          - c * ENNReal.ofReal (r' z) * A' V) _).trans (tsub_add_cancel_of_le hV0).le
        rw [hockeyStick, ENNReal.mul_iSup]
        refine iSup_le fun T => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun hT => ?_
        rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, ← mul_assoc, ← slice_weight h h' ε,
          tsub_le_iff_right]
        refine (ENNReal.add_le_add_iff_right hVfin).1 ?_
        refine (hnp hT).trans (le_of_eq ?_)
        rw [add_right_comm, tsub_add_cancel_of_le hV0, add_comm]
    refine (ENNReal.le_sub_of_add_le_right hfin hle).trans ?_
    exact le_iSup₂ (f := fun (S : Set (X × Z)) (_ : MeasurableSet S) =>
      (A.prod (ν.withDensity fun z => ENNReal.ofReal (r z))) S
        - c * (A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z))) S) W hW

/-- Mixtures in the first factor. -/
private lemma hockeyStick_bind_prod_le {A : Type*} [MeasurableSpace A] (ρ : Measure A)
    [IsProbabilityMeasure ρ] {K L : A → Measure X} (hK : Measurable K) (hL : Measurable L)
    [∀ a, IsProbabilityMeasure (K a)] [∀ a, IsProbabilityMeasure (L a)] (R R' : Measure Z)
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ a, hockeyStick ε ((K a).prod R) ((L a).prod R') ≤ δ) :
    hockeyStick ε ((ρ.bind K).prod R) ((ρ.bind L).prod R') ≤ δ := by
  have key : ∀ {M : A → Measure X}, Measurable M → (∀ a, IsProbabilityMeasure (M a)) →
      ∀ (V : Measure Z) [IsProbabilityMeasure V], (Measurable fun a => (M a).prod V) ∧
        (ρ.bind M).prod V = ρ.bind fun a => (M a).prod V := by
    intro M hM hM1 V _
    let κ : Kernel A X := ⟨M, hM⟩
    have : IsMarkovKernel κ := ⟨hM1⟩
    have hmeas : Measurable fun a => (M a).prod V := by
      have h1 := (κ.prod (Kernel.const A V)).measurable
      have h2 : ⇑(κ.prod (Kernel.const A V)) = fun a => (M a).prod V := by
        funext a; rw [Kernel.prod_apply]; rfl
      rwa [h2] at h1
    have : IsProbabilityMeasure (ρ.bind M) := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ hM.aemeasurable]
      simp
    refine ⟨hmeas, ?_⟩
    ext S hS
    rw [Measure.prod_apply_symm hS, Measure.bind_apply hS hmeas.aemeasurable]
    have h1 : ∀ z, (ρ.bind M) ((fun x => (x, z)) ⁻¹' S)
        = ∫⁻ a, M a ((fun x => (x, z)) ⁻¹' S) ∂ρ := fun z =>
      Measure.bind_apply (measurable_prodMk_right hS) hM.aemeasurable
    simp_rw [h1, Measure.prod_apply_symm hS]
    refine lintegral_lintegral_swap ?_
    have h2 : MeasurableSet {p : (Z × A) × X | (p.2, p.1.1) ∈ S} :=
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) hS
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd)
      h2).aemeasurable
  obtain ⟨mK, eK⟩ := key hK inferInstance R
  obtain ⟨mL, eL⟩ := key hL inferInstance R'
  rw [eK, eL]
  exact hockeyStick_bind_le ρ mK mL h

/-- Split off one factor of the product. -/
private lemma hockeyStick_prod_pi_succ (A A' : Measure X) [IsProbabilityMeasure A]
    [IsProbabilityMeasure A'] (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (ε : ℝ) :
    hockeyStick ε (A.prod (Measure.pi fun _ : Fin (n + 1) => P))
        (A'.prod (Measure.pi fun _ : Fin (n + 1) => Q))
      = hockeyStick ε ((A.prod (Measure.pi fun _ : Fin n => P)).prod P)
          ((A'.prod (Measure.pi fun _ : Fin n => Q)).prod Q) := by
  let e₁ : (Fin (n + 1) → Ω) ≃ᵐ (Fin n → Ω) × Ω :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) (Fin.last n)).trans
      MeasurableEquiv.prodComm
  let e : X × (Fin (n + 1) → Ω) ≃ᵐ (X × (Fin n → Ω)) × Ω :=
    ((MeasurableEquiv.refl X).prodCongr e₁).trans MeasurableEquiv.prodAssoc.symm
  have key : ∀ (B : Measure X) [IsProbabilityMeasure B] (R : Measure Ω) [IsProbabilityMeasure R],
      (B.prod (Measure.pi fun _ : Fin (n + 1) => R)).map e
        = (B.prod (Measure.pi fun _ : Fin n => R)).prod R := by
    intro B _ R _
    have h1 : (Measure.pi fun _ : Fin (n + 1) => R).map e₁
        = (Measure.pi fun _ : Fin n => R).prod R := by
      have h := pi_map_piFinSuccAbove_last (fun _ => R) n
      rw [← Measure.prod_swap, ← h, Measure.map_map measurable_swap (MeasurableEquiv.measurable _)]
      rfl
    have h2 : ⇑e = ⇑(MeasurableEquiv.prodAssoc (α := X) (β := Fin n → Ω) (γ := Ω)).symm
        ∘ Prod.map id e₁ := rfl
    rw [h2, ← Measure.map_map (MeasurableEquiv.measurable _)
      (measurable_id.prodMap e₁.measurable), ← Measure.map_prod_map _ _ measurable_id
      e₁.measurable, Measure.map_id, h1]
    exact (measurePreserving_prodAssoc B (Measure.pi fun _ : Fin n => R) R).symm.map_eq
  rw [← key A P, ← key A' Q, hockeyStick_map_equiv]

/-- An empty product does not change the divergence. -/
private lemma hockeyStick_prod_pi_zero (A A' : Measure X) [IsProbabilityMeasure A]
    [IsProbabilityMeasure A'] (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε : ℝ) :
    hockeyStick ε (A.prod (Measure.pi fun _ : Fin 0 => P))
        (A'.prod (Measure.pi fun _ : Fin 0 => Q)) = hockeyStick ε A A' := by
  have e : (Measure.pi fun _ : Fin 0 => Q) = Measure.pi fun _ : Fin 0 => P := by
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
  rw [e]
  refine le_antisymm ?_ ?_
  · have h : ∀ (B : Measure X) [IsProbabilityMeasure B], B.prod (Measure.pi fun _ : Fin 0 => P)
        = B.map fun x => (x, (Fin.elim0 : Fin 0 → Ω)) := by
      intro B _
      rw [Measure.pi_of_empty _ Fin.elim0, Measure.prod_dirac]
    rw [h A, h A']
    exact hockeyStick_map_le ε _ _ (by fun_prop)
  · have h := hockeyStick_map_le ε (A.prod (Measure.pi fun _ : Fin 0 => P))
      (A'.prod (Measure.pi fun _ : Fin 0 => P)) measurable_fst
    simpa using h

/-- **The first step apart, the later steps dominated.** If all later steps are dominated by
`(S, S')`, the run is at most the pair (first step) `⊗ (S, S')^n`. -/
private lemma hockeyStick_adaptiveRun_succ_le {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y}
    [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (κ' t)] {S S' : Measure Ω}
    [IsProbabilityMeasure S] [IsProbabilityMeasure S']
    (h : ∀ t hist, Dominates S S' (κ t hist) (κ' t hist)) (n : ℕ) (ε : ℝ) :
    hockeyStick ε (adaptiveRun κ (n + 1)) (adaptiveRun κ' (n + 1))
      ≤ hockeyStick ε ((κ 0 Fin.elim0).prod (Measure.pi fun _ : Fin n => S))
          ((κ' 0 Fin.elim0).prod (Measure.pi fun _ : Fin n => S')) := by
  -- one space for the first step and for the dominating pair
  let P : Measure Y → Measure Ω → ℕ → Measure (Y ⊕ Ω) := fun A R t =>
    if t = 0 then A.map Sum.inl else R.map Sum.inr
  have hP : ∀ (A : Measure Y) (R : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure R]
      (t : ℕ), IsProbabilityMeasure (P A R t) := by
    intro A R _ _ t
    by_cases ht : t = 0
    · simp only [P, ht, ite_true]
      exact (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).2 inferInstance
    · simp only [P, ht, ite_false]
      exact (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 inferInstance
  have := hP (κ 0 Fin.elim0) S
  have := hP (κ' 0 Fin.elim0) S'
  have hdom : ∀ t hist, Dominates (P (κ 0 Fin.elim0) S t) (P (κ' 0 Fin.elim0) S' t)
      (κ t hist) (κ' t hist) := by
    intro t hist
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · intro ε
      obtain rfl : hist = Fin.elim0 := Subsingleton.elim _ _
      simp only [P, ite_true]
      have hg : Measurable (Sum.elim id fun _ => Classical.choice (κ 0 Fin.elim0).nonempty_of_neZero
          : Y ⊕ Ω → Y) := measurable_id.sumElim measurable_const
      have h1 := hockeyStick_map_le ε ((κ 0 Fin.elim0).map (Sum.inl : Y → Y ⊕ Ω))
        ((κ' 0 Fin.elim0).map (Sum.inl : Y → Y ⊕ Ω)) hg
      rw [Measure.map_map hg measurable_inl, Measure.map_map hg measurable_inl] at h1
      simpa [Function.comp_def] using h1
    · intro ε
      simp only [P, ht.ne', ite_false]
      refine (h t hist ε).trans ?_
      have hg : Measurable (Sum.elim (fun _ => Classical.choice S.nonempty_of_neZero) id
          : Y ⊕ Ω → Ω) := measurable_const.sumElim measurable_id
      have h1 := hockeyStick_map_le ε (S.map (Sum.inr : Ω → Y ⊕ Ω))
        (S'.map (Sum.inr : Ω → Y ⊕ Ω)) hg
      rw [Measure.map_map hg measurable_inr, Measure.map_map hg measurable_inr] at h1
      simpa [Function.comp_def] using h1
  refine (dominates_adaptiveRun hdom (n + 1) ε).trans ?_
  -- the product on the sum space is an image of the pair on the right
  have key : ∀ (A : Measure Y) (R : Measure Ω) [IsProbabilityMeasure A] [IsProbabilityMeasure R],
      (Measure.pi fun t : Fin (n + 1) => P A R t)
        = ((A.prod (Measure.pi fun _ : Fin n => R)).map
            (Prod.map Sum.inl fun x i => Sum.inr (x i))).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Y ⊕ Ω) 0).symm := by
    intro A R _ _
    have := hP A R
    have h1 := (measurePreserving_piFinSuccAbove (fun t : Fin (n + 1) => P A R t) 0).symm.map_eq
    have h2 : (Measure.pi fun _ : Fin n => R).map (fun x i => (Sum.inr (x i) : Y ⊕ Ω))
        = Measure.pi fun _ : Fin n => R.map Sum.inr := by
      have : ∀ _ : Fin n, SigmaFinite (R.map (Sum.inr : Ω → Y ⊕ Ω)) := fun _ => by
        have := (Measure.isProbabilityMeasure_map_iff
          (measurable_inr (α := Y) (β := Ω)).aemeasurable).2 ‹IsProbabilityMeasure R›
        infer_instance
      exact Measure.pi_map_pi (fun i => measurable_inr.aemeasurable)
    rw [← h1, ← Measure.map_prod_map _ _ measurable_inl (by fun_prop), h2]
    simp [P]
  rw [key, key, hockeyStick_map_equiv]
  exact hockeyStick_map_le ε _ _ (measurable_inl.prodMap (by fun_prop))

end ProductPairs

/-! ### Helpers: a strict gap -/

section Gap

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- `(D, D')` dominates `(A, A')`, and the inequality is strict on one of the two half lines of
levels. -/
private def HalfStrict (A A' : Measure X) (D D' : Measure Y) : Prop :=
  Dominates D D' A A' ∧ ((∀ ε : ℝ, 0 < ε → hockeyStick ε A A' < hockeyStick ε D D') ∨
    ∀ ε : ℝ, ε < 0 → hockeyStick ε A A' < hockeyStick ε D D')

private lemma mixDens_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a x : ℝ) : 0 < mixDens q a x := by
  have := mul_pos hq0 (Real.exp_pos (a * x - a ^ 2 / 2))
  rw [mixDens]; linarith

private lemma measurable_symDens (q a b : ℝ) : Measurable (symDens q a b) := by
  have hm : ∀ a, Measurable fun z : ℝ × Bool => mixDens q a z.1 := fun a => by
    unfold mixDens; fun_prop
  have h2 : MeasurableSet {z : ℝ × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  unfold symDens
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (Measurable.ite h2 (hm a) (hm b)) (Measurable.ite ?_ measurable_const measurable_const)
  exact (measurableSet_lt measurable_const measurable_fst).inter h2

private lemma symDens_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (z : ℝ × Bool) :
    0 ≤ symDens q a b z := by
  unfold symDens
  split_ifs
  · exact (mixDens_pos hq0 hq1 _ _).le
  · exact (mixDens_pos hq0 hq1 _ _).le
  · linarith
  · exact le_rfl

/-- The densities of the two laws of the symmetrised pair have the same zeros. -/
private lemma symDens_eq_zero_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) (z : ℝ × Bool) :
    symDens q a b z = 0 ↔ symDens q b a z = 0 := by
  have h1 : (1 : ℝ) - q ≠ 0 := by linarith
  have h2 := fun a x => (mixDens_pos hq0 hq1 a x).ne'
  unfold symDens
  rw [add_comm b a]
  split_ifs <;> simp [h1, h2]

/-- The density of the larger shift dominates in the upper tail. -/
private lemma eventually_mixDens_lt {q a b : ℝ} (hq0 : 0 < q) (ha : 0 < a) (hab : b < a)
    {K : ℝ} (hK : 0 < K) : ∀ᶠ x in atTop, mixDens q b x < K * mixDens q a x := by
  have hlim : ∀ {k : ℝ}, 0 < k → ∀ d : ℝ,
      Tendsto (fun x : ℝ => Real.exp (-(k * x) + d)) atTop (𝓝 0) := fun {k} hk d =>
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)))
  have h := ((hlim ha 0).const_mul (|1 - q|)).add
    ((hlim (sub_pos.2 hab) (-(b ^ 2 / 2))).const_mul q)
  rw [mul_zero, mul_zero, add_zero] at h
  have hpos : 0 < K * (q * Real.exp (-(a ^ 2 / 2))) := by positivity
  have h2 := ((hlim ha 0).const_mul (K * |1 - q|))
  rw [mul_zero] at h2
  have h3 := h.add h2
  rw [add_zero] at h3
  filter_upwards [h3.eventually_lt_const hpos] with x hx
  have hE := Real.exp_pos (a * x)
  have e1 : Real.exp (-(a * x) + 0) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have e2 : Real.exp (-((a - b) * x) + -(b ^ 2 / 2)) * Real.exp (a * x)
      = Real.exp (b * x - b ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(a ^ 2 / 2)) * Real.exp (a * x) = Real.exp (a * x - a ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 := mul_lt_mul_of_pos_right hx hE
  have h5 : (|1 - q| * Real.exp (-(a * x) + 0)
      + q * Real.exp (-((a - b) * x) + -(b ^ 2 / 2))
      + K * |1 - q| * Real.exp (-(a * x) + 0)) * Real.exp (a * x)
      = |1 - q| + q * Real.exp (b * x - b ^ 2 / 2) + K * |1 - q| := by
    linear_combination (|1 - q| + K * |1 - q|) * e1 + q * e2
  have h6 : K * (q * Real.exp (-(a ^ 2 / 2))) * Real.exp (a * x)
      = K * (q * Real.exp (a * x - a ^ 2 / 2)) := by
    linear_combination K * q * e3
  rw [h5, h6] at h4
  unfold mixDens
  have h7 := mul_le_mul_of_nonneg_left (neg_abs_le (1 - q)) hK.le
  nlinarith [le_abs_self (1 - q)]

/-- Each set `(x₀, ∞) × {i}` has a positive mass. -/
private lemma gaussian_prod_count_ne_zero (x₀ : ℝ) (i : Bool) :
    ((gaussianReal 0 1).prod (Measure.count : Measure Bool)) (Ioi x₀ ×ˢ {i}) ≠ 0 := by
  rw [Measure.prod_prod, Measure.count_singleton, mul_one]
  intro h
  have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at h1

/-- **One more factor `(S, S')` makes a strict gap at each level.** The likelihood ratio of the
symmetrised pair takes arbitrarily large and arbitrarily small values with positive
probability. -/
private lemma HalfStrict.prod_symPair {A A' : Measure X} {D D' : Measure Y} [IsProbabilityMeasure A]
    [IsProbabilityMeasure A'] [IsProbabilityMeasure D] [IsProbabilityMeasure D']
    (h : HalfStrict A A' D D') {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c)
    (hcs : c < 2 * s) (ε : ℝ) :
    hockeyStick ε (A.prod (symPair q s (s - c))) (A'.prod (symPair q (s - c) s))
      < hockeyStick ε (D.prod (symPair q s (s - c))) (D'.prod (symPair q (s - c) s)) := by
  obtain ⟨hS, hS'⟩ := symPair_isProbabilityMeasure hq0.le hq1.le hc hcs.le
  have hs : 0 < s := by linarith
  have hm := measurable_symDens q s (s - c)
  have hm' := measurable_symDens q (s - c) s
  have h0 := symDens_nonneg hq0 hq1 s (s - c)
  have h0' := symDens_nonneg hq0 hq1 (s - c) s
  have hz := symDens_eq_zero_iff hq0 hq1 s (s - c)
  have hle1 := hockeyStick_le_one (P := A.prod (symPair q s (s - c)))
    (Q := A'.prod (symPair q (s - c) s)) ε
  unfold symPair at hS hS' hle1 ⊢
  rw [hockeyStick_prod_withDensity A A' _ hm hm' h0 h0' hz] at hle1 ⊢
  rw [hockeyStick_prod_withDensity D D' _ hm hm' h0 h0' hz]
  have hle : ∀ z, ENNReal.ofReal (symDens q s (s - c) z) * hockeyStick
        (ε + Real.log (symDens q (s - c) s z / symDens q s (s - c) z)) A A'
      ≤ ENNReal.ofReal (symDens q s (s - c) z) * hockeyStick
        (ε + Real.log (symDens q (s - c) s z / symDens q s (s - c) z)) D D' := fun z => by
    gcongr; exact h.1 _
  -- a strict inequality on a set `(x₀, ∞) × {i}` is sufficient
  suffices hsuff : ∃ (x₀ : ℝ) (i : Bool), ∀ x > x₀, 0 < symDens q s (s - c) (x, i) ∧
      hockeyStick (ε + Real.log (symDens q (s - c) s (x, i) / symDens q s (s - c) (x, i))) A A'
      < hockeyStick (ε + Real.log (symDens q (s - c) s (x, i) / symDens q s (s - c) (x, i))) D D' by
    obtain ⟨x₀, i, hx⟩ := hsuff
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
      (measurable_slice_hockeyStick D D' hm hm' ε).aemeasurable
      (hle1.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ hle)
      (gaussian_prod_count_ne_zero x₀ i) (ae_of_all _ ?_)
    rintro ⟨x, j⟩ ⟨hx1, hj⟩
    obtain rfl : j = i := hj
    obtain ⟨h1, h2⟩ := hx x hx1
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofReal_ne_top h2
  -- the values of the densities above the midpoint
  have hval : ∀ (a b x : ℝ), (a + b) / 2 < x → symDens q a b (x, true) = mixDens q a x ∧
      symDens q a b (x, false) = mixDens q b x := fun a b x hx => by
    constructor <;> simp [symDens, hx]
  have hpos := mixDens_pos hq0 hq1
  have hev := (eventually_mixDens_lt (K := Real.exp (-ε)) hq0 hs (sub_lt_self s hc)
    (Real.exp_pos _)).and (eventually_gt_atTop ((s + (s - c)) / 2))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hev
  have hx₀' : ∀ x > x₀, mixDens q (s - c) x / mixDens q s x < Real.exp (-ε)
      ∧ (s + (s - c)) / 2 < x := fun x hx =>
    ⟨(div_lt_iff₀ (hpos _ _)).2 (hx₀ x hx.le).1, (hx₀ x hx.le).2⟩
  rcases h.2 with h2 | h2
  · -- the copy `false`: the level is positive. The ratio is `mixDens s / mixDens (s - c)`.
    have hev' := (eventually_mixDens_lt (K := Real.exp ε) hq0 hs (sub_lt_self s hc)
      (Real.exp_pos _)).and (eventually_gt_atTop ((s + (s - c)) / 2))
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 hev'
    refine ⟨x₁, false, fun x hx => ?_⟩
    obtain ⟨g1, g2⟩ := hx₁ x hx.le
    rw [(hval s (s - c) x g2).2, (hval (s - c) s x (by linarith)).2]
    refine ⟨hpos _ _, h2 _ ?_⟩
    have g3 : Real.exp (-ε) < mixDens q s x / mixDens q (s - c) x := by
      rw [lt_div_iff₀ (hpos _ _), Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
      exact g1
    have := (Real.lt_log_iff_exp_lt (div_pos (hpos _ _) (hpos _ _))).2 g3
    linarith
  · refine ⟨x₀, true, fun x hx => ?_⟩
    obtain ⟨g1, g2⟩ := hx₀' x hx
    rw [(hval s (s - c) x g2).1, (hval (s - c) s x (by linarith)).1]
    refine ⟨hpos _ _, h2 _ ?_⟩
    have := (Real.log_lt_iff_lt_exp (div_pos (hpos _ _) (hpos _ _))).2 g1
    linarith

/-- The gap for `n + 1` more factors. -/
private lemma HalfStrict.prod_pi_symPair {A A' : Measure X} {D D' : Measure Y}
    [IsProbabilityMeasure A] [IsProbabilityMeasure A'] [IsProbabilityMeasure D]
    [IsProbabilityMeasure D'] (h : HalfStrict A A' D D') {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hcs : c < 2 * s) (n : ℕ) (ε : ℝ) :
    hockeyStick ε (A.prod (Measure.pi fun _ : Fin (n + 1) => symPair q s (s - c)))
        (A'.prod (Measure.pi fun _ : Fin (n + 1) => symPair q (s - c) s))
      < hockeyStick ε (D.prod (Measure.pi fun _ : Fin (n + 1) => symPair q s (s - c)))
        (D'.prod (Measure.pi fun _ : Fin (n + 1) => symPair q (s - c) s)) := by
  obtain ⟨hS, hS'⟩ := symPair_isProbabilityMeasure hq0.le hq1.le hc hcs.le
  induction n generalizing ε with
  | zero =>
    rw [hockeyStick_prod_pi_succ, hockeyStick_prod_pi_succ]
    refine HalfStrict.prod_symPair ?_ hq0 hq1 hc hcs ε
    refine ⟨fun ε => ?_, ?_⟩
    · rw [hockeyStick_prod_pi_zero, hockeyStick_prod_pi_zero]; exact h.1 ε
    · simp_rw [hockeyStick_prod_pi_zero]; exact h.2
  | succ n ih =>
    rw [hockeyStick_prod_pi_succ, hockeyStick_prod_pi_succ]
    exact HalfStrict.prod_symPair ⟨fun ε => (ih ε).le, Or.inl fun ε _ => ih ε⟩ hq0 hq1 hc hcs ε

end Gap

/-! ### Helpers: one step -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {B Ω : Type*} [MeasurableSpace B] [MeasurableSpace Ω]

omit [BorelSpace E] in
private lemma mixStep_apply (q : ℝ≥0∞) (σ : ℝ≥0) (v : E) (S : Set E) :
    mixStep q σ v S = (1 - q) * isoGaussian E σ S
      + q * ((isoGaussian E σ).map fun x => v + x) S := by
  rw [mixStep, mix_apply]

/-- The translated step depends measurably on its parameters. -/
private lemma measurable_mixStep_map_add {A : Type*} [MeasurableSpace A] (q : ℝ≥0∞) (σ : ℝ≥0)
    {y f : A → E} (hy : Measurable y) (hf : Measurable f) :
    Measurable fun a => (mixStep q σ (f a)).map fun x => y a + x := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : ∀ a, ((mixStep q σ (f a)).map fun x => y a + x) S
      = (1 - q) * ((isoGaussian E σ).map fun x => y a + x) S
        + q * ((isoGaussian E σ).map fun x => (y a + f a) + x) S := fun a => by
    rw [mixStep, mix_map _ _ _ (measurable_const_add _), mix_apply,
      Measure.map_map (measurable_const_add _) (measurable_const_add _)]
    simp [Function.comp_def, add_assoc]
  simp_rw [e]
  exact (((Measure.measurable_coe hS).comp (SGD.measurable_map_add_left hy _)).const_mul _).add
    (((Measure.measurable_coe hS).comp (SGD.measurable_map_add_left (hy.add hf) _)).const_mul _)

/-- The step kernel is measurable if the law of the coins is s-finite. -/
private lemma measurable_nestedStep {A : Type*} [MeasurableSpace A] (q : ℝ≥0∞) (σ : ℝ≥0)
    (ρ : Measure B) [SFinite ρ] {y f : A → B → E} (hy : Measurable fun p : A × B => y p.1 p.2)
    (hf : Measurable fun p : A × B => f p.1 p.2) :
    Measurable fun a => ρ.bind fun b => (mixStep q σ (f a b)).map fun x => y a b + x := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hm := (Measure.measurable_coe hS).comp (measurable_mixStep_map_add q σ hy hf)
  have e : ∀ a, (ρ.bind fun b => (mixStep q σ (f a b)).map fun x => y a b + x) S
      = ∫⁻ b, ((mixStep q σ (f a b)).map fun x => y a b + x) S ∂ρ := fun a =>
    Measure.bind_apply hS (measurable_mixStep_map_add q σ (hy.comp measurable_prodMk_left)
      (hf.comp measurable_prodMk_left)).aemeasurable
  simp_rw [e]
  exact hm.lintegral_prod_right'

private lemma isProbabilityMeasure_mixStep_map_add {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (v y : E) :
    IsProbabilityMeasure ((mixStep q σ v).map fun x => y + x) := by
  have := mixStep_isProbabilityMeasure hq σ v
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add y).aemeasurable).2 this

/-- The step with noise `σ` is a scaled step with unit noise. -/
private lemma mixStep_eq_map_smul (q : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) (v : E) :
    mixStep q σ v = (mixStep q 1 ((σ : ℝ)⁻¹ • v)).map fun x => (σ : ℝ) • x := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h1 : (isoGaussian E ((1 : ℝ≥0) : ℝ)).map (fun x => (σ : ℝ) • x) = isoGaussian E σ := by
    simp [isoGaussian]
  have h2 : ((isoGaussian E ((1 : ℝ≥0) : ℝ)).map fun x => (σ : ℝ)⁻¹ • v + x).map
      (fun x => (σ : ℝ) • x) = (isoGaussian E σ).map fun x => v + x := by
    rw [← h1, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [smul_smul, hσ']
  rw [mixStep, mixStep, mix_map _ _ _ (by fun_prop), h1, h2]

private lemma hockeyStick_mixStep_scale (q : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) (v v' : E) (ε : ℝ) :
    hockeyStick ε (mixStep q σ v) (mixStep q σ v')
      = hockeyStick ε (mixStep q 1 ((σ : ℝ)⁻¹ • v)) (mixStep q 1 ((σ : ℝ)⁻¹ • v')) := by
  rw [mixStep_eq_map_smul q hσ v, mixStep_eq_map_smul q hσ v']
  exact hockeyStick_map_equiv ε _ _ (MeasurableEquiv.smul₀ (σ : ℝ) (NNReal.coe_ne_zero.2 hσ))

/-- The total variation bound for two steps: the shift `v` against the shift `w`. -/
private lemma mixStep_apply_le (q : ℝ≥0∞) (hq : q ≤ 1) (v w : E) {S : Set E}
    (hS : MeasurableSet S) :
    mixStep q 1 v S ≤ mixStep q 1 w S + gdpProfile 0 ‖v - w‖ := by
  have hshift : ((isoGaussian E ((1 : ℝ≥0) : ℝ)).map fun x => v + x) S
      ≤ ((isoGaussian E ((1 : ℝ≥0) : ℝ)).map fun x => w + x) S + gdpProfile 0 ‖v - w‖ := by
    rcases (norm_nonneg (v - w)).eq_or_lt with h | h
    · obtain rfl : v = w := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
      exact le_self_add
    · -- translate by `w`
      have h1 := (isoGaussian_isGDPNoise (E := E) (σ := ((1 : ℝ≥0) : ℝ)) (by simp)).shift (v - w)
      have h1' : (0 : ℝ) < ‖v - w‖ / ((1 : ℝ≥0) : ℝ) := by simpa using h
      have h2 := indist_approx_iff.1 (h1.approx_of_gdp h1' le_rfl)
        ((fun x => w + x) ⁻¹' S) (measurable_const_add w hS)
      rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, NNReal.coe_one, div_one,
        ← gdpProfile_of_pos h] at h2
      rw [Measure.map_apply (measurable_const_add _) hS,
        Measure.map_apply (measurable_const_add _) hS]
      refine le_trans (le_of_eq ?_) h2
      rw [NNReal.coe_one, Measure.map_apply (measurable_add_const _) (measurable_const_add w hS)]
      congr 1
      ext x
      simp only [mem_preimage]
      rw [show w + (x + (v - w)) = v + x by abel]
  rw [mixStep_apply, mixStep_apply, add_assoc]
  gcongr
  calc q * ((isoGaussian E ((1 : ℝ≥0) : ℝ)).map fun x => v + x) S
      ≤ q * (((isoGaussian E ((1 : ℝ≥0) : ℝ)).map fun x => w + x) S + gdpProfile 0 ‖v - w‖) := by
        gcongr
    _ ≤ _ := by rw [mul_add]; gcongr; exact mul_le_of_le_one_left' hq

/-- The divergence with a common second factor is upper semicontinuous in the two shifts. -/
private lemma upperSemicontinuous_hockeyStick_prod {q : ℝ≥0∞} (hq : q ≤ 1) (R R' : Measure Ω)
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] (ε : ℝ) :
    UpperSemicontinuous fun p : E × E =>
      hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R') := by
  have hprob := fun v : E => mixStep_isProbabilityMeasure hq 1 v
  -- the total variation bound for the products
  have htv : ∀ (V : Measure Ω) [IsProbabilityMeasure V] (v w : E) {S : Set (E × Ω)},
      MeasurableSet S → ((mixStep q 1 v).prod V) S
        ≤ ((mixStep q 1 w).prod V) S + gdpProfile 0 ‖v - w‖ := by
    intro V _ v w S hS
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS]
    calc _ ≤ ∫⁻ z, (mixStep q 1 w ((fun x => (x, z)) ⁻¹' S) + gdpProfile 0 ‖v - w‖) ∂V :=
          lintegral_mono fun z => mixStep_apply_le q hq v w (measurable_prodMk_right hS)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  intro p y hy
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hbound : ∀ p' : E × E,
      hockeyStick ε ((mixStep q 1 p'.1).prod R) ((mixStep q 1 p'.2).prod R')
        ≤ hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R')
          + (c * gdpProfile 0 ‖p.2 - p'.2‖ + gdpProfile 0 ‖p'.1 - p.1‖) := by
    intro p'
    rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    calc _ ≤ ((mixStep q 1 p.1).prod R) S + gdpProfile 0 ‖p'.1 - p.1‖ := htv R _ _ hS
      _ ≤ (c * ((mixStep q 1 p.2).prod R') S
          + hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R'))
          + gdpProfile 0 ‖p'.1 - p.1‖ := by gcongr; exact apply_le_hockeyStick ε _ _ hS
      _ ≤ (c * (((mixStep q 1 p'.2).prod R') S + gdpProfile 0 ‖p.2 - p'.2‖)
          + hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R'))
          + gdpProfile 0 ‖p'.1 - p.1‖ := by gcongr; exact htv R' _ _ hS
      _ = _ := by ring
  have hprof : ∀ {g : E × E → E}, Continuous g → g p = 0 →
      Tendsto (fun p' => gdpProfile 0 ‖g p'‖) (𝓝 p) (𝓝 0) := by
    intro g hg h0
    have h1 : Continuous fun p' => gdpProfile 0 ‖g p'‖ :=
      (continuousOn_gdpProfile 0).comp_continuous (by fun_prop) fun p' => norm_nonneg _
    have h2 := h1.tendsto p
    simpa [h0, gdpProfile] using h2
  have hlim : Tendsto (fun p' : E × E =>
      hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R')
        + (c * gdpProfile 0 ‖p.2 - p'.2‖ + gdpProfile 0 ‖p'.1 - p.1‖)) (𝓝 p)
      (𝓝 (hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R'))) := by
    have h1 := ENNReal.Tendsto.const_mul (a := c)
      (hprof (g := fun p' => p.2 - p'.2) (by fun_prop) (by simp)) (Or.inr ENNReal.ofReal_ne_top)
    have h2 := (h1.add (hprof (g := fun p' => p'.1 - p.1) (by fun_prop) (by simp))).const_add
      (hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R'))
    simpa using h2
  filter_upwards [hlim.eventually_lt_const hy] with p' hp' using (hbound p').trans_lt hp'

end Step

/-! ### The mechanism -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [MeasurableSpace B]

/-- One adaptive step with patient sampling. `ρ t` is the law of the coins `b` of the other
patients, `y` is their contribution, `f` is the contribution of the protected patient. -/
noncomputable def nestedKernel (q : ℝ≥0∞) (σ : ℝ≥0) (ρ : ℕ → Measure B)
    [∀ t, IsProbabilityMeasure (ρ t)]
    (y f : ∀ t : ℕ, (Fin t → E) → B → E)
    (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
    (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2) (t : ℕ) :
    Kernel (Fin t → E) E where
  toFun hist := (ρ t).bind fun b => (mixStep q σ (f t hist b)).map fun x => y t hist b + x
  measurable' := measurable_nestedStep q σ (ρ t) (hy t) (hf t)

/-- The transcript of `T` adaptive steps with patient sampling. -/
noncomputable def nestedRun (q : ℝ≥0∞) (σ : ℝ≥0) (ρ : ℕ → Measure B)
    [∀ t, IsProbabilityMeasure (ρ t)]
    (y f : ∀ t : ℕ, (Fin t → E) → B → E)
    (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
    (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2) (T : ℕ) : Measure (Fin T → E) :=
  adaptiveRun (nestedKernel q σ ρ y f hy hf) T

/-! ### Helpers: the kernel of the run -/

private lemma isMarkovKernel_nestedKernel {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) (ρ : ℕ → Measure B)
    [∀ t, IsProbabilityMeasure (ρ t)] {y f : ∀ t : ℕ, (Fin t → E) → B → E}
    (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
    (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2) (t : ℕ) :
    IsMarkovKernel (nestedKernel q σ ρ y f hy hf t) := by
  refine ⟨fun hist => ⟨?_⟩⟩
  have h := fun b => isProbabilityMeasure_mixStep_map_add hq σ (f t hist b) (y t hist b)
  have hm : Measurable fun b => (mixStep q σ (f t hist b)).map fun x => y t hist b + x :=
    measurable_mixStep_map_add q σ ((hy t).comp measurable_prodMk_left)
      ((hf t).comp measurable_prodMk_left)
  change ((ρ t).bind fun b => (mixStep q σ (f t hist b)).map fun x => y t hist b + x) univ = 1
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  simp

/-- One step of the family is dominated by the symmetrised pair with the shifts in units of `σ`. -/
private lemma dominates_mixStep_scaled {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {σ : ℝ≥0} (hσ : σ ≠ 0) {v v' : E} (hv : ‖v‖ ≤ s) (hv' : ‖v'‖ ≤ s)
    (hvv : ‖v - v'‖ ≤ c) :
    Dominates (symPair q (s / σ) (s / σ - c / σ)) (symPair q (s / σ - c / σ) (s / σ))
      (mixStep (ENNReal.ofReal q) σ v) (mixStep (ENNReal.ofReal q) σ v') := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : ∀ {u : E} {r : ℝ}, ‖u‖ ≤ r → ‖(σ : ℝ)⁻¹ • u‖ ≤ r / σ := fun {u r} hu => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ'.le, div_eq_inv_mul]
    gcongr
  intro ε
  rw [hockeyStick_mixStep_scale _ hσ]
  refine dominates_mixStep hq0 hq1 (div_pos hc hσ') ?_ (hn hv) (hn hv') ?_ ε
  · rw [← mul_div_assoc]; gcongr
  · rw [← smul_sub]; exact hn hvv

/-- Each step of the run is dominated by the symmetrised pair. -/
private lemma dominates_nestedKernel {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c)
    (hcs : c ≤ 2 * s) {σ : ℝ≥0} (hσ : σ ≠ 0) (ρ : ℕ → Measure B)
    [∀ t, IsProbabilityMeasure (ρ t)] {y f f' : ∀ t : ℕ, (Fin t → E) → B → E}
    (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
    (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2)
    (hf' : ∀ t, Measurable fun p : (Fin t → E) × B => f' t p.1 p.2)
    (h1 : ∀ t h b, ‖f t h b‖ ≤ s) (h2 : ∀ t h b, ‖f' t h b‖ ≤ s)
    (h3 : ∀ t h b, ‖f t h b - f' t h b‖ ≤ c) (t : ℕ) (hist : Fin t → E) :
    Dominates (symPair q (s / σ) (s / σ - c / σ)) (symPair q (s / σ - c / σ) (s / σ))
      (nestedKernel (ENNReal.ofReal q) σ ρ y f hy hf t hist)
      (nestedKernel (ENNReal.ofReal q) σ ρ y f' hy hf' t hist) := by
  have hyt : Measurable fun b => y t hist b := (hy t).comp measurable_prodMk_left
  exact Dominates.bind (ρ t)
    (measurable_mixStep_map_add _ σ hyt ((hf t).comp measurable_prodMk_left))
    (measurable_mixStep_map_add _ σ hyt ((hf' t).comp measurable_prodMk_left)) fun b =>
      (dominates_mixStep_scaled hq0 hq1 hc hcs hσ (h1 t hist b) (h2 t hist b)
        (h3 t hist b)).map_const_add _

/-- A dominating pair of the family dominates the symmetrised pair. -/
private lemma dominates_symPair_of_family [Nontrivial E] {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 < c) (hcs : c ≤ 2 * s) {σ : ℝ≥0} (hσ : σ ≠ 0) {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω}
    (hPQ : ∀ v v' : E, ‖v‖ ≤ s → ‖v'‖ ≤ s → ‖v - v'‖ ≤ c →
      Dominates P Q (mixStep (ENNReal.ofReal q) σ v) (mixStep (ENNReal.ofReal q) σ v')) :
    Dominates P Q (symPair q (s / σ) (s / σ - c / σ)) (symPair q (s / σ - c / σ) (s / σ)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hq : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have hn : ∀ a : ℝ, ‖a • e‖ = |a| := fun a => by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hsc : ∀ a : ℝ, (σ : ℝ)⁻¹ • a • e = (a / σ) • e := fun a => by
    rw [smul_smul, div_eq_inv_mul]
  have hc' : 0 < c / σ := div_pos hc hσ'
  have hcs' : c / σ ≤ 2 * (s / σ) := by rw [← mul_div_assoc]; gcongr
  have b1 : ‖s • e‖ ≤ s := by rw [hn, abs_of_nonneg (by linarith)]
  have b2 : ‖(s - c) • e‖ ≤ s := by rw [hn, abs_le]; constructor <;> linarith
  have b3 : ‖s • e - (s - c) • e‖ ≤ c := by
    rw [← sub_smul, hn, sub_sub_cancel, abs_of_pos hc]
  intro ε
  rcases le_total 0 ε with hε | hε
  · rw [hockeyStick_symPair hq0 hq1 hc' hcs' hε, ← hockeyStick_mixStep_smul hq _ _ he,
      ← sub_div, ← hsc, ← hsc, ← hockeyStick_mixStep_scale _ hσ]
    exact hPQ _ _ b1 b2 b3 ε
  · rw [hockeyStick_symPair_of_nonpos hq0 hq1 hc' hcs' hε, ← hockeyStick_mixStep_smul hq _ _ he,
      ← sub_div, ← hsc, ← hsc, ← hockeyStick_mixStep_scale _ hσ]
    exact hPQ _ _ b2 b1 (by rwa [norm_sub_rev]) ε

/-! ### Main results -/

/-- The product of the symmetrised pair is a valid bound for `T` adaptive steps. The noise is `σ`,
the shifts of the pair are in units of `σ`. -/
theorem dominates_nestedRun {q s c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (hcs : c ≤ 2 * s)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (ρ : ℕ → Measure B) [∀ t, IsProbabilityMeasure (ρ t)]
    {y f f' : ∀ t : ℕ, (Fin t → E) → B → E}
    (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
    (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2)
    (hf' : ∀ t, Measurable fun p : (Fin t → E) × B => f' t p.1 p.2)
    (h1 : ∀ t h b, ‖f t h b‖ ≤ s) (h2 : ∀ t h b, ‖f' t h b‖ ≤ s)
    (h3 : ∀ t h b, ‖f t h b - f' t h b‖ ≤ c) (T : ℕ) :
    Dominates (Measure.pi fun _ : Fin T => symPair q (s / σ) (s / σ - c / σ))
      (Measure.pi fun _ : Fin T => symPair q (s / σ - c / σ) (s / σ))
      (nestedRun (ENNReal.ofReal q) σ ρ y f hy hf T)
      (nestedRun (ENNReal.ofReal q) σ ρ y f' hy hf' T) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hq : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  obtain ⟨_, _⟩ := symPair_isProbabilityMeasure hq0 hq1 (div_pos hc hσ')
    (show c / σ ≤ 2 * (s / σ) by rw [← mul_div_assoc]; gcongr)
  have := isMarkovKernel_nestedKernel hq σ ρ hy hf
  have := isMarkovKernel_nestedKernel hq σ ρ hy hf'
  exact dominates_adaptiveRun (P := fun _ => symPair q (s / σ) (s / σ - c / σ))
    (Q := fun _ => symPair q (s / σ - c / σ) (s / σ))
    (dominates_nestedKernel hq0 hq1 hc hcs hσ ρ hy hf hf' h1 h2 h3) T

/-- **The product of a dominating pair is not tight.** Let `0 < q < 1`, `0 < c < 2 s`, `T ≥ 2`. Let
`(P, Q)` be a dominating pair for one step, that is, for each pair of contributions `v, v'` with
`‖v‖, ‖v'‖ ≤ s` and `‖v - v'‖ ≤ c`. Then for each real `ε` there is a fixed gap `η > 0`: each
adaptive training run with these norm bounds has a divergence of at most
`H_ε(P^T ‖ Q^T) - η`. The gap does not depend on the training run. -/
theorem nested_product_not_tight [Nontrivial E] {q s c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hcs : c < 2 * s) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (hT : 2 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (hPQ : ∀ v v' : E, ‖v‖ ≤ s → ‖v'‖ ≤ s → ‖v - v'‖ ≤ c →
      Dominates P Q (mixStep (ENNReal.ofReal q) σ v) (mixStep (ENNReal.ofReal q) σ v'))
    (ε : ℝ) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ (ρ : ℕ → Measure B) (_ : ∀ t, IsProbabilityMeasure (ρ t))
      (y f f' : ∀ t : ℕ, (Fin t → E) → B → E)
      (hy : ∀ t, Measurable fun p : (Fin t → E) × B => y t p.1 p.2)
      (hf : ∀ t, Measurable fun p : (Fin t → E) × B => f t p.1 p.2)
      (hf' : ∀ t, Measurable fun p : (Fin t → E) × B => f' t p.1 p.2),
      (∀ t h b, ‖f t h b‖ ≤ s) → (∀ t h b, ‖f' t h b‖ ≤ s) →
      (∀ t h b, ‖f t h b - f' t h b‖ ≤ c) →
      hockeyStick ε (nestedRun (ENNReal.ofReal q) σ ρ y f hy hf T)
          (nestedRun (ENNReal.ofReal q) σ ρ y f' hy hf' T) + η
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hq : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1.le
  have hc' : 0 < c / σ := div_pos hc hσ'
  have hcs' : c / σ < 2 * (s / σ) := by rw [← mul_div_assoc]; gcongr
  obtain ⟨hS, hS'⟩ := symPair_isProbabilityMeasure hq0.le hq1.le hc' hcs'.le
  have hprob := fun v : E => mixStep_isProbabilityMeasure hq 1 v
  have hPS := dominates_symPair_of_family hq0.le hq1.le hc hcs.le hσ hPQ
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 + 1 := ⟨T - 2, by omega⟩
  set S := symPair q (s / σ) (s / σ - c / σ)
  set S' := symPair q (s / σ - c / σ) (s / σ)
  -- the value for a first step with the fixed shifts `p`, and `n + 1` more factors `(S, S')`
  let G : E × E → ℝ≥0∞ := fun p =>
    hockeyStick ε ((mixStep (ENNReal.ofReal q) 1 p.1).prod (Measure.pi fun _ : Fin (n + 1) => S))
      ((mixStep (ENNReal.ofReal q) 1 p.2).prod (Measure.pi fun _ : Fin (n + 1) => S'))
  let K : Set (E × E) := {p | ‖p.1‖ ≤ s / σ ∧ ‖p.2‖ ≤ s / σ ∧ ‖p.1 - p.2‖ ≤ c / σ}
  have hs' : 0 ≤ s / σ := by linarith
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : E) (s / σ)).prod
      (isCompact_closedBall (0 : E) (s / σ))).of_isClosed_subset ?_ ?_
    · have c1 : Continuous fun p : E × E => ‖p.1‖ := by fun_prop
      have c2 : Continuous fun p : E × E => ‖p.2‖ := by fun_prop
      have c3 : Continuous fun p : E × E => ‖p.1 - p.2‖ := by fun_prop
      exact (isClosed_le c1 continuous_const).inter
        ((isClosed_le c2 continuous_const).inter (isClosed_le c3 continuous_const))
    · rintro p ⟨h1, h2, -⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  have hK0 : K.Nonempty := ⟨(0, 0), by simpa [K] using ⟨hs', hc'.le⟩⟩
  -- the largest value on the compact family
  have husc : UpperSemicontinuous G := upperSemicontinuous_hockeyStick_prod hq
    (Measure.pi fun _ : Fin (n + 1) => S) (Measure.pi fun _ : Fin (n + 1) => S') ε
  obtain ⟨p, hp, hmax⟩ := (husc.upperSemicontinuousOn K).exists_isMaxOn hK0 hK
  have hGmax : ∀ p' ∈ K, G p' ≤ G p := fun p' hp' => hmax hp'
  -- it is strictly below the value of the product of the symmetrised pair
  have hstrict : G p < hockeyStick ε (Measure.pi fun _ : Fin (n + 1 + 1) => S)
      (Measure.pi fun _ : Fin (n + 1 + 1) => S') := by
    have h := HalfStrict.prod_pi_symPair (A := mixStep (ENNReal.ofReal q) 1 p.1)
      (A' := mixStep (ENNReal.ofReal q) 1 p.2) (D := S) (D' := S')
      ⟨dominates_mixStep hq0.le hq1.le hc' hcs'.le hp.1 hp.2.1 hp.2.2,
        mixStep_lt_sym hq0 hq1 hc' hcs' hp.1 hp.2.1 hp.2.2⟩ hq0 hq1 hc' hcs' n ε
    refine h.trans_le (le_of_eq ?_)
    rw [← pi_map_piFinSuccAbove_last (fun _ => S) (n + 1),
      ← pi_map_piFinSuccAbove_last (fun _ => S') (n + 1), hockeyStick_map_equiv]
  have hfin : G p < hockeyStick ε (Measure.pi fun _ : Fin (n + 1 + 1) => P)
      (Measure.pi fun _ : Fin (n + 1 + 1) => Q) :=
    hstrict.trans_le (hPS.pi_const (n + 1 + 1) ε)
  refine ⟨_, tsub_pos_of_lt hfin, ?_⟩
  intro ρ hρ y f f' hy hf hf' h1 h2 h3
  refine le_trans ?_ (add_tsub_cancel_of_le hfin.le).le
  gcongr
  -- the run: all later steps are dominated by `(S, S')`
  have := isMarkovKernel_nestedKernel hq σ ρ hy hf
  have := isMarkovKernel_nestedKernel hq σ ρ hy hf'
  refine (hockeyStick_adaptiveRun_succ_le
    (dominates_nestedKernel hq0.le hq1.le hc hcs.le hσ ρ hy hf hf' h1 h2 h3) (n + 1) ε).trans ?_
  -- the first step is a mixture over the coins of translated pairs of the family
  have hy0 : Measurable fun b => y 0 Fin.elim0 b := (hy 0).comp measurable_prodMk_left
  have hpr := fun (v z : E) => isProbabilityMeasure_mixStep_map_add hq σ v z
  refine hockeyStick_bind_prod_le (ρ 0)
    (K := fun b => (mixStep (ENNReal.ofReal q) σ (f 0 Fin.elim0 b)).map
      fun x => y 0 Fin.elim0 b + x)
    (L := fun b => (mixStep (ENNReal.ofReal q) σ (f' 0 Fin.elim0 b)).map
      fun x => y 0 Fin.elim0 b + x)
    (measurable_mixStep_map_add _ σ hy0 ((hf 0).comp measurable_prodMk_left))
    (measurable_mixStep_map_add _ σ hy0 ((hf' 0).comp measurable_prodMk_left)) _ _ fun b => ?_
  have hn : ∀ {u : E} {r : ℝ}, ‖u‖ ≤ r → ‖(σ : ℝ)⁻¹ • u‖ ≤ r / σ := fun {u r} hu => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ'.le, div_eq_inv_mul]
    gcongr
  refine le_trans ?_ (hGmax ((σ : ℝ)⁻¹ • f 0 Fin.elim0 b, (σ : ℝ)⁻¹ • f' 0 Fin.elim0 b)
    ⟨hn (h1 0 _ b), hn (h2 0 _ b), by rw [← smul_sub]; exact hn (h3 0 _ b)⟩)
  -- remove the translation and the scale
  have key : ∀ (v : E) (R : Measure (Fin (n + 1) → ℝ × Bool)) [IsProbabilityMeasure R],
      ((mixStep (ENNReal.ofReal q) σ v).map fun x => y 0 Fin.elim0 b + x).prod R
        = ((mixStep (ENNReal.ofReal q) 1 ((σ : ℝ)⁻¹ • v)).prod R).map
          (Prod.map (fun x => y 0 Fin.elim0 b + (σ : ℝ) • x) id) := by
    intro v R _
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      mixStep_eq_map_smul _ hσ v, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [key, key]
  exact hockeyStick_map_le ε _ _ (by fun_prop)

/-- **The case `c = 2 s`: the product is tight.** The fixed contributions `s • e` and `-(s • e)`
reach the product of the symmetrised pair for each real `ε`. -/
theorem nested_product_tight {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin T => mixStep (ENNReal.ofReal q) σ (s • e))
        (Measure.pi fun _ : Fin T => mixStep (ENNReal.ofReal q) σ (-(s • e)))
      = hockeyStick ε (Measure.pi fun _ : Fin T => symPair q (s / σ) (-(s / σ)))
          (Measure.pi fun _ : Fin T => symPair q (-(s / σ)) (s / σ)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hq : ENNReal.ofReal q ≤ 1 := ENNReal.ofReal_le_one.2 hq1
  have ha : 0 < s / σ := div_pos hs hσ'
  have hcs : 2 * (s / σ) ≤ 2 * (s / σ) := le_rfl
  have hneg : s / σ - 2 * (s / σ) = -(s / σ) := by ring
  have hprob := fun v : E => mixStep_isProbabilityMeasure hq σ v
  have hP := symPair_isProbabilityMeasure hq0 hq1 (mul_pos two_pos ha) hcs
  rw [hneg] at hP
  obtain ⟨_, _⟩ := hP
  -- the pair in units of `σ` along the line
  have hline : ∀ (a b : ℝ) (ε : ℝ), hockeyStick ε (mixStep (ENNReal.ofReal q) σ (a • e))
      (mixStep (ENNReal.ofReal q) σ (b • e)) = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (a / σ))
        (mixStep (ENNReal.ofReal q) 1 (b / σ)) := fun a b ε => by
    rw [hockeyStick_mixStep_scale _ hσ, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul,
      hockeyStick_mixStep_smul hq _ _ he]
  -- the reflection `x ↦ -x` swaps the two laws; use it on the line with the unit vector `-1`
  have hrefl : ∀ (a b : ℝ) (ε : ℝ), hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a)
      (mixStep (ENNReal.ofReal q) 1 b) = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (-a))
        (mixStep (ENNReal.ofReal q) 1 (-b)) := fun a b ε => by
    have h := hockeyStick_mixStep_smul hq a b (e := (-1 : ℝ)) (by simp) ε
    simpa using h.symm
  -- the two pairs have the same profile
  have hprof : ∀ ε, hockeyStick ε (mixStep (ENNReal.ofReal q) σ (s • e))
      (mixStep (ENNReal.ofReal q) σ (-(s • e)))
        = hockeyStick ε (symPair q (s / σ) (-(s / σ))) (symPair q (-(s / σ)) (s / σ)) := by
    intro ε
    have h1 := hline s (-s) ε
    rw [neg_smul, neg_div] at h1
    rw [h1]
    rcases le_total 0 ε with hε | hε
    · have h2 := hockeyStick_symPair hq0 hq1 (mul_pos two_pos ha) hcs hε
      rw [hneg] at h2
      exact h2.symm
    · have h2 := hockeyStick_symPair_of_nonpos hq0 hq1 (mul_pos two_pos ha) hcs hε
      rw [hneg] at h2
      rw [h2, hrefl, neg_neg]
  exact le_antisymm (Dominates.pi_const (fun ε => (hprof ε).le) T ε)
    (Dominates.pi_const (fun ε => (hprof ε).ge) T ε)

end DPLean
