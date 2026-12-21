import DPLean.Core.Curve

/-!
# Indistinguishability

This file has two layers.

1. `IndistSpace Par X`: an abstract notion of "`x` and `y` are `p`-close", with
   parameters `p` in a monoid `Par`. It has only two laws: reflexivity and a chain rule.
   The chain rule is the only fact that group privacy needs.

2. `Indist c P Q`: the concrete notion for probability measures. `Q S ≤ c (P S)`
   for all measurable events `S`. This is an `IndistSpace Curve (Measure Ω)`.

`Private Adj p F` says that the map `F` sends `Adj`-adjacent inputs to `p`-close outputs.
With measures this is differential privacy (`DP`). With a normed space as output
this is a sensitivity bound (see `DPLean.Core.Sensitivity`).
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace DPLean

/-! ### The abstract layer -/

/-- A type `X` with a notion of closeness that has parameters in a monoid `Par`.
`close p x y` reads: "`y` is within `p` of `x`". -/
class IndistSpace (Par : Type*) (X : Type*) [Monoid Par] where
  /-- `y` is within `p` of `x`. -/
  close : Par → X → X → Prop
  /-- Each point is within `1` (the neutral parameter) of itself. -/
  close_refl : ∀ x, close 1 x x
  /-- Chain rule: a step `p` and then a step `q` give a step `q * p`. -/
  close_trans : ∀ {p q : Par} {x y z : X}, close p x y → close q y z → close (q * p) x z

namespace IndistSpace

variable {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]

/-- The parameter of a chain whose step `k` has parameter `p k`:
`p (n-1) * ... * p 1 * p 0`. -/
def chainParam (p : ℕ → Par) : ℕ → Par
  | 0 => 1
  | n + 1 => p n * chainParam p n

@[simp] theorem chainParam_zero (p : ℕ → Par) : chainParam p 0 = 1 := rfl

@[simp] theorem chainParam_succ (p : ℕ → Par) (n : ℕ) :
    chainParam p (n + 1) = p n * chainParam p n := rfl

theorem chainParam_const (p : Par) (n : ℕ) : chainParam (fun _ => p) n = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [chainParam_succ, ih, pow_succ']

/-- A chain `x 0, x 1, ..., x n` whose step `k` is `p k`-close is `chainParam p n`-close
from end to end. -/
theorem close_chain (p : ℕ → Par) (x : ℕ → X) (n : ℕ)
    (h : ∀ k < n, close (p k) (x k) (x (k + 1))) :
    close (chainParam p n) (x 0) (x n) := by
  induction n with
  | zero => exact close_refl _
  | succ n ih =>
    exact close_trans (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

/-- A chain of `n` steps, each `p`-close, is `p ^ n`-close from end to end. -/
theorem close_pow_of_chain (p : Par) (x : ℕ → X) (n : ℕ)
    (h : ∀ k < n, close p (x k) (x (k + 1))) : close (p ^ n) (x 0) (x n) := by
  have := close_chain (fun _ => p) x n h
  rwa [chainParam_const] at this

end IndistSpace

/-- The map `F` is `p`-private for the adjacency relation `Adj`:
adjacent inputs go to `p`-close outputs. -/
def Private {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X] {D : Type*}
    (Adj : D → D → Prop) (p : Par) (F : D → X) : Prop :=
  ∀ ⦃a b : D⦄, Adj a b → IndistSpace.close p (F a) (F b)

namespace Private

variable {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X] {D : Type*}

/-- A guarantee for a larger adjacency relation gives the guarantee for a smaller one. -/
theorem mono_adj {Adj Adj' : D → D → Prop} {p : Par} {F : D → X}
    (h : Private Adj p F) (hsub : ∀ a b, Adj' a b → Adj a b) : Private Adj' p F :=
  fun a b hab => h (hsub a b hab)

/-- Pre-processing of the data: if `g` keeps adjacency, then `F ∘ g` is private. -/
theorem comp_pre {D' : Type*} {Adj : D → D → Prop} {Adj' : D' → D' → Prop} {p : Par} {F : D → X}
    (h : Private Adj p F) (g : D' → D) (hg : ∀ a b, Adj' a b → Adj (g a) (g b)) :
    Private Adj' p (F ∘ g) :=
  fun a b hab => h (hg a b hab)

end Private

/-! ### The concrete layer: probability measures -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Indist c P Q`: for each measurable event `S`, `Q S ≤ c (P S)`.
The curve `c` bounds the probabilities of `Q` by those of `P`. -/
def Indist (c : Curve) (P Q : Measure Ω) : Prop :=
  ∀ ⦃S : Set Ω⦄, MeasurableSet S → Q S ≤ c (P S)

/-- Both directions hold. -/
def SymIndist (c : Curve) (P Q : Measure Ω) : Prop := Indist c P Q ∧ Indist c Q P

namespace Indist

theorem refl (P : Measure Ω) : Indist 1 P P := fun _ _ => le_rfl

/-- A weaker curve also holds. -/
theorem mono {c d : Curve} {P Q : Measure Ω} (h : Indist c P Q) (hcd : c ≤ d) : Indist d P Q :=
  fun _ hS => (h hS).trans (hcd _)

/-- Chain rule for measures. -/
theorem trans {c d : Curve} {P Q R : Measure Ω} (h₁ : Indist c P Q) (h₂ : Indist d Q R) :
    Indist (d * c) P R :=
  fun _ hS => (h₂ hS).trans (d.mono (h₁ hS))

/-- Post-processing with a measurable function keeps the curve. -/
theorem map {Ω' : Type*} [MeasurableSpace Ω'] {c : Curve} {P Q : Measure Ω}
    (h : Indist c P Q) {f : Ω → Ω'} (hf : Measurable f) : Indist c (P.map f) (Q.map f) := by
  intro S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h (hf hS)

/-- For a measure `Q` with total mass at most 1, the shift curve of the normal CDF
gives the GDP curve. The cap of `Curve.gdp` adds no condition. -/
theorem gdp_of_shift {μ : ℝ} {P Q : Measure Ω} [IsZeroOrProbabilityMeasure Q]
    (h : Indist (Curve.shift Curve.stdNormalCDF μ) P Q) : Indist (Curve.gdp μ) P Q :=
  fun _ hS => le_min (h hS) (prob_le_one.trans (le_max_right _ _))

/-- The GDP curve implies the shift curve of the normal CDF. -/
theorem shift_of_gdp {μ : ℝ} {P Q : Measure Ω} (h : Indist (Curve.gdp μ) P Q) :
    Indist (Curve.shift Curve.stdNormalCDF μ) P Q :=
  h.mono (Curve.gdp_le_shift μ)

end Indist

namespace SymIndist

theorem refl (P : Measure Ω) : SymIndist 1 P P := ⟨Indist.refl P, Indist.refl P⟩

theorem symm {c : Curve} {P Q : Measure Ω} (h : SymIndist c P Q) : SymIndist c Q P :=
  ⟨h.2, h.1⟩

theorem mono {c d : Curve} {P Q : Measure Ω} (h : SymIndist c P Q) (hcd : c ≤ d) :
    SymIndist d P Q := ⟨h.1.mono hcd, h.2.mono hcd⟩

/-- Post-processing keeps a two-sided bound. -/
theorem map {Ω' : Type*} [MeasurableSpace Ω'] {c : Curve} {P Q : Measure Ω}
    (h : SymIndist c P Q) {f : Ω → Ω'} (hf : Measurable f) :
    SymIndist c (P.map f) (Q.map f) := ⟨h.1.map hf, h.2.map hf⟩

end SymIndist

instance instIndistSpaceMeasure : IndistSpace Curve (Measure Ω) where
  close := Indist
  close_refl := Indist.refl
  close_trans h₁ h₂ := Indist.trans h₁ h₂

@[simp] theorem close_measure_iff {c : Curve} {P Q : Measure Ω} :
    IndistSpace.close c P Q ↔ Indist c P Q := Iff.rfl

/-- A mechanism `M` (a map from data to output distributions) is `c`-DP for the
adjacency relation `Adj`. This is `Private` in the space of measures. -/
abbrev DP {D : Type*} (Adj : D → D → Prop) (c : Curve) (M : D → Measure Ω) : Prop :=
  Private Adj c M

theorem dp_iff {D : Type*} {Adj : D → D → Prop} {c : Curve} {M : D → Measure Ω} :
    DP Adj c M ↔ ∀ a b, Adj a b → Indist c (M a) (M b) :=
  ⟨fun h _ _ hab => h hab, fun h a b hab => h a b hab⟩

/-! #### One-sided and two-sided guarantees

`DP Adj c M` is a *one-sided* statement for each ordered pair: `Adj a b` gives
`M b S ≤ c (M a S)`. This form is necessary for chains of data sets.
For a symmetric adjacency relation (all adjacency relations of this library are
symmetric), `DP` gives the usual two-sided definition (`DP.symIndist`).
For an adjacency relation that is not symmetric, state the guarantee with
`DP (fun a b => Adj a b ∨ Adj b a) c M`. -/

namespace DP

variable {D : Type*} {Adj : D → D → Prop} {c : Curve} {M : D → Measure Ω}

/-- For a symmetric adjacency relation, `DP` gives both directions. This is the usual
definition of differential privacy. -/
theorem symIndist (h : DP Adj c M) (hsymm : ∀ a b, Adj a b → Adj b a) {a b : D}
    (hab : Adj a b) : SymIndist c (M a) (M b) := ⟨h hab, h (hsymm a b hab)⟩

/-- `DP` for the symmetric closure of `Adj` is the two-sided guarantee for `Adj`. -/
theorem symmClosure_iff :
    DP (fun a b => Adj a b ∨ Adj b a) c M ↔ ∀ a b, Adj a b → SymIndist c (M a) (M b) :=
  ⟨fun h _ _ hab => ⟨h (Or.inl hab), h (Or.inr hab)⟩,
    fun h a b hab => hab.elim (fun h1 => (h a b h1).1) (fun h2 => (h b a h2).2)⟩

/-- A weaker curve also holds. -/
theorem mono {d : Curve} (h : DP Adj c M) (hcd : c ≤ d) : DP Adj d M :=
  fun _ _ hab => Indist.mono (h hab) hcd

/-- Post-processing: a measurable function of the output keeps the guarantee. -/
theorem postprocess {Ω' : Type*} [MeasurableSpace Ω'] (h : DP Adj c M) {f : Ω → Ω'}
    (hf : Measurable f) : DP Adj c (fun a => (M a).map f) :=
  fun _ _ hab => Indist.map (h hab) hf

end DP

/-! ### `(ε, δ)` curves: explicit form, mixtures, integrals -/

theorem indist_approx_iff {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure Ω} :
    Indist (Curve.approx ε δ) P Q ↔
      ∀ S, MeasurableSet S → Q S ≤ ENNReal.ofReal (Real.exp ε) * P S + δ :=
  ⟨fun h _ hS => h hS, fun h S hS => h S hS⟩

theorem indist_pureDP_iff {ε : ℝ} {P Q : Measure Ω} :
    Indist (Curve.pureDP ε) P Q ↔
      ∀ S, MeasurableSet S → Q S ≤ ENNReal.ofReal (Real.exp ε) * P S := by
  simp [Curve.pureDP, indist_approx_iff]

/-- Pure DP is a domination of measures. -/
theorem indist_pureDP_iff_le {ε : ℝ} {P Q : Measure Ω} :
    Indist (Curve.pureDP ε) P Q ↔ Q ≤ ENNReal.ofReal (Real.exp ε) • P := by
  rw [indist_pureDP_iff, Measure.le_iff]
  simp

namespace Indist

/-- Scaling both measures by `a` scales `δ` by `a`. -/
theorem approx_smul {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure Ω} (h : Indist (Curve.approx ε δ) P Q)
    (a : ℝ≥0∞) : Indist (Curve.approx ε (a * δ)) (a • P) (a • Q) := by
  intro S hS
  have := h hS
  simp only [Curve.approx_apply, Measure.smul_apply, smul_eq_mul] at this ⊢
  calc a * Q S ≤ a * (ENNReal.ofReal (Real.exp ε) * P S + δ) := by gcongr
    _ = ENNReal.ofReal (Real.exp ε) * (a * P S) + a * δ := by ring

/-- Adding two pairs with the same `ε` adds the `δ` values. -/
theorem approx_add {ε : ℝ} {δ₁ δ₂ : ℝ≥0∞} {P₁ Q₁ P₂ Q₂ : Measure Ω}
    (h₁ : Indist (Curve.approx ε δ₁) P₁ Q₁) (h₂ : Indist (Curve.approx ε δ₂) P₂ Q₂) :
    Indist (Curve.approx ε (δ₁ + δ₂)) (P₁ + P₂) (Q₁ + Q₂) := by
  intro S hS
  have a := h₁ hS
  have b := h₂ hS
  simp only [Curve.approx_apply, Measure.add_apply] at a b ⊢
  calc Q₁ S + Q₂ S ≤ (ENNReal.ofReal (Real.exp ε) * P₁ S + δ₁)
        + (ENNReal.ofReal (Real.exp ε) * P₂ S + δ₂) := add_le_add a b
    _ = ENNReal.ofReal (Real.exp ε) * (P₁ S + P₂ S) + (δ₁ + δ₂) := by ring

/-- Joint convexity for `(ε, δ)` curves. Two mixtures with the same weights `w k` and
with components that are `(ε, δ k)`-close are `(ε, Σ w k * δ k)`-close. -/
theorem approx_sum {κ : Type*} {ε : ℝ} (s : Finset κ) (w : κ → ℝ≥0∞) (δ : κ → ℝ≥0∞)
    (P Q : κ → Measure Ω) (h : ∀ k ∈ s, Indist (Curve.approx ε (δ k)) (P k) (Q k)) :
    Indist (Curve.approx ε (∑ k ∈ s, w k * δ k)) (∑ k ∈ s, w k • P k) (∑ k ∈ s, w k • Q k) := by
  intro S hS
  simp only [Curve.approx_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  calc ∑ k ∈ s, w k * Q k S ≤ ∑ k ∈ s, w k * (ENNReal.ofReal (Real.exp ε) * P k S + δ k) :=
        Finset.sum_le_sum fun k hk => by gcongr; exact h k hk hS
    _ = _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring

/-- The integral form of an `(ε, δ)` bound. For a measurable function `g` with values
in `[0, 1]`, the `Q`-integral is at most `e^ε` times the `P`-integral, plus `δ`.
This is the layer-cake argument. -/
theorem approx_lintegral_le {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) P Q) {g : Ω → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ ω, g ω ≤ 1) :
    ∫⁻ ω, g ω ∂Q ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ ω, g ω ∂P + δ := by
  set f : Ω → ℝ := fun ω => (g ω).toReal with hf
  have hgf : ∀ ω, g ω = ENNReal.ofReal (f ω) := fun ω =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 ω))).symm
  have f_nn : ∀ μ : Measure Ω, 0 ≤ᵐ[μ] f := fun μ => Filter.Eventually.of_forall fun ω =>
    ENNReal.toReal_nonneg
  have f_meas : Measurable f := hg.ennreal_toReal
  have f_le : ∀ ω, f ω ≤ 1 := fun ω => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hg1 ω)
  simp_rw [hgf]
  rw [lintegral_eq_lintegral_meas_lt Q (f_nn Q) f_meas.aemeasurable,
    lintegral_eq_lintegral_meas_lt P (f_nn P) f_meas.aemeasurable]
  have hset : ∀ t : ℝ, MeasurableSet {a : Ω | t < f a} := fun t =>
    measurableSet_lt measurable_const f_meas
  have key : ∀ t : ℝ, Q {a | t < f a} ≤
      ENNReal.ofReal (Real.exp ε) * P {a | t < f a}
        + (Set.Iic (1 : ℝ)).indicator (fun _ => δ) t := by
    intro t
    by_cases ht : t ≤ 1
    · rw [Set.indicator_of_mem (show t ∈ Set.Iic (1 : ℝ) from ht)]
      exact h (hset t)
    · have : {a : Ω | t < f a} = ∅ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (f_le a).trans (le_of_not_ge ht)
      simp [this]
  calc ∫⁻ t in Set.Ioi 0, Q {a | t < f a}
      ≤ ∫⁻ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp ε) * P {a | t < f a}
          + (Set.Iic (1 : ℝ)).indicator (fun _ => δ) t) := lintegral_mono key
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, P {a | t < f a})
          + ∫⁻ t in Set.Ioi 0, (Set.Iic (1 : ℝ)).indicator (fun _ => δ) t := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iic),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        refine add_le_add le_rfl (le_of_eq ?_)
        rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
        have : Set.Iic (1 : ℝ) ∩ Set.Ioi 0 = Set.Ioc 0 1 := by
          ext x; simp [and_comm]
        rw [this, Real.volume_Ioc]
        simp

/-- Randomized post-processing (a Markov kernel) keeps an `(ε, δ)` curve. -/
theorem approx_bind {Ω' : Type*} [MeasurableSpace Ω'] {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure Ω}
    (h : Indist (Curve.approx ε δ) P Q) (κ : ProbabilityTheory.Kernel Ω Ω')
    [ProbabilityTheory.IsMarkovKernel κ] :
    Indist (Curve.approx ε δ) (P.bind κ) (Q.bind κ) := by
  intro S hS
  rw [Curve.approx_apply, Measure.bind_apply hS κ.aemeasurable,
    Measure.bind_apply hS κ.aemeasurable]
  have hm : Measurable fun ω => κ ω S := κ.measurable_coe hS
  exact Indist.approx_lintegral_le h hm (fun ω => prob_le_one)

end Indist

end Measure

end DPLean
