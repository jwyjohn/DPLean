import DPLean.Core.Discrete
import DPLean.Core.Grouping

/-!
# Post-training DP: what a guarantee covers (label-only and full-record)

Source: the survey `dp-posttraining-survey` (axis "coverage", gaps A5 and B4).

In post-training (RLHF, DPO, reward models) a record is a pair (input, label). The
label is a preference or a score. Some mechanisms protect only the label
(*label-only* DP). Others protect the full record.

This file gives the formal relation between the two, for each grouping (record,
patient, annotator, hospital):

* `label_of_full`: a full-record guarantee gives the label-only guarantee.
* `full_of_label_input`: a label-only guarantee and an input-only guarantee give a
  full-record guarantee. The parameters compose (a chain of two steps).
* `label_dp_not_full`: a label-only guarantee alone gives no full-record guarantee.
* `rrLabels_exact`: randomized response on each label has the group-level parameter
  `k ε` exactly, where `k` is the largest group size. So the cover-number bound of the
  transfer theorem is tight for pure DP.
-/

open MeasureTheory
open scoped ENNReal

namespace DPLean

/-! ### Composition of record relations -/

namespace Grouping

variable {ι : Type*} {U : Type*} {α : ι → Type*}

/-- **Composition of record relations.** Let each `r`-change of a record be an
`r₁`-change followed by an `r₂`-change. If `F` is `p₁`-private for `r₁` and
`p₂`-private for `r₂` (for the same grouping), then `F` is `p₂ * p₁`-private for `r`. -/
theorem private_comp_rel {Par : Type*} {X : Type*} [Monoid Par] [IndistSpace Par X]
    (G : Grouping ι U) {r r₁ r₂ : RecRel α} (hr₁ : r₁.IsRefl) (hr₂ : r₂.IsRefl)
    (hfac : ∀ i a b, r i a b → ∃ m, r₁ i a m ∧ r₂ i m b) {p₁ p₂ : Par}
    {F : (∀ i, α i) → X} (h₁ : Private (G.Adj r₁) p₁ F) (h₂ : Private (G.Adj r₂) p₂ F) :
    Private (G.Adj r) (p₂ * p₁) F := by
  classical
  intro D D' hadj
  obtain ⟨u, hall, hout⟩ := hadj
  choose m hm₁ hm₂ using fun i => hfac i _ _ (hall i)
  -- the middle data set: the `r₁`-step inside the group `u`, `D` outside
  let D'' : ∀ i, α i := fun i => if G.mem i u then m i else D i
  have a1 : G.Adj r₁ D D'' := by
    refine ⟨u, fun i => ?_, fun i hi => by simp [D'', hi]⟩
    by_cases hi : G.mem i u
    · simp only [D'', hi, ↓reduceIte]; exact hm₁ i
    · simp only [D'', hi, ↓reduceIte]; exact hr₁ i _
  have a2 : G.Adj r₂ D'' D' := by
    refine ⟨u, fun i => ?_, fun i hi => by simp [D'', hi, hout i hi]⟩
    by_cases hi : G.mem i u
    · simp only [D'', hi, ↓reduceIte]; exact hm₂ i
    · simp only [D'', hi, ↓reduceIte]; rw [hout i hi]; exact hr₂ i _
  exact IndistSpace.close_trans (h₁ a1) (h₂ a2)

end Grouping

/-! ### Label-only and input-only record relations -/

namespace RecRel

variable {ι : Type*} {X Y : ι → Type*}

/-- Label-only change: the input stays, the label can change. -/
def labelOnly : RecRel (fun i => X i × Y i) := fun _ a b => a.1 = b.1

/-- Input-only change: the label stays, the input can change. -/
def inputOnly : RecRel (fun i => X i × Y i) := fun _ a b => a.2 = b.2

theorem labelOnly_isRefl : (labelOnly : RecRel (fun i => X i × Y i)).IsRefl := fun _ _ => rfl

theorem inputOnly_isRefl : (inputOnly : RecRel (fun i => X i × Y i)).IsRefl := fun _ _ => rfl

end RecRel

namespace PostTraining

section Coverage

variable {ι : Type*} {U : Type*} {X Y : ι → Type*}

/-- A full-record guarantee gives the label-only guarantee, with the same parameter. -/
theorem label_of_full {Par : Type*} {Z : Type*} [Monoid Par] [IndistSpace Par Z]
    (G : Grouping ι U) {p : Par} {F : (∀ i, X i × Y i) → Z}
    (h : Private (G.Adj RecRel.replace) p F) : Private (G.Adj RecRel.labelOnly) p F := by
  exact h.mono_adj fun _ _ hab => Grouping.Adj.mono_rel (fun _ _ _ _ => trivial) hab

/-- A full-record guarantee gives the input-only guarantee, with the same parameter. -/
theorem input_of_full {Par : Type*} {Z : Type*} [Monoid Par] [IndistSpace Par Z]
    (G : Grouping ι U) {p : Par} {F : (∀ i, X i × Y i) → Z}
    (h : Private (G.Adj RecRel.replace) p F) : Private (G.Adj RecRel.inputOnly) p F := by
  exact h.mono_adj fun _ _ hab => Grouping.Adj.mono_rel (fun _ _ _ _ => trivial) hab

/-- **Coverage chain rule.** A label-only guarantee `p_L` and an input-only guarantee
`p_X` give the full-record guarantee `p_X * p_L`, for the same grouping. -/
theorem full_of_label_input {Par : Type*} {Z : Type*} [Monoid Par] [IndistSpace Par Z]
    (G : Grouping ι U) {pL pX : Par} {F : (∀ i, X i × Y i) → Z}
    (hL : Private (G.Adj RecRel.labelOnly) pL F) (hX : Private (G.Adj RecRel.inputOnly) pX F) :
    Private (G.Adj RecRel.replace) (pX * pL) F := by
  exact Grouping.private_comp_rel G RecRel.labelOnly_isRefl RecRel.inputOnly_isRefl
    (fun _ a b _ => ⟨(a.1, b.2), rfl, rfl⟩) hL hX

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Coverage chain rule, Gaussian DP.** `μ_full = μ_X + μ_L`. -/
theorem full_of_label_input_gdp (G : Grouping ι U) {μL μX : ℝ}
    {M : (∀ i, X i × Y i) → Measure Ω}
    (hL : DP (G.Adj RecRel.labelOnly) (Curve.gdp μL) M)
    (hX : DP (G.Adj RecRel.inputOnly) (Curve.gdp μX) M) :
    DP (G.Adj RecRel.replace) (Curve.gdp (μX + μL)) M := by
  intro a b hab
  exact Indist.mono (full_of_label_input G hL hX hab) (Curve.gdp_mul_le μX μL)

/-- **Coverage chain rule, pure DP.** `ε_full = ε_X + ε_L`. -/
theorem full_of_label_input_pure (G : Grouping ι U) {εL εX : ℝ}
    {M : (∀ i, X i × Y i) → Measure Ω}
    (hL : DP (G.Adj RecRel.labelOnly) (Curve.pureDP εL) M)
    (hX : DP (G.Adj RecRel.inputOnly) (Curve.pureDP εX) M) :
    DP (G.Adj RecRel.replace) (Curve.pureDP (εX + εL)) M := by
  have h := full_of_label_input G hL hX
  rwa [Curve.pureDP_mul_pureDP] at h

/-- **Coverage chain rule, `(ε, δ)`-DP.** A pure label-only guarantee `ε_L` and an
input-only guarantee `(ε_X, δ_X)` give the full-record guarantee `(ε_X + ε_L, δ_X)`.
The `δ` does not grow, because the label step is the first step of the chain. -/
theorem full_of_label_input_approx (G : Grouping ι U) {εL εX : ℝ} {δX : ℝ≥0∞}
    {M : (∀ i, X i × Y i) → Measure Ω}
    (hL : DP (G.Adj RecRel.labelOnly) (Curve.pureDP εL) M)
    (hX : DP (G.Adj RecRel.inputOnly) (Curve.approx εX δX) M) :
    DP (G.Adj RecRel.replace) (Curve.approx (εX + εL) δX) M := by
  have h := full_of_label_input G hL hX
  rw [Curve.pureDP, Curve.approx_mul_approx, mul_zero, zero_add] at h
  exact h

/-- **A label-only guarantee gives no full-record guarantee.** The mechanism that
publishes the input bit of one record is perfectly label-only private (curve `1`).
It is not `(ε, δ)`-DP for the full record, for each `ε` and each `δ < 1`. -/
theorem label_dp_not_full {Y : ι → Type*} [∀ i, Nonempty (Y i)] (G : Grouping ι U) (i₀ : ι)
    (u₀ : U) (hmem : G.mem i₀ u₀) :
    DP (G.Adj RecRel.labelOnly) 1
        (fun D : ∀ i, Bool × Y i => Measure.dirac (D i₀).1) ∧
      ∀ (ε : ℝ) (δ : ℝ≥0∞), δ < 1 →
        ¬ DP (G.Adj RecRel.replace) (Curve.approx ε δ)
          (fun D : ∀ i, Bool × Y i => Measure.dirac (D i₀).1) := by
  classical
  refine ⟨?_, ?_⟩
  · intro D D' hab
    obtain ⟨_, hall, -⟩ := hab
    have h0 : (D i₀).1 = (D' i₀).1 := hall i₀
    show Indist 1 (Measure.dirac (D i₀).1) (Measure.dirac (D' i₀).1)
    rw [h0]
    exact Indist.refl _
  · intro ε δ hδ h
    let y : ∀ i, Y i := fun _ => Classical.arbitrary _
    let D : ∀ i, Bool × Y i := fun i => (false, y i)
    let D' : ∀ i, Bool × Y i := Function.update D i₀ (true, y i₀)
    have hadj : G.Adj RecRel.replace D D' := by
      refine ⟨u₀, fun _ => trivial, fun i hi => ?_⟩
      have hne : i ≠ i₀ := fun h => hi (h ▸ hmem)
      simp [D', Function.update_of_ne hne]
    have h1 := (indist_approx_iff.1 (h hadj)) {true} (measurableSet_singleton _)
    simp [D', D] at h1
    exact absurd (lt_of_lt_of_le hδ h1) (lt_irrefl _)

end Coverage

/-! ### Randomized response on labels: the group-level cost is exactly `k ε` -/

section LabelRR

variable {ι : Type*} [Fintype ι] {U : Type*}

/-- Randomized response on each binary label, independently. -/
noncomputable def rrLabels (ε : ℝ) (y : ι → Bool) : Measure (ι → Bool) :=
  Measure.pi fun i => rr ε (y i)

instance rrLabels_isProbabilityMeasure (ε : ℝ) (y : ι → Bool) :
    IsProbabilityMeasure (rrLabels ε y) := by
  unfold rrLabels; infer_instance

/-- The number of records of group `u`. -/
noncomputable def groupSize (G : Grouping ι U) (u : U) : ℕ :=
  open Classical in (Finset.univ.filter fun i => G.mem i u).card

/-- The probability of one outcome vector under label randomized response. -/
theorem rrLabels_singleton (ε : ℝ) (y a : ι → Bool) :
    rrLabels ε y {a} = ∏ i, rr ε (y i) {a i} := by
  simp [rrLabels]

/-- The factor `e^ε` at each differing position, `1` elsewhere. -/
private noncomputable def rrFac (ε : ℝ) (y y' : ι → Bool) (i : ι) : ℝ≥0∞ :=
  if y i ≠ y' i then ENNReal.ofReal (Real.exp ε) else 1

private theorem prod_rrFac (ε : ℝ) (y y' : ι → Bool) :
    ∏ i, rrFac ε y y' i =
      ENNReal.ofReal (Real.exp ((Finset.univ.filter fun i => y i ≠ y' i).card * ε)) := by
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos ε).le]
  simp only [rrFac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem rrLabels_indist_hamming {ε : ℝ} (hε : 0 ≤ ε) (y y' : ι → Bool) :
    Indist (Curve.pureDP ((Finset.univ.filter fun i => y i ≠ y' i).card * ε))
      (rrLabels ε y) (rrLabels ε y') := by
  apply indist_pureDP_of_singleton
  intro a
  rw [rrLabels_singleton, rrLabels_singleton, ← prod_rrFac, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  simp only [rrFac]
  split_ifs with h
  · exact (rr_indist hε _ _).pureDP_singleton (a i)
  · rw [not_not] at h; simp [h]

private theorem rrLabels_tight_hamming {ε ε' : ℝ} (y y' : ι → Bool)
    (h : Indist (Curve.pureDP ε') (rrLabels ε y) (rrLabels ε y')) :
    (Finset.univ.filter fun i => y i ≠ y' i).card * ε ≤ ε' := by
  have hb := h.pureDP_singleton y'
  rw [rrLabels_singleton, rrLabels_singleton] at hb
  have key : ∀ i, rr ε (y' i) {y' i} = rrFac ε y y' i * rr ε (y i) {y' i} := by
    intro i
    simp only [rrFac, rr_singleton]
    by_cases hi : y i = y' i
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte, Ne.symm hi]
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le, mul_one_div]
  simp only [key] at hb
  rw [Finset.prod_mul_distrib, prod_rrFac] at hb
  have hR0 : ∏ i, rr ε (y i) {y' i} ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [rr_singleton]
    split_ifs <;> simp <;> positivity
  have hRt : ∏ i, rr ε (y i) {y' i} ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
  have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
  rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this

/-- Two label vectors that differ only inside the set `S` give `(|S| ε)`-close outputs. -/
theorem rrLabels_indist {ε : ℝ} (hε : 0 ≤ ε) (y y' : ι → Bool) (S : Finset ι)
    (h : ∀ i, i ∉ S → y i = y' i) :
    Indist (Curve.pureDP (S.card * ε)) (rrLabels ε y) (rrLabels ε y') := by
  have hH := rrLabels_indist_hamming hε y y'
  refine hH.mono (Curve.approx_mono ?_ le_rfl)
  gcongr
  intro i hi
  by_contra hS
  exact (Finset.mem_filter.1 hi).2 (h i hS)

/-- If two label vectors differ at each position of `S`, no parameter below `|S| ε`
holds. -/
theorem rrLabels_tight {ε ε' : ℝ} (hε : 0 ≤ ε) (y y' : ι → Bool) (S : Finset ι)
    (h : ∀ i ∈ S, y i ≠ y' i)
    (hind : Indist (Curve.pureDP ε') (rrLabels ε y) (rrLabels ε y')) : S.card * ε ≤ ε' := by
  have hH := rrLabels_tight_hamming y y' hind
  refine le_trans ?_ hH
  gcongr
  intro i hi
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩

/-- **Label randomized response at group level.** If each group has at most `k`
records, the mechanism is `(k ε)`-pure DP for the grouping. -/
theorem rrLabels_dp_group (G : Grouping ι U) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : ∀ u, groupSize G u ≤ k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.pureDP (k * ε))
      (rrLabels ε) := by
  classical
  intro D D' hadj
  obtain ⟨u, -, hout⟩ := hadj
  let S : Finset ι := Finset.univ.filter fun i => G.mem i u
  have hS : S.card ≤ k := by
    convert hk u using 2
    unfold groupSize
    congr 1
  refine (rrLabels_indist hε D D' S fun i hi => hout i ?_).mono (Curve.approx_mono ?_ le_rfl)
  · simpa [S] using hi
  · gcongr

/-- **The group-level cost cannot be smaller.** Each pure-DP parameter of label
randomized response for the grouping is at least `(size of each group) * ε`. -/
theorem rrLabels_group_tight (G : Grouping ι U) {ε ε' : ℝ} (hε : 0 ≤ ε) (u : U)
    (h : DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.pureDP ε')
      (rrLabels ε)) : groupSize G u * ε ≤ ε' := by
  classical
  let y : ι → Bool := fun _ => false
  let y' : ι → Bool := fun i => decide (G.mem i u)
  have hadj : G.Adj (RecRel.replace (α := fun _ : ι => Bool)) y y' :=
    ⟨u, fun _ => trivial, fun i hi => by simp [y, y', hi]⟩
  have := rrLabels_tight hε y y' (Finset.univ.filter fun i => G.mem i u)
    (fun i hi => by simp at hi; simp [y, y', hi]) (h hadj)
  convert this using 3
  unfold groupSize
  congr 1

/-- **Exact group-level parameter.** Let `k` be the largest group size. Label
randomized response with parameter `ε` is `ε'`-pure DP for the grouping if and only if
`k ε ≤ ε'`. For patients: per-label randomized response gives patient-level label DP
with exactly `k ε`, where `k` is the largest number of records of one patient. -/
theorem rrLabels_exact (G : Grouping ι U) {ε ε' : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : ∀ u, groupSize G u ≤ k) (u₀ : U) (hu₀ : groupSize G u₀ = k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.pureDP ε') (rrLabels ε) ↔
      k * ε ≤ ε' := by
  constructor
  · intro h
    have := rrLabels_group_tight G hε u₀ h
    rwa [hu₀] at this
  · intro h
    exact (rrLabels_dp_group G hε hk).mono (Curve.approx_mono h le_rfl)

/-- **Several groupings at the same time.** Let `k j` be the largest group size of
grouping `j`, and let some group of grouping `j` have this size (hypothesis `hat`). Label randomized response with parameter `ε` has the pure-DP parameters
`ε' j` for all groupings together if and only if `k j * ε ≤ ε' j` for each `j`. For
example: if the largest patient has `k₁` labels and the largest annotator has `k₂`
labels, the two units get exactly `k₁ ε` and `k₂ ε` from the same mechanism. -/
theorem rrLabels_multi_exact {J : Type*} (𝒢 : MultiGrouping ι J) {ε : ℝ} (hε : 0 ≤ ε)
    (k : J → ℕ) (hk : ∀ j u, groupSize (𝒢.grouping j) u ≤ k j)
    (hat : ∀ j, ∃ u, groupSize (𝒢.grouping j) u = k j) (ε' : J → ℝ) :
    (∀ j, DP ((𝒢.grouping j).Adj (RecRel.replace (α := fun _ : ι => Bool)))
        (Curve.pureDP (ε' j)) (rrLabels ε)) ↔ ∀ j, k j * ε ≤ ε' j := by
  constructor
  · intro h j
    obtain ⟨u, hu⟩ := hat j
    exact (rrLabels_exact (𝒢.grouping j) hε (hk j) u hu).1 (h j)
  · intro h j
    obtain ⟨u, hu⟩ := hat j
    exact (rrLabels_exact (𝒢.grouping j) hε (hk j) u hu).2 (h j)

/-- **Two units, two exact costs, one mechanism.** Two labels. The annotator has the
label `0` only. The patient has both labels. For label randomized response with
parameter `ε`: the annotator-level parameter is exactly `ε` and the patient-level
parameter is exactly `2 ε`. So the two units have strictly different best guarantees
when `ε > 0`. -/
theorem two_units_exact {ε : ℝ} (hε : 0 ≤ ε) (ε' : ℝ) :
    (DP ((Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool))) (Curve.pureDP ε') (rrLabels ε) ↔
        ε ≤ ε') ∧
      (DP ((Grouping.ofFun fun _ : Fin 2 => ()).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool))) (Curve.pureDP ε') (rrLabels ε) ↔
        2 * ε ≤ ε') := by
  classical
  have h1 : ∀ u, groupSize (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}) u = 1 := by
    intro u
    unfold groupSize
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Iff.rfl
  have h2 : ∀ u, groupSize (Grouping.ofFun fun _ : Fin 2 => ()) u = 2 := by
    intro u
    unfold groupSize
    simp [Grouping.ofFun]
  constructor
  · have := rrLabels_exact (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}) hε (ε' := ε')
      (k := 1) (fun u => (h1 u).le) () (h1 ())
    simpa using this
  · have := rrLabels_exact (Grouping.ofFun fun _ : Fin 2 => ()) hε (ε' := ε')
      (k := 2) (fun u => (h2 u).le) () (h2 ())
    simpa using this

/-- **The transfer theorem is tight for pure DP.** For each `k` and `ε ≥ 0` there is a
mechanism on `k` records that is `ε`-pure DP at record level, and each group-level
pure-DP parameter for the group of all `k` records is at least `k ε`.

The witness is label randomized response. Its outputs are probability measures
(`rrLabels_isProbabilityMeasure`). -/
theorem transfer_pure_tight (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin k → Bool) → Measure (Fin k → Bool),
      DP ((Grouping.record (Fin k)).Adj (RecRel.replace (α := fun _ : Fin k => Bool)))
          (Curve.pureDP ε) M ∧
        ∀ ε' : ℝ,
          DP ((Grouping.ofFun fun _ : Fin k => ()).Adj
            (RecRel.replace (α := fun _ : Fin k => Bool))) (Curve.pureDP ε') M → k * ε ≤ ε' := by
  refine ⟨rrLabels ε, ?_, fun ε' h => ?_⟩
  · have := rrLabels_dp_group (Grouping.record (Fin k)) hε (k := 1) fun u => by
      unfold groupSize
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, Grouping.record_mem] at ha hb
      rw [ha.2, hb.2]
    simpa using this
  · have := rrLabels_group_tight (Grouping.ofFun fun _ : Fin k => ()) hε () h
    have hk : groupSize (Grouping.ofFun fun _ : Fin k => ()) () = k := by
      unfold groupSize
      simp
    rwa [hk] at this

end LabelRR

end PostTraining

end DPLean
