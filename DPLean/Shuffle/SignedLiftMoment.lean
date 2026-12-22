import DPLean.Shuffle.SignedLift

/-!
# The second moment of the score of the signed lift

The terms of the score are orthogonal, except for the pairs `(i, j)` and `(j, i)`. So the mean square of the
correction is of order `m⁻²`, and the mean square of the score is
`(∑ v i) / m² * (1 + O(1 / m))` with `v i = ∫ (g i)² ρ i dQ`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- The constant of the relative error of order `1 / m`. -/
noncomputable def liftError (e : ℝ) : ℝ := 4 * e * (e - 1) ^ 2 / (e + 1)

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ g : Fin (m + 1) → Z → ℝ} {q : Z → ℝ}
  {e γ C : ℝ} {i₀ : Fin (m + 1)}

/-! ### One-slot laws and densities -/

omit [IsProbabilityMeasure Q] in
private lemma integral_densLaw {f : Z → ℝ} (hf : IsRatioDensity Q f e γ) (hγ : 0 < γ) (h : Z → ℝ) :
    ∫ z, h z ∂(densLaw Q f) = ∫ z, h z * f z ∂Q := by
  rw [densLaw, integral_withDensity_eq_integral_toReal_smul hf.meas.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hγ.le.trans (hf.lower z)), smul_eq_mul, mul_comm]

private lemma IsRatioDensity.integrable {f : Z → ℝ} (hf : IsRatioDensity Q f e γ) (hγ : 0 < γ) :
    Integrable f Q :=
  Integrable.of_bound hf.meas.aestronglyMeasurable (e * γ) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (hγ.le.trans (hf.lower z))]; exact hf.upper z)

private lemma isProbabilityMeasure_densLaw {f : Z → ℝ} (hf : IsRatioDensity Q f e γ) (hγ : 0 < γ) :
    IsProbabilityMeasure (densLaw Q f) := by
  refine ⟨?_⟩
  rw [densLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable hγ)
      (ae_of_all _ fun z => hγ.le.trans (hf.lower z)), hf.mean, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_slotLaws (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (k : Fin (m + 1)) :
    IsProbabilityMeasure (slotLaws Q ρ i₀ q k) := by
  rcases eq_or_ne k i₀ with rfl | hk
  · rw [slotLaws, Function.update_self]; exact isProbabilityMeasure_densLaw hq hγ
  · rw [slotLaws, Function.update_of_ne hk]; exact isProbabilityMeasure_densLaw (hρ k) hγ

/-! ### Products of bounded one-slot functions -/

/-- A bounded measurable function. -/
private def IsBdd (f : Z → ℝ) : Prop := Measurable f ∧ ∃ D, ∀ z, |f z| ≤ D

private lemma IsBdd.mul {f h : Z → ℝ} (hf : IsBdd f) (hh : IsBdd h) :
    IsBdd fun z => f z * h z := by
  obtain ⟨hf, D, hD⟩ := hf
  obtain ⟨hh, E, hE⟩ := hh
  refine ⟨hf.mul hh, D * E, fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hD z) (hE z) (abs_nonneg _) ((abs_nonneg _).trans (hD z))

private lemma isBdd_one : IsBdd fun _ : Z => (1 : ℝ) := ⟨measurable_const, 1, by simp⟩

private lemma IsBdd.integrable {f : Z → ℝ} (hf : IsBdd f) (M : Measure Z) [IsFiniteMeasure M] :
    Integrable f M :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose (ae_of_all _ hf.2.choose_spec)

omit [IsProbabilityMeasure Q] in
private lemma isBdd_div {f h : Z → ℝ} {D : ℝ} (hγ : 0 < γ) (hf : Measurable f)
    (hfD : ∀ z, |f z| ≤ D) (hh : IsRatioDensity Q h e γ) : IsBdd fun z => f z / h z := by
  refine ⟨hf.div hh.meas, D / γ, fun z => ?_⟩
  have h0 := hh.lower z
  rw [abs_div, abs_of_pos (hγ.trans_le h0)]
  exact div_le_div₀ ((abs_nonneg _).trans (hfD z)) (hfD z) hγ h0

/-- The product over the slots of the functions of a family. -/
private def slotProd (F : Fin (m + 1) → Z → ℝ) (z : Fin (m + 1) → Z) : ℝ := ∏ k, F k (z k)

private lemma integrable_slotProd_mul (K : Fin (m + 1) → Measure Z)
    [∀ k, IsProbabilityMeasure (K k)] {F H : Fin (m + 1) → Z → ℝ} (hF : ∀ k, IsBdd (F k))
    (hH : ∀ k, IsBdd (H k)) :
    Integrable (fun z => slotProd F z * slotProd H z) (Measure.pi K) := by
  simp only [slotProd, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (f := fun k z => F k z * H k z)
    fun k => ((hF k).mul (hH k)).integrable _

private lemma integral_slotProd_mul (K : Fin (m + 1) → Measure Z)
    [∀ k, IsProbabilityMeasure (K k)] (F H : Fin (m + 1) → Z → ℝ) :
    ∫ z, slotProd F z * slotProd H z ∂(Measure.pi K) = ∏ k, ∫ z, F k z * H k z ∂(K k) := by
  simp only [slotProd, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun k z => F k z * H k z)

/-- One slot with a centred factor and a constant factor makes the integral zero. -/
private lemma integral_slotProd_mul_eq_zero (K : Fin (m + 1) → Measure Z)
    [∀ k, IsProbabilityMeasure (K k)] {F H : Fin (m + 1) → Z → ℝ} (k : Fin (m + 1))
    (hF : ∫ z, F k z ∂(K k) = 0) (hH : H k = fun _ => 1) :
    ∫ z, slotProd F z * slotProd H z ∂(Measure.pi K) = 0 := by
  rw [integral_slotProd_mul]
  refine Finset.prod_eq_zero (mem_univ k) ?_
  simpa [hH] using hF

/-- The integral of the product of two finite sums. -/
private lemma integral_sum_mul_sum {Ω ι κ : Type*} [MeasurableSpace Ω] {M : Measure Ω}
    (s : Finset ι) (t : Finset κ) (f : ι → Ω → ℝ) (h : κ → Ω → ℝ)
    (hfh : ∀ i ∈ s, ∀ j ∈ t, Integrable (fun ω => f i ω * h j ω) M) :
    Integrable (fun ω => (∑ i ∈ s, f i ω) * ∑ j ∈ t, h j ω) M ∧
      ∫ ω, (∑ i ∈ s, f i ω) * ∑ j ∈ t, h j ω ∂M = ∑ i ∈ s, ∑ j ∈ t, ∫ ω, f i ω * h j ω ∂M := by
  simp only [Finset.sum_mul_sum]
  refine ⟨integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hfh i hi j hj, ?_⟩
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hfh i hi j hj]
  exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun j hj => hfh i hi j hj

/-! ### The families of the main term and of the correction terms -/

/-- The family of `g i (z i)`. -/
private def mainFam (g : Fin (m + 1) → Z → ℝ) (i k : Fin (m + 1)) : Z → ℝ :=
  if k = i then g i else fun _ => 1

/-- The family of `liftTerm ρ g q i₀ i j`. -/
private noncomputable def termFam (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ)
    (i₀ i j k : Fin (m + 1)) : Z → ℝ :=
  if k = i then g i
  else if k = j then
    (if j = i₀ then fun z => (ρ i z - q z) / q z else fun z => (ρ i z - q z) / ρ j z)
  else if k = i₀ then fun z => ρ j z / q z
  else fun _ => 1

omit [MeasurableSpace Z] in
private lemma slotProd_mainFam (i : Fin (m + 1)) (z : Fin (m + 1) → Z) :
    slotProd (mainFam g i) z = g i (z i) := by
  rw [slotProd, Finset.prod_eq_single i]
  · simp [mainFam]
  · intro k _ hk; simp [mainFam, hk]
  · simp

omit [MeasurableSpace Z] in
private lemma slotProd_termFam {i j : Fin (m + 1)} (hi : i ≠ i₀) (hij : j ≠ i)
    (z : Fin (m + 1) → Z) : slotProd (termFam ρ g q i₀ i j) z = liftTerm ρ g q i₀ i j z := by
  rw [slotProd]
  rcases eq_or_ne j i₀ with rfl | hj
  · rw [← Finset.prod_subset (Finset.subset_univ {i, j}), Finset.prod_pair hi]
    · simp [termFam, liftTerm, hij]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [termFam, hk.1, hk.2]
  · rw [← Finset.prod_subset (Finset.subset_univ {i, j, i₀}),
      Finset.prod_insert (by simp [hij.symm, hi]), Finset.prod_pair hj]
    · simp [termFam, liftTerm, hij, hj, hi.symm, hj.symm, mul_assoc]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [termFam, hk.1, hk.2.1, hk.2.2]

private lemma isBdd_mainFam (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (i k : Fin (m + 1)) : IsBdd (mainFam g i k) := by
  unfold mainFam
  split_ifs
  · exact ⟨hg i, C, hgC i⟩
  · exact isBdd_one

omit [IsProbabilityMeasure Q] in
private lemma abs_sub_le (hγ : 0 < γ) {f h : Z → ℝ} (hf : IsRatioDensity Q f e γ)
    (hh : IsRatioDensity Q h e γ) (z : Z) : |f z - h z| ≤ e * γ := by
  have h1 := hf.lower z
  have h2 := hf.upper z
  have h3 := hh.lower z
  have h4 := hh.upper z
  rw [abs_le]; constructor <;> linarith

omit [IsProbabilityMeasure Q] in
private lemma isBdd_termFam (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (i j k : Fin (m + 1)) : IsBdd (termFam ρ g q i₀ i j k) := by
  unfold termFam
  split_ifs
  · exact ⟨hg i, C, hgC i⟩
  · exact isBdd_div hγ ((hρ i).meas.sub hq.meas) (abs_sub_le hγ (hρ i) hq) hq
  · exact isBdd_div hγ ((hρ i).meas.sub hq.meas) (abs_sub_le hγ (hρ i) hq) (hρ j)
  · refine isBdd_div hγ (hρ j).meas (D := e * γ) (fun z => ?_) hq
    rw [abs_of_pos (hγ.trans_le ((hρ j).lower z))]; exact (hρ j).upper z
  · exact isBdd_one

/-- A quotient by the density of the slot. -/
private lemma integral_sub_div_densLaw (hγ : 0 < γ) {f h r : Z → ℝ} (hf : IsRatioDensity Q f e γ)
    (hh : IsRatioDensity Q h e γ) (hr : IsRatioDensity Q r e γ) :
    ∫ z, (f z - h z) / r z ∂(densLaw Q r) = 0 := by
  rw [integral_densLaw hr hγ]
  have h1 : ∀ z, (f z - h z) / r z * r z = f z - h z := fun z =>
    div_mul_cancel₀ _ (hγ.trans_le (hr.lower z)).ne'
  simp only [h1]
  rw [integral_sub (hf.integrable hγ) (hh.integrable hγ), hf.mean, hh.mean, sub_self]

omit [IsProbabilityMeasure Q] in
private lemma integral_g_slotLaws (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) {i : Fin (m + 1)} (hi : i ≠ i₀) :
    ∫ z, g i z ∂(slotLaws Q ρ i₀ q i) = 0 := by
  rw [slotLaws, Function.update_of_ne hi, integral_densLaw (hρ i) hγ, hg0 i hi]

/-- The factors in the slots `i` and `j` are centred. -/
private lemma integral_termFam_eq_zero (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hq : IsRatioDensity Q q e γ) (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0)
    {i j k : Fin (m + 1)} (hi : i ≠ i₀) (hij : j ≠ i) (hk : k = i ∨ k = j) :
    ∫ z, termFam ρ g q i₀ i j k z ∂(slotLaws Q ρ i₀ q k) = 0 := by
  rcases hk with rfl | rfl
  · simp only [termFam, ite_true]
    exact integral_g_slotLaws hγ hρ hg0 hi
  · rcases eq_or_ne k i₀ with rfl | hk
    · simp only [termFam, ite_eq_right hij, ite_true, slotLaws, Function.update_self]
      exact integral_sub_div_densLaw hγ (hρ i) hq hq
    · simp only [termFam, ite_eq_right hij, ite_eq_right hk, ite_true, slotLaws,
        Function.update_of_ne hk]
      exact integral_sub_div_densLaw hγ (hρ i) hq (hρ k)

omit [MeasurableSpace Z] in
private lemma termFam_eq_one {i j k : Fin (m + 1)} (h1 : k ≠ i) (h2 : k ≠ j) (h3 : k ≠ i₀) :
    termFam ρ g q i₀ i j k = fun _ => 1 := by
  simp [termFam, h1, h2, h3]

/-! ### The mean squares of the factors -/

/-- The mean square of `(f - h) / r`. -/
private lemma integral_sub_div_sq_le (he : 1 ≤ e) (hγ : 0 < γ) {f h r : Z → ℝ}
    (hf : IsRatioDensity Q f e γ) (hh : IsRatioDensity Q h e γ) (hr : IsRatioDensity Q r e γ) :
    ∫ z, (f z - h z) / r z * ((f z - h z) / r z) ∂(densLaw Q r) ≤ 2 * (e - 1) ^ 2 / (e + 1) := by
  rw [integral_densLaw hr hγ]
  have hb : IsBdd fun z => (f z - h z) / r z :=
    isBdd_div hγ (hf.meas.sub hh.meas) (abs_sub_le hγ hf hh) hr
  have hrb : IsBdd r := ⟨hr.meas, e * γ, fun z => by
    rw [abs_of_pos (hγ.trans_le (hr.lower z))]; exact hr.upper z⟩
  have hi := (hf.integrable hγ).add (hh.integrable hγ)
  calc ∫ z, (f z - h z) / r z * ((f z - h z) / r z) * r z ∂Q
      ≤ ∫ z, (e - 1) ^ 2 / (e + 1) * (f z + h z) ∂Q := by
        refine integral_mono (((hb.mul hb).mul hrb).integrable Q) (hi.const_mul _) fun z => ?_
        have h1 := hf.lower z
        have h2 := hf.upper z
        have h3 := hh.lower z
        have h4 := hh.upper z
        have h5 := hr.lower z
        have h0 : 0 < r z := hγ.trans_le h5
        have h6 : |f z - h z| ≤ (e - 1) * r z := by
          have : (e - 1) * γ ≤ (e - 1) * r z := mul_le_mul_of_nonneg_left h5 (by linarith)
          rw [abs_le]; constructor <;> linarith
        have h7 : |f z - h z| * (e + 1) ≤ (e - 1) * (f z + h z) := by
          have h8 : e * γ ≤ e * f z := mul_le_mul_of_nonneg_left h1 (by linarith)
          have h9 : e * γ ≤ e * h z := mul_le_mul_of_nonneg_left h3 (by linarith)
          rcases abs_cases (f z - h z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
        have h8 : (f z - h z) / r z * ((f z - h z) / r z) * r z
            = |f z - h z| * |f z - h z| / r z := by
          rw [abs_mul_abs_self]; field_simp
        simp only
        rw [h8, div_mul_eq_mul_div, div_le_div_iff₀ h0 (by linarith)]
        calc |f z - h z| * |f z - h z| * (e + 1)
            = |f z - h z| * (|f z - h z| * (e + 1)) := by ring
          _ ≤ ((e - 1) * r z) * ((e - 1) * (f z + h z)) :=
              mul_le_mul h6 h7 (by positivity) (mul_nonneg (by linarith) h0.le)
          _ = (e - 1) ^ 2 * (f z + h z) * r z := by ring
    _ = 2 * (e - 1) ^ 2 / (e + 1) := by
        rw [integral_const_mul, integral_add (hf.integrable hγ) (hh.integrable hγ), hf.mean,
          hh.mean]
        ring

/-- The mean square of a density ratio. -/
private lemma integral_div_sq_le (hγ : 0 < γ) {f h : Z → ℝ}
    (hf : IsRatioDensity Q f e γ) (hh : IsRatioDensity Q h e γ) (he : 1 ≤ e) :
    ∫ z, f z / h z * (f z / h z) ∂(densLaw Q h) ≤ e := by
  rw [integral_densLaw hh hγ]
  have hfb : IsBdd f := ⟨hf.meas, e * γ, fun z => by
    rw [abs_of_pos (hγ.trans_le (hf.lower z))]; exact hf.upper z⟩
  have hhb : IsBdd h := ⟨hh.meas, e * γ, fun z => by
    rw [abs_of_pos (hγ.trans_le (hh.lower z))]; exact hh.upper z⟩
  have hb : IsBdd fun z => f z / h z := isBdd_div hγ hf.meas hfb.2.choose_spec hh
  calc ∫ z, f z / h z * (f z / h z) * h z ∂Q ≤ ∫ z, e * f z ∂Q := by
        refine integral_mono (((hb.mul hb).mul hhb).integrable Q)
          ((hf.integrable hγ).const_mul _) fun z => ?_
        have h0 : 0 < h z := hγ.trans_le (hh.lower z)
        have h1 : 0 < f z := hγ.trans_le (hf.lower z)
        have h2 : f z / h z ≤ e := by
          rw [div_le_iff₀ h0]
          exact (hf.upper z).trans (mul_le_mul_of_nonneg_left (hh.lower z) (by linarith))
        have h3 : f z / h z * (f z / h z) * h z = f z / h z * f z := by field_simp
        simp only
        rw [h3]
        exact mul_le_mul_of_nonneg_right h2 h1.le
    _ = e := by rw [integral_const_mul, hf.mean, mul_one]


/-- The mean square of one correction term. If `z ↦ g i z ^ 2 * ρ i z` is not integrable
under `Q`, then both integrals are `0`. -/
theorem integral_liftTerm_sq_le (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ)
    {i j : Fin (m + 1)} (hi : i ≠ i₀)
    (hij : j ≠ i) :
    ∫ z, liftTerm ρ g q i₀ i j z ^ 2 ∂(Measure.pi (slotLaws Q ρ i₀ q))
      ≤ 2 * e * (e - 1) ^ 2 / (e + 1) * ∫ z, g i z ^ 2 * ρ i z ∂Q := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  have hv : 0 ≤ ∫ z, g i z ^ 2 * ρ i z ∂Q := integral_nonneg fun z =>
    mul_nonneg (sq_nonneg _) (hγ.le.trans ((hρ i).lower z))
  set D := 2 * (e - 1) ^ 2 / (e + 1) with hD
  have hD0 : 0 ≤ D := by have : 0 < e + 1 := by linarith
                         positivity
  -- the factor in slot `i`
  have h1 : ∫ z, termFam ρ g q i₀ i j i z * termFam ρ g q i₀ i j i z ∂(slotLaws Q ρ i₀ q i)
      = ∫ z, g i z ^ 2 * ρ i z ∂Q := by
    simp only [termFam, ite_true, slotLaws, Function.update_of_ne hi]
    rw [integral_densLaw (hρ i) hγ]
    simp only [sq]
  -- the slots with the constant `1`
  have hone : ∀ k, k ≠ i → k ≠ j → k ≠ i₀ →
      ∫ z, termFam ρ g q i₀ i j k z * termFam ρ g q i₀ i j k z ∂(slotLaws Q ρ i₀ q k) = 1 := by
    intro k h1 h2 h3
    rw [termFam_eq_one h1 h2 h3]; simp
  have hgoal : ∫ z, liftTerm ρ g q i₀ i j z ^ 2 ∂(Measure.pi (slotLaws Q ρ i₀ q))
      = ∏ k, ∫ z, termFam ρ g q i₀ i j k z * termFam ρ g q i₀ i j k z ∂(slotLaws Q ρ i₀ q k) := by
    rw [← integral_slotProd_mul]
    simp only [slotProd_termFam hi hij, sq]
  have hfin : 2 * e * (e - 1) ^ 2 / (e + 1) * ∫ z, g i z ^ 2 * ρ i z ∂Q
      = (∫ z, g i z ^ 2 * ρ i z ∂Q) * (D * e) := by rw [hD]; ring
  rw [hgoal, hfin]
  rcases eq_or_ne j i₀ with rfl | hj
  · rw [← Finset.prod_subset (Finset.subset_univ {i, j}), Finset.prod_pair hi, h1]
    · refine mul_le_mul_of_nonneg_left ?_ hv
      simp only [termFam, ite_eq_right hij, ite_true, slotLaws, Function.update_self]
      exact (integral_sub_div_sq_le he hγ (hρ i) hq hq).trans (le_mul_of_one_le_right hD0 he)
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hone k hk.1 hk.2 hk.2
  · rw [← Finset.prod_subset (Finset.subset_univ {i, j, i₀}),
      Finset.prod_insert (by simp [hij.symm, hi]), Finset.prod_pair hj, h1]
    · refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ hD0) hv
      · simp only [termFam, ite_eq_right hij, ite_eq_right hj, ite_true, slotLaws,
          Function.update_of_ne hj]
        exact integral_sub_div_sq_le he hγ (hρ i) hq (hρ j)
      · simp only [termFam, ite_eq_right hi.symm, ite_eq_right hj.symm, ite_true, slotLaws,
          Function.update_self]
        exact integral_div_sq_le hγ (hρ j) hq he
      · exact integral_nonneg fun z => mul_self_nonneg _
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hone k hk.1 hk.2.1 hk.2.2

/-- **The second moment of the score.** -/
theorem integral_liftScore_sq_le (hm : 1 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ)
    (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hg0 : ∀ i ≠ i₀, ∫ z, g i z * ρ i z ∂Q = 0) :
    ∫ z, liftScore ρ g q i₀ z ^ 2 ∂(Measure.pi (slotLaws Q ρ i₀ q))
      ≤ (∑ i ∈ univ.erase i₀, ∫ z, g i z ^ 2 * ρ i z ∂Q) / m ^ 2 * (1 + liftError e / m) := by
  have hK : ∀ k, IsProbabilityMeasure (slotLaws Q ρ i₀ q k) :=
    isProbabilityMeasure_slotLaws hγ hρ hq
  set P := Measure.pi (slotLaws Q ρ i₀ q) with hP
  set S := univ.erase i₀ with hS
  set T := S.sigma fun i => univ.erase i with hT
  have hSne : ∀ {i}, i ∈ S → i ≠ i₀ := fun hi => (Finset.mem_erase.1 hi).1
  have hTne : ∀ {p : (_ : Fin (m + 1)) × Fin (m + 1)}, p ∈ T → p.1 ≠ i₀ ∧ p.2 ≠ p.1 := fun hp =>
    ⟨hSne (Finset.mem_sigma.1 hp).1, (Finset.mem_erase.1 (Finset.mem_sigma.1 hp).2).1⟩
  set v : Fin (m + 1) → ℝ := fun i => ∫ z, g i z ^ 2 * ρ i z ∂Q with hv
  set L : (_ : Fin (m + 1)) × Fin (m + 1) → (Fin (m + 1) → Z) → ℝ :=
    fun p => liftTerm ρ g q i₀ p.1 p.2 with hL
  have hbM := isBdd_mainFam hg hgC
  have hbT := isBdd_termFam (i₀ := i₀) hγ hρ hq hg hgC
  -- the inner products
  have iAA : ∀ i ∈ S, ∀ i' ∈ S, Integrable (fun z => g i (z i) * g i' (z i')) P := by
    intro i _ i' _
    simpa only [slotProd_mainFam] using
      integrable_slotProd_mul (slotLaws Q ρ i₀ q) (hbM i) (hbM i')
  have iAB : ∀ i ∈ S, ∀ p ∈ T, Integrable (fun z => g i (z i) * L p z) P := by
    intro i _ p hp
    simpa only [slotProd_mainFam, slotProd_termFam (hTne hp).1 (hTne hp).2] using
      integrable_slotProd_mul (slotLaws Q ρ i₀ q) (hbM i) (hbT p.1 p.2)
  have iBB : ∀ p ∈ T, ∀ p' ∈ T, Integrable (fun z => L p z * L p' z) P := by
    intro p hp p' hp'
    simpa only [slotProd_termFam (hTne hp).1 (hTne hp).2,
      slotProd_termFam (hTne hp').1 (hTne hp').2] using
      integrable_slotProd_mul (slotLaws Q ρ i₀ q) (hbT p.1 p.2) (hbT p'.1 p'.2)
  have hAA : ∀ i ∈ S, ∀ i' ∈ S, ∫ z, g i (z i) * g i' (z i') ∂P = if i' = i then v i else 0 := by
    intro i hi i' hi'
    split_ifs with h
    · subst h
      have h1 := integral_comp_eval (μ := slotLaws Q ρ i₀ q) (i := i')
        (f := fun z => g i' z * g i' z) ((hg i').mul (hg i')).aestronglyMeasurable
      rw [h1, slotLaws, Function.update_of_ne (hSne hi), integral_densLaw (hρ i') hγ]
      simp only [hv, sq]
    · have h1 := integral_slotProd_mul_eq_zero (slotLaws Q ρ i₀ q) (F := mainFam g i)
        (H := mainFam g i') i
        (by simpa [mainFam] using integral_g_slotLaws (q := q) hγ hρ hg0 (hSne hi))
        (by simp [mainFam, Ne.symm h])
      simpa only [slotProd_mainFam] using h1
  have hAB : ∀ i ∈ S, ∀ p ∈ T, ∫ z, g i (z i) * L p z ∂P = 0 := by
    intro i hi p hp
    obtain ⟨h1, h2⟩ := hTne hp
    -- a slot of the pair that is not `i`
    obtain ⟨k, hk, hki⟩ : ∃ k, (k = p.1 ∨ k = p.2) ∧ k ≠ i := by
      rcases eq_or_ne p.1 i with h | h
      · exact ⟨p.2, Or.inr rfl, h ▸ h2⟩
      · exact ⟨p.1, Or.inl rfl, h⟩
    have h3 := integral_slotProd_mul_eq_zero (slotLaws Q ρ i₀ q) (F := termFam ρ g q i₀ p.1 p.2)
      (H := mainFam g i) k (integral_termFam_eq_zero hγ hρ hq hg0 h1 h2 hk) (by simp [mainFam, hki])
    simp only [slotProd_mainFam, slotProd_termFam h1 h2] at h3
    simpa only [mul_comm] using h3
  have hBB0 : ∀ p ∈ T, ∀ p' ∈ T, p' ≠ p → ¬ (p'.1 = p.2 ∧ p'.2 = p.1) →
      ∫ z, L p z * L p' z ∂P = 0 := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' hne hsw
    obtain ⟨h1, h2⟩ := hTne hp
    obtain ⟨h1', h2'⟩ := hTne hp'
    simp only at h1 h2 h1' h2' hsw
    have hne' : ¬ (i' = i ∧ j' = j) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    -- a slot in exactly one of the two pairs
    have key : (∃ k, (k = i ∨ k = j) ∧ k ≠ i' ∧ k ≠ j' ∧ k ≠ i₀) ∨
        ∃ k, (k = i' ∨ k = j') ∧ k ≠ i ∧ k ≠ j ∧ k ≠ i₀ := by
      by_cases hii : i = i' ∨ i = j'
      · by_cases hii' : i' = i ∨ i' = j
        · rcases hii with rfl | rfl
          · have hjj : j ≠ j' := fun h => hne' ⟨rfl, h.symm⟩
            by_cases hj : j = i₀
            · exact Or.inr ⟨j', Or.inr rfl, h2', hjj.symm, fun h => hjj (hj.trans h.symm)⟩
            · exact Or.inl ⟨j, Or.inr rfl, h2, hjj, hj⟩
          · rcases hii' with h | h
            · exact absurd h.symm h2'
            · exact absurd ⟨h, rfl⟩ hsw
        · push Not at hii'
          exact Or.inr ⟨i', Or.inl rfl, hii'.1, hii'.2, h1'⟩
      · push Not at hii
        exact Or.inl ⟨i, Or.inl rfl, hii.1, hii.2, h1⟩
    rcases key with ⟨k, hk, k1, k2, k3⟩ | ⟨k, hk, k1, k2, k3⟩
    · have h3 := integral_slotProd_mul_eq_zero (slotLaws Q ρ i₀ q) (F := termFam ρ g q i₀ i j)
        (H := termFam ρ g q i₀ i' j') k (integral_termFam_eq_zero hγ hρ hq hg0 h1 h2 hk)
        (termFam_eq_one k1 k2 k3)
      simpa only [slotProd_termFam h1 h2, slotProd_termFam h1' h2'] using h3
    · have h3 := integral_slotProd_mul_eq_zero (slotLaws Q ρ i₀ q) (F := termFam ρ g q i₀ i' j')
        (H := termFam ρ g q i₀ i j) k (integral_termFam_eq_zero hγ hρ hq hg0 h1' h2' hk)
        (termFam_eq_one k1 k2 k3)
      simp only [slotProd_termFam h1 h2, slotProd_termFam h1' h2'] at h3
      simpa only [hL, mul_comm] using h3
  -- the mean squares
  set N : (_ : Fin (m + 1)) × Fin (m + 1) → ℝ := fun p => ∫ z, L p z * L p z ∂P with hN
  have hN0 : ∀ p, 0 ≤ N p := fun p => integral_nonneg fun z => mul_self_nonneg _
  have hswap : ∀ p ∈ T, ∀ p' ∈ T, ∫ z, L p z * L p' z ∂P ≤ (N p + N p') / 2 := by
    intro p hp p' hp'
    rw [hN]
    simp only
    rw [← integral_add (iBB p hp p hp) (iBB p' hp' p' hp'), ← integral_div]
    refine integral_mono (iBB p hp p' hp')
      (((iBB p hp p hp).add (iBB p' hp' p' hp')).div_const 2) fun z => ?_
    have := sq_nonneg (L p z - L p' z)
    simp only
    nlinarith
  -- the row sums
  have hrow : ∀ p ∈ T, ∑ p' ∈ T, ∫ z, L p z * L p' z ∂P
      ≤ N p + if p.2 = i₀ then 0 else (N p + N ⟨p.2, p.1⟩) / 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hTne hp
    calc ∑ p' ∈ T, ∫ z, L p z * L p' z ∂P
        ≤ ∑ p' ∈ T, ((if p' = p then N p else 0)
            + if p' = ⟨p.2, p.1⟩ then (N p + N ⟨p.2, p.1⟩) / 2 else 0) := by
          refine Finset.sum_le_sum fun p' hp' => ?_
          have hnn : 0 ≤ (N p + N ⟨p.2, p.1⟩) / 2 := by
            have := hN0 p; have := hN0 ⟨p.2, p.1⟩; positivity
          by_cases ha : p' = p
          · subst ha
            rw [ite_eq_left rfl]
            have : (0 : ℝ) ≤ if p' = ⟨p'.2, p'.1⟩ then (N p' + N ⟨p'.2, p'.1⟩) / 2 else 0 := by
              split_ifs <;> simp [hnn]
            linarith
          · rw [ite_eq_right ha, zero_add]
            split_ifs with hb
            · rw [← hb]; exact hswap p hp p' hp'
            · refine (hBB0 p hp p' hp' ha fun hc => hb ?_).le
              obtain ⟨a, b⟩ := p'
              obtain ⟨rfl, rfl⟩ := hc
              rfl
      _ = N p + if p.2 = i₀ then 0 else (N p + N ⟨p.2, p.1⟩) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T p, ite_eq_left hp, Finset.sum_ite_eq' T]
          congr 1
          by_cases hc : p.2 = i₀
          · rw [ite_eq_left hc, ite_eq_right]
            intro h; exact (hTne h).1 hc
          · rw [ite_eq_right hc, ite_eq_left]
            simp only [hT, hS, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨hc, h2.symm⟩
  -- the sum over the pairs is symmetric
  have hsym : ∑ p ∈ T, (if p.2 = i₀ then 0 else (N p + N ⟨p.2, p.1⟩) / 2) ≤ ∑ p ∈ T, N p := by
    set T' := T.filter fun p => p.2 ≠ i₀ with hT'
    have h1 : ∑ p ∈ T', N ⟨p.2, p.1⟩ = ∑ p ∈ T', N p := by
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hT', hT, hS, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp ⊢
        exact ⟨⟨hp.2, hp.1.2.symm⟩, hp.1.1⟩
      · intro p hp
        simp only [hT', hT, hS, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase,
          Finset.mem_univ, and_true] at hp ⊢
        exact ⟨⟨hp.2, hp.1.2.symm⟩, hp.1.1⟩
      · intro p _; rfl
      · intro p _; rfl
      · intro p _; rfl
    calc ∑ p ∈ T, (if p.2 = i₀ then 0 else (N p + N ⟨p.2, p.1⟩) / 2)
        = ∑ p ∈ T', (N p + N ⟨p.2, p.1⟩) / 2 := by
          rw [hT', Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : p.2 = i₀ <;> simp [h]
      _ = ∑ p ∈ T', N p := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, h1]; ring
      _ ≤ ∑ p ∈ T, N p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hN0 p
  -- the bound for the sum of the mean squares
  have hNv : ∑ p ∈ T, N p ≤ m * (2 * e * (e - 1) ^ 2 / (e + 1)) * ∑ i ∈ S, v i := by
    rw [hT, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    calc ∑ j ∈ univ.erase i, N ⟨i, j⟩
        ≤ ∑ j ∈ univ.erase i, 2 * e * (e - 1) ^ 2 / (e + 1) * v i := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := integral_liftTerm_sq_le (g := g) he hγ hρ hq (hSne hi) (Finset.mem_erase.1 hj).1
          simpa only [hN, hL, sq (liftTerm _ _ _ _ _ _ _)] using h1
      _ = m * (2 * e * (e - 1) ^ 2 / (e + 1)) * v i := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  -- the three parts of the square
  obtain ⟨jAA, eAA⟩ := integral_sum_mul_sum S S (fun i (z : Fin (m + 1) → Z) => g i (z i))
    (fun i z => g i (z i)) iAA
  obtain ⟨jAB, eAB⟩ := integral_sum_mul_sum S T (fun i (z : Fin (m + 1) → Z) => g i (z i)) L iAB
  obtain ⟨jBB, eBB⟩ := integral_sum_mul_sum T T L L iBB
  have hA : ∫ z, (∑ i ∈ S, g i (z i)) * ∑ i ∈ S, g i (z i) ∂P = ∑ i ∈ S, v i := by
    rw [eAA]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl (hAA i hi), Finset.sum_ite_eq' S i, ite_eq_left hi]
  have hC : ∫ z, (∑ i ∈ S, g i (z i)) * ∑ p ∈ T, L p z ∂P = 0 := by
    rw [eAB]
    exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun p hp => hAB i hi p hp
  have hB : ∫ z, (∑ p ∈ T, L p z) * ∑ p ∈ T, L p z ∂P
      ≤ 2 * (m * (2 * e * (e - 1) ^ 2 / (e + 1)) * ∑ i ∈ S, v i) := by
    rw [eBB]
    calc _ ≤ ∑ p ∈ T, (N p + if p.2 = i₀ then 0 else (N p + N ⟨p.2, p.1⟩) / 2) :=
          Finset.sum_le_sum hrow
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : ∀ z, liftScore ρ g q i₀ z ^ 2
      = 1 / (m : ℝ) ^ 2 * ((∑ i ∈ S, g i (z i)) * ∑ i ∈ S, g i (z i))
        + 2 / (m : ℝ) ^ 3 * ((∑ i ∈ S, g i (z i)) * ∑ p ∈ T, L p z)
        + 1 / (m : ℝ) ^ 4 * ((∑ p ∈ T, L p z) * ∑ p ∈ T, L p z) := by
    intro z
    have h1 : ∑ i ∈ S, ∑ j ∈ univ.erase i, liftTerm ρ g q i₀ i j z = ∑ p ∈ T, L p z := by
      rw [hT, Finset.sum_sigma]
    rw [liftScore, h1]
    field_simp
    ring
  simp only [hexp]
  have jAC : Integrable (fun z => 1 / (m : ℝ) ^ 2 * ((∑ i ∈ S, g i (z i)) * ∑ i ∈ S, g i (z i))
      + 2 / (m : ℝ) ^ 3 * ((∑ i ∈ S, g i (z i)) * ∑ p ∈ T, L p z)) P :=
    (jAA.const_mul _).add (jAB.const_mul _)
  rw [integral_add jAC (jBB.const_mul _),
    integral_add (jAA.const_mul _) (jAB.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hA, hC]
  calc _ ≤ 1 / (m : ℝ) ^ 2 * ∑ i ∈ S, v i + 2 / (m : ℝ) ^ 3 * 0
        + 1 / (m : ℝ) ^ 4 * (2 * (m * (2 * e * (e - 1) ^ 2 / (e + 1)) * ∑ i ∈ S, v i)) := by
        gcongr
    _ = (∑ i ∈ S, v i) / m ^ 2 * (1 + liftError e / m) := by
        have : e + 1 ≠ 0 := by linarith
        rw [liftError]
        field_simp
        ring

end DPLean
