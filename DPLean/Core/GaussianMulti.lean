import DPLean.Core.Noise

/-!
# The Gaussian mechanism in finite dimension

`Core/Noise.lean` proves that the real normal distribution is noise of Gaussian type.
This module proves the same for the isotropic normal distribution `N(0, σ² I)` on a
finite-dimensional real inner product space (for example `EuclideanSpace ℝ (Fin d)`,
the space of gradients). The norm is the Euclidean norm.

With this theorem, the Gaussian mechanism on gradient vectors is `(Δ / σ)`-GDP with no
extra hypothesis (`gaussian_mechanism_gdp_iso`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The isotropic normal distribution `N(0, σ² I)` on a finite-dimensional inner
product space: the standard Gaussian scaled by `σ`. -/
noncomputable def isoGaussian (σ : ℝ) : Measure E := (stdGaussian E).map (fun x => σ • x)

instance isoGaussian_isProbabilityMeasure (σ : ℝ) : IsProbabilityMeasure (isoGaussian E σ) := by
  unfold isoGaussian; infer_instance

/-! ### Neyman–Pearson helpers -/

private theorem np_le' {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P]
    {A S : Set Ω} (hA : MeasurableSet A) (hS : MeasurableSet S) (k : ℝ≥0∞)
    (h1 : ∀ T, MeasurableSet T → T ⊆ Aᶜ → Q T ≤ k * P T)
    (h2 : ∀ T, MeasurableSet T → T ⊆ A → k * P T ≤ Q T) (hPS : P S ≤ P A) : Q S ≤ Q A := by
  have hPd : P (S \ A) ≤ P (A \ S) := by
    have e1 := measure_inter_add_sdiff S hA (μ := P)
    have e2 := measure_inter_add_sdiff A hS (μ := P)
    rw [Set.inter_comm] at e2
    rw [← e1, ← e2] at hPS
    exact (ENNReal.add_le_add_iff_left (measure_ne_top P _)).mp hPS
  rw [← measure_inter_add_sdiff S hA, ← measure_inter_add_sdiff A hS, Set.inter_comm A S]
  refine add_le_add le_rfl ?_
  calc Q (S \ A) ≤ k * P (S \ A) :=
        h1 _ (hS.diff hA) (fun x hx => hx.2)
    _ ≤ k * P (A \ S) := by gcongr
    _ ≤ Q (A \ S) := h2 _ (hA.diff hS) (fun x hx => hx.1)

private theorem gaussianPDF_shift' (v : ℝ) (s : ℝ≥0) (x : ℝ) :
    gaussianPDF v s x =
      ENNReal.ofReal (Real.exp ((2 * v * x - v ^ 2) / (2 * s))) * gaussianPDF 0 s x := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Density-ratio bounds for `N(-a, 1)` against `N(0, 1)` on the two sides of `c`. -/
private theorem gauss_ratio (a c : ℝ) (ha : 0 ≤ a) :
    (∀ U, MeasurableSet U → U ⊆ Set.Ioi c → gaussianReal (-a) 1 U ≤
      ENNReal.ofReal (Real.exp ((2 * (-a) * c - (-a) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ)))) *
        gaussianReal 0 1 U) ∧
    (∀ U, MeasurableSet U → U ⊆ Set.Iic c →
      ENNReal.ofReal (Real.exp ((2 * (-a) * c - (-a) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ)))) *
        gaussianReal 0 1 U ≤ gaussianReal (-a) 1 U) := by
  have hs : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hden : (0 : ℝ) < 2 * ((1 : ℝ≥0) : ℝ) := by norm_num
  refine ⟨fun U hU hUc => ?_, fun U hU hUc => ?_⟩
  · rw [gaussianReal_apply _ hs, gaussianReal_apply _ hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_shift' (-a)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
    have : c < x := hUc hx
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith
  · rw [gaussianReal_apply _ hs, gaussianReal_apply _ hs, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [gaussianPDF_shift' (-a)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
    have : x ≤ c := hUc hx
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith

/-- Neyman–Pearson on `ℝ × R` for `N(0,1) ⊗ ν` against `N(-a,1) ⊗ ν`. -/
private theorem prod_gauss_shift {R : Type*} [MeasurableSpace R] (ν : Measure R)
    [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 ≤ a) {S : Set (ℝ × R)} (hS : MeasurableSet S)
    (t : ℝ) (ht : ((gaussianReal 0 1).prod ν) S ≤ Curve.stdNormalCDF t) :
    ((gaussianReal (-a) 1).prod ν) S ≤ Curve.stdNormalCDF (t + a) := by
  set A : Set (ℝ × R) := Set.Iic t ×ˢ Set.univ
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hPA : ((gaussianReal 0 1).prod ν) A = Curve.stdNormalCDF t := by
    rw [Measure.prod_prod, measure_univ, mul_one]; rfl
  have hQA : ((gaussianReal (-a) 1).prod ν) A = Curve.stdNormalCDF (t + a) := by
    rw [Measure.prod_prod, measure_univ, mul_one, Curve.stdNormalCDF]
    have h : (gaussianReal 0 1).map (fun x => x + -a) = gaussianReal (-a) 1 := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Iic]; constructor <;> intro <;> linarith
  rw [← hQA]
  rw [← hPA] at ht
  obtain ⟨g1, g2⟩ := gauss_ratio a t ha
  refine np_le' hA hS (ENNReal.ofReal (Real.exp ((2 * (-a) * t - (-a) ^ 2) / (2 * ((1 : ℝ≥0) : ℝ))))) (fun T hT hTA => ?_) (fun T hT hTA => ?_) ht
  · rw [Measure.prod_apply_symm hT, Measure.prod_apply_symm hT,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hT)]
    refine lintegral_mono fun z => g1 _ (measurable_prodMk_right hT) fun x hx => ?_
    have := hTA hx
    simp [A] at this
    exact this
  · rw [Measure.prod_apply_symm hT, Measure.prod_apply_symm hT,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hT)]
    refine lintegral_mono fun z => g2 _ (measurable_prodMk_right hT) fun x hx => ?_
    have := hTA hx
    simp [A] at this
    exact this

/-- **The isotropic normal distribution is noise of Gaussian type.** A shift by `v`
is `(‖v‖ / σ)`-GDP, in each finite dimension. -/
theorem isoGaussian_isGDPNoise {σ : ℝ} (hσ : 0 < σ) : IsGDPNoise (isoGaussian E σ) σ := by
  refine ⟨fun v S hS => ?_⟩
  have : IsProbabilityMeasure ((isoGaussian E σ).map (fun z => z + v)) := by
    infer_instance
  rw [Curve.le_gdp_iff]
  refine ⟨fun t ht => ?_, prob_le_one.trans (le_max_right _ _)⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using ht
  obtain ⟨m, b, hb⟩ : ∃ m, ∃ b : OrthonormalBasis (Fin (m+1)) ℝ E,
      b 0 = -(‖v‖⁻¹ • v) := by
    have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
    set b₀ := (stdOrthonormalBasis ℝ E).reindex (finCongr hm)
    have hn : ‖b₀ 0‖ = ‖-(‖v‖⁻¹ • v)‖ := by
      rw [b₀.orthonormal.1, norm_neg, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    exact ⟨m, b₀.map (Submodule.reflection (ℝ ∙ (b₀ 0 - -(‖v‖⁻¹ • v)))ᗮ), by
      rw [OrthonormalBasis.map_apply]; exact Submodule.reflection_sub hn⟩
  set ν : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  set a : ℝ := ‖v‖ / σ with ha
  set Ψ : ℝ × (Fin m → ℝ) → E := fun p => σ • (p.1 • b 0 + ∑ i, p.2 i • b i.succ) with hΨdef
  have hΨ : Measurable Ψ := by fun_prop
  have hstd : stdGaussian E = ((gaussianReal 0 1).prod ν).map
      (fun p : ℝ × (Fin m → ℝ) => p.1 • b 0 + ∑ i, p.2 i • b i.succ) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => gaussianReal 0 1) 0).symm
    rw [← h.map_eq, Measure.map_map (by fun_prop) h.measurable]
    congr 1
    funext p
    simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove]
  have hP : isoGaussian E σ = ((gaussianReal 0 1).prod ν).map Ψ := by
    rw [isoGaussian, hstd, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hQ : (isoGaussian E σ).map (fun z => z + v) = ((gaussianReal (-a) 1).prod ν).map Ψ := by
    have h1 : gaussianReal (-a) 1 = (gaussianReal 0 1).map (fun x => x + -a) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hP, h1, ← Measure.map_id (μ := ν), Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, Measure.map_map (by fun_prop) hΨ, Measure.map_map hΨ (by fun_prop)]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, hΨdef, hb]
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [ha]
    simp only [smul_add, smul_neg, smul_smul]
    have key : σ * ((p.1 + -(‖v‖ / σ)) * ‖v‖⁻¹) = σ * (p.1 * ‖v‖⁻¹) - 1 := by
      field_simp; ring
    rw [key, sub_smul, one_smul]
    abel
  rw [hP, Measure.map_apply hΨ hS] at ht
  rw [hQ, Measure.map_apply hΨ hS]
  exact prod_gauss_shift ν (by positivity) (hΨ hS) t ht

/-- **The Gaussian mechanism in finite dimension.** If `f` has `ℓ²` sensitivity `Δ`,
then `f + N(0, σ² I)` is `(Δ / σ)`-GDP. -/
theorem gaussian_mechanism_gdp_iso {D : Type*} {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop}
    {Δ : ℝ} {f : D → E} (hf : Sens Adj Δ f) :
    DP Adj (Curve.gdp (Δ / σ))
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) :=
  gaussian_mechanism_gdp _ σ hσ _ hf

end DPLean
