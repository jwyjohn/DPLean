import DPLean.Core.GaussianProfile
import DPLean.Core.NormalCDF

/-!
# The Gaussian mechanism: the bounds are exact

`Core/GaussianMulti.lean` proves an upper bound: a shift by `v` of the isotropic normal
distribution `N(0, σ² I)` is `(‖v‖ / σ)`-GDP. This module proves that the bound is exact.

* `isoGaussian_halfspace`: a half-space reaches the GDP curve at each point.
* `isoGaussian_curve_ge`: each curve for the shifted pair is at least `gdp (‖v‖ / σ)`.
* `isoGaussian_gdp_iff`: the pair is `μ`-GDP if and only if `‖v‖ / σ ≤ μ`.
* `isoGaussian_approx_iff`: the pair is `(ε, δ)`-close if and only if
  `δ_Gauss(ε; ‖v‖ / σ) ≤ δ`.

For a mechanism `f + N(0, σ² I)`:

* `gaussian_mechanism_gdp_lower`: one adjacent pair `a b` gives the lower bound
  `dist (f a) (f b) / σ ≤ μ` for each GDP parameter `μ` of the mechanism.
* `gaussian_mechanism_gdp_iff`: if an adjacent pair reaches the sensitivity `Δ`, the
  mechanism is `μ`-GDP if and only if `Δ / σ ≤ μ`. So `Δ / σ` is the best parameter.
* `gaussian_mechanism_approx_iff`: the same for `(ε, δ)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The shifted pair -/

/-- The representation of the pair `N(0, σ² I)` and its shift by `v ≠ 0` as images of
product measures on `ℝ × ℝ^m` (the steps of `isoGaussian_isGDPNoise`). -/
private theorem isoGaussian_repr {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) :
    ∃ m : ℕ, ∃ b : OrthonormalBasis (Fin (m+1)) ℝ E, ∃ Ψ : ℝ × (Fin m → ℝ) → E,
      Measurable Ψ ∧ (∀ p, Ψ p = σ • (p.1 • b 0 + ∑ i, p.2 i • b i.succ)) ∧
      isoGaussian E σ =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin m => gaussianReal 0 1)).map Ψ ∧
      (isoGaussian E σ).map (fun z => z + v) =
        ((gaussianReal (-(‖v‖ / σ)) 1).prod
          (Measure.pi fun _ : Fin m => gaussianReal 0 1)).map Ψ := by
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
  exact ⟨m, b, Ψ, hΨ, fun _ => rfl, hP, hQ⟩

/-- The CDF of `N(-μ, 1)` is the standard normal CDF shifted by `μ`. -/
private theorem gaussianReal_neg_Iic' (μ t : ℝ) :
    gaussianReal (-μ) 1 (Set.Iic t) = Curve.stdNormalCDF (t + μ) := by
  have h : (gaussianReal 0 1).map (fun x => x + -μ) = gaussianReal (-μ) 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [← h, Measure.map_apply (measurable_add_const _) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor <;> intro hx <;> linarith

/-- **A half-space reaches the GDP curve.** For a shift `v ≠ 0` and each `t`, there is
a set with measure `Φ t` before the shift and measure `Φ (t + ‖v‖ / σ)` after it. -/
theorem isoGaussian_halfspace {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) (t : ℝ) :
    ∃ S : Set E, MeasurableSet S ∧ isoGaussian E σ S = Curve.stdNormalCDF t ∧
      ((isoGaussian E σ).map fun z => z + v) S = Curve.stdNormalCDF (t + ‖v‖ / σ) := by
  obtain ⟨m, b, Ψ, hΨ, hΨe, hP, hQ⟩ := isoGaussian_repr hσ hv
  set S : Set E := (fun x : E => ⟪x, b 0⟫ / σ) ⁻¹' Set.Iic t
  have hS : MeasurableSet S := measurableSet_Iic.preimage (by fun_prop)
  -- `⟪Ψ p, b 0⟫ = σ * p.1`
  have hin : ∀ p, ⟪Ψ p, b 0⟫ = σ * p.1 := by
    intro p
    rw [hΨe, real_inner_smul_left, inner_add_left, real_inner_smul_left, sum_inner,
      b.inner_eq_one]
    have : ∀ i : Fin m, ⟪p.2 i • b i.succ, b 0⟫ = 0 := fun i => by
      rw [real_inner_smul_left, b.inner_eq_zero (Fin.succ_ne_zero i), mul_zero]
    simp [this]
  have hpre : Ψ ⁻¹' S = Set.Iic t ×ˢ Set.univ := by
    ext p
    simp only [S, Set.mem_preimage, hin, Set.mem_prod, Set.mem_Iic,
      Set.mem_univ, and_true]
    rw [mul_div_cancel_left₀ _ hσ.ne']
  refine ⟨S, hS, ?_, ?_⟩
  · rw [hP, Measure.map_apply hΨ hS, hpre, Measure.prod_prod, measure_univ, mul_one]; rfl
  · rw [hQ, Measure.map_apply hΨ hS, hpre, Measure.prod_prod, measure_univ, mul_one,
      gaussianReal_neg_Iic']

/-- **`gdp (‖v‖ / σ)` is the smallest curve of a Gaussian shift.** Each curve `c` for
the pair is at least the GDP curve on the probabilities. -/
theorem isoGaussian_curve_ge {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) {c : Curve}
    (h : Indist c (isoGaussian E σ) ((isoGaussian E σ).map fun z => z + v)) :
    ∀ p ≤ 1, Curve.gdp (‖v‖ / σ) p ≤ c p := by
  refine Curve.gdp_le_of_forall_stdNormalCDF ?_ fun t => ?_
  · have h1 := h MeasurableSet.univ
    rwa [measure_univ, measure_univ] at h1
  · obtain ⟨S, hS, hPS, hQS⟩ := isoGaussian_halfspace hσ hv t
    rw [← hPS, ← hQS]
    exact h hS

/-- **The exact GDP parameter of a Gaussian shift.** -/
theorem isoGaussian_gdp_iff {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) {μ : ℝ} :
    Indist (Curve.gdp μ) (isoGaussian E σ) ((isoGaussian E σ).map fun z => z + v) ↔
      ‖v‖ / σ ≤ μ := by
  constructor
  · intro h
    exact Curve.le_of_gdp_le (isoGaussian_curve_ge hσ hv h)
  · intro h
    exact ((isoGaussian_isGDPNoise hσ).shift v).mono (Curve.gdp_mono h)

/-- The lower bound for `δ` of a Gaussian shift (no sign condition on `ε`). -/
private theorem isoGaussian_approx_lower {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) {ε : ℝ}
    {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (isoGaussian E σ) ((isoGaussian E σ).map fun z => z + v)) :
    deltaGauss ε (‖v‖ / σ) ≤ δ := by
  set μ := ‖v‖ / σ
  obtain ⟨S, hS, hPS, hQS⟩ := isoGaussian_halfspace hσ hv (-ε / μ - μ / 2)
  have h1 := h hS
  rw [hPS, hQS, Curve.approx_apply] at h1
  have e : -ε / μ - μ / 2 + μ = -ε / μ + μ / 2 := by ring
  rw [e] at h1
  exact tsub_le_iff_left.2 h1

/-- **The exact `(ε, δ)` profile of a Gaussian shift**, in each finite dimension. -/
theorem isoGaussian_approx_iff {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} :
    Indist (Curve.approx ε δ) (isoGaussian E σ) ((isoGaussian E σ).map fun z => z + v) ↔
      deltaGauss ε (‖v‖ / σ) ≤ δ := by
  constructor
  · exact isoGaussian_approx_lower hσ hv
  · intro h
    exact (((isoGaussian_isGDPNoise hσ).shift v).approx_of_gdp
      (div_pos (norm_pos_iff.mpr hv) hσ) hε).mono (Curve.approx_mono le_rfl h)

/-- The CDF of `N(m, s²)` in terms of the standard normal CDF. -/
private theorem gaussianReal_Iic_aux {s : ℝ≥0} (hs : s ≠ 0) (m c : ℝ) :
    gaussianReal m (s ^ 2) (Set.Iic c) = Curve.stdNormalCDF ((c - m) / s) := by
  have hs' : (0 : ℝ) < s := by positivity
  have h : (gaussianReal 0 1).map (fun x => (s : ℝ) * x + m) = gaussianReal m (s ^ 2) := by
    have e : (fun x : ℝ => (s : ℝ) * x + m) = (fun x => x + m) ∘ (fun x => (s : ℝ) * x) := rfl
    rw [e, ← Measure.map_map (measurable_add_const m) (measurable_const_mul (s : ℝ)),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic, Curve.stdNormalCDF]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hs']
  constructor <;> intro hx <;> linarith

/-- **A lower bound for two real normal distributions with the same variance.** If
`N(m₁, v)` and `N(m₂, v)` are `μ`-GDP close, then `|m₂ - m₁| / sqrt v ≤ μ`. The
equivalence is `gaussianReal_gdp_iff` (`Core/GDPTest.lean`). -/
theorem gaussianReal_gdp_lower {m₁ m₂ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {μ : ℝ}
    (h : Indist (Curve.gdp μ) (gaussianReal m₁ v) (gaussianReal m₂ v)) :
    |m₂ - m₁| / Real.sqrt v ≤ μ := by
  set s : ℝ≥0 := NNReal.sqrt v
  have hs0 : s ≠ 0 := by simpa [s] using hv
  have hs : (0 : ℝ) < s := by positivity
  have hvs : v = s ^ 2 := by simp [s]
  have hss : Real.sqrt v = s := by simp [s]
  rw [hvs] at h
  rw [hss]
  have hcdf := gaussianReal_Iic_aux (s := s) hs0
  rcases le_or_gt m₂ m₁ with hm | hm
  · -- the sets `Iic m₁`
    have h1 := h (measurableSet_Iic (a := m₁))
    rw [hcdf, hcdf, sub_self, zero_div,
      Curve.gdp_stdNormalCDF, zero_add, Curve.stdNormalCDF_le_iff] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
    exact h1
  · -- the sets `Ioi m₂`
    have h1 := h (measurableSet_Ioi (a := m₂))
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      prob_compl_eq_one_sub measurableSet_Iic, hcdf, hcdf, ← Curve.stdNormalCDF_neg,
      ← Curve.stdNormalCDF_neg, sub_self, zero_div, neg_zero, Curve.gdp_stdNormalCDF,
      Curve.stdNormalCDF_le_iff] at h1
    rw [abs_of_pos (sub_pos.mpr hm)]
    linarith

/-! ### The mechanism -/

section Mechanism

variable {D : Type*}

/-- One adjacent pair of the mechanism gives a curve for the shift by `f b - f a`. -/
private theorem mech_pair {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {f : D → E}
    {a b : D} (hab : Adj a b) {c : Curve}
    (h : DP Adj c
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f)) :
    Indist c (isoGaussian E σ) ((isoGaussian E σ).map fun z => z + (f b - f a)) := by
  have h1 := (h hab).map (measurable_sub_const (f a))
  simp only [ShiftNoise.mech, ShiftNoise.ofGDP] at h1
  rw [Measure.map_map (measurable_sub_const _) (measurable_const_add _),
    Measure.map_map (measurable_sub_const _) (measurable_const_add _)] at h1
  have e1 : (fun x => x - f a) ∘ (fun z => f a + z) = id := by
    funext z; simp
  have e2 : (fun x => x - f a) ∘ (fun z => f b + z) = fun z => z + (f b - f a) := by
    funext z; simp only [Function.comp_apply]; abel
  rwa [e1, e2, Measure.map_id] at h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem norm_sub_pair {f : D → E} (a b : D) : ‖f b - f a‖ = dist (f a) (f b) := by
  rw [dist_eq_norm, norm_sub_rev]

/-- **A lower bound from one adjacent pair, for each curve.** -/
theorem gaussian_mechanism_curve_ge {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {f : D → E}
    {a b : D} (hab : Adj a b) (hne : f a ≠ f b) {c : Curve}
    (h : DP Adj c
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f)) :
    ∀ p ≤ 1, Curve.gdp (dist (f a) (f b) / σ) p ≤ c p := by
  have hv : f b - f a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [← norm_sub_pair a b]
  exact isoGaussian_curve_ge hσ hv (mech_pair hσ hab h)

/-- **A lower bound for the GDP parameter from one adjacent pair.** -/
theorem gaussian_mechanism_gdp_lower {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {f : D → E}
    {a b : D} (hab : Adj a b) (hne : f a ≠ f b) {μ : ℝ}
    (h : DP Adj (Curve.gdp μ)
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f)) :
    dist (f a) (f b) / σ ≤ μ := by
  exact Curve.le_of_gdp_le (gaussian_mechanism_curve_ge hσ hab hne h)

/-- **The best GDP parameter of the Gaussian mechanism.** If an adjacent pair reaches
the sensitivity `Δ`, the mechanism is `μ`-GDP if and only if `Δ / σ ≤ μ`. -/
theorem gaussian_mechanism_gdp_iff {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {Δ : ℝ}
    (hΔ : 0 < Δ) {f : D → E} (hf : Sens Adj Δ f)
    (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {μ : ℝ} :
    DP Adj (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) ↔
      Δ / σ ≤ μ := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hd⟩ := hatt
    have hne : f a ≠ f b := dist_pos.mp (hd ▸ hΔ)
    rw [← hd]
    exact gaussian_mechanism_gdp_lower hσ hab hne h
  · intro h
    exact (gaussian_mechanism_gdp_iso hσ hf).mono (Curve.gdp_mono h)

/-- **A lower bound for `δ` from one adjacent pair.** -/
theorem gaussian_mechanism_approx_lower {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {f : D → E}
    {a b : D} (hab : Adj a b) (hne : f a ≠ f b) {ε : ℝ} {δ : ℝ≥0∞}
    (h : DP Adj (Curve.approx ε δ)
      ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f)) :
    deltaGauss ε (dist (f a) (f b) / σ) ≤ δ := by
  have hv : f b - f a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [← norm_sub_pair a b]
  exact isoGaussian_approx_lower hσ hv (mech_pair hσ hab h)

/-- **The best `δ` of the Gaussian mechanism.** If an adjacent pair reaches the
sensitivity `Δ`, the mechanism is `(ε, δ)`-DP if and only if `δ_Gauss(ε; Δ / σ) ≤ δ`. -/
theorem gaussian_mechanism_approx_iff {σ : ℝ} (hσ : 0 < σ) {Adj : D → D → Prop} {Δ : ℝ}
    (hΔ : 0 < Δ) {f : D → E} (hf : Sens Adj Δ f)
    (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞} :
    DP Adj (Curve.approx ε δ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech f) ↔
      deltaGauss ε (Δ / σ) ≤ δ := by
  constructor
  · intro h
    obtain ⟨a, b, hab, hd⟩ := hatt
    have hne : f a ≠ f b := dist_pos.mp (hd ▸ hΔ)
    rw [← hd]
    exact gaussian_mechanism_approx_lower hσ hab hne h
  · intro h
    exact (gaussian_mechanism_approx hσ hΔ hf hε).mono (Curve.approx_mono le_rfl h)

end Mechanism

end DPLean
