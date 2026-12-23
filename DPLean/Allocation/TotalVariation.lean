import DPLean.Allocation.Defs
import DPLean.OneDirection.Dominate

/-!
# Balls-in-bins is strictly worse than Poisson sampling at `ε = 0`

Chua, Ghazi, Harrison, Leeman, Kamath, Kumar, Manurangsi, Sinha and Zhang, *Balls-and-Bins Sampling for DP-SGD*, AISTATS 2025
(arXiv 2412.16802), show that the curve of balls-in-bins is not always below the curve of Poisson sampling, and leave open whether
this occurs at some `ε ≥ 0` for all parameters. Here: it occurs at `ε = 0` for each `σ > 0` and each `T ≥ 2` (`tv_poisson_lt`), and so on
an interval `[0, ε₀]` (`exists_interval_poisson_lt`).

Proof: let `A` be the set where the likelihood ratio of Poisson sampling is larger than `1`. Its complement is convex and
symmetric under permutations. So a second hit on the same step moves more mass into `A` than a hit on a new step.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Gaussian mass of symmetric intervals -/

/-- The density of a shifted Gaussian with respect to the centred one. -/
private lemma gaussianReal_density {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) : gaussianReal m v = (gaussianReal 0 v).withDensity
    fun y => ENNReal.ofReal (Real.exp (m * y / v - m ^ 2 / (2 * v))) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma integrable_gauss_ratio (v : ℝ≥0) (m : ℝ) :
    Integrable (fun y : ℝ => Real.exp (m * y / v - m ^ 2 / (2 * v))) (gaussianReal 0 v) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (m / v)).mul_const
    (Real.exp (-(m ^ 2 / (2 * v))))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add]; congr 1; ring

/-- The mass of a symmetric set under a shifted Gaussian, as an integral against the centred one. -/
private lemma gauss_sym_real {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hs : ∀ y ∈ A, -y ∈ A) :
    Integrable (fun y : ℝ => Real.exp (-(m ^ 2 / (2 * v))) * Real.cosh (m * y / v)) (gaussianReal 0 v) ∧
    (gaussianReal m v).real A
      = ∫ y in A, Real.exp (-(m ^ 2 / (2 * v))) * Real.cosh (m * y / v) ∂(gaussianReal 0 v) := by
  have dens := gaussianReal_density hv
  have hint := integrable_gauss_ratio v
  have hreal : ∀ m : ℝ, (gaussianReal m v).real A
      = ∫ y in A, Real.exp (m * y / v - m ^ 2 / (2 * v)) ∂(gaussianReal 0 v) := by
    intro m
    rw [measureReal_def, dens m, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal (hint m).restrict (ae_of_all _ fun y => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun y => (Real.exp_pos _).le)]
  have hneg : (gaussianReal (-m) v).real A = (gaussianReal m v).real A := by
    rw [← gaussianReal_map_neg, map_measureReal_apply (by fun_prop) hA]
    congr 1
    ext y
    exact ⟨fun h => by simpa using hs _ h, fun h => hs _ h⟩
  have hcosh : ∀ y : ℝ, Real.exp (-(m ^ 2 / (2 * v))) * Real.cosh (m * y / v)
      = (1 / 2) * Real.exp (m * y / v - m ^ 2 / (2 * v))
        + (1 / 2) * Real.exp (-m * y / v - (-m) ^ 2 / (2 * v)) := by
    intro y
    rw [Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    have : -m * y / v = -(m * y / v) := by ring
    rw [this, neg_sq]; ring
  simp_rw [hcosh]
  refine ⟨((hint m).const_mul _).add ((hint (-m)).const_mul _), ?_⟩
  rw [integral_add ((hint m).const_mul _).restrict ((hint (-m)).const_mul _).restrict,
    integral_const_mul, integral_const_mul, ← hreal, ← hreal, hneg]
  ring

private lemma cosh_mono_abs {m v : ℝ} (hv : 0 < v) {y z : ℝ} (h : |y| ≤ |z|) :
    Real.cosh (m * y / v) ≤ Real.cosh (m * z / v) := by
  rw [Real.cosh_le_cosh, abs_div, abs_div, abs_mul, abs_mul]
  gcongr

/-- A one-dimensional Gaussian gives a symmetric interval the largest mass if it is centred. -/
private lemma gauss_sym_le {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hs : ∀ y ∈ A, ∀ z, |z| ≤ |y| → z ∈ A) :
    (gaussianReal m v) A ≤ (gaussianReal 0 v) A := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.2 hv).symm
  obtain ⟨hint, hreal⟩ := gauss_sym_real hv m hA fun y hy => hs y hy _ (abs_neg y).le
  obtain ⟨-, huniv⟩ := gauss_sym_real hv m MeasurableSet.univ fun y _ => Set.mem_univ _
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def]
  set f := fun y : ℝ => Real.exp (-(m ^ 2 / (2 * v))) * Real.cosh (m * y / v) with hf
  have hmono : ∀ y z : ℝ, |y| ≤ |z| → f y ≤ f z := fun y z h =>
    mul_le_mul_of_nonneg_left (cosh_mono_abs hvpos h) (Real.exp_pos _).le
  by_cases h : ∀ y ∈ A, f y ≤ 1
  · rw [hreal]
    calc ∫ y in A, f y ∂(gaussianReal 0 v) ≤ ∫ y in A, (1 : ℝ) ∂(gaussianReal 0 v) :=
          setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn hA h
      _ = _ := by simp
  · push Not at h
    obtain ⟨y₀, hy₀, h1⟩ := h
    have hc : ∀ z ∈ Aᶜ, 1 ≤ f z := fun z hz => h1.le.trans <| hmono _ _ <| by
      by_contra hlt
      exact hz (hs y₀ hy₀ z (not_le.1 hlt).le)
    have h2 : (gaussianReal 0 v).real Aᶜ ≤ ∫ y in Aᶜ, f y ∂(gaussianReal 0 v) := by
      calc _ = ∫ y in Aᶜ, (1 : ℝ) ∂(gaussianReal 0 v) := by simp
        _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hA.compl hc
    have h3 := integral_add_compl hA hint
    rw [setIntegral_univ] at huniv
    rw [← huniv, ← hreal] at h3
    have h4 := probReal_add_probReal_compl (μ := gaussianReal 0 v) hA
    have h5 : (gaussianReal m v).real Set.univ = 1 := by simp
    linarith

private lemma setIntegral_lt_of_lt_on {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {A B : Set Ω}
    (hf : Integrable f μ) (hg : Integrable g μ) (hA : MeasurableSet A) (hBA : B ⊆ A) (hB : μ B ≠ 0)
    (hle : ∀ x ∈ A, f x ≤ g x) (hlt : ∀ x ∈ B, f x < g x) : ∫ x in A, f x ∂μ < ∫ x in A, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg.integrableOn hf.integrableOn]
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hA).2 (ae_of_all _ fun x hx => by simpa using hle x hx)) (hg.sub hf).integrableOn).2 ?_
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hB) ?_
  rw [← Measure.restrict_eq_self μ hBA]
  exact measure_mono fun x hx => (sub_pos.2 (hlt x hx)).ne'

private lemma isOpenPos_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : (gaussianReal m v).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure

/-- The strict form: the interval is not the line and has an interior. -/
private lemma gauss_sym_lt {v : ℝ≥0} (hv : v ≠ 0) {m : ℝ} (hm : m ≠ 0) {A : Set ℝ} (hA : MeasurableSet A)
    (hs : ∀ y ∈ A, ∀ z, |z| ≤ |y| → z ∈ A) (h0 : A ∈ nhds 0) (h1 : A ≠ Set.univ) :
    (gaussianReal m v) A < (gaussianReal 0 v) A := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (NNReal.coe_ne_zero.2 hv).symm
  have := isOpenPos_gaussianReal 0 hv
  obtain ⟨hint, hreal⟩ := gauss_sym_real hv m hA fun y hy => hs y hy _ (abs_neg y).le
  obtain ⟨-, huniv⟩ := gauss_sym_real hv m MeasurableSet.univ fun y _ => Set.mem_univ _
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def]
  set f := fun y : ℝ => Real.exp (-(m ^ 2 / (2 * v))) * Real.cosh (m * y / v) with hf
  have hmono : ∀ y z : ℝ, |y| ≤ |z| → f y ≤ f z := fun y z h =>
    mul_le_mul_of_nonneg_left (cosh_mono_abs hvpos h) (Real.exp_pos _).le
  by_cases h : ∀ y ∈ A, f y ≤ 1
  · have hfc : Continuous f := by simp only [hf]; fun_prop
    have hf0 : f 0 < 1 := by
      have : 0 < m ^ 2 / (2 * (v : ℝ)) := by positivity
      simpa [hf] using this
    have hB : A ∩ {y | f y < 1} ∈ nhds (0 : ℝ) :=
      Filter.inter_mem h0 (hfc.continuousAt.eventually_lt continuousAt_const hf0)
    rw [hreal]
    calc ∫ y in A, f y ∂(gaussianReal 0 v) < ∫ y in A, (1 : ℝ) ∂(gaussianReal 0 v) :=
          setIntegral_lt_of_lt_on hint (integrable_const _) hA Set.inter_subset_left
            (Measure.measure_pos_of_mem_nhds _ hB).ne' h fun x hx => hx.2
      _ = _ := by simp
  · push Not at h
    obtain ⟨y₀, hy₀, h2⟩ := h
    have hc : ∀ z ∈ Aᶜ, 1 < f z := fun z hz => h2.trans_le <| hmono _ _ <| by
      by_contra hlt
      exact hz (hs y₀ hy₀ z (not_le.1 hlt).le)
    obtain ⟨z₀, hz₀⟩ := (Set.ne_univ_iff_exists_notMem A).1 h1
    have hpos : (gaussianReal 0 v) Aᶜ ≠ 0 := by
      have hsub : Set.Ioi |z₀| ⊆ Aᶜ := fun z hz hzA => hz₀ (hs z hzA z₀ ((Set.mem_Ioi.1 hz).le.trans (le_abs_self z)))
      exact fun h => (isOpen_Ioi.measure_pos (gaussianReal 0 v) Set.nonempty_Ioi).ne' (measure_mono_null hsub h)
    have h2 : (gaussianReal 0 v).real Aᶜ < ∫ y in Aᶜ, f y ∂(gaussianReal 0 v) := by
      calc _ = ∫ y in Aᶜ, (1 : ℝ) ∂(gaussianReal 0 v) := by simp
        _ < _ := setIntegral_lt_of_lt_on (integrable_const _) hint hA.compl subset_rfl hpos
            (fun x hx => (hc x hx).le) hc
    have h3 := integral_add_compl hA hint
    rw [setIntegral_univ] at huniv
    rw [← huniv, ← hreal] at h3
    have h4 := probReal_add_probReal_compl (μ := gaussianReal 0 v) hA
    have h5 : (gaussianReal m v).real Set.univ = 1 := by simp
    linarith

/-- Two independent Gaussians `u`, `w` with the variance `v`: `u + w` and `u - w` are independent. -/
private lemma gauss_sum_diff (a b : ℝ) (v : ℝ≥0) :
    ((gaussianReal a v).prod (gaussianReal b v)).map (fun p => (p.1 + p.2, p.1 - p.2))
      = (gaussianReal (a + b) (2 * v)).prod (gaussianReal (a - b) (2 * v)) := by
  set γ := gaussianReal 0 (2 * v) with hγ
  set c : ℝ := √2 / 2 with hc
  have hc2 : c ^ 2 * 2 = 1 := by
    rw [hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : ∀ m : ℝ, gaussianReal m v = γ.map fun x => c * x + m := by
    intro m
    have : (fun x : ℝ => c * x + m) = (fun x => x + m) ∘ fun x => c * x := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), hγ, gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; push_cast; linear_combination (-(v : ℝ)) * hc2
  have h2 : ∀ m : ℝ, gaussianReal m (2 * v) = γ.map fun x => x + m := by
    intro m; rw [hγ, gaussianReal_map_add_const, zero_add]
  have hrot : (γ.prod γ).map (fun p => (c * p.1 + c * p.2, c * p.1 - c * p.2)) = γ.prod γ := by
    have h := IsGaussian.map_rotation_eq_self (μ := γ) (by simp [hγ]) (Real.pi / 4)
    conv_lhs at h => rw [← Measure.prod_swap, Measure.map_map (by fun_prop) (by fun_prop)]
    rw [← h]
    congr 1
    · ext p <;> simp [ContinuousLinearMap.rotation_apply, hc] <;> ring
  rw [h1 a, h1 b, h2, h2, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← hrot, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext p <;> simp <;> ring

/-! ### Two coordinates in the directions `e_i + e_l` and `e_i - e_l` -/

/-- New independent values for two coordinates. -/
private lemma pi_map_update_two {μ μ' : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    [∀ j, IsProbabilityMeasure (μ' j)] {i l : ι} (hil : i ≠ l) (h : ∀ j, j ≠ i → j ≠ l → μ' j = μ j) :
    ((Measure.pi μ).prod ((μ' i).prod (μ' l))).map
      (fun p => Function.update (Function.update p.1 i p.2.1) l p.2.2) = Measure.pi μ' := by
  have hmeas : Measurable fun p : (ι → ℝ) × (ℝ × ℝ) =>
      Function.update (Function.update p.1 i p.2.1) l p.2.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    simp only [Function.update_apply]
    split_ifs <;> fun_prop
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hset : (fun p : (ι → ℝ) × (ℝ × ℝ) => Function.update (Function.update p.1 i p.2.1) l p.2.2) ⁻¹'
      (Set.univ.pi t) = (Set.univ.pi fun j => if j = i ∨ j = l then Set.univ else t j) ×ˢ (t i ×ˢ t l) := by
    ext ⟨x, a, b⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Function.update_apply]
    constructor
    · intro H
      refine ⟨fun j => ?_, by simpa [hil] using H i, by simpa using H l⟩
      by_cases hj : j = i ∨ j = l
      · simp [hj]
      · have := H j
        push Not at hj
        simpa [hj.1, hj.2] using this
    · rintro ⟨H, ha, hb⟩ j
      by_cases hjl : j = l
      · subst hjl; simpa using hb
      · by_cases hji : j = i
        · subst hji; simpa [hjl] using ha
        · simpa [hjl, hji] using H j
  rw [hset, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase univ (fun j => μ' j (t j)) (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) (fun j => μ' j (t j)) (mem_erase.2 ⟨hil.symm, mem_univ l⟩),
    ← Finset.mul_prod_erase univ _ (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hil.symm, mem_univ l⟩)]
  simp only [true_or, or_true, ite_true, measure_univ, one_mul]
  rw [mul_comm, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [mem_erase, mem_univ, and_true] at hj
  rw [ite_eq_right (by tauto), h j hj.2 hj.1]

/-- The section of `K` in the direction `e_i - e_l`. -/
private def diagSection (K : Set (ι → ℝ)) (i l : ι) (p : (ι → ℝ) × ℝ) : Set ℝ :=
  {w | Function.update (Function.update p.1 i (p.2 + w)) l (p.2 - w) ∈ K}

omit [Fintype ι] in
private lemma measurable_diag (i l : ι) : Measurable fun p : ((ι → ℝ) × ℝ) × ℝ =>
    Function.update (Function.update p.1.1 i (p.1.2 + p.2)) l (p.1.2 - p.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  simp only [Function.update_apply]
  split_ifs <;> fun_prop

/-- Fubini in the coordinates `(x_i + x_l) / 2` and `(x_i - x_l) / 2`. -/
private lemma pi_gauss_eq_lintegral_section {σ : ℝ≥0} {K : Set (ι → ℝ)} (hKm : MeasurableSet K) {i l : ι}
    (hil : i ≠ l) (m m' : ι → ℝ) (h : ∀ j, j ≠ i → j ≠ l → m' j = m j) :
    (Measure.pi fun j => gaussianReal (m' j) (σ ^ 2)) K
      = ∫⁻ p, gaussianReal ((m' i - m' l) / 2) (σ ^ 2 / 2) (diagSection K i l p)
          ∂((Measure.pi fun j => gaussianReal (m j) (σ ^ 2)).prod
            (gaussianReal ((m' i + m' l) / 2) (σ ^ 2 / 2))) := by
  have h2 : 2 * (σ ^ 2 / 2) = σ ^ 2 := mul_div_cancel₀ _ two_ne_zero
  have hT := gauss_sum_diff ((m' i + m' l) / 2) ((m' i - m' l) / 2) (σ ^ 2 / 2)
  rw [h2, show (m' i + m' l) / 2 + (m' i - m' l) / 2 = m' i by ring,
    show (m' i + m' l) / 2 - (m' i - m' l) / 2 = m' l by ring] at hT
  have hmeas : Measurable fun p : (ι → ℝ) × (ℝ × ℝ) =>
      Function.update (Function.update p.1 i p.2.1) l p.2.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    simp only [Function.update_apply]
    split_ifs <;> fun_prop
  have h3 := pi_map_update_two (μ := fun j => gaussianReal (m j) (σ ^ 2))
    (μ' := fun j => gaussianReal (m' j) (σ ^ 2)) hil fun j hi hl => by rw [h j hi hl]
  rw [← hT] at h3
  have hid : ∀ μ : Measure (ι → ℝ), μ = μ.map id := fun μ => Measure.map_id.symm
  rw [hid (Measure.pi fun j => gaussianReal (m j) (σ ^ 2)),
    Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_map hmeas (by fun_prop),
    ← (measurePreserving_prodAssoc _ _ _).map_eq, Measure.map_map (by fun_prop) (by fun_prop)] at h3
  rw [← h3]
  exact (Measure.map_apply (measurable_diag i l) hKm).trans (Measure.prod_apply (measurable_diag i l hKm))

omit [Fintype ι] in
private lemma diagSection_symm {K : Set (ι → ℝ)} (hK : Convex ℝ K) {i l : ι} (hil : i ≠ l)
    (hsymm : ∀ x ∈ K, (fun j => x (Equiv.swap i l j)) ∈ K) (p : (ι → ℝ) × ℝ) :
    ∀ y ∈ diagSection K i l p, ∀ z, |z| ≤ |y| → z ∈ diagSection K i l p := by
  intro y hy z hz
  have hneg : -y ∈ diagSection K i l p := by
    have h := hsymm _ hy
    simp only [diagSection, Set.mem_ofPred_eq]
    convert h using 1
    ext j
    by_cases hjl : j = l
    · subst hjl; simp [hil]
    · by_cases hji : j = i
      · subst hji; simp [hjl]; ring
      · simp [Equiv.swap_apply_of_ne_of_ne hji hjl, hji, hjl]
  rcases eq_or_ne y 0 with rfl | hy0
  · have : z = 0 := by simpa using hz
    rwa [this]
  have habs := abs_le.1 (by rw [abs_div]; exact div_le_one_of_le₀ hz (abs_nonneg _) : |z / y| ≤ 1)
  have h := hK hy hneg (a := (1 + z / y) / 2) (b := (1 - z / y) / 2) (by linarith) (by linarith) (by ring)
  simp only [diagSection, Set.mem_ofPred_eq]
  convert h using 1
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_apply]
  split_ifs
  · field_simp; ring
  · field_simp; ring
  · ring

omit [Fintype ι] in
private lemma measurableSet_diagSection {K : Set (ι → ℝ)} (hKm : MeasurableSet K) (i l : ι) (p : (ι → ℝ) × ℝ) :
    MeasurableSet (diagSection K i l p) :=
  measurable_prodMk_left (measurable_diag i l hKm)

/-- The logarithm of the Poisson likelihood ratio, as a function of the output, for `0 ≤ q ≤ 1` and `σ > 0`. -/
noncomputable def poissonLogLR (q : ℝ) (σ : ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∑ i, Real.log (1 - q + q * Real.exp (x i / σ ^ 2 - 1 / (2 * σ ^ 2)))

private lemma mix_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : ℝ) : 0 < 1 - q + q * Real.exp y := by
  rcases hq0.eq_or_lt with rfl | h
  · simp
  · have := mul_pos h (Real.exp_pos y)
    linarith

/-- `y ↦ log (1 - q + q e^y)` is convex. -/
private lemma log_mix_convex {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.log (1 - q + q * Real.exp (a * x + b * y))
      ≤ a * Real.log (1 - q + q * Real.exp x) + b * Real.log (1 - q + q * Real.exp y) := by
  have hA := mix_pos hq0 hq1 x
  have hB := mix_pos hq0 hq1 y
  set u := 1 - q + q * Real.exp x with hu
  set v := 1 - q + q * Real.exp y with hv
  set A := Real.log u with hAdef
  set B := Real.log v with hBdef
  have key : ∀ s t : ℝ, Real.exp (a * s + b * t) * Real.exp (-(a * A + b * B))
      ≤ a / u * Real.exp s + b / v * Real.exp t := by
    intro s t
    have h := convexOn_exp.2 (Set.mem_univ (s - A)) (Set.mem_univ (t - B)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [Real.exp_sub, Real.exp_sub, hAdef, hBdef, Real.exp_log hA, Real.exp_log hB] at h
    rw [← Real.exp_add, hAdef, hBdef]
    calc _ = _ := by congr 1; ring
      _ ≤ _ := h
      _ = _ := by ring
  have h0 := key 0 0
  simp only [mul_zero, add_zero, Real.exp_zero, one_mul, mul_one] at h0
  have h1 := key x y
  have hle : (1 - q + q * Real.exp (a * x + b * y)) * Real.exp (-(a * A + b * B)) ≤ 1 := by
    calc _ = (1 - q) * Real.exp (-(a * A + b * B))
          + q * (Real.exp (a * x + b * y) * Real.exp (-(a * A + b * B))) := by ring
      _ ≤ (1 - q) * (a / u + b / v) + q * (a / u * Real.exp x + b / v * Real.exp y) := by
          gcongr
      _ = a / u * u + b / v * v := by rw [hu, hv]; ring
      _ = 1 := by rw [div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hB.ne', hab]
  rw [Real.log_le_iff_le_exp (mix_pos hq0 hq1 _)]
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hle

omit [DecidableEq ι] in
private lemma convex_poissonLogLR_le' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : ℝ≥0) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | poissonLogLR q σ x ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  calc poissonLogLR q σ (a • x + b • y)
      ≤ ∑ i, (a * Real.log (1 - q + q * Real.exp (x i / σ ^ 2 - 1 / (2 * σ ^ 2)))
          + b * Real.log (1 - q + q * Real.exp (y i / σ ^ 2 - 1 / (2 * σ ^ 2)))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (a • x + b • y) i / (σ : ℝ) ^ 2 - 1 / (2 * σ ^ 2)
            = a * (x i / σ ^ 2 - 1 / (2 * σ ^ 2)) + b * (y i / σ ^ 2 - 1 / (2 * σ ^ 2)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (1 / (2 * (σ : ℝ) ^ 2)) * hab
        rw [h]
        exact log_mix_convex hq0 hq1 _ _ ha hb hab
    _ = a * poissonLogLR q σ x + b * poissonLogLR q σ y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    _ ≤ a * c + b * c := by gcongr
    _ = c := by rw [← add_mul, hab, one_mul]

set_option linter.unusedSectionVars false in
/-- Each sublevel set of the logarithm of the Poisson ratio is convex. -/
theorem convex_poissonLogLR_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (σ : ℝ≥0) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | poissonLogLR q σ x ≤ c} :=
  convex_poissonLogLR_le' hq0 hq1.le σ c

omit [DecidableEq ι] in
private lemma continuous_poissonLogLR {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : ℝ≥0) :
    Continuous (poissonLogLR q σ : (ι → ℝ) → ℝ) := by
  unfold poissonLogLR
  exact continuous_finsetSum _ fun i _ => Continuous.log (by fun_prop) fun x => (mix_pos hq0 hq1 _).ne'

private lemma poissonLogLR_swap (q : ℝ) (σ : ℝ≥0) (i l : ι) (x : ι → ℝ) :
    poissonLogLR q σ (fun j => x (Equiv.swap i l j)) = poissonLogLR q σ x :=
  Equiv.sum_comp (Equiv.swap i l) fun j => Real.log (1 - q + q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2)))

/-- **Reflection step.** Let `K` be convex, measurable and symmetric under the swap of `i` and `l`. Then the mean with the entries
`(1, 1)` gives `K` at least the mass of the mean with the entries `(2, 0)`. -/
theorem swap_mass_le {σ : ℝ≥0} (hσ : σ ≠ 0) {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) {i l : ι} (hil : i ≠ l)
    (hsymm : ∀ x ∈ K, (fun j => x (Equiv.swap i l j)) ∈ K) (m : ι → ℝ) (hi : m i = 1) (hl : m l = 0) :
    (Measure.pi fun j => gaussianReal (m j + (Pi.single i 1 : ι → ℝ) j) (σ ^ 2)) K
      ≤ (Measure.pi fun j => gaussianReal (m j + (Pi.single l 1 : ι → ℝ) j) (σ ^ 2)) K := by
  have hv : σ ^ 2 / 2 ≠ 0 := by positivity
  rw [pi_gauss_eq_lintegral_section hKm hil m (fun j => m j + (Pi.single i 1 : ι → ℝ) j)
      fun j hji hjl => by simp [hji],
    pi_gauss_eq_lintegral_section hKm hil m (fun j => m j + (Pi.single l 1 : ι → ℝ) j)
      fun j hji hjl => by simp [hjl]]
  simp only [hi, hl, Pi.single_eq_same, Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hil.symm, add_zero, zero_add,
    sub_self, zero_div, sub_zero]
  exact lintegral_mono fun p => gauss_sym_le hv _ (measurableSet_diagSection hKm i l p)
    (diagSection_symm hK hil hsymm p)

/-- The strict form of the reflection step, for a set with an interior that contains no line in the direction `e_i - e_l`. -/
private lemma swap_mass_lt {σ : ℝ≥0} (hσ : σ ≠ 0) {K U : Set (ι → ℝ)} (hK : Convex ℝ K) (hKm : MeasurableSet K) {i l : ι}
    (hil : i ≠ l) (hsymm : ∀ x ∈ K, (fun j => x (Equiv.swap i l j)) ∈ K) (hU : IsOpen U) (hUK : U ⊆ K) (h0 : 0 ∈ U)
    (hub : ∀ p, diagSection K i l p ≠ Set.univ) (m : ι → ℝ) (hi : m i = 1) (hl : m l = 0) :
    (Measure.pi fun j => gaussianReal (m j + (Pi.single i 1 : ι → ℝ) j) (σ ^ 2)) K
      < (Measure.pi fun j => gaussianReal (m j + (Pi.single l 1 : ι → ℝ) j) (σ ^ 2)) K := by
  have hv : σ ^ 2 / 2 ≠ 0 := by positivity
  have hs2 : σ ^ 2 ≠ 0 := by positivity
  have hfin : (Measure.pi fun j => gaussianReal (m j + (Pi.single i 1 : ι → ℝ) j) (σ ^ 2)) K ≠ ∞ := measure_ne_top _ _
  rw [pi_gauss_eq_lintegral_section hKm hil m (fun j => m j + (Pi.single i 1 : ι → ℝ) j)
      fun j hji hjl => by simp [hji]] at hfin ⊢
  rw [pi_gauss_eq_lintegral_section hKm hil m (fun j => m j + (Pi.single l 1 : ι → ℝ) j)
      fun j hji hjl => by simp [hjl]]
  simp only [hi, hl, Pi.single_eq_same, Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hil.symm, add_zero, zero_add,
    sub_self, zero_div, sub_zero] at hfin ⊢
  have hc : Continuous fun p : ((ι → ℝ) × ℝ) × ℝ =>
      Function.update (Function.update p.1.1 i (p.1.2 + p.2)) l (p.1.2 - p.2) := by fun_prop
  have hc0 : Continuous fun p : (ι → ℝ) × ℝ => (p, (0 : ℝ)) := by fun_prop
  -- the sections through `U` have an interior
  have hVo : IsOpen {p : (ι → ℝ) × ℝ | (0 : ℝ) ∈ diagSection U i l p} := hU.preimage (hc.comp hc0)
  have hV0 : (0 : (ι → ℝ) × ℝ) ∈ {p : (ι → ℝ) × ℝ | (0 : ℝ) ∈ diagSection U i l p} := by
    simp only [diagSection, Set.mem_ofPred_eq]
    convert h0 using 1
    ext j
    simp [Function.update_apply]
  have := fun j => isOpenPos_gaussianReal (m j) hs2
  have := isOpenPos_gaussianReal ((1 + 1) / 2) hv
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on ?_ hfin (ae_of_all _ fun p =>
    gauss_sym_le hv _ (measurableSet_diagSection hKm i l p) (diagSection_symm hK hil hsymm p))
    (hVo.measure_pos _ ⟨0, hV0⟩).ne' (ae_of_all _ fun p hp => ?_)
  · exact (measurable_measure_prodMk_left (measurable_diag i l hKm)).aemeasurable
  · refine gauss_sym_lt hv (by norm_num) (measurableSet_diagSection hKm i l p) (diagSection_symm hK hil hsymm p) ?_ (hub p)
    have ho : IsOpen (diagSection U i l p) := hU.preimage (hc.comp (by fun_prop : Continuous fun w : ℝ => (p, w)))
    exact Filter.mem_of_superset (ho.mem_nhds hp) fun w hw => hUK hw

/-! ### The laws of the samplers -/

/-- The mean of the noise if the example takes part in the steps `S`. -/
private def ind (S : Finset ι) (j : ι) : ℝ := if j ∈ S then 1 else 0

/-- The mass of `A` under Gaussian noise with the mean `m`. -/
private noncomputable def gmass (σ : ℝ≥0) (A : Set (ι → ℝ)) (m : ι → ℝ) : ℝ :=
  (Measure.pi fun j => gaussianReal (m j) (σ ^ 2)).real A

private lemma samplerLaw_apply (σ : ℝ≥0) (π : Finset ι → ℝ) (B : Set (ι → ℝ)) :
    samplerLaw (1 : Matrix ι ι ℝ) σ π B
      = ∑ S, ENNReal.ofReal (π S) * (Measure.pi fun j => gaussianReal (ind S j) (σ ^ 2)) B := by
  simp [samplerLaw, Matrix.one_apply, ind]

private lemma samplerLaw_ne_top (σ : ℝ≥0) (π : Finset ι → ℝ) (B : Set (ι → ℝ)) :
    samplerLaw (1 : Matrix ι ι ℝ) σ π B ≠ ∞ := by
  rw [samplerLaw_apply]
  exact ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private lemma samplerLaw_real (σ : ℝ≥0) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (B : Set (ι → ℝ)) :
    (samplerLaw (1 : Matrix ι ι ℝ) σ π).real B = ∑ S, π S * gmass σ B (ind S) := by
  rw [measureReal_def, samplerLaw_apply,
    ENNReal.toReal_sum fun S _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ S)]; rfl

omit [Fintype ι] in
private lemma ind_singleton (i : ι) : ind {i} = (Pi.single i 1 : ι → ℝ) := by
  ext j; simp [ind, Pi.single_apply]

omit [Fintype ι] in
private lemma ind_insert {S : Finset ι} {i : ι} (hi : i ∉ S) :
    ind (insert i S) = fun j => ind S j + (Pi.single i 1 : ι → ℝ) j := by
  ext j
  by_cases h : j = i
  · subst h; simp [ind, hi]
  · simp [ind, h]

/-- Balls-in-bins is the mean over one step. -/
private lemma ballsInBins_real (σ : ℝ≥0) (B : Set (ι → ℝ)) :
    (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)).real B
      = (Fintype.card ι : ℝ)⁻¹ * ∑ i, gmass σ B (Pi.single i 1) := by
  have h0 : ∀ S : Finset ι, 0 ≤ uniformSampler ι 1 S := fun S => by
    unfold uniformSampler; split_ifs <;> positivity
  rw [samplerLaw_real σ h0, Finset.mul_sum]
  simp only [uniformSampler, Nat.choose_one_right, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by simp [ind_singleton]

/-- The mass does not change under a swap of two coordinates. -/
private lemma gmass_swap (σ : ℝ≥0) {A : Set (ι → ℝ)} (hA : MeasurableSet A) (i l : ι)
    (hs : ∀ x, (fun j => x (Equiv.swap i l j)) ∈ A ↔ x ∈ A) (m : ι → ℝ) :
    gmass σ A (fun j => m (Equiv.swap i l j)) = gmass σ A m := by
  have hmeas : Measurable fun (x : ι → ℝ) j => x (Equiv.swap i l j) := by fun_prop
  have h : (Measure.pi fun j => gaussianReal (m (Equiv.swap i l j)) (σ ^ 2))
      = (Measure.pi fun j => gaussianReal (m j) (σ ^ 2)).map fun x j => x (Equiv.swap i l j) := by
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
    have : (fun (x : ι → ℝ) j => x (Equiv.swap i l j)) ⁻¹' (Set.univ.pi t)
        = Set.univ.pi fun j => t (Equiv.swap i l j) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun H j => by simpa using H (Equiv.swap i l j), fun H j => by simpa using H (Equiv.swap i l j)⟩
    rw [this, Measure.pi_pi, ← Equiv.prod_comp (Equiv.swap i l)]
    simp
  rw [gmass, h, map_measureReal_apply hmeas hA]
  congr 1
  ext x
  exact hs x

omit [DecidableEq ι] in
/-- A shift of the mean is a shift of the set. -/
private lemma gmass_add (σ : ℝ≥0) {A : Set (ι → ℝ)} (hA : MeasurableSet A) (m m' : ι → ℝ) :
    gmass σ A (fun j => m j + m' j) = gmass σ {x | (fun j => m j + x j) ∈ A} m' := by
  have h := Measure.pi_map_pi (μ := fun j => gaussianReal (m' j) (σ ^ 2)) (f := fun j x => m j + x)
    fun j => by fun_prop
  simp only [gaussianReal_map_const_add] at h
  rw [gmass, gmass]
  simp_rw [add_comm (m _) (m' _)]
  rw [← h, map_measureReal_apply (by fun_prop) hA]
  rfl

private lemma hockeyStick_ne_top (σ : ℝ≥0) (ε : ℝ) (π : Finset ι → ℝ) (N : Measure (ι → ℝ)) :
    hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ π) N ≠ ∞ := by
  refine ne_top_of_le_ne_top (samplerLaw_ne_top σ π Set.univ) ?_
  exact iSup₂_le fun S _ => tsub_le_self.trans (measure_mono (Set.subset_univ S))

/-- One more step, at a uniform position, adds at most the total variation of balls-in-bins. -/
private lemma sum_gmass_add_single_le [Nonempty ι] (σ : ℝ≥0) {A : Set (ι → ℝ)} (hA : MeasurableSet A) (m : ι → ℝ) :
    ∑ i, gmass σ A (fun j => m j + (Pi.single i 1 : ι → ℝ) j)
      ≤ Fintype.card ι * (gmass σ A m
        + (hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ)).toReal) := by
  set B : Set (ι → ℝ) := {x | (fun j => m j + x j) ∈ A} with hB
  have hBm : MeasurableSet B := (by fun_prop : Measurable fun (x : ι → ℝ) j => m j + x j) hA
  have hN : (noisePi fun _ : ι => σ) B ≠ ∞ := by unfold noisePi; exact measure_ne_top _ _
  have hH := hockeyStick_ne_top σ 0 (uniformSampler ι 1) (noisePi fun _ => σ)
  have h := apply_le_hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) hBm
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.toReal_le_toReal (samplerLaw_ne_top _ _ _) (ENNReal.add_ne_top.2 ⟨hN, hH⟩),
    ENNReal.toReal_add hN hH, ← measureReal_def, ballsInBins_real] at h
  have h0 : gmass σ A m = ((noisePi fun _ : ι => σ) B).toReal := by
    have := gmass_add σ hA m 0
    simp only [Pi.zero_apply, add_zero] at this
    rw [this]; rfl
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp_rw [gmass_add σ hA m]
  rw [h0]
  rwa [inv_mul_le_iff₀ hT] at h

section Core

variable [Nonempty ι] {σ : ℝ≥0} {A : Set (ι → ℝ)}

omit [Nonempty ι] in
/-- A hit on a new step gives at most the mass of a hit on any step. -/
private lemma gmass_insert_le (hσ : σ ≠ 0) (hA : MeasurableSet A) (hK : Convex ℝ Aᶜ)
    (hs : ∀ i l x, (fun j => x (Equiv.swap i l j)) ∈ A ↔ x ∈ A) {S : Finset ι} {l : ι} (hl : l ∉ S) (i : ι) :
    gmass σ A (ind (insert l S)) ≤ gmass σ A (fun j => ind S j + (Pi.single i 1 : ι → ℝ) j) := by
  by_cases hi : i ∈ S
  · have hil : i ≠ l := fun h => hl (h ▸ hi)
    have h := swap_mass_le hσ hK hA.compl hil (fun x hx => fun h => hx ((hs i l x).1 h)) (ind S)
      (by simp [ind, hi]) (by simp [ind, hl])
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h
    rw [ind_insert hl, gmass, gmass]
    linarith
  · refine le_of_eq ?_
    rw [← ind_insert hi, ← gmass_swap σ hA i l (hs i l) (ind (insert i S))]
    congr 1
    ext j
    by_cases hjl : j = l
    · subst hjl; simp [ind]
    · by_cases hji : j = i
      · subst hji
        by_cases h : j = l <;> simp [ind, hi, hl, hjl, Ne.symm hjl]
      · simp [ind, Equiv.swap_apply_of_ne_of_ne hji hjl, hji, hjl]

private lemma gmass_insert_step (hσ : σ ≠ 0) (hA : MeasurableSet A) (hK : Convex ℝ Aᶜ)
    (hs : ∀ i l x, (fun j => x (Equiv.swap i l j)) ∈ A ↔ x ∈ A) {S : Finset ι} {l : ι} (hl : l ∉ S) :
    gmass σ A (ind (insert l S)) ≤ gmass σ A (ind S)
      + (hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ)).toReal := by
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := sum_gmass_add_single_le σ hA (ind S)
  have h2 : ∑ _i : ι, gmass σ A (ind (insert l S)) ≤ _ := Finset.sum_le_sum fun i _ => gmass_insert_le hσ hA hK hs hl i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  exact le_of_mul_le_mul_left (h2.trans h1) hT

/-- The mass grows at most linearly in the number of the steps. -/
private lemma gmass_ind_le (hσ : σ ≠ 0) (hA : MeasurableSet A) (hK : Convex ℝ Aᶜ)
    (hs : ∀ i l x, (fun j => x (Equiv.swap i l j)) ∈ A ↔ x ∈ A) (S : Finset ι) :
    gmass σ A (ind S) ≤ gmass σ A 0 + #S *
      (hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ)).toReal := by
  induction S using Finset.induction_on with
  | empty =>
    have : ind (∅ : Finset ι) = 0 := by ext j; simp [ind]
    simp [this]
  | insert l S hl ih =>
    have h := gmass_insert_step hσ hA hK hs hl
    rw [Finset.card_insert_of_notMem hl]
    push_cast
    linarith

end Core

/-- The mean number of the steps under Poisson sampling. -/
private lemma poisson_mean_card (q : ℝ) :
    ∑ S : Finset ι, poissonSampler (fun _ => q) S * #S = q * Fintype.card ι := by
  rw [sum_poissonSampler_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- The density of Gaussian noise with a shift. -/
private lemma pi_gaussian_density {σ : ℝ≥0} (hσ : σ ≠ 0) (m : ι → ℝ) :
    (Measure.pi fun j => gaussianReal (m j) (σ ^ 2)) = (noisePi fun _ => σ).withDensity fun x =>
      ENNReal.ofReal (∏ j, Real.exp (m j * x j / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0)))) := by
  have hs2 : σ ^ 2 ≠ 0 := by positivity
  refine Measure.pi_eq fun t ht => ?_
  have hi : ∀ j, Integrable (fun x : ℝ => Real.exp (m j * x / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0))))
      ((gaussianReal 0 (σ ^ 2)).restrict (t j)) := fun j => (integrable_gauss_ratio _ _).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), noisePi, Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le),
    integral_fintype_prod_eq_prod (𝕜 := ℝ)
      (fun j x => Real.exp (m j * x / (σ ^ 2 : ℝ≥0) - m j ^ 2 / (2 * (σ ^ 2 : ℝ≥0)))),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_density hs2 (m j), withDensity_apply _ (ht j),
    ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ fun x => (Real.exp_pos _).le)]

/-- `exp (poissonLogLR)` is the density of Poisson sampling. -/
private lemma poisson_density {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => q)
      = (noisePi fun _ => σ).withDensity fun x => ENNReal.ofReal (Real.exp (poissonLogLR q σ x)) := by
  have hw : ∀ S : Finset ι, 0 ≤ poissonSampler (fun _ => q) S :=
    (isSampler_poisson (fun _ => hq0) fun _ => hq1).1
  ext B hB
  rw [samplerLaw_apply, withDensity_apply _ hB]
  simp_rw [pi_gaussian_density hσ, withDensity_apply _ hB]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : ∀ S : Finset ι, Measurable fun x : ι → ℝ => ENNReal.ofReal (poissonSampler (fun _ => q) S) *
      ENNReal.ofReal (∏ j, Real.exp (ind S j * x j / (σ ^ 2 : ℝ≥0) - ind S j ^ 2 / (2 * (σ ^ 2 : ℝ≥0)))) := by
    intro S
    generalize poissonSampler (fun _ => q) S = c
    generalize ind S = m
    fun_prop
  rw [← lintegral_finsetSum' _ fun S _ => (hm S).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp_rw [← ENNReal.ofReal_mul (hw _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun S _ =>
    mul_nonneg (hw S) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  congr 1
  have hexp : Real.exp (poissonLogLR q σ x)
      = ∏ j, (q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2)) + (1 - q)) := by
    rw [poissonLogLR, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.exp_log (mix_pos hq0 hq1 _), add_comm]
  rw [hexp, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [poissonSampler, ← Finset.prod_mul_prod_compl S fun j => Real.exp _, Finset.prod_mul_distrib,
    ← Finset.compl_eq_univ_sdiff]
  have h1 : ∏ j ∈ S, Real.exp (ind S j * x j / (σ ^ 2 : ℝ≥0) - ind S j ^ 2 / (2 * (σ ^ 2 : ℝ≥0)))
      = ∏ j ∈ S, Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2)) :=
    Finset.prod_congr rfl fun j hj => by simp [ind, hj]
  have h2 : ∏ j ∈ Sᶜ, Real.exp (ind S j * x j / (σ ^ 2 : ℝ≥0) - ind S j ^ 2 / (2 * (σ ^ 2 : ℝ≥0))) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [ind, Finset.mem_compl.1 hj]
  rw [h1, h2]
  ring

/-- The set where the Poisson ratio is larger than `1`. -/
private def posSet (ι : Type*) [Fintype ι] (q : ℝ) (σ : ℝ≥0) : Set (ι → ℝ) := {x | 0 < poissonLogLR q σ x}

omit [DecidableEq ι] in
private lemma posSet_compl (q : ℝ) (σ : ℝ≥0) : (posSet ι q σ)ᶜ = {x | poissonLogLR q σ x ≤ 0} := by
  ext x; simp [posSet]

omit [DecidableEq ι] in
private lemma measurableSet_posSet {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ : ℝ≥0) :
    MeasurableSet (posSet ι q σ) :=
  measurableSet_lt measurable_const (continuous_poissonLogLR hq0 hq1 σ).measurable

private lemma posSet_swap (q : ℝ) (σ : ℝ≥0) (i l : ι) (x : ι → ℝ) :
    (fun j => x (Equiv.swap i l j)) ∈ posSet ι q σ ↔ x ∈ posSet ι q σ := by
  simp only [posSet, Set.mem_ofPred_eq, poissonLogLR_swap]

/-- The total variation of Poisson sampling is reached on `posSet`. -/
private lemma hockeyStick_poisson_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    gmass σ (posSet ι q σ) 0 ≤ ∑ S, poissonSampler (fun _ => q) S * gmass σ (posSet ι q σ) (ind S) ∧
    hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => q)) (noisePi fun _ => σ)
      ≤ ENNReal.ofReal (∑ S, poissonSampler (fun _ => q) S * gmass σ (posSet ι q σ) (ind S)
        - gmass σ (posSet ι q σ) 0) := by
  have hw : ∀ S : Finset ι, 0 ≤ poissonSampler (fun _ => q) S :=
    (isSampler_poisson (fun _ => hq0) fun _ => hq1).1
  rw [← samplerLaw_real σ hw]
  set P := samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => q) with hP
  set N := noisePi fun _ : ι => σ with hN
  have hNf : ∀ B, N B ≠ ∞ := fun B => by rw [hN, noisePi]; exact measure_ne_top _ _
  have hPf : ∀ B, P B ≠ ∞ := samplerLaw_ne_top σ _
  have hmeas : Measurable fun x : ι → ℝ => ENNReal.ofReal (Real.exp (poissonLogLR q σ x)) :=
    ((continuous_poissonLogLR hq0 hq1 σ).measurable.exp).ennreal_ofReal
  have hset : {x : ι → ℝ | 1 * (fun _ => (1 : ℝ≥0∞)) x < 1 * ENNReal.ofReal (Real.exp (poissonLogLR q σ x))}
      = posSet ι q σ := by
    ext x; simp [posSet]
  have key : ∀ {B : Set (ι → ℝ)}, MeasurableSet B →
      P B + N (posSet ι q σ) ≤ N B + P (posSet ι q σ) := by
    intro B hB
    have h := neymanPearson_optimal (μ := N) hmeas (measurable_const (a := (1 : ℝ≥0∞))) 1 1 hB
    rw [hset, ← poisson_density hq0 hq1 hσ] at h
    simpa [withDensity_const] using h
  have hle : N (posSet ι q σ) ≤ P (posSet ι q σ) := by simpa using key MeasurableSet.empty
  have h0 : gmass σ (posSet ι q σ) 0 = N.real (posSet ι q σ) := rfl
  rw [h0]
  refine ⟨ENNReal.toReal_mono (hPf _) hle, ?_⟩
  rw [measureReal_def, measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hPf _),
    ENNReal.ofReal_toReal (hNf _)]
  refine iSup₂_le fun B hB => ?_
  rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, tsub_le_iff_right]
  have h := key hB
  rw [← ENNReal.add_le_add_iff_right (hNf (posSet ι q σ))]
  calc _ ≤ N B + P (posSet ι q σ) := h
    _ ≤ N B + (P (posSet ι q σ) - N (posSet ι q σ) + N (posSet ι q σ)) := by gcongr; exact le_tsub_add
    _ = _ := by ring

/-- **Total variation of Poisson sampling.** It is at most `q T` times the total variation of balls-in-bins. -/
theorem tv_poisson_le [Nonempty ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => q)) (noisePi fun _ => σ)
      ≤ ENNReal.ofReal (q * Fintype.card ι) *
        hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) := by
  obtain ⟨hw, hw1⟩ := isSampler_poisson (ι := ι) (fun _ => hq0) fun _ => hq1
  have hK : Convex ℝ (posSet ι q σ)ᶜ := by rw [posSet_compl]; exact convex_poissonLogLR_le' hq0 hq1 σ 0
  refine (hockeyStick_poisson_le hq0 hq1 hσ).2.trans ?_
  set H := hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) with hHdef
  have hH : H ≠ ∞ := hockeyStick_ne_top σ 0 _ _
  rw [← ENNReal.ofReal_toReal hH, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∑ S, poissonSampler (fun _ => q) S * gmass σ (posSet ι q σ) (ind S)
      ≤ ∑ S : Finset ι, poissonSampler (fun _ => q) S * (gmass σ (posSet ι q σ) 0 + #S * H.toReal) :=
    Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
      (gmass_ind_le hσ (measurableSet_posSet hq0 hq1 σ) hK (posSet_swap q σ) S) (hw S)
  simp_rw [mul_add, ← mul_assoc] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, poisson_mean_card] at h
  linarith

/-- Each line in the direction `e_i - e_l` leaves the set where the ratio is at most `1`. -/
private lemma diagSection_ne_univ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {i l : ι} (hil : i ≠ l)
    (p : (ι → ℝ) × ℝ) : diagSection {x | poissonLogLR q σ x ≤ 0} i l p ≠ Set.univ := by
  intro h
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hL : Real.log (1 - q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  -- the bound of the other terms
  set C := (Fintype.card ι : ℝ) * Real.log (1 - q) + Real.log q - 1 / (2 * σ ^ 2) with hC
  set w := σ ^ 2 * (1 - C) - p.2 with hw
  have hmem : w ∈ diagSection {x | poissonLogLR q σ x ≤ 0} i l p := h ▸ Set.mem_univ w
  simp only [diagSection, Set.mem_ofPred_eq] at hmem
  set x := Function.update (Function.update p.1 i (p.2 + w)) l (p.2 - w) with hx
  have hxi : x i = σ ^ 2 * (1 - C) := by simp [hx, hil, hw]
  have h1 : ∀ j, Real.log (1 - q) + (if j = i then Real.log q + (x i / σ ^ 2 - 1 / (2 * σ ^ 2)) else 0)
      ≤ Real.log (1 - q + q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2))) := by
    intro j
    split_ifs with hj
    · subst hj
      have : Real.log q + (x j / σ ^ 2 - 1 / (2 * σ ^ 2))
          = Real.log (q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2))) := by
        rw [Real.log_mul hq0.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [this]
      have h2 := Real.log_le_log (mul_pos hq0 (Real.exp_pos (x j / σ ^ 2 - 1 / (2 * σ ^ 2))))
        (by linarith : q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2)) ≤ 1 - q + q * Real.exp (x j / σ ^ 2 - 1 / (2 * σ ^ 2)))
      linarith
    · rw [add_zero]
      exact Real.log_le_log (by linarith) (by linarith [mul_pos hq0 (Real.exp_pos (x j / σ ^ 2 - 1 / (2 * σ ^ 2)))])
  have h2 : _ ≤ poissonLogLR q σ x := Finset.sum_le_sum fun j _ => h1 j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq' univ i,
    ite_eq_left (mem_univ i), hxi, mul_div_cancel_left₀ _ hσ2.ne'] at h2
  linarith

/-- **Balls-in-bins is strictly worse at `ε = 0`**, for each `σ > 0` and `T ≥ 2`. -/
theorem tv_poisson_lt (hT : 2 ≤ Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => 1 / (Fintype.card ι : ℝ))) (noisePi fun _ => σ)
      < hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) := by
  have hTr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < Fintype.card ι := by linarith
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, l, hil⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
  set q : ℝ := 1 / (Fintype.card ι : ℝ) with hq
  have hqT : q * Fintype.card ι = 1 := by rw [hq]; field_simp
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hTpos]; linarith
  obtain ⟨hw, hw1⟩ := isSampler_poisson (ι := ι) (fun _ => hq0.le) fun _ => hq1.le
  have hAm := measurableSet_posSet (ι := ι) hq0.le hq1.le σ
  have hK : Convex ℝ (posSet ι q σ)ᶜ := by rw [posSet_compl]; exact convex_poissonLogLR_le hq0.le hq1 σ 0
  obtain ⟨h0, hle⟩ := hockeyStick_poisson_le (ι := ι) hq0.le hq1.le hσ
  refine hle.trans_lt ?_
  have hsum1 := sum_gmass_add_single_le σ hAm (ind {i})
  have hbound := gmass_ind_le hσ hAm hK (posSet_swap q σ)
  have hins := gmass_insert_le hσ hAm hK (posSet_swap q σ) (S := {i}) (l := l) (by simpa using hil.symm)
  set H := hockeyStick 0 (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) with hHdef
  have hH : H ≠ ∞ := hockeyStick_ne_top σ 0 _ _
  -- a second hit on the step `i` is strictly better than a hit on the step `l`
  have hstrict : gmass σ (posSet ι q σ) (ind (insert l {i}))
      < gmass σ (posSet ι q σ) (fun j => ind {i} j + (Pi.single i 1 : ι → ℝ) j) := by
    have hneg : (0 : ι → ℝ) ∈ {x : ι → ℝ | poissonLogLR q σ x < 0} := by
      change ∑ j, Real.log (1 - q + q * Real.exp ((0 : ι → ℝ) j / σ ^ 2 - 1 / (2 * σ ^ 2))) < 0
      refine Finset.sum_neg (fun j _ => ?_) ⟨i, mem_univ i⟩
      have h1 : Real.exp ((0 : ι → ℝ) j / σ ^ 2 - 1 / (2 * σ ^ 2)) < 1 := by
        rw [Real.exp_lt_one_iff, Pi.zero_apply, zero_div, zero_sub, neg_lt_zero]
        positivity
      refine Real.log_neg (mix_pos hq0.le hq1.le _) ?_
      nlinarith
    have h := swap_mass_lt hσ hK hAm.compl hil (fun x hx => fun h => hx ((posSet_swap q σ i l x).1 h))
      (U := {x | poissonLogLR q σ x < 0}) (isOpen_lt (continuous_poissonLogLR hq0.le hq1.le σ) continuous_const)
      (by rw [posSet_compl]; exact fun x (hx : poissonLogLR q σ x < 0) => hx.le) hneg
      (by rw [posSet_compl]; exact diagSection_ne_univ hq0 hq1 hσ hil) (ind {i})
      (by simp [ind]) (by simp [ind, hil.symm])
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      probReal_compl_eq_one_sub hAm, probReal_compl_eq_one_sub hAm] at h
    rw [ind_insert (by simpa using hil.symm), gmass, gmass]
    linarith
  have hpair : gmass σ (posSet ι q σ) (ind (insert l {i}))
      < gmass σ (posSet ι q σ) 0 + #(insert l {i} : Finset ι) * H.toReal := by
    have h1 : ∑ _j : ι, gmass σ (posSet ι q σ) (ind (insert l {i}))
        < ∑ j, gmass σ (posSet ι q σ) (fun k => ind {i} k + (Pi.single j 1 : ι → ℝ) k) :=
      Finset.sum_lt_sum (fun j _ => hins j) ⟨i, mem_univ i, hstrict⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 := lt_of_mul_lt_mul_left (h1.trans_le hsum1) hTpos.le
    have h3 := hbound {i}
    rw [Finset.card_insert_of_notMem (by simpa using hil.symm)]
    simp only [Finset.card_singleton] at h3 ⊢
    push_cast at h3 ⊢
    linarith
  have hwpos : 0 < poissonSampler (fun _ => q) (insert l {i} : Finset ι) :=
    mul_pos (Finset.prod_pos fun _ _ => hq0) (Finset.prod_pos fun _ _ => by linarith)
  have h : ∑ S, poissonSampler (fun _ => q) S * gmass σ (posSet ι q σ) (ind S)
      < ∑ S : Finset ι, poissonSampler (fun _ => q) S * (gmass σ (posSet ι q σ) 0 + #S * H.toReal) :=
    Finset.sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (hbound S) (hw S))
      ⟨insert l {i}, mem_univ _, mul_lt_mul_of_pos_left hpair hwpos⟩
  simp_rw [mul_add, ← mul_assoc] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, poisson_mean_card, hqT] at h
  rw [← ENNReal.ofReal_toReal hH]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- The same on an interval of positive `ε`. -/
theorem exists_interval_poisson_lt (hT : 2 ≤ Fintype.card ι) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀,
      hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => 1 / (Fintype.card ι : ℝ))) (noisePi fun _ => σ)
        < hockeyStick ε (samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1)) (noisePi fun _ => σ) := by
  have h := tv_poisson_lt hT hσ
  set P := samplerLaw (1 : Matrix ι ι ℝ) σ (poissonSampler fun _ => 1 / (Fintype.card ι : ℝ)) with hP
  set R := samplerLaw (1 : Matrix ι ι ℝ) σ (uniformSampler ι 1) with hR
  set N := noisePi fun _ : ι => σ with hN
  have hN1 : ∀ B, N B ≤ 1 := fun B => by rw [hN, noisePi]; exact prob_le_one
  have hPf : hockeyStick 0 P N ≠ ∞ := hockeyStick_ne_top σ 0 _ _
  have hRf : hockeyStick 0 R N ≠ ∞ := hockeyStick_ne_top σ 0 _ _
  set g := (hockeyStick 0 R N).toReal - (hockeyStick 0 P N).toReal with hg
  have hgpos : 0 < g := sub_pos.2 ((ENNReal.toReal_lt_toReal hPf hRf).2 h)
  refine ⟨Real.log (1 + g / 2), Real.log_pos (by linarith), fun ε hε => ?_⟩
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.1
  have hexp2 : Real.exp ε - 1 < g := by
    have := (Real.le_log_iff_exp_le (by linarith : 0 < 1 + g / 2)).1 hε.2
    linarith
  -- the curve of Poisson sampling decreases
  have h1 : hockeyStick ε P N ≤ hockeyStick 0 P N := by
    unfold hockeyStick
    refine iSup₂_mono fun S _ => tsub_le_tsub_left ?_ _
    gcongr
    exact hε.1
  -- the curve of balls-in-bins decreases slowly
  have h2 : hockeyStick 0 R N ≤ hockeyStick ε R N + ENNReal.ofReal (Real.exp ε - 1) := by
    refine iSup₂_le fun S hS => ?_
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul, tsub_le_iff_right]
    calc R S ≤ ENNReal.ofReal (Real.exp ε) * N S + hockeyStick ε R N := apply_le_hockeyStick ε R N hS
      _ = (ENNReal.ofReal (Real.exp ε - 1) * N S + N S) + hockeyStick ε R N := by
          congr 1
          nth_rewrite 1 [show Real.exp ε = (Real.exp ε - 1) + 1 by ring]
          rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp ε - 1) * 1 + N S) + hockeyStick ε R N := by gcongr; exact hN1 S
      _ = _ := by rw [mul_one]; ring
  refine h1.trans_lt ?_
  by_contra hcon
  have h3 := h2.trans (add_le_add_left (not_lt.1 hcon) _)
  rw [← ENNReal.toReal_le_toReal hRf (ENNReal.add_ne_top.2 ⟨hPf, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hPf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
  linarith

end DPLean
