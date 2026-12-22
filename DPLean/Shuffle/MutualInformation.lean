import DPLean.Shuffle.BlanketShuffle
import DPLean.Shuffle.KLDivergence

/-!
# Mutual information of the shuffle model, for each number of users

`n = m + 1` users send one report each through the same non-adaptive `ε₀`-DP local randomizer `K`.
Given the inputs, the reports are independent. An independent uniform random permutation hides the
order. Let `v = (e^(ε₀/2) - 1)²` and `a = (e^ε₀ - 1) / (n + 1)`.
`mutualInfo_shuffleKernel_le` bounds the mutual information between the input of one user and the
shuffled reports, for fixed inputs of the other users, by the smaller of

* `log (1 + v / n)`,
* `v / (2 n) * (1 + 2 a + 4 a²)`.

Both bounds hold for each `n`, each randomizer and each input law. The second bound has the leading
constant of the asymptotic theorem of Su, Cheng and Wang (ePrint 2026/667, version of April 2026,
Theorem 17: `v / (2 n) + O(n^(-3/2))`). That paper, and arXiv 2511.15051 by the same
authors, ask for a bound that holds for each `n`.

The steps of the proof are known: the privacy blanket (Balle, Bell, Gascón and Nissim, arXiv
1903.02837), the constant `v` (Lemma 2 of the paper above), and the divergence of a mixture with one
hidden sample (the classical case of the convex-split lemma). Weaker bounds for each `n` follow from
earlier Rényi and clone theorems (arXiv 1811.12469 and 2012.12803).

All users must use the same randomizer. If each user has a different fixed randomizer, then the
statement is false, because the report can show its user.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal Nat

namespace DPLean

variable {𝒳 Z : Type*} [MeasurableSpace Z]

/-- The bound with the constant of the asymptotic theorem, for each number `m + 1` of users. -/
noncomputable def shuffleInfoBound (ε₀ : ℝ) (m : ℕ) : ℝ :=
  min (Real.log (1 + (Real.exp (ε₀ / 2) - 1) ^ 2 / (m + 1)))
    ((Real.exp (ε₀ / 2) - 1) ^ 2 / (2 * (m + 1))
      * (1 + 2 * ((Real.exp ε₀ - 1) / (m + 2)) + 4 * ((Real.exp ε₀ - 1) / (m + 2)) ^ 2))

/-- A density with respect to `Q` that takes values in `[a, b]` everywhere. -/
private lemma ShuffleInfo.exists_density {P Q : Measure Z} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : ENNReal.ofReal a • Q ≤ P) (hu : P ≤ ENNReal.ofReal b • Q) :
    ∃ r : Z → ℝ, Measurable r ∧ (∀ z, a ≤ r z) ∧ (∀ z, r z ≤ b) ∧ ∫ z, r z ∂Q = 1 ∧
      P = Q.withDensity fun z => ENNReal.ofReal (r z) := by
  have hac : P ≪ Q :=
    (Measure.absolutelyContinuous_of_le hu).trans Measure.smul_absolutelyContinuous
  have hm := Measure.measurable_rnDeriv P Q
  have h1 : ∀ᵐ z ∂Q, ENNReal.ofReal a ≤ P.rnDeriv Q z := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S _ _ => ?_
    rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac]
    exact hl S
  have h2 : ∀ᵐ z ∂Q, P.rnDeriv Q z ≤ ENNReal.ofReal b := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun S _ _ => ?_
    rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac]
    exact hu S
  -- clip the density
  have h3 : ∀ᵐ z ∂Q, max a (min b (P.rnDeriv Q z).toReal) = (P.rnDeriv Q z).toReal := by
    filter_upwards [h1, h2, Measure.rnDeriv_lt_top P Q] with z h1 h2 h3
    rw [min_eq_right (ENNReal.toReal_le_of_le_ofReal (ha.trans hab) h2),
      max_eq_right ((ENNReal.ofReal_le_iff_le_toReal h3.ne).1 h1)]
  refine ⟨fun z => max a (min b (P.rnDeriv Q z).toReal),
    measurable_const.max (measurable_const.min hm.ennreal_toReal), fun z => le_max_left _ _,
    fun z => max_le hab (min_le_left _ _), ?_, ?_⟩
  · rw [integral_congr_ae h3, Measure.integral_toReal_rnDeriv hac, probReal_univ]
  · rw [← Measure.withDensity_rnDeriv_eq P Q hac]
    refine withDensity_congr_ae ?_
    rw [Measure.withDensity_rnDeriv_eq P Q hac]
    filter_upwards [h3, Measure.rnDeriv_lt_top P Q] with z h3 h4
    rw [h3, ENNReal.ofReal_toReal h4.ne]

/-- The privacy blanket of a family of laws with ratio at most `e`. -/
private lemma ShuffleInfo.exists_common {e : ℝ} (he : 0 < e) (K : 𝒳 → Measure Z)
    [∀ d, IsProbabilityMeasure (K d)]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal e * K d' S) (d₀ : 𝒳) :
    ∃ (Q : Measure Z) (γ : ℝ), IsProbabilityMeasure Q ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ d, ENNReal.ofReal γ • Q ≤ K d ∧ K d ≤ ENNReal.ofReal (e * γ) • Q := by
  have he0 : ENNReal.ofReal e ≠ 0 := by simpa using he
  have het : ENNReal.ofReal e ≠ ∞ := ENNReal.ofReal_ne_top
  set ν : Measure Z := ⨅ d, K d with hν
  have h1 : ∀ d, ν ≤ K d := fun d => iInf_le _ d
  have h2 : ∀ d, (ENNReal.ofReal e)⁻¹ • K d ≤ ν := fun d => le_iInf fun d' =>
    Measure.le_iff.2 fun S hS => by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff he0 het]
      exact hK d d' S hS
  have h3 : ν univ ≤ 1 := (h1 d₀ univ).trans_eq measure_univ
  have h4 : ν univ ≠ 0 := by
    have h := h2 d₀ univ
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
    exact ((ENNReal.inv_pos.2 het).trans_le h).ne'
  have h5 : ν univ ≠ ∞ := (h3.trans_lt ENNReal.one_lt_top).ne
  have h6 : ν = ν univ • ((ν univ)⁻¹ • ν) := by
    rw [smul_smul, ENNReal.mul_inv_cancel h4 h5, one_smul]
  refine ⟨(ν univ)⁻¹ • ν, (ν univ).toReal, ⟨?_⟩, ENNReal.toReal_pos h4 h5,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h3), fun d => ⟨?_, ?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h4 h5]
  · rw [ENNReal.ofReal_toReal h5, ← h6]
    exact h1 d
  · rw [ENNReal.ofReal_mul he.le, ENNReal.ofReal_toReal h5, ← smul_smul, ← h6]
    refine Measure.le_iff.2 fun S _ => ?_
    have h := h2 d S
    rwa [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff he0 het] at h

/-- The product of finitely many laws depends measurably on the parameter. -/
private lemma ShuffleInfo.measurable_pi {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    {K : Fin n → 𝒳 → Measure Z} (hK : ∀ t, Measurable (K t))
    [∀ t d, IsProbabilityMeasure (K t d)] :
    Measurable fun d => Measure.pi fun t => K t d := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨S, hS, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun t _ =>
    (Measure.measurable_coe (hS t (mem_univ t))).comp (hK t)

/-- There is one reference law `Q` that does not depend on the input `d` of user `i₀`, and each
shuffled run is near to `Q`. -/
theorem exists_klDiv_shuffleLaw_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (K : 𝒳 → Measure Z)
    [∀ d, IsProbabilityMeasure (K d)]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    {m : ℕ} (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) :
    ∃ Q : Measure (Fin (m + 1) → Z), IsProbabilityMeasure Q ∧
      ∀ d, klDiv (shuffleLaw fun i => K (Function.update x i₀ d i)) Q
        ≤ ENNReal.ofReal (shuffleInfoBound ε₀ m) := by
  classical
  have he : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  obtain ⟨Q₀, γ, hQ₀, hγ0, hγ1, hγ⟩ := ShuffleInfo.exists_common (Real.exp_pos ε₀) K hK (x i₀)
  have hprob : ∀ i, IsProbabilityMeasure (Function.update (fun i => K (x i)) i₀ Q₀ i) := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; infer_instance
  -- the reference law: user `i₀` sends a report from the common part
  refine ⟨shuffleLaw (Function.update (fun i => K (x i)) i₀ Q₀), inferInstance, fun d => ?_⟩
  have hupd : Function.update (fun i => K (x i)) i₀ Q₀
      = Function.update (fun i => K (Function.update x i₀ d i)) i₀ Q₀ := by
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
  obtain ⟨r, hr, hrl, hru, hmean, hKr⟩ := ShuffleInfo.exists_density hγ0.le
    (le_mul_of_one_le_left hγ0.le he) (hγ d).1 (hγ d).2
  have h := klDiv_shuffleLaw_le (fun i => K (Function.update x i₀ d i)) hγ0 hγ1
    (fun i => (hγ _).1) hr (fun z => hγ0.le.trans (hrl z)) hru i₀
    (by rw [Function.update_self]; exact hKr)
  rw [hupd]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [shuffleInfoBound, Real.exp_half]
  exact le_min (sum_binWeight_klFun_le_log hr he hγ0 hγ1 hrl hru hmean i₀)
    (sum_binWeight_klFun_le_half hr he hγ0 hγ1 hrl hru hmean i₀)

/-- The shuffled run as a function of the input of user `i₀`. -/
noncomputable def shuffleKernel [MeasurableSpace 𝒳] (K : Kernel 𝒳 Z) [IsMarkovKernel K] {m : ℕ}
    (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) : Kernel 𝒳 (Fin (m + 1) → Z) where
  toFun d := shuffleLaw fun i => K (Function.update x i₀ d i)
  measurable' := by
    classical
    have h : ∀ π : Equiv.Perm (Fin (m + 1)), Measurable fun d =>
        Measure.pi fun t => K (Function.update x i₀ d (π t)) := by
      intro π
      refine ShuffleInfo.measurable_pi (K := fun t d => K (Function.update x i₀ d (π t)))
        fun t => ?_
      refine K.measurable.comp ?_
      rcases eq_or_ne (π t) i₀ with hi | hi
      · simpa only [hi, Function.update_self] using measurable_id'
      · simpa only [Function.update_of_ne hi] using measurable_const
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [shuffleLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    exact (Finset.measurable_fun_sum _ fun π _ =>
      (Measure.measurable_coe hS).comp (h π)).const_mul _

instance isMarkovKernel_shuffleKernel [MeasurableSpace 𝒳] (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    {m : ℕ} (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) : IsMarkovKernel (shuffleKernel K x i₀) :=
  ⟨fun d => isProbabilityMeasure_shuffleLaw fun i => K (Function.update x i₀ d i)⟩

/-- **Mutual information of the shuffle model.** For each number of users, each `ε₀`-DP local
randomizer, each input law and all inputs of the other users. -/
theorem mutualInfo_shuffleKernel_le [MeasurableSpace 𝒳] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (K : Kernel 𝒳 Z)
    [IsMarkovKernel K]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    {m : ℕ} (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    mutualInfo μ (shuffleKernel K x i₀) ≤ ENNReal.ofReal (shuffleInfoBound ε₀ m) := by
  obtain ⟨Q, hQ, h⟩ := exists_klDiv_shuffleLaw_le hε₀ (fun d => K d) hK x i₀
  exact mutualInfo_le_of_klDiv_le (Q := Q) h

/-- The bound for dependent inputs. `ρ` is the law of all inputs. In standard Borel spaces, if `η x`
is a regular conditional law of the input of user `i₀` given the other inputs, then the left side is
the conditional mutual information `I(X₁; Z | X₋₁)`. This equality is not formalised. The bound holds for each family `η`,
because `mutualInfo_shuffleKernel_le` holds for each `x` and each input law. -/
theorem lintegral_mutualInfo_shuffleKernel_le [MeasurableSpace 𝒳] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (K : Kernel 𝒳 Z) [IsMarkovKernel K]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal (Real.exp ε₀) * K d' S)
    {m : ℕ} (i₀ : Fin (m + 1)) (ρ : Measure (Fin (m + 1) → 𝒳)) [IsProbabilityMeasure ρ]
    (η : (Fin (m + 1) → 𝒳) → Measure 𝒳) [∀ x, IsProbabilityMeasure (η x)] :
    ∫⁻ x, mutualInfo (η x) (shuffleKernel K x i₀) ∂ρ
      ≤ ENNReal.ofReal (shuffleInfoBound ε₀ m) := by
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (shuffleInfoBound ε₀ m) ∂ρ :=
        lintegral_mono fun x => mutualInfo_shuffleKernel_le hε₀ K hK x i₀ (η x)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end DPLean
