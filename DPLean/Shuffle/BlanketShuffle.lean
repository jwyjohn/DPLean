import DPLean.Shuffle.Functional
import DPLean.Shuffle.BlanketMoments

/-!
# The privacy blanket and the KL divergence of a shuffled run

`shuffleLaw K`: user `i` sends one report with law `K i`; a uniform random permutation hides the
order. If each `K i` contains a common part `ν` of mass `γ` (the privacy blanket of Balle, Bell,
Gascón and Nissim, arXiv 1903.02837), then the report of user `i₀` hides among the reports from the common
part.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal Nat

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z]

/-- The law of the shuffled reports: independent reports `K i` in a uniform random order. -/
noncomputable def shuffleLaw {m : ℕ} (K : Fin (m + 1) → Measure Z) : Measure (Fin (m + 1) → Z) :=
  ((m + 1)! : ℝ≥0∞)⁻¹ • ∑ π : Equiv.Perm (Fin (m + 1)), Measure.pi fun t => K (π t)

instance isProbabilityMeasure_shuffleLaw {m : ℕ} (K : Fin (m + 1) → Measure Z)
    [∀ i, IsProbabilityMeasure (K i)] : IsProbabilityMeasure (shuffleLaw K) := by
  refine ⟨?_⟩
  have h0 : ((m + 1)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  simp [shuffleLaw, Fintype.card_perm, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)]

/-- A run with constant kernels gives independent reports. -/
private lemma adaptiveRun_const_eq_pi (ν : ℕ → Measure Z) [∀ t, IsProbabilityMeasure (ν t)]
    (T : ℕ) :
    adaptiveRun (fun t => Kernel.const (Fin t → Z) (ν t)) T
      = Measure.pi fun t : Fin T => ν t := by
  induction T with
  | zero =>
    refine (Measure.pi_eq fun s _ => ?_).symm
    have : univ.pi s = univ := by ext x; simp
    rw [this, adaptiveRun]
    simp
  | succ T ih =>
    refine (Measure.pi_eq fun s hs => ?_).symm
    -- The preimage of a box is the product of a set of histories and a set of last reports.
    have hpre : (fun p : (Fin T → Z) × Z => (Fin.snoc p.1 p.2 : Fin (T + 1) → Z)) ⁻¹' univ.pi s
        = (univ.pi fun i : Fin T => s i.castSucc) ×ˢ s (Fin.last T) := by
      ext p
      simp [Fin.forall_fin_succ']
    rw [adaptiveRun, Measure.map_apply measurable_snoc (MeasurableSet.univ_pi hs), hpre,
      Measure.compProd_const, Measure.prod_prod, ih, Measure.pi_pi, Fin.prod_univ_castSucc]
    simp

/-- For one randomizer that does not use the position or the earlier reports, `shuffleRun` is
`shuffleLaw`. -/
theorem shuffleRun_const {𝒳 : Type*} (K : 𝒳 → Measure Z) [∀ d, IsProbabilityMeasure (K d)]
    {m : ℕ} (x : Fin (m + 1) → 𝒳) :
    shuffleRun (fun t d => Kernel.const (Fin t → Z) (K d)) x = shuffleLaw fun i => K (x i) := by
  rw [shuffleRun, shuffleLaw]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [adaptiveRun_const_eq_pi fun t => K (x (π (Fin.ofNat (m + 1) t)))]
  congr 1
  funext t
  rw [Fin.ofNat_val_eq_self]

/-- A permutation of the coordinates of a product measure. -/
private lemma pi_map_perm {ι : Type*} [Fintype ι] (M : ι → Measure Z) [∀ i, IsFiniteMeasure (M i)]
    (π : Equiv.Perm ι) :
    (Measure.pi M).map (fun y t => y (π t)) = Measure.pi fun t => M (π t) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : (fun (y : ι → Z) t => y (π t)) ⁻¹' univ.pi s = univ.pi fun i => s (π.symm i) := by
    ext y
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h t => by simpa using h (π t)⟩
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
    ← Equiv.prod_comp π]
  simp

/-- A density in one coordinate of a product measure. -/
lemma pi_update_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Measure Z)
    [∀ i, IsFiniteMeasure (M i)] (j : ι) {f : Z → ℝ≥0∞} (hf : Measurable f)
    [IsFiniteMeasure ((M j).withDensity f)] :
    Measure.pi (Function.update M j ((M j).withDensity f))
      = (Measure.pi M).withDensity fun y => f (y j) := by
  have hfin : ∀ i, IsFiniteMeasure (Function.update M j ((M j).withDensity f) i) := fun i => by
    by_cases h : i = j
    · subst h; simpa
    · simpa [h] using inferInstanceAs (IsFiniteMeasure (M i))
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have h1 := lintegral_map (μ := Measure.pi fun i => (M i).restrict (s i)) hf
    (measurable_pi_apply j)
  rw [← h1]
  have h2 := Measure.pi_map_eval (μ := fun i => (M i).restrict (s i)) j
  rw [show (fun y : ι → Z => y j) = Function.eval j from rfl, h2, lintegral_smul_measure,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, withDensity_apply _ (hs j), smul_eq_mul,
    Measure.restrict_apply_univ]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.1 hi).1]

/-- The part of a probability measure outside of a common part of mass `γ`. -/
private lemma exists_rest {K Q : Measure Z} [IsProbabilityMeasure K] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (h : ENNReal.ofReal γ • Q ≤ K) :
    ∃ L : Measure Z, IsProbabilityMeasure L ∧
      K = ENNReal.ofReal γ • Q + ENNReal.ofReal (1 - γ) • L := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal γ • Q) := by
    constructor; simp
  have hadd : K - ENNReal.ofReal γ • Q + ENNReal.ofReal γ • Q = K := Measure.sub_add_cancel_of_le h
  have hmass : (K - ENNReal.ofReal γ • Q) univ = ENNReal.ofReal (1 - γ) := by
    rw [Measure.sub_apply MeasurableSet.univ h, measure_univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one, ENNReal.ofReal_sub _ hγ0.le, ENNReal.ofReal_one]
  rcases hγ1.lt_or_eq with hlt | rfl
  · have h0 : ENNReal.ofReal (1 - γ) ≠ 0 := by simpa using hlt
    refine ⟨(ENNReal.ofReal (1 - γ))⁻¹ • (K - ENNReal.ofReal γ • Q), ⟨?_⟩, ?_⟩
    · rw [Measure.smul_apply, hmass, smul_eq_mul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top]
    · rw [smul_smul, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_smul, add_comm, hadd]
  · refine ⟨Q, inferInstance, ?_⟩
    have h0 : K - ENNReal.ofReal 1 • Q = 0 := by
      rw [← Measure.measure_univ_eq_zero, hmass]; simp
    rw [h0, zero_add] at hadd
    simpa using hadd.symm

/-- Data processing for finite mixtures: the divergence of two mixtures of images is at most the
mean of `klFun` of the likelihood ratios. -/
private lemma klDiv_sum_map_le {A E F : Type*} [Countable A] [MeasurableSpace E]
    [MeasurableSpace F] (s : Finset A) (ν : A → Measure E) [∀ a, IsFiniteMeasure (ν a)]
    (f : A → E → ℝ) (hf : ∀ a, Measurable (f a)) (hf0 : ∀ a x, 0 ≤ f a x) {C : ℝ}
    (hfC : ∀ a x, f a x ≤ C) (g : A → E → F) (hg : ∀ a, Measurable (g a)) :
    klDiv (∑ a ∈ s, ((ν a).withDensity fun x => ENNReal.ofReal (f a x)).map (g a))
        (∑ a ∈ s, (ν a).map (g a))
      ≤ ∑ a ∈ s, ∫⁻ x, ENNReal.ofReal (klFun (f a x)) ∂(ν a) := by
  let _ : MeasurableSpace A := ⊤
  have hmk : ∀ a : A, Measurable (Prod.mk a : E → A × E) := fun a => measurable_prodMk_left
  have hf' : Measurable fun p : A × E => ENNReal.ofReal (f p.1 p.2) :=
    measurable_from_prod_countable_right fun a => (hf a).ennreal_ofReal
  have hg' : Measurable fun p : A × E => g p.1 p.2 :=
    measurable_from_prod_countable_right hg
  set 𝕄 : Measure (A × E) := ∑ a ∈ s, (ν a).map (Prod.mk a) with h𝕄
  have hfin : IsFiniteMeasure 𝕄 := by rw [h𝕄]; infer_instance
  have hint : ∀ h : A × E → ℝ≥0∞, Measurable h →
      ∫⁻ p, h p ∂𝕄 = ∑ a ∈ s, ∫⁻ x, h (a, x) ∂(ν a) := fun h hh => by
    rw [h𝕄, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun a _ => lintegral_map hh (hmk a)
  set 𝕄r : Measure (A × E) := 𝕄.withDensity fun p => ENNReal.ofReal (f p.1 p.2) with h𝕄r
  have hfinP : IsFiniteMeasure 𝕄r := by
    refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded (C := C) ?_)
    exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hf0 _ _)]; exact hfC _ _
  have h1 : 𝕄.map (fun p => g p.1 p.2) = ∑ a ∈ s, (ν a).map (g a) := by
    ext S hS
    rw [Measure.map_apply hg' hS, h𝕄, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.map_apply (hmk a) (hg' hS), Measure.map_apply (hg a) hS]
    rfl
  have h2 : 𝕄r.map (fun p => g p.1 p.2)
      = ∑ a ∈ s, ((ν a).withDensity fun x => ENNReal.ofReal (f a x)).map (g a) := by
    ext S hS
    rw [Measure.map_apply hg' hS, h𝕄r, withDensity_apply _ (hg' hS), Measure.finsetSum_apply,
      ← lintegral_indicator (hg' hS), hint _ (hf'.indicator (hg' hS))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.map_apply (hg a) hS, withDensity_apply _ (hg a hS),
      ← lintegral_indicator (hg a hS)]
    rfl
  rw [← h1, ← h2]
  refine (klDiv_map_le _ _ hg').trans ?_
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  have h3 : (fun p => ENNReal.ofReal (klFun (𝕄r.rnDeriv 𝕄 p).toReal))
      =ᵐ[𝕄] fun p => ENNReal.ofReal (klFun (f p.1 p.2)) := by
    filter_upwards [Measure.rnDeriv_withDensity 𝕄 hf'] with p hp
    rw [hp, ENNReal.toReal_ofReal (hf0 _ _)]
  rw [lintegral_congr_ae h3]
  refine (hint _ ?_).le
  exact measurable_from_prod_countable_right
    fun a => (measurable_klFun.comp (hf a)).ennreal_ofReal

/-- The reports of the users in `T` have the common law `Q`; the other reports have the law
`L i`. -/
private noncomputable def blanketFam {ι : Type*} [DecidableEq ι] (Q : Measure Z)
    (L : ι → Measure Z) (T : Finset ι) (i : ι) : Measure Z :=
  if i ∈ T then Q else L i

private instance {ι : Type*} [DecidableEq ι] (Q : Measure Z) (L : ι → Measure Z)
    [IsProbabilityMeasure Q] [∀ i, IsProbabilityMeasure (L i)] (T : Finset ι) (i : ι) :
    IsProbabilityMeasure (blanketFam Q L T i) := by
  unfold blanketFam
  split_ifs <;> infer_instance

private lemma isFiniteMeasure_update {ι : Type*} [DecidableEq ι] (M : ι → Measure Z)
    [∀ i, IsFiniteMeasure (M i)] (j : ι) (R : Measure Z) [IsFiniteMeasure R] (i : ι) :
    IsFiniteMeasure (Function.update M j R i) := by
  by_cases h : i = j
  · subst h; simpa
  · simpa [h] using inferInstanceAs (IsFiniteMeasure (M i))

/-- Expansion of a product of mixtures over the set `S` of the users that use the common part. -/
private lemma pi_update_expand {m : ℕ} (K L : Fin (m + 1) → Measure Z)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)] {Q : Measure Z}
    [IsProbabilityMeasure Q] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hL : ∀ i, K i = ENNReal.ofReal γ • Q + ENNReal.ofReal (1 - γ) • L i) (i₀ : Fin (m + 1))
    (R : Measure Z) [IsFiniteMeasure R] :
    Measure.pi (Function.update K i₀ R)
      = ∑ S ∈ (Finset.univ.erase i₀).powerset, ENNReal.ofReal (binWeight γ m S) •
        Measure.pi (Function.update (blanketFam Q L (insert i₀ S)) i₀ R) := by
  have := isFiniteMeasure_update K i₀ R
  have h2 : ∀ S i, IsFiniteMeasure (Function.update (blanketFam Q L (insert i₀ S)) i₀ R i) :=
    fun S => isFiniteMeasure_update _ i₀ R
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.finsetSum_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hK : ∏ i ∈ Finset.univ.erase i₀, (Function.update K i₀ R i) (s i)
      = ∏ i ∈ Finset.univ.erase i₀,
        (ENNReal.ofReal γ * Q (s i) + ENNReal.ofReal (1 - γ) * L i (s i)) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), hL i]
      simp
  rw [hK, Finset.prod_add, Finset.mul_sum, Function.update_self]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [Measure.smul_apply, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ i₀), Function.update_self, ← Finset.prod_sdiff hS', Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hS',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, binWeight, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hγ0.le, ENNReal.ofReal_pow (by linarith), smul_eq_mul]
  have hA : ∏ i ∈ S, (Function.update (blanketFam Q L (insert i₀ S)) i₀ R i) (s i)
      = ∏ i ∈ S, Q (s i) := Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (hS' hi)), blanketFam,
      ite_eq_left (Finset.mem_insert_of_mem hi)]
  have hB : ∏ i ∈ Finset.univ.erase i₀ \ S,
      (Function.update (blanketFam Q L (insert i₀ S)) i₀ R i) (s i)
      = ∏ i ∈ Finset.univ.erase i₀ \ S, L i (s i) := Finset.prod_congr rfl fun i hi => by
    have hi' := Finset.mem_sdiff.1 hi
    have hne := Finset.ne_of_mem_erase hi'.1
    rw [Function.update_of_ne hne, blanketFam, ite_eq_right]
    simp [hne, hi'.2]
  rw [hA, hB]
  ring

/-- **Exchange.** After a uniform permutation, a density `r` at the user `i₀` has the same effect
as the mean of `r` over the set `T` of the users with the same law `Q`. -/
private lemma sum_perm_exchange {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → Measure Z)
    [∀ i, IsFiniteMeasure (M i)] {Q : Measure Z} {r : Z → ℝ} (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) [IsFiniteMeasure (Q.withDensity fun z => ENNReal.ofReal (r z))]
    {T : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ T) (hM : ∀ j ∈ T, M j = Q) :
    ∑ π : Equiv.Perm ι, (Measure.pi (Function.update M i₀
        (Q.withDensity fun z => ENNReal.ofReal (r z)))).map (fun y t => y (π t))
      = ∑ π : Equiv.Perm ι, ((Measure.pi M).withDensity
        fun y => ENNReal.ofReal (sampleMean r T y)).map (fun y t => y (π t)) := by
  set P := Q.withDensity fun z => ENNReal.ofReal (r z) with hP
  have h1 : ∀ j ∈ T, ∑ π : Equiv.Perm ι, (Measure.pi (Function.update M i₀ P)).map
        (fun y t => y (π t))
      = ∑ π : Equiv.Perm ι, ((Measure.pi M).withDensity
        fun y => ENNReal.ofReal (r (y j))).map (fun y t => y (π t)) := fun j hj => by
    have hfin : IsFiniteMeasure ((M j).withDensity fun z => ENNReal.ofReal (r z)) := by
      rw [hM j hj]; infer_instance
    have hj' := pi_update_withDensity M j hr.ennreal_ofReal
    rw [hM j hj, ← hP] at hj'
    rw [← hj']
    have := isFiniteMeasure_update M i₀ P
    have := isFiniteMeasure_update M j P
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i₀ j)) _ _ fun π => ?_
    rw [pi_map_perm, pi_map_perm]
    congr 1
    funext t
    simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
    rcases eq_or_ne (π t) i₀ with h | h
    · simp [h]
    · rcases eq_or_ne (π t) j with h' | h'
      · rw [h', Equiv.swap_apply_right]
        rcases eq_or_ne j i₀ with h3 | h3
        · subst h3; rfl
        · rw [Function.update_of_ne h3, Function.update_of_ne h3.symm, hM j hj, hM i₀ hi₀]
      · rw [Equiv.swap_apply_of_ne_of_ne h h', Function.update_of_ne h, Function.update_of_ne h']
  have hcard0 : (T.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨i₀, hi₀⟩).ne'
  have hcard : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
  have h2 : (T.card : ℝ≥0∞)⁻¹ • ∑ _j ∈ T, ∑ π : Equiv.Perm ι,
      (Measure.pi (Function.update M i₀ P)).map (fun y t => y (π t))
      = ∑ π : Equiv.Perm ι, (Measure.pi (Function.update M i₀ P)).map (fun y t => y (π t)) := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.inv_mul_cancel hcard0 (ENNReal.natCast_ne_top _), one_smul]
  rw [← h2, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hπ : Measurable fun (y : ι → Z) t => y (π t) := by fun_prop
  have hrj : ∀ j, Measurable fun y : ι → Z => ENNReal.ofReal (r (y j)) := fun j =>
    (hr.comp (measurable_pi_apply j)).ennreal_ofReal
  ext S hS
  rw [Measure.smul_apply, Measure.finsetSum_apply, Measure.map_apply hπ hS,
    withDensity_apply _ (hπ hS)]
  have h3 : ∀ y : ι → Z, ENNReal.ofReal (sampleMean r T y)
      = (T.card : ℝ≥0∞)⁻¹ * ∑ j ∈ T, ENNReal.ofReal (r (y j)) := fun y => by
    rw [sampleMean, ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun j _ => hr0 _, div_eq_mul_inv, mul_comm]
  simp_rw [h3]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hrj j),
    lintegral_finsetSum _ fun j _ => hrj j, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply hπ hS, withDensity_apply _ (hπ hS)]

lemma measurable_sampleMean {ι : Type*} {r : Z → ℝ} (hr : Measurable r) (T : Finset ι) :
    Measurable (sampleMean r T : (ι → Z) → ℝ) := by
  unfold sampleMean
  fun_prop

/-- The mean of `r` over `T` depends only on the coordinates in `T`. -/
private lemma lintegral_sampleMean_congr {ι : Type*} [Fintype ι] (M N : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (M i)] [∀ i, IsProbabilityMeasure (N i)] {r : Z → ℝ}
    (hr : Measurable r) {T : Finset ι} (hMN : ∀ j ∈ T, M j = N j) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y, h (sampleMean r T y) ∂(Measure.pi M) = ∫⁻ y, h (sampleMean r T y) ∂(Measure.pi N) := by
  have hm : Measurable fun v : T → Z => h ((∑ i, r (v i)) / T.card) := by fun_prop
  have key : ∀ M : ι → Measure Z, (∀ i, IsProbabilityMeasure (M i)) →
      ∫⁻ y, h (sampleMean r T y) ∂(Measure.pi M)
        = ∫⁻ v, h ((∑ i, r (v i)) / T.card) ∂(Measure.pi fun i : T => M i) := fun M _ => by
    rw [← Measure.infinitePi_map_restrict, Measure.infinitePi_eq_pi,
      lintegral_map hm (Finset.measurable_restrict T)]
    refine lintegral_congr fun y => ?_
    rw [sampleMean, ← Finset.sum_coe_sort T fun i => r (y i)]
    rfl
  rw [key M inferInstance, key N inferInstance]
  congr 2
  funext i
  exact hMN i i.2

/-- Expansion of the law of the shuffled reports over the set `S`. -/
private lemma shuffleLaw_expand {m : ℕ} (K L : Fin (m + 1) → Measure Z)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)] {Q : Measure Z}
    [IsProbabilityMeasure Q] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hL : ∀ i, K i = ENNReal.ofReal γ • Q + ENNReal.ofReal (1 - γ) • L i) (i₀ : Fin (m + 1))
    (R : Measure Z) [IsFiniteMeasure R] :
    shuffleLaw (Function.update K i₀ R)
      = ((m + 1)! : ℝ≥0∞)⁻¹ • ∑ S ∈ (Finset.univ.erase i₀).powerset,
        ENNReal.ofReal (binWeight γ m S) • ∑ π : Equiv.Perm (Fin (m + 1)),
          (Measure.pi (Function.update (blanketFam Q L (insert i₀ S)) i₀ R)).map
            fun y t => y (π t) := by
  have := isFiniteMeasure_update K i₀ R
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)), Measurable fun (y : Fin (m + 1) → Z) t => y (π t) :=
    fun π => by fun_prop
  rw [shuffleLaw]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← pi_map_perm (Function.update K i₀ R) π, pi_update_expand K L hγ0 hγ1 hL i₀ R,
    Measure.map_finset_sum (hπ π).aemeasurable]
  exact Finset.sum_congr rfl fun S _ => Measure.map_smul _ (hπ π).aemeasurable

/-- **Reduction to the common part.** Each user, also user `i₀`, has the common part `γ • Q`. The left side
compares the runs where user `i₀` sends a report with law `P = r • Q` or with law `Q`. The right
side is the mean over the set `S` of the other users that use the common part. -/
theorem klDiv_shuffleLaw_le {m : ℕ} (K : Fin (m + 1) → Measure Z)
    [∀ i, IsProbabilityMeasure (K i)] {Q : Measure Z} [IsProbabilityMeasure Q] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hQ : ∀ i, ENNReal.ofReal γ • Q ≤ K i) {r : Z → ℝ}
    (hr : Measurable r) {C : ℝ} (hr0 : ∀ z, 0 ≤ r z) (hrC : ∀ z, r z ≤ C)
    (i₀ : Fin (m + 1)) (hK : K i₀ = Q.withDensity fun z => ENNReal.ofReal (r z)) :
    klDiv (shuffleLaw K) (shuffleLaw (Function.update K i₀ Q))
      ≤ ENNReal.ofReal (∑ S ∈ (Finset.univ.erase i₀).powerset, binWeight γ m S *
        ∫ u, klFun (sampleMean r (insert i₀ S) u) ∂(Measure.pi fun _ : Fin (m + 1) => Q)) := by
  choose L hLp hL using fun i => exists_rest hγ0 hγ1 (hQ i)
  set P := Q.withDensity fun z => ENNReal.ofReal (r z) with hP
  have hPp : IsProbabilityMeasure P := hK ▸ inferInstance
  have hc0 : ((m + 1)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  have hcinv : ((m + 1)! : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
  have hw0 : ∀ S : Finset (Fin (m + 1)), 0 ≤ binWeight γ m S := fun S =>
    mul_nonneg (pow_nonneg hγ0.le _) (pow_nonneg (by linarith) _)
  have hs0 : ∀ (T : Finset (Fin (m + 1))) (y : Fin (m + 1) → Z), 0 ≤ sampleMean r T y :=
    fun T y => div_nonneg (Finset.sum_nonneg fun i _ => hr0 _) (Nat.cast_nonneg _)
  have hC0 : 0 ≤ C := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure Q
    exact (hr0 z).trans (hrC z)
  have hsC : ∀ (T : Finset (Fin (m + 1))) (y : Fin (m + 1) → Z), sampleMean r T y ≤ C :=
    fun T y => by
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hC0 ?_
      refine (Finset.sum_le_sum fun i _ => hrC (y i)).trans ?_
      simp [mul_comm]
  have hB : ∀ S, ∀ j ∈ insert i₀ S, blanketFam Q L (insert i₀ S) j = Q := fun S j hj =>
    ite_eq_left hj
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)), Measurable fun (y : Fin (m + 1) → Z) t => y (π t) :=
    fun π => by fun_prop
  -- The index of the mixture is a permutation and a set of users. `ν` contains the weight.
  let s : Finset (Equiv.Perm (Fin (m + 1)) × Finset (Fin (m + 1))) :=
    Finset.univ ×ˢ (Finset.univ.erase i₀).powerset
  let ν : Equiv.Perm (Fin (m + 1)) × Finset (Fin (m + 1)) → Measure (Fin (m + 1) → Z) := fun a =>
    (((m + 1)! : ℝ≥0∞)⁻¹ * ENNReal.ofReal (binWeight γ m a.2)) •
      Measure.pi (blanketFam Q L (insert i₀ a.2))
  have hν : ∀ a, IsFiniteMeasure (ν a) := fun a =>
    Measure.smul_finite _ (ENNReal.mul_ne_top hcinv ENNReal.ofReal_ne_top)
  have h1 : shuffleLaw (Function.update K i₀ Q)
      = ∑ a ∈ s, (ν a).map (fun y t => y (a.1 t)) := by
    rw [shuffleLaw_expand K L hγ0 hγ1 hL i₀ Q, Finset.sum_product_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hu : Function.update (blanketFam Q L (insert i₀ S)) i₀ Q
        = blanketFam Q L (insert i₀ S) :=
      Function.update_eq_self_iff.2 (hB S i₀ (Finset.mem_insert_self _ _)).symm
    rw [hu]
    exact (Measure.map_smul _ (hπ π).aemeasurable).symm
  have h2 : shuffleLaw K = ∑ a ∈ s, ((ν a).withDensity
      fun y => ENNReal.ofReal (sampleMean r (insert i₀ a.2) y)).map (fun y t => y (a.1 t)) := by
    have hu : K = Function.update K i₀ P := by rw [← hK, Function.update_eq_self]
    conv_lhs => rw [hu]
    rw [shuffleLaw_expand K L hγ0 hγ1 hL i₀ P, Finset.sum_product_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_perm_exchange _ hr hr0 (Finset.mem_insert_self i₀ S) (hB S), smul_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [withDensity_smul_measure]
    exact (Measure.map_smul _ (hπ π).aemeasurable).symm
  rw [h1, h2]
  refine (klDiv_sum_map_le s ν (fun a => sampleMean r (insert i₀ a.2))
    (fun a => measurable_sampleMean hr _) (fun a => hs0 _) (fun a => hsC _)
    (fun a y t => y (a.1 t)) (fun a => hπ a.1)).trans (le_of_eq ?_)
  -- The integrand depends only on the reports from the common part.
  have h3 : ∀ S : Finset (Fin (m + 1)),
      ∫⁻ y, ENNReal.ofReal (klFun (sampleMean r (insert i₀ S) y))
          ∂(Measure.pi (blanketFam Q L (insert i₀ S)))
        = ENNReal.ofReal (∫ u, klFun (sampleMean r (insert i₀ S) u)
          ∂(Measure.pi fun _ : Fin (m + 1) => Q)) := fun S => by
    rw [lintegral_sampleMean_congr _ (fun _ => Q) hr (hB S)
      (h := fun x => ENNReal.ofReal (klFun x)) measurable_klFun.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal]
    · obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
        continuous_klFun.continuousOn
      exact Integrable.of_bound
        (measurable_klFun.comp (measurable_sampleMean hr _)).aestronglyMeasurable D
        (ae_of_all _ fun u => hD _ ⟨hs0 _ u, hsC _ u⟩)
    · exact ae_of_all _ fun u => klFun_nonneg (hs0 _ u)
  rw [ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hw0 S)
    (integral_nonneg fun u => klFun_nonneg (hs0 _ u)), Finset.sum_product_right]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [ν, lintegral_smul_measure, h3, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (hw0 S), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

end DPLean
