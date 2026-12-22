import DPLean.OneDirection.ImpliedParameter
import DPLean.Shuffle.Functional

/-!
# The stronger clone theorem for all local randomizers

Feldman, McMillan and Talwar (arXiv 2208.04591, SODA 2023) stated a general bound for shuffling
(Theorem 3.1). Their errata (October 2023) report an error in the proof and prove the bound for a
restricted class only. They conjecture that the general bound holds. `stronger_clone` proves it for
each adaptive sequence of `ε₀`-DP local randomizers.

The model is the model of the paper: a uniform hidden permutation of the users, and then one report
for each position. The randomizer of a position can depend on the earlier reports, but not on the
identity of the user. The conclusion compares the hockey-stick divergences for all real `ε`. The
extension to other divergences (by a theorem of Blackwell) is not formalised.

`shuffle_dominated` is a more general form with the parameters `(p, β, q)`. The comparison pair is
the shuffled run of one randomizer with three inputs that satisfies the three conditions. So these
conditions alone do not give a smaller bound. This randomizer is in general not a local DP
randomizer, because the ordinary input can have mass where the two target laws have none.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

namespace DPLean

/-! ### General lemmas on the hockey-stick divergence and on ordered runs -/

section CloneGeneral

/-- Outside of the range `1 / c < e^ε < c` a pair of probability measures with ratio at most `c`
has the smallest possible divergence. -/
private lemma Clone.hockeyStick_le_of_ratio {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A B : Measure Ω'}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {c : ℝ} (hc : 0 < c)
    (hAB : ∀ S, MeasurableSet S → A S ≤ ENNReal.ofReal c * B S)
    (hBA : ∀ S, MeasurableSet S → B S ≤ ENNReal.ofReal c * A S) {ε : ℝ}
    (hε : c ≤ Real.exp ε ∨ Real.exp ε * c ≤ 1) :
    hockeyStick ε A B ≤ hockeyStick ε P Q := by
  rcases hε with hε | hε
  · -- the divergence is zero
    refine (hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)).trans zero_le
    rw [add_zero]
    exact (hAB S hS).trans (by gcongr)
  · refine le_trans ?_ (ofReal_one_sub_exp_le_hockeyStick (P := P) (Q := Q) ε)
    have hγ := Real.exp_pos ε
    have hc1 : 1 ≤ c := by
      have h := hAB univ MeasurableSet.univ
      rw [measure_univ, measure_univ, mul_one] at h
      simpa using h
    have h1 : 0 ≤ 1 - Real.exp ε := by nlinarith
    refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
    have h := hBA Sᶜ hS.compl
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity), probReal_compl_eq_one_sub hS,
      probReal_compl_eq_one_sub hS] at h
    rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul hγ.le,
      ← ENNReal.ofReal_add (by positivity) h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 0 ≤ 1 - A.real S := by linarith [measureReal_le_one (μ := A) (s := S)]
    nlinarith [mul_le_mul_of_nonneg_left h hγ.le, mul_le_mul_of_nonneg_right hε h2]

/-- A real bound for each event is a bound for the divergence. -/
private lemma Clone.hockeyStick_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {A B : Measure Ω}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {ε v : ℝ} (hv : 0 ≤ v)
    (h : ∀ S, MeasurableSet S → A.real S - Real.exp ε * B.real S ≤ v) :
    hockeyStick ε A B ≤ ENNReal.ofReal v := by
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ← ENNReal.ofReal_add (by positivity) hv]
  exact ENNReal.ofReal_le_ofReal (by linarith [h S hS])

/-- One event gives a lower bound for the divergence. -/
private lemma Clone.ofReal_le_hockeyStick {Ω : Type*} [MeasurableSpace Ω] {A B : Measure Ω}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {ε v : ℝ} {S : Set Ω}
    (hS : MeasurableSet S) (h : v ≤ A.real S - Real.exp ε * B.real S) :
    ENNReal.ofReal v ≤ hockeyStick ε A B := by
  have h1 := apply_le_hockeyStick ε A B hS
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos ε).le] at h1
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_left.2 h1

variable {Y : Type*} [MeasurableSpace Y]

private lemma Clone.adaptiveRun_congr {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y} {T : ℕ}
    (h : ∀ t < T, κ t = κ' t) : adaptiveRun κ T = adaptiveRun κ' T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [adaptiveRun, adaptiveRun, ih fun t ht => h t (by omega), h T (by omega)]

/-- If two runs differ in the step `j` only and the ratio of this step is at most `c`, then the
ratio of the runs is at most `c`. -/
private lemma Clone.adaptiveRun_le {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y}
    [∀ t, IsMarkovKernel (κ t)] [∀ t, IsMarkovKernel (κ' t)] {c : ℝ≥0∞} (hc : 1 ≤ c) {j n : ℕ}
    (hne : ∀ t < n, t ≠ j → κ t = κ' t)
    (hj : ∀ h S, MeasurableSet S → κ j h S ≤ c * κ' j h S) {S : Set (Fin n → Y)}
    (hS : MeasurableSet S) : adaptiveRun κ n S ≤ c * adaptiveRun κ' n S := by
  induction n with
  | zero => exact le_mul_of_one_le_left zero_le hc
  | succ T ih =>
    rw [adaptiveRun, adaptiveRun, Measure.map_apply measurable_snoc hS,
      Measure.map_apply measurable_snoc hS, Measure.compProd_apply (measurable_snoc hS),
      Measure.compProd_apply (measurable_snoc hS)]
    have hm : ∀ (η : Kernel (Fin T → Y) Y) [IsMarkovKernel η], Measurable fun a =>
        η a (Prod.mk a ⁻¹' ((fun p => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) ⁻¹' S)) := fun η _ =>
      Kernel.measurable_kernel_prodMk_left (measurable_snoc hS)
    by_cases hT : T = j
    · subst hT
      rw [Clone.adaptiveRun_congr fun t ht => hne t (by omega) (by omega),
        ← lintegral_const_mul _ (hm _)]
      exact lintegral_mono fun a => hj a _ ((measurable_snoc hS).preimage measurable_prodMk_left)
    · rw [hne T (by omega) hT, ← smul_eq_mul, ← lintegral_smul_measure]
      refine lintegral_mono' (Measure.le_iff.2 fun U hU => ?_) le_rfl
      exact ih (fun t ht => hne t (by omega)) hU

end CloneGeneral

/-! ### The comparison protocol with four symbols -/

/-- The report of a user in the comparison protocol. `some true` is the differing user with data
`a`, `some false` is the same user with data `b`, `none` is another user. -/
noncomputable def cloneSymbol (p q β : ℝ) : Option Bool → Measure (Fin 4)
  | some true => ENNReal.ofReal (q * cloneR p q β) • Measure.dirac 0
      + ENNReal.ofReal (q / p * cloneR p q β) • Measure.dirac 1
      + ENNReal.ofReal (q * cloneS p q β) • Measure.dirac 2
  | some false => ENNReal.ofReal (q / p * cloneR p q β) • Measure.dirac 0
      + ENNReal.ofReal (q * cloneR p q β) • Measure.dirac 1
      + ENNReal.ofReal (q * cloneS p q β) • Measure.dirac 2
  | none => ENNReal.ofReal (cloneR p q β) • Measure.dirac 0
      + ENNReal.ofReal (cloneR p q β) • Measure.dirac 1
      + ENNReal.ofReal (cloneS p q β) • Measure.dirac 2
      + ENNReal.ofReal (1 - 2 * cloneR p q β - cloneS p q β) • Measure.dirac 3

/-- The density of the differing user with respect to the law of another user. -/
private noncomputable def Clone.dens (p q : ℝ) : Option Bool → Fin 4 → ℝ
  | some true => ![q, q / p, q, 0]
  | some false => ![q / p, q, q, 0]
  | none => ![1, 1, 1, 1]

/-- The law of the symbol of another user. -/
private noncomputable def Clone.wt (p q β : ℝ) : Fin 4 → ℝ :=
  ![cloneR p q β, cloneR p q β, cloneS p q β, 1 - 2 * cloneR p q β - cloneS p q β]

private lemma Clone.symbol_apply (p q β : ℝ) (u : Option Bool) (S : Set (Fin 4)) :
    cloneSymbol p q β u S
      = ∑ i, ENNReal.ofReal (Clone.dens p q u i * Clone.wt p q β i) * S.indicator 1 i := by
  rcases u with _ | _ | _ <;> simp [cloneSymbol, Clone.dens, Clone.wt, Fin.sum_univ_four]

private lemma Clone.rest_nonneg {p q β : ℝ} (h : CloneParams p q β) :
    0 ≤ 1 - 2 * cloneR p q β - cloneS p q β := by
  have hq : 0 < q := by linarith [h.beta_nonneg, h.one_add_beta_le]
  have h1 : (1 + β) / q ≤ 1 := (div_le_one hq).2 h.one_add_beta_le
  linarith [h.two_mul_cloneR_add_cloneS]

private lemma Clone.wt_nonneg {p q β : ℝ} (h : CloneParams p q β) (i : Fin 4) :
    0 ≤ Clone.wt p q β i := by
  have h1 := h.cloneR_nonneg
  have h2 := h.cloneS_nonneg
  have h3 := Clone.rest_nonneg h
  fin_cases i <;> simp [Clone.wt] <;> linarith

private lemma Clone.dens_nonneg {p q β : ℝ} (h : CloneParams p q β) (u : Option Bool)
    (i : Fin 4) : 0 ≤ Clone.dens p q u i := by
  have hp : 0 < p := by linarith [h.one_lt_p]
  have hq : 0 < q := by linarith [h.beta_nonneg, h.one_add_beta_le]
  have := div_pos hq hp
  rcases u with _ | _ | _ <;> fin_cases i <;> simp [Clone.dens] <;> positivity

/-- The mass of the differing user is `1`. -/
private lemma Clone.mass {p q β : ℝ} (h : CloneParams p q β) :
    q * cloneR p q β + q / p * cloneR p q β + q * cloneS p q β = 1 := by
  have hp : 0 < p := by linarith [h.one_lt_p]
  have hp1 : p - 1 ≠ 0 := by linarith [h.one_lt_p]
  have hq : 0 < q := by linarith [h.beta_nonneg, h.one_add_beta_le]
  rw [cloneR, cloneS]
  field_simp
  ring

lemma CloneParams.isProbabilityMeasure_cloneSymbol {p q β : ℝ} (h : CloneParams p q β)
    (u : Option Bool) : IsProbabilityMeasure (cloneSymbol p q β u) := by
  refine ⟨?_⟩
  rw [Clone.symbol_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (Clone.dens_nonneg h u i) (Clone.wt_nonneg h i), ← ENNReal.ofReal_one]
  congr 1
  have := Clone.mass h
  rcases u with _ | _ | _ <;> simp [Clone.dens, Clone.wt, Fin.sum_univ_four] <;> linarith

/-- Inequalities of the weights give inequalities of the measures. -/
private lemma Clone.symbol_le {p q β : ℝ} (u v : Option Bool) {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, Clone.dens p q u i * Clone.wt p q β i
      ≤ c * (Clone.dens p q v i * Clone.wt p q β i)) (S : Set (Fin 4)) :
    cloneSymbol p q β u S ≤ ENNReal.ofReal c * cloneSymbol p q β v S := by
  rw [Clone.symbol_apply, Clone.symbol_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hd i)) le_rfl

/-- The comparison protocol is itself in the class: it satisfies the same conditions. So the
bound of `shuffle_dominated` is tight for the parameters `(p, β, q)`. -/
theorem cloneSymbol_variationRatio {p q β : ℝ} (h : CloneParams p q β) {ι : Type*} :
    VariationRatio p q β (cloneSymbol p q β (some true)) (cloneSymbol p q β (some false))
      (fun _ : ι => cloneSymbol p q β none) := by
  have hp1 := h.one_lt_p
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith [h.beta_nonneg, h.one_add_beta_le]
  have e1 : p * (q / p) = q := by field_simp
  have h1 : q / p ≤ q := div_le_self hq.le hp1.le
  have h2 : q ≤ p * q := by nlinarith
  have key : ∀ (u v : Option Bool) (c : ℝ), 0 ≤ c →
      (∀ i, Clone.dens p q u i ≤ c * Clone.dens p q v i) → ∀ S : Set (Fin 4),
      cloneSymbol p q β u S ≤ ENNReal.ofReal c * cloneSymbol p q β v S := fun u v c hc hd S =>
    Clone.symbol_le u v hc (fun i => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hd i) (Clone.wt_nonneg h i)) S
  refine ⟨fun S _ => key _ _ p hp.le (fun i => ?_) S, fun S _ => key _ _ p hp.le (fun i => ?_) S,
    fun S _ => ?_, fun _ S _ => key _ _ q hq.le (fun i => ?_) S,
    fun _ S _ => key _ _ q hq.le (fun i => ?_) S⟩
  · fin_cases i <;> simp [Clone.dens, e1] <;> linarith
  · fin_cases i <;> simp [Clone.dens, e1] <;> linarith
  · -- the total variation: only symbol `0` contributes
    have hβ : q * cloneR p q β = q / p * cloneR p q β + β := by
      have hp2 : p - 1 ≠ 0 := by linarith
      rw [cloneR]
      field_simp
      ring
    have h3 : q / p * cloneR p q β ≤ q * cloneR p q β := by
      gcongr
      exact h.cloneR_nonneg
    rw [Clone.symbol_apply, Clone.symbol_apply]
    simp only [Fin.sum_univ_four, Clone.dens, Clone.wt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      ENNReal.ofReal_zero, add_zero]
    have h4 : ENNReal.ofReal (q * cloneR p q β) * S.indicator 1 (0 : Fin 4)
        ≤ ENNReal.ofReal (q / p * cloneR p q β) * S.indicator 1 0 + ENNReal.ofReal β := by
      by_cases h0 : (0 : Fin 4) ∈ S
      · simp only [indicator_of_mem h0, Pi.one_apply, mul_one]
        rw [hβ]
        exact ENNReal.ofReal_add_le
      · simp [indicator_of_notMem h0]
    calc _ ≤ (ENNReal.ofReal (q / p * cloneR p q β) * S.indicator 1 (0 : Fin 4)
            + ENNReal.ofReal β)
          + ENNReal.ofReal (q * cloneR p q β) * S.indicator 1 1
          + ENNReal.ofReal (q * cloneS p q β) * S.indicator 1 2 := by gcongr
      _ = _ := by ring
  · fin_cases i <;> simp [Clone.dens] <;> linarith
  · fin_cases i <;> simp [Clone.dens] <;> linarith

/-- The shuffled run of the comparison protocol with `m + 1` users; user `0` is the differing
user. -/
noncomputable def cloneRun (p q β : ℝ) (m : ℕ) (b : Bool) : Measure (Fin (m + 1) → Fin 4) :=
  shuffleRun (fun _ u => Kernel.const _ (cloneSymbol p q β u))
    (Fin.cons (some b) fun _ => none : Fin (m + 1) → Option Bool)

/-- For constant kernels the probability of one transcript is a product. -/
private lemma Clone.adaptiveRun_const_singleton (ν : ℕ → Measure (Fin 4))
    [∀ t, IsProbabilityMeasure (ν t)] {n : ℕ} (s : Fin n → Fin 4) :
    adaptiveRun (fun t => Kernel.const _ (ν t)) n {s} = ∏ t : Fin n, ν t {s t} := by
  induction n with
  | zero =>
    rw [adaptiveRun, Subsingleton.elim s Fin.elim0]
    simp
  | succ n ih =>
    have hpre : (fun p : (Fin n → Fin 4) × Fin 4 => (Fin.snoc p.1 p.2 : Fin (n + 1) → Fin 4)) ⁻¹'
        {s} = {Fin.init s} ×ˢ {s (Fin.last n)} := by
      ext ⟨a, b⟩
      simp only [mem_preimage, mem_singleton_iff, mem_prod]
      constructor
      · rintro rfl
        simp
      · rintro ⟨rfl, rfl⟩
        exact Fin.snoc_init_self s
    rw [adaptiveRun, Measure.map_apply measurable_snoc (measurableSet_singleton s), hpre,
      Measure.compProd_const, Measure.prod_prod, ih, Fin.prod_univ_castSucc]
    rfl

/-- The probability of one transcript of the comparison protocol. The first factor is the mean of
the density of the differing user over the positions. -/
private lemma Clone.cloneRun_real_singleton {p q β : ℝ} (h : CloneParams p q β) (m : ℕ) (b : Bool)
    (s : Fin (m + 1) → Fin 4) :
    (m + 1 : ℝ) * (cloneRun p q β m b).real {s}
      = (∑ j, Clone.dens p q (some b) (s j)) * ∏ t, Clone.wt p q β (s t) := by
  have := h.isProbabilityMeasure_cloneSymbol
  set x : Fin (m + 1) → Option Bool := Fin.cons (some b) fun _ => none with hx
  -- one symbol
  have hsym : ∀ u z, (cloneSymbol p q β u).real {z} = Clone.dens p q u z * Clone.wt p q β z := by
    intro u z
    rw [measureReal_def, Clone.symbol_apply, Finset.sum_eq_single z]
    · simp [mul_nonneg (Clone.dens_nonneg h u z) (Clone.wt_nonneg h z)]
    · intro i _ hi
      simp [hi]
    · simp
  -- one permutation
  have hperm : ∀ π : Equiv.Perm (Fin (m + 1)),
      (adaptiveRun (fun t => Kernel.const (Fin t → Fin 4)
        (cloneSymbol p q β (x (π (Fin.ofNat (m + 1) t))))) (m + 1)).real {s}
        = Clone.dens p q (some b) (s (π⁻¹ 0)) * ∏ t, Clone.wt p q β (s t) := by
    intro π
    rw [measureReal_def, Clone.adaptiveRun_const_singleton
      (fun t => cloneSymbol p q β (x (π (Fin.ofNat (m + 1) t)))), ENNReal.toReal_prod]
    have h1 : ∀ t : Fin (m + 1),
        (cloneSymbol p q β (x (π (Fin.ofNat (m + 1) t))) {s t}).toReal
          = (if t = π⁻¹ 0 then Clone.dens p q (some b) (s t) else 1) * Clone.wt p q β (s t) := by
      intro t
      rw [← measureReal_def, hsym, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
      congr 1
      by_cases ht : t = π⁻¹ 0
      · subst ht
        simp [hx]
      · have h0 : π t ≠ 0 := fun h0 => ht (by rw [← h0]; simp)
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0
        have hd : ∀ z, Clone.dens p q none z = 1 := by
          intro z; fin_cases z <;> simp [Clone.dens]
        rw [ite_eq_right ht, ← hi, hx, Fin.cons_succ, hd]
    rw [Finset.prod_congr rfl fun t _ => h1 t, Finset.prod_mul_distrib]
    simp
  -- the sum over the permutations
  have hsum : ∀ f : Fin (m + 1) → ℝ, ∑ π : Equiv.Perm (Fin (m + 1)), f (π⁻¹ 0)
      = (m ! : ℝ) * ∑ j, f j := by
    intro f
    have e := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (m + 1)))) fun π => f (π 0)
    simp only [Equiv.inv_apply] at e
    rw [e, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    simp [Fintype.card_perm, Finset.mul_sum]
  rw [cloneRun, shuffleRun, measureReal_def, Measure.smul_apply, Measure.finsetSum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
  simp_rw [← measureReal_def]
  rw [Finset.sum_congr rfl fun π _ => hperm π, ← Finset.sum_mul,
    hsum fun j => Clone.dens p q (some b) (s j)]
  have hf : (m ! : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_one]
  field_simp

/-- The score of a symbol. -/
private noncomputable def Clone.score (p q γ : ℝ) (i : Fin 4) : ℝ :=
  Clone.dens p q (some true) i - γ * Clone.dens p q (some false) i

/-- The worst-case value is the mean of the positive part of the sum of the scores. -/
private lemma Clone.cloneValue_eq_sum (p q β γ : ℝ) (k : ℕ) (c : ℝ) :
    cloneValue p q β γ k c = ∑ s : Fin k → Fin 4,
      max (c + ∑ j, Clone.score p q γ (s j)) 0 * ∏ t, Clone.wt p q β (s t) := by
  induction k generalizing c with
  | zero => simp [cloneValue]
  | succ k ih =>
    rw [cloneValue, cloneStep, ← Equiv.sum_comp (Fin.consEquiv fun _ => Fin 4),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := k), Fin.prod_univ_succ (n := k),
      Fin.cons_zero, Fin.cons_succ]
    have h1 : ∀ i : Fin 4, ∑ s : Fin k → Fin 4,
        max (c + (Clone.score p q γ i + ∑ j, Clone.score p q γ (s j))) 0
          * (Clone.wt p q β i * ∏ t, Clone.wt p q β (s t))
        = Clone.wt p q β i * cloneValue p q β γ k (c + Clone.score p q γ i) := by
      intro i
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [add_assoc]
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_four]
    simp [Clone.wt, Clone.score, Clone.dens, mul_sub, mul_comm γ q]

/-- The divergence of the comparison protocol is at least the worst-case value `V_n(0) / n`. -/
theorem cloneValue_le_hockeyStick_cloneRun {p q β γ : ℝ} (hpar : CloneParams p q β)
    (hγ : 0 < γ) (m : ℕ) :
    ENNReal.ofReal (cloneValue p q β γ (m + 1) 0 / (m + 1))
      ≤ hockeyStick (Real.log γ) (cloneRun p q β m true) (cloneRun p q β m false) := by
  classical
  have := hpar.isProbabilityMeasure_cloneSymbol
  have : ∀ b, IsProbabilityMeasure (cloneRun p q β m b) := fun b => by
    rw [cloneRun]; infer_instance
  have hm : (0 : ℝ) < m + 1 := by positivity
  set S : Finset (Fin (m + 1) → Fin 4) :=
    Finset.univ.filter fun s => 0 < ∑ j, Clone.score p q γ (s j) with hS
  refine Clone.ofReal_le_hockeyStick (S := S) S.measurableSet ?_
  rw [Real.exp_log hγ, div_le_iff₀' hm, mul_sub, mul_left_comm, ← sum_measureReal_singleton,
    ← sum_measureReal_singleton, Finset.mul_sum, Finset.mul_sum]
  simp_rw [Clone.cloneRun_real_singleton hpar]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Clone.cloneValue_eq_sum, hS, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : ∑ j, Clone.score p q γ (s j) = ∑ j, Clone.dens p q (some true) (s j)
      - γ * ∑ j, Clone.dens p q (some false) (s j) := by
    simp only [Clone.score, Finset.sum_sub_distrib, Finset.mul_sum]
  split_ifs with h0
  · rw [zero_add, max_eq_left h0.le, h1]
    exact le_of_eq (by ring)
  · rw [zero_add, max_eq_right (not_lt.1 h0), zero_mul]

variable {𝒳 Z : Type*} [MeasurableSpace Z]

/-- The ratio of two shuffled runs is at most the ratio `c` of one step. -/
private lemma Clone.shuffleRun_le {c : ℝ≥0∞} (hc : 1 ≤ c)
    (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) [∀ t d, IsMarkovKernel (R t d)]
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i)
    (hR : ∀ t h S, MeasurableSet S → R t (x i₀) h S ≤ c * R t (y i₀) h S)
    {S : Set (Fin (m + 1) → Z)} (hS : MeasurableSet S) :
    shuffleRun R x S ≤ c * shuffleRun R y S := by
  rw [shuffleRun, shuffleRun, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm c]
  gcongr
  rw [Measure.finsetSum_apply, Measure.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun π _ => ?_
  refine Clone.adaptiveRun_le hc (j := (π.symm i₀ : Fin (m + 1))) (fun t ht hne => ?_)
    (fun h S hS => ?_) hS
  · have hπ : π (Fin.ofNat (m + 1) t) ≠ i₀ := by
      intro h
      apply hne
      rw [← h, Equiv.symm_apply_apply, Fin.val_ofNat, Nat.mod_eq_of_lt ht]
    simp only [hxy _ hπ]
  · have hπ : π (Fin.ofNat (m + 1) (π.symm i₀ : Fin (m + 1))) = i₀ := by simp
    simp only [hπ]
    exact hR _ h S hS

/-- Domination from the bound by the worst-case value and the ratio of the steps. -/
private lemma Clone.dominates_of_value {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {p q β : ℝ} (hpar : CloneParams p q β)
    (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) [∀ t d, IsMarkovKernel (R t d)]
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i)
    (hR : ∀ t h, VariationRatio p q β (R t (x i₀) h) (R t (y i₀) h)
      (fun i : {i // i ≠ i₀} => R t (x i) h))
    (hPQ : ∀ γ : ℝ, 0 < γ → ENNReal.ofReal (cloneValue p q β γ (m + 1) 0 / (m + 1))
      ≤ hockeyStick (Real.log γ) P Q) :
    Dominates P Q (shuffleRun R x) (shuffleRun R y) := by
  intro ε
  have hp := hpar.one_lt_p
  have hγ := Real.exp_pos ε
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp.le
  by_cases hε : p ≤ Real.exp ε ∨ Real.exp ε * p ≤ 1
  · exact Clone.hockeyStick_le_of_ratio (by linarith)
      (fun S hS => Clone.shuffleRun_le hp1 R x y i₀ hxy (fun t h => (hR t h).ab) hS)
      (fun S hS => Clone.shuffleRun_le hp1 R y x i₀ (fun i hi => (hxy i hi).symm)
        (fun t h => (hR t h).ba) hS) hε
  · push Not at hε
    refine le_trans ?_ (by simpa using hPQ _ hγ)
    have hm : (0 : ℝ) < m + 1 := by positivity
    refine Clone.hockeyStick_le_ofReal (div_nonneg (cloneValue_nonneg hpar _ _) hm.le)
      fun S hS => ?_
    rw [le_div_iff₀' hm]
    exact shuffleRun_le_cloneValue hpar hε.2.le hε.1.le R x y i₀ hxy hR hS

/-- **Corrected variation-ratio bound.** The comparison protocol dominates each shuffled adaptive
protocol whose randomizers satisfy, at each position and history, the `(p, β)`-variation condition
for the two inputs of the differing user, and the `q`-ratio condition against the other users. -/
theorem shuffle_dominated {p q β : ℝ} (hpar : CloneParams p q β)
    (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) [∀ t d, IsMarkovKernel (R t d)]
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i)
    (hR : ∀ t h, VariationRatio p q β (R t (x i₀) h) (R t (y i₀) h)
      (fun i : {i // i ≠ i₀} => R t (x i) h)) :
    Dominates (cloneRun p q β m true) (cloneRun p q β m false) (shuffleRun R x)
      (shuffleRun R y) := by
  have := hpar.isProbabilityMeasure_cloneSymbol
  have : ∀ b, IsProbabilityMeasure (cloneRun p q β m b) := fun b => by
    rw [cloneRun]; infer_instance
  exact Clone.dominates_of_value hpar R x y i₀ hxy hR fun γ hγ =>
    cloneValue_le_hockeyStick_cloneRun hpar hγ m

/-! ### The pair of the original theorem -/

/-- The law of `(A + Δ, C - A + 1 - Δ)` with `C ∼ Bin(m, 2 / (e^ε₀ + 1))`, `A ∼ Bin(C, 1 / 2)` and
`Δ ∼ Bern(w)`, for `0 ≤ ε₀` and `0 ≤ w ≤ 1`. -/
noncomputable def clonePair (ε₀ w : ℝ) (m : ℕ) : Measure (ℕ × ℕ) :=
  ∑ c ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (c + 1),
    ENNReal.ofReal ((m.choose c : ℝ) * (2 / (Real.exp ε₀ + 1)) ^ c
        * (1 - 2 / (Real.exp ε₀ + 1)) ^ (m - c) * ((c.choose a : ℝ) * (1 / 2) ^ c)) •
      (ENNReal.ofReal w • Measure.dirac (a + 1, c - a)
        + ENNReal.ofReal (1 - w) • Measure.dirac (a, c - a + 1))

/-- `P₀ = (A + Δ, C - A + 1 - Δ)` with `Δ ∼ Bern(e^ε₀ / (e^ε₀ + 1))`. -/
noncomputable def strongerCloneP (ε₀ : ℝ) (m : ℕ) : Measure (ℕ × ℕ) :=
  clonePair ε₀ (Real.exp ε₀ / (Real.exp ε₀ + 1)) m

/-- `P₁ = (A + 1 - Δ, C - A + Δ)` with the same `Δ`. -/
noncomputable def strongerCloneQ (ε₀ : ℝ) (m : ℕ) : Measure (ℕ × ℕ) :=
  clonePair ε₀ (1 / (Real.exp ε₀ + 1)) m

section ClonePair

/-- The binomial sum `∑ C(u, i) g(i, u - i)`. -/
private noncomputable def Clone.binSum (u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal u, (u.choose ij.1 : ℝ) * g ij.1 ij.2

/-- The mean of `g(I, J)`, where `I` and `J` are the numbers of the symbols `0` and `1` among `k`
independent users; each of the two symbols has probability `r`. -/
private noncomputable def Clone.mean (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
    (k.choose uv.1 : ℝ) * (r ^ uv.1 * (1 - 2 * r) ^ uv.2 * Clone.binSum uv.1 g)

private lemma Clone.binSum_succ (u : ℕ) (g : ℕ → ℕ → ℝ) :
    Clone.binSum (u + 1) g
      = Clone.binSum u (fun i j => g (i + 1) j) + Clone.binSum u fun i j => g i (j + 1) := by
  rw [Clone.binSum, Finset.sum_antidiagonal_choose_succ_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]

private lemma Clone.binSum_add (u : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    Clone.binSum u (fun i j => a * g i j + b * g' i j)
      = a * Clone.binSum u g + b * Clone.binSum u g' := by
  simp only [Clone.binSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma Clone.mean_add (r : ℝ) (k : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    Clone.mean r k (fun i j => a * g i j + b * g' i j)
      = a * Clone.mean r k g + b * Clone.mean r k g' := by
  simp only [Clone.mean, Clone.binSum_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma Clone.mean_zero (r : ℝ) (g : ℕ → ℕ → ℝ) : Clone.mean r 0 g = g 0 0 := by
  simp [Clone.mean, Clone.binSum]

/-- Split off one user. -/
private lemma Clone.mean_succ (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    Clone.mean r (k + 1) g = r * Clone.mean r k (fun i j => g (i + 1) j)
      + r * Clone.mean r k (fun i j => g i (j + 1)) + (1 - 2 * r) * Clone.mean r k g := by
  rw [Clone.mean, Finset.sum_antidiagonal_choose_succ_mul
    fun u v => r ^ u * (1 - 2 * r) ^ v * Clone.binSum u g]
  have h : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose ij.2 : ℝ) = k.choose ij.1 := fun ij hij => by
    rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]
  have h' : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.2 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2 * Clone.binSum (ij.1 + 1) g)
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.1 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2
          * (Clone.binSum ij.1 (fun i j => g (i + 1) j)
            + Clone.binSum ij.1 fun i j => g i (j + 1))) :=
    Finset.sum_congr rfl fun ij hij => by rw [h ij hij, Clone.binSum_succ]
  rw [h']
  simp only [Clone.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma Clone.mean_one (r : ℝ) (k : ℕ) : Clone.mean r k (fun _ _ => 1) = 1 := by
  induction k with
  | zero => rw [Clone.mean_zero]
  | succ k ih => rw [Clone.mean_succ, ih]; ring

/-- The size-bias identity for the first number. -/
private lemma Clone.mean_fst_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    Clone.mean r (k + 1) (fun i j => (i : ℝ) * g i j)
      = (k + 1) * r * Clone.mean r k fun i j => g (i + 1) j := by
  induction k generalizing g with
  | zero => simp [Clone.mean_succ, Clone.mean_zero]
  | succ k ih =>
    have h : Clone.mean r (k + 1) (fun i j => ((i + 1 : ℕ) : ℝ) * g (i + 1) j)
        = Clone.mean r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
          + Clone.mean r (k + 1) fun i j => g (i + 1) j := by
      have := Clone.mean_add r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
        (fun i j => g (i + 1) j) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [Clone.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := Clone.mean_succ r k fun i j => g (i + 1) j
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The size-bias identity for the second number. -/
private lemma Clone.mean_snd_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    Clone.mean r (k + 1) (fun i j => (j : ℝ) * g i j)
      = (k + 1) * r * Clone.mean r k fun i j => g i (j + 1) := by
  induction k generalizing g with
  | zero => simp [Clone.mean_succ, Clone.mean_zero]
  | succ k ih =>
    have h : Clone.mean r (k + 1) (fun i j => ((j + 1 : ℕ) : ℝ) * g i (j + 1))
        = Clone.mean r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
          + Clone.mean r (k + 1) fun i j => g i (j + 1) := by
      have := Clone.mean_add r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
        (fun i j => g i (j + 1)) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [Clone.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := Clone.mean_succ r k fun i j => g i (j + 1)
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The probability of an event under `clonePair`. -/
private lemma Clone.clonePair_real {ε₀ w : ℝ} (hε₀ : 0 ≤ ε₀) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (m : ℕ)
    (S : Set (ℕ × ℕ)) :
    (clonePair ε₀ w m).real S = Clone.mean (1 / (Real.exp ε₀ + 1)) m
      fun i j => w * S.indicator 1 (i + 1, j) + (1 - w) * S.indicator 1 (i, j + 1) := by
  have he := Real.one_le_exp hε₀
  have hr : 0 ≤ 2 / (Real.exp ε₀ + 1) := by positivity
  have hr1 : 0 ≤ 1 - 2 / (Real.exp ε₀ + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hw : 0 ≤ 1 - w := by linarith
  have hind : ∀ z : ℕ × ℕ, (S.indicator (1 : ℕ × ℕ → ℝ≥0∞) z).toReal
      = S.indicator (1 : ℕ × ℕ → ℝ) z := by
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  have hfin : ∀ z : ℕ × ℕ, S.indicator (1 : ℕ × ℕ → ℝ≥0∞) z ≠ ∞ := by
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [measureReal_def, clonePair]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply]
  rw [ENNReal.toReal_sum fun c _ => ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hfin _),
      ENNReal.mul_ne_top (by simp) (hfin _)⟩)]
  rw [Clone.mean, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hfin _),
      ENNReal.mul_ne_top (by simp) (hfin _)⟩)]
  rw [Clone.binSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hfin _))
    (ENNReal.mul_ne_top (by simp) (hfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul, hind, hind,
    ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (2 / (Real.exp ε₀ + 1)) ^ c * (1 / 2) ^ c = (1 / (Real.exp ε₀ + 1)) ^ c := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : 1 - 2 * (1 / (Real.exp ε₀ + 1)) = 1 - 2 / (Real.exp ε₀ + 1) := by ring
  rw [e2, ← e1]
  ring

private lemma Clone.isProbabilityMeasure_clonePair {ε₀ w : ℝ} (hε₀ : 0 ≤ ε₀) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (m : ℕ) : IsProbabilityMeasure (clonePair ε₀ w m) := by
  have h := Clone.clonePair_real hε₀ hw0 hw1 m univ
  have h1 : (fun _ _ : ℕ => w * (1 : ℝ) + (1 - w) * 1) = fun _ _ => 1 := by
    funext _ _; ring
  simp only [indicator_univ, Pi.one_apply] at h
  rw [h1, Clone.mean_one, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact ⟨h⟩

end ClonePair

instance strongerCloneP_isProbabilityMeasure (ε₀ : ℝ) (m : ℕ) [Fact (0 ≤ ε₀)] :
    IsProbabilityMeasure (strongerCloneP ε₀ m) := by
  have he := Real.exp_pos ε₀
  exact Clone.isProbabilityMeasure_clonePair Fact.out (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) m

instance strongerCloneQ_isProbabilityMeasure (ε₀ : ℝ) (m : ℕ) [Fact (0 ≤ ε₀)] :
    IsProbabilityMeasure (strongerCloneQ ε₀ m) := by
  have he := Real.exp_pos ε₀
  exact Clone.isProbabilityMeasure_clonePair Fact.out (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) m

/-- For `p = q = e^ε₀` and the largest `β`, the symbol `2` has probability `0`. -/
private lemma Clone.cloneValue_eq_mean {e γ : ℝ} (he : 1 < e) (k : ℕ) (c : ℝ) :
    cloneValue e e ((e - 1) / (e + 1)) γ k c = Clone.mean (1 / (e + 1)) k
      fun i j => max (c + ((e - γ) * i + (1 - γ * e) * j)) 0 := by
  have h1 : e - 1 ≠ 0 := by linarith
  have h2 : e + 1 ≠ 0 := by linarith
  have h3 : e ≠ 0 := by linarith
  have hr : cloneR e e ((e - 1) / (e + 1)) = 1 / (e + 1) := by
    rw [cloneR]; field_simp
  have hs : cloneS e e ((e - 1) / (e + 1)) = 0 := by
    rw [cloneS]; field_simp; ring
  induction k generalizing c with
  | zero => simp [cloneValue, Clone.mean_zero]
  | succ k ih =>
    rw [cloneValue, cloneStep, hr, hs, ih, ih, ih, ih, Clone.mean_succ, div_self h3]
    have e1 : ∀ i j : ℕ, c + (e - γ * 1) + ((e - γ) * i + (1 - γ * e) * j)
        = c + ((e - γ) * (i + 1 : ℕ) + (1 - γ * e) * j) := by
      intro i j; push_cast; ring
    have e2 : ∀ i j : ℕ, c + (1 - γ * e) + ((e - γ) * i + (1 - γ * e) * j)
        = c + ((e - γ) * i + (1 - γ * e) * (j + 1 : ℕ)) := by
      intro i j; push_cast; ring
    simp only [e1, e2]
    ring

/-- The divergence of the pair of the original theorem is at least the worst-case value with `p = q = e^ε₀` and
`β = (e^ε₀ - 1) / (e^ε₀ + 1)`. -/
theorem cloneValue_le_hockeyStick_strongerClone {ε₀ γ : ℝ} (hε₀ : 0 < ε₀) (hγ : 0 < γ) (m : ℕ) :
    ENNReal.ofReal (cloneValue (Real.exp ε₀) (Real.exp ε₀)
        ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) γ (m + 1) 0 / (m + 1))
      ≤ hockeyStick (Real.log γ) (strongerCloneP ε₀ m) (strongerCloneQ ε₀ m) := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀.le⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hexp := Real.exp_pos ε₀
  set e := Real.exp ε₀ with he
  have he1 : e + 1 ≠ 0 := by positivity
  set S : Set (ℕ × ℕ) := {z | 0 < (e - γ) * z.1 + (1 - γ * e) * z.2} with hS
  refine Clone.ofReal_le_hockeyStick (S := S) (MeasurableSet.of_discrete) ?_
  rw [Real.exp_log hγ, div_le_iff₀' hm, strongerCloneP, strongerCloneQ,
    Clone.clonePair_real hε₀.le (by positivity) ((div_le_one (by positivity)).2 (by linarith)),
    Clone.clonePair_real hε₀.le (by positivity) ((div_le_one (by positivity)).2 (by linarith)),
    Clone.cloneValue_eq_mean (Real.one_lt_exp_iff.2 hε₀), ← he]
  -- the positive part is the score on the event `S`
  have h1 : (fun i j : ℕ => max (0 + ((e - γ) * (i : ℝ) + (1 - γ * e) * j)) 0)
      = fun i j : ℕ => (e - γ) * ((i : ℝ) * S.indicator 1 (i, j))
        + (1 - γ * e) * ((j : ℝ) * S.indicator 1 (i, j)) := by
    funext i j
    by_cases h : (i, j) ∈ S
    · have h' : 0 < (e - γ) * (i : ℝ) + (1 - γ * e) * j := h
      rw [indicator_of_mem h, zero_add, max_eq_left h'.le]
      simp
    · have h' : (e - γ) * (i : ℝ) + (1 - γ * e) * j ≤ 0 := not_lt.1 h
      rw [indicator_of_notMem h, zero_add, max_eq_right h']
      simp
  rw [h1, Clone.mean_add, Clone.mean_fst_mul _ _ fun i j => S.indicator 1 (i, j),
    Clone.mean_snd_mul _ _ fun i j => S.indicator 1 (i, j), Clone.mean_add, Clone.mean_add]
  refine le_of_eq ?_
  field_simp
  ring

/-- The parameters of a pure local randomizer are in the permitted range. -/
private lemma Clone.params_of_pure {e : ℝ} (he : 1 < e) :
    CloneParams e e ((e - 1) / (e + 1)) := by
  have h1 : 0 < e + 1 := by linarith
  refine ⟨he, div_nonneg (by linarith) h1.le, (div_mul_cancel₀ _ h1.ne').le, ?_⟩
  rw [← le_sub_iff_add_le', div_le_iff₀ h1]
  nlinarith

/-- A pure local randomizer satisfies the variation-ratio condition with `p = q = e` and
`β = (e - 1) / (e + 1)`. -/
private lemma Clone.variationRatio_of_pure {ι : Type*} {e : ℝ} (he : 1 < e) {K : 𝒳 → Measure Z}
    [∀ d, IsProbabilityMeasure (K d)]
    (hK : ∀ d d' S, MeasurableSet S → K d S ≤ ENNReal.ofReal e * K d' S) {a b : 𝒳} {u : ι → 𝒳} :
    VariationRatio e e ((e - 1) / (e + 1)) (K a) (K b) (fun i => K (u i)) := by
  have he0 : 0 < e := by linarith
  have h1 : 0 < e + 1 := by linarith
  have hβ : 0 ≤ (e - 1) / (e + 1) := div_nonneg (by linarith) h1.le
  have hreal : ∀ d d' S, MeasurableSet S → (K d).real S ≤ e * (K d').real S := by
    intro d d' S hS
    have h := hK d d' S hS
    rwa [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul he0.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine ⟨hK a b, hK b a, fun S hS => ?_, fun i => hK a _, fun i => hK b _⟩
  -- use the ratio for `S` and for the complement of `S`
  have h2 := hreal a b S hS
  have h3 := hreal b a Sᶜ hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h3
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add (by positivity) hβ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ h1]
  linarith

/-- **The stronger clone theorem.** For each adaptive sequence of `ε₀`-DP local randomizers and
each pair of data sets that differ in one user, the pair `(P₀, P₁)` dominates the two shuffled
runs. This is Theorem 3.1 of arXiv 2208.04591 for all local randomizers; their errata leave this
case open. The number of users is `n = m + 1`. -/
theorem stronger_clone {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z)
    [∀ t d, IsMarkovKernel (R t d)]
    (hR : ∀ t h d d' S, MeasurableSet S → R t d h S ≤ ENNReal.ofReal (Real.exp ε₀) * R t d' h S)
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i) :
    Dominates (strongerCloneP ε₀ m) (strongerCloneQ ε₀ m) (shuffleRun R x) (shuffleRun R y) := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀⟩
  rcases hε₀.eq_or_lt with rfl | hpos
  · -- `ε₀ = 0`: the two runs are equal
    intro ε
    have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 0) := by simp
    refine Clone.hockeyStick_le_of_ratio (Real.exp_pos 0)
      (fun S hS => Clone.shuffleRun_le hc R x y i₀ hxy (fun t h S hS => hR t h _ _ S hS) hS)
      (fun S hS => Clone.shuffleRun_le hc R y x i₀ (fun i hi => (hxy i hi).symm)
        (fun t h S hS => hR t h _ _ S hS) hS) ?_
    rw [Real.exp_zero, mul_one]
    exact le_total _ _
  · have he := Real.one_lt_exp_iff.2 hpos
    exact Clone.dominates_of_value (Clone.params_of_pure he) R x y i₀ hxy
      (fun t h => Clone.variationRatio_of_pure he fun d d' S hS => hR t h d d' S hS)
      fun γ hγ => cloneValue_le_hockeyStick_strongerClone hpos hγ m

end DPLean
