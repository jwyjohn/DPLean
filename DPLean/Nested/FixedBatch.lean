import DPLean.Nested.ThreeNorm
import DPLean.OneDirection.DPSGD

/-!
# DP-SGD with a fixed batch size and zero-out adjacency

Each step draws a uniform batch of exactly `b` of the `n` records (sampling without replacement),
adds the clipped contributions of the batch and Gaussian noise. In *zero-out* adjacency the
neighbouring data set has a null record in the place of one record: its contribution is `0`. The
number of records and the batch size do not change.

Swap argument: draw a batch `S₀` without the record `u₀` and a uniform record `j` of `S₀`; with
probability `b / n` replace `j` by `u₀`. This gives the uniform law of batches. So the two outputs
are, up to a common translation, the two mixtures with the shifts `g u₀ - g j` and `- g j`.
Their norms are at most `2 C` and `C`, and their difference has norm at most `C`. So
`dominates_mixStep_three` applies with `(a, b, c) = (2 C, C, C) / σ`.

Theorem 3.3 of arXiv 2508.15089 is about truncated Poisson sampling; the fixed batch is the case `p = 1`.
For the truncated branch it uses the pair with the shifts `2 C` and `- C` (it uses the two norm bounds,
but not the bound on the difference). The pair in this file is smaller. This file does not treat the
truncated Poisson sampling itself.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- One step with a uniform batch of `b` records and noise `N(0, σ² I)`. -/
noncomputable def fixedBatchStep (b : ℕ) (σ : ℝ≥0) (g : U → E) : Measure E :=
  ((Fintype.card U).choose b : ℝ≥0∞)⁻¹ •
    ∑ S ∈ (Finset.univ : Finset U).powersetCard b,
      (isoGaussian E σ).map fun x => (∑ u ∈ S, g u) + x

/-- The step kernel of adaptive training with fixed batches. The batch size and the noise can
change from step to step. -/
noncomputable def fixedBatchKernel (b : ℕ → ℕ) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (t : ℕ) : Kernel (Fin t → E) E where
  toFun h := fixedBatchStep (b t) (σ t) (g t h)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [fixedBatchStep, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun B _ => ?_) _
    exact (Measure.measurable_coe hS).comp
      (SGD.measurable_map_add_left (Finset.measurable_fun_sum _ fun u _ => hg t u) _)

/-- The transcript of `T` adaptive steps with fixed batches. -/
noncomputable def fixedBatchRun (b : ℕ → ℕ) (σ : ℕ → ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t u, Measurable fun h => g t h u) (T : ℕ) : Measure (Fin T → E) :=
  adaptiveRun (fixedBatchKernel b σ g hg) T

/-- The contributions after the record `u₀` is replaced by the null record. -/
def zeroOut (g : ∀ t : ℕ, (Fin t → E) → U → E) (u₀ : U) : ∀ t : ℕ, (Fin t → E) → U → E :=
  fun t h => Function.update (g t h) u₀ 0

theorem measurable_zeroOut {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (u₀ : U) (t : ℕ) (u : U) :
    Measurable fun h => zeroOut g u₀ t h u := by
  rcases eq_or_ne u u₀ with rfl | hu
  · simp only [zeroOut, Function.update_self]
    exact measurable_const
  · simp only [zeroOut, Function.update_of_ne hu]
    exact hg t u

/-! ### Helpers: domination -/

section DominationHelpers

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A bound on the divergence of two probability measures, as an inequality of real numbers. -/
private lemma hockeyStick_le_ofReal_iff {M N : Measure Ω} [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] {ε d : ℝ} (hd : 0 ≤ d) :
    hockeyStick ε M N ≤ ENNReal.ofReal d ↔
      ∀ S, MeasurableSet S → M.real S ≤ Real.exp ε * N.real S + d := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  refine forall₂_congr fun S _ => ?_
  have h0 : 0 ≤ Real.exp ε * N.real S := by positivity
  rw [← ofReal_measureReal (μ := M), ← ofReal_measureReal (μ := N),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add h0 hd,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 hd)]

/-- The reversal of a bound: complements change the order of the two measures and the sign
of `ε`. -/
private lemma real_bound_reverse {M N : Measure Ω} [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] {ε d : ℝ}
    (h : ∀ S, MeasurableSet S → M.real S ≤ Real.exp ε * N.real S + d) {S : Set Ω}
    (hS : MeasurableSet S) :
    N.real S ≤ Real.exp (-ε) * M.real S + (1 - Real.exp (-ε) + Real.exp (-ε) * d) := by
  have h1 := h Sᶜ hS.compl
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ε)).le
  have h3 : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-ε) * (Real.exp ε * (1 - N.real S) + d)
      = Real.exp (-ε) * Real.exp ε * (1 - N.real S) + Real.exp (-ε) * d := by ring
  rw [h4, h3] at h2
  linarith

/-- **Reversal.** If `(P, Q)` dominates `(A, B)`, then `(Q, P)` dominates `(B, A)`. -/
private lemma Dominates.reverse {P Q : Measure Ω} {A B : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (h : Dominates P Q A B) : Dominates Q P B A := by
  intro ε
  rcases eq_or_ne (hockeyStick ε Q P) ∞ with ht | ht
  · rw [ht]; exact le_top
  obtain ⟨d, hd, he⟩ : ∃ d : ℝ, 0 ≤ d ∧ hockeyStick ε Q P = ENNReal.ofReal d :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ht).symm⟩
  have h1 := (hockeyStick_le_ofReal_iff hd).1 he.le
  -- the bound for `(P, Q)` at `-ε`
  have hd' : 0 ≤ 1 - Real.exp (-ε) + Real.exp (-ε) * d := by
    have h2 := real_bound_reverse h1 MeasurableSet.empty
    simpa using h2
  have h3 := (h (-ε)).trans
    ((hockeyStick_le_ofReal_iff hd').2 fun S hS => real_bound_reverse h1 hS)
  rw [he, hockeyStick_le_ofReal_iff hd]
  intro S hS
  have h4 := real_bound_reverse ((hockeyStick_le_ofReal_iff hd').1 h3) hS
  have h5 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  rw [neg_neg] at h4
  have h6 : Real.exp ε * (1 - Real.exp (-ε) + Real.exp (-ε) * d)
      = Real.exp ε - Real.exp ε * Real.exp (-ε) + Real.exp ε * Real.exp (-ε) * d := by ring
  rw [h6, h5] at h4
  linarith

/-- Domination is stable under finite averages with common weights. -/
private lemma Dominates.finset_average {ι : Type*} {P Q : Measure Ω} (s : Finset ι)
    {w : ι → ℝ≥0∞} (hw : ∑ a ∈ s, w a = 1) {K L : ι → Measure X}
    (h : ∀ a ∈ s, Dominates P Q (K a) (L a)) :
    Dominates P Q (∑ a ∈ s, w a • K a) (∑ a ∈ s, w a • L a) := by
  intro ε
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S hS => ?_)
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  calc ∑ a ∈ s, w a * K a S
      ≤ ∑ a ∈ s, w a * (ENNReal.ofReal (Real.exp ε) * L a S + hockeyStick ε P Q) := by
        refine Finset.sum_le_sum fun a ha => ?_
        gcongr
        exact (apply_le_hockeyStick ε _ (L a) hS).trans (by gcongr; exact h a ha ε)
    _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring

end DominationHelpers

/-! ### Helpers: the swap identity for batches -/

section Swap

omit [Fintype U] in
/-- Split the batches of `insert u₀ V`: the batches without `u₀`, and the batches with `u₀`. -/
private lemma sum_powersetCard_insert {M : Type*} [AddCommMonoid M] {V : Finset U} {u₀ : U}
    (hu : u₀ ∉ V) (c : ℕ) (f : Finset U → M) :
    ∑ B ∈ (insert u₀ V).powersetCard (c + 1), f B
      = ∑ B ∈ V.powersetCard (c + 1), f B + ∑ R ∈ V.powersetCard c, f (insert u₀ R) := by
  have hn : ∀ {R}, R ∈ V.powersetCard c → u₀ ∉ R :=
    fun hR h => hu ((Finset.mem_powersetCard.1 hR).1 h)
  rw [Finset.powersetCard_succ_insert hu, Finset.sum_union, Finset.sum_image]
  · intro R hR R' hR' h
    rw [← Finset.erase_insert (hn hR), ← Finset.erase_insert (hn hR')]
    exact congrArg (fun D => Finset.erase D u₀) h
  · rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.1 hB'
    exact hu ((Finset.mem_powersetCard.1 hB).1 (Finset.mem_insert_self u₀ R))

omit [Fintype U] in
/-- Double count of the pairs (batch, element of the batch): each `c`-subset of `V` is the batch
without the element in `card V - c` ways. -/
private lemma sum_sum_erase (V : Finset U) (c : ℕ) (g : Finset U → ℝ≥0∞) :
    ∑ B ∈ V.powersetCard (c + 1), ∑ j ∈ B, g (B.erase j)
      = ((V.card - c : ℕ) : ℝ≥0∞) * ∑ R ∈ V.powersetCard c, g R := by
  have h : ∀ R ∈ V.powersetCard c, ((V.card - c : ℕ) : ℝ≥0∞) * g R = ∑ _j ∈ V \ R, g R := by
    intro R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_powersetCard.1 hR
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hR1, hR2, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl h, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    exact ⟨⟨(Finset.erase_subset _ _).trans h.1.1,
      by rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl⟩, h.1.1 h.2, Finset.notMem_erase j B⟩
  · rintro ⟨R, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    exact ⟨⟨Finset.insert_subset h.2.1 h.1.1, by
      rw [Finset.card_insert_of_notMem h.2.2, h.1.2]⟩, Finset.mem_insert_self j R⟩
  · rintro ⟨B, j⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨R, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨B, j⟩ _
    rfl

/-- The two weights of the swap identity: a batch without `u₀`, and a batch with `u₀`. -/
private lemma swap_weights {m c : ℕ} (hc : c + 1 ≤ m) :
    ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
        = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (1 - ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1)) ∧
      ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
        = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (((c + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (((c + 1 : ℕ) : ℝ≥0∞) / (m + 1) * ((m - c : ℕ) : ℝ≥0∞))) := by
  have h0 : ((m : ℝ≥0∞) + 1) ≠ 0 := by simp
  have ht : ((m : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have hN0 : (m.choose (c + 1) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hc).ne'
  have hNt : (m.choose (c + 1) : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hd0 : ((m - c : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : m - c ≠ 0 := by omega
    exact_mod_cast this
  have hdt : ((m - c : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  -- `1 - q = (m - c) / (m + 1)`
  have hq : 1 - ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1) = ((m - c : ℕ) : ℝ≥0∞) / (m + 1) := by
    refine ENNReal.sub_eq_of_eq_add_rev (by finiteness) ?_
    rw [← ENNReal.add_div, ← Nat.cast_add, show c + 1 + (m - c) = m + 1 by omega, Nat.cast_add,
      Nat.cast_one, ENNReal.div_self h0 ht]
  have hch : (m.choose (c + 1) : ℝ≥0∞) * (m + 1)
      = (m + 1).choose (c + 1) * ((m - c : ℕ) : ℝ≥0∞) := by
    have h := Nat.choose_mul_succ_eq m (c + 1)
    rw [Nat.succ_sub_succ] at h
    exact_mod_cast h
  have h1 : ((m + 1).choose (c + 1) : ℝ≥0∞)⁻¹
      = (m.choose (c + 1) : ℝ≥0∞)⁻¹ * (((m - c : ℕ) : ℝ≥0∞) / (m + 1)) := by
    have e : ((m + 1).choose (c + 1) : ℝ≥0∞)
        = m.choose (c + 1) * (m + 1) / ((m - c : ℕ) : ℝ≥0∞) := by
      rw [hch, ENNReal.mul_div_cancel_right hd0 hdt]
    rw [e, ENNReal.inv_div (Or.inl hdt) (Or.inl hd0), div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), div_eq_mul_inv]
    ring
  refine ⟨by rw [hq, h1], ?_⟩
  rw [h1, div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  have hc0 : ((c + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hct : ((c + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [mul_assoc, ← mul_assoc _⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul, mul_comm]

/-- **Swap identity.** The uniform mean of `F` over the batches of `b` units is the mean over the
batches `B` without `u₀` and over `j ∈ B` of the mixture: with probability `b / n` the unit `u₀`
replaces the unit `j`. -/
private lemma batch_average_swap {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (hb0 : 0 < b)
    (hb : b < Fintype.card U) (u₀ : U) (F : Finset U → Measure Ω) :
    ((Fintype.card U).choose b : ℝ≥0∞)⁻¹ • ∑ S ∈ (Finset.univ : Finset U).powersetCard b, F S
      = ∑ B ∈ ((Finset.univ : Finset U).erase u₀).powersetCard b,
          ((Fintype.card U - 1).choose b : ℝ≥0∞)⁻¹ • ∑ j ∈ B, (b : ℝ≥0∞)⁻¹ •
            mix (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) (F B)
              (F (insert u₀ (B.erase j))) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card U = m + 1 := ⟨Fintype.card U - 1, by omega⟩
  have hV : ((Finset.univ : Finset U).erase u₀).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm]; rfl
  have hq : ENNReal.ofReal (((c + 1 : ℕ) : ℝ) / Fintype.card U)
      = ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1) := by
    rw [hm, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    norm_cast
  obtain ⟨hw1, hw2⟩ := swap_weights (m := m) (c := c) (by omega)
  rw [hq]
  ext S hS
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ u₀)]
  rw [sum_powersetCard_insert (Finset.notMem_erase u₀ _), hm, Nat.add_sub_cancel]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    mix_apply]
  set V := (Finset.univ : Finset U).erase u₀
  set q : ℝ≥0∞ := ((c + 1 : ℕ) : ℝ≥0∞) / (m + 1)
  set N : ℝ≥0∞ := (m.choose (c + 1) : ℝ≥0∞)⁻¹
  set β : ℝ≥0∞ := ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ with hβ
  have hin : ∀ B ∈ V.powersetCard (c + 1),
      N * ∑ j ∈ B, β * ((1 - q) * F B S + q * F (insert u₀ (B.erase j)) S)
        = N * (1 - q) * F B S + N * (β * q) * ∑ j ∈ B, F (insert u₀ (B.erase j)) S := by
    intro B hB
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, nsmul_eq_mul,
      ← mul_assoc ((c + 1 : ℕ) : ℝ≥0∞), hβ, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_sum_erase V c fun R => F (insert u₀ R) S, mul_add, hV]
  congr 1
  · rw [hw1]
  · rw [hw2]; ring

omit [Fintype U] [DecidableEq U] in
/-- The weights of the batches of `b` units of `V` add up to one. -/
private lemma sum_batch_weights {V : Finset U} {b : ℕ} (hb : b ≤ V.card) :
    ∑ _B ∈ V.powersetCard b, (V.card.choose b : ℝ≥0∞)⁻¹ = 1 := by
  have h0 : (V.card.choose b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    ENNReal.mul_inv_cancel h0 (by finiteness)]

/-- The weights in `batch_average_swap`: the outer sum and the inner sum. -/
private lemma swap_sum_weights {b : ℕ} (hb0 : 0 < b) (hb : b < Fintype.card U) (u₀ : U) :
    ∑ _B ∈ ((Finset.univ : Finset U).erase u₀).powersetCard b,
        ((Fintype.card U - 1).choose b : ℝ≥0∞)⁻¹ = 1 ∧
      ∀ B ∈ ((Finset.univ : Finset U).erase u₀).powersetCard b,
        ∑ _j ∈ B, (b : ℝ≥0∞)⁻¹ = 1 := by
  have hV : ((Finset.univ : Finset U).erase u₀).card = Fintype.card U - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  constructor
  · rw [← hV]
    exact sum_batch_weights (by omega)
  · intro B hB
    have h0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb0.ne'
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hB).2, nsmul_eq_mul,
      ENNReal.mul_inv_cancel h0 (by finiteness)]

end Swap

/-! ### Helpers: one step -/

/-- Two translated copies of the noise `N(0, σ² I)` are, after a translation and a scaling, the
mixture with noise `1`. -/
private lemma mix_translate_eq {σ : ℝ≥0} (hσ : σ ≠ 0) (q : ℝ≥0∞) (y y' : E) :
    mix q ((isoGaussian E σ).map fun x => y + x) ((isoGaussian E σ).map fun x => y' + x)
      = (mixStep q 1 ((σ : ℝ)⁻¹ • (y' - y))).map fun x => y + (σ : ℝ) • x := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have hT : Measurable fun x : E => y + (σ : ℝ) • x := by fun_prop
  rw [mixStep, mix_map _ _ _ hT, Measure.map_map hT (by fun_prop)]
  simp only [isoGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  · funext x
    simp
  · funext x
    simp only [Function.comp_apply, NNReal.coe_one, one_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hσ']
    abel

/-- **One step after the swap.** The record `u₀` has the contribution `z`. The step is a mean of
translated and scaled mixtures with the shifts `(z - g j) / σ`. The translations and the weights do
not depend on `z`. -/
private lemma fixedBatchStep_update_eq {b : ℕ} (hb0 : 0 < b) (hb : b < Fintype.card U)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (g : U → E) (u₀ : U) (z : E) :
    fixedBatchStep b σ (Function.update g u₀ z)
      = ∑ B ∈ ((Finset.univ : Finset U).erase u₀).powersetCard b,
          ((Fintype.card U - 1).choose b : ℝ≥0∞)⁻¹ • ∑ j ∈ B, (b : ℝ≥0∞)⁻¹ •
            (mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1
              ((σ : ℝ)⁻¹ • (z - g j))).map fun x => (∑ u ∈ B, g u) + (σ : ℝ) • x := by
  rw [fixedBatchStep, batch_average_swap hb0 hb u₀]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hu : u₀ ∉ B := fun h =>
    Finset.notMem_erase u₀ _ ((Finset.mem_powersetCard.1 hB).1 h)
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : ∑ u ∈ B, Function.update g u₀ z u = ∑ u ∈ B, g u :=
    Finset.sum_update_of_notMem hu _ _
  have h2 : ∑ u ∈ insert u₀ (B.erase j), Function.update g u₀ z u
      = z + ((∑ u ∈ B, g u) - g j) := by
    have hu' : u₀ ∉ B.erase j := fun h => hu (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hu', Function.update_self, Finset.sum_update_of_notMem hu',
      ← Finset.add_sum_erase B g hj]
    abel
  rw [mix_translate_eq hσ, h1, h2]
  congr 4
  abel

omit [DecidableEq U] in
private lemma fixedBatchStep_isProbabilityMeasure {b : ℕ} (hb : b ≤ Fintype.card U) (σ : ℝ≥0)
    (g : U → E) : IsProbabilityMeasure (fixedBatchStep b σ g) := by
  constructor
  have h := sum_batch_weights (V := (Finset.univ : Finset U)) (b := b)
    (by rwa [Finset.card_univ])
  have h1 : ∀ S : Finset U, ((isoGaussian E σ).map fun x => (∑ u ∈ S, g u) + x) univ = 1 :=
    fun S => by
      rw [Measure.map_apply (measurable_const_add _) MeasurableSet.univ]
      simp
  rw [fixedBatchStep, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  simp only [h1, mul_one]
  rwa [Finset.card_univ] at h

/-- **One step.** The combined pair dominates the pair (data, data with one record zeroed). -/
private lemma dominates_fixedBatchStep {b : ℕ} (hb0 : 0 < b) (hb : b < Fintype.card U)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (hC : 0 < C) {g : U → E} (hg : ∀ u, ‖g u‖ ≤ C) (u₀ : U) :
    Dominates (glueP ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ))
      (glueQ ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ))
      (fixedBatchStep b σ g) (fixedBatchStep b σ (Function.update g u₀ 0)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hb0.trans hb
  have hq1 : (b : ℝ) / Fintype.card U ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hb.le
  have hs : 0 < C / σ := by positivity
  -- the norm of a scaled vector
  have hnorm : ∀ {w : E} {r : ℝ}, ‖w‖ ≤ r → ‖(σ : ℝ)⁻¹ • w‖ ≤ r / σ := fun {w r} hw => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ'.le, div_eq_inv_mul]
    gcongr
  obtain ⟨hw1, hw2⟩ := swap_sum_weights hb0 hb u₀
  have e : fixedBatchStep b σ g = fixedBatchStep b σ (Function.update g u₀ (g u₀)) := by
    rw [Function.update_eq_self]
  rw [e, fixedBatchStep_update_eq hb0 hb hσ, fixedBatchStep_update_eq hb0 hb hσ]
  refine Dominates.finset_average _ hw1 fun B hB => ?_
  refine Dominates.finset_average _ (hw2 B hB) fun j _ => fun ε => ?_
  refine (hockeyStick_map_le ε _ _ (by fun_prop)).trans ?_
  refine dominates_mixStep_three (by positivity) hq1 (by positivity) hs hs ?_ (hnorm ?_)
    (hnorm ?_) ?_ ε
  · rw [← add_div]
    gcongr
    linarith
  · exact (norm_sub_le _ _).trans (by linarith [hg u₀, hg j])
  · rw [zero_sub, norm_neg]
    exact hg j
  · rw [← smul_sub]
    refine hnorm ?_
    rw [sub_sub_sub_cancel_right, sub_zero]
    exact hg u₀

/-- On the line, isotropic noise is scalar noise. -/
private lemma isoGaussian_line (σ : ℝ≥0) : isoGaussian ℝ σ = gaussianReal 0 (σ ^ 2) := by
  have h := isoGaussian_map_inner (E := ℝ) σ (e := 1) (by simp)
  simpa using h

/-- The coordinate in the direction `e` of the mixture with the shift `a • e`. -/
private lemma mixStep_smul_map_inner (q : ℝ≥0∞) (a : ℝ) {e : E} (he : ‖e‖ = 1) :
    (mixStep q 1 (a • e)).map (fun x => inner ℝ e x) = mixStep q 1 a := by
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  have h : (fun x : E => inner ℝ e x) ∘ (fun x => a • e + x)
      = (fun y : ℝ => a + y) ∘ fun x : E => inner ℝ e x := by
    funext x
    simp [inner_add_right, real_inner_smul_right, he]
  rw [mixStep, mix_map _ _ _ hin, Measure.map_map hin (by fun_prop), h,
    ← Measure.map_map (by fun_prop) hin, isoGaussian_map_inner 1 he, mixStep, isoGaussian_line]

/-- One step for the constant contributions `-(C • e)` of the other records: all pairs of the swap
argument have the same shift and the same translation. -/
private lemma fixedBatchStep_const_map {b : ℕ} (hb0 : 0 < b) (hb : b < Fintype.card U)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (C r : ℝ) {e : E} (he : ‖e‖ = 1) (u₀ : U) {g : U → E}
    (hg : ∀ u, u ≠ u₀ → g u = -(C • e)) (hg₀ : g u₀ = r • e) :
    (fixedBatchStep b σ g).map (fun x => inner ℝ e ((σ : ℝ)⁻¹ • (x + (b * C) • e)))
      = mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 ((r + C) / σ) := by
  have hσ' : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  obtain ⟨hw1, hw2⟩ := swap_sum_weights hb0 hb u₀
  set q := ENNReal.ofReal ((b : ℝ) / Fintype.card U)
  set M : Measure E :=
    (mixStep q 1 (((r + C) / σ) • e)).map fun x => -((b * C) • e) + (σ : ℝ) • x with hM
  have hstep : fixedBatchStep b σ g = M := by
    have h1 : ∀ B ∈ ((Finset.univ : Finset U).erase u₀).powersetCard b,
        ((Fintype.card U - 1).choose b : ℝ≥0∞)⁻¹ • ∑ j ∈ B, (b : ℝ≥0∞)⁻¹ •
            (mixStep q 1 ((σ : ℝ)⁻¹ • (g u₀ - g j))).map
              (fun x => (∑ u ∈ B, g u) + (σ : ℝ) • x)
          = ((Fintype.card U - 1).choose b : ℝ≥0∞)⁻¹ • M := by
      intro B hB
      obtain ⟨hB1, hB2⟩ := Finset.mem_powersetCard.1 hB
      have hB3 : ∀ j ∈ B, g j = -(C • e) := fun j hj => hg j (Finset.ne_of_mem_erase (hB1 hj))
      have hsum : ∑ u ∈ B, g u = -((b * C) • e) := by
        rw [Finset.sum_congr rfl hB3, Finset.sum_const, hB2, smul_neg, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
      have h2 : ∀ j ∈ B, (b : ℝ≥0∞)⁻¹ • (mixStep q 1 ((σ : ℝ)⁻¹ • (g u₀ - g j))).map
          (fun x => (∑ u ∈ B, g u) + (σ : ℝ) • x) = (b : ℝ≥0∞)⁻¹ • M := by
        intro j hj
        have hv : (σ : ℝ)⁻¹ • (g u₀ - g j) = ((r + C) / σ) • e := by
          rw [hg₀, hB3 j hj, sub_neg_eq_add, ← add_smul, smul_smul, div_eq_inv_mul]
        rw [hv, hsum]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_smul, hw2 B hB, one_smul]
    have e0 : fixedBatchStep b σ g = fixedBatchStep b σ (Function.update g u₀ (g u₀)) := by
      rw [Function.update_eq_self]
    rw [e0, fixedBatchStep_update_eq hb0 hb hσ, Finset.sum_congr rfl h1, ← Finset.sum_smul, hw1,
      one_smul]
  rw [hstep, hM, Measure.map_map (by fun_prop) (by fun_prop), ← mixStep_smul_map_inner q _ he]
  congr 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  rw [show -((b * C) • e) + (σ : ℝ) • x + (b * C) • e = (σ : ℝ) • x by abel, smul_smul,
    inv_mul_cancel₀ hσ', one_smul]

/-- If a function `f t` of the output of step `t` has the law `ν t` for each history, then the
values along the transcript are independent with the laws `ν t`. (The version of
`SGD.adaptiveRun_map_eq_pi` with a function that depends on the step.) -/
private lemma adaptiveRun_map_eq_pi_dep {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)] {f : ℕ → Y → Z}
    (hf : ∀ t, Measurable (f t)) (ν : ℕ → Measure Z) [∀ t, IsProbabilityMeasure (ν t)]
    (h : ∀ t hist, (κ t hist).map (f t) = ν t) (T : ℕ) :
    (adaptiveRun κ T).map (fun y (i : Fin T) => f i (y i)) = Measure.pi fun t : Fin T => ν t := by
  have hF : ∀ T : ℕ, Measurable fun (y : Fin T → Y) (i : Fin T) => f i (y i) := fun T =>
    measurable_pi_iff.2 fun i => (hf i).comp (measurable_pi_apply i)
  induction T with
  | zero =>
    refine (Measure.pi_eq fun s hs => ?_).symm
    have : univ.pi s = univ := by ext x; simp
    rw [this, Measure.map_apply (hF 0) MeasurableSet.univ]
    simp
  | succ T ih =>
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hB : MeasurableSet (univ.pi fun i : Fin T => s i.castSucc) :=
      MeasurableSet.univ_pi fun i => hs _
    -- The preimage of a box is the product of a set of histories and a set of last outputs.
    have hpre : (fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) ⁻¹'
        ((fun (y : Fin (T + 1) → Y) (i : Fin (T + 1)) => f i (y i)) ⁻¹' univ.pi s)
        = ((fun (y : Fin T → Y) (i : Fin T) => f i (y i)) ⁻¹' univ.pi fun i => s i.castSucc)
          ×ˢ (f T ⁻¹' s (Fin.last T)) := by
      ext p
      simp [Fin.forall_fin_succ']
    have hlast : ∀ x, κ T x (f T ⁻¹' s (Fin.last T)) = ν T (s (Fin.last T)) := fun x => by
      rw [← h T x, Measure.map_apply (hf T) (hs _)]
    rw [Measure.map_apply (hF _) (MeasurableSet.univ_pi hs), adaptiveRun,
      Measure.map_apply measurable_snoc ((MeasurableSet.univ_pi hs).preimage (hF _)), hpre,
      Measure.compProd_apply_prod (hF T hB) (hf T (hs _))]
    simp_rw [hlast]
    rw [setLIntegral_const, ← Measure.map_apply (hF T) hB, ih, Measure.pi_pi,
      Fin.prod_univ_castSucc, mul_comm]
    simp

/-! ### The adaptive run -/

omit [DecidableEq U] in
private lemma isMarkovKernel_fixedBatchKernel {b : ℕ → ℕ} (hb : ∀ t, b t < Fintype.card U)
    (σ : ℕ → ℝ≥0) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (t : ℕ) :
    IsMarkovKernel (fixedBatchKernel b σ g hg t) :=
  ⟨fun h => fixedBatchStep_isProbabilityMeasure (hb t).le (σ t) (g t h)⟩

/-- The combined pairs of the steps are pairs of probability measures. -/
private lemma isProbabilityMeasure_glue_step {b n : ℕ} (hb : b < n) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {C : ℝ} (hC : 0 < C) :
    IsProbabilityMeasure (glueP ((b : ℝ) / n) (2 * C / σ) (C / σ) (C / σ)) ∧
      IsProbabilityMeasure (glueQ ((b : ℝ) / n) (2 * C / σ) (C / σ) (C / σ)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : (0 : ℝ) < n := by exact_mod_cast b.zero_le.trans_lt hb
  refine glue_isProbabilityMeasure (by positivity) ?_ (by positivity) ?_
  · rw [div_le_one hn]; exact_mod_cast hb.le
  · rw [← add_div]
    gcongr
    linarith

/-- **Fixed batches, zero-out adjacency, adaptive steps.** The product of the combined pairs with
`q = b / n` and `(a, b, c) = (2 C, C, C) / σ` dominates the pair (data, data with one record zeroed). -/
theorem dominates_fixedBatch_zeroOut {b : ℕ → ℕ} (hb0 : ∀ t, 0 < b t)
    (hb : ∀ t, b t < Fintype.card U) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ}
    (hC : ∀ t, 0 < C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (hbound : ∀ t h u, ‖g t h u‖ ≤ C t) (u₀ : U)
    (T : ℕ) :
    Dominates
      (Measure.pi fun t : Fin T =>
        glueP ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
      (Measure.pi fun t : Fin T =>
        glueQ ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
      (fixedBatchRun b σ g hg T)
      (fixedBatchRun b σ (zeroOut g u₀) (measurable_zeroOut hg u₀) T) := by
  have := isMarkovKernel_fixedBatchKernel hb σ hg
  have := isMarkovKernel_fixedBatchKernel hb σ (measurable_zeroOut hg u₀)
  have := fun t => (isProbabilityMeasure_glue_step (hb t) (hσ t) (hC t)).1
  have := fun t => (isProbabilityMeasure_glue_step (hb t) (hσ t) (hC t)).2
  refine dominates_adaptiveRun
    (P := fun t => glueP ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
    (Q := fun t => glueQ ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
    (fun t hist => ?_) T
  exact dominates_fixedBatchStep (hb0 t) (hb t) (hσ t) (hC t) (hbound t hist) u₀

/-- The other direction: (data with one record zeroed, data). -/
theorem dominates_fixedBatch_zeroOut_swap {b : ℕ → ℕ} (hb0 : ∀ t, 0 < b t)
    (hb : ∀ t, b t < Fintype.card U) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) {C : ℕ → ℝ}
    (hC : ∀ t, 0 < C t) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (hbound : ∀ t h u, ‖g t h u‖ ≤ C t) (u₀ : U)
    (T : ℕ) :
    Dominates
      (Measure.pi fun t : Fin T =>
        glueQ ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
      (Measure.pi fun t : Fin T =>
        glueP ((b t : ℝ) / Fintype.card U) (2 * C t / σ t) (C t / σ t) (C t / σ t))
      (fixedBatchRun b σ (zeroOut g u₀) (measurable_zeroOut hg u₀) T)
      (fixedBatchRun b σ g hg T) := by
  have := isMarkovKernel_fixedBatchKernel hb σ hg
  have := isMarkovKernel_fixedBatchKernel hb σ (measurable_zeroOut hg u₀)
  have := fun t => (isProbabilityMeasure_glue_step (hb t) (hσ t) (hC t)).1
  have := fun t => (isProbabilityMeasure_glue_step (hb t) (hσ t) (hC t)).2
  have : IsProbabilityMeasure (fixedBatchRun b σ g hg T) := adaptiveRun_isProbabilityMeasure _ T
  have : IsProbabilityMeasure
      (fixedBatchRun b σ (zeroOut g u₀) (measurable_zeroOut hg u₀) T) :=
    adaptiveRun_isProbabilityMeasure _ T
  exact (dominates_fixedBatch_zeroOut hb0 hb hσ hC hg hbound u₀ T).reverse

/-- **A lower bound for the same problem.** The constant contributions `C e` for the record `u₀`
and `- C e` for all other records have, for each real `ε`, at least the divergence of the product of
the scalar pairs with the shifts `2 C / σ` and `C / σ`. For `C ≥ 0` these contributions satisfy the
norm bound of `dominates_fixedBatch_zeroOut`. For `T ≥ 2` the two bounds are not equal in general. -/
theorem fixedBatch_zeroOut_lower {b : ℕ → ℕ} (hb0 : ∀ t, 0 < b t)
    (hb : ∀ t, b t < Fintype.card U) {σ : ℕ → ℝ≥0} (hσ : ∀ t, σ t ≠ 0) (C : ℕ → ℝ) {e : E}
    (he : ‖e‖ = 1) (u₀ : U) (T : ℕ) (ε : ℝ) :
    let g : ∀ t : ℕ, (Fin t → E) → U → E := fun t _ u => if u = u₀ then C t • e else -(C t • e)
    have hg : ∀ t u, Measurable fun h => g t h u := fun _ _ => measurable_const
    hockeyStick ε
        (Measure.pi fun t : Fin T =>
          mixStep (ENNReal.ofReal ((b t : ℝ) / Fintype.card U)) 1 (2 * C t / σ t))
        (Measure.pi fun t : Fin T =>
          mixStep (ENNReal.ofReal ((b t : ℝ) / Fintype.card U)) 1 (C t / σ t))
      ≤ hockeyStick ε (fixedBatchRun b σ g hg T)
          (fixedBatchRun b σ (zeroOut g u₀) (measurable_zeroOut hg u₀) T) := by
  intro g hg
  have := isMarkovKernel_fixedBatchKernel hb σ hg
  have := isMarkovKernel_fixedBatchKernel hb σ (measurable_zeroOut hg u₀)
  have hq : ∀ t, ENNReal.ofReal ((b t : ℝ) / Fintype.card U) ≤ 1 := fun t => by
    have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast (hb0 t).trans (hb t)
    rw [ENNReal.ofReal_le_one, div_le_one hn]
    exact_mod_cast (hb t).le
  have := fun (t : ℕ) (v : ℝ) => mixStep_isProbabilityMeasure (hq t) 1 v
  -- one test function for each step: undo the translation and the scaling, then project on `e`
  let f : ℕ → E → ℝ := fun t x => inner ℝ e ((σ t : ℝ)⁻¹ • (x + (b t * C t) • e))
  have hf : ∀ t, Measurable (f t) := fun t => by fun_prop
  have h1 := adaptiveRun_map_eq_pi_dep (fixedBatchKernel b σ g hg) hf
    (fun t => mixStep (ENNReal.ofReal ((b t : ℝ) / Fintype.card U)) 1 (2 * C t / σ t))
    (fun t hist => by
      have h := fixedBatchStep_const_map (hb0 t) (hb t) (hσ t) (C t) (C t) he u₀ (g := g t hist)
        (fun u hu => ite_eq_right hu) (ite_eq_left rfl)
      rw [← two_mul] at h
      exact h) T
  have h2 := adaptiveRun_map_eq_pi_dep
    (fixedBatchKernel b σ (zeroOut g u₀) (measurable_zeroOut hg u₀)) hf
    (fun t => mixStep (ENNReal.ofReal ((b t : ℝ) / Fintype.card U)) 1 (C t / σ t))
    (fun t hist => by
      have h := fixedBatchStep_const_map (hb0 t) (hb t) (hσ t) (C t) 0 he u₀
        (g := zeroOut g u₀ t hist)
        (fun u hu => (Function.update_of_ne hu _ _).trans (ite_eq_right hu))
        ((Function.update_self _ _ _).trans (zero_smul ℝ e).symm)
      rw [zero_add] at h
      exact h) T
  rw [← h1, ← h2]
  exact hockeyStick_map_le ε _ _
    (measurable_pi_iff.2 fun i => (hf i).comp (measurable_pi_apply i))

end DPLean
