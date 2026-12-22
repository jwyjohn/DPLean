import DPLean.Nested.FixedBatch
import DPLean.Nested.NotTight

/-!
# Fixed batches with zero-out adjacency: no product of a dominating pair is tight

`mixStep_lt_glue`: no pair `(v, v')` of the family `‖v‖ ≤ a`, `‖v'‖ ≤ b`, `‖v - v'‖ ≤ c` with
`c < a + b` has the full profile of the combined pair `(glueP, glueQ)`. It is strictly smaller for
all `ε > 0`, or strictly smaller for all `ε < 0`.

Assumptions. The one-step results need `0 < q < 1`, positive `a`, `b`, `c` and `c < a + b`;
`no_worst_shift_pair` also needs `|a - b| ≤ c` and a nontrivial space `E`. (For `q = 1` one pair can be the
worst case for all `ε`.) The training results need a nontrivial `E`, `0 < b < card U`, `C > 0`, `σ > 0`.
The data set with the real record comes first.

Main results.
* `no_worst_shift_pair`: no pair of shifts is the worst case for all real `ε`. With `a = 2`,
  `b = c = 1` this is the meaningful reading of part (1) of the conjecture in Section 3.2 of
  arXiv 2508.15089.
* `fixedBatch_product_not_tight`: for `T ≥ 2` adaptive steps with a fixed batch size and zero-out
  adjacency, the `T`-fold product of a dominating pair for one step is not tight, for each real `ε`.
  The gap does not depend on the training run.
* `fixedBatch_adaptive_gt_line`: for `T ≥ 2` and each real `ε`, some adaptive run is strictly worse
  than the `T`-fold product of the scalar pair with the shifts `2 C / σ` and `C / σ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

open private hockeyStick_mixStep_eq integral_mixE_eq twoCall_lt_line hockeyStick_lt_of_reverse
  twoCall mixStep_eq_withDensity mixE_smul isoGaussian_one
  from DPLean.Nested.TwoMixture
open private HalfStrict mixDens_pos measurable_slice_hockeyStick hockeyStick_prod_withDensity
  slice_weight
  eventually_mixDens_lt gaussian_prod_count_ne_zero hockeyStick_prod_pi_succ
  hockeyStick_prod_pi_zero
  hockeyStick_adaptiveRun_succ_le upperSemicontinuous_hockeyStick_prod Dominates.pi_const
  from DPLean.Nested.NotTight
open private fixedBatchStep_update_eq swap_sum_weights fixedBatchStep_const_map
  dominates_fixedBatchStep isMarkovKernel_fixedBatchKernel isProbabilityMeasure_glue_step
  isoGaussian_line from DPLean.Nested.FixedBatch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### One step: no pair of shifts has the full profile -/

/-- For `ε > 0` only the aligned pairs reach the divergence of the line pair `(a, a - c)`. -/
private lemma hockeyStick_mixStep_lt_line {q a c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hc : 0 < c) {v v' : E} (hv : ‖v‖ ≤ a) (hvv : ‖v - v'‖ ≤ c)
    (h : ¬(‖v‖ = a ∧ a • (v - v') = c • v)) {ε : ℝ} (hε : 0 < ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')
      < hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (mixStep (ENNReal.ofReal q) 1 (a - c)) := by
  have ht : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  have hκ : 0 < (1 - q) * (Real.exp ε - 1) / q :=
    div_pos (mul_pos (by linarith) (by linarith)) hq0
  rw [hockeyStick_mixStep_eq hq0.le hq1.le, hockeyStick_mixStep_eq hq0.le hq1.le,
    integral_mixE_eq hq0, integral_mixE_eq hq0]
  have hlt := mul_lt_mul_of_pos_left (twoCall_lt_line hc ha ht.le hκ hv hvv h) hq0
  have h0 : 0 ≤ q * twoCall (Real.exp ε) ((1 - q) * (Real.exp ε - 1) / q) v v' :=
    mul_nonneg hq0.le (integral_nonneg fun _ => le_max_right _ _)
  exact (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hlt)).2 hlt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the second shift of an aligned pair. -/
private lemma norm_of_aligned {a c : ℝ} (ha : 0 < a) {v v' : E} (hv : ‖v‖ = a)
    (h : a • (v - v') = c • v) : ‖v'‖ = |a - c| := by
  have h1 : a • v' = (a - c) • v := by rw [sub_smul, ← h, smul_sub]; abel
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, mul_comm] at h2
  exact mul_right_cancel₀ ha.ne' h2

/-- **No pair of the family has the full profile of the combined pair** if `c < a + b`. The
conditions `a ≤ b + c` and `b ≤ a + c` are not necessary here. -/
theorem mixStep_lt_glue {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : c < a + b) {v v' : E} (hv : ‖v‖ ≤ a) (hv' : ‖v'‖ ≤ b)
    (hvv : ‖v - v'‖ ≤ c) :
    (∀ ε : ℝ, 0 < ε → hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v)
        (mixStep (ENNReal.ofReal q) 1 v')
          < hockeyStick ε (glueP q a b c) (glueQ q a b c)) ∨
      ∀ ε : ℝ, ε < 0 → hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v)
        (mixStep (ENNReal.ofReal q) 1 v')
          < hockeyStick ε (glueP q a b c) (glueQ q a b c) := by
  by_cases h : ‖v‖ = a ∧ a • (v - v') = c • v
  · -- then `‖v'‖ = |a - c|`; if `(v', v)` is aligned too, then `c = a + b`
    right
    intro ε hε
    have hq : ENNReal.ofReal q ≤ 1 := by simpa using hq1.le
    have := fun w : E => mixStep_isProbabilityMeasure hq 1 w
    have := fun w : ℝ => mixStep_isProbabilityMeasure hq 1 w
    rw [hockeyStick_glue_of_nonpos hq0.le hq1.le hc h3.le hε.le]
    refine hockeyStick_lt_of_reverse ?_
    refine hockeyStick_mixStep_lt_line hq0 hq1 hb hc hv' (by rwa [norm_sub_rev]) ?_
      (neg_pos.2 hε)
    rintro ⟨h1, h2⟩
    have e1 := norm_of_aligned ha h.1 h.2
    have e2 := norm_of_aligned hb h1 h2
    rw [h1] at e1
    rw [h.1] at e2
    rcases abs_cases (a - c) with ⟨h4, -⟩ | ⟨h4, -⟩ <;>
      rcases abs_cases (b - c) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> linarith
  · left
    intro ε hε
    rw [hockeyStick_glue hq0.le hq1.le hc h3.le hε.le]
    exact hockeyStick_mixStep_lt_line hq0 hq1 ha hc hv hvv h hε

/-- **There is no worst pair of shifts.** No pair `(v, v')` of the family `‖v‖ ≤ a`, `‖v'‖ ≤ b`,
`‖v - v'‖ ≤ c` has, for each real `ε`, the supremum of the family as its divergence. For `a = 2`,
`b = c = 1` this is the meaningful reading of part (1) of the conjecture in Section 3.2 of
arXiv 2508.15089 (`glue_isGreatest` shows that a pair of other laws has this property). -/
theorem no_worst_shift_pair [Nontrivial E] {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (h3 : c < a + b) (hab : a ≤ b + c) (hba : b ≤ a + c) :
    ¬∃ v v' : E, ‖v‖ ≤ a ∧ ‖v'‖ ≤ b ∧ ‖v - v'‖ ≤ c ∧ ∀ ε : ℝ,
      IsLUB {x | ∃ w w' : E, ‖w‖ ≤ a ∧ ‖w'‖ ≤ b ∧ ‖w - w'‖ ≤ c ∧
          x = hockeyStick ε (mixStep (ENNReal.ofReal q) 1 w) (mixStep (ENNReal.ofReal q) 1 w')}
        (hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v) (mixStep (ENNReal.ofReal q) 1 v')) := by
  rintro ⟨v, v', hv, hv', hvv, h⟩
  have he : ∀ ε : ℝ, hockeyStick ε (mixStep (ENNReal.ofReal q) 1 v)
      (mixStep (ENNReal.ofReal q) 1 v') = hockeyStick ε (glueP q a b c) (glueQ q a b c) := fun ε =>
    (h ε).unique (glue_isGreatest hq0.le hq1.le ha hb hc h3.le hab hba ε).isLUB
  rcases mixStep_lt_glue hq0 hq1 ha hb hc h3 hv hv' hvv with h1 | h1
  · exact (h1 1 one_pos).ne (he 1)
  · exact (h1 (-1) (by norm_num)).ne (he (-1))

/-! ### Helpers: a strict gap for products -/

section Gap

variable {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω]

/-- **One more factor makes a strict gap at each level**, if its likelihood ratio takes arbitrarily
small and arbitrarily large values with positive probability. -/
private lemma halfStrict_prod_density {A A' : Measure X} {D D' : Measure Y}
    [IsProbabilityMeasure A] [IsProbabilityMeasure A'] [IsProbabilityMeasure D]
    [IsProbabilityMeasure D'] (h : HalfStrict A A' D D') (ν : Measure Z) [SFinite ν] {r r' : Z → ℝ}
    (hr : Measurable r) (hr' : Measurable r') (h0 : ∀ z, 0 ≤ r z) (h0' : ∀ z, 0 ≤ r' z)
    (hz : ∀ z, r z = 0 ↔ r' z = 0)
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r z))]
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r' z))]
    (hlow : ∀ K : ℝ, 0 < K → ν {z | 0 < r z ∧ r' z < K * r z} ≠ 0)
    (hhigh : ∀ K : ℝ, 0 < K → ν {z | 0 < r z ∧ K * r z < r' z} ≠ 0) (ε : ℝ) :
    hockeyStick ε (A.prod (ν.withDensity fun z => ENNReal.ofReal (r z)))
        (A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z)))
      < hockeyStick ε (D.prod (ν.withDensity fun z => ENNReal.ofReal (r z)))
        (D'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z))) := by
  have hle1 := hockeyStick_le_one (P := A.prod (ν.withDensity fun z => ENNReal.ofReal (r z)))
    (Q := A'.prod (ν.withDensity fun z => ENNReal.ofReal (r' z))) ε
  rw [hockeyStick_prod_withDensity A A' ν hr hr' h0 h0' hz] at hle1 ⊢
  rw [hockeyStick_prod_withDensity D D' ν hr hr' h0 h0' hz]
  have hle : ∀ z, ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) A A'
      ≤ ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) D D' := fun z => by
    gcongr; exact h.1 _
  have hpos : ∀ z, 0 < r z → 0 < r' z := fun z h1 =>
    lt_of_le_of_ne (h0' z) fun h2 => h1.ne' ((hz z).2 h2.symm)
  rcases h.2 with h2 | h2
  · refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
      (measurable_slice_hockeyStick D D' hr hr' ε).aemeasurable
      (hle1.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ hle)
      (hhigh _ (Real.exp_pos (-ε))) (ae_of_all _ ?_)
    rintro z ⟨g1, g2⟩
    refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 g1).ne' ENNReal.ofReal_ne_top (h2 _ ?_)
    have := (Real.lt_log_iff_exp_lt (div_pos (hpos z g1) g1)).2 ((lt_div_iff₀ g1).2 g2)
    linarith
  · refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
      (measurable_slice_hockeyStick D D' hr hr' ε).aemeasurable
      (hle1.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ hle)
      (hlow _ (Real.exp_pos (-ε))) (ae_of_all _ ?_)
    rintro z ⟨g1, g2⟩
    refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 g1).ne' ENNReal.ofReal_ne_top (h2 _ ?_)
    have := (Real.log_lt_iff_lt_exp (div_pos (hpos z g1) g1)).2 ((div_lt_iff₀ g1).2 g2)
    linarith

/-- One more factor `(glueP, glueQ)` makes a strict gap at each level. -/
private lemma halfStrict_prod_glue {A A' : Measure X} {D D' : Measure Y} [IsProbabilityMeasure A]
    [IsProbabilityMeasure A'] [IsProbabilityMeasure D] [IsProbabilityMeasure D']
    (h : HalfStrict A A' D D') {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h3 : c ≤ a + b) (ε : ℝ) :
    hockeyStick ε (A.prod (glueP q a b c)) (A'.prod (glueQ q a b c))
      < hockeyStick ε (D.prod (glueP q a b c)) (D'.prod (glueQ q a b c)) := by
  obtain ⟨i1, i2⟩ := glue_isProbabilityMeasure hq0.le hq1.le hc h3
  have hpos := mixDens_pos hq0 hq1
  have hq : 0 < 1 - q := by linarith
  have h2 : MeasurableSet {z : ℝ × Bool | z.2 = true} := measurable_snd (measurableSet_singleton _)
  have hlt : ∀ k : ℝ, MeasurableSet {z : ℝ × Bool | k < z.1} := fun k =>
    measurableSet_lt measurable_const measurable_fst
  have hmd : ∀ k : ℝ, Measurable fun z : ℝ × Bool => mixDens q k z.1 := fun k =>
    (TwoMix.measurable_mixDens q k).comp measurable_fst
  unfold glueP at i1 ⊢
  unfold glueQ at i2 ⊢
  refine halfStrict_prod_density h _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ε
  · unfold glueDensP
    exact Measurable.ite h2 (Measurable.ite (hlt _) (hmd _)
      (Measurable.ite (hlt _) measurable_const measurable_const))
      (Measurable.ite (hlt _) (hmd _) measurable_const)
  · unfold glueDensQ
    exact Measurable.ite h2 (Measurable.ite (hlt _) (hmd _)
      (Measurable.ite (hlt _) measurable_const measurable_const))
      (Measurable.ite (hlt _) (hmd _) measurable_const)
  · intro z
    unfold glueDensP
    split_ifs
    exacts [(hpos _ _).le, hq.le, le_rfl, (hpos _ _).le, le_rfl]
  · intro z
    unfold glueDensQ
    split_ifs
    exacts [(hpos _ _).le, hq.le, le_rfl, (hpos _ _).le, le_rfl]
  · intro z
    have hne := fun k x => (hpos k x).ne'
    unfold glueDensP glueDensQ
    split_ifs <;> simp [hq.ne', hne]
  · -- the copy `true` with large `x`: the ratio is small
    intro K hK
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((eventually_mixDens_lt hq0 ha (sub_lt_self a hc) hK).and
      (eventually_gt_atTop (a - c / 2)))
    refine fun h0 => gaussian_prod_count_ne_zero x₀ true (measure_mono_null ?_ h0)
    rintro ⟨x, i⟩ ⟨hx, hi⟩
    obtain rfl : i = true := hi
    obtain ⟨g1, g2⟩ := hx₀ x (le_of_lt hx)
    simp only [mem_ofPred_eq, glueDensP, glueDensQ, g2, ite_true]
    exact ⟨hpos _ _, g1⟩
  · -- the copy `false` with large `x`: the ratio is large
    intro K hK
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
      ((eventually_mixDens_lt hq0 hb (sub_lt_self b hc) (inv_pos.2 hK)).and
        (eventually_gt_atTop (b - c / 2)))
    refine fun h0 => gaussian_prod_count_ne_zero x₀ false (measure_mono_null ?_ h0)
    rintro ⟨x, i⟩ ⟨hx, hi⟩
    obtain rfl : i = false := hi
    obtain ⟨g1, g2⟩ := hx₀ x (le_of_lt hx)
    simp only [mem_ofPred_eq, glueDensP, glueDensQ, g2, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨hpos _ _, by rwa [lt_inv_mul_iff₀ hK] at g1⟩

/-- The gap for `n + 1` more factors `(glueP, glueQ)`. -/
private lemma halfStrict_prod_pi_glue {A A' : Measure X} {D D' : Measure Y}
    [IsProbabilityMeasure A] [IsProbabilityMeasure A'] [IsProbabilityMeasure D]
    [IsProbabilityMeasure D'] (h : HalfStrict A A' D D') {q a b c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h3 : c ≤ a + b) (n : ℕ) (ε : ℝ) :
    hockeyStick ε (A.prod (Measure.pi fun _ : Fin (n + 1) => glueP q a b c))
        (A'.prod (Measure.pi fun _ : Fin (n + 1) => glueQ q a b c))
      < hockeyStick ε (D.prod (Measure.pi fun _ : Fin (n + 1) => glueP q a b c))
        (D'.prod (Measure.pi fun _ : Fin (n + 1) => glueQ q a b c)) := by
  obtain ⟨_, _⟩ := glue_isProbabilityMeasure hq0.le hq1.le hc h3
  induction n generalizing ε with
  | zero =>
    rw [hockeyStick_prod_pi_succ, hockeyStick_prod_pi_succ]
    refine halfStrict_prod_glue ⟨fun ε => ?_, ?_⟩ hq0 hq1 ha hb hc h3 ε
    · rw [hockeyStick_prod_pi_zero, hockeyStick_prod_pi_zero]; exact h.1 ε
    · simp_rw [hockeyStick_prod_pi_zero]; exact h.2
  | succ n ih =>
    rw [hockeyStick_prod_pi_succ, hockeyStick_prod_pi_succ]
    exact halfStrict_prod_glue ⟨fun ε => (ih ε).le, Or.inl fun ε _ => ih ε⟩ hq0 hq1 ha hb hc h3 ε

private lemma sFinite_finset_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞) (M : ι → Measure X)
    [∀ a, SFinite (M a)] : SFinite (∑ a ∈ s, w a • M a) :=
  Finset.sum_induction _ (fun μ => SFinite μ) (fun _ _ _ _ => inferInstance) inferInstance
    fun _ _ => inferInstance

/-- Finite averages with common weights in the first factor. -/
private lemma hockeyStick_finset_average_prod_le {ι : Type*} (s : Finset ι) {w : ι → ℝ≥0∞}
    (hw : ∑ a ∈ s, w a = 1) {K L : ι → Measure X} [∀ a, SFinite (K a)] [∀ a, SFinite (L a)]
    (R R' : Measure Ω) [SFinite R] [SFinite R'] {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ a ∈ s, hockeyStick ε ((K a).prod R) ((L a).prod R') ≤ δ) :
    hockeyStick ε ((∑ a ∈ s, w a • K a).prod R) ((∑ a ∈ s, w a • L a).prod R') ≤ δ := by
  have e : ∀ {M : ι → Measure X} [∀ a, SFinite (M a)] (V : Measure Ω) [SFinite V]
      {S : Set (X × Ω)}, MeasurableSet S →
      ((∑ a ∈ s, w a • M a).prod V) S = ∑ a ∈ s, w a * ((M a).prod V) S := by
    intro M _ V _ S hS
    have hm := fun a => measurable_measure_prodMk_right (μ := M a) hS
    have := sFinite_finset_sum_smul s w M
    rw [Measure.prod_apply_symm hS]
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_finsetSum _ fun a _ => (hm a).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_const_mul _ (hm a), Measure.prod_apply_symm hS]
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [e R hS, e R' hS]
  calc ∑ a ∈ s, w a * ((K a).prod R) S
      ≤ ∑ a ∈ s, w a * (ENNReal.ofReal (Real.exp ε) * ((L a).prod R') S + δ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        gcongr
        exact (apply_le_hockeyStick ε _ _ hS).trans (by gcongr; exact h a ha)
    _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring

/-- **A uniform gap.** On the compact family of shifts, a strict bound for each pair of shifts
gives one smaller bound for all pairs. -/
private lemma exists_uniform_bound {q : ℝ≥0∞} (hq : q ≤ 1) (R R' : Measure Ω)
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ε : ℝ) {M : ℝ≥0∞}
    (h : ∀ v v' : E, ‖v‖ ≤ a → ‖v'‖ ≤ b → ‖v - v'‖ ≤ c →
      hockeyStick ε ((mixStep q 1 v).prod R) ((mixStep q 1 v').prod R') < M) :
    ∃ m < M, ∀ v v' : E, ‖v‖ ≤ a → ‖v'‖ ≤ b → ‖v - v'‖ ≤ c →
      hockeyStick ε ((mixStep q 1 v).prod R) ((mixStep q 1 v').prod R') ≤ m := by
  let K : Set (E × E) := {p | ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b ∧ ‖p.1 - p.2‖ ≤ c}
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : E) a).prod
      (isCompact_closedBall (0 : E) b)).of_isClosed_subset ?_ ?_
    · have c1 : Continuous fun p : E × E => ‖p.1‖ := by fun_prop
      have c2 : Continuous fun p : E × E => ‖p.2‖ := by fun_prop
      have c3 : Continuous fun p : E × E => ‖p.1 - p.2‖ := by fun_prop
      exact (isClosed_le c1 continuous_const).inter
        ((isClosed_le c2 continuous_const).inter (isClosed_le c3 continuous_const))
    · rintro p ⟨h1, h2, -⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  have hK0 : K.Nonempty := ⟨(0, 0), by simpa [K] using ⟨ha, hb, hc⟩⟩
  let G : E × E → ℝ≥0∞ := fun p =>
    hockeyStick ε ((mixStep q 1 p.1).prod R) ((mixStep q 1 p.2).prod R')
  have husc : UpperSemicontinuous G := upperSemicontinuous_hockeyStick_prod hq R R' ε
  obtain ⟨p, hp, hmax⟩ := (husc.upperSemicontinuousOn K).exists_isMaxOn hK0 hK
  have hGmax : ∀ p' ∈ K, G p' ≤ G p := fun p' hp' => hmax hp'
  exact ⟨G p, h p.1 p.2 hp.1 hp.2.1 hp.2.2, fun v v' h1 h2 h3 => hGmax (v, v') ⟨h1, h2, h3⟩⟩

end Gap

/-! ### Fixed batches -/

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A pair that dominates each one-step pair dominates the combined pair. Constant contributions
of the other records reach the two line pairs. -/
private lemma dominates_glue_of_fixedBatch [Nontrivial E] {b : ℕ} (hb0 : 0 < b)
    (hb : b < Fintype.card U) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (hC : 0 < C) {Ω : Type*}
    [MeasurableSpace Ω] {P Q : Measure Ω}
    (hPQ : ∀ (g : U → E) (u₀ : U), (∀ u, ‖g u‖ ≤ C) →
      Dominates P Q (fixedBatchStep b σ g) (fixedBatchStep b σ (Function.update g u₀ 0))) :
    Dominates P Q (glueP ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ))
      (glueQ ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ)) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hb0.trans hb
  have hq0 : 0 ≤ (b : ℝ) / Fintype.card U := by positivity
  have hq1 : (b : ℝ) / Fintype.card U ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hb.le)
  have hs : 0 < C / σ := by positivity
  have h3 : C / σ ≤ 2 * C / σ + C / σ := by
    have : 0 < 2 * C / σ := by positivity
    linarith
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have : Nonempty U := Fintype.card_pos_iff.1 (hb0.trans hb)
  obtain ⟨u₀⟩ := this
  -- the record `u₀` has the contribution `r e`, all other records have `- C e`
  have key : ∀ (r ε : ℝ), |r| ≤ C →
      hockeyStick ε (mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 ((r + C) / σ))
        (mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (C / σ)) ≤ hockeyStick ε P Q := by
    intro r ε hr
    let g : U → E := fun u => if u = u₀ then r • e else -(C • e)
    have hg : ∀ u, ‖g u‖ ≤ C := fun u => by
      by_cases hu : u = u₀
      · simp only [g, hu, ite_true, norm_smul, he, mul_one, Real.norm_eq_abs]; exact hr
      · simp [g, hu, norm_smul, he, abs_of_pos hC]
    have h1 := fixedBatchStep_const_map hb0 hb hσ C r he u₀ (g := g) (fun u hu => ite_eq_right hu)
      (ite_eq_left rfl)
    have h2 := fixedBatchStep_const_map hb0 hb hσ C 0 he u₀ (g := Function.update g u₀ 0)
      (fun u hu => (Function.update_of_ne hu _ _).trans (ite_eq_right hu))
      ((Function.update_self _ _ _).trans (zero_smul ℝ e).symm)
    rw [zero_add] at h2
    rw [← h1, ← h2]
    exact (hockeyStick_map_le ε _ _ (by fun_prop)).trans (hPQ g u₀ hg ε)
  intro ε
  rcases le_total 0 ε with hε | hε
  · rw [hockeyStick_glue hq0 hq1 hs h3 hε]
    have h := key C ε (abs_of_pos hC).le
    rwa [← two_mul, show C / (σ : ℝ) = 2 * C / σ - C / σ by ring] at h
  · rw [hockeyStick_glue_of_nonpos hq0 hq1 hs h3 hε]
    have h := key (-C) ε (by rw [abs_neg, abs_of_pos hC])
    rwa [neg_add_cancel, zero_div, ← sub_self (C / (σ : ℝ))] at h

/-- **Fixed batches: the product of a dominating pair is not tight.** `n = card U` records, batch
size `0 < b < n`, noise `σ > 0`, clipping norm `C > 0`, `T ≥ 2` steps, zero-out adjacency. Let
`(P, Q)` dominate each one-step pair (data, data with one record zeroed). Then for each real `ε`
there is a fixed gap `η > 0`: each adaptive training run has a divergence of at most
`H_ε(P^T ‖ Q^T) - η`. The gap does not depend on the training run or on the record. -/
theorem fixedBatch_product_not_tight [Nontrivial E] {b : ℕ} (hb0 : 0 < b)
    (hb : b < Fintype.card U) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (hC : 0 < C) {T : ℕ} (hT : 2 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (hPQ : ∀ (g : U → E) (u₀ : U), (∀ u, ‖g u‖ ≤ C) →
      Dominates P Q (fixedBatchStep b σ g) (fixedBatchStep b σ (Function.update g u₀ 0)))
    (ε : ℝ) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ (g : ∀ t : ℕ, (Fin t → E) → U → E)
      (hg : ∀ t u, Measurable fun h => g t h u) (u₀ : U), (∀ t h u, ‖g t h u‖ ≤ C) →
      hockeyStick ε (fixedBatchRun (fun _ => b) (fun _ => σ) g hg T)
          (fixedBatchRun (fun _ => b) (fun _ => σ) (zeroOut g u₀) (measurable_zeroOut hg u₀) T) + η
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hb0.trans hb
  have hq0 : 0 < (b : ℝ) / Fintype.card U := div_pos (by exact_mod_cast hb0) hn
  have hq1 : (b : ℝ) / Fintype.card U < 1 := (div_lt_one hn).2 (by exact_mod_cast hb)
  have hq : ENNReal.ofReal ((b : ℝ) / Fintype.card U) ≤ 1 := by simpa using hq1.le
  have hs : 0 < C / σ := by positivity
  have hs2 : 0 < 2 * C / σ := by positivity
  have h3 : C / σ < 2 * C / σ + C / σ := by linarith
  obtain ⟨_, _⟩ := isProbabilityMeasure_glue_step hb hσ hC
  have hPS := dominates_glue_of_fixedBatch hb0 hb hσ hC hPQ
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 + 1 := ⟨T - 2, by omega⟩
  set S := glueP ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ) with hS
  set S' := glueQ ((b : ℝ) / Fintype.card U) (2 * C / σ) (C / σ) (C / σ) with hS'
  have := fun v : E => mixStep_isProbabilityMeasure hq 1 v
  -- one bound for all first steps, strictly below the product of the combined pairs
  obtain ⟨m, hm, hbound⟩ := exists_uniform_bound (E := E) hq
    (Measure.pi fun _ : Fin (n + 1) => S) (Measure.pi fun _ : Fin (n + 1) => S')
    hs2.le hs.le hs.le ε (M := hockeyStick ε (Measure.pi fun _ : Fin (n + 1 + 1) => S)
      (Measure.pi fun _ : Fin (n + 1 + 1) => S')) (fun v v' h1 h2 h4 => by
      refine (halfStrict_prod_pi_glue (D := S) (D' := S')
        ⟨dominates_mixStep_three hq0.le hq1.le hs2 hs hs h3.le h1 h2 h4,
          mixStep_lt_glue hq0 hq1 hs2 hs hs h3 h1 h2 h4⟩ hq0 hq1 hs2 hs hs h3.le n ε).trans_le
          (le_of_eq ?_)
      rw [← pi_map_piFinSuccAbove_last (fun _ => S) (n + 1),
        ← pi_map_piFinSuccAbove_last (fun _ => S') (n + 1), hockeyStick_map_equiv])
  have hfin : m < hockeyStick ε (Measure.pi fun _ : Fin (n + 1 + 1) => P)
      (Measure.pi fun _ : Fin (n + 1 + 1) => Q) :=
    hm.trans_le (Dominates.pi_const hPS (n + 1 + 1) ε)
  refine ⟨_, tsub_pos_of_lt hfin, ?_⟩
  intro g hg u₀ hgC
  refine le_trans ?_ (add_tsub_cancel_of_le hfin.le).le
  gcongr
  -- the run: all later steps are dominated by the combined pair
  have := isMarkovKernel_fixedBatchKernel (fun _ => hb) (fun _ => σ) hg
  have := isMarkovKernel_fixedBatchKernel (fun _ => hb) (fun _ => σ) (measurable_zeroOut hg u₀)
  have hstep : ∀ t hist, Dominates S S' (fixedBatchKernel (fun _ => b) (fun _ => σ) g hg t hist)
      (fixedBatchKernel (fun _ => b) (fun _ => σ) (zeroOut g u₀) (measurable_zeroOut hg u₀) t
        hist) := fun t hist => dominates_fixedBatchStep hb0 hb hσ hC (hgC t hist) u₀
  refine (hockeyStick_adaptiveRun_succ_le hstep (n + 1) ε).trans ?_
  -- the first step is a mean of translated and scaled pairs of the family
  change hockeyStick ε ((fixedBatchStep b σ (g 0 Fin.elim0)).prod _)
    ((fixedBatchStep b σ (Function.update (g 0 Fin.elim0) u₀ 0)).prod _) ≤ m
  have hg0 := hgC 0 Fin.elim0
  set g₀ := g 0 Fin.elim0
  obtain ⟨hw1, hw2⟩ := swap_sum_weights hb0 hb u₀
  have e : fixedBatchStep b σ g₀ = fixedBatchStep b σ (Function.update g₀ u₀ (g₀ u₀)) := by
    rw [Function.update_eq_self]
  rw [e, fixedBatchStep_update_eq hb0 hb hσ, fixedBatchStep_update_eq hb0 hb hσ]
  have hsf : ∀ (z : E) (B : Finset U), SFinite (∑ j ∈ B, (b : ℝ≥0∞)⁻¹ •
      (mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 ((σ : ℝ)⁻¹ • (z - g₀ j))).map
        fun x => (∑ u ∈ B, g₀ u) + (σ : ℝ) • x) := fun z B => sFinite_finset_sum_smul B _ _
  have := hsf (g₀ u₀)
  have := hsf 0
  refine hockeyStick_finset_average_prod_le _ hw1 _ _ fun B hB => ?_
  refine hockeyStick_finset_average_prod_le _ (hw2 B hB) _ _ fun j _ => ?_
  have hT : Measurable fun x : E => (∑ u ∈ B, g₀ u) + (σ : ℝ) • x := by fun_prop
  have key : ∀ (M : Measure E) [IsProbabilityMeasure M] (R : Measure (Fin (n + 1) → ℝ × Bool))
      [IsProbabilityMeasure R], (M.map fun x => (∑ u ∈ B, g₀ u) + (σ : ℝ) • x).prod R
        = (M.prod R).map (Prod.map (fun x => (∑ u ∈ B, g₀ u) + (σ : ℝ) • x) id) := by
    intro M _ R _
    rw [← Measure.map_prod_map _ _ hT measurable_id, Measure.map_id]
  have hnorm : ∀ {w : E} {r : ℝ}, ‖w‖ ≤ r → ‖(σ : ℝ)⁻¹ • w‖ ≤ r / σ := fun {w r} hw => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ'.le, div_eq_inv_mul]
    gcongr
  rw [key, key]
  refine (hockeyStick_map_le ε _ _ (hT.prodMap measurable_id)).trans
    (hbound _ _ (hnorm ?_) (hnorm ?_) ?_)
  · exact (norm_sub_le _ _).trans (by linarith [hg0 u₀, hg0 j])
  · rw [zero_sub, norm_neg]
    exact hg0 j
  · rw [← smul_sub]
    refine hnorm ?_
    rw [sub_sub_sub_cancel_right, sub_zero]
    exact hg0 u₀

/-! ### An adaptive run above the product of the line pair -/

section Switch

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- **A lower bound for a second step that depends on the first output.** The first step has the
densities `r`, `r'`. The second step is a mean over the divergences at the shifted levels. -/
private lemma lintegral_le_hockeyStick_compProd (ν : Measure Z) [SFinite ν] {r r' : Z → ℝ}
    (hr : Measurable r) (hr' : Measurable r') (h0 : ∀ z, 0 < r z) (h0' : ∀ z, 0 < r' z)
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r z))]
    [IsProbabilityMeasure (ν.withDensity fun z => ENNReal.ofReal (r' z))] {K K' : Kernel Z X}
    [IsMarkovKernel K] [IsMarkovKernel K'] {μ : Measure X} {k k' : Z → X → ℝ≥0∞}
    (hk : Measurable fun p : Z × X => k p.1 p.2) (hk' : Measurable fun p : Z × X => k' p.1 p.2)
    (hK : ∀ z, K z = μ.withDensity (k z)) (hK' : ∀ z, K' z = μ.withDensity (k' z)) (ε : ℝ)
    (hm : Measurable fun z =>
      ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) (K z) (K' z)) :
    ∫⁻ z, ENNReal.ofReal (r z) * hockeyStick (ε + Real.log (r' z / r z)) (K z) (K' z) ∂ν
      ≤ hockeyStick ε ((ν.withDensity fun z => ENNReal.ofReal (r z)) ⊗ₘ K)
          ((ν.withDensity fun z => ENNReal.ofReal (r' z)) ⊗ₘ K') := by
  have mr : Measurable fun z => ENNReal.ofReal (r z) := by fun_prop
  have mr' : Measurable fun z => ENNReal.ofReal (r' z) := by fun_prop
  have hform : ∀ (L : Kernel Z X) [IsMarkovKernel L] {g : Z → ℝ≥0∞}, Measurable g →
      [SFinite (ν.withDensity g)] → ∀ {S : Set (Z × X)}, MeasurableSet S →
      ((ν.withDensity g) ⊗ₘ L) S = ∫⁻ z, g z * L z (Prod.mk z ⁻¹' S) ∂ν := by
    intro L _ g hg _ S hS
    rw [Measure.compProd_apply hS, lintegral_withDensity_eq_lintegral_mul _ hg
      (Kernel.measurable_kernel_prodMk_left hS)]
    rfl
  set c := ENNReal.ofReal (Real.exp ε) with hc
  -- the Neyman–Pearson set of the two joint laws
  let W : Set (Z × X) :=
    {p | c * ENNReal.ofReal (r' p.1) * k' p.1 p.2 < ENNReal.ofReal (r p.1) * k p.1 p.2}
  have hW : MeasurableSet W := measurableSet_lt
    (((mr'.comp measurable_fst).const_mul c).mul hk') ((mr.comp measurable_fst).mul hk)
  have hfin : c * ((ν.withDensity fun z => ENNReal.ofReal (r' z)) ⊗ₘ K') W ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hle : (∫⁻ z, ENNReal.ofReal (r z)
        * hockeyStick (ε + Real.log (r' z / r z)) (K z) (K' z) ∂ν)
      + c * ((ν.withDensity fun z => ENNReal.ofReal (r' z)) ⊗ₘ K') W
      ≤ ((ν.withDensity fun z => ENNReal.ofReal (r z)) ⊗ₘ K) W := by
    rw [hform K mr hW, hform K' mr' hW,
      ← lintegral_const_mul _ (by exact mr'.mul (Kernel.measurable_kernel_prodMk_left hW)),
      ← lintegral_add_left hm]
    refine lintegral_mono fun z => ?_
    have mk : Measurable (k z) := hk.comp measurable_prodMk_left
    have mk' : Measurable (k' z) := hk'.comp measurable_prodMk_left
    have hnp := fun {T : Set X} (hT : MeasurableSet T) =>
      neymanPearson_optimal (μ := μ) mk mk' (ENNReal.ofReal (r z)) (c * ENNReal.ofReal (r' z)) hT
    rw [← hK, ← hK'] at hnp
    change _ + c * (_ * K' z
        {x | c * ENNReal.ofReal (r' z) * k' z x < ENNReal.ofReal (r z) * k z x})
      ≤ _ * K z {x | c * ENNReal.ofReal (r' z) * k' z x < ENNReal.ofReal (r z) * k z x}
    set V : Set X := {x | c * ENNReal.ofReal (r' z) * k' z x < ENNReal.ofReal (r z) * k z x}
    have hVfin : c * ENNReal.ofReal (r' z) * K' z V ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    have hV0 : c * ENNReal.ofReal (r' z) * K' z V ≤ ENNReal.ofReal (r z) * K z V := by
      simpa using hnp MeasurableSet.empty
    rw [← mul_assoc c]
    refine (add_le_add_left (?_ : _ ≤ ENNReal.ofReal (r z) * K z V
      - c * ENNReal.ofReal (r' z) * K' z V) _).trans (tsub_add_cancel_of_le hV0).le
    rw [hockeyStick, ENNReal.mul_iSup]
    refine iSup_le fun T => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hT => ?_
    rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, ← mul_assoc,
      ← slice_weight (h0 z) (h0' z) ε, tsub_le_iff_right]
    refine (ENNReal.add_le_add_iff_right hVfin).1 ?_
    refine (hnp hT).trans (le_of_eq ?_)
    rw [add_right_comm, tsub_add_cancel_of_le hV0, add_comm]
  refine (ENNReal.le_sub_of_add_le_right hfin hle).trans ?_
  exact le_iSup₂ (f := fun (S : Set (Z × X)) (_ : MeasurableSet S) =>
    ((ν.withDensity fun z => ENNReal.ofReal (r z)) ⊗ₘ K) S
      - c * ((ν.withDensity fun z => ENNReal.ofReal (r' z)) ⊗ₘ K') S) W hW

/-- The density of the line mixture. -/
private lemma mixStep_line_eq_withDensity {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) :
    mixStep (ENNReal.ofReal q) 1 a
      = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (mixDens q a x) := by
  have h : stdGaussian ℝ = gaussianReal 0 1 := by
    rw [← isoGaussian_one, isoGaussian_line, one_pow]
  rw [mixStep_eq_withDensity hq0 hq1, h]
  congr 1
  funext x
  have h1 := mixE_smul q a (e := (1 : ℝ)) (by simp) x
  simp only [smul_eq_mul, mul_one] at h1
  rw [h1]
  simp

/-- The density of a product of `n` equal laws on the line. -/
private lemma pi_withDensity_eq (γ : Measure ℝ) [IsProbabilityMeasure γ] {f : ℝ → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    [IsProbabilityMeasure (γ.withDensity fun x => ENNReal.ofReal (f x))] (n : ℕ) :
    (Measure.pi fun _ : Fin n => γ.withDensity fun x => ENNReal.ofReal (f x))
      = (Measure.pi fun _ : Fin n => γ).withDensity
          fun z => ENNReal.ofReal (∏ i, f (z i)) := by
  have hf1 : Integrable f γ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    exact measure_lt_top _ _
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => f) fun i => hf1.restrict)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => h0 _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => f x),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => h0 x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (ht i),
    ofReal_integral_eq_lintegral_ofReal hf1.restrict (ae_of_all _ fun x => h0 x)]

/-- The transcript is determined by the kernels of its steps. -/
private lemma adaptiveRun_congr {Y : Type*} [MeasurableSpace Y]
    {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y} (n : ℕ) (h : ∀ t < n, κ t = κ' t) :
    adaptiveRun κ n = adaptiveRun κ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adaptiveRun, adaptiveRun, ih fun t ht => h t (by omega), h n (by omega)]

/-- Statistics of the outputs: the last step apart. -/
private lemma hockeyStick_compProd_le_adaptiveRun {Y : Type*} [MeasurableSpace Y]
    {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y} [∀ t, IsMarkovKernel (κ t)]
    [∀ t, IsMarkovKernel (κ' t)] {f : Y → X} (hf : Measurable f) (n : ℕ)
    {K K' : Kernel (Fin n → X) X} [IsMarkovKernel K] [IsMarkovKernel K']
    (h : ∀ y, (κ n y).map f = K fun i => f (y i)) (h' : ∀ y, (κ' n y).map f = K' fun i => f (y i))
    (ε : ℝ) :
    hockeyStick ε (((adaptiveRun κ n).map fun y i => f (y i)) ⊗ₘ K)
        (((adaptiveRun κ' n).map fun y i => f (y i)) ⊗ₘ K')
      ≤ hockeyStick ε (adaptiveRun κ (n + 1)) (adaptiveRun κ' (n + 1)) := by
  have hF : Measurable fun (y : Fin n → Y) i => f (y i) := by fun_prop
  have key : ∀ (M : Measure (Fin n → Y)) [IsProbabilityMeasure M] (η : Kernel (Fin n → Y) Y)
      [IsMarkovKernel η] (L : Kernel (Fin n → X) X) [IsMarkovKernel L],
      (∀ y, (η y).map f = L fun i => f (y i)) →
      ((M ⊗ₘ η).map fun p => (Fin.snoc p.1 p.2 : Fin (n + 1) → Y)).map
          (fun y => ((fun i : Fin n => f (y i.castSucc)), f (y (Fin.last n))))
        = (M.map fun y i => f (y i)) ⊗ₘ L := by
    intro M _ η _ L _ hη
    have hG : Measurable fun y : Fin (n + 1) → Y =>
        ((fun i : Fin n => f (y i.castSucc)), f (y (Fin.last n))) := by fun_prop
    have := (Measure.isProbabilityMeasure_map_iff (μ := M) hF.aemeasurable).2 inferInstance
    rw [Measure.map_map hG measurable_snoc]
    have e : (fun y : Fin (n + 1) → Y => ((fun i : Fin n => f (y i.castSucc)), f (y (Fin.last n))))
        ∘ (fun p : (Fin n → Y) × Y => (Fin.snoc p.1 p.2 : Fin (n + 1) → Y))
        = Prod.map (fun y i => f (y i)) f := by
      funext p
      simp [Prod.map]
    rw [e]
    ext S hS
    rw [Measure.map_apply (hF.prodMap hf) hS, Measure.compProd_apply ((hF.prodMap hf) hS),
      Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hF]
    refine lintegral_congr fun y => ?_
    rw [← hη y, Measure.map_apply hf (measurable_prodMk_left hS)]
    rfl
  rw [← key _ (κ n) K h, ← key _ (κ' n) K' h']
  exact hockeyStick_map_le ε _ _ (by fun_prop)

end Switch

/-- For `ε < 0` the line pair `(0, s)` has a larger divergence than `(2 s, s)`. -/
private lemma hockeyStick_two_one_lt_zero_one {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : 0 < s)
    {ε : ℝ} (hε : ε < 0) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (2 * s)) (mixStep (ENNReal.ofReal q) 1 s)
      < hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (0 : ℝ)) (mixStep (ENNReal.ofReal q) 1 s) := by
  have e1 : 2 * s - s = s := by ring
  have h := mixStep_lt_glue (E := ℝ) (v := 2 * s) (v' := s) hq0 hq1 (by linarith : 0 < 2 * s) hs hs
    (by linarith) (by rw [Real.norm_of_nonneg (by linarith)]) (by rw [Real.norm_of_nonneg hs.le])
    (by rw [e1, Real.norm_of_nonneg hs.le])
  rcases h with h | h
  · -- the pair reaches the combined pair for `ε > 0`
    have h1 := h 1 one_pos
    rw [hockeyStick_glue hq0.le hq1.le hs (by linarith) zero_le_one, e1] at h1
    exact absurd h1 (lt_irrefl _)
  · have h1 := h ε hε
    rwa [hockeyStick_glue_of_nonpos hq0.le hq1.le hs (by linarith) hε.le, sub_self] at h1

/-- **Some adaptive run is strictly worse than the product of the line pair.** For `T ≥ 2` and each
real `ε` there is an adaptive training run with a divergence that is strictly larger than that of
the `T`-fold product of the scalar pair with the shifts `2 C / σ` and `C / σ`. The run uses the
contributions of that pair in the first `T - 1` steps. In the last step it changes the sign of the
contribution of `u₀` (the pair `(0, C / σ)`) if the accumulated privacy loss is larger than `ε`. -/
theorem fixedBatch_adaptive_gt_line [Nontrivial E] {b : ℕ} (hb0 : 0 < b)
    (hb : b < Fintype.card U) {σ : ℝ≥0} (hσ : σ ≠ 0) {C : ℝ} (hC : 0 < C) {T : ℕ} (hT : 2 ≤ T)
    (u₀ : U) (ε : ℝ) :
    ∃ (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t u, Measurable fun h => g t h u),
      (∀ t h u, ‖g t h u‖ ≤ C) ∧
      hockeyStick ε
          (Measure.pi fun _ : Fin T =>
            mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (2 * C / σ))
          (Measure.pi fun _ : Fin T =>
            mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (C / σ))
        < hockeyStick ε (fixedBatchRun (fun _ => b) (fun _ => σ) g hg T)
          (fixedBatchRun (fun _ => b) (fun _ => σ) (zeroOut g u₀) (measurable_zeroOut hg u₀)
            T) := by
  classical
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hb0.trans hb
  have hq0 : 0 < (b : ℝ) / Fintype.card U := div_pos (by exact_mod_cast hb0) hn
  have hq1 : (b : ℝ) / Fintype.card U < 1 := (div_lt_one hn).2 (by exact_mod_cast hb)
  have hq : ENNReal.ofReal ((b : ℝ) / Fintype.card U) ≤ 1 := by simpa using hq1.le
  have hs : 0 < C / σ := by positivity
  set q : ℝ := (b : ℝ) / Fintype.card U
  set s : ℝ := C / σ with hsdef
  have h2s : 2 * C / σ = 2 * s := by rw [hsdef]; ring
  rw [h2s]
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 + 1 := ⟨T - 2, by omega⟩
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have hprob := fun a : ℝ => mixStep_isProbabilityMeasure hq 1 a
  have hdens := fun a : ℝ => mixStep_line_eq_withDensity hq0.le hq1.le a
  have hdprob : ∀ a : ℝ, IsProbabilityMeasure
      ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (mixDens q a x)) := fun a => by
    rw [← hdens a]; exact hprob a
  have hpos := mixDens_pos hq0 hq1
  have hmd := fun a : ℝ => TwoMix.measurable_mixDens q a
  -- the densities of the statistics of the first steps
  let r : ℝ → ∀ m : ℕ, (Fin m → ℝ) → ℝ := fun a m z => ∏ i, mixDens q a (z i)
  have hr0 : ∀ a m z, 0 < r a m z := fun a m z => Finset.prod_pos fun i _ => hpos _ _
  have hrm : ∀ a m, Measurable (r a m) := fun a m =>
    Finset.measurable_fun_prod _ fun i _ => (hmd a).comp (measurable_pi_apply i)
  have hpi : ∀ a m, (Measure.pi fun _ : Fin m => mixStep (ENNReal.ofReal q) 1 a)
      = (Measure.pi fun _ : Fin m => gaussianReal 0 1).withDensity
          fun z => ENNReal.ofReal (r a m z) := fun a m => by
    rw [hdens a]
    exact pi_withDensity_eq _ (hmd a) (fun x => (hpos a x).le) m
  have hpip : ∀ a m, IsProbabilityMeasure
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).withDensity
        fun z => ENNReal.ofReal (r a m z)) :=
    fun a m => by rw [← hpi]; infer_instance
  -- the event "the accumulated loss is larger than `ε`"
  let W : ∀ m : ℕ, Set (Fin m → ℝ) := fun m => {z | Real.exp ε * r s m z < r (2 * s) m z}
  have hW : ∀ m, MeasurableSet (W m) := fun m =>
    measurableSet_lt ((hrm s m).const_mul _) (hrm (2 * s) m)
  let f : E → ℝ := fun x => inner ℝ e ((σ : ℝ)⁻¹ • (x + (b * C) • e))
  have hf : Measurable f := by fun_prop
  -- the contribution of `u₀`, as a multiple of `e`
  let ρ : ∀ t : ℕ, (Fin t → E) → ℝ := fun t h =>
    if t = n + 1 ∧ (fun i => f (h i)) ∈ W t then -C else C
  have hρm : ∀ t, Measurable (ρ t) := fun t => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter
      ((hW t).preimage (measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)))
  have hρ : ∀ t h, |ρ t h| ≤ C := fun t h => by
    simp only [ρ]; split_ifs <;> simp [abs_of_pos hC]
  let g : ∀ t : ℕ, (Fin t → E) → U → E := fun t h u => if u = u₀ then ρ t h • e else -(C • e)
  have hg : ∀ t u, Measurable fun h => g t h u := fun t u => by
    by_cases hu : u = u₀
    · simp only [g, hu, ite_true]; exact (hρm t).smul_const e
    · simp only [g, hu, ite_false]; exact measurable_const
  refine ⟨g, hg, fun t h u => ?_, ?_⟩
  · by_cases hu : u = u₀
    · simp only [g, hu, ite_true, norm_smul, he, mul_one, Real.norm_eq_abs]; exact hρ t h
    · simp [g, hu, norm_smul, he, abs_of_pos hC]
  have := isMarkovKernel_fixedBatchKernel (fun _ => hb) (fun _ => σ) hg
  have := isMarkovKernel_fixedBatchKernel (fun _ => hb) (fun _ => σ) (measurable_zeroOut hg u₀)
  set κ := fixedBatchKernel (fun _ => b) (fun _ => σ) g hg with hκ
  set κ' := fixedBatchKernel (fun _ => b) (fun _ => σ) (zeroOut g u₀) (measurable_zeroOut hg u₀)
    with hκ'
  -- the laws of the statistic `f` of one step
  have hlaw : ∀ t h, (κ t h).map f = mixStep (ENNReal.ofReal q) 1 ((ρ t h + C) / σ) := fun t h =>
    fixedBatchStep_const_map hb0 hb hσ C (ρ t h) he u₀ (g := g t h) (fun u hu => ite_eq_right hu)
      (ite_eq_left rfl)
  have hlaw' : ∀ t h, (κ' t h).map f = mixStep (ENNReal.ofReal q) 1 s := fun t h => by
    have h1 := fixedBatchStep_const_map hb0 hb hσ C 0 he u₀ (g := zeroOut g u₀ t h)
      (fun u hu => (Function.update_of_ne hu _ _).trans (ite_eq_right hu))
      ((Function.update_self _ _ _).trans (zero_smul ℝ e).symm)
    rw [zero_add] at h1
    exact h1
  -- the first `n + 1` steps are a product
  have hrun' : (adaptiveRun κ' (n + 1)).map (fun y i => f (y i))
      = Measure.pi fun _ : Fin (n + 1) => mixStep (ENNReal.ofReal q) 1 s :=
    SGD.adaptiveRun_map_eq_pi κ' hf (fun _ => mixStep (ENNReal.ofReal q) 1 s) hlaw' (n + 1)
  have hrun : (adaptiveRun κ (n + 1)).map (fun y i => f (y i))
      = Measure.pi fun _ : Fin (n + 1) => mixStep (ENNReal.ofReal q) 1 (2 * s) := by
    -- the kernels with the constant contributions
    let g₁ : ∀ t : ℕ, (Fin t → E) → U → E := fun _ _ u => if u = u₀ then C • e else -(C • e)
    have hg₁ : ∀ t u, Measurable fun h => g₁ t h u := fun _ _ => measurable_const
    have := isMarkovKernel_fixedBatchKernel (fun _ => hb) (fun _ => σ) hg₁
    have h1 : adaptiveRun κ (n + 1)
        = adaptiveRun (fixedBatchKernel (fun _ => b) (fun _ => σ) g₁ hg₁) (n + 1) := by
      refine adaptiveRun_congr _ fun t ht => ?_
      ext1 h
      change fixedBatchStep b σ (g t h) = fixedBatchStep b σ (g₁ t h)
      congr 1
      funext u
      have : ρ t h = C := ite_eq_right fun h' => ht.ne h'.1
      simp only [g, g₁, this]
    rw [h1]
    refine SGD.adaptiveRun_map_eq_pi _ hf (fun _ => mixStep (ENNReal.ofReal q) 1 (2 * s))
      (fun t h => ?_) (n + 1)
    have h2 := fixedBatchStep_const_map hb0 hb hσ C C he u₀ (g := g₁ t h)
      (fun u hu => ite_eq_right hu) (ite_eq_left rfl)
    rw [← two_mul, h2s] at h2
    exact h2
  -- the last step as a kernel of the statistics
  let K : Kernel (Fin (n + 1) → ℝ) ℝ := Kernel.piecewise (hW (n + 1))
    (Kernel.const _ (mixStep (ENNReal.ofReal q) 1 (0 : ℝ)))
    (Kernel.const _ (mixStep (ENNReal.ofReal q) 1 (2 * s)))
  let K' : Kernel (Fin (n + 1) → ℝ) ℝ := Kernel.const _ (mixStep (ENNReal.ofReal q) 1 s)
  have hKz : ∀ z, K z = mixStep (ENNReal.ofReal q) 1 (if z ∈ W (n + 1) then 0 else 2 * s) :=
    fun z => by
      simp only [K, Kernel.piecewise_apply, Kernel.const_apply]
      split_ifs <;> rfl
  have hlast : ∀ y, (κ (n + 1) y).map f = K fun i => f (y i) := fun y => by
    rw [hlaw, hKz]
    congr 1
    by_cases hy : (fun i => f (y i)) ∈ W (n + 1)
    · simp [ρ, hy]
    · simp only [ρ, hy, and_false, ite_false]
      rw [← two_mul, h2s]
  refine lt_of_lt_of_le ?_ (hockeyStick_compProd_le_adaptiveRun (κ := κ) (κ' := κ') hf (n + 1)
    (K := K) (K' := K') hlast (fun y => hlaw' (n + 1) y) ε)
  rw [hrun, hrun']
  -- both sides as integrals over the statistics of the first steps
  have hleft : hockeyStick ε
      (Measure.pi fun _ : Fin (n + 1 + 1) => mixStep (ENNReal.ofReal q) 1 (2 * s))
      (Measure.pi fun _ : Fin (n + 1 + 1) => mixStep (ENNReal.ofReal q) 1 s)
      = hockeyStick ε ((mixStep (ENNReal.ofReal q) 1 (2 * s)).prod
          (Measure.pi fun _ : Fin (n + 1) => mixStep (ENNReal.ofReal q) 1 (2 * s)))
        ((mixStep (ENNReal.ofReal q) 1 s).prod
          (Measure.pi fun _ : Fin (n + 1) => mixStep (ENNReal.ofReal q) 1 s)) := by
    rw [← pi_map_piFinSuccAbove_last (fun _ => mixStep (ENNReal.ofReal q) 1 (2 * s)) (n + 1),
      ← pi_map_piFinSuccAbove_last (fun _ => mixStep (ENNReal.ofReal q) 1 s) (n + 1),
      hockeyStick_map_equiv]
  have hle1 := hockeyStick_le_one
    (P := Measure.pi fun _ : Fin (n + 1 + 1) => mixStep (ENNReal.ofReal q) 1 (2 * s))
    (Q := Measure.pi fun _ : Fin (n + 1 + 1) => mixStep (ENNReal.ofReal q) 1 s) ε
  have := hpip (2 * s) (n + 1)
  have := hpip s (n + 1)
  rw [hleft, hpi, hpi, hockeyStick_prod_withDensity _ _ _ (hrm _ _) (hrm _ _)
    (fun z => (hr0 _ _ z).le) (fun z => (hr0 _ _ z).le)
    (fun z => by simp [(hr0 (2 * s) (n + 1) z).ne', (hr0 s (n + 1) z).ne'])] at hle1 ⊢
  have hms := fun a : ℝ => measurable_slice_hockeyStick (mixStep (ENNReal.ofReal q) 1 a)
    (mixStep (ENNReal.ofReal q) 1 s) (hrm (2 * s) (n + 1)) (hrm s (n + 1)) ε
  have hm : Measurable fun z => ENNReal.ofReal (r (2 * s) (n + 1) z) * hockeyStick
      (ε + Real.log (r s (n + 1) z / r (2 * s) (n + 1) z)) (K z) (K' z) := by
    convert Measurable.ite (hW (n + 1)) (hms 0) (hms (2 * s)) using 2 with z
    rw [hKz]
    by_cases hz : z ∈ W (n + 1)
    · simp only [hz, ite_true]; exact (ite_eq_left hz).symm
    · simp only [hz, ite_false]; exact (ite_eq_right hz).symm
  -- on the event `W` the level is negative, and the pair `(0, s)` is strictly larger
  have hlev : ∀ z ∈ W (n + 1), ε + Real.log (r s (n + 1) z / r (2 * s) (n + 1) z) < 0 := by
    intro z hz
    have h1 : r s (n + 1) z / r (2 * s) (n + 1) z < Real.exp (-ε) := by
      rw [div_lt_iff₀ (hr0 _ _ _), Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)]
      exact hz
    have := (Real.log_lt_iff_lt_exp (div_pos (hr0 _ _ _) (hr0 _ _ _))).2 h1
    linarith
  refine lt_of_lt_of_le ?_ (lintegral_le_hockeyStick_compProd _ (hrm _ _) (hrm _ _)
    (hr0 (2 * s) (n + 1)) (hr0 s (n + 1)) (μ := gaussianReal 0 1)
    (k := fun z x => ENNReal.ofReal (mixDens q (if z ∈ W (n + 1) then 0 else 2 * s) x))
    (k' := fun _ x => ENNReal.ofReal (mixDens q s x)) ?_ ?_
    (fun z => by rw [hKz, hdens]) (fun _ => hdens s) ε hm)
  · refine lintegral_strict_mono_of_ae_le_of_ae_lt_on (s := W (n + 1)) hm.aemeasurable
      (hle1.trans_lt ENNReal.one_lt_top).ne (ae_of_all _ fun z => ?_) ?_
      (ae_of_all _ fun z hz => ?_)
    · by_cases hz : z ∈ W (n + 1)
      · simp only [hKz, hz, ite_true]
        gcongr
        exact (hockeyStick_two_one_lt_zero_one hq0 hq1 hs (hlev z hz)).le
      · simp only [hKz, hz, ite_false]
        exact le_rfl
    · -- `W` contains a box of large values
      have hk : 0 < min (Real.exp (-ε)) 1 := lt_min (Real.exp_pos _) one_pos
      obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
        (eventually_mixDens_lt hq0 (by linarith : 0 < 2 * s) (by linarith : s < 2 * s) hk)
      have hbox : (univ.pi fun _ : Fin (n + 1) => Ioi x₀) ⊆ W (n + 1) := by
        intro z hz
        have h1 : r s (n + 1) z < ∏ i, (min (Real.exp (-ε)) 1 * mixDens q (2 * s) (z i)) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hpos _ _)
            (fun i _ => hx₀ _ (le_of_lt (hz i trivial))) Finset.univ_nonempty
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        have h2 : min (Real.exp (-ε)) 1 ^ (n + 1) ≤ Real.exp (-ε) :=
          (pow_le_of_le_one hk.le (min_le_right _ _) (Nat.succ_ne_zero n)).trans (min_le_left _ _)
        have h3 := h1.trans_le (mul_le_mul_of_nonneg_right h2 (hr0 (2 * s) (n + 1) z).le)
        rw [Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _)] at h3
        exact h3
      refine fun h0 => ?_
      have h1 := measure_mono_null hbox h0
      rw [Measure.pi_pi, Finset.prod_const] at h1
      have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero (eq_zero_of_pow_eq_zero h1)
      simp at h2
    · simp only [hKz, hz, ite_true]
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (hr0 _ _ z)).ne' ENNReal.ofReal_ne_top
        (hockeyStick_two_one_lt_zero_one hq0 hq1 hs (hlev z hz))
  · have e : (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        ENNReal.ofReal (mixDens q (if p.1 ∈ W (n + 1) then 0 else 2 * s) p.2))
        = fun p => if p.1 ∈ W (n + 1) then ENNReal.ofReal (mixDens q 0 p.2)
          else ENNReal.ofReal (mixDens q (2 * s) p.2) := by
      funext p
      by_cases hz : p.1 ∈ W (n + 1) <;> simp only [hz, ite_true, ite_false]
    rw [e]
    exact Measurable.ite ((hW (n + 1)).preimage measurable_fst)
      ((hmd 0).comp measurable_snd).ennreal_ofReal
      ((hmd (2 * s)).comp measurable_snd).ennreal_ofReal
  · exact ((hmd s).comp measurable_snd).ennreal_ofReal

end DPLean
