import DPLean.MultiAttribution.Defs
import DPLean.OneDirection.StrictCrossing

/-!
# Conjecture 6.2 of arXiv 2602.09338 is false for each sampling rate in `(0, 1)` and each positive noise level

Data set: user `u` has `k` examples, there are `M` more examples, and each pair of examples shares one private user. So each
other user has at most two examples, and all examples are neighbours. The mechanism has `3` steps, the separation `b = 2`
and `C = 1` (DP-SGD). If an example of another person takes part in step `1`, the batch of step `2` is empty, and step `3` stays
available. So the participations of `u` in step `1` and in step `3` are dependent.

`conjecture_false`: for each `p` in `(0, 1)`, each `σ > 0` and each `1 ≤ k ≤ K` with `K ≥ 2`, the single-user bound for `k`
examples fails. The case `k = K ≥ 2` refutes the conjecture with one common bound for all users. The case `k = 1 < K` says nothing
about the common bound `1`.

Proof: write the two likelihood ratios in closed form (`claimLR`, `trueLR`) and compare their moments of a large order `j + 1`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

/-- The likelihood ratio of one step with `Bin(k, p)` examples and noise `σ`, for `0 ≤ p ≤ 1` and `σ > 0`. -/
noncomputable def binLR (k : ℕ) (p : ℝ) (σ : ℝ≥0) (y : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), k.choose j * p ^ j * (1 - p) ^ (k - j) * Real.exp (j * y / σ ^ 2 - (j : ℝ) ^ 2 / (2 * σ ^ 2))

/-- The likelihood ratio of the single-user law, for `n = 3`, `b = 2`, `C = 1`, `0 ≤ p ≤ 1` and `σ > 0` (`singleUserLaw_eq`). -/
noncomputable def claimLR (k : ℕ) (p : ℝ) (σ : ℝ≥0) (y : Fin 3 → ℝ) : ℝ :=
  (binLR k p σ (y 0) - (1 - p) ^ k) * binLR k p σ (y 2) +
    (1 - p) ^ k * ((binLR k p σ (y 1) - (1 - p) ^ k) + (1 - p) ^ k * binLR k p σ (y 2))

/-- The likelihood ratio of Algorithm 4 for the data set above, with `M` other examples, for `0 ≤ p ≤ 1` and `σ > 0`
(`algFourLaw_eq`). -/
noncomputable def trueLR (k M : ℕ) (p : ℝ) (σ : ℝ≥0) (y : Fin 3 → ℝ) : ℝ :=
  claimLR k p σ y + (1 - p) ^ k * (1 - (1 - p) ^ M) *
    ((1 - (1 - p) ^ k * (1 + (1 - p) ^ M)) * binLR k p σ (y 2) - binLR k p σ (y 1) + (1 - p) ^ k * (1 + (1 - p) ^ M))

/-- The users of the data set: one user `none` with the first `k` examples, and one user for each unordered pair. -/
def pairAttr (k M : ℕ) (e : Fin k ⊕ Fin M) : Finset (Option (Sym2 (Fin k ⊕ Fin M))) :=
  (if e.isLeft then {none} else ∅) ∪ (univ.filter fun s : Sym2 (Fin k ⊕ Fin M) => e ∈ s).map Function.Embedding.some

/-! ### The density of a finite mixture of Gaussian products -/

/-- The likelihood ratio of `N(a, σ²)` against `N(0, σ²)`, for `σ > 0`. -/
noncomputable def gexp (σ : ℝ≥0) (a y : ℝ) : ℝ := Real.exp (a * y / σ ^ 2 - a ^ 2 / (2 * σ ^ 2))

lemma gexp_pos (σ : ℝ≥0) (a y : ℝ) : 0 < gexp σ a y := Real.exp_pos _

lemma gexp_zero (σ : ℝ≥0) (y : ℝ) : gexp σ 0 y = 1 := by simp [gexp]

@[fun_prop]
lemma measurable_gexp (σ : ℝ≥0) (a : ℝ) : Measurable (gexp σ a) := by unfold gexp; fun_prop

lemma integrable_gexp (σ : ℝ≥0) (a : ℝ) {v : ℝ≥0} : Integrable (gexp σ a) (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := v) (a / σ ^ 2)).mul_const
    (Real.exp (-(a ^ 2 / (2 * σ ^ 2))))).congr (ae_of_all _ fun x => ?_)
  simp only [← Real.exp_add, gexp]
  congr 1
  ring

lemma gaussianReal_eq_withDensity_gexp {σ : ℝ≥0} (hσ : σ ≠ 0) (a : ℝ) :
    gaussianReal a (σ ^ 2) = (gaussianReal 0 (σ ^ 2)).withDensity fun x => ENNReal.ofReal (gexp σ a x) := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  ext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, gexp]
  rw [mul_assoc (_)⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  field_simp
  ring

lemma pi_gaussian_eq_withDensity_gexp {σ : ℝ≥0} (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] (m : ι → ℝ) :
    (Measure.pi fun t => gaussianReal (m t) (σ ^ 2))
      = (noisePi fun _ : ι => σ).withDensity fun y => ENNReal.ofReal (∏ t, gexp σ (m t) (y t)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hi : ∀ i, Integrable (gexp σ (m i)) ((gaussianReal 0 (σ ^ 2)).restrict (s i)) :=
    fun i => (integrable_gexp σ (m i)).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), noisePi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (gexp_pos _ _ _).le),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i => gexp σ (m i)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => (gexp_pos _ _ _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_eq_withDensity_gexp hσ (m i), withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun x => (gexp_pos _ _ _).le)]

/-- The density of a finite mixture of Gaussian products. -/
lemma sum_smul_pi_gaussian {σ : ℝ≥0} (hσ : σ ≠ 0) {ι κ : Type*} [Fintype ι] [Fintype κ] {w : κ → ℝ}
    (hw : ∀ c, 0 ≤ w c) (m : κ → ι → ℝ) :
    ∑ c, ENNReal.ofReal (w c) • (Measure.pi fun t => gaussianReal (m c t) (σ ^ 2))
      = (noisePi fun _ : ι => σ).withDensity fun y =>
        ENNReal.ofReal (∑ c, w c * ∏ t, gexp σ (m c t) (y t)) := by
  ext S hS
  rw [Measure.finsetSum_apply, withDensity_apply _ hS]
  have h : ∀ y : ι → ℝ, ENNReal.ofReal (∑ c, w c * ∏ t, gexp σ (m c t) (y t))
      = ∑ c, ENNReal.ofReal (w c) * ENNReal.ofReal (∏ t, gexp σ (m c t) (y t)) := fun y => by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ =>
      mul_nonneg (hw c) (Finset.prod_nonneg fun t _ => (gexp_pos _ _ _).le)]
    exact Finset.sum_congr rfl fun c _ => ENNReal.ofReal_mul (hw c)
  simp_rw [h]
  rw [lintegral_finsetSum _ fun c _ => by fun_prop]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, pi_gaussian_eq_withDensity_gexp hσ, withDensity_apply _ hS,
    lintegral_const_mul _ (by fun_prop)]

/-! ### Three steps with the separation `2` -/

/-- A sum over the sequences of length three. -/
lemma sum_fin_three {X : Type*} [Fintype X] [DecidableEq X] {A : Type*} [AddCommMonoid A] (F : X → X → X → A) :
    ∑ c : Fin 3 → X, F (c 0) (c 1) (c 2) = ∑ a, ∑ b, ∑ d, F a b d := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  rfl

/-- Three independent draws with the law `w`. The value `x₀` means "no participation". A participation in step `0` cancels step `1`,
and a participation in step `1` cancels step `2`. -/
lemma sum_three_steps {X : Type*} [Fintype X] [DecidableEq X] {w : X → ℝ} (hw : ∑ x, w x = 1) (x₀ : X)
    {A B D : X → ℝ} (hA : A x₀ = 1) (hB : B x₀ = 1) :
    ∑ a, ∑ b, ∑ d, w a * w b * w d *
      (A a * (if a = x₀ then B b else 1) * (if a = x₀ ∧ b ≠ x₀ then 1 else D d))
      = (∑ x, w x * A x - w x₀) * ∑ x, w x * D x
        + w x₀ * ((∑ x, w x * B x - w x₀) + w x₀ * ∑ x, w x * D x) := by
  set GD := ∑ x, w x * D x with hGD
  -- the sum over the last step
  have h1 : ∀ a b, ∑ d, w a * w b * w d *
      (A a * (if a = x₀ then B b else 1) * (if a = x₀ ∧ b ≠ x₀ then 1 else D d))
      = w a * A a * (w b * (if a = x₀ then B b else 1) * (if a = x₀ ∧ b ≠ x₀ then 1 else GD)) := by
    intro a b
    by_cases h : a = x₀ ∧ b ≠ x₀
    · simp only [ite_eq_left h, mul_one]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hw]
      ring
    · simp only [ite_eq_right h]
      rw [hGD, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
  -- the sum over the step in the middle
  have h2 : ∀ a, ∑ b, w b * (if a = x₀ then B b else 1) * (if a = x₀ ∧ b ≠ x₀ then 1 else GD)
      = GD + if a = x₀ then (∑ x, w x * B x - w x₀) + w x₀ * GD - GD else 0 := by
    intro a
    by_cases ha : a = x₀
    · have h3 : ∀ b, w b * B b * (if b ≠ x₀ then 1 else GD)
          = w b * B b + if b = x₀ then w x₀ * GD - w x₀ else 0 := by
        intro b
        by_cases hb : b = x₀
        · simp only [hb, hB, ne_eq, not_true_eq_false, ite_false, ite_true]; ring
        · simp [hb]
      simp only [ha, ite_true, true_and, h3]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ x₀, ite_eq_left (mem_univ _)]
      ring
    · simp only [ha, ite_false, false_and, mul_one]
      rw [← Finset.sum_mul, hw]
      ring
  simp only [h1, ← Finset.mul_sum, h2]
  have h4 : ∀ a, w a * A a * (GD + if a = x₀ then (∑ x, w x * B x - w x₀) + w x₀ * GD - GD else 0)
      = w a * A a * GD
        + if a = x₀ then w x₀ * ((∑ x, w x * B x - w x₀) + w x₀ * GD - GD) else 0 := by
    intro a
    by_cases ha : a = x₀
    · simp only [ha, hA, ite_true]; ring
    · simp [ha]
  simp only [h4]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ x₀, ite_eq_left (mem_univ _), ← Finset.sum_mul]
  ring

/-- The law of three steps with the separation `2`, in closed form. The mean of step `t` is `m c t`. -/
lemma three_steps_law {X : Type*} [Fintype X] [DecidableEq X] {w : X → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∑ x, w x = 1) (x₀ : X) {l : X → ℝ} (hl : l x₀ = 0) {σ : ℝ≥0} (hσ : σ ≠ 0)
    {m : (Fin 3 → X) → Fin 3 → ℝ} (h0 : ∀ c, m c 0 = l (c 0))
    (h1 : ∀ c, m c 1 = if c 0 = x₀ then l (c 1) else 0)
    (h2 : ∀ c, m c 2 = if c 0 = x₀ ∧ c 1 ≠ x₀ then 0 else l (c 2)) :
    ∑ c : Fin 3 → X, ENNReal.ofReal (∏ i, w (c i)) • (Measure.pi fun t => gaussianReal (m c t) (σ ^ 2))
      = (noisePi fun _ : Fin 3 => σ).withDensity fun y => ENNReal.ofReal
        ((∑ x, w x * gexp σ (l x) (y 0) - w x₀) * ∑ x, w x * gexp σ (l x) (y 2)
        + w x₀ * ((∑ x, w x * gexp σ (l x) (y 1) - w x₀) + w x₀ * ∑ x, w x * gexp σ (l x) (y 2))) := by
  rw [sum_smul_pi_gaussian hσ (fun c => Finset.prod_nonneg fun i _ => hw0 _)]
  congr 1
  ext y
  congr 1
  rw [← sum_three_steps hw x₀ (A := fun x => gexp σ (l x) (y 0)) (B := fun x => gexp σ (l x) (y 1))
    (D := fun x => gexp σ (l x) (y 2)) (by rw [hl, gexp_zero]) (by rw [hl, gexp_zero]),
    ← sum_fin_three (fun a b d => w a * w b * w d * (gexp σ (l a) (y 0) *
      (if a = x₀ then gexp σ (l b) (y 1) else 1) * (if a = x₀ ∧ b ≠ x₀ then 1 else gexp σ (l d) (y 2))))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_three, Fin.prod_univ_three, h0, h1, h2]
  congr 2
  · congr 1
    split_ifs <;> simp [gexp_zero]
  · split_ifs <;> simp [gexp_zero]


/-! ### The data set -/

theorem card_pairAttr_none (k M : ℕ) : #(univ.filter fun e => none ∈ pairAttr k M e) = k := by
  have h : (univ.filter fun e => none ∈ pairAttr k M e) = (univ : Finset (Fin k)).map Function.Embedding.inl := by
    ext e
    rcases e with a | b <;> simp [pairAttr]
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- Each user has at most `max k 2` examples. -/
theorem card_pairAttr_le (k M : ℕ) (v : Option (Sym2 (Fin k ⊕ Fin M))) :
    #(univ.filter fun e => v ∈ pairAttr k M e) ≤ max k 2 := by
  rcases v with _ | s
  · rw [card_pairAttr_none]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    induction s with
    | _ a b =>
      refine (card_le_card (t := {a, b}) fun e he => ?_).trans card_le_two
      have h : e = a ∨ e = b := by
        rcases e with e | e <;> simpa [pairAttr] using he
      simpa using h

/-- All examples are neighbours. -/
theorem neighbours_pairAttr (k M : ℕ) (e : Fin k ⊕ Fin M) : neighbours (pairAttr k M) e = univ := by
  refine eq_univ_of_forall fun e' => ?_
  simp only [neighbours, mem_filter, mem_univ, true_and]
  refine ⟨some s(e', e), ?_⟩
  simp [pairAttr]

/-! ### The two laws -/

lemma binLR_eq (k : ℕ) (p : ℝ) (σ : ℝ≥0) (y : ℝ) :
    binLR k p σ y = ∑ j ∈ range (k + 1), k.choose j * p ^ j * (1 - p) ^ (k - j) * gexp σ j y := rfl

/-- The binomial weights have the sum `1`. -/
lemma sum_binomial (k : ℕ) (p : ℝ) : ∑ j ∈ range (k + 1), (k.choose j * p ^ j * (1 - p) ^ (k - j) : ℝ) = 1 := by
  have h := add_pow p (1 - p) k
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm

/-- The counts of the three steps with the separation `2`. -/
lemma separatedCounts_two (c : ℕ → ℕ) :
    separatedCounts 2 c 0 = c 0 ∧ (separatedCounts 2 c 1 = if c 0 = 0 then c 1 else 0) ∧
      (separatedCounts 2 c 2 = if c 0 = 0 ∧ c 1 ≠ 0 then 0 else c 2) := by
  have h0 : separatedCounts 2 c 0 = c 0 := by rw [separatedCounts_eq]; simp
  have h1 : separatedCounts 2 c 1 = if c 0 = 0 then c 1 else 0 := by
    rw [separatedCounts_eq]
    have h : (∃ j < 1, 1 < j + 2 ∧ 0 < separatedCounts 2 c j) ↔ ¬ c 0 = 0 := by
      simp [h0, Nat.pos_iff_ne_zero]
    simp only [h, ite_not]
  refine ⟨h0, h1, ?_⟩
  rw [separatedCounts_eq]
  have h : (∃ j < 2, 2 < j + 2 ∧ 0 < separatedCounts 2 c j) ↔ c 0 = 0 ∧ c 1 ≠ 0 := by
    have h' : (∃ j < 2, 2 < j + 2 ∧ 0 < separatedCounts 2 c j) ↔ 0 < separatedCounts 2 c 1 := by
      constructor
      · rintro ⟨j, hj, hj', h⟩
        obtain rfl : j = 1 := by omega
        exact h
      · exact fun h => ⟨1, by norm_num, by norm_num, h⟩
    rw [h', h1]
    split_ifs with h2 <;> simp [h2, Nat.pos_iff_ne_zero]
  simp only [h]

/-- The batches of the three steps with the separation `2`, if all examples are neighbours. -/
lemma participationBatches_two {E : Type*} [Fintype E] [DecidableEq E] {nbr : E → Finset E}
    (hn : ∀ e, nbr e = univ) (S : ℕ → Finset E) :
    participationBatches nbr 2 S 0 = S 0 ∧ (participationBatches nbr 2 S 1 = if S 0 = ∅ then S 1 else ∅) ∧
      (participationBatches nbr 2 S 2 = if S 0 = ∅ ∧ S 1 ≠ ∅ then ∅ else S 2) := by
  have hB : ∀ B A : Finset E, A \ B.biUnion nbr = if B = ∅ then A else ∅ := by
    intro B A
    split_ifs with h
    · simp [h]
    · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 h
      have h' : B.biUnion nbr = univ :=
        eq_univ_of_forall fun x => mem_biUnion.2 ⟨e, he, by rw [hn]; exact mem_univ x⟩
      rw [h', sdiff_eq_empty_iff_subset]
      exact subset_univ _
  have h0 : participationBatches nbr 2 S 0 = S 0 := by rw [participationBatches_eq]; simp
  have h1 : participationBatches nbr 2 S 1 = if S 0 = ∅ then S 1 else ∅ := by
    rw [participationBatches_eq]
    simp [h0, hB]
  refine ⟨h0, h1, ?_⟩
  rw [participationBatches_eq]
  simp only [Finset.range_add_one, range_zero, biUnion_insert, Nat.lt_irrefl, zero_add, ite_false, ite_true, insert_empty_eq,
    singleton_biUnion, union_empty, Nat.lt_succ_self, hB, h1]
  by_cases h2 : S 0 = ∅ <;> by_cases h3 : S 1 = ∅ <;> simp [h2, h3]

theorem singleUserLaw_eq {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    singleUserLaw 2 k p (1 : Matrix (Fin 3) (Fin 3) ℝ) σ =
      (noisePi fun _ => σ).withDensity fun y => ENNReal.ofReal (claimLR k p σ y) := by
  have hsum : ∀ y, ∑ x : Fin (k + 1), (k.choose x * p ^ (x : ℕ) * (1 - p) ^ (k - (x : ℕ)) : ℝ) * gexp σ ((x : ℕ) : ℝ) y
      = binLR k p σ y := fun y => by
    rw [binLR_eq, Finset.sum_range]
  rw [singleUserLaw, three_steps_law (X := Fin (k + 1)) (w := fun x => k.choose x * p ^ (x : ℕ) * (1 - p) ^ (k - (x : ℕ)))
    (fun x => by have := sub_nonneg.2 hp1; positivity)
    ((Finset.sum_range _).symm.trans (sum_binomial k p)) 0 (l := fun x => ((x : ℕ) : ℝ)) (by simp) hσ]
  · simp only [hsum, claimLR]
    simp
  all_goals
    intro c
    obtain ⟨h0, h1, h2⟩ := separatedCounts_two (extendSeq 0 fun i => (c i : ℕ))
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  · simp [extendSeq, h0]
  · simp only [Fin.val_one, h1]
    simp only [extendSeq]
    by_cases h : c 0 = 0 <;> simp [h]
  · simp only [Fin.val_two, h2]
    simp only [extendSeq]
    by_cases h : c 0 = 0 <;> by_cases h' : c 1 = 0 <;> simp [h, h']

/-- The sum over the subsets of `Fin k ⊕ Fin M` of a function of the number of elements in the left part. -/
lemma sum_subset_weights (k M : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ S : Finset (Fin k ⊕ Fin M), p ^ #S * (1 - p) ^ #Sᶜ * f #S.toLeft
      = ∑ j ∈ range (k + 1), k.choose j * p ^ j * (1 - p) ^ (k - j) * f j := by
  rw [← Finset.sumEquiv.symm.toEquiv.sum_comp, Fintype.sum_prod_type]
  have h : ∀ (A : Finset (Fin k)) (B : Finset (Fin M)),
      p ^ #(A.disjSum B) * (1 - p) ^ #(A.disjSum B)ᶜ * f #(A.disjSum B).toLeft
        = p ^ #A * (1 - p) ^ (k - #A) * f #A * (p ^ #B * (1 - p) ^ (M - #B)) := by
    intro A B
    have hA : #A ≤ k := by simpa using card_le_univ A
    have hB : #B ≤ M := by simpa using card_le_univ B
    have hc : #(A.disjSum B)ᶜ = (k - #A) + (M - #B) := by
      rw [card_compl, card_disjSum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    rw [hc, card_disjSum, toLeft_disjSum, pow_add, pow_add]
    ring
  have h1 : ∑ B : Finset (Fin M), p ^ #B * (1 - p) ^ (M - #B) = 1 := by
    have h := Fintype.sum_pow_mul_eq_add_pow (Fin M) p (1 - p)
    rw [Fintype.card_fin] at h
    rw [h, add_sub_cancel, one_pow]
  have h2 := Finset.sum_powerset_apply_card (fun j => p ^ j * (1 - p) ^ (k - j) * f j) (x := (univ : Finset (Fin k)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  calc _ = ∑ A : Finset (Fin k), ∑ B : Finset (Fin M),
        p ^ #A * (1 - p) ^ (k - #A) * f #A * (p ^ #B * (1 - p) ^ (M - #B)) :=
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => h A B
    _ = ∑ A : Finset (Fin k), p ^ #A * (1 - p) ^ (k - #A) * f #A := by
        simp only [← Finset.mul_sum, h1, mul_one]
    _ = _ := by
        rw [h2]
        exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring

lemma toLeft_empty_eq (α β : Type*) : (∅ : Finset (α ⊕ β)).toLeft = ∅ := by
  ext x
  simp

lemma sum_all_weights (k M : ℕ) (p : ℝ) : ∑ S : Finset (Fin k ⊕ Fin M), p ^ #S * (1 - p) ^ #Sᶜ = 1 := by
  have h := sum_subset_weights k M p fun _ => 1
  simp only [mul_one, sum_binomial] at h
  exact h

theorem algFourLaw_eq {k M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    algFourLaw (neighbours (pairAttr k M)) 2 p (1 : Matrix (Fin 3) (Fin 3) ℝ) σ (fun e => if e.isLeft then 1 else 0) =
      (noisePi fun _ => σ).withDensity fun y => ENNReal.ofReal (trueLR k M p σ y) := by
  have hsum : ∀ y, ∑ S : Finset (Fin k ⊕ Fin M), (p ^ #S * (1 - p) ^ #Sᶜ) * gexp σ (#S.toLeft : ℝ) y
      = binLR k p σ y := fun y => by
    rw [binLR_eq, sum_subset_weights k M p fun j => gexp σ j y]
  have hleft : ∀ B : Finset (Fin k ⊕ Fin M), (∑ e ∈ B, if e.isLeft then (1 : ℝ) else 0) = #B.toLeft := by
    intro B
    rw [← toLeft_disjSum_toRight (u := B), sum_disjSum]
    simp
  rw [algFourLaw, three_steps_law (X := Finset (Fin k ⊕ Fin M)) (w := fun S => p ^ #S * (1 - p) ^ #Sᶜ)
    (fun x => by have := sub_nonneg.2 hp1; positivity) (sum_all_weights k M p) ∅ (l := fun S => (#S.toLeft : ℝ))
    (by simp [toLeft_empty_eq]) hσ]
  · simp only [hsum, trueLR, claimLR]
    congr 1
    ext y
    congr 1
    simp only [card_empty, pow_zero, one_mul, compl_empty, card_univ, Fintype.card_sum, Fintype.card_fin, pow_add]
    ring
  all_goals
    intro S
    obtain ⟨h0, h1, h2⟩ := participationBatches_two (neighbours_pairAttr k M) (extendSeq ∅ S)
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true, hleft]
  · simp [extendSeq, h0]
  · simp only [Fin.val_one, h1]
    simp only [extendSeq]
    by_cases h : S 0 = ∅ <;> simp [h, toLeft_empty_eq]
  · simp only [Fin.val_two, h2]
    simp only [extendSeq]
    by_cases h : S 0 = ∅ <;> by_cases h' : S 1 = ∅ <;> simp [h, h', toLeft_empty_eq]

/-! ### Functions with all moments -/

/-- All absolute moments of `f` are finite. -/
def AllMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ n : ℕ, Integrable (fun x => |f x| ^ n) μ

namespace AllMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

lemma integrable (hf : AllMoments μ f) : Integrable f μ := by
  have h := hf.2 1
  simp only [pow_one] at h
  exact (integrable_norm_iff hf.1.aestronglyMeasurable).1 h

lemma add (hf : AllMoments μ f) (hg : AllMoments μ g) : AllMoments μ fun x => f x + g x := by
  have h1 := hf.1
  have h2 := hg.1
  refine ⟨h1.add h2, fun n => ?_⟩
  refine (((hf.2 n).add (hg.2 n)).const_mul (2 ^ (n - 1))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc |f x + g x| ^ n ≤ (|f x| + |g x|) ^ n := by gcongr; exact abs_add_le _ _
    _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) n

lemma mul (hf : AllMoments μ f) (hg : AllMoments μ g) : AllMoments μ fun x => f x * g x := by
  have h1 := hf.1
  have h2 := hg.1
  refine ⟨h1.mul h2, fun n => ?_⟩
  refine ((hf.2 (n * 2)).add (hg.2 (n * 2))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow]
  simp only [Pi.add_apply, pow_mul]
  nlinarith [sq_nonneg (|f x| ^ n - |g x| ^ n), sq_nonneg (|f x| ^ n), sq_nonneg (|g x| ^ n)]

lemma const [IsFiniteMeasure μ] (c : ℝ) : AllMoments μ fun _ => c :=
  ⟨measurable_const, fun _ => integrable_const _⟩

lemma pow [IsFiniteMeasure μ] (hf : AllMoments μ f) (n : ℕ) : AllMoments μ fun x => f x ^ n := by
  induction n with
  | zero => simpa using const (μ := μ) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma sum [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, AllMoments μ (f i)) :
    AllMoments μ fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (μ := μ) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

end AllMoments

/-! ### The moments of the likelihood ratio of one step -/

lemma gexp_pow (σ : ℝ≥0) (a y : ℝ) (n : ℕ) :
    gexp σ a y ^ n = Real.exp (n * a / σ ^ 2 * y) * Real.exp (-(n * a ^ 2 / (2 * σ ^ 2))) := by
  rw [gexp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma allMoments_gexp (σ : ℝ≥0) (a : ℝ) : AllMoments (gaussianReal 0 (σ ^ 2)) (gexp σ a) := by
  refine ⟨measurable_gexp σ a, fun n => ?_⟩
  simp only [abs_of_pos (gexp_pos _ _ _), gexp_pow]
  exact (integrable_exp_mul_gaussianReal _).mul_const _

/-- The moments of one Gaussian likelihood ratio. -/
lemma integral_gexp_pow {σ : ℝ≥0} (hσ : σ ≠ 0) (a : ℝ) (n : ℕ) :
    ∫ y, gexp σ a y ^ (n + 1) ∂(gaussianReal 0 (σ ^ 2)) = (Real.exp (a ^ 2 / (2 * σ ^ 2)) ^ n) ^ (n + 1) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := σ ^ 2)) (((n + 1 : ℕ) : ℝ) * a / σ ^ 2)
  simp only [mgf] at h
  simp only [gexp_pow]
  rw [integral_mul_const, h, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

section OneStep

variable {k : ℕ} {p : ℝ} {σ : ℝ≥0}

lemma allMoments_binLR (k : ℕ) (p : ℝ) (σ : ℝ≥0) : AllMoments (gaussianReal 0 (σ ^ 2)) (binLR k p σ) := by
  have h := AllMoments.sum (range (k + 1)) fun j : ℕ =>
    (AllMoments.const (μ := gaussianReal 0 (σ ^ 2)) (k.choose j * p ^ j * (1 - p) ^ (k - j))).mul (allMoments_gexp σ j)
  exact h

lemma integral_binLR (hσ : σ ≠ 0) : ∫ y, binLR k p σ y ∂(gaussianReal 0 (σ ^ 2)) = 1 := by
  simp only [binLR_eq]
  rw [integral_finsetSum _ fun (j : ℕ) _ => (allMoments_gexp σ j).integrable.const_mul _]
  have h : ∀ a, ∫ y, gexp σ a y ∂(gaussianReal 0 (σ ^ 2)) = 1 := fun a => by
    simpa using integral_gexp_pow hσ a 0
  simp only [integral_const_mul, h, mul_one, sum_binomial]

/-- The likelihood ratio is at least the sum of its first and its last term. -/
lemma le_binLR (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : ℝ) :
    (1 - p) ^ k + p ^ k * gexp σ k y ≤ binLR k p σ y := by
  have hq := sub_nonneg.2 hp1
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, k}) (t := range (k + 1))
    (f := fun j : ℕ => k.choose j * p ^ j * (1 - p) ^ (k - j) * gexp σ j y)
    (by intro j hj; simp only [mem_insert, mem_singleton] at hj; rw [mem_range]; omega)
    (fun j _ _ => by have := (gexp_pos σ j y).le; positivity)
  rw [Finset.sum_pair (by omega)] at h
  rw [binLR_eq]
  refine le_trans (le_of_eq ?_) h
  simp [gexp]

/-- Each function above `p ^ k * gexp σ k` has large moments. -/
lemma le_integral_pow (hσ : σ ≠ 0) (hp0 : 0 ≤ p) {f : ℝ → ℝ} (hf : AllMoments (gaussianReal 0 (σ ^ 2)) f)
    (h : ∀ y, p ^ k * gexp σ k y ≤ f y) (n : ℕ) :
    (p ^ k * Real.exp ((k : ℝ) ^ 2 / (2 * σ ^ 2)) ^ n) ^ (n + 1) ≤ ∫ y, f y ^ (n + 1) ∂(gaussianReal 0 (σ ^ 2)) := by
  rw [mul_pow, ← integral_gexp_pow hσ, ← integral_const_mul]
  refine integral_mono (((allMoments_gexp σ k).pow (n + 1)).integrable.const_mul _) (hf.pow (n + 1)).integrable fun y => ?_
  have h0 := (gexp_pos σ k y).le
  calc (p ^ k) ^ (n + 1) * gexp σ k y ^ (n + 1) = (p ^ k * gexp σ k y) ^ (n + 1) := (mul_pow _ _ _).symm
    _ ≤ f y ^ (n + 1) := by gcongr; exact h y

end OneStep

/-! ### Moments from tails -/

/-- If the tails of `L` above the level `1` are smaller under `h₂ N` than under `h₁ N`, the moments of `L` under `h₂ N` are at most
the moments under `h₁ N` plus a constant. -/
lemma moment_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {L h₁ h₂ : Ω → ℝ}
    (hL : AllMoments N L) (hL0 : ∀ x, 0 ≤ L x) (hh₁ : AllMoments N h₁) (hh₂ : AllMoments N h₂) (h₁0 : ∀ x, 0 ≤ h₁ x)
    (h₂0 : ∀ x, 0 ≤ h₂ x) (h₁1 : ∫ x, h₁ x ∂N = 1) (h₂1 : ∫ x, h₂ x ∂N = 1)
    (h : ∀ t > 1, ∫ x in {x | t < L x}, h₂ x ∂N ≤ ∫ x in {x | t < L x}, h₁ x ∂N) (j : ℕ) :
    ∫ x, L x ^ (j + 1) * h₂ x ∂N ≤ ∫ x, L x ^ (j + 1) * h₁ x ∂N + 2 ^ (j + 1) := by
  have hLm := hL.1
  -- the laws with the densities `h₁` and `h₂`
  have hprob : ∀ f : Ω → ℝ, AllMoments N f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂N = 1 →
      IsProbabilityMeasure (N.withDensity fun x => ENNReal.ofReal (f x)) := by
    intro f hf hf0 hf1
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]
  have hreal : ∀ f : Ω → ℝ, AllMoments N f → (∀ x, 0 ≤ f x) → ∀ S, MeasurableSet S →
      (N.withDensity fun x => ENNReal.ofReal (f x)).real S = ∫ x in S, f x ∂N := by
    intro f hf hf0 S hS
    rw [measureReal_def, withDensity_apply _ hS, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0)
      hf.1.aestronglyMeasurable]
  have hmean : ∀ f : Ω → ℝ, AllMoments N f → (∀ x, 0 ≤ f x) → ∀ F : Ω → ℝ,
      ∫ x, F x ∂(N.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, F x * f x ∂N := by
    intro f hf hf0 F
    have hfm := hf.1
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]
  have hint : ∀ f : Ω → ℝ, AllMoments N f → (∀ x, 0 ≤ f x) → ∀ F : Ω → ℝ, Integrable (fun x => F x * f x) N →
      Integrable F (N.withDensity fun x => ENNReal.ofReal (f x)) := by
    intro f hf hf0 F hF
    have hfm := hf.1
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hF.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]
  have hp₁ := hprob h₁ hh₁ h₁0 h₁1
  have hp₂ := hprob h₂ hh₂ h₂0 h₂1
  -- the truncated power of `L`
  set F : Ω → ℝ := fun x => max (L x) 2 ^ (j + 1) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have hFle : ∀ x, F x ≤ L x ^ (j + 1) + 2 ^ (j + 1) := by
    intro x
    have := hL0 x
    rcases max_cases (L x) 2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [hF, h]
    · linarith [pow_pos (two_pos (α := ℝ)) (j + 1)]
    · linarith [pow_nonneg this (j + 1)]
  have hLF : ∀ x, L x ^ (j + 1) ≤ F x := fun x => pow_le_pow_left₀ (hL0 x) (le_max_left _ _) _
  have hFi : ∀ f : Ω → ℝ, AllMoments N f → (∀ x, 0 ≤ f x) → Integrable (fun x => F x * f x) N := by
    intro f hf hf0
    have hfm := hf.1
    refine (((hL.pow (j + 1)).add (AllMoments.const (2 ^ (j + 1)))).mul hf).integrable.mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hF0 x) (hf0 x))]
    exact mul_le_mul_of_nonneg_right (hFle x) (hf0 x)
  -- the comparison of the tails
  have htail : ∀ t > 0, (N.withDensity fun x => ENNReal.ofReal (h₂ x)).real {x | t < F x}
      ≤ (N.withDensity fun x => ENNReal.ofReal (h₁ x)).real {x | t < F x} := by
    intro t ht
    by_cases h2 : t < 2 ^ (j + 1)
    · have hS : {x | t < F x} = Set.univ := Set.eq_univ_of_forall fun x =>
        h2.trans_le (pow_le_pow_left₀ zero_le_two (le_max_right _ _) _)
      rw [hS, probReal_univ, probReal_univ]
    · -- `t = s ^ (j + 1)` with `s ≥ 2`
      obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ (j + 1) = t :=
        ⟨t ^ (((j + 1 : ℕ) : ℝ)⁻¹), Real.rpow_nonneg ht.le _, Real.rpow_inv_natCast_pow ht.le (Nat.succ_ne_zero j)⟩
      have hs2 : 2 ≤ s := le_of_not_gt fun hlt => h2 (pow_lt_pow_left₀ hlt hs0 (Nat.succ_ne_zero j))
      have hS : {x | s ^ (j + 1) < F x} = {x | s < L x} := by
        ext x
        simp only [hF, Set.mem_ofPred_eq]
        rw [pow_lt_pow_iff_left₀ hs0 (by positivity) (Nat.succ_ne_zero j), lt_max_iff]
        exact ⟨fun h => h.resolve_right (not_lt.2 hs2), Or.inl⟩
      have hSm : MeasurableSet {x | s < L x} := measurableSet_lt measurable_const hLm
      rw [hS, hreal h₁ hh₁ h₁0 _ hSm, hreal h₂ hh₂ h₂0 _ hSm]
      exact h s (by linarith)
  have hmain := integral_le_of_tail_le hF0 hF0 (hint h₁ hh₁ h₁0 F (hFi h₁ hh₁ h₁0))
    (hint h₂ hh₂ h₂0 F (hFi h₂ hh₂ h₂0)) htail
  rw [hmean h₁ hh₁ h₁0, hmean h₂ hh₂ h₂0] at hmain
  calc ∫ x, L x ^ (j + 1) * h₂ x ∂N ≤ ∫ x, F x * h₂ x ∂N :=
        integral_mono ((hL.pow (j + 1)).mul hh₂).integrable (hFi h₂ hh₂ h₂0) fun x =>
          mul_le_mul_of_nonneg_right (hLF x) (h₂0 x)
    _ ≤ ∫ x, F x * h₁ x ∂N := hmain
    _ ≤ ∫ x, (L x ^ (j + 1) * h₁ x + 2 ^ (j + 1) * h₁ x) ∂N :=
        integral_mono (hFi h₁ hh₁ h₁0) (((hL.pow (j + 1)).mul hh₁).integrable.add (hh₁.integrable.const_mul _)) fun x => by
          have := mul_le_mul_of_nonneg_right (hFle x) (h₁0 x)
          simp only
          linarith
    _ = _ := by
        rw [integral_add ((hL.pow (j + 1)).mul hh₁).integrable (hh₁.integrable.const_mul _), integral_const_mul, h₁1, mul_one]

/-! ### The comparison for one large moment -/

/-- The three-step integral of a product. -/
lemma integral_three (σ : ℝ≥0) (a b d : ℝ → ℝ) :
    ∫ y : Fin 3 → ℝ, a (y 0) * b (y 1) * d (y 2) ∂(noisePi fun _ => σ)
      = (∫ x, a x ∂(gaussianReal 0 (σ ^ 2))) * (∫ x, b x ∂(gaussianReal 0 (σ ^ 2)))
        * ∫ x, d x ∂(gaussianReal 0 (σ ^ 2)) := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin 3) (![a, b, d] : Fin 3 → ℝ → ℝ)
    (μ := fun _ => gaussianReal 0 (σ ^ 2))
  simpa [Fin.prod_univ_three, noisePi] using h

lemma AllMoments.comp_eval {σ : ℝ≥0} {f : ℝ → ℝ} (hf : AllMoments (gaussianReal 0 (σ ^ 2)) f) (i : Fin 3) :
    AllMoments (noisePi fun _ : Fin 3 => σ) fun y => f (y i) := by
  have hm := measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 (σ ^ 2)) i
  exact ⟨hf.1.comp (measurable_pi_apply i), fun n => hm.integrable_comp_of_integrable (hf.2 n)⟩

/-- A split of the power of a sum with a base near `1` for the first part. -/
lemma add_pow_le_split {U V β : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hβ : 1 < β) (n : ℕ) :
    (U + V) ^ n ≤ β ^ n * U ^ n + (β / (β - 1)) ^ n * V ^ n := by
  have h1 : 0 < β - 1 := by linarith
  have h2 : 0 ≤ β / (β - 1) := by positivity
  rw [← mul_pow, ← mul_pow]
  by_cases h : V ≤ (β - 1) * U
  · have h3 : U + V ≤ β * U := by linarith
    have h4 := pow_le_pow_left₀ (add_nonneg hU hV) h3 n
    have h5 : 0 ≤ (β / (β - 1) * V) ^ n := by positivity
    linarith
  · have h3 : U + V ≤ β / (β - 1) * V := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1]
      nlinarith
    have h4 := pow_le_pow_left₀ (add_nonneg hU hV) h3 n
    have h5 : 0 ≤ (β * U) ^ n := by positivity
    linarith

/-- The choice of the order of the moment. -/
lemma exists_order {κ β γ c : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ1 : 1 < β) (hγ0 : 0 < γ) (hc0 : 0 < c) :
    ∃ n : ℕ, ∀ A m₁ m₂ : ℝ, (c * (β * β) ^ n) ^ (n + 1) ≤ A → (c * (β * β) ^ (n + 1)) ^ (n + 1 + 1) ≤ m₂ →
      (∀ K, 0 ≤ K → K * m₁ ≤ m₂ + K ^ (n + 1 + 1)) →
      β ^ (n + 1) * (A * m₁) + γ ^ (n + 1) * m₂ + 2 ^ (n + 1) < κ * (A * m₂) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 / κ * (γ + 2) / c) hβ1
  rw [div_lt_iff₀ hc0] at hn
  refine ⟨n, fun A m₁ m₂ hA hm₂ hK => ?_⟩
  have h8 : 8 ≤ 8 / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hβn : 1 ≤ β ^ n := one_le_pow₀ hβ1.le
  have hβn1 : 1 ≤ β ^ (n + 1) := one_le_pow₀ hβ1.le
  have hβle : β ^ n ≤ β ^ (n + 1) := pow_le_pow_right₀ hβ1.le (Nat.le_succ n)
  -- the first bound: `β ^ (n + 1) * m₁` is small against `m₂`
  set K := 8 / κ * β ^ (n + 1) with hKdef
  have h8n : 8 / κ ≤ β ^ n * c := by
    have : 0 < 8 / κ * (γ + 1) := by positivity
    linarith
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) hβn1
  have hKle : K ≤ c * (β * β) ^ (n + 1) := by
    calc K ≤ (β ^ n * c) * β ^ (n + 1) := mul_le_mul_of_nonneg_right h8n (by linarith)
      _ ≤ (β ^ (n + 1) * c) * β ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβle hc0.le) (by linarith)
      _ = _ := by rw [mul_pow]; ring
  have hKm : K ^ (n + 1 + 1) ≤ m₂ := (pow_le_pow_left₀ (by linarith) hKle _).trans hm₂
  have hm₂1 : 1 ≤ m₂ := (one_le_pow₀ hK1).trans hKm
  have hbd₁ : β ^ (n + 1) * m₁ ≤ κ / 4 * m₂ := by
    have h1 := hK K (by linarith)
    have h2 : β ^ (n + 1) * m₁ = κ / 8 * (K * m₁) := by rw [hKdef]; field_simp
    have h3 : κ / 8 * (K * m₁) ≤ κ / 8 * (2 * m₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the second bound: the constants are small against `A`
  have hbd₂ : γ ^ (n + 1) + 2 ^ (n + 1) ≤ κ / 8 * A := by
    have h1 : γ ^ (n + 1) + 2 ^ (n + 1) ≤ (γ + 2) ^ (n + 1) :=
      pow_add_pow_le hγ0.le zero_le_two (Nat.succ_ne_zero n)
    have h2 : 8 / κ * (γ + 2) ^ (n + 1) ≤ A := by
      calc 8 / κ * (γ + 2) ^ (n + 1) ≤ (8 / κ) ^ (n + 1) * (γ + 2) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (Nat.succ_ne_zero n)) (by positivity)
        _ = (8 / κ * (γ + 2)) ^ (n + 1) := (mul_pow _ _ _).symm
        _ ≤ (c * (β * β) ^ n) ^ (n + 1) := by
            refine pow_le_pow_left₀ (by positivity) (hn.le.trans ?_) _
            rw [mul_comm, mul_pow]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hβn) hc0.le
        _ ≤ A := hA
    have h3 : (γ + 2) ^ (n + 1) = κ / 8 * (8 / κ * (γ + 2) ^ (n + 1)) := by field_simp
    calc _ ≤ _ := h1
      _ = _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hA0 : 0 < A := by
    have h1 : 0 < γ ^ (n + 1) + 2 ^ (n + 1) := by positivity
    exact pos_of_mul_pos_right (h1.trans_le hbd₂) (by positivity)
  have hm₂0 : 0 < m₂ := by linarith
  have h1 : β ^ (n + 1) * (A * m₁) ≤ κ / 4 * (A * m₂) := by
    calc _ = A * (β ^ (n + 1) * m₁) := by ring
      _ ≤ A * (κ / 4 * m₂) := mul_le_mul_of_nonneg_left hbd₁ hA0.le
      _ = _ := by ring
  have h2 : γ ^ (n + 1) * m₂ + 2 ^ (n + 1) ≤ κ / 8 * (A * m₂) := by
    have h4 : (2 : ℝ) ^ (n + 1) * 1 ≤ 2 ^ (n + 1) * m₂ := mul_le_mul_of_nonneg_left hm₂1 (by positivity)
    have h5 := mul_le_mul_of_nonneg_right hbd₂ hm₂0.le
    linarith
  have h3 : 0 < κ * (A * m₂) := by positivity
  linarith

/-- **The curve of Algorithm 4 is not below the claimed curve.** Let `M ≥ 1` satisfy `(1 - p)^k (1 + (1 - p)^M) < 1`. This is true
for all large `M`. Then the curve of Algorithm 4 (remove direction) is strictly larger than the single-user curve at some `ε > 0`.
-/
theorem exists_claim_lt_true {k M : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hM0 : 1 ≤ M) (hM : (1 - p) ^ k * (1 + (1 - p) ^ M) < 1) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ ε > 0, ∫ y, max (claimLR k p σ y - Real.exp ε) 0 ∂(noisePi fun _ : Fin 3 => σ)
      < ∫ y, max (trueLR k M p σ y - Real.exp ε) 0 ∂(noisePi fun _ : Fin 3 => σ) := by
  by_contra hcon
  push Not at hcon
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set G := gaussianReal 0 (σ ^ 2) with hG
  set N := noisePi fun _ : Fin 3 => σ with hN
  have hNp : IsProbabilityMeasure N := by rw [hN, noisePi]; infer_instance
  set g := binLR k p σ with hg
  set q := (1 - p) ^ k with hq
  set s := (1 - p) ^ M with hs
  set c := p ^ k with hc
  set κ := 1 - q * (1 + s) with hκ
  have hp1' : 0 < 1 - p := by linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hp1'.le (by linarith)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := pow_lt_one₀ hp1'.le (by linarith) (by omega)
  have hc0 : 0 < c := by positivity
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ ≤ 1 := by have : 0 < q * (1 + s) := by positivity
                         linarith
  -- the functions of one variable
  have hgm : AllMoments G g := allMoments_binLR k p σ
  have hgle : ∀ y, q + c * gexp σ k y ≤ g y := le_binLR hk hp0.le hp1.le
  have hgq : ∀ y, q ≤ g y := fun y => by
    have := mul_pos hc0 (gexp_pos σ k y)
    linarith [hgle y]
  have hg0 : ∀ y, 0 ≤ g y := fun y => hq0.le.trans (hgq y)
  have hg1 : ∫ y, g y ∂G = 1 := integral_binLR hσ
  set u : ℝ → ℝ := fun y => g y + (q ^ 2 - q) with hu
  have hum : AllMoments G u := hgm.add (AllMoments.const _)
  have hule : ∀ y, c * gexp σ k y ≤ u y := fun y => by
    have := sq_nonneg q
    simp only [hu]
    linarith [hgle y]
  have hu0 : ∀ y, 0 ≤ u y := fun y => (mul_pos hc0 (gexp_pos σ k y)).le.trans (hule y)
  -- the functions of three variables
  set L : (Fin 3 → ℝ) → ℝ := claimLR k p σ with hL
  have hLeq : ∀ y, L y = u (y 0) * g (y 2) + q * (g (y 1) + -q) := fun y => by
    simp only [hL, claimLR, hu, ← hg, ← hq]
    ring
  have hLm : AllMoments N L := by
    have h := ((hum.comp_eval 0).mul (hgm.comp_eval 2)).add
      ((AllMoments.const q).mul ((hgm.comp_eval 1).add (AllMoments.const (-q))))
    exact (funext hLeq : L = _) ▸ h
  have hV0 : ∀ y, 0 ≤ q * (g y + -q) := fun y => mul_nonneg hq0.le (by linarith [hgq y])
  have hVg : ∀ y, q * (g y + -q) ≤ g y := fun y => by nlinarith [hgq y, hg0 y]
  have hU0 : ∀ y : Fin 3 → ℝ, 0 ≤ u (y 0) * g (y 2) := fun y => mul_nonneg (hu0 _) (hg0 _)
  have hL0 : ∀ y, 0 ≤ L y := fun y => by
    rw [hLeq]
    exact add_nonneg (hU0 y) (hV0 _)
  set h₁ : (Fin 3 → ℝ) → ℝ := fun y => g (y 1) with hh₁
  set h₂ : (Fin 3 → ℝ) → ℝ := fun y => κ * g (y 2) + (1 - κ) with hh₂
  have hm₁ : AllMoments N h₁ := hgm.comp_eval 1
  have hm₂ : AllMoments N h₂ := ((AllMoments.const κ).mul (hgm.comp_eval 2)).add (AllMoments.const _)
  have hTeq : ∀ y, trueLR k M p σ y = L y + q * (1 - s) * (h₂ y + -1 * h₁ y) := fun y => by
    simp only [trueLR, hh₁, hh₂, hκ, ← hg, ← hq, ← hs, ← hL]
    ring
  have hTm : AllMoments N (trueLR k M p σ) := by
    have h := hLm.add ((AllMoments.const (q * (1 - s))).mul (hm₂.add ((AllMoments.const (-1)).mul hm₁)))
    exact (funext hTeq : trueLR k M p σ = _) ▸ h
  have hev : ∀ i : Fin 3, ∫ y, g (y i) ∂N = 1 := by
    intro i
    have hm := measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 (σ ^ 2)) i
    rw [← hg1, hG, ← hm.map_eq, integral_map hm.aemeasurable hgm.1.aestronglyMeasurable]
    rfl
  -- the tails of `L`
  have htail : ∀ t > 1, ∫ x in {x | t < L x}, h₂ x ∂N ≤ ∫ x in {x | t < L x}, h₁ x ∂N := by
    intro t ht
    have h := hcon (Real.log t) (Real.log_pos ht)
    rw [Real.exp_log (by linarith)] at h
    have hS : MeasurableSet {x | t < L x} := measurableSet_lt measurable_const hLm.1
    have hiL : Integrable (fun y => max (L y - t) 0) N := (hLm.integrable.sub (integrable_const t)).pos_part
    have hiT : Integrable (fun y => max (trueLR k M p σ y - t) 0) N :=
      (hTm.integrable.sub (integrable_const t)).pos_part
    have hiD : Integrable (fun y => h₂ y - h₁ y) N := hm₂.integrable.sub hm₁.integrable
    have h3 : ∫ y, (max (L y - t) 0 + q * (1 - s) * {x | t < L x}.indicator (fun y => h₂ y - h₁ y) y) ∂N
        ≤ ∫ y, max (trueLR k M p σ y - t) 0 ∂N := by
      refine integral_mono (hiL.add ((hiD.indicator hS).const_mul _)) hiT fun y => ?_
      by_cases hy : t < L y
      · simp only [Set.indicator_of_mem (show y ∈ {x | t < L x} from hy)]
        rw [max_eq_left (by linarith), hTeq]
        exact le_max_of_le_left (by linarith)
      · simp only [Set.indicator_of_notMem (show y ∉ {x | t < L x} from hy)]
        rw [max_eq_right (by linarith [not_lt.1 hy]), mul_zero, add_zero]
        exact le_max_right _ _
    rw [integral_add hiL ((hiD.indicator hS).const_mul _), integral_const_mul, integral_indicator hS,
      integral_sub hm₂.integrable.integrableOn hm₁.integrable.integrableOn] at h3
    have h4 : 0 < q * (1 - s) := mul_pos hq0 (by linarith)
    by_contra h5
    have := mul_pos h4 (sub_pos.2 (not_le.1 h5))
    linarith
  have hmom := moment_le_of_tail hLm hL0 hm₁ hm₂ (fun y => hg0 _)
    (fun y => add_nonneg (mul_nonneg hκ0.le (hg0 _)) (by linarith)) (hev 1)
    (by rw [hh₂, integral_add ((hgm.comp_eval 2).integrable.const_mul _) (integrable_const _), integral_const_mul, hev 2]
        simp) htail
  -- the constants
  set β := Real.exp ((k : ℝ) ^ 2 / (2 * σ ^ 2) / 2) with hβ
  have hβ1 : 1 < β := Real.one_lt_exp_iff.2 (by positivity)
  have hρ : Real.exp ((k : ℝ) ^ 2 / (2 * σ ^ 2)) = β * β := by rw [hβ, ← Real.exp_add]; congr 1; ring
  set γ := β / (β - 1) with hγ
  have hγ0 : 0 < γ := div_pos (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_order hκ0 hκ1 hβ1 hγ0 hc0
  -- the moments
  set A := ∫ y, u y ^ (n + 1) ∂G with hA
  set m₁ := ∫ y, g y ^ (n + 1) ∂G with hm₁'
  set m₂ := ∫ y, g y ^ (n + 1 + 1) ∂G with hm₂'
  have hAlow : (c * (β * β) ^ n) ^ (n + 1) ≤ A := by
    rw [← hρ]
    exact le_integral_pow hσ hp0.le hum hule n
  have hm₂low : (c * (β * β) ^ (n + 1)) ^ (n + 1 + 1) ≤ m₂ := by
    rw [← hρ]
    exact le_integral_pow hσ hp0.le hgm (fun y => by linarith [hgle y]) (n + 1)
  have hKm : ∀ K, 0 ≤ K → K * m₁ ≤ m₂ + K ^ (n + 1 + 1) := by
    intro K hK0
    have h1 : ∫ y, (g y ^ (n + 1 + 1) + K ^ (n + 1 + 1)) ∂G = m₂ + K ^ (n + 1 + 1) := by
      rw [integral_add (hgm.pow _).integrable (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [← h1, hm₁', ← integral_const_mul]
    refine integral_mono ((hgm.pow _).integrable.const_mul _) ((hgm.pow _).integrable.add (integrable_const _))
      fun y => ?_
    have hgy := hg0 y
    rcases le_total K (g y) with hy | hy
    · have h2 : K * g y ^ (n + 1) ≤ g y * g y ^ (n + 1) := mul_le_mul_of_nonneg_right hy (pow_nonneg hgy _)
      have h3 : 0 ≤ K ^ (n + 1 + 1) := pow_nonneg hK0 _
      rw [← pow_succ'] at h2
      exact h2.trans (le_add_of_nonneg_right h3)
    · have h2 : K * g y ^ (n + 1) ≤ K * K ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgy hy _) hK0
      have h3 : 0 ≤ g y ^ (n + 1 + 1) := pow_nonneg hgy _
      rw [← pow_succ'] at h2
      exact h2.trans (le_add_of_nonneg_left h3)
  have hfin := hn A m₁ m₂ hAlow hm₂low hKm
  -- the lower bound for the moment under `h₂`
  have hlow : κ * (A * m₂) ≤ ∫ y, L y ^ (n + 1) * h₂ y ∂N := by
    have h := integral_three σ (fun x => u x ^ (n + 1)) (fun _ => 1) (fun x => g x ^ (n + 1 + 1))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    rw [← hN, ← hG, ← hA, ← hm₂'] at h
    rw [← h, ← integral_const_mul]
    refine integral_mono ((((hum.pow _).comp_eval 0).mul ((hgm.pow _).comp_eval 2)).integrable.const_mul _)
      ((hLm.pow _).mul hm₂).integrable fun y => ?_
    have h1 : (u (y 0) * g (y 2)) ^ (n + 1) ≤ L y ^ (n + 1) := by
      refine pow_le_pow_left₀ (hU0 y) ?_ _
      rw [hLeq]
      linarith [hV0 (y 1)]
    have h2 : κ * g (y 2) ≤ h₂ y := by simp only [hh₂]; linarith
    calc κ * (u (y 0) ^ (n + 1) * g (y 2) ^ (n + 1 + 1))
        = (u (y 0) * g (y 2)) ^ (n + 1) * (κ * g (y 2)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg hκ0.le (hg0 _)) (pow_nonneg (hL0 y) _)
  -- the upper bound for the moment under `h₁`
  have hup : ∫ y, L y ^ (n + 1) * h₁ y ∂N ≤ β ^ (n + 1) * (A * m₁) + γ ^ (n + 1) * m₂ := by
    have h := integral_three σ (fun x => u x ^ (n + 1)) g (fun x => g x ^ (n + 1))
    rw [← hN, ← hG, ← hA, ← hm₁', hg1, mul_one] at h
    have h' := integral_three σ (fun _ => 1) (fun x => g x ^ (n + 1 + 1)) (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h'
    rw [← hN, ← hG, ← hm₂'] at h'
    have hi : Integrable (fun y : Fin 3 → ℝ => u (y 0) ^ (n + 1) * g (y 1) * g (y 2) ^ (n + 1)) N :=
      ((((hum.pow _).comp_eval 0).mul (hgm.comp_eval 1)).mul ((hgm.pow _).comp_eval 2)).integrable
    have hi' : Integrable (fun y : Fin 3 → ℝ => g (y 1) ^ (n + 1 + 1)) N := ((hgm.pow _).comp_eval 1).integrable
    rw [← h, ← h', ← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hi'.const_mul _)]
    refine integral_mono ((hLm.pow _).mul hm₁).integrable ((hi.const_mul _).add (hi'.const_mul _)) fun y => ?_
    have h1 := add_pow_le_split (hU0 y) (hV0 (y 1)) hβ1 (n + 1)
    rw [← hLeq, ← hγ] at h1
    have h2 : (q * (g (y 1) + -q)) ^ (n + 1) ≤ g (y 1) ^ (n + 1) := pow_le_pow_left₀ (hV0 _) (hVg _) _
    have h3 : 0 ≤ γ ^ (n + 1) := by positivity
    calc L y ^ (n + 1) * g (y 1)
        ≤ (β ^ (n + 1) * (u (y 0) * g (y 2)) ^ (n + 1) + γ ^ (n + 1) * g (y 1) ^ (n + 1)) * g (y 1) := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (hg0 _)
          have := mul_le_mul_of_nonneg_left h2 h3
          linarith
      _ = _ := by rw [mul_pow]; ring
  linarith [hmom n]

/-! ### The conjecture is false -/

lemma le_binLR_zero {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : ℝ≥0) (y : ℝ) : (1 - p) ^ k ≤ binLR k p σ y := by
  have hq := sub_nonneg.2 hp1
  have h := Finset.single_le_sum (s := range (k + 1))
    (f := fun j : ℕ => k.choose j * p ^ j * (1 - p) ^ (k - j) * gexp σ j y)
    (fun j _ => by have := (gexp_pos σ j y).le; positivity) (mem_range.2 (Nat.succ_pos k))
  rw [binLR_eq]
  refine le_trans (le_of_eq ?_) h
  simp [gexp]

/-- The common form of the two likelihood ratios is positive. -/
lemma three_steps_pos {a b d w : ℝ} (hw : 0 < w) (ha : w ≤ a) (hb : w ≤ b) (hd : w ≤ d) :
    0 < (a - w) * d + w * ((b - w) + w * d) := by
  have h1 : 0 ≤ (a - w) * d := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < w * ((b - w) + w * d) := mul_pos hw (by nlinarith [mul_pos hw (hw.trans_le hd)])
  linarith

lemma claimLR_pos {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (σ : ℝ≥0) (y : Fin 3 → ℝ) : 0 < claimLR k p σ y := by
  have h := le_binLR_zero (k := k) hp0 hp1.le σ
  exact three_steps_pos (pow_pos (by linarith) k) (h _) (h _) (h _)

lemma trueLR_pos {k M : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (σ : ℝ≥0) (y : Fin 3 → ℝ) :
    0 < trueLR k M p σ y := by
  have hq : 0 < 1 - p := by linarith
  have hw : (1 - p) ^ k * (1 - p) ^ M ≤ (1 - p) ^ k :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq.le (by linarith))
  have h := fun y => hw.trans (le_binLR_zero (k := k) hp0 hp1.le σ y)
  refine lt_of_lt_of_eq (three_steps_pos (by positivity) (h (y 0)) (h (y 1)) (h (y 2))) ?_
  simp only [trueLR, claimLR]
  ring

/-- Finite mixtures of Gaussian products are laws of a random shift with noise. -/
lemma sum_smul_eq_shiftMix {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw : ∑ c, w c = 1)
    (m : κ → Fin 3 → ℝ) (σ : ℝ≥0) :
    ∃ π : Measure (Fin 3 → ℝ), IsProbabilityMeasure π ∧
      ∑ c, ENNReal.ofReal (w c) • (Measure.pi fun t => gaussianReal (m c t) (σ ^ 2)) = shiftMix π fun _ => σ := by
  refine ⟨∑ c, ENNReal.ofReal (w c) • Measure.dirac (m c), ⟨?_⟩, ?_⟩
  · simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => hw0 c, hw, ENNReal.ofReal_one]
  · ext S hS
    have hm : Measurable fun v : Fin 3 → ℝ => (Measure.pi fun i => gaussianReal (v i) (σ ^ 2)) S :=
      (Measure.measurable_coe hS).comp (measurable_pi_gaussian _)
    rw [shiftMix_apply _ _ hS, lintegral_finsetSum_measure, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hm, Measure.smul_apply]

/-- **Conjecture 6.2 is false.** For each `0 < p < 1`, each `σ > 0` and each `1 ≤ k ≤ K` with `K ≥ 2`, the single-user bound for
`k` examples fails. The example has three steps, the separation two and the identity strategy. -/
theorem conjecture_false {K k : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) (hK : 2 ≤ K) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) : ¬ SingleUserBoundValid 3 2 K k p σ 1 := by
  intro hconj
  have hq : 0 < 1 - p := by linarith
  -- the number of other examples
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ (1 - p) ^ k * (1 + (1 - p) ^ M) < 1 := by
    have h1 : (1 - p) ^ k < 1 := pow_lt_one₀ hq.le (by linarith) (by omega)
    have h2 : 0 < 1 - (1 - p) ^ k := by linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one h2 (by linarith : 1 - p < 1)
    have h3 : (1 - p) ^ (M + 1) ≤ (1 - p) ^ M := pow_le_pow_of_le_one hq.le (by linarith) (Nat.le_succ M)
    have h4 : 0 < (1 - p) ^ k := by positivity
    have h5 : 0 < (1 - p) ^ (M + 1) := by positivity
    refine ⟨M + 1, by omega, ?_⟩
    nlinarith
  obtain ⟨ε, hε, hlt⟩ := exists_claim_lt_true hk hp0 hp1 hM0 hM hσ
  set N := noisePi fun _ : Fin 3 => σ with hN
  have hNp : IsProbabilityMeasure N := by rw [hN, noisePi]; infer_instance
  -- both likelihood ratios have all moments
  have hb : ∀ i, AllMoments N fun y => binLR k p σ (y i) := fun i => (allMoments_binLR k p σ).comp_eval i
  have hCm : AllMoments N (claimLR k p σ) := by
    have h := (((hb 0).add (AllMoments.const (-(1 - p) ^ k))).mul (hb 2)).add
      ((AllMoments.const ((1 - p) ^ k)).mul (((hb 1).add (AllMoments.const (-(1 - p) ^ k))).add
        ((AllMoments.const ((1 - p) ^ k)).mul (hb 2))))
    refine (funext fun y => ?_ : claimLR k p σ = _) ▸ h
    simp only [claimLR]
    ring
  have hTm : AllMoments N (trueLR k M p σ) := by
    have h := hCm.add ((AllMoments.const ((1 - p) ^ k * (1 - (1 - p) ^ M))).mul
      ((((AllMoments.const (1 - (1 - p) ^ k * (1 + (1 - p) ^ M))).mul (hb 2)).add
        ((AllMoments.const (-1)).mul (hb 1))).add (AllMoments.const ((1 - p) ^ k * (1 + (1 - p) ^ M)))))
    refine (funext fun y => ?_ : trueLR k M p σ = _) ▸ h
    simp only [trueLR]
    ring
  -- the hockey-stick divergence of a law with a positive density
  have hstick : ∀ F : (Fin 3 → ℝ) → ℝ, AllMoments N F → (∀ y, 0 < F y) →
      hockeyStick ε (N.withDensity fun y => ENNReal.ofReal (F y)) N
        = ENNReal.ofReal (∫ y, max (F y - Real.exp ε) 0 ∂N) := by
    intro F hF hpos
    have he : ∀ x, Real.exp (Real.log (F x)) = F x := fun x => Real.exp_log (hpos x)
    have hint : Integrable (fun x => Real.exp (Real.log (F x))) N := by simpa only [he] using hF.integrable
    have h1 := hockeyStick_withDensity_le hint ε
    have h2 := le_hockeyStick_remove (Real.measurable_log.comp hF.1) hint ε
    simp only [Function.comp_apply, he] at h1 h2
    exact le_antisymm h1 h2
  have hC := hstick _ hCm (claimLR_pos hp0.le hp1 σ)
  have hT := hstick _ hTm (trueLR_pos hp0.le hp1 σ)
  rw [← singleUserLaw_eq hp0.le hp1.le hσ] at hC
  rw [← algFourLaw_eq hp0.le hp1.le hσ] at hT
  -- the removal direction is the larger one for the single-user pair
  have hdir : hockeyStick ε N (singleUserLaw 2 k p (1 : Matrix (Fin 3) (Fin 3) ℝ) σ)
      ≤ hockeyStick ε (singleUserLaw 2 k p (1 : Matrix (Fin 3) (Fin 3) ℝ) σ) N := by
    have hw : ∑ c : Fin 3 → Fin (k + 1), ∏ i, (k.choose (c i) * p ^ (c i : ℕ) * (1 - p) ^ (k - (c i : ℕ)) : ℝ) = 1 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
        fun (_ : Fin 3) (x : Fin (k + 1)) => (k.choose x * p ^ (x : ℕ) * (1 - p) ^ (k - (x : ℕ)) : ℝ)]
      exact Finset.prod_eq_one fun i _ => (Finset.sum_range _).symm.trans (sum_binomial k p)
    obtain ⟨π, hπ, h⟩ := sum_smul_eq_shiftMix
      (w := fun c : Fin 3 → Fin (k + 1) => ∏ i, (k.choose (c i) * p ^ (c i : ℕ) * (1 - p) ^ (k - (c i : ℕ))))
      (fun c => by positivity) hw
      (fun c t => ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) t i * separatedCounts 2 (extendSeq 0 fun i => (c i : ℕ)) i) σ
    rw [singleUserLaw, h]
    exact hockeyStick_shiftMix π _ (fun _ => hσ) hε.le
  -- the law without the examples of the user is the noise
  have hzero : algFourLaw (neighbours (pairAttr k M)) 2 p (1 : Matrix (Fin 3) (Fin 3) ℝ) σ
      (fun e => if none ∈ pairAttr k M e then 0 else if e.isLeft then 1 else 0) = N := by
    have h : (fun e : Fin k ⊕ Fin M => if none ∈ pairAttr k M e then (0 : ℝ) else if e.isLeft then 1 else 0)
        = fun _ => 0 := by
      ext e
      rcases e with e | e <;> simp [pairAttr]
    rw [h, algFourLaw]
    simp only [Finset.sum_const_zero, mul_zero]
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity]
    have h1 : ∑ S : Fin 3 → Finset (Fin k ⊕ Fin M), ∏ i, p ^ #(S i) * (1 - p) ^ #(S i)ᶜ = 1 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
        fun (_ : Fin 3) (A : Finset (Fin k ⊕ Fin M)) => p ^ #A * (1 - p) ^ #Aᶜ]
      exact Finset.prod_eq_one fun i _ => sum_all_weights k M p
    rw [h1, ENNReal.ofReal_one, one_smul]
    rfl
  -- the conjecture gives the reverse inequality
  have h := (hconj (Fin k ⊕ Fin M) (Option (Sym2 (Fin k ⊕ Fin M))) (pairAttr k M) none
    (fun v => (card_pairAttr_le k M v).trans (max_le hkK hK)) (card_pairAttr_none k M).le
    (fun e => if e.isLeft then 1 else 0) (fun e => by split_ifs <;> simp) ε _ hε.le ⟨le_rfl, hdir⟩).1
  have h0 : 0 ≤ ∫ y, max (claimLR k p σ y - Real.exp ε) 0 ∂N := integral_nonneg fun y => le_max_right _ _
  rw [hzero, hT, hC, ENNReal.ofReal_le_ofReal_iff h0] at h
  exact absurd h (not_le.2 hlt)

end DPLean
