import DPLean.PostTraining.Coverage
import DPLean.Paper.Result1

/-!
# Label DP for alignment data: the exact `(ε', δ)` profile of randomized response

An annotator (or a user) gives `k` labels. Each label goes through randomized response
(RR) with parameter `ε`. The papers that treat the annotator-level cost use the
generic group-privacy bound `k ε`:

* "PROPS: Progressively Private Self-alignment of Large Language Models" (TMLR 2025),
  Lemma 1: a labeler with `k` labels gets `k ε` by basic composition.
* Ghazi et al., "LabelDP-Pro: Learning with Label Differential Privacy via Projections"
  (ICLR 2024), Section 6: user-level `(ε, δ)` follows from item-level
  `(ε / k, δ / (k e^ε))` by group privacy.
* "AUP-RLHF" (arXiv 2025), Theorem 1: per-label budget `ε / m` for `m` labels per user.

The library already shows that `k ε` is exact for binary RR as a *pure* guarantee
(`PostTraining.rrLabels_exact`). This file gives the exact `(ε', δ)` profile of binary
RR on `h` labels. It shows how much smaller than `h ε` the parameter can be when a
positive `δ` is allowed. The statements D2 to D4 are exact statements for *binary* RR
only. They need independent binary RR with one common parameter, finitely many labels
and group replacement adjacency. They do not say anything about other mechanisms; for
those the generic bound of the papers is the available bound.

**The profile is a known result.** The exact profile is the optimal composition theorem
of Kairouz, Oh, Viswanath, "The Composition Theorem for Differential Privacy" (ICML 2015,
Theorem 3.3), with all `δ_i = 0` and all `ε_i = ε`. See also Murtagh and Vadhan, "The
Complexity of Computing the Optimal Composition of Differential Privacy" (2018). Group
the subsets by size: the sum is exactly `rrProfile`. This file restates that result for
a group of `h` labels and formalizes it. It is not a new result.

* `indist_approx_iff_sum` (D1): on a finite space, `(ε, δ)`-closeness holds if and only
  if `Σ_a (Q {a} - e^ε P {a}) ≤ δ` (truncated subtraction). The best event is
  `{a | e^ε P {a} < Q {a}}`.
* `rrProfile ε ε' h`: the sum `Σ_j C(h, j) max 0 (p^j (1-p)^(h-j) - e^ε' p^(h-j) (1-p)^j)`
  with `p = e^ε / (1 + e^ε)`.
* `rrLabels_indist_approx_iff` (D2): two label vectors that differ in exactly `h`
  places give `(ε', δ)`-close outputs if and only if `rrProfile ε ε' h ≤ δ`. Here `ε` and
  `ε'` are arbitrary reals. `rrVec_indist_approx_iff` is the same for `rrVec`.
* Properties (D3): `rrProfile_eq_zero_iff` (`= 0` exactly when `h ε ≤ ε'`),
  `rrProfile_antitone` (in `ε'`), `rrProfile_mono` (in `h`), `rrProfile_closed`
  (closed form for `(h - 2) ε ≤ ε' ≤ h ε`), `rrProfile_one` (one label). The zero-profile
  and closed-form results need `ε ≥ 0`. For conventional DP also take `ε' ≥ 0`.
* `rrLabels_approx_group_exact` (D4): the exact annotator-level `(ε', δ)` guarantee.
  `rrLabels_approx_dp_group`: the upper bound alone.
  `rrLabels_dp_group_two_less`: the target `(k - 2) ε` with the exact
  `δ = (e^{kε} - e^{(k-2)ε}) / (1 + e^ε)^k`. This `δ` is not small. At `k = 2` it is
  `(e^ε - 1) / (e^ε + 1)`, which tends to `1` as `ε` grows. The target is nonnegative only
  for `k ≥ 2`.
* `group_of_item_approx` (D5): the generic conversion of LabelDP-Pro, Section 6, from
  the library theorem `Paper.prop1_approx`. It needs `k > 0`, `ε ≥ 0`, a reflexive record
  relation and groups of size at most `k`. It is a sufficient item-to-group implication.
  The LabelDP-Pro training algorithm is not formalized.
* `krr`, `krrLabels`, `krrLabels_indist_pure_iff`, `krrLabels_group_exact` (D6):
  `K`-ary randomized response is a probability measure, and `h ε` is the exact pure
  parameter (also at group level). This needs `ε ≥ 0`, a finite label alphabet with
  measurable singletons and independent `K`-ary RR. The group form also needs at least
  two labels and a group that attains the largest size. This is an immediate consequence
  of generalized randomized response and the product of likelihood ratios.

Not proved here: an `(ε', δ)` profile for `K`-ary RR, and a separate theorem that
`rrProfile ε 0 h` is the total-variation distance (it follows from D2 with `ε' = 0`).
The formulas of the papers are cited from the survey notes; this file does not check
them against the PDFs.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean


/-- **D1. The exact `δ` on a finite space.** Let `P` be a finite measure on a finite space
with measurable singletons. `Q` is `(ε, δ)`-close to `P` if and only if the sum over the
points `a` of `Q {a} - e^ε P {a}` (truncated subtraction in `ℝ≥0∞`) is at most `δ`.
The proof uses the best event `{a | e^ε P {a} < Q {a}}`. -/
theorem indist_approx_iff_sum {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] {ε : ℝ} {δ : ℝ≥0∞} {P Q : Measure Ω} [IsFiniteMeasure P] :
    Indist (Curve.approx ε δ) P Q ↔
      ∑ a, (Q {a} - ENNReal.ofReal (Real.exp ε) * P {a}) ≤ δ := by
  classical
  set c := ENNReal.ofReal (Real.exp ε)
  constructor
  · intro h
    -- the best event: the points where `Q` is above `e^ε P`
    let S : Finset Ω := Finset.univ.filter fun a => c * P {a} < Q {a}
    have hS := h (S.measurableSet)
    simp only [Curve.approx_apply] at hS
    rw [← sum_measure_singleton, ← sum_measure_singleton, Finset.mul_sum] at hS
    have hsum : ∑ a, (Q {a} - c * P {a}) = ∑ a ∈ S, (Q {a} - c * P {a}) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · rfl
      · exact tsub_eq_zero_of_le (not_lt.1 ha)
    rw [hsum]
    have hadd : ∑ a ∈ S, (Q {a} - c * P {a}) + ∑ a ∈ S, c * P {a} = ∑ a ∈ S, Q {a} := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      exact tsub_add_cancel_of_le (Finset.mem_filter.1 ha).2.le
    have hfin : ∑ a ∈ S, c * P {a} ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    refine ENNReal.le_of_add_le_add_right hfin ?_
    rw [hadd, add_comm δ]
    exact hS
  · intro h S _
    let T : Finset Ω := Finset.univ.filter fun a => a ∈ S
    have hT : (T : Set Ω) = S := by ext a; simp [T]
    simp only [Curve.approx_apply]
    rw [← hT, ← sum_measure_singleton, ← sum_measure_singleton, Finset.mul_sum]
    calc ∑ a ∈ T, Q {a} ≤ ∑ a ∈ T, ((Q {a} - c * P {a}) + c * P {a}) :=
          Finset.sum_le_sum fun a _ => le_tsub_add
      _ = ∑ a ∈ T, (Q {a} - c * P {a}) + ∑ a ∈ T, c * P {a} := Finset.sum_add_distrib
      _ ≤ δ + ∑ a ∈ T, c * P {a} := by
          gcongr
          exact (Finset.sum_le_sum_of_subset (Finset.subset_univ T)).trans h
      _ = _ := add_comm _ _


/-- The probability `p = e^ε / (1 + e^ε)` that randomized response keeps the bit. -/
noncomputable def rrProb (ε : ℝ) : ℝ := Real.exp ε / (1 + Real.exp ε)

/-- The exact `δ` of binary randomized response on `h` labels at the parameter `ε'`:
`Σ_j C(h, j) max 0 (p^j (1-p)^(h-j) - e^ε' p^(h-j) (1-p)^j)` with `p = rrProb ε`.
`rrLabels_indist_approx_iff` shows that it is the smallest `δ`. With `ε' = 0` it is the
total-variation distance of the two output laws (this is `rrLabels_indist_approx_iff`
with `ε' = 0`; there is no separate theorem). -/
noncomputable def rrProfile (ε ε' : ℝ) (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (h + 1), (h.choose j : ℝ) *
    max 0 (rrProb ε ^ j * (1 - rrProb ε) ^ (h - j) -
      Real.exp ε' * (rrProb ε ^ (h - j) * (1 - rrProb ε) ^ j))

/-- The probability of a flip: `1 - p = 1 / (1 + e^ε)`. -/
theorem one_sub_rrProb (ε : ℝ) : 1 - rrProb ε = 1 / (1 + Real.exp ε) := by
  have : 0 < 1 + Real.exp ε := by positivity
  unfold rrProb; field_simp; ring

/-- `p` is nonnegative. -/
theorem rrProb_nonneg (ε : ℝ) : 0 ≤ rrProb ε := by unfold rrProb; positivity

/-- `1 - p` is nonnegative. -/
theorem one_sub_rrProb_nonneg (ε : ℝ) : 0 ≤ 1 - rrProb ε := by
  rw [one_sub_rrProb]; positivity

/-- The value of `rr ε b` on one point, as `ofReal` of `p` or `1 - p`. -/
theorem rr_singleton_real (ε : ℝ) (b a : Bool) :
    rr ε b {a} = ENNReal.ofReal (if a = b then rrProb ε else 1 - rrProb ε) := by
  rw [rr_singleton, one_sub_rrProb]; split_ifs <;> rfl

/-- `p^i (1-p)^j = e^{iε} / (1 + e^ε)^(i+j)`. -/
theorem rrProb_pow_mul (ε : ℝ) (i j : ℕ) :
    rrProb ε ^ i * (1 - rrProb ε) ^ j = Real.exp (i * ε) / (1 + Real.exp ε) ^ (i + j) := by
  rw [one_sub_rrProb, rrProb, div_pow, one_div_pow, Real.exp_nat_mul, pow_add]
  field_simp

/-- The profile is nonnegative. -/
theorem rrProfile_nonneg (ε ε' : ℝ) (h : ℕ) : 0 ≤ rrProfile ε ε' h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

/-- Explicit form of the profile:
`(Σ_j C(h, j) max 0 (e^{jε} - e^{ε' + (h-j)ε})) / (1 + e^ε)^h`. -/
theorem rrProfile_eq (ε ε' : ℝ) (h : ℕ) :
    rrProfile ε ε' h = (∑ j ∈ Finset.range (h + 1), (h.choose j : ℝ) *
      max 0 (Real.exp (j * ε) - Real.exp (ε' + (h - j : ℕ) * ε))) / (1 + Real.exp ε) ^ h := by
  rw [rrProfile, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjh : j ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hc : 0 < (1 + Real.exp ε) ^ h := by positivity
  rw [rrProb_pow_mul, rrProb_pow_mul, Nat.add_sub_of_le hjh, Nat.sub_add_cancel hjh,
    mul_div_assoc, Real.exp_add, ← mul_div_assoc, ← sub_div]
  congr 1
  rw [← max_div_div_right hc.le, zero_div]


private theorem prod_ite_mem_subset {ι : Type*} [DecidableEq ι] (S A : Finset ι) (hA : A ⊆ S)
    (u v : ℝ) :
    ∏ i ∈ S, (if i ∈ A then u else v) = u ^ A.card * v ^ (S.card - A.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 hA, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hA]

private theorem sum_split_inter_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (f : Finset ι → Finset ι → ℝ) :
    ∑ T : Finset ι, f (T ∩ D) (T ∩ Dᶜ) =
      ∑ A ∈ D.powerset, ∑ B ∈ Dᶜ.powerset, f A B := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T ∩ D, T ∩ Dᶜ)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp [Finset.inter_subset_right]
  · intro x _; simp
  · intro T _
    ext i; by_cases hi : i ∈ D <;> simp [hi]
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    obtain ⟨hA, hB⟩ := hx
    ext i
    · by_cases hi : i ∈ D
      · have : i ∉ x.2 := fun h => by simpa [hi] using hB h
        simp [hi, this]
      · have : i ∉ x.1 := fun h => hi (hA h)
        simp [hi, this]
    · by_cases hi : i ∈ D
      · have : i ∉ x.2 := fun h => by simpa [hi] using hB h
        simp [hi, this]
      · have : i ∉ x.1 := fun h => hi (hA h)
        simp [hi, this]
  · intro T _; rfl

private theorem sum_finset_profile {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset ι)
    (u v E : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ∑ T : Finset ι, max 0 ((∏ i, if i ∈ T then u else v) -
        E * ∏ i, if i ∈ D then (if i ∈ T then v else u) else (if i ∈ T then u else v)) =
      ∑ j ∈ range (D.card + 1), (D.card.choose j : ℝ) *
        max 0 (u ^ j * v ^ (D.card - j) - E * (u ^ (D.card - j) * v ^ j)) := by
  have key : ∀ T : Finset ι, max 0 ((∏ i, if i ∈ T then u else v) -
        E * ∏ i, if i ∈ D then (if i ∈ T then v else u) else (if i ∈ T then u else v)) =
      max 0 (u ^ (T ∩ D).card * v ^ (D.card - (T ∩ D).card) -
          E * (u ^ (D.card - (T ∩ D).card) * v ^ (T ∩ D).card)) *
        (u ^ (T ∩ Dᶜ).card * v ^ (Dᶜ.card - (T ∩ Dᶜ).card)) := by
    intro T
    rw [← Finset.prod_mul_prod_compl D, ← Finset.prod_mul_prod_compl D]
    have h1 : ∏ i ∈ D, (if i ∈ T then u else v) =
        u ^ (T ∩ D).card * v ^ (D.card - (T ∩ D).card) := by
      rw [← prod_ite_mem_subset D (T ∩ D) Finset.inter_subset_right]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    have h2 : ∏ i ∈ D, (if i ∈ D then (if i ∈ T then v else u) else (if i ∈ T then u else v)) =
        v ^ (T ∩ D).card * u ^ (D.card - (T ∩ D).card) := by
      rw [← prod_ite_mem_subset D (T ∩ D) Finset.inter_subset_right]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    have h3 : ∏ i ∈ Dᶜ, (if i ∈ T then u else v) =
        u ^ (T ∩ Dᶜ).card * v ^ (Dᶜ.card - (T ∩ Dᶜ).card) := by
      rw [← prod_ite_mem_subset Dᶜ (T ∩ Dᶜ) Finset.inter_subset_right]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    have h4 : ∏ i ∈ Dᶜ, (if i ∈ D then (if i ∈ T then v else u) else (if i ∈ T then u else v)) =
        ∏ i ∈ Dᶜ, (if i ∈ T then u else v) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
    rw [h1, h2, h4, h3]
    have hc : 0 ≤ u ^ (T ∩ Dᶜ).card * v ^ (Dᶜ.card - (T ∩ Dᶜ).card) := by positivity
    rw [max_mul_of_nonneg _ _ hc, zero_mul]
    congr 1; ring
  simp_rw [key]
  rw [sum_split_inter_compl D (fun A B => max 0 (u ^ A.card * v ^ (D.card - A.card) -
          E * (u ^ (D.card - A.card) * v ^ A.card)) *
        (u ^ B.card * v ^ (Dᶜ.card - B.card)))]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rw [Finset.sum_powerset_apply_card (fun b => u ^ b * v ^ (Dᶜ.card - b)),
    Finset.sum_powerset_apply_card (fun a => max 0 (u ^ a * v ^ (D.card - a) -
          E * (u ^ (D.card - a) * v ^ a)))]
  have : ∑ m ∈ range (Dᶜ.card + 1), (Dᶜ.card.choose m) • (u ^ m * v ^ (Dᶜ.card - m)) = 1 := by
    have := (add_pow u v Dᶜ.card).symm
    rw [huv, one_pow] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [nsmul_eq_mul]; ring
  rw [this, mul_one]
  simp_rw [nsmul_eq_mul]

/-- Bit vectors and the set of positions where they agree with `y'`. -/
private def agreeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (y' : ι → Bool) :
    (ι → Bool) ≃ Finset ι where
  toFun a := Finset.univ.filter fun i => a i = y' i
  invFun T i := if i ∈ T then y' i else !y' i
  left_inv a := by
    funext i
    by_cases h : a i = y' i
    · simp [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
      revert h; cases a i <;> cases y' i <;> simp
  right_inv T := by
    ext i
    by_cases h : i ∈ T <;> simp [h]

private theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  · rw [max_eq_right hx]

/-- The sum of D1 for label randomized response is the profile. Two label vectors that
differ in exactly `h` places give `Σ_a (Q {a} - e^ε' P {a}) = rrProfile ε ε' h`. -/
theorem rrLabels_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ε ε' : ℝ) (y y' : ι → Bool)
    {h : ℕ} (hh : (Finset.univ.filter fun i => y i ≠ y' i).card = h) :
    ∑ a, (PostTraining.rrLabels ε y' {a} -
        ENNReal.ofReal (Real.exp ε') * PostTraining.rrLabels ε y {a}) =
      ENNReal.ofReal (rrProfile ε ε' h) := by
  set p := rrProb ε
  have hp := rrProb_nonneg ε
  have hq := one_sub_rrProb_nonneg ε
  set D : Finset ι := Finset.univ.filter fun i => y i ≠ y' i with hD
  have hval : ∀ (b : ι → Bool) (a : ι → Bool), PostTraining.rrLabels ε b {a} =
      ENNReal.ofReal (∏ i, if a i = b i then p else 1 - p) := by
    intro b a
    rw [PostTraining.rrLabels_singleton, ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun i _ => rr_singleton_real ε (b i) (a i)
    · intro i _; split_ifs <;> assumption
  have hterm : ∀ a : ι → Bool, PostTraining.rrLabels ε y' {a} -
      ENNReal.ofReal (Real.exp ε') * PostTraining.rrLabels ε y {a} =
      ENNReal.ofReal (max 0 ((∏ i, if a i = y' i then p else 1 - p) -
        Real.exp ε' * ∏ i, if a i = y i then p else 1 - p)) := by
    intro a
    have h0 : 0 ≤ Real.exp ε' * ∏ i, (if a i = y i then p else 1 - p) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => by split_ifs <;> assumption)
    rw [hval, hval, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_sub _ h0,
      ofReal_max_zero]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => le_max_left _ _)]
  congr 1
  rw [Fintype.sum_equiv (agreeEquiv y') _ (fun T => max 0 ((∏ i, if i ∈ T then p else 1 - p) -
      Real.exp ε' * ∏ i, if i ∈ D then (if i ∈ T then 1 - p else p)
        else (if i ∈ T then p else 1 - p)))]
  · rw [sum_finset_profile D p (1 - p) (Real.exp ε') hp hq (by ring), hh]
    rfl
  · intro a
    have e1 : (∏ i, if a i = y' i then p else 1 - p) =
        ∏ i, if i ∈ agreeEquiv y' a then p else 1 - p :=
      Finset.prod_congr rfl fun i _ => by simp [agreeEquiv]
    have e2 : (∏ i, if a i = y i then p else 1 - p) =
        ∏ i, if i ∈ D then (if i ∈ agreeEquiv y' a then 1 - p else p)
          else (if i ∈ agreeEquiv y' a then p else 1 - p) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [agreeEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and, hD]
      generalize a i = x, y i = b, y' i = b'
      cases x <;> cases b <;> cases b' <;> simp
    rw [e1, e2]

/-- **D2. Exact `(ε', δ)` profile of binary randomized response.** Let `y` and `y'`
differ in exactly `h` places. The outputs `rrLabels ε y` and `rrLabels ε y'` are
`(ε', δ)`-close if and only if `rrProfile ε ε' h ≤ δ`. No condition on `ε` is needed.
This is an exact statement for binary RR only. -/
theorem rrLabels_indist_approx_iff {ι : Type*} [Fintype ι] {ε ε' : ℝ} {δ : ℝ≥0∞}
    (y y' : ι → Bool) {h : ℕ} (hh : (Finset.univ.filter fun i => y i ≠ y' i).card = h) :
    Indist (Curve.approx ε' δ) (PostTraining.rrLabels ε y) (PostTraining.rrLabels ε y') ↔
      ENNReal.ofReal (rrProfile ε ε' h) ≤ δ := by
  classical
  rw [indist_approx_iff_sum, rrLabels_sum_eq ε ε' y y' hh]


/-- **D2 for `rrVec`.** Two bit vectors of length `k` give `(ε', δ)`-close outputs of
vector randomized response if and only if `rrProfile ε ε' (hammingDist' b b') ≤ δ`. -/
theorem rrVec_indist_approx_iff {k : ℕ} {ε ε' : ℝ} {δ : ℝ≥0∞} (b b' : Fin k → Bool) :
    Indist (Curve.approx ε' δ) (rrVec ε b) (rrVec ε b') ↔
      ENNReal.ofReal (rrProfile ε ε' (hammingDist' b b')) ≤ δ :=
  rrLabels_indist_approx_iff b b' rfl

/-- **D3.** The profile is antitone in `ε'`. -/
theorem rrProfile_antitone (ε : ℝ) (h : ℕ) : Antitone fun ε' => rrProfile ε ε' h := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine max_le_max le_rfl (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hab)
    (mul_nonneg (pow_nonneg (rrProb_nonneg ε) _) (pow_nonneg (one_sub_rrProb_nonneg ε) _))

/-- **D3.** One more label does not make the profile smaller. -/
theorem rrProfile_le_succ (ε ε' : ℝ) (h : ℕ) : rrProfile ε ε' h ≤ rrProfile ε ε' (h + 1) := by
  set p := rrProb ε
  let F : ℕ → ℕ → ℝ := fun i m =>
    max 0 (p ^ i * (1 - p) ^ m - Real.exp ε' * (p ^ m * (1 - p) ^ i))
  have hF : ∀ i m, F i m ≤ F i (m + 1) + F (i + 1) m := by
    intro i m
    have hid : (p ^ i * (1 - p) ^ (m + 1) - Real.exp ε' * (p ^ (m + 1) * (1 - p) ^ i)) +
        (p ^ (i + 1) * (1 - p) ^ m - Real.exp ε' * (p ^ m * (1 - p) ^ (i + 1))) =
        p ^ i * (1 - p) ^ m - Real.exp ε' * (p ^ m * (1 - p) ^ i) := by ring
    simp only [F]
    rw [← hid]
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  have e0 : rrProfile ε ε' h = ∑ i ∈ Finset.range (h + 1), (h.choose i : ℝ) * F i (h - i) := rfl
  have e1 : rrProfile ε ε' (h + 1) =
      ∑ i ∈ Finset.range (h + 2), ((h + 1).choose i : ℝ) * F i (h + 1 - i) := rfl
  rw [e0, e1, Finset.sum_choose_succ_mul F h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← mul_add, Nat.sub_add_comm hih]
  exact mul_le_mul_of_nonneg_left (hF i (h - i)) (Nat.cast_nonneg _)

/-- **D3.** The profile is monotone in the number of labels `h`. -/
theorem rrProfile_mono (ε ε' : ℝ) : Monotone (rrProfile ε ε') :=
  monotone_nat_of_le_succ (rrProfile_le_succ ε ε')

/-- **D3.** For `0 ≤ ε` the profile is `0` if and only if `h ε ≤ ε'`. With D2 this is
again the pure result: `h ε` is the exact pure parameter (`PostTraining.rrLabels_exact`). -/
theorem rrProfile_eq_zero_iff {ε : ℝ} (hε : 0 ≤ ε) (ε' : ℝ) (h : ℕ) :
    rrProfile ε ε' h = 0 ↔ h * ε ≤ ε' := by
  have hc : 0 < (1 + Real.exp ε) ^ h := by positivity
  rw [rrProfile_eq, div_eq_zero_iff, or_iff_left hc.ne']
  constructor
  · intro h0
    have hle := Finset.single_le_sum (f := fun j => (h.choose j : ℝ) *
      max 0 (Real.exp (j * ε) - Real.exp (ε' + (h - j : ℕ) * ε)))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
      (Finset.self_mem_range_succ h)
    rw [h0] at hle
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_mul,
      add_zero] at hle
    have := (le_max_right _ _).trans hle
    rw [sub_nonpos, Real.exp_le_exp] at this
    exact this
  · intro hle
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjh : j ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have : Real.exp (j * ε) - Real.exp (ε' + (h - j : ℕ) * ε) ≤ 0 := by
      rw [sub_nonpos, Real.exp_le_exp, Nat.cast_sub hjh]
      have : (j : ℝ) ≤ h := by exact_mod_cast hjh
      nlinarith
    rw [max_eq_left this, mul_zero]

/-- **D3. Closed form in the first range.** For `0 ≤ ε` and `(h - 2) ε ≤ ε' ≤ h ε`, the
profile is `(e^{hε} - e^{ε'}) / (1 + e^ε)^h`. -/
theorem rrProfile_closed {ε ε' : ℝ} (hε : 0 ≤ ε) {h : ℕ} (h1 : ((h : ℝ) - 2) * ε ≤ ε')
    (h2 : ε' ≤ h * ε) :
    rrProfile ε ε' h = (Real.exp (h * ε) - Real.exp ε') / (1 + Real.exp ε) ^ h := by
  rw [rrProfile_eq, Finset.sum_range_succ]
  have hrest : ∑ j ∈ Finset.range h, (h.choose j : ℝ) *
      max 0 (Real.exp (j * ε) - Real.exp (ε' + (h - j : ℕ) * ε)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjh : j + 1 ≤ h := Finset.mem_range.1 hj
    have : Real.exp (j * ε) - Real.exp (ε' + (h - j : ℕ) * ε) ≤ 0 := by
      rw [sub_nonpos, Real.exp_le_exp, Nat.cast_sub (by omega)]
      have : (j : ℝ) + 1 ≤ h := by exact_mod_cast hjh
      nlinarith
    rw [max_eq_left this, mul_zero]
  rw [hrest, zero_add]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.cast_zero, zero_mul,
    add_zero]
  rw [max_eq_right (sub_nonneg.2 (Real.exp_le_exp.2 h2))]

/-- **D3. One label.** For `0 ≤ ε` and `0 ≤ ε'`, the profile of one label is
`max 0 ((e^ε - e^ε') / (1 + e^ε))`. -/
theorem rrProfile_one {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    rrProfile ε ε' 1 = max 0 ((Real.exp ε - Real.exp ε') / (1 + Real.exp ε)) := by
  have hc : 0 < 1 + Real.exp ε := by positivity
  rw [rrProfile_eq, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Real.exp ((0 : ℕ) * ε) - Real.exp (ε' + ((1 - 0 : ℕ) : ℝ) * ε) ≤ 0 := by
    rw [sub_nonpos, Real.exp_le_exp]; simp; linarith
  rw [max_eq_left h0]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, Nat.choose_self, one_mul, zero_add,
    Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, pow_one]
  rw [← max_div_div_right hc.le, zero_div]


section Group

open PostTraining

variable {ι : Type*} [Fintype ι] {U : Type*}

/-- **Annotator-level `(ε', δ)` bound.** If each group has at most `k` records, label
randomized response is `(ε', rrProfile ε ε' k)`-DP for the grouping. -/
theorem rrLabels_approx_dp_group (G : Grouping ι U) (ε ε' : ℝ) {k : ℕ}
    (hk : ∀ u, groupSize G u ≤ k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool)))
      (Curve.approx ε' (ENNReal.ofReal (rrProfile ε ε' k))) (rrLabels ε) := by
  classical
  intro D D' hadj
  obtain ⟨u, -, hout⟩ := hadj
  have hle : (Finset.univ.filter fun i => D i ≠ D' i).card ≤ k := by
    refine le_trans ?_ (hk u)
    unfold groupSize
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hm
    exact hi (hout i hm)
  refine (rrLabels_indist_approx_iff D D' rfl).2 ?_
  exact ENNReal.ofReal_le_ofReal (rrProfile_mono ε ε' hle)

/-- **D4. Exact annotator-level `(ε', δ)` guarantee of binary randomized response.**
Let each group have at most `k` records, and let the group `u₀` have exactly `k`
records (the same hypotheses as `PostTraining.rrLabels_exact`). Then label randomized
response is `(ε', δ)`-DP for the grouping if and only if `rrProfile ε ε' k ≤ δ`.
PROPS (Lemma 1) gives a labeler upper bound under a cap of `k`. LabelDP-Pro (Section 6)
gives a generic group-privacy conversion. This theorem gives the exact `(ε', δ)` set for
binary RR only. It is the optimal composition theorem of Kairouz, Oh and Viswanath
(ICML 2015, Theorem 3.3 with all `δ_i = 0`), restated for a group of `k` labels. -/
theorem rrLabels_approx_group_exact (G : Grouping ι U) {ε ε' : ℝ} {δ : ℝ≥0∞} {k : ℕ}
    (hk : ∀ u, groupSize G u ≤ k) (u₀ : U) (hu₀ : groupSize G u₀ = k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool))) (Curve.approx ε' δ) (rrLabels ε) ↔
      ENNReal.ofReal (rrProfile ε ε' k) ≤ δ := by
  classical
  constructor
  · intro h
    let y : ι → Bool := fun _ => false
    let y' : ι → Bool := fun i => decide (G.mem i u₀)
    have hadj : G.Adj (RecRel.replace (α := fun _ : ι => Bool)) y y' :=
      ⟨u₀, fun _ => trivial, fun i hi => by simp [y, y', hi]⟩
    have hcard : (Finset.univ.filter fun i => y i ≠ y' i).card = k := by
      rw [← hu₀]
      unfold groupSize
      congr 1
      ext i
      simp [y, y']
    exact (rrLabels_indist_approx_iff y y' hcard).1 (h hadj)
  · intro hδ
    exact (rrLabels_approx_dp_group G ε ε' hk).mono (Curve.approx_mono le_rfl hδ)

/-- **The target `(k - 2) ε` and its exact `δ`.** For `0 ≤ ε`, if each group has at most
`k` records, label randomized response is
`((k - 2) ε, (e^{kε} - e^{(k-2)ε}) / (1 + e^ε)^k)`-DP for the grouping. The target
`(k - 2) ε` is nonnegative only for `k ≥ 2`. The `δ` is not small in general. At `k = 2`
the target is `0` and `δ = (e^ε - 1) / (e^ε + 1)`, which tends to `1` as `ε` grows. -/
theorem rrLabels_dp_group_two_less (G : Grouping ι U) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : ∀ u, groupSize G u ≤ k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Bool)))
      (Curve.approx (((k : ℝ) - 2) * ε) (ENNReal.ofReal
        ((Real.exp (k * ε) - Real.exp (((k : ℝ) - 2) * ε)) / (1 + Real.exp ε) ^ k)))
      (rrLabels ε) := by
  have h := rrLabels_approx_dp_group G ε (((k : ℝ) - 2) * ε) hk
  rwa [rrProfile_closed hε le_rfl (by nlinarith)] at h

/-- **D5. The generic conversion of LabelDP-Pro (Ghazi et al., ICLR 2024), Section 6.**
Let `0 ≤ ε`, `0 < k`, let the record relation be reflexive, and let each group of `G` have
at most `k` records. If `M` is `(ε / k, δ / (k e^ε))`-DP at record level, then `M` is
`(ε, δ)`-DP for `G`. This is a sufficient condition only. The proof uses the
geometric-sum group-privacy upper bound `Paper.prop1_approx` and the bound
`Σ_{i<m} e^{iε/k} ≤ k e^ε` for `m ≤ k`. -/
theorem group_of_item_approx {α : ι → Type*} {Ω : Type*} [MeasurableSpace Ω]
    (G : Grouping ι U) {r : RecRel α} (hr : r.IsRefl) {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    {k : ℕ} (hk0 : 0 < k) (hk : ∀ u, groupSize G u ≤ k) {M : (∀ i, α i) → Measure Ω}
    (hM : DP ((Grouping.record ι).Adj r)
      (Curve.approx (ε / k) (δ / (k * ENNReal.ofReal (Real.exp ε)))) M) :
    DP (G.Adj r) (Curve.approx ε δ) M := by
  classical
  intro D D' hadj
  obtain ⟨u, hall, hout⟩ := hadj
  let us : List ι := (Finset.univ.filter fun i => G.mem i u).toList
  have hlen : us.length ≤ k := by
    rw [Finset.length_toList]; exact hk u
  have hcov : ∀ i, D i ≠ D' i → ∃ v ∈ us, (Grouping.record ι).mem i v := by
    intro i hne
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by_contra fun hm => hne (hout i hm)⟩
  have h := Paper.prop1_approx (Grouping.record ι) hr hM us hall hcov
  refine h.mono (Curve.approx_mono ?_ ?_)
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hl : (us.length : ℝ) ≤ k := by exact_mod_cast hlen
    rw [mul_div_assoc', div_le_iff₀ hk']
    nlinarith
  · have hx0 : (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hk0.ne') ?_
      simpa using Real.exp_pos ε
    have hxt : (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
    have hsum : ∑ i ∈ Finset.range us.length, ENNReal.ofReal (Real.exp (i * (ε / k))) ≤
        (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε) := by
      calc ∑ i ∈ Finset.range us.length, ENNReal.ofReal (Real.exp (i * (ε / k)))
          ≤ ∑ i ∈ Finset.range us.length, ENNReal.ofReal (Real.exp ε) := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
            have hi' : (i : ℝ) ≤ k := by
              have := Finset.mem_range.1 hi
              exact_mod_cast (this.trans_le hlen).le
            rw [mul_div_assoc', div_le_iff₀ hk']
            nlinarith
        _ = us.length * ENNReal.ofReal (Real.exp ε) := by simp
        _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp ε) := by gcongr
    calc δ / (k * ENNReal.ofReal (Real.exp ε)) *
          ∑ i ∈ Finset.range us.length, ENNReal.ofReal (Real.exp (i * (ε / k)))
        ≤ δ / (k * ENNReal.ofReal (Real.exp ε)) * (k * ENNReal.ofReal (Real.exp ε)) := by
          gcongr
      _ = δ := ENNReal.div_mul_cancel hx0 hxt

end Group



section KRR

variable {Y : Type*} [Fintype Y]

/-- The output probabilities of `K`-ary randomized response, `K = Fintype.card Y`:
`e^ε / (e^ε + K - 1)` for the true label `y`, `1 / (e^ε + K - 1)` for each other label. -/
noncomputable def krrProb [DecidableEq Y] (ε : ℝ) (y z : Y) : ℝ :=
  if z = y then Real.exp ε / (Real.exp ε + Fintype.card Y - 1)
  else 1 / (Real.exp ε + Fintype.card Y - 1)

/-- `K`-ary randomized response with parameter `ε` on the true label `y`. -/
noncomputable def krr [DecidableEq Y] [MeasurableSpace Y] (ε : ℝ) (y : Y) : Measure Y :=
  ∑ z, ENNReal.ofReal (krrProb ε y z) • Measure.dirac z

private theorem krr_denom_pos (ε : ℝ) (y : Y) : 0 < Real.exp ε + Fintype.card Y - 1 := by
  have : (1 : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩
  linarith [Real.exp_pos ε]

/-- The probabilities are nonnegative. -/
theorem krrProb_nonneg [DecidableEq Y] (ε : ℝ) (y z : Y) : 0 ≤ krrProb ε y z := by
  have := krr_denom_pos ε y
  unfold krrProb; split_ifs <;> positivity

/-- The value of `krr ε y` on one point. -/
theorem krr_singleton [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ε : ℝ) (y a : Y) : krr ε y {a} = ENNReal.ofReal (krrProb ε y a) := by
  simp [krr, Measure.dirac_apply', Set.indicator]

/-- The probabilities sum to `1`. -/
theorem sum_krrProb [DecidableEq Y] (ε : ℝ) (y : Y) : ∑ z, krrProb ε y z = 1 := by
  have hd := krr_denom_pos ε y
  have : ∀ z, krrProb ε y z = 1 / (Real.exp ε + Fintype.card Y - 1) +
      if z = y then (Real.exp ε - 1) / (Real.exp ε + Fintype.card Y - 1) else 0 := by
    intro z
    unfold krrProb
    split_ifs
    · field_simp; ring
    · ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y,
    ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `krr ε y` is a probability measure. -/
instance krr_isProbabilityMeasure [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ε : ℝ) (y : Y) : IsProbabilityMeasure (krr ε y) := by
  constructor
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [krr_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => krrProb_nonneg ε y z), sum_krrProb,
    ENNReal.ofReal_one]

/-- For `0 ≤ ε`, each output probability changes by at most the factor `e^ε` when the
true label changes. -/
theorem krrProb_le [DecidableEq Y] {ε : ℝ} (hε : 0 ≤ ε) (y y' a : Y) :
    krrProb ε y' a ≤ Real.exp ε * krrProb ε y a := by
  have hd := krr_denom_pos ε y
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hA : 0 ≤ Real.exp ε / (Real.exp ε + Fintype.card Y - 1) := by positivity
  have hB : 0 ≤ 1 / (Real.exp ε + Fintype.card Y - 1) := by positivity
  unfold krrProb
  split_ifs
  · nlinarith
  · rw [mul_one_div]
  · rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]; nlinarith
  · nlinarith

/-- For two different labels, the true label has `e^ε` times the probability. -/
theorem krrProb_self [DecidableEq Y] (ε : ℝ) {y y' : Y} (h : y ≠ y') :
    krrProb ε y' y' = Real.exp ε * krrProb ε y y' := by
  unfold krrProb
  simp only [↓reduceIte, Ne.symm h, mul_one_div]

variable {ι : Type*} [Fintype ι]

/-- `K`-ary randomized response on each label, independently. -/
noncomputable def krrLabels [DecidableEq Y] [MeasurableSpace Y] (ε : ℝ) (y : ι → Y) :
    Measure (ι → Y) :=
  Measure.pi fun i => krr ε (y i)

/-- `krrLabels ε y` is a probability measure. -/
instance krrLabels_isProbabilityMeasure [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ε : ℝ) (y : ι → Y) :
    IsProbabilityMeasure (krrLabels ε y) := by
  unfold krrLabels; infer_instance

/-- The probability of one output vector. -/
theorem krrLabels_singleton [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ε : ℝ) (y a : ι → Y) :
    krrLabels ε y {a} = ∏ i, krr ε (y i) {a i} := by
  simp [krrLabels]

private noncomputable def kFac {Y : Type*} [DecidableEq Y] (ε : ℝ) (y y' : ι → Y) (i : ι) :
    ℝ≥0∞ :=
  if y i ≠ y' i then ENNReal.ofReal (Real.exp ε) else 1

private theorem prod_kFac {Y : Type*} [DecidableEq Y] (ε : ℝ) (y y' : ι → Y) :
    ∏ i, kFac ε y y' i =
      ENNReal.ofReal (Real.exp ((Finset.univ.filter fun i => y i ≠ y' i).card * ε)) := by
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos ε).le]
  simp only [kFac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- **D6. `K`-ary randomized response: `h ε` is exact.** For `0 ≤ ε` and label vectors
that differ in exactly `h` places, the outputs are `ε'`-pure-DP close if and only if
`h ε ≤ ε'`. -/
theorem krrLabels_indist_pure_iff [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ε : ℝ} (hε : 0 ≤ ε) (ε' : ℝ) (y y' : ι → Y) {h : ℕ}
    (hh : (Finset.univ.filter fun i => y i ≠ y' i).card = h) :
    Indist (Curve.pureDP ε') (krrLabels ε y) (krrLabels ε y') ↔ h * ε ≤ ε' := by
  classical
  subst hh
  constructor
  · intro hind
    have hb := hind.pureDP_singleton y'
    rw [krrLabels_singleton, krrLabels_singleton] at hb
    have key : ∀ i, krr ε (y' i) {y' i} = kFac ε y y' i * krr ε (y i) {y' i} := by
      intro i
      simp only [kFac, krr_singleton]
      by_cases hi : y i = y' i
      · simp [hi]
      · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
        rw [krrProb_self ε hi, ENNReal.ofReal_mul (Real.exp_pos ε).le]
    simp only [key] at hb
    rw [Finset.prod_mul_distrib, prod_kFac] at hb
    have hR0 : ∏ i, krr ε (y i) {y' i} ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [krr_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have hd := krr_denom_pos ε (y i)
      unfold krrProb; split_ifs <;> positivity
    have hRt : ∏ i, krr ε (y i) {y' i} ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb
    rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this
  · intro hle
    refine Indist.mono ?_ (Curve.approx_mono hle le_rfl)
    apply indist_pureDP_of_singleton
    intro a
    rw [krrLabels_singleton, krrLabels_singleton, ← prod_kFac, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    simp only [kFac, krr_singleton]
    split_ifs with hi
    · rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal (krrProb_le hε _ _ _)
    · rw [not_not] at hi; simp [hi]

/-- **D6, group form.** Let `Y` have at least two labels and `0 ≤ ε`. Let each group
have at most `k` records, and let the group `u₀` have exactly `k` records. Then `K`-ary
label randomized response is `ε'`-pure DP for the grouping if and only if `k ε ≤ ε'`. -/
theorem krrLabels_group_exact [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Nontrivial Y] {U : Type*} (G : Grouping ι U) {ε ε' : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : ∀ u, PostTraining.groupSize G u ≤ k) (u₀ : U)
    (hu₀ : PostTraining.groupSize G u₀ = k) :
    DP (G.Adj (RecRel.replace (α := fun _ : ι => Y))) (Curve.pureDP ε') (krrLabels ε) ↔
      k * ε ≤ ε' := by
  classical
  constructor
  · intro h
    obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
    let y : ι → Y := fun _ => y₀
    let y' : ι → Y := fun i => if G.mem i u₀ then y₁ else y₀
    have hadj : G.Adj (RecRel.replace (α := fun _ : ι => Y)) y y' :=
      ⟨u₀, fun _ => trivial, fun i hi => by simp [y, y', hi]⟩
    have hcard : (Finset.univ.filter fun i => y i ≠ y' i).card = k := by
      rw [← hu₀]
      unfold PostTraining.groupSize
      congr 1
      ext i
      by_cases hi : G.mem i u₀ <;> simp [y, y', hi, hne]
    exact (krrLabels_indist_pure_iff hε ε' y y' hcard).1 (h hadj)
  · intro hle D D' hadj
    obtain ⟨u, -, hout⟩ := hadj
    have hc : (Finset.univ.filter fun i => D i ≠ D' i).card ≤ k := by
      refine le_trans ?_ (hk u)
      unfold PostTraining.groupSize
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hm
      exact hi (hout i hm)
    refine (krrLabels_indist_pure_iff hε ε' D D' rfl).2 (le_trans ?_ hle)
    have : ((Finset.univ.filter fun i => D i ≠ D' i).card : ℝ) ≤ k := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right this hε

end KRR

end DPLean
