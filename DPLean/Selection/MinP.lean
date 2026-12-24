import DPLean.Selection.Nucleus

/-!
# Min-p truncation of softmax sampling: the failure threshold and the exact worst-case `δ`

## The setting

A decoder samples one token from `V` candidates. The scaled scores `s` are in the box `[0, a]`, and two neighbouring score vectors
differ by at most `b` in each coordinate (`BoxAdj a b s s'`, see `DPLean.Selection.BoxSoftmax`). Min-p sampling keeps each token
whose softmax probability is at least `p_min` times the largest probability, and samples from the renormalised law on the kept
set. In scaled scores, the token `i` is kept if and only if `s i ≥ max_j s j - m` with `m = log (1 / p_min)` (`minPSet`,
`mem_minPSet_iff_prob`). The kept set depends on the private scores.

For a truncation rule `N` (a map from score vectors to kept sets), `truncValues N a b ε` is the set of all values
`P(S) - e^ε Q(S)`, for all neighbouring pairs and all events `S`. Its least upper bound is the worst-case privacy profile `δ(ε)`.
The *lost mass* (`lostMass`) is the mass that the truncated law of one input gives to the tokens that the other input does not
keep. `lostValues N a b` is the set of all lost masses.

## The results

*The tool, for each truncation rule.*

* `trunc_sub_le_max_lostMass`, `trunc_pair_isGreatest`: for two laws and two kept sets, if the two laws conditioned on the common
  kept set satisfy pure `ε` differential privacy, then the larger of the two hockey-stick values (one for each order of the two
  inputs) is equal to the larger of the two lost masses.
* `truncValues_isLUB_iff`, `truncValues_isGreatest_iff`: for softmax in the box, a deterministic truncation rule with nonempty kept
  sets and `ε ≥ boxEps V a b` (the exact pure differential privacy parameter without truncation), `δ(ε)` is the least upper bound
  of the lost masses over all ordered neighbouring pairs (it is a maximum only if it is attained). So `δ(ε)` is constant from
  there on.

*Min-p.*

* No truncation: `minPSet_eq_univ_iff`: for `V ≥ 2` and `0 ≤ a`, all tokens are kept for all scores in the box if and only if
  `a ≤ m`. Then the law is the softmax law (`truncLaw_minPSet_of_le`), and `δ(ε) = 0` for `ε ≥ boxEps V a b`
  (`minP_isGreatest_zero`).
* Complete failure: `exists_disjoint_minPSet_iff`: two neighbouring inputs with disjoint kept sets exist if and only if
  `m < min a b`. Then `δ(ε) = 1` for each real `ε` (`minP_isGreatest_one`). At `m = min a b` the kept sets always overlap.
* Between the two: `minP_isLUB`: for `0 < b ≤ m < a` and `ε ≥ boxEps V a b`, the exact value is `δ(ε) = X / (1 + X)` with
  `X = (V - 1) p_min e^(2 b)` (`minPDelta`, `minPDelta_log`). The value is approached, but no pair and no event attains it
  (`minP_lt`).
* `minP_isLUB_one_iff`: for `0 < b ≤ a` and `ε ≥ boxEps V a b`, the worst-case value is `1` if and only if `m < min a b`.
* `minPDelta_le_iff`: `X / (1 + X) ≤ t` if and only if `(V - 1) e^(2 b - m) ≤ t / (1 - t)`. So in this regime `δ ≤ t < 1` needs
  `p_min ≤ t e^(-2 b) / ((V - 1) (1 - t))`.
* `minP_example_large`, `minP_example_two`: for `p_min = 0.1`, `b = 0.05`, `a > log 10` and `ε ≥ boxEps V a b`, the worst-case
  least upper bound is between `0.9998` and `0.99982` for `V = 50000`, and between `0.0995` and `0.0996` for `V = 2`.

The practical meaning: if the score box is larger than the cut (`a > m`), then for a large vocabulary the worst-case `δ` of min-p is
close to `1`, for each `b > 0`, unless `p_min` is much smaller than `1 / V` (for `p_min = 1 / V` and `b = 0.05` the limit value is
about `0.525`). Also for such a small `p_min`, a score vector in a wide box can discard all tokens but one. This is a statement
about the worst case over all score vectors in the box. It is not a statement about typical model outputs. In the sharpness
construction one input keeps all tokens and the neighbouring input keeps one token only; the discarded tokens are just below the cut
under the second input.

## The proof

*The tool.* Let `x` and `y` be the masses of the common kept set under the two truncated laws. The conditional laws on the common
set have a ratio of at most `e^ε`, because softmax conditioned on a set is softmax on fewer items, and `boxEps` increases with the
number of items (`boxEps_mono_card`). An elementary inequality then gives `P(S) - e^ε Q(S) ≤ max (1 - x) (1 - y)`. The event
"the token is lost" attains the lost mass, because the other law gives it the mass `0`.

*Min-p.* For `b ≤ m`, a token with the largest score under one of the two inputs is in both kept sets. Each lost token has a weight
less than `e^(2 b - m)` times the weight of this common token, and there are at most `V - 1` lost tokens. For the lower bound, the
first input has the scores `(a - b, a - m + b - η, …, a - m + b - η)` and keeps all tokens; the second has the scores
`(a, a - m - η, …, a - m - η)` and keeps only the first token. Then `η` goes to `0`.

## Limits

* One token only, and the pure worst case over the score box.
* The exact value is for `ε ≥ boxEps V a b` only. For a smaller `ε` this file gives no exact value (except in the case of complete
  failure).
* The formula `X / (1 + X)` needs `b > 0`. For `b = 0` neighbouring inputs are equal and `δ = 0` (`truncValues_le_zero_of_eq`), but
  `X / (1 + X)` is positive. So, for `V ≥ 2` and an active cut `0 < m < a`, the worst-case value is not continuous at `b = 0`. For
  `m ≥ a` the truncation has no effect.

## Earlier work

Min-p sampling is defined in arXiv 2407.01082, Section 3. The tool follows easily from Durfee and Rogers, arXiv 1905.04273,
Lemmas 5.6 and 5.7: they separate the common outcomes from the exceptional outcomes and use the larger of the two exceptional
probabilities. The instability of the support of truncated decoders is discussed in arXiv 2402.05864, Appendix B.2. We did not find
a differential privacy analysis of min-p sampling with the threshold `m < min a b` or with the value `X / (1 + X)`.
-/

open Finset

namespace DPLean

variable {ι : Type*} [DecidableEq ι]

/-! ### Lost mass: two laws and two kept sets -/

/-- The lost mass: the mass that the law `p`, truncated to `N`, gives to the items that are not in the other kept set `N'`. -/
noncomputable def lostMass (p : ι → ℝ) (N N' : Finset ι) : ℝ := ∑ i ∈ N \ N', truncLaw p N i

/-- The truncated mass of a part of the kept set. -/
theorem sum_truncLaw_of_subset (p : ι → ℝ) {N T : Finset ι} (hT : T ⊆ N) :
    ∑ i ∈ T, truncLaw p N i = (∑ i ∈ T, p i) / ∑ i ∈ N, p i := by
  rw [sum_div]
  exact sum_congr rfl fun i hi => by simp [truncLaw, hT hi]

theorem lostMass_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (N N' : Finset ι) : 0 ≤ lostMass p N N' :=
  sum_nonneg fun i _ => truncLaw_nonneg hp N i

/-- The lost mass and the mass of the common kept set add up to `1`. -/
theorem lostMass_add_common {p : ι → ℝ} {N : Finset ι} (hN : 0 < ∑ i ∈ N, p i) (N' : Finset ι) :
    lostMass p N N' + ∑ i ∈ N ∩ N', truncLaw p N i = 1 := by
  rw [lostMass, add_comm, sum_inter_add_sum_sdiff, sum_truncLaw hN]

/-- The event "the item is lost" attains the lost mass. -/
theorem trunc_sub_lost_eq (p p' : ι → ℝ) (N N' : Finset ι) (ε : ℝ) :
    ∑ i ∈ N \ N', truncLaw p N i - Real.exp ε * ∑ i ∈ N \ N', truncLaw p' N' i = lostMass p N N' := by
  have h : ∑ i ∈ N \ N', truncLaw p' N' i = 0 :=
    sum_eq_zero fun i hi => by simp [truncLaw, (mem_sdiff.1 hi).2]
  rw [h, mul_zero, sub_zero, lostMass]

/-- **Separation by lost mass, upper bound.** Assume that the two laws conditioned on the common kept set have a ratio of at most
`e^ε` (hypothesis `h`, written without division). Then each hockey-stick value of the two truncated laws is at most the larger one
of the two lost masses. -/
theorem trunc_sub_le_max_lostMass {p p' : ι → ℝ} {N N' : Finset ι} {ε : ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hN : 0 < ∑ i ∈ N, p i) (hN' : 0 < ∑ i ∈ N', p' i)
    (h : ∀ i ∈ N ∩ N', p i * ∑ j ∈ N ∩ N', p' j ≤ Real.exp ε * (p' i * ∑ j ∈ N ∩ N', p j)) (S : Finset ι) :
    ∑ i ∈ S, truncLaw p N i - Real.exp ε * ∑ i ∈ S, truncLaw p' N' i ≤ max (lostMass p N N') (lostMass p' N' N) := by
  have hP0 := truncLaw_nonneg hp N
  have hQ0 := truncLaw_nonneg hp' N'
  have hx := lostMass_add_common hN N'
  have hy := lostMass_add_common hN' N
  rw [inter_comm N' N] at hy
  -- the first law outside the common set
  have hPS : ∑ i ∈ S, truncLaw p N i ≤ lostMass p N N' + ∑ i ∈ S ∩ (N ∩ N'), truncLaw p N i := by
    rw [← sum_inter_add_sum_sdiff S (N ∩ N'), add_comm]
    refine add_le_add_left ?_ _
    have h0 : ∑ i ∈ S \ (N ∩ N'), truncLaw p N i = ∑ i ∈ (S \ (N ∩ N')) ∩ N, truncLaw p N i := by
      refine (sum_subset inter_subset_left fun i hi hi' => ?_).symm
      have : i ∉ N := fun hiN => hi' (mem_inter.2 ⟨hi, hiN⟩)
      simp [truncLaw, this]
    rw [h0]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hP0 i
    simp only [mem_inter, mem_sdiff] at hi ⊢
    tauto
  have hQS : ∑ i ∈ S ∩ (N ∩ N'), truncLaw p' N' i ≤ ∑ i ∈ S, truncLaw p' N' i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun i _ _ => hQ0 i
  have hp1 : ∑ i ∈ S ∩ (N ∩ N'), truncLaw p N i ≤ ∑ i ∈ N ∩ N', truncLaw p N i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => hP0 i
  have hp0 : 0 ≤ ∑ i ∈ S ∩ (N ∩ N'), truncLaw p N i := sum_nonneg fun i _ => hP0 i
  have hq0 : 0 ≤ ∑ i ∈ S ∩ (N ∩ N'), truncLaw p' N' i := sum_nonneg fun i _ => hQ0 i
  -- the ratio bound on the common set
  have hr : (∑ i ∈ S ∩ (N ∩ N'), truncLaw p N i) * ∑ i ∈ N ∩ N', truncLaw p' N' i ≤
      Real.exp ε * (∑ i ∈ S ∩ (N ∩ N'), truncLaw p' N' i) * ∑ i ∈ N ∩ N', truncLaw p N i := by
    rw [sum_truncLaw_of_subset p (inter_subset_right.trans inter_subset_left),
      sum_truncLaw_of_subset p' (inter_subset_right.trans inter_subset_right),
      sum_truncLaw_of_subset p' inter_subset_right, sum_truncLaw_of_subset p inter_subset_left,
      mul_assoc (Real.exp ε), div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc, mul_comm (∑ i ∈ N', p' i)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hN hN').le
    rw [sum_mul, sum_mul, mul_sum]
    exact sum_le_sum fun i hi => h i (mem_inter.1 hi).2
  have he := mul_le_mul_of_nonneg_left hQS (Real.exp_pos ε).le
  have hr0 := mul_nonneg (Real.exp_pos ε).le hq0
  set x := ∑ i ∈ N ∩ N', truncLaw p N i
  set y := ∑ i ∈ N ∩ N', truncLaw p' N' i
  set u := ∑ i ∈ S ∩ (N ∩ N'), truncLaw p N i
  set r := Real.exp ε * ∑ i ∈ S ∩ (N ∩ N'), truncLaw p' N' i
  -- the elementary inequality `u - r ≤ max 0 (x - y)`
  rcases (hp0.trans hp1).eq_or_lt with hx0 | hx0
  · exact le_max_of_le_left (by linarith)
  · rcases le_total x y with hxy | hxy
    · have : u ≤ r := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hxy hp0).trans hr) hx0
      exact le_max_of_le_left (by linarith)
    · have : u - r ≤ x - y := by
        refine le_of_mul_le_mul_right ?_ hx0
        nlinarith [mul_le_mul_of_nonneg_right hp1 (sub_nonneg.2 hxy)]
      exact le_max_of_le_right (by linarith)

/-- **Separation by lost mass, for one pair.** If the two laws conditioned on the common kept set satisfy the ratio bound `e^ε` in
both directions, the largest hockey-stick value over all events and over the two orders of the inputs is the larger one of the two
lost masses. (If the kept sets are disjoint, the hypotheses `h` and `h'` are empty and the value is `1`.) -/
theorem trunc_pair_isGreatest {p p' : ι → ℝ} {N N' : Finset ι} {ε : ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hN : 0 < ∑ i ∈ N, p i) (hN' : 0 < ∑ i ∈ N', p' i)
    (h : ∀ i ∈ N ∩ N', p i * ∑ j ∈ N ∩ N', p' j ≤ Real.exp ε * (p' i * ∑ j ∈ N ∩ N', p j))
    (h' : ∀ i ∈ N ∩ N', p' i * ∑ j ∈ N ∩ N', p j ≤ Real.exp ε * (p i * ∑ j ∈ N ∩ N', p' j)) :
    IsGreatest
      ((Set.range fun S : Finset ι => ∑ i ∈ S, truncLaw p N i - Real.exp ε * ∑ i ∈ S, truncLaw p' N' i) ∪
        Set.range fun S : Finset ι => ∑ i ∈ S, truncLaw p' N' i - Real.exp ε * ∑ i ∈ S, truncLaw p N i)
      (max (lostMass p N N') (lostMass p' N' N)) := by
  constructor
  · rcases max_choice (lostMass p N N') (lostMass p' N' N) with hm | hm <;> rw [hm]
    · exact Or.inl ⟨N \ N', trunc_sub_lost_eq p p' N N' ε⟩
    · exact Or.inr ⟨N' \ N, trunc_sub_lost_eq p' p N' N ε⟩
  · rintro _ (⟨S, rfl⟩ | ⟨S, rfl⟩)
    · exact trunc_sub_le_max_lostMass hp hp' hN hN' h S
    · rw [max_comm]
      exact trunc_sub_le_max_lostMass hp' hp hN' hN (by rwa [inter_comm N' N]) S

/-! ### Lost mass for truncated softmax in the box -/

/-- The parameter `boxEps` increases with the number of items. -/
theorem boxEps_mono_card {V W : ℕ} (hV : 1 ≤ V) (hVW : V ≤ W) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    boxEps V a b ≤ boxEps W a b := by
  have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have h2 : (V : ℝ) ≤ W := by exact_mod_cast hVW
  have hA := Real.exp_pos a
  have hB := Real.exp_pos (a - 2 * b)
  have hBA : Real.exp (a - 2 * b) ≤ Real.exp a := Real.exp_le_exp.2 (by linarith)
  have p1 := mul_nonneg (sub_nonneg.2 h1) hA.le
  have p2 := mul_nonneg (sub_nonneg.2 h1) hB.le
  have p3 := mul_nonneg (sub_nonneg.2 (h1.trans h2)) hB.le
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hBA)]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem sum_softmax_pos (s : ι → ℝ) {N : Finset ι} (hN : N.Nonempty) : 0 < ∑ i ∈ N, softmax s i :=
  sum_pos (fun i _ => softmax_pos s i) hN

/-- Two softmax laws conditioned on a common set `C` satisfy pure differential privacy with the parameter `boxEps V a b` of the
full set of items. -/
theorem softmax_cond_le {a b ε : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') (hε : boxEps (Fintype.card ι) a b ≤ ε)
    (C : Finset ι) (i : ι) (hi : i ∈ C) :
    softmax s i * ∑ j ∈ C, softmax s' j ≤ Real.exp ε * (softmax s' i * ∑ j ∈ C, softmax s j) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 i)
  -- softmax on the items of `C` only
  have hC : BoxAdj a b (fun j : C => s j) (fun j : C => s' j) :=
    ⟨fun j => h.1 j, fun j => h.2.1 j, fun j => h.2.2 j⟩
  have h1 := softmax_le_of_boxAdj hC ⟨i, hi⟩
  have hcard : boxEps (Fintype.card C) a b ≤ ε := by
    rw [Fintype.card_coe]
    exact (boxEps_mono_card (card_pos.2 ⟨i, hi⟩) (card_le_univ C) a hb).trans hε
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hcard) (softmax_pos _ _).le)
  have e1 : ∑ j : C, Real.exp (s j) = ∑ j ∈ C, Real.exp (s j) := sum_coe_sort C fun j => Real.exp (s j)
  have e2 : ∑ j : C, Real.exp (s' j) = ∑ j ∈ C, Real.exp (s' j) := sum_coe_sort C fun j => Real.exp (s' j)
  have c1 : 0 < ∑ j ∈ C, Real.exp (s j) := sum_pos (fun j _ => Real.exp_pos _) ⟨i, hi⟩
  have c2 : 0 < ∑ j ∈ C, Real.exp (s' j) := sum_pos (fun j _ => Real.exp_pos _) ⟨i, hi⟩
  simp only [softmax] at h2 ⊢
  rw [e1, e2, ← mul_div_assoc, div_le_div_iff₀ c1 c2] at h2
  rw [← sum_div, ← sum_div, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc,
    mul_comm (∑ j, Real.exp (s' j)) (∑ j, Real.exp (s j))]
  exact div_le_div_of_nonneg_right (by rwa [mul_assoc] at h2) (by positivity)

/-- All hockey-stick values `P(S) - e^ε Q(S)` of softmax sampling with the truncation rule `N`: over all neighbouring score vectors
in the box and all events `S`. The least upper bound is the worst-case privacy profile `δ(ε)`. -/
def truncValues (N : (ι → ℝ) → Finset ι) (a b ε : ℝ) : Set ℝ :=
  {x | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset ι,
    x = ∑ i ∈ S, truncLaw (softmax s) (N s) i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') (N s') i}

/-- All lost masses of softmax sampling with the truncation rule `N`, over all neighbouring score vectors in the box. -/
def lostValues (N : (ι → ℝ) → Finset ι) (a b : ℝ) : Set ℝ :=
  {x | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ x = lostMass (softmax s) (N s) (N s')}

theorem lostValues_subset_truncValues (N : (ι → ℝ) → Finset ι) (a b ε : ℝ) :
    lostValues N a b ⊆ truncValues N a b ε := by
  rintro _ ⟨s, s', h, rfl⟩
  exact ⟨s, s', h, N s \ N s', (trunc_sub_lost_eq _ _ _ _ ε).symm⟩

/-- For `ε ≥ boxEps V a b`, each hockey-stick value is at most some lost mass. -/
theorem exists_lostValues_ge {N : (ι → ℝ) → Finset ι} (hN : ∀ s, (N s).Nonempty) {a b ε : ℝ}
    (hε : boxEps (Fintype.card ι) a b ≤ ε) {x : ℝ} (hx : x ∈ truncValues N a b ε) : ∃ y ∈ lostValues N a b, x ≤ y := by
  obtain ⟨s, s', h, S, rfl⟩ := hx
  have key := trunc_sub_le_max_lostMass (fun i => (softmax_pos s i).le) (fun i => (softmax_pos s' i).le)
    (sum_softmax_pos s (hN s)) (sum_softmax_pos s' (hN s')) (softmax_cond_le h hε _) S
  rcases le_max_iff.1 key with h1 | h1
  · exact ⟨_, ⟨s, s', h, rfl⟩, h1⟩
  · exact ⟨_, ⟨s', s, h.symm, rfl⟩, h1⟩

/-- **Separation by lost mass.** For each truncation rule with nonempty kept sets and each `ε ≥ boxEps V a b`: the worst-case
privacy profile `δ(ε)` is the least upper bound of the lost masses. -/
theorem truncValues_isLUB_iff {N : (ι → ℝ) → Finset ι} (hN : ∀ s, (N s).Nonempty) {a b ε : ℝ}
    (hε : boxEps (Fintype.card ι) a b ≤ ε) (δ : ℝ) :
    IsLUB (truncValues N a b ε) δ ↔ IsLUB (lostValues N a b) δ := by
  have h : upperBounds (truncValues N a b ε) = upperBounds (lostValues N a b) := by
    refine Set.Subset.antisymm (upperBounds_mono_set (lostValues_subset_truncValues N a b ε)) fun u hu x hx => ?_
    obtain ⟨y, hy, hxy⟩ := exists_lostValues_ge hN hε hx
    exact hxy.trans (hu hy)
  rw [IsLUB, IsLUB, h]

/-- The same statement for a value that is attained. -/
theorem truncValues_isGreatest_iff {N : (ι → ℝ) → Finset ι} (hN : ∀ s, (N s).Nonempty) {a b ε : ℝ}
    (hε : boxEps (Fintype.card ι) a b ≤ ε) (δ : ℝ) :
    IsGreatest (truncValues N a b ε) δ ↔ IsGreatest (lostValues N a b) δ := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := exists_lostValues_ge hN hε h.1
    have : y = δ := le_antisymm (h.2 (lostValues_subset_truncValues N a b ε hy)) hxy
    exact ⟨this ▸ hy, fun z hz => h.2 (lostValues_subset_truncValues N a b ε hz)⟩
  · intro h
    refine ⟨lostValues_subset_truncValues N a b ε h.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := exists_lostValues_ge hN hε hx
    exact hxy.trans (h.2 hy)

/-- For `b = 0` neighbouring inputs are equal, so no hockey-stick value is positive for `ε ≥ 0`. -/
theorem truncValues_le_zero_of_eq (N : (ι → ℝ) → Finset ι) {a ε : ℝ} (hε : 0 ≤ ε) {x : ℝ}
    (hx : x ∈ truncValues N a 0 ε) : x ≤ 0 := by
  obtain ⟨s, s', h, S, rfl⟩ := hx
  have hs : s = s' := funext fun i => sub_eq_zero.1 (abs_nonpos_iff.1 (h.2.2 i))
  subst hs
  have h0 : 0 ≤ ∑ i ∈ S, truncLaw (softmax s) (N s) i :=
    sum_nonneg fun i _ => truncLaw_nonneg (fun j => (softmax_pos s j).le) _ i
  linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp hε) h0]

/-- The lost mass of softmax, written with the weights `e^(s i)`. -/
theorem lostMass_softmax (s : ι → ℝ) (N N' : Finset ι) :
    lostMass (softmax s) N N' = (∑ i ∈ N \ N', Real.exp (s i)) / ∑ i ∈ N, Real.exp (s i) := by
  rcases (N \ N').eq_empty_or_nonempty with h | ⟨i, -⟩
  · simp [lostMass, h]
  · have hZ : 0 < ∑ j, Real.exp (s j) := sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_univ i⟩
    rw [lostMass, sum_truncLaw_of_subset _ sdiff_subset]
    simp only [softmax]
    rw [← sum_div, ← sum_div, div_div_div_cancel_right₀ hZ.ne']

/-! ### The min-p kept set -/

omit [DecidableEq ι] in
/-- The min-p kept set in scaled scores: the item `i` is kept if and only if `s i ≥ max_j s j - m`. Here `m = log (1 / p_min)`. -/
noncomputable def minPSet (s : ι → ℝ) (m : ℝ) : Finset ι := univ.filter fun i => ∀ j, s j - m ≤ s i

omit [DecidableEq ι] in
theorem mem_minPSet {s : ι → ℝ} {m : ℝ} {i : ι} : i ∈ minPSet s m ↔ ∀ j, s j - m ≤ s i := by
  simp [minPSet]

omit [DecidableEq ι] in
/-- The usual definition: the item `i` is kept if and only if its probability is at least `p_min` times each probability (so at
least `p_min` times the largest one). -/
theorem mem_minPSet_iff_prob {s : ι → ℝ} {q : ℝ} (hq : 0 < q) {i : ι} :
    i ∈ minPSet s (Real.log (1 / q)) ↔ ∀ j, q * softmax s j ≤ softmax s i := by
  rw [mem_minPSet]
  refine forall_congr' fun j => ?_
  have hZ : 0 < ∑ l, Real.exp (s l) := sum_pos (fun l _ => Real.exp_pos _) ⟨i, mem_univ i⟩
  rw [softmax, softmax, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ, ← Real.exp_le_exp, one_div, Real.log_inv,
    sub_neg_eq_add, Real.exp_add, Real.exp_log hq, mul_comm]

omit [DecidableEq ι] in
/-- An item with the largest score is kept. -/
theorem mem_minPSet_of_max {s : ι → ℝ} {m : ℝ} (hm : 0 ≤ m) {i : ι} (hi : ∀ j, s j ≤ s i) : i ∈ minPSet s m :=
  mem_minPSet.2 fun j => by linarith [hi j]

omit [DecidableEq ι] in
theorem minPSet_nonempty [Nonempty ι] (s : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) : (minPSet s m).Nonempty := by
  obtain ⟨i, hi⟩ := Finite.exists_max s
  exact ⟨i, mem_minPSet_of_max hm hi⟩

/-! ### No truncation -/

omit [DecidableEq ι] in
/-- For `a ≤ m` each item is kept, for all scores in the box. -/
theorem minPSet_eq_univ {a m : ℝ} (ham : a ≤ m) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ a) : minPSet s m = univ :=
  eq_univ_iff_forall.2 fun i => mem_minPSet.2 fun j => by linarith [(hs j).2, (hs i).1]

/-- **No truncation.** For at least two items and `0 ≤ a`: min-p keeps all items for all scores in the box if and only if
`a ≤ m`. -/
theorem minPSet_eq_univ_iff (hV : 2 ≤ Fintype.card ι) {a m : ℝ} (ha : 0 ≤ a) :
    (∀ s : ι → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ a) → minPSet s m = univ) ↔ a ≤ m := by
  refine ⟨fun h => ?_, fun ham s hs => minPSet_eq_univ ham hs⟩
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have h1 := h (fun i => if i = x then a else 0) fun i => by
    split_ifs <;> constructor <;> linarith
  have h2 := mem_minPSet.1 (h1 ▸ mem_univ y) x
  simp only [ite_true, ite_eq_right hxy.symm] at h2
  linarith

/-- For `a ≤ m` the min-p law is the softmax law. -/
theorem truncLaw_minPSet_of_le {a m : ℝ} (ham : a ≤ m) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ a) :
    truncLaw (softmax s) (minPSet s m) = softmax s := by
  funext i
  have : Nonempty ι := ⟨i⟩
  rw [minPSet_eq_univ ham hs, truncLaw, sum_softmax]
  simp

/-- For `a ≤ m` and `ε ≥ boxEps V a b` the worst-case value is `δ(ε) = 0`. -/
theorem minP_isGreatest_zero [Nonempty ι] {a b m ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ m)
    (hε : boxEps (Fintype.card ι) a b ≤ ε) : IsGreatest (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) 0 := by
  rw [truncValues_isGreatest_iff (fun s => minPSet_nonempty s (ha.trans ham)) hε]
  have key : ∀ s s' : ι → ℝ, BoxAdj a b s s' → lostMass (softmax s) (minPSet s m) (minPSet s' m) = 0 := by
    intro s s' h
    rw [lostMass, minPSet_eq_univ ham h.1, minPSet_eq_univ ham h.2.1, _root_.sdiff_self, bot_eq_empty, sum_empty]
  constructor
  · have h : BoxAdj a b (fun _ : ι => (0 : ℝ)) fun _ => 0 := ⟨fun _ => ⟨le_rfl, ha⟩, fun _ => ⟨le_rfl, ha⟩, fun _ => by simpa⟩
    exact ⟨_, _, h, (key _ _ h).symm⟩
  · rintro _ ⟨s, s', h, rfl⟩
    exact (key s s' h).le

/-! ### Complete failure -/

/-- The scores `c` on one item and `0` on the other items. For `c > m` min-p keeps this one item only. -/
private theorem minPSet_single {c m : ℝ} (hm : 0 ≤ m) (hc : m < c) (x : ι) :
    minPSet (fun i => if i = x then c else 0) m = {x} := by
  ext i
  rw [mem_minPSet, mem_singleton]
  constructor
  · intro h
    by_contra hi
    have := h x
    simp only [ite_true, ite_eq_right hi] at this
    linarith
  · rintro rfl j
    simp only [ite_true]
    split_ifs <;> linarith

/-- For `m < min a b` there are two neighbouring inputs with disjoint kept sets. -/
theorem exists_disjoint_minPSet (hV : 2 ≤ Fintype.card ι) {a b m : ℝ} (hm : 0 ≤ m) (h : m < min a b) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ Disjoint (minPSet s m) (minPSet s' m) := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hca := min_le_left a b
  have hcb := min_le_right a b
  have hbox : ∀ z i : ι, 0 ≤ (if i = z then min a b else 0) ∧ (if i = z then min a b else 0) ≤ min a b := by
    intro z i
    split_ifs <;> constructor <;> linarith
  refine ⟨fun i => if i = x then min a b else 0, fun i => if i = y then min a b else 0,
    ⟨fun i => ⟨(hbox x i).1, (hbox x i).2.trans hca⟩, fun i => ⟨(hbox y i).1, (hbox y i).2.trans hca⟩,
      fun i => abs_le.2 ⟨?_, ?_⟩⟩, ?_⟩
  · linarith [(hbox x i).1, (hbox y i).2]
  · linarith [(hbox x i).2, (hbox y i).1]
  · rw [minPSet_single hm h, minPSet_single hm h]
    exact disjoint_singleton.2 hxy

/-- **The failure threshold.** For at least two items and `m ≥ 0` (that is, `p_min ≤ 1`): two neighbouring inputs with disjoint
kept sets exist if and only if `m < min a b`. At `m = min a b` the kept sets always have a common item. -/
theorem exists_disjoint_minPSet_iff (hV : 2 ≤ Fintype.card ι) {a b m : ℝ} (hm : 0 ≤ m) :
    (∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ Disjoint (minPSet s m) (minPSet s' m)) ↔ m < min a b := by
  refine ⟨?_, exists_disjoint_minPSet hV hm⟩
  rintro ⟨s, s', h, hd⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, hx⟩ := Finite.exists_max s
  obtain ⟨y, hy⟩ := Finite.exists_max s'
  -- the best item of each input is not kept by the other input
  have h1 : s y < s x - m := by
    by_contra hcon
    refine disjoint_left.1 hd (mem_minPSet.2 fun j => ?_) (mem_minPSet_of_max hm hy)
    linarith [hx j]
  have h2 : s' x < s' y - m := by
    by_contra hcon
    refine disjoint_left.1 hd (mem_minPSet_of_max hm hx) (mem_minPSet.2 fun j => ?_)
    linarith [hy j]
  refine lt_min ?_ ?_
  · linarith [(h.1 x).2, (h.1 y).1]
  · linarith [(abs_le.1 (h.2.2 x)).2, (abs_le.1 (h.2.2 y)).1]

/-- **Complete failure.** For `m < min a b` the worst-case value is `δ(ε) = 1`, for each real `ε`, and it is attained. -/
theorem minP_isGreatest_one (hV : 2 ≤ Fintype.card ι) {a b m : ℝ} (hm : 0 ≤ m) (h : m < min a b) (ε : ℝ) :
    IsGreatest (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hpos : ∀ s : ι → ℝ, 0 < ∑ i ∈ minPSet s m, softmax s i := fun s => sum_softmax_pos s (minPSet_nonempty s hm)
  constructor
  · obtain ⟨s, s', hs, hd⟩ := exists_disjoint_minPSet hV hm h
    exact ⟨s, s', hs, minPSet s m, (trunc_profile_eq_one_of_disjoint hd (hpos s) ε).symm⟩
  · rintro _ ⟨s, s', -, S, rfl⟩
    have h0 := truncLaw_nonneg (fun i => (softmax_pos s i).le) (minPSet s m)
    have h1 : ∑ i ∈ S, truncLaw (softmax s) (minPSet s m) i ≤ 1 := by
      rw [← sum_truncLaw (hpos s), sum_subset (subset_univ (minPSet s m)) fun i _ hi => by simp [truncLaw, hi]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => h0 i
    have h2 : 0 ≤ ∑ i ∈ S, truncLaw (softmax s') (minPSet s' m) i :=
      sum_nonneg fun i _ => truncLaw_nonneg (fun i => (softmax_pos s' i).le) _ i
    linarith [mul_nonneg (Real.exp_pos ε).le h2]

/-! ### The exact value between the two regimes -/

/-- The least upper bound of the odds of the lost items (between the two regimes): `X = (V - 1) e^(2 b - m)`, that is,
`(V - 1) p_min e^(2 b)`. -/
noncomputable def minPOdds (V : ℕ) (m b : ℝ) : ℝ := ((V : ℝ) - 1) * Real.exp (2 * b - m)

/-- The corresponding least upper bound `X / (1 + X)` of the lost mass of min-p sampling. -/
noncomputable def minPDelta (V : ℕ) (m b : ℝ) : ℝ := minPOdds V m b / (1 + minPOdds V m b)

theorem minPOdds_pos {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) : 0 < minPOdds V m b := by
  have : (2 : ℝ) ≤ V := by exact_mod_cast hV
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem minPDelta_pos {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) : 0 < minPDelta V m b := by
  have := minPOdds_pos hV m b
  exact div_pos this (by linarith)

theorem minPDelta_lt_one {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) : minPDelta V m b < 1 := by
  have := minPOdds_pos hV m b
  rw [minPDelta, div_lt_one (by linarith)]
  linarith

/-- The value in terms of `p_min = q`. -/
theorem minPDelta_log (V : ℕ) {q : ℝ} (hq : 0 < q) (b : ℝ) :
    minPDelta V (Real.log (1 / q)) b =
      ((V : ℝ) - 1) * q * Real.exp (2 * b) / (1 + ((V : ℝ) - 1) * q * Real.exp (2 * b)) := by
  have h : minPOdds V (Real.log (1 / q)) b = ((V : ℝ) - 1) * q * Real.exp (2 * b) := by
    rw [minPOdds, one_div, Real.log_inv, sub_neg_eq_add, Real.exp_add, Real.exp_log hq]
    ring
  rw [minPDelta, h]

/-- The worst-case value is at most `t` if and only if the odds `X` are at most `t / (1 - t)`. -/
theorem minPDelta_le_iff {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) {t : ℝ} (ht : t < 1) :
    minPDelta V m b ≤ t ↔ ((V : ℝ) - 1) * Real.exp (2 * b - m) ≤ t / (1 - t) := by
  have := minPOdds_pos hV m b
  rw [minPDelta, div_le_iff₀ (by linarith), ← minPOdds, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `b ≤ m` some item `z` is kept by both inputs, and each lost item has a score less than `s z + 2 b - m`. -/
theorem exists_common_minPSet [Nonempty ι] {a b m : ℝ} (hbm : b ≤ m) {s s' : ι → ℝ} (h : BoxAdj a b s s') :
    ∃ z ∈ minPSet s m ∩ minPSet s' m, ∀ i ∈ minPSet s m \ minPSet s' m, s i < s z + (2 * b - m) := by
  obtain ⟨x, hx⟩ := Finite.exists_max s
  obtain ⟨y, hy⟩ := Finite.exists_max s'
  have hm : 0 ≤ m := ((abs_nonneg _).trans (h.2.2 x)).trans hbm
  have hlost : ∀ i ∉ minPSet s' m, s' i < s' y - m := by
    intro i hi
    by_contra hcon
    exact hi (mem_minPSet.2 fun j => by linarith [hy j])
  have ab := fun i => abs_le.1 (h.2.2 i)
  by_cases hyN : y ∈ minPSet s m
  · refine ⟨y, mem_inter.2 ⟨hyN, mem_minPSet_of_max hm hy⟩, fun i hi => ?_⟩
    linarith [hlost i (mem_sdiff.1 hi).2, (ab i).2, (ab y).1]
  · have hyx : s y < s x - m := by
      by_contra hcon
      exact hyN (mem_minPSet.2 fun j => by linarith [hx j])
    refine ⟨x, mem_inter.2 ⟨mem_minPSet_of_max hm hx, mem_minPSet.2 fun j => ?_⟩, fun i hi => ?_⟩
    · linarith [hy j, (ab y).1, (ab x).2]
    · linarith [hlost i (mem_sdiff.1 hi).2, (ab i).2, (ab y).1]

/-- **The upper bound for the lost mass.** For `b ≤ m` each lost mass is less than `X / (1 + X)`. -/
theorem lostMass_minP_lt (hV : 2 ≤ Fintype.card ι) {a b m : ℝ} (hbm : b ≤ m) {s s' : ι → ℝ} (h : BoxAdj a b s s') :
    lostMass (softmax s) (minPSet s m) (minPSet s' m) < minPDelta (Fintype.card ι) m b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨z, hz, hlt⟩ := exists_common_minPSet hbm h
  obtain ⟨hzN, hzN'⟩ := mem_inter.1 hz
  have hX := minPOdds_pos hV m b
  have hzL : z ∉ minPSet s m \ minPSet s' m := fun hc => (mem_sdiff.1 hc).2 hzN'
  -- the kept weight is at least the lost weight and the weight of `z`
  have hN : ∑ i ∈ minPSet s m \ minPSet s' m, Real.exp (s i) + Real.exp (s z) ≤ ∑ i ∈ minPSet s m, Real.exp (s i) := by
    rw [add_comm]
    refine (sum_insert (f := fun i => Real.exp (s i)) hzL).symm.trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (insert_subset hzN sdiff_subset) fun i _ _ => (Real.exp_pos _).le
  -- the lost weight is less than `X` times the weight of `z`
  have hL : ∑ i ∈ minPSet s m \ minPSet s' m, Real.exp (s i) < minPOdds (Fintype.card ι) m b * Real.exp (s z) := by
    rcases (minPSet s m \ minPSet s' m).eq_empty_or_nonempty with h0 | h0
    · rw [h0, sum_empty]
      positivity
    · have hcard : ((minPSet s m \ minPSet s' m).card : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
        have h1 := card_le_card (subset_univ (insert z (minPSet s m \ minPSet s' m)))
        rw [card_insert_of_notMem hzL, card_univ] at h1
        rw [le_sub_iff_add_le]
        exact_mod_cast h1
      calc _ < ∑ _i ∈ minPSet s m \ minPSet s' m, Real.exp (s z + (2 * b - m)) :=
            sum_lt_sum_of_nonempty h0 fun i hi => Real.exp_lt_exp.2 (hlt i hi)
        _ = (minPSet s m \ minPSet s' m).card * Real.exp (s z + (2 * b - m)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (s z + (2 * b - m)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ = _ := by rw [minPOdds, Real.exp_add]; ring
  have hL0 : 0 ≤ ∑ i ∈ minPSet s m \ minPSet s' m, Real.exp (s i) := sum_nonneg fun i _ => (Real.exp_pos _).le
  have hz0 := Real.exp_pos (s z)
  rw [lostMass_softmax, minPDelta, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hN hX.le]

/-- **The value is not attained.** For `b ≤ m` and `ε ≥ boxEps V a b`, each hockey-stick value is less than `X / (1 + X)`. -/
theorem minP_lt (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hb : 0 ≤ b) (hbm : b ≤ m)
    (hε : boxEps (Fintype.card ι) a b ≤ ε) {x : ℝ} (hx : x ∈ truncValues (fun s : ι → ℝ => minPSet s m) a b ε) :
    x < minPDelta (Fintype.card ι) m b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨_, ⟨s, s', h, rfl⟩, hxy⟩ := exists_lostValues_ge (fun s => minPSet_nonempty s (hb.trans hbm)) hε hx
  exact hxy.trans_lt (lostMass_minP_lt hV hbm h)

/-- **The witness.** For `b ≤ m` and `0 < η < min (a - m) (2 b)`, one input has the scores `a - b` on `i₀` and `a - m + b - η` on the
other items; the other input has `a` on `i₀` and `a - m - η` on the other items. The first input keeps all items, the second keeps
only `i₀`. The lost odds are `X e^(-η)`. -/
theorem exists_lostMass_minP_eq {a b m η : ℝ} (hbm : b ≤ m) (hη : 0 < η) (hη1 : η < a - m) (hη2 : η < 2 * b) (i₀ : ι) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ minPSet s m = univ ∧ minPSet s' m = {i₀} ∧
      lostMass (softmax s) (minPSet s m) (minPSet s' m) =
        minPOdds (Fintype.card ι) m b * Real.exp (-η) / (1 + minPOdds (Fintype.card ι) m b * Real.exp (-η)) := by
  have h1 : minPSet (fun i => if i = i₀ then a - b else a - m + b - η) m = univ := by
    refine eq_univ_iff_forall.2 fun i => mem_minPSet.2 fun j => ?_
    split_ifs <;> linarith
  have h2 : minPSet (fun i => if i = i₀ then a else a - m - η) m = {i₀} := by
    ext i
    rw [mem_minPSet, mem_singleton]
    constructor
    · intro h
      by_contra hi
      have := h i₀
      simp only [ite_true, ite_eq_right hi] at this
      linarith
    · rintro rfl j
      simp only [ite_true]
      split_ifs <;> linarith
  refine ⟨_, _, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, h1, h2, ?_⟩
  · split_ifs <;> constructor <;> linarith
  · split_ifs <;> constructor <;> linarith
  · split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hV : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
    have hV' : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hV)
    have hL : ∑ i ∈ univ \ {i₀}, Real.exp (if i = i₀ then a - b else a - m + b - η) =
        minPOdds (Fintype.card ι) m b * Real.exp (-η) * Real.exp (a - b) := by
      have e : Real.exp (a - m + b - η) = Real.exp (2 * b - m) * Real.exp (-η) * Real.exp (a - b) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [sum_congr rfl fun i hi => by rw [ite_eq_right (by simpa using hi)], sum_const, nsmul_eq_mul, card_sdiff_of_subset
        (subset_univ _), card_univ, card_singleton, Nat.cast_sub hV, Nat.cast_one, e, minPOdds]
      ring
    have hX : 0 ≤ minPOdds (Fintype.card ι) m b * Real.exp (-η) :=
      mul_nonneg (mul_nonneg hV' (Real.exp_pos _).le) (Real.exp_pos _).le
    have hc := Real.exp_pos (a - b)
    rw [lostMass_softmax, h1, h2, ← sum_sdiff (subset_univ {i₀}), hL, sum_singleton, ite_eq_left rfl,
      ← mul_div_mul_right _ (1 + minPOdds (Fintype.card ι) m b * Real.exp (-η)) hc.ne']
    congr 1
    ring

/-- **The exact worst-case value of min-p sampling.** For at least two items, `0 < b ≤ m < a` and `ε ≥ boxEps V a b`: the worst-case
privacy profile is `δ(ε) = X / (1 + X)` with `X = (V - 1) e^(2 b - m)`. -/
theorem minP_isLUB (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hma : m < a)
    (hε : boxEps (Fintype.card ι) a b ≤ ε) :
    IsLUB (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) (minPDelta (Fintype.card ι) m b) := by
  refine ⟨fun x hx => (minP_lt hV hb.le hbm hε hx).le, fun u hu => ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := this
  have hX := minPOdds_pos hV m b
  -- let `η` go to `0` in the witness
  have hcont : Continuous fun η : ℝ =>
      minPOdds (Fintype.card ι) m b * Real.exp (-η) / (1 + minPOdds (Fintype.card ι) m b * Real.exp (-η)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun η => ?_
    positivity
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [neg_zero, Real.exp_zero, mul_one] at hlim
  refine le_of_tendsto hlim ?_
  have hmin : 0 < min (a - m) (2 * b) := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hmin] with η hη
  obtain ⟨s, s', h, -, -, he⟩ := exists_lostMass_minP_eq hbm hη.1 (hη.2.trans_le (min_le_left _ _))
    (hη.2.trans_le (min_le_right _ _)) i₀
  rw [← he]
  exact hu (lostValues_subset_truncValues _ a b ε ⟨s, s', h, rfl⟩)

/-- **When the worst-case value is `1`.** For at least two items, `0 < b ≤ a`, `m ≥ 0` and `ε ≥ boxEps V a b`: the worst-case value
is `δ(ε) = 1` if and only if `m < min a b`. -/
theorem minP_isLUB_one_iff (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hb : 0 < b) (hba : b ≤ a) (hm : 0 ≤ m)
    (hε : boxEps (Fintype.card ι) a b ≤ ε) :
    IsLUB (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) 1 ↔ m < min a b := by
  refine ⟨fun h => ?_, fun h => (minP_isGreatest_one hV hm h ε).isLUB⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  by_contra hcon
  rw [min_eq_right hba, not_lt] at hcon
  rcases le_or_gt a m with ham | hma
  · exact one_ne_zero (h.unique (minP_isGreatest_zero (hb.le.trans hba) hb.le ham hε).isLUB)
  · exact (minPDelta_lt_one hV m b).ne' (h.unique (minP_isLUB hV hb hcon hma hε))

/-! ### Numeric examples: `p_min = 0.1` and `b = 0.05` -/

private theorem exp_tenth_bounds : 1.105 ≤ Real.exp (2 * (1 / 20)) ∧ Real.exp (2 * (1 / 20)) ≤ 1.1052 := by
  constructor
  · have := Real.quadratic_le_exp_of_nonneg (x := 2 * (1 / 20)) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := Real.exp_bound' (x := 2 * (1 / 20)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢
    linarith

private theorem log_ten_ge : (1 / 20 : ℝ) ≤ Real.log (1 / (1 / 10)) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp (1 / 20) ≤ Real.exp (2 * (1 / 20)) := Real.exp_le_exp.2 (by norm_num)
  linarith [exp_tenth_bounds.2]

/-- **Example, large vocabulary.** For `V = 50000`, `p_min = 0.1`, `b = 0.05`, each `a > log 10` and each `ε ≥ boxEps V a b`: the
worst-case value `δ(ε)` is between `0.9998` and `0.99982`. -/
theorem minP_example_large (hV : Fintype.card ι = 50000) {a ε : ℝ} (ha : Real.log (1 / (1 / 10)) < a)
    (hε : boxEps (Fintype.card ι) a (1 / 20) ≤ ε) :
    ∃ δ, IsLUB (truncValues (fun s : ι → ℝ => minPSet s (Real.log (1 / (1 / 10)))) a (1 / 20) ε) δ ∧
      0.9998 < δ ∧ δ < 0.99982 := by
  refine ⟨_, minP_isLUB (by omega) (by norm_num) log_ten_ge ha hε, ?_⟩
  obtain ⟨h1, h2⟩ := exp_tenth_bounds
  rw [hV, minPDelta_log _ (by norm_num)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **Example, two items.** For `V = 2`, `p_min = 0.1`, `b = 0.05`, each `a > log 10` and each `ε ≥ boxEps V a b`: the worst-case value
`δ(ε)` is between `0.0995` and `0.0996`. -/
theorem minP_example_two (hV : Fintype.card ι = 2) {a ε : ℝ} (ha : Real.log (1 / (1 / 10)) < a)
    (hε : boxEps (Fintype.card ι) a (1 / 20) ≤ ε) :
    ∃ δ, IsLUB (truncValues (fun s : ι → ℝ => minPSet s (Real.log (1 / (1 / 10)))) a (1 / 20) ε) δ ∧
      0.0995 < δ ∧ δ < 0.0996 := by
  refine ⟨_, minP_isLUB (by omega) (by norm_num) log_ten_ge ha hε, ?_⟩
  obtain ⟨h1, h2⟩ := exp_tenth_bounds
  rw [hV, minPDelta_log _ (by norm_num)]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

end DPLean
