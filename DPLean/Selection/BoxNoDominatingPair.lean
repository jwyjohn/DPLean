import DPLean.Selection.BoxSoftmax
import DPLean.OneDirection.Dominate
import DPLean.PostTraining.LabelDPPrintedBound

/-!
# Softmax sampling from clipped scores: is there one worst pair of inputs?

## The setting

A decoder samples one token from `V` candidates by softmax sampling. The scaled scores are in `[0, a]`, and two neighbouring inputs
change each score by at most `b`, with `0 < b ≤ a`. This is the model `BoxAdj a b s s'` of `DPLean.Selection.BoxSoftmax`. For two
laws `P` and `Q` and a multiplier `c > 0`, the hockey-stick divergence is `H_c(P, Q) = ∑ i, max (P i - c * Q i) 0`
(`finHockeyStick`). For each real `ε`, set `c = e^ε`. Then `H_c(P, Q)` is the smallest nonnegative `δ` in the directional inequality
`P(S) ≤ c Q(S) + δ` for all events `S`. The case `c ≥ 1` is `ε ≥ 0`, and the case `c < 1` is `ε < 0`.

An ordered neighbouring pair `(s, s')` in the box is an *internal dominating pair* (`IsBoxDominatingPair`) if, for each ordered
neighbouring pair `(t, t')` in the box and each `c > 0`, the divergence of the laws of `(t, t')` is at most the divergence of the
laws of `(s, s')`. This definition uses all multipliers `c > 0`, so it uses both signs of `ε`.

## The results

* `exists_isBoxDominatingPair_iff`: for `V ≥ 2` and `0 < b ≤ a`, an internal dominating pair exists if and only if `V = 2` and
  `a = b`.
* `not_isBoxDominatingPair_of_three_le`: for `V ≥ 3` no pair is an internal dominating pair.
* `not_isBoxDominatingPair_of_lt`: for `V ≥ 2` and `b < a` no pair is an internal dominating pair.
* `isBoxDominatingPair_iff`: for `V = 2` and `a = b`, the internal dominating pairs are exactly the two pairs in which one item
  goes from the score `b` to `0` and the other item goes from `0` to `b`.
* `scores_of_softmax_eq`: the equality conditions of the bound `softmax_le_of_boxAdj`. If the probability of the item `i` changes by
  the largest possible factor `exp (boxEps V a b)`, then the item `i` goes from `b` to `0`, and each other item goes from `a - b`
  to `a`.
* `finHockeyStick_le_of_ratio`: for `M > 1`, each pair of normalized laws with `p i ≤ M q i` and `q i ≤ M p i` has a divergence that is
  at most that of binary randomized response with the odds `M`.
* `finHockeyStick_eq_sum`, `le_finHockeyStick`: the divergence is the largest value of `P(S) - c Q(S)`, and an event attains it.
  `hockeyStick_itemLaw` and `isBoxDominatingPair_iff_dominates`: the definitions agree with `hockeyStick` and `Dominates` of
  `DPLean.OneDirection`, which are for general measures and for each real `ε`.
* `exists_dominating_of_one_le_three`: if only `ε ≥ 0` (multipliers `c ≥ 1`) is considered, the answer is different. For `V = 3` and
  `a = b = log 2` one pair in the box has the largest divergence at each `c ≥ 1`, but it is not an internal dominating pair.

The meaning. Take the full class of ordered neighbouring score vectors with `V ≥ 2` and `0 < b ≤ a`. A single pair attains the
directional profile at every real `ε` exactly when `V = 2` and `a = b`. This classification includes negative `ε`. If only `ε ≥ 0` is
considered, a single pair can be sufficient in other boxes: the last theorem proves this for one box with three items. We do not have
a classification for `ε ≥ 0`. A particular decoder may realize a smaller class of score pairs through its prompts. The theorems do not
say that such a smaller class has no dominating pair.

## The proof

A dominating pair must reach the largest likelihood ratio `M = exp (boxEps V a b)`. If all its ratios are at most a number
`c < M`, its divergence at `c` is zero, but the pair that attains `M` has a positive divergence at `c`. The identity
`H_c(P, Q) = 1 - c + c H_{1/c}(Q, P)` gives the same condition for the reverse direction. The equality conditions then fix all
scores two times. The forward direction needs one item `i` with `b → 0` and all other items with `a - b → a`. The reverse direction
needs one item `k` with `0 → b` and all other items with `a → a - b`. The items `i` and `k` are different. The item `k` gives
`a - b = 0`. A third item would give `a - b = a`, which is impossible for `b > 0`.

For `V = 2` and `a = b` the pair that exchanges the scores `b` and `0` is randomized response with the odds `e^b`, and each pair in the
box has its ratios in `[e^(-b), e^b]`. For `M > 1`, each pair of normalized laws with `p i ≤ M q i` and `q i ≤ M p i` is a common
stochastic post-processing of binary randomized response with the odds `M`. The two rows of the post-processing map are
`(M p i - q i) / (M - 1)` and `(M q i - p i) / (M - 1)`. So the divergence is not larger than that of randomized response.

For `V = 3`, `a = b = log 2` and `c ≥ 1`, each probability in the box is in `[1/5, 1/2]`. An event with one item has an advantage of at
most `1/2 - c/5`. An event with two items has at most `4/5 - c/2`, which is not larger. The full event has at most zero. The pair
`(log 2, 0, 0)`, `(0, log 2, log 2)` has the laws `(1/2, 1/4, 1/4)` and `(1/5, 2/5, 2/5)`, and it reaches `max (1/2 - c/5) 0`.

## Limits

* The theorem is about one sampled token. It is not about the joint law of several tokens.
* The classification assumes `V ≥ 2` and quantifies over every `c > 0`. Outside the exception `V = 2`, `a = b`, no pair in the box
  dominates the full box class at every `c > 0`. A dominating pair of laws that is not a pair of softmax laws in the box remains
  possible.
* For `V = 1` the output is constant, and each neighbouring pair in the box is a dominating pair. This remark is not a theorem of this
  file.

## Earlier work

The verdict is FOLLOWS EASILY. The audit report `reviews/codex_scan9_lean_audit_c3.md` names these sources.

* Appendix A.1 of arXiv 2610.17249v1 (12 October 2026) uses the two directional endpoints of the privacy loss to exclude a dominating
  experiment inside the unrestricted bounded-range class. The classification follows easily from this argument and the sharp
  likelihood-ratio bound for softmax in the finite box (`DPLean.Selection.BoxSoftmax`).
* Section 3.1 of arXiv 1909.13830 has precedents for the comparison with randomized response.

We did not find an earlier explicit statement of the exact exception `V = 2`, `a = b` for the finite box in the sources that we examined.
The mathematics of the classification was also checked in the referee report `reviews/codex_scan8_infer_check.md`, Section 11.

A numerical check with a working script that is not in the repository enumerated the neighbouring ordered pairs on seven score grids
with `V = 2` or `V = 3`. It compared seven positive multipliers on each grid. On each of the two grids with `V = 2` and `a = b`, exactly
two pairs had the largest divergence at all tested multipliers. On the other five grids no pair did. The check used finitely many
multipliers. The Lean classification covers every `c > 0`.
-/

open Finset

namespace DPLean

/-! ### The hockey-stick divergence of two laws on a finite set -/

section FinHockeyStick

variable {ι : Type*} [Fintype ι]

/-- The hockey-stick divergence of two laws on a finite set, with the multiplier `c`: `∑ i, max (p i - c * q i) 0`. -/
noncomputable def finHockeyStick (c : ℝ) (p q : ι → ℝ) : ℝ := ∑ i, max (p i - c * q i) 0

/-- Each event gives a value that is at most the divergence. -/
theorem le_finHockeyStick (c : ℝ) (p q : ι → ℝ) (S : Finset ι) :
    ∑ i ∈ S, p i - c * ∑ i ∈ S, q i ≤ finHockeyStick c p q := by
  rw [mul_sum, ← sum_sub_distrib]
  exact (sum_le_sum fun i _ => le_max_left _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => le_max_right _ _)

/-- The event `{i | c * q i < p i}` attains the divergence. -/
theorem finHockeyStick_eq_sum (c : ℝ) (p q : ι → ℝ) :
    finHockeyStick c p q = ∑ i with c * q i < p i, p i - c * ∑ i with c * q i < p i, q i := by
  rw [mul_sum, ← sum_sub_distrib, sum_filter, finHockeyStick]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- Exchange of the two laws: `H_c(P, Q) = 1 - c + c H_{1/c}(Q, P)`. -/
theorem finHockeyStick_swap {c : ℝ} (hc : 0 < c) {p q : ι → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    finHockeyStick c p q = 1 - c + c * finHockeyStick c⁻¹ q p := by
  have h : ∀ i, max (p i - c * q i) 0 = p i - c * q i + c * max (q i - c⁻¹ * p i) 0 := fun i => by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hc.ne']
    rcases le_total (p i) (c * q i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  simp only [finHockeyStick, h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hq, mul_one]

/-- **Comparison with randomized response.** Let `M > 1`. If two normalized laws satisfy `p i ≤ M q i` and `q i ≤ M p i` for each `i`,
then the divergence is at most that of the laws `(M / (M + 1), 1 / (M + 1))` and `(1 / (M + 1), M / (M + 1))`. -/
theorem finHockeyStick_le_of_ratio {M : ℝ} (hM : 1 < M) {p q : ι → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h1 : ∀ i, p i ≤ M * q i) (h2 : ∀ i, q i ≤ M * p i) (c : ℝ) :
    finHockeyStick c p q ≤ max (M / (M + 1) - c * (1 / (M + 1))) 0 + max (1 / (M + 1) - c * (M / (M + 1))) 0 := by
  have hM1 : 0 < M + 1 := by linarith
  have hD : 0 < M - 1 := by linarith
  set A := max (M / (M + 1) - c * (1 / (M + 1))) 0
  set B := max (1 / (M + 1) - c * (M / (M + 1))) 0
  -- common post-processing of randomized response: its map has the rows `u i = (M p i - q i) / (M - 1)` and
  -- `v i = (M q i - p i) / (M - 1)`; each row is nonnegative and has the sum one over `i`
  have key : ∀ i, max (p i - c * q i) 0 ≤ (M * p i - q i) / (M - 1) * A + (M * q i - p i) / (M - 1) * B := fun i => by
    have hu : 0 ≤ (M * p i - q i) / (M - 1) := div_nonneg (by linarith [h2 i]) hD.le
    have hv : 0 ≤ (M * q i - p i) / (M - 1) := div_nonneg (by linarith [h1 i]) hD.le
    refine max_le ?_ (add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _)))
    calc p i - c * q i = (M * p i - q i) / (M - 1) * (M / (M + 1) - c * (1 / (M + 1))) +
          (M * q i - p i) / (M - 1) * (1 / (M + 1) - c * (M / (M + 1))) := by
          field_simp
          ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)
  refine (sum_le_sum fun i _ => key i).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← sum_div, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hp, hq, mul_one, div_self hD.ne', one_mul, one_mul]

open MeasureTheory in
/-- The finite sum is the hockey-stick divergence of the two laws as measures. -/
theorem hockeyStick_itemLaw [MeasurableSpace ι] [MeasurableSingletonClass ι] (ε : ℝ) {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    hockeyStick ε (PrintedLabelDP.itemLaw p) (PrintedLabelDP.itemLaw q) =
      ENNReal.ofReal (finHockeyStick (Real.exp ε) p q) := by
  classical
  have hval : ∀ (r : ι → ℝ), (∀ i, 0 ≤ r i) → ∀ S : Finset ι,
      PrintedLabelDP.itemLaw r (S : Set ι) = ENNReal.ofReal (∑ i ∈ S, r i) := fun r hr S => by
    rw [← sum_measure_singleton, ENNReal.ofReal_sum_of_nonneg fun i _ => hr i]
    exact sum_congr rfl fun i _ => PrintedLabelDP.itemLaw_singleton r i
  have hterm : ∀ S : Finset ι, PrintedLabelDP.itemLaw p (S : Set ι) -
      ENNReal.ofReal (Real.exp ε) * PrintedLabelDP.itemLaw q (S : Set ι) =
      ENNReal.ofReal (∑ i ∈ S, p i - Real.exp ε * ∑ i ∈ S, q i) := fun S => by
    have h0 : 0 ≤ ∑ i ∈ S, q i := sum_nonneg fun i _ => hq i
    rw [hval p hp, hval q hq, ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
      ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos ε).le h0)]
  refine le_antisymm (iSup₂_le fun S _ => ?_) ?_
  · rw [← Set.coe_toFinset S, hterm]
    exact ENNReal.ofReal_le_ofReal (le_finHockeyStick _ _ _ _)
  · rw [finHockeyStick_eq_sum, ← hterm]
    exact le_iSup₂_of_le _ (Finset.measurableSet _) le_rfl

end FinHockeyStick

/-! ### Internal dominating pairs -/

variable {ι : Type*} [Fintype ι]

/-- `(s, s')` is an **internal dominating pair**: it is a neighbouring pair in the box, and for each neighbouring pair `(t, t')` in
the box and each multiplier `c > 0`, the divergence of the softmax laws of `(t, t')` is at most that of `(s, s')`. -/
def IsBoxDominatingPair (a b : ℝ) (s s' : ι → ℝ) : Prop :=
  BoxAdj a b s s' ∧ ∀ t t' : ι → ℝ, BoxAdj a b t t' → ∀ c : ℝ, 0 < c →
    finHockeyStick c (softmax t) (softmax t') ≤ finHockeyStick c (softmax s) (softmax s')

/-- The definition agrees with `Dominates`, the definition of the library for general measures. -/
theorem isBoxDominatingPair_iff_dominates [MeasurableSpace ι] [MeasurableSingletonClass ι] {a b : ℝ} {s s' : ι → ℝ} :
    IsBoxDominatingPair a b s s' ↔ BoxAdj a b s s' ∧ ∀ t t' : ι → ℝ, BoxAdj a b t t' →
      Dominates (PrintedLabelDP.itemLaw (softmax s)) (PrintedLabelDP.itemLaw (softmax s'))
        (PrintedLabelDP.itemLaw (softmax t)) (PrintedLabelDP.itemLaw (softmax t')) := by
  have h0 : ∀ (u : ι → ℝ) (i : ι), 0 ≤ softmax u i := fun u i => (softmax_pos u i).le
  have hH : ∀ (c : ℝ) (u u' : ι → ℝ), 0 ≤ finHockeyStick c (softmax u) (softmax u') :=
    fun c u u' => sum_nonneg fun i _ => le_max_right _ _
  refine and_congr_right fun _ => forall₃_congr fun t t' _ => ?_
  simp only [Dominates, hockeyStick_itemLaw _ (h0 _) (h0 _), ENNReal.ofReal_le_ofReal_iff (hH _ _ _)]
  refine ⟨fun h ε => h _ (Real.exp_pos ε), fun h c hc => ?_⟩
  simpa only [Real.exp_log hc] using h (Real.log c)

/-- The reverse of an internal dominating pair is an internal dominating pair. -/
theorem IsBoxDominatingPair.symm [Nonempty ι] {a b : ℝ} {s s' : ι → ℝ} (h : IsBoxDominatingPair a b s s') :
    IsBoxDominatingPair a b s' s := by
  refine ⟨h.1.symm, fun t t' ht c hc => ?_⟩
  rw [finHockeyStick_swap hc (sum_softmax t) (sum_softmax t'), finHockeyStick_swap hc (sum_softmax s') (sum_softmax s)]
  have := mul_le_mul_of_nonneg_left (h.2 t' t ht.symm c⁻¹ (inv_pos.2 hc)) hc.le
  linarith

variable [DecidableEq ι]

/-- An internal dominating pair reaches the largest likelihood ratio in the box. -/
theorem IsBoxDominatingPair.exists_softmax_eq [Nonempty ι] {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {s s' : ι → ℝ}
    (h : IsBoxDominatingPair a b s s') :
    ∃ i, softmax s i = Real.exp (boxEps (Fintype.card ι) a b) * softmax s' i := by
  by_contra hne
  push Not at hne
  set M := Real.exp (boxEps (Fintype.card ι) a b)
  have hlt : ∀ i, softmax s i / softmax s' i < M := fun i => by
    rw [div_lt_iff₀ (softmax_pos s' i)]
    exact lt_of_le_of_ne (softmax_le_of_boxAdj h.1 i) (hne i)
  -- `c` is the largest ratio of the pair
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => softmax s i / softmax s' i
  set c := softmax s j / softmax s' j
  have hc : 0 < c := div_pos (softmax_pos s j) (softmax_pos s' j)
  have h0 : finHockeyStick c (softmax s) (softmax s') = 0 := by
    refine sum_eq_zero fun i _ => max_eq_right ?_
    have := (div_le_iff₀ (softmax_pos s' i)).1 (hj i)
    linarith
  obtain ⟨t, t', ht, he⟩ := softmax_attains hb hba j
  have h1 := h.2 t t' ht c hc
  have h2 := le_finHockeyStick c (softmax t) (softmax t') {j}
  have h3 := mul_lt_mul_of_pos_right (hlt j) (softmax_pos t' j)
  rw [sum_singleton, sum_singleton, he] at h2
  linarith

/-- The softmax probability of `i` in terms of the odds against `i`. -/
private theorem ndp_softmax_eq_inv (s : ι → ℝ) (i : ι) :
    softmax s i = (1 + ∑ j ∈ univ.erase i, Real.exp (s j - s i))⁻¹ := by
  have hi := (Real.exp_pos (s i)).ne'
  simp only [Real.exp_sub]
  rw [softmax, ← add_sum_erase _ _ (mem_univ i), ← sum_div, one_add_div hi, inv_div]

/-- **The equality conditions.** If the probability of the item `i` changes by the largest factor `exp (boxEps V a b)`, then the item
`i` has the scores `b` and `0`, and each other item has the scores `a - b` and `a`. -/
theorem scores_of_softmax_eq {a b : ℝ} (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) {s s' : ι → ℝ} (h : BoxAdj a b s s') {i : ι}
    (he : softmax s i = Real.exp (boxEps (Fintype.card ι) a b) * softmax s' i) :
    s i = b ∧ s' i = 0 ∧ ∀ j, j ≠ i → s j = a - b ∧ s' j = a := by
  have hv : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hV
    linarith
  have hsum : ∀ x : ℝ, ∑ _j ∈ univ.erase i, x = ((Fintype.card ι : ℝ) - 1) * x := fun x => by
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hc : Real.exp (a - 2 * b) = Real.exp (-(2 * b)) * Real.exp a := by
    rw [← Real.exp_add]; congr 1; ring
  have hc1 : Real.exp (-(2 * b)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hc0 := Real.exp_pos (-(2 * b))
  have he0 := Real.exp_pos a
  -- the two inequalities of the upper bound, for each item
  have hxj : ∀ j ∈ univ.erase i, Real.exp (s' j - s' i) ≤ Real.exp a := fun j _ =>
    Real.exp_le_exp.2 (by linarith [(h.2.1 j).2, (h.2.1 i).1])
  have hyj : ∀ j ∈ univ.erase i, Real.exp (-(2 * b)) * Real.exp (s' j - s' i) ≤ Real.exp (s j - s i) := fun j _ => by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.1 (h.2.2 j)).1, (abs_le.1 (h.2.2 i)).2]
  have hx := sum_le_sum hxj
  have hy := sum_le_sum hyj
  have hx0 : 0 ≤ ∑ j ∈ univ.erase i, Real.exp (s' j - s' i) := sum_nonneg fun j _ => (Real.exp_pos _).le
  have hy0 : 0 ≤ ∑ j ∈ univ.erase i, Real.exp (s j - s i) := sum_nonneg fun j _ => (Real.exp_pos _).le
  have hve := mul_pos hv he0
  have hcve := mul_pos hc0 hve
  rw [boxEps, Real.exp_log (by positivity), hc, ndp_softmax_eq_inv s, ndp_softmax_eq_inv s'] at he
  -- equality in the bound forces equality in both sums
  have hxe : ∑ j ∈ univ.erase i, Real.exp (s' j - s' i) = ∑ _j ∈ univ.erase i, Real.exp a ∧
      ∑ j ∈ univ.erase i, Real.exp (-(2 * b)) * Real.exp (s' j - s' i) = ∑ j ∈ univ.erase i, Real.exp (s j - s i) := by
    rw [hsum] at hx ⊢
    rw [← mul_sum] at hy ⊢
    set x := ∑ j ∈ univ.erase i, Real.exp (s' j - s' i)
    set y := ∑ j ∈ univ.erase i, Real.exp (s j - s i)
    set k := Real.exp (-(2 * b))
    set v := (Fintype.card ι : ℝ) - 1
    set e := Real.exp a
    rw [← div_eq_mul_inv, div_div, ← one_div, div_eq_div_iff (by positivity) (by nlinarith)] at he
    have k1 : 0 ≤ (v * e - x) * (1 - k) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (1 + v * e) * (y - k * x) := mul_nonneg (by linarith) (by linarith)
    have k3 : (v * e - x) * (1 - k) + (1 + v * e) * (y - k * x) = 0 := by linarith
    have k4 : (v * e - x) * (1 - k) = 0 := by linarith
    have k5 : (1 + v * e) * (y - k * x) = 0 := by linarith
    constructor
    · rcases mul_eq_zero.1 k4 with k | k <;> linarith
    · rcases mul_eq_zero.1 k5 with k | k <;> linarith
  have hx' := (sum_eq_sum_iff_of_le hxj).1 hxe.1
  have hy' := (sum_eq_sum_iff_of_le hyj).1 hxe.2
  have hall : ∀ j, j ≠ i → (s i = b ∧ s' i = 0) ∧ s j = a - b ∧ s' j = a := fun j hj => by
    have hm : j ∈ univ.erase i := mem_erase.2 ⟨hj, mem_univ j⟩
    have e1 := Real.exp_injective (hx' j hm)
    have e2 := hy' j hm
    rw [← Real.exp_add] at e2
    have e3 := Real.exp_injective e2
    have b1 := h.2.1 j
    have b2 := h.2.1 i
    have b3 := abs_le.1 (h.2.2 j)
    have b4 := abs_le.1 (h.2.2 i)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  exact ⟨(hall j hj).1.1, (hall j hj).1.2, fun j hj => (hall j hj).2⟩

/-- **The obstruction.** An internal dominating pair exchanges the scores `b` and `0` of two different items `i` and `k`; there is no
third item, and `a = b`. -/
theorem IsBoxDominatingPair.scores {a b : ℝ} (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) (hba : b ≤ a) {s s' : ι → ℝ}
    (h : IsBoxDominatingPair a b s s') :
    a = b ∧ ∃ i k, i ≠ k ∧ (∀ j, j = i ∨ j = k) ∧ s i = b ∧ s' i = 0 ∧ s k = 0 ∧ s' k = b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, hi⟩ := h.exists_softmax_eq hb.le hba
  obtain ⟨k, hk⟩ := h.symm.exists_softmax_eq hb.le hba
  obtain ⟨i1, i2, i3⟩ := scores_of_softmax_eq hV hb h.1 hi
  obtain ⟨k1, k2, k3⟩ := scores_of_softmax_eq hV hb h.1.symm hk
  have hik : i ≠ k := by
    rintro rfl
    linarith
  refine ⟨by linarith [(i3 k hik.symm).1], i, k, hik, fun j => ?_, i1, i2, k2, k1⟩
  by_contra hj
  push Not at hj
  linarith [(i3 j hj.1).1, (k3 j hj.2).2]

/-- **At least three items.** No pair in the box is an internal dominating pair. -/
theorem not_isBoxDominatingPair_of_three_le {a b : ℝ} (hV : 3 ≤ Fintype.card ι) (hb : 0 < b) (hba : b ≤ a) (s s' : ι → ℝ) :
    ¬ IsBoxDominatingPair a b s s' := fun h => by
  obtain ⟨-, i, k, -, hall, -⟩ := h.scores (by omega) hb hba
  have h1 : (univ : Finset ι) ⊆ {i, k} := fun j _ => by simpa using hall j
  have h2 := (card_le_card h1).trans card_le_two
  rw [card_univ] at h2
  omega

/-- **A box that is wider than the sensitivity.** For `b < a` and at least two items, no pair in the box is an internal dominating
pair. -/
theorem not_isBoxDominatingPair_of_lt {a b : ℝ} (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) (hba : b < a) (s s' : ι → ℝ) :
    ¬ IsBoxDominatingPair a b s s' := fun h => hba.ne' (h.scores hV hb hba.le).1

/-- **Two items and `a = b`.** The pair that exchanges the scores `b` and `0` of the two items is an internal dominating pair. -/
theorem isBoxDominatingPair_of_two {b : ℝ} (hV : Fintype.card ι = 2) (hb : 0 < b) {s s' : ι → ℝ} {i k : ι} (hik : i ≠ k)
    (h1 : s i = b) (h2 : s' i = 0) (h3 : s k = 0) (h4 : s' k = b) : IsBoxDominatingPair b b s s' := by
  have : Nonempty ι := ⟨i⟩
  have huniv : (univ : Finset ι) = {i, k} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hV, card_pair hik])).symm
  have hall : ∀ j, j = i ∨ j = k := fun j => by simpa [huniv] using mem_univ j
  have hM : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  -- the exact parameter is `b`
  have hbox : Real.exp (boxEps (Fintype.card ι) b b) = Real.exp b := by
    have e1 : Real.exp (b - 2 * b) = (Real.exp b)⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hV, boxEps, e1, Real.exp_log (by norm_num; positivity)]
    norm_num
    field_simp
    ring
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_⟩, fun t t' ht c _ => ?_⟩
  · rcases hall j with rfl | rfl <;> constructor <;> linarith
  · rcases hall j with rfl | rfl <;> constructor <;> linarith
  · rcases hall j with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  · refine (finHockeyStick_le_of_ratio hM (sum_softmax t) (sum_softmax t') (fun j => ?_) (fun j => ?_) c).trans_eq ?_
    · rw [← hbox]; exact softmax_le_of_boxAdj ht j
    · rw [← hbox]; exact softmax_le_of_boxAdj ht.symm j
    · simp only [finHockeyStick, softmax, huniv, sum_pair hik, h1, h2, h3, h4, Real.exp_zero]
      rw [add_comm 1 (Real.exp b)]

/-- For two items and `a = b`, the internal dominating pairs are exactly the pairs that exchange the scores `b` and `0`. -/
theorem isBoxDominatingPair_iff {b : ℝ} (hV : Fintype.card ι = 2) (hb : 0 < b) {s s' : ι → ℝ} :
    IsBoxDominatingPair b b s s' ↔ ∃ i k, i ≠ k ∧ s i = b ∧ s' i = 0 ∧ s k = 0 ∧ s' k = b := by
  constructor
  · intro h
    obtain ⟨-, i, k, hik, -, h1, h2, h3, h4⟩ := h.scores hV.ge hb le_rfl
    exact ⟨i, k, hik, h1, h2, h3, h4⟩
  · rintro ⟨i, k, hik, h1, h2, h3, h4⟩
    exact isBoxDominatingPair_of_two hV hb hik h1 h2 h3 h4

/-- **The classification.** For `V ≥ 2` items and `0 < b ≤ a`, the box contains a neighbouring pair of score vectors that dominates
all neighbouring pairs in the box at each multiplier `c > 0` if and only if `V = 2` and `a = b`. -/
theorem exists_isBoxDominatingPair_iff {a b : ℝ} (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) (hba : b ≤ a) :
    (∃ s s' : ι → ℝ, IsBoxDominatingPair a b s s') ↔ Fintype.card ι = 2 ∧ a = b := by
  constructor
  · rintro ⟨s, s', h⟩
    refine ⟨le_antisymm ?_ hV, (h.scores hV hb hba).1⟩
    by_contra h3
    exact not_isBoxDominatingPair_of_three_le (by omega) hb hba s s' h
  · rintro ⟨h2, rfl⟩
    obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    exact ⟨fun j => if j = i then a else 0, fun j => if j = i then 0 else a,
      isBoxDominatingPair_of_two h2 hb hik (by simp) (by simp) (by simp [hik.symm]) (by simp [hik.symm])⟩

/-- **Only nonnegative `ε`: the answer is different.** Take three items and `a = b = log 2`. One neighbouring pair in the box has the
largest divergence at each multiplier `c ≥ 1`, that is, for each `ε ≥ 0`. The same pair is not an internal dominating pair, because
the definition uses each `c > 0`. The pair is `(log 2, 0, 0)` and `(0, log 2, log 2)`. -/
theorem exists_dominating_of_one_le_three :
    ∃ s s' : Fin 3 → ℝ, BoxAdj (Real.log 2) (Real.log 2) s s' ∧
      (∀ t t' : Fin 3 → ℝ, BoxAdj (Real.log 2) (Real.log 2) t t' → ∀ c : ℝ, 1 ≤ c →
        finHockeyStick c (softmax t) (softmax t') ≤ finHockeyStick c (softmax s) (softmax s')) ∧
      ¬ IsBoxDominatingPair (Real.log 2) (Real.log 2) s s' := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- each probability in the box is in `[1 / 5, 1 / 2]`
  have hbox : ∀ {t : Fin 3 → ℝ}, (∀ i, 0 ≤ t i ∧ t i ≤ Real.log 2) → ∀ i, 1 / 5 ≤ softmax t i ∧ softmax t i ≤ 1 / 2 := by
    intro t ht i
    have hw : ∀ j, 1 ≤ Real.exp (t j) ∧ Real.exp (t j) ≤ 2 := fun j =>
      ⟨Real.one_le_exp_iff.2 (ht j).1, (Real.exp_le_exp.2 (ht j).2).trans_eq (Real.exp_log (by norm_num))⟩
    rw [softmax, Fin.sum_univ_three, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    fin_cases i <;> constructor <;> norm_num <;> linarith [hw 0, hw 1, hw 2]
  refine ⟨![Real.log 2, 0, 0], ![0, Real.log 2, Real.log 2], ?_, fun t t' h c hc => ?_,
    not_isBoxDominatingPair_of_three_le (by simp) ha le_rfl _ _⟩
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [ha.le, abs_of_nonneg]
  -- the pair reaches `0` and `1 / 2 - c / 5`
  have h0 := le_finHockeyStick c (softmax ![Real.log 2, 0, 0]) (softmax ![0, Real.log 2, Real.log 2]) ∅
  have h1 := le_finHockeyStick c (softmax ![Real.log 2, 0, 0]) (softmax ![0, Real.log 2, Real.log 2]) {0}
  have hu : softmax ![Real.log 2, 0, 0] 0 = 1 / 2 := by norm_num [softmax, Fin.sum_univ_three, Real.exp_log]
  have hv : softmax ![0, Real.log 2, Real.log 2] 0 = 1 / 5 := by norm_num [softmax, Fin.sum_univ_three, Real.exp_log]
  simp only [sum_empty, mul_zero, sub_zero] at h0
  rw [sum_singleton, sum_singleton, hu, hv] at h1
  have hc0 : 0 ≤ c := by linarith
  rw [finHockeyStick_eq_sum c (softmax t)]
  set S := univ.filter fun i => c * softmax t' i < softmax t i
  have hcard : S.card ≤ 3 := by simpa using card_le_univ S
  interval_cases hi : S.card
  · rwa [card_eq_zero.1 hi, sum_empty, sum_empty, mul_zero, sub_zero]
  · obtain ⟨i, hS⟩ := card_eq_one.1 hi
    rw [hS, sum_singleton, sum_singleton]
    linarith [(hbox h.1 i).2, mul_le_mul_of_nonneg_left (hbox h.2.1 i).1 hc0]
  · obtain ⟨i, hS⟩ := card_eq_one.1 (show Sᶜ.card = 1 by rw [card_compl, hi, Fintype.card_fin])
    have hp := sum_add_sum_compl S (softmax t)
    have hq := sum_add_sum_compl S (softmax t')
    rw [hS, sum_singleton, sum_softmax] at hp hq
    have hq2 : 1 / 2 ≤ ∑ i ∈ S, softmax t' i := by linarith [(hbox h.2.1 i).2]
    linarith [(hbox h.1 i).1, mul_le_mul_of_nonneg_left hq2 hc0]
  · rw [(card_eq_iff_eq_univ S).1 (by simpa using hi), sum_softmax, sum_softmax]
    linarith

end DPLean
