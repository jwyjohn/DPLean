import DPLean.Prediction.PairSelectionOrderTwo
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Selecting `k` positions in one draw at Rényi order two

For fixed drafts, `m` eligible positions and commit size `k`, the selection term
at order two is at most `2 * min k (m - k) * log (cosh (t / 2))` in both directions,
for positive product weights whose factors lie in an interval of ratio `exp t`, `t ≥ 0`.
At each output the likelihood ratio is at most `R ^ min k (m - k)` with `R = exp t`,
and this is the least constant over all weights.

## Modelling choices

| Choice | Setting |
| --- | --- |
| Adjacency | The weights `w` against the weights `w * r` on the same positions, with all factors in `[l, R * l]`. No data set is in Lean. |
| Observer | The selected set of `k` positions only. The history and the drafts are fixed. |
| Sampling | One joint draw of a set of `k` distinct positions. The mass of a set is proportional to the product of its weights (`subsetLaw w k 1`). It is not a sequence of single draws. |
| Construction | For the pointwise constant: `min k (m - k)` positions of the output get the factor `R * l` and a weight that tends to zero. |

## Results

Write `E s k v` for the elementary symmetric sum of degree `k` of the values `v` on
the finite set `s` (`E_eq`: the sum over the subsets of size `k` of the products).
Assume positive weights `w i`, `l > 0`, `R ≥ 1` and `l ≤ r i ≤ R * l` at each position.
Write `C = (1 + R)^2 / (4 * R)`. For `R = exp t` this is `cosh (t / 2) ^ 2`.

* `E_orderTwo` holds on every finite set `s` with `k ≤ s.card`:
  `E s k (w * r^2) * E s k w ≤ C^k * E s k (w * r)^2`.
  `E_orderTwo_min` has the exponent `min k (s.card - k)`.
* On `Fin m` with `k ≤ m`, `subset_positive` gives normalization and full support of
  `subsetLaw w k 1`, and `subset_moment` gives the order two moment
  `E k (w * r^2) * E k w / E k (w * r)^2`.
* `subset_privacy_k` bounds `finRenyiDiv 2` of the two laws, in both directions, by
  `2 * k * log (cosh (t / 2))` for `t ≥ 0` and `l ≤ r i ≤ exp t * l`.
  `subset_privacy` has the factor `min k (m - k)`. For `k = m` it gives zero.
* `subset_pure` gives, at each output `z`, both pointwise inequalities with the
  constant `R ^ min k (m - k)`. For `R > 1` and `0 < k < m` both are strict.
  For `k = m` the two laws are equal.
* `pure_approach` gives weights whose likelihood ratio at a fixed output tends to
  `R ^ min k (m - k)`. `subset_pure_isLUB` states that this number is the least upper
  bound of the ratios at that output, and also of the inverse ratios.
  Together with the strict inequalities, the bound is not attained for `0 < k < m`, `R > 1`.
* `pair_comparison` compares with `PairSelectionOrderTwo.lean` at `k = 2`: for `m ≥ 2`
  and `t ≥ 0` the value of that file (`log ((1 + cosh t) / 2)` for `m = 3`,
  `2 * log (pairFactor m (cosh t))` otherwise) is at most the bound of this file.
  The value is the exact worst case for even `m` and for `m = 3`. For odd `m ≥ 5` it is
  an upper bound.

## Proof

Elementary symmetric sums of positive numbers are log-concave in the degree.
So the quotient of two consecutive sums increases in each variable, and it changes by
a factor in `[l, R * l]` when `w` is replaced by `w * r`. The sum over `i` of `w i` times
the sum of degree `k` on the other positions is `k + 1` times the sum of degree `k + 1`.
Compare the terms of two positions `i` and `j` after both are removed from the set: the
quotients of the terms for `w * r` and for `w` lie in an interval of ratio at most `R`.
For positive `p i`, `q i` with all quotients `p i / q i` in such an interval,
`∑ p i ^ 2 / q i ≤ C * (∑ p i)^2 / ∑ q i`. Induction on `k` gives the exponent `k`.
The complement of a set of size `k` has size `m - k`, and the sum of degree `k` of `v`
is the product of all `v i` times the sum of degree `m - k` of `1 / v`. This gives the
exponent `m - k`. The reverse direction uses the weights `w * r` and the factors `1 / r`.
For the pointwise bound, let `z` and `y` be two sets of size `k`. At most `min k (m - k)`
positions of `z` are outside `y`, and the same number of positions of `y` is outside `z`.
So the products of the factors on `z` and on `y` differ by a factor of at most `R ^ min k (m - k)`.

## Source and scope (not in Lean)

The setting is the selection of positions in a private decoder for masked text,
arXiv:2612.33609v1, equation (16): one joint draw of `k` positions with product weights.
In the notation of that paper `t = η Δ / k`. Lemma 3 of the paper prints the bound
`min (η Δ, α η² Δ² / 8)` for the selection term at fixed history and fixed drafts.
That bound stays valid. Section VIII of the paper says that tighter accounting remains
open; it states no precise problem. This file gives a smaller upper bound for the
selection term at fixed history and fixed drafts. It makes no claim on the whole
trajectory or on hidden drafts.

The paper compares a document with its own public redaction. All its printed totals of ε
use `k = 2` and order two. There `PairSelectionOrderTwo.lean` already gives the exact
worst case for even `m`. So this file changes no printed total beyond that earlier
result. The paper also reports running times for `k = 4, 8, 16`, without totals of ε for
these sizes. The pointwise constant improves the
printed pure bound `η Δ` only for `m < 2 * k`: it replaces `η Δ` by
`η Δ * min (1, (m - k) / k)`.

## Numerical comparison (not in Lean)

Total ε of the paper's accounting at `(β, η) = (0.01, 30)`, with the printed selection
bound, with the bound of this file, and with the exact worst case over the weights
(a formula that was checked numerically and is not in Lean). The setting is order two,
896 tokens in 14 blocks of 64, and `δ = 10⁻⁶`. In a block `m` takes the values
`64, 64 - k, …, k`. A step costs `2 * m * β` plus the selection term, which is zero for
`m = k`. The conversion adds `log (1 / 2) - log (2 * δ) = 12.43`. With
`Δ = sqrt ((exp (2 * β) - 1) / (exp (2 * β) + 3)) = 0.0709` this gives `η * Δ = 2.127`.
The paper prints no total of ε for `k = 4` and `k = 8`; these two rows apply its
accounting to those sizes.

| `k` | printed | this file | exact worst case |
| --- | --- | --- | --- |
| 2 | 798.8 | 542.7 | 531.1 |
| 4 | 402.2 | 223.4 | 216.1 |
| 8 | 203.9 | 106.9 | 103.8 |

At `k = 2` the bound of this file is equal to the exact worst case for `m = 2` (zero) and
`m = 3`. For `m ≥ 4` and `t > 0` it is larger, and the difference tends to zero for many
positions (`m = 2000`, `t = 1`: exact value 0.48024, bound 0.48046).

## Prior work (not in Lean)

The case `k = 2` at order two is in `PairSelectionOrderTwo.lean`. The one-step constant
`C` for numbers in an interval of ratio `R` is the order two case of the bounded-range
bound in Theorem 26 of arXiv:2510.25746. It is also the constant in the classical
inequality of Cassels, which is the case `k = 1` here. That theorem, applied to the whole
set with range `η Δ`, already gives the bound `2 * log (cosh (η Δ / 2))` for the
selection term. In the table above the totals would be 727.2, 367.5 and 187.7.
The bound for general `k` follows easily from the one-step constant by induction, and the
pointwise constant follows from a short counting argument. We did not find these two
statements in the search of 30 December 2026. The importance of this file is small to medium.
-/

open Finset Real DPLean.ReversedRanking

namespace DPLean.SubsetSelection

noncomputable section

variable {ι : Type*}

/-- The elementary symmetric sum of degree `k` on the positions in `s`. -/
def E (s : Finset ι) (k : ℕ) (v : ι → ℝ) : ℝ := (s.val.map v).esymm k

theorem E_eq (s : Finset ι) (k : ℕ) (v : ι → ℝ) :
    E s k v = ∑ z ∈ s.powersetCard k, ∏ i ∈ z, v i :=
  esymm_map_val v s k

private lemma E_zero (s : Finset ι) (v : ι → ℝ) : E s 0 v = 1 := by simp [E]

private lemma E_nonneg (s : Finset ι) (k : ℕ) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 ≤ E s k v := by
  rw [E_eq]
  exact sum_nonneg fun _ _ => prod_nonneg fun i _ => (hv i).le

private lemma E_pos {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) : 0 < E s k v := by
  rw [E_eq]
  exact sum_pos (fun _ _ => prod_pos fun i _ => hv i) (powersetCard_nonempty.mpr hk)

private lemma E_congr {s : Finset ι} {v w : ι → ℝ} (h : ∀ i ∈ s, v i = w i) (k : ℕ) :
    E s k v = E s k w := by
  rw [E_eq, E_eq]
  exact sum_congr rfl fun _ hz => prod_congr rfl fun i hi => h i ((mem_powersetCard.mp hz).1 hi)

private lemma E_scale (s : Finset ι) (k : ℕ) (v : ι → ℝ) (c : ℝ) :
    E s k (fun i => c * v i) = c^k * E s k v := by
  rw [E_eq, E_eq, mul_sum]
  exact sum_congr rfl fun _ hz => by rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hz).2]

private lemma E_insert [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s)
    (k : ℕ) (v : ι → ℝ) :
    E (insert a s) (k+1) v = E s (k+1) v + v a * E s k v := by
  have h (z : Finset ι) (hz : z ∈ s.powersetCard k) : a ∉ z :=
    fun e => ha ((mem_powersetCard.mp hz).1 e)
  rw [E_eq, E_eq, E_eq, powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · exact congrArg (_ + ·) (sum_congr rfl fun z hz => prod_insert (h z hz))
  · intro x hx y hy he
    simpa [h x hx, h y hy] using congrArg (fun z : Finset ι => z.erase a) he
  · refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hz'
    exact ha ((mem_powersetCard.mp hz).1 (mem_insert_self _ _))

/-- Moving two degrees closer together can only increase the product.
Taking `j = k` gives ordinary log concavity. -/
private lemma E_inner (s : Finset ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    ∀ j k : ℕ, j ≤ k → E s j v * E s (k+2) v ≤ E s (j+1) v * E s (k+1) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j k _
    have he (n : ℕ) : E ∅ (n+1) v = 0 := by
      rw [E_eq, powersetCard_eq_empty.mpr (by simp), sum_empty]
    rw [he (k+1), he k, mul_zero, mul_zero]
  | @insert i s hi ih =>
    intro j k hj
    have cross : E s j v * E s (k+1) v ≤ E s (j+1) v * E s k v := by
      rcases hj.eq_or_lt with h | h
      · rw [h, mul_comm]
      · cases k with
        | zero => omega
        | succ k => exact ih j k (by omega)
    have h₁ := ih j k hj
    have h₂ := mul_le_mul_of_nonneg_left cross (hv i).le
    cases j with
    | zero =>
      simp only [E_insert hi, E_zero] at h₁ h₂ ⊢
      linarith only [h₁, mul_nonneg (sq_nonneg (v i)) (E_nonneg s k hv),
        mul_nonneg (mul_nonneg (E_nonneg s 1 hv) (hv i).le) (E_nonneg s k hv)]
    | succ j =>
      have h₃ := mul_le_mul_of_nonneg_left (ih j k (by omega)) (hv i).le
      have h₄ : E s j v * E s (k+1) v ≤ E s (j+1) v * E s k v := by
        cases k with
        | zero => omega
        | succ k => exact ih j k (by omega)
      simp only [E_insert hi]
      linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left h₄ (sq_nonneg (v i))]

private lemma E_change [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    {v w : ι → ℝ} (hv : ∀ a, 0 < v a) (h : v i ≤ w i)
    (he : ∀ a ∈ s.erase i, w a = v a) (k : ℕ) :
    E s (k+1) v * E s k w ≤ E s (k+1) w * E s k v := by
  rw [← insert_erase hi, E_insert (notMem_erase _ _), E_insert (notMem_erase _ _) k w,
    E_congr he (k+1), E_congr he k]
  cases k with
  | zero =>
    simp only [E_zero]
    linarith only [h]
  | succ j =>
    rw [E_insert (notMem_erase _ _) j w, E_insert (notMem_erase _ _) j v,
      E_congr he (j+1), E_congr he j]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (E_inner (s.erase i) hv j j le_rfl))]

private lemma E_ratio (s : Finset ι) (k : ℕ) {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (h : ∀ i, v i ≤ w i) :
    E s (k+1) v * E s k w ≤ E s (k+1) w * E s k v := by
  classical
  by_cases hk : k ≤ s.card
  · suffices aux : ∀ t ⊆ s, ∀ f : ι → ℝ, (∀ i, 0 < f i) → (∀ i, f i ≤ w i) →
        (∀ i ∈ s, i ∉ t → f i = w i) →
        E s (k+1) f / E s k f ≤ E s (k+1) w / E s k w from
      (div_le_div_iff₀ (E_pos hk hv) (E_pos hk fun i => (hv i).trans_le (h i))).mp
        (aux s (Subset.refl _) v hv h fun i hi hn => (hn hi).elim)
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ f _ _ he
      have he' := E_congr (s := s) (v := f) (w := w) (fun i hi => he i hi (notMem_empty _))
      rw [he', he']
    | @insert i t _ ih =>
      intro hs f hf hfw he
      let g := Function.update f i (w i)
      have hfg (a) : f a ≤ g a := by by_cases ha : a = i <;> simp [g, ha, hfw]
      have hg (a) : 0 < g a := (hf a).trans_le (hfg a)
      refine le_trans ((div_le_div_iff₀ (E_pos hk hf) (E_pos hk hg)).mpr
        (E_change (hs (mem_insert_self i t)) hf (hfg i) (fun a ha => by
          simp [g, (mem_erase.mp ha).1]) k)) ?_
      refine ih (subset_insert _ _ |>.trans hs) g hg (fun a => ?_) (fun a ha hn => ?_)
      · by_cases e : a = i <;> simp [g, e, hfw]
      · by_cases e : a = i
        · simp [g, e]
        simp [g, e, he a ha (by simp [hn, e])]
  · simp [E_eq, powersetCard_eq_empty.mpr (show s.card < k by omega)]

private lemma E_ratio_bound (s : Finset ι) (k : ℕ) {v w : ι → ℝ} {c : ℝ}
    (hv : ∀ i, 0 < v i) (hc : 0 < c) (h : ∀ i, v i ≤ c * w i) :
    E s (k+1) v * E s k w ≤ c * (E s (k+1) w * E s k v) := by
  have e := E_ratio s k hv h
  rw [E_scale, E_scale, pow_succ] at e
  apply le_of_mul_le_mul_left _ (pow_pos hc k)
  linarith only [e]

private lemma E_erase [DecidableEq ι] {s : Finset ι} {i j : ι} (hj : j ∈ s)
    (hji : j ≠ i) (k : ℕ) (v : ι → ℝ) :
    E (s.erase i) (k+1) v =
      E ((s.erase i).erase j) (k+1) v + v j * E ((s.erase i).erase j) k v := by
  rw [← E_insert (notMem_erase j _), insert_erase (mem_erase.mpr ⟨hji, hj⟩)]

private lemma pick_cross {A B D F u v x y R l : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hf : 0 ≤ F) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hR : 1 ≤ R) (hxl : x ≤ R*l) (hyl : l ≤ y)
    (hlo : l * (A*F) ≤ D*B) (hhi : D*B ≤ R*l * (A*F)) :
    x * (D + v*y*F) * (A + u*B) ≤ R * y * (D + u*x*F) * (A + v*B) := by
  have h₁ := hxl.trans (mul_le_mul_of_nonneg_left hyl (by linarith : 0 ≤ R))
  have h₂ := hhi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hyl (by linarith : 0 ≤ R)) (mul_nonneg ha hf))
  have h₃ : x * (A*F) ≤ R * (D*B) := by
    linarith only [mul_le_mul_of_nonneg_right hxl (mul_nonneg ha hf),
      mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ R)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd ha),
    mul_le_mul_of_nonneg_left h₂ (mul_pos hx hu).le,
    mul_le_mul_of_nonneg_left h₃ (mul_pos hv hy).le,
    mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ x*y*u*v*F*B)]

private def pick [DecidableEq ι] (s : Finset ι) (k : ℕ) (w : ι → ℝ) (i : ι) :=
  w i * E (s.erase i) k w

private lemma pick_pos [DecidableEq ι] {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {i : ι} (hi : i ∈ s) : 0 < pick s k w i :=
  mul_pos (hw i) (E_pos (by rw [card_erase_of_mem hi]; omega) hw)

private lemma pick_range [DecidableEq ι] {s : Finset ι} {k : ℕ} (hk : k+1 ≤ s.card)
    {w r : ι → ℝ} (hw : ∀ i, 0 < w i) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    pick s k (w*r) i / pick s k w i ≤ R * (pick s k (w*r) j / pick s k w j) := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hp a := hl.trans_le (hr a).1
  have hv : ∀ a, 0 < (w*r) a := fun a => mul_pos (hw a) (hp a)
  by_cases he : i = j
  · subst j
    exact le_mul_of_one_le_left (div_pos (pick_pos hk hv hi) (pick_pos hk hw hi)).le hR
  have aux (a : ι) : pick s k (w*r) a / pick s k w a =
      r a * E (s.erase a) k (w*r) / E (s.erase a) k w := by
    rw [pick, pick, Pi.mul_apply, mul_assoc, mul_div_mul_left _ _ (hw a).ne']
  rw [aux, aux, ← mul_div_assoc, div_le_div_iff₀
    (E_pos (by rw [card_erase_of_mem hi]; omega) hw) (E_pos (by rw [card_erase_of_mem hj]; omega) hw)]
  cases k with
  | zero =>
    simp only [E_zero, mul_one]
    exact (hr i).2.trans (mul_le_mul_of_nonneg_left (hr j).1 hR'.le)
  | succ k =>
    let a := (s.erase i).erase j
    have h₁ := E_ratio_bound a k (w := w*r) hw (inv_pos.mpr hl) fun b => by
      rw [le_inv_mul_iff₀ hl, Pi.mul_apply, mul_comm]
      exact mul_le_mul_of_nonneg_left (hr b).1 (hw b).le
    rw [le_inv_mul_iff₀ hl] at h₁
    have h₂ := E_ratio_bound a k (w := w) hv (mul_pos hR' hl) fun b => by
      rw [Pi.mul_apply, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr b).2 (hw b).le
    rw [E_erase hj (Ne.symm he), E_erase hi he, E_erase hi he, E_erase hj (Ne.symm he),
      erase_right_comm (a := j), Pi.mul_apply, Pi.mul_apply, ← mul_assoc R]
    exact pick_cross (E_nonneg a (k+1) hw) (E_nonneg a k hw) (E_nonneg a (k+1) hv)
      (E_nonneg a k hv) (hw i) (hw j) (hp i) (hp j) hR (hr i).2 (hr j).1 h₁ h₂

private lemma sum_pick [DecidableEq ι] (s : Finset ι) (k : ℕ) (w : ι → ℝ) :
    ∑ i ∈ s, pick s k w i = (k+1 : ℝ) * E s (k+1) w := by
  have count : ∑ i ∈ s, E (s.erase i) (k+1) w = (s.card - (k+1) : ℝ) * E s (k+1) w := by
    simp only [E_eq]
    rw [sum_comm' (t' := s.powersetCard (k+1)) (s' := fun z => s \ z), mul_sum]
    · refine sum_congr rfl fun z hz => ?_
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hz
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hc]
      simp
    · intro i z
      simp only [mem_powersetCard, mem_sdiff, subset_erase]
      tauto
  have h (i) (hi : i ∈ s) : pick s k w i = E s (k+1) w - E (s.erase i) (k+1) w := by
    rw [eq_sub_iff_add_eq, add_comm, pick, ← E_insert (notMem_erase _ _), insert_erase hi]
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, nsmul_eq_mul, count]
  ring

private lemma one_pick (s : Finset ι) (hs : s.Nonempty) {p q : ι → ℝ} {R : ℝ}
    (hR : 0 < R) (hq : ∀ i ∈ s, 0 < q i)
    (hr : ∀ i ∈ s, ∀ j ∈ s, p i / q i ≤ R * (p j / q j)) :
    (∑ i ∈ s, p i ^ 2 / q i) * (∑ i ∈ s, q i) ≤
      ((1+R)^2 / (4*R)) * (∑ i ∈ s, p i)^2 := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image s (fun i => p i / q i) hs
  let a := p j / q j
  have e : ∑ i ∈ s, p i^2 / q i ≤ (1+R)*a*(∑ i ∈ s, p i) - R*a^2*(∑ i ∈ s, q i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => (div_le_iff₀ (hq i hi)).mpr ?_
    have hlo : a * q i ≤ p i := (le_div_iff₀ (hq i hi)).mp (hmin i hi)
    have hhi : p i ≤ R*a*q i := (div_le_iff₀ (hq i hi)).mp (hr i hi j hj)
    linarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  refine (mul_le_mul_of_nonneg_right e (sum_pos hq hs).le).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg ((1+R)*(∑ i ∈ s, p i) - 2*R*a*(∑ i ∈ s, q i))]

/-- The order two product inequality with exponent `k`, including the empty selection. -/
theorem E_orderTwo {s : Finset ι} {k : ℕ} (hk : k ≤ s.card) {w r : ι → ℝ}
    (hw : ∀ i, 0 < w i) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    E s k (w*r^2) * E s k w ≤ ((1+R)^2 / (4*R))^k * E s k (w*r)^2 := by
  classical
  induction k generalizing s with
  | zero => simp [E_zero]
  | succ k ih =>
    let C := (1+R)^2 / (4*R)
    have hR' := zero_lt_one.trans_le hR
    have hc : 0 ≤ C := by unfold C; positivity
    have hq : ∀ i ∈ s, 0 < pick s k w i := fun _ hi => pick_pos hk hw hi
    have hm := one_pick s (card_pos.mp (by omega)) (p := pick s k (w*r)) hR' hq
      (fun _ hi _ hj => pick_range hk hw hl hR hr hi hj)
    rw [sum_pick, sum_pick] at hm
    have hstep : (k+1 : ℝ) * E s (k+1) (w*r^2) ≤
        C^k * ∑ i ∈ s, pick s k (w*r) i ^ 2 / pick s k w i := by
      rw [← sum_pick, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_div_assoc, le_div_iff₀ (hq i hi)]
      have h := ih (s := s.erase i) (by rw [card_erase_of_mem hi]; omega)
      simp only [pick, Pi.mul_apply, Pi.pow_apply]
      convert mul_le_mul_of_nonneg_left h (sq_nonneg (w i * r i)) using 1 <;> ring
    have h := mul_le_mul_of_nonneg_right hstep
      (mul_nonneg (by positivity : 0 ≤ (k+1 : ℝ)) (E_nonneg s (k+1) hw))
    rw [mul_assoc (C^k)] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hm (pow_nonneg hc k))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k+1 : ℝ)^2)
    rw [pow_succ _ k]
    unfold C at h'
    linarith only [h']

private lemma inverse_range {r : ι → ℝ} {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    ∀ i, (R*l)⁻¹ ≤ r⁻¹ i ∧ r⁻¹ i ≤ R*(R*l)⁻¹ := by
  have hR' := zero_lt_one.trans_le hR
  intro i
  have hi := hl.trans_le (hr i).1
  rw [Pi.inv_apply, show R*(R*l)⁻¹ = l⁻¹ by field_simp]
  exact ⟨(inv_le_inv₀ (by positivity) hi).mpr (hr i).2, (inv_le_inv₀ hi hl).mpr (hr i).1⟩

variable {m k : ℕ}

private lemma E_weight (w : Fin m → ℝ) (k : ℕ) :
    (∑ z : SubsetOut m k, subsetWeight w 1 z) = E univ k w := by
  rw [E_eq]
  exact (sum_subtype (powersetCard k univ) (fun _ => mem_powersetCard_univ)
    (fun z : Finset (Fin m) => ∏ i ∈ z, w i)).symm

/-- The law is normalized and has full support for every feasible size. -/
theorem subset_positive (hk : k ≤ m) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    IsLaw (subsetLaw w k 1) ∧ ∀ z, 0 < subsetLaw w k 1 z :=
  ⟨⟨fun z => (subsetLaw_pos hw k 1 z).le, sum_subsetLaw hw hk 1⟩, subsetLaw_pos hw k 1⟩

/-- The order two moment is a quotient of elementary symmetric sums. -/
theorem subset_moment (k : ℕ) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (r : Fin m → ℝ) :
    finRenyiMoment 2 (subsetLaw (w*r) k 1) (subsetLaw w k 1) =
      E univ k (w*r^2) * E univ k w / E univ k (w*r)^2 := by
  rw [finRenyiMoment, ← E_weight (w*r^2), sum_mul, sum_div]
  refine sum_congr rfl fun z _ => ?_
  have e (f g : Fin m → ℝ) : subsetWeight (f*g) 1 z = subsetWeight f 1 z * subsetWeight g 1 z :=
    prod_mul_distrib
  have e₂ : subsetWeight (r^2) 1 z = subsetWeight r 1 z ^ 2 := prod_pow _ _ _
  have hp := subsetWeight_pos hw (1 : Equiv.Perm (Fin m)) z
  simp only [show (1 : ℝ)-2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two,
    subsetLaw, E_weight, e, e₂, div_pow, inv_div]
  simp only [div_eq_mul_inv]
  field_simp

private lemma factor_cosh (t : ℝ) : (1+exp t)^2 / (4*exp t) = cosh (t/2)^2 := by
  have h := cosh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  calc
    _ = (1 + cosh t)/2 := by rw [cosh_eq, exp_neg]; field_simp; ring
    _ = _ := by linarith only [h, cosh_sq (t/2)]

private lemma privacy_of_E (hk : k ≤ m) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ {w r : Fin m → ℝ}, (∀ i, 0 < w i) → ∀ {l : ℝ}, 0 < l →
      (∀ i, l ≤ r i ∧ r i ≤ exp t*l) →
      E univ k (w*r^2) * E univ k w ≤ ((1+exp t)^2 / (4*exp t))^n * E univ k (w*r)^2)
    {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i) {l : ℝ} (hl : 0 < l)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ exp t*l) :
    let P := subsetLaw (w*r) k 1
    let Q := subsetLaw w k 1
    finRenyiDiv 2 P Q ≤ 2*n*log (cosh (t/2)) ∧ finRenyiDiv 2 Q P ≤ 2*n*log (cosh (t/2)) := by
  have dir {v f : Fin m → ℝ} (hv : ∀ i, 0 < v i) {a : ℝ} (ha : 0 < a)
      (hf : ∀ i, a ≤ f i ∧ f i ≤ exp t*a) :
      finRenyiDiv 2 (subsetLaw (v*f) k 1) (subsetLaw v k 1) ≤ 2*n*log (cosh (t/2)) := by
    have := nonempty_subsetOut hk
    have hpos : ∀ i, 0 < (v*f) i := fun i => mul_pos (hv i) (ha.trans_le (hf i).1)
    rw [← finRenyiLE_iff_div (by norm_num : (1 : ℝ) < 2) _ (subset_positive hk hpos).2
      (subset_positive hk hv).2]
    refine ⟨fun z hz => absurd hz (subsetLaw_pos hv k 1 z).ne', ?_⟩
    have hc := cosh_pos (t/2)
    have h := bound hv ha hf
    rw [factor_cosh] at h
    rw [subset_moment k hv f, div_le_iff₀ (pow_pos (E_pos (by simpa using hk) hpos) 2),
      show ((2 : ℝ)-1) * (2*n*log (cosh (t/2))) = n * (2 * log (cosh (t/2))) by ring,
      exp_nat_mul, two_mul, exp_add, exp_log hc, ← pow_two]
    exact h
  have hp i := hl.trans_le (hr i).1
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hp i)
  have rev := dir hv (by positivity) (inverse_range hl (one_le_exp_iff.mpr ht) hr)
  rw [show w*r*r⁻¹ = w by ext i; simp [(hp i).ne']] at rev
  exact ⟨dir hw hl hr, rev⟩

/-- Both directions at order two with a cost for each selected position. -/
theorem subset_privacy_k (hk : k ≤ m) {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hr : ∀ i, l ≤ r i ∧ r i ≤ exp t*l) :
    let P := subsetLaw (w*r) k 1
    let Q := subsetLaw w k 1
    finRenyiDiv 2 P Q ≤ 2*k*log (cosh (t/2)) ∧ finRenyiDiv 2 Q P ≤ 2*k*log (cosh (t/2)) :=
  privacy_of_E hk k ht (fun {_ _} hv {_} ha hf =>
    E_orderTwo (s := univ) (k := k) (by simpa using hk) hv ha (one_le_exp_iff.mpr ht) hf) hw hl hr

private lemma E_complement {s : Finset ι} (hk : k ≤ s.card) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    E s k v = (∏ i ∈ s, v i) * E s (s.card-k) v⁻¹ := by
  classical
  rw [E_eq, E_eq, mul_sum]
  refine sum_bij' (fun z _ => s \ z) (fun z _ => s \ z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hz
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs, he]⟩
  · intro z hz
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hz
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs, he]; omega⟩
  · exact fun _ hz => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hz).1
  · exact fun _ hz => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hz).1
  · intro z hz
    have h : 0 < ∏ i ∈ s \ z, v i := prod_pos fun i _ => hv i
    simp only [Pi.inv_apply, prod_inv_distrib]
    rw [← div_eq_mul_inv, eq_div_iff h.ne', mul_comm, prod_sdiff (mem_powersetCard.mp hz).1]

/-- The smaller of the selected and unselected sizes suffices for the exponent. -/
theorem E_orderTwo_min {s : Finset ι} (hk : k ≤ s.card) {w r : ι → ℝ}
    (hw : ∀ i, 0 < w i) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    E s k (w*r^2) * E s k w ≤ ((1+R)^2 / (4*R))^(min k (s.card-k)) * E s k (w*r)^2 := by
  rcases le_total k (s.card-k) with he | he
  · rw [min_eq_left he]
    exact E_orderTwo hk hw hl hR hr
  have hp i := hl.trans_le (hr i).1
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hp i)
  have hu : ∀ i, 0 < (w*r^2) i := fun i => mul_pos (hw i) (pow_pos (hp i) 2)
  have hR' := zero_lt_one.trans_le hR
  have hi : ∀ i, 0 < w⁻¹ i := fun i => inv_pos.mpr (hw i)
  have h := E_orderTwo (s := s) (Nat.sub_le s.card k) hi
    (inv_pos.mpr (mul_pos hR' hl)) hR (inverse_range hl hR hr)
  rw [min_eq_right he, E_complement hk hu, E_complement hk hw, E_complement hk hv,
    show (w*r^2)⁻¹ = w⁻¹*(r⁻¹)^2 by ext i; simp [mul_comm, inv_pow],
    show (w*r)⁻¹ = w⁻¹*r⁻¹ by ext i; simp [mul_comm]]
  simp only [Pi.mul_apply, Pi.pow_apply, prod_mul_distrib, prod_pow]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg ((∏ i ∈ s, w i) * ∏ i ∈ s, r i)) using 1 <;> ring

/-- The order two cost in both directions, including zero cost when `k = m`. -/
theorem subset_privacy (hk : k ≤ m) {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hr : ∀ i, l ≤ r i ∧ r i ≤ exp t*l) :
    let P := subsetLaw (w*r) k 1
    let Q := subsetLaw w k 1
    let b := 2*(min k (m-k) : ℕ)*log (cosh (t/2))
    finRenyiDiv 2 P Q ≤ b ∧ finRenyiDiv 2 Q P ≤ b := by
  refine privacy_of_E hk (min k (m-k)) ht ?_ hw hl hr
  intro v f hv a ha hf
  simpa only [card_univ, Fintype.card_fin] using
    E_orderTwo_min (s := univ) (k := k) (by simpa using hk) hv ha (one_le_exp_iff.mpr ht) hf

/-! ## Pointwise likelihood ratios -/

private lemma subset_factor_le {r : Fin m → ℝ} {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) (z y : SubsetOut m k) :
    subsetWeight r 1 z ≤ R^(min k (m-k)) * subsetWeight r 1 y := by
  have hp i := (hl.trans_le (hr i).1).le
  have hz := z.property
  have hy := y.property
  let s := z.val
  let t := y.val
  have hc : (s \ t).card = (t \ s).card := by
    rw [card_sdiff, card_sdiff, inter_comm, show s.card = k from hz, show t.card = k from hy]
  have hd : (s \ t).card ≤ min k (m-k) := by
    refine le_min ((card_le_card sdiff_subset).trans hz.le) ?_
    have hs : s \ t ⊆ tᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
    simpa only [card_compl, Fintype.card_fin, show t.card = k from hy] using card_le_card hs
  have split (a b : Finset (Fin m)) :
      ∏ i ∈ a, r i = (∏ i ∈ a \ b, r i) * ∏ i ∈ a ∩ b, r i := by
    rw [← prod_union (disjoint_sdiff_inter a b), sdiff_union_inter]
  change (∏ i ∈ s, r i) ≤ R^(min k (m-k)) * ∏ i ∈ t, r i
  rw [split s t, split t s, inter_comm t s, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hp i)
  calc
    _ ≤ ∏ _i ∈ s \ t, R*l := prod_le_prod₀ (fun i _ => hp i) (fun i _ => (hr i).2)
    _ = R^(s \ t).card * ∏ _i ∈ t \ s, l := by rw [prod_const, prod_const, mul_pow, hc]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hR hd)
      (prod_le_prod₀ (fun _ _ => hl.le) (fun i _ => (hr i).1)) (prod_nonneg fun _ _ => hl.le)
      (pow_nonneg (zero_le_one.trans hR) _)

private lemma subset_ratio {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hr : ∀ i, 0 < r i) (z : SubsetOut m k) :
    subsetLaw (w*r) k 1 z / subsetLaw w k 1 z =
      subsetWeight r 1 z * E univ k w / E univ k (w*r) := by
  have he : subsetWeight (w*r) 1 z = subsetWeight w 1 z * subsetWeight r 1 z := prod_mul_distrib
  have hk : k ≤ (univ : Finset (Fin m)).card := z.property ▸ card_le_univ z.val
  have hw' := E_pos hk hw
  have hv := E_pos (v := w*r) hk fun i => mul_pos (hw i) (hr i)
  have h := subsetWeight_pos hw (1 : Equiv.Perm (Fin m)) z
  rw [subsetLaw, subsetLaw, E_weight, E_weight, he]
  field_simp

private lemma pure_dir {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i) {l R : ℝ}
    (hl : 0 < l) (hR : 1 ≤ R) (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) (z : SubsetOut m k) :
    let C := R^(min k (m-k))
    subsetLaw (w*r) k 1 z ≤ C * subsetLaw w k 1 z ∧
      (1 < C → subsetLaw (w*r) k 1 z < C * subsetLaw w k 1 z) := by
  intro C
  have hp i := hl.trans_le (hr i).1
  have hq := subsetLaw_pos hw k 1 z
  have hk : k ≤ (univ : Finset (Fin m)).card := z.property ▸ card_le_univ z.val
  have hv := E_pos (v := w*r) hk fun i => mul_pos (hw i) (hp i)
  have h (y : SubsetOut m k) : subsetWeight r 1 z * subsetWeight w 1 y ≤
      C * subsetWeight (w*r) 1 y := by
    rw [show subsetWeight (w*r) 1 y = subsetWeight w 1 y * subsetWeight r 1 y from prod_mul_distrib,
      mul_comm (subsetWeight w 1 y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (subset_factor_le hl hR hr z y) (subsetWeight_pos hw 1 y).le
  rw [← div_le_iff₀ hq, ← div_lt_iff₀ hq, subset_ratio hw hp, div_le_iff₀ hv, div_lt_iff₀ hv,
    ← E_weight, ← E_weight, mul_sum, mul_sum]
  refine ⟨sum_le_sum fun y _ => h y, fun hc => sum_lt_sum (fun y _ => h y) ⟨z, mem_univ _, ?_⟩⟩
  rw [mul_comm (subsetWeight r 1 z), show subsetWeight w 1 z * subsetWeight r 1 z =
    subsetWeight (w*r) 1 z from prod_mul_distrib.symm]
  exact lt_mul_of_one_lt_left (subsetWeight_pos (w := w*r) (fun i => mul_pos (hw i) (hp i)) 1 z) hc

/-- Both pointwise inequalities. For `R > 1` neither is attained if `0 < k < m`.
Selecting all positions gives equality. -/
theorem subset_pure {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i) {l R : ℝ}
    (hl : 0 < l) (hR : 1 ≤ R) (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) (z : SubsetOut m k) :
    let P := subsetLaw (w*r) k 1 z
    let Q := subsetLaw w k 1 z
    let C := R^(min k (m-k))
    P ≤ C*Q ∧ Q ≤ C*P ∧ (1 < R → 0 < k → k < m → P < C*Q ∧ Q < C*P) ∧
      (k = m → P = Q) := by
  have hp i := hl.trans_le (hr i).1
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hp i)
  have h₁ := pure_dir hw hl hR hr z
  have h₂ := pure_dir hv (inv_pos.mpr (mul_pos (zero_lt_one.trans_le hR) hl))
    hR (inverse_range hl hR hr) z
  rw [show w*r*r⁻¹ = w by ext i; simp [(hp i).ne']] at h₂
  refine ⟨h₁.1, h₂.1, fun h hk hm => ?_, fun he => ?_⟩
  · have hc := one_lt_pow₀ h (show min k (m-k) ≠ 0 by omega)
    exact ⟨h₁.2 hc, h₂.2 hc⟩
  · exact le_antisymm (by simpa [he] using h₁.1) (by simpa [he] using h₂.1)

open Filter Topology

/-- All likelihood ratios at one fixed output, with a fixed interval for the factors. -/
def pureRatios (z : SubsetOut m k) (l R : ℝ) : Set ℝ :=
  {d | ∃ w r : Fin m → ℝ, (∀ i, 0 < w i) ∧ (∀ i, l ≤ r i ∧ r i ≤ R*l) ∧
    d = subsetLaw (w*r) k 1 z / subsetLaw w k 1 z}

private lemma E_continuous (s : Finset ι) (k : ℕ) {v : ℝ → ι → ℝ}
    (hv : ∀ i, Continuous fun x => v x i) : Continuous fun x => E s k (v x) := by
  simp only [E_eq]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => hv i

/-- At any fixed output, ratios approach the pure bound. Give `min k (m-k)`
positions of this output the upper factor and weight `1/(n+1)`. -/
theorem pure_approach (z : SubsetOut m k) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ pureRatios z l R) ∧
      Tendsto u atTop (𝓝 (R^(min k (m-k)))) := by
  let d := min k (m-k)
  obtain ⟨s, hs, hd⟩ := exists_subset_card_eq (s := z.val) (n := d)
    (by rw [z.property]; exact min_le_left _ _)
  have hk := z.property.ge.trans (card_le_univ z.val)
  rw [Fintype.card_fin] at hk
  have hsk : k ≤ sᶜ.card := by rw [card_compl, Fintype.card_fin, hd]; unfold d; omega
  obtain ⟨y, hy, hyk⟩ := exists_subset_card_eq hsk
  let w (x : ℝ) (i : Fin m) := if i ∈ s then x else 1
  let r (i : Fin m) := l * (if i ∈ s then R else 1)
  have hr : ∀ i, l ≤ r i ∧ r i ≤ R*l := by
    have h := le_mul_of_one_le_left hl.le hR
    intro i
    by_cases hi : i ∈ s <;> simp [r, hi, mul_comm l R, h]
  have hp i := hl.trans_le (hr i).1
  have hw {x : ℝ} (hx : 0 < x) (i) : 0 < w x i := by unfold w; split <;> positivity
  have h₀ : 0 < E univ k (w 0) := by
    rw [E_eq]
    refine sum_pos' (fun _ _ => prod_nonneg fun i _ => ?_)
      ⟨y, mem_powersetCard_univ.mpr hyk, prod_pos fun i hi => ?_⟩
    · unfold w
      split <;> norm_num
    · simp [w, mem_compl.mp (hy hi)]
  have h₁ : E univ k (w 0 * r) = l^k * E univ k (w 0) := by
    have he : w 0 * r = fun i => l * w 0 i := by
      ext i
      by_cases hi : i ∈ s <;> simp [w, r, hi]
    rw [he, E_scale]
  have hz : subsetWeight r 1 z = l^k * R^d := by
    change (∏ i ∈ z.val, l * (if i ∈ s then R else 1)) = _
    rw [prod_mul_distrib, prod_const, z.property, prod_ite_mem, inter_eq_right.mpr hs,
      prod_const, hd]
  let g (x : ℝ) := subsetWeight r 1 z * E univ k (w x) / E univ k (w x * r)
  have cw : ∀ i, Continuous fun x => w x i := by
    intro i
    by_cases hi : i ∈ s <;> simp [w, hi] <;> fun_prop
  have cg : ContinuousAt g 0 := by
    have cv : ∀ i, Continuous fun x => (w x * r) i := fun i => (cw i).mul continuous_const
    exact (continuous_const.mul (E_continuous univ k cw)).continuousAt.div
      (E_continuous univ k cv).continuousAt (by rw [h₁]; positivity)
  have hg : g 0 = R^d := by
    unfold g
    rw [hz, h₁]
    field_simp
  refine ⟨fun n => g (1/((n : ℝ)+1)), fun n => ?_, ?_⟩
  · have hn : 0 < 1/((n : ℝ)+1) := by positivity
    exact ⟨_, r, hw hn, hr, (subset_ratio (hw hn) hp z).symm⟩
  · change Tendsto _ _ (𝓝 (R^d))
    rw [← hg]
    exact cg.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

private lemma pureRatios_inverse (z : SubsetOut m k) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) :
    Inv.inv '' pureRatios z l R ⊆ pureRatios z (R*l)⁻¹ R := by
  rintro _ ⟨_, ⟨w, r, hw, hr, rfl⟩, rfl⟩
  have hp i := hl.trans_le (hr i).1
  refine ⟨w*r, r⁻¹, fun i => mul_pos (hw i) (hp i), inverse_range hl hR hr, ?_⟩
  rw [show w*r*r⁻¹ = w by ext i; simp [(hp i).ne'], inv_div]

/-- The least uniform constant at any fixed output, for each direction separately. -/
theorem subset_pure_isLUB (z : SubsetOut m k) {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) :
    let C := R^(min k (m-k))
    IsLUB (pureRatios z l R) C ∧ IsLUB (Inv.inv '' pureRatios z l R) C := by
  have forward {a : ℝ} (ha : 0 < a) : IsLUB (pureRatios z a R) (R^(min k (m-k))) := by
    obtain ⟨u, hu, ht⟩ := pure_approach z ha hR
    refine ⟨?_, fun _ h => le_of_tendsto' ht fun n => h (hu n)⟩
    rintro _ ⟨w, r, hw, hr, rfl⟩
    exact (div_le_iff₀ (subsetLaw_pos hw k 1 z)).mpr (subset_pure hw ha hR hr z).1
  have hR' := zero_lt_one.trans_le hR
  have ha := inv_pos.mpr (mul_pos hR' hl)
  have he : Inv.inv '' pureRatios z l R = pureRatios z (R*l)⁻¹ R := by
    refine Set.Subset.antisymm (pureRatios_inverse z hl hR) ?_
    intro x hx
    have hi := pureRatios_inverse z ha hR (Set.mem_image_of_mem Inv.inv hx)
    rw [show (R*(R*l)⁻¹)⁻¹ = l by field_simp] at hi
    exact ⟨x⁻¹, hi, inv_inv _⟩
  rw [he]
  exact ⟨forward hl, forward ha⟩

open PairSelection

/-- Comparison with the pair bound, using its separate value for three positions. -/
theorem pair_comparison (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (if m = 3 then log ((1+cosh t)/2) else 2*log (pairFactor m (cosh t))) ≤
      2*(min 2 (m-2) : ℕ)*log (cosh (t/2)) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with h | h | h
  · norm_num [h, pairFactor]
  · have e := cosh_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at e
    rw [show (1+cosh t)/2 = cosh (t/2)^2 by linarith only [e, cosh_sq (t/2)], log_pow]
    norm_num [h]
  rw [ite_eq_right (by omega), min_eq_left (by omega)]
  have h₄ : 4 ≤ m+m := by omega
  obtain ⟨w, r, l, hw, hl, hr, he⟩ :=
    (pair_divergence_isGreatest h₄ ⟨m, rfl⟩ ht).1
  refine (pairFactor_log_mono hm (show m ≤ m+m by omega) t).trans ?_
  rw [he]
  have hb := (subset_privacy (k := 2) (by omega : 2 ≤ m+m) hw hl ht hr).1
  simpa only [min_eq_left (show 2 ≤ m+m-2 by omega)] using hb

end

end DPLean.SubsetSelection
