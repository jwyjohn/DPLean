import DPLean.Prediction.FixedOrderMixing
import DPLean.PostTraining.ReversedRanking
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Selecting an unordered pair at Rényi order two

For fixed drafts, an even number `m ≥ 4` of eligible positions and commit size two,
the exact worst case of the selection term over positive product weights with
factor ratio at most `exp t`, `t ≥ 0`, is `2 * log (pairFactor m (cosh t))`.
Here `pairFactor m y = 1 + (m - 2) / (2 * (m - 1)) * (y - 1)`.

## Modelling choices

| Choice | Setting |
| --- | --- |
| Adjacency | The weights `w` against the weights `w * r` on the same finite set, with all factors in `[l, R * l]`. No data set is in Lean. |
| Observer | The selected unordered pair of positions only. The drafts are fixed. |
| Sampling | One draw of two distinct positions. The mass of a pair is proportional to the product of its two weights. |
| Construction | At even sizes `m ≥ 4`: `r = R` on half of the positions, `r = 1` on the other half, and `w = 1 / r`. |

## Results

* `pairSum_formula` gives the pair sum as half the difference between the square
  of the total and the sum of squares. Write `Z` for this sum.
* `pairSum_le` holds on every finite type of size `m ≥ 2`. Assume positive weights
  `w i`, `l > 0`, `R ≥ 1` and `l ≤ r i ≤ R*l` at every position. Then
  `Z(w*r^2) Z(w) ≤ pairFactor m ((R + R⁻¹)/2)^2 Z(w*r)^2`.
* `pairSum_attained` gives an existence statement for every even `m ≥ 4` and
  `R ≥ 1`. It takes `l = 1`, with `r` equal to `R` on half the positions and
  `1` elsewhere, and `w = 1/r`. For `m ≥ 4` and `R > 1` under the hypotheses
  of `pairSum_le`, `pairSum_eq_iff` characterizes equality by an equal split
  between `l` and `R*l` and constant `w*r`. It uses decidable equality on positions.
* `pairSum_three_le` and `pairSum_three_attained` give the sharp multiplier
  `(1 + (R + R⁻¹)/2)/2` for `m = 3` under the same weight and interval assumptions
  as `pairSum_le`, with the witness at `l = 1`. For `m = 2`, `pairSum_two` gives
  the identity with multiplier `1`, and `pair_privacy_two` gives zero divergence
  on `Fin 2` for any positive weights and factors.
* On `Fin m` with `m ≥ 2`, `pair_isLaw` gives normalization for positive weights.
  For positive weights and factors, `pairMoment_formula` and `pair_divergence`
  give the moment `Z(w*r^2) Z(w) / Z(w*r)^2` and its logarithm. With the
  hypotheses of `pairSum_le` and `R = exp t`, `t ≥ 0`, `pair_privacy` bounds
  both moments by `pairFactor m (cosh t)^2` and both divergences by its logarithm.
* `pair_divergence_isGreatest` gives the exact worst case for the divergence on `Fin m`,
  for even `m ≥ 4` and `t ≥ 0`.
* `pairFactor_log_le` bounds the latter by `min (2*t) (t^2)` for `m ≥ 2`, `t ≥ 0`.
  `pairFactor_mono` and `pairFactor_log_mono` give monotonicity for `2 ≤ m ≤ n`
  and every real `t`.

## Proof

Hold the tilted weights `v = w*r` fixed. The numerator is `Z(v*r) Z(v/r)`.
With at least three positions, changing a single interior factor to a suitable
endpoint strictly increases this product. At the endpoints, group the pairs
by how many positions belong to the upper class. Cauchy's inequality in each
class bounds the product of the two internal pair sums. Comparing coefficients
of `H = (R + R⁻¹)/2 - 1` and `H^2` gives the bound for `m ≥ 4`. Equality in the
quadratic term forces balance and equality in Cauchy's inequality. The reverse
direction uses weights `w*r` and reciprocal factors.

## Reading and prior work (not in Lean)

In DP-Diffuse, arXiv 2612.33609v1, Definition 2 compares a document with its own
public redaction. This is not a relation between data sets that differ in the records of one patient. Read Algorithm 1 and
Eq. (16) at fixed history and drafts, with normalization `Δ_U = 1`. The experiments
use commit size two and order two. For public and mixed draft scores `a i` and
`s i`, the public weights are `exp ((κ + η/2) * a i / 2)`. The factors are
`exp (η * (s i - a i) / 4)`. For `η ≥ 0` and `|s i - a i| ≤ Δ`, take
`t = η * Δ / 2` with the score bound of Lemma 2. At order two, Lemma 3 gives `min (2*t) (t^2)`
for the selection term in Proposition 1 and Theorem 2. The paper's bounds stay valid.

PARTLY KNOWN; a small exact answer. The log likelihood ratio of two pair laws has range
at most `2*t`. For this range the sharp bound at order two over all laws is
`2 * log (cosh t)`. It is KNOWN: Theorem 26 of arXiv 2510.25746v1 (bounded-range
mechanisms) and Corollary 5 of arXiv 2610.19573v1 (posterior sampling), both at order
two. These sources do not treat pairs. The sharp product-weight formula for
even sizes: NOT FOUND in the search of 29 December 2026.

## Limits (not in Lean)

The abstract inequality does not model the decoder. It gives no attainment
claim for the experimental parameters, no sharp trajectory bound and no
assessment of the document certificate. At odd sizes above three and for `R > 1` the bound is strict, by `pairSum_eq_iff`; the sharp value there is outside the result.
-/

open Finset Real DPLean.ReversedRanking

namespace DPLean.PairSelection

noncomputable section

variable {ι : Type*}

private def inside (s : Finset ι) (v : ι → ℝ) : ℝ :=
  ((∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2) / 2

private lemma inside_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (v : ι → ℝ) :
    inside (insert i s) v = inside s v + v i * ∑ j ∈ s, v j := by
  simp only [inside, sum_insert hi]
  ring

private lemma inside_eq (s : Finset ι) (v : ι → ℝ) :
    inside s v = ∑ z ∈ s.powersetCard 2, ∏ i ∈ z, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inside, show (∅ : Finset ι).powersetCard 2 = ∅ by simp]
  | @insert i s hi ih =>
    have hd : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert i)) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨t, _, rfl⟩ := mem_image.mp hz'
      exact hi ((mem_powersetCard.mp hz).1 (mem_insert_self _ _))
    have hj : ∀ t ∈ s.powersetCard 1, i ∉ t :=
      fun _ ht h => hi ((mem_powersetCard.mp ht).1 h)
    have hinj : Set.InjOn (fun t : Finset ι => insert i t) (s.powersetCard 1 : Set (Finset ι)) := by
      intro a ha b hb hab
      simpa [hj a ha, hj b hb] using congrArg (fun u : Finset ι => u.erase i) hab
    rw [inside_insert hi, ih, powersetCard_succ_insert hi 1, sum_union hd, sum_image hinj,
      powersetCard_one, sum_map, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj' => ?_
    have h : i ≠ j := by rintro rfl; exact hi hj'
    simp [h]

private lemma inside_nonneg (s : Finset ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i) : 0 ≤ inside s v := by
  rw [inside_eq]
  exact sum_nonneg fun _ _ => prod_nonneg fun i _ => (hv i).le

private lemma inside_pos {s : Finset ι} (hs : 2 ≤ s.card) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < inside s v := by
  rw [inside_eq]
  exact sum_pos (fun _ _ => prod_pos fun i _ => hv i) (powersetCard_nonempty.mpr hs)

variable [Fintype ι]

/-- Sum of products of weights over all unordered pairs of distinct positions. -/
def pairSum (v : ι → ℝ) : ℝ := inside univ v

/-- The square of the total counts each distinct pair twice, in addition to the diagonal. -/
theorem pairSum_formula (v : ι → ℝ) :
    pairSum v = ((∑ i, v i)^2 - ∑ i, v i^2) / 2 := rfl

private lemma pairSum_pos (hm : 2 ≤ Fintype.card ι) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    0 < pairSum v := inside_pos (by simpa using hm) hv

/-- The square root of the moment bound, with argument `(R + R⁻¹) / 2`. -/
def pairFactor (m : ℕ) (y : ℝ) : ℝ := 1 + ((m : ℝ) - 2) / (2 * (m - 1)) * (y - 1)

/-! ## Moving a single factor to an endpoint at fixed tilted weights -/

private def joint (v r : ι → ℝ) := pairSum (v * r) * pairSum (v / r)

private lemma joint_eq (w : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    joint (w * r) r = pairSum (w * r ^ 2) * pairSum w := by
  have e : w * r / r = w := by
    ext i
    simp [(hr i).ne']
  rw [joint, e, pow_two, mul_assoc]

private lemma step_lt {a b c d x y : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (hy : 0 < y) (hne : y ≠ x) (hs : 0 ≤ (y - x) * (b*c*x^2 - a*d)) :
    (a + b*x) * (c + d/x) < (a + b*y) * (c + d/y) := by
  apply lt_of_sub_pos
  rw [show (a + b*y) * (c + d/y) - (a + b*x) * (c + d/x) =
      ((y - x) * (b*c*x^2 - a*d) + b*c*x*(y - x)^2) / (x*y) by field_simp; ring]
  exact div_pos (add_pos_of_nonneg_of_pos hs
    (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))) (by positivity)

private lemma pairSum_change [DecidableEq ι] (z f : ι → ℝ) (i : ι)
    (he : ∀ j, j ≠ i → z j = f j) :
    pairSum z = inside (univ.erase i) f + z i * ∑ j ∈ univ.erase i, f j := by
  have h : ∀ j ∈ univ.erase i, z j = f j := fun j hj => he j (mem_erase.mp hj).1
  have h₂ : ∀ j ∈ univ.erase i, z j ^ 2 = f j ^ 2 := fun j hj => by rw [h j hj]
  conv_lhs => rw [pairSum, ← insert_erase (mem_univ i), inside_insert (notMem_erase _ _)]
  rw [inside, inside, sum_congr rfl h, sum_congr rfl h₂]

private lemma improve [DecidableEq ι] (hm : 3 ≤ Fintype.card ι)
    {v r : ι → ℝ} (hv : ∀ i, 0 < v i) (hr : ∀ i, 0 < r i)
    (i : ι) {l h : ℝ} (hl : 0 < l) (hi : l < r i) (hi' : r i < h) :
    ∃ y, (y = l ∨ y = h) ∧ joint v r < joint v (Function.update r i y) := by
  let s := univ.erase i
  let a := inside s (v * r)
  let b := v i * ∑ j ∈ s, (v * r) j
  let c := inside s (v / r)
  let d := v i * ∑ j ∈ s, (v / r) j
  have hs : 2 ≤ s.card := by simp [s, card_erase_of_mem]; omega
  have hb : 0 < b := mul_pos (hv i) (sum_pos (fun j _ => mul_pos (hv j) (hr j))
    (card_pos.mp (by omega : 0 < s.card)))
  have hc : 0 < c := inside_pos hs fun j => div_pos (hv j) (hr j)
  have eval (y : ℝ) : joint v (Function.update r i y) = (a + b*y) * (c + d/y) := by
    rw [joint, pairSum_change _ (v*r) i (by intro j hj; simp [hj]),
      pairSum_change _ (v/r) i (by intro j hj; simp [hj])]
    simp only [Pi.mul_apply, Pi.div_apply, Function.update_self]
    dsimp [a, b, c, d, s]
    ring
  have base := eval (r i)
  rw [Function.update_eq_self] at base
  rw [base]
  rcases le_total (a*d) (b*c*r i^2) with hs' | hs'
  · refine ⟨h, .inr rfl, ?_⟩
    rw [eval]
    exact step_lt hb hc (hr i) ((hr i).trans hi') hi'.ne'
      (mul_nonneg (sub_nonneg.mpr hi'.le) (sub_nonneg.mpr hs'))
  · refine ⟨l, .inl rfl, ?_⟩
    rw [eval]
    exact step_lt hb hc (hr i) hl hi.ne
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi.le) (sub_nonpos.mpr hs'))

omit [Fintype ι] in
private lemma update_bounds [DecidableEq ι] {r : ι → ℝ} {l h y : ℝ}
    (hr : ∀ i, l ≤ r i ∧ r i ≤ h) (i : ι) (hy : y = l ∨ y = h) :
    ∀ j, l ≤ Function.update r i y j ∧ Function.update r i y j ≤ h := by
  intro j
  by_cases e : j = i
  · have lh := (hr i).1.trans (hr i).2
    rcases hy with rfl | rfl <;> simp [e, lh]
  simpa [e] using hr j

private lemma reduce [DecidableEq ι] (hm : 3 ≤ Fintype.card ι) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {l h K : ℝ} (hl : 0 < l)
    (bound : ∀ r : ι → ℝ, (∀ i, r i = l ∨ r i = h) → joint v r ≤ K)
    (s : Finset ι) (r : ι → ℝ) (hr : ∀ i, l ≤ r i ∧ r i ≤ h)
    (hout : ∀ i ∉ s, r i = l ∨ r i = h) : joint v r ≤ K := by
  induction s using Finset.induction_on generalizing r with
  | empty => exact bound r (fun i => hout i (notMem_empty _))
  | @insert i s _ ih =>
    by_cases he : r i = l ∨ r i = h
    · exact ih r hr fun j hj => by
        by_cases e : j = i
        · exact e.symm ▸ he
        exact hout j (by simp [e, hj])
    push Not at he
    obtain ⟨y, hy, hlt⟩ := improve hm hv (fun j => hl.trans_le (hr j).1) i hl
      (lt_of_le_of_ne (hr i).1 he.1.symm) (lt_of_le_of_ne (hr i).2 he.2)
    refine hlt.le.trans (ih _ (update_bounds hr i hy) ?_)
    intro j hj
    by_cases e : j = i
    · simpa [e] using hy
    simpa [e] using hout j (by simp [e, hj])

/-! ## The two classes of positions -/

private lemma class_partition [DecidableEq ι] {f : ι → ℝ} {l h : ℝ}
    (hf : ∀ i, f i = l ∨ f i = h) :
    ∃ s : Finset ι, (∀ i ∈ s, f i = h) ∧ (∀ i ∈ sᶜ, f i = l) := by
  refine ⟨univ.filter (fun i => f i = h), fun i hi => (mem_filter.mp hi).2, ?_⟩
  exact fun i hi => (hf i).resolve_right fun e =>
    mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, e⟩)

private lemma pairSum_split [DecidableEq ι] (v : ι → ℝ) (s : Finset ι) :
    pairSum v = inside s v + inside sᶜ v + (∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i := by
  rw [pairSum, inside, inside, inside, ← sum_add_sum_compl s v,
    ← sum_add_sum_compl s (fun i => v i ^ 2)]
  ring

private lemma weighted [DecidableEq ι] (v r : ι → ℝ) (s : Finset ι) {a b : ℝ}
    (ha : ∀ i ∈ s, r i = a) (hb : ∀ i ∈ sᶜ, r i = b) :
    pairSum (v * r) = inside s v * a^2 + inside sᶜ v * b^2 +
      ((∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i) * (a*b) := by
  have h (t : Finset ι) (x : ℝ) (hx : ∀ i ∈ t, r i = x) :
      (∑ i ∈ t, (v*r) i) = (∑ i ∈ t, v i)*x ∧ inside t (v*r) = inside t v*x^2 := by
    have h₁ : (∑ i ∈ t, (v*r) i) = (∑ i ∈ t, v i)*x := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [hx i hi]
    have h₂ : (∑ i ∈ t, (v*r) i ^ 2) = (∑ i ∈ t, v i ^ 2)*x^2 := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [hx i hi, mul_pow]
    refine ⟨h₁, ?_⟩
    rw [inside, inside, h₁, h₂]
    ring
  rw [pairSum_split _ s, (h s a ha).1, (h s a ha).2, (h sᶜ b hb).1, (h sᶜ b hb).2]
  ring

private def expansion (P N X H : ℝ) :=
  (P+N+X)^2 + 2*H*(X*(P+N)+4*P*N) + H^2*(4*P*N)

private lemma joint_split [DecidableEq ι] (v r : ι → ℝ) (s : Finset ι) {R l : ℝ}
    (hR : 0 < R) (hl : 0 < l) (ha : ∀ i ∈ s, r i = R*l) (hb : ∀ i ∈ sᶜ, r i = l) :
    joint v r = expansion (inside s v) (inside sᶜ v)
      ((∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i) ((R + R⁻¹)/2 - 1) := by
  have e (P N X : ℝ) :
      (P*(R*l)^2 + N*l^2 + X*(R*l*l)) *
      (P*((R*l)⁻¹)^2 + N*(l⁻¹)^2 + X*((R*l)⁻¹*l⁻¹)) =
        expansion P N X ((R + R⁻¹)/2 - 1) := by
    unfold expansion
    field_simp
    ring
  rw [joint, weighted v r s ha hb, div_eq_mul_inv,
    weighted v r⁻¹ s (a := (R*l)⁻¹) (b := l⁻¹)
      (fun i hi => by simp [ha i hi]) (fun i hi => by simp [hb i hi])]
  exact e _ _ _

omit [Fintype ι] in
private lemma class_bound (s : Finset ι) (v : ι → ℝ) :
    2 * inside s v * s.card ≤ (s.card - 1 : ℝ) * (∑ i ∈ s, v i)^2 := by
  unfold inside
  linarith only [sq_sum_le_card_mul_sum_sq (s := s) (f := v)]

private lemma count_bound {a b m : ℝ} (hm : 4 ≤ m) (hab : a+b = m) :
    (a-1)*(b-1) ≤ ((m-2)/m)^2*(a*b) := by
  have h : 0 < m := by linarith
  subst m
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ a+b-1 by linarith) (sq_nonneg (a-b))]

private lemma mixed_bound [DecidableEq ι] (hm : 4 ≤ Fintype.card ι)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (s : Finset ι) :
    4 * inside s v * inside sᶜ v ≤ (((Fintype.card ι : ℝ)-2)/Fintype.card ι)^2 *
      ((∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i)^2 := by
  by_cases hs : s = ∅
  · simp [hs, inside]
  by_cases ht : sᶜ = ∅
  · simp [ht, inside]
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  have ht' : 0 < (sᶜ.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  have hc := count_bound (m := (Fintype.card ι : ℝ)) (a := s.card) (b := sᶜ.card)
    (by exact_mod_cast hm) (by exact_mod_cast card_add_card_compl s)
  have h₁ := class_bound s v
  have h₂ := class_bound sᶜ v
  have h₃ := inside_nonneg s hv
  have h₄ := inside_nonneg sᶜ hv
  have h₅ := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)
  apply le_of_mul_le_mul_right _ (mul_pos hs' ht')
  refine le_trans (le_trans (le_of_eq ?_) h₅) ?_
  · ring
  · convert mul_le_mul_of_nonneg_right hc (sq_nonneg ((∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i)) using 1 <;> ring

private lemma coefficients {u c p q X : ℝ} (hu : 1/2 ≤ u) (hc : (1+u)*c = u)
    (hp : 0 ≤ p) (hX : 0 ≤ X) (hq : q ≤ p^2) (hmix : q ≤ u^2 * X^2) :
    X*p + q ≤ c*(p+X)^2 ∧ q ≤ (c*(p+X))^2 := by
  have hu' : 0 < u := by linarith
  have hu₁ : 0 < 1+u := by positivity
  have e : (1+u) * (c*(p+X)) = u*(p+X) := by rw [← mul_assoc, hc]
  rcases le_total p (u*X) with h | h
  · have hpc : p ≤ c*(p+X) := by
      apply le_of_mul_le_mul_left _ hu₁
      linarith only [e, h]
    exact ⟨by linarith only [hq, mul_le_mul_of_nonneg_right hpc (add_nonneg hp hX)],
      hq.trans (pow_le_pow_left₀ hp hpc 2)⟩
  · have hxc : u*X ≤ c*(p+X) := by
      apply le_of_mul_le_mul_left _ hu₁
      linarith only [e, mul_le_mul_of_nonneg_left h hu'.le]
    refine ⟨?_, hmix.trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hxc 2)⟩
    apply le_of_mul_le_mul_left _ hu₁
    rw [← mul_assoc, hc]
    have haux : 0 ≤ u*p + (u^2+u-1)*X := by
      have h₂ : 0 ≤ 2*u-1 := by linarith
      linarith only [mul_le_mul_of_nonneg_left h hu'.le,
        mul_nonneg (mul_nonneg h₂ hu₁.le) hX]
    linarith only [mul_nonneg (sub_nonneg.mpr h) haux,
      mul_le_mul_of_nonneg_left hmix hu₁.le]

private lemma expansion_le {m P N X H : ℝ} (hm : 4 ≤ m) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hX : 0 ≤ X) (hH : 0 ≤ H) (hmix : 4*P*N ≤ ((m-2)/m)^2 * X^2) :
    expansion P N X H ≤ (1 + (m-2)/(2*(m-1))*H)^2 * (P+N+X)^2 := by
  have hm' : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have hu : 1/2 ≤ (m-2)/m := by rw [le_div_iff₀ hm']; linarith
  have hc : (1+(m-2)/m)*((m-2)/(2*(m-1))) = (m-2)/m := by field_simp; ring
  obtain ⟨h₁, h₂⟩ := coefficients hu hc (add_nonneg hP hN) hX
    (by linarith only [sq_nonneg (P-N)] : 4*P*N ≤ (P+N)^2) hmix
  unfold expansion
  linarith only [mul_le_mul_of_nonneg_left h₁ hH, mul_le_mul_of_nonneg_left h₂ (sq_nonneg H)]

private lemma height {R : ℝ} (hR : 1 ≤ R) : 0 ≤ (R + R⁻¹)/2 - 1 := by
  have hR' : 0 < R := by linarith
  field_simp
  nlinarith [sq_nonneg (R-1)]

private lemma joint_le (hm : 4 ≤ Fintype.card ι) {v r : ι → ℝ} (hv : ∀ i, 0 < v i)
    {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    joint v r ≤ pairFactor (Fintype.card ι) ((R + R⁻¹)/2) ^ 2 * pairSum v ^ 2 := by
  classical
  refine reduce (by omega) hv hl ?_ univ r hr (by simp)
  intro f hf
  obtain ⟨s, ha, hb⟩ := class_partition hf
  rw [joint_split v f s (by linarith : 0 < R) hl ha hb, pairSum_split v s]
  exact expansion_le (by exact_mod_cast hm : 4 ≤ (Fintype.card ι : ℝ))
    (inside_nonneg s hv) (inside_nonneg sᶜ hv)
    (mul_nonneg (sum_nonneg fun i _ => (hv i).le) (sum_nonneg fun i _ => (hv i).le))
    (height hR) (mixed_bound hm hv s)

/-! ## Small sizes and the common bound -/

omit [Fintype ι] in
private lemma inside_zero {s : Finset ι} (hs : s.card < 2) (v : ι → ℝ) :
    inside s v = 0 := by rw [inside_eq, powersetCard_eq_empty.mpr hs, sum_empty]

/-- With two positions the numerator equals the squared normalizer. -/
theorem pairSum_two (hm : Fintype.card ι = 2) (w r : ι → ℝ) :
    pairSum (w*r^2) * pairSum w = pairSum (w*r)^2 := by
  have e : (univ : Finset ι).powersetCard 2 = {univ} := by
    rw [← hm, ← card_univ, powersetCard_self]
  simp only [pairSum, inside_eq, e, sum_singleton, Pi.mul_apply, Pi.pow_apply,
    prod_mul_distrib, prod_pow]
  ring

/-- The upper bound for three positions uses the unsquared factor `(1 + cosh t)/2`
when `R = exp t`. -/
theorem pairSum_three_le (hm : Fintype.card ι = 3) {w r : ι → ℝ} (hw : ∀ i, 0 < w i)
    {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    pairSum (w*r^2) * pairSum w ≤ (1 + (R + R⁻¹)/2)/2 * pairSum (w*r)^2 := by
  classical
  have hr' : ∀ i, 0 < r i := fun i => hl.trans_le (hr i).1
  let v := w*r
  have hv : ∀ i, 0 < v i := fun i => mul_pos (hw i) (hr' i)
  rw [← joint_eq w hr']
  refine reduce hm.ge hv hl ?_ univ r hr (by simp)
  intro f hf
  obtain ⟨s, ha, hb⟩ := class_partition hf
  have hzero : 4 * inside s v * inside sᶜ v = 0 := by
    have := card_add_card_compl s
    rcases (by omega : s.card < 2 ∨ sᶜ.card < 2) with h | h <;> simp [inside_zero h]
  rw [joint_split v f s (by linarith : 0 < R) hl ha hb, pairSum_split v s, expansion, hzero]
  linarith only [mul_nonneg (height hR)
    (sq_nonneg (inside s v + inside sᶜ v - (∑ i ∈ s, v i) * ∑ i ∈ sᶜ, v i))]

omit [Fintype ι] in
private lemma inside_const (s : Finset ι) {v : ι → ℝ} {x : ℝ} (h : ∀ i ∈ s, v i = x) :
    (∑ i ∈ s, v i) = s.card*x ∧ inside s v = ((s.card*x)^2 - s.card*x^2)/2 := by
  have h₁ : (∑ i ∈ s, v i) = s.card*x := by rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  refine ⟨h₁, ?_⟩
  rw [inside, h₁, sum_congr rfl (show ∀ i ∈ s, v i ^ 2 = x ^ 2 from
    fun i hi => by rw [h i hi]), sum_const, nsmul_eq_mul]

/-- Attainment for three positions by giving one position half the tilted weight
of each of the other two. -/
theorem pairSum_three_attained (hm : Fintype.card ι = 3) {R : ℝ} (hR : 1 ≤ R) :
    ∃ w r : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, r i = 1 ∨ r i = R) ∧
      pairSum (w*r^2) * pairSum w = (1 + (R + R⁻¹)/2)/2 * pairSum (w*r)^2 := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := 1)
    (by rw [card_univ, hm]; norm_num)
  have ht : sᶜ.card = 2 := by have := card_add_card_compl s; omega
  let r : ι → ℝ := fun i => if i ∈ s then R else 1
  let v : ι → ℝ := fun i => if i ∈ s then 1 else 2
  have hR' : 0 < R := by linarith
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; split <;> positivity
  have hv : ∀ i, 0 < v i := fun i => by dsimp [v]; split <;> positivity
  refine ⟨v/r, r, fun i => div_pos (hv i) (hr i), fun i => ?_, ?_⟩
  · dsimp [r]
    split <;> simp
  obtain ⟨h₁, h₂⟩ := inside_const s (v := v) (x := 1) fun i hi => by simp [v, hi]
  obtain ⟨h₃, h₄⟩ := inside_const sᶜ (v := v) (x := 2) fun i hi => by simp [v, mem_compl.mp hi]
  rw [← joint_eq _ hr, show v/r*r = v by ext i; simp [(hr i).ne'],
    joint_split v r s hR' zero_lt_one (fun i hi => by simp [r, hi])
      (fun i hi => by simp [r, mem_compl.mp hi]),
    pairSum_split v s, h₁, h₂, h₃, h₄, hs, ht, expansion]
  norm_num
  ring

/-- For any finite type with at least two positions, the factors can vary over
`[l, R*l]`, with `l > 0` and `R ≥ 1`. All position weights are positive. -/
theorem pairSum_le (hm : 2 ≤ Fintype.card ι) {w r : ι → ℝ} (hw : ∀ i, 0 < w i)
    {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    pairSum (w * r ^ 2) * pairSum w ≤
      pairFactor (Fintype.card ι) ((R + R⁻¹)/2) ^ 2 * pairSum (w * r) ^ 2 := by
  rcases (by omega : Fintype.card ι = 2 ∨ Fintype.card ι = 3 ∨ 4 ≤ Fintype.card ι) with h | h | h
  · rw [pairSum_two h, h]
    norm_num [pairFactor]
  · refine (pairSum_three_le h hw hl hR hr).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [h, pairFactor]
    norm_num
    nlinarith only [sq_nonneg ((R+R⁻¹)/2-1)]
  have hr' : ∀ i, 0 < r i := fun i => hl.trans_le (hr i).1
  rw [← joint_eq w hr']
  exact joint_le h (fun i => mul_pos (hw i) (hr' i)) hl hR hr

/-! ## Attainment and equality conditions -/

private lemma balanced_scalar {m : ℝ} (hm : 4 ≤ m) (x H : ℝ) :
    let P := ((m/2*x)^2 - m/2*x^2)/2
    let X := (m/2*x)*(m/2*x)
    expansion P P X H = (1 + (m-2)/(2*(m-1))*H)^2 * (P+P+X)^2 := by
  intro P X
  have e : (m-2)/(2*(m-1)) * (P+P+X) = 2*P := by
    have h₁ : 0 < m-1 := by linarith
    dsimp [P, X]
    field_simp
    ring
  rw [← mul_pow, add_mul, one_mul, mul_right_comm _ H, e, expansion]
  ring

private lemma joint_balanced [DecidableEq ι] (hm : 4 ≤ Fintype.card ι)
    (s : Finset ι) (hs : s.card = sᶜ.card) (x : ℝ) (r : ι → ℝ) {l R : ℝ}
    (hl : 0 < l) (hR : 0 < R) (ha : ∀ i ∈ s, r i = R*l) (hb : ∀ i ∈ sᶜ, r i = l) :
    joint (fun _ => x) r =
      pairFactor (Fintype.card ι) ((R + R⁻¹)/2) ^ 2 * pairSum (fun _ : ι => x) ^ 2 := by
  have h : (s.card : ℝ) + sᶜ.card = Fintype.card ι := by exact_mod_cast card_add_card_compl s
  have hs' : (s.card : ℝ) = Fintype.card ι / 2 := by rw [← hs] at h; linarith
  rw [joint_split _ r s hR hl ha hb, pairSum_split _ s]
  simp only [inside, sum_const, nsmul_eq_mul, ← hs, hs']
  exact balanced_scalar (by exact_mod_cast hm : 4 ≤ (Fintype.card ι : ℝ)) x _

/-- Attainment by existence. For an even size of at least four and any `R ≥ 1`,
there are positive weights and factors in `{1, R}` attaining the bound. -/
theorem pairSum_attained (hm : 4 ≤ Fintype.card ι) (he : Even (Fintype.card ι))
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ w r : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, r i = 1 ∨ r i = R) ∧
      pairSum (w * r ^ 2) * pairSum w =
        pairFactor (Fintype.card ι) ((R + R⁻¹)/2) ^ 2 * pairSum (w * r) ^ 2 := by
  classical
  obtain ⟨n, hn⟩ := he
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := n)
    (by rw [card_univ]; omega)
  have hsc : s.card = sᶜ.card := by have := card_add_card_compl s; omega
  let r : ι → ℝ := fun i => if i ∈ s then R else 1
  have hR' : 0 < R := by linarith
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; split <;> positivity
  have e : r⁻¹ * r = fun _ => (1 : ℝ) := by ext i; simp [(hr i).ne']
  refine ⟨r⁻¹, r, fun i => inv_pos.mpr (hr i), fun i => ?_, ?_⟩
  · dsimp [r]
    split <;> simp
  rw [← joint_eq _ hr, e]
  exact joint_balanced hm s hsc 1 r zero_lt_one hR' (fun i hi => by simp [r, hi])
    (fun i hi => by simp [r, mem_compl.mp hi])

private lemma expansion_eq_forces {m P N X H : ℝ} (hm : 4 ≤ m) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hX : 0 ≤ X) (hH : 0 < H) (hmix : 4*P*N ≤ ((m-2)/m)^2 * X^2)
    (he : expansion P N X H = (1 + (m-2)/(2*(m-1))*H)^2 * (P+N+X)^2) :
    2*P = (m-2)/m * X ∧ 2*N = (m-2)/m * X := by
  let u := (m-2)/m
  let c := (m-2)/(2*(m-1))
  let S := P+N+X
  have hm' : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have hu : 1/2 ≤ u := by unfold u; rw [le_div_iff₀ hm']; linarith
  have hu' : 0 < u := by linarith
  have hc : (1+u)*c = u := by dsimp [u, c]; field_simp; ring
  have hcs : 0 ≤ c*S := by
    have : 0 ≤ m-2 := by linarith
    dsimp [c, S]
    positivity
  have hp := add_nonneg hP hN
  have hq : 4*P*N ≤ (P+N)^2 := by linarith only [sq_nonneg (P-N)]
  obtain ⟨h₁, h₂⟩ := coefficients hu hc hp hX hq hmix
  have hsq : 4*P*N = (c*S)^2 := by
    refine le_antisymm h₂ ?_
    apply le_of_mul_le_mul_left _ (pow_pos hH 2)
    change expansion P N X H = (1+c*H)^2 * (P+N+X)^2 at he
    unfold expansion at he
    unfold S
    linarith only [he, mul_le_mul_of_nonneg_left h₁ hH.le]
  rw [hsq] at hq hmix
  have hc₁ := (sq_le_sq₀ hcs hp).mp hq
  have hc₂ := (sq_le_sq₀ hcs (mul_nonneg hu'.le hX)).mp (by rw [mul_pow u X]; exact hmix)
  have hsum : (1+u)*(c*S) = u*(P+N+X) := by rw [← mul_assoc, hc]
  have hp' : c*S = P+N := hc₁.antisymm (by
    apply le_of_mul_le_mul_left _ hu'
    linarith only [hsum, hc₂])
  have heq : P+N = u*X := by linarith only [hsum, hp', congrArg (u * ·) hp']
  rw [hp'] at hsq
  have hepn : P = N := by nlinarith only [hsq, sq_nonneg (P-N)]
  change 2*P = u*X ∧ 2*N = u*X
  constructor <;> linarith only [heq, hepn]

private lemma balance_forced {m a b x y : ℝ} (hm : 4 ≤ m) (hab : a+b = m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (h₁ : (m-2)/m*(x*y)*a ≤ (a-1)*x^2) (h₂ : (m-2)/m*(x*y)*b ≤ (b-1)*y^2) :
    a = b ∧ x = y := by
  have hm' : 0 < m := by linarith
  have h₂' : 0 < m-2 := by linarith
  have hmul := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)
  have hcnt : (m-2)^2*(a*b) ≤ m^2*((a-1)*(b-1)) := by
    field_simp at hmul
    linarith only [hmul]
  have he : a = b := by
    have h : (m-1)*(a-b)^2 ≤ 0 := by
      rw [← hab] at hcnt ⊢
      linarith only [hcnt]
    by_contra hne
    exact (mul_pos (by linarith : 0 < m-1) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge h
  have hu : (m-2)/m*a = a-1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hm'.ne']
    rw [← hab, he]
    ring
  rw [← he] at h₂
  have ha' : 0 < a-1 := by linarith
  refine ⟨he, le_antisymm ?_ ?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos ha' hy)
    linarith only [h₂, congrArg (· * (x*y)) hu]
  · apply le_of_mul_le_mul_left _ (mul_pos ha' hx)
    linarith only [h₁, congrArg (· * (x*y)) hu]

private lemma uniform_of_sum_sq {v : ι → ℝ} (hm : 0 < (Fintype.card ι : ℝ))
    (he : (Fintype.card ι : ℝ) * ∑ i, v i ^ 2 = (∑ i, v i)^2) :
    ∃ x : ℝ, v = fun _ => x := by
  let T := ∑ i, v i
  let n : ℝ := Fintype.card ι
  have h : (∑ i, (n*v i - T)^2) = 0 := by
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
    dsimp [n, T]
    linarith only [congrArg ((Fintype.card ι : ℝ) * ·) he]
  refine ⟨T/n, ?_⟩
  ext i
  rw [eq_div_iff hm.ne', mul_comm]
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff _ _).mp h i (mem_univ _))

private lemma balanced_of_joint [DecidableEq ι] (hm : 4 ≤ Fintype.card ι)
    {v r : ι → ℝ} (hv : ∀ i, 0 < v i) {l R : ℝ} (hl : 0 < l) (hR : 1 < R)
    (s : Finset ι) (ha : ∀ i ∈ s, r i = R*l) (hb : ∀ i ∈ sᶜ, r i = l)
    (he : joint v r = pairFactor (Fintype.card ι) ((R + R⁻¹)/2)^2 * pairSum v^2) :
    s.card = sᶜ.card ∧ ∃ x : ℝ, v = fun _ => x := by
  let n : ℝ := Fintype.card ι
  let x := ∑ i ∈ s, v i
  let y := ∑ i ∈ sᶜ, v i
  have hn : 4 ≤ n := by unfold n; exact_mod_cast hm
  have hn' : 0 < n := by linarith
  have hR' : 0 < R := by linarith
  have hH : 0 < (R+R⁻¹)/2-1 := by
    field_simp
    linarith only [sq_pos_of_pos (sub_pos.mpr hR)]
  have hx : 0 ≤ x := sum_nonneg fun i _ => (hv i).le
  have hy : 0 ≤ y := sum_nonneg fun i _ => (hv i).le
  rw [joint_split v r s hR' hl ha hb, pairSum_split v s] at he
  obtain ⟨hP, hN⟩ := expansion_eq_forces hn (inside_nonneg s hv) (inside_nonneg sᶜ hv)
    (mul_nonneg hx hy) hH (mixed_bound hm hv s) he
  have hZ := pairSum_pos (by omega : 2 ≤ Fintype.card ι) hv
  rw [pairSum_split v s] at hZ
  change 0 < inside s v + inside sᶜ v + x*y at hZ
  have hp : 0 < x*y := by
    by_contra! h
    have h₀ : x*y = 0 := le_antisymm h (mul_nonneg hx hy)
    rw [h₀, mul_zero] at hP hN
    linarith
  have hx' : 0 < x := lt_of_le_of_ne hx (fun h => by rw [← h, zero_mul] at hp; exact lt_irrefl _ hp)
  have hy' : 0 < y := lt_of_le_of_ne hy (fun h => by rw [← h, mul_zero] at hp; exact lt_irrefl _ hp)
  have h₁ := class_bound s v
  have h₂ := class_bound sᶜ v
  rw [hP] at h₁
  rw [hN] at h₂
  have hab : (s.card : ℝ) + sᶜ.card = n := by unfold n; exact_mod_cast card_add_card_compl s
  obtain ⟨hcard, hxy⟩ := balance_forced hn hab (by positivity) (by positivity) hx' hy' h₁ h₂
  refine ⟨by exact_mod_cast hcard, uniform_of_sum_sq hn' ?_⟩
  have hT : (∑ i, v i) = x+y := (sum_add_sum_compl s v).symm
  have e := pairSum_split v s
  change ((∑ i, v i)^2 - ∑ i, v i^2)/2 = inside s v + inside sᶜ v + x*y at e
  rw [hT, hxy] at e ⊢
  rw [hxy, div_mul_eq_mul_div, eq_div_iff hn'.ne'] at hP hN
  linarith only [congrArg (n * ·) e, hP, hN]

/-- For at least four positions and `R > 1`, equality holds precisely when the factors
split equally between the endpoints and the tilted weights are constant. -/
theorem pairSum_eq_iff [DecidableEq ι] (hm : 4 ≤ Fintype.card ι)
    {w r : ι → ℝ} (hw : ∀ i, 0 < w i) {l R : ℝ} (hl : 0 < l) (hR : 1 < R)
    (hr : ∀ i, l ≤ r i ∧ r i ≤ R*l) :
    pairSum (w*r^2) * pairSum w = pairFactor (Fintype.card ι) ((R + R⁻¹)/2)^2 * pairSum (w*r)^2 ↔
      ∃ (s : Finset ι) (x : ℝ), s.card = sᶜ.card ∧ (∀ i ∈ s, r i = R*l) ∧
        (∀ i ∈ sᶜ, r i = l) ∧ ∀ i, w i * r i = x := by
  have hr' : ∀ i, 0 < r i := fun i => hl.trans_le (hr i).1
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hr' i)
  rw [← joint_eq w hr']
  constructor
  · intro he
    let s := univ.filter fun i => r i = R*l
    have ha : ∀ i ∈ s, r i = R*l := fun i hi => (mem_filter.mp hi).2
    have hb : ∀ i ∈ sᶜ, r i = l := by
      intro i hi
      have hn : r i ≠ R*l := fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, e⟩)
      by_contra h
      obtain ⟨y, hy, hlt⟩ := improve (by omega) hv hr' i hl
        (lt_of_le_of_ne (hr i).1 (Ne.symm h)) (lt_of_le_of_ne (hr i).2 hn)
      exact hlt.not_ge ((joint_le hm hv hl hR.le (update_bounds hr i hy)).trans_eq he.symm)
    obtain ⟨hs, x, hx⟩ := balanced_of_joint hm hv hl hR s ha hb he
    exact ⟨s, x, hs, ha, hb, fun i => congrFun hx i⟩
  · rintro ⟨s, x, hs, ha, hb, hx⟩
    rw [show w*r = fun _ => x from funext hx]
    exact joint_balanced hm s hs x r hl (zero_lt_one.trans hR) ha hb

/-! ## Size dependence and comparison with the printed bound -/

variable {m : ℕ}

/-- The positive square root of the bound increases weakly with the number of positions. -/
theorem pairFactor_mono {n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    pairFactor m (cosh t) ≤ pairFactor n (cosh t) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold pairFactor
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (one_le_cosh t)))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private lemma pairFactor_pos (hm : 2 ≤ m) (t : ℝ) : 0 < pairFactor m (cosh t) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 < (m : ℝ) - 1 := by linarith
  have h₂ := sub_nonneg.mpr hm'
  have h₃ := sub_nonneg.mpr (one_le_cosh t)
  unfold pairFactor
  positivity

/-- The bound on divergence is nondecreasing in the size, starting at two positions. -/
theorem pairFactor_log_mono {n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (t : ℝ) :
    2*log (pairFactor m (cosh t)) ≤ 2*log (pairFactor n (cosh t)) :=
  mul_le_mul_of_nonneg_left (log_le_log (pairFactor_pos hm t) (pairFactor_mono hm hmn t))
    (by norm_num)

/-- Comparison with the selection term of Lemma 3 at order two, for `m ≥ 2` and `t ≥ 0`. -/
theorem pairFactor_log_le (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    2 * log (pairFactor m (cosh t)) ≤ min (2*t) (t^2) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : ((m : ℝ)-2)/(2*(m-1)) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*((m : ℝ)-1))]
    linarith
  have h : pairFactor m (cosh t) ≤ cosh t := by
    unfold pairFactor
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (one_le_cosh t))]
  have h₁ : cosh t ≤ exp t := by
    rw [cosh_eq]
    linarith only [exp_le_exp.mpr (by linarith : -t ≤ t)]
  have h₂ (x : ℝ) := log_le_iff_le_exp (y := x) (pairFactor_pos hm t)
  exact le_min (by linarith only [(h₂ t).mpr (h.trans h₁)])
    (by linarith only [(h₂ (t^2/2)).mpr (h.trans (cosh_le_exp_half_sq t))])

/-! ## Rényi divergence on unordered pairs -/

private lemma pairWeight_sum (w : Fin m → ℝ) :
    (∑ z : SubsetOut m 2, subsetWeight w 1 z) = pairSum w := by
  rw [pairSum, inside_eq]
  exact (sum_subtype (powersetCard 2 univ) (fun _ => mem_powersetCard_univ)
    (fun z : Finset (Fin m) => ∏ i ∈ z, w i)).symm

/-- The library's subset law at the identity permutation is a probability law. -/
theorem pair_isLaw (hm : 2 ≤ m) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) :
    IsLaw (subsetLaw w 2 1) :=
  ⟨fun z => (subsetLaw_pos hw 2 1 z).le, sum_subsetLaw hw hm 1⟩

/-- The moment of the tilted law against the base law on unordered pairs. -/
theorem pairMoment_formula {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (r : Fin m → ℝ) :
    (∑ z, subsetLaw (w*r) 2 1 z ^ 2 / subsetLaw w 2 1 z) =
      pairSum (w*r^2) * pairSum w / pairSum (w*r)^2 := by
  rw [← pairWeight_sum (w*r^2), sum_mul, sum_div]
  refine sum_congr rfl fun z _ => ?_
  have e (f g : Fin m → ℝ) : subsetWeight (f*g) 1 z = subsetWeight f 1 z * subsetWeight g 1 z :=
    prod_mul_distrib
  have e₂ : subsetWeight (r^2) 1 z = subsetWeight r 1 z ^ 2 := prod_pow _ _ _
  have hp := subsetWeight_pos hw (1 : Equiv.Perm (Fin m)) z
  simp only [subsetLaw, pairWeight_sum, e, e₂, div_pow, div_div_eq_mul_div]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

/-- The divergence of order two for positive weights and factors on at least two positions. -/
theorem pair_divergence (hm : 2 ≤ m) {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hr : ∀ i, 0 < r i) :
    finRenyiDiv 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1) =
      log (pairSum (w*r^2) * pairSum w) - 2 * log (pairSum (w*r)) := by
  have hm' : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have h₁ := pairSum_pos hm' hw
  have h₂ := pairSum_pos (v := w*r) hm' fun i => mul_pos (hw i) (hr i)
  have h₃ := pairSum_pos (v := w*r^2) hm' fun i => mul_pos (hw i) (pow_pos (hr i) 2)
  have h : finRenyiMoment 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1) =
      pairSum (w*r^2) * pairSum w / pairSum (w*r)^2 := by
    simpa only [finRenyiMoment, show (1 : ℝ)-2 = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv] using pairMoment_formula hw r
  rw [finRenyiDiv, h, log_div (by positivity) (by positivity), log_pow]
  norm_num

/-- Selecting both positions has zero divergence for any positive weights and factors. -/
theorem pair_privacy_two {w r : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i) :
    finRenyiDiv 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1) = 0 := by
  rw [pair_divergence le_rfl hw hr, pairSum_two (Fintype.card_fin 2), log_pow]
  norm_num

private lemma privacy_dir (hm : 2 ≤ m) {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hr : ∀ i, l ≤ r i ∧ r i ≤ exp t*l) :
    (∑ z, subsetLaw (w*r) 2 1 z ^ 2 / subsetLaw w 2 1 z) ≤ pairFactor m (cosh t)^2 ∧
      finRenyiDiv 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1) ≤ 2*log (pairFactor m (cosh t)) := by
  have hm' : 2 ≤ Fintype.card (Fin m) := by simpa using hm
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hl.trans_le (hr i).1)
  have hpos := pairSum_pos hm' hv
  have h := pairSum_le hm' hw hl (one_le_exp_iff.mpr ht) hr
  rw [Fintype.card_fin, ← exp_neg, ← cosh_eq] at h
  have hM := (div_le_iff₀ (pow_pos hpos 2)).mpr h
  rw [← pairMoment_formula hw r] at hM
  refine ⟨hM, ?_⟩
  have := nonempty_subsetOut hm
  rw [← finRenyiLE_iff_div (by norm_num : (1 : ℝ) < 2) _ (subsetLaw_pos hv 2 1)
    (subsetLaw_pos hw 2 1)]
  refine ⟨fun z hz => absurd hz (subsetLaw_pos hw 2 1 z).ne', ?_⟩
  rw [show (2 : ℝ)-1 = 1 by norm_num, one_mul, two_mul, exp_add,
    exp_log (pairFactor_pos hm t), ← pow_two]
  simpa only [finRenyiMoment, show (1 : ℝ)-2 = -1 by norm_num, Real.rpow_neg_one,
    Real.rpow_two, div_eq_mul_inv] using hM

/-- Both directions on unordered pairs, for positive weights, `l > 0`, `t ≥ 0`,
and all factors in `[l, exp t * l]`. -/
theorem pair_privacy (hm : 2 ≤ m) {w r : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hr : ∀ i, l ≤ r i ∧ r i ≤ exp t*l) :
    let P := subsetLaw (w*r) 2 1
    let Q := subsetLaw w 2 1
    let B := pairFactor m (cosh t)
    (∑ z, P z ^ 2 / Q z) ≤ B^2 ∧ (∑ z, Q z ^ 2 / P z) ≤ B^2 ∧
      finRenyiDiv 2 P Q ≤ 2*log B ∧ finRenyiDiv 2 Q P ≤ 2*log B := by
  have hr' : ∀ i, 0 < r i := fun i => hl.trans_le (hr i).1
  have hv : ∀ i, 0 < (w*r) i := fun i => mul_pos (hw i) (hr' i)
  have hrev : ∀ i, (exp t*l)⁻¹ ≤ r⁻¹ i ∧ r⁻¹ i ≤ exp t*(exp t*l)⁻¹ := by
    intro i
    rw [Pi.inv_apply, show exp t*(exp t*l)⁻¹ = l⁻¹ by field_simp]
    exact ⟨(inv_le_inv₀ (by positivity) (hr' i)).mpr (hr i).2,
      (inv_le_inv₀ (hr' i) hl).mpr (hr i).1⟩
  have h₁ := privacy_dir hm hw hl ht hr
  have h₂ := privacy_dir hm hv (by positivity) ht hrev
  rw [show w*r*r⁻¹ = w by ext i; simp [(hr' i).ne']] at h₂
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

/-- For even `m ≥ 4` and `t ≥ 0`, the largest divergence of order two over all positive weights
and all factors in some interval `[l, exp t * l]`, `l > 0`, is `2 * log (pairFactor m (cosh t))`. -/
theorem pair_divergence_isGreatest (hm : 4 ≤ m) (he : Even m) {t : ℝ} (ht : 0 ≤ t) :
    IsGreatest {d | ∃ (w r : Fin m → ℝ) (l : ℝ), (∀ i, 0 < w i) ∧ 0 < l ∧
      (∀ i, l ≤ r i ∧ r i ≤ exp t * l) ∧ d = finRenyiDiv 2 (subsetLaw (w*r) 2 1) (subsetLaw w 2 1)}
      (2 * log (pairFactor m (cosh t))) := by
  have h2 : 2 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · have hR := one_le_exp_iff.mpr ht
    obtain ⟨w, r, hw, hr, h⟩ := pairSum_attained (ι := Fin m) (by simpa using hm) (by simpa using he) hR
    have hr' : ∀ i, 1 ≤ r i ∧ r i ≤ exp t * 1 := fun i => by
      rcases hr i with e | e <;> simp [e, hR]
    have hp : ∀ i, 0 < r i := fun i => one_pos.trans_le (hr' i).1
    refine ⟨w, r, 1, hw, one_pos, hr', ?_⟩
    have hZ := pairSum_pos (v := w*r) (by simpa using h2) fun i => mul_pos (hw i) (hp i)
    have hF := pairFactor_pos h2 t
    rw [pair_divergence h2 hw hp, h, Fintype.card_fin, ← exp_neg, ← cosh_eq,
      log_mul (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    ring
  · rintro d ⟨w, r, l, hw, hl, hr, rfl⟩
    exact (pair_privacy h2 hw hl ht hr).2.2.1

end

end DPLean.PairSelection
