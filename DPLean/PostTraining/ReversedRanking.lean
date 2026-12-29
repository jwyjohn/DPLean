import DPLean.Core.Discrete
import DPLean.PostTraining.RankingRelease
import DPLean.Selection.BoxNoDominatingPair
import DPLean.Selection.GumbelTopKRelease

/-!
# Release of ranked lists by one annotator: the reversed ranking is the worst neighbour

**The question.** One annotator ranks `m` candidate answers of a prompt, and the ranking is the secret. A mechanism releases a random
output, for example a set of `B` answers with a preference for the good places. If the whole ranking of the annotator can change, which
other ranking gives the largest privacy loss? And what is the exact privacy curve if one annotator gives `N` lists?

**The source.** "Rank-Aware Differentially Private Release of Listwise Preferences for LLM Alignment" (arXiv 2610.37682, version 3,
18 December 2026). The mechanism releases a set `z` of `B` items with the probability `Q(z | φ) ∝ exp (η ∑_{i ∈ z} (B + 1/2 - φ(i)))`. Here `φ(i) ∈ {1, …, m}` is the place of the
item `i`, and `η = ε / max(B, m - B)`. We read "user level" as in Definition A.3 of its appendix: the neighbours are any two profiles of
the `N` lists of one annotator. Appendix A.3 prints the bound `ε_user ≤ N (m - 1) ε`, and leaves a tight analysis for user level as future
work.

**What stays valid.** No printed inequality fails here. The paper gets the printed bound from the item-level guarantee, by group
privacy and composition, and calls it a worst-case bound. It is valid (`printed_bound_valid`). For this mechanism it is not tight for `m ≥ 3`,
`N ≥ 1` and `ε > 0` (`pure_lt_printed`): the exact pure value is `N · min(B, m - B) · ε` (`isLeast_pureDP_printed`).

## The setting

A ranking is a permutation `σ : Perm (Fin m)`, and `σ i` is the place of the item `i`; the best place is `0`. The reversed ranking is
`revRank σ`. A mechanism is a function `M σ o` on a finite set of outputs. For each pair of items there is one bijection `t i j` of the
outputs. No group action on the outputs is assumed. The two hypotheses (`SwapCoherent`) are:

* (E) (`SwapEquivariant`) the exchange of the items `i` and `j` in the ranking has the same effect as the bijection `t i j` on the output;
* (C) if two rankings `σ` and `σ'` both place `i` before `j`, then `M σ o - M σ (t i j o)` and `M σ' o - M σ' (t i j o)` do not have
  opposite signs. So the two rankings do not prefer different outputs of the pair `o`, `t i j o`.

A function `h` is submodular (`SubmodOn`) if `h p₁ q₁ + h p₂ q₂ ≤ h p₁ q₂ + h p₂ q₁` for `p₂ ≤ p₁` and `q₂ ≤ q₁`. The hockey-stick
function `max (p - c q) 0` with `c ≥ 0` is submodular (`submodOn_hockey`). For a convex `f` on the positive numbers, `q f(p / q)` is
submodular on the positive numbers (`submodOn_fDiv`). So the hockey-stick divergences and the f-divergences are instances.

## The results

* `sum_le_reversal`: for each submodular `h` and all rankings `σ`, `σ'`, `∑ o, h (M σ o) (M σ' o) ≤ ∑ o, h (M σ o) (M (revRank σ) o)`.
  `sum_le_swap` is the step: the exchange of one pair on which `σ` and `σ'` agree does not decrease the sum.
* `isGreatest_hockey`, `isGreatest_fDiv`: the maximum over all neighbours `σ'` is attained at the reversed ranking, for each `c ≥ 0` and
  for each f-divergence (with positive probabilities). `isGreatest_hockey_pairs`: the same value is the maximum over all pairs.
  `sum_reversal_eq` and `sum_reversal_comm`: the reversal pair has the same value for each `σ` and in both directions.
* `sum_lists_le_reversal`, `isGreatest_hockey_lists`, `isGreatest_fDiv_lists`: finitely many lists with fixed laws and independent
  outputs. The laws and the numbers of items can be different. The maximum over all profiles is attained if each list is reversed. So the
  exact curve of one annotator is the curve of the product of the reversal pairs. `isGreatest_kl_lists` and `isGreatest_renyi_lists` are
  the cases of the Kullback-Leibler divergence and of the Rényi sums of an order `α ≥ 1`.
* `dominates_reversal`, `dominates_adaptive_lists`, `hockeyStick_adaptive_lists_le`: the statement for measures. If the ranking in each
  step depends on the earlier outputs, but the law of each step is fixed, then the product of the reversal pairs is still an upper bound.
* `swapCoherent_subsetLaw`: the release of a set of `B` items with the weight `∏ i ∈ z, w (σ i)`, for each positive antitone `w`. By
  `rankAwareLaw_eq` this contains the law of the paper (`rankAwareLaw`, `swapCoherent_rankAwareLaw`).
* `isGreatest_ratio`: for `w r = q ^ r` with `0 < q ≤ 1` the largest ratio of two probabilities of one output is `q ^ (-(B (m - B)))`.
  `isLeast_pureDP_lists`: the least pure parameter of the lists together is `∑ k, η k · B k (m k - B k)`.
* `isGreatest_rankAware_lists`: the exact curve of `N` lists in closed form. Let `q = e^(-η)`, `K = N B (m - B)`, let `P = crossPoly m B`,
  and let `a_j` be the coefficients of `P ^ N`. Then the largest divergence for the multiplier `e^ε` is
  `(∑ j ≤ K, a_j max (q ^ j - e^ε q ^ (K - j)) 0) / P(q) ^ N`. `hockeyStick_adaptive_rankAware_le`: it is an upper bound for adaptive lists.
* `crossPoly_succ`: the recurrence `P(m + 1, B + 1) = P(m, B + 1) + X ^ (m - B) P(m, B)`. This is the recurrence of the Gaussian binomial
  coefficients, so `P` is the Gaussian binomial `[m choose B]` (the identification with another definition is not in Lean).
* `swapCoherent_mallowsLaw`: Mallows laws with the Kendall distance (`kendall`; for one prompt it is the distance `rankDist` of
  `DPLean.PostTraining.RankingRelease`, `kendall_eq_rankDist`), for `0 < q ≤ 1`.
* `swapCoherent_topListLaw`: the ordered list of `k` items from successive draws (Plackett-Luce, Gumbel top-`k`, `gumbelTopK`) with
  antitone scores of the places, for `k ≤ m`. A list with a repeated item has the probability `0`. So the theorems for f-divergences, which
  need positive probabilities, do not apply directly for `k ≥ 2`.
* `not_swapCoherent_bestMovesLaw`: (E) alone is not sufficient. Three items: the best item goes to a uniform place, and the order of the
  other two items stays. This law has the property (E) (`swapEquivariant_bestMovesLaw`). For `c = 1` the divergence to the reversed ranking
  is `1/3` (`bestMovesLaw_reversal`), but it is `1` if the last two items are exchanged (`bestMovesLaw_swap`).

## The proof

*One list.* Let `σ` and `σ'` both place `i` before `j`. Add the terms of `o` and `t i j o`. By (E) the exchange of `i` and `j` in `σ'`
exchanges the two values of `M σ'` at these two outputs (two applications of `t i j` do not change a value of the law,
`SwapEquivariant.apply_apply`). By (C) the two values of `M σ` and of `M σ'` have the same order before the exchange. So submodularity gives
the inequality for these two outputs. The sum over all `o` gives the step. The number `∑ i, σ i · σ' i` decreases strictly with each such exchange, so
the process stops. At the end `σ'` agrees with `σ` on no pair, and then `σ'` is the reversed ranking.

*`N` lists.* Change one list of the neighbour at a time. For fixed outputs of the other lists, the two products of the other probabilities
are constants `A, C ≥ 0`, and `(p, q) ↦ h (A p) (C q)` is again submodular. So the theorem for one list applies.

*Closed form.* Let `crossings σ z` be the number of pairs of an item in `z` and an item outside `z` with the better place. The sum of the
places in `z` is `crossings σ z + B (B - 1) / 2` (`sum_places`), and the reversal changes `crossings` to `B (m - B) - crossings`
(`crossings_revRank`).

## Modelling choices

| Choice | Relation to the paper |
|---|---|
| Neighbours: all `N` lists of one annotator can change | Definition A.3. For neighbours that move one item (Definition 4.1) the upper bounds hold, but their exact curve is not here |
| The candidates and the prompts are public | as in the paper: the server sees them |
| `N`, the prompts and the candidates are the same for both neighbours, and `N` is public | our assumption; we found no statement about `N` in the paper |
| `1 ≤ m` and `B ≤ m` | Theorem B.2 of the paper has `m ≥ 2` and `1 ≤ B ≤ m - 1`. The formula here also holds in the cases at the border |
| `m`, `B` and `η` are the same for all lists and fixed in advance | the setting of the printed bound. `isGreatest_hockey_lists` permits different fixed laws |
| Places from `0` to `m - 1` | the paper uses `1` to `m`; `rankAwareLaw` uses `σ i + 1` |
| Independent outputs, or a ranking that depends on earlier outputs | both are here; the second one is an upper bound only |
| Finite output set, real probabilities | the released sets are finite |
| f-divergences only for positive probabilities | the law of the paper is positive (`rankAwareLaw_pos`) |

## Limits

* The theorems assume (E) and (C). These conditions are sufficient. The file does not show that they are necessary. Public scores of the answers
  can break (E) or (C). Then the theorems do not apply.
* (C) depends on the distance of a Mallows law. Numerical (exact fractions in a script, not in Lean): for three items and `q = 1/2`, the
  Hamming distance and the Cayley distance have a worse neighbour than the reversal. The excess is `1/4` at `c = 4` and `1/6` at `c = 2`.
* If `m`, `B` or `η` depend on earlier outputs, nothing is proved here. The number `N` must be public.
* The ranking has no ties, and only the ranking changes.
* Numerical (not in Lean): for `m = 8`, `B = 4`, `ε = 1` and `δ = 10⁻⁵`, the closed form gives the user-level parameter `32.435` for
  `N = 10` lists and `206.914` for `N = 100` lists. The printed bound gives `70` and `700`, and the exact pure value is `40` and `400`.

## Earlier work

* For the law of the paper, the statement that the reversed ranking is the worst neighbour FOLLOWS EASILY from a known theorem, for one list and
  for independent lists: Puccetti and Wang, "Extremal Dependence Concepts" (arXiv 1512.03232), Theorem 3.1(d). It says that, for fixed
  marginal laws, an oppositely ordered pair of random variables gives the smallest expectation of each supermodular function. The derivation
  (not in Lean): take a uniform output `o`. The law of the number `M σ' o` is the same for each `σ'`. The product `M σ o * M (revRank σ) o` is
  the same for each `o`, so the two numbers are oppositely ordered. The negative of a submodular function is supermodular. The same
  argument applies to the Mallows laws with the Kendall distance. This file does not claim the reversal statement as a contribution.
* The bound for adaptive lists FOLLOWS EASILY from the case of one list with the composition theorem for dominating pairs (Zhu, Dong and Wang,
  arXiv 2106.08567, Theorem 10).
* Related: the composition results for functions that are decreasing in transposition (Hollander, Proschan and Sethuraman, Annals of
  Statistics 5(4), 1977). We know this source only from its abstract and from secondary sources.
* Related: Krieger and Rosenbaum (Combinatorics, Probability and Computing 3(3), 1994) compare expectations of arrangement increasing
  functions (we read only the abstract).
* Related: Xu, Sun and Cheng (arXiv 2301.00841) use the Mallows model for the privacy of rankings if one item moves (we read only the
  abstract).
* The recurrence of the Gaussian binomial coefficients: KNOWN.
* The explicit formula for the curve of `N` lists, and the reversal theorem for all laws with (E) and (C) (`SwapCoherent`): NOT FOUND in the
  sources that we examined.
-/

open Finset Equiv

namespace DPLean

namespace ReversedRanking

/-! ### Submodular functions -/

/-- `h` is submodular on `S × S`: with `p₂ ≤ p₁` and `q₂ ≤ q₁`, `h p₁ q₁ + h p₂ q₂ ≤ h p₁ q₂ + h p₂ q₁`. -/
def SubmodOn (S : Set ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃q₁⦄, q₁ ∈ S → ∀ ⦃q₂⦄, q₂ ∈ S → p₂ ≤ p₁ → q₂ ≤ q₁ →
    h p₁ q₁ + h p₂ q₂ ≤ h p₁ q₂ + h p₂ q₁

/-- The hockey-stick function `max (p - c q) 0` with `c ≥ 0` is submodular on each set. -/
theorem submodOn_hockey {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) : SubmodOn S fun p q => max (p - c * q) 0 := by
  intro p₁ _ p₂ _ q₁ _ q₂ _ hp hq
  have h := mul_le_mul_of_nonneg_left hq hc
  dsimp only
  rcases le_total (p₁ - c * q₁) 0 with h1 | h1 <;> rcases le_total (p₂ - c * q₂) 0 with h2 | h2 <;>
    rcases le_total (p₁ - c * q₂) 0 with h3 | h3 <;> rcases le_total (p₂ - c * q₁) 0 with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;> linarith

/-- The term `q f(p / q)` of an f-divergence is submodular on the positive numbers, for each convex `f`. -/
theorem submodOn_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    SubmodOn (Set.Ioi 0) fun p q => q * f (p / q) := by
  intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hp hq
  simp only [Set.mem_Ioi] at hp₁ hp₂ hq₁ hq₂
  dsimp only
  set D := p₁ * q₁ - p₂ * q₂ with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (mul_le_mul hp hq hq₂.le hp₁.le)
  rcases hD0.eq_or_lt with h0 | hDpos
  · -- one of the two coordinates does not change
    rcases hp.eq_or_lt with rfl | hp'
    · linarith
    · have : p₂ * q₂ < p₁ * q₁ := mul_lt_mul hp' hq hq₂ hp₁.le
      linarith
  -- the perspective function is convex: `(a + b) f ((a x + b y) / (a + b)) ≤ a f x + b f y`
  have key : ∀ a b x y : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → 0 < x → 0 < y →
      (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y := by
    intro a b x y ha hb hab hx hy
    have h := hf.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) (div_nonneg ha hab.le) (div_nonneg hb hab.le)
      (by rw [← add_div, div_self hab.ne'])
    simp only [smul_eq_mul] at h
    have e : a / (a + b) * x + b / (a + b) * y = (a * x + b * y) / (a + b) := by ring
    rw [e] at h
    calc (a + b) * f ((a * x + b * y) / (a + b)) ≤ (a + b) * (a / (a + b) * f x + b / (a + b) * f y) :=
          mul_le_mul_of_nonneg_left h hab.le
      _ = a * f x + b * f y := by field_simp
  -- the weights of the two points `(p₁, q₂)` and `(p₂, q₁)`
  set α := q₁ * (p₁ - p₂) / D with hα
  set β := p₁ * (q₁ - q₂) / D with hβ
  have hα0 : 0 ≤ α := div_nonneg (mul_nonneg hq₁.le (by linarith)) hD0
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hp₁.le (by linarith)) hD0
  have hα1 : 1 - α = p₂ * (q₁ - q₂) / D := by rw [hα]; field_simp; rw [hD]; ring
  have hβ1 : 1 - β = q₂ * (p₁ - p₂) / D := by rw [hβ]; field_simp; rw [hD]; ring
  have hα1' : 0 ≤ 1 - α := by rw [hα1]; exact div_nonneg (mul_nonneg hp₂.le (by linarith)) hD0
  have hβ1' : 0 ≤ 1 - β := by rw [hβ1]; exact div_nonneg (mul_nonneg hq₂.le (by linarith)) hD0
  have eq1 : α * q₂ + β * q₁ = q₁ := by rw [hα, hβ]; field_simp; rw [hD]; ring
  have ep1 : α * p₁ + β * p₂ = p₁ := by rw [hα, hβ]; field_simp; rw [hD]; ring
  have k1 := key (α * q₂) (β * q₁) (p₁ / q₂) (p₂ / q₁) (mul_nonneg hα0 hq₂.le) (mul_nonneg hβ0 hq₁.le)
    (by rw [eq1]; exact hq₁) (div_pos hp₁ hq₂) (div_pos hp₂ hq₁)
  have k2 := key ((1 - α) * q₂) ((1 - β) * q₁) (p₁ / q₂) (p₂ / q₁) (mul_nonneg hα1' hq₂.le)
    (mul_nonneg hβ1' hq₁.le) (by linarith) (div_pos hp₁ hq₂) (div_pos hp₂ hq₁)
  have n1 : α * q₂ * (p₁ / q₂) + β * q₁ * (p₂ / q₁) = p₁ := by
    refine Eq.trans ?_ ep1
    field_simp
  have n2 : (1 - α) * q₂ * (p₁ / q₂) + (1 - β) * q₁ * (p₂ / q₁) = p₂ := by
    have : (1 - α) * q₂ * (p₁ / q₂) + (1 - β) * q₁ * (p₂ / q₁) = (1 - α) * p₁ + (1 - β) * p₂ := by field_simp
    rw [this]; linarith
  have d2 : (1 - α) * q₂ + (1 - β) * q₁ = q₂ := by linarith
  rw [n1, eq1] at k1
  rw [n2, d2] at k2
  linarith

/-! ### One list -/

section OneList

variable {m : ℕ} {O : Type*}

/-- The reversed ranking: the best place becomes the worst place. -/
def revRank (σ : Perm (Fin m)) : Perm (Fin m) := Fin.revPerm * σ

/-- The place of an item in the reversed ranking. -/
@[simp] theorem revRank_apply (σ : Perm (Fin m)) (i : Fin m) : revRank σ i = Fin.rev (σ i) := rfl

/-- The reversal of the reversed ranking is the ranking. -/
@[simp] theorem revRank_revRank (σ : Perm (Fin m)) : revRank (revRank σ) = σ := by ext i; simp

/-- The reversal and a renaming of the items commute. -/
theorem revRank_mul (σ τ : Perm (Fin m)) : revRank (σ * τ) = revRank σ * τ := by simp only [revRank, mul_assoc]

/-- Property (E): the exchange of the items `i` and `j` in the ranking has the same effect as the bijection `t i j` on the output.
There is one bijection for each pair of items, and no group action on `O` is assumed. -/
def SwapEquivariant (M : Perm (Fin m) → O → ℝ) (t : Fin m → Fin m → Perm O) : Prop :=
  ∀ i j, i ≠ j → ∀ σ o, M (σ * swap i j) o = M σ (t i j o)

/-- Properties (E) and (C). (C): two rankings that both place `i` before `j` do not prefer different outputs of the pair `o`, `t i j o`. -/
structure SwapCoherent (M : Perm (Fin m) → O → ℝ) (t : Fin m → Fin m → Perm O) : Prop where
  equi : SwapEquivariant M t
  coh : ∀ i j σ σ' o, σ i < σ j → σ' i < σ' j → 0 ≤ (M σ o - M σ (t i j o)) * (M σ' o - M σ' (t i j o))

variable {M : Perm (Fin m) → O → ℝ} {t : Fin m → Fin m → Perm O}

/-- The law does not change if the bijection `t i j` is applied two times. -/
theorem SwapEquivariant.apply_apply (hM : SwapEquivariant M t) {i j : Fin m} (hij : i ≠ j) (σ : Perm (Fin m)) (o : O) :
    M σ (t i j (t i j o)) = M σ o := by
  rw [← hM i j hij, ← hM i j hij, mul_assoc, swap_mul_self, mul_one]

variable [Fintype O] {S : Set ℝ} {h : ℝ → ℝ → ℝ}

/-- **One exchange.** If `σ` and `σ'` both place `i` before `j`, the exchange of `i` and `j` in `σ'` does not decrease the sum. -/
theorem sum_le_swap (hM : SwapCoherent M t) (hS : ∀ σ o, M σ o ∈ S) (hh : SubmodOn S h) {σ σ' : Perm (Fin m)}
    {i j : Fin m} (h1 : σ i < σ j) (h2 : σ' i < σ' j) :
    ∑ o, h (M σ o) (M σ' o) ≤ ∑ o, h (M σ o) (M (σ' * swap i j) o) := by
  have hij : i ≠ j := fun e => by simp [e] at h1
  have e1 : ∑ o, h (M σ o) (M σ' o) = ∑ o, h (M σ (t i j o)) (M σ' (t i j o)) :=
    (Equiv.sum_comp (t i j) fun o => h (M σ o) (M σ' o)).symm
  have e2 : ∑ o, h (M σ o) (M σ' (t i j o)) = ∑ o, h (M σ (t i j o)) (M σ' o) := by
    rw [← Equiv.sum_comp (t i j)]
    simp only [hM.equi.apply_apply hij]
  have key : ∀ o, h (M σ o) (M σ' o) + h (M σ (t i j o)) (M σ' (t i j o)) ≤
      h (M σ o) (M σ' (t i j o)) + h (M σ (t i j o)) (M σ' o) := by
    intro o
    rcases mul_nonneg_iff.1 (hM.coh i j σ σ' o h1 h2) with ⟨a, b⟩ | ⟨a, b⟩
    · exact hh (hS _ _) (hS _ _) (hS _ _) (hS _ _) (sub_nonneg.1 a) (sub_nonneg.1 b)
    · have := hh (hS σ (t i j o)) (hS σ o) (hS σ' (t i j o)) (hS σ' o) (sub_nonpos.1 a) (sub_nonpos.1 b)
      linarith
  have h3 := sum_le_sum fun o (_ : o ∈ univ) => key o
  rw [sum_add_distrib, sum_add_distrib, ← e1, ← e2] at h3
  simp only [hM.equi i j hij σ']
  linarith

/-- The potential: the inner product of the two vectors of places. -/
private def potential (σ σ' : Perm (Fin m)) : ℕ := ∑ k, (σ k : ℕ) * (σ' k : ℕ)

private theorem potential_swap_lt {σ σ' : Perm (Fin m)} {i j : Fin m} (h1 : σ i < σ j) (h2 : σ' i < σ' j) :
    potential σ (σ' * swap i j) < potential σ σ' := by
  have hij : i ≠ j := fun e => by simp [e] at h1
  have h3 : ((potential σ σ' : ℕ) : ℤ) - (potential σ (σ' * swap i j) : ℕ) =
      ((σ j : ℕ) - (σ i : ℕ) : ℤ) * ((σ' j : ℕ) - (σ' i : ℕ)) := by
    simp only [potential, Nat.cast_sum, Nat.cast_mul]
    rw [← sum_sub_distrib, Fintype.sum_eq_add i j hij]
    · simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]; ring
    · rintro k ⟨hi, hj⟩
      simp [swap_apply_of_ne_of_ne hi hj]
  have h4 : (0 : ℤ) < ((σ j : ℕ) - (σ i : ℕ) : ℤ) * ((σ' j : ℕ) - (σ' i : ℕ)) :=
    mul_pos (sub_pos.2 (by exact_mod_cast h1)) (sub_pos.2 (by exact_mod_cast h2))
  omega

/-- If `σ'` agrees with `σ` on no pair of items, then `σ'` is the reversed ranking. -/
theorem eq_revRank_of_forall {σ σ' : Perm (Fin m)} (h : ∀ i j, σ i < σ j → ¬ σ' i < σ' j) : σ' = revRank σ := by
  have hmono : StrictMono (fun a => Fin.rev (σ' (σ⁻¹ a))) := by
    intro a b hab
    have h1 := h (σ⁻¹ a) (σ⁻¹ b) (by simpa using hab)
    have h2 : σ' (σ⁻¹ a) ≠ σ' (σ⁻¹ b) := fun e => hab.ne (σ⁻¹.injective (σ'.injective e))
    exact Fin.rev_lt_rev.2 (lt_of_le_of_ne (not_lt.1 h1) h2.symm)
  have hsurj : Function.Surjective (fun a => Fin.rev (σ' (σ⁻¹ a))) :=
    Fin.revPerm.surjective.comp (σ'.surjective.comp σ⁻¹.surjective)
  have hid := (StrictMono.range_inj_of_wellFoundedLT hmono strictMono_id).1 (by rw [hsurj.range_eq, Set.range_id])
  ext i
  have : Fin.rev (σ' i) = σ i := by simpa using congrFun hid (σ i)
  rw [revRank_apply, ← this, Fin.rev_rev]

/-- **One list.** For each submodular `h`, no ranking `σ'` gives a larger sum than the reversed ranking. -/
theorem sum_le_reversal (hM : SwapCoherent M t) (hS : ∀ σ o, M σ o ∈ S) (hh : SubmodOn S h) (σ σ' : Perm (Fin m)) :
    ∑ o, h (M σ o) (M σ' o) ≤ ∑ o, h (M σ o) (M (revRank σ) o) := by
  induction hn : potential σ σ' using Nat.strong_induction_on generalizing σ' with
  | _ n ih =>
    by_cases hex : ∃ i j, σ i < σ j ∧ σ' i < σ' j
    · obtain ⟨i, j, h1, h2⟩ := hex
      exact (sum_le_swap hM hS hh h1 h2).trans (ih _ (hn ▸ potential_swap_lt h1 h2) _ rfl)
    · push Not at hex
      rw [eq_revRank_of_forall fun i j hij => not_lt.2 (hex i j hij)]

/-- One relabelling of the items for both rankings does not change the sum. -/
theorem sum_mul_right (hM : SwapEquivariant M t) (h : ℝ → ℝ → ℝ) (σ σ' τ : Perm (Fin m)) :
    ∑ o, h (M (σ * τ) o) (M (σ' * τ) o) = ∑ o, h (M σ o) (M σ' o) := by
  induction τ using Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ i j hij ih =>
    simp only [← mul_assoc, hM i j hij]
    rw [← ih]
    exact Equiv.sum_comp (t i j) fun o => h (M (σ * τ) o) (M (σ' * τ) o)

/-- The reversal pair gives the same value for each true ranking. -/
theorem sum_reversal_eq (hM : SwapEquivariant M t) (h : ℝ → ℝ → ℝ) (σ τ : Perm (Fin m)) :
    ∑ o, h (M σ o) (M (revRank σ) o) = ∑ o, h (M τ o) (M (revRank τ) o) := by
  have := sum_mul_right hM h τ (revRank τ) (τ⁻¹ * σ)
  rwa [← revRank_mul, mul_inv_cancel_left] at this

/-- The reversal pair gives the same value in the two directions. -/
theorem sum_reversal_comm (hM : SwapEquivariant M t) (h : ℝ → ℝ → ℝ) (σ : Perm (Fin m)) :
    ∑ o, h (M (revRank σ) o) (M σ o) = ∑ o, h (M σ o) (M (revRank σ) o) := by
  have := sum_reversal_eq hM h (revRank σ) σ
  rwa [revRank_revRank] at this

/-- **The reversed ranking is the worst neighbour** for the hockey-stick divergence with each multiplier `c ≥ 0`. -/
theorem isGreatest_hockey (hM : SwapCoherent M t) {c : ℝ} (hc : 0 ≤ c) (σ : Perm (Fin m)) :
    IsGreatest (Set.range fun σ' => finHockeyStick c (M σ) (M σ')) (finHockeyStick c (M σ) (M (revRank σ))) := by
  refine ⟨⟨revRank σ, rfl⟩, ?_⟩
  rintro _ ⟨σ', rfl⟩
  exact sum_le_reversal hM (S := Set.univ) (fun _ _ => trivial) (submodOn_hockey hc _) σ σ'

/-- The reversal pair of any ranking `σ` gives the maximum over all pairs of rankings. -/
theorem isGreatest_hockey_pairs (hM : SwapCoherent M t) {c : ℝ} (hc : 0 ≤ c) (σ : Perm (Fin m)) :
    IsGreatest {x | ∃ τ τ', x = finHockeyStick c (M τ) (M τ')} (finHockeyStick c (M σ) (M (revRank σ))) := by
  refine ⟨⟨σ, revRank σ, rfl⟩, ?_⟩
  rintro _ ⟨τ, τ', rfl⟩
  exact ((isGreatest_hockey hM hc τ).2 ⟨τ', rfl⟩).trans_eq
    (sum_reversal_eq hM.equi (fun p q => max (p - c * q) 0) τ σ)

/-- The reversed ranking is the worst neighbour for each f-divergence `∑ o, Q o * f (P o / Q o)`, if the probabilities are positive. -/
theorem isGreatest_fDiv (hM : SwapCoherent M t) (hpos : ∀ σ o, 0 < M σ o) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (σ : Perm (Fin m)) :
    IsGreatest (Set.range fun σ' => ∑ o, M σ' o * f (M σ o / M σ' o))
      (∑ o, M (revRank σ) o * f (M σ o / M (revRank σ) o)) := by
  refine ⟨⟨revRank σ, rfl⟩, ?_⟩
  rintro _ ⟨σ', rfl⟩
  exact sum_le_reversal hM (S := Set.Ioi 0) hpos (submodOn_fDiv hf) σ σ'

end OneList

/-! ### `N` lists -/

section Lists

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {O : ι → Type*}

/-- The law of the independent release of all lists of one annotator: the list `k` has the law `M k (σ k)`. -/
def listsLaw (M : ∀ k, Perm (Fin (m k)) → O k → ℝ) (σ : ∀ k, Perm (Fin (m k))) (o : ∀ k, O k) : ℝ :=
  ∏ k, M k (σ k) (o k)

/-- The probabilities of the outputs of all lists are nonnegative. -/
theorem listsLaw_nonneg {M : ∀ k, Perm (Fin (m k)) → O k → ℝ} (h0 : ∀ k σ o, 0 ≤ M k σ o) (σ : ∀ k, Perm (Fin (m k)))
    (o : ∀ k, O k) : 0 ≤ listsLaw M σ o := prod_nonneg fun _ _ => h0 _ _ _

variable [DecidableEq ι] [∀ k, Fintype (O k)]

/-- The probabilities of the outputs of all lists have the sum `1`. -/
theorem sum_listsLaw {M : ∀ k, Perm (Fin (m k)) → O k → ℝ} (h1 : ∀ k σ, ∑ o, M k σ o = 1) (σ : ∀ k, Perm (Fin (m k))) :
    ∑ o, listsLaw M σ o = 1 := by
  simp only [listsLaw]
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun k _ => h1 k _

variable {M : ∀ k, Perm (Fin (m k)) → O k → ℝ} {t : ∀ k, Fin (m k) → Fin (m k) → Perm (O k)}
  {S : Submonoid ℝ} {h : ℝ → ℝ → ℝ}

/-- One list: the change of the list `k` of the neighbour to the reversed list does not decrease the sum. -/
theorem sum_lists_le_update (hM : ∀ k, SwapCoherent (M k) (t k)) (hS0 : ∀ x ∈ S, 0 ≤ x) (hS : ∀ k σ o, M k σ o ∈ S)
    (hh : SubmodOn S h) (σ σ' : ∀ k, Perm (Fin (m k))) (k : ι) :
    ∑ o, h (listsLaw M σ o) (listsLaw M σ' o) ≤
      ∑ o, h (listsLaw M σ o) (listsLaw M (Function.update σ' k (revRank (σ k))) o) := by
  -- split off the output of the list `k`
  have hsplit : ∀ (ρ : ∀ k, Perm (Fin (m k))) (x : O k) (r : ∀ j : {j // j ≠ k}, O j),
      listsLaw M ρ ((Equiv.piSplitAt k O).symm (x, r)) = M k (ρ k) x * ∏ j : {j // j ≠ k}, M j (ρ j) (r j) := by
    intro ρ x r
    rw [listsLaw, Fintype.prod_eq_mul_prod_subtype_ne _ k]
    congr 1
    · simp
    · exact prod_congr rfl fun j _ => by simp [j.2]
  rw [← (Equiv.piSplitAt k O).symm.sum_comp, ← (Equiv.piSplitAt k O).symm.sum_comp, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine sum_le_sum fun r _ => ?_
  have hupd : ∏ j : {j // j ≠ k}, M j (Function.update σ' k (revRank (σ k)) j) (r j) =
      ∏ j : {j // j ≠ k}, M j (σ' j) (r j) :=
    prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2]
  simp only [hsplit, hupd, Function.update_self]
  -- the outputs of the other lists give two constants in `S`
  have hA : ∀ ρ : ∀ k, Perm (Fin (m k)), ∏ j : {j // j ≠ k}, M j (ρ j) (r j) ∈ S := fun ρ => prod_mem fun j _ => hS _ _ _
  refine sum_le_reversal (h := fun p q => h (p * _) (q * _)) (hM k) (hS k) ?_ (σ k) (σ' k)
  intro p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ hp hq
  exact hh (mul_mem hp₁ (hA σ)) (mul_mem hp₂ (hA σ)) (mul_mem hq₁ (hA σ')) (mul_mem hq₂ (hA σ'))
    (mul_le_mul_of_nonneg_right hp (hS0 _ (hA σ))) (mul_le_mul_of_nonneg_right hq (hS0 _ (hA σ')))

/-- **Finitely many lists.** The set `S` of nonnegative numbers contains all probabilities and is closed under multiplication, and `h` is
submodular on `S`. Then no profile `σ'` gives a larger sum than the profile with all lists reversed. -/
theorem sum_lists_le_reversal (hM : ∀ k, SwapCoherent (M k) (t k)) (hS0 : ∀ x ∈ S, 0 ≤ x) (hS : ∀ k σ o, M k σ o ∈ S)
    (hh : SubmodOn S h) (σ σ' : ∀ k, Perm (Fin (m k))) :
    ∑ o, h (listsLaw M σ o) (listsLaw M σ' o) ≤ ∑ o, h (listsLaw M σ o) (listsLaw M (fun k => revRank (σ k)) o) := by
  have key : ∀ s : Finset ι, ∑ o, h (listsLaw M σ o) (listsLaw M σ' o) ≤
      ∑ o, h (listsLaw M σ o) (listsLaw M (fun k => if k ∈ s then revRank (σ k) else σ' k) o) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s _ ih =>
      refine ih.trans ((sum_lists_le_update hM hS0 hS hh σ _ k).trans_eq ?_)
      have e : Function.update (fun k => if k ∈ s then revRank (σ k) else σ' k) k (revRank (σ k)) =
          fun j => if j ∈ insert k s then revRank (σ j) else σ' j := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      rw [e]
  simpa using key univ

/-- **The exact curve of one annotator with finitely many lists.** The profile with all lists reversed is the worst neighbour for each
multiplier `c ≥ 0`. -/
theorem isGreatest_hockey_lists (hM : ∀ k, SwapCoherent (M k) (t k)) (h0 : ∀ k σ o, 0 ≤ M k σ o) {c : ℝ} (hc : 0 ≤ c)
    (σ : ∀ k, Perm (Fin (m k))) :
    IsGreatest (Set.range fun σ' => finHockeyStick c (listsLaw M σ) (listsLaw M σ'))
      (finHockeyStick c (listsLaw M σ) (listsLaw M fun k => revRank (σ k))) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨σ', rfl⟩
  exact sum_lists_le_reversal (S := (Subsemiring.nonneg ℝ).toSubmonoid) hM (fun _ hx => hx) h0 (submodOn_hockey hc _) σ σ'

/-- The profile with all lists reversed is the worst neighbour for each f-divergence, if the probabilities are positive. -/
theorem isGreatest_fDiv_lists (hM : ∀ k, SwapCoherent (M k) (t k)) (hpos : ∀ k σ o, 0 < M k σ o) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (σ : ∀ k, Perm (Fin (m k))) :
    IsGreatest (Set.range fun σ' => ∑ o, listsLaw M σ' o * f (listsLaw M σ o / listsLaw M σ' o))
      (∑ o, listsLaw M (fun k => revRank (σ k)) o * f (listsLaw M σ o / listsLaw M (fun k => revRank (σ k)) o)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨σ', rfl⟩
  exact sum_lists_le_reversal (S := Submonoid.pos ℝ) hM (fun _ hx => le_of_lt hx) hpos (submodOn_fDiv hf) σ σ'

/-- The case of the Kullback-Leibler divergence. -/
theorem isGreatest_kl_lists (hM : ∀ k, SwapCoherent (M k) (t k)) (hpos : ∀ k σ o, 0 < M k σ o) (σ : ∀ k, Perm (Fin (m k))) :
    IsGreatest (Set.range fun σ' => ∑ o, listsLaw M σ o * Real.log (listsLaw M σ o / listsLaw M σ' o))
      (∑ o, listsLaw M σ o * Real.log (listsLaw M σ o / listsLaw M (fun k => revRank (σ k)) o)) := by
  have h0 : ∀ ρ o, listsLaw M ρ o ≠ 0 := fun ρ o => (prod_pos fun k _ => hpos k _ _).ne'
  have h := isGreatest_fDiv_lists hM hpos (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) σ
  simpa only [← mul_assoc, mul_div_cancel₀ _ (h0 _ _)] using h

/-- The case of the sums `∑ P ^ α Q ^ (1 - α)` of the Rényi divergences, for `α ≥ 1`. -/
theorem isGreatest_renyi_lists (hM : ∀ k, SwapCoherent (M k) (t k)) (hpos : ∀ k σ o, 0 < M k σ o) {α : ℝ} (hα : 1 ≤ α)
    (σ : ∀ k, Perm (Fin (m k))) :
    IsGreatest (Set.range fun σ' => ∑ o, listsLaw M σ o ^ α * listsLaw M σ' o ^ (1 - α))
      (∑ o, listsLaw M σ o ^ α * listsLaw M (fun k => revRank (σ k)) o ^ (1 - α)) := by
  have h0 : ∀ ρ o, 0 < listsLaw M ρ o := fun ρ o => prod_pos fun k _ => hpos k _ _
  have h := isGreatest_fDiv_lists hM hpos ((convexOn_rpow hα).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) σ
  have e : ∀ ρ ρ' o, listsLaw M ρ' o * (listsLaw M ρ o / listsLaw M ρ' o) ^ α =
      listsLaw M ρ o ^ α * listsLaw M ρ' o ^ (1 - α) := fun ρ ρ' o => by
    rw [Real.div_rpow (h0 _ _).le (h0 _ _).le, Real.rpow_sub (h0 _ _), Real.rpow_one]
    ring
  simpa only [e] using h

end Lists

/-! ### The statement for measures, and adaptive lists -/

section Measures

open MeasureTheory ProbabilityTheory PrintedLabelDP

private theorem isProbabilityMeasure_itemLaw' {A : Type*} [Fintype A] [MeasurableSpace A] {p : A → ℝ} (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) : IsProbabilityMeasure (itemLaw p) := by
  constructor
  simp only [itemLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a, h1, ENNReal.ofReal_one]

/-- The reversal pair dominates each pair of rankings, in the sense of `Dominates` (each real `ε`). -/
theorem dominates_reversal {m : ℕ} {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {M : Perm (Fin m) → O → ℝ} {t : Fin m → Fin m → Perm O} (hM : SwapCoherent M t) (h0 : ∀ σ o, 0 ≤ M σ o)
    (σ τ τ' : Perm (Fin m)) :
    Dominates (itemLaw (M σ)) (itemLaw (M (revRank σ))) (itemLaw (M τ)) (itemLaw (M τ')) := by
  intro ε
  rw [hockeyStick_itemLaw ε (h0 _) (h0 _), hockeyStick_itemLaw ε (h0 _) (h0 _)]
  exact ENNReal.ofReal_le_ofReal ((isGreatest_hockey_pairs hM (Real.exp_pos ε).le σ).2 ⟨τ, τ', rfl⟩)

/-- **Adaptive lists.** In step `k` the secret rankings `τ k y` and `τ' k y` can depend on the earlier outputs `y`, and the law `M k` is
fixed. The product of the reversal pairs dominates the pair of the transcripts. -/
theorem dominates_adaptive_lists {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {m : ℕ → ℕ}
    {M : ∀ k, Perm (Fin (m k)) → Y → ℝ} {t : ∀ k, Fin (m k) → Fin (m k) → Perm Y} (hM : ∀ k, SwapCoherent (M k) (t k))
    (h0 : ∀ k σ o, 0 ≤ M k σ o) (h1 : ∀ k σ, ∑ o, M k σ o = 1) {κ κ' : ∀ k : ℕ, Kernel (Fin k → Y) Y}
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (κ' k)] {τ τ' : ∀ k : ℕ, (Fin k → Y) → Perm (Fin (m k))}
    (hκ : ∀ k y, κ k y = itemLaw (M k (τ k y))) (hκ' : ∀ k y, κ' k y = itemLaw (M k (τ' k y)))
    (σ : ∀ k, Perm (Fin (m k))) (N : ℕ) :
    Dominates (Measure.pi fun k : Fin N => itemLaw (M k (σ k))) (Measure.pi fun k : Fin N => itemLaw (M k (revRank (σ k))))
      (adaptiveRun κ N) (adaptiveRun κ' N) := by
  have : ∀ k, IsProbabilityMeasure (itemLaw (M k (σ k))) := fun k => isProbabilityMeasure_itemLaw' (h0 _ _) (h1 _ _)
  have : ∀ k, IsProbabilityMeasure (itemLaw (M k (revRank (σ k)))) := fun k =>
    isProbabilityMeasure_itemLaw' (h0 _ _) (h1 _ _)
  refine dominates_adaptiveRun (P := fun k => itemLaw (M k (σ k))) (Q := fun k => itemLaw (M k (revRank (σ k))))
    (fun k y => ?_) N
  rw [hκ, hκ']
  exact dominates_reversal (hM k) (h0 k) _ _ _

/-- The product of finitely many finite laws. -/
theorem pi_itemLaw {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {p : ι → Y → ℝ} (h0 : ∀ k y, 0 ≤ p k y) (h1 : ∀ k, ∑ y, p k y = 1) :
    Measure.pi (fun k => itemLaw (p k)) = itemLaw fun o : ι → Y => ∏ k, p k (o k) := by
  have : ∀ k, IsProbabilityMeasure (itemLaw (p k)) := fun k => isProbabilityMeasure_itemLaw' (h0 k) (h1 k)
  refine Measure.ext_of_singleton fun o => ?_
  rw [Measure.pi_singleton, itemLaw_singleton, ENNReal.ofReal_prod_of_nonneg fun k _ => h0 k _]
  exact prod_congr rfl fun k _ => itemLaw_singleton _ _

/-- The curve of adaptive lists is at most the curve of the product of the reversal pairs, written as a finite sum. -/
theorem hockeyStick_adaptive_lists_le {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {m : ℕ → ℕ}
    {M : ∀ k, Perm (Fin (m k)) → Y → ℝ} {t : ∀ k, Fin (m k) → Fin (m k) → Perm Y} (hM : ∀ k, SwapCoherent (M k) (t k))
    (h0 : ∀ k σ o, 0 ≤ M k σ o) (h1 : ∀ k σ, ∑ o, M k σ o = 1) {κ κ' : ∀ k : ℕ, Kernel (Fin k → Y) Y}
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (κ' k)] {τ τ' : ∀ k : ℕ, (Fin k → Y) → Perm (Fin (m k))}
    (hκ : ∀ k y, κ k y = itemLaw (M k (τ k y))) (hκ' : ∀ k y, κ' k y = itemLaw (M k (τ' k y)))
    (σ : ∀ k, Perm (Fin (m k))) (N : ℕ) (ε : ℝ) :
    hockeyStick ε (adaptiveRun κ N) (adaptiveRun κ' N) ≤
      ENNReal.ofReal (finHockeyStick (Real.exp ε) (listsLaw (fun k : Fin N => M k) fun k => σ k)
        (listsLaw (fun k : Fin N => M k) fun k => revRank (σ k))) := by
  refine (dominates_adaptive_lists hM h0 h1 hκ hκ' σ N ε).trans_eq ?_
  rw [pi_itemLaw (p := fun k : Fin N => M k (σ k)) (fun k => h0 k _) (fun k => h1 k _),
    pi_itemLaw (p := fun k : Fin N => M k (revRank (σ k))) (fun k => h0 k _) (fun k => h1 k _),
    hockeyStick_itemLaw ε (fun o => prod_nonneg fun _ _ => h0 _ _ _) (fun o => prod_nonneg fun _ _ => h0 _ _ _)]
  rfl

end Measures

/-! ### Release of a subset of the items -/

section Subsets

variable {m : ℕ}

private theorem mem_map_swap {i j x : Fin m} {z : Finset (Fin m)} :
    x ∈ z.map (swap i j).toEmbedding ↔ swap i j x ∈ z := by
  rw [mem_map_equiv, symm_swap]

private theorem map_swap_of_iff {i j : Fin m} {z : Finset (Fin m)} (h : i ∈ z ↔ j ∈ z) :
    z.map (swap i j).toEmbedding = z := by
  ext x
  rw [mem_map_swap]
  rcases eq_or_ne x i with rfl | hi
  · rw [swap_apply_left, h]
  rcases eq_or_ne x j with rfl | hj
  · rw [swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hi hj]

private theorem map_swap_erase {i j : Fin m} {z : Finset (Fin m)} (hj : j ∉ z) :
    (z.erase i).map (swap i j).toEmbedding = z.erase i :=
  map_swap_of_iff (by simp [hj])

/-- The weight of the set `z`: the product of the weights of the places of its items. -/
noncomputable def subsetWeight (w : Fin m → ℝ) (σ : Perm (Fin m)) (z : Finset (Fin m)) : ℝ := ∏ i ∈ z, w (σ i)

/-- The weights are positive. -/
theorem subsetWeight_pos {w : Fin m → ℝ} (hw : ∀ r, 0 < w r) (σ : Perm (Fin m)) (z : Finset (Fin m)) :
    0 < subsetWeight w σ z := prod_pos fun _ _ => hw _

/-- A renaming of the items in the ranking is the same as a renaming of the items in the set. -/
theorem subsetWeight_mul (w : Fin m → ℝ) (σ τ : Perm (Fin m)) (z : Finset (Fin m)) :
    subsetWeight w (σ * τ) z = subsetWeight w σ (z.map τ.toEmbedding) := by
  simp [subsetWeight, prod_map]

/-- The item `i` in the set is replaced by `j`. -/
private theorem subsetWeight_sub_map (w : Fin m → ℝ) (σ : Perm (Fin m)) {i j : Fin m} {z : Finset (Fin m)} (hi : i ∈ z)
    (hj : j ∉ z) : subsetWeight w σ z - subsetWeight w σ (z.map (swap i j).toEmbedding) =
      (w (σ i) - w (σ j)) * ∏ a ∈ z.erase i, w (σ a) := by
  have h1 : subsetWeight w σ z = w (σ i) * ∏ a ∈ z.erase i, w (σ a) := (mul_prod_erase z _ hi).symm
  have h2 : z.map (swap i j).toEmbedding = insert j (z.erase i) := by
    conv_lhs => rw [← insert_erase hi, map_insert, map_swap_erase hj]
    simp
  rw [h1, h2, subsetWeight, prod_insert (by simp [hj])]
  ring

/-- The outputs: the sets of exactly `B` of the `m` items. -/
abbrev SubsetOut (m B : ℕ) : Type := {z : Finset (Fin m) // z.card = B}

/-- A renaming of the items as a bijection of the outputs. -/
def relabel (B : ℕ) (τ : Perm (Fin m)) : Perm (SubsetOut m B) :=
  τ.finsetCongr.subtypeEquiv fun z => by simp

/-- The set after the renaming. -/
@[simp] theorem relabel_coe {B : ℕ} (τ : Perm (Fin m)) (z : SubsetOut m B) :
    (relabel B τ z : Finset (Fin m)) = (z : Finset (Fin m)).map τ.toEmbedding := rfl

/-- The release of a set of `B` items: the probability of `z` is in proportion to `∏ i ∈ z, w (σ i)`. -/
noncomputable def subsetLaw (w : Fin m → ℝ) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) : ℝ :=
  subsetWeight w σ z / ∑ z' : SubsetOut m B, subsetWeight w σ z'

/-- The normalizer does not depend on the ranking. -/
theorem sum_subsetWeight (w : Fin m → ℝ) (B : ℕ) (σ : Perm (Fin m)) :
    ∑ z : SubsetOut m B, subsetWeight w σ z = ∑ z : SubsetOut m B, subsetWeight w 1 z := by
  have h : ∀ z : SubsetOut m B, subsetWeight w σ z = subsetWeight w 1 (relabel B σ z) := fun z => by
    rw [relabel_coe, ← subsetWeight_mul, one_mul]
  simp only [h]
  exact Equiv.sum_comp (relabel B σ) fun z => subsetWeight w 1 z

/-- There is a set of `B` items if `B ≤ m`. -/
theorem nonempty_subsetOut {B : ℕ} (hB : B ≤ m) : Nonempty (SubsetOut m B) := by
  obtain ⟨z, -, hz⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := B) (by simpa using hB)
  exact ⟨⟨z, hz⟩⟩

/-- All probabilities are positive. -/
theorem subsetLaw_pos {w : Fin m → ℝ} (hw : ∀ r, 0 < w r) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) :
    0 < subsetLaw w B σ z :=
  div_pos (subsetWeight_pos hw _ _) (sum_pos (fun _ _ => subsetWeight_pos hw _ _) ⟨z, mem_univ _⟩)

/-- The probabilities have the sum `1`. -/
theorem sum_subsetLaw {w : Fin m → ℝ} (hw : ∀ r, 0 < w r) {B : ℕ} (hB : B ≤ m) (σ : Perm (Fin m)) :
    ∑ z, subsetLaw w B σ z = 1 := by
  have := nonempty_subsetOut hB
  simp only [subsetLaw]
  rw [← sum_div, div_self (sum_pos (fun _ _ => subsetWeight_pos hw _ _) univ_nonempty).ne']

/-- **The release of a set of `B` items** has the properties (E) and (C) for all positive antitone weights of the places. -/
theorem swapCoherent_subsetLaw {w : Fin m → ℝ} (hw : ∀ r, 0 < w r) (ha : Antitone w) (B : ℕ) :
    SwapCoherent (subsetLaw w B) fun i j => relabel B (swap i j) := by
  constructor
  · intro i j _ σ z
    rw [subsetLaw, subsetLaw, sum_subsetWeight, sum_subsetWeight w B σ, subsetWeight_mul, relabel_coe]
  · -- the sign of the difference depends on the output only
    have key : ∀ (ρ : Perm (Fin m)) (z : SubsetOut m B) (i j : Fin m), ρ i < ρ j →
        ∃ x ≥ 0, subsetLaw w B ρ z - subsetLaw w B ρ (relabel B (swap i j) z) =
          (if i ∈ z.1 ∧ j ∉ z.1 then 1 else if j ∈ z.1 ∧ i ∉ z.1 then -1 else 0) * x := by
      intro ρ z i j hij
      have hN : 0 ≤ ∑ z' : SubsetOut m B, subsetWeight w ρ z' := sum_nonneg fun _ _ => (subsetWeight_pos hw _ _).le
      have hd : 0 ≤ w (ρ i) - w (ρ j) := sub_nonneg.2 (ha hij.le)
      have hp : ∀ s : Finset (Fin m), 0 ≤ ∏ a ∈ s, w (ρ a) := fun s => prod_nonneg fun a _ => (hw _).le
      rw [subsetLaw, subsetLaw, ← sub_div, relabel_coe]
      by_cases hi : i ∈ z.1 <;> by_cases hj : j ∈ z.1
      · refine ⟨0, le_rfl, ?_⟩
        rw [map_swap_of_iff (by simp [hi, hj])]; simp
      · refine ⟨_, div_nonneg (mul_nonneg hd (hp (z.1.erase i))) hN, ?_⟩
        rw [subsetWeight_sub_map w ρ hi hj]; simp [hi, hj]
      · refine ⟨_, div_nonneg (mul_nonneg hd (hp (z.1.erase j))) hN, ?_⟩
        rw [swap_comm, subsetWeight_sub_map w ρ hj hi]; simp only [hi, hj]
        simp only [not_false_eq_true, and_self, ite_true, ite_false, not_true]
        ring
      · refine ⟨0, le_rfl, ?_⟩
        rw [map_swap_of_iff (by simp [hi, hj])]; simp
    intro i j σ σ' z h1 h2
    obtain ⟨x, hx, ex⟩ := key σ z i j h1
    obtain ⟨y, hy, ey⟩ := key σ' z i j h2
    rw [ex, ey]
    split_ifs
    · simpa using mul_nonneg hx hy
    · simpa using mul_nonneg hx hy
    · simp

end Subsets

/-! ### Geometric weights: the law of the paper, the exact pure value and the closed form -/

section Geometric

open Polynomial

variable {m : ℕ}

/-- The number of pairs of an item in `z` and an item outside `z` for which the item outside has the better place. -/
def crossings (σ : Perm (Fin m)) (z : Finset (Fin m)) : ℕ := #{p ∈ z ×ˢ zᶜ | σ p.2 < σ p.1}

/-- There are at most `B (m - B)` crossings. -/
theorem crossings_le (σ : Perm (Fin m)) (z : Finset (Fin m)) : crossings σ z ≤ #z * (m - #z) := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product, card_compl, Fintype.card_fin]

/-- The reversal changes the number of crossings to `B (m - B)` minus this number. -/
theorem crossings_revRank (σ : Perm (Fin m)) (z : Finset (Fin m)) :
    crossings (revRank σ) z + crossings σ z = #z * (m - #z) := by
  have h : #(z ×ˢ zᶜ) = #z * (m - #z) := by rw [card_product, card_compl, Fintype.card_fin]
  rw [← h, crossings, crossings, add_comm, ← card_filter_add_card_filter_not (s := z ×ˢ zᶜ) fun p => σ p.2 < σ p.1]
  congr 2
  refine filter_congr fun p hp => ?_
  have hne : σ p.2 ≠ σ p.1 := fun e => by
    have := σ.injective e
    simp only [mem_product, mem_compl] at hp
    exact hp.2 (this ▸ hp.1)
  simp only [revRank_apply, Fin.rev_lt_rev, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩

/-- The number of crossings after a renaming of the items. -/
theorem crossings_mul (σ τ : Perm (Fin m)) (z : Finset (Fin m)) :
    crossings (σ * τ) z = crossings σ (z.map τ.toEmbedding) := by
  refine card_equiv (τ.prodCongr τ) fun p => ?_
  rw [mem_filter, mem_filter]
  simp

/-- The sum of the places of the items in `z`. -/
theorem sum_places (σ : Perm (Fin m)) (z : Finset (Fin m)) :
    ∑ i ∈ z, (σ i : ℕ) = crossings σ z + (#z).choose 2 := by
  have h1 : ∀ i, (σ i : ℕ) = ∑ j, if σ j < σ i then 1 else 0 := fun i => by
    rw [Equiv.sum_comp σ fun j => if j < σ i then 1 else 0, ← card_filter, ← Fin.card_Iio (σ i)]
    congr 1
    ext j
    simp
  have h2 : ∑ i ∈ z, ∑ j ∈ zᶜ, (if σ j < σ i then 1 else 0) = crossings σ z := by
    rw [crossings, card_filter, sum_product]
  have h3 : 2 * ∑ i ∈ z, ∑ j ∈ z, (if σ j < σ i then 1 else 0) = #z * (#z - 1) := by
    have h4 : ∑ i ∈ z, ∑ j ∈ z, (if σ j < σ i then 1 else 0) = ∑ i ∈ z, ∑ j ∈ z, (if σ i < σ j then 1 else 0) := sum_comm
    rw [two_mul]
    nth_rw 2 [h4]
    simp only [← sum_add_distrib]
    calc _ = ∑ i ∈ z, #(z.erase i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [card_eq_sum_ones, ← filter_ne' z i, sum_filter]
          refine sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy (σ j) (σ i) with h | h | h
          · have : j ≠ i := fun e => h.ne (congrArg σ e)
            simp [h, h.not_gt, this]
          · simp [σ.injective h]
          · have : j ≠ i := fun e => h.ne' (congrArg σ e)
            simp [h, h.not_gt, this]
      _ = _ := by rw [sum_congr rfl fun i hi => card_erase_of_mem hi, sum_const, smul_eq_mul]
  have h5 : ∑ i ∈ z, ∑ j ∈ z, (if σ j < σ i then 1 else 0) = (#z).choose 2 := by
    rw [Nat.choose_two_right]; omega
  rw [sum_congr rfl fun i _ => h1 i, sum_congr rfl fun i _ => (sum_add_sum_compl z _).symm, sum_add_distrib, h2, h5, add_comm]

/-- The set of the `B` best items has no crossing. -/
theorem exists_crossings_eq_zero {B : ℕ} (hB : B ≤ m) (σ : Perm (Fin m)) : ∃ z : SubsetOut m B, crossings σ z = 0 := by
  have hc : #{i | (σ i : ℕ) < B} = B := by
    have h1 : #{i | (σ i : ℕ) < B} = #{r : Fin m | (r : ℕ) < B} := card_equiv σ fun i => by simp
    rw [h1, Fin.card_filter_val_lt]; omega
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [crossings, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨i, j⟩ hp
  simp only [mem_product, mem_filter, mem_univ, true_and, mem_compl, not_lt] at hp ⊢
  exact Fin.le_def.2 (hp.1.le.trans hp.2)

/-- The polynomial `∑ z, X ^ crossings z` over the sets `z` of `B` items. Its recurrence is `crossPoly_succ`. -/
noncomputable def crossPoly (m B : ℕ) : ℕ[X] := ∑ z : SubsetOut m B, X ^ crossings 1 (z : Finset (Fin m))

/-- The polynomial does not depend on the ranking. -/
theorem crossPoly_eq (B : ℕ) (σ : Perm (Fin m)) : crossPoly m B = ∑ z : SubsetOut m B, X ^ crossings σ (z : Finset (Fin m)) := by
  have h : ∀ z : SubsetOut m B, crossings σ z = crossings 1 (relabel B σ z).1 := fun z => by
    rw [relabel_coe, ← crossings_mul, one_mul]
  simp only [h]
  exact (Equiv.sum_comp (relabel B σ) fun z => (X : ℕ[X]) ^ crossings 1 (z : Finset (Fin m))).symm

/-- The geometric weights: the place `r` has the weight `q ^ r`. -/
noncomputable def placeWeight (m : ℕ) (q : ℝ) : Fin m → ℝ := fun r => q ^ (r : ℕ)

/-- The geometric weights are positive. -/
theorem placeWeight_pos {q : ℝ} (hq : 0 < q) (r : Fin m) : 0 < placeWeight m q r := pow_pos hq _

/-- The geometric weights are antitone for `0 ≤ q ≤ 1`. -/
theorem antitone_placeWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Antitone (placeWeight m q) := fun _ _ h =>
  pow_le_pow_of_le_one hq0 hq1 h

/-- The law with geometric weights in terms of the crossings. The normalizer is the value of `crossPoly m B` at `q`. -/
theorem subsetLaw_geom {q : ℝ} (hq : 0 < q) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) :
    subsetLaw (placeWeight m q) B σ z = q ^ crossings σ (z : Finset (Fin m)) / aeval q (crossPoly m B) := by
  have h : ∀ z : SubsetOut m B, subsetWeight (placeWeight m q) σ z = q ^ crossings σ (z : Finset (Fin m)) * q ^ B.choose 2 :=
    fun z => by
      rw [subsetWeight, ← pow_add, ← congrArg (fun n => n.choose 2) z.2, ← sum_places, ← prod_pow_eq_pow_sum]
      rfl
  rw [subsetLaw, h, sum_congr rfl fun z _ => h z, ← sum_mul, mul_div_mul_right _ _ (pow_pos hq _).ne', crossPoly_eq B σ]
  simp

/-- The normalizer is positive. -/
theorem aeval_crossPoly_pos {q : ℝ} (hq : 0 < q) {B : ℕ} (hB : B ≤ m) : 0 < aeval q (crossPoly m B) := by
  have := nonempty_subsetOut hB
  simp only [crossPoly, map_sum, map_pow, aeval_X]
  exact sum_pos (fun _ _ => pow_pos hq _) univ_nonempty

/-- The law as the paper prints it. The places in the paper start at `1`, so the place of the item `i` is `σ i + 1`. -/
noncomputable def rankAwareLaw (η : ℝ) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) : ℝ :=
  Real.exp (η * ∑ i ∈ (z : Finset (Fin m)), ((B : ℝ) + 1 / 2 - ((σ i : ℕ) + 1))) /
    ∑ z' : SubsetOut m B, Real.exp (η * ∑ i ∈ (z' : Finset (Fin m)), ((B : ℝ) + 1 / 2 - ((σ i : ℕ) + 1)))

/-- The law of the paper is the release of a set with the geometric weights of `q = e^(-η)`. -/
theorem rankAwareLaw_eq (η : ℝ) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) :
    rankAwareLaw η B σ z = subsetLaw (placeWeight m (Real.exp (-η))) B σ z := by
  have h : ∀ z : SubsetOut m B, Real.exp (η * ∑ i ∈ (z : Finset (Fin m)), ((B : ℝ) + 1 / 2 - ((σ i : ℕ) + 1))) =
      subsetWeight (placeWeight m (Real.exp (-η))) σ z * Real.exp (η * (B * (B - 1 / 2))) := fun z => by
    simp only [subsetWeight, placeWeight, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    have h1 : ∑ i ∈ (z : Finset (Fin m)), ((B : ℝ) + 1 / 2 - ((σ i : ℕ) + 1)) =
        B * (B - 1 / 2) - ∑ i ∈ (z : Finset (Fin m)), ((σ i : ℕ) : ℝ) := by
      rw [sum_sub_distrib, sum_const, sum_add_distrib, sum_const, z.2]
      simp only [nsmul_eq_mul, mul_one]
      ring
    rw [h1, mul_sub, ← sum_mul]
    ring
  rw [rankAwareLaw, h, sum_congr rfl fun z _ => h z, ← sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne', subsetLaw]

/-- The law of the paper has the properties (E) and (C). -/
theorem swapCoherent_rankAwareLaw {η : ℝ} (hη : 0 ≤ η) (B : ℕ) :
    SwapCoherent (rankAwareLaw (m := m) η B) fun i j => relabel B (swap i j) := by
  have h : rankAwareLaw (m := m) η B = subsetLaw (placeWeight m (Real.exp (-η))) B := by
    funext σ z; exact rankAwareLaw_eq η B σ z
  rw [h]
  exact swapCoherent_subsetLaw (placeWeight_pos (Real.exp_pos _))
    (antitone_placeWeight (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))) B

/-- All probabilities of the law of the paper are positive. -/
theorem rankAwareLaw_pos (η : ℝ) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) : 0 < rankAwareLaw η B σ z := by
  rw [rankAwareLaw_eq]; exact subsetLaw_pos (placeWeight_pos (Real.exp_pos _)) B σ z

/-- The probabilities of the law of the paper have the sum `1`. -/
theorem sum_rankAwareLaw (η : ℝ) {B : ℕ} (hB : B ≤ m) (σ : Perm (Fin m)) : ∑ z, rankAwareLaw η B σ z = 1 := by
  simp only [rankAwareLaw_eq]; exact sum_subsetLaw (placeWeight_pos (Real.exp_pos _)) hB σ

/-- The largest ratio of two probabilities of one output is `q ^ (-(B (m - B)))`, and it is attained. -/
theorem isGreatest_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {B : ℕ} (hB : B ≤ m) (σ : Perm (Fin m)) :
    IsGreatest {x | ∃ σ' z, x = subsetLaw (placeWeight m q) B σ z / subsetLaw (placeWeight m q) B σ' z} ((q ^ (B * (m - B)))⁻¹) := by
  have hG := (aeval_crossPoly_pos hq0 hB).ne'
  have hr : ∀ σ' (z : SubsetOut m B), subsetLaw (placeWeight m q) B σ z / subsetLaw (placeWeight m q) B σ' z =
      q ^ crossings σ (z : Finset (Fin m)) / q ^ crossings σ' (z : Finset (Fin m)) := fun σ' z => by
    rw [subsetLaw_geom hq0, subsetLaw_geom hq0, div_div_div_cancel_right₀ hG]
  constructor
  · obtain ⟨z, hz⟩ := exists_crossings_eq_zero hB σ
    refine ⟨revRank σ, z, ?_⟩
    have := crossings_revRank σ (z : Finset (Fin m))
    rw [hz, add_zero, z.2] at this
    rw [hr, hz, this, pow_zero, one_div]
  · rintro _ ⟨σ', z, rfl⟩
    rw [hr, ← one_div]
    have := crossings_le σ' (z : Finset (Fin m))
    rw [z.2] at this
    exact div_le_div₀ zero_le_one (pow_le_one₀ hq0.le hq1) (pow_pos hq0 _) (pow_le_pow_of_le_one hq0.le hq1 this)

end Geometric

/-! ### A recurrence for the polynomial of the closed form -/

section Recurrence

open Polynomial

/-- The start of the recurrence: sets with no item. -/
theorem crossPoly_zero_right (m : ℕ) : crossPoly m 0 = 1 := by
  have h : ∀ z : SubsetOut m 0, (X : ℕ[X]) ^ crossings 1 (z : Finset (Fin m)) = 1 := fun z => by
    rw [card_eq_zero.1 z.2]; simp [crossings]
  have hc : Fintype.card (SubsetOut m 0) = 1 := by simp
  rw [crossPoly, sum_congr rfl fun z _ => h z, sum_const, card_univ, hc, one_smul]

/-- The start of the recurrence: there is no set with more than `m` items. -/
theorem crossPoly_of_lt {m B : ℕ} (h : m < B) : crossPoly m B = 0 := by
  have : IsEmpty (SubsetOut m B) := ⟨fun z => by
    have h1 := card_le_univ (z : Finset (Fin m))
    rw [z.2, Fintype.card_fin] at h1
    omega⟩
  rw [crossPoly, univ_eq_empty, sum_empty]

private theorem crossPoly_powersetCard (m B : ℕ) : crossPoly m B = ∑ z ∈ powersetCard B univ, X ^ crossings (1 : Perm (Fin m)) z :=
  (sum_subtype (powersetCard B univ) (fun _ => mem_powersetCard_univ) fun z => X ^ crossings (1 : Perm (Fin m)) z).symm

private theorem crossings_castSucc {m : ℕ} (z : Finset (Fin m)) : crossings 1 (z.map Fin.castSuccEmb) = crossings 1 z := by
  symm
  refine card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter] at hp ⊢
    simpa using hp
  · intro p _ p' _ h
    simpa [Prod.ext_iff] using h
  · rintro ⟨a, b⟩ h
    rw [mem_filter] at h
    simp only [mem_product, mem_map, mem_compl, Perm.one_apply, Fin.coe_castSuccEmb] at h
    obtain ⟨⟨⟨a, ha, rfl⟩, hb⟩, hlt⟩ := h
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (lt_of_lt_of_le hlt (Fin.le_last _)).ne
    refine ⟨(a, b), ?_, rfl⟩
    rw [mem_filter]
    simpa [ha] using And.intro (fun h => hb ⟨b, h, rfl⟩) hlt

private theorem crossings_insert_last {m : ℕ} (z : Finset (Fin m)) :
    crossings 1 (insert (Fin.last m) (z.map Fin.castSuccEmb)) = (m - #z) + crossings 1 z := by
  have hl : Fin.last m ∉ z.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have h1 := sum_places 1 (insert (Fin.last m) (z.map Fin.castSuccEmb))
  have h2 := sum_places 1 z
  have h4 : (#z + 1).choose 2 = #z + (#z).choose 2 := by rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
  rw [sum_insert hl, card_insert_of_notMem hl, sum_map, card_map, h4] at h1
  simp only [Perm.one_apply, Fin.val_last, Fin.coe_castSuccEmb, Fin.val_castSucc] at h1 h2
  have h3 := card_le_univ z
  rw [Fintype.card_fin] at h3
  omega

/-- The recurrence of the Gaussian binomials. With `crossPoly_zero_right` and `crossPoly_of_lt` it determines all the polynomials. -/
theorem crossPoly_succ (m B : ℕ) : crossPoly (m + 1) (B + 1) = crossPoly m (B + 1) + X ^ (m - B) * crossPoly m B := by
  have hu : (univ : Finset (Fin (m + 1))) = insert (Fin.last m) (univ.map Fin.castSuccEmb) := by
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl <;> simp
  have hl : Fin.last m ∉ (univ : Finset (Fin m)).map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  have hl' : ∀ z : Finset (Fin m), Fin.last m ∉ z.map Fin.castSuccEmb := fun z => by simp [Fin.castSucc_ne_last]
  simp only [crossPoly_powersetCard]
  rw [hu, powersetCard_succ_insert hl, sum_union, powersetCard_map, powersetCard_map, sum_map, sum_image, sum_map, mul_sum]
  · congr 1
    · exact sum_congr rfl fun z _ => by simp [mapEmbedding_apply, crossings_castSucc]
    · refine sum_congr rfl fun z hz => ?_
      rw [← pow_add, ← (mem_powersetCard.1 hz).2, ← crossings_insert_last]
      simp [mapEmbedding_apply]
  · intro z hz z' hz' h
    simp only [coe_map, Set.mem_image, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hz hz'
    obtain ⟨y, -, rfl⟩ := hz
    obtain ⟨y', -, rfl⟩ := hz'
    simpa [erase_insert (hl' _)] using congrArg (fun s => s.erase (Fin.last m)) h
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨y, -, rfl⟩ := mem_image.1 hz'
    exact hl ((mem_powersetCard.1 hz).1 (mem_insert_self _ _))

/-- The sum of the coefficients is the number of sets. -/
theorem eval_one_crossPoly (m B : ℕ) : (crossPoly m B).eval 1 = m.choose B := by
  simp [crossPoly, eval_finsetSum]

/-- An example: four items, sets of two items. -/
theorem crossPoly_four_two : crossPoly 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
  simp only [crossPoly_succ, crossPoly_zero_right, crossPoly_of_lt (Nat.zero_lt_succ _)]
  norm_num
  ring

end Recurrence

/-! ### `N` lists with the law of the paper -/

section GeometricLists

open Polynomial MeasureTheory ProbabilityTheory PrintedLabelDP

private theorem rankAwareLaw_exp {m : ℕ} (η : ℝ) (B : ℕ) (σ : Perm (Fin m)) (z : SubsetOut m B) :
    rankAwareLaw η B σ z = Real.exp (-(η * crossings σ (z : Finset (Fin m)))) / aeval (Real.exp (-η)) (crossPoly m B) := by
  rw [rankAwareLaw_eq, subsetLaw_geom (Real.exp_pos _), ← Real.exp_nat_mul]
  ring_nf

/-- The largest change of the probability of one output for one list. -/
theorem rankAwareLaw_le {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {B : ℕ} (σ σ' : Perm (Fin m)) (z : SubsetOut m B) :
    rankAwareLaw η B σ z ≤ Real.exp (η * (B * (m - B) : ℕ)) * rankAwareLaw η B σ' z := by
  have hG : 0 < aeval (Real.exp (-η)) (crossPoly m B) := aeval_crossPoly_pos (Real.exp_pos _) (by
    rw [← z.2]; simpa using card_le_univ (z : Finset (Fin m)))
  have h1 : (crossings σ' (z : Finset (Fin m)) : ℝ) ≤ (B * (m - B) : ℕ) := by
    have := crossings_le σ' (z : Finset (Fin m))
    rw [z.2] at this
    exact_mod_cast this
  rw [rankAwareLaw_exp, rankAwareLaw_exp, ← mul_div_assoc, ← Real.exp_add]
  gcongr
  have h2 := mul_le_mul_of_nonneg_left h1 hη
  have h3 : 0 ≤ η * crossings σ (z : Finset (Fin m)) := mul_nonneg hη (Nat.cast_nonneg _)
  linarith

/-- The set of the best `B` items has this change if the ranking is reversed. -/
theorem exists_rankAwareLaw_eq {m : ℕ} (η : ℝ) {B : ℕ} (hB : B ≤ m) (σ : Perm (Fin m)) :
    ∃ z : SubsetOut m B, rankAwareLaw η B σ z = Real.exp (η * (B * (m - B) : ℕ)) * rankAwareLaw η B (revRank σ) z := by
  obtain ⟨z, hz⟩ := exists_crossings_eq_zero hB σ
  refine ⟨z, ?_⟩
  have := crossings_revRank σ (z : Finset (Fin m))
  rw [hz, add_zero, z.2] at this
  rw [rankAwareLaw_exp, rankAwareLaw_exp, ← mul_div_assoc, ← Real.exp_add, hz, this]
  simp

variable {ι : Type*} [Fintype ι]

/-- **The exact pure value.** The least parameter of pure differential privacy for all lists together is `∑ k, η k * (B k * (m k - B k))`. -/
theorem isLeast_pureDP_lists [DecidableEq ι] {m B : ι → ℕ} (hB : ∀ k, B k ≤ m k) {η : ι → ℝ} (hη : ∀ k, 0 ≤ η k)
    [MeasurableSpace (∀ k, SubsetOut (m k) (B k))] [MeasurableSingletonClass (∀ k, SubsetOut (m k) (B k))] :
    IsLeast {ε : ℝ | ∀ σ σ' : ∀ k, Perm (Fin (m k)), Indist (Curve.pureDP ε)
        (itemLaw (listsLaw (fun k => rankAwareLaw (η k) (B k)) σ))
        (itemLaw (listsLaw (fun k => rankAwareLaw (η k) (B k)) σ'))}
      (∑ k, η k * (B k * (m k - B k) : ℕ)) := by
  constructor
  · intro σ σ'
    refine indist_itemLaw fun o => ?_
    rw [Real.exp_sum, listsLaw, listsLaw, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun k _ => (rankAwareLaw_pos _ _ _ _).le) fun k _ => rankAwareLaw_le (hη k) _ _ _
  · intro ε hε
    choose z hz using fun k => exists_rankAwareLaw_eq (η k) (hB k) (1 : Perm (Fin (m k)))
    have h1 := Indist.pureDP_singleton (hε (fun k => revRank 1) fun _ => 1) z
    have h0 : 0 < listsLaw (fun k => rankAwareLaw (η k) (B k)) (fun k => revRank 1) z :=
      prod_pos fun k _ => rankAwareLaw_pos _ _ _ _
    rw [itemLaw_singleton, itemLaw_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le h0.le)] at h1
    have h2 : listsLaw (fun k => rankAwareLaw (η k) (B k)) (fun _ => 1) z =
        Real.exp (∑ k, η k * (B k * (m k - B k) : ℕ)) * listsLaw (fun k => rankAwareLaw (η k) (B k)) (fun k => revRank 1) z := by
      rw [Real.exp_sum, listsLaw, listsLaw, ← prod_mul_distrib]
      exact prod_congr rfl fun k _ => hz k
    rw [h2] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 h0)

/-- The noise parameter of the paper for the budget `ε`: `η = ε / max(B, m - B)`. -/
noncomputable def printedEta (m B : ℕ) (ε : ℝ) : ℝ := ε / (max B (m - B) : ℕ)

/-- With the parameter of the paper, one list has the pure value `min(B, m - B) ε`. -/
theorem printedEta_mul {m B : ℕ} (hm : 0 < m) (ε : ℝ) :
    printedEta m B ε * (B * (m - B) : ℕ) = (min B (m - B) : ℕ) * ε := by
  have h : ((max B (m - B) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < max B (m - B) := by omega
    exact_mod_cast this.ne'
  rw [printedEta, ← min_mul_max B (m - B), Nat.cast_mul]
  field_simp

/-- With the parameter `η` of the paper, the exact pure value of `N` lists is `N * min(B, m - B) * ε`. -/
theorem isLeast_pureDP_printed {m B N : ℕ} (hm : 0 < m) (hB : B ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    [MeasurableSpace (Fin N → SubsetOut m B)] [MeasurableSingletonClass (Fin N → SubsetOut m B)] :
    IsLeast {ε' : ℝ | ∀ σ σ' : Fin N → Perm (Fin m), Indist (Curve.pureDP ε')
        (itemLaw (listsLaw (fun _ => rankAwareLaw (printedEta m B ε) B) σ))
        (itemLaw (listsLaw (fun _ => rankAwareLaw (printedEta m B ε) B) σ'))}
      (N * (min B (m - B) : ℕ) * ε) := by
  have h := isLeast_pureDP_lists (ι := Fin N) (m := fun _ => m) (B := fun _ => B) (fun _ => hB)
    (η := fun _ => printedEta m B ε) fun _ => div_nonneg hε (Nat.cast_nonneg _)
  simp only [printedEta_mul hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h
  exact h

/-- The exact pure value is at most the printed bound `N (m - 1) ε`. -/
theorem pure_le_printed (m B N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    N * (min B (m - B) : ℕ) * ε ≤ N * ((m - 1 : ℕ) : ℝ) * ε := by
  have h : min B (m - B) ≤ m - 1 := by omega
  gcongr

/-- The printed bound `N (m - 1) ε` of Appendix A.3 is valid. -/
theorem printed_bound_valid {m B N : ℕ} (hm : 0 < m) (hB : B ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    [MeasurableSpace (Fin N → SubsetOut m B)] [MeasurableSingletonClass (Fin N → SubsetOut m B)]
    (σ σ' : Fin N → Perm (Fin m)) : Indist (Curve.pureDP (N * ((m - 1 : ℕ) : ℝ) * ε))
      (itemLaw (listsLaw (fun _ => rankAwareLaw (printedEta m B ε) B) σ))
      (itemLaw (listsLaw (fun _ => rankAwareLaw (printedEta m B ε) B) σ')) :=
  Indist.mono ((isLeast_pureDP_printed hm hB hε).1 σ σ') (Curve.approx_mono (pure_le_printed m B N hε) le_rfl)

/-- For at least three items the exact pure value is strictly less than the printed bound. -/
theorem pure_lt_printed {m N : ℕ} (hm : 3 ≤ m) (B : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    N * (min B (m - B) : ℕ) * ε < N * ((m - 1 : ℕ) : ℝ) * ε := by
  have h : min B (m - B) < m - 1 := by omega
  gcongr

/-- The coefficients of the product of the polynomials count the outputs. -/
private theorem prod_crossPoly [DecidableEq ι] {m B : ι → ℕ} (σ : ∀ k, Perm (Fin (m k))) :
    ∏ k, crossPoly (m k) (B k) =
      ∑ o : ∀ k, SubsetOut (m k) (B k), X ^ ∑ k, crossings (σ k) (o k : Finset (Fin (m k))) := by
  rw [prod_congr rfl fun k _ => crossPoly_eq (B k) (σ k), Fintype.prod_sum]
  simp only [prod_pow_eq_pow_sum]

/-- **Closed form.** The divergence of the product of the reversal pairs for geometric weights with one `q`. The numbers `m k` and `B k`
can depend on the list. -/
theorem finHockeyStick_lists_geom [DecidableEq ι] {m B : ι → ℕ} (hB : ∀ k, B k ≤ m k) {q : ℝ} (hq : 0 < q) (c : ℝ)
    (σ : ∀ k, Perm (Fin (m k))) :
    finHockeyStick c (listsLaw (fun k => subsetLaw (placeWeight (m k) q) (B k)) σ)
        (listsLaw (fun k => subsetLaw (placeWeight (m k) q) (B k)) fun k => revRank (σ k)) =
      (∑ j ∈ range (∑ k, B k * (m k - B k) + 1), ((∏ k, crossPoly (m k) (B k)).coeff j : ℝ) *
        max (q ^ j - c * q ^ (∑ k, B k * (m k - B k) - j)) 0) / aeval q (∏ k, crossPoly (m k) (B k)) := by
  set K := ∑ k, B k * (m k - B k)
  set G := aeval q (∏ k, crossPoly (m k) (B k)) with hG
  have hG' : G = ∏ k, aeval q (crossPoly (m k) (B k)) := by rw [hG, map_prod]
  have hG0 : 0 < G := by rw [hG']; exact prod_pos fun k _ => aeval_crossPoly_pos hq (hB k)
  let e : (∀ k, SubsetOut (m k) (B k)) → ℕ := fun o => ∑ k, crossings (σ k) (o k : Finset (Fin (m k)))
  have hrev : ∀ o : ∀ k, SubsetOut (m k) (B k),
      ∑ k, crossings (revRank (σ k)) (o k : Finset (Fin (m k))) + e o = K := fun o => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [crossings_revRank, (o k).2]
  have hlaw : ∀ (ρ : ∀ k, Perm (Fin (m k))) o, listsLaw (fun k => subsetLaw (placeWeight (m k) q) (B k)) ρ o =
      q ^ (∑ k, crossings (ρ k) (o k : Finset (Fin (m k)))) / G := fun ρ o => by
    simp only [listsLaw, subsetLaw_geom hq]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, hG']
  have hterm : ∀ o, max (listsLaw (fun k => subsetLaw (placeWeight (m k) q) (B k)) σ o -
      c * listsLaw (fun k => subsetLaw (placeWeight (m k) q) (B k)) (fun k => revRank (σ k)) o) 0 =
      max (q ^ e o - c * q ^ (K - e o)) 0 / G := fun o => by
    have h1 : ∑ k, crossings (revRank (σ k)) (o k : Finset (Fin (m k))) = K - e o := by have := hrev o; omega
    rw [hlaw, hlaw, h1, ← max_div_div_right hG0.le, zero_div]
    congr 1
    ring
  rw [finHockeyStick, sum_congr rfl fun o _ => hterm o, ← sum_div]
  congr 1
  -- sort the outputs by the total number of crossings
  rw [prod_crossPoly σ]
  simp only [finsetSum_coeff, coeff_X_pow, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  have hmem : e o ∈ range (K + 1) := by have := hrev o; rw [mem_range]; omega
  rw [sum_eq_single_of_mem _ hmem fun j _ hj => by rw [ite_eq_right hj]; simp]
  simp [e]

/-- **The exact curve of one annotator with `N` lists and the law of the paper**, for each real `ε`. The maximum over all profiles `σ'` is
attained if each list is reversed (`isGreatest_hockey_lists`), and it does not depend on the true profile `σ`. -/
theorem isGreatest_rankAware_lists {m B N : ℕ} (hB : B ≤ m) {η : ℝ} (hη : 0 ≤ η) (ε : ℝ) (σ : Fin N → Perm (Fin m)) :
    IsGreatest (Set.range fun σ' : Fin N → Perm (Fin m) => finHockeyStick (Real.exp ε)
        (listsLaw (fun _ => rankAwareLaw η B) σ) (listsLaw (fun _ => rankAwareLaw η B) σ'))
      ((∑ j ∈ range (N * (B * (m - B)) + 1), ((crossPoly m B ^ N).coeff j : ℝ) *
        max (Real.exp (-η) ^ j - Real.exp ε * Real.exp (-η) ^ (N * (B * (m - B)) - j)) 0) /
          aeval (Real.exp (-η)) (crossPoly m B) ^ N) := by
  have h := isGreatest_hockey_lists (ι := Fin N) (m := fun _ => m) (fun _ => swapCoherent_rankAwareLaw hη B)
    (fun _ σ z => (rankAwareLaw_pos η B σ z).le) (Real.exp_pos ε).le σ
  have hl : (fun _ : Fin N => rankAwareLaw (m := m) η B) = fun _ => subsetLaw (placeWeight m (Real.exp (-η))) B := by
    funext _ σ z; exact rankAwareLaw_eq η B σ z
  have h2 := finHockeyStick_lists_geom (ι := Fin N) (m := fun _ => m) (B := fun _ => B) (fun _ => hB) (Real.exp_pos (-η))
    (Real.exp ε) σ
  simp only [sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, map_pow] at h2
  rw [hl] at h ⊢
  rwa [h2] at h

/-- **Adaptive lists with the law of the paper.** The rankings `τ k y` and `τ' k y` in step `k` can depend on the earlier outputs `y`, for
example because the prompt depends on them. The closed form is an upper bound for the curve of the transcript. -/
theorem hockeyStick_adaptive_rankAware_le {m B : ℕ} (hB : B ≤ m) {η : ℝ} (hη : 0 ≤ η) [MeasurableSpace (SubsetOut m B)]
    [MeasurableSingletonClass (SubsetOut m B)] {κ κ' : ∀ k : ℕ, Kernel (Fin k → SubsetOut m B) (SubsetOut m B)}
    [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (κ' k)] {τ τ' : ∀ k : ℕ, (Fin k → SubsetOut m B) → Perm (Fin m)}
    (hκ : ∀ k y, κ k y = itemLaw (rankAwareLaw η B (τ k y))) (hκ' : ∀ k y, κ' k y = itemLaw (rankAwareLaw η B (τ' k y)))
    (N : ℕ) (ε : ℝ) :
    hockeyStick ε (adaptiveRun κ N) (adaptiveRun κ' N) ≤
      ENNReal.ofReal ((∑ j ∈ range (N * (B * (m - B)) + 1), ((crossPoly m B ^ N).coeff j : ℝ) *
        max (Real.exp (-η) ^ j - Real.exp ε * Real.exp (-η) ^ (N * (B * (m - B)) - j)) 0) /
          aeval (Real.exp (-η)) (crossPoly m B) ^ N) := by
  refine (hockeyStick_adaptive_lists_le (m := fun _ => m) (fun _ => swapCoherent_rankAwareLaw hη B)
    (fun _ σ z => (rankAwareLaw_pos η B σ z).le) (fun _ σ => sum_rankAwareLaw η hB σ) hκ hκ' (fun _ => 1) N ε).trans ?_
  have h1 := (isGreatest_rankAware_lists (N := N) hB hη ε fun _ => 1).2 ⟨fun _ => revRank 1, rfl⟩
  exact ENNReal.ofReal_le_ofReal h1

end GeometricLists

/-! ### Mallows laws with the Kendall distance -/

section Mallows

variable {m : ℕ}

/-- The Kendall distance of two rankings: the number of pairs of items that they order differently. -/
def kendall (σ τ : Perm (Fin m)) : ℕ := #{p : Fin m × Fin m | σ p.1 < σ p.2 ∧ τ p.2 < τ p.1}

/-- The Kendall distance does not change if the items are renamed in both rankings. -/
theorem kendall_mul (σ τ ρ : Perm (Fin m)) : kendall (σ * ρ) (τ * ρ) = kendall σ τ :=
  card_equiv (ρ.prodCongr ρ) fun p => by rw [mem_filter, mem_filter]; simp

/-- For one prompt, the Kendall distance is the distance `rankDist` of `DPLean.PostTraining.RankingRelease`. -/
theorem kendall_eq_rankDist (σ τ : Perm (Fin m)) :
    kendall σ τ = rankDist (K := fun _ : Unit => m) (fun _ => σ) (fun _ => τ) := by
  symm
  refine card_bij (fun q _ => if σ q.2.1.1 < σ q.2.1.2 then q.2.1 else q.2.1.swap) ?_ ?_ ?_
  · rintro ⟨⟨⟩, ⟨⟨a, b⟩, hab⟩⟩ hq
    have h1 : σ a ≠ σ b := σ.injective.ne (ne_of_lt hab)
    have h2 : τ a ≠ τ b := τ.injective.ne (ne_of_lt hab)
    simp only [mem_filter, mem_univ, true_and, rankLabels, ne_eq, decide_eq_decide] at hq ⊢
    rw [Fin.lt_def, Fin.lt_def] at hq
    rw [Ne, Fin.ext_iff] at h1 h2
    split_ifs with h <;> rw [Fin.lt_def] at h <;> simp only [Prod.fst_swap, Prod.snd_swap, Fin.lt_def] <;> omega
  · rintro ⟨⟨⟩, ⟨⟨a, b⟩, hab⟩⟩ _ ⟨⟨⟩, ⟨⟨a', b'⟩, hab'⟩⟩ _ h
    simp only at hab hab' h
    split_ifs at h <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · rfl
    · exact absurd hab hab'.not_gt
    · exact absurd hab hab'.not_gt
    · rfl
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    rcases lt_trichotomy a b with h | h | h
    · refine ⟨⟨(), ⟨(a, b), h⟩⟩, ?_, by simp [hp.1]⟩
      simp [rankLabels, hp.1, hp.2.le]
    · subst h; exact absurd hp.1 (lt_irrefl _)
    · refine ⟨⟨(), ⟨(b, a), h⟩⟩, ?_, by simp [hp.1.le]⟩
      simp [rankLabels, hp.1.le, hp.2]

/-- The exchange of a pair on which the two rankings agree does not decrease the Kendall distance. -/
theorem kendall_le_swap {σ τ : Perm (Fin m)} {i j : Fin m} (h1 : σ i < σ j) (h2 : τ i < τ j) :
    kendall σ τ ≤ kendall σ (τ * swap i j) := by
  have hij : i ≠ j := fun e => by simp [e] at h1
  let D : Perm (Fin m) → Fin m × Fin m → ℕ := fun ρ p => if σ p.1 < σ p.2 ∧ ρ p.2 < ρ p.1 then 1 else 0
  let s : Perm (Fin m × Fin m) := (swap i j).prodCongr (swap i j)
  have hD : ∀ ρ, kendall σ ρ = ∑ p, D ρ p := fun ρ => card_filter _ _
  have h2D : ∀ ρ, 2 * kendall σ ρ = ∑ p, (D ρ p + D ρ (s p)) := fun ρ => by
    rw [sum_add_distrib, Equiv.sum_comp s (D ρ), hD]; ring
  have key : ∀ p, D τ p + D τ (s p) ≤ D (τ * swap i j) p + D (τ * swap i j) (s p) := by
    rintro ⟨a, b⟩
    rw [Fin.lt_def] at h1 h2
    simp only [D, s, prodCongr_apply, Prod.map_apply, Perm.mul_apply, swap_apply_self, Fin.lt_def]
    by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp only [hai, haj, hbi, hbj, swap_apply_left, swap_apply_right, swap_apply_def, ite_false] <;>
      split_ifs <;> omega
  have := sum_le_sum fun p (_ : p ∈ univ) => key p
  rw [← h2D, ← h2D] at this
  omega

/-- The Mallows law with the centre `σ`, the Kendall distance and the parameter `q`. -/
noncomputable def mallowsLaw (q : ℝ) (σ τ : Perm (Fin m)) : ℝ := q ^ kendall σ τ / ∑ τ', q ^ kendall σ τ'

/-- The probabilities of the Mallows law are positive. -/
theorem mallowsLaw_pos {q : ℝ} (hq : 0 < q) (σ τ : Perm (Fin m)) : 0 < mallowsLaw q σ τ :=
  div_pos (pow_pos hq _) (sum_pos (fun _ _ => pow_pos hq _) univ_nonempty)

/-- The probabilities of the Mallows law have the sum `1`. -/
theorem sum_mallowsLaw {q : ℝ} (hq : 0 < q) (σ : Perm (Fin m)) : ∑ τ, mallowsLaw q σ τ = 1 := by
  simp only [mallowsLaw]
  rw [← sum_div, div_self (sum_pos (fun _ _ => pow_pos hq _) univ_nonempty).ne']

/-- **Mallows laws with the Kendall distance** have the properties (E) and (C), for `0 < q ≤ 1`. -/
theorem swapCoherent_mallowsLaw {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    SwapCoherent (mallowsLaw (m := m) q) fun i j => Equiv.mulRight (swap i j) := by
  have hN : ∀ σ : Perm (Fin m), 0 < ∑ τ', q ^ kendall σ τ' := fun σ => sum_pos (fun _ _ => pow_pos hq0 _) univ_nonempty
  have hk : ∀ (σ τ : Perm (Fin m)) (i j : Fin m), kendall (σ * swap i j) τ = kendall σ (τ * swap i j) := fun σ τ i j => by
    rw [← kendall_mul σ (τ * swap i j) (swap i j), mul_assoc, swap_mul_self, mul_one]
  have hle : ∀ {σ τ : Perm (Fin m)} {i j : Fin m}, σ i < σ j → τ i < τ j →
      mallowsLaw q σ (τ * swap i j) ≤ mallowsLaw q σ τ := fun {σ τ i j} h1 h2 =>
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1 (kendall_le_swap h1 h2)) (hN σ).le
  constructor
  · intro i j _ σ τ
    simp only [mallowsLaw, hk, Equiv.coe_mulRight]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight (swap i j)) fun τ' => q ^ kendall σ τ'
  · intro i j σ σ' τ h1 h2
    simp only [Equiv.coe_mulRight]
    have hij : i ≠ j := fun e => by simp [e] at h1
    rcases lt_or_gt_of_ne (τ.injective.ne hij) with h | h
    · exact mul_nonneg (sub_nonneg.2 (hle h1 h)) (sub_nonneg.2 (hle h2 h))
    · have hτ : (τ * swap i j) i < (τ * swap i j) j := by simpa using h
      have e : τ * swap i j * swap i j = τ := by rw [mul_assoc, swap_mul_self, mul_one]
      have a1 := hle h1 hτ
      have a2 := hle h2 hτ
      rw [e] at a1 a2
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 a1) (sub_nonpos.2 a2)

end Mallows

/-! ### The ordered list of the best items by successive draws (Plackett-Luce) -/

section TopList

variable {m k : ℕ}

/-- A renaming of the items in a list of `k` items. -/
def relabelList (k : ℕ) (τ : Perm (Fin m)) : Perm (Fin k → Fin m) := (Equiv.refl (Fin k)).arrowCongr τ

/-- The list after the renaming. -/
theorem relabelList_apply (τ : Perm (Fin m)) (J : Fin k → Fin m) (l : Fin k) : relabelList k τ J l = τ (J l) := rfl

/-- The law of the ordered list of `k` items: successive draws without replacement (Gumbel top-`k`, `gumbelTopK`). The item at the
place `r` of the secret ranking has the score `s r`. -/
noncomputable def topListLaw (s : Fin m → ℝ) (k : ℕ) (σ : Perm (Fin m)) (J : Fin k → Fin m) : ℝ :=
  gumbelTopK (fun a => s (σ a)) J

private theorem remaining_relabel (τ : Perm (Fin m)) (J : Fin k → Fin m) (l : Fin k) :
    remaining ∅ (relabelList k τ J) l = (remaining ∅ J l).map τ.toEmbedding := by
  ext x
  simp only [remaining, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and, mem_map_equiv, relabelList_apply]
  exact forall₂_congr fun n _ => not_congr (Equiv.eq_symm_apply τ).symm

private theorem injective_relabel {τ : Perm (Fin m)} {J : Fin k → Fin m} :
    Function.Injective (relabelList k τ J) ↔ Function.Injective J :=
  τ.injective.of_comp_iff J

private theorem sum_le_sum_map_swap {v : Fin m → ℝ} {i j : Fin m} (hv : v j ≤ v i) {z : Finset (Fin m)} (h : i ∈ z → j ∈ z) :
    ∑ a ∈ z, v a ≤ ∑ a ∈ z.map (swap i j).toEmbedding, v a := by
  by_cases hj : j ∈ z
  · by_cases hi : i ∈ z
    · rw [map_swap_of_iff (by simp [hi, hj])]
    · have h2 : z.map (swap i j).toEmbedding = insert i (z.erase j) := by
        conv_lhs => rw [← insert_erase hj, map_insert, swap_comm, map_swap_erase hi]
        simp
      rw [h2, sum_insert (by simp [hi]), ← add_sum_erase z v hj]
      linarith
  · rw [map_swap_of_iff ⟨h, fun h' => absurd h' hj⟩]

private theorem prod_map_swap_le {v : Fin m → ℝ} (hv0 : ∀ a, 0 < v a) {i j : Fin m} (hv : v j ≤ v i) {z : Finset (Fin m)}
    (h : j ∈ z → i ∈ z) : ∏ a ∈ z.map (swap i j).toEmbedding, v a ≤ ∏ a ∈ z, v a := by
  by_cases hi : i ∈ z
  · by_cases hj : j ∈ z
    · rw [map_swap_of_iff (by simp [hi, hj])]
    · have h1 := subsetWeight_sub_map v 1 hi hj
      have h2 : 0 ≤ (v i - v j) * ∏ a ∈ z.erase i, v a := mul_nonneg (sub_nonneg.2 hv) (prod_nonneg fun a _ => (hv0 a).le)
      simp only [subsetWeight, Perm.one_apply] at h1
      linarith
  · rw [map_swap_of_iff ⟨fun h' => absurd h' hi, h⟩]

/-- `i` is not after `j` in the list `J`. -/
private def NotAfter (J : Fin k → Fin m) (i j : Fin m) : Prop :=
  (∀ l, i ∈ remaining ∅ J l → j ∈ remaining ∅ J l) ∧ (j ∈ univ.image J → i ∈ univ.image J)

private theorem notAfter_or {J : Fin k → Fin m} (hJ : Function.Injective J) (i j : Fin m) : NotAfter J i j ∨ NotAfter J j i := by
  have hrem : ∀ (x : Fin m) (l : Fin k), x ∈ remaining ∅ J l ↔ ∀ n, n < l → J n ≠ x := fun x l => by simp [remaining]
  have him : ∀ x : Fin m, x ∉ univ.image J → ∀ l, x ∈ remaining ∅ J l := fun x hx l =>
    (hrem x l).2 fun n _ e => hx (mem_image.2 ⟨n, mem_univ _, e⟩)
  by_cases hi : i ∈ univ.image J
  · by_cases hj : j ∈ univ.image J
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hi
      obtain ⟨b, -, rfl⟩ := mem_image.1 hj
      have key : ∀ a b : Fin k, a ≤ b → ∀ l, J a ∈ remaining ∅ J l → J b ∈ remaining ∅ J l := fun a b hab l h =>
        (hrem _ _).2 fun n hn e => (hrem _ _).1 h a (lt_of_le_of_lt (hab.trans_eq (hJ e).symm) hn) rfl
      rcases le_total a b with h | h
      · exact Or.inl ⟨key a b h, fun _ => hi⟩
      · exact Or.inr ⟨key b a h, fun _ => hj⟩
    · exact Or.inl ⟨fun l _ => him j hj l, fun h => absurd h hj⟩
  · exact Or.inr ⟨fun l _ => him i hi l, fun h => absurd h hi⟩

private theorem topListLaw_swap_le {s : Fin m → ℝ} (hs : Antitone s) {σ : Perm (Fin m)} {i j : Fin m} (hij : σ i < σ j)
    {J : Fin k → Fin m} (hJ : Function.Injective J) (h : NotAfter J i j) :
    topListLaw s k σ (relabelList k (swap i j) J) ≤ topListLaw s k σ J := by
  have hv : Real.exp (s (σ j)) ≤ Real.exp (s (σ i)) := Real.exp_le_exp.2 (hs hij.le)
  have hpos : ∀ l, 0 < ∑ a ∈ remaining ∅ J l, Real.exp (s (σ a)) := fun l =>
    sum_pos (fun _ _ => Real.exp_pos _) ⟨J l, by
      simp only [remaining, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and]
      exact fun n hn e => hn.ne (hJ e)⟩
  have himg : ∀ K : Fin k → Fin m, Function.Injective K → ∏ l, Real.exp (s (σ (K l))) = ∏ a ∈ univ.image K, Real.exp (s (σ a)) :=
    fun K hK => (prod_image (f := fun a => Real.exp (s (σ a))) fun _ _ _ _ e => hK e).symm
  have hJ' := injective_relabel (τ := swap i j) |>.2 hJ
  rw [topListLaw, topListLaw, gumbelTopK_eq_prod _ hJ, gumbelTopK_eq_prod _ hJ', prod_div_distrib, prod_div_distrib]
  refine div_le_div₀ (prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_ (prod_pos fun l _ => hpos l) ?_
  · rw [himg _ hJ', himg _ hJ]
    have e : univ.image (relabelList k (swap i j) J) = (univ.image J).map (swap i j).toEmbedding := by
      rw [map_eq_image, image_image]; rfl
    rw [e]
    exact prod_map_swap_le (v := fun a => Real.exp (s (σ a))) (fun _ => Real.exp_pos _) hv h.2
  · refine prod_le_prod₀ (fun l _ => (hpos l).le) fun l _ => ?_
    rw [remaining_relabel]
    exact sum_le_sum_map_swap (v := fun a => Real.exp (s (σ a))) hv (h.1 l)

/-- **The ordered list of `k` items by successive draws** has the properties (E) and (C), if the score is antitone in the place. -/
theorem swapCoherent_topListLaw {s : Fin m → ℝ} (hs : Antitone s) (k : ℕ) :
    SwapCoherent (topListLaw s k) fun i j => relabelList k (swap i j) := by
  constructor
  · intro i j _ σ J
    by_cases hJ : Function.Injective J
    · have hJ' := injective_relabel (τ := swap i j) |>.2 hJ
      rw [topListLaw, topListLaw, gumbelTopK_eq_prod _ hJ, gumbelTopK_eq_prod _ hJ']
      refine prod_congr rfl fun l _ => ?_
      rw [remaining_relabel, sum_map]
      rfl
    · rw [topListLaw, topListLaw, gumbelTopK_eq_zero _ hJ, gumbelTopK_eq_zero _ (mt injective_relabel.1 hJ)]
  · intro i j σ σ' J h1 h2
    by_cases hJ : Function.Injective J
    · rcases notAfter_or hJ i j with h | h
      · exact mul_nonneg (sub_nonneg.2 (topListLaw_swap_le hs h1 hJ h)) (sub_nonneg.2 (topListLaw_swap_le hs h2 hJ h))
      · -- the exchanged list has `i` not after `j`
        have hJ' := injective_relabel (τ := swap i j) |>.2 hJ
        have hinv : relabelList k (swap i j) (relabelList k (swap i j) J) = J := by
          funext l; simp [relabelList_apply]
        have h' : NotAfter (relabelList k (swap i j) J) i j := by
          have e : univ.image (relabelList k (swap i j) J) = (univ.image J).map (swap i j).toEmbedding := by
            rw [map_eq_image, image_image]; rfl
          refine ⟨fun l => ?_, ?_⟩
          · simpa only [remaining_relabel, mem_map_swap, swap_apply_left, swap_apply_right] using h.1 l
          · simpa only [e, mem_map_swap, swap_apply_left, swap_apply_right] using h.2
        have a1 := topListLaw_swap_le hs h1 hJ' h'
        have a2 := topListLaw_swap_le hs h2 hJ' h'
        rw [hinv] at a1 a2
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 a1) (sub_nonpos.2 a2)
    · have h0 : ∀ ρ : Perm (Fin m), topListLaw s k ρ J - topListLaw s k ρ (relabelList k (swap i j) J) = 0 := fun ρ => by
        rw [topListLaw, topListLaw, gumbelTopK_eq_zero _ hJ, gumbelTopK_eq_zero _ (mt injective_relabel.1 hJ), sub_zero]
      rw [h0, zero_mul]

/-- The probabilities of the ordered list are nonnegative. -/
theorem topListLaw_nonneg (s : Fin m → ℝ) (k : ℕ) (σ : Perm (Fin m)) (J : Fin k → Fin m) : 0 ≤ topListLaw s k σ J :=
  gumbelTopK_nonneg _ _

/-- The probabilities of the ordered list have the sum `1` for `k ≤ m`. -/
theorem sum_topListLaw (s : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) (σ : Perm (Fin m)) : ∑ J, topListLaw s k σ J = 1 :=
  sum_gumbelTopK _ (by simpa using hk)

end TopList

/-! ### A law with the exchange property for which another ranking is worse than the reversal -/

section Negative

/-- The output `τ` keeps the order of the items that are not the best item of `σ`. -/
def KeepsRest (σ τ : Perm (Fin 3)) : Prop := ∀ a b, σ a ≠ 0 → σ b ≠ 0 → (σ a < σ b ↔ τ a < τ b)

instance (σ τ : Perm (Fin 3)) : Decidable (KeepsRest σ τ) := by unfold KeepsRest; infer_instance

/-- Three items. The best item goes to a uniform place, and the order of the two other items stays. The output `τ` is again a
ranking (`τ a` is the place of the item `a`). -/
noncomputable def bestMovesLaw (σ τ : Perm (Fin 3)) : ℝ := if KeepsRest σ τ then 1 / 3 else 0

/-- The probabilities are nonnegative. -/
theorem bestMovesLaw_nonneg (σ τ : Perm (Fin 3)) : 0 ≤ bestMovesLaw σ τ := by
  unfold bestMovesLaw; split_ifs <;> norm_num

/-- The probabilities have the sum `1`. -/
theorem sum_bestMovesLaw (σ : Perm (Fin 3)) : ∑ τ, bestMovesLaw σ τ = 1 := by
  have h : #{τ | KeepsRest σ τ} = 3 := by revert σ; decide +kernel
  simp only [bestMovesLaw]
  rw [← sum_filter, sum_const, h]
  norm_num

/-- This law has the property (E). -/
theorem swapEquivariant_bestMovesLaw : SwapEquivariant bestMovesLaw fun i j => Equiv.mulRight (swap i j) := by
  intro i j _ σ τ
  unfold bestMovesLaw
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h a b ha hb
    simpa using h (swap i j a) (swap i j b) (by simpa using ha) (by simpa using hb)
  · intro h a b ha hb
    simpa using h (swap i j a) (swap i j b) (by simpa using ha) (by simpa using hb)

private theorem bestMovesLaw_hockey (σ σ' : Perm (Fin 3)) :
    finHockeyStick 1 (bestMovesLaw σ) (bestMovesLaw σ') = #{τ | KeepsRest σ τ ∧ ¬ KeepsRest σ' τ} / 3 := by
  rw [finHockeyStick, card_filter, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun τ _ => ?_
  unfold bestMovesLaw
  by_cases h1 : KeepsRest σ τ <;> by_cases h2 : KeepsRest σ' τ <;> simp [h1, h2]

/-- The divergence to the reversed ranking is `1/3` (`c = 1`). -/
theorem bestMovesLaw_reversal : finHockeyStick 1 (bestMovesLaw 1) (bestMovesLaw (revRank 1)) = 1 / 3 := by
  have h : #{τ | KeepsRest 1 τ ∧ ¬ KeepsRest (revRank 1) τ} = 1 := by decide +kernel
  rw [bestMovesLaw_hockey, h, Nat.cast_one]

/-- The divergence to the ranking with the last two items exchanged is `1` (`c = 1`). -/
theorem bestMovesLaw_swap : finHockeyStick 1 (bestMovesLaw 1) (bestMovesLaw (swap 1 2)) = 1 := by
  have h : #{τ | KeepsRest 1 τ ∧ ¬ KeepsRest (swap 1 2) τ} = 3 := by decide +kernel
  rw [bestMovesLaw_hockey, h]
  norm_num

/-- No choice of the bijections gives this law the property (C). -/
theorem not_swapCoherent_bestMovesLaw (t : Fin 3 → Fin 3 → Perm (Perm (Fin 3))) : ¬ SwapCoherent bestMovesLaw t := by
  intro h
  have := (isGreatest_hockey h zero_le_one 1).2 ⟨swap 1 2, rfl⟩
  simp only [bestMovesLaw_reversal, bestMovesLaw_swap] at this
  norm_num at this

end Negative

end ReversedRanking

end DPLean
