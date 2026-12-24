import DPLean.Core.Discrete

/-!
# Release of rankings by one annotator under pure DP: the exact minimum worst-case expected number of wrong pair labels

**The setting.** One annotator ranks `K i` alternatives at each prompt `i`. The set of prompts is any finite type `ι`. The input
is the whole ranking profile (`RankProfile`). A mechanism releases one binary label for each pair of alternatives at the same
prompt (`PairLabels`). The labels can be inconsistent: `a` before `b`, `b` before `c` and `c` before `a` is a permitted output.
The mechanism is `ε`-DP (pure DP) for the replacement of the whole profile (`RankDP`), so all pairs of profiles are adjacent.
The loss `wrongLabels` is the number of wrong pair labels. `rankWorstLoss` is the largest expected loss over the inputs.

**The numbers.** `J = ∑ i, C(K i, 2)` is the number of pairs (`rankPairs`). `A_j` is the number of ranking profiles at the
Kendall distance `j` from a fixed profile (`rankCount`; `card_rankDist` shows that the centre is not important). Let `E = e^ε` and

  `L(E) = min_{0 ≤ t ≤ J} (∑_j j A_j (1 + (E - 1) 1{j ≤ t})) / (∑_j A_j (1 + (E - 1) 1{j ≤ t}))`   (`rankOptLoss`).

**The results.** Let `ε ≥ 0`.

* `rankWorstLoss_isLeast`: `L(e^ε)` is the least worst-case expected loss over all `ε`-DP mechanisms. This is for each finite
  number of prompts, each `K i`, and all outputs, also the inconsistent ones. The minimum is attained.
* `rankOptLoss_le_worst`: the lower bound for each mechanism. `rankOptLoss_le_mean`: the same bound for the mean loss with a
  uniform ranking profile.
* `rankBallMech`: the ball mechanism with a radius `t`. It releases the labels of a ranking profile (`rankBallMech_range`), with
  the weight `E` in the Kendall ball of radius `t` around the input and the weight `1` outside. For each radius it is `ε`-DP
  (`rankBallMech_dp`), and its expected loss is the same for each input (`rankLoss_rankBallMech`). The expected loss can depend on
  the radius. A radius that minimizes `rankBallLoss` attains the optimum (`exists_rankBallMech_optimal`).
* `sum_rankCount_pow`: `∑_j A_j q^j = ∏_i ∏_{l = 1}^{K i} (1 + q + ⋯ + q^(l - 1))`.
* `rankWorstLoss_three_isLeast`: for one prompt, three alternatives and `e^ε = 3` the least value is `13/12`, from three pairs.

**The meaning for the alignment of a language model.** Preference data for the alignment of a language model often come from
annotators who rank several answers to a prompt, and the training uses the labels of the pairs. The theorem gives the smallest
number of wrong pair labels, in expectation and for the worst input, if all rankings of one annotator are protected together.

**The proof.** Fix one output `y`. Its probabilities for the different inputs are a column of weights. If one weight is zero, all
weights are zero, and the column has no effect. If not, divide by the smallest weight. Then all weights are in `[1, E]`. The
weighted mean of the loss is smallest for the weight `E` at the inputs with a loss below an optimal threshold and the weight `1`
at the inputs with a loss above it. At a tie each weight in `[1, E]` is possible. The question is then which `y` is best. The
labels at one prompt are a tournament. For a uniform ranking the number of wrong labels is below the number of inversions in the
convex order (`rankOptLoss_mul_sum_le` uses this for a hinge function). The proof is an induction on the number `K` of
alternatives. Condition on the alternative `v` that the uniform ranking puts at the first position. Its contribution is the number
of alternatives that the released labels put before `v`. The vector of these contributions is majorized by `(0, 1, …, K - 1)`: a
convex sum over the contributions is at most the convex sum over `0, 1, …, K - 1`. Then the prompts are changed one after the
other. For attainment, a renaming of the alternatives shows that the normalizer and the loss do not depend on the input.

**Limits.** There is one annotator, and the unit of privacy is the whole profile. The guarantee is pure DP. The loss counts
each pair with the same weight. The best radius `t` depends on `ε` and on the numbers `K i`. The theorem is about the released
labels; it says nothing about the quality of a model that is trained on them.

**Earlier work.** The mathematics is in `reviews/codex_scan8_audit_check.md`, Section 12. The verdict of the audit report
`reviews/codex_scan9_lean_audit_c2.md` is **partly known**. The sources below are the ones that the audit report names.

* Known: staircase mechanisms are optimal for a broad class of utility problems in local DP (Kairouz, Oh and Viswanath,
  arXiv 1407.1338). The ball mechanism is a staircase mechanism with two likelihood levels.
* Known: maximal channels and the use of symmetry for pure local DP (Nam, Park and Lee, arXiv 2605.02319v2, Theorems 5 and 11).
  Their Corollary 12 gives an optimum from a single orbit under its hypotheses on transitivity and on the risk.
* Known: a halfspace condition for the active high sets in an optimal private testing problem (Ravi, arXiv 2612.28090v1,
  Theorem 1).
* Related work on rankings: Xu, Sun and Cheng (arXiv 2301.00841) connect ranking privacy with the Mallows model and give a
  mechanism for synthetic rankings. Chen and coauthors (arXiv 2610.37682v3) release listwise preferences with a rank-aware
  exponential mechanism. Their main definition of neighbours moves one item; here the whole profile is replaced.
* Follows easily: the ball construction, from threshold weights and symmetry, if the outputs are rankings.
* Not found: the same optimum over arbitrary pair labels, also inconsistent ones, and the convex order for tournaments that it
  needs in a theorem on ranking release. We did not find them in the sources that we examined.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

/-! ### Scores of a tournament -/

/-- `c a b` is the cost of the order "`a` before `b`": one of the two orders costs `1` and the other `0`. -/
private structure IsTour {n : ℕ} (c : Fin n → Fin n → ℕ) : Prop where
  diag : ∀ a, c a a = 0
  off : ∀ a b, a ≠ b → c a b + c b a = 1

/-- Convexity of a function on `ℕ`: the increments do not decrease. -/
private def DConv (g : ℕ → ℝ) : Prop := Monotone fun z => g (z + 1) - g z

private lemma IsTour.sub {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℕ} (hc : IsTour c) (v : Fin (n + 1)) :
    IsTour fun a b => c (v.succAbove a) (v.succAbove b) :=
  ⟨fun _ => hc.diag _, fun _ _ h => hc.off _ _ fun h' => h (Fin.succAbove_right_injective h')⟩

private lemma DConv.shift {g : ℕ → ℝ} (hg : DConv g) (m : ℕ) : DConv fun z => g (m + z) := by
  intro a b h
  exact hg (Nat.add_le_add_left h m)

/-- The scores of a tournament have a smaller convex sum than the scores `0, 1, …, n - 1` of a ranking. -/
private lemma sum_score_le {n : ℕ} {c : Fin n → Fin n → ℕ} (hc : IsTour c) {g : ℕ → ℝ} (hg : DConv g) :
    ∑ v, g (∑ b, c v b) ≤ ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- remove an element `w` with the largest score `D`
    obtain ⟨w, -, hw⟩ := exists_max_image univ (fun v => ∑ b, c v b) univ_nonempty
    set D := ∑ b, c w b with hD
    have hD' : D = ∑ b, c w (w.succAbove b) := by
      rw [hD, Fin.sum_univ_succAbove _ w, hc.diag, zero_add]
    have hcard : D + ∑ b, c (w.succAbove b) w = n := by
      rw [hD', ← sum_add_distrib, sum_congr rfl fun b _ => hc.off _ _ (Fin.succAbove_ne w b).symm]
      simp
    have hstep : ∀ a, g (∑ b, c (w.succAbove a) b) ≤
        g (∑ b, c (w.succAbove a) (w.succAbove b)) + c (w.succAbove a) w * (g (D + 1) - g D) := by
      intro a
      have h1 := hw (w.succAbove a) (mem_univ _)
      rw [Fin.sum_univ_succAbove _ w] at h1 ⊢
      have h2 := hc.off _ _ (Fin.succAbove_ne w a)
      rcases (by omega : c (w.succAbove a) w = 0 ∨ c (w.succAbove a) w = 1) with h | h
      · simp [h]
      · rw [h] at h1 ⊢
        have := hg (show ∑ b, c (w.succAbove a) (w.succAbove b) ≤ D by omega)
        simp only at this
        rw [add_comm 1]
        push_cast
        linarith
    have hup : ∀ m : ℕ, g D + m * (g (D + 1) - g D) ≤ g (D + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have := hg (show D ≤ D + m by omega)
        simp only at this
        push_cast
        rw [← add_assoc]
        linarith
    have h3 := hup (∑ b, c (w.succAbove b) w)
    rw [hcard] at h3
    push_cast at h3
    rw [Fin.sum_univ_succAbove _ w, sum_range_succ, ← hD]
    have h4 := sum_le_sum fun a (_ : a ∈ univ) => hstep a
    rw [sum_add_distrib, ← sum_mul] at h4
    have h5 := ih (hc.sub w)
    linarith

/-! ### One prompt -/

/-- The cost of the ranking `σ` (`σ a` is the position of the alternative `a`). -/
private def tourCost {n : ℕ} (c : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ a, ∑ b, if σ a < σ b then c a b else 0

/-- The cost for which `tourCost` is the number of inversions. -/
private def invTour (n : ℕ) (a b : Fin n) : ℕ := if b < a then 1 else 0

private lemma isTour_invTour (n : ℕ) : IsTour (invTour n) := by
  refine ⟨fun a => by simp [invTour], fun _ _ h => ?_⟩
  unfold invTour
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.le]

private lemma sum_invTour {n : ℕ} (v : Fin n) : ∑ b, invTour n v b = v := by
  have h : (univ.filter fun b => b < v) = Iio v := by ext; simp
  simp [invTour, h]

private lemma invTour_sub {n : ℕ} (v : Fin (n + 1)) :
    (fun a b => invTour (n + 1) (v.succAbove a) (v.succAbove b)) = invTour n := by
  funext a b
  simp [invTour, Fin.succAbove_lt_succAbove_iff]

/-- The ranking with `v` at the first position and the other alternatives in the order `τ`. -/
private def insertFirst {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' p.1).trans ((Equiv.optionCongr p.2).trans (finSuccEquiv' 0).symm)

private lemma insertFirst_self {n : ℕ} (v : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertFirst (v, τ) v = 0 := by
  simp [insertFirst]

private lemma insertFirst_succAbove {n : ℕ} (v : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    insertFirst (v, τ) (v.succAbove a) = (τ a).succ := by
  simp [insertFirst]

private lemma insertFirst_bijective (n : ℕ) : Function.Bijective (insertFirst (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨v, τ⟩ ⟨v', τ'⟩ h
    have h1 : v = v' := by
      apply (insertFirst (v, τ)).injective
      rw [insertFirst_self, h, insertFirst_self]
    subst h1
    refine Prod.ext rfl (Equiv.ext fun a => ?_)
    have := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (v.succAbove a)) h
    simpa [insertFirst_succAbove] using this
  · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma tourCost_insertFirst {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → ℕ} (hc : IsTour c)
    (v : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    tourCost c (insertFirst (v, τ)) =
      ∑ b, c v b + tourCost (fun a b => c (v.succAbove a) (v.succAbove b)) τ := by
  unfold tourCost
  rw [Fin.sum_univ_succAbove _ v, Fin.sum_univ_succAbove _ v, Fin.sum_univ_succAbove _ v]
  congr 1
  · simp [insertFirst_self, insertFirst_succAbove, hc.diag]
  · refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succAbove _ v]
    simp [insertFirst_self, insertFirst_succAbove]

/-- Insertion of one alternative: the law of the number of inversions. -/
private lemma sum_inv_succ {R : Type*} [AddCommMonoid R] (n : ℕ) (g : ℕ → R) :
    ∑ σ, g (tourCost (invTour (n + 1)) σ) = ∑ j ∈ range (n + 1), ∑ τ, g (j + tourCost (invTour n) τ) := by
  rw [← (insertFirst_bijective n).sum_comp, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun j => ∑ τ, g (j + tourCost (invTour n) τ))]
  refine sum_congr rfl fun v _ => sum_congr rfl fun τ _ => ?_
  rw [tourCost_insertFirst (isTour_invTour _), sum_invTour, invTour_sub]

/-- **The convex order for one prompt.** For a uniform ranking, the number of wrong labels against each assignment of
labels is below the number of inversions in the convex order. -/
private lemma sum_tourCost_le {n : ℕ} {c : Fin n → Fin n → ℕ} (hc : IsTour c) {g : ℕ → ℝ} (hg : DConv g) :
    ∑ σ, g (tourCost c σ) ≤ ∑ σ, g (tourCost (invTour n) σ) := by
  induction n generalizing g with
  | zero => simp [tourCost]
  | succ n ih =>
    rw [sum_inv_succ, ← (insertFirst_bijective n).sum_comp, Fintype.sum_prod_type]
    simp only [tourCost_insertFirst hc]
    refine le_trans (sum_le_sum fun v _ => ih (hc.sub v) (hg.shift (∑ b, c v b))) ?_
    refine sum_score_le hc (g := fun j => ∑ τ, g (j + tourCost (invTour n) τ)) fun a b h => ?_
    simp only [← sum_sub_distrib]
    refine sum_le_sum fun τ _ => ?_
    have := hg (Nat.add_le_add_right h (tourCost (invTour n) τ))
    simp only at this
    convert this using 3 <;> ring

private lemma tourCost_inv_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : tourCost (invTour n) σ ≤ n.choose 2 := by
  induction n with
  | zero => simp [tourCost]
  | succ n ih =>
    obtain ⟨⟨v, τ⟩, rfl⟩ := (insertFirst_bijective n).2 σ
    rw [tourCost_insertFirst (isTour_invTour _), sum_invTour, invTour_sub, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right]
    exact Nat.add_le_add (Nat.lt_succ_iff.1 v.2) (ih τ)

/-! ### Definitions -/

section Defs

variable {ι : Type*} {K : ι → ℕ}

/-- A ranking profile: at each prompt `i` a ranking of `K i` alternatives. `X i a` is the position of the alternative `a`. -/
abbrev RankProfile (K : ι → ℕ) : Type _ := ∀ i, Equiv.Perm (Fin (K i))

/-- A pair of different alternatives at one prompt, written with the smaller index at the left. -/
abbrev RankPair (K : ι → ℕ) : Type _ := Σ i, {p : Fin (K i) × Fin (K i) // p.1 < p.2}

/-- A released output: one binary label for each pair. The labels can be inconsistent (a cycle is permitted). -/
abbrev PairLabels (K : ι → ℕ) : Type _ := RankPair K → Bool

/-- The labels of a ranking profile: `true` if the alternative at the left of the pair is before the other one. -/
def rankLabels (X : RankProfile K) : PairLabels K := fun q => decide (X q.1 q.2.1.1 < X q.1 q.2.1.2)

variable [Fintype ι]

/-- The loss: the number of wrong pair labels in the output `y` if the ranking profile is `X`. -/
def wrongLabels (y : PairLabels K) (X : RankProfile K) : ℕ := #(univ.filter fun q => y q ≠ rankLabels X q)

/-- The Kendall distance of two ranking profiles: the number of pairs that they order differently. -/
def rankDist (X Y : RankProfile K) : ℕ := wrongLabels (rankLabels Y) X

/-- `J`, the number of pairs. -/
def rankPairs (K : ι → ℕ) : ℕ := ∑ i, (K i).choose 2

/-- `A_j`, the number of ranking profiles at the Kendall distance `j` from the identity profile. The centre is not important
(`card_rankDist`). -/
def rankCount [DecidableEq ι] (K : ι → ℕ) (j : ℕ) : ℕ := #(univ.filter fun Y : RankProfile K => rankDist 1 Y = j)

/-- The mean loss for the weight `E` at the distances `j ≤ t` and the weight `1` at the larger distances. -/
noncomputable def rankBallLoss [DecidableEq ι] (E : ℝ) (K : ι → ℕ) (t : ℕ) : ℝ :=
  (∑ j ∈ range (rankPairs K + 1), j * rankCount K j * (1 + (E - 1) * if j ≤ t then 1 else 0)) /
    ∑ j ∈ range (rankPairs K + 1), rankCount K j * (1 + (E - 1) * if j ≤ t then 1 else 0)

/-- `L(E)`, the least value of `rankBallLoss` over the radii `t = 0, …, J`. -/
noncomputable def rankOptLoss [DecidableEq ι] (E : ℝ) (K : ι → ℕ) : ℝ :=
  (range (rankPairs K + 1)).inf' nonempty_range_add_one (rankBallLoss E K)

/-- The expected number of wrong pair labels if the ranking profile is `X`. -/
noncomputable def rankLoss (M : RankProfile K → Measure (PairLabels K)) (X : RankProfile K) : ℝ :=
  ∫ y, (wrongLabels y X : ℝ) ∂(M X)

/-- The worst-case expected number of wrong pair labels. -/
noncomputable def rankWorstLoss (M : RankProfile K → Measure (PairLabels K)) : ℝ := ⨆ X, rankLoss M X

/-- Pure `ε`-DP for the replacement of the whole ranking profile: all pairs of profiles are adjacent. -/
abbrev RankDP (ε : ℝ) (M : RankProfile K → Measure (PairLabels K)) : Prop :=
  DP (fun _ _ => True) (Curve.pureDP ε) M

/-- The ball mechanism. It releases the labels of a ranking profile `Y`. The weight of `Y` is `E` if the Kendall distance from the
input is at most `t`, and `1` if not. -/
noncomputable def rankBallMech [DecidableEq ι] (E : ℝ) (t : ℕ) (X : RankProfile K) : Measure (PairLabels K) :=
  ∑ Y, ENNReal.ofReal ((1 + (E - 1) * if rankDist X Y ≤ t then 1 else 0) /
    ∑ j ∈ range (rankPairs K + 1), rankCount K j * (1 + (E - 1) * if j ≤ t then 1 else 0)) •
      Measure.dirac (rankLabels Y)

end Defs

/-! ### The loss as a sum over the prompts -/

/-- A double sum over a finite linear order, with one term for each pair. -/
private lemma sum_sum_eq_pairs {n : ℕ} (f : Fin n → Fin n → ℕ) (h0 : ∀ a, f a a = 0) :
    ∑ a, ∑ b, f a b = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  have h1 : ∀ a b, f a b = (if a < b then f a b else 0) + if b < a then f a b else 0 := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.le]
    · simp [h, h0]
    · simp [h, h.le]
  have h2 : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.2 p.1.1) =
      ∑ a, ∑ b, if a < b then f a b + f b a else 0 := by
    rw [← sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
      fun p : Fin n × Fin n => f p.1 p.2 + f p.2 p.1, sum_filter, Fintype.sum_prod_type]
  rw [h2, sum_congr rfl fun a _ => sum_congr rfl fun b _ => h1 a b]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun a b => if b < a then f a b else 0), ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

section Prompts

variable {ι : Type*} {K : ι → ℕ}

/-- The cost of the order "`a` before `b`" at the prompt `i`, for the released labels `y`. -/
private def labelCost (y : PairLabels K) (i : ι) (a b : Fin (K i)) : ℕ :=
  if h : a < b then (if y ⟨i, (a, b), h⟩ then 0 else 1) else
    if h : b < a then (if y ⟨i, (b, a), h⟩ then 1 else 0) else 0

private lemma isTour_labelCost (y : PairLabels K) (i : ι) : IsTour (labelCost y i) := by
  refine ⟨fun a => by simp [labelCost], fun a b h => ?_⟩
  unfold labelCost
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, h.not_gt, dite_true, dite_false]
    split_ifs <;> rfl
  · simp only [h, h.not_gt, dite_true, dite_false]
    split_ifs <;> rfl

private lemma labelCost_rankLabels (Y : RankProfile K) (i : ι) :
    labelCost (rankLabels Y) i = fun a b => if Y i b < Y i a then 1 else 0 := by
  funext a b
  unfold labelCost rankLabels
  rcases lt_trichotomy a b with h | h | h
  · have h' : Y i a ≠ Y i b := fun e => h.ne ((Y i).injective e)
    rcases lt_or_gt_of_ne h' with h'' | h'' <;> simp [h, h'', h''.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

variable [Fintype ι]

private lemma wrongLabels_eq (y : PairLabels K) (X : RankProfile K) :
    wrongLabels y X = ∑ i, tourCost (labelCost y i) (X i) := by
  unfold wrongLabels
  rw [card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  unfold tourCost
  rw [sum_sum_eq_pairs _ fun a => by simp]
  refine sum_congr rfl fun ⟨⟨a, b⟩, h⟩ _ => ?_
  replace h : a < b := h
  have h' : X i a ≠ X i b := fun e => h.ne ((X i).injective e)
  rcases lt_or_gt_of_ne h' with h'' | h'' <;>
    cases hy : y ⟨i, (a, b), h⟩ <;> simp [labelCost, rankLabels, h, h.not_gt, h'', h''.not_gt, hy]

theorem rankDist_comm (X Y : RankProfile K) : rankDist X Y = rankDist Y X := by
  simp only [rankDist, wrongLabels, ne_comm]

private lemma rankDist_one (X : RankProfile K) : rankDist 1 X = ∑ i, tourCost (invTour (K i)) (X i) := by
  rw [rankDist_comm, rankDist, wrongLabels_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [labelCost_rankLabels]
  rfl

/-- A renaming of the alternatives does not change the Kendall distance. -/
theorem rankDist_mul_right (X Y Z : RankProfile K) : rankDist (X * Z) (Y * Z) = rankDist X Y := by
  simp only [rankDist, wrongLabels_eq, labelCost_rankLabels, tourCost, Pi.mul_apply, Equiv.Perm.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Z i) fun a => ∑ b, if X i a < X i b then if Y i b < Y i a then 1 else 0 else 0]
  exact sum_congr rfl fun a _ => Equiv.sum_comp (Z i) fun b =>
    if X i (Z i a) < X i b then if Y i b < Y i (Z i a) then 1 else 0 else 0

/-- The largest distance is at most `J`. -/
theorem rankDist_le (X Y : RankProfile K) : rankDist X Y ≤ rankPairs K := by
  have h := rankDist_mul_right X Y X⁻¹
  rw [mul_inv_cancel] at h
  rw [← h, rankDist_one]
  exact sum_le_sum fun i _ => tourCost_inv_le _

variable [DecidableEq ι]

private lemma sum_rankDist {R : Type*} [AddCommMonoid R] (X : RankProfile K) (g : ℕ → R) :
    ∑ Y, g (rankDist X Y) = ∑ Y : RankProfile K, g (rankDist 1 Y) := by
  rw [← Equiv.sum_comp (Equiv.mulRight X⁻¹) fun Y : RankProfile K => g (rankDist 1 Y)]
  refine sum_congr rfl fun Y _ => ?_
  rw [Equiv.coe_mulRight, ← mul_inv_cancel X, rankDist_mul_right]

/-- The number of ranking profiles at the distance `j` does not depend on the centre. -/
theorem card_rankDist (X : RankProfile K) (j : ℕ) :
    #(univ.filter fun Y => rankDist X Y = j) = rankCount K j := by
  rw [rankCount, card_filter, card_filter]
  exact sum_rankDist X fun d => if d = j then 1 else 0

private lemma sum_rankCount {R : Type*} [CommSemiring R] (g : ℕ → R) :
    ∑ Y : RankProfile K, g (rankDist 1 Y) = ∑ j ∈ range (rankPairs K + 1), rankCount K j * g j := by
  rw [← sum_fiberwise_of_maps_to (g := fun Y : RankProfile K => rankDist 1 Y)
    (t := range (rankPairs K + 1)) fun Y _ => mem_range.2 (Nat.lt_succ_iff.2 (rankDist_le 1 Y))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun Y hY => by rw [(mem_filter.1 hY).2], sum_const, nsmul_eq_mul, rankCount]

private lemma sum_perm_pow {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    ∑ σ, q ^ tourCost (invTour n) σ = ∏ l ∈ range n, ∑ m ∈ range (l + 1), q ^ m := by
  induction n with
  | zero => simp [tourCost]
  | succ n ih =>
    rw [sum_inv_succ n fun d => q ^ d, prod_range_succ, ← ih, mul_comm, sum_mul]
    simp only [pow_add, mul_sum]

/-- **The generating function of the numbers `A_j`** (the product of the Mahonian generating functions of the prompts). The
number `q` is in a commutative semiring, so `q` can be the variable of a polynomial ring. -/
theorem sum_rankCount_pow {R : Type*} [CommSemiring R] (K : ι → ℕ) (q : R) :
    ∑ j ∈ range (rankPairs K + 1), rankCount K j * q ^ j =
      ∏ i, ∏ l ∈ range (K i), ∑ m ∈ range (l + 1), q ^ m := by
  rw [← sum_rankCount fun d => q ^ d]
  simp only [rankDist_one, ← prod_pow_eq_pow_sum, ← sum_perm_pow]
  exact (Fintype.prod_sum fun i σ => q ^ tourCost (invTour (K i)) σ).symm

/-! ### The convex order for all prompts -/

private lemma sum_update_prompt (i : ι) (f : RankProfile K → ℝ) :
    ∑ X, ∑ σ, f (Function.update X i σ) = Fintype.card (Equiv.Perm (Fin (K i))) * ∑ X, f X := by
  let e : (RankProfile K × Equiv.Perm (Fin (K i))) → (RankProfile K × Equiv.Perm (Fin (K i))) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive e := fun p => by simp [e]
  have h1 := Equiv.sum_comp he.toPerm fun p => f p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  refine Eq.trans h1 ?_
  simp [mul_sum]

private lemma sum_wrongLabels_le (y : PairLabels K) {g : ℕ → ℝ} (hg : DConv g) :
    ∑ X, g (wrongLabels y X) ≤ ∑ X : RankProfile K, g (rankDist 1 X) := by
  -- the prompts of the set `S` have the cost of a ranking, the other prompts have the cost of `y`
  have key : ∀ S : Finset ι, ∑ X, g (wrongLabels y X) ≤ ∑ X : RankProfile K,
      g (∑ i, if i ∈ S then tourCost (invTour (K i)) (X i) else tourCost (labelCost y i) (X i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [wrongLabels_eq]
    | insert x S hx ih =>
      refine ih.trans (le_of_mul_le_mul_left ?_
        (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (K x)))))
      rw [← sum_update_prompt x, ← sum_update_prompt x]
      refine sum_le_sum fun X _ => ?_
      set r := ∑ i ∈ univ.erase x,
        if i ∈ S then tourCost (invTour (K i)) (X i) else tourCost (labelCost y i) (X i) with hr
      convert sum_tourCost_le (isTour_labelCost y x) (hg.shift r) using 3 with σ _ σ _
      · rw [← sum_erase_add _ _ (mem_univ x), Function.update_self, ite_eq_right hx]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      · rw [← sum_erase_add _ _ (mem_univ x), Function.update_self, ite_eq_left (mem_insert_self x S)]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
        simp [ne_of_mem_erase hi]
  simpa [rankDist_one] using key univ

/-! ### One output -/

private lemma ballWeight_pos {E : ℝ} (hE : 1 ≤ E) (t j : ℕ) : 0 < 1 + (E - 1) * if j ≤ t then (1 : ℝ) else 0 := by
  split_ifs <;> linarith

private lemma ballDen_pos {E : ℝ} (hE : 1 ≤ E) (t : ℕ) :
    0 < ∑ j ∈ range (rankPairs K + 1), (rankCount K j : ℝ) * (1 + (E - 1) * if j ≤ t then 1 else 0) := by
  rw [← sum_rankCount fun j => 1 + (E - 1) * if j ≤ t then (1 : ℝ) else 0]
  exact sum_pos (fun Y _ => ballWeight_pos hE t _) univ_nonempty

private lemma rankOptLoss_nonneg {E : ℝ} (hE : 1 ≤ E) : 0 ≤ rankOptLoss E K := by
  refine le_inf' _ _ fun t _ => div_nonneg (sum_nonneg fun j _ => ?_) (ballDen_pos hE t).le
  exact mul_nonneg (by positivity) (ballWeight_pos hE t j).le

private lemma rankOptLoss_le_pairs {E : ℝ} (hE : 1 ≤ E) : rankOptLoss E K ≤ rankPairs K := by
  refine (inf'_le _ (mem_range.2 (Nat.succ_pos _))).trans ?_
  rw [rankBallLoss, div_le_iff₀ (ballDen_pos hE 0), mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (ballWeight_pos hE 0 j).le)
  exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)

/-- The function for the lower bound is convex. -/
private lemma dconv_hinge {E : ℝ} (hE : 1 ≤ E) (L : ℝ) :
    DConv fun z => (E - 1) * max (L - z) 0 - (z - L) := by
  refine monotone_nat_of_le_succ fun z => ?_
  have h : 2 * max (L - (z + 1 : ℕ)) 0 ≤ max (L - z) 0 + max (L - (z + 1 + 1 : ℕ)) 0 := by
    push_cast
    rcases max_cases (L - ((z : ℝ) + 1)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [le_max_left (L - (z : ℝ)) 0, le_max_left (L - ((z : ℝ) + 1 + 1)) 0]
    · linarith [le_max_right (L - (z : ℝ)) 0, le_max_right (L - ((z : ℝ) + 1 + 1)) 0]
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hE)
  push_cast at this ⊢
  linarith

/-- **The inequality for one output.** If the weights `w` of the inputs differ by a factor of at most `E`, then the weighted mean
of the number of wrong labels is at least `L(E)`. The labels `y` can be inconsistent. -/
theorem rankOptLoss_mul_sum_le {E : ℝ} (hE : 1 ≤ E) {w : RankProfile K → ℝ} (hw0 : ∀ X, 0 ≤ w X)
    (hw : ∀ X X', w X ≤ E * w X') (y : PairLabels K) :
    rankOptLoss E K * ∑ X, w X ≤ ∑ X, w X * wrongLabels y X := by
  set L := rankOptLoss E K with hL
  have hL0 : 0 ≤ L := rankOptLoss_nonneg hE
  obtain ⟨X₀, -, hX₀⟩ := exists_min_image univ w univ_nonempty
  have hpt : ∀ X, w X * (L - wrongLabels y X) ≤
      w X₀ * ((E - 1) * max (L - wrongLabels y X) 0 - (wrongLabels y X - L)) := by
    intro X
    rcases le_total (L - wrongLabels y X) 0 with h | h
    · rw [max_eq_right h]
      have := mul_le_mul_of_nonpos_right (hX₀ X (mem_univ X)) h
      linarith
    · rw [max_eq_left h]
      have := mul_le_mul_of_nonneg_right (hw X X₀) h
      linarith
  have h1 := sum_wrongLabels_le y (dconv_hinge hE L)
  rw [sum_rankCount fun z : ℕ => (E - 1) * max (L - z) 0 - ((z : ℝ) - L)] at h1
  -- the radius is the integer part of `L`
  have ht : ⌊L⌋₊ ≤ rankPairs K := Nat.floor_le_of_le (rankOptLoss_le_pairs hE)
  have h2 : L ≤ rankBallLoss E K ⌊L⌋₊ := inf'_le _ (mem_range.2 (Nat.lt_succ_iff.2 ht))
  rw [rankBallLoss, le_div_iff₀ (ballDen_pos hE _), mul_sum, ← sub_nonneg, ← sum_sub_distrib] at h2
  have h3 : ∑ j ∈ range (rankPairs K + 1),
      (rankCount K j : ℝ) * ((E - 1) * max (L - j) 0 - ((j : ℝ) - L)) ≤ 0 := by
    rw [← neg_nonneg, ← sum_neg_distrib]
    refine h2.trans_eq (sum_congr rfl fun j _ => ?_)
    by_cases hj : (j : ℝ) ≤ L
    · rw [ite_eq_left (Nat.le_floor hj), max_eq_left (by linarith)]
      ring
    · rw [ite_eq_right fun h => hj ((Nat.le_floor_iff hL0).1 h), max_eq_right (by linarith)]
      ring
  have h4 := sum_le_sum fun X (_ : X ∈ univ) => hpt X
  rw [← mul_sum] at h4
  have h5 := h4.trans (mul_nonpos_of_nonneg_of_nonpos (hw0 X₀) (h1.trans h3))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h5
  linarith

/-! ### The main theorems -/

private lemma rankLoss_eq_sum (M : RankProfile K → Measure (PairLabels K)) [∀ X, IsProbabilityMeasure (M X)]
    (X : RankProfile K) : rankLoss M X = ∑ y, (M X).real {y} * wrongLabels y X := by
  rw [rankLoss, integral_fintype .of_finite]
  simp

/-- The mean loss for a uniform ranking profile is at least `L(E)`. -/
theorem rankOptLoss_le_mean {ε : ℝ} (hε : 0 ≤ ε) (M : RankProfile K → Measure (PairLabels K))
    [∀ X, IsProbabilityMeasure (M X)] (hM : RankDP ε M) :
    rankOptLoss (Real.exp ε) K ≤ (∑ X, rankLoss M X) / Fintype.card (RankProfile K) := by
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have hdp : ∀ X X' y, (M X).real {y} ≤ Real.exp ε * (M X').real {y} := by
    intro X X' y
    have h := Indist.pureDP_singleton (hM (a := X') (b := X) trivial) y
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at this
  have h1 : ∀ X, ∑ y, (M X).real {y} = 1 := fun X => by
    rw [sum_measureReal_singleton]
    simp
  have h2 := sum_le_sum fun y (_ : y ∈ univ) => rankOptLoss_mul_sum_le (Real.one_le_exp hε)
    (w := fun X => (M X).real {y}) (fun X => measureReal_nonneg) (fun X X' => hdp X X' y) y
  rw [← mul_sum, sum_comm, sum_comm (f := fun y X => (M X).real {y} * (wrongLabels y X : ℝ))] at h2
  simpa [h1, rankLoss_eq_sum] using h2

/-- **The lower bound.** Each `ε`-DP mechanism has a worst-case expected loss of at least `L(e^ε)`. -/
theorem rankOptLoss_le_worst {ε : ℝ} (hε : 0 ≤ ε) (M : RankProfile K → Measure (PairLabels K))
    [∀ X, IsProbabilityMeasure (M X)] (hM : RankDP ε M) : rankOptLoss (Real.exp ε) K ≤ rankWorstLoss M := by
  refine (rankOptLoss_le_mean hε M hM).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (sum_le_sum fun X _ => le_ciSup (Set.finite_range (rankLoss M)).bddAbove X).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, rankWorstLoss]

private lemma ballProb_nonneg {E : ℝ} (hE : 1 ≤ E) (t d : ℕ) :
    0 ≤ (1 + (E - 1) * if d ≤ t then (1 : ℝ) else 0) /
      ∑ j ∈ range (rankPairs K + 1), (rankCount K j : ℝ) * (1 + (E - 1) * if j ≤ t then 1 else 0) :=
  div_nonneg (ballWeight_pos hE t d).le (ballDen_pos hE t).le

theorem rankBallMech_isProbabilityMeasure {E : ℝ} (hE : 1 ≤ E) (t : ℕ) (X : RankProfile K) :
    IsProbabilityMeasure (rankBallMech E t X) := by
  constructor
  simp only [rankBallMech, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun Y _ => ballProb_nonneg hE t _, ← sum_div,
    sum_rankDist X fun d => 1 + (E - 1) * if d ≤ t then (1 : ℝ) else 0,
    sum_rankCount fun d => 1 + (E - 1) * if d ≤ t then (1 : ℝ) else 0, div_self (ballDen_pos hE t).ne', ENNReal.ofReal_one]

/-- The ball mechanism is `ε`-DP for the replacement of the whole profile. -/
theorem rankBallMech_dp {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    RankDP ε (rankBallMech (Real.exp ε) t : RankProfile K → Measure (PairLabels K)) := by
  have hE := Real.one_le_exp hε
  intro X X' _
  refine indist_pureDP_of_singleton fun y => ?_
  simp only [rankBallMech, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_le_sum fun Y _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← mul_div_assoc]
  gcongr
  split_ifs <;> nlinarith

/-- The ball mechanism releases only consistent labels: the output is always the label vector of a ranking profile. -/
theorem rankBallMech_range (E : ℝ) (t : ℕ) (X : RankProfile K) :
    rankBallMech E t X (Set.range (rankLabels (K := K)))ᶜ = 0 := by
  simp [rankBallMech, Measure.finsetSum_apply, Measure.dirac_apply]

/-- The expected loss of the ball mechanism is the same for each input. -/
theorem rankLoss_rankBallMech {E : ℝ} (hE : 1 ≤ E) (t : ℕ) (X : RankProfile K) :
    rankLoss (rankBallMech E t) X = rankBallLoss E K t := by
  rw [rankLoss, rankBallMech, integral_finsetSum_measure fun Y _ => Integrable.smul_measure .of_finite ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (ballProb_nonneg hE t _)]
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, rankBallLoss]
  congr 1
  refine (sum_rankDist X fun d => (1 + (E - 1) * if d ≤ t then (1 : ℝ) else 0) * d).trans ?_
  rw [sum_rankCount fun d => (1 + (E - 1) * if d ≤ t then (1 : ℝ) else 0) * d]
  exact sum_congr rfl fun j _ => by ring

/-- **Attainment.** For one radius `t ≤ J` the ball mechanism has the expected loss `L(e^ε)` for each input. -/
theorem exists_rankBallMech_optimal (E : ℝ) (hE : 1 ≤ E) (K : ι → ℕ) :
    ∃ t ≤ rankPairs K, ∀ X : RankProfile K, rankLoss (rankBallMech E t) X = rankOptLoss E K := by
  obtain ⟨t, ht, h⟩ := exists_mem_eq_inf' (nonempty_range_add_one (n := rankPairs K)) (rankBallLoss E K)
  exact ⟨t, Nat.lt_succ_iff.1 (mem_range.1 ht), fun X => by rw [rankLoss_rankBallMech hE, rankOptLoss, h]⟩

/-- **The exact minimum.** `L(e^ε)` is the least worst-case expected number of wrong pair labels over all mechanisms with pure
`ε`-DP for the replacement of the whole ranking profile. The outputs are all label vectors, also the inconsistent ones. -/
theorem rankWorstLoss_isLeast {ε : ℝ} (hε : 0 ≤ ε) (K : ι → ℕ) :
    IsLeast {r : ℝ | ∃ M : RankProfile K → Measure (PairLabels K),
      (∀ X, IsProbabilityMeasure (M X)) ∧ RankDP ε M ∧ rankWorstLoss M = r} (rankOptLoss (Real.exp ε) K) := by
  have hE := Real.one_le_exp hε
  constructor
  · obtain ⟨t, -, ht⟩ := exists_rankBallMech_optimal (Real.exp ε) hE K
    refine ⟨rankBallMech (Real.exp ε) t, rankBallMech_isProbabilityMeasure hE t, rankBallMech_dp hε t, ?_⟩
    simp only [rankWorstLoss, ht, ciSup_const]
  · rintro r ⟨M, hM, hdp, rfl⟩
    exact rankOptLoss_le_worst hε M hdp

end Prompts

/-! ### One prompt with three alternatives -/

private lemma rankPairs_three : rankPairs (fun _ : Fin 1 => 3) = 3 := by simp [rankPairs, Nat.choose]

/-- One prompt with three alternatives: the numbers of rankings at the distances `0, 1, 2, 3` are `1, 2, 2, 1`. -/
theorem rankCount_three : rankCount (fun _ : Fin 1 => 3) 0 = 1 ∧ rankCount (fun _ : Fin 1 => 3) 1 = 2 ∧
    rankCount (fun _ : Fin 1 => 3) 2 = 2 ∧ rankCount (fun _ : Fin 1 => 3) 3 = 1 := by
  -- the generating function at `q = 10`; each number is at most `6`
  have h := sum_rankCount_pow (fun _ : Fin 1 => 3) (10 : ℕ)
  have hle : ∀ j, rankCount (fun _ : Fin 1 => 3) j ≤ 6 := fun j =>
    (card_le_univ _).trans_eq (by simp [Fintype.card_perm, Nat.factorial])
  rw [rankPairs_three] at h
  have hr : ∏ _i : Fin 1, ∏ l ∈ range 3, ∑ m ∈ range (l + 1), (10 : ℕ) ^ m = 1221 := by decide
  rw [hr, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at h
  simp only [Nat.cast_id] at h
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  have h3 := hle 3
  omega

/-- One prompt with three alternatives and `e^ε = 3`: the value is `13/12`. -/
theorem rankOptLoss_three : rankOptLoss 3 (fun _ : Fin 1 => 3) = 13 / 12 := by
  obtain ⟨h0, h1, h2, h3⟩ := rankCount_three
  have hv : ∀ t, rankBallLoss 3 (fun _ : Fin 1 => 3) t =
      (2 * (1 + 2 * if 1 ≤ t then 1 else 0) + 4 * (1 + 2 * if 2 ≤ t then 1 else 0) +
        3 * (1 + 2 * if 3 ≤ t then 1 else 0)) /
      (3 + 2 * (1 + 2 * if 1 ≤ t then 1 else 0) + 2 * (1 + 2 * if 2 ≤ t then 1 else 0) +
        (1 + 2 * if 3 ≤ t then 1 else 0)) := by
    intro t
    rw [rankBallLoss, rankPairs_three]
    simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3]
    norm_num
  refine le_antisymm ((inf'_le _ (mem_range.2 (by rw [rankPairs_three]; norm_num : 1 < _))).trans_eq ?_)
    (le_inf' _ _ fun t ht => ?_)
  · rw [hv]
    norm_num
  · rw [mem_range, rankPairs_three] at ht
    rw [hv]
    interval_cases t <;> norm_num

/-- **An explicit value.** One annotator ranks three alternatives at one prompt, and `ε = log 3`. The least worst-case expected
number of wrong pair labels is `13/12`, from three pairs. -/
theorem rankWorstLoss_three_isLeast :
    IsLeast {r : ℝ | ∃ M : RankProfile (fun _ : Fin 1 => 3) → Measure (PairLabels fun _ : Fin 1 => 3),
      (∀ X, IsProbabilityMeasure (M X)) ∧ RankDP (Real.log 3) M ∧ rankWorstLoss M = r} (13 / 12) := by
  have h := rankWorstLoss_isLeast (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) (fun _ : Fin 1 => 3)
  rwa [Real.exp_log (by norm_num), rankOptLoss_three] at h

end DPLean
