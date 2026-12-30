import DPLean.OneDirection.StrictCrossing
import DPLean.Selection.GaussianVote
import DPLean.Selection.GumbelTopKRelease

/-!
# Group ratios for a hidden batch and Gaussian selection of a set

| Choice | Definition |
| --- | --- |
| Adjacency | A patient holds the rows in `A` among `N` rows. Replace these rows. The tables agree elsewhere at every common history. |
| Sampling | A uniform subset of size `b`, without replacement. All candidates use this batch. Draw again each round or keep the same hidden batch. |
| Scores | Sum the entries of each column in the batch. Each entry is in `[0,1]`. Add independent normal noise of standard deviation `z`. |
| Observer | Only the unordered set of the `m` largest scores in each round. Use strict inequalities across the cut. |
| Construction | Give every shared row the indicator of the complement of a fixed set `S`. In the patient rows use the indicator of `S` against that of its complement. Repeat the same set. |

## Finite sampling

Let `U` be finite with `N` elements, `A` any subset of size `k`, and `0 ≤ b ≤ N`.
Write `J(B) = |B ∩ A|`. The function `groupMean A b R` sums
`choose(k,j) choose(N-k,b-j) R(j) / choose(N,b)` over `0 ≤ j ≤ b`.
`groupMean_eq` identifies this with the batch average.

For nonnegative nondecreasing real `R`, `sum_le_groupMean` bounds the sum of `P` by
`groupMean A b R` times the sum of `Q`. On batches of size `b`, `Admissible` requires
nonnegative `P,Q`, the bound `P(B) ≤ R(J(B)) Q(B)`, and that swapping a shared row
for an absent patient row cannot increase `Q`. The bound for each batch alone is not
sufficient, and `Q` of a general pair of tables need not satisfy the swap condition.
The selection theorems below use `GroupBound` instead. For every natural `T`,
`sum_le_groupMean_pow` uses these same conditions with `R^T`.
`groupMean_isGreatest` gives equality among admissible ratios with positive denominator.
For strictly increasing nonnegative `R`, `T ≥ 2`, and two batches of size `b` with different
counts, `groupMean_pow_lt` gives `E[R(J)]^T < E[R(J)^T]`.

`sum_le_groupMean_of_groupBound` also gives the bound for every mechanism with pure
group ratios in the following sense. For each output compare batches `B,C` of size `b`
where the patient indices of `C` lie in `B` and the shared indices of `B` lie in `C`.
`GroupBound` asks for `P(B) ≤ R(J(B)) Q(C)`. These batches share the `b-J(B)`
unchanged rows of `B`. The proof counts comparable pairs between two count levels.
Each batch on a given side has the same number of partners. Sum the resulting
inequalities in both orders. Strict convexity gives the gap.

## Selection and composition

For `K` candidates and `z > 0`, `setProb_supermodular` proves log supermodularity
for any fixed set `S` and any two real score vectors. The proof integrates a four
functions inequality one coordinate at a time. The selection event is closed under
coordinatewise minima and maxima. Apply the inequality twice and shift all scores
by a common amount. For `0 ≤ j ≤ b` and every shared vector `w` in `[0,b-j]^K`,
`setProb_ratio_le` bounds the ratio for adding `j` on `S` against adding it outside
by `R(j) = setH S ((2j-b)/z) / setH S (-b/z)`. Here `setH S d` uses unit noise and
scores `d` inside and zero outside. Equal cardinalities give equal factors.

For the finite parameters above, `1 ≤ m = |S| < K`, `z > 0`, and any natural `T`,
`setLogLosses_isGreatest` gives the greatest log likelihood ratio of a transcript
over every adjacent pair and every sequence of size `m` outputs.
`fixed = true` requires a constant table on each side. Otherwise the table may
depend on the round and the released prefix. `reuse = true` keeps one hidden batch for
all rounds, and `reuse = false` draws a fresh batch in each round. The adjacency is
symmetric, so the set contains both directions. `fresh_isGreatest` gives
`T log E[R(J)]` and `reused_isGreatest` gives `log E[R(J)^T]`.
`oneRound_isGreatest` gives `log E[R(J)]` for one fixed round.
`fresh_lt_reused` gives strict inequality for `T ≥ 2`, `0 < k < N`, and `0 < b < N`.
In the proof, one pair of constant binary tables attains the value in all these cases.

`gumbelSetH_eq` gives the two level set probability for the finite Gumbel law,
any `0 ≤ m = |S| ≤ K` and real `d`. It is the product of `h/(h+(K-m)exp(-d))`
for `h` from `1` to `m`. Here `d` is the score gap divided by the noise scale. The file
has no ratio bound and no batch theorem for Gumbel noise.

## Scope and prior art (not in Lean)

No claim here about releasing scores, addition or removal of rows, or approximate
privacy. The transcript masses use products of conditional set probabilities.
We do not prove a separate normalization or tie theorem for general sets.
The Gumbel calculation uses the successive sampling law of arXiv 1903.06059.
The independent noise representation of that law and a general extension to
log-concave noise are outside these proofs. Log-concavity matters (numerical, not in
Lean): for standard Cauchy noise and `(N,k,b,K,m,z) = (6,2,3,3,1,0.5)`, one round, some
binary tables have the ratio `4.830`, and the formula gives `4.465`.

In the search of 29 December 2026 the bounded top set ratio and the exact
combination were NOT FOUND. In the follow-up search, no published protocol that we found has this form.
The general pure form FOLLOWS EASILY. The hypergeometric group mixture is KNOWN for
fixed batch Gaussian DP-SGD with addition or removal of a group (arXiv 2401.10294,
Theorem 3.3). A Rényi bound with hypergeometric weights for group substitution appears
in arXiv 2403.04867, Proposition H.7, which credits arXiv 2111.15521.
The one row sampling factor without replacement is KNOWN (arXiv 1807.01647,
Theorem 9). The bounded Gaussian single winner ratio is KNOWN (arXiv 2402.06137v2,
Theorem 8). A pure bound for a one-shot top-k set with Laplace noise is KNOWN
(arXiv 2105.08233, Theorem 2.1). For one record, arXiv 2610.27710 accounts for one
batch reused over a block (Proposition 4.1) and for a new batch in each step
(Proposition C.1). This is a small exact answer.
Pure ε is not the usual currency.

Numerical, not in Lean. For `(N,k,b,K,m,z,T) = (200,5,10,6,2,10,3)`, the exact
formulas give about `0.5325` fresh and `0.8922` reused. The one row bound followed by
group privacy gives `0.5433` fresh and `0.9628` reused.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean.FixedBatchGroup

noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U] {A : Finset U} {b : ℕ}
  {R : ℕ → ℝ} {P Q : Finset U → ℝ}

def batchSum (b : ℕ) (P : Finset U → ℝ) : ℝ :=
  ∑ B ∈ (univ : Finset U).powersetCard b, P B

def groupMean (A : Finset U) (b : ℕ) (R : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (b + 1), (A.card.choose j : ℝ) *
    ((Fintype.card U - A.card).choose (b - j) : ℝ) * R j) / (Fintype.card U).choose b

def SwapDecreases (A : Finset U) (b : ℕ) (Q : Finset U → ℝ) : Prop :=
  ∀ B : Finset U, B.card = b → ∀ u ∈ B \ A, ∀ a ∈ A \ B, Q (insert a (B.erase u)) ≤ Q B

private def layer (A : Finset U) (b j : ℕ) :=
  A.powersetCard j ×ˢ Aᶜ.powersetCard (b - j)

private def part (A : Finset U) (b : ℕ) (P : Finset U → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ layer A b j, P (x.1 ∪ x.2)

private lemma parts_mem {j : ℕ} {x : Finset U × Finset U} :
    x ∈ layer A b j ↔ x.1 ⊆ A ∧ x.1.card = j ∧ x.2 ⊆ Aᶜ ∧ x.2.card = b - j := by
  simp [layer, and_assoc]

private lemma parts_split {j : ℕ} {x : Finset U × Finset U} (hx : x ∈ layer A b j) :
    (x.1 ∪ x.2) ∩ A = x.1 ∧ (x.1 ∪ x.2) \ A = x.2 := by
  obtain ⟨h, _, g, _⟩ := parts_mem.mp hx
  constructor <;> ext u <;> simp <;> grind [Finset.mem_compl]

private lemma parts_size {j : ℕ} {x : Finset U × Finset U} (hj : j ≤ b)
    (hx : x ∈ layer A b j) : (x.1 ∪ x.2).card = b := by
  obtain ⟨_, h, _, g⟩ := parts_mem.mp hx
  have he := card_sdiff_add_card_inter (x.1 ∪ x.2) A
  rw [(parts_split hx).1, (parts_split hx).2, h, g] at he
  omega

private lemma sum_parts (A : Finset U) (b : ℕ) (P : Finset U → ℝ) :
    ∑ j ∈ range (b + 1), part A b P j = batchSum b P := by
  have hm : ∀ B ∈ (univ : Finset U).powersetCard b, (B ∩ A).card ∈ range (b + 1) := by
    intro B hB
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp hB).2]
    exact card_le_card inter_subset_left
  unfold batchSum
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun B _ => (B ∩ A, B \ A)) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      parts_size (Nat.le_of_lt_succ (mem_range.mp hj)) hx⟩,
      by rw [(parts_split hx).1, (parts_mem.mp hx).2.1]⟩
  · intro B hB
    obtain ⟨hB, he⟩ := mem_filter.mp hB
    have hb := (mem_powersetCard.mp hB).2
    refine parts_mem.mpr ⟨inter_subset_right, he, ?_, ?_⟩
    · intro u hu
      exact mem_compl.mpr (mem_sdiff.mp hu).2
    · have := card_sdiff_add_card_inter B A
      change (B \ A).card = b - j
      omega
  · intro x hx
    exact Prod.ext (parts_split hx).1 (parts_split hx).2
  · intro B _
    ext u
    simp
    tauto

private lemma part_count (A : Finset U) (b j : ℕ) :
    (layer A b j).card = A.card.choose j * (Fintype.card U - A.card).choose (b - j) := by
  simp [layer, card_compl]

theorem groupMean_eq (A : Finset U) (b : ℕ) (R : ℕ → ℝ) :
    groupMean A b R = batchSum b (fun B => R (B ∩ A).card) / (Fintype.card U).choose b := by
  rw [groupMean, ← sum_parts A]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold part
  rw [sum_congr rfl (g := fun _ => R j) (fun x hx => by
    simp only [(parts_split hx).1, (parts_mem.mp hx).2.1])]
  simp [part_count]

private lemma regular_average {α : Type*} {s t : Finset α}
    (r : α → α → Prop) [DecidableRel r] {f g : α → ℝ} {d e : ℕ}
    (hd : 0 < d) (hs : ∀ x ∈ s, (t.filter (r x)).card = d)
    (ht : ∀ y ∈ t, (s.filter fun x => r x y).card = e)
    (h : ∀ x ∈ s, ∀ y ∈ t, r x y → f x ≤ g y) :
    (t.card : ℝ) * ∑ x ∈ s, f x ≤ (s.card : ℝ) * ∑ y ∈ t, g y := by
  have balance (F G : α → ℝ) (H : ∀ x ∈ s, ∀ y ∈ t, r x y → F x ≤ G y) :
      (d : ℝ) * ∑ x ∈ s, F x ≤ (e : ℝ) * ∑ y ∈ t, G y := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ t, if r x y then F x else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter, sum_const, hs x hx, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, ∑ y ∈ t, if r x y then G y else 0 := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        split
        · exact H x hx y hy ‹_›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sum_const, ht y hy, nsmul_eq_mul]
  have hp := balance (fun _ => 1) (fun _ => 1) (by intros; exact le_rfl)
  have hn := balance (fun _ => -1) (fun _ => -1) (by intros; exact le_rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg] at hp hn
  have he := le_antisymm hp (neg_le_neg_iff.mp hn)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d by positivity)
  rw [← mul_assoc, ← mul_assoc, he, mul_comm (d : ℝ), mul_comm (e : ℝ),
    mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (balance f g h) (by positivity)

omit [Fintype U] in
private lemma small_choices {s t : Finset U} (h : s ⊆ t) (n : ℕ) :
    ((t.powersetCard n).filter (· ⊆ s)).card = s.card.choose n := by
  have he : (t.powersetCard n).filter (· ⊆ s) = s.powersetCard n := by
    ext u
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun x => ⟨x.2, x.1.2⟩, fun x => ⟨⟨x.1.trans h, x.2⟩, x.1⟩⟩
  rw [he, card_powersetCard]

def GroupBound (A : Finset U) (b : ℕ) (R : ℕ → ℝ) (P Q : Finset U → ℝ) : Prop :=
  ∀ B C : Finset U, B.card = b → C.card = b → C ∩ A ⊆ B ∩ A → B \ A ⊆ C \ A →
    P B ≤ R (B ∩ A).card * Q C

private lemma compare_parts (h : GroupBound A b R P Q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b) :
    ((layer A b i).card : ℝ) * part A b P j ≤
      ((layer A b j).card : ℝ) * (R j * part A b Q i) := by
  by_cases he : layer A b i = ∅
  · simp [part, he]
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨_, _, hz₁, hz₂⟩ := parts_mem.mp hz
  have hl : b - i ≤ Aᶜ.card := hz₂ ▸ card_le_card hz₁
  unfold part
  rw [mul_sum _ _ (R j)]
  refine regular_average (fun x y => y.1 ⊆ x.1 ∧ x.2 ⊆ y.2)
    (d := j.choose i * (Aᶜ.card - (b - j)).choose ((b - i) - (b - j)))
    (e := (A.card - i).choose (j - i) * (b - i).choose (b - j)) ?_ ?_ ?_ ?_
  · exact Nat.mul_pos (Nat.choose_pos hij) (Nat.choose_pos (by omega))
  · intro x hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := parts_mem.mp hx
    unfold layer
    rw [filter_product (· ⊆ x.1) (x.2 ⊆ ·), card_product, small_choices h₁,
      card_filter_powersetCard_subset _ _ _ h₃ (by omega), h₂, h₄]
  · intro y hy
    obtain ⟨h₁, h₂, h₃, h₄⟩ := parts_mem.mp hy
    unfold layer
    rw [filter_product (y.1 ⊆ ·) (· ⊆ y.2), card_product, small_choices h₃,
      card_filter_powersetCard_subset _ _ _ h₁ (by omega), h₂, h₄]
  · intro x hx y hy hr
    have hh := h _ _ (parts_size hj hx) (parts_size (hij.trans hj) hy)
    rw [(parts_split hx).1, (parts_split hy).1, (parts_split hx).2,
      (parts_split hy).2, (parts_mem.mp hx).2.1] at hh
    exact hh hr.1 hr.2

private lemma same_part (h : GroupBound A b R P Q) {i : ℕ} (hi : i ≤ b) :
    part A b P i ≤ R i * part A b Q i := by
  unfold part
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hh := h _ _ (parts_size hi hx) (parts_size hi hx) (by rfl) (by rfl)
  rwa [(parts_split hx).1, (parts_mem.mp hx).2.1] at hh

private lemma cross_parts (h : GroupBound A b R P Q) (hm : Monotone R) (hr : ∀ j, 0 ≤ R j)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b) :
    ((layer A b i).card : ℝ) * part A b P j + ((layer A b j).card : ℝ) * part A b P i ≤
    ((layer A b i).card : ℝ) * R i * part A b Q j +
      ((layer A b j).card : ℝ) * R j * part A b Q i := by
  have h₁ := mul_le_mul_of_nonneg_left (same_part h (hij.trans hj))
    (Nat.cast_nonneg (α := ℝ) (layer A b j).card)
  rcases le_total (((layer A b j).card : ℝ) * part A b Q i)
      (((layer A b i).card : ℝ) * part A b Q j) with ht | ht
  · linarith only [h₁, compare_parts h hij hj, mul_le_mul_of_nonneg_left ht (hr i)]
  · have h₂ := mul_le_mul_of_nonneg_left (same_part h hj)
      (Nat.cast_nonneg (α := ℝ) (layer A b i).card)
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (hm hij))]

theorem sum_le_groupMean_of_groupBound (hb : b ≤ Fintype.card U)
    (hr : ∀ j, 0 ≤ R j) (hm : Monotone R) (h : GroupBound A b R P Q) :
    batchSum b P ≤ groupMean A b R * batchSum b Q := by
  let n := fun i => ((layer A b i).card : ℝ)
  let s := range (b + 1)
  have hn : ∑ i ∈ s, n i = ((Fintype.card U).choose b : ℝ) := by
    simpa [s, n, part, batchSum] using sum_parts A b (fun _ => 1)
  have he : ∑ i ∈ s, n i * R i =
      ∑ j ∈ range (b + 1), (A.card.choose j : ℝ) *
        ((Fintype.card U - A.card).choose (b - j) : ℝ) * R j := by simp [n, s, part_count]
  have htotal : (∑ i ∈ s, ∑ j ∈ s, (n i * part A b P j + n j * part A b P i)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (n i * R i * part A b Q j + n j * R j * part A b Q i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rcases le_total i j with hij | hji
    · exact cross_parts h hm hr hij (Nat.le_of_lt_succ (mem_range.mp hj))
    · rw [add_comm, add_comm (n i * R i * _)]
      exact cross_parts h hm hr hji (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hn, he] at htotal
  unfold s at htotal
  rw [sum_parts, sum_parts] at htotal
  rw [groupMean, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.choose_pos hb)]
  linarith only [htotal]

omit [Fintype U] in
private lemma swaps_le (h : SwapDecreases A b Q) (B C : Finset U)
    (hb : B.card = b) (hc : C.card = b) (ha : C ∩ A ⊆ B ∩ A) (ho : B \ A ⊆ C \ A) :
    Q B ≤ Q C := by
  by_cases he : B = C
  · rw [he]
  have hs : ¬ B ⊆ C := fun hbc => he (eq_of_subset_of_card_le hbc (by omega))
  have ht : ¬ C ⊆ B := fun hcb => he (eq_of_subset_of_card_le hcb (by omega)).symm
  obtain ⟨a, haB, haC⟩ := not_subset.mp hs
  obtain ⟨u, huC, huB⟩ := not_subset.mp ht
  have haA : a ∈ A := by
    by_contra hna
    exact haC (mem_sdiff.mp (ho (mem_sdiff.mpr ⟨haB, hna⟩))).1
  have huA : u ∉ A := fun hu => huB (mem_inter.mp (ha (mem_inter.mpr ⟨huC, hu⟩))).1
  have he' : (insert a (C.erase u)).card = b := by
    rw [card_insert_of_notMem (by grind), card_erase_of_mem huC]
    have := card_pos.mpr ⟨u, huC⟩
    omega
  exact (swaps_le h B _ hb he' (by grind) (by grind)).trans
    (h C hc u (mem_sdiff.mpr ⟨huC, huA⟩) a (mem_sdiff.mpr ⟨haA, haC⟩))
termination_by (B \ C).card
decreasing_by
  apply card_lt_card
  exact ⟨by grind, fun hsub =>
    (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨haB, haC⟩))).2 (mem_insert_self _ _)⟩

def Admissible (A : Finset U) (b : ℕ) (R : ℕ → ℝ) (P Q : Finset U → ℝ) : Prop :=
  (∀ B : Finset U, B.card = b → 0 ≤ P B ∧ 0 ≤ Q B ∧ P B ≤ R (B ∩ A).card * Q B) ∧
  SwapDecreases A b Q

theorem sum_le_groupMean (hb : b ≤ Fintype.card U) (hr : ∀ j, 0 ≤ R j)
    (hm : Monotone R) (h : Admissible A b R P Q) :
    batchSum b P ≤ groupMean A b R * batchSum b Q := by
  apply sum_le_groupMean_of_groupBound hb hr hm
  intro B C hB hC ha ho
  exact (h.1 B hB).2.2.trans
    (mul_le_mul_of_nonneg_left (swaps_le h.2 B C hB hC ha ho) (hr _))

theorem sum_le_groupMean_pow (hb : b ≤ Fintype.card U) (hr : ∀ j, 0 ≤ R j)
    (hm : Monotone R) (T : ℕ) (h : Admissible A b (fun j => R j ^ T) P Q) :
    batchSum b P ≤ groupMean A b (fun j => R j ^ T) * batchSum b Q :=
  sum_le_groupMean hb (fun j => pow_nonneg (hr j) T)
    (fun i _ hij => pow_le_pow_left₀ (hr i) (hm hij) T) h

omit [DecidableEq U] in
private lemma denom_pos (hb : b ≤ Fintype.card U) :
    0 < ((Fintype.card U).choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb

theorem groupMean_isGreatest (A : Finset U) (hb : b ≤ Fintype.card U)
    (hr : ∀ j, 0 ≤ R j) (hm : Monotone R) :
    IsGreatest {x | ∃ P Q, Admissible A b R P Q ∧ 0 < batchSum b Q ∧
      x = batchSum b P / batchSum b Q} (groupMean A b R) := by
  constructor
  · refine ⟨fun B => R (B ∩ A).card, fun _ => 1, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun B _ => ⟨hr _, zero_le_one, by simp⟩
    · exact fun _ _ _ _ _ _ => le_rfl
    · simpa [batchSum] using denom_pos hb
    · simpa [batchSum] using groupMean_eq A b R
  · rintro _ ⟨P, Q, h, hq, rfl⟩
    exact (div_le_iff₀ hq).mpr (sum_le_groupMean hb hr hm h)

theorem groupMean_pow_lt (hb : b ≤ Fintype.card U) (hr : ∀ j, 0 ≤ R j)
    (hm : StrictMono R) {T : ℕ} (ht : 2 ≤ T)
    (hv : ∃ B C : Finset U, B.card = b ∧ C.card = b ∧ (B ∩ A).card ≠ (C ∩ A).card) :
    groupMean A b R ^ T < groupMean A b (fun j => R j ^ T) := by
  let s := (univ : Finset U).powersetCard b
  let w := fun _ : Finset U => (((Fintype.card U).choose b : ℝ))⁻¹
  have hw : ∑ B ∈ s, w B = 1 := by simp [s, w, (denom_pos hb).ne']
  have h := (strictConvexOn_pow ht).map_sum_lt (p := fun B => R (B ∩ A).card)
    (fun _ _ => inv_pos.mpr (denom_pos hb)) hw (fun _ _ => hr _) (by
      obtain ⟨B, C, hB, hC, h⟩ := hv
      exact ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hB⟩, C,
        mem_powersetCard.mpr ⟨subset_univ _, hC⟩, hm.injective.ne h⟩)
  simpa only [groupMean_eq, batchSum, s, w, smul_eq_mul, ← mul_sum, div_eq_inv_mul] using h

/-! ### Integrating a four functions inequality -/

private lemma two_cross_terms {a b c d : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ c) (h : a * b ≤ c * d) :
    a + b ≤ c + d := by
  by_cases hc : c = ⊤
  · simp [hc]
  by_cases hd : d = ⊤
  · simp [hd]
  by_cases hz : c = 0
  · simp [nonpos_iff_eq_zero.mp (ha.trans hz.le), nonpos_iff_eq_zero.mp (hb.trans hz.le)]
  have ha' := ne_top_of_le_ne_top hc ha
  have hb' := ne_top_of_le_ne_top hc hb
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add ha' hb', ENNReal.toReal_add hc hd]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hc hd) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at he
  apply le_of_mul_le_mul_left _ (ENNReal.toReal_pos hz hc)
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hc ha))
    (sub_nonneg.mpr (ENNReal.toReal_mono hc hb))]

private lemma double_integral (μ : Measure ℝ) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, f x * g y + f y * g x ∂μ ∂μ) =
      2 * ((∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂μ) := by
  have hi (x : ℝ) : (∫⁻ y, f x * g y + f y * g x ∂μ) =
      f x * (∫⁻ y, g y ∂μ) + (∫⁻ y, f y ∂μ) * g x := by
    rw [lintegral_add_left (f := fun y => f x * g y) (by fun_prop), lintegral_const_mul _ hg,
      lintegral_mul_const _ hf]
  simp_rw [hi]
  rw [lintegral_add_left (f := fun x => f x * ∫⁻ y, g y ∂μ) (by fun_prop), lintegral_mul_const _ hf,
    lintegral_const_mul _ hg, two_mul]

private lemma four_line (μ : Measure ℝ) {f g h k : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hk : Measurable k)
    (hc : ∀ x y, f x * g y ≤ h (x ⊓ y) * k (x ⊔ y)) :
    (∫⁻ x, f x ∂μ) * (∫⁻ y, g y ∂μ) ≤ (∫⁻ x, h x ∂μ) * ∫⁻ y, k y ∂μ := by
  have ho (x y : ℝ) (hxy : x ≤ y) :
      f x * g y + f y * g x ≤ h x * k y + h y * k x := by
    refine two_cross_terms (by simpa [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy] using hc x y)
      (by simpa [inf_eq_right.mpr hxy, sup_eq_left.mpr hxy] using hc y x) ?_
    calc
      _ = f x * g x * (f y * g y) := by ac_rfl
      _ ≤ h x * k x * (h y * k y) := by
        exact mul_le_mul' (by simpa using hc x x) (by simpa using hc y y)
      _ = _ := by ac_rfl
  have ht : ∀ a b : ℝ≥0∞, 2 * a ≤ 2 * b → a ≤ b := fun _ _ =>
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp
  apply ht
  rw [← double_integral μ hf hg, ← double_integral μ hh hk]
  refine lintegral_mono fun x => lintegral_mono fun y => ?_
  rcases le_total x y with hxy | hyx
  · exact ho x y hxy
  · rw [add_comm, add_comm (h x * k y)]
    exact ho y x hyx

private lemma four_product {K : ℕ} {f g h k : (Fin K → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hk : Measurable k)
    (hc : ∀ x y, f x * g y ≤ h (x ⊓ y) * k (x ⊔ y)) :
    (∫⁻ x, f x ∂stdPi (Fin K)) * (∫⁻ y, g y ∂stdPi (Fin K)) ≤
    (∫⁻ x, h x ∂stdPi (Fin K)) * ∫⁻ y, k y ∂stdPi (Fin K) := by
  induction K with
  | zero =>
    have he (F : (Fin 0 → ℝ) → ℝ≥0∞) : (∫⁻ x, F x ∂stdPi (Fin 0)) = F 0 := by
      exact (lintegral_congr (g := fun _ => F 0)
        (fun x => congrArg F (Subsingleton.elim x 0))).trans (by simp)
    simpa only [he, inf_idem, sup_idem] using
      (show f 0 * g 0 ≤ h (0 ⊓ 0) * k (0 ⊔ 0) from hc 0 0)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hp : MeasurePreserving e (stdPi (Fin (n+1)))
        ((gaussianReal 0 1).prod (stdPi (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
    have he (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
        (∫⁻ x, F x ∂stdPi (Fin (n+1))) =
        ∫⁻ x, ∫⁻ y, F (e.symm (x, y)) ∂stdPi (Fin n) ∂gaussianReal 0 1 := by
      rw [← (hp.symm e).lintegral_comp hF]
      exact lintegral_prod _ (hF.comp e.symm.measurable).aemeasurable
    rw [he f hf, he g hg, he h hh, he k hk]
    refine four_line _ (hf.comp e.symm.measurable).lintegral_prod_right'
      (hg.comp e.symm.measurable).lintegral_prod_right'
      (hh.comp e.symm.measurable).lintegral_prod_right'
      (hk.comp e.symm.measurable).lintegral_prod_right' ?_
    intro a b
    refine ih (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hh.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hk.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))) ?_
    intro x y
    have hi : e.symm (a, x) ⊓ e.symm (b, y) = e.symm (a ⊓ b, x ⊓ y) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (show e (e.symm (a, x) ⊓ e.symm (b, y)) =
        e (e.symm (a, x)) ⊓ e (e.symm (b, y)) from rfl).trans (by simp)
    have hu : e.symm (a, x) ⊔ e.symm (b, y) = e.symm (a ⊔ b, x ⊔ y) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (show e (e.symm (a, x) ⊔ e.symm (b, y)) =
        e (e.symm (a, x)) ⊔ e (e.symm (b, y)) from rfl).trans (by simp)
    simpa only [Function.comp_apply, id_eq, hi, hu] using hc (e.symm (a, x)) (e.symm (b, y))

/-! ### Gaussian selection of an unordered set -/

variable {K : ℕ} {S : Finset (Fin K)} {z : ℝ} {v w : Fin K → ℝ}

private def selectedSet (z : ℝ) (v : Fin K → ℝ) (S : Finset (Fin K)) : Set (Fin K → ℝ) :=
  {x | ∀ i ∈ S, ∀ l ∉ S, v l + z * x l < v i + z * x i}

def setProb (z : ℝ) (v : Fin K → ℝ) (S : Finset (Fin K)) : ℝ :=
  (stdPi (Fin K)).real (selectedSet z v S)

theorem setProb_singleton (z : ℝ) (v : Fin K → ℝ) (i : Fin K) :
    setProb z v {i} = winProb z v i := by
  simp [setProb, selectedSet, stdPi, winProb]

private lemma open_selected (z : ℝ) (v : Fin K → ℝ) (S : Finset (Fin K)) :
    IsOpen (selectedSet z v S) := by
  have he : selectedSet z v S =
      ⋂ i, ⋂ _ : i ∈ S, ⋂ l, ⋂ _ : l ∉ S, {x | v l + z * x l < v i + z * x i} := by
    ext x
    simp [selectedSet]
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)

private lemma normal_open_pos {E : Set (Fin K → ℝ)} (ho : IsOpen E) (hn : E.Nonempty) :
    0 < (stdPi (Fin K)).real E := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold stdPi
  exact ENNReal.toReal_pos (ho.measure_pos _ hn).ne' (measure_ne_top _ _)

theorem setProb_pos (hz : 0 < z) (v : Fin K → ℝ) (S : Finset (Fin K)) :
    0 < setProb z v S := by
  apply normal_open_pos (open_selected _ _ _)
  refine ⟨fun i => ((if i ∈ S then 1 else 0) - v i) / z, fun i hi l hl => ?_⟩
  simp only [ite_eq_left hi, ite_eq_right hl, mul_div_cancel₀ _ hz.ne']
  linarith

theorem setProb_mono (z : ℝ) (ha : ∀ i ∈ S, v i ≤ w i) (ho : ∀ i ∉ S, w i ≤ v i) :
    setProb z v S ≤ setProb z w S :=
  measureReal_mono (fun x hx i hi l hl => (add_le_add_left (ho l hl) _).trans_lt
    ((hx i hi l hl).trans_le (add_le_add_left (ha i hi) _)))

private lemma setProb_scale {y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (h : ∀ i ∈ S, ∀ l ∉ S, (v i - v l) / z = (w i - w l) / y) :
    setProb z v S = setProb y w S := by
  suffices he : selectedSet z v S = selectedSet y w S by rw [setProb, setProb, he]
  ext x
  refine forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun l => forall_congr' fun hl => ?_
  have he := congrArg (fun t : ℝ => x l - x i < t) (h i hi l hl)
  simp only [lt_div_iff₀ hz, lt_div_iff₀ hy] at he
  constructor <;> intro ht
  · have := Eq.mp he (by linarith)
    linarith
  · have := Eq.mpr he (by linarith)
    linarith

private def orderedScores (S : Finset (Fin K)) : Set (Fin K → ℝ) :=
  {x | ∀ i ∈ S, ∀ l ∉ S, x l < x i}

private lemma ordered_meas (S : Finset (Fin K)) : MeasurableSet (orderedScores S) := by
  simpa [selectedSet, orderedScores] using (open_selected 1 0 S).measurableSet

private def weightedEvent (S : Finset (Fin K)) (v : Fin K → ℝ) :=
  (orderedScores S).indicator (fun x => ENNReal.ofReal (Real.exp (expo v x)))

private lemma weighted_meas (S : Finset (Fin K)) (v : Fin K → ℝ) :
    Measurable (weightedEvent S v) :=
  ((Real.measurable_exp.comp (measurable_expo.comp
    (measurable_const.prodMk measurable_id))).ennreal_ofReal).indicator (ordered_meas S)

private lemma weighted_eq (S : Finset (Fin K)) (v : Fin K → ℝ) :
    ∫⁻ x, weightedEvent S v x ∂stdPi (Fin K) = stdPi (Fin K) (selectedSet 1 v S) := by
  have hm (i : Fin K) : (gaussianReal 0 1).map (v i + ·) = gaussianReal (v i) 1 := by
    simp [gaussianReal_map_const_add]
  have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (v i + ·)) := by
    intro i
    rw [hm]
    infer_instance
  have ht : (stdPi (Fin K)).map (fun x i => v i + x i) =
      Measure.pi fun i => gaussianReal (v i) 1 := by
    unfold stdPi
    rw [Measure.pi_map_pi (f := fun i t => v i + t) (fun _ => by fun_prop)]
    simp_rw [hm]
  rw [weightedEvent, lintegral_indicator (ordered_meas S), ← withDensity_apply _ (ordered_meas S),
    ← pi_gaussian_eq_withDensity, ← ht, Measure.map_apply (by fun_prop) (ordered_meas S)]
  congr 1
  ext x
  simp [orderedScores, selectedSet]

private lemma expo_order (v w x y : Fin K → ℝ) :
    expo v x + expo w y ≤ expo (v ⊓ w) (x ⊓ y) + expo (v ⊔ w) (x ⊔ y) := by
  unfold expo
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  rcases le_total (v i) (w i) with h | h <;> rcases le_total (x i) (y i) with g | g
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_left.mpr g, sup_eq_right.mpr g]
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr g, sup_eq_left.mpr g]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_left.mpr g, sup_eq_right.mpr g]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, inf_eq_right.mpr g, sup_eq_left.mpr g, add_comm]

private lemma weighted_order (S : Finset (Fin K)) (v w x y : Fin K → ℝ) :
    weightedEvent S v x * weightedEvent S w y ≤
      weightedEvent S (v ⊓ w) (x ⊓ y) * weightedEvent S (v ⊔ w) (x ⊔ y) := by
  unfold weightedEvent
  by_cases hx : x ∈ orderedScores S
  · by_cases hy : y ∈ orderedScores S
    · have hi : x ⊓ y ∈ orderedScores S := fun i h l g =>
        lt_min ((min_le_left _ _).trans_lt (hx i h l g))
          ((min_le_right _ _).trans_lt (hy i h l g))
      have hu : x ⊔ y ∈ orderedScores S := fun i h l g =>
        max_lt ((hx i h l g).trans_le (le_max_left _ _))
          ((hy i h l g).trans_le (le_max_right _ _))
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hi,
        Set.indicator_of_mem hu, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (expo_order v w x y))
    · simp [hy]
  · simp [hx]

private lemma unit_order (S : Finset (Fin K)) (v w : Fin K → ℝ) :
    setProb 1 v S * setProb 1 w S ≤ setProb 1 (v ⊓ w) S * setProb 1 (v ⊔ w) S := by
  have h := four_product (weighted_meas S v) (weighted_meas S w)
    (weighted_meas S (v ⊓ w)) (weighted_meas S (v ⊔ w)) (weighted_order S v w)
  simp only [weighted_eq] at h
  simpa only [setProb, measureReal_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (by finiteness) h

theorem setProb_supermodular (hz : 0 < z) (S : Finset (Fin K)) (v w : Fin K → ℝ) :
    setProb z v S * setProb z w S ≤ setProb z (v ⊓ w) S * setProb z (v ⊔ w) S := by
  have he (u : Fin K → ℝ) : setProb z u S = setProb 1 (fun i => u i / z) S :=
    setProb_scale hz one_pos (by intros; rw [div_one, sub_div])
  simp only [he]
  simpa only [show (fun i => v i / z) ⊓ (fun i => w i / z) =
      (fun i => (v ⊓ w) i / z) from funext (fun i => min_div_div_right hz.le (v i) (w i)),
    show (fun i => v i / z) ⊔ (fun i => w i / z) =
      (fun i => (v ⊔ w) i / z) from funext (fun i => max_div_div_right hz.le (v i) (w i))]
    using unit_order S (fun i => v i / z) (fun i => w i / z)

def levels (S : Finset (Fin K)) (a c : ℝ) (i : Fin K) : ℝ := if i ∈ S then a else c

def setH (S : Finset (Fin K)) (d : ℝ) : ℝ := setProb 1 (levels S d 0) S

def setRatio (S : Finset (Fin K)) (b : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  setH S ((2 * j - b) / z) / setH S (-(b : ℝ) / z)

private lemma levels_eq (hz : 0 < z) (S : Finset (Fin K)) (a c : ℝ) :
    setProb z (levels S a c) S = setH S ((a - c) / z) := by
  apply setProb_scale hz one_pos
  intro i hi l hl
  simp [levels, hi, hl]

private lemma ratio_eq (hz : 0 < z) (S : Finset (Fin K)) (b j : ℕ) :
    setRatio S b z j =
      setProb z (levels S j (b - (j : ℝ))) S / setProb z (levels S 0 b) S := by
  rw [levels_eq hz, levels_eq hz, zero_sub, setRatio, show (j : ℝ) - (b - (j : ℝ)) =
    2 * j - b by ring]

theorem setRatio_pos (hz : 0 < z) (S : Finset (Fin K)) (b j : ℕ) :
    0 < setRatio S b z j := by
  rw [ratio_eq hz]
  exact div_pos (setProb_pos hz _ _) (setProb_pos hz _ _)

theorem setH_strictMono (hs : S.Nonempty) (hc : S.card < K) : StrictMono (setH S) := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin K)).card by simpa using hc)
  intro a d had
  let E := fun t => selectedSet 1 (levels S t 0) S
  let D := E d ∩ {x : Fin K → ℝ | a + x i < x l}
  have hD : IsOpen D := (open_selected _ _ _).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hd : 0 < (stdPi (Fin K)).real D := by
    apply normal_open_pos hD
    refine ⟨levels S 0 ((a+d)/2), ?_, ?_⟩
    · intro r hr s hsr
      simp only [levels, ite_eq_left hr, ite_eq_right hsr]
      linarith
    · change a + levels S 0 ((a+d)/2) i < levels S 0 ((a+d)/2) l
      simp [levels, hi, hl]
      linarith
  have ha : E a ⊆ E d := by
    intro x hx r hr t ht
    have := hx r hr t ht
    simp only [levels, ite_eq_left hr, ite_eq_right ht] at this ⊢
    linarith
  have hdis : Disjoint (E a) D := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₁ := hx i hi l hl
    have h₂ : a + x i < x l := hy.2
    simp [levels, hi, hl] at h₁
    linarith
  have hh := measureReal_mono (μ := stdPi (Fin K))
    (Set.union_subset ha (show D ⊆ E d from Set.inter_subset_left))
  rw [measureReal_union hdis hD.measurableSet] at hh
  exact (lt_add_of_pos_right _ hd).trans_le hh

theorem setRatio_strictMono (hz : 0 < z) (hs : S.Nonempty) (hc : S.card < K) (b : ℕ) :
    StrictMono (setRatio S b z) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (setProb_pos one_pos _ _)
  apply setH_strictMono hs hc
  gcongr

theorem setH_congr {D : Finset (Fin K)} (he : S.card = D.card) (d : ℝ) :
    setH S d = setH D d := by
  let f : {i // i ∈ S} ≃ {i // i ∈ D} :=
    Fintype.equivOfCardEq (by simpa using he)
  let e := f.extendSubtype
  have hm (i : Fin K) : e i ∈ D ↔ i ∈ S := by
    exact ⟨fun h => by_contra fun hn => f.extendSubtype_not_mem i hn h,
      f.extendSubtype_mem i⟩
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin K => ℝ) e
  have hp : MeasurePreserving g (stdPi (Fin K)) (stdPi (Fin K)) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e
  have hg (x : Fin K → ℝ) (i : Fin K) : g x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e x i
  have hpre : selectedSet 1 (levels S d 0) S = g ⁻¹' selectedSet 1 (levels D d 0) D := by
    ext x
    constructor
    · intro hx i hi l hl
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨l, rfl⟩ := e.surjective l
      simpa only [levels, hm, hg] using hx i ((hm i).mp hi) l (mt (hm l).mpr hl)
    · intro hx i hi l hl
      simpa only [levels, hm, hg] using hx (e i) ((hm i).mpr hi) (e l) (mt (hm l).mp hl)
  unfold setH setProb
  rw [measureReal_def, measureReal_def, hpre,
    hp.measure_preimage (open_selected _ _ _).measurableSet.nullMeasurableSet]

theorem setRatio_congr {D : Finset (Fin K)} (he : S.card = D.card) (b : ℕ) (z : ℝ) :
    setRatio S b z = setRatio D b z := by
  funext j
  simp only [setRatio, setH_congr he]

private lemma move_inside (hz : 0 < z) (S : Finset (Fin K)) (j : ℝ)
    (hj : 0 ≤ j) (hw : ∀ i, 0 ≤ w i) :
    setProb z (w + levels S j 0) S / setProb z (w + levels S 0 j) S ≤
    setProb z (fun i => if i ∈ S then j else w i) S /
      setProb z (fun i => if i ∈ S then 0 else w i + j) S := by
  let q := fun i => if i ∈ S then j else w i + 2 * j
  have h := setProb_supermodular hz S (w + levels S j 0) q
  have hi : (w + levels S j 0) ⊓ q = fun i => if i ∈ S then j else w i := by
    funext i
    by_cases h : i ∈ S
    · simp [q, levels, h, hw i]
    · simp [q, levels, h, inf_eq_left.mpr (le_add_of_nonneg_right
        (show 0 ≤ 2 * j by positivity) (a := w i))]
  have hu : setProb z ((w + levels S j 0) ⊔ q) S = setProb z (w + levels S 0 j) S := by
    apply setProb_scale hz hz
    intro i hi l hl
    simp only [Pi.sup_apply, Pi.add_apply, q, levels, ite_eq_left hi, ite_eq_right hl,
      add_zero, sup_eq_left.mpr (show j ≤ w i + j by linarith [hw i]),
      sup_eq_right.mpr (show w l ≤ w l + 2 * j by linarith)]
    ring
  have hq : setProb z q S = setProb z (fun i => if i ∈ S then 0 else w i + j) S := by
    apply setProb_scale hz hz
    intro i hi l hl
    simp only [q, ite_eq_left hi, ite_eq_right hl]
    ring
  rw [hi, hu, hq] at h
  exact (div_le_div_iff₀ (setProb_pos hz _ _) (setProb_pos hz _ _)).mpr h

private lemma move_outside (hz : 0 < z) (S : Finset (Fin K)) (j b : ℝ)
    (hj : 0 ≤ j) (hw : ∀ i, w i ≤ b - j) :
    setProb z (fun i => if i ∈ S then j else w i) S /
      setProb z (fun i => if i ∈ S then 0 else w i + j) S ≤
    setProb z (levels S j (b - j)) S / setProb z (levels S 0 b) S := by
  let p := fun i => if i ∈ S then 2 * j else w i + j
  have h := setProb_supermodular hz S p (levels S 0 b)
  have hi : p ⊓ levels S 0 b = fun i => if i ∈ S then 0 else w i + j := by
    funext i
    by_cases h : i ∈ S
    · simp only [Pi.inf_apply, p, levels, ite_eq_left h]
      exact inf_eq_right.mpr (by positivity)
    · simp only [Pi.inf_apply, p, levels, ite_eq_right h]
      exact inf_eq_left.mpr (by linarith [hw i])
  have hu : setProb z (p ⊔ levels S 0 b) S = setProb z (levels S j (b - j)) S := by
    apply setProb_scale hz hz
    intro i hi l hl
    simp only [Pi.sup_apply, p, levels, ite_eq_left hi, ite_eq_right hl,
      sup_eq_left.mpr (show 0 ≤ 2 * j by positivity),
      sup_eq_right.mpr (show w l + j ≤ b by linarith [hw l])]
    ring
  have hp : setProb z p S = setProb z (fun i => if i ∈ S then j else w i) S := by
    apply setProb_scale hz hz
    intro i hi l hl
    simp only [p, ite_eq_left hi, ite_eq_right hl]
    ring
  rw [hi, hu, hp, mul_comm (setProb z (fun i => if i ∈ S then 0 else w i + j) S)] at h
  exact (div_le_div_iff₀ (setProb_pos hz _ _) (setProb_pos hz _ _)).mpr h

theorem setProb_ratio_le (hz : 0 < z) (S : Finset (Fin K)) {j : ℕ} (hj : j ≤ b)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) (↑(b - j : ℕ))) :
    setProb z (w + levels S j 0) S / setProb z (w + levels S 0 j) S ≤ setRatio S b z j := by
  rw [ratio_eq hz]
  refine (move_inside hz S j (by positivity) (fun i => (hw i).1)).trans
    (move_outside hz S j b (by positivity) ?_)
  intro i
  rw [← Nat.cast_sub hj]
  exact (hw i).2

/-! ### Bounded rows and a common pair of tables -/

abbrev UtilityTable (U : Type*) (K : ℕ) := U → Fin K → Set.Icc (0 : ℝ) 1

def batchScores (X : UtilityTable U K) (B : Finset U) (i : Fin K) : ℝ :=
  ∑ u ∈ B, (X u i : ℝ)

def batchSetProb (z : ℝ) (X : UtilityTable U K) (S : Finset (Fin K)) (B : Finset U) : ℝ :=
  setProb z (batchScores X B) S

omit [Fintype U] [DecidableEq U] in
private lemma score_range (X : UtilityTable U K) (B : Finset U) (i : Fin K) :
    batchScores X B i ∈ Set.Icc (0 : ℝ) B.card := by
  refine ⟨sum_nonneg (fun u _ => (X u i).2.1), ?_⟩
  simpa [batchScores] using (sum_le_sum (s := B) (f := fun u => (X u i : ℝ)) (g := fun _ => (1 : ℝ))
    (fun u _ => (X u i).2.2))

omit [Fintype U] in
private lemma score_split (X : UtilityTable U K) {B D : Finset U} (hd : D ⊆ B) :
    batchScores X B = batchScores X D + batchScores X (B \ D) := by
  funext i
  rw [Pi.add_apply, add_comm]
  exact (sum_sdiff hd).symm

omit [Fintype U] in
private lemma shared_ratio (hz : 0 < z) (S : Finset (Fin K)) (X Y : UtilityTable U K)
    {B C D : Finset U} (hB : B.card = b) (hC : C.card = b) (hd : D ⊆ B) (he : D ⊆ C)
    (hx : ∀ u ∈ D, X u = Y u) :
    batchSetProb z X S B ≤ setRatio S b z (b - D.card) * batchSetProb z Y S C := by
  let j := b - D.card
  let w := batchScores X D
  have heq : batchScores Y D = w := by
    funext i
    exact sum_congr rfl fun u hu => by rw [hx u hu]
  have h₁ : batchSetProb z X S B ≤ setProb z (w + levels S j 0) S := by
    rw [batchSetProb, score_split X hd]
    apply setProb_mono
    · intro i hi
      simp only [Pi.add_apply, levels, ite_eq_left hi, w, add_le_add_iff_left]
      simpa only [card_sdiff_of_subset hd, hB, j] using (score_range X (B \ D) i).2
    · intro i hi
      simp only [Pi.add_apply, levels, ite_eq_right hi, w, add_le_add_iff_left]
      exact (score_range X (B \ D) i).1
  have h₂ : setProb z (w + levels S 0 j) S ≤ batchSetProb z Y S C := by
    rw [batchSetProb, score_split Y he, heq]
    apply setProb_mono
    · intro i hi
      simp only [Pi.add_apply, levels, ite_eq_left hi, add_le_add_iff_left]
      exact (score_range Y (C \ D) i).1
    · intro i hi
      simp only [Pi.add_apply, levels, ite_eq_right hi, add_le_add_iff_left]
      simpa only [card_sdiff_of_subset he, hC, j] using (score_range Y (C \ D) i).2
  have hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) (↑(b - j : ℕ)) := by
    have hle := (card_le_card hd).trans hB.le
    rw [show b - j = D.card by unfold j; omega]
    exact score_range X D
  have hh := (div_le_iff₀ (setProb_pos hz _ _)).mp (setProb_ratio_le hz S (Nat.sub_le _ _) hw)
  exact h₁.trans (hh.trans (mul_le_mul_of_nonneg_left h₂ (setRatio_pos hz S b j).le))

omit [Fintype U] in
theorem batchSet_groupBound (hz : 0 < z) (S : Finset (Fin K)) (b : ℕ)
    {X Y : UtilityTable U K} (h : ∀ u ∉ A, X u = Y u) :
    GroupBound A b (setRatio S b z) (batchSetProb z X S) (batchSetProb z Y S) := by
  intro B C hB hC _ ho
  have he : B \ A ⊆ C := ho.trans sdiff_subset
  have hs := shared_ratio hz S X Y hB hC sdiff_subset he
    (fun u hu => h u (mem_sdiff.mp hu).2)
  have hc := card_sdiff_add_card_inter B A
  rwa [show b - (B \ A).card = (B ∩ A).card by omega] at hs

def extremeTable (A : Finset U) (S : Finset (Fin K)) : UtilityTable U K :=
  fun u i => if (u ∈ A ↔ i ∈ S) then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

omit [Fintype U] in
private lemma extreme_agree (A : Finset U) (S : Finset (Fin K)) :
    ∀ u ∉ A, extremeTable A S u = extremeTable ∅ S u := by
  intro u hu
  funext i
  simp [extremeTable, hu]

omit [Fintype U] in
private lemma extreme_score (A B : Finset U) (S : Finset (Fin K)) :
    batchScores (extremeTable A S) B =
      levels S (B ∩ A).card (B.card - ((B ∩ A).card : ℝ)) := by
  have hc : ((B \ A).card : ℝ) + (B ∩ A).card = B.card := by
    exact_mod_cast card_sdiff_add_card_inter B A
  funext i
  rw [batchScores, ← sum_inter_add_sum_sdiff B A]
  have hp : ∀ u ∈ B ∩ A, (extremeTable A S u i : ℝ) = if i ∈ S then 1 else 0 := by
    intro u hu
    by_cases h : i ∈ S <;> simp [extremeTable, (mem_inter.mp hu).2, h]
  have hq : ∀ u ∈ B \ A, (extremeTable A S u i : ℝ) = if i ∈ S then 0 else 1 := by
    intro u hu
    by_cases h : i ∈ S <;> simp [extremeTable, (mem_sdiff.mp hu).2, h]
  rw [sum_congr rfl hp, sum_congr rfl hq]
  by_cases h : i ∈ S <;> simp [levels, h]
  linarith

omit [Fintype U] in
private lemma extreme_eq (hz : 0 < z) (A : Finset U) (S : Finset (Fin K))
    {B : Finset U} (hB : B.card = b) :
    batchSetProb z (extremeTable A S) S B =
      setRatio S b z (B ∩ A).card * setProb z (levels S 0 b) S := by
  rw [batchSetProb, extreme_score, hB, ratio_eq hz, div_mul_cancel₀ _ (setProb_pos hz _ _).ne']

omit [Fintype U] in
private lemma base_eq (z : ℝ) (S : Finset (Fin K)) {B : Finset U} (hB : B.card = b) :
    batchSetProb z (extremeTable ∅ S) S B = setProb z (levels S 0 b) S := by
  simp [batchSetProb, extreme_score, hB]

/-! ### Likelihoods of transcripts -/

variable {T : ℕ}

def batchAverage (b : ℕ) (P : Finset U → ℝ) : ℝ :=
  batchSum b P / (Fintype.card U).choose b

omit [DecidableEq U] in
private lemma average_pos (hb : b ≤ Fintype.card U) (h : ∀ B, 0 < P B) :
    0 < batchAverage b P := by
  apply div_pos _ (denom_pos hb)
  apply sum_pos (fun B _ => h B)
  rw [← card_pos, card_powersetCard, card_univ]
  exact Nat.choose_pos hb

private lemma average_le (hb : b ≤ Fintype.card U) (hr : ∀ j, 0 ≤ R j)
    (hm : Monotone R) (h : GroupBound A b R P Q) :
    batchAverage b P ≤ groupMean A b R * batchAverage b Q := by
  rw [batchAverage, batchAverage, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sum_le_groupMean_of_groupBound hb hr hm h) (denom_pos hb).le

private lemma average_eq (A : Finset U) (R : ℕ → ℝ) {c : ℝ}
    (hp : ∀ B : Finset U, B.card = b → P B = R (B ∩ A).card * c)
    (hq : ∀ B : Finset U, B.card = b → Q B = c) :
    batchAverage b P = groupMean A b R * batchAverage b Q := by
  have he : batchSum b P = batchSum b (fun B => R (B ∩ A).card) * c := by
    unfold batchSum
    rw [sum_mul]
    exact sum_congr rfl fun B hB => hp B (mem_powersetCard.mp hB).2
  have hf : batchSum b Q = ((Fintype.card U).choose b : ℝ) * c := by
    unfold batchSum
    rw [sum_congr rfl (g := fun _ => c) (fun B hB => hq B (mem_powersetCard.mp hB).2)]
    simp
  rw [batchAverage, batchAverage, groupMean_eq, he, hf]
  by_cases hz : ((Fintype.card U).choose b : ℝ) = 0
  · simp [hz]
  · field_simp

def transcriptMass (b : ℕ) (reuse : Bool) (F : Fin T → Finset U → ℝ) : ℝ :=
  if reuse then batchAverage b (fun B => ∏ t, F t B) else ∏ t, batchAverage b (F t)

def transcriptFactor (A : Finset U) (b T : ℕ) (reuse : Bool) (R : ℕ → ℝ) : ℝ :=
  if reuse then groupMean A b (fun j => R j ^ T) else (groupMean A b R) ^ T

variable {F G : Fin T → Finset U → ℝ}

omit [DecidableEq U] in
private lemma transcript_pos (hb : b ≤ Fintype.card U) (reuse : Bool)
    (hf : ∀ t B, 0 < F t B) : 0 < transcriptMass b reuse F := by
  unfold transcriptMass
  split
  · exact average_pos hb fun B => prod_pos fun t _ => hf t B
  · exact prod_pos fun t _ => average_pos hb (hf t)

theorem transcriptMass_le (hb : b ≤ Fintype.card U) (reuse : Bool)
    (hr : ∀ j, 0 ≤ R j) (hm : Monotone R) (hf : ∀ t B, 0 < F t B)
    (h : ∀ t, GroupBound A b R (F t) (G t)) :
    transcriptMass b reuse F ≤ transcriptFactor A b T reuse R * transcriptMass b reuse G := by
  unfold transcriptMass transcriptFactor
  split
  · apply average_le hb (fun j => pow_nonneg (hr j) T)
      (fun i _ hij => pow_le_pow_left₀ (hr i) (hm hij) T)
    intro B C hB hC ha ho
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod₀ (s := univ) (fun t _ => (hf t B).le) fun t _ => h t B C hB hC ha ho)
  · simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod₀ (s := univ) (fun t _ => (average_pos hb (hf t)).le)
        fun t _ => average_le hb hr hm (h t))

private lemma transcript_eq (A : Finset U) (reuse : Bool) (R : ℕ → ℝ) {c : ℝ}
    (hp : ∀ t (B : Finset U), B.card = b → F t B = R (B ∩ A).card * c)
    (hq : ∀ t (B : Finset U), B.card = b → G t B = c) :
    transcriptMass b reuse F = transcriptFactor A b T reuse R * transcriptMass b reuse G := by
  unfold transcriptMass transcriptFactor
  split
  · apply average_eq A (fun j => R j ^ T) (c := c ^ T)
    · intro B hB
      simp only [fun t => hp t B hB, prod_const, card_univ, Fintype.card_fin, mul_pow]
    · intro B hB
      simp only [fun t => hq t B hB, prod_const, card_univ, Fintype.card_fin]
  · simp only [fun t => average_eq A R (hp t) (hq t), prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]

abbrev TableRule (U : Type*) (K T : ℕ) :=
  ∀ t : Fin T, (Fin t.val → Finset (Fin K)) → UtilityTable U K

def FixedRule (X : TableRule U K T) : Prop :=
  ∃ W, ∀ t h, X t h = W

def pathMass (z : ℝ) (X : TableRule U K T) (s : Fin T → Finset (Fin K))
    (t : Fin T) : Finset U → ℝ :=
  batchSetProb z (X t (fun i => s ⟨i.val, i.isLt.trans t.isLt⟩)) (s t)

def setLogLosses (A : Finset U) (b : ℕ) (S : Finset (Fin K)) (z : ℝ) (T : ℕ)
    (fixed reuse : Bool) : Set ℝ :=
  {r | ∃ (X Y : TableRule U K T) (s : Fin T → Finset (Fin K)),
    (fixed = true → FixedRule X ∧ FixedRule Y) ∧
    (∀ t h u, u ∉ A → X t h u = Y t h u) ∧ (∀ t, (s t).card = S.card) ∧
    r = Real.log (transcriptMass b reuse (pathMass z X s) /
      transcriptMass b reuse (pathMass z Y s))}

theorem setLogLosses_isGreatest (A : Finset U) (hb : b ≤ Fintype.card U)
    (hz : 0 < z) (hs : S.Nonempty) (hc : S.card < K) (T : ℕ) (fixed reuse : Bool) :
    IsGreatest (setLogLosses A b S z T fixed reuse)
      (Real.log (transcriptFactor A b T reuse (setRatio S b z))) := by
  constructor
  · let X : TableRule U K T := fun _ _ => extremeTable A S
    let Y : TableRule U K T := fun _ _ => extremeTable ∅ S
    let s := fun _ : Fin T => S
    refine ⟨X, Y, s, fun _ => ⟨⟨extremeTable A S, fun _ _ => rfl⟩,
      ⟨extremeTable ∅ S, fun _ _ => rfl⟩⟩, fun _ _ => extreme_agree A S, fun _ => rfl, ?_⟩
    have he := transcript_eq (F := pathMass z X s) (G := pathMass z Y s)
      (b := b) A reuse (setRatio S b z) (c := setProb z (levels S 0 b) S)
      (fun _ _ hB => extreme_eq hz A S hB) (fun _ _ hB => base_eq z S hB)
    have hp : 0 < transcriptMass b reuse (pathMass z Y s) :=
      transcript_pos hb reuse (fun _ _ => setProb_pos hz _ _)
    rw [he, mul_div_cancel_right₀ _ hp.ne']
  · rintro _ ⟨X, Y, s, _, h, hs', rfl⟩
    have hp : ∀ t B, 0 < pathMass z X s t B := fun _ _ => setProb_pos hz _ _
    have hq : 0 < transcriptMass b reuse (pathMass z Y s) :=
      transcript_pos hb reuse (fun _ _ => setProb_pos hz _ _)
    apply Real.log_le_log (div_pos (transcript_pos hb reuse hp) hq)
    apply (div_le_iff₀ hq).mpr
    refine transcriptMass_le hb reuse (fun j => (setRatio_pos hz S b j).le)
      (setRatio_strictMono hz hs hc b).monotone hp ?_
    intro t
    rw [← setRatio_congr (hs' t)]
    exact batchSet_groupBound hz (s t) b (h t (fun i => s ⟨i.val, i.isLt.trans t.isLt⟩))

theorem oneRound_isGreatest (A : Finset U) (hb : b ≤ Fintype.card U)
    (hz : 0 < z) (hs : S.Nonempty) (hc : S.card < K) :
    IsGreatest (setLogLosses A b S z 1 true false) (Real.log (groupMean A b (setRatio S b z))) := by
  simpa [transcriptFactor] using setLogLosses_isGreatest A hb hz hs hc 1 true false

theorem fresh_isGreatest (A : Finset U) (hb : b ≤ Fintype.card U)
    (hz : 0 < z) (hs : S.Nonempty) (hc : S.card < K) (T : ℕ) (fixed : Bool) :
    IsGreatest (setLogLosses A b S z T fixed false)
      (T * Real.log (groupMean A b (setRatio S b z))) := by
  simpa [transcriptFactor, Real.log_pow] using setLogLosses_isGreatest A hb hz hs hc T fixed false

theorem reused_isGreatest (A : Finset U) (hb : b ≤ Fintype.card U)
    (hz : 0 < z) (hs : S.Nonempty) (hc : S.card < K) (T : ℕ) (fixed : Bool) :
    IsGreatest (setLogLosses A b S z T fixed true)
      (Real.log (groupMean A b (fun j => setRatio S b z j ^ T))) := by
  exact setLogLosses_isGreatest A hb hz hs hc T fixed true

private lemma counts_vary (ha : A.Nonempty) (hk : A.card < Fintype.card U)
    (hb₀ : 0 < b) (hb : b < Fintype.card U) :
    ∃ B C : Finset U, B.card = b ∧ C.card = b ∧ (B ∩ A).card ≠ (C ∩ A).card := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨u, hu, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset U).card by simpa using hk)
  have hne : a ≠ u := by rintro rfl; contradiction
  have hs : b - 1 ≤ (((univ : Finset U).erase a).erase u).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hu⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    omega
  obtain ⟨D, hd, hc⟩ := exists_subset_card_eq hs
  have had : a ∉ D := fun h => (mem_erase.mp (mem_erase.mp (hd h)).2).1 rfl
  have hud : u ∉ D := fun h => (mem_erase.mp (hd h)).1 rfl
  refine ⟨insert a D, insert u D, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem had, hc, Nat.sub_add_cancel hb₀]
  · rw [card_insert_of_notMem hud, hc, Nat.sub_add_cancel hb₀]
  · have h₁ : insert a D ∩ A = insert a (D ∩ A) := by ext; grind
    have h₂ : insert u D ∩ A = D ∩ A := by ext; grind
    rw [h₁, h₂, card_insert_of_notMem (by simp [had])]
    omega

theorem fresh_lt_reused (ha : A.Nonempty) (hk : A.card < Fintype.card U)
    (hb₀ : 0 < b) (hb : b < Fintype.card U) (hz : 0 < z)
    (hs : S.Nonempty) (hc : S.card < K) (ht : 2 ≤ T) :
    T * Real.log (groupMean A b (setRatio S b z)) <
      Real.log (groupMean A b (fun j => setRatio S b z j ^ T)) := by
  have hp : 0 < groupMean A b (setRatio S b z) := by
    rw [groupMean_eq]
    exact average_pos hb.le fun _ => setRatio_pos hz _ _ _
  rw [← Real.log_pow]
  exact Real.log_lt_log (pow_pos hp _) (groupMean_pow_lt hb.le
    (fun j => (setRatio_pos hz S b j).le) (setRatio_strictMono hz hs hc b) ht
    (counts_vary ha hk hb₀ hb))

/-! ### Two score levels under the finite Gumbel law -/

def gumbelSetH (S : Finset (Fin K)) (d : ℝ) : ℝ :=
  ∑ J : Fin S.card → S, gumbelTopK (levels S d 0) (fun l => (J l).val)

private lemma remaining_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Fin m → ι) (l : Fin m) :
    remaining ∅ J l = univ \ (Iio l).image J := by
  ext i
  simp [remaining]

private lemma gumbel_denom (S : Finset (Fin K)) (d : ℝ) {J : Fin S.card → S}
    (hJ : Function.Injective J) (l : Fin S.card) :
    ∑ i ∈ remaining ∅ (fun r => (J r).val) l, Real.exp (levels S d 0 i) =
      (↑(S.card - l.val : ℕ) : ℝ) * Real.exp d + ↑(K - S.card : ℕ) := by
  let D := (Iio l).image fun r => (J r).val
  have hd : D ⊆ S := by
    intro i hi
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    exact (J r).property
  have hc : D.card = l.val := by
    have hinj : Function.Injective (fun r => (J r).val) := Subtype.val_injective.comp hJ
    unfold D
    rw [card_image_of_injective _ hinj, Fin.card_Iio]
  have he : univ \ D = (S \ D) ∪ Sᶜ := by
    ext i
    simp only [mem_sdiff, mem_univ, mem_union, mem_compl]
    have h : i ∈ D → i ∈ S := fun hi => hd hi
    tauto
  have hdis : Disjoint (S \ D) Sᶜ :=
    disjoint_left.mpr fun _ h g => (mem_compl.mp g) (mem_sdiff.mp h).1
  rw [remaining_eq, he, sum_union hdis]
  rw [sum_congr rfl (g := fun _ => Real.exp d) (fun i hi => by
    simp [levels, (mem_sdiff.mp hi).1]), sum_congr (s₁ := Sᶜ) rfl (g := fun _ => (1 : ℝ))
      (fun i hi => by simp [levels, mem_compl.mp hi])]
  simp [card_sdiff_of_subset hd, hc, card_compl]

theorem gumbelSetH_eq (S : Finset (Fin K)) (d : ℝ) :
    gumbelSetH S d = ∏ l : Fin S.card, (↑(S.card - l.val : ℕ) : ℝ) /
      (↑(S.card - l.val : ℕ) + ↑(K - S.card : ℕ) * Real.exp (-d)) := by
  have he := sum_gumbelTopK (fun _ : S => (0 : ℝ))
    (k := S.card) (by simp)
  unfold gumbelSetH
  conv_rhs => rw [← mul_one (∏ l : Fin S.card, (↑(S.card - l.val : ℕ) : ℝ) /
    (↑(S.card - l.val : ℕ) + ↑(K - S.card : ℕ) * Real.exp (-d))), ← he, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  by_cases hJ : Function.Injective J
  · have hJ' : Function.Injective (fun r => (J r).val) := Subtype.val_injective.comp hJ
    rw [gumbelTopK_eq_prod _ hJ', gumbelTopK_eq_prod _ hJ, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    have hpos : 0 < (↑(S.card - l.val : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt l.isLt
    rw [gumbel_denom S d hJ, remaining_eq]
    simp only [levels, ite_eq_left (J l).property, Real.exp_zero, sum_const, nsmul_eq_mul,
      mul_one, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hJ,
      card_univ, Fintype.card_coe, Fin.card_Iio, Real.exp_neg]
    field_simp
  · have hJ' : ¬Function.Injective (fun r => (J r).val) :=
      fun hi => hJ (fun _ _ h => hi (congrArg Subtype.val h))
    rw [gumbelTopK_eq_zero _ hJ', gumbelTopK_eq_zero _ hJ, mul_zero]

end

end DPLean.FixedBatchGroup
