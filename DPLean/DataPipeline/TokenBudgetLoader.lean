import DPLean.Core.Sensitivity
import DPLean.Core.GaussianTight
import Mathlib.Algebra.Order.Floor.Div

/-!
# Sensitivity of a batch of clipped gradients under a token budget

## Modelling choices (not in Lean as claims about software)

| Choice | Meaning |
| --- | --- |
| Records | A finite list with repetitions. Each occurrence has a natural length in `[ℓ, L]` and a fixed gradient in a real normed space `E`. |
| Adjacency | `TokenAdj` adds one record at any position or reverses this change. The order is fixed and public. The common records keep their order. |
| Sampling | None. One processing step uses the given list. |
| Observer | The sensitivity calculation concerns the sum of the individually clipped gradients before noise. In `sorted_gdp` the observer sees the entire noisy vector of batch sums. |
| Construction | `tokenPrefix` stops at the earliest overflow. `tokenSkip` continues past it. `batchSums` cuts an already sorted list into blocks of a fixed number of records and a final block. |

## Token budgets

Write `K = L ⌈/⌉ ℓ` for ceiling division. For any natural budget `W`, any finite
list and `0 < ℓ ≤ L`, `token_displacement` bounds the number of old records lost
by `K` when the insertion is taken, and by `K - 1` otherwise. The count holds
for any type of gradients. The record bounds are fields of `TokenRow`.

For any real normed space and clip radius `C ≥ 0`, `token_sens` gives the bound
`(1 + K) C`. If `W ≥ L`, `ℓ` divides `W` and the space is nontrivial,
`token_isGreatest` shows that the sensitivity is `(1 + K) C`. A full list of
records of length `ℓ` with gradient `v` of norm `C` attains it after insertion
of a leading record of length `L` with gradient `-v`. With equal positive
lengths, `uniform_token_sens` gives the upper bound `2 C` for every budget.
A rule that takes the first `B` records is the case in which every size is 1
and the budget is `B`. So for one batch a fixed record count avoids the factor
that depends on the ratio of lengths.

The proof compares two budgets at the same position. When only the larger
budget can take a record, it has less than `L` left after taking it. Fewer
than `K` further records can fit. If the insertion itself stops the loader,
the old budget at that position is already less than `L`.

For the same ranges of lengths, budget and clip radius, `skip_sens` gives the
upper bound `2 K C` for the rule that continues. This bound is not attained in
general. For `ℓ = 2`, `L = 3` and `W = 3` a batch has at most one record, so the
change is at most `2 C`, and the bound is `4 C` (not in Lean).
At a disagreement both remaining budgets
are below `L` after processing the record. Each side contributes at most
`K C` including its unmatched record. For `ℓ = 3`, `L = 6` and `W = 10`,
`skip_isGreatest` gives sensitivity `4 C` in every nontrivial real normed space.

## Sorted batches

`SortedAdj` takes a nondecreasing list of lengths, allowing ties, and an
insertion at an index below `B` counting from zero. The shorter list has
`n B + r` records. For natural `ℓ ≤ L`, `n ≥ 0` and `0 ≤ r < B`, there are
`n + 1` output coordinates, including the last one even when `r = 0`.
For `C ≥ 0` and any nontrivial real normed space, `sorted_isGreatest` gives
sensitivity `√(4 n + 1) C` in the Euclidean product norm. The upper bound
uses only the order of the list, not that it is sorted. An insertion after the
first block is outside `SortedAdj`; it leaves the earlier blocks unchanged.
Each full block passes one record to the next block. Its sum changes by at
most `2 C`.
The last block gains one record, contributing at most `C`. Equal lengths
and alternating opposite gradients at the boundaries attain both bounds.

For the same lists in a nontrivial finite dimensional real inner product
space with its Borel sets, `C > 0` and `σ > 0`, `sorted_gdp` gives
`√(4 n + 1) / σ` GDP for isotropic Gaussian noise of standard deviation
`σ C` on the output vector. The attaining pair requires this parameter
even in one direction, by the Gaussian mechanism lower bound.

## Limits and prior work (not in Lean)

There is no claim of attainment for other prefix budgets or a general
attainment formula for skipping. For `W < L` the prefix bound is not attained
if `C > 0`: the old batch has at most `K - 1` records, so the change is at most
`K C` (not in Lean).
The two token budget rules select one batch from the front of the list. If a
loader cuts the whole list into successive batches, the bound does not apply to
the later batches: they can lose and gain records at both ends, and the number
of batches can change. `DPLean.DataPipeline.SuccessiveTokenBatches` bounds the
change of the vector of the first `T` batch sums, for a fixed public `T`. The
bound is exact for lengths in `[1, L]` with `1 ≤ L ≤ W` in a nontrivial space.
The cost of a batch is the sum of the lengths. A cost
that counts padding, the longest length times the number of records, is a
different rule.
The sorted result assumes a fixed number
of outputs. It does not cover adding another batch or updating gradients
between batches. No printed guarantee or particular program is tested.

The results are partly known. We did not find the bounded length formulas
or the sorted vector formula. All of them follow easily: the prefix count from
the remaining budget argument, the sorted value from one passed record for each
full block.
*Average sensitivity of the Knapsack Problem* (arXiv 2405.13343) studies the
greedy prefix when one item is deleted, on average over the deleted item. It
shows that many items can change.
*Tighter Privacy Analysis for Truncated Poisson Sampling* (arXiv 2508.15089)
and *Counting on Dummies* (arXiv 2610.42139) explain that a new record can
displace another one if a batch is truncated to a number of records. The sum
then changes by two gradients. This is the value `2 C` here.
*Utility-Preserving Differentially Private Data Releases Via Individual Ranking
Microaggregation* (arXiv 1512.02897) treats sorted groups of a fixed size. One
replaced value can move one boundary value through each group between the old
and the new position. It bounds the sum of the changes of the group means, not
a vector of clipped sums. The privacy calculation follows easily from the
sensitivity and *Gaussian Differential Privacy* (arXiv 1905.02383).
-/

namespace DPLean.TokenBudgetLoader

variable {ℓ L W : ℕ} {E : Type*}

/-- A token count in the permitted range and the gradient before clipping. -/
structure TokenRow (ℓ L : ℕ) (E : Type*) where
  size : ℕ
  bounds : ℓ ≤ size ∧ size ≤ L
  grad : E

/-- Stop at the earliest record that exceeds the remaining budget. -/
def tokenPrefix : ℕ → List (TokenRow ℓ L E) → List (TokenRow ℓ L E)
  | _, [] => []
  | w, x :: xs => if x.size ≤ w then x :: tokenPrefix (w - x.size) xs else []

private theorem prefix_replicate (x : TokenRow ℓ L E) (n : ℕ) :
    tokenPrefix (x.size * n) (List.replicate n x) = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.mul_succ, tokenPrefix, ite_eq_left (by omega),
      Nat.add_sub_cancel, ih]

private theorem prefix_cost (w : ℕ) (xs : List (TokenRow ℓ L E)) :
    ℓ * (tokenPrefix w xs).length ≤ w := by
  induction xs generalizing w with
  | nil => simp [tokenPrefix]
  | cons x xs ih =>
    rw [tokenPrefix]
    split
    · rw [List.length_cons, Nat.mul_succ]
      have := ih (w - x.size)
      have := x.bounds.1
      omega
    · simp

private theorem short_prefix (hℓ : 0 < ℓ) (hw : W < L) (xs : List (TokenRow ℓ L E)) :
    (tokenPrefix W xs).length < L ⌈/⌉ ℓ := by
  rw [← not_le, ceilDiv_le_iff_le_mul hℓ]
  exact not_le.mpr ((prefix_cost W xs).trans_lt hw)

private theorem prefix_gap (hℓ : 0 < ℓ) {a b : ℕ} (hab : a ≤ b) (hg : b ≤ a + L)
    (xs : List (TokenRow ℓ L E)) :
    ∃ u, tokenPrefix b xs = tokenPrefix a xs ++ u ∧ u.length ≤ L ⌈/⌉ ℓ := by
  induction xs generalizing a b with
  | nil => exact ⟨[], rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    rw [tokenPrefix, tokenPrefix]
    by_cases h : x.size ≤ a
    · rw [ite_eq_left h, ite_eq_left (h.trans hab)]
      obtain ⟨u, hu, hlen⟩ := ih (a := a - x.size) (b := b - x.size) (by omega) (by omega)
      exact ⟨u, by rw [hu, List.cons_append], hlen⟩
    rw [ite_eq_right h]
    split
    · refine ⟨_, rfl, ?_⟩
      rw [List.length_cons]
      exact short_prefix hℓ (by omega) xs
    · exact ⟨[], rfl, Nat.zero_le _⟩

/-- Insert at the cut after `p`. If the insertion is reached and fits, `u` is the old
suffix lost after the common part `t`. Otherwise only an old suffix can be lost. -/
theorem token_displacement (hℓ : 0 < ℓ) (W : ℕ) (p q : List (TokenRow ℓ L E))
    (z : TokenRow ℓ L E) :
    if p.length < (tokenPrefix W (p ++ z :: q)).length then
      ∃ t u, tokenPrefix W (p ++ q) = p ++ t ++ u ∧
        tokenPrefix W (p ++ z :: q) = p ++ z :: t ∧ u.length ≤ L ⌈/⌉ ℓ
    else
      ∃ u, tokenPrefix W (p ++ q) = tokenPrefix W (p ++ z :: q) ++ u ∧
        u.length ≤ L ⌈/⌉ ℓ - 1 := by
  induction p generalizing W with
  | nil =>
    simp only [List.nil_append, List.length_nil, tokenPrefix]
    by_cases hz : z.size ≤ W
    · rw [ite_eq_left hz, ite_eq_left (by simp)]
      have := z.bounds.2
      obtain ⟨u, hu, hlen⟩ := prefix_gap hℓ (a := W - z.size) (b := W)
        (by omega) (by omega) q
      exact ⟨_, u, hu, rfl, hlen⟩
    · rw [ite_eq_right hz, ite_eq_right (by simp)]
      have := short_prefix hℓ ((lt_of_not_ge hz).trans_le z.bounds.2) q
      exact ⟨_, rfl, by omega⟩
  | cons x p ih =>
    simp only [List.cons_append, tokenPrefix]
    by_cases hx : x.size ≤ W
    · simp only [ite_eq_left hx, List.length_cons, Nat.succ_lt_succ_iff, List.cons.injEq,
        List.cons_append, true_and]
      exact ih (W - x.size)
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (by simp)]
      exact ⟨[], rfl, Nat.zero_le _⟩

/-- Addition or removal of a single occurrence at any cut, preserving order. -/
def TokenAdj (ℓ L : ℕ) (xs ys : List (TokenRow ℓ L E)) : Prop :=
  ∃ (p q : List (TokenRow ℓ L E)) (z : TokenRow ℓ L E),
    (xs = p ++ q ∧ ys = p ++ z :: q) ∨ (ys = p ++ q ∧ xs = p ++ z :: q)

/-- All distances between query values on adjacent lists. -/
def loaderDistances {D V : Type*} [PseudoMetricSpace V] (adj : D → D → Prop) (f : D → V) :
    Set ℝ := {d | ∃ a b, adj a b ∧ dist (f a) (f b) = d}

section Sums

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

/-- Each occurrence contributes its own clipped gradient, including repeated values. -/
noncomputable def rowSum (C : ℝ) (xs : List (TokenRow ℓ L E)) : E :=
  (xs.map fun x => clip C x.grad).sum

private theorem rowSum_append (C : ℝ) (xs ys : List (TokenRow ℓ L E)) :
    rowSum C (xs ++ ys) = rowSum C xs + rowSum C ys := by
  simp [rowSum]

private theorem rowSum_cons (C : ℝ) (x : TokenRow ℓ L E) (xs : List (TokenRow ℓ L E)) :
    rowSum C (x :: xs) = clip C x.grad + rowSum C xs := by
  simp [rowSum]

private theorem rowSum_bound (hC : 0 ≤ C) (xs : List (TokenRow ℓ L E)) :
    ‖rowSum C xs‖ ≤ xs.length * C := by
  induction xs with
  | nil => simp [rowSum]
  | cons x xs ih =>
    rw [rowSum_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm _ C]
    exact (norm_add_le _ _).trans (add_le_add (norm_clip_le hC _) ih)

private theorem prefix_change (hℓ : 0 < ℓ) (W : ℕ) (hC : 0 ≤ C)
    (p q : List (TokenRow ℓ L E)) (z : TokenRow ℓ L E) :
    dist (rowSum C (tokenPrefix W (p ++ q))) (rowSum C (tokenPrefix W (p ++ z :: q))) ≤
      (1 + ↑(L ⌈/⌉ ℓ)) * C := by
  have h := token_displacement hℓ W p q z
  split at h
  · obtain ⟨t, u, hold, hadd, hu⟩ := h
    rw [hold, hadd, rowSum_append, rowSum_append, rowSum_append, rowSum_cons, dist_eq_norm,
      show rowSum C p + rowSum C t + rowSum C u - (rowSum C p + (clip C z.grad + rowSum C t)) =
        rowSum C u - clip C z.grad by abel]
    refine (norm_sub_le _ _).trans ((add_le_add (rowSum_bound hC u) (norm_clip_le hC _)).trans ?_)
    rw [add_mul, one_mul, add_comm C]
    gcongr
  · obtain ⟨u, hold, hu⟩ := h
    rw [hold, rowSum_append, dist_comm, dist_self_add_right]
    refine (rowSum_bound hC u).trans (mul_le_mul_of_nonneg_right ?_ hC)
    exact (Nat.cast_le.mpr (show u.length ≤ L ⌈/⌉ ℓ by omega)).trans (le_add_of_nonneg_left zero_le_one)

/-- The upper bound also holds for budgets smaller than `L`. -/
theorem token_sens (hℓ : 0 < ℓ) (W : ℕ) (hC : 0 ≤ C) :
    Sens (TokenAdj (E := E) ℓ L) ((1 + ↑(L ⌈/⌉ ℓ)) * C) (rowSum C ∘ tokenPrefix W) := by
  rintro _ _ ⟨p, q, z, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact prefix_change hℓ W hC p q z
  · rw [dist_comm]
    exact prefix_change hℓ W hC p q z

/-- A uniform positive length gives the replacement bound for every budget. -/
theorem uniform_token_sens (hℓ : 0 < ℓ) (W : ℕ) (hC : 0 ≤ C) :
    Sens (TokenAdj (E := E) ℓ ℓ) (2 * C) (rowSum C ∘ tokenPrefix W) := by
  have h : ℓ ⌈/⌉ ℓ ≤ 1 := (ceilDiv_le_iff_le_mul hℓ).2 (by simp)
  refine (token_sens hℓ W hC).mono (mul_le_mul_of_nonneg_right ?_ hC)
  have h' : (↑(ℓ ⌈/⌉ ℓ) : ℝ) ≤ 1 := by exact_mod_cast h
  linarith

/-- For a budget of at least `L` that is divisible by `ℓ`, the full change is attained
by inserting a record of length `L` before a list of records of length `ℓ`. -/
theorem token_isGreatest [Nontrivial E] (hℓ : 0 < ℓ) (hL : ℓ ≤ L)
    (hW : L ≤ W) (hd : ℓ ∣ W) (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (TokenAdj (E := E) ℓ L) (rowSum C ∘ tokenPrefix W))
      ((1 + ↑(L ⌈/⌉ ℓ)) * C) := by
  refine ⟨?_, ?_⟩
  swap
  · rintro _ ⟨a, b, hab, rfl⟩
    exact token_sens hℓ W hC hab
  obtain ⟨j, rfl⟩ := hd
  obtain ⟨v, hv⟩ := exists_norm_eq E hC
  let x : TokenRow ℓ L E := ⟨ℓ, ⟨le_rfl, hL⟩, v⟩
  let z : TokenRow ℓ L E := ⟨L, ⟨hL, le_rfl⟩, -v⟩
  let xs := List.replicate j x
  let t := tokenPrefix (ℓ * j - L) xs
  have full : tokenPrefix (ℓ * j) xs = xs := prefix_replicate x j
  obtain ⟨u, hu, hlen⟩ := prefix_gap hℓ (a := ℓ * j - L) (b := ℓ * j)
    (by omega) (by omega) xs
  rw [full] at hu
  change xs = t ++ u at hu
  have hj : j = t.length + u.length := by
    simpa [xs] using congrArg List.length hu
  have he : u.length = L ⌈/⌉ ℓ := by
    refine hlen.antisymm ((ceilDiv_le_iff_le_mul hℓ).2 ?_)
    have ht : ℓ * t.length ≤ ℓ * j - L := prefix_cost _ _
    have hsum := congrArg (ℓ * ·) hj
    rw [Nat.mul_add] at hsum
    omega
  have rep : u = List.replicate (L ⌈/⌉ ℓ) x := by
    refine List.eq_replicate_iff.mpr ⟨he, fun y hy => ?_⟩
    have hy' : y ∈ xs := by rw [hu]; exact List.mem_append_right _ hy
    exact List.eq_of_mem_replicate hy'
  refine ⟨xs, z :: xs, ⟨[], xs, z, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  have added : tokenPrefix (ℓ * j) (z :: xs) = z :: t := by
    rw [tokenPrefix, ite_eq_left (show z.size ≤ ℓ * j from hW)]
  have huSum : rowSum C u = (↑(L ⌈/⌉ ℓ) : ℝ) • v := by
    rw [rep, rowSum, List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]
    exact congrArg ((L ⌈/⌉ ℓ) • ·) (clip_of_norm_le hv.le)
  simp only [Function.comp_apply, full, added]
  rw [hu, rowSum_append, rowSum_cons, huSum, show z.grad = -v from rfl,
    clip_of_norm_le (show ‖-v‖ ≤ C by rw [norm_neg, hv]), dist_eq_norm,
    show rowSum C t + (↑(L ⌈/⌉ ℓ) : ℝ) • v - (-v + rowSum C t) =
      (1 + (↑(L ⌈/⌉ ℓ) : ℝ)) • v by rw [add_smul, one_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by positivity), hv]

end Sums

section Batches

variable {B n r : ℕ}

/-- The longer list is sorted by length. Removing the insertion preserves the order
of all other occurrences. There are `n` full batches and `r` further records before
insertion. The insertion position has index less than `B`, counting from zero. -/
def SortedAdj (ℓ L B n r : ℕ) (xs ys : List (TokenRow ℓ L E)) : Prop :=
  ∃ (p q : List (TokenRow ℓ L E)) (z : TokenRow ℓ L E),
    p.length < B ∧ (p ++ q).length = n * B + r ∧
    (p ++ z :: q).Pairwise (fun a b => a.size ≤ b.size) ∧
    ((xs = p ++ q ∧ ys = p ++ z :: q) ∨ (ys = p ++ q ∧ xs = p ++ z :: q))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

/-- Take `n` successive blocks of `B` records and put the remaining sum in the last
coordinate. The vector carries the Euclidean product norm. -/
noncomputable def batchSums (B : ℕ) (C : ℝ) :
    (n : ℕ) → List (TokenRow ℓ L E) → PiLp 2 (fun _ : Fin (n + 1) => E)
  | 0, xs => WithLp.toLp 2 fun _ => rowSum C xs
  | n + 1, xs => WithLp.toLp 2 (Fin.cons (rowSum C (xs.take B))
      (batchSums B C n (xs.drop B)).ofLp)

private theorem last_batch_dist (B : ℕ) (C : ℝ) (p q : List (TokenRow ℓ L E))
    (z : TokenRow ℓ L E) :
    dist (batchSums B C 0 (p ++ q)) (batchSums B C 0 (p ++ z :: q)) ^ 2 =
      ‖clip C z.grad‖ ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_one]
  change dist (rowSum C (p ++ q)) (rowSum C (p ++ z :: q)) ^ 2 = _
  rw [rowSum_append, rowSum_append, rowSum_cons, dist_add_left, dist_eq_norm,
    show rowSum C q - (clip C z.grad + rowSum C q) = -clip C z.grad by abel, norm_neg]

private theorem full_batch_dist (n : ℕ) (C : ℝ) (a b s t : List (TokenRow ℓ L E))
    (ha : a.length = B) (hb : b.length = B) :
    dist (batchSums B C (n + 1) (a ++ s)) (batchSums B C (n + 1) (b ++ t)) ^ 2 =
      dist (rowSum C a) (rowSum C b) ^ 2 +
      dist (batchSums B C n s) (batchSums B C n t) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_succ, PiLp.dist_sq_eq_of_L2]
  have ta : (a ++ s).take B = a := ha ▸ List.take_left
  have tb : (b ++ t).take B = b := hb ▸ List.take_left
  have da : (a ++ s).drop B = s := ha ▸ List.drop_left
  have db : (b ++ t).drop B = t := hb ▸ List.drop_left
  simp only [batchSums, ta, tb, da, db, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ]

private theorem boundary_dist (n : ℕ) (C : ℝ) (p q s : List (TokenRow ℓ L E))
    (z x : TokenRow ℓ L E) (h : p.length + q.length + 1 = B) :
    dist (batchSums B C (n + 1) (p ++ (q ++ x :: s)))
      (batchSums B C (n + 1) (p ++ z :: (q ++ x :: s))) ^ 2 =
    ‖clip C x.grad - clip C z.grad‖ ^ 2 +
      dist (batchSums B C n s) (batchSums B C n (x :: s)) ^ 2 := by
  have ha : (p ++ q ++ [x]).length = B := by simp [← Nat.add_assoc, h]
  have hb : (p ++ z :: q).length = B := by simp [← Nat.add_assoc, h]
  have cut := full_batch_dist n C _ _ s (x :: s) ha hb
  rw [rowSum_append, rowSum_append, rowSum_append, rowSum_cons, rowSum_cons,
    show rowSum C ([] : List (TokenRow ℓ L E)) = 0 from rfl, add_zero, dist_eq_norm
      (rowSum C p + rowSum C q + clip C x.grad),
    show rowSum C p + rowSum C q + clip C x.grad - (rowSum C p + (clip C z.grad + rowSum C q)) =
      clip C x.grad - clip C z.grad by abel] at cut
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using cut

private theorem batches_bound_sq (hC : 0 ≤ C) (p q : List (TokenRow ℓ L E))
    (z : TokenRow ℓ L E) (hp : p.length < B) (hlen : (p ++ q).length = n * B + r) :
    dist (batchSums B C n (p ++ q)) (batchSums B C n (p ++ z :: q)) ^ 2 ≤
      (4 * (n : ℝ) + 1) * C ^ 2 := by
  induction n generalizing p q z with
  | zero =>
    rw [last_batch_dist]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_clip_le hC z.grad) 2
  | succ n ih =>
    rw [List.length_append, Nat.succ_mul] at hlen
    let k := B - (p.length + 1)
    have hk : k < q.length := by unfold k; omega
    have ht : p.length + (q.take k).length + 1 = B := by
      rw [List.length_take, min_eq_left hk.le]
      unfold k
      omega
    have hd : (q.drop k).length = n * B + r + 1 := by
      rw [List.length_drop]
      unfold k
      omega
    cases he : q.drop k with
    | nil => simp [he] at hd
    | cons x s =>
      rw [he, List.length_cons, Nat.succ.injEq] at hd
      have hq : q = q.take k ++ x :: s := by rw [← he, List.take_append_drop]
      rw [hq, boundary_dist n C _ _ _ _ _ ht]
      have tail := ih [] s x (by simp; omega) (by simpa using hd)
      rw [List.nil_append, List.nil_append] at tail
      have head := pow_le_pow_left₀ (norm_nonneg _)
        (norm_clip_sub_clip_le_two hC x.grad z.grad) 2
      refine (add_le_add head tail).trans ?_
      push_cast
      exact le_of_eq (by ring)

private theorem batch_example (hr : r < B) (n : ℕ) (z : TokenRow ℓ L E) (hz : ‖z.grad‖ = C) :
    ∃ xs : List (TokenRow ℓ L E), xs.length = n * B + r ∧
      (∀ y ∈ xs, y.size = z.size) ∧
      dist (batchSums B C n xs) (batchSums B C n (z :: xs)) ^ 2 =
        (4 * (n : ℝ) + 1) * C ^ 2 := by
  induction n generalizing z with
  | zero =>
    let xs := List.replicate r {z with grad := (0 : E)}
    refine ⟨xs, by simp [xs], ?_, ?_⟩
    · intro y hy
      rw [List.eq_of_mem_replicate hy]
    · simpa only [List.nil_append, clip_of_norm_le hz.le, hz, Nat.cast_zero, mul_zero,
        zero_add, one_mul] using last_batch_dist B C [] xs z
  | succ n ih =>
    let x := {z with grad := -z.grad}
    have hx : ‖x.grad‖ = C := (norm_neg z.grad).trans hz
    obtain ⟨s, hs, hsizes, hd⟩ := ih x hx
    let q := List.replicate (B - 1) {z with grad := (0 : E)}
    have hq : q.length = B - 1 := List.length_replicate
    refine ⟨q ++ x :: s, ?_, ?_, ?_⟩
    · rw [List.length_append, hq, List.length_cons, hs, Nat.succ_mul]
      omega
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rw [List.eq_of_mem_replicate hy]
      · rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact hsizes y hy
    · have step := boundary_dist (B := B) n C [] q s z x (by rw [List.length_nil, hq]; omega)
      simp only [List.nil_append, hd, clip_of_norm_le hx.le, clip_of_norm_le hz.le] at step
      have htwo : ‖x.grad - z.grad‖ = 2 * C := by
        rw [show x.grad - z.grad = -((2 : ℝ) • z.grad) by
              rw [two_smul, neg_add, sub_eq_add_neg],
          norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hz]
      rw [step, htwo]
      push_cast
      ring

/-- For `n` full blocks and a last block of `r < B` records, the vector bound is
attained for every positive block size. All token counts in the example coincide. -/
theorem sorted_isGreatest [Nontrivial E] (hL : ℓ ≤ L) (hr : r < B) (n : ℕ) (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (SortedAdj (E := E) ℓ L B n r) (batchSums B C n))
      (Real.sqrt (4 * n + 1) * C) := by
  have hs : (Real.sqrt (4 * n + 1) * C) ^ 2 = (4 * (n : ℝ) + 1) * C ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E hC
    let z : TokenRow ℓ L E := ⟨ℓ, ⟨le_rfl, hL⟩, v⟩
    obtain ⟨xs, hlen, huniform, hd⟩ := batch_example hr n z hv
    have he : ∀ y ∈ z :: xs, y.size = z.size := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact huniform y hy
    refine ⟨xs, z :: xs, ⟨[], xs, z, by simp; omega, hlen, ?_, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    · exact List.pairwise_of_forall_mem_list fun a ha b hb => (he a ha).trans (he b hb).symm |>.le
    · exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp (hd.trans hs.symm)
  · rintro _ ⟨a, b, ⟨p, q, z, hp, hlen, _, h⟩, rfl⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact batches_bound_sq hC p q z hp hlen
    · rw [dist_comm]
      exact batches_bound_sq hC p q z hp hlen

end Batches

section Gaussian

variable {B r : ℕ} {C σ : ℝ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Isotropic Gaussian noise on the vector of sums, with standard deviation `σ * C`. -/
noncomputable def batchRelease (B n : ℕ) (hC : 0 < C) (hσ : 0 < σ) :=
  (ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin (n + 1) => E)) (σ * C))
    (σ * C) (mul_pos hσ hC) (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech
      (batchSums (ℓ := ℓ) (L := L) B C n)

/-- GDP holds on every sorted adjacent pair. One such pair requires the stated
parameter even in a single direction. Both the clip radius and noise multiplier are positive. -/
theorem sorted_gdp [Nontrivial E] (hL : ℓ ≤ L) (hr : r < B) (n : ℕ)
    (hC : 0 < C) (hσ : 0 < σ) :
    let M := batchRelease (ℓ := ℓ) (L := L) (E := E) B n hC hσ
    DP (SortedAdj ℓ L B n r) (Curve.gdp (Real.sqrt (4 * n + 1) / σ)) M ∧
    ∃ a b, SortedAdj ℓ L B n r a b ∧ ∀ μ,
      Indist (Curve.gdp μ) (M a) (M b) ↔ Real.sqrt (4 * n + 1) / σ ≤ μ := by
  intro M
  obtain ⟨⟨a, b, hab, hd⟩, hub⟩ := sorted_isGreatest (E := E) hL hr n hC.le
  have hf : Sens (SortedAdj (E := E) ℓ L B n r) (Real.sqrt (4 * n + 1) * C)
      (batchSums B C n) := fun x y hxy => hub ⟨x, y, hxy, rfl⟩
  have hg := gaussian_mechanism_gdp_iso (mul_pos hσ hC) hf
  rw [mul_div_mul_right _ _ hC.ne'] at hg
  refine ⟨hg, a, b, hab, fun μ => ⟨?_, fun h => (hg hab).mono (Curve.gdp_mono h)⟩⟩
  intro h
  have hp : DP (fun x y => x = a ∧ y = b) (Curve.gdp μ) M := by
    rintro _ _ ⟨rfl, rfl⟩
    exact h
  have hne : batchSums B C n a ≠ batchSums B C n b := dist_pos.mp (by rw [hd]; positivity)
  have hl := gaussian_mechanism_gdp_lower (mul_pos hσ hC)
    (Adj := fun x y => x = a ∧ y = b) ⟨rfl, rfl⟩ hne hp
  rwa [hd, mul_div_mul_right _ _ hC.ne'] at hl

end Gaussian

section Skip

/-- Ignore each record that exceeds the remaining budget and continue scanning. -/
def tokenSkip : ℕ → List (TokenRow ℓ L E) → List (TokenRow ℓ L E)
  | _, [] => []
  | w, x :: xs =>
    if x.size ≤ w then x :: tokenSkip (w - x.size) xs else tokenSkip w xs

private theorem skip_cost (w : ℕ) (xs : List (TokenRow ℓ L E)) :
    ℓ * (tokenSkip w xs).length ≤ w := by
  induction xs generalizing w with
  | nil => simp [tokenSkip]
  | cons x xs ih =>
    rw [tokenSkip]
    split
    · rw [List.length_cons, Nat.mul_succ]
      have := ih (w - x.size)
      have := x.bounds.1
      omega
    · exact ih w

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

private theorem skip_tail_bound (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hw : W < L)
    (x : TokenRow ℓ L E) (xs : List (TokenRow ℓ L E)) :
    ‖clip C x.grad + rowSum C (tokenSkip W xs)‖ ≤ ↑(L ⌈/⌉ ℓ) * C := by
  have h : (tokenSkip W xs).length < L ⌈/⌉ ℓ := by
    rw [← not_le, ceilDiv_le_iff_le_mul hℓ]
    exact not_le.mpr ((skip_cost W xs).trans_lt hw)
  have hn := rowSum_bound hC (x :: tokenSkip W xs)
  rw [rowSum_cons, List.length_cons] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hC)

private theorem skip_gap (hℓ : 0 < ℓ) (hC : 0 ≤ C) (z : TokenRow ℓ L E)
    {a b : ℕ} (hab : a ≤ b) (hg : b ≤ a + L) (xs : List (TokenRow ℓ L E)) :
    dist (rowSum C (tokenSkip b xs)) (clip C z.grad + rowSum C (tokenSkip a xs)) ≤
      (2 * ↑(L ⌈/⌉ ℓ)) * C := by
  induction xs generalizing a b with
  | nil =>
    have hp := hℓ.trans_le (z.bounds.1.trans z.bounds.2)
    have h := skip_tail_bound hℓ hC hp z []
    rw [two_mul, add_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    simpa [rowSum, tokenSkip] using h
  | cons x xs ih =>
    rw [tokenSkip, tokenSkip]
    by_cases ha : x.size ≤ a
    · rw [ite_eq_left (ha.trans hab), ite_eq_left ha, rowSum_cons, rowSum_cons,
        add_left_comm (clip C z.grad), dist_add_left]
      exact ih (by omega) (by omega)
    rw [ite_eq_right ha]
    split
    · rw [rowSum_cons, dist_eq_norm, two_mul, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (skip_tail_bound hℓ hC (by omega) x xs)
        (skip_tail_bound hℓ hC ((lt_of_not_ge ha).trans_le x.bounds.2) z xs))
    · exact ih hab hg

private theorem skip_change (hℓ : 0 < ℓ) (W : ℕ) (hC : 0 ≤ C)
    (p q : List (TokenRow ℓ L E)) (z : TokenRow ℓ L E) :
    dist (rowSum C (tokenSkip W (p ++ q))) (rowSum C (tokenSkip W (p ++ z :: q))) ≤
      (2 * ↑(L ⌈/⌉ ℓ)) * C := by
  induction p generalizing W with
  | nil =>
    rw [List.nil_append, List.nil_append, tokenSkip]
    split
    · rw [rowSum_cons]
      have := z.bounds.2
      exact skip_gap hℓ hC z (by omega) (by omega) q
    · rw [dist_self]
      positivity
  | cons x p ih =>
    simp only [List.cons_append, tokenSkip]
    split
    · rw [rowSum_cons, rowSum_cons, dist_add_left]
      exact ih _
    · exact ih W

/-- Skipping oversize records can both remove and admit old records. -/
theorem skip_sens (hℓ : 0 < ℓ) (W : ℕ) (hC : 0 ≤ C) :
    Sens (TokenAdj (E := E) ℓ L) ((2 * ↑(L ⌈/⌉ ℓ)) * C) (rowSum C ∘ tokenSkip W) := by
  rintro _ _ ⟨p, q, z, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact skip_change hℓ W hC p q z
  · rw [dist_comm]
    exact skip_change hℓ W hC p q z

/-- With lengths from 3 to 6 and budget 10, inserting length 5 before lengths
6, 5, 3 changes the kept lengths from 6, 3 to 5, 5. The bound is attained. -/
theorem skip_isGreatest [Nontrivial E] (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (TokenAdj (E := E) 3 6) (rowSum C ∘ tokenSkip 10))
      (4 * C) := by
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E hC
    let a : TokenRow 3 6 E := ⟨6, by decide, v⟩
    let b : TokenRow 3 6 E := ⟨5, by decide, -v⟩
    let d : TokenRow 3 6 E := ⟨3, by decide, v⟩
    refine ⟨[a, b, d], [b, a, b, d], ⟨[], [a, b, d], b, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    change dist (rowSum C [a, d]) (rowSum C [b, b]) = _
    simp only [dist_eq_norm, rowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, a, b, d, clip_of_norm_le hv.le, clip_of_norm_le ((norm_neg v).trans_le hv.le)]
    rw [show v + v - (-v + -v) = (4 : ℝ) • v by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hv]
  · rintro _ ⟨a, b, hab, rfl⟩
    have h := skip_sens (by decide : 0 < 3) 10 hC hab
    rw [show (6 : ℕ) ⌈/⌉ 3 = 2 from rfl] at h
    norm_num at h
    exact h

end Skip

end DPLean.TokenBudgetLoader
