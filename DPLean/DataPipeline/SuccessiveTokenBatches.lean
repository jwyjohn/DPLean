import DPLean.DataPipeline.TokenBudgetLoader

/-!
# Sensitivity of successive batch sums under a token budget

## Modelling choices (not in Lean as claims about loaders)

| Choice | Meaning |
| --- | --- |
| Records | Any finite list, with repetitions. Each row has an integer length in `[1,L]` (in `[ℓ,L]` for `slot_min_sens`) and a fixed vector clipped at radius `C`. |
| Adjacency | Insert one row at any position or reverse this change. The order is fixed and public. |
| Sampling | None. Next fit takes the longest prefix whose sum of lengths is at most `W`, removes it and repeats. |
| Construction | `slotSums` gives the vector of `T` sums with divisor one. Short lists give zero sums in the remaining slots. Later slots are discarded. |
| Observer | The slot count `T` is public and fixed. The observer of `slotRelease` sees the whole noisy vector. The number of nonempty batches is hidden. |

## Statements

Write `d i = min W (1 + i * (L - 1))` and let `A` be the sum of
`(d i + d (i+1))²` over indices `0 ≤ i < T`. For any real normed space,
`C ≥ 0` and natural `W, L, T`, `slot_sens` gives the L2 bound `C √A`.
In a nontrivial space with `C ≥ 0` and `1 ≤ L ≤ W`, `slot_isGreatest` proves that this
is the exact sensitivity for every `T`. In the same spaces, for `C ≥ 0`,
`L = W ≥ 1` and `T ≥ 1`,
`full_slot_isGreatest` gives `C √((1+W)² + (T-1) 4 W²)`.
For `W = 6, L = 3, T = 6`, `slot_sum_633` gives `A = 633`.

In a nontrivial finite dimensional real inner product space with its Borel
sets, assume `1 ≤ L ≤ W`, `C > 0` and `σ > 0`. For isotropic Gaussian noise
of standard deviation `σ C`, `slot_gdp_iff` gives μ-GDP iff `√A / σ ≤ μ`
when `T > 0` or `μ ≥ 0`. For `T = 0` and positive scales, `empty_slots_gdp`
gives the event inequalities for all real `μ` and natural `W, L` in any
finite dimensional real inner product space with its Borel sets.

For lengths in `[ℓ,L]` with `ℓ > 0`, any natural `W, L, T`, any real normed
space and `C ≥ 0`, `slot_min_sens` gives the upper bound with
`min (W / ℓ) (1 + i * (L - 1) / ℓ)` using integer division.
For lengths in `[1,L]` with `L ≤ W`, `batchCount_insert` bounds the change
in the number of batches under insertion between zero and two, for any
type of vectors. For a nonempty type and `1 ≤ L ≤ W`, `batchCount_two_iff`
shows that an increase of two is possible iff `2 (W - L + 1) ≤ W`.

## Proof (description, not in Lean as a separate claim)

After each cut the unread lists differ by a possibly empty block.
Until the cut reaches the insertion, the block is the inserted row.
Then it is at the front. After `i` cuts its tail costs at most `i (L - 1)` tokens.
Indeed, the head left behind at a cut would have exceeded the budget.
The difference of two slot sums equals the difference of the blocks
before and after the cut. Counting the slot rows as well caps each
block's contribution at the budget. The attaining list starts with an
insertion of length `L`. Each original batch fills the budget. In slot `i`,
counting from zero, its last `d (i+1)` rows cost `d (i+2)` tokens. Opposite vectors in consecutive
batches attain every slot bound together. For the count, the insertion
can split one batch into a left piece, the inserted row and a right piece.
Two extra batches require that neither piece fits with the inserted row.

## Scope (not in Lean)

This is a small exact answer for successive batches, a case that the bounds
in `TokenBudgetLoader` do not cover. For fixed `1 < L ≤ W` and `C > 0`, the ratio to
`2 W √T C` tends to one as `T` grows. Only about `W / (L - 1)` initial
slots have a smaller bound than two full batches. The bound for `ℓ > 1`
need not be attained. With `ℓ = L = 2, W = 4, T = 2`, each cut passes at
most one row, so the squared coefficient is at most `8`, against `13`
from the bound (`EqualFloorBatches.equalFloor_strict` in `EqualFloorBatches.lean`).

The formula is unsafe for padded cost, longest length times row count.
With `W = 6, L = 3, T = 1`, inserting a leading row of length three before
six unit rows changes six contributions under padded cost. The sum rule
gives four (numerical). Secret shuffling before packing, adaptive vectors,
division by actual record or token counts and a visible batch count are
outside the privacy statement. Libraries using Poisson sampling have a
different sampling rule. No named program or published guarantee is tested.
The dependence of later cuts on earlier records makes this custom loader
a poor choice for add/remove privacy. The practical conclusion is to avoid
this loader, not to calibrate noise to this number. Assigning each record to
a slot independently of the other records avoids that propagation.

## Prior work (not in Lean)

Displacement is known. Truncation can change two gradients in
arXiv 2508.15089v1, Section 3.1, and arXiv 2610.42139v1.
The greedy knapsack prefix appears in arXiv 2405.13343v1.
Zero-out adjacency avoids the shift in arXiv 2403.17673v2.
Packing and dependence between examples are discussed in
arXiv 2512.03238v2, Section 7.3. The loader uses next-fit bin packing.
Monotonicity of the bin count is known from *On the monotonicity of
certain bin packing algorithms*. In the search of 29 December 2026
we did not find the exact sensitivity formula for successive sums.
-/

namespace DPLean.SuccessiveBatches

open TokenBudgetLoader

variable {ℓ L W T : ℕ} {E : Type*}

/-- The unread suffix after a single greedy cut. -/
def rest (W : ℕ) (xs : List (TokenRow ℓ L E)) :=
  xs.drop (tokenPrefix W xs).length

/-- The capped displacement at the boundary after `i` slots. -/
def disp (W L i : ℕ) := min W (1 + i * (L - 1))

private def tokenMass (xs : List (TokenRow ℓ L E)) : ℕ := (xs.map TokenRow.size).sum

private theorem mass_join (xs ys : List (TokenRow ℓ L E)) :
    tokenMass (xs ++ ys) = tokenMass xs + tokenMass ys := by
  simp [tokenMass]

private theorem mass_head (x : TokenRow ℓ L E) (xs : List (TokenRow ℓ L E)) :
    tokenMass (x :: xs) = x.size + tokenMass xs := by
  simp [tokenMass]

private theorem mass_length (xs : List (TokenRow ℓ L E)) :
    xs.length * ℓ ≤ tokenMass xs := by
  induction xs with
  | nil => simp [tokenMass]
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, mass_head]
    have := x.bounds.1
    omega

private theorem rest_cons (w : ℕ) (x : TokenRow ℓ L E) (xs : List (TokenRow ℓ L E)) :
    rest w (x :: xs) = if x.size ≤ w then rest (w - x.size) xs else x :: xs := by
  unfold rest
  rw [tokenPrefix]
  split <;> simp

private theorem cut_split (w : ℕ) (xs : List (TokenRow ℓ L E)) :
    tokenPrefix w xs ++ rest w xs = xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [tokenPrefix, rest_cons]
    split
    · rw [List.cons_append, ih]
    · rfl

private theorem cut_budget (w : ℕ) (xs : List (TokenRow ℓ L E)) :
    tokenMass (tokenPrefix w xs) ≤ w := by
  induction xs generalizing w with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [tokenPrefix]
    split
    · rw [mass_head]
      have := ih (w - x.size)
      omega
    · exact Nat.zero_le _

private theorem cut_overflow (w : ℕ) (xs : List (TokenRow ℓ L E))
    {x : TokenRow ℓ L E} {t : List (TokenRow ℓ L E)} (h : rest w xs = x :: t) :
    w < tokenMass (tokenPrefix w xs) + x.size := by
  induction xs generalizing w with
  | nil => simp [rest] at h
  | cons y ys ih =>
    rw [rest_cons] at h
    rw [tokenPrefix]
    split at h <;> rename_i hy
    · rw [ite_eq_left hy, mass_head]
      have := ih _ h
      omega
    · rw [ite_eq_right hy]
      cases h
      exact lt_of_not_ge hy |>.trans_le (Nat.le_add_left _ _)

private theorem cut_budget_gap {a b : ℕ} (hab : a ≤ b) (xs : List (TokenRow ℓ L E)) :
    ∃ u, rest a xs = u ++ rest b xs := by
  induction xs generalizing a b with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [rest_cons, rest_cons]
    by_cases hx : x.size ≤ a
    · rw [ite_eq_left hx, ite_eq_left (hx.trans hab)]
      exact ih (by omega)
    rw [ite_eq_right hx]
    split
    · exact ⟨x :: tokenPrefix _ xs, by rw [List.cons_append, cut_split]⟩
    · exact ⟨[], rfl⟩

private theorem rest_front (w : ℕ) (u q : List (TokenRow ℓ L E)) :
    ∃ v, rest w (u ++ q) = v ++ rest w q := by
  induction u generalizing w with
  | nil => exact ⟨[], rfl⟩
  | cons x u ih =>
    rw [List.cons_append, rest_cons]
    split
    · obtain ⟨a, ha⟩ := ih (w - x.size)
      obtain ⟨b, hb⟩ := cut_budget_gap (Nat.sub_le w x.size) q
      exact ⟨a ++ b, by rw [ha, hb, List.append_assoc]⟩
    · exact ⟨x :: (u ++ tokenPrefix w q), by
        rw [List.cons_append, List.append_assoc, cut_split]⟩

private theorem rest_insert (w : ℕ) (p u q : List (TokenRow ℓ L E)) :
    ∃ a v b, rest w (p ++ q) = a ++ b ∧ rest w (p ++ (u ++ q)) = a ++ (v ++ b) ∧
      (v = u ∨ a = []) := by
  induction p generalizing w with
  | nil =>
    obtain ⟨v, hv⟩ := rest_front w u q
    exact ⟨[], v, rest w q, rfl, hv, Or.inr rfl⟩
  | cons x p ih =>
    rw [List.cons_append, List.cons_append, rest_cons, rest_cons]
    split
    · exact ih _
    · exact ⟨x :: p, u, q, rfl, rfl, Or.inl rfl⟩

private theorem next_tail {i : ℕ} {p u q a v b : List (TokenRow ℓ L E)}
    (hu : tokenMass u.tail ≤ i * (L - 1))
    (hx : rest W (p ++ q) = a ++ b) (hy : rest W (p ++ (u ++ q)) = a ++ (v ++ b))
    (hv : v = u ∨ a = []) :
    tokenMass v.tail ≤ (i + 1) * (L - 1) := by
  rw [Nat.succ_mul]
  rcases hv with rfl | rfl
  · omega
  cases v with
  | nil => exact Nat.zero_le _
  | cons x t =>
    have hm : tokenMass u ≤ L + i * (L - 1) := by
      cases u with
      | nil => exact Nat.zero_le _
      | cons y s => rw [mass_head]; exact Nat.add_le_add y.bounds.2 hu
    have h1 := congrArg tokenMass (cut_split W (p ++ q))
    have h2 := congrArg tokenMass (cut_split W (p ++ (u ++ q)))
    simp only [hx, hy, List.nil_append, mass_join, mass_head] at h1 h2
    have h3 := cut_budget W (p ++ q)
    have h4 := cut_overflow W (p ++ (u ++ q)) (x := x) (t := t ++ b) hy
    change tokenMass t ≤ _
    omega

/-- A displacement bound for a positive lower length limit `ℓ`. -/
def dispMin (W ℓ L i : ℕ) := min (W / ℓ) (1 + i * (L - 1) / ℓ)

private theorem tail_length_cap (hℓ : 0 < ℓ) {i : ℕ} {u : List (TokenRow ℓ L E)}
    (hu : tokenMass u.tail ≤ i * (L - 1)) :
    min (W / ℓ) u.length ≤ dispMin W ℓ L i := by
  have h := (Nat.le_div_iff_mul_le hℓ).2 ((mass_length _).trans hu)
  apply min_le_min le_rfl
  cases u with
  | nil => exact Nat.zero_le _
  | cons x t =>
    rw [List.length_cons, Nat.add_comm 1]
    exact Nat.succ_le_succ h

private theorem count_cap {n o u v k : ℕ} (hn : n ≤ k) (ho : o ≤ k)
    (h : n + v = o + u) :
    min (n + o) (u + v) ≤ min k u + min k v := by
  omega

private noncomputable def totalSq (d : ℕ → ℕ) (i T : ℕ) : ℝ :=
  ∑ j : Fin T, ((d (i + j.val) : ℝ) + d (i + j.val + 1)) ^ 2

private theorem totalSq_step (d : ℕ → ℕ) (i T : ℕ) :
    totalSq d i (T + 1) = ((d i : ℝ) + d (i + 1)) ^ 2 + totalSq d (i + 1) T := by
  unfold totalSq
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i + (j.val + 1) = i + 1 + j.val by omega]

section Sums

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

/-- Release one sum in each of the `T` slots. After exhaustion each sum is zero. -/
noncomputable def slotSums (C : ℝ) (W T : ℕ) (xs : List (TokenRow ℓ L E)) :
    PiLp 2 (fun _ : Fin T => E) :=
  WithLp.toLp 2 fun i => rowSum C (tokenPrefix W ((rest W)^[i.val] xs))

private theorem slot_dist_step (C : ℝ) (W T : ℕ) (xs ys : List (TokenRow ℓ L E)) :
    dist (slotSums C W (T + 1) xs) (slotSums C W (T + 1) ys) ^ 2 =
      dist (rowSum C (tokenPrefix W xs)) (rowSum C (tokenPrefix W ys)) ^ 2 +
      dist (slotSums C W T (rest W xs)) (slotSums C W T (rest W ys)) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_succ, PiLp.dist_sq_eq_of_L2]
  rfl

private theorem sum_join (C : ℝ) (xs ys : List (TokenRow ℓ L E)) :
    rowSum C (xs ++ ys) = rowSum C xs + rowSum C ys := by
  simp [rowSum]

private theorem sum_head (C : ℝ) (x : TokenRow ℓ L E) (xs : List (TokenRow ℓ L E)) :
    rowSum C (x :: xs) = clip C x.grad + rowSum C xs := by
  simp [rowSum]

private theorem sum_radius (hC : 0 ≤ C) (xs : List (TokenRow ℓ L E)) :
    ‖rowSum C xs‖ ≤ xs.length * C := by
  induction xs with
  | nil => simp [rowSum]
  | cons x xs ih =>
    rw [sum_head, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm _ C]
    exact (norm_add_le _ _).trans (add_le_add (norm_clip_le hC _) ih)

private theorem sum_pair_bound (hC : 0 ≤ C) (xs ys : List (TokenRow ℓ L E)) :
    dist (rowSum C xs) (rowSum C ys) ≤ C * ↑(xs.length + ys.length) := by
  rw [dist_eq_norm, Nat.cast_add, mul_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (sum_radius hC xs) (sum_radius hC ys))

private theorem slot_bound (hℓ : 0 < ℓ) (hC : 0 ≤ C) {i : ℕ}
    {p u q a v b : List (TokenRow ℓ L E)}
    (hu : tokenMass u.tail ≤ i * (L - 1))
    (hx : rest W (p ++ q) = a ++ b) (hy : rest W (p ++ (u ++ q)) = a ++ (v ++ b))
    (hv : tokenMass v.tail ≤ (i + 1) * (L - 1)) :
    dist (rowSum C (tokenPrefix W (p ++ (u ++ q)))) (rowSum C (tokenPrefix W (p ++ q))) ≤
      C * ((dispMin W ℓ L i : ℝ) + dispMin W ℓ L (i + 1)) := by
  let n := tokenPrefix W (p ++ (u ++ q))
  let o := tokenPrefix W (p ++ q)
  have h₁ : o ++ (a ++ b) = p ++ q := hx ▸ cut_split W (p ++ q)
  have h₂ : n ++ (a ++ (v ++ b)) = p ++ (u ++ q) := hy ▸ cut_split W (p ++ (u ++ q))
  have hlen : n.length + v.length = o.length + u.length := by
    have e₁ := congrArg List.length h₁
    have e₂ := congrArg List.length h₂
    simp only [List.length_append] at e₁ e₂
    omega
  have he : dist (rowSum C n) (rowSum C o) = dist (rowSum C u) (rowSum C v) := by
    have e₁ := congrArg (rowSum C) h₁
    have e₂ := congrArg (rowSum C) h₂
    simp only [sum_join] at e₁ e₂
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    linear_combination (norm := abel) e₂ - e₁
  have hsize (xs : List (TokenRow ℓ L E)) : (tokenPrefix W xs).length ≤ W / ℓ :=
    (Nat.le_div_iff_mul_le hℓ).2 ((mass_length _).trans (cut_budget _ _))
  have hcap := (count_cap (hsize _) (hsize _) hlen).trans
    (Nat.add_le_add (tail_length_cap hℓ hu) (tail_length_cap hℓ hv))
  calc
    _ ≤ C * ↑(min (n.length + o.length) (u.length + v.length)) := by
      rcases le_total (n.length + o.length) (u.length + v.length) with h | h
      · rw [min_eq_left h]
        exact sum_pair_bound hC n o
      · rw [min_eq_right h, he]
        exact sum_pair_bound hC u v
    _ ≤ _ := by rw [← Nat.cast_add]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcap) hC

private theorem insert_bound_sq (hℓ : 0 < ℓ) (hC : 0 ≤ C) (W T i : ℕ)
    (p u q : List (TokenRow ℓ L E)) (hu : tokenMass u.tail ≤ i * (L - 1)) :
    dist (slotSums C W T (p ++ (u ++ q))) (slotSums C W T (p ++ q)) ^ 2 ≤
      C ^ 2 * totalSq (dispMin W ℓ L) i T := by
  induction T generalizing i p u q with
  | zero => simp [PiLp.dist_sq_eq_of_L2, totalSq]
  | succ T ih =>
    obtain ⟨a, v, b, hx, hy, h⟩ := rest_insert W p u q
    have hv := next_tail hu hx hy h
    have hd := pow_le_pow_left₀ dist_nonneg (slot_bound hℓ hC hu hx hy hv) 2
    rw [slot_dist_step, hx, hy, totalSq_step, mul_add, ← mul_pow]
    exact add_le_add hd (ih (i + 1) a v b hv)

private theorem slots_upper (hℓ : 0 < ℓ) (hC : 0 ≤ C) (W T : ℕ) :
    Sens (TokenAdj (E := E) ℓ L) (C * Real.sqrt (totalSq (dispMin W ℓ L) 0 T))
      (slotSums C W T) := by
  rintro _ _ ⟨p, q, z, h⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by unfold totalSq; positivity)]
  have hb := insert_bound_sq hℓ hC W T 0 p [z] q (Nat.zero_le _)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [dist_comm]
    exact hb
  · exact hb

/-- The upper bound holds for every slot count and budget, including zero. -/
theorem slot_sens (W L T : ℕ) (hC : 0 ≤ C) :
    Sens (TokenAdj (E := E) 1 L)
      (C * Real.sqrt (∑ i : Fin T, ((disp W L i : ℝ) + disp W L (i.val + 1)) ^ 2))
      (slotSums C W T) := by
  simpa only [totalSq, dispMin, Nat.div_one, Nat.zero_add, disp] using
    slots_upper (E := E) (L := L) (by decide : 0 < 1) hC W T

end Sums

private theorem cut_at (w : ℕ) (a s : List (TokenRow ℓ L E)) (ha : tokenMass a ≤ w)
    (hs : ∀ x t, s = x :: t → w < tokenMass a + x.size) :
    tokenPrefix w (a ++ s) = a ∧ rest w (a ++ s) = s := by
  suffices h : tokenPrefix w (a ++ s) = a from
    ⟨h, by rw [rest, h, List.drop_left]⟩
  induction a generalizing w with
  | nil =>
    cases s with
    | nil => rfl
    | cons x t =>
      have hh := hs x t rfl
      simp [tokenMass] at hh
      rw [List.nil_append, tokenPrefix, ite_eq_right (not_le.mpr hh)]
  | cons y a ih =>
    rw [mass_head] at ha
    rw [List.cons_append, tokenPrefix, ite_eq_left (by omega)]
    congr 1
    apply ih (w - y.size) (by omega)
    intro x t h
    have hh := hs x t h
    rw [mass_head] at hh
    omega

private theorem mass_copies (x : TokenRow ℓ L E) (n : ℕ) :
    tokenMass (List.replicate n x) = n * x.size := by
  induction n with
  | zero => simp [tokenMass]
  | succ n ih => rw [List.replicate_succ, mass_head, ih, Nat.succ_mul, Nat.add_comm]

private theorem disp_growth (hL : 1 ≤ L) (hW : L ≤ W) (i : ℕ) :
    1 ≤ disp W L i ∧ disp W L i ≤ disp W L (i + 1) ∧
    disp W L (i + 1) ≤ disp W L i + (L - 1) ∧ disp W L (i + 1) ≤ W := by
  unfold disp
  rw [Nat.succ_mul]
  omega

section Attainment

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

private theorem lag_block (hL : 1 ≤ L) (hW : L ≤ W) (i : ℕ) {v : E} (hv : ‖v‖ = C) :
    ∃ (x : TokenRow 1 L E) (t : List (TokenRow 1 L E)),
      tokenMass (x :: t) = disp W L (i + 1) ∧
      disp W L i + x.size = disp W L (i + 1) + 1 ∧
      rowSum C (x :: t) = (disp W L i : ℝ) • v := by
  obtain ⟨h₁, h₂, h₃, _⟩ := disp_growth hL hW i
  let f := disp W L (i + 1) + 1 - disp W L i
  let x : TokenRow 1 L E := ⟨f, by unfold f; omega, v⟩
  let y : TokenRow 1 L E := ⟨1, ⟨le_rfl, hL⟩, v⟩
  refine ⟨x, List.replicate (disp W L i - 1) y, ?_, ?_, ?_⟩
  · rw [mass_head, mass_copies, show y.size = 1 from rfl, Nat.mul_one]
    change f + _ = _
    unfold f
    omega
  · change _ + f = _
    unfold f
    omega
  · rw [sum_head, rowSum, List.map_replicate, List.sum_replicate]
    change clip C v + (disp W L i - 1) • clip C v = _
    rw [clip_of_norm_le hv.le, Nat.cast_smul_eq_nsmul, add_comm, ← succ_nsmul,
      Nat.sub_add_cancel h₁]

private theorem tight_slot (hL : 1 ≤ L) (hW : L ≤ W) (i : ℕ) {v : E} (hv : ‖v‖ = C)
    (u : List (TokenRow 1 L E)) (hu : tokenMass u = disp W L (i + 1))
    (hs : rowSum C u = (disp W L i : ℝ) • v) :
    ∃ (m r : List (TokenRow 1 L E)), tokenMass r = disp W L (i + 2) ∧
      rowSum C r = (disp W L (i + 1) : ℝ) • (-v) ∧
      ∀ s, rest W (m ++ (r ++ s)) = s ∧ rest W (u ++ (m ++ (r ++ s))) = r ++ s ∧
        dist (rowSum C (tokenPrefix W (u ++ (m ++ (r ++ s)))))
          (rowSum C (tokenPrefix W (m ++ (r ++ s)))) =
          C * ((disp W L i : ℝ) + disp W L (i + 1)) := by
  obtain ⟨x, t, hr, hf, hsum⟩ := lag_block hL hW (i + 1) ((norm_neg v).trans hv)
  obtain ⟨_, hmono, _, hle⟩ := disp_growth hL hW (i + 1)
  let y : TokenRow 1 L E := ⟨1, ⟨le_rfl, hL⟩, -v⟩
  let m := List.replicate (W - disp W L (i + 1 + 1)) y
  have hm : tokenMass m = W - disp W L (i + 1 + 1) := by
    unfold m
    rw [mass_copies, show y.size = 1 from rfl, Nat.mul_one]
  have ho : tokenMass (m ++ x :: t) = W := by rw [mass_join, hm, hr]; omega
  have hn : tokenMass (u ++ m) ≤ W := by rw [mass_join, hu, hm]; omega
  refine ⟨m, x :: t, hr, hsum, fun s => ?_⟩
  have h₁ := cut_at W (m ++ x :: t) s ho.le (by
    intro z l _
    rw [ho]
    exact Nat.lt_add_of_pos_right z.bounds.1)
  have h₂ := cut_at W (u ++ m) ((x :: t) ++ s) hn (by
    intro z l he
    cases he
    rw [mass_join, hu, hm]
    omega)
  rw [List.append_assoc] at h₁ h₂
  refine ⟨h₁.2, h₂.2, ?_⟩
  rw [h₁.1, h₂.1, sum_join, sum_join, add_comm (rowSum C u), dist_add_left,
    hs, hsum, dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul,
    norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_comm]

private theorem slots_attain_sq (hL : 1 ≤ L) (hW : L ≤ W) (T i : ℕ) {v : E}
    (hv : ‖v‖ = C) (u : List (TokenRow 1 L E)) (hu : tokenMass u = disp W L (i + 1))
    (hs : rowSum C u = (disp W L i : ℝ) • v) :
    ∃ xs, dist (slotSums C W T (u ++ xs)) (slotSums C W T xs) ^ 2 =
      C ^ 2 * totalSq (disp W L) i T := by
  induction T generalizing i v u with
  | zero => exact ⟨[], by simp [PiLp.dist_sq_eq_of_L2, totalSq]⟩
  | succ T ih =>
    obtain ⟨m, r, hr, hsum, hcut⟩ := tight_slot hL hW i hv u hu hs
    obtain ⟨s, hd⟩ := ih (i + 1) ((norm_neg v).trans hv) r hr hsum
    obtain ⟨ha, hb, hc⟩ := hcut s
    refine ⟨m ++ (r ++ s), ?_⟩
    rw [slot_dist_step, ha, hb, hc, hd, totalSq_step, mul_pow, mul_add (C ^ 2)]

/-- Every slot count is allowed. The inserted row has length `L` and precedes all other rows. -/
theorem slot_isGreatest [Nontrivial E] (hL : 1 ≤ L) (hW : L ≤ W) (T : ℕ) (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (TokenAdj (E := E) 1 L) (slotSums C W T))
      (C * Real.sqrt (∑ i : Fin T, ((disp W L i : ℝ) + disp W L (i.val + 1)) ^ 2)) := by
  constructor
  · obtain ⟨v, hv⟩ := exists_norm_eq E hC
    let z : TokenRow 1 L E := ⟨L, ⟨hL, le_rfl⟩, v⟩
    have hm : tokenMass [z] = disp W L (0 + 1) := by
      simp [tokenMass, z, disp]
      omega
    have hs : rowSum C [z] = (disp W L 0 : ℝ) • v := by
      have h₀ : disp W L 0 = 1 := by simp [disp, hL.trans hW]
      simp [rowSum, z, h₀, clip_of_norm_le hv.le]
    obtain ⟨xs, hd⟩ := slots_attain_sq hL hW T 0 hv [z] hm hs
    refine ⟨z :: xs, xs, ⟨[], xs, z, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [totalSq, Nat.zero_add, List.cons_append, List.nil_append] using hd
  · rintro _ ⟨a, b, hab, rfl⟩
    exact slot_sens W L T hC hab

/-- When a row can fill the budget, every slot after the leading one can change by `2 W C`. -/
theorem full_slot_isGreatest [Nontrivial E] (hW : 1 ≤ W) (hT : 1 ≤ T) (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (TokenAdj (E := E) 1 W) (slotSums C W T))
      (C * Real.sqrt ((1 + (W : ℝ)) ^ 2 + ((T : ℝ) - 1) * 4 * (W : ℝ) ^ 2)) := by
  have h₀ : disp W W 0 = 1 := by simp [disp, hW]
  have hd (i : ℕ) : disp W W (i + 1) = W := by
    unfold disp
    rw [Nat.succ_mul]
    omega
  cases T with
  | zero => omega
  | succ t =>
    have h := slot_isGreatest (E := E) hW le_rfl (t + 1) hC
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, Fin.val_succ, h₀, hd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one] at h
    convert h using 3
    push_cast
    ring

end Attainment

/-- The squared coefficient for six slots, budget six and lengths from one through three. -/
theorem slot_sum_633 :
    (∑ i : Fin 6, ((disp 6 3 i : ℝ) + disp 6 3 (i.val + 1)) ^ 2) = 633 := by
  norm_num [Fin.sum_univ_succ, disp, min_def]

section Gaussian

open MeasureTheory

variable {C σ μ : ℝ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Add isotropic Gaussian noise of standard deviation `σ * C` to the vector of sums. -/
noncomputable def slotRelease (W T : ℕ) (hC : 0 < C) (hσ : 0 < σ) :=
  (ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin T => E)) (σ * C))
    (σ * C) (mul_pos hσ hC) (isoGaussian_isGDPNoise (mul_pos hσ hC))).mech
      (slotSums (ℓ := 1) (L := L) C W T)

/-- With zero slots even a negative curve parameter satisfies the event inequalities. -/
theorem empty_slots_gdp (W L : ℕ) (hC : 0 < C) (hσ : 0 < σ) (μ : ℝ) :
    DP (TokenAdj 1 L) (Curve.gdp μ) (slotRelease (E := E) W 0 hC hσ) := by
  intro a b _ S _
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
  · simp
  · have he : S = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have h : y = x := by ext i; exact Fin.elim0 i
      exact h.symm ▸ hx
    simp only [he, slotRelease, ShiftNoise.mech, ShiftNoise.ofGDP,
      Measure.map_apply (measurable_const_add _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, Curve.gdp_apply_one, le_refl]

/-- For positive slot counts the equivalence holds for all real parameters.
At zero slots it holds for the usual nonnegative GDP parameters. -/
theorem slot_gdp_iff [Nontrivial E] (hL : 1 ≤ L) (hW : L ≤ W) (hC : 0 < C)
    (hσ : 0 < σ) (h : 0 < T ∨ 0 ≤ μ) :
    DP (TokenAdj 1 L) (Curve.gdp μ) (slotRelease (E := E) W T hC hσ) ↔
      Real.sqrt (∑ i : Fin T, ((disp W L i : ℝ) + disp W L (i.val + 1)) ^ 2) / σ ≤ μ := by
  cases T with
  | zero =>
    have hμ := h.resolve_left (lt_irrefl _)
    exact iff_of_true (empty_slots_gdp W L hC hσ μ) (by simpa using hμ)
  | succ t =>
    have hf := slot_sens (E := E) W L (t + 1) hC.le
    have ha := (slot_isGreatest (E := E) hL hW (t + 1) hC.le).1
    have h₀ : disp W L 0 = 1 := by simp [disp, hL.trans hW]
    have hg := gaussian_mechanism_gdp_iff (μ := μ) (mul_pos hσ hC)
      (by rw [Fin.sum_univ_succ, Fin.val_zero, h₀]; positivity) hf ha
    rw [mul_comm C, mul_div_mul_right _ _ hC.ne'] at hg
    exact hg

end Gaussian

/-- For a positive minimum length the displacement bound uses integer division.
Attainment can fail for `ℓ > 1`: see `EqualFloorBatches.equalFloor_strict` in
`EqualFloorBatches.lean`. -/
theorem slot_min_sens [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}
    (hℓ : 0 < ℓ) (W L T : ℕ) (hC : 0 ≤ C) :
    Sens (TokenAdj (E := E) ℓ L)
      (C * Real.sqrt (∑ i : Fin T, ((dispMin W ℓ L i : ℝ) + dispMin W ℓ L (i.val + 1)) ^ 2))
      (slotSums C W T) := by
  simpa only [totalSq, Nat.zero_add] using slots_upper (E := E) (L := L) hℓ hC W T

section Counts

private theorem rest_shorter (hW : L ≤ W) {xs : List (TokenRow 1 L E)} (hx : xs ≠ []) :
    (rest W xs).length < xs.length := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [rest_cons, ite_eq_left (x.bounds.2.trans hW), rest, List.length_drop, List.length_cons]
    omega

/-- Count nonempty greedy batches. Every single row fits in the budget. -/
def batchCount (hW : L ≤ W) (xs : List (TokenRow 1 L E)) : ℕ :=
  match xs with
  | [] => 0
  | x :: t => batchCount hW (rest W (x :: t)) + 1
termination_by xs.length
decreasing_by exact rest_shorter hW (List.cons_ne_nil _ _)

private theorem count_step (hW : L ≤ W) {xs : List (TokenRow 1 L E)} (hx : xs ≠ []) :
    batchCount hW xs = batchCount hW (rest W xs) + 1 := by
  cases xs with
  | nil => contradiction
  | cons x xs => rw [batchCount]

private theorem count_drop_le (hW : L ≤ W) (xs : List (TokenRow 1 L E)) :
    batchCount hW xs ≤ batchCount hW (rest W xs) + 1 := by
  by_cases h : xs = []
  · rw [h, batchCount]; exact Nat.zero_le _
  · exact (count_step hW h).le

private theorem count_insertion_mono (hW : L ≤ W) (p u q : List (TokenRow 1 L E)) :
    batchCount hW (p ++ q) ≤ batchCount hW (p ++ (u ++ q)) := by
  induction hn : batchCount hW (p ++ (u ++ q)) generalizing p u q with
  | zero =>
    by_cases h : p ++ (u ++ q) = []
    · simp only [List.append_eq_nil_iff] at h
      rw [h.1, h.2.2, List.nil_append, batchCount]
    · rw [count_step hW h] at hn
      omega
  | succ n ih =>
    have h : p ++ (u ++ q) ≠ [] := by
      intro he
      rw [he, batchCount] at hn
      omega
    obtain ⟨a, v, b, hx, hy, _⟩ := rest_insert W p u q
    rw [count_step hW h, hy, Nat.succ.injEq] at hn
    apply (count_drop_le hW _).trans
    rw [hx]
    exact Nat.succ_le_succ (ih a v b hn)

private theorem cut_fits_front {w : ℕ} (p q : List (TokenRow 1 L E))
    (hp : tokenMass p ≤ w) : rest w (p ++ q) = rest (w - tokenMass p) q := by
  induction p generalizing w with
  | nil => simp [tokenMass]
  | cons x p ih =>
    rw [mass_head] at hp
    rw [List.cons_append, rest_cons, ite_eq_left (by omega), ih (w := w - x.size) (by omega),
      mass_head, Nat.sub_sub]

private theorem cut_inside_front {w : ℕ} (p q : List (TokenRow 1 L E))
    (hp : w < tokenMass p) : rest w (p ++ q) = rest w p ++ q := by
  induction p generalizing w with
  | nil => simp [tokenMass] at hp
  | cons x p ih =>
    rw [mass_head] at hp
    rw [List.cons_append, rest_cons, rest_cons]
    split
    · exact ih (by omega)
    · rfl

private theorem count_fit_le (hW : L ≤ W) (p q : List (TokenRow 1 L E))
    (hp : tokenMass p ≤ W) : batchCount hW (p ++ q) ≤ batchCount hW q + 1 := by
  apply (count_drop_le hW _).trans
  rw [cut_fits_front p q hp]
  let w := W - tokenMass p
  have h := count_insertion_mono hW [] (tokenPrefix w q) (rest w q)
  rw [List.nil_append, List.nil_append, cut_split] at h
  exact Nat.succ_le_succ h

private theorem count_middle (hW : L ≤ W) (p a b : List (TokenRow 1 L E))
    (z : TokenRow 1 L E) (ha : tokenMass p + tokenMass a ≤ W) :
    batchCount hW (p ++ z :: (a ++ b)) ≤ batchCount hW b + 3 ∧
    (batchCount hW (p ++ z :: (a ++ b)) = batchCount hW b + 3 → 2 * (W - L + 1) ≤ W) := by
  have hz : tokenMass [z] = z.size := by simp [tokenMass]
  have hzW := z.bounds.2.trans hW
  have h₁ := count_fit_le hW p (z :: (a ++ b)) (by omega)
  have h₂ := count_fit_le hW [z] (a ++ b) (by omega)
  rw [List.cons_append, List.nil_append] at h₂
  have h₃ := count_fit_le hW a b (by omega)
  constructor
  · omega
  intro he
  have hl : W < tokenMass p + z.size := by
    by_contra! h
    have h₄ := count_fit_le hW (p ++ [z]) (a ++ b) (by rw [mass_join, hz]; exact h)
    rw [List.append_assoc, List.cons_append, List.nil_append] at h₄
    omega
  have hr : W < z.size + tokenMass a := by
    by_contra! h
    have h₄ := count_fit_le hW (z :: a) b (by rw [mass_head]; exact h)
    rw [List.cons_append] at h₄
    omega
  have := z.bounds.2
  omega

private theorem count_insertion_le (hW : L ≤ W) (p q : List (TokenRow 1 L E))
    (z : TokenRow 1 L E) :
    batchCount hW (p ++ z :: q) ≤ batchCount hW (p ++ q) + 2 ∧
    (batchCount hW (p ++ z :: q) = batchCount hW (p ++ q) + 2 → 2 * (W - L + 1) ≤ W) := by
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    have hy : p ++ z :: q ≠ [] := by simp
    by_cases hx : p ++ q = []
    · simp only [List.append_eq_nil_iff] at hx
      rw [hx.1, hx.2, List.nil_append, List.nil_append, batchCount, batchCount, rest_cons,
        ite_eq_left (z.bounds.2.trans hW), show rest (W - z.size) [] = ([] : List (TokenRow 1 L E))
          from rfl, batchCount]
      simp
    rw [count_step hW hx]
    by_cases hp : tokenMass p ≤ W
    · rw [cut_fits_front p q hp]
      let w := W - tokenMass p
      have hm : tokenMass p + tokenMass (tokenPrefix w q) ≤ W := by
        have := cut_budget w q
        unfold w at *
        omega
      have h := count_middle hW p (tokenPrefix w q) (rest w q) z hm
      rw [cut_split] at h
      exact h
    have hne : p ≠ [] := by intro he; simp [he, tokenMass] at hp
    have h := ih _ ((rest_shorter hW hne).trans_eq hn) (rest W p) rfl
    rw [count_step hW hy, cut_inside_front p _ (by omega), cut_inside_front p _ (by omega)]
    omega

/-- Inserting a single record increases the batch count by zero, one or two. -/
theorem batchCount_insert (hW : L ≤ W) (p q : List (TokenRow 1 L E)) (z : TokenRow 1 L E) :
    batchCount hW (p ++ q) ≤ batchCount hW (p ++ z :: q) ∧
    batchCount hW (p ++ z :: q) ≤ batchCount hW (p ++ q) + 2 :=
  ⟨count_insertion_mono hW p [z] q, (count_insertion_le hW p q z).1⟩

private theorem count_overflow (hW : L ≤ W) (xs : List (TokenRow 1 L E))
    (h : W < tokenMass xs) : 2 ≤ batchCount hW xs := by
  have hx : xs ≠ [] := by intro he; simp [he, tokenMass] at h
  have hr : rest W xs ≠ [] := by
    intro he
    have hb := cut_split W xs
    rw [he, List.append_nil] at hb
    have hm := cut_budget W xs
    rw [hb] at hm
    omega
  rw [count_step hW hx, count_step hW hr]
  omega

/-- Two extra batches occur precisely when two pieces that each exclude a row of
length `L` fit together. The witness uses one row of length `L` between runs of unit rows. -/
theorem batchCount_two_iff [Nonempty E] (hL : 1 ≤ L) (hW : L ≤ W) :
    (∃ (p q : List (TokenRow 1 L E)) (z : TokenRow 1 L E),
      batchCount hW (p ++ z :: q) = batchCount hW (p ++ q) + 2) ↔
      2 * (W - L + 1) ≤ W := by
  constructor
  · rintro ⟨p, q, z, h⟩
    exact (count_insertion_le hW p q z).2 h
  intro h
  obtain ⟨v⟩ := ‹Nonempty E›
  let x : TokenRow 1 L E := ⟨1, ⟨le_rfl, hL⟩, v⟩
  let z : TokenRow 1 L E := ⟨L, ⟨hL, le_rfl⟩, v⟩
  let p := List.replicate (W - L + 1) x
  have hp : tokenMass p = W - L + 1 := by
    unfold p
    rw [mass_copies, show x.size = 1 from rfl, Nat.mul_one]
  have hz : z.size = L := rfl
  have ho : batchCount hW (p ++ p) ≤ 1 := by
    have hf := count_fit_le hW (p ++ p) [] (by rw [mass_join, hp]; omega)
    rwa [List.append_nil, batchCount] at hf
  have hr : rest W (p ++ z :: p) = z :: p := by
    apply (cut_at W p (z :: p) (by omega) ?_).2
    intro y t he
    cases he
    omega
  have hn := count_overflow hW (z :: p) (by rw [mass_head, hz, hp]; omega)
  have hge : 3 ≤ batchCount hW (p ++ z :: p) := by
    rw [count_step hW (by simp : p ++ z :: p ≠ []), hr]
    omega
  have hle := (batchCount_insert hW p p z).2
  exact ⟨p, p, z, by omega⟩

end Counts

end DPLean.SuccessiveBatches
