import DPLean.DataPipeline.SuccessiveTokenBatches

/-!
# Successive sums when both length limits give the same batch size

## Modelling choices (not in Lean as claims about loaders)

| Choice | Meaning |
| --- | --- |
| Records | Any finite list in public order, with repetitions. Each row has a fixed vector and an integer length in `[ℓ,L]`. |
| Adjacency | `TokenAdj` inserts or removes one row at any position. |
| Sampling | None. Each batch takes the longest remaining prefix with total length at most `W`. |
| Construction | `slotSums` clips each vector at radius `C` and sums within each of `T` slots. A short batch counts. Empty slots give zero. |
| Observer | The slot count is public. The observer of `equalFloorRelease` sees all noisy sums. The number of nonempty batches is hidden. |

## Statements and proof

Let `ℓ, L, W, m, T` be natural numbers with `m * L ≤ W < (m + 1) * ℓ`.
For any type of vectors, `equalFloor_cut` identifies the prefix and unread
suffix with `take m` and `drop m`. Assume also `ℓ ≤ L` and `1 ≤ m`.
In any nontrivial real normed space with `C ≥ 0`, `equalFloor_isGreatest`
gives the exact L2 sensitivity `C √(4 T)`, including at `T = 0`.

Under the same length and budget conditions, take a nontrivial finite
dimensional real inner product space with its Borel sets. Let `C > 0` and
add isotropic Gaussian noise of standard deviation `σ > 0`. For real `μ`
with `T > 0` or `μ ≥ 0`, `equalFloor_gdp_iff` gives μ-GDP if and only if
`C √(4 T) / σ ≤ μ`. Here `σ` is the standard deviation itself. In
`SuccessiveBatches.slot_gdp_iff` the standard deviation is `σ C`.

In any nontrivial real normed space with `C > 0`, for `W = 4`, `ℓ = L = 2`
and `T = 2`, `equalFloor_strict` gives the attained value `C √8` and proves
it is strictly below the `slot_min_sens` bound `C √13`. Here all rows have the
same length, so a change of units and `slot_isGreatest` also give `C √8`.
An example with different lengths is `W = 8, ℓ = 3, L = 4, T = 2`. There
`equalFloor_isGreatest` gives `C √8`, and the `slot_min_sens` bound is `C √25`
(the number 25 is arithmetic, not a theorem of this file).

Changing all lengths to one and the budget to `m` preserves adjacency and
all slot sums. In the other direction, assigning length `ℓ` to every row
does the same. The sets of distances coincide. The unit length case of
`SuccessiveBatches.slot_isGreatest` supplies both the bound and attainment.
The Gaussian mechanism theorem then gives the privacy threshold for positive
slot counts. At zero slots the sensitivity bound alone suffices.

## Scope (not in Lean)

This is a small completion of `SuccessiveTokenBatches.lean`. The conditions
say that `W / L` and `W / ℓ` have the same floor `m ≥ 1` (equal floors). They force
`L / ℓ < (m + 1) / m`. So the case is narrow for large `m`, and for `m = 1`
the lengths can differ by a factor of almost two. For `m = 1` the bound of
`slot_min_sens` already has the same value `C √(4 T)`. For
`1 ≤ ℓ ≤ L ≤ W` and `T ≥ 1` with different floors the exact value was larger
than `C √(4 T)` in all numerical tests (`W ≤ 60`, `T ≤ 8`).
The practical advice is unchanged: assign each record to a slot
independently of the other records.
A single insertion can still affect every released slot.
The proof does not cover adaptive vectors, padded costs or visible counts.

For a general minimum length with `1 ≤ ℓ ≤ L ≤ W` and `T ≥ 1`, a two-branch
recursion for the exact sensitivity has been checked by hand and numerically.
It is not in Lean. For `L ≥ 2ℓ`, `W ≤ 80` and `T ≤ 20` the bound from
`slot_min_sens` was at most 10.3% above the value of this recursion
(numerical). The largest gap occurs at `T = 2`, for example at
`W = 8, ℓ = 2, L = 4`, with squared coefficients 37 and 45.

## Prior work (not in Lean)

The displacement effect is KNOWN. *Tighter Privacy Analysis for Truncated
Poisson Sampling* (arXiv 2508.15089v1, Section 3.1) and *Counting on Dummies*
(arXiv 2610.42139v1, Section 1) explain how truncation of one batch can
replace one gradient with another. *Utility-Preserving Differentially
Private Data Releases Via Individual Ranking Microaggregation*
(arXiv 1512.02897, Lemma 1) replaces one value in a sorted list and follows
the shift of one boundary value through consecutive groups. It bounds the sum
of the changes of the group means, not a vector of clipped sums. The library's
`sorted_isGreatest` gives `C √(4 n + 1)` for `n` full blocks of a fixed number
of rows and a final remainder. The exact equal floors statement was NOT FOUND
in our search of 30 December 2026. It FOLLOWS EASILY from the fixed row
count and the unit length result.
-/

namespace DPLean.EqualFloorBatches

open TokenBudgetLoader SuccessiveBatches

variable {ℓ L W m : ℕ} {E : Type*}

private theorem prefix_of_floor_bounds (hfit : m * L ≤ W) (hstop : W < (m + 1) * ℓ)
    (xs : List (TokenRow ℓ L E)) : tokenPrefix W xs = xs.take m := by
  induction m generalizing W xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hx : W < x.size := (show W < ℓ by simpa using hstop).trans_le x.bounds.1
      rw [tokenPrefix, ite_eq_right (not_le.mpr hx), List.take_zero]
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Nat.succ_mul] at hfit hstop
      obtain ⟨hlo, hhi⟩ := x.bounds
      rw [tokenPrefix, ite_eq_left (by omega), List.take_succ_cons,
        ih (W := W - x.size) (by omega) (by omega)]

/-- The greedy cut takes up to `m` rows and leaves the rest, even for a short list. -/
theorem equalFloor_cut (hfit : m * L ≤ W) (hstop : W < (m + 1) * ℓ)
    (xs : List (TokenRow ℓ L E)) :
    tokenPrefix W xs = xs.take m ∧ rest W xs = xs.drop m := by
  have hp := prefix_of_floor_bounds hfit hstop xs
  refine ⟨hp, ?_⟩
  rw [rest, hp, List.length_take]
  rcases le_total m xs.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_eq_nil_of_le h, List.drop_length]

section Distances

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℝ}

private theorem floor_distances_subset {a b V : ℕ} (hab : a ≤ b)
    (hfit : m * L ≤ W) (hstop : W < (m + 1) * ℓ)
    (hfit' : m * b ≤ V) (hstop' : V < (m + 1) * a) (C : ℝ) (T : ℕ) :
    loaderDistances (TokenAdj (E := E) ℓ L) (slotSums C W T) ⊆
      loaderDistances (TokenAdj (E := E) a b) (slotSums C V T) := by
  let f : TokenRow ℓ L E → TokenRow a b E := fun z => ⟨a, ⟨le_rfl, hab⟩, z.grad⟩
  have hf : Function.Semiconj (List.map f) (rest W) (rest V) := by
    intro xs
    rw [(equalFloor_cut hfit hstop xs).2, (equalFloor_cut hfit' hstop' _).2, List.map_drop]
  have hs (xs : List (TokenRow ℓ L E)) : slotSums C V T (xs.map f) = slotSums C W T xs := by
    apply PiLp.ext
    intro i
    change rowSum C (tokenPrefix V ((rest V)^[i.val] (xs.map f))) =
      rowSum C (tokenPrefix W ((rest W)^[i.val] xs))
    rw [← hf.iterate_right i.val xs, (equalFloor_cut hfit' hstop' _).1,
      ← List.map_take, (equalFloor_cut hfit hstop _).1, rowSum, List.map_map]
    rfl
  rintro _ ⟨xs, ys, ⟨p, q, z, h⟩, rfl⟩
  refine ⟨xs.map f, ys.map f, ⟨p.map f, q.map f, f z, ?_⟩, by rw [hs, hs]⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- For positive block size the sensitivity is attained for every slot count. -/
theorem equalFloor_isGreatest [Nontrivial E] (hL : ℓ ≤ L) (hm : 1 ≤ m)
    (hfit : m * L ≤ W) (hstop : W < (m + 1) * ℓ) (T : ℕ) (hC : 0 ≤ C) :
    IsGreatest (loaderDistances (TokenAdj (E := E) ℓ L) (slotSums C W T))
      (C * Real.sqrt (4 * T)) := by
  have h₁ : m * 1 ≤ m := by simp
  have h₂ : m < (m + 1) * 1 := by simp
  have he : loaderDistances (TokenAdj (E := E) ℓ L) (slotSums C W T) =
      loaderDistances (TokenAdj (E := E) 1 1) (slotSums C m T) :=
    Set.Subset.antisymm (floor_distances_subset le_rfl hfit hstop h₁ h₂ C T)
      (floor_distances_subset hL h₁ h₂ hfit hstop C T)
  rw [he]
  have hd (i : ℕ) : disp m 1 i = 1 := by simp [disp, min_eq_right hm]
  have hg := slot_isGreatest (E := E) le_rfl hm T hC
  simp only [hd, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hg
  convert hg using 3
  ring

end Distances

section Gaussian

variable {T : ℕ} {C σ μ : ℝ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Release the slot sums with isotropic Gaussian noise of standard deviation `σ`. -/
noncomputable def equalFloorRelease (C : ℝ) (W T : ℕ) (hσ : 0 < σ) :=
  (ShiftNoise.ofGDP (isoGaussian (PiLp 2 (fun _ : Fin T => E)) σ)
    σ hσ (isoGaussian_isGDPNoise hσ)).mech (slotSums (ℓ := ℓ) (L := L) C W T)

/-- All real GDP parameters are allowed for positive slot counts.
At zero slots the equivalence uses nonnegative parameters. -/
theorem equalFloor_gdp_iff [Nontrivial E] (hL : ℓ ≤ L) (hm : 1 ≤ m)
    (hfit : m * L ≤ W) (hstop : W < (m + 1) * ℓ) (hC : 0 < C)
    (hσ : 0 < σ) (h : 0 < T ∨ 0 ≤ μ) :
    DP (TokenAdj ℓ L) (Curve.gdp μ) (equalFloorRelease (E := E) C W T hσ) ↔
      C * Real.sqrt (4 * T) / σ ≤ μ := by
  obtain ⟨ha, hub⟩ := equalFloor_isGreatest (E := E) hL hm hfit hstop T hC.le
  have hf : Sens (TokenAdj (E := E) ℓ L) (C * Real.sqrt (4 * T)) (slotSums C W T) :=
    fun x y hxy => hub ⟨x, y, hxy, rfl⟩
  by_cases hT : 0 < T
  · exact gaussian_mechanism_gdp_iff hσ (by positivity) hf ha
  have hμ : C * Real.sqrt (4 * T) / σ ≤ μ := by
    simpa [show T = 0 by omega] using h.resolve_left hT
  exact iff_of_true ((gaussian_mechanism_gdp_iso hσ hf).mono (Curve.gdp_mono hμ)) hμ

end Gaussian

/-- For two slots of two rows each and positive radius, the exact sensitivity is
strictly below the bound of `slot_min_sens`. All rows have length two here. -/
theorem equalFloor_strict [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {C : ℝ} (hC : 0 < C) :
    let A := ∑ i : Fin 2, ((dispMin 4 2 2 i : ℝ) + dispMin 4 2 2 (i.val + 1)) ^ 2
    IsGreatest (loaderDistances (TokenAdj (E := E) 2 2) (slotSums C 4 2))
      (C * Real.sqrt 8) ∧ A = 13 ∧ C * Real.sqrt 8 < C * Real.sqrt A := by
  intro A
  have hA : A = 13 := by norm_num [A, Fin.sum_univ_succ, dispMin, min_def]
  refine ⟨?_, hA, ?_⟩
  · have hg := equalFloor_isGreatest (E := E) (ℓ := 2) (L := 2) (W := 4) (m := 2)
      le_rfl (by decide) (by decide) (by decide) 2 hC.le
    norm_num at hg
    exact hg
  · rw [hA]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hC

end DPLean.EqualFloorBatches
