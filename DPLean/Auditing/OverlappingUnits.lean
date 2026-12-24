import DPLean.Auditing.UserLevel

/-!
# One-run auditing with two overlapping privacy units: the exact bounds for a 2 × 2 grid

Clinical text has more than one natural privacy unit: a note belongs to a patient (a "user") and to a hospital. A model card can
state one guarantee for each unit. This file computes what an auditor can test when both guarantees hold, in the smallest case.

The setting. There are two users and two hospitals, and one canary for each pair (user, hospital). So there are four independent
uniform secret bits `s u h`. The mechanism is `ε₁`-DP for the replacement of the two bits of one user (`UserSecretDP`), and
`ε₂`-DP for the replacement of the two bits of one hospital (`ColSecretDP`). Write `a = e^ε₁`, `b = e^ε₂`, and `W` for the number
of correct guesses (`gridCorrect`). A hospital has two cells, in two users, so the first guarantee gives the second one with
`ε₂ = 2 ε₁` (`UserSecretDP.colSecretDP`). The interesting range is `ε₁ ≤ ε₂ ≤ 2 ε₁`.

The exact maxima over all mechanisms with both guarantees and all auditors:

* the mean of `W`: `gridMean a b` (`grid_mean_le`, `grid_mean_attained`);
* `P[W ≥ 1]`: `gridTail1 a b` (`grid_tail1_le`, `grid_tail1_attained`);
* `P[W ≥ 2]`: `gridTail2 a` (`grid_tail2_le`, `grid_tail2_attained`);
* `P[W ≥ 3]`: `gridTail3 a` (`grid_tail3_le`, `grid_tail3_attained`);
* `P[W ≥ 4]`: `gridTail4 a b` (`grid_tail4_le`, `grid_tail4_attained`).

With the user guarantee alone the maxima are the same expressions at `b = a²` (`userAudit_grid_mean_le` and the theorems after
it; `gridMean_sq`, `gridTail1_sq`, `gridTail4_sq` give the simple forms `4 (1 + a) / (3 + a)`, `1 - 1 / (1 + 3 a)²` and
`a² / (3 + a)²`).

So, in the range `ε₁ ≤ ε₂ ≤ 2 ε₁`, the second guarantee gives a strictly smaller exact maximum for `P[W ≥ 1]` and for
`P[W ≥ 4]` if `b < a²`, and for the mean if `b < a²` and `a > 1` (`gridMean_lt`, `gridTail1_lt`, `gridTail4_lt`); at `b = a²` the
values are the same. For `ε₂ > 2 ε₁` the hospital guarantee follows from the user guarantee, and the exact maxima are the values at
`b = a²`. With the original larger `b` the upper bounds of this file are still true; the bounds for `P[W ≥ 2]` and `P[W ≥ 3]` stay
sharp, and the bounds for `P[W ≥ 1]`, for `P[W ≥ 4]` and (if `a > 1`) for the mean are not sharp.
For `P[W ≥ 2]` and `P[W ≥ 3]` a hospital guarantee with `ε₂ ≥ ε₁` does not help at all:
the bounds `grid_tail2_le` and `grid_tail3_le` use only the user guarantee, and they are attained by mechanisms that are also
`ε₁`-DP for the replacement of one hospital. (If `ε₂ < ε₁`, the hospital guarantee is the stronger one. On paper, the transposition
of the grid exchanges the two roles; this file has no theorem for that step.)

The value `gridTail2 3 = 39/44` is the example of `DPLean.Auditing.UserLevelExample`; here `e^ε` is a parameter.

Earlier work. One-run auditing is from Steinke, Nasr and Jagielski (arXiv 2305.08846). Training with records that belong to
several users is the model of Ganesh, McKenna and McMahan (arXiv 2503.03622). The values for `P[W ≥ 4]` and `P[W ≥ 1]` also follow
from a distance argument of Alvim et al. (arXiv 1109.6761): for equal budgets directly, for unequal budgets by the same argument
with the costs `1, a, b, a²` and the multiplicities `1, 6, 2, 7`. Xu and Zhao (arXiv 2511.10226) describe the extreme points of the
feasible posteriors of pure DP. In a search on 24 December 2026 we did not find the five maxima together, with the statement that a
hospital guarantee with `ε₂ ≥ ε₁` does not change the two middle maxima.

Limits. Pure DP only. Two users, two hospitals, one canary for each cell. The bounds are for uniform independent secret bits.
-/

open MeasureTheory Finset

namespace DPLean

variable {υ : Type*} [Fintype υ] [DecidableEq υ] {k : ℕ}

/-- `ε`-DP for the replacement of the secret bits of one column: the bit `s u h` of each user `u`, for one fixed `h` (for example
one hospital). The definition is only the inequality for the events. -/
def ColSecretDP {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (M : (υ → Fin k → Bool) → Measure Ω) : Prop :=
  ∀ s (h : Fin k) (a : υ → Bool) S, MeasurableSet S →
    (M s).real S ≤ Real.exp ε * (M fun u => Function.update (s u) h (a u)).real S

/-- For two users, the user-level guarantee with `ε` gives the column-level guarantee with `2 ε`: a column has one bit in each
of the two users. -/
theorem UserSecretDP.colSecretDP {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {M : (Fin 2 → Fin k → Bool) → Measure Ω}
    (hM : UserSecretDP ε M) : ColSecretDP (2 * ε) M := by
  intro s h a S hS
  have e : (fun u => Function.update (s u) h (a u)) =
      Function.update (Function.update s 0 (Function.update (s 0) h (a 0))) 1 (Function.update (s 1) h (a 1)) := by
    funext u
    fin_cases u <;> simp
  have h1 := hM s 0 (Function.update (s 0) h (a 0)) S hS
  have h2 := hM (Function.update s 0 (Function.update (s 0) h (a 0))) 1 (Function.update (s 1) h (a 1)) S hS
  rw [e, two_mul, Real.exp_add, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le)

omit [Fintype υ] [DecidableEq υ] in
/-- A weaker parameter is also correct. -/
theorem ColSecretDP.mono {Ω : Type*} [MeasurableSpace Ω] {ε ε' : ℝ} {M : (υ → Fin k → Bool) → Measure Ω}
    (hM : ColSecretDP ε M) (h : ε ≤ ε') : ColSecretDP ε' M := by
  intro s c a S hS
  exact (hM s c a S hS).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) measureReal_nonneg)

/-- The number of correct guesses in total. -/
def gridCorrect (s g : υ → Fin k → Bool) : ℕ := ∑ u, userCorrect s g u

/-- The largest mean of the number of correct guesses, with `a = e^ε₁` (user) and `b = e^ε₂` (hospital). -/
noncomputable def gridMean (a b : ℝ) : ℝ :=
  4 * (a ^ 2 * b + a ^ 2 + 4 * a * b + 2 * b) / (a ^ 2 * b + 2 * a ^ 2 + 6 * a * b + 7 * b)

/-- The largest probability of at least one correct guess. -/
noncomputable def gridTail1 (a b : ℝ) : ℝ := 1 - 1 / (1 + 6 * a + 2 * b + 7 * a ^ 2)

/-- The largest probability of at least two correct guesses. -/
noncomputable def gridTail2 (a : ℝ) : ℝ := (a ^ 2 + 10 * a) / (a ^ 2 + 10 * a + 5)

/-- The largest probability of at least three correct guesses. -/
noncomputable def gridTail3 (a : ℝ) : ℝ := 5 * a ^ 2 / (5 * a ^ 2 + 10 * a + 1)

/-- The largest probability of four correct guesses. -/
noncomputable def gridTail4 (a b : ℝ) : ℝ := a ^ 2 * b / (a ^ 2 * b + 2 * a ^ 2 + 6 * a * b + 7 * b)

/-! ### The values at `b = a²` (the user guarantee alone) and the strict comparisons -/

theorem gridMean_sq {a : ℝ} (ha : 0 < a) : gridMean a (a ^ 2) = 4 * (1 + a) / (3 + a) := by
  unfold gridMean
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gridTail1_sq (a : ℝ) : gridTail1 a (a ^ 2) = 1 - 1 / (1 + 3 * a) ^ 2 := by
  unfold gridTail1
  congr 2
  ring

theorem gridTail4_sq {a : ℝ} (ha : 0 < a) : gridTail4 a (a ^ 2) = a ^ 2 / (3 + a) ^ 2 := by
  unfold gridTail4
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem gridTail2_three : gridTail2 3 = 39 / 44 := by
  norm_num [gridTail2]

/-- The second guarantee gives a strictly smaller bound for the mean if `b < a²`. -/
theorem gridMean_lt {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (hba : b < a ^ 2) : gridMean a b < gridMean a (a ^ 2) := by
  have ha0 : 0 < a := by linarith
  rw [gridMean_sq ha0, gridMean, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < 4 * ((a - 1) * (a ^ 2 - b)) := by
    have := mul_pos (sub_pos.2 ha) (sub_pos.2 hba)
    linarith
  linear_combination h

theorem gridTail1_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a ^ 2) : gridTail1 a b < gridTail1 a (a ^ 2) := by
  unfold gridTail1
  refine sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) ?_) 1
  linarith

theorem gridTail4_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a ^ 2) : gridTail4 a b < gridTail4 a (a ^ 2) := by
  rw [gridTail4_sq ha, gridTail4, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < 2 * a ^ 2 * (a ^ 2 - b) := mul_pos (by positivity) (sub_pos.2 hba)
  linear_combination h

/-! ### The upper bounds with both guarantees -/

private lemma exp_two_mul_eq (ε : ℝ) : Real.exp (2 * ε) = Real.exp ε ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

/-- The secrets whose agreement with the guesses `g` is given by the four bits `a b` (first user) and `c d` (second user). -/
private def gridSec (g : Fin 2 → Fin 2 → Bool) (a b c d : Bool) : Fin 2 → Fin 2 → Bool :=
  ![![g 0 0 == a, g 0 1 == b], ![g 1 0 == c, g 1 1 == d]]

private lemma gridSec_user_zero (g : Fin 2 → Fin 2 → Bool) (a b c d a' b' : Bool) :
    Function.update (gridSec g a b c d) 0 ![g 0 0 == a', g 0 1 == b'] = gridSec g a' b' c d := by
  funext u i
  fin_cases u <;> simp [gridSec]

private lemma gridSec_user_one (g : Fin 2 → Fin 2 → Bool) (a b c d c' d' : Bool) :
    Function.update (gridSec g a b c d) 1 ![g 1 0 == c', g 1 1 == d'] = gridSec g a b c' d' := by
  funext u i
  fin_cases u <;> simp [gridSec]

private lemma gridSec_col_zero (g : Fin 2 → Fin 2 → Bool) (a b c d a' c' : Bool) :
    (fun u => Function.update (gridSec g a b c d u) 0 ((![g 0 0 == a', g 1 0 == c'] : Fin 2 → Bool) u)) =
      gridSec g a' b c' d := by
  funext u i
  fin_cases u <;> fin_cases i <;> simp [gridSec]

private lemma gridSec_col_one (g : Fin 2 → Fin 2 → Bool) (a b c d b' d' : Bool) :
    (fun u => Function.update (gridSec g a b c d u) 1 ((![g 0 1 == b', g 1 1 == d'] : Fin 2 → Bool) u)) =
      gridSec g a b' c d' := by
  funext u i
  fin_cases u <;> fin_cases i <;> simp [gridSec]

private lemma gridCorrect_gridSec (g : Fin 2 → Fin 2 → Bool) (a b c d : Bool) :
    gridCorrect (gridSec g a b c d) g = a.toNat + b.toNat + (c.toNat + d.toNat) := by
  have h : ∀ x y : Bool, (if x = (x == y) then 1 else 0) = y.toNat := by decide
  rw [gridCorrect, Fin.sum_univ_two, userCorrect, userCorrect, card_filter, card_filter, Fin.sum_univ_two,
    Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h (g 0 0) a) (h (g 0 1) b))
    (congrArg₂ (· + ·) (h (g 1 0) c) (h (g 1 1) d))

private lemma gridCorrect_comm (s g : Fin 2 → Fin 2 → Bool) : gridCorrect s g = gridCorrect g s := by
  simp only [gridCorrect, userCorrect, eq_comm]

/-- A sum over the secrets is a sum over the four agreement bits. -/
private lemma sum_gridSec (g : Fin 2 → Fin 2 → Bool) (f : (Fin 2 → Fin 2 → Bool) → ℝ) :
    ∑ s, f s = ∑ a, ∑ b, ∑ c, ∑ d, f (gridSec g a b c d) := by
  have hb : ∀ x y : Bool, (x == (x == y)) = y := by decide
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 2 → Fin 2 → Bool) :=
    { toFun := fun p => gridSec g p.1 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun s => (g 0 0 == s 0 0, g 0 1 == s 0 1, g 1 0 == s 1 0, g 1 1 == s 1 1)
      left_inv := fun p => by simp [gridSec, hb]
      right_inv := fun s => by
        funext u i
        fin_cases u <;> fin_cases i <;> simp [gridSec, hb] }
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The inequalities of differential privacy (`a` for a user, `b` for a hospital) between the sums over the seven orbits of
patterns of correct guesses: no correct guess (`S0`), one (`S1`), the two bits of one user (`SR`), the two bits of one hospital
(`SC`), a diagonal pair (`SD`), three (`S3`), four (`S4`). -/
private structure GridIneq (a b S0 S1 SR SC SD S3 S4 : ℝ) : Prop where
  o0 : S1 ≤ 4 * a * S0
  r0 : SR ≤ 2 * a * S0
  c0 : SC ≤ 2 * b * S0
  c1 : 2 * SC ≤ a * S1
  d1 : 2 * SD ≤ a * S1
  t1 : S3 ≤ a * S1
  tc : S3 ≤ 2 * a * SC
  td : S3 ≤ 2 * a * SD
  fr : 2 * S4 ≤ a * SR
  fc : 2 * S4 ≤ b * SC
  ft : 4 * S4 ≤ a * S3

/-- **The reduction.** A linear inequality between the seven orbit sums gives a bound for the audit. -/
private lemma grid_audit_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (f : ℕ → ℝ) (m : ℝ)
    (hf : ∀ S0 S1 SR SC SD S3 S4, GridIneq (Real.exp ε₁) (Real.exp ε₂) S0 S1 SR SC SD S3 S4 →
      f 0 * S0 + f 1 * S1 + f 2 * (SR + SC + SD) + f 3 * S3 + f 4 * S4 ≤
        m * (S0 + S1 + (SR + SC + SD) + S3 + S4)) :
    auditMean M G (fun s g => f (gridCorrect s g)) ≤ m := by
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- the guesses give a partition of the outcomes
  have htot : ∑ g, ∑ s, (M s).real (G ⁻¹' {g}) = Fintype.card (Fin 2 → Fin 2 → Bool) := by
    have h1 : ∀ s, ∑ g, (M s).real (G ⁻¹' {g}) = 1 := fun s => by
      rw [sum_measureReal_preimage_singleton univ fun g _ => hG g]
      simp
    rw [sum_comm]
    simp [h1]
  rw [← htot, sum_comm, mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [sum_gridSec g, sum_gridSec g]
  simp only [gridCorrect_gridSec]
  obtain ⟨x, hx⟩ : ∃ x : Bool → Bool → Bool → Bool → ℝ,
      ∀ a b c d, (M (gridSec g a b c d)).real (G ⁻¹' {g}) = x a b c d := ⟨_, fun _ _ _ _ => rfl⟩
  have u0 : ∀ a b c d a' b', x a b c d ≤ Real.exp ε₁ * x a' b' c d := by
    intro a b c d a' b'
    have := hU (gridSec g a b c d) 0 ![g 0 0 == a', g 0 1 == b'] _ (hG g)
    rwa [gridSec_user_zero, hx, hx] at this
  have u1 : ∀ a b c d c' d', x a b c d ≤ Real.exp ε₁ * x a b c' d' := by
    intro a b c d c' d'
    have := hU (gridSec g a b c d) 1 ![g 1 0 == c', g 1 1 == d'] _ (hG g)
    rwa [gridSec_user_one, hx, hx] at this
  have v0 : ∀ a b c d a' c', x a b c d ≤ Real.exp ε₂ * x a' b c' d := by
    intro a b c d a' c'
    have := hH (gridSec g a b c d) 0 ![g 0 0 == a', g 1 0 == c'] _ (hG g)
    rwa [gridSec_col_zero, hx, hx] at this
  have v1 : ∀ a b c d b' d', x a b c d ≤ Real.exp ε₂ * x a b' c d' := by
    intro a b c d b' d'
    have := hH (gridSec g a b c d) 1 ![g 0 1 == b', g 1 1 == d'] _ (hG g)
    rwa [gridSec_col_one, hx, hx] at this
  simp only [hx, Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd]
  have key := hf (x false false false false)
    (x true false false false + x false true false false + x false false true false + x false false false true)
    (x true true false false + x false false true true)
    (x true false true false + x false true false true)
    (x true false false true + x false true true false)
    (x true true true false + x true true false true + x true false true true + x false true true true)
    (x true true true true)
    { o0 := by
        linarith [u0 true false false false false false, u0 false true false false false false,
          u1 false false true false false false, u1 false false false true false false]
      r0 := by linarith [u0 true true false false false false, u1 false false true true false false]
      c0 := by linarith [v0 true false true false false false, v1 false true false true false false]
      c1 := by
        linarith [u0 true false true false false false, u1 true false true false false false,
          u0 false true false true false false, u1 false true false true false false]
      d1 := by
        linarith [u0 true false false true false false, u1 true false false true false false,
          u0 false true true false false false, u1 false true true false false false]
      t1 := by
        linarith [u0 true true true false false false, u0 true true false true false false,
          u1 true false true true false false, u1 false true true true false false]
      tc := by
        linarith [u0 true true true false true false, u0 true true false true false true,
          u1 true false true true true false, u1 false true true true false true]
      td := by
        linarith [u0 true true true false false true, u0 true true false true true false,
          u1 true false true true false true, u1 false true true true true false]
      fr := by linarith [u0 true true true true false false, u1 true true true true false false]
      fc := by linarith [v0 true true true true false false, v1 true true true true false false]
      ft := by
        linarith [u0 true true true true true false, u0 true true true true false true,
          u1 true true true true true false, u1 true true true true false true] }
  linarith

/-- **The mean.** -/
theorem grid_mean_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂)
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ gridMean (Real.exp ε₁) (Real.exp ε₂) := by
  refine grid_audit_le M hU hH G hG (fun n => (n : ℝ)) _ ?_
  intro S0 S1 SR SC SD S3 S4 H
  have hA : 1 ≤ Real.exp ε₁ := Real.one_le_exp h1
  have hAB : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.2 h12
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 ≤ a - 1 := by linarith
  have hJ : 0 ≤ a ^ 2 * b - 2 * a ^ 2 + 3 * a * b + 2 * b := by
    nlinarith [mul_le_mul_of_nonneg_left hAB (sq_nonneg a), mul_le_mul_of_nonneg_left hAB ha0.le,
      mul_nonneg (sq_nonneg a) ha1]
  rw [gridMean, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.r0 (show 0 ≤ 2 * a * (a ^ 2 * b + a ^ 2 + 4 * a * b + 2 * b) by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.t1 (show 0 ≤ a * (3 * a ^ 2 * b + 2 * a ^ 2 + 10 * a * b + b) by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.td (show 0 ≤ a * b * (a - 1) * (a + 3) by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.fr (show 0 ≤ 2 * (a ^ 3 * b + 3 * a ^ 2 * b + a ^ 2 + a * b + 2 * b) by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.fc (show 0 ≤ 2 * a ^ 2 * (a - 1) * (a + 3) by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.ft (mul_nonneg ha1 hJ)
  -- the certificate is for the claim multiplied by `a ^ 2`
  refine le_of_mul_le_mul_left ?_ (show 0 < a ^ 2 by positivity)
  linarith

/-- **At least one correct guess.** -/
theorem grid_tail1_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) ≤ gridTail1 (Real.exp ε₁) (Real.exp ε₂) := by
  refine grid_audit_le M hU hH G hG (fun n => if 1 ≤ n then 1 else 0) _ ?_
  intro S0 S1 SR SC SD S3 S4 H
  have ha0 : 0 < Real.exp ε₁ := Real.exp_pos ε₁
  have hb0 : 0 < Real.exp ε₂ := Real.exp_pos ε₂
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  have hD : 0 < 1 + 6 * a + 2 * b + 7 * a ^ 2 := by positivity
  rw [gridTail1, one_sub_div hD.ne', div_mul_eq_mul_div, le_div_iff₀ hD]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.o0 (show 0 ≤ (3 * a + 2) / 2 by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.r0 (show 0 ≤ (a + 2) / 2 by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.c0 (show 0 ≤ (1 : ℝ) by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.d1 (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.t1 (show 0 ≤ (1 : ℝ) by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.fr (show 0 ≤ (1 / 2 : ℝ) by positivity)
  linarith

/-- **At least two correct guesses.** The bound uses only the user guarantee. -/
theorem grid_tail2_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) ≤ gridTail2 (Real.exp ε) := by
  refine grid_audit_le M hU hU.colSecretDP G hG (fun n => if 2 ≤ n then 1 else 0) _ ?_
  intro S0 S1 SR SC SD S3 S4 H
  have ha0 : 0 < Real.exp ε := Real.exp_pos ε
  generalize Real.exp ε = a at *
  rw [gridTail2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.r0 (show 0 ≤ (a + 10) / 2 by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.c1 (show 0 ≤ (5 / 2 : ℝ) by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.d1 (show 0 ≤ (5 / 2 : ℝ) by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.t1 (show 0 ≤ a + 5 by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.fr (show 0 ≤ (1 / 2 : ℝ) by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.ft (show 0 ≤ (1 : ℝ) by positivity)
  linarith

/-- **At least three correct guesses.** The bound uses only the user guarantee. -/
theorem grid_tail3_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) ≤ gridTail3 (Real.exp ε) := by
  refine grid_audit_le M hU hU.colSecretDP G hG (fun n => if 3 ≤ n then 1 else 0) _ ?_
  intro S0 S1 SR SC SD S3 S4 H
  have ha0 : 0 < Real.exp ε := Real.exp_pos ε
  generalize Real.exp ε = a at *
  rw [gridTail3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.o0 (show 0 ≤ a by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.r0 (show 0 ≤ a / 2 by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.t1 (show 0 ≤ 5 * a + 1 by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.tc (show 0 ≤ 5 * a / 2 by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.td (show 0 ≤ 5 * a / 2 by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.fr (show 0 ≤ (10 * a + 1) / 2 by positivity)
  linarith

/-- **Four correct guesses.** -/
theorem grid_tail4_le {Ω : Type*} [MeasurableSpace Ω] {ε₁ ε₂ : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)]
    (hU : UserSecretDP ε₁ M) (hH : ColSecretDP ε₂ M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) ≤ gridTail4 (Real.exp ε₁) (Real.exp ε₂) := by
  refine grid_audit_le M hU hH G hG (fun n => if 4 ≤ n then 1 else 0) _ ?_
  intro S0 S1 SR SC SD S3 S4 H
  have ha0 : 0 < Real.exp ε₁ := Real.exp_pos ε₁
  have hb0 : 0 < Real.exp ε₂ := Real.exp_pos ε₂
  generalize Real.exp ε₁ = a at *
  generalize Real.exp ε₂ = b at *
  rw [gridTail4, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_num
  have k0 := mul_le_mul_of_nonneg_left H.r0 (show 0 ≤ a * b / 2 by positivity)
  have k1 := mul_le_mul_of_nonneg_left H.t1 (show 0 ≤ a * b by positivity)
  have k2 := mul_le_mul_of_nonneg_left H.td (show 0 ≤ a * b / 2 by positivity)
  have k3 := mul_le_mul_of_nonneg_left H.fr (show 0 ≤ b * (2 * a + 1) / 2 by positivity)
  have k4 := mul_le_mul_of_nonneg_left H.fc (show 0 ≤ a ^ 2 by positivity)
  have k5 := mul_le_mul_of_nonneg_left H.ft (show 0 ≤ b * (2 * a + 3) / 2 by positivity)
  linarith

/-! ### The bounds are attained -/

/-- A finite sum of point masses. -/
private lemma real_sum_pointMass_grid {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- The weight of a pattern of correct guesses, as a function of its orbit (the orbits are as in `GridIneq`). -/
private def gridW (x0 x1 xR xC xD x3 x4 : ℝ) : Bool → Bool → Bool → Bool → ℝ
  | false, false, false, false => x0
  | true, false, false, false | false, true, false, false | false, false, true, false | false, false, false, true => x1
  | true, true, false, false | false, false, true, true => xR
  | true, false, true, false | false, true, false, true => xC
  | true, false, false, true | false, true, true, false => xD
  | true, true, true, false | true, true, false, true | true, false, true, true | false, true, true, true => x3
  | true, true, true, true => x4

private lemma gridW_pos {x0 x1 xR xC xD x3 x4 : ℝ} (h0 : 0 < x0) (h1 : 0 < x1) (hR : 0 < xR) (hC : 0 < xC) (hD : 0 < xD)
    (h3 : 0 < x3) (h4 : 0 < x4) (a b c d : Bool) : 0 < gridW x0 x1 xR xC xD x3 x4 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> assumption

/-- The inequalities of differential privacy for a weight function: `A` for a user and `B` for a hospital. -/
private structure GridFeas (A B : ℝ) (v : Bool → Bool → Bool → Bool → ℝ) : Prop where
  u0 : ∀ a b c d a' b', v a b c d ≤ A * v a' b' c d
  u1 : ∀ a b c d c' d', v a b c d ≤ A * v a b c' d'
  v0 : ∀ a b c d a' c', v a b c d ≤ B * v a' b c' d
  v1 : ∀ a b c d b' d', v a b c d ≤ B * v a b' c d'

/-- **The mechanism of a weight function.** -/
private lemma grid_attained {ε₁ ε₂ A B : ℝ} (hA : Real.exp ε₁ = A) (hB : Real.exp ε₂ = B)
    (v : Bool → Bool → Bool → Bool → ℝ) (hv : ∀ a b c d, 0 < v a b c d) (H : GridFeas A B v) (f : ℕ → ℝ) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => f (gridCorrect s g)) =
        (∑ a, ∑ b, ∑ c, ∑ d, v a b c d * f (a.toNat + b.toNat + (c.toNat + d.toNat))) /
          ∑ a, ∑ b, ∑ c, ∑ d, v a b c d := by
  classical
  subst hA hB
  have : DiscreteMeasurableSpace (Fin 2 → Fin 2 → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ a, ∑ b, ∑ c, ∑ d, v a b c d := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact sum_pos (fun a _ => sum_pos (fun b _ => sum_pos (fun c _ => sum_pos (fun d _ => hv a b c d)
      univ_nonempty) univ_nonempty) univ_nonempty) univ_nonempty
  rw [← hN]
  let w : (Fin 2 → Fin 2 → Bool) → (Fin 2 → Fin 2 → Bool) → ℝ := fun s g =>
    v (s 0 0 == g 0 0) (s 0 1 == g 0 1) (s 1 0 == g 1 0) (s 1 1 == g 1 1) / N
  have h0w : ∀ s g, 0 ≤ w s g := fun s g => (div_pos (hv _ _ _ _) hN0).le
  have hws : ∀ s a b c d, w s (gridSec s a b c d) = v a b c d / N := by
    have hb : ∀ x y : Bool, (x == (x == y)) = y := by decide
    intro s a b c d
    simp [w, gridSec, hb]
  have h1w : ∀ s, ∑ g, w s g = 1 := by
    intro s
    rw [sum_gridSec s]
    simp only [hws, ← sum_div]
    rw [← hN, div_self hN0.ne']
  have hdiv : ∀ {p q r : ℝ}, p ≤ r * q → p / N ≤ r * (q / N) := fun {p q r} h => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hN0.le
  have hdpU : ∀ s u a g, w s g ≤ Real.exp ε₁ * w (Function.update s u a) g := by
    intro s u a g
    fin_cases u
    · exact hdiv (H.u0 _ _ _ _ _ _)
    · exact hdiv (H.u1 _ _ _ _ _ _)
  have hdpH : ∀ s h (a : Fin 2 → Bool) g, w s g ≤ Real.exp ε₂ * w (fun u => Function.update (s u) h (a u)) g := by
    intro s h a g
    fin_cases h
    · exact hdiv (H.v0 _ _ _ _ _ _)
    · exact hdiv (H.v1 _ _ _ _ _ _)
  let M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass_grid (h0w s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0w s g, h1w, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdpU s u a g
    · simp
  · intro s h a S _
    refine (hM s S).trans_le (le_of_le_of_eq ?_
      (congrArg (Real.exp ε₂ * ·) (hM (fun u => Function.update (s u) h (a u)) S)).symm)
    simp only [mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs
    · exact hdpH s h a g
    · simp
  · -- the conditional mean is the same for all secrets
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * f (gridCorrect s g) =
        (∑ a, ∑ b, ∑ c, ∑ d, v a b c d * f (a.toNat + b.toNat + (c.toNat + d.toNat))) / N := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, gridCorrect_comm s]
      rw [sum_gridSec s]
      simp only [hws, gridCorrect_gridSec, div_mul_eq_mul_div, ← sum_div]
    have hc : (Fintype.card (Fin 2 → Fin 2 → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hc

/-- The bound for the mean is attained, for `ε₁ ≤ ε₂ ≤ 2 ε₁`. -/
theorem grid_mean_attained {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = gridMean (Real.exp ε₁) (Real.exp ε₂) := by
  have hA : 1 ≤ Real.exp ε₁ := Real.one_le_exp h1
  have hAB : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.2 h12
  have hBA : Real.exp ε₂ ≤ Real.exp ε₁ ^ 2 := by
    rw [← exp_two_mul_eq]
    exact Real.exp_le_exp.2 h21
  generalize ha : Real.exp ε₁ = a at *
  generalize hb : Real.exp ε₂ = b at *
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- the inequalities of differential privacy for the weights
  have hF : GridFeas a b (gridW b b (a * b) (a ^ 2) b (a * b) (a ^ 2 * b)) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have ha3 : a ^ 2 ≤ a * a ^ 2 := by nlinarith
    have e1 : b ≤ a * b := le_mul_of_one_le_left hb0.le hA
    have e2 : a * b ≤ a * (a * b) := mul_le_mul_of_nonneg_left e1 ha0.le
    have e3 : a * (a * b) ≤ a * (a * (a * b)) := mul_le_mul_of_nonneg_left e2 ha0.le
    have e4 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hAB ha0.le
    have e5 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hAB hb0.le
    have e6 : b * b ≤ a * (b * b) := le_mul_of_one_le_left (by positivity) hA
    have e7 : a * (b * b) ≤ a * (a * (b * b)) := mul_le_mul_of_nonneg_left e6 ha0.le
    have e8 : a * b ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hBA ha0.le
    have e9 : a * (a * b) ≤ a * (b * b) := mul_le_mul_of_nonneg_left e5 ha0.le
    constructor <;> intro p q r s p' q' <;> cases p <;> cases q <;> cases r <;> cases s <;> cases p' <;>
      cases q' <;> simp only [gridW] <;> linarith
  obtain ⟨M, hM, hU, hC, h⟩ := grid_attained ha hb _
    (gridW_pos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    hF (fun n => (n : ℝ))
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, gridW, gridMean]
  norm_num
  field_simp
  ring

theorem grid_tail1_attained {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) = gridTail1 (Real.exp ε₁) (Real.exp ε₂) := by
  have hA : 1 ≤ Real.exp ε₁ := Real.one_le_exp h1
  have hAB : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.2 h12
  have hBA : Real.exp ε₂ ≤ Real.exp ε₁ ^ 2 := by
    rw [← exp_two_mul_eq]
    exact Real.exp_le_exp.2 h21
  generalize ha : Real.exp ε₁ = a at *
  generalize hb : Real.exp ε₂ = b at *
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- the inequalities of differential privacy for the weights
  have hF : GridFeas a b (gridW 1 a a b (a ^ 2) (a ^ 2) (a ^ 2)) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have ha3 : a ^ 2 ≤ a * a ^ 2 := by nlinarith
    have e1 : b ≤ a * b := le_mul_of_one_le_left hb0.le hA
    have e2 : a * b ≤ a * (a * b) := mul_le_mul_of_nonneg_left e1 ha0.le
    have e3 : a * (a * b) ≤ a * (a * (a * b)) := mul_le_mul_of_nonneg_left e2 ha0.le
    have e4 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hAB ha0.le
    have e5 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hAB hb0.le
    have e6 : b * b ≤ a * (b * b) := le_mul_of_one_le_left (by positivity) hA
    have e7 : a * (b * b) ≤ a * (a * (b * b)) := mul_le_mul_of_nonneg_left e6 ha0.le
    have e8 : a * b ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hBA ha0.le
    have e9 : a * (a * b) ≤ a * (b * b) := mul_le_mul_of_nonneg_left e5 ha0.le
    constructor <;> intro p q r s p' q' <;> cases p <;> cases q <;> cases r <;> cases s <;> cases p' <;>
      cases q' <;> simp only [gridW] <;> linarith
  obtain ⟨M, hM, hU, hC, h⟩ := grid_attained ha hb _
    (gridW_pos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    hF (fun n => if 1 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, gridW, gridTail1]
  norm_num
  field_simp
  ring

/-- The bound for at least two correct guesses is attained by a mechanism that is also `ε`-DP for the replacement of one
hospital. So the hospital guarantee does not help for this event, also if it is as strong as the user guarantee. -/
theorem grid_tail2_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 2 ≤ gridCorrect s g then 1 else 0) = gridTail2 (Real.exp ε) := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize ha : Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  -- the inequalities of differential privacy for the weights
  have hF : GridFeas a a (gridW 1 1 a a a a (a ^ 2)) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have ha3 : a ^ 2 ≤ a * a ^ 2 := by nlinarith
    constructor <;> intro p q r s p' q' <;> cases p <;> cases q <;> cases r <;> cases s <;> cases p' <;>
      cases q' <;> simp only [gridW] <;> linarith
  obtain ⟨M, hM, hU, hC, h⟩ := grid_attained ha ha _
    (gridW_pos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    hF (fun n => if 2 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, gridW, gridTail2]
  norm_num
  field_simp
  ring

/-- The bound for at least three correct guesses is attained by a mechanism that is also `ε`-DP for the replacement of one
hospital. -/
theorem grid_tail3_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε M ∧ ColSecretDP ε M ∧
      auditMean M id (fun s g => if 3 ≤ gridCorrect s g then 1 else 0) = gridTail3 (Real.exp ε) := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  generalize ha : Real.exp ε = a at *
  have ha0 : 0 < a := by linarith
  -- the inequalities of differential privacy for the weights
  have hF : GridFeas a a (gridW 1 a a a a (a ^ 2) (a ^ 2)) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have ha3 : a ^ 2 ≤ a * a ^ 2 := by nlinarith
    constructor <;> intro p q r s p' q' <;> cases p <;> cases q <;> cases r <;> cases s <;> cases p' <;>
      cases q' <;> simp only [gridW] <;> linarith
  obtain ⟨M, hM, hU, hC, h⟩ := grid_attained ha ha _
    (gridW_pos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    hF (fun n => if 3 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, gridW, gridTail3]
  norm_num
  field_simp
  ring

theorem grid_tail4_attained {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂) (h21 : ε₂ ≤ 2 * ε₁) :
    ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧
      UserSecretDP ε₁ M ∧ ColSecretDP ε₂ M ∧
      auditMean M id (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) = gridTail4 (Real.exp ε₁) (Real.exp ε₂) := by
  have hA : 1 ≤ Real.exp ε₁ := Real.one_le_exp h1
  have hAB : Real.exp ε₁ ≤ Real.exp ε₂ := Real.exp_le_exp.2 h12
  have hBA : Real.exp ε₂ ≤ Real.exp ε₁ ^ 2 := by
    rw [← exp_two_mul_eq]
    exact Real.exp_le_exp.2 h21
  generalize ha : Real.exp ε₁ = a at *
  generalize hb : Real.exp ε₂ = b at *
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- the inequalities of differential privacy for the weights
  have hF : GridFeas a b (gridW b b (a * b) (a ^ 2) b (a * b) (a ^ 2 * b)) := by
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have ha3 : a ^ 2 ≤ a * a ^ 2 := by nlinarith
    have e1 : b ≤ a * b := le_mul_of_one_le_left hb0.le hA
    have e2 : a * b ≤ a * (a * b) := mul_le_mul_of_nonneg_left e1 ha0.le
    have e3 : a * (a * b) ≤ a * (a * (a * b)) := mul_le_mul_of_nonneg_left e2 ha0.le
    have e4 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hAB ha0.le
    have e5 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hAB hb0.le
    have e6 : b * b ≤ a * (b * b) := le_mul_of_one_le_left (by positivity) hA
    have e7 : a * (b * b) ≤ a * (a * (b * b)) := mul_le_mul_of_nonneg_left e6 ha0.le
    have e8 : a * b ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hBA ha0.le
    have e9 : a * (a * b) ≤ a * (b * b) := mul_le_mul_of_nonneg_left e5 ha0.le
    constructor <;> intro p q r s p' q' <;> cases p <;> cases q <;> cases r <;> cases s <;> cases p' <;>
      cases q' <;> simp only [gridW] <;> linarith
  obtain ⟨M, hM, hU, hC, h⟩ := grid_attained ha hb _
    (gridW_pos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    hF (fun n => if 4 ≤ n then 1 else 0)
  refine ⟨M, hM, hU, hC, h.trans ?_⟩
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, gridW, gridTail4]
  norm_num
  field_simp
  ring

/-! ### The user guarantee alone -/

/-- With the user guarantee alone, the mean of the number of correct guesses is at most `4 (1 + a) / (3 + a)`. -/
theorem userAudit_grid_mean_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (hε : 0 ≤ ε)
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ 4 * (1 + Real.exp ε) / (3 + Real.exp ε) := by
  have h := grid_mean_le hε (by linarith : ε ≤ 2 * ε) M hU hU.colSecretDP G hG
  rwa [exp_two_mul_eq, gridMean_sq (Real.exp_pos ε)] at h

theorem userAudit_grid_tail1_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) ≤ 1 - 1 / (1 + 3 * Real.exp ε) ^ 2 := by
  have h := grid_tail1_le M hU hU.colSecretDP G hG
  rwa [exp_two_mul_eq, gridTail1_sq] at h

theorem userAudit_grid_tail4_le {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (Fin 2 → Fin 2 → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hU : UserSecretDP ε M)
    (G : Ω → Fin 2 → Fin 2 → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) ≤ Real.exp ε ^ 2 / (3 + Real.exp ε) ^ 2 := by
  have h := grid_tail4_le M hU hU.colSecretDP G hG
  rwa [exp_two_mul_eq, gridTail4_sq (Real.exp_pos ε)] at h

/-- The three bounds for the user guarantee alone are attained: take `ε₂ = 2 ε` in the theorems above. -/
theorem userAudit_grid_attained {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => (gridCorrect s g : ℝ)) = 4 * (1 + Real.exp ε) / (3 + Real.exp ε)) ∧
      (∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => if 1 ≤ gridCorrect s g then 1 else 0) = 1 - 1 / (1 + 3 * Real.exp ε) ^ 2) ∧
      ∃ M : (Fin 2 → Fin 2 → Bool) → Measure (Fin 2 → Fin 2 → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretDP ε M ∧
        auditMean M id (fun s g => if 4 ≤ gridCorrect s g then 1 else 0) = Real.exp ε ^ 2 / (3 + Real.exp ε) ^ 2 := by
  have h2 : ε ≤ 2 * ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨M, hM, hU, -, h⟩ := grid_mean_attained hε h2 le_rfl
    exact ⟨M, hM, hU, by rw [h, exp_two_mul_eq, gridMean_sq (Real.exp_pos ε)]⟩
  · obtain ⟨M, hM, hU, -, h⟩ := grid_tail1_attained hε h2 le_rfl
    exact ⟨M, hM, hU, by rw [h, exp_two_mul_eq, gridTail1_sq]⟩
  · obtain ⟨M, hM, hU, -, h⟩ := grid_tail4_attained hε h2 le_rfl
    exact ⟨M, hM, hU, by rw [h, exp_two_mul_eq, gridTail4_sq (Real.exp_pos ε)]⟩

end DPLean
