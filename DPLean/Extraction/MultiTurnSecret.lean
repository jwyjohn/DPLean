import DPLean.Extraction.Maximum
import DPLean.Extraction.OneGuess
import DPLean.Literature.LabelProfile

/-!
# One secret and several adaptive private answers: the exact success of a guess

**Read this first.** This file studies the setting of Theorem 1 of arXiv 2612.07555v2 (9 December 2026). One secret stays fixed during
a session. A mechanism gives `T` answers. Each answer is `ε`-differentially private in the secret, conditional on the earlier answers.
At the end an attacker makes one guess. The theorem bounds the probability of a correct guess.

* **Theorem 1 is valid in this finite model.** The paper requires a conditional Bayes-error floor at every reached history. The average
  of that condition is the hypothesis of `printed_theorem_one`: an unconditional floor. `printed_theorem_one` proves the conclusion of the
  paper from the unconditional floors. `printed_theorem_one_conditional` proves it from the conditional floors of the paper.
* The total-budget term of the theorem is not tight in general. For a uniform secret with `K ≥ 3` values, `T ≥ 2` turns and equal budgets
  `ε > 0`, the exact maximum without floors is strictly smaller than this term (`strict_gap`, `amplify_uniform`). For one turn the two
  values are equal (`optValue_one_uniform`).
* For the parameters of the worked example in Section 5.2 of the paper (`K = 5`, `T = 5`, `ε = 1/2` in each turn), the maximum over all
  mechanisms that satisfy the privacy condition in each turn is between `0.39447843` and `0.39447848` (`example_value`). Each term of the
  printed bound is larger than `0.544` (`printed_bound_example`).

## The setting

| Printed object | Model in this file |
|---|---|
| finite set of secrets, each two secrets adjacent | a finite type `I`; `Fin K` with the prior `uniform K` in the examples |
| release `t`, `ε_t`-DP conditional on the history | `P h i o`: history `h` (list of earlier outputs), secret `i`, output `o`; `IsAdaptiveDP` |
| budget `ε_t` | the likelihood-ratio limit `E t = e^(ε_t)`; the turns have the numbers `0, ..., T - 1` |
| one final guess, known mechanism and prior | `successProb`; the best guess gives `bayesSuccess` |
| conditional error floor `d_j` for release `j`, at each reached history | hypothesis of `printed_theorem_one_conditional` |
| consequence of this floor: an average over the histories | `bayesSuccess j π P ≤ 1 - d j`, the hypothesis of `printed_theorem_one` |
| the external model sees only the releases | no additional output; its answers are post-processing |

The unconditional floor is a weaker hypothesis than the conditional floor. The converse implication can fail.

Each mechanism has a fixed finite output alphabet, which is the same for all secrets and all histories. `IsAdaptiveDP` asks for the
privacy condition at each history. Pure differential privacy gives common support on reachable histories. Channels on unreachable
histories can be completed with a law that does not depend on the secret. This completion argument is not in Lean.

For a probability law `π`, `successSet E T π` contains the success probabilities of all admissible finite adaptive mechanisms and final
guessing rules. The definitions and the recursion accept each real weight vector `π`. The reading as a probability needs `IsLaw π`. The
uniform prior is a probability law for `K ≥ 1`, and the two forms of Theorem 1 have the hypothesis `IsLaw π`.

## The results

1. **The exact recursion, for all `K ≥ 1`, `T`, budgets and weight vectors.** `ray E A` is the vector with the entry `E` on the set `A` and
   `1` outside. `optValue E T u` is defined by recursion: `max_i u_i` for `T = 0`; for `T + 1` it is the maximum of
   `∑_A w_A optValue(T turns, u · ray E A)` over the weights `w ≥ 0` with `∑_A w_A ray E A i = 1` for each `i`. This is one linear program
   with `2^K` variables for each history. `successProb_le` is the upper bound for each adaptive mechanism, `exists_successProb_eq` gives a
   mechanism with this value, and `isGreatest_optValue` is the two together (`isGreatest_optValue_exp` for budgets `ε_t ≥ 0`). These
   theorems assume a nonempty finite set of secrets and likelihood-ratio limits of at least one.
2. **Two turns** (`isGreatest_twoTurn`): for `K ≥ 1` equally likely secrets and the limits `a, b ≥ 1`, the maximum is
   `max_{1 ≤ m ≤ K} m a b / ((b + m - 1) (K + m (a - 1)))`. For `a, b > 1`, `twoTurn_le_succ_iff` determines when the value for `m + 1`
   candidates is at least the value for `m` candidates. For equal limits `E ≥ 1`:
   `2 E² / ((E + 1)(2 E + 1))` for `K = 3` (`isGreatest_three_two`) and `E² / (E + 1)²` for `K = 4` (`isGreatest_four_two`). The order of
   the budgets matters: for `K = 5` the limits `(2, 3)` give `9/20` and `(3, 2)` give `4/9` (`isGreatest_five_two_three`).
3. **The pairwise testing curve is not sufficient.** `pairCurve ε T` is the largest power of a test between two secrets after `T` turns
   with the budget `ε > 0` (`test_le_pairCurve`, `pairCurve_attained`). For a uniform prior and `K ≥ 2`, `pairBound K ε T` is the largest
   success probability among all final decision channels that satisfy this curve for each ordered pair of secrets
   (`isGreatest_pairBound`). These channels need not have a decomposition into the prescribed private turns. For `K ≥ 3`, `T ≥ 2` and a
   common budget `ε > 0`, the maximum over the adaptive mechanisms is strictly smaller than `pairBound K ε T` (`strict_gap`,
   `successProb_lt_pairBound`, and `optValue_lt_pairwise` for each real threshold). `pairBound K ε T` is at most the total-budget bound
   (`pairBound_le_total`). For `K = 3`, `T = 2`, `e^ε = 2` the three values are `8/15 < 5/9 < 2/3`: the exact maximum, the curve bound,
   the total-budget bound (`three_two_example`). For `K = 2` and `ε > 0` the exact maximum is `(1 + δ)/2`, where `δ` is the total variation
   distance between the two laws of `T` binary randomized responses (`optValue_two_secrets`).
4. **The worked example** (`successProb_five_five_le`, `le_optValue_five_five`, `example_value`): `K = 5`, `T = 5`, `ε = 1/2`.

## The proof

*Recursion.* Each column of a private channel is a nonnegative combination of rays (`exists_ray_decomposition`). The value of the remaining
turns is positively homogeneous and subadditive, so a mixture of rays is optimal in each turn. The set of weights is compact.

*Strict gap.* An optimal mechanism can be chosen with staircase columns (rays). Equality in the curve bound would force equality for every
ordered pair of secrets at a common supporting threshold `e^(dε)`, with `d ∈ {-T, -T + 2, ..., T}`. At an interior threshold, take a
first-turn column with a positive weight. It gives equal probabilities to two of three secrets. The equality conditions then require that
the next column with a positive weight has three different entries for the three secrets. A staircase column has only two possible entries.
At the threshold `d = T`, equality contradicts the row sums of the continuation channel. The threshold `d = -T` gives a larger bound than
`d = T`.

*Example, upper bound.* `dualTable` has a dual vector for each state of the reduced recursion. A state is the number of secrets at each
distance from the current leaders. The kernel of Lean checks all column inequalities in integer arithmetic (`decide +kernel`, which adds no
axiom). The limit is `16487213/10^7 ≥ e^(1/2)`. The table has 41 states and 377 column inequalities. These two counts are not Lean theorems.
The audit report `reviews/codex_scan10_lean_audit_d3.md` confirmed them with separate kernel checks.

*Example, lower bound.* `low_step` is one turn of a mechanism that uses a random permutation of a set of each type. The decision tree has
seven states with two or more turns left (a count of the applications of `low_step`, not a Lean theorem). The limit is
`16487212/10^7 ≤ e^(1/2)`.

## Limits

* The maximum is over all mechanisms that satisfy the privacy condition in each turn. A real system can have more constraints (utility, a
  fixed candidate set, a distortion matrix), and then its largest success can be smaller.
* The error floors are not constraints in items 1 to 4. For the parameters of the worked example, the earlier mathematical verification
  (`reviews/codex_scan9_fresh_check.md`) also gives a mechanism that attains the maximum and satisfies the conditional error floors `0.58`
  after the releases 1 to 4 and `0.2` after release 5. That additional result is not in Lean. The upper bound holds with or without the
  floors.
* The general strict-gap theorem assumes equal positive budgets. This file does not establish the corresponding general result for unequal
  budgets. The theorem does not say that equal budgets are necessary for a gap. Numerical example, not in Lean: for `K = 5` and the limits
  `(2, 3)`, the curve of the two binary randomized responses gives the bound `6/11`, and the exact maximum is `9/20`.
* `pairCurve_attained` constructs randomized tests of the number of reports that are equal to a fixed binary label. It uses the two binomial
  laws of independent binary randomized responses. The file does not separately instantiate those responses as an `IsAdaptiveDP` mechanism.
* We have no short closed form for all `K` and `T`. The earlier report also gives an algebraic expression for the worked example; it is not
  in Lean.
* Numerical evaluations, not in Lean, for the worked example: the adaptive maximum is approximately `0.394478449`, the curve bound is
  approximately `0.47594`, the total-budget bound is approximately `0.75282`, and the smallest floor term is approximately `0.54419`.

## Earlier work

The verdicts are those of the referee report `reviews/codex_scan9_fresh_check.md` and of the audit report
`reviews/codex_scan10_lean_audit_d3.md`.

* Theorem 1 with the error floors: KNOWN (arXiv 2612.07555v2, Theorem 1 and Appendix A.3).
* The recursion: FOLLOWS EASILY from the Bellman equation for finite strategies of Boreale and Pampaloni (arXiv 1507.05766v2, Corollary 12)
  and the staircase optimization theorem for one release of Kairouz, Oh and Viswanath (arXiv 1407.1338v3, Theorems 2 and 4).
* The two-turn formula: FOLLOWS EASILY from the result of Ghazi et al. for one turn with each prior (arXiv 2102.06062v2, Theorem 3; in this
  library `Extraction.isGreatest_oneGuess`) and a subset-mass inequality.
* Two secrets, and the binary composition region: KNOWN (Kairouz, Oh and Viswanath, arXiv 1311.0776v4, Theorem 3.3). The profile
  `rrProfile` is in `DPLean.Literature.LabelProfile`. For unequal budgets the audit report names arXiv 1507.03113v2, Theorem 1.5.
* The upper bound for a guess from the pairwise testing curve: KNOWN (Mahloujifar, Melis and Chaudhuri, arXiv 2410.22235v1, Lemma 11).
  The statement that the curve alone permits this value (`isGreatest_pairBound`) uses `Extraction.replace_uniform_iff` of this library.
* The general strict gap for `K ≥ 3` and `T ≥ 2`: NOT FOUND. The certified value of the worked example: NOT FOUND. We did not find an earlier
  proof of the strict gap or an earlier certified evaluation of the five-turn example in the sources that the two reports list.
-/

open Finset

namespace DPLean

namespace MultiTurn

universe u v

variable {I : Type u} [Fintype I] {O : Type v} [Fintype O]

/-! ### Adaptive mechanisms -/

/-- An adaptive mechanism with `T` turns. `P h i o` is the probability of the output `o` if the secret is `i` and the earlier outputs are
`h` (the oldest output is at the head of the list). In the turn after the history `h`, each two secrets have the likelihood-ratio limit
`E h.length`. For `E t = e^(ε_t)` this is `ε_t`-differential privacy conditional on the history. -/
def IsAdaptiveDP (E : ℕ → ℝ) (T : ℕ) (P : List O → I → O → ℝ) : Prop :=
  ∀ h : List O, h.length < T → (∀ i, IsLaw (P h i)) ∧ ∀ i j o, P h i o ≤ E h.length * P h j o

/-- The probability of the transcript `s` if the secret is `i`. -/
def transcriptProb (T : ℕ) (P : List O → I → O → ℝ) (i : I) (s : Fin T → O) : ℝ :=
  ∏ t : Fin T, P ((List.ofFn s).take t) i (s t)

/-- The probability of a correct guess, if `π` is a probability law: the secret has the prior `π`, and `G s` is the law of the guess after
the transcript `s`. The definition accepts each real weight vector `π`. -/
def successProb (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) (G : (Fin T → O) → I → ℝ) : ℝ :=
  ∑ i, π i * ∑ s : Fin T → O, transcriptProb T P i s * G s i

/-- The values of `successProb` for all adaptive mechanisms with `T` turns, the limits `E` and a finite output set, and all laws of the
final guess. If `π` is a probability law (`IsLaw π`), these values are the success probabilities. -/
def successSet (E : ℕ → ℝ) (T : ℕ) (π : I → ℝ) : Set ℝ :=
  {x | ∃ (O : Type u) (_ : Fintype O) (P : List O → I → O → ℝ) (G : (Fin T → O) → I → ℝ),
    IsAdaptiveDP E T P ∧ (∀ s, IsLaw (G s)) ∧ x = successProb T π P G}

/-! ### The recursion -/

/-- The staircase vector of the set `A`: the entry is `E` on `A` and `1` outside. -/
noncomputable def ray (E : ℝ) (A : Finset I) (i : I) : ℝ := by
  classical exact if i ∈ A then E else 1

/-- The weights that make a private channel from the rays: the channel `P i A = w A * ray E A i` has row sums one. -/
def rayWeights (I : Type u) [Fintype I] (E : ℝ) : Set (Finset I → ℝ) :=
  {w | (∀ A, 0 ≤ w A) ∧ ∀ i, ∑ A, w A * ray E A i = 1}

/-- **The recursion.** `optValue E T u` is the largest success with `T` turns left, where `u` is the vector of the (not normalized)
posterior weights. The supremum is attained (`exists_optValue_succ`). -/
noncomputable def optValue : (ℕ → ℝ) → ℕ → (I → ℝ) → ℝ
  | _, 0, u => ⨆ i, u i
  | E, T + 1, u => sSup ((fun w : Finset I → ℝ =>
      ∑ A, w A * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i)) '' rayWeights I (E 0))

omit [Fintype I] in
/-- The entry on the set. -/
theorem ray_mem {E : ℝ} {A : Finset I} {i : I} (h : i ∈ A) : ray E A i = E := by simp [ray, h]

omit [Fintype I] in
/-- The entry outside the set. -/
theorem ray_notMem {E : ℝ} {A : Finset I} {i : I} (h : i ∉ A) : ray E A i = 1 := by simp [ray, h]

omit [Fintype I] in
/-- Each entry is at least one. -/
theorem one_le_ray {E : ℝ} (hE : 1 ≤ E) (A : Finset I) (i : I) : 1 ≤ ray E A i := by
  by_cases h : i ∈ A
  · rwa [ray_mem h]
  · rw [ray_notMem h]

omit [Fintype I] in
/-- Each entry is nonnegative. -/
theorem ray_nonneg {E : ℝ} (hE : 1 ≤ E) (A : Finset I) (i : I) : 0 ≤ ray E A i :=
  zero_le_one.trans (one_le_ray hE A i)

omit [Fintype I] in
/-- A ray satisfies the likelihood-ratio limit. -/
theorem ray_le_mul {E : ℝ} (hE : 1 ≤ E) (A : Finset I) (i j : I) : ray E A i ≤ E * ray E A j := by
  have h1 : ray E A i ≤ E := by
    by_cases h : i ∈ A
    · rw [ray_mem h]
    · rwa [ray_notMem h]
  have := one_le_ray hE A j
  nlinarith

/-- The point mass on the empty set is feasible. -/
private lemma rayWeights_nonempty (E : ℝ) : (rayWeights I E).Nonempty := by
  classical
  refine ⟨fun A => if A = ∅ then 1 else 0, fun A => by dsimp only; split_ifs <;> norm_num, fun i => ?_⟩
  rw [Finset.sum_eq_single ∅]
  · simp [ray]
  · intro A _ hA
    simp [hA]
  · simp

private lemma isCompact_rayWeights [Nonempty I] {E : ℝ} (hE : 1 ≤ E) : IsCompact (rayWeights I E) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter ?_ ?_
    · have : {w : Finset I → ℝ | ∀ A, 0 ≤ w A} = ⋂ A, {w | 0 ≤ w A} := by ext; simp
      change IsClosed {w : Finset I → ℝ | ∀ A, 0 ≤ w A}
      rw [this]
      exact isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)
    · change IsClosed {w : Finset I → ℝ | ∀ i, ∑ A, w A * ray E A i = 1}
      have : {w : Finset I → ℝ | ∀ i, ∑ A, w A * ray E A i = 1}
          = ⋂ i, {w | ∑ A, w A * ray E A i = 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_Icc (0 : Finset I → ℝ) 1).subset ?_
    rintro w ⟨hw0, hw1⟩
    refine ⟨fun A => hw0 A, fun A => ?_⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    have h1 : w A * ray E A i ≤ ∑ B, w B * ray E B i :=
      Finset.single_le_sum (f := fun B => w B * ray E B i)
        (fun B _ => mul_nonneg (hw0 B) (ray_nonneg hE B i)) (mem_univ A)
    rw [hw1 i] at h1
    have h2 := mul_le_mul_of_nonneg_left (one_le_ray hE A i) (hw0 A)
    simp only [Pi.one_apply]
    linarith

/-- The largest value in the recursion is attained. -/
theorem exists_optValue_succ [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u : I → ℝ) :
    ∃ w ∈ rayWeights I (E 0), optValue E (T + 1) u
        = ∑ A, w A * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i) := by
  have hc : IsCompact ((fun w : Finset I → ℝ =>
      ∑ A, w A * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i)) '' rayWeights I (E 0)) :=
    (isCompact_rayWeights (hE 0)).image (by fun_prop)
  obtain ⟨w, hw, h⟩ := hc.sSup_mem ((rayWeights_nonempty (E 0)).image _)
  exact ⟨w, hw, h.symm⟩

/-- Each choice of the weights gives a lower bound for the recursion. -/
theorem le_optValue_succ [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u : I → ℝ)
    {w : Finset I → ℝ} (hw : w ∈ rayWeights I (E 0)) :
    ∑ A, w A * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i) ≤ optValue E (T + 1) u := by
  have hc : IsCompact ((fun w : Finset I → ℝ =>
      ∑ A, w A * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i)) '' rayWeights I (E 0)) :=
    (isCompact_rayWeights (hE 0)).image (by fun_prop)
  exact le_csSup hc.bddAbove ⟨w, hw, rfl⟩

omit [Fintype I] in
private lemma optValue_zero_le [Nonempty I] {E : ℕ → ℝ} [Fintype I] {u : I → ℝ} {c : ℝ} (h : ∀ i, u i ≤ c) :
    optValue E 0 u ≤ c := ciSup_le h

private lemma le_optValue_zero {E : ℕ → ℝ} (u : I → ℝ) (i : I) : u i ≤ optValue E 0 u :=
  Finite.le_ciSup u i

/-- The recursion is positively homogeneous. -/
theorem optValue_smul [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u : I → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    optValue E T (fun i => c * u i) = c * optValue E T u := by
  induction T generalizing E u with
  | zero => exact (Real.mul_iSup_of_nonneg hc u).symm
  | succ T ih =>
    have e : ∀ A : Finset I, optValue (fun t => E (t + 1)) T (fun i => c * u i * ray (E 0) A i)
        = c * optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i) := by
      intro A
      rw [← ih (fun t => hE (t + 1))]
      simp only [mul_assoc]
    apply le_antisymm
    · obtain ⟨w, hw, h⟩ := exists_optValue_succ hE T (fun i => c * u i)
      rw [h]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_optValue_succ hE T u hw) hc)
      rw [mul_sum]
      exact sum_congr rfl fun A _ => by rw [e]; ring
    · obtain ⟨w, hw, h⟩ := exists_optValue_succ hE T u
      rw [h]
      refine le_trans (le_of_eq ?_) (le_optValue_succ hE T (fun i => c * u i) hw)
      rw [mul_sum]
      exact sum_congr rfl fun A _ => by rw [e]; ring

/-- The recursion is subadditive. -/
theorem optValue_add_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u v : I → ℝ) :
    optValue E T (fun i => u i + v i) ≤ optValue E T u + optValue E T v := by
  induction T generalizing E u v with
  | zero => exact optValue_zero_le fun i => add_le_add (le_optValue_zero u i) (le_optValue_zero v i)
  | succ T ih =>
    obtain ⟨w, hw, h⟩ := exists_optValue_succ hE T (fun i => u i + v i)
    rw [h]
    refine le_trans ?_ (add_le_add (le_optValue_succ hE T u hw) (le_optValue_succ hE T v hw))
    rw [← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 A)
    simp only [add_mul]
    exact ih (fun t => hE (t + 1)) _ _

/-- The value of the zero vector is zero. -/
theorem optValue_zero_vec [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) :
    optValue E T (fun _ : I => 0) = 0 := by
  have := optValue_smul hE T (fun _ : I => 0) (le_refl (0 : ℝ))
  simpa using this

/-- Subadditivity for a finite combination with nonnegative coefficients. -/
theorem optValue_sum_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (v : ι → I → ℝ) :
    optValue E T (fun i => ∑ a ∈ s, c a * v a i) ≤ ∑ a ∈ s, c a * optValue E T (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [optValue_zero_vec hE]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    refine (optValue_add_le hE T _ _).trans (add_le_add (le_of_eq ?_) (ih fun b hb => hc b (mem_insert_of_mem hb)))
    exact optValue_smul hE T _ (hc a (mem_insert_self a s))

/-- The recursion is monotone in the weights. -/
theorem optValue_mono [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) {u v : I → ℝ} (h : ∀ i, u i ≤ v i) :
    optValue E T u ≤ optValue E T v := by
  induction T generalizing E u v with
  | zero => exact optValue_zero_le fun i => (h i).trans (le_optValue_zero v i)
  | succ T ih =>
    obtain ⟨w, hw, e⟩ := exists_optValue_succ hE T u
    rw [e]
    refine le_trans (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (hw.1 A)) (le_optValue_succ hE T v hw)
    exact ih (fun t => hE (t + 1)) fun i => mul_le_mul_of_nonneg_right (h i) (ray_nonneg (hE 0) A i)

/-! ### Columns -/

/-- **The columns of a private channel.** A nonnegative vector with the likelihood-ratio limit `E` is a nonnegative combination of rays. -/
theorem exists_ray_decomposition [Nonempty I] {E : ℝ} (hE : 1 ≤ E) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i j, x i ≤ E * x j) :
    ∃ c : Finset I → ℝ, (∀ A, 0 ≤ c A) ∧ ∀ i, ∑ A, c A * ray E A i = x i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
  rcases eq_or_lt_of_le hE with rfl | hE1
  · -- all entries are equal
    refine ⟨fun A => if A = ∅ then x i₀ else 0, fun A => ?_, fun i => ?_⟩
    · dsimp only; split_ifs <;> [exact hx i₀; exact le_rfl]
    · have : x i = x i₀ := le_antisymm (by simpa using h i i₀) (hi₀ i)
      simp [ray, this]
  rcases eq_or_lt_of_le (hx i₀) with h0 | h0
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    have : x i ≤ 0 := by simpa [← h0] using h i i₀
    simp [le_antisymm this (hx i)]
  have hE0 : 0 < E - 1 := by linarith
  set q : I → ℝ := fun i => (x i / x i₀ - 1) / (E - 1) with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    div_nonneg (sub_nonneg.2 ((one_le_div h0).2 (hi₀ i))) hE0.le
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    rw [hq, div_le_one hE0]
    have : x i / x i₀ ≤ E := (div_le_iff₀ h0).2 (h i i₀)
    linarith
  refine ⟨fun A => x i₀ * ((∏ j ∈ A, q j) * ∏ j ∈ univ \ A, (1 - q j)), fun A => ?_, fun i => ?_⟩
  · exact mul_nonneg h0.le (mul_nonneg (prod_nonneg fun j _ => hq0 j)
      (prod_nonneg fun j _ => sub_nonneg.2 (hq1 j)))
  · have key := Finset.prod_add (fun j => q j * if j = i then E else 1) (fun j => 1 - q j) (univ : Finset I)
    rw [powerset_univ] at key
    have e1 : ∀ A : Finset I, x i₀ * ((∏ j ∈ A, q j) * ∏ j ∈ univ \ A, (1 - q j)) * ray E A i
        = x i₀ * ((∏ j ∈ A, q j * if j = i then E else 1) * ∏ j ∈ univ \ A, (1 - q j)) := by
      intro A
      rw [prod_mul_distrib, prod_ite_eq' A i (fun _ => E)]
      simp only [ray]
      split_ifs <;> ring
    rw [sum_congr rfl fun A _ => e1 A, ← mul_sum, ← key, Finset.prod_eq_single i]
    · simp only [ite_true]
      have : q i * (E - 1) = x i / x i₀ - 1 := div_mul_cancel₀ _ hE0.ne'
      have h2 : x i₀ * (x i / x i₀) = x i := mul_div_cancel₀ _ h0.ne'
      linear_combination x i₀ * this + h2
    · intro j _ hj
      simp [hj]
    · simp

/-- One private release: the value of the best continuation is at most the next value of the recursion. -/
theorem channel_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u : I → ℝ)
    {P : I → O → ℝ} (hP : ∀ i, IsLaw (P i)) (hdp : ∀ i j o, P i o ≤ E 0 * P j o) :
    ∑ o, optValue (fun t => E (t + 1)) T (fun i => u i * P i o) ≤ optValue E (T + 1) u := by
  choose c hc0 hc using fun o => exists_ray_decomposition (hE 0) (fun i => (hP i).1 o) (fun i j => hdp i j o)
  have hw : (fun A => ∑ o, c o A) ∈ rayWeights I (E 0) := by
    refine ⟨fun A => sum_nonneg fun o _ => hc0 o A, fun i => ?_⟩
    simp only [sum_mul]
    rw [sum_comm]
    simp only [hc, (hP i).2]
  refine le_trans ?_ (le_optValue_succ hE T u hw)
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  refine le_trans (le_of_eq ?_) (optValue_sum_le (fun t => hE (t + 1)) T univ (c o) (fun A _ => hc0 o A) _)
  congr 1
  ext i
  rw [← hc o i, mul_sum]
  exact sum_congr rfl fun A _ => by ring

/-! ### The upper bound for each adaptive mechanism -/

omit [Fintype I] [Fintype O] in
/-- The transcript probability: the first output, then the rest. -/
theorem transcriptProb_cons (T : ℕ) (P : List O → I → O → ℝ) (i : I) (o : O) (s : Fin T → O) :
    transcriptProb (T + 1) P i (Fin.cons o s) = P [] i o * transcriptProb T (fun h => P (o :: h)) i s := by
  unfold transcriptProb
  rw [Fin.prod_univ_succ]
  simp

/-- The success probability: the first output changes the weights, then the rest of the mechanism continues. -/
theorem successProb_succ (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) (G : (Fin (T + 1) → O) → I → ℝ) :
    successProb (T + 1) π P G
      = ∑ o, successProb T (fun i => π i * P [] i o) (fun h => P (o :: h)) (fun s => G (Fin.cons o s)) := by
  unfold successProb
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => O).sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_assoc, mul_sum (s := univ) (a := P [] i o)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have : (Fin.consEquiv fun _ : Fin (T + 1) => O) (o, s) = Fin.cons o s := rfl
  rw [this, transcriptProb_cons, mul_assoc]

omit [Fintype I] in
/-- The mechanism after the output `o` of the first turn. -/
theorem IsAdaptiveDP.tail {E : ℕ → ℝ} {T : ℕ} {P : List O → I → O → ℝ} (h : IsAdaptiveDP E (T + 1) P) (o : O) :
    IsAdaptiveDP (fun t => E (t + 1)) T (fun l => P (o :: l)) := fun l hl => by
  have := h (o :: l) (by simpa using hl)
  simpa using this

/-- **The upper bound for each adaptive mechanism**, for each finite output set in any universe. -/
theorem successProb_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {T : ℕ} {π : I → ℝ}
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) {G : (Fin T → O) → I → ℝ} (hG : ∀ s, IsLaw (G s)) :
    successProb T π P G ≤ optValue E T π := by
  induction T generalizing E π P with
  | zero =>
    unfold successProb transcriptProb
    simp only [univ_unique, sum_singleton, univ_eq_empty, prod_empty, one_mul]
    calc ∑ i, π i * G default i ≤ ∑ i, optValue E 0 π * G default i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_optValue_zero π i) ((hG _).1 i)
      _ = optValue E 0 π := by rw [← mul_sum, (hG _).2, mul_one]
  | succ T ih =>
    have h0 := hP [] (by simp)
    rw [successProb_succ]
    refine le_trans (sum_le_sum fun o _ => ?_) (channel_le hE T π h0.1 h0.2)
    exact ih (fun t => hE (t + 1)) (hP.tail o) (fun s => hG _)

/-! ### Attainment -/

/-- **Attainment.** There is an adaptive mechanism with the value of the recursion. Its outputs are sets of secrets. -/
theorem exists_successProb_eq [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (π : I → ℝ) :
    ∃ (P : List (Finset I) → I → Finset I → ℝ) (G : (Fin T → Finset I) → I → ℝ),
      IsAdaptiveDP E T P ∧ (∀ s, IsLaw (G s)) ∧ successProb T π P G = optValue E T π := by
  classical
  induction T generalizing E π with
  | zero =>
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := π)
    refine ⟨fun _ _ _ => 0, fun _ i => if i = i₀ then 1 else 0, fun h hh => by simp at hh, fun _ => ⟨fun i => ?_, by simp⟩, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · unfold successProb transcriptProb
      simpa [optValue] using hi₀
  | succ T ih =>
    obtain ⟨w, hw, h⟩ := exists_optValue_succ hE T π
    choose P G hP hG hv using fun A : Finset I =>
      ih (fun t => hE (t + 1)) (fun i => π i * ray (E 0) A i)
    let P' : List (Finset I) → I → Finset I → ℝ := fun l i B =>
      match l with
      | [] => w B * ray (E 0) B i
      | A :: l => P A l i B
    refine ⟨P', fun s => G (s 0) (Fin.tail s), ?_, fun s => hG _ _, ?_⟩
    · intro l hl
      match l with
      | [] =>
        refine ⟨fun i => ⟨fun B => mul_nonneg (hw.1 B) (ray_nonneg (hE 0) B i), hw.2 i⟩, fun i j B => ?_⟩
        have := mul_le_mul_of_nonneg_left (ray_le_mul (hE 0) B i j) (hw.1 B)
        simp only [P', List.length_nil]
        linarith
      | A :: l => simpa using hP A l (by simpa using hl)
    · rw [successProb_succ, h]
      refine sum_congr rfl fun A _ => ?_
      rw [← hv A]
      simp only [P', Fin.cons_zero, Fin.tail_cons, successProb, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
      ring

/-- **The exact recursion.** `optValue E T π` is the largest value of `successProb` over all adaptive mechanisms with `T` turns and the
likelihood-ratio limits `E t ≥ 1`, for each real weight vector `π`. If `π` is a probability law, this value is the largest probability of a
correct guess. -/
theorem isGreatest_optValue [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (π : I → ℝ) :
    IsGreatest (successSet E T π) (optValue E T π) := by
  constructor
  · obtain ⟨P, G, hP, hG, h⟩ := exists_successProb_eq hE T π
    exact ⟨Finset I, inferInstance, P, G, hP, hG, h.symm⟩
  · rintro x ⟨O, _, P, G, hP, hG, rfl⟩
    exact successProb_le hE hP hG

/-- **The exact recursion for budgets `ε t ≥ 0`.** -/
theorem isGreatest_optValue_exp [Nonempty I] {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) (π : I → ℝ) :
    IsGreatest (successSet (fun t => Real.exp (ε t)) T π) (optValue (fun t => Real.exp (ε t)) T π) :=
  isGreatest_optValue (fun t => Real.one_le_exp (hε t)) T π

/-! ### Dual certificates -/

private lemma sum_rayWeights_le [Nonempty I] {E : ℝ} (hE : 1 ≤ E) {w : Finset I → ℝ} (hw : w ∈ rayWeights I E) :
    ∑ A, w A ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← hw.2 i]
  exact sum_le_sum fun A _ => le_mul_of_one_le_right (hw.1 A) (one_le_ray hE A i)

/-- **Weak duality for one turn.** A dual vector `y` and a constant `s ≥ 0` that dominate each ray give an upper bound. -/
theorem optValue_succ_le_of_dual [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u y : I → ℝ) {s : ℝ}
    (hs : 0 ≤ s)
    (h : ∀ A : Finset I, optValue (fun t => E (t + 1)) T (fun i => u i * ray (E 0) A i) ≤ s + ∑ i, y i * ray (E 0) A i) :
    optValue E (T + 1) u ≤ s + ∑ i, y i := by
  obtain ⟨w, hw, e⟩ := exists_optValue_succ hE T u
  rw [e]
  calc _ ≤ ∑ A, w A * (s + ∑ i, y i * ray (E 0) A i) :=
        sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (hw.1 A)
    _ = (∑ A, w A) * s + ∑ i, y i * ∑ A, w A * ray (E 0) A i := by
        simp only [mul_add, sum_add_distrib, sum_mul, mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun A _ => by ring
    _ ≤ s + ∑ i, y i := by
        simp only [hw.2, mul_one]
        have := mul_le_mul_of_nonneg_right (sum_rayWeights_le (hE 0) hw) hs
        linarith

/-! ### One turn -/

/-- **One turn, upper bound**, for weights that are not normalized: `c` is an upper bound if
`c ≥ E 0 * ∑_{i ∈ S} u i / (E 0 + |S| - 1)` for each nonempty set `S`. -/
theorem optValue_one_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {u : I → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : Finset I, S.Nonempty → E 0 * ∑ i ∈ S, u i ≤ c * (E 0 + S.card - 1)) :
    optValue E 1 u ≤ c := by
  classical
  have hb := hE 0
  have h1 : ∀ i, u i ≤ c := fun i => by
    have := h {i} (singleton_nonempty i)
    simp only [sum_singleton, card_singleton, Nat.cast_one, add_sub_cancel_right] at this
    exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < E 0)
  rcases eq_or_lt_of_le hb with h0 | h0
  · refine (optValue_succ_le_of_dual hE 0 u (fun _ => 0) hc fun A => ?_).trans (by simp)
    refine ciSup_le fun i => ?_
    have hr : ray (E 0) A i = 1 := by
      by_cases hi : i ∈ A
      · rw [ray_mem hi, h0]
      · rw [ray_notMem hi]
    simpa [hr] using h1 i
  have hb0 : 0 < E 0 - 1 := by linarith
  set S : Finset I := univ.filter fun i => c < E 0 * u i with hS
  set y : I → ℝ := fun i => if i ∈ S then (E 0 * u i - c) / (E 0 - 1) else 0 with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    simp only [hy]
    split_ifs with hi
    · exact div_nonneg (by linarith [(mem_filter.1 hi).2]) hb0.le
    · exact le_rfl
  have hy1 : ∀ i, E 0 * u i ≤ c + (E 0 - 1) * y i := fun i => by
    simp only [hy]
    split_ifs with hi
    · rw [mul_div_cancel₀ _ hb0.ne']; linarith
    · have : ¬ c < E 0 * u i := fun h' => hi (mem_filter.2 ⟨mem_univ i, h'⟩)
      linarith
  have hsum : ∑ i, y i ≤ c := by
    simp only [hy, sum_ite_mem, univ_inter]
    rw [← sum_div, div_le_iff₀ hb0, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rcases S.eq_empty_or_nonempty with he | hne
    · simp [he, mul_nonneg hc hb0.le]
    · have := h S hne
      linarith
  refine (optValue_succ_le_of_dual hE 0 u y (sub_nonneg.2 hsum) fun A => ?_).trans (by linarith)
  refine ciSup_le fun i => ?_
  beta_reduce
  have hle : ∑ j, y j + (ray (E 0) A i - 1) * y i ≤ ∑ j, y j * ray (E 0) A j := by
    have : (ray (E 0) A i - 1) * y i ≤ ∑ j, (ray (E 0) A j - 1) * y j :=
      single_le_sum (f := fun j => (ray (E 0) A j - 1) * y j)
        (fun j _ => mul_nonneg (sub_nonneg.2 (one_le_ray hb A j)) (hy0 j)) (mem_univ i)
    have e : ∑ j, y j * ray (E 0) A j = ∑ j, y j + ∑ j, (ray (E 0) A j - 1) * y j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    linarith
  by_cases hi : i ∈ A
  · rw [ray_mem hi] at hle ⊢
    have := hy1 i
    linarith
  · rw [ray_notMem hi] at hle ⊢
    have := h1 i
    linarith

/-- **One turn, lower bound**, for weights that are not normalized: randomized response on the set `S`. -/
theorem le_optValue_one [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {S : Finset I}
    (hS : S.Nonempty) : E 0 * (∑ i ∈ S, u i) / (E 0 + S.card - 1) ≤ optValue E 1 u := by
  classical
  have hE0 : 0 < E 0 := by linarith [hE 0]
  rcases eq_or_lt_of_le (sum_nonneg fun i _ => hu i : 0 ≤ ∑ i, u i) with h0 | h0
  · have h : ∀ i, u i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hu i).1 h0.symm i (mem_univ i)
    have e : u = fun _ => 0 := funext h
    rw [e, optValue_zero_vec hE]
    simp
  set s := ∑ i, u i with hs
  have hπ : IsLaw (fun i => u i / s) := ⟨fun i => div_nonneg (hu i) h0.le, by rw [← sum_div, div_self h0.ne']⟩
  obtain ⟨p, hp, hdp, hv⟩ := Extraction.exists_oneGuess (Real.log_nonneg (hE 0)) le_rfl zero_le_one hπ hS
  have h1 := channel_le hE 0 u hp fun i j o => by
    have := hdp i j {o}
    simpa [Real.exp_log hE0] using this
  refine le_trans ?_ h1
  have h2 : ∑ o, u o * p o o ≤ ∑ o, optValue (fun t => E (t + 1)) 0 (fun i => u i * p i o) :=
    sum_le_sum fun o _ => Finite.le_ciSup (fun i => u i * p i o) o
  refine le_trans (le_of_eq ?_) h2
  have h3 : ∑ o, u o * p o o = s * ∑ o, u o / s * p o o := by
    rw [mul_sum]; exact sum_congr rfl fun o _ => by field_simp
  rw [h3, hv, Extraction.rrValue, Real.exp_log hE0, ← sum_div]
  field_simp
  ring

/-! ### Two turns -/

/-- The success with `m` candidates after turn one: `m a b / ((b + m - 1) (K + m (a - 1)))`. -/
noncomputable def twoTurn (K : ℕ) (a b : ℝ) (m : ℕ) : ℝ :=
  m * a * b / ((b + m - 1) * (K + m * (a - 1)))

/-- The uniform prior on `K` secrets. -/
noncomputable def uniform (K : ℕ) : Fin K → ℝ := fun _ => 1 / K

/-- The limits for two turns: `a`, then `b`. -/
def twoBudgets (a b : ℝ) : ℕ → ℝ := fun t => if t = 0 then a else b

private lemma optValue_uniform (E : ℕ → ℝ) (hE : ∀ t, 1 ≤ E t) (T K : ℕ) [NeZero K] :
    optValue E T (uniform K) = 1 / K * optValue E T (fun _ : Fin K => 1) := by
  rw [← optValue_smul hE T _ (by positivity)]
  simp only [mul_one]
  rfl

omit [Fintype O] in
/-- The subset mass inequality: a set with `m` members has at most the share `a m / (K + m (a - 1))` of the total. -/
private lemma subset_mass {a : ℝ} {x : I → ℝ} (hx : ∀ i j, x i ≤ a * x j) (S : Finset I) :
    (Fintype.card I + S.card * (a - 1)) * ∑ i ∈ S, x i ≤ a * S.card * ∑ i, x i := by
  classical
  have h : ∑ i ∈ S, ∑ j ∈ Sᶜ, x i ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, a * x j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hx i j
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at h
  have h1 : (Sᶜ.card : ℝ) = Fintype.card I - S.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  have h2 := sum_add_sum_compl S x
  rw [h1] at h
  rw [← h2]
  linarith

/-- The value with `m` candidates is nonnegative. -/
theorem twoTurn_nonneg {K : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) : 0 ≤ twoTurn K a b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [twoTurn]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by nlinarith))

/-- **Two turns, upper bound.** -/
theorem optValue_two_le {K : ℕ} [NeZero K] {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {M : ℝ}
    (hM : ∀ m ∈ Icc 1 K, twoTurn K a b m ≤ M) : optValue (twoBudgets a b) 2 (uniform K) ≤ M := by
  have hE : ∀ t, 1 ≤ twoBudgets a b t := fun t => by unfold twoBudgets; split_ifs <;> assumption
  have hK : 1 ≤ K := NeZero.one_le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hM0 : 0 ≤ M := (twoTurn_nonneg ha hb 1).trans (hM 1 (by simp [hK]))
  rw [optValue_uniform _ hE]
  have key : optValue (twoBudgets a b) 2 (fun _ : Fin K => 1) ≤ 0 + ∑ _i : Fin K, M := by
    refine optValue_succ_le_of_dual hE 1 _ (fun _ => M) le_rfl fun A => ?_
    have hr0 : ∀ i, 0 ≤ ray a A i := ray_nonneg ha A
    simp only [zero_add, one_mul, ← mul_sum]
    refine optValue_one_le (fun t => hE (t + 1)) (mul_nonneg hM0 (sum_nonneg fun i _ => hr0 i)) fun S hS => ?_
    have hE1 : twoBudgets a b (0 + 1) = b := rfl
    have hE0 : twoBudgets a b 0 = a := rfl
    rw [hE1, hE0]
    have hm1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have hmass := subset_mass (ray_le_mul ha A) S
    rw [Fintype.card_fin] at hmass
    have hmK : S.card ≤ K := by simpa using card_le_univ S
    have h1 := hM S.card (mem_Icc.2 ⟨hS.card_pos, hmK⟩)
    have hD1 : 0 < b + S.card - 1 := by linarith
    have hD2 : 0 < K + S.card * (a - 1) := by nlinarith
    rw [twoTurn, div_le_iff₀ (mul_pos hD1 hD2)] at h1
    have hs0 : 0 ≤ ∑ i, ray a A i := sum_nonneg fun i _ => hr0 i
    refine le_of_mul_le_mul_right ?_ hD2
    calc (b * ∑ i ∈ S, ray a A i) * (K + S.card * (a - 1))
        = b * ((K + S.card * (a - 1)) * ∑ i ∈ S, ray a A i) := by ring
      _ ≤ b * (a * S.card * ∑ i, ray a A i) := mul_le_mul_of_nonneg_left hmass (by linarith)
      _ = (S.card * a * b) * ∑ i, ray a A i := by ring
      _ ≤ (M * ((b + S.card - 1) * (K + S.card * (a - 1)))) * ∑ i, ray a A i :=
          mul_le_mul_of_nonneg_right h1 hs0
      _ = (M * ∑ i, ray a A i) * (b + S.card - 1) * (K + S.card * (a - 1)) := by ring
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add] at key
  calc _ ≤ 1 / (K : ℝ) * (K * M) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = M := by field_simp

/-- **Two turns, lower bound**: a random cyclic shift of a set with `m` elements, then randomized response on this set. -/
theorem le_optValue_two {K : ℕ} [NeZero K] {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {m : ℕ} (hm : m ∈ Icc 1 K) :
    twoTurn K a b m ≤ optValue (twoBudgets a b) 2 (uniform K) := by
  classical
  have hE : ∀ t, 1 ≤ twoBudgets a b t := fun t => by unfold twoBudgets; split_ifs <;> assumption
  obtain ⟨hm1, hmK⟩ := mem_Icc.1 hm
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (hm1.trans hmK)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin K))) (n := m) (by simpa using hmK)
  set Z : ℝ := K + m * (a - 1) with hZ
  have hZ0 : 0 < Z := by rw [hZ]; nlinarith
  have hsum : ∀ i : Fin K, ∑ o, ray a S (i + o) = Z := fun i => by
    refine (Equiv.sum_comp (Equiv.addLeft i) (ray a S)).trans ?_
    have : ∀ j, ray a S j = 1 + if j ∈ S then a - 1 else 0 := fun j => by
      unfold ray; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter, hS, hZ,
      nsmul_eq_mul, mul_one]
  have h1 := channel_le hE 1 (uniform K) (P := fun i o => ray a S (i + o) / Z)
    (fun i => ⟨fun o => div_nonneg (ray_nonneg ha S _) hZ0.le, by rw [← sum_div, hsum, div_self hZ0.ne']⟩)
    (fun i j o => by
      have : twoBudgets a b 0 = a := rfl
      rw [this, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (ray_le_mul ha S _ _) hZ0.le)
  refine le_trans ?_ h1
  have h2 : ∀ o : Fin K, b * (m * (1 / K * (a / Z))) / (b + m - 1)
      ≤ optValue (fun t => twoBudgets a b (t + 1)) 1 (fun i => uniform K i * (ray a S (i + o) / Z)) := by
    intro o
    set So : Finset (Fin K) := S.map (Equiv.subRight o).toEmbedding with hSo
    have hcard : So.card = m := by rw [hSo, card_map, hS]
    have hmem : ∀ i ∈ So, i + o ∈ S := by
      intro i hi
      simp only [hSo, mem_map_equiv] at hi
      simpa using hi
    have := le_optValue_one (fun t => hE (t + 1)) (u := fun i => uniform K i * (ray a S (i + o) / Z))
      (fun i => mul_nonneg (by unfold uniform; positivity) (div_nonneg (ray_nonneg ha S _) hZ0.le))
      (S := So) (card_pos.1 (by rw [hcard]; omega))
    refine le_trans (le_of_eq ?_) this
    rw [sum_congr rfl fun i hi => by rw [ray_mem (hmem i hi)]]
    simp only [uniform, sum_const, hcard, nsmul_eq_mul]
    rfl
  refine le_trans (le_of_eq ?_) (sum_le_sum fun o _ => h2 o)
  have : 0 < b + m - 1 := by linarith
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, twoTurn, ← hZ]
  field_simp

/-- **The exact value for two turns**, for `K` equally likely secrets and the likelihood-ratio limits `a, b ≥ 1`. -/
theorem isGreatest_twoTurn {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsGreatest (successSet (twoBudgets a b) 2 (uniform K)) ((Icc 1 K).sup' ⟨1, by simp [hK]⟩ (twoTurn K a b)) := by
  have : NeZero K := ⟨by omega⟩
  have hE : ∀ t, 1 ≤ twoBudgets a b t := fun t => by unfold twoBudgets; split_ifs <;> assumption
  have e : (Icc 1 K).sup' ⟨1, by simp [hK]⟩ (twoTurn K a b) = optValue (twoBudgets a b) 2 (uniform K) :=
    le_antisymm (sup'_le _ _ fun m hm => le_optValue_two ha hb hm)
      (optValue_two_le ha hb fun m hm => le_sup' (twoTurn K a b) hm)
  rw [e]
  exact isGreatest_optValue hE 2 _

/-! ### The profile of repeated binary randomized response -/

/-- `prof E r l` is the largest value of `P(G) - l Q(G)` for a test `G` of `r` binary randomized responses with the ratio `E`. -/
private noncomputable def prof (E : ℝ) : ℕ → ℝ → ℝ
  | 0, l => max 0 (1 - l)
  | r + 1, l => (E * prof E r (l / E) + prof E r (l * E)) / (E + 1)

private lemma prof_succ {E : ℝ} (hE : 1 < E) (r : ℕ) (l : ℝ) :
    (E + 1) * prof E (r + 1) l = E * prof E r (l / E) + prof E r (l * E) := by
  rw [prof, mul_div_cancel₀ _ (by linarith)]

private lemma prof_nonneg {E : ℝ} (hE : 1 < E) (r : ℕ) (l : ℝ) : 0 ≤ prof E r l := by
  induction r generalizing l with
  | zero => exact le_max_left _ _
  | succ r ih =>
    have := ih (l / E); have := ih (l * E)
    rw [prof]
    positivity

private lemma prof_le_succ {E : ℝ} (hE : 1 < E) (r : ℕ) (l : ℝ) : prof E r l ≤ prof E (r + 1) l := by
  have hE0 : 0 < E := by linarith
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < E + 1)
  induction r generalizing l with
  | zero =>
    rw [prof_succ hE]
    simp only [prof]
    have h1 := le_max_left 0 (1 - l / E)
    have h2 := le_max_right 0 (1 - l / E)
    have h3 := le_max_left 0 (1 - l * E)
    have h4 := le_max_right 0 (1 - l * E)
    have h5 : E * (1 - l / E) = E - l := by field_simp
    rcases max_cases 0 (1 - l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  | succ r ih =>
    rw [prof_succ hE, prof_succ hE]
    have h1 := le_of_mul_le_mul_left (ih (l / E)) (by linarith : 0 < E + 1)
    have h2 := le_of_mul_le_mul_left (ih (l * E)) (by linarith : 0 < E + 1)
    nlinarith

/-- For `l ≥ E^r` the profile is zero. -/
private lemma prof_top {E : ℝ} (hE : 1 < E) (r : ℕ) {l : ℝ} (hl : E ^ r ≤ l) : prof E r l = 0 := by
  have hE0 : 0 < E := by linarith
  induction r generalizing l with
  | zero => rw [prof]; exact max_eq_left (by simpa using hl)
  | succ r ih =>
    have h0 : (0 : ℝ) < E ^ r := by positivity
    have h1 : E ^ r ≤ l / E := by rw [le_div_iff₀ hE0, ← pow_succ]; exact hl
    have h2 : E ^ r ≤ l * E := by
      rw [pow_succ] at hl
      have h3 : E ^ r ≤ E ^ r * E := le_mul_of_one_le_right h0.le hE.le
      have h4 : l ≤ l * E := le_mul_of_one_le_right (by linarith) hE.le
      linarith
    rw [prof, ih h1, ih h2]; simp

/-- For `0 ≤ l ≤ E^(-r)` the profile is `1 - l`. -/
private lemma prof_bot {E : ℝ} (hE : 1 < E) (r : ℕ) {l : ℝ} (h0 : 0 ≤ l) (hl : l * E ^ r ≤ 1) : prof E r l = 1 - l := by
  have hE0 : 0 < E := by linarith
  induction r generalizing l with
  | zero => rw [prof]; exact max_eq_right (by simp at hl; linarith)
  | succ r ih =>
    have hp : (0 : ℝ) < E ^ r := by positivity
    have h1 : l / E * E ^ r ≤ 1 := by
      have : l / E ≤ l := div_le_self h0 hE.le
      have h3 : l * E ^ r ≤ l * E ^ (r + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE.le (by omega)) h0
      nlinarith
    have h2 : l * E * E ^ r ≤ 1 := by rw [pow_succ] at hl; linarith
    rw [prof, ih (by positivity) h1, ih (by positivity) h2]
    field_simp
    ring

/-- The profile is linear between two kinks. -/
private lemma prof_linear {E : ℝ} (hE : 1 < E) (r : ℕ) {d : ℤ} (hd : Odd (d + r)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    prof E r (s * E ^ (d - 1) + (1 - s) * E ^ (d + 1))
      = s * prof E r (E ^ (d - 1)) + (1 - s) * prof E r (E ^ (d + 1)) := by
  have hE0 : 0 < E := by linarith
  induction r generalizing d with
  | zero =>
    have hd' : Odd d := by simpa using hd
    simp only [prof]
    rcases le_or_gt 1 d with h | h
    · have e1 : (1 : ℝ) ≤ E ^ (d - 1) := one_le_zpow₀ hE.le (by omega)
      have e2 : (1 : ℝ) ≤ E ^ (d + 1) := one_le_zpow₀ hE.le (by omega)
      have e3 := mul_nonneg h0 (sub_nonneg.2 e1)
      have e4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · have hd1 : d ≤ -1 := by
        rcases hd' with ⟨k, rfl⟩; omega
      have e1 : E ^ (d - 1) ≤ (1 : ℝ) := zpow_le_one_of_nonpos₀ hE.le (by omega)
      have e2 : E ^ (d + 1) ≤ (1 : ℝ) := zpow_le_one_of_nonpos₀ hE.le (by omega)
      have e3 := mul_nonneg h0 (sub_nonneg.2 e1)
      have e4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e2)
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  | succ r ih =>
    have a1 := ih (d := d - 1) (by rcases hd with ⟨k, hk⟩; exact ⟨k - 1, by push_cast at hk; omega⟩)
    have a2 := ih (d := d + 1) (by rcases hd with ⟨k, hk⟩; exact ⟨k, by push_cast at hk; omega⟩)
    have z1 : ∀ e : ℤ, E ^ e / E = E ^ (e - 1) := fun e => (zpow_sub_one₀ hE0.ne' e).symm
    have z2 : ∀ e : ℤ, E ^ e * E = E ^ (e + 1) := fun e => (zpow_add_one₀ hE0.ne' e).symm
    have b1 : (s * E ^ (d - 1) + (1 - s) * E ^ (d + 1)) / E
        = s * E ^ (d - 1 - 1) + (1 - s) * E ^ (d - 1 + 1) := by
      rw [add_div, mul_div_assoc, mul_div_assoc, z1, z1]
      congr 3; ring
    have b2 : (s * E ^ (d - 1) + (1 - s) * E ^ (d + 1)) * E
        = s * E ^ (d + 1 - 1) + (1 - s) * E ^ (d + 1 + 1) := by
      rw [add_mul, mul_assoc, mul_assoc, z2, z2]
      congr 3; ring
    have c1 : (d - 1 + 1 : ℤ) = d + 1 - 1 := by ring
    rw [prof, prof, prof, b1, b2, a1, a2, z1, z1, z2, z2, c1]
    ring

/-- One more answer does not help at a threshold with the other parity. -/
private lemma prof_succ_eq {E : ℝ} (hE : 1 < E) (r : ℕ) {d : ℤ} (hd : Odd (d + r)) :
    prof E (r + 1) (E ^ d) = prof E r (E ^ d) := by
  have hE0 : 0 < E := by linarith
  have h := prof_linear hE r hd (s := E / (E + 1)) (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have e : E / (E + 1) * E ^ (d - 1) + (1 - E / (E + 1)) * E ^ (d + 1) = E ^ d := by
    rw [zpow_sub_one₀ hE0.ne', zpow_add_one₀ hE0.ne']
    field_simp
    ring
  rw [e] at h
  have z1 : E ^ d / E = E ^ (d - 1) := (zpow_sub_one₀ hE0.ne' d).symm
  have z2 : E ^ d * E = E ^ (d + 1) := (zpow_add_one₀ hE0.ne' d).symm
  rw [h, prof, z1, z2]
  field_simp
  ring

/-- One more answer helps at each kink. -/
private lemma prof_lt_succ {E : ℝ} (hE : 1 < E) (r : ℕ) {d : ℤ} (hd : Even (d + r)) (h1 : -(r : ℤ) ≤ d) (h2 : d ≤ r) :
    prof E r (E ^ d) < prof E (r + 1) (E ^ d) := by
  have hE0 : 0 < E := by linarith
  induction r generalizing d with
  | zero =>
    obtain rfl : d = 0 := by push_cast at h1 h2; omega
    refine lt_of_mul_lt_mul_left ?_ (by linarith : 0 ≤ E + 1)
    rw [prof_succ hE]
    simp only [prof, zpow_zero, sub_self, max_self, mul_zero, one_mul]
    have h3 : 0 < 1 - 1 / E := by rw [sub_pos, div_lt_one hE0]; exact hE
    rw [max_eq_right h3.le]
    have := mul_pos hE0 h3
    have := le_max_left 0 (1 - E)
    linarith
  | succ r ih =>
    refine lt_of_mul_lt_mul_left ?_ (by linarith : 0 ≤ E + 1)
    rw [prof_succ hE, prof_succ hE]
    have z1 : E ^ d / E = E ^ (d - 1) := (zpow_sub_one₀ hE0.ne' d).symm
    have z2 : E ^ d * E = E ^ (d + 1) := (zpow_add_one₀ hE0.ne' d).symm
    rw [z1, z2]
    have w1 := prof_le_succ hE r (E ^ (d - 1))
    have w2 := prof_le_succ hE r (E ^ (d + 1))
    push_cast at h1 h2 hd
    obtain ⟨k, hk⟩ := hd
    rcases le_or_gt d 0 with h | h
    · have := ih (d := d + 1) ⟨k, by omega⟩ (by omega) (by omega)
      nlinarith
    · have := ih (d := d - 1) ⟨k - 1, by omega⟩ (by omega) (by omega)
      nlinarith

/-! ### Guess channels of staircase mechanisms -/

/-- The channels from the secret to the final guess that a mechanism with `r` turns and only rays can give. -/
private inductive Stair (E : ℝ) : ℕ → (I → I → ℝ) → Prop
  | zero (g : I → ℝ) (hg : IsLaw g) : Stair E 0 (fun _ => g)
  | succ (r : ℕ) (w : Finset I → ℝ) (q : Finset I → I → I → ℝ) (hw : w ∈ rayWeights I E) (hq : ∀ A, Stair E r (q A)) :
      Stair E (r + 1) (fun i k => ∑ A, w A * (ray E A i * q A i k))

private lemma Stair.isLaw {E : ℝ} (hE : 1 < E) {r : ℕ} {q : I → I → ℝ} (h : Stair E r q) (i : I) : IsLaw (q i) := by
  induction h with
  | zero g hg => exact hg
  | succ r w q hw hq ih =>
    refine ⟨fun k => sum_nonneg fun A _ => mul_nonneg (hw.1 A) (mul_nonneg (ray_nonneg hE.le A i) ((ih A).1 k)), ?_⟩
    rw [sum_comm]
    simp only [← mul_sum, (ih _).2, mul_one, hw.2]

/-- The value of the recursion is attained by a channel of this type. -/
private lemma exists_stair [Nonempty I] {E : ℝ} (hE : 1 < E) (T : ℕ) (u : I → ℝ) :
    ∃ q, Stair E T q ∧ optValue (fun _ => E) T u = ∑ i, u i * q i i := by
  classical
  induction T generalizing u with
  | zero =>
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := u)
    refine ⟨_, Stair.zero (fun i => if i = i₀ then 1 else 0) ⟨fun i => ?_, by simp⟩, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · simpa [optValue] using hi₀.symm
  | succ T ih =>
    obtain ⟨w, hw, h⟩ := exists_optValue_succ (E := fun _ => E) (fun _ => hE.le) T u
    choose q hq hv using fun A : Finset I => ih (fun i => u i * ray E A i)
    refine ⟨_, Stair.succ T w q hw hq, ?_⟩
    rw [h]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    refine (congrArg (w A * ·) (hv A)).trans ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

omit [Fintype I] in
/-- The bound for one output, with a multiplier `m` for the two row sums. -/
private lemma pair_term {E : ℝ} (hE : 1 < E) (r : ℕ) (l : ℝ) {i j : I} {x y : ℝ}
    (h : ∀ l, x - l * y ≤ prof E r l) (A : Finset I) :
    ray E A i * x - l * (ray E A j * y)
      ≤ ray E A i * prof E (r + 1) l
        + (prof E (r + 1) l - prof E r (l * E)) / (E - 1) * (ray E A i - ray E A j) := by
  have hE0 : 0 < E := by linarith
  have hE1 : E - 1 ≠ 0 := by linarith
  have hs := prof_succ hE r l
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · rw [ray_mem hi, ray_mem hj, sub_self, mul_zero, add_zero]
    have := (h l).trans (prof_le_succ hE r l)
    nlinarith
  · rw [ray_mem hi, ray_notMem hj, div_mul_cancel₀ _ hE1]
    have := mul_le_mul_of_nonneg_left (h (l / E)) hE0.le
    have e : E * (x - l / E * y) = E * x - l * (1 * y) := by field_simp
    linarith
  · rw [ray_notMem hi, ray_mem hj]
    have e : (prof E (r + 1) l - prof E r (l * E)) / (E - 1) * (1 - E) = -(prof E (r + 1) l - prof E r (l * E)) := by
      field_simp; ring
    rw [e]
    have := h (l * E)
    linarith
  · rw [ray_notMem hi, ray_notMem hj, sub_self, mul_zero, add_zero]
    have := (h l).trans (prof_le_succ hE r l)
    linarith

private lemma pair_sum {E : ℝ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E) (i j : I) (p m : ℝ) :
    ∑ A, w A * (ray E A i * p + m * (ray E A i - ray E A j)) = p := by
  have e : ∀ A, w A * (ray E A i * p + m * (ray E A i - ray E A j))
      = w A * ray E A i * p + m * (w A * ray E A i) - m * (w A * ray E A j) := fun A => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hw.2]
  ring

private lemma pair_expand {E : ℝ} (w : Finset I → ℝ) (q : Finset I → I → I → ℝ) (i j k : I) (l : ℝ) :
    ∑ A, w A * (ray E A i * q A i k) - l * ∑ A, w A * (ray E A j * q A j k)
      = ∑ A, w A * (ray E A i * q A i k - l * (ray E A j * q A j k)) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun A _ => by ring

/-- The pairwise bound: the binary composition theorem for a test. -/
private lemma Stair.pair_le {E : ℝ} (hE : 1 < E) {r : ℕ} {q : I → I → ℝ} (h : Stair E r q) (i j k : I) (l : ℝ) :
    q i k - l * q j k ≤ prof E r l := by
  induction h generalizing l with
  | zero g hg =>
    have h1 : g k ≤ 1 := by rw [← hg.2]; exact single_le_sum (fun i _ => hg.1 i) (mem_univ k)
    have h0 := hg.1 k
    rw [prof]
    rcases le_total l 1 with hl | hl
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  | succ r w q hw hq ih =>
    rw [pair_expand]
    refine (sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (pair_term hE r l (fun l => ih A l) A) (hw.1 A)).trans ?_
    rw [pair_sum hw]

/-- Equality in the pairwise bound passes to each first output with a positive weight. -/
private lemma pair_eq {E : ℝ} (hE : 1 < E) {r : ℕ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E)
    {q : Finset I → I → I → ℝ} (hq : ∀ A, Stair E r (q A)) {i j k : I} {l : ℝ}
    (h : ∑ A, w A * (ray E A i * q A i k) - l * ∑ A, w A * (ray E A j * q A j k) = prof E (r + 1) l)
    {A : Finset I} (hA : w A ≠ 0) :
    ray E A i * q A i k - l * (ray E A j * q A j k)
      = ray E A i * prof E (r + 1) l
        + (prof E (r + 1) l - prof E r (l * E)) / (E - 1) * (ray E A i - ray E A j) := by
  rw [pair_expand, ← pair_sum hw i j (prof E (r + 1) l) ((prof E (r + 1) l - prof E r (l * E)) / (E - 1))] at h
  have h1 := (sum_eq_sum_iff_of_le fun A _ => mul_le_mul_of_nonneg_left
    (pair_term hE r l (fun l => (hq A).pair_le hE i j k l) A) (hw.1 A)).1 h A (mem_univ A)
  exact mul_left_cancel₀ hA h1

/-- Equality at an output where the two secrets have the same probability. -/
private lemma pair_eq_tie {E : ℝ} (hE : 1 < E) {r : ℕ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E)
    {q : Finset I → I → I → ℝ} (hq : ∀ A, Stair E r (q A)) {i j k : I} {l : ℝ}
    (h : ∑ A, w A * (ray E A i * q A i k) - l * ∑ A, w A * (ray E A j * q A j k) = prof E (r + 1) l)
    {A : Finset I} (hA : w A ≠ 0) (hij : i ∈ A ↔ j ∈ A) :
    q A i k - l * q A j k = prof E r l ∧ prof E r l = prof E (r + 1) l := by
  have h1 := pair_eq hE hw hq h hA
  have hr : ray E A i = ray E A j := by
    by_cases hi : i ∈ A
    · rw [ray_mem hi, ray_mem (hij.1 hi)]
    · rw [ray_notMem hi, ray_notMem fun hj => hi (hij.2 hj)]
  rw [hr, sub_self, mul_zero, add_zero] at h1
  have h0 : 0 < ray E A j := by linarith [one_le_ray hE.le A j]
  have h2 : q A i k - l * q A j k = prof E (r + 1) l := mul_left_cancel₀ h0.ne' (by linarith)
  have h3 := (hq A).pair_le hE i j k l
  have h4 := prof_le_succ hE r l
  exact ⟨by linarith, by linarith⟩

/-- Equality at an output that favors the first secret of the pair. -/
private lemma pair_eq_in {E : ℝ} (hE : 1 < E) {r : ℕ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E)
    {q : Finset I → I → I → ℝ} (hq : ∀ A, Stair E r (q A)) {i j k : I} {l : ℝ}
    (h : ∑ A, w A * (ray E A i * q A i k) - l * ∑ A, w A * (ray E A j * q A j k) = prof E (r + 1) l)
    {A : Finset I} (hA : w A ≠ 0) (hi : i ∈ A) (hj : j ∉ A) :
    q A i k - l / E * q A j k = prof E r (l / E) := by
  have hE0 : 0 < E := by linarith
  have h1 := pair_eq hE hw hq h hA
  rw [ray_mem hi, ray_notMem hj, div_mul_cancel₀ _ (by linarith)] at h1
  have hs := prof_succ hE r l
  have e : E * (q A i k - l / E * q A j k) = E * q A i k - l * (1 * q A j k) := by field_simp
  exact mul_left_cancel₀ hE0.ne' (by linarith)

/-- Equality at an output that favors the second secret of the pair. -/
private lemma pair_eq_out {E : ℝ} (hE : 1 < E) {r : ℕ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E)
    {q : Finset I → I → I → ℝ} (hq : ∀ A, Stair E r (q A)) {i j k : I} {l : ℝ}
    (h : ∑ A, w A * (ray E A i * q A i k) - l * ∑ A, w A * (ray E A j * q A j k) = prof E (r + 1) l)
    {A : Finset I} (hA : w A ≠ 0) (hi : i ∉ A) (hj : j ∈ A) :
    q A i k - l * E * q A j k = prof E r (l * E) := by
  have h1 := pair_eq hE hw hq h hA
  rw [ray_notMem hi, ray_mem hj] at h1
  have e : (prof E (r + 1) l - prof E r (l * E)) / (E - 1) * (1 - E) = -(prof E (r + 1) l - prof E r (l * E)) := by
    have : E - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [e] at h1
  linarith

private lemma exists_weight_ne [Nonempty I] {E : ℝ} {w : Finset I → ℝ} (hw : w ∈ rayWeights I E) : ∃ A, w A ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨i⟩ := ‹Nonempty I›
  have := hw.2 i
  simp [h] at this

/-- **Interior thresholds.** At `E^d` with `|d| ≤ r`, not all ordered pairs attain the binary bound of `r + 2` turns. -/
private lemma no_equality_interior {E : ℝ} (hE : 1 < E) (hI : 3 ≤ Fintype.card I) {r : ℕ} {d : ℤ}
    (hd : Even (d + r)) (h1 : -(r : ℤ) ≤ d) (h2 : d ≤ r) {q : I → I → ℝ} (hq : Stair E (r + 2) q) :
    ¬ ∀ i j, i ≠ j → q i i - E ^ d * q j i = prof E (r + 2) (E ^ d) := by
  classical
  intro heq
  have hE0 : 0 < E := by linarith
  have hne : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  cases hq with
  | succ _ w Q hw hQ =>
  obtain ⟨A, hA⟩ := exists_weight_ne hw
  -- two secrets with the same probability of the first output
  obtain ⟨i, j, hij, hiff⟩ : ∃ i j : I, i ≠ j ∧ (i ∈ A ↔ j ∈ A) := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : I => decide (i ∈ A))
      (by rw [Fintype.card_bool]; omega)
    exact ⟨i, j, hij, by simpa using h⟩
  obtain ⟨k, hk⟩ : ∃ k : I, k ∉ ({i, j} : Finset I) := by
    by_contra h
    push Not at h
    have h3 : Fintype.card I ≤ ({i, j} : Finset I).card := by
      rw [← card_univ]; exact card_le_card fun x _ => h x
    have := card_le_two (a := i) (b := j)
    omega
  simp only [mem_insert, mem_singleton, not_or] at hk
  have z1 : E ^ d / E = E ^ (d - 1) := (zpow_sub_one₀ hE0.ne' d).symm
  have z2 : E ^ d * E = E ^ (d + 1) := (zpow_add_one₀ hE0.ne' d).symm
  -- the test `i` against `j`, and then against `k`
  have main : ∀ i j : I, i ≠ j → (i ∈ A ↔ j ∈ A) → k ≠ i →
      Q A i i - E ^ d * Q A j i = prof E (r + 1) (E ^ d) ∧ Q A i i - E ^ d * Q A k i = prof E (r + 1) (E ^ d) := by
    intro i j hij hiff hki
    obtain ⟨e1, -⟩ := pair_eq_tie hE hw hQ (heq i j hij) hA hiff
    refine ⟨e1, ?_⟩
    -- equality at `E^d` gives equality at the two adjacent kinks
    have b1 := (hQ A).pair_le hE i j i (E ^ d / E)
    have b2 := (hQ A).pair_le hE i j i (E ^ d * E)
    have hs := prof_succ hE (r + 1) (E ^ d)
    have hp : prof E (r + 1 + 1) (E ^ d) = prof E (r + 1) (E ^ d) :=
      prof_succ_eq hE (r + 1) (by rcases hd with ⟨m, hm⟩; exact ⟨m, by push_cast; omega⟩)
    rw [hp, ← e1] at hs
    have e : E * (Q A i i - E ^ d / E * Q A j i) = E * Q A i i - E ^ d * Q A j i := by field_simp
    have c1 : Q A i i - E ^ d / E * Q A j i = prof E (r + 1) (E ^ d / E) := by nlinarith
    have c2 : Q A i i - E ^ d * E * Q A j i = prof E (r + 1) (E ^ d * E) := by nlinarith
    have hz : (0 : ℝ) < E ^ d := by positivity
    by_cases hi : i ∈ A <;> by_cases hk : k ∈ A
    · exact (pair_eq_tie hE hw hQ (heq i k hki.symm) hA (by simp [hi, hk])).1
    · have c3 := pair_eq_in hE hw hQ (heq i k hki.symm) hA hi hk
      have : Q A k i = Q A j i := mul_left_cancel₀ (div_pos hz hE0).ne' (by linarith)
      rw [this, e1]
    · have c3 := pair_eq_out hE hw hQ (heq i k hki.symm) hA hi hk
      have : Q A k i = Q A j i := mul_left_cancel₀ (mul_pos hz hE0).ne' (by linarith)
      rw [this, e1]
    · exact (pair_eq_tie hE hw hQ (heq i k hki.symm) hA (by simp [hi, hk])).1
  obtain ⟨f1, f2⟩ := main i j hij hiff hk.1
  obtain ⟨-, f3⟩ := main j i hij.symm hiff.symm hk.2
  have hlt := prof_lt_succ hE r hd h1 h2
  -- the second turn: no two of the three secrets can have the same probability
  have hQA := hQ A
  generalize Q A = q' at f1 f2 f3 hQA
  cases hQA with
  | succ _ w' Q' hw' hQ' =>
  obtain ⟨B, hB⟩ := exists_weight_ne hw'
  have n1 : ¬ (i ∈ B ↔ j ∈ B) := fun h => hlt.ne (pair_eq_tie hE hw' hQ' f1 hB h).2
  have n2 : ¬ (i ∈ B ↔ k ∈ B) := fun h => hlt.ne (pair_eq_tie hE hw' hQ' f2 hB h).2
  have n3 : ¬ (j ∈ B ↔ k ∈ B) := fun h => hlt.ne (pair_eq_tie hE hw' hQ' f3 hB h).2
  tauto

/-- **The largest threshold.** At `E^(r + 1)`, not all ordered pairs attain the binary bound of `r + 1 ≥ 2` turns. -/
private lemma no_equality_top {E : ℝ} (hE : 1 < E) (hI : 2 ≤ Fintype.card I) {r : ℕ} (hr : 1 ≤ r)
    {q : I → I → ℝ} (hq : Stair E (r + 1) q) :
    ¬ ∀ i j, i ≠ j → q i i - E ^ (r + 1) * q j i = prof E (r + 1) (E ^ (r + 1)) := by
  classical
  intro heq
  have hE0 : 0 < E := by linarith
  have hne : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  cases hq with
  | succ _ w Q hw hQ =>
  obtain ⟨A, hA⟩ := exists_weight_ne hw
  have hp : (0 : ℝ) < E ^ r := by positivity
  have hl := fun i => (hQ A).isLaw hE i
  have hdp : ∀ i j k, Q A i k ≤ E ^ r * Q A j k := fun i j k => by
    have := (hQ A).pair_le hE i j k (E ^ r)
    rw [prof_top hE r le_rfl] at this
    linarith
  -- a guess that can occur is the only favored secret
  have key : ∀ k j, 0 < Q A k k → k ≠ j → k ∈ A ∧ j ∉ A ∧ Q A k k = E ^ r * Q A j k := by
    intro k j hpos hkj
    have h1 := hdp k j k
    have h0 := (hl j).1 k
    have hj : 0 < Q A j k := by
      by_contra h
      have : Q A j k = 0 := le_antisymm (not_lt.1 h) h0
      rw [this, mul_zero] at h1
      linarith
    have hz : E ^ (r + 1) = E ^ r * E := pow_succ E r
    have big : E ^ r * Q A j k < E ^ (r + 1) * Q A j k := by
      rw [hz]; nlinarith [mul_pos hp hj]
    by_cases hk : k ∈ A <;> by_cases hj' : j ∈ A
    · have := (pair_eq_tie hE hw hQ (heq k j hkj) hA (by simp [hk, hj'])).1
      rw [prof_top hE r (pow_le_pow_right₀ hE.le (by omega))] at this
      linarith
    · have h3 := pair_eq_in hE hw hQ (heq k j hkj) hA hk hj'
      have e : E ^ (r + 1) / E = E ^ r := by rw [hz]; field_simp
      rw [e, prof_top hE r le_rfl] at h3
      exact ⟨hk, hj', by linarith⟩
    · have h3 := pair_eq_out hE hw hQ (heq k j hkj) hA hk hj'
      have h4 : E ^ (r + 1) ≤ E ^ (r + 1) * E := le_mul_of_one_le_right (by positivity) hE.le
      rw [prof_top hE r ((pow_le_pow_right₀ hE.le (by omega)).trans h4)] at h3
      nlinarith
    · have := (pair_eq_tie hE hw hQ (heq k j hkj) hA (by simp [hk, hj'])).1
      rw [prof_top hE r (pow_le_pow_right₀ hE.le (by omega))] at this
      linarith
  obtain ⟨i₀⟩ := hne
  obtain ⟨k, hk⟩ : ∃ k, 0 < Q A k k := by
    by_contra h
    push Not at h
    have : ∀ k, Q A i₀ k = 0 := fun k => le_antisymm
      ((hdp i₀ k k).trans (by have := h k; nlinarith)) ((hl i₀).1 k)
    have h1 := (hl i₀).2
    simp [this] at h1
  obtain ⟨j, hj⟩ := exists_ne k
  have hzero : ∀ k', k' ≠ k → Q A k' k' = 0 := fun k' hk' => by
    by_contra h
    have hpos := lt_of_le_of_ne ((hl k').1 k') (Ne.symm h)
    exact (key k' k hpos hk').2.1 (key k k' hk hk'.symm).1
  have hone : ∀ i, Q A i k = 1 := fun i => by
    rw [← (hl i).2]
    refine (sum_eq_single k (fun k' _ hk' => ?_) (by simp)).symm
    have := hdp i k' k'
    rw [hzero k' hk', mul_zero] at this
    exact le_antisymm this ((hl i).1 k')
  have h1 := (key k j hk hj.symm).2.2
  rw [hone, hone, mul_one] at h1
  have : (1 : ℝ) < E ^ r := one_lt_pow₀ hE (by omega)
  linarith

/-- Average over the ordered pairs: if one pair is strict, then the bound is strict. -/
private lemma average_lt {E : ℝ} (hE : 1 < E) (hI : 2 ≤ Fintype.card I) {T : ℕ} {q : I → I → ℝ} (hq : Stair E T q)
    {l : ℝ} (hne : ¬ ∀ i j, i ≠ j → q i i - l * q j i = prof E T l) :
    (∑ i, q i i) / Fintype.card I * (Fintype.card I - 1 + l) < l + (Fintype.card I - 1) * prof E T l := by
  classical
  have hK0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast (by omega : 0 < Fintype.card I)
  have hcard : ∀ i : I, ((univ.erase i).card : ℝ) = Fintype.card I - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hlt : ∑ i, ∑ j ∈ univ.erase i, (q i i - l * q j i) < ∑ i : I, ∑ _j ∈ univ.erase i, prof E T l := by
    push Not at hne
    obtain ⟨i, j, hij, h⟩ := hne
    refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hq.pair_le hE i j i l) ⟨i, mem_univ i, ?_⟩
    exact sum_lt_sum (fun j _ => hq.pair_le hE i j i l)
      ⟨j, mem_erase.2 ⟨hij.symm, mem_univ j⟩, lt_of_le_of_ne (hq.pair_le hE i j i l) h⟩
  have e1 : ∀ i, ∑ j ∈ univ.erase i, (q i i - l * q j i)
      = (Fintype.card I - 1) * q i i - l * (∑ j, q j i - q i i) := fun i => by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum, ← sum_erase_eq_sub (mem_univ i)]
  have e2 : ∑ i, ∑ j, q j i = Fintype.card I := by
    rw [sum_comm]
    simp only [(hq.isLaw hE _).2, sum_const, card_univ, nsmul_eq_mul, mul_one]
  simp only [e1, sum_const, nsmul_eq_mul, hcard, card_univ, sum_sub_distrib, ← mul_sum, e2] at hlt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hK0]
  linarith

/-! ### The strict gap -/

/-- The strict bound at the thresholds `E^(-T), E^(-T + 2), ..., E^T`. -/
private lemma kink_strict {E : ℝ} (hE : 1 < E) (hI : 3 ≤ Fintype.card I) {r : ℕ} {q : I → I → ℝ}
    (hq : Stair E (r + 2) q) (n : ℕ) (hn : n ≤ r + 2) :
    (∑ i, q i i) / Fintype.card I * (Fintype.card I - 1 + E ^ (-(r + 2 : ℤ) + 2 * n))
      < E ^ (-(r + 2 : ℤ) + 2 * n) + (Fintype.card I - 1) * prof E (r + 2) (E ^ (-(r + 2 : ℤ) + 2 * n)) := by
  have hE0 : 0 < E := by linarith
  have hK : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have htop := average_lt hE (by omega) hq (no_equality_top hE (by omega) (by omega : 1 ≤ r + 1) hq)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · -- the smallest threshold: compare with the largest threshold
    rw [prof_top hE (r + 1 + 1) le_rfl, mul_zero, add_zero] at htop
    have e : E ^ (-(r + 2 : ℤ) + 2 * (0 : ℕ)) = (E ^ (r + 2))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      congr 1
    have hF1 : 1 < E ^ (r + 2) := one_lt_pow₀ hE (by omega)
    rw [e, prof_bot hE (r + 2) (by positivity) (by rw [inv_mul_cancel₀ (by positivity)])]
    change _ * (_ + E ^ (r + 2)) < E ^ (r + 2) at htop
    generalize E ^ (r + 2) = F at htop hF1
    generalize (∑ i, q i i) / (Fintype.card I : ℝ) = a at htop
    generalize (Fintype.card I : ℝ) = K at htop hK
    have hF0 : 0 < F := by linarith
    refine lt_of_mul_lt_mul_right ?_ hF0.le
    have e1 : a * (K - 1 + F⁻¹) * F = a * ((K - 1) * F + 1) := by field_simp
    have e2 : (F⁻¹ + (K - 1) * (1 - F⁻¹)) * F = 1 + (K - 1) * (F - 1) := by field_simp
    rw [e1, e2]
    have hD : 0 < K - 1 + F := by linarith
    refine lt_of_mul_lt_mul_right ?_ hD.le
    have h1 : a * (K - 1 + F) * ((K - 1) * F + 1) < F * ((K - 1) * F + 1) :=
      mul_lt_mul_of_pos_right htop (by nlinarith)
    have h2 : 0 < (K - 1) * (F - 1) * (K - 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  rcases eq_or_lt_of_le hn with rfl | hn1
  · -- the largest threshold
    have e : E ^ (-(r + 2 : ℤ) + 2 * ((r + 2 : ℕ) : ℤ)) = E ^ (r + 1 + 1) := by
      rw [← zpow_natCast]; congr 1; push_cast; ring
    rw [e]
    exact htop
  · exact average_lt hE (by omega) hq
      (no_equality_interior hE hI ⟨(n : ℤ) - 1, by ring⟩ (by omega) (by omega) hq)

/-- The strict bound at each threshold: the profile is linear between two kinks. -/
private lemma all_strict {E : ℝ} (hE : 1 < E) (hI : 3 ≤ Fintype.card I) {r : ℕ} {q : I → I → ℝ}
    (hq : Stair E (r + 2) q) {l : ℝ} (hl : 0 ≤ l) :
    (∑ i, q i i) / Fintype.card I * (Fintype.card I - 1 + l)
      < l + (Fintype.card I - 1) * prof E (r + 2) l := by
  have hE0 : 0 < E := by linarith
  have hK : (3 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hk := kink_strict hE hI hq
  set a := (∑ i, q i i) / (Fintype.card I : ℝ) with ha
  have ha1 : a < 1 := by
    have h := hk (r + 2) le_rfl
    have e : E ^ (-(r + 2 : ℤ) + 2 * ((r + 2 : ℕ) : ℤ)) = E ^ (r + 2) := by
      rw [← zpow_natCast]; congr 1; push_cast; ring
    rw [e, prof_top hE (r + 2) le_rfl, mul_zero, add_zero] at h
    have : 0 < E ^ (r + 2) := by positivity
    by_contra hc
    nlinarith [not_lt.1 hc]
  -- all thresholds up to a kink
  have main : ∀ n : ℕ, n ≤ r + 2 → ∀ l : ℝ, 0 ≤ l → l ≤ E ^ (-(r + 2 : ℤ) + 2 * n) →
      a * (Fintype.card I - 1 + l) < l + (Fintype.card I - 1) * prof E (r + 2) l := by
    intro n
    induction n with
    | zero =>
      intro hn l hl hlE
      have h := hk 0 hn
      have e : E ^ (-(r + 2 : ℤ) + 2 * (0 : ℕ)) = (E ^ (r + 2))⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg]
        congr 1
      have hF : 0 < E ^ (r + 2) := by positivity
      rw [e] at h hlE
      rw [prof_bot hE (r + 2) (by positivity) (by rw [inv_mul_cancel₀ hF.ne'])] at h
      rw [prof_bot hE (r + 2) hl (by rwa [← le_div_iff₀ hF, one_div])]
      have hG : 0 < (E ^ (r + 2))⁻¹ := by positivity
      generalize (E ^ (r + 2))⁻¹ = G at h hlE hG
      generalize (Fintype.card I : ℝ) = K at h hK
      -- the difference is affine in the threshold and positive at both ends
      refine lt_of_mul_lt_mul_left ?_ hG.le
      have h1 := mul_le_mul_of_nonneg_left h.le hl
      have h2 : 0 ≤ (G - l) * ((K - 1) * (1 - a)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      rcases eq_or_lt_of_le hl with rfl | hl0
      · have : 0 < G * ((K - 1) * (1 - a)) := mul_pos hG (mul_pos (by linarith) (by linarith))
        linarith
      · have h1 := mul_lt_mul_of_pos_left h hl0
        linarith
    | succ n ih =>
      intro hn l hl hlE
      rcases le_or_gt l (E ^ (-(r + 2 : ℤ) + 2 * n)) with h | h
      · exact ih (by omega) l hl h
      have h0 := hk n (by omega)
      have h1 := hk (n + 1) hn
      set d : ℤ := -(r + 2 : ℤ) + 2 * n + 1 with hd
      have e0 : (-(r + 2 : ℤ) + 2 * n) = d - 1 := by rw [hd]; ring
      have e1 : (-(r + 2 : ℤ) + 2 * ((n + 1 : ℕ) : ℤ)) = d + 1 := by rw [hd]; push_cast; ring
      rw [e0] at h h0
      rw [e1] at h1 hlE
      have hlt : E ^ (d - 1) < E ^ (d + 1) := h.trans_le hlE
      obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * E ^ (d - 1) + (1 - s) * E ^ (d + 1) = l := by
        refine ⟨(E ^ (d + 1) - l) / (E ^ (d + 1) - E ^ (d - 1)), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith), ?_⟩
        have : E ^ (d + 1) - E ^ (d - 1) ≠ 0 := by linarith
        field_simp
        ring
      have hlin := prof_linear hE (r + 2) (d := d) ⟨(n : ℤ), by rw [hd]; push_cast; ring⟩ hs0 hs1
      rw [hs] at hlin
      rw [hlin, ← hs]
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · linarith
      · have := mul_lt_mul_of_pos_left h0 hs0'
        have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs1)
        linarith
  rcases le_or_gt l (E ^ (-(r + 2 : ℤ) + 2 * ((r + 2 : ℕ) : ℤ))) with h | h
  · exact main (r + 2) le_rfl l hl h
  · have h1 := hk (r + 2) le_rfl
    have e : E ^ (-(r + 2 : ℤ) + 2 * ((r + 2 : ℕ) : ℤ)) = E ^ (r + 2) := by
      rw [← zpow_natCast]; congr 1; push_cast; ring
    rw [e] at h h1
    rw [prof_top hE (r + 2) le_rfl] at h1
    rw [prof_top hE (r + 2) h.le]
    nlinarith

/-- The recursion for the exact profile of repeated binary randomized response. -/
private lemma prof_eq_rrProfile (ε ε' : ℝ) (T : ℕ) : prof (Real.exp ε) T (Real.exp ε') = rrProfile ε ε' T := by
  induction T generalizing ε' with
  | zero => simp [prof, rrProfile]
  | succ T ih =>
    have h1 : Real.exp ε' / Real.exp ε = Real.exp (ε' - ε) := (Real.exp_sub _ _).symm
    have h2 : Real.exp ε' * Real.exp ε = Real.exp (ε' + ε) := (Real.exp_add _ _).symm
    rw [prof, h1, h2, ih, ih]
    have hE : 0 < Real.exp ε := Real.exp_pos ε
    set p := rrProb ε with hp
    have hp1 : 1 - p = 1 / (Real.exp ε + 1) := by rw [hp, one_sub_rrProb, add_comm]
    have hp2 : p = Real.exp ε / (Real.exp ε + 1) := by rw [hp, rrProb, add_comm]
    let F : ℝ → ℕ → ℕ → ℝ := fun c i m => max 0 (p ^ i * (1 - p) ^ m - Real.exp c * (p ^ m * (1 - p) ^ i))
    have e0 : ∀ c, rrProfile ε c T = ∑ i ∈ range (T + 1), (T.choose i : ℝ) * F c i (T - i) := fun _ => rfl
    have e1 : rrProfile ε ε' (T + 1) = ∑ i ∈ range (T + 2), ((T + 1).choose i : ℝ) * F ε' i (T + 1 - i) := rfl
    have hpos : 0 ≤ p := rrProb_nonneg ε
    have hpos1 : 0 ≤ 1 - p := one_sub_rrProb_nonneg ε
    have hpE : p = Real.exp ε * (1 - p) := by rw [hp1, hp2]; ring
    have f1 : ∀ i m, F ε' (i + 1) m = p * F (ε' - ε) i m := fun i m => by
      simp only [F]
      rw [mul_max_of_nonneg _ _ hpos, mul_zero, Real.exp_sub]
      congr 1
      have : (1 - p) = p / Real.exp ε := by rw [eq_div_iff hE.ne']; linarith
      rw [pow_succ p i, pow_succ (1 - p) i]
      nth_rewrite 3 [this]
      ring
    have f2 : ∀ i m, F ε' i (m + 1) = (1 - p) * F (ε' + ε) i m := fun i m => by
      simp only [F]
      rw [mul_max_of_nonneg _ _ hpos1, mul_zero, Real.exp_add]
      congr 1
      rw [pow_succ p m, pow_succ (1 - p) m]
      linear_combination (-(Real.exp ε') * p ^ m * (1 - p) ^ i) * hpE
    rw [e1, Finset.sum_choose_succ_mul (F ε') T, e0, e0]
    have g1 : ∑ i ∈ range (T + 1), (T.choose i : ℝ) * F ε' i (T + 1 - i)
        = (1 - p) * ∑ i ∈ range (T + 1), (T.choose i : ℝ) * F (ε' + ε) i (T - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hi)), f2]
      ring
    have g2 : ∑ i ∈ range (T + 1), (T.choose i : ℝ) * F ε' (i + 1) (T - i)
        = p * ∑ i ∈ range (T + 1), (T.choose i : ℝ) * F (ε' - ε) i (T - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [f1]
      ring
    rw [g1, g2, hp1, hp2]
    ring

/-- **The strict gap at each threshold.** For `K ≥ 3`, `T ≥ 2` and `ε > 0`, the exact maximum is strictly smaller than the bound from the
exact binary profile `rrProfile ε ε' T`, for each real threshold `ε'`. -/
theorem optValue_lt_pairwise {K T : ℕ} (hK : 3 ≤ K) (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) (ε' : ℝ) :
    optValue (fun _ => Real.exp ε) T (uniform K)
      < (Real.exp ε' + (K - 1) * rrProfile ε ε' T) / (K - 1 + Real.exp ε') := by
  obtain ⟨r, rfl⟩ : ∃ r, T = r + 2 := ⟨T - 2, by omega⟩
  have : NeZero K := ⟨by omega⟩
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  obtain ⟨q, hq, hv⟩ := exists_stair hE (r + 2) (uniform K)
  have h := all_strict hE (by simpa using hK) hq (Real.exp_pos ε').le
  rw [Fintype.card_fin] at h
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  rw [hv, lt_div_iff₀ (by linarith [Real.exp_pos ε']), ← prof_eq_rrProfile]
  refine lt_of_eq_of_lt ?_ h
  simp only [uniform, ← mul_sum]
  ring

/-! ### The pairwise testing curve -/

/-- The threshold with the number `j`: `(2 j - T) ε`. -/
noncomputable def kink (ε : ℝ) (T j : ℕ) : ℝ := (2 * j - T) * ε

/-- **The pairwise testing curve** of `T` answers with the budget `ε`: the largest power at the size `x`, as the minimum of
`T + 1` lines. `test_le_pairCurve` and `pairCurve_attained` show that it is exact. -/
noncomputable def pairCurve (ε : ℝ) (T : ℕ) (x : ℝ) : ℝ :=
  (range (T + 1)).inf' nonempty_range_add_one fun j => Real.exp (kink ε T j) * x + rrProfile ε (kink ε T j) T

/-- **The bound for a guess from the pairwise testing curve**: the largest `a` with `a ≤ pairCurve ε T ((1 - a) / (K - 1))`
(`le_pairBound_iff`), as a minimum of `T + 1` numbers. -/
noncomputable def pairBound (K : ℕ) (ε : ℝ) (T : ℕ) : ℝ :=
  (range (T + 1)).inf' nonempty_range_add_one fun j =>
    (Real.exp (kink ε T j) + (K - 1) * rrProfile ε (kink ε T j) T) / (K - 1 + Real.exp (kink ε T j))

/-- `pairBound` is exactly the consequence of the curve. -/
theorem le_pairBound_iff {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) (T : ℕ) (a : ℝ) :
    a ≤ pairCurve ε T ((1 - a) / (K - 1)) ↔ a ≤ pairBound K ε T := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  simp only [pairCurve, pairBound, le_inf'_iff]
  refine forall₂_congr fun j _ => ?_
  have hx := Real.exp_pos (kink ε T j)
  rw [le_div_iff₀ (by linarith), ← mul_le_mul_iff_of_pos_right hK1]
  have : (Real.exp (kink ε T j) * ((1 - a) / (K - 1)) + rrProfile ε (kink ε T j) T) * (K - 1)
      = Real.exp (kink ε T j) * (1 - a) + (K - 1) * rrProfile ε (kink ε T j) T := by field_simp
  rw [this]
  constructor <;> intro h <;> linarith

/-- `pairBound` is a fixed point of the curve. -/
theorem pairBound_eq {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) (T : ℕ) :
    pairBound K ε T = pairCurve ε T ((1 - pairBound K ε T) / (K - 1)) := by
  refine le_antisymm ((le_pairBound_iff hK ε T _).2 le_rfl) ?_
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  obtain ⟨j, hj, h⟩ := exists_mem_eq_inf' (s := range (T + 1)) nonempty_range_add_one fun j =>
    (Real.exp (kink ε T j) + (K - 1) * rrProfile ε (kink ε T j) T) / (K - 1 + Real.exp (kink ε T j))
  refine (inf'_le _ hj).trans (le_of_eq ?_)
  change pairBound K ε T = _ at h
  have hx := Real.exp_pos (kink ε T j)
  rw [eq_div_iff (by linarith)] at h
  field_simp
  linarith

/-- **The strict gap, for the exact maximum.** -/
theorem optValue_lt_pairBound {K T : ℕ} (hK : 3 ≤ K) (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    optValue (fun _ => Real.exp ε) T (uniform K) < pairBound K ε T := by
  rw [pairBound, lt_inf'_iff]
  exact fun j _ => optValue_lt_pairwise hK hT hε _

/-- **The strict gap, for each adaptive mechanism.** -/
theorem successProb_lt_pairBound {K T : ℕ} (hK : 3 ≤ K) (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε)
    {P : List O → Fin K → O → ℝ} (hP : IsAdaptiveDP (fun _ => Real.exp ε) T P)
    {G : (Fin T → O) → Fin K → ℝ} (hG : ∀ s, IsLaw (G s)) :
    successProb T (uniform K) P G < pairBound K ε T := by
  have : NeZero K := ⟨by omega⟩
  exact (successProb_le (fun _ => Real.one_le_exp hε.le) hP hG).trans_lt (optValue_lt_pairBound hK hT hε)

omit [Fintype I] in
/-- The transcript probabilities have the sum one. -/
theorem sum_transcriptProb {E : ℕ → ℝ} {T : ℕ} {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) (i : I) :
    ∑ s, transcriptProb T P i s = 1 := by
  induction T generalizing E P with
  | zero => simp [transcriptProb]
  | succ T ih =>
    rw [← (Fin.consEquiv fun _ : Fin (T + 1) => O).sum_comp, Fintype.sum_prod_type]
    have e : ∀ (o : O) (s : Fin T → O), transcriptProb (T + 1) P i ((Fin.consEquiv fun _ : Fin (T + 1) => O) (o, s))
        = P [] i o * transcriptProb T (fun h => P (o :: h)) i s := fun o s => transcriptProb_cons T P i o s
    simp only [e, ← mul_sum, ih (hP.tail _), mul_one]
    exact ((hP [] (by simp)).1 i).2

omit [Fintype I] in
/-- Each test of a transcript is below each supporting line. -/
private lemma test_le {ε : ℝ} (hε : 0 < ε) {T : ℕ} {P : List O → I → O → ℝ}
    (hP : IsAdaptiveDP (fun _ => Real.exp ε) T P) {φ : (Fin T → O) → ℝ} (hφ : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) (i j : I) (ε' : ℝ) :
    ∑ s, transcriptProb T P i s * φ s
      ≤ Real.exp ε' * ∑ s, transcriptProb T P j s * φ s + rrProfile ε ε' T := by
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  let f : Bool → I := fun b => if b then i else j
  let u : Bool → ℝ := fun b => if b then 1 else Real.exp ε'
  let G : (Fin T → O) → Bool → ℝ := fun s b => if b then φ s else 1 - φ s
  have h := successProb_le (E := fun _ => Real.exp ε) (π := u) (fun _ => hE.le) (T := T)
    (P := fun h b => P h (f b)) (fun h hh => ⟨fun b => (hP h hh).1 _, fun b b' o => (hP h hh).2 _ _ o⟩)
    (G := G) (fun s => ⟨fun b => by
      cases b
      · simpa [G] using (hφ s).2
      · simpa [G] using (hφ s).1, by simp [G]⟩)
  obtain ⟨q, hq, hv⟩ := exists_stair hE T u
  rw [hv] at h
  have h1 := hq.pair_le hE true false true (Real.exp ε')
  rw [prof_eq_rrProfile] at h1
  have h2 := (hq.isLaw hE false).2
  have e : ∀ b s, transcriptProb T (fun h b => P h (f b)) b s = transcriptProb T P (f b) s := fun b s => rfl
  simp only [successProb, Fintype.sum_bool, e, u, G, f, ite_true, Bool.false_eq_true, ite_false, one_mul] at h h2
  have e2 : ∑ s, transcriptProb T P j s * (1 - φ s) = 1 - ∑ s, transcriptProb T P j s * φ s := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_transcriptProb hP]
  rw [e2] at h
  have e3 : q false false = 1 - q false true := by linarith
  rw [e3] at h
  linarith

omit [Fintype I] in
/-- **The pairwise bound for tests.** After `T` adaptive turns with the budget `ε`, each test between two secrets is below the curve. -/
theorem test_le_pairCurve {ε : ℝ} (hε : 0 < ε) {T : ℕ} {P : List O → I → O → ℝ}
    (hP : IsAdaptiveDP (fun _ => Real.exp ε) T P) {φ : (Fin T → O) → ℝ} (hφ : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) (i j : I) :
    ∑ s, transcriptProb T P i s * φ s ≤ pairCurve ε T (∑ s, transcriptProb T P j s * φ s) :=
  le_inf' _ _ fun _ _ => test_le hε hP hφ i j _

/-- The probability that `j` of `T` reports of binary randomized response are equal to a fixed binary label, if the secret has this
label. -/
private noncomputable def binP (ε : ℝ) (T j : ℕ) : ℝ := T.choose j * (rrProb ε ^ j * (1 - rrProb ε) ^ (T - j))

/-- The probability that `j` of the `T` reports are equal to the same label, if the secret has the other label. -/
private noncomputable def binQ (ε : ℝ) (T j : ℕ) : ℝ := T.choose j * (rrProb ε ^ (T - j) * (1 - rrProb ε) ^ j)

private lemma rrProb_pos (ε : ℝ) : 0 < rrProb ε := by unfold rrProb; positivity

private lemma one_sub_rrProb_pos (ε : ℝ) : 0 < 1 - rrProb ε := by rw [one_sub_rrProb]; positivity

private lemma binQ_pos (ε : ℝ) {T j : ℕ} (hj : j ∈ range (T + 1)) : 0 < binQ ε T j := by
  have h1 : (0 : ℝ) < T.choose j := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h2 := rrProb_pos ε
  have h3 := one_sub_rrProb_pos ε
  unfold binQ
  positivity

private lemma sum_binP (ε : ℝ) (T : ℕ) : ∑ j ∈ range (T + 1), binP ε T j = 1 := by
  have h := add_pow (rrProb ε) (1 - rrProb ε) T
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold binP; ring

private lemma sum_binQ (ε : ℝ) (T : ℕ) : ∑ j ∈ range (T + 1), binQ ε T j = 1 := by
  have h := add_pow (1 - rrProb ε) (rrProb ε) T
  rw [sub_add_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun j _ => by unfold binQ; ring

private lemma binP_reflect (ε : ℝ) {T j : ℕ} (hj : j ≤ T) : binP ε T (T - j) = binQ ε T j := by
  unfold binP binQ
  rw [Nat.choose_symm hj, Nat.sub_sub_self hj]

/-- The likelihood ratio at `j` is `e^((2 j - T) ε)`. -/
private lemma binP_eq (ε : ℝ) {T j : ℕ} (hj : j ∈ range (T + 1)) : binP ε T j = Real.exp (kink ε T j) * binQ ε T j := by
  have hj' : j ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hpE : rrProb ε = Real.exp ε * (1 - rrProb ε) := by rw [one_sub_rrProb, rrProb]; ring
  have e : Real.exp (kink ε T j) * Real.exp ε ^ (T - j) = Real.exp ε ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, kink, Nat.cast_sub hj']
    congr 1; ring
  have e1 : rrProb ε ^ j = Real.exp ε ^ j * (1 - rrProb ε) ^ j := by rw [← mul_pow, ← hpE]
  have e2 : rrProb ε ^ (T - j) = Real.exp ε ^ (T - j) * (1 - rrProb ε) ^ (T - j) := by rw [← mul_pow, ← hpE]
  unfold binP binQ
  rw [e1, e2, ← e]
  ring

private lemma binP_sub (ε c : ℝ) (T j : ℕ) : binP ε T j - Real.exp c * binQ ε T j
    = T.choose j * (rrProb ε ^ j * (1 - rrProb ε) ^ (T - j) - Real.exp c * (rrProb ε ^ (T - j) * (1 - rrProb ε) ^ j)) := by
  unfold binP binQ; ring

private lemma test_expand (ε c : ℝ) (T : ℕ) (t : ℕ → ℝ) :
    ∑ j ∈ range (T + 1), t j * (binP ε T j - Real.exp c * binQ ε T j)
      = ∑ j ∈ range (T + 1), t j * binP ε T j - Real.exp c * ∑ j ∈ range (T + 1), t j * binQ ε T j := by
  rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

/-- Each test of the number of reports that are equal to the fixed label is below each supporting line. -/
private lemma binom_test_le (ε c : ℝ) (T : ℕ) {t : ℕ → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    ∑ j ∈ range (T + 1), t j * binP ε T j
      ≤ Real.exp c * ∑ j ∈ range (T + 1), t j * binQ ε T j + rrProfile ε c T := by
  have : ∑ j ∈ range (T + 1), t j * (binP ε T j - Real.exp c * binQ ε T j) ≤ rrProfile ε c T := by
    unfold rrProfile
    refine sum_le_sum fun j _ => ?_
    rw [binP_sub, ← mul_assoc, mul_comm (t j), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 0 (rrProb ε ^ j * (1 - rrProb ε) ^ (T - j)
      - Real.exp c * (rrProb ε ^ (T - j) * (1 - rrProb ε) ^ j)) with h | h
    · rw [max_eq_right h]; exact mul_le_of_le_one_left h (ht j).2
    · rw [max_eq_left h]; exact mul_nonpos_of_nonneg_of_nonpos (ht j).1 h
  rw [test_expand] at this
  linarith

/-- The likelihood-ratio test with the size `x`. -/
private lemma exists_test {ε : ℝ} (hε : 0 < ε) (T : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t : ℕ → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧ ∑ j ∈ range (T + 1), t j * binQ ε T j = x ∧
      ∑ j ∈ range (T + 1), t j * binP ε T j = pairCurve ε T x := by
  have hQpos : ∀ j ∈ range (T + 1), 0 < binQ ε T j := fun j hj => binQ_pos ε hj
  have hQ1 := sum_binQ ε T
  -- the threshold
  obtain ⟨n, hn, hn1, hn2⟩ : ∃ n ∈ range (T + 1),
      ∑ j ∈ Ico (n + 1) (T + 1), binQ ε T j ≤ x ∧ x ≤ ∑ j ∈ Ico n (T + 1), binQ ε T j := by
    by_contra hcon
    push Not at hcon
    have : ∀ n, n ≤ T + 1 → x ≤ ∑ j ∈ Ico n (T + 1), binQ ε T j → False := by
      intro n hn
      induction hk : T + 1 - n generalizing n with
      | zero =>
        intro h
        obtain rfl : n = T + 1 := by omega
        rw [Ico_self, sum_empty] at h
        have h0 : x = 0 := le_antisymm h hx.1
        have h1 := hcon T (by simp) (by simp [h0])
        have h2 := hQpos T (by simp)
        have e : ∑ j ∈ Ico T (T + 1), binQ ε T j = binQ ε T T := by simp
        linarith
      | succ k ih =>
        intro h
        refine absurd h (not_le.2 (hcon n (mem_range.2 (by omega)) ?_))
        by_contra h2
        exact ih (n + 1) (by omega) (by omega) (not_le.1 h2).le
    exact this 0 (by omega) (by rw [← range_eq_Ico, hQ1]; exact hx.2)
  have hnT := mem_range.1 hn
  have hsplit : ∑ j ∈ Ico n (T + 1), binQ ε T j = binQ ε T n + ∑ j ∈ Ico (n + 1) (T + 1), binQ ε T j :=
    sum_eq_sum_Ico_succ_bot hnT _
  set c := (x - ∑ j ∈ Ico (n + 1) (T + 1), binQ ε T j) / binQ ε T n with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (hQpos n hn).le
  have hc1 : c ≤ 1 := (div_le_one (hQpos n hn)).2 (by linarith)
  let t : ℕ → ℝ := fun j => if j < n then 0 else if j = n then c else 1
  have ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1 := fun j => by
    simp only [t]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hc0, hc1⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hsize : ∑ j ∈ range (T + 1), t j * binQ ε T j = x := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) hnT.le, sum_eq_sum_Ico_succ_bot hnT]
    have z1 : ∑ j ∈ Ico 0 n, t j * binQ ε T j = 0 := sum_eq_zero fun j hj => by
      simp [t, (mem_Ico.1 hj).2]
    have z2 : ∑ j ∈ Ico (n + 1) (T + 1), t j * binQ ε T j = ∑ j ∈ Ico (n + 1) (T + 1), binQ ε T j :=
      sum_congr rfl fun j hj => by
        have := (mem_Ico.1 hj).1
        simp [t, show ¬ j < n by omega, show j ≠ n by omega]
    have z3 : t n * binQ ε T n = x - ∑ j ∈ Ico (n + 1) (T + 1), binQ ε T j := by
      simp only [t, lt_irrefl, ite_false, ite_true, hc]
      exact div_mul_cancel₀ _ (hQpos n hn).ne'
    rw [z1, z2, z3]; ring
  refine ⟨t, ht, hsize, le_antisymm (le_inf' _ _ fun j _ => ?_) ((inf'_le _ hn).trans (le_of_eq ?_))⟩
  · have := binom_test_le ε (kink ε T j) T ht
    rwa [hsize] at this
  · -- equality at the threshold `n`
    have key : ∑ j ∈ range (T + 1), t j * (binP ε T j - Real.exp (kink ε T n) * binQ ε T j)
        = rrProfile ε (kink ε T n) T := by
      unfold rrProfile
      refine sum_congr rfl fun j hj => ?_
      have e := binP_sub ε (kink ε T n) T j
      have e' : binP ε T j - Real.exp (kink ε T n) * binQ ε T j
          = (Real.exp (kink ε T j) - Real.exp (kink ε T n)) * binQ ε T j := by rw [binP_eq ε hj]; ring
      have hch : (0 : ℝ) < T.choose j := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))
      have hk : ∀ a b : ℕ, a ≤ b → Real.exp (kink ε T a) ≤ Real.exp (kink ε T b) := fun a b hab => by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hε.le)
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      rcases lt_trichotomy j n with h | h | h
      · have h1 : binP ε T j - Real.exp (kink ε T n) * binQ ε T j ≤ 0 := by
          rw [e']; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hk j n h.le]) (hQpos j hj).le
        rw [e] at h1
        rw [max_eq_left (nonpos_of_mul_nonpos_right h1 hch)]
        simp [t, h]
      · subst h
        rw [sub_self, zero_mul] at e'
        rw [e'] at e
        rw [e', (mul_eq_zero.1 e.symm).resolve_left hch.ne', max_self, mul_zero, mul_zero]
      · have h1 : 0 ≤ binP ε T j - Real.exp (kink ε T n) * binQ ε T j := by
          rw [e']; exact mul_nonneg (by linarith [hk n j h.le]) (hQpos j hj).le
        rw [e] at h1 ⊢
        rw [max_eq_right (nonneg_of_mul_nonneg_right h1 hch)]
        simp [t, show ¬ j < n by omega, show j ≠ n by omega]
    rw [test_expand, hsize] at key
    linarith

/-- **The curve is exact.** Let `j` be the number of reports, among `T` independent binary randomized responses, that are equal to a fixed
binary label. Each report is equal to the label with the probability `rrProb ε` for one secret, and `1 - rrProb ε` for the other secret.
For each size `x` in `[0, 1]` there is a randomized test of `j` that has the size `x` and the power `pairCurve ε T x`. The statement is
about the two binomial laws. -/
theorem pairCurve_attained {ε : ℝ} (hε : 0 < ε) (T : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t : ℕ → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      ∑ j ∈ range (T + 1), t j * (T.choose j * (rrProb ε ^ (T - j) * (1 - rrProb ε) ^ j)) = x ∧
      ∑ j ∈ range (T + 1), t j * (T.choose j * (rrProb ε ^ j * (1 - rrProb ε) ^ (T - j))) = pairCurve ε T x :=
  exists_test hε T hx

/-- The test that always accepts. -/
private lemma one_le_line (ε c : ℝ) (T : ℕ) : 1 ≤ Real.exp c + rrProfile ε c T := by
  have h := binom_test_le ε c T (t := fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  simpa only [one_mul, sum_binP, sum_binQ, mul_one] using h

/-- The pairwise testing curve has the properties of `1 - f` for a symmetric trade-off function `f`. -/
theorem isTradeoff_pairCurve {ε : ℝ} (hε : 0 < ε) (T : ℕ) : Extraction.IsTradeoff (pairCurve ε T) := by
  have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, pairCurve ε T x ≤ 1 := fun x hx => by
    obtain ⟨t, ht, -, h⟩ := exists_test hε T hx
    rw [← h, ← sum_binP ε T]
    refine sum_le_sum fun j _ => mul_le_of_le_one_left ?_ (ht j).2
    have h2 := rrProb_pos ε
    have h3 := one_sub_rrProb_pos ε
    unfold binP; positivity
  refine ⟨⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩, ?_, hle, ?_, fun x hx => ?_⟩
  · refine le_inf' _ _ fun j hj => ?_
    have h1 : pairCurve ε T x ≤ _ := inf'_le _ hj
    have h2 : pairCurve ε T y ≤ _ := inf'_le _ hj
    have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    simp only [smul_eq_mul]
    refine h3.trans (le_of_eq ?_)
    linear_combination (rrProfile ε (kink ε T j) T) * hab
  · exact le_inf' _ _ fun j _ => by simpa using rrProfile_nonneg ε _ T
  · refine le_antisymm (hle 1 ⟨zero_le_one, le_rfl⟩) (le_inf' _ _ fun j _ => ?_)
    rw [mul_one]
    exact one_le_line ε _ T
  · -- exchange the two hypotheses
    obtain ⟨t, ht, h1, h2⟩ := exists_test hε T hx
    refine le_inf' _ _ fun i _ => ?_
    have h := binom_test_le ε (kink ε T i) T (t := fun j => 1 - t (T - j))
      fun j => ⟨by linarith [(ht (T - j)).2], by linarith [(ht (T - j)).1]⟩
    have r1 : ∑ j ∈ range (T + 1), t (T - j) * binP ε T j = x := by
      rw [← h1, ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [show T + 1 - 1 - j = T - j by omega, Nat.sub_sub_self hj', binP_reflect ε hj']
    have r2 : ∑ j ∈ range (T + 1), t (T - j) * binQ ε T j = pairCurve ε T x := by
      rw [← h2, ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ T := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [show T + 1 - 1 - j = T - j by omega, Nat.sub_sub_self hj', ← binP_reflect ε (Nat.sub_le T j),
        Nat.sub_sub_self hj']
    simp only [sub_mul, one_mul, sum_sub_distrib, sum_binP, sum_binQ, r1, r2] at h
    exact h

/-- `pairBound` is at most the value of the total budget `T ε`. -/
theorem pairBound_le_total (K : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) :
    pairBound K ε T ≤ Real.exp (T * ε) / (K - 1 + Real.exp (T * ε)) := by
  refine (inf'_le _ (self_mem_range_succ T)).trans (le_of_eq ?_)
  have e : kink ε T T = T * ε := by unfold kink; ring
  rw [e, (rrProfile_eq_zero_iff hε _ T).2 le_rfl, mul_zero, add_zero]

/-- **What the curve alone allows.** For `K ≥ 2` equally likely secrets, `pairBound K ε T` is the largest probability of a correct guess over
all one-shot channels that satisfy the final curve `pairCurve ε T` for each ordered pair of secrets. The output of a channel is a set of
secrets that has at most one element with probability one. A channel need not have a decomposition into `T` private turns. -/
theorem isGreatest_pairBound {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    IsGreatest {x : ℝ | ∃ P : Fin K → Finset (Fin K) → ℝ, (∀ z, IsLaw (P z)) ∧ (∀ z S, P z S ≠ 0 → S.card ≤ 1) ∧
      (∀ z z', Extraction.CurveLE (pairCurve ε T) (P z) (P z')) ∧ x = ∑ z, Extraction.hit (P z) z / Fintype.card (Fin K)}
      (pairBound K ε T) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < K - 1 := by linarith
  have hlow : 1 / (K : ℝ) ≤ pairBound K ε T := by
    refine le_inf' _ _ fun j _ => ?_
    have h1 := one_le_line ε (kink ε T j) T
    have h2 := Real.exp_pos (kink ε T j)
    have h3 := rrProfile_nonneg ε (kink ε T j) T
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg hK1.le (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hK1.le hK1.le) h3]
  have hup : pairBound K ε T ≤ 1 := by
    refine (pairBound_le_total K hε.le T).trans ?_
    have := Real.exp_pos (T * ε)
    exact (div_le_one (by linarith)).2 (by linarith)
  have iff := fun {x : ℝ} (h0 : ((1 : ℕ) : ℝ) / Fintype.card (Fin K) ≤ x) (h1 : x ≤ 1) =>
    Extraction.replace_uniform_iff (Z := Fin K) (isTradeoff_pairCurve hε T) le_rfl
      (by rw [Fintype.card_fin]; omega) h0 h1
  simp only [Fintype.card_fin, Nat.cast_one, one_mul, mul_div_assoc, div_self hK1.ne', mul_one, le_pairBound_iff hK] at iff
  constructor
  · obtain ⟨P, h1, h2, h3, h4⟩ := (iff hlow hup).2 le_rfl
    exact ⟨P, h1, h2, h3, by simpa using h4⟩
  · rintro x ⟨P, h1, h2, h3, h4⟩
    rcases le_or_gt (1 / (K : ℝ)) x with h | h
    · have hx1 : x ≤ 1 := by
        rw [h4]
        refine (sum_le_sum fun z _ => div_le_div_of_nonneg_right (Extraction.hit_le_one (h1 z) z)
          (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
        exact mul_one_div_cancel (by linarith)
      exact (iff h hx1).1 ⟨P, h1, h2, h3, by simpa using h4⟩
    · exact h.le.trans hlow

/-- **The strict gap.** For `K ≥ 3` equally likely secrets, `T ≥ 2` turns and the same budget `ε > 0` in each turn, the exact maximum `W`
over all adaptive mechanisms is strictly smaller than the bound from the pairwise testing curve. The curve bound is at most the bound from
the total budget `T ε`, so `W` is also strictly smaller than the total-budget bound. -/
theorem strict_gap {K T : ℕ} (hK : 3 ≤ K) (hT : 2 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, IsGreatest (successSet (fun _ => Real.exp ε) T (uniform K)) W ∧ W < pairBound K ε T ∧
      pairBound K ε T ≤ Real.exp (T * ε) / (K - 1 + Real.exp (T * ε)) := by
  have : NeZero K := ⟨by omega⟩
  exact ⟨_, isGreatest_optValue (fun _ => Real.one_le_exp hε.le) T _, optValue_lt_pairBound hK hT hε,
    pairBound_le_total K hε.le T⟩

/-! ### Theorem 1 of arXiv 2612.07555v2 -/

/-- The success of the best guess after `T` releases. For a prior `π` it is the average of the largest posterior mass
(`W_T` in the paper). -/
noncomputable def bayesSuccess (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) : ℝ :=
  ∑ s : Fin T → O, ⨆ i, π i * transcriptProb T P i s

/-- The printed function `g_E(v) = E v / (1 + (E - 1) v)`. -/
noncomputable def amplify (E v : ℝ) : ℝ := E * v / (1 + (E - 1) * v)

/-- No guess is better than the best guess. -/
theorem successProb_le_bayesSuccess (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) {G : (Fin T → O) → I → ℝ}
    (hG : ∀ s, IsLaw (G s)) : successProb T π P G ≤ bayesSuccess T π P := by
  unfold successProb bayesSuccess
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  calc ∑ i, π i * (transcriptProb T P i s * G s i)
      = ∑ i, (π i * transcriptProb T P i s) * G s i := sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, (⨆ i, π i * transcriptProb T P i s) * G s i := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Finite.le_ciSup (fun i => π i * transcriptProb T P i s) i) ((hG s).1 i)
    _ = _ := by rw [← mul_sum, (hG s).2, mul_one]

/-- The best guess is a guess. -/
theorem exists_successProb_eq_bayesSuccess [Nonempty I] (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) :
    ∃ G : (Fin T → O) → I → ℝ, (∀ s, IsLaw (G s)) ∧ successProb T π P G = bayesSuccess T π P := by
  classical
  choose g hg using fun s : Fin T → O => exists_eq_ciSup_of_finite (f := fun i => π i * transcriptProb T P i s)
  refine ⟨fun s i => if i = g s then 1 else 0, fun s => ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩, ?_⟩
  unfold successProb bayesSuccess
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← hg s]
  simp

/-- The recursion bounds the success of the best guess. -/
theorem bayesSuccess_le_optValue [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {T : ℕ} (π : I → ℝ)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) : bayesSuccess T π P ≤ optValue E T π := by
  obtain ⟨G, hG, h⟩ := exists_successProb_eq_bayesSuccess T π P
  rw [← h]
  exact successProb_le hE hP hG

/-- The total-budget term of the printed theorem, for the uniform prior and equal budgets. -/
theorem amplify_uniform {K : ℕ} (hK : 1 ≤ K) (ε : ℝ) (T : ℕ) :
    amplify (∏ _t ∈ range T, Real.exp ε) (⨆ i, uniform K i) = Real.exp (T * ε) / (K - 1 + Real.exp (T * ε)) := by
  have : NeZero K := ⟨by omega⟩
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hF := Real.exp_pos (T * ε)
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have h1 : (K : ℝ) - 1 + Real.exp (T * ε) ≠ 0 := by linarith
  have e : 1 + (Real.exp (T * ε) - 1) * (1 / K) = (K - 1 + Real.exp (T * ε)) / K := by field_simp; ring
  simp only [prod_const, card_range, uniform, ciSup_const, amplify, ← Real.exp_nat_mul]
  rw [e, div_div_eq_mul_div, mul_assoc, one_div_mul_cancel hK0, mul_one]

omit [Fintype I] in
private lemma bayesSuccess_succ (T : ℕ) (π : I → ℝ) (P : List O → I → O → ℝ) :
    bayesSuccess (T + 1) π P = ∑ o, bayesSuccess T (fun i => π i * P [] i o) (fun h => P (o :: h)) := by
  unfold bayesSuccess
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => O).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => sum_congr rfl fun s _ => iSup_congr fun i => ?_
  have : (Fin.consEquiv fun _ : Fin (T + 1) => O) (o, s) = Fin.cons o s := rfl
  rw [this, transcriptProb_cons, mul_assoc]

/-- One more release, in linear form: the tangent of `amplify` at `V`. -/
private lemma bayesSuccess_succ_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E (T + 1) P) (V : ℝ) :
    (1 + (E T - 1) * V) ^ 2 * bayesSuccess (T + 1) π P
      ≤ E T * bayesSuccess T π P + E T * (E T - 1) * V ^ 2 * ∑ i, π i := by
  induction T generalizing E π P with
  | zero =>
    have h0 := hP [] (by simp)
    simp only [List.length_nil] at h0
    rw [bayesSuccess_succ]
    have e : ∀ (π : I → ℝ) (P : List O → I → O → ℝ), bayesSuccess 0 π P = ⨆ i, π i := fun π P => by
      simp [bayesSuccess, transcriptProb]
    simp only [e]
    have hE0 := hE 0
    set e := E 0
    set v := ⨆ i, π i with hv
    set m := ∑ i, π i with hm
    have hle : ∀ i, π i ≤ v := fun i => Finite.le_ciSup π i
    have hv0 : 0 ≤ v := (hπ (Classical.arbitrary I)).trans (hle _)
    have hm0 : 0 ≤ m := sum_nonneg fun i _ => hπ i
    have hsum : ∑ o, ∑ j, π j * P [] j o = m := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← mul_sum, (h0.1 j).2, mul_one]
    -- one output
    have key : ∀ o, (⨆ i, π i * P [] i o) * (m + (e - 1) * v) ≤ e * v * ∑ j, π j * P [] j o := by
      intro o
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => π i * P [] i o)
      rw [← hi]
      have hp := (h0.1 i).1 o
      have h1 : P [] i o * (m + (e - 1) * π i) ≤ e * ∑ j, π j * P [] j o := by
        have h2 : ∑ j, π j * (e * P [] j o - P [] i o) ≥ π i * (e * P [] i o - P [] i o) :=
          single_le_sum (f := fun j => π j * (e * P [] j o - P [] i o))
            (fun j _ => mul_nonneg (hπ j) (sub_nonneg.2 (h0.2 i j o))) (mem_univ i)
        have h3 : ∑ j, π j * (e * P [] j o - P [] i o) = e * ∑ j, π j * P [] j o - m * P [] i o := by
          rw [mul_sum, hm, sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
        rw [h3] at h2
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 hv0
      have h5 : 0 ≤ P [] i o * m * (v - π i) := mul_nonneg (mul_nonneg hp hm0) (sub_nonneg.2 (hle i))
      linarith
    have hB := sum_le_sum fun o (_ : o ∈ univ) => key o
    rw [← sum_mul, ← mul_sum, hsum] at hB
    set B := ∑ o, ⨆ i, π i * P [] i o with hBdef
    rcases eq_or_lt_of_le hm0 with hz | hz
    · -- total weight zero
      have hπ0 : ∀ i, π i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hπ i).1 hz.symm i (mem_univ i)
      have hB0 : B = 0 := by simp [hBdef, hπ0]
      rw [hB0, mul_zero]
      exact add_nonneg (mul_nonneg (by linarith) hv0)
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg V)) hm0)
    · have hD : 0 < m + (e - 1) * v := by
        have := mul_nonneg (sub_nonneg.2 hE0) hv0
        linarith
      refine le_of_mul_le_mul_right ?_ hD
      have h1 := mul_le_mul_of_nonneg_left hB (sq_nonneg (1 + (e - 1) * V))
      have h2 : 0 ≤ e * (e - 1) * (v - V * m) ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      linarith
  | succ T ih =>
    have h0 := hP [] (by simp)
    rw [bayesSuccess_succ, bayesSuccess_succ (T := T), mul_sum, mul_sum]
    have hsum : ∑ i, π i = ∑ o, ∑ i, π i * P [] i o := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← mul_sum, (h0.1 j).2, mul_one]
    rw [hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun o _ => ih (fun t => hE (t + 1)) (fun i => mul_nonneg (hπ i) ((h0.1 i).1 o)) (hP.tail o)

/-- `amplify E` is monotone. -/
theorem amplify_mono {E v w : ℝ} (hE : 1 ≤ E) (hv : 0 ≤ v) (h : v ≤ w) : amplify E v ≤ amplify E w := by
  have h1 := mul_nonneg (sub_nonneg.2 hE) hv
  have h2 := mul_nonneg (sub_nonneg.2 hE) (hv.trans h)
  unfold amplify
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ E)
  linarith

/-- The composition rule `g_E(g_F(v)) = g_(E F)(v)`. -/
theorem amplify_amplify {E F v : ℝ} (hE : 1 ≤ E) (hF : 1 ≤ F) (hv : 0 ≤ v) :
    amplify E (amplify F v) = amplify (E * F) v := by
  have h1 : 0 < 1 + (F - 1) * v := by have := mul_nonneg (sub_nonneg.2 hF) hv; linarith
  have h2 : 0 < 1 + (E * F - 1) * v := by
    have := mul_nonneg (by nlinarith : (0 : ℝ) ≤ E * F - 1) hv; linarith
  have h3 : 1 + (E - 1) * (F * v / (1 + (F - 1) * v)) = (1 + (E * F - 1) * v) / (1 + (F - 1) * v) := by
    rw [eq_div_iff h1.ne', add_mul, mul_assoc, div_mul_cancel₀ _ h1.ne']
    ring
  unfold amplify
  rw [h3, div_div_eq_mul_div, mul_assoc E, div_mul_cancel₀ _ h1.ne', mul_assoc E F v]

/-- The success is nonnegative. -/
theorem bayesSuccess_nonneg [Nonempty I] {E : ℕ → ℝ} {T : ℕ} {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) : 0 ≤ bayesSuccess T π P := by
  refine sum_nonneg fun s _ => ?_
  have i := Classical.arbitrary I
  refine le_trans (mul_nonneg (hπ i) (prod_nonneg fun t _ => ?_)) (Finite.le_ciSup (fun i => π i * transcriptProb T P i s) i)
  exact ((hP _ (by simp)).1 i).1 _

omit [Fintype I] in
/-- A mechanism with `T` turns is also a mechanism with fewer turns. -/
theorem IsAdaptiveDP.of_le {E : ℕ → ℝ} {T T' : ℕ} (h : T' ≤ T) {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) :
    IsAdaptiveDP E T' P := fun l hl => hP l (hl.trans_le h)

private lemma one_le_prod_budget {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (s : Finset ℕ) : 1 ≤ ∏ t ∈ s, E t :=
  prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun t _ => hE t

/-- **From `j` releases to `j + r` releases.** -/
theorem bayesSuccess_add_le [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (j r : ℕ) {π : I → ℝ} (hπ : IsLaw π)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E (j + r) P) :
    bayesSuccess (j + r) π P ≤ amplify (∏ t ∈ Ico j (j + r), E t) (bayesSuccess j π P) := by
  induction r with
  | zero => simp [amplify]
  | succ r ih =>
    have h1 := ih (hP.of_le (by omega))
    have hj0 := bayesSuccess_nonneg hπ.1 (hP.of_le (by omega : j ≤ j + (r + 1)))
    have hr0 := bayesSuccess_nonneg hπ.1 (hP.of_le (by omega : j + r ≤ j + (r + 1)))
    have hprod := one_le_prod_budget hE (Ico j (j + r))
    have hstep := bayesSuccess_succ_le hE (j + r) hπ.1 hP (bayesSuccess (j + r) π P)
    rw [hπ.2, mul_one] at hstep
    have hE' := hE (j + r)
    have h2 : bayesSuccess (j + (r + 1)) π P ≤ amplify (E (j + r)) (bayesSuccess (j + r) π P) := by
      have hD : 0 < 1 + (E (j + r) - 1) * bayesSuccess (j + r) π P := by
        have := mul_nonneg (sub_nonneg.2 hE') hr0; linarith
      rw [amplify, le_div_iff₀ hD]
      refine le_of_mul_le_mul_right ?_ hD
      refine le_trans (le_of_eq ?_) (hstep.trans (le_of_eq ?_))
      · rw [← add_assoc]; ring
      · ring
    refine h2.trans ((amplify_mono hE' hr0 h1).trans (le_of_eq ?_))
    rw [amplify_amplify hE' hprod hj0, ← add_assoc, prod_Ico_succ_top (by omega), mul_comm]

/-- **The conclusion of Theorem 1 of arXiv 2612.07555v2, from unconditional error floors.** `W_T` is at most the total-budget term
`g_{∏ E_t}(W_0)`, where `W_0 = max_i π i`, and at most each floor term `g_{∏_{t > j} E_t}(1 - d_j)` for `1 ≤ j ≤ T`. In the numbering of this
file, the turns after release `j` are `j, ..., T - 1`. The hypothesis `hd` is an average over the histories. The paper has a conditional
floor at each reached history, which implies `hd`; see `printed_theorem_one_conditional`. -/
theorem printed_theorem_one [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {T : ℕ} {π : I → ℝ} (hπ : IsLaw π)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) {d : ℕ → ℝ}
    (hd : ∀ j ∈ Icc 1 T, bayesSuccess j π P ≤ 1 - d j) :
    bayesSuccess T π P ≤ amplify (∏ t ∈ range T, E t) (⨆ i, π i) ∧
      ∀ j ∈ Icc 1 T, bayesSuccess T π P ≤ amplify (∏ t ∈ Ico j T, E t) (1 - d j) := by
  constructor
  · have h := bayesSuccess_add_le hE 0 T hπ (by simpa using hP)
    have e : bayesSuccess 0 π P = ⨆ i, π i := by simp [bayesSuccess, transcriptProb]
    rwa [e, zero_add, ← range_eq_Ico] at h
  · intro j hj
    obtain ⟨hj1, hjT⟩ := mem_Icc.1 hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjT
    refine (bayesSuccess_add_le hE j r hπ hP).trans (amplify_mono (one_le_prod_budget hE _)
      (bayesSuccess_nonneg hπ.1 (hP.of_le hjT)) (hd j hj))

/-! ### Small cases -/

/-- **One turn.** For `T = 1` and the uniform prior, the exact maximum is `e^ε / (K - 1 + e^ε)`. This is the total-budget bound. So the
strict gap needs `T ≥ 2`. -/
theorem optValue_one_uniform {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    optValue (fun _ => Real.exp ε) 1 (uniform K) = Real.exp ε / (K - 1 + Real.exp ε) := by
  have : NeZero K := ⟨by omega⟩
  have hE : ∀ t : ℕ, 1 ≤ (fun _ : ℕ => Real.exp ε) t := fun _ => Real.one_le_exp hε
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hD : 0 < K - 1 + Real.exp ε := by linarith
  apply le_antisymm
  · refine optValue_one_le hE (by positivity) fun S hS => ?_
    have hm1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have hmK : (S.card : ℝ) ≤ K := by exact_mod_cast (by simpa using card_le_univ S : S.card ≤ K)
    simp only [uniform, sum_const, nsmul_eq_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hmK)]
  · have h := le_optValue_one hE (u := uniform K) (fun _ => by unfold uniform; positivity) (S := univ) univ_nonempty
    refine le_trans (le_of_eq ?_) h
    simp only [uniform, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel (by linarith)]
    congr 1 <;> ring

/-- **Two secrets.** For `K = 2` the exact maximum is `(1 + δ)/2` with the profile `δ = rrProfile ε 0 T` of `T` binary randomized
responses. -/
theorem optValue_two_secrets {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    optValue (fun _ => Real.exp ε) T (uniform 2) = (1 + rrProfile ε 0 T) / 2 := by
  have hE1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  have hE : ∀ t : ℕ, 1 ≤ (fun _ : ℕ => Real.exp ε) t := fun _ => hE1.le
  rw [← prof_eq_rrProfile, Real.exp_zero]
  generalize Real.exp ε = E at hE hE1
  have low : ∀ (T : ℕ) (l : ℝ), l + prof E T l ≤ optValue (fun _ => E) T ![1, l] := by
    intro T
    induction T with
    | zero =>
      intro l
      have h0 : (1 : ℝ) ≤ optValue (fun _ => E) 0 ![1, l] := Finite.le_ciSup ![1, l] 0
      have h1 : l ≤ optValue (fun _ => E) 0 ![1, l] := Finite.le_ciSup ![1, l] 1
      rw [prof]
      rcases max_cases 0 (1 - l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    | succ T ih =>
      intro l
      have hE0 : 0 < E := by linarith
      have h := channel_le hE T ![1, l] (P := fun i o : Fin 2 => if i = o then E / (E + 1) else 1 / (E + 1))
        (fun i => ⟨fun o => by dsimp only; split_ifs <;> positivity, by
          rw [Fin.sum_univ_two]
          have : E / (E + 1) + 1 / (E + 1) = 1 := by field_simp
          fin_cases i
          · simpa using this
          · simpa [add_comm] using this⟩)
        (fun i j o => by
          have h1 : 1 / (E + 1) ≤ E / (E + 1) := div_le_div_of_nonneg_right hE1.le (by linarith)
          have h2 : E * (1 / (E + 1)) = E / (E + 1) := by ring
          have h3 : E / (E + 1) ≤ E * (E / (E + 1)) := le_mul_of_one_le_left (by positivity) hE1.le
          split_ifs <;> linarith)
      refine le_trans ?_ h
      rw [Fin.sum_univ_two]
      have e0 : (fun i : Fin 2 => ![1, l] i * if i = 0 then E / (E + 1) else 1 / (E + 1))
          = fun i => E / (E + 1) * ![1, l / E] i := by
        funext i; fin_cases i <;> simp; field_simp
      have e1 : (fun i : Fin 2 => ![1, l] i * if i = 1 then E / (E + 1) else 1 / (E + 1))
          = fun i => 1 / (E + 1) * ![1, l * E] i := by
        funext i; fin_cases i <;> simp; field_simp
      rw [e0, e1, optValue_smul (fun t => hE (t + 1)) T _ (by positivity),
        optValue_smul (fun t => hE (t + 1)) T _ (by positivity)]
      have i0 := mul_le_mul_of_nonneg_left (ih (l / E)) (by positivity : 0 ≤ E / (E + 1))
      have i1 := mul_le_mul_of_nonneg_left (ih (l * E)) (by positivity : 0 ≤ 1 / (E + 1))
      refine le_trans (le_of_eq ?_) (add_le_add i0 i1)
      rw [prof]
      field_simp
      ring
  have e : uniform 2 = fun i => 1 / 2 * ![1, 1] i := by
    funext i; fin_cases i <;> simp [uniform]
  apply le_antisymm
  · obtain ⟨q, hq, hv⟩ := exists_stair hE1 T (uniform 2)
    have h1 := hq.pair_le hE1 0 1 0 1
    have h2 := (hq.isLaw hE1 1).2
    rw [hv]
    simp only [Fin.sum_univ_two, uniform] at h2 ⊢
    push_cast
    linarith
  · rw [e, optValue_smul hE T _ (by norm_num)]
    have := low T 1
    linarith

/-- The exact value for two turns, if `m` is the best number of candidates. -/
private lemma twoTurn_sup {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {m : ℕ} (hm : m ∈ Icc 1 K)
    (h : ∀ n ∈ Icc 1 K, twoTurn K a b n ≤ twoTurn K a b m) :
    IsGreatest (successSet (twoBudgets a b) 2 (uniform K)) (twoTurn K a b m) := by
  have := isGreatest_twoTurn hK ha hb
  rwa [le_antisymm (sup'_le _ _ h) (le_sup' (twoTurn K a b) hm)] at this

/-- **The best number of candidates.** One more candidate is at least as good if and only if
`m (m + 1) (a - 1) ≤ K (b - 1)`. For equal budgets this is `m (m + 1) ≤ K`. -/
theorem twoTurn_le_succ_iff {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    twoTurn K a b m ≤ twoTurn K a b (m + 1) ↔ m * (m + 1) * (a - 1) ≤ K * (b - 1) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : 0 < a - 1 := by linarith
  have h1 : 0 < (b + m - 1) * (K + m * (a - 1)) := mul_pos (by linarith) (by positivity)
  have h2 : 0 < (b + (m + 1 : ℕ) - 1) * (K + (m + 1 : ℕ) * (a - 1)) := by
    push_cast; exact mul_pos (by linarith) (by positivity)
  unfold twoTurn
  rw [div_le_div_iff₀ h1 h2, ← sub_nonneg, ← sub_nonneg (a := (K : ℝ) * (b - 1))]
  have e : ((m + 1 : ℕ) : ℝ) * a * b * ((b + m - 1) * (K + m * (a - 1)))
      - m * a * b * ((b + (m + 1 : ℕ) - 1) * (K + (m + 1 : ℕ) * (a - 1)))
      = a * b * (K * (b - 1) - m * (m + 1) * (a - 1)) := by push_cast; ring
  rw [e]
  exact mul_nonneg_iff_of_pos_left (by nlinarith)

/-- **Three secrets, two turns, equal budgets.** -/
theorem isGreatest_three_two {E : ℝ} (hE : 1 ≤ E) :
    IsGreatest (successSet (twoBudgets E E) 2 (uniform 3)) (2 * E ^ 2 / ((E + 1) * (2 * E + 1))) := by
  have h := twoTurn_sup (K := 3) (by norm_num) hE hE (m := 2) (by simp) fun n hn => by
    have hn' : n = 1 ∨ n = 2 ∨ n = 3 := by have := mem_Icc.1 hn; omega
    unfold twoTurn
    rcases hn' with rfl | rfl | rfl
    · push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith [mul_nonneg (sq_nonneg E) (sub_nonneg.2 hE)]
    · exact le_rfl
    · push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith [mul_nonneg (sq_nonneg E) (sub_nonneg.2 hE)]
  convert h using 1
  unfold twoTurn
  push_cast
  congr 1 <;> ring

/-- **Four secrets, two turns, equal budgets.** -/
theorem isGreatest_four_two {E : ℝ} (hE : 1 ≤ E) :
    IsGreatest (successSet (twoBudgets E E) 2 (uniform 4)) (E ^ 2 / (E + 1) ^ 2) := by
  have h := twoTurn_sup (K := 4) (by norm_num) hE hE (m := 2) (by simp) fun n hn => by
    have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by have := mem_Icc.1 hn; omega
    have h2 := mul_nonneg (sq_nonneg E) (sub_nonneg.2 hE)
    unfold twoTurn
    rcases hn' with rfl | rfl | rfl | rfl
    · push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    · exact le_rfl
    · push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    · push_cast
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
  convert h using 1
  unfold twoTurn
  push_cast
  rw [div_eq_div_iff (by positivity) (by nlinarith)]
  ring

/-- **The order of the budgets matters.** For five secrets and two turns, the limits `(2, 3)` give `9/20` and the
limits `(3, 2)` give `4/9`. -/
theorem isGreatest_five_two_three :
    IsGreatest (successSet (twoBudgets 2 3) 2 (uniform 5)) (9 / 20) ∧
      IsGreatest (successSet (twoBudgets 3 2) 2 (uniform 5)) (4 / 9) := by
  constructor
  · have h := twoTurn_sup (K := 5) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num) (m := 3) (by simp)
      fun n hn => by
        have := mem_Icc.1 hn
        have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hn' with rfl | rfl | rfl | rfl | rfl <;> norm_num [twoTurn]
    convert h using 1
    norm_num [twoTurn]
  · have h := twoTurn_sup (K := 5) (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num) (m := 2) (by simp)
      fun n hn => by
        have := mem_Icc.1 hn
        have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hn' with rfl | rfl | rfl | rfl | rfl <;> norm_num [twoTurn]
    convert h using 1
    norm_num [twoTurn]

/-- **Three secrets, two turns, `e^ε = 2`.** The exact maximum is `8/15`, the bound from the pairwise testing curve is `5/9`, and the
total-budget term of the printed theorem is `2/3`. -/
theorem three_two_example :
    IsGreatest (successSet (fun _ => Real.exp (Real.log 2)) 2 (uniform 3)) (8 / 15) ∧
      pairBound 3 (Real.log 2) 2 = 5 / 9 ∧
      amplify (∏ _t ∈ range 2, Real.exp (Real.log 2)) (⨆ i, uniform 3 i) = 2 / 3 := by
  have hE : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := isGreatest_three_two (E := 2) (by norm_num)
    have e : twoBudgets 2 2 = fun _ => Real.exp (Real.log 2) := by funext t; simp [twoBudgets, hE]
    rw [e] at h
    convert h using 1
    norm_num
  · have k0 : Real.exp (kink (Real.log 2) 2 0) = 1 / 4 := by
      have : kink (Real.log 2) 2 0 = -(Real.log 2 + Real.log 2) := by simp [kink]; ring
      rw [this, Real.exp_neg, Real.exp_add, hE]; norm_num
    have k1 : Real.exp (kink (Real.log 2) 2 1) = 1 := by simp [kink]
    have k2 : Real.exp (kink (Real.log 2) 2 2) = 4 := by
      have : kink (Real.log 2) 2 2 = Real.log 2 + Real.log 2 := by simp [kink]; ring
      rw [this, Real.exp_add, hE]; norm_num
    have r0 : rrProfile (Real.log 2) (kink (Real.log 2) 2 0) 2 = 3 / 4 := by
      rw [← prof_eq_rrProfile, k0, hE]; norm_num [prof]
    have r1 : rrProfile (Real.log 2) (kink (Real.log 2) 2 1) 2 = 1 / 3 := by
      rw [← prof_eq_rrProfile, k1, hE]; norm_num [prof]
    have r2 : rrProfile (Real.log 2) (kink (Real.log 2) 2 2) 2 = 0 := by
      rw [← prof_eq_rrProfile, k2, hE]; norm_num [prof]
    apply le_antisymm
    · refine (inf'_le _ (by simp : 1 ∈ range (2 + 1))).trans (le_of_eq ?_)
      rw [r1, k1]; norm_num
    · refine le_inf' _ _ fun j hj => ?_
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by have := mem_range.1 hj; omega
      rcases hj' with rfl | rfl | rfl
      · rw [r0, k0]; norm_num
      · rw [r1, k1]; norm_num
      · rw [r2, k2]; norm_num
  · simp only [prod_const, card_range, hE, uniform, ciSup_const, amplify]
    norm_num

/-- **The printed bound in the worked example.** For five secrets, five turns, `ε = 1/2`, the floors `0.58` (turns 1 to 4)
and `0.2` (turn 5), the total-budget term is larger than `3/4` and each floor term is larger than `0.544`. -/
theorem printed_bound_example {d : ℕ → ℝ} (hd : ∀ j ∈ Icc 1 4, d j = 58 / 100) (hd5 : d 5 = 2 / 10) :
    3 / 4 < amplify (∏ _t ∈ range 5, Real.exp (1 / 2)) (⨆ i, uniform 5 i) ∧
      ∀ j ∈ Icc 1 5, 544 / 1000 < amplify (∏ _t ∈ Ico j 5, Real.exp (1 / 2)) (1 - d j) := by
  have hx : 16487 / 10000 ≤ Real.exp (1 / 2) := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [h1]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  generalize Real.exp (1 / 2) = x at hx
  have hE : ∀ (c v : ℝ) {E : ℝ}, 0 ≤ v → v < 1 → 1 ≤ c → c ≤ E → amplify c v ≤ amplify E v := by
    intro c v E hv hv1 hc hcE
    unfold amplify
    have h1 := mul_nonneg (sub_nonneg.2 hc) hv
    have h2 := mul_nonneg (sub_nonneg.2 (hc.trans hcE)) hv
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hv (sub_nonneg.2 hv1.le)) (sub_nonneg.2 hcE)]
  constructor
  · simp only [prod_const, card_range, uniform, ciSup_const]
    refine lt_of_lt_of_le ?_ (hE ((16487 / 10000) ^ 5) _ (by norm_num) (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) hx 5))
    norm_num [amplify]
  · intro j hj
    rcases eq_or_ne j 5 with rfl | hj5
    · rw [hd5]; norm_num [amplify]
    · obtain ⟨h1, h2⟩ := mem_Icc.1 hj
      rw [hd j (mem_Icc.2 ⟨h1, by omega⟩), prod_const, Nat.card_Ico]
      have hx1 : 1 ≤ x := by linarith
      refine lt_of_lt_of_le ?_ (hE (16487 / 10000) _ (by norm_num) (by norm_num) (by norm_num)
        (hx.trans (le_self_pow₀ hx1 (by omega))))
      norm_num [amplify]

/-! ### The certificate for five secrets and five turns -/

/-- The dual certificate. An entry is a state and its dual vector, multiplied by `certScale`. The state `[s_0, ..., s_{r-1}]` has `r` turns
left, and `s_j` secrets have the weight `x^(-j)` relative to the leaders, with `x = 16487213/10^7`. Secrets at the distance `r` or more
have the dual value zero. -/
private def dualTable : List (List ℕ × List ℕ) :=
  [
    ([1], [100000000]), ([2], [62245934]), ([3], [45186277]), ([4], [35466125]), ([5], [29187514]),
    ([1, 0], [100000000, 0]), ([1, 1], [85746305, 23500373]), ([1, 2], [79305590, 17059658]), ([1, 3], [73887627,
    14350676]), ([1, 4], [69954557, 12384141]), ([2, 0], [62245934, 0]), ([2, 1], [59025577, 10618943]), ([2, 2],
    [57190701, 8334671]), ([2, 3], [55867200, 7011170]), ([3, 0], [47761521, 0]), ([3, 1], [47761521, 0]), ([3, 2],
    [47112116, 1395392]), ([4, 0], [38745563, 0]), ([4, 1], [38745563, 0]), ([5, 0], [32592976, 0]),
    ([1, 0, 4], [88324660, 0, 4812346]), ([1, 1, 3], [79784275, 23500377, 3276574]), ([1, 2, 2], [75091779,
    20466091, 1051470]), ([1, 3, 1], [72212868, 16734201, 0]), ([1, 4, 0], [68001616, 14628026, 0]), ([2, 0, 3],
    [68001615, 0, 0]), ([2, 1, 2], [63992533, 10618942, 0]), ([2, 2, 1], [59983450, 10618943, 0]), ([2, 3, 0],
    [56921749, 9931209, 0]), ([3, 0, 2], [51252492, 0, 0]), ([3, 1, 1], [48804316, 8932714, 0]), ([3, 2, 0],
    [46356139, 8932714, 0]), ([4, 0, 1], [41473965, 0, 0]), ([4, 1, 0], [40079057, 6484536, 0]), ([5, 0, 0],
    [34876488, 0, 0]),
    ([1, 4, 0, 0], [65867468, 17190631, 0, 0]), ([2, 3, 0, 0], [56693641, 12429133, 0, 0]), ([3, 2, 0, 0],
    [48938100, 9105353, 0, 0]), ([4, 1, 0, 0], [42780183, 6181776, 0, 0]), ([5, 0, 0, 0], [37605359, 0, 0, 0]),
    ([5, 0, 0, 0, 0], [39447848, 0, 0, 0, 0])
  ]

/-- The scale of the certificate. -/
private def certScale : ℕ := 100000000

/-- The dual vector of a state. -/
private def dualOf (s : List ℕ) : List ℕ := (dualTable.lookup s).getD []

/-- The certified value of a state, multiplied by `certScale`. -/
private def stateValue (s : List ℕ) : ℕ :=
  if s = [] then certScale else ((List.range s.length).map fun j => s.getD j 0 * (dualOf s).getD j 0).sum

/-- The state after one output that favors `c_j` secrets at the distance `j`. -/
private def nextState (r : ℕ) (s c : List ℕ) : List ℕ :=
  (List.range r).map fun j =>
    if c.getD 0 0 = 0 then s.getD j 0 - c.getD j 0 + c.getD (j + 1) 0
    else c.getD j 0 + if j = 0 then 0 else s.getD (j - 1) 0 - c.getD (j - 1) 0

/-- All count vectors below a state. -/
private def countsBelow : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: s => (List.range (a + 1)).flatMap fun x => (countsBelow s).map (x :: ·)

/-- One column inequality of the dual linear program. -/
private def columnOK (s c : List ℕ) : Bool :=
  (s.length == 1 || (dualTable.lookup (nextState (s.length - 1) s c)).isSome) &&
  Nat.ble ((if c.getD 0 0 = 0 then 10000000 else 16487213) * stateValue (nextState (s.length - 1) s c))
    (((List.range s.length).map fun j =>
      (10000000 * s.getD j 0 + 6487213 * c.getD j 0) * (dualOf s).getD j 0).sum)

/-- All column inequalities of the table. -/
private def certOK : Bool :=
  dualTable.all fun e => (countsBelow e.1).all fun c => columnOK e.1 c

/-- The kernel checks the certificate. -/
private lemma certOK_eq : certOK = true := by decide +kernel

private lemma root_value : stateValue [5, 0, 0, 0, 0] = 197239240 := by decide +kernel

/-! ### Soundness of the certificate -/

private lemma mem_countsBelow {s c : List ℕ} : c ∈ countsBelow s ↔ List.Forall₂ (· ≤ ·) c s := by
  induction s generalizing c with
  | nil => simp [countsBelow]
  | cons a s ih =>
    simp only [countsBelow, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    constructor
    · rintro ⟨x, hx, c', hc', rfl⟩
      exact List.Forall₂.cons (by omega) hc'
    · intro h
      cases h with
      | cons h1 h2 => exact ⟨_, by omega, _, h2, rfl⟩

/-- The numbers of members of `A` at the distances `0, ..., r - 1`. -/
private def hist (r : ℕ) (n : I → ℕ) (A : Finset I) : List ℕ :=
  (List.range r).map fun j => (A.filter fun i => n i = j).card

omit [Fintype I] in
private lemma hist_length (r : ℕ) (n : I → ℕ) (A : Finset I) : (hist r n A).length = r := by simp [hist]

omit [Fintype I] in
private lemma hist_getD {r j : ℕ} (h : j < r) (n : I → ℕ) (A : Finset I) :
    (hist r n A).getD j 0 = (A.filter fun i => n i = j).card := by
  simp [hist, List.getD_eq_getElem?_getD, h]

private lemma hist_le (r : ℕ) (n : I → ℕ) (A : Finset I) : List.Forall₂ (· ≤ ·) (hist r n A) (hist r n univ) := by
  simp only [hist, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun j _ => card_le_card (filter_subset_filter _ (subset_univ A))

private lemma card_split [DecidableEq I] (A : Finset I) (p : I → Prop) [DecidablePred p] :
    (univ.filter p).card = (A.filter p).card + ((univ.filter fun i => i ∉ A ∧ p i)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  · rw [disjoint_left]
    intro i h1 h2
    exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).1

/-- The next state if no leader is favored. -/
private lemma hist_next_low [DecidableEq I] (r : ℕ) (n : I → ℕ) (A : Finset I) (h : ∀ i ∈ A, n i ≠ 0) :
    hist r (fun i => if i ∈ A then n i - 1 else n i) univ = nextState r (hist (r + 1) n univ) (hist (r + 1) n A) := by
  unfold nextState
  rw [hist]
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < r := List.mem_range.1 hj
  have h0 : (A.filter fun i => n i = 0).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i hi => h i hi
  rw [hist_getD (by omega), hist_getD (by omega), hist_getD (by omega), hist_getD (by omega), h0, ite_eq_left rfl,
    card_split A fun i => n i = j, card_split A fun i => (if i ∈ A then n i - 1 else n i) = j]
  have e1 : (A.filter fun i => (if i ∈ A then n i - 1 else n i) = j) = A.filter fun i => n i = j + 1 := by
    refine filter_congr fun i hi => ?_
    have := h i hi
    simp only [hi, ite_true]
    omega
  have e2 : (univ.filter fun i => i ∉ A ∧ (if i ∈ A then n i - 1 else n i) = j)
      = univ.filter fun i => i ∉ A ∧ n i = j := by
    refine filter_congr fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [e1, e2]
  omega

/-- The next state if a leader is favored. -/
private lemma hist_next_high [DecidableEq I] (r : ℕ) (n : I → ℕ) (A : Finset I) (h : ∃ i ∈ A, n i = 0) :
    hist r (fun i => if i ∈ A then n i else n i + 1) univ = nextState r (hist (r + 1) n univ) (hist (r + 1) n A) := by
  unfold nextState
  rw [hist]
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < r := List.mem_range.1 hj
  have h0 : (A.filter fun i => n i = 0).card ≠ 0 := by
    obtain ⟨i, hi, h⟩ := h
    exact (card_pos.2 ⟨i, mem_filter.2 ⟨hi, h⟩⟩).ne'
  rw [hist_getD (j := 0) (by omega), ite_eq_right h0, hist_getD (j := j) (by omega) n A,
    card_split A fun i => (if i ∈ A then n i else n i + 1) = j]
  have e1 : (A.filter fun i => (if i ∈ A then n i else n i + 1) = j) = A.filter fun i => n i = j :=
    filter_congr fun i hi => by simp [hi]
  rw [e1]
  congr 1
  split_ifs with hj0
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i - ⟨hi, h⟩
    simp [hi, hj0] at h
  · rw [hist_getD (j := j - 1) (by omega) n univ, hist_getD (j := j - 1) (by omega) n A,
      card_split A fun i => n i = j - 1, Nat.add_sub_cancel_left]
    congr 1
    refine filter_congr fun i _ => ?_
    by_cases hi : i ∈ A
    · simp [hi]
    · simp only [hi, ite_false, not_false_eq_true, true_and]
      omega

private lemma list_sum_range (r : ℕ) (f : ℕ → ℕ) : ((List.range r).map f).sum = ∑ j ∈ range r, f j := rfl

/-- The certified bound for each state in the table. -/
private lemma optValue_le_stateValue [Nonempty I] (r : ℕ) (n : I → ℕ) (h0 : ∃ i, n i = 0)
    (hr : r = 0 ∨ (dualTable.lookup (hist r n univ)).isSome) :
    optValue (fun _ => 16487213 / 10000000) r (fun i => (16487213 / 10000000 : ℝ)⁻¹ ^ n i)
      ≤ stateValue (hist r n univ) / certScale := by
  classical
  have hS : (0 : ℝ) < certScale := by unfold certScale; norm_num
  have hE : ∀ t : ℕ, (1 : ℝ) ≤ (fun _ : ℕ => (16487213 / 10000000 : ℝ)) t := fun _ => by norm_num
  induction r generalizing n with
  | zero =>
    have : stateValue (hist 0 n univ) = certScale := by simp [stateValue, hist]
    rw [this, div_self hS.ne']
    exact ciSup_le fun i => pow_le_one₀ (by norm_num) (by norm_num)
  | succ r ih =>
    set s := hist (r + 1) n univ with hs
    have hsl : s.length = r + 1 := hist_length _ _ _
    have hsome : (dualTable.lookup s).isSome := by simpa using hr
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hsome
    have hmem : (s, Y) ∈ dualTable := by
      obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 hY
      rw [h]; simp
    have hdual : dualOf s = Y := by rw [dualOf, hY]; rfl
    -- the dual vector on the secrets
    set y : I → ℝ := fun i => if n i < r + 1 then (Y.getD (n i) 0 : ℝ) / certScale else 0 with hy
    have hsum : ∀ A : Finset I, ∑ i ∈ A, y i = (∑ j ∈ range (r + 1), (hist (r + 1) n A).getD j 0 * Y.getD j 0 : ℕ) / certScale := by
      intro A
      rw [Nat.cast_sum, sum_div]
      have e1 : ∑ i ∈ A, y i = ∑ i ∈ A.filter (fun i => n i < r + 1), (Y.getD (n i) 0 : ℝ) / certScale := by
        rw [sum_filter]
      rw [e1, ← sum_fiberwise_of_maps_to (t := range (r + 1)) (g := n) (fun i hi => mem_range.2 (mem_filter.1 hi).2)]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have e2 : (A.filter (fun i => n i < r + 1)).filter (fun i => n i = j) = A.filter fun i => n i = j := by
        ext i; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
      rw [e2, sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, hist_getD hj']
      push_cast
      ring
    have hval : ∑ i, y i = stateValue s / certScale := by
      rw [hsum univ, stateValue, ite_eq_right (by intro h; rw [h] at hsl; simp at hsl), hsl, hdual, list_sum_range]
    rw [← hval, ← zero_add (∑ i, y i)]
    refine optValue_succ_le_of_dual hE r _ y le_rfl fun A => ?_
    -- the column inequality of the table
    have hcol := List.all_eq_true.1 (List.all_eq_true.1 certOK_eq _ hmem) (hist (r + 1) n A)
      (mem_countsBelow.2 (hist_le (r + 1) n A))
    simp only [columnOK, hsl, Nat.add_sub_cancel, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq,
      hdual, list_sum_range] at hcol
    obtain ⟨hc1, hc2⟩ := hcol
    have hc1' : r = 0 ∨ (dualTable.lookup (nextState r s (hist (r + 1) n A))).isSome := by
      rcases hc1 with h | h
      · left; omega
      · right; exact h
    rw [hist_getD (by omega)] at hc2
    have hc3 := (Nat.cast_le (α := ℝ)).2 hc2
    -- the right side
    have hray : ∑ i, y i * ray (16487213 / 10000000) A i = ∑ i, y i + 6487213 / 10000000 * ∑ i ∈ A, y i := by
      have : ∀ i, y i * ray (16487213 / 10000000) A i = y i + 6487213 / 10000000 * if i ∈ A then y i else 0 := by
        intro i
        by_cases hi : i ∈ A
        · rw [ray_mem hi, ite_eq_left hi]; ring
        · rw [ray_notMem hi, ite_eq_right hi]; ring
      simp only [this, sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter]
    have hR : (∑ j ∈ range (r + 1), (10000000 * s.getD j 0 + 6487213 * (hist (r + 1) n A).getD j 0) * Y.getD j 0 : ℕ)
        = 10000000 * certScale * ∑ i, y i * ray (16487213 / 10000000) A i := by
      rw [hray, hsum univ, hsum A, ← hs]
      push_cast
      field_simp
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [hR] at hc3
    rw [zero_add]
    obtain ⟨i₀, hi₀⟩ := h0
    by_cases hA : ∃ i ∈ A, n i = 0
    · -- a leader is favored
      have hcard : (A.filter fun i => n i = 0).card ≠ 0 := by
        obtain ⟨i, hi, h⟩ := hA
        exact (card_pos.2 ⟨i, mem_filter.2 ⟨hi, h⟩⟩).ne'
      rw [ite_eq_right hcard] at hc3
      have e : (fun i => (16487213 / 10000000 : ℝ)⁻¹ ^ n i * ray (16487213 / 10000000) A i)
          = fun i => (16487213 / 10000000 : ℝ) * (16487213 / 10000000 : ℝ)⁻¹ ^ (if i ∈ A then n i else n i + 1) := by
        funext i
        by_cases hi : i ∈ A
        · rw [ray_mem hi, ite_eq_left hi]; ring
        · rw [ray_notMem hi, ite_eq_right hi, pow_succ]; ring
      rw [e, optValue_smul hE r _ (by norm_num)]
      have hih := ih (fun i => if i ∈ A then n i else n i + 1)
        (by obtain ⟨i, hi, h⟩ := hA; exact ⟨i, by simp [hi, h]⟩) (by rw [hist_next_high r n A hA]; exact hc1')
      rw [hist_next_high r n A hA, ← hs] at hih
      refine (mul_le_mul_of_nonneg_left hih (by norm_num)).trans ?_
      push_cast at hc3
      rw [← mul_div_assoc, div_le_iff₀ hS]
      linarith
    · -- no leader is favored
      push Not at hA
      have hcard : (A.filter fun i => n i = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i hi => hA i hi
      rw [ite_eq_left hcard] at hc3
      have e : (fun i => (16487213 / 10000000 : ℝ)⁻¹ ^ n i * ray (16487213 / 10000000) A i)
          = fun i => (16487213 / 10000000 : ℝ)⁻¹ ^ (if i ∈ A then n i - 1 else n i) := by
        funext i
        by_cases hi : i ∈ A
        · rw [ray_mem hi, ite_eq_left hi]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hA i hi)
          rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
        · rw [ray_notMem hi, ite_eq_right hi, mul_one]
      rw [e]
      have hih := ih (fun i => if i ∈ A then n i - 1 else n i)
        (by
          refine ⟨i₀, ?_⟩
          have : i₀ ∉ A := fun h => hA i₀ h hi₀
          simp [this, hi₀]) (by rw [hist_next_low r n A hA]; exact hc1')
      rw [hist_next_low r n A hA, ← hs] at hih
      refine hih.trans ?_
      push_cast at hc3
      rw [div_le_iff₀ hS]
      linarith

/-- **The certified upper bound** for five secrets and five turns at the likelihood-ratio limit `1.6487213`. -/
theorem optValue_five_five_le :
    optValue (fun _ => 16487213 / 10000000) 5 (uniform 5) ≤ 39447848 / 100000000 := by
  have hE : ∀ t : ℕ, (1 : ℝ) ≤ (fun _ : ℕ => (16487213 / 10000000 : ℝ)) t := fun _ => by norm_num
  have hh : hist 5 (fun _ : Fin 5 => 0) univ = [5, 0, 0, 0, 0] := by decide
  have h := optValue_le_stateValue 5 (fun _ : Fin 5 => 0) ⟨0, rfl⟩ (Or.inr (by rw [hh]; decide +kernel))
  rw [hh, root_value] at h
  have e : uniform 5 = fun i : Fin 5 => 1 / 5 * (16487213 / 10000000 : ℝ)⁻¹ ^ ((fun _ : Fin 5 => 0) i) := by
    funext i; simp [uniform]
  rw [e, optValue_smul hE 5 _ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  unfold certScale
  norm_num

omit [Fintype I] in
/-- A smaller likelihood-ratio limit is a stronger condition. -/
theorem IsAdaptiveDP.mono {E E' : ℕ → ℝ} (h : ∀ t, E t ≤ E' t) {T : ℕ}
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) : IsAdaptiveDP E' T P := fun l hl =>
  ⟨(hP l hl).1, fun i j o => ((hP l hl).2 i j o).trans (mul_le_mul_of_nonneg_right (h _) (((hP l hl).1 j).1 o))⟩

private lemma exp_half_le : Real.exp (1 / 2) ≤ 16487213 / 10000000 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [h1]
  refine h2.le.trans (by norm_num)

/-- **The worked example, upper bound.** Five equally likely secrets, five adaptive turns, `ε = 1/2` in each turn: each mechanism and each
guess has a success probability of at most `0.39447848`, so less than `0.3945`. -/
theorem successProb_five_five_le {P : List O → Fin 5 → O → ℝ}
    (hP : IsAdaptiveDP (fun _ => Real.exp (1 / 2)) 5 P) {G : (Fin 5 → O) → Fin 5 → ℝ} (hG : ∀ s, IsLaw (G s)) :
    successProb 5 (uniform 5) P G ≤ 39447848 / 100000000 :=
  (successProb_le (fun _ => by norm_num) (hP.mono fun _ => exp_half_le) hG).trans optValue_five_five_le

/-! ### The lower bound for five secrets and five turns -/

/-- The value is monotone in the budgets. -/
theorem optValue_mono_budget [Nonempty I] {E E' : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (h : ∀ t, E t ≤ E' t) (T : ℕ) (π : I → ℝ) :
    optValue E T π ≤ optValue E' T π := by
  obtain ⟨O, _, P, G, hP, hG, e⟩ := (isGreatest_optValue hE T π).1
  rw [e]
  exact successProb_le (fun t => (hE t).trans (h t)) (hP.mono h) hG

/-- The value does not depend on the names of the secrets. -/
private lemma le_optValue_comp [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) (T : ℕ) (u : I → ℝ) (σ : Equiv.Perm I) :
    optValue E T (fun i => u (σ i)) ≤ optValue E T u := by
  induction T generalizing E u with
  | zero => exact ciSup_le fun i => Finite.le_ciSup u (σ i)
  | succ T ih =>
    obtain ⟨w, hw, h⟩ := exists_optValue_succ hE T fun i => u (σ i)
    have hray : ∀ (A : Finset I) (i : I), ray (E 0) A i = ray (E 0) (σ.finsetCongr A) (σ i) := fun A i => by
      by_cases hi : i ∈ A
      · rw [ray_mem hi, ray_mem (by simpa using hi)]
      · rw [ray_notMem hi, ray_notMem (by simpa using hi)]
    rw [h]
    have hw' : (fun B => w (σ.finsetCongr.symm B)) ∈ rayWeights I (E 0) := by
      refine ⟨fun B => hw.1 _, fun i => ?_⟩
      rw [← hw.2 (σ.symm i)]
      refine (Equiv.sum_comp σ.finsetCongr fun B => w (σ.finsetCongr.symm B) * ray (E 0) B i).symm.trans ?_
      refine sum_congr rfl fun A _ => ?_
      rw [Equiv.symm_apply_apply, hray A (σ.symm i), Equiv.apply_symm_apply]
    refine le_trans ?_ ((le_of_eq (Equiv.sum_comp σ.finsetCongr fun B => w (σ.finsetCongr.symm B)
      * optValue (fun t => E (t + 1)) T fun i => u i * ray (E 0) B i)).trans (le_optValue_succ hE T u hw'))
    refine sum_le_sum fun A _ => ?_
    rw [Equiv.symm_apply_apply]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 A)
    simp only [hray A]
    exact ih (fun t => hE (t + 1)) fun i => u i * ray (E 0) (σ.finsetCongr A) i

/-- The permutations that keep the classes of `n`. -/
private abbrev ClassPerm (n : I → ℕ) : Type u := {σ : Equiv.Perm I // ∀ i, n (σ i) = n i}

/-- The average of a ray over the permutations that keep the classes of `n`. -/
private lemma sum_perm_ray [DecidableEq I] (E : ℝ) (n : I → ℕ) (A : Finset I) (i : I) :
    ∑ σ : ClassPerm n, ray E A (σ.1 i)
      = Fintype.card (ClassPerm n)
        * (1 + (E - 1) * ((A.filter fun j => n j = n i).card / (univ.filter fun j => n j = n i).card)) := by
  let N : I → ℝ := fun i => ∑ σ : ClassPerm n, if σ.1 i ∈ A then 1 else 0
  have hr : ∀ i, ∑ σ : ClassPerm n, ray E A (σ.1 i) = Fintype.card (ClassPerm n) + (E - 1) * N i := fun i => by
    have : ∀ σ : ClassPerm n, ray E A (σ.1 i) = 1 + (E - 1) * if σ.1 i ∈ A then 1 else 0 := fun σ => by
      by_cases h : σ.1 i ∈ A
      · rw [ray_mem h, ite_eq_left h]; ring
      · rw [ray_notMem h, ite_eq_right h]; ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, N]
  -- the count is the same for two secrets in one class
  have hN : ∀ j, n j = n i → N j = N i := by
    intro j hj
    have hsw : ∀ k, n (Equiv.swap i j k) = n k := fun k => by
      rcases eq_or_ne k i with rfl | h1
      · rw [Equiv.swap_apply_left, hj]
      · rcases eq_or_ne k j with rfl | h2
        · rw [Equiv.swap_apply_right, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    let f : (ClassPerm n) ≃ (ClassPerm n) :=
      { toFun := fun σ => ⟨σ.1 * Equiv.swap i j, fun k => by rw [Equiv.Perm.mul_apply, σ.2, hsw]⟩
        invFun := fun σ => ⟨σ.1 * Equiv.swap i j, fun k => by rw [Equiv.Perm.mul_apply, σ.2, hsw]⟩
        left_inv := fun σ => by ext k; simp
        right_inv := fun σ => by ext k; simp }
    change ∑ σ : ClassPerm n, _ = ∑ σ : ClassPerm n, _
    rw [← f.sum_comp]
    exact sum_congr rfl fun σ _ => by simp [f]
  have hcount : ∑ j ∈ univ.filter (fun j => n j = n i), N j = Fintype.card (ClassPerm n) * (A.filter fun j => n j = n i).card := by
    simp only [N]
    rw [sum_comm]
    have : ∀ σ : ClassPerm n, ∑ j ∈ univ.filter (fun j => n j = n i), (if σ.1 j ∈ A then (1 : ℝ) else 0)
        = (A.filter fun j => n j = n i).card := fun σ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine card_bij (fun j _ => σ.1 j) (fun j hj => ?_) (fun _ _ _ _ h => σ.1.injective h) fun j hj => ?_
      · simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨hj.2, by rw [σ.2, hj.1]⟩
      · simp only [mem_filter] at hj
        refine ⟨σ.1.symm j, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
        refine ⟨?_, hj.1⟩
        rw [← σ.2, Equiv.apply_symm_apply, hj.2]
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_congr rfl fun j hj => hN j (mem_filter.1 hj).2, sum_const, nsmul_eq_mul] at hcount
  have hpos : (0 : ℝ) < (univ.filter fun j => n j = n i).card := by
    exact_mod_cast card_pos.2 ⟨i, by simp⟩
  have e : N i = Fintype.card (ClassPerm n)
      * ((A.filter fun j => n j = n i).card / (univ.filter fun j => n j = n i).card) := by
    rw [← mul_div_assoc, eq_div_iff hpos.ne']
    linarith
  rw [hr, e]
  ring

/-- The weights of a state: a secret at distance `r` or more is not active. -/
private noncomputable def lowWeight (E : ℝ) (r : ℕ) (n : I → ℕ) (i : I) : ℝ := if n i < r then E⁻¹ ^ n i else 0

/-- One turn of the attaining mechanism, for a mixture of types of sets. -/
private lemma low_step [Nonempty I] [DecidableEq I] {E : ℝ} (hE : 1 < E) (r : ℕ) (n : I → ℕ) (i₀ : I) (h0 : n i₀ = 0) {m : ℕ}
    (A : Fin m → Finset I) (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k)
    (c : Fin m → I → ℕ) (s : I → ℕ) (hc : ∀ k i, ((A k).filter fun j => n j = n i).card = c k i)
    (hs : ∀ i, (univ.filter fun j => n j = n i).card = s i)
    (hrow : ∀ i, n i < r + 1 → ∑ k, w k * (1 + (E - 1) * (c k i / s i)) = 1)
    (n' : Fin m → I → ℕ) (b : Fin m → Bool)
    (hn : ∀ k i, n' k i < r → n i < r + 1 ∧
      if b k then n' k i = (if i ∈ A k then n i else n i + 1) else n' k i + (if i ∈ A k then 1 else 0) = n i)
    (L : Fin m → ℝ) (hL : ∀ k, L k ≤ optValue (fun _ => E) r (lowWeight E r (n' k))) :
    ∑ k, w k * ((if b k then E else 1) * L k) ≤ optValue (fun _ => E) (r + 1) (lowWeight E (r + 1) n) := by
  have hE' : ∀ t : ℕ, 1 ≤ (fun _ : ℕ => E) t := fun _ => hE.le
  have hE0 : 0 < E := by linarith
  have : Nonempty (ClassPerm n) := ⟨⟨1, fun _ => rfl⟩⟩
  have hG : (0 : ℝ) < Fintype.card (ClassPerm n) := by exact_mod_cast Fintype.card_pos
  let ρ : I → I := fun i => if n i < r + 1 then i else i₀
  have hρ : ∀ i, n (ρ i) < r + 1 := fun i => by
    simp only [ρ]; split_ifs with h
    · exact h
    · omega
  have h := channel_le (O := Fin m × (ClassPerm n)) hE' r (lowWeight E (r + 1) n)
    (P := fun i o => w o.1 / Fintype.card (ClassPerm n) * ray E (A o.1) (o.2.1 (ρ i)))
    (fun i => ⟨fun o => mul_nonneg (div_nonneg (hw _) hG.le) (ray_nonneg hE.le _ _), by
      rw [Fintype.sum_prod_type, ← hrow (ρ i) (hρ i)]
      refine sum_congr rfl fun k _ => ?_
      dsimp only
      rw [← mul_sum, sum_perm_ray, hc, hs]
      field_simp⟩)
    (fun i j o => by
      have := mul_le_mul_of_nonneg_left (ray_le_mul hE.le (A o.1) (o.2.1 (ρ i)) (o.2.1 (ρ j)))
        (div_nonneg (hw o.1) hG.le)
      linarith)
  refine le_trans ?_ h
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun k _ => ?_
  -- each permutation gives the same value
  have hval : ∀ σ : ClassPerm n, w k / Fintype.card (ClassPerm n) * ((if b k then E else 1) * L k)
      ≤ optValue (fun _ => E) r (fun i => lowWeight E (r + 1) n i * (w k / Fintype.card (ClassPerm n) * ray E (A k) (σ.1 (ρ i)))) := by
    intro σ
    have e : (fun i => lowWeight E (r + 1) n i * (w k / Fintype.card (ClassPerm n) * ray E (A k) (σ.1 (ρ i))))
        = fun i => w k / Fintype.card (ClassPerm n) * (lowWeight E (r + 1) n (σ.1 i) * ray E (A k) (σ.1 i)) := by
      funext i
      simp only [lowWeight, σ.2, ρ]
      split_ifs <;> ring
    rw [e, optValue_smul hE' r _ (div_nonneg (hw k) hG.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw k) hG.le)
    have h1 := le_optValue_comp hE' r (fun i => lowWeight E (r + 1) n (σ.1 i) * ray E (A k) (σ.1 i)) σ.1.symm
    simp only [Equiv.apply_symm_apply] at h1
    refine le_trans ?_ h1
    have hb0 : (0 : ℝ) ≤ if b k then E else 1 := by split_ifs <;> linarith
    refine (mul_le_mul_of_nonneg_left (hL k) hb0).trans ?_
    rw [← optValue_smul hE' r _ hb0]
    refine optValue_mono hE' r fun i => ?_
    have hnn : 0 ≤ lowWeight E (r + 1) n i * ray E (A k) i := by
      refine mul_nonneg ?_ (ray_nonneg hE.le _ _)
      unfold lowWeight; split_ifs <;> positivity
    by_cases hi : n' k i < r
    · obtain ⟨h3, h4⟩ := hn k i hi
      rw [lowWeight, lowWeight, ite_eq_left hi, ite_eq_left h3]
      cases hbk : b k
      · simp only [hbk, Bool.false_eq_true, ite_false] at h4 ⊢
        by_cases hA : i ∈ A k
        · rw [ite_eq_left hA] at h4
          rw [ray_mem hA, ← h4, pow_succ, mul_assoc, inv_mul_cancel₀ hE0.ne', one_mul, mul_one]
        · rw [ite_eq_right hA, add_zero] at h4
          rw [ray_notMem hA, ← h4, one_mul, mul_one]
      · simp only [hbk, ite_true] at h4 ⊢
        by_cases hA : i ∈ A k
        · rw [ite_eq_left hA] at h4
          rw [ray_mem hA, h4, mul_comm]
        · rw [ite_eq_right hA] at h4
          rw [ray_notMem hA, h4, pow_succ, mul_one, mul_comm, mul_assoc, inv_mul_cancel₀ hE0.ne', mul_one]
    · have : lowWeight E r (n' k) i = 0 := by rw [lowWeight, ite_eq_right hi]
      rw [this, mul_zero]
      exact hnn
  calc _ = ∑ _σ : ClassPerm n, w k / Fintype.card (ClassPerm n) * ((if b k then E else 1) * L k) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        change _ = (Fintype.card (ClassPerm n) : ℝ) * _
        field_simp
    _ ≤ _ := sum_le_sum fun σ _ => hval σ

/-- One turn left: randomized response on the leaders. -/
private lemma low_one [Nonempty I] {E : ℝ} (hE : 1 < E) (n : I → ℕ) (h : ∃ i, n i = 0) {m : ℕ}
    (hm : (univ.filter fun i => n i = 0).card = m) :
    E * m / (E + m - 1) ≤ optValue (fun _ => E) 1 (lowWeight E 1 n) := by
  have hE0 : 0 < E := by linarith
  obtain ⟨i, hi⟩ := h
  have h1 := le_optValue_one (E := fun _ => E) (fun _ => hE.le) (u := lowWeight E 1 n)
    (fun i => by unfold lowWeight; split_ifs <;> positivity) (S := univ.filter fun i => n i = 0) ⟨i, by simp [hi]⟩
  rw [hm] at h1
  refine le_trans (le_of_eq ?_) h1
  have e : ∑ i ∈ univ.filter (fun i => n i = 0), lowWeight E 1 n i = m := by
    rw [sum_congr rfl fun i hi => show lowWeight E 1 n i = 1 by simp [lowWeight, (mem_filter.1 hi).2], sum_const, hm]
    simp
  rw [e]

/-- The lower bound at the likelihood-ratio limit `1.6487212`, from the attaining decision tree. -/
private lemma low_five : 19723921500 / 10000000000 ≤ optValue (fun _ => 16487212 / 10000000) 5 (fun _ : Fin 5 => 1) := by
  have hE : (1 : ℝ) < 16487212 / 10000000 := by norm_num
  have l1 : (1 : ℝ) ≤ optValue (fun _ => 16487212 / 10000000) 1 (lowWeight (16487212 / 10000000) 1 ![0, 1, 1, 1, 1]) :=
    le_trans (by norm_num) (low_one hE (m := 1) _ ⟨0, rfl⟩ (by decide))
  have l2 : (12449186422 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 1 (lowWeight (16487212 / 10000000) 1 ![0, 0, 1, 1, 1]) :=
    le_trans (by norm_num) (low_one hE (m := 2) _ ⟨0, rfl⟩ (by decide))
  have l3 : (13555882537 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 1 (lowWeight (16487212 / 10000000) 1 ![0, 0, 0, 1, 1]) :=
    le_trans (by norm_num) (low_one hE (m := 3) _ ⟨0, rfl⟩ (by decide))
  -- two turns left
  have a11 : (10924667504 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 2 (lowWeight (16487212 / 10000000) 2 ![0, 1, 2, 2, 2]) := by
    refine le_trans ?_ (low_step hE 1 ![0, 1, 2, 2, 2] 0 rfl ![{1}, {0}] ![10000000 / 26487212, 10000000 / 26487212]
      (by intro k; fin_cases k <;> norm_num) ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]] ![1, 1, 3, 3, 3] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 0, 1, 1, 1], ![0, 1, 1, 1, 1]] ![false, true] (by decide) ![12449186422 / 10000000000, 1]
      (by intro k; fin_cases k; exacts [l2, l1]))
    norm_num [Fin.sum_univ_two]
  have a13 : (11693965094 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 2 (lowWeight (16487212 / 10000000) 2 ![0, 1, 1, 1, 2]) := by
    refine le_trans ?_ (low_step hE 1 ![0, 1, 1, 1, 2] 0 rfl ![{1, 2}, {0}] ![15000000 / 31487212, 10000000 / 31487212]
      (by intro k; fin_cases k <;> norm_num) ![![0, 2, 2, 2, 0], ![1, 0, 0, 0, 0]] ![1, 3, 3, 3, 1] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 0, 0, 1, 1], ![0, 1, 1, 1, 1]] ![false, true] (by decide) ![13555882537 / 10000000000, 1]
      (by intro k; fin_cases k; exacts [l3, l1]))
    norm_num [Fin.sum_univ_two]
  have a14 : (11949111670 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 2 (lowWeight (16487212 / 10000000) 2 ![0, 1, 1, 1, 1]) := by
    refine le_trans ?_ (low_step hE 1 ![0, 1, 1, 1, 1] 0 rfl ![{1, 2}, {0}] ![20000000 / 36487212, 10000000 / 36487212]
      (by intro k; fin_cases k <;> norm_num) ![![0, 2, 2, 2, 2], ![1, 0, 0, 0, 0]] ![1, 4, 4, 4, 4] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 0, 0, 1, 1], ![0, 1, 1, 1, 1]] ![false, true] (by decide) ![13555882537 / 10000000000, 1]
      (by intro k; fin_cases k; exacts [l3, l1]))
    norm_num [Fin.sum_univ_two]
  -- three turns left
  have b203 : (13600322236 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 3 (lowWeight (16487212 / 10000000) 3 ![0, 0, 2, 2, 2]) := by
    refine le_trans ?_ (low_step hE 2 ![0, 0, 2, 2, 2] 0 rfl ![{0, 2}, {0, 2, 3}]
      ![10000000 / 26487212, 10000000 / 26487212]
      (by intro k; fin_cases k <;> norm_num) ![![1, 1, 1, 1, 1], ![1, 1, 2, 2, 2]] ![2, 2, 3, 3, 3] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 1, 2, 2, 2], ![0, 1, 2, 2, 2]] ![true, true] (by decide)
      ![10924667504 / 10000000000, 10924667504 / 10000000000]
      (by intro k; fin_cases k; exacts [a11, a11]))
    norm_num [Fin.sum_univ_two]
  have b410 : (16680074989 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 3 (lowWeight (16487212 / 10000000) 3 ![0, 0, 0, 0, 1]) := by
    refine le_trans ?_ (low_step hE 2 ![0, 0, 0, 0, 1] 0 rfl ![{0}, {0, 4}]
      ![30000000 / 46487212, 10000000 / 46487212]
      (by intro k; fin_cases k <;> norm_num) ![![1, 1, 1, 1, 0], ![1, 1, 1, 1, 1]] ![4, 4, 4, 4, 1] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 1, 1, 1, 2], ![0, 1, 1, 1, 1]] ![true, true] (by decide)
      ![11693965094 / 10000000000, 11949111670 / 10000000000]
      (by intro k; fin_cases k; exacts [a13, a14]))
    norm_num [Fin.sum_univ_two]
  -- four turns left
  have c23 : (15067466780 / 10000000000 : ℝ)
      ≤ optValue (fun _ => 16487212 / 10000000) 4 (lowWeight (16487212 / 10000000) 4 ![0, 0, 1, 1, 1]) := by
    refine le_trans ?_ (low_step hE 3 ![0, 0, 1, 1, 1] 0 rfl ![{2, 3}, {0, 1}]
      ![15000000 / 31487212, 10000000 / 31487212]
      (by intro k; fin_cases k <;> norm_num) ![![0, 0, 2, 2, 2], ![2, 2, 0, 0, 0]] ![2, 2, 3, 3, 3] (by decide) (by decide)
      (by intro i hi; fin_cases i <;> first | (norm_num at hi; done) | norm_num [Fin.sum_univ_two])
      ![![0, 0, 0, 0, 1], ![0, 0, 2, 2, 2]] ![false, true] (by decide)
      ![16680074989 / 10000000000, 13600322236 / 10000000000]
      (by intro k; fin_cases k; exacts [b410, b203]))
    norm_num [Fin.sum_univ_two]
  -- the root
  have h := low_step hE 4 (fun _ : Fin 5 => 0) 0 rfl ![{0, 1}] ![25000000 / 31487212]
    (by intro k; fin_cases k; norm_num) (fun _ _ => 2) (fun _ => 5) (by decide) (by decide)
    (by intro i _; norm_num) ![![0, 0, 1, 1, 1]] ![true] (by decide) ![15067466780 / 10000000000]
    (by intro k; fin_cases k; exact c23)
  have e : lowWeight (16487212 / 10000000) (4 + 1) (fun _ : Fin 5 => 0) = fun _ => 1 := by funext i; simp [lowWeight]
  rw [e] at h
  refine le_trans ?_ h
  norm_num

/-- **The worked example, lower bound.** -/
theorem le_optValue_five_five : 39447843 / 100000000 ≤ optValue (fun _ => Real.exp (1 / 2)) 5 (uniform 5) := by
  have hx : 16487212 / 10000000 ≤ Real.exp (1 / 2) := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [h1]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h1 : ∀ _t : ℕ, (1 : ℝ) ≤ 16487212 / 10000000 := fun _ => by norm_num
  refine le_trans ?_ (optValue_mono_budget (E := fun _ => 16487212 / 10000000) h1 (fun _ => hx) 5 (uniform 5))
  have e : uniform 5 = fun _ : Fin 5 => (1 / 5 : ℝ) * 1 := by funext i; simp [uniform]
  rw [e, optValue_smul h1 5 _ (by norm_num)]
  have := low_five
  linarith

/-- **The worked example.** For five equally likely secrets, five adaptive turns and `ε = 1/2` in each turn, the exact maximum `W`
over all mechanisms that satisfy the privacy condition in each turn is between `0.39447843` and `0.39447848`. The error floors of the paper
are not constraints here. -/
theorem example_value :
    ∃ W, IsGreatest (successSet (fun _ => Real.exp (1 / 2)) 5 (uniform 5)) W ∧
      39447843 / 100000000 ≤ W ∧ W ≤ 39447848 / 100000000 := by
  have h := isGreatest_optValue (E := fun _ => Real.exp (1 / 2)) (fun _ => Real.one_le_exp (by norm_num)) 5 (uniform 5)
  refine ⟨_, h, le_optValue_five_five, ?_⟩
  obtain ⟨O, _, P, G, hP, hG, e⟩ := h.1
  rw [e]
  exact successProb_five_five_le hP hG

/-! ### Conditional error floors -/

omit [Fintype I] [Fintype O] in
/-- The transcript probability: the first `T` outputs, then the last output. -/
private lemma transcriptProb_snoc (T : ℕ) (P : List O → I → O → ℝ) (i : I) (s : Fin T → O) (o : O) :
    transcriptProb (T + 1) P i (Fin.snoc s o) = transcriptProb T P i s * P (List.ofFn s) i o := by
  have e : List.ofFn (Fin.snoc s o : Fin (T + 1) → O) = List.ofFn s ++ [o] := by
    rw [List.ofFn_succ', List.concat_eq_append]; simp
  unfold transcriptProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun t _ => ?_
    rw [e, Fin.snoc_castSucc, Fin.val_castSucc, List.take_append_of_le_length (by simp)]
  · rw [e, Fin.snoc_last, Fin.val_last, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

/-- **A conditional error floor implies the unconditional one.** The history `s` has the first `k` outputs. The left side of the
hypothesis is the expected success of the best guess after the release `k + 1`, conditional on `s`. If it is at most `c` for each history
with a positive probability, then `bayesSuccess (k + 1) π P ≤ c`. -/
theorem bayesSuccess_succ_le_of_conditional {E : ℕ → ℝ} {k : ℕ} {π : I → ℝ} (hπ : IsLaw π) {P : List O → I → O → ℝ}
    (hP : IsAdaptiveDP E (k + 1) P) {c : ℝ}
    (h : ∀ s : Fin k → O, 0 < ∑ i, π i * transcriptProb k P i s →
      (∑ o, ⨆ i, π i * (transcriptProb k P i s * P (List.ofFn s) i o)) / ∑ i, π i * transcriptProb k P i s ≤ c) :
    bayesSuccess (k + 1) π P ≤ c := by
  have hP' := hP.of_le k.le_succ
  have h0 : ∀ i (s : Fin k → O), 0 ≤ π i * transcriptProb k P i s := fun i s =>
    mul_nonneg (hπ.1 i) (prod_nonneg fun t _ => ((hP' _ (by simp)).1 i).1 _)
  have key : ∀ s : Fin k → O, ∑ o, ⨆ i, π i * (transcriptProb k P i s * P (List.ofFn s) i o)
      ≤ c * ∑ i, π i * transcriptProb k P i s := fun s => by
    rcases (sum_nonneg fun i _ => h0 i s).eq_or_lt with hs | hs
    · have hz : ∀ i, π i * transcriptProb k P i s = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => h0 i s).1 hs.symm i (mem_univ i)
      simp [← mul_assoc, hz]
    · exact (div_le_iff₀ hs).1 (h s hs)
  have e : bayesSuccess (k + 1) π P = ∑ s : Fin k → O, ∑ o, ⨆ i, π i * (transcriptProb k P i s * P (List.ofFn s) i o) := by
    unfold bayesSuccess
    rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => O).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun o _ => iSup_congr fun i => ?_
    rw [← transcriptProb_snoc]; rfl
  rw [e]
  refine (sum_le_sum fun s _ => key s).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp only [← mul_sum, sum_transcriptProb hP', mul_one, hπ.2]

/-- **Theorem 1 of arXiv 2612.07555v2, with the conditional error floors of the paper.** For each number `k < T` and each history `s` of `k`
outputs with a positive probability, the expected error of the best guess after the release `k + 1`, conditional on `s`, is at least
`d (k + 1)`. The conclusion is that of `printed_theorem_one`. -/
theorem printed_theorem_one_conditional [Nonempty I] {E : ℕ → ℝ} (hE : ∀ t, 1 ≤ E t) {T : ℕ} {π : I → ℝ} (hπ : IsLaw π)
    {P : List O → I → O → ℝ} (hP : IsAdaptiveDP E T P) {d : ℕ → ℝ}
    (hd : ∀ k < T, ∀ s : Fin k → O, 0 < ∑ i, π i * transcriptProb k P i s →
      (∑ o, ⨆ i, π i * (transcriptProb k P i s * P (List.ofFn s) i o)) / ∑ i, π i * transcriptProb k P i s ≤ 1 - d (k + 1)) :
    bayesSuccess T π P ≤ amplify (∏ t ∈ range T, E t) (⨆ i, π i) ∧
      ∀ j ∈ Icc 1 T, bayesSuccess T π P ≤ amplify (∏ t ∈ Ico j T, E t) (1 - d j) := by
  refine printed_theorem_one hE hπ hP fun j hj => ?_
  obtain ⟨hj1, hjT⟩ := mem_Icc.1 hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact bayesSuccess_succ_le_of_conditional hπ (hP.of_le hjT) (hd k (by omega))

end MultiTurn

end DPLean
