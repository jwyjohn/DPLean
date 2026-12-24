import DPLean.Auditing.OneRun

/-!
# The one-run audit under a whole privacy curve

Theorem 9 of arXiv 2410.22235 (version 1) gives inequalities that the law of the number of correct guesses must satisfy when the
mechanism is `f`-DP. There is one inequality for each set `T` of counts. This file proves that these inequalities, taken for every
`T`, are also sufficient for the optimal tail if `f` is continuous and symmetric: the largest value of `P[W ≥ v]` is exactly the largest value of `a v + ... + a r`
over the vectors `a` that satisfy them.

## The setting

The model is the model of `DPLean.Auditing.OneRun`. There are `m` canaries. Each canary has a secret with `K ≥ 2` values. The secrets
are uniform and independent. Two inputs are neighbours if they differ in one secret. The auditor sees the output and guesses at most
`r ≤ m` secrets. `W` is the number of correct guesses. The privacy guarantee is not one pair `(ε, δ)`. It is a whole curve, in one of
two forms:

* `CurveDP d M`: the mechanism is `(ε, d ε)`-DP for all `ε ≥ 0` at the same time. Here `d` is any function with `d ε ≥ 0`.
* `SecretFDP f M`: the mechanism is `f`-DP, where `f` is a symmetric trade-off function (`SymTradeoff`).

The system `auditRegion m r K d` contains the vectors `a 0, ..., a r` with `a j ≥ 0`, sum `1`, and for all `ε ≥ 0`

`∑_{j < r} max 0 ((j + 1) a_{j+1} - e^ε (r - j) / (K - 1) a_j) ≤ m d(ε)`.

We call it the *finite system* because it has only `r + 1` unknowns. It has one constraint for each real `ε ≥ 0`. For a symmetric
trade-off function an equivalent system has finitely many constraints: the `2^r` subset inequalities of Theorem 9 (`theorem9Region`).

## The results

* `mem_auditRegion_iff_subsets`: the sum of positive parts is the family of the inequalities for all subsets `T`.
* `auditLaw_mem_auditRegion`, `audit_curve_upper`: necessity. For exactly `r` guesses the law of `W` satisfies the system. For at
  most `r` guesses there is a feasible vector with an expected score that is at least as large, for all nondecreasing scores.
* `exists_monotone_feasible`: for each feasible vector there is a feasible vector with a nondecreasing likelihood that is at
  least as good for all nondecreasing scores.
* `exists_mechanism_of_monotone`, `audit_curve_attained`: sufficiency. For each feasible vector there is one mechanism that satisfies
  the whole curve and is at least as good for all nondecreasing scores at the same time.
* `audit_curve_isGreatest`, `audit_curve_tail_isGreatest`: for each nondecreasing score (for each tail), the finite system and the
  audit problem have the same largest value. Both maxima are attained.
* `SymTradeoff.secretFDP_iff`, `SymTradeoff.theorem9Region_eq`: the correspondence between the trade-off function and its profile, for
  mechanisms and for the finite system. It is proved here. It is not a hypothesis.
* `audit_fdp_isGreatest`, `audit_fdp_tail_isGreatest`: the same exact values, with `f`-DP and the inequalities of Theorem 9.
* `pair_program_isGreatest`: for one pair with `ε, δ ≥ 0` and `1 ≤ v ≤ r ≤ m`, the largest tail is the closed form of
  `oneRun_audit_attained`.

## The model of the printed theorem

`theorem9Region m r K f` models the family of Theorem 9 of arXiv 2410.22235v1:
`∑_{i ∈ T} (i / m) a_i ≤ 1 - f (∑_{i ∈ T} (r - i + 1) / (m (K - 1)) a_{i-1})` for each `T ⊆ {1, ..., r}`.

| Here | In the paper |
|---|---|
| `m ≥ 1`, `K ≥ 2`, `1 ≤ r ≤ m` | the number of secrets, the size `k` of the alphabet, the cap `c'` on the number of guesses |
| uniform independent secrets | the uniform input on `[k]^m`, as in Theorem 9 |
| neighbours: replacement of one secret | the comparison of two values of one coordinate in the proof for the guessing game |
| `Option κ` | a symbol of the alphabet, or an abstention |
| at most `r` guesses almost surely, for each input | the cap holds for each output; outputs of probability zero can become abstentions |
| `a j`, `0 ≤ j ≤ r` | the probabilities `p_j` of the printed theorem, with `p_0` |
| `1 - f x` | the function `1 - f` (the bar over `f`) |
| `f` convex, nonincreasing, `0 ≤ f x ≤ 1 - x` | the conditions of Remark 4 on a trade-off function |
| `f` continuous, and `f = f⁻¹` (generalized inverse) | **additional hypotheses here**; Remark 4 does not list them |

The neighbour relation is a reading. Definition 1 of the paper uses datasets that differ in one record (symmetric difference), and
the guessing game compares two values of one coordinate. For membership canaries the change of one secret bit adds or removes one
example. For secrets with more values an application needs the guarantee for the replacement of one secret.

The printed inequalities stay valid in this model. For continuous symmetric `f` this file adds the other direction, for tails and for
nondecreasing scores.

## The proof

*Necessity.* Fill the missing guesses until there are exactly `r`. No count goes down. Then use the DP inequality for one secret with a
test function of the count, take the mean over all secrets and add over the canaries (`stein_step` of `OneRun`).

*Sufficiency.* Let `w j = C(r, j) (K - 1)^(r - j)`. We call `a j / w j` the likelihood of the count `j`. If the likelihood decreases
from `j` to `j + 1`, move mass from `j` to `j + 1` until the two likelihoods are equal. No term of the system goes up, because
`e^ε ≥ 1`, and each upper tail goes up or stays. The feasible set is compact. So there is a feasible vector above `a` with the largest
mean, and its likelihood is nondecreasing. This replaces the weighted pooling of whole blocks in the referee report. For a
nondecreasing likelihood the mechanism is direct: take a uniform set of `r` canaries. Conditional on this set, give each vector of
guesses with `j` correct guesses the probability `a j / w j`. Because the likelihood is nondecreasing, the reverse terms
`max 0 (x j - e^ε x (j + 1))`, `x j = a j / w j`, are zero.

*Duality.* A trade-off function is the envelope of its supporting lines. The slopes below `1` follow from the symmetry of `f`. Write
each subset inequality as `Y ≤ 1 - f X`. Then `X + Y ≤ 1`. So the mirror inequality of the profile follows from the forward inequality.

## Limits

* The result is for tails and for nondecreasing scores of the number of correct guesses. It says nothing about other functions of the
  output. Monotonicity is a sufficient condition for the exactness. For other scores there can be a gap. The audit report
  `reviews/codex_scan8_lean_audit_b5.md` (Section 3.6) has an example with a proof on paper: perfect privacy, `m = r = K = 2` and the
  score "exactly one correct guess". The vector `(1/3, 2/3, 0)` satisfies all subset inequalities and has the score `2/3`, but each
  auditor has at most `1/2`. Numerical linear programs (a working script, not in the repository) also found gaps in tested cases
  with `r = 2` and `r = 3`. No theorem of this file states such a gap.
* The upper bound for at most `r` guesses is for the expected scores. The statement that the law of `W` is itself in the system is
  proved here only for exactly `r` guesses.
* The threshold `v` and the numbers `m`, `r` are fixed before the audit.
* The system has one inequality for each `ε ≥ 0`. A finite grid of `ε` gives only an upper bound for the optimal tail.
* The secrets are uniform and independent. For the `f`-DP theorems `f` is symmetric and continuous.
* The research note of this project has numerical comparisons with its own implementation of Algorithm 3 of the paper. It records a
  small gain for one large audit, and larger gains for some small examples and for some thresholds below `r`. These numbers are not a
  general statement, and they are not in Lean.

## Earlier work

Verdict of the referee report: PARTLY KNOWN.

* Mahloujifar, Melis and Chaudhuri (arXiv 2410.22235v1), Theorem 9: the subset inequalities are necessary. The text around it says
  that they restrict the possible vectors. The paper continues with a numerical procedure (Algorithm 3) and a proof that the procedure
  is valid (Theorem 10).
* Steinke, Nasr and Jagielski, *Privacy Auditing with One (1) Training Run* (arXiv 2305.08846): the audit with one run.
* Dong, Roth and Su, *Gaussian Differential Privacy* (arXiv 1905.02383), Proposition 2.12: the duality between a symmetric trade-off
  function and its privacy profile.
* An earlier research note of this project has the program with the terms of both directions.

We did not find an earlier proof that, in this model and for continuous symmetric `f`, the forward subset inequalities alone determine
the optimal expected value of each nondecreasing score.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

open private rrProb_pos rrProb_lt_one binPoint_nonneg binPoint_pos binPoint_succ binPoint_sum
  correctGuesses_le exists_extension correctOthers correctOthers_update correctGuesses_eq stein_step
  rrWeight mass_correct_mem sum_rrWeight real_sum_dirac from DPLean.Auditing.OneRun

universe u₁ u₂ u₃

variable {ι : Type u₁} {κ : Type u₂} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The model -/

/-- **DP under a whole privacy curve.** The number `d ε` is the allowed `δ` at the level `ε`. The mechanism is `(ε, d ε)`-DP for the
replacement of one secret, for all `ε ≥ 0` at the same time. -/
def CurveDP {Ω : Type*} [MeasurableSpace Ω] (d : ℝ → ℝ) (M : (ι → κ) → Measure Ω) : Prop :=
  ∀ ε, 0 ≤ ε → SecretDP ε (d ε) M

/-- The probability of exactly `j` correct guesses, for uniform independent secrets. -/
noncomputable def auditLaw {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω)
    (G : Ω → ι → Option κ) (j : ℕ) : ℝ :=
  (∑ u : ι → κ, (M u).real {ω | correctGuesses u (G ω) = j}) / Fintype.card (ι → κ)

/-- The expected value of `h W`, where `W` is the number of correct guesses. Always `W ≤ m`, where `m` is the number of canaries. -/
noncomputable def auditScore {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω)
    (G : Ω → ι → Option κ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (Fintype.card ι + 1), h j * auditLaw M G j

/-- **The finite system.** The unknown `a j` is the probability of exactly `j` correct guesses (`a j = 0` for `j > r`). The last
condition is one inequality for each `ε ≥ 0`. A sum of positive parts is the largest sum over a subset, so this is the family of
the inequalities for all subsets `T` (`mem_auditRegion_iff_subsets`). -/
def auditRegion (m r K : ℕ) (d : ℝ → ℝ) : Set (ℕ → ℝ) :=
  {a | (∀ j, 0 ≤ a j) ∧ (∀ j, r < j → a j = 0) ∧ ∑ j ∈ range (r + 1), a j = 1 ∧
    ∀ ε, 0 ≤ ε → ∑ j ∈ range r,
      max 0 (((j : ℝ) + 1) * a (j + 1) - Real.exp ε * ((r - j) / (K - 1)) * a j) ≤ m * d ε}

/-! ### The finite program -/

private lemma sum_max_le_iff (s : Finset ℕ) (t : ℕ → ℝ) (D : ℝ) :
    ∑ j ∈ s, max 0 (t j) ≤ D ↔ ∀ T ⊆ s, ∑ j ∈ T, t j ≤ D := by
  constructor
  · intro h T hT
    calc ∑ j ∈ T, t j ≤ ∑ j ∈ T, max 0 (t j) := sum_le_sum fun j _ => le_max_right _ _
      _ ≤ ∑ j ∈ s, max 0 (t j) := sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => le_max_left _ _
      _ ≤ D := h
  · intro h
    refine le_trans (le_of_eq ?_) (h (s.filter fun j => 0 < t j) (filter_subset _ _))
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact max_eq_right hj.le
    · exact max_eq_left (not_lt.1 hj)

/-- The system in the form with all subsets `T` of `{0, ..., r - 1}`. -/
theorem mem_auditRegion_iff_subsets {m r K : ℕ} {d : ℝ → ℝ} {a : ℕ → ℝ} :
    a ∈ auditRegion m r K d ↔ (∀ j, 0 ≤ a j) ∧ (∀ j, r < j → a j = 0) ∧ ∑ j ∈ range (r + 1), a j = 1 ∧
      ∀ ε, 0 ≤ ε → ∀ T ⊆ range r,
        ∑ j ∈ T, (((j : ℝ) + 1) * a (j + 1) - Real.exp ε * ((r - j) / (K - 1)) * a j) ≤ m * d ε := by
  simp only [auditRegion, Set.mem_ofPred_eq, sum_max_le_iff]

private lemma region_le_one {m r K : ℕ} {d : ℝ → ℝ} {a : ℕ → ℝ} (ha : a ∈ auditRegion m r K d) (j : ℕ) :
    a j ≤ 1 := by
  obtain ⟨h0, hs, h1, -⟩ := ha
  rcases lt_or_ge r j with hj | hj
  · rw [hs j hj]; exact zero_le_one
  · rw [← h1]
    exact single_le_sum (f := a) (fun i _ => h0 i) (mem_range.2 (by omega))

/-- The set of the feasible vectors is compact. -/
theorem isCompact_auditRegion (m r K : ℕ) (d : ℝ → ℝ) : IsCompact (auditRegion m r K d) := by
  have hc : IsClosed (auditRegion m r K d) := by
    simp only [auditRegion, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    exact isClosed_iInter fun ε => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  exact (isCompact_Icc (a := (0 : ℕ → ℝ)) (b := 1)).of_isClosed_subset hc
    fun a ha => ⟨fun j => ha.1 j, fun j => region_le_one ha j⟩

private lemma prob_ratio {K : ℕ} (hK : 2 ≤ K) : guessProb 0 K / (1 - guessProb 0 K) = 1 / (K - 1) := by
  have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) ≠ 0 := by linarith
  have h2 : (K : ℝ) - 1 ≠ 0 := by linarith
  have h3 : guessProb 0 K = 1 / K := by unfold guessProb; rw [Real.exp_zero]; congr 1; ring
  rw [h3]
  have : 1 - 1 / (K : ℝ) = (K - 1) / K := by field_simp
  rw [this]; field_simp

/-- Uniform random guesses are feasible. -/
theorem auditRegion_nonempty (m r : ℕ) {K : ℕ} (hK : 2 ≤ K) {d : ℝ → ℝ} (hd : ∀ ε, 0 ≤ ε → 0 ≤ d ε) :
    (auditRegion m r K d).Nonempty := by
  have hp := rrProb_pos hK 0
  have hp1 := rrProb_lt_one hK 0
  have hK1 : (0 : ℝ) < K - 1 := by
    have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  refine ⟨binPoint r (guessProb 0 K), fun j => binPoint_nonneg hp hp1 r j, fun j hj => ?_,
    binPoint_sum r _, fun ε hε => ?_⟩
  · simp [binPoint, Nat.choose_eq_zero_of_lt hj]
  · have hm : 0 ≤ (m : ℝ) * d ε := mul_nonneg (Nat.cast_nonneg _) (hd ε hε)
    refine le_trans (le_of_eq (sum_eq_zero fun j hj => max_eq_left ?_)) hm
    have hjr : j < r := mem_range.1 hj
    have hrj : (0 : ℝ) ≤ r - j := by
      have : (j : ℝ) ≤ r := by exact_mod_cast hjr.le
      linarith
    rw [binPoint_succ hp1 hjr.le, prob_ratio hK]
    have h1 : 0 ≤ (r - j) / ((K : ℝ) - 1) * binPoint r (guessProb 0 K) j :=
      mul_nonneg (by positivity) (binPoint_nonneg hp hp1 r j)
    have h2 := Real.one_le_exp hε
    calc _ = (1 - Real.exp ε) * ((r - j) / ((K : ℝ) - 1) * binPoint r (guessProb 0 K) j) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h1

/-- The value of the finite program is attained. -/
theorem exists_isGreatest_program (m r : ℕ) {K : ℕ} (hK : 2 ≤ K) {d : ℝ → ℝ} (hd : ∀ ε, 0 ≤ ε → 0 ≤ d ε)
    (h : ℕ → ℝ) :
    ∃ x, IsGreatest {x | ∃ a ∈ auditRegion m r K d, x = ∑ j ∈ range (r + 1), h j * a j} x := by
  obtain ⟨a, ha, hmax⟩ := (isCompact_auditRegion m r K d).exists_isMaxOn (auditRegion_nonempty m r hK hd)
    (f := fun a => ∑ j ∈ range (r + 1), h j * a j) (by fun_prop)
  exact ⟨_, ⟨a, ha, rfl⟩, by rintro x ⟨b, hb, rfl⟩; exact hmax hb⟩

/-- The sum of a function after a move of the mass `t` from `j` to `j + 1`. -/
private lemma sum_move {r j : ℕ} (hj : j < r) (a h : ℕ → ℝ) (t : ℝ) :
    ∑ i ∈ range (r + 1), h i * (a i + (if i = j + 1 then t else 0) - (if i = j then t else 0)) =
      ∑ i ∈ range (r + 1), h i * a i + t * (h (j + 1) - h j) := by
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range,
    show j + 1 < r + 1 by omega, show j < r + 1 by omega, ite_true]
  ring

/-- **The pooling step.** If the likelihood decreases from `j` to `j + 1`, then some mass moves from `j` to `j + 1` and the vector
stays feasible. -/
private lemma pool_step {m r K : ℕ} (hK : 2 ≤ K) {d : ℝ → ℝ} {a : ℕ → ℝ} (ha : a ∈ auditRegion m r K d) {j : ℕ}
    (hj : j < r) (hdesc : ((j : ℝ) + 1) * a (j + 1) < (r - j) / (K - 1) * a j) :
    ∃ t > 0, (fun i => a i + (if i = j + 1 then t else 0) - (if i = j then t else 0)) ∈
      auditRegion m r K d := by
  obtain ⟨h0, hs, h1, hF⟩ := ha
  have hK1 : (0 : ℝ) < K - 1 := by
    have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hqpos : ∀ i, i < r → 0 < ((r : ℝ) - i) / (K - 1) := fun i hi => by
    have : (i : ℝ) < r := by exact_mod_cast hi
    exact div_pos (by linarith) hK1
  have hq := hqpos j hj
  set q : ℝ := ((r : ℝ) - j) / (K - 1) with hqdef
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set t : ℝ := (q * a j - (j + 1) * a (j + 1)) / (j + 1 + q) with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have hteq : ((j : ℝ) + 1) * (a (j + 1) + t) = q * (a j - t) := by
    have : t * (j + 1 + q) = q * a j - (j + 1) * a (j + 1) := div_mul_cancel₀ _ (by linarith)
    linarith
  have hajt : 0 ≤ a j - t := by
    have h2 : 0 ≤ q * (a j - t) := by
      rw [← hteq]; exact mul_nonneg hj1.le (add_nonneg (h0 _) ht0.le)
    exact nonneg_of_mul_nonneg_right h2 hq
  refine ⟨t, ht0, fun i => ?_, fun i hi => ?_, ?_, fun ε hε => ?_⟩
  · dsimp only
    by_cases h2 : i = j
    · subst h2; simpa using hajt
    · simp only [h2, ite_false, sub_zero]
      split_ifs
      · linarith [h0 i]
      · simpa using h0 i
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hs i hi]; ring
  · have := sum_move hj a (fun _ => 1) t
    simpa [h1] using this
  · refine le_trans (sum_le_sum fun i hi => ?_) (hF ε hε)
    have hir := mem_range.1 hi
    have hE := Real.one_le_exp hε
    have hqi := hqpos i hir
    have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hEq : 0 < Real.exp ε * ((r - i) / (K - 1)) := by positivity
    by_cases h2 : i = j
    · -- after the step the two likelihoods are equal
      subst h2
      refine le_trans (le_of_eq (max_eq_left ?_)) (le_max_left _ _)
      simp only [ite_true, Nat.succ_ne_self, ite_false, show i ≠ i + 1 by omega]
      rw [sub_zero, hteq, add_zero, ← hqdef]
      nlinarith [mul_nonneg hq.le hajt]
    · by_cases h3 : i = j + 1
      · subst h3
        refine max_le_max le_rfl ?_
        simp only [show j + 1 + 1 ≠ j + 1 by omega, show j + 1 + 1 ≠ j by omega, show j + 1 ≠ j by omega,
          ite_true, ite_false, add_zero, sub_zero]
        nlinarith [mul_pos hEq ht0]
      · by_cases h4 : i + 1 = j
        · refine max_le_max le_rfl ?_
          simp only [h4, h2, h3, show j ≠ j + 1 by omega, ite_true, ite_false, add_zero, sub_zero]
          nlinarith [mul_pos hi1 ht0]
        · simp only [h2, h3, h4, show ¬ i + 1 = j + 1 by omega, ite_false, add_zero, sub_zero]
          exact le_rfl

/-- **Pooling.** Each feasible vector `a` can be replaced by a feasible vector `b` with a nondecreasing likelihood
`b j / (C(r, j) (K - 1)^(r - j))`, and the expected value of each nondecreasing function does not decrease. -/
theorem exists_monotone_feasible {m r K : ℕ} (hK : 2 ≤ K) {d : ℝ → ℝ} {a : ℕ → ℝ}
    (ha : a ∈ auditRegion m r K d) :
    ∃ b ∈ auditRegion m r K d, (∀ j < r, ((r : ℝ) - j) / (K - 1) * b j ≤ (j + 1) * b (j + 1)) ∧
      ∀ h : ℕ → ℝ, Monotone h →
        ∑ j ∈ range (r + 1), h j * a j ≤ ∑ j ∈ range (r + 1), h j * b j := by
  -- take the feasible vector above `a` with the largest mean
  let S : Set (ℕ → ℝ) := auditRegion m r K d ∩
    {b | ∀ h : ℕ → ℝ, Monotone h → ∑ j ∈ range (r + 1), h j * a j ≤ ∑ j ∈ range (r + 1), h j * b j}
  have hS : IsCompact S := by
    refine (isCompact_auditRegion m r K d).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨b, ⟨hb, hab⟩, hmax⟩ := hS.exists_isMaxOn ⟨a, ha, fun _ _ => le_rfl⟩
    (f := fun b => ∑ j ∈ range (r + 1), (j : ℝ) * b j) (by fun_prop)
  refine ⟨b, hb, fun j hj => ?_, hab⟩
  by_contra hcon
  obtain ⟨t, ht, hb'⟩ := pool_step hK hb hj (not_le.1 hcon)
  have h1 := hmax (a := _) ⟨hb', fun h hh => ?_⟩
  · simp only [Set.mem_ofPred_eq] at h1
    rw [sum_move hj b (fun j => (j : ℝ)) t] at h1
    push_cast at h1
    linarith
  · rw [sum_move hj b h t]
    have := mul_nonneg ht.le (sub_nonneg.2 (hh (Nat.le_succ j)))
    linarith [hab h hh]

/-! ### Necessity -/

/-- The law of a finite postprocessing. -/
private lemma sum_law {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → α) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (e : α → β)
    (F : β → ℝ) : ∑ b, μ.real {ω | e (G ω) = b} * F b = ∑ g, μ.real (G ⁻¹' {g}) * F (e g) := by
  classical
  have h : ∀ b, μ.real {ω | e (G ω) = b} = ∑ g ∈ univ.filter (fun g => e g = b), μ.real (G ⁻¹' {g}) := by
    intro b
    rw [sum_measureReal_preimage_singleton _ fun g _ => hG g]
    congr 1; ext ω; simp
  simp only [h, sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := e) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun g hg => ?_
  rw [(mem_filter.1 hg).2]

omit [DecidableEq ι] [Fintype κ] in
private lemma correct_le_card (u : ι → κ) (g : ι → Option κ) : correctGuesses u g ≤ Fintype.card ι :=
  (card_filter_le _ _).trans_eq card_univ

/-- The expected score as a sum over the vectors of guesses. -/
private lemma score_eq {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (h : ℕ → ℝ) :
    auditScore M G h =
      (∑ u : ι → κ, ∑ g, (M u).real (G ⁻¹' {g}) * h (correctGuesses u g)) / Fintype.card (ι → κ) := by
  unfold auditScore auditLaw
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  have := sum_law (M u) G hG
    (fun g => (⟨correctGuesses u g, Nat.lt_succ_of_le (correct_le_card u g)⟩ : Fin (Fintype.card ι + 1)))
    (fun b => h b)
  rw [← this, ← Fin.sum_univ_eq_sum_range (fun j => h j * (M u).real {ω | correctGuesses u (G ω) = j})]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  congr 2
  ext ω; simp [Fin.ext_iff]

private lemma law_nonneg {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω) (G : Ω → ι → Option κ)
    (j : ℕ) : 0 ≤ auditLaw M G j :=
  div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)

/-- If there are never more than `r` guesses, the score is a sum up to `r`. -/
private lemma score_range {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω) (G : Ω → ι → Option κ)
    {r : ℕ} (hrm : r ≤ Fintype.card ι) (h0 : ∀ j, r < j → auditLaw M G j = 0) (h : ℕ → ℝ) :
    auditScore M G h = ∑ j ∈ range (r + 1), h j * auditLaw M G j := by
  unfold auditScore
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [h0 j (by simpa using hj), mul_zero]

/-- **Necessity** for an auditor with exactly `r` guesses: the law of `W` satisfies the finite system. -/
theorem auditLaw_mem_auditRegion {Ω : Type*} [MeasurableSpace Ω] {d : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : CurveDP d M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r : ℕ} (hr : ∀ ω, guessCount (G ω) = r)
    (hrm : r ≤ Fintype.card ι) :
    auditLaw M G ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have hN : (0 : ℝ) < Fintype.card (ι → κ) := by exact_mod_cast Fintype.card_pos
  have hzero : ∀ j, r < j → auditLaw M G j = 0 := by
    intro j hj
    unfold auditLaw
    rw [sum_eq_zero, zero_div]
    intro u _
    have : {ω | correctGuesses u (G ω) = j} = ∅ := by
      ext ω
      have := correctGuesses_le u (G ω)
      rw [hr ω] at this
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [this, measureReal_empty]
  have hscore := score_range M G hrm hzero
  -- the weights of the vectors of guesses
  let w : (ι → κ) → (ι → Option κ) → ℝ := fun u g => (M u).real (G ⁻¹' {g})
  have hsum : ∀ u (T : Finset (ι → Option κ)), ∑ g ∈ T, w u g = (M u).real (G ⁻¹' T) := fun u T =>
    sum_measureReal_preimage_singleton T fun g _ => hG g
  have hmeas : ∀ T : Finset (ι → Option κ), MeasurableSet (G ⁻¹' (T : Set (ι → Option κ))) := by
    intro T
    rw [← Set.biUnion_preimage_singleton]
    exact T.measurableSet_biUnion fun g _ => hG g
  have hwr : ∀ u g, w u g ≠ 0 → guessCount g = r := by
    intro u g hg
    by_contra hne
    apply hg
    have : G ⁻¹' {g} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hne (hr ω)
    simp [w, this]
  refine mem_auditRegion_iff_subsets.2 ⟨law_nonneg M G, hzero, ?_, fun ε hε T hT => ?_⟩
  · have h1 := hscore fun _ => 1
    rw [score_eq M G hG] at h1
    simp only [one_mul, mul_one] at h1
    rw [← h1, div_eq_one_iff_eq hN.ne']
    have : ∀ u, ∑ g, (M u).real (G ⁻¹' {g}) = 1 := fun u => by
      have := hsum u univ
      simpa [w] using this
    simp [this]
  · -- the test function of the set `T`
    let h : ℕ → ℝ := fun j => if j ∈ T.image Nat.succ then 1 else 0
    have hsucc : ∀ j, h (j + 1) = if j ∈ T then 1 else 0 := by
      intro j
      simp only [h, mem_image, Nat.succ_eq_add_one, Nat.add_right_cancel_iff, exists_eq_right]
    have step := stein_step (H := 1) hκ w hwr
      (fun u i a S => by rw [hsum, hsum]; exact hM ε hε u i a _ (hmeas S)) h
      (fun j => by simp only [h]; split_ifs <;> norm_num) (fun j => by simp only [h]; split_ifs <;> norm_num)
    have e1 := (score_eq M G hG fun j => j * h j).symm.trans (hscore _)
    have e2 := (score_eq M G hG fun j => (r - j) * h (j + 1)).symm.trans (hscore _)
    rw [div_eq_iff hN.ne'] at e1 e2
    rw [e1, e2] at step
    have step' : ∑ j ∈ range (r + 1), (j : ℝ) * h j * auditLaw M G j ≤
        Real.exp ε / (Fintype.card κ - 1) * (∑ j ∈ range (r + 1), (r - j) * h (j + 1) * auditLaw M G j) +
          Fintype.card ι * d ε := by
      refine le_of_mul_le_mul_right (step.trans_eq ?_) hN
      ring
    rw [sum_range_succ' _ r, sum_range_succ _ r] at step'
    simp only [hsucc, Nat.cast_zero, zero_mul, add_zero, sub_self, Nat.cast_add, Nat.cast_one] at step'
    have f1 : ∀ F : ℕ → ℝ, ∑ j ∈ T, F j = ∑ j ∈ range r, if j ∈ T then F j else 0 := fun F => by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter]
      exact ⟨fun hj => ⟨hT hj, hj⟩, fun hj => hj.2⟩
    rw [f1]
    rw [mul_sum] at step'
    rw [← sub_le_iff_le_add', ← sum_sub_distrib] at step'
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) step'
    split_ifs <;> ring

/-- **Upper bound.** For each mechanism that satisfies the curve, and each measurable auditor with at most `r` guesses, there is a
feasible vector `a` of the finite system with an expected score that is at least as large, for all nondecreasing `h` at the same
time. -/
theorem audit_curve_upper {Ω : Type*} [MeasurableSpace Ω] {d : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : CurveDP d M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι) :
    ∃ a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d, ∀ h : ℕ → ℝ, Monotone h →
      auditScore M G h ≤ ∑ j ∈ range (r + 1), h j * a j := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  -- replace each vector by a vector with exactly `r` guesses
  have hex : ∀ g : ι → Option κ, ∃ g' : ι → Option κ, guessCount g' = r ∧
      (guessCount g ≤ r → ∀ u, correctGuesses u g ≤ correctGuesses u g') := by
    intro g
    by_cases hg : guessCount g ≤ r
    · obtain ⟨g', h1, h2⟩ := exists_extension hrm g hg
      exact ⟨g', h1, fun _ => h2⟩
    · obtain ⟨g', h1, -⟩ := exists_extension (κ := κ) hrm (fun _ => none) (by simp [guessCount])
      exact ⟨g', h1, fun h => absurd h hg⟩
  choose e he using hex
  have hG' : ∀ g, MeasurableSet ((e ∘ G) ⁻¹' {g}) := by
    intro g
    have : (e ∘ G) ⁻¹' {g} = ⋃ g' ∈ univ.filter (fun g' => e g' = g), G ⁻¹' {g'} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g' _ => hG g'
  have hmem := auditLaw_mem_auditRegion hκ M hM (e ∘ G) hG' (fun ω => (he _).1) hrm
  refine ⟨_, hmem, fun h hh => ?_⟩
  rw [← score_range M (e ∘ G) hrm hmem.2.1, score_eq M G hG, score_eq M (e ∘ G) hG']
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
  have key := sum_law (M u) G hG e fun g => h (correctGuesses u g)
  refine le_trans (sum_le_sum fun g _ => ?_) key.symm.le
  by_cases hg : guessCount g ≤ r
  · exact mul_le_mul_of_nonneg_left (hh ((he g).2 hg u)) measureReal_nonneg
  · have : (M u).real (G ⁻¹' {g}) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hr u))
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simpa [hω] using hg
    simp [this]

/-! ### Sufficiency -/

/-- The weights of the mechanism of a feasible vector with a nondecreasing likelihood. -/
private lemma exists_weights {d : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ) {r : ℕ} (hrm : r ≤ Fintype.card ι)
    {a : ℕ → ℝ} (ha : a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d)
    (hmono : ∀ j < r, ((r : ℝ) - j) / (Fintype.card κ - 1) * a j ≤ (j + 1) * a (j + 1)) :
    ∃ w : (ι → κ) → (ι → Option κ) → ℝ, (∀ u g, 0 ≤ w u g) ∧
      (∀ u (h : ℕ → ℝ), ∑ g, w u g * h (correctGuesses u g) = ∑ j ∈ range (r + 1), h j * a j) ∧
      (∀ ε, 0 ≤ ε → ∀ u i b (T : Finset (ι → Option κ)),
        ∑ g ∈ T, w u g ≤ Real.exp ε * ∑ g ∈ T, w (Function.update u i b) g + d ε) ∧
      ∀ u g, guessCount g ≠ r → w u g = 0 := by
  obtain ⟨h0, hs, h1, hF⟩ := ha
  have hp := rrProb_pos hκ 0
  have hp1 := rrProb_lt_one hκ 0
  have hratio := prob_ratio hκ
  set p := guessProb 0 (Fintype.card κ) with hpdef
  have hK : (0 : ℝ) < Fintype.card κ - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  have hN : (0 : ℝ) < (Fintype.card ι).choose r := by exact_mod_cast Nat.choose_pos hrm
  set N : ℝ := (((Fintype.card ι).choose r : ℕ) : ℝ) with hNdef
  -- the probability of each vector under uniform guesses does not depend on the number of correct guesses
  let q : ℕ → ℝ := rrWeight r (Fintype.card κ) p
  have hq0 : ∀ j, 0 ≤ q j := fun j => by
    have : 0 < 1 - p := by linarith
    simp only [q, rrWeight]; positivity
  have hps : (1 - p) / (Fintype.card κ - 1) = p := by
    have h2 : 1 - p ≠ 0 := by linarith
    rw [div_eq_div_iff h2 hK.ne'] at hratio
    rw [div_eq_iff hK.ne']; linarith
  have hq : ∀ j ≤ r, q j = q 0 := by
    intro j hj
    simp only [q, rrWeight, hps]
    rw [← pow_add, pow_zero, one_mul]; congr 1; omega
  -- the likelihood
  let L : ℕ → ℝ := fun j => a j / binPoint r p j
  have hb : ∀ j ≤ r, 0 < binPoint r p j := fun j hj => binPoint_pos hp hp1 hj
  have hL0 : ∀ j, 0 ≤ L j := fun j => div_nonneg (h0 j) (binPoint_nonneg hp hp1 r j)
  have hLb : ∀ j ≤ r, binPoint r p j * L j = a j := fun j hj => mul_div_cancel₀ _ (hb j hj).ne'
  have hbs : ∀ j < r, ((j : ℝ) + 1) * binPoint r p (j + 1) = (r - j) / (Fintype.card κ - 1) * binPoint r p j := by
    intro j hj
    rw [binPoint_succ hp1 hj.le, hratio]; ring
  have hLmono : ∀ j < r, L j ≤ L (j + 1) := by
    intro j hj
    have h2 := hmono j hj
    rw [← hLb j hj.le, ← hLb (j + 1) hj] at h2
    have h3 : (((j : ℝ) + 1) * binPoint r p (j + 1)) * L j ≤ (((j : ℝ) + 1) * binPoint r p (j + 1)) * L (j + 1) := by
      calc _ = (r - j) / (Fintype.card κ - 1) * (binPoint r p j * L j) := by rw [hbs j hj]; ring
        _ ≤ _ := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (mul_pos (by positivity) (hb _ hj))
  let w : (ι → κ) → (ι → Option κ) → ℝ := fun u g =>
    N⁻¹ * if guessCount g = r then q (correctGuesses u g) * L (correctGuesses u g) else 0
  have hw0 : ∀ u g, 0 ≤ w u g := by
    intro u g
    simp only [w]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (hq0 _) (hL0 _))
    · simp
  refine ⟨w, hw0, ?_, ?_, fun u g hg => by simp [w, hg]⟩
  · intro u h
    have e : ∀ g, w u g * h (correctGuesses u g) = N⁻¹ * if guessCount g = r then
        q (correctGuesses u g) * (L (correctGuesses u g) * h (correctGuesses u g)) else 0 := by
      intro g; simp only [w]; split_ifs <;> ring
    simp only [e]
    rw [← mul_sum, sum_rrWeight hκ u p r (fun j => L j * h j), ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hLb j (by simpa [Nat.lt_succ_iff] using hj)]; ring
  · intro ε hε u i b T
    have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hE0 : 0 ≤ Real.exp ε := by linarith
    have hm0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    -- the excess when the changed canary has a correct guess
    let ex : ℕ → ℝ := fun j => max 0 (L (j + 1) - Real.exp ε * L j)
    let viol : (ι → Option κ) → ℝ := fun g => ∑ j ∈ range r,
      if guessCount g = r ∧ correctGuesses u g = j + 1 ∧ g i = some (u i) then N⁻¹ * (q (j + 1) * ex j) else 0
    have hterm : ∀ j, 0 ≤ N⁻¹ * (q (j + 1) * ex j) := fun j =>
      mul_nonneg (by positivity) (mul_nonneg (hq0 _) (le_max_left _ _))
    have hviol0 : ∀ g, 0 ≤ viol g := fun g => sum_nonneg fun j _ => by
      split_ifs
      · exact hterm j
      · exact le_rfl
    have hpt : ∀ g, w u g ≤ Real.exp ε * w (Function.update u i b) g + viol g := by
      intro g
      by_cases hg : guessCount g = r
      swap
      · simp only [w, hg, ite_false, mul_zero, zero_add]; exact hviol0 g
      have e1 := correctGuesses_eq u i g
      have e2 := correctGuesses_eq (Function.update u i b) i g
      rw [correctOthers_update, Function.update_self] at e2
      have hc := correctGuesses_le u g
      have hc' := correctGuesses_le (Function.update u i b) g
      rw [hg] at hc hc'
      simp only [w, hg, ite_true]
      set c := correctGuesses u g with hcdef
      set c' := correctGuesses (Function.update u i b) g
      rw [hq c hc, hq c' hc']
      by_cases hcc : c ≤ c'
      · have h3 : L c ≤ L c' := by
          have : c' = c ∨ c' = c + 1 := by split_ifs at e1 e2 <;> omega
          rcases this with h4 | h4
          · rw [h4]
          · rw [h4]; exact hLmono c (by omega)
        have h5 : L c ≤ Real.exp ε * L c' := h3.trans (le_mul_of_one_le_left (hL0 _) hE)
        have h6 : N⁻¹ * (q 0 * L c) ≤ N⁻¹ * (q 0 * (Real.exp ε * L c')) := by
          have := hq0 0
          gcongr
        linarith [hviol0 g]
      · have h3 : c = c' + 1 ∧ g i = some (u i) := by
          split_ifs at e1 e2 with h4 h5 h6
          · omega
          · exact ⟨by omega, h4⟩
          · omega
          · omega
        obtain ⟨h3, h4⟩ := h3
        have h5 : N⁻¹ * (q (c' + 1) * ex c') ≤ viol g := by
          have := single_le_sum (f := fun j => if guessCount g = r ∧ correctGuesses u g = j + 1 ∧ g i = some (u i)
            then N⁻¹ * (q (j + 1) * ex j) else 0) (s := range r) (fun j _ => by
              split_ifs
              · exact hterm j
              · exact le_rfl) (mem_range.2 (show c' < r by omega))
          rwa [ite_eq_left ⟨hg, by rw [← hcdef, h3], h4⟩] at this
        rw [hq _ (by omega)] at h5
        have h6 : L c ≤ Real.exp ε * L c' + ex c' := by
          rw [h3]
          have : L (c' + 1) - Real.exp ε * L c' ≤ ex c' := le_max_right _ _
          linarith
        have h7 : N⁻¹ * (q 0 * L c) ≤ N⁻¹ * (q 0 * (Real.exp ε * L c' + ex c')) := by
          have := hq0 0
          gcongr
        linarith
    have hvsum : ∑ g, viol g ≤ d ε := by
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (hF ε hε)) hm0
      simp only [viol]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjr := mem_range.1 hj
      have h2 := mass_correct_mem hκ u i p (show 1 ≤ j + 1 by omega) (show j + 1 ≤ r from hjr)
      rw [← hNdef] at h2
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h3 : ((j : ℝ) + 1) * a (j + 1) - Real.exp ε * ((r - j) / (Fintype.card κ - 1)) * a j =
          ((j : ℝ) + 1) * binPoint r p (j + 1) * (L (j + 1) - Real.exp ε * L j) := by
        rw [← hLb j hjr.le, ← hLb (j + 1) hjr]
        linear_combination (Real.exp ε * L j) * hbs j hjr
      have h4 : 0 ≤ ((j : ℝ) + 1) * binPoint r p (j + 1) := mul_nonneg (by positivity) (hb _ hjr).le
      rw [h3, ← mul_zero (((j : ℝ) + 1) * binPoint r p (j + 1)), ← mul_max_of_nonneg _ _ h4]
      push_cast at h2
      calc _ = N⁻¹ * ex j * (Fintype.card ι * ((#(univ.filter fun g : ι → Option κ =>
              guessCount g = r ∧ correctGuesses u g = j + 1 ∧ g i = some (u i)) : ℝ) * q (j + 1))) := by ring
        _ = _ := by
          simp only [q]
          rw [h2]
          simp only [ex]
          field_simp
    calc ∑ g ∈ T, w u g ≤ ∑ g ∈ T, (Real.exp ε * w (Function.update u i b) g + viol g) :=
          sum_le_sum fun g _ => hpt g
      _ = Real.exp ε * ∑ g ∈ T, w (Function.update u i b) g + ∑ g ∈ T, viol g := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
          have := sum_le_univ_sum_of_nonneg hviol0 (s := T)
          linarith

/-- **Each feasible vector with a nondecreasing likelihood is the law of an audit.** The output of the mechanism is the vector of
guesses. The mechanism takes a uniform set of `r` canaries. Conditional on this set, it gives each vector of guesses on the set with
`j` correct guesses the probability `a j / (C(r, j) (K - 1)^(r - j))`. It satisfies the whole curve. -/
theorem exists_mechanism_of_monotone {d : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (hrm : r ≤ Fintype.card ι) {a : ℕ → ℝ} (ha : a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d)
    (hmono : ∀ j < r, ((r : ℝ) - j) / (Fintype.card κ - 1) * a j ≤ (j + 1) * a (j + 1)) :
    letI : MeasurableSpace (ι → Option κ) := ⊤
    ∃ M : (ι → κ) → Measure (ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ CurveDP d M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g ≤ r) ∧ ∀ j, auditLaw M id j = a j := by
  classical
  let _ : MeasurableSpace (ι → Option κ) := ⊤
  have : DiscreteMeasurableSpace (ι → Option κ) := ⟨fun _ => trivial⟩
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, h0, hlaw, hdp, hr⟩ := exists_weights (ι := ι) hκ hrm ha hmono
  let M : (ι → κ) → Measure (ι → Option κ) := fun u =>
    ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g
  have hM : ∀ u S, (M u).real S = ∑ g, if g ∈ S then w u g else 0 := fun u S =>
    real_sum_dirac (h0 u) S
  have h1 : ∀ u, ∑ g, w u g = 1 := fun u => by
    have := hlaw u fun _ => 1
    simpa [ha.2.2.1] using this
  have hprob : ∀ u, IsProbabilityMeasure (M u) := by
    intro u
    constructor
    simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 u g, h1, ENNReal.ofReal_one]
  refine ⟨M, hprob, ?_, ?_, ?_⟩
  · intro ε hε u i b S _
    rw [hM, hM]
    simpa only [sum_filter] using hdp ε hε u i b (univ.filter (· ∈ S))
  · intro u
    have := hprob u
    rw [ae_iff, ← measureReal_eq_zero_iff, hM]
    refine sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · refine hr u g fun h => ?_
      simp only [Set.mem_ofPred_eq] at hg
      exact hg h.le
    · rfl
  · intro j
    have hN : (Fintype.card (ι → κ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have : ∀ u, (M u).real {ω | correctGuesses u (id ω) = j} = a j := by
      intro u
      rw [hM]
      have h2 := hlaw u fun i => if i = j then 1 else 0
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range] at h2
      simp only [Set.mem_ofPred_eq, id]
      refine Eq.trans (sum_congr rfl fun _ _ => by congr) (h2.trans ?_)
      split_ifs with hj
      · rfl
      · exact (ha.2.1 j (by omega)).symm
    unfold auditLaw
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **Sufficiency.** For each vector `a` that satisfies all the inequalities there is one mechanism that satisfies the whole curve,
with an auditor that makes at most `r` guesses, and the expected score is at least the value of `a` for all nondecreasing `h` at the
same time. -/
theorem audit_curve_attained {d : ℝ → ℝ} (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (hrm : r ≤ Fintype.card ι) {a : ℕ → ℝ} (ha : a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d) :
    letI : MeasurableSpace (ι → Option κ) := ⊤
    ∃ M : (ι → κ) → Measure (ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ CurveDP d M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g ≤ r) ∧
      ∀ h : ℕ → ℝ, Monotone h → ∑ j ∈ range (r + 1), h j * a j ≤ auditScore M id h := by
  let _ : MeasurableSpace (ι → Option κ) := ⊤
  obtain ⟨b, hb, hmono, hab⟩ := exists_monotone_feasible hκ ha
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_mechanism_of_monotone hκ hrm hb hmono
  refine ⟨M, h1, h2, h3, fun h hh => (hab h hh).trans (le_of_eq ?_)⟩
  rw [score_range M id hrm fun j hj => (h4 j).trans (hb.2.1 j hj)]
  simp only [h4]

/-! ### The exact value -/

/-- The probability of at least `v` correct guesses is the score of the indicator function. -/
private lemma auditPower_eq_score {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (v : ℕ) :
    auditPower M G v = auditScore M G fun j => if v ≤ j then 1 else 0 := by
  rw [score_eq M G hG]
  unfold auditPower
  congr 1
  refine sum_congr rfl fun u _ => ?_
  have := sum_law (M u) G hG (fun g => decide (v ≤ correctGuesses u g)) fun b => if b then 1 else 0
  simpa using this

private lemma tail_monotone (v : ℕ) : Monotone fun j : ℕ => if v ≤ j then (1 : ℝ) else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> first | omega | norm_num

private lemma tail_sum (r v : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ range (r + 1), (if v ≤ j then (1 : ℝ) else 0) * a j = ∑ j ∈ Icc v r, a j := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext j; simp only [mem_filter, mem_range, mem_Icc]; omega

/-- **The exact audit under a whole privacy curve.** The largest expected score, over all output spaces, all mechanisms that satisfy
the curve `d` and all measurable auditors with at most `r` guesses, is the value of the finite program. Both maxima are attained.
The function `h` is any nondecreasing function. -/
theorem audit_curve_isGreatest {d : ℝ → ℝ} (hd : ∀ ε, 0 ≤ ε → 0 ≤ d ε) (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (hrm : r ≤ Fintype.card ι) {h : ℕ → ℝ} (hh : Monotone h) :
    ∃ x : ℝ,
      IsGreatest {x | ∃ a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d,
        x = ∑ j ∈ range (r + 1), h j * a j} x ∧
      IsGreatest {x | ∃ (Ω : Type (max u₁ u₂)) (_ : MeasurableSpace Ω) (M : (ι → κ) → Measure Ω)
        (G : Ω → ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ CurveDP d M ∧
          (∀ g, MeasurableSet (G ⁻¹' {g})) ∧ (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) ∧
          x = auditScore M G h} x := by
  obtain ⟨x, ⟨a, ha, rfl⟩, hmax⟩ := exists_isGreatest_program (Fintype.card ι) r hκ hd h
  have up : ∀ (Ω : Type (max u₁ u₂)) (_ : MeasurableSpace Ω) (M : (ι → κ) → Measure Ω)
      (G : Ω → ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) → CurveDP d M →
      (∀ g, MeasurableSet (G ⁻¹' {g})) → (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) →
      auditScore M G h ≤ ∑ j ∈ range (r + 1), h j * a j := by
    intro Ω _ M G hp hM hG hr
    obtain ⟨b, hb, hle⟩ := audit_curve_upper hκ M hM G hG hr hrm
    exact (hle h hh).trans (hmax ⟨b, hb, rfl⟩)
  refine ⟨_, ⟨⟨a, ha, rfl⟩, hmax⟩, ?_, ?_⟩
  · let i : MeasurableSpace (ι → Option κ) := ⊤
    obtain ⟨M, h1, h2, h3, h4⟩ := audit_curve_attained hκ hrm ha
    exact ⟨ι → Option κ, i, M, id, h1, h2, fun g => trivial, h3,
      le_antisymm (h4 h hh) (up _ i M id h1 h2 (fun g => trivial) h3)⟩
  · rintro x ⟨Ω, i, M, G, h1, h2, h3, h4, rfl⟩
    exact up Ω i M G h1 h2 h3 h4

/-- **The optimal tail.** The largest probability of at least `v` correct guesses is the largest value of `a v + ... + a r` over the
finite system. -/
theorem audit_curve_tail_isGreatest {d : ℝ → ℝ} (hd : ∀ ε, 0 ≤ ε → 0 ≤ d ε) (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (hrm : r ≤ Fintype.card ι) (v : ℕ) :
    ∃ x : ℝ,
      IsGreatest {x | ∃ a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) d, x = ∑ j ∈ Icc v r, a j} x ∧
      IsGreatest {x | ∃ (Ω : Type (max u₁ u₂)) (_ : MeasurableSpace Ω) (M : (ι → κ) → Measure Ω)
        (G : Ω → ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ CurveDP d M ∧
          (∀ g, MeasurableSet (G ⁻¹' {g})) ∧ (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) ∧
          x = auditPower M G v} x := by
  obtain ⟨x, h1, h2⟩ := audit_curve_isGreatest (ι := ι) hd hκ hrm (tail_monotone v)
  simp only [tail_sum] at h1
  refine ⟨x, h1, ?_, ?_⟩
  · obtain ⟨Ω, i, M, G, hp, hM, hG, hr, hx⟩ := h2.1
    exact ⟨Ω, i, M, G, hp, hM, hG, hr, hx.trans (auditPower_eq_score M G hG v).symm⟩
  · rintro x ⟨Ω, i, M, G, hp, hM, hG, hr, rfl⟩
    exact h2.2 ⟨Ω, i, M, G, hp, hM, hG, hr, auditPower_eq_score M G hG v⟩

/-! ### One pair `(ε, δ)` -/

/-- The curve of one pair `(ε, δ)`. The value `1` at the other levels is no condition. -/
noncomputable def pairCurve (ε δ : ℝ) : ℝ → ℝ := fun ε' => if ε' = ε then δ else 1

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private lemma curveDP_pair {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε) (M : (ι → κ) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] : CurveDP (pairCurve ε δ) M ↔ SecretDP ε δ M := by
  constructor
  · intro h
    simpa [pairCurve] using h ε hε
  · intro h ε' _
    by_cases he : ε' = ε
    · subst he; simpa [pairCurve] using h
    · intro u i a S _
      simp only [pairCurve, he, ite_false]
      have h1 : (M u).real S ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ Real.exp ε' * (M (Function.update u i a)).real S :=
        mul_nonneg (Real.exp_pos _).le measureReal_nonneg
      linarith

/-- **Check with the known formula.** For the curve of one pair `(ε, δ)` the finite program has the closed form of
`oneRun_audit_upper` and `oneRun_audit_attained`. -/
theorem pair_program_isGreatest {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hκ : 2 ≤ Fintype.card κ) {r v : ℕ}
    (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    IsGreatest {x | ∃ a ∈ auditRegion (Fintype.card ι) r (Fintype.card κ) (pairCurve ε δ),
      x = ∑ j ∈ Icc v r, a j} (min 1 (auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ)) := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x, h1, h2⟩ := audit_curve_tail_isGreatest (ι := ι) (κ := κ) (d := pairCurve ε δ)
    (fun ε' _ => by unfold pairCurve; split_ifs <;> [exact hδ; exact zero_le_one]) hκ hrm v
  suffices hx : x = min 1 (auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ) by rwa [← hx]
  apply le_antisymm
  · obtain ⟨Ω, _, M, G, hp, hM, hG, hr, rfl⟩ := h2.1
    refine le_min ?_ (oneRun_audit_upper hκ M ((curveDP_pair hε M).1 hM) G hG hr hrm hv hvr)
    have hN : (0 : ℝ) < Fintype.card (ι → κ) := by exact_mod_cast Fintype.card_pos
    unfold auditPower
    rw [div_le_one hN]
    calc _ ≤ ∑ _u : ι → κ, (1 : ℝ) := sum_le_sum fun u _ => measureReal_le_one
      _ = _ := by simp
  · let i : MeasurableSpace (ι → Option κ) := ⊤
    obtain ⟨M, hp, hM, hr, hx⟩ := oneRun_audit_attained (ι := ι) hε hδ hκ hrm hv hvr
    exact h2.2 ⟨ι → Option κ, i, M, id, hp, (curveDP_pair hε M).2 hM, fun g => trivial, hr, hx.symm⟩

/-! ### Trade-off functions: the inequalities as in Theorem 9 -/

/-- The inverse of a trade-off function: `f⁻¹ α = inf {t ∈ [0, 1] : f t ≤ α}`. -/
noncomputable def tradeoffInv (f : ℝ → ℝ) (α : ℝ) : ℝ := sInf {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ α}

/-- **A symmetric trade-off function** on `[0, 1]`: convex, continuous, nonincreasing, `0 ≤ f x ≤ 1 - x`, and equal to its
generalized inverse. Continuity and the last condition are hypotheses of this file. Remark 4 of arXiv 2410.22235v1 does not list
them. -/
structure SymTradeoff (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Icc 0 1) f
  cont : ContinuousOn f (Set.Icc 0 1)
  anti : AntitoneOn f (Set.Icc 0 1)
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x
  le_one_sub : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1 - x
  symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, tradeoffInv f x = f x

/-- `f`-DP for the replacement of one secret. If an event has probability `x` under one input, it has probability at most `1 - f x`
under a neighbour input. -/
def SecretFDP {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (M : (ι → κ) → Measure Ω) : Prop :=
  ∀ u i a S, MeasurableSet S → (M u).real S ≤ 1 - f ((M (Function.update u i a)).real S)

/-- The privacy profile of a trade-off function: `d ε = sup {1 - f x - e^ε x : x ∈ [0, 1]}`. -/
noncomputable def tradeoffProfile (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun x => 1 - f x - Real.exp ε * x) '' Set.Icc 0 1)

/-- **The inequalities of Theorem 9 of arXiv 2410.22235, for all subsets `T` of `{1, ..., r}`.** There are `m` secrets with `K`
values, and `a j` is the probability of exactly `j` correct guesses. -/
def theorem9Region (m r K : ℕ) (f : ℝ → ℝ) : Set (ℕ → ℝ) :=
  {a | (∀ j, 0 ≤ a j) ∧ (∀ j, r < j → a j = 0) ∧ ∑ j ∈ range (r + 1), a j = 1 ∧
    ∀ T ⊆ Icc 1 r, ∑ i ∈ T, (i : ℝ) / m * a i ≤
      1 - f (∑ i ∈ T, ((r : ℝ) - i + 1) / (m * (K - 1)) * a (i - 1))}

/-- The class is not empty: `f x = 1 - x` (perfect privacy) is a symmetric trade-off function. -/
theorem symTradeoff_one_sub : SymTradeoff fun x => 1 - x where
  convex := (convexOn_const 1 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1))
  cont := by fun_prop
  anti := fun a _ b _ h => by dsimp only; linarith
  nonneg := fun x hx => by linarith [hx.2]
  le_one_sub := fun _ _ => le_rfl
  symm := fun x hx => by
    have h : IsLeast {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 - t ≤ x} (1 - x) :=
      ⟨⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith⟩, fun t ht => by linarith [ht.2]⟩
    exact h.csInf_eq

namespace SymTradeoff

variable {f : ℝ → ℝ}

private lemma mem_unit (hf : SymTradeoff f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hf.nonneg x hx, by linarith [hf.le_one_sub x hx, hx.1]⟩

private lemma comp_le (hf : SymTradeoff f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f (f x) ≤ x := by
  rw [← hf.symm _ (hf.mem_unit hx)]
  exact csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨hx, le_rfl⟩

private lemma at_one (hf : SymTradeoff f) : f 1 = 0 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  exact le_antisymm (by simpa using hf.le_one_sub 1 h1) (hf.nonneg 1 h1)

/-- The defining inequality of the profile. -/
theorem le_profile (hf : SymTradeoff f) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) :
    1 - f x ≤ Real.exp ε * x + tradeoffProfile f ε := by
  have : 1 - f x - Real.exp ε * x ≤ tradeoffProfile f ε := by
    refine le_csSup ⟨1, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    have := hf.nonneg t ht
    have := mul_nonneg (Real.exp_pos ε).le ht.1
    dsimp only
    linarith
  linarith

private lemma profile_le {ε D : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - f t - Real.exp ε * t ≤ D) :
    tradeoffProfile f ε ≤ D := by
  refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- The profile is nonnegative. -/
theorem profile_nonneg (hf : SymTradeoff f) (ε : ℝ) : 0 ≤ tradeoffProfile f ε := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1 := hf.le_profile h0 ε
  have h2 := hf.le_one_sub 0 h0
  linarith

/-- A supporting line at an interior point. -/
private lemma exists_support (hf : SymTradeoff f) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E, 0 ≤ E ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - f t ≤ 1 - f z + E * (t - z) := by
  have hzi : z ∈ interior (Set.Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  have hzI : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, f z + derivWithin f (Set.Ioi z) z * (t - z) ≤ f t := by
    intro t ht
    rcases lt_trichotomy t z with h | h | h
    · have h1 := hf.convex.slope_le_leftDeriv_of_mem_interior ht hzi h
      have h2 := h1.trans (hf.convex.leftDeriv_le_rightDeriv_of_mem_interior hzi)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at h2
      linarith
    · subst h; simp
    · have h1 := hf.convex.rightDeriv_le_slope_of_mem_interior hzi ht h
      rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
      linarith
  refine ⟨-derivWithin f (Set.Ioi z) z, ?_, fun t ht => by linarith [key t ht]⟩
  have h1 := key 1 (by simp)
  have h2 := hf.nonneg z hzI
  rw [hf.at_one] at h1
  have h3 : 0 < 1 - z := by linarith [hz.2]
  by_contra hcon
  have := mul_pos (by linarith : 0 < derivWithin f (Set.Ioi z) z) h3
  linarith

/-- **Duality.** The inequalities of the profile for `ε ≥ 0`, for the point `(x, y)` and for the mirror point `(1 - y, 1 - x)`, give
the inequality of the trade-off function. -/
theorem le_of_profile (hf : SymTradeoff f) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ≤ 1)
    (h1 : ∀ ε, 0 ≤ ε → y ≤ Real.exp ε * x + tradeoffProfile f ε)
    (h2 : ∀ ε, 0 ≤ ε → 1 - x ≤ Real.exp ε * (1 - y) + tradeoffProfile f ε) : y ≤ 1 - f x := by
  -- interior points `z ≥ x`
  have key : ∀ z ∈ Set.Ioo (0 : ℝ) 1, x ≤ z → y ≤ 1 - f z := by
    intro z hz hxz
    obtain ⟨E, hE0, hE⟩ := hf.exists_support hz
    rcases hE0.eq_or_lt with h0 | hpos
    · have := hE 1 (by simp)
      rw [hf.at_one, ← h0] at this
      linarith
    have hExz : E * x ≤ E * z := mul_le_mul_of_nonneg_left hxz hE0
    rcases le_or_gt 1 E with h3 | h3
    · have h4 := h1 (Real.log E) (Real.log_nonneg h3)
      have h5 : tradeoffProfile f (Real.log E) ≤ 1 - f z - E * z := by
        refine profile_le fun t ht => ?_
        rw [Real.exp_log hpos]
        linarith [hE t ht]
      rw [Real.exp_log hpos] at h4
      linarith
    · -- a slope below `1`: use the symmetry
      have hinv : 0 < E⁻¹ := inv_pos.2 hpos
      have h4 := h2 (Real.log E⁻¹) (Real.log_nonneg ((one_le_inv₀ hpos).2 h3.le))
      have h5 : tradeoffProfile f (Real.log E⁻¹) ≤ E⁻¹ * (1 - f z - E * z - 1 + E) := by
        refine profile_le fun t ht => ?_
        rw [Real.exp_log hinv]
        have h6 := hE (f t) (hf.mem_unit ht)
        have h7 := hf.comp_le ht
        have h8 : E⁻¹ * (E - E * f t - t) ≤ E⁻¹ * (1 - f z - E * z - 1 + E) :=
          mul_le_mul_of_nonneg_left (by linarith) hinv.le
        calc _ = E⁻¹ * (E - E * f t - t) := by field_simp
          _ ≤ _ := h8
      rw [Real.exp_log hinv] at h4
      have h6 : E * (1 - x) ≤ E * (E⁻¹ * (1 - y) + E⁻¹ * (1 - f z - E * z - 1 + E)) :=
        mul_le_mul_of_nonneg_left (by linarith) hE0
      rw [← mul_add, mul_inv_cancel_left₀ hpos.ne'] at h6
      linarith
  rcases hx.2.eq_or_lt with h3 | h3
  · rw [h3, hf.at_one]; linarith
  · -- let `z` go to `x` from the right
    have hc : Filter.Tendsto (fun z => 1 - f z) (nhdsWithin x (Set.Ioo x 1)) (nhds (1 - f x)) :=
      ((hf.cont x hx).mono fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le⟩).const_sub 1
    have : (nhdsWithin x (Set.Ioo x 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT h3]; infer_instance
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact key z ⟨hx.1.trans_lt hz.1, hz.2⟩ hz.1.le

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- `f`-DP is DP under the profile of `f`, for all `ε ≥ 0`. -/
theorem secretFDP_iff (hf : SymTradeoff f) {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] : SecretFDP f M ↔ CurveDP (tradeoffProfile f) M := by
  constructor
  · intro h ε _ u i a S hS
    exact (h u i a S hS).trans (hf.le_profile ⟨measureReal_nonneg, measureReal_le_one⟩ ε)
  · intro h u i a S hS
    refine hf.le_of_profile ⟨measureReal_nonneg, measureReal_le_one⟩ measureReal_le_one
      (fun ε hε => h ε hε u i a S hS) fun ε hε => ?_
    have := h ε hε (Function.update u i a) i (u i) Sᶜ hS.compl
    rwa [Function.update_idem, Function.update_eq_self, probReal_compl_eq_one_sub hS,
      probReal_compl_eq_one_sub hS] at this

private lemma forall_subset_Icc (r : ℕ) (P : Finset ℕ → Prop) :
    (∀ T ⊆ Icc 1 r, P T) ↔ ∀ T ⊆ range r, P (T.image Nat.succ) := by
  constructor
  · intro h T hT
    refine h _ fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    have := mem_range.1 (hT hj)
    rw [mem_Icc]; omega
  · intro h T hT
    have h1 := h (T.image Nat.pred) fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      have := mem_Icc.1 (hT hj)
      rw [mem_range, Nat.pred_eq_sub_one]; omega
    rwa [image_image, image_congr (g := id), image_id] at h1
    intro j hj
    have := mem_Icc.1 (hT hj)
    exact Nat.succ_pred_eq_of_pos (by omega)

/-- **The inequalities of Theorem 9 for all subsets are the finite system of the profile of `f`.** -/
theorem theorem9Region_eq (hf : SymTradeoff f) {m r K : ℕ} (hK : 2 ≤ K) (hr : 1 ≤ r) (hrm : r ≤ m) :
    theorem9Region m r K f = auditRegion m r K (tradeoffProfile f) := by
  ext a
  rw [mem_auditRegion_iff_subsets]
  simp only [theorem9Region, Set.mem_ofPred_eq, forall_subset_Icc]
  refine and_congr_right fun h0 => and_congr_right fun _ => and_congr_right fun hsum => ?_
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  -- the inequality of the set `T` is `Y T ≤ 1 - f (X T)`
  let Y : Finset ℕ → ℝ := fun T => ∑ j ∈ T, ((j : ℝ) + 1) / m * a (j + 1)
  let X : Finset ℕ → ℝ := fun T => ∑ j ∈ T, ((r : ℝ) - j) / (m * (K - 1)) * a j
  have eY : ∀ T : Finset ℕ, ∑ i ∈ T.image Nat.succ, (i : ℝ) / m * a i = Y T := fun T => by
    rw [sum_image fun _ _ _ _ h => Nat.succ_injective h]
    simp [Y]
  have eX : ∀ T : Finset ℕ,
      ∑ i ∈ T.image Nat.succ, ((r : ℝ) - i + 1) / (m * (K - 1)) * a (i - 1) = X T := fun T => by
    rw [sum_image fun _ _ _ _ h => Nat.succ_injective h]
    refine sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 2; ring
  simp only [eY, eX]
  have hdiff : ∀ (T : Finset ℕ) (E : ℝ), ∑ j ∈ T, (((j : ℝ) + 1) * a (j + 1) - E * ((r - j) / (K - 1)) * a j) =
      m * (Y T - E * X T) := by
    intro T E
    simp only [Y, X]
    rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have : (K : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hY0 : ∀ T, 0 ≤ Y T := fun T => sum_nonneg fun j _ => mul_nonneg (by positivity) (h0 _)
  have hrj : ∀ j ∈ range r, (0 : ℝ) ≤ r - j := fun j hj => by
    have : (j : ℝ) ≤ r := by exact_mod_cast (mem_range.1 hj).le
    linarith
  have hX0 : ∀ T ⊆ range r, 0 ≤ X T := fun T hT => sum_nonneg fun j hj =>
    mul_nonneg (div_nonneg (hrj j (hT hj)) (by positivity)) (h0 _)
  -- the sum of the two arguments is at most one
  have hXY : ∀ T ⊆ range r, X T + Y T ≤ 1 := by
    intro T hT
    have h1 : m * (X T + Y T) ≤ r := by
      calc m * (X T + Y T) = ∑ j ∈ T, (((j : ℝ) + 1) * a (j + 1) + (r - j) / (K - 1) * a j) := by
            simp only [Y, X]
            rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            have : (K : ℝ) - 1 ≠ 0 := by linarith
            field_simp
            ring
        _ ≤ ∑ j ∈ T, (((j : ℝ) + 1) * a (j + 1) + (r - j) * a j) := by
            refine sum_le_sum fun j hj => ?_
            have := mul_le_mul_of_nonneg_right (div_le_self (hrj j (hT hj)) hK1) (h0 j)
            linarith
        _ ≤ ∑ j ∈ range r, (((j : ℝ) + 1) * a (j + 1) + (r - j) * a j) :=
            sum_le_sum_of_subset_of_nonneg hT fun j hj _ =>
              add_nonneg (mul_nonneg (by positivity) (h0 _)) (mul_nonneg (hrj j hj) (h0 _))
        _ = ∑ j ∈ range (r + 1), (j : ℝ) * a j + ∑ j ∈ range (r + 1), ((r : ℝ) - j) * a j := by
            rw [sum_add_distrib, sum_range_succ' _ r, sum_range_succ (fun j => ((r : ℝ) - j) * a j) r]
            simp
        _ = r * ∑ j ∈ range (r + 1), a j := by
            rw [← sum_add_distrib, mul_sum]
            exact sum_congr rfl fun j _ => by ring
        _ = r := by rw [hsum, mul_one]
    have h2 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    refine le_of_mul_le_mul_left ?_ hm
    linarith
  have hXI : ∀ T ⊆ range r, X T ∈ Set.Icc (0 : ℝ) 1 := fun T hT =>
    ⟨hX0 T hT, by linarith [hXY T hT, hY0 T]⟩
  constructor
  · intro h ε _ T hT
    rw [hdiff]
    refine mul_le_mul_of_nonneg_left ?_ hm.le
    linarith [h T hT, hf.le_profile (hXI T hT) ε]
  · intro h T hT
    have h1 : ∀ ε, 0 ≤ ε → Y T - Real.exp ε * X T ≤ tradeoffProfile f ε := fun ε hε => by
      have := h ε hε T hT
      rw [hdiff] at this
      exact le_of_mul_le_mul_left this hm
    refine hf.le_of_profile (hXI T hT) (by linarith [hXY T hT, hX0 T hT])
      (fun ε hε => by linarith [h1 ε hε]) fun ε hε => ?_
    -- the mirror inequality follows from the forward inequality, because `X T + Y T ≤ 1`
    have h2 := mul_nonneg (sub_nonneg.2 (Real.one_le_exp hε)) (sub_nonneg.2 (hXY T hT))
    linarith [h1 ε hε]

end SymTradeoff

/-- **The inequalities of Theorem 9, for all subsets `T`, are necessary and sufficient for the optimal expected score.** For a
symmetric trade-off function `f` and a nondecreasing `h`, the largest expected score over all `f`-DP mechanisms and all measurable
auditors with at most `r` guesses is the largest value over the vectors that satisfy these inequalities. Both maxima are attained. -/
theorem audit_fdp_isGreatest {f : ℝ → ℝ} (hf : SymTradeoff f) (hκ : 2 ≤ Fintype.card κ) {r : ℕ} (hr : 1 ≤ r)
    (hrm : r ≤ Fintype.card ι) {h : ℕ → ℝ} (hh : Monotone h) :
    ∃ x : ℝ,
      IsGreatest {x | ∃ a ∈ theorem9Region (Fintype.card ι) r (Fintype.card κ) f,
        x = ∑ j ∈ range (r + 1), h j * a j} x ∧
      IsGreatest {x | ∃ (Ω : Type (max u₁ u₂)) (_ : MeasurableSpace Ω) (M : (ι → κ) → Measure Ω)
        (G : Ω → ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ SecretFDP f M ∧
          (∀ g, MeasurableSet (G ⁻¹' {g})) ∧ (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) ∧
          x = auditScore M G h} x := by
  obtain ⟨x, h1, h2⟩ := audit_curve_isGreatest (ι := ι) (fun ε _ => hf.profile_nonneg ε) hκ hrm hh
  rw [hf.theorem9Region_eq hκ hr hrm]
  refine ⟨x, h1, ?_, ?_⟩
  · obtain ⟨Ω, i, M, G, hp, hM, hrest⟩ := h2.1
    exact ⟨Ω, i, M, G, hp, (hf.secretFDP_iff M).2 hM, hrest⟩
  · rintro x ⟨Ω, i, M, G, hp, hM, hrest⟩
    exact h2.2 ⟨Ω, i, M, G, hp, (hf.secretFDP_iff M).1 hM, hrest⟩

/-- **The optimal tail under `f`-DP.** The largest probability of at least `v` correct guesses is the largest value of
`a v + ... + a r` over the vectors that satisfy the inequalities of Theorem 9 for all subsets `T`. -/
theorem audit_fdp_tail_isGreatest {f : ℝ → ℝ} (hf : SymTradeoff f) (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ Fintype.card ι) (v : ℕ) :
    ∃ x : ℝ,
      IsGreatest {x | ∃ a ∈ theorem9Region (Fintype.card ι) r (Fintype.card κ) f, x = ∑ j ∈ Icc v r, a j} x ∧
      IsGreatest {x | ∃ (Ω : Type (max u₁ u₂)) (_ : MeasurableSpace Ω) (M : (ι → κ) → Measure Ω)
        (G : Ω → ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ SecretFDP f M ∧
          (∀ g, MeasurableSet (G ⁻¹' {g})) ∧ (∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) ∧
          x = auditPower M G v} x := by
  obtain ⟨x, h1, h2⟩ := audit_curve_tail_isGreatest (ι := ι) (fun ε _ => hf.profile_nonneg ε) hκ hrm v
  rw [hf.theorem9Region_eq hκ hr hrm]
  refine ⟨x, h1, ?_, ?_⟩
  · obtain ⟨Ω, i, M, G, hp, hM, hrest⟩ := h2.1
    exact ⟨Ω, i, M, G, hp, (hf.secretFDP_iff M).2 hM, hrest⟩
  · rintro x ⟨Ω, i, M, G, hp, hM, hrest⟩
    exact h2.2 ⟨Ω, i, M, G, hp, (hf.secretFDP_iff M).1 hM, hrest⟩

end DPLean
