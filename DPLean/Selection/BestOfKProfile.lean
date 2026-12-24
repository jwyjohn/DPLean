import DPLean.Core.Indist
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Private hyperparameter tuning (best of `K` runs): the exact approximate-DP profile for a geometric number of runs

## The setting

One *run* is one training with one choice of the hyperparameters, together with everything that determines its score. The laws `P, Q`
of one run on two neighboring data sets satisfy the `(ε, δ)` inequalities in both directions. The tuning procedure draws a number
`K ≥ 1` with the geometric law `P(K = k) = γ (1 - γ)^(k-1)`, does `K` independent runs, and releases the output of the run with the
largest score. One of the best runs is taken uniformly at random if there is a tie. `K` is not released. The question is the smallest
`δ' ≥ 0` for which the released output is always `(ε', δ')`-DP.

* `bestOfK γ s P` is the law of the released output, for the law `P` of one run and the score `s`.
* The worst case ranges over all ordered pairs `P, Q` of probability laws with the two `(ε, δ)` inequalities, all measurable output spaces
  in Lean's `Type`, all measurable real score functions (one common function for `P` and `Q`, ties are allowed) and all measurable events
  of the released output. `tunedValues γ ε δ ε'` is the set of the numbers `S_P(E) - e^ε' S_Q(E)`, where `S_P, S_Q` are the two laws of the
  released output.
* `TunedGuarantee γ ε δ ε' δ'` says that the released output satisfies the `(ε', δ')` inequalities for all these choices.

Notation: `A = e^ε`, `c = e^ε'`, `G = γ + (1 - γ) δ` (`leakBase`), `r = c^(1/3)` (`mixSlope`), `ρ = (G + A) / (A G + 1)`
(`topRatio`).

## The results

*The example with rational numbers:* `γ = 1/8`, `e^ε = 8`, `δ = 1/7`, `e^ε' = 8`. The numbers were chosen for simple arithmetic.
They are not from an experiment, and `δ = 1/7` is far from practical values.

* `rational_isGreatest`: the largest value of `S_P(E) - 8 S_Q(E)` is `260/343`. This is a maximum, not only a supremum.
* `rational_symIndist`, `rational_witness`: a mechanism with six outputs attains it. The two leak symbols have the highest score. One half
  of the common mass that favors `Q` comes next. Then a group of *equal* scores contains the rest of the mass that favors `Q` and a part of
  the mass that favors `P`. The rest of the mass that favors `P` has the lowest score.
* `rational_values`: for the same `γ, ε, δ` the profile is `19/21` at `c = 1`, `260/343` at `c = 8`, `326/539` at `c = 32`, and `4/7`
  for each `c ≥ 121/2`.

*The general statement for the geometric law:* `0 < γ < 1`, `ε ≥ 0`, `0 ≤ δ ≤ 1`, `ε' ≥ 0`.

* `isGreatest_tunedDelta`: the greatest element of `tunedValues γ ε δ ε'` is `tunedDelta γ (exp ε) δ (exp ε')`. For each such choice of
  the parameters, the mechanism `optLawP`, `optLawQ` with seven outputs and the score `optScore` attains it (`opt_attains`). Some of the
  seven masses can be zero.
* `tunedGuarantee_iff`: for `δ' ≥ 0`, `TunedGuarantee γ ε δ ε' δ'` holds if and only if this number is at most `δ'`. Without the
  condition `δ' ≥ 0` the equivalence can fail, because the definition replaces a negative `δ'` by zero.
* `bestOfK_le_tunedDelta`, `bestOfK_symIndist`, `bestOfK_dp`: the upper bound for output spaces in each universe, and for data sets
  with a symmetric adjacency relation.
* `tunedDelta_one`: for `ε = 0` the profile is `δ / G`. For `δ = 1` the profile is one (not a separate theorem).
* `tunedDelta_eq`: the closed form for `ε > 0`. The three regimes, for `ε > 0` and `c ≥ 1`, are
  - `tunedDelta_flat`: `c ≥ A ρ²`, that is, `ε' ≥ ε + 2 log ρ`. The value is `δ / G`. Only the runs with a leak symbol contribute.
  - `tunedDelta_block`: `ρ³ ≤ c ≤ A ρ²`. In the attaining order `optScore`, the common outputs that favor `Q` come before the common outputs
    that favor `P`. The block formula and the flat formula agree at `c = A ρ²`.
  - `tunedDelta_ray`: `c < ρ³`. The attaining order `optScore` has a mixed group of equal scores.
* `tunedDelta_strictAnti`, `tunedDelta_eq_leak_iff`: for `ε > 0` and `δ < 1` the profile is strictly decreasing before the flat regime, and
  the flat threshold is exact. `tunedDelta_pure_iff`: for `ε > 0` and `δ = 0` the profile is zero if and only if
  `A ((γ + A) / (A γ + 1))² ≤ c`.
* `isLeast_log_of_tunedDelta`: for `ε > 0`, `δ < 1` and `c ≥ 1`, before the flat regime, `log c` is the least `ε' ≥ 0` for the target
  `δ' = tunedDelta γ (exp ε) δ c`.
* `tunedDelta_zero`: the value at `ε' = 0`, for `ε > 0`. For `δ = 0` it is `(A - 1) / (A + 1)`, the value of one run.
* `tunedDelta_not_only_leakBase`: the profile is not a function of `A`, `c` and `G` only.

The file proves that one score order attains the maximum. It does not describe all orders that attain it. In the flat regime, at the
boundaries of the regimes, and if some masses are zero, other orders can also attain it.

*Comparison with Theorem 3 of arXiv 2402.13087v3.* No printed guarantee fails here. That theorem gives a sufficient parameter `ε'` from a
trade-off function of one run. We use it for the geometric law and for the common trade-off bound of all `(ε, δ)`-DP runs (`accountantEps`,
`accountantEps_eq`). We compare this parameter with the exact worst case for the same information about one run. A particular mechanism
can have a stronger trade-off function, and then the theorem can give a smaller parameter.

**When the published accountant applies.** It needs the inequality of one run with the additive number `z = δ' / E[K] = γ δ'`. For the
class of all `(ε, δ)`-DP runs, this is possible only if `γ δ' ≥ δ`, that is, `δ' ≥ δ / γ`. For a smaller `δ'` it gives no finite parameter
(`baseSet_eq_empty`). The real number `accountantEps` has a meaning only under this condition.

* `accountant_not_applicable`: at the parameters of `rational_isGreatest` the theorem gives no finite parameter for a target `δ' < 8/7`,
  because `δ' / 8 < 1/7`. The exact profile gives the guarantee `(log 8, 260/343)`.
* `accountant_comparison`: with `γ = 1/4`, `e^ε = 8` and `δ = 1/7`, the target `δ' = 94/147` has the least parameter `log 8`. The theorem
  gives `log (12337/189)`. At this larger parameter the exact profile is `2/5`.
* `accountant_comparison_small_delta`: with `γ = 1/8`, `e^ε = 8` and `δ = 1/63`, the target `δ' = 180/343` has the least parameter `log 8`.
  The theorem gives `log (3935747405/31062031)`.
* `accountant_comparison_zero`, `accountant_comparison_zero_isLeast`: for `γ = 1/100`, `e^ε = 10001/10000`, `δ = 0`, `δ' = 1/10000` the
  least parameter is `0`, and the theorem gives a strictly positive number. Numerical, not in Lean: this number is about `0.000294`, so the
  absolute difference is very small.

**How large is the difference?** The two rational comparisons use parameters that were chosen for simple fractions. Their targets
`94/147 ≈ 0.64` and `180/343 ≈ 0.52` are far from the small `δ'` of a practical guarantee. In these two examples the accountant gives
`e^ε' > 65` and `e^ε' > 126`, and the exact value is `e^ε' = 8`. So the numbers `65` and `126` are values of `e^ε'`. They do not compare two
values of `ε'`. Numerical, not in Lean: the parameter `ε'` itself is `4.179` and `4.842` in place of `log 8 ≈ 2.079`.

For more realistic parameters the absolute saving in `ε'` is small. Numerical values (not Lean theorems) for `γ = 0.01`, `δ = 10⁻⁷`, `δ' = 10⁻⁴`:

| `ε` of one run | `ε'` from Theorem 3 | Exact least `ε'` | Saving in `ε'` |
|---|---|---|---|
| `1` | `2.9537` | `2.8682` | `0.0855` |
| `8` | `17.1444` | `17.1251` | `0.0193` |
| `0.1` | `0.2960` | `0.2637` | `0.0323` |

The relative saving is about 2.9 %, 0.11 % and 10.9 % (numerical).

## The proof

*Selection identity* (`bestOfK_eq`). Let `L` be the probability of a strictly smaller score and `W` the probability of a score that is
not larger. The released output has the density `γ / ((1 - (1 - γ) L) (1 - (1 - γ) W))` with respect to the law of one run. The runs
are exchangeable, so uniform tie-breaking gives the same law as the smallest index (`tie_eq_first`).

*Reduction to leaky randomized response.* This reduction is KNOWN. For finite laws, `exists_pure_part` finds parts of `P` and `Q` of
mass `1 - δ` that satisfy the two multiplicative inequalities with the factor `A`. The winning masses are monotone: if each mass of one run
increases or stays the same, each winning mass increases or stays the same (`winMass_mono`). The total winning mass (`sum_winMass`) shows
that the other parts contribute at most `δ / G`.

*The coordinates*, for `A > 1`. Go through the common score levels from the highest to the lowest. Let `U` and `V` be `1 - (1 - γ) (…)` with
the masses of the smaller scores for the two parts. Use `α = (A U - V) / (A - 1)` and `β = (A V - U) / (A - 1)`. These coordinates belong to
the two extreme likelihood ratios: an output with the ratio `A` in favor of `P` moves only `α`, and an output with the ratio `A` in favor of
`Q` moves only `β`. An output with a ratio between them can move both. Both coordinates start at `G` and end at `1`. The case `A = 1` is
separate: the two parts are equal, and only `δ / G` remains.

*The path.* A score order is a monotone path from `(G, G)` to `(1, 1)`, and a group of equal scores is a straight segment. For a fixed
`α` the rate `(1 + A) (A / (A α + β)² - c / (α + A β)²)` is largest at `β = min(1, (r A - 1) α / (A - r))` if `r < A`, and at `β = 1` if
`r ≥ A` (`rate_le_mixDensity`). The function `mixDensity` is the positive part of this largest rate. On the ray
`β = (r A - 1) α / (A - r)` the ratio `V / U` is `r`. The contribution of the common parts is at most `γ / (1 - γ)` times the integral of
`mixDensity` from `G` to `1`. So the profile is `δ / G + γ / (1 - γ) ∫_G^1 mixDensity`.

*The potential.* If `V² > c A U²`, then an output that favors `Q` can also contribute a positive amount. The function `pot` accounts
for it. It has two forms, for `V ≤ τ U` and for `V > τ U` with `τ² = c A`. They agree on the boundary. A segment that crosses the
boundary is split there (`step_pot`). The sum over the score levels telescopes (`chain_le`).

*General output spaces.* The scores `⌊m σ(s)⌋` with the logistic function `σ` have finitely many levels. The densities converge for
`m → ∞`, and the bound for finitely many levels gives the general bound (`bestOfK_bound_real`).

## Modelling choices

| Choice | In this file |
|---|---|
| Adjacency | Symmetric. The two laws of one run satisfy the `(ε, δ)` inequality in both directions. |
| One run | Includes the model, its hyperparameters and each private validation result that the score uses. |
| Runs | Independent and identically distributed for a fixed data set. |
| Number of runs | Geometric, `E[K] = 1/γ` (a standard identity, not a theorem here); independent of the data and of the runs; not released. |
| Score | A fixed measurable real function of the output of the run. A random score must be a part of the output. |
| Ties | Uniformly at random among the best runs. The published algorithm keeps the first best run; this gives the same law (`tie_eq_first`). |
| Observer | Sees the output of the winning run only. |
| Theorem 3 of arXiv 2402.13087v3 | For `γ δ' ≥ δ`: `log A_z + 2 log B` with `z = γ δ'`, for the common trade-off bound `f` of the class. |

The function `f` is the *lower* bound of the trade-off functions of all `(ε, δ)`-DP runs (Proposition 1 of that paper). Equivalently,
`y = 1 - f` is the *upper* bound of the event probabilities (`envelope`).

## Limits

* Only the geometric law is treated. The referee report also has the truncated negative binomial law and the Poisson law.
* The mechanism `optLawP`, `optLawQ` depends on `ε'`. The file does not say that one mechanism attains the profile for all `ε'`.
* In the ray regime, for `ε > 0` and `δ < 1`, the finite witness has a group of equal scores. The referee report (Section 3.7) has two
  additional results on paper. For a *finite* output space with distinct deterministic scores, the value is a supremum that is not attained.
  A continuous version with probability zero of a tie attains the value. These results are not in Lean.
* One particular training algorithm can have a much smaller profile. The theorem is about the class of all `(ε, δ)`-DP runs.
* This file does not prove Theorem 3 of arXiv 2402.13087v3, and it does not prove that `accountantEps` is always a valid parameter. The
  formula `accountantEps` is the specialization in the referee report, and the audit report compared it with the published theorem.
* `DPLean.Selection.BestOfKPatient` treats pure DP. For `δ = 0` the threshold of `tunedDelta_pure_iff` is the same number as the geometric
  one-record result there. This is a comparison of the two formulas, not a Lean theorem. The two results on attainment agree: here an event
  of probability zero attains the value zero, and the strict inequality there is for events of positive probability.

## Earlier work

The comparison is from the referee report `reviews/codex_scan9_tuning_check.md`, Sections 1, 3 and 6.1, and from the audit report
`reviews/codex_scan10_lean_audit_d5.md`, Section 3.12. The search is incomplete. "Xiang et al." is arXiv 2402.13087v3. The audit report names
its Example 1 and Appendix D.3 of Papernot and Steinke as additional sources.

| Part | Verdict | Sources |
|---|---|---|
| The extreme four-symbol experiment | KNOWN | Kairouz, Oh and Viswanath, arXiv 1311.0776, Theorem 2.5, Sections 6.1 and 6.2 |
| The simulation of each pair of laws from it | KNOWN | Murtagh and Vadhan, arXiv 1507.03113, Definition 3.1 and Lemma 3.2 |
| The winning probability with two denominators, geometric law | KNOWN | Liu and Talwar, arXiv 1811.07971v1, proof of Theorem 3.2 |
| Sharpness for selection with three outputs | PARTLY KNOWN | Papernot and Steinke, arXiv 2110.03620v2, Appendix D.3; Xiang et al., Example 1 |
| A general divergence bound for selection | KNOWN | Koskela et al., arXiv 2402.06701v1, Theorem 4.1 |
| Selection accounting from a trade-off function | KNOWN | Xiang et al., Theorem 3 |
| The upper bound in the pure-DP threshold, geometric law | FOLLOWS EASILY | From Xiang et al., Theorem 3 |
| The exact approximate-DP profile with three regimes | NOT FOUND | The nearest source is Xiang et al., Theorem 3 and Section VI-C |
| The mixed score order for the hockey-stick divergence | NOT FOUND | The nearest source is Xiang et al., Section VI-C, which asks for the worst score function |
| The potential for the positive part of the second component | NOT FOUND | We did not find this argument in the selection bounds above |

"NOT FOUND" means that we did not find an earlier derivation in the sources that we searched. Theorem 2 of Xiang et al. is about the Rényi
divergence and score functions without ties on finite output spaces. This file is about the hockey-stick divergence. So the mixed group
does not contradict that theorem.

Differences from the referee report. The report works with the four-symbol experiment and a continuous path. This file works with the
masses of the score levels, with a decomposition of finite laws, and with a limit for general scores. The report states the regimes with
`u_Z, v_Z, a_0, a_1, b_0`. This file uses the coordinates `α, β`. In these coordinates the integrand and the ends of the path depend only
on `A`, `c` and `G`. The complete profile also has the term `δ / G` and the factor `γ / (1 - γ)`, so it needs `γ` and `δ` separately.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace DPLean
namespace BestOfKProfile

/-! ### The law of the released output -/

section Law

variable {Ω : Type*}

open scoped Classical in
/-- Uniform tie-breaking: the probability that the run `i` is released. It is `1 / m` if the run `i` is one of the `m` runs with the
best score, and `0` otherwise. -/
noncomputable def tieShare (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (i : Fin (k + 1)) : ℝ≥0∞ :=
  if ∀ j, s (ω j) ≤ s (ω i) then ((Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)).card : ℝ≥0∞)⁻¹ else 0

/-- The run `j` has the best score, and no earlier run has the same score. -/
private def IsFirst (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) (j : Fin (k + 1)) : Prop :=
  (∀ i, i < j → s (ω i) < s (ω j)) ∧ ∀ i, j < i → s (ω i) ≤ s (ω j)

private theorem IsFirst.best {s : Ω → ℝ} {k : ℕ} {ω : Fin (k + 1) → Ω} {j : Fin (k + 1)} (h : IsFirst s ω j) (i : Fin (k + 1)) :
    s (ω i) ≤ s (ω j) := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  exacts [(h.1 i h1).le, h1 ▸ le_rfl, h.2 i h1]

private theorem exists_first (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) : ∃! j, IsFirst s ω j := by
  classical
  have hne : (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)).Nonempty := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => s (ω i)
    exact ⟨i, by simpa using hi⟩
  have hmem := Finset.min'_mem _ hne
  have hle := fun a ha => Finset.min'_le (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)) a ha
  set m := (Finset.univ.filter fun i => ∀ j, s (ω j) ≤ s (ω i)).min' hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem hle
  refine ⟨m, ⟨fun i hi => ?_, fun i _ => hmem i⟩, fun i hi => ?_⟩
  · by_contra h
    exact absurd (hle i fun a => (hmem a).trans (not_lt.1 h)) (not_le.2 hi)
  · refine le_antisymm (not_lt.1 fun h => ?_) (hle i hi.best)
    exact absurd (hi.1 m h) (not_lt.2 (hmem i))

private theorem sum_tieShare (s : Ω → ℝ) {k : ℕ} (ω : Fin (k + 1) → Ω) : ∑ i, tieShare s ω i = 1 := by
  classical
  obtain ⟨j, hj, -⟩ := exists_first s ω
  simp only [tieShare]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ENNReal.mul_inv_cancel ?_ (ENNReal.natCast_ne_top _)
  exact_mod_cast (Finset.card_pos.2 ⟨j, by simpa using hj.best⟩).ne'

private theorem tieShare_congr {s : Ω → ℝ} {k : ℕ} {ω ω' : Fin (k + 1) → Ω} (h : ∀ i, s (ω i) = s (ω' i)) (i : Fin (k + 1)) :
    tieShare s ω i = tieShare s ω' i := by
  simp only [tieShare, h]

variable [MeasurableSpace Ω]

/-- **The law of the released output.** The number `K` of runs has the geometric law `P(K = k + 1) = γ (1 - γ)^k`. The `K` runs are
independent with the law `P`. One of the runs with the largest score is taken uniformly at random, and its output is released. -/
noncomputable def bestOfK (γ : ℝ) (s : Ω → ℝ) (P : Measure Ω) : Measure Ω :=
  Measure.sum fun k => ENNReal.ofReal (γ * (1 - γ) ^ k) • ∑ i : Fin (k + 1),
    ((Measure.pi fun _ : Fin (k + 1) => P).withDensity fun ω => tieShare s ω i).map fun ω => ω i

/-- The density of the released output with respect to the law of one run. -/
noncomputable def winDensity (γ : ℝ) (s : Ω → ℝ) (P : Measure Ω) (y : Ω) : ℝ :=
  γ / ((1 - (1 - γ) * P.real {x | s x < s y}) * (1 - (1 - γ) * P.real {x | s x ≤ s y}))

private theorem measurable_score {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} (i : Fin (k + 1)) :
    Measurable fun ω : Fin (k + 1) → Ω => s (ω i) := hs.comp (measurable_pi_apply i)

private theorem measurableSet_first {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} (j : Fin (k + 1)) :
    MeasurableSet {ω : Fin (k + 1) → Ω | IsFirst s ω j} := by
  have : {ω : Fin (k + 1) → Ω | IsFirst s ω j} =
      (⋂ i, ⋂ _ : i < j, {ω | s (ω i) < s (ω j)}) ∩ ⋂ i, ⋂ _ : j < i, {ω | s (ω i) ≤ s (ω j)} := by
    ext ω; simp [IsFirst]
  rw [this]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_score hs i) (measurable_score hs j)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (measurable_score hs i) (measurable_score hs j))

private theorem measurable_tieShare {s : Ω → ℝ} (hs : Measurable s) {k : ℕ} (i : Fin (k + 1)) :
    Measurable fun ω : Fin (k + 1) → Ω => tieShare s ω i := by
  classical
  have h (i : Fin (k + 1)) : MeasurableSet {ω : Fin (k + 1) → Ω | ∀ j, s (ω j) ≤ s (ω i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_score hs j) (measurable_score hs i)
  refine Measurable.ite (h i) (Measurable.inv ?_) measurable_const
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

private theorem measurePreserving_swap (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    MeasurePreserving (fun ω : Fin (k + 1) → Ω => fun i => ω (σ i)) (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have hm : Measurable fun ω : Fin (k + 1) → Ω => fun i => ω (σ i) := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have : (fun ω : Fin (k + 1) → Ω => fun i => ω (σ i)) ⁻¹' univ.pi S = univ.pi fun i => S (σ.symm i) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff]
    exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => by simpa using h (σ i)⟩
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun i => P (S i)

open scoped Classical in
/-- Uniform tie-breaking and the choice of the smallest index give the same law, because the runs are exchangeable. -/
private theorem tie_eq_first {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} {E : Set Ω}
    (hE : MeasurableSet E) :
    ∑ i : Fin (k + 1), ∫⁻ ω, E.indicator 1 (ω i) * tieShare s ω i ∂(Measure.pi fun _ : Fin (k + 1) => P) =
      ∑ j : Fin (k + 1), ∫⁻ ω, E.indicator 1 (ω j) * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
  have hf : Measurable (E.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hE
  have mE (i : Fin (k + 1)) : Measurable fun ω : Fin (k + 1) → Ω => E.indicator (1 : Ω → ℝ≥0∞) (ω i) := hf.comp (measurable_pi_apply i)
  have mF (j : Fin (k + 1)) : Measurable fun ω : Fin (k + 1) → Ω => if IsFirst s ω j then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_first hs j) measurable_const measurable_const
  have mT (l i j : Fin (k + 1)) : Measurable fun ω : Fin (k + 1) → Ω =>
      E.indicator (1 : Ω → ℝ≥0∞) (ω l) * tieShare s ω i * (if IsFirst s ω j then 1 else 0) :=
    ((mE l).mul (measurable_tieShare hs i)).mul (mF j)
  have one (ω : Fin (k + 1) → Ω) : ∑ j, (if IsFirst s ω j then (1 : ℝ≥0∞) else 0) = 1 := by
    obtain ⟨j, hj, hu⟩ := exists_first s ω
    rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (hu i h)) (by simp), ite_eq_left hj]
  have swap (i j : Fin (k + 1)) :
      ∫⁻ ω, E.indicator 1 (ω i) * tieShare s ω i * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ : Fin (k + 1) => P) =
        ∫⁻ ω, E.indicator 1 (ω j) * tieShare s ω i * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
    rw [← (measurePreserving_swap P (Equiv.swap i j)).lintegral_comp (mT i i j)]
    refine lintegral_congr fun ω => ?_
    simp only [Equiv.swap_apply_left]
    by_cases h : s (ω i) = s (ω j)
    · have hc (l : Fin (k + 1)) : s (ω (Equiv.swap i j l)) = s (ω l) := by
        rcases eq_or_ne l i with rfl | h1
        · rw [Equiv.swap_apply_left, h]
        rcases eq_or_ne l j with rfl | h2
        · rw [Equiv.swap_apply_right, h]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hF : IsFirst s (fun l => ω (Equiv.swap i j l)) j ↔ IsFirst s ω j := by simp only [IsFirst, hc]
      rw [tieShare_congr hc, if_congr hF rfl rfl]
    · have z (ω' : Fin (k + 1) → Ω) (h' : s (ω' i) ≠ s (ω' j)) : tieShare s ω' i * (if IsFirst s ω' j then 1 else 0) = 0 := by
        by_cases h1 : IsFirst s ω' j
        · rw [tieShare, ite_eq_right fun h2 => h' (le_antisymm (h1.best i) (h2 j)), zero_mul]
        · rw [ite_eq_right h1, mul_zero]
      rw [mul_assoc, mul_assoc, z ω h, z (fun l => ω (Equiv.swap i j l)) (by simpa using fun h' => h h'.symm)]
  calc _ = ∑ i, ∑ j, ∫⁻ ω, E.indicator 1 (ω i) * tieShare s ω i * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ => P) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← lintegral_finsetSum _ fun j _ => mT i i j]
        exact lintegral_congr fun ω => by rw [← Finset.mul_sum, one, mul_one]
    _ = ∑ j, ∑ i, ∫⁻ ω, E.indicator 1 (ω j) * tieShare s ω i * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ => P) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => swap i j
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← lintegral_finsetSum _ fun i _ => mT j i j]
        exact lintegral_congr fun ω => by rw [← Finset.sum_mul, ← Finset.mul_sum, sum_tieShare, mul_one]

open scoped Classical in
/-- The probability that the run `j` is the first best run and has an output in `E`. -/
private theorem lintegral_first {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P] {k : ℕ} (j : Fin (k + 1))
    {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ ω, E.indicator 1 (ω j) * (if IsFirst s ω j then 1 else 0) ∂(Measure.pi fun _ : Fin (k + 1) => P) =
      ∫⁻ y in E, P {x | s x < s y} ^ (j : ℕ) * P {x | s x ≤ s y} ^ (k - j) ∂P := by
  have hf : Measurable (E.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hE
  have hm : Measurable fun ω : Fin (k + 1) → Ω => E.indicator (1 : Ω → ℝ≥0∞) (ω j) * (if IsFirst s ω j then 1 else 0) :=
    (hf.comp (measurable_pi_apply j)).mul (Measurable.ite (measurableSet_first hs j) measurable_const measurable_const)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => P) j).symm
  rw [← hmp.lintegral_comp hm]
  refine (lintegral_prod _ (hm.comp hmp.measurable).aemeasurable).trans ?_
  rw [← lintegral_indicator hE]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    have hset : {f : Fin k → Ω | IsFirst s ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm (y, f)) j} =
        univ.pi fun i : Fin k => if (i : ℕ) < j then {x | s x < s y} else {x | s x ≤ s y} := by
      ext f
      simp only [mem_ofPred_eq, IsFirst, Set.mem_pi, mem_univ, true_imp_iff, j.forall_iff_succAbove,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, lt_irrefl, false_imp_iff, true_and, ← forall_and]
      refine forall_congr' fun i => ?_
      have h1 : j.succAbove i < j ↔ (i : ℕ) < j := by rw [Fin.succAbove_lt_iff_castSucc_lt]; rfl
      rcases lt_or_gt_of_ne (j.succAbove_ne i) with h | h
      · simp [h, h.not_gt, h1.1 h]
      · simp [h, h.not_gt, mt h1.2 h.not_gt]
    have hms : MeasurableSet {f : Fin k → Ω | IsFirst s ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm (y, f)) j} := by
      rw [hset]
      refine MeasurableSet.univ_pi fun i => ?_
      split_ifs
      exacts [measurableSet_lt hs measurable_const, measurableSet_le hs measurable_const]
    have e (f : Fin k → Ω) : E.indicator (1 : Ω → ℝ≥0∞) (((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm (y, f)) j) *
        (if IsFirst s ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm (y, f)) j then 1 else 0) =
        {f : Fin k → Ω | IsFirst s ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) j).symm (y, f)) j}.indicator 1 f := by
      simp [indicator, hy]
    refine (lintegral_congr e).trans ?_
    rw [lintegral_indicator_one hms, hset, Measure.pi_pi]
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
    simp only [apply_ite P]
    rw [Fin.prod_univ_eq_prod_range (fun i => if i < (j : ℕ) then P {x | s x < s y} else P {x | s x ≤ s y}) k,
      ← Finset.prod_range_mul_prod_Ico _ hj, Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi),
      Finset.prod_congr rfl fun i hi => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hi).1)]
    simp
  · rw [indicator_of_notMem hy]
    simp [hy]

private theorem tsum_geometric {γ l w : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hl : 0 ≤ l) (hl1 : l ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑' k : ℕ, ENNReal.ofReal (γ * (1 - γ) ^ k) * ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal l ^ j * ENNReal.ofReal w ^ (k - j) =
      ENNReal.ofReal (γ / ((1 - (1 - γ) * l) * (1 - (1 - γ) * w))) := by
  have hh : 0 < 1 - γ := by linarith
  have a0 : 0 ≤ (1 - γ) * l := by positivity
  have b0 : 0 ≤ (1 - γ) * w := by positivity
  have a1 : (1 - γ) * l < 1 := by nlinarith
  have b1 : (1 - γ) * w < 1 := by nlinarith
  have sa := summable_geometric_of_lt_one a0 a1
  have sb := summable_geometric_of_lt_one b0 b1
  have na : Summable fun n => ‖((1 - γ) * l) ^ n‖ := by simpa [abs_of_nonneg, a0, hh.le, hl] using sa
  have nb : Summable fun n => ‖((1 - γ) * w) ^ n‖ := by simpa [abs_of_nonneg, b0, hh.le, hw] using sb
  have hs := summable_norm_sum_mul_range_of_summable_norm na nb
  have ht := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm na nb
  rw [tsum_geometric_of_lt_one a0 a1, tsum_geometric_of_lt_one b0 b1] at ht
  have hterm (k : ℕ) : ENNReal.ofReal (γ * (1 - γ) ^ k) * ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal l ^ j * ENNReal.ofReal w ^ (k - j) =
      ENNReal.ofReal (γ * ∑ j ∈ Finset.range (k + 1), ((1 - γ) * l) ^ j * ((1 - γ) * w) ^ (k - j)) := by
    simp only [← ENNReal.ofReal_pow hl, ← ENNReal.ofReal_pow hw]
    simp only [← ENNReal.ofReal_mul (pow_nonneg hl _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← ENNReal.ofReal_mul (by positivity), mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have : k = j + (k - j) := by have := Finset.mem_range.1 hj; omega
    rw [mul_pow, mul_pow]
    nth_rewrite 1 [this]
    rw [pow_add]
    ring
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.of_norm.mul_left γ), tsum_mul_left, ← ht]
  congr 1
  rw [← mul_inv, div_eq_mul_inv]

private theorem measurable_ranks {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) :
    (Measurable fun y => P {x | s x < s y}) ∧ Measurable fun y => P {x | s x ≤ s y} := by
  have h1 : Monotone fun t : ℝ => P {x | s x < t} := fun a b h => measure_mono fun x (hx : s x < a) => lt_of_lt_of_le hx h
  have h2 : Monotone fun t : ℝ => P {x | s x ≤ t} := fun a b h => measure_mono fun x (hx : s x ≤ a) => hx.trans h
  exact ⟨h1.measurable.comp hs, h2.measurable.comp hs⟩

/-- The density is a measurable function of the output. -/
theorem measurable_winDensity (γ : ℝ) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) : Measurable (winDensity γ s P) := by
  obtain ⟨h1, h2⟩ := measurable_ranks hs P
  have h1' := h1.ennreal_toReal
  have h2' := h2.ennreal_toReal
  unfold winDensity Measure.real
  fun_prop

/-- **The selection identity.** The released output has the density `winDensity γ s P` with respect to the law `P` of one run. -/
theorem bestOfK_eq {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P] :
    bestOfK γ s P = P.withDensity fun y => ENNReal.ofReal (winDensity γ s P y) := by
  classical
  obtain ⟨hL, hW⟩ := measurable_ranks hs P
  have hm (k j : ℕ) : Measurable fun y => P {x | s x < s y} ^ j * P {x | s x ≤ s y} ^ (k - j) :=
    (hL.pow_const _).mul (hW.pow_const _)
  ext E hE
  have hf : Measurable (E.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hE
  have hd (y : Ω) : ENNReal.ofReal (winDensity γ s P y) = ∑' k : ℕ, ENNReal.ofReal (γ * (1 - γ) ^ k) *
      ∑ j ∈ Finset.range (k + 1), P {x | s x < s y} ^ j * P {x | s x ≤ s y} ^ (k - j) := by
    rw [winDensity, ← tsum_geometric h0 h1 measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one]
    simp only [ofReal_measureReal (measure_ne_top _ _)]
  rw [withDensity_apply _ hE, bestOfK, Measure.sum_apply _ hE]
  simp only [hd]
  rw [lintegral_tsum fun k => ((Finset.measurable_fun_sum _ fun i _ => hm k i).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [Measure.smul_apply, smul_eq_mul, lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hm k i),
    lintegral_finsetSum _ fun i _ => hm k i]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∫⁻ y in E, P {x | s x < s y} ^ i * P {x | s x ≤ s y} ^ (k - i) ∂P),
    Measure.coe_finsetSum, Finset.sum_apply, ← Finset.sum_congr rfl fun j _ => lintegral_first hs P j hE, ← tie_eq_first hs P hE]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hEi := measurable_pi_apply (X := fun _ : Fin (k + 1) => Ω) i hE
  rw [Measure.map_apply (measurable_pi_apply i) hE, withDensity_apply _ hEi, ← lintegral_indicator hEi]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω i ∈ E <;> simp [indicator, h]

/-- The released output has a probability law. -/
theorem isProbabilityMeasure_bestOfK {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (bestOfK γ s P) := by
  refine ⟨?_⟩
  have hk (k : ℕ) : (∑ i : Fin (k + 1), ((Measure.pi fun _ : Fin (k + 1) => P).withDensity fun ω => tieShare s ω i).map
      fun ω => ω i) univ = 1 := by
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    have (i : Fin (k + 1)) : (((Measure.pi fun _ : Fin (k + 1) => P).withDensity fun ω => tieShare s ω i).map fun ω => ω i) univ =
        ∫⁻ ω, tieShare s ω i ∂(Measure.pi fun _ : Fin (k + 1) => P) := by
      rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    simp only [this]
    rw [← lintegral_finsetSum _ fun i _ => measurable_tieShare hs i]
    simp [sum_tieShare]
  rw [bestOfK, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, hk, smul_eq_mul, mul_one]
  have hh : 0 ≤ 1 - γ := by linarith
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_of_lt_one hh (by linarith)).mul_left γ),
    tsum_mul_left, tsum_geometric_of_lt_one hh (by linarith), sub_sub_cancel, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one]

end Law

/-! ### The largest rate and the attaining path -/

/-- The slope `r = c^(1/3)` of the mixed group in the attaining order. -/
noncomputable def mixSlope (c : ℝ) : ℝ := c ^ (1 / 3 : ℝ)

/-- The slope `r` is positive. -/
theorem mixSlope_pos {c : ℝ} (hc : 1 ≤ c) : 0 < mixSlope c := Real.rpow_pos_of_pos (by linarith) _

/-- `r³ = c`. -/
theorem mixSlope_cube {c : ℝ} (hc : 1 ≤ c) : mixSlope c ^ 3 = c := by
  rw [mixSlope, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- `r ≥ 1` for `c ≥ 1`. -/
theorem one_le_mixSlope {c : ℝ} (hc : 1 ≤ c) : 1 ≤ mixSlope c := Real.one_le_rpow hc (by norm_num)

/-- The slope is the unique nonnegative number with the cube `c`. -/
theorem mixSlope_eq {c r : ℝ} (hr : 0 ≤ r) (h : r ^ 3 = c) : mixSlope c = r := by
  rw [mixSlope, ← h, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

/-- The coordinate `β` of the outputs that favor `Q` with the largest rate, for a given coordinate `α` of the outputs that favor `P`. -/
noncomputable def mixCoord (A c α : ℝ) : ℝ :=
  if mixSlope c < A then min 1 ((mixSlope c * A - 1) / (A - mixSlope c) * α) else 1

/-- The positive part of the largest rate of divergence at the coordinate `α`. -/
noncomputable def mixDensity (A c α : ℝ) : ℝ :=
  max 0 ((1 + A) * (A / (A * α + mixCoord A c α) ^ 2 - c / (α + A * mixCoord A c α) ^ 2))

/-- The largest rate is not negative. -/
theorem mixDensity_nonneg (A c α : ℝ) : 0 ≤ mixDensity A c α := le_max_left _ _

section Analytic

variable {A c : ℝ}

/-- The coordinate `mixCoord` is positive. -/
theorem mixCoord_pos (hA : 1 < A) (hc : 1 ≤ c) {α : ℝ} (hα : 0 < α) : 0 < mixCoord A c α := by
  rw [mixCoord]
  split_ifs with h
  · have := one_le_mixSlope hc
    refine lt_min one_pos (mul_pos (div_pos ?_ (by linarith)) hα)
    nlinarith
  · exact one_pos

/-- The largest rate is continuous on `(0, ∞)`. -/
theorem continuousOn_mixDensity (hA : 1 < A) (hc : 1 ≤ c) : ContinuousOn (mixDensity A c) (Ioi 0) := by
  have hm : Continuous (mixCoord A c) := by
    unfold mixCoord
    split_ifs <;> fun_prop
  unfold mixDensity
  refine ContinuousOn.sup continuousOn_const (continuousOn_const.mul (ContinuousOn.sub ?_ ?_))
  · refine continuousOn_const.div (by fun_prop) fun α hα => ?_
    have := mixCoord_pos hA hc (show 0 < α from hα)
    have : 0 < A * α := mul_pos (by linarith) hα
    positivity
  · refine continuousOn_const.div (by fun_prop) fun α hα => ?_
    have h1 := mixCoord_pos hA hc (show 0 < α from hα)
    have : 0 < A * mixCoord A c α := mul_pos (by linarith) h1
    have : 0 < α := hα
    positivity

/-- For a fixed `α` the rate increases in the other coordinate as long as `V ≤ r U`. -/
private theorem rate_mono {r α β β' : ℝ} (hA : 1 < A) (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hββ : β ≤ β')
    (h : α + A * β' ≤ r * (A * α + β')) :
    A / (A * α + β) ^ 2 - r ^ 3 / (α + A * β) ^ 2 ≤ A / (A * α + β') ^ 2 - r ^ 3 / (α + A * β') ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hβ' : 0 < β' := by linarith
  set U := A * α + β with hU
  set V := α + A * β with hV
  set U' := A * α + β' with hU'
  set V' := α + A * β' with hV'
  have pU : 0 < U := by positivity
  have pV : 0 < V := by positivity
  have pU' : 0 < U' := by positivity
  have pV' : 0 < V' := by positivity
  have hVU : V ≤ r * U := by
    have h1 : V * U' ≤ V' * U := by
      have : V' * U - V * U' = (A ^ 2 - 1) * α * (β' - β) := by rw [hU, hV, hU', hV']; ring
      have : 0 ≤ (A ^ 2 - 1) * α * (β' - β) := mul_nonneg (mul_nonneg (by nlinarith) hα.le) (by linarith)
      linarith
    have h2 : V' * U ≤ r * U' * U := by gcongr
    have : V * U' ≤ r * U * U' := by linarith
    exact le_of_mul_le_mul_right this pU'
  have e1 : A / U ^ 2 - A / U' ^ 2 = A * (β' - β) * (1 / (U ^ 2 * U') + 1 / (U * U' ^ 2)) := by
    have : U' = U + (β' - β) := by rw [hU, hU']; ring
    field_simp
    rw [this]; ring
  have e2 : r ^ 3 / V ^ 2 - r ^ 3 / V' ^ 2 = A * (β' - β) * (r ^ 3 / (V ^ 2 * V') + r ^ 3 / (V * V' ^ 2)) := by
    have : V' = V + A * (β' - β) := by rw [hV, hV']; ring
    field_simp
    rw [this]; ring
  have k1 : 1 / (U ^ 2 * U') ≤ r ^ 3 / (V ^ 2 * V') := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (V ^ 2 * V') ≤ 1 * ((r * U) ^ 2 * (r * U')) := by gcongr
      _ = _ := by ring
  have k2 : 1 / (U * U' ^ 2) ≤ r ^ 3 / (V * V' ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (V * V' ^ 2) ≤ 1 * ((r * U) * (r * U') ^ 2) := by gcongr
      _ = _ := by ring
  have : A * (β' - β) * (1 / (U ^ 2 * U') + 1 / (U * U' ^ 2)) ≤
      A * (β' - β) * (r ^ 3 / (V ^ 2 * V') + r ^ 3 / (V * V' ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add k1 k2) (mul_nonneg hA0.le (by linarith))
  linarith

/-- For a fixed `α` the rate is largest on the ray `V = r U`. -/
private theorem rate_le_ray {r α β : ℝ} (hA : 1 < A) (hr : 1 ≤ r) (hrA : r < A) (hα : 0 < α) (hβ : 0 < β) :
    A / (A * α + β) ^ 2 - r ^ 3 / (α + A * β) ^ 2 ≤
      A / (A * α + (r * A - 1) / (A - r) * α) ^ 2 - r ^ 3 / (α + A * ((r * A - 1) / (A - r) * α)) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hd : 0 < A - r := by linarith
  have hA2 : 0 < A ^ 2 - 1 := by nlinarith
  have e1 : A * α + (r * A - 1) / (A - r) * α = (A ^ 2 - 1) * α / (A - r) := by field_simp; ring
  have e2 : α + A * ((r * A - 1) / (A - r) * α) = r * ((A ^ 2 - 1) * α / (A - r)) := by field_simp; ring
  rw [e1, e2]
  set U := A * α + β with hU
  set V := α + A * β with hV
  have pU : 0 < U := by positivity
  have pV : 0 < V := by positivity
  have hK : (A ^ 2 - 1) * α = A * U - V := by rw [hU, hV]; ring
  have pK : 0 < A * U - V := by rw [← hK]; positivity
  rw [hK]
  have e3 : A / ((A * U - V) / (A - r)) ^ 2 - r ^ 3 / (r * ((A * U - V) / (A - r))) ^ 2 = (A - r) ^ 3 / (A * U - V) ^ 2 := by
    have : r ≠ 0 := by positivity
    field_simp
  rw [e3, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (A - r) ^ 3 * (U ^ 2 * V ^ 2) - (A * V ^ 2 - U ^ 2 * r ^ 3) * (A * U - V) ^ 2 =
      A * (V - r * U) ^ 2 * (V * (A * U - V) + r * U * (A * U - V) + V * U * (A - r)) := by ring
  have h2 : 0 ≤ A * (V - r * U) ^ 2 * (V * (A * U - V) + r * U * (A * U - V) + V * U * (A - r)) := by positivity
  linarith

/-- **The pointwise maximum.** For each `α > 0` and `0 < β ≤ 1` the rate at `(α, β)` is at most `mixDensity A c α`. -/
theorem rate_le_mixDensity (hA : 1 < A) (hc : 1 ≤ c) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    (1 + A) * (A / (A * α + β) ^ 2 - c / (α + A * β) ^ 2) ≤ mixDensity A c α := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) (le_max_right _ _)
  have hr := one_le_mixSlope hc
  have hcube := mixSlope_cube hc
  rw [mixCoord]
  split_ifs with h
  · rcases le_total 1 ((mixSlope c * A - 1) / (A - mixSlope c) * α) with h1 | h1
    · rw [min_eq_left h1]
      have h2 : A - mixSlope c ≤ (mixSlope c * A - 1) * α := by
        rwa [div_mul_eq_mul_div, le_div_iff₀ (by linarith), one_mul] at h1
      have := rate_mono hA (by linarith) hα hβ hβ1 (show α + A * 1 ≤ mixSlope c * (A * α + 1) by linarith)
      rwa [hcube] at this
    · rw [min_eq_right h1]
      have := rate_le_ray hA hr h hα hβ
      rwa [hcube] at this
  · have h1 : α + A * 1 ≤ mixSlope c * (A * α + 1) := by nlinarith [mul_pos (show 0 < A by linarith) hα]
    have := rate_mono hA (by linarith) hα hβ hβ1 h1
    rwa [hcube] at this

/-! ### The potential -/

variable {Ψ : ℝ → ℝ}

/-- One step of the order in the region `V² ≤ c A U²`. -/
private theorem step_low (hA : 1 < A) (hc : 1 ≤ c) (hΨ : ∀ a, 0 < a → HasDerivAt Ψ (mixDensity A c a) a)
    {τ U V X X' Y Y' : ℝ} (_hτ : 0 ≤ τ) (hτ2 : τ ^ 2 = c * A) (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hY' : 0 ≤ Y')
    (h1 : X ≤ A * Y) (h2 : Y ≤ A * X) (h1' : X' ≤ A * Y') (h2' : Y' ≤ A * X') (hU : 0 < U) (hV : 0 < V)
    (hα : V < A * U) (hβ : U < A * V) (hβ1 : A * (V + (Y + Y')) - (U + (X + X')) ≤ A - 1)
    (hl : V ≤ τ * U) (hl' : V + (Y + Y') ≤ τ * (U + (X + X'))) :
    X / (U * (U + (X + X'))) - c * (Y / (V * (V + (Y + Y')))) ≤
      Ψ ((A * (U + (X + X')) - (V + (Y + Y'))) / (A - 1)) - Ψ ((A * U - V) / (A - 1)) := by
  have hA1 : 0 < A - 1 := by linarith
  set f : ℝ → ℝ := fun t => Ψ ((A * (U + t * (X + X')) - (V + t * (Y + Y'))) / (A - 1)) -
    (X * (t / (U * (U + t * (X + X')))) - c * (Y * (t / (V * (V + t * (Y + Y')))))) with hf
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f
      (mixDensity A c ((A * (U + t * (X + X')) - (V + t * (Y + Y'))) / (A - 1)) * ((A * (X + X') - (Y + Y')) / (A - 1)) -
        (X * (1 / (U + t * (X + X')) ^ 2) - c * (Y * (1 / (V + t * (Y + Y')) ^ 2)))) t := by
    have pU : 0 < U + t * (X + X') := by have := mul_nonneg ht.1 (add_nonneg hX hX'); linarith
    have pV : 0 < V + t * (Y + Y') := by have := mul_nonneg ht.1 (add_nonneg hY hY'); linarith
    have pα : 0 < (A * (U + t * (X + X')) - (V + t * (Y + Y'))) / (A - 1) := by
      refine div_pos ?_ hA1
      have : 0 ≤ t * (A * (X + X') - (Y + Y')) := mul_nonneg ht.1 (by linarith)
      nlinarith
    have da : HasDerivAt (fun t : ℝ => (A * (U + t * (X + X')) - (V + t * (Y + Y'))) / (A - 1))
        ((A * (X + X') - (Y + Y')) / (A - 1)) t := by
      have h1 : HasDerivAt (fun t : ℝ => U + t * (X + X')) (X + X') t := by
        simpa using ((hasDerivAt_id t).mul_const (X + X')).const_add U
      have h2 : HasDerivAt (fun t : ℝ => V + t * (Y + Y')) (Y + Y') t := by
        simpa using ((hasDerivAt_id t).mul_const (Y + Y')).const_add V
      exact ((h1.const_mul A).sub h2).div_const _
    have dq (W Z : ℝ) (hW : W ≠ 0) (hZ : W + t * Z ≠ 0) :
        HasDerivAt (fun t : ℝ => t / (W * (W + t * Z))) (1 / (W + t * Z) ^ 2) t := by
      have h1 : HasDerivAt (fun t : ℝ => W * (W + t * Z)) (W * Z) t := by
        simpa using (((hasDerivAt_id t).mul_const Z).const_add W).const_mul W
      refine ((hasDerivAt_id t).fun_div h1 (mul_ne_zero hW hZ)).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    exact ((hΨ _ pα).comp t da).sub (((dq U _ hU.ne' pU.ne').const_mul X).sub
      (((dq V _ hV.ne' pV.ne').const_mul Y).const_mul c))
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    replace ht := interior_subset ht
    have t0 := ht.1
    have t1 := ht.2
    set u := U + t * (X + X') with hu
    set v := V + t * (Y + Y') with hv
    have pu : 0 < u := by have := mul_nonneg t0 (add_nonneg hX hX'); linarith
    have pv : 0 < v := by have := mul_nonneg t0 (add_nonneg hY hY'); linarith
    set α := (A * u - v) / (A - 1) with hαd
    set β := (A * v - u) / (A - 1) with hβd
    have pα : 0 < α := by
      refine div_pos ?_ hA1
      have : 0 ≤ t * (A * (X + X') - (Y + Y')) := mul_nonneg t0 (by linarith)
      rw [hu, hv]; nlinarith
    have pβ : 0 < β := by
      refine div_pos ?_ hA1
      have : 0 ≤ t * (A * (Y + Y') - (X + X')) := mul_nonneg t0 (by linarith)
      rw [hu, hv]; nlinarith
    have hβ1' : β ≤ 1 := by
      rw [hβd, div_le_one hA1]
      have : 0 ≤ (1 - t) * (A * (Y + Y') - (X + X')) := mul_nonneg (by linarith) (by linarith)
      rw [hu, hv]; nlinarith
    have hvu : v ≤ τ * u := by
      have a1 : (1 - t) * V ≤ (1 - t) * (τ * U) := mul_le_mul_of_nonneg_left hl (by linarith)
      have a2 : t * (V + (Y + Y')) ≤ t * (τ * (U + (X + X'))) := mul_le_mul_of_nonneg_left hl' t0
      rw [hu, hv]; nlinarith
    have hv2 : v ^ 2 ≤ c * A * u ^ 2 := by
      calc v ^ 2 ≤ (τ * u) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, hτ2]
    have eu : A * α + β = (1 + A) * u := by rw [hαd, hβd]; field_simp; ring
    have ev : α + A * β = (1 + A) * v := by rw [hαd, hβd]; field_simp; ring
    have hrate := rate_le_mixDensity hA hc pα pβ hβ1'
    rw [eu, ev] at hrate
    set a := (A * X - Y) / (A - 1) with ha
    set b := (A * Y - X) / (A - 1) with hb
    have a0 : 0 ≤ a := div_nonneg (by linarith) hA1.le
    have b0 : 0 ≤ b := div_nonneg (by linarith) hA1.le
    have eX : X = (A * a + b) / (1 + A) := by rw [ha, hb]; field_simp; ring
    have eY : Y = (a + A * b) / (1 + A) := by rw [ha, hb]; field_simp; ring
    have hsplit : X * (1 / u ^ 2) - c * (Y * (1 / v ^ 2)) =
        a * ((1 + A) * (A / ((1 + A) * u) ^ 2 - c / ((1 + A) * v) ^ 2)) + b * (1 / u ^ 2 - c * A / v ^ 2) / (1 + A) := by
      have : 1 + A ≠ 0 := by positivity
      rw [eX, eY]
      field_simp
      ring
    have hneg : 1 / u ^ 2 - c * A / v ^ 2 ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have k1 : b * (1 / u ^ 2 - c * A / v ^ 2) / (1 + A) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos b0 hneg) (by positivity)
    have k2 := mul_le_mul_of_nonneg_left hrate a0
    have k3 : mixDensity A c α * a ≤ mixDensity A c α * ((A * (X + X') - (Y + Y')) / (A - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (mixDensity_nonneg _ _ _)
      rw [ha]
      exact div_le_div_of_nonneg_right (by linarith) hA1.le
    rw [hsplit]
    linarith
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hf, one_mul, zero_mul, add_zero, zero_div, mul_zero, sub_zero] at this
  rw [mul_one_div, mul_one_div] at this
  linarith

/-- The increase of the potential along the boundary `V = τ U`. -/
private theorem boundary_le (hA : 1 < A) (hc : 1 ≤ c) (hΨ : ∀ a, 0 < a → HasDerivAt Ψ (mixDensity A c a) a)
    {τ a₁ a₀ : ℝ} (hτ : 0 < τ) (hτ2 : τ ^ 2 = c * A) (hτA : τ < A) (h1 : 0 < a₁) (h01 : a₁ ≤ a₀)
    (hb : (τ * A - 1) * a₀ ≤ A - τ) :
    (A - τ) ^ 2 / (A * (A - 1)) * (1 / a₁ - 1 / a₀) ≤ Ψ a₀ - Ψ a₁ := by
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hd : 0 < A - τ := by linarith
  have hτ1 : 1 < τ := by nlinarith
  have hτA1 : 0 < τ * A - 1 := by nlinarith
  set K := (A - τ) ^ 2 / (A * (A - 1)) with hK
  have hmono : MonotoneOn (fun a => Ψ a + K * a⁻¹) (Icc a₁ a₀) := by
    have hder (a : ℝ) (ha : a ∈ Icc a₁ a₀) : HasDerivAt (fun a => Ψ a + K * a⁻¹) (mixDensity A c a + K * (-(a ^ 2)⁻¹)) a :=
      (hΨ a (by linarith [ha.1])).add ((hasDerivAt_inv (by linarith [ha.1])).const_mul K)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun a ha => ?_
    replace ha := interior_subset ha
    have pa : 0 < a := by linarith [ha.1]
    set β := (τ * A - 1) * a / (A - τ) with hβ
    have pβ : 0 < β := by positivity
    have hβ1 : β ≤ 1 := by
      rw [hβ, div_le_one hd]
      exact (mul_le_mul_of_nonneg_left ha.2 hτA1.le).trans hb
    have h := rate_le_mixDensity hA hc pa pβ hβ1
    have e1 : A * a + β = (A ^ 2 - 1) * a / (A - τ) := by rw [hβ]; field_simp; ring
    have e2 : a + A * β = τ * ((A ^ 2 - 1) * a / (A - τ)) := by rw [hβ]; field_simp; ring
    have hc' : c = τ ^ 2 / A := by rw [hτ2]; field_simp
    have e3 : (1 + A) * (A / (A * a + β) ^ 2 - c / (a + A * β) ^ 2) = K * (a ^ 2)⁻¹ := by
      have h1 : A ^ 2 - 1 = (A - 1) * (1 + A) := by ring
      have : 1 + A ≠ 0 := by positivity
      rw [e1, e2, hc', hK, h1]
      field_simp
      ring
    rw [e3] at h
    linarith
  have := hmono (left_mem_Icc.2 h01) (right_mem_Icc.2 h01) h01
  simp only [one_div] at this ⊢
  linarith

/-- One step of the order in the region `V² ≥ c A U²`. -/
private theorem step_high (hA : 1 < A) (hc : 1 ≤ c) (hΨ : ∀ a, 0 < a → HasDerivAt Ψ (mixDensity A c a) a)
    {τ U V X X' Y Y' : ℝ} (hτ : 0 < τ) (hτ2 : τ ^ 2 = c * A) (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hY' : 0 ≤ Y')
    (h2 : Y ≤ A * X) (h2' : Y' ≤ A * X') (hU : 0 < U) (hV : 0 < V)
    (hα : V < A * U) (hβ1 : A * (V + (Y + Y')) - (U + (X + X')) ≤ A - 1)
    (hl : τ * U ≤ V) (hl' : τ * (U + (X + X')) ≤ V + (Y + Y')) :
    X / (U * (U + (X + X'))) - c * (Y / (V * (V + (Y + Y')))) ≤
      (Ψ ((A * (U + (X + X')) - (V + (Y + Y'))) / (A - 1)) + (c / (V + (Y + Y')) - 1 / (U + (X + X'))) +
        (A - τ) ^ 2 / (A * (A - 1)) * (1 / ((A * (U + (X + X')) - (V + (Y + Y'))) / (A - 1)))) -
      (Ψ ((A * U - V) / (A - 1)) + (c / V - 1 / U) + (A - τ) ^ 2 / (A * (A - 1)) * (1 / ((A * U - V) / (A - 1)))) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hτA : τ < A := by
    by_contra h
    have : A * U ≤ τ * U := mul_le_mul_of_nonneg_right (not_lt.1 h) hU.le
    linarith
  set U₀ := U + (X + X') with hU₀
  set V₀ := V + (Y + Y') with hV₀
  have pU₀ : 0 < U₀ := by linarith
  have pV₀ : 0 < V₀ := by linarith
  have hb := boundary_le (a₁ := (A * U - V) / (A - 1)) (a₀ := (A * U₀ - V₀) / (A - 1)) hA hc hΨ hτ hτ2 hτA
    (div_pos (by linarith) hA1) (div_le_div_of_nonneg_right (by rw [hU₀, hV₀]; linarith) hA1.le) (by
      rw [mul_div_assoc', div_le_iff₀ hA1]
      have e : (A - τ) * (A * V₀ - U₀) - (τ * A - 1) * (A * U₀ - V₀) = (A ^ 2 - 1) * (V₀ - τ * U₀) := by ring
      have : 0 ≤ (A ^ 2 - 1) * (V₀ - τ * U₀) := mul_nonneg (by nlinarith) (by linarith)
      have : (A - τ) * (A * V₀ - U₀) ≤ (A - τ) * (A - 1) := mul_le_mul_of_nonneg_left hβ1 (by linarith)
      linarith)
  have hgain : X / (U * U₀) - c * (Y / (V * V₀)) ≤ (c / V₀ - 1 / U₀) - (c / V - 1 / U) := by
    have e1 : 1 / U - 1 / U₀ = X / (U * U₀) + X' / (U * U₀) := by
      field_simp
      rw [hU₀]; ring
    have e2 : c / V - c / V₀ = c * (Y / (V * V₀)) + c * (Y' / (V * V₀)) := by
      field_simp
      rw [hV₀]; ring
    have k : c * (Y' / (V * V₀)) ≤ X' / (U * U₀) := by
      have k1 : c * A * (U * U₀) ≤ V * V₀ := by
        calc c * A * (U * U₀) = (τ * U) * (τ * U₀) := by rw [← hτ2]; ring
          _ ≤ V * V₀ := by gcongr
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc c * Y' * (U * U₀) ≤ c * (A * X') * (U * U₀) := by gcongr
        _ = X' * (c * A * (U * U₀)) := by ring
        _ ≤ X' * (V * V₀) := by gcongr
    linarith
  rw [mul_sub] at hb
  linarith

/-- The potential of the state `(U, V)`. -/
private noncomputable def pot (A c τ : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ) : ℝ :=
  if V ≤ τ * U then Ψ ((A * U - V) / (A - 1))
  else Ψ ((A * U - V) / (A - 1)) + (c / V - 1 / U) + (A - τ) ^ 2 / (A * (A - 1)) * (1 / ((A * U - V) / (A - 1)))

/-- The two forms of the potential agree on the boundary. -/
private theorem pot_boundary (hA : 1 < A) {τ U V : ℝ} (_hτ : 0 < τ) (hτ2 : τ ^ 2 = c * A) (hU : 0 < U)
    (h : V = τ * U) (hα : V < A * U) :
    (c / V - 1 / U) + (A - τ) ^ 2 / (A * (A - 1)) * (1 / ((A * U - V) / (A - 1))) = 0 := by
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A - 1 := by linarith
  have hd : 0 < A - τ := by
    rw [h] at hα
    have := lt_of_mul_lt_mul_right hα hU.le
    linarith
  have hc' : c = τ ^ 2 / A := by rw [hτ2]; field_simp
  have e : A * U - V = (A - τ) * U := by rw [h]; ring
  rw [e, h, hc']
  field_simp
  ring

/-- **One step of the order.** The contribution of one score level is at most the increase of the potential. -/
private theorem step_pot (hA : 1 < A) (hc : 1 ≤ c) (hΨ : ∀ a, 0 < a → HasDerivAt Ψ (mixDensity A c a) a)
    {τ U V X X' Y Y' : ℝ} (hτ : 0 < τ) (hτ2 : τ ^ 2 = c * A) (hX : 0 ≤ X) (hX' : 0 ≤ X') (hY : 0 ≤ Y) (hY' : 0 ≤ Y')
    (h1 : X ≤ A * Y) (h2 : Y ≤ A * X) (h1' : X' ≤ A * Y') (h2' : Y' ≤ A * X') (hU : 0 < U) (hV : 0 < V)
    (hα : V < A * U) (hβ : U < A * V) (hβ1 : A * (V + (Y + Y')) - (U + (X + X')) ≤ A - 1) :
    X / (U * (U + (X + X'))) - c * (Y / (V * (V + (Y + Y')))) ≤
      pot A c τ Ψ (U + (X + X')) (V + (Y + Y')) - pot A c τ Ψ U V := by
  have split (l W Z Z' : ℝ) (hl0 : 0 ≤ l) (hW : 0 < W) (hZ : 0 ≤ Z) (hZ' : 0 ≤ Z') :
      Z / (W * (W + (Z + Z'))) = l * Z / (W * (W + (l * Z + l * Z'))) +
        (1 - l) * Z / ((W + (l * Z + l * Z')) * (W + (Z + Z'))) := by
    have : 0 < W + (l * Z + l * Z') := by positivity
    have : 0 < W + (Z + Z') := by positivity
    field_simp
    ring
  have cross (h : (V - τ * U) * (V + (Y + Y') - τ * (U + (X + X'))) < 0) :
      ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ V + (l * Y + l * Y') = τ * (U + (l * X + l * X')) := by
    set g₁ := V - τ * U with hg₁
    set g₀ := V + (Y + Y') - τ * (U + (X + X')) with hg₀
    have hne : g₁ - g₀ ≠ 0 := by
      intro h0
      have : g₁ = g₀ := by linarith
      rw [this] at h
      nlinarith [mul_self_nonneg g₀]
    refine ⟨g₁ / (g₁ - g₀), ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h3 | h3
      · refine div_nonneg_of_nonpos ?_ h3.le
        nlinarith
      · refine div_nonneg ?_ h3.le
        nlinarith
    · rcases lt_or_gt_of_ne hne with h3 | h3
      · rw [div_le_one_of_neg h3]
        nlinarith
      · rw [div_le_one h3]
        nlinarith
    · have e : g₁ - g₀ = τ * (X + X') - (Y + Y') := by rw [hg₁, hg₀]; ring
      have : g₁ / (g₁ - g₀) * (τ * (X + X') - (Y + Y')) = g₁ := by rw [← e]; field_simp
      rw [hg₁] at this ⊢
      linarith
  have hαm (l : ℝ) (hl0 : 0 ≤ l) : V + (l * Y + l * Y') < A * (U + (l * X + l * X')) := by
    have : 0 ≤ l * (A * (X + X') - (Y + Y')) := mul_nonneg hl0 (by linarith)
    linarith
  have hβm (l : ℝ) (hl0 : 0 ≤ l) : U + (l * X + l * X') < A * (V + (l * Y + l * Y')) := by
    have : 0 ≤ l * (A * (Y + Y') - (X + X')) := mul_nonneg hl0 (by linarith)
    linarith
  have hβm1 (l : ℝ) (hl1 : l ≤ 1) : A * (V + (l * Y + l * Y')) - (U + (l * X + l * X')) ≤ A - 1 := by
    have : 0 ≤ (1 - l) * (A * (Y + Y') - (X + X')) := mul_nonneg (by linarith) (by linarith)
    linarith
  have eU (l : ℝ) : U + (l * X + l * X') + ((1 - l) * X + (1 - l) * X') = U + (X + X') := by ring
  have eV (l : ℝ) : V + (l * Y + l * Y') + ((1 - l) * Y + (1 - l) * Y') = V + (Y + Y') := by ring
  have scale {l a b : ℝ} (hl : 0 ≤ l) (h : a ≤ A * b) : l * a ≤ A * (l * b) := by
    calc l * a ≤ l * (A * b) := mul_le_mul_of_nonneg_left h hl
      _ = _ := by ring
  unfold pot
  rcases le_or_gt V (τ * U) with c1 | c1 <;> rcases le_or_gt (V + (Y + Y')) (τ * (U + (X + X'))) with c0 | c0
  · rw [ite_eq_left c1, ite_eq_left c0]
    exact step_low hA hc hΨ hτ.le hτ2 hX hX' hY hY' h1 h2 h1' h2' hU hV hα hβ hβ1 c1 c0
  · rw [ite_eq_left c1, ite_eq_right (not_le.2 c0)]
    rcases eq_or_lt_of_le c1 with c1' | c1'
    · have := step_high hA hc hΨ hτ hτ2 hX hX' hY hY' h2 h2' hU hV hα hβ1 c1'.ge c0.le
      have := pot_boundary hA hτ hτ2 hU c1' hα
      linarith
    obtain ⟨l, l0, l1, hl⟩ := cross (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    have l1' : 0 ≤ 1 - l := by linarith
    have pU : 0 < U + (l * X + l * X') := by positivity
    have pV : 0 < V + (l * Y + l * Y') := by positivity
    have s1 := step_low hA hc hΨ hτ.le hτ2 (mul_nonneg l0 hX) (mul_nonneg l0 hX') (mul_nonneg l0 hY) (mul_nonneg l0 hY')
      (scale l0 h1) (scale l0 h2) (scale l0 h1') (scale l0 h2') hU hV hα hβ (hβm1 l l1) c1 hl.le
    have s2 := step_high hA hc hΨ hτ hτ2 (mul_nonneg l1' hX) (mul_nonneg l1' hX') (mul_nonneg l1' hY) (mul_nonneg l1' hY')
      (scale l1' h2) (scale l1' h2') pU pV (hαm l l0) (by rw [eU, eV]; exact hβ1) hl.ge (by rw [eU, eV]; exact c0.le)
    have s3 := pot_boundary hA hτ hτ2 pU hl (hαm l l0)
    rw [eU, eV] at s2
    rw [split l U X X' l0 hU hX hX', split l V Y Y' l0 hV hY hY']
    linarith
  · rw [ite_eq_right (not_le.2 c1), ite_eq_left c0]
    rcases eq_or_lt_of_le c0 with c0' | c0'
    · have := step_high hA hc hΨ hτ hτ2 hX hX' hY hY' h2 h2' hU hV hα hβ1 c1.le c0'.ge
      have := pot_boundary hA hτ hτ2 (by positivity) c0' (by linarith)
      linarith
    obtain ⟨l, l0, l1, hl⟩ := cross (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    have l1' : 0 ≤ 1 - l := by linarith
    have pU : 0 < U + (l * X + l * X') := by positivity
    have pV : 0 < V + (l * Y + l * Y') := by positivity
    have s1 := step_high hA hc hΨ hτ hτ2 (mul_nonneg l0 hX) (mul_nonneg l0 hX') (mul_nonneg l0 hY) (mul_nonneg l0 hY')
      (scale l0 h2) (scale l0 h2') hU hV hα (hβm1 l l1) c1.le hl.ge
    have s2 := step_low hA hc hΨ hτ.le hτ2 (mul_nonneg l1' hX) (mul_nonneg l1' hX') (mul_nonneg l1' hY) (mul_nonneg l1' hY')
      (scale l1' h1) (scale l1' h2) (scale l1' h1') (scale l1' h2') pU pV (hαm l l0) (hβm l l0)
      (by rw [eU, eV]; exact hβ1) hl.le (by rw [eU, eV]; exact c0)
    have s3 := pot_boundary hA hτ hτ2 pU hl (hαm l l0)
    rw [eU, eV] at s2
    rw [split l U X X' l0 hU hX hX', split l V Y Y' l0 hV hY hY']
    linarith
  · rw [ite_eq_right (not_le.2 c1), ite_eq_right (not_le.2 c0)]
    exact step_high hA hc hΨ hτ hτ2 hX hX' hY hY' h2 h2' hU hV hα hβ1 c1.le c0.le

/-- **The bound for a complete order.** The score levels are `0, …, n - 1`, and a larger level is better. `U v` and `V v` are the
states before the levels `≥ v` are complete, `x, y` are the masses in the event and `x', y'` are the masses outside of it. -/
theorem chain_le (hA : 1 < A) (hc : 1 ≤ c) (hΨ : ∀ a, 0 < a → HasDerivAt Ψ (mixDensity A c a) a)
    {G : ℝ} (hG : 0 < G) (n : ℕ) {x x' y y' U V : ℕ → ℝ} (hx : ∀ v, 0 ≤ x v) (hx' : ∀ v, 0 ≤ x' v) (hy : ∀ v, 0 ≤ y v)
    (hy' : ∀ v, 0 ≤ y' v) (h1 : ∀ v, x v ≤ A * y v) (h2 : ∀ v, y v ≤ A * x v) (h1' : ∀ v, x' v ≤ A * y' v)
    (h2' : ∀ v, y' v ≤ A * x' v) (hU : ∀ v, U v = U (v + 1) + (x v + x' v)) (hV : ∀ v, V v = V (v + 1) + (y v + y' v))
    (hU0 : U 0 = 1) (hV0 : V 0 = 1) (hUn : U n = G) (hVn : V n = G) :
    ∑ v ∈ Finset.range n, (x v / (U (v + 1) * U v) - c * (y v / (V (v + 1) * V v))) ≤ Ψ 1 - Ψ G := by
  have hA1 : 0 < A - 1 := by linarith
  have aU : Antitone U := antitone_nat_of_succ_le fun v => by have := hU v; have := hx v; have := hx' v; linarith
  have aV : Antitone V := antitone_nat_of_succ_le fun v => by have := hV v; have := hy v; have := hy' v; linarith
  have aα : Antitone fun v => A * U v - V v := antitone_nat_of_succ_le fun v => by
    have := h2 v; have := h2' v
    simp only [hU v, hV v]
    linarith
  have aβ : Antitone fun v => A * V v - U v := antitone_nat_of_succ_le fun v => by
    have := h1 v; have := h1' v
    simp only [hU v, hV v]
    linarith
  set τ := √(c * A) with hτ
  have hcA : 1 ≤ c * A := by nlinarith
  have hτ1 : 1 ≤ τ := Real.one_le_sqrt.2 hcA
  have hτ2 : τ ^ 2 = c * A := Real.sq_sqrt (by linarith)
  have hstep : ∀ v ∈ Finset.range n, x v / (U (v + 1) * U v) - c * (y v / (V (v + 1) * V v)) ≤
      pot A c τ Ψ (U v) (V v) - pot A c τ Ψ (U (v + 1)) (V (v + 1)) := by
    intro v hv
    have hvn : v + 1 ≤ n := Finset.mem_range.1 hv
    have k1 : G ≤ U (v + 1) := hUn ▸ aU hvn
    have k2 : G ≤ V (v + 1) := hVn ▸ aV hvn
    have k3 : A * U n - V n ≤ A * U (v + 1) - V (v + 1) := aα hvn
    have k4 : A * V n - U n ≤ A * V (v + 1) - U (v + 1) := aβ hvn
    have k5 : A * V v - U v ≤ A * V 0 - U 0 := aβ (Nat.zero_le v)
    have k6 : 0 < A * G - G := by nlinarith
    rw [hUn, hVn] at k3 k4
    rw [hU0, hV0, hU v, hV v] at k5
    have := step_pot (U := U (v + 1)) (V := V (v + 1)) hA hc hΨ (by linarith) hτ2 (hx v) (hx' v) (hy v) (hy' v) (h1 v) (h2 v) (h1' v) (h2' v)
      (by linarith) (by linarith) (by linarith) (by linarith) (show _ ≤ A - 1 by linarith)
    rwa [← hU v, ← hV v] at this
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  rw [Finset.sum_range_sub' (fun v => pot A c τ Ψ (U v) (V v)), hU0, hV0, hUn, hVn]
  have e1 : pot A c τ Ψ 1 1 = Ψ 1 := by
    rw [pot, ite_eq_left (by linarith)]
    congr 1
    field_simp
  have e2 : pot A c τ Ψ G G = Ψ G := by
    rw [pot, ite_eq_left (by nlinarith)]
    congr 1
    field_simp
  rw [e1, e2]

end Analytic

/-- The number `G = γ + (1 - γ) δ`. -/
noncomputable def leakBase (γ δ : ℝ) : ℝ := γ + (1 - γ) * δ

/-- The exact worst-case profile. The integral has the factor `γ / (1 - γ)`. The first two terms in the bracket, with this factor, give
`δ / G`. -/
noncomputable def tunedDelta (γ A δ c : ℝ) : ℝ :=
  γ / (1 - γ) * (1 / γ - 1 / leakBase γ δ + ∫ α in (leakBase γ δ)..1, mixDensity A c α)

/-! ### Finite output spaces -/

section Finite

variable {ι : Type*} [Fintype ι]

/-- The winning probability of the output `i` for finitely many outputs with the masses `p` and the score `lvl`. -/
noncomputable def winMass (γ : ℝ) (p : ι → ℝ) (lvl : ι → ℕ) (i : ι) : ℝ :=
  γ * p i / ((1 - (1 - γ) * ∑ j with lvl j < lvl i, p j) * (1 - (1 - γ) * ∑ j with lvl j ≤ lvl i, p j))

/-- The state before the levels `≥ v` are complete. -/
private noncomputable def low (γ : ℝ) (p : ι → ℝ) (lvl : ι → ℕ) (v : ℕ) : ℝ := 1 - (1 - γ) * ∑ j with lvl j < v, p j

private theorem winMass_eq (γ : ℝ) (p : ι → ℝ) (lvl : ι → ℕ) (i : ι) :
    winMass γ p lvl i = γ * p i / (low γ p lvl (lvl i) * low γ p lvl (lvl i + 1)) := by
  simp only [winMass, low, Nat.lt_succ_iff]

private theorem low_succ (γ : ℝ) (p : ι → ℝ) (lvl : ι → ℕ) (v : ℕ) :
    low γ p lvl v = low γ p lvl (v + 1) + (1 - γ) * ∑ j with lvl j = v, p j := by
  classical
  have : (Finset.univ.filter fun j => lvl j < v + 1) = (Finset.univ.filter fun j => lvl j < v) ∪ Finset.univ.filter fun j => lvl j = v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [low, low, this, Finset.sum_union]
  · ring
  · exact Finset.disjoint_filter.2 fun j _ h1 h2 => by omega

private theorem low_zero (γ : ℝ) (p : ι → ℝ) (lvl : ι → ℕ) : low γ p lvl 0 = 1 := by simp [low]

private theorem low_top (γ : ℝ) (p : ι → ℝ) {lvl : ι → ℕ} {n : ℕ} (hn : ∀ i, lvl i < n) :
    low γ p lvl n = 1 - (1 - γ) * ∑ j, p j := by
  rw [low, Finset.filter_true_of_mem fun j _ => hn j]

private theorem low_pos {γ : ℝ} (h1 : γ < 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) (lvl : ι → ℕ) (v : ℕ) :
    γ ≤ low γ p lvl v := by
  have : ∑ j with lvl j < v, p j ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hp).trans hs
  rw [low]
  nlinarith

omit [Fintype ι] in
private theorem sum_levels {n : ℕ} {lvl : ι → ℕ} (hn : ∀ i, lvl i < n) (E : Finset ι) (f : ι → ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ E, f i * g (lvl i) = ∑ v ∈ Finset.range n, (∑ i ∈ E with lvl i = v, f i) * g v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := lvl) (t := Finset.range n) fun i _ => Finset.mem_range.2 (hn i)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The total winning mass. -/
private theorem sum_winMass {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1)
    {lvl : ι → ℕ} {n : ℕ} (hn : ∀ i, lvl i < n) :
    ∑ i, winMass γ p lvl i = γ / (1 - γ) * (1 / (1 - (1 - γ) * ∑ i, p i) - 1) := by
  have h1' : 1 - γ ≠ 0 := by linarith
  have e (i : ι) : winMass γ p lvl i = p i * (γ / (low γ p lvl (lvl i) * low γ p lvl (lvl i + 1))) := by
    rw [winMass_eq]; ring
  simp only [e]
  rw [sum_levels hn Finset.univ p fun v => γ / (low γ p lvl v * low γ p lvl (v + 1))]
  have : ∀ v ∈ Finset.range n, (∑ i with lvl i = v, p i) * (γ / (low γ p lvl v * low γ p lvl (v + 1))) =
      γ / (1 - γ) * (1 / low γ p lvl (v + 1) - 1 / low γ p lvl v) := by
    intro v _
    have k1 := (h0.trans_le (low_pos h1 hp hs lvl v)).ne'
    have k2 := (h0.trans_le (low_pos h1 hp hs lvl (v + 1))).ne'
    have k3 := low_succ γ p lvl v
    have : ∑ i with lvl i = v, p i = (low γ p lvl v - low γ p lvl (v + 1)) / (1 - γ) := by
      rw [k3]; field_simp; ring
    rw [this]
    field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_range_sub (fun v => 1 / low γ p lvl v), low_zero, low_top γ p hn]
  norm_num

private theorem winMass_nonneg {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1)
    (lvl : ι → ℕ) (i : ι) : 0 ≤ winMass γ p lvl i := by
  rw [winMass_eq]
  exact div_nonneg (mul_nonneg h0.le (hp i)) (mul_nonneg (h0.le.trans (low_pos h1 hp hs _ _)) (h0.le.trans (low_pos h1 hp hs _ _)))

/-- A smaller law of one run gives a smaller winning mass of each output. -/
private theorem winMass_mono {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {p p' : ι → ℝ} (hp' : ∀ i, 0 ≤ p' i) (hle : ∀ i, p' i ≤ p i)
    (hs : ∑ i, p i ≤ 1) (lvl : ι → ℕ) (i : ι) : winMass γ p' lvl i ≤ winMass γ p lvl i := by
  have hp : ∀ i, 0 ≤ p i := fun i => (hp' i).trans (hle i)
  have k (v : ℕ) : low γ p lvl v ≤ low γ p' lvl v := by
    rw [low, low]
    have : ∑ j with lvl j < v, p' j ≤ ∑ j with lvl j < v, p j := Finset.sum_le_sum fun j _ => hle j
    nlinarith
  have a := h0.trans_le (low_pos h1 hp hs lvl (lvl i))
  have b := h0.trans_le (low_pos h1 hp hs lvl (lvl i + 1))
  rw [winMass_eq, winMass_eq]
  exact div_le_div₀ (mul_nonneg h0.le (hp i)) (mul_le_mul_of_nonneg_left (hle i) h0.le) (mul_pos a b)
    (mul_le_mul (k _) (k _) b.le (a.le.trans (k _)))

/-- The integral of the largest rate is an antiderivative of it on `(0, ∞)`. -/
theorem hasDerivAt_potential {A c : ℝ} (hA : 1 < A) (hc : 1 ≤ c) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x => ∫ α in (1 : ℝ)..x, mixDensity A c α) (mixDensity A c a) a := by
  have hcont := continuousOn_mixDensity hA hc
  have hsub : uIcc 1 a ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min one_pos ha) hx.1
  exact intervalIntegral.integral_hasDerivAt_right (hcont.mono hsub).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi a ha) (hcont.continuousAt (Ioi_mem_nhds ha))

/-- **The bound without leak symbols.** The masses `p, q` have the same total mass `1 - δ` and likelihood ratios in `[1/A, A]`. -/
private theorem pure_bound {γ A δ c : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ)
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, p i ≤ A * q i) (hqp : ∀ i, q i ≤ A * p i)
    (sp : ∑ i, p i = 1 - δ) (sq : ∑ i, q i = 1 - δ) {lvl : ι → ℕ} {n : ℕ} (hn : ∀ i, lvl i < n) (E : Finset ι) :
    ∑ i ∈ E, winMass γ p lvl i - c * ∑ i ∈ E, winMass γ q lvl i ≤
      γ / (1 - γ) * ∫ α in (leakBase γ δ)..1, mixDensity A c α := by
  classical
  have hh : 0 < 1 - γ := by linarith
  have hG : 0 < leakBase γ δ := by rw [leakBase]; positivity
  have hsum (p : ι → ℝ) (v : ℕ) : (1 - γ) * ∑ j with lvl j = v, p j =
      (1 - γ) * (∑ i ∈ E with lvl i = v, p i) + (1 - γ) * ∑ i ∈ Eᶜ with lvl i = v, p i := by
    rw [← mul_add, ← Finset.sum_union (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union, Finset.union_compl]
  have hnn {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (F : Finset ι) (v : ℕ) : 0 ≤ (1 - γ) * ∑ i ∈ F with lvl i = v, p i :=
    mul_nonneg hh.le (Finset.sum_nonneg fun i _ => hp i)
  have hle {p q : ι → ℝ} (hpq : ∀ i, p i ≤ A * q i) (F : Finset ι) (v : ℕ) :
      (1 - γ) * ∑ i ∈ F with lvl i = v, p i ≤ A * ((1 - γ) * ∑ i ∈ F with lvl i = v, q i) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hpq i
  have key := chain_le hA hc (hasDerivAt_potential hA hc) hG n (hnn hp E) (hnn hp Eᶜ) (hnn hq E) (hnn hq Eᶜ)
    (hle hpq E) (hle hqp E) (hle hpq Eᶜ) (hle hqp Eᶜ) (U := low γ p lvl) (V := low γ q lvl)
    (fun v => by rw [low_succ, hsum]) (fun v => by rw [low_succ, hsum]) (low_zero _ _ _) (low_zero _ _ _)
    (by rw [low_top γ p hn, sp, leakBase]; ring) (by rw [low_top γ q hn, sq, leakBase]; ring)
  have hw (p : ι → ℝ) : ∑ i ∈ E, winMass γ p lvl i =
      γ / (1 - γ) * ∑ v ∈ Finset.range n, (1 - γ) * (∑ i ∈ E with lvl i = v, p i) / (low γ p lvl (v + 1) * low γ p lvl v) := by
    have e (i : ι) : winMass γ p lvl i = p i * (γ / (low γ p lvl (lvl i) * low γ p lvl (lvl i + 1))) := by
      rw [winMass_eq]; ring
    simp only [e]
    rw [sum_levels hn E p fun v => γ / (low γ p lvl v * low γ p lvl (v + 1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : γ / (1 - γ) * (1 - γ) = γ := by field_simp
    rw [mul_comm (low γ p lvl v), ← mul_div_assoc (γ / (1 - γ)), ← mul_assoc (γ / (1 - γ)), this]
    ring
  rw [hw p, hw q, mul_left_comm, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg h0.le hh.le)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine key.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_same, zero_sub, ← intervalIntegral.integral_symm]

/-- **The decomposition of a pair.** Two finite laws that satisfy the `(ε, δ)` inequalities in both directions contain two parts of
the mass `1 - δ` with likelihood ratios in `[1/A, A]`. -/
theorem exists_pure_part {A δ : ℝ} (hA : 1 ≤ A) (hδ1 : δ ≤ 1) {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (hpq : ∀ T : Finset ι, ∑ i ∈ T, p i ≤ A * ∑ i ∈ T, q i + δ)
    (hqp : ∀ T : Finset ι, ∑ i ∈ T, q i ≤ A * ∑ i ∈ T, p i + δ) :
    ∃ p' q' : ι → ℝ, (∀ i, 0 ≤ p' i) ∧ (∀ i, 0 ≤ q' i) ∧ (∀ i, p' i ≤ p i) ∧ (∀ i, q' i ≤ q i) ∧
      (∀ i, p' i ≤ A * q' i) ∧ (∀ i, q' i ≤ A * p' i) ∧ ∑ i, p' i = 1 - δ ∧ ∑ i, q' i = 1 - δ := by
  have hA0 : 0 < A := by linarith
  -- one half of the claim, for the larger of the two overlaps
  have main (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
      (hqp : ∀ T : Finset ι, ∑ i ∈ T, q i ≤ A * ∑ i ∈ T, p i + δ)
      (hle : ∑ i, min (q i) (A * p i) ≤ ∑ i, min (p i) (A * q i)) :
      ∃ p' q' : ι → ℝ, (∀ i, 0 ≤ p' i) ∧ (∀ i, 0 ≤ q' i) ∧ (∀ i, p' i ≤ p i) ∧ (∀ i, q' i ≤ q i) ∧
        (∀ i, p' i ≤ A * q' i) ∧ (∀ i, q' i ≤ A * p' i) ∧ ∑ i, p' i = 1 - δ ∧ ∑ i, q' i = 1 - δ := by
    set u : ι → ℝ := fun i => min (p i) (A * q i) with hu
    set v : ι → ℝ := fun i => min (q i) (A * p i) with hv
    have u0 (i : ι) : 0 ≤ u i := le_min (hp i) (mul_nonneg hA0.le (hq i))
    have v0 (i : ι) : 0 ≤ v i := le_min (hq i) (mul_nonneg hA0.le (hp i))
    have hvu (i : ι) : v i / A ≤ u i := by
      rw [div_le_iff₀ hA0]
      refine (le_min ?_ ?_ : v i ≤ min (p i * A) (A * q i * A)).trans (le_of_eq (min_mul_of_nonneg _ _ hA0.le).symm)
      · exact (min_le_right _ _).trans_eq (mul_comm _ _)
      · refine (min_le_left _ _).trans ?_
        nlinarith [hq i, mul_nonneg (hq i) (show 0 ≤ A * A - 1 by nlinarith)]
    have huv (i : ι) : u i ≤ A * v i := by
      refine (le_min ?_ ?_ : u i ≤ min (A * q i) (A * (A * p i))).trans (le_of_eq (mul_min_of_nonneg _ _ hA0.le).symm)
      · exact min_le_right _ _
      · refine (min_le_left _ _).trans ?_
        nlinarith [hp i, mul_nonneg (hp i) (show 0 ≤ A * A - 1 by nlinarith)]
    set S := ∑ i, v i with hS
    have hSδ : 1 - δ ≤ S := by
      classical
      have h := hqp (Finset.univ.filter fun i => A * p i < q i)
      have e : ∑ i, q i - S = ∑ i with A * p i < q i, (q i - A * p i) := by
        rw [hS, ← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hv]
        split_ifs with h
        · rw [min_eq_right h.le]
        · rw [min_eq_left (not_lt.1 h), sub_self]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sq] at e
      linarith
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => v0 i
    -- the convex combination with the total mass `S`
    obtain ⟨w, w0, hwu, hwv, hvw, sw⟩ : ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ u i) ∧ (∀ i, w i ≤ A * v i) ∧
        (∀ i, v i ≤ A * w i) ∧ ∑ i, w i = S := by
      set R := ∑ i, u i with hR
      have hSA : S / A ≤ S := div_le_self hS0 hA
      have sdiv : ∑ i, v i / A = S / A := by rw [hS, Finset.sum_div]
      rcases eq_or_lt_of_le (hSA.trans hle) with h | h
      · refine ⟨u, u0, fun i => le_rfl, huv, fun i => ?_, by rw [← hR]; linarith⟩
        have := hvu i
        rw [div_le_iff₀ hA0] at this
        linarith
      · set t := (S - S / A) / (R - S / A) with ht
        have hd : 0 < R - S / A := by linarith
        have t0 : 0 ≤ t := div_nonneg (by linarith) hd.le
        have t1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
        have hb (i : ι) : v i / A ≤ t * u i + (1 - t) * (v i / A) := by nlinarith [mul_nonneg t0 (sub_nonneg.2 (hvu i))]
        have hb' (i : ι) : t * u i + (1 - t) * (v i / A) ≤ u i := by
          nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 (hvu i))]
        refine ⟨fun i => t * u i + (1 - t) * (v i / A), fun i => (div_nonneg (v0 i) hA0.le).trans (hb i), hb',
          fun i => (hb' i).trans (huv i), fun i => ?_, ?_⟩
        · have := hb i
          rw [div_le_iff₀ hA0] at this
          linarith
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sdiv, ← hR]
          have : t * (R - S / A) = S - S / A := div_mul_cancel₀ _ hd.ne'
          linarith
    -- the scaling to the total mass `1 - δ`
    obtain ⟨k, k0, k1, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ k * S = 1 - δ := by
      rcases eq_or_lt_of_le hS0 with h | h
      · exact ⟨0, le_rfl, zero_le_one, by rw [← h] at hSδ; linarith⟩
      · exact ⟨(1 - δ) / S, div_nonneg (by linarith) h.le, (div_le_one h).2 hSδ, by field_simp⟩
    refine ⟨fun i => k * w i, fun i => k * v i, fun i => mul_nonneg k0 (w0 i), fun i => mul_nonneg k0 (v0 i), fun i => ?_,
      fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
    · exact (mul_le_of_le_one_left (w0 i) k1).trans ((hwu i).trans (min_le_left _ _))
    · exact (mul_le_of_le_one_left (v0 i) k1).trans (min_le_left _ _)
    · calc k * w i ≤ k * (A * v i) := mul_le_mul_of_nonneg_left (hwv i) k0
        _ = _ := by ring
    · calc k * v i ≤ k * (A * w i) := mul_le_mul_of_nonneg_left (hvw i) k0
        _ = _ := by ring
    · rw [← Finset.mul_sum, sw, hk]
    · rw [← Finset.mul_sum, ← hS, hk]
  rcases le_total (∑ i, min (q i) (A * p i)) (∑ i, min (p i) (A * q i)) with h | h
  · exact main p q hp hq sq hqp h
  · obtain ⟨q', p', a1, a2, a3, a4, a5, a6, a7, a8⟩ := main q p hq hp sp hpq h
    exact ⟨p', q', a2, a1, a4, a3, a6, a5, a8, a7⟩

/-- For `ε = 0` the largest rate is zero. -/
theorem mixDensity_one {c : ℝ} (hc : 1 ≤ c) (α : ℝ) : mixDensity 1 c α = 0 := by
  rw [mixDensity, mixCoord, ite_eq_right (not_lt.2 (one_le_mixSlope hc))]
  refine max_eq_left ?_
  have : 1 / (1 * α + 1) ^ 2 - c / (α + 1 * 1) ^ 2 = (1 - c) / (α + 1) ^ 2 := by ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

/-- **The upper bound for finitely many outputs.** -/
theorem finite_bound {γ A δ c : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (hpq : ∀ T : Finset ι, ∑ i ∈ T, p i ≤ A * ∑ i ∈ T, q i + δ)
    (hqp : ∀ T : Finset ι, ∑ i ∈ T, q i ≤ A * ∑ i ∈ T, p i + δ) (lvl : ι → ℕ) (E : Finset ι) :
    ∑ i ∈ E, winMass γ p lvl i - c * ∑ i ∈ E, winMass γ q lvl i ≤ tunedDelta γ A δ c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, lvl i < n :=
    ⟨Finset.univ.sup lvl + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (f := lvl) (Finset.mem_univ i))⟩
  obtain ⟨p', q', p0, q0, pp, qq, pq, qp, sp', sq'⟩ := exists_pure_part hA hδ1 hp hq sp sq hpq hqp
  have hG : leakBase γ δ = 1 - (1 - γ) * (1 - δ) := by rw [leakBase]; ring
  have k1 : ∑ i ∈ E, winMass γ p' lvl i - c * ∑ i ∈ E, winMass γ q' lvl i ≤
      γ / (1 - γ) * ∫ α in (leakBase γ δ)..1, mixDensity A c α := by
    rcases eq_or_lt_of_le hA with rfl | hA
    · have : p' = q' := funext fun i => le_antisymm (by simpa using pq i) (by simpa using qp i)
      simp only [mixDensity_one hc, intervalIntegral.integral_zero, mul_zero, this]
      have : 0 ≤ ∑ i ∈ E, winMass γ q' lvl i := Finset.sum_nonneg fun i _ => winMass_nonneg h0 h1 q0 (by linarith) lvl i
      nlinarith
    · exact pure_bound h0 h1 hA hc hδ p0 q0 pq qp sp' sq' hn E
  have k2 : ∑ i ∈ E, winMass γ q' lvl i ≤ ∑ i ∈ E, winMass γ q lvl i :=
    Finset.sum_le_sum fun i _ => winMass_mono h0 h1 q0 qq sq.le lvl i
  have k3 : ∑ i ∈ E, winMass γ p lvl i ≤ ∑ i ∈ E, winMass γ p' lvl i + (∑ i, winMass γ p lvl i - ∑ i, winMass γ p' lvl i) := by
    have := Finset.sum_le_univ_sum_of_nonneg (s := E) (f := fun i => winMass γ p lvl i - winMass γ p' lvl i)
      fun i => sub_nonneg.2 (winMass_mono h0 h1 p0 pp sp.le lvl i)
    simp only [Finset.sum_sub_distrib] at this
    linarith
  rw [sum_winMass h0 h1 hp sp.le hn, sum_winMass h0 h1 p0 (by linarith) hn, sp, sp', ← hG] at k3
  have e : 1 - (1 - γ) * 1 = γ := by ring
  rw [e] at k3
  have k4 : c * ∑ i ∈ E, winMass γ q' lvl i ≤ c * ∑ i ∈ E, winMass γ q lvl i := mul_le_mul_of_nonneg_left k2 (by linarith)
  rw [tunedDelta, mul_add]
  have : γ / (1 - γ) * (1 / γ - 1) - γ / (1 - γ) * (1 / leakBase γ δ - 1) = γ / (1 - γ) * (1 / γ - 1 / leakBase γ δ) := by ring
  linarith

end Finite

/-! ### General output spaces -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem winDensity_bounds {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (s : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (y : Ω) :
    0 ≤ winDensity γ s P y ∧ winDensity γ s P y ≤ 1 / γ := by
  have hd (S : Set Ω) : γ ≤ 1 - (1 - γ) * P.real S := by
    have : P.real S ≤ 1 := measureReal_le_one
    nlinarith
  have a := hd {x | s x < s y}
  have b := hd {x | s x ≤ s y}
  rw [winDensity]
  refine ⟨div_nonneg h0.le (mul_nonneg (h0.le.trans a) (h0.le.trans b)), ?_⟩
  rw [div_le_div_iff₀ (mul_pos (h0.trans_le a) (h0.trans_le b)) h0]
  nlinarith [mul_le_mul a b h0.le (h0.le.trans a)]

private theorem integrable_winDensity {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω)
    [IsProbabilityMeasure P] : Integrable (winDensity γ s P) P :=
  Integrable.of_bound (measurable_winDensity γ hs P).aestronglyMeasurable (1 / γ) (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (winDensity_bounds h0 h1 s P y).1]
    exact (winDensity_bounds h0 h1 s P y).2)

/-- The probability of an event for the released output. -/
theorem bestOfK_real {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) : (bestOfK γ s P).real E = ∫ y in E, winDensity γ s P y ∂P := by
  rw [Measure.real, bestOfK_eq h0 h1 hs P, withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_winDensity h0 h1 hs P).integrableOn
      (ae_of_all _ fun y => (winDensity_bounds h0 h1 s P y).1),
    ENNReal.toReal_ofReal (integral_nonneg fun y => (winDensity_bounds h0 h1 s P y).1)]

private theorem measurableSet_cell {n : ℕ} {t : Ω → ℕ} (ht : Measurable t) {E : Set Ω} (hE : MeasurableSet E)
    (i : Fin (n + 1) × Bool) : MeasurableSet {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)} := by
  obtain ⟨v, b⟩ := i
  have hv := ht (measurableSet_singleton (v : ℕ))
  cases b
  · have e : {y | t y = (v : ℕ) ∧ (y ∈ E ↔ false = true)} = t ⁻¹' {(v : ℕ)} ∩ Eᶜ := by ext; simp
    rw [e]
    exact hv.inter hE.compl
  · have e : {y | t y = (v : ℕ) ∧ (y ∈ E ↔ true = true)} = t ⁻¹' {(v : ℕ)} ∩ E := by ext; simp
    rw [e]
    exact hv.inter hE

open scoped Classical in
private theorem level_integral (γ : ℝ) {n : ℕ} {t : Ω → ℕ} (ht : Measurable t) (htn : ∀ y, t y ≤ n)
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    ∫ y in E, winDensity γ (fun y => (t y : ℝ)) P y ∂P =
      ∑ i : Fin (n + 1) × Bool with i.2 = true,
        winMass γ (fun i : Fin (n + 1) × Bool => P.real {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)}) (fun i => i.1) i := by
  set p : Fin (n + 1) × Bool → ℝ := fun i => P.real {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)} with hp
  set T : Ω → Fin (n + 1) × Bool := fun y => (⟨t y, Nat.lt_succ_of_le (htn y)⟩, decide (y ∈ E)) with hT
  have hms := measurableSet_cell (n := n) ht hE
  have hpre (i : Fin (n + 1) × Bool) : T ⁻¹' {i} = {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)} := by
    ext y
    obtain ⟨v, b⟩ := i
    simp only [hT, mem_preimage, mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff, mem_ofPred_eq]
    cases b <;> simp
  have hTm : Measurable T := measurable_to_countable' fun i => by rw [hpre]; exact hms i
  have hPT (F : Finset (Fin (n + 1) × Bool)) : ∑ i ∈ F, p i = P.real (T ⁻¹' F) := by
    rw [← map_measureReal_apply hTm F.measurableSet, ← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun i _ => by rw [map_measureReal_apply hTm (measurableSet_singleton i), hpre]
  set g : Fin (n + 1) × Bool → ℝ := fun i => if i.2 = true then
    γ / ((1 - (1 - γ) * ∑ j : Fin (n + 1) × Bool with (j.1 : ℕ) < i.1, p j) *
      (1 - (1 - γ) * ∑ j : Fin (n + 1) × Bool with (j.1 : ℕ) ≤ i.1, p j)) else 0 with hg
  have hD (y : Ω) : E.indicator (winDensity γ (fun y => (t y : ℝ)) P) y = g (T y) := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, hg]
      simp only [hT, hy, decide_true, ite_true, winDensity, hPT]
      congr 5 <;> · ext x; simp
    · rw [indicator_of_notMem hy, hg]
      simp [hT, hy]
  have : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hTm.aemeasurable).2 inferInstance
  rw [← integral_indicator hE, integral_congr_ae (ae_of_all _ hD),
    ← integral_map hTm.aemeasurable (measurable_of_countable g).aestronglyMeasurable, integral_fintype Integrable.of_finite,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_measureReal_apply hTm (measurableSet_singleton i), hpre, smul_eq_mul]
  simp only [hg]
  split_ifs with h
  · rw [winMass]; ring
  · rw [mul_zero]

variable {γ A δ c : ℝ} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The bound for a score with finitely many levels. -/
private theorem level_bound (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hPQ : ∀ S, MeasurableSet S → P.real S ≤ A * Q.real S + δ) (hQP : ∀ S, MeasurableSet S → Q.real S ≤ A * P.real S + δ)
    {n : ℕ} {t : Ω → ℕ} (ht : Measurable t) (htn : ∀ y, t y ≤ n) {E : Set Ω} (hE : MeasurableSet E) :
    ∫ y in E, winDensity γ (fun y => (t y : ℝ)) P y ∂P - c * ∫ y in E, winDensity γ (fun y => (t y : ℝ)) Q y ∂Q ≤
      tunedDelta γ A δ c := by
  classical
  have hms := measurableSet_cell (n := n) ht hE
  have hdis : Pairwise (Function.onFun Disjoint fun i : Fin (n + 1) × Bool => {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun y h1 h2 => hij (Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) ?_)
    exact Bool.eq_iff_iff.2 (h1.2.symm.trans h2.2)
  have hsum (R : Measure Ω) [IsProbabilityMeasure R] (F : Finset (Fin (n + 1) × Bool)) :
      ∑ i ∈ F, R.real {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)} = R.real (⋃ i ∈ F, {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)}) :=
    (measureReal_biUnion_finset (hdis.set_pairwise _) fun i _ => hms i).symm
  have hone (R : Measure Ω) [IsProbabilityMeasure R] :
      ∑ i : Fin (n + 1) × Bool, R.real {y | t y = i.1 ∧ (y ∈ E ↔ i.2 = true)} = 1 := by
    rw [hsum R]
    convert probReal_univ (μ := R)
    refine eq_univ_of_forall fun y => ?_
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨(⟨t y, Nat.lt_succ_of_le (htn y)⟩, decide (y ∈ E)), rfl, by simp⟩
  rw [level_integral γ ht htn P hE, level_integral γ ht htn Q hE]
  refine finite_bound h0 h1 hA hc hδ hδ1 (fun i => measureReal_nonneg) (fun i => measureReal_nonneg) (hone P) (hone Q)
    (fun F => ?_) (fun F => ?_) _ _
  · rw [hsum P, hsum Q]
    exact hPQ _ (Finset.measurableSet_biUnion _ fun i _ => hms i)
  · rw [hsum P, hsum Q]
    exact hQP _ (Finset.measurableSet_biUnion _ fun i _ => hms i)

/-- The levels of the score, with `m` levels. -/
private noncomputable def level (s : Ω → ℝ) (m : ℕ) (y : Ω) : ℕ := ⌊(m : ℝ) * Real.sigmoid (s y)⌋₊

omit [MeasurableSpace Ω] in
private theorem level_lt (s : Ω → ℝ) (x y : Ω) : ∀ᶠ m : ℕ in atTop, level s m x < level s m y ↔ s x < s y := by
  by_cases h : s x < s y
  · have hd : 0 < Real.sigmoid (s y) - Real.sigmoid (s x) := sub_pos.2 (Real.sigmoid_lt h)
    obtain ⟨M, hM⟩ := exists_nat_ge (1 / (Real.sigmoid (s y) - Real.sigmoid (s x)))
    filter_upwards [eventually_ge_atTop M] with m hm
    refine iff_of_true ?_ h
    have h1 : 1 ≤ (m : ℝ) * (Real.sigmoid (s y) - Real.sigmoid (s x)) := by
      rw [← div_le_iff₀ hd]
      exact hM.trans (Nat.cast_le.2 hm)
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Real.sigmoid_nonneg (s x)) : 0 ≤ (m : ℝ) * Real.sigmoid (s x))
    rw [Nat.cast_succ]
    change (level s m x : ℝ) ≤ _ at h2
    linarith
  · refine Eventually.of_forall fun m => iff_of_false (not_lt.2 ?_) h
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (Real.sigmoid_le (not_lt.1 h)) (Nat.cast_nonneg m))

private theorem measurable_level {s : Ω → ℝ} (hs : Measurable s) (m : ℕ) : Measurable (level s m) :=
  Nat.measurable_floor.comp ((Real.sigmoid_monotone.measurable.comp hs).const_mul _)

private theorem tendsto_level (h0 : 0 < γ) (h1 : γ < 1) {s : Ω → ℝ} (hs : Measurable s) (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Set Ω) :
    Tendsto (fun m => ∫ y in E, winDensity γ (fun y => (level s m y : ℝ)) P y ∂P) atTop (𝓝 (∫ y in E, winDensity γ s P y ∂P)) := by
  have hm (m : ℕ) : Measurable fun y => (level s m y : ℝ) := measurable_from_top.comp (measurable_level hs m)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 / γ)
    (fun m => (measurable_winDensity γ (hm m) P).aestronglyMeasurable) (integrable_const _)
    (fun m => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [Real.norm_of_nonneg (winDensity_bounds h0 h1 _ P y).1]
    exact (winDensity_bounds h0 h1 _ P y).2
  · have a : Tendsto (fun m => P.real {x | (level s m x : ℝ) < level s m y}) atTop (𝓝 (P.real {x | s x < s y})) := by
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P (fun m => measurableSet_lt (hm m) measurable_const) fun x => ?_)
      simpa using level_lt s x y
    have b : Tendsto (fun m => P.real {x | (level s m x : ℝ) ≤ level s m y}) atTop (𝓝 (P.real {x | s x ≤ s y})) := by
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop P (fun m => measurableSet_le (hm m) measurable_const) fun x => ?_)
      filter_upwards [level_lt s y x] with m hx
      simpa using not_congr hx
    have hd (S : Set Ω) : 0 < 1 - (1 - γ) * P.real S := by
      have : P.real S ≤ 1 := measureReal_le_one
      nlinarith
    exact tendsto_const_nhds.div (((a.const_mul _).const_sub 1).mul ((b.const_mul _).const_sub 1)) (mul_pos (hd _) (hd _)).ne'

/-- The upper bound, in terms of real numbers. -/
theorem bestOfK_bound_real (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hPQ : ∀ S, MeasurableSet S → P.real S ≤ A * Q.real S + δ) (hQP : ∀ S, MeasurableSet S → Q.real S ≤ A * P.real S + δ)
    {s : Ω → ℝ} (hs : Measurable s) {E : Set Ω} (hE : MeasurableSet E) :
    (bestOfK γ s P).real E - c * (bestOfK γ s Q).real E ≤ tunedDelta γ A δ c := by
  rw [bestOfK_real h0 h1 hs P hE, bestOfK_real h0 h1 hs Q hE]
  refine le_of_tendsto' ((tendsto_level h0 h1 hs P E).sub ((tendsto_level h0 h1 hs Q E).const_mul c)) fun m => ?_
  refine level_bound h0 h1 hA hc hδ hδ1 hPQ hQP (n := m) (measurable_level hs m) (fun y => ?_) hE
  refine Nat.floor_le_of_le ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg m) (Real.sigmoid_le_one _)

omit [IsProbabilityMeasure P] in
private theorem indist_real {ε : ℝ} (hδ : 0 ≤ δ) (h : Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P) (S : Set Ω)
    (hS : MeasurableSet S) : P.real S ≤ Real.exp ε * Q.real S + δ := by
  have := h hS
  rw [Curve.approx_apply] at this
  have := ENNReal.toReal_mono (by finiteness) this
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ] at this
  exact this

/-- **The upper bound.** -/
theorem bestOfK_le_tunedDelta {ε ε' : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : SymIndist (Curve.approx ε (ENNReal.ofReal δ)) P Q) {s : Ω → ℝ} (hs : Measurable s) {E : Set Ω} (hE : MeasurableSet E) :
    (bestOfK γ s P).real E - Real.exp ε' * (bestOfK γ s Q).real E ≤ tunedDelta γ (Real.exp ε) δ (Real.exp ε') :=
  bestOfK_bound_real h0 h1 (Real.one_le_exp hε) (Real.one_le_exp hε') hδ hδ1 (indist_real hδ h.2) (indist_real hδ h.1) hs hE

end General

/-! ### The closed form -/

/-- The end of the mixed score group in the coordinate `α`. -/
noncomputable def mixEnd (A c G : ℝ) : ℝ := max G ((A - mixSlope c) / (mixSlope c * A - 1))

/-- The end of the accepted outputs in the coordinate `α`. -/
noncomputable def acceptEnd (A c G : ℝ) : ℝ := max (mixEnd A c G) (min 1 ((A - √(c / A)) / (√(c / A) * A - 1)))

section Closed

variable {A c G : ℝ}

private theorem mixEnd_le (hA : 1 < A) (hc : 1 ≤ c) (hG1 : G ≤ 1) : mixEnd A c G ≤ 1 := by
  have hr := one_le_mixSlope hc
  refine max_le hG1 ((div_le_one (by nlinarith)).2 (by nlinarith))

private theorem accept_facts (hA : 1 < A) (hc : 1 ≤ c) :
    0 < √(c / A) ∧ √(c / A) ^ 2 * A = c ∧ 0 < √(c / A) * A - 1 := by
  have hA0 : 0 < A := by linarith
  have h1 : 0 < √(c / A) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(c / A) ^ 2 * A = c := by rw [Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨h1, h2, ?_⟩
  by_contra h
  have h3 : (√(c / A) * A) ^ 2 ≤ 1 := by
    have : 0 ≤ √(c / A) * A := by positivity
    nlinarith
  have h4 : (√(c / A) * A) ^ 2 = c * A := by
    calc (√(c / A) * A) ^ 2 = √(c / A) ^ 2 * A * A := by ring
      _ = c * A := by rw [h2]
  nlinarith

/-- The value of the density on the mixed group. -/
private theorem mixDensity_ray (hA : 1 < A) (hc : 1 ≤ c) (hrA : mixSlope c < A) {α : ℝ} (hα : 0 < α)
    (h : α ≤ (A - mixSlope c) / (mixSlope c * A - 1)) :
    mixDensity A c α = (1 + A) * (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / α ^ 2) := by
  have hr := one_le_mixSlope hc
  have hd : 0 < A - mixSlope c := by linarith
  have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
  have hA2 : 0 < A ^ 2 - 1 := by nlinarith
  have h1 : (mixSlope c * A - 1) / (A - mixSlope c) * α ≤ 1 := by
    rw [le_div_iff₀ hrA1] at h
    rw [div_mul_eq_mul_div, div_le_one hd]
    linarith
  rw [mixDensity, mixCoord, ite_eq_left hrA, min_eq_right h1]
  have e1 : A * α + (mixSlope c * A - 1) / (A - mixSlope c) * α = (A ^ 2 - 1) * α / (A - mixSlope c) := by field_simp; ring
  have e2 : α + A * ((mixSlope c * A - 1) / (A - mixSlope c) * α) = mixSlope c * ((A ^ 2 - 1) * α / (A - mixSlope c)) := by
    field_simp; ring
  have e3 : (1 + A) * (A / ((A ^ 2 - 1) * α / (A - mixSlope c)) ^ 2 -
      c / (mixSlope c * ((A ^ 2 - 1) * α / (A - mixSlope c))) ^ 2) =
      (1 + A) * (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / α ^ 2) := by
    have : mixSlope c ≠ 0 := by positivity
    nth_rewrite 2 [← mixSlope_cube hc]
    field_simp
  rw [e1, e2, e3]
  exact max_eq_right (by positivity)

/-- The value of the density after the mixed group. -/
private theorem mixDensity_block (hA : 1 < A) (hc : 1 ≤ c) {α : ℝ} (h : (A - mixSlope c) / (mixSlope c * A - 1) ≤ α) :
    mixDensity A c α = max 0 ((1 + A) * (A / (A * α + 1) ^ 2 - c / (α + A) ^ 2)) := by
  have hr := one_le_mixSlope hc
  have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
  have : mixCoord A c α = 1 := by
    rw [mixCoord]
    split_ifs with h1
    · refine min_eq_left ?_
      rw [div_le_iff₀ hrA1] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    · rfl
  rw [mixDensity, this, mul_one]

private theorem block_sign (hA : 1 < A) (hc : 1 ≤ c) {α : ℝ} (hα : 0 < α) :
    (α ≤ (A - √(c / A)) / (√(c / A) * A - 1) → 0 ≤ A / (A * α + 1) ^ 2 - c / (α + A) ^ 2) ∧
      ((A - √(c / A)) / (√(c / A) * A - 1) ≤ α → A / (A * α + 1) ^ 2 - c / (α + A) ^ 2 ≤ 0) := by
  obtain ⟨s0, s2, s1⟩ := accept_facts hA hc
  set s := √(c / A)
  have hA0 : 0 < A := by linarith
  have pU : 0 < A * α + 1 := by positivity
  have pV : 0 < α + A := by positivity
  constructor <;> intro h
  · rw [le_div_iff₀ s1] at h
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity), ← s2]
    have : s * (A * α + 1) ≤ α + A := by linarith
    calc s ^ 2 * A * (A * α + 1) ^ 2 = A * (s * (A * α + 1)) ^ 2 := by ring
      _ ≤ A * (α + A) ^ 2 := by gcongr
  · rw [div_le_iff₀ s1] at h
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity), ← s2]
    have : α + A ≤ s * (A * α + 1) := by linarith
    calc A * (α + A) ^ 2 ≤ A * (s * (A * α + 1)) ^ 2 := by gcongr
      _ = _ := by ring

/-- **The integral of the density.** The three parts are the mixed group, the accepted part after it, and the rejected part. -/
theorem integral_mixDensity (hA : 1 < A) (hc : 1 ≤ c) (hG : 0 < G) (hG1 : G ≤ 1) :
    ∫ α in G..1, mixDensity A c α =
      (1 + A) * (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / G - 1 / mixEnd A c G) +
      (1 + A) * (1 / (A * mixEnd A c G + 1) - 1 / (A * acceptEnd A c G + 1) -
        c * (1 / (mixEnd A c G + A) - 1 / (acceptEnd A c G + A))) := by
  have hA0 : 0 < A := by linarith
  have hr := one_le_mixSlope hc
  have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
  set a₁ := mixEnd A c G with ha₁
  set a₂ := acceptEnd A c G with ha₂
  have h1 : G ≤ a₁ := le_max_left _ _
  have h11 : a₁ ≤ 1 := mixEnd_le hA hc hG1
  have h2 : a₁ ≤ a₂ := le_max_left _ _
  have h21 : a₂ ≤ 1 := max_le h11 (min_le_left _ _)
  have hr1 : (A - mixSlope c) / (mixSlope c * A - 1) ≤ a₁ := le_max_right _ _
  have hcont := continuousOn_mixDensity hA hc
  have hint {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable (mixDensity A c) volume x y :=
    (hcont.mono fun z hz => lt_of_lt_of_le (lt_min hx hy) hz.1).intervalIntegrable
  have p1 : 0 < a₁ := hG.trans_le h1
  have p2 : 0 < a₂ := p1.trans_le h2
  have i1 : ∫ α in G..a₁, mixDensity A c α = (1 + A) * (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / G - 1 / a₁) := by
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, intervalIntegral.integral_same, sub_self, mul_zero]
    · have e : a₁ = (A - mixSlope c) / (mixSlope c * A - 1) := by
        rcases max_choice G ((A - mixSlope c) / (mixSlope c * A - 1)) with h' | h'
        · exact absurd h' h.ne'
        · exact h'
      have hrA : mixSlope c < A := by
        by_contra h'
        have : (A - mixSlope c) / (mixSlope c * A - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hrA1.le
        linarith
      set C := (1 + A) * (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun α => C * -(α⁻¹)) (fun α hα => ?_) (hint hG p1)]
      · simp only [one_div]; ring
      · rw [uIcc_of_le h1] at hα
        have pα : 0 < α := hG.trans_le hα.1
        rw [mixDensity_ray hA hc hrA pα (hα.2.trans e.le)]
        refine ((hasDerivAt_inv pα.ne').neg.const_mul C).congr_deriv ?_
        rw [neg_neg, one_div]
  have i2 : ∫ α in a₁..a₂, mixDensity A c α = (1 + A) * (1 / (A * a₁ + 1) - 1 / (A * a₂ + 1) - c * (1 / (a₁ + A) - 1 / (a₂ + A))) := by
    rcases eq_or_lt_of_le h2 with h | h
    · rw [← h, intervalIntegral.integral_same]; ring
    · have e : a₂ ≤ (A - √(c / A)) / (√(c / A) * A - 1) := by
        rcases max_choice a₁ (min 1 ((A - √(c / A)) / (√(c / A) * A - 1))) with h' | h'
        · exact absurd h' h.ne'
        · exact (show a₂ = _ from h').trans_le (min_le_right _ _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun α => (1 + A) * (-(A * α + 1)⁻¹ - c * -(α + A)⁻¹)) (fun α hα => ?_) (hint p1 p2)]
      · simp only [one_div]; ring
      · rw [uIcc_of_le h2] at hα
        have pα : 0 < α := p1.trans_le hα.1
        rw [mixDensity_block hA hc (hr1.trans hα.1),
          max_eq_right (mul_nonneg (by linarith) ((block_sign hA hc pα).1 (hα.2.trans e)))]
        have d1 : HasDerivAt (fun α : ℝ => A * α + 1) A α := by simpa using ((hasDerivAt_id α).const_mul A).add_const 1
        have d2 : HasDerivAt (fun α : ℝ => α + A) 1 α := (hasDerivAt_id α).add_const A
        refine (((d1.fun_inv (by positivity)).neg.sub ((d2.fun_inv (by positivity)).neg.const_mul c)).const_mul (1 + A)).congr_deriv ?_
        ring
  have i3 : ∫ α in a₂..1, mixDensity A c α = 0 := by
    rcases eq_or_lt_of_le h21 with h | h
    · rw [h, intervalIntegral.integral_same]
    have h3 : (A - √(c / A)) / (√(c / A) * A - 1) ≤ a₂ := by
      have h4 : min 1 ((A - √(c / A)) / (√(c / A) * A - 1)) ≤ a₂ := le_max_right _ _
      rcases min_le_iff.1 h4 with h5 | h5
      · linarith
      · exact h5
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun α hα => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le h21] at hα
    change mixDensity A c α = 0
    rw [mixDensity_block hA hc (hr1.trans (h2.trans hα.1))]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) ((block_sign hA hc (p2.trans_le hα.1)).2 (h3.trans hα.1)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hG p1) (hint p1 one_pos),
    ← intervalIntegral.integral_add_adjacent_intervals (hint p1 p2) (hint p2 one_pos), i1, i2, i3, add_zero]

/-- The contribution of the runs with a leak symbol. -/
theorem leak_term {γ δ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hδ : 0 ≤ δ) :
    γ / (1 - γ) * (1 / γ - 1 / leakBase γ δ) = δ / leakBase γ δ := by
  have hh : 0 < 1 - γ := by linarith
  have hG : 0 < leakBase γ δ := by rw [leakBase]; positivity
  have hh' : 1 - γ ≠ 0 := hh.ne'
  field_simp
  rw [leakBase]; ring

/-- **The closed form of the profile.** -/
theorem tunedDelta_eq {γ δ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    tunedDelta γ A δ c = δ / leakBase γ δ + γ / (1 - γ) * (1 + A) *
      ((A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / leakBase γ δ - 1 / mixEnd A c (leakBase γ δ)) +
        (1 / (A * mixEnd A c (leakBase γ δ) + 1) - 1 / (A * acceptEnd A c (leakBase γ δ) + 1) -
          c * (1 / (mixEnd A c (leakBase γ δ) + A) - 1 / (acceptEnd A c (leakBase γ δ) + A)))) := by
  have hG : 0 < leakBase γ δ := by rw [leakBase]; have : 0 < 1 - γ := by linarith
                                   positivity
  have hG1 : leakBase γ δ ≤ 1 := by rw [leakBase]; nlinarith
  rw [tunedDelta, integral_mixDensity hA hc hG hG1]
  rw [← leak_term h0 h1 hδ]
  ring

end Closed

/-! ### Finite witnesses -/

section Witness

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The law on a finite set with the point masses `p`. -/
noncomputable def massLaw (p : ι → ℝ) : Measure ι := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- The probability of a finite set. -/
theorem massLaw_real {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (F : Finset ι) : (massLaw p).real F = ∑ i ∈ F, p i := by
  classical
  rw [massLaw, Measure.real, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum (fun i _ => by
    rw [Measure.smul_apply, smul_eq_mul]; finiteness), ← Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by simp [hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [hi, ENNReal.toReal_ofReal (hp i)]

/-- Nonnegative masses with the sum `1` give a probability law. -/
theorem isProbabilityMeasure_massLaw {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (massLaw p) := by
  have h := massLaw_real hp Finset.univ
  rw [h1, Finset.coe_univ, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩

/-- The `(ε, δ)` inequality from the inequality for real numbers. -/
theorem indist_of_real {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hδ : 0 ≤ δ) {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ S, MeasurableSet S → Q.real S ≤ Real.exp ε * P.real S + δ) : Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q := by
  intro S hS
  rw [Curve.approx_apply, ← ofReal_measureReal (measure_ne_top Q _), ← ofReal_measureReal (measure_ne_top P _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) hδ]
  exact ENNReal.ofReal_le_ofReal (h S hS)

/-- A pointwise condition for the `(ε, δ)` inequality of two finite laws. `d` is the additional mass of each output. -/
theorem massLaw_indist {ε δ : ℝ} {p q d : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (hd : ∀ i, 0 ≤ d i) (sd : ∑ i, d i ≤ δ) (h : ∀ i, q i ≤ Real.exp ε * p i + d i) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (massLaw p) (massLaw q) := by
  classical
  have := isProbabilityMeasure_massLaw hp sp
  have := isProbabilityMeasure_massLaw hq sq
  have hδ : 0 ≤ δ := (Finset.sum_nonneg fun i _ => hd i).trans sd
  refine indist_of_real hδ fun S _ => ?_
  obtain ⟨F, rfl⟩ : ∃ F : Finset ι, (F : Set ι) = S := ⟨S.toFinite.toFinset, by simp⟩
  rw [massLaw_real hp, massLaw_real hq, Finset.mul_sum]
  calc ∑ i ∈ F, q i ≤ ∑ i ∈ F, (Real.exp ε * p i + d i) := Finset.sum_le_sum fun i _ => h i
    _ = ∑ i ∈ F, Real.exp ε * p i + ∑ i ∈ F, d i := Finset.sum_add_distrib
    _ ≤ _ := by gcongr; exact (Finset.sum_le_univ_sum_of_nonneg hd).trans sd

/-- The released output for finitely many outputs with integer scores. -/
theorem bestOfK_massLaw {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (lvl : ι → ℕ)
    (F : Finset ι) : (bestOfK γ (fun i => (lvl i : ℝ)) (massLaw p)).real F = ∑ i ∈ F, winMass γ p lvl i := by
  classical
  have := isProbabilityMeasure_massLaw hp sp
  rw [bestOfK_real h0 h1 (measurable_of_finite _) _ F.measurableSet, ← integral_indicator F.measurableSet,
    integral_fintype Integrable.of_finite, ← Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by simp [hi]]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e1 := massLaw_real hp {i}
  have e2 := massLaw_real hp (Finset.univ.filter fun j => lvl j < lvl i)
  have e3 := massLaw_real hp (Finset.univ.filter fun j => lvl j ≤ lvl i)
  simp only [Finset.coe_singleton, Finset.sum_singleton, Finset.coe_filter, Finset.mem_univ, true_and] at e1 e2 e3
  rw [indicator_of_mem (Finset.mem_coe.2 hi), e1, winDensity, winMass]
  simp only [Nat.cast_lt, Nat.cast_le]
  rw [e2, e3, smul_eq_mul]
  ring

end Witness

/-- The score of the attaining finite mechanism. The outputs are, in this order: the two leak symbols, the first part of the outputs
that favor `Q`, the mixed group (output `3` favors `P` and output `4` favors `Q`), the accepted rest and the rejected rest of the
outputs that favor `P`. -/
def optScore : Fin 7 → ℕ := ![4, 4, 3, 2, 2, 1, 0]

/-- The law of one run of the attaining finite mechanism on the first data set. -/
noncomputable def optLawP (γ A δ c : ℝ) : Fin 7 → ℝ :=
  let G := leakBase γ δ
  let u := 1 / ((1 + A) * (1 - γ))
  ![δ, 0, u * (mixCoord A c G - G), u * A * (mixEnd A c G - G), u * (1 - mixCoord A c G),
    u * A * (acceptEnd A c G - mixEnd A c G), u * A * (1 - acceptEnd A c G)]

/-- The law of one run of the attaining finite mechanism on the second data set. -/
noncomputable def optLawQ (γ A δ c : ℝ) : Fin 7 → ℝ :=
  let G := leakBase γ δ
  let u := 1 / ((1 + A) * (1 - γ))
  ![0, δ, u * A * (mixCoord A c G - G), u * (mixEnd A c G - G), u * A * (1 - mixCoord A c G),
    u * (acceptEnd A c G - mixEnd A c G), u * (1 - acceptEnd A c G)]

/-- The accepted outputs of the attaining finite mechanism. -/
def optEvent : Finset (Fin 7) := {0, 3, 5}

section Attain

variable {γ A δ c : ℝ}

private theorem leakBase_facts (h0 : 0 < γ) (h1 : γ < 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : 0 < leakBase γ δ ∧ leakBase γ δ ≤ 1 := by
  have : 0 < 1 - γ := by linarith
  rw [leakBase]
  exact ⟨by positivity, by nlinarith⟩

/-- For `A = 1` the mixed group and the accepted group after it are empty. -/
private theorem ends_one (hc : 1 ≤ c) {G : ℝ} (hG : 0 < G) : mixEnd 1 c G = G ∧ acceptEnd 1 c G = G := by
  have h (r : ℝ) (hr : 1 ≤ r) : (1 - r) / (r * 1 - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h1 : mixEnd 1 c G = G := max_eq_left ((h _ (one_le_mixSlope hc)).trans hG.le)
  refine ⟨h1, ?_⟩
  rw [acceptEnd, h1]
  exact max_eq_left ((min_le_right _ _).trans ((h _ (Real.one_le_sqrt.2 (by linarith))).trans hG.le))

private theorem opt_facts (hA : 1 ≤ A) (hc : 1 ≤ c) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    G ≤ mixCoord A c G ∧ mixCoord A c G ≤ 1 ∧ G ≤ mixEnd A c G ∧ mixEnd A c G ≤ acceptEnd A c G ∧ acceptEnd A c G ≤ 1 := by
  have hr := one_le_mixSlope hc
  rcases eq_or_lt_of_le hA with rfl | hA
  · obtain ⟨e1, e2⟩ := ends_one hc hG
    rw [e2, e1, mixCoord, ite_eq_right (not_lt.2 hr)]
    exact ⟨hG1, le_rfl, le_rfl, le_rfl, hG1⟩
  refine ⟨?_, ?_, le_max_left _ _, le_max_left _ _, max_le (mixEnd_le hA hc hG1) (min_le_left _ _)⟩
  · rw [mixCoord]
    split_ifs with h
    · refine le_min hG1 (le_mul_of_one_le_left hG.le ?_)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · exact hG1
  · rw [mixCoord]
    split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl

private theorem opt_nonneg (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ i, 0 ≤ optLawP γ A δ c i) ∧ ∀ i, 0 ≤ optLawQ γ A δ c i := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨f1, f2, f3, f4, f5⟩ := opt_facts hA hc g0 g1
  have hh : 0 < 1 - γ := by linarith
  have hu : 0 ≤ 1 / ((1 + A) * (1 - γ)) := by positivity
  have hA0 : 0 ≤ A := by linarith
  constructor <;> intro i <;> fin_cases i <;> simp only [optLawP, optLawQ] <;>
    first
    | exact hδ
    | exact le_rfl
    | exact mul_nonneg hu (by linarith)
    | exact mul_nonneg (mul_nonneg hu hA0) (by linarith)

private theorem opt_sum (h1 : γ < 1) (hA : 1 ≤ A) : ∑ i, optLawP γ A δ c i = 1 ∧ ∑ i, optLawQ γ A δ c i = 1 := by
  have hh : 1 - γ ≠ 0 := by linarith
  have hA1 : 1 + A ≠ 0 := by linarith
  constructor
  · simp only [Fin.sum_univ_succ, optLawP]
    simp
    field_simp
    rw [leakBase]; ring
  · simp only [Fin.sum_univ_succ, optLawQ]
    simp
    field_simp
    rw [leakBase]; ring

private theorem opt_win (γ : ℝ) (m : Fin 7 → ℝ) : ∑ i ∈ optEvent, winMass γ m optScore i =
    γ * m 0 / ((1 - (1 - γ) * (m 2 + m 3 + m 4 + m 5 + m 6)) * (1 - (1 - γ) * ∑ i, m i)) +
      γ * m 3 / ((1 - (1 - γ) * (m 5 + m 6)) * (1 - (1 - γ) * (m 3 + m 4 + m 5 + m 6))) +
      γ * m 5 / ((1 - (1 - γ) * m 6) * (1 - (1 - γ) * (m 5 + m 6))) := by
  have a1 : (Finset.univ.filter fun j => optScore j < optScore 0) = {2, 3, 4, 5, 6} := by decide
  have a2 : (Finset.univ.filter fun j => optScore j ≤ optScore 0) = Finset.univ := by decide
  have b1 : (Finset.univ.filter fun j => optScore j < optScore 3) = {5, 6} := by decide
  have b2 : (Finset.univ.filter fun j => optScore j ≤ optScore 3) = {3, 4, 5, 6} := by decide
  have c1 : (Finset.univ.filter fun j => optScore j < optScore 5) = {6} := by decide
  have c2 : (Finset.univ.filter fun j => optScore j ≤ optScore 5) = {5, 6} := by decide
  have n1 : (0 : Fin 7) ∉ ({3, 5} : Finset (Fin 7)) := by decide
  have n2 : (3 : Fin 7) ∉ ({5} : Finset (Fin 7)) := by decide
  have n3 : (2 : Fin 7) ∉ ({3, 4, 5, 6} : Finset (Fin 7)) := by decide
  have n4 : (3 : Fin 7) ∉ ({4, 5, 6} : Finset (Fin 7)) := by decide
  have n5 : (4 : Fin 7) ∉ ({5, 6} : Finset (Fin 7)) := by decide
  have n6 : (5 : Fin 7) ∉ ({6} : Finset (Fin 7)) := by decide
  rw [optEvent, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
  simp only [winMass, a1, a2, b1, b2, c1, c2, Finset.sum_insert n3, Finset.sum_insert n4, Finset.sum_insert n5,
    Finset.sum_insert n6, Finset.sum_singleton]
  ring

/-- The states of the attaining mechanism lie on the ray before the mixed group ends. -/
private theorem ray_states (hA : 1 < A) (hc : 1 ≤ c) {G : ℝ} (hG : 0 < G) (h : G < mixEnd A c G) :
    mixSlope c < A ∧ mixEnd A c G = (A - mixSlope c) / (mixSlope c * A - 1) ∧
      mixCoord A c G = (mixSlope c * A - 1) / (A - mixSlope c) * G := by
  have hr := one_le_mixSlope hc
  have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
  have e : mixEnd A c G = (A - mixSlope c) / (mixSlope c * A - 1) := by
    rcases max_choice G ((A - mixSlope c) / (mixSlope c * A - 1)) with h' | h'
    · exact absurd h' h.ne'
    · exact h'
  have hrA : mixSlope c < A := by
    by_contra h'
    have : (A - mixSlope c) / (mixSlope c * A - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hrA1.le
    linarith
  refine ⟨hrA, e, ?_⟩
  rw [e, lt_div_iff₀ hrA1] at h
  rw [mixCoord, ite_eq_left hrA, min_eq_right]
  rw [div_mul_eq_mul_div, div_le_one (by linarith)]
  linarith

private theorem opt_win_P (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) {G b x y : ℝ} (hG : 0 < G) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    {m : Fin 7 → ℝ} (hm : ∑ i, m i = 1) (hm0 : m 0 = δ)
    (hm2 : m 2 = 1 / ((1 + A) * (1 - γ)) * (b - G)) (hm3 : m 3 = 1 / ((1 + A) * (1 - γ)) * A * (x - G))
    (hm4 : m 4 = 1 / ((1 + A) * (1 - γ)) * (1 - b)) (hm5 : m 5 = 1 / ((1 + A) * (1 - γ)) * A * (y - x))
    (hm6 : m 6 = 1 / ((1 + A) * (1 - γ)) * A * (1 - y)) :
    ∑ i ∈ optEvent, winMass γ m optScore i = δ / G + γ / (1 - γ) * (1 + A) *
      (A * (x - G) / ((A * x + 1) * (A * G + b)) + (1 / (A * x + 1) - 1 / (A * y + 1))) := by
  have hh : 0 < 1 - γ := by linarith
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < 1 + A := by linarith
  have hh' : 1 - γ ≠ 0 := hh.ne'
  have p1 : 1 - (1 - γ) * (m 2 + m 3 + m 4 + m 5 + m 6) = G := by
    rw [hm2, hm3, hm4, hm5, hm6]; field_simp; ring
  have p2 : 1 - (1 - γ) * (m 5 + m 6) = (A * x + 1) / (1 + A) := by rw [hm5, hm6]; field_simp; ring
  have p3 : 1 - (1 - γ) * (m 3 + m 4 + m 5 + m 6) = (A * G + b) / (1 + A) := by
    rw [hm3, hm4, hm5, hm6]; field_simp; ring
  have p4 : 1 - (1 - γ) * m 6 = (A * y + 1) / (1 + A) := by rw [hm6]; field_simp; ring
  rw [opt_win, p1, p2, p3, p4, hm, hm0, hm3, hm5]
  have p5 : 1 - (1 - γ) * 1 = γ := by ring
  rw [p5]
  field_simp
  ring

private theorem opt_win_Q (h1 : γ < 1) (hA : 1 ≤ A) {G b x y : ℝ} (hG : 0 < G) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    {m : Fin 7 → ℝ} (hm0 : m 0 = 0)
    (hm3 : m 3 = 1 / ((1 + A) * (1 - γ)) * (x - G))
    (hm4 : m 4 = 1 / ((1 + A) * (1 - γ)) * A * (1 - b)) (hm5 : m 5 = 1 / ((1 + A) * (1 - γ)) * (y - x))
    (hm6 : m 6 = 1 / ((1 + A) * (1 - γ)) * (1 - y)) :
    ∑ i ∈ optEvent, winMass γ m optScore i = γ / (1 - γ) * (1 + A) *
      ((x - G) / ((x + A) * (G + A * b)) + (1 / (x + A) - 1 / (y + A))) := by
  have hh : 0 < 1 - γ := by linarith
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < 1 + A := by linarith
  have hh' : 1 - γ ≠ 0 := hh.ne'
  have p2 : 1 - (1 - γ) * (m 5 + m 6) = (x + A) / (1 + A) := by rw [hm5, hm6]; field_simp; ring
  have p3 : 1 - (1 - γ) * (m 3 + m 4 + m 5 + m 6) = (G + A * b) / (1 + A) := by
    rw [hm3, hm4, hm5, hm6]; field_simp; ring
  have p4 : 1 - (1 - γ) * m 6 = (y + A) / (1 + A) := by rw [hm6]; field_simp; ring
  rw [opt_win, p2, p3, p4, hm0, hm3, hm5, mul_zero, zero_div, zero_add]
  field_simp
  ring

private theorem ray_identity {r x G b : ℝ} (hA : 1 < A) (hr : 1 ≤ r) (hrA : r < A) (hG : 0 < G) (hx : 0 < x)
    (hx1 : (r * A - 1) * x = A - r) (hb : (A - r) * b = (r * A - 1) * G) :
    A * (x - G) / ((A * x + 1) * (A * G + b)) - r ^ 3 * ((x - G) / ((x + A) * (G + A * b))) =
      (A - r) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / G - 1 / x) := by
  have hd : 0 < A - r := by linarith
  have hA2 : 0 < A ^ 2 - 1 := by nlinarith
  have hr0 : 0 < r := by linarith
  have s1 : A * x + 1 = (A ^ 2 - 1) * x / (A - r) := by rw [eq_div_iff hd.ne']; linear_combination -hx1
  have s2 : x + A = r * ((A ^ 2 - 1) * x / (A - r)) := by
    rw [← mul_div_assoc, eq_div_iff hd.ne']; linear_combination -A * hx1
  have s3 : A * G + b = (A ^ 2 - 1) * G / (A - r) := by rw [eq_div_iff hd.ne']; linear_combination hb
  have s4 : G + A * b = r * ((A ^ 2 - 1) * G / (A - r)) := by
    rw [← mul_div_assoc, eq_div_iff hd.ne']; linear_combination A * hb
  rw [s1, s2, s3, s4]
  field_simp

/-- For `ε = 0` only the leak symbols contribute. -/
theorem tunedDelta_one (h0 : 0 < γ) (h1 : γ < 1) (hc : 1 ≤ c) (hδ : 0 ≤ δ) : tunedDelta γ 1 δ c = δ / leakBase γ δ := by
  simp only [tunedDelta, mixDensity_one hc, intervalIntegral.integral_zero, add_zero]
  exact leak_term h0 h1 hδ

/-- **Attainment.** The divergence of the finite mechanism `optLawP`, `optLawQ` on the event `optEvent` is the value of the profile. -/
theorem opt_value (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ i ∈ optEvent, winMass γ (optLawP γ A δ c) optScore i - c * ∑ i ∈ optEvent, winMass γ (optLawQ γ A δ c) optScore i =
      tunedDelta γ A δ c := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨f1, f2, f3, f4, f5⟩ := opt_facts hA hc g0 g1
  have px := g0.trans_le f3
  have pb := g0.trans_le f1
  rw [opt_win_P (δ := δ) h0 h1 hA g0 pb px (px.trans_le f4) (opt_sum h1 hA).1 rfl rfl rfl rfl rfl rfl,
    opt_win_Q h1 hA g0 pb px (px.trans_le f4) rfl rfl rfl rfl rfl]
  rcases eq_or_lt_of_le hA with rfl | hA
  · obtain ⟨e1, e2⟩ := ends_one hc g0
    rw [e2, e1, tunedDelta_one h0 h1 hc hδ]
    simp
  rw [tunedDelta_eq h0 h1 hA hc hδ hδ1]
  have key : A * (mixEnd A c (leakBase γ δ) - leakBase γ δ) /
        ((A * mixEnd A c (leakBase γ δ) + 1) * (A * leakBase γ δ + mixCoord A c (leakBase γ δ))) -
      c * ((mixEnd A c (leakBase γ δ) - leakBase γ δ) /
        ((mixEnd A c (leakBase γ δ) + A) * (leakBase γ δ + A * mixCoord A c (leakBase γ δ)))) =
      (A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / leakBase γ δ - 1 / mixEnd A c (leakBase γ δ)) := by
    rcases eq_or_lt_of_le f3 with h | h
    · rw [← h]; simp
    · obtain ⟨hrA, ex, eb⟩ := ray_states hA hc g0 h
      have hr := one_le_mixSlope hc
      have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
      have hd : A - mixSlope c ≠ 0 := by linarith
      have := ray_identity (b := mixCoord A c (leakBase γ δ)) hA hr hrA g0 px (by rw [ex]; field_simp) (by rw [eb]; field_simp)
      rwa [mixSlope_cube hc] at this
  rw [← key]
  ring

/-- The two laws of the attaining finite mechanism satisfy the `(ε, δ)` inequalities in both directions. -/
theorem opt_symIndist {ε : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    SymIndist (Curve.approx ε (ENNReal.ofReal δ)) (massLaw (optLawP γ (Real.exp ε) δ c)) (massLaw (optLawQ γ (Real.exp ε) δ c)) := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨nP, nQ⟩ := opt_nonneg h0 h1 hA hc hδ hδ1
  obtain ⟨sP, sQ⟩ := opt_sum (γ := γ) (δ := δ) (c := c) h1 hA
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨f1, f2, f3, f4, f5⟩ := opt_facts hA hc g0 g1
  have hh : 0 < 1 - γ := by linarith
  have hA0 : 0 < Real.exp ε := Real.exp_pos ε
  have hu : 0 ≤ 1 / ((1 + Real.exp ε) * (1 - γ)) := by positivity
  -- one inequality for each kind of output
  have a1 {z : ℝ} (hz : 0 ≤ z) : 1 / ((1 + Real.exp ε) * (1 - γ)) * z ≤
      Real.exp ε * (1 / ((1 + Real.exp ε) * (1 - γ)) * Real.exp ε * z) + 0 := by
    have : 0 ≤ 1 / ((1 + Real.exp ε) * (1 - γ)) * z := mul_nonneg hu hz
    nlinarith [mul_nonneg this (show 0 ≤ Real.exp ε * Real.exp ε - 1 by nlinarith)]
  have a2 {z : ℝ} : 1 / ((1 + Real.exp ε) * (1 - γ)) * Real.exp ε * z ≤
      Real.exp ε * (1 / ((1 + Real.exp ε) * (1 - γ)) * z) + 0 := by linarith
  constructor
  · refine massLaw_indist nP nQ sP sQ (d := ![0, δ, 0, 0, 0, 0, 0]) (fun i => ?_) (by simp [Fin.sum_univ_succ]) fun i => ?_
    · fin_cases i <;> first | exact hδ | exact le_rfl
    · fin_cases i
      · change (0 : ℝ) ≤ Real.exp ε * δ + 0
        positivity
      · change δ ≤ Real.exp ε * 0 + δ
        linarith
      · exact a2
      · exact a1 (by linarith)
      · exact a2
      · exact a1 (by linarith)
      · exact a1 (by linarith)
  · refine massLaw_indist nQ nP sQ sP (d := ![δ, 0, 0, 0, 0, 0, 0]) (fun i => ?_) (by simp [Fin.sum_univ_succ]) fun i => ?_
    · fin_cases i <;> first | exact hδ | exact le_rfl
    · fin_cases i
      · change δ ≤ Real.exp ε * 0 + δ
        linarith
      · change (0 : ℝ) ≤ Real.exp ε * δ + 0
        positivity
      · exact a1 (by linarith)
      · exact a2
      · exact a1 (by linarith)
      · exact a2
      · exact a2

/-- **Attainment for the released output.** The mechanism `optLawP`, `optLawQ` with the score `optScore` and the event `optEvent` has the
value of the profile. -/
theorem opt_attains {ε : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bestOfK γ (fun i => (optScore i : ℝ)) (massLaw (optLawP γ (Real.exp ε) δ c))).real optEvent -
      c * (bestOfK γ (fun i => (optScore i : ℝ)) (massLaw (optLawQ γ (Real.exp ε) δ c))).real optEvent =
      tunedDelta γ (Real.exp ε) δ c := by
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨nP, nQ⟩ := opt_nonneg h0 h1 hA hc hδ hδ1
  obtain ⟨sP, sQ⟩ := opt_sum (γ := γ) (δ := δ) (c := c) h1 hA
  rw [bestOfK_massLaw h0 h1 nP sP, bestOfK_massLaw h0 h1 nQ sQ, opt_value h0 h1 hA hc hδ hδ1]

end Attain

/-! ### The main theorems -/

/-- The set of all values `S_P(E) - e^ε' S_Q(E)` for all pairs of laws of one run that satisfy the `(ε, δ)` inequalities in both
directions, all measurable output spaces (in `Type`), all measurable real scores and all measurable events. -/
def tunedValues (γ ε δ ε' : ℝ) : Set ℝ :=
  {x | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P Q : Measure Ω) (s : Ω → ℝ) (E : Set Ω),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ SymIndist (Curve.approx ε (ENNReal.ofReal δ)) P Q ∧
    Measurable s ∧ MeasurableSet E ∧ x = (bestOfK γ s P).real E - Real.exp ε' * (bestOfK γ s Q).real E}

/-- **The exact worst-case profile.** The maximum is attained, for output spaces in `Type`. The upper bound `bestOfK_le_tunedDelta` holds in
each universe. -/
theorem isGreatest_tunedDelta {γ ε δ ε' : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsGreatest (tunedValues γ ε δ ε') (tunedDelta γ (Real.exp ε) δ (Real.exp ε')) := by
  have hc := Real.one_le_exp hε'
  have hA : 1 ≤ Real.exp ε := Real.one_le_exp hε
  obtain ⟨nP, nQ⟩ := opt_nonneg h0 h1 hA hc hδ hδ1
  obtain ⟨sP, sQ⟩ := opt_sum (γ := γ) (δ := δ) (c := Real.exp ε') h1 hA
  refine ⟨⟨Fin 7, inferInstance, _, _, fun i => (optScore i : ℝ), optEvent, isProbabilityMeasure_massLaw nP sP,
    isProbabilityMeasure_massLaw nQ sQ, opt_symIndist h0 h1 hε hc hδ hδ1, measurable_of_finite _, optEvent.measurableSet,
    (opt_attains h0 h1 hε hc hδ hδ1).symm⟩, ?_⟩
  rintro x ⟨Ω, _, P, Q, s, E, _, _, h, hs, hE, rfl⟩
  exact bestOfK_le_tunedDelta h0 h1 hε hε' hδ hδ1 h hs hE

/-- The released output satisfies the `(ε', δ')` inequalities for all pairs of laws of one run that satisfy the `(ε, δ)` inequalities in
both directions, all measurable output spaces (in `Type`) and all measurable real scores. -/
def TunedGuarantee (γ ε δ ε' δ' : ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P Q : Measure Ω) (s : Ω → ℝ), IsProbabilityMeasure P → IsProbabilityMeasure Q →
    SymIndist (Curve.approx ε (ENNReal.ofReal δ)) P Q → Measurable s →
    SymIndist (Curve.approx ε' (ENNReal.ofReal δ')) (bestOfK γ s P) (bestOfK γ s Q)

section Guarantee

variable {γ ε δ ε' δ' : ℝ}

/-- The profile is not negative. -/
theorem tunedDelta_nonneg (h0 : 0 < γ) (h1 : γ < 1) {A c : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : 0 ≤ tunedDelta γ A δ c := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  have hh : 0 < 1 - γ := by linarith
  rw [tunedDelta, mul_add, leak_term h0 h1 hδ]
  exact add_nonneg (div_nonneg hδ g0.le) (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg g1 fun α _ => mixDensity_nonneg _ _ _))

/-- The upper bound as an `(ε', δ')` guarantee, for an output space in any universe. -/
theorem bestOfK_symIndist {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hle : tunedDelta γ (Real.exp ε) δ (Real.exp ε') ≤ δ')
    (h : SymIndist (Curve.approx ε (ENNReal.ofReal δ)) P Q) {s : Ω → ℝ} (hs : Measurable s) :
    SymIndist (Curve.approx ε' (ENNReal.ofReal δ')) (bestOfK γ s P) (bestOfK γ s Q) := by
  have := isProbabilityMeasure_bestOfK h0 h1 hs P
  have := isProbabilityMeasure_bestOfK h0 h1 hs Q
  have hδ' := (tunedDelta_nonneg h0 h1 hδ hδ1).trans hle
  refine ⟨indist_of_real hδ' fun S hS => ?_, indist_of_real hδ' fun S hS => ?_⟩
  · have := bestOfK_le_tunedDelta h0 h1 hε hε' hδ hδ1 h.symm hs hS
    linarith
  · have := bestOfK_le_tunedDelta h0 h1 hε hε' hδ hδ1 h hs hS
    linarith

/-- **The exact guarantee.** The released output satisfies the `(ε', δ')` inequalities for all pairs, output spaces (in `Type`) and scores
if and only if `δ'` is at least the value of the profile. Without the condition `δ' ≥ 0` the equivalence can fail: `TunedGuarantee` replaces a negative `δ'` by
zero. -/
theorem tunedGuarantee_iff (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ' : 0 ≤ δ') :
    TunedGuarantee γ ε δ ε' δ' ↔ tunedDelta γ (Real.exp ε) δ (Real.exp ε') ≤ δ' := by
  refine ⟨fun h => ?_, fun h Ω _ P Q s _ _ hPQ hs => bestOfK_symIndist h0 h1 hε hε' hδ hδ1 h hPQ hs⟩
  obtain ⟨⟨Ω, _, P, Q, s, E, hP, hQ, hPQ, hs, hE, hx⟩, -⟩ := isGreatest_tunedDelta h0 h1 hε hε' hδ hδ1
  have := isProbabilityMeasure_bestOfK h0 h1 hs Q
  have := indist_real hδ' (h Ω _ P Q s hP hQ hPQ hs).2 E hE
  linarith

/-- **The guarantee for data sets.** If one run is `(ε, δ)`-DP for a symmetric adjacency relation, then the best of `K` runs is
`(ε', δ')`-DP, where `δ'` is the value of the profile at `ε'`. -/
theorem bestOfK_dp {D Ω : Type*} [MeasurableSpace Ω] {Adj : D → D → Prop} (hsymm : ∀ a b, Adj a b → Adj b a) {M : D → Measure Ω}
    [∀ d, IsProbabilityMeasure (M d)] (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : DP Adj (Curve.approx ε (ENNReal.ofReal δ)) M) {s : Ω → ℝ} (hs : Measurable s) :
    DP Adj (Curve.approx ε' (ENNReal.ofReal (tunedDelta γ (Real.exp ε) δ (Real.exp ε')))) fun d => bestOfK γ s (M d) :=
  fun _ _ hab => (bestOfK_symIndist h0 h1 hε hε' hδ hδ1 le_rfl (h.symIndist hsymm hab) hs).1

end Guarantee

/-! ### The three regimes -/

section Regimes

variable {γ A δ c : ℝ}

/-- The largest ratio `V / U` of the two states, `ρ = (G + A) / (A G + 1)`. -/
noncomputable def topRatio (A G : ℝ) : ℝ := (G + A) / (A * G + 1)

private theorem share_le_iff {t G : ℝ} (hA : 0 < A) (hG : 0 < G) (ht : 0 < t * A - 1) : (A - t) / (t * A - 1) ≤ G ↔ topRatio A G ≤ t := by
  rw [topRatio, div_le_iff₀ ht, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

private theorem topRatio_facts {G : ℝ} (hA : 1 < A) (hG : 0 < G) (hG1 : G ≤ 1) : 1 ≤ topRatio A G ∧ topRatio A G < A := by
  rw [topRatio]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hG (show 0 < A ^ 2 - 1 by nlinarith)]

private theorem le_mixSlope_iff {t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) : t ≤ mixSlope c ↔ t ^ 3 ≤ c := by
  rw [← pow_le_pow_iff_left₀ ht (mixSlope_pos hc).le (n := 3) (by norm_num), mixSlope_cube hc]

private theorem le_acceptSlope_iff {t : ℝ} (hA : 0 < A) (hc : 0 ≤ c) (ht : 0 ≤ t) : t ≤ √(c / A) ↔ A * t ^ 2 ≤ c := by
  rw [Real.le_sqrt ht (by positivity), le_div_iff₀ hA, mul_comm]

private theorem mixEnd_eq_left (hA : 1 < A) (hc : 1 ≤ c) {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) (h : topRatio A G ^ 3 ≤ c) :
    mixEnd A c G = G := by
  have hr := one_le_mixSlope hc
  have hρ := topRatio_facts hA hG hG1
  exact max_eq_left ((share_le_iff (by linarith) hG (by nlinarith)).2 ((le_mixSlope_iff hc (by linarith)).2 h))

/-- **Flat regime.** For `c ≥ A ρ²` only the runs with a leak symbol contribute. -/
theorem tunedDelta_flat (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : A * topRatio A (leakBase γ δ) ^ 2 ≤ c) : tunedDelta γ A δ c = δ / leakBase γ δ := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨r0, r1⟩ := topRatio_facts hA g0 g1
  have hA0 : 0 < A := by linarith
  have e1 : mixEnd A c (leakBase γ δ) = leakBase γ δ := by
    refine mixEnd_eq_left hA hc g0 g1 (le_trans ?_ h)
    rw [pow_succ']
    gcongr
  have e2 : acceptEnd A c (leakBase γ δ) = leakBase γ δ := by
    rw [acceptEnd, e1]
    refine max_eq_left ((min_le_right _ _).trans ((share_le_iff hA0 g0 (accept_facts hA hc).2.2).2 ?_))
    exact (le_acceptSlope_iff hA0 (by linarith) (by linarith)).2 h
  rw [tunedDelta_eq h0 h1 hA hc hδ hδ1, e2, e1]
  ring

/-- **Block regime.** For `ρ³ ≤ c ≤ A ρ²`. In the attaining order the common outputs that favor `Q` come before the common outputs that
favor `P`. At `c = A ρ²` the value agrees with the flat regime. -/
theorem tunedDelta_block (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : topRatio A (leakBase γ δ) ^ 3 ≤ c) (h' : c ≤ A * topRatio A (leakBase γ δ) ^ 2) {y : ℝ}
    (hy : y = min 1 ((A - √(c / A)) / (√(c / A) * A - 1))) :
    tunedDelta γ A δ c = δ / leakBase γ δ + γ / (1 - γ) * (1 + A) *
      (1 / (A * leakBase γ δ + 1) - 1 / (A * y + 1) - c * (1 / (leakBase γ δ + A) - 1 / (y + A))) := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨r0, r1⟩ := topRatio_facts hA g0 g1
  have hA0 : 0 < A := by linarith
  have e1 := mixEnd_eq_left hA hc g0 g1 h
  have e2 : acceptEnd A c (leakBase γ δ) = y := by
    rw [acceptEnd, e1, hy]
    refine max_eq_right (le_min g1 ?_)
    rw [le_div_iff₀ (accept_facts hA hc).2.2]
    have h2 : √(c / A) ≤ topRatio A (leakBase γ δ) := by
      rw [Real.sqrt_le_left (by linarith), div_le_iff₀ hA0]
      linarith
    rw [topRatio, le_div_iff₀ (by positivity)] at h2
    linarith
  rw [tunedDelta_eq h0 h1 hA hc hδ hδ1, e2, e1]
  ring

/-- **Ray regime.** For `c < ρ³` the attaining order has a mixed group, which ends at `x = (A - r) / (r A - 1)` with `r = c^(1/3)`. -/
theorem tunedDelta_ray (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : c < topRatio A (leakBase γ δ) ^ 3) {x y : ℝ} (hx : x = (A - mixSlope c) / (mixSlope c * A - 1))
    (hy : y = min 1 ((A - √(c / A)) / (√(c / A) * A - 1))) :
    tunedDelta γ A δ c = δ / leakBase γ δ + γ / (1 - γ) * (1 + A) *
      ((A - mixSlope c) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / leakBase γ δ - 1 / x) +
        (1 / (A * x + 1) - 1 / (A * y + 1) - c * (1 / (x + A) - 1 / (y + A)))) := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  obtain ⟨r0, r1⟩ := topRatio_facts hA g0 g1
  have hA0 : 0 < A := by linarith
  have hr := one_le_mixSlope hc
  have hrA1 : 0 < mixSlope c * A - 1 := by nlinarith
  have hrρ : mixSlope c < topRatio A (leakBase γ δ) := by
    rw [← not_le, le_mixSlope_iff hc (by linarith), not_le]
    exact h
  have e1 : mixEnd A c (leakBase γ δ) = x := by
    rw [mixEnd, hx]
    refine max_eq_right (le_of_lt (not_le.1 fun h2 => ?_))
    exact absurd ((share_le_iff hA0 g0 hrA1).1 h2) (not_le.2 hrρ)
  have e2 : acceptEnd A c (leakBase γ δ) = y := by
    rw [acceptEnd, e1, hy, hx]
    refine max_eq_right (le_min ((div_le_one hrA1).2 (by nlinarith)) ?_)
    have hs : √(c / A) ≤ mixSlope c := by
      rw [Real.sqrt_le_left (by linarith), div_le_iff₀ hA0]
      nth_rewrite 1 [← mixSlope_cube hc]
      rw [pow_succ]
      gcongr
      linarith
    exact div_le_div₀ (by linarith) (by linarith) (accept_facts hA hc).2.2 (by nlinarith)
  rw [tunedDelta_eq h0 h1 hA hc hδ hδ1, e2, e1]

/-- **The profile is strictly decreasing before the flat regime**, for `A > 1` and `δ < 1`. -/
theorem tunedDelta_strictAnti (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hδ : 0 ≤ δ) (hδ1 : δ < 1) {c' : ℝ} (hc : 1 ≤ c)
    (hcc : c < c') (h : c' < A * topRatio A (leakBase γ δ) ^ 2) : tunedDelta γ A δ c' < tunedDelta γ A δ c := by
  have hc' : 1 ≤ c' := hc.trans hcc.le
  have hA0 : 0 < A := by linarith
  obtain ⟨g0, -⟩ := leakBase_facts h0 h1 hδ hδ1.le
  have g1 : leakBase γ δ < 1 := by rw [leakBase]; nlinarith
  obtain ⟨r0, r1⟩ := topRatio_facts hA g0 g1.le
  obtain ⟨f1, f2, f3, f4, f5⟩ := opt_facts hA.le hc' g0 g1.le
  obtain ⟨nP, nQ⟩ := opt_nonneg h0 h1 hA.le hc' hδ hδ1.le
  obtain ⟨sP, sQ⟩ := opt_sum (γ := γ) (δ := δ) (c := c') h1 hA.le
  have px := g0.trans_le f3
  have pb := g0.trans_le f1
  have py := px.trans_le f4
  have hh : 0 < 1 - γ := by linarith
  -- the attaining mechanism for `c'` gives a lower bound for the value at `c`
  have hlow : ∑ i ∈ optEvent, winMass γ (optLawP γ A δ c') optScore i -
      c * ∑ i ∈ optEvent, winMass γ (optLawQ γ A δ c') optScore i ≤ tunedDelta γ A δ c := by
    have hexp : Real.exp (Real.log A) = A := Real.exp_log hA0
    have hexp' : Real.exp (Real.log c) = c := Real.exp_log (by linarith)
    have hsym := opt_symIndist (ε := Real.log A) h0 h1 (Real.log_nonneg hA.le) hc' hδ hδ1.le
    rw [hexp] at hsym
    have := isProbabilityMeasure_massLaw nP sP
    have := isProbabilityMeasure_massLaw nQ sQ
    have := bestOfK_le_tunedDelta (ε' := Real.log c) h0 h1 (Real.log_nonneg hA.le) (Real.log_nonneg hc) hδ hδ1.le hsym
      (s := fun i => (optScore i : ℝ)) (measurable_of_finite _) optEvent.measurableSet
    rwa [bestOfK_massLaw h0 h1 nP sP, bestOfK_massLaw h0 h1 nQ sQ, hexp, hexp'] at this
  have hval := opt_value h0 h1 hA.le hc' hδ hδ1.le
  -- the event has a positive probability for the second data set
  have hy : leakBase γ δ < acceptEnd A c' (leakBase γ δ) := by
    refine lt_of_lt_of_le (lt_min g1 ?_) (le_max_right _ _)
    refine not_le.1 fun h2 => ?_
    have := (le_acceptSlope_iff hA0 (by linarith) (by linarith)).1 ((share_le_iff hA0 g0 (accept_facts hA hc').2.2).1 h2)
    linarith
  have hpos : 0 < ∑ i ∈ optEvent, winMass γ (optLawQ γ A δ c') optScore i := by
    rw [opt_win_Q h1 hA.le g0 pb px py rfl rfl rfl rfl rfl]
    refine mul_pos (by positivity) ?_
    have k1 : 0 ≤ (mixEnd A c' (leakBase γ δ) - leakBase γ δ) /
        ((mixEnd A c' (leakBase γ δ) + A) * (leakBase γ δ + A * mixCoord A c' (leakBase γ δ))) :=
      div_nonneg (by linarith) (by positivity)
    have k2 : 1 / (acceptEnd A c' (leakBase γ δ) + A) ≤ 1 / (mixEnd A c' (leakBase γ δ) + A) := by gcongr
    rcases eq_or_lt_of_le f3 with h3 | h3
    · have : 1 / (acceptEnd A c' (leakBase γ δ) + A) < 1 / (mixEnd A c' (leakBase γ δ) + A) := by
        rw [← h3]
        exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
      linarith
    · have : 0 < (mixEnd A c' (leakBase γ δ) - leakBase γ δ) /
        ((mixEnd A c' (leakBase γ δ) + A) * (leakBase γ δ + A * mixCoord A c' (leakBase γ δ))) :=
        div_pos (by linarith) (by positivity)
      linarith
  nlinarith [mul_pos (sub_pos.2 hcc) hpos]

/-- **The flat threshold is exact.** The profile has its limit value `δ / G` exactly for `c ≥ A ρ²`, that is, for
`ε' ≥ ε + 2 log ρ`. -/
theorem tunedDelta_eq_leak_iff (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    tunedDelta γ A δ c = δ / leakBase γ δ ↔ A * topRatio A (leakBase γ δ) ^ 2 ≤ c := by
  refine ⟨fun h => ?_, tunedDelta_flat h0 h1 hA hc hδ hδ1.le⟩
  by_contra h2
  rw [not_le] at h2
  have h3 := tunedDelta_strictAnti (c := c) (c' := (c + A * topRatio A (leakBase γ δ) ^ 2) / 2) h0 h1 hA hδ hδ1 hc
    (by linarith) (by linarith)
  have hh : 0 < 1 - γ := by linarith
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1.le
  have h4 : δ / leakBase γ δ ≤ tunedDelta γ A δ ((c + A * topRatio A (leakBase γ δ) ^ 2) / 2) := by
    rw [tunedDelta, mul_add, leak_term h0 h1 hδ]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg g1 fun α _ => mixDensity_nonneg _ _ _))
  linarith

/-- **The pure-DP parameter.** For `δ = 0` the profile is zero exactly for `c ≥ A ((γ + A) / (A γ + 1))²`. So the released output of
all pure `ε`-DP runs is `ε'`-DP if and only if `ε' ≥ ε + 2 log ((γ + e^ε) / (γ e^ε + 1))`. -/
theorem tunedDelta_pure_iff (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hc : 1 ≤ c) :
    tunedDelta γ A 0 c = 0 ↔ A * ((γ + A) / (A * γ + 1)) ^ 2 ≤ c := by
  have h := tunedDelta_eq_leak_iff h0 h1 hA hc le_rfl zero_lt_one
  have hG : leakBase γ 0 = γ := by rw [leakBase, mul_zero, add_zero]
  rwa [zero_div, hG, topRatio] at h

end Regimes

/-! ### The example with rational numbers -/

private theorem mixSlope_eight : mixSlope 8 = 2 := mixSlope_eq (by norm_num) (by norm_num)

private theorem sqrt_one' : √((8 : ℝ) / 8) = 1 := by norm_num

/-- The values of the profile for `γ = 1/8`, `e^ε = 8`, `δ = 1/7`. The three regimes occur at `c = 1, 8` (ray), `c = 32` (block) and
`c ≥ 121/2` (flat). -/
theorem rational_values : tunedDelta (1 / 8) 8 (1 / 7) 1 = 19 / 21 ∧ tunedDelta (1 / 8) 8 (1 / 7) 8 = 260 / 343 ∧
    tunedDelta (1 / 8) 8 (1 / 7) 32 = 326 / 539 ∧ ∀ c, 121 / 2 ≤ c → tunedDelta (1 / 8) 8 (1 / 7) c = 4 / 7 := by
  have hG : leakBase (1 / 8) (1 / 7) = 1 / 4 := by rw [leakBase]; norm_num
  have hρ : topRatio 8 (1 / 4) = 11 / 4 := by rw [topRatio]; norm_num
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · have h1 : mixSlope 1 = 1 := mixSlope_eq (by norm_num) (by norm_num)
    have hy : (1 : ℝ) = min 1 ((8 - √(1 / 8)) / (√(1 / 8) * 8 - 1)) := by
      have h2 := accept_facts (A := 8) (c := 1) (by norm_num) le_rfl
      have h3 : √((1 : ℝ) / 8) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
      rw [min_eq_left]
      rw [le_div_iff₀ h2.2.2]
      linarith
    rw [tunedDelta_ray (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by rw [hG, hρ]; norm_num) rfl hy,
      hG, h1]
    norm_num
  · rw [tunedDelta_ray (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; norm_num) rfl rfl, hG, mixSlope_eight, sqrt_one']
    norm_num
  · have h1 : √((32 : ℝ) / 8) = 2 := by
      rw [show (32 : ℝ) / 8 = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [tunedDelta_block (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; norm_num) (by rw [hG, hρ]; norm_num) rfl, hG, h1]
    norm_num
  · rw [tunedDelta_flat (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; linarith), hG]
    norm_num

/-- The table of a finite mechanism that attains the maximum for `γ = 1/8`, `e^ε = 8`, `δ = 1/7`, `c = 8`: the law of one run on the first
data set. -/
noncomputable def exampleP : Fin 6 → ℝ := ![1 / 7, 0, 1 / 21, 16 / 105, 1 / 21, 64 / 105]

/-- The law of one run on the second data set. -/
noncomputable def exampleQ : Fin 6 → ℝ := ![0, 1 / 7, 8 / 21, 2 / 105, 8 / 21, 8 / 105]

/-- The score. The outputs `0, 1` have the best score, and the outputs `3, 4` have the same score. -/
def exampleScore : Fin 6 → ℕ := ![4, 4, 3, 2, 2, 1]

/-- The accepted outputs. -/
def exampleEvent : Finset (Fin 6) := {0, 3, 5}

private theorem rational_laws : (∀ i, 0 ≤ exampleP i) ∧ (∀ i, 0 ≤ exampleQ i) ∧ ∑ i, exampleP i = 1 ∧ ∑ i, exampleQ i = 1 := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp [exampleP] <;> norm_num
  · fin_cases i <;> simp [exampleQ] <;> norm_num
  · simp [exampleP, Fin.sum_univ_succ]; norm_num
  · simp [exampleQ, Fin.sum_univ_succ]; norm_num

/-- The two laws of the example satisfy the inequalities with `e^ε = 8` and `δ = 1/7` in both directions. -/
theorem rational_symIndist :
    SymIndist (Curve.approx (Real.log 8) (ENNReal.ofReal (1 / 7))) (massLaw exampleP) (massLaw exampleQ) := by
  obtain ⟨nP, nQ, sP, sQ⟩ := rational_laws
  have h8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
  constructor
  · refine massLaw_indist nP nQ sP sQ (d := ![0, 1 / 7, 0, 0, 0, 0]) (fun i => ?_) (by simp [Fin.sum_univ_succ]) fun i => ?_
    · fin_cases i <;> simp
    · rw [h8]; fin_cases i <;> simp [exampleP, exampleQ] <;> norm_num
  · refine massLaw_indist nQ nP sQ sP (d := ![1 / 7, 0, 0, 0, 0, 0]) (fun i => ?_) (by simp [Fin.sum_univ_succ]) fun i => ?_
    · fin_cases i <;> simp
    · rw [h8]; fin_cases i <;> simp [exampleP, exampleQ] <;> norm_num

/-- **The finite equality witness.** -/
theorem rational_witness :
    (bestOfK (1 / 8) (fun i => (exampleScore i : ℝ)) (massLaw exampleP)).real exampleEvent -
      8 * (bestOfK (1 / 8) (fun i => (exampleScore i : ℝ)) (massLaw exampleQ)).real exampleEvent = 260 / 343 := by
  obtain ⟨nP, nQ, sP, sQ⟩ := rational_laws
  rw [bestOfK_massLaw (by norm_num) (by norm_num) nP sP, bestOfK_massLaw (by norm_num) (by norm_num) nQ sQ]
  have a1 : (Finset.univ.filter fun j => exampleScore j < exampleScore 0) = {2, 3, 4, 5} := by decide
  have a2 : (Finset.univ.filter fun j => exampleScore j ≤ exampleScore 0) = Finset.univ := by decide
  have b1 : (Finset.univ.filter fun j => exampleScore j < exampleScore 3) = {5} := by decide
  have b2 : (Finset.univ.filter fun j => exampleScore j ≤ exampleScore 3) = {3, 4, 5} := by decide
  have c1 : (Finset.univ.filter fun j => exampleScore j < exampleScore 5) = ∅ := by decide
  have c2 : (Finset.univ.filter fun j => exampleScore j ≤ exampleScore 5) = {5} := by decide
  have n1 : (0 : Fin 6) ∉ ({3, 5} : Finset (Fin 6)) := by decide
  have n2 : (3 : Fin 6) ∉ ({5} : Finset (Fin 6)) := by decide
  have n3 : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6)) := by decide
  have n4 : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6)) := by decide
  have n5 : (4 : Fin 6) ∉ ({5} : Finset (Fin 6)) := by decide
  simp only [exampleEvent, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton, winMass, a1, a2, b1, b2, c1, c2,
    Finset.sum_insert n3, Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_empty, sP, sQ]
  simp [exampleP, exampleQ]
  norm_num

/-- **The exact theorem with rational numbers.** `P(K = k) = (1/8) (7/8)^(k-1)`, `e^ε = 8`, `δ = 1/7`, `e^ε' = 8`. The largest value of
`S_P(E) - 8 S_Q(E)` is `260/343`. -/
theorem rational_isGreatest : IsGreatest (tunedValues (1 / 8) (Real.log 8) (1 / 7) (Real.log 8)) (260 / 343) := by
  have h := isGreatest_tunedDelta (γ := 1 / 8) (ε := Real.log 8) (δ := 1 / 7) (ε' := Real.log 8) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num)) (by norm_num) (by norm_num)
  rwa [Real.exp_log (by norm_num), rational_values.2.1] at h

/-! ### Comparison with Theorem 3 of arXiv 2402.13087 -/

section Accountant

variable {γ A δ : ℝ}

/-- An upper bound for the probability of an event under the second law if it has the probability `x` under the first law, for all pairs
with the `(ε, δ)` inequalities in both directions (`A = e^ε`, `le_envelope`). It is `1 - f(x)` for the lower bound `f` of the trade-off
functions of this class. The audit report notes that a Bernoulli pair attains it for each `x`; this is not in Lean. -/
noncomputable def envelope (A δ x : ℝ) : ℝ := min (min (A * x + δ) (1 - (1 - δ - x) / A)) 1

/-- The factor `B = sup_x (γ + (1 - γ) y(x)) / (γ + (1 - γ) x)` with the envelope `y`. -/
noncomputable def rankSup (γ A δ : ℝ) : ℝ :=
  sSup ((fun x => (γ + (1 - γ) * envelope A δ x) / (γ + (1 - γ) * x)) '' Icc 0 1)

/-- The multipliers `a ≥ 1` such that one run satisfies the inequality `y(x) ≤ a x + z` for all `x`. -/
def baseSet (A δ z : ℝ) : Set ℝ := {a | 1 ≤ a ∧ ∀ x ∈ Icc (0 : ℝ) 1, envelope A δ x ≤ a * x + z}

/-- The parameter `ε'` that Theorem 3 of arXiv 2402.13087 gives for the geometric law, the class of all `(ε, δ)`-DP runs and the target
`δ'`: `log A_z + 2 log B`, where `A_z` is the least multiplier of one run at `z = δ' / E[K] = γ δ'`. The definition has a meaning only for
`δ ≤ γ δ'` (`isLeast_baseSet`, `baseSet_eq_empty`). For `γ δ' < δ` the published accountant gives no finite parameter, but this real number
still has a value, because Lean gives a value to the infimum of the empty set. The formula is the one of the referee report, not a copy of
the printed algorithm. -/
noncomputable def accountantEps (γ A δ δ' : ℝ) : ℝ := Real.log (sInf (baseSet A δ (γ * δ'))) + 2 * Real.log (rankSup γ A δ)

/-- The envelope is an upper bound for each pair of laws. -/
theorem le_envelope {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ}
    (hδ : 0 ≤ δ) (h : SymIndist (Curve.approx ε (ENNReal.ofReal δ)) P Q) {E : Set Ω} (hE : MeasurableSet E) :
    Q.real E ≤ envelope (Real.exp ε) δ (P.real E) := by
  have h1 := indist_real hδ h.1 E hE
  have h2 := indist_real hδ h.2 Eᶜ hE.compl
  rw [probReal_compl_eq_one_sub hE, probReal_compl_eq_one_sub hE] at h2
  refine le_min (le_min h1 ?_) measureReal_le_one
  rw [le_sub_comm, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- The envelope at the breakpoint `(1 - δ) / (1 + A)`. -/
private theorem envelope_break (hA : 1 ≤ A) (hδ1 : δ ≤ 1) :
    envelope A δ ((1 - δ) / (1 + A)) = A * ((1 - δ) / (1 + A)) + δ := by
  have hA0 : 0 < A := by linarith
  have e : 1 - (1 - δ - (1 - δ) / (1 + A)) / A = A * ((1 - δ) / (1 + A)) + δ := by field_simp; ring
  rw [envelope, e, min_self, min_eq_left]
  have : 0 ≤ (1 - δ) / (1 + A) := div_nonneg (by linarith) (by linarith)
  rw [← e]
  have : 0 ≤ (1 - δ - (1 - δ) / (1 + A)) / A := by
    refine div_nonneg ?_ hA0.le
    rw [sub_nonneg]
    exact div_le_self (by linarith) (by linarith)
  linarith

/-- An affine function that dominates the envelope at its breakpoints dominates it everywhere. -/
private theorem envelope_le_affine (hA : 1 ≤ A) (hδ1 : δ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (h0 : δ ≤ b)
    (h1 : A * ((1 - δ) / (1 + A)) + δ ≤ a * ((1 - δ) / (1 + A)) + b) (h2 : 1 ≤ a * (1 - δ) + b) {x : ℝ} (hx : 0 ≤ x) :
    envelope A δ x ≤ a * x + b := by
  have hA0 : 0 < A := by linarith
  set u := (1 - δ) / (1 + A) with hu
  have hu1 : (1 + A) * u = 1 - δ := by rw [hu]; field_simp
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  rcases le_total x u with h | h
  · refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
    rcases le_total A a with h3 | h3
    · nlinarith
    · nlinarith
  rcases le_total x (1 - δ) with h3 | h3
  · refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
    have e : (1 - δ - x) / A * A = 1 - δ - x := by field_simp
    rcases le_total (1 / A) a with h4 | h4
    · have : (1 - δ - x) / A = u - (x - u) / A := by rw [← hu1]; field_simp; ring
      rw [this]
      have : (x - u) / A ≤ a * (x - u) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right h4 (by linarith)
      nlinarith
    · have : a * (1 - δ - x) ≤ (1 - δ - x) / A := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
      linarith
  · refine (min_le_right _ _).trans ?_
    nlinarith

/-- **The rank factor is the largest value at the three breakpoints of the envelope.** -/
theorem rankSup_eq (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    rankSup γ A δ = max (max (leakBase γ δ / γ) ((γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ)) / (γ + (1 - γ) * ((1 - δ) / (1 + A)))))
      (1 / (γ + (1 - γ) * (1 - δ))) := by
  have hh : 0 < 1 - γ := by linarith
  have hA0 : 0 < A := by linarith
  have hu0 : 0 ≤ (1 - δ) / (1 + A) := div_nonneg (by linarith) (by linarith)
  have hu1 : (1 - δ) / (1 + A) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hd {x : ℝ} (hx : 0 ≤ x) : 0 < γ + (1 - γ) * x := by positivity
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · -- each breakpoint gives one of the three values
    have e0 : envelope A δ 0 = δ := by
      have : δ ≤ 1 - (1 - δ - 0) / A := by
        have : (1 - δ - 0) / A ≤ 1 - δ := by rw [sub_zero]; exact div_le_self (by linarith) hA
        linarith
      rw [envelope, mul_zero, zero_add, min_eq_left this, min_eq_left hδ1]
    have e2 : envelope A δ (1 - δ) = 1 := by
      have : 1 ≤ A * (1 - δ) + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hδ1)]
      rw [envelope, sub_self, zero_div, sub_zero, min_eq_right this, min_self]
    rcases max_choice (max (leakBase γ δ / γ) ((γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ)) / (γ + (1 - γ) * ((1 - δ) / (1 + A)))))
      (1 / (γ + (1 - γ) * (1 - δ))) with h | h
    · rw [h]
      rcases max_choice (leakBase γ δ / γ) ((γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ)) / (γ + (1 - γ) * ((1 - δ) / (1 + A)))) with h' | h'
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h']; simp only [e0, leakBase, mul_zero, add_zero]⟩
      · exact ⟨_, ⟨hu0, hu1⟩, by rw [h']; simp only [envelope_break hA hδ1]⟩
    · exact ⟨1 - δ, ⟨by linarith, by linarith⟩, by rw [h]; simp only [e2]; congr 1; ring⟩
  · rintro _ ⟨x, ⟨hx0, -⟩, rfl⟩
    set B := max (max (leakBase γ δ / γ) ((γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ)) / (γ + (1 - γ) * ((1 - δ) / (1 + A)))))
      (1 / (γ + (1 - γ) * (1 - δ)))
    have b0 : leakBase γ δ ≤ B * γ := (div_le_iff₀ h0).1 ((le_max_left _ _).trans (le_max_left _ _))
    have b1 : γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ) ≤ B * (γ + (1 - γ) * ((1 - δ) / (1 + A))) :=
      (div_le_iff₀ (hd hu0)).1 ((le_max_right _ _).trans (le_max_left _ _))
    have b2 : 1 ≤ B * (γ + (1 - γ) * (1 - δ)) := (div_le_iff₀ (hd (show 0 ≤ 1 - δ by linarith))).1 (le_max_right _ _)
    have hB : 0 ≤ B := by
      have : 0 ≤ leakBase γ δ := by rw [leakBase]; positivity
      by_contra h
      nlinarith
    have key := envelope_le_affine (a := B) (b := (B * γ - γ) / (1 - γ)) hA hδ1 hB
      (by rw [le_div_iff₀ hh]; rw [leakBase] at b0; linarith)
      (by rw [← sub_le_iff_le_add', le_div_iff₀ hh]; linarith)
      (by rw [← sub_le_iff_le_add', le_div_iff₀ hh]; linarith) hx0
    change (γ + (1 - γ) * envelope A δ x) / (γ + (1 - γ) * x) ≤ B
    rw [div_le_iff₀ (hd hx0)]
    have h3 := mul_le_mul_of_nonneg_left key hh.le
    have h4 : (1 - γ) * (B * x + (B * γ - γ) / (1 - γ)) = (1 - γ) * (B * x) + (B * γ - γ) := by field_simp
    linarith

/-- **The least multiplier of one run** for `z ≥ δ`. -/
theorem isLeast_baseSet (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hδ1 : δ < 1) {z : ℝ} (hz : δ ≤ z) :
    IsLeast (baseSet A δ z) (max 1 (A - (z - δ) * (1 + A) / (1 - δ))) := by
  have hu0 : 0 < (1 - δ) / (1 + A) := div_pos (by linarith) (by linarith)
  have hu1 : (1 - δ) / (1 + A) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have e : (z - δ) * (1 + A) / (1 - δ) * ((1 - δ) / (1 + A)) = z - δ := by
    have : 1 - δ ≠ 0 := by linarith
    have : 1 + A ≠ 0 := by linarith
    field_simp
  refine ⟨⟨le_max_left _ _, fun x hx => ?_⟩, fun a ha => max_le ha.1 ?_⟩
  · refine envelope_le_affine hA hδ1.le (zero_le_one.trans (le_max_left _ _)) hz ?_ ?_ hx.1
    · have := mul_le_mul_of_nonneg_right (le_max_right 1 (A - (z - δ) * (1 + A) / (1 - δ))) hu0.le
      rw [sub_mul, e] at this
      linarith
    · have := mul_le_mul_of_nonneg_right (le_max_left 1 (A - (z - δ) * (1 + A) / (1 - δ))) (show 0 ≤ 1 - δ by linarith)
      linarith
  · have h := ha.2 _ ⟨hu0.le, hu1⟩
    rw [envelope_break hA hδ1.le] at h
    refine le_of_mul_le_mul_right ?_ hu0
    rw [sub_mul, e]
    linarith

/-- For `z < δ` no multiplier exists. So Theorem 3 gives no finite parameter for a target `δ' < δ E[K] = δ / γ`. -/
theorem baseSet_eq_empty (hA : 1 ≤ A) (hδ1 : δ ≤ 1) {z : ℝ} (hz : z < δ) : baseSet A δ z = ∅ := by
  refine eq_empty_of_forall_notMem fun a ha => ?_
  have h := ha.2 0 ⟨le_rfl, zero_le_one⟩
  have h1 : δ ≤ envelope A δ 0 := by
    have : (1 - δ - 0) / A ≤ 1 - δ := by rw [sub_zero]; exact div_le_self (by linarith) hA
    exact le_min (le_min (by linarith) (by linarith)) hδ1
  linarith

/-- The closed form of the parameter of Theorem 3. -/
theorem accountantEps_eq (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hδ1 : δ < 1) {δ' : ℝ} (hz : δ ≤ γ * δ') :
    accountantEps γ A δ δ' = Real.log (max 1 (A - (γ * δ' - δ) * (1 + A) / (1 - δ))) + 2 * Real.log
      (max (max (leakBase γ δ / γ) ((γ + (1 - γ) * (A * ((1 - δ) / (1 + A)) + δ)) / (γ + (1 - γ) * ((1 - δ) / (1 + A)))))
        (1 / (γ + (1 - γ) * (1 - δ)))) := by
  rw [accountantEps, (isLeast_baseSet hA hδ hδ1 hz).csInf_eq, rankSup_eq h0 h1 hA hδ hδ1.le]

/-- **The exact parameter for a given target.** Before the flat regime, `log c` is the least `ε' ≥ 0` for which the released output has
the guarantee `(ε', δ')` with `δ' = tunedDelta γ (exp ε) δ c`. -/
theorem isLeast_log_of_tunedDelta {ε c : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hε : 0 < ε) (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (h : c < Real.exp ε * topRatio (Real.exp ε) (leakBase γ δ) ^ 2) :
    IsLeast {ε' | 0 ≤ ε' ∧ TunedGuarantee γ ε δ ε' (tunedDelta γ (Real.exp ε) δ c)} (Real.log c) := by
  have hn : 0 ≤ tunedDelta γ (Real.exp ε) δ c := tunedDelta_nonneg h0 h1 hδ hδ1.le
  refine ⟨⟨Real.log_nonneg hc, ?_⟩, fun ε' hε' => ?_⟩
  · rw [tunedGuarantee_iff h0 h1 hε.le (Real.log_nonneg hc) hδ hδ1.le hn, Real.exp_log (by linarith)]
  · have h2 := (tunedGuarantee_iff h0 h1 hε.le hε'.1 hδ hδ1.le hn).1 hε'.2
    rw [Real.log_le_iff_le_exp (by linarith)]
    by_contra h3
    exact absurd h2 (not_le.2 (tunedDelta_strictAnti h0 h1 (Real.one_lt_exp_iff.2 hε) hδ hδ1 (Real.one_le_exp hε'.1) (not_le.1 h3) h))

/-- The value at `ε' = 0`, for `A > 1`. For `δ = 0` it is `(A - 1) / (A + 1)`, the value of one run. -/
theorem tunedDelta_zero (h0 : 0 < γ) (h1 : γ < 1) (hA : 1 < A) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    tunedDelta γ A δ 1 = (δ + γ * (1 - δ) * ((A - 1) / (A + 1))) / leakBase γ δ := by
  obtain ⟨g0, g1⟩ := leakBase_facts h0 h1 hδ hδ1
  have hr : mixSlope 1 = 1 := mixSlope_eq (by norm_num) (by norm_num)
  have hA1 : 0 < A - 1 := by linarith
  have e1 : mixEnd A 1 (leakBase γ δ) = 1 := by
    rw [mixEnd, hr, one_mul, div_self hA1.ne']
    exact max_eq_right g1
  have e2 : acceptEnd A 1 (leakBase γ δ) = 1 := by
    rw [acceptEnd, e1]
    exact max_eq_left (min_le_left _ _)
  rw [tunedDelta_eq h0 h1 hA le_rfl hδ hδ1, e2, e1, hr]
  have hh : 1 - γ ≠ 0 := by linarith
  have hd : (1 - γ) * (1 - δ) = 1 - leakBase γ δ := by rw [leakBase]; ring
  have e3 : γ / (1 - γ) * (1 + A) * ((A - 1) ^ 3 / (A ^ 2 - 1) ^ 2 * (1 / leakBase γ δ - 1 / 1) +
      (1 / (A * 1 + 1) - 1 / (A * 1 + 1) - 1 * (1 / (1 + A) - 1 / (1 + A)))) =
      γ / (1 - γ) * ((A - 1) / (A + 1)) * ((1 - leakBase γ δ) / leakBase γ δ) := by
    have h2 : A ^ 2 - 1 = (A - 1) * (A + 1) := by ring
    have : A + 1 ≠ 0 := by linarith
    rw [h2]
    field_simp
    ring
  rw [e3, ← hd]
  field_simp

end Accountant

/-! ### The comparison with rational numbers -/

/-- At the parameters of `rational_isGreatest` the accountant gives no finite parameter for a target `δ' < 8/7`, so for no nontrivial
target. -/
theorem accountant_not_applicable {δ' : ℝ} (h : δ' < 8 / 7) : baseSet 8 (1 / 7) (1 / 8 * δ') = ∅ :=
  baseSet_eq_empty (by norm_num) (by norm_num) (by linarith)

/-- **The comparison for `γ = 1/4`, `e^ε = 8`, `δ = 1/7` and the target `δ' = 94/147`.** The least parameter is `log 8`. Theorem 3 of arXiv
2402.13087 gives `log (12337/189)`. At this larger parameter the exact profile is `2/5`. The fraction `12337/189` is larger than `65`. It is
a value of `e^ε'`, and the exact value of `e^ε'` is `8`. The parameters were chosen for simple fractions, and the target `δ'` is far from
practical values. -/
theorem accountant_comparison :
    IsLeast {ε' | 0 ≤ ε' ∧ TunedGuarantee (1 / 4) (Real.log 8) (1 / 7) ε' (94 / 147)} (Real.log 8) ∧
      accountantEps (1 / 4) 8 (1 / 7) (94 / 147) = Real.log (12337 / 189) ∧ Real.log 8 < Real.log (12337 / 189) ∧
      tunedDelta (1 / 4) 8 (1 / 7) (12337 / 189) = 2 / 5 := by
  have hG : leakBase (1 / 4) (1 / 7) = 5 / 14 := by rw [leakBase]; norm_num
  have hρ : topRatio 8 (5 / 14) = 13 / 6 := by rw [topRatio]; norm_num
  have h8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
  have hv : tunedDelta (1 / 4) 8 (1 / 7) 8 = 94 / 147 := by
    rw [tunedDelta_ray (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; norm_num) rfl rfl, hG, mixSlope_eight, sqrt_one']
    norm_num
  refine ⟨?_, ?_, Real.log_lt_log (by norm_num) (by norm_num), ?_⟩
  · have h := isLeast_log_of_tunedDelta (γ := 1 / 4) (ε := Real.log 8) (δ := 1 / 7) (c := 8) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by rw [h8, hG, hρ]; norm_num)
    rwa [h8, hv] at h
  · have e1 : max 1 ((8 : ℝ) - (1 / 4 * (94 / 147) - 1 / 7) * (1 + 8) / (1 - 1 / 7)) = 219 / 28 := by
      rw [max_eq_right (by norm_num)]; norm_num
    have e2 : max (max ((5 / 14 : ℝ) / (1 / 4)) ((1 / 4 + (1 - 1 / 4) * (8 * ((1 - 1 / 7) / (1 + 8)) + 1 / 7)) /
        (1 / 4 + (1 - 1 / 4) * ((1 - 1 / 7) / (1 + 8))))) (1 / (1 / 4 + (1 - 1 / 4) * (1 - 1 / 7))) = 26 / 9 := by
      rw [max_eq_left, max_eq_right] <;> norm_num
    rw [accountantEps_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hG, e1, e2,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  · rw [tunedDelta_flat (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; norm_num), hG]
    norm_num

/-- **The comparison for `γ = 1/8`, `e^ε = 8`, `δ = 1/63` and the target `δ' = 180/343`.** The least parameter is `log 8`. Theorem 3 of
arXiv 2402.13087 gives a parameter larger than `log 126`. The number `126` is a bound for `e^ε'`, and the exact value of `e^ε'` is `8`. The
target `δ'` is far from practical values. -/
theorem accountant_comparison_small_delta :
    IsLeast {ε' | 0 ≤ ε' ∧ TunedGuarantee (1 / 8) (Real.log 8) (1 / 63) ε' (180 / 343)} (Real.log 8) ∧
      accountantEps (1 / 8) 8 (1 / 63) (180 / 343) = Real.log (3935747405 / 31062031) ∧
      Real.log 126 < Real.log (3935747405 / 31062031) := by
  have hG : leakBase (1 / 8) (1 / 63) = 5 / 36 := by rw [leakBase]; norm_num
  have hρ : topRatio 8 (5 / 36) = 293 / 76 := by rw [topRatio]; norm_num
  have h8 : Real.exp (Real.log 8) = 8 := Real.exp_log (by norm_num)
  have hv : tunedDelta (1 / 8) 8 (1 / 63) 8 = 180 / 343 := by
    rw [tunedDelta_ray (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hG, hρ]; norm_num) rfl rfl, hG, mixSlope_eight, sqrt_one']
    norm_num
  refine ⟨?_, ?_, Real.log_lt_log (by norm_num) (by norm_num)⟩
  · have h := isLeast_log_of_tunedDelta (γ := 1 / 8) (ε := Real.log 8) (δ := 1 / 63) (c := 8) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by rw [h8, hG, hρ]; norm_num)
    rwa [h8, hv] at h
  · have e1 : max 1 ((8 : ℝ) - (1 / 8 * (180 / 343) - 1 / 63) * (1 + 8) / (1 - 1 / 63)) = 45845 / 6076 := by
      rw [max_eq_right (by norm_num)]; norm_num
    have e2 : max (max ((5 / 36 : ℝ) / (1 / 8)) ((1 / 8 + (1 - 1 / 8) * (8 * ((1 - 1 / 63) / (1 + 8)) + 1 / 63)) /
        (1 / 8 + (1 - 1 / 8) * ((1 - 1 / 63) / (1 + 8))))) (1 / (1 / 8 + (1 - 1 / 8) * (1 - 1 / 63))) = 586 / 143 := by
      rw [max_eq_left, max_eq_right] <;> norm_num
    rw [accountantEps_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hG, e1, e2,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num

/-- **A target for which no parameter is necessary.** Let `γ = 1/100`, `e^ε = 10001/10000`, `δ = 0` and `δ' = 1/10000`. The released
output has the guarantee `(0, δ')`. Theorem 3 of arXiv 2402.13087 gives a strictly positive parameter. -/
theorem accountant_comparison_zero :
    TunedGuarantee (1 / 100) (Real.log (10001 / 10000)) 0 0 (1 / 10000) ∧ 0 < accountantEps (1 / 100) (10001 / 10000) 0 (1 / 10000) := by
  have hG : leakBase (1 / 100) 0 = 1 / 100 := by rw [leakBase]; norm_num
  constructor
  · rw [tunedGuarantee_iff (by norm_num) (by norm_num) (Real.log_nonneg (by norm_num)) le_rfl le_rfl zero_le_one (by norm_num),
      Real.exp_log (by norm_num), Real.exp_zero, tunedDelta_zero (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one, hG]
    norm_num
  · rw [accountantEps_eq (by norm_num) (by norm_num) (by norm_num) le_rfl zero_lt_one (by norm_num)]
    refine add_pos_of_nonneg_of_pos (Real.log_nonneg (le_max_left _ _)) (mul_pos two_pos (Real.log_pos ?_))
    refine lt_of_lt_of_le ?_ ((le_max_right _ _).trans (le_max_left _ _))
    norm_num

/-- **The least parameter in the last example is zero.** This is `accountant_comparison_zero` as a statement about the least `ε' ≥ 0`. -/
theorem accountant_comparison_zero_isLeast :
    IsLeast {ε' | 0 ≤ ε' ∧ TunedGuarantee (1 / 100) (Real.log (10001 / 10000)) 0 ε' (1 / 10000)} 0 :=
  ⟨⟨le_rfl, accountant_comparison_zero.1⟩, fun _ h => h.1⟩

/-- **The profile does not depend only on `A`, `c` and `G`.** For `A = 8` and `c = 64`, the choices `(γ, δ) = (1/8, 1/7)` and
`(γ, δ) = (1/4, 0)` both give `G = 1/4`. The profile is `4/7` for the first choice and `0` for the second choice. The example is from the audit
report. -/
theorem tunedDelta_not_only_leakBase : leakBase (1 / 8) (1 / 7) = leakBase (1 / 4) 0 ∧
    tunedDelta (1 / 8) 8 (1 / 7) 64 = 4 / 7 ∧ tunedDelta (1 / 4) 8 0 64 = 0 :=
  ⟨by norm_num [leakBase], rational_values.2.2.2 64 (by norm_num),
    (tunedDelta_pure_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

end BestOfKProfile
end DPLean
