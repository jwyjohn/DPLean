import DPLean.PostTraining.ObjectivePerturbationLabels
import DPLean.Prediction.FixedOrderMixing
import DPLean.Selection.KeywordStability
import DPLean.Selection.LimitedDomainVote

/-!
# The private choice of the number of keywords in DP-KSA (`FindBestK`)

**Read this first.** The inequality as printed in Theorem A.11 of arXiv 2602.14374v1 fails for the parameters below when Algorithm 3
uses independent Gumbel noise of the scale `2 / ε`, which is the printed scale. A separate event of the final answer violates the
guarantee that the conversion in the proof of Theorem A.12 gives. This second result reads the shift in Algorithm 2 as a quantile of
the Gaussian law. The scale `4 / ε` agrees with Definition A.7 of the same paper and with earlier FindBestK algorithms
(arXiv 2305.01639v2, Algorithm 6, and arXiv 2511.04332v1, Algorithm 3 and Theorem 8). At that scale the bound of Theorem A.11 holds,
and this file proves it. We have not verified the scale that the reported experiments used. A typographical error is plausible. We did
not find an official implementation or a statement of the authors that establishes if the printed scale was intentional.

The Lean theorems are statements about the definitions of this file. The comparison with the paper is from the referee report
`reviews/codex_scan8_infer_check.md`, Section 5, and from the audit report `reviews/codex_scan9_lean_audit_c3.md`, Section 1.

## The setting

Fix a public query and a public number `N` of responses. Each response is represented by the set of the keywords (tokens) that it
contains. The count of a keyword is the number of responses that contain it (`kwCount`). A keyword that occurs several times in one
response counts once. The relation `ReplaceDocs 1` permits at most one changed response. Then several counts can change, each by at
most one. The proof of Theorem A.12 supplies the earlier step from one replaced database document to at most one changed response.
Lean begins with the collections of responses. The retrieval and the first generation are not in Lean.

Let `H_(k)` be the `k`-th largest count and `d_k = H_(k) - H_(k+1)` (`kwGap`). Let `V` be the size of the vocabulary. `V` and `N` are
different numbers. The privacy theorems use a fixed finite set `K` of candidates with `1 ≤ k < V` and a fixed public regularizer `r`.
Algorithm 3 requires `1 ≤ k < N`. So for `V > N` the Lean theorems permit additional ranks. For `V ≥ N` they cover all ranks of
Algorithm 3, and each gap that Algorithm 3 computes is defined. The two examples use `K = {1, 3}`, which satisfies both restrictions.
Their regularizer is zero on these two ranks and excludes each other rank.

1. `findBestK s r K h` is the choice of `k`. The score of the candidate `k` is `d_k + r k`, where `r` is a public regularizer. The set
   `K` contains the candidates that the regularizer permits. The mechanism adds independent Gumbel noise of scale `s` and releases the
   candidate with the largest noisy score. For `s > 0` and a nonempty `K` this is the softmax law of the scores divided by `s`.
   `findBestK_eq_integral` gives the standard integral for the Gumbel winner.
2. `ksaRelease` uses the released `k` in the propose-test-release step of Algorithm 2 (`kwPTR`, threshold `2`, noise with the standard
   deviation `2 σ`), and it releases the set of the `k` most frequent keywords or a failure symbol.
3. `ksaAnswer` applies a deterministic generator to this output. The query is public and fixed.

There are two observers. In the results about Theorem A.11 the observer sees the selected rank `k`. In the results about Theorem A.12
the observer sees only the final answer and knows the fixed generator.

For `α > 1` and `ε > 0`, `findBestKCost α ε` is the cost that Theorem A.9 displays and that Theorem A.11 invokes. It is the
minimum of `α ε² / 2` and `log ((sinh (α ε) - sinh ((α - 1) ε)) / sinh ε) / (α - 1)`.

## The results

*The printed scale `2 / ε`.*

* `findBestK_example`: `N = 40` and `ε = 2`, so the scale is `1`. One response changes from `{B, C}` to `{A, D}`. The four largest counts
  change from `(30, 20, 20, 9)` to `(31, 19, 19, 10)`. The regularizer permits `k = 1` and `k = 3`. The gaps `(d_1, d_3)` change from
  `(10, 11)` to `(12, 9)`. The two laws on the ranks `(1, 3)` are `(1 / (1 + e), e / (1 + e))` and `(e³ / (1 + e³), 1 / (1 + e³))`.
  The vocabulary can have any finite size of at least four; the other tokens have the count zero. For example, `V = N = 40` is permitted.
* `findBestK_printed_scale_fails`: the inequality of Theorem A.11 as printed fails for these parameters and the order `α = 2`. The
  Rényi divergence is more than `log 10`, and the cost is less than `log 7`. (Numerical values, not Lean theorems: the divergence is
  approximately `2.42878` and the cost is approximately `1.87555`.)
* `findBestK_printed_scale_event`: in the same example the event "`k = 3` is released" has `P > e² Q + 0.35`. So the selection is not
  `2`-differentially private. (Numerical evaluation gives `P - e² Q ≈ 0.38063`.)
* `findBestK_printed_scale_rdp`: with the scale `2 / ε` the inequality holds with the cost of the parameter `2 ε`.

*The scale `4 / ε` (the repair).*

* `findBestK_repair_dp`: the selection step is `ε`-differentially private for the replacement of one response.
* `findBestK_repair_rdp`: the inequality of Theorem A.11 holds with its cost, for each nonempty `K` and each order `α > 1`.
* `findBestK_le`, `findBestK_rdp`: for a general scale `s > 0` the parameter is `4 / s`.
* `finRenyiMoment_le_sinh`, `finRenyiLE_of_ratio`: the step from pure differential privacy to this cost, for `α > 1` and `ε > 0`. The
  two finite laws are strictly positive and normalized, and they satisfy the likelihood-ratio bounds of pure differential privacy in
  both directions.

These theorems prove upper bounds. They do not say that the bounds are optimal.

*The final answer with the printed scale, and with the shift of Algorithm 2 read as a quantile.*

* `ksaAnswer_event`: `N = 80`, the internal selection parameter is `ε = 5`, `σ = 2` and `δ₁ = 10⁻⁶`. The four largest counts change from
  `(61, 31, 31, 1)` to `(62, 30, 30, 2)`, and the gaps `(d_1, d_3)` change from `(30, 30)` to `(32, 28)`. The generator returns true
  exactly when it receives three keywords. It returns false on a failure. The observer sees only this answer. The answer "true" has
  the probabilities `P` and `Q` with `P > e^8 Q + 0.1`. (Numerical evaluation gives `P - e^8 Q ≈ 0.36397`.)
* `ksaAnswer_not_dp`: the statement of Theorem A.12 omits the map from the internal parameters to the final parameters. Its proof
  invokes Theorem A.6 for the conversion. This gives `ε_out = C_α(ε) + α / (2 σ²) + log (1 / δ₂) / (α - 1)` (`ksaEps`), where `C_α(ε)`
  is `findBestKCost α ε`, and the total `δ₁ + δ₂`. For `α = 10` and `δ₂ = 0.000099` we have `ε_out < 8` (`ksaEps_lt_eight`; the
  numerical value is approximately `7.27374`) and `δ₁ + δ₂ = 10⁻⁴`. The final answer is not `(ε_out, 10⁻⁴)`-differentially private. So
  the converted inequality in the proof fails for these parameters.

The two theorems assume that `z` is the `1 - 10⁻⁶` quantile of the standard normal law. Such a `z` exists
(`Curve.exists_stdNormalCDF_eq` in `DPLean.Core.NormalCDF`).

## The proof

*Counterexample.* One term of the order-two moment is `P₃² / Q₃ = e² (1 + e³) / (1 + e)²`. It is more than `10` because
`2.7 < e < 2.72`. The exponential of the cost is at most `e² + e⁻² - 1 < 7`.

*Repair.* One replacement changes each score by at most `2`. With the scale `s`, each weight changes by a factor of at most
`e^(2 / s)`, and the sum of the weights also changes by a factor of at most `e^(2 / s)`. So each probability changes by a factor of at
most `e^(4 / s)`. Definition A.7 of the paper has the exponent `ε q / (2 Δ)`. The sensitivity is `Δ = 2`, so this exponent is `ε q / 4`,
but noise of the scale `2 / ε` gives the exponent `ε q / 2`. For the Rényi cost, the chord inequality for `x ↦ x^α` on
`[e^(-ε), e^ε]` gives the hyperbolic ratio inside the logarithm. This ratio is equal to `cosh ((α - 1/2) ε) / cosh (ε / 2)`. The
inequality `sinh y ≤ y cosh y` for `y ≥ 0` gives the quadratic bound.

*Final answer.* For the first input the two candidates have the probability `1 / 2`, and the test passes with the probability
`Φ(7 - z) ≥ 1 / 2`, because the `1 - 10⁻⁶` quantile `z` is less than `7`. For the second input the candidate `3` has a probability of at
most `e^(-10)`.

## Versions and verdicts (from the referee report, Section 5.1)

| Version and example | Verdict | Reason |
|---|---|---|
| v1, A.11, 40 responses, `ε = 2` | CONFIRMED AS PRINTED FAILS | Printed scale and sensitivity give an RDP violation. |
| v1, A.12, original 80-response example, ordinary `D_2` comparison alone | NOT CONFIRMED | That comparison alone does not establish failure of approximate RDP or final DP. |
| v1, A.12, same example with explicit conversion and final answer | CONFIRMED AS PRINTED FAILS | A final-answer event violates the converted inequality. |
| v1, A.12, additional 80-response example with total `δ = 10⁻⁴` | CONFIRMED AS PRINTED FAILS | The failure persists at a small total delta. |
| v1, A.11 with scale `4 / ε` | NOT CONFIRMED | The conventional exponential-mechanism proof applies. |
| v1, A.10, intended normal quantile, unordered keywords | NOT CONFIRMED | The one-response proof is valid. |
| v1, A.10, literal standard CDF interpretation of the shift | DEPENDS ON A READING | The printed probability equality requires a quantile. |

"NOT CONFIRMED" means that the report did not confirm a failure. The rows about A.12 use the quantile reading.

This file formalizes the A.11 example (report, Section 5.4), the final-answer example with a small total delta (Section 5.6) and the
repaired bound for the selection (Section 5.8). These parts are not in Lean:

* the original example of the second and the third row (Section 5.5), which uses the unusually large total deltas `0.400001` and
  `0.300001`;
* the variant with the candidates `{1, 2, 3}`;
* the calculation with the literal Gaussian CDF as the shift (Section 5.7). The two reports find numerically that the violation of the
  converted inequality persists with this reading.

The audit report found one arXiv version, v1 of 16 February 2026.

## Modelling choices (from the referee report, Section 5.3, and the audit report, Section 1.2)

| Choice | Verdict | Check |
|---|---|---|
| One database document replaced | MATCHES THE PAPER | Appendix A. Lean starts after the reduction to the responses. |
| At most one response changes | MATCHES THE PAPER | After the common responses are matched; the reduction is in the proof of A.12. |
| Several keyword counts change | MATCHES THE PAPER | A response is a set of present tokens. |
| A count increases by at most one | MATCHES THE PAPER | Holds coordinatewise. |
| Two counts increase and two decrease | MATCHES THE PAPER | Replace `{B, C}` by `{A, D}`. |
| Candidate ranks `1 ≤ k < V` | MORE GENERAL for `V ≥ N` | Algorithm 3 uses `1 ≤ k < N`. The examples satisfy both restrictions. |
| `k ∈ {1, 3}` | MATCHES THE PAPER | Regularizer zero on `1` and `3`; a data-independent exclusion of the other ranks is permitted. |
| `k ∈ {1, 2, 3}` | MATCHES THE PAPER | The referee report also checked this variant. It is not in Lean. |
| Larger vocabulary with zero counts | MATCHES THE PAPER | `V ≥ N` defines all printed gaps. The gaps at `1` and `3` do not change. |
| Independent Gumbel draws | STANDARD INTERPRETATION | One draw for each candidate. The printed `2 / ε` is read as the Gumbel scale. |
| Scale `4 / ε` | DIFFERS | This is the repair and the scale used by the earlier sources. |
| Gaussian standard deviation `2 σ` | MATCHES THE PAPER | Algorithm 2. |
| Normal quantile shift | DEPENDS ON A READING | Required by the probability equality in the proof. |
| Unordered selected keywords | MATCHES THE PAPER | The proof uses their set stability. |
| Releasing `k` directly in A.11 | MATCHES THE PAPER | A.11 analyzes `FindBestK`. |
| Observer of the final answer | MATCHES THE PAPER | The selected rank and the intermediate keyword set stay internal. |
| Deterministic generator with one Boolean output (`saysThree`) | PERMITTED SPECIAL CASE | It replaces the language model. |
| Experimental generator realizes these examples | CANNOT TELL | No run-specific evidence. |

Two more choices of the Lean model: a fixed public order of the keywords breaks ties (as in `kwPTR`), and a candidate with the
regularizer `-∞` is a candidate that is not in `K`.

## What stays valid (from the referee report, Section 5.9)

* Each count changes by at most one. Each gap changes by at most two.
* For unordered keyword sets and the quantile reading of the shift, the stability argument with the threshold two and the Gaussian
  Rényi calculation are valid. `kwPTR_approxRenyi` in `DPLean.Selection.KeywordStability` proves the conditional guarantee for each
  fixed order `α > 1`. The conditioning events in its proof do not depend on the order, but the theorem does not state this.
  Definition A.5 of the paper chooses the events before the order.
* The definition of the exponential mechanism and the step from pure to Rényi differential privacy are valid.
* The final generation that uses only privatized information is post-processing.

Theorem 5.1 of the paper relies on the accounting in Appendix A. At the printed sampling scale, the same qualification applies to the
privacy parameters that this accounting gives.

## Limits

* `findBestK_repair_rdp` is about the selection step. The report also proves the repaired final guarantee of Theorem A.12 (Section 5.8).
  That proof is not in Lean.
* The counterexamples are worst-case examples. According to the audit report, the experiments of the paper use `N = 80`, the total
  `δ = 10⁻⁴` and the total `ε` values `1, 2, 3, 5, 8`. The final-answer example has the same `N` and the same total `δ`, and its
  violation persists at the total `ε = 8`. The A.11 example has `N = 40`, which is not the reported number. The two reports did not find
  the complete allocation of the experimental privacy budgets to the selection step and the test. We have not established that an
  evaluated generator gives these collections of responses or this event of the final answer. So the examples do not show a privacy
  failure of a reported experiment.
* For an empty `K` there is no selection law, and `findBestK_repair_dp` says only `0 ≤ 0`. The Rényi theorems assume that `K` is nonempty.
* The interpretation of the integral through independent Gumbel draws uses the usual conditioning argument, which is not in Lean.
* The Rényi statements use the form for finite types (`FinRenyiLE`). `renyiLE_finMeasure_iff` in `DPLean.Prediction.FixedOrderMixing`
  connects it to the form for measures.

## Earlier work

The audit report names these sources.

* The repaired selection guarantee is KNOWN. Algorithm 6 and Theorems 8 and 10 of arXiv 2305.01639v2 (September 2023) already give the
  scale `4 / ε`, the same cost function, and the corresponding pure and Rényi privacy guarantees. Algorithm 3 and Theorem 8 of
  arXiv 2511.04332v1 (November 2025) also give this scale, and its Theorem 7 uses the inverse Gaussian CDF for the shift. The guarantee
  follows easily from the standard argument for the exponential mechanism and the known step from pure to Rényi differential privacy.
* The private choice of `k` through a large gap of a histogram, followed by propose-test-release, is in arXiv 2203.16100 (March 2022).
* The finding about Theorem A.11 is PARTLY KNOWN. The known part is the correct scale. We did not find an earlier public report of the
  explicit violation of the inequality at the printed scale.
* The final-answer example for Theorem A.12: NOT FOUND. We did not find an earlier public report of this violation.

The search was not exhaustive.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace DPLean

/-! ### The model -/

section Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The law of `FindBestK`.** The input is a histogram `h` of keyword counts. The candidate `k ∈ K` has the score `d_k + r k`, where
`d_k = H_(k) - H_(k+1)` is `kwGap h k` and `r` is a public regularizer. The finite set `K` contains the candidates that the
regularizer permits (a candidate with the regularizer `-∞` is not in `K`). The mechanism adds independent Gumbel noise of scale `s`
to each score and releases the candidate with the largest noisy score. Its law is the softmax law of the scores divided by `s`
(`findBestK_eq_integral`). -/
noncomputable def findBestK (s : ℝ) (r : ℕ → ℝ) (K : Finset ℕ) (h : ι → ℕ) : K → ℝ :=
  softmax fun k : K => ((kwGap h k : ℝ) + r k) / s

/-- The Rényi cost for the order `α > 1` and the parameter `ε > 0`. Theorem A.9 of arXiv 2602.14374v1 displays it, and Theorem A.11
invokes it. -/
noncomputable def findBestKCost (α ε : ℝ) : ℝ :=
  min (α * ε ^ 2 / 2) (1 / (α - 1) * Real.log ((Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε))

omit [LinearOrder ι] in
/-- The probability of the candidate `k` as a fraction of exponential weights. -/
theorem findBestK_apply (s : ℝ) (r : ℕ → ℝ) (K : Finset ℕ) (h : ι → ℕ) (k : K) :
    findBestK s r K h k =
      Real.exp (((kwGap h k : ℝ) + r k) / s) / ∑ j ∈ K, Real.exp (((kwGap h j : ℝ) + r j) / s) := by
  rw [findBestK, softmax, ← sum_coe_sort K fun j => Real.exp (((kwGap h j : ℝ) + r j) / s)]

omit [LinearOrder ι] in
/-- `findBestK` is the law of the Gumbel winner: the integral is over the noisy score of `k`, and each other candidate has a
smaller noisy score. -/
theorem findBestK_eq_integral {s : ℝ} (hs : 0 < s) (r : ℕ → ℝ) (K : Finset ℕ) (h : ι → ℕ) (k : K) :
    findBestK s r K h k = ∫ x, gumbelPDF s (x - ((kwGap h k : ℝ) + r k)) *
      ∏ j ∈ K.erase k, gumbelCDF s (x - ((kwGap h j : ℝ) + r j)) := by
  rw [integral_gumbel_win hs (fun j : ℕ => (kwGap h j : ℝ) + r j) k.2, findBestK_apply]

omit [LinearOrder ι] in
theorem findBestK_pos (s : ℝ) (r : ℕ → ℝ) (K : Finset ℕ) (h : ι → ℕ) (k : K) : 0 < findBestK s r K h k :=
  softmax_pos _ k

omit [LinearOrder ι] in
theorem sum_findBestK (s : ℝ) (r : ℕ → ℝ) {K : Finset ℕ} (hK : K.Nonempty) (h : ι → ℕ) : ∑ k, findBestK s r K h k = 1 := by
  have := hK.to_subtype
  exact sum_softmax _

/-- **The sensitivity.** A replacement of one response changes the score of each candidate by at most `2`. -/
theorem findBestK_score_sub_le {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') (r : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hV : k < Fintype.card ι) :
    |((kwGap (kwCount R) k : ℝ) + r k) - ((kwGap (kwCount R') k : ℝ) + r k)| ≤ 2 := by
  have a : (kwGap (kwCount R) k : ℝ) ≤ kwGap (kwCount R') k + 2 := by exact_mod_cast kwGap_le_add hk hV hR.count
  have b : (kwGap (kwCount R') k : ℝ) ≤ kwGap (kwCount R) k + 2 := by exact_mod_cast kwGap_le_add hk hV hR.symm.count
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Model

/-! ### From a bounded ratio to the Rényi cost -/

section Cost

/-- `sinh y ≤ y cosh y` for `y ≥ 0`. -/
private theorem sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x =>
    (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by simp)
  have hm : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp at this
  linarith

/-- `cosh u / cosh v ≤ exp ((u² - v²) / 2)` for `0 ≤ v ≤ u`. -/
private theorem cosh_le_mul_exp {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) :
    Real.cosh u ≤ Real.cosh v * Real.exp ((u ^ 2 - v ^ 2) / 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.cosh x * Real.exp (-x ^ 2 / 2))
      ((Real.sinh x - x * Real.cosh x) * Real.exp (-x ^ 2 / 2)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).fun_neg).div_const 2).congr_deriv (by norm_num; ring)
    exact ((Real.hasDerivAt_cosh x).mul h1.exp).congr_deriv (by ring)
  have hm : AntitoneOn (fun x => Real.cosh x * Real.exp (-x ^ 2 / 2)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (sinh_le_mul_cosh (le_of_lt hx))) (Real.exp_pos _).le
  have h := hm (Set.mem_Ici.2 hv) (Set.mem_Ici.2 (hv.trans huv)) huv
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (u ^ 2 / 2)).le
  simp only [mul_assoc, ← Real.exp_add] at h2
  rw [show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one,
    show -v ^ 2 / 2 + u ^ 2 / 2 = (u ^ 2 - v ^ 2) / 2 by ring] at h2
  exact h2

/-- The hyperbolic expression of the cost as a ratio of two values of `cosh`. -/
private theorem sinh_ratio_eq {α ε : ℝ} (hε : 0 < ε) :
    (Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε = Real.cosh ((α - 1 / 2) * ε) / Real.cosh (ε / 2) := by
  have h1 : α * ε = (α - 1 / 2) * ε + ε / 2 := by ring
  have h2 : (α - 1) * ε = (α - 1 / 2) * ε - ε / 2 := by ring
  have h3 : Real.sinh ε = 2 * Real.sinh (ε / 2) * Real.cosh (ε / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
  have h4 : 0 < Real.sinh (ε / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h5 := Real.cosh_pos (ε / 2)
  rw [h1, h2, h3, Real.sinh_add, Real.sinh_sub]
  field_simp
  ring

/-- The hyperbolic expression is positive and at most `exp (α (α - 1) ε² / 2)`. -/
private theorem sinh_ratio_bounds {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    0 < (Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε ∧
      (Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε ≤ Real.exp ((α - 1) * (α * ε ^ 2 / 2)) := by
  rw [sinh_ratio_eq hε]
  refine ⟨div_pos (Real.cosh_pos _) (Real.cosh_pos _), (div_le_iff₀ (Real.cosh_pos _)).2 ?_⟩
  rw [mul_comm (Real.exp _)]
  refine (cosh_le_mul_exp (by linarith) (by nlinarith : ε / 2 ≤ (α - 1 / 2) * ε)).trans (le_of_eq ?_)
  congr 2; ring

variable {Ω : Type*} [Fintype Ω]

/-- **From pure differential privacy to the Rényi moment.** If the ratio of two positive laws is between `e^(-ε)` and `e^ε`, then the
moment of the order `α > 1` is at most the hyperbolic expression. The proof is the chord inequality for `x ↦ x^α`. -/
theorem finRenyiMoment_le_sinh {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) {p q : Ω → ℝ} (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) (h1 : ∀ x, p x ≤ Real.exp ε * q x) (h2 : ∀ x, q x ≤ Real.exp ε * p x) :
    finRenyiMoment α p q ≤ (Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε := by
  set a := Real.exp (-ε) with ha
  set b := Real.exp ε with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hab1 : a * b = 1 := by rw [ha, hb, ← Real.exp_add]; simp
  have hab : a < b := Real.exp_lt_exp.2 (by linarith)
  have hba : 0 < b - a := sub_pos.2 hab
  -- the chord inequality at each point
  have key : ∀ x, p x ^ α * q x ^ (1 - α) ≤
      ((b * q x - p x) * a ^ α + (p x - a * q x) * b ^ α) / (b - a) := fun x => by
    have hqx := hq x
    have l1 : a * q x ≤ p x := by
      have := mul_le_mul_of_nonneg_left (h2 x) ha0.le
      rwa [← mul_assoc, hab1, one_mul] at this
    have hc := (convexOn_rpow hα.le).2 (Set.mem_Ici.2 ha0.le) (Set.mem_Ici.2 (ha0.trans hab).le)
      (div_nonneg (sub_nonneg.2 (h1 x)) (by positivity : 0 ≤ (b - a) * q x))
      (div_nonneg (sub_nonneg.2 l1) (by positivity : 0 ≤ (b - a) * q x)) (by field_simp; ring)
    simp only [smul_eq_mul] at hc
    have e1 : (b * q x - p x) / ((b - a) * q x) * a + (p x - a * q x) / ((b - a) * q x) * b = p x / q x := by
      field_simp; ring
    rw [e1, Real.div_rpow (hp x).le hqx.le] at hc
    have hm := mul_le_mul_of_nonneg_left hc hqx.le
    have e2 : q x * (p x ^ α / q x ^ α) = p x ^ α * q x ^ (1 - α) := by
      rw [Real.rpow_sub hqx, Real.rpow_one]; ring
    rw [e2] at hm
    refine hm.trans (le_of_eq ?_)
    field_simp
  refine (sum_le_sum fun x _ => key x).trans (le_of_eq ?_)
  rw [← sum_div, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1, hq1]
  have e1 : a ^ α = Real.exp (-(α * ε)) := by rw [ha, ← Real.exp_mul]; congr 1; ring
  have e2 : b ^ α = Real.exp (α * ε) := by rw [hb, ← Real.exp_mul]; congr 1; ring
  have e3 : Real.exp ((α - 1) * ε) = Real.exp (α * ε) * a := by rw [ha, ← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-((α - 1) * ε)) = Real.exp (-(α * ε)) * b := by rw [hb, ← Real.exp_add]; congr 1; ring
  rw [e1, e2, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, e3, e4, ← ha, ← hb]
  field_simp
  ring

/-- **From pure differential privacy to the displayed Rényi cost.** -/
theorem finRenyiLE_of_ratio {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) {p q : Ω → ℝ} (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) (h1 : ∀ x, p x ≤ Real.exp ε * q x) (h2 : ∀ x, q x ≤ Real.exp ε * p x) :
    FinRenyiLE α (findBestKCost α ε) p q := by
  refine ⟨fun x hx => absurd hx (hq x).ne', (finRenyiMoment_le_sinh hα hε hq hp hp1 hq1 h1 h2).trans ?_⟩
  obtain ⟨h3, h4⟩ := sinh_ratio_bounds hα hε
  unfold findBestKCost
  rcases min_choice (α * ε ^ 2 / 2)
    (1 / (α - 1) * Real.log ((Real.sinh (α * ε) - Real.sinh ((α - 1) * ε)) / Real.sinh ε)) with h | h <;> rw [h]
  · exact h4
  · rw [← mul_assoc, mul_one_div_cancel (by linarith : α - 1 ≠ 0), one_mul, Real.exp_log h3]

end Cost

/-! ### The guarantee for a general scale, and the repair -/

section Repair

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Pure differential privacy for the scale `s`.** For a replacement of one response each probability changes by a factor of at
most `e^(4 / s)`. -/
theorem findBestK_le {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') {s : ℝ} (hs : 0 < s) (r : ℕ → ℝ) {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ k < Fintype.card ι) (k : K) :
    findBestK s r K (kwCount R) k ≤ Real.exp (4 / s) * findBestK s r K (kwCount R') k := by
  have hw : ∀ {A B : Fin N → Finset ι}, ReplaceDocs 1 A B → ∀ j ∈ K, Real.exp (((kwGap (kwCount A) j : ℝ) + r j) / s) ≤
      Real.exp (2 / s) * Real.exp (((kwGap (kwCount B) j : ℝ) + r j) / s) := by
    intro A B hAB j hj
    rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
    have := (abs_le.1 (findBestK_score_sub_le hAB r (hK j hj).1 (hK j hj).2)).2
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hpos : ∀ A : Fin N → Finset ι, 0 < ∑ j ∈ K, Real.exp (((kwGap (kwCount A) j : ℝ) + r j) / s) := fun A =>
    sum_pos (fun _ _ => Real.exp_pos _) ⟨k, k.2⟩
  have hZ : ∑ j ∈ K, Real.exp (((kwGap (kwCount R') j : ℝ) + r j) / s) ≤
      Real.exp (2 / s) * ∑ j ∈ K, Real.exp (((kwGap (kwCount R) j : ℝ) + r j) / s) := by
    rw [mul_sum]; exact sum_le_sum fun j hj => hw hR.symm j hj
  rw [findBestK_apply, findBestK_apply, ← mul_div_assoc, div_le_div_iff₀ (hpos R) (hpos R')]
  have e : Real.exp (4 / s) = Real.exp (2 / s) * Real.exp (2 / s) := by rw [← Real.exp_add]; congr 1; ring
  rw [e]
  refine (mul_le_mul (hw hR k k.2) hZ (hpos R').le (by positivity)).trans (le_of_eq (by ring))

/-- **The Rényi guarantee for the scale `s`**: the displayed cost with the parameter `4 / s`. -/
theorem findBestK_rdp {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') {s : ℝ} (hs : 0 < s) (r : ℕ → ℝ) {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ k < Fintype.card ι) (hne : K.Nonempty) {α : ℝ} (hα : 1 < α) :
    FinRenyiLE α (findBestKCost α (4 / s)) (findBestK s r K (kwCount R)) (findBestK s r K (kwCount R')) :=
  finRenyiLE_of_ratio hα (by positivity) (findBestK_pos _ _ _ _) (findBestK_pos _ _ _ _) (sum_findBestK _ _ hne _)
    (sum_findBestK _ _ hne _) (findBestK_le hR hs r hK) (findBestK_le hR.symm hs r hK)

/-- **The repair, pure differential privacy.** With the scale `4 / ε` the selection step is `ε`-differentially private for the
replacement of one response: for each set `S` of candidates. -/
theorem findBestK_repair_dp {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℝ)
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k ∧ k < Fintype.card ι) (S : Finset K) :
    ∑ k ∈ S, findBestK (4 / ε) r K (kwCount R) k ≤ Real.exp ε * ∑ k ∈ S, findBestK (4 / ε) r K (kwCount R') k := by
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h := findBestK_le hR (by positivity : 0 < 4 / ε) r hK k
  rwa [div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)] at h

/-- **The repair, Rényi differential privacy.** With the scale `4 / ε` the inequality of Theorem A.11 holds with its cost, for
each nonempty `K` and each order `α > 1`. -/
theorem findBestK_repair_rdp {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℝ)
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k ∧ k < Fintype.card ι) (hne : K.Nonempty) {α : ℝ} (hα : 1 < α) :
    FinRenyiLE α (findBestKCost α ε) (findBestK (4 / ε) r K (kwCount R)) (findBestK (4 / ε) r K (kwCount R')) := by
  have h := findBestK_rdp hR (by positivity : 0 < 4 / ε) r hK hne hα
  rwa [div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)] at h

/-- **The valid cost of the printed scale.** With the scale `2 / ε` the inequality holds with the cost of the parameter `2 ε`. -/
theorem findBestK_printed_scale_rdp {N : ℕ} {R R' : Fin N → Finset ι} (hR : ReplaceDocs 1 R R') {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℝ)
    {K : Finset ℕ} (hK : ∀ k ∈ K, 1 ≤ k ∧ k < Fintype.card ι) (hne : K.Nonempty) {α : ℝ} (hα : 1 < α) :
    FinRenyiLE α (findBestKCost α (2 * ε)) (findBestK (2 / ε) r K (kwCount R)) (findBestK (2 / ε) r K (kwCount R')) := by
  have h := findBestK_rdp hR (by positivity : 0 < 2 / ε) r hK hne hα
  rwa [show 4 / (2 / ε) = 2 * ε by field_simp; norm_num] at h

end Repair

/-! ### Example data sets -/

section Example

/-- `N` responses over the four keywords `0, 1, 2, 3` (the keywords `A, B, C, D` of the report). The last response is `L`. Of the other
responses, the first `c j` contain the keyword `j`. -/
def fourDocs (N : ℕ) (c : Fin 4 → ℕ) (L : Finset (Fin 4)) (n : Fin N) : Finset (Fin 4) :=
  if (n : ℕ) + 1 = N then L else univ.filter fun j => (n : ℕ) < c j

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The same responses in a larger vocabulary. The other tokens have the count zero. -/
def embedDocs {N : ℕ} (e : Fin 4 ↪ ι) (R : Fin N → Finset (Fin 4)) (n : Fin N) : Finset ι := (R n).map e

omit [Fintype ι] in
private theorem replaceDocs_embed {N : ℕ} (e : Fin 4 ↪ ι) (c : Fin 4 → ℕ) (L L' : Finset (Fin 4)) :
    ReplaceDocs 1 (embedDocs e (fourDocs N c L)) (embedDocs e (fourDocs N c L')) := by
  refine card_le_one.2 fun n hn m hm => ?_
  have h : ∀ n : Fin N, embedDocs e (fourDocs N c L) n ≠ embedDocs e (fourDocs N c L') n → (n : ℕ) + 1 = N := by
    intro n h
    by_contra h1
    exact h (by simp [embedDocs, fourDocs, h1])
  have h1 := h n (by simpa using hn)
  have h2 := h m (by simpa using hm)
  exact Fin.ext (by omega)

/-- Tokens with the count zero do not change the first gaps. -/
private theorem kwGap_embed {N : ℕ} (e : Fin 4 ↪ ι) (R : Fin N → Finset (Fin 4)) {k : ℕ} (hk : 1 ≤ k) (hk4 : k < 4) :
    kwGap (kwCount (embedDocs e R)) k = kwGap (kwCount R) k := by
  have hc : 4 ≤ Fintype.card ι := by simpa using Fintype.card_le_of_embedding e
  have h1 : ∀ j, kwCount (embedDocs e R) (e j) = kwCount R j := fun j => by simp [kwCount, embedDocs]
  have h2 : ∀ i, (∀ j, e j ≠ i) → kwCount (embedDocs e R) i = 0 := fun i hi => by
    simp [kwCount, embedDocs, hi]
  have h3 : ∀ m, 1 ≤ m → m ≤ 4 → kthCount (kwCount (embedDocs e R)) m = kthCount (kwCount R) m := by
    intro m hm hm4
    refine eq_of_forall_le_iff fun t => ?_
    rw [le_kthCount_iff hm (hm4.trans hc), le_kthCount_iff hm (by simpa using hm4)]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [Nat.zero_le, filter_true, card_univ, Fintype.card_fin]
      exact iff_of_true (hm4.trans hc) hm4
    · have : ({i | t ≤ kwCount (embedDocs e R) i} : Finset ι) = ({j | t ≤ kwCount R j} : Finset (Fin 4)).map e := by
        ext i
        simp only [mem_filter_univ, mem_map]
        constructor
        · intro hi
          by_contra hne
          have := h2 i fun j hj => hne ⟨j, by rw [← h1, hj]; exact hi, hj⟩
          omega
        · rintro ⟨j, hj, rfl⟩
          rwa [h1]
      rw [this, card_map]
  rw [kwGap, kwGap, h3 k hk hk4.le, h3 (k + 1) (by omega) (by omega)]

private theorem gaps_example40 :
    kwCount (fourDocs 40 ![30, 19, 19, 9] {1, 2}) = ![30, 20, 20, 9] ∧
    kwCount (fourDocs 40 ![30, 19, 19, 9] {0, 3}) = ![31, 19, 19, 10] ∧
    kwGap ![30, 20, 20, 9] 1 = 10 ∧ kwGap ![30, 20, 20, 9] 3 = 11 ∧
    kwGap ![31, 19, 19, 10] 1 = 12 ∧ kwGap ![31, 19, 19, 10] 3 = 9 := by
  decide +kernel

private theorem gaps_example80 :
    kwCount (fourDocs 80 ![61, 30, 30, 1] {1, 2}) = ![61, 31, 31, 1] ∧
    kwCount (fourDocs 80 ![61, 30, 30, 1] {0, 3}) = ![62, 30, 30, 2] ∧
    kwGap ![61, 31, 31, 1] 1 = 30 ∧ kwGap ![61, 31, 31, 1] 3 = 30 ∧
    kwGap ![62, 30, 30, 2] 1 = 32 ∧ kwGap ![62, 30, 30, 2] 3 = 28 := by
  decide +kernel

omit [LinearOrder ι] in
/-- The law on the two candidates `1` and `3`, without a regularizer. -/
private theorem findBestK_one_three (s : ℝ) (h : ι → ℕ) :
    findBestK s 0 {1, 3} h ⟨1, by simp⟩ =
        Real.exp (kwGap h 1 / s) / (Real.exp (kwGap h 1 / s) + Real.exp (kwGap h 3 / s)) ∧
      findBestK s 0 {1, 3} h ⟨3, by simp⟩ =
        Real.exp (kwGap h 3 / s) / (Real.exp (kwGap h 1 / s) + Real.exp (kwGap h 3 / s)) := by
  constructor <;> rw [findBestK_apply, sum_pair (by norm_num)] <;> simp

end Example

/-! ### Theorem A.11 with the printed scale -/

section Counterexample

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The example with 40 responses.** For each vocabulary with four or more tokens there are two collections of 40 responses that
differ in one response, with the gaps `(d_1, d_3) = (10, 11)` and `(12, 9)`. With `ε = 2` the printed scale is `2 / ε = 1`, and the
candidate `3` has the probabilities `e / (1 + e)` and `1 / (1 + e³)`. -/
theorem findBestK_example (hV : 4 ≤ Fintype.card ι) :
    ∃ R R' : Fin 40 → Finset ι, ReplaceDocs 1 R R' ∧
      kwGap (kwCount R) 1 = 10 ∧ kwGap (kwCount R) 3 = 11 ∧ kwGap (kwCount R') 1 = 12 ∧ kwGap (kwCount R') 3 = 9 ∧
      findBestK (2 / 2) 0 {1, 3} (kwCount R) ⟨1, by simp⟩ = 1 / (1 + Real.exp 1) ∧
      findBestK (2 / 2) 0 {1, 3} (kwCount R) ⟨3, by simp⟩ = Real.exp 1 / (1 + Real.exp 1) ∧
      findBestK (2 / 2) 0 {1, 3} (kwCount R') ⟨1, by simp⟩ = Real.exp 3 / (1 + Real.exp 3) ∧
      findBestK (2 / 2) 0 {1, 3} (kwCount R') ⟨3, by simp⟩ = 1 / (1 + Real.exp 3) := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hV)
  obtain ⟨c, c', g1, g3, g1', g3'⟩ := gaps_example40
  have a1 := (kwGap_embed e (fourDocs 40 ![30, 19, 19, 9] {1, 2}) (k := 1) le_rfl (by norm_num)).trans (c ▸ g1)
  have a3 := (kwGap_embed e (fourDocs 40 ![30, 19, 19, 9] {1, 2}) (k := 3) (by norm_num) (by norm_num)).trans (c ▸ g3)
  have b1 := (kwGap_embed e (fourDocs 40 ![30, 19, 19, 9] {0, 3}) (k := 1) le_rfl (by norm_num)).trans (c' ▸ g1')
  have b3 := (kwGap_embed e (fourDocs 40 ![30, 19, 19, 9] {0, 3}) (k := 3) (by norm_num) (by norm_num)).trans (c' ▸ g3')
  have s1 : Real.exp 11 = Real.exp 10 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have s2 : Real.exp 12 = Real.exp 9 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have p1 := Real.exp_pos 1
  have p3 := Real.exp_pos 3
  have p9 := Real.exp_pos 9
  have p10 := Real.exp_pos 10
  refine ⟨_, _, replaceDocs_embed e ![30, 19, 19, 9] {1, 2} {0, 3}, a1, a3, b1, b3, ?_, ?_, ?_, ?_⟩
  · rw [(findBestK_one_three _ _).1, a1, a3]; norm_num; rw [s1]; field_simp
  · rw [(findBestK_one_three _ _).2, a1, a3]; norm_num; rw [s1]; field_simp
  · rw [(findBestK_one_three _ _).1, b1, b3]; norm_num; rw [s2]; field_simp; ring
  · rw [(findBestK_one_three _ _).2, b1, b3]; norm_num; rw [s2]; field_simp; ring

private theorem exp_one_bounds : 2.7 < Real.exp 1 ∧ Real.exp 1 < 2.72 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private theorem exp_nat_eq (n : ℕ) : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]

/-- The displayed cost for the order `2` and `ε = 2` is less than `log 7`. -/
theorem findBestKCost_two_two : findBestKCost 2 2 < Real.log 7 := by
  refine (min_le_right _ _).trans_lt ?_
  norm_num
  have h2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.2 (by norm_num)
  have e4 : Real.sinh 4 = 2 * Real.sinh 2 * Real.cosh 2 := by rw [← Real.sinh_two_mul]; norm_num
  have e : (Real.sinh 4 - Real.sinh 2) / Real.sinh 2 = 2 * Real.cosh 2 - 1 := by rw [e4]; field_simp
  have hc := Real.one_le_cosh 2
  rw [e]
  refine Real.log_lt_log (by linarith) ?_
  -- `e² + e⁻² < 8`
  obtain ⟨l, u⟩ := exp_one_bounds
  have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by exact_mod_cast exp_nat_eq 2
  have h3 : Real.exp 2 < 7.4 := by rw [e2]; nlinarith
  have h4 : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by rw [e2]; nlinarith)
  rw [Real.cosh_eq]
  linarith

/-- **The inequality of Theorem A.11 as printed fails for these parameters.** The scale is the printed one, `2 / ε`, with `ε = 2`. The
order is `α = 2`, there are 40 responses, the regularizer permits the candidates `1` and `3`, and the vocabulary has four or more
tokens. One response changes. The divergence is more than `log 10`, and the cost is less than `log 7`. -/
theorem findBestK_printed_scale_fails (hV : 4 ≤ Fintype.card ι) :
    ∃ R R' : Fin 40 → Finset ι, ReplaceDocs 1 R R' ∧ findBestKCost 2 2 < Real.log 7 ∧
      Real.log 10 < finRenyiDiv 2 (findBestK (2 / 2) 0 {1, 3} (kwCount R)) (findBestK (2 / 2) 0 {1, 3} (kwCount R')) ∧
      ¬ FinRenyiLE 2 (findBestKCost 2 2) (findBestK (2 / 2) 0 {1, 3} (kwCount R))
        (findBestK (2 / 2) 0 {1, 3} (kwCount R')) := by
  obtain ⟨R, R', hR, -, -, -, -, -, hP, -, hQ⟩ := findBestK_example hV
  have hdiv : Real.log 10 <
      finRenyiDiv 2 (findBestK (2 / 2) 0 {1, 3} (kwCount R)) (findBestK (2 / 2) 0 {1, 3} (kwCount R')) := by
    have hM : 10 < finRenyiMoment 2 (findBestK (2 / 2) 0 {1, 3} (kwCount R)) (findBestK (2 / 2) 0 {1, 3} (kwCount R')) := by
      refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => findBestK (2 / 2) 0 {1, 3} (kwCount R) x ^ (2 : ℝ) *
        findBestK (2 / 2) 0 {1, 3} (kwCount R') x ^ (1 - 2 : ℝ)) (fun x _ => mul_nonneg
          (Real.rpow_nonneg (findBestK_pos _ _ _ _ x).le _) (Real.rpow_nonneg (findBestK_pos _ _ _ _ x).le _))
        (mem_univ ⟨3, by simp⟩))
      rw [hP, hQ, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
      obtain ⟨l, u⟩ := exp_one_bounds
      have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by exact_mod_cast exp_nat_eq 3
      rw [e3, one_div, inv_inv, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      set E := Real.exp 1
      have h2 : 7.29 < E ^ 2 := by nlinarith
      have h3 : 19.6 < E ^ 3 := by nlinarith
      nlinarith
    rw [finRenyiDiv, show (2 - 1 : ℝ) = 1 by norm_num, div_one]
    exact Real.log_lt_log (by norm_num) hM
  have : Nonempty ({1, 3} : Finset ℕ) := ⟨⟨1, by simp⟩⟩
  refine ⟨R, R', hR, findBestKCost_two_two, hdiv, fun h => ?_⟩
  rw [finRenyiLE_iff_div (by norm_num) _ (findBestK_pos _ _ _ _) (findBestK_pos _ _ _ _)] at h
  have h7 : Real.log 7 < Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [findBestKCost_two_two]

/-- The same example as a statement about the event "the candidate `3` is released": the printed scale with `ε = 2` does not give
pure `2`-differential privacy, and the advantage is more than `0.35`. -/
theorem findBestK_printed_scale_event (hV : 4 ≤ Fintype.card ι) :
    ∃ R R' : Fin 40 → Finset ι, ReplaceDocs 1 R R' ∧
      Real.exp 2 * findBestK (2 / 2) 0 {1, 3} (kwCount R') ⟨3, by simp⟩ + 0.35 <
        findBestK (2 / 2) 0 {1, 3} (kwCount R) ⟨3, by simp⟩ := by
  obtain ⟨R, R', hR, -, -, -, -, -, hP, -, hQ⟩ := findBestK_example hV
  refine ⟨R, R', hR, ?_⟩
  obtain ⟨l, u⟩ := exp_one_bounds
  have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by exact_mod_cast exp_nat_eq 2
  have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by exact_mod_cast exp_nat_eq 3
  rw [hP, hQ, e2, e3]
  set E := Real.exp 1
  have h1 : E ^ 2 * (1 / (1 + E ^ 3)) < 0.371 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    have h2 : 7.29 < E ^ 2 := by nlinarith
    nlinarith
  have h2 : 0.729 < E / (1 + E) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith

end Counterexample

/-! ### The complete mechanism and Theorem A.12 -/

section Answer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {N : ℕ}

/-- **The release of the keywords in DP-KSA.** Choose `k` with `findBestK` (scale `s`). Then use propose-test-release with the
threshold `2` and noise of the standard deviation `2 σ` for the set of the `k` most frequent keywords (`kwPTR`). -/
noncomputable def ksaRelease (s σ z : ℝ) (r : ℕ → ℝ) (K : Finset ℕ) (R : Fin N → Finset ι) : Measure (KwRelease ι) :=
  ∑ k : K, ENNReal.ofReal (findBestK s r K (kwCount R) k) • kwPTR 2 σ z k R

/-- **The final answer.** The generator `g` sees the released keywords (or the failure symbol) and the fixed public query. -/
noncomputable def ksaAnswer {A : Type*} [MeasurableSpace A] (g : KwRelease ι → A) (s σ z : ℝ) (r : ℕ → ℝ) (K : Finset ℕ)
    (R : Fin N → Finset ι) : Measure A := (ksaRelease s σ z r K R).map g

/-- The generator of the example: its answer says whether the input contains exactly three keywords. -/
def saysThree : KwRelease ι → Bool
  | .fail => false
  | .set S => decide (S.card = 3)

omit [Fintype ι] [LinearOrder ι] in
private theorem saysThree_set (S : Finset ι) : saysThree (.set S) = true ↔ S.card = 3 := by simp [saysThree]

/-- The probability that the answer says "three keywords", as a sum over the two candidates. -/
private theorem answer_three (s σ z : ℝ) (R : Fin N → Finset ι) (hV : 4 ≤ Fintype.card ι) :
    ksaAnswer saysThree s σ z 0 {1, 3} R {true} =
      ENNReal.ofReal (findBestK s 0 {1, 3} (kwCount R) ⟨3, by simp⟩) * kwPTR 2 σ z 3 R (saysThree ⁻¹' {true}) := by
  have h0 : kwPTR 2 σ z 1 R (saysThree ⁻¹' {true}) = 0 := by
    have hm : Measurable fun w : ℝ => if (2 : ℝ) < max (2 : ℝ) (kwGap (kwCount R) 1 : ℝ) + 2 * σ * w - 2 * σ * z then
        KwRelease.set (topKw (kwCount R) 1) else .fail :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
    rw [kwPTR, Measure.map_apply hm (MeasurableSet.of_discrete)]
    refine measure_mono_null (fun w hw => ?_) measure_empty
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff] at hw
    split_ifs at hw
    · rw [saysThree_set, card_topKw _ (by omega)] at hw; omega
    · simp [saysThree] at hw
  rw [ksaAnswer, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), ksaRelease,
    Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [sum_eq_single (⟨3, by simp⟩ : ({1, 3} : Finset ℕ))]
  · rintro ⟨k, hk⟩ - hne
    have : k = 1 := by
      rcases mem_insert.1 hk with h | h
      · exact h
      · exact absurd (Subtype.ext (mem_singleton.1 h)) hne
    subst this
    rw [h0, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- The `1 - 10⁻⁶` quantile of the standard normal law is less than `7`. -/
private theorem quantile_lt_seven {z : ℝ} (hz : Curve.stdNormalCDF (-z) = ENNReal.ofReal (1 / 1000000)) : z < 7 := by
  by_contra h
  rw [not_lt] at h
  have h1 := (Curve.stdNormalCDF_mono (neg_le_neg h)).trans (LabelObjective.stdNormalCDF_neg_le_exp (by norm_num : (0 : ℝ) ≤ 7))
  rw [hz, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h1
  have h2 : Real.exp (-7 ^ 2 / 2) ≤ Real.exp (-(20 : ℕ)) := Real.exp_le_exp.2 (by norm_num)
  have h3 : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := by gcongr; linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, exp_nat_eq] at h2
  have h4 : (Real.exp 1 ^ 20)⁻¹ ≤ ((2 : ℝ) ^ 20)⁻¹ := inv_anti₀ (by positivity) h3
  norm_num at h1 h2 h4
  linarith

private theorem half_le_stdNormalCDF {t : ℝ} (ht : 0 ≤ t) : ENNReal.ofReal (1 / 2) ≤ Curve.stdNormalCDF t := by
  refine le_trans ?_ (Curve.stdNormalCDF_mono ht)
  have h := Curve.stdNormalCDF_neg 0
  rw [neg_zero] at h
  have h1 : Curve.stdNormalCDF 0 + Curve.stdNormalCDF 0 = 1 := by
    nth_rw 1 [h]; exact tsub_add_cancel_of_le (Curve.stdNormalCDF_le_one 0)
  rw [← two_mul] at h1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  exact (ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])).ge

/-- **An event for the final answer.** There are 80 responses, `ε = 5` with the printed scale `2 / ε`, `σ = 2` and `δ₁ = 10⁻⁶` (`z` is the
`1 - δ₁` quantile). For each vocabulary with four or more tokens there are two collections that differ in one response, for which the
answer "three keywords" has the probabilities `P` and `Q` with `P > e^8 Q + 0.1`. -/
theorem ksaAnswer_event (hV : 4 ≤ Fintype.card ι) {z : ℝ} (hz : Curve.stdNormalCDF (-z) = ENNReal.ofReal (1 / 1000000)) :
    ∃ R R' : Fin 80 → Finset ι, ReplaceDocs 1 R R' ∧
      ENNReal.ofReal (Real.exp 8) * ksaAnswer saysThree (2 / 5) 2 z 0 {1, 3} R' {true} + ENNReal.ofReal (1 / 10) <
        ksaAnswer saysThree (2 / 5) 2 z 0 {1, 3} R {true} := by
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hV)
  obtain ⟨c, c', g1, g3, g1', g3'⟩ := gaps_example80
  have a1 := (kwGap_embed e (fourDocs 80 ![61, 30, 30, 1] {1, 2}) (k := 1) le_rfl (by norm_num)).trans (c ▸ g1)
  have a3 := (kwGap_embed e (fourDocs 80 ![61, 30, 30, 1] {1, 2}) (k := 3) (by norm_num) (by norm_num)).trans (c ▸ g3)
  have b1 := (kwGap_embed e (fourDocs 80 ![61, 30, 30, 1] {0, 3}) (k := 1) le_rfl (by norm_num)).trans (c' ▸ g1')
  have b3 := (kwGap_embed e (fourDocs 80 ![61, 30, 30, 1] {0, 3}) (k := 3) (by norm_num) (by norm_num)).trans (c' ▸ g3')
  refine ⟨_, _, replaceDocs_embed e ![61, 30, 30, 1] {1, 2} {0, 3}, ?_⟩
  rw [answer_three _ _ _ _ hV, answer_three _ _ _ _ hV]
  set R := embedDocs e (fourDocs 80 ![61, 30, 30, 1] {1, 2})
  set R' := embedDocs e (fourDocs 80 ![61, 30, 30, 1] {0, 3})
  -- the first input: the two candidates have the same probability, and the test passes with the probability `Φ(7 - z) ≥ 1 / 2`
  have hP : findBestK (2 / 5) 0 {1, 3} (kwCount R) ⟨3, by simp⟩ = 1 / 2 := by
    rw [(findBestK_one_three _ _).2, a1, a3]
    have := Real.exp_pos ((30 : ℕ) / (2 / 5) : ℝ)
    field_simp; norm_num
  have hf : ENNReal.ofReal (1 / 2) ≤ kwPTR 2 2 z 3 R (saysThree ⁻¹' {true}) := by
    refine le_trans ?_ (measure_mono (Set.singleton_subset_iff.2 ((saysThree_set (topKw (kwCount R) 3)).2
      (card_topKw _ (by omega)))))
    rw [kwPTR_release (by norm_num) (by norm_num), a3]
    refine half_le_stdNormalCDF ?_
    have := quantile_lt_seven hz
    norm_num
    linarith
  -- the second input: the candidate `3` has the probability `1 / (1 + e^10)`
  have hQ : findBestK (2 / 5) 0 {1, 3} (kwCount R') ⟨3, by simp⟩ ≤ Real.exp (-10) := by
    rw [(findBestK_one_three _ _).2, b1, b3, div_le_iff₀ (by positivity), mul_add, ← Real.exp_add]
    have : Real.exp ((28 : ℕ) / (2 / 5) : ℝ) = Real.exp (-10 + (32 : ℕ) / (2 / 5)) := by norm_num
    rw [← this]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : Real.exp (-2) < 0.14 := by
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by exact_mod_cast exp_nat_eq 2
    rw [Real.exp_neg, e2, inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [exp_one_bounds.1]
  calc ENNReal.ofReal (Real.exp 8) * (ENNReal.ofReal (findBestK (2 / 5) 0 {1, 3} (kwCount R') ⟨3, by simp⟩) *
        kwPTR 2 2 z 3 R' (saysThree ⁻¹' {true})) + ENNReal.ofReal (1 / 10)
      ≤ ENNReal.ofReal (Real.exp 8) * (ENNReal.ofReal (Real.exp (-10)) * 1) + ENNReal.ofReal (1 / 10) := by
        gcongr; exact prob_le_one
    _ = ENNReal.ofReal (Real.exp (-2) + 1 / 10) := by
        rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num)]
        norm_num
    _ < ENNReal.ofReal (1 / 2 * (1 / 2)) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := ENNReal.ofReal_mul (by norm_num)
    _ ≤ _ := by rw [hP]; gcongr

/-- The privacy parameter that the proof of Theorem A.12 gives after the conversion with Theorem A.6: the cost of `FindBestK`, the cost
`α / (2 σ²)` of the test, and `log (1 / δ₂) / (α - 1)`. -/
noncomputable def ksaEps (α ε σ δ₂ : ℝ) : ℝ := findBestKCost α ε + α / (2 * σ ^ 2) + Real.log (1 / δ₂) / (α - 1)

/-- For `α = 10`, `ε = 5`, `σ = 2` and `δ₂ = 0.000099` the converted parameter is less than `8`. -/
theorem ksaEps_lt_eight : ksaEps 10 5 2 0.000099 < 8 := by
  have h1 : findBestKCost 10 5 ≤ 5 := by
    refine (min_le_right _ _).trans ?_
    have hs : 0 < Real.sinh 5 := Real.sinh_pos_iff.2 (by norm_num)
    have hr := (sinh_ratio_bounds (α := 10) (ε := 5) (by norm_num) (by norm_num)).1
    have h : (Real.sinh (10 * 5) - Real.sinh ((10 - 1) * 5)) / Real.sinh 5 ≤ Real.exp 45 := by
      rw [div_le_iff₀ hs, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
      norm_num
      have e1 : Real.exp 50 = Real.exp 45 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
      have e2 : Real.exp 45 * Real.exp (-5) = Real.exp 40 := by rw [← Real.exp_add]; norm_num
      have e3 : Real.exp 40 ≤ Real.exp 45 := Real.exp_le_exp.2 (by norm_num)
      have e4 : Real.exp (-45) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have e5 : Real.exp 45 = Real.exp 40 * Real.exp 5 := by rw [← Real.exp_add]; norm_num
      have e6 : 2 ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      have e7 : 1 ≤ Real.exp 40 := Real.one_le_exp (by norm_num)
      have e8 := Real.exp_pos (-50)
      nlinarith
    have := (Real.log_le_iff_le_exp hr).2 h
    linarith
  have h2 : Real.log (1 / 0.000099) ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e10 : Real.exp 10 = Real.exp 1 ^ 10 := by exact_mod_cast exp_nat_eq 10
    have : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := by gcongr; exact exp_one_bounds.1.le
    rw [e10]
    refine le_trans ?_ this
    norm_num
  unfold ksaEps
  norm_num at h2 ⊢
  linarith

/-- **The converted guarantee in the proof of Theorem A.12 fails for these parameters** with the printed scale `2 / ε`: `N = 80`,
`ε = 5`, `σ = 2`, `δ₁ = 10⁻⁶`, `δ₂ = 0.000099`, `α = 10`. The total is `δ₁ + δ₂ = 10⁻⁴`. The number `z` is the
`1 - δ₁` quantile, which is the quantile reading of the shift in Algorithm 2. The final answer with the generator `saysThree` is not
`(ε_out, 10⁻⁴)`-differentially private for the replacement of one response. -/
theorem ksaAnswer_not_dp (hV : 4 ≤ Fintype.card ι) {z : ℝ} (hz : Curve.stdNormalCDF (-z) = ENNReal.ofReal (1 / 1000000)) :
    ¬ DP (ReplaceDocs 1) (Curve.approx (ksaEps 10 5 2 0.000099) (ENNReal.ofReal (1 / 1000000 + 0.000099)))
      (ksaAnswer saysThree (2 / 5) 2 z 0 {1, 3} : (Fin 80 → Finset ι) → Measure Bool) := by
  intro h
  obtain ⟨R, R', hR, hlt⟩ := ksaAnswer_event hV hz
  have h1 := h hR.symm (measurableSet_singleton true)
  rw [Curve.approx_apply] at h1
  refine absurd (h1.trans ?_) (not_le.2 hlt)
  have h2 := ksaEps_lt_eight.le
  gcongr
  norm_num

end Answer

end DPLean
