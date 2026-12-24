import DPLean.PostTraining.LabelDPPrintedBound

/-!
# The bucketized exponential mechanism of Cape: the printed bound, an artificial counterexample at the default parameters, and repairs

**Read this first.** The source is Cape, arXiv 2505.05922, versions 1 and 2, Theorem 4.1. The theorem says that the bucketized
exponential mechanism is `(ε + ε')`-differentially private with `ε' = log max |b_i| / |b_j|`, the logarithm of the largest ratio of
two bucket sizes. Under the sampler of Algorithms 1 and 2 and equation (11), which normalizes over the nonempty buckets, the inequality
as printed fails for `V = 30522` tokens, `N_b = 50` buckets, `ε = 1`, `λ_L = 1/2` and `λ_D = 1`. These are the BERT vocabulary size, the
default bucket and utility settings, and one experimental budget. The planar embedding table is artificial: `30472` tokens share one
embedding (counted from the definition of `exEmbed`, not a Lean theorem). All clipped logits are equal to one. Both readings of the
sensitivity `Δ` give the same violation. The example does not measure the privacy loss of a trained model.

What stays valid, for equal-width buckets, `ε ≥ 0` and a common public `Δ > 0`: the printed bound plus `log N_b` holds for both readings of
`Δ`. If `Δ` bounds the utility range of each input, the printed bound itself holds when all inputs have the same number of nonempty
buckets, and also for `N_b = 50` and `ε ≥ 6`.

The Lean theorems are statements about the definitions of this file. The formalization uses the mathematical analysis in Section 2 of
the referee report `reviews/codex_scan9_text_check.md`. An independent audit (`reviews/codex_scan10_lean_audit_d1.md`, Section 3)
compared the definitions, the sampling probabilities and the proof with both arXiv versions. The mathematical claims here concern those
versions. The text of the conference proceedings was not compared.

## The setting

We analyze one sensitive position with its context fixed across the two inputs. The input is the token `x` at this position. Two inputs
are neighbours if they are different tokens. Both input tokens undergo the randomized replacement step. The full vocabulary supplies the
candidates. The observer sees the replacement token `y`.

* `capeUtility`: the utility `L_y ^ λ_L * exp (-λ_D D_x(y))`. `L` contains the clipped logits of the context, and `D_x(y)` is the
  distance of the embeddings after the min-max normalization in the row of `x` (`normDist`).
* `IsEqualWidth N u b`: the labels `b` put each token into one of `N` equal-width intervals of the utility range of the row `u`.
  `widthBucket` is a concrete rule. `widthBucket_isEqualWidth` proves the predicate for it.
* `bucketMech r u b`: select a nonempty bucket with a probability in proportion to `exp (r * mean utility of the bucket)`, then a uniform
  token of the bucket. Empty buckets are skipped: the normalization is a sum over the nonempty buckets. `bucketMech_eq` gives the
  probability of a token in closed form.
* `capeMech ε Δ u b` uses `r = ε / (2 Δ)`. `capeRelease` is the mechanism for one position. It takes a public embedding table and an
  already clipped logit vector as inputs. The clipping step of equation (7) is not in Lean.
* `printedEps ε b = ε + log (sizeRatio b)` is the printed parameter. `sizeRatio b` is the largest ratio of two nonempty buckets over all
  inputs.

The counterexample uses logits equal to one and a clipping threshold that admits this value.

*Two readings of the sensitivity `Δ`.* The sensitivity expression after equation (11) leaves the neighbouring-bucket relation unspecified.
We consider two readings with a common positive public `Δ`.

* Reading A (`rangeSens`): `Δ` bounds the utility range of each row.
* Reading B (`scoreSens`): `Δ` bounds the change of the representative score (the mean utility of the bucket) of each fixed output
  token across neighbouring inputs.

## The counterexample

The table `exEmbed V N λ_D` has `V` points in the plane. All clipped logits are `1`. For the input token `1`, this token has the utility `1`,
and all other tokens have the utility `q = e^(-λ_D)`. So there are two nonempty buckets. For the input token `0`, all `N` buckets are
nonempty: the lowest bucket has `V - N + 1` tokens, and each other bucket has one token. The output is the token `1`.

Assume `2 ≤ N ≤ V`, `λ_D > 0`, and clipped logits equal to one. The following probability formulas use `Δ = 1 - e^(-λ_D)`. They hold for
every real `λ_L` and every boundary convention that satisfies `IsEqualWidth`.

* `capeMech_one_one`, `capeMech_zero_one`: the two probabilities are `E / (1 + E)` and `1 / ((V - N + 1) S)`, where `E = e^(ε/2)` and
  `S = 1 + E + ∑_{j = 2}^{N - 1} e^(ε (j - 1/100) / (2 N))` (`bucketSum`). `loss_example` gives the logarithm of the ratio.
* `rangeSens_example`, `scoreSens_example`: both readings give the same exact sensitivity `Δ = 1 - q`. So the counterexample does not
  depend on the reading. `sizeRatio_example`: the largest size ratio is `V - 1`. The row of the token `1` alone has this ratio.
* `not_dp_of_lt`: a criterion for the violation of the printed bound plus a constant `c`.

The violations. The theorems use the sensitivity `Δ = 1 - q` of both readings, with two exceptions that the list states.

* `cape_default_not_dp`: the mechanism `capeRelease` at `V = 30522`, `N_b = 50`, `ε = 1`, `λ_L = 1/2`, `λ_D = 1` is not
  `(1 + log 30521)`-differentially private.
* `cape_default_numbers`: there the printed parameter is less than `11.4`, and the privacy loss of the output is more than `14`.
  (Numerical values, not Lean theorems: `11.32617` and `14.02768`.)
* `printed_bound_fails_fifty`: `N_b = 50`, each `ε` with `0 ≤ ε ≤ 5`, each `V ≥ 1000`. This includes `V = 30522` and the size
  `V = 50257` of the GPT-2 vocabulary. `printed_bound_fails_fifty_excess`: for `ε = 1` the printed bound plus `5/2` also fails.
* `printed_bound_fails_any_sensitivity`: for the 50-bucket example with `V ≥ 1000` and `0 ≤ ε ≤ 3`, the inequality as printed fails for
  every common positive sensitivity `Δ` in the exponent. This follows easily from the two nonempty buckets of one row and the 50
  nonempty buckets of the other.
* `printed_bound_fails_two_hundred`: `N_b = 200` (a value of the ablation study), `0 ≤ ε ≤ 7`, `V ≥ 30522`.
* `printed_bound_fails_small`: `V = 8`, `N_b = 5`, `ε = 1/2`. This is a small mathematical illustration. (Numerical values, not Lean
  theorems: the printed parameter is `2.44591`, and the loss is `2.56315`.)
* `equal_counts_not_dp` (reading B only): a utility table with four tokens and three nonempty buckets in each row, `50` intervals, `ε = 6`
  and `Δ = 1/100`. The change of each representative score is at most `1/100`. The printed bound `6 + log 2` fails. So equal bucket
  counts are not sufficient for reading B. (Numerical values, not Lean theorems: the bound is `6.69315`, and the largest loss is
  `7.10228`.)

*The budgets.* According to the audit report, the main budget grid of the paper contains `1, 2, 3, 6, 10, 14, 20`. For 50 buckets, the
example covers the budgets `1`, `2` and `3` of this grid, and also every positive budget through `5`. For 200 buckets, it covers every
positive budget through `7`. The inequalities extend to `ε = 0`, which is a mathematical extension: Algorithm 2 has a positive budget.

## The repairs

Assume a nonempty finite candidate vocabulary, `ε ≥ 0`, a common public `Δ > 0`, and a positive number of intervals. The theorems hold for
each adjacency.

* `capeMech_dp_of_score` (reading B): if each input has at most `N` nonempty buckets, the printed bound plus `log N` holds, for each
  utility table and each partition into buckets. `capeMech_dp_equalWidth` is the case of equal-width buckets, and `capeRelease_dp` is the
  case of the mechanism `capeRelease`.
* `capeMech_dp_equalWidth_raw` (reading B for the raw utilities): if the utility of each fixed token changes by at most `Δᵤ > 0` and each
  row has at most the range `H ≥ 0`, then the sampling sensitivity `Δᵤ + 2 H / N` is sufficient for the same bound.
* `capeMech_dp_of_range` (reading A for the representative scores): if the number of nonempty buckets is between the positive bounds
  `M₀` and `M₁`, the additional term `log (M₁ / M₀)` is sufficient. `capeMech_dp_of_equal_counts`: for equal counts the printed bound
  holds. A bound on the utility range of each row also bounds the range of the representative scores (`score_sub_le_of_range`).
* `capeMech_dp_equalWidth_range`, `capeRelease_dp_range` (reading A): the additional term `log N` for equal-width buckets.
* `capeMech_dp_log_half` (reading A): for equal-width buckets, `N ≥ 2` and rows that are not constant, the additional term `log (N / 2)`
  is sufficient.
* `log_half_optimal`: for reading A, equal-width intervals and rows that are not constant, `log (N / 2)` is the least additional constant
  that is valid uniformly over all positive budgets and all vocabulary sizes. Sharpness follows from small positive budgets and
  increasing vocabulary sizes in the example family. The theorem says nothing about one fixed budget or one fixed vocabulary size. The
  examples can need very small budgets and very large vocabularies.
* `capeMech_dp_printed_of_large` (reading A): for equal-width buckets, the printed bound holds if `e^(ε/2) (1 - e^(-ε/(2N))) ≥ 1`.
  `capeMech_dp_printed_fifty`: this is the case for `N = 50` and `ε ≥ 6`.

For reading B, the same examples establish the lower bound `log (N / 2)` for the uniform additional constant, and the proved upper bound is
`log N`. We do not know the smallest constant.

These theorems need a valid bound on the sensitivity. They do not prove such a bound for a trained model.

## The proof

*Counterexample.* After the common exponential factor is removed, the two normalizers are `1 + E` and `S`. Appendix C of the paper sums
representative weights over tokens, so each nonempty bucket has its size as a factor. The sampler sums one weight for each nonempty
bucket. The proof in Appendix C also changes from representative scores to individual scores. The Lean comparison keeps the two endpoint
weights of `S` and applies the tangent of the exponential function at `ε / 4` to the intermediate weights. This gives
`S ≥ 1 + x² + (N - 2) x` with `x = e^(ε/4)`, and the comparison is a polynomial inequality in `x`.

*Repairs.* Reading B: each nonempty bucket of `x'` contains a token, and the score of this token in the row of `x` is smaller by at
most `Δ`. So each term of the normalization of `x'` is at most `e^(ε/2)` times the complete normalization of `x`, and there are at most
`N` terms. Reading A: each selection probability is between `e^(-ε/2) / M` and `e^(ε/2) / M`, where `M` is the number of nonempty
buckets (`bucketProb_bounds`). Large budgets: a geometric sum shows that each nonempty bucket has a selection probability of at
least `e^(-ε)`.

## Versions and verdicts (from the referee report, Section 2.1)

The following verdicts concern the arXiv versions 1 and 2 and the stated mathematical readings. CONFIRMED AS PRINTED FAILS means that the
inequality as printed fails for these parameters. The last column says which results have Lean proofs. The entries "not in Lean" rely on
the referee report.

| Version and example | Verdict | In this file |
|---|---|---|
| v1 and v2, `V = 30522` or `50257`, `N_b = 50`, `ε = 1, 2, 3, 4, 5` | CONFIRMED AS PRINTED FAILS | `cape_default_not_dp`, `printed_bound_fails_fifty` |
| v1 and v2, `V = 8`, `N_b = 5`, `ε = 1/2` | CONFIRMED AS PRINTED FAILS | `printed_bound_fails_small` |
| v1 and v2, `N_b = 200`, `ε = 6, 7` | CONFIRMED AS PRINTED FAILS | `printed_bound_fails_two_hundred` |
| v1 and v2, this example with `N_b = 50`, `ε ≥ 6` | NOT CONFIRMED (its loss is at most the printed bound) | `capeMech_dp_printed_fifty` |
| v1 and v2, equal numbers of nonempty buckets | DEPENDS ON A READING (it fails for reading B) | `equal_counts_not_dp`, `capeMech_dp_of_equal_counts` |
| v1 and v2, linear weights as equation (2) displays them | DEPENDS ON A READING (equations (8) and (11) use exponential weights) | not in Lean |
| Conference proceedings (PMLR 267, July 2025) | NOT CONFIRMED (the reports did not read this text) | no statement |

The report has a different embedding example for reading B with the default weights, `N_b = 50` and `ε = 6` (Section 2.12). It is not in
Lean.

## Modelling choices (from the referee report, Section 2.4, and the audit report, Section 3.2)

| Choice | Verdict |
|---|---|
| One sensitive token is replaced by any other token; the context is the same | MATCHES THE PAPER |
| Both input tokens undergo the randomized step | MATCHES THE PAPER for a sensitive position (Section 4.2 keeps the designated nonsensitive tokens) |
| The observer sees the replacement token | MATCHES THE PAPER |
| The candidates are the whole vocabulary, with the input token | MATCHES THE PAPER |
| Euclidean distance, min-max normalization for each input | MATCHES THE PAPER |
| The logits are given after clipping | equation (7) has the clipping step; it is not in Lean |
| Constant clipped logits equal to one | MATCHES THE PAPER (no restriction in the theorem; the clipping threshold must admit the value one) |
| `λ_L = 1/2`, `λ_D = 1`, `N_b = 50`, `V = 30522`, `V = 50257` | MATCHES THE PAPER (defaults and Appendix A) |
| `N_b = 200` | MATCHES THE PAPER (ablation study) |
| Equal-width intervals; empty buckets are skipped | MATCHES THE PAPER |
| Exponential weights for the buckets, then a uniform token | MATCHES THE PAPER (Algorithm 2, equation (11)) |
| Convention at an internal boundary of the intervals | CANNOT TELL (the theorems about the example permit each convention) |
| Largest size ratio over all inputs | MATCHES THE PAPER (Appendix C; Theorem 4.1 is less exact about the scope of the maximum) |
| The same number of nonempty buckets for all inputs | DIFFERS (the paper permits skipped buckets) |
| Artificial client model and embedding table | MATCHES THE PAPER (no restriction to trained models) |
| Actual BERT or GPT-2 scores give this example | CANNOT TELL |

Conventions of the Lean model.

* Sorting preserves the token identities. Empty buckets are skipped.
* The predicate `IsEqualWidth` permits either adjacent interval at an internal boundary, also for tokens with equal utilities. It permits
  each label below `N` for a constant row.
* The concrete rule `widthBucket` uses half-open intervals, so an internal boundary belongs to the upper interval. It closes the final
  interval and assigns a constant row to the label `0`.
* Lean assigns the normalized distance `0` when the distance range of a row is zero. The counterexample has a positive distance range in
  every row.
* The power `L_y ^ λ_L` has the usual meaning for nonnegative logits. The counterexample uses positive logits.
* We use the largest size ratio of nonempty buckets over all inputs. The example attains it inside one row, so a smaller scope of the
  maximum does not remove the violation.

## Limits

* The counterexamples are worst-case examples. They do not show a privacy failure of a reported experiment.
* In `exEmbed` many tokens have the same embedding. The theorem of the paper permits this.
* `equal_counts_not_dp` uses a utility table. The Euclidean embeddings that give this table, and the version with `V = 30522`, are in
  the referee report (Section 2.13) and not in Lean. That example uses `λ_D = log (100/99)` (numerically `0.01005`), which is far from the
  default value `1`.
* The file is about one position of the prompt. The privacy of a complete prompt, when the changed token also changes the context of
  other positions, is a separate question.

## Earlier work

The verdicts are from the referee report (Section 2.15) and from the audit report (Sections 3.7 to 3.9). The search was not exhaustive.

* The counterexample: NOT FOUND. We did not find an earlier public counterexample to Theorem 4.1. PrivRewrite (Applied Sciences 15(22),
  11930, 10 November 2025) describes the bucketized sampler of Cape. The passage that the reports read does not discuss the normalization.
  DP3 (Findings of ACL 2026, paper 924) describes a related two-stage mechanism in its abstract. We did not verify the full DP3 theorem.
* The repair with `log N_b`: FOLLOWS EASILY from the sampling probabilities in Cape.
* `printed_bound_fails_any_sensitivity`: FOLLOWS EASILY from the counterexample family and the sampling probabilities.
* `capeMech_dp_log_half` and `log_half_optimal`, the sharp constant `log (N / 2)`: FOLLOWS EASILY from the count of the nonempty buckets and
  the counterexample family.

We did not find the last two statements explicitly in the searched literature.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace DPLean

namespace BucketExp

open PrintedLabelDP

/-! ### The mechanism -/

section Mechanism

variable {A : Type*} [Fintype A]

/-- The tokens in the bucket with the label `c`. The function `b` gives the label of the bucket of each token. -/
def bucket (b : A → ℕ) (c : ℕ) : Finset A := univ.filter fun y => b y = c

/-- The labels of the nonempty buckets. The algorithm skips the empty buckets. -/
def occupied (b : A → ℕ) : Finset ℕ := univ.image b

/-- The utility of a bucket: the mean utility of its tokens. -/
noncomputable def bucketMean (u : A → ℝ) (b : A → ℕ) (c : ℕ) : ℝ := (∑ y ∈ bucket b c, u y) / #(bucket b c)

/-- For an occupied label `c`, this is the probability that the exponential mechanism selects the bucket `c`. The normalization is a sum
over the nonempty buckets. The sampler `bucketMech` evaluates this expression only on occupied labels. For an empty bucket the expression
can be positive, and it has no meaning as a probability. -/
noncomputable def bucketProb (r : ℝ) (u : A → ℝ) (b : A → ℕ) (c : ℕ) : ℝ :=
  Real.exp (r * bucketMean u b c) / ∑ d ∈ occupied b, Real.exp (r * bucketMean u b d)

/-- **The bucketized exponential mechanism.** Select a nonempty bucket with the exponential mechanism, then a uniform token of the
selected bucket. The value is the probability of the token `y`. -/
noncomputable def bucketMech (r : ℝ) (u : A → ℝ) (b : A → ℕ) (y : A) : ℝ :=
  ∑ c ∈ occupied b, bucketProb r u b c * (if b y = c then 1 / (#(bucket b c) : ℝ) else 0)

/-- The representative score of the token `y`: the mean utility of its bucket. -/
noncomputable def score (u : A → ℝ) (b : A → ℕ) (y : A) : ℝ := bucketMean u b (b y)

/-- The size of the bucket of the token `y`. -/
def bucketSize (b : A → ℕ) (y : A) : ℕ := #(bucket b (b y))

@[simp] theorem mem_bucket {b : A → ℕ} {c : ℕ} {y : A} : y ∈ bucket b c ↔ b y = c := by simp [bucket]

theorem mem_occupied {b : A → ℕ} {c : ℕ} : c ∈ occupied b ↔ ∃ y, b y = c := by simp [occupied]

theorem apply_mem_occupied (b : A → ℕ) (y : A) : b y ∈ occupied b := mem_occupied.2 ⟨y, rfl⟩

theorem bucketSize_pos (b : A → ℕ) (y : A) : 0 < bucketSize b y := card_pos.2 ⟨y, mem_bucket.2 rfl⟩

theorem bucketSize_le (b : A → ℕ) (y : A) : bucketSize b y ≤ Fintype.card A := card_le_univ _

private theorem bucketNorm_pos [Nonempty A] (r : ℝ) (u : A → ℝ) (b : A → ℕ) :
    0 < ∑ d ∈ occupied b, Real.exp (r * bucketMean u b d) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨_, apply_mem_occupied b (Classical.arbitrary A)⟩

/-- The probability of a token in closed form. -/
theorem bucketMech_eq (r : ℝ) (u : A → ℝ) (b : A → ℕ) (y : A) :
    bucketMech r u b y =
      Real.exp (r * score u b y) / (bucketSize b y * ∑ d ∈ occupied b, Real.exp (r * bucketMean u b d)) := by
  rw [bucketMech, sum_eq_single_of_mem (b y) (apply_mem_occupied b y)]
  · rw [ite_eq_left rfl, bucketProb, score, bucketSize, div_mul_div_comm, mul_one, mul_comm (∑ d ∈ _, _)]
  · intro c _ hc
    rw [ite_eq_right hc.symm, mul_zero]

theorem bucketMech_pos (r : ℝ) (u : A → ℝ) (b : A → ℕ) (y : A) : 0 < bucketMech r u b y := by
  have : Nonempty A := ⟨y⟩
  rw [bucketMech_eq]
  exact div_pos (Real.exp_pos _) (mul_pos (by exact_mod_cast bucketSize_pos b y) (bucketNorm_pos r u b))

theorem sum_bucketMech [Nonempty A] (r : ℝ) (u : A → ℝ) (b : A → ℕ) : ∑ y, bucketMech r u b y = 1 := by
  simp only [bucketMech]
  rw [sum_comm]
  have h : ∀ c ∈ occupied b, ∑ y, bucketProb r u b c * (if b y = c then 1 / (#(bucket b c) : ℝ) else 0) =
      bucketProb r u b c := by
    intro c hc
    obtain ⟨y, hy⟩ := mem_occupied.1 hc
    have h0 : (#(bucket b c) : ℝ) ≠ 0 := by
      have : 0 < #(bucket b c) := card_pos.2 ⟨y, mem_bucket.2 hy⟩
      exact_mod_cast this.ne'
    rw [← mul_sum, ← sum_filter]
    change _ * ∑ _y ∈ bucket b c, _ = _
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_self h0, mul_one]
  rw [sum_congr rfl h]
  change ∑ c ∈ occupied b, Real.exp (r * bucketMean u b c) / ∑ d ∈ occupied b, Real.exp (r * bucketMean u b d) = 1
  rw [← sum_div, div_self (bucketNorm_pos r u b).ne']

theorem isProbabilityMeasure_bucketMech [MeasurableSpace A] [Nonempty A] (r : ℝ) (u : A → ℝ) (b : A → ℕ) :
    IsProbabilityMeasure (itemLaw (bucketMech r u b)) := by
  constructor
  simp only [itemLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (bucketMech_pos r u b a).le, sum_bucketMech, ENNReal.ofReal_one]

/-- The mean of a nonempty bucket is between two bounds of the utilities in the bucket. -/
theorem bucketMean_mem {u : A → ℝ} {b : A → ℕ} {c : ℕ} (hc : c ∈ occupied b) {l h : ℝ}
    (hl : ∀ y, b y = c → l ≤ u y) (hh : ∀ y, b y = c → u y ≤ h) : l ≤ bucketMean u b c ∧ bucketMean u b c ≤ h := by
  obtain ⟨y, hy⟩ := mem_occupied.1 hc
  have h0 : (0 : ℝ) < #(bucket b c) := by exact_mod_cast card_pos.2 ⟨y, mem_bucket.2 hy⟩
  rw [bucketMean, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor
  · have := card_nsmul_le_sum (bucket b c) u l fun y hy => hl y (mem_bucket.1 hy)
    rw [nsmul_eq_mul] at this; linarith
  · have := sum_le_card_nsmul (bucket b c) u h fun y hy => hh y (mem_bucket.1 hy)
    rw [nsmul_eq_mul] at this; linarith

/-- If all utilities of a nonempty bucket are equal to `v`, its mean is `v`. -/
theorem bucketMean_eq {u : A → ℝ} {b : A → ℕ} {c : ℕ} (hc : c ∈ occupied b) {v : ℝ} (h : ∀ y, b y = c → u y = v) :
    bucketMean u b c = v :=
  have := bucketMean_mem hc (fun y hy => (h y hy).ge) (fun y hy => (h y hy).le)
  le_antisymm this.2 this.1

end Mechanism

/-! ### The printed parameter and the repairs for general buckets -/

section Repair

variable {X A : Type*} [Fintype A]

/-- The law of the mechanism for the input `x`: the utility table `u`, the buckets `b`, the budget `ε` and the sensitivity `Δ`. -/
noncomputable def capeMech (ε Δ : ℝ) (u : X → A → ℝ) (b : X → A → ℕ) (x : X) : A → ℝ :=
  bucketMech (ε / (2 * Δ)) (u x) (b x)

theorem capeMech_pos (ε Δ : ℝ) (u : X → A → ℝ) (b : X → A → ℕ) (x : X) (y : A) : 0 < capeMech ε Δ u b x y := bucketMech_pos _ _ _ y

/-- The largest ratio of the sizes of two nonempty buckets, over all inputs. The two buckets can belong to different inputs. -/
noncomputable def sizeRatio (b : X → A → ℕ) : ℝ :=
  ⨆ p : (X × A) × (X × A), (bucketSize (b p.1.1) p.1.2 : ℝ) / bucketSize (b p.2.1) p.2.2

/-- The printed privacy parameter of Theorem 4.1: `ε + ε'` with `ε' = log max |b_i| / |b_j|`. -/
noncomputable def printedEps (ε : ℝ) (b : X → A → ℕ) : ℝ := ε + Real.log (sizeRatio b)

private theorem ratio_le_card (b : X → A → ℕ) (x x' : X) (y y' : A) :
    (bucketSize (b x) y : ℝ) / bucketSize (b x') y' ≤ Fintype.card A := by
  have h1 : (1 : ℝ) ≤ bucketSize (b x') y' := by exact_mod_cast bucketSize_pos (b x') y'
  have h2 : (bucketSize (b x) y : ℝ) ≤ Fintype.card A := by exact_mod_cast bucketSize_le (b x) y
  exact (div_le_self (Nat.cast_nonneg _) h1).trans h2

theorem le_sizeRatio (b : X → A → ℕ) (x x' : X) (y y' : A) :
    (bucketSize (b x) y : ℝ) / bucketSize (b x') y' ≤ sizeRatio b :=
  le_ciSup (f := fun p : (X × A) × (X × A) => (bucketSize (b p.1.1) p.1.2 : ℝ) / bucketSize (b p.2.1) p.2.2)
    ⟨Fintype.card A, by rintro _ ⟨p, rfl⟩; exact ratio_le_card b _ _ _ _⟩ ((x, y), (x', y'))

theorem one_le_sizeRatio [Nonempty X] [Nonempty A] (b : X → A → ℕ) : 1 ≤ sizeRatio b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty A›
  have h : (0 : ℝ) < bucketSize (b x) y := by exact_mod_cast bucketSize_pos (b x) y
  simpa [div_self h.ne'] using le_sizeRatio b x x y y

theorem bucketSize_le_mul (b : X → A → ℕ) (x x' : X) (y y' : A) :
    (bucketSize (b x) y : ℝ) ≤ sizeRatio b * bucketSize (b x') y' :=
  (div_le_iff₀ (by exact_mod_cast bucketSize_pos (b x') y')).1 (le_sizeRatio b x x' y y')

/-- A pointwise bound on the selection probabilities of the buckets gives a bound for the tokens. -/
private theorem dp_of_bucketProb [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ C : ℝ} {u : X → A → ℝ} {b : X → A → ℕ} (hC : 0 < C)
    (h : ∀ x x' y, Adj x x' → bucketProb (ε / (2 * Δ)) (u x') (b x') (b x' y) ≤
      Real.exp ε * C * bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y)) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log C)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  intro x x' hx
  refine indist_itemLaw fun y => ?_
  have : Nonempty X := ⟨x⟩
  have : Nonempty A := ⟨y⟩
  have hR : 0 < sizeRatio b := one_pos.trans_le (one_le_sizeRatio b)
  have e : ∀ x, capeMech ε Δ u b x y = bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y) / bucketSize (b x) y := fun x => by
    rw [capeMech, bucketMech_eq, bucketProb, score, div_div, mul_comm (bucketSize (b x) y : ℝ)]
  have h1 : (0 : ℝ) < bucketSize (b x) y := by exact_mod_cast bucketSize_pos (b x) y
  have h2 : (0 : ℝ) < bucketSize (b x') y := by exact_mod_cast bucketSize_pos (b x') y
  have h3 := bucketSize_le_mul b x x' y y
  have hq : 0 < bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y) := div_pos (Real.exp_pos _) (bucketNorm_pos _ _ _)
  rw [e, e, printedEps, Real.exp_add, Real.exp_add, Real.exp_log hR, Real.exp_log hC, div_le_iff₀ h2]
  refine (h x x' y hx).trans ?_
  have h4 : bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y) =
      bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y) / bucketSize (b x) y * bucketSize (b x) y := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 (div_pos hq h1).le
  rw [← h4] at h5
  have h6 : 0 < Real.exp ε * C := mul_pos (Real.exp_pos ε) hC
  calc _ ≤ Real.exp ε * C * (bucketProb (ε / (2 * Δ)) (u x) (b x) (b x y) / bucketSize (b x) y *
        (sizeRatio b * bucketSize (b x') y)) := mul_le_mul_of_nonneg_left h5 h6.le
    _ = _ := by ring

/-- **The repair, reading B.** Each input has at most `N` nonempty buckets, and the representative score of each fixed output token
changes by at most `Δ` between neighbours. Then the mechanism satisfies the printed bound with the additional term `log N`. -/
theorem capeMech_dp_of_score [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {N : ℕ} (hN : 0 < N) (hb : ∀ x, #(occupied (b x)) ≤ N)
    (hs : ∀ x x' y, Adj x x' → |score (u x) (b x) y - score (u x') (b x') y| ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log N)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  refine dp_of_bucketProb (by exact_mod_cast hN) fun x x' y hx => ?_
  have : Nonempty A := ⟨y⟩
  set r := ε / (2 * Δ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrΔ : r * Δ = ε / 2 := by rw [hr]; field_simp
  have hZ := bucketNorm_pos r (u x) (b x)
  have hZ' := bucketNorm_pos r (u x') (b x')
  -- the comparison of two scores of one token
  have key : ∀ z, r * score (u x) (b x) z ≤ ε / 2 + r * score (u x') (b x') z ∧
      r * score (u x') (b x') z ≤ ε / 2 + r * score (u x) (b x) z := fun z => by
    have h := abs_le.1 (hs x x' z hx)
    constructor <;> rw [← hrΔ, ← mul_add] <;> exact mul_le_mul_of_nonneg_left (by linarith [h.1, h.2]) hr0
  -- the normalization of `x` is at most `N e^(ε/2)` times the normalization of `x'`
  have hnorm : ∑ d ∈ occupied (b x), Real.exp (r * bucketMean (u x) (b x) d) ≤
      N * (Real.exp (ε / 2) * ∑ d ∈ occupied (b x'), Real.exp (r * bucketMean (u x') (b x') d)) := by
    have h1 : ∀ d ∈ occupied (b x), Real.exp (r * bucketMean (u x) (b x) d) ≤
        Real.exp (ε / 2) * ∑ d ∈ occupied (b x'), Real.exp (r * bucketMean (u x') (b x') d) := by
      intro d hd
      obtain ⟨z, rfl⟩ := mem_occupied.1 hd
      refine (Real.exp_le_exp.2 (key z).1).trans ?_
      rw [Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact single_le_sum (f := fun d => Real.exp (r * bucketMean (u x') (b x') d)) (fun _ _ => (Real.exp_pos _).le)
        (apply_mem_occupied (b x') z)
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb x) (by positivity)
  have hnum := Real.exp_le_exp.2 (key y).2
  rw [Real.exp_add] at hnum
  have hee : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [bucketProb, bucketProb, ← mul_div_assoc, div_le_div_iff₀ hZ' hZ, hee]
  change Real.exp (r * score (u x') (b x') y) * _ ≤ _ * _ * Real.exp (r * score (u x) (b x) y) * _
  calc _ ≤ (Real.exp (ε / 2) * Real.exp (r * score (u x) (b x) y)) *
        (N * (Real.exp (ε / 2) * ∑ d ∈ occupied (b x'), Real.exp (r * bucketMean (u x') (b x') d))) :=
        mul_le_mul hnum hnorm hZ.le (by positivity)
    _ = _ := by ring

/-- The selection probability of a nonempty bucket when all representative scores of the row are in an interval of the length `Δ`:
it is between `e^(-ε/2) / M` and `e^(ε/2) / M`, where `M` is the number of nonempty buckets. -/
theorem bucketProb_bounds {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : A → ℝ} {b : A → ℕ}
    (hs : ∀ y z, score u b y - score u b z ≤ Δ) (y : A) :
    Real.exp (-(ε / 2)) / #(occupied b) ≤ bucketProb (ε / (2 * Δ)) u b (b y) ∧
      bucketProb (ε / (2 * Δ)) u b (b y) ≤ Real.exp (ε / 2) / #(occupied b) := by
  have : Nonempty A := ⟨y⟩
  set r := ε / (2 * Δ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrΔ : r * Δ = ε / 2 := by rw [hr]; field_simp
  have hZ := bucketNorm_pos r u b
  have hM : (0 : ℝ) < #(occupied b) := by exact_mod_cast card_pos.2 ⟨_, apply_mem_occupied b y⟩
  have key : ∀ y z, r * score u b y ≤ ε / 2 + r * score u b z := fun y z => by
    rw [← hrΔ, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [hs y z]) hr0
  rw [bucketProb, div_le_div_iff₀ hM hZ, div_le_div_iff₀ hZ hM, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← mul_assoc]
  constructor
  · have h : ∀ d ∈ occupied b, Real.exp (r * bucketMean u b d) ≤ Real.exp (ε / 2) * Real.exp (r * bucketMean u b (b y)) := by
      intro d hd
      obtain ⟨z, rfl⟩ := mem_occupied.1 hd
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (key z y)
    refine (sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  · have h : ∀ d ∈ occupied b, Real.exp (r * bucketMean u b (b y)) ≤ Real.exp (ε / 2) * Real.exp (r * bucketMean u b d) := by
      intro d hd
      obtain ⟨z, rfl⟩ := mem_occupied.1 hd
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (key y z)
    have h2 := card_nsmul_le_sum _ _ _ h
    rw [nsmul_eq_mul, ← mul_sum] at h2
    linarith

/-- **The stronger repair, reading A.** In each row the representative scores are in an interval of the length `Δ`, and the number of
nonempty buckets is between `M₀` and `M₁`. Then the printed bound holds with the additional term `log (M₁ / M₀)`. -/
theorem capeMech_dp_of_range [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {M₀ M₁ : ℕ} (hM₀ : 0 < M₀) (h₀ : ∀ x, M₀ ≤ #(occupied (b x))) (h₁ : ∀ x, #(occupied (b x)) ≤ M₁)
    (hs : ∀ x y z, score (u x) (b x) y - score (u x) (b x) z ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log (M₁ / M₀))) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  intro x x' hx
  have hM₀' : (0 : ℝ) < M₀ := by exact_mod_cast hM₀
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₀.trans_le ((h₀ x).trans (h₁ x))
  refine dp_of_bucketProb (Adj := Adj) (div_pos hM₁' hM₀') (fun x x' y _ => ?_) hx
  have h2 := (bucketProb_bounds hε hΔ (hs x') y).2
  have h3 := (bucketProb_bounds hε hΔ (hs x) y).1
  have hx0 : (M₀ : ℝ) ≤ #(occupied (b x')) := by exact_mod_cast h₀ x'
  have hx1 : (#(occupied (b x)) : ℝ) ≤ M₁ := by exact_mod_cast h₁ x
  have hx2 : (0 : ℝ) < #(occupied (b x)) := by exact_mod_cast hM₀.trans_le (h₀ x)
  have hee : Real.exp ε * Real.exp (-(ε / 2)) = Real.exp (ε / 2) := by rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (ε / 2) / #(occupied (b x')) := h2
    _ ≤ Real.exp (ε / 2) / M₀ := by gcongr
    _ = Real.exp ε * (M₁ / M₀) * (Real.exp (-(ε / 2)) / M₁) := by rw [← hee]; field_simp
    _ ≤ Real.exp ε * (M₁ / M₀) * (Real.exp (-(ε / 2)) / #(occupied (b x))) := by gcongr
    _ ≤ _ := by gcongr

/-- **Equal bucket counts, reading A: the printed bound holds.** In each row the representative scores are in an interval of the length
`Δ`, and all rows have the same number `M` of nonempty buckets. -/
theorem capeMech_dp_of_equal_counts [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {M : ℕ} (hM : 0 < M) (h : ∀ x, #(occupied (b x)) = M)
    (hs : ∀ x y z, score (u x) (b x) y - score (u x) (b x) z ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  have h1 := capeMech_dp_of_range (Adj := Adj) hε hΔ hM (fun x => (h x).ge) (fun x => (h x).le) hs
  rwa [div_self (by exact_mod_cast hM.ne'), Real.log_one, add_zero] at h1

end Repair

/-! ### The utility and the equal-width buckets -/

section Utility

variable {A E : Type*} [PseudoMetricSpace E]

/-- The min-max normalized embedding distance between the input token `x` and the candidate `y`. The minimum and the maximum are over
all candidates `z`, and the input token is a candidate. If all distances of the row are equal, the value in Lean is `0`. -/
noncomputable def normDist (φ : A → E) (x y : A) : ℝ :=
  (dist (φ x) (φ y) - ⨅ z, dist (φ x) (φ z)) / ((⨆ z, dist (φ x) (φ z)) - ⨅ z, dist (φ x) (φ z))

/-- The utility of the candidate `y` for the input token `x`: `L_y ^ λ_L * exp (-λ_D D_x(y))`. The vector `L` contains the logits after
clipping (for one fixed context). The power has the usual meaning for nonnegative logits. -/
noncomputable def capeUtility (lamL lamD : ℝ) (L : A → ℝ) (φ : A → E) (x y : A) : ℝ :=
  L y ^ lamL * Real.exp (-(lamD * normDist φ x y))

/-- The width of one of the `N` equal-width intervals of the utility range of a row. -/
noncomputable def rowWidth (N : ℕ) (u : A → ℝ) : ℝ := ((⨆ z, u z) - ⨅ z, u z) / N

/-- `b` puts each token into one of `N` equal-width intervals of the utility range of the row `u`. The intervals are closed here. So a
utility on an internal boundary can go to each of its two intervals, and the predicate includes every boundary convention. For a constant
row it permits each label below `N`. -/
def IsEqualWidth (N : ℕ) (u : A → ℝ) (b : A → ℕ) : Prop :=
  ∀ y, b y < N ∧ (⨅ z, u z) + b y * rowWidth N u ≤ u y ∧ u y ≤ (⨅ z, u z) + (b y + 1) * rowWidth N u

/-- A concrete rule: half-open intervals, and the last interval is closed. A constant row has the label `0`. -/
noncomputable def widthBucket (N : ℕ) (u : A → ℝ) (y : A) : ℕ := min ⌊(u y - ⨅ z, u z) / rowWidth N u⌋₊ (N - 1)

theorem widthBucket_isEqualWidth [Finite A] {N : ℕ} (hN : 0 < N) (u : A → ℝ) : IsEqualWidth N u (widthBucket N u) := by
  intro y
  have h1 : (⨅ z, u z) ≤ u y := ciInf_le (Set.finite_range u).bddBelow y
  have h2 : u y ≤ ⨆ z, u z := le_ciSup (Set.finite_range u).bddAbove y
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : (⨆ z, u z) - (⨅ z, u z) = N * rowWidth N u := by rw [rowWidth]; field_simp
  refine ⟨by rw [widthBucket]; omega, ?_⟩
  have hw0 : 0 ≤ rowWidth N u := div_nonneg (by linarith) hN'.le
  rcases hw0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at hw
    rw [← h0]; constructor <;> linarith
  · set t := (u y - ⨅ z, u z) / rowWidth N u with ht
    have hut : u y = (⨅ z, u z) + t * rowWidth N u := by rw [ht]; field_simp; ring
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h0.le
    have htN : t ≤ N := by rw [ht, div_le_iff₀ h0]; linarith
    have hfl := Nat.floor_le ht0
    have hfl2 := Nat.lt_floor_add_one t
    have key : (widthBucket N u y : ℝ) ≤ t ∧ t ≤ widthBucket N u y + 1 := by
      rw [widthBucket, ← ht]
      rcases le_total ⌊t⌋₊ (N - 1) with h | h
      · rw [min_eq_left h]; exact ⟨hfl, hfl2.le⟩
      · rw [min_eq_right h]
        have h3 : ((N - 1 : ℕ) : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
        have h4 : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
        exact ⟨h3.trans hfl, by rw [h4]; exact htN⟩
    rw [hut]
    constructor
    · gcongr; exact key.1
    · gcongr; exact key.2

/-- The range sensitivity (reading A): the largest utility range of a row, over all inputs. -/
noncomputable def rangeSens {X : Type*} (u : X → A → ℝ) : ℝ := ⨆ p : X × A × A, (u p.1 p.2.1 - u p.1 p.2.2)

/-- The same-output sensitivity (reading B): the largest change of the representative score of one output token, over all pairs of
inputs. -/
noncomputable def scoreSens [Fintype A] {X : Type*} (u : X → A → ℝ) (b : X → A → ℕ) : ℝ :=
  ⨆ p : X × X × A, |score (u p.1) (b p.1) p.2.2 - score (u p.2.1) (b p.2.1) p.2.2|

/-- The normalized distances of a row that is not constant: `0` for the input itself, values in `[0, 1]`, and `1` for some candidate. -/
theorem normDist_row [Finite A] (φ : A → E) (x : A) (hx : ∃ y, 0 < dist (φ x) (φ y)) :
    normDist φ x x = 0 ∧ (∀ y, 0 ≤ normDist φ x y ∧ normDist φ x y ≤ 1) ∧ ∃ y, normDist φ x y = 1 := by
  have : Nonempty A := ⟨x⟩
  have hinf : (⨅ z, dist (φ x) (φ z)) = 0 := le_antisymm
    ((ciInf_le (Set.finite_range fun z => dist (φ x) (φ z)).bddBelow x).trans_eq (dist_self _)) (le_ciInf fun z => dist_nonneg)
  have hsup : ∀ y, dist (φ x) (φ y) ≤ ⨆ z, dist (φ x) (φ z) :=
    fun y => le_ciSup (Set.finite_range fun z => dist (φ x) (φ z)).bddAbove y
  obtain ⟨y₀, hy₀⟩ := hx
  have h0 := hy₀.trans_le (hsup y₀)
  obtain ⟨y₁, hy₁⟩ := exists_eq_ciSup_of_finite (f := fun z => dist (φ x) (φ z))
  simp only [normDist, hinf, sub_zero]
  refine ⟨by rw [dist_self, zero_div], fun y => ⟨div_nonneg dist_nonneg h0.le, (div_le_one h0).2 (hsup y)⟩, y₁, ?_⟩
  rw [hy₁, div_self h0.ne']

/-- With constant logits `1` and `λ_D ≥ 0`, each such row has the maximum `1` and the minimum `e^(-λ_D)`. -/
theorem capeUtility_row [Finite A] (lamL : ℝ) {lamD : ℝ} (hD : 0 ≤ lamD) (φ : A → E) (x : A) (hx : ∃ y, 0 < dist (φ x) (φ y)) :
    (∀ y, Real.exp (-lamD) ≤ capeUtility lamL lamD (fun _ => 1) φ x y ∧ capeUtility lamL lamD (fun _ => 1) φ x y ≤ 1) ∧
      (⨆ z, capeUtility lamL lamD (fun _ => 1) φ x z) = 1 ∧
      (⨅ z, capeUtility lamL lamD (fun _ => 1) φ x z) = Real.exp (-lamD) := by
  have : Nonempty A := ⟨x⟩
  obtain ⟨h0, h1, y₁, h2⟩ := normDist_row φ x hx
  have hb : ∀ y, Real.exp (-lamD) ≤ capeUtility lamL lamD (fun _ => 1) φ x y ∧ capeUtility lamL lamD (fun _ => 1) φ x y ≤ 1 := by
    intro y
    rw [capeUtility, Real.one_rpow, one_mul, Real.exp_le_exp, Real.exp_le_one_iff]
    constructor <;> nlinarith [h1 y]
  refine ⟨hb, le_antisymm (ciSup_le fun y => (hb y).2) ?_, le_antisymm ?_ (le_ciInf fun y => (hb y).1)⟩
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove x (le_of_eq ?_)
    rw [capeUtility, h0, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, one_mul]
  · refine ciInf_le_of_le (Set.finite_range _).bddBelow y₁ (le_of_eq ?_)
    rw [capeUtility, h2, mul_one, Real.one_rpow, one_mul]

end Utility

/-! ### The repairs for equal-width buckets -/

section EqualWidth

variable {X A : Type*} [Fintype A]

theorem IsEqualWidth.card_le {N : ℕ} {u : A → ℝ} {b : A → ℕ} (hb : IsEqualWidth N u b) : #(occupied b) ≤ N := by
  have h : occupied b ⊆ range N := fun c hc => by
    obtain ⟨y, rfl⟩ := mem_occupied.1 hc
    exact mem_range.2 (hb y).1
  simpa using card_le_card h

/-- In a row that is not constant the bottom bucket and the top bucket are not empty. -/
theorem IsEqualWidth.two_le_card {N : ℕ} (hN : 2 ≤ N) {u : A → ℝ} {b : A → ℕ} (hb : IsEqualWidth N u b)
    (hu : ∃ y z, u y ≠ u z) : 2 ≤ #(occupied b) := by
  obtain ⟨y, z, hyz⟩ := hu
  have : Nonempty A := ⟨y⟩
  obtain ⟨y₁, hy₁⟩ := exists_eq_ciSup_of_finite (f := u)
  obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := u)
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt : (⨅ z, u z) < ⨆ z, u z := by
    by_contra! h
    have a : ∀ t, u t = ⨅ z, u z := fun t =>
      le_antisymm ((le_ciSup (Set.finite_range u).bddAbove t).trans h) (ciInf_le (Set.finite_range u).bddBelow t)
    exact hyz ((a y).trans (a z).symm)
  have hw : 0 < rowWidth N u := div_pos (by linarith) hN'
  have hNw : (⨆ z, u z) - (⨅ z, u z) = N * rowWidth N u := by rw [rowWidth]; field_simp
  have h0 : b y₀ = 0 := by
    have h := (hb y₀).2.1
    rw [hy₀] at h
    have h2 : (b y₀ : ℝ) ≤ 0 := by
      by_contra! h3
      linarith [mul_pos h3 hw]
    exact Nat.le_zero.1 (by exact_mod_cast h2)
  have h1 : N ≤ b y₁ + 1 := by
    have h := (hb y₁).2.2
    rw [hy₁] at h
    have h2 : (N : ℝ) ≤ b y₁ + 1 := le_of_mul_le_mul_right (by linarith) hw
    exact_mod_cast h2
  exact one_lt_card.2 ⟨_, apply_mem_occupied b y₀, _, apply_mem_occupied b y₁, by omega⟩

/-- The representative scores of a row have at most the range of the utilities. -/
theorem score_sub_le_of_range {u : A → ℝ} {b : A → ℕ} {Δ : ℝ} (hu : ∀ y z, u y - u z ≤ Δ) (y z : A) :
    score u b y - score u b z ≤ Δ := by
  have : Nonempty A := ⟨y⟩
  obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := u)
  have hl : ∀ t, u y₀ ≤ u t := fun t => by rw [hy₀]; exact ciInf_le (Set.finite_range u).bddBelow t
  have h1 := (bucketMean_mem (apply_mem_occupied b y) (fun t _ => hl t) (fun t _ => (by linarith [hu t y₀] : u t ≤ u y₀ + Δ))).2
  have h2 := (bucketMean_mem (apply_mem_occupied b z) (fun t _ => hl t) (fun t _ => (by linarith [hu t y₀] : u t ≤ u y₀ + Δ))).1
  unfold score
  linarith

/-- **The repair for equal-width buckets, reading B.** If the representative score of each fixed output token changes by at most `Δ`
between neighbours, then the mechanism with `N` equal-width buckets satisfies the printed bound with the additional term `log N`. -/
theorem capeMech_dp_equalWidth [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {N : ℕ} (hN : 0 < N) (hb : ∀ x, IsEqualWidth N (u x) (b x))
    (hs : ∀ x x' y, Adj x x' → |score (u x) (b x) y - score (u x') (b x') y| ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log N)) (fun x => itemLaw (capeMech ε Δ u b x)) :=
  capeMech_dp_of_score hε hΔ hN (fun x => (hb x).card_le) hs

/-- **Reading B with raw utilities.** The utility of each fixed output token changes by at most `Δᵤ` between neighbours, and each row
has at most the range `H`. Then the sampling sensitivity `Δᵤ + 2 H / N` is sufficient for the repaired bound. -/
theorem capeMech_dp_equalWidth_raw [MeasurableSpace A] {Adj : X → X → Prop} {ε Δᵤ H : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δᵤ) (hH : 0 ≤ H)
    {u : X → A → ℝ} {b : X → A → ℕ} {N : ℕ} (hN : 0 < N) (hb : ∀ x, IsEqualWidth N (u x) (b x))
    (hr : ∀ x y z, u x y - u x z ≤ H) (hs : ∀ x x' y, Adj x x' → |u x y - u x' y| ≤ Δᵤ) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log N)) (fun x => itemLaw (capeMech ε (Δᵤ + 2 * H / N) u b x)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine capeMech_dp_equalWidth hε (add_pos_of_pos_of_nonneg hΔ (by positivity)) hN hb fun x x' y hx => ?_
  -- a mean utility and a utility of the same bucket are in one interval of the width at most `H / N`
  have key : ∀ x, |score (u x) (b x) y - u x y| ≤ H / N := fun x => by
    have : Nonempty A := ⟨y⟩
    have hw : rowWidth N (u x) ≤ H / N := by
      obtain ⟨y₁, hy₁⟩ := exists_eq_ciSup_of_finite (f := u x)
      obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := u x)
      rw [rowWidth, ← hy₁, ← hy₀]
      exact div_le_div_of_nonneg_right (hr x y₁ y₀) hN'.le
    have h1 := bucketMean_mem (u := u x) (apply_mem_occupied (b x) y)
      (l := (⨅ z, u x z) + b x y * rowWidth N (u x)) (h := (⨅ z, u x z) + (b x y + 1) * rowWidth N (u x))
      (fun t ht => by rw [← ht]; exact (hb x t).2.1) (fun t ht => by rw [← ht]; exact (hb x t).2.2)
    have h2 := (hb x y).2
    unfold score
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have a1 := abs_le.1 (key x)
  have a2 := abs_le.1 (key x')
  have a3 := abs_le.1 (hs x x' y hx)
  have e : 2 * H / N = H / N + H / N := by ring
  rw [e]
  exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

/-- **The repair for equal-width buckets, reading A.** If each row has at most the utility range `Δ`, the printed bound holds with the
additional term `log N`. -/
theorem capeMech_dp_equalWidth_range [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {N : ℕ} (hb : ∀ x, IsEqualWidth N (u x) (b x)) (hr : ∀ x y z, u x y - u x z ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log N)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · intro x x' _
    exact indist_itemLaw fun y => (hA.false y).elim
  · have h := capeMech_dp_of_range (Adj := Adj) (M₀ := 1) (M₁ := N) hε hΔ one_pos
      (fun x => card_pos.2 ⟨_, apply_mem_occupied (b x) (Classical.arbitrary A)⟩) (fun x => (hb x).card_le)
      (fun x => score_sub_le_of_range (hr x))
    rwa [Nat.cast_one, div_one] at h

/-- **The stronger repair for equal-width buckets, reading A.** If each row has at most the utility range `Δ` and no row is constant,
then for `N ≥ 2` the additional term `log (N / 2)` is sufficient. -/
theorem capeMech_dp_log_half [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {N : ℕ} (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (u x) (b x)) (hr : ∀ x y z, u x y - u x z ≤ Δ)
    (hu : ∀ x, ∃ y z, u x y ≠ u x z) :
    DP Adj (Curve.pureDP (printedEps ε b + Real.log (N / 2))) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  have h := capeMech_dp_of_range (Adj := Adj) (M₀ := 2) (M₁ := N) hε hΔ two_pos (fun x => (hb x).two_le_card hN (hu x))
    (fun x => (hb x).card_le) (fun x => score_sub_le_of_range (hr x))
  rwa [Nat.cast_ofNat] at h

/-- **Large budgets, reading A: the printed bound holds.** If each row has at most the utility range `Δ` and
`e^(ε/2) (1 - e^(-ε/(2N))) ≥ 1`, then no additional term is necessary. -/
theorem capeMech_dp_printed_of_large [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} {N : ℕ} (hN : 0 < N) (hb : ∀ x, IsEqualWidth N (u x) (b x)) (hr : ∀ x y z, u x y - u x z ≤ Δ)
    (hlarge : 1 ≤ Real.exp (ε / 2) * (1 - Real.exp (-(ε / (2 * N))))) :
    DP Adj (Curve.pureDP (printedEps ε b)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  have h := dp_of_bucketProb (Adj := Adj) (C := 1) (ε := ε) (Δ := Δ) (u := u) (b := b) one_pos ?_
  · rwa [Real.log_one, add_zero] at h
  intro x x' y _
  have : Nonempty A := ⟨y⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set r := ε / (2 * Δ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hZ := bucketNorm_pos r (u x) (b x)
  have hZ' := bucketNorm_pos r (u x') (b x')
  -- the probability of a bucket is at most `1`
  have h1 : bucketProb r (u x') (b x') (b x' y) ≤ 1 := (div_le_one hZ').2
    (single_le_sum (f := fun d => Real.exp (r * bucketMean (u x') (b x') d)) (fun _ _ => (Real.exp_pos _).le)
      (apply_mem_occupied (b x') y))
  refine h1.trans ?_
  rw [mul_one, bucketProb, ← mul_div_assoc, one_le_div hZ]
  -- the row `x`: each score is at least the minimum `m`, and the score of the interval `d` is at most `m + (d + 1) Δ / N`
  set m := ⨅ z, u x z with hm
  set ρ := Real.exp (ε / (2 * N)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hw : rowWidth N (u x) ≤ Δ / N := by
    obtain ⟨y₁, hy₁⟩ := exists_eq_ciSup_of_finite (f := u x)
    obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := u x)
    rw [rowWidth, ← hy₁, ← hy₀]
    exact div_le_div_of_nonneg_right (hr x y₁ y₀) hN'.le
  have hlow : Real.exp (r * m) ≤ Real.exp (r * bucketMean (u x) (b x) (b x y)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr0)
    exact (bucketMean_mem (apply_mem_occupied (b x) y) (l := m) (h := m + Δ)
      (fun t _ => ciInf_le (Set.finite_range (u x)).bddBelow t) (fun t _ => by
        obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := u x)
        rw [hm, ← hy₀]; linarith [hr x t y₀])).1
  have hup : ∀ d ∈ occupied (b x), Real.exp (r * bucketMean (u x) (b x) d) ≤ Real.exp (r * m) * ρ ^ (d + 1) := by
    intro d hd
    have h2 := (bucketMean_mem hd (l := m) (h := m + ((d : ℝ) + 1) * (Δ / N))
      (fun t _ => ciInf_le (Set.finite_range (u x)).bddBelow t) (fun t ht => by
        refine (hb x t).2.2.trans ?_
        rw [ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hw (by positivity)) _)).2
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h2 hr0).trans (le_of_eq ?_))
    rw [hrdef]; push_cast; field_simp
  have hsub : occupied (b x) ⊆ range N := fun c hc => by
    obtain ⟨z, rfl⟩ := mem_occupied.1 hc
    exact mem_range.2 (hb x z).1
  -- the geometric sum
  have hgeom : (∑ d ∈ range N, ρ ^ (d + 1)) * (1 - ρ⁻¹) = ρ ^ N - 1 := by
    have h3 := geom_sum_mul ρ N
    rw [← h3, sum_mul, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [pow_succ]; field_simp
  have hρN : ρ ^ N = Real.exp (ε / 2) := by rw [hρ, ← Real.exp_nat_mul]; congr 1; field_simp
  have hρi : ρ⁻¹ = Real.exp (-(ε / (2 * N))) := by rw [hρ, Real.exp_neg]
  rw [← hρi, ← hρN] at hlarge
  have hρN0 : 0 < ρ ^ N := pow_pos hρ0 N
  have hpos : 0 < 1 - ρ⁻¹ := by
    by_contra! h4
    linarith [mul_nonpos_of_nonneg_of_nonpos hρN0.le h4]
  have hsum : ∑ d ∈ range N, ρ ^ (d + 1) ≤ Real.exp ε := by
    have e2 : Real.exp ε = ρ ^ N * ρ ^ N := by rw [hρN, ← Real.exp_add]; congr 1; ring
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hgeom, e2, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hlarge hρN0.le]
  calc ∑ d ∈ occupied (b x), Real.exp (r * bucketMean (u x) (b x) d)
      ≤ ∑ d ∈ occupied (b x), Real.exp (r * m) * ρ ^ (d + 1) := sum_le_sum hup
    _ ≤ ∑ d ∈ range N, Real.exp (r * m) * ρ ^ (d + 1) :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity
    _ = (∑ d ∈ range N, ρ ^ (d + 1)) * Real.exp (r * m) := by rw [← mul_sum, mul_comm]
    _ ≤ Real.exp ε * Real.exp (r * bucketMean (u x) (b x) (b x y)) :=
        mul_le_mul hsum hlow (Real.exp_pos _).le (Real.exp_pos _).le

/-- **`N_b = 50` and `ε ≥ 6`, reading A: the printed bound holds.** -/
theorem capeMech_dp_printed_fifty [MeasurableSpace A] {Adj : X → X → Prop} {ε Δ : ℝ} (hε : 6 ≤ ε) (hΔ : 0 < Δ) {u : X → A → ℝ}
    {b : X → A → ℕ} (hb : ∀ x, IsEqualWidth 50 (u x) (b x)) (hr : ∀ x y z, u x y - u x z ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε b)) (fun x => itemLaw (capeMech ε Δ u b x)) := by
  refine capeMech_dp_printed_of_large (by linarith) hΔ (by norm_num) hb hr ?_
  have h1 : (20 : ℝ) ≤ Real.exp (ε / 2) := by
    have h2 : Real.exp 3 ≤ Real.exp (ε / 2) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    have h5 : (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    linarith
  have h2 : Real.exp (-(ε / (2 * (50 : ℕ)))) ≤ 50 / 53 := by
    have h3 : (53 / 50 : ℝ) ≤ Real.exp (ε / (2 * (50 : ℕ))) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      push_cast
      linarith
    rw [Real.exp_neg, show (50 / 53 : ℝ) = (53 / 50)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h3
  calc (1 : ℝ) ≤ 20 * (1 - 50 / 53) := by norm_num
    _ ≤ _ := mul_le_mul h1 (by linarith) (by norm_num) (Real.exp_pos _).le

end EqualWidth

/-! ### The embedding table of the counterexample -/

section Example

/-- The utility levels of the row of the token `0`: the level `1` for the token `0`, one level in the interior of each interval
`2, …, N - 1` for the tokens `2, …, N - 1`, and the level `q` for all other tokens. -/
noncomputable def exLevel (N : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if 2 ≤ i ∧ i < N then q + (1 - q) * (((i : ℝ) - 1 / 100) / N) else q

/-- For `0 ≤ a ≤ 1` this point of the plane has the distance `a` from `(0, 0)` and the distance `1` from `(1, 0)`. -/
noncomputable def exPoint (a : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a ^ 2 / 2, √(a ^ 2 - a ^ 4 / 4)]

/-- **The embedding table of the counterexample**: `V` tokens in the plane. The token `1` is at `(1, 0)`. The token `i ≠ 1` is at the
distance `a_i` from the origin and at the distance `1` from the token `1`, where `e^(-λ_D a_i)` is the level `exLevel N e^(-λ_D) i`. -/
noncomputable def exEmbed (V N : ℕ) (lamD : ℝ) (i : Fin V) : EuclideanSpace ℝ (Fin 2) :=
  if i.val = 1 then !₂[1, 0] else exPoint (-Real.log (exLevel N (Real.exp (-lamD)) i) / lamD)

private theorem dist_exPoint_zero {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : dist (exPoint 0) (exPoint a) = a := by
  have h2 : 0 ≤ a ^ 2 - a ^ 4 / 4 := by nlinarith [mul_nonneg (sq_nonneg a) (by nlinarith : 0 ≤ 1 - a ^ 2 / 4)]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [exPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  rw [show (0 : ℝ) ^ 2 - 0 ^ 4 / 4 = 0 by norm_num, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt h2]
  rw [show ((0 : ℝ) ^ 2 / 2 - a ^ 2 / 2) ^ 2 + (a ^ 2 - a ^ 4 / 4) = a ^ 2 by ring, Real.sqrt_sq h0]

private theorem dist_one_exPoint {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (exPoint a) = 1 := by
  have h2 : 0 ≤ a ^ 2 - a ^ 4 / 4 := by nlinarith [mul_nonneg (sq_nonneg a) (by nlinarith : 0 ≤ 1 - a ^ 2 / 4)]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [exPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  rw [zero_sub, neg_sq, Real.sq_sqrt h2, show ((1 : ℝ) - a ^ 2 / 2) ^ 2 + (a ^ 2 - a ^ 4 / 4) = 1 by ring, Real.sqrt_one]

private theorem exLevel_mem {N : ℕ} {q : ℝ} (hq : q ≤ 1) (i : ℕ) : q ≤ exLevel N q i ∧ exLevel N q i ≤ 1 := by
  unfold exLevel
  split_ifs with h1 h2
  · exact ⟨hq, le_rfl⟩
  · have hi : (2 : ℝ) ≤ i := by exact_mod_cast h2.1
    have hN : (i : ℝ) ≤ N := by exact_mod_cast h2.2.le
    have h3 : 0 ≤ ((i : ℝ) - 1 / 100) / N := div_nonneg (by linarith) (by linarith)
    have h4 : ((i : ℝ) - 1 / 100) / N ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    constructor <;> nlinarith
  · exact ⟨le_rfl, hq⟩

section Rows

variable {V N : ℕ} {lamD : ℝ}

private theorem radius_mem (hD : 0 < lamD) (i : ℕ) :
    0 ≤ -Real.log (exLevel N (Real.exp (-lamD)) i) / lamD ∧ -Real.log (exLevel N (Real.exp (-lamD)) i) / lamD ≤ 1 := by
  have h := exLevel_mem (N := N) (Real.exp_le_one_iff.2 (by linarith : -lamD ≤ 0)) i
  have h0 := (Real.exp_pos (-lamD)).trans_le h.1
  have h1 := Real.log_nonpos h0.le h.2
  have h2 : -lamD ≤ Real.log (exLevel N (Real.exp (-lamD)) i) := (Real.le_log_iff_exp_le h0).2 h.1
  exact ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith)⟩

/-- The distances from the token `0`. -/
private theorem dist_token_zero (hD : 0 < lamD) (hV : 2 ≤ V) (i : Fin V) :
    dist (exEmbed V N lamD ⟨0, by omega⟩) (exEmbed V N lamD i) = -Real.log (exLevel N (Real.exp (-lamD)) i) / lamD := by
  have h0 : exEmbed V N lamD ⟨0, by omega⟩ = exPoint 0 := by simp [exEmbed, exLevel]
  rw [h0]
  unfold exEmbed
  split_ifs with h
  · rw [dist_comm, dist_one_exPoint le_rfl zero_le_one, h]
    simp [exLevel, hD.ne']
  · exact dist_exPoint_zero (radius_mem hD i).1 (radius_mem hD i).2

/-- The distances from the token `1`. -/
private theorem dist_token_one (hD : 0 < lamD) (hV : 2 ≤ V) (i : Fin V) :
    dist (exEmbed V N lamD ⟨1, by omega⟩) (exEmbed V N lamD i) = if i.val = 1 then 0 else 1 := by
  have h0 : exEmbed V N lamD ⟨1, by omega⟩ = !₂[1, 0] := by simp [exEmbed]
  rw [h0]
  unfold exEmbed
  split_ifs with h
  · exact dist_self _
  · exact dist_one_exPoint (radius_mem hD i).1 (radius_mem hD i).2

/-- No row of the table is constant. -/
private theorem row_nonconst (hD : 0 < lamD) (hV : 2 ≤ V) (x : Fin V) : ∃ y, 0 < dist (exEmbed V N lamD x) (exEmbed V N lamD y) := by
  by_contra! h
  have h1 := h ⟨0, by omega⟩
  have h2 := h ⟨1, by omega⟩
  have h3 := dist_triangle_left (exEmbed V N lamD ⟨1, by omega⟩) (exEmbed V N lamD ⟨0, by omega⟩) (exEmbed V N lamD x)
  rw [dist_token_one hD hV] at h3
  norm_num at h3
  linarith

/-- **The row of the token `0`.** -/
theorem exUtility_zero (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (i : Fin V) :
    capeUtility lamL lamD (fun _ => 1) (exEmbed V N lamD) ⟨0, by omega⟩ i = exLevel N (Real.exp (-lamD)) i := by
  have : Nonempty (Fin V) := ⟨i⟩
  have hi : (⨅ z, dist (exEmbed V N lamD ⟨0, by omega⟩) (exEmbed V N lamD z)) = 0 := le_antisymm
    ((ciInf_le (Set.finite_range _).bddBelow ⟨0, by omega⟩).trans_eq (dist_self _)) (le_ciInf fun z => dist_nonneg)
  have hs : (⨆ z, dist (exEmbed V N lamD ⟨0, by omega⟩) (exEmbed V N lamD z)) = 1 := by
    refine le_antisymm (ciSup_le fun z => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨1, by omega⟩ ?_)
    · rw [dist_token_zero hD hV]; exact (radius_mem hD z).2
    · rw [dist_comm, dist_token_one hD hV]; simp
  have h0 := (Real.exp_pos (-lamD)).trans_le (exLevel_mem (N := N) (Real.exp_le_one_iff.2 (by linarith : -lamD ≤ 0)) i).1
  rw [capeUtility, normDist, hi, hs, dist_token_zero hD hV, Real.one_rpow, one_mul, sub_zero, sub_zero, div_one, mul_div_cancel₀ _ hD.ne',
    neg_neg, Real.exp_log h0]

/-- **The row of the token `1`.** -/
theorem exUtility_one (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (i : Fin V) :
    capeUtility lamL lamD (fun _ => 1) (exEmbed V N lamD) ⟨1, by omega⟩ i = if i.val = 1 then 1 else Real.exp (-lamD) := by
  have : Nonempty (Fin V) := ⟨i⟩
  have hi : (⨅ z, dist (exEmbed V N lamD ⟨1, by omega⟩) (exEmbed V N lamD z)) = 0 := le_antisymm
    ((ciInf_le (Set.finite_range _).bddBelow ⟨1, by omega⟩).trans_eq (dist_self _)) (le_ciInf fun z => dist_nonneg)
  have hs : (⨆ z, dist (exEmbed V N lamD ⟨1, by omega⟩) (exEmbed V N lamD z)) = 1 := by
    refine le_antisymm (ciSup_le fun z => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ ?_)
    · rw [dist_token_one hD hV]; split_ifs <;> norm_num
    · rw [dist_token_one hD hV]; simp
  rw [capeUtility, normDist, hi, hs, dist_token_one hD hV, Real.one_rpow, one_mul, sub_zero, sub_zero, div_one]
  split_ifs <;> simp

end Rows

section Loss

variable {V N : ℕ} {lamL lamD : ℝ}

/-- The sum that normalizes the bucket weights in the row of the token `0`, without the common factor: one term for each of the `N`
nonempty buckets. -/
noncomputable def bucketSum (N : ℕ) (b : ℝ) : ℝ := 1 + Real.exp b + ∑ j ∈ Ico 2 N, Real.exp (b * (((j : ℝ) - 1 / 100) / N))

/-- The utility table of the example: constant clipped logits `1` and the embedding table `exEmbed`. -/
noncomputable abbrev exTable (V N : ℕ) (lamL lamD : ℝ) : Fin V → Fin V → ℝ :=
  capeUtility lamL lamD (fun _ => 1) (exEmbed V N lamD)

/-- In a row with the minimum `q` and the maximum `1`, the level `q + (1 - q) s` is in the interval `k` with `k ≤ N s ≤ k + 1`. -/
private theorem bucket_of_level {q : ℝ} (hq : q < 1) (hN : 0 < N) {u : Fin V → ℝ} {b : Fin V → ℕ} (hb : IsEqualWidth N u b)
    (h1 : (⨆ z, u z) = 1) (h0 : (⨅ z, u z) = q) {i : Fin V} {s : ℝ} (hs : u i = q + (1 - q) * s) :
    b i < N ∧ (b i : ℝ) ≤ N * s ∧ N * s ≤ b i + 1 := by
  obtain ⟨h2, h3, h4⟩ := hb i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : rowWidth N u = (1 - q) / N := by rw [rowWidth, h1, h0]
  have hq' : 0 < 1 - q := by linarith
  have e : (1 - q) * s = N * s * ((1 - q) / N) := by field_simp
  have hw0 : 0 < (1 - q) / N := div_pos hq' hN'
  rw [h0, hw, hs, e] at h3 h4
  exact ⟨h2, le_of_mul_le_mul_right (by linarith) hw0, le_of_mul_le_mul_right (by linarith) hw0⟩

private theorem q_lt_one (hD : 0 < lamD) : Real.exp (-lamD) < 1 := Real.exp_lt_one_iff.2 (by linarith)

private theorem row_facts (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (N : ℕ) (x : Fin V) :
    (∀ y, Real.exp (-lamD) ≤ exTable V N lamL lamD x y ∧ exTable V N lamL lamD x y ≤ 1) ∧
      (⨆ z, exTable V N lamL lamD x z) = 1 ∧ (⨅ z, exTable V N lamL lamD x z) = Real.exp (-lamD) :=
  capeUtility_row lamL hD.le _ x (row_nonconst hD hV x)

private theorem exTable_one (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (N : ℕ) (i : Fin V) :
    exTable V N lamL lamD ⟨1, by omega⟩ i = if i.val = 1 then 1 else Real.exp (-lamD) := exUtility_one lamL hD hV i

private theorem exTable_zero (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (N : ℕ) (i : Fin V) :
    exTable V N lamL lamD ⟨0, by omega⟩ i = exLevel N (Real.exp (-lamD)) i := exUtility_zero lamL hD hV i

variable {b : Fin V → Fin V → ℕ}

/-- The buckets of the row of the token `1`: this token is alone in the top bucket, and all other tokens are in the bottom bucket. -/
theorem bucket_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (i : Fin V) :
    b ⟨1, by omega⟩ i = if i.val = 1 then N - 1 else 0 := by
  obtain ⟨-, h1, h0⟩ := row_facts lamL hD hV N ⟨1, by omega⟩
  have hu := exTable_one lamL hD hV N i
  split_ifs at hu ⊢ with h
  · obtain ⟨h2, -, h4⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) h1 h0 (s := 1) (hu.trans (by ring))
    have : N ≤ b ⟨1, by omega⟩ i + 1 := by rw [mul_one] at h4; exact_mod_cast h4
    omega
  · obtain ⟨-, h3, -⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) h1 h0 (s := 0) (hu.trans (by ring))
    rw [mul_zero] at h3
    exact Nat.le_zero.1 (by exact_mod_cast h3)

/-- The buckets of the row of the token `0`: the tokens `0, 2, …, N - 1` are alone in their buckets, and all other tokens are in the
bottom bucket. No bucket is empty. -/
theorem bucket_zero (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x))
    (i : Fin V) : b ⟨0, by omega⟩ i = if i.val = 0 then N - 1 else if 2 ≤ i.val ∧ i.val < N then i.val - 1 else 0 := by
  obtain ⟨-, h1, h0⟩ := row_facts lamL hD hV N ⟨0, by omega⟩
  have hu := exTable_zero lamL hD hV N i
  unfold exLevel at hu
  split_ifs at hu ⊢ with h h'
  · obtain ⟨h2, -, h4⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) h1 h0 (s := 1) (hu.trans (by ring))
    have : N ≤ b ⟨0, by omega⟩ i + 1 := by rw [mul_one] at h4; exact_mod_cast h4
    omega
  · obtain ⟨-, h3, h4⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) h1 h0 hu
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [mul_div_cancel₀ _ hN'.ne'] at h3 h4
    have h5 : b ⟨0, by omega⟩ i < i.val := by
      have : (b ⟨0, by omega⟩ i : ℝ) < (i.val : ℝ) := by linarith
      exact_mod_cast this
    have h6 : i.val < b ⟨0, by omega⟩ i + 2 := by
      have : (i.val : ℝ) < (b ⟨0, by omega⟩ i : ℝ) + 2 := by linarith
      exact_mod_cast this
    omega
  · obtain ⟨-, h3, -⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) h1 h0 (s := 0) (hu.trans (by ring))
    rw [mul_zero] at h3
    exact Nat.le_zero.1 (by exact_mod_cast h3)

theorem bucketSize_one_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    bucketSize (b ⟨1, by omega⟩) ⟨1, by omega⟩ = 1 := by
  rw [bucketSize, card_eq_one]
  refine ⟨⟨1, by omega⟩, ?_⟩
  ext i
  rw [mem_bucket, bucket_one hD hV hN hb, bucket_one hD hV hN hb, mem_singleton, Fin.ext_iff, ite_eq_left (c := (1 : ℕ) = 1) rfl]
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => by omega, fun h' => absurd h' h⟩

theorem bucketSize_one_zero (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    bucketSize (b ⟨1, by omega⟩) ⟨0, by omega⟩ = V - 1 := by
  have h : bucket (b ⟨1, by omega⟩) (b ⟨1, by omega⟩ ⟨0, by omega⟩) = univ.erase ⟨1, by omega⟩ := by
    ext i
    rw [mem_bucket, bucket_one hD hV hN hb, bucket_one hD hV hN hb, mem_erase, Ne, Fin.ext_iff,
      ite_eq_right (c := (0 : ℕ) = 1) zero_ne_one]
    split_ifs with h
    · exact ⟨fun h' => by omega, fun h' => absurd h h'.1⟩
    · exact ⟨fun _ => ⟨h, mem_univ _⟩, fun _ => rfl⟩
  rw [bucketSize, h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private theorem bucket_zero_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) : b ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
  rw [bucket_zero hD hV hN hb]; norm_num

theorem bucketSize_zero_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    bucketSize (b ⟨0, by omega⟩) ⟨1, by omega⟩ = V - N + 1 := by
  have h : (bucket (b ⟨0, by omega⟩) (b ⟨0, by omega⟩ ⟨1, by omega⟩)).map Fin.valEmbedding = insert 1 (Ico N V) := by
    ext j
    rw [bucket_zero_one hD hV hN hb, mem_map, mem_insert, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_bucket, bucket_zero hD hV hN hb] at hi
      have := i.2
      rw [Fin.valEmbedding_apply]
      split_ifs at hi <;> omega
    · intro hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      rw [mem_bucket, bucket_zero hD hV hN hb]
      dsimp only
      split_ifs <;> omega
  rw [bucketSize, ← card_map, h, card_insert_of_notMem (by rw [mem_Ico]; omega), Nat.card_Ico]

/-- The largest size ratio over all inputs is `V - 1`. The row of the token `1` alone already has this ratio. -/
theorem sizeRatio_example (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    sizeRatio b = V - 1 := by
  have : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hc : ((V - 1 : ℕ) : ℝ) = (V : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · -- each row has two different nonempty buckets, so no bucket contains all tokens
    have h1 : bucketSize (b p.1.1) p.1.2 ≤ V - 1 := by
      obtain ⟨-, hs, hi⟩ := row_facts lamL hD hV N p.1.1
      obtain ⟨y₁, hy₁⟩ := exists_eq_ciSup_of_finite (f := fun z => exTable V N lamL lamD p.1.1 z)
      obtain ⟨y₀, hy₀⟩ := exists_eq_ciInf_of_finite (f := fun z => exTable V N lamL lamD p.1.1 z)
      rw [hs] at hy₁
      rw [hi] at hy₀
      obtain ⟨g1, -, g3⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) hs hi (s := 1) (hy₁.trans (by ring))
      obtain ⟨-, g4, -⟩ := bucket_of_level (q_lt_one hD) (by omega) (hb _) hs hi (s := 0) (hy₀.trans (by ring))
      have g5 : N ≤ b p.1.1 y₁ + 1 := by rw [mul_one] at g3; exact_mod_cast g3
      have g6 : b p.1.1 y₀ = 0 := by rw [mul_zero] at g4; exact Nat.le_zero.1 (by exact_mod_cast g4)
      have h2 : ∃ z, z ∉ bucket (b p.1.1) (b p.1.1 p.1.2) := by
        by_contra! h
        have a1 := mem_bucket.1 (h y₁)
        have a2 := mem_bucket.1 (h y₀)
        omega
      obtain ⟨z, hz⟩ := h2
      have h3 := card_lt_univ_of_notMem hz
      rw [Fintype.card_fin] at h3
      rw [bucketSize]; omega
    have h2 : (1 : ℝ) ≤ bucketSize (b p.2.1) p.2.2 := by exact_mod_cast bucketSize_pos (b p.2.1) p.2.2
    rw [← hc]
    exact (div_le_self (Nat.cast_nonneg _) h2).trans (by exact_mod_cast h1)
  · have h := le_sizeRatio b ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    rwa [bucketSize_one_one hD hV hN hb, bucketSize_one_zero hD hV hN hb, Nat.cast_one, div_one, hc] at h

private theorem score_mem (hD : 0 < lamD) (hV : 2 ≤ V) (x y : Fin V) :
    Real.exp (-lamD) ≤ score (exTable V N lamL lamD x) (b x) y ∧ score (exTable V N lamL lamD x) (b x) y ≤ 1 :=
  bucketMean_mem (apply_mem_occupied (b x) y) (fun z _ => ((row_facts lamL hD hV N x).1 z).1)
    (fun z _ => ((row_facts lamL hD hV N x).1 z).2)

private theorem score_one_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    score (exTable V N lamL lamD ⟨1, by omega⟩) (b ⟨1, by omega⟩) ⟨1, by omega⟩ = 1 := by
  refine bucketMean_eq (apply_mem_occupied _ _) fun y hy => ?_
  rw [bucket_one hD hV hN hb, bucket_one hD hV hN hb, ite_eq_left (c := (1 : ℕ) = 1) rfl] at hy
  rw [exTable_one lamL hD hV]
  split_ifs at hy ⊢
  · rfl
  · omega

private theorem score_zero_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    score (exTable V N lamL lamD ⟨0, by omega⟩) (b ⟨0, by omega⟩) ⟨1, by omega⟩ = Real.exp (-lamD) := by
  refine bucketMean_eq (apply_mem_occupied _ _) fun y hy => ?_
  rw [bucket_zero_one hD hV hN hb, bucket_zero hD hV hN hb] at hy
  rw [exTable_zero lamL hD hV, exLevel]
  split_ifs at hy ⊢ <;> first | rfl | omega

/-- The range sensitivity (reading A) of the example. -/
theorem rangeSens_example (lamL : ℝ) (hD : 0 < lamD) (hV : 2 ≤ V) (N : ℕ) :
    rangeSens (exTable V N lamL lamD) = 1 - Real.exp (-lamD) := by
  have : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · have h := (row_facts lamL hD hV N p.1).1
    linarith [(h p.2.1).2, (h p.2.2).1]
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩) (le_of_eq ?_)
    dsimp only
    rw [exTable_one lamL hD hV, exTable_one lamL hD hV]
    simp

/-- The same-output sensitivity (reading B) of the example. It has the same value. -/
theorem scoreSens_example (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) :
    scoreSens (exTable V N lamL lamD) b = 1 - Real.exp (-lamD) := by
  have : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · have h1 := score_mem (N := N) (lamL := lamL) (b := b) hD hV p.1 p.2.2
    have h2 := score_mem (N := N) (lamL := lamL) (b := b) hD hV p.2.1 p.2.2
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) (le_of_eq ?_)
    dsimp only
    rw [score_one_one hD hV hN hb, score_zero_one hD hV hN hb, abs_of_nonneg (by linarith [q_lt_one hD])]

private theorem coeff_mul (hD : 0 < lamD) (ε s : ℝ) :
    ε / (2 * (1 - Real.exp (-lamD))) * (Real.exp (-lamD) + (1 - Real.exp (-lamD)) * s) =
      ε / (2 * (1 - Real.exp (-lamD))) * Real.exp (-lamD) + ε / 2 * s := by
  have h : 1 - Real.exp (-lamD) ≠ 0 := by linarith [q_lt_one hD]
  field_simp

/-- The normalization of the row of the token `1`: two nonempty buckets. -/
private theorem bucketNorm_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (ε : ℝ) :
    ∑ d ∈ occupied (b ⟨1, by omega⟩),
      Real.exp (ε / (2 * (1 - Real.exp (-lamD))) * bucketMean (exTable V N lamL lamD ⟨1, by omega⟩) (b ⟨1, by omega⟩) d) =
      Real.exp (ε / (2 * (1 - Real.exp (-lamD))) * Real.exp (-lamD)) * (1 + Real.exp (ε / 2)) := by
  have ho : occupied (b ⟨1, by omega⟩) = {0, N - 1} := by
    ext c
    rw [mem_occupied, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rw [bucket_one hD hV hN hb]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by rw [bucket_one hD hV hN hb]; simp⟩
      · exact ⟨⟨1, by omega⟩, by rw [bucket_one hD hV hN hb]; simp⟩
  have m0 : bucketMean (exTable V N lamL lamD ⟨1, by omega⟩) (b ⟨1, by omega⟩) 0 = Real.exp (-lamD) + (1 - Real.exp (-lamD)) * 0 := by
    refine bucketMean_eq (by rw [ho]; simp) fun y hy => ?_
    rw [bucket_one hD hV hN hb] at hy
    rw [exTable_one lamL hD hV]
    split_ifs at hy ⊢
    · omega
    · ring
  have m1 : bucketMean (exTable V N lamL lamD ⟨1, by omega⟩) (b ⟨1, by omega⟩) (N - 1) =
      Real.exp (-lamD) + (1 - Real.exp (-lamD)) * 1 := by
    refine bucketMean_eq (by rw [ho]; simp) fun y hy => ?_
    rw [bucket_one hD hV hN hb] at hy
    rw [exTable_one lamL hD hV]
    split_ifs at hy ⊢
    · ring
    · omega
  rw [ho, sum_pair (by omega), m0, m1, coeff_mul hD, coeff_mul hD, Real.exp_add, Real.exp_add, mul_zero, Real.exp_zero, mul_one (ε / 2),
    mul_add]

/-- The normalization of the row of the token `0`: `N` nonempty buckets. -/
private theorem bucketNorm_zero (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (ε : ℝ) :
    ∑ d ∈ occupied (b ⟨0, by omega⟩),
      Real.exp (ε / (2 * (1 - Real.exp (-lamD))) * bucketMean (exTable V N lamL lamD ⟨0, by omega⟩) (b ⟨0, by omega⟩) d) =
      Real.exp (ε / (2 * (1 - Real.exp (-lamD))) * Real.exp (-lamD)) * bucketSum N (ε / 2) := by
  have ho : occupied (b ⟨0, by omega⟩) = insert 0 (insert (N - 1) (Ico 1 (N - 1))) := by
    ext c
    rw [mem_occupied, mem_insert, mem_insert, mem_Ico]
    constructor
    · rintro ⟨i, rfl⟩
      rw [bucket_zero hD hV hN hb]
      split_ifs <;> omega
    · rintro (rfl | rfl | hc)
      · exact ⟨⟨1, by omega⟩, bucket_zero_one hD hV hN hb⟩
      · exact ⟨⟨0, by omega⟩, by rw [bucket_zero hD hV hN hb]; simp⟩
      · refine ⟨⟨c + 1, by omega⟩, ?_⟩
        rw [bucket_zero hD hV hN hb, ite_eq_right (Nat.succ_ne_zero c), ite_eq_left (show 2 ≤ c + 1 ∧ c + 1 < N by omega), Nat.add_sub_cancel]
  have m0 : bucketMean (exTable V N lamL lamD ⟨0, by omega⟩) (b ⟨0, by omega⟩) 0 = Real.exp (-lamD) + (1 - Real.exp (-lamD)) * 0 := by
    refine bucketMean_eq (by rw [ho]; simp) fun y hy => ?_
    rw [bucket_zero hD hV hN hb] at hy
    rw [exTable_zero lamL hD hV, exLevel]
    split_ifs at hy ⊢ <;> first | omega | ring
  have m1 : bucketMean (exTable V N lamL lamD ⟨0, by omega⟩) (b ⟨0, by omega⟩) (N - 1) =
      Real.exp (-lamD) + (1 - Real.exp (-lamD)) * 1 := by
    refine bucketMean_eq (by rw [ho]; simp) fun y hy => ?_
    rw [bucket_zero hD hV hN hb] at hy
    rw [exTable_zero lamL hD hV, exLevel]
    split_ifs at hy ⊢ <;> first | omega | ring
  have m2 : ∀ c ∈ Ico 1 (N - 1), bucketMean (exTable V N lamL lamD ⟨0, by omega⟩) (b ⟨0, by omega⟩) c =
      Real.exp (-lamD) + (1 - Real.exp (-lamD)) * ((((c + 1 : ℕ) : ℝ) - 1 / 100) / N) := by
    intro c hc
    have hc' := mem_Ico.1 hc
    refine bucketMean_eq (by rw [ho]; simp only [mem_insert, hc, or_true]) fun y hy => ?_
    rw [bucket_zero hD hV hN hb] at hy
    rw [exTable_zero lamL hD hV, exLevel]
    split_ifs at hy ⊢
    · omega
    · rw [show y.val = c + 1 by omega]
    · omega
  have hs : ∑ c ∈ Ico 1 (N - 1), Real.exp (ε / 2 * ((((c + 1 : ℕ) : ℝ) - 1 / 100) / N)) =
      ∑ j ∈ Ico 2 N, Real.exp (ε / 2 * (((j : ℝ) - 1 / 100) / N)) := by
    rw [sum_Ico_add' (fun j : ℕ => Real.exp (ε / 2 * (((j : ℝ) - 1 / 100) / N))) 1 (N - 1) 1, Nat.sub_add_cancel (by omega)]
  rw [ho, sum_insert (by simp; omega), sum_insert (by simp), m0, m1,
    sum_congr rfl fun c hc => by rw [m2 c hc, coeff_mul hD, Real.exp_add], ← mul_sum, hs, coeff_mul hD, coeff_mul hD, Real.exp_add,
    Real.exp_add, mul_zero, Real.exp_zero, mul_one, mul_one, bucketSum]
  ring

theorem bucketSum_pos (N : ℕ) (b : ℝ) : 0 < bucketSum N b := by unfold bucketSum; positivity

/-- The probability of the output token `1` for the input token `1`. -/
theorem capeMech_one_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (ε : ℝ) :
    capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b ⟨1, by omega⟩ ⟨1, by omega⟩ =
      Real.exp (ε / 2) / (1 + Real.exp (ε / 2)) := by
  have h := coeff_mul hD ε 1
  rw [show Real.exp (-lamD) + (1 - Real.exp (-lamD)) * 1 = 1 by ring] at h
  rw [capeMech, bucketMech_eq, score_one_one hD hV hN hb, bucketSize_one_one hD hV hN hb, bucketNorm_one hD hV hN hb, h, Real.exp_add,
    Nat.cast_one, one_mul, mul_one, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The probability of the output token `1` for the input token `0`. -/
theorem capeMech_zero_one (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (ε : ℝ) :
    capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b ⟨0, by omega⟩ ⟨1, by omega⟩ =
      1 / (((V : ℝ) - N + 1) * bucketSum N (ε / 2)) := by
  rw [capeMech, bucketMech_eq, score_zero_one hD hV hN hb, bucketSize_zero_one hD hV hN hNV hb, bucketNorm_zero hD hV hN hNV hb,
    Nat.cast_add, Nat.cast_sub hNV, Nat.cast_one, mul_left_comm]
  nth_rw 1 [← mul_one (Real.exp _)]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **The privacy loss of the example in closed form**, for the output token `1` and the inputs `1` and `0`. -/
theorem loss_example (hD : 0 < lamD) (hV : 2 ≤ V) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) (ε : ℝ) :
    Real.log (capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b ⟨1, by omega⟩ ⟨1, by omega⟩ /
        capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b ⟨0, by omega⟩ ⟨1, by omega⟩) =
      Real.log ((V : ℝ) - N + 1) + ε / 2 + Real.log (bucketSum N (ε / 2)) - Real.log (1 + Real.exp (ε / 2)) := by
  have h1 : (0 : ℝ) < (V : ℝ) - N + 1 := by
    have : (N : ℝ) ≤ V := by exact_mod_cast hNV
    linarith
  have h2 := bucketSum_pos N (ε / 2)
  rw [capeMech_one_one hD hV hN hb, capeMech_zero_one hD hV hN hNV hb, div_div_eq_mul_div, div_one,
    Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_exp]
  ring

/-- **A criterion for the violation.** If `e^c (V - 1) e^(ε/2) (1 + e^(ε/2)) < (V - N + 1) S_N(ε/2)`, then the mechanism does not
satisfy the printed bound, even with the additional term `c`. -/
theorem not_dp_of_lt (hD : 0 < lamD) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) {ε c : ℝ}
    (h : Real.exp c * (((V : ℝ) - 1) * (Real.exp (ε / 2) * (1 + Real.exp (ε / 2)))) < ((V : ℝ) - N + 1) * bucketSum N (ε / 2)) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b + c))
      (fun x => itemLaw (capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b x)) := by
  intro hdp
  have hV : 2 ≤ V := hN.trans hNV
  have hne : (⟨0, by omega⟩ : Fin V) ≠ ⟨1, by omega⟩ := by rw [Ne, Fin.mk.injEq]; exact zero_ne_one
  have hd := hdp hne
  rw [close_measure_iff, Curve.pureDP, ← ENNReal.ofReal_zero] at hd
  have hle := le_of_indist_itemLaw le_rfl (fun a => (capeMech_pos _ _ _ _ _ a).le) hd ⟨1, by omega⟩
  have hV1 : (0 : ℝ) < (V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have h1 : (0 : ℝ) < (V : ℝ) - N + 1 := by
    have : (N : ℝ) ≤ V := by exact_mod_cast hNV
    linarith
  have h2 := bucketSum_pos N (ε / 2)
  have hE := Real.exp_pos (ε / 2)
  rw [add_zero, capeMech_one_one hD hV hN hb, capeMech_zero_one hD hV hN hNV hb, printedEps, sizeRatio_example hD hV hN hb,
    Real.exp_add, Real.exp_add, Real.exp_log hV1, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    show Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) by rw [← Real.exp_add]; congr 1; ring] at hle
  have h3 := mul_lt_mul_of_pos_left h hE
  linarith

private theorem sum_levels (hN : 2 ≤ N) : ∑ j ∈ Ico 2 N, ((j : ℝ) - 1 / 100) = ((N : ℝ) - 2) * (((N : ℝ) + 1) / 2 - 1 / 100) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    push_cast
    ring

/-- Each of the `N` terms of the normalization is at least `1`. -/
theorem le_bucketSum (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) : (N : ℝ) ≤ bucketSum N β := by
  have h1 := Real.one_le_exp hβ
  have h2 : ∑ _j ∈ Ico 2 N, (1 : ℝ) ≤ ∑ j ∈ Ico 2 N, Real.exp (β * (((j : ℝ) - 1 / 100) / N)) := by
    refine sum_le_sum fun j hj => Real.one_le_exp (mul_nonneg hβ (div_nonneg ?_ (Nat.cast_nonneg _)))
    have : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    linarith
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_ofNat] at h2
  unfold bucketSum
  linarith

/-- The tangent of the exponential function at `β / 2` gives a lower bound of the normalization. -/
theorem tangent_le_bucketSum (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    1 + Real.exp β + ((N : ℝ) - 2) * Real.exp (β / 2) ≤ bucketSum N β := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∀ j ∈ Ico 2 N, Real.exp (β / 2) * (1 - β / 2) + Real.exp (β / 2) * β / N * ((j : ℝ) - 1 / 100) ≤
      Real.exp (β * (((j : ℝ) - 1 / 100) / N)) := by
    intro j _
    have h := Real.add_one_le_exp (β * (((j : ℝ) - 1 / 100) / N) - β / 2)
    have e : Real.exp (β * (((j : ℝ) - 1 / 100) / N)) =
        Real.exp (β / 2) * Real.exp (β * (((j : ℝ) - 1 / 100) / N) - β / 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [e]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    ring
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_levels hN, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_ofNat] at h2
  have h3 : ((N : ℝ) - 2) * (Real.exp (β / 2) * (1 - β / 2)) +
      Real.exp (β / 2) * β / N * (((N : ℝ) - 2) * (((N : ℝ) + 1) / 2 - 1 / 100)) =
      ((N : ℝ) - 2) * Real.exp (β / 2) + Real.exp (β / 2) * β * ((N : ℝ) - 2) * (49 / 100) / N := by
    field_simp; ring
  rw [h3] at h2
  have h4 : 0 ≤ Real.exp (β / 2) * β * ((N : ℝ) - 2) * (49 / 100) / N := by
    have : (0 : ℝ) ≤ (N : ℝ) - 2 := by linarith
    positivity
  unfold bucketSum
  linarith

/-- The criterion for the violation with elementary terms only. Write `x = e^(ε/4)`. -/
theorem not_dp_of_elementary (hD : 0 < lamD) (hN : 2 ≤ N) (hNV : N ≤ V)
    (hb : ∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) {ε c : ℝ} (hε : 0 ≤ ε)
    (h : Real.exp c * (((V : ℝ) - 1) * (Real.exp (ε / 4) ^ 2 * (1 + Real.exp (ε / 4) ^ 2))) <
      ((V : ℝ) - N + 1) * (1 + Real.exp (ε / 4) ^ 2 + ((N : ℝ) - 2) * Real.exp (ε / 4))) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b + c))
      (fun x => itemLaw (capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b x)) := by
  refine not_dp_of_lt hD hN hNV hb ?_
  have e1 : Real.exp (ε / 2) = Real.exp (ε / 4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 := tangent_le_bucketSum hN (by linarith : 0 ≤ ε / 2)
  rw [show ε / 2 / 2 = ε / 4 by ring, e1] at h1
  have h2 : (0 : ℝ) ≤ (V : ℝ) - N + 1 := by
    have : (N : ℝ) ≤ V := by exact_mod_cast hNV
    linarith
  rw [e1]
  exact h.trans_le (mul_le_mul_of_nonneg_left h1 h2)

end Loss

end Example

/-! ### The main theorems -/

section Main

variable {V : ℕ} {lamL lamD : ℝ}

/-- `e^(5/4) < 3.4904` and `e^(7/4) < 5.755`. -/
private theorem exp_quarters : Real.exp (5 / 4) < 3.4904 ∧ Real.exp (7 / 4) < 5.755 := by
  have h := Real.exp_one_lt_d9
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (5 / 4) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (7 / 4) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)

private theorem exp_quarter : 1.284 < Real.exp (1 / 4) ∧ Real.exp (1 / 4) < 1.2841 := by
  have h := Real.exp_one_lt_d9
  have h' := Real.exp_one_gt_d9
  have e : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le ?_
    rw [e]; exact lt_trans (by norm_num) h'
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [e]; exact h.trans (by norm_num)

/-- **`N_b = 50`, all budgets `0 ≤ ε ≤ 5`, each vocabulary with at least `1000` tokens.** The printed bound fails. -/
theorem printed_bound_fails_fifty (hD : 0 < lamD) (hV : 1000 ≤ V) {b : Fin V → Fin V → ℕ}
    (hb : ∀ x, IsEqualWidth 50 (exTable V 50 lamL lamD x) (b x)) {ε : ℝ} (hε : 0 ≤ ε) (hε5 : ε ≤ 5) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b))
      (fun x => itemLaw (capeMech ε (1 - Real.exp (-lamD)) (exTable V 50 lamL lamD) b x)) := by
  have h := not_dp_of_elementary (c := 0) hD (by norm_num) (by omega) hb hε ?_
  · rwa [add_zero] at h
  have hV' : (1000 : ℝ) ≤ V := by exact_mod_cast hV
  have h1 : 1 ≤ Real.exp (ε / 4) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (ε / 4) < 3.4904 := (Real.exp_le_exp.2 (by linarith)).trans_lt exp_quarters.1
  rw [Real.exp_zero, one_mul]
  push_cast
  set x := Real.exp (ε / 4)
  have h3 : x ^ 3 ≤ 42.6 := (pow_le_pow_left₀ (by linarith) h2.le 3).trans (by norm_num)
  -- the polynomial inequality for `V = 1000`, and the slope in `V`
  have h4 : 999 * (x ^ 2 * (1 + x ^ 2)) < 951 * (1 + x ^ 2 + 48 * x) := by
    have : x * x ^ 3 ≤ x * 42.6 := mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  have h5 : x ^ 2 * (1 + x ^ 2) ≤ 1 + x ^ 2 + 48 * x := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ V - 1000)]

/-- **`N_b = 200`, all budgets `0 ≤ ε ≤ 7`, each vocabulary with at least `30522` tokens.** The printed bound fails. -/
theorem printed_bound_fails_two_hundred (hD : 0 < lamD) (hV : 30522 ≤ V) {b : Fin V → Fin V → ℕ}
    (hb : ∀ x, IsEqualWidth 200 (exTable V 200 lamL lamD x) (b x)) {ε : ℝ} (hε : 0 ≤ ε) (hε7 : ε ≤ 7) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b))
      (fun x => itemLaw (capeMech ε (1 - Real.exp (-lamD)) (exTable V 200 lamL lamD) b x)) := by
  have h := not_dp_of_elementary (c := 0) hD (by norm_num) (by omega) hb hε ?_
  · rwa [add_zero] at h
  have hV' : (30522 : ℝ) ≤ V := by exact_mod_cast hV
  have h1 : 1 ≤ Real.exp (ε / 4) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (ε / 4) < 5.755 := (Real.exp_le_exp.2 (by linarith)).trans_lt exp_quarters.2
  rw [Real.exp_zero, one_mul]
  push_cast
  set x := Real.exp (ε / 4)
  have h3 : x ^ 3 ≤ 190.7 := (pow_le_pow_left₀ (by linarith) h2.le 3).trans (by norm_num)
  have h4 : 30521 * (x ^ 2 * (1 + x ^ 2)) < 30323 * (1 + x ^ 2 + 198 * x) := by
    have : x * x ^ 3 ≤ x * 190.7 := mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  have h5 : x ^ 2 * (1 + x ^ 2) ≤ 1 + x ^ 2 + 198 * x := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ V - 30522)]

/-- **`N_b = 50` and `ε = 1`: the printed bound fails by more than `5/2`.** -/
theorem printed_bound_fails_fifty_excess (hD : 0 < lamD) (hV : 1000 ≤ V) {b : Fin V → Fin V → ℕ}
    (hb : ∀ x, IsEqualWidth 50 (exTable V 50 lamL lamD x) (b x)) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps 1 b + 5 / 2))
      (fun x => itemLaw (capeMech 1 (1 - Real.exp (-lamD)) (exTable V 50 lamL lamD) b x)) := by
  refine not_dp_of_elementary hD (by norm_num) (by omega) hb zero_le_one ?_
  have hV' : (1000 : ℝ) ≤ V := by exact_mod_cast hV
  obtain ⟨h1, h2⟩ := exp_quarter
  have e : Real.exp (5 / 2) = Real.exp (1 / 4) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  push_cast
  set x := Real.exp (1 / 4)
  have h3 : x ^ 10 * (x ^ 2 * (1 + x ^ 2)) ≤ 54 := by
    have a : x ^ 10 ≤ 1.2841 ^ 10 := pow_le_pow_left₀ (by linarith) h2.le 10
    have c : x ^ 2 ≤ 1.2841 ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
    calc x ^ 10 * (x ^ 2 * (1 + x ^ 2)) ≤ 1.2841 ^ 10 * (1.2841 ^ 2 * (1 + 1.2841 ^ 2)) := by gcongr
      _ ≤ 54 := by norm_num
  have h4 : 64 ≤ 1 + x ^ 2 + 48 * x := by nlinarith
  calc x ^ 10 * (((V : ℝ) - 1) * (x ^ 2 * (1 + x ^ 2))) = ((V : ℝ) - 1) * (x ^ 10 * (x ^ 2 * (1 + x ^ 2))) := by ring
    _ ≤ ((V : ℝ) - 1) * 54 := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ < ((V : ℝ) - 50 + 1) * 64 := by linarith
    _ ≤ ((V : ℝ) - 50 + 1) * (1 + x ^ 2 + (50 - 2) * x) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      linarith

/-- **The violation for each common positive sensitivity.** For the example with `N_b = 50`, `0 ≤ ε ≤ 3` and `V ≥ 1000`, the inequality as
printed fails for each positive value `Δ` in the exponent of the sampler, not only for the value `1 - e^(-λ_D)` of the two readings. The
two inputs use the same `Δ`. This follows easily from the two nonempty buckets of one row and the 50 nonempty buckets of the other. -/
theorem printed_bound_fails_any_sensitivity (hD : 0 < lamD) (hV : 1000 ≤ V) {b : Fin V → Fin V → ℕ}
    (hb : ∀ x, IsEqualWidth 50 (exTable V 50 lamL lamD x) (b x)) {ε Δ : ℝ} (hε : 0 ≤ ε) (hε3 : ε ≤ 3) (hΔ : 0 < Δ) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b)) (fun x => itemLaw (capeMech ε Δ (exTable V 50 lamL lamD) b x)) := by
  have hq : 0 < 1 - Real.exp (-lamD) := by linarith [q_lt_one hD]
  -- the sensitivity `Δ` and the budget `ε` give the same law as the sensitivity `1 - q` and the budget `η`
  set η := ε * (1 - Real.exp (-lamD)) / Δ with hη
  have hη0 : 0 ≤ η := by positivity
  have e1 : ∀ x, capeMech ε Δ (exTable V 50 lamL lamD) b x = capeMech η (1 - Real.exp (-lamD)) (exTable V 50 lamL lamD) b x := fun x => by
    rw [capeMech, capeMech, hη]; congr 1; field_simp
  have e2 : printedEps ε b = printedEps η b + (ε - η) := by rw [printedEps, printedEps]; ring
  simp only [e1]
  rw [e2]
  refine not_dp_of_lt hD (by norm_num) (by omega) hb ?_
  have hV' : (1000 : ℝ) ≤ V := by exact_mod_cast hV
  have hS := le_bucketSum (N := 50) (by norm_num) (by linarith : 0 ≤ η / 2)
  have h3 : Real.exp ε ≤ 20.1 := by
    refine (Real.exp_le_exp.2 hε3).trans ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
  have e3 : Real.exp (ε - η) * (Real.exp (η / 2) * (1 + Real.exp (η / 2))) = Real.exp (ε - η / 2) + Real.exp ε := by
    rw [mul_add, mul_one, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have h4 : Real.exp (ε - η / 2) ≤ Real.exp ε := Real.exp_le_exp.2 (by linarith)
  push_cast at hS ⊢
  calc Real.exp (ε - η) * (((V : ℝ) - 1) * (Real.exp (η / 2) * (1 + Real.exp (η / 2))))
      = ((V : ℝ) - 1) * (Real.exp (ε - η / 2) + Real.exp ε) := by rw [← e3]; ring
    _ ≤ ((V : ℝ) - 1) * 40.2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ < ((V : ℝ) - 50 + 1) * 50 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by linarith)

/-- **The small example**: `V = 8` tokens, `N_b = 5` buckets, `ε = 1/2`. -/
theorem printed_bound_fails_small (hD : 0 < lamD) {b : Fin 8 → Fin 8 → ℕ}
    (hb : ∀ x, IsEqualWidth 5 (exTable 8 5 lamL lamD x) (b x)) :
    ¬ DP (· ≠ ·) (Curve.pureDP (printedEps (1 / 2) b))
      (fun x => itemLaw (capeMech (1 / 2) (1 - Real.exp (-lamD)) (exTable 8 5 lamL lamD) b x)) := by
  have h := not_dp_of_elementary (c := 0) hD (by norm_num) (by norm_num) hb (by norm_num : (0 : ℝ) ≤ 1 / 2) ?_
  · rwa [add_zero] at h
  have h1 : 1 ≤ Real.exp (1 / 2 / 4) := Real.one_le_exp (by norm_num)
  have h2 : Real.exp (1 / 2 / 4) < 1.1333 := by
    refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  rw [Real.exp_zero, one_mul]
  push_cast
  set x := Real.exp (1 / 2 / 4)
  have h3 : x ^ 2 ≤ 1.1333 ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
  nlinarith

/-- The labels of the buckets that `capeRelease` uses: `N` equal-width intervals of the utility range of each row. -/
noncomputable def capeBuckets {A E : Type*} [PseudoMetricSpace E] (N : ℕ) (lamL lamD : ℝ) (L : A → ℝ) (φ : A → E) : A → A → ℕ :=
  fun x => widthBucket N (capeUtility lamL lamD L φ x)

/-- **The mechanism for one sensitive position**: the law of the replacement of the input token `x`. The public data are the number `N`
of the intervals, the weights `λ_L`, `λ_D`, the logits `L` of the context after clipping, and the embedding table `φ`. The budget is `ε`,
and the sensitivity in the exponent is `Δ`. The clipping of the logits is not a part of this definition. -/
noncomputable def capeRelease {A E : Type*} [Fintype A] [MeasurableSpace A] [PseudoMetricSpace E] (N : ℕ) (ε Δ lamL lamD : ℝ)
    (L : A → ℝ) (φ : A → E) (x : A) : Measure A :=
  itemLaw (capeMech ε Δ (capeUtility lamL lamD L φ) (capeBuckets N lamL lamD L φ) x)

/-- **The counterexample at the experimental default.** `V = 30522` tokens, `N_b = 50` buckets, `ε = 1`, `λ_L = 1/2`, `λ_D = 1`,
constant clipped logits `1`, and the artificial embedding table `exEmbed 30522 50 1` in the plane. Both readings of the sensitivity give
`Δ = 1 - e⁻¹`, the printed parameter is `1 + log 30521`, and the replacement of one input token violates it. -/
theorem cape_default_not_dp :
    rangeSens (capeUtility (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) = 1 - Real.exp (-1) ∧
      scoreSens (capeUtility (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) =
        1 - Real.exp (-1) ∧
      printedEps 1 (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) = 1 + Real.log 30521 ∧
      ¬ DP (· ≠ ·) (Curve.pureDP (1 + Real.log 30521))
        (capeRelease 50 1 (1 - Real.exp (-1)) (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) := by
  have hb : ∀ x, IsEqualWidth 50 (exTable 30522 50 (1 / 2) 1 x) (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1) x) :=
    fun x => widthBucket_isEqualWidth (by norm_num) _
  have hp : printedEps 1 (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) = 1 + Real.log 30521 := by
    rw [printedEps, sizeRatio_example one_pos (by norm_num) (by norm_num) hb]
    norm_num
  refine ⟨rangeSens_example _ one_pos (by norm_num) _, scoreSens_example one_pos (by norm_num) (by norm_num) hb, hp, ?_⟩
  rw [← hp]
  exact printed_bound_fails_fifty one_pos (by norm_num) hb zero_le_one (by norm_num)

private theorem fourteen_lt_log :
    14 < Real.log (Real.exp (1 / 2) / (1 + Real.exp (1 / 2)) / (1 / (30473 * bucketSum 50 (1 / 2)))) := by
  have hS := tangent_le_bucketSum (N := 50) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hx := exp_quarter.1
  have e1 : Real.exp (1 / 2) = Real.exp (1 / 4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num, e1] at hS
  have hS0 := bucketSum_pos 50 (1 / 2)
  rw [e1, div_div_eq_mul_div, div_one, Real.lt_log_iff_exp_lt (by positivity)]
  push_cast at hS
  set x := Real.exp (1 / 4)
  have h14 : Real.exp 14 ≤ 1202605 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 14).trans (by norm_num)
  have hx2 : 1.6486 ≤ x ^ 2 := by nlinarith
  have hS2 : 64.28 ≤ bucketSum 50 (1 / 2) := by linarith
  refine h14.trans_lt ?_
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  calc 1202605 * (1 + x ^ 2) < x ^ 2 * (30473 * 64.28) := by linarith
    _ ≤ _ := by gcongr

/-- **The size of the violation at the default.** The printed parameter is less than `11.4`, and the log ratio of the two
probabilities of the output token `1` is more than `14`. -/
theorem cape_default_numbers :
    1 + Real.log 30521 < 11.4 ∧
      14 < Real.log (capeMech 1 (1 - Real.exp (-1)) (capeUtility (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1))
          (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) 1 1 /
        capeMech 1 (1 - Real.exp (-1)) (capeUtility (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1))
          (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1)) 0 1) := by
  constructor
  · have h : Real.log 30521 < 10.4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num), show (10.4 : ℝ) = ((10 : ℕ) : ℝ) * 1 + 0.4 by norm_num, Real.exp_add, Real.exp_nat_mul]
      have h1 : (2.7182818283 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
      have h2 : (1.4 : ℝ) ≤ Real.exp 0.4 := le_trans (by norm_num) (Real.add_one_le_exp _)
      calc (30521 : ℝ) < 2.7182818283 ^ 10 * 1.4 := by norm_num
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  · have hb : ∀ x, IsEqualWidth 50 (exTable 30522 50 (1 / 2) 1 x) (capeBuckets 50 (1 / 2) 1 (fun _ => 1) (exEmbed 30522 50 1) x) :=
      fun x => widthBucket_isEqualWidth (by norm_num) _
    have h1 := capeMech_one_one one_pos (by norm_num) (by norm_num) hb 1
    have h2 := capeMech_zero_one one_pos (by norm_num) (by norm_num) (by norm_num) hb 1
    change 14 < Real.log (capeMech 1 (1 - Real.exp (-1)) (exTable 30522 50 (1 / 2) 1) _ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ /
      capeMech 1 (1 - Real.exp (-1)) (exTable 30522 50 (1 / 2) 1) _ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
    rw [h1, h2, show (((30522 : ℕ) : ℝ) - ((50 : ℕ) : ℝ) + 1) = 30473 by norm_num]
    exact fourteen_lt_log

/-- **The repair of the mechanism for one position, reading B.** For each embedding table, each vector of logits, each pair of weights and each
adjacency: if `Δ` is at least the same-output sensitivity of the representative scores, then the mechanism with `N ≥ 1` intervals
satisfies the printed bound with the additional term `log N`. -/
theorem capeRelease_dp {A E : Type*} [Fintype A] [MeasurableSpace A] [PseudoMetricSpace E] (Adj : A → A → Prop) {N : ℕ} (hN : 0 < N)
    {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) (lamL lamD : ℝ) (L : A → ℝ) (φ : A → E)
    (hs : scoreSens (capeUtility lamL lamD L φ) (capeBuckets N lamL lamD L φ) ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε (capeBuckets N lamL lamD L φ) + Real.log N)) (capeRelease N ε Δ lamL lamD L φ) :=
  capeMech_dp_equalWidth hε hΔ hN (fun _ => widthBucket_isEqualWidth hN _) fun x x' y _ =>
    (le_ciSup (f := fun p : A × A × A => |score (capeUtility lamL lamD L φ p.1) (capeBuckets N lamL lamD L φ p.1) p.2.2 -
      score (capeUtility lamL lamD L φ p.2.1) (capeBuckets N lamL lamD L φ p.2.1) p.2.2|)
      (Set.finite_range _).bddAbove (x, x', y)).trans hs

/-- **The repair of the mechanism for one position, reading A.** The same bound if `Δ` is at least the largest utility range of a row. -/
theorem capeRelease_dp_range {A E : Type*} [Fintype A] [MeasurableSpace A] [PseudoMetricSpace E] (Adj : A → A → Prop) {N : ℕ}
    (hN : 0 < N) {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) (lamL lamD : ℝ) (L : A → ℝ) (φ : A → E)
    (hs : rangeSens (capeUtility lamL lamD L φ) ≤ Δ) :
    DP Adj (Curve.pureDP (printedEps ε (capeBuckets N lamL lamD L φ) + Real.log N)) (capeRelease N ε Δ lamL lamD L φ) :=
  capeMech_dp_equalWidth_range hε hΔ (fun _ => widthBucket_isEqualWidth hN _) fun x y z =>
    (le_ciSup (f := fun p : A × A × A => capeUtility lamL lamD L φ p.1 p.2.1 - capeUtility lamL lamD L φ p.1 p.2.2)
      (Set.finite_range _).bddAbove (x, y, z)).trans hs

/-- **No constant below `log (N / 2)` is valid uniformly, for either reading.** For each `N ≥ 2` and each `c < log (N / 2)` there are a
budget `ε > 0` and a vocabulary size `V ≥ N` such that the example is not differentially private with the printed parameter plus `c`, for
each equal-width assignment of the labels. Together with `capeMech_dp_log_half` this gives the least additional constant that is valid
uniformly over all positive budgets and all vocabulary sizes, for reading A and rows that are not constant. The theorem says nothing about
one fixed budget or one fixed vocabulary size. It follows easily from the counterexample family and the count of the nonempty buckets. -/
theorem log_half_optimal (lamL : ℝ) (hD : 0 < lamD) {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : c < Real.log (N / 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : ℕ, N ≤ V ∧ ∀ b : Fin V → Fin V → ℕ, (∀ x, IsEqualWidth N (exTable V N lamL lamD x) (b x)) →
      ¬ DP (· ≠ ·) (Curve.pureDP (printedEps ε b + c))
        (fun x => itemLaw (capeMech ε (1 - Real.exp (-lamD)) (exTable V N lamL lamD) b x)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ : Real.exp c * 2 < N := by
    have := (Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < N / 2)).1 hc
    linarith
  set m := (Real.exp c * 2 + N) / 2 with hm
  -- a small budget
  have hcont : Continuous fun ε : ℝ => Real.exp c * (Real.exp (ε / 2) * (1 + Real.exp (ε / 2))) := by fun_prop
  have h0 : Real.exp c * (Real.exp ((0 : ℝ) / 2) * (1 + Real.exp ((0 : ℝ) / 2))) < m := by
    rw [zero_div, Real.exp_zero, hm]; linarith
  have hev := (hcont.tendsto 0).eventually (gt_mem_nhds h0)
  obtain ⟨ε, hε1, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hε0 : 0 < ε := hε
  -- a large vocabulary
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) * N / (N - m))
  have hNm : 0 < (N : ℝ) - m := by rw [hm]; linarith
  rw [div_lt_iff₀ hNm] at hn
  refine ⟨ε, hε0, max n N, le_max_right _ _, fun b hb => not_dp_of_lt hD hN (le_max_right _ _) hb ?_⟩
  have hV1 : (n : ℝ) ≤ (max n N : ℕ) := by exact_mod_cast le_max_left n N
  have hV2 : (N : ℝ) ≤ (max n N : ℕ) := by exact_mod_cast le_max_right n N
  set V : ℝ := ((max n N : ℕ) : ℝ)
  have hS := le_bucketSum hN (by linarith : 0 ≤ ε / 2)
  calc Real.exp c * ((V - 1) * (Real.exp (ε / 2) * (1 + Real.exp (ε / 2))))
      = (V - 1) * (Real.exp c * (Real.exp (ε / 2) * (1 + Real.exp (ε / 2)))) := by ring
    _ ≤ (V - 1) * m := mul_le_mul_of_nonneg_left hε1.le (by linarith)
    _ < (V - N + 1) * N := by
      have h1 : (n : ℝ) * (N - m) ≤ V * (N - m) := mul_le_mul_of_nonneg_right hV1 hNm.le
      have h2 : 0 < m := by rw [hm]; linarith [Real.exp_pos c]
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by linarith)

end Main

/-! ### Equal numbers of nonempty buckets are not sufficient for reading B -/

section EqualCounts

/-- The utility table of the example with equal bucket counts: four tokens, one row for each input. -/
noncomputable def eqTable : Fin 4 → Fin 4 → ℝ :=
  ![![0.96, 0.9504, 0.99, 0.99], ![0.9504, 0.96, 0.99, 0.99], ![0.9504, 0.9504, 1, 0.9988], ![0.9504, 0.9504, 0.9988, 1]]

/-- The labels of the `50` equal-width intervals for the rows of `eqTable`. -/
def eqLabel : Fin 4 → Fin 4 → ℕ := ![![12, 0, 49, 49], ![0, 12, 49, 49], ![0, 0, 49, 48], ![0, 0, 48, 49]]

private theorem isEqualWidth_of {A : Type*} [Finite A] {N : ℕ} {u : A → ℝ} {b : A → ℕ} {y₀ y₁ : A} (h0 : ∀ z, u y₀ ≤ u z)
    (h1 : ∀ z, u z ≤ u y₁)
    (h : ∀ y, b y < N ∧ u y₀ + b y * ((u y₁ - u y₀) / N) ≤ u y ∧ u y ≤ u y₀ + (b y + 1) * ((u y₁ - u y₀) / N)) :
    IsEqualWidth N u b := by
  have : Nonempty A := ⟨y₀⟩
  have e0 : (⨅ z, u z) = u y₀ := le_antisymm (ciInf_le (Set.finite_range u).bddBelow y₀) (le_ciInf h0)
  have e1 : (⨆ z, u z) = u y₁ := le_antisymm (ciSup_le h1) (le_ciSup (Set.finite_range u).bddAbove y₁)
  intro y
  rw [rowWidth, e0, e1]
  exact h y

/-- All tokens of one bucket have the same utility, so each representative score is the utility of the token. -/
private theorem score_eq (x y : Fin 4) : score (eqTable x) (eqLabel x) y = eqTable x y := by
  refine bucketMean_eq (apply_mem_occupied _ _) fun z hz => ?_
  fin_cases x <;> fin_cases y <;> fin_cases z <;> first | rfl | exact absurd hz (by decide)

/-- **Equal bucket counts do not repair the printed bound under reading B.** Four tokens, `50` intervals, `ε = 6`. The labels are the
equal-width labels, each row has exactly three nonempty buckets, and the same-output sensitivity of the representative scores is at
most `Δ = 1/100`. The printed bound `6 + log 2` fails. (For reading A, equal counts are sufficient by `capeMech_dp_of_equal_counts`.) -/
theorem equal_counts_not_dp :
    (∀ x, IsEqualWidth 50 (eqTable x) (eqLabel x)) ∧ (∀ x, #(occupied (eqLabel x)) = 3) ∧
      (∀ x x' y, |score (eqTable x) (eqLabel x) y - score (eqTable x') (eqLabel x') y| ≤ 1 / 100) ∧
      printedEps 6 eqLabel = 6 + Real.log 2 ∧
      ¬ DP (· ≠ ·) (Curve.pureDP (6 + Real.log 2)) (fun x => itemLaw (capeMech 6 (1 / 100) eqTable eqLabel x)) := by
  refine ⟨fun x => ?_, by decide, fun x x' y => ?_, ?_, fun h => ?_⟩
  · fin_cases x
    · refine isEqualWidth_of (y₀ := 1) (y₁ := 2) ?_ ?_ ?_ <;> intro z <;> fin_cases z <;> norm_num [eqTable, eqLabel]
    · refine isEqualWidth_of (y₀ := 0) (y₁ := 2) ?_ ?_ ?_ <;> intro z <;> fin_cases z <;> norm_num [eqTable, eqLabel]
    · refine isEqualWidth_of (y₀ := 0) (y₁ := 2) ?_ ?_ ?_ <;> intro z <;> fin_cases z <;> norm_num [eqTable, eqLabel]
    · refine isEqualWidth_of (y₀ := 0) (y₁ := 3) ?_ ?_ ?_ <;> intro z <;> fin_cases z <;> norm_num [eqTable, eqLabel]
  · rw [score_eq, score_eq, abs_le]
    fin_cases x <;> fin_cases x' <;> fin_cases y <;> norm_num [eqTable]
  · have h2 : sizeRatio eqLabel = 2 := by
      refine le_antisymm (ciSup_le fun p => ?_) ?_
      · have a1 : ∀ x y, bucketSize (eqLabel x) y ≤ 2 := by decide
        have a2 : (1 : ℝ) ≤ bucketSize (eqLabel p.2.1) p.2.2 := by exact_mod_cast bucketSize_pos _ _
        exact (div_le_self (Nat.cast_nonneg _) a2).trans (by exact_mod_cast a1 p.1.1 p.1.2)
      · have := le_sizeRatio eqLabel 2 2 0 2
        rwa [show bucketSize (eqLabel 2) 0 = 2 by decide, show bucketSize (eqLabel 2) 2 = 1 by decide, Nat.cast_one, div_one,
          Nat.cast_ofNat] at this
    rw [printedEps, h2]
  · have hd := h (show (2 : Fin 4) ≠ 0 by decide)
    rw [close_measure_iff, Curve.pureDP, ← ENNReal.ofReal_zero] at hd
    have hle := le_of_indist_itemLaw le_rfl (fun a => (capeMech_pos _ _ _ _ _ a).le) hd 0
    have m : ∀ x y, bucketMean (eqTable x) (eqLabel x) (eqLabel x y) = eqTable x y := score_eq
    have o0 : occupied (eqLabel 0) = {eqLabel 0 0, eqLabel 0 1, eqLabel 0 2} := by decide
    have o2 : occupied (eqLabel 2) = {eqLabel 2 0, eqLabel 2 2, eqLabel 2 3} := by decide
    rw [add_zero, capeMech, capeMech, bucketMech_eq, bucketMech_eq, score_eq, score_eq, o0, o2,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      m, m, m, m, m, m, show bucketSize (eqLabel 0) 0 = 1 by decide, show bucketSize (eqLabel 2) 0 = 2 by decide,
      Real.exp_add, Real.exp_log two_pos] at hle
    -- all exponents relative to the smallest one
    have e1 : Real.exp (6 / (2 * (1 / 100)) * eqTable 0 0) = Real.exp 285.12 * Real.exp 2.88 := by
      rw [← Real.exp_add]; congr 1; norm_num [eqTable]
    have e2 : Real.exp (6 / (2 * (1 / 100)) * eqTable 0 1) = Real.exp 285.12 := by congr 1; norm_num [eqTable]
    have e3 : Real.exp (6 / (2 * (1 / 100)) * eqTable 0 2) = Real.exp 285.12 * (Real.exp 2.88 * Real.exp 9) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num [eqTable]
    have e4 : Real.exp (6 / (2 * (1 / 100)) * eqTable 2 0) = Real.exp 285.12 := by congr 1; norm_num [eqTable]
    have e5 : Real.exp (6 / (2 * (1 / 100)) * eqTable 2 2) = Real.exp 285.12 * (Real.exp 6 * Real.exp 9 * Real.exp (-0.12)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num [eqTable]
    have e6 : Real.exp (6 / (2 * (1 / 100)) * eqTable 2 3) =
        Real.exp 285.12 * (Real.exp 6 * Real.exp 9 * Real.exp (-0.12) * Real.exp (-0.36)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num [eqTable]
    rw [e1, e2, e3, e4, e5, e6] at hle
    have hA := Real.exp_pos 285.12
    have hy : 1 ≤ Real.exp 2.88 := Real.one_le_exp (by norm_num)
    have h6 := Real.exp_pos 6
    have h9 : 10 ≤ Real.exp 9 := le_trans (by norm_num) (Real.add_one_le_exp 9)
    have h12 : 0.88 ≤ Real.exp (-0.12) := le_trans (by norm_num) (Real.add_one_le_exp _)
    have h36 : 0.64 ≤ Real.exp (-0.36) := le_trans (by norm_num) (Real.add_one_le_exp _)
    generalize Real.exp 285.12 = A at *
    generalize Real.exp 2.88 = y at *
    generalize Real.exp 6 = s at *
    generalize Real.exp 9 = t at *
    generalize Real.exp (-0.12) = p at *
    generalize Real.exp (-0.36) = q at *
    push_cast at hle
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)] at hle
    have hpq : 1.4432 ≤ p * (1 + q) := le_trans (by norm_num) (mul_le_mul h12 (by linarith : 1.64 ≤ 1 + q) (by norm_num) (by linarith))
    have hst : 0 < s * t := by positivity
    -- after the division by the common factors the inequality contradicts `s (y + 1 + y t) < y (1 + s t p (1 + q))`
    have key : s * (y + 1 + y * t) < y * (1 + s * t * (p * (1 + q))) := by
      have k1 := mul_le_mul_of_nonneg_left hpq hst.le
      have k2 : s * 10 ≤ s * t := mul_le_mul_of_nonneg_left h9 h6.le
      have k3 : s * (y + 1 + y * t) ≤ y * (s * (2 + t)) := by nlinarith [mul_le_mul_of_nonneg_left hy h6.le]
      refine k3.trans_lt (mul_lt_mul_of_pos_left ?_ (by linarith))
      linarith
    have key2 := mul_lt_mul_of_pos_left key (by positivity : 0 < 2 * A * A)
    linarith

end EqualCounts

end BucketExp

end DPLean
