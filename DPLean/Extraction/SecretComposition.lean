import DPLean.Sampling.PrivateSampler

/-!
# Composition of `(p, r)`-secret protection: the additive rule fails, and a product bound holds

SecPE (arXiv 2510.10990, version 1), Theorem 3 ("Naive Composition"), read with the index-guessing game of its Appendix C.1. The
theorem says: if the first release is `(p₁, r₁)`-protected, and the second release is `(p₂, r₂)`-protected for each fixed output of
the first, then the pair is `(max p₁ p₂, r₁ + r₂)`-protected. **The inequality as printed fails for these parameters:**
`p₁ = p₂ = 10⁻⁴` and `r₁ = r₂ = 10⁻³`. Two deterministic releases then have the joint reconstruction probability `10⁻²`, and the
printed bound is `2 * 10⁻³`. The value `p = 10⁻⁴` and the ratios `r / p = 10` and `50` are budget choices of the experiments of the
paper. The two releases of the counterexample are artificial. They are not the mechanism of the paper.

What stays valid: Theorem 2 of SecPE invokes the domination of Gaussian experiments. It does not invoke Theorem 3. So the counterexample
alone has no direct implication for the pipeline or for the reported experiments. This file says nothing about Lemma 3.2 of SecPE (the
conversion from Gaussian differential privacy to secret protection).

An independent audit (`reviews/codex_scan10_lean_audit_d1.md`, Section 4) compared the definitions and the claims with arXiv version 1.
For the proceedings version (ICLR 2026) the audit checked only the abstract. The theorem of the proceedings version was not checked, so
this file makes no statement about it.

## The setting

We use the indexed guessing game of Appendix C.1. Definition 3.1 of Hush! (arXiv 2506.00201, version 1) also specifies this game. A finite
candidate family `X` represents the possible values of one protected secret. The remaining information is fixed. A release is a channel
`A : X → Y → ℝ`, with the output probabilities `A x` for the candidate `x`. An index is drawn from a prior `π` with `max π ≤ p`
(`AdmissiblePrior`). The number `recon` is the probability of a correct guess, and `SecretProtected p r A` says that it is at most `r`
for every prior whose atoms are at most `p` and every randomized attack.

The attacker knows the prior and the channels, and observes the complete released transcript: both outputs of a pair (`seqComp`), or all
outputs of `T` adaptive releases (`adaptComp`). The definition `SecretProtected` does not say that the channel rows are probability laws.
The theorems require this separately (`IsLaw`). The second channel must satisfy its guarantee for every fixed first output. This
hypothesis gives no guarantee for a posterior that exceeds the prior cap.

For `p > 0`, an admissible prior exists only if `X` has at least `⌈1 / p⌉` elements. For a smaller set `SecretProtected` is true without
content. The theorems about exact values assume that the set is large enough.

| Modelling choice | Relation to the paper |
|---|---|
| The attacker guesses the index of the candidate | as in Appendix C.1, and in Hush! (arXiv 2506.00201, version 1) |
| Definition 3.1 read literally, with one fixed known secret as the target | not used: a constant guess then always wins (not in Lean) |
| One protected secret with many values; the other records are fixed | our interpretation of the indexed game; Definition 3.1 is less exact |
| Uniform prior on exactly `1 / p` candidates | admissible in the paper |
| Deterministic releases; a second release that ignores the first output | special cases of the paper |
| The second release is protected for each fixed first output | matches the proof in the paper |
| The second release is protected against the posterior after the first output | not used: stronger, and not a hypothesis of the paper |
| Finite sets of candidates and of outputs | a restriction of this file; it is sufficient for a counterexample |

## The results

*The additive rule.*

* `additive_rule_fails_ratio_ten`, `additive_rule_fails_ratio_fifty`, `not_naiveCompositionRule`: at the experimental cap `10⁻⁴`, two
  artificial digit releases with the ratio `10` have the joint probability `1 / 100` (printed `1 / 500`). Two digit releases with the
  ratio `50` have the joint probability `1 / 4` (printed `1 / 100`).
* `digit_releases`: positive integer digit sizes `c₁`, `c₂` with `c₁ c₂ ≤ m` give the optimal success probabilities `c₁ / m`, `c₂ / m` and
  `c₁ c₂ / m` under the uniform prior on `m` candidates.
* `nine_candidates` and `unequal_caps` illustrate the two failures of the printed proof. Their prior caps are `1 / 9`, and `1 / 100` with
  `1 / 10`. These caps are far larger than the experimental cap. `nine_candidates`: joint probability `1`, printed `2 / 3`.
* `unequal_caps`, `not_naiveCompositionRule_unequal_caps`: the cap `max p₁ p₂` also fails. `secretProtected_seqComp_min` is a valid rule
  with the cap `p = min p₁ p₂ > 0` and the bound `min 1 (r₁ ⌈1 / p⌉ r₂)`.
* `naiveCompositionRule_iff`: for `p = 1 / m` and `r₁, r₂ ∈ [p, 1]`, the additive rule holds for all pairs of releases exactly when the
  optimum `exactValue` (below) is at most `r₁ + r₂`.
* `naiveCompositionRule_iff_of_small`: put `a = r₁ / p` and `b = r₂ / p`. If `a b ≤ m`, and if `b` is an integer or `(⌊b⌋ + 1) a ≤ m`, this
  condition reduces to `(a - 1) (b - 1) ≤ 1`. The hypothesis `a b ≤ m` cannot be removed: for `m = 4` and `a = b = 3` the additive rule
  holds, and `(a - 1) (b - 1) = 4` (`naiveCompositionRule_of_capped_product`).

*Upper bounds.*

* `secretProtected_seqComp`: for each `p > 0`, two adaptive releases have the reconstruction bound `min 1 (r₁ ⌈1 / p⌉ r₂)`.
* `secretProtected_adaptComp`: for each `p > 0` and `T ≥ 1` releases with the budgets `r_0, …, r_{T-1}`, the bound is
  `min 1 (r_0 ∏_{t=1}^{T-1} (⌈1 / p⌉ r_t))`.
* `secretProtected_seqComp_reciprocal`, `secretProtected_adaptComp_reciprocal`: when `p = 1 / m` for a positive integer `m`, the bounds
  become `min 1 (r₁ r₂ / p)` and `min 1 (p ∏_{t<T} (r_t / p))`. The second one also covers `T = 0`.
* `product_rule_fails_two_thirds`: the product formula `r₁ r₂ / p` fails in general without the hypothesis that `1 / p` is an integer. At
  `p = r₁ = r₂ = 2 / 3`, two independent binary releases permit an attack with success `20 / 27`, and the formula gives `2 / 3`. This is
  one cap. The file does not say for which other caps the formula fails.

*Exact values.* Let `p = 1 / m`, where `m ≥ 1` is an integer, and fix a finite candidate set with at least `m` elements.

* `isGreatest_recon_seqComp`: let `r₁, r₂ ∈ [p, 1]`, `a = r₁ / p`, `b = r₂ / p` and `k = ⌊b⌋`. Then
  `min (m, a b, k a + (b - k) (m - k a)) / m` (`exactValue`) is the greatest reconstruction probability over all adaptive pairs of channels
  with these budgets and finite output sets, all admissible priors and all randomized joint attacks. The maximum is attained.
* `exactValue_eq_product_iff`: the optimum is equal to the capped product `min 1 (a b / m)` exactly if `b` is an integer, or
  `(k + 1) a ≤ m`, or `m ≤ k a`.
* `exactValue_two`: for `m = 2` the optimum is `1 - 2 (1 - r₁) (1 - r₂)`. `isGreatest_two_candidates`: for `p = 1 / 2` and
  `r₁ = r₂ = 7 / 10` it is `41 / 50`, and the product is `49 / 50`. This is the binary case, which is known (see "Earlier work").
* `exactValue_order`: for `p = 1 / 3`, the ratios `3 / 2` and then `5 / 2` have the optimum `1`, and the ratios `5 / 2` and then `3 / 2` have
  the optimum `11 / 12`. This is a statement about the optimum over all adaptive mechanisms with a budget for each stage. It does not say
  that the display order of two given outputs changes the information of an observer.
* `isGreatest_recon_adaptComp`: for `T` releases with positive integer ratios `r_t / p`, the capped product bound is attained.
  `ten_releases`: ten artificial releases with the ratio `2` at `p = 10⁻⁴` reach `1024 / 10000`. The sum of the budgets is `20 / 10000`.

## The proof

*Where the printed argument stops.* The two prior constraints together require the smaller cap. The printed proof also applies the second
guarantee after it observes the first output and conditions on an unsuccessful intermediate guess. The resulting prior can exceed the
cap. For example, in `nine_candidates` the cap is `1 / 9`. The largest posterior probability is `1 / 3` after the first output, and it can
be `1 / 2` after an unsuccessful guess (from the audit report; not in Lean).

*The upper bound.* The proof here moves the original prior to the `⌈1 / p⌉` candidates with the largest conditional success probabilities
(`exists_prior_on_small_set`). It applies the second guarantee to the uniform prior on that set. So the second release has a total success
of at most `⌈1 / p⌉ r₂` on these candidates, for each first output. The best guess after the first release gives the factor `r₁`.

*The exact value.* A fractional-knapsack bound limits the second-stage success weights at each first output. Cyclic shifts of one profile
attain the first-stage constraint. The second channel reports the first `k = ⌊b⌋` labels deterministically, and reports the next label with
probability `b - k`. All remaining probability is assigned to the label zero. The decoder guesses the candidate that corresponds to the
reported label.

## Limits

The exact values need that `1 / p` is an integer and that there are at least `1 / p` candidates. For other `p` the file has only an upper
bound, with no claim of sharpness. For `T > 2` releases the exact value is proved only for integer ratios. Continuous outputs are not in
Lean.

## Earlier work

The verdicts are from the audit report (Section 4.10), after a search on 24 December 2026. The search was not exhaustive.

| Result | Verdict | Basis |
|---|---|---|
| Counterexample to Theorem 3 of SecPE, in the indexed interpretation | NOT FOUND | We did not find an earlier public counterexample. |
| Product upper bound for `p = 1 / m` | FOLLOWS EASILY | Adaptive composition of maximal leakage, and the reduction to a finite prior support. |
| Bound with `⌈1 / p⌉` | FOLLOWS EASILY | The same column-maximum argument on a support of `⌈1 / p⌉` candidates. |
| Attainment for integer ratios (`isGreatest_recon_adaptComp`) | FOLLOWS EASILY | Digit channels and the formula for the guessing probability. |
| Exact optimum for `m = 2` and real budgets | PARTLY KNOWN | The binary-input result of ISIT 2022. |
| Exact optimum for general `m` and real budgets (`isGreatest_recon_seqComp`) | PARTLY KNOWN | ISIT 2022 and ISIT 2026. The extent of the overlap is not established. |
| `exactValue_eq_product_iff` | FOLLOWS EASILY | Comparison of the three terms of the optimum. |
| `naiveCompositionRule_iff`, `naiveCompositionRule_iff_of_small` | FOLLOWS EASILY | The attained optimum and elementary algebra. |
| `exactValue_order` | FOLLOWS EASILY | Evaluation of the optimum. The ternary result of ISIT 2026 is a relevant earlier source. |
| Failure of the product formula at `p = 2 / 3` | NOT FOUND | We did not find an earlier explicit example with a capped prior. |

*Exact adaptive composition is partly known.* The audit report names two earlier sources.

* Issa and Wagner, "An Adaptive Composition Theorem for Maximal Leakage for Binary Inputs", ISIT 2022 (IEEE Xplore document 9834392). It
  has the sharp adaptive composition result for binary inputs. According to its abstract, the extreme case is independent binary erasure
  channels. In the notation of this file the erasure probabilities are `2 (1 - r₁)` and `2 (1 - r₂)`, and the optimum is
  `1 - 2 (1 - r₁) (1 - r₂)` (translation from the audit report; `exactValue_two` proves this formula for `exactValue`). The example with two candidates and the
  value `41 / 50` is an immediate specialization of this result.
* Issa, Shkel and Cung, "Adaptive Composition Theorems, Degeneracy Conditions and Leakage Growth", ISIT 2026
  (DOI 10.1109/ISIT62367.2026.11653869). Its abstract reports exact closed-form results for two-stage adaptive maximal leakage in the
  nondegenerate regime, and a phase transition for ternary inputs.

The relation is direct. On exactly `m` candidates with `p = 1 / m`, the uniform prior is the only admissible prior. Then the exponential of
the maximal leakage is `m` times the best reconstruction probability (from the audit report; not in Lean). The exact overlap between the
2026 result and the formula `exactValue` is not established, because the full theorem of 2026 was not read. This concerns arbitrary `m`,
unequal budgets and the order example.

*Sources for the upper bounds.* Adaptive composition of maximal leakage: arXiv 1903.01777, equation (8), Lemmas 3 and 5. See also
operational leakage (arXiv 1807.07878, Lemma 6, with a conditional independence hypothesis), quantitative information flow under
composition (arXiv 1611.00455) and the composition of trade-off curves for reconstruction robustness (arXiv 2307.03928).
-/

open Finset

namespace DPLean

namespace SecretProtection

section Definitions

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- An admissible prior of the guessing game: a law on the candidates with `max_x π x ≤ p`. (SecPE: the prior over the datasets that
differ only in the protected secret, with the cap `p`.) -/
def AdmissiblePrior (p : ℝ) (π : X → ℝ) : Prop := IsLaw π ∧ ∀ x, π x ≤ p

/-- The reconstruction probability. The candidate `x` has the prior `π`, the attacker sees one output `y` with the law `A x`, and gives
a guess with the law `D y`. The value is the probability that the guess is `x`. -/
def recon (π : X → ℝ) (A : X → Y → ℝ) (D : Y → X → ℝ) : ℝ := ∑ x, ∑ y, π x * A x y * D y x

/-- `(p, r)`-secret protection, in the reading of Appendix C.1 of SecPE: for each prior with the cap `p` and each attack (random guesses
are permitted), the reconstruction probability is at most `r`. The printed Definition 3.1 names a fixed secret as the target; here the
target is the random index of the candidate. The definition does not say that the rows of `A` are laws. If no admissible prior exists
(fewer than `⌈1 / p⌉` candidates), it is true without content. -/
def SecretProtected (p r : ℝ) (A : X → Y → ℝ) : Prop :=
  ∀ π : X → ℝ, AdmissiblePrior p π → ∀ D : Y → X → ℝ, (∀ y, IsLaw (D y)) → recon π A D ≤ r

/-- Two adaptive releases: the second channel `B y` can depend on the first output `y`. The observer sees both outputs. -/
def seqComp (A : X → Y → ℝ) (B : Y → X → Z → ℝ) : X → Y × Z → ℝ := fun x w => A x w.1 * B w.1 x w.2

/-- The channel of a deterministic map. For a map from outputs to candidates, it is a deterministic attack. -/
def detCh [DecidableEq Y] (f : X → Y) : X → Y → ℝ := fun x y => if f x = y then 1 else 0

/-- `T` adaptive releases: the release `t` can depend on the `t` earlier outputs. The observer sees all `T` outputs. All releases have the
same finite set `Y` of outputs. -/
def adaptComp (K : ∀ t : ℕ, (Fin t → Y) → X → Y → ℝ) : ∀ T : ℕ, X → (Fin T → Y) → ℝ
  | 0 => fun _ _ => 1
  | T + 1 => fun x h => adaptComp K T x (Fin.init h) * K T (Fin.init h) x (h (Fin.last T))

/-- The success probabilities of all attacks on two adaptive releases with the budgets `r₁` and `r₂`, for all finite output sets and all
admissible priors. -/
def twoReleaseValues (X : Type*) [Fintype X] (p r₁ r₂ : ℝ) : Set ℝ :=
  {v : ℝ | ∃ (Y Z : Type) (_ : Fintype Y) (_ : Fintype Z) (A : X → Y → ℝ) (B : Y → X → Z → ℝ) (π : X → ℝ)
    (D : Y × Z → X → ℝ), (∀ x, IsLaw (A x)) ∧ (∀ y x, IsLaw (B y x)) ∧ SecretProtected p r₁ A ∧
    (∀ y, SecretProtected p r₂ (B y)) ∧ AdmissiblePrior p π ∧ (∀ w, IsLaw (D w)) ∧ v = recon π (seqComp A B) D}

/-- The success probabilities of all attacks on `T` adaptive releases with the budgets `r 0, …, r (T - 1)`. -/
def releaseValues (X : Type*) [Fintype X] (p : ℝ) (r : ℕ → ℝ) (T : ℕ) : Set ℝ :=
  {v : ℝ | ∃ (Y : Type) (_ : Fintype Y) (K : ∀ t : ℕ, (Fin t → Y) → X → Y → ℝ) (π : X → ℝ) (D : (Fin T → Y) → X → ℝ),
    (∀ t h x, IsLaw (K t h x)) ∧ (∀ t < T, ∀ h, SecretProtected p (r t) (K t h)) ∧ AdmissiblePrior p π ∧ (∀ h, IsLaw (D h)) ∧
    v = recon π (adaptComp K T) D}

/-- The printed rule, SecPE (arXiv 2510.10990 version 1), Theorem 3, for finite sets: if the first release is `(p₁, r₁)`-protected and
the second release is `(p₂, r₂)`-protected for each fixed first output, then the pair is `(max p₁ p₂, r₁ + r₂)`-protected. -/
def NaiveCompositionRule (p₁ r₁ p₂ r₂ : ℝ) : Prop :=
  ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (A : X → Y → ℝ) (B : Y → X → Z → ℝ),
    (∀ x, IsLaw (A x)) → (∀ y x, IsLaw (B y x)) → SecretProtected p₁ r₁ A → (∀ y, SecretProtected p₂ r₂ (B y)) →
      SecretProtected (max p₁ p₂) (r₁ + r₂) (seqComp A B)

end Definitions

section Basic

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
theorem isLaw_detCh [DecidableEq Y] (f : X → Y) (x : X) : IsLaw (detCh f x) :=
  ⟨fun y => by unfold detCh; split_ifs <;> norm_num, by simp [detCh]⟩

omit [Fintype X] in
theorem isLaw_seqComp {A : X → Y → ℝ} {B : Y → X → Z → ℝ} (hA : ∀ x, IsLaw (A x)) (hB : ∀ y x, IsLaw (B y x)) (x : X) :
    IsLaw (seqComp A B x) := by
  refine ⟨fun w => mul_nonneg ((hA x).1 _) ((hB _ x).1 _), ?_⟩
  simp only [seqComp, Fintype.sum_prod_type, ← mul_sum, (hB _ x).2, mul_one, (hA x).2]

/-- The probability of a correct guess for the candidate `x`. -/
private lemma guess_mem {A : X → Y → ℝ} (hA : ∀ x, IsLaw (A x)) {D : Y → X → ℝ} (hD : ∀ y, IsLaw (D y)) (x : X) :
    0 ≤ ∑ y, A x y * D y x ∧ ∑ y, A x y * D y x ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => mul_nonneg ((hA x).1 y) ((hD y).1 x), ?_⟩
  rw [← (hA x).2]
  refine sum_le_sum fun y _ => mul_le_of_le_one_right ((hA x).1 y) ?_
  rw [← (hD y).2]
  exact single_le_sum (fun i _ => (hD y).1 i) (mem_univ x)

private lemma recon_eq (π : X → ℝ) (A : X → Y → ℝ) (D : Y → X → ℝ) :
    recon π A D = ∑ x, π x * ∑ y, A x y * D y x := by
  simp only [recon, mul_sum, mul_assoc]

private lemma recon_eq' (π : X → ℝ) (A : X → Y → ℝ) (D : Y → X → ℝ) :
    recon π A D = ∑ y, ∑ x, π x * A x y * D y x := sum_comm

theorem recon_nonneg {π : X → ℝ} (hπ : IsLaw π) {A : X → Y → ℝ} (hA : ∀ x, IsLaw (A x)) {D : Y → X → ℝ}
    (hD : ∀ y, IsLaw (D y)) : 0 ≤ recon π A D := by
  rw [recon_eq]
  exact sum_nonneg fun x _ => mul_nonneg (hπ.1 x) (guess_mem hA hD x).1

theorem recon_le_one {π : X → ℝ} (hπ : IsLaw π) {A : X → Y → ℝ} (hA : ∀ x, IsLaw (A x)) {D : Y → X → ℝ}
    (hD : ∀ y, IsLaw (D y)) : recon π A D ≤ 1 := by
  rw [recon_eq, ← hπ.2]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (hπ.1 x) (guess_mem hA hD x).2

/-- A deterministic guess. -/
theorem recon_detCh [DecidableEq X] (π : X → ℝ) (A : X → Y → ℝ) (g : Y → X) :
    recon π A (detCh g) = ∑ y, π (g y) * A (g y) y := by
  simp [recon_eq', detCh]

/-- **The optimal guess.** The best attack has the success probability `∑ y, max_x π x * A x y`. -/
theorem isGreatest_recon [Nonempty X] [DecidableEq X] {π : X → ℝ} {A : X → Y → ℝ} :
    IsGreatest {v : ℝ | ∃ D : Y → X → ℝ, (∀ y, IsLaw (D y)) ∧ v = recon π A D} (∑ y, univ.sup' univ_nonempty fun x => π x * A x y) := by
  constructor
  · choose g _ hg using fun y => exists_mem_eq_sup' (univ_nonempty (α := X)) fun x => π x * A x y
    exact ⟨detCh g, isLaw_detCh g, by simp only [recon_detCh, hg]⟩
  · rintro _ ⟨D, hD, rfl⟩
    rw [recon_eq']
    refine sum_le_sum fun y _ => ?_
    calc ∑ x, π x * A x y * D y x ≤ ∑ x, (univ.sup' univ_nonempty fun x => π x * A x y) * D y x :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (le_sup' (fun x => π x * A x y) (mem_univ x)) ((hD y).1 x)
      _ = _ := by rw [← mul_sum, (hD y).2, mul_one]

/-- A sufficient condition for protection: a bound for each column of the channel. -/
theorem secretProtected_of_column {p r : ℝ} (hp : 0 ≤ p) {A : X → Y → ℝ} (hA : ∀ x, IsLaw (A x)) {c : Y → ℝ}
    (hc : ∀ x y, A x y ≤ c y) (hr : p * ∑ y, c y ≤ r) : SecretProtected p r A := by
  intro π hπ D hD
  refine le_trans ?_ hr
  rw [recon_eq', mul_sum]
  refine sum_le_sum fun y _ => ?_
  calc ∑ x, π x * A x y * D y x ≤ ∑ x, p * c y * D y x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
          (mul_le_mul (hπ.2 x) (hc x y) ((hA x).1 y) hp) ((hD y).1 x)
    _ = p * c y := by rw [← mul_sum, (hD y).2, mul_one]

/-- A deterministic map with at most `card s` possible outputs has a reconstruction probability of at most `p * card s`. -/
theorem secretProtected_detCh [DecidableEq Y] {p : ℝ} (hp : 0 ≤ p) {f : X → Y} {s : Finset Y} (hf : ∀ x, f x ∈ s) :
    SecretProtected p (p * s.card) (detCh f) := by
  refine secretProtected_of_column hp (isLaw_detCh f) (c := fun y => if y ∈ s then 1 else 0) (fun x y => ?_) (by simp)
  unfold detCh
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1 ▸ hf x) h2
  · exact zero_le_one
  · exact le_rfl

/-- A smaller cap for the prior and a larger budget keep the protection. -/
theorem SecretProtected.mono {p p' r r' : ℝ} {A : X → Y → ℝ} (h : SecretProtected p r A) (hp : p' ≤ p) (hr : r ≤ r') :
    SecretProtected p' r' A :=
  fun π hπ D hD => (h π ⟨hπ.1, fun x => (hπ.2 x).trans hp⟩ D hD).trans hr

/-- A deterministic map `f` with the right inverse `g`, for the uniform prior: the best attack has the success probability
`card Y / card X`. -/
theorem isGreatest_recon_uniform [DecidableEq X] [DecidableEq Y] [Nonempty X] {f : X → Y} {g : Y → X} (hg : ∀ y, f (g y) = y) :
    IsGreatest {v : ℝ | ∃ D : Y → X → ℝ, (∀ y, IsLaw (D y)) ∧ v = recon (fun _ => 1 / (Fintype.card X : ℝ)) (detCh f) D}
      (Fintype.card Y / Fintype.card X) := by
  constructor
  · refine ⟨detCh g, isLaw_detCh g, ?_⟩
    rw [recon_detCh]
    simp [detCh, hg, div_eq_mul_inv]
  · rintro _ ⟨D, hD, rfl⟩
    have h := secretProtected_detCh (p := 1 / (Fintype.card X : ℝ)) (by positivity) (f := f) (fun x => mem_univ _)
      (fun _ => 1 / (Fintype.card X : ℝ)) ⟨⟨fun _ => by positivity, by simp⟩, fun _ => le_rfl⟩ D hD
    rwa [card_univ, one_div_mul_eq_div] at h

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem seqComp_detCh [DecidableEq Y] [DecidableEq Z] (f : X → Y) (g : X → Z) :
    seqComp (detCh f) (fun _ => detCh g) = detCh fun x => (f x, g x) := by
  funext x w
  simp only [seqComp, detCh, Prod.ext_iff]
  by_cases h1 : f x = w.1 <;> by_cases h2 : g x = w.2 <;> simp [h1, h2]

/-- `⌈1 / p⌉` candidates are enough: for each admissible prior and each vector `s`, an admissible prior on a set of `⌈1 / p⌉` candidates
has a mean of `s` that is at least as large. -/
theorem exists_prior_on_small_set {p : ℝ} (hp : 0 < p) {π : X → ℝ} (hπ : AdmissiblePrior p π) (s : X → ℝ) :
    ∃ (S : Finset X) (π' : X → ℝ), S.card = ⌈1 / p⌉₊ ∧ AdmissiblePrior p π' ∧ (∀ x, x ∉ S → π' x = 0) ∧
      ∑ x, π x * s x ≤ ∑ x, π' x * s x := by
  classical
  set k := ⌈1 / p⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk1 : 1 ≤ k * p := by
    have := Nat.le_ceil (1 / p)
    rwa [div_le_iff₀ hp] at this
  have hk2 : ((k : ℝ) - 1) * p < 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / p by positivity)
    rw [← hk] at this
    rw [← lt_div_iff₀ hp]
    linarith
  have hcard : k ≤ Fintype.card X := by
    refine Nat.ceil_le.2 ((div_le_iff₀ hp).2 ?_)
    rw [← hπ.1.2]
    refine (sum_le_sum fun x _ => hπ.2 x).trans ?_
    simp
  -- the set of the `k` largest values
  obtain ⟨S, hS, hmax⟩ : ∃ S : Finset X, S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, s j ≤ s i := by
    obtain ⟨S, hS, hm⟩ := exists_max_image (powersetCard k (univ : Finset X)) (fun S => ∑ x ∈ S, s x)
      (powersetCard_nonempty.2 (by simpa using hcard))
    have hS' := (mem_powersetCard.1 hS).2
    refine ⟨S, hS', fun i hi j hj => ?_⟩
    have hj' : j ∉ S.erase i := fun h => hj (mem_of_mem_erase h)
    have h1 := hm (insert j (S.erase i)) (mem_powersetCard.2 ⟨subset_univ _, by
      rw [card_insert_of_notMem hj', card_erase_of_mem hi, hS']; omega⟩)
    rw [sum_insert hj', ← add_sum_erase _ _ hi] at h1
    linarith
  obtain ⟨j, hj, hmin⟩ := exists_min_image S s (card_pos.1 (hS ▸ hk0))
  have hq0 : 0 ≤ 1 - ((k : ℝ) - 1) * p := by linarith
  have hq1 : 1 - ((k : ℝ) - 1) * p ≤ p := by linarith
  set π' : X → ℝ := fun x => if x ∈ S then (if x = j then 1 - ((k : ℝ) - 1) * p else p) else 0 with hπ'
  have hsum : ∑ x, π' x = 1 := by
    rw [hπ', sum_ite_mem, univ_inter, ← add_sum_erase _ _ hj, ite_eq_left rfl,
      sum_congr rfl fun x hx => ite_eq_right (ne_of_mem_erase hx), sum_const, card_erase_of_mem hj, hS, nsmul_eq_mul,
      Nat.cast_pred hk0]
    ring
  refine ⟨S, π', hS, ⟨⟨fun x => ?_, hsum⟩, fun x => ?_⟩, fun x hx => by simp [hπ', hx], ?_⟩
  · simp only [hπ']; split_ifs <;> linarith
  · simp only [hπ']; split_ifs <;> linarith
  have hle : ∑ x, (π x - π' x) * (s x - s j) ≤ 0 := by
    refine sum_nonpos fun x _ => ?_
    by_cases hx : x ∈ S
    · by_cases hxj : x = j
      · simp [hxj]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hmin x hx])
        simp only [hπ', hx, hxj, ite_true, ite_false]
        linarith [hπ.2 x]
    · refine mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith [hmax j hj x hx])
      simpa [hπ', hx] using hπ.1.1 x
  have hexp : ∑ x, (π x - π' x) * (s x - s j) =
      ∑ x, π x * s x - ∑ x, π' x * s x - (∑ x, π x - ∑ x, π' x) * s j := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_mul]
  rw [hexp, hsum, hπ.1.2] at hle
  linarith

end Basic

section Composition

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private lemma recon_seqComp (π : X → ℝ) (A : X → Y → ℝ) (B : Y → X → Z → ℝ) (D : Y × Z → X → ℝ) :
    recon π (seqComp A B) D = ∑ y, ∑ x, π x * A x y * ∑ z, B y x z * D (y, z) x := by
  simp only [recon, seqComp, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring

/-- The second release, for one output of the first: the sum of the success probabilities over `k ≥ 1 / p` candidates. -/
private lemma sum_guess_le {p r : ℝ} {B : X → Z → ℝ} (h : SecretProtected p r B)
    {S : Finset X} (hS : S.Nonempty) (hSp : 1 / (S.card : ℝ) ≤ p) {D : Z → X → ℝ} (hD : ∀ z, IsLaw (D z)) :
    ∑ x ∈ S, ∑ z, B x z * D z x ≤ S.card * r := by
  classical
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 := h (fun x => if x ∈ S then 1 / (S.card : ℝ) else 0)
    ⟨⟨fun x => by dsimp only; split_ifs <;> positivity, by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; field_simp⟩,
      fun x => by dsimp only; split_ifs; exacts [hSp, le_trans (by positivity) hSp]⟩ D hD
  rw [recon_eq] at h1
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum] at h1
  rw [one_div, inv_mul_le_iff₀ hc] at h1
  exact h1

/-- **Adaptive composition of two releases, for each `p > 0`.** The bound is `min 1 (r₁ * ⌈1 / p⌉ * r₂)`. If `1 / p` is not an integer, no
sharpness is claimed. -/
theorem secretProtected_seqComp {p r₁ r₂ : ℝ} (hp : 0 < p) {A : X → Y → ℝ} {B : Y → X → Z → ℝ} (hA : ∀ x, IsLaw (A x))
    (hB : ∀ y x, IsLaw (B y x)) (h₁ : SecretProtected p r₁ A) (h₂ : ∀ y, SecretProtected p r₂ (B y)) :
    SecretProtected p (min 1 (r₁ * (⌈1 / p⌉₊ * r₂))) (seqComp A B) := by
  classical
  intro π hπ D hD
  refine le_min (recon_le_one hπ.1 (isLaw_seqComp hA hB) hD) ?_
  obtain ⟨S, π', hS, hπ', hoff, hle⟩ := exists_prior_on_small_set hp hπ fun x => ∑ w, seqComp A B x w * D w x
  rw [← recon_eq, ← recon_eq, recon_seqComp π'] at hle
  refine hle.trans ?_
  have hk0 : 0 < ⌈1 / p⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hSne : S.Nonempty := card_pos.1 (hS ▸ hk0)
  have hSp : 1 / (S.card : ℝ) ≤ p := by
    rw [hS, one_div_le (by exact_mod_cast hk0) hp]
    exact Nat.le_ceil _
  obtain ⟨x₀, -⟩ := id hSne
  have : Nonempty X := ⟨x₀⟩
  choose g _ hg using fun y => exists_max_image univ (fun x => π' x * A x y) (univ_nonempty (α := X))
  have hB0 : ∀ y x, 0 ≤ ∑ z, B y x z * D (y, z) x := fun y x => (guess_mem (hB y) (fun z => hD (y, z)) x).1
  have hr₂ : ∀ y, ∑ x ∈ S, ∑ z, B y x z * D (y, z) x ≤ ⌈1 / p⌉₊ * r₂ := fun y =>
    hS ▸ sum_guess_le (h₂ y) hSne hSp fun z => hD (y, z)
  have hg0 : ∀ y, 0 ≤ π' (g y) * A (g y) y := fun y => mul_nonneg (hπ'.1.1 _) ((hA _).1 y)
  have h₁' : ∑ y, π' (g y) * A (g y) y ≤ r₁ := by
    rw [← recon_detCh]
    exact h₁ π' hπ' _ (isLaw_detCh g)
  have hY : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    simpa using (hA x₀).2
  obtain ⟨y₀⟩ := hY
  have hr0 : 0 ≤ ⌈1 / p⌉₊ * r₂ := (sum_nonneg fun x _ => hB0 y₀ x).trans (hr₂ y₀)
  calc ∑ y, ∑ x, π' x * A x y * ∑ z, B y x z * D (y, z) x
      = ∑ y, ∑ x ∈ S, π' x * A x y * ∑ z, B y x z * D (y, z) x := by
        refine sum_congr rfl fun y _ => (sum_subset (subset_univ S) fun x _ hx => ?_).symm
        rw [hoff x hx, zero_mul, zero_mul]
    _ ≤ ∑ y, π' (g y) * A (g y) y * ∑ x ∈ S, ∑ z, B y x z * D (y, z) x := by
        refine sum_le_sum fun y _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hg y x (mem_univ x)) (hB0 y x)
    _ ≤ ∑ y, π' (g y) * A (g y) y * (⌈1 / p⌉₊ * r₂) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hr₂ y) (hg0 y)
    _ ≤ r₁ * (⌈1 / p⌉₊ * r₂) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right h₁' hr0

/-- **The product rule**, for `p = 1 / m`: the bound is `min 1 (r₁ * r₂ / p)`. -/
theorem secretProtected_seqComp_reciprocal {m : ℕ} (hm : 1 ≤ m) {p r₁ r₂ : ℝ} (hp : p = 1 / m) {A : X → Y → ℝ}
    {B : Y → X → Z → ℝ} (hA : ∀ x, IsLaw (A x)) (hB : ∀ y x, IsLaw (B y x)) (h₁ : SecretProtected p r₁ A)
    (h₂ : ∀ y, SecretProtected p r₂ (B y)) : SecretProtected p (min 1 (r₁ * r₂ / p)) (seqComp A B) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := secretProtected_seqComp (hp ▸ by positivity) hA hB h₁ h₂
  have e : r₁ * (⌈1 / p⌉₊ * r₂) = r₁ * r₂ / p := by
    rw [hp, one_div_one_div, Nat.ceil_natCast]
    field_simp
  rwa [e] at h

omit [Fintype X] in
theorem isLaw_adaptComp {K : ∀ t : ℕ, (Fin t → Y) → X → Y → ℝ} (hK : ∀ t h x, IsLaw (K t h x)) (T : ℕ) (x : X) :
    IsLaw (adaptComp K T x) := by
  induction T with
  | zero => exact ⟨fun _ => zero_le_one, by simp [adaptComp]⟩
  | succ T ih =>
    refine ⟨fun h => mul_nonneg (ih.1 _) ((hK _ _ _).1 _), ?_⟩
    rw [← (Fin.snocEquiv fun _ => Y).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp [adaptComp, Fin.snocEquiv, ← mul_sum, (hK _ _ _).2, ih.2]

/-- A relabelling of the outputs keeps the protection. -/
private lemma SecretProtected.of_equiv {p r : ℝ} {A : X → Y → ℝ} {B : X → Z → ℝ} (e : Y ≃ Z) (h : ∀ x y, B x (e y) = A x y)
    (hA : SecretProtected p r A) : SecretProtected p r B := by
  intro π hπ D hD
  have := hA π hπ (fun y => D (e y)) fun y => hD (e y)
  refine le_trans (le_of_eq ?_) this
  simp only [recon]
  refine sum_congr rfl fun x _ => ?_
  rw [← e.sum_comp]
  simp only [h]

/-- Two releases with different caps for the prior: the composed guarantee holds at the smaller cap. -/
theorem secretProtected_seqComp_min {p₁ p₂ r₁ r₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {A : X → Y → ℝ} {B : Y → X → Z → ℝ}
    (hA : ∀ x, IsLaw (A x)) (hB : ∀ y x, IsLaw (B y x)) (h₁ : SecretProtected p₁ r₁ A)
    (h₂ : ∀ y, SecretProtected p₂ r₂ (B y)) :
    SecretProtected (min p₁ p₂) (min 1 (r₁ * (⌈1 / min p₁ p₂⌉₊ * r₂))) (seqComp A B) :=
  secretProtected_seqComp (lt_min hp₁ hp₂) hA hB (h₁.mono (min_le_left _ _) le_rfl)
    fun y => (h₂ y).mono (min_le_right _ _) le_rfl

/-- **Adaptive composition of `T + 1` releases, for each `p > 0`.** The bound is `min 1 (r 0 * ∏ t < T, ⌈1 / p⌉ * r (t + 1))`. -/
theorem secretProtected_adaptComp {p : ℝ} (hp : 0 < p) {r : ℕ → ℝ} {K : ∀ t : ℕ, (Fin t → Y) → X → Y → ℝ}
    (hK : ∀ t h x, IsLaw (K t h x)) {T : ℕ} (h : ∀ t ≤ T, ∀ y, SecretProtected p (r t) (K t y)) :
    SecretProtected p (min 1 (r 0 * ∏ t ∈ range T, (⌈1 / p⌉₊ * r (t + 1)))) (adaptComp K (T + 1)) := by
  intro π hπ D hD
  refine le_min (recon_le_one hπ.1 (isLaw_adaptComp hK _) hD) ?_
  revert π D
  change SecretProtected p _ _
  induction T with
  | zero =>
    refine SecretProtected.of_equiv (A := K 0 Fin.elim0) (Equiv.funUnique (Fin 1) Y).symm (fun x y => ?_)
      (by simpa using h 0 le_rfl Fin.elim0)
    simp only [adaptComp, one_mul]
    congr 1
    exact Subsingleton.elim _ _
  | succ T ih =>
    have h1 := secretProtected_seqComp hp (isLaw_adaptComp hK (T + 1)) (fun y x => hK (T + 1) y x)
      (ih fun t ht => h t (ht.trans T.le_succ)) (h (T + 1) le_rfl)
    rw [prod_range_succ, ← mul_assoc]
    refine SecretProtected.of_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Y)) (fun x w => ?_)
      (fun π hπ D hD => (h1 π hπ D hD).trans (min_le_right _ _))
    simp [adaptComp, seqComp, Fin.snocEquiv]

/-- **The product rule for `T` releases**, for `p = 1 / m`: the bound is `min 1 (p * ∏ t, r t / p)`. -/
theorem secretProtected_adaptComp_reciprocal {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : p = 1 / m) {r : ℕ → ℝ}
    {K : ∀ t : ℕ, (Fin t → Y) → X → Y → ℝ} (hK : ∀ t h x, IsLaw (K t h x)) {T : ℕ}
    (h : ∀ t < T, ∀ y, SecretProtected p (r t) (K t y)) :
    SecretProtected p (min 1 (p * ∏ t ∈ range T, r t / p)) (adaptComp K T) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  rcases T with _ | T
  · intro π hπ D hD
    refine le_min (recon_le_one hπ.1 (isLaw_adaptComp hK _) hD) ?_
    exact secretProtected_of_column hp0.le (isLaw_adaptComp hK 0) (c := fun _ => 1) (fun _ _ => le_rfl) (by simp) π hπ D hD
  · have h1 := secretProtected_adaptComp hp0 hK (T := T) (r := r) fun t ht => h t (by omega)
    have e : r 0 * ∏ t ∈ range T, (⌈1 / p⌉₊ * r (t + 1)) = p * ∏ t ∈ range (T + 1), r t / p := by
      have e1 : ∀ x : ℝ, (⌈1 / p⌉₊ : ℝ) * x = x / p := fun x => by
        rw [hp, one_div_one_div, Nat.ceil_natCast]; field_simp
      rw [prod_range_succ', prod_congr rfl fun t _ => e1 _]
      field_simp
    rwa [e] at h1

end Composition

section Exact

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The exact value for two adaptive releases, for `p = 1 / m`, `a = r₁ / p` and `b = r₂ / p`:
`min (m, a b, ⌊b⌋ a + (b - ⌊b⌋) (m - ⌊b⌋ a)) / m`. -/
noncomputable def exactValue (m : ℕ) (a b : ℝ) : ℝ :=
  min (m : ℝ) (min (a * b) (⌊b⌋₊ * a + (b - ⌊b⌋₊) * (m - ⌊b⌋₊ * a))) / m

omit [Fintype X] in
/-- The knapsack bound: `d` puts a mass of at most `b` on the values `v ≤ u`. -/
private lemma knapsack {S : Finset X} {v d : X → ℝ} {u b : ℝ} (hu : 0 ≤ u) (hv : ∀ x ∈ S, 0 ≤ v x ∧ v x ≤ u)
    (hd : ∀ x ∈ S, 0 ≤ d x ∧ d x ≤ 1) (hb : ∑ x ∈ S, d x ≤ b) :
    ∑ x ∈ S, v x * d x ≤ (1 - (b - ⌊b⌋₊)) * ⌊b⌋₊ * u + (b - ⌊b⌋₊) * ∑ x ∈ S, v x := by
  have hb0 : 0 ≤ b := (sum_nonneg fun x hx => (hd x hx).1).trans hb
  have h0 : 0 ≤ b - ⌊b⌋₊ := sub_nonneg.2 (Nat.floor_le hb0)
  have h1 : b - ⌊b⌋₊ < 1 := by linarith [Nat.lt_floor_add_one b]
  set k := ⌊b⌋₊ with hk
  set α := b - k with hα
  have e : ∑ x ∈ S, v x * d x = ∑ x ∈ S, v x * (d x - α) + α * ∑ x ∈ S, v x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  set F := S.filter fun x => α < d x with hF
  have hFS : F ⊆ S := filter_subset _ _
  have h2 : ∑ x ∈ S, v x * (d x - α) ≤ ∑ x ∈ F, u * (d x - α) := by
    rw [hF, sum_filter]
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (hv x hx).2 (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (hv x hx).1 (by linarith)
  have h3 : ∑ x ∈ F, (d x - α) ≤ (1 - α) * k := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rcases le_or_gt F.card k with h | h
    · have h4 : ∑ x ∈ F, d x ≤ F.card := by
        simpa using sum_le_sum fun x (hx : x ∈ F) => (hd x (hFS hx)).2
      have h5 : (F.card : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
    · have h4 : ∑ x ∈ F, d x ≤ b :=
        (sum_le_sum_of_subset_of_nonneg hFS fun x hx _ => (hd x hx).1).trans hb
      have h5 : (k : ℝ) + 1 ≤ F.card := by exact_mod_cast h
      nlinarith
  rw [e]
  rw [← mul_sum] at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hu]

/-- **The upper bound with arbitrary real budgets**, for `p = 1 / m`. There is no condition on the budgets. -/
theorem secretProtected_seqComp_exact {m : ℕ} (hm : 1 ≤ m) {p r₁ r₂ : ℝ} (hp : p = 1 / m) {A : X → Y → ℝ}
    {B : Y → X → Z → ℝ} (hA : ∀ x, IsLaw (A x)) (hB : ∀ y x, IsLaw (B y x)) (h₁ : SecretProtected p r₁ A)
    (h₂ : ∀ y, SecretProtected p r₂ (B y)) : SecretProtected p (exactValue m (r₁ / p) (r₂ / p)) (seqComp A B) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  have hrp : ∀ r : ℝ, r / p = m * r := fun r => by rw [hp]; field_simp
  intro π hπ D hD
  obtain ⟨S, π', hS, hπ', hoff, hle⟩ := exists_prior_on_small_set hp0 hπ fun x => ∑ w, seqComp A B x w * D w x
  rw [hp, one_div_one_div, Nat.ceil_natCast] at hS
  rw [← recon_eq] at hle
  have hSne : S.Nonempty := card_pos.1 (hS ▸ hm)
  have hSp : 1 / (S.card : ℝ) ≤ p := by rw [hS, hp]
  -- the success probability is at most the mean over `S`
  have hs0 := fun x => (guess_mem (isLaw_seqComp hA hB) hD x).1
  have h3 : ∑ x, π' x * ∑ w, seqComp A B x w * D w x ≤ p * ∑ x ∈ S, ∑ w, seqComp A B x w * D w x := by
    have h : ∑ x ∈ S, π' x * ∑ w, seqComp A B x w * D w x = ∑ x, π' x * ∑ w, seqComp A B x w * D w x :=
      sum_subset (subset_univ S) fun x _ hx => by rw [hoff x hx, zero_mul]
    rw [mul_sum, ← h]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hπ'.2 x) (hs0 x)
  set d : Y → X → ℝ := fun y x => ∑ z, B y x z * D (y, z) x with hd
  have h4 : ∑ x ∈ S, ∑ w, seqComp A B x w * D w x = ∑ y, ∑ x ∈ S, A x y * d y x := by
    rw [sum_comm (s := (univ : Finset Y))]
    refine sum_congr rfl fun x _ => ?_
    simp only [hd, Fintype.sum_prod_type, seqComp, mul_sum, mul_assoc]
  have hd01 : ∀ y x, 0 ≤ d y x ∧ d y x ≤ 1 := fun y x => guess_mem (hB y) (fun z => hD (y, z)) x
  have hdb : ∀ y, ∑ x ∈ S, d y x ≤ r₂ / p := fun y => by
    rw [hrp, ← hS]
    exact sum_guess_le (h₂ y) hSne hSp fun z => hD (y, z)
  choose g hgS hg using fun y => exists_max_image S (fun x => A x y) hSne
  have hga : ∑ y, A (g y) y ≤ r₁ / p := by
    have := sum_guess_le h₁ hSne hSp (isLaw_detCh g)
    rw [sum_comm, hS, ← hrp] at this
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) this
    simp [detCh, hgS y]
  have hg0 : ∀ y, 0 ≤ A (g y) y := fun y => (hA _).1 y
  have hsum : ∑ y, ∑ x ∈ S, A x y = m := by
    rw [sum_comm, sum_congr rfl fun x _ => (hA x).2]
    simp [hS]
  generalize r₁ / p = a at hga ⊢
  generalize r₂ / p = b at hdb ⊢
  obtain ⟨x₀, -⟩ := id hSne
  have hY : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    simpa using (hA x₀).2
  obtain ⟨y₀⟩ := hY
  have hb0 : 0 ≤ b := (sum_nonneg fun x _ => (hd01 y₀ x).1).trans (hdb y₀)
  have hα0 : 0 ≤ b - ⌊b⌋₊ := sub_nonneg.2 (Nat.floor_le hb0)
  have hα1 : b - ⌊b⌋₊ < 1 := by linarith [Nat.lt_floor_add_one b]
  refine hle.trans (h3.trans ?_)
  rw [h4, exactValue, hp, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (le_min ?_ (le_min ?_ ?_)) hm0.le
  · rw [← hsum]
    exact sum_le_sum fun y _ => sum_le_sum fun x _ => mul_le_of_le_one_right ((hA x).1 y) (hd01 y x).2
  · calc ∑ y, ∑ x ∈ S, A x y * d y x ≤ ∑ y, A (g y) y * b := by
          refine sum_le_sum fun y _ => ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (hdb y) (hg0 y))
          rw [mul_sum]
          exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hg y x hx) (hd01 y x).1
      _ ≤ a * b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hga hb0
  · calc ∑ y, ∑ x ∈ S, A x y * d y x
        ≤ ∑ y, ((1 - (b - ⌊b⌋₊)) * ⌊b⌋₊ * A (g y) y + (b - ⌊b⌋₊) * ∑ x ∈ S, A x y) :=
          sum_le_sum fun y _ => knapsack (hg0 y) (fun x hx => ⟨(hA x).1 y, hg y x hx⟩) (fun x _ => hd01 y x) (hdb y)
      _ = (1 - (b - ⌊b⌋₊)) * ⌊b⌋₊ * ∑ y, A (g y) y + (b - ⌊b⌋₊) * m := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum]
      _ ≤ (1 - (b - ⌊b⌋₊)) * ⌊b⌋₊ * a + (b - ⌊b⌋₊) * m := by
          have : 0 ≤ (1 - (b - ⌊b⌋₊)) * (⌊b⌋₊ : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          linarith [mul_le_mul_of_nonneg_left hga this]
      _ = _ := by ring

/-! ### The mechanisms that attain the bound -/

/-- The level profile: `1` for `j ≤ t - 1`, then the remainder, then `0`. -/
private noncomputable def level (t : ℝ) (j : ℕ) : ℝ := min 1 (max 0 (t - j))

private lemma level_nonneg (t : ℝ) (j : ℕ) : 0 ≤ level t j := le_min zero_le_one (le_max_left _ _)

private lemma level_le_one (t : ℝ) (j : ℕ) : level t j ≤ 1 := min_le_left _ _

private lemma level_eq_one {t : ℝ} {j : ℕ} (h : (j : ℝ) + 1 ≤ t) : level t j = 1 :=
  min_eq_left ((by linarith : (1 : ℝ) ≤ t - j).trans (le_max_right _ _))

private lemma level_eq_zero {t : ℝ} {j : ℕ} (h : t ≤ j) : level t j = 0 := by
  rw [level, max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma sum_level {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ∑ j ∈ range n, level t j = min (n : ℝ) t := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [sum_range_succ, ih, level]
    push_cast
    rcases le_total t n with h | h
    · rw [min_eq_right h, max_eq_left (by linarith), min_eq_right zero_le_one, min_eq_right (by linarith), add_zero]
    · rw [min_eq_left h, max_eq_right (by linarith)]
      rcases le_total t (n + 1) with h' | h'
      · rw [min_eq_right h', min_eq_right (by linarith)]; ring
      · rw [min_eq_left h', min_eq_left (by linarith)]

private lemma sum_level_fin {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) : ∑ j : Fin m, level t j = t := by
  rw [Fin.sum_univ_eq_sum_range (fun j => level t j) m, sum_level ht, min_eq_right htm]

/-- The product of two level profiles. -/
private lemma le_sum_level_mul {m : ℕ} {t b : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) (hb : 0 ≤ b) (hbm : b ≤ m) :
    min t (min b (⌊b⌋₊ + (b - ⌊b⌋₊) * (t - ⌊b⌋₊))) ≤ ∑ j : Fin m, level t j * level b j := by
  have hk := Nat.floor_le hb
  have hk1 := Nat.lt_floor_add_one b
  set k := ⌊b⌋₊
  rcases le_or_gt t k with h1 | h1
  · -- the profile `t` ends before the level `k`
    refine (min_le_left _ _).trans (le_of_eq ((sum_level_fin ht htm).symm.trans ?_))
    refine sum_congr rfl fun j _ => ?_
    rcases le_or_gt t (j : ℕ) with h | h
    · rw [level_eq_zero h, zero_mul]
    · have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (by exact_mod_cast h.trans_le h1 : (j : ℕ) < k)
      rw [level_eq_one (this.trans hk), mul_one]
  rcases le_or_gt ((k : ℝ) + 1) t with h2 | h2
  · -- the profile `b` ends before `t`
    refine ((min_le_right _ _).trans (min_le_left _ _)).trans (le_of_eq ((sum_level_fin hb hbm).symm.trans ?_))
    refine sum_congr rfl fun j _ => ?_
    rcases le_or_gt b (j : ℕ) with h | h
    · rw [level_eq_zero h, mul_zero]
    · have : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_floor h.le
      rw [level_eq_one (t := t) (by linarith), one_mul]
  · refine ((min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by exact_mod_cast h1.trans_le htm : k < m)
    have h3 : 0 ≤ (b - k) * (t - k) := mul_nonneg (by linarith) (by linarith)
    have h4 : (b - k) * (t - k) ≤ 1 := by nlinarith
    have h5 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [← sum_level_fin (m := m) (t := k + (b - k) * (t - k)) (by linarith) (by linarith)]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [level_eq_one (by linarith), level_eq_one (by linarith), level_eq_one (by linarith), one_mul]
    · rw [level, level, level, h, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · have : (k : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      rw [level_eq_zero (by linarith), level_eq_zero (by linarith), zero_mul]

/-- **Attainment.** For real ratios `a, b ∈ [1, m]` there are two releases with the budgets `a / m` and `b / m`, an admissible
prior and an attack with a success probability of at least `exactValue m a b`. -/
private lemma exists_exact {m : ℕ} (hX : m ≤ Fintype.card X) {a b : ℝ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b)
    (hbm : b ≤ m) :
    ∃ (A : X → Fin m → ℝ) (B : Fin m → X → Fin m → ℝ) (π : X → ℝ) (D : Fin m × Fin m → X → ℝ),
      (∀ x, IsLaw (A x)) ∧ (∀ y x, IsLaw (B y x)) ∧ SecretProtected (1 / m) (a / m) A ∧
      (∀ y, SecretProtected (1 / m) (b / m) (B y)) ∧ AdmissiblePrior (1 / m) π ∧ (∀ w, IsLaw (D w)) ∧
      exactValue m a b ≤ recon π (seqComp A B) D := by
  classical
  have hm1 : (1 : ℝ) ≤ m := ha.trans ham
  have hm0 : (0 : ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hm0
  have : NeZero m := ⟨hm.ne'⟩
  have ha0 : 0 < a := by linarith
  -- `m` candidates `g i`, and the projection `f` onto their labels
  obtain ⟨g⟩ : Nonempty (Fin m ↪ X) := Function.Embedding.nonempty_of_card_le (by simpa using hX)
  set f : X → Fin m := Function.invFun g with hf
  have hfg : ∀ i, f (g i) = i := Function.leftInverse_invFun g.injective
  have ht0 : 0 ≤ (m : ℝ) / a := by positivity
  have htm : (m : ℝ) / a ≤ m := div_le_self hm0.le ha
  let A : X → Fin m → ℝ := fun x s => a / m * level (m / a) (f x + s : Fin m)
  let B : Fin m → X → Fin m → ℝ := fun s x z =>
    (if z = f x + s then level b (f x + s : Fin m) else 0) + if z = 0 then 1 - level b (f x + s : Fin m) else 0
  have hA : ∀ x, IsLaw (A x) := fun x => by
    refine ⟨fun s => mul_nonneg (by positivity) (level_nonneg _ _), ?_⟩
    simp only [A, ← mul_sum]
    have h := Equiv.sum_comp (Equiv.addLeft (f x)) fun j : Fin m => level (m / a) j
    simp only [Equiv.coe_addLeft] at h
    rw [h, sum_level_fin ht0 htm]
    field_simp
  have hB : ∀ s x, IsLaw (B s x) := fun s x => by
    refine ⟨fun z => add_nonneg ?_ ?_, by simp [B, sum_add_distrib]⟩
    · split_ifs; exacts [level_nonneg _ _, le_rfl]
    · split_ifs; exacts [sub_nonneg.2 (level_le_one _ _), le_rfl]
  have hπ : AdmissiblePrior (1 / m : ℝ) fun x => if x ∈ univ.map g then (1 / m : ℝ) else 0 := by
    refine ⟨⟨fun x => by dsimp only; split_ifs <;> positivity, ?_⟩, fun x => by dsimp only; split_ifs <;> simp⟩
    rw [sum_ite_mem, univ_inter, sum_const, card_map, nsmul_eq_mul]
    simp [hm0.ne']
  refine ⟨A, B, _, detCh fun w => g (w.2 - w.1), hA, hB, ?_, fun s => ?_, hπ, isLaw_detCh _, ?_⟩
  · refine secretProtected_of_column (by positivity) hA (c := fun _ => a / m)
      (fun x s => mul_le_of_le_one_right (by positivity) (level_le_one _ _)) (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · refine secretProtected_of_column (by positivity) (hB s) (c := fun z => level b z) (fun x z => ?_) (le_of_eq ?_)
    · have h1 := level_nonneg b (f x + s : Fin m)
      have h2 := level_le_one b (f x + s : Fin m)
      by_cases hz : z = 0
      · have h0 : level b ((0 : Fin m) : ℕ) = 1 := level_eq_one (by simpa using hb)
        subst hz
        simp only [B, h0, ite_true]
        split_ifs <;> linarith
      · simp only [B, hz, ite_false, add_zero]
        split_ifs with h
        · rw [h]
        · exact level_nonneg _ _
    · rw [sum_level_fin (by linarith) hbm]
      ring
  · rw [recon_detCh, Fintype.sum_prod_type]
    have key := le_sum_level_mul ht0 htm (by linarith : 0 ≤ b) hbm
    have h1 : ∀ s : Fin m, a / m * (1 / m) * ∑ z : Fin m, level (m / a) z * level b z ≤
        ∑ z : Fin m, (if g (z - s) ∈ univ.map g then (1 / m : ℝ) else 0) * seqComp A B (g (z - s)) (s, z) := by
      intro s
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      have h2 : level b z ≤ B s (g (z - s)) z := by
        simp only [B, hfg, sub_add_cancel, ite_true]
        have := level_le_one b z
        split_ifs <;> linarith
      simp only [mem_map_of_mem g (mem_univ (z - s)), ite_true, seqComp]
      have h3 : A (g (z - s)) s = a / m * level (m / a) z := by simp only [A, hfg, sub_add_cancel]
      rw [h3]
      have h4 : 0 ≤ 1 / (m : ℝ) * (a / m * level (m / a) z) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (level_nonneg _ _))
      calc _ = 1 / (m : ℝ) * (a / m * level (m / a) z) * level b z := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h2 h4).trans_eq (mul_assoc _ _ _)
    refine le_trans ?_ (sum_le_sum fun s _ => h1 s)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : exactValue m a b = a / m * min ((m : ℝ) / a) (min b (⌊b⌋₊ + (b - ⌊b⌋₊) * (m / a - ⌊b⌋₊))) := by
      rw [exactValue, div_mul_eq_mul_div, mul_min_of_nonneg _ _ ha0.le, mul_min_of_nonneg _ _ ha0.le]
      congr 2
      · field_simp
      · congr 1
        field_simp
    rw [h5]
    calc _ ≤ a / m * ∑ j : Fin m, level (m / a) j * level b j := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by field_simp

/-- A budget below `p` is not possible if there are at least `1 / p` candidates. -/
theorem le_budget {m : ℕ} (hm : 1 ≤ m) (hX : m ≤ Fintype.card X) {p r : ℝ} (hp : p = 1 / m) {A : X → Y → ℝ}
    (hA : ∀ x, IsLaw (A x)) (h : SecretProtected p r A) : p ≤ r := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := m) (by rwa [card_univ])
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := card_pos.1 (by omega)
  have h1 := h (fun x => if x ∈ S then p else 0)
    ⟨⟨fun x => by dsimp only; split_ifs <;> linarith, by rw [sum_ite_mem, univ_inter, sum_const, hS, nsmul_eq_mul, hp]; field_simp⟩,
      fun x => by dsimp only; split_ifs <;> linarith⟩ (detCh fun _ => x₀) (isLaw_detCh _)
  rwa [recon_detCh, ← mul_sum, (hA x₀).2, mul_one, ite_eq_left hx₀] at h1

/-- **The exact law for two releases and arbitrary real budgets.** Let `p = 1 / m`, let there be at least `m` candidates, and let the
budgets be in `[p, 1]`. Then `exactValue m (r₁ / p) (r₂ / p)` is the greatest success probability over all pairs of adaptive releases
with these budgets, all admissible priors and all attacks. The value is attained. (A budget below `p` is not possible, see `le_budget`.
A budget above `1` is the same as `1`.) Prior art: partly known, from exact results on the adaptive composition of maximal leakage (ISIT 2022
for binary inputs, ISIT 2026 for two stages). See the module docstring. -/
theorem isGreatest_recon_seqComp {m : ℕ} (hm : 1 ≤ m) (hX : m ≤ Fintype.card X) {p r₁ r₂ : ℝ} (hp : p = 1 / m)
    (h₁ : r₁ ∈ Set.Icc p 1) (h₂ : r₂ ∈ Set.Icc p 1) :
    IsGreatest (twoReleaseValues X p r₁ r₂) (exactValue m (r₁ / p) (r₂ / p)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  have hup : ∀ r ∈ Set.Icc p 1, 1 ≤ r / p ∧ r / p ≤ m ∧ r / p / m = r := fun r hr => by
    refine ⟨(one_le_div hp0).2 hr.1, ?_, by rw [hp]; field_simp⟩
    rw [div_le_iff₀ hp0, hp, mul_one_div_cancel hm0.ne']
    exact hr.2
  constructor
  · obtain ⟨a1, a2, a3⟩ := hup r₁ h₁
    obtain ⟨b1, b2, b3⟩ := hup r₂ h₂
    obtain ⟨A, B, π, D, hA, hB, h1, h2, hπ, hD, hv⟩ := exists_exact hX a1 a2 b1 b2
    rw [← hp] at h1 h2 hπ
    rw [a3] at h1
    rw [b3] at h2
    exact ⟨_, _, _, _, A, B, π, D, hA, hB, h1, h2, hπ, hD,
      le_antisymm hv (secretProtected_seqComp_exact hm hp hA hB h1 h2 π hπ D hD)⟩
  · rintro _ ⟨Y, Z, _, _, A, B, π, D, hA, hB, h1, h2, hπ, hD, rfl⟩
    exact secretProtected_seqComp_exact hm hp hA hB h1 h2 π hπ D hD

/-! ### When the exact value is the product -/

/-- The exact value is at most the product bound. -/
theorem exactValue_le_product {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) : exactValue m a b ≤ min 1 (a * b / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [exactValue, ← div_self hm0.ne', ← min_div_div_right hm0.le]
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_right (min_le_left _ _) hm0.le)

/-- **The capped product bound is the exact value in exactly three cases**: `b` is an integer, or `(⌊b⌋ + 1) a ≤ m`, or `m ≤ ⌊b⌋ a`. -/
theorem exactValue_eq_product_iff {m : ℕ} (hm : 1 ≤ m) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    exactValue m a b = min 1 (a * b / m) ↔ b = ⌊b⌋₊ ∨ (⌊b⌋₊ + 1) * a ≤ m ∨ m ≤ ⌊b⌋₊ * a := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk := Nat.floor_le hb
  have hk1 := Nat.lt_floor_add_one b
  have e : min 1 (a * b / m) = min (m : ℝ) (a * b) / m := by rw [← min_div_div_right hm0.le, div_self hm0.ne']
  rw [e, exactValue, div_left_inj' hm0.ne', ← min_assoc, min_eq_left_iff]
  generalize (⌊b⌋₊ : ℝ) = k at *
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have h4 : 0 < b - k := sub_pos.2 (lt_of_le_of_ne hk (Ne.symm h1))
    rcases min_le_iff.1 h with h5 | h5
    · nlinarith [mul_pos (by linarith : 0 < 1 - (b - k)) (sub_pos.2 h3)]
    · nlinarith [mul_pos h4 (by linarith : 0 < a - (m - k * a))]
  · rintro (h | h | h)
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [← h]; ring
    · refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hk) (by linarith : 0 ≤ m - k * a - a)]
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (b - k)) (sub_nonneg.2 h)]

/-- **The additive rule for real budgets.** For `p = 1 / m` and budgets in `[p, 1]`, the additive bound holds for all pairs of releases
(all finite sets of candidates and outputs) if and only if the exact value is at most `r₁ + r₂`. -/
theorem naiveCompositionRule_iff {m : ℕ} (hm : 1 ≤ m) {p r₁ r₂ : ℝ} (hp : p = 1 / m) (h₁ : r₁ ∈ Set.Icc p 1)
    (h₂ : r₂ ∈ Set.Icc p 1) : NaiveCompositionRule p r₁ p r₂ ↔ exactValue m (r₁ / p) (r₂ / p) ≤ r₁ + r₂ := by
  constructor
  · intro h
    obtain ⟨Y, Z, _, _, A, B, π, D, hA, hB, h1, h2, hπ, hD, hv⟩ :=
      (isGreatest_recon_seqComp (X := Fin m) hm (by simp) hp h₁ h₂).1
    rw [hv]
    exact h (Fin m) Y Z A B hA hB h1 h2 π (by rwa [max_self]) D hD
  · intro h X Y Z _ _ _ A B hA hB h1 h2
    rw [max_self]
    exact (secretProtected_seqComp_exact hm hp hA hB h1 h2).mono le_rfl h

/-- Put `a = r₁ / p` and `b = r₂ / p`. If `a b ≤ m`, and if `b` is an integer or `(⌊b⌋ + 1) a ≤ m`, then the additive bound holds for all
pairs of releases if and only if `(a - 1) (b - 1) ≤ 1`. The hypothesis `a b ≤ m` is about the product without the cap at `1`. It
cannot be removed (see `naiveCompositionRule_of_capped_product`). -/
theorem naiveCompositionRule_iff_of_small {m : ℕ} (hm : 1 ≤ m) {p r₁ r₂ : ℝ} (hp : p = 1 / m) (h₁ : r₁ ∈ Set.Icc p 1)
    (h₂ : r₂ ∈ Set.Icc p 1) (h : r₁ / p * (r₂ / p) ≤ m)
    (h' : r₂ / p = ⌊r₂ / p⌋₊ ∨ (⌊r₂ / p⌋₊ + 1) * (r₁ / p) ≤ m) :
    NaiveCompositionRule p r₁ p r₂ ↔ (r₁ / p - 1) * (r₂ / p - 1) ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  have hb : 1 ≤ r₂ / p := (one_le_div hp0).2 h₂.1
  rw [naiveCompositionRule_iff hm hp h₁ h₂, (exactValue_eq_product_iff hm _ (by linarith)).2 (h'.imp_right Or.inl),
    min_eq_right ((div_le_one hm0).2 h), div_le_iff₀ hm0]
  have e : (r₁ + r₂) * m = r₁ / p + r₂ / p := by rw [hp]; field_simp
  rw [e]
  constructor <;> intro h <;> linarith

/-- The order of the two stage budgets matters for the optimum over all adaptive mechanisms. For `p = 1 / 3`, the ratios `3 / 2` and then
`5 / 2` permit certain reconstruction. The ratios `5 / 2` and then `3 / 2` give at most `11 / 12`. (By `isGreatest_recon_seqComp`, these
values are the optima if there are at least three candidates.) -/
theorem exactValue_order : exactValue 3 (3 / 2) (5 / 2) = 1 ∧ exactValue 3 (5 / 2) (3 / 2) = 11 / 12 := by
  have h1 : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h2 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  constructor
  · rw [exactValue, h1]; norm_num
  · rw [exactValue, h2]; norm_num

end Exact

/-! ## Integer ratios and `T` releases -/

section Integer

variable {X : Type*} [Fintype X]

omit [Fintype X] in
private lemma adaptComp_detCh {Y : Type*} [DecidableEq Y] (d : ℕ → X → Y) (T : ℕ) :
    adaptComp (fun t _ => detCh (d t)) T = detCh fun x (t : Fin T) => d t x := by
  funext x h
  induction T with
  | zero => simp [adaptComp, detCh, Subsingleton.elim _ h]
  | succ T ih =>
    simp only [adaptComp, ih, detCh, funext_iff, Fin.forall_fin_succ', Fin.init, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> simp_all

/-- **The product rule is exact for integer ratios and `T` releases.** Let `p = 1 / m`, let there be at least `m` candidates, and let
`r t = p * c t` with integers `c t ≥ 1`. Then `min 1 (p * ∏ t, r t / p)` is the greatest success probability over all `T` adaptive
releases with these budgets. The value is attained by releases that show one digit each. -/
theorem isGreatest_recon_adaptComp {m : ℕ} (hm : 1 ≤ m) (hX : m ≤ Fintype.card X) {p : ℝ} (hp : p = 1 / m) {T : ℕ}
    {r : ℕ → ℝ} (c : ℕ → ℕ) (hc : ∀ t < T, 1 ≤ c t) (hr : ∀ t < T, r t = p * c t) :
    IsGreatest (releaseValues X p r T) (min 1 (p * ∏ t ∈ range T, r t / p)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := hp ▸ by positivity
  constructor
  swap
  · rintro _ ⟨Y, _, K, π, D, hK, h, hπ, hD, rfl⟩
    exact secretProtected_adaptComp_reciprocal hm hp hK h π hπ D hD
  set n := min m (∏ t : Fin T, c t) with hn
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := n)
    (by rw [card_univ]; exact (min_le_left _ _).trans hX)
  obtain ⟨S, hUS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ U) (n := m) (by rw [hU]; exact min_le_left _ _)
    (by rwa [card_univ])
  obtain ⟨e⟩ : Nonempty (U ↪ (∀ t : Fin T, Fin (c t))) :=
    Function.Embedding.nonempty_of_card_le (by simp [hU, hn])
  -- the digits
  set N := ∑ t ∈ range T, c t with hN
  have hcN : ∀ t < T, c t ≤ N := fun t ht => single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 ht)
  let d : ℕ → X → Fin (N + 1) := fun t x =>
    if h : x ∈ U ∧ t < T then ⟨e ⟨x, h.1⟩ ⟨t, h.2⟩, by
      have := (e ⟨x, h.1⟩ ⟨t, h.2⟩).2; have := hcN t h.2; dsimp only at *; omega⟩ else 0
  have hinj : Set.InjOn (fun x (t : Fin T) => d t x) U := by
    intro x hx y hy hxy
    have hx' : x ∈ U := hx
    have hy' : y ∈ U := hy
    have : (⟨x, hx⟩ : U) = ⟨y, hy⟩ := e.injective (funext fun t => Fin.ext (by
      have := congrArg Fin.val (congrFun hxy t)
      simpa [d, hx', hy', t.2] using this))
    exact congrArg Subtype.val this
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := card_pos.1 (by omega)
  let G : (Fin T → Fin (N + 1)) → X := fun h => if hh : ∃ x ∈ U, (fun t : Fin T => d t x) = h then hh.choose else x₀
  have hG : ∀ h, G h ∈ S := fun h => by
    by_cases hh : ∃ x ∈ U, (fun t : Fin T => d t x) = h
    · simp only [G, hh, dite_true]; exact hUS hh.choose_spec.1
    · simp only [G, hh, dite_false]; exact hx₀
  have hπ : AdmissiblePrior p fun x => if x ∈ S then p else 0 := by
    refine ⟨⟨fun x => by dsimp only; split_ifs <;> linarith, ?_⟩, fun x => by dsimp only; split_ifs <;> linarith⟩
    rw [sum_ite_mem, univ_inter, sum_const, hS, nsmul_eq_mul, hp]
    field_simp
  have hK : ∀ t (h : Fin t → Fin (N + 1)) x, IsLaw (detCh (d t) x) := fun t _ x => isLaw_detCh _ x
  have hprot : ∀ t < T, ∀ _h : Fin t → Fin (N + 1), SecretProtected p (r t) (detCh (d t)) := fun t ht _ => by
    refine (secretProtected_detCh hp0.le (s := univ.filter fun y : Fin (N + 1) => (y : ℕ) < c t) fun x => ?_).mono le_rfl ?_
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_cases h : x ∈ U ∧ t < T
      · simp only [d, h, and_self, dite_true]; exact (e ⟨x, h.1⟩ ⟨t, h.2⟩).2
      · simp only [d, h, dite_false]; exact hc t ht
    · rw [hr t ht]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      have : (univ.filter fun y : Fin (N + 1) => (y : ℕ) < c t).card ≤ (range (c t)).card :=
        card_le_card_of_injOn Fin.val (fun y hy => by simpa using hy) Fin.val_injective.injOn
      rw [card_range] at this
      exact_mod_cast this
  refine ⟨Fin (N + 1), inferInstance, fun t _ => detCh (d t), _, detCh G, hK, hprot, hπ, isLaw_detCh G, le_antisymm ?_
    (secretProtected_adaptComp_reciprocal hm hp hK hprot _ hπ _ (isLaw_detCh G))⟩
  rw [recon_detCh, adaptComp_detCh]
  have hval : min 1 (p * ∏ t ∈ range T, r t / p) = n * p := by
    have h1 : ∏ t ∈ range T, r t / p = ∏ t ∈ range T, (c t : ℝ) :=
      prod_congr rfl fun t ht => by rw [hr t (mem_range.1 ht), mul_div_cancel_left₀ _ hp0.ne']
    have h2 : ((∏ t : Fin T, c t : ℕ) : ℝ) = ∏ t ∈ range T, (c t : ℝ) := by
      rw [Fin.prod_univ_eq_prod_range c T]; push_cast; rfl
    rw [h1, hn, Nat.cast_min, h2, min_mul_of_nonneg _ _ hp0.le, mul_comm p, hp, mul_one_div_cancel hm0.ne']
  rw [hval]
  have h1 : ∑ h ∈ U.image (fun x (t : Fin T) => d t x), p =  n * p := by
    rw [sum_const, card_image_of_injOn hinj, hU, nsmul_eq_mul]
  rw [← h1]
  refine (sum_le_sum fun h hh => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ =>
    mul_nonneg (hπ.1.1 _) ((isLaw_detCh _ _).1 _))
  have hh' : ∃ x ∈ U, (fun t : Fin T => d t x) = h := mem_image.1 hh
  have h2 : (fun t : Fin T => d t (G h)) = h := by
    have : G h = hh'.choose := by simp only [G, hh', dite_true]
    rw [this]; exact hh'.choose_spec.2
  simp only [hG h, ite_true, detCh, h2, mul_one, le_refl]

end Integer

/-! ## The counterexamples -/

section Counterexamples

/-- The first digit of `i` in base `c`: the first release of the counterexample. -/
def lowDigit (m c : ℕ) [NeZero c] (i : Fin m) : Fin c := Fin.ofNat c i

/-- The second digit of `i`, after a first digit in base `c₁`: the second release of the counterexample. -/
def highDigit (m c₁ c₂ : ℕ) [NeZero c₂] (i : Fin m) : Fin c₂ := Fin.ofNat c₂ (i / c₁)

/-- **Two digits.** Each digit is a `(1 / m, c / m)`-protected release. For the uniform prior, the best attack on one digit has the
success probability `c₁ / m` or `c₂ / m`. The best attack on the pair has the success probability `c₁ c₂ / m`. -/
theorem digit_releases {m c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (h : c₁ * c₂ ≤ m) :
    SecretProtected (1 / m : ℝ) (c₁ / m) (detCh (lowDigit m c₁)) ∧
    SecretProtected (1 / m : ℝ) (c₂ / m) (detCh (highDigit m c₁ c₂)) ∧
    AdmissiblePrior (1 / m : ℝ) (fun _ : Fin m => 1 / (m : ℝ)) ∧
    IsGreatest {v : ℝ | ∃ D : Fin c₁ → Fin m → ℝ, (∀ y, IsLaw (D y)) ∧
      v = recon (fun _ => 1 / (m : ℝ)) (detCh (lowDigit m c₁)) D} (c₁ / m) ∧
    IsGreatest {v : ℝ | ∃ D : Fin c₂ → Fin m → ℝ, (∀ y, IsLaw (D y)) ∧
      v = recon (fun _ => 1 / (m : ℝ)) (detCh (highDigit m c₁ c₂)) D} (c₂ / m) ∧
    IsGreatest {v : ℝ | ∃ D : Fin c₁ × Fin c₂ → Fin m → ℝ, (∀ w, IsLaw (D w)) ∧
      v = recon (fun _ => 1 / (m : ℝ)) (seqComp (detCh (lowDigit m c₁)) fun _ => detCh (highDigit m c₁ c₂)) D}
      (c₁ * c₂ / m) := by
  have h1 : 0 < c₁ := NeZero.pos c₁
  have h2 : 0 < c₂ := NeZero.pos c₂
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos h1 h2) h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlt : ∀ (a : Fin c₁) (b : Fin c₂), (a : ℕ) + c₁ * b < m := fun a b => by
    have h3 : c₁ * ((b : ℕ) + 1) ≤ c₁ * c₂ := Nat.mul_le_mul_left _ b.2
    have := a.2
    rw [Nat.mul_add, Nat.mul_one] at h3
    omega
  have hlow : ∀ (a : Fin c₁) (b : Fin c₂), lowDigit m c₁ ⟨a + c₁ * b, hlt a b⟩ = a := fun a b =>
    Fin.ext (by simp [lowDigit, Nat.mod_eq_of_lt a.2])
  have hhigh : ∀ (a : Fin c₁) (b : Fin c₂), highDigit m c₁ c₂ ⟨a + c₁ * b, hlt a b⟩ = b := fun a b =>
    Fin.ext (by simp [highDigit, Nat.add_mul_div_left _ _ h1, Nat.div_eq_of_lt a.2])
  refine ⟨?_, ?_, ⟨⟨fun _ => by positivity, by simp [hm0.ne']⟩, fun _ => le_rfl⟩, ?_, ?_, ?_⟩
  · have := secretProtected_detCh (p := 1 / (m : ℝ)) (by positivity) (f := lowDigit m c₁) fun x => mem_univ _
    simpa [div_eq_inv_mul] using this
  · have := secretProtected_detCh (p := 1 / (m : ℝ)) (by positivity) (f := highDigit m c₁ c₂) fun x => mem_univ _
    simpa [div_eq_inv_mul] using this
  · simpa using isGreatest_recon_uniform fun a => hlow a ⟨0, h2⟩
  · simpa using isGreatest_recon_uniform fun b => hhigh ⟨0, h1⟩ b
  · rw [seqComp_detCh]
    simpa using isGreatest_recon_uniform (f := fun x => (lowDigit m c₁ x, highDigit m c₁ c₂ x))
      (g := fun w : Fin c₁ × Fin c₂ => ⟨w.1 + c₁ * w.2, hlt w.1 w.2⟩) fun w => Prod.ext (hlow _ _) (hhigh _ _)

/-- **The additive rule as printed fails at `p = 10⁻⁴` with `r₁ = r₂ = 10⁻³`** (the ratio `r / p` is `10`). -/
theorem additive_rule_fails_ratio_ten :
    SecretProtected (1 / 10000 : ℝ) (1 / 1000) (detCh (lowDigit 10000 10)) ∧
    SecretProtected (1 / 10000 : ℝ) (1 / 1000) (detCh (highDigit 10000 10 10)) ∧
    ∃ (π : Fin 10000 → ℝ) (D : Fin 10 × Fin 10 → Fin 10000 → ℝ), AdmissiblePrior (1 / 10000) π ∧ (∀ w, IsLaw (D w)) ∧
      recon π (seqComp (detCh (lowDigit 10000 10)) fun _ => detCh (highDigit 10000 10 10)) D = 1 / 100 ∧
      (1 / 1000 + 1 / 1000 : ℝ) < 1 / 100 := by
  obtain ⟨h1, h2, h3, -, -, ⟨D, hD, hv⟩, -⟩ := digit_releases (m := 10000) (c₁ := 10) (c₂ := 10) (by norm_num)
  norm_num at h1 h2 h3 hv
  refine ⟨by norm_num; exact h1, by norm_num; exact h2, _, D, by norm_num; exact h3, hD, ?_, by norm_num⟩
  rw [← hv]

/-- **The additive rule as printed fails at `p = 10⁻⁴` with `r₁ = r₂ = 5 * 10⁻³`** (the ratio `r / p` is `50`). -/
theorem additive_rule_fails_ratio_fifty :
    SecretProtected (1 / 10000 : ℝ) (1 / 200) (detCh (lowDigit 10000 50)) ∧
    SecretProtected (1 / 10000 : ℝ) (1 / 200) (detCh (highDigit 10000 50 50)) ∧
    ∃ (π : Fin 10000 → ℝ) (D : Fin 50 × Fin 50 → Fin 10000 → ℝ), AdmissiblePrior (1 / 10000) π ∧ (∀ w, IsLaw (D w)) ∧
      recon π (seqComp (detCh (lowDigit 10000 50)) fun _ => detCh (highDigit 10000 50 50)) D = 1 / 4 ∧
      (1 / 200 + 1 / 200 : ℝ) < 1 / 4 := by
  obtain ⟨h1, h2, h3, -, -, ⟨D, hD, hv⟩, -⟩ := digit_releases (m := 10000) (c₁ := 50) (c₂ := 50) (by norm_num)
  norm_num at h1 h2 h3 hv
  refine ⟨by norm_num; exact h1, by norm_num; exact h2, _, D, by norm_num; exact h3, hD, ?_, by norm_num⟩
  rw [← hv]

/-- The printed statement for all mechanisms fails for these two choices of the parameters. -/
theorem not_naiveCompositionRule :
    ¬ NaiveCompositionRule (1 / 10000) (1 / 1000) (1 / 10000) (1 / 1000) ∧
    ¬ NaiveCompositionRule (1 / 10000) (1 / 200) (1 / 10000) (1 / 200) := by
  constructor
  · intro h
    obtain ⟨h1, h2, π, D, hπ, hD, hv, hlt⟩ := additive_rule_fails_ratio_ten
    have := h _ _ _ _ _ (isLaw_detCh _) (fun _ => isLaw_detCh _) h1 (fun _ => h2) π (by rwa [max_self]) D hD
    linarith
  · intro h
    obtain ⟨h1, h2, π, D, hπ, hD, hv, hlt⟩ := additive_rule_fails_ratio_fifty
    have := h _ _ _ _ _ (isLaw_detCh _) (fun _ => isLaw_detCh _) h1 (fun _ => h2) π (by rwa [max_self]) D hD
    linarith

/-- **Nine candidates.** Each coordinate of a pair in `Fin 3 × Fin 3` is `(1 / 9, 1 / 3)`-protected, and the two coordinates together
give the candidate with probability `1`. The printed bound is `2 / 3`. -/
theorem nine_candidates :
    SecretProtected (1 / 9 : ℝ) (1 / 3) (detCh (Prod.fst : Fin 3 × Fin 3 → Fin 3)) ∧
    SecretProtected (1 / 9 : ℝ) (1 / 3) (detCh (Prod.snd : Fin 3 × Fin 3 → Fin 3)) ∧
    AdmissiblePrior (1 / 9 : ℝ) (fun _ : Fin 3 × Fin 3 => 1 / 9) ∧
    recon (fun _ : Fin 3 × Fin 3 => (1 / 9 : ℝ)) (seqComp (detCh Prod.fst) fun _ => detCh Prod.snd) (detCh id) = 1 := by
  refine ⟨?_, ?_, ⟨⟨fun _ => by norm_num, by simp⟩, fun _ => le_rfl⟩, ?_⟩
  · have := secretProtected_detCh (p := (1 / 9 : ℝ)) (by norm_num) (f := (Prod.fst : Fin 3 × Fin 3 → Fin 3)) fun x => mem_univ _
    norm_num at this ⊢; exact this
  · have := secretProtected_detCh (p := (1 / 9 : ℝ)) (by norm_num) (f := (Prod.snd : Fin 3 × Fin 3 → Fin 3)) fun x => mem_univ _
    norm_num at this ⊢; exact this
  · rw [seqComp_detCh, recon_detCh]
    simp [detCh]

/-- **Unequal caps.** The printed rule takes the larger cap `max p₁ p₂`. With `p₁ = 1 / 100`, `p₂ = 1 / 10` and `r₁ = r₂ = 1 / 10`,
the last digit of `i < 100` and a constant release satisfy the hypotheses. The uniform prior on `i < 10` is admissible for the cap
`1 / 10`, and the attack succeeds with probability `1`. The printed bound is `1 / 5`. -/
theorem unequal_caps :
    SecretProtected (1 / 100 : ℝ) (1 / 10) (detCh (lowDigit 100 10)) ∧
    SecretProtected (1 / 10 : ℝ) (1 / 10) (detCh fun _ : Fin 100 => ()) ∧
    ∃ (π : Fin 100 → ℝ) (D : Fin 10 × Unit → Fin 100 → ℝ), AdmissiblePrior (max (1 / 100) (1 / 10)) π ∧ (∀ w, IsLaw (D w)) ∧
      recon π (seqComp (detCh (lowDigit 100 10)) fun _ => detCh fun _ => ()) D = 1 := by
  refine ⟨?_, ?_, fun i => if (i : ℕ) < 10 then 1 / 10 else 0, detCh fun w => Fin.castLE (by norm_num) w.1,
    ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩, isLaw_detCh _, ?_⟩
  · have := (digit_releases (m := 100) (c₁ := 10) (c₂ := 1) (by norm_num)).1
    norm_num at this ⊢; exact this
  · have := secretProtected_detCh (p := (1 / 10 : ℝ)) (by norm_num) (f := fun _ : Fin 100 => ()) fun x => mem_univ _
    norm_num at this ⊢; exact this
  · dsimp only; split_ifs <;> norm_num
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < 10 then (1 / 10 : ℝ) else 0) 100, ← sum_filter]
    have : (range 100).filter (fun i => i < 10) = range 10 := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this]; norm_num
  · dsimp only; split_ifs <;> norm_num
  · rw [seqComp_detCh, recon_detCh, Fintype.sum_prod_type]
    simp [detCh, lowDigit]

/-- The printed statement with the larger cap fails for these parameters. -/
theorem not_naiveCompositionRule_unequal_caps : ¬ NaiveCompositionRule (1 / 100) (1 / 10) (1 / 10) (1 / 10) := by
  intro h
  obtain ⟨h1, h2, π, D, hπ, hD, hv⟩ := unequal_caps
  have := h _ _ _ _ _ (isLaw_detCh _) (fun _ => isLaw_detCh _) h1 (fun _ => h2) π hπ D hD
  rw [hv] at this
  norm_num at this

/-- **Two candidates and `r₁ = r₂ = 7 / 10`**: the exact value is `41 / 50`, and the product rule gives `49 / 50`. This is an immediate
specialization of the binary-input result of Issa and Wagner (ISIT 2022). See also `exactValue_two`. -/
theorem isGreatest_two_candidates :
    IsGreatest (twoReleaseValues (Fin 2) (1 / 2) (7 / 10) (7 / 10)) (41 / 50) ∧ (7 / 10 * (7 / 10) / (1 / 2) : ℝ) = 49 / 50 := by
  refine ⟨?_, by norm_num⟩
  have h := isGreatest_recon_seqComp (X := Fin 2) (m := 2) (p := 1 / 2) (r₁ := 7 / 10) (r₂ := 7 / 10) (by norm_num) (by simp)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hf : ⌊(7 / 10 / (1 / 2) : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have e : exactValue 2 (7 / 10 / (1 / 2)) (7 / 10 / (1 / 2)) = 41 / 50 := by
    rw [exactValue, hf]; norm_num
  rwa [e] at h

/-- **Ten releases with the ratio `r / p = 2` at `p = 10⁻⁴`** reach the reconstruction probability `1024 / 10000`. The sum of the ten
budgets is `20 / 10000`. -/
theorem ten_releases :
    IsGreatest (releaseValues (Fin 10000) (1 / 10000) (fun _ => 2 / 10000) 10) (1024 / 10000) ∧
      (∑ _t ∈ range 10, 2 / 10000 : ℝ) = 20 / 10000 := by
  refine ⟨?_, by norm_num⟩
  have h := isGreatest_recon_adaptComp (X := Fin 10000) (m := 10000) (p := 1 / 10000) (T := 10) (r := fun _ => 2 / 10000)
    (by norm_num) (by simp) (by norm_num) (fun _ => 2) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
  have e : min 1 ((1 / 10000 : ℝ) * ∏ _t ∈ range 10, 2 / 10000 / (1 / 10000)) = 1024 / 10000 := by
    rw [prod_const, card_range]; norm_num
  rwa [e] at h

/-- **The product rule fails in general if `1 / p` is not an integer.** For `p = 2 / 3`, the channel that gives the correct bit with
probability `2 / 3` is `(2 / 3, 2 / 3)`-protected. For two independent releases there is an attack with the success probability `20 / 27`.
The product `r₁ r₂ / p` is `18 / 27`. This is one cap; the theorem says nothing about other caps. -/
theorem product_rule_fails_two_thirds :
    ∃ A : Fin 2 → Fin 2 → ℝ, (∀ x, IsLaw (A x)) ∧ SecretProtected (2 / 3) (2 / 3) A ∧
      ∃ (π : Fin 2 → ℝ) (D : Fin 2 × Fin 2 → Fin 2 → ℝ), AdmissiblePrior (2 / 3) π ∧ (∀ w, IsLaw (D w)) ∧
        recon π (seqComp A fun _ => A) D = 20 / 27 ∧ (2 / 3 * (2 / 3) / (2 / 3) : ℝ) < 20 / 27 := by
  refine ⟨!![2 / 3, 1 / 3; 1 / 3, 2 / 3], fun x => ⟨fun y => ?_, ?_⟩, fun π hπ D hD => ?_, ![2 / 3, 1 / 3],
    detCh fun w => if w = (1, 1) then 1 else 0, ⟨⟨fun x => ?_, ?_⟩, fun x => ?_⟩, isLaw_detCh _, ?_, by norm_num⟩
  · fin_cases x <;> fin_cases y <;> norm_num
  · fin_cases x <;> norm_num [Fin.sum_univ_two]
  · have h0 := (hD 0).2
    have h1 := (hD 1).2
    have h2 := hπ.1.2
    rw [Fin.sum_univ_two] at h0 h1 h2
    have e0 : D 0 1 = 1 - D 0 0 := by linarith
    have e1 : D 1 0 = 1 - D 1 1 := by linarith
    have e2 : π 1 = 1 - π 0 := by linarith
    have h3 := hπ.2 0
    have h4 := hπ.2 1
    have h5 := (hD 0).1 1
    have h6 := (hD 1).1 0
    simp only [recon, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    rw [e0] at h5 ⊢
    rw [e1] at h6 ⊢
    rw [e2] at h4 ⊢
    nlinarith [mul_nonneg h5 (by linarith : 0 ≤ 3 * π 0 - 1), mul_nonneg h6 (by linarith : 0 ≤ 2 - 3 * π 0)]
  · fin_cases x <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · fin_cases x <;> norm_num
  · rw [recon_detCh, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, seqComp]

end Counterexamples

section Additions

/-- **Two candidates and real budgets.** For `p = 1 / 2` the exact value is `1 - 2 (1 - r₁) (1 - r₂)`. This is the value of two independent
binary erasure channels with the erasure probabilities `2 (1 - r₁)` and `2 (1 - r₂)`, the extreme case of the binary-input result of Issa
and Wagner (ISIT 2022). The translation of that result to `r₁` and `r₂` is from the audit report. -/
theorem exactValue_two {r₁ r₂ : ℝ} (h₁ : r₁ ∈ Set.Icc (1 / 2 : ℝ) 1) (h₂ : r₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    exactValue 2 (r₁ / (1 / 2)) (r₂ / (1 / 2)) = 1 - 2 * (1 - r₁) * (1 - r₂) := by
  obtain ⟨a1, a2⟩ := h₁
  obtain ⟨b1, b2⟩ := h₂
  rcases b2.eq_or_lt with rfl | b3
  · have hf : ⌊(1 / (1 / 2) : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    rw [exactValue, hf, min_eq_left (le_min (by push_cast; linarith) (by push_cast; linarith))]
    norm_num
  · have hf : ⌊r₂ / (1 / 2)⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; constructor <;> push_cast <;> linarith
    have h3 := mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)
    have h4 := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)
    rw [exactValue, hf, min_eq_right (a := r₁ / (1 / 2) * (r₂ / (1 / 2))) (by push_cast; nlinarith),
      min_eq_right (by push_cast; nlinarith)]
    push_cast
    ring

/-- **The hypothesis `a b ≤ m` of `naiveCompositionRule_iff_of_small` cannot be removed.** For `p = 1 / 4` and `r₁ = r₂ = 3 / 4` the ratios are
`a = b = 3`, and `a b = 9 > 4`. The additive rule holds, because `r₁ + r₂ ≥ 1`, and `(a - 1) (b - 1) = 4 > 1`. -/
theorem naiveCompositionRule_of_capped_product :
    NaiveCompositionRule (1 / 4) (3 / 4) (1 / 4) (3 / 4) ∧ ((3 / 4) / (1 / 4) - 1) * ((3 / 4) / (1 / 4) - 1) = (4 : ℝ) := by
  refine ⟨(naiveCompositionRule_iff (m := 4) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩).2 ?_, by norm_num⟩
  exact ((exactValue_le_product (by norm_num) _ _).trans (min_le_left _ _)).trans (by norm_num)

end Additions

end SecretProtection

end DPLean
