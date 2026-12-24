import DPLean.Prediction.FixedOrderMixing

/-!
# One token from the normalised product of n mixed laws

## The setting

This file studies the unamplified inequality for one token in Theorem B.3 of DPS-MOZO, arXiv 2501.19287v1 (31 January 2025; the only
version), Appendix B. Fix the query and the earlier tokens. Assume a common finite public support, positive laws, `α > 1` and `β ≥ 0`.
A public model gives a law `p₀` for the next token. Each of `n` private demonstrations gives a one-shot law. The algorithm mixes each
one-shot law with `p₀` in logit space (`logitMix`). It uses the largest permitted coefficient for which the Rényi divergence of the
**one** order `α` between the mixed law and `p₀` is at most `α β`, in both directions (Equation (3); `IsLogitProjection`, with the
condition `RenyiBall` of `DPLean.Prediction.FixedOrderMixing`). We assume that this largest coefficient exists for each demonstration.
The decoder multiplies the `n` mixed laws, normalises the product, and samples one token (`productDecoder`). Two inputs are neighbours
if one demonstration is replaced. Theorem B.3 gives the bound `D_α ≤ 4 β α` for one token. `ProductGuarantee` expresses this inequality
with a general constant `c` (the paper prints `c = 4`).

The theorems here are about these definitions. They are worst-case mathematical statements about laws. They do not need a particular
trained language model, and they are not tests of one.

### Modelling choices (from the referee report, Section 2.3, and the audit of this file)

| Choice | Verdict | Check |
|---|---|---|
| One demonstration replaced | MATCHES THE PAPER | The adjacency of Appendix B. |
| Fixed query and previous transcript | MATCHES THE PAPER | The first token is sufficient. |
| One released token | MATCHES THE PAPER | The observer sees one token. |
| No subsampling | MATCHES THE PAPER | The paper introduces the amplification after the proof of B.3. |
| Common public support | MATCHES THE PAPER | The model works directly on the retained support. All probabilities there are positive. |
| 100 retained candidates | MATCHES THE PAPER | The two finite examples; consistent with the top-100 truncation of the experiments. The family uses `t² + 2` candidates. |
| Public top-k mask | DEPENDS ON A READING | Algorithm 1 masks the indices in `K`; the text describes a top-k truncation. Both consistent masks permit a common support. |
| Four sampled demonstrations | MATCHES THE PAPER | The two finite examples have four shots. |
| All four sampled from a collection of four | MATCHES THE PAPER | The statement has no strict inequality between the two sizes. |
| Logit interpolation | MATCHES THE PAPER | The logits can be the logarithms of the laws. |
| Largest feasible coefficient | MATCHES THE PAPER | Equation (3) is an exact maximisation, and Lean models it. The implementation text describes a numerical bisection. |
| Range of the coefficient | MATCHES THE PAPER | Algorithm 1 permits `l ≥ 0`. The implementation text has the cap `1.5`. The rational example selects `1` in both ranges. The order-14 example selects the cap. |
| Two-sided divergence at the selected order | MATCHES THE PAPER | Both directions are checked. |
| Normalisation after the multiplication | MATCHES THE PAPER | Necessary to sample one token from the product. |
| Simultaneous bounds at every order | DIFFERS | Equation (3) of the paper checks only the selected order. |
| A trained model that gives the example | CANNOT TELL | The theorem has no more conditions on the possible logits. |

Existence of the largest coefficient is a hypothesis of `ProductGuarantee`, not a theorem. Without the cap, equal public and one-shot
laws have no largest feasible coefficient at a nonnegative radius, because each coefficient gives the same law. The counterexamples all
have explicit maximisers.

### Verdicts for the version (from the referee report, Section 2.1)

| Version and example | Verdict | In this file |
|---|---|---|
| v1, B.3, rational example with 100 tokens | CONFIRMED AS PRINTED FAILS | `mozo_printed_bound_fails` |
| v1, B.3, family with an unbounded factor | CONFIRMED AS PRINTED FAILS | `product_no_universal_constant` |
| v1, B.3, two-level examples at small `β` | CONFIRMED AS PRINTED FAILS | no (numerical in the report) |
| v1, B.3, order and radius of the first SAMSum row | CONFIRMED AS PRINTED FAILS | `mozo_not_productGuarantee_order14` |
| v1, tensor-product interpretation of Equation (6) | DEPENDS ON A READING | no |
| v1, total privacy budgets of the experiments | NOT CONFIRMED | no |

The two-level examples at small `β` were verified numerically. The capped three-level example at the first SAMSum order and radius is
proved in Lean. A tensor-product interpretation permits the additivity step, but the triangle step at one order still needs additional
hypotheses. The report found no violation of the reported total privacy budgets of the experiments.

## The results

* `mozo_printed_bound_fails`, `mozo_not_productGuarantee`: the inequality as printed fails for these parameters: `α = 2`,
  `2 β = log (3389/3360)`, `n = 4`, `100` tokens, the collections `(A, A, B, B)` and `(A, B, B, B)`. The moments of order two are
  `6816748210087201/5916140126769601` and `7725968788449801/6816748210087201` (`mozo_output_moments`), and the printed bound is
  `(3389/3360)^4`. As divergences: `0.1417` and `0.1252` against the bound `0.0344` (rounded, from `check.py`).
* `product_no_universal_constant`, `no_productGuarantee`: no constant `C` can replace `4`. For each `C` there are a vocabulary and a
  small `β > 0` such that `α = 2` and `n = 2` give a divergence above `C β α`. In the family `β ≤ 3/(4 t)` (`famBeta_bounds`), but the
  output divergence is above `log (36/25)` for each `t ≥ 4` (`fam_output_div`). The vocabulary grows with the family, so this does not
  exclude a constant that depends on the size of the vocabulary.
* `mozo_not_productGuarantee_order14`: at `α = 14` and `β = 0.081` the projection radius is `α β = 1.134`. These are the order and the
  radius of the first SAMSum row of Table 5. For four demonstrations, `100` retained tokens and the cap `3/2`, the inequality as
  printed fails for these parameters, in one direction.
* `isLogitProjection_of_tight`: for different positive laws, `α > 1`, and `1 ∈ Λ`, if the coefficient `1` is feasible with equality in
  one direction, then `1` is the largest feasible coefficient. This proves the maximality for the rational example and for the family.
  The order-14 example uses `isLogitProjection_capped` and selects `3/2`. Thus the laws of the examples are outputs of the mixing step
  and not only members of the ball.
* `productDecoder_logOsc_bound`: a repair. For the replacement of the positive factor `p` by `q`, the token satisfies pure differential
  privacy with the parameter `logOsc p q = max log (p/q) - min log (p/q)` in both directions, and `D_α ≤ logOsc p q` for each `α > 1`,
  for each `n`.
* `isLUB_finMaxDiv_reweight`, `isLUB_productDecoder`: with at least one other factor, this parameter is the least upper bound of the
  divergence of infinite order over arbitrary positive shared factors. The projection ball does not restrict these factors. The
  supremum is not attained when `p/q` is not constant (`finMaxDiv_reweight_lt`, `productDecoder_logOsc_lt`). When the two laws are
  equal, the value zero is attained (`logOsc_self`).
* `productDecoder_repair`: if both laws at the replaced index satisfy `|log (u / p₀)| ≤ α₀ β` at each token, the pure bound is
  `4 α₀ β`, the printed right-hand side. The same bound holds for `D_α` at each order `α > 1`.

## The proof

The proof in the paper uses the additivity of the Rényi divergence (Equation (6)). Additivity is a property of product **measures** on
a product of spaces. The decoder uses a pointwise product on one space, and its normalising constant depends on all factors. In the
family, the public law gives the total mass `1 - 2/t` to `t²` ordinary tokens. The two private laws exchange the masses of two special
tokens. Their divergences of order two from the public law tend to zero in both directions. The normalisation of the product increases
the relative weight of the special tokens, thus the output divergence stays above `log (36/25)`. Equation (7) has a second gap, the
triangle-type step at one order; see `pmixed_fixed_order_triangle_fails`.

For different positive laws, the logarithm of the normalising constant is strictly convex in the mixing coefficient. For `α > 1`, both
directional moments then increase strictly for positive coefficients (`logitMix_moments_lt`). For the repair, the ratio of the two
output laws at a token is the ratio `p/q` at this token divided by a mean of `p/q`. Weights that put almost all mass on a token with
the smallest ratio approach the bound.

## Limits

* The counterexample at `α = 14`, `β = 0.081` is about one token before the subsampling. The initial numerical search over laws of two
  levels found no violation of B.3 at the parameters of the experiments. The example with three levels (report, Section 2.7) proves a
  violation at one order and radius of the experiments.
* The report also has numerical violations of the expression for one token that one obtains by the substitution of `4 β j` for the
  input cost at each order `j` in Theorem A.4 (subsampling; report, Section 2.8). These comparisons are not in Lean, and they do not
  refute Theorem A.4, which needs valid input guarantees.
* The report found no violation of the reported total privacy budgets of the experiments, which have more slack.
* These parts of the paper stay valid: the mixing step gives laws in the ball of the order `α`; the public truncation, the adaptive
  composition, the post-processing and the subsampling keep their usual guarantees under their own hypotheses. The utility results are
  observations about the tested models.
* The family uses the order two and two demonstrations. The remark of the report on simultaneous bounds at all orders (Section 2.6) is
  not in this file.
* The sharpness is for the divergence of infinite order. The bound for a finite order is not claimed to be sharp.

## Earlier work

* DPS-MOZO: arXiv 2501.19287v1 (January 2025), Algorithm 1 and Theorem B.3.
* The nearest precedent that the report found: Private PoEtry, arXiv 2602.05012v1 (February 2026), Theorem 3.1. It uses clipped log
  probabilities and the exponential mechanism.
* The oscillation bound FOLLOWS EASILY from the bounded-range formulation, arXiv 1909.13830v2 (June 2020), Definition 2.2: the
  normalising constant cancels in a difference of two privacy losses.

The mathematics comes from the referee report `reviews/codex_scan8_infer_check.md` (Section 2). In the sources that it examined, the
report did not find an earlier report of the counterexample to B.3 or of the family with an unbounded factor.
-/

open Finset

namespace DPLean

/-! ### Definitions -/

section Defs

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- The mixture of a private law `p₁` and a public law `p₀` in logit space, with the coefficient `l`:
`p₀(y)^(1-l) p₁(y)^l / ∑ x, p₀(x)^(1-l) p₁(x)^l`. The coefficient `0` gives `p₀` and the coefficient `1` gives `p₁`. -/
noncomputable def logitMix (l : ℝ) (p₀ p₁ : Ω → ℝ) (y : Ω) : ℝ :=
  p₀ y ^ (1 - l) * p₁ y ^ l / ∑ x, p₀ x ^ (1 - l) * p₁ x ^ l

/-- `U` is the mixed law of one demonstration: `U = logitMix l p₀ p₁` for the largest permitted coefficient `l ∈ Λ` for which the
Rényi divergence of the one order `α` between the mixture and the public law is at most `r`, in both directions (`RenyiBall`).
The definition needs a largest coefficient. Without the cap there is none when `p₁ = p₀` and `r ≥ 0`.
The paper uses `r = α β`. The set `Λ` is `Set.Icc 0 (3/2)` with the implementation cap and `Set.Ici 0` without it. -/
def IsLogitProjection (Λ : Set ℝ) (α r : ℝ) (p₀ p₁ U : Ω → ℝ) : Prop :=
  ∃ l : ℝ, IsGreatest {l | l ∈ Λ ∧ RenyiBall α r (logitMix l p₀ p₁) p₀} l ∧ U = logitMix l p₀ p₁

/-- The decoder: the law of one token that is sampled from the normalised pointwise product of the laws `u i`. -/
noncomputable def productDecoder (u : ι → Ω → ℝ) (y : Ω) : ℝ := (∏ i, u i y) / ∑ x, ∏ i, u i x

/-- The law `p` after multiplication by the weights `w` and normalisation. For the decoder, `w` is the product of the other
factors (`productDecoder_eq_reweight`). -/
noncomputable def reweight (w p : Ω → ℝ) (y : Ω) : ℝ := w y * p y / ∑ x, w x * p x

/-- The guarantee of Theorem B.3 with a general constant `c` (the paper prints `c = 4`), for the demonstrations `ι` and the
vocabulary `Ω`. For each positive public law and each two families of positive one-shot laws that differ only at one index `j`, the
decoders of the mixed laws satisfy `D_α ≤ c β α`. The two families have symmetric roles, thus one direction is sufficient. The intended
use is `α > 1`, `β ≥ 0` and `Λ` the interval `[0, 3/2]` or `[0, ∞)`. The existence of the projections is a hypothesis: for `Λ = ∅` the
statement is empty. There is no subsampling. -/
def ProductGuarantee (Λ : Set ℝ) (α β c : ℝ) (ι Ω : Type*) [Fintype ι] [Fintype Ω] : Prop :=
  ∀ (p₀ : Ω → ℝ) (p p' u u' : ι → Ω → ℝ) (j : ι), IsLaw p₀ → (∀ y, 0 < p₀ y) →
    (∀ i, IsLaw (p i)) → (∀ i y, 0 < p i y) → (∀ i, IsLaw (p' i)) → (∀ i y, 0 < p' i y) → (∀ i, i ≠ j → p i = p' i) →
    (∀ i, IsLogitProjection Λ α (α * β) p₀ (p i) (u i)) → (∀ i, IsLogitProjection Λ α (α * β) p₀ (p' i) (u' i)) →
    FinRenyiLE α (c * β * α) (productDecoder u) (productDecoder u')

/-- `max_y log (p y / q y)`: the Rényi divergence of infinite order of two positive laws on a finite type. The bound
`finMaxDiv p q ≤ ε` in both directions is `ε`-differential privacy for this pair (`finMaxDiv_le_iff`). -/
noncomputable def finMaxDiv (p q : Ω → ℝ) : ℝ := ⨆ y, Real.log (p y / q y)

/-- The log-oscillation of the ratio `p/q`: the maximum minus the minimum of `log (p y / q y)`. -/
noncomputable def logOsc (p q : Ω → ℝ) : ℝ := (⨆ y, Real.log (p y / q y)) - ⨅ y, Real.log (p y / q y)

/-- The law on `B + 2` tokens that gives the mass `a` to the first special token, `b` to the second special token, and divides the
rest `1 - a - b` equally between the `B` other tokens. -/
noncomputable def groupLaw (B : ℕ) (a b : ℝ) : Bool ⊕ Fin B → ℝ :=
  Sum.elim (fun s => if s then a else b) fun _ => (1 - a - b) / B

end Defs

/-! ### The mixture in logit space and its largest coefficient -/

section Mixing

variable {Ω : Type*} [Fintype Ω]

theorem logitMix_one {p₀ p₁ : Ω → ℝ} (h1 : IsLaw p₁) : logitMix 1 p₀ p₁ = p₁ := by
  funext y
  simp [logitMix, h1.2]

/-- The mixture of a mixture: the coefficients multiply. -/
theorem logitMix_logitMix [Nonempty Ω] (l m : ℝ) {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) :
    logitMix l p₀ (logitMix m p₀ p₁) = logitMix (l * m) p₀ p₁ := by
  set Z := ∑ x, p₀ x ^ (1 - m) * p₁ x ^ m with hZ
  have hw : ∀ x, 0 < p₀ x ^ (1 - m) * p₁ x ^ m := fun x =>
    mul_pos (Real.rpow_pos_of_pos (h0 x) _) (Real.rpow_pos_of_pos (h1 x) _)
  have hZ0 : 0 < Z := sum_pos (fun x _ => hw x) univ_nonempty
  have key : ∀ x, p₀ x ^ (1 - l) * logitMix m p₀ p₁ x ^ l = p₀ x ^ (1 - l * m) * p₁ x ^ (l * m) * (Z ^ l)⁻¹ := by
    intro x
    rw [logitMix, ← hZ, Real.div_rpow (hw x).le hZ0.le, Real.mul_rpow (Real.rpow_nonneg (h0 x).le _)
      (Real.rpow_nonneg (h1 x).le _), ← Real.rpow_mul (h0 x).le, ← Real.rpow_mul (h1 x).le, mul_comm m l,
      show 1 - l * m = (1 - l) + (1 - m) * l by ring, Real.rpow_add (h0 x)]
    ring
  funext y
  rw [logitMix, key, sum_congr rfl fun x _ => key x, ← sum_mul,
    mul_div_mul_right _ _ (inv_ne_zero (Real.rpow_pos_of_pos hZ0 l).ne'), logitMix]

/-- The logarithm of the normalising constant, as a function of the coefficient. -/
private noncomputable def logZ (p₀ p₁ : Ω → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ x, p₀ x * Real.exp (t * Real.log (p₁ x / p₀ x)))

private theorem exp_logZ [Nonempty Ω] {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (t : ℝ) :
    Real.exp (logZ p₀ p₁ t) = ∑ x, p₀ x * Real.exp (t * Real.log (p₁ x / p₀ x)) :=
  Real.exp_log (sum_pos (fun x _ => mul_pos (h0 x) (Real.exp_pos _)) univ_nonempty)

private theorem logitMix_eq [Nonempty Ω] {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (l : ℝ) (y : Ω) :
    logitMix l p₀ p₁ y = p₀ y * Real.exp (l * Real.log (p₁ y / p₀ y) - logZ p₀ p₁ l) := by
  have key : ∀ x, p₀ x ^ (1 - l) * p₁ x ^ l = p₀ x * Real.exp (l * Real.log (p₁ x / p₀ x)) := fun x => by
    rw [Real.log_div (h1 x).ne' (h0 x).ne', Real.rpow_def_of_pos (h0 x), Real.rpow_def_of_pos (h1 x), ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log (h0 x), ← Real.exp_add, Real.exp_log (h0 x)]
    congr 1
    ring
  rw [logitMix, key, sum_congr rfl fun x _ => key x, ← exp_logZ h0, Real.exp_sub]
  ring

private theorem moment_left [Nonempty Ω] {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (α l : ℝ) :
    finRenyiMoment α (logitMix l p₀ p₁) p₀ = Real.exp (logZ p₀ p₁ (α * l) - α * logZ p₀ p₁ l) := by
  rw [Real.exp_sub, exp_logZ h0, div_eq_mul_inv, ← Real.exp_neg, sum_mul, finRenyiMoment]
  refine sum_congr rfl fun x _ => ?_
  rw [logitMix_eq h0 h1, Real.mul_rpow (h0 x).le (Real.exp_pos _).le, mul_right_comm, ← Real.rpow_add (h0 x),
    ← Real.exp_mul, add_sub_cancel, Real.rpow_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem moment_right [Nonempty Ω] {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (α l : ℝ) :
    finRenyiMoment α p₀ (logitMix l p₀ p₁) = Real.exp (logZ p₀ p₁ ((1 - α) * l) + (α - 1) * logZ p₀ p₁ l) := by
  rw [Real.exp_add, exp_logZ h0, sum_mul, finRenyiMoment]
  refine sum_congr rfl fun x _ => ?_
  rw [logitMix_eq h0 h1, Real.mul_rpow (h0 x).le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add (h0 x),
    ← Real.exp_mul, add_sub_cancel, Real.rpow_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The logarithm of the normalising constant is strictly convex when the two laws are different. -/
private theorem strictConvexOn_logZ [Nonempty Ω] {p₀ p₁ : Ω → ℝ} (l0 : IsLaw p₀) (l1 : IsLaw p₁) (h0 : ∀ y, 0 < p₀ y)
    (h1 : ∀ y, 0 < p₁ y) (hne : p₁ ≠ p₀) : StrictConvexOn ℝ Set.univ (logZ p₀ p₁) := by
  refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set F := logZ p₀ p₁ with hF
  set L : Ω → ℝ := fun x => Real.log (p₁ x / p₀ x) with hL
  have one : ∀ t, ∑ x, p₀ x * Real.exp (t * L x - F t) = 1 := fun t => by
    simp only [Real.exp_sub, ← mul_div_assoc]
    rw [← sum_div, ← exp_logZ h0, div_self (Real.exp_pos _).ne']
  -- at some token the two exponents are different
  have hex : ∃ x, s * L x - F s ≠ t * L x - F t := by
    by_contra hcon
    push Not at hcon
    have hd : s - t ≠ 0 := sub_ne_zero.2 hst
    have hc : ∀ x, L x = (F s - F t) / (s - t) := fun x => by
      rw [eq_div_iff hd]; linarith [hcon x]
    have hp : ∀ x, p₁ x = Real.exp ((F s - F t) / (s - t)) * p₀ x := fun x => by
      rw [← hc x, hL, Real.exp_log (div_pos (h1 x) (h0 x)), div_mul_cancel₀ _ (h0 x).ne']
    have h := l1.2
    rw [sum_congr rfl fun x _ => hp x, ← mul_sum, l0.2, mul_one] at h
    exact hne (funext fun x => by rw [hp x, h, one_mul])
  obtain ⟨x₀, hx₀⟩ := hex
  have hlt : ∑ x, p₀ x * Real.exp (a * (s * L x - F s) + b * (t * L x - F t)) < 1 := by
    calc _ < ∑ x, (a * (p₀ x * Real.exp (s * L x - F s)) + b * (p₀ x * Real.exp (t * L x - F t))) := by
          refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, ?_⟩
          · have := convexOn_exp.2 (Set.mem_univ (s * L x - F s)) (Set.mem_univ (t * L x - F t)) ha.le hb.le hab
            simp only [smul_eq_mul] at this
            nlinarith [mul_le_mul_of_nonneg_left this (h0 x).le]
          · have := strictConvexOn_exp.2 (Set.mem_univ (s * L x₀ - F s)) (Set.mem_univ (t * L x₀ - F t)) hx₀ ha hb hab
            simp only [smul_eq_mul] at this
            nlinarith [mul_lt_mul_of_pos_left this (h0 x₀)]
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, one, one, mul_one, mul_one, hab]
  have e : ∑ x, p₀ x * Real.exp (a * (s * L x - F s) + b * (t * L x - F t)) =
      Real.exp (F (a * s + b * t) - (a * F s + b * F t)) := by
    rw [Real.exp_sub, hF, exp_logZ h0, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  rw [e, Real.exp_lt_one_iff] at hlt
  linarith

/-- Both moments of the mixture increase strictly in the coefficient `l > 0`, when the one-shot law is not the public law. -/
theorem logitMix_moments_lt {α s t : ℝ} (hα : 1 < α) (hs : 0 < s) (hst : s < t) [Nonempty Ω] {p₀ p₁ : Ω → ℝ}
    (l0 : IsLaw p₀) (l1 : IsLaw p₁) (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (hne : p₁ ≠ p₀) :
    finRenyiMoment α (logitMix s p₀ p₁) p₀ < finRenyiMoment α (logitMix t p₀ p₁) p₀ ∧
      finRenyiMoment α p₀ (logitMix s p₀ p₁) < finRenyiMoment α p₀ (logitMix t p₀ p₁) := by
  have H := strictConvexOn_logZ l0 l1 h0 h1 hne
  have hα1 : 0 < α - 1 := by linarith
  have hd : 0 < t - s := by linarith
  have ht : 0 < t := hs.trans hst
  set F := logZ p₀ p₁
  -- slopes of a strictly convex function: `[a, b]` is to the left of `[c, d]`
  have slope : ∀ a b c d : ℝ, a < b → c < d → a < c → b < d → (F b - F a) / (b - a) < (F d - F c) / (d - c) := by
    intro a b c d hab hcd hac hbd
    have h1 := H.secant_strict_mono (Set.mem_univ a) (Set.mem_univ b) (Set.mem_univ d) hab.ne' (hab.trans hbd).ne' hbd
    have h2 := H.secant_strict_mono (Set.mem_univ d) (Set.mem_univ a) (Set.mem_univ c) (hab.trans hbd).ne hcd.ne hac
    have e : ∀ x y : ℝ, (F x - F y) / (x - y) = (F y - F x) / (y - x) := fun x y => by
      rw [← neg_sub (F y), ← neg_sub y, neg_div_neg_eq]
    rw [e a d, e c d] at h2
    exact h1.trans h2
  rw [moment_left h0 h1, moment_left h0 h1, moment_right h0 h1, moment_right h0 h1, Real.exp_lt_exp, Real.exp_lt_exp]
  constructor
  · have := slope s t (α * s) (α * t) hst (by nlinarith) (by nlinarith) (by nlinarith)
    rw [div_lt_div_iff₀ hd (by nlinarith)] at this
    have h : (t - s) * (α * (F t - F s)) < (t - s) * (F (α * t) - F (α * s)) := by linarith
    linarith [lt_of_mul_lt_mul_left h hd.le]
  · have := slope ((1 - α) * t) ((1 - α) * s) s t (by nlinarith) hst (by nlinarith) (by nlinarith)
    rw [div_lt_div_iff₀ (by nlinarith) hd] at this
    have h : (t - s) * (F ((1 - α) * s) - F ((1 - α) * t)) < (t - s) * ((α - 1) * (F t - F s)) := by linarith
    linarith [lt_of_mul_lt_mul_left h hd.le]

/-- **The algorithm selects the coefficient one when the constraint is tight.** Let the one-shot law `p₁ ≠ p₀` satisfy the constraint,
with equality in one direction. Then no larger coefficient satisfies it, and the mixed law is `p₁`. The set `Λ` of the permitted
coefficients can be each set that contains `1` (with or without the cap `3/2`). -/
theorem isLogitProjection_of_tight {Λ : Set ℝ} (hΛ : (1 : ℝ) ∈ Λ) {α r : ℝ} (hα : 1 < α) [Nonempty Ω] {p₀ p₁ : Ω → ℝ}
    (l0 : IsLaw p₀) (l1 : IsLaw p₁) (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (hne : p₁ ≠ p₀)
    (hball : RenyiBall α r p₁ p₀)
    (htight : finRenyiMoment α p₁ p₀ = Real.exp ((α - 1) * r) ∨ finRenyiMoment α p₀ p₁ = Real.exp ((α - 1) * r)) :
    IsLogitProjection Λ α r p₀ p₁ p₁ := by
  have e := logitMix_one (p₀ := p₀) l1
  refine ⟨1, ⟨⟨hΛ, by rwa [e]⟩, fun l hl => ?_⟩, e.symm⟩
  by_contra hcon
  obtain ⟨m1, m2⟩ := logitMix_moments_lt hα one_pos (not_le.1 hcon) l0 l1 h0 h1 hne
  rw [e] at m1 m2
  rcases htight with h | h
  · exact absurd hl.2.1.2 (not_le.2 (h ▸ m1))
  · exact absurd hl.2.2.2 (not_le.2 (h ▸ m2))

/-- With the implementation cap `3/2`, each positive law `p` in the ball is the mixed law of a positive one-shot law, namely the law
proportional to `p₀^(1/3) p^(2/3)`. The selected coefficient is the cap. -/
theorem isLogitProjection_capped {α r : ℝ} [Nonempty Ω] {p₀ p : Ω → ℝ} (l1 : IsLaw p) (h0 : ∀ y, 0 < p₀ y)
    (h1 : ∀ y, 0 < p y) (hball : RenyiBall α r p p₀) :
    IsLogitProjection (Set.Icc 0 (3 / 2)) α r p₀ (logitMix (2 / 3) p₀ p) p := by
  have e : logitMix (3 / 2) p₀ (logitMix (2 / 3) p₀ p) = p := by
    rw [logitMix_logitMix _ _ h0 h1, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, logitMix_one l1]
  exact ⟨3 / 2, ⟨⟨by norm_num, by rwa [e]⟩, fun l hl => hl.1.2⟩, e.symm⟩

theorem logitMix_pos [Nonempty Ω] (l : ℝ) {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) (y : Ω) :
    0 < logitMix l p₀ p₁ y := by
  rw [logitMix_eq h0 h1]; exact mul_pos (h0 y) (Real.exp_pos _)

theorem isLaw_logitMix [Nonempty Ω] (l : ℝ) {p₀ p₁ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (h1 : ∀ y, 0 < p₁ y) :
    IsLaw (logitMix l p₀ p₁) := by
  refine ⟨fun y => (logitMix_pos l h0 h1 y).le, ?_⟩
  simp only [logitMix]
  rw [← sum_div, div_self]
  exact (sum_pos (fun x _ => mul_pos (Real.rpow_pos_of_pos (h0 x) _) (Real.rpow_pos_of_pos (h1 x) _)) univ_nonempty).ne'

/-- The mixed law of a demonstration is unique. Thus the constraint determines the output law. -/
theorem IsLogitProjection.unique {Λ : Set ℝ} {α r : ℝ} {p₀ p₁ U U' : Ω → ℝ} (h : IsLogitProjection Λ α r p₀ p₁ U)
    (h' : IsLogitProjection Λ α r p₀ p₁ U') : U = U' := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  rw [hl.unique hl']

end Mixing

/-! ### Laws with two special tokens -/

section Group

private theorem finRenyiMoment_nat {Ω : Type*} [Fintype Ω] (k : ℕ) (p q : Ω → ℝ) :
    finRenyiMoment (k + 1 : ℕ) p q = ∑ x, p x ^ (k + 1) / q x ^ k := by
  refine sum_congr rfl fun x => ?_
  intro _
  rw [Real.rpow_natCast, show (1 : ℝ) - ((k + 1 : ℕ) : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem sum_group {B : ℕ} (f : Bool ⊕ Fin B → ℝ) {c : ℝ} (h : ∀ i, f (Sum.inr i) = c) :
    ∑ x, f x = f (Sum.inl true) + f (Sum.inl false) + B * c := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, sum_congr rfl fun i _ => h i]
  simp

theorem groupLaw_pos {B : ℕ} (hB : 0 < B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) (y : Bool ⊕ Fin B) :
    0 < groupLaw B a b y := by
  have : (0 : ℝ) < B := by exact_mod_cast hB
  rcases y with s | i
  · cases s <;> simp [groupLaw, ha, hb]
  · exact div_pos (by linarith) this

theorem isLaw_groupLaw {B : ℕ} (hB : 0 < B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    IsLaw (groupLaw B a b) := by
  refine ⟨fun y => (groupLaw_pos hB ha hb hab y).le, ?_⟩
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [sum_group (c := (1 - a - b) / B) _ fun _ => rfl]
  simp only [groupLaw, Sum.elim_inl, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- The moment of an integer order between two laws with two special tokens. The number of the other tokens cancels. -/
private theorem moment_group (k : ℕ) {B : ℕ} (hB : 0 < B) (a b c d : ℝ) :
    finRenyiMoment (k + 1 : ℕ) (groupLaw B a b) (groupLaw B c d) =
      a ^ (k + 1) / c ^ k + b ^ (k + 1) / d ^ k + (1 - a - b) ^ (k + 1) / (1 - c - d) ^ k := by
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [finRenyiMoment_nat, sum_group (c := ((1 - a - b) / B) ^ (k + 1) / ((1 - c - d) / B) ^ k) _ fun _ => rfl]
  simp only [groupLaw, Sum.elim_inl, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  rw [div_pow, div_pow, pow_succ (B : ℝ) k]
  field_simp

private theorem moment_group_two {B : ℕ} (hB : 0 < B) (a b c d : ℝ) :
    finRenyiMoment 2 (groupLaw B a b) (groupLaw B c d) = a ^ 2 / c + b ^ 2 / d + (1 - a - b) ^ 2 / (1 - c - d) := by
  have := moment_group 1 hB a b c d
  norm_num at this
  exact this

/-- A normalised product of laws with two special tokens, as a law of the same form. -/
private theorem decoder_group {n B : ℕ} (hB : 0 < B) (a b : Fin n → ℝ) {S : ℝ}
    (hS : S = ∏ i, a i + ∏ i, b i + B * ∏ i, (1 - a i - b i) / B) (hS0 : S ≠ 0) :
    productDecoder (fun i => groupLaw B (a i) (b i)) = groupLaw B ((∏ i, a i) / S) ((∏ i, b i) / S) := by
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hZ : ∑ x, ∏ i, groupLaw B (a i) (b i) x = S := by
    rw [sum_group (c := ∏ i, (1 - a i - b i) / B) _ fun _ => rfl, hS]
    simp [groupLaw]
  funext y
  rw [productDecoder, hZ]
  rcases y with s | j
  · cases s <;> simp [groupLaw]
  · simp only [groupLaw, Sum.elim_inr]
    have : B * ∏ i, (1 - a i - b i) / B = S - ∏ i, a i - ∏ i, b i := by rw [hS]; ring
    rw [eq_div_iff hB', div_mul_eq_mul_div, mul_comm _ (B : ℝ), this]
    field_simp

end Group

/-- A lower bound for the moment gives a lower bound for the divergence. -/
private theorem lt_finRenyiDiv {Ω : Type*} [Fintype Ω] {α r : ℝ} (hα : 1 < α) {p q : Ω → ℝ}
    (h : Real.exp ((α - 1) * r) < finRenyiMoment α p q) : r < finRenyiDiv α p q := by
  rw [finRenyiDiv, lt_div_iff₀ (by linarith), mul_comm]
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h)).2 h

/-! ### The exact rational counterexample -/

/-- The public law of the counterexample: `1/30`, `1/30`, and `1/105` for each of the `98` other tokens. -/
noncomputable def mozoPublic : Bool ⊕ Fin 98 → ℝ := groupLaw 98 (1 / 30) (1 / 30)

/-- The four mixed laws `(A, A, B, B)` of the first collection. The law `A` is `1/20`, `1/30`, and `11/1176` for each other token.
The law `B` is `A` with the first two tokens exchanged. -/
noncomputable def mozoLeft (i : Fin 4) : Bool ⊕ Fin 98 → ℝ :=
  groupLaw 98 (![1 / 20, 1 / 20, 1 / 30, 1 / 30] i) (![1 / 30, 1 / 30, 1 / 20, 1 / 20] i)

/-- The four mixed laws `(A, B, B, B)` of the second collection. It differs from the first one only at the index `1`. -/
noncomputable def mozoRight (i : Fin 4) : Bool ⊕ Fin 98 → ℝ :=
  groupLaw 98 (![1 / 20, 1 / 30, 1 / 30, 1 / 30] i) (![1 / 30, 1 / 20, 1 / 20, 1 / 20] i)

/-- The parameter `β` of the counterexample: `2 β = log (3389/3360)`. -/
noncomputable def mozoBeta : ℝ := Real.log (3389 / 3360) / 2

private theorem exp_mozoBeta : Real.exp ((2 - 1) * (2 * mozoBeta)) = 3389 / 3360 := by
  rw [show (2 - 1) * (2 * mozoBeta) = Real.log (3389 / 3360) by rw [mozoBeta]; ring, Real.exp_log (by norm_num)]

private theorem exp_four_mozoBeta : Real.exp ((2 - 1) * (4 * mozoBeta * 2)) = (3389 / 3360) ^ 4 := by
  rw [show (2 - 1) * (4 * mozoBeta * 2) = Real.log ((3389 / 3360) ^ 4) by rw [Real.log_pow, mozoBeta]; push_cast; ring,
    Real.exp_log (by norm_num)]

/-- The two laws `A` and `B` are positive laws, and the algorithm selects them. -/
private theorem mozo_factor {a b : ℝ} (h : a = 1 / 20 ∧ b = 1 / 30 ∨ a = 1 / 30 ∧ b = 1 / 20) :
    IsLaw (groupLaw 98 a b) ∧ (∀ y, 0 < groupLaw 98 a b y) ∧
      ∀ Λ : Set ℝ, 1 ∈ Λ → IsLogitProjection Λ 2 (2 * mozoBeta) mozoPublic (groupLaw 98 a b) (groupLaw 98 a b) := by
  have ha : 0 < a := by rcases h with h | h <;> rw [h.1] <;> norm_num
  have hb : 0 < b := by rcases h with h | h <;> rw [h.2] <;> norm_num
  have hab : a + b < 1 := by rcases h with h | h <;> rw [h.1, h.2] <;> norm_num
  have h0 : ∀ y, 0 < mozoPublic y := groupLaw_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := groupLaw_pos (B := 98) (by norm_num) ha hb hab
  have l1 := isLaw_groupLaw (B := 98) (by norm_num) ha hb hab
  have m1 : finRenyiMoment 2 (groupLaw 98 a b) mozoPublic = 3389 / 3360 := by
    rw [mozoPublic, moment_group_two (by norm_num)]
    rcases h with h | h <;> rw [h.1, h.2] <;> norm_num
  have m2 : finRenyiMoment 2 mozoPublic (groupLaw 98 a b) = 4979 / 4950 := by
    rw [mozoPublic, moment_group_two (by norm_num)]
    rcases h with h | h <;> rw [h.1, h.2] <;> norm_num
  refine ⟨l1, h1, fun Λ hΛ => isLogitProjection_of_tight hΛ (by norm_num)
    (isLaw_groupLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num)) l1 h0 h1 (fun e => ?_)
    ⟨⟨fun y hy => absurd hy (h0 y).ne', ?_⟩, ⟨fun y hy => absurd hy (h1 y).ne', ?_⟩⟩ (Or.inl ?_)⟩
  · rcases h with h | h
    · have := congrFun e (Sum.inl true)
      simp [mozoPublic, groupLaw, h.1] at this
    · have := congrFun e (Sum.inl false)
      simp [mozoPublic, groupLaw, h.2] at this
  · rw [exp_mozoBeta, m1]
  · rw [exp_mozoBeta, m2]; norm_num
  · rw [exp_mozoBeta, m1]

private theorem mozoLeft_factor (i : Fin 4) :
    IsLaw (mozoLeft i) ∧ (∀ y, 0 < mozoLeft i y) ∧
      ∀ Λ : Set ℝ, 1 ∈ Λ → IsLogitProjection Λ 2 (2 * mozoBeta) mozoPublic (mozoLeft i) (mozoLeft i) := by
  refine mozo_factor ?_
  fin_cases i <;> simp

private theorem mozoRight_factor (i : Fin 4) :
    IsLaw (mozoRight i) ∧ (∀ y, 0 < mozoRight i y) ∧
      ∀ Λ : Set ℝ, 1 ∈ Λ → IsLogitProjection Λ 2 (2 * mozoBeta) mozoPublic (mozoRight i) (mozoRight i) := by
  refine mozo_factor ?_
  fin_cases i <;> simp

/-- The exact moments of order two between the two output laws. -/
theorem mozo_output_moments :
    finRenyiMoment 2 (productDecoder mozoLeft) (productDecoder mozoRight) = 6816748210087201 / 5916140126769601 ∧
    finRenyiMoment 2 (productDecoder mozoRight) (productDecoder mozoLeft) = 7725968788449801 / 6816748210087201 := by
  have e1 := decoder_group (B := 98) (by norm_num) ![1 / 20, 1 / 20, 1 / 30, 1 / 30] ![1 / 30, 1 / 30, 1 / 20, 1 / 20] rfl
    (by simp [Fin.prod_univ_four]; norm_num)
  have e2 := decoder_group (B := 98) (by norm_num) ![1 / 20, 1 / 30, 1 / 30, 1 / 30] ![1 / 30, 1 / 20, 1 / 20, 1 / 20] rfl
    (by simp [Fin.prod_univ_four]; norm_num)
  unfold mozoLeft mozoRight
  rw [e1, e2, moment_group_two (by norm_num), moment_group_two (by norm_num)]
  simp only [Fin.prod_univ_four, Matrix.cons_val]
  constructor <;> norm_num

/-- **The inequality of Theorem B.3 of arXiv 2501.19287v1 as printed fails for these parameters.** The parameters are: order
`α = 2`, `2 β = log (3389/3360)`, a vocabulary of `100` tokens, four demonstrations. All laws are positive laws. The two collections
differ only at the index `1`. Each mixed law is the law that the algorithm selects (the largest coefficient is `1`), with or without
the cap `3/2`. The divergence of order two between the two output laws is larger than `4 β α`, in both directions. -/
theorem mozo_printed_bound_fails :
    Fintype.card (Bool ⊕ Fin 98) = 100 ∧ 0 < mozoBeta ∧ IsLaw mozoPublic ∧ (∀ y, 0 < mozoPublic y) ∧
    (∀ i, IsLaw (mozoLeft i) ∧ ∀ y, 0 < mozoLeft i y) ∧ (∀ i, IsLaw (mozoRight i) ∧ ∀ y, 0 < mozoRight i y) ∧
    (∀ i, i ≠ 1 → mozoLeft i = mozoRight i) ∧
    (∀ Λ : Set ℝ, 1 ∈ Λ → ∀ i, IsLogitProjection Λ 2 (2 * mozoBeta) mozoPublic (mozoLeft i) (mozoLeft i) ∧
      IsLogitProjection Λ 2 (2 * mozoBeta) mozoPublic (mozoRight i) (mozoRight i)) ∧
    4 * mozoBeta * 2 < finRenyiDiv 2 (productDecoder mozoLeft) (productDecoder mozoRight) ∧
    4 * mozoBeta * 2 < finRenyiDiv 2 (productDecoder mozoRight) (productDecoder mozoLeft) := by
  refine ⟨by simp, div_pos (Real.log_pos (by norm_num)) two_pos,
    isLaw_groupLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    groupLaw_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun i => ⟨(mozoLeft_factor i).1, (mozoLeft_factor i).2.1⟩, fun i => ⟨(mozoRight_factor i).1, (mozoRight_factor i).2.1⟩,
    fun i hi => ?_, fun Λ hΛ i => ⟨(mozoLeft_factor i).2.2 Λ hΛ, (mozoRight_factor i).2.2 Λ hΛ⟩,
    lt_finRenyiDiv (by norm_num) ?_, lt_finRenyiDiv (by norm_num) ?_⟩
  · fin_cases i <;> simp [mozoLeft, mozoRight] at hi ⊢
  · rw [exp_four_mozoBeta, mozo_output_moments.1]; norm_num
  · rw [exp_four_mozoBeta, mozo_output_moments.2]; norm_num

/-- The guarantee of Theorem B.3 as printed (constant `4`) does not hold for `α = 2`, `β = log (3389/3360) / 2`, four demonstrations
and `100` tokens. The set `Λ` of the permitted coefficients is each set that contains `1`. -/
theorem mozo_not_productGuarantee {Λ : Set ℝ} (hΛ : (1 : ℝ) ∈ Λ) :
    ¬ ProductGuarantee Λ 2 mozoBeta 4 (Fin 4) (Bool ⊕ Fin 98) := by
  intro h
  obtain ⟨-, -, l0, h0, hl, hr, hne, hp, -, -⟩ := mozo_printed_bound_fails
  have := (h mozoPublic mozoLeft mozoRight mozoLeft mozoRight 1 l0 h0 (fun i => (hl i).1) (fun i => (hl i).2)
    (fun i => (hr i).1) (fun i => (hr i).2) hne (fun i => (hp Λ hΛ i).1) (fun i => (hp Λ hΛ i).2)).2
  rw [exp_four_mozoBeta, mozo_output_moments.1] at this
  norm_num at this

/-! ### No universal constant -/

/-- The public law of the family: `1/t`, `1/t`, and the rest divided equally between `t²` tokens. -/
noncomputable def famPublic (t : ℕ) : Bool ⊕ Fin (t ^ 2) → ℝ := groupLaw (t ^ 2) (1 / t) (1 / t)

/-- The law `A` of the family: `2/t`, `1/t`, and the rest divided equally. -/
noncomputable def famA (t : ℕ) : Bool ⊕ Fin (t ^ 2) → ℝ := groupLaw (t ^ 2) (2 / t) (1 / t)

/-- The law `B` of the family: `A` with the first two tokens exchanged. -/
noncomputable def famB (t : ℕ) : Bool ⊕ Fin (t ^ 2) → ℝ := groupLaw (t ^ 2) (1 / t) (2 / t)

/-- The parameter `β` of the family. The number `e^(2 β)` is the moment of order two of `A` against the public law. -/
noncomputable def famBeta (t : ℕ) : ℝ := Real.log (1 + 1 / t + (1 / t) ^ 2 / (1 - 2 / t)) / 2

private theorem fam_id_one {x : ℝ} (h2 : 1 - 2 * x ≠ 0) :
    (2 * x) ^ 2 / x + x ^ 2 / x + (1 - 2 * x - x) ^ 2 / (1 - 2 * x) = 1 + x + x ^ 2 / (1 - 2 * x) := by
  field_simp
  ring

private theorem fam_id_two {x : ℝ} (h0 : x ≠ 0) (h3 : 1 - 3 * x ≠ 0) :
    x ^ 2 / (2 * x) + x ^ 2 / x + (1 - x - x) ^ 2 / (1 - 3 * x) = 1 + x / 2 + x ^ 2 / (1 - 3 * x) := by
  rw [show x ^ 2 / (2 * x) = x / 2 by field_simp, show x ^ 2 / x = x by field_simp,
    show (1 - x - x) ^ 2 = (1 - 3 * x) * (1 - x) + x ^ 2 by ring, add_div, mul_div_cancel_left₀ _ h3]
  ring

private theorem fam_id_three {x : ℝ} (h2 : 1 - 2 * x ≠ 0) (h3 : 1 - 3 * x ≠ 0) :
    x ^ 2 / (1 - 3 * x) - x ^ 2 / (1 - 2 * x) = x ^ 3 / ((1 - 3 * x) * (1 - 2 * x)) := by
  rw [div_sub_div _ _ h3 h2]
  congr 1
  ring

section Family

variable {t : ℕ} (ht : 4 ≤ t)
include ht

private theorem inv_bounds : 0 < (1 : ℝ) / t ∧ (1 : ℝ) / t ≤ 1 / 4 := by
  have : (4 : ℝ) ≤ t := by exact_mod_cast ht
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) this⟩

/-- `0 < β_t ≤ 3/(4 t)`. Thus the radius tends to zero. -/
theorem famBeta_bounds : 0 < famBeta t ∧ famBeta t ≤ 3 / 4 * (1 / t) := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  rw [famBeta, show (2 : ℝ) / t = 2 * (1 / t) by ring]
  set x : ℝ := 1 / t
  have hd : 0 < 1 - 2 * x := by linarith
  have h1 : 0 < x ^ 2 / (1 - 2 * x) := by positivity
  have h2 : x ^ 2 / (1 - 2 * x) ≤ x / 2 := by rw [div_le_iff₀ hd]; nlinarith
  refine ⟨div_pos (Real.log_pos (by linarith)) two_pos, ?_⟩
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + x + x ^ 2 / (1 - 2 * x) by linarith)
  linarith

private theorem exp_famBeta : Real.exp ((2 - 1) * (2 * famBeta t)) = 1 + 1 / t + (1 / t) ^ 2 / (1 - 2 / t) := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  have hd : 0 < 1 - (2 : ℝ) / t := by rw [show (2 : ℝ) / t = 2 * (1 / t) by ring]; linarith
  rw [show (2 - 1) * (2 * famBeta t) = Real.log (1 + 1 / t + (1 / t) ^ 2 / (1 - 2 / t)) by rw [famBeta]; ring,
    Real.exp_log (by positivity)]

private theorem isLaw_famPublic : IsLaw (famPublic t) ∧ ∀ y, 0 < famPublic t y := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  exact ⟨isLaw_groupLaw (by positivity) h0 h0 (by linarith), groupLaw_pos (by positivity) h0 h0 (by linarith)⟩

/-- Both laws of the family are positive laws, and the algorithm selects them. -/
private theorem fam_factor {a b : ℝ} (h : a = 2 / t ∧ b = 1 / t ∨ a = 1 / t ∧ b = 2 / t) :
    IsLaw (groupLaw (t ^ 2) a b) ∧ (∀ y, 0 < groupLaw (t ^ 2) a b y) ∧ ∀ Λ : Set ℝ, 1 ∈ Λ →
      IsLogitProjection Λ 2 (2 * famBeta t) (famPublic t) (groupLaw (t ^ 2) a b) (groupLaw (t ^ 2) a b) := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  obtain ⟨lp, pp⟩ := isLaw_famPublic ht
  have hB : 0 < t ^ 2 := by positivity
  have hexp := exp_famBeta ht
  rw [show (2 : ℝ) / t = 2 * (1 / t) by ring] at h hexp
  have m1 : finRenyiMoment 2 (groupLaw (t ^ 2) a b) (famPublic t) = 1 + 1 / t + (1 / t) ^ 2 / (1 - 2 * (1 / t)) := by
    rw [famPublic, moment_group_two hB]
    set x : ℝ := 1 / t
    rw [show 1 - x - x = 1 - 2 * x by ring]
    have e := fam_id_one (by linarith : 1 - 2 * x ≠ 0)
    rcases h with h | h <;> rw [h.1, h.2]
    · exact e
    · rw [show 1 - x - 2 * x = 1 - 2 * x - x by ring]; linarith
  have m2 : finRenyiMoment 2 (famPublic t) (groupLaw (t ^ 2) a b) ≤ 1 + 1 / t + (1 / t) ^ 2 / (1 - 2 * (1 / t)) := by
    rw [famPublic, moment_group_two hB]
    set x : ℝ := 1 / t
    have h2 : 0 < 1 - 2 * x := by linarith
    have h3 : 0 < 1 - 3 * x := by linarith
    have e := fam_id_two h0.ne' h3.ne'
    have e' := fam_id_three h2.ne' h3.ne'
    have e'' : x ^ 3 / ((1 - 3 * x) * (1 - 2 * x)) ≤ x / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg h0.le (mul_nonneg (by linarith : 0 ≤ 1 - 4 * x) (by linarith : 0 ≤ 1 - x))]
    rcases h with h | h <;> rw [h.1, h.2]
    · rw [show 1 - 2 * x - x = 1 - 3 * x by ring]; linarith
    · rw [show 1 - x - 2 * x = 1 - 3 * x by ring]; linarith
  have ha : 0 < a := by rcases h with h | h <;> rw [h.1] <;> linarith
  have hb : 0 < b := by rcases h with h | h <;> rw [h.2] <;> linarith
  have hab : a + b < 1 := by rcases h with h | h <;> rw [h.1, h.2] <;> linarith
  have l1 := isLaw_groupLaw hB ha hb hab
  have h1 := groupLaw_pos hB ha hb hab
  refine ⟨l1, h1, fun Λ hΛ => isLogitProjection_of_tight hΛ (by norm_num) lp l1 pp h1 (fun e => ?_)
    ⟨⟨fun y hy => absurd hy (pp y).ne', ?_⟩, ⟨fun y hy => absurd hy (h1 y).ne', ?_⟩⟩ (Or.inl ?_)⟩
  · rcases h with h | h
    · have := congrFun e (Sum.inl true)
      simp only [famPublic, groupLaw, Sum.elim_inl, ite_true, h.1] at this
      linarith
    · have := congrFun e (Sum.inl false)
      simp only [famPublic, groupLaw, Sum.elim_inl, Bool.false_eq_true, ite_false, h.2] at this
      linarith
  · rw [hexp, m1]
  · rw [hexp]; exact m2
  · rw [hexp, m1]

/-- The moment of order two of the normalised product `A B` against the normalised product `A A`. With `s = (1 - 3/t)²` it is
`((5 + s)/(4 + s))²`. -/
theorem fam_output_moment :
    finRenyiMoment 2 (productDecoder ![famA t, famB t]) (productDecoder ![famA t, famA t]) =
      ((5 + (1 - 3 * (1 / t)) ^ 2) / (4 + (1 - 3 * (1 / t)) ^ 2)) ^ 2 := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hB : 0 < t ^ 2 := by positivity
  have u1 : (![famA t, famB t] : Fin 2 → _) = fun i => groupLaw (t ^ 2) ((![2 / t, 1 / t] : Fin 2 → ℝ) i) ((![1 / t, 2 / t] : Fin 2 → ℝ) i) := by
    funext i; fin_cases i <;> rfl
  have u2 : (![famA t, famA t] : Fin 2 → _) = fun i => groupLaw (t ^ 2) ((![2 / t, 2 / t] : Fin 2 → ℝ) i) ((![1 / t, 1 / t] : Fin 2 → ℝ) i) := by
    funext i; fin_cases i <;> rfl
  have s0 : 0 ≤ (1 - 3 * (1 / (t : ℝ))) ^ 2 := sq_nonneg _
  have S1 : (1 / (t : ℝ)) ^ 2 * (4 + (1 - 3 * (1 / t)) ^ 2) = ∏ i, ((![2 / t, 1 / t] : Fin 2 → ℝ) i) + ∏ i, ((![1 / t, 2 / t] : Fin 2 → ℝ) i) +
      ((t ^ 2 : ℕ) : ℝ) * ∏ i, (1 - (![2 / t, 1 / t] : Fin 2 → ℝ) i - (![1 / t, 2 / t] : Fin 2 → ℝ) i) / ((t ^ 2 : ℕ) : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val]
    push_cast
    field_simp
    ring
  have S2 : (1 / (t : ℝ)) ^ 2 * (5 + (1 - 3 * (1 / t)) ^ 2) = ∏ i, ((![2 / t, 2 / t] : Fin 2 → ℝ) i) + ∏ i, ((![1 / t, 1 / t] : Fin 2 → ℝ) i) +
      ((t ^ 2 : ℕ) : ℝ) * ∏ i, (1 - (![2 / t, 2 / t] : Fin 2 → ℝ) i - (![1 / t, 1 / t] : Fin 2 → ℝ) i) / ((t ^ 2 : ℕ) : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val]
    push_cast
    field_simp
    ring
  rw [u1, u2, decoder_group hB _ _ S1 (by positivity), decoder_group hB _ _ S2 (by positivity), moment_group_two hB]
  simp only [Fin.prod_univ_two, Matrix.cons_val]
  rw [show (2 : ℝ) / t = 2 * (1 / t) by ring]
  set x : ℝ := 1 / t
  have hs : 0 < (1 - 3 * x) ^ 2 := by
    have : 0 < 1 - 3 * x := by linarith
    positivity
  set s := (1 - 3 * x) ^ 2
  have a1 : 2 * x * x / (x ^ 2 * (4 + s)) = 2 / (4 + s) := by field_simp
  have a2 : x * (2 * x) / (x ^ 2 * (4 + s)) = 2 / (4 + s) := by field_simp
  have a3 : 2 * x * (2 * x) / (x ^ 2 * (5 + s)) = 4 / (5 + s) := by field_simp; norm_num
  have a4 : x * x / (x ^ 2 * (5 + s)) = 1 / (5 + s) := by field_simp
  have a5 : 1 - 2 / (4 + s) - 2 / (4 + s) = s / (4 + s) := by field_simp; ring
  have a6 : 1 - 4 / (5 + s) - 1 / (5 + s) = s / (5 + s) := by field_simp; ring
  rw [a1, a2, a3, a4, a5, a6]
  field_simp
  ring

/-- For each `t ≥ 4` the divergence of order two between the two output laws of the family is larger than `log (36/25)`. -/
theorem fam_output_div :
    Real.log (36 / 25) < finRenyiDiv 2 (productDecoder ![famA t, famB t]) (productDecoder ![famA t, famA t]) := by
  obtain ⟨h0, h4⟩ := inv_bounds ht
  refine lt_finRenyiDiv (by norm_num) ?_
  rw [fam_output_moment ht, show (2 - 1) * Real.log (36 / 25) = Real.log (36 / 25) by ring, Real.exp_log (by norm_num),
    show (36 : ℝ) / 25 = (6 / 5) ^ 2 by norm_num]
  have hs : (1 - 3 * (1 / (t : ℝ))) ^ 2 < 1 := by nlinarith
  have hs0 : 0 ≤ (1 - 3 * (1 / (t : ℝ))) ^ 2 := sq_nonneg _
  refine pow_lt_pow_left₀ ?_ (by norm_num) two_ne_zero
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

end Family

/-- **No universal constant.** For each constant `C` and each `η > 0` there are a number `t ≥ 4` and a parameter `0 < β < η` such that
the family on `t² + 2` tokens with two demonstrations and the order `α = 2` has these properties. All laws are positive laws. The two
collections `(A, B)` and `(A, A)` differ only at the index `1`. Each mixed law is the law that the algorithm selects for the radius
`α β`, for each set `Λ` of coefficients that contains `1`. The divergence of order two between the two output laws is larger than
`C β α`, and also larger than the fixed number `log (36/25)`. -/
theorem product_no_universal_constant (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (t : ℕ) (β : ℝ), 4 ≤ t ∧ 0 < β ∧ β < η ∧ IsLaw (famPublic t) ∧ (∀ y, 0 < famPublic t y) ∧
      (∀ p ∈ ({famA t, famB t} : Set _), IsLaw p ∧ (∀ y, 0 < p y) ∧
        ∀ Λ : Set ℝ, 1 ∈ Λ → IsLogitProjection Λ 2 (2 * β) (famPublic t) p p) ∧
      Real.log (36 / 25) < finRenyiDiv 2 (productDecoder ![famA t, famB t]) (productDecoder ![famA t, famA t]) ∧
      C * β * 2 < finRenyiDiv 2 (productDecoder ![famA t, famB t]) (productDecoder ![famA t, famA t]) := by
  have hL : 0 < Real.log (36 / 25) := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / η) (3 / 2 * |C| / Real.log (36 / 25)))
  have h1 := (le_max_left _ _).trans_lt hn
  have h2 := (le_max_right _ _).trans_lt hn
  have ht : 4 ≤ n + 4 := by omega
  obtain ⟨b0, b1⟩ := famBeta_bounds ht
  obtain ⟨x0, -⟩ := inv_bounds ht
  have hD := fam_output_div ht
  have hcast : ((n + 4 : ℕ) : ℝ) = n + 4 := by push_cast; ring
  have hpos : (0 : ℝ) < ((n + 4 : ℕ) : ℝ) := by positivity
  refine ⟨n + 4, famBeta (n + 4), ht, b0, ?_, (isLaw_famPublic ht).1, (isLaw_famPublic ht).2, ?_, hD, lt_of_le_of_lt ?_ hD⟩
  · refine b1.trans_lt ?_
    have : 1 / ((n + 4 : ℕ) : ℝ) < η := by
      rw [div_lt_iff₀ hpos, hcast]
      rw [div_lt_iff₀ hη] at h1
      nlinarith
    linarith
  · rintro p (rfl | rfl)
    · exact fam_factor ht (Or.inl ⟨rfl, rfl⟩)
    · exact fam_factor ht (Or.inr ⟨rfl, rfl⟩)
  · have h3 : 3 / 2 * |C| * (1 / ((n + 4 : ℕ) : ℝ)) ≤ Real.log (36 / 25) := by
      rw [mul_one_div, div_le_iff₀ hpos, hcast]
      rw [div_lt_iff₀ hL] at h2
      nlinarith
    calc C * famBeta (n + 4) * 2 ≤ |C| * famBeta (n + 4) * 2 := by gcongr; exact le_abs_self C
      _ ≤ |C| * (3 / 4 * (1 / ((n + 4 : ℕ) : ℝ))) * 2 := by gcongr
      _ = 3 / 2 * |C| * (1 / ((n + 4 : ℕ) : ℝ)) := by ring
      _ ≤ _ := h3

/-- The same result for the guarantee: for each constant `C` there are a vocabulary and a parameter `β > 0` (as small as we want) for
which the bound `D_2 ≤ C β α` fails for two demonstrations. -/
theorem no_productGuarantee {Λ : Set ℝ} (hΛ : (1 : ℝ) ∈ Λ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (B : ℕ) (β : ℝ), 0 < β ∧ β < η ∧ ¬ ProductGuarantee Λ 2 β C (Fin 2) (Bool ⊕ Fin B) := by
  obtain ⟨t, β, ht, b0, b1, l0, h0, hp, -, hD⟩ := product_no_universal_constant C hη
  refine ⟨t ^ 2, β, b0, b1, fun h => ?_⟩
  have hA := hp _ (Set.mem_insert _ _)
  have hB := hp _ (Set.mem_insert_of_mem _ rfl)
  have hAB : ∀ i, IsLaw ((![famA t, famB t] : Fin 2 → _) i) ∧ (∀ y, 0 < (![famA t, famB t] : Fin 2 → _) i y) ∧
      IsLogitProjection Λ 2 (2 * β) (famPublic t) ((![famA t, famB t] : Fin 2 → _) i) ((![famA t, famB t] : Fin 2 → _) i) := by
    intro i
    fin_cases i
    · exact ⟨hA.1, hA.2.1, hA.2.2 Λ hΛ⟩
    · exact ⟨hB.1, hB.2.1, hB.2.2 Λ hΛ⟩
  have hAA : ∀ i, IsLaw ((![famA t, famA t] : Fin 2 → _) i) ∧ (∀ y, 0 < (![famA t, famA t] : Fin 2 → _) i y) ∧
      IsLogitProjection Λ 2 (2 * β) (famPublic t) ((![famA t, famA t] : Fin 2 → _) i) ((![famA t, famA t] : Fin 2 → _) i) := by
    intro i
    fin_cases i <;> exact ⟨hA.1, hA.2.1, hA.2.2 Λ hΛ⟩
  have := (h (famPublic t) _ _ _ _ 1 l0 h0 (fun i => (hAB i).1) (fun i => (hAB i).2.1) (fun i => (hAA i).1)
    (fun i => (hAA i).2.1) (fun i hi => by fin_cases i <;> simp at hi ⊢) (fun i => (hAB i).2.2) (fun i => (hAA i).2.2)).2
  rw [finRenyiDiv, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hD
  have hpos : 0 < finRenyiMoment 2 (productDecoder ![famA t, famB t]) (productDecoder ![famA t, famA t]) := by
    rw [fam_output_moment ht]; positivity
  rw [Real.lt_log_iff_exp_lt hpos] at hD
  rw [show (2 - 1) * (C * β * 2) = C * β * 2 by ring] at this
  exact absurd this (not_le.2 hD)

/-! ### A counterexample at an order and a radius of the experiments of the paper -/

/-- The public law of the second counterexample: `1/100`, `1/10`, and the rest divided equally between `98` tokens. -/
noncomputable def expPublic : Bool ⊕ Fin 98 → ℝ := groupLaw 98 (1 / 100) (1 / 10)

/-- The four mixed laws of the second counterexample. The law at the index `0` has the special masses `a`, `b`. The other three
laws are equal, with the special masses `24/1000`, `3/10`. -/
noncomputable def expMixed (a b : ℝ) (i : Fin 4) : Bool ⊕ Fin 98 → ℝ :=
  groupLaw 98 (![a, 24 / 1000, 24 / 1000, 24 / 1000] i) (![b, 3 / 10, 3 / 10, 3 / 10] i)

private theorem exp_bounds : (3105 / 1000 : ℝ) ^ 13 ≤ Real.exp ((14 - 1) * (14 * 0.081)) ∧
    Real.exp ((14 - 1) * (4 * 0.081 * 14)) < 110 ^ 13 := by
  constructor
  · rw [show (14 - 1 : ℝ) * (14 * 0.081) = (13 : ℕ) * 1.134 by norm_num, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)) _
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  · rw [show (14 - 1 : ℝ) * (4 * 0.081 * 14) = (13 : ℕ) * ((4 : ℕ) * (1 + 0.134)) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_add]
    refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 0.134) (by norm_num) (by norm_num)
    calc (Real.exp 1 * Real.exp 0.134) ^ 4 ≤ (2.7182818286 * (1 / (1 - 0.134))) ^ 4 := by gcongr
      _ < 110 := by norm_num

private theorem moment_group_fourteen {B : ℕ} (hB : 0 < B) (a b c d : ℝ) :
    finRenyiMoment 14 (groupLaw B a b) (groupLaw B c d) =
      a ^ 14 / c ^ 13 + b ^ 14 / d ^ 13 + (1 - a - b) ^ 14 / (1 - c - d) ^ 13 := by
  have := moment_group 13 hB a b c d
  norm_num at this
  exact this

private theorem exp_factor {a b : ℝ}
    (h : a = 39 / 1000 ∧ b = 27 / 1000 ∨ a = 23 / 10000 ∧ b = 33 / 100 ∨ a = 24 / 1000 ∧ b = 3 / 10) :
    IsLaw (groupLaw 98 a b) ∧ (∀ y, 0 < groupLaw 98 a b y) ∧ RenyiBall 14 (14 * 0.081) (groupLaw 98 a b) expPublic := by
  have ha : 0 < a := by rcases h with h | h | h <;> rw [h.1] <;> norm_num
  have hb : 0 < b := by rcases h with h | h | h <;> rw [h.2] <;> norm_num
  have hab : a + b < 1 := by rcases h with h | h | h <;> rw [h.1, h.2] <;> norm_num
  have h0 : ∀ y, 0 < expPublic y := groupLaw_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := groupLaw_pos (B := 98) (by norm_num) ha hb hab
  refine ⟨isLaw_groupLaw (by norm_num) ha hb hab, h1, ⟨fun y hy => absurd hy (h0 y).ne', le_trans ?_ exp_bounds.1⟩,
    ⟨fun y hy => absurd hy (h1 y).ne', le_trans ?_ exp_bounds.1⟩⟩ <;>
    rw [expPublic, moment_group_fourteen (by norm_num)] <;> rcases h with h | h | h <;> rw [h.1, h.2] <;> norm_num

private theorem expMixed_factor {a b : ℝ} (h : a = 39 / 1000 ∧ b = 27 / 1000 ∨ a = 23 / 10000 ∧ b = 33 / 100) (i : Fin 4) :
    IsLaw (expMixed a b i) ∧ (∀ y, 0 < expMixed a b i y) ∧ RenyiBall 14 (14 * 0.081) (expMixed a b i) expPublic := by
  refine exp_factor ?_
  fin_cases i
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  all_goals exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private theorem exp_output_moment :
    (110 : ℝ) ^ 13 < finRenyiMoment 14 (productDecoder (expMixed (39 / 1000) (27 / 1000)))
      (productDecoder (expMixed (23 / 10000) (33 / 100))) := by
  have e1 := decoder_group (B := 98) (by norm_num) ![39 / 1000, 24 / 1000, 24 / 1000, 24 / 1000]
    ![27 / 1000, 3 / 10, 3 / 10, 3 / 10] rfl (by simp [Fin.prod_univ_four]; norm_num)
  have e2 := decoder_group (B := 98) (by norm_num) ![23 / 10000, 24 / 1000, 24 / 1000, 24 / 1000]
    ![33 / 100, 3 / 10, 3 / 10, 3 / 10] rfl (by simp [Fin.prod_univ_four]; norm_num)
  unfold expMixed
  rw [e1, e2, moment_group_fourteen (by norm_num)]
  simp only [Fin.prod_univ_four, Matrix.cons_val]
  norm_num

/-- **The inequality of Theorem B.3 as printed also fails at the order `α = 14` and `β = 0.081`** (the first SAMSum row of Table 5, with
the radius `α β = 1.134`, for one token without the subsampling), with the cap `3/2`, four demonstrations and `100` tokens. The one-shot
laws are `logitMix (2/3) p₀ p` for the laws `p` of `expMixed`. The selected coefficient is the cap and the mixed laws are `p`. This is
not a statement about the total budget of the experiments. -/
theorem mozo_not_productGuarantee_order14 :
    4 * 0.081 * 14 < finRenyiDiv 14 (productDecoder (expMixed (39 / 1000) (27 / 1000)))
      (productDecoder (expMixed (23 / 10000) (33 / 100))) ∧
    ¬ ProductGuarantee (Set.Icc 0 (3 / 2)) 14 0.081 4 (Fin 4) (Bool ⊕ Fin 98) := by
  have hm := exp_bounds.2.trans exp_output_moment
  refine ⟨lt_finRenyiDiv (by norm_num) hm, fun h => ?_⟩
  have h0 : ∀ y, 0 < expPublic y := groupLaw_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA := expMixed_factor (Or.inl ⟨rfl, rfl⟩)
  have hB := expMixed_factor (Or.inr ⟨rfl, rfl⟩)
  have := (h expPublic (fun i => logitMix (2 / 3) expPublic (expMixed (39 / 1000) (27 / 1000) i))
    (fun i => logitMix (2 / 3) expPublic (expMixed (23 / 10000) (33 / 100) i)) _ _ 0
    (isLaw_groupLaw (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h0
    (fun i => isLaw_logitMix _ h0 (hA i).2.1) (fun i => logitMix_pos _ h0 (hA i).2.1)
    (fun i => isLaw_logitMix _ h0 (hB i).2.1) (fun i => logitMix_pos _ h0 (hB i).2.1)
    (fun i hi => by fin_cases i <;> simp [expMixed] at hi ⊢)
    (fun i => isLogitProjection_capped (hA i).1 h0 (hA i).2.1 (hA i).2.2)
    (fun i => isLogitProjection_capped (hB i).1 h0 (hB i).2.1 (hB i).2.2)).2
  exact absurd this (not_le.2 hm)

/-! ### The repair: the log-oscillation of the ratio -/

section Repair

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

private theorem le_sup_ratio (p q : Ω → ℝ) (y : Ω) : Real.log (p y / q y) ≤ ⨆ x, Real.log (p x / q x) :=
  le_ciSup (f := fun x => Real.log (p x / q x)) (Set.finite_range _).bddAbove y

private theorem inf_ratio_le (p q : Ω → ℝ) (y : Ω) : ⨅ x, Real.log (p x / q x) ≤ Real.log (p y / q y) :=
  ciInf_le (f := fun x => Real.log (p x / q x)) (Set.finite_range _).bddBelow y

/-- For positive laws, `finMaxDiv p q ≤ ε` is the pointwise inequality of pure differential privacy. -/
theorem finMaxDiv_le_iff [Nonempty Ω] {ε : ℝ} {p q : Ω → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    finMaxDiv p q ≤ ε ↔ ∀ y, p y ≤ Real.exp ε * q y := by
  rw [finMaxDiv, ciSup_le_iff (Set.finite_range _).bddAbove]
  refine forall_congr' fun y => ?_
  rw [Real.log_le_iff_le_exp (div_pos (hp y) (hq y)), div_le_iff₀ (hq y)]

/-- The log-oscillation is symmetric. -/
theorem logOsc_comm [Nonempty Ω] (p q : Ω → ℝ) : logOsc p q = logOsc q p := by
  have h : ∀ p q : Ω → ℝ, logOsc p q ≤ logOsc q p := fun p q => by
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun y => Real.log (p y / q y))
    obtain ⟨z, hz⟩ := exists_eq_ciInf_of_finite (f := fun y => Real.log (p y / q y))
    have e : ∀ y, Real.log (p y / q y) = -Real.log (q y / p y) := fun y => by rw [← Real.log_inv, inv_div]
    rw [logOsc, ← hx, ← hz, e, e, logOsc]
    linarith [le_sup_ratio q p z, inf_ratio_le q p x]
  exact le_antisymm (h p q) (h q p)

theorem logOsc_nonneg [Nonempty Ω] (p q : Ω → ℝ) : 0 ≤ logOsc p q := by
  obtain ⟨y⟩ := ‹Nonempty Ω›
  rw [logOsc]
  linarith [le_sup_ratio p q y, inf_ratio_le p q y]

omit [Fintype Ω] in
theorem logOsc_self (p : Ω → ℝ) : logOsc p p = 0 := by
  have : ∀ y, Real.log (p y / p y) = 0 := fun y => by
    rcases eq_or_ne (p y) 0 with h | h <;> simp [h]
  simp [logOsc, this]

section Reweight

variable [Nonempty Ω] {w p q : Ω → ℝ}

private theorem mass_pos (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) : 0 < ∑ x, w x * p x :=
  sum_pos (fun x _ => mul_pos (hw x) (hp x)) univ_nonempty

theorem reweight_pos (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) (y : Ω) : 0 < reweight w p y :=
  div_pos (mul_pos (hw y) (hp y)) (mass_pos hw hp)

theorem isLaw_reweight (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) : IsLaw (reweight w p) := by
  refine ⟨fun y => (reweight_pos hw hp y).le, ?_⟩
  simp only [reweight]
  rw [← sum_div, div_self (mass_pos hw hp).ne']

omit [Nonempty Ω] in
theorem reweight_const_mul {c : ℝ} (hc : c ≠ 0) (w p : Ω → ℝ) : reweight (fun y => w y * c) p = reweight w p := by
  funext y
  have : ∀ x, w x * c * p x = c * (w x * p x) := fun x => by ring
  simp only [reweight, this]
  rw [← mul_sum, mul_div_mul_left _ _ hc]

omit [Nonempty Ω] in
private theorem ratio_mass (hw : ∀ y, 0 < w y) (hq : ∀ y, 0 < q y) (hp : ∀ y, 0 < p y) :
    Real.exp (⨅ x, Real.log (p x / q x)) * ∑ x, w x * q x ≤ ∑ x, w x * p x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := Real.exp_le_exp.2 (inf_ratio_le p q x)
  rw [Real.exp_log (div_pos (hp x) (hq x)), le_div_iff₀ (hq x)] at this
  nlinarith [mul_le_mul_of_nonneg_left this (hw x).le]

omit [Nonempty Ω] in
private theorem point_ratio (hq : ∀ y, 0 < q y) (hp : ∀ y, 0 < p y) (y : Ω) :
    p y ≤ Real.exp (⨆ x, Real.log (p x / q x)) * q y := by
  have := Real.exp_le_exp.2 (le_sup_ratio p q y)
  rwa [Real.exp_log (div_pos (hp y) (hq y)), div_le_iff₀ (hq y)] at this

/-- **Upper bound.** For all positive weights the two normalised laws satisfy the pure bound with the log-oscillation of `p/q`. -/
theorem reweight_le (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (y : Ω) :
    reweight w p y ≤ Real.exp (logOsc p q) * reweight w q y := by
  have h1 := point_ratio hq hp y
  have h2 := ratio_mass hw hq hp
  have hP := mass_pos hw hp
  have hQ := mass_pos hw hq
  rw [reweight, reweight, logOsc, Real.exp_sub, ← mul_div_assoc, div_le_div_iff₀ hP hQ, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  set M := Real.exp (⨆ x, Real.log (p x / q x))
  set m := Real.exp (⨅ x, Real.log (p x / q x))
  have hM : 0 < M := Real.exp_pos _
  calc w y * p y * (∑ x, w x * q x) * m = w y * p y * (m * ∑ x, w x * q x) := by ring
    _ ≤ w y * (M * q y) * ∑ x, w x * p x := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (hw y).le) h2 (by positivity) ?_
        have := hw y
        have := hq y
        positivity
    _ = _ := by ring

theorem finMaxDiv_reweight_le (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    finMaxDiv (reweight w p) (reweight w q) ≤ logOsc p q :=
  (finMaxDiv_le_iff (reweight_pos hw hp) (reweight_pos hw hq)).2 (reweight_le hw hp hq)

private theorem reweight_ratio (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (y : Ω) :
    reweight w p y / reweight w q y = p y / q y * ((∑ x, w x * q x) / ∑ x, w x * p x) := by
  have hP := mass_pos hw hp
  have hQ := mass_pos hw hq
  have := hw y
  have := hq y
  rw [reweight, reweight]
  field_simp

/-- **The bound is not attained** when the ratio `p/q` is not constant: for all positive weights the inequality is strict. -/
theorem finMaxDiv_reweight_lt (hw : ∀ y, 0 < w y) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (hne : ∃ x y, p x / q x ≠ p y / q y) : finMaxDiv (reweight w p) (reweight w q) < logOsc p q := by
  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun y => Real.log (reweight w p y / reweight w q y))
  set m := ⨅ x, Real.log (p x / q x) with hm
  have hP := mass_pos hw hp
  have hQ := mass_pos hw hq
  -- at some token the ratio is larger than its minimum
  have hex : ∃ z, m < Real.log (p z / q z) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, z, hxz⟩ := hne
    have e : ∀ z, Real.log (p z / q z) = m := fun z => le_antisymm (hcon z) (inf_ratio_le p q z)
    exact hxz (Real.log_injOn_pos (div_pos (hp x) (hq x)) (div_pos (hp z) (hq z)) ((e x).trans (e z).symm))
  obtain ⟨z, hz⟩ := hex
  have hlt : Real.exp m * ∑ x, w x * q x < ∑ x, w x * p x := by
    rw [mul_sum]
    refine sum_lt_sum (fun x _ => ?_) ⟨z, mem_univ _, ?_⟩
    · have := Real.exp_le_exp.2 (inf_ratio_le p q x)
      rw [Real.exp_log (div_pos (hp x) (hq x)), le_div_iff₀ (hq x)] at this
      nlinarith [mul_le_mul_of_nonneg_left this (hw x).le]
    · have := Real.exp_lt_exp.2 hz
      rw [Real.exp_log (div_pos (hp z) (hq z)), lt_div_iff₀ (hq z)] at this
      nlinarith [mul_lt_mul_of_pos_left this (hw z)]
  have hr : Real.log ((∑ x, w x * q x) / ∑ x, w x * p x) < -m := by
    rw [Real.log_lt_iff_lt_exp (div_pos hQ hP), div_lt_iff₀ hP, Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  rw [finMaxDiv, ← hy, reweight_ratio hw hp hq, Real.log_mul (div_pos (hp y) (hq y)).ne' (div_pos hQ hP).ne', logOsc, ← hm]
  linarith [le_sup_ratio p q y]

/-- **The sharp value.** The log-oscillation of `p/q` is the least upper bound of the divergence of infinite order between the two
normalised laws, over all positive weight laws `w`. When `p/q` is not constant, it is not attained (`finMaxDiv_reweight_lt`). -/
theorem isLUB_finMaxDiv_reweight (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) :
    IsLUB {d | ∃ w : Ω → ℝ, IsLaw w ∧ (∀ y, 0 < w y) ∧ d = finMaxDiv (reweight w p) (reweight w q)} (logOsc p q) := by
  classical
  refine ⟨?_, fun b hb => ?_⟩
  · rintro d ⟨w, -, hw, rfl⟩
    exact finMaxDiv_reweight_le hw hp hq
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun y => Real.log (p y / q y))
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun y => Real.log (p y / q y))
  -- weights that put almost all the mass of the second law on a token with the minimal ratio
  let v : ℝ → Ω → ℝ := fun η x => if x = j then 1 else η
  have hvc : ∀ x, Continuous fun η => v η x := fun x => by
    by_cases h : x = j <;> simp only [v, h, ite_true, ite_false] <;> fun_prop
  have hv0 : ∀ f : Ω → ℝ, ∑ x, v 0 x * f x = f j := fun f => by simp [v]
  have hrj : 0 < p j / q j := div_pos (hp j) (hq j)
  have hri : 0 < p i / q i := div_pos (hp i) (hq i)
  let g : ℝ → ℝ := fun η => Real.log (p i / q i * ((∑ x, v η x * 1) / ∑ x, v η x * (p x / q x)))
  have hg0 : g 0 = logOsc p q := by
    simp only [g]
    rw [hv0 fun _ => 1, hv0 fun x => p x / q x, Real.log_mul hri.ne' (one_div_pos.2 hrj).ne', one_div, Real.log_inv, logOsc,
      ← hi, ← hj]
    ring
  have hgc : ContinuousAt g 0 := by
    have c1 : Continuous fun η => ∑ x, v η x * 1 := continuous_finsetSum _ fun x _ => (hvc x).mul continuous_const
    have c2 : Continuous fun η => ∑ x, v η x * (p x / q x) :=
      continuous_finsetSum _ fun x _ => (hvc x).mul continuous_const
    refine ContinuousAt.log (continuousAt_const.mul (c1.continuousAt.div c2.continuousAt ?_)) ?_
    · rw [hv0 fun x => p x / q x]; exact hrj.ne'
    · rw [hv0 fun _ => 1, hv0 fun x => p x / q x]; exact (mul_pos hri (one_div_pos.2 hrj)).ne'
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (logOsc p q)) := by
    rw [← hg0]; exact hgc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hvpos : ∀ x, 0 < v η x := fun x => by
    by_cases h : x = j
    · simp [v, h]
    · simpa [v, h] using hη
  set w₀ : Ω → ℝ := fun x => v η x / q x with hw₀
  have hw₀pos : ∀ x, 0 < w₀ x := fun x => div_pos (hvpos x) (hq x)
  have hs : 0 < ∑ x, w₀ x := sum_pos (fun x _ => hw₀pos x) univ_nonempty
  have hc : (∑ x, w₀ x)⁻¹ ≠ 0 := (inv_pos.2 hs).ne'
  have hmem := hb ⟨fun x => w₀ x * (∑ x, w₀ x)⁻¹, ⟨fun x => (mul_pos (hw₀pos x) (inv_pos.2 hs)).le, by
    rw [← sum_mul, mul_inv_cancel₀ hs.ne']⟩, fun x => mul_pos (hw₀pos x) (inv_pos.2 hs), rfl⟩
  rw [reweight_const_mul hc, reweight_const_mul hc] at hmem
  refine le_trans ?_ hmem
  have := le_sup_ratio (reweight w₀ p) (reweight w₀ q) i
  rw [reweight_ratio hw₀pos hp hq] at this
  refine le_trans (le_of_eq ?_) this
  have e1 : ∀ x, w₀ x * q x = v η x * 1 := fun x => by
    rw [hw₀, mul_one]; exact div_mul_cancel₀ _ (hq x).ne'
  have e2 : ∀ x, w₀ x * p x = v η x * (p x / q x) := fun x => by
    simp only [hw₀]; ring
  simp only [g, e1, e2]

end Reweight

/-- A pure bound gives the Rényi bound of each order `α > 1`. -/
theorem finRenyiLE_of_pure {α ε : ℝ} (hα : 1 < α) {p q : Ω → ℝ} (lp : IsLaw p) (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y)
    (h : ∀ y, p y ≤ Real.exp ε * q y) : FinRenyiLE α ε p q := by
  refine ⟨fun y hy => absurd hy (hq y).ne', ?_⟩
  calc finRenyiMoment α p q ≤ ∑ y, p y * Real.exp ((α - 1) * ε) := by
        refine sum_le_sum fun y _ => ?_
        have e : p y ^ α * q y ^ (1 - α) = p y * (p y / q y) ^ (α - 1) := by
          rw [Real.div_rpow (hp y).le (hq y).le, show (1 : ℝ) - α = -(α - 1) by ring, Real.rpow_neg (hq y).le,
            Real.rpow_sub_one (hp y).ne']
          have := hp y
          field_simp
        rw [e, mul_comm (α - 1), Real.exp_mul]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos (hp y) (hq y)).le ?_ (by linarith)) (hp y).le
        rw [div_le_iff₀ (hq y)]
        exact h y
    _ = _ := by rw [← sum_mul, lp.2, one_mul]

/-- The decoder is the law of one factor after multiplication by the product of the other factors, and normalisation. -/
theorem productDecoder_eq_reweight [DecidableEq ι] (u : ι → Ω → ℝ) (j : ι) :
    productDecoder u = reweight (fun y => ∏ i ∈ univ.erase j, u i y) (u j) := by
  have : ∀ x, ∏ i, u i x = (∏ i ∈ univ.erase j, u i x) * u j x := fun x =>
    (prod_erase_mul _ (fun i => u i x) (mem_univ j)).symm
  funext y
  simp only [productDecoder, reweight, this]

theorem isLaw_productDecoder [Nonempty Ω] {u : ι → Ω → ℝ} (hu : ∀ i y, 0 < u i y) :
    IsLaw (productDecoder u) ∧ ∀ y, 0 < productDecoder u y := by
  have h : ∀ y, 0 < ∏ i, u i y := fun y => prod_pos fun i _ => hu i y
  have hZ : 0 < ∑ x, ∏ i, u i x := sum_pos (fun x _ => h x) univ_nonempty
  refine ⟨⟨fun y => (div_pos (h y) hZ).le, ?_⟩, fun y => div_pos (h y) hZ⟩
  simp only [productDecoder]
  rw [← sum_div, div_self hZ.ne']

/-- **The repair for the decoder.** Let two families of positive laws differ only at the index `j`. Then the two decoders satisfy the
pure bound with the parameter `logOsc (u j) (u' j)`, and the Rényi bound with the same parameter at each order `α > 1`. The bound does
not depend on the number of the factors. `logOsc_comm` and the exchange of `u` and `u'` give the other direction. -/
theorem productDecoder_logOsc_bound [Nonempty Ω] {u u' : ι → Ω → ℝ} (hu : ∀ i y, 0 < u i y) (hu' : ∀ i y, 0 < u' i y)
    {j : ι} (h : ∀ i, i ≠ j → u i = u' i) :
    (∀ y, productDecoder u y ≤ Real.exp (logOsc (u j) (u' j)) * productDecoder u' y) ∧
      ∀ α : ℝ, 1 < α → FinRenyiLE α (logOsc (u j) (u' j)) (productDecoder u) (productDecoder u') := by
  classical
  have hpure : ∀ y, productDecoder u y ≤ Real.exp (logOsc (u j) (u' j)) * productDecoder u' y := by
    have e : (fun y => ∏ i ∈ univ.erase j, u' i y) = fun y => ∏ i ∈ univ.erase j, u i y :=
      funext fun y => prod_congr rfl fun i hi => by rw [h i (ne_of_mem_erase hi)]
    rw [productDecoder_eq_reweight u j, productDecoder_eq_reweight u' j, e]
    exact reweight_le (fun y => prod_pos fun i _ => hu i y) (hu j) (hu' j)
  exact ⟨hpure, fun α hα => finRenyiLE_of_pure hα (isLaw_productDecoder hu).1 (isLaw_productDecoder hu).2
    (isLaw_productDecoder hu').2 hpure⟩

/-- **The bound is sharp for the divergence of infinite order.** Fix two positive laws `p`, `q` and two different indices `j`, `k` (thus at least two
demonstrations). The least upper bound of the divergence of infinite order between the decoders, when the law at `j` changes from `p`
to `q` and the other factors are arbitrary positive laws, is `logOsc p q`. It is not attained when `p/q` is not constant
(`productDecoder_logOsc_lt`). -/
theorem isLUB_productDecoder [DecidableEq ι] [Nonempty Ω] {p q : Ω → ℝ} (lp : IsLaw p) (hp : ∀ y, 0 < p y)
    (hq : ∀ y, 0 < q y) {j k : ι} (hjk : k ≠ j) :
    IsLUB {d | ∃ u : ι → Ω → ℝ, (∀ i, IsLaw (u i)) ∧ (∀ i y, 0 < u i y) ∧ u j = p ∧
      d = finMaxDiv (productDecoder u) (productDecoder (Function.update u j q))} (logOsc p q) := by
  have hdec : ∀ u : ι → Ω → ℝ, u j = p → productDecoder u = reweight (fun y => ∏ i ∈ univ.erase j, u i y) p ∧
      productDecoder (Function.update u j q) = reweight (fun y => ∏ i ∈ univ.erase j, u i y) q := by
    intro u hj
    have e : (fun y => ∏ i ∈ univ.erase j, Function.update u j q i y) = fun y => ∏ i ∈ univ.erase j, u i y :=
      funext fun y => prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    exact ⟨by rw [productDecoder_eq_reweight u j, hj],
      by rw [productDecoder_eq_reweight _ j, e, Function.update_self]⟩
  refine ⟨?_, fun b hb => (isLUB_finMaxDiv_reweight hp hq).2 ?_⟩
  · rintro d ⟨u, -, hu, hj, rfl⟩
    rw [(hdec u hj).1, (hdec u hj).2]
    exact finMaxDiv_reweight_le (fun y => prod_pos fun i _ => hu i y) hp hq
  · rintro d ⟨w, lw, hw, rfl⟩
    -- the factor `k` is `w`, the factor `j` is `p`, and the other factors are uniform
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    set c : ℝ := (Fintype.card Ω : ℝ)⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 hN
    set u : ι → Ω → ℝ := fun i => if i = j then p else if i = k then w else fun _ => c with hu
    have hj : u j = p := by simp [hu]
    have hcases : ∀ P : (Ω → ℝ) → Prop, P p → P w → P (fun _ => c) → ∀ i, P (u i) := by
      intro P h1 h2 h3 i
      simp only [hu]
      split_ifs <;> assumption
    refine hb ⟨u, hcases _ lp lw ⟨fun _ => hc0.le, by simp [hc]⟩, hcases (fun f => ∀ y, 0 < f y) hp hw fun _ => hc0, hj, ?_⟩
    have e : (fun y => ∏ i ∈ univ.erase j, u i y) = fun y => w y * ∏ _i ∈ (univ.erase j).erase k, c := by
      funext y
      rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hjk, mem_univ k⟩)]
      congr 1
      · simp [hu, hjk]
      · refine prod_congr rfl fun i hi => ?_
        have h1 := ne_of_mem_erase hi
        have h2 := ne_of_mem_erase (mem_of_mem_erase hi)
        simp [hu, h1, h2]
    have hne : ∏ _i ∈ (univ.erase j).erase k, c ≠ 0 := (prod_pos fun _ _ => hc0).ne'
    rw [(hdec u hj).1, (hdec u hj).2, e, reweight_const_mul hne, reweight_const_mul hne]

/-- When the ratio of the two laws at the index `j` is not constant, the bound with the log-oscillation is strict for each choice of
the other positive factors. -/
theorem productDecoder_logOsc_lt [Nonempty Ω] {u u' : ι → Ω → ℝ} (hu : ∀ i y, 0 < u i y) (hu' : ∀ i y, 0 < u' i y)
    {j : ι} (h : ∀ i, i ≠ j → u i = u' i) (hne : ∃ x y, u j x / u' j x ≠ u j y / u' j y) :
    finMaxDiv (productDecoder u) (productDecoder u') < logOsc (u j) (u' j) := by
  classical
  have e : (fun y => ∏ i ∈ univ.erase j, u' i y) = fun y => ∏ i ∈ univ.erase j, u i y :=
    funext fun y => prod_congr rfl fun i hi => by rw [h i (ne_of_mem_erase hi)]
  rw [productDecoder_eq_reweight u j, productDecoder_eq_reweight u' j, e]
  exact finMaxDiv_reweight_lt (fun y => prod_pos fun i _ => hu i y) (hu j) (hu' j) hne

omit [Fintype Ω] in
/-- If the log-ratios of two laws to the public law have an absolute value of at most `r`, the log-oscillation is at most `4 r`. -/
theorem logOsc_le_four_mul [Nonempty Ω] {r : ℝ} {p₀ p q : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) (hp : ∀ y, 0 < p y)
    (hq : ∀ y, 0 < q y) (h1 : ∀ y, |Real.log (p y / p₀ y)| ≤ r) (h2 : ∀ y, |Real.log (q y / p₀ y)| ≤ r) :
    logOsc p q ≤ 4 * r := by
  have e : ∀ y, Real.log (p y / q y) = Real.log (p y / p₀ y) - Real.log (q y / p₀ y) := fun y => by
    rw [Real.log_div (hp y).ne' (hq y).ne', Real.log_div (hp y).ne' (h0 y).ne', Real.log_div (hq y).ne' (h0 y).ne']
    ring
  have hs : ⨆ y, Real.log (p y / q y) ≤ 2 * r := ciSup_le fun y => by
    rw [e]; linarith [(abs_le.1 (h1 y)).2, (abs_le.1 (h2 y)).1]
  have hi : -(2 * r) ≤ ⨅ y, Real.log (p y / q y) := le_ciInf fun y => by
    rw [e]; linarith [(abs_le.1 (h1 y)).1, (abs_le.1 (h2 y)).2]
  rw [logOsc]
  linarith

/-- **A sufficient condition with the printed right-hand side.** Replace the constraint at one order by the uniform constraint
`|log (u_i / p₀)| ≤ α₀ β` for the two laws at the index that changes. Then each token satisfies the pure bound with the parameter
`4 β α₀`, and thus `D_α ≤ 4 β α₀` at each order `α > 1`. For `α = α₀` this is the printed right-hand side. -/
theorem productDecoder_repair [Nonempty Ω] {α₀ β : ℝ} {p₀ : Ω → ℝ} (h0 : ∀ y, 0 < p₀ y) {u u' : ι → Ω → ℝ}
    (hu : ∀ i y, 0 < u i y) (hu' : ∀ i y, 0 < u' i y) {j : ι} (h : ∀ i, i ≠ j → u i = u' i)
    (h1 : ∀ y, |Real.log (u j y / p₀ y)| ≤ α₀ * β) (h2 : ∀ y, |Real.log (u' j y / p₀ y)| ≤ α₀ * β) :
    (∀ y, productDecoder u y ≤ Real.exp (4 * β * α₀) * productDecoder u' y) ∧
      ∀ α : ℝ, 1 < α → FinRenyiLE α (4 * β * α₀) (productDecoder u) (productDecoder u') := by
  have hosc : logOsc (u j) (u' j) ≤ 4 * β * α₀ := (logOsc_le_four_mul h0 (hu j) (hu' j) h1 h2).trans_eq (by ring)
  obtain ⟨a, b⟩ := productDecoder_logOsc_bound hu hu' h
  exact ⟨fun y => (a y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hosc) ((isLaw_productDecoder hu').2 y).le),
    fun α hα => (b α hα).mono hα hosc⟩

end Repair

end DPLean
