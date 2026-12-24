import DPLean.Renyi.Basic
import DPLean.Sampling.PrivateSampler

/-!
# Private prediction by mixing: a Rényi ball at one order is not sufficient

## The setting

An ensemble has `N` language models. Each model is fine-tuned on a disjoint part of the private data. For one position the models
give next-token laws `p_1, …, p_N`, and a public model gives a law `R`. The mechanism PMixED projects each `p_i` towards `R`: it
takes the mixture `U_i = l p_i + (1 - l) R` with the largest `l ∈ [0, 1]` for which the Rényi divergence of **one** order `α`
between `U_i` and `R` is at most `α β`, in both directions (Equation (5) of the paper, `IsFixedOrderProjection`). It samples a token
from the mean of the `U_i` (`ensembleMean univ`). The neighbour is the ensemble without one model: the mean of the other `N - 1`
laws (`ensembleMean (univ.erase j)`). Theorem 5.1 of the paper is the case without subsampling of the models. For `N > 1` it states
that one token satisfies `D_α ≤ ε` when `β` satisfies Equation (6) (`pmixedMaxBeta`). In moment form the asserted bound is
`(N - 1 + e^(4 (α-1) α β)) / N` (`pmixedMomentBound`).

The laws are functions on a finite type. `renyiLE_finMeasure_iff` shows that the divergence condition here is the condition
`RenyiLE` of the library.

## The results

* `pmixed_printed_bound_fails`: the inequality of Theorem 5.1 as printed fails for these parameters (case without subsampling):
  `α = 2`, `N = 2`, `e^(2 β) = 2`, `e^ε = 17/2`, first-token probabilities `1/100` (public), `1/10` and `1/10000` (private). All four
  projection inequalities hold. The forward moment of order two (the full ensemble against the ensemble without model zero) is
  `115333/4444`, and the printed bound is `17/2`.
* `pmixed_fixed_order_triangle_fails`: the same numbers contradict Lemma 4.1 of the paper at the fixed order `2`. The moment is
  `112000/1111`, and the claimed bound is `16`.
* `pmixed_unbounded`: for each finite order `α > 1`, each radius `r > 0`, each `N ≥ 2` and each `B` there are laws on two tokens in
  the ball for which the forward moment and the forward divergence of order `α` between the two outputs (full ensemble against the
  smaller ensemble) are larger than `B`. The same laws also
  work for the replacement of one private law. `fixed_order_triangle_unbounded` is the statement for the triangle-type step alone.
* `pmixed_two_order_moment_bound`, `pmixed_two_order_rdp`: a repair. If `D_(2α-1)(U_i ‖ R) ≤ (2α-1) β` and
  `D_(2α)(R ‖ U_i) ≤ 2 α β` for each `i`, then the printed bound is valid for the order `α`, in both directions.

## The proof

The step that fails is the triangle-type step (Equation (8) of the paper): from the two inequalities at the order `α` around `R`
it concludes `D_α(U_i ‖ Q) ≤ 4 α β`. This implication fails at one fixed order. The concentrated-privacy consequence of the cited
lemma (Steinke, arXiv 2210.00597, Lemma 33, item 7) has hypotheses for all orders larger than one; its general inequality gives the
repair with the orders `2α - 1` and `2α`. For the general counterexample the first token has the probability `η` under `R`,
`a η^((α-1)/α)` under one private law and `b η^(α/(α-1))` under the other private laws. The four moments stay bounded when `η → 0`,
but the moment between the outputs is at least a constant times `1/η`. For the repair, Hölder's inequality gives the triangle-type
inequality with the orders `2α - 1` and `2α` (`finRenyiMoment_triangle`). Convexity gives the two conditions for the mean of the
other models, and the bound for the mixture `(1 - 1/N) Q + (1/N) U_j`.

## Limits

* The counterexample is for the case without subsampling (`q = 1`). The default configuration of the paper (Poisson subsampling of
  the models) is NOT refuted. The referee report has a separate proof for the ideal mechanism of Table 1: `80` models against `79`,
  order `3`, fresh Poisson sampling with probability `0.03`, radii that depend on the size, exact projection, release of the tokens
  only. That proof is not in this file. The general result with subsampling is open here.
* The counterexample is a worst-case choice of the distributions. It is not an attack on a trained model.
* The convexity step of the published proof stays valid. Symmetric concentrated-privacy bounds at all orders larger than one also
  justify the triangle-type step for the mechanism without subsampling.
* `pmixed_unbounded` is about a guarantee that is uniform over the public law. The public law depends on `B`.
* In the counterexamples both ensembles use the same radius. If the smaller ensemble uses a different positive radius, apply
  `pmixed_unbounded` with the smaller of the two radii and `RenyiBall.mono`.
* The case `N = 1`, where the smaller ensemble is empty and the paper uses the public law, is not in this file.

## Earlier work

* PMixED: Flemings, Razaviyayn, Annavaram, arXiv 2403.15638 (v3, April 2024), NAACL 2024, pages 4390–4404.
* The triangle-type lemma: Steinke, arXiv 2210.00597 (October 2022), Lemma 33, item 7.
* The inequality with two higher orders: Mironov, arXiv 1702.07476 (February 2017), Proposition 11.

The counterexamples and the repair come from the referee report `reviews/codex_scan6_pred_check.md` (Part A, PMixED). In the sources
that it examined, the report found no earlier public report of this counterexample and no correction of the fixed-order argument.
Its citation search was not complete.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace DPLean

/-! ### Definitions -/

section Defs

variable {Ω ι : Type*} [Fintype Ω]

/-- The Rényi moment `∑ p^α q^(1 - α)` of `p` against `q` on a finite type. It is the exponential of `(α - 1) D_α(p ‖ q)` when
`q` is positive at each point where `p` is positive. (Lean sets `0 ^ (1 - α) = 0` for `α > 1`, so `FinRenyiLE` checks the support
separately.) -/
noncomputable def finRenyiMoment (α : ℝ) (p q : Ω → ℝ) : ℝ := ∑ x, p x ^ α * q x ^ (1 - α)

/-- The Rényi divergence `D_α(p ‖ q) = log (∑ p^α q^(1 - α)) / (α - 1)`, for laws with `q > 0`. -/
noncomputable def finRenyiDiv (α : ℝ) (p q : Ω → ℝ) : ℝ := Real.log (finRenyiMoment α p q) / (α - 1)

/-- `D_α(p ‖ q) ≤ r` on a finite type: `p` vanishes where `q` vanishes, and the moment is at most `e^((α - 1) r)`. This is the
form of `RenyiLE` for finite types (`renyiLE_finMeasure_iff`). -/
def FinRenyiLE (α r : ℝ) (p q : Ω → ℝ) : Prop :=
  (∀ x, q x = 0 → p x = 0) ∧ finRenyiMoment α p q ≤ Real.exp ((α - 1) * r)

/-- The constraint of Equation (5) of the PMixED paper: the Rényi divergence of the one order `α` is at most `r`, in both
directions. The paper uses `r = α β`. -/
def RenyiBall (α r : ℝ) (p R : Ω → ℝ) : Prop := FinRenyiLE α r p R ∧ FinRenyiLE α r R p

/-- `U` is the projection of the private law `p` towards the public law `R` in Equation (5) of the paper: `U = l p + (1 - l) R`
for the largest `l ∈ [0, 1]` for which this mixture satisfies the constraint `RenyiBall α r`. -/
def IsFixedOrderProjection (α r : ℝ) (R p U : Ω → ℝ) : Prop :=
  ∃ l : ℝ, IsGreatest {l | l ∈ Set.Icc (0 : ℝ) 1 ∧ RenyiBall α r (fun x => l * p x + (1 - l) * R x) R} l ∧
    U = fun x => l * p x + (1 - l) * R x

omit [Fintype Ω] in
/-- The mean of the laws `u i` for the models `i ∈ S`. This is the law of the token that the ensemble `S` releases (no subsampling
of the models, `S` not empty). The full ensemble is `S = univ`. The ensemble after the removal of the model `j` is
`S = univ.erase j`: the sum has one term less and the divisor is `N - 1`. -/
noncomputable def ensembleMean (S : Finset ι) (u : ι → Ω → ℝ) (x : Ω) : ℝ := (∑ i ∈ S, u i x) / S.card

/-- The law on two tokens that gives the probability `x` to the token `true`. -/
def binaryLaw (x : ℝ) : Bool → ℝ := fun b => if b then x else 1 - x

/-- The largest `β` that Equation (6) of the paper permits for `N > 1` models and the budget `ε` for each token. -/
noncomputable def pmixedMaxBeta (N α ε : ℝ) : ℝ :=
  Real.log (N * Real.exp ((α - 1) * ε) + 1 - N) / (4 * (α - 1) * α)

/-- The upper bound for the moment of order `α` that the proof of Theorem 5.1 of the paper asserts, as a function of `β`. -/
noncomputable def pmixedMomentBound (N α β : ℝ) : ℝ := (N - 1 + Real.exp (4 * (α - 1) * α * β)) / N

end Defs

/-! ### Basic facts -/

section Basic

variable {Ω ι : Type*} [Fintype Ω]

theorem finRenyiMoment_self (α : ℝ) {p : Ω → ℝ} (hp : IsLaw p) : finRenyiMoment α p p = 1 := by
  rw [← hp.2]
  refine sum_congr rfl fun x _ => ?_
  rcases (hp.1 x).eq_or_lt with h | h
  · rw [← h]
    rcases eq_or_ne α 0 with rfl | h0
    · simp
    · simp [Real.zero_rpow h0]
  · rw [← Real.rpow_add h]; simp

/-- For positive laws the condition `FinRenyiLE` is the inequality `D_α(p ‖ q) ≤ r`. -/
theorem finRenyiLE_iff_div {α : ℝ} (hα : 1 < α) (r : ℝ) [Nonempty Ω] {p q : Ω → ℝ} (hp : ∀ x, 0 < p x)
    (hq : ∀ x, 0 < q x) : FinRenyiLE α r p q ↔ finRenyiDiv α p q ≤ r := by
  have hM : 0 < finRenyiMoment α p q :=
    sum_pos (fun x _ => mul_pos (Real.rpow_pos_of_pos (hp x) _) (Real.rpow_pos_of_pos (hq x) _))
      univ_nonempty
  rw [FinRenyiLE, finRenyiDiv, div_le_iff₀ (by linarith), Real.log_le_iff_le_exp hM, mul_comm r]
  exact ⟨fun h => h.2, fun h => ⟨fun x hx => absurd hx (hq x).ne', h⟩⟩

theorem FinRenyiLE.mono {α r r' : ℝ} (hα : 1 < α) (h : r ≤ r') {p q : Ω → ℝ} (hpq : FinRenyiLE α r p q) :
    FinRenyiLE α r' p q :=
  ⟨hpq.1, hpq.2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (by linarith)))⟩

/-- A ball with a larger radius is larger. -/
theorem RenyiBall.mono {α r r' : ℝ} (hα : 1 < α) (h : r ≤ r') {p q : Ω → ℝ} (hpq : RenyiBall α r p q) :
    RenyiBall α r' p q := ⟨hpq.1.mono hα h, hpq.2.mono hα h⟩

/-- A private law that satisfies the constraint is its own projection (the weight is `1`). -/
theorem RenyiBall.isFixedOrderProjection {α r : ℝ} {p R : Ω → ℝ} (h : RenyiBall α r p R) :
    IsFixedOrderProjection α r R p p :=
  ⟨1, ⟨⟨by simp, by simpa using h⟩, fun _ hl => hl.1.2⟩, by simp⟩

/-- The projection is unique. Thus the two output laws of the mechanism are determined by the private laws and the public law. -/
theorem IsFixedOrderProjection.unique {α r : ℝ} {R p U U' : Ω → ℝ} (h : IsFixedOrderProjection α r R p U)
    (h' : IsFixedOrderProjection α r R p U') : U = U' := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  rw [hl.unique hl']

/-- The measure on a finite type with the weights `p`. -/
noncomputable def finMeasure [MeasurableSpace Ω] (p : Ω → ℝ) : Measure Ω :=
  Measure.count.withDensity fun x => ENNReal.ofReal (p x)

/-- `FinRenyiLE` is the condition `RenyiLE` of the library for the measures with the weights `p` and `q`. -/
theorem renyiLE_finMeasure_iff [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {α : ℝ} (hα : 1 < α) (r : ℝ)
    {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    RenyiLE α r (finMeasure p) (finMeasure q) ↔ FinRenyiLE α r p q := by
  have hm : ∀ f : Ω → ℝ≥0∞, Measurable f := fun f => measurable_of_finite f
  have hs : ∀ (p : Ω → ℝ) x, finMeasure p {x} = ENNReal.ofReal (p x) := fun p x => by
    rw [finMeasure, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]
    simp
  have hac : finMeasure p ≪ finMeasure q ↔ ∀ x, q x = 0 → p x = 0 := by
    constructor
    · intro h x hx
      have := h (show finMeasure q {x} = 0 by rw [hs, hx, ENNReal.ofReal_zero])
      rw [hs, ENNReal.ofReal_eq_zero] at this
      exact le_antisymm this (hp x)
    · intro h s hs0
      rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff s.toFinite.countable] at hs0 ⊢
      intro x hx
      have := hs0 x hx
      rw [hs, ENNReal.ofReal_eq_zero] at this
      rw [hs, h x (le_antisymm this (hq x)), ENNReal.ofReal_zero]
  refine and_congr_right_iff.2 (fun h => ?_) |>.trans (and_congr_left' hac)
  have h0 := hac.1 h
  have hfin : ∀ p : Ω → ℝ, IsFiniteMeasure (finMeasure p) := fun p => by
    refine ⟨?_⟩
    rw [finMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype]
    simp [ENNReal.sum_lt_top]
  have := hfin p
  have := hfin q
  have hden : finMeasure p = (finMeasure q).withDensity fun x => ENNReal.ofReal (p x / q x) := by
    rw [finMeasure, finMeasure, ← withDensity_mul _ (hm _) (hm _)]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hq x)]
    rcases eq_or_ne (q x) 0 with hx | hx
    · simp [hx, h0 x hx]
    · rw [mul_div_cancel₀ _ hx]
  have hrn : (finMeasure p).rnDeriv (finMeasure q) =ᵐ[finMeasure q] fun x => ENNReal.ofReal (p x / q x) := by
    conv_lhs => rw [hden]
    exact Measure.rnDeriv_withDensity _ (hm _)
  have hint : ∫⁻ x, (finMeasure p).rnDeriv (finMeasure q) x ^ α ∂(finMeasure q) =
      ENNReal.ofReal (finRenyiMoment α p q) := by
    have hrn' : ∀ᵐ x ∂(finMeasure q), (finMeasure p).rnDeriv (finMeasure q) x ^ α = ENNReal.ofReal (p x / q x) ^ α :=
      hrn.mono fun x hx => by rw [hx]
    rw [lintegral_congr_ae hrn', lintegral_fintype, finRenyiMoment,
      ENNReal.ofReal_sum_of_nonneg fun x _ =>
        mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)]
    refine sum_congr rfl fun x _ => ?_
    rw [hs, ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hp x) (hq x)) (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hp x) (hq x)) _)]
    congr 1
    rcases (hq x).eq_or_lt with hx | hx
    · rw [← hx, h0 x hx.symm, Real.zero_rpow (by linarith)]; simp
    · rw [Real.div_rpow (hp x) hx.le, Real.rpow_sub hx, Real.rpow_one]; field_simp
  rw [hint, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]

theorem binaryLaw_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (b : Bool) : 0 < binaryLaw x b := by
  cases b <;> simp [binaryLaw, h0, h1]

theorem isLaw_binaryLaw {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : IsLaw (binaryLaw x) :=
  ⟨fun b => by cases b <;> simp [binaryLaw, h0, h1], by simp [binaryLaw]⟩

theorem finRenyiMoment_binaryLaw (α x y : ℝ) : finRenyiMoment α (binaryLaw x) (binaryLaw y) =
    x ^ α * y ^ (1 - α) + (1 - x) ^ α * (1 - y) ^ (1 - α) := by
  simp [finRenyiMoment, binaryLaw]

private theorem finRenyiLE_binaryLaw {α r x y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (h : x ^ α * y ^ (1 - α) + (1 - x) ^ α * (1 - y) ^ (1 - α) ≤ Real.exp ((α - 1) * r)) :
    FinRenyiLE α r (binaryLaw x) (binaryLaw y) :=
  ⟨fun b hb => absurd hb (binaryLaw_pos h0 h1 b).ne', by rwa [finRenyiMoment_binaryLaw]⟩

/-- The order-two moment of two binary laws is a rational function. -/
private theorem moment_two (x y : ℝ) :
    finRenyiMoment 2 (binaryLaw x) (binaryLaw y) = x ^ 2 / y + (1 - x) ^ 2 / (1 - y) := by
  have e : (1 : ℝ) - 2 = -1 := by norm_num
  rw [finRenyiMoment_binaryLaw, e, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_two, Real.rpow_two,
    div_eq_mul_inv, div_eq_mul_inv]

end Basic

/-! ### The rational certificate -/

/-- The two private laws of the certificate: the model `0` gives the probability `1/10` to the first token and the model `1` gives
`1/10000`. -/
noncomputable def pmixedCertPrivate : Fin 2 → Bool → ℝ := ![binaryLaw (1 / 10), binaryLaw (1 / 10000)]

/-- The public law of the certificate: the first token has the probability `1/100`. -/
noncomputable def pmixedCertPublic : Bool → ℝ := binaryLaw (1 / 100)

/-- The four projection inequalities of the certificate at the order `2`, with the exact values of the four moments. All of them
are below `2 = e^(2 β)`. -/
theorem pmixedCert_moments :
    finRenyiMoment 2 (pmixedCertPrivate 0) pmixedCertPublic = 20 / 11 ∧ finRenyiMoment 2 pmixedCertPublic (pmixedCertPrivate 0) = 109 / 100 ∧
    finRenyiMoment 2 (pmixedCertPrivate 1) pmixedCertPublic = 10099 / 10000 ∧
    finRenyiMoment 2 pmixedCertPublic (pmixedCertPrivate 1) = 200 / 101 := by
  simp only [pmixedCertPrivate, pmixedCertPublic, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [moment_two] <;> norm_num

/-- Both private laws of the certificate are in the ball of the radius `α β = log 2` with `α = 2`, `β = log 2 / 2`. -/
theorem pmixedCert_ball (i : Fin 2) : RenyiBall 2 (2 * (Real.log 2 / 2)) (pmixedCertPrivate i) pmixedCertPublic := by
  have e : Real.exp ((2 - 1) * (2 * (Real.log 2 / 2))) = 2 := by
    rw [show (2 - 1) * (2 * (Real.log 2 / 2)) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  obtain ⟨h1, h2, h3, h4⟩ := pmixedCert_moments
  have hR : ∀ b, 0 < pmixedCertPublic b := binaryLaw_pos (by norm_num) (by norm_num)
  have hp : ∀ i b, 0 < pmixedCertPrivate i b := by
    intro i
    fin_cases i
    · exact binaryLaw_pos (by norm_num) (by norm_num)
    · exact binaryLaw_pos (by norm_num) (by norm_num)
  refine ⟨⟨fun b hb => absurd hb (hR b).ne', ?_⟩, ⟨fun b hb => absurd hb (hp i b).ne', ?_⟩⟩ <;> rw [e] <;>
    fin_cases i
  · exact h1.trans_le (by norm_num)
  · exact h3.trans_le (by norm_num)
  · exact h2.trans_le (by norm_num)
  · exact h4.trans_le (by norm_num)

/-- The output law of the full ensemble of the certificate. -/
theorem pmixedCert_full : ensembleMean univ pmixedCertPrivate = binaryLaw (1001 / 20000) := by
  funext b
  cases b <;> simp [ensembleMean, pmixedCertPrivate, binaryLaw, Fin.sum_univ_two] <;> norm_num

/-- The output law of the certificate after the removal of the model `0`. -/
theorem pmixedCert_removed : ensembleMean (univ.erase 0) pmixedCertPrivate = binaryLaw (1 / 10000) := by
  have : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  funext b
  rw [this]
  simp [ensembleMean, pmixedCertPrivate]

/-- The moment of order `2` between the two output laws of the certificate. -/
theorem pmixedCert_output_moment :
    finRenyiMoment 2 (ensembleMean univ pmixedCertPrivate) (ensembleMean (univ.erase 0) pmixedCertPrivate) = 115333 / 4444 := by
  rw [pmixedCert_full, pmixedCert_removed, moment_two]
  norm_num

/-- The bound for the moment of order `2` that Theorem 5.1 as printed gives for `N = 2`, `β = log 2 / 2`. -/
theorem pmixedCert_printed_bound : pmixedMomentBound 2 2 (Real.log 2 / 2) = 17 / 2 := by
  have e : (4 : ℝ) * (2 - 1) * 2 * (Real.log 2 / 2) = Real.log (2 ^ 4) := by rw [Real.log_pow]; push_cast; ring
  rw [pmixedMomentBound, e, Real.exp_log (by norm_num)]
  norm_num

/-- **The inequality of Theorem 5.1 of the PMixED paper as printed fails for these parameters (case without subsampling).** The
parameters are: order `α = 2`, `N = 2` models, `β = log 2 / 2` (thus `e^(2 β) = 2`), token budget `ε = log (17/2)`. The parameter
`β` satisfies Equation (6), with equality. Each private law is its own projection for the radius `α β`. The moment of order `2` of
the full ensemble against the ensemble without the model `0` is `115333/4444`, and the printed bound is `e^ε = 17/2`. Thus the
Rényi divergence of order `2` is larger than `ε`. -/
theorem pmixed_printed_bound_fails :
    IsLaw pmixedCertPublic ∧ (∀ i, IsLaw (pmixedCertPrivate i)) ∧
    Real.log 2 / 2 = pmixedMaxBeta 2 2 (Real.log (17 / 2)) ∧
    (∀ i, IsFixedOrderProjection 2 (2 * (Real.log 2 / 2)) pmixedCertPublic (pmixedCertPrivate i) (pmixedCertPrivate i)) ∧
    pmixedMomentBound 2 2 (Real.log 2 / 2) = 17 / 2 ∧
    finRenyiMoment 2 (ensembleMean univ pmixedCertPrivate) (ensembleMean (univ.erase 0) pmixedCertPrivate) = 115333 / 4444 ∧
    Real.log (17 / 2) < finRenyiDiv 2 (ensembleMean univ pmixedCertPrivate) (ensembleMean (univ.erase 0) pmixedCertPrivate) ∧
    ¬ FinRenyiLE 2 (Real.log (17 / 2)) (ensembleMean univ pmixedCertPrivate) (ensembleMean (univ.erase 0) pmixedCertPrivate) := by
  refine ⟨isLaw_binaryLaw (by norm_num) (by norm_num), fun i => ?_, ?_,
    fun i => (pmixedCert_ball i).isFixedOrderProjection, pmixedCert_printed_bound, pmixedCert_output_moment, ?_, fun h => ?_⟩
  · fin_cases i
    · exact isLaw_binaryLaw (by norm_num) (by norm_num)
    · exact isLaw_binaryLaw (by norm_num) (by norm_num)
  · have e : (2 : ℝ) * Real.exp ((2 - 1) * Real.log (17 / 2)) + 1 - 2 = 2 ^ 4 := by
      rw [show (2 - 1) * Real.log (17 / 2) = Real.log (17 / 2) by ring, Real.exp_log (by norm_num)]
      norm_num
    rw [pmixedMaxBeta, e, Real.log_pow]
    push_cast
    ring
  · rw [finRenyiDiv, pmixedCert_output_moment, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have := h.2
    rw [pmixedCert_output_moment, show (2 - 1) * Real.log (17 / 2) = Real.log (17 / 2) by ring,
      Real.exp_log (by norm_num)] at this
    norm_num at this

/-- The same numbers for the triangle-type step (Lemma 4.1 of the paper, used at a fixed order): both private laws are in the ball
of the radius `2 β` at the order `2` around the public law, and the moment of the first against the second is larger than
`16 = e^(4 α β)`. Thus `D_2(p_0 ‖ p_1) ≤ 4 α β` fails. -/
theorem pmixed_fixed_order_triangle_fails :
    (∀ i, RenyiBall 2 (2 * (Real.log 2 / 2)) (pmixedCertPrivate i) pmixedCertPublic) ∧
    finRenyiMoment 2 (pmixedCertPrivate 0) (pmixedCertPrivate 1) = 112000 / 1111 ∧
    Real.exp ((2 - 1) * (4 * 2 * (Real.log 2 / 2))) = 16 ∧
    ¬ FinRenyiLE 2 (4 * 2 * (Real.log 2 / 2)) (pmixedCertPrivate 0) (pmixedCertPrivate 1) := by
  have e : Real.exp ((2 - 1) * (4 * 2 * (Real.log 2 / 2))) = 16 := by
    rw [show (2 - 1) * (4 * 2 * (Real.log 2 / 2)) = Real.log (2 ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have m : finRenyiMoment 2 (pmixedCertPrivate 0) (pmixedCertPrivate 1) = 112000 / 1111 := by
    simp only [pmixedCertPrivate, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [moment_two]
    norm_num
  refine ⟨pmixedCert_ball, m, e, fun h => ?_⟩
  have := h.2
  rw [m, e] at this
  norm_num at this

/-! ### No finite bound for any order, radius and number of models -/

/-- The scalar construction. With `c < e^((α - 1) r) - 1`, `a^α = c`, `b^(1 - α) = c`, the first probabilities are `η` (public),
`a η^((α - 1)/α)` (one private law) and `b η^(α/(α - 1))` (the other private law), for a small `η > 0`. -/
private theorem exists_gap {α r N : ℝ} (hα : 1 < α) (hr : 0 < r) (hN : 1 ≤ N) (B : ℝ) :
    ∃ x u g : ℝ, (0 < x ∧ x < 1) ∧ (0 < u ∧ u < 1) ∧ (0 < g ∧ g < 1) ∧
      RenyiBall α r (binaryLaw u) (binaryLaw x) ∧ RenyiBall α r (binaryLaw g) (binaryLaw x) ∧
      B < finRenyiMoment α (binaryLaw ((u + (N - 1) * g) / N)) (binaryLaw g) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hN0 : 0 < N := by linarith
  set C := Real.exp ((α - 1) * r) with hC
  have hC1 : 1 < C := Real.one_lt_exp_iff.2 (by positivity)
  set c := (C - 1) / 2 with hc
  have hc0 : 0 < c := by linarith
  set a := c ^ (1 / α) with ha
  set b := c ^ (1 / (1 - α)) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hc0 _
  have hac : a ^ α = c := by rw [ha, ← Real.rpow_mul hc0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hbc : b ^ (1 - α) = c := by
    rw [hb, ← Real.rpow_mul hc0.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  set U : ℝ → ℝ := fun η => a * η ^ ((α - 1) / α) with hU
  set G : ℝ → ℝ := fun η => b * η ^ (α / (α - 1)) with hG
  -- a positive power of `η` tends to zero
  have hpow : ∀ s : ℝ, 0 < s → Tendsto (fun η : ℝ => η ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
    have := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hUt : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    simpa using (hpow ((α - 1) / α) (by positivity)).const_mul a
  have hGt : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    simpa using (hpow (α / (α - 1)) (by positivity)).const_mul b
  -- the second token
  have hsec : ∀ X Y : ℝ → ℝ, Tendsto X (𝓝[>] 0) (𝓝 0) → Tendsto Y (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun η => (1 - X η) ^ α * (1 - Y η) ^ (1 - α)) (𝓝[>] 0) (𝓝 1) := by
    intro X Y hX hY
    have h1 := (hX.const_sub 1).rpow_const (p := α) (Or.inl (by norm_num))
    have h2 := (hY.const_sub 1).rpow_const (p := 1 - α) (Or.inl (by norm_num))
    simpa using h1.mul h2
  -- the first token: four identities
  have e1 : ∀ η : ℝ, 0 < η → U η ^ α * η ^ (1 - α) = c := fun η h => by
    simp only [hU]
    rw [Real.mul_rpow ha0.le (by positivity), hac, ← Real.rpow_mul h.le, mul_assoc, ← Real.rpow_add h,
      show (α - 1) / α * α + (1 - α) = 0 by field_simp; ring, Real.rpow_zero, mul_one]
  have e2 : ∀ η : ℝ, 0 < η → η ^ α * U η ^ (1 - α) = a ^ (1 - α) * η ^ ((2 * α - 1) / α) := fun η h => by
    simp only [hU]
    rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul h.le, mul_left_comm, ← Real.rpow_add h]
    congr 2
    field_simp
    ring
  have e3 : ∀ η : ℝ, 0 < η → G η ^ α * η ^ (1 - α) = b ^ α * η ^ ((2 * α - 1) / (α - 1)) := fun η h => by
    simp only [hG]
    rw [Real.mul_rpow hb0.le (by positivity), ← Real.rpow_mul h.le, mul_assoc, ← Real.rpow_add h]
    congr 2
    field_simp
    ring
  have hG' : ∀ η : ℝ, 0 < η → G η ^ (1 - α) = c * η ^ (-α) := fun η h => by
    simp only [hG]
    rw [Real.mul_rpow hb0.le (by positivity), hbc, ← Real.rpow_mul h.le]
    congr 2
    field_simp
    ring
  have e4 : ∀ η : ℝ, 0 < η → η ^ α * G η ^ (1 - α) = c := fun η h => by
    rw [hG' η h, mul_left_comm, ← Real.rpow_add h, add_neg_cancel, Real.rpow_zero, mul_one]
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := eventually_mem_nhdsWithin
  -- the four moments are below `C` for small `η`
  have key : ∀ (X Y f : ℝ → ℝ) (l : ℝ), Tendsto X (𝓝[>] 0) (𝓝 0) → Tendsto Y (𝓝[>] 0) (𝓝 0) →
      (∀ η, 0 < η → X η ^ α * Y η ^ (1 - α) = f η) → Tendsto f (𝓝[>] 0) (𝓝 l) → l + 1 < C →
      ∀ᶠ η in 𝓝[>] 0, X η ^ α * Y η ^ (1 - α) + (1 - X η) ^ α * (1 - Y η) ^ (1 - α) ≤ C := by
    intro X Y f l hX hY hf hl hlt
    filter_upwards [(hl.add (hsec X Y hX hY)).eventually_lt_const hlt, hpos] with η h h0
    rw [hf η h0]
    exact h.le
  have k1 := key U id (fun _ => c) c hUt hx e1 tendsto_const_nhds (by linarith)
  have k2 := key id U _ (a ^ (1 - α) * 0) hx hUt e2
    ((hpow ((2 * α - 1) / α) (div_pos (by linarith) hα0)).const_mul _) (by linarith)
  have k3 := key G id _ (b ^ α * 0) hGt hx e3
    ((hpow ((2 * α - 1) / (α - 1)) (div_pos (by linarith) hα1)).const_mul _) (by linarith)
  have k4 := key id G (fun _ => c) c hx hGt e4 tendsto_const_nhds (by linarith)
  -- the lower bound tends to infinity
  have hinf : Tendsto (fun η : ℝ => c * c / N ^ α * η⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  obtain ⟨η, h0, h1, hU1, hG1, k1, k2, k3, k4, hB⟩ := (hpos.and ((hx.eventually_lt_const one_pos).and
    ((hUt.eventually_lt_const one_pos).and ((hGt.eventually_lt_const one_pos).and (k1.and (k2.and (k3.and
      (k4.and (hinf.eventually_gt_atTop B))))))))).exists
  have hU0 : 0 < U η := by simp only [hU]; positivity
  have hG0 : 0 < G η := by simp only [hG]; positivity
  refine ⟨η, U η, G η, ⟨h0, h1⟩, ⟨hU0, hU1⟩, ⟨hG0, hG1⟩,
    ⟨finRenyiLE_binaryLaw h0 h1 k1, finRenyiLE_binaryLaw hU0 hU1 k2⟩,
    ⟨finRenyiLE_binaryLaw h0 h1 k3, finRenyiLE_binaryLaw hG0 hG1 k4⟩, hB.trans_le ?_⟩
  rw [finRenyiMoment_binaryLaw]
  have hle : (U η + (N - 1) * G η) / N ≤ 1 := by
    rw [div_le_one hN0]; nlinarith
  have hsnd : 0 ≤ (1 - (U η + (N - 1) * G η) / N) ^ α * (1 - G η) ^ (1 - α) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hfst : c * c / N ^ α * η⁻¹ = (U η / N) ^ α * G η ^ (1 - α) := by
    have : U η ^ α = c * η ^ (α - 1) := by
      rw [← e1 η h0, mul_assoc, ← Real.rpow_add h0]; simp
    rw [Real.div_rpow hU0.le hN0.le, this, hG' η h0, ← Real.rpow_neg_one η,
      show (-1 : ℝ) = (α - 1) + -α by ring, Real.rpow_add h0]
    ring
  rw [hfst]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hα0.le)
    (by positivity)) hsnd
  gcongr
  nlinarith

/-- A Rényi ball of one order gives no triangle inequality at this order: for each order `α > 1`, each radius `r > 0` and each `B`
there are positive binary laws `U`, `G` in the ball around a positive binary law `R` with `D_α(U ‖ G) > B`. -/
theorem fixed_order_triangle_unbounded {α r : ℝ} (hα : 1 < α) (hr : 0 < r) (B : ℝ) :
    ∃ R U G : Bool → ℝ, IsLaw R ∧ IsLaw U ∧ IsLaw G ∧ (∀ x, 0 < R x ∧ 0 < U x ∧ 0 < G x) ∧
      RenyiBall α r U R ∧ RenyiBall α r G R ∧ B < finRenyiMoment α U G ∧ B < finRenyiDiv α U G := by
  obtain ⟨x, u, g, hx, hu, hg, h1, h2, h3⟩ := exists_gap hα hr le_rfl (max B (Real.exp (B * (α - 1))))
  simp only [sub_self, zero_mul, add_zero, div_one] at h3
  refine ⟨_, _, _, isLaw_binaryLaw hx.1.le hx.2.le, isLaw_binaryLaw hu.1.le hu.2.le,
    isLaw_binaryLaw hg.1.le hg.2.le, fun b => ⟨binaryLaw_pos hx.1 hx.2 b, binaryLaw_pos hu.1 hu.2 b,
      binaryLaw_pos hg.1 hg.2 b⟩, h1, h2, (le_max_left _ _).trans_lt h3, ?_⟩
  have := (le_max_right _ _).trans_lt h3
  rw [finRenyiDiv, lt_div_iff₀ (by linarith)]
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans this)).2 this

/-- **No finite bound.** Fix an order `α > 1`, a radius `r > 0`, a finite set `ι` of at least two models and one model `j`. For
each `B` there are a positive public law and positive private laws on two tokens such that each private law is in the ball
`RenyiBall α r` (thus it is its own projection), and the moment of order `α` and the Rényi divergence of order `α` of the output of
the full ensemble against the output of the ensemble without the model `j` are both larger than `B`. The last two parts give the
same for the replacement of the private law of `j` by a law `G` in the ball. -/
theorem pmixed_unbounded {ι : Type*} [Fintype ι] [DecidableEq ι] {α r : ℝ} (hα : 1 < α) (hr : 0 < r)
    (hι : 2 ≤ Fintype.card ι) (j : ι) (B : ℝ) :
    ∃ (R : Bool → ℝ) (p : ι → Bool → ℝ) (G : Bool → ℝ),
      IsLaw R ∧ (∀ i, IsLaw (p i)) ∧ IsLaw G ∧ (∀ x, 0 < R x) ∧ (∀ i x, 0 < p i x) ∧ (∀ x, 0 < G x) ∧
      (∀ i, RenyiBall α r (p i) R) ∧ RenyiBall α r G R ∧ (∀ i, IsFixedOrderProjection α r R (p i) (p i)) ∧
      B < finRenyiMoment α (ensembleMean univ p) (ensembleMean (univ.erase j) p) ∧
      B < finRenyiDiv α (ensembleMean univ p) (ensembleMean (univ.erase j) p) ∧
      B < finRenyiMoment α (ensembleMean univ p) (ensembleMean univ (Function.update p j G)) ∧
      B < finRenyiDiv α (ensembleMean univ p) (ensembleMean univ (Function.update p j G)) := by
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  obtain ⟨x, u, g, hx, hu, hg, h1, h2, h3⟩ :=
    exists_gap (N := Fintype.card ι) hα hr (by linarith) (max B (Real.exp (B * (α - 1))))
  set p : ι → Bool → ℝ := Function.update (fun _ => binaryLaw g) j (binaryLaw u) with hp
  have hpj : p j = binaryLaw u := by simp [hp]
  have hpi : ∀ i, i ≠ j → p i = binaryLaw g := fun i hi => by simp [hp, hi]
  have hall : ∀ P : (Bool → ℝ) → Prop, P (binaryLaw u) → P (binaryLaw g) → ∀ i, P (p i) := by
    intro P hPu hPg i
    by_cases hi : i = j
    · rw [hi, hpj]; exact hPu
    · rw [hpi i hi]; exact hPg
  have hcard : ((univ.erase j).card : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum : ∀ b, ∑ i ∈ univ.erase j, p i b = (Fintype.card ι - 1) * binaryLaw g b := fun b => by
    rw [sum_congr rfl fun i hi => by rw [hpi i (ne_of_mem_erase hi)], sum_const, nsmul_eq_mul, hcard]
  have hfull : ensembleMean univ p = binaryLaw ((u + (Fintype.card ι - 1) * g) / Fintype.card ι) := by
    funext b
    rw [ensembleMean, ← add_sum_erase _ _ (mem_univ j), hsum, hpj, card_univ]
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by linarith
    cases b
    · simp only [binaryLaw, Bool.false_eq_true, ite_false]
      field_simp
      ring
    · simp only [binaryLaw, ite_true]
  have hrem : ensembleMean (univ.erase j) p = binaryLaw g := by
    funext b
    rw [ensembleMean, hsum, hcard, mul_div_cancel_left₀ _ (by linarith)]
  have hrep : ensembleMean univ (Function.update p j (binaryLaw g)) = binaryLaw g := by
    have : Function.update p j (binaryLaw g) = fun _ => binaryLaw g := by
      rw [hp, Function.update_idem]; exact Function.update_eq_self j _
    funext b
    rw [this, ensembleMean, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀ _ (by linarith)]
  have hM := (le_max_left _ _).trans_lt h3
  have hD : B < finRenyiDiv α (binaryLaw ((u + (Fintype.card ι - 1) * g) / Fintype.card ι)) (binaryLaw g) := by
    have := (le_max_right _ _).trans_lt h3
    rw [finRenyiDiv, lt_div_iff₀ (by linarith)]
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans this)).2 this
  have hball := hall (fun q => RenyiBall α r q (binaryLaw x)) h1 h2
  refine ⟨binaryLaw x, p, binaryLaw g, isLaw_binaryLaw hx.1.le hx.2.le,
    hall _ (isLaw_binaryLaw hu.1.le hu.2.le) (isLaw_binaryLaw hg.1.le hg.2.le), isLaw_binaryLaw hg.1.le hg.2.le,
    binaryLaw_pos hx.1 hx.2, hall (fun q => ∀ x, 0 < q x) (binaryLaw_pos hu.1 hu.2) (binaryLaw_pos hg.1 hg.2),
    binaryLaw_pos hg.1 hg.2, hball, h2, fun i => (hball i).isFixedOrderProjection, ?_⟩
  rw [hfull, hrem, hrep]
  exact ⟨hM, hD, hM, hD⟩

/-! ### A repair with two higher orders -/

section Repair

variable {Ω ι : Type*} [Fintype Ω]

/-- A sum over the support of the public law is the complete moment. -/
private theorem moment_support {α : ℝ} (hα : α ≠ 0) {p q R : Ω → ℝ} (h : ∀ x, R x = 0 → p x = 0) :
    finRenyiMoment α p q = ∑ x ∈ univ.filter (fun x => R x ≠ 0), p x ^ α * q x ^ (1 - α) := by
  refine (sum_filter_of_ne (p := fun x => R x ≠ 0) fun x _ hx hR => hx ?_).symm
  rw [h x hR, Real.zero_rpow hα, zero_mul]

/-- **The triangle-type inequality with two higher orders**, in moment form, on a finite type:
`M_α(p, q) ≤ M_(2α-1)(p, R)^(α/(2α-1)) M_(2α)(R, q)^((α-1)/(2α-1))`. It is Hölder's inequality with the exponents
`(2α-1)/α` and `(2α-1)/(α-1)`. This is Mironov's Proposition 11 for one choice of the exponents. -/
theorem finRenyiMoment_triangle {α : ℝ} (hα : 1 < α) {p q R : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hR : ∀ x, 0 ≤ R x) (hpR : ∀ x, R x = 0 → p x = 0) :
    finRenyiMoment α p q ≤ finRenyiMoment (2 * α - 1) p R ^ (α / (2 * α - 1)) *
      finRenyiMoment (2 * α) R q ^ ((α - 1) / (2 * α - 1)) := by
  have h0 : 0 < α := by linarith
  have h1 : 0 < α - 1 := by linarith
  have h2 : 0 < 2 * α - 1 := by linarith
  have hh : ((2 * α - 1) / α).HolderConjugate ((2 * α - 1) / (α - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h0]; linarith, ?_⟩
    field_simp
    ring
  rw [moment_support h0.ne' hpR, moment_support h2.ne' hpR,
    moment_support (α := 2 * α) (p := R) (R := R) (by positivity) (fun _ h => h)]
  set s := univ.filter (fun x => R x ≠ 0)
  have hs : ∀ x ∈ s, 0 < R x := fun x hx => (hR x).lt_of_ne' (mem_filter.1 hx).2
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg s hh
    (f := fun x => p x ^ α * R x ^ (-(2 * (α - 1) * α / (2 * α - 1))))
    (g := fun x => R x ^ (2 * (α - 1) * α / (2 * α - 1)) * q x ^ (1 - α))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hR x) _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hR x) _) (Real.rpow_nonneg (hq x) _))
  rw [one_div_div, one_div_div] at H
  refine (le_of_eq ?_).trans (H.trans (le_of_eq ?_))
  · refine sum_congr rfl fun x hx => ?_
    rw [mul_assoc, ← mul_assoc (R x ^ _), ← Real.rpow_add (hs x hx), neg_add_cancel, Real.rpow_zero, one_mul]
  · congr 2
    · refine sum_congr rfl fun x hx => ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hR x) _), ← Real.rpow_mul (hp x),
        ← Real.rpow_mul (hR x)]
      congr 2 <;> field_simp
      ring
    · refine sum_congr rfl fun x hx => ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hR x) _) (Real.rpow_nonneg (hq x) _), ← Real.rpow_mul (hR x),
        ← Real.rpow_mul (hq x)]
      congr 2 <;> field_simp
      ring

/-- A negative power is convex on the positive numbers. -/
private theorem convexOn_rpow_neg {s : ℝ} (hs : s ≤ 0) : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ s := by
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x => s * Real.log x := by
    have := (strictConcaveOn_log_Ioi.concaveOn.neg).smul (neg_nonneg.2 hs)
    refine this.congr fun x _ => ?_
    simp
  have h2 := ConvexOn.comp (g := Real.exp) (convexOn_exp.subset (Set.subset_univ _) ?_) h1
    (Real.exp_monotone.monotoneOn _)
  · refine h2.congr fun x hx => ?_
    simp only [Function.comp]
    rw [Real.rpow_def_of_pos hx, mul_comm]
  · exact ((convex_Ioi (0 : ℝ)).isPreconnected.image _
      (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx)))).ordConnected.convex

/-- The mean of numbers with a convex bound: the moment of a mean is at most the mean of the moments (first argument). -/
private theorem moment_mean_left {γ : ℝ} (hγ : 1 ≤ γ) {S : Finset ι} (hS : S.Nonempty) {u : ι → Ω → ℝ}
    (hu : ∀ i x, 0 ≤ u i x) {R : Ω → ℝ} (hR : ∀ x, 0 ≤ R x) {K : ℝ}
    (h : ∀ i ∈ S, finRenyiMoment γ (u i) R ≤ K) : finRenyiMoment γ (ensembleMean S u) R ≤ K := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  calc finRenyiMoment γ (ensembleMean S u) R
      ≤ ∑ x, (∑ i ∈ S, (S.card : ℝ)⁻¹ * u i x ^ γ) * R x ^ (1 - γ) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hR x) _)
        have := (convexOn_rpow hγ).map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := fun i => u i x)
          (fun _ _ => by positivity) hw (fun i _ => hu i x)
        simpa only [smul_eq_mul, ← mul_sum, ensembleMean, div_eq_inv_mul] using this
    _ = ∑ i ∈ S, (S.card : ℝ)⁻¹ * finRenyiMoment γ (u i) R := by
        simp only [finRenyiMoment, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i ∈ S, (S.card : ℝ)⁻¹ * K := by gcongr with i hi; exact h i hi
    _ = K := by rw [← sum_mul, hw, one_mul]

/-- The same for the second argument. The laws `u i` are positive where `R` is positive. -/
private theorem moment_mean_right {γ : ℝ} (hγ : 1 ≤ γ) {S : Finset ι} (hS : S.Nonempty) {u : ι → Ω → ℝ}
    {R : Ω → ℝ} (hR : ∀ x, 0 ≤ R x) (hu : ∀ i x, R x ≠ 0 → 0 < u i x) {K : ℝ}
    (h : ∀ i ∈ S, finRenyiMoment γ R (u i) ≤ K) : finRenyiMoment γ R (ensembleMean S u) ≤ K := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  calc finRenyiMoment γ R (ensembleMean S u)
      ≤ ∑ x, R x ^ γ * (∑ i ∈ S, (S.card : ℝ)⁻¹ * u i x ^ (1 - γ)) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : R x = 0
        · rw [hx, Real.zero_rpow (by linarith)]; simp
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hR x) _)
        have := (convexOn_rpow_neg (s := 1 - γ) (by linarith)).map_sum_le (t := S)
          (w := fun _ => (S.card : ℝ)⁻¹) (p := fun i => u i x) (fun _ _ => by positivity) hw
          (fun i _ => hu i x hx)
        simpa only [smul_eq_mul, ← mul_sum, ensembleMean, div_eq_inv_mul] using this
    _ = ∑ i ∈ S, (S.card : ℝ)⁻¹ * finRenyiMoment γ R (u i) := by
        simp only [finRenyiMoment, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i ∈ S, (S.card : ℝ)⁻¹ * K := by gcongr with i hi; exact h i hi
    _ = K := by rw [← sum_mul, hw, one_mul]

/-- The triangle-type step at the budget of the paper: `D_(2α-1)(p ‖ R) ≤ (2α-1) β` and `D_(2α)(R ‖ q) ≤ 2 α β` give
`D_α(p ‖ q) ≤ 4 α β`. -/
theorem finRenyiLE_triangle {α β : ℝ} (hα : 1 < α) {p q R : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hR : ∀ x, 0 ≤ R x) (h1 : FinRenyiLE (2 * α - 1) ((2 * α - 1) * β) p R)
    (h2 : FinRenyiLE (2 * α) (2 * α * β) R q) : FinRenyiLE α (4 * α * β) p q := by
  have h3 : 0 < 2 * α - 1 := by linarith
  have nn : ∀ (γ : ℝ) {f g : Ω → ℝ}, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → 0 ≤ finRenyiMoment γ f g :=
    fun γ f g hf hg => sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hf x) _) (Real.rpow_nonneg (hg x) _)
  refine ⟨fun x hx => h1.1 x (h2.1 x hx), (finRenyiMoment_triangle hα hp hq hR h1.1).trans ?_⟩
  calc _ ≤ Real.exp ((2 * α - 1 - 1) * ((2 * α - 1) * β)) ^ (α / (2 * α - 1)) *
        Real.exp ((2 * α - 1) * (2 * α * β)) ^ ((α - 1) / (2 * α - 1)) := by
        refine mul_le_mul (Real.rpow_le_rpow (nn _ hp hR) h1.2 (div_nonneg (by linarith) h3.le))
          (Real.rpow_le_rpow (nn _ hR hq) h2.2 (div_nonneg (by linarith) h3.le))
          (Real.rpow_nonneg (nn _ hR hq) _) (Real.rpow_nonneg (Real.exp_pos _).le _)
    _ = _ := by
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        congr 1
        field_simp
        ring

/-- **A repair of the printed bound.** Let `u i` be the projected laws of `N ≥ 2` models. Replace the constraint at the one order
`α` by the two conditions `D_(2α-1)(u_i ‖ R) ≤ (2α-1) β` and `D_(2α)(R ‖ u_i) ≤ 2 α β`. Then the printed bound for the moment of
order `α` is valid for the removal of a model `j`, in both directions. -/
theorem pmixed_two_order_moment_bound [Fintype ι] [DecidableEq ι] {α β : ℝ} (hα : 1 < α) {R : Ω → ℝ}
    (hR : IsLaw R) {u : ι → Ω → ℝ} (hu : ∀ i, IsLaw (u i)) (hι : 2 ≤ Fintype.card ι)
    (h1 : ∀ i, FinRenyiLE (2 * α - 1) ((2 * α - 1) * β) (u i) R)
    (h2 : ∀ i, FinRenyiLE (2 * α) (2 * α * β) R (u i)) (j : ι) :
    finRenyiMoment α (ensembleMean univ u) (ensembleMean (univ.erase j) u) ≤
        pmixedMomentBound (Fintype.card ι) α β ∧
      finRenyiMoment α (ensembleMean (univ.erase j) u) (ensembleMean univ u) ≤
        pmixedMomentBound (Fintype.card ι) α β := by
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  have hcard' : (univ.erase j).card = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ]
  have hne : (univ.erase j).Nonempty := card_pos.1 (by omega)
  have hcard : ((univ.erase j).card : ℝ) = N - 1 := by
    rw [hcard', Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : ∀ i x, R x ≠ 0 → 0 < u i x := fun i x hx =>
    ((hu i).1 x).lt_of_ne' fun h => hx ((h2 i).1 x h)
  set Q := ensembleMean (univ.erase j) u with hQ
  have hsum : ∀ x, ∑ i ∈ univ.erase j, u i x = (N - 1) * Q x := fun x => by
    rw [hQ, ensembleMean, hcard, mul_div_cancel₀ _ (by linarith)]
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => div_nonneg (sum_nonneg fun i _ => (hu i).1 x) (Nat.cast_nonneg _)
  have hQlaw : IsLaw Q := by
    refine ⟨hQ0, ?_⟩
    have : (N - 1) * ∑ x, Q x = N - 1 := by
      rw [mul_sum, sum_congr rfl fun x _ => (hsum x).symm, sum_comm, sum_congr rfl fun i _ => (hu i).2,
        sum_const, nsmul_eq_mul, hcard, mul_one]
    exact mul_left_cancel₀ (by linarith : N - 1 ≠ 0) (this.trans (mul_one _).symm)
  have hP : ∀ x, ensembleMean univ u x = (1 - 1 / N) * Q x + 1 / N * u j x := fun x => by
    rw [ensembleMean, ← add_sum_erase _ _ (mem_univ j), hsum, card_univ, ← hNdef]
    field_simp
    ring
  -- the mean of the other models satisfies the same two conditions
  have hQR : FinRenyiLE (2 * α - 1) ((2 * α - 1) * β) Q R :=
    ⟨fun x hx => by simp [hQ, ensembleMean, fun i => (h1 i).1 x hx],
      moment_mean_left (by linarith) hne (fun i => (hu i).1) hR.1 fun i _ => (h1 i).2⟩
  have hQpos : ∀ x, R x ≠ 0 → 0 < Q x := fun x hx =>
    div_pos (sum_pos (fun i _ => hpos i x hx) hne) (by exact_mod_cast hne.card_pos)
  have hRQ : FinRenyiLE (2 * α) (2 * α * β) R Q :=
    ⟨fun x hx => by_contra fun h => (hQpos x h).ne' hx,
      moment_mean_right (by linarith) hne hR.1 hpos fun i _ => (h2 i).2⟩
  have t1 := (finRenyiLE_triangle hα (hu j).1 hQ0 hR.1 (h1 j) hRQ).2
  have t2 := (finRenyiLE_triangle hα hQ0 (hu j).1 hR.1 hQR (h2 j)).2
  have hw : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; linarith
  have hw' : 0 ≤ 1 / N := by positivity
  have fin : ∀ M : ℝ, M ≤ Real.exp ((α - 1) * (4 * α * β)) →
      (1 - 1 / N) * finRenyiMoment α Q Q + 1 / N * M ≤ pmixedMomentBound N α β := fun M hM => by
    rw [finRenyiMoment_self α hQlaw]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hM hw') _).trans (le_of_eq ?_)
    rw [pmixedMomentBound, show 4 * (α - 1) * α * β = (α - 1) * (4 * α * β) by ring]
    field_simp
  constructor
  · refine le_trans ?_ (fin _ t1)
    simp only [finRenyiMoment, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [hP, ← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hQ0 x) _)
    exact (convexOn_rpow hα.le).2 (hQ0 x) ((hu j).1 x) hw hw' (by ring)
  · refine le_trans ?_ (fin _ t2)
    simp only [finRenyiMoment, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : R x = 0
    · simp [hQR.1 x hx, Real.zero_rpow (by linarith : α ≠ 0)]
    rw [hP, mul_left_comm (1 - 1 / N), mul_left_comm (1 / N), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hQ0 x) _)
    exact (convexOn_rpow_neg (s := 1 - α) (by linarith)).2 (hQpos x hx) (hpos j x hx) hw hw' (by ring)

/-- **The conclusion of Theorem 5.1 under the two conditions at higher orders.** If `β` satisfies Equation (6) for the token budget
`ε ≥ 0`, then one token satisfies the Rényi bound `D_α ≤ ε` for the removal of one model, in both directions. -/
theorem pmixed_two_order_rdp [Fintype ι] [DecidableEq ι] {α β ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) {R : Ω → ℝ}
    (hR : IsLaw R) {u : ι → Ω → ℝ} (hu : ∀ i, IsLaw (u i)) (hι : 2 ≤ Fintype.card ι)
    (hβ : β ≤ pmixedMaxBeta (Fintype.card ι) α ε)
    (h1 : ∀ i, FinRenyiLE (2 * α - 1) ((2 * α - 1) * β) (u i) R)
    (h2 : ∀ i, FinRenyiLE (2 * α) (2 * α * β) R (u i)) (j : ι) :
    RenyiBall α ε (ensembleMean univ u) (ensembleMean (univ.erase j) u) := by
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
  have hα1 : 0 < α - 1 := by linarith
  have hB : pmixedMomentBound (Fintype.card ι) α β ≤ Real.exp ((α - 1) * ε) := by
    have hE : 1 ≤ Real.exp ((α - 1) * ε) := Real.one_le_exp (by positivity)
    rw [pmixedMaxBeta, le_div_iff₀ (by positivity), Real.le_log_iff_exp_le (by nlinarith), mul_comm β] at hβ
    rw [pmixedMomentBound, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨m1, m2⟩ := pmixed_two_order_moment_bound hα hR hu hι h1 h2 j
  -- all laws have the support of `R`
  have hne : (univ.erase j).Nonempty := card_pos.1 (by rw [card_erase_of_mem (mem_univ j), card_univ]; omega)
  have hs : ∀ S : Finset ι, S.Nonempty → ∀ x, ensembleMean S u x = 0 ↔ R x = 0 := fun S hS x => by
    refine ⟨fun h => by_contra fun hx => ?_, fun h => by simp [ensembleMean, fun i => (h1 i).1 x h]⟩
    have : 0 < ensembleMean S u x := div_pos
      (sum_pos (fun i _ => ((hu i).1 x).lt_of_ne' fun h => hx ((h2 i).1 x h)) hS) (by exact_mod_cast hS.card_pos)
    exact this.ne' h
  have hs1 := hs univ ⟨j, mem_univ j⟩
  have hs2 := hs _ hne
  exact ⟨⟨fun x hx => (hs1 x).2 ((hs2 x).1 hx), m1.trans hB⟩, ⟨fun x hx => (hs2 x).2 ((hs1 x).1 hx), m2.trans hB⟩⟩

end Repair

end DPLean
