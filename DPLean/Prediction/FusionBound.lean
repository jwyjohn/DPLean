import DPLean.Auditing.OneRun
import DPLean.Selection.GaussianVote

/-!
# Fusion of token distributions with a fixed-order Rényi constraint (DP-Fusion)

The source is DP-Fusion (arXiv 2507.04531v4; ICLR 2026).

## The setting

A document has public tokens and `m` private groups. For each new token, Algorithm 1 computes the public law (all groups are
redacted) and one private law for each group (only this group is visible). It mixes each private law with the public law. The
mixing weight is the largest weight in `[0, 1]` for which the symmetric Rényi divergence of the **one fixed order** `α` to the
public law is at most `α β`. The next token has the average of the `m` mixtures as its law (`Views`, `IsMaxWeight`,
`Views.fuse`).

Neighbours are a document and the same document without one group (Definition 3 of the paper). The certificates use the reading
"deletion": the law of the absent group is removed, and the average has `m - 1` terms (`Views.fuse` with `univ.erase i`). The
referee report found that the public research code builds private views for the entity types in the document and takes the average
of the given views, which supports this reading. The deletion model needs `m ≥ 2`: for `m = 1` the average after the deletion is
empty (Lean gives it the value `0`), and `Views.OutputRenyi` cannot hold. All examples of this file have `m = 8`. There is a second
reading: the average
keeps `m` positions, and the absent group has the public law there (`Views.fuseKeep`). The result depends on the reading.

Two statements of the paper are different, and this file keeps them apart.

* The guarantee of Algorithm 1 as printed: the constraint on each group is sufficient (`AlgorithmGuarantee`).
* Theorem 4 with its premise, Definition 4: the premise bounds the divergence between the two **output** laws of neighbours
  (`ConditionalGuarantee`, `Views.OutputRenyi`).

The constraint of the algorithm compares a mixture with the public law. Definition 4 compares two outputs. The first does not
imply the second. `printedEps` is the `ε` of Theorem 4,
`T/(α-1) · log((m - 1 + e^(4(α-1)β))/m) + log(1/δ)/(α-1)`, when all groups have the same budget `β`.

## The results

All examples have `m = 8`, `α = 2`, `β = 0.01`, `T = 900` and a vocabulary with two tokens.

* `algViews_isWeight`: the example satisfies the constraint of Algorithm 1 (four inequalities), with the weight `1`.
* `algorithm_value_gt`: after the deletion of one group, the event `E` = "the rare token appears at least once" has
  `P(E) - e^11.49 Q(E) > 0.0116`. The printed `δ` is `0.001`. `algorithm_value_gt_printedEps` is the same at the exact printed
  `ε`, and `algorithm_value_gt_seven` uses the formula with `m = 7`, the number of groups of the smaller document.
* `not_algorithmGuarantee`: thus the guarantee of Algorithm 1 as printed fails for these parameters under deletion.
  This example does not satisfy Definition 4 (`algViews_not_outputRenyi`), so it says nothing about Theorem 4 with its premise.
* `condViews_outputRenyi`, `conditional_value_gt`, `not_conditionalGuarantee`: a second example satisfies the constraint and also
  Definition 4, for the deletion of each group and at each history. For `δ = 3 · 10⁻⁷` the event "the rare token appears exactly
  three times" has the value `> 4.78 · 10⁻⁷`. Thus the formula of Theorem 4 as printed fails also with its premise.
* `output_moment_unbounded`: for each `m ≥ 2`, `β > 0` and `B`, the constraint of order two permits output laws whose moment of
  order two is more than `B`. So no function of `m` and `β` bounds the divergence of order two under deletion.

What stays valid (the repairs of the report):

* `close_of_outputRenyi`: Definition 4 gives `ε = T α β + log(1/δ)/(α-1)`, by the usual composition and conversion.
* `close_fuseKeep`: in the reading with fixed positions, the constraint of Algorithm 1 gives
  `ε = T/(α-1) · log((m - 1 + e^((α-1) α β))/m) + log(1/δ)/(α-1)`. For `α = 2` this is smaller than the printed `ε`.

## The proof

The public law and the seven common laws give the rare token a small probability. The changed group gives it a larger one. Each of
these laws is near the public law in the order two. But the probability of the changed group is much larger than the probability
of the common groups, and after the deletion only the common groups stay. A Rényi divergence of a fixed order has no triangle
inequality at the same order, so the public law in the middle does not help. For `900` tokens we use
`1 - (1 - P)^T ≥ T P - C(T, 2) P²`, `1 - (1 - Q)^T ≤ T Q`, Bernoulli's inequality, and rational bounds for `e`.
For Theorem 4: Definition 4 permits a divergence of `0.02` for each token, but the formula charges only about `0.0051`.
The second reading is valid because only one of the `m` positions changes, and the moment is jointly convex.

## Limits

* The examples are worst-case pairs of token distributions. They are not an attack on a language model, and they do not
  show that a real model has such distributions.
* The first example does not apply to the reading with fixed positions: `close_fuseKeep` holds there.
* The examples use the order `α = 2`, which is the order of Algorithm 1. Theorem 4 permits each `α > 1`. The report has more
  examples (a public context that depends on the length of the document; the order `8`). They are not in this file.
* The report describes a third repair, a constraint on the density ratio in place of the fixed order. It is not in this file.
* The common laws do not depend on the neighbour: the public template and all other views stay the same.

## Earlier work

* DP-Fusion, arXiv 2507.04531v4 (1 February 2026) and the ICLR 2026 proceedings: Algorithm 1, Definitions 3 and 4, Theorem 4.
  The paper refers to PMixED for the proof of Theorem 4. PMixED has `4 α β` in the exponent; Theorem 4 has `4 β`.
* AdaPMixED, arXiv 2410.02016: Theorem 3.1 repeats the bound of PMixED, and Appendix A.5 repeats the triangle step.
* The report also read arXiv 2609.05676, 2612.33609 and 2512.03238 and the public issue lists of the code. It found no erratum
  and no earlier note about these examples. Its citation search is not complete. We did not find an earlier report.
* The conversion, the composition and the joint convexity of the Rényi moment are standard facts.
-/

open Finset

namespace DPLean

namespace DPFusion

/-! ### The model -/

section Model

variable {Y : Type*} [Fintype Y]

/-- The Rényi moment `∑ P^α Q^(1-α)` of the order `α`, written as the divergence `finDiv` of `x ↦ x^α`.
A cell with `Q y = 0` counts as `0`. For this reason `SymRenyiLE` also asks for equal supports. -/
noncomputable def renyiMoment (α : ℝ) (P Q : Y → ℝ) : ℝ := finDiv (fun x => x ^ α) P Q

/-- The symmetric Rényi divergence of the order `α > 1` is at most `r`: the two laws have the same support, and the moments
in the two directions are at most `e^((α-1) r)`. -/
def SymRenyiLE (α r : ℝ) (P Q : Y → ℝ) : Prop :=
  (∀ y, P y = 0 ↔ Q y = 0) ∧ renyiMoment α P Q ≤ Real.exp ((α - 1) * r) ∧
    renyiMoment α Q P ≤ Real.exp ((α - 1) * r)

/-- `p` is a probability law on the finite set `Y`. -/
def IsLaw (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- The mixture `lam P + (1 - lam) R` of a private law with the public law. -/
def mix (lam : ℝ) (P R : Y → ℝ) (y : Y) : ℝ := lam * P y + (1 - lam) * R y

/-- `lam` is the weight that Algorithm 1 selects: the largest weight in `[0, 1]` for which the mixture has a symmetric Rényi
divergence of at most `α β` to the public law. -/
def IsMaxWeight (α β : ℝ) (P R : Y → ℝ) (lam : ℝ) : Prop :=
  IsGreatest {l | l ∈ Set.Icc (0 : ℝ) 1 ∧ SymRenyiLE α (α * β) (mix l P R) R} lam

/-- The next-token laws of a language model for a document with `m` privacy groups. The argument `h : Fin k → Y` is the text
that is already generated. The laws do not depend on which groups are present: this is the common public template. -/
structure Views (m : ℕ) (Y : Type*) [Fintype Y] where
  /-- The law for the document without all private groups. -/
  pub : ∀ k : ℕ, (Fin k → Y) → Y → ℝ
  /-- The law for the document that shows only the group `i`. -/
  priv : Fin m → ∀ k : ℕ, (Fin k → Y) → Y → ℝ
  pub_law : ∀ k h, IsLaw (pub k h)
  priv_law : ∀ i k h, IsLaw (priv i k h)

variable {m : ℕ}

/-- The weights are the weights of Algorithm 1, for each group and each history. -/
def Views.IsWeight (V : Views m Y) (α β : ℝ) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ) : Prop :=
  ∀ i k h, IsMaxWeight α β (V.priv i k h) (V.pub k h) (w i k h)

/-- The mixture of the group `i`. -/
def Views.mixed (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ) (i : Fin m) (k : ℕ) (h : Fin k → Y) : Y → ℝ :=
  mix (w i k h) (V.priv i k h) (V.pub k h)

/-- The next-token law of Algorithm 1 for the document with the groups `S`: the average of the mixtures of the groups in `S`.
It is a probability law only if `S` is nonempty; for the empty set the value is `0`. -/
noncomputable def Views.fuse (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ) (S : Finset (Fin m)) (k : ℕ)
    (h : Fin k → Y) (y : Y) : ℝ :=
  (∑ i ∈ S, V.mixed w i k h y) / #S

/-- The other reading: the average always has `m` positions, and the position of the absent group `i` holds the public law. -/
noncomputable def Views.fuseKeep (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ) (i : Fin m) (k : ℕ)
    (h : Fin k → Y) (y : Y) : ℝ :=
  (∑ j, if j = i then V.pub k h y else V.mixed w j k h y) / m

/-- The law of the first `T` tokens, when `K k h` is the law of the next token after the text `h` of length `k`. -/
def run (K : ∀ k : ℕ, (Fin k → Y) → Y → ℝ) : ∀ T : ℕ, (Fin T → Y) → ℝ
  | 0, _ => 1
  | T + 1, x => run K T (Fin.init x) * K T (Fin.init x) (x (Fin.last T))

/-- The hockey-stick value `P(E) - e^ε Q(E)` of an event `E`. -/
noncomputable def eventValue {X : Type*} (ε : ℝ) (P Q : X → ℝ) (E : Finset X) : ℝ :=
  ∑ x ∈ E, P x - Real.exp ε * ∑ x ∈ E, Q x

/-- `P` and `Q` satisfy the `(ε, δ)` inequality in the two directions. -/
def Close {X : Type*} (ε δ : ℝ) (P Q : X → ℝ) : Prop :=
  ∀ E : Finset X, eventValue ε P Q E ≤ δ ∧ eventValue ε Q P E ≤ δ

/-- The value of `ε` that Theorem 4 of DP-Fusion prints, for `m` groups with the same budget `β`. -/
noncomputable def printedEps (m T : ℕ) (α β δ : ℝ) : ℝ :=
  T / (α - 1) * Real.log ((m - 1 + Real.exp (4 * (α - 1) * β)) / m) + Real.log (1 / δ) / (α - 1)

variable (Y) in
/-- The `(ε, δ)` guarantee of Algorithm 1 under the deletion of one group, for `m` groups, `T` tokens and the vocabulary `Y`:
it holds for all next-token laws. -/
def AlgorithmGuarantee (m T : ℕ) (α β ε δ : ℝ) : Prop :=
  ∀ (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ), V.IsWeight α β w →
    ∀ i, Close ε δ (run (V.fuse w univ) T) (run (V.fuse w (univ.erase i)) T)

/-- Definition 4 of DP-Fusion on the domain of the full document and its `m` deletions of one group (`m ≥ 2`, so each kept set of
groups is nonempty): for each group and each history, the two **output** laws have a symmetric Rényi divergence of at most `α β`.
The public law and the views of the other groups are the same for the two documents at a common history. For `m = 1` this
property cannot hold, and `ConditionalGuarantee` is then vacuous. -/
def Views.OutputRenyi (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ) (α β : ℝ) : Prop :=
  ∀ i k h, SymRenyiLE α (α * β) (V.fuse w univ k h) (V.fuse w (univ.erase i) k h)

variable (Y) in
/-- The guarantee of Theorem 4 of DP-Fusion with its premise, Definition 4. -/
def ConditionalGuarantee (m T : ℕ) (α β ε δ : ℝ) : Prop :=
  ∀ (V : Views m Y) (w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ), V.IsWeight α β w → V.OutputRenyi w α β →
    ∀ i, Close ε δ (run (V.fuse w univ) T) (run (V.fuse w (univ.erase i)) T)

end Model

/-! ### What stays valid: composition, conversion and the reading with fixed positions -/

section Valid

variable {Y : Type*} [Fintype Y]

omit [Fintype Y] in
private theorem run_nonneg {K : ∀ k : ℕ, (Fin k → Y) → Y → ℝ} (hK : ∀ k h y, 0 ≤ K k h y) :
    ∀ (T : ℕ) (x : Fin T → Y), 0 ≤ run K T x
  | 0, _ => zero_le_one
  | T + 1, _ => mul_nonneg (run_nonneg hK T _) (hK _ _ _)

omit [Fintype Y] in
private theorem run_zero {K L : ∀ k : ℕ, (Fin k → Y) → Y → ℝ} (h0 : ∀ k h y, L k h y = 0 → K k h y = 0) :
    ∀ (T : ℕ) (x : Fin T → Y), run L T x = 0 → run K T x = 0
  | 0, _, h => h
  | T + 1, x, h => by
      rcases mul_eq_zero.1 h with h | h
      · exact mul_eq_zero_of_left (run_zero h0 T _ h) _
      · exact mul_eq_zero_of_right _ (h0 _ _ _ h)

private theorem renyiMoment_nonneg {α : ℝ} {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y) :
    0 ≤ renyiMoment α P Q :=
  sum_nonneg fun y _ => mul_nonneg (hQ y) (Real.rpow_nonneg (div_nonneg (hP y) (hQ y)) _)

/-- Adaptive composition: the moments of the tokens multiply. -/
theorem renyiMoment_run_le {α B : ℝ} {K L : ∀ k : ℕ, (Fin k → Y) → Y → ℝ} (hK : ∀ k h y, 0 ≤ K k h y)
    (hL : ∀ k h y, 0 ≤ L k h y) (hB0 : 0 ≤ B) (hB : ∀ k h, renyiMoment α (K k h) (L k h) ≤ B) (T : ℕ) :
    renyiMoment α (run K T) (run L T) ≤ B ^ T := by
  induction T with
  | zero => simp [renyiMoment, finDiv, run]
  | succ T ih =>
    unfold renyiMoment finDiv at ih ⊢
    rw [← (Fin.snocEquiv fun _ : Fin (T + 1) => Y).sum_comp, Fintype.sum_prod_type, sum_comm]
    have e : ∀ (x : Fin T → Y) (y : Y),
        run L (T + 1) (Fin.snocEquiv (fun _ : Fin (T + 1) => Y) (y, x)) *
          (run K (T + 1) (Fin.snocEquiv (fun _ : Fin (T + 1) => Y) (y, x)) /
            run L (T + 1) (Fin.snocEquiv (fun _ : Fin (T + 1) => Y) (y, x))) ^ α =
        (run L T x * (run K T x / run L T x) ^ α) * (L T x y * (K T x y / L T x y) ^ α) := by
      intro x y
      have hinit : Fin.init (Fin.snocEquiv (fun _ : Fin (T + 1) => Y) (y, x)) = x := by
        ext i; simp [Fin.init]
      have hlast : Fin.snocEquiv (fun _ : Fin (T + 1) => Y) (y, x) (Fin.last T) = y := by simp
      simp only [run]
      rw [hinit, hlast, mul_div_mul_comm, Real.mul_rpow (div_nonneg (run_nonneg hK T x) (run_nonneg hL T x))
        (div_nonneg (hK _ _ _) (hL _ _ _))]
      ring
    calc _ = ∑ x : Fin T → Y, (run L T x * (run K T x / run L T x) ^ α) *
          ∑ y, L T x y * (K T x y / L T x y) ^ α := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ => e x y
      _ ≤ ∑ x : Fin T → Y, (run L T x * (run K T x / run L T x) ^ α) * B :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hB T x) (mul_nonneg (run_nonneg hL T x)
            (Real.rpow_nonneg (div_nonneg (run_nonneg hK T x) (run_nonneg hL T x)) _))
      _ ≤ B ^ T * B := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right ih hB0
      _ = B ^ (T + 1) := (pow_succ B T).symm

/-- Conversion of a Rényi moment to the value of an event. -/
theorem eventValue_le_renyiMoment {X : Type*} [Fintype X] {α ε : ℝ} (hα : 1 < α) {P Q : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hQ : ∀ x, 0 ≤ Q x) (h0 : ∀ x, Q x = 0 → P x = 0) (E : Finset X) :
    eventValue ε P Q E ≤ Real.exp (-((α - 1) * ε)) * renyiMoment α P Q := by
  have key : ∀ x, P x - Real.exp ε * Q x ≤ Real.exp (-((α - 1) * ε)) * (Q x * (P x / Q x) ^ α) := by
    intro x
    have hr : 0 ≤ Real.exp (-((α - 1) * ε)) * (Q x * (P x / Q x) ^ α) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hQ x) (Real.rpow_nonneg (div_nonneg (hP x) (hQ x)) _))
    by_cases hle : P x ≤ Real.exp ε * Q x
    · linarith
    have hlt := not_le.1 hle
    have hq : 0 < Q x := (hQ x).lt_of_ne fun h => by
      rw [h0 x h.symm, ← h] at hlt; simp at hlt
    have hx : Real.exp ε < P x / Q x := by rwa [lt_div_iff₀ hq]
    have hxp : 0 < P x / Q x := (Real.exp_pos ε).trans hx
    -- `(P/Q)^(α-1) ≥ e^((α-1) ε)`
    have h1 : Real.exp ((α - 1) * ε) ≤ (P x / Q x) ^ (α - 1) := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hx.le (by linarith)
    have h2 : Q x * (P x / Q x) ^ α = P x * (P x / Q x) ^ (α - 1) := by
      have hp0 : P x ≠ 0 := ((mul_pos (Real.exp_pos ε) hq).trans hlt).ne'
      rw [Real.rpow_sub_one hxp.ne']
      generalize (P x / Q x) ^ α = z
      field_simp
    have h3 : Real.exp (-((α - 1) * ε)) * Real.exp ((α - 1) * ε) = 1 := by rw [← Real.exp_add]; simp
    calc P x - Real.exp ε * Q x ≤ P x := by have := mul_pos (Real.exp_pos ε) hq; linarith
      _ = P x * (Real.exp (-((α - 1) * ε)) * Real.exp ((α - 1) * ε)) := by rw [h3, mul_one]
      _ ≤ P x * (Real.exp (-((α - 1) * ε)) * (P x / Q x) ^ (α - 1)) := by
          have := hP x
          gcongr
      _ = _ := by rw [h2]; ring
  calc eventValue ε P Q E = ∑ x ∈ E, (P x - Real.exp ε * Q x) := by rw [eventValue, sum_sub_distrib, mul_sum]
    _ ≤ ∑ x ∈ E, Real.exp (-((α - 1) * ε)) * (Q x * (P x / Q x) ^ α) := sum_le_sum fun x _ => key x
    _ ≤ ∑ x, Real.exp (-((α - 1) * ε)) * (Q x * (P x / Q x) ^ α) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ E) fun x _ _ => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (hQ x) (Real.rpow_nonneg (div_nonneg (hP x) (hQ x)) _))
    _ = _ := by rw [← mul_sum]; rfl

/-- `T` tokens with the moment bound `e^c` for each token give `(ε, δ)` with `ε = T c / (α-1) + log(1/δ) / (α-1)`. -/
theorem close_run {α c δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) {K L : ∀ k : ℕ, (Fin k → Y) → Y → ℝ}
    (hK : ∀ k h y, 0 ≤ K k h y) (hL : ∀ k h y, 0 ≤ L k h y) (h0 : ∀ k h y, K k h y = 0 ↔ L k h y = 0)
    (h1 : ∀ k h, renyiMoment α (K k h) (L k h) ≤ Real.exp c)
    (h2 : ∀ k h, renyiMoment α (L k h) (K k h) ≤ Real.exp c) (T : ℕ) :
    Close (T * c / (α - 1) + Real.log (1 / δ) / (α - 1)) δ (run K T) (run L T) := by
  have hα' : α - 1 ≠ 0 := by linarith
  have e : Real.exp (-((α - 1) * (T * c / (α - 1) + Real.log (1 / δ) / (α - 1)))) * Real.exp c ^ T = δ := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, one_div, Real.log_inv]
    rw [show -((α - 1) * (T * c / (α - 1) + -Real.log δ / (α - 1))) + T * c = Real.log δ by field_simp; ring]
    exact Real.exp_log hδ
  intro E
  constructor
  · refine (eventValue_le_renyiMoment hα (run_nonneg hK T) (run_nonneg hL T)
      (run_zero (fun k h y => (h0 k h y).2) T) E).trans (le_trans ?_ e.le)
    exact mul_le_mul_of_nonneg_left (renyiMoment_run_le hK hL (Real.exp_pos c).le h1 T) (Real.exp_pos _).le
  · refine (eventValue_le_renyiMoment hα (run_nonneg hL T) (run_nonneg hK T)
      (run_zero (fun k h y => (h0 k h y).1) T) E).trans (le_trans ?_ e.le)
    exact mul_le_mul_of_nonneg_left (renyiMoment_run_le hL hK (Real.exp_pos c).le h2 T) (Real.exp_pos _).le

/-- Joint convexity of the Rényi moment, for the average of `m` laws. -/
theorem renyiMoment_average_le {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 1 ≤ α) {p q : Fin m → Y → ℝ} (hp : ∀ i y, 0 ≤ p i y)
    (hq : ∀ i y, 0 ≤ q i y) (h0 : ∀ i y, q i y = 0 → p i y = 0) :
    renyiMoment α (fun y => (∑ i, p i y) / m) (fun y => (∑ i, q i y) / m) ≤ (∑ i, renyiMoment α (p i) (q i)) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold renyiMoment finDiv
  rw [sum_comm, sum_div]
  refine sum_le_sum fun y _ => ?_
  rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hm'.ne']
  refine div_le_div_of_nonneg_right ?_ hm'.le
  have hs : 0 ≤ ∑ i, q i y := sum_nonneg fun i _ => hq i y
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (hq i y) (Real.rpow_nonneg (div_nonneg (hp i y) (hq i y)) _)
  -- Jensen's inequality with the weights `q i / ∑ q`
  have hj := (convexOn_rpow hα).map_sum_le (t := univ) (w := fun i => q i y / ∑ j, q j y) (p := fun i => p i y / q i y)
    (fun i _ => div_nonneg (hq i y) hs) (by rw [← sum_div, div_self h.ne'])
    (fun i _ => Set.mem_Ici.2 (div_nonneg (hp i y) (hq i y)))
  simp only [smul_eq_mul] at hj
  have e1 : ∑ i, q i y / (∑ j, q j y) * (p i y / q i y) = (∑ i, p i y) / ∑ j, q j y := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hqi : q i y = 0
    · rw [hqi, h0 i y hqi]; simp
    · field_simp
  rw [e1] at hj
  calc (∑ i, q i y) * ((∑ i, p i y) / ∑ i, q i y) ^ α
      ≤ (∑ i, q i y) * ∑ i, q i y / (∑ j, q j y) * (p i y / q i y) ^ α := mul_le_mul_of_nonneg_left hj hs
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        field_simp

private theorem renyiMoment_self {α : ℝ} {p : Y → ℝ} (hp : IsLaw p) : renyiMoment α p p = 1 := by
  rw [← hp.2]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : p y = 0
  · simp [h]
  · simp [div_self h]

variable {m : ℕ}

private theorem mixed_law (V : Views m Y) {α β : ℝ} {w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ} (hw : V.IsWeight α β w)
    (i : Fin m) (k : ℕ) (h : Fin k → Y) : IsLaw (V.mixed w i k h) := by
  obtain ⟨⟨h0, h1⟩, -⟩ := (hw i k h).1
  refine ⟨fun y => add_nonneg (mul_nonneg h0 ((V.priv_law i k h).1 y))
    (mul_nonneg (sub_nonneg.2 h1) ((V.pub_law k h).1 y)), ?_⟩
  simp only [Views.mixed, mix]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (V.priv_law i k h).2, (V.pub_law k h).2]
  ring

/-- **The guarantee that Definition 4 gives.** If the output laws satisfy Definition 4, then `T` tokens satisfy `(ε, δ)` with
`ε = T α β + log(1/δ) / (α-1)`. -/
theorem close_of_outputRenyi {α β δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (V : Views m Y)
    {w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ} (hw : V.IsWeight α β w) (hR : V.OutputRenyi w α β) (i : Fin m) (T : ℕ) :
    Close (T * (α * β) + Real.log (1 / δ) / (α - 1)) δ (run (V.fuse w univ) T) (run (V.fuse w (univ.erase i)) T) := by
  have hn : ∀ S k h y, 0 ≤ V.fuse w S k h y := fun S k h y =>
    div_nonneg (sum_nonneg fun j _ => (mixed_law V hw j k h).1 y) (Nat.cast_nonneg _)
  have h := close_run hα hδ (c := (α - 1) * (α * β)) (hn univ) (hn (univ.erase i)) (fun k h => (hR i k h).1)
    (fun k h => (hR i k h).2.1) (fun k h => (hR i k h).2.2) T
  have hα' : α - 1 ≠ 0 := by linarith
  rwa [show T * ((α - 1) * (α * β)) / (α - 1) = T * (α * β) by field_simp] at h

/-- **The reading with fixed positions.** The position of the absent group holds the public law. Then the constraint of
Algorithm 1 gives `(ε, δ)` after `T` tokens with
`ε = T/(α-1) log((m - 1 + e^((α-1) α β)) / m) + log(1/δ)/(α-1)`. -/
theorem close_fuseKeep {α β δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (V : Views m Y) {w : Fin m → ∀ k : ℕ, (Fin k → Y) → ℝ}
    (hw : V.IsWeight α β w) (i : Fin m) (T : ℕ) :
    Close (T * Real.log ((m - 1 + Real.exp ((α - 1) * (α * β))) / m) / (α - 1) + Real.log (1 / δ) / (α - 1)) δ
      (run (V.fuse w univ) T) (run (V.fuseKeep w i) T) := by
  have hm : 0 < m := i.pos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m - 1 + Real.exp ((α - 1) * (α * β))) / (m : ℝ) :=
    div_pos (by have := Real.exp_pos ((α - 1) * (α * β)); linarith) (by linarith)
  -- the laws of the positions for the two documents
  set f : ∀ k : ℕ, (Fin k → Y) → Fin m → Y → ℝ := fun k h j => V.mixed w j k h
  set g : ∀ k : ℕ, (Fin k → Y) → Fin m → Y → ℝ := fun k h j => if j = i then V.pub k h else V.mixed w j k h with hg
  have hf0 : ∀ k h j y, 0 ≤ f k h j y := fun k h j y => (mixed_law V hw j k h).1 y
  have hg0 : ∀ k h j y, 0 ≤ g k h j y := by
    intro k h j y
    simp only [hg]
    split_ifs
    · exact (V.pub_law k h).1 y
    · exact hf0 k h j y
  have hz : ∀ k h j y, f k h j y = 0 ↔ g k h j y = 0 := by
    intro k h j y
    simp only [hg]
    split_ifs with hj
    · subst hj; exact (hw j k h).1.2.1 y
    · rfl
  have ef : V.fuse w univ = fun k h y => (∑ j, f k h j y) / (m : ℝ) := by
    funext k h y; simp [Views.fuse, f]
  have eg : V.fuseKeep w i = fun k h y => (∑ j, g k h j y) / (m : ℝ) := by
    funext k h y
    simp only [Views.fuseKeep, hg]
    congr 1
    exact sum_congr rfl fun j _ => by split_ifs <;> rfl
  -- all positions but one are equal
  have hsum : ∀ F : Fin m → ℝ, F i ≤ Real.exp ((α - 1) * (α * β)) → (∀ j, j ≠ i → F j = 1) →
      (∑ j, F j) / (m : ℝ) ≤ Real.exp (Real.log ((m - 1 + Real.exp ((α - 1) * (α * β))) / m)) := by
    intro F h1 h2
    rw [Real.exp_log hpos, ← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun j hj => h2 j (ne_of_mem_erase hj)]
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pred hm]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [ef, eg]
  refine close_run hα hδ (fun k h y => div_nonneg (sum_nonneg fun j _ => hf0 k h j y) (Nat.cast_nonneg _))
    (fun k h y => div_nonneg (sum_nonneg fun j _ => hg0 k h j y) (Nat.cast_nonneg _)) (fun k h y => ?_)
    (fun k h => ?_) (fun k h => ?_) T
  · have hm0 : (m : ℝ) ≠ 0 := by linarith
    simp only [div_eq_zero_iff, hm0, or_false]
    rw [sum_eq_zero_iff_of_nonneg fun j _ => hf0 k h j y, sum_eq_zero_iff_of_nonneg fun j _ => hg0 k h j y]
    exact forall_congr' fun j => imp_congr_right fun _ => hz k h j y
  · refine (renyiMoment_average_le hm hα.le (hf0 k h) (hg0 k h) fun j y => (hz k h j y).2).trans (hsum _ ?_ ?_)
    · simp only [hg, ite_true]; exact (hw i k h).1.2.2.1
    · intro j hj; simp only [hg, ite_eq_right hj]; exact renyiMoment_self (mixed_law V hw j k h)
  · refine (renyiMoment_average_le hm hα.le (hg0 k h) (hf0 k h) fun j y => (hz k h j y).1).trans (hsum _ ?_ ?_)
    · simp only [hg, ite_true]; exact (hw i k h).1.2.2.2
    · intro j hj; simp only [hg, ite_eq_right hj]; exact renyiMoment_self (mixed_law V hw j k h)

end Valid

/-! ### Two tokens and constant laws -/

section Binary

/-- The law of one token from a vocabulary with two tokens. The rare token `true` has the probability `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private theorem isLaw_bern {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : IsLaw (bern p) :=
  ⟨fun b => by cases b <;> simp [bern] <;> linarith, by simp [bern]⟩

/-- The moment of the order `2` for two bits. -/
theorem renyiMoment_two_bern {x y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    renyiMoment 2 (bern x) (bern y) = 1 + (x - y) ^ 2 / (y * (1 - y)) := by
  have h2 : 1 - y ≠ 0 := by linarith
  have h3 : y ≠ 0 := h0.ne'
  simp only [renyiMoment, finDiv, Fintype.sum_bool, bern, ite_true, Bool.false_eq_true, ite_false, Real.rpow_two]
  field_simp
  ring

private theorem symRenyi_bern {x y r : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (h1 : 1 + (x - y) ^ 2 / (y * (1 - y)) ≤ Real.exp r) (h2 : 1 + (y - x) ^ 2 / (x * (1 - x)) ≤ Real.exp r) :
    SymRenyiLE 2 r (bern x) (bern y) := by
  refine ⟨fun b => ?_, ?_, ?_⟩
  · cases b <;> simp [bern] <;> constructor <;> intro h <;> linarith
  · rw [renyiMoment_two_bern hy0 hy1]; convert h1 using 2; ring
  · rw [renyiMoment_two_bern hx0 hx1]; convert h2 using 2; ring

variable {m : ℕ}

/-- The next-token laws of the examples. They do not depend on the history. The public law gives the rare token the probability
`r`. The group `i₀` gives it the probability `u`, and each other group gives it the probability `g`. -/
def pairViews (i₀ : Fin m) {r u g : ℝ} (hr : 0 < r ∧ r < 1) (hu : 0 < u ∧ u < 1) (hg : 0 < g ∧ g < 1) : Views m Bool where
  pub _ _ := bern r
  priv i _ _ := if i = i₀ then bern u else bern g
  pub_law _ _ := isLaw_bern hr.1 hr.2
  priv_law i _ _ := by
    split_ifs
    · exact isLaw_bern hu.1 hu.2
    · exact isLaw_bern hg.1 hg.2

/-- The weight `1` for each group and each history: no mixing is necessary. -/
def unitWeight : Fin m → ∀ k : ℕ, (Fin k → Bool) → ℝ := fun _ _ _ => 1

private theorem mix_one {Y : Type*} (P R : Y → ℝ) : mix 1 P R = P := by funext y; simp [mix]

/-- If the private laws satisfy the constraint, then Algorithm 1 selects the weight `1`. -/
private theorem isWeight_pair (i₀ : Fin m) {r u g : ℝ} (hr : 0 < r ∧ r < 1) (hu : 0 < u ∧ u < 1) (hg : 0 < g ∧ g < 1)
    {β : ℝ} (h1 : SymRenyiLE 2 (2 * β) (bern u) (bern r)) (h2 : SymRenyiLE 2 (2 * β) (bern g) (bern r)) :
    (pairViews i₀ hr hu hg).IsWeight 2 β unitWeight := by
  intro i k h
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ?_⟩, fun l hl => hl.1.2⟩
  rw [unitWeight, mix_one]
  simp only [pairViews]
  split_ifs
  · exact h1
  · exact h2

private theorem fuse_univ (i₀ : Fin m) {r u g : ℝ} (hr : 0 < r ∧ r < 1) (hu : 0 < u ∧ u < 1) (hg : 0 < g ∧ g < 1) :
    (pairViews i₀ hr hu hg).fuse unitWeight univ = fun _ _ => bern ((u + (m - 1) * g) / m) := by
  funext k h b
  have hm : 0 < m := i₀.pos
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Views.fuse, Views.mixed, unitWeight, mix_one, pairViews]
  rw [← add_sum_erase _ _ (mem_univ i₀), sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]]
  rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred hm]
  cases b <;> simp [bern]
  field_simp
  ring

private theorem fuse_erase_self (hm : 2 ≤ m) (i₀ : Fin m) {r u g : ℝ} (hr : 0 < r ∧ r < 1) (hu : 0 < u ∧ u < 1)
    (hg : 0 < g ∧ g < 1) :
    (pairViews i₀ hr hu hg).fuse unitWeight (univ.erase i₀) = fun _ _ => bern g := by
  funext k h b
  have hm' : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  simp only [Views.fuse, Views.mixed, unitWeight, mix_one, pairViews]
  rw [sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]]
  rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (by omega)]
  field_simp

private theorem fuse_erase_ne (hm : 2 ≤ m) {i i₀ : Fin m} (hi : i ≠ i₀) {r u g : ℝ} (hr : 0 < r ∧ r < 1)
    (hu : 0 < u ∧ u < 1) (hg : 0 < g ∧ g < 1) :
    (pairViews i₀ hr hu hg).fuse unitWeight (univ.erase i) = fun _ _ => bern ((u + (m - 2) * g) / (m - 1)) := by
  funext k h b
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : ((m : ℝ) - 1) ≠ 0 := by linarith
  have hmem : i₀ ∈ univ.erase i := mem_erase.2 ⟨hi.symm, mem_univ _⟩
  simp only [Views.fuse, Views.mixed, unitWeight, mix_one, pairViews]
  rw [← add_sum_erase _ _ hmem, sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)]]
  rw [sum_const, card_erase_of_mem hmem, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm, Nat.cast_pred (by omega)]
  cases b <;> simp [bern]
  field_simp
  ring

/-! ### Probabilities of two events under a product law -/

private theorem run_const {Y : Type*} (p : Y → ℝ) : ∀ (T : ℕ) (x : Fin T → Y), run (fun _ _ => p) T x = ∏ t, p (x t)
  | 0, _ => by simp [run]
  | T + 1, x => by rw [run, run_const p T, Fin.prod_univ_castSucc]; rfl

/-- The event "the rare token appears at least once". -/
def atLeastOnce (T : ℕ) : Finset (Fin T → Bool) := univ.erase fun _ => false

/-- The event "the rare token appears exactly `j` times". -/
def exactly (T j : ℕ) : Finset (Fin T → Bool) := univ.filter fun x => #(univ.filter fun t => x t = true) = j

/-- The probability that the rare token appears at least once. -/
theorem sum_atLeastOnce (p : ℝ) (T : ℕ) :
    ∑ x ∈ atLeastOnce T, run (fun _ _ => bern p) T x = 1 - (1 - p) ^ T := by
  have h1 : ∑ x : Fin T → Bool, run (fun _ _ => bern p) T x = 1 := by
    simp_rw [run_const]
    rw [← Fintype.sum_pow]
    simp [bern]
  have h2 := sum_erase_add (univ : Finset (Fin T → Bool)) (run (fun _ _ => bern p) T) (mem_univ fun _ => false)
  rw [h1, run_const] at h2
  simp only [bern, Bool.false_eq_true, ite_false, prod_const, card_univ, Fintype.card_fin] at h2
  rw [atLeastOnce]
  linarith

/-- The probability that the rare token appears exactly `j` times is the binomial probability `binPoint`. -/
theorem sum_exactly (p : ℝ) (T j : ℕ) : ∑ x ∈ exactly T j, run (fun _ _ => bern p) T x = binPoint T p j := by
  have h1 : ∀ x ∈ exactly T j, run (fun _ _ => bern p) T x = p ^ j * (1 - p) ^ (T - j) := by
    intro x hx
    have hx' : #(univ.filter fun t => x t = true) = j := (mem_filter.1 hx).2
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun t => x t = true)
    rw [card_univ, Fintype.card_fin, hx'] at hc
    rw [run_const]
    simp only [bern]
    rw [prod_ite, prod_const, prod_const, hx']
    congr 2
    omega
  have h2 : #(exactly T j) = T.choose j := by
    rw [show T.choose j = #(powersetCard j (univ : Finset (Fin T))) by simp]
    refine card_bij (fun x _ => univ.filter fun t => x t = true) (fun x hx => ?_) (fun x _ y _ h => ?_) fun s hs => ?_
    · exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩
    · funext t
      have := congrArg (fun s => t ∈ s) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this
    · refine ⟨fun t => decide (t ∈ s), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa using (mem_powersetCard.1 hs).2
      · ext t; simp
  rw [sum_congr rfl h1, sum_const, h2, nsmul_eq_mul, binPoint, mul_assoc]

/-- The two-term Bonferroni bound. -/
private theorem bonferroni {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T ≤ 1 - T * p + T * (T - 1) / 2 * p ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h2 := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h1)
    have h3 : 0 ≤ (T : ℝ) * (T - 1) := by
      rcases T.eq_zero_or_pos with rfl | h
      · simp
      · have : (1 : ℝ) ≤ T := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have h4 := mul_nonneg h3 (pow_nonneg h0 3)
    rw [pow_succ]
    push_cast
    nlinarith

private theorem atLeastOnce_value_ge {ε B P Q : ℝ} (hB : Real.exp ε ≤ B) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (T : ℕ) : T * P - T * (T - 1) / 2 * P ^ 2 - B * (T * Q) ≤
      eventValue ε (run (fun _ _ => bern P) T) (run (fun _ _ => bern Q) T) (atLeastOnce T) := by
  rw [eventValue, sum_atLeastOnce, sum_atLeastOnce]
  have h1 := bonferroni hP0 hP1 T
  have h2 := one_add_mul_le_pow (a := -Q) (by linarith) T
  rw [← sub_eq_add_neg] at h2
  have h3 : 1 - (1 - Q) ^ T ≤ T * Q := by linarith
  have h4 : 0 ≤ 1 - (1 - Q) ^ T := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  have h5 := mul_le_mul hB h3 h4 ((Real.exp_pos ε).le.trans hB)
  linarith

private theorem exactly_value_ge {ε B P Q : ℝ} (hB : Real.exp ε ≤ B) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (T j : ℕ) :
    T.choose j * P ^ j * (1 - (T - j : ℕ) * P) - B * (T.choose j * Q ^ j) ≤
      eventValue ε (run (fun _ _ => bern P) T) (run (fun _ _ => bern Q) T) (exactly T j) := by
  rw [eventValue, sum_exactly, sum_exactly, binPoint, binPoint]
  have h1 := one_add_mul_le_pow (a := -P) (by linarith) (T - j)
  rw [← sub_eq_add_neg] at h1
  have h2 : (T.choose j : ℝ) * P ^ j * (1 - (T - j : ℕ) * P) ≤ T.choose j * P ^ j * (1 - P) ^ (T - j) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h0 : 0 ≤ (T.choose j : ℝ) * Q ^ j := by positivity
  have h3 : (T.choose j : ℝ) * Q ^ j * (1 - Q) ^ (T - j) ≤ T.choose j * Q ^ j :=
    mul_le_of_le_one_right h0 (pow_le_one₀ (by linarith) (by linarith))
  have h4 := mul_le_mul hB h3 (mul_nonneg h0 (pow_nonneg (by linarith) _)) ((Real.exp_pos ε).le.trans hB)
  linarith

end Binary

/-! ### Rational bounds for the exponential function -/

private theorem exp_two_hundredths : (1.020201 : ℝ) ≤ Real.exp (2 * 0.01) := by
  refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (Real.exp_pos _).le ?_
  rw [← Real.exp_nat_mul]
  refine le_trans ?_ (le_of_lt (lt_of_lt_of_eq Real.exp_one_gt_d9 (by norm_num)))
  norm_num

private theorem exp_four_hundredths : Real.exp (4 * (2 - 1) * 0.01) ≤ 1.0408108 := by
  refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  refine le_trans (le_of_lt (lt_of_eq_of_lt (by norm_num) Real.exp_one_lt_d9)) ?_
  norm_num

/-- `e^11.49 ≤ 98000`. -/
theorem exp_le_98000 : Real.exp 11.49 ≤ 98000 := by
  have h1 : Real.exp 11 ≤ 59875 := by
    rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans ?_
    norm_num
  have h2 : Real.exp 0.49 ≤ 1.6324 := by
    refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((100 : ℕ) : ℝ) * 0.49 = (49 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _).trans ?_
    norm_num
  rw [show (11.49 : ℝ) = 11 + 0.49 by norm_num, Real.exp_add]
  refine (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)).trans ?_
  norm_num

private theorem pow_nine_hundred_le {x a b : ℝ} (hx : 0 ≤ x) (h1 : x ^ 30 ≤ a) (h2 : a ^ 30 ≤ b) : x ^ 900 ≤ b := by
  rw [show 900 = 30 * 30 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) h1 _).trans h2

private theorem exp_printedEps {n : ℕ} (T : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (printedEps n T 2 0.01 δ) = ((n - 1 + Real.exp (4 * (2 - 1) * 0.01)) / n) ^ T / δ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n - 1 + Real.exp (4 * (2 - 1) * 0.01)) / (n : ℝ) :=
    div_pos (by have := Real.exp_pos (4 * (2 - 1) * 0.01); linarith) (by linarith)
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1] at hpos ⊢
  rw [printedEps, h1, div_one, div_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos, Real.exp_log (by positivity),
    mul_one_div]

/-- The likelihood multiplier of the printed `ε` for `m = 8`, `T = 900`, `α = 2`, `β = 0.01` is at most `98 / δ`. -/
theorem exp_printedEps_eight {δ : ℝ} (hδ : 0 < δ) : Real.exp (printedEps 8 900 2 0.01 δ) ≤ 98 / δ := by
  rw [exp_printedEps 900 (by norm_num) hδ]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have h0 := Real.exp_pos (4 * (2 - 1) * 0.01)
  have h : (((8 : ℕ) : ℝ) - 1 + Real.exp (4 * (2 - 1) * 0.01)) / (8 : ℕ) ≤ 1.00510135 := by
    have := exp_four_hundredths
    push_cast; linarith
  exact (pow_le_pow_left₀ (by push_cast; linarith) h 900).trans
    (pow_nine_hundred_le (a := 1.16493) (by norm_num) (by norm_num) (by norm_num))

/-- The same with the count `m = 7` of the smaller document: at most `188 / δ`. -/
theorem exp_printedEps_seven {δ : ℝ} (hδ : 0 < δ) : Real.exp (printedEps 7 900 2 0.01 δ) ≤ 188 / δ := by
  rw [exp_printedEps 900 (by norm_num) hδ]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have h0 := Real.exp_pos (4 * (2 - 1) * 0.01)
  have h : (((7 : ℕ) : ℝ) - 1 + Real.exp (4 * (2 - 1) * 0.01)) / (7 : ℕ) ≤ 1.0058302 := by
    have := exp_four_hundredths
    push_cast; linarith
  exact (pow_le_pow_left₀ (by push_cast; linarith) h 900).trans
    (pow_nine_hundred_le (a := 1.19056) (by norm_num) (by norm_num) (by norm_num))

/-! ### The example for Algorithm 1 -/

/-- Eight groups. The probabilities of the rare token are `10⁻⁶` (public), `0.00014313` (the group `0`) and `4.95 · 10⁻¹¹`
(each other group). -/
noncomputable def algViews : Views 8 Bool :=
  pairViews 0 (r := 0.000001) (u := 0.00014313) (g := 0.0000000000495) (by norm_num) (by norm_num) (by norm_num)

/-- The two private laws satisfy the constraint of Algorithm 1 with `α = 2`, `β = 0.01` (four inequalities), so Algorithm 1
selects the weight `1` for each group. -/
theorem algViews_isWeight : algViews.IsWeight 2 0.01 unitWeight := by
  have h := exp_two_hundredths
  refine isWeight_pair 0 _ _ _ ?_ ?_ <;>
  refine symRenyi_bern (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_trans ?_ h) (le_trans ?_ h) <;>
  norm_num

/-- The law of the next token for the full document. -/
theorem algViews_full : algViews.fuse unitWeight univ = fun _ _ => bern 0.0000178912933125 := by
  rw [algViews, fuse_univ]
  norm_num

/-- The law of the next token after the deletion of the group `0`. -/
theorem algViews_deleted : algViews.fuse unitWeight (univ.erase 0) = fun _ _ => bern 0.0000000000495 := by
  rw [algViews, fuse_erase_self (by norm_num)]

/-- The example does not satisfy Definition 4: the moment of the output laws is more than `7.4`, and `e^0.02 < 1.03`. -/
theorem algViews_output_moment (k : ℕ) (h : Fin k → Bool) :
    7.4 < renyiMoment 2 (algViews.fuse unitWeight univ k h) (algViews.fuse unitWeight (univ.erase 0) k h) := by
  rw [algViews_full, algViews_deleted, renyiMoment_two_bern (by norm_num) (by norm_num)]
  norm_num

/-- The example for Algorithm 1 is outside the premise of Theorem 4. -/
theorem algViews_not_outputRenyi : ¬ algViews.OutputRenyi unitWeight 2 0.01 := by
  intro h
  have h1 := (h 0 0 Fin.elim0).2.1
  have h2 := algViews_output_moment 0 Fin.elim0
  have h3 : Real.exp ((2 - 1) * (2 * 0.01)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
  linarith [Real.exp_one_lt_d9]

/-- The value of the event for each `ε`: at least `900 P - C(900, 2) P² - e^ε · 900 Q`. -/
private theorem alg_value_ge {ε B : ℝ} (hB : Real.exp ε ≤ B) :
    900 * 0.0000178912933125 - 404550 * 0.0000178912933125 ^ 2 - B * (900 * 0.0000000000495) ≤
      eventValue ε (run (algViews.fuse unitWeight univ) 900) (run (algViews.fuse unitWeight (univ.erase 0)) 900)
        (atLeastOnce 900) := by
  rw [algViews_full, algViews_deleted]
  refine le_of_eq_of_le ?_ (atLeastOnce_value_ge hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) 900)
  push_cast
  ring

/-- **The event in the example for Algorithm 1.** After `900` tokens, at `ε = 11.49`, the event "the rare token appears at least
once" has the value `P(E) - e^ε Q(E) > 0.0116`. The paper reports `δ = 0.001`. -/
theorem algorithm_value_gt :
    0.0116 < eventValue 11.49 (run (algViews.fuse unitWeight univ) 900)
      (run (algViews.fuse unitWeight (univ.erase 0)) 900) (atLeastOnce 900) :=
  lt_of_lt_of_le (by norm_num) (alg_value_ge exp_le_98000)

/-- The same at the exact printed `ε` (`11.487...`). -/
theorem algorithm_value_gt_printedEps :
    0.0116 < eventValue (printedEps 8 900 2 0.01 0.001) (run (algViews.fuse unitWeight univ) 900)
      (run (algViews.fuse unitWeight (univ.erase 0)) 900) (atLeastOnce 900) :=
  lt_of_lt_of_le (by norm_num) (alg_value_ge (exp_printedEps_eight (by norm_num)))

/-- The same when the formula uses the count `m = 7` of the smaller document (`ε = 12.139...`). -/
theorem algorithm_value_gt_seven :
    0.0075 < eventValue (printedEps 7 900 2 0.01 0.001) (run (algViews.fuse unitWeight univ) 900)
      (run (algViews.fuse unitWeight (univ.erase 0)) 900) (atLeastOnce 900) :=
  lt_of_lt_of_le (by norm_num) (alg_value_ge (exp_printedEps_seven (by norm_num)))

/-- **The guarantee of Algorithm 1 as printed fails under the deletion of a group**, for `m = 8`, `T = 900`, `α = 2`,
`β = 0.01`, `δ = 0.001`, at the printed `ε` and also at the rounded value `11.49`. -/
theorem not_algorithmGuarantee :
    ¬ AlgorithmGuarantee Bool 8 900 2 0.01 (printedEps 8 900 2 0.01 0.001) 0.001 ∧
      ¬ AlgorithmGuarantee Bool 8 900 2 0.01 11.49 0.001 := by
  constructor <;> intro h
  · have h1 := (h algViews unitWeight algViews_isWeight 0 (atLeastOnce 900)).1
    have h2 := algorithm_value_gt_printedEps
    norm_num at h1 h2
    linarith
  · have h1 := (h algViews unitWeight algViews_isWeight 0 (atLeastOnce 900)).1
    have h2 := algorithm_value_gt
    norm_num at h1 h2
    linarith

/-! ### The example for Theorem 4 with its premise -/

/-- Eight groups. The probabilities of the rare token are `10⁻⁶` (public), `0.00014` (the group `0`) and `1.6 · 10⁻⁸`
(each other group). -/
noncomputable def condViews : Views 8 Bool :=
  pairViews 0 (r := 0.000001) (u := 0.00014) (g := 0.000000016) (by norm_num) (by norm_num) (by norm_num)

/-- Algorithm 1 selects the weight `1` for each group. -/
theorem condViews_isWeight : condViews.IsWeight 2 0.01 unitWeight := by
  have h := exp_two_hundredths
  refine isWeight_pair 0 _ _ _ ?_ ?_ <;>
  refine symRenyi_bern (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_trans ?_ h) (le_trans ?_ h) <;>
  norm_num

/-- The law of the next token for the full document. -/
theorem condViews_full : condViews.fuse unitWeight univ = fun _ _ => bern 0.000017514 := by
  rw [condViews, fuse_univ]
  norm_num

/-- The law of the next token after the deletion of the group `0`. -/
theorem condViews_deleted : condViews.fuse unitWeight (univ.erase 0) = fun _ _ => bern 0.000000016 := by
  rw [condViews, fuse_erase_self (by norm_num)]

/-- **The example satisfies Definition 4**, for the deletion of each of the eight groups and for each history. -/
theorem condViews_outputRenyi : condViews.OutputRenyi unitWeight 2 0.01 := by
  have h := exp_two_hundredths
  intro i k t
  rw [condViews_full]
  by_cases hi : i = 0
  · subst hi
    rw [condViews_deleted]
    refine symRenyi_bern (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_trans ?_ h) (le_trans ?_ h) <;>
    norm_num
  · rw [condViews, fuse_erase_ne (by norm_num) hi]
    refine symRenyi_bern (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_trans ?_ h) (le_trans ?_ h) <;>
    norm_num

/-- The value of the event "exactly three" for each `ε`: at least `C(900, 3) P³ (1 - 897 P) - e^ε C(900, 3) Q³`. -/
private theorem cond_value_ge {ε B : ℝ} (hB : Real.exp ε ≤ B) :
    121095300 * 0.000017514 ^ 3 * (1 - 897 * 0.000017514) - B * (121095300 * 0.000000016 ^ 3) ≤
      eventValue ε (run (condViews.fuse unitWeight univ) 900) (run (condViews.fuse unitWeight (univ.erase 0)) 900)
        (exactly 900 3) := by
  have hc : Nat.choose 900 3 = 121095300 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  rw [condViews_full, condViews_deleted]
  refine le_of_eq_of_le ?_ (exactly_value_ge hB (by norm_num) (by norm_num) (by norm_num) (by norm_num) 900 3)
  rw [hc]
  norm_num

/-- **The event in the example for Theorem 4.** For `δ = 3 · 10⁻⁷` and the printed `ε`, the event "the rare token appears exactly
three times" has the value `P(E) - e^ε Q(E) > 4.78 · 10⁻⁷ > δ`. -/
theorem conditional_value_gt :
    0.000000478 < eventValue (printedEps 8 900 2 0.01 0.0000003) (run (condViews.fuse unitWeight univ) 900)
      (run (condViews.fuse unitWeight (univ.erase 0)) 900) (exactly 900 3) := by
  have h1 := cond_value_ge (exp_printedEps_eight (δ := 0.0000003) (by norm_num))
  exact lt_of_lt_of_le (by norm_num) h1

/-- The same when the formula uses the count `m = 7` of the smaller document. The value is still more than `δ`. -/
theorem conditional_value_gt_seven :
    0.000000329 < eventValue (printedEps 7 900 2 0.01 0.0000003) (run (condViews.fuse unitWeight univ) 900)
      (run (condViews.fuse unitWeight (univ.erase 0)) 900) (exactly 900 3) := by
  have h1 := cond_value_ge (exp_printedEps_seven (δ := 0.0000003) (by norm_num))
  exact lt_of_lt_of_le (by norm_num) h1

/-- **The formula of Theorem 4 as printed fails under its premise, Definition 4**, for `m = 8`, `T = 900`, `α = 2`, `β = 0.01`,
`δ = 3 · 10⁻⁷`. -/
theorem not_conditionalGuarantee :
    ¬ ConditionalGuarantee Bool 8 900 2 0.01 (printedEps 8 900 2 0.01 0.0000003) 0.0000003 := by
  intro h
  have h1 := (h condViews unitWeight condViews_isWeight condViews_outputRenyi 0 (exactly 900 3)).1
  have h2 := conditional_value_gt
  norm_num at h1 h2
  linarith

/-! ### The reason: a ball of a fixed order does not control two mixtures -/

/-- The parameters for `output_moment_unbounded`: `u ≈ s`, `r = s²`, `g ≈ s⁴` for a small `s`. -/
private theorem unbounded_params {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) (B : ℝ) :
    ∃ u r g : ℝ, (0 < u ∧ u < 1) ∧ (0 < r ∧ r < 1) ∧ (0 < g ∧ g < 1) ∧
      1 + (u - r) ^ 2 / (r * (1 - r)) ≤ Real.exp (2 * β) ∧ 1 + (r - u) ^ 2 / (u * (1 - u)) ≤ Real.exp (2 * β) ∧
      1 + (g - r) ^ 2 / (r * (1 - r)) ≤ Real.exp (2 * β) ∧ 1 + (r - g) ^ 2 / (g * (1 - g)) ≤ Real.exp (2 * β) ∧
      |B| + 1 ≤ ((u - g) / m) ^ 2 / (g * (1 - g)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  -- a number `c ≤ 1` below the slack of the constraint
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 + c ≤ Real.exp (2 * β) := by
    have := Real.add_one_le_exp (2 * β)
    exact ⟨min (2 * β) 1, lt_min (by linarith) one_pos, min_le_right _ _, by linarith [min_le_left (2 * β) 1]⟩
  have hD : (0 : ℝ) < 32 * m ^ 2 * (|B| + 1) := by positivity
  have hD1 : (32 : ℝ) ≤ 32 * m ^ 2 * (|B| + 1) := by nlinarith [abs_nonneg B, sq_nonneg (m : ℝ)]
  -- the small parameter
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s * (32 * m ^ 2 * (|B| + 1)) = c ^ 3 :=
    ⟨c ^ 3 / (32 * m ^ 2 * (|B| + 1)), by positivity, by field_simp⟩
  have hsc : s ≤ c / 32 := by
    have h1 : s * 32 ≤ c ^ 3 := by rw [← hs]; gcongr
    have h2 : c ^ 3 ≤ c := by simpa using pow_le_of_le_one hc0.le hc1 (n := 3) (by norm_num)
    linarith
  have hs1 : s ≤ 1 / 32 := by linarith
  have hss : s ^ 2 ≤ c * s / 32 := by nlinarith
  have hss' : s ^ 2 ≤ 1 / 32 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = c / 2 * s := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 / c * s ^ 4 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgc : c * g = 2 * r ^ 2 := by rw [hg, hr]; field_simp
  have hgr : g ≤ r := by
    have h1 : 2 * r ≤ c := by nlinarith
    have h2 : c * g ≤ c * r := by rw [hgc]; nlinarith
    exact le_of_mul_le_mul_left h2 hc0
  have hru : 2 * r ≤ u := by rw [hu]; linarith
  have hu1 : u ≤ 1 / 32 := by rw [hu]; nlinarith
  have huc : u ≤ c / 64 := by
    have := mul_le_mul_of_nonneg_left hs1 hc0.le
    rw [hu]; linarith
  have hr1 : r ≤ 1 / 32 := hr ▸ hss'
  have hrc : r ≤ c / 32 := by
    have := mul_le_mul_of_nonneg_left hs1 hc0.le
    rw [hr]; linarith
  have hur : u ^ 2 = c ^ 2 / 4 * r := by rw [hu, hr]; ring
  have hcell : ∀ {x y : ℝ}, 0 < y → y < 1 → (x - y) ^ 2 ≤ c * (y * (1 - y)) →
      1 + (x - y) ^ 2 / (y * (1 - y)) ≤ Real.exp (2 * β) := by
    intro x y h0 h1 h
    have := (div_le_iff₀ (mul_pos h0 (sub_pos.2 h1))).2 h
    linarith
  refine ⟨u, r, g, ⟨hu0, by linarith⟩, ⟨hr0, by linarith⟩, ⟨hg0, by linarith⟩, hcell hr0 (by linarith) ?_,
    hcell hu0 (by linarith) ?_, hcell hr0 (by linarith) ?_, hcell hg0 (by linarith) ?_, ?_⟩
  · have h1 : (u - r) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : c * (c * r) ≤ 1 * (c * r) := by gcongr
    have h3 : c * r * r ≤ c * r * (1 / 32) := by gcongr
    linarith [mul_pos hc0 hr0]
  · have h1 : (r - u) ^ 2 ≤ u ^ 2 := by
      linarith [mul_nonneg hr0.le (by linarith : 0 ≤ 2 * u - r)]
    have h2 : u * u ≤ c / 64 * u := by gcongr
    have h3 : c * u * u ≤ c * u * (1 / 32) := by gcongr
    linarith [mul_pos hc0 hu0]
  · have h1 : (g - r) ^ 2 ≤ r ^ 2 := by
      linarith [mul_nonneg hg0.le (by linarith : 0 ≤ 2 * r - g)]
    have h2 : r * r ≤ c / 32 * r := by gcongr
    have h3 : c * r * r ≤ c * r * (1 / 32) := by gcongr
    linarith [mul_pos hc0 hr0]
  · have h1 : (r - g) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : c * g * g ≤ c * g * (1 / 32) := by
      gcongr
      linarith
    linarith [mul_pos hc0 hg0]
  · -- the square of the difference is at least `u² / (4 m²)`
    have h1 : (u / 2) ^ 2 ≤ (u - g) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [le_div_iff₀ (mul_pos hg0 (sub_pos.2 (by linarith : g < 1))), div_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h1
    have h3 : (|B| + 1) * (g * (1 - g)) * m ^ 2 ≤ (|B| + 1) * g * m ^ 2 := by
      have : g * (1 - g) ≤ g := by nlinarith
      have h0 : 0 ≤ |B| + 1 := by positivity
      gcongr
    refine h3.trans ?_
    have h4 : c * ((|B| + 1) * g * m ^ 2) = s ^ 3 * c ^ 3 / 16 := by
      linear_combination (|B| + 1) * (m : ℝ) ^ 2 * hgc + 2 * (|B| + 1) * (m : ℝ) ^ 2 * (r + s ^ 2) * hr + s ^ 3 / 16 * hs
    have h5 : c * (u / 2) ^ 2 = s ^ 2 * c ^ 3 / 16 := by rw [hu]; ring
    have h6 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
    refine le_of_mul_le_mul_left ?_ hc0
    rw [h4, h5]
    gcongr

/-- **A ball of the order two does not bound the divergence between two mixtures.** For each number `m ≥ 2` of groups, each budget
`β > 0` and each number `B`, there are next-token laws for which Algorithm 1 selects the weight `1` for each group, and the
moment of the order two between the output laws before and after the deletion of a group is more than `B`. -/
theorem output_moment_unbounded {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 0 < β) (B : ℝ) :
    ∃ (V : Views m Bool) (w : Fin m → ∀ k : ℕ, (Fin k → Bool) → ℝ) (i : Fin m), V.IsWeight 2 β w ∧
      ∀ k h, B < renyiMoment 2 (V.fuse w univ k h) (V.fuse w (univ.erase i) k h) := by
  obtain ⟨u, r, g, hu, hr, hg, h1, h2, h3, h4, h5⟩ := unbounded_params hm hβ B
  refine ⟨pairViews ⟨0, by omega⟩ hr hu hg, unitWeight, ⟨0, by omega⟩, isWeight_pair _ hr hu hg
    (symRenyi_bern hu.1 hu.2 hr.1 hr.2 h1 h2) (symRenyi_bern hg.1 hg.2 hr.1 hr.2 h3 h4), fun k h => ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  rw [fuse_univ, fuse_erase_self hm, renyiMoment_two_bern hg.1 hg.2]
  have e1 : (u + (m - 1) * g) / m - g = (u - g) / m := by field_simp; ring
  rw [e1]
  linarith [le_abs_self B]

end DPFusion

end DPLean
