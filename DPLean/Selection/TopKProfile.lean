import DPLean.Selection.NucleusProfile

/-!
# Top-k truncated softmax sampling: the worst-case profile for every `ε ≥ 0`

**The setting.** One token is sampled by softmax from `V` candidates. The scores, after the division by the temperature, are in the
box `[0, a]`. Two neighbouring score vectors differ by at most `b` in each coordinate (`BoxAdj a b s s'`). Top-`k` sampling keeps `k`
items with the largest scores (`IsTopK`) and samples from the renormalised softmax law on them (`truncLaw`). The kept set depends on
the private scores. `DPLean.Selection.Nucleus` shows: for `0 < b ≤ a` and `1 ≤ k ≤ V / 2` the two kept sets can be disjoint, so the
worst-case value is `1` for every `ε`. This file treats `V / 2 < k ≤ V` and `b > 0`. The case `k = V` is softmax without truncation.

Write `E = e^b`, `λ = (V - k) / k` (`topKShare`), `D = 1 + (E² - 1) λ` (`topKTilt`) and `ε₀ = 2 log (E / D)` (`topKCut`). The
envelope `topKDelta b λ ε` is

* `(E - e^(ε/2))² / (E² - 1) + λ e^ε` for `ε ≤ ε₀`,
* `λ E² / D` for `ε ≥ ε₀` (the plateau, `topKPlateau`).

Here `ε₀` can be negative (if `D > E`). For `ε ≥ 0` the first branch applies only if `D ≤ E` and `ε ≤ ε₀`. The plateau applies for each
`ε ≥ max 0 ε₀`; if `D ≥ E`, this includes `ε = 0`. (Do not put `max 0 ε₀` in the place of `ε₀` in the first condition: for `D > E` the
first expression at `ε = 0` is not the plateau.)

**The results.**

* The function: the branches agree at `ε₀` (`topKDelta_cut`), `continuous_topKDelta`, `antitone_topKDelta`. It is `1 - λ` times the
  nucleus profile formula with the target mass `1 - λ` (`topKDelta_eq_nucleusDelta`). This is an identity of formulas for each
  `λ < 1`. For `2 b ≤ a` and `E / (1 + E) < 1 - λ < 1` (that is, `λ > 0` and `D < E`) the nucleus formula is the least upper bound for
  nucleus sampling over all finite vocabularies (`isLUB_nucleusValues`). At the boundary `1 - λ = E / (1 + E)` the formula is `1`, and
  disjoint nuclei attain `1` for an even positive number of candidates and `b ≤ a` (`exists_disjoint_nuclei_iff`). The identity does not
  say that the two mechanisms are equivalent.
* **Upper bound** (`trunc_profile_le_topKDelta`): for each `V`, each `k` with `V / 2 < k ≤ V`, each `a`, any two neighbours, any top-`k`
  sets (each choice inside ties), each event `S` and each `ε ≥ 0`: `P(S) - e^ε Q(S) ≤ topKDelta b λ ε`.
* **The plateau is attained** (`isGreatest_topKPlateau`): if `2 b ≤ a`, then for each `ε ≥ max 0 ε₀` the largest value is `λ E² / D`.
  The two kept sets may use different choices inside ties here. `exists_eq_topKPlateau_tieOrder`: for each fixed public
  ranking of the items that resolves the ties, the same value is also attained if `2 b ≤ a`. So such a rule does not make this worst
  case smaller.
* **Coarse truncation** (`isGreatest_topKPlateau_of_card`): if `k ≤ V (E + 1) / (E + 2)` and `2 b ≤ a`, the exact worst-case `δ` is the
  same number for every `ε ≥ 0`.
* **Below `ε₀`** (`0 ≤ ε ≤ ε₀`, `2 b ≤ a`): the envelope is attained if `k (E / e^(ε/2) - 1) / (E² - 1)` is an integer
  (`isGreatest_topKDelta_of_integer`).
* **Sharpness for a fixed ratio**: if `2 b ≤ a`, then for each `ε ≥ 0` the envelope is the least upper bound over the pairs
  `(m V, m k)`, `m ≥ 1`, with the same `λ` (`isLUB_topKValues`), and the profiles of these pairs tend to it as `m → ∞`
  (`tendsto_topKProfile`).

**The proof.** Upper bound: it is sufficient to study the event that contains all lost items and no gained item. Scale the weights
so that the smallest kept weight of the first input is `1`. Let `u` be the mean weight, under the second input and after a factor
`E`, of the shared items in the event. If the event has no shared item, put `u = E²`. The order of the scores gives: each lost
weight is at most `min u E²`. The shared items outside the event have a total weight `w` that is at least their number. With
`h(x) = x / (x + E² (1 - x))` and `d = l / (l + p + w) ≤ λ` (`l` lost items, `p` shared items in the event) the reduction gives an upper
bound `P` of the first event probability and a lower bound `Q` of the second one, with `Q ≥ h(P - d)` or `Q + d ≥ h(P)`
(`two_transforms`). For `1 ≤ u ≤ E²` a weighted algebraic identity shows that at least one of the two inequalities holds. For
`u ≥ E²` the second one follows directly. The two inequalities give the first branch by a square, and the plateau by the monotonicity in
`ε`, or by a direct estimate at `ε = 0` if `D ≥ E`. Sharpness: the first scores are `2 b` on `n` items (the `V - k` lost items and
`n + k - V` shared items) and `0` on the others; all second scores are `b` (`exists_topK_witness`). The choice `n = V - k` gives the
plateau.

**Limits.** One token. Pure score box and worst case over score vectors; no statement depends on the data. The witnesses need
`2 b ≤ a`; for `a < 2 b` the file has only the upper bound. The witnesses use ties at the boundary of the kept set. Below `ε₀` the
finite value can be smaller than the envelope. A numerical example: on the score grid `{0, b, 2 b}⁴` with `V = 4`, `k = 3`, `e^b = 3/2`,
`ε = 0`, and with each admissible choice inside ties, the largest tested value was `0.529412`, and the envelope is `0.533333`. This
calculation is on a finite grid and is separate from the Lean theorems. The audit report `reviews/codex_scan8_lean_audit_b2.md`
(Section 2.6) shows on paper that the maximum over all continuous scores is also `9/17` here, strictly below the envelope `8/15`.

**Earlier work.** The loss of the support under top-k truncation is known (InvisibleInk, arXiv 2507.02974, Section 4), and the
instability of the kept set also (arXiv 2402.05864, Appendix B.2). The term `(E - e^(ε/2))² / (E² - 1)` is for `0 ≤ ε ≤ 2 b` the tight
profile over the mechanisms with bounded range `2 b` (arXiv 2610.17249, Theorem 3.1). The disjoint top-k sets for `k ≤ V / 2` are in
`DPLean.Selection.Nucleus`. The functional form is inherited from `DPLean.Selection.NucleusProfile` by the identity
`topKDelta b λ ε = (1 - λ) * nucleusDelta b (1 - λ) ε`. The plateau for large `ε` was already in our earlier analysis (on paper). This
file adds the upper bound for top-k sampling for every `ε ≥ 0`, the transition point, the attainment for finite vocabularies and the
sharpness for a growing vocabulary. In a search until 24 December 2026 we did not find these results together in the published literature.
-/

open Finset Filter Topology

namespace DPLean

/-! ### The profile function -/

/-- The number `D = 1 + (e^(2b) - 1) λ`. -/
noncomputable def topKTilt (b lam : ℝ) : ℝ := 1 + (Real.exp b ^ 2 - 1) * lam

/-- The transition point `2 log (e^b / D)`. It is negative if `D > e^b`; then the profile is constant on `ε ≥ 0`. -/
noncomputable def topKCut (b lam : ℝ) : ℝ := 2 * Real.log (Real.exp b / topKTilt b lam)

/-- The plateau `λ e^(2b) / D`. -/
noncomputable def topKPlateau (b lam : ℝ) : ℝ := lam * Real.exp b ^ 2 / topKTilt b lam

/-- The envelope of top-`k` sampling, for `λ = (V - k) / k` and `ε ≥ 0`. -/
noncomputable def topKDelta (b lam ε : ℝ) : ℝ :=
  if ε ≤ topKCut b lam then
    (Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + lam * Real.exp ε
  else topKPlateau b lam

/-- The ratio `λ = (V - k) / k`: the number of removed candidates divided by the number of kept candidates. -/
noncomputable def topKShare (V k : ℕ) : ℝ := ((V : ℝ) - k) / k

section Profile

variable {b lam ε : ℝ}

theorem topKShare_nonneg {V k : ℕ} (hkV : k ≤ V) : 0 ≤ topKShare V k :=
  div_nonneg (sub_nonneg.2 (by exact_mod_cast hkV)) (Nat.cast_nonneg k)

theorem topKShare_lt_one {V k : ℕ} (hk : V < 2 * k) : topKShare V k < 1 := by
  have h1 : (V : ℝ) < 2 * k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [topKShare, div_lt_one h2]
  linarith

theorem topKTilt_eq_nucleusTilt (b lam : ℝ) : topKTilt b lam = nucleusTilt b (1 - lam) := by
  rw [topKTilt, nucleusTilt]
  ring

theorem topKCut_eq_nucleusCut (b lam : ℝ) : topKCut b lam = nucleusCut b (1 - lam) := by
  rw [topKCut, nucleusCut, topKTilt_eq_nucleusTilt]

theorem topKPlateau_eq_nucleusPlateau (hl1 : lam < 1) :
    topKPlateau b lam = (1 - lam) * nucleusPlateau b (1 - lam) := by
  have h : 1 - lam ≠ 0 := by linarith
  rw [topKPlateau, nucleusPlateau, topKTilt_eq_nucleusTilt, sub_sub_cancel, ← mul_div_assoc, mul_div_mul_left _ _ h,
    mul_comm lam]

/-- **The relation with nucleus sampling.** The envelope of top-`k` sampling is `1 - λ` times the profile of nucleus sampling
with the target mass `1 - λ`. This is an identity of the two formulas, for each `λ < 1`. The nucleus formula describes nucleus sampling
only above the failure threshold, `1 - λ > e^b / (1 + e^b)`. -/
theorem topKDelta_eq_nucleusDelta (hl1 : lam < 1) (ε : ℝ) :
    topKDelta b lam ε = (1 - lam) * nucleusDelta b (1 - lam) ε := by
  have h : 1 - lam ≠ 0 := by linarith
  rw [topKDelta, nucleusDelta, ← topKCut_eq_nucleusCut]
  split_ifs
  · rw [mul_div_cancel₀ _ h, sub_sub_cancel, mul_comm lam]
  · exact topKPlateau_eq_nucleusPlateau hl1

theorem topKTilt_pos (hb : 0 ≤ b) (hl0 : 0 ≤ lam) : 0 < topKTilt b lam := by
  have h : 0 ≤ Real.exp b ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ (Real.one_le_exp hb))
  unfold topKTilt
  positivity

/-- **The two branches agree at the transition point.** -/
theorem topKDelta_cut (hb : 0 < b) (hl0 : 0 ≤ lam) (hl1 : lam < 1) :
    (Real.exp b - Real.exp (topKCut b lam / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + lam * Real.exp (topKCut b lam) =
      topKPlateau b lam := by
  have h : 1 - lam ≠ 0 := by linarith
  have h1 := nucleusDelta_cut (b := b) (π := 1 - lam) hb (by linarith) (by linarith)
  rw [topKPlateau_eq_nucleusPlateau hl1, ← h1, mul_div_cancel₀ _ h, sub_sub_cancel, topKCut_eq_nucleusCut,
    mul_comm lam]

/-- The first branch. -/
theorem topKDelta_of_le_cut (hε : ε ≤ topKCut b lam) :
    topKDelta b lam ε =
      (Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + lam * Real.exp ε := by
  rw [topKDelta, ite_eq_left hε]

/-- From the transition point on, the envelope is the plateau. -/
theorem topKDelta_of_cut_le (hb : 0 < b) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hε : topKCut b lam ≤ ε) :
    topKDelta b lam ε = topKPlateau b lam := by
  rcases hε.eq_or_lt with rfl | h
  · rw [topKDelta_of_le_cut le_rfl, topKDelta_cut hb hl0 hl1]
  · rw [topKDelta, ite_eq_right h.not_ge]

/-- The envelope is a continuous function of `ε`. -/
theorem continuous_topKDelta (hb : 0 < b) (hl0 : 0 ≤ lam) (hl1 : lam < 1) : Continuous (topKDelta b lam) := by
  rw [show topKDelta b lam = fun ε => (1 - lam) * nucleusDelta b (1 - lam) ε from
    funext (topKDelta_eq_nucleusDelta hl1)]
  exact continuous_const.mul (continuous_nucleusDelta hb (by linarith) (by linarith))

/-- The envelope does not increase with `ε`. -/
theorem antitone_topKDelta (hb : 0 < b) (hl0 : 0 ≤ lam) (hl1 : lam < 1) : Antitone (topKDelta b lam) := by
  intro x y hxy
  rw [topKDelta_eq_nucleusDelta hl1, topKDelta_eq_nucleusDelta hl1]
  exact mul_le_mul_of_nonneg_left (antitone_nucleusDelta hb (by linarith) (by linarith) hxy) (by linarith)

/-- The transition point is at most `0` if and only if `D ≥ e^b`. -/
theorem topKCut_nonpos_iff (hb : 0 ≤ b) (hl0 : 0 ≤ lam) : topKCut b lam ≤ 0 ↔ Real.exp b ≤ topKTilt b lam := by
  have hD := topKTilt_pos hb hl0
  rw [topKCut, ← div_le_one hD, ← Real.log_nonpos_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The condition `D ≥ e^b` for `λ = (V - k) / k` is `k (e^b + 2) ≤ V (e^b + 1)`. -/
theorem topKCut_share_nonpos_iff (hb : 0 < b) {V k : ℕ} (hk0 : 0 < k) (hkV : k ≤ V) :
    topKCut b (topKShare V k) ≤ 0 ↔ (k : ℝ) * (Real.exp b + 2) ≤ V * (Real.exp b + 1) := by
  have hE : 0 < Real.exp b - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hb)
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have h : topKTilt b (topKShare V k) - Real.exp b =
      (Real.exp b - 1) * (V * (Real.exp b + 1) - k * (Real.exp b + 2)) / k := by
    rw [topKTilt, topKShare]
    field_simp
    ring
  rw [topKCut_nonpos_iff hb.le (topKShare_nonneg hkV), ← sub_nonneg, h, le_div_iff₀ hk, zero_mul,
    mul_nonneg_iff_of_pos_left hE, sub_nonneg]

/-- **Coarse truncation.** If `k (e^b + 2) ≤ V (e^b + 1)`, the envelope is the same number for each `ε ≥ 0`. -/
theorem topKDelta_eq_plateau_of_card (hb : 0 < b) {V k : ℕ} (hk : V < 2 * k) (hkV : k ≤ V)
    (h : (k : ℝ) * (Real.exp b + 2) ≤ V * (Real.exp b + 1)) (hε : 0 ≤ ε) :
    topKDelta b (topKShare V k) ε = topKPlateau b (topKShare V k) :=
  topKDelta_of_cut_le hb (topKShare_nonneg hkV) (topKShare_lt_one hk)
    (((topKCut_share_nonpos_iff hb (by omega) hkV).2 h).trans hε)

/-- The plateau in terms of `V` and `k`: `(V - k) e^(2b) / ((V - k) e^(2b) + 2 k - V)`. -/
theorem topKPlateau_share {V k : ℕ} (hk0 : 0 < k) :
    topKPlateau b (topKShare V k) =
      ((V : ℝ) - k) * Real.exp b ^ 2 / (((V : ℝ) - k) * Real.exp b ^ 2 + (2 * k - V)) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have h : topKTilt b (topKShare V k) = (((V : ℝ) - k) * Real.exp b ^ 2 + (2 * k - V)) / k := by
    rw [topKTilt, topKShare]
    field_simp
    ring
  rw [topKPlateau, h, topKShare, div_mul_eq_mul_div, div_div_div_cancel_right₀ hk]

end Profile

/-! ### Scalar inequalities for the upper bound -/

section Scalar

/-- If `v` is at least the odds transform of `u`, then `u - z² v` is at most the bounded-range value. -/
private theorem bounded_range {E z u v : ℝ} (hE : 1 < E) (hu1 : u ≤ 1)
    (h : u * (1 - v) ≤ E ^ 2 * v * (1 - u)) : u - z ^ 2 * v ≤ (E - z) ^ 2 / (E ^ 2 - 1) := by
  have hR : 0 < E ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
  have hw : 0 < u + E ^ 2 * (1 - u) := by nlinarith
  have hv : u / (u + E ^ 2 * (1 - u)) ≤ v := by
    rw [div_le_iff₀ hw]
    linarith
  have key : (E - z) ^ 2 / (E ^ 2 - 1) - (u - z ^ 2 * (u / (u + E ^ 2 * (1 - u)))) =
      (u + E ^ 2 * (1 - u) - E * z) ^ 2 / ((E ^ 2 - 1) * (u + E ^ 2 * (1 - u))) := by
    field_simp
    ring
  have h0 : 0 ≤ (u + E ^ 2 * (1 - u) - E * z) ^ 2 / ((E ^ 2 - 1) * (u + E ^ 2 * (1 - u))) := by positivity
  have := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
  linarith

/-- The first branch bounds the value, for each `z ≥ 1`. -/
private theorem value_le_branch {E z P Q d lam : ℝ} (hE : 1 < E) (hz : 1 ≤ z) (hd0 : 0 ≤ d) (hdl : d ≤ lam)
    (hP1 : P ≤ 1)
    (h : (P - d) * (1 - Q) ≤ E ^ 2 * Q * (1 - (P - d)) ∨ P * (1 - (Q + d)) ≤ E ^ 2 * (Q + d) * (1 - P)) :
    P - z ^ 2 * Q ≤ (E - z) ^ 2 / (E ^ 2 - 1) + lam * z ^ 2 := by
  have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz
  have h1 : d * z ^ 2 ≤ lam * z ^ 2 := mul_le_mul_of_nonneg_right hdl (by positivity)
  rcases h with h | h
  · have h2 := bounded_range (z := z) hE (by linarith) h
    have h3 : d * 1 ≤ d * z ^ 2 := mul_le_mul_of_nonneg_left hz2 hd0
    linarith
  · have h2 := bounded_range (z := z) hE hP1 h
    linarith

/-- For `D ≥ E` the function `x ↦ g(x) - x + d` is at most the plateau, `g(x) = E² x / (1 + (E² - 1) x)`. -/
private theorem transform_le_plateau {E x d lam : ℝ} (hE : 1 < E) (hd0 : 0 ≤ d) (hdl : d ≤ lam) (hdx : d ≤ x)
    (hD : E ≤ 1 + (E ^ 2 - 1) * lam) :
    E ^ 2 * x / (1 + (E ^ 2 - 1) * x) - x + d ≤ lam * E ^ 2 / (1 + (E ^ 2 - 1) * lam) := by
  have hR : 0 < E ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
  have hx : 0 ≤ x := hd0.trans hdx
  have hl : 0 ≤ lam := hd0.trans hdl
  have hDx : 0 < 1 + (E ^ 2 - 1) * x := by positivity
  have hDl : 0 < 1 + (E ^ 2 - 1) * lam := by positivity
  have key : E ^ 2 * x / (1 + (E ^ 2 - 1) * x) - lam * E ^ 2 / (1 + (E ^ 2 - 1) * lam) =
      E ^ 2 * (x - lam) / ((1 + (E ^ 2 - 1) * x) * (1 + (E ^ 2 - 1) * lam)) := by
    field_simp
    ring
  rcases le_total x lam with hxl | hxl
  · have : E ^ 2 * (x - lam) / ((1 + (E ^ 2 - 1) * x) * (1 + (E ^ 2 - 1) * lam)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
    linarith
  · have h1 : E ≤ 1 + (E ^ 2 - 1) * x := hD.trans (by gcongr)
    have h2 : E ^ 2 ≤ (1 + (E ^ 2 - 1) * x) * (1 + (E ^ 2 - 1) * lam) := by
      calc E ^ 2 = E * E := sq E
        _ ≤ _ := mul_le_mul h1 hD (by linarith) hDx.le
    have h3 : E ^ 2 * (x - lam) / ((1 + (E ^ 2 - 1) * x) * (1 + (E ^ 2 - 1) * lam)) ≤ x - lam := by
      rw [div_le_iff₀ (by positivity), mul_comm (x - lam)]
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith

/-- For `D ≥ E` the plateau bounds the value at `ε = 0`. -/
private theorem value_le_plateau {E P Q d lam : ℝ} (hE : 1 < E) (hd0 : 0 ≤ d) (hdl : d ≤ lam) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q)
    (hD : E ≤ 1 + (E ^ 2 - 1) * lam)
    (h : (P - d) * (1 - Q) ≤ E ^ 2 * Q * (1 - (P - d)) ∨ P * (1 - (Q + d)) ≤ E ^ 2 * (Q + d) * (1 - P)) :
    P - Q ≤ lam * E ^ 2 / (1 + (E ^ 2 - 1) * lam) := by
  have hR : 0 < E ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
  rcases h with h | h
  · have hx : d ≤ 1 - P + d := by linarith
    have h1 := transform_le_plateau hE hd0 hdl hx hD
    have hpos : 0 < 1 + (E ^ 2 - 1) * (1 - P + d) := by
      have := mul_nonneg hR.le (hd0.trans hx)
      linarith
    have h2 : 1 - Q ≤ E ^ 2 * (1 - P + d) / (1 + (E ^ 2 - 1) * (1 - P + d)) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  · have hx : d ≤ Q + d := by linarith
    have h1 := transform_le_plateau hE hd0 hdl hx hD
    have hpos : 0 < 1 + (E ^ 2 - 1) * (Q + d) := by
      have := mul_nonneg hR.le (hd0.trans hx)
      linarith
    have h2 : P ≤ E ^ 2 * (Q + d) / (1 + (E ^ 2 - 1) * (Q + d)) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith

/-- The two conditions of `two_transforms` with the common denominator. -/
private theorem transforms_eq {R A B l M T K : ℝ} (hM : 0 < M) (hT : 0 < T) (hK : 0 < K) :
    R * (B / T) * (1 - (A / M - l / K)) - (A / M - l / K) * (1 - B / T) =
        (R * B * (M * K - (A * K - l * M)) - (A * K - l * M) * (T - B)) / (M * K * T) ∧
      R * (B / T + l / K) * (1 - A / M) - A / M * (1 - (B / T + l / K)) =
        (R * (B * K + l * T) * (M - A) - A * (T * K - B * K - l * T)) / (M * K * T) := by
  constructor
  · field_simp
  · field_simp
    ring

/-- **The main scalar step.** There are `l` lost items of weight `min u R`, `p` shared items of the event with the weight `u`, and
shared items outside the event with the total weight `w`. The first law gives the event the mass `P`. The second law gives it the
mass `Q`. With `d = l / (l + p + w)`: `Q ≥ h(P - d)` or `Q + d ≥ h(P)`, where `h(x) = x / (x + R (1 - x))`. -/
private theorem two_transforms {R u l p w : ℝ} (hR : 1 < R) (hu : 1 ≤ u) (hl : 0 ≤ l) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hK : 0 < l + p + w) {P Q d : ℝ} (hP : P = (l * min u R + p * u) / (l * min u R + p * u + w))
    (hQ : Q = p * u / (p * u + R * (w + l))) (hd : d = l / (l + p + w)) :
    (P - d) * (1 - Q) ≤ R * Q * (1 - (P - d)) ∨ P * (1 - (Q + d)) ≤ R * (Q + d) * (1 - P) := by
  have hpu : p ≤ p * u := le_mul_of_one_le_right hp hu
  have hwl : w + l ≤ R * (w + l) := le_mul_of_one_le_left (by positivity) hR.le
  have hq : 0 < p * u + R * (w + l) := by linarith
  rcases le_total u R with huR | huR
  · rw [min_eq_left huR] at hP
    have hlu : l ≤ l * u := le_mul_of_one_le_right hl hu
    have hA : 0 < l * u + p * u + w := by linarith
    set X1 := ((l * u + p * u) * (p + w) - l * w) * (w + l) - p * u * (w * (l + p + w) + l * (l * u + p * u) + l * w)
      with hX1
    set X2 := (l * u + p * u) * (R * (w + l) * (p + w) - l * (p * u)) -
      R * w * (p * u * (l + p + w) + l * (p * u) + l * (R * (w + l))) with hX2
    have e1 : R * Q * (1 - (P - d)) - (P - d) * (1 - Q) =
        -(R * X1) / ((l * u + p * u + w) * (l + p + w) * (p * u + R * (w + l))) := by
      rw [hP, hQ, hd, (transforms_eq hA hq hK).1, hX1]
      congr 1
      ring
    have e2 : R * (Q + d) * (1 - P) - P * (1 - (Q + d)) =
        -X2 / ((l * u + p * u + w) * (l + p + w) * (p * u + R * (w + l))) := by
      rw [hP, hQ, hd, (transforms_eq hA hq hK).2, hX2]
      congr 1
      ring
    -- the weighted identity: `X1` and `X2` are not both positive
    have key : (R - u) * X1 + (u - 1) * X2 = -(l * w * (w + l) * ((u - 1) * (R - u)) * (R - 1)) := by
      rw [hX1, hX2]
      ring
    have hu1 : 0 ≤ u - 1 := by linarith
    have hu2 : 0 ≤ R - u := by linarith
    have hR1 : 0 ≤ R - 1 := by linarith
    have hneg : (R - u) * X1 + (u - 1) * X2 ≤ 0 := by
      rw [key, neg_nonpos]
      positivity
    have hor : X1 ≤ 0 ∨ X2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hu2.eq_or_lt with h | h
      · have := mul_pos (show 0 < u - 1 by linarith) hcon.2
        have := mul_nonneg hu2 hcon.1.le
        linarith
      · have := mul_pos h hcon.1
        have := mul_nonneg hu1 hcon.2.le
        linarith
    rcases hor with h | h
    · left
      have : 0 ≤ -(R * X1) / ((l * u + p * u + w) * (l + p + w) * (p * u + R * (w + l))) := by
        refine div_nonneg ?_ (by positivity)
        have := mul_nonneg (show 0 ≤ R by linarith) (neg_nonneg.2 h)
        linarith
      linarith
    · right
      have : 0 ≤ -X2 / ((l * u + p * u + w) * (l + p + w) * (p * u + R * (w + l))) :=
        div_nonneg (by linarith) (by positivity)
      linarith
  · right
    rw [min_eq_right huR] at hP
    have hlu : l ≤ l * R := le_mul_of_one_le_right hl hR.le
    have hA : 0 < l * R + p * u + w := by linarith
    have e : R * (Q + d) * (1 - P) - P * (1 - (Q + d)) =
        (l * R + p * u + R * w) * (l * p * (u - R)) /
          ((l * R + p * u + w) * (l + p + w) * (p * u + R * (w + l))) := by
      rw [hP, hQ, hd, (transforms_eq hA hq hK).2]
      congr 1
      ring
    have hu3 : 0 ≤ u - R := by linarith
    have : 0 ≤ (l * R + p * u + R * w) * (l * p * (u - R)) /
        ((l * R + p * u + w) * (l + p + w) * (p * u + R * (w + l))) := by positivity
    linarith

end Scalar

/-! ### The upper bound -/

section Upper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The reduction to equal weights.** `X` and `Y` are the weights of the two inputs, scaled so that the smallest kept weight of
the first input is `1` and `X ≤ Y ≤ R X`. -/
private theorem exists_scalar_bounds {R : ℝ} (hR : 1 < R) {X Y : ι → ℝ} (hX0 : ∀ i, 0 < X i) (hXY : ∀ i, X i ≤ Y i)
    (hYX : ∀ i, Y i ≤ R * X i) {k : ℕ} (hk : Fintype.card ι < 2 * k) {N N' : Finset ι} (hN : N.card = k)
    (hN' : N'.card = k) (h1 : ∀ i ∈ N, 1 ≤ X i) (h2 : ∀ i ∉ N, X i ≤ 1) (hord : ∀ i ∈ N', ∀ j ∉ N', Y j ≤ Y i)
    (S : Finset ι) :
    ∃ P Q d : ℝ, 0 ≤ d ∧ d ≤ topKShare (Fintype.card ι) k ∧ P ≤ 1 ∧ 0 ≤ Q ∧
      (∑ i ∈ S ∩ N, X i) / ∑ i ∈ N, X i ≤ P ∧ Q ≤ (∑ i ∈ S ∩ N', Y i) / ∑ i ∈ N', Y i ∧
      ((P - d) * (1 - Q) ≤ R * Q * (1 - (P - d)) ∨ P * (1 - (Q + d)) ≤ R * (Q + d) * (1 - P)) := by
  have hY0 : ∀ i, 0 < Y i := fun i => (hX0 i).trans_le (hXY i)
  have hk0 : 0 < k := by omega
  -- the lost items, the gained items, the shared items in the event and outside the event
  set L := N \ N' with hL
  set G := N' \ N with hG
  set C₁ := (N ∩ N') ∩ S with hC₁
  set C₀ := (N ∩ N') \ S with hC₀
  have hcC : C₁.card + C₀.card = (N ∩ N').card := card_inter_add_card_sdiff _ _
  have hcN : (N ∩ N').card + L.card = k := by rw [← hN]; exact card_inter_add_card_sdiff _ _
  have hcN' : (N' ∩ N).card + G.card = k := by rw [← hN']; exact card_inter_add_card_sdiff _ _
  have hLG : L.card = G.card := by
    rw [inter_comm] at hcN'
    omega
  have hLV : L.card + k ≤ Fintype.card ι := by
    have h3 : L ⊆ N'ᶜ := fun i hi => mem_compl.2 (mem_sdiff.1 hi).2
    have h4 := card_le_card h3
    rw [card_compl, hN'] at h4
    have h5 := card_le_univ N'
    omega
  have sC : ∀ f : ι → ℝ, ∑ i ∈ C₁, f i + ∑ i ∈ C₀, f i = ∑ i ∈ N ∩ N', f i := fun f => sum_inter_add_sum_sdiff _ _ f
  have sN : ∀ f : ι → ℝ, ∑ i ∈ N ∩ N', f i + ∑ i ∈ L, f i = ∑ i ∈ N, f i := fun f => sum_inter_add_sum_sdiff _ _ f
  have sN' : ∀ f : ι → ℝ, ∑ i ∈ N ∩ N', f i + ∑ i ∈ G, f i = ∑ i ∈ N', f i := fun f => by
    rw [inter_comm]
    exact sum_inter_add_sum_sdiff _ _ f
  have memN : ∀ i ∈ N ∩ N', i ∈ N := fun i hi => (mem_inter.1 hi).1
  have hC₁C : C₁ ⊆ N ∩ N' := inter_subset_left
  have hC₀C : C₀ ⊆ N ∩ N' := sdiff_subset
  -- each lost weight is at most `R`
  have hLR : ∀ i ∈ L, X i ≤ R := by
    intro i hi
    obtain ⟨g, hg⟩ : G.Nonempty := card_pos.1 (hLG ▸ card_pos.2 ⟨i, hi⟩)
    have h3 := hord g (mem_sdiff.1 hg).1 i (mem_sdiff.1 hi).2
    have h4 := mul_le_mul_of_nonneg_left (h2 g (mem_sdiff.1 hg).2) (show 0 ≤ R by linarith)
    linarith [hXY i, hYX g]
  -- the mean level `u` of the shared items in the event
  obtain ⟨u, hu1, hUu, hLu⟩ : ∃ u : ℝ, 1 ≤ u ∧ ∑ i ∈ C₁, Y i = C₁.card * u ∧ ∀ i ∈ L, X i ≤ u := by
    rcases C₁.eq_empty_or_nonempty with h0 | h0
    · exact ⟨R, hR.le, by simp [h0], hLR⟩
    · have hc : (0 : ℝ) < C₁.card := by exact_mod_cast card_pos.2 h0
      refine ⟨(∑ i ∈ C₁, Y i) / C₁.card, ?_, by field_simp, fun i hi => ?_⟩
      · rw [le_div_iff₀ hc, one_mul, ← nsmul_one, ← sum_const]
        exact sum_le_sum fun i hi => (h1 i (memN i (hC₁C hi))).trans (hXY i)
      · rw [le_div_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun j hj => (hXY i).trans (hord j (mem_inter.1 (hC₁C hj)).2 i (mem_sdiff.1 hi).2)
  have hLsum : ∑ i ∈ L, X i ≤ L.card * min u R := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => le_min (hLu i hi) (hLR i hi)
  have hBsum : ∑ i ∈ C₁, X i ≤ C₁.card * u := by
    rw [← hUu]
    exact sum_le_sum fun i _ => hXY i
  have hW : (C₀.card : ℝ) ≤ ∑ i ∈ C₀, X i := by
    rw [← nsmul_one, ← sum_const]
    exact sum_le_sum fun i hi => h1 i (memN i (hC₀C hi))
  have hW' : ∑ i ∈ C₀, Y i ≤ R * ∑ i ∈ C₀, X i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hYX i
  have hGsum : ∑ i ∈ G, Y i ≤ R * L.card := by
    rw [hLG, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => (hYX i).trans ?_
    have := mul_le_mul_of_nonneg_left (h2 i (mem_sdiff.1 hi).2) (show 0 ≤ R by linarith)
    linarith
  -- the masses of the event
  have hSN : ∑ i ∈ S ∩ N, X i ≤ ∑ i ∈ C₁, X i + ∑ i ∈ L, X i := by
    rw [← sum_union (disjoint_left.2 fun i hi hi' => (mem_sdiff.1 hi').2 (mem_inter.1 (hC₁C hi)).2)]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (hX0 i).le
    obtain ⟨hiS, hiN⟩ := mem_inter.1 hi
    by_cases h : i ∈ N'
    · exact mem_union_left _ (mem_inter.2 ⟨mem_inter.2 ⟨hiN, h⟩, hiS⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨hiN, h⟩)
  have hSN' : ∑ i ∈ C₁, Y i ≤ ∑ i ∈ S ∩ N', Y i :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_inter.2 ⟨(mem_inter.1 hi).2, (mem_inter.1 (hC₁C hi)).2⟩) fun i _ _ => (hY0 i).le
  have hNpos : 0 < ∑ i ∈ N, X i := sum_pos (fun i _ => hX0 i) (card_pos.1 (by omega))
  have hNpos' : 0 < ∑ i ∈ N', Y i := sum_pos (fun i _ => hY0 i) (card_pos.1 (by omega))
  have eN := sN X
  have eN' := sN' Y
  rw [← sC] at eN eN'
  have hl : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ C₁.card := Nat.cast_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hcount : (C₁.card : ℝ) + C₀.card + L.card = k := by exact_mod_cast (by omega : C₁.card + C₀.card + L.card = k)
  have hLV' : (L.card : ℝ) + k ≤ Fintype.card ι := by exact_mod_cast hLV
  have hw0 : 0 ≤ ∑ i ∈ C₀, X i := sum_nonneg fun i _ => (hX0 i).le
  have hB0 : 0 ≤ ∑ i ∈ C₁, X i := sum_nonneg fun i _ => (hX0 i).le
  have hA0 : 0 ≤ ∑ i ∈ L, X i := sum_nonneg fun i _ => (hX0 i).le
  have hU0 : 0 ≤ ∑ i ∈ C₁, Y i := sum_nonneg fun i _ => (hY0 i).le
  rw [hUu] at hSN' eN' hU0
  have hK : (k : ℝ) ≤ L.card + C₁.card + ∑ i ∈ C₀, X i := by linarith
  set w := ∑ i ∈ C₀, X i
  set l := (L.card : ℝ)
  set p := (C₁.card : ℝ)
  have ht : 1 ≤ min u R := le_min hu1 hR.le
  have hlt : l ≤ l * min u R := le_mul_of_one_le_right hl ht
  have hpu : p ≤ p * u := le_mul_of_one_le_right hp hu1
  have hwl : w + l ≤ R * (w + l) := le_mul_of_one_le_left (by positivity) hR.le
  have hden : 0 < l * min u R + p * u + w := by linarith
  have hden' : 0 < p * u + R * (w + l) := by linarith
  have hK0 : 0 < l + p + w := by linarith
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, two_transforms hR hu1 hl hp hw0 hK0 rfl rfl rfl⟩
  · positivity
  · rw [topKShare, div_le_div_iff₀ hK0 hkR]
    exact mul_le_mul (by linarith) hK hkR.le (by linarith)
  · rw [div_le_one hden]
    linarith
  · positivity
  · rw [div_le_div_iff₀ hNpos hden, ← eN]
    have h3 : 0 ≤ (l * min u R + p * u - ∑ i ∈ S ∩ N, X i) * w := mul_nonneg (by linarith) hw0
    have h4 : 0 ≤ (l * min u R + p * u) * (∑ i ∈ C₁, X i + ∑ i ∈ L, X i - ∑ i ∈ S ∩ N, X i) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · exact div_le_div₀ (hU0.trans hSN') hSN' hNpos' (by linarith)

/-- The mass of an event under a truncated softmax law, with a shift of the scores. -/
private theorem sum_truncLaw_softmax (s : ι → ℝ) (c : ℝ) (N S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i = (∑ i ∈ S ∩ N, Real.exp (s i + c)) / ∑ i ∈ N, Real.exp (s i + c) := by
  rw [sum_truncLaw_eq, ← funext (softmax_add_const s c)]
  rcases isEmpty_or_nonempty ι with h | h
  · simp [eq_empty_of_isEmpty]
  · have hZ : ∑ j, Real.exp (s j + c) ≠ 0 := (sum_pos (fun j _ => Real.exp_pos _) univ_nonempty).ne'
    simp only [softmax, ← sum_div]
    rw [div_div_div_cancel_right₀ hZ]

/-- **The upper bound.** Two neighbouring score vectors, any top-`k` set of each (each choice inside ties), `V / 2 < k`, any
event `S` and any `ε ≥ 0`: the value `P(S) - e^ε Q(S)` is at most `topKDelta b λ ε` with `λ = (V - k) / k`. The bound does not
depend on `a`. The case `k = V` (`λ = 0`, no truncation) is included. -/
theorem trunc_profile_le_topKDelta {a b ε : ℝ} (hb : 0 < b) {s s' : ι → ℝ} (h : BoxAdj a b s s') {k : ℕ}
    (hk : Fintype.card ι < 2 * k) (hε : 0 ≤ ε) {N N' : Finset ι} (hN : IsTopK s k N) (hN' : IsTopK s' k N')
    (S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i ≤
      topKDelta b (topKShare (Fintype.card ι) k) ε := by
  have hE : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  have hkV : k ≤ Fintype.card ι := hN.1 ▸ card_le_univ N
  have hl0 := topKShare_nonneg hkV
  have hl1 := topKShare_lt_one hk
  obtain ⟨m, hm, hmin⟩ := exists_min_image N s (card_pos.1 (by have := hN.1; omega))
  have hexp : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul, Nat.cast_two]
  obtain ⟨P, Q, d, hd0, hdl, hP1, hQ0, hP, hQ, hor⟩ :=
    exists_scalar_bounds (R := Real.exp b ^ 2) (X := fun i => Real.exp (s i + -s m))
      (Y := fun i => Real.exp (s' i + (b - s m))) (one_lt_pow₀ hE two_ne_zero) (fun i => Real.exp_pos _)
      (fun i => Real.exp_le_exp.2 (by linarith [(abs_le.1 (h.2.2 i)).2]))
      (fun i => by
        rw [hexp, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h.2.2 i)).1]))
      hk hN.1 hN'.1 (fun i hi => Real.one_le_exp (by linarith [hmin i hi]))
      (fun i hi => Real.exp_le_one_iff.2 (by linarith [hN.2 m hm i hi]))
      (fun i hi j hj => Real.exp_le_exp.2 (by linarith [hN'.2 i hi j hj])) S
  rw [← sum_truncLaw_softmax] at hP hQ
  set lam := topKShare (Fintype.card ι) k
  have hval : ∀ x : ℝ, x ≤ ε → 0 ≤ x →
      ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i ≤ P - Real.exp x * Q := by
    intro x hx _
    have h1 := mul_le_mul (Real.exp_le_exp.2 hx) hQ hQ0 (Real.exp_pos ε).le
    linarith
  have hbr : ∀ x : ℝ, 0 ≤ x → P - Real.exp x * Q ≤
      (Real.exp b - Real.exp (x / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + lam * Real.exp x := by
    intro x hx
    have h1 : Real.exp x = Real.exp (x / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    rw [h1]
    exact value_le_branch hE (Real.one_le_exp (by linarith)) hd0 hdl hP1 hor
  rcases le_total ε (topKCut b lam) with hc | hc
  · rw [topKDelta_of_le_cut hc]
    exact (hval ε le_rfl hε).trans (hbr ε hε)
  · rw [topKDelta_of_cut_le hb hl0 hl1 hc]
    -- the value decreases with `ε`: compare with the transition point, or with `0`
    rcases le_total 0 (topKCut b lam) with h0 | h0
    · exact ((hval _ hc h0).trans (hbr _ h0)).trans_eq (topKDelta_cut hb hl0 hl1)
    · have h1 := value_le_plateau hE hd0 hdl hP1 hQ0 ((topKCut_nonpos_iff hb.le hl0).1 h0) hor
      have h2 := hval 0 hε le_rfl
      rw [Real.exp_zero, one_mul] at h2
      exact h2.trans h1

end Upper

/-! ### The values of top-k sampling, and the witnesses -/

section Values

/-- All values `P(S) - e^ε Q(S)` of top-`k` sampling with the candidates `ι`: the scores are neighbours in the box, `N` and `N'` are
top-`k` sets of the two inputs (with any choice inside ties), `P` and `Q` are the two truncated softmax laws, `S` is an event. -/
def topKValues (ι : Type*) [Fintype ι] [DecidableEq ι] (a b : ℝ) (k : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι, IsTopK s k N ∧ IsTopK s' k N' ∧
    ∃ S : Finset ι, x = ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i}

/-- `N` is the top-`k` set of the scores `s` for the fixed public tie order `r`: inside a tie, the item with the smaller
rank is kept. -/
def IsTopKBy {ι : Type*} [Fintype ι] (r : ι ≃ Fin (Fintype.card ι)) (s : ι → ℝ) (k : ℕ) (N : Finset ι) : Prop :=
  N.card = k ∧ ∀ i ∈ N, ∀ j ∉ N, s j < s i ∨ (s j = s i ∧ r i < r j)

variable {ι : Type*} [Fintype ι] {a b ε : ℝ} {k : ℕ}

theorem IsTopKBy.isTopK {r : ι ≃ Fin (Fintype.card ι)} {s : ι → ℝ} {N : Finset ι} (h : IsTopKBy r s k N) :
    IsTopK s k N :=
  ⟨h.1, fun i hi j hj => (h.2 i hi j hj).elim le_of_lt fun h => h.1.le⟩

variable [DecidableEq ι]

/-- The envelope is an upper bound of all values, for each `a`. -/
theorem topKDelta_mem_upperBounds (hb : 0 < b) (hk : Fintype.card ι < 2 * k) (hε : 0 ≤ ε) :
    topKDelta b (topKShare (Fintype.card ι) k) ε ∈ upperBounds (topKValues ι a b k ε) := by
  rintro _ ⟨s, s', hadj, N, N', hN, hN', S, rfl⟩
  exact trunc_profile_le_topKDelta hb hadj hk hε hN hN' S

omit [DecidableEq ι] in
private theorem card_rank_lt (r : ι ≃ Fin (Fintype.card ι)) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    (univ.filter fun i => (r i : ℕ) < m).card = m := by
  have h : (univ.filter fun i => (r i : ℕ) < m).map r.toEmbedding = univ.filter fun x : Fin _ => (x : ℕ) < m := by
    ext x
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
  rw [← card_map r.toEmbedding, h, Fin.card_filter_val_lt, min_eq_right hm]

omit [DecidableEq ι] in
private theorem card_rank_ge (r : ι ≃ Fin (Fintype.card ι)) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    (univ.filter fun i => m ≤ (r i : ℕ)).card = Fintype.card ι - m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i => (r i : ℕ) < m
  rw [card_rank_lt r hm, card_univ] at h
  simp only [not_lt] at h
  omega

/-- **The witnesses.** Let `2 b ≤ a`, `V / 2 < k ≤ V` and `V - k ≤ n ≤ k`. For each fixed public tie order there is a neighbouring pair
and an event with the first mass `n e^(2b) / (n e^(2b) + k - n)` and the second mass `(n + k - V) / k`. The event contains the
`V - k` lost items and `n + k - V` shared items; their first score is `2 b`. The other first scores are `0`, and all second
scores are `b`. -/
theorem exists_topK_witness (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k) (hkV : k ≤ Fintype.card ι)
    {n : ℕ} (hn1 : Fintype.card ι ≤ n + k) (hn2 : n ≤ k) (r : ι ≃ Fin (Fintype.card ι)) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι, IsTopKBy r s k N ∧ IsTopKBy r s' k N' ∧ ∃ S : Finset ι,
      ∑ i ∈ S, truncLaw (softmax s) N i = n * Real.exp b ^ 2 / (n * Real.exp b ^ 2 + (k - n)) ∧
      ∑ i ∈ S, truncLaw (softmax s') N' i = ((n : ℝ) + k - Fintype.card ι) / k := by
  set L : Finset ι := univ.filter fun i => k ≤ (r i : ℕ) with hL
  set A : ℕ → Finset ι := fun m => univ.filter fun i => (r i : ℕ) < m with hA
  have hdisj : ∀ m, m ≤ k → Disjoint L (A m) := fun m hm => disjoint_left.2 fun i hi hi' => by
    have h1 := (mem_filter.1 hi).2
    have h2 := (mem_filter.1 hi').2
    omega
  have hcard : ∀ m, m ≤ k → (L ∪ A m).card = Fintype.card ι - k + m := fun m hm => by
    rw [card_union_of_disjoint (hdisj m hm), card_rank_ge r hkV, card_rank_lt r (hm.trans hkV)]
  set H := L ∪ A (n + k - Fintype.card ι) with hH
  set N := L ∪ A (2 * k - Fintype.card ι) with hN
  have hHc : H.card = n := by rw [hcard _ (by omega)]; omega
  have hNc : N.card = k := by rw [hcard _ (by omega)]; omega
  have hHN : H ⊆ N := union_subset_union_right fun i hi =>
    mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hi).2; omega⟩
  set s : ι → ℝ := fun i => if i ∈ H then 2 * b else 0 with hs
  have hsH : ∀ i ∈ H, s i = 2 * b := fun i hi => ite_eq_left hi
  have hsH' : ∀ i ∉ H, s i = 0 := fun i hi => ite_eq_right hi
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨s, fun _ => b, ⟨fun i => ?_, fun i => ⟨hb.le, by linarith⟩, fun i => ?_⟩, N, A k, ⟨hNc, ?_⟩,
    ⟨card_rank_lt r hkV, ?_⟩, H, ?_, ?_⟩
  · by_cases hi : i ∈ H
    · rw [hsH i hi]
      constructor <;> linarith
    · rw [hsH' i hi]
      constructor <;> linarith
  · by_cases hi : i ∈ H
    · rw [hsH i hi, abs_of_nonneg] <;> linarith
    · rw [hsH' i hi, zero_sub, abs_neg, abs_of_pos hb]
  · intro i hi j hj
    rw [hsH' j fun h => hj (hHN h)]
    by_cases hiH : i ∈ H
    · left
      rw [hsH i hiH]
      linarith
    · right
      refine ⟨(hsH' i hiH).symm, ?_⟩
      have h1 : i ∈ A (2 * k - Fintype.card ι) := (mem_union.1 hi).resolve_left fun h => hiH (mem_union_left _ h)
      have h2 : ¬(r j : ℕ) < 2 * k - Fintype.card ι := fun h =>
        hj (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have h3 := (mem_filter.1 h1).2
      exact Fin.lt_def.2 (by omega)
  · intro i hi j hj
    right
    refine ⟨rfl, Fin.lt_def.2 ?_⟩
    have h1 := (mem_filter.1 hi).2
    have h2 : ¬(r j : ℕ) < k := fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
    omega
  · have hexp : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_nat_mul, Nat.cast_two]
    have e1 : ∑ i ∈ H, Real.exp (s i + 0) = n * Real.exp b ^ 2 := by
      rw [sum_congr rfl fun i hi => by rw [hsH i hi, add_zero, hexp], sum_const, nsmul_eq_mul, hHc]
    have e2 : ∑ i ∈ N \ H, Real.exp (s i + 0) = (k : ℝ) - n := by
      rw [sum_congr rfl fun i hi => by rw [hsH' i (mem_sdiff.1 hi).2, add_zero, Real.exp_zero], sum_const,
        nsmul_eq_mul, mul_one, card_sdiff_of_subset hHN, hNc, hHc, Nat.cast_sub hn2]
    rw [sum_truncLaw_softmax s 0, inter_eq_left.2 hHN, ← sum_sdiff hHN, e1, e2, add_comm]
  · have e1 : H ∩ A k = A (n + k - Fintype.card ι) := by
      ext i
      simp only [hH, hL, hA, mem_inter, mem_union, mem_filter, mem_univ, true_and]
      omega
    rw [sum_truncLaw_softmax (fun _ => b) 0, e1, sum_const, sum_const, card_rank_lt r hkV,
      card_rank_lt r (by omega), nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne',
      Nat.cast_sub hn1, Nat.cast_add]

/-- The value of the witness as a function of the share `x = n / k`: `g(x) - e^ε (x - λ)`. -/
noncomputable def topKWitnessValue (b lam ε x : ℝ) : ℝ :=
  Real.exp b ^ 2 * x / (1 + (Real.exp b ^ 2 - 1) * x) - Real.exp ε * (x - lam)

/-- The value of each witness is a value of top-`k` sampling. -/
theorem topKWitnessValue_mem (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k) (hkV : k ≤ Fintype.card ι)
    {n : ℕ} (hn1 : Fintype.card ι ≤ n + k) (hn2 : n ≤ k) (ε : ℝ) :
    topKWitnessValue b (topKShare (Fintype.card ι) k) ε (n / k) ∈ topKValues ι a b k ε := by
  obtain ⟨s, s', hadj, N, N', hN, hN', S, hP, hQ⟩ :=
    exists_topK_witness hb hba hk hkV hn1 hn2 (Fintype.equivFin ι)
  refine ⟨s, s', hadj, N, N', hN.isTopK, hN'.isTopK, S, ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have e1 : 1 + (Real.exp b ^ 2 - 1) * ((n : ℝ) / k) = (n * Real.exp b ^ 2 + (k - n)) / k := by
    field_simp
    ring
  rw [hP, hQ, topKWitnessValue, topKShare, e1, ← mul_div_assoc, div_div_div_cancel_right₀ hkR.ne',
    mul_comm (Real.exp b ^ 2)]
  ring

/-- At the share `λ` the witness has the value of the plateau. -/
theorem topKWitnessValue_share (b lam ε : ℝ) : topKWitnessValue b lam ε lam = topKPlateau b lam := by
  rw [topKWitnessValue, topKPlateau, topKTilt, sub_self, mul_zero, sub_zero, mul_comm lam]

/-- The optimal share `(e^b / e^(ε/2) - 1) / (e^(2b) - 1)` below the transition point. -/
noncomputable def topKOptShare (b ε : ℝ) : ℝ := (Real.exp b / Real.exp (ε / 2) - 1) / (Real.exp b ^ 2 - 1)

/-- At the optimal share the witness has the value of the first branch. -/
theorem topKWitnessValue_optShare (hb : 0 < b) (lam ε : ℝ) :
    topKWitnessValue b lam ε (topKOptShare b ε) =
      (Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + lam * Real.exp ε := by
  have hR : Real.exp b ^ 2 - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ (Real.one_lt_exp_iff.2 hb) two_ne_zero)).ne'
  have h1 : Real.exp ε = Real.exp (ε / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h2 : 1 + (Real.exp b ^ 2 - 1) * topKOptShare b ε = Real.exp b / Real.exp (ε / 2) := by
    rw [topKOptShare, mul_div_cancel₀ _ hR]
    ring
  rw [topKWitnessValue, h2, topKOptShare, h1]
  have hE := (Real.exp_pos b).ne'
  have hz := (Real.exp_pos (ε / 2)).ne'
  field_simp
  ring

/-- For `0 ≤ ε ≤ ε₀` the optimal share is between `λ` and `1`. -/
theorem topKOptShare_mem (hb : 0 < b) {lam : ℝ} (hl0 : 0 ≤ lam) (hε : 0 ≤ ε) (hc : ε ≤ topKCut b lam) :
    lam ≤ topKOptShare b ε ∧ topKOptShare b ε ≤ 1 := by
  have hE : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  have hR : 0 < Real.exp b ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
  have hD := topKTilt_pos hb.le hl0
  have hz : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
  constructor
  · have h1 : Real.exp (ε / 2) ≤ Real.exp b / topKTilt b lam := by
      rw [← Real.le_log_iff_exp_le (by positivity)]
      rw [topKCut] at hc
      linarith
    rw [le_div_iff₀ hD, mul_comm, ← le_div_iff₀ (Real.exp_pos _), topKTilt] at h1
    rw [topKOptShare, le_div_iff₀ hR]
    linarith
  · have h1 : Real.exp b / Real.exp (ε / 2) ≤ Real.exp b := div_le_self (Real.exp_pos b).le hz
    rw [topKOptShare, div_le_one hR]
    nlinarith

/-- **The plateau is attained.** For `2 b ≤ a`, `V / 2 < k ≤ V` and `ε ≥ max 0 ε₀`: the largest value of top-`k` sampling is
`λ e^(2b) / D`. -/
theorem isGreatest_topKPlateau (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k)
    (hkV : k ≤ Fintype.card ι) (hε : 0 ≤ ε) (hc : topKCut b (topKShare (Fintype.card ι) k) ≤ ε) :
    IsGreatest (topKValues ι a b k ε) (topKPlateau b (topKShare (Fintype.card ι) k)) := by
  constructor
  · have h := topKWitnessValue_mem (n := Fintype.card ι - k) hb hba hk hkV (by omega) (by omega) ε
    rwa [Nat.cast_sub hkV, ← topKShare, topKWitnessValue_share] at h
  · rw [← topKDelta_of_cut_le hb (topKShare_nonneg hkV) (topKShare_lt_one hk) hc]
    exact topKDelta_mem_upperBounds hb hk hε

/-- **The plateau for a fixed public tie order.** The pair that attains the plateau exists for each fixed public tie order. So a
public rule for ties does not make the worst case smaller. -/
theorem exists_eq_topKPlateau_tieOrder (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k)
    (hkV : k ≤ Fintype.card ι) (r : ι ≃ Fin (Fintype.card ι)) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι, IsTopKBy r s k N ∧ IsTopKBy r s' k N' ∧ ∃ S : Finset ι,
      ∑ i ∈ S, truncLaw (softmax s) N i = topKPlateau b (topKShare (Fintype.card ι) k) ∧
      ∑ i ∈ S, truncLaw (softmax s') N' i = 0 := by
  obtain ⟨s, s', hadj, N, N', hN, hN', S, hP, hQ⟩ :=
    exists_topK_witness (n := Fintype.card ι - k) hb hba hk hkV (by omega) (by omega) r
  refine ⟨s, s', hadj, N, N', hN, hN', S, ?_, ?_⟩
  · rw [hP, topKPlateau_share (by omega), Nat.cast_sub hkV]
    congr 1
    ring
  · rw [hQ, Nat.cast_sub hkV]
    simp

/-- **Below the transition point, with the integrality condition.** If `0 ≤ ε ≤ ε₀` and `k (e^b / e^(ε/2) - 1) / (e^(2b) - 1)` is an
integer `n`, the first branch is attained. -/
theorem isGreatest_topKDelta_of_integer (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k)
    (hkV : k ≤ Fintype.card ι) (hε : 0 ≤ ε) (hc : ε ≤ topKCut b (topKShare (Fintype.card ι) k)) {n : ℕ}
    (hn : (k : ℝ) * ((Real.exp b / Real.exp (ε / 2) - 1) / (Real.exp b ^ 2 - 1)) = n) :
    IsGreatest (topKValues ι a b k ε) (topKDelta b (topKShare (Fintype.card ι) k) ε) := by
  refine ⟨?_, topKDelta_mem_upperBounds hb hk hε⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨h1, h2⟩ := topKOptShare_mem hb (topKShare_nonneg hkV) hε hc
  have hx : topKOptShare b ε = n / k := by
    rw [eq_div_iff hkR.ne', mul_comm]
    exact hn
  rw [hx, topKShare, div_le_div_iff_of_pos_right hkR] at h1
  rw [hx, div_le_one hkR] at h2
  have hn1 : Fintype.card ι ≤ n + k := by
    have : (Fintype.card ι : ℝ) ≤ n + k := by linarith
    exact_mod_cast this
  have h := topKWitnessValue_mem hb hba hk hkV hn1 (by exact_mod_cast h2) ε
  rwa [← hx, topKWitnessValue_optShare hb, ← topKDelta_of_le_cut hc] at h

/-- **Coarse truncation: the exact profile is constant.** If `2 b ≤ a` and `V / 2 < k ≤ V (e^b + 1) / (e^b + 2)`, the largest value of
top-`k` sampling is the same number for each `ε ≥ 0`. -/
theorem isGreatest_topKPlateau_of_card (hb : 0 < b) (hba : 2 * b ≤ a) (hk : Fintype.card ι < 2 * k)
    (h : (k : ℝ) ≤ Fintype.card ι * (Real.exp b + 1) / (Real.exp b + 2)) (hε : 0 ≤ ε) :
    IsGreatest (topKValues ι a b k ε) (topKPlateau b (topKShare (Fintype.card ι) k)) := by
  rw [le_div_iff₀ (by positivity)] at h
  have hkV : k ≤ Fintype.card ι := by
    have h1 : (k : ℝ) * (Real.exp b + 2) ≤ Fintype.card ι * (Real.exp b + 2) := by
      have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      linarith
    exact_mod_cast le_of_mul_le_mul_right h1 (by positivity)
  exact isGreatest_topKPlateau hb hba hk hkV hε (((topKCut_share_nonpos_iff hb (by omega) hkV).2 h).trans hε)

end Values

/-! ### Sharpness of the envelope for a large vocabulary with a fixed ratio -/

section Limit

variable {a b ε : ℝ} {V k : ℕ}

theorem topKShare_mul {m : ℕ} (hm : 0 < m) (V k : ℕ) : topKShare (m * V) (m * k) = topKShare V k := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [topKShare, topKShare, Nat.cast_mul, Nat.cast_mul, ← mul_sub, mul_div_mul_left _ _ h]

/-- There is a share between `λ` and `1` for which the witness has the value of the envelope. -/
private theorem exists_optimal_share (hb : 0 < b) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hε : 0 ≤ ε) :
    ∃ x, lam ≤ x ∧ x ≤ 1 ∧ topKWitnessValue b lam ε x = topKDelta b lam ε := by
  rcases le_total ε (topKCut b lam) with hc | hc
  · obtain ⟨h1, h2⟩ := topKOptShare_mem hb hl0 hε hc
    exact ⟨_, h1, h2, by rw [topKWitnessValue_optShare hb, topKDelta_of_le_cut hc]⟩
  · exact ⟨lam, le_rfl, hl1.le, by rw [topKWitnessValue_share, topKDelta_of_cut_le hb hl0 hl1 hc]⟩

/-- For each `x` below the envelope, all sufficiently large multiples `(m V, m k)` have a value larger than `x`. -/
theorem eventually_exists_topKValues (hb : 0 < b) (hba : 2 * b ≤ a) (hk : V < 2 * k) (hkV : k ≤ V) (hε : 0 ≤ ε) {x : ℝ}
    (hx : x < topKDelta b (topKShare V k) ε) :
    ∀ᶠ m : ℕ in atTop, ∃ y ∈ topKValues (Fin (m * V)) a b (m * k) ε, x < y := by
  have hl0 := topKShare_nonneg hkV
  obtain ⟨t, ht1, ht2, ht⟩ := exists_optimal_share hb hl0 (topKShare_lt_one hk) hε
  have ht0 : 0 ≤ t := hl0.trans ht1
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hR : 0 ≤ Real.exp b ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ (Real.one_le_exp hb.le))
  -- round the optimal share to a multiple of `1 / (m k)`
  have hlim : Tendsto (fun m : ℕ => (⌈t * ((m : ℝ) * k)⌉₊ : ℝ) / ((m : ℝ) * k)) atTop (𝓝 t) :=
    (tendsto_nat_ceil_mul_div_atTop ht0).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hkR)
  have hcont : ContinuousAt (topKWitnessValue b (topKShare V k) ε) t := by
    unfold topKWitnessValue
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).sub (by fun_prop)
  rw [← ht] at hx
  filter_upwards [(hcont.tendsto.comp hlim).eventually (lt_mem_nhds hx), eventually_gt_atTop 0] with m hm hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have h1 : m * V ≤ ⌈t * ((m : ℝ) * k)⌉₊ + m * k := by
    have h2 := Nat.le_ceil (t * ((m : ℝ) * k))
    have h3 : (V : ℝ) - k ≤ t * k := by rwa [topKShare, div_le_iff₀ hkR] at ht1
    have h4 := mul_le_mul_of_nonneg_left h3 hmR.le
    have h5 : ((m * V : ℕ) : ℝ) ≤ ((⌈t * ((m : ℝ) * k)⌉₊ + m * k : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5
  have h2 : ⌈t * ((m : ℝ) * k)⌉₊ ≤ m * k := by
    refine Nat.ceil_le.2 ?_
    rw [Nat.cast_mul]
    exact mul_le_of_le_one_left (by positivity) ht2
  have h3 := topKWitnessValue_mem (ι := Fin (m * V)) (a := a) (k := m * k) hb hba
    (by rw [Fintype.card_fin]; nlinarith) (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left m hkV)
    (by rwa [Fintype.card_fin]) h2 ε
  rw [Fintype.card_fin, topKShare_mul hm0, Nat.cast_mul] at h3
  exact ⟨_, h3, hm⟩

/-- **The envelope is a least upper bound.** For `2 b ≤ a`, `V / 2 < k ≤ V` and each `ε ≥ 0`: the least upper bound of all values of
top-`(m k)` sampling from `m V` candidates, over all `m ≥ 1`, is `topKDelta b λ ε`. All these pairs have the same `λ`. -/
theorem isLUB_topKValues (hb : 0 < b) (hba : 2 * b ≤ a) (hk : V < 2 * k) (hkV : k ≤ V) (hε : 0 ≤ ε) :
    IsLUB (⋃ m : ℕ, topKValues (Fin ((m + 1) * V)) a b ((m + 1) * k) ε) (topKDelta b (topKShare V k) ε) := by
  refine ⟨?_, fun y hy => le_of_forall_lt fun x hx => ?_⟩
  · rintro x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    have h := topKDelta_mem_upperBounds hb (by rw [Fintype.card_fin]; nlinarith) hε hm
    rwa [Fintype.card_fin, topKShare_mul m.succ_pos] at h
  · obtain ⟨m, z, hz, hxz⟩ :=
      ((tendsto_add_atTop_nat 1).eventually (eventually_exists_topKValues hb hba hk hkV hε hx)).exists
    exact hxz.trans_le (hy (Set.mem_iUnion.2 ⟨m, hz⟩))

/-- The worst-case profile of top-`k` sampling from `V` candidates: the least upper bound of all values. -/
noncomputable def topKProfile (a b : ℝ) (V k : ℕ) (ε : ℝ) : ℝ := sSup (topKValues (Fin V) a b k ε)

/-- **The limit with a fixed ratio.** The worst-case profile of top-`(m k)` sampling from `m V` candidates tends to the envelope. -/
theorem tendsto_topKProfile (hb : 0 < b) (hba : 2 * b ≤ a) (hk : V < 2 * k) (hkV : k ≤ V) (hε : 0 ≤ ε) :
    Tendsto (fun m : ℕ => topKProfile a b (m * V) (m * k) ε) atTop (𝓝 (topKDelta b (topKShare V k) ε)) := by
  have hub : ∀ m : ℕ, 0 < m →
      topKDelta b (topKShare V k) ε ∈ upperBounds (topKValues (Fin (m * V)) a b (m * k) ε) := by
    intro m hm
    have h := topKDelta_mem_upperBounds (ι := Fin (m * V)) (a := a) (k := m * k) hb
      (by rw [Fintype.card_fin]; nlinarith) hε
    rwa [Fintype.card_fin, topKShare_mul hm] at h
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [eventually_exists_topKValues hb hba hk hkV hε hx, eventually_gt_atTop 0] with m ⟨y, hy, hxy⟩ hm
    exact hxy.trans_le (le_csSup ⟨_, hub m hm⟩ hy)
  · filter_upwards [eventually_exists_topKValues hb hba hk hkV hε (sub_one_lt _), eventually_gt_atTop 0]
      with m ⟨y, hy, _⟩ hm
    exact (csSup_le ⟨y, hy⟩ (hub m hm)).trans_lt hx

end Limit

end DPLean
