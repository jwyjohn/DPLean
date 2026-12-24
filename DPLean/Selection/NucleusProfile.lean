import DPLean.Selection.Nucleus

/-!
# Nucleus (top-p) sampling above the failure threshold: the exact worst-case profile

**The setting.** One token is sampled by softmax from `V` candidates. The scores, after the division by the temperature, are in the
box `[0, a]`. Two neighbouring score vectors differ by at most `b` in each coordinate (`BoxAdj a b s s'`). Nucleus sampling with the
target mass `π` keeps a smallest set of top tokens with mass at least `π` (`IsNucleus`) and samples from the renormalised law on
it (`truncLaw`). `DPLean.Selection.Nucleus` shows: for an even positive vocabulary size and `0 < b ≤ a`, two neighbouring inputs can
have disjoint kept sets exactly when `0 < π ≤ nucleusThreshold b = e^b / (1 + e^b)`, and then privacy fails completely. This file
treats `b > 0` and `nucleusThreshold b < π < 1` (the strict statements about the transition point and the floor need `π < 1`).

Write `E = e^b`, `D = π + E² (1 - π)` (`nucleusTilt`) and `ε₀ = 2 log (E / D)` (`nucleusCut`). The profile `nucleusDelta b π ε` is

* `((E - e^(ε/2))² / (E² - 1) + e^ε (1 - π)) / π` for `0 ≤ ε ≤ ε₀`,
* `E² (1 - π) / (π D)` for `ε ≥ ε₀` (the plateau, `nucleusPlateau`).

**The results.**

* The function: the branches agree at `ε₀` (`nucleusDelta_cut`), `continuous_nucleusDelta`, `antitone_nucleusDelta`, the value at
  `ε = 0` (`nucleusDelta_zero`), `nucleusDelta_lt_one`, `0 < ε₀ < 2 b` (`nucleusCut_pos`, `nucleusCut_lt`).
* **Upper bound** (`trunc_profile_le_nucleusDelta`): for each `V`, each `a`, any two kept sets with mass at least `π`, each event `S`
  and each `ε ≥ 0`: `P(S) - e^ε Q(S) ≤ nucleusDelta b π ε`. The kept sets need no order and no minimality. The bound does not
  depend on `V` or `a`. `nucleusDelta_le_old_bound_iff` says when it is better than the older bound `trunc_profile_le`.
* **Sharp for a large vocabulary** (`2 b ≤ a`, `π < 1`): `isLUB_nucleusValues` (the least upper bound over all finite vocabularies is
  `nucleusDelta b π ε`) and `tendsto_nucleusProfile` (the worst case with `n` candidates tends to it as `n → ∞`).
  `eventually_lt_nucleus_value` is stronger: for each `x < nucleusDelta b π ε`, all sufficiently large vocabularies have one
  neighbouring pair and one event with a value larger than `x` for **all** nuclei of the two inputs. So the result holds for each
  tie rule.
* **The plateau at a finite vocabulary** (`exists_eq_nucleusPlateau`, `isGreatest_nucleusPlateau`): in a sufficiently wide box the
  plateau is attained exactly.
* **The floor.** `floor_lt_nucleusPlateau`: the plateau is larger than `(1 - π) / π` for each `b > 0`. `tendsto_nucleusPlateau`,
  `tendsto_nucleusDelta`, `tendsto_iSup_nucleusProfile`: as `b → 0` the worst case over all vocabularies tends to `(1 - π) / π`, not to
  `0`. This is `1/9` for `π = 0.9` and `1/19` for `π = 0.95`.
* **A fixed vocabulary.** At a fixed vocabulary size the limit for `b → 0` can depend on the box and on the size: it can be smaller
  than `(1 - π) / π`, and it can also be equal to it. If `V` and `a` are fixed and each atom is larger than `1 - π`, the
  profile tends to `0` as `b → 0` (`tendsto_nucleusProfile_zero`; example: `V = 3`, `a = 1/2`, `π = 0.95`). But if `k` is the smallest
  number with `k / V ≥ π` and `V ≤ 2 k`, the worst case is at least `(V - k) / k` for all `a, b > 0`
  (`exists_nucleus_value_eq_of_card`). For `V = 50257` and `π = 0.95` this is `2512 / 47745 > 0.0526` (`exists_nucleus_value_50257`).

**The practical meaning.** For nucleus sampling the worst-case `δ` of one token has a floor near `(1 - π) / π`, also when the score
sensitivity `b` is very small and `ε` is large. A smaller positive score sensitivity (for example from a higher temperature) can
leave a positive worst-case floor. The reason is the private choice of the kept set: a very small change of the scores moves tokens across the boundary of the nucleus.
This is a worst case over score vectors. The examples use many **near ties**. In the first input of the sharpness proof all scores are
in an interval of width `1 / n` (nearly the uniform law). In the example with a fixed vocabulary the scores of both inputs have only
two levels, `0` and a very small `η`. The scores inside a level are equal. The choice inside these exact ties can change the kept
tokens, but the bounds for the chosen event hold for each admissible choice. Only the finite witness for the plateau uses one
chosen nucleus for each input.

**The proof.** Upper bound: let `U` be the part of the event inside the first kept set, and let `u` and `v` be the masses of `U`
under the two original softmax laws. The odds change
by a factor of at most `E²` (`softmax_odds_le`), so `v ≥ h(u) = u / (u + E² (1 - u))`. The second kept set removes a mass of at most
`1 - π`. Then `(E - z)² / (E² - 1) - (u - z² h(u))` is a square divided by a positive number (`z = e^(ε/2)`). This is the first branch.
The value decreases with `ε`, which gives the second branch. Sharpness: take a group `H` with a share of the candidates near the
optimal `u`. The first scores are `b` on `H` and `b - 1/n` outside. The second scores are `0` on `H` and `2 (b - 1/n)` outside. The
largest atom tends to `0`, so the masses of all nuclei tend to `π`.

**Limits.** One token. Pure score box: each vector in `[0, a]^V` is allowed. Worst case only: the file has no statement that depends on
the data, and a restriction of the possible scores or a public kept set can change the conclusion. The mass and the sample use the same
temperature. The exact profile for a fixed vocabulary is not known here. `nucleusValues` permits a different choice inside ties for the
two inputs; for this reason the results for all nuclei are stated separately.

**Earlier work.** Nucleus sampling: Holtzman et al., arXiv 1904.09751. The instability of the kept set under top-k and top-p truncation:
arXiv 2402.05864, Appendix B.2. The term without truncation, `(E - e^(ε/2))² / (E² - 1)`, is for `0 ≤ ε ≤ 2 b` the tight privacy
profile over the mechanisms with bounded range `2 b`: arXiv 2610.17249, Theorem 3.1. PMixED (arXiv 2403.15638, Section 5.1) and SubMix (arXiv 2201.00971, page 10) say that
truncated decoding can leak more; PMixED leaves the analysis open. In a search until 24 December 2026 we did not find the profile
`nucleusDelta`, its transition point, its plateau, or its positive limit for `b → 0`.
-/

open Finset Filter Topology

namespace DPLean

/-! ### The profile function -/

/-- The number `D = π + e^(2b) (1 - π)`. -/
noncomputable def nucleusTilt (b π : ℝ) : ℝ := π + Real.exp b ^ 2 * (1 - π)

/-- The transition point `ε₀ = 2 log (e^b / D)`. From this value on, the profile is constant. -/
noncomputable def nucleusCut (b π : ℝ) : ℝ := 2 * Real.log (Real.exp b / nucleusTilt b π)

/-- The plateau `e^(2b) (1 - π) / (π D)` of the profile. -/
noncomputable def nucleusPlateau (b π : ℝ) : ℝ := Real.exp b ^ 2 * (1 - π) / (π * nucleusTilt b π)

/-- The worst-case privacy profile of nucleus sampling above the failure threshold (for `ε ≥ 0`). -/
noncomputable def nucleusDelta (b π ε : ℝ) : ℝ :=
  if ε ≤ nucleusCut b π then
    ((Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + Real.exp ε * (1 - π)) / π
  else nucleusPlateau b π

section Profile

variable {b π ε : ℝ}

private theorem pos_of_threshold (hπ : nucleusThreshold b < π) : 0 < π := (nucleusThreshold_pos b).trans hπ

/-- The threshold condition in the form that the proofs use. -/
private theorem exp_mul_lt (hπ : nucleusThreshold b < π) : Real.exp b * (1 - π) < π := by
  rw [nucleusThreshold, div_lt_iff₀ (by positivity)] at hπ
  linarith

theorem one_le_nucleusTilt (hb : 0 ≤ b) (hπ1 : π ≤ 1) : 1 ≤ nucleusTilt b π := by
  have h : 1 ≤ Real.exp b ^ 2 := one_le_pow₀ (Real.one_le_exp hb)
  unfold nucleusTilt
  nlinarith

theorem nucleusTilt_lt_exp (hb : 0 < b) (hπ : nucleusThreshold b < π) : nucleusTilt b π < Real.exp b := by
  have h1 : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  have h2 := exp_mul_lt hπ
  unfold nucleusTilt
  nlinarith

private theorem exp_half_cut (hD : 0 < nucleusTilt b π) :
    Real.exp (nucleusCut b π / 2) = Real.exp b / nucleusTilt b π := by
  rw [nucleusCut, mul_div_cancel_left₀ _ (two_ne_zero), Real.exp_log (by positivity)]

private theorem exp_eq_half_sq (ε : ℝ) : Real.exp ε = Real.exp (ε / 2) ^ 2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The transition point is positive and smaller than `2b` (for `π < 1`). -/
theorem nucleusCut_pos (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π ≤ 1) : 0 < nucleusCut b π := by
  have hD := one_le_nucleusTilt hb.le hπ1
  have := Real.log_pos ((one_lt_div (by linarith)).2 (nucleusTilt_lt_exp hb hπ))
  unfold nucleusCut
  linarith

theorem nucleusCut_lt (hb : 0 < b) (hπ1 : π < 1) : nucleusCut b π < 2 * b := by
  have h1 : 1 < Real.exp b ^ 2 := one_lt_pow₀ (Real.one_lt_exp_iff.2 hb) two_ne_zero
  have hD : 1 < nucleusTilt b π := by
    unfold nucleusTilt
    nlinarith
  have h := Real.log_pos hD
  rw [nucleusCut, Real.log_div (Real.exp_pos b).ne' (by linarith), Real.log_exp]
  linarith

/-- The first branch is the plateau plus a square. The square is zero at the transition point. -/
private theorem branch_eq (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (z : ℝ) :
    ((Real.exp b - z) ^ 2 / (Real.exp b ^ 2 - 1) + z ^ 2 * (1 - π)) / π =
      nucleusPlateau b π + nucleusTilt b π * (Real.exp b / nucleusTilt b π - z) ^ 2 / ((Real.exp b ^ 2 - 1) * π) := by
  have h1 : Real.exp b ^ 2 - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ (Real.one_lt_exp_iff.2 hb) two_ne_zero)).ne'
  have hD : nucleusTilt b π ≠ 0 := by linarith [one_le_nucleusTilt hb.le hπ1]
  rw [nucleusPlateau]
  field_simp
  rw [nucleusTilt]
  ring

/-- The profile below the transition point, as the plateau plus a square. -/
theorem nucleusDelta_eq_plateau_add (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hε : ε ≤ nucleusCut b π) :
    nucleusDelta b π ε = nucleusPlateau b π +
      nucleusTilt b π * (Real.exp b / nucleusTilt b π - Real.exp (ε / 2)) ^ 2 / ((Real.exp b ^ 2 - 1) * π) := by
  rw [nucleusDelta, ite_eq_left hε, exp_eq_half_sq ε, branch_eq hb hπ0 hπ1]

/-- **The two branches agree at the transition point.** -/
theorem nucleusDelta_cut (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) :
    ((Real.exp b - Real.exp (nucleusCut b π / 2)) ^ 2 / (Real.exp b ^ 2 - 1) +
      Real.exp (nucleusCut b π) * (1 - π)) / π = nucleusPlateau b π := by
  have hD : 0 < nucleusTilt b π := by linarith [one_le_nucleusTilt hb.le hπ1]
  rw [exp_eq_half_sq (nucleusCut b π), branch_eq hb hπ0 hπ1, exp_half_cut hD]
  simp

/-- From the transition point on, the profile is the plateau. -/
theorem nucleusDelta_of_cut_le (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hε : nucleusCut b π ≤ ε) :
    nucleusDelta b π ε = nucleusPlateau b π := by
  rcases hε.eq_or_lt with rfl | h
  · rw [nucleusDelta, ite_eq_left le_rfl, nucleusDelta_cut hb hπ0 hπ1]
  · rw [nucleusDelta, ite_eq_right h.not_ge]

/-- The profile is a continuous function of `ε`. -/
theorem continuous_nucleusDelta (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) : Continuous (nucleusDelta b π) := by
  unfold nucleusDelta
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  rintro x rfl
  exact nucleusDelta_cut hb hπ0 hπ1

/-- The profile does not increase with `ε`. -/
theorem antitone_nucleusDelta (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) : Antitone (nucleusDelta b π) := by
  have hD : 0 < nucleusTilt b π := by linarith [one_le_nucleusTilt hb.le hπ1]
  have hR : 0 < Real.exp b ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ (Real.one_lt_exp_iff.2 hb) two_ne_zero)
  intro x y hxy
  rcases le_total y (nucleusCut b π) with hy | hy
  · rw [nucleusDelta_eq_plateau_add hb hπ0 hπ1 hy, nucleusDelta_eq_plateau_add hb hπ0 hπ1 (hxy.trans hy)]
    have h1 : Real.exp (x / 2) ≤ Real.exp (y / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (y / 2) ≤ Real.exp b / nucleusTilt b π := by
      rw [← exp_half_cut hD]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : 0 ≤ Real.exp b / nucleusTilt b π - Real.exp (y / 2) := by linarith
    gcongr
  · rw [nucleusDelta_of_cut_le hb hπ0 hπ1 hy]
    rcases le_total x (nucleusCut b π) with hx | hx
    · rw [nucleusDelta_eq_plateau_add hb hπ0 hπ1 hx]
      exact le_add_of_nonneg_right (by positivity)
    · rw [nucleusDelta_of_cut_le hb hπ0 hπ1 hx]

/-- The plateau is a lower bound of the profile. -/
theorem nucleusPlateau_le_nucleusDelta (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (ε : ℝ) :
    nucleusPlateau b π ≤ nucleusDelta b π ε := by
  rw [← nucleusDelta_of_cut_le hb hπ0 hπ1 (le_max_right ε _)]
  exact antitone_nucleusDelta hb hπ0 hπ1 (le_max_left _ _)

/-- The value at `ε = 0` (the worst total variation distance): `((e^b - 1) / (e^b + 1) + 1 - π) / π`. The first term is
`tanh (b / 2)`, the value without truncation. -/
theorem nucleusDelta_zero (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π ≤ 1) :
    nucleusDelta b π 0 = ((Real.exp b - 1) / (Real.exp b + 1) + (1 - π)) / π := by
  have h1 : 0 < Real.exp b - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hb)
  have h2 : Real.exp b ^ 2 - 1 = (Real.exp b - 1) * (Real.exp b + 1) := by ring
  rw [nucleusDelta, ite_eq_left (nucleusCut_pos hb hπ hπ1).le, zero_div, Real.exp_zero, one_mul, h2, sq,
    mul_div_mul_left _ _ h1.ne']

/-- Above the threshold the profile is smaller than `1`: the failure is not complete. -/
theorem nucleusDelta_lt_one (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π ≤ 1) (hε : 0 ≤ ε) :
    nucleusDelta b π ε < 1 := by
  have hπ0 := pos_of_threshold hπ
  refine (antitone_nucleusDelta hb hπ0 hπ1 hε).trans_lt ?_
  have h2 := exp_mul_lt hπ
  have h3 : (Real.exp b - 1) / (Real.exp b + 1) < 2 * π - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [nucleusDelta_zero hb hπ hπ1, div_lt_one hπ0]
  linarith

/-- **The floor.** For each `b > 0` the plateau is larger than `(1 - π) / π`. -/
theorem floor_lt_nucleusPlateau (hb : 0 < b) (hπ0 : 0 < π) (hπ1 : π < 1) : (1 - π) / π < nucleusPlateau b π := by
  have h1 : 1 < Real.exp b ^ 2 := one_lt_pow₀ (Real.one_lt_exp_iff.2 hb) two_ne_zero
  have hD : 0 < nucleusTilt b π := by linarith [one_le_nucleusTilt hb.le hπ1.le]
  have h2 : nucleusTilt b π < Real.exp b ^ 2 := by
    unfold nucleusTilt
    nlinarith
  have h3 : 0 < 1 - π := by linarith
  rw [nucleusPlateau, div_lt_div_iff₀ hπ0 (by positivity)]
  have := mul_lt_mul_of_pos_left h2 (mul_pos h3 hπ0)
  linarith

/-- **The limit of the plateau** as `b → 0` is `(1 - π) / π`, not `0`. -/
theorem tendsto_nucleusPlateau (hπ0 : 0 < π) :
    Tendsto (fun b => nucleusPlateau b π) (𝓝 0) (𝓝 ((1 - π) / π)) := by
  have h : ContinuousAt (fun b => nucleusPlateau b π) 0 := by
    unfold nucleusPlateau nucleusTilt
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hπ0.ne']
  have h2 := h.tendsto
  simpa [nucleusPlateau, nucleusTilt] using h2

/-- For `1/2 < π`, the threshold condition holds for all small `b`. -/
theorem eventually_nucleusThreshold_lt (hπ : 1 / 2 < π) : ∀ᶠ b in 𝓝 (0 : ℝ), nucleusThreshold b < π := by
  have h : ContinuousAt nucleusThreshold 0 := by
    unfold nucleusThreshold
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  refine h.eventually_lt continuousAt_const ?_
  simp only [nucleusThreshold, Real.exp_zero]
  linarith

/-- **The limit of the whole profile** as `b → 0` with `b > 0`: for each fixed `ε ≥ 0` it is `(1 - π) / π`. -/
theorem tendsto_nucleusDelta (hπ : 1 / 2 < π) (hπ1 : π ≤ 1) (hε : 0 ≤ ε) :
    Tendsto (fun b => nucleusDelta b π ε) (𝓝[>] 0) (𝓝 ((1 - π) / π)) := by
  have hπ0 : 0 < π := by linarith
  have hup : Tendsto (fun b => ((Real.exp b - 1) / (Real.exp b + 1) + (1 - π)) / π) (𝓝[>] 0) (𝓝 ((1 - π) / π)) := by
    have h : ContinuousAt (fun b => ((Real.exp b - 1) / (Real.exp b + 1) + (1 - π)) / π) 0 := by
      refine ContinuousAt.div_const (ContinuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        continuousAt_const) _
      positivity
    have h2 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_nucleusPlateau hπ0).mono_left nhdsWithin_le_nhds) hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact nucleusPlateau_le_nucleusDelta hb hπ0 hπ1 ε
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nucleusThreshold_lt hπ)] with b hb hth
    rw [← nucleusDelta_zero hb hth hπ1]
    exact antitone_nucleusDelta hb hπ0 hπ1 hε

end Profile

/-! ### The upper bound -/

section Upper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The mass of an event under a truncated law. -/
theorem sum_truncLaw_eq (p : ι → ℝ) (N S : Finset ι) :
    ∑ i ∈ S, truncLaw p N i = (∑ i ∈ S ∩ N, p i) / ∑ i ∈ N, p i := by
  simp only [truncLaw]
  rw [← sum_filter, filter_mem_eq_inter, sum_div]

/-- The scalar inequality: `v` is at least the odds transform of `u`. -/
private theorem scalar_bound {E z u v : ℝ} (hE : 1 ≤ E) (hz : 1 ≤ z) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : u * (1 - v) ≤ E ^ 2 * (v * (1 - u))) : u - z ^ 2 * v ≤ (E - z) ^ 2 / (E ^ 2 - 1) := by
  rcases hE.eq_or_lt with rfl | hE
  · have h1 : u ≤ v := by linarith
    have h2 : 1 ≤ z ^ 2 := one_le_pow₀ hz
    simp only [one_pow, sub_self, div_zero]
    nlinarith
  · have hR : 0 < E ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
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

/-- The first branch is an upper bound for every `ε ≥ 0`. -/
private theorem trunc_le_branch {b π ε : ℝ} {s s' : ι → ℝ} (hb : 0 ≤ b) (h : ∀ i, |s i - s' i| ≤ b) (hπ0 : 0 < π)
    (hε : 0 ≤ ε) {N N' : Finset ι} (hN : π ≤ ∑ i ∈ N, softmax s i) (hN' : π ≤ ∑ i ∈ N', softmax s' i)
    (S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i ≤
      ((Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) + Real.exp ε * (1 - π)) / π := by
  have hne : N.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at hN
    linarith
  have : Nonempty ι := ⟨hne.choose⟩
  have hp := fun i => (softmax_pos s i).le
  have hq := fun i => (softmax_pos s' i).le
  rw [sum_truncLaw_eq, sum_truncLaw_eq]
  have hodds := softmax_odds_le h (S ∩ N)
  have e1 := sum_add_sum_compl (S ∩ N) (softmax s)
  have e2 := sum_add_sum_compl (S ∩ N) (softmax s')
  have e3 := sum_add_sum_compl N' (softmax s')
  rw [sum_softmax] at e1 e2 e3
  have hu0 : 0 ≤ ∑ i ∈ S ∩ N, softmax s i := sum_nonneg fun i _ => hp i
  have hu1 : 0 ≤ ∑ i ∈ (S ∩ N)ᶜ, softmax s i := sum_nonneg fun i _ => hp i
  have hv1 : 0 ≤ ∑ i ∈ (S ∩ N)ᶜ, softmax s' i := sum_nonneg fun i _ => hq i
  -- the second nucleus can remove at most its complement
  have hv : ∑ i ∈ S ∩ N, softmax s' i ≤ ∑ i ∈ S ∩ N', softmax s' i + ∑ i ∈ N'ᶜ, softmax s' i := by
    rw [← sum_union (disjoint_left.2 fun i hi hi' => mem_compl.1 hi' (mem_inter.1 hi).2)]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hq i
    by_cases hiN : i ∈ N'
    · exact mem_union_left _ (mem_inter.2 ⟨(mem_inter.1 hi).1, hiN⟩)
    · exact mem_union_right _ (mem_compl.2 hiN)
  set u := ∑ i ∈ S ∩ N, softmax s i
  set v := ∑ i ∈ S ∩ N, softmax s' i
  set A := ∑ i ∈ N, softmax s i
  set B := ∑ i ∈ N', softmax s' i
  have hP : u / A ≤ u / π := div_le_div_of_nonneg_left hu0 hπ0 hN
  have hB : 0 < B := hπ0.trans_le hN'
  have hQ : 1 - (1 - v) / π ≤ (∑ i ∈ S ∩ N', softmax s' i) / B := by
    have h1 : (1 - v) / B ≤ (1 - v) / π := div_le_div_of_nonneg_left (by linarith) hπ0 hN'
    have h2 : 1 - (1 - v) / B ≤ (∑ i ∈ S ∩ N', softmax s' i) / B := by
      rw [one_sub_div hB.ne', div_le_div_iff_of_pos_right hB]
      linarith
    linarith
  have hs : u - Real.exp (ε / 2) ^ 2 * v ≤ (Real.exp b - Real.exp (ε / 2)) ^ 2 / (Real.exp b ^ 2 - 1) := by
    refine scalar_bound (Real.one_le_exp hb) (Real.one_le_exp (by linarith)) hu0 (by linarith) ?_
    rw [← Real.exp_nat_mul, Nat.cast_two, show 1 - v = ∑ i ∈ (S ∩ N)ᶜ, softmax s' i by linarith,
      show 1 - u = ∑ i ∈ (S ∩ N)ᶜ, softmax s i by linarith]
    exact hodds
  rw [← exp_eq_half_sq] at hs
  have hQ2 := mul_le_mul_of_nonneg_left hQ (Real.exp_pos ε).le
  calc _ ≤ u / π - Real.exp ε * (1 - (1 - v) / π) := by linarith
    _ = (u - Real.exp ε * v + Real.exp ε * (1 - π)) / π := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hπ0.le

/-- **The upper bound.** Two neighbouring score vectors, any two kept sets with softmax mass at least `π`, any event `S`
and any `ε ≥ 0`: the value `P(S) - e^ε Q(S)` is at most `nucleusDelta b π ε`. The kept sets need no order and no
minimality; so the bound holds for each rule that keeps a mass of at least `π`. -/
theorem trunc_profile_le_nucleusDelta {a b π ε : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') (hπ : nucleusThreshold b < π)
    (hε : 0 ≤ ε) {N N' : Finset ι} (hN : π ≤ ∑ i ∈ N, softmax s i) (hN' : π ≤ ∑ i ∈ N', softmax s' i)
    (S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i ≤ nucleusDelta b π ε := by
  have hπ0 := pos_of_threshold hπ
  obtain ⟨i₀, -⟩ := nucleus_inter_nonempty h.2.2 hπ hN hN'
  have : Nonempty ι := ⟨i₀⟩
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 i₀)
  have hπ1 : π ≤ 1 := by
    rw [← sum_softmax s]
    exact hN.trans (sum_le_sum_of_subset_of_nonneg (subset_univ N) fun i _ _ => (softmax_pos s i).le)
  by_cases hc : ε ≤ nucleusCut b π
  · rw [nucleusDelta, ite_eq_left hc]
    exact trunc_le_branch hb h.2.2 hπ0 hε hN hN' S
  · rw [nucleusDelta, ite_eq_right hc]
    -- the value decreases with `ε`: compare with the transition point
    have hQ : 0 ≤ ∑ i ∈ S, truncLaw (softmax s') N' i :=
      sum_nonneg fun i _ => truncLaw_nonneg (fun i => (softmax_pos s' i).le) N' i
    rcases hb.eq_or_lt with rfl | hb
    · have h0 := trunc_le_branch le_rfl h.2.2 hπ0 le_rfl hN hN' S
      have h1 := mul_le_mul_of_nonneg_right (Real.one_le_exp hε) hQ
      have h2 : nucleusPlateau 0 π = (1 - π) / π := by simp [nucleusPlateau, nucleusTilt]
      simp only [Real.exp_zero, zero_div, sub_self, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add] at h0
      rw [h2]
      linarith
    · have h0 := trunc_le_branch hb.le h.2.2 hπ0 (nucleusCut_pos hb hπ hπ1).le hN hN' S
      have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (not_le.1 hc).le) hQ
      rw [nucleusDelta_cut hb hπ0 hπ1] at h0
      linarith

/-- **Comparison with `trunc_profile_le`.** Write `X = (V - 1) e^a` and `δ = nucleusDelta b π ε`. The new bound is at most the
old bound `1 - 1 / (1 + X)` if and only if `δ / (1 - δ) ≤ X`. So it is better for each large vocabulary, and it does not
depend on `V` or `a`. For a very small `X` (for example `V = 1`) the old bound is better. -/
theorem nucleusDelta_le_old_bound_iff {b π ε X : ℝ} (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π ≤ 1)
    (hε : 0 ≤ ε) (hX : 0 ≤ X) :
    nucleusDelta b π ε ≤ 1 - 1 / (1 + X) ↔ nucleusDelta b π ε / (1 - nucleusDelta b π ε) ≤ X := by
  have h1 := nucleusDelta_lt_one hb hπ hπ1 hε
  rw [div_le_iff₀ (by linarith), one_sub_div (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Upper

/-! ### The values of nucleus sampling, and the finite witness for the plateau -/

section Values

/-- All values `P(S) - e^ε Q(S)` of nucleus sampling with the candidates `ι`: the scores are neighbours in the box, `N` and `N'`
are nuclei for the target mass `π`, `P` and `Q` are the two truncated laws, and `S` is an event. -/
def nucleusValues (ι : Type*) [Fintype ι] [DecidableEq ι] (a b π ε : ℝ) : Set ℝ :=
  {x | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι, IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧
    ∃ S : Finset ι, x = ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b π ε : ℝ}

/-- `nucleusDelta b π ε` is an upper bound of all values, for each finite set of candidates and each `a`. -/
theorem nucleusDelta_mem_upperBounds (hπ : nucleusThreshold b < π) (hε : 0 ≤ ε) :
    nucleusDelta b π ε ∈ upperBounds (nucleusValues ι a b π ε) := by
  rintro _ ⟨s, s', hadj, N, N', hN, hN', S, rfl⟩
  exact trunc_profile_le_nucleusDelta hadj hπ hε hN.2.1 hN'.2.1 S

omit [DecidableEq ι] in
/-- The softmax law of the logarithms of positive weights with a common shift. -/
private theorem softmax_log_add {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) (i : ι) :
    softmax (fun j => Real.log (w j) + c) i = w i / ∑ j, w j := by
  rw [softmax_add_const]
  simp only [softmax, Real.exp_log (hw _)]

/-- The first weights of the witness: the group `L` (`n` items), the single item `C`, the group `G` (`n` items). -/
private noncomputable def witnessWeight (n : ℕ) (x y z : ℝ) : Fin n ⊕ Unit ⊕ Fin n → ℝ
  | .inl _ => x / n
  | .inr (.inl _) => y
  | .inr (.inr _) => z / n

private theorem sum_witnessWeight {n : ℕ} (hn : 0 < n) (x y z : ℝ) : ∑ i, witnessWeight n x y z i = x + (y + z) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Fintype.sum_sum_type, witnessWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_unit, Nat.cast_one, one_mul]
  field_simp

/-- **The plateau is attained at a finite vocabulary.** For `0 < b` and `nucleusThreshold b < π < 1` there are a number `n`
and a width `a₀` such that for each `a ≥ a₀` there are neighbouring scores in the box on `2 n + 1` candidates, a nucleus for
each of them, and an event `S`, whose value is `nucleusPlateau b π` for **every** real `ε`. (The second kept set does not
contain an item of `S`: the value is the lost mass.) -/
theorem exists_eq_nucleusPlateau (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∃ s s' : Fin n ⊕ Unit ⊕ Fin n → ℝ, BoxAdj a b s s' ∧
      ∃ N N' S : Finset (Fin n ⊕ Unit ⊕ Fin n), IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧
        ∑ i ∈ S, truncLaw (softmax s') N' i = 0 ∧
        ∀ ε : ℝ, ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i =
          nucleusPlateau b π := by
  have hπ0 := pos_of_threshold hπ
  have hEr := exp_mul_lt hπ
  have hE : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  have hD1 := one_le_nucleusTilt hb.le hπ1.le
  have hr : 0 < 1 - π := by linarith
  set E := Real.exp b with hEdef
  set D := nucleusTilt b π with hDdef
  have hDeq : D = π + E ^ 2 * (1 - π) := rfl
  have hD0 : 0 < D := by linarith
  have hE0 : 0 < E := by linarith
  have hDR : D ≤ E ^ 2 := by nlinarith
  set u := E ^ 2 * (1 - π) / D with hu
  have hu0 : 0 < u := by positivity
  have huπ : u < π := by
    rw [hu, div_lt_iff₀ hD0, hDeq]
    nlinarith [mul_pos hr hE0]
  have hur : 1 - π ≤ u := by
    rw [hu, le_div_iff₀ hD0]
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 - π) / (π - u))
  have hn0 : 0 < n := by
    have : 0 < (1 - π) / (π - u) := div_pos hr (by linarith)
    exact_mod_cast this.trans_le hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hC : (1 - π) / n ≤ π - u := by
    rw [div_le_iff₀ (by linarith)] at hn
    rw [div_le_iff₀ hnR]
    linarith
  have hC0 : 0 < π - u := by linarith
  -- the two families of weights
  set w := witnessWeight n u (π - u) (1 - π) with hw
  set w' := witnessWeight n (1 - π) ((π - u) * D) ((1 - π) * D) with hw'
  have hwpos : ∀ i, 0 < w i := by
    rintro (i | i | i) <;> simp only [hw, witnessWeight] <;> positivity
  have hwpos' : ∀ i, 0 < w' i := by
    rintro (i | i | i) <;> simp only [hw', witnessWeight] <;> positivity
  have hsum : ∑ i, w i = 1 := by
    rw [hw, sum_witnessWeight hn0]
    ring
  have huD : u * D = E ^ 2 * (1 - π) := div_mul_cancel₀ _ hD0.ne'
  have hsum' : ∑ i, w' i = 1 := by
    rw [hw', sum_witnessWeight hn0]
    linear_combination -huD + hDeq
  -- a common bound of the logarithms
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, |Real.log (w i)| ≤ M ∧ |Real.log (w' i)| ≤ M :=
    ⟨∑ i, (|Real.log (w i)| + |Real.log (w' i)|), fun i => by
      have := single_le_sum (f := fun i => |Real.log (w i)| + |Real.log (w' i)|) (fun i _ => by positivity) (mem_univ i)
      constructor <;> linarith [abs_nonneg (Real.log (w i)), abs_nonneg (Real.log (w' i))]⟩
  set K := Real.log (E / D) with hK
  -- the second weights are the first weights times `e^(-b)` or `e^b`, divided by `E / D`
  have hlogL : ∀ i, Real.log (w' (.inl i)) + K = Real.log (w (.inl i)) - b := by
    intro i
    have h1 : w' (.inl i) * (E / D) = w (.inl i) * E⁻¹ := by
      simp only [hw, hw', witnessWeight, hu]
      field_simp
    have h2 := congrArg Real.log h1
    rwa [Real.log_mul (hwpos' _).ne' (by positivity), Real.log_mul (hwpos _).ne' (by positivity), Real.log_inv, hEdef,
      Real.log_exp] at h2
  have hlogR : ∀ i, Real.log (w' (.inr i)) + K = Real.log (w (.inr i)) + b := by
    intro i
    have h1 : w' (.inr i) * (E / D) = w (.inr i) * E := by
      rcases i with i | i <;> simp only [hw, hw', witnessWeight] <;> field_simp
    have h2 := congrArg Real.log h1
    rwa [Real.log_mul (hwpos' _).ne' (by positivity), Real.log_mul (hwpos _).ne' (by positivity), hEdef,
      Real.log_exp] at h2
  refine ⟨n, 2 * M + 2 * |K|, fun a ha => ⟨fun i => Real.log (w i) + (M + |K|), fun i => Real.log (w' i) + (K + (M + |K|)),
    ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := abs_le.1 (hM i).1
    have h2 := abs_nonneg K
    constructor <;> linarith
  · have h1 := abs_le.1 (hM i).2
    have h2 := neg_abs_le K
    have h3 := le_abs_self K
    constructor <;> linarith
  · rcases i with i | i
    · rw [show Real.log (w (.inl i)) + (M + |K|) - (Real.log (w' (.inl i)) + (K + (M + |K|))) = b by
        linarith [hlogL i], abs_of_pos hb]
    · rw [show Real.log (w (.inr i)) + (M + |K|) - (Real.log (w' (.inr i)) + (K + (M + |K|))) = -b by
        linarith [hlogR i], abs_neg, abs_of_pos hb]
  have hp : softmax (fun i => Real.log (w i) + (M + |K|)) = w := by
    funext i
    rw [softmax_log_add hwpos, hsum, div_one]
  have hq : softmax (fun i => Real.log (w' i) + (K + (M + |K|))) = w' := by
    funext i
    rw [softmax_log_add hwpos', hsum', div_one]
  rw [hp, hq]
  -- the kept sets: the complement of `G` and the complement of `L`
  set G : Finset (Fin n ⊕ Unit ⊕ Fin n) := univ.image fun i => .inr (.inr i) with hG
  set L : Finset (Fin n ⊕ Unit ⊕ Fin n) := univ.image fun i => .inl i with hL
  have hinjG : Function.Injective fun i : Fin n => (Sum.inr (Sum.inr i) : Fin n ⊕ Unit ⊕ Fin n) :=
    fun i j h => by simpa using h
  have hinjL : Function.Injective fun i : Fin n => (Sum.inl i : Fin n ⊕ Unit ⊕ Fin n) := fun i j h => by simpa using h
  have hmG : ∑ i ∈ Gᶜ, w i = π := by
    have h1 := sum_add_sum_compl G w
    have h2 : ∑ i ∈ G, w i = 1 - π := by
      rw [hG, sum_image fun i _ j _ h => hinjG h]
      simp only [hw, witnessWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  have hmL : ∑ i ∈ Lᶜ, w' i = π := by
    have h1 := sum_add_sum_compl L w'
    have h2 : ∑ i ∈ L, w' i = 1 - π := by
      rw [hL, sum_image fun i _ j _ h => hinjL h]
      simp only [hw', witnessWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  have hLw : ∑ i ∈ L, w i = u := by
    rw [hL, sum_image fun i _ j _ h => hinjL h]
    simp only [hw, witnessWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hLG : L ∩ Gᶜ = L := by
    refine inter_eq_left.2 fun i hi => mem_compl.2 fun hi' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    simp [hG] at hi'
  have hQ0 : ∑ i ∈ L, truncLaw w' Lᶜ i = 0 := by
    rw [sum_truncLaw_eq, inter_compl, sum_empty, zero_div]
  refine ⟨Gᶜ, Lᶜ, L, ⟨fun i hi j hj => ?_, hmG.ge, fun i hi => ?_⟩, ⟨fun i hi j hj => ?_, hmL.ge, fun i hi => ?_⟩, hQ0,
    fun ε => ?_⟩
  · rw [mem_compl, not_not] at hj
    obtain ⟨j, -, rfl⟩ := mem_image.1 hj
    rcases i with i | i | i
    · simp only [hw, witnessWeight]
      gcongr
    · simpa only [hw, witnessWeight] using hC
    · simp [hG] at hi
  · have := add_sum_erase _ w hi
    linarith [hwpos i]
  · rw [mem_compl, not_not] at hj
    obtain ⟨j, -, rfl⟩ := mem_image.1 hj
    rcases i with i | i | i
    · simp [hL] at hi
    · simp only [hw', witnessWeight]
      nlinarith
    · simp only [hw', witnessWeight]
      gcongr
      nlinarith
  · have := add_sum_erase _ w' hi
    linarith [hwpos' i]
  · rw [hQ0, mul_zero, sub_zero, sum_truncLaw_eq, hLG, hLw, hmG, nucleusPlateau, ← hEdef, ← hDdef, hu]
    field_simp

/-- **The exact profile for large `ε`, at a finite vocabulary.** For `ε ≥ nucleusCut b π` and a sufficiently wide box there is a
finite vocabulary for which the largest value of nucleus sampling is exactly `nucleusDelta b π ε = nucleusPlateau b π`. -/
theorem isGreatest_nucleusPlateau (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∀ ε ≥ nucleusCut b π,
      IsGreatest (nucleusValues (Fin n ⊕ Unit ⊕ Fin n) a b π ε) (nucleusPlateau b π) := by
  obtain ⟨n, a₀, h⟩ := exists_eq_nucleusPlateau hb hπ hπ1
  refine ⟨n, a₀, fun a ha ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨s, s', hadj, N, N', S, hN, hN', -, hv⟩ := h a ha
    exact ⟨s, s', hadj, N, N', hN, hN', S, (hv ε).symm⟩
  · rw [← nucleusDelta_of_cut_le hb (pos_of_threshold hπ) hπ1.le hε]
    exact nucleusDelta_mem_upperBounds hπ ((nucleusCut_pos hb hπ hπ1.le).le.trans hε)

end Values

/-! ### Sharpness for a large vocabulary, for every tie rule -/

section Sharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b π ε : ℝ}

omit [Fintype ι] in
/-- If each item of `H` is more probable than each item outside `H`, a nucleus is inside `H` or contains `H`. -/
private theorem nucleus_subset_or {p : ι → ℝ} {N H : Finset ι} (hN : IsNucleus p π N)
    (hH : ∀ i ∈ H, ∀ j ∉ H, p j < p i) : N ⊆ H ∨ H ⊆ N := by
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨j, hj, hjH⟩, i, hi, hiN⟩ := hcon
  exact (hH i hi j hjH).not_ge (hN.1 j hj i hiN)

omit [Fintype ι] in
/-- The mass of a nucleus is less than `π` plus the largest atom. -/
private theorem nucleus_mass_lt {p : ι → ℝ} {N : Finset ι} {κ : ℝ} (hπ0 : 0 < π) (hN : IsNucleus p π N)
    (hκ : ∀ i, p i ≤ κ) : ∑ i ∈ N, p i < π + κ := by
  have hne : N.Nonempty := by
    by_contra h0
    have := hN.2.1
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at this
    linarith
  obtain ⟨i, hi⟩ := hne
  have := add_sum_erase N p hi
  linarith [hN.2.2 i hi, hκ i]

omit [Fintype ι] in
/-- A lower bound for the first law: the group `H` comes first and has mass at most `π`. -/
private theorem le_first_law {p : ι → ℝ} {N H : Finset ι} {κ : ℝ} (hπ0 : 0 < π) (hp : ∀ i, 0 ≤ p i)
    (hN : IsNucleus p π N) (hκ0 : 0 ≤ κ) (hκ : ∀ i, p i ≤ κ) (hH : ∀ i ∈ H, ∀ j ∉ H, p j < p i)
    (hm : ∑ i ∈ H, p i ≤ π) : (∑ i ∈ H, p i) / (π + κ) ≤ ∑ i ∈ H, truncLaw p N i := by
  have hlt := nucleus_mass_lt hπ0 hN hκ
  have hpos : 0 < ∑ i ∈ N, p i := hπ0.trans_le hN.2.1
  rw [sum_truncLaw_eq]
  rcases nucleus_subset_or hN hH with h | h
  · rw [inter_eq_right.2 h, div_self hpos.ne', div_le_one (by linarith)]
    linarith
  · rw [inter_eq_left.2 h]
    exact div_le_div_of_nonneg_left (sum_nonneg fun i _ => hp i) hpos hlt.le

/-- An upper bound for the second law: the group `H` comes last. -/
private theorem second_law_le {q : ι → ℝ} {N H : Finset ι} {κ : ℝ} (hπ0 : 0 < π) (hq1 : ∑ i, q i = 1)
    (hN : IsNucleus q π N) (hκ : ∀ i, q i ≤ κ) (hH : ∀ i ∉ H, ∀ j ∈ H, q j < q i) :
    ∑ i ∈ H, truncLaw q N i ≤ max 0 (∑ i ∈ H, q i - (1 - π) + κ) / π := by
  have hlt := nucleus_mass_lt hπ0 hN hκ
  have hpos : 0 < ∑ i ∈ N, q i := hπ0.trans_le hN.2.1
  have hH' : ∀ i ∈ Hᶜ, ∀ j ∉ Hᶜ, q j < q i := fun i hi j hj =>
    hH i (mem_compl.1 hi) j (by rwa [mem_compl, not_not] at hj)
  rw [sum_truncLaw_eq]
  rcases nucleus_subset_or hN hH' with h | h
  · have h0 : H ∩ N = ∅ := disjoint_iff_inter_eq_empty.1 (disjoint_right.2 fun i hi => mem_compl.1 (h hi))
    rw [h0, sum_empty, zero_div]
    exact div_nonneg (le_max_left _ _) hπ0.le
  · have e1 := sum_add_sum_compl H q
    have e2 : ∑ i ∈ H ∩ N, q i + ∑ i ∈ Hᶜ, q i = ∑ i ∈ N, q i := by
      rw [← sum_union (disjoint_left.2 fun i hi hi' => mem_compl.1 hi' (mem_inter.1 hi).1)]
      refine sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      have := @h i
      simp only [mem_union, mem_inter, mem_compl] at this ⊢
      tauto
    calc _ ≤ max 0 (∑ i ∈ H, q i - (1 - π) + κ) / ∑ i ∈ N, q i := by
          refine div_le_div_of_nonneg_right (le_max_of_le_right ?_) hpos.le
          linarith
      _ ≤ _ := div_le_div_of_nonneg_left (le_max_left _ _) hπ0 hN.2.1

/-- The score `x` on `H` and `y` outside `H`. -/
private noncomputable def twoScore (H : Finset ι) (x y : ℝ) (i : ι) : ℝ := if i ∈ H then x else y

private theorem sum_exp_twoScore (H : Finset ι) (x y : ℝ) :
    ∑ i, Real.exp (twoScore H x y i) = H.card * Real.exp x + ((Fintype.card ι : ℝ) - H.card) * Real.exp y := by
  have h1 : ∑ i ∈ H, Real.exp (twoScore H x y i) = H.card * Real.exp x := by
    rw [sum_congr rfl fun i hi => by rw [twoScore, ite_eq_left hi], sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Hᶜ, Real.exp (twoScore H x y i) = ((Fintype.card ι : ℝ) - H.card) * Real.exp y := by
    rw [sum_congr rfl fun i hi => by rw [twoScore, ite_eq_right (mem_compl.1 hi)], sum_const, nsmul_eq_mul, card_compl,
      Nat.cast_sub (card_le_univ H)]
  rw [← sum_add_sum_compl H, h1, h2]

private theorem sum_softmax_twoScore [Nonempty ι] (H : Finset ι) (x y : ℝ) :
    ∑ i ∈ H, softmax (twoScore H x y) i = (H.card : ℝ) / Fintype.card ι * Real.exp x /
      ((H.card : ℝ) / Fintype.card ι * Real.exp x + (1 - (H.card : ℝ) / Fintype.card ι) * Real.exp y) := by
  have hV : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ i ∈ H, softmax (twoScore H x y) i = ∑ _i ∈ H, Real.exp x / ∑ j, Real.exp (twoScore H x y j) :=
    sum_congr rfl fun i hi => by rw [softmax, twoScore, ite_eq_left hi]
  rw [h1, sum_const, nsmul_eq_mul, sum_exp_twoScore, ← mul_div_assoc]
  rw [← mul_div_mul_left _ _ (inv_pos.2 hV).ne']
  congr 1
  · ring
  · field_simp

omit [DecidableEq ι] in
/-- For scores in `[0, c]` each softmax atom is at most `e^c / V`. -/
private theorem softmax_le_atom {s : ι → ℝ} {c : ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ c) (i : ι) :
    softmax s i ≤ Real.exp c / Fintype.card ι := by
  have hV : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hs i).2) hV ?_
  calc (Fintype.card ι : ℝ) = ∑ _j : ι, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun j _ => Real.one_le_exp (hs j).1

omit [DecidableEq ι] in
private theorem softmax_lt_of_lt {s : ι → ℝ} {i j : ι} (h : s j < s i) : softmax s j < softmax s i := by
  have : Nonempty ι := ⟨i⟩
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 h) (sum_pos (fun l _ => Real.exp_pos _) univ_nonempty)

/-- The finite lower bound. The first scores are `c + η` on `H` and `c` outside; the second scores are `0` on `H` and `2 c`
outside. The bound holds for **all** nuclei of the two inputs. -/
private theorem finite_lower_bound [Nonempty ι] {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcb : c + η ≤ b) (hπ0 : 0 < π)
    {H N N' : Finset ι} (hm : ∑ i ∈ H, softmax (twoScore H (c + η) c) i ≤ π)
    (hN : IsNucleus (softmax (twoScore H (c + η) c)) π N) (hN' : IsNucleus (softmax (twoScore H 0 (2 * c))) π N') :
    (∑ i ∈ H, softmax (twoScore H (c + η) c) i) / (π + Real.exp (2 * b) / Fintype.card ι) -
      Real.exp ε * (max 0 (∑ i ∈ H, softmax (twoScore H 0 (2 * c)) i - (1 - π) + Real.exp (2 * b) / Fintype.card ι) / π) ≤
    ∑ i ∈ H, truncLaw (softmax (twoScore H (c + η) c)) N i -
      Real.exp ε * ∑ i ∈ H, truncLaw (softmax (twoScore H 0 (2 * c))) N' i := by
  have h1 := le_first_law hπ0 (fun i => (softmax_pos _ i).le) hN (by positivity : 0 ≤ Real.exp (2 * b) / Fintype.card ι)
    (softmax_le_atom fun i => by unfold twoScore; split_ifs <;> constructor <;> linarith)
    (fun i hi j hj => softmax_lt_of_lt (by rw [twoScore, twoScore, ite_eq_left hi, ite_eq_right hj]; linarith)) hm
  have h2 := second_law_le hπ0 (sum_softmax _) hN' (κ := Real.exp (2 * b) / Fintype.card ι)
    (softmax_le_atom fun i => by unfold twoScore; split_ifs <;> constructor <;> linarith)
    (fun i hi j hj => softmax_lt_of_lt (by rw [twoScore, twoScore, ite_eq_left hj, ite_eq_right hi]; linarith))
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
  linarith

/-- The best share `u` of the group `H`. The limit value of the construction is `nucleusDelta b π ε`. -/
private theorem exists_share (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) (hε : 0 ≤ ε) :
    ∃ u, 0 ≤ u ∧ u < π ∧ 1 - π ≤ u / (u + (1 - u) * Real.exp b ^ 2) ∧
      u / π - Real.exp ε * ((u / (u + (1 - u) * Real.exp b ^ 2) - (1 - π)) / π) = nucleusDelta b π ε := by
  have hπ0 := pos_of_threshold hπ
  have hEr := exp_mul_lt hπ
  have hE : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
  have hD1 := one_le_nucleusTilt hb.le hπ1.le
  have hr : 0 < 1 - π := by linarith
  have hR : 0 < Real.exp b ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hE two_ne_zero)
  have hD0 : 0 < nucleusTilt b π := by linarith
  rcases le_total ε (nucleusCut b π) with hc | hc
  · have hz1 : 1 ≤ Real.exp (ε / 2) := Real.one_le_exp (by linarith)
    have hz2 : Real.exp (ε / 2) ≤ Real.exp b / nucleusTilt b π := by
      rw [← exp_half_cut hD0]
      exact Real.exp_le_exp.2 (by linarith)
    have hzD := mul_le_mul_of_nonneg_left hD1 (by linarith : 0 ≤ Real.exp (ε / 2))
    rw [le_div_iff₀ hD0] at hz2
    have hzE : Real.exp (ε / 2) ≤ Real.exp b := by linarith
    rw [nucleusTilt] at hz2
    rw [nucleusDelta, ite_eq_left hc, exp_eq_half_sq ε]
    set E := Real.exp b
    set z := Real.exp (ε / 2)
    have hw : (E ^ 2 - E * z) / (E ^ 2 - 1) + (1 - (E ^ 2 - E * z) / (E ^ 2 - 1)) * E ^ 2 = E * z := by
      field_simp
      ring
    refine ⟨(E ^ 2 - E * z) / (E ^ 2 - 1), div_nonneg (by nlinarith) hR.le, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hR]
      nlinarith
    · rw [hw, div_div, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [hw]
      field_simp
      ring
  · rw [nucleusDelta_of_cut_le hb hπ0 hπ1.le hc, nucleusPlateau]
    have hDeq : nucleusTilt b π = π + Real.exp b ^ 2 * (1 - π) := rfl
    set E := Real.exp b
    set D := nucleusTilt b π
    have hw : E ^ 2 * (1 - π) / D + (1 - E ^ 2 * (1 - π) / D) * E ^ 2 = E ^ 2 / D := by
      field_simp
      rw [hDeq]
      ring
    have hh : E ^ 2 * (1 - π) / D / (E ^ 2 / D) = 1 - π := by field_simp
    refine ⟨E ^ 2 * (1 - π) / D, by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hD0, hDeq]
      nlinarith [mul_pos hr (by linarith : 0 < E)]
    · rw [hw, hh]
    · rw [hw, hh]
      field_simp
      ring

/-- **Sharpness for a large vocabulary, for every tie rule.** Let `0 < b`, `2 b ≤ a`, `nucleusThreshold b < π < 1` and `ε ≥ 0`.
For each `x < nucleusDelta b π ε` and for all sufficiently large `n` there are neighbouring scores in the box on `n`
candidates such that **all** nuclei `N` of the first input and **all** nuclei `N'` of the second input give an event with
the value more than `x`. So no choice inside ties can avoid the value. The case `a = 2 b` is included. -/
theorem eventually_lt_nucleus_value (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1)
    (hε : 0 ≤ ε) {x : ℝ} (hx : x < nucleusDelta b π ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s s' : Fin n → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset (Fin n), ∀ N N' : Finset (Fin n),
      IsNucleus (softmax s) π N → IsNucleus (softmax s') π N' →
        x < ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i := by
  have hπ0 := pos_of_threshold hπ
  obtain ⟨u, hu0, huπ, hur, hval⟩ := exists_share hb hπ hπ1 hε
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hcast
  have hν : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n) atTop (𝓝 u) := (tendsto_nat_floor_mul_div_atTop hu0).comp hcast
  have hc : Tendsto (fun n : ℕ => b - (n : ℝ)⁻¹) atTop (𝓝 b) := by simpa using tendsto_const_nhds.sub hinv
  have hκ : Tendsto (fun n : ℕ => Real.exp (2 * b) / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (Real.exp (2 * b))
  have hexp : ∀ {f : ℕ → ℝ} {y : ℝ}, Tendsto f atTop (𝓝 y) → Tendsto (fun n => Real.exp (f n)) atTop (𝓝 (Real.exp y)) :=
    fun h => (Real.continuous_exp.tendsto _).comp h
  -- the masses of the group
  have hP : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n * Real.exp (b - (n : ℝ)⁻¹ + (n : ℝ)⁻¹) /
      ((⌊u * n⌋₊ : ℝ) / n * Real.exp (b - (n : ℝ)⁻¹ + (n : ℝ)⁻¹) +
        (1 - (⌊u * n⌋₊ : ℝ) / n) * Real.exp (b - (n : ℝ)⁻¹))) atTop (𝓝 u) := by
    have h1 := hν.mul (hexp (hc.add hinv))
    have h2 := h1.div (h1.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hν).mul (hexp hc)))
      (by rw [add_zero, ← add_mul]; simp)
    have h3 : u * Real.exp (b + 0) / (u * Real.exp (b + 0) + (1 - u) * Real.exp b) = u := by
      rw [add_zero, ← add_mul, add_sub_cancel, one_mul, mul_div_assoc, div_self (Real.exp_pos b).ne', mul_one]
    rwa [h3] at h2
  have hu1 : 0 < 1 - u := by linarith
  have hQ : Tendsto (fun n : ℕ => (⌊u * n⌋₊ : ℝ) / n * Real.exp 0 / ((⌊u * n⌋₊ : ℝ) / n * Real.exp 0 +
      (1 - (⌊u * n⌋₊ : ℝ) / n) * Real.exp (2 * (b - (n : ℝ)⁻¹)))) atTop
      (𝓝 (u / (u + (1 - u) * Real.exp b ^ 2))) := by
    have h1 := hν.mul_const (Real.exp 0)
    have h2 := h1.div (h1.add ((tendsto_const_nhds (x := (1 : ℝ)).sub hν).mul (hexp (hc.const_mul 2))))
      (by positivity)
    have h3 : u * Real.exp 0 / (u * Real.exp 0 + (1 - u) * Real.exp (2 * b)) = u / (u + (1 - u) * Real.exp b ^ 2) := by
      rw [Real.exp_zero, mul_one, show Real.exp (2 * b) = Real.exp b ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    rwa [h3] at h2
  -- the lower bound of the values converges to the profile
  have hF := (hP.div (tendsto_const_nhds (x := π).add hκ) (by simpa using hπ0.ne')).sub
    ((((tendsto_const_nhds (x := (0 : ℝ))).max ((hQ.sub_const (1 - π)).add hκ)).div_const π).const_mul (Real.exp ε))
  rw [add_zero, add_zero, max_eq_right (by linarith), hval] at hF
  filter_upwards [hF.eventually_const_lt hx, hP.eventually_le_const huπ, hc.eventually_const_lt hb,
    eventually_gt_atTop 0] with n h1 h2 h3 hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfloor : ⌊u * n⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    nlinarith
  obtain ⟨H, -, hH⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := ⌊u * n⌋₊) (by simpa using hfloor)
  have hinvpos : 0 < (n : ℝ)⁻¹ := by positivity
  refine ⟨twoScore H (b - (n : ℝ)⁻¹ + (n : ℝ)⁻¹) (b - (n : ℝ)⁻¹), twoScore H 0 (2 * (b - (n : ℝ)⁻¹)),
    ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, H, fun N N' hN hN' => ?_⟩
  · unfold twoScore
    split_ifs <;> constructor <;> linarith
  · unfold twoScore
    split_ifs <;> constructor <;> linarith
  · unfold twoScore
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hPeq := sum_softmax_twoScore H (b - (n : ℝ)⁻¹ + (n : ℝ)⁻¹) (b - (n : ℝ)⁻¹)
    have hQeq := sum_softmax_twoScore H 0 (2 * (b - (n : ℝ)⁻¹))
    rw [hH, Fintype.card_fin] at hPeq hQeq
    have h4 := finite_lower_bound (b := b) (ε := ε) h3 hinvpos (by linarith) hπ0 (by rw [hPeq]; exact h2) hN hN'
    rw [hPeq, hQeq, Fintype.card_fin] at h4
    exact h1.trans_le h4

/-- Nuclei exist, so the sharpness theorem gives values of nucleus sampling. -/
theorem eventually_exists_nucleusValues (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1)
    (hε : 0 ≤ ε) {x : ℝ} (hx : x < nucleusDelta b π ε) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ nucleusValues (Fin n) a b π ε, x < y := by
  filter_upwards [eventually_lt_nucleus_value hb hba hπ hπ1 hε hx, eventually_gt_atTop 0] with n h hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, s', hadj, S, hS⟩ := h
  obtain ⟨N, hN⟩ := exists_isNucleus (p := softmax s) (π := π) (by rw [sum_softmax]; exact hπ1.le)
  obtain ⟨N', hN'⟩ := exists_isNucleus (p := softmax s') (π := π) (by rw [sum_softmax]; exact hπ1.le)
  exact ⟨_, ⟨s, s', hadj, N, N', hN, hN', S, rfl⟩, hS N N' hN hN'⟩

/-- **The exact profile, uniform in the vocabulary.** For `0 < b`, `2 b ≤ a`, `nucleusThreshold b < π < 1` and `ε ≥ 0` the least
upper bound of all values of nucleus sampling, over all finite vocabularies, is `nucleusDelta b π ε`. -/
theorem isLUB_nucleusValues (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) (hε : 0 ≤ ε) :
    IsLUB (⋃ n : ℕ, nucleusValues (Fin n) a b π ε) (nucleusDelta b π ε) := by
  refine ⟨?_, fun y hy => le_of_forall_lt fun x hx => ?_⟩
  · rintro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact nucleusDelta_mem_upperBounds hπ hε hn
  · obtain ⟨n, z, hz, hxz⟩ := (eventually_exists_nucleusValues hb hba hπ hπ1 hε hx).exists
    exact hxz.trans_le (hy (Set.mem_iUnion.2 ⟨n, hz⟩))

/-- The worst-case profile of nucleus sampling with `n` candidates: the least upper bound of all values. -/
noncomputable def nucleusProfile (a b π ε : ℝ) (n : ℕ) : ℝ := sSup (nucleusValues (Fin n) a b π ε)

private theorem zero_mem_nucleusValues (ha : 0 ≤ a) (hb : 0 ≤ b) (hπ1 : π ≤ 1) {n : ℕ} (hn : 0 < n) :
    (0 : ℝ) ∈ nucleusValues (Fin n) a b π ε := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨N, hN⟩ := exists_isNucleus (p := softmax fun _ : Fin n => (0 : ℝ)) (π := π) (by rwa [sum_softmax])
  exact ⟨_, _, ⟨fun _ => ⟨le_rfl, ha⟩, fun _ => ⟨le_rfl, ha⟩, fun _ => by simpa using hb⟩, N, N, hN, hN, ∅, by simp⟩

/-- For each number of candidates `n ≥ 1` the profile is at most `nucleusDelta b π ε`. -/
theorem nucleusProfile_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hπ : nucleusThreshold b < π) (hπ1 : π ≤ 1) (hε : 0 ≤ ε) {n : ℕ}
    (hn : 0 < n) : nucleusProfile a b π ε n ≤ nucleusDelta b π ε :=
  csSup_le ⟨0, zero_mem_nucleusValues ha hb hπ1 hn⟩ (nucleusDelta_mem_upperBounds hπ hε)

/-- **The large-vocabulary limit.** The worst-case profile with `n` candidates tends to `nucleusDelta b π ε`. -/
theorem tendsto_nucleusProfile (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) (hε : 0 ≤ ε) :
    Tendsto (nucleusProfile a b π ε) atTop (𝓝 (nucleusDelta b π ε)) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [eventually_exists_nucleusValues hb hba hπ hπ1 hε hx] with n ⟨y, hy, hxy⟩
    exact hxy.trans_le (le_csSup ⟨_, nucleusDelta_mem_upperBounds hπ hε⟩ hy)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (nucleusProfile_le (by linarith) hb.le hπ hπ1.le hε hn).trans_lt hx

/-- The least upper bound over all vocabularies `n + 1 ≥ 1`, as an indexed supremum. -/
theorem iSup_nucleusProfile (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) (hε : 0 ≤ ε) :
    ⨆ n : ℕ, nucleusProfile a b π ε (n + 1) = nucleusDelta b π ε := by
  have hle : ∀ n : ℕ, nucleusProfile a b π ε (n + 1) ≤ nucleusDelta b π ε := fun n =>
    nucleusProfile_le (by linarith) hb.le hπ hπ1.le hε n.succ_pos
  refine le_antisymm (ciSup_le hle) ?_
  refine le_of_tendsto ((tendsto_nucleusProfile hb hba hπ hπ1 hε).comp (tendsto_add_atTop_nat 1)) ?_
  exact Eventually.of_forall fun n => le_ciSup (f := fun n => nucleusProfile a b π ε (n + 1))
    ⟨_, by rintro _ ⟨m, rfl⟩; exact hle m⟩ n

/-! ### A very small score sensitivity -/

/-- **The floor with a growing vocabulary.** Fix `a > 0`, `1/2 < π < 1` and `ε ≥ 0`. Take the worst case over all vocabularies
first, and then `b → 0` with `b > 0`. The limit is `(1 - π) / π`, not `0`. -/
theorem tendsto_iSup_nucleusProfile (ha : 0 < a) (hπ : 1 / 2 < π) (hπ1 : π < 1) (hε : 0 ≤ ε) :
    Tendsto (fun b => ⨆ n : ℕ, nucleusProfile a b π ε (n + 1)) (𝓝[>] 0) (𝓝 ((1 - π) / π)) := by
  refine (tendsto_nucleusDelta hπ hπ1.le hε).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_nucleusThreshold_lt hπ),
    nhdsWithin_le_nhds (eventually_lt_nhds (by positivity : (0 : ℝ) < a / 2))] with b hb hth hba
  exact (iSup_nucleusProfile hb (by linarith) hth hπ1 hε).symm

/-- **The floor for each sensitivity.** For each `b > 0` with `2 b ≤ a` and `nucleusThreshold b < π < 1`, each `ε ≥ 0` and all
sufficiently large vocabularies, there are neighbouring scores for which **all** nuclei give a value larger than
`(1 - π) / π`. -/
theorem eventually_floor_lt_nucleus_value (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1)
    (hε : 0 ≤ ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s s' : Fin n → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset (Fin n), ∀ N N' : Finset (Fin n),
      IsNucleus (softmax s) π N → IsNucleus (softmax s') π N' →
        (1 - π) / π < ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i :=
  have hπ0 := pos_of_threshold hπ
  eventually_lt_nucleus_value hb hba hπ hπ1 hε
    ((floor_lt_nucleusPlateau hb hπ0 hπ1).trans_le (nucleusPlateau_le_nucleusDelta hb hπ0 hπ1.le ε))

/-- If each softmax atom in the box is larger than `1 - π`, the only nucleus is the set of all items. -/
theorem isNucleus_eq_univ {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ a)
    (hπ : 1 - π < 1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp a)) {N : Finset ι} (hN : IsNucleus (softmax s) π N) :
    N = univ := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, j ∉ N := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_univ_iff_forall.2 hcon)
  have : Nonempty ι := ⟨j⟩
  have h1 : ∑ i ∈ insert j N, softmax s i ≤ 1 := by
    rw [← sum_softmax s]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (softmax_pos s i).le
  rw [sum_insert hj] at h1
  linarith [hN.2.1, le_softmax_of_box hs j]

/-- **A fixed vocabulary can have no floor.** If `n` and `a` are fixed and `1 - π < 1 / (1 + (n - 1) e^a)`, the kept set is
always the full vocabulary, and the profile tends to `0` as `b → 0`. So some fixed vocabularies have a limit strictly below
`(1 - π) / π`. (Other fixed vocabularies have the limit `(1 - π) / π`; see `exists_nucleus_value_eq_of_card`.) -/
theorem tendsto_nucleusProfile_zero {n : ℕ} (hn : 0 < n) (ha : 0 ≤ a) (hπ1 : π ≤ 1) (hε : 0 ≤ ε)
    (hπ : 1 - π < 1 / (1 + ((n : ℝ) - 1) * Real.exp a)) :
    Tendsto (fun b => nucleusProfile a b π ε n) (𝓝[>] 0) (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hup : ∀ b > 0, nucleusDelta b 1 ε ∈ upperBounds (nucleusValues (Fin n) a b π ε) := by
    rintro b hb _ ⟨s, s', hadj, N, N', hN, hN', S, rfl⟩
    have h1 := isNucleus_eq_univ hadj.1 (by simpa using hπ) hN
    have h2 := isNucleus_eq_univ hadj.2.1 (by simpa using hπ) hN'
    refine trunc_profile_le_nucleusDelta hadj (nucleusThreshold_lt_one b) hε ?_ ?_ S
    · rw [h1, sum_softmax]
    · rw [h2, sum_softmax]
  have hlim := tendsto_nucleusDelta (π := 1) (by norm_num) le_rfl hε
  rw [sub_self, zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact le_csSup ⟨_, hup b hb⟩ (zero_mem_nucleusValues ha (le_of_lt hb) hπ1 hn)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact csSup_le ⟨0, zero_mem_nucleusValues ha (le_of_lt hb) hπ1 hn⟩ (hup b hb)

/-- The example of the referee report: `3` candidates, `a = 1/2`, `π = 0.95`. The limit is `0`, not `1/19`. -/
theorem tendsto_nucleusProfile_three (hε : 0 ≤ ε) :
    Tendsto (fun b => nucleusProfile (1 / 2) b 0.95 ε 3) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nucleusProfile_zero (by norm_num) (by norm_num) (by norm_num) hε ?_
  have h : Real.exp (1 / 2) ≤ 3 :=
    (Real.exp_le_exp.2 (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [lt_div_iff₀ (by positivity)]
  norm_num at h ⊢
  linarith

/-- If the scores are `η > 0` on `K` and `0` outside, `|K| = k`, `k / V ≥ π` and `(k - 1) e^η / V < π`, then `K` is the only
nucleus. -/
private theorem isNucleus_twoScore_eq {η : ℝ} (hη : 0 < η) {K N : Finset ι} (hK : K.Nonempty)
    (h1 : π ≤ (K.card : ℝ) / Fintype.card ι) (h2 : ((K.card : ℝ) - 1) * Real.exp η / Fintype.card ι < π)
    (hN : IsNucleus (softmax (twoScore K η 0)) π N) : N = K := by
  have : Nonempty ι := ⟨hK.choose⟩
  have hV : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∀ i, 0 ≤ twoScore K η 0 i ∧ twoScore K η 0 i ≤ η := fun i => by
    unfold twoScore
    split_ifs <;> constructor <;> linarith
  have hKV : (K.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ K
  have hK1 : (1 : ℝ) ≤ K.card := by exact_mod_cast hK.card_pos
  rcases nucleus_subset_or hN (H := K) fun i hi j hj =>
    softmax_lt_of_lt (by rw [twoScore, twoScore, ite_eq_left hi, ite_eq_right hj]; exact hη) with h | h
  · refine eq_of_subset_of_card_le h (not_lt.1 fun hlt => ?_)
    have h3 : (N.card : ℝ) ≤ (K.card : ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hlt
    have h4 : ∑ i ∈ N, softmax (twoScore K η 0) i ≤ N.card * (Real.exp η / Fintype.card ι) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i _ => softmax_le_atom hs i
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ Real.exp η / Fintype.card ι)
    rw [← mul_div_assoc ((K.card : ℝ) - 1)] at h5
    linarith [hN.2.1]
  · refine (h.antisymm fun j hj => ?_).symm
    by_contra hjK
    have h3 : ∑ i ∈ K, softmax (twoScore K η 0) i ≤ ∑ i ∈ N.erase j, softmax (twoScore K η 0) i :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_erase.2 ⟨fun he => hjK (he ▸ hi), h hi⟩)
        fun i _ _ => (softmax_pos _ i).le
    have hE := Real.one_le_exp hη.le
    have hν0 : 0 < (K.card : ℝ) / Fintype.card ι := by positivity
    have hν1 : (K.card : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hV).2 hKV
    have h4 : (K.card : ℝ) / Fintype.card ι ≤ ∑ i ∈ K, softmax (twoScore K η 0) i := by
      rw [sum_softmax_twoScore, Real.exp_zero, mul_one]
      set ν := (K.card : ℝ) / Fintype.card ι
      have hden : 0 < ν * Real.exp η + (1 - ν) := by nlinarith
      rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg (mul_nonneg hν0.le (by linarith : 0 ≤ 1 - ν)) (by linarith : 0 ≤ Real.exp η - 1)]
    linarith [hN.2.2 j hj]

/-- **A floor for a fixed vocabulary, for every tie rule.** Let `V` be the number of candidates and let `k` be the smallest
number with `k / V ≥ π`. Suppose `V ≤ 2 k`. For **every** `a > 0` and `b > 0` there are neighbouring scores in the box and an
event `S` such that all nuclei `N`, `N'` of the two inputs give the value `(V - k) / k`, for every real `ε`. The scores have two
levels, `0` and a very small `η > 0`. -/
theorem exists_nucleus_value_eq_of_card (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk0 : 0 < k) (hkV : k ≤ Fintype.card ι)
    (hk2 : Fintype.card ι ≤ 2 * k) (h1 : π ≤ (k : ℝ) / Fintype.card ι) (h2 : ((k : ℝ) - 1) / Fintype.card ι < π) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset ι, ∀ N N' : Finset ι,
      IsNucleus (softmax s) π N → IsNucleus (softmax s') π N' → ∀ ε : ℝ,
        ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i =
          ((Fintype.card ι : ℝ) - k) / k := by
  obtain ⟨K, -, hK⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k) (by rwa [card_univ])
  obtain ⟨K', hsub, -, hK'⟩ := exists_subsuperset_card_eq (s := Kᶜ) (t := univ) (n := k) (subset_univ _)
    (by rw [card_compl]; omega) (by rwa [card_univ])
  -- a small score advantage
  obtain ⟨η, hη2, hηa, hηb, hη⟩ : ∃ η : ℝ, ((k : ℝ) - 1) * Real.exp η / Fintype.card ι < π ∧ η < a ∧ η < b ∧ 0 < η := by
    have hcont : ContinuousAt (fun η : ℝ => ((k : ℝ) - 1) * Real.exp η / Fintype.card ι) 0 :=
      ContinuousAt.div_const (by fun_prop) _
    have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), ((k : ℝ) - 1) * Real.exp η / Fintype.card ι < π :=
      hcont.eventually_lt continuousAt_const (by simpa using h2)
    have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ((k : ℝ) - 1) * Real.exp η / Fintype.card ι < π ∧ η < a ∧ η < b :=
      nhdsWithin_le_nhds (h3.and ((eventually_lt_nhds ha).and (eventually_lt_nhds hb)))
    obtain ⟨η, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨η, h5.1, h5.2.1, h5.2.2, h6⟩
  have hbox : ∀ (T : Finset ι) (i : ι), 0 ≤ twoScore T η 0 i ∧ twoScore T η 0 i ≤ η := fun T i => by
    unfold twoScore
    split_ifs <;> constructor <;> linarith
  refine ⟨twoScore K η 0, twoScore K' η 0, ⟨fun i => ⟨(hbox K i).1, (hbox K i).2.trans hηa.le⟩,
    fun i => ⟨(hbox K' i).1, (hbox K' i).2.trans hηa.le⟩, fun i => abs_le.2 ⟨?_, ?_⟩⟩, K'ᶜ, fun N N' hN hN' ε => ?_⟩
  · linarith [(hbox K i).1, (hbox K' i).2]
  · linarith [(hbox K i).2, (hbox K' i).1]
  · have hNK := isNucleus_twoScore_eq hη (card_pos.1 (by omega)) (by rwa [hK]) (by rwa [hK]) hN
    have hNK' := isNucleus_twoScore_eq hη (card_pos.1 (by omega)) (by rwa [hK']) (by rwa [hK']) hN'
    have hS : K'ᶜ ⊆ K := fun i hi => by
      by_contra hiK
      exact mem_compl.1 hi (hsub (mem_compl.2 hiK))
    have hatom : ∀ i ∈ K, softmax (twoScore K η 0) i = Real.exp η / ∑ j, Real.exp (twoScore K η 0 j) :=
      fun i hi => by rw [softmax, twoScore, ite_eq_left hi]
    have : Nonempty ι := ⟨(card_pos.1 (by omega : 0 < K.card)).choose⟩
    have hZ : 0 < ∑ j, Real.exp (twoScore K η 0 j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [hNK, hNK', sum_truncLaw_eq, sum_truncLaw_eq, inter_eq_left.2 hS, inter_comm, inter_compl, sum_empty, zero_div,
      mul_zero, sub_zero, sum_congr rfl fun i hi => hatom i (hS hi), sum_congr rfl hatom, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_compl, hK, hK', Nat.cast_sub hkV]
    have := Real.exp_pos η
    field_simp

/-- **Example.** `50257` candidates and `π = 0.95`: for every `a > 0` and `b > 0` (however small) there are neighbouring scores for
which all nuclei give a value larger than `0.0526`, for every real `ε`. The exact value is `2512 / 47745`. -/
theorem exists_nucleus_value_50257 (ha : 0 < a) (hb : 0 < b) :
    ∃ s s' : Fin 50257 → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset (Fin 50257), ∀ N N' : Finset (Fin 50257),
      IsNucleus (softmax s) 0.95 N → IsNucleus (softmax s') 0.95 N' → ∀ ε : ℝ,
        0.0526 < ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i := by
  obtain ⟨s, s', hadj, S, hS⟩ := exists_nucleus_value_eq_of_card (ι := Fin 50257) (π := 0.95) (k := 47745) ha hb
    (by norm_num) (by rw [Fintype.card_fin]; norm_num) (by rw [Fintype.card_fin]; norm_num)
    (by rw [Fintype.card_fin]; norm_num) (by rw [Fintype.card_fin]; norm_num)
  refine ⟨s, s', hadj, S, fun N N' hN hN' ε => ?_⟩
  rw [hS N N' hN hN' ε, Fintype.card_fin]
  norm_num

/-! ### Numbers -/

/-- The size of the floor: `1/9` for `π = 0.9` and `1/19` for `π = 0.95`. -/
theorem nucleus_floor_values : (1 - 0.9 : ℝ) / 0.9 = 1 / 9 ∧ (1 - 0.95 : ℝ) / 0.95 = 1 / 19 := by
  constructor <;> norm_num

/-- For `π = 0.9` the worst-case profile over all vocabularies tends to `1/9` as `b → 0`. -/
theorem tendsto_iSup_nucleusProfile_nine_tenths (ha : 0 < a) (hε : 0 ≤ ε) :
    Tendsto (fun b => ⨆ n : ℕ, nucleusProfile a b 0.9 ε (n + 1)) (𝓝[>] 0) (𝓝 (1 / 9)) := by
  rw [← nucleus_floor_values.1]
  exact tendsto_iSup_nucleusProfile ha (by norm_num) (by norm_num) hε

/-- For `π = 0.95` the worst-case profile over all vocabularies tends to `1/19` as `b → 0`. -/
theorem tendsto_iSup_nucleusProfile_nineteen_twentieths (ha : 0 < a) (hε : 0 ≤ ε) :
    Tendsto (fun b => ⨆ n : ℕ, nucleusProfile a b 0.95 ε (n + 1)) (𝓝[>] 0) (𝓝 (1 / 19)) := by
  rw [← nucleus_floor_values.2]
  exact tendsto_iSup_nucleusProfile ha (by norm_num) (by norm_num) hε

end Sharp

end DPLean
