import DPLean.Selection.MinP

/-!
# Min-p truncation of softmax sampling: the complete worst-case `(ε, δ)` profile

## The setting

The setting is that of `DPLean.Selection.MinP`. The scaled scores of `V` candidates are in the box `[0, a]`. Neighbouring score
vectors differ by at most `b` in each coordinate (`BoxAdj a b s s'`). Min-p sampling keeps the token `i` if and only if
`s i ≥ max_j s j - m` (`minPSet s m`, `m = log (1 / p_min)`), and samples from softmax on the kept set. `truncValues` is the set of
all values `P(S) - e^ε Q(S)`, for all neighbouring pairs and all events. Its least upper bound is the worst-case profile `δ(ε)`.

Let `V ≥ 2` and `0 < p_min ≤ 1`, so `m ≥ 0`. In the regime `0 < b ≤ m < a`, `MinP.lean` gives `δ(ε)` for `ε ≥ boxEps V a b`, and this file
gives it for all `ε ≥ 0`. (The other regimes: for `0 ≤ m < min a b`, `minP_isGreatest_one` gives `δ(ε) = 1` for each real `ε`. For
`m ≥ a` each token is kept and the law is plain softmax; this file says nothing about its profile below `boxEps`.)

## The results

Let `w = e^(2 b - m)` (`minPWeight`), `d = (V - 2) w`, and for a level `t` in `[w, e^b]`

* `P_t = (t + d) / (1 + t + d)` (`minPHigh`), `Q_t = t / (e^(2 b) + t)` (`minPLow`),
* `P_t - e^ε Q_t` (the forward objective `minPFwd`), `1 - Q_t - e^ε (1 - P_t)` (the reverse objective `minPRev`).

The closed form `minPProfile V m b ε` is the largest one of the lost-mass value `minPDelta V m b = (V - 1) w / (1 + (V - 1) w)`, the
largest forward value and the largest reverse value. Each of the two scalar maxima needs at most three evaluations: the two end
points, and the stationary candidate if it is in the interval. A stationary point need not exist; for `K = 1` (see `minPStat`) the two end
points are sufficient (`minPFwdMax`, `minPRevMax`; proofs: `minPFwd_le_max`, `minPRev_le_max`, `exists_minPFwd_eq_max`,
`exists_minPRev_eq_max`). The closed form does not depend on `a`.

* `truncValues_minP_le`: **the upper bound**, for each `V ≥ 2`, each `a`, all neighbouring pairs, all events, `b ≤ m`, `ε ≥ 0`.
  `truncValues_minP_cases` is the detailed form.
* `minP_profile_isLUB`: **the exact value**. For `V ≥ 2`, `0 < b ≤ m < a` and `ε ≥ 0`, the closed form is the least upper bound.
* `minP_profile_isGreatest_iff`: **attainment**. The value is attained if and only if `V = 2` and one of the two scalar maxima is at
  least `minPDelta`. For `V ≥ 3` no pair and no event attains it (`truncValues_minP_lt`), so it is a supremum, not a maximum.
* `minPProfile_eq_minPDelta`: for each `a > m` and `ε ≥ boxEps V a b`, the closed form is `minPDelta V m b`, the value of `MinP.lean`.
* `minPProfile_antitone`, `abs_minPProfile_sub_le`, `continuous_minPProfile`: the closed form does not increase with `ε`, it changes
  by at most the change of `e^ε`, and it is continuous.

Numerical values of the closed form (rounded; not theorems of this file): for `V = 3`, `m = 4`, `b = 1` it is `0.4721` at
`ε = 0`, `0.3430` at `ε = 1/2` and `0.2201` at `ε = 1`, and `minPDelta` is `0.2130`. For `V = 3`, `m = 3/2`, `b = 1` it is `0.7673`,
equal to `minPDelta`, at these three levels.

## The proof

*Upper bound.* Scale the second weights such that `x_i ≤ y_i ≤ e^(2 b) x_i`. If the event has no common item, or contains all common
items, the lost-mass bound of `MinP.lean` applies. If not, let `B` be the first weight of the common items outside the event, `A` the
second weight of the common items in the event, and `t = A / B`. For `t ≤ e^b`, the largest second weight is at most `e^(2 b) B`. So
each lost item has a first weight less than `w B`, and each gained item a second weight less than `w B max(t, 1, w)`. One can then
move the gained items to the lost items: some `v ≤ t` satisfies `P(S) ≤ P_v` and `Q(S) ≥ Q_v` (`weights_core`). For `v < w`, `P_v` is
less than the lost-mass value. For `t > e^b`, exchange the two inputs and take the complement of the event.

*Lower bound.* The lost-mass value comes from `MinP.lean`. For each `t` in the interval, `exists_minP_two_common` gives one pair with
two common items; the other `V - 2` items are lost and are just below the cut (distance `η`). Then `η` goes to `0`. For `V = 2`
there are no other items, and the value is exact for a positive `η`.

*Three evaluations.* The derivative of each objective is zero only where an equation that is affine in `t` holds. If the coefficient of
`t` in this equation is zero (`K = 1`), the objective is monotone or constant.

## Limits

* One token only, and the pure worst case over the score box. This is not a statement about typical model outputs.
* The formula needs `b > 0`, `b ≤ m` and `m < a`. The upper bound does not need `m < a`, but it is then not claimed to be exact.

## Earlier work

Min-p sampling is defined in arXiv 2407.01082, Section 3. We did not find a source with this profile. The closest sources are the
large-`ε` case in `DPLean.Selection.MinP`, the separation of common and exceptional outcomes in Durfee and Rogers, arXiv 1905.04273
(Lemmas 5.6 and 5.7), and the analysis of bounded-range mechanisms, which include plain softmax, in arXiv 1909.13830.
-/

open Finset

namespace DPLean

/-! ### The closed form -/

/-- The bound `w = e^(2 b - m)` for the relative weight of one lost item. -/
noncomputable def minPWeight (m b : ℝ) : ℝ := Real.exp (2 * b - m)

/-- The probability `P_t = (t + d) / (1 + t + d)` with `d = (V - 2) e^(2 b - m)`: the limit mass of the event under the input that
keeps all items. The event has one common item of relative weight `t` and `V - 2` lost items. -/
noncomputable def minPHigh (V : ℕ) (m b t : ℝ) : ℝ :=
  (t + ((V : ℝ) - 2) * minPWeight m b) / (1 + t + ((V : ℝ) - 2) * minPWeight m b)

/-- The probability `Q_t = t / (e^(2 b) + t)` of the same event under the input that keeps the two common items only. -/
noncomputable def minPLow (b t : ℝ) : ℝ := t / (Real.exp (2 * b) + t)

/-- The forward objective `P_t - e^ε Q_t`. -/
noncomputable def minPFwd (V : ℕ) (m b ε t : ℝ) : ℝ := minPHigh V m b t - Real.exp ε * minPLow b t

/-- The reverse objective `1 - Q_t - e^ε (1 - P_t)`. -/
noncomputable def minPRev (V : ℕ) (m b ε t : ℝ) : ℝ := 1 - minPLow b t - Real.exp ε * (1 - minPHigh V m b t)

/-- The stationary candidate `(e^(2 b) - K (1 + d)) / (K - 1)`, moved to the nearest point of the interval `[e^(2 b - m), e^b]`. For
`K = 1` Lean gives the quotient the value `0`, so the result is an end point of the interval. -/
noncomputable def minPStat (V : ℕ) (m b K : ℝ) : ℝ :=
  max (minPWeight m b)
    (min (Real.exp b) ((Real.exp (2 * b) - K * (1 + ((V : ℝ) - 2) * minPWeight m b)) / (K - 1)))

/-- The largest forward value: the two end points and the stationary candidate for `K = e^(b + ε / 2)`. -/
noncomputable def minPFwdMax (V : ℕ) (m b ε : ℝ) : ℝ :=
  max (minPFwd V m b ε (minPWeight m b))
    (max (minPFwd V m b ε (Real.exp b)) (minPFwd V m b ε (minPStat V m b (Real.exp (b + ε / 2)))))

/-- The largest reverse value: the two end points and the stationary candidate for `K = e^(b - ε / 2)`. -/
noncomputable def minPRevMax (V : ℕ) (m b ε : ℝ) : ℝ :=
  max (minPRev V m b ε (minPWeight m b))
    (max (minPRev V m b ε (Real.exp b)) (minPRev V m b ε (minPStat V m b (Real.exp (b - ε / 2)))))

/-- **The closed form** of the worst-case profile of min-p sampling for `0 < b ≤ m < a` and `ε ≥ 0`: the larger one of the lost-mass
value `minPDelta` and of the two scalar maxima. It is a maximum of seven explicit numbers. It does not depend on `a`. -/
noncomputable def minPProfile (V : ℕ) (m b ε : ℝ) : ℝ :=
  max (minPDelta V m b) (max (minPFwdMax V m b ε) (minPRevMax V m b ε))

theorem minPWeight_pos (m b : ℝ) : 0 < minPWeight m b := Real.exp_pos _

theorem minPWeight_le {m b : ℝ} (hbm : b ≤ m) : minPWeight m b ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)

private theorem lostTerm_nonneg {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) : 0 ≤ ((V : ℝ) - 2) * minPWeight m b :=
  mul_nonneg (sub_nonneg.2 (by exact_mod_cast hV)) (minPWeight_pos m b).le

/-! ### The scalar maxima need three evaluations -/

/-- The function `K² / (R + t) - 1 / (D + t)` on `[w, E]` has its largest value at an end point or at the stationary point. -/
private theorem scalar_le {R D K w E : ℝ} (hR : 0 < R) (hD : 0 < D) (hw : 0 < w) (hK : 0 < K) {t : ℝ}
    (ht : t ∈ Set.Icc w E) {g : ℝ → ℝ} (hg : g = fun t => K ^ 2 / (R + t) - 1 / (D + t)) :
    g t ≤ max (g w) (max (g E) (g (max w (min E ((R - K * D) / (K - 1)))))) := by
  have hpos : ∀ u ∈ Set.Icc w E, 0 < R + u ∧ 0 < D + u := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.1]⟩
  have hc : ContinuousOn g (Set.Icc w E) := by
    rw [hg]
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.div (by fun_prop) fun u hu => (hpos u hu).1.ne'
    · exact continuousOn_const.div (by fun_prop) fun u hu => (hpos u hu).2.ne'
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hc
  have htu : g t ≤ g u := hmax ht
  rcases hu.1.eq_or_lt with h1 | h1
  · exact le_max_of_le_left (h1 ▸ htu)
  rcases hu.2.eq_or_lt with h2 | h2
  · exact le_max_of_le_right (le_max_of_le_left (h2 ▸ htu))
  obtain ⟨p1, p2⟩ := hpos u hu
  have hloc : IsLocalMax g u := hmax.isLocalMax (Icc_mem_nhds h1 h2)
  have hder : HasDerivAt g (-K ^ 2 / (R + u) ^ 2 + 1 / (D + u) ^ 2) u := by
    have d1 : HasDerivAt (fun t => R + t) 1 u := (hasDerivAt_id u).const_add R
    have d2 : HasDerivAt (fun t => D + t) 1 u := (hasDerivAt_id u).const_add D
    have := ((hasDerivAt_const u (K ^ 2)).div d1 p1.ne').sub ((hasDerivAt_const u (1 : ℝ)).div d2 p2.ne')
    rw [hg]
    convert this using 1
    ring
  have h0 := hloc.hasDerivAt_eq_zero hder
  have hst : R + u = K * (D + u) := by
    have h3 : (R + u) ^ 2 = (K * (D + u)) ^ 2 := by
      field_simp at h0
      linarith
    exact (pow_left_inj₀ p1.le (by positivity) two_ne_zero).1 h3
  by_cases hK1 : K = 1
  · have hRD : R = D := by rw [hK1] at hst; linarith
    have h4 : ∀ v, g v = 0 := fun v => by rw [hg, hK1, hRD]; simp
    exact le_max_of_le_left (by rw [h4, h4])
  · have h5 : (R - K * D) / (K - 1) = u := by
      rw [div_eq_iff (sub_ne_zero.2 hK1)]
      linarith
    rw [h5, min_eq_right hu.2, max_eq_right hu.1]
    exact le_max_of_le_right (le_max_of_le_right htu)

private theorem one_sub_minPHigh {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) {t : ℝ} (ht : 0 < t) :
    1 - minPHigh V m b t = 1 / ((1 + ((V : ℝ) - 2) * minPWeight m b) + t) := by
  have := lostTerm_nonneg hV m b
  rw [minPHigh, one_sub_div (by linarith), show 1 + t + ((V : ℝ) - 2) * minPWeight m b =
    (1 + ((V : ℝ) - 2) * minPWeight m b) + t by ring]
  congr 1
  ring

private theorem one_sub_minPLow (b : ℝ) {t : ℝ} (ht : 0 < t) :
    1 - minPLow b t = Real.exp (2 * b) / (Real.exp (2 * b) + t) := by
  rw [minPLow, one_sub_div (by positivity)]
  congr 1
  ring

private theorem max_affine {c k x y z : ℝ} (hc : 0 ≤ c) : k + c * max x (max y z) =
    max (k + c * x) (max (k + c * y) (k + c * z)) := by
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, max_add_add_left, max_add_add_left]

private theorem minPStat_pos (V : ℕ) (m b K : ℝ) : 0 < minPStat V m b K :=
  (minPWeight_pos m b).trans_le (le_max_left _ _)

theorem minPStat_mem {m b : ℝ} (hbm : b ≤ m) (V : ℕ) (K : ℝ) :
    minPStat V m b K ∈ Set.Icc (minPWeight m b) (Real.exp b) :=
  ⟨le_max_left _ _, max_le (minPWeight_le hbm) (min_le_left _ _)⟩

/-- `minPFwdMax` is the largest forward value on the interval: upper bound. -/
theorem minPFwd_le_max {V : ℕ} (hV : 2 ≤ V) (m b ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (minPWeight m b) (Real.exp b)) :
    minPFwd V m b ε t ≤ minPFwdMax V m b ε := by
  have hw := minPWeight_pos m b
  have hd := lostTerm_nonneg hV m b
  have h := scalar_le (Real.exp_pos (2 * b)) (show 0 < 1 + ((V : ℝ) - 2) * minPWeight m b by linarith) hw
    (Real.exp_pos (b + ε / 2)) ht rfl
  have key : ∀ u : ℝ, 0 < u → minPFwd V m b ε u = (1 - Real.exp ε) + 1 * (Real.exp (b + ε / 2) ^ 2 /
      (Real.exp (2 * b) + u) - 1 / ((1 + ((V : ℝ) - 2) * minPWeight m b) + u)) := by
    intro u hu
    have e : Real.exp (b + ε / 2) ^ 2 = Real.exp ε * Real.exp (2 * b) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h1 := one_sub_minPHigh hV m b hu
    have h2 := one_sub_minPLow b hu
    rw [← h1, e, mul_div_assoc, ← h2, minPFwd]
    ring
  rw [minPFwdMax, key _ (hw.trans_le ht.1), key _ hw, key _ (Real.exp_pos b), key _ (minPStat_pos _ _ _ _),
    ← max_affine zero_le_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h zero_le_one) _

/-- `minPRevMax` is the largest reverse value on the interval: upper bound. -/
theorem minPRev_le_max {V : ℕ} (hV : 2 ≤ V) (m b ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (minPWeight m b) (Real.exp b)) :
    minPRev V m b ε t ≤ minPRevMax V m b ε := by
  have hw := minPWeight_pos m b
  have hd := lostTerm_nonneg hV m b
  have h := scalar_le (Real.exp_pos (2 * b)) (show 0 < 1 + ((V : ℝ) - 2) * minPWeight m b by linarith) hw
    (Real.exp_pos (b - ε / 2)) ht rfl
  have key : ∀ u : ℝ, 0 < u → minPRev V m b ε u = 0 + Real.exp ε * (Real.exp (b - ε / 2) ^ 2 /
      (Real.exp (2 * b) + u) - 1 / ((1 + ((V : ℝ) - 2) * minPWeight m b) + u)) := by
    intro u hu
    have e : Real.exp ε * Real.exp (b - ε / 2) ^ 2 = Real.exp (2 * b) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [minPRev, one_sub_minPHigh hV m b hu, one_sub_minPLow b hu, ← e]
    ring
  rw [minPRevMax, key _ (hw.trans_le ht.1), key _ hw, key _ (Real.exp_pos b), key _ (minPStat_pos _ _ _ _),
    ← max_affine (Real.exp_pos ε).le]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (Real.exp_pos ε).le) _

/-- The maximum `minPFwdMax` is a value of the forward objective on the interval. -/
theorem exists_minPFwd_eq_max {m b : ℝ} (hbm : b ≤ m) (V : ℕ) (ε : ℝ) :
    ∃ t ∈ Set.Icc (minPWeight m b) (Real.exp b), minPFwd V m b ε t = minPFwdMax V m b ε := by
  have h := minPWeight_le hbm
  unfold minPFwdMax
  rcases max_choice (minPFwd V m b ε (minPWeight m b)) (max (minPFwd V m b ε (Real.exp b))
    (minPFwd V m b ε (minPStat V m b (Real.exp (b + ε / 2))))) with h1 | h1 <;> rw [h1]
  · exact ⟨_, ⟨le_rfl, h⟩, rfl⟩
  · rcases max_choice (minPFwd V m b ε (Real.exp b))
      (minPFwd V m b ε (minPStat V m b (Real.exp (b + ε / 2)))) with h2 | h2 <;> rw [h2]
    · exact ⟨_, ⟨h, le_rfl⟩, rfl⟩
    · exact ⟨_, minPStat_mem hbm V _, rfl⟩

/-- The maximum `minPRevMax` is a value of the reverse objective on the interval. -/
theorem exists_minPRev_eq_max {m b : ℝ} (hbm : b ≤ m) (V : ℕ) (ε : ℝ) :
    ∃ t ∈ Set.Icc (minPWeight m b) (Real.exp b), minPRev V m b ε t = minPRevMax V m b ε := by
  have h := minPWeight_le hbm
  unfold minPRevMax
  rcases max_choice (minPRev V m b ε (minPWeight m b)) (max (minPRev V m b ε (Real.exp b))
    (minPRev V m b ε (minPStat V m b (Real.exp (b - ε / 2))))) with h1 | h1 <;> rw [h1]
  · exact ⟨_, ⟨le_rfl, h⟩, rfl⟩
  · rcases max_choice (minPRev V m b ε (Real.exp b))
      (minPRev V m b ε (minPStat V m b (Real.exp (b - ε / 2)))) with h2 | h2 <;> rw [h2]
    · exact ⟨_, ⟨h, le_rfl⟩, rfl⟩
    · exact ⟨_, minPStat_mem hbm V _, rfl⟩

/-- The closed form is the least number that is at least `minPDelta` and at least both objectives on the whole interval. -/
theorem minPProfile_le_iff {V : ℕ} (hV : 2 ≤ V) {m b : ℝ} (hbm : b ≤ m) (ε u : ℝ) :
    minPProfile V m b ε ≤ u ↔ minPDelta V m b ≤ u ∧
      ∀ t ∈ Set.Icc (minPWeight m b) (Real.exp b), minPFwd V m b ε t ≤ u ∧ minPRev V m b ε t ≤ u := by
  rw [minPProfile, max_le_iff, max_le_iff]
  refine and_congr_right fun _ => ⟨fun h t ht => ⟨(minPFwd_le_max hV m b ε ht).trans h.1,
    (minPRev_le_max hV m b ε ht).trans h.2⟩, fun h => ?_⟩
  obtain ⟨t, ht, e⟩ := exists_minPFwd_eq_max hbm V ε
  obtain ⟨r, hr, e'⟩ := exists_minPRev_eq_max hbm V ε
  exact ⟨e ▸ (h t ht).1, e' ▸ (h r hr).2⟩

/-! ### Monotonicity and continuity in `ε` -/

private theorem minPLow_mem (b : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ minPLow b t ∧ minPLow b t ≤ 1 := by
  have := Real.exp_pos (2 * b)
  exact ⟨by unfold minPLow; positivity, by rw [minPLow, div_le_one (by positivity)]; linarith⟩

private theorem minPHigh_mem {V : ℕ} (hV : 2 ≤ V) (m b : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 - minPHigh V m b t ∧ 1 - minPHigh V m b t ≤ 1 := by
  have := lostTerm_nonneg hV m b
  rw [one_sub_minPHigh hV m b ht]
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

/-- The closed form does not increase with `ε`. -/
theorem minPProfile_antitone {V : ℕ} (hV : 2 ≤ V) {m b : ℝ} (hbm : b ≤ m) : Antitone (minPProfile V m b) := by
  intro ε ε' h
  obtain ⟨h0, h1⟩ := (minPProfile_le_iff hV hbm ε _).1 le_rfl
  refine (minPProfile_le_iff hV hbm ε' _).2 ⟨h0, fun t ht => ?_⟩
  have ht0 := (minPWeight_pos m b).trans_le ht.1
  have he := Real.exp_le_exp.2 h
  obtain ⟨h2, h3⟩ := h1 t ht
  unfold minPFwd at h2 ⊢
  unfold minPRev at h3 ⊢
  exact ⟨by linarith [mul_le_mul_of_nonneg_right he (minPLow_mem b ht0).1],
    by linarith [mul_le_mul_of_nonneg_right he (minPHigh_mem hV m b ht0).1]⟩

/-- The closed form changes by at most the change of `e^ε`. -/
theorem abs_minPProfile_sub_le {V : ℕ} (hV : 2 ≤ V) {m b : ℝ} (hbm : b ≤ m) (ε ε' : ℝ) :
    |minPProfile V m b ε - minPProfile V m b ε'| ≤ |Real.exp ε - Real.exp ε'| := by
  have key : ∀ x y : ℝ, minPProfile V m b x ≤ minPProfile V m b y + |Real.exp x - Real.exp y| := by
    intro x y
    obtain ⟨h0, h1⟩ := (minPProfile_le_iff hV hbm y _).1 le_rfl
    refine (minPProfile_le_iff hV hbm x _).2 ⟨by linarith [abs_nonneg (Real.exp x - Real.exp y)], fun t ht => ?_⟩
    have ht0 := (minPWeight_pos m b).trans_le ht.1
    have hq : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (Real.exp y - Real.exp x) * q ≤ |Real.exp x - Real.exp y| := by
      intro q q0 q1
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) q0).trans (mul_le_of_le_one_right (abs_nonneg _) q1)
    obtain ⟨h2, h3⟩ := h1 t ht
    unfold minPFwd at h2 ⊢
    unfold minPRev at h3 ⊢
    exact ⟨by linarith [hq _ (minPLow_mem b ht0).1 (minPLow_mem b ht0).2],
      by linarith [hq _ (minPHigh_mem hV m b ht0).1 (minPHigh_mem hV m b ht0).2]⟩
  rw [abs_sub_le_iff]
  exact ⟨by linarith [key ε ε'], by rw [abs_sub_comm]; linarith [key ε' ε]⟩

/-- The closed form is continuous in `ε`. -/
theorem continuous_minPProfile {V : ℕ} (hV : 2 ≤ V) {m b : ℝ} (hbm : b ≤ m) : Continuous (minPProfile V m b) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Filter.Tendsto (fun y => |Real.exp y - Real.exp x|) (nhds x) (nhds 0) := by
    have hc : Continuous fun y => |Real.exp y - Real.exp x| := by fun_prop
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact abs_minPProfile_sub_le hV hbm y x) h

/-! ### The upper bound for one pair, with general weights -/

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The main step. The first input has the weights `x`, the second has the weights `y`, scaled such that `x ≤ y ≤ E² x`. Let `B` be
the first weight of the common items outside the event and `A` the second weight of the common items in the event. If `A ≤ E B`,
then one number `v` bounds both probabilities, or the first probability is less than the lost-mass value. -/
private theorem weights_core {x y : ι → ℝ} {E p : ℝ} (hE : 1 ≤ E) (hp : 0 < p) (hEp : E * p ≤ 1) (hx : ∀ i, 0 < x i)
    (hxy : ∀ i, x i ≤ y i) (hyx : ∀ i, y i ≤ E ^ 2 * x i) {N N' : Finset ι} (hN : ∀ i, i ∈ N ↔ ∀ j, p * x j ≤ x i)
    (hN' : ∀ i, i ∈ N' ↔ ∀ j, p * y j ≤ y i) (S : Finset ι) (h1 : ((N ∩ N') ∩ S).Nonempty) (h0 : ((N ∩ N') \ S).Nonempty)
    (ht : ∑ i ∈ (N ∩ N') ∩ S, y i ≤ E * ∑ i ∈ (N ∩ N') \ S, x i) :
    ∃ v, 0 < v ∧ v ≤ E ∧
      ∑ i ∈ S ∩ N, x i ≤ (v + ((Fintype.card ι : ℝ) - 2) * (E ^ 2 * p)) * ∑ i ∈ N \ S, x i ∧
      v * ∑ i ∈ N' \ S, y i ≤ E ^ 2 * ∑ i ∈ S ∩ N', y i ∧
      (3 ≤ Fintype.card ι →
        ∑ i ∈ S ∩ N, x i < (v + ((Fintype.card ι : ℝ) - 2) * (E ^ 2 * p)) * ∑ i ∈ N \ S, x i ∨
        v * ∑ i ∈ N' \ S, y i < E ^ 2 * ∑ i ∈ S ∩ N', y i) := by
  have hy : ∀ i, 0 < y i := fun i => (hx i).trans_le (hxy i)
  have hE0 : 0 < E := by linarith
  have hp1 : p ≤ 1 := by nlinarith
  have hne : Nonempty ι := ⟨h1.choose⟩
  -- the four parts
  have cA : ∀ i ∈ (N ∩ N') ∩ S, y i ≤ ∑ i ∈ (N ∩ N') ∩ S, y i := fun i hi =>
    single_le_sum (f := y) (fun j _ => (hy j).le) hi
  have cB : ∀ i ∈ (N ∩ N') \ S, x i ≤ ∑ i ∈ (N ∩ N') \ S, x i := fun i hi =>
    single_le_sum (f := x) (fun j _ => (hx j).le) hi
  have hA : 0 < ∑ i ∈ (N ∩ N') ∩ S, y i := sum_pos (fun i _ => hy i) h1
  have hB : 0 < ∑ i ∈ (N ∩ N') \ S, x i := sum_pos (fun i _ => hx i) h0
  have hAx : ∑ i ∈ (N ∩ N') ∩ S, x i ≤ ∑ i ∈ (N ∩ N') ∩ S, y i := sum_le_sum fun i _ => hxy i
  have hBy : ∑ i ∈ (N ∩ N') \ S, y i ≤ E ^ 2 * ∑ i ∈ (N ∩ N') \ S, x i := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hyx i
  have hnum : ∑ i ∈ S ∩ N, x i ≤ ∑ i ∈ (N ∩ N') ∩ S, x i + ∑ i ∈ N \ N', x i := by
    rw [← sum_union (disjoint_left.2 fun i hi hi' => by simp only [mem_inter, mem_sdiff] at hi hi'; tauto)]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_inter, mem_union, mem_sdiff] at hi ⊢; tauto)
      fun i _ _ => (hx i).le
  have hrest : ∑ i ∈ (N ∩ N') \ S, x i ≤ ∑ i ∈ N \ S, x i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_inter, mem_sdiff] at hi ⊢; tauto) fun i _ _ => (hx i).le
  have hnum' : ∑ i ∈ (N ∩ N') ∩ S, y i ≤ ∑ i ∈ S ∩ N', y i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_inter] at hi ⊢; tauto) fun i _ _ => (hy i).le
  have hrest' : ∑ i ∈ N' \ S, y i ≤ ∑ i ∈ (N ∩ N') \ S, y i + ∑ i ∈ N' \ N, y i := by
    rw [← sum_union (disjoint_left.2 fun i hi hi' => by simp only [mem_inter, mem_sdiff] at hi hi'; tauto)]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [mem_inter, mem_union, mem_sdiff] at hi ⊢; tauto)
      fun i _ _ => (hy i).le
  -- the number of lost and gained items
  have hcard : ((N \ N').card : ℝ) + (N' \ N).card ≤ (Fintype.card ι : ℝ) - 2 := by
    have c1 := card_sdiff_add_card_inter N N'
    have c2 := card_sdiff_add_card N' N
    have c3 := card_le_univ (N' ∪ N)
    have c4 := card_sdiff_add_card_inter (N ∩ N') S
    have c5 := h1.card_pos
    have c6 := h0.card_pos
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : (N \ N').card + (N' \ N).card + 2 ≤ Fintype.card ι)
  set A := ∑ i ∈ (N ∩ N') ∩ S, y i
  set B := ∑ i ∈ (N ∩ N') \ S, x i
  obtain ⟨ix, hix⟩ := Finite.exists_max x
  obtain ⟨iy, hiy⟩ := Finite.exists_max y
  have hixN : ix ∈ N := (hN ix).2 fun j => (mul_le_of_le_one_left (hx j).le hp1).trans (hix j)
  have hiyN : iy ∈ N' := (hN' iy).2 fun j => (mul_le_of_le_one_left (hy j).le hp1).trans (hiy j)
  -- cut inequalities
  have hlost : ∀ i ∉ N', y i < p * y iy := by
    intro i hi
    by_contra hcon
    exact hi ((hN' i).2 fun j => (mul_le_mul_of_nonneg_left (hiy j) hp.le).trans (not_lt.1 hcon))
  have hgain : ∀ i ∉ N, y i < E ^ 2 * p * x ix := by
    intro i hi
    have : x i < p * x ix := by
      by_contra hcon
      exact hi ((hN i).2 fun j => (mul_le_mul_of_nonneg_left (hix j) hp.le).trans (not_lt.1 hcon))
    calc y i ≤ E ^ 2 * x i := hyx i
      _ < E ^ 2 * (p * x ix) := by gcongr
      _ = _ := by ring
  -- the largest first weight
  have hX : x ix ≤ A ∨ x ix ≤ B ∨ x ix ≤ p * y iy := by
    by_cases hc : ix ∈ N'
    · by_cases hs : ix ∈ S
      · exact Or.inl ((hxy ix).trans (cA ix (mem_inter.2 ⟨mem_inter.2 ⟨hixN, hc⟩, hs⟩)))
      · exact Or.inr (Or.inl (cB ix (mem_sdiff.2 ⟨mem_inter.2 ⟨hixN, hc⟩, hs⟩)))
    · exact Or.inr (Or.inr ((hxy ix).trans (hlost ix hc).le))
  have hEE : E ≤ E ^ 2 := by nlinarith
  have hw0 : 0 < E ^ 2 * p := by positivity
  have hwE : E ^ 2 * p ≤ E := by nlinarith
  -- the largest second weight is at most `E² B`
  have hY : y iy ≤ E ^ 2 * B := by
    by_contra hcon
    rw [not_le] at hcon
    have hEB : E * B ≤ E ^ 2 * B := mul_le_mul_of_nonneg_right hEE hB.le
    have hiyn : iy ∉ N := by
      intro hc
      by_cases hs : iy ∈ S
      · linarith [cA iy (mem_inter.2 ⟨mem_inter.2 ⟨hc, hiyN⟩, hs⟩)]
      · have := cB iy (mem_sdiff.2 ⟨mem_inter.2 ⟨hc, hiyN⟩, hs⟩)
        linarith [hyx iy, mul_le_mul_of_nonneg_left this (sq_nonneg E)]
    have h3 := hgain iy hiyn
    rcases hX with h | h | h
    · have e1 := mul_le_mul_of_nonneg_left (h.trans ht) hw0.le
      have e2 : E ^ 2 * p * (E * B) ≤ E ^ 2 * B := by
        have := mul_le_mul_of_nonneg_left hEp (show 0 ≤ E ^ 2 * B by positivity)
        linarith
      linarith
    · have e1 := mul_le_mul_of_nonneg_left h hw0.le
      have e2 := mul_le_mul_of_nonneg_right hwE hB.le
      linarith
    · have e1 := mul_le_mul_of_nonneg_left h hw0.le
      have e2 : (E * p) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hEp
      have e3 := mul_le_mul_of_nonneg_right e2 (hy iy).le
      linarith
  have hlost' : ∀ i ∈ N \ N', x i < E ^ 2 * p * B := by
    intro i hi
    have := hlost i (mem_sdiff.1 hi).2
    linarith [hxy i, mul_le_mul_of_nonneg_left hY hp.le]
  -- the ratio `t` and the factor `M`
  obtain ⟨t, htdef⟩ : ∃ t, t = A / B := ⟨_, rfl⟩
  have hAt : A = t * B := by rw [htdef, div_mul_cancel₀ _ hB.ne']
  have ht0 : 0 < t := htdef ▸ div_pos hA hB
  have htE : t ≤ E := by
    rw [hAt] at ht
    exact le_of_mul_le_mul_right ht hB
  obtain ⟨M, hMdef⟩ : ∃ M, M = max t (max 1 (E ^ 2 * p)) := ⟨_, rfl⟩
  have hM1 : t ≤ M := hMdef ▸ le_max_left _ _
  have hM2 : 1 ≤ M := hMdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : E ^ 2 * p ≤ M := hMdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hME : M ≤ E := hMdef ▸ max_le htE (max_le hE hwE)
  have hXM : x ix ≤ M * B := by
    rcases hX with h | h | h
    · rw [hAt] at h
      exact h.trans (mul_le_mul_of_nonneg_right hM1 hB.le)
    · linarith [mul_le_mul_of_nonneg_right hM2 hB.le]
    · linarith [mul_le_mul_of_nonneg_left hY hp.le, mul_le_mul_of_nonneg_right hM3 hB.le]
  have hgain' : ∀ i ∈ N' \ N, y i < E ^ 2 * p * M * B := by
    intro i hi
    have := hgain i (mem_sdiff.1 hi).2
    linarith [mul_le_mul_of_nonneg_left hXM hw0.le]
  -- sums over the lost and the gained items
  have hLs : ∑ i ∈ N \ N', x i ≤ (N \ N').card * (E ^ 2 * p * B) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i hi => (hlost' i hi).le
  have hGs : ∑ i ∈ N' \ N, y i ≤ (N' \ N).card * (E ^ 2 * p * M * B) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i hi => (hgain' i hi).le
  have hLs' : (N \ N').Nonempty → ∑ i ∈ N \ N', x i < (N \ N').card * (E ^ 2 * p * B) := fun h => by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty h hlost'
  have hGs' : (N' \ N).Nonempty → ∑ i ∈ N' \ N, y i < (N' \ N).card * (E ^ 2 * p * M * B) := fun h => by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty h hgain'
  have hl0 : (0 : ℝ) ≤ (N \ N').card := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ (N' \ N).card := Nat.cast_nonneg _
  have hle : #(N \ N') = 0 ↔ ¬ (N \ N').Nonempty := by rw [card_eq_zero, not_nonempty_iff_eq_empty]
  have hge : #(N' \ N) = 0 ↔ ¬ (N' \ N).Nonempty := by rw [card_eq_zero, not_nonempty_iff_eq_empty]
  set l : ℝ := ((N \ N').card : ℝ) with hl
  set g : ℝ := ((N' \ N).card : ℝ) with hg
  set w := E ^ 2 * p
  clear_value l g w
  have hD : 0 < E ^ 2 + g * w * M := by positivity
  obtain ⟨v, hv⟩ : ∃ v, v = E ^ 2 * t / (E ^ 2 + g * w * M) := ⟨_, rfl⟩
  have hvD : v * (E ^ 2 + g * w * M) = E ^ 2 * t := by rw [hv, div_mul_cancel₀ _ hD.ne']
  have hv0 : 0 < v := by rw [hv]; positivity
  have hgwM : 0 ≤ g * w * M := by positivity
  have hvt : v ≤ t := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [hvD]
    linarith [mul_nonneg ht0.le hgwM]
  -- `t - v ≤ g w`
  have htv : t ≤ v + g * w := by
    refine le_of_mul_le_mul_right ?_ hD
    have htM : t * M ≤ E ^ 2 := by
      rw [sq]; exact mul_le_mul htE hME (by linarith) hE0.le
    have e1 := mul_le_mul_of_nonneg_left htM (show 0 ≤ g * w by positivity)
    have e2 : 0 ≤ g * w * (g * w * M) := by positivity
    rw [add_mul, hvD]
    linarith
  have hd : t + l * w ≤ v + ((Fintype.card ι : ℝ) - 2) * w := by
    linarith [mul_le_mul_of_nonneg_right hcard hw0.le]
  have hvd : 0 ≤ v + ((Fintype.card ι : ℝ) - 2) * w := by linarith [mul_nonneg hl0 hw0.le]
  have r1 := mul_le_mul_of_nonneg_right hd hB.le
  have r2 := mul_le_mul_of_nonneg_left hrest hvd
  have r3 := mul_le_mul_of_nonneg_left hrest' hv0.le
  have r4 : v * (E ^ 2 * B + g * (w * M * B)) = E ^ 2 * A := by
    rw [hAt]; linear_combination B * hvD
  have r5 := mul_le_mul_of_nonneg_left hnum' (sq_nonneg E)
  refine ⟨v, hv0, hvt.trans htE, by linarith, ?_, fun h3 => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hGs hv0.le, mul_le_mul_of_nonneg_left hBy hv0.le]
  · by_cases hln : (N \ N').Nonempty
    · left
      linarith [hLs' hln]
    by_cases hgn : (N' \ N).Nonempty
    · right
      linarith [mul_lt_mul_of_pos_left (hGs' hgn) hv0, mul_le_mul_of_nonneg_left hBy hv0.le]
    · left
      have l0 : l = 0 := by rw [hl, hle.2 hln, Nat.cast_zero]
      have g0 : g = 0 := by rw [hg, hge.2 hgn, Nat.cast_zero]
      have hV : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h3
      have r6 : t * B < (v + ((Fintype.card ι : ℝ) - 2) * w) * B := by
        refine mul_lt_mul_of_pos_right ?_ hB
        have : 0 < ((Fintype.card ι : ℝ) - 2) * w := mul_pos (by linarith) hw0
        rw [g0] at htv
        linarith
      rw [l0] at hLs
      linarith

/-! ### The upper bound for truncated softmax -/

/-- The mass of an event under truncated softmax, written with the weights `e^(s i)`. -/
theorem sum_truncLaw_softmax (s : ι → ℝ) (N S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i = (∑ i ∈ S ∩ N, Real.exp (s i)) / ∑ i ∈ N, Real.exp (s i) := by
  have h : ∑ i ∈ S, truncLaw (softmax s) N i = ∑ i ∈ S ∩ N, truncLaw (softmax s) N i := by
    refine (sum_subset inter_subset_left fun i hi hi' => ?_).symm
    have : i ∉ N := fun hc => hi' (mem_inter.2 ⟨hi, hc⟩)
    simp [truncLaw, this]
  rw [h]
  rcases (S ∩ N).eq_empty_or_nonempty with h0 | ⟨i, -⟩
  · simp [h0]
  · have hZ : 0 < ∑ j, Real.exp (s j) := sum_pos (fun j _ => Real.exp_pos _) ⟨i, mem_univ i⟩
    rw [sum_truncLaw_of_subset _ inter_subset_right]
    simp only [softmax]
    rw [← sum_div, ← sum_div, div_div_div_cancel_right₀ hZ.ne']

/-- The masses of an event and of its complement add up to `1`. -/
private theorem sum_truncLaw_compl {s : ι → ℝ} {N : Finset ι} (hN : N.Nonempty) (S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i + ∑ i ∈ Sᶜ, truncLaw (softmax s) N i = 1 := by
  rw [sum_add_sum_compl, ← sum_truncLaw (sum_softmax_pos s hN)]
  exact (sum_subset (subset_univ N) fun i _ hi => by simp [truncLaw, hi]).symm

private theorem minPDelta_eq (V : ℕ) (m b : ℝ) : minPDelta V m b = minPHigh V m b (minPWeight m b) := by
  rw [minPDelta, minPHigh, minPOdds, ← minPWeight]
  congr 1 <;> ring

/-- One direction of the upper bound: both common parts are nonempty and the common part in the event is not too heavy. -/
private theorem minP_pair_core (hV : 2 ≤ Fintype.card ι) {a b m : ℝ} (hbm : b ≤ m) {s s' : ι → ℝ} (h : BoxAdj a b s s')
    (S : Finset ι) (h1 : ((minPSet s m ∩ minPSet s' m) ∩ S).Nonempty) (h0 : ((minPSet s m ∩ minPSet s' m) \ S).Nonempty)
    (ht : ∑ i ∈ (minPSet s m ∩ minPSet s' m) ∩ S, Real.exp (s' i) ≤
      ∑ i ∈ (minPSet s m ∩ minPSet s' m) \ S, Real.exp (s i)) :
    ∑ i ∈ S, truncLaw (softmax s) (minPSet s m) i < minPDelta (Fintype.card ι) m b ∨
    ∃ v ∈ Set.Icc (minPWeight m b) (Real.exp b),
      ∑ i ∈ S, truncLaw (softmax s) (minPSet s m) i ≤ minPHigh (Fintype.card ι) m b v ∧
      minPLow b v ≤ ∑ i ∈ S, truncLaw (softmax s') (minPSet s' m) i ∧
      (3 ≤ Fintype.card ι → ∑ i ∈ S, truncLaw (softmax s) (minPSet s m) i < minPHigh (Fintype.card ι) m b v ∨
        minPLow b v < ∑ i ∈ S, truncLaw (softmax s') (minPSet s' m) i) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 h1.choose)
  have hd := lostTerm_nonneg hV m b
  have ab := fun i => abs_le.1 (h.2.2 i)
  have hE2 : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul]; norm_num
  have hw : Real.exp b ^ 2 * Real.exp (-m) = minPWeight m b := by
    rw [hE2, ← Real.exp_add, minPWeight, sub_eq_add_neg]
  obtain ⟨v, hv0, hvE, k1, k2, k3⟩ := weights_core (x := fun i => Real.exp (s i))
    (y := fun i => Real.exp b * Real.exp (s' i)) (E := Real.exp b) (p := Real.exp (-m)) (Real.one_le_exp hb) (Real.exp_pos _)
    (by rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)) (fun i => Real.exp_pos _)
    (fun i => by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(ab i).2]))
    (fun i => by rw [hE2, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(ab i).1]))
    (N := minPSet s m) (N' := minPSet s' m)
    (fun i => by
      rw [mem_minPSet]
      refine forall_congr' fun j => ?_
      rw [← Real.exp_add, Real.exp_le_exp, neg_add_eq_sub])
    (fun i => by
      rw [mem_minPSet]
      refine forall_congr' fun j => ?_
      rw [mul_left_comm, mul_le_mul_iff_right₀ (Real.exp_pos b), ← Real.exp_add, Real.exp_le_exp, neg_add_eq_sub])
    S h1 h0 (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ht (Real.exp_pos b).le)
  rw [hw] at k1 k3
  rw [hE2, ← mul_sum, ← mul_sum] at k2 k3
  rw [sum_truncLaw_softmax, sum_truncLaw_softmax]
  -- split the kept weights into the event and the rest
  have e1 : ∑ i ∈ minPSet s m, Real.exp (s i) =
      ∑ i ∈ S ∩ minPSet s m, Real.exp (s i) + ∑ i ∈ minPSet s m \ S, Real.exp (s i) := by
    rw [inter_comm, sum_inter_add_sum_sdiff]
  have e2 : ∑ i ∈ minPSet s' m, Real.exp (s' i) =
      ∑ i ∈ S ∩ minPSet s' m, Real.exp (s' i) + ∑ i ∈ minPSet s' m \ S, Real.exp (s' i) := by
    rw [inter_comm, sum_inter_add_sum_sdiff]
  have p1 : 0 ≤ ∑ i ∈ S ∩ minPSet s m, Real.exp (s i) := sum_nonneg fun i _ => (Real.exp_pos _).le
  have p2 : 0 < ∑ i ∈ minPSet s m \ S, Real.exp (s i) :=
    sum_pos (fun i _ => Real.exp_pos _) (h0.mono fun i hi => by simp only [mem_inter, mem_sdiff] at hi ⊢; tauto)
  have p3 : 0 < ∑ i ∈ S ∩ minPSet s' m, Real.exp (s' i) :=
    sum_pos (fun i _ => Real.exp_pos _) (h1.mono fun i hi => by simp only [mem_inter] at hi ⊢; tauto)
  have p4 : 0 ≤ ∑ i ∈ minPSet s' m \ S, Real.exp (s' i) := sum_nonneg fun i _ => (Real.exp_pos _).le
  rw [e1, e2]
  set n := ∑ i ∈ S ∩ minPSet s m, Real.exp (s i)
  set r := ∑ i ∈ minPSet s m \ S, Real.exp (s i)
  set n' := ∑ i ∈ S ∩ minPSet s' m, Real.exp (s' i)
  set r' := ∑ i ∈ minPSet s' m \ S, Real.exp (s' i)
  have hbp := Real.exp_pos b
  have hR := Real.exp_pos (2 * b)
  have k2' : v * r' ≤ Real.exp (2 * b) * n' := by
    refine le_of_mul_le_mul_left ?_ hbp
    linarith
  have q1 : n / (n + r) ≤ minPHigh (Fintype.card ι) m b v := by
    rw [minPHigh, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have q2 : minPLow b v ≤ n' / (n' + r') := by
    rw [minPLow, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rcases lt_or_ge v (minPWeight m b) with hvw | hvw
  · left
    refine q1.trans_lt ?_
    rw [minPDelta_eq, minPHigh, minPHigh, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · right
    refine ⟨v, ⟨hvw, hvE⟩, q1, q2, fun h3 => ?_⟩
    rcases k3 h3 with k | k
    · left
      rw [minPHigh, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    · right
      have k' : v * r' < Real.exp (2 * b) * n' := by
        refine lt_of_mul_lt_mul_left ?_ hbp.le
        linarith
      rw [minPLow, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith

/-- **The upper bound, in detail.** For at least two items, `b ≤ m` and `ε ≥ 0`, each hockey-stick value `x` is less than the
lost-mass value, or at most one of the two objectives at some level `t` of the interval. For at least three items the second
inequality is strict too. The bound holds for each `a`. -/
theorem truncValues_minP_cases (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hbm : b ≤ m) (hε : 0 ≤ ε) {x : ℝ}
    (hx : x ∈ truncValues (fun s : ι → ℝ => minPSet s m) a b ε) :
    x < minPDelta (Fintype.card ι) m b ∨ ∃ t ∈ Set.Icc (minPWeight m b) (Real.exp b),
      (x ≤ minPFwd (Fintype.card ι) m b ε t ∧ (3 ≤ Fintype.card ι → x < minPFwd (Fintype.card ι) m b ε t)) ∨
      (x ≤ minPRev (Fintype.card ι) m b ε t ∧ (3 ≤ Fintype.card ι → x < minPRev (Fintype.card ι) m b ε t)) := by
  obtain ⟨s, s', h, S, rfl⟩ := hx
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 (Classical.arbitrary ι))
  have hm := hb.trans hbm
  have hc : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hc0 := Real.exp_pos ε
  have hP0 := truncLaw_nonneg (fun i => (softmax_pos s i).le) (minPSet s m)
  have hQ0 := truncLaw_nonneg (fun i => (softmax_pos s' i).le) (minPSet s' m)
  have cP := sum_truncLaw_compl (s := s) (minPSet_nonempty s hm) S
  have cQ := sum_truncLaw_compl (s := s') (minPSet_nonempty s' hm) S
  have sQ : 0 ≤ ∑ i ∈ S, truncLaw (softmax s') (minPSet s' m) i := sum_nonneg fun i _ => hQ0 i
  have sQc := mul_le_mul_of_nonneg_right hc sQ
  -- an event without common items has at most the lost mass
  have hempty : ∀ (r r' : ι → ℝ) (T : Finset ι), BoxAdj a b r r' → ¬ ((minPSet r m ∩ minPSet r' m) ∩ T).Nonempty →
      ∑ i ∈ T, truncLaw (softmax r) (minPSet r m) i < minPDelta (Fintype.card ι) m b := by
    intro r r' T hr hT
    refine lt_of_le_of_lt ?_ (lostMass_minP_lt hV hbm hr)
    rw [sum_truncLaw_softmax, lostMass_softmax]
    refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun i _ => (Real.exp_pos _).le)
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (Real.exp_pos _).le
    rw [mem_inter] at hi
    exact mem_sdiff.2 ⟨hi.2, fun hc => hT ⟨i, mem_inter.2 ⟨mem_inter.2 ⟨hi.2, hc⟩, hi.1⟩⟩⟩
  by_cases h1 : ((minPSet s m ∩ minPSet s' m) ∩ S).Nonempty
  swap
  · left
    linarith [hempty s s' S h h1]
  by_cases h0 : ((minPSet s' m ∩ minPSet s m) ∩ Sᶜ).Nonempty
  swap
  · left
    have hP1 : 0 ≤ ∑ i ∈ Sᶜ, truncLaw (softmax s) (minPSet s m) i := sum_nonneg fun i _ => hP0 i
    linarith [hempty s' s Sᶜ h.symm h0]
  have f1 : (minPSet s' m ∩ minPSet s m) ∩ Sᶜ = (minPSet s m ∩ minPSet s' m) \ S := by
    rw [inter_comm (minPSet s' m), sdiff_eq_inter_compl]
  have f2 : (minPSet s' m ∩ minPSet s m) \ Sᶜ = (minPSet s m ∩ minPSet s' m) ∩ S := by
    rw [inter_comm (minPSet s' m), sdiff_eq_inter_compl, compl_compl]
  rcases le_total (∑ i ∈ (minPSet s m ∩ minPSet s' m) ∩ S, Real.exp (s' i))
    (∑ i ∈ (minPSet s m ∩ minPSet s' m) \ S, Real.exp (s i)) with ht | ht
  · rcases minP_pair_core hV hbm h S h1 (f1 ▸ h0) ht with k | ⟨v, hv, k1, k2, k3⟩
    · left
      linarith
    · refine Or.inr ⟨v, hv, Or.inl ⟨?_, fun h3 => ?_⟩⟩ <;> rw [minPFwd]
      · linarith [mul_le_mul_of_nonneg_left k2 hc0.le]
      · rcases k3 h3 with k | k
        · linarith [mul_le_mul_of_nonneg_left k2 hc0.le]
        · linarith [mul_lt_mul_of_pos_left k hc0]
  · -- exchange the inputs and take the complement of the event
    rcases minP_pair_core hV hbm h.symm Sᶜ h0 (f2 ▸ h1) (by rw [f1, f2]; exact ht) with k | ⟨v, hv, k1, k2, k3⟩
    · left
      have hP1 : 0 ≤ ∑ i ∈ Sᶜ, truncLaw (softmax s) (minPSet s m) i := sum_nonneg fun i _ => hP0 i
      linarith
    · have e1 : ∑ i ∈ S, truncLaw (softmax s) (minPSet s m) i =
          1 - ∑ i ∈ Sᶜ, truncLaw (softmax s) (minPSet s m) i := by linarith
      have e2 : ∑ i ∈ S, truncLaw (softmax s') (minPSet s' m) i =
          1 - ∑ i ∈ Sᶜ, truncLaw (softmax s') (minPSet s' m) i := by linarith
      rw [e1, e2]
      refine Or.inr ⟨v, hv, Or.inr ⟨?_, fun h3 => ?_⟩⟩ <;> rw [minPRev]
      · linarith [mul_le_mul_of_nonneg_left k1 hc0.le]
      · rcases k3 h3 with k | k
        · linarith [mul_lt_mul_of_pos_left k hc0]
        · linarith [mul_le_mul_of_nonneg_left k1 hc0.le]

/-- **The upper bound.** For at least two items, `b ≤ m` and `ε ≥ 0`: each hockey-stick value of two min-p truncated softmax laws
of neighbouring score vectors is at most the closed form. -/
theorem truncValues_minP_le (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hbm : b ≤ m) (hε : 0 ≤ ε) {x : ℝ}
    (hx : x ∈ truncValues (fun s : ι → ℝ => minPSet s m) a b ε) : x ≤ minPProfile (Fintype.card ι) m b ε := by
  obtain ⟨h0, h1⟩ := (minPProfile_le_iff hV hbm ε _).1 le_rfl
  rcases truncValues_minP_cases hV hbm hε hx with h | ⟨t, ht, h | h⟩
  · exact h.le.trans h0
  · exact h.1.trans (h1 t ht).1
  · exact h.1.trans (h1 t ht).2

/-- **At least three items: the closed form is not attained.** -/
theorem truncValues_minP_lt (hV : 3 ≤ Fintype.card ι) {a b m ε : ℝ} (hbm : b ≤ m) (hε : 0 ≤ ε) {x : ℝ}
    (hx : x ∈ truncValues (fun s : ι → ℝ => minPSet s m) a b ε) : x < minPProfile (Fintype.card ι) m b ε := by
  obtain ⟨h0, h1⟩ := (minPProfile_le_iff (V := Fintype.card ι) (by omega) hbm ε _).1 le_rfl
  rcases truncValues_minP_cases (by omega) hbm hε hx with h | ⟨t, ht, h | h⟩
  · exact h.trans_le h0
  · exact (h.2 hV).trans_le (h1 t ht).1
  · exact (h.2 hV).trans_le (h1 t ht).2

/-! ### The witnesses and the exact value -/

/-- **The witness with two common items.** The first input has the scores `m + η - b` on `i₀`, `log t + m + η - b` on `i₁` and `b` on
the other items, and it keeps all items. The second input has `m + η`, `log t + m + η - 2 b` and `0`, and it keeps `i₀` and `i₁`
only. The mass of `i₀` is `1 / (1 + t + d e^(-η))` under the first input and `e^(2 b) / (e^(2 b) + t)` under the second. -/
theorem exists_minP_two_common {a b m η t : ℝ} (hbm : b ≤ m) (hη : 0 < η) (hηa : η ≤ a - m) (hηb : η ≤ b)
    (ht : t ∈ Set.Icc (minPWeight m b) (Real.exp b)) {i₀ i₁ : ι} (hi : i₁ ≠ i₀) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ minPSet s m = univ ∧ minPSet s' m = {i₀, i₁} ∧
      ∑ i ∈ {i₀}, truncLaw (softmax s) (minPSet s m) i =
        1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η)) ∧
      ∑ i ∈ {i₀}, truncLaw (softmax s') (minPSet s' m) i = 1 - minPLow b t := by
  have ht0 := (minPWeight_pos m b).trans_le ht.1
  obtain ⟨u, rfl⟩ : ∃ u, t = Real.exp u := ⟨Real.log t, (Real.exp_log ht0).symm⟩
  have hu1 : 2 * b - m ≤ u := Real.exp_le_exp.1 ht.1
  have hu2 : u ≤ b := Real.exp_le_exp.1 ht.2
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, s = fun i => if i = i₀ then m + η - b else if i = i₁ then u + m + η - b else b := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ι → ℝ, s' = fun i => if i = i₀ then m + η else if i = i₁ then u + m + η - 2 * b else 0 :=
    ⟨_, rfl⟩
  have h1 : minPSet s m = univ := by
    refine eq_univ_iff_forall.2 fun i => mem_minPSet.2 fun j => ?_
    rw [hs]
    dsimp only
    split_ifs <;> linarith
  have h2 : minPSet s' m = {i₀, i₁} := by
    ext i
    rw [mem_minPSet, mem_insert, mem_singleton, hs']
    constructor
    · intro h
      by_contra hc
      rw [not_or] at hc
      have := h i₀
      simp only [ite_true, ite_eq_right hc.1, ite_eq_right hc.2] at this
      linarith
    · rintro (rfl | rfl) j
      · simp only [ite_true]
        split_ifs <;> linarith
      · simp only [ite_true, ite_eq_right hi]
        split_ifs <;> linarith
  have s0 : s i₀ = m + η - b := by simp [hs]
  have s1 : s i₁ = u + (m + η - b) := by simp [hs, hi]; ring
  have s0' : s' i₀ = 2 * b + (m + η - 2 * b) := by simp [hs']
  have s1' : s' i₁ = u + (m + η - 2 * b) := by simp [hs', hi]; ring
  refine ⟨s, s', ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, h1, h2, ?_, ?_⟩
  · rw [hs]; dsimp only; split_ifs <;> constructor <;> linarith
  · rw [hs']; dsimp only; split_ifs <;> constructor <;> linarith
  · rw [hs, hs', abs_le]; dsimp only; split_ifs <;> constructor <;> linarith
  · have hcard : ((univ \ {i₀, i₁} : Finset ι).card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
      have := card_sdiff_add_card_inter (univ : Finset ι) {i₀, i₁}
      rw [univ_inter, card_pair hi.symm, card_univ] at this
      rw [eq_sub_iff_add_eq]
      exact_mod_cast this
    have hrest : ∑ i ∈ univ \ {i₀, i₁}, Real.exp (s i) =
        ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η) * Real.exp (m + η - b) := by
      have e : ∀ i ∈ univ \ {i₀, i₁}, Real.exp (s i) = Real.exp b := by
        intro i hi'
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi'
        rw [hs]
        simp only [ite_eq_right hi'.2.1, ite_eq_right hi'.2.2]
      rw [sum_congr rfl e, sum_const, nsmul_eq_mul, hcard, minPWeight, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have hZ : ∑ i, Real.exp (s i) =
        (1 + Real.exp u + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η)) * Real.exp (m + η - b) := by
      rw [← sum_sdiff (subset_univ {i₀, i₁}), hrest, sum_pair hi.symm, s0, s1, Real.exp_add]
      ring
    rw [sum_truncLaw_softmax, h1, inter_univ, sum_singleton, hZ, s0, div_mul_cancel_right₀ (Real.exp_pos _).ne', one_div]
  · rw [sum_truncLaw_softmax, h2, singleton_inter_of_mem (mem_insert_self _ _), sum_singleton, sum_pair hi.symm, s0', s1',
      Real.exp_add, Real.exp_add, ← add_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne', one_sub_minPLow b (Real.exp_pos u)]

/-- Both hockey-stick values of the witness. -/
private theorem witness_values (hV : 2 ≤ Fintype.card ι) {a b m η t : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hη : 0 < η)
    (hηa : η ≤ a - m) (hηb : η ≤ b) (ht : t ∈ Set.Icc (minPWeight m b) (Real.exp b)) (ε : ℝ) :
    (1 - 1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η))) - Real.exp ε * minPLow b t ∈
      truncValues (fun s : ι → ℝ => minPSet s m) a b ε ∧
    (1 - minPLow b t) - Real.exp ε * (1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η))) ∈
      truncValues (fun s : ι → ℝ => minPSet s m) a b ε := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hm := hb.le.trans hbm
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  obtain ⟨s, s', h, -, -, e1, e2⟩ := exists_minP_two_common hbm hη hηa hηb ht hi.symm
  have cP := sum_truncLaw_compl (s := s) (minPSet_nonempty s hm) {i₀}
  have cQ := sum_truncLaw_compl (s := s') (minPSet_nonempty s' hm) {i₀}
  rw [e1] at cP
  rw [e2] at cQ
  refine ⟨⟨s, s', h, {i₀}ᶜ, ?_⟩, ⟨s', s, h.symm, {i₀}, ?_⟩⟩
  · rw [← eq_sub_iff_add_eq'] at cP cQ
    dsimp only
    rw [cP, cQ]
    ring
  · dsimp only
    rw [e1, e2]

/-- **The exact worst-case profile of min-p sampling for all `ε ≥ 0`.** For at least two items and `0 < b ≤ m < a`: the closed form
`minPProfile` is the least upper bound of all hockey-stick values. -/
theorem minP_profile_isLUB (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hma : m < a) (hε : 0 ≤ ε) :
    IsLUB (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) (minPProfile (Fintype.card ι) m b ε) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun x hx => truncValues_minP_le hV hbm hε hx, fun u hu => (minPProfile_le_iff hV hbm ε u).2 ⟨?_, fun t ht => ?_⟩⟩
  · -- the lost masses do not depend on `ε`
    have hL := (truncValues_isLUB_iff (fun s : ι → ℝ => minPSet_nonempty s (hb.le.trans hbm)) le_rfl _).1
      (minP_isLUB hV hb hbm hma (le_refl (boxEps (Fintype.card ι) a b)))
    exact hL.2 fun x hx => hu (lostValues_subset_truncValues _ a b ε hx)
  · have ht0 := (minPWeight_pos m b).trans_le ht.1
    have hd := lostTerm_nonneg hV m b
    -- let `η` go to `0` in the witness
    have hlim : Filter.Tendsto (fun η : ℝ => 1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - minPHigh (Fintype.card ι) m b t)) := by
      have hc : Continuous fun η : ℝ => 1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-η)) := by
        refine Continuous.div (by fun_prop) (by fun_prop) fun η => ?_
        have := mul_nonneg hd (Real.exp_pos (-η)).le
        linarith
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [neg_zero, Real.exp_zero, mul_one] at h
      rwa [one_sub_minPHigh hV m b ht0, add_right_comm]
    have hmin : 0 < min (a - m) b := lt_min (by linarith) hb
    have hmem := fun η (hη : η ∈ Set.Ioo 0 (min (a - m) b)) => witness_values (ι := ι) hV hb hbm hη.1
      (hη.2.le.trans (min_le_left _ _)) (hη.2.le.trans (min_le_right _ _)) ht ε
    constructor
    · have h := (hlim.const_sub 1).sub_const (Real.exp ε * minPLow b t)
      rw [sub_sub_cancel] at h
      refine le_of_tendsto h ?_
      filter_upwards [Ioo_mem_nhdsGT hmin] with η hη
      exact hu (hmem η hη).1
    · refine le_of_tendsto ((hlim.const_mul (Real.exp ε)).const_sub (1 - minPLow b t)) ?_
      filter_upwards [Ioo_mem_nhdsGT hmin] with η hη
      exact hu (hmem η hη).2

/-- **Attainment.** For at least two items, `0 < b ≤ m < a` and `ε ≥ 0`: the closed form is attained if and only if there are exactly
two items and one of the two scalar maxima is at least the lost-mass value. In all other cases it is a least upper bound only. -/
theorem minP_profile_isGreatest_iff (hV : 2 ≤ Fintype.card ι) {a b m ε : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hma : m < a)
    (hε : 0 ≤ ε) :
    IsGreatest (truncValues (fun s : ι → ℝ => minPSet s m) a b ε) (minPProfile (Fintype.card ι) m b ε) ↔
      Fintype.card ι = 2 ∧ minPDelta (Fintype.card ι) m b ≤
        max (minPFwdMax (Fintype.card ι) m b ε) (minPRevMax (Fintype.card ι) m b ε) := by
  constructor
  · intro h
    have h2 : Fintype.card ι = 2 := by
      by_contra hc
      exact (truncValues_minP_lt (by omega) hbm hε h.1).false
    refine ⟨h2, ?_⟩
    by_contra hc
    rw [not_le] at hc
    have hp : minPProfile (Fintype.card ι) m b ε = minPDelta (Fintype.card ι) m b := max_eq_left hc.le
    have hx := h.1
    rw [hp] at hx
    rcases truncValues_minP_cases hV hbm hε hx with k | ⟨t, ht, k | k⟩
    · exact k.false
    · exact (((k.1.trans (minPFwd_le_max hV m b ε ht)).trans (le_max_left _ _)).trans_lt hc).false
    · exact (((k.1.trans (minPRev_le_max hV m b ε ht)).trans (le_max_right _ _)).trans_lt hc).false
  · rintro ⟨h2, h⟩
    refine ⟨?_, fun x hx => truncValues_minP_le hV hbm hε hx⟩
    have hmin : 0 < min (a - m) b := lt_min (by linarith) hb
    -- without further items the witness has the exact value
    have hz : ((Fintype.card ι : ℝ) - 2) = 0 := by rw [h2]; norm_num
    have hval := fun t (ht : t ∈ Set.Icc (minPWeight m b) (Real.exp b)) => witness_values (ι := ι) hV hb hbm hmin
      (min_le_left _ _) (min_le_right _ _) ht ε
    have hhigh : ∀ t ∈ Set.Icc (minPWeight m b) (Real.exp b),
        1 / (1 + t + ((Fintype.card ι : ℝ) - 2) * minPWeight m b * Real.exp (-min (a - m) b)) =
          1 - minPHigh (Fintype.card ι) m b t := by
      intro t ht
      rw [one_sub_minPHigh hV m b ((minPWeight_pos m b).trans_le ht.1), hz]
      congr 1
      ring
    rw [minPProfile, max_eq_right h]
    rcases max_choice (minPFwdMax (Fintype.card ι) m b ε) (minPRevMax (Fintype.card ι) m b ε) with k | k <;> rw [k]
    · obtain ⟨t, ht, e⟩ := exists_minPFwd_eq_max hbm (Fintype.card ι) ε
      have := (hval t ht).1
      rwa [hhigh t ht, sub_sub_cancel, ← minPFwd, e] at this
    · obtain ⟨t, ht, e⟩ := exists_minPRev_eq_max hbm (Fintype.card ι) ε
      have := (hval t ht).2
      rwa [hhigh t ht, ← minPRev, e] at this

/-! ### Agreement with the value for large `ε` -/

/-- **Agreement at and above `boxEps`.** For each `a > m`, `V ≥ 2`, `0 < b ≤ m` and each `ε ≥ boxEps V a b` (in particular at
`ε = boxEps V a b`), the closed form is the lost-mass value of `minP_isLUB`. -/
theorem minPProfile_eq_minPDelta {V : ℕ} (hV : 2 ≤ V) {a b m ε : ℝ} (hb : 0 < b) (hbm : b ≤ m) (hma : m < a)
    (hε : boxEps V a b ≤ ε) : minPProfile V m b ε = minPDelta V m b := by
  have h0 : 0 ≤ ε := (boxEps_nonneg (by omega) a hb.le).trans hε
  have h1 := minP_profile_isLUB (ι := Fin V) (by rwa [Fintype.card_fin]) hb hbm hma h0
  have h2 := minP_isLUB (ι := Fin V) (ε := ε) (by rwa [Fintype.card_fin]) hb hbm hma (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h1 h2
  exact h1.unique h2

end DPLean
