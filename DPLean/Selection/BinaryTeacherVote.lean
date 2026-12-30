import DPLean.Selection.GaussianWinnerSup
import DPLean.Noise.ClassicalGaussianRange

/-!
# One binary teacher vote with Gaussian noise

## Setting

| Choice | Meaning |
| --- | --- |
| Adjacency | One patient changes a real count by at most `s` in either direction. |
| Observer | Only the bit `n + σ Z > c` for one public query, with a fixed real threshold `c`. |
| Sampling | One standard normal draw `Z`, with `σ > 0`. |
| Construction | An attaining pair of real counts, a criterion for integer counts and an example with eight teachers. |

`teacherEvent_eq` identifies the law on all sets of bits. The probability of label one is
`Φ((n - c)/σ)`. The integer case uses `k` teachers, counts in `[0,k]` and `c = k/2`.

## Bounds independent of the counts

Put `μ = s/σ`. For real counts `n,m` with `|n - m| ≤ s` and every real `c`,
`label_moment_le` bounds the moment at every real order `α > 1` by the supremum of
`bitMoment α μ t` over real `t`. This includes `s = 0`.

For `s > 0` and `ε ≥ 0`, `label_gain_le` and `label_profile` give the greatest gain
`P_n(A) - exp(ε) P_m(A)` over those counts and all events. It is `gaussProfile μ ε`,
equal to `Φ(μ/2 - ε/μ) - exp(ε) Φ(-μ/2 - ε/μ)` by `gaussProfile_eq_Phi`.
`label_gain_eq` attains it with label one, `m = c - s/2 - εσ²/s` and `n = m+s`.
For natural `k,s` with `s > 0`, `label_profile_nat_iff` gives the same greatest gain
at `c = k/2` exactly when this `m` is a natural number with `m+s ≤ k`.

For `k ≥ 1` and integer counts at distance at most one, `label_pure_iff` characterizes
all real pure privacy budgets. The least is `log(Φ((1-k/2)/σ) / Φ(-(k/2)/σ))`.

## A printed charge

Reading (not in Lean). The source is arXiv 2605.26802v1, Section 3.2, equation (2),
and Algorithm 1. The source states no adjacency relation for the votes. We read one
changed vote, one noisy count and the printed `q = Φ(-|n-k/2|/(σ√2))`. The expression
is used when `q exp(2/σ²) < 1`.

For one query with `k = 8`, `σ = 1`, counts 7 and 8 and order 10,
the inequality as printed fails for these parameters and this reading.
`eight_teacher_law` gives the probabilities of label zero. For either printed input
`q = Φ(-3/√2)` or `Φ(-2√2)`, `eight_teacher_witness` proves the condition holds,
the printed bracket is below the directed moment from 7 to 8, and the converted
charge at `δ = 10⁻⁵` is below 3. Label zero has gain above `10⁻⁵` at `ε = 3`.
`tie_bound_fails` treats a tie versus one vote below it. For every real `α > 2π`
and all sufficiently large `σ`, the condition holds at `q = 1/2` and the printed
charge is below the divergence from the fair bit to the bit of probability `Φ(-1/σ)`.
A tie of integer counts needs an even `k`. The printed charge at the lower count is
not treated.

## Proof

Convexity bounds the moment by its values at the two endpoints of the probability
interval. Reflection exchanges the labels. The tests `cutGain_le`, `cutGain_best`
and `outerGain_lt` give the profile and the unique attaining cut. The upper normal
tail bound makes `φ/Φ` decreasing, so the pure bound follows from counts one and zero.
Both normal tail inequalities and rational bounds on the exponential certify the example.
At a tie, subtract one from each moment and divide by `2/σ²`. The limits are
`α - 1` for the printed bracket and `α(α - 1)/(2π)` for the bit.

## Scope and prior work (not in Lean)

The printed expression has the form of a bound for a mechanism that is `(2γ, 0)`-DP
(arXiv 1610.05755, Theorem 3), with `2γ` replaced by `2/σ²`, and the thresholded
Gaussian count in this example is not `(2/σ², 0)`-DP, while the Gaussian bound
appears in arXiv 1802.08908, Theorem 6.

The source's fallback charge `α/σ²` remains valid for one changed vote. Even
`α/(2σ²)` suffices. Adaptive composition (3) and conversion (4) remain valid for uniform
conditional charges in both directions. Post-processing covers a generator that
sees only the labels. These are parameters of a small mathematical example.
The source gives no experimental `k` or `σ`, so nothing follows about the reported
privacy budgets. Training, stopping, publication of the charge and utility are outside
the proofs. There is no explicit noise cutoff for the result at a tie.

The danger of releasing a data-dependent charge is KNOWN from arXiv 1610.05755
and 1802.08908, and arXiv 2406.13985 for a related method. The practical rule
uses the data-independent charge from `bitMoment` with `μ = s/σ` for a patient
who reaches at most `s` teachers. At one fixed `ε` for one query over real counts
the threshold saves nothing against the full Gaussian profile. For integer counts
one query has a strict saving at `ε` when the condition of `label_profile_nat_iff`
fails. Over real counts the saving at a fixed `ε` appears only over several queries.

Numerical, not in Lean. With `σ = 40`, 1000 queries, `δ = 10⁻⁵` and simple conversion
over integer orders 2 through 511, the budgets for one vote are 3.231 with the bit
charge, 4.106 with `α/(2σ²)` and 6.003 with `α/σ²`. For `s = 2` the bit gives 6.861.

Search of 30 December 2026 (not in Lean). Failure of the printed charge was
NOT FOUND in the sources inspected and FOLLOWS EASILY from the two probabilities.
The positive result is mostly in the library already. The Gaussian profile and its
threshold test are KNOWN from arXiv 1805.06530, Theorems 5 and 8. Related work includes
*Noisy SIGNSGD Is More Differentially Private Than You (Might) Think* (ICML 2025) for
sign compression and arXiv 2402.06137v2, Theorem 8, for bounded noisy selection.
Depth is a remark with a clean exact example. Importance is low to medium.
-/

open Real

namespace DPLean.BinaryVote

/-- Event probability for the label obtained by thresholding one Gaussian count. -/
noncomputable def teacherEvent (σ c n : ℝ) (A : Set Bool) : ℝ := by
  classical
  exact (if true ∈ A then Phi ((n - c) / σ) else 0) +
    (if false ∈ A then 1 - Phi ((n - c) / σ) else 0)

open MeasureTheory ProbabilityTheory in
/-- The event formula agrees with testing one Gaussian draw at a fixed threshold. -/
theorem teacherEvent_eq {σ : ℝ} (hσ : 0 < σ) (c n : ℝ) (A : Set Bool) :
    teacherEvent σ c n A =
      (gaussianReal 0 1).real {z : ℝ | (if c < n + σ * z then true else false) ∈ A} := by
  have h (z : ℝ) : c < n + σ * z ↔ -((n - c) / σ) < z := by
    rw [← neg_div, div_lt_iff₀ hσ]
    constructor <;> intro hz <;> linarith
  have event (z : ℝ) : ((if c < n + σ * z then true else false) ∈ A) ↔
      (-((n - c) / σ) < z ∧ true ∈ A) ∨ (z ≤ -((n - c) / σ) ∧ false ∈ A) := by
    split <;> simp_all [not_lt]
  simp_rw [event]
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;>
    simp [teacherEvent, ht, hf, lt_or_ge]
  · rw [show {z : ℝ | -((n - c) / σ) < z} = (Set.Iic (-((n - c) / σ)))ᶜ by
      ext z; simp, probReal_compl_eq_one_sub measurableSet_Iic]
    change _ = 1 - Phi (-((n - c) / σ))
    rw [Phi_neg, sub_sub_cancel]
  · exact (Phi_neg _).symm

/-- The probabilities of label zero for the two counts in the example. -/
theorem eight_teacher_law :
    teacherEvent 1 (8 / 2) 7 {false} = Phi (-3) ∧ teacherEvent 1 (8 / 2) 8 {false} = Phi (-4) := by
  norm_num [teacherEvent, Phi_neg]

private lemma label_gain_of_cells {σ c n m ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hp : Phi ((n - c) / σ) - exp ε * Phi ((m - c) / σ) ≤ δ)
    (hq : Phi (-((n - c) / σ)) - exp ε * Phi (-((m - c) / σ)) ≤ δ)
    (A : Set Bool) : teacherEvent σ c n A - exp ε * teacherEvent σ c m A ≤ δ := by
  rw [Phi_neg, Phi_neg] at hq
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;>
    simp [teacherEvent, ht, hf] <;> linarith [Real.one_le_exp_iff.mpr hε]

/-- Every event for two real counts at distance at most s. -/
theorem label_gain_le {σ s ε n m : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hε : 0 ≤ ε)
    (h : |n - m| ≤ s) (c : ℝ) (A : Set Bool) :
    teacherEvent σ c n A - exp ε * teacherEvent σ c m A ≤ gaussProfile (s / σ) ε := by
  have hμ := div_pos hs hσ
  have step (x y : ℝ) (hxy : x ≤ y + s / σ) :
      Phi x - exp ε * Phi y ≤ gaussProfile (s / σ) ε :=
    (sub_le_sub (Phi_strictMono.monotone hxy) le_rfl).trans (cutGain_le hμ ε y)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  apply label_gain_of_cells hε (gaussProfile_pos hμ ε).le
  · apply step
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · apply step
    rw [← neg_div, ← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le

/-- The event consisting of label one attains the bound at the indicated counts. -/
theorem label_gain_eq {σ s ε c m : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hm : m = c - s / 2 - ε * σ ^ 2 / s) :
    teacherEvent σ c (m + s) {true} - exp ε * teacherEvent σ c m {true} =
      gaussProfile (s / σ) ε := by
  have he : (m - c) / σ = bestThreshold ε (s / σ) := by
    rw [hm, bestThreshold]
    field_simp
    ring
  simp only [teacherEvent, Set.mem_singleton_iff, Bool.false_eq_true, ite_true, ite_false, add_zero]
  rw [show (m + s - c) / σ = (m - c) / σ + s / σ by ring, he]
  exact cutGain_best (div_pos hs hσ) ε

/-- For each budget the greatest gain over all real counts equals the Gaussian profile. -/
theorem label_profile {σ s ε : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hε : 0 ≤ ε) (c : ℝ) :
    IsGreatest {d | ∃ (n m : ℝ) (A : Set Bool), |n - m| ≤ s ∧
      d = teacherEvent σ c n A - exp ε * teacherEvent σ c m A} (gaussProfile (s / σ) ε) := by
  let m := c - s / 2 - ε * σ ^ 2 / s
  refine ⟨⟨m + s, m, {true}, by simp [abs_of_pos hs], (label_gain_eq hσ hs rfl).symm⟩, ?_⟩
  rintro _ ⟨n, m', A, h, rfl⟩
  exact label_gain_le hσ hs hε h c A

/-- Gains over all ordered pairs of integer tallies and all label events. -/
noncomputable def integerVoteGains (k s : ℕ) (σ ε : ℝ) : Set ℝ :=
  {d | ∃ (i j : ℕ) (A : Set Bool), i ≤ k ∧ j ≤ k ∧ |(i : ℝ) - j| ≤ s ∧
    d = teacherEvent σ (k / 2) i A - exp ε * teacherEvent σ (k / 2) j A}

private lemma label_profile_nat {k s m : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hk : m + s ≤ k) (hm : (m : ℝ) = k / 2 - (s : ℝ) / 2 - ε * σ ^ 2 / s) :
    IsGreatest (integerVoteGains k s σ ε) (gaussProfile (s / σ) ε) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  refine ⟨⟨m + s, m, {true}, hk, by omega, by simp [abs_of_pos hs'], ?_⟩, ?_⟩
  · rw [Nat.cast_add]
    exact (label_gain_eq hσ hs' hm).symm
  · rintro _ ⟨i, j, A, _, _, h, rfl⟩
    exact label_gain_le hσ hs' hε h _ A

private lemma vote_cut_unique {μ ε y : ℝ} (hμ : 0 < μ)
    (he : gaussProfile μ ε ≤ cutGain ε μ y) : y = bestThreshold ε μ := by
  rcases lt_trichotomy y (bestThreshold ε μ) with h | h | h
  · have ht := outerGain_lt hμ ε (sub_pos.mpr h)
    rw [outerGain, sub_sub_cancel] at ht
    exact absurd (he.trans ((le_max_left _ _).trans (le_max_left _ _))) ht.not_ge
  · exact h
  · have ht := outerGain_lt hμ ε (sub_pos.mpr h)
    rw [outerGain, add_sub_cancel] at ht
    exact absurd (he.trans ((le_max_right _ _).trans (le_max_left _ _))) ht.not_ge

/-- The grid condition is necessary and sufficient, even when s exceeds k. -/
theorem label_profile_nat_iff {k s : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hε : 0 ≤ ε) :
    IsGreatest (integerVoteGains k s σ ε) (gaussProfile (s / σ) ε) ↔
    ∃ m : ℕ, m + s ≤ k ∧ (m : ℝ) = k / 2 - (s : ℝ) / 2 - ε * σ ^ 2 / s := by
  constructor
  · intro h
    obtain ⟨i, j, A, hi, hj, hij, he⟩ := h.1
    obtain ⟨hl, hu⟩ := abs_le.mp hij
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hμ := div_pos hs' hσ
    let c : ℝ := k / 2
    have cell (m : ℕ) (n : ℝ) (hn : n ≤ k) (hm : n ≤ m + (s : ℝ))
        (heq : gaussProfile (s / σ) ε = Phi ((n - c) / σ) - exp ε * Phi ((m - c) / σ)) :
        m + s ≤ k ∧ (m : ℝ) = c - (s : ℝ) / 2 - ε * σ ^ 2 / s := by
      have hx : (n - c) / σ ≤ (m - c) / σ + s / σ := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hσ.le
      have eq : gaussProfile (s / σ) ε = cutGain ε (s / σ) ((m - c) / σ) :=
        le_antisymm (heq.le.trans (sub_le_sub (Phi_strictMono.monotone hx) le_rfl))
          (cutGain_le hμ ε _)
      have hxy := vote_cut_unique hμ eq.le
      rw [cutGain] at eq
      have hn' := Phi_strictMono.injective (sub_left_inj.mp (heq.symm.trans eq))
      rw [← add_div, div_left_inj' hσ.ne'] at hn'
      constructor
      · have : (m : ℝ) + s ≤ k := by linarith
        exact_mod_cast this
      · rw [bestThreshold] at hxy
        field_simp at hxy ⊢
        linarith
    have hpos := gaussProfile_pos hμ ε
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp [teacherEvent, ht, hf] at he
    · linarith [one_le_exp_iff.mpr hε]
    · exact ⟨j, cell j i (by exact_mod_cast hi) (by linarith) he⟩
    · refine ⟨k - j, cell (k - j) ((k : ℝ) - i) (by simp) ?_ ?_⟩
      · rw [Nat.cast_sub hj]
        linarith
      · rw [Nat.cast_sub hj, show (k - (i : ℝ) - c) / σ = -((i - c) / σ) by unfold c; ring,
          show (k - (j : ℝ) - c) / σ = -((j - c) / σ) by unfold c; ring, Phi_neg, Phi_neg]
        exact he
    · linarith
  · rintro ⟨m, hk, hm⟩
    exact label_profile_nat hσ hs hε hk hm

/-! ## Rényi moment -/

private lemma convex_label_moment {α q : ℝ} (hα : 1 ≤ α) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x =>
      x ^ α * q ^ (1 - α) + (1 - x) ^ α * (1 - q) ^ (1 - α)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hu := (convexOn_rpow hα).2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have hv := (convexOn_rpow hα).2 (Set.mem_Ici.mpr (sub_nonneg.mpr hx.2))
    (Set.mem_Ici.mpr (sub_nonneg.mpr hy.2)) ha hb hab
  simp only [smul_eq_mul] at hu hv ⊢
  rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linarith]
  have h := add_le_add (mul_le_mul_of_nonneg_right hu (rpow_nonneg hq (1 - α)))
    (mul_le_mul_of_nonneg_right hv (rpow_nonneg (sub_nonneg.mpr hq') (1 - α)))
  exact h.trans_eq (by ring)

/-- The uniform moment bound with a count change of at most s. -/
theorem label_moment_le {σ s α n m : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (h : |n - m| ≤ s) (c : ℝ) :
    let p := Phi ((n - c) / σ)
    let q := Phi ((m - c) / σ)
    p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α) ≤ ⨆ t, bitMoment α (s / σ) t := by
  let t := (m - c) / σ
  let μ := s / σ
  have mem (z : ℝ) : Phi z ∈ Set.Icc (0 : ℝ) 1 := ⟨(Phi_pos z).le, (Phi_lt_one z).le⟩
  have bounds : Phi ((n - c) / σ) ∈ Set.Icc (Phi (t - μ)) (Phi (t + μ)) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    unfold t μ
    rw [← sub_div, ← add_div]
    exact ⟨Phi_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hσ.le),
      Phi_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hσ.le)⟩
  have hb : BddAbove (Set.range (bitMoment α μ)) :=
    ⟨exp (α * (α - 1) * μ ^ 2 / 2), by
      rintro _ ⟨z, rfl⟩
      exact bitMoment_le_gaussian hα.le μ z⟩
  refine ((convex_label_moment hα.le (mem t).1 (mem t).2).le_max_of_mem_Icc
    (mem _) (mem _) bounds).trans (max_le ?_ (le_ciSup hb t))
  refine le_trans (le_of_eq ?_) (le_ciSup hb (-t))
  unfold bitMoment
  change _ = Phi (-t + μ) ^ α * Phi (-t) ^ (1 - α) +
    (1 - Phi (-t + μ)) ^ α * (1 - Phi (-t)) ^ (1 - α)
  rw [show -t + μ = -(t - μ) by ring, Phi_neg, Phi_neg, sub_sub_cancel, sub_sub_cancel, add_comm]

/-! ## Pure privacy for integer counts -/

private lemma label_ratio_decreases {u : ℝ} (hu : 0 < u) :
    StrictAnti fun x => Phi (x + u) / Phi x := by
  have hlog : StrictAnti fun x => phi x / Phi x := by
    refine strictAnti_of_deriv_neg fun x => ?_
    change deriv (phi / Phi) x < 0
    rw [((hasDerivAt_phi x).div (hasDerivAt_Phi x) (Phi_pos x).ne').deriv]
    have hx : 0 < x * Phi x + phi x := by
      rcases le_or_gt 0 x with h | h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h (Phi_pos _).le) (phi_pos _)
      have hm := Phi_neg_lt_mills (neg_pos.mpr h)
      rw [neg_neg, phi_neg, lt_div_iff₀ (neg_pos.mpr h)] at hm
      linarith
    exact div_neg_of_neg_of_pos (by linarith only [mul_pos (phi_pos x) hx]) (pow_pos (Phi_pos _) _)
  refine strictAnti_of_deriv_neg fun x => ?_
  change deriv ((fun y => Phi (y + u)) / Phi) x < 0
  rw [(((hasDerivAt_Phi (x + u)).comp_add_const x u).div (hasDerivAt_Phi x) (Phi_pos x).ne').deriv]
  have h := (div_lt_div_iff₀ (Phi_pos (x + u)) (Phi_pos x)).mp (hlog (lt_add_of_pos_right x hu))
  exact div_neg_of_neg_of_pos (by linarith only [h]) (pow_pos (Phi_pos _) _)

/-- For at least one teacher, the pair of counts one and zero forces the least pure budget. -/
theorem label_pure_iff {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    (∀ i j : ℕ, i ≤ k → j ≤ k → |(i : ℝ) - j| ≤ 1 → ∀ A : Set Bool,
      teacherEvent σ (k / 2) i A ≤ exp ε * teacherEvent σ (k / 2) j A) ↔
    log (Phi ((1 - k / 2) / σ) / Phi (-(k / 2) / σ)) ≤ ε := by
  let c : ℝ := k / 2
  rw [log_le_iff_le_exp (div_pos (Phi_pos _) (Phi_pos _))]
  constructor
  · intro h
    rw [div_le_iff₀ (Phi_pos _)]
    simpa [teacherEvent] using h 1 0 hk (Nat.zero_le _) (by norm_num) {true}
  intro h i j hi hj hij A
  have hu : 0 < 1 / σ := by positivity
  have hε : 0 ≤ ε := by
    apply one_le_exp_iff.mp
    refine le_trans ?_ h
    rw [le_div_iff₀ (Phi_pos _), one_mul]
    exact Phi_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hσ.le)
  have step (x y : ℝ) (hy : -c / σ ≤ y) (hx : x ≤ y + 1 / σ) :
      Phi x - exp ε * Phi y ≤ 0 := by
    have hr := (label_ratio_decreases hu).antitone hy
    rw [← add_div, neg_add_eq_sub] at hr
    exact sub_nonpos.mpr ((Phi_strictMono.monotone hx).trans
      ((div_le_iff₀ (Phi_pos y)).mp (hr.trans h)))
  obtain ⟨hl, hh⟩ := abs_le.mp hij
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  apply sub_nonpos.mp
  apply label_gain_of_cells hε le_rfl _ _ A
  · apply step
    · exact div_le_div_of_nonneg_right (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) j]) hσ.le
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · rw [← neg_div, ← neg_div]
    apply step
    · exact div_le_div_of_nonneg_right (by unfold c; linarith) hσ.le
    · rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le

/-! ## The printed charge and the example with eight teachers -/

/-- The argument of the logarithm in the printed charge. -/
noncomputable def teacherBracket (α σ q : ℝ) : ℝ :=
  (1 - q) * ((1 - q) / (1 - q * exp (2 / σ ^ 2))) ^ (α - 1) +
    q * exp (2 * (α - 1) / σ ^ 2)

/-- the expression printed as equation (2) of the source -/
noncomputable def teacherCharge (α σ q : ℝ) : ℝ :=
  log (teacherBracket α σ q) / (α - 1)

private lemma vote_exp_upper (n : ℕ) : exp n ≤ (2.72 : ℝ) ^ n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) n

private lemma vote_exp_lower (n : ℕ) : (2.7 : ℝ) ^ n ≤ exp n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n

private lemma vote_density (x : ℝ) : phi x = 1 / (√(2 * π) * exp (x ^ 2 / 2)) := by
  rw [phi_eq, neg_div, exp_neg, one_div, mul_inv]

private lemma vote_tail_three : 1 / 1000 < Phi (-3) := by
  have he : exp (3 ^ 2 / 2) < 100 := by
    have hu := vote_exp_upper 9
    norm_num at hu
    have hsq : exp (3 ^ 2 / 2) ^ 2 = exp 9 := by
      rw [sq, ← exp_add]
      norm_num
    nlinarith
  have hs : √(2 * π) < 3 := (sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four])
  refine lt_trans ?_ (mills_lt_Phi_neg (t := 3) (by norm_num))
  rw [vote_density]
  calc (1 : ℝ) / 1000 = 3 / (1 + 3 ^ 2) * (1 / (3 * 100)) := by norm_num
    _ < _ := by gcongr

private lemma vote_scale_lower : 2.4 ≤ √(2 * π) :=
  le_sqrt_of_sq_le (by linarith [pi_gt_three])

private lemma vote_tail_four : Phi (-4) < 1 / 25000 := by
  have hl := vote_exp_lower 8
  push_cast at hl
  refine (Phi_neg_lt_mills (t := 4) (by norm_num)).trans ?_
  rw [vote_density, show (4 : ℝ) ^ 2 / 2 = 8 by norm_num]
  calc 1 / (√(2 * π) * exp 8) / 4 ≤ 1 / (2.4 * 2.7 ^ 8) / 4 := by
        have := vote_scale_lower
        gcongr
    _ < _ := by norm_num

private lemma vote_q_bounds {q : ℝ} (hq : q = Phi (-(3 / √2)) ∨ q = Phi (-(2 * √2))) :
    0 < q ∧ q < 1 / 40 := by
  have hs : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hx : 2 ≤ 3 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hm : 3 / √2 ≤ 2 * √2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq' : q ≤ Phi (-(3 / √2)) := by
    rcases hq with rfl | rfl
    · exact le_rfl
    · exact Phi_strictMono.monotone (neg_le_neg hm)
  refine ⟨by rcases hq with rfl | rfl <;> exact Phi_pos _,
    hq'.trans_lt ((Phi_neg_lt_mills (by positivity)).trans ?_)⟩
  have he : 2.7 ^ 2 * (5 / 4) ≤ exp ((3 / √2) ^ 2 / 2) := by
    rw [div_pow, hs, show (3 : ℝ) ^ 2 / 2 / 2 = 2 + 1 / 4 by norm_num, exp_add]
    refine mul_le_mul ?_ (by linarith [add_one_le_exp (1 / 4)]) (by norm_num) (exp_pos _).le
    simpa using vote_exp_lower 2
  rw [vote_density]
  calc 1 / (√(2 * π) * exp ((3 / √2) ^ 2 / 2)) / (3 / √2) ≤
        1 / (2.4 * (2.7 ^ 2 * (5 / 4))) / 2 := by
          have := vote_scale_lower
          gcongr
    _ < _ := by norm_num

private lemma bracket_ten_bounds {q : ℝ} (h0 : 0 < q) (hq : q < 1 / 40) :
    q * exp 2 < 1 ∧ 0 < teacherBracket 10 1 q ∧ teacherBracket 10 1 q < 1700000 := by
  have hu := vote_exp_upper 2
  have hv := vote_exp_upper 18
  push_cast at hu hv
  have hqe : q * exp 2 ≤ 0.185 := by
    calc q * exp 2 ≤ 1 / 40 * 2.72 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have hd : 0.815 ≤ 1 - q * exp 2 := by linarith
  have hf : 0 < 1 - q := by linarith
  have hg : 0 < 1 - q * exp 2 := by linarith
  rw [teacherBracket, show (10 : ℝ) - 1 = (9 : ℕ) by norm_num, rpow_natCast]
  push_cast
  norm_num only [one_pow, div_one, show (2 : ℝ) * 9 = 18 by norm_num]
  refine ⟨by linarith, by positivity, ?_⟩
  have hf' : 1 - q ≤ 1 := by linarith
  calc (1 - q) * ((1 - q) / (1 - q * exp 2)) ^ 9 + q * exp 18 ≤
        1 * (1 / 0.815) ^ 9 + 1 / 40 * 2.72 ^ 18 := by gcongr
    _ < _ := by norm_num

private lemma vote_ten_lower :
    1700000 < Phi (-3) ^ 10 / Phi (-4) ^ 9 + (1 - Phi (-3)) ^ 10 / (1 - Phi (-4)) ^ 9 := by
  have ht := Phi_pos (-4)
  have hp := vote_tail_three
  have hq := vote_tail_four
  have hn : 0 < 1 - Phi (-4) := sub_pos.mpr (Phi_lt_one _)
  calc (1700000 : ℝ) < (1 / 1000) ^ 10 / (1 / 25000) ^ 9 := by norm_num
    _ ≤ Phi (-3) ^ 10 / Phi (-4) ^ 9 := by gcongr
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma vote_conversion {q : ℝ} (h0 : 0 < teacherBracket 10 1 q)
    (hb : teacherBracket 10 1 q < 1700000) :
    teacherCharge 10 1 q + log (10 ^ 5) / 9 < 3 := by
  have hl := vote_exp_lower 27
  push_cast at hl
  rw [teacherCharge, show (10 : ℝ) - 1 = 9 by norm_num, ← add_div, ← log_mul h0.ne' (by norm_num),
    div_lt_iff₀ (by norm_num), log_lt_iff_lt_exp (by positivity), show (3 : ℝ) * 9 = 27 by norm_num]
  exact lt_of_lt_of_le (by linarith) hl

/-- The printed inputs at seven and eight votes. Label zero has probabilities Φ(-3) and Φ(-4). -/
theorem eight_teacher_witness {q : ℝ} (hq : q = Phi (-(3 / √2)) ∨ q = Phi (-(2 * √2))) :
    0 < q ∧ q * exp 2 < 1 ∧
    teacherBracket 10 1 q < Phi (-3) ^ 10 / Phi (-4) ^ 9 +
      (1 - Phi (-3)) ^ 10 / (1 - Phi (-4)) ^ 9 ∧
    teacherCharge 10 1 q + log (10 ^ 5) / 9 < 3 ∧
    1 / 10 ^ 5 < Phi (-3) - exp 3 * Phi (-4) := by
  obtain ⟨h0, hu⟩ := vote_q_bounds hq
  obtain ⟨hc, hp, hb⟩ := bracket_ten_bounds h0 hu
  refine ⟨h0, hc, hb.trans vote_ten_lower, vote_conversion hp hb, ?_⟩
  have he := vote_exp_upper 3
  push_cast at he
  have ht := mul_le_mul he vote_tail_four.le (Phi_pos _).le (by norm_num)
  linarith [vote_tail_three]

/-! ## A tied vote at large noise scales -/

open Filter
open scoped Topology

private lemma tie_half : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

private noncomputable def tiedMoment (α x : ℝ) : ℝ :=
  ((2 * Phi x) ^ (1 - α) + (2 * (1 - Phi x)) ^ (1 - α)) / 2

private lemma tiedMoment_eq (α x : ℝ) : tiedMoment α x = bitMoment α x (-x) := by
  have hc : (2 : ℝ) ^ (1 - α) = 2 * (1 / 2 : ℝ) ^ α := by
    rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one, one_div, inv_rpow (by norm_num)]
    ring
  unfold bitMoment
  change _ = Phi (-x + x) ^ α * Phi (-x) ^ (1 - α) +
    (1 - Phi (-x + x)) ^ α * (1 - Phi (-x)) ^ (1 - α)
  rw [neg_add_cancel, tie_half, Phi_neg, sub_sub_cancel, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    tiedMoment, mul_rpow (by norm_num) (Phi_pos _).le,
    mul_rpow (by norm_num) (sub_nonneg.mpr (Phi_lt_one x).le), hc]
  ring

private noncomputable def tiedSlope (α x : ℝ) : ℝ :=
  (1 - α) * phi x * ((2 * Phi x) ^ (-α) - (2 * (1 - Phi x)) ^ (-α))

private lemma tiedMoment_deriv (α x : ℝ) : HasDerivAt (tiedMoment α) (tiedSlope α x) x := by
  have hp := Phi_pos x
  have hq := sub_pos.mpr (Phi_lt_one x)
  have ha := ((hasDerivAt_Phi x).const_mul 2).rpow_const (p := 1 - α) (Or.inl (by positivity))
  have hb := (((hasDerivAt_Phi x).const_sub 1).const_mul 2).rpow_const (p := 1 - α) (Or.inl (by positivity))
  refine ((ha.add hb).div_const 2).congr_deriv ?_
  rw [tiedSlope, show 1 - α - 1 = -α by ring]
  ring

private lemma tiedSlope_deriv (α : ℝ) :
    HasDerivAt (tiedSlope α) (4 * α * (α - 1) / (2 * π)) 0 := by
  have ha := ((hasDerivAt_Phi 0).const_mul 2).rpow_const (p := -α) (Or.inl (by rw [tie_half]; norm_num))
  have hb := (((hasDerivAt_Phi 0).const_sub 1).const_mul 2).rpow_const (p := -α)
    (Or.inl (by rw [tie_half]; norm_num))
  have hs : phi 0 ^ 2 = 1 / (2 * π) := by
    rw [phi_eq]
    rw [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, exp_zero, mul_one,
      inv_pow, sq_sqrt (by positivity), one_div]
  refine (((hasDerivAt_phi 0).const_mul (1 - α)).mul (ha.sub hb)).congr_deriv ?_
  norm_num [tie_half]
  linear_combination 4 * α * (α - 1) * hs

private lemma tiedMoment_limit (α : ℝ) :
    Tendsto (fun x => (tiedMoment α x - 1) / (2 * x ^ 2)) (𝓝[>] 0) (𝓝 (α * (α - 1) / (2 * π))) := by
  have hm : tiedMoment α 0 = 1 := by norm_num [tiedMoment, tie_half]
  have hd : tiedSlope α 0 = 0 := by norm_num [tiedSlope, tie_half]
  have ht := (tiedSlope_deriv α).tendsto_slope_zero_right.div_const 4
  simp only [zero_add, hd, sub_zero, smul_eq_mul, inv_mul_eq_div] at ht
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := tiedSlope α) (g' := fun x => 4 * x)
    (.of_forall fun x => (tiedMoment_deriv α x).sub_const 1) ?_ ?_ ?_ ?_ ?_
  · exact .of_forall fun x => ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by norm_num; ring)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos (by norm_num) (Set.mem_Ioi.mp hx)).ne'
  · simpa [hm] using ((tiedMoment_deriv α 0).continuousAt.tendsto.sub_const 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul (2 : ℝ) :
      Tendsto (fun x => 2 * x ^ 2) (𝓝[>] 0) (𝓝 (2 * (0 : ℝ) ^ 2)))
  · convert ht using 2 <;> ring

private noncomputable def tieFormula (α a : ℝ) : ℝ :=
  1 / 2 * ((2 - exp a)⁻¹ ^ (α - 1)) + 1 / 2 * exp ((α - 1) * a)

private lemma tieFormula_deriv (α : ℝ) : HasDerivAt (tieFormula α) (α - 1) 0 := by
  have h := ((Real.hasDerivAt_exp 0).const_sub 2).inv (by norm_num)
  have hp := h.rpow_const (p := α - 1) (Or.inl (by norm_num))
  have he := ((hasDerivAt_id' (0 : ℝ)).const_mul (α - 1)).exp
  refine ((hp.const_mul (1 / 2)).add (he.const_mul (1 / 2))).congr_deriv ?_
  norm_num
  ring

private lemma tieFormula_eq (α σ : ℝ) :
    teacherBracket α σ (1 / 2) = tieFormula α (2 * σ⁻¹ ^ 2) := by
  have ha : 2 / σ ^ 2 = 2 * σ⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  rw [teacherBracket, tieFormula, ha, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show 2 * (α - 1) / σ ^ 2 = (α - 1) * (2 * σ⁻¹ ^ 2) by rw [inv_pow]; ring]
  congr 3
  rw [show 1 - 1 / 2 * exp (2 * σ⁻¹ ^ 2) = (1 / 2) * (2 - exp (2 * σ⁻¹ ^ 2)) by ring,
    div_mul_eq_div_div, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div]

private lemma tieFormula_limit (α : ℝ) :
    Tendsto (fun x => (tieFormula α (2 * x ^ 2) - 1) / (2 * x ^ 2)) (𝓝[>] 0) (𝓝 (α - 1)) := by
  have h0 : tieFormula α 0 = 1 := by norm_num [tieFormula]
  have ht : Tendsto (fun x : ℝ => 2 * x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).const_mul (2 : ℝ) :
        Tendsto (fun x => 2 * x ^ 2) (𝓝[>] 0) (𝓝 (2 * (0 : ℝ) ^ 2)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos (by norm_num) (pow_pos (Set.mem_Ioi.mp hx) 2)
  simpa only [Function.comp_def, zero_add, smul_eq_mul, inv_mul_eq_div, h0] using
    (tieFormula_deriv α).tendsto_slope_zero_right.comp ht

/-- At a tie the printed condition holds and the charge fails for all sufficiently large scales. -/
theorem tie_bound_fails {α : ℝ} (hα : 2 * π < α) :
    ∀ᶠ σ : ℝ in atTop, 0 < σ ∧ 1 / 2 * exp (2 / σ ^ 2) < 1 ∧
      teacherCharge α σ (1 / 2) < log (bitMoment α σ⁻¹ (-σ⁻¹)) / (α - 1) := by
  have ha : 0 < α - 1 := by linarith [pi_gt_three]
  have hgap : α - 1 < α * (α - 1) / (2 * π) := by
    rw [lt_div_iff₀ (by positivity), mul_comm α]
    exact mul_lt_mul_of_pos_left hα ha
  have he : Tendsto (fun σ : ℝ => exp (2 / σ ^ 2)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul 2).rexp
  have h := (tieFormula_limit α).eventually_lt (tiedMoment_limit α) hgap
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    tendsto_inv_atTop_nhdsGT_zero.eventually h] with σ hσ he' hlt
  have hq : 1 / 2 * exp (2 / σ ^ 2) < 1 := by linarith
  have hd : 0 < 1 - 1 / 2 * exp (2 / σ ^ 2) := sub_pos.mpr hq
  have hp : 0 < teacherBracket α σ (1 / 2) := by
    unfold teacherBracket
    have h1 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    positivity
  refine ⟨hσ, hq, div_lt_div_of_pos_right (log_lt_log hp ?_) ha⟩
  rw [tieFormula_eq, ← tiedMoment_eq]
  exact (sub_lt_sub_iff_right 1).mp ((div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * σ⁻¹ ^ 2)).mp hlt)

end DPLean.BinaryVote
