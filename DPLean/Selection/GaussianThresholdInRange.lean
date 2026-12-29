import DPLean.Selection.GaussianThresholdBinary

/-!
# Gaussian AboveThreshold with a public threshold in the binary range

## Reading of arXiv 2509.08804v1, Algorithm 1 and Theorem 1 (not in Lean)

| Choice | Meaning |
| --- | --- |
| Inputs and adjacency | The paper: two lists of `N` values with `abs (q i - q' i) ≤ 1` at each check, both signs allowed, no range of values printed. This file: lists in `[0,1]`, where the relation always holds. The failing lists are in `{0,1}`. |
| Observer | The least index with a positive answer, or `none` if there is no such index. Ties count as positive. |
| Sampling | One shared Gaussian threshold noise and fresh Gaussian check noises, centered and independent. |
| Scales | Standard deviations `2 / ε₀` and `4 / ε₀`, respectively. The input to `prob` is the query minus the public threshold `τ`. |
| Construction | A prefix of zeros and a final one on one input, with all bits reversed on the other. |

The printed claim allows `ε₀ > 0`, `0 < δ ≤ 1/(N+1)` and budgets at least
`5 ε₀²/32 + (√5/2) ε₀ √(log (1/δ))`. It gives no restriction on the public threshold.

## Results

The inequality as printed fails for these parameters and this reading.
`same_scales_fail_inRange` applies to every `√10 - 3 < τ ≤ 1` and
`ε₀ ≥ 4000 / (τ + 3 - √10)`. For some positive prefix length `n`, with `N = n + 1` checks,
there are two adjacent binary inputs with both signs of change. For the event `A` of stopping
at the last check, `δ = 1/(N+1)` and the budget `ε` at equality,
`exp ε * P'(A) + δ < P(A)`.

`approx_inRange` applies to every `N`, all pairs of lists in `[0,1]`, every event `A`,
every `τ ≥ 0`, `ε₀ > 0`, and `0 < δ ≤ 1/2`. It gives `P(A) ≤ exp ε * P'(A) + δ` for
`ε ≥ 5 ε₀²/32 + (√5/2) ε₀ √(log (1/δ)) + τ ε₀²/8 - ε₀/80`.
At the public threshold zero this saves `ε₀/80` relative to the printed expression.
Under the same conditions on the lists, threshold, scale and additive error,
`inRange_failure_requires` proves that any violation at the printed budget requires
`τ ε₀ > 1/10`. This includes every choice of the two block lengths.

## Proof

For the binary construction put `s = ε₀ / 4` and `b = τ s + a / 2`.
The prefix length is the floor of `exp (b²/2)`.
In units of threshold noise, restrict the shared draw to `(a, a + 1]` on the input
ending in one. The prefix survives with probability at least `1/2` when all its noises
are tested against `b` in units of query noise. On the reversed input split at
`a + 2 s - 4`. Below this value all prefix noises must be below `b - 2`. Above it the
last noise must exceed `b + s - 2`. The two choices of `a` in `inRange_exponents`
give room for both the budget and the additive term.

For the upper bound choose a cutoff `b` with `3 b + 41/20 = 2 √5 √(log (1/δ))`.
The probability that the threshold noise in standard units exceeds `b` is at most `δ`.
Condition on this noise and increase it by `2 s` in standard units on the other input.
Every earlier negative answer stays negative. For the positive answer, bound the
logarithm of the ratio of two Gaussian tails using `inRange_hazard`.
Sum over the possible indices and the outcome `none` before integrating over
the shared noise. Its density ratio costs at most `exp (2 s² + 2 s b)` below the cutoff.

## Scope and prior art (not in Lean here)

For changes in one direction, `approx_same_scales` gives the printed constants.
For mixed directions, `approx_mixed_scales` gives constants `1/4` and `√2`,
and `approx_mixed_lower_bounded` gives a bound independent of the number of checks
for inputs bounded below. The failing parameters of the theorem are far from every
practical use. Numerical: for `τ = 1` the condition needs `ε₀ ≥ 4775`, and the prefix
length at that value is about `10^920730`; for `τ = 1/2` it needs `ε₀ ≥ 11845`, and the
length is about `10^(1.84 * 10⁶)`. Numerical, failures exist for much smaller parameters
(`ε₀ = 12` for `τ = 1`, `ε₀ = 32` for `τ = 1/2`). Numerical, for `ε₀ = 0.5`, `N ≤ 25` and budget `1.24`, the additive
cost in `prob_le_mixed` is below `δ = 0.01`. The worked example of the paper uses
threshold zero.
The results leave open whether failure is possible for `0 < τ ≤ √10 - 3` with
`τ ε₀ > 1/10`. For `√10 - 3 < τ ≤ 1` they leave open the range
`1/(10 τ) < ε₀ < 4000 / (τ + 3 - √10)`. They do not treat a negative threshold.
Numerical (a search that is not a proof): no failure was found for `0 < τ ≤ 0.16`
with two blocks and `ε₀ ≤ 1000`.

The imported `same_scales_fail_binary` uses a public threshold above one. Its module
also gives numerical examples in the binary range. Theorem 10 of arXiv 2402.06137v1
studies a related ratio for a given stopping index. Theorem 7 there gives a Rényi
bound independent of the number of checks for nonnegative queries, threshold at least
zero and `sq ≥ √3 sT`. The scales `2 / ε₀` and `4 / ε₀` satisfy its condition, so a
bound free of the number of checks is known here, with other constants. We did not find
the bound of `approx_inRange`, or a public comment on Theorem 1 of arXiv 2509.08804v1,
in the sources searched.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DPLean.GaussAT

/-! ### Estimates for a long prefix -/

private lemma inRange_tail_upper {x : ℝ} (hx : 0 < x) :
    Phi (-x) ≤ Real.exp (-(x ^ 2 / 2)) / 2 := by
  have h := gaussCall_nonneg x (Real.exp (x ^ 2 / 2))
  rw [gaussCall_eq hx] at h
  have e₁ : -(x ^ 2 / 2) / x + x / 2 = 0 := by field_simp; ring
  have e₂ : -(x ^ 2 / 2) / x - x / 2 = -x := by field_simp; ring
  rw [e₁, e₂] at h
  have h0 := Phi_neg 0
  rw [neg_zero] at h0
  rw [Real.exp_neg, inv_eq_one_div, div_right_comm, le_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma inRange_interval {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-((x + 1) ^ 2 / 2)) / 3 ≤ Phi (-x) - Phi (-(x + 1)) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Phi phi (show -(x + 1) < -x by linarith)
    continuous_Phi.continuousOn fun t _ => hasDerivAt_Phi t
  rw [show -x - -(x + 1) = 1 by ring, div_one] at h
  rw [← h, phi_eq, ← div_eq_inv_mul]
  apply div_le_div₀
  · exact (Real.exp_pos _).le
  · have hs : c ^ 2 ≤ (x + 1) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_neg (show c < 0 by linarith [hc.2]), abs_of_pos (by linarith : 0 < x + 1)]
      linarith [hc.1])
    exact Real.exp_le_exp.mpr (by linarith)
  · positivity
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩

private lemma inRange_tail_lower {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-((x + 1) ^ 2 / 2)) / 3 ≤ Phi (-x) :=
  (inRange_interval hx).trans (sub_le_self _ (Phi_pos _).le)

private lemma inRange_survive {b : ℝ} (hb : 0 < b) {n : ℕ}
    (hn : (n : ℝ) ≤ Real.exp (b ^ 2 / 2)) : 1 / 2 ≤ Phi b ^ n := by
  have h := one_add_mul_le_pow (a := Phi b - 1) (by linarith [Phi_pos b]) n
  rw [add_sub_cancel] at h
  have he := mul_le_mul hn (inRange_tail_upper hb) (Phi_pos _).le (Real.exp_pos _).le
  rw [← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Phi_neg] at he
  linarith

private lemma inRange_large_exp {b : ℝ} (hb : 250 ≤ b) :
    600 * b ^ 2 ≤ Real.exp (b - 1 / 2) := by
  have h : (250 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
  refine le_trans ?_ ((Real.pow_div_factorial_le_exp (b / 2) (by linarith) 5).trans
    (Real.exp_le_exp.mpr (by linarith)))
  norm_num [Nat.factorial]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg b)]

private lemma inRange_miss {b : ℝ} (hb : 250 ≤ b) {n : ℕ}
    (hn : Real.exp (b ^ 2 / 2) < (n : ℝ) + 1) :
    Phi (b - 2) ^ n ≤ Real.exp (-(100 * b ^ 2)) := by
  have hl : Real.exp (b ^ 2 / 2) / 2 ≤ (n : ℝ) := by
    nlinarith [Real.add_one_le_exp (b ^ 2 / 2)]
  have hp := mul_le_mul hl (inRange_tail_lower (show 0 ≤ b - 2 by linarith))
    (by positivity) (Nat.cast_nonneg n)
  rw [div_mul_div_comm, ← Real.exp_add, show b ^ 2 / 2 + -((b - 2 + 1) ^ 2 / 2) = b - 1 / 2
    by ring] at hp
  have hu : 100 * b ^ 2 ≤ (n : ℝ) * Phi (-(b - 2)) := by linarith [inRange_large_exp hb]
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hu))
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Phi_pos _).le
    (by linarith [Real.add_one_le_exp (-Phi (-(b - 2))), Phi_neg (b - 2)]) n

private lemma inRange_exponents {s t u : ℝ} (hs : 1000 ≤ s)
    (hu : 63 / 20 * s ≤ u) (hu' : u ≤ 16 / 5 * s)
    (hd : 1000 ≤ t + 3 * s - u) (ht : t ≤ s) :
    ∃ a b y : ℝ, b = t + a / 2 ∧ s / 4 ≤ b ∧ 0 ≤ a ∧ 0 ≤ y ∧ b - s ≤ y ∧
      (a + 1) ^ 2 / 2 + (y + 2) ^ 2 / 2 + 100 ≤ b ^ 2 / 2 ∧
      (a + 1) ^ 2 / 2 + (y + 2) ^ 2 / 2 + 100 + (5 / 2 * s ^ 2 + u * (b + 1)) ≤
        (a + 2 * s - 4) ^ 2 / 2 + (b + s - 2) ^ 2 / 2 := by
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 3 / 20 * s ≤ t := by linarith
  have h : ∃ a b y : ℝ, b = t + a / 2 ∧ s / 4 ≤ b ∧ 0 ≤ a ∧ a ≤ 2 * s ∧
      0 ≤ y ∧ y ≤ s ∧ b - s ≤ y ∧ 12 * s ≤ b ^ 2 - a ^ 2 - y ^ 2 ∧
      40 * s ≤ 2 * a * s + b * s + b ^ 2 / 2 - y ^ 2 / 2 - u * b := by
    rcases le_total t (s / 2) with hl | hl
    · let d := t + 3 * s - u
      have hd' : 1000 ≤ d := hd
      let a := 2 * t - d / 10
      let b := t + a / 2
      have ha : 0 ≤ a := by unfold a d; linarith
      have hb : s / 4 ≤ b := by unfold b a d; linarith
      refine ⟨a, b, 0, rfl, hb, ha, ?_, le_rfl, hs0, ?_, ?_, ?_⟩
      · unfold a; linarith
      · unfold b a; linarith
      · have h₁ : 50 ≤ b - a := by unfold b a; linarith
        have h₂ : s / 4 ≤ b + a := by linarith
        linarith [mul_le_mul h₁ h₂ (by positivity) (by linarith)]
      · have hx : s / 10 ≤ 19 / 10 * t - s / 4 + u / 20 := by linarith
        have hp := mul_le_mul hd' hx (by positivity) (by linarith)
        have hq := sq_nonneg d
        unfold b a d
        unfold d at hp hq
        linarith only [hp, hq, hs0]
    · let a := t + 9 / 20 * s
      let b := t + a / 2
      let y := 3 / 2 * t - 3 / 4 * s
      have hb : s / 4 ≤ b := by unfold b a; linarith
      refine ⟨a, b, y, rfl, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold a; linarith
      · unfold a; linarith
      · unfold y; linarith
      · unfold y; linarith
      · unfold y b a; linarith
      · unfold b a y
        linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht),
          mul_le_mul_of_nonneg_right hl hs0, mul_le_mul_of_nonneg_right hs hs0, hs0]
      · have hx := mul_le_mul_of_nonneg_right hu' (show 0 ≤ b by linarith)
        unfold b a at hx
        unfold b a y
        linarith only [hx, mul_le_mul_of_nonneg_right hl hs0, mul_le_mul_of_nonneg_right hs hs0, hs0]
  obtain ⟨a, b, y, he, hb, ha, ha', hy, hy', hby, hl, hg⟩ := h
  exact ⟨a, b, y, he, hb, ha, hy, hby, by linarith, by linarith⟩

private lemma inRange_budget {s b : ℝ} (hs : 1000 ≤ s) (hb : s / 4 ≤ b)
    {n : ℕ} (hn : (n : ℝ) ≤ Real.exp (b ^ 2 / 2)) :
    5 * (4 * s) ^ 2 / 32 + √5 / 2 * (4 * s) * √(Real.log ((n : ℝ) + 2)) ≤
      5 / 2 * s ^ 2 + √10 * s * (b + 1) := by
  have hb' : 250 ≤ b := by linarith
  have he : Real.exp (b ^ 2 / 2) * 3 ≤ Real.exp ((b + 1) ^ 2 / 2) := by
    rw [show (b + 1) ^ 2 / 2 = b ^ 2 / 2 + (b + 1 / 2) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b + 1 / 2)])
      (Real.exp_pos _).le
  have hl : Real.log ((n : ℝ) + 2) ≤ (b + 1) ^ 2 / 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [Real.one_le_exp (show 0 ≤ b ^ 2 / 2 by positivity)]
  have hr : √5 * √(Real.log ((n : ℝ) + 2)) ≤ √10 * (b + 1) / 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ s)]

private lemma inRange_margin {s b L U E : ℝ} (hs : 1000 ≤ s) (hb : s / 4 ≤ b)
    (hl : L + 100 ≤ b ^ 2 / 2) (hu : L + 100 + E ≤ U)
    (he : E ≤ 5 / 2 * s ^ 2 + √10 * s * (b + 1))
    {n : ℕ} (hn : Real.exp (b ^ 2 / 2) < (n : ℝ) + 1) :
    Real.exp E * (Real.exp (-(100 * b ^ 2)) + Real.exp (-U)) + 1 / ((n : ℝ) + 2) <
      Real.exp (-L) / 18 := by
  have hb' : 250 ≤ b := by linarith
  have hs' : s ≤ 4 * b := by linarith
  have he' : E ≤ 5 / 2 * (4 * b) ^ 2 + 4 * (4 * b) * (2 * b) := by
    refine he.trans ?_
    have h₁ : √10 ≤ 4 := Real.sqrt_le_iff.mpr (by norm_num)
    have h₂ : b + 1 ≤ 2 * b := by linarith
    gcongr
  have hd : 1 / ((n : ℝ) + 2) ≤ Real.exp (-(b ^ 2 / 2)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
  have hm : Real.exp (-L - 100) ≤ Real.exp (-L) / 101 := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num)
      (by linarith [Real.add_one_le_exp (100 : ℝ)])
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  have h₁ : E + -(100 * b ^ 2) ≤ -L - 100 := by linarith [sq_nonneg b]
  have h₂ : E + -U ≤ -L - 100 := by linarith
  have h₃ : -(b ^ 2 / 2) ≤ -L - 100 := by linarith
  linarith only [hm, Real.exp_le_exp.mpr h₁, Real.exp_le_exp.mpr h₂,
    hd.trans (Real.exp_le_exp.mpr h₃), Real.exp_pos (-L)]

/-! ### The event of stopping at the final check -/

private lemma inRange_cdf {s : ℝ≥0} (hs : 0 < s) (x : ℝ) :
    (gaussianReal 0 (s ^ 2)).real (Iic (s * x)) = Phi x := by
  have hs' : (0 : ℝ) < s := hs
  have h : (gaussianReal 0 1).map (fun y => (s : ℝ) * y) = gaussianReal 0 (s ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
  rw [measureReal_def, ← h, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have e : (fun y => (s : ℝ) * y) ⁻¹' Iic (s * x) = Iic x := by
    ext y
    exact mul_le_mul_iff_right₀ hs'
  rw [e]
  rfl

private lemma inRange_rectangle (sT sq : ℝ≥0) (n : ℕ) (A B C : Set ℝ) :
    (noise sT sq (n + 1)).real {ω | ω none ∈ A ∧
      (∀ i < Fin.last n, ω (some i) ∈ B) ∧ ω (some (Fin.last n)) ∈ C} =
      (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n *
        (gaussianReal 0 (sq ^ 2)).real C := by
  have e : {ω : Option (Fin (n + 1)) → ℝ | ω none ∈ A ∧
      (∀ i < Fin.last n, ω (some i) ∈ B) ∧ ω (some (Fin.last n)) ∈ C} =
      Set.pi univ fun o : Option (Fin (n + 1)) =>
        o.elim A fun i => if i < Fin.last n then B else C := by
    ext ω
    simp only [Set.mem_pi, mem_univ, forall_true_left, Option.forall, Option.elim, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h => ⟨?_, ?_⟩⟩
    · by_cases hi : i < Fin.last n
      · simpa only [ite_eq_left hi] using h.1 i hi
      · have hi' := not_ne_iff.mp (mt Fin.lt_last_iff_ne_last.mpr hi)
        simpa [hi'] using h.2
    · intro i hi
      simpa only [ite_eq_left hi] using h i
    · simpa using h (Fin.last n)
  rw [e, measureReal_def, noise, noisePi, Measure.pi_pi, Fintype.prod_option, Fin.prod_univ_castSucc]
  simp [measureReal_def, mul_assoc]

private lemma inRange_lower {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n : ℕ} {v : Fin (n + 1) → ℝ} {a b y : ℝ}
    (hp : ∀ i < Fin.last n, v i + sq * b ≤ sT * a)
    (hf : sT * (a + 1) ≤ v (Fin.last n) + sq * (y + 1)) :
    (Phi (-a) - Phi (-(a + 1))) * Phi b ^ n * Phi (-(y + 1)) ≤
      (prob sT sq v {some (Fin.last n)}).toReal := by
  let A := Ioc (sT * a) (sT * (a + 1))
  have hsub : {ω : Option (Fin (n + 1)) → ℝ | ω none ∈ A ∧
      (∀ i < Fin.last n, ω (some i) ∈ Iic (sq * b)) ∧
        ω (some (Fin.last n)) ∈ (Iic (sq * (y + 1)))ᶜ} ⊆
      {ω | stop v ω ∈ ({some (Fin.last n)} : Set _)} := by
    rintro ω ⟨⟨hl, hu⟩, ht, hj⟩
    have hj' : sq * (y + 1) < ω (some (Fin.last n)) := lt_of_not_ge hj
    refine stop_eq_some_iff.mpr ⟨by linarith, fun i hi => ?_⟩
    have hi' : ω (some i) ≤ sq * b := ht i hi
    linarith [hp i hi]
  have hle : (sT : ℝ) * a ≤ sT * (a + 1) := by gcongr; linarith
  have hA : (gaussianReal 0 (sT ^ 2)).real A = Phi (-a) - Phi (-(a + 1)) := by
    rw [show A = _ from (Iic_sdiff_Iic).symm,
      measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic,
      inRange_cdf hT, inRange_cdf hT, Phi_neg, Phi_neg]
    ring
  have h := measureReal_mono (μ := noise sT sq (n + 1)) hsub
  rw [inRange_rectangle, hA, inRange_cdf hq, probReal_compl_eq_one_sub measurableSet_Iic,
    inRange_cdf hq, ← Phi_neg] at h
  exact h

private lemma inRange_upper {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n : ℕ} {v : Fin (n + 1) → ℝ} {c x z : ℝ}
    (hp : ∀ i < Fin.last n, sT * c ≤ v i + sq * x)
    (hf : v (Fin.last n) + sq * z ≤ sT * c) :
    (prob sT sq v {some (Fin.last n)}).toReal ≤ Phi x ^ n + Phi (-c) * Phi (-z) := by
  have hsub : {ω | stop v ω ∈ ({some (Fin.last n)} : Set _)} ⊆
      {ω : Option (Fin (n + 1)) → ℝ | ω none ∈ (univ : Set ℝ) ∧
        (∀ i < Fin.last n, ω (some i) ∈ Iic (sq * x)) ∧ ω (some (Fin.last n)) ∈ (univ : Set ℝ)} ∪
      {ω : Option (Fin (n + 1)) → ℝ | ω none ∈ (Iic (sT * c))ᶜ ∧
        (∀ i < Fin.last n, ω (some i) ∈ (univ : Set ℝ)) ∧ ω (some (Fin.last n)) ∈ (Iic (sq * z))ᶜ} := by
    intro ω h
    obtain ⟨hj, ht⟩ := stop_eq_some_iff.mp (show stop v ω = some (Fin.last n) from h)
    by_cases hz : ω none ≤ sT * c
    · refine Or.inl ⟨mem_univ _, fun i hi => ?_, mem_univ _⟩
      change ω (some i) ≤ sq * x
      linarith [hp i hi, ht i hi]
    · refine Or.inr ⟨hz, fun _ _ => mem_univ _, ?_⟩
      change ¬ ω (some (Fin.last n)) ≤ sq * z
      linarith
  refine (measureReal_mono (μ := noise sT sq (n + 1)) hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [inRange_rectangle, inRange_rectangle, probReal_univ, one_mul, inRange_cdf hq,
    probReal_univ, mul_one, one_pow, mul_one, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, inRange_cdf hT, inRange_cdf hq, Phi_neg, Phi_neg]

private lemma inRange_prob_lower {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n : ℕ} {v : Fin (n + 1) → ℝ} {a b y : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 ≤ y) (hn : (n : ℝ) ≤ Real.exp (b ^ 2 / 2))
    (hp : ∀ i < Fin.last n, v i + sq * b ≤ sT * a)
    (hf : sT * (a + 1) ≤ v (Fin.last n) + sq * (y + 1)) :
    Real.exp (-((a + 1) ^ 2 / 2 + (y + 2) ^ 2 / 2)) / 18 ≤
      (prob sT sq v {some (Fin.last n)}).toReal := by
  have hi := inRange_interval ha
  have hj := inRange_tail_lower (show 0 ≤ y + 1 by linarith)
  rw [show y + 1 + 1 = y + 2 by ring] at hj
  have h := mul_le_mul hi (inRange_survive hb hn) (by norm_num)
    (le_trans (by positivity) hi)
  refine le_trans ?_ (inRange_lower hT hq hp hf)
  refine le_trans ?_ (mul_le_mul h hj (by positivity) (le_trans (by positivity) h))
  rw [neg_add, Real.exp_add]
  exact le_of_eq (by ring)

private lemma inRange_prob_upper {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n : ℕ} {v : Fin (n + 1) → ℝ} {b c z : ℝ}
    (hb : 250 ≤ b) (hc : 0 < c) (hz : 0 < z) (hn : Real.exp (b ^ 2 / 2) < (n : ℝ) + 1)
    (hp : ∀ i < Fin.last n, sT * c ≤ v i + sq * (b - 2))
    (hf : v (Fin.last n) + sq * z ≤ sT * c) :
    (prob sT sq v {some (Fin.last n)}).toReal ≤
      Real.exp (-(100 * b ^ 2)) + Real.exp (-(c ^ 2 / 2 + z ^ 2 / 2)) := by
  refine (inRange_upper hT hq hp hf).trans (add_le_add (inRange_miss hb hn) ?_)
  rw [neg_add, Real.exp_add]
  exact mul_le_mul ((inRange_tail_upper hc).trans (by linarith [Real.exp_pos (-(c ^ 2 / 2))]))
    ((inRange_tail_upper hz).trans (by linarith [Real.exp_pos (-(z ^ 2 / 2))]))
    (Phi_pos _).le (Real.exp_pos _).le

private lemma inRange_witness {ε₀ : ℝ≥0} (h0 : 0 < ε₀) {s τ a b y : ℝ}
    (hs : 1000 ≤ s) (he : (ε₀ : ℝ) = 4 * s) (ht : b = τ * s + a / 2)
    (hb : s / 4 ≤ b) (ha : 0 ≤ a) (hy : 0 ≤ y) (hby : b - s ≤ y)
    (hl : (a + 1) ^ 2 / 2 + (y + 2) ^ 2 / 2 + 100 ≤ b ^ 2 / 2)
    (hu : (a + 1) ^ 2 / 2 + (y + 2) ^ 2 / 2 + 100 + (5 / 2 * s ^ 2 + √10 * s * (b + 1)) ≤
      (a + 2 * s - 4) ^ 2 / 2 + (b + s - 2) ^ 2 / 2)
    {n : ℕ} (hn : (n : ℝ) ≤ Real.exp (b ^ 2 / 2)) (hn' : Real.exp (b ^ 2 / 2) < (n : ℝ) + 1)
    {q q' : Fin (n + 1) → ℝ} (hp : ∀ i < Fin.last n, q i = 0 ∧ q' i = 1)
    (hf : q (Fin.last n) = 1 ∧ q' (Fin.last n) = 0) :
    Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log ((n + 1 : ℕ) + 1 : ℝ))) *
      (prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) {some (Fin.last n)}).toReal +
      1 / ((n + 1 : ℕ) + 1 : ℝ) <
      (prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) {some (Fin.last n)}).toReal := by
  set sT : ℝ≥0 := 2 / ε₀ with hsT
  set sq : ℝ≥0 := 4 / ε₀ with hsq
  have hT : 0 < sT := by positivity
  have hq : 0 < sq := by positivity
  have hqr : (0 : ℝ) < sq := hq
  have hsc : (sq : ℝ) = 2 * sT := by rw [hsT, hsq]; push_cast; ring
  have hs1 : (sq : ℝ) * s = 1 := by
    have hs0 : 0 < s := by linarith
    rw [hsq]; push_cast; rw [he]; field_simp
  have hT1 : (sT : ℝ) * s = 1 / 2 := by rw [hsc] at hs1; linarith
  have hbase : (sq : ℝ) * b = τ + sT * a := by
    rw [ht, mul_add, mul_left_comm _ τ, hs1, hsc]
    ring
  have hP := inRange_prob_lower hT hq (v := fun i => q i - τ) ha (by linarith : 0 < b) hy hn
    (by intro i hi; rw [(hp i hi).1]; linarith)
    (by rw [hf.1]; linarith [mul_le_mul_of_nonneg_left hby hqr.le])
  have hQ := inRange_prob_upper hT hq (v := fun i => q' i - τ) (by linarith : 250 ≤ b)
    (by linarith : 0 < a + 2 * s - 4) (by linarith : 0 < b + s - 2) hn'
    (by intro i hi; rw [(hp i hi).2]; linarith)
    (by rw [hf.2]; linarith)
  have hE := inRange_budget hs hb hn
  rw [← he] at hE
  rw [show ((n + 1 : ℕ) + 1 : ℝ) = n + 2 by push_cast; ring]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul (Real.exp_le_exp.mpr hE) hQ
    ENNReal.toReal_nonneg (Real.exp_pos _).le) le_rfl) ?_
  exact (inRange_margin hs hb hl hu le_rfl hn').trans_le hP

/-- For every public threshold in `(√10 - 3, 1]` and every `ε₀ ≥ 4000 / (τ + 3 - √10)`,
two binary inputs with opposite changes violate the printed budget at `δ = 1 / (N + 1)`.
There are `N = n + 1` checks. The event is a stop at the last check. -/
theorem same_scales_fail_inRange {τ : ℝ} (ht : √10 - 3 < τ) (ht' : τ ≤ 1)
    {ε₀ : ℝ≥0} (hε : 4000 / (τ + 3 - √10) ≤ (ε₀ : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ ∃ q q' : Fin (n + 1) → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ) ∧ q' i ∈ ({0, 1} : Set ℝ) ∧ |q i - q' i| ≤ 1) ∧
      (∃ i j, q i < q' i ∧ q' j < q j) ∧ ∃ A : Set (Option (Fin (n + 1))),
      A = {some (Fin.last n)} ∧
      Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log ((n + 1 : ℕ) + 1 : ℝ))) *
        (prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) A).toReal + 1 / ((n + 1 : ℕ) + 1 : ℝ) <
        (prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) A).toReal := by
  have hd : 0 < τ + 3 - √10 := by linarith
  have h0 : 0 < ε₀ := show (0 : ℝ) < ε₀ from lt_of_lt_of_le (by positivity) hε
  let s := (ε₀ : ℝ) / 4
  have hs0 : 0 < s := by unfold s; positivity
  have hr : 63 / 20 ≤ √10 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr' : √10 ≤ 16 / 5 := Real.sqrt_le_iff.mpr (by norm_num)
  have hu := mul_le_mul_of_nonneg_right hr hs0.le
  have hu' := mul_le_mul_of_nonneg_right hr' hs0.le
  have hd' : 1000 ≤ τ * s + 3 * s - √10 * s := by
    unfold s
    linarith only [(div_le_iff₀ hd).mp hε]
  have ht1 : τ * s ≤ s := mul_le_of_le_one_left hs0.le ht'
  have hs : 1000 ≤ s := by linarith
  obtain ⟨a, b, y, he, hb, ha, hy, hby, hl, hg⟩ := inRange_exponents hs hu hu' hd' ht1
  let n := ⌊Real.exp (b ^ 2 / 2)⌋₊
  have hn : (n : ℝ) ≤ Real.exp (b ^ 2 / 2) := Nat.floor_le (by positivity)
  have hn' : Real.exp (b ^ 2 / 2) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn0 : 0 < n := by
    have h : (0 : ℝ) < n := by linarith [Real.one_le_exp (show 0 ≤ b ^ 2 / 2 by positivity)]
    exact_mod_cast h
  let q := fun i : Fin (n + 1) => if i < Fin.last n then (0 : ℝ) else 1
  let q' := fun i : Fin (n + 1) => if i < Fin.last n then (1 : ℝ) else 0
  refine ⟨n, hn0, q, q', ?_, ?_, {some (Fin.last n)}, rfl, ?_⟩
  · intro i
    by_cases hi : i < Fin.last n <;> norm_num [q, q', hi]
  · let i : Fin n := ⟨0, hn0⟩
    exact ⟨i.castSucc, Fin.last n, by simp [q, q']⟩
  · exact inRange_witness h0 hs (by unfold s; ring) he hb ha hy hby hl hg hn hn'
      (by intro i hi; simp [q, q', hi]) (by simp [q, q'])

/-! ### Tail ratios and the cutoff for the shared noise -/

private lemma inRange_density_le (x : ℝ) :
    phi x ≤ 2 / 5 * Real.exp (-(x ^ 2 / 2)) := by
  rw [phi_eq, neg_div]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← one_div, div_le_iff₀ (by positivity)]
  have h : 5 / 2 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d4])
  linarith

private lemma inRange_mills_deriv {c d x : ℝ} (hx : 0 < c + d * x) :
    HasDerivAt (fun t => Phi (-t) - phi t / (c + d * t))
      ((x * (c + d * x) + d - (c + d * x) ^ 2) * phi x / (c + d * x) ^ 2) x := by
  have hp : HasDerivAt (fun t => Phi (-t)) (-phi x) x := by
    refine ((hasDerivAt_Phi (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_
    rw [phi_neg]; ring
  have hl : HasDerivAt (fun t => c + d * t) d x := by
    simpa using ((hasDerivAt_id' x).const_mul d).const_add c
  refine (hp.sub ((hasDerivAt_phi x).div hl hx.ne')).congr_deriv ?_
  change -phi x - (-x * phi x * (c + d * x) - phi x * d) / (c + d * x) ^ 2 = _
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero 2 hx.ne')]
  ring

private lemma inRange_hazard {x B : ℝ} (hx : x ≤ B) (hb : 0 ≤ B) :
    phi x / Phi (-x) ≤ B + 1 := by
  rw [div_le_iff₀ (Phi_pos _)]
  rcases le_total x 0 with h | h
  · have h0 := Phi_neg 0
    rw [neg_zero] at h0
    have hp := Phi_strictMono.monotone (show 0 ≤ -x by linarith)
    have he : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [inRange_density_le x, mul_nonneg hb (Phi_pos (-x)).le]
  let f := fun t : ℝ => Phi (-t) - phi t / (1 + 1 * t)
  have hd := fun t (ht : 0 ≤ t) =>
    inRange_mills_deriv (show 0 < 1 + 1 * t by linarith)
  have hm : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [show deriv f t = _ from (hd t ht').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (phi_pos _).le) (sq_nonneg _)
  let t := x + 1
  have ht : 1 ≤ t := by unfold t; linarith
  have hft : 0 ≤ f t := by
    refine sub_nonneg.mpr (le_trans ?_ (mills_lt_Phi_neg (show 0 < t by linarith)).le)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht (phi_pos t).le]
  have hfx : 0 ≤ f x := hft.trans (hm h (by exact show 0 ≤ t by linarith) (by unfold t; linarith))
  have ht' := (div_le_iff₀ (show 0 < 1 + 1 * x by linarith)).mp (sub_nonneg.mp hfx)
  linarith [mul_le_mul_of_nonneg_right hx (Phi_pos (-x)).le]

private lemma inRange_mills_upper {x : ℝ} (hx : 0 ≤ x) :
    Phi (-x) ≤ phi x / (3 / 4 + 3 / 5 * x) := by
  let f := fun t : ℝ => Phi (-t) - phi t / (3 / 4 + 3 / 5 * t)
  have hd := fun t (ht : 0 ≤ t) =>
    inRange_mills_deriv (show 0 < 3 / 4 + 3 / 5 * t by linarith)
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [show deriv f t = _ from (hd t ht').deriv]
    exact div_nonneg (mul_nonneg (by nlinarith [sq_nonneg (t - 5 / 16)])
      (phi_pos _).le) (sq_nonneg _)
  let t := x + 2
  have ht : 2 ≤ t := by unfold t; linarith
  have hft : f t ≤ 0 := by
    refine sub_nonpos.mpr ((Phi_neg_lt_mills (by linarith : 0 < t)).le.trans ?_)
    exact div_le_div_of_nonneg_left (phi_pos _).le (by linarith) (by linarith)
  exact sub_nonpos.mp ((hm hx (by exact show 0 ≤ t by linarith) (by unfold t; linarith)).trans hft)

private lemma inRange_log_step {x B s d : ℝ} (hb : 0 ≤ B) (hs : 0 < s)
    (hd : 0 ≤ d) (hu : ∀ t ∈ Ioo x (x + s), t ≤ B + d * (t - x)) :
    Real.log (Phi (-x)) - Real.log (Phi (-(x + s))) ≤ s * (B + 1) + d * s ^ 2 / 2 := by
  let f := fun t : ℝ => Real.log (Phi (-t)) + (B + 1) * (t - x) + d * (t - x) ^ 2 / 2
  have hf (t : ℝ) : HasDerivAt f (-(phi t / Phi (-t)) + (B + 1) + d * (t - x)) t := by
    have h : HasDerivAt (fun y => Phi (-y)) (-phi t) t := by
      refine ((hasDerivAt_Phi (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
      rw [phi_neg]; ring
    have ht := (hasDerivAt_id' t).sub_const x
    refine (((h.log (Phi_pos _).ne').add (ht.const_mul (B + 1))).add
      ((((ht.pow 2).const_mul d)).div_const 2)).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn f (Icc x (x + s)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    linarith [inRange_hazard (hu t ht) (add_nonneg hb (mul_nonneg hd (sub_nonneg.mpr ht.1.le)))]
  have h := hm (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  unfold f at h
  linarith

private lemma inRange_hit_ratio {x B s : ℝ} (hx : x ≤ B) (hb : 0 ≤ B) (hs : 0 < s) :
    Phi (-(x - s)) ≤ Real.exp (2 * s * (B + 1) + s ^ 2 / 2) * Phi (-(x + s)) := by
  have h₁ := inRange_log_step (x := x - s) hb hs
    (show (0 : ℝ) ≤ 0 by norm_num) (fun t ht => by linarith [ht.2])
  have h₂ := inRange_log_step (x := x) hb hs zero_le_one (fun t _ => by linarith)
  rw [sub_add_cancel] at h₁
  rw [← Real.log_le_log_iff (Phi_pos _) (mul_pos (Real.exp_pos _) (Phi_pos _)),
    Real.log_mul (Real.exp_pos _).ne' (Phi_pos _).ne', Real.log_exp]
  linarith

private lemma inRange_chord {t u v A B r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : Real.exp u ≤ A) (hb : Real.exp v ≤ B) (hr : r ≤ (1 - t) * u + t * v) :
    Real.exp r ≤ (1 - t) * A + t * B := by
  have h := convexOn_exp.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul] at h
  exact ((Real.exp_le_exp.mpr hr).trans h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hb ht))

private lemma inRange_tail_poly {b : ℝ} (hb : 0 ≤ b) :
    Real.exp ((3 * b + 41 / 20) ^ 2 / 20 - b ^ 2 / 2) ≤ 5 / 2 * (3 / 4 + 3 / 5 * b) := by
  have he : Real.exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have h₁ : Real.exp (3 / 5) ≤ 15 / 8 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [← Real.exp_nat_mul, show (↑(5 : ℕ) : ℝ) * (3 / 5) = ↑(3 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 3).trans (by norm_num)
  have h₂ : Real.exp (9 / 5) ≤ 51 / 8 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by norm_num)
    rw [← Real.exp_nat_mul, show (↑(5 : ℕ) : ℝ) * (9 / 5) = ↑(9 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 9).trans (by norm_num)
  have h₃ : Real.exp (23 / 10) ≤ 87 / 8 := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by norm_num)
    rw [← Real.exp_nat_mul, show (↑(10 : ℕ) : ℝ) * (23 / 10) = ↑(23 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he 23).trans (by norm_num)
  rcases le_total b 3 with h | h
  · refine le_trans (inRange_chord (t := b / 3) (by positivity) (by linarith) h₁ h₂ ?_) ?_
    · nlinarith [sq_nonneg (b - 43 / 20)]
    · linarith
  rcases le_total b 6 with h' | h'
  · refine le_trans (inRange_chord (t := (b - 3) / 3) (by linarith) (by linarith) h₂ h₃ ?_) ?_
    · nlinarith [sq_nonneg (b - 269 / 60)]
    · linarith
  · refine le_trans (Real.exp_le_exp.mpr ?_) (h₃.trans (by linarith))
    nlinarith [sq_nonneg (b - 123 / 20)]

private lemma inRange_tail_budget {b : ℝ} (hb : 0 ≤ b) :
    Phi (-b) ≤ Real.exp (-((3 * b + 41 / 20) ^ 2 / 20)) := by
  refine (inRange_mills_upper hb).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  refine (inRange_density_le b).trans ?_
  have h := mul_le_mul_of_nonneg_left (inRange_tail_poly hb)
    (Real.exp_pos (-((3 * b + 41 / 20) ^ 2 / 20))).le
  rw [← Real.exp_add, show -((3 * b + 41 / 20) ^ 2 / 20) +
    ((3 * b + 41 / 20) ^ 2 / 20 - b ^ 2 / 2) = -(b ^ 2 / 2) by ring] at h
  linarith

/-! ### Conditioning on the shared noise -/

private noncomputable def inRange_cond {N : ℕ} (sq : ℝ≥0) (v : Fin N → ℝ)
    (A : Set (Option (Fin N))) (z : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N => gaussianReal 0 (sq ^ 2))
    {y | stop v (fun o => o.elim z y) ∈ A}

private lemma inRange_condition {N : ℕ} (sT sq : ℝ≥0) (v : Fin N → ℝ)
    (A : Set (Option (Fin N))) :
    Measurable (inRange_cond sq v A) ∧
    prob sT sq v A = ∫⁻ z, inRange_cond sq v A (sT * z) ∂gaussianReal 0 1 := by
  let f : ℝ × (Fin N → ℝ) → Option (Fin N) → ℝ := fun p o => o.elim p.1 p.2
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro o
    cases o with
    | none => exact measurable_fst
    | some i => exact (measurable_pi_apply i).comp measurable_snd
  let μ := Measure.pi fun _ : Fin N => gaussianReal 0 (sq ^ 2)
  have hm : noise sT sq N = ((gaussianReal 0 (sT ^ 2)).prod μ).map f := by
    unfold noise noisePi
    refine Measure.pi_eq fun B hB => ?_
    have he : f ⁻¹' (Set.pi univ B) = B none ×ˢ (Set.pi univ fun i => B (some i)) := by
      ext p
      simp [Set.mem_pi, Option.forall, f]
    unfold μ
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hB), he, Measure.prod_prod,
      Measure.pi_pi, Fintype.prod_option]
    rfl
  have ha := (measurableSet_stop_mem v A).preimage hf
  have hk : Measurable (inRange_cond sq v A) := measurable_measure_prodMk_left (ν := μ) ha
  refine ⟨hk, ?_⟩
  have hscale : (gaussianReal 0 1).map (fun z => (sT : ℝ) * z) = gaussianReal 0 (sT ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
  rw [prob, hm, Measure.map_apply hf (measurableSet_stop_mem v A), Measure.prod_apply ha, ← hscale]
  exact lintegral_map hk (show Measurable (fun z : ℝ => (sT : ℝ) * z) by fun_prop)

open Classical in
private lemma inRange_cond_sum {N : ℕ} (sq : ℝ≥0) (v : Fin N → ℝ)
    (A : Set (Option (Fin N))) (z : ℝ) :
    inRange_cond sq v A z = ∑ o ∈ A.toFinset, inRange_cond sq v {o} z := by
  let f := fun y : Fin N → ℝ => stop v (fun o => o.elim z y)
  have he : {y | f y ∈ A} = ⋃ o ∈ A.toFinset, {y | f y = o} := by ext; simp
  have hm : Measurable (fun (y : Fin N → ℝ) (o : Option (Fin N)) => o.elim z y) := by
    apply measurable_pi_iff.mpr
    intro o
    cases o with
    | none => exact measurable_const
    | some i => exact measurable_pi_apply i
  unfold inRange_cond
  rw [he]
  exact measure_biUnion_finset (f := fun o => {y | f y = o})
    (fun i _ j _ h => Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj))
    (fun o _ => (measurableSet_stop_eq v o).preimage hm)

private lemma inRange_cond_some {N : ℕ} (sq : ℝ≥0) (v : Fin N → ℝ) (t : Fin N) (z : ℝ) :
    inRange_cond sq v {some t} z =
      gaussianReal 0 (sq ^ 2) (Ici (z - v t)) *
        ∏ i ∈ Finset.univ.erase t, gaussianReal 0 (sq ^ 2) (if i < t then Iio (z - v i) else univ) := by
  let D := fun i : Fin N => if i = t then Ici (z - v t) else if i < t then Iio (z - v i) else univ
  have he : {y : Fin N → ℝ | stop v (fun o => o.elim z y) ∈ ({some t} : Set _)} =
      Set.pi univ D := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_singleton_iff, stop_eq_some_iff, Option.elim, Set.mem_pi,
      mem_univ, forall_true_left]
    constructor
    · rintro ⟨h, hp⟩ i
      by_cases hi : i = t
      · subst i; simp [D]; linarith
      by_cases ht : i < t
      · simp [D, hi, ht]; linarith [hp i ht]
      · simp [D, hi, ht]
    · intro h
      constructor
      · have h' := h t
        simp [D] at h'
        linarith
      · intro i hi
        have h' := h i
        simp [D, hi.ne, hi] at h'
        linarith
  rw [inRange_cond, he, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  congr 1
  · simp [D]
  · exact Finset.prod_congr rfl fun i hi => by simp [D, (Finset.mem_erase.mp hi).1]

private lemma inRange_Ici {sq : ℝ≥0} (hq : 0 < sq) (x : ℝ) :
    gaussianReal 0 (sq ^ 2) (Ici (sq * x)) = ENNReal.ofReal (Phi (-x)) := by
  let : NullSingletonClass (gaussianReal 0 (sq ^ 2)) :=
    nullSingletonClass_gaussianReal (by positivity)
  rw [← measure_congr Ioi_ae_eq_Ici, ← compl_Iic, ← ofReal_measureReal,
    probReal_compl_eq_one_sub measurableSet_Iic, inRange_cdf hq, Phi_neg]

private lemma inRange_cond_le {N : ℕ} {sq : ℝ≥0} (hq : 0 < sq) {s x B z τ : ℝ}
    (hs : 0 < s) (hstep : (sq : ℝ) * s = 1) (hz : (sq : ℝ) * x = z + τ)
    (hx : x ≤ B) (hB : 0 ≤ B) {q q' : Fin N → ℝ}
    (h : ∀ i, q i ∈ Icc (0 : ℝ) 1 ∧ q' i ∈ Icc (0 : ℝ) 1) (A : Set (Option (Fin N))) :
    inRange_cond sq (fun i => q i - τ) A z ≤
      ENNReal.ofReal (Real.exp (2 * s * (B + 1) + s ^ 2 / 2)) *
      inRange_cond sq (fun i => q' i - τ) A (z + 1) := by
  classical
  rw [inRange_cond_sum, inRange_cond_sum sq _ A (z + 1), Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  cases o with
  | none =>
    have hc : 1 ≤ ENNReal.ofReal (Real.exp (2 * s * (B + 1) + s ^ 2 / 2)) := by
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp
        (by positivity : 0 ≤ 2 * s * (B + 1) + s ^ 2 / 2))
    refine le_trans (measure_mono ?_) (le_mul_of_one_le_left' hc)
    intro y hy
    simp only [Set.mem_ofPred_eq, mem_singleton_iff, stop_eq_none_iff, Option.elim] at hy ⊢
    intro i
    linarith [hy i, (h i).1.1, (h i).2.2]
  | some t =>
    rw [inRange_cond_some, inRange_cond_some, ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_) zero_le zero_le
    · have ht : gaussianReal 0 (sq ^ 2) (Ici (sq * (x - s))) ≤
          ENNReal.ofReal (Real.exp (2 * s * (B + 1) + s ^ 2 / 2)) *
          gaussianReal 0 (sq ^ 2) (Ici (sq * (x + s))) := by
        rw [inRange_Ici hq, inRange_Ici hq, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (inRange_hit_ratio hx hB hs)
      refine le_trans (measure_mono (Ici_subset_Ici.mpr ?_)) (ht.trans
        (mul_le_mul_right (measure_mono (Ici_subset_Ici.mpr ?_)) _))
      · linarith [(h t).1.2]
      · linarith [(h t).2.1]
    · by_cases hi : i < t
      · simp only [ite_eq_left hi]
        exact measure_mono (Iio_subset_Iio (by linarith [(h i).1.1, (h i).2.2]))
      · simp [hi]

/-! ### Integrating the conditional bound -/

private lemma inRange_pdf_shift {b s z : ℝ} (hs : 0 < s) (hz : z ≤ b) :
    gaussianPDF 0 1 z ≤ ENNReal.ofReal (Real.exp (2 * s ^ 2 + 2 * s * b)) *
      gaussianPDF (-(2 * s)) 1 z := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hz hs.le])) (by positivity)

private lemma inRange_integrate {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ z, f z ≤ 1) {b s e : ℝ} (hs : 0 < s)
    (h : ∀ z ≤ b, f z ≤ ENNReal.ofReal (Real.exp e) * g (z + 2 * s)) :
    (∫⁻ z, f z ∂gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (2 * s ^ 2 + 2 * s * b + e)) *
      (∫⁻ z, g z ∂gaussianReal 0 1) + ENNReal.ofReal (Phi (-b)) := by
  let g' := fun z => g (z + 2 * s)
  have hg' : Measurable g' := hg.comp (by fun_prop : Measurable fun z : ℝ => z + 2 * s)
  have hmap : (∫⁻ z, g z ∂gaussianReal 0 1) = ∫⁻ z, g' z ∂gaussianReal (-(2 * s)) 1 := by
    rw [← zero_sub (2 * s), ← gaussianReal_map_sub_const, lintegral_map hg' (by fun_prop)]
    simp [g']
  have ht : ENNReal.ofReal (Phi (-b)) = ∫⁻ z, (Ioi b).indicator 1 z ∂gaussianReal 0 1 := by
    rw [lintegral_indicator_one measurableSet_Ioi, ← compl_Iic, ← ofReal_measureReal,
      probReal_compl_eq_one_sub measurableSet_Iic, Phi_neg]
    rfl
  have hi : Measurable ((Ioi b).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Ioi
  rw [hmap, ht, gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hi,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hg'),
    ← lintegral_add_right _ ((measurable_gaussianPDF _ _).mul hi)]
  apply lintegral_mono
  intro z
  simp only [Pi.mul_apply]
  by_cases hz : z ≤ b
  · refine le_add_right (le_trans (mul_le_mul (inRange_pdf_shift hs hz) (h z hz) zero_le zero_le) ?_)
    rw [Real.exp_add (2 * s ^ 2 + 2 * s * b) e, ENNReal.ofReal_mul (Real.exp_pos _).le]
    unfold g'
    exact le_of_eq (by ac_rfl)
  · rw [indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge hz)), Pi.one_apply, mul_one]
    exact le_add_left (mul_le_of_le_one_right' (hf1 z))

private lemma inRange_cutoff {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1 / 2) :
    ∃ b : ℝ, 0 ≤ b ∧ 3 * b + 41 / 20 = 2 * √5 * √(Real.log (1 / δ)) ∧ Phi (-b) ≤ δ := by
  have hlog : 1 / 2 ≤ Real.log (1 / δ) := by
    have h₂ : 2 ≤ 1 / δ := (le_div_iff₀ hd).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h₂, Real.log_two_gt_d9]
  let b := (2 * √5 * √(Real.log (1 / δ)) - 41 / 20) / 3
  have he : 3 * b + 41 / 20 = 2 * √5 * √(Real.log (1 / δ)) := by unfold b; ring
  have hs : (3 * b + 41 / 20) ^ 2 / 20 = Real.log (1 / δ) := by
    rw [he, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.sq_sqrt (by linarith : 0 ≤ Real.log (1 / δ))]
    ring
  have hb : 0 ≤ b := by
    have hp : 0 ≤ 3 * b + 41 / 20 := by rw [he]; positivity
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le hp]
  refine ⟨b, hb, he, (inRange_tail_budget hb).trans ?_⟩
  rw [hs, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

private lemma inRange_compare {N : ℕ} {τ b s : ℝ} (ht : 0 ≤ τ) (hb : 0 ≤ b) (hs : 0 < s)
    {sT sq : ℝ≥0} (hq : 0 < sq) (hscale : (sq : ℝ) = 2 * sT) (hstep : (sq : ℝ) * s = 1)
    {q q' : Fin N → ℝ} (h : ∀ i, q i ∈ Icc (0 : ℝ) 1 ∧ q' i ∈ Icc (0 : ℝ) 1)
    (A : Set (Option (Fin N))) :
    prob sT sq (fun i => q i - τ) A ≤
      ENNReal.ofReal (Real.exp (2 * s ^ 2 + 2 * s * b + (2 * s * (τ * s + b / 2 + 1) + s ^ 2 / 2))) *
        prob sT sq (fun i => q' i - τ) A + ENNReal.ofReal (Phi (-b)) := by
  obtain ⟨hf, hp⟩ := inRange_condition sT sq (fun i => q i - τ) A
  obtain ⟨hg, hp'⟩ := inRange_condition sT sq (fun i => q' i - τ) A
  rw [hp, hp']
  refine inRange_integrate (hf.comp (by fun_prop : Measurable fun z : ℝ => (sT : ℝ) * z))
    (hg.comp (by fun_prop : Measurable fun z : ℝ => (sT : ℝ) * z)) (fun _ => prob_le_one) hs ?_
  intro z hz
  have he : (sq : ℝ) * (τ * s + z / 2) = sT * z + τ := by
    rw [mul_add, mul_left_comm _ τ, hstep, hscale]
    ring
  have ha : (sT : ℝ) * (z + 2 * s) = sT * z + 1 := by rw [hscale] at hstep; linarith
  simp only [Function.comp_apply, ha]
  exact inRange_cond_le hq hs hstep he (by linarith) (by positivity) h A

/-- Any number of queries with values in `[0,1]`, a nonnegative public threshold,
positive `ε₀` and `0 < δ ≤ 1/2`. At threshold zero the budget saves `ε₀ / 80`
relative to the printed expression. -/
theorem approx_inRange {N : ℕ} {τ : ℝ} (ht : 0 ≤ τ) {ε₀ : ℝ≥0} (h0 : 0 < ε₀)
    {q q' : Fin N → ℝ} (h : ∀ i, q i ∈ Icc (0 : ℝ) 1 ∧ q' i ∈ Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1 / 2)
    (he : 5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / δ)) +
      τ * ε₀ ^ 2 / 8 - ε₀ / 80 ≤ ε) (A : Set (Option (Fin N))) :
    prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) A ≤ ENNReal.ofReal (Real.exp ε) *
      prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) A + ENNReal.ofReal δ := by
  obtain ⟨b, hb, heq, htail⟩ := inRange_cutoff hd hu
  let s := (ε₀ : ℝ) / 4
  have hs : 0 < s := by unfold s; positivity
  have hscale : ((4 / ε₀ : ℝ≥0) : ℝ) = 2 * ((2 / ε₀ : ℝ≥0) : ℝ) := by push_cast; ring
  have hstep : ((4 / ε₀ : ℝ≥0) : ℝ) * s = 1 := by unfold s; push_cast; field_simp
  refine (inRange_compare ht hb hs (by positivity) hscale hstep h A).trans
    (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
      (ENNReal.ofReal_le_ofReal htail))
  unfold s
  linarith only [he, congrArg (fun x : ℝ => x * ε₀) heq]

/-- For queries in `[0,1]`, `τ ≥ 0`, `ε₀ > 0` and `0 < δ ≤ 1/2`, a violation at the
printed budget requires `τ ε₀ > 1/10`, regardless of the lengths of the blocks. -/
theorem inRange_failure_requires {N : ℕ} {τ : ℝ} (ht : 0 ≤ τ) {ε₀ : ℝ≥0} (h0 : 0 < ε₀)
    {q q' : Fin N → ℝ} (h : ∀ i, q i ∈ Icc (0 : ℝ) 1 ∧ q' i ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1 / 2) {A : Set (Option (Fin N))}
    (hfail : Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / δ))) *
      (prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) A).toReal + δ <
      (prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) A).toReal) :
    1 / 10 < τ * ε₀ := by
  by_contra! hsmall
  let ε := 5 * (ε₀ : ℝ) ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (1 / δ))
  have he : ε + τ * (ε₀ : ℝ) ^ 2 / 8 - ε₀ / 80 ≤ ε := by
    linarith [mul_le_mul_of_nonneg_right hsmall (NNReal.coe_nonneg ε₀)]
  have hp := approx_inRange ht h0 h hd hu he A
  have hr := ENNReal.toReal_mono (by unfold prob; finiteness) hp
  rw [ENNReal.toReal_add (by unfold prob; finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hd.le] at hr
  exact hfail.not_ge hr

end DPLean.GaussAT
