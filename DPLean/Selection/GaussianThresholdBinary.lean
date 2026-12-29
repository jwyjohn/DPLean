import DPLean.Selection.GaussianAboveThreshold

/-!
# Gaussian AboveThreshold on binary queries

## Reading of arXiv 2509.08804v1, Algorithm 1 and Theorem 1 (not in Lean)

| Choice | Meaning |
| --- | --- |
| Adjacency | Binary lists of length `N` with `abs (q i - q' i) ≤ 1`. Changes may have both signs. |
| Observer | The least index with a positive answer, or `none` if all checks fail. Ties count as positive. |
| Sampling | One shared threshold noise and fresh query noises, all independent centered Gaussians. |
| Standard deviations | `2 / ε₀` for the public threshold and `4 / ε₀` for each query. |
| Query input | `v i = q i - τ` for public threshold `τ`. Theorem 1 of the paper has no condition on the threshold; the worked example of the paper uses the threshold `0`. |
| Construction | Two nonempty blocks. The values are zero then one on one input and one then zero on the other. |

## Results

The inequality as printed fails for these parameters and this reading.
`same_scales_fail_binary` gives, for every `ε₀ > 0` and all sufficiently large `N`, a public
threshold `τ = binaryThreshold ε₀ N > 1`, two adjacent lists as above and an event `A`.
At `δ = 1 / (N + 1)` and `ε = 5 ε₀² / 32 + (√5 / 2) ε₀ √(log (N + 1))`,
the probabilities satisfy `exp ε * P'(A) + δ < P(A)`.
`binaryThreshold_tendsto` proves that for each `ε₀ > 0` this choice of threshold tends to infinity.

`approx_mixed_lower_bounded` holds for any number `N` of checks, any positive standard
deviations `sT, sq`, and real lists with `|v i - v' i| ≤ 1` and `-c ≤ v i` for every index.
For any `k : ℕ`, real `a, c`, and `0 < δ ≤ 1`, put `μ = √(1/sT² + 4/sq²)`.
For every `ε ≥ μ²/2 + μ √(2 log ((k+1)/δ))` and every output set `S`,
`P(S) ≤ exp ε * P'(S) + δ + Φ(-a) + Φ((sT a + c)/sq)^k`.

## Proof

Set `s = ε₀ / 4` and choose `b` by `N Φ(-b) = 2`. The threshold is `(21b/40 + s/20)/s`.
Choose the suffix length `m` so that
`m Φ(-(b - 9s/10))` lies between two and three. The event is a stop in the suffix.
For the lower bound, restrict the threshold noise in standard units to an interval
starting at `19b/20`. For the upper bound, split at `19b/20 + 9s/5`. Below the split
all prefix noises must be low. Above it, a suffix noise must also be high.
The Gaussian tail shift bounds both costs. A Mills bound controls the printed budget.

For the uniform bound, apply `approx_mixed` to at most `k` checks. A run can reach later
checks only if the threshold noise exceeds `sT a` or every prefix noise is below `sT a + c`.

## Scope and prior art (not in Lean here)

At the stated scales, `ε₀ > 0` and `0 < δ ≤ 1/(N+1)`, the imported `approx_same_scales`
gives the printed constants for changes in one direction. For mixed directions,
`approx_mixed_scales` gives a valid budget `ε₀²/4 + √2 ε₀ √(log (1/δ))`.
The small runs in the paper use different parameters. Numerical, for `ε₀ = 0.5`,
`ε = 1.24` and `N ≤ 25`, the additive cost of `prob_le_mixed` is below `δ = 0.01`.
No explicit cutoff for `N` is proved here. The proof uses `b ≥ 30`, so its cutoff is above `10¹⁹⁷`;
numerical, for `ε₀ = 4` its conditions need `N` of about `10^86600`. Numerical, the inequality
already fails for much smaller `N` (for `ε₀ = 4`, the public threshold `3` and blocks of `10⁸` and
`10⁵` checks, the excess `P(A) - exp ε * P'(A)` is about `2.58 δ`).

No theorem here treats a public threshold in `[0, 1]`. Numerical (two independent programs,
not in Lean): the inequality as printed also fails for some parameters of this case.
For the public threshold `1`, `ε₀ = 12`, blocks of `10⁹` and `10³` checks and `δ = 1/(N+1)`,
the excess `P(A) - exp ε * P'(A)` is about `1.49 δ`. For the threshold `1/2`, `ε₀ = 32` and
blocks of `5 * 10¹⁴` and `3` checks it is about `5.2 δ`. These `ε₀` are far from the experiments
of the paper. For the threshold `0` the printed inequality holds for queries in `[0,1]`
(`approx_inRange` in `DPLean/Selection/GaussianThresholdInRange.lean`).

The imported `same_scales_fail_mixed` uses real queries. Theorem 7 of
arXiv 2402.06137v1 (credited there to Zhu and Wang) gives a Rényi bound that is also free of the
number of checks, for nonnegative queries, a public threshold `≥ 0` and `sq ≥ √3 sT`.
Theorem 10 there gives an ex-post bound for queries with values in a bounded interval; it
depends on the stopping time. The prefix estimate follows easily from truncating the run
and applying `approx_mixed`. We did not find the binary failure
for Theorem 1 of arXiv 2509.08804v1 in the public sources searched. The search of the prover named the DiPApprox artifact;
the independent audit of this file did not check that artifact.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean.GaussAT

private lemma binary_shift {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Phi (-(x + d)) ≤ Real.exp (-(d * x)) * Phi (-x) := by
  have h := gaussCall_nonneg d (Real.exp (d * (x + d) - d ^ 2 / 2))
  rw [gaussCall_eq hd] at h
  have e₁ : -(d * (x + d) - d ^ 2 / 2) / d + d / 2 = -x := by field_simp; ring
  have e₂ : -(d * (x + d) - d ^ 2 / 2) / d - d / 2 = -(x + d) := by field_simp; ring
  rw [e₁, e₂] at h
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Phi_pos _).le) (sub_nonneg.1 h)
  nlinarith [sq_nonneg d]

private lemma binary_shift_back {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Real.exp (d * (x - d)) * Phi (-x) ≤ Phi (-(x - d)) := by
  have h := binary_shift hd (x - d)
  rw [sub_add_cancel, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm] at h
  exact h

private lemma binary_no_hit (x : ℝ) (k : ℕ) :
    Phi x ^ k ≤ Real.exp (-(k * Phi (-x))) := by
  rw [show -(k * Phi (-x)) = (k : ℝ) * -Phi (-x) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Phi_pos _).le (by linarith [Real.add_one_le_exp (-Phi (-x)), Phi_neg x]) k

private lemma binary_union_bound (x : ℝ) (k : ℕ) :
    1 - Phi x ^ k ≤ k * Phi (-x) := by
  have h := one_add_mul_le_pow (a := Phi x - 1) (by linarith [Phi_pos x]) k
  rw [add_sub_cancel] at h
  rw [Phi_neg]
  linarith

private lemma binary_quantiles :
    Tendsto (fun N : ℕ => -probit (2 / (N : ℝ))) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Phi (probit (2 / (N : ℝ))) = 2 := by
  have he : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ∧ Phi (probit (2 / N)) = 2 / N := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have h : (3 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨by linarith, Phi_probit (by positivity) ((div_lt_one (by linarith)).2 (by linarith))⟩
  constructor
  · refine tendsto_atTop.2 fun a => ?_
    filter_upwards [he, (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show 0 < Phi (-a) / 2 by exact half_pos (Phi_pos _)))] with N hN h
    have : Phi (probit (2 / N)) ≤ Phi (-a) := by
      rw [hN.2, show (2 : ℝ) / N = 2 * (1 / (N : ℝ)) by ring]
      linarith
    linarith [Phi_strictMono.le_iff_le.mp this]
  · filter_upwards [he] with N h
    rw [h.2, mul_div_cancel₀ _ h.1.ne']

/-- Choose the suffix length by the expected number of noise values above its cutoff. -/
private lemma binary_split {N : ℕ} {b s : ℝ} (hs : 0 < s) (hbs : 20 * s ≤ b)
    (hsb : 200 ≤ s * b) (hN : (N : ℝ) * Phi (-b) = 2) :
    ∃ n m : ℕ, N = n + m ∧ 1 ≤ (n : ℝ) * Phi (-b) ∧ (n : ℝ) * Phi (-b) ≤ 2 ∧
      2 ≤ (m : ℝ) * Phi (-(b - 9 / 10 * s)) ∧ (m : ℝ) * Phi (-(b - 9 / 10 * s)) ≤ 3 := by
  set p := Phi (-(b - 9 / 10 * s))
  have hp : 0 < p := Phi_pos _
  have hp1 : p < 1 := Phi_lt_one _
  let m := ⌈2 / p⌉₊
  have hl : 2 ≤ (m : ℝ) * p := (div_le_iff₀ hp).1 (Nat.le_ceil _)
  have hu : (m : ℝ) * p ≤ 3 := by
    have h : (m : ℝ) - 1 < 2 / p := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / p)]
    linarith [(lt_div_iff₀ hp).1 h]
  have h3 : 3 * Phi (-b) ≤ p := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Phi_pos _).le)
      (binary_shift_back (by positivity : 0 < 9 / 10 * s) b)
    exact le_trans (by nlinarith) (Real.add_one_le_exp _)
  have hm : (m : ℝ) * Phi (-b) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)]
  have hmn : m ≤ N := by
    have h : (m : ℝ) ≤ N := le_of_mul_le_mul_right (by linarith) (Phi_pos (-b))
    exact_mod_cast h
  refine ⟨N - m, m, (Nat.sub_add_cancel hmn).symm, ?_, ?_, hl, hu⟩
  · rw [Nat.cast_sub hmn]; linarith
  · rw [Nat.cast_sub hmn]; linarith [mul_nonneg (Nat.cast_nonneg m) (Phi_pos (-b)).le]

private lemma binary_exp_small {x : ℝ} (hx : 7 ≤ x) : Real.exp (-x) ≤ 1 / 8 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])

private lemma binary_lower_estimate {s b : ℝ} {n m : ℕ} (hs : 0 < s) (hsb : 200 ≤ s * b)
    (hn : (n : ℝ) * Phi (-b) ≤ 2) (hm : 2 ≤ (m : ℝ) * Phi (-(b - 9 / 10 * s))) :
    1 / 4 * Phi (-(19 / 20 * b)) ≤
      (Phi (-(19 / 20 * b)) - Phi (-(19 / 20 * b + s / 10))) * Phi (b + s / 20) ^ n *
        (1 - Phi (b - 9 / 10 * s) ^ m) := by
  have hG := Phi_pos (-(19 / 20 * b))
  have ha : 3 / 4 * Phi (-(19 / 20 * b)) ≤
      Phi (-(19 / 20 * b)) - Phi (-(19 / 20 * b + s / 10)) := by
    have h := binary_shift (by positivity : 0 < s / 10) (19 / 20 * b)
    have he := binary_exp_small (x := s / 10 * (19 / 20 * b)) (by linarith)
    linarith [mul_le_mul_of_nonneg_right he hG.le]
  have hp : 3 / 4 ≤ Phi (b + s / 20) ^ n := by
    have h := binary_shift (by positivity : 0 < s / 20) b
    have he := binary_exp_small (x := s / 20 * b) (by linarith)
    have ht := h.trans (mul_le_mul_of_nonneg_right he (Phi_pos _).le)
    linarith [binary_union_bound (b + s / 20) n, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
  have hq : 3 / 4 ≤ 1 - Phi (b - 9 / 10 * s) ^ m := by
    have h := (binary_no_hit (b - 9 / 10 * s) m).trans (Real.exp_le_exp.mpr (neg_le_neg hm))
    have he : 4 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, ← one_div] at h
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) he]
  calc _ ≤ 3 / 4 * Phi (-(19 / 20 * b)) * (3 / 4) * (3 / 4) := by linarith
    _ ≤ _ := mul_le_mul (mul_le_mul ha hp (by norm_num) (by linarith)) hq (by norm_num)
      (mul_nonneg (by linarith) (by linarith))

private lemma binary_upper_estimate {s b : ℝ} {n m : ℕ} (hs : 0 < s) (hbs : 20 * s ≤ b)
    (hn : 1 ≤ (n : ℝ) * Phi (-b)) (hm : (m : ℝ) * Phi (-(b - 9 / 10 * s)) ≤ 3) :
    Phi (b - s / 20) ^ n + Phi (-(19 / 20 * b + 9 / 5 * s)) * (1 - Phi (b + 19 / 20 * s) ^ m) ≤
      Real.exp (-Real.exp (s / 20 * (b - s / 20))) +
        Phi (-(19 / 20 * b)) * (3 * Real.exp (-(17 / 5 * s * b))) := by
  apply add_le_add
  · refine (binary_no_hit _ _).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have h := binary_shift_back (by positivity : 0 < s / 20) b
    have he := Real.exp_pos (s / 20 * (b - s / 20))
    linarith [mul_le_mul_of_nonneg_left hn he.le, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
  · have h := binary_shift (by positivity : 0 < 37 / 20 * s) (b - 9 / 10 * s)
    rw [show b - 9 / 10 * s + 37 / 20 * s = b + 19 / 20 * s by ring] at h
    have he := Real.exp_pos (-(37 / 20 * s * (b - 9 / 10 * s)))
    have ht : 1 - Phi (b + 19 / 20 * s) ^ m ≤ 3 * Real.exp (-(37 / 20 * s * (b - 9 / 10 * s))) := by
      linarith [binary_union_bound (b + 19 / 20 * s) m, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left hm he.le]
    have ha := binary_shift (by positivity : 0 < 9 / 5 * s) (19 / 20 * b)
    refine (mul_le_mul ha ht (sub_nonneg.mpr (pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le))
      (mul_nonneg (Real.exp_pos _).le (Phi_pos _).le)).trans ?_
    rw [mul_comm _ (Phi _), mul_assoc, mul_left_comm (Real.exp _) (3 : ℝ), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hbs hs.le])) (by norm_num)) (Phi_pos _).le

private lemma binary_large_levels {s : ℝ} (hs : 0 < s) :
    ∀ᶠ b : ℝ in atTop, 30 ≤ b ∧ 20 * s ≤ b ∧ 200 ≤ s * b ∧
      5 / 2 * s ^ 2 + 48 ≤ 2 / 25 * s * b ∧ b ^ 2 ≤ Real.exp (s / 20 * (b - s / 20)) := by
  have h₁ : Tendsto (fun b : ℝ => s * b) atTop atTop := tendsto_id.const_mul_atTop hs
  have h₂ : Tendsto (fun b : ℝ => 2 / 25 * s * b) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  have h₃ := (isLittleO_pow_exp_pos_mul_atTop (k := 2) (b := s / 20) (by positivity)).def
    (c := Real.exp (-(s / 20 * (s / 20)))) (by positivity)
  filter_upwards [eventually_ge_atTop 30, eventually_ge_atTop (20 * s), h₁.eventually (eventually_ge_atTop 200),
    h₂.eventually (eventually_ge_atTop (5 / 2 * s ^ 2 + 48)), h₃] with b hb ht h₁ h₂ h₃
  refine ⟨hb, ht, h₁, h₂, ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.exp_add,
    show -(s / 20 * (s / 20)) + s / 20 * b = s / 20 * (b - s / 20) by ring] at h₃
  exact h₃

private lemma binary_mills {b : ℝ} (hb : 30 ≤ b) :
    4 * Real.exp (-(55 / 100 * b ^ 2)) ≤ Phi (-b) := by
  refine le_trans ?_ (mills_lt_Phi_neg (by linarith : 0 < b)).le
  have hpi : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have hpi0 : 0 < √(2 * Real.pi) := by positivity
  have h1 : 24 * b ≤ Real.exp (5 / 100 * b ^ 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (5 / 100 * b ^ 2) (by positivity) 2)
    have h3 : (27000 : ℝ) ≤ b ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num) hb 3
      norm_num at h
      exact h
    have : 24 * b ≤ b * b ^ 3 / 800 := by nlinarith
    simp only [Nat.factorial]
    push_cast
    nlinarith
  have h2 : (24 * b)⁻¹ * 4 ≤ b / (1 + b ^ 2) * (√(2 * Real.pi))⁻¹ := by
    rw [inv_mul_eq_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + b ^ 2) * √(2 * Real.pi) ≤ (1 + b ^ 2) * 3 := by gcongr
    nlinarith
  calc 4 * Real.exp (-(55 / 100 * b ^ 2)) =
        (Real.exp (5 / 100 * b ^ 2))⁻¹ * 4 * Real.exp (-b ^ 2 / 2) := by
          rw [← Real.exp_neg, mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring
    _ ≤ (24 * b)⁻¹ * 4 * Real.exp (-b ^ 2 / 2) := by gcongr
    _ ≤ b / (1 + b ^ 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) := by gcongr
    _ = _ := by rw [phi_eq, mul_assoc]

private lemma binary_budget {s b : ℝ} {N : ℕ} (hs : 0 < s) (hb : 30 ≤ b)
    (hN : (N : ℝ) * Phi (-b) = 2) :
    5 * (4 * s) ^ 2 / 32 + √5 / 2 * (4 * s) * √(Real.log (N + 1 : ℝ)) ≤
      5 / 2 * s ^ 2 + 83 / 25 * s * b := by
  have hlog : Real.log (N + 1 : ℝ) ≤ 55 / 100 * b ^ 2 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h := mul_le_mul_of_nonneg_left (binary_mills hb) (Nat.cast_nonneg N)
    rw [hN, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
    have h1 := Real.add_one_le_exp (55 / 100 * b ^ 2)
    nlinarith
  have hroot : √5 * √(Real.log (N + 1 : ℝ)) ≤ 166 / 100 * b := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hroot hs.le]

private lemma binary_margin {s b : ℝ} {N : ℕ} (hb : 30 ≤ b) (ht : 20 * s ≤ b)
    (h₁ : 5 / 2 * s ^ 2 + 48 ≤ 2 / 25 * s * b) (h₂ : b ^ 2 ≤ Real.exp (s / 20 * (b - s / 20)))
    (hN : (N : ℝ) * Phi (-b) = 2) :
    Real.exp (5 / 2 * s ^ 2 + 83 / 25 * s * b) * (Real.exp (-Real.exp (s / 20 * (b - s / 20))) +
      Phi (-(19 / 20 * b)) * (3 * Real.exp (-(17 / 5 * s * b)))) + 1 / (N + 1 : ℝ) <
        1 / 4 * Phi (-(19 / 20 * b)) := by
  set G := Phi (-(19 / 20 * b))
  have hG : 0 < G := Phi_pos _
  have htail : 8 * Phi (-b) ≤ G := by
    have h := binary_shift_back one_pos b
    have he : 8 ≤ Real.exp (1 * (b - 1)) := by linarith [Real.add_one_le_exp (1 * (b - 1))]
    exact ((mul_le_mul_of_nonneg_right he (Phi_pos _).le).trans h).trans (Phi_strictMono.monotone (by linarith))
  have hd : 1 / (N + 1 : ℝ) < Phi (-b) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Phi_pos (-b)]
  set E := 5 / 2 * s ^ 2 + 83 / 25 * s * b
  have hp : Real.exp E * Real.exp (-Real.exp (s / 20 * (b - s / 20))) ≤ Phi (-b) / 4 := by
    have hE : E ≤ 45 / 100 * b ^ 2 := by
      unfold E
      linarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ b), sq_nonneg b]
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (show E + -Real.exp (s / 20 * (b - s / 20)) ≤ -(55 / 100 * b ^ 2)
      by linarith)).trans (by linarith [binary_mills hb])
  have hq : Real.exp E * (G * (3 * Real.exp (-(17 / 5 * s * b)))) ≤ G * (1 / 16) := by
    rw [mul_left_comm, mul_left_comm (Real.exp E) (3 : ℝ), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ hG.le
    have hE : E + -(17 / 5 * s * b) ≤ -48 := by unfold E; linarith
    have he : Real.exp (-48) ≤ 1 / 48 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (48 : ℝ)])
    linarith [(Real.exp_le_exp.mpr hE).trans he]
  rw [mul_add]
  linarith

/-! ### Two blocks of independent checks -/

private lemma binary_normal_cdf {s : ℝ≥0} (hs : 0 < s) (x : ℝ) :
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

private lemma binary_rectangle (sT sq : ℝ≥0) (n m : ℕ) (A B C : Set ℝ) :
    (noise sT sq (n + m)).real {ω | (ω none ∈ A ∧ ∀ i, i.val < n → ω (some i) ∈ B) ∧
      ∀ i, n ≤ i.val → ω (some i) ∈ C} =
      (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n *
        (gaussianReal 0 (sq ^ 2)).real C ^ m := by
  have e : {ω : Option (Fin (n + m)) → ℝ | (ω none ∈ A ∧ ∀ i, i.val < n → ω (some i) ∈ B) ∧
      ∀ i, n ≤ i.val → ω (some i) ∈ C} =
      Set.pi univ fun o : Option (Fin (n + m)) => o.elim A fun i => if i.val < n then B else C := by
    ext ω
    simp only [Set.mem_pi, mem_univ, forall_true_left, Option.forall, Option.elim,
      Set.mem_ofPred_eq, and_assoc, ← forall_and]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    by_cases hi : i.val < n
    · simp [hi, not_le.mpr hi]
    · simp [hi, le_of_not_gt hi]
  rw [e, measureReal_def, noise, noisePi, Measure.pi_pi, Fintype.prod_option, Fin.prod_univ_add]
  simp [measureReal_def, mul_assoc]

private lemma binary_prefix (sT sq : ℝ≥0) (n m : ℕ) (A B : Set ℝ) :
    (noise sT sq (n + m)).real {ω | ω none ∈ A ∧ ∀ i, i.val < n → ω (some i) ∈ B} =
      (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n := by
  simpa using binary_rectangle sT sq n m A B univ

private lemma binary_hit (sT : ℝ≥0) {sq : ℝ≥0} (hq : 0 < sq) (n m : ℕ) (A B : Set ℝ) (x : ℝ) :
    (noise sT sq (n + m)).real {ω | (ω none ∈ A ∧ ∀ i, i.val < n → ω (some i) ∈ B) ∧
      ¬ ∀ i, n ≤ i.val → ω (some i) ≤ sq * x} =
      (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n *
        (1 - Phi x ^ m) := by
  let X : Set (Option (Fin (n + m)) → ℝ) := {ω | ω none ∈ A ∧ ∀ i, i.val < n → ω (some i) ∈ B}
  let Y : Set (Option (Fin (n + m)) → ℝ) := {ω | ∀ i, n ≤ i.val → ω (some i) ≤ sq * x}
  have hy : MeasurableSet Y := by
    simp only [Y, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  have h := measureReal_inter_add_sdiff (μ := noise sT sq (n + m)) (s := X) hy
  have hi : (noise sT sq (n + m)).real (X ∩ Y) =
      (gaussianReal 0 (sT ^ 2)).real A * (gaussianReal 0 (sq ^ 2)).real B ^ n * Phi x ^ m := by
    rw [← binary_normal_cdf hq]
    exact binary_rectangle sT sq n m A B (Iic (sq * x))
  change (noise sT sq (n + m)).real (X \ Y) = _
  rw [hi] at h
  unfold X at h
  rw [binary_prefix] at h
  linarith

private def suffixOutputs (n m : ℕ) : Set (Option (Fin (n + m))) :=
  {o | ∃ t : Fin (n + m), o = some t ∧ n ≤ t.val}

private lemma binary_lower {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n m : ℕ} {v : Fin (n + m) → ℝ} {a d x y : ℝ} (hd : 0 < d)
    (hx : ∀ i, i.val < n → v i + sq * x ≤ sT * a)
    (hy : ∀ i, n ≤ i.val → sT * (a + d) ≤ v i + sq * y) :
    (Phi (-a) - Phi (-(a + d))) * Phi x ^ n * (1 - Phi y ^ m) ≤
      (prob sT sq v (suffixOutputs n m)).toReal := by
  let A := Ioc (sT * a) (sT * (a + d))
  have hsub : {ω : Option (Fin (n + m)) → ℝ | (ω none ∈ A ∧
      ∀ i, i.val < n → ω (some i) ∈ Iic (sq * x)) ∧ ¬ ∀ i, n ≤ i.val → ω (some i) ≤ sq * y} ⊆
      {ω | stop v ω ∈ suffixOutputs n m} := by
    rintro ω ⟨⟨⟨hl, hu⟩, hp⟩, hs⟩
    change ∃ t, stop v ω = some t ∧ n ≤ t.val
    cases h : stop v ω with
    | none =>
      exfalso
      apply hs
      intro i hi
      linarith [stop_eq_none_iff.mp h i, hy i hi]
    | some t =>
      refine ⟨t, rfl, le_of_not_gt fun ht => ?_⟩
      have hm : ω (some t) ≤ sq * x := hp t ht
      linarith [(stop_eq_some_iff.mp h).1, hx t ht]
  have hle : (sT : ℝ) * a ≤ sT * (a + d) := by gcongr; linarith
  have hA : (gaussianReal 0 (sT ^ 2)).real A = Phi (-a) - Phi (-(a + d)) := by
    rw [show A = _ from (Iic_sdiff_Iic).symm,
      measureReal_sdiff (Iic_subset_Iic.2 hle) measurableSet_Iic,
      binary_normal_cdf hT, binary_normal_cdf hT, Phi_neg, Phi_neg]
    ring
  have h := measureReal_mono (μ := noise sT sq (n + m)) hsub
  rw [binary_hit sT hq, hA, binary_normal_cdf hq] at h
  exact h

private lemma binary_upper {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {n m : ℕ} {v : Fin (n + m) → ℝ} {a x y : ℝ}
    (hx : ∀ i, i.val < n → sT * a ≤ v i + sq * x)
    (hy : ∀ i, n ≤ i.val → v i + sq * y ≤ sT * a) :
    (prob sT sq v (suffixOutputs n m)).toReal ≤ Phi x ^ n + Phi (-a) * (1 - Phi y ^ m) := by
  have hsub : {ω | stop v ω ∈ suffixOutputs n m} ⊆
      {ω : Option (Fin (n + m)) → ℝ | ω none ∈ (univ : Set ℝ) ∧
        ∀ i, i.val < n → ω (some i) ∈ Iic (sq * x)} ∪
      {ω : Option (Fin (n + m)) → ℝ | (ω none ∈ (Iic (sT * a))ᶜ ∧
        ∀ i, i.val < n → ω (some i) ∈ (univ : Set ℝ)) ∧ ¬ ∀ i, n ≤ i.val → ω (some i) ≤ sq * y} := by
    rintro ω ⟨t, ht, ht'⟩
    obtain ⟨hf, hp⟩ := stop_eq_some_iff.mp ht
    by_cases hz : ω none ≤ sT * a
    · refine Or.inl ⟨mem_univ _, fun i hi => ?_⟩
      change ω (some i) ≤ sq * x
      have hit : i.val < t.val := lt_of_lt_of_le hi ht'
      linarith [hx i hi, hp i hit]
    · refine Or.inr ⟨⟨hz, fun _ _ => mem_univ _⟩, fun h => ?_⟩
      linarith [hy t ht', h t ht']
  refine (measureReal_mono (μ := noise sT sq (n + m)) hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [binary_prefix, binary_hit sT hq, probReal_univ, one_mul, binary_normal_cdf hq,
    probReal_univ, one_pow, mul_one, probReal_compl_eq_one_sub measurableSet_Iic, binary_normal_cdf hT, Phi_neg]

/-! ### Binary queries with opposite changes -/

/-- The public threshold used for sufficiently large `N`. -/
noncomputable def binaryThreshold (ε₀ : ℝ≥0) (N : ℕ) : ℝ :=
  ((4 / ε₀ : ℝ≥0) : ℝ) * (21 / 40 * -probit (2 / (N : ℝ)) + (ε₀ : ℝ) / 4 / 20)

/-- For each positive scale parameter the thresholds in this construction tend to infinity. -/
theorem binaryThreshold_tendsto {ε₀ : ℝ≥0} (h0 : 0 < ε₀) :
    Tendsto (binaryThreshold ε₀) atTop atTop := by
  have h := binary_quantiles.1.const_mul_atTop (by norm_num : (0 : ℝ) < 21 / 40)
  exact (tendsto_atTop_add_const_right _ ((ε₀ : ℝ) / 4 / 20) h).const_mul_atTop
    (show (0 : ℝ) < (4 / ε₀ : ℝ≥0) by positivity)

private lemma binary_witness {ε₀ : ℝ≥0} (h0 : 0 < ε₀) {s b : ℝ} (hs : s = (ε₀ : ℝ) / 4)
    {n m : ℕ} (hb : 30 ≤ b) (ht : 20 * s ≤ b) (hsb : 200 ≤ s * b)
    (h₁ : 5 / 2 * s ^ 2 + 48 ≤ 2 / 25 * s * b) (h₂ : b ^ 2 ≤ Real.exp (s / 20 * (b - s / 20)))
    (hN : ((n + m : ℕ) : ℝ) * Phi (-b) = 2)
    (hn : 1 ≤ (n : ℝ) * Phi (-b)) (hn' : (n : ℝ) * Phi (-b) ≤ 2)
    (hm : 2 ≤ (m : ℝ) * Phi (-(b - 9 / 10 * s))) (hm' : (m : ℝ) * Phi (-(b - 9 / 10 * s)) ≤ 3)
    {τ : ℝ} (hτ : τ = ((4 / ε₀ : ℝ≥0) : ℝ) * (21 / 40 * b + s / 20)) :
    ∃ q q' : Fin (n + m) → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ) ∧ q' i ∈ ({0, 1} : Set ℝ) ∧
      |q i - q' i| ≤ 1) ∧ (∃ i j, q i < q' i ∧ q' j < q j) ∧
      Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log ((n + m : ℕ) + 1 : ℝ))) *
        (prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) (suffixOutputs n m)).toReal +
        1 / ((n + m : ℕ) + 1 : ℝ) <
        (prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) (suffixOutputs n m)).toReal := by
  have hs0 : 0 < s := by rw [hs]; positivity
  set sT : ℝ≥0 := 2 / ε₀ with hsT
  set sq : ℝ≥0 := 4 / ε₀ with hsq
  have hT : 0 < sT := by positivity
  have hq : 0 < sq := by positivity
  have hscale : (sq : ℝ) = 2 * sT := by rw [hsT, hsq]; push_cast; ring
  have hstep : (sq : ℝ) * s = 1 := by rw [hsq, hs]; push_cast; field_simp
  let q : Fin (n + m) → ℝ := fun i => if i.val < n then 0 else 1
  let q' : Fin (n + m) → ℝ := fun i => if i.val < n then 1 else 0
  refine ⟨q, q', ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < n <;> norm_num [q, q', hi]
  · have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    refine ⟨⟨0, by omega⟩, ⟨n, by omega⟩, ?_⟩
    simp [q, q', Nat.pos_of_ne_zero hn0]
  have hP : 1 / 4 * Phi (-(19 / 20 * b)) ≤
      (prob sT sq (fun i => q i - τ) (suffixOutputs n m)).toReal := by
    refine (binary_lower_estimate hs0 hsb hn' hm).trans (binary_lower hT hq (by positivity) ?_ ?_)
    · intro i hi
      simp only [q, hi, ite_true, hτ]
      linarith only [congrArg (fun x : ℝ => x * b) hscale]
    · intro i hi
      simp only [q, not_lt.mpr hi, ite_false, hτ]
      linarith only [hstep, congrArg (fun x : ℝ => x * b) hscale, congrArg (fun x : ℝ => x * s) hscale]
  have hQ : (prob sT sq (fun i => q' i - τ) (suffixOutputs n m)).toReal ≤
      Real.exp (-Real.exp (s / 20 * (b - s / 20))) +
        Phi (-(19 / 20 * b)) * (3 * Real.exp (-(17 / 5 * s * b))) := by
    refine le_trans (binary_upper hT hq ?_ ?_) (binary_upper_estimate hs0 ht hn hm')
    · intro i hi
      simp only [q', hi, ite_true, hτ]
      linarith only [hstep, congrArg (fun x : ℝ => x * b) hscale, congrArg (fun x : ℝ => x * s) hscale]
    · intro i hi
      simp only [q', not_lt.mpr hi, ite_false, hτ]
      linarith only [congrArg (fun x : ℝ => x * b) hscale, congrArg (fun x : ℝ => x * s) hscale]
  have he := binary_budget hs0 hb hN
  rw [show 4 * s = (ε₀ : ℝ) by rw [hs]; ring] at he
  exact lt_of_le_of_lt (add_le_add (mul_le_mul (Real.exp_le_exp.mpr he) hQ
    ENNReal.toReal_nonneg (Real.exp_pos _).le) le_rfl) ((binary_margin hb ht h₁ h₂ hN).trans_le hP)

/-- For each `ε₀ > 0` and all sufficiently large numbers of checks, two binary lists violate
the printed budget at `δ = 1 / (N + 1)`. The public threshold depends on `N` and exceeds `1`. -/
theorem same_scales_fail_binary {ε₀ : ℝ≥0} (h0 : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ τ : ℝ, τ = binaryThreshold ε₀ N ∧ 1 < τ ∧
      ∃ q q' : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ) ∧ q' i ∈ ({0, 1} : Set ℝ) ∧
        |q i - q' i| ≤ 1) ∧ (∃ i j, q i < q' i ∧ q' j < q j) ∧ ∃ A : Set (Option (Fin N)),
        Real.exp (5 * ε₀ ^ 2 / 32 + √5 / 2 * ε₀ * √(Real.log (N + 1 : ℝ))) *
          (prob (2 / ε₀) (4 / ε₀) (fun i => q' i - τ) A).toReal + 1 / (N + 1 : ℝ) <
          (prob (2 / ε₀) (4 / ε₀) (fun i => q i - τ) A).toReal := by
  let s := (ε₀ : ℝ) / 4
  have hs : 0 < s := by unfold s; positivity
  apply eventually_atTop.mp
  filter_upwards [binary_quantiles.1.eventually (binary_large_levels hs), binary_quantiles.2,
    (binaryThreshold_tendsto h0).eventually (eventually_gt_atTop 1)] with N h hN hτ
  refine ⟨binaryThreshold ε₀ N, rfl, hτ, ?_⟩
  obtain ⟨hb, ht, hsb, h₁, h₂⟩ := h
  have he : (N : ℝ) * Phi (- -probit (2 / (N : ℝ))) = 2 := by rw [neg_neg]; exact hN
  obtain ⟨n, m, rfl, hn, hn', hm, hm'⟩ := binary_split hs ht hsb he
  obtain ⟨q, q', hq, hmix, hfail⟩ := binary_witness h0 rfl hb ht hsb h₁ h₂ he hn hn' hm hm'
    (τ := binaryThreshold ε₀ (n + m)) rfl
  exact ⟨q, q', hq, hmix, suffixOutputs n m, hfail⟩

/-! ### A bound uniform in the number of checks -/

private def prefixNoise (k m : ℕ) (ω : Option (Fin (k + m)) → ℝ) (o : Option (Fin k)) : ℝ :=
  ω (o.map (Fin.castAdd m))

private lemma noise_map_prefix (sT sq : ℝ≥0) (k m : ℕ) :
    (noise sT sq (k + m)).map (prefixNoise k m) = noise sT sq k := by
  symm
  unfold noise noisePi
  refine Measure.pi_eq fun B hB => ?_
  rw [Measure.map_apply (by unfold prefixNoise; fun_prop) (MeasurableSet.univ_pi hB)]
  let C : Option (Fin (k + m)) → Set ℝ := fun o =>
    o.elim (B none) (Fin.append (fun i => B (some i)) (fun _ : Fin m => univ))
  have hC : prefixNoise k m ⁻¹' Set.pi univ B = Set.pi univ C := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Option.forall]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h i => ?_⟩
    · refine Fin.addCases (fun i => ?_) fun j => ?_
      · simpa [prefixNoise, C] using h i
      · simp [C]
    · simpa [C, prefixNoise] using h (Fin.castAdd m i)
  rw [hC, Measure.pi_pi, Fintype.prod_option, Fintype.prod_option, Fin.prod_univ_add]
  simp [C]

private lemma stop_of_prefix_some {k m : ℕ} {v : Fin (k + m) → ℝ} {ω : Option (Fin (k + m)) → ℝ}
    {i : Fin k} (h : stop (v ∘ Fin.castAdd m) (prefixNoise k m ω) = some i) :
    stop v ω = some (Fin.castAdd m i) := by
  obtain ⟨hh, hp⟩ := stop_eq_some_iff.mp h
  refine stop_eq_some_iff.mpr ⟨hh, fun j hj => ?_⟩
  have hji : j.val < i.val := hj
  exact hp ⟨j.val, hji.trans i.isLt⟩ hji

private lemma prefix_miss {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {k : ℕ} {v : Fin k → ℝ} {c : ℝ} (hv : ∀ i, -c ≤ v i) (a : ℝ) :
    prob sT sq v {none} ≤ ENNReal.ofReal (Phi (-a) + Phi ((sT * a + c) / sq) ^ k) := by
  let y : ℝ := (sT * a + c) / sq
  have hy : sq * y = sT * a + c := mul_div_cancel₀ _ (show (0 : ℝ) < sq from hq).ne'
  have hsub : {ω | stop v ω ∈ ({none} : Set (Option (Fin k)))} ⊆
      {ω : Option (Fin k) → ℝ | ω none ∈ (Iic (sT * a))ᶜ ∧
        ∀ i, i.val < k → ω (some i) ∈ (univ : Set ℝ)} ∪
      {ω : Option (Fin k) → ℝ | ω none ∈ (univ : Set ℝ) ∧
        ∀ i, i.val < k → ω (some i) ∈ Iic (sq * y)} := by
    intro ω hω
    by_cases h : ω none ≤ sT * a
    · refine Or.inr ⟨mem_univ _, fun i _ => ?_⟩
      change ω (some i) ≤ sq * y
      linarith [hv i, stop_eq_none_iff.mp (show stop v ω = none from hω) i]
    · exact Or.inl ⟨h, fun _ _ => mem_univ _⟩
  have hp := (measureReal_mono (μ := noise sT sq k) hsub).trans (measureReal_union_le _ _)
  have hrect := binary_prefix sT sq k 0
  simp only [Nat.add_zero] at hrect
  rw [hrect, hrect, probReal_univ, one_pow, mul_one,
    probReal_compl_eq_one_sub measurableSet_Iic, binary_normal_cdf hT, ← Phi_neg, probReal_univ, one_mul,
    binary_normal_cdf hq] at hp
  have hh := ENNReal.ofReal_le_ofReal hp
  rw [ofReal_measureReal] at hh
  exact hh

private lemma prob_prefix_bounds (sT sq : ℝ≥0) {k m : ℕ} (v : Fin (k + m) → ℝ)
    (S : Set (Option (Fin (k + m)))) :
    let A := {o | ∃ i : Fin k, o = some i ∧ some (Fin.castAdd m i) ∈ S}
    let u := v ∘ Fin.castAdd m
    prob sT sq u A ≤ prob sT sq v S ∧
      prob sT sq v S ≤ prob sT sq u A + prob sT sq u {none} := by
  intro A u
  have hmap (B : Set (Option (Fin k))) : prob sT sq u B =
      noise sT sq (k + m) {ω | stop u (prefixNoise k m ω) ∈ B} := by
    rw [prob, ← noise_map_prefix sT sq k m, Measure.map_apply (by unfold prefixNoise; fun_prop)
      (measurableSet_stop_mem u B)]
    rfl
  rw [hmap, hmap]
  constructor
  · apply measure_mono
    rintro ω ⟨i, hi, hS⟩
    change stop v ω ∈ S
    rw [stop_of_prefix_some (v := v) (ω := ω) hi]
    exact hS
  · refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    change stop v ω ∈ S at hω
    cases h : stop u (prefixNoise k m ω) with
    | none => exact Or.inr h
    | some i =>
      rw [stop_of_prefix_some (v := v) (ω := ω) h] at hω
      exact Or.inl ⟨i, h, hω⟩

/-- For mixed directions and a fixed lower bound on the query values minus threshold,
choose a prefix length `k` and a cutoff `a` in units of threshold noise. The bound is
uniform in `N`. Only the input on the left needs the lower bound. -/
theorem approx_mixed_lower_bounded {N : ℕ} {sT sq : ℝ≥0} (hT : 0 < sT) (hq : 0 < sq)
    {v v' : Fin N → ℝ} (h : ∀ i, |v i - v' i| ≤ 1) {c : ℝ} (hv : ∀ i, -c ≤ v i)
    (k : ℕ) (a : ℝ) {ε δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : (1 / sT ^ 2 + 4 / sq ^ 2 : ℝ) / 2 +
      √(1 / sT ^ 2 + 4 / sq ^ 2) * √(2 * Real.log ((k + 1) / δ)) ≤ ε)
    (S : Set (Option (Fin N))) :
    prob sT sq v S ≤ ENNReal.ofReal (Real.exp ε) * prob sT sq v' S +
      ENNReal.ofReal (δ + (Phi (-a) + Phi ((sT * a + c) / sq) ^ k)) := by
  have htail : 0 ≤ Phi (-a) + Phi ((sT * a + c) / sq) ^ k :=
    add_nonneg (Phi_pos _).le (pow_nonneg (Phi_pos _).le _)
  rcases le_total N k with hNk | hkN
  · have hlog : Real.log ((N + 1) / δ) ≤ Real.log ((k + 1) / δ) :=
      Real.log_le_log (by positivity) (by gcongr)
    refine (approx_mixed hT hq h hδ hδ1 (le_trans ?_ hε) S).trans ?_
    · gcongr
    · exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right htail))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  let A := {o | ∃ i : Fin k, o = some i ∧ some (Fin.castAdd m i) ∈ S}
  have hab := approx_mixed hT hq (v := v ∘ Fin.castAdd m) (v' := v' ∘ Fin.castAdd m)
    (fun i => h _) hδ hδ1 hε A
  have hmiss := prefix_miss hT hq (v := v ∘ Fin.castAdd m) (c := c) (fun i => hv _) a
  rw [ENNReal.ofReal_add hδ.le htail, ← add_assoc]
  refine (prob_prefix_bounds (k := k) (m := m) sT sq v S).2.trans (add_le_add (hab.trans ?_) hmiss)
  exact add_le_add (mul_le_mul_right (prob_prefix_bounds (k := k) (m := m) sT sq v' S).1 _) le_rfl

end DPLean.GaussAT
