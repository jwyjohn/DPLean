import DPLean.Core.Discrete
import DPLean.Core.Sampling
import DPLean.Core.Grouping

/-!
# Annotator-level privacy: the exact minimax error for a preference probability

## The setting

One annotator gives `m` binary preference labels. The labels are independent Bernoulli variables
with the parameter `p ∈ [0, 1]`. A mechanism reads the labels and releases a real number, an
estimate of `p`. It is pure `ε`-DP for the replacement of the **whole** label vector of the
annotator (`ReplaceAnnotatorDP`, `replaceAnnotatorDP_one_iff`). The error of a mechanism is its
largest mean squared error over `p ∈ [0, 1]` (`worstRisk`). The minimax risk (`minimaxRisk`) is the
infimum of this error over all such mechanisms. The definitions are for `n` annotators with `m`
labels each; two neighbouring data sets differ in the labels of one annotator.

A mechanism is a map from the finite data space to probability measures on `ℝ`. This is the same as
a Markov kernel. There is no restriction to a finite output, and the estimate can be outside
`[0, 1]`. The error has values in `[0, ∞]`, so a mechanism with an infinite error is also included.

## The results for one annotator

* `one_annotator_lower`: for each `m` and each `ε ≥ 0`, the worst-case error of each private
  mechanism is at least `1 / (4 cosh² (ε/2))`.
* `one_annotator_attained`: for each `m ≥ 1` and `0 ≤ ε ≤ log (3 + 2 √2)` one mechanism has exactly
  this error. It uses randomized response on **one** label. It then maps the reported bits `0` and
  `1` to the numbers `1 / (1 + e^ε)` and `e^ε / (1 + e^ε)` (`geomMech_one_eq_rr`).
* `one_annotator_isLeast`, `one_annotator_minimaxRisk`: so in this range the minimax risk is
  `1 / (4 cosh² (ε/2))` for each `m ≥ 1`, and the infimum is attained (`IsLeast`).
* `one_annotator_labels_do_not_help`: in this range the minimax risk for `m` labels is equal to the
  minimax risk for one label.
* `one_annotator_above_range`: for `ε > log (3 + 2 √2)` this mechanism has a larger error than the
  lower bound. So the range is necessary for this mechanism.

## The results for `n` annotators

* `endpointBound_le_worstRisk`: for each `n ≥ 1`, `m` and `ε ≥ 0`, the explicit number
  `endpointBound n ε` is a lower bound.
* `geomMech_worstRisk`, `privateRisks_isLeast`, `minimaxRisk_eq_endpointBound`: let `n, m ≥ 1`,
  `ε ≥ 0`, `c = tanh (n ε / 2)` and `b = tanh (ε / 2)`. If `2 c² ≤ 1` and `c² + n c b ≤ 1`, the
  exact minimax risk is `endpointBound n ε`, and it is attained. The mechanism `geomMech` counts
  one label of each annotator. It applies the clipped geometric kernel to the count. It releases
  the posterior mean for the equal prior on `p = 0` and `p = 1`.

## What this means for preference labels

Preference labels are used in the alignment of a language model. The statement is for **one**
annotator, each `m ≥ 1` and `0 ≤ ε ≤ log (3 + 2 √2)` (numerically, the upper end is about `1.763`).
More independent labels from this annotator do not reduce the minimax mean squared error over
`p ∈ [0, 1]`.

The same statement can fail for more than one annotator. The audit report
`reviews/codex_scan9_lean_audit_c2.md` (Section 2.5) gives an example with `n = 100` and `ε = 1`.
The calculation is not in Lean. With one label for each annotator, the minimax risk is at least
`1/484`, also without privacy. With two labels for each annotator, the mean of all labels with
Laplace noise has a worst-case risk of `29/20000`, which is smaller.

## The proof

*Lower bound.* Use only `p = 0` and `p = 1`. Then the data are not random. Change the annotators one
after the other from "all labels `0`" to "all labels `1`". This gives a path of `n + 1` output laws
`P 0, …, P n`. Let `f l` be the density of `P l` with respect to the first law `P 0`. Group privacy
bounds each `f l` by a multiple of `f 0` and by a multiple of `f n`, almost everywhere. So, for
almost every output `x`, a fixed linear combination of the `f l` is at most
`f 0 x² + f n (x - 1)²` (`dual_point`). The integral of this combination is `2 endpointBound n ε`.
The referee report uses a comparison of binary experiments; this file uses the linear
combination, which is a dual certificate.

*Upper bound.* Let `t` be the released estimate and let `Z = 2 t - 1`. The conditional mean of `Z`
changes by at most `2 c b` when the count changes by one. The conditional second moment of `Z` (not
of `t`) is largest at the two end counts `0` and `n`. The cases `p ≤ 1/2` and `p ≥ 1/2` are
separate. In each case these two facts give an upper bound on the risk that is a polynomial in `p`
of degree at most two. The two conditions show that this polynomial is at most the endpoint risk.

## Limits

* The lower bound uses only `p = 0` and `p = 1`. For `ε > log (3 + 2 √2)` this file does not give the
  minimax risk for one annotator. It does not say that the formula fails there.
* The two conditions for `n` annotators are sufficient. This file does not show that they are
  necessary, and it does not state a larger range.
* The minimax results are for pure DP, independent labels with one common `p`, and the worst-case
  squared error over `p ∈ [0, 1]`. Approximate DP and optimality at one fixed `p` are not covered.

## Earlier work

The mathematics is in `reviews/codex_scan8_audit_check.md`, Section 11. The verdict of the audit
report `reviews/codex_scan9_lean_audit_c2.md` is **partly known**. The sources below are the ones
that the audit report names.

* Known: the geometric mechanism and its optimal remapping for count queries (Ghosh, Roughgarden
  and Sundararajan, arXiv 0811.2841v3, Theorem 3.1). That theorem has its own model of priors and
  losses, and it optimizes over oblivious mechanisms with count-valued responses. The endpoint
  comparison here is closely related. It also covers arbitrary real-valued estimates.
* Known: binary randomized response is a maximal private channel, up to equivalence (Nam, Park and
  Lee, arXiv 2605.02319v2, Corollary 6, which cites earlier results on binary channels).
* Follows easily: the calculation for one label. For `ε > 0`, the reported bit has the parameter
  `(1 - c) / 2 + c p` with `c = tanh (ε / 2)`. So the estimation of `p` is a rescaled form of the
  classical minimax problem for a binomial proportion in a symmetric interval, with squared loss
  and the equal prior on the endpoints (Marchand, Perron and Gueye, Sankhyā 67, 526–537, 2005).
  The audit report checked the abstract of this paper, not the exact theorem for one observation.
* Known: rate guarantees for user-level private RLHF (arXiv 2502.17515v1), rate bounds for
  user-level private mean estimation (arXiv 2611.28460v1, Theorems 3.1 and 3.5), and rates and
  phase transitions for distribution estimation under user-level local DP (Acharya, Liu and Sun,
  arXiv 2211.03757). These are rates, not exact finite-sample values.
* Not found: the exact equality for each number `m` of labels with this range of `ε`, and the
  sufficient conditions for `n` annotators. We did not find them in the sources that we examined.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean

namespace AnnotatorMinimax

/-! ### Part A. The dual certificate of the lower bound (real algebra) -/

/-- `ndist i j = |i - j|` for natural numbers, with truncated subtraction. -/
def ndist (i j : ℕ) : ℕ := (i - j) + (j - i)

/-- The Bayes value `r^n / (r^j + r^(n-j))` of the ray `(r^j, r^(n-j))`. -/
private noncomputable def ray (n : ℕ) (r : ℝ) (j : ℕ) : ℝ := r ^ n / (r ^ j + r ^ (n - j))

/-- The second-difference weights. Up to the factor `1 - r²` this is the inverse of the matrix
`r^|i-j|`, applied to `g`. -/
private noncomputable def dualW (n : ℕ) (r : ℝ) (g : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l = 0 then g 0 - r * g 1 else if l = n then g n - r * g (n - 1)
    else (1 + r ^ 2) * g l - r * g (l - 1) - r * g (l + 1)

private theorem dualW_last {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (g : ℕ → ℝ) :
    dualW n r g n = g n - r * g (n - 1) := by
  rw [dualW, ite_eq_right (by omega), ite_eq_left rfl]

private theorem dualW_mid {n l : ℕ} (hl : l + 1 < n) (r : ℝ) (g : ℕ → ℝ) :
    dualW n r g (l + 1) = (1 + r ^ 2) * g (l + 1) - r * g l - r * g (l + 2) := by
  rw [dualW, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

private theorem dualW_partial {n : ℕ} (r : ℝ) (g : ℕ → ℝ) {j : ℕ} :
    ∀ L < n, ∑ l ∈ range (L + 1), dualW n r g l * r ^ ndist j l =
      if L < j then r ^ (j - L) * (g L - r * g (L + 1))
      else (1 - r ^ 2) * g j - r ^ (L + 1 - j) * (g (L + 1) - r * g L) := by
  intro L
  induction L with
  | zero =>
    intro _
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [dualW, ndist]; ring
    · simp [dualW, ndist, hj]; ring
  | succ L ih =>
    intro hL
    rw [sum_range_succ, ih (by omega), dualW_mid hL]
    rcases lt_trichotomy (L + 1) j with h | h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [ite_eq_left (by omega), ite_eq_left h, ndist, show L + 1 + d + 1 - L = d + 2 by omega,
        show L + 1 + d + 1 - (L + 1) + (L + 1 - (L + 1 + d + 1)) = d + 1 by omega,
        show L + 1 + d + 1 - (L + 1) = d + 1 by omega]
      ring
    · subst h
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ndist, show L + 1 - L = 1 by omega,
        show L + 1 + 1 - (L + 1) = 1 by omega, Nat.sub_self]
      ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      obtain rfl : L = j + d := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ndist, show j + d + 1 - j = d + 1 by omega,
        show j - (j + d + 1) + (d + 1) = d + 1 by omega,
        show j + d + 1 + 1 - j = d + 2 by omega]
      ring

private theorem dualW_apply {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (g : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    ∑ l ∈ range (n + 1), dualW n r g l * r ^ ndist j l = (1 - r ^ 2) * g j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, dualW_partial r g k (by omega), dualW_last hn, Nat.add_sub_cancel]
  split_ifs with h
  · obtain rfl : j = k + 1 := by omega
    simp [ndist]; ring
  · rw [ndist, show j - (k + 1) + (k + 1 - j) = k + 1 - j by omega]
    ring

private theorem dualW_sum {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (g : ℕ → ℝ) :
    ∑ l ∈ range (n + 1), dualW n r g l =
      (1 - r) * (g 0 + g n) + (1 - r) ^ 2 * ∑ j ∈ Ico 1 n, g j := by
  have key : ∀ L < n, ∑ l ∈ range (L + 1), dualW n r g l =
      (1 - r) * g 0 + (1 - r) ^ 2 * ∑ j ∈ Ico 1 (L + 1), g j + r * g L - r * g (L + 1) := by
    intro L
    induction L with
    | zero => intro _; simp [dualW]; ring
    | succ L ih =>
      intro hL
      rw [sum_range_succ, ih (by omega), dualW_mid hL, sum_Ico_succ_top (by omega : 1 ≤ L + 1)]
      ring
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, key k (by omega), dualW_last hn, Nat.add_sub_cancel]
  ring

private theorem dualW_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) {l : ℕ} (h0 : l ≠ 0) (hl : l < n) :
    0 ≤ dualW n r (ray n r) l := by
  obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 2 := ⟨n - a - 2, by omega⟩
  rw [dualW_mid (by omega)]
  unfold ray
  rw [show a + b + 2 - (a + 1) = b + 1 by omega, show a + b + 2 - a = b + 2 by omega,
    show a + b + 2 - (a + 2) = b by omega]
  have hu : 0 < r ^ a := by positivity
  have hv : 0 < r ^ b := by positivity
  simp only [pow_add, pow_one]
  generalize r ^ a = u at *
  generalize r ^ b = v at *
  have e : (1 + r ^ 2) * (u * v * r ^ 2 / (u * r + v * r)) - r * (u * v * r ^ 2 / (u + v * r ^ 2)) -
      r * (u * v * r ^ 2 / (u * r ^ 2 + v)) =
      (1 + r ^ 2) * u ^ 2 * v ^ 2 * r * (1 - r ^ 2) ^ 2 /
        ((u + v) * (u + v * r ^ 2) * (u * r ^ 2 + v)) := by
    field_simp
    ring
  rw [e]
  positivity

/-- One-point Bayes bound: the best estimate for the weights `u`, `v` of `0` and `1`. -/
private theorem bayes_point {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x : ℝ) :
    u * v / (u + v) ≤ u * x ^ 2 + v * (x - 1) ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((u + v) * x - v)]

/-- **The dual certificate.** Let `f 0, …, f n` be the densities of the output laws on the path at
one output. Group privacy bounds each `f l` by `f 0` and by `f n`. -/
private theorem dual_point {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {f : ℕ → ℝ}
    (h0 : ∀ l ≤ n, r ^ l * f l ≤ f 0) (h1 : ∀ l ≤ n, r ^ (n - l) * f l ≤ f n) (x : ℝ) :
    ∑ l ∈ range (n + 1), dualW n r (ray n r) l / (1 - r ^ 2) * f l ≤
      f 0 * x ^ 2 + f n * (x - 1) ^ 2 := by
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  -- the segment that contains the ratio of `f 0` and `f n`
  obtain ⟨j, hj, hD0, hD1⟩ : ∃ j < n, f 0 * r ^ (n - j) ≤ f n * r ^ j ∧
      f n * r ^ (j + 1) ≤ f 0 * r ^ (n - (j + 1)) := by
    by_contra hcon
    push Not at hcon
    have : ∀ j ≤ n, f 0 * r ^ (n - j) ≤ f n * r ^ j := by
      intro j
      induction j with
      | zero => intro _; have := h1 0 (by omega); simp at this ⊢; linarith
      | succ j ih => intro hj; exact (hcon j (by omega) (ih (by omega))).le
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := hcon k (by omega) (this k (by omega))
    have h3 := h0 (k + 1) le_rfl
    simp at h2
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  rw [show j + 1 + k - j = k + 1 by omega] at hD0
  rw [show j + 1 + k - (j + 1) = k by omega] at hD1
  have hp : 0 < r ^ (j + k) * (1 - r ^ 2) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (f 0 * r ^ k - f (j + 1 + k) * r ^ (j + 1)) /
    (r ^ (j + k) * (1 - r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (f (j + 1 + k) * r ^ j - f 0 * r ^ (k + 1)) /
    (r ^ (j + k) * (1 - r ^ 2)) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) hp.le
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hp.le
  have ha : f 0 = s * r ^ j + t * r ^ (j + 1) := by
    rw [hs, ht]; field_simp; ring
  have hb : f (j + 1 + k) = s * r ^ (k + 1) + t * r ^ k := by
    rw [hs, ht]; field_simp; ring
  set n := j + 1 + k with hndef
  -- each density is below the same combination of the two rays
  have hterm : ∀ l ∈ range (n + 1), dualW n r (ray n r) l / (1 - r ^ 2) * f l ≤
      dualW n r (ray n r) l / (1 - r ^ 2) * (s * r ^ ndist j l + t * r ^ ndist (j + 1) l) := by
    intro l hl
    have hl : l ≤ n := by have := mem_range.1 hl; omega
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [ha]; simp [ndist]
    rcases hl.eq_or_lt with rfl | hln
    · rw [hb, ndist, ndist, show j - n + (n - j) = k + 1 by omega,
        show j + 1 - n + (n - (j + 1)) = k by omega]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (dualW_nonneg hr hl0.ne' hln) hr2.le)
    rcases Nat.lt_or_ge j l with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 := h1 _ hl
      obtain ⟨e, he⟩ : ∃ e, k = d + e := ⟨k - d, by omega⟩
      rw [hb, he, show n - (j + d + 1) = e by omega] at h2
      rw [ndist, ndist, show j - (j + d + 1) + (j + d + 1 - j) = d + 1 by omega,
        show j + 1 - (j + d + 1) + (j + d + 1 - (j + 1)) = d by omega]
      refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hr e)
      ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 := h0 _ hl
      rw [ha] at h2
      rw [ndist, ndist, show l + d - l + (l - (l + d)) = d by omega,
        show l + d + 1 - l + (l - (l + d + 1)) = d + 1 by omega]
      refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos hr l)
      ring
  refine (sum_le_sum hterm).trans ?_
  have e1 := dualW_apply hn r (ray n r) (j := j) (by omega)
  have e2 := dualW_apply hn r (ray n r) (j := j + 1) (by omega)
  have e3 : ∑ l ∈ range (n + 1), dualW n r (ray n r) l / (1 - r ^ 2) *
      (s * r ^ ndist j l + t * r ^ ndist (j + 1) l) = s * ray n r j + t * ray n r (j + 1) := by
    calc _ = s / (1 - r ^ 2) * ∑ l ∈ range (n + 1), dualW n r (ray n r) l * r ^ ndist j l +
          t / (1 - r ^ 2) * ∑ l ∈ range (n + 1), dualW n r (ray n r) l * r ^ ndist (j + 1) l := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun l _ => by ring
      _ = _ := by rw [e1, e2]; field_simp
  rw [e3]
  have b1 := bayes_point (pow_pos hr j) (pow_pos hr (k + 1)) x
  have b2 := bayes_point (pow_pos hr (j + 1)) (pow_pos hr k) x
  have g1 : ray n r j = r ^ j * r ^ (k + 1) / (r ^ j + r ^ (k + 1)) := by
    rw [ray, show n - j = k + 1 by omega, ← pow_add, show j + (k + 1) = n by omega]
  have g2 : ray n r (j + 1) = r ^ (j + 1) * r ^ k / (r ^ (j + 1) + r ^ k) := by
    rw [ray, show n - (j + 1) = k by omega, ← pow_add]
  rw [g1, g2, ha, hb]
  have := mul_le_mul_of_nonneg_left b1 hs0
  have := mul_le_mul_of_nonneg_left b2 ht0
  linarith

/-- The endpoint value `B_n` of the referee report, with `r = e^(-ε)`. It is the Bayes risk of the
clipped geometric mechanism for the uniform prior on `p = 0` and `p = 1`. -/
noncomputable def endpointBound (n : ℕ) (ε : ℝ) : ℝ :=
  1 / (1 + Real.exp (-ε)) * (Real.exp (-ε) ^ n / (1 + Real.exp (-ε) ^ n) +
    (1 - Real.exp (-ε)) / 2 * ∑ j ∈ Ico 1 n,
      Real.exp (-ε) ^ n / (Real.exp (-ε) ^ j + Real.exp (-ε) ^ (n - j)))

/-- The weights of the certificate for all `ε ≥ 0`. -/
private theorem exists_dual {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ a : ℕ → ℝ, ∑ l ∈ range (n + 1), a l = 2 * endpointBound n ε ∧
      ∀ f : ℕ → ℝ, (∀ l ≤ n, Real.exp (-ε) ^ l * f l ≤ f 0) →
        (∀ l ≤ n, Real.exp (-ε) ^ (n - l) * f l ≤ f n) → ∀ x : ℝ, 0 ≤ f 0 →
        ∑ l ∈ range (n + 1), a l * f l ≤ f 0 * x ^ 2 + f n * (x - 1) ^ 2 := by
  have hr : 0 < Real.exp (-ε) := Real.exp_pos _
  rcases hε.eq_or_lt with rfl | hε
  · refine ⟨fun l => if l = 0 then 1 / 2 else 0, ?_, fun f _ h1 x hf => ?_⟩
    · simp [endpointBound]; norm_num
    · have := h1 0 (by omega)
      simp at this
      simp only [ite_mul, zero_mul]
      rw [sum_ite_eq' (range (n + 1)) 0, ite_eq_left (by simp)]
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sq_nonneg (x - 1)),
        mul_nonneg hf (sq_nonneg (2 * x - 1))]
  · have hr1 : Real.exp (-ε) < 1 := by simpa using hε
    refine ⟨_, ?_, fun f h0 h1 x _ => dual_point hn hr hr1 h0 h1 x⟩
    rw [← sum_div, dualW_sum hn, endpointBound]
    generalize Real.exp (-ε) = r at *
    have : 0 < 1 - r := by linarith
    have : 0 < r ^ n := by positivity
    simp only [ray, pow_zero, Nat.sub_zero, Nat.sub_self]
    generalize ∑ j ∈ Ico 1 n, r ^ n / (r ^ j + r ^ (n - j)) = S
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, add_comm (r ^ n) 1]
    field_simp
    ring

/-! ### Part B. The model -/

/-- The data: `n` annotators, and each annotator gives `m` binary preference labels. -/
abbrev LabelData (n m : ℕ) : Type := Fin n → Fin m → Bool

/-- The law of the data: all labels are independent Bernoulli variables with parameter `p`. -/
noncomputable def labelLaw (n m : ℕ) (p : ℝ) : Measure (LabelData n m) :=
  Measure.pi fun _ : Fin n => bernoulliMask (Fin m) (ENNReal.ofReal p)

/-- Pure `ε`-DP for the replacement of the whole label vector of one annotator. The mechanism is a
map from the data to measures. The data space is finite, so each such map is a kernel. -/
def ReplaceAnnotatorDP {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    (M : LabelData n m → Measure Ω) : Prop :=
  DP ((Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ : Fin n => Fin m → Bool)))
    (Curve.pureDP ε) M

/-- For one annotator, all pairs of label vectors are neighbours. -/
theorem replaceAnnotatorDP_one_iff {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    {M : LabelData 1 m → Measure Ω} :
    ReplaceAnnotatorDP ε M ↔ ∀ (y y' : LabelData 1 m) (S : Set Ω), MeasurableSet S →
      M y' S ≤ ENNReal.ofReal (Real.exp ε) * M y S := by
  constructor
  · intro h y y'
    refine indist_pureDP_iff.1 (h (a := y) (b := y') ⟨0, fun _ => trivial, fun i hi => ?_⟩)
    exact (hi (Subsingleton.elim i 0)).elim
  · intro h y y' _
    exact indist_pureDP_iff.2 (h y y')

/-- The mean squared error `E_p (M(Y) - p)²`. The value `∞` is possible. -/
noncomputable def sqRisk {n m : ℕ} (M : LabelData n m → Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((x - p) ^ 2) ∂(M y) ∂(labelLaw n m p)

/-- The worst-case mean squared error over `p ∈ [0, 1]`. -/
noncomputable def worstRisk {n m : ℕ} (M : LabelData n m → Measure ℝ) : ℝ≥0∞ :=
  ⨆ p ∈ Set.Icc (0 : ℝ) 1, sqRisk M p

/-- The set of the worst-case errors of all private mechanisms with real output. -/
def privateRisks (n m : ℕ) (ε : ℝ) : Set ℝ≥0∞ :=
  {R | ∃ M : LabelData n m → Measure ℝ, (∀ y, IsProbabilityMeasure (M y)) ∧
    ReplaceAnnotatorDP ε M ∧ worstRisk M = R}

/-- The minimax squared error: the infimum of the worst-case errors. -/
noncomputable def minimaxRisk (n m : ℕ) (ε : ℝ) : ℝ≥0∞ := sInf (privateRisks n m ε)

/-! ### Part C. The lower bound -/

private theorem dens_le {P Q ν : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure ν] (hP : P ≪ ν) (hQ : Q ≪ ν) {c : ℝ} (hc : 0 ≤ c)
    (h : P ≤ ENNReal.ofReal c • Q) :
    ∀ᵐ x ∂ν, (P.rnDeriv ν x).toReal ≤ c * (Q.rnDeriv ν x).toReal := by
  have h1 : P.rnDeriv ν ≤ᵐ[ν] fun x => ENNReal.ofReal c * Q.rnDeriv ν x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P ν)
      fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hP, lintegral_const_mul _ (Measure.measurable_rnDeriv Q ν),
      Measure.setLIntegral_rnDeriv hQ]
    simpa using h s
  filter_upwards [h1, Measure.rnDeriv_lt_top Q ν] with x hx hx2
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx2.ne) hx
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

private theorem ofReal_integral_le {ν : Measure ℝ} {h : ℝ → ℝ} (hi : Integrable h ν) :
    ENNReal.ofReal (∫ x, h x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
  exact ENNReal.ofReal_toReal_le

private theorem le_smul_trans {P Q R : Measure ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h1 : P ≤ ENNReal.ofReal a • Q) (h2 : Q ≤ ENNReal.ofReal b • R) :
    P ≤ ENNReal.ofReal (a * b) • R := by
  refine Measure.le_iff.2 fun S _ => ?_
  have e1 := h1 S
  have e2 := h2 S
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2 ⊢
  rw [ENNReal.ofReal_mul ha, mul_assoc]
  exact e1.trans (by gcongr)

/-- **The lower bound on a path of output laws.** -/
private theorem path_lower {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (P : ℕ → Measure ℝ)
    [∀ l, IsProbabilityMeasure (P l)]
    (hup : ∀ l < n, P (l + 1) ≤ ENNReal.ofReal (Real.exp ε) • P l)
    (hdn : ∀ l < n, P l ≤ ENNReal.ofReal (Real.exp ε) • P (l + 1)) :
    ENNReal.ofReal (2 * endpointBound n ε) ≤
      ∫⁻ x, ENNReal.ofReal ((x - 0) ^ 2) ∂(P 0) + ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂(P n) := by
  have hE := Real.exp_pos ε
  -- group privacy from the two ends
  have g0 : ∀ l ≤ n, P l ≤ ENNReal.ofReal (Real.exp ε ^ l) • P 0 := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      rw [pow_succ']
      exact le_smul_trans hE.le (hup l (by omega)) (ih (by omega))
  have g1 : ∀ k l, l + k = n → P l ≤ ENNReal.ofReal (Real.exp ε ^ k) • P n := by
    intro k
    induction k with
    | zero => intro l hl; obtain rfl : l = n := by omega
              simp
    | succ k ih =>
      intro l hl
      rw [pow_succ']
      exact le_smul_trans hE.le (hdn l (by omega)) (ih (l + 1) (by omega))
  have hac : ∀ l ≤ n, P l ≪ P 0 := fun l hl =>
    Measure.absolutelyContinuous_of_le_smul (g0 l hl)
  obtain ⟨a, hsum, ha⟩ := exists_dual hn hε
  let f : ℕ → ℝ → ℝ := fun l x => ((P l).rnDeriv (P 0) x).toReal
  have hinv : ∀ k : ℕ, Real.exp (-ε) ^ k * Real.exp ε ^ k = 1 := fun k => by
    rw [← mul_pow, ← Real.exp_add]; simp
  have hr : ∀ k : ℕ, 0 < Real.exp (-ε) ^ k := fun k => by positivity
  have b0 : ∀ᵐ x ∂(P 0), ∀ l ∈ range (n + 1), Real.exp (-ε) ^ l * f l x ≤ f 0 x := by
    refine (ae_ball_iff (range (n + 1)).countable_toSet).2 fun l hl => ?_
    have hl : l ≤ n := by have := mem_range.1 hl; omega
    filter_upwards [dens_le (hac l hl) (hac 0 (by omega)) (by positivity) (g0 l hl)] with x hx
    have := mul_le_mul_of_nonneg_left hx (hr l).le
    rwa [← mul_assoc, hinv, one_mul] at this
  have b1 : ∀ᵐ x ∂(P 0), ∀ l ∈ range (n + 1), Real.exp (-ε) ^ (n - l) * f l x ≤ f n x := by
    refine (ae_ball_iff (range (n + 1)).countable_toSet).2 fun l hl => ?_
    have hl : l ≤ n := by have := mem_range.1 hl; omega
    filter_upwards [dens_le (hac l hl) (hac n le_rfl) (by positivity)
      (g1 (n - l) l (by omega))] with x hx
    have := mul_le_mul_of_nonneg_left hx (hr (n - l)).le
    rwa [← mul_assoc, hinv, one_mul] at this
  have hint : ∀ l ∈ range (n + 1), Integrable (fun x => a l * f l x) (P 0) := fun l _ =>
    Measure.integrable_toReal_rnDeriv.const_mul _
  have hval : ∫ x, ∑ l ∈ range (n + 1), a l * f l x ∂(P 0) = 2 * endpointBound n ε := by
    rw [integral_finsetSum _ hint, ← hsum]
    refine sum_congr rfl fun l hl => ?_
    rw [integral_const_mul, Measure.integral_toReal_rnDeriv
      (hac l (by have := mem_range.1 hl; omega))]
    simp
  have m0 : Measurable fun x : ℝ => ENNReal.ofReal ((x - 0) ^ 2) := by fun_prop
  have m1 : Measurable fun x : ℝ => ENNReal.ofReal ((x - 1) ^ 2) := by fun_prop
  rw [← hval, ← lintegral_rnDeriv_mul (hac 0 (by omega)) m0.aemeasurable,
    ← lintegral_rnDeriv_mul (hac n le_rfl) m1.aemeasurable,
    ← lintegral_add_left (by fun_prop)]
  refine (ofReal_integral_le (integrable_finsetSum _ hint)).trans (lintegral_mono_ae ?_)
  filter_upwards [b0, b1, Measure.rnDeriv_lt_top (P 0) (P 0), Measure.rnDeriv_lt_top (P n) (P 0)]
    with x h0 h1 t0 t1
  have := ha (fun l => f l x) (fun l hl => h0 l (mem_range.2 (by omega)))
    (fun l hl => h1 l (mem_range.2 (by omega))) x ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal t0.ne,
    ENNReal.ofReal_toReal t1.ne, sub_zero]

private theorem pi_dirac' {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (a : ι → α) :
    (Measure.pi fun i => Measure.dirac (a i)) = Measure.dirac a := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : a ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h,
      Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (h i (Set.mem_univ i)) _]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ∉ s i := by simpa [Set.mem_pi] using h
    rw [Set.indicator_of_notMem h,
      Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]

private theorem labelLaw_zero (n m : ℕ) : labelLaw n m 0 = Measure.dirac fun _ _ => false := by
  have : bernoulliMask (Fin m) (ENNReal.ofReal 0) = Measure.dirac fun _ => false := by
    rw [bernoulliMask, ← pi_dirac']; simp [mix]
  rw [labelLaw, this, pi_dirac']

private theorem labelLaw_one (n m : ℕ) : labelLaw n m 1 = Measure.dirac fun _ _ => true := by
  have : bernoulliMask (Fin m) (ENNReal.ofReal 1) = Measure.dirac fun _ => true := by
    rw [bernoulliMask, ← pi_dirac']; simp [mix]
  rw [labelLaw, this, pi_dirac']

/-- **Lower bound for `n` annotators.** Each `ε`-DP mechanism with real output has a worst-case
squared error of at least `endpointBound n ε`. This holds for each number `m` of labels and for
each `ε ≥ 0`. -/
theorem endpointBound_le_worstRisk {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (M : LabelData n m → Measure ℝ) (hM : ∀ y, IsProbabilityMeasure (M y))
    (hdp : ReplaceAnnotatorDP ε M) : ENNReal.ofReal (endpointBound n ε) ≤ worstRisk M := by
  -- the annotators `0, …, l - 1` give only the label `1`, the others give only the label `0`
  let y : ℕ → LabelData n m := fun l i _ => decide (i.val < l)
  have hadj : ∀ l (hl : l < n), ∀ i : Fin n, ¬ (Grouping.record (Fin n)).mem i ⟨l, hl⟩ →
      y l i = y (l + 1) i := by
    intro l hl i hi
    have hi : i.val ≠ l := fun h => hi (Fin.ext h)
    funext _
    simp only [y, decide_eq_decide]
    omega
  have key := path_lower hn hε (fun l => M (y l))
    (fun l hl => indist_pureDP_iff_le.1 (hdp ⟨⟨l, hl⟩, fun _ => trivial, hadj l hl⟩))
    (fun l hl => indist_pureDP_iff_le.1
      (hdp ⟨⟨l, hl⟩, fun _ => trivial, fun i hi => (hadj l hl i hi).symm⟩))
  have e0 : sqRisk M 0 = ∫⁻ x, ENNReal.ofReal ((x - 0) ^ 2) ∂(M (y 0)) := by
    rw [sqRisk, labelLaw_zero, lintegral_dirac]
    simp [y]
  have e1 : sqRisk M 1 = ∫⁻ x, ENNReal.ofReal ((x - 1) ^ 2) ∂(M (y n)) := by
    rw [sqRisk, labelLaw_one, lintegral_dirac]
    congr 2; funext i _; simp [y]
  rw [← e0, ← e1] at key
  have h0 : sqRisk M 0 ≤ worstRisk M := le_iSup₂_of_le 0 (by simp) le_rfl
  have h1 : sqRisk M 1 ≤ worstRisk M := le_iSup₂_of_le 1 (by simp) le_rfl
  have h2 := key.trans (add_le_add h0 h1)
  rw [ENNReal.ofReal_mul (by norm_num), ← two_mul, ENNReal.ofReal_ofNat] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-! ### Part D. The clipped geometric weights -/

/-- The clipped geometric mechanism on counts `0, …, n`: the probability of the output `j` for the
true count `i`, with the ratio `r`. -/
noncomputable def geomWeight (n : ℕ) (r : ℝ) (i j : ℕ) : ℝ :=
  (if j = 0 then r ^ i else if j = n then r ^ (n - i) else (1 - r) * r ^ ndist i j) / (1 + r)

/-- The released value for the output `j`: the posterior probability of `p = 1` for the uniform
prior on `p = 0` and `p = 1`. -/
noncomputable def estimate (n : ℕ) (r : ℝ) (j : ℕ) : ℝ := r ^ (n - j) / (r ^ j + r ^ (n - j))

/-- The upper tail `P(output ≥ l)` for the true count `i`. -/
private noncomputable def geomTail (n : ℕ) (r : ℝ) (i l : ℕ) : ℝ :=
  if l = 0 then 1 else if n < l then 0 else if i < l then r ^ (l - i) / (1 + r)
    else 1 - r ^ (i + 1 - l) / (1 + r)

private theorem geomWeight_eq_tail {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    geomWeight n r i j = geomTail n r i j - geomTail n r i (j + 1) := by
  have h1 : 1 + r ≠ 0 := by positivity
  unfold geomWeight geomTail ndist
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [show ¬ n < 1 by omega]; field_simp; ring
    · simp [show ¬ n < 1 by omega, show ¬ i < 1 by omega]
  rcases hj.eq_or_lt with rfl | hjn
  · rcases hi.eq_or_lt with rfl | hin
    · simp [hj0.ne']; field_simp; ring
    · simp [hj0.ne', hin]
  · rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp only [hj0.ne', hjn.ne, h, show ¬ n < i + d + 1 by omega, show ¬ n < i + d + 1 + 1 by omega,
        show i < i + d + 1 + 1 by omega, show i + d + 1 + 1 ≠ 0 by omega, ↓reduceIte,
        show i - (i + d + 1) = 0 by omega, zero_add,
        show i + d + 1 - i = d + 1 by omega, show i + d + 1 + 1 - i = d + 2 by omega]
      field_simp; ring
    · simp only [hj0.ne', hjn.ne, show ¬ n < i by omega, show ¬ n < i + 1 by omega,
        show i < i + 1 by omega, show i + 1 ≠ 0 by omega, ↓reduceIte, lt_irrefl,
        show i - i + (i - i) = 0 by omega, show i + 1 - i = 1 by omega]
      field_simp; ring
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp only [hj0.ne', hjn.ne, show ¬ n < j by omega, show ¬ n < j + 1 by omega,
        show ¬ j + d + 1 < j by omega, show ¬ j + d + 1 < j + 1 by omega, Nat.succ_ne_zero,
        ↓reduceIte, show j + d + 1 - j + (j - (j + d + 1)) = d + 1 by omega,
        show j + d + 1 + 1 - j = d + 2 by omega, show j + d + 1 + 1 - (j + 1) = d + 1 by omega]
      field_simp; ring

private theorem abel_sum (τ q : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (τ j - τ (j + 1)) * q j =
      τ 0 * q 0 - τ (n + 1) * q n + ∑ j ∈ range n, τ (j + 1) * (q (j + 1) - q j) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ _ n]; ring

/-- The mean of `q` under the clipped geometric mechanism for the true count `i`. -/
private noncomputable def geomMean (n : ℕ) (r : ℝ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), geomWeight n r i j * q j

private theorem geomMean_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (q : ℕ → ℝ) {i : ℕ}
    (hi : i ≤ n) :
    geomMean n r q i = q 0 + ∑ j ∈ range n, geomTail n r i (j + 1) * (q (j + 1) - q j) := by
  have : geomMean n r q i =
      ∑ j ∈ range (n + 1), (geomTail n r i j - geomTail n r i (j + 1)) * q j :=
    sum_congr rfl fun j hj => by
      rw [geomWeight_eq_tail hn hr hi (by have := mem_range.1 hj; omega)]
  rw [this, abel_sum]
  simp [geomTail]

private theorem geomMean_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : i ≤ n) :
    geomMean n r (fun _ => 1) i = 1 := by
  rw [geomMean_eq hn hr _ hi]; simp

/-- **The difference formula.** -/
private theorem geomMean_diff {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (q : ℕ → ℝ) {i : ℕ}
    (hi : i < n) :
    geomMean n r q (i + 1) - geomMean n r q i =
      (1 - r) / (1 + r) * ∑ j ∈ range n, r ^ ndist i j * (q (j + 1) - q j) := by
  have h1 : 1 + r ≠ 0 := by positivity
  rw [geomMean_eq hn hr q hi, geomMean_eq hn hr q hi.le, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [← sub_mul, ← mul_assoc]
  congr 1
  unfold geomTail ndist
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ n < i + d + 1 + 1 by omega,
      show i + 1 < i + d + 1 + 1 by omega, show i < i + d + 1 + 1 by omega,
      show i + d + 1 + 1 - (i + 1) = d + 1 by omega, show i + d + 1 + 1 - i = d + 2 by omega,
      show i - (i + d + 1) + (i + d + 1 - i) = d + 1 by omega]
    field_simp; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ n < i + 1 by omega, lt_irrefl,
      show i < i + 1 by omega, show i + 1 + 1 - (i + 1) = 1 by omega,
      show i + 1 - i = 1 by omega, show i - i + (i - i) = 0 by omega]
    field_simp; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ n < j + 1 by omega,
      show ¬ j + d + 1 + 1 < j + 1 by omega, show ¬ j + d + 1 < j + 1 by omega,
      show j + d + 1 + 1 + 1 - (j + 1) = d + 2 by omega,
      show j + d + 1 + 1 - (j + 1) = d + 1 by omega,
      show j + d + 1 - j + (j - (j + d + 1)) = d + 1 by omega]
    field_simp; ring

private theorem geomWeight_reflect {n : ℕ} (hn : 1 ≤ n) (r : ℝ) {i j : ℕ} (hi : i ≤ n)
    (hj : j ≤ n) : geomWeight n r (n - i) (n - j) = geomWeight n r i j := by
  unfold geomWeight ndist
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [show n ≠ 0 by omega, show n - (n - i) = i by omega]
  rcases hj.eq_or_lt with rfl | hjn
  · simp [hj0.ne']
  · simp only [show n - j ≠ 0 by omega, show n - j ≠ n by omega, hj0.ne', hjn.ne, ↓reduceIte,
      show n - i - (n - j) + (n - j - (n - i)) = i - j + (j - i) by omega]

private theorem geomMean_reflect {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (q : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    geomMean n r q (n - i) = geomMean n r (fun j => q (n - j)) i := by
  unfold geomMean
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show n + 1 - 1 - j = n - j by omega, geomWeight_reflect hn r hi (by omega)]

/-- A symmetric function that increases away from the center has its largest mean at the end. -/
private theorem geomMean_le_end {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {q : ℕ → ℝ} (hsym : ∀ j ≤ n, q (n - j) = q j)
    (hinc : ∀ j < n, n ≤ 2 * j + 1 → q j ≤ q (j + 1)) {i : ℕ} (hi : i ≤ n) :
    geomMean n r q i ≤ geomMean n r q n := by
  have hstep : ∀ i < n, n ≤ 2 * i + 1 → geomMean n r q i ≤ geomMean n r q (i + 1) := by
    intro i hi h2
    rw [← sub_nonneg, geomMean_diff hn hr q hi]
    refine mul_nonneg (div_nonneg (by linarith) (by linarith)) ?_
    have hrefl := sum_range_reflect (fun j => r ^ ndist i j * (q (j + 1) - q j)) n
    have h3 : 0 ≤ ∑ j ∈ range n, (r ^ ndist i j * (q (j + 1) - q j) +
        r ^ ndist i (n - 1 - j) * (q (n - 1 - j + 1) - q (n - 1 - j))) := by
      refine sum_nonneg fun j hj => ?_
      have hj := mem_range.1 hj
      have e1 : q (n - 1 - j + 1) = q j := by
        rw [← hsym j (by omega)]; congr 1; omega
      have e2 : q (n - 1 - j) = q (j + 1) := by
        rw [← hsym (j + 1) (by omega)]; congr 1; omega
      rw [e1, e2]
      rcases le_total n (2 * j + 1) with h | h
      · have a1 := hinc j hj h
        have a2 : r ^ ndist i (n - 1 - j) ≤ r ^ ndist i j :=
          pow_le_pow_of_le_one hr.le hr1 (by unfold ndist; omega)
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
      · have a1 := hinc (n - 1 - j) (by omega) (by omega)
        rw [e1, e2] at a1
        have a2 : r ^ ndist i j ≤ r ^ ndist i (n - 1 - j) :=
          pow_le_pow_of_le_one hr.le hr1 (by unfold ndist; omega)
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
    rw [sum_add_distrib, hrefl] at h3
    linarith
  have hup : ∀ d i, i + d = n → n ≤ 2 * i + 1 → geomMean n r q i ≤ geomMean n r q n := by
    intro d
    induction d with
    | zero => intro i h _; rw [show i = n by omega]
    | succ d ih => intro i h h2; exact (hstep i (by omega) h2).trans (ih (i + 1) (by omega) (by omega))
  rcases le_total n (2 * i + 1) with h | h
  · exact hup (n - i) i (by omega) h
  · have e : geomMean n r q (n - i) = geomMean n r q i := by
      rw [geomMean_reflect hn r q hi]
      exact sum_congr rfl fun j hj => by
        beta_reduce; rw [hsym j (by have := mem_range.1 hj; omega)]
    rw [← e]
    exact hup i (n - i) (by omega) (by omega)

/-! ### Part E. The centred estimate -/

/-- The centred estimate `2 t_j - 1`. -/
private noncomputable def cent (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (r ^ (n - j) - r ^ j) / (r ^ j + r ^ (n - j))

private theorem cent_reflect {n : ℕ} (r : ℝ) {j : ℕ} (hj : j ≤ n) :
    cent n r (n - j) = - cent n r j := by
  unfold cent
  rw [show n - (n - j) = j by omega, ← neg_div, neg_sub, add_comm]

private theorem cent_mono {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {i j : ℕ} (h : i ≤ j) :
    cent n r i ≤ cent n r j := by
  unfold cent
  have h1 : r ^ j ≤ r ^ i := pow_le_pow_of_le_one hr.le hr1 h
  have h2 : r ^ (n - i) ≤ r ^ (n - j) := pow_le_pow_of_le_one hr.le hr1 (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

private theorem cent_end (n : ℕ) (r : ℝ) : cent n r n = (1 - r ^ n) / (1 + r ^ n) := by
  simp [cent, add_comm]

private theorem estimate_eq {n : ℕ} {r : ℝ} (hr : 0 < r) (j : ℕ) :
    estimate n r j = (1 + cent n r j) / 2 := by
  unfold estimate cent
  have : r ^ j + r ^ (n - j) ≠ 0 := by positivity
  field_simp; ring

private theorem geomMean_cent_lip {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {i : ℕ} (hi : i < n) : geomMean n r (cent n r) (i + 1) - geomMean n r (cent n r) i ≤
      2 * cent n r n * ((1 - r) / (1 + r)) := by
  rw [geomMean_diff hn hr _ hi, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith) (by linarith))
  calc _ ≤ ∑ j ∈ range n, (cent n r (j + 1) - cent n r j) := by
        refine sum_le_sum fun j _ => mul_le_of_le_one_left ?_ (pow_le_one₀ hr.le hr1)
        exact sub_nonneg.2 (cent_mono hr hr1 (Nat.le_succ j))
    _ = _ := by
        have := cent_reflect r (Nat.zero_le n)
        rw [Nat.sub_zero] at this
        rw [sum_range_sub, this]; linarith

private theorem geomMean_cent_far {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (i : ℕ) :
    ∀ d, i + d ≤ n → geomMean n r (cent n r) (i + d) - geomMean n r (cent n r) i ≤
      2 * cent n r n * ((1 - r) / (1 + r)) * d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := geomMean_cent_lip hn hr hr1 (i := i + d) (by omega)
    push_cast
    rw [← add_assoc]
    linarith

private theorem geomMean_sq_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {i : ℕ} (hi : i ≤ n) :
    geomMean n r (fun j => cent n r j ^ 2) i ≤ geomMean n r (fun j => cent n r j ^ 2) n := by
  refine geomMean_le_end hn hr hr1 (fun j hj => ?_) (fun j hj h => ?_) hi
  · simp only [cent_reflect r hj, neg_sq]
  · have h1 := cent_mono (n := n) hr hr1 (Nat.le_succ j)
    have h2 : - cent n r j ≤ cent n r (j + 1) := by
      rw [← cent_reflect r hj.le]; exact cent_mono hr hr1 (by omega)
    simp only [Nat.succ_eq_add_one] at h1 ⊢
    nlinarith

private theorem geomWeight_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (i j : ℕ) :
    0 ≤ geomWeight n r i j := by
  have : 0 ≤ 1 - r := by linarith
  unfold geomWeight
  split_ifs <;> positivity

private theorem geomMean_mono {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {q q' : ℕ → ℝ} {i : ℕ}
    (h : ∀ j ≤ n, q j ≤ q' j) : geomMean n r q i ≤ geomMean n r q' i :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j (by have := mem_range.1 hj; omega))
    (geomWeight_nonneg hr hr1 i j)

private theorem geomMean_sq_bound {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    geomMean n r (fun j => cent n r j ^ 2) n ≤ cent n r n ^ 2 := by
  calc _ ≤ geomMean n r (fun _ => cent n r n ^ 2) n := by
        refine geomMean_mono hr hr1 fun j hj => ?_
        have h1 := cent_mono (n := n) hr hr1 hj
        have h2 : - cent n r j ≤ cent n r n := by
          rw [← cent_reflect r hj]; exact cent_mono hr hr1 (by omega)
        nlinarith
    _ = cent n r n ^ 2 * geomMean n r (fun _ => 1) n := by
        unfold geomMean; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [geomMean_one hn hr le_rfl, mul_one]

/-- The symmetric factor of the last row: `K(n, j) = s_j r^(n-j)`. -/
private noncomputable def symW (n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 1 else if j = n then 1 else 1 - r) / (1 + r)

private theorem geomWeight_last {n : ℕ} (r : ℝ) {j : ℕ} (hj : j ≤ n) :
    geomWeight n r n j = symW n r j * r ^ (n - j) := by
  unfold geomWeight symW ndist
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp; ring
  rcases hj.eq_or_lt with rfl | hjn
  · simp [hj0.ne']
  · simp only [hj0.ne', hjn.ne, ↓reduceIte, show n - j + (j - n) = n - j by omega]; ring

private theorem symW_reflect {n : ℕ} (hn : 1 ≤ n) (r : ℝ) {j : ℕ} (hj : j ≤ n) :
    symW n r (n - j) = symW n r j := by
  unfold symW
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [show n ≠ 0 by omega]
  rcases hj.eq_or_lt with rfl | hjn
  · simp [hj0.ne']
  · simp [show n - j ≠ 0 by omega, show n - j ≠ n by omega, hj0.ne', hjn.ne]

private theorem sum_reflect' (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), f (n - j) = ∑ j ∈ range (n + 1), f j := by
  rw [← sum_range_reflect f]
  exact sum_congr rfl fun j _ => by rw [show n + 1 - 1 - j = n - j by omega]

/-- Calibration of the posterior mean at the endpoint. -/
private theorem geomMean_calib {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    geomMean n r (cent n r) n = geomMean n r (fun j => cent n r j ^ 2) n := by
  let F : ℕ → ℝ := fun j => geomWeight n r n j * (cent n r j - cent n r j ^ 2)
  have h1 : ∀ j ∈ range (n + 1), F (n - j) = - F j := by
    intro j hj
    have hj : j ≤ n := by have := mem_range.1 hj; omega
    simp only [F]
    rw [geomWeight_last r hj, geomWeight_last r (Nat.sub_le n j), symW_reflect hn r hj,
      cent_reflect r hj, show n - (n - j) = j by omega]
    unfold cent
    have : r ^ j + r ^ (n - j) ≠ 0 := by positivity
    field_simp; ring
  have h2 := sum_reflect' n F
  rw [sum_congr rfl h1, sum_neg_distrib] at h2
  have h3 : ∑ j ∈ range (n + 1), F j = 0 := by linarith
  have h4 : geomMean n r (cent n r) n - geomMean n r (fun j => cent n r j ^ 2) n = 0 := by
    rw [← h3]; unfold geomMean; rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [F]; ring
  linarith

/-- The risk at the endpoint is `endpointBound`. -/
private theorem geomMean_end_value {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    1 - geomMean n (Real.exp (-ε)) (fun j => cent n (Real.exp (-ε)) j ^ 2) n =
      4 * endpointBound n ε := by
  have hr := Real.exp_pos (-ε)
  unfold endpointBound
  generalize Real.exp (-ε) = r at *
  let F : ℕ → ℝ := fun j => geomWeight n r n j * (1 - cent n r j ^ 2)
  let S : ℕ → ℝ := fun j => symW n r j * (r ^ n / (r ^ j + r ^ (n - j)))
  have h1 : ∀ j ∈ range (n + 1), F j + F (n - j) = 4 * S j := by
    intro j hj
    have hj : j ≤ n := by have := mem_range.1 hj; omega
    simp only [F, S]
    rw [geomWeight_last r hj, geomWeight_last r (Nat.sub_le n j), symW_reflect hn r hj,
      cent_reflect r hj, show n - (n - j) = j by omega,
      show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add]; congr 1; omega]
    unfold cent
    have : r ^ j + r ^ (n - j) ≠ 0 := by positivity
    field_simp; ring
  have h2 : 2 * ∑ j ∈ range (n + 1), F j = 4 * ∑ j ∈ range (n + 1), S j := by
    rw [mul_sum _ _ (4 : ℝ), ← sum_congr rfl h1, sum_add_distrib, sum_reflect' n F, two_mul]
  have h3 : 1 - geomMean n r (fun j => cent n r j ^ 2) n = ∑ j ∈ range (n + 1), F j := by
    nth_rw 1 [← geomMean_one hn hr le_rfl]
    unfold geomMean; rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [F]; ring
  have h4 : ∑ j ∈ range (n + 1), S j = 2 / (1 + r) * (r ^ n / (1 + r ^ n)) +
      (1 - r) / (1 + r) * ∑ j ∈ Ico 1 n, r ^ n / (r ^ j + r ^ (n - j)) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_succ_top (by omega), mul_sum]
    have : ∑ j ∈ Ico (0 + 1) n, S j =
        ∑ j ∈ Ico 1 n, (1 - r) / (1 + r) * (r ^ n / (r ^ j + r ^ (n - j))) :=
      sum_congr rfl fun j hj => by
        have := mem_Ico.1 hj
        simp [S, symW, show j ≠ 0 by omega, show j ≠ n by omega]
    rw [this]
    simp only [S, symW, pow_zero, Nat.sub_zero, Nat.sub_self, ↓reduceIte, ite_self]
    rw [add_comm (r ^ n) 1]
    ring
  rw [h3]
  rw [h4] at h2
  linear_combination h2 / 2

/-! ### Part F. The risk of the estimate for a fixed count -/

/-- The conditional risk for the count `i`, with `x = 2 p - 1`. -/
private theorem condRisk_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (p : ℝ) {i : ℕ}
    (hi : i ≤ n) : geomMean n r (fun j => (estimate n r j - p) ^ 2) i =
      (geomMean n r (fun j => cent n r j ^ 2) i - 2 * (2 * p - 1) * geomMean n r (cent n r) i +
        (2 * p - 1) ^ 2) / 4 := by
  have h : (2 * p - 1) ^ 2 = (2 * p - 1) ^ 2 * geomMean n r (fun _ => 1) i := by
    rw [geomMean_one hn hr hi, mul_one]
  rw [h]
  unfold geomMean
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun j _ => by beta_reduce; rw [estimate_eq hr]; ring

/-- The conditional risk is below an affine function of the count, and the mean of this affine
function is below the endpoint risk. -/
private theorem condRisk_affine {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hc1 : 2 * cent n r n ^ 2 ≤ 1)
    (hc2 : cent n r n ^ 2 + n * cent n r n * ((1 - r) / (1 + r)) ≤ 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α β : ℝ, (∀ i ≤ n, geomMean n r (fun j => (estimate n r j - p) ^ 2) i ≤ α + β * i) ∧
      α + β * (n * p) ≤ (1 - geomMean n r (fun j => cent n r j ^ 2) n) / 4 := by
  obtain ⟨hp0, hp1⟩ := hp
  have hcal := geomMean_calib hn hr
  have hBc := geomMean_sq_bound hn hr hr1
  have hA0 : geomMean n r (cent n r) 0 = - geomMean n r (cent n r) n := by
    have := geomMean_reflect hn r (cent n r) (le_refl n)
    rw [Nat.sub_self] at this
    rw [this]; unfold geomMean
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by
      beta_reduce; rw [cent_reflect r (by have := mem_range.1 hj; omega)]; ring
  have hsq := fun i (hi : i ≤ n) => geomMean_sq_le hn hr hr1 hi
  have hfar := geomMean_cent_far hn hr hr1
  have hcr := fun i (hi : i ≤ n) => condRisk_eq hn hr p hi
  generalize geomMean n r (fun j => cent n r j ^ 2) = B at *
  generalize geomMean n r (cent n r) = A at *
  generalize hb : (1 - r) / (1 + r) = b at *
  generalize cent n r n = c at *
  rcases le_total (1 / 2) p with h | h
  · refine ⟨(B n - 2 * (2 * p - 1) * (A n - 2 * c * b * n) + (2 * p - 1) ^ 2) / 4,
      - ((2 * p - 1) * c * b), fun i hi => ?_, ?_⟩
    · rw [hcr i hi]
      have h1 := hsq i hi
      have h2 := hfar i (n - i) (by omega)
      rw [show i + (n - i) = n by omega, Nat.cast_sub hi] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * p - 1 by linarith)
      linarith
    · rw [hcal]
      have k1 := mul_nonneg (show 0 ≤ 1 - p by linarith) (mul_nonneg
        (show 0 ≤ 2 * p - 1 by linarith) (sub_nonneg.2 hc2))
      have k2 := mul_nonneg (show 0 ≤ 1 - p by linarith) (mul_nonneg
        (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 hc1))
      have k3 := mul_nonneg (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 hBc)
      linarith
  · refine ⟨(B n + 2 * (1 - 2 * p) * A 0 + (2 * p - 1) ^ 2) / 4,
      (1 - 2 * p) * c * b, fun i hi => ?_, ?_⟩
    · rw [hcr i hi]
      have h1 := hsq i hi
      have h2 := hfar 0 i (by omega)
      rw [zero_add] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 2 * p by linarith)
      linarith
    · rw [hA0, hcal]
      have k1 := mul_nonneg hp0 (mul_nonneg
        (show 0 ≤ 1 - 2 * p by linarith) (sub_nonneg.2 hc2))
      have k2 := mul_nonneg hp0 (mul_nonneg hp0 (sub_nonneg.2 hc1))
      have k3 := mul_nonneg hp0 (sub_nonneg.2 hBc)
      linarith

/-! ### Part G. The mechanism -/

/-- The number of annotators whose label at the position `k` is `1`. -/
def posCount {n m : ℕ} (k : Fin m) (y : LabelData n m) : ℕ := ∑ i, if y i k then 1 else 0

private theorem posCount_le {n m : ℕ} (k : Fin m) (y : LabelData n m) : posCount k y ≤ n := by
  calc _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split_ifs <;> simp
    _ = n := by simp

/-- **The mechanism.** It reads only the label at the position `k` of each annotator. It counts the
labels `1`, applies the clipped geometric mechanism with the ratio `e^(-ε)`, and releases the
posterior mean `estimate`. -/
noncomputable def geomMech (n m : ℕ) (ε : ℝ) (k : Fin m) (y : LabelData n m) : Measure ℝ :=
  ∑ j ∈ range (n + 1), ENNReal.ofReal (geomWeight n (Real.exp (-ε)) (posCount k y) j) •
    Measure.dirac (estimate n (Real.exp (-ε)) j)

private theorem exp_neg_le_one {ε : ℝ} (hε : 0 ≤ ε) : Real.exp (-ε) ≤ 1 := by simpa using hε

theorem geomMech_isProbabilityMeasure {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (k : Fin m)
    (y : LabelData n m) : IsProbabilityMeasure (geomMech n m ε k y) := by
  constructor
  have hr := Real.exp_pos (-ε)
  simp only [geomMech, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => geomWeight_nonneg hr (exp_neg_le_one hε) _ j]
  have := geomMean_one hn hr (posCount_le k y)
  simp only [geomMean, mul_one] at this
  rw [this, ENNReal.ofReal_one]

/-- Counts at distance one have weights within the factor `r`. -/
private theorem geomWeight_ratio {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {i i' : ℕ}
    (h1 : i ≤ i' + 1) (h2 : i' ≤ i + 1) (j : ℕ) :
    r * geomWeight n r i' j ≤ geomWeight n r i j := by
  have hp : ∀ a b : ℕ, b ≤ a + 1 → r * r ^ a ≤ r ^ b := fun a b h => by
    rw [← pow_succ']; exact pow_le_pow_of_le_one hr.le hr1 h
  have h3 : 0 ≤ 1 - r := by linarith
  unfold geomWeight
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact hp _ _ h1
  · exact hp _ _ (by omega)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hp _ _ (by unfold ndist; omega)) h3

theorem geomMech_dp {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (k : Fin m) :
    ReplaceAnnotatorDP ε (geomMech n m ε k) := by
  rintro y y' ⟨u, -, hu⟩
  have hr := Real.exp_pos (-ε)
  have hrest : ∑ i ∈ univ.erase u, (if y i k then 1 else 0) =
      ∑ i ∈ univ.erase u, (if y' i k then 1 else 0 : ℕ) :=
    sum_congr rfl fun i hi => by rw [hu i (ne_of_mem_erase hi)]
  have e1 : posCount k y = _ := (add_sum_erase univ _ (mem_univ u)).symm
  have e2 : posCount k y' = _ := (add_sum_erase univ _ (mem_univ u)).symm
  have c1 : posCount k y ≤ posCount k y' + 1 := by
    rw [e1, e2, hrest]; split_ifs <;> omega
  have c2 : posCount k y' ≤ posCount k y + 1 := by
    rw [e1, e2, hrest]; split_ifs <;> omega
  refine indist_pureDP_iff.2 fun S _ => ?_
  simp only [geomMech, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
  gcongr
  have h := mul_le_mul_of_nonneg_left
    (geomWeight_ratio (n := n) hr (exp_neg_le_one hε) c1 c2 j) (Real.exp_pos ε).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

/-! ### Part H. The worst-case risk of the mechanism -/

private theorem labelLaw_isProb {n m : ℕ} {p : ℝ} (hp : p ≤ 1) :
    IsProbabilityMeasure (labelLaw n m p) := by
  have : Fact (ENNReal.ofReal p ≤ 1) := ⟨by simpa using hp⟩
  unfold labelLaw; infer_instance

private theorem label_mean {n m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin n)
    (k : Fin m) : ∫ y, (if y i k then 1 else 0 : ℝ) ∂(labelLaw n m p) = p := by
  have h1 : ENNReal.ofReal p ≤ 1 := by simpa using hp.2
  have : Fact (ENNReal.ofReal p ≤ 1) := ⟨h1⟩
  have hm : IsProbabilityMeasure
      (mix (ENNReal.ofReal p) (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure _ h1 _ _
  have a1 := (measurePreserving_eval
    (fun _ : Fin n => bernoulliMask (Fin m) (ENNReal.ofReal p)) i).measure_preimage
    (s := {b | b k = true}) (MeasurableSet.of_discrete).nullMeasurableSet
  have a2 := (measurePreserving_eval
    (fun _ : Fin m => mix (ENNReal.ofReal p) (Measure.dirac false) (Measure.dirac true))
    k).measure_preimage (s := {true}) (MeasurableSet.of_discrete).nullMeasurableSet
  have a3 : labelLaw n m p {y | y i k = true} = ENNReal.ofReal p := by
    refine a1.trans (a2.trans ?_)
    simp [mix_apply]
  have e : (fun y : LabelData n m => (if y i k then 1 else 0 : ℝ)) =
      Set.indicator {y | y i k = true} 1 := by
    funext y; simp [Set.indicator_apply]
  rw [e, integral_indicator_one MeasurableSet.of_discrete, measureReal_def, a3,
    ENNReal.toReal_ofReal hp.1]

private theorem posCount_mean {n m : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) :
    ∫ y, (posCount k y : ℝ) ∂(labelLaw n m p) = n * p := by
  have := labelLaw_isProb (n := n) (m := m) hp.2
  have e : ∀ y : LabelData n m, (posCount k y : ℝ) = ∑ i, (if y i k then 1 else 0 : ℝ) := by
    intro y; simp [posCount]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp [label_mean hp]

/-- The conditional risk of the mechanism for the data `y`. -/
private theorem geomMech_inner {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (k : Fin m)
    (y : LabelData n m) (p : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - p) ^ 2) ∂(geomMech n m ε k y) =
      ENNReal.ofReal (geomMean n (Real.exp (-ε))
        (fun j => (estimate n (Real.exp (-ε)) j - p) ^ 2) (posCount k y)) := by
  have hw := geomWeight_nonneg (n := n) (Real.exp_pos (-ε)) (exp_neg_le_one hε) (posCount k y)
  rw [geomMech, lintegral_finsetSum_measure, geomMean,
    ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, ENNReal.ofReal_mul (hw j), smul_eq_mul]

private theorem cent_end_tanh (n : ℕ) (ε : ℝ) :
    cent n (Real.exp (-ε)) n = Real.tanh (n * ε / 2) ∧
      (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) = Real.tanh (ε / 2) := by
  have key : ∀ x : ℝ, (1 - Real.exp (-x)) / (1 + Real.exp (-x)) = Real.tanh (x / 2) := by
    intro x
    have h : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
    have p1 := Real.exp_pos (x / 2)
    have p2 := Real.exp_pos (-(x / 2))
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-Real.exp (-(x / 2))) * h2
  refine ⟨?_, key ε⟩
  rw [cent_end, ← Real.exp_nat_mul, show (n : ℝ) * -ε = -(n * ε) by ring, key]

/-- **The worst-case risk of the mechanism.** If `2 c² ≤ 1` and `c² + n c b ≤ 1`, with
`c = tanh (n ε / 2)` and `b = tanh (ε / 2)`, the worst-case squared error of `geomMech` is exactly
`endpointBound n ε`. -/
theorem geomMech_worstRisk {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (hc1 : 2 * Real.tanh (n * ε / 2) ^ 2 ≤ 1)
    (hc2 : Real.tanh (n * ε / 2) ^ 2 + n * Real.tanh (n * ε / 2) * Real.tanh (ε / 2) ≤ 1)
    (k : Fin m) : worstRisk (geomMech n m ε k) = ENNReal.ofReal (endpointBound n ε) := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (endpointBound_le_worstRisk hn hε _
    (geomMech_isProbabilityMeasure hn hε k) (geomMech_dp hε k))
  have := labelLaw_isProb (n := n) (m := m) hp.2
  obtain ⟨t1, t2⟩ := cent_end_tanh n ε
  rw [← t1] at hc1 hc2
  rw [← t2] at hc2
  have hr := Real.exp_pos (-ε)
  obtain ⟨α, β, h1, h2⟩ := condRisk_affine hn hr (exp_neg_le_one hε) hc1 hc2 hp
  rw [geomMean_end_value hn] at h2
  simp only [sqRisk, geomMech_inner hε]
  have hnn : ∀ y : LabelData n m, 0 ≤ geomMean n (Real.exp (-ε))
      (fun j => (estimate n (Real.exp (-ε)) j - p) ^ 2) (posCount k y) := fun y =>
    sum_nonneg fun j _ => mul_nonneg (geomWeight_nonneg hr (exp_neg_le_one hε) _ j) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∫ y, (α + β * (posCount k y : ℝ)) ∂(labelLaw n m p) :=
        integral_mono Integrable.of_finite Integrable.of_finite
          fun y => h1 _ (posCount_le k y)
    _ = α + β * (n * p) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          posCount_mean hp]
        simp
    _ ≤ _ := h2.trans_eq (by ring)

/-! ### Part I. The exact minimax risk -/

/-- **`n` annotators, a sufficient interval.** Under the two conditions the value
`endpointBound n ε` is the least worst-case squared error for each number `m ≥ 1` of labels. The
minimum is attained by `geomMech`. -/
theorem privateRisks_isLeast {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hc1 : 2 * Real.tanh (n * ε / 2) ^ 2 ≤ 1)
    (hc2 : Real.tanh (n * ε / 2) ^ 2 + n * Real.tanh (n * ε / 2) * Real.tanh (ε / 2) ≤ 1) :
    IsLeast (privateRisks n m ε) (ENNReal.ofReal (endpointBound n ε)) := by
  refine ⟨⟨geomMech n m ε ⟨0, hm⟩, geomMech_isProbabilityMeasure hn hε _, geomMech_dp hε _,
    geomMech_worstRisk hn hε hc1 hc2 _⟩, ?_⟩
  rintro _ ⟨M, hM, hdp, rfl⟩
  exact endpointBound_le_worstRisk hn hε M hM hdp

/-- The minimax risk for `n` annotators in the sufficient interval, as an infimum. -/
theorem minimaxRisk_eq_endpointBound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hc1 : 2 * Real.tanh (n * ε / 2) ^ 2 ≤ 1)
    (hc2 : Real.tanh (n * ε / 2) ^ 2 + n * Real.tanh (n * ε / 2) * Real.tanh (ε / 2) ≤ 1) :
    minimaxRisk n m ε = ENNReal.ofReal (endpointBound n ε) :=
  (privateRisks_isLeast hn hm hε hc1 hc2).csInf_eq

/-- The endpoint value for one annotator. -/
theorem endpointBound_one (ε : ℝ) : endpointBound 1 ε = 1 / (4 * Real.cosh (ε / 2) ^ 2) := by
  have h : Real.exp (-ε) = Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by rw [← Real.exp_add]; simp
  have p1 := Real.exp_pos (ε / 2)
  have p2 := Real.exp_pos (-(ε / 2))
  simp only [endpointBound, Ico_self, sum_empty, mul_zero, add_zero, pow_one]
  rw [Real.cosh_eq, h, ← mul_div_mul_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
  generalize Real.exp (ε / 2) = a at *
  generalize Real.exp (-(ε / 2)) = b at *
  linear_combination (a * b + 1 + 2 * b ^ 2) * h2

/-- `2 tanh² (ε/2) ≤ 1` is the condition `ε ≤ log (3 + 2 √2)`. -/
private theorem tanh_cond {ε : ℝ} (hε : 0 ≤ ε) :
    2 * Real.tanh (ε / 2) ^ 2 ≤ 1 ↔ ε ≤ Real.log (3 + 2 * √2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have e : (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) = (Real.exp ε - 1) / (Real.exp ε + 1) := by
    rw [Real.exp_neg]; field_simp
  rw [← (cent_end_tanh 1 ε).2, e, Real.le_log_iff_exp_le (by positivity), div_pow, ← mul_div_assoc,
    div_le_one (by positivity)]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro h
    have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ Real.exp ε - (3 - 2 * √2) by linarith)]

/-- **Lower bound for one annotator.** For each number `m` of labels and each `ε ≥ 0`, each private
mechanism has a worst-case squared error of at least `1 / (4 cosh² (ε/2))`. -/
theorem one_annotator_lower {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (M : LabelData 1 m → Measure ℝ)
    (hM : ∀ y, IsProbabilityMeasure (M y)) (hdp : ReplaceAnnotatorDP ε M) :
    ENNReal.ofReal (1 / (4 * Real.cosh (ε / 2) ^ 2)) ≤ worstRisk M := by
  rw [← endpointBound_one]; exact endpointBound_le_worstRisk le_rfl hε M hM hdp

/-- **One annotator, the mechanism.** For `0 ≤ ε ≤ log (3 + 2 √2)` the mechanism that reads only the
label at the position `k` has the worst-case squared error `1 / (4 cosh² (ε/2))`. -/
theorem one_annotator_attained {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ Real.log (3 + 2 * √2))
    (k : Fin m) :
    worstRisk (geomMech 1 m ε k) = ENNReal.ofReal (1 / (4 * Real.cosh (ε / 2) ^ 2)) := by
  have h := (tanh_cond hε).2 hε1
  rw [← endpointBound_one]
  refine geomMech_worstRisk le_rfl hε ?_ ?_ k
  · simpa using h
  · simp only [Nat.cast_one, one_mul]; linarith

/-- For one annotator the mechanism is randomized response on the label at the position `k`. It
releases `e^ε / (1 + e^ε)` for the randomized label `1` and `1 / (1 + e^ε)` for the randomized
label `0`. -/
theorem geomMech_one_eq_rr {m : ℕ} (ε : ℝ) (k : Fin m) (y : LabelData 1 m) :
    geomMech 1 m ε k y = (rr ε (y 0 k)).map
      fun b => if b then Real.exp ε / (1 + Real.exp ε) else 1 / (1 + Real.exp ε) := by
  have hE := Real.exp_pos ε
  have e1 : 1 / (1 + Real.exp (-ε)) = Real.exp ε / (1 + Real.exp ε) := by
    rw [Real.exp_neg]; field_simp; ring
  have e2 : Real.exp (-ε) / (1 + Real.exp (-ε)) = 1 / (1 + Real.exp ε) := by
    rw [Real.exp_neg]; field_simp; ring
  have hf : Measurable fun b : Bool =>
      if b then Real.exp ε / (1 + Real.exp ε) else 1 / (1 + Real.exp ε) := .of_discrete
  rw [rr, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hf,
    Measure.map_dirac' hf]
  any_goals exact hf.aemeasurable
  have hc : posCount k y = if y 0 k then 1 else 0 := Fin.sum_univ_one _
  rw [geomMech, hc]
  cases y 0 k <;>
    simp [sum_range_succ, geomWeight, estimate, -one_div, e1, e2, add_comm]

/-- **The exact minimax risk for one annotator.** For `0 ≤ ε ≤ log (3 + 2 √2)` and each number
`m ≥ 1` of labels, `1 / (4 cosh² (ε/2))` is the least worst-case squared error. The minimum is
attained. -/
theorem one_annotator_isLeast {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ Real.log (3 + 2 * √2)) :
    IsLeast (privateRisks 1 m ε) (ENNReal.ofReal (1 / (4 * Real.cosh (ε / 2) ^ 2))) := by
  refine ⟨⟨geomMech 1 m ε ⟨0, hm⟩, geomMech_isProbabilityMeasure le_rfl hε _, geomMech_dp hε _,
    one_annotator_attained hε hε1 _⟩, ?_⟩
  rintro _ ⟨M, hM, hdp, rfl⟩
  exact one_annotator_lower hε M hM hdp

/-- The minimax risk for one annotator, as an infimum. -/
theorem one_annotator_minimaxRisk {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ Real.log (3 + 2 * √2)) :
    minimaxRisk 1 m ε = ENNReal.ofReal (1 / (4 * Real.cosh (ε / 2) ^ 2)) :=
  (one_annotator_isLeast hm hε hε1).csInf_eq

/-- More labels from the same annotator do not change the minimax risk in this range. -/
theorem one_annotator_labels_do_not_help {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ Real.log (3 + 2 * √2)) : minimaxRisk 1 m ε = minimaxRisk 1 1 ε := by
  rw [one_annotator_minimaxRisk hm hε hε1, one_annotator_minimaxRisk le_rfl hε hε1]

/-- **The range is necessary for this mechanism.** For `ε > log (3 + 2 √2)` the worst-case error of
`geomMech` for one annotator is larger than `1 / (4 cosh² (ε/2))`. This says nothing about other
mechanisms. -/
theorem one_annotator_above_range {m : ℕ} {ε : ℝ} (hε1 : Real.log (3 + 2 * √2) < ε) (k : Fin m) :
    ENNReal.ofReal (1 / (4 * Real.cosh (ε / 2) ^ 2)) < worstRisk (geomMech 1 m ε k) := by
  have hε : 0 ≤ ε := (Real.log_nonneg (by linarith [Real.sqrt_nonneg 2])).trans hε1.le
  have hc : 1 < 2 * Real.tanh (ε / 2) ^ 2 := by
    by_contra h
    exact absurd ((tanh_cond hε).1 (not_lt.1 h)) (not_le.2 hε1)
  have hr := Real.exp_pos (-ε)
  have hprob := labelLaw_isProb (n := 1) (m := m) (p := 1 / 2) (by norm_num)
  have ht : cent 1 (Real.exp (-ε)) 1 = Real.tanh (ε / 2) := by
    have := (cent_end_tanh 1 ε).1
    simpa using this
  have hsq : ∀ i ≤ 1, geomMean 1 (Real.exp (-ε)) (fun j => cent 1 (Real.exp (-ε)) j ^ 2) i =
      Real.tanh (ε / 2) ^ 2 := by
    intro i hi
    have h0 := cent_reflect (n := 1) (Real.exp (-ε)) (j := 1) le_rfl
    rw [Nat.sub_self] at h0
    have h1 := geomMean_one le_rfl hr hi
    simp only [geomMean, sum_range_succ, range_zero, sum_empty, zero_add, mul_one] at h1 ⊢
    rw [h0, neg_sq, ht, ← add_mul, h1, one_mul]
  have hrisk : sqRisk (geomMech 1 m ε k) (1 / 2) = ENNReal.ofReal (Real.tanh (ε / 2) ^ 2 / 4) := by
    simp only [sqRisk, geomMech_inner hε, condRisk_eq le_rfl hr _ (posCount_le k _),
      hsq _ (posCount_le k _)]
    norm_num
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le (f := fun p _ => sqRisk (geomMech 1 m ε k) p) (1 / 2)
    (by norm_num) le_rfl)
  have hval := geomMean_end_value le_rfl ε
  rw [hsq 1 le_rfl, endpointBound_one] at hval
  rw [hrisk]
  refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end AnnotatorMinimax
end DPLean
