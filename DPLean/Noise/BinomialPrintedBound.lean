import DPLean.Core.Indist

/-!
# The printed bound of the binomial mechanism (cpSGD, Theorem 1)

**The setting.** Agarwal, Suresh, Yu, Kumar and McMahan, *cpSGD: Communication-efficient and differentially-private distributed SGD*
(arXiv 1805.10559v1, 27 May 2018; NeurIPS 2018), add binomial noise to an integer query `f` with values in `ℤ^d`. The output is
`f(D) + s (Z - N p)`. The coordinates of `Z` are independent `Bin(N, p)` variables, `0 < p < 1`, and `s = 1/j` for a positive integer
`j`. The numbers `Δ₁, Δ₂, Δ_∞` bound the three norms of the query difference of adjacent data sets. With `V = N p (1 - p)`, Theorem 1
has the two hypotheses `V ≥ 23 log(10 d/δ)` and `V ≥ 2 Δ_∞ / s`. The guarantee is `(ε, δ)`-DP, and in arXiv v1 (Equation (7)) `ε` is

`Δ₂ √(2 log(1.25/δ)) / (s √V) + (Δ₂ c_p √(log(10/δ)) + Δ₁ b_p) / (s V (1 - δ/10))`
`+ ((2/3) Δ_∞ log(1.25/δ) + Δ_∞ d_p log(20 d/δ) log(10/δ)) / (s V)`.

The NeurIPS version (Equation (6)) has `d_p` in the place of `2/3`. The two formulas are equal at `p = 1/2`. The appendix defines
`b_p`, `c_p`, `d_p` (`cpB`, `cpC`, `cpD` here). At `p = 1/2` the definition gives `c_p = 7 √2 / 4` (`cpC_half_eq`), and the theorem
gives separately the value `5/2`. This file has all four formulas: `arxivEps`, `arxivEps'`, `neuripsEps`, `neuripsEps'` (the prime is
for `5/2`). `CpSGDTheoremOne E` formalizes the privacy clause of Theorem 1 with the formula `E`, for positive dimension, `0 < δ < 1`
and the three sensitivity bounds. The referee report found no upper limit on `ε` in Theorem 1, so `CpSGDTheoremOne` has none. The
mean-squared-error identity of Theorem 1 is not a part of this predicate.

**The reading of `b_p`.** Theorem 1 permits `0 < p < 1`. Its appendix assumes `p ≤ 1/2` during the proof, by an appeal to symmetry. But
the printed coefficient `b_p` is signed, and it is not symmetric under `p ↦ 1 - p`. This file evaluates `b_p` at the given `p`, as
printed in arXiv Equation (17) and in Equation (16) of the accessible NeurIPS appendix. Only the asymmetric example (`p = 99/100`)
depends on this reading. The scalar examples have `p = 1/2`.

**The results.**

* *The scalar symmetric example.* `d = 1`, `N = 8000`, `p = 1/2`, `s = 1`, query values `0` and `1000`, `δ = 1/10`. Both numeric
  hypotheses hold (`cpSGD_hypotheses`). The four printed values of `ε` are below `77` (`printedEps_lt`). For `P` the output law for
  `1000`, `Q` the output law for `0`, and the event `A = {x ≥ 750}`, the gap `P(A) - e^ε Q(A)` is more than `0.967` at each printed
  `ε` (`binomial_gap_printed`), and also at each `ε ≤ 100` (`binomial_gap`). Theorem 1 claims at most `0.1`. So the inequality as
  printed fails for these parameters (`not_cpSGDTheoremOne`).
* *Each `δ` in `(0, 1)`.* With `d = 1`, `s = 1`, `p = 1/2`, there are for each `δ` in `(0, 1)` numbers `N` and `Δ` for which both
  hypotheses hold and the inequality as printed fails (`exists_gap_of_delta`). This is true for all constants `c` and `κ` in the
  places of `c_p` and of `2/3`.
* *An asymmetric example with `ε < 1`.* `d = 65025`, `N = 100000`, `p = 99/100`, `s = 1`, query values `0` and `(1, …, 1)`,
  `δ = 1/10`. Both hypotheses hold (`asymmetric_hypotheses`). With the signed `b_p` at `p = 99/100` (the reading above), which is
  negative here (`cpB_asym`), the printed `ε` is in `(0, 1)` (`asymmetric_eps`). The event `∑ x_i ≥ d/2` has a gap of more than
  `0.75` (`asymmetric_gap`). So under this reading the inequality as printed fails for these parameters also with the additional
  restriction `ε ≤ 1` (`not_cpSGDClaim_small`). This is one value of `p`; it is not a statement about each `p ≠ 1/2`.
* *The exact replacement.* Let `s = 1/j` with `j > 0`, and `δ ≥ 0`. The mechanism is `(ε, δ)`-DP if and only if a finite sum
  (`shiftDelta`) is at most `δ` for each oriented shift `h = j (f(a) - f(b))` with `Adj a b` (`binomialMech_dp_iff`). If there is an
  adjacent pair and the coordinate differences are uniformly bounded, then one adjacent pair attains the maximum of this sum, and
  this maximum is the smallest valid `δ ≥ 0` (`binomialMech_isLeast_delta`).
* *An analytic sufficient bound.* Let `0 < δ ≤ 1`, `a = √((N/2) log(2 d/δ))` and `H = Δ_∞ / s`, and let `a + H < min(N p, N (1 - p))`.
  Let `L` be the maximum of `|log((N - k) p / ((k + 1) (1 - p)))|` over the integers `0 ≤ k < N` with `|k - N p| ≤ a + H` (the
  condition is on the lower index `k` of the pair `k, k + 1`). Then the mechanism is `((Δ₁/s) L, δ)`-DP (`binomialMech_dp_stepLoss`).

**The proof.** In the scalar example, Chebyshev's bound gives `P(A) ≥ 1 - 2000/250² = 0.968`, and Hoeffding's bound gives
`Q(A) ≤ e^(-140.625)`. In the asymmetric example, Chebyshev's bound for the sum of the coordinates applies to both laws. The exact
replacement is the sum of the positive parts of `B(v) - e^ε B(v - h)`; one event that attains the maximum
consists of the points with a positive term (points with the term zero can be added). For the
sufficient bound, Hoeffding's bound and a union bound give an exceptional set of probability at most `δ`; outside this set the log
ratio telescopes along the integers between `v_i` and `v_i - h_i`.

**Verdicts for the two versions** (from the referee report `reviews/codex_scan8_train_check.md`, Section 3.1). For each row, the
verdict is "confirmed, the inequality as printed fails" for arXiv v1 and for NeurIPS 2018.

| Example | In this file |
|---|---|
| `N = 480`, `Δ = 60`, `δ = 0.5` | no, only a computation in the report |
| `N = 8000`, `Δ = 1000`, `δ = 0.1` | **yes**, for both values of `c_{1/2}` |
| `N = 16000`, `Δ = 2000`, `δ = 10⁻⁶` | no, only a computation in the report |
| `N = 4 · 10⁶`, `Δ = 3000`, `δ = 0.1` | no, only a computation in the report |
| `N = 4 · 10⁸`, `Δ = 25000`, `δ = 10⁻³` | no, only a computation in the report |
| `N = 4 · 10⁸`, `Δ = 20000`, `δ = 10⁻⁵` | no, only a computation in the report |
| the asymmetric example, `p = 99/100` | **yes**; for NeurIPS with the signed `b_p` of the accessible appendix |

The report used a web-readable copy of the NeurIPS appendix. The official supplement (a ZIP archive) was not read.

**Modelling choices** (Section 3.3 of the report; the two asymmetric rows are from the later external audit).

| Choice | Verdict |
|---|---|
| Two adjacent data sets, with an arbitrary neighbouring relation | matches the paper |
| Query values `0` and `Δ` (integer query) | matches the paper |
| Dimension one | matches the paper (permitted) |
| `p = 1/2` | matches the paper (explicitly discussed) |
| `s = 1` | matches the paper (`j = 1`) |
| `N` even | matches the paper (permitted) |
| `Δ₁ = Δ₂ = Δ_∞ = Δ` | matches the paper (exact scalar sensitivities) |
| Asymmetric example: query values `0` and `(1, …, 1)`, with the exact `Δ₁ = 65025`, `Δ₂ = 255`, `Δ_∞ = 1` | matches the paper |
| Asymmetric example: the signed `b_p` at `p = 99/100` | the reading above |
| Centring by `N p` | matches the paper |
| Probabilities before the subtraction of `N p` | matches the paper (common translation) |
| A test of the complete output | matches the paper |
| The shifted law against the law without shift | matches the paper (both orientations can be adjacent) |
| The full binomial support | matches the paper (no truncation) |
| A tail event | matches the paper (the definition is about all events) |
| `ε` above one is allowed | matches the paper (Theorem 1 has no restriction) |
| An additional bound on `ε` | **not in the paper**; an additional hypothesis, used only in `not_cpSGDClaim_small` |
| `c_{1/2} = 5/2` | matches the paper (value in Theorem 1) |
| `c_{1/2} = 7 √2 / 4` | matches the paper (value from the appendix) |

In `CpSGDClaim` the adjacency relation is on a type in the lowest universe. The paper says "for any `δ`"; the interval `(0, 1)` is a
choice of this file, and all the examples are inside it. The paper defines the sensitivities as maxima; `SensitivityBounds` permits
upper bounds, and the examples use the exact values. (This matters because a negative `b_p` makes the printed `ε` smaller when `Δ₁` is
larger.)

`DP` is the library definition: for `Adj a b`, it bounds the output probability at `b` by the output probability at `a`. So the ordered
pair in Equation (3) of the paper is `(b, a)`. The examples use one directed edge on `Bool`. If the reverse edge is added, the
sensitivity bounds and the violating event do not change.

**The step in the published proof** (Section 3.8 of the report; not formalized here). The proof needs a bound of
`Pr[T = v] / Pr[T = v - Δ]` on a set that has a high probability under the law of `T`. The calculation bounds the reciprocal of this
ratio on that set.

**What is not affected** (Sections 3.10 and 3.11 of the report). The mean-squared-error identity of the noise in Theorem 1 is valid.
The quantizer is unbiased for inputs in its range. The general conversion from a high-probability sensitivity bound to a privacy bound
is valid if the sensitivity bound is valid. The paper introduces Corollaries 2 and 3 under the restriction `ε ≤ 1`. The report did not
establish a failure of these corollaries. It gives separate examples in which the unrestricted privacy inequalities of Theorems 3 and 4
(mean estimation), as printed, fail for the selected parameters. Those examples are not in this file. The examples do not reproduce the
training experiments (privacy labels `ε = 2` and `ε = 4`, `δ = 10⁻⁹`). The accuracy measurements stay as empirical observations, and
Theorem 1 alone cannot certify the privacy labels.

**Limits.** Numerically, the two printed values of `ε` in the scalar example are approximately `62.08` and `62.11`; this is a very weak
guarantee. The scalar symmetric examples of the report have `ε > 1`. The case `p = 1/2` and `ε ≤ 1` is open here: this file does not
prove the printed formula for it, and the finite search of the report found no failure in the scalar symmetric cases that it tested. The
asymmetric example gives no conclusion for that case. The exact replacement is a finite sum over `(N + 1)^d` points, not a closed
formula.

**Earlier work.** Partly known. Balle and Wang (arXiv 1805.06530, Theorem 4) and Zhao et al. (arXiv 1911.12060, Theorem 1) analyse the
limits of the classical Gaussian formula `√(2 log(1.25/δ))` at large `ε`. Jin et al. (arXiv 2302.09624, Theorem 1) give a closely
related calculation for the scalar binomial mechanism. Koskela et al. (arXiv 2006.07134, Lemma 4 and Section 6.2) give the finite
privacy-loss calculation and discuss binomial noise. The exact replacement applies these ideas to the oriented integer shifts of the
query. We did not find an earlier explicit account of the failure of the printed cpSGD inequality for these parameters.

The numeric checks were made with a working script that is not in the repository.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace DPLean

/-! ### Moments and tails of the binomial law -/

private lemma memLp_bin (N : ℕ) (p : I) (f : ℕ → ℝ) : MemLp f 2 Bin(N, p) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_binomial _)

private lemma bin_mean (N : ℕ) (p : I) : ∫ k, (k : ℝ) ∂Bin(N, p) = N * p := by
  have h : HasLaw (fun k : ℕ => (k : ℝ)) Bin(ℝ, N, p) Bin(N, p) := ⟨by fun_prop, rfl⟩
  rw [integral_of_hasLaw_binomial h, mul_comm]

/-- The second central moment of `Bin(N, p)` is `N p (1 - p)`. -/
private lemma bin_variance (N : ℕ) (p : I) :
    Var[fun k : ℕ => (k : ℝ); Bin(N, p)] = N * p * (1 - p) := by
  rw [variance_eq_integral (by fun_prop), bin_mean, integral_binomial]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : Finset.Iic 0 = {0} := rfl
    simp [h0]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h := bernstein.variance hN.ne' p
  have h2 : (N : ℝ) * p * (1 - p) = N ^ 2 * ((p : ℝ) * (1 - p) / N) := by field_simp
  rw [h2, ← h, ← Nat.range_succ_eq_Iic, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bernstein_apply, smul_eq_mul]
  simp only [bernstein.z]
  field_simp
  ring

/-- Hoeffding's lemma for one centred bit. -/
private lemma bit_mgf (p : I) (t : ℝ) :
    (p : ℝ) * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (0 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  have hb : ∀ᵐ k ∂Bin(1, p), ((k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h := ae_le_of_hasLaw_binomial (X := id) (P := Bin(1, p)) (n := 1) (p := p)
      ⟨by fun_prop, Measure.map_id⟩
    filter_upwards [h] with k hk
    exact ⟨by positivity, by exact_mod_cast hk⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (by fun_prop) hb).mgf_le t
  rw [mgf, bin_mean, integral_binomial, ← Nat.range_succ_eq_Iic] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  convert h using 1
  · simp
    ring
  · congr 1
    simp
    ring

/-- The centred binomial variable is sub-Gaussian with the variance proxy `N / 4`. -/
private lemma bin_subgaussian (N : ℕ) (p : I) :
    HasSubgaussianMGF (fun k : ℕ => (k : ℝ) - N * p) ((N : ℝ≥0) / 4) Bin(N, p) := by
  refine ⟨fun t => integrable_binomial _, fun t => ?_⟩
  have hp0 := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have key : mgf (fun k : ℕ => (k : ℝ) - N * p) Bin(N, p) t =
      ((p : ℝ) * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (0 - p))) ^ N := by
    rw [mgf, integral_binomial, ← Nat.range_succ_eq_Iic, add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ N := by simpa [Nat.lt_succ_iff] using hk
    have e : Real.exp (t * ((k : ℝ) - N * p)) =
        Real.exp (t * (1 - p)) ^ k * Real.exp (t * (0 - p)) ^ (N - k) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk]
      congr 1; ring
    rw [smul_eq_mul, e, mul_pow, mul_pow]; ring
  rw [key]
  calc _ ≤ Real.exp (t ^ 2 / 8) ^ N := by gcongr; exact bit_mgf p t
    _ = _ := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Hoeffding's bound for the upper tail. -/
private lemma bin_upper {N : ℕ} (p : I) {a : ℝ} (ha : 0 ≤ a) :
    Bin(N, p).real {k | a ≤ (k : ℝ) - N * p} ≤ Real.exp (-(2 * a ^ 2 / N)) := by
  refine ((bin_subgaussian N p).measure_ge_le ha).trans_eq ?_
  congr 1; push_cast
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · field_simp; ring

/-- Hoeffding's bound for both tails. -/
private lemma bin_two_sided {N : ℕ} (p : I) {a : ℝ} (ha : 0 ≤ a) :
    Bin(N, p).real {k | a ≤ |(k : ℝ) - N * p|} ≤ 2 * Real.exp (-(2 * a ^ 2 / N)) := by
  have h2 : Bin(N, p).real {k | a ≤ -((k : ℝ) - N * p)} ≤ Real.exp (-(2 * a ^ 2 / N)) := by
    refine ((bin_subgaussian N p).neg.measure_ge_le ha).trans_eq ?_
    congr 1; push_cast
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · field_simp; ring
  have hs : {k : ℕ | a ≤ |(k : ℝ) - N * p|} =
      {k : ℕ | a ≤ (k : ℝ) - N * p} ∪ {k : ℕ | a ≤ -((k : ℝ) - N * p)} := by
    ext k; simp [le_abs]
  rw [hs]
  linarith [measureReal_union_le (μ := Bin(N, p)) {k : ℕ | a ≤ (k : ℝ) - N * p}
    {k | a ≤ -((k : ℝ) - N * p)}, bin_upper (N := N) p ha]

/-! ### The mechanism and the printed bound -/

/-- The noise in the integer coordinates: `d` independent `Bin(N, p)` variables. -/
noncomputable def binNoise (d N : ℕ) (p : I) : Measure (Fin d → ℕ) := Measure.pi fun _ => Bin(N, p)

instance (d N : ℕ) (p : I) : IsProbabilityMeasure (binNoise d N p) := by
  unfold binNoise; infer_instance

/-- The output for the noise value `z`: `q + s (z - N p)`, coordinate by coordinate. -/
noncomputable def binOutput (d N : ℕ) (p : I) (s : ℝ) (q : Fin d → ℤ) (z : Fin d → ℕ) : Fin d → ℝ :=
  fun i => q i + s * (z i - N * p)

/-- The binomial mechanism of cpSGD: the law of `q + s (Z - N p)`, where `q` is the integer query value and the coordinates of `Z`
are independent `Bin(N, p)` variables. -/
noncomputable def binomialMech (d N : ℕ) (p : I) (s : ℝ) (q : Fin d → ℤ) : Measure (Fin d → ℝ) :=
  (binNoise d N p).map (binOutput d N p s q)

/-- The coefficient `b_p = (2/3) (p² + (1 - p)²) + (1 - 2 p)`. It is signed: it can be negative for `p > 1/2`. -/
noncomputable def cpB (p : ℝ) : ℝ := 2 / 3 * (p ^ 2 + (1 - p) ^ 2) + (1 - 2 * p)

/-- The coefficient `c_p = √2 (3 p³ + 3 (1 - p)³ + 2 p² + 2 (1 - p)²)` (the defining expression). -/
noncomputable def cpC (p : ℝ) : ℝ := √2 * (3 * p ^ 3 + 3 * (1 - p) ^ 3 + 2 * p ^ 2 + 2 * (1 - p) ^ 2)

/-- The coefficient `d_p = (4/3) (p² + (1 - p)²)`. -/
noncomputable def cpD (p : ℝ) : ℝ := 4 / 3 * (p ^ 2 + (1 - p) ^ 2)

/-- The coefficient `c_p` with the value `5/2` at `p = 1/2`, which the theorem gives separately. -/
noncomputable def cpC' (p : ℝ) : ℝ := if p = 1 / 2 then 5 / 2 else cpC p

/-- The common shape of the printed epsilon, with `V = N p (1 - p)`. The argument `c` is the value of `c_p`, and `κ` is the
coefficient of `Δ_∞ log(1.25/δ)` in the last term (`2/3` in arXiv v1, `d_p` in the NeurIPS version). -/
noncomputable def cpEps (c κ : ℝ) (d N : ℕ) (p s Δ₁ Δ₂ Δi δ : ℝ) : ℝ :=
  Δ₂ * √(2 * Real.log (1.25 / δ)) / (s * √(N * p * (1 - p))) +
  (Δ₂ * c * √(Real.log (10 / δ)) + Δ₁ * cpB p) / (s * (N * p * (1 - p)) * (1 - δ / 10)) +
  (κ * Δi * Real.log (1.25 / δ) + Δi * cpD p * Real.log (20 * d / δ) * Real.log (10 / δ)) /
    (s * (N * p * (1 - p)))

/-- The type of a formula for epsilon: a function of `d, N, p, s, Δ₁, Δ₂, Δ_∞, δ`. -/
abbrev EpsFormula := ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The epsilon of Theorem 1 as printed in arXiv 1805.10559v1, Equation (7), with the defining expression for `c_p`. -/
noncomputable def arxivEps : EpsFormula := fun d N p => cpEps (cpC p) (2 / 3) d N p

/-- The arXiv formula with the value `c_{1/2} = 5/2`. -/
noncomputable def arxivEps' : EpsFormula := fun d N p => cpEps (cpC' p) (2 / 3) d N p

/-- The epsilon of Theorem 1 as printed in the NeurIPS 2018 version, Equation (6), with the defining expression for `c_p`. -/
noncomputable def neuripsEps : EpsFormula := fun d N p => cpEps (cpC p) (cpD p) d N p

/-- The NeurIPS formula with the value `c_{1/2} = 5/2`. -/
noncomputable def neuripsEps' : EpsFormula := fun d N p => cpEps (cpC' p) (cpD p) d N p

/-- `Δ₁`, `Δ₂` and `Δ_∞` bound the three norms of the query difference for all adjacent pairs. -/
def SensitivityBounds {D : Type} {d : ℕ} (Adj : D → D → Prop) (f : D → Fin d → ℤ) (Δ₁ Δ₂ Δi : ℝ) : Prop :=
  ∀ a b, Adj a b → ∑ i, |(f b i : ℝ) - f a i| ≤ Δ₁ ∧ √(∑ i, ((f b i : ℝ) - f a i) ^ 2) ≤ Δ₂ ∧
    ∀ i, |(f b i : ℝ) - f a i| ≤ Δi

/-- The statement of Theorem 1 with the formula `E` for epsilon, restricted to the parameters for which the value of `E` satisfies
`R`. For each data type, each adjacency relation, each integer query with the sensitivity bounds, and each `s = 1/j`: if
`N p (1 - p) ≥ 23 log(10 d/δ)` and `N p (1 - p) ≥ 2 Δ_∞ / s`, then the mechanism is `(E, δ)`-DP. -/
def CpSGDClaim (E : EpsFormula) (R : ℝ → Prop) : Prop :=
  ∀ (D : Type) (Adj : D → D → Prop) (d N j : ℕ) (p : I) (f : D → Fin d → ℤ) (Δ₁ Δ₂ Δi δ : ℝ),
    0 < d → 0 < j → (0 : ℝ) < p → (p : ℝ) < 1 → 0 < δ → δ < 1 → SensitivityBounds Adj f Δ₁ Δ₂ Δi →
    23 * Real.log (10 * d / δ) ≤ N * p * (1 - p) → 2 * Δi / (1 / j) ≤ N * p * (1 - p) →
    R (E d N p (1 / j) Δ₁ Δ₂ Δi δ) →
    DP Adj (Curve.approx (E d N p (1 / j) Δ₁ Δ₂ Δi δ) (ENNReal.ofReal δ))
      (fun a => binomialMech d N p (1 / j) (f a))

/-- The statement of Theorem 1 as printed, with the formula `E` for epsilon. It has no upper limit on epsilon. -/
def CpSGDTheoremOne (E : EpsFormula) : Prop := CpSGDClaim E fun _ => True

private lemma binOutput_measurable (d N : ℕ) (p : I) (s : ℝ) (q : Fin d → ℤ) :
    Measurable (binOutput d N p s q) := Measurable.of_discrete

private lemma mech_real (d N : ℕ) (p : I) (s : ℝ) (q : Fin d → ℤ) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    (binomialMech d N p s q).real S = (binNoise d N p).real {z | binOutput d N p s q z ∈ S} :=
  map_measureReal_apply (binOutput_measurable d N p s q) hS

instance (d N : ℕ) (p : I) (s : ℝ) (q : Fin d → ℤ) : IsProbabilityMeasure (binomialMech d N p s q) :=
  (Measure.isProbabilityMeasure_map_iff (binOutput_measurable d N p s q).aemeasurable).2 inferInstance

/-- Chebyshev's bound for the sum of the coordinates of the noise. -/
private lemma noise_sum_chebyshev (d N : ℕ) (p : I) {c : ℝ} (hc : 0 < c) :
    (binNoise d N p).real {z | c ≤ |(∑ i, (z i : ℝ)) - d * (N * p)|} ≤
      d * (N * p * (1 - p)) / c ^ 2 := by
  have hX : ∀ _ : Fin d, MemLp (fun k : ℕ => (k : ℝ)) 2 Bin(N, p) := fun _ => memLp_bin N p _
  have hY : ∀ i : Fin d, MemLp (fun z : Fin d → ℕ => (z i : ℝ)) 2 (binNoise d N p) := fun i =>
    (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => Bin(N, p)) i)
  have hv := variance_sum_pi hX
  have hm : ∫ z, (∑ i : Fin d, fun z : Fin d → ℕ => (z i : ℝ)) z ∂(binNoise d N p) =
      d * (N * p) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hY i).integrable (by norm_num)]
    have : ∀ i : Fin d, ∫ z, ((z i : ℕ) : ℝ) ∂(binNoise d N p) = N * p := fun i => by
      rw [← bin_mean, ← (measurePreserving_eval (fun _ : Fin d => Bin(N, p)) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      rfl
    simp [this]
  have h := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hY i) hc
  rw [hm] at h
  change _ ≤ ENNReal.ofReal (Var[_; Measure.pi _] / _) at h
  rw [hv] at h
  simp only [bin_variance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_apply] at h
  have hp1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have hp0 := p.2.1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The probability of an event for one coordinate of the noise. -/
private lemma noise_coord (d N : ℕ) (p : I) (i : Fin d) (S : Set ℕ) :
    (binNoise d N p).real {z | z i ∈ S} = Bin(N, p).real S := by
  have h := (measurePreserving_eval (fun _ : Fin d => Bin(N, p)) i).measureReal_preimage
    (s := S) (MeasurableSet.of_discrete).nullMeasurableSet
  exact h

/-- Turn a gap for one event into a failure of `(ε, δ)`-indistinguishability. -/
private lemma not_indist_of_gap {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ε δ : ℝ} (hδ : 0 ≤ δ) {S : Set Ω} (hS : MeasurableSet S) (h : δ < Q.real S - Real.exp ε * P.real S) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q := by
  intro hI
  have h1 := indist_approx_iff.1 hI S hS
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ] at h2
  change Q.real S ≤ Real.exp ε * P.real S + δ at h2
  linarith

/-! ### The scalar symmetric example -/

/-- The scalar tail event `{x : Δ - t ≤ x}`. It has a large probability for the query value `Δ` (Chebyshev) and a small one for the
query value `0` (Hoeffding). -/
private lemma scalar_tail (N : ℕ) (p : I) (Δ : ℕ) {t : ℝ} (ht : 0 < t) (htΔ : t ≤ Δ) :
    1 - (N : ℝ) * p * (1 - p) / t ^ 2 ≤ (binomialMech 1 N p 1 fun _ => (Δ : ℤ)).real {x | (Δ : ℝ) - t ≤ x 0} ∧
    (binomialMech 1 N p 1 fun _ => 0).real {x | (Δ : ℝ) - t ≤ x 0} ≤ Real.exp (-(2 * (Δ - t) ^ 2 / N)) := by
  have hS : MeasurableSet {x : Fin 1 → ℝ | (Δ : ℝ) - t ≤ x 0} :=
    measurableSet_le measurable_const (measurable_pi_apply 0)
  rw [mech_real _ _ _ _ _ hS, mech_real _ _ _ _ _ hS]
  constructor
  · have h := noise_sum_chebyshev 1 N p ht
    have hc := probReal_compl_eq_one_sub (μ := binNoise 1 N p)
      (s := {z | t ≤ |(∑ i, (z i : ℝ)) - (1 : ℕ) * (N * p)|}) MeasurableSet.of_discrete
    have hsub : {z : Fin 1 → ℕ | t ≤ |(∑ i, (z i : ℝ)) - (1 : ℕ) * (N * p)|}ᶜ ⊆
        {z | binOutput 1 N p 1 (fun _ => (Δ : ℤ)) z ∈ {x : Fin 1 → ℝ | (Δ : ℝ) - t ≤ x 0}} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.univ_unique, Finset.sum_singleton,
        Fin.default_eq_zero, Nat.cast_one, one_mul] at hz
      simp only [binOutput, Set.mem_ofPred_eq, Int.cast_natCast]
      linarith [(abs_lt.1 hz).1]
    have hm := measureReal_mono (μ := binNoise 1 N p) hsub
    simp only [Nat.cast_one, one_mul] at h hc hm ⊢
    linarith
  · have h := bin_upper (N := N) p (a := Δ - t) (by linarith)
    rw [← noise_coord 1 N p 0] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext z
    simp [binOutput]

/-- The probability `1/2` as a point of the unit interval. -/
noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma halfI_coe : (halfI : ℝ) = 1 / 2 := rfl

/-- **One event with a large gap.** `N = 8000`, `p = 1/2`, `s = 1`, query values `1000` and `0`. The event is `x ≥ 750`. The gap is
more than `0.967` for each `ε ≤ 100`. -/
theorem binomial_gap {ε : ℝ} (hε : ε ≤ 100) :
    967 / 1000 < (binomialMech 1 8000 halfI 1 fun _ => 1000).real {x | 750 ≤ x 0} -
      Real.exp ε * (binomialMech 1 8000 halfI 1 fun _ => 0).real {x | 750 ≤ x 0} := by
  obtain ⟨h1, h2⟩ := scalar_tail 8000 halfI 1000 (t := 250) (by norm_num) (by norm_num)
  norm_num at h1 h2
  have h3 : Real.exp ε * (binomialMech 1 8000 halfI 1 fun _ => 0).real {x | 750 ≤ x 0} ≤
      Real.exp 100 * Real.exp (-(1125 / 8)) := by gcongr
  rw [← Real.exp_add] at h3
  have h4 : Real.exp (100 + -(1125 / 8)) < 1 / 1000 := by
    have h5 : Real.exp (100 + -(1125 / 8)) ≤ Real.exp (-10) := Real.exp_le_exp.2 (by norm_num)
    have h6 : (1000 : ℝ) < Real.exp 10 := by
      have := Real.exp_one_gt_d9
      calc (1000 : ℝ) < 2 ^ 10 := by norm_num
        _ ≤ Real.exp 1 ^ 10 := by gcongr; linarith
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg] at h5
    refine h5.trans_lt ?_
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) h6
  linarith

private lemma log_bounds :
    Real.log (1.25 / (1 / 10)) < 2.526 ∧ 2.525 < Real.log (1.25 / (1 / 10)) ∧
    Real.log (10 / (1 / 10)) < 4.606 ∧ 4.605 < Real.log (10 / (1 / 10)) := by
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h5 := Real.log_five_lt_d9
  have h5' := Real.log_five_gt_d9
  have e1 : Real.log (1.25 / (1 / 10)) = 2 * Real.log 5 - Real.log 2 := by
    rw [show (1.25 / (1 / 10) : ℝ) = 5 ^ 2 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have e2 : Real.log (10 / (1 / 10)) = 2 * Real.log 5 + 2 * Real.log 2 := by
    rw [show (10 / (1 / 10) : ℝ) = 5 ^ 2 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Both numeric hypotheses of Theorem 1 hold for `d = 1`, `N = 8000`, `p = 1/2`, `s = 1`, `Δ_∞ = 1000`, `δ = 1/10`. The second
one is an equality. -/
theorem cpSGD_hypotheses :
    23 * Real.log (10 * (1 : ℕ) / (1 / 10)) ≤ (8000 : ℕ) * (halfI : ℝ) * (1 - halfI) ∧
    2 * 1000 / (1 / ((1 : ℕ) : ℝ)) = (8000 : ℕ) * (halfI : ℝ) * (1 - halfI) := by
  have h := log_bounds.2.2.1
  constructor
  · rw [Nat.cast_one, mul_one, halfI_coe]; norm_num at h ⊢; linarith
  · norm_num

/-- The printed epsilon is below `77` for `N = 8000`, `Δ = 1000`, `δ = 1/10`, for each coefficient `c ≤ 5/2` and each `κ ≤ 2/3`. -/
theorem cpEps_lt {c κ : ℝ} (hc : c ≤ 5 / 2) (hκ : κ ≤ 2 / 3) :
    cpEps c κ 1 8000 (1 / 2) 1 1000 1000 1000 (1 / 10) < 77 := by
  obtain ⟨hA, hA', hB, hB'⟩ := log_bounds
  have hL : Real.log (20 * (1 : ℕ) / (1 / 10)) < 6 := by
    have h2 := Real.log_two_lt_d9
    have h5 := Real.log_five_lt_d9
    rw [show (20 * (1 : ℕ) / (1 / 10) : ℝ) = 5 ^ 2 * 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num; linarith
  unfold cpEps cpB cpD
  set A := Real.log (1.25 / (1 / 10))
  set B := Real.log (10 / (1 / 10))
  set L := Real.log (20 * (1 : ℕ) / (1 / 10))
  have s1 : √(2 * A) ≤ 2.25 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s2 : √B ≤ 2.2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s3 : (44 : ℝ) ≤ √((8000 : ℕ) * (1 / 2) * (1 - 1 / 2)) := Real.le_sqrt_of_sq_le (by norm_num)
  have t1 : 1000 * √(2 * A) / (1 * √((8000 : ℕ) * (1 / 2) * (1 - 1 / 2))) ≤ 1000 * 2.25 / (1 * 44) := by gcongr
  have t2 : c * √B ≤ 5 / 2 * 2.2 := by gcongr
  have t3 : L * B ≤ 6 * 4.606 := mul_le_mul hL.le hB.le (by linarith) (by norm_num)
  have t4 : κ * A ≤ 2 / 3 * 2.526 := by nlinarith
  norm_num at t1 t2 t3 t4 ⊢
  linarith

private lemma cpC_half : cpC (1 / 2) ≤ 5 / 2 := by
  have h : √2 ≤ 10 / 7 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  unfold cpC
  norm_num; linarith

/-- The defining expression gives `c_{1/2} = 7 √2 / 4`. -/
theorem cpC_half_eq : cpC (1 / 2) = 7 * √2 / 4 := by unfold cpC; ring

/-- The four printed values of epsilon in the scalar example are below `77`. -/
theorem printedEps_lt :
    arxivEps 1 8000 halfI 1 1000 1000 1000 (1 / 10) < 77 ∧ arxivEps' 1 8000 halfI 1 1000 1000 1000 (1 / 10) < 77 ∧
    neuripsEps 1 8000 halfI 1 1000 1000 1000 (1 / 10) < 77 ∧ neuripsEps' 1 8000 halfI 1 1000 1000 1000 (1 / 10) < 77 := by
  have hd : cpD (1 / 2) ≤ 2 / 3 := by unfold cpD; norm_num
  have h5 : cpC' (1 / 2) = 5 / 2 := by simp [cpC']
  refine ⟨cpEps_lt cpC_half le_rfl, ?_, cpEps_lt cpC_half hd, ?_⟩
  · unfold arxivEps'; rw [halfI_coe, h5]; exact cpEps_lt le_rfl le_rfl
  · unfold neuripsEps'; rw [halfI_coe, h5]; exact cpEps_lt le_rfl hd

/-- If a formula gives at most `100` for the scalar example, the statement of Theorem 1 with this formula fails. -/
theorem not_cpSGDTheoremOne_of_le {E : EpsFormula} (hE : E 1 8000 halfI 1 1000 1000 1000 (1 / 10) ≤ 100) :
    ¬ CpSGDTheoremOne E := by
  intro h
  have h1 := h Bool (fun a b => a = false ∧ b = true) 1 8000 1 halfI (fun b _ => if b then 1000 else 0)
    1000 1000 1000 (1 / 10) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rintro a b ⟨rfl, rfl⟩
      norm_num [Real.sqrt_sq]) cpSGD_hypotheses.1 cpSGD_hypotheses.2.le trivial
  simp only [Nat.cast_one, div_one] at h1
  have h2 := h1 (a := false) (b := true) ⟨rfl, rfl⟩
  refine not_indist_of_gap (S := {x : Fin 1 → ℝ | 750 ≤ x 0}) (by norm_num)
    (measurableSet_le measurable_const (measurable_pi_apply 0)) ?_ h2
  have h3 := binomial_gap hE
  simp only [ite_true, Bool.false_eq_true, ite_false]
  linarith

/-- **The inequality of Theorem 1 as printed fails for allowed parameters**, for the arXiv v1 formula and for the NeurIPS formula,
and for both values of `c_{1/2}`. -/
theorem not_cpSGDTheoremOne : ¬ CpSGDTheoremOne arxivEps ∧ ¬ CpSGDTheoremOne arxivEps' ∧
    ¬ CpSGDTheoremOne neuripsEps ∧ ¬ CpSGDTheoremOne neuripsEps' := by
  obtain ⟨h1, h2, h3, h4⟩ := printedEps_lt
  exact ⟨not_cpSGDTheoremOne_of_le (by linarith), not_cpSGDTheoremOne_of_le (by linarith),
    not_cpSGDTheoremOne_of_le (by linarith), not_cpSGDTheoremOne_of_le (by linarith)⟩

/-- **The scalar example in one statement.** `X ~ Bin(8000, 1/2)`, query values `1000` and `0`, `δ = 1/10`. For each of the four
printed formulas, the event `x ≥ 750` has a gap of more than `0.967` at the printed epsilon. The theorem claims at most `1/10`. -/
theorem binomial_gap_printed : ∀ E ∈ [arxivEps, arxivEps', neuripsEps, neuripsEps'],
    967 / 1000 < (binomialMech 1 8000 halfI 1 fun _ => 1000).real {x | 750 ≤ x 0} -
      Real.exp (E 1 8000 halfI 1 1000 1000 1000 (1 / 10)) *
        (binomialMech 1 8000 halfI 1 fun _ => 0).real {x | 750 ≤ x 0} := by
  obtain ⟨h1, h2, h3, h4⟩ := printedEps_lt
  intro E hE
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl <;> exact binomial_gap (by linarith)

/-! ### Each `δ < 1` -/

private lemma eventually_gap (K₁ K₂ : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop, δ < 1 - 4 / (m : ℝ) ^ 2 - Real.exp (m * K₁ + K₂ - m ^ 2 / 8) := by
  have hm : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun m : ℕ => 4 / (m : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds ((Filter.tendsto_pow_atTop two_ne_zero).comp hm)
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) * (m / 8 - K₁)) Filter.atTop Filter.atTop :=
    hm.atTop_mul_atTop₀ (Filter.tendsto_atTop_add_const_right _ _ (hm.atTop_div_const (by norm_num)))
  have h3 : Filter.Tendsto (fun m : ℕ => Real.exp (m * K₁ + K₂ - m ^ 2 / 8)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have := Filter.tendsto_atBot_add_const_right _ K₂ (Filter.tendsto_neg_atTop_atBot.comp h2)
    refine this.congr fun m => ?_
    simp only [Function.comp_apply]; ring
  have h := (tendsto_const_nhds (x := (1 : ℝ)).sub h1).sub h3
  simp only [sub_zero] at h
  exact h.eventually (lt_mem_nhds hδ)

/-- **The failure is not special to `δ = 1/10`.** For each `δ` in `(0, 1)` and for all constants `c` and `κ` in the printed formula,
there are `N` and `Δ` (with `d = 1`, `s = 1`, `p = 1/2`) for which both numeric hypotheses hold and one event has a gap of more than
`δ` at the printed epsilon. The proof uses `N = 16 m²` and `Δ = 2 m²` for a large `m`; the printed epsilon grows like `m`. -/
theorem exists_gap_of_delta (c κ : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ N Δ : ℕ, 0 < Δ ∧ 23 * Real.log (10 * (1 : ℕ) / δ) ≤ N * (1 / 2) * (1 - 1 / 2) ∧
      2 * (Δ : ℝ) / 1 ≤ N * (1 / 2) * (1 - 1 / 2) ∧ ∃ A, MeasurableSet A ∧
      δ < (binomialMech 1 N halfI 1 fun _ => (Δ : ℤ)).real A -
        Real.exp (cpEps c κ 1 N (1 / 2) 1 Δ Δ Δ δ) * (binomialMech 1 N halfI 1 fun _ => 0).real A := by
  set K₁ := √(2 * Real.log (1.25 / δ)) with hK₁
  set K₂ := (c * √(Real.log (10 / δ)) + cpB (1 / 2)) / (2 * (1 - δ / 10)) +
    (κ * Real.log (1.25 / δ) + cpD (1 / 2) * Real.log (20 * (1 : ℕ) / δ) * Real.log (10 / δ)) / 2 with hK₂
  have hm : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨m, hg, hl, hm1⟩ := ((eventually_gap K₁ K₂ hδ1).and
    ((hm.eventually_ge_atTop (23 * Real.log (10 * (1 : ℕ) / δ))).and (Filter.eventually_ge_atTop 1))).exists
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨16 * m ^ 2, 2 * m ^ 2, by positivity, ?_, ?_, {x | ((2 * m ^ 2 : ℕ) : ℝ) - m ^ 2 ≤ x 0},
    measurableSet_le measurable_const (measurable_pi_apply 0), ?_⟩
  · push_cast at hl ⊢; nlinarith
  · push_cast; nlinarith
  · obtain ⟨h1, h2⟩ := scalar_tail (16 * m ^ 2) halfI (2 * m ^ 2) (t := (m : ℝ) ^ 2) (by positivity)
      (by push_cast; nlinarith [sq_nonneg (m : ℝ)])
    have e1 : 1 - ((16 * m ^ 2 : ℕ) : ℝ) * halfI * (1 - halfI) / ((m : ℝ) ^ 2) ^ 2 = 1 - 4 / (m : ℝ) ^ 2 := by
      rw [halfI_coe]; push_cast; field_simp; ring
    have e2 : -(2 * (((2 * m ^ 2 : ℕ) : ℝ) - m ^ 2) ^ 2 / ((16 * m ^ 2 : ℕ) : ℝ)) = -((m : ℝ) ^ 2 / 8) := by
      push_cast; field_simp; ring
    have hs : √(((16 * m ^ 2 : ℕ) : ℝ) * (1 / 2) * (1 - 1 / 2)) = 2 * m := by
      rw [show ((16 * m ^ 2 : ℕ) : ℝ) * (1 / 2) * (1 - 1 / 2) = (2 * m) ^ 2 by push_cast; ring,
        Real.sqrt_sq (by positivity)]
    have hd : (1 : ℝ) - δ / 10 ≠ 0 := by linarith
    have e3 : cpEps c κ 1 (16 * m ^ 2) (1 / 2) 1 (2 * m ^ 2 : ℕ) (2 * m ^ 2 : ℕ) (2 * m ^ 2 : ℕ) δ = m * K₁ + K₂ := by
      unfold cpEps
      rw [hs, ← hK₁, hK₂]
      push_cast
      field_simp
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (m * K₁ + K₂)).le
    rw [← Real.exp_add, ← sub_eq_add_neg] at h3
    linarith

/-! ### An asymmetric example with a printed epsilon below one -/

/-- The event `{x : d/2 ≤ ∑ x_i}` for the query values `(1, …, 1)` and `0` and the scale `s = 1`. Chebyshev's bound applies to both
laws. -/
private lemma sum_test {d : ℕ} (hd : 0 < d) (N : ℕ) (p : I) :
    1 - 4 * ((N : ℝ) * p * (1 - p)) / d ≤ (binomialMech d N p 1 fun _ => 1).real {x | (d : ℝ) / 2 ≤ ∑ i, x i} ∧
    (binomialMech d N p 1 fun _ => 0).real {x | (d : ℝ) / 2 ≤ ∑ i, x i} ≤ 4 * (N * p * (1 - p)) / d := by
  have hS : MeasurableSet {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ i, x i} :=
    measurableSet_le measurable_const (by fun_prop)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := noise_sum_chebyshev d N p (c := (d : ℝ) / 2) (by positivity)
  have e : (d : ℝ) * (N * p * (1 - p)) / ((d : ℝ) / 2) ^ 2 = 4 * (N * p * (1 - p)) / d := by field_simp; ring
  rw [e] at h
  rw [mech_real _ _ _ _ _ hS, mech_real _ _ _ _ _ hS]
  constructor
  · have hc := probReal_compl_eq_one_sub (μ := binNoise d N p)
      (s := {z | (d : ℝ) / 2 ≤ |(∑ i, (z i : ℝ)) - d * (N * p)|}) MeasurableSet.of_discrete
    have hsub : {z : Fin d → ℕ | (d : ℝ) / 2 ≤ |(∑ i, (z i : ℝ)) - d * (N * p)|}ᶜ ⊆
        {z | binOutput d N p 1 (fun _ => 1) z ∈ {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ i, x i}} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      simp only [binOutput, Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_one, mul_one]
      linarith [(abs_lt.1 hz).1]
    have hm := measureReal_mono (μ := binNoise d N p) hsub
    linarith
  · refine le_trans (measureReal_mono fun z hz => ?_) h
    simp only [binOutput, Set.mem_ofPred_eq, Finset.sum_sub_distrib, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.cast_zero, zero_add] at hz ⊢
    exact hz.trans (le_abs_self _)

/-- The probability `99/100` as a point of the unit interval. -/
noncomputable def asymI : I := ⟨99 / 100, by norm_num, by norm_num⟩

@[simp] lemma asymI_coe : (asymI : ℝ) = 99 / 100 := rfl

/-- The coefficient `b_p` is negative at `p = 99/100`. -/
theorem cpB_asym : cpB (99 / 100) = -(2449 / 7500) := by unfold cpB; norm_num

/-- **One event with a large gap, below epsilon one.** `d = 65025`, `N = 100000`, `p = 99/100`, `s = 1`, query values `(1, …, 1)`
and `0`. The event is `∑ x_i ≥ d/2`. The gap is more than `0.75` for each `ε ≤ 1`. -/
theorem asymmetric_gap {ε : ℝ} (hε : ε ≤ 1) :
    3 / 4 < (binomialMech 65025 100000 asymI 1 fun _ => 1).real {x | ((65025 : ℕ) : ℝ) / 2 ≤ ∑ i, x i} -
      Real.exp ε * (binomialMech 65025 100000 asymI 1 fun _ => 0).real {x | ((65025 : ℕ) : ℝ) / 2 ≤ ∑ i, x i} := by
  obtain ⟨h1, h2⟩ := sum_test (d := 65025) (by norm_num) 100000 asymI
  have e : 4 * (((100000 : ℕ) : ℝ) * asymI * (1 - asymI)) / (65025 : ℕ) = 3960 / 65025 := by
    rw [asymI_coe]; norm_num
  rw [e] at h1 h2
  have h3 : Real.exp ε ≤ 2.7182818286 := (Real.exp_le_exp.2 hε).trans Real.exp_one_lt_d9.le
  have h4 := mul_le_mul h3 h2 measureReal_nonneg (by norm_num)
  norm_num at h1 h4 ⊢
  linarith

private lemma asym_log : 16 < Real.log (20 * (65025 : ℕ) / (1 / 10)) ∧
    Real.log (20 * (65025 : ℕ) / (1 / 10)) < 16.4 ∧ Real.log (10 * (65025 : ℕ) / (1 / 10)) < 16.4 := by
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have h5 := Real.log_five_lt_d9
  have h5' := Real.log_five_gt_d9
  have h3' := Real.log_three_gt_d9
  have u : Real.log (2 ^ 19 * 5 ^ 2) < 16.4 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num; linarith
  have l : 16 < Real.log (2 ^ 11 * 3 ^ 2 * 5 ^ 4) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; linarith
  exact ⟨l.trans_le (Real.log_le_log (by norm_num) (by norm_num)),
    (Real.log_le_log (by norm_num) (by norm_num)).trans_lt u,
    (Real.log_le_log (by norm_num) (by norm_num)).trans_lt u⟩

/-- Both numeric hypotheses of Theorem 1 hold in the asymmetric example (`Δ_∞ = 1`, `δ = 1/10`). -/
theorem asymmetric_hypotheses :
    23 * Real.log (10 * (65025 : ℕ) / (1 / 10)) ≤ (100000 : ℕ) * (asymI : ℝ) * (1 - asymI) ∧
    2 * 1 / (1 / ((1 : ℕ) : ℝ)) ≤ (100000 : ℕ) * (asymI : ℝ) * (1 - asymI) := by
  have h := asym_log.2.2
  constructor
  · rw [asymI_coe]; norm_num at h ⊢; linarith
  · norm_num

/-- The printed epsilon of the asymmetric example is in `(0, 1)` for `2/3 ≤ κ ≤ 4/3`. The two printed formulas use `κ = 2/3` and
`κ = d_p`. -/
theorem asymmetric_eps {κ : ℝ} (hκ0 : 2 / 3 ≤ κ) (hκ : κ ≤ 4 / 3) :
    0 < cpEps (cpC (99 / 100)) κ 65025 100000 (99 / 100) 1 65025 255 1 (1 / 10) ∧
    cpEps (cpC (99 / 100)) κ 65025 100000 (99 / 100) 1 65025 255 1 (1 / 10) < 1 := by
  obtain ⟨hA, hA', hB, hB'⟩ := log_bounds
  obtain ⟨hL', hL, -⟩ := asym_log
  unfold cpEps cpC cpD
  rw [cpB_asym]
  set A := Real.log (1.25 / (1 / 10))
  set B := Real.log (10 / (1 / 10))
  set L := Real.log (20 * (65025 : ℕ) / (1 / 10))
  have s1 : √(2 * A) ≤ 2.2477 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s1' : 2.247 ≤ √(2 * A) := Real.le_sqrt_of_sq_le (by linarith)
  have s2 : √B ≤ 2.1462 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have s2' : 2.1459 ≤ √B := Real.le_sqrt_of_sq_le (by linarith)
  have s3 : (31.464 : ℝ) ≤ √((100000 : ℕ) * (99 / 100) * (1 - 99 / 100)) := Real.le_sqrt_of_sq_le (by norm_num)
  have s3' : √((100000 : ℕ) * (99 / 100) * (1 - 99 / 100)) ≤ (31.465 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s4 : √2 ≤ (1.41422 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s4' : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have t1 : 255 * √(2 * A) / (1 * √((100000 : ℕ) * (99 / 100) * (1 - 99 / 100))) ≤ 255 * 2.2477 / (1 * 31.464) := by
    gcongr
  have t1' : 255 * 2.247 / (1 * 31.465) ≤ 255 * √(2 * A) / (1 * √((100000 : ℕ) * (99 / 100) * (1 - 99 / 100))) := by
    gcongr
  have t2 : √2 * √B ≤ 1.41422 * 2.1462 := by gcongr
  have t2' : 1.4142 * 2.1459 ≤ √2 * √B := by gcongr
  have t3 : L * B ≤ 16.4 * 4.606 := mul_le_mul hL.le hB.le (by linarith) (by norm_num)
  have t3' : 16 * 4.605 ≤ L * B := mul_le_mul hL'.le hB'.le (by norm_num) (by linarith)
  have t4 : κ * A ≤ 4 / 3 * 2.526 := mul_le_mul hκ hA.le (by linarith) (by norm_num)
  have t4' : 2 / 3 * 2.525 ≤ κ * A := mul_le_mul hκ0 hA'.le (by norm_num) (by linarith)
  norm_num at t1 t1' t2 t2' t3 t3' t4 t4' ⊢
  constructor <;> linarith

/-- If a formula gives at most `1` for the asymmetric example, the statement of Theorem 1 with this formula fails, also with the
additional restriction `ε ≤ 1`. -/
theorem not_cpSGDClaim_le_one {E : EpsFormula} (hE : E 65025 100000 asymI 1 65025 255 1 (1 / 10) ≤ 1) :
    ¬ CpSGDClaim E fun ε => ε ≤ 1 := by
  intro h
  have key : ∀ d : ℕ, d = 65025 → SensitivityBounds (fun a b => a = false ∧ b = true)
      (fun (b : Bool) (_ : Fin d) => if b then (1 : ℤ) else 0) 65025 255 1 := by
    rintro d hd a b ⟨rfl, rfl⟩
    have hd' : (d : ℝ) = 65025 := by rw [hd]; norm_num
    refine ⟨by simp [hd'], Real.sqrt_le_iff.2 ⟨by norm_num, by simp [hd']; norm_num⟩, by simp⟩
  have h1 := h Bool (fun a b => a = false ∧ b = true) 65025 100000 1 asymI (fun b _ => if b then 1 else 0)
    65025 255 1 (1 / 10) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (key _ rfl)
    asymmetric_hypotheses.1 asymmetric_hypotheses.2 (by simpa only [Nat.cast_one, div_one] using hE)
  simp only [Nat.cast_one, div_one] at h1
  have h2 := h1 (a := false) (b := true) ⟨rfl, rfl⟩
  refine not_indist_of_gap (S := {x : Fin 65025 → ℝ | ((65025 : ℕ) : ℝ) / 2 ≤ ∑ i, x i}) (by norm_num)
    (measurableSet_le measurable_const (by fun_prop)) ?_ h2
  have h3 := asymmetric_gap hE
  simp only [ite_true, Bool.false_eq_true, ite_false]
  linarith

/-- **A restriction to `ε ≤ 1` does not repair the general theorem** (all `p` in `(0, 1)`, signed coefficient `b_p`). The example has
`p = 99/100`. It says nothing about `p = 1/2`. -/
theorem not_cpSGDClaim_small : (¬ CpSGDClaim arxivEps fun ε => ε ≤ 1) ∧ ¬ CpSGDClaim neuripsEps fun ε => ε ≤ 1 :=
  ⟨not_cpSGDClaim_le_one (asymmetric_eps le_rfl (by norm_num)).2.le,
    not_cpSGDClaim_le_one (asymmetric_eps (κ := cpD (99 / 100)) (by unfold cpD; norm_num) (by unfold cpD; norm_num)).2.le⟩

/-! ### The exact replacement -/

/-- The binomial probability `b(k)` at an integer `k`. It is zero outside `0, …, N`. -/
noncomputable def binPmf (N : ℕ) (p : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (N.choose k.toNat : ℝ) * p ^ k.toNat * (1 - p) ^ (N - k.toNat) else 0

/-- The finite sum `∑_{v ∈ {0, …, N}^d} (B(v) - e^ε B(v - h))₊` with `B(v) = ∏ b(v_i)`. It is the exact `δ` at `ε` for the integer
shift `h`. -/
noncomputable def shiftDelta {d : ℕ} (N : ℕ) (p ε : ℝ) (h : Fin d → ℤ) : ℝ :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) N,
    max (∏ i, binPmf N p (v i) - Real.exp ε * ∏ i, binPmf N p (v i - h i)) 0

/-- The noise as a law on the integer vectors. -/
private noncomputable def intNoise (d N : ℕ) (p : I) : Measure (Fin d → ℤ) := (binNoise d N p).map fun z i => (z i : ℤ)

private instance (d N : ℕ) (p : I) : IsProbabilityMeasure (intNoise d N p) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

private lemma bin_real_int (N : ℕ) (p : I) (k : ℤ) : Bin(N, p).real {n | (n : ℤ) = k} = binPmf N p k := by
  unfold binPmf
  split_ifs with hk
  · lift k to ℕ using hk
    have : {n : ℕ | (n : ℤ) = k} = {k} := by ext n; simp
    rw [this, binomial_real_singleton, Int.toNat_natCast]
  · have : {n : ℕ | (n : ℤ) = k} = ∅ := by ext n; simp; omega
    simp [this]

private lemma binPmf_nonneg (N : ℕ) (p : I) (k : ℤ) : 0 ≤ binPmf N p k := by
  rw [← bin_real_int]; exact measureReal_nonneg

private lemma intNoise_shift_singleton {d N : ℕ} (p : I) (h v : Fin d → ℤ) :
    ((intNoise d N p).map (fun u => u + h)).real {v} = ∏ i, binPmf N p (v i - h i) := by
  rw [map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton _), intNoise,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have : ((fun (z : Fin d → ℕ) i => (z i : ℤ)) ⁻¹' ((fun u => u + h) ⁻¹' {v})) =
      Set.univ.pi fun i => {n : ℕ | (n : ℤ) = v i - h i} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Pi.add_apply, Set.mem_pi, Set.mem_univ,
      true_imp_iff, Set.mem_ofPred_eq, eq_sub_iff_add_eq]
  rw [this, binNoise, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => bin_real_int N p _

private lemma intNoise_singleton {d N : ℕ} (p : I) (v : Fin d → ℤ) :
    (intNoise d N p).real {v} = ∏ i, binPmf N p (v i) := by
  have h := intNoise_shift_singleton (N := N) p 0 v
  simpa using h

private lemma intNoise_compl_box (d N : ℕ) (p : I) :
    (intNoise d N p).real (↑(Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) N) : Set (Fin d → ℤ))ᶜ = 0 := by
  rw [measureReal_eq_zero_iff, ← Set.biUnion_of_singleton (_)ᶜ,
    measure_biUnion_null_iff (Set.to_countable _)]
  intro v hv
  rw [← measureReal_eq_zero_iff, intNoise_singleton]
  simp only [Set.mem_compl_iff, Finset.mem_coe, Fintype.mem_piFinset, not_forall] at hv
  obtain ⟨i, hi⟩ := hv
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Finset.mem_Icc, not_and_or] at hi
  unfold binPmf
  split_ifs with h0
  · have : N < (v i).toNat := by omega
    simp [Nat.choose_eq_zero_of_lt this]
  · rfl

/-- On a countable space, if `Q` has the finite support `F`, then `(ε, δ)`-indistinguishability is a bound on a finite sum of
positive parts. -/
private lemma indist_iff_sum {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] {ε δ : ℝ} (hδ : 0 ≤ δ) (F : Finset Ω)
    (hF : Q.real (↑F : Set Ω)ᶜ = 0) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) P Q ↔ ∑ v ∈ F, max (Q.real {v} - Real.exp ε * P.real {v}) 0 ≤ δ := by
  classical
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    refine not_indist_of_gap (S := ↑(F.filter fun v => 0 < Q.real {v} - Real.exp ε * P.real {v})) hδ
      (Finset.measurableSet _) ?_ h
    refine hlt.trans_eq ?_
    rw [← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · exact max_eq_left hv.le
    · exact max_eq_right (not_lt.1 hv)
  · intro h
    rw [indist_approx_iff]
    intro S _
    have key : Q.real S ≤ Real.exp ε * P.real S + δ := by
      have h1 : Q.real S ≤ Q.real (↑(F.filter (· ∈ S)) : Set Ω) := by
        have hsub : S ⊆ (↑(F.filter (· ∈ S)) : Set Ω) ∪ (↑F : Set Ω)ᶜ := by
          intro v hv
          by_cases hvF : v ∈ F
          · left; simp [hvF, hv]
          · right; simpa using hvF
        have := (measureReal_mono (μ := Q) hsub).trans (measureReal_union_le _ _)
        linarith
      have h2 : P.real (↑(F.filter (· ∈ S)) : Set Ω) ≤ P.real S :=
        measureReal_mono fun v hv => (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have h3 : Q.real (↑(F.filter (· ∈ S)) : Set Ω) - Real.exp ε * P.real (↑(F.filter (· ∈ S)) : Set Ω) ≤
          ∑ v ∈ F, max (Q.real {v} - Real.exp ε * P.real {v}) 0 := by
        rw [← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact (Finset.sum_le_sum fun v _ => le_max_left _ 0).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => le_max_right _ _)
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
      linarith
    have := ENNReal.ofReal_le_ofReal key
    rwa [ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_mul (Real.exp_pos ε).le, ofReal_measureReal,
      ofReal_measureReal] at this

/-- The change of coordinates from integer vectors to outputs. -/
private noncomputable def toOutput (d N : ℕ) (p : I) (j : ℕ) (q : Fin d → ℤ) (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => q i + 1 / j * (v i - N * p)

/-- The pair of output laws is the image of the pair (shifted noise, noise) under one injective map. -/
private lemma mech_indist_iff {d N j : ℕ} (hj : 0 < j) (p : I) {ε δ : ℝ} (hδ : 0 ≤ δ) (q q' : Fin d → ℤ) :
    Indist (Curve.approx ε (ENNReal.ofReal δ)) (binomialMech d N p (1 / j) q) (binomialMech d N p (1 / j) q') ↔
      shiftDelta N p ε (fun i => j * (q i - q' i)) ≤ δ := by
  have hj' : (j : ℝ) ≠ 0 := by positivity
  set h : Fin d → ℤ := fun i => j * (q i - q' i) with hh
  have hT : Measurable (toOutput d N p j q') := Measurable.of_discrete
  have hinj : Function.Injective (toOutput d N p j q') := by
    intro u v huv
    funext i
    have := congrFun huv i
    simp only [toOutput] at this
    have h2 : 1 / (j : ℝ) * (u i - N * p) = 1 / (j : ℝ) * (v i - N * p) := by linarith
    have h3 := mul_left_cancel₀ (by positivity) h2
    exact_mod_cast sub_left_injective h3
  have e1 : binomialMech d N p (1 / j) q' = (intNoise d N p).map (toOutput d N p j q') := by
    rw [intNoise, Measure.map_map hT Measurable.of_discrete]
    unfold binomialMech
    congr 1
  have e2 : binomialMech d N p (1 / j) q = ((intNoise d N p).map (fun u => u + h)).map (toOutput d N p j q') := by
    rw [intNoise, Measure.map_map hT Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    unfold binomialMech
    congr 1
    funext z i
    simp only [binOutput, toOutput, Function.comp_apply, Pi.add_apply, hh]
    push_cast
    field_simp
    ring
  have : IsProbabilityMeasure ((intNoise d N p).map (fun u => u + h)) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance
  have e3 : Indist (Curve.approx ε (ENNReal.ofReal δ)) (binomialMech d N p (1 / j) q) (binomialMech d N p (1 / j) q') ↔
      Indist (Curve.approx ε (ENNReal.ofReal δ)) ((intNoise d N p).map (fun u => u + h)) (intNoise d N p) := by
    rw [e1, e2]
    refine ⟨fun H S _ => ?_, fun H => H.map hT⟩
    have hm : MeasurableSet (toOutput d N p j q' '' S) := ((Set.to_countable S).image _).measurableSet
    have := H hm
    rwa [Measure.map_apply hT hm, Measure.map_apply hT hm, Set.preimage_image_eq _ hinj] at this
  rw [e3, indist_iff_sum hδ _ (intNoise_compl_box d N p)]
  simp only [intNoise_singleton, intNoise_shift_singleton, shiftDelta]

/-- **The exact replacement.** For each `ε`, each `p`, each adjacency relation and each `s = 1/j`, the binomial mechanism is
`(ε, δ)`-DP if and only if the finite sum `shiftDelta` is at most `δ` for each oriented shift `(f a - f b) / s` of an adjacent pair.
There is no variance condition and no limit on `ε`. -/
theorem binomialMech_dp_iff {D : Type*} {Adj : D → D → Prop} {d N j : ℕ} (hj : 0 < j) (p : I) (f : D → Fin d → ℤ)
    {ε δ : ℝ} (hδ : 0 ≤ δ) :
    DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (fun a => binomialMech d N p (1 / j) (f a)) ↔
      ∀ a b, Adj a b → shiftDelta N p ε (fun i => j * (f a i - f b i)) ≤ δ := by
  rw [dp_iff]
  exact forall₃_congr fun a b _ => mech_indist_iff hj p hδ (f a) (f b)

private lemma shiftDelta_nonneg {d : ℕ} (N : ℕ) (p ε : ℝ) (h : Fin d → ℤ) : 0 ≤ shiftDelta N p ε h :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- **The smallest valid `δ` is an attained maximum.** If the coordinates of the query difference are bounded and there is an adjacent
pair, then one adjacent pair has the largest `shiftDelta`, and this value is the smallest `δ ≥ 0` for which the mechanism is
`(ε, δ)`-DP. -/
theorem binomialMech_isLeast_delta {D : Type*} {Adj : D → D → Prop} {d N j : ℕ} (hj : 0 < j) (p : I)
    (f : D → Fin d → ℤ) (ε : ℝ) {Δi : ℝ} (hΔ : ∀ a b, Adj a b → ∀ i, |(f b i : ℝ) - f a i| ≤ Δi)
    (hne : ∃ a b, Adj a b) :
    ∃ a b, Adj a b ∧
      (∀ a' b', Adj a' b' → shiftDelta N p ε (fun i => j * (f a' i - f b' i)) ≤
        shiftDelta N p ε (fun i => j * (f a i - f b i))) ∧
      IsLeast {δ : ℝ | 0 ≤ δ ∧ DP Adj (Curve.approx ε (ENNReal.ofReal δ)) (fun a => binomialMech d N p (1 / j) (f a))}
        (shiftDelta N p ε (fun i => j * (f a i - f b i))) := by
  set T : Set (Fin d → ℤ) := {g | ∃ a b, Adj a b ∧ g = fun i => f a i - f b i} with hT
  have hfin : T.Finite := by
    refine (Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-⌈Δi⌉) ⌈Δi⌉).subset ?_
    rintro g ⟨a, b, hab, rfl⟩ i
    have h1 := abs_le.1 ((hΔ a b hab i).trans (Int.le_ceil Δi))
    constructor
    · have : (-⌈Δi⌉ : ℝ) ≤ f a i - f b i := by linarith [h1.2]
      exact_mod_cast this
    · have : (f a i - f b i : ℝ) ≤ ⌈Δi⌉ := by linarith [h1.1]
      exact_mod_cast this
  have hTne : T.Nonempty := let ⟨a, b, hab⟩ := hne; ⟨_, a, b, hab, rfl⟩
  obtain ⟨g, ⟨a, b, hab, rfl⟩, hmax⟩ := hfin.exists_maximalFor (fun g => shiftDelta N p ε fun i => j * g i) T hTne
  have hmax' : ∀ a' b', Adj a' b' → shiftDelta N p ε (fun i => j * (f a' i - f b' i)) ≤
      shiftDelta N p ε (fun i => j * (f a i - f b i)) := fun a' b' h' =>
    (le_total _ _).elim id fun hle => hmax ⟨a', b', h', rfl⟩ hle
  refine ⟨a, b, hab, hmax', ⟨shiftDelta_nonneg _ _ _ _, ?_⟩, ?_⟩
  · exact (binomialMech_dp_iff hj p f (shiftDelta_nonneg _ _ _ _)).2 hmax'
  · rintro δ ⟨hδ, h⟩
    exact (binomialMech_dp_iff hj p f hδ).1 h a b hab

/-! ### An analytic sufficient bound -/

/-- The largest absolute log ratio of two consecutive binomial probabilities `b(k + 1) / b(k)` for `k` in the window
`|k - N p| ≤ R`, `0 ≤ k < N`. It is `0` if the window is empty. -/
noncomputable def stepLoss (N : ℕ) (p R : ℝ) : ℝ :=
  ⨆ k : Fin N, if |((k : ℕ) : ℝ) - N * p| ≤ R then |Real.log ((N - (k : ℕ)) * p / (((k : ℕ) + 1) * (1 - p)))| else 0

private lemma stepLoss_nonneg (N : ℕ) (p R : ℝ) : 0 ≤ stepLoss N p R :=
  Real.iSup_nonneg fun k => by split_ifs <;> positivity

private lemma le_stepLoss {N : ℕ} {p R : ℝ} {k : ℕ} (hk : k < N) (h : |(k : ℝ) - N * p| ≤ R) :
    |Real.log ((N - k) * p / ((k + 1) * (1 - p)))| ≤ stepLoss N p R := by
  have := le_ciSup (f := fun k : Fin N => if |((k : ℕ) : ℝ) - N * p| ≤ R then
    |Real.log ((N - (k : ℕ)) * p / (((k : ℕ) + 1) * (1 - p)))| else 0) (Set.finite_range _).bddAbove ⟨k, hk⟩
  exact (ite_eq_left h).symm.le.trans this

/-- One step: the two consecutive probabilities are within the factor `e^L`. -/
private lemma pmf_step {N : ℕ} {p : I} (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {R : ℝ} {k : ℕ} (hk : k < N)
    (h : |(k : ℝ) - N * p| ≤ R) :
    binPmf N p (k + 1 : ℕ) ≤ Real.exp (stepLoss N p R) * binPmf N p k ∧
    binPmf N p k ≤ Real.exp (stepLoss N p R) * binPmf N p (k + 1 : ℕ) := by
  have hq : (0 : ℝ) < 1 - p := by linarith
  have hkN : (0 : ℝ) < N - k := by have : (k : ℝ) < N := by exact_mod_cast hk
                                   linarith
  set r : ℝ := (N - k) * p / ((k + 1) * (1 - p)) with hr
  have hr0 : 0 < r := by positivity
  have e : binPmf N p (k + 1 : ℕ) = r * binPmf N p k := by
    have hc : ((N.choose (k + 1) : ℕ) : ℝ) * (k + 1) = N.choose k * (N - k) := by
      have := Nat.choose_succ_right_eq N k
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast this
    simp only [binPmf, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    obtain ⟨m, rfl⟩ : ∃ m, N = k + 1 + m := ⟨N - (k + 1), by omega⟩
    rw [show k + 1 + m - (k + 1) = m by omega, show k + 1 + m - k = m + 1 by omega, hr]
    have hc' : (((k + 1 + m).choose (k + 1) : ℕ) : ℝ) =
        (k + 1 + m).choose k * (((k + 1 + m : ℕ) : ℝ) - k) / (k + 1) := by
      rw [eq_div_iff (by positivity), hc]
    rw [hc']
    field_simp
    ring
  have hb := binPmf_nonneg N p k
  have hL := abs_le.1 (le_stepLoss hk h)
  rw [← hr] at hL
  have h1 : r ≤ Real.exp (stepLoss N p R) := (Real.log_le_iff_le_exp hr0).1 hL.2
  have h2 : 1 ≤ Real.exp (stepLoss N p R) * r := by
    have : Real.exp (-stepLoss N p R) ≤ r := (Real.le_log_iff_exp_le hr0).1 hL.1
    calc (1 : ℝ) = Real.exp (stepLoss N p R) * Real.exp (-stepLoss N p R) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h1 hb, by nlinarith⟩

/-- `n` steps in the window. -/
private lemma pmf_path {N : ℕ} {p : I} (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {R : ℝ} (n k : ℕ) (hk : k + n ≤ N)
    (h1 : |(k : ℝ) - N * p| ≤ R) (h2 : |((k + n : ℕ) : ℝ) - N * p| ≤ R) :
    binPmf N p (k + n : ℕ) ≤ Real.exp (n * stepLoss N p R) * binPmf N p k ∧
    binPmf N p k ≤ Real.exp (n * stepLoss N p R) * binPmf N p (k + n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : |((k + n : ℕ) : ℝ) - N * p| ≤ R := by
      rw [abs_le] at h1 h2 ⊢
      push_cast at h2 ⊢
      constructor <;> linarith [h1.1, h2.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨i1, i2⟩ := ih (by omega) h3
    obtain ⟨s1, s2⟩ := pmf_step hp0 hp1 (k := k + n) (by omega) h3
    have e : Real.exp (((n + 1 : ℕ) : ℝ) * stepLoss N p R) =
        Real.exp (stepLoss N p R) * Real.exp (n * stepLoss N p R) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, ← add_assoc]
    constructor
    · calc _ ≤ _ := s1
        _ ≤ Real.exp (stepLoss N p R) * (Real.exp (n * stepLoss N p R) * binPmf N p k) := by gcongr
        _ = _ := by ring
    · calc _ ≤ _ := i2
        _ ≤ Real.exp (n * stepLoss N p R) * (Real.exp (stepLoss N p R) * binPmf N p (k + n + 1 : ℕ)) := by gcongr
        _ = _ := by ring

/-- Two integers in the window: the ratio of the probabilities is at most `e^(|u - w| L)`. -/
private lemma pmf_ratio {N : ℕ} {p : I} (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {R : ℝ}
    (hR0 : R < N * p) (hR1 : R < N * (1 - p)) {u w : ℤ} (hu : |(u : ℝ) - N * p| ≤ R) (hw : |(w : ℝ) - N * p| ≤ R) :
    binPmf N p u ≤ Real.exp (|(u : ℝ) - w| * stepLoss N p R) * binPmf N p w := by
  have pos : ∀ {x : ℤ}, |(x : ℝ) - N * p| ≤ R → 0 ≤ x ∧ x ≤ N := by
    intro x hx
    rw [abs_le] at hx
    constructor
    · have : (0 : ℝ) < x := by linarith [hx.1]
      exact_mod_cast this.le
    · have : (x : ℝ) < N := by linarith [hx.2]
      exact_mod_cast this.le
  obtain ⟨hu0, huN⟩ := pos hu
  obtain ⟨hw0, hwN⟩ := pos hw
  lift u to ℕ using hu0
  lift w to ℕ using hw0
  simp only [Int.cast_natCast] at hu hw ⊢
  rcases le_total w u with hle | hle
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := (pmf_path hp0 hp1 n w (by omega) hw hu).1
    rwa [show |((w + n : ℕ) : ℝ) - w| = n by push_cast; simp]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
    have := (pmf_path hp0 hp1 n u (by omega) hu hw).2
    rwa [show |(u : ℝ) - ((u + n : ℕ) : ℝ)| = n by push_cast; rw [abs_sub_comm]; simp]

/-- **An analytic sufficient bound.** Let `a = √((N/2) log(2 d/δ))` and `H = Δ_∞ / s = Δ_∞ j`. If `a + H < min(N p, N (1 - p))`, then
the binomial mechanism with `s = 1/j` is `((Δ₁ / s) L, δ)`-DP, where `L = stepLoss N p (a + H)` is the largest absolute log ratio of
the probabilities at `k` and `k + 1` for the lower indices `0 ≤ k < N` with `|k - N p| ≤ a + H`. There is no limit on `ε`. -/
theorem binomialMech_dp_stepLoss {D : Type} {Adj : D → D → Prop} {d N j : ℕ} (hd : 0 < d) (hj : 0 < j) {p : I}
    (hp0 : (0 : ℝ) < p) (hp1 : (p : ℝ) < 1) {f : D → Fin d → ℤ} {Δ₁ Δ₂ Δi δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : SensitivityBounds Adj f Δ₁ Δ₂ Δi)
    (h0 : √(N / 2 * Real.log (2 * d / δ)) + Δi * j < N * p)
    (h1 : √(N / 2 * Real.log (2 * d / δ)) + Δi * j < N * (1 - p)) :
    DP Adj (Curve.approx (Δ₁ * j * stepLoss N p (√(N / 2 * Real.log (2 * d / δ)) + Δi * j)) (ENNReal.ofReal δ))
      (fun a => binomialMech d N p (1 / j) (f a)) := by
  classical
  rw [binomialMech_dp_iff hj p f hδ0.le]
  intro x y hxy
  obtain ⟨hs1, -, hsi⟩ := hf x y hxy
  set a := √(N / 2 * Real.log (2 * d / δ)) with ha
  set L := stepLoss N p (a + Δi * j) with hL
  set h : Fin d → ℤ := fun i => j * (f x i - f y i) with hh
  have hL0 : 0 ≤ L := stepLoss_nonneg _ _ _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hhi : ∀ i, |(h i : ℝ)| = j * |(f y i : ℝ) - f x i| := fun i => by
    simp only [hh]; push_cast; rw [abs_mul, Nat.abs_cast, abs_sub_comm]
  have hhle : ∀ i, |(h i : ℝ)| ≤ Δi * j := fun i => by
    rw [hhi, mul_comm]; gcongr; exact hsi i
  have hΔi : 0 ≤ Δi * j := (abs_nonneg _).trans (hhle ⟨0, hd⟩)
  have hsum : ∑ i, |(h i : ℝ)| ≤ Δ₁ * j := by
    simp only [hhi]; rw [← Finset.mul_sum, mul_comm]; gcongr
  have hNpos : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with h' | h'
    · rw [← h', zero_mul] at h0; linarith
    · exact h'
  -- the exceptional set
  let bad : (Fin d → ℤ) → Prop := fun v => ∃ i, a ≤ |(v i : ℝ) - N * p|
  have hbad : (intNoise d N p).real {v | bad v} ≤ δ := by
    have hU : {v : Fin d → ℤ | bad v} = ⋃ i, {v | a ≤ |(v i : ℝ) - N * p|} := by ext v; simp [bad]
    rw [hU]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hi : ∀ i : Fin d, (intNoise d N p).real {v | a ≤ |(v i : ℝ) - N * p|} ≤ δ / d := fun i => by
      rw [intNoise, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have h3 := noise_coord d N p i {k : ℕ | a ≤ |(k : ℝ) - N * p|}
      have h4 : (binNoise d N p).real ((fun (z : Fin d → ℕ) i => (z i : ℤ)) ⁻¹' {v | a ≤ |(v i : ℝ) - N * p|}) =
          Bin(N, p).real {k : ℕ | a ≤ |(k : ℝ) - N * p|} := by
        rw [← h3]; congr 1
      rw [h4]
      refine (bin_two_sided p ha0).trans_eq ?_
      have hlog : 0 ≤ Real.log (2 * d / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
      have hsq : 2 * a ^ 2 / N = Real.log (2 * d / δ) := by
        rw [ha, Real.sq_sqrt (by positivity)]; field_simp
      rw [hsq, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- outside the exceptional set each summand is zero
  have hgood : ∀ v : Fin d → ℤ, ¬ bad v →
      ∏ i, binPmf N p (v i) ≤ Real.exp (Δ₁ * j * L) * ∏ i, binPmf N p (v i - h i) := by
    intro v hv
    simp only [bad, not_exists, not_le] at hv
    calc ∏ i, binPmf N p (v i) ≤ ∏ i, Real.exp (|(h i : ℝ)| * L) * binPmf N p (v i - h i) := by
          refine Finset.prod_le_prod₀ (fun i _ => binPmf_nonneg N p _) fun i _ => ?_
          have hw : |((v i - h i : ℤ) : ℝ) - N * p| ≤ a + Δi * j := by
            have := abs_sub ((v i : ℝ) - N * p) (h i)
            push_cast
            rw [show (v i : ℝ) - h i - N * p = v i - N * p - h i by ring]
            linarith [hv i, hhle i]
          have := pmf_ratio hp0 hp1 h0 h1 (u := v i) (w := v i - h i) (by linarith [hv i]) hw
          rwa [show (v i : ℝ) - ((v i - h i : ℤ) : ℝ) = h i by push_cast; ring] at this
      _ = Real.exp ((∑ i, |(h i : ℝ)|) * L) * ∏ i, binPmf N p (v i - h i) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
      _ ≤ _ := by
          have : 0 ≤ ∏ i, binPmf N p (v i - h i) := Finset.prod_nonneg fun i _ => binPmf_nonneg N p _
          gcongr
  refine le_trans ?_ hbad
  unfold shiftDelta
  calc _ ≤ ∑ v ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) N,
        if bad v then (intNoise d N p).real {v} else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hP : 0 ≤ ∏ i, binPmf N p (v i - h i) := Finset.prod_nonneg fun i _ => binPmf_nonneg N p _
        split_ifs with hb
        · rw [intNoise_singleton]
          refine max_le ?_ (Finset.prod_nonneg fun i _ => binPmf_nonneg N p _)
          linarith [mul_nonneg (Real.exp_pos (Δ₁ * j * L)).le hP]
        · exact max_le (by linarith [hgood v hb]) le_rfl
    _ = (intNoise d N p).real
        (↑((Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) N).filter bad) : Set (Fin d → ℤ)) := by
        rw [← Finset.sum_filter, sum_measureReal_singleton]
    _ ≤ _ := measureReal_mono fun v hv => (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2

end DPLean
