import DPLean.DiscreteGaussian.Tradeoff
import DPLean.Renyi.Basic

/-!
# The distributed discrete Gaussian mechanism without a lower limit on the noise scale

**The source.** Kairouz, Liu, Steinke, "The Distributed Discrete Gaussian Mechanism for Federated Learning with Secure Aggregation",
arXiv 2102.06387v4 (8 September 2022), Theorem 1. The same theorem has the number 5 in the ICML 2021 main paper.

**Two points to read first.**

* *The verdict depends on a reading.* We read the introductory Theorem 1 with the parameter conditions of Algorithm 1. These permit
  each positive normalised noise scale `σ / γ`. Under this reading, the inequality as printed fails for the parameters below. The later
  Propositions 13 and 14 need `σ / γ ≥ 1/2` and exclude this example. This file does not concern them.
* *The example is far from practical use.* The normalised scale is `σ / γ = 1/25`, which is very small. The printed zCDP parameter of v4
  is numerically about `213`. The example shows no failure for `σ / γ ≥ 1/2` and no failure of the reported experiments.

**The setting.** Each of `n` clients clips its vector to the norm `c`, divides it by the grid size `γ`, applies a public random
rotation, rounds it at random to integers (it repeats this until a norm bound holds), and adds independent discrete Gaussian noise with
the parameter `σ / γ`. The server sees the sum modulo `m`. The printed statement is `ρ`-zCDP with

    D² = min { c² + γ² d / 4 + γ √(2 log (1/β)) (c + γ √d / 2), (c + γ √d)² }
    τ  = 10 ∑_{j=1}^{n-1} exp (-2 π² (σ²/γ²) j / (j+1))
    ρ  = 1/2 min { D² / (n σ²) + 2 τ d, (D / (√n σ) + τ √d)² }        (v4: `ddgRhoV4`)

arXiv versions 1, 2 and 3 and the ICML 2021 version have `τ d / 2` in the place of `2 τ d` (`ddgRhoOld`). The example with a fixed number
of clients violates both printed bounds.

**The definitions.** The file defines the mechanism in dimension `d = 1`. There the public rotation is a random sign `ξ`.
`ddgClip`, `ddgRound`, `ddgEncode` are the clipping, the unbiased rounding, and the rounding with the norm test (a conditional law).
`ddgOut` is the law of the sum modulo `m` for a fixed sign: it uses the product of the `n` rounding laws and of `n` copies of the
library law `dgMeasure (γ / σ)`, which is the discrete Gaussian law with the parameter `σ / γ`. `ddgMech` is the average over the sign: it
gives the modular sum after the public sign is discarded. This is a post-processing of the pair (sign, modular sum), so a failure for
`ddgMech` is a failure for the pair. `isProbabilityMeasure_ddgMech`: the output law is a probability measure for all permitted
parameters. `DDGPrivacyStatement scale rho` is the printed statement for `d = 1`, positive `n` and `m`, `0 < β < 1` and zero-out
neighbours with a fixed number of clients, with a condition `scale γ σ` on the noise. The printed theorem permits `d = 1`, so a failure
for `d = 1` is a failure of the printed statement.

**The results.** The example is `d = 1`, `n = 10`, `c = γ = 1`, `σ = 1/25 = 0.04`, `β = 1/100`, `m = 2`; one client has the value `1`
and the others have the value `0`.

* `not_ddgPrivacyStatement_v4`: the inequality as printed in v4 fails for these parameters.
* `not_ddgPrivacyStatement_old`: the inequality as printed in arXiv v1, v2, v3 and in the ICML 2021 version fails for these parameters.
* `not_renyiLE_ddgMech`: the example is not `ρ`-zCDP for any `ρ ≤ 300`, in each direction of the pair, for each even modulus (`m = 2`,
  `m = 4`, ...) and for each common factor `g = c = γ`, `σ = g / 25`. The printed parameters are at most `215` (`ddgRhoV4_le`)
  and `148` (`ddgRhoOld_le`).
* `not_indist_approx_ddgMech`: the example is not `(ε, δ)`-differentially private for any `ε ≤ 300` and `δ ≤ 99/100`.
* `not_renyiLE_ddgMech_deletion`, `not_zcdpLE_ddgMech_deletion`: literal deletion of the protected client and its noise. The direction
  from ten contributors to nine violates even the larger of the two printed v4 parameters (the parameter for nine clients is at most
  `220`, `ddgRhoV4_nine_le`).
* `not_ddgPrivacyStatement_v4_of_sq_ge`: the condition `σ² ≥ γ / 2`, which the v4 text of Proposition 26 and Theorem 36 displays, does
  not repair the statement. If the inputs and `c, γ, σ` are multiplied by `400` (`c = γ = 400`, `σ = 16`), the normalised mechanism does
  not change and the condition holds. Lean proves the failure of `DDGPrivacyStatement` with this condition. Proposition 26 and Theorem 36
  themselves are not in this file: Section 8.6 of the referee report has a separate paper argument for them (Proposition 26 in lattice
  units, Theorem 36 with a random sign and the modular period `4 γ`).

Numbers at 50 digits (not interval arithmetic; from a working script that is not in the repository): the printed `ρ` is `212.794919` (v4) and `146.948730`
(older formula). The Kullback-Leibler divergence from the law for the nonzero input to the law for the zero input is `309.504268` for
`m = 2`. For `m = 4` it is `309.504268` for the averaged sign and `310.197415` for a known sign. `zCDP` with `ρ` needs a divergence of at
most `ρ`.

**The proof.** Let `r = e^{-625/2}`. One noise variable is not zero with a probability of at most `3 r` (`dgMeasure_ne_zero_le`, a
geometric series). So all ten noise variables are zero, except with a probability of at most `30 r ≤ e^{-308}` (`dgPi_ne_zero_le`).
The inputs `0` and `±1` are integers, so the rounding does not change them. The sum of the rounded inputs is `±1` for the first input
and `0` for the second input. So the event "the residue is odd" has a probability of at least `1 - e^{-308}` in the first case
(`ddgMech_input_even_le`) and of at most `e^{-308}` in the second case (`ddgMech_zero_odd_le`). Data processing for this event at the
Rényi order `101/100` contradicts each `ρ ≤ 300`. The proof uses no convolution theorem. The referee report uses the binary
Kullback-Leibler divergence of the same event; the order `101/100` gives a statement about the definition of zCDP directly.

**Version-specific verdicts** (from the referee report, Section 8.1, and from the later external audit, which could also read v2 and v3;
the Lean theorems are only about the definitions of this file):

| Version and example | Verdict | Reason |
|---|---|---|
| arXiv v1, v2, v3, `n = 10`, `σ = 0.04`, fixed roster, modulus two | fails as printed | `τ d / 2` gives the smaller parameter |
| arXiv v4, Theorem 1, fixed roster, modulus two | fails as printed | `2 τ d` in the first branch; footnote 3 permits zero-out |
| arXiv v4, modulus four | fails as printed | direct calculation |
| arXiv v4, literal deletion of one client with its noise | fails as printed | parity, from ten noises to nine |
| ICML main paper, Theorem 5, modulus two | fails as printed | the older first branch is smaller |
| ICML supplement, Theorem 1 | fails as printed | the same small-scale issue (only the referee read this supplement) |
| Propositions 13 and 14 at the scale of the example | no failure confirmed | their explicit scale condition excludes it |
| Proposition 26 and Theorem 36, parameters without the factor `400` | no failure confirmed | their displayed condition excludes them |
| Proposition 26 and Theorem 36, parameters with the factor `400` | fails under the displayed condition | paper argument, not in Lean |

**Modelling choices** (from the referee report, Section 8.3):

| Choice | Verdict | Reason |
|---|---|---|
| `d = 1` | matches the paper | one is a power of two |
| ten trustworthy clients | matches the paper | the privacy theorem permits this |
| `c = γ = 1` | matches the paper | both are positive |
| `σ = 0.04` | matches the paper | the introductory theorem needs a positive scale |
| `β = 0.01` | matches the paper | `D² = 4`, as for the paper's unconditional rounding limit `β ↓ 0` |
| one input equal to one | matches the paper | exactly at the clipping radius |
| all other inputs zero | matches the paper | permitted |
| zeroing the protected input | matches the paper | footnote 3 |
| removing the client and its noise | matches the paper under literal deletion | Definition 5 discusses inputs of variable size |
| replacement by the opposite input | differs; not used here | excluded from this guarantee |
| public sign | matches the paper | the rotation in dimension one is a random sign |
| discarding the public sign | weaker observation | post-processing; the parity test does not change if the sign changes |
| exact rounding of integers | matches the paper | forced by the unbiased rounding rule |
| independent discrete Gaussian noises | matches the paper | Algorithm 1 |
| the sum without the modulus as the observation | differs; not used here | the theorem specifies a modular sum |
| modulus two or four | matches the paper | the privacy theorem has no lower limit that excludes them |
| the parity test | matches the paper | it is an event of the modular output |
| the Kullback-Leibler divergence as a test (numbers only) | valid | zCDP bounds it when the Rényi order goes to one; Lean uses `101/100` |

One more choice of this file: the statement has `0 < β < 1`, although the paper also permits `β = 0`. The Lean expression `ddgNormSq` must
not be used at `β = 0`: there `1 / 0 = 0` and `log 0 = 0` in Lean, so its value is not the limit of the paper.

**What stays valid.** The referee report does not find a failure of Propositions 13 and 14 on their own range `σ / γ ≥ 1/2`. Section 8.8
of the report proves the v4 guarantee on paper, for each dimension, for a fixed number of noise contributors, zero-out neighbours and
`σ / γ ≥ 1/2` (that is `σ² ≥ γ² / 4`, not `σ² ≥ γ / 2`). Its specialization to dimension one is
`DDGPrivacyStatement (fun γ σ => 1 / 2 ≤ σ / γ) ddgRhoV4`. **This repaired statement is not proved in Lean here.** The report did not
establish the older first-branch coefficient `τ d / 2` in this full range. Under literal deletion a scale condition is not sufficient:
for `n ≥ 2` and `α > n`, the divergence of order `α` from `n` noises to `n - 1` noises is unbounded when the modulus grows (Section 8.9
of the report).

**The place in the proof.** The argument divides by `γ` and then applies a convolution estimate that needs a lower limit on the normalised
scale `σ / γ` (Section 8.7 of the report).

**The experiments.** The paper reports that the implementation rounds the normalised noise scale up to an integer (footnote 13 of the
latest full version). So the experiments do not use the small scales of this example. The example does not show a privacy violation in the
reported experiments (Section 8.10).

**Limits.** The normalised scale `1/25` is very small, and the printed v4 parameter is numerically about `213`. These parameters are far from
practical privacy settings. The example has one dimension. It shows no failure for `σ / γ ≥ 1/2` or for the reported experiments.

**Earlier work.** We did not find an earlier report of this small-scale counterexample in the sources that were examined: the accessible
versions of the paper, the public documentation of the distributed-DP code, and the accessible issue list of
`google-research/federated`. The coefficient of the first branch changed between arXiv v3 and v4. We did not find an explicit discussion
that identifies this counterexample.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DPLean

/-! ### The mechanism in dimension one -/

/-- Clipping to `[-c, c]`: `x ↦ min (1, c / |x|) x`. For `x = 0` the value is `0`. -/
noncomputable def ddgClip (c x : ℝ) : ℝ := min 1 (c / |x|) * x

/-- The square `D²` of the norm bound of Theorem 1, in the dimension `d`. -/
noncomputable def ddgNormSq (d : ℕ) (c γ β : ℝ) : ℝ :=
  min (c ^ 2 + γ ^ 2 * d / 4 + γ * √(2 * Real.log (1 / β)) * (c + γ * √d / 2)) ((c + γ * √d) ^ 2)

/-- Unbiased rounding of a real number `y` to `⌊y⌋` or `⌊y⌋ + 1`, before the norm test. -/
noncomputable def ddgRound (y : ℝ) : Measure ℤ :=
  ENNReal.ofReal (1 - Int.fract y) • Measure.dirac ⌊y⌋ + ENNReal.ofReal (Int.fract y) • Measure.dirac (⌊y⌋ + 1)

/-- The integers that pass the norm test: `γ |z| ≤ D`. -/
def ddgAccept (c γ β : ℝ) : Set ℤ := {z | (γ * z) ^ 2 ≤ ddgNormSq 1 c γ β}

/-- The rounded value of one client with the input `x`, for the public sign `ξ`. The input is clipped, divided by `γ`, multiplied by
the sign, and rounded; the rounding is repeated until the norm test accepts, so the law is a conditional law. -/
noncomputable def ddgEncode (c γ β ξ x : ℝ) : Measure ℤ := (ddgRound (ξ * (ddgClip c x / γ)))[|ddgAccept c γ β]

/-- The law of the sum modulo `m` for a fixed public sign `ξ`. The `n` clients round independently, and each client adds an independent
discrete Gaussian number with the parameter `σ / γ` (`dgMeasure (γ / σ)`, because `dgMeasure a` has the parameter `1 / a`). -/
noncomputable def ddgOut (n m : ℕ) (c γ σ β ξ : ℝ) (x : Fin n → ℝ) : Measure (ZMod m) :=
  ((Measure.pi fun i => ddgEncode c γ β ξ (x i)).prod (Measure.pi fun _ : Fin n => dgMeasure (γ / σ))).map
    fun p => ((∑ i, (p.1 i + p.2 i) : ℤ) : ZMod m)

/-- The law of the sum modulo `m`, averaged over the uniform public sign. This observer sees less than an observer who also sees the
sign, so a failure for this law is also a failure for the pair (sign, sum). -/
noncomputable def ddgMech (n m : ℕ) (c γ σ β : ℝ) (x : Fin n → ℝ) : Measure (ZMod m) :=
  (2⁻¹ : ℝ≥0∞) • ddgOut n m c γ σ β 1 x + (2⁻¹ : ℝ≥0∞) • ddgOut n m c γ σ β (-1) x

/-! ### The printed privacy parameter -/

/-- `τ = 10 ∑_{j=1}^{n-1} exp (-2 π² (σ²/γ²) j/(j+1))`. -/
noncomputable def ddgTau (n : ℕ) (γ σ : ℝ) : ℝ :=
  10 * ∑ j ∈ Finset.Ico 1 n, Real.exp (-2 * Real.pi ^ 2 * (σ ^ 2 / γ ^ 2) * (j / (j + 1)))

/-- The printed `ρ`, with the coefficient `κ` of `τ d` in the first branch. -/
noncomputable def ddgRho (κ : ℝ) (d n : ℕ) (c γ σ β : ℝ) : ℝ :=
  1 / 2 * min (ddgNormSq d c γ β / (n * σ ^ 2) + κ * ddgTau n γ σ * d)
    ((√(ddgNormSq d c γ β) / (√n * σ) + ddgTau n γ σ * √d) ^ 2)

/-- The parameter `ρ` of Theorem 1 in arXiv 2102.06387v4 (`2 τ d` in the first branch). -/
noncomputable def ddgRhoV4 : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := ddgRho 2

/-- The parameter `ρ` of arXiv v1, v2, v3 and of the ICML 2021 version (`τ d / 2` in the first branch). -/
noncomputable def ddgRhoOld : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := ddgRho (1 / 2)

/-- `ρ`-zCDP for one pair of laws, in one direction: `D_α (P ‖ Q) ≤ ρ α` for each `α > 1`. -/
def ZCDPLE {Ω : Type*} [MeasurableSpace Ω] (ρ : ℝ) (P Q : Measure Ω) : Prop := ∀ α : ℝ, 1 < α → RenyiLE α (ρ * α) P Q

/-- The printed privacy statement in dimension one, for zero-out neighbours, with an additional condition `scale γ σ` on the noise.
`rho` is the printed parameter. The introductory theorem has no condition on the scale: `scale = fun _ _ => True`. -/
def DDGPrivacyStatement (scale : ℝ → ℝ → Prop) (rho : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (n m : ℕ) (c γ σ β : ℝ), 1 ≤ n → 1 ≤ m → 0 < c → 0 < γ → 0 < σ → 0 < β → β < 1 → scale γ σ →
    ∀ (x : Fin n → ℝ) (i : Fin n),
      ZCDPLE (rho 1 n c γ σ β) (ddgMech n m c γ σ β x) (ddgMech n m c γ σ β (Function.update x i 0)) ∧
      ZCDPLE (rho 1 n c γ σ β) (ddgMech n m c γ σ β (Function.update x i 0)) (ddgMech n m c γ σ β x)

/-! ### The mechanism is well defined -/

private theorem isProbabilityMeasure_ddgRound (y : ℝ) : IsProbabilityMeasure (ddgRound y) := by
  refine ⟨?_⟩
  simp only [ddgRound, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [Int.fract_lt_one y]) (Int.fract_nonneg y)]
  simp

private theorem abs_ddgClip_le {c : ℝ} (hc : 0 < c) (x : ℝ) : |ddgClip c x| ≤ c := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [ddgClip] using hc.le
  · have hx' : 0 < |x| := abs_pos.2 hx
    rw [ddgClip, abs_mul, abs_of_nonneg (by positivity)]
    calc min 1 (c / |x|) * |x| ≤ c / |x| * |x| := by gcongr; exact min_le_right _ _
      _ = c := by field_simp

private theorem sq_le_ddgNormSq {c γ : ℝ} (β : ℝ) (hc : 0 < c) (hγ : 0 < γ) : c ^ 2 ≤ ddgNormSq 1 c γ β := by
  refine le_min ?_ ?_
  · have : 0 ≤ γ * √(2 * Real.log (1 / β)) * (c + γ * √(1 : ℕ) / 2) := by positivity
    have : 0 ≤ γ ^ 2 * (1 : ℕ) / 4 := by positivity
    linarith
  · refine pow_le_pow_left₀ hc.le ?_ 2
    have : 0 ≤ γ * √(1 : ℕ) := by positivity
    linarith

/-- The norm test accepts with positive probability, so the repetition ends. -/
private theorem ddgRound_accept_ne_zero {c γ : ℝ} (β : ℝ) (hc : 0 < c) (hγ : 0 < γ) {y : ℝ} (hy : |y| ≤ c / γ) :
    ddgRound y (ddgAccept c γ β) ≠ 0 := by
  -- an integer that is not farther from zero than `y` is accepted
  have hacc (z : ℤ) (hz : |(z : ℝ)| ≤ |y|) : z ∈ ddgAccept c γ β := by
    refine le_trans ?_ (sq_le_ddgNormSq β hc hγ)
    rw [← sq_abs, abs_mul, abs_of_pos hγ]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc γ * |(z : ℝ)| ≤ γ * (c / γ) := by gcongr; exact hz.trans hy
      _ = c := by field_simp
  have h1 := Int.fract_lt_one y
  have h0 := Int.fract_nonneg y
  have hf := Int.floor_add_fract y
  simp only [ddgRound, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ne_eq, add_eq_zero, not_and_or]
  by_cases h : 0 ≤ y ∨ Int.fract y = 0
  · left
    have hz : ⌊y⌋ ∈ ddgAccept c γ β := by
      apply hacc
      rcases h with h | h
      · have : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.2 h
        rw [abs_of_nonneg this, abs_of_nonneg h]; linarith
      · rw [show (⌊y⌋ : ℝ) = y by linarith]
    rw [Measure.dirac_apply_of_mem hz, mul_one, ENNReal.ofReal_eq_zero]
    linarith
  · right
    push Not at h
    have hpos : 0 < Int.fract y := lt_of_le_of_ne h0 (Ne.symm h.2)
    have hz : ⌊y⌋ + 1 ∈ ddgAccept c γ β := by
      apply hacc
      have : ((⌊y⌋ + 1 : ℤ) : ℝ) ≤ 0 := by
        have : ⌊y⌋ < 0 := Int.floor_lt.2 (by simpa using h.1)
        exact_mod_cast (by omega : ⌊y⌋ + 1 ≤ 0)
      rw [abs_of_nonpos this, abs_of_neg h.1]
      push_cast
      linarith
    rw [Measure.dirac_apply_of_mem hz, mul_one, ENNReal.ofReal_eq_zero]
    linarith

/-- For all permitted parameters and all inputs the output law is a probability measure. -/
theorem isProbabilityMeasure_ddgMech (n m : ℕ) {c γ σ : ℝ} (β : ℝ) (hc : 0 < c) (hγ : 0 < γ) (hσ : 0 < σ) (x : Fin n → ℝ) :
    IsProbabilityMeasure (ddgMech n m c γ σ β x) := by
  have key (ξ : ℝ) (hξ : |ξ| = 1) : IsProbabilityMeasure (ddgOut n m c γ σ β ξ x) := by
    have (i : Fin n) : IsProbabilityMeasure (ddgEncode c γ β ξ (x i)) := by
      have := isProbabilityMeasure_ddgRound (ξ * (ddgClip c (x i) / γ))
      refine cond_isProbabilityMeasure (ddgRound_accept_ne_zero β hc hγ ?_)
      rw [abs_mul, hξ, one_mul, abs_div, abs_of_pos hγ]
      gcongr
      exact abs_ddgClip_le hc _
    have := isProbabilityMeasure_dgMeasure (div_pos hγ hσ)
    unfold ddgOut
    infer_instance
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  refine ⟨?_⟩
  simp [ddgMech, ENNReal.inv_two_add_inv_two]

/-! ### The mass of the noise away from zero -/

/-- One noise variable: `Pr[X ≠ 0] ≤ 3 r` with `r = exp (-a² / 2) ≤ 1 / 3`. -/
theorem dgMeasure_ne_zero_le {a : ℝ} (ha : 0 < a) (hr : Real.exp (-a ^ 2 / 2) ≤ 1 / 3) :
    dgMeasure a {k | k ≠ 0} ≤ ENNReal.ofReal (3 * Real.exp (-a ^ 2 / 2)) := by
  set r := Real.exp (-a ^ 2 / 2) with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hprob := isProbabilityMeasure_dgMeasure ha
  -- the normalising sum is at most `1 + 2 r / (1 - r)`
  have hnorm : dgNorm a ≤ 1 + 3 * r := by
    have hs := summable_dgWeight ha
    have hgeo : HasSum (fun n : ℕ => r * r ^ n) (r * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0.le (by linarith)).mul_left r
    have hterm (n : ℕ) : dgWeight a ((n : ℤ) + 1) ≤ r * r ^ n := by
      rw [← pow_succ', hrdef, ← Real.exp_nat_mul, dgWeight]
      apply Real.exp_le_exp.2
      push_cast
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg hn (by linarith : (0 : ℝ) ≤ n + 1))]
    have hs1 : Summable fun n : ℕ => dgWeight a ((n : ℤ) + 1) :=
      Summable.of_nonneg_of_le (fun _ => (dgWeight_pos _ _).le) hterm hgeo.summable
    have hle : ∑' n : ℕ, dgWeight a ((n : ℤ) + 1) ≤ r * (1 - r)⁻¹ :=
      (hs1.tsum_le_tsum hterm hgeo.summable).trans hgeo.tsum_eq.le
    have hneg : ∀ n : ℕ, dgWeight a (-((n : ℤ) + 1)) = dgWeight a ((n : ℤ) + 1) := fun n => dgWeight_neg _ _
    have hsplit : dgNorm a = dgWeight a 0 + 2 * ∑' n : ℕ, dgWeight a ((n : ℤ) + 1) := by
      have h1 : HasSum (fun n : ℕ => dgWeight a (n : ℤ)) (dgWeight a 0 + ∑' n : ℕ, dgWeight a ((n : ℤ) + 1)) := by
        have := (hasSum_nat_add_iff (f := fun n : ℕ => dgWeight a (n : ℤ)) 1).1 (by simpa using hs1.hasSum)
        simpa [add_comm] using this
      have h2 : HasSum (fun n : ℕ => dgWeight a (-((n : ℤ) + 1))) (∑' n : ℕ, dgWeight a ((n : ℤ) + 1)) := by
        simpa only [hneg] using hs1.hasSum
      rw [dgNorm, (HasSum.of_nat_of_neg_add_one h1 h2).tsum_eq]
      ring
    have h0 : dgWeight a 0 = 1 := by simp [dgWeight]
    have hinv : r * (1 - r)⁻¹ ≤ 3 / 2 * r := by
      rw [mul_comm]
      gcongr
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    rw [hsplit, h0]
    linarith
  -- the mass at zero is at least `1 - 3 r`
  have hmass : 1 - 3 * r ≤ dgMass a 0 := by
    have hpos := dgNorm_pos ha
    rw [dgMass, le_div_iff₀ hpos, show dgWeight a 0 = 1 by simp [dgWeight]]
    nlinarith
  have hcompl : {k : ℤ | k ≠ 0} = {0}ᶜ := by ext; simp
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton _), dgMeasure_singleton ha, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (dgMass_pos ha 0).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `n` independent noise variables: the probability that one of them is not zero (union bound). -/
theorem dgPi_ne_zero_le (n : ℕ) {a : ℝ} (ha : 0 < a) (hr : Real.exp (-a ^ 2 / 2) ≤ 1 / 3) :
    (Measure.pi fun _ : Fin n => dgMeasure a) {w | ∃ i, w i ≠ 0} ≤ ENNReal.ofReal (n * (3 * Real.exp (-a ^ 2 / 2))) := by
  have := isProbabilityMeasure_dgMeasure ha
  have h1 (i : Fin n) : (Measure.pi fun _ : Fin n => dgMeasure a) {w | w i ≠ 0} ≤
      ENNReal.ofReal (3 * Real.exp (-a ^ 2 / 2)) := by
    refine le_trans (le_of_eq ?_) (dgMeasure_ne_zero_le ha hr)
    exact (measurePreserving_eval (fun _ : Fin n => dgMeasure a) i).measure_preimage
      (MeasurableSet.of_discrete (s := {k : ℤ | k ≠ 0})).nullMeasurableSet
  rw [ofPred_exists]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul n.cast_nonneg,
    ENNReal.ofReal_natCast]

/-! ### The parity test -/

/-- The event "the released residue is odd". It is an event of the residue modulo `m` because `m` is even. -/
def ddgOdd {m : ℕ} (hm : 2 ∣ m) : Set (ZMod m) := {z | ZMod.castHom hm (ZMod 2) z = 1}

private theorem intCast_mem_ddgOdd {m : ℕ} (hm : 2 ∣ m) (k : ℤ) : ((k : ℤ) : ZMod m) ∈ ddgOdd hm ↔ Odd k := by
  rw [ddgOdd, mem_ofPred_eq, map_intCast, ZMod.intCast_eq_one_iff_odd]

private theorem pi_dirac {n : ℕ} (k : Fin n → ℤ) : (Measure.pi fun i => Measure.dirac (k i)) = Measure.dirac k := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases h : k ∈ univ.pi s
  · rw [indicator_of_mem h, Finset.prod_congr rfl fun i _ => indicator_of_mem (h i (mem_univ i)) _]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ∉ s i := by simpa [mem_pi] using h
    rw [indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]

/-- An accepted integer is not changed by the rounding. -/
private theorem ddgEncode_eq_dirac {c γ β ξ x : ℝ} {k : ℤ} (hk : ξ * (ddgClip c x / γ) = k) (ha : k ∈ ddgAccept c γ β) :
    ddgEncode c γ β ξ x = Measure.dirac k := by
  classical
  have : ddgRound (k : ℝ) = Measure.dirac k := by simp [ddgRound]
  rw [ddgEncode, hk, this, ProbabilityTheory.cond, restrict_dirac' (MeasurableSet.of_discrete), ite_eq_left ha,
    Measure.dirac_apply_of_mem ha, inv_one, one_smul]

/-- If the rounded inputs are the fixed integers `k i`, the output is the residue of `∑ k i`, unless a noise variable is not
zero. So an event that does not contain this residue has a small probability. -/
private theorem ddgOut_le {n m : ℕ} {c γ σ β ξ : ℝ} {x : Fin n → ℝ} {k : Fin n → ℤ} (hγ : 0 < γ) (hσ : 0 < σ)
    (hr : Real.exp (-(γ / σ) ^ 2 / 2) ≤ 1 / 3)
    (hk : ∀ i, ξ * (ddgClip c (x i) / γ) = k i) (ha : ∀ i, k i ∈ ddgAccept c γ β)
    {S : Set (ZMod m)} (hS : (((∑ i, k i : ℤ)) : ZMod m) ∉ S) :
    ddgOut n m c γ σ β ξ x S ≤ ENNReal.ofReal (n * (3 * Real.exp (-(γ / σ) ^ 2 / 2))) := by
  have hprob := isProbabilityMeasure_dgMeasure (div_pos hγ hσ)
  simp only [ddgOut, fun i => ddgEncode_eq_dirac (hk i) (ha i)]
  rw [pi_dirac, Measure.dirac_prod, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  refine (measure_mono fun w hw => ?_).trans (dgPi_ne_zero_le n (div_pos hγ hσ) hr)
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_not] at hcon
  apply hS
  simpa [hcon] using hw

/-! ### The two output laws of the example -/

/-- The input of the example: the first client has the value `g`, and the other clients have the value `0`. -/
noncomputable def ddgInput (n : ℕ) (g : ℝ) : Fin (n + 1) → ℝ := Pi.single 0 g

private theorem noise_small {n : ℕ} (hn : n ≤ 10) {g : ℝ} (hg : 0 < g) :
    Real.exp (-(g / (g / 25)) ^ 2 / 2) ≤ 1 / 3 ∧ n * (3 * Real.exp (-(g / (g / 25)) ^ 2 / 2)) ≤ Real.exp (-308) := by
  have ha : g / (g / 25) = 25 := by field_simp
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h32 : (30 : ℝ) ≤ Real.exp (9 / 2) := by
    have h5 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    have : Real.exp 4 ≤ Real.exp (9 / 2) := Real.exp_le_exp.2 (by norm_num)
    norm_num at h5
    linarith
  have hsplit : Real.exp (-(25 : ℝ) ^ 2 / 2) * Real.exp (9 / 2) = Real.exp (-308) := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-(25 : ℝ) ^ 2 / 2)
  have h1 : Real.exp (-308) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hn' : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  rw [ha]
  constructor <;> nlinarith

private theorem mem_accept {g β : ℝ} (hg : 0 < g) {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = -1) : k ∈ ddgAccept g g β := by
  refine le_trans ?_ (sq_le_ddgNormSq β hg hg)
  rcases hk with rfl | rfl | rfl
  · simp [sq_nonneg]
  · simp
  · simp

private theorem ddgMech_le_of_signs {n m : ℕ} {c γ σ β : ℝ} {x : Fin n → ℝ} {S : Set (ZMod m)} {B : ℝ≥0∞}
    (h1 : ddgOut n m c γ σ β 1 x S ≤ B) (h2 : ddgOut n m c γ σ β (-1) x S ≤ B) : ddgMech n m c γ σ β x S ≤ B := by
  simp only [ddgMech, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  calc _ ≤ 2⁻¹ * B + 2⁻¹ * B := by gcongr
    _ = B := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **All inputs are zero** (`n ≤ 10` noise contributors): an odd residue has a probability of at most `e^{-308}`. -/
theorem ddgMech_zero_odd_le {n m : ℕ} (hn : n ≤ 10) (hm : 2 ∣ m) {g : ℝ} (β : ℝ) (hg : 0 < g) :
    ddgMech n m g g (g / 25) β 0 (ddgOdd hm) ≤ ENNReal.ofReal (Real.exp (-308)) := by
  obtain ⟨hr, hB⟩ := noise_small hn hg
  have key (ξ : ℝ) : ddgOut n m g g (g / 25) β ξ 0 (ddgOdd hm) ≤ ENNReal.ofReal (Real.exp (-308)) := by
    refine (ddgOut_le (k := fun _ => 0) hg (by positivity) hr (fun i => by simp [ddgClip])
      (fun i => mem_accept hg (Or.inl rfl)) ?_).trans (ENNReal.ofReal_le_ofReal hB)
    rw [intCast_mem_ddgOdd]
    simp
  exact ddgMech_le_of_signs (key 1) (key (-1))

/-- **One input is `g = c = γ`**: a residue that is not odd has a probability of at most `e^{-308}`. -/
theorem ddgMech_input_even_le {n m : ℕ} (hn : n + 1 ≤ 10) (hm : 2 ∣ m) {g : ℝ} (β : ℝ) (hg : 0 < g) :
    ddgMech (n + 1) m g g (g / 25) β (ddgInput n g) (ddgOdd hm)ᶜ ≤ ENNReal.ofReal (Real.exp (-308)) := by
  obtain ⟨hr, hB⟩ := noise_small hn hg
  have key (s : ℤ) (hs : s = 1 ∨ s = -1) :
      ddgOut (n + 1) m g g (g / 25) β s (ddgInput n g) (ddgOdd hm)ᶜ ≤ ENNReal.ofReal (Real.exp (-308)) := by
    refine (ddgOut_le (k := Pi.single 0 s) hg (by positivity) hr (fun i => ?_)
      (fun i => mem_accept hg ?_) ?_).trans (ENNReal.ofReal_le_ofReal hB)
    · rcases eq_or_ne i 0 with rfl | hi
      · simp [ddgInput, ddgClip, abs_of_pos hg, hg.ne']
      · simp [ddgInput, ddgClip, hi]
    · rcases eq_or_ne i 0 with rfl | hi
      · simpa using Or.inr hs
      · simp [hi]
    · rw [notMem_compl_iff, intCast_mem_ddgOdd, Finset.sum_pi_single']
      rcases hs with rfl | rfl <;> simp
  exact ddgMech_le_of_signs (by simpa using key 1 (Or.inl rfl)) (by simpa using key (-1) (Or.inr rfl))

/-! ### From the event to the privacy definitions -/

private theorem exp_neg_308_le : Real.exp (-308) ≤ 1 / 1000 := by
  have h : (1000 : ℝ) ≤ Real.exp 308 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 308 by norm_num)
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

section Tests

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω}

private theorem ge_of_compl_le (hS : MeasurableSet S) (hP : P Sᶜ ≤ ENNReal.ofReal (Real.exp (-308))) :
    ENNReal.ofReal (999 / 1000) ≤ P S := by
  have h := prob_add_prob_compl (μ := P) hS
  have h2 : P Sᶜ ≤ ENNReal.ofReal (1 / 1000) := hP.trans (ENNReal.ofReal_le_ofReal exp_neg_308_le)
  have h3 : ENNReal.ofReal (999 / 1000) + ENNReal.ofReal (1 / 1000) ≤ P S + ENNReal.ofReal (1 / 1000) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rw [← h]
    gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

/-- The test at the Rényi order `101/100`. -/
private theorem not_renyiLE_of_event [IsProbabilityMeasure Q] (hS : MeasurableSet S)
    (hP : P Sᶜ ≤ ENNReal.ofReal (Real.exp (-308))) (hQ : Q S ≤ ENNReal.ofReal (Real.exp (-308))) {ρ : ℝ} (hρ : ρ ≤ 300) :
    ¬ RenyiLE (101 / 100) (ρ * (101 / 100)) P Q := by
  intro h
  have h1 := h.measure_rpow_le (by norm_num) hS
  have hlow : ENNReal.ofReal ((999 / 1000) ^ (101 / 100 : ℝ)) ≤ P S ^ (101 / 100 : ℝ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    exact ENNReal.rpow_le_rpow (ge_of_compl_le hS hP) (by norm_num)
  have hup : Q S ^ (101 / 100 - 1 : ℝ) ≤ ENNReal.ofReal (Real.exp (-308 / 100)) := by
    refine (ENNReal.rpow_le_rpow hQ (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
    norm_num
  have h2 := (hlow.trans h1).trans (mul_le_mul_right hup _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h2
  have h3 : ((999 / 1000 : ℝ)) ^ (2 : ℝ) ≤ (999 / 1000) ^ (101 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h4 : Real.exp ((101 / 100 - 1) * (ρ * (101 / 100)) + -308 / 100) ≤ Real.exp (-(1 / 20)) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-(1 / 20)) ≤ 20 / 21 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  rw [Real.rpow_two] at h3
  norm_num at h3 h5
  linarith

/-- The hockey-stick test: `P S > e^ε Q S + δ`. -/
private theorem lt_of_event (hS : MeasurableSet S)
    (hP : P Sᶜ ≤ ENNReal.ofReal (Real.exp (-308))) (hQ : Q S ≤ ENNReal.ofReal (Real.exp (-308))) {ε δ : ℝ} (hε : ε ≤ 300)
    (hδ : δ ≤ 99 / 100) : ENNReal.ofReal (Real.exp ε) * Q S + ENNReal.ofReal δ < P S := by
  have h8 : Real.exp ε * Real.exp (-308) ≤ 1 / 200 := by
    have h1 : Real.exp ε * Real.exp (-308) ≤ Real.exp (-8) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : (2.7 : ℝ) ^ 8 ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
    have h3 : Real.exp (-8) ≤ 1 / 200 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at h2 ⊢
      linarith
    exact h1.trans h3
  calc ENNReal.ofReal (Real.exp ε) * Q S + ENNReal.ofReal δ
      ≤ ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (-308)) + ENNReal.ofReal (99 / 100) := by gcongr
    _ ≤ ENNReal.ofReal (1 / 200) + ENNReal.ofReal (99 / 100) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; gcongr
    _ < ENNReal.ofReal (999 / 1000) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num
    _ ≤ P S := ge_of_compl_le hS hP

end Tests

/-! ### The size of the printed parameter -/

/-- For `c = γ = g` and `σ = g / 25` the printed `ρ` is at most `2 · 625 / n + κ · 5 (n - 1)`. For `n = 10` and `κ = 2` this
is `215`, and for `n = 9` and `κ = 2` it is less than `220`. -/
theorem ddgRho_le {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) {g : ℝ} (β : ℝ) (hg : 0 < g) :
    ddgRho κ 1 n g g (g / 25) β ≤ 1250 / n + κ * (5 * (n - 1)) := by
  have hD : ddgNormSq 1 g g β ≤ 4 * g ^ 2 := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [Nat.cast_one, Real.sqrt_one]; ring
  have hτ : ddgTau n g (g / 25) ≤ 10 * (n - 1) := by
    rw [ddgTau]
    have : ∑ j ∈ Finset.Ico 1 n, Real.exp (-2 * Real.pi ^ 2 * ((g / 25) ^ 2 / g ^ 2) * (j / (j + 1))) ≤
        ∑ _j ∈ Finset.Ico 1 n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => Real.exp_le_one_iff.2 ?_
      have : 0 ≤ Real.pi ^ 2 * ((g / 25) ^ 2 / g ^ 2) * ((j : ℝ) / (j + 1)) := by positivity
      linarith
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one] at this
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ddgNormSq 1 g g β / (n * (g / 25) ^ 2) ≤ 2500 / n := by
    calc _ ≤ 4 * g ^ 2 / (n * (g / 25) ^ 2) := by gcongr
      _ = 2500 / n := by field_simp; norm_num
  have h2 := mul_le_mul_of_nonneg_left hτ hκ
  have h3 := min_le_left (ddgNormSq 1 g g β / (n * (g / 25) ^ 2) + κ * ddgTau n g (g / 25) * (1 : ℕ))
    ((√(ddgNormSq 1 g g β) / (√n * (g / 25)) + ddgTau n g (g / 25) * √(1 : ℕ)) ^ 2)
  have h4 : (2500 : ℝ) / n = 2 * (1250 / n) := by ring
  rw [ddgRho]
  rw [Nat.cast_one] at h3 ⊢
  linarith

theorem ddgRhoV4_le {g : ℝ} (β : ℝ) (hg : 0 < g) : ddgRhoV4 1 10 g g (g / 25) β ≤ 215 := by
  refine (ddgRho_le (by norm_num) (by norm_num) β hg).trans ?_
  norm_num

theorem ddgRhoV4_nine_le {g : ℝ} (β : ℝ) (hg : 0 < g) : ddgRhoV4 1 9 g g (g / 25) β ≤ 220 := by
  refine (ddgRho_le (by norm_num) (by norm_num) β hg).trans ?_
  norm_num

theorem ddgRhoOld_le {g : ℝ} (β : ℝ) (hg : 0 < g) : ddgRhoOld 1 10 g g (g / 25) β ≤ 148 := by
  refine (ddgRho_le (by norm_num) (by norm_num) β hg).trans ?_
  norm_num

/-! ### The main theorems -/

/-- **The example is not `ρ`-zCDP for any `ρ ≤ 300`**, in each direction of the zero-out pair. The parameters are `d = 1`, `n = 10`,
`c = γ = g`, `σ = g / 25`, an even modulus and one client with the input `g`. The failure is already at the Rényi order `101/100`. -/
theorem not_renyiLE_ddgMech {m : ℕ} (hm : 2 ∣ m) {g ρ : ℝ} (β : ℝ) (hg : 0 < g) (hρ : ρ ≤ 300) :
    ¬ RenyiLE (101 / 100) (ρ * (101 / 100)) (ddgMech 10 m g g (g / 25) β (ddgInput 9 g)) (ddgMech 10 m g g (g / 25) β 0) ∧
    ¬ RenyiLE (101 / 100) (ρ * (101 / 100)) (ddgMech 10 m g g (g / 25) β 0) (ddgMech 10 m g g (g / 25) β (ddgInput 9 g)) := by
  have h1 := isProbabilityMeasure_ddgMech 10 m β hg hg (show 0 < g / 25 by positivity) (ddgInput 9 g)
  have h2 := isProbabilityMeasure_ddgMech 10 m β hg hg (show 0 < g / 25 by positivity) 0
  have hodd := ddgMech_zero_odd_le (n := 10) le_rfl hm β hg
  have heven := ddgMech_input_even_le (n := 9) le_rfl hm β hg
  exact ⟨not_renyiLE_of_event MeasurableSet.of_discrete heven hodd hρ,
    not_renyiLE_of_event (S := (ddgOdd hm)ᶜ) MeasurableSet.of_discrete (by rwa [compl_compl]) heven hρ⟩

/-- **The same with a literal deletion**, in the direction from ten clients with their noise to nine clients with their noise. -/
theorem not_renyiLE_ddgMech_deletion {m : ℕ} (hm : 2 ∣ m) {g ρ : ℝ} (β : ℝ) (hg : 0 < g) (hρ : ρ ≤ 300) :
    ¬ RenyiLE (101 / 100) (ρ * (101 / 100)) (ddgMech 10 m g g (g / 25) β (ddgInput 9 g))
      (ddgMech 9 m g g (g / 25) β fun j => ddgInput 9 g j.succ) := by
  have hz : (fun j : Fin 9 => ddgInput 9 g j.succ) = 0 := by
    funext j
    simp [ddgInput, Fin.succ_ne_zero]
  rw [hz]
  have h1 := isProbabilityMeasure_ddgMech 10 m β hg hg (show 0 < g / 25 by positivity) (ddgInput 9 g)
  have h2 := isProbabilityMeasure_ddgMech 9 m β hg hg (show 0 < g / 25 by positivity) 0
  exact not_renyiLE_of_event MeasurableSet.of_discrete (ddgMech_input_even_le (n := 9) le_rfl hm β hg)
    (ddgMech_zero_odd_le (n := 9) (by norm_num) hm β hg) hρ

/-- **The example in terms of `(ε, δ)`**: for `ε ≤ 300` and `δ ≤ 99/100` the event "the residue is odd" violates `(ε, δ)`-differential
privacy. (`Indist c P Q` of the library bounds the probabilities of `Q` by those of `P`.) -/
theorem not_indist_approx_ddgMech {m : ℕ} (hm : 2 ∣ m) {g ε δ : ℝ} (β : ℝ) (hg : 0 < g) (hε : ε ≤ 300) (hδ : δ ≤ 99 / 100) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) (ddgMech 10 m g g (g / 25) β 0)
      (ddgMech 10 m g g (g / 25) β (ddgInput 9 g)) := by
  intro h
  have h1 := isProbabilityMeasure_ddgMech 10 m β hg hg (show 0 < g / 25 by positivity) (ddgInput 9 g)
  exact absurd (h (S := ddgOdd hm) MeasurableSet.of_discrete) (not_le.2 (lt_of_event MeasurableSet.of_discrete
    (ddgMech_input_even_le (n := 9) le_rfl hm β hg) (ddgMech_zero_odd_le (n := 10) le_rfl hm β hg) hε hδ))

/-- The reduction of the printed statement to the example. -/
private theorem not_statement {scale : ℝ → ℝ → Prop} {rho : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hs : scale g (g / 25)) (hρ : rho 1 10 g g (g / 25) (1 / 100) ≤ 300) : ¬ DDGPrivacyStatement scale rho := by
  intro h
  have h1 := (h 10 2 g g (g / 25) (1 / 100) (by norm_num) (by norm_num) hg hg (by positivity) (by norm_num) (by norm_num) hs
    (ddgInput 9 g) 0).1 (101 / 100) (by norm_num)
  have hz : Function.update (ddgInput 9 g) 0 0 = 0 := by simp [ddgInput, Pi.single]
  rw [hz] at h1
  exact (not_renyiLE_ddgMech (dvd_refl 2) (1 / 100) hg hρ).1 h1

/-- **The privacy inequality of Theorem 1 as printed in arXiv 2102.06387v4 fails** for `d = c = γ = 1`, `n = 10`, `σ = 1/25`,
`β = 1/100` and the modulus `2`. -/
theorem not_ddgPrivacyStatement_v4 : ¬ DDGPrivacyStatement (fun _ _ => True) ddgRhoV4 :=
  not_statement one_pos trivial ((ddgRhoV4_le _ one_pos).trans (by norm_num))

/-- **The same with the older parameter** of arXiv v1, v2, v3 and of the ICML 2021 version. -/
theorem not_ddgPrivacyStatement_old : ¬ DDGPrivacyStatement (fun _ _ => True) ddgRhoOld :=
  not_statement one_pos trivial ((ddgRhoOld_le _ one_pos).trans (by norm_num))

/-- **The condition `σ² ≥ γ / 2` does not repair the statement**: take `c = γ = 400`, `σ = 16`, one input `400` and nine inputs `0`. -/
theorem not_ddgPrivacyStatement_v4_of_sq_ge : ¬ DDGPrivacyStatement (fun γ σ => γ / 2 ≤ σ ^ 2) ddgRhoV4 :=
  not_statement (g := 400) (by norm_num) (by norm_num) ((ddgRhoV4_le _ (by norm_num)).trans (by norm_num))

/-- **The literal deletion**: the parameter that is printed for ten clients and the parameter that is printed for nine clients both fail. -/
theorem not_zcdpLE_ddgMech_deletion {m : ℕ} (hm : 2 ∣ m) {g : ℝ} (β : ℝ) (hg : 0 < g) :
    ¬ ZCDPLE (max (ddgRhoV4 1 10 g g (g / 25) β) (ddgRhoV4 1 9 g g (g / 25) β)) (ddgMech 10 m g g (g / 25) β (ddgInput 9 g))
      (ddgMech 9 m g g (g / 25) β fun j => ddgInput 9 g j.succ) := fun h =>
  not_renyiLE_ddgMech_deletion hm β hg
    (max_le ((ddgRhoV4_le β hg).trans (by norm_num)) ((ddgRhoV4_nine_le β hg).trans (by norm_num)))
    (h (101 / 100) (by norm_num))

end DPLean
