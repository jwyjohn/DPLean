import DPLean.Literature.GroupSampling

/-!
# Example-level sampling against user-level sampling: the objects

Charles, Ganesh, McKenna, McMahan, Mitchell, Pillutla, Rush, "Fine-Tuning Large Language
Models with User-Level Differential Privacy" (arXiv 2407.07737; published as "Learning
with User-Level Differential Privacy Under Fixed Compute Budgets", IEEE SaTML 2025)
compare two ways to train with user-level privacy. One user has at most `K` examples.

* **ELS** (example-level sampling). Each example is in the batch with probability `p`. The
  gradient of each example is clipped to norm 1. The noise has scale `σ_ELS`. The paper
  gives the tight pair of output distributions `N(0, σ²)` and `N(Binom(K, p), σ²)`
  (its Theorems 1 and 3). Here: `gaussR 0 s` and `elsOut K p s`.
* **ULS** (user-level sampling). Each user is in the batch with probability `p`. The
  gradient of each user is clipped to norm 1. The noise has scale `σ_ULS`. The tight pair
  is `N(0, σ²)` and `(1 - p) N(0, σ²) + p N(1, σ²)` (its Theorem 2). Here: `gaussR 0 s`
  and `ulsOut p s`.

The paper writes `σ_ELS(ε, δ)` and `σ_ULS(ε, δ)` for the infimum of the positive noise
scales for which the `T`-fold product of the pair is `(ε, δ)`-indistinguishable in both
directions. If every positive noise scale is enough, the infimum is `0`; then there is no
smallest positive noise scale.

**Conjecture 1 of the paper (arXiv:2407.07737v1, Section 3).** "Let `G_ULS = G_ELS = K`, and `p = q`. For all `ε`, `δ`,
`T`, `p`, and `K`, `σ_ELS ≤ K σ_ULS`." Lemma 1 of the paper compares the
one-step Rényi divergences in the mixture-to-Gaussian direction for integer orders
`α > 1`. The paper says that the `(ε, δ)` version is "challenging to prove".

The conjecture and this lemma are in the arXiv version only. The published version (IEEE
SaTML 2025) does not contain them. Its Section IV compares the two methods numerically, with
other parameters (`G_ULS = 1`, example rate `q / G_ELS`, the same noise multiplier). The
theorems of these files are about the comparison of the arXiv version. Theorem and lemma
numbers in these files are those of the arXiv version.

This file has only the definitions for one step (`T = 1`). The `T`-step definitions are
in `DPLean.Literature.ElsUlsSteps`. The theorems are in the files `ElsUlsRefute`,
`ElsUlsPositive`, `ElsUlsInf`, `ElsUlsSteps` and `ElsUlsInterior` of
`DPLean.Literature`.

The intended range of the parameters is `s > 0` and `0 ≤ p ≤ 1`. Outside this range the
definitions still make sense, because `ENNReal.ofReal` cuts negative weights to `0`, but
the objects are not the distributions of the paper.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.Literature

/-- The normal distribution `N(m, s²)` on the real line. For `s ≥ 0` the parameter `s` is
the standard deviation; for `s < 0` the standard deviation is `|s|`. -/
noncomputable abbrev gaussR (m s : ℝ) : Measure ℝ := gaussianReal m (s ^ 2).toNNReal

/-- The binomial weight `C(K, j) p^j (1 - p)^(K - j)`. -/
noncomputable def binomW (K : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)

/-- The ELS output when the user is in the data set: `N(Binom(K, p), s²)`, the mixture of
`N(j, s²)` with binomial weights. The noise scale is `s`. -/
noncomputable def elsOut (K : ℕ) (p s : ℝ) : Measure ℝ :=
  ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (binomW K p j) • gaussR (j : ℝ) s

/-- The ULS output when the user is in the data set: `(1 - p) N(0, s²) + p N(1, s²)`. -/
noncomputable def ulsOut (p s : ℝ) : Measure ℝ :=
  mix (ENNReal.ofReal p) (gaussR 0 s) (gaussR 1 s)

/-- One step of ELS with noise scale `s` is `(ε, δ)`-indistinguishable in both
directions. -/
def ElsDP (K : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) (s : ℝ) : Prop :=
  SymIndist (Curve.approx ε δ) (gaussR 0 s) (elsOut K p s)

/-- One step of ULS with noise scale `s` is `(ε, δ)`-indistinguishable in both
directions. -/
def UlsDP (p ε : ℝ) (δ : ℝ≥0∞) (s : ℝ) : Prop :=
  SymIndist (Curve.approx ε δ) (gaussR 0 s) (ulsOut p s)

/-- The one-step noise multiplier of ELS: the infimum of the noise scales `s > 0` for
which one step is `(ε, δ)`-indistinguishable. The value is `⊤` if no noise scale is
enough. -/
noncomputable def sigmaELS (K : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ _ : 0 < s ∧ ElsDP K p ε δ s, ENNReal.ofReal s

/-- The one-step noise multiplier of ULS. -/
noncomputable def sigmaULS (p ε : ℝ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ s : ℝ, ⨅ _ : 0 < s ∧ UlsDP p ε δ s, ENNReal.ofReal s

/-- The one-step content of Conjecture 1 at the noise scale `σ` of ULS: if ULS with noise
`σ` is `(ε, δ)`-indistinguishable, then ELS with noise `K σ` is. -/
def ElsLeUls (K : ℕ) (p ε : ℝ) (δ : ℝ≥0∞) (σ : ℝ) : Prop :=
  UlsDP p ε δ σ → ElsDP K p ε δ (K * σ)

end DPLean.Literature
