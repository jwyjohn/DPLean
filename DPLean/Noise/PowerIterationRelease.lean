import DPLean.Core.GaussianComposition
import DPLean.OneDirection.Kahane
import DPLean.Noise.ClassicalGaussianRange

/-!
# The release of two factors after a power iteration (PowerDP)

This file is about the privacy of **one call** of PowerDP, Algorithm 2 of arXiv 2605.08443, version 1 (FedPower). The printed statement is
Theorem 5.2 of the paper. It says that the noise multiplier `σ ≥ √(2 log (1.25/δ₀)) / ε₀` gives `(ε₀, δ₀)`-DP. We call this inequality
*the noise condition in Theorem 5.2*. The arXiv HTML displays it as equation (21). The theorem has no printed upper bound on `ε₀`.

**Our reading.** Theorem 5.2 gives no adjacency relation for the input matrices. We use all pairs of matrices with Frobenius norm at most
`C_W`, with `C_W > 0`. The orthonormalization is ordinary Gram–Schmidt. The observer receives the two returned matrices: the noisy left
factor and the **orthonormalized** noisy right factor.

**The verdict for this reading.** Take target rank `1`, at least `2` rows, at least `768` columns, `δ₀ = 10⁻⁵`, `ε₀ = 3`, `6` or `9`, and
equality in the noise condition. The guarantee as printed fails for these parameters. The violation uses two inputs with the Frobenius
distance `√2 C_W` (`PowerDP.frob_rankOne_sub`). A hypothetical adjacency relation with distance at most `C_W` would exclude this pair. The
paper gives no such condition in Theorem 5.2, and this file does not decide that case.

**What stays valid.** The norm bound of each projected factor (Lemma 5.1 of the paper) and the post-processing step at the end of the
algorithm are correct. Let `C_W > 0`, `σ > 0` and `ε ≥ 0`. One call is `(ε, δ)`-DP when `δ(ε; 2√2/σ) ≤ δ`, for each orthonormalization rule
with the properties `PowerDP.IsOrthRule`. With Gram–Schmidt it is `(ε, δ)`-DP when `δ(ε; 2/σ) ≤ δ`. Here `δ(ε; μ)` is the exact Gaussian
profile.

**The experiments of the paper have other parameters.** They report *total* sample-level budgets of `3`, `6` and `9` with `δ = 10⁻⁵`, over
`200` rounds, at rank `8`. The published settings do not determine the budget of one call. So this file shows no violation of the reported
experimental budgets.

## The setting

* `PowerDP.Rows r d`: `r` vectors of length `d` with the Frobenius norm. A left factor is stored as its `r` columns.
* `PowerDP.powerIter`: `k + 1` rounds of `P ← orth (W Qᵀ)`, `Q ← orth (Pᵀ W)`. `PowerDP.factors`: the pair `(W Qᵀ, Pᵀ W)`.
* `PowerDP.rawPowerDP`: the two factors plus independent noise with the standard deviation `σ C` in each entry, for a standard Gaussian
  start `Q` that is not released. `PowerDP.powerDP`: the same, with the noisy right factor orthonormalized. This is the released output.
  The algorithm returns the right factor first. The file stores the left factor first. This has no effect on privacy.
* `PowerDP.IsOrthRule`: the two properties of the orthonormalization that the privacy proof uses. The rule is measurable, and its output
  satisfies the inequality of Bessel in each dimension. The upper bounds in this file have both properties as hypotheses.
  `PowerDP.gramSchmidtRule`: Gram–Schmidt with normalization. It has these properties (`gramSchmidtRule_isOrthRule`), and it is odd
  (`gramSchmidtRule_neg`).
* `PowerDP.BoundedPair C`: the adjacency "both matrices have Frobenius norm at most `C`". `PowerDP.rankOne C a b`: the matrix `C e_a e_bᵀ`.
* `PowerDP.paperSigma ε₀ δ₀`: the noise multiplier with equality in the noise condition.

The choices of the model. The sources are the referee report `reviews/codex_scan9_peft_check.md`, Section 3.3, and the audit report
`reviews/codex_scan10_lean_audit_d5.md`, Section 2.3.

| Choice | In this file, and the relation to the paper |
|---|---|
| Matrix adjacency | All pairs in the Frobenius ball. This is our interpretation. The paper does not specify it for one call. |
| Rank of the input | Rank-deficient inputs are allowed, as in Algorithm 2. Section 4.1 also uses the term "full-rank target matrix". |
| Target rank and dimensions | The violation has target rank one, `m ≥ 2` and `n ≥ 768`. For example `m = n = 768`. The paper allows this. |
| Number of iterations | One or more. This matches the paper. |
| Start | Independent standard Gaussian entries, not released. The paper says "Gaussian" and does not give the covariance. |
| Orthonormalization | Ordinary Gram–Schmidt. The paper does not fully specify the sign. The violation does not treat a canonical sign rule. |
| Noise | Independent Gaussian entries with the standard deviation `σ C_W` in both factors. This matches the paper. |
| Observer | Sees both returned factors, as in Algorithm 2. The main adversary of FedPower (Section 3.2 of the paper) sees the final model. |
| Noisy right factor before the normalization | Not released by the algorithm. It is used here only for upper bounds (`rawPowerDP`). |
| `3`, `6`, `9` | Budgets of one call. In the experiments of the paper they are total budgets. |
| Training | No statement about neighboring training data sets, the full transcript or the total budget. |

## The results

* `PowerDP.not_dp_paperSigma`: for `m ≥ 2`, `n ≥ 768`, each positive number of iterations, each `C > 0` and `ε₀ ∈ {3, 6, 9}`, PowerDP of
  rank one with Gram–Schmidt and equality in the noise condition is not `(ε₀, 10⁻⁵)`-DP for the adjacency `BoundedPair C`.
* `PowerDP.delta_rankOne_three`, `delta_rankOne_six`, `delta_rankOne_nine`: for the inputs `C e_{a₁} e_{b₁}ᵀ` and `C e_{a₂} e_{b₂}ᵀ` with
  `a₁ ≠ a₂`, `b₁ ≠ b₂`, each valid `δ` is larger than `1.15 · 10⁻⁵`, `6.4 · 10⁻⁴` and `6 · 10⁻³`.
* `PowerDP.frob_rankOne`, `PowerDP.frob_rankOne_sub`: each of these inputs has the norm `C`, and their distance is `√2 C`.
* `PowerDP.factors_rankOne`: let `C > 0`. If the coordinate `Q_{0b}` of the start is not zero, the two noiseless factors of the input
  `C e_a e_bᵀ` are `s C e_a` and `s C e_b`. The common sign `s` is the sign of `Q_{0b}`. For a Gaussian start this coordinate is nonzero
  almost surely.
* `PowerDP.norm_leftFactor_le`, `norm_rightFactor_le`: for a rule with `IsOrthRule`, each factor has a norm of at most `‖W‖_F`. This is
  Lemma 5.1 of the paper.
* `PowerDP.rawPowerDP_gdp`, `powerDP_gdp`, `powerDP_repair`: let `C > 0` and `σ > 0`. For each rank, each rule with `IsOrthRule` and each
  positive number of iterations, the output is `(2√2/σ)`-GDP. So it is `(ε, δ)`-DP for each `ε ≥ 0` with `δ(ε; 2√2/σ) ≤ δ`.
* `PowerDP.rawPowerDP_gdp_of_odd`, `powerDP_gdp_of_odd`, `powerDP_repair_gramSchmidt`: if the rule is also odd, for example Gram–Schmidt,
  the parameter is `2/σ`.
* `PowerDP.calibProfile_three_six_nine`, `PowerDP.classicalMech_fails_nine`: the same calibration for *one* ordinary Gaussian release. It
  is sufficient at `ε₀ = 3` and `6` with `δ₀ = 10⁻⁵`. At `ε₀ = 9` it fails if an adjacent pair attains the sensitivity.

## The proof

The printed proof uses the norm bound of one projected matrix as the sensitivity of the joint release. Three points are missing. The
projection depends on the input. The distance of two matrices with the norm bound `C` can be larger than `C`. Two matrices are released.
The last orthonormalization is a valid post-processing.

**The violation.** Let `l = 1/σ`. In units of `σ C` the released pair is `B = s l e_a + H` and `U = (s l e_b + G)/‖s l e_b + G‖`. The test
uses only this pair and an independent standard Gaussian vector `G'` of dimension `n`. It accepts if `|B_{a₂}| ≤ 5/4` and
`|B_{a₁} + ‖G'‖ U_{b₁}| > √2 · 23/5`.

* The test does not change when both factors change sign. So we can calculate its probability with the common sign fixed to `+1`. The next
  two comparisons are for this fixed sign, not for the mixture of the two signs.
* The exchange of the lengths of two independent standard Gaussian vectors keeps their joint law (`pdp_swap`).
* Let `X = ‖G'‖ U_{b₁}`. For the first input, the law of `X` is at least `exp (-l h (h² + 1)/(2 (n - 1)))` times the restriction of
  `N(l, 1)` to `[0, h]`, with `h = 11/2` (`pdp_lower`).
* For the second input, `|X|` is stochastically dominated by `|N(0, 1)|` (`pdp_upper`). This is a comparison of laws, not of single values.

These comparisons bound the two test probabilities in terms of `Φ`. The alternating series of `Φ` and Taylor bounds of `exp` certify the
numbers (Part H).

**The repair.** For one value of the start, each factor moves by at most `2 C`, so the pair moves by at most `2√2 C`. The noise has the
standard deviation `σ C`. The bound is the same for each start, so it holds for the mixture. For an odd rule, the start `-Q` gives the
negated factors. For the second input we use `Q` or `-Q`, and we take the sign with the smaller joint distance. This decision is the same
for `Q` and `-Q`, so the reflection keeps the Gaussian law of the start (`pdp_flip`). The squared distance is then at most
`‖a‖² + ‖b‖² - 2 |⟨a, b⟩| ≤ 4 C²`.

## Limits

* The violation is for one call, target rank one, Gram–Schmidt, the adjacency `BoundedPair` and exactly the noise of the noise condition.
  A canonical sign rule is not treated there. The repair with `2√2/σ` covers each rule with `IsOrthRule`. It does not cover each measurable
  map: a measurable map can make a vector arbitrarily long.
* The file does not say which pairs of matrices come from neighboring training data sets. The aggregation of clipped client updates can
  restrict these pairs. The file does not contain the local training, the aggregation, or Theorems 5.3 and 5.4 of the paper.
* The two inputs of the violation have rank one. The audit report observes that, for a fixed number of iterations, the strict violation
  also holds for full-rank inputs that are sufficiently near to them. This is not in Lean.
* The classical calibration already fails at `ε₀ = 9`, `δ₀ = 10⁻⁵` for one ordinary Gaussian release with the sensitivity `C_W`
  (`PowerDP.classicalMech_fails_nine`). So the example at `9` does not isolate the problem of the joint release. The examples at `3` and
  `6` isolate it. Numerical, not in Lean: the least `δ` of one ordinary release at `3`, `6` and `9` is `3.22 · 10⁻⁷`, `2.53 · 10⁻⁶` and
  `1.36 · 10⁻⁵`.
* Numerical, not in Lean: before the normalization, the least `δ` of the rank-one pair at `ε₀ = 1, 2, 3, 6, 9` is `1.01 · 10⁻⁹`,
  `1.78 · 10⁻⁶`, `3.83 · 10⁻⁵`, `0.00346` and `0.0411`. After the normalization, for `n = 768`, the audit report calculates `3.73 · 10⁻⁵`,
  `0.00341` and `0.0407` at `ε₀ = 3, 6, 9`. The bounds that are proved in Lean are smaller than these values.
* The interval `0 < ε₀ ≤ 2` with `δ₀ = 10⁻⁵` is not in Lean. Section 3.6 of the referee report proves on paper that the rank-one pair
  passes there. Section 3.7 extends this to sign-symmetric rules with centered Gaussian start. This file does not decide this interval.
* Numerical, not in Lean: for `δ = 10⁻⁵` the condition with `2√2/σ` needs `2.44` (`ε = 3`), `2.68` (`ε = 6`) and `2.87` (`ε = 9`) times the
  noise of the noise condition. The condition with `2/σ` needs `1.73`, `1.90` and `2.03` times this noise. The factors are rounded up.
  These noise levels are sufficient. This file does not show that they are necessary for PowerDP.

## Earlier work

Verdict of the referee report (Section 3.16) and of the audit report (Section 2.10): PARTLY KNOWN. The search is incomplete.

* The concern about the sensitivity: PARTLY KNOWN. A public machine review of the paper (the Pith review of 12 May 2026) questions the
  sensitivity through the reconstruction, the clipping, the projection and the orthonormalization. It does not give the rank-one law or a
  calculation for the normalized output.
* The limit of the classical Gaussian calibration at large budgets: KNOWN. The audit report names Balle and Wang, arXiv 1805.06530; Zhao
  et al., arXiv 1911.12060, Theorem 1 and Remark 2, with a numerical threshold near `8.43` for `δ = 10⁻⁵`; and Vinterbo, arXiv 2012.10523,
  Section 4. The exact range is in the module `DPLean.Noise.ClassicalGaussianRange`.
* The general joint bound `2√2/σ`: FOLLOWS EASILY from the Gaussian mechanism and the norm bounds of the two factors. The sign coupling
  gives the smaller parameter `2/σ`. The audit report has no separate prior-art verdict for it.
* The violations of the rank-one pair after the normalization: NOT FOUND. We did not find an earlier public calculation of them.
* FedLoVA, arXiv 2611.10248 version 1, Appendix A.6, cites the paper in a comparison at equal communication budgets. This is not a complete
  list of the works that cite the paper.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace DPLean

/-! ### Part A: the mechanism -/

namespace PowerDP

/-- A real `r × d` matrix as a list of `r` vectors of length `d`. The norm is the Frobenius norm. -/
abbrev Rows (r d : ℕ) := PiLp 2 fun _ : Fin r => EuclideanSpace ℝ (Fin d)

/-- The Frobenius norm of a matrix. -/
noncomputable def frob {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ := √(∑ i, ∑ j, W i j ^ 2)

/-- The left factor `W Qᵀ`, stored as the list of its `r` columns. `Q` has `r` rows. -/
noncomputable def leftFactor {r m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (Q : Rows r n) : Rows r m :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Matrix.mulVec W (Q i).ofLp)

/-- The right factor `Pᵀ W`, stored as the list of its `r` rows. `P` is stored as the list of its `r` columns. -/
noncomputable def rightFactor {r m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (P : Rows r m) : Rows r n :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Matrix.vecMul (P i).ofLp W)

/-- An orthonormalization rule for `r` vectors, in each dimension. -/
abbrev OrthRule (r : ℕ) := ∀ d : ℕ, Rows r d → Rows r d

/-- The two properties that the privacy proof uses: the rule is measurable, and its output satisfies the inequality of Bessel. The second
property gives the norm bounds of the factors. Measurability alone is not sufficient. An orthonormal list satisfies it, and also an
orthonormal list with some vectors replaced by `0` (a rank-deficient input). -/
structure IsOrthRule {r : ℕ} (O : OrthRule r) : Prop where
  /-- The rule is a measurable map. -/
  measurable : ∀ d, Measurable (O d)
  /-- The inequality of Bessel for the output. -/
  bessel : ∀ d (A : Rows r d) (x : EuclideanSpace ℝ (Fin d)), ∑ i, ⟪O d A i, x⟫ ^ 2 ≤ ‖x‖ ^ 2

/-- Gram–Schmidt with normalization (`InnerProductSpace.gramSchmidtNormed` of Mathlib). -/
noncomputable def gramSchmidtRule (r : ℕ) : OrthRule r :=
  fun _ A => WithLp.toLp 2 (InnerProductSpace.gramSchmidtNormed ℝ fun i => A i)

/-- One power iteration: `P ← orth (W Qᵀ)`, then `Q ← orth (Pᵀ W)`. The value is the pair `(P, Q)`. -/
noncomputable def powerStep {r m n : ℕ} (O : OrthRule r) (W : Matrix (Fin m) (Fin n) ℝ) (Q : Rows r n) : Rows r m × Rows r n :=
  (O m (leftFactor W Q), O n (rightFactor W (O m (leftFactor W Q))))

/-- The pair `(P, Q)` after `k + 1` power iterations from the start `Q`. -/
noncomputable def powerIter {r m n : ℕ} (O : OrthRule r) (W : Matrix (Fin m) (Fin n) ℝ) : ℕ → Rows r n → Rows r m × Rows r n
  | 0, Q => powerStep O W Q
  | k + 1, Q => powerStep O W (powerIter O W k Q).2

/-- The two factors without noise after `k + 1` power iterations: `(W Qᵀ, Pᵀ W)`. -/
noncomputable def factors {r m n : ℕ} (O : OrthRule r) (k : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) (Q : Rows r n) : Rows r m × Rows r n :=
  (leftFactor W (powerIter O W k Q).2, rightFactor W (powerIter O W k Q).1)

/-- The noise: two independent matrices with independent entries `N(0, s²)`. -/
noncomputable def noise (r m n : ℕ) (s : ℝ) : Measure (Rows r m × Rows r n) :=
  (isoGaussian (Rows r m) s).prod (isoGaussian (Rows r n) s)

/-- PowerDP before the last orthonormalization: the pair `(W Qᵀ + noise, Pᵀ W + noise)`. The start `Q` has independent standard
normal entries, and it is not released. -/
noncomputable def rawPowerDP {r m n : ℕ} (O : OrthRule r) (k : ℕ) (C σ : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    Measure (Rows r m × Rows r n) :=
  ((stdGaussian (Rows r n)).prod (noise r m n (σ * C))).map fun ω => factors O k W ω.1 + ω.2

/-- **PowerDP** (Algorithm 2) with `k + 1` power iterations, the input bound `C` and the noise multiplier `σ`. The output is the
noisy left factor and the orthonormalized noisy right factor. -/
noncomputable def powerDP {r m n : ℕ} (O : OrthRule r) (k : ℕ) (C σ : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    Measure (Rows r m × Rows r n) :=
  (rawPowerDP O k C σ W).map fun x => (x.1, O n x.2)

/-- The adjacency relation for the input matrix in this file: both matrices satisfy the norm bound. This is our interpretation. Theorem 5.2
of the paper gives no relation between two input matrices. -/
def BoundedPair {m n : ℕ} (C : ℝ) (W W' : Matrix (Fin m) (Fin n) ℝ) : Prop := frob W ≤ C ∧ frob W' ≤ C

end PowerDP

open PowerDP

/-! ### Part B: measurability, norms and signs -/

variable {r m n : ℕ}

private lemma measurable_pdp_left (W : Matrix (Fin m) (Fin n) ℝ) : Measurable (leftFactor (r := r) W) := by
  unfold leftFactor Matrix.mulVec dotProduct
  fun_prop

private lemma measurable_pdp_right (W : Matrix (Fin m) (Fin n) ℝ) : Measurable (rightFactor (r := r) W) := by
  unfold rightFactor Matrix.vecMul dotProduct
  fun_prop

private lemma measurable_powerIter {O : OrthRule r} (hO : IsOrthRule O) (W : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Measurable (powerIter O W k) := by
  have hP : Measurable fun Q : Rows r n => O m (leftFactor W Q) := (hO.measurable m).comp (measurable_pdp_left W)
  have hs : Measurable (powerStep O W) :=
    hP.prodMk ((hO.measurable n).comp ((measurable_pdp_right W).comp hP))
  induction k with
  | zero => exact hs
  | succ k ih => exact hs.comp (measurable_snd.comp ih)

private lemma measurable_factors {O : OrthRule r} (hO : IsOrthRule O) (W : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Measurable (factors O k W) :=
  ((measurable_pdp_left W).comp (measurable_snd.comp (measurable_powerIter hO W k))).prodMk
    ((measurable_pdp_right W).comp (measurable_fst.comp (measurable_powerIter hO W k)))

private lemma frob_sq (W : Matrix (Fin m) (Fin n) ℝ) : frob W ^ 2 = ∑ i, ∑ j, W i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma frob_nonneg (W : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frob W := Real.sqrt_nonneg _

/-- The projection of a matrix does not increase the Frobenius norm (Lemma 5.1 of the paper), for the left factor and a rule with
`IsOrthRule`. -/
theorem PowerDP.norm_leftFactor_le {O : OrthRule r} (hO : IsOrthRule O) (W : Matrix (Fin m) (Fin n) ℝ) (A : Rows r n) :
    ‖leftFactor W (O n A)‖ ≤ frob W := by
  refine le_of_sq_le_sq ?_ (frob_nonneg W)
  rw [frob_sq, PiLp.norm_sq_eq_of_L2]
  have e : ∀ i, ‖(leftFactor W (O n A)) i‖ ^ 2 = ∑ a, ⟪O n A i, WithLp.toLp 2 (W a)⟫ ^ 2 := fun i => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp [leftFactor, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => (hO.bessel n A _).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The projection of a matrix does not increase the Frobenius norm (Lemma 5.1 of the paper), for the right factor and a rule
with `IsOrthRule`. -/
theorem PowerDP.norm_rightFactor_le {O : OrthRule r} (hO : IsOrthRule O) (W : Matrix (Fin m) (Fin n) ℝ) (A : Rows r m) :
    ‖rightFactor W (O m A)‖ ≤ frob W := by
  refine le_of_sq_le_sq ?_ (frob_nonneg W)
  rw [frob_sq, PiLp.norm_sq_eq_of_L2, Finset.sum_comm]
  have e : ∀ i, ‖(rightFactor W (O m A)) i‖ ^ 2 = ∑ b, ⟪O m A i, WithLp.toLp 2 fun a => W a b⟫ ^ 2 := fun i => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    simp [rightFactor, Matrix.vecMul, dotProduct, PiLp.inner_apply, mul_comm]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => (hO.bessel m A _).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma factors_norm {O : OrthRule r} (hO : IsOrthRule O) (W : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (Q : Rows r n) :
    ‖(factors O k W Q).1‖ ≤ frob W ∧ ‖(factors O k W Q).2‖ ≤ frob W := by
  cases k with
  | zero => exact ⟨norm_leftFactor_le hO W _, norm_rightFactor_le hO W _⟩
  | succ k => exact ⟨norm_leftFactor_le hO W _, norm_rightFactor_le hO W _⟩

private lemma left_neg (W : Matrix (Fin m) (Fin n) ℝ) (Q : Rows r n) : leftFactor W (-Q) = -leftFactor W Q := by
  ext i a; simp [leftFactor, Matrix.mulVec, dotProduct]

private lemma right_neg (W : Matrix (Fin m) (Fin n) ℝ) (P : Rows r m) : rightFactor W (-P) = -rightFactor W P := by
  ext i a; simp [rightFactor, Matrix.vecMul, dotProduct]

/-- For an odd rule, the negation of the start negates both factors. -/
private lemma factors_neg {O : OrthRule r} (hodd : ∀ d A, O d (-A) = -O d A) (W : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (Q : Rows r n) :
    factors O k W (-Q) = -factors O k W Q := by
  have hs : ∀ Q : Rows r n, powerStep O W (-Q) = -powerStep O W Q := fun Q => by
    simp only [powerStep, left_neg, hodd, right_neg, Prod.neg_mk]
  have hi : powerIter O W k (-Q) = -powerIter O W k Q := by
    induction k with
    | zero => exact hs Q
    | succ k ih => simp only [powerIter, ih, Prod.snd_neg, hs]
  simp only [factors, hi, Prod.snd_neg, Prod.fst_neg, left_neg, right_neg, Prod.neg_mk]

/-- Gram–Schmidt satisfies the hypotheses of the privacy theorems. -/
theorem PowerDP.gramSchmidtRule_isOrthRule (r : ℕ) : IsOrthRule (gramSchmidtRule r) := by
  refine ⟨fun d => ?_, fun d A x => ?_⟩
  · have h : ∀ i : Fin r, Measurable fun A : Rows r d => InnerProductSpace.gramSchmidt ℝ (fun i => A i) i := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        simp_rw [InnerProductSpace.gramSchmidt_def ℝ _ i, Submodule.starProjection_singleton]
        refine Measurable.sub (by fun_prop) (Finset.measurable_fun_sum _ fun j hj => ?_)
        have := ih j (Finset.mem_Iio.1 hj)
        simp only [RCLike.ofReal_real_eq_id, id]
        fun_prop
    unfold gramSchmidtRule InnerProductSpace.gramSchmidtNormed
    simp only [RCLike.ofReal_real_eq_id, id]
    fun_prop
  · classical
    set v : Fin r → EuclideanSpace ℝ (Fin d) := InnerProductSpace.gramSchmidtNormed ℝ fun i => A i with hv
    have h := (InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) fun i => A i).sum_inner_products_le (s := Finset.univ) (x := x)
    simp only [Real.norm_eq_abs, sq_abs] at h
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => v i ≠ 0), ⟪v i, x⟫ ^ 2 = ∑ i, ⟪v i, x⟫ ^ 2 := by
      refine Finset.sum_filter_of_ne fun i _ hi h0 => hi ?_
      rw [h0, inner_zero_left]; norm_num
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => v i ≠ 0), ⟪v i, x⟫ ^ 2 = ∑ i : {i | v i ≠ 0}, ⟪v i, x⟫ ^ 2 :=
      Finset.sum_subtype _ (fun i => by simp) fun i => ⟪v i, x⟫ ^ 2
    change ∑ i, ⟪v i, x⟫ ^ 2 ≤ _
    rw [← h1, h2]
    exact h

/-- Gram–Schmidt is odd. -/
theorem PowerDP.gramSchmidtRule_neg (r d : ℕ) (A : Rows r d) : gramSchmidtRule r d (-A) = -gramSchmidtRule r d A := by
  have h : ∀ i : Fin r, InnerProductSpace.gramSchmidt ℝ (fun i => -A i) i = -InnerProductSpace.gramSchmidt ℝ (fun i => A i) i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [InnerProductSpace.gramSchmidt_def ℝ _ i, InnerProductSpace.gramSchmidt_def ℝ (fun i => A i) i, neg_sub', ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_Iio.1 hj), Submodule.starProjection_singleton, Submodule.starProjection_singleton]
      simp
  ext i a
  simp [gramSchmidtRule, InnerProductSpace.gramSchmidtNormed, h]

/-! ### Part C: the repaired calibration -/

private lemma pdp_noise_indist {s : ℝ} (hs : 0 < s) {f g : Rows r m × Rows r n} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ‖f.1 - g.1‖ ^ 2 + ‖f.2 - g.2‖ ^ 2 ≤ Δ ^ 2) :
    Indist (Curve.gdp (Δ / s)) ((noise r m n s).map fun z => f + z) ((noise r m n s).map fun z => g + z) := by
  have e : ∀ f : Rows r m × Rows r n, (noise r m n s).map (fun z => f + z)
      = ((isoGaussian (Rows r m) s).map fun z => f.1 + z) ⊗ₘ Kernel.const _ ((isoGaussian (Rows r n) s).map fun z => f.2 + z) := fun f => by
    rw [Measure.compProd_const, noise, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    rfl
  have h1 := (ShiftNoise.ofGDP (isoGaussian (Rows r m) s) s hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le (x := f.1) (y := g.1) le_rfl
  have h2 := (ShiftNoise.ofGDP (isoGaussian (Rows r n) s) s hs (isoGaussian_isGDPNoise hs)).indist_of_dist_le (x := f.2) (y := g.2) le_rfl
  have h3 := (gdp_composes (dist f.1 g.1 / s) (dist f.2 g.2 / s)).comp
    ((isoGaussian (Rows r m) s).map fun z => f.1 + z) ((isoGaussian (Rows r m) s).map fun z => g.1 + z)
    (Kernel.const _ ((isoGaussian (Rows r n) s).map fun z => f.2 + z))
    (Kernel.const _ ((isoGaussian (Rows r n) s).map fun z => g.2 + z)) h1 fun _ => h2
  rw [e, e]
  refine h3.mono (Curve.gdp_mono ?_)
  rw [Real.sqrt_le_left (by positivity), div_pow, div_pow, div_pow, ← add_div, dist_eq_norm, dist_eq_norm]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- A guarantee for each value of the common hidden randomness gives the guarantee for the mixture. -/
private lemma pdp_mixture {Ω₀ : Type} [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {s μ : ℝ} (hμ : 0 ≤ μ)
    {f g : Ω₀ → Rows r m × Rows r n} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ ω, Indist (Curve.gdp μ) ((noise r m n s).map fun z => f ω + z) ((noise r m n s).map fun z => g ω + z)) :
    Indist (Curve.gdp μ) ((ν.prod (noise r m n s)).map fun p => f p.1 + p.2) ((ν.prod (noise r m n s)).map fun p => g p.1 + p.2) := by
  have hN : IsProbabilityMeasure (noise r m n s) := by unfold noise; infer_instance
  have e : ∀ {f : Ω₀ → Rows r m × Rows r n}, Measurable f → ∀ {S}, MeasurableSet S →
      ((ν.prod (noise r m n s)).map fun p => f p.1 + p.2) S = ∫⁻ ω, ((noise r m n s).map fun z => f ω + z) S ∂ν := by
    intro f hf S hS
    have hm : Measurable fun p : Ω₀ × (Rows r m × Rows r n) => f p.1 + p.2 := by fun_prop
    rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
    refine lintegral_congr fun ω => ?_
    rw [Measure.map_apply (by fun_prop) hS]; rfl
  intro S hS
  have hgm : Measurable fun ω => ((noise r m n s).map fun z => f ω + z) S := by
    have hm : Measurable fun p : Ω₀ × (Rows r m × Rows r n) => f p.1 + p.2 := by fun_prop
    have h1 : (fun ω => ((noise r m n s).map fun z => f ω + z) S)
        = fun ω => noise r m n s (Prod.mk ω ⁻¹' ((fun p : Ω₀ × (Rows r m × Rows r n) => f p.1 + p.2) ⁻¹' S)) := by
      funext ω
      rw [Measure.map_apply (by fun_prop) hS]; rfl
    rw [h1]
    exact measurable_measure_prodMk_left (hm hS)
  rw [e hf hS, e hg hS]
  have h0 : Indist (Curve.gdp 0) ν ν := by rw [Curve.gdp_zero]; exact Indist.refl ν
  have h1 := lintegral_gdp_le h0 μ hgm fun ω => by
    have : IsProbabilityMeasure ((noise r m n s).map fun z => f ω + z) := inferInstance
    exact prob_le_one
  rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hμ] at h1
  exact (lintegral_mono fun ω => h ω hS).trans h1

private lemma pdp_post {O : OrthRule r} (hO : IsOrthRule O) {k : ℕ} {C σ : ℝ} {W W' : Matrix (Fin m) (Fin n) ℝ} {c : Curve}
    (h : Indist c (rawPowerDP O k C σ W) (rawPowerDP O k C σ W')) : Indist c (powerDP O k C σ W) (powerDP O k C σ W') :=
  h.map (measurable_fst.prodMk ((hO.measurable n).comp measurable_snd))

/-- **The repair for each rule with `IsOrthRule`.** The raw output of PowerDP is `(2√2/σ)`-GDP for each pair of inputs with the norm bound
`C`. Each factor moves by at most `2 C`, and there are two factors. -/
theorem PowerDP.rawPowerDP_gdp {O : OrthRule r} (hO : IsOrthRule O) (k : ℕ) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) :
    DP (BoundedPair (m := m) (n := n) C) (Curve.gdp (2 * √2 / σ)) (rawPowerDP O k C σ) := by
  rintro W W' ⟨hW, hW'⟩
  refine pdp_mixture (by positivity) (measurable_factors hO W k) (measurable_factors hO W' k) fun Q => ?_
  have h := pdp_noise_indist (s := σ * C) (by positivity) (f := factors O k W Q) (g := factors O k W' Q)
    (Δ := 2 * √2 * C) (by positivity) ?_
  · rwa [mul_div_mul_right _ _ hC.ne'] at h
  · obtain ⟨a1, a2⟩ := factors_norm hO W k Q
    obtain ⟨b1, b2⟩ := factors_norm hO W' k Q
    have c1 : ‖(factors O k W Q).1 - (factors O k W' Q).1‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
    have c2 : ‖(factors O k W Q).2 - (factors O k W' Q).2‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have d1 := pow_le_pow_left₀ (norm_nonneg _) c1 2
    have d2 := pow_le_pow_left₀ (norm_nonneg _) c2 2
    calc _ ≤ (2 * C) ^ 2 + (2 * C) ^ 2 := add_le_add d1 d2
      _ = _ := by linear_combination (-(4 * C ^ 2)) * h2

/-- The repair for the released output of PowerDP, for each rule with `IsOrthRule`. -/
theorem PowerDP.powerDP_gdp {O : OrthRule r} (hO : IsOrthRule O) (k : ℕ) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) :
    DP (BoundedPair (m := m) (n := n) C) (Curve.gdp (2 * √2 / σ)) (powerDP O k C σ) :=
  fun _ _ h => pdp_post hO (rawPowerDP_gdp hO k hC hσ h)

/-- **The repaired calibration.** For each rule with `IsOrthRule`, PowerDP is `(ε, δ)`-DP for each `ε ≥ 0` when `δ(ε; 2√2/σ) ≤ δ`, where
`δ(ε; μ)` is the exact Gaussian profile `deltaGauss`. -/
theorem PowerDP.powerDP_repair {O : OrthRule r} (hO : IsOrthRule O) (k : ℕ) {C σ ε : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hε : 0 ≤ ε)
    {δ : ℝ≥0∞} (hδ : deltaGauss ε (2 * √2 / σ) ≤ δ) :
    DP (BoundedPair (m := m) (n := n) C) (Curve.approx ε δ) (powerDP O k C σ) :=
  DP.mono (DP.approx_of_gdp (by positivity) hε (powerDP_gdp hO k hC hσ)) (Curve.approx_mono le_rfl hδ)

/-- The standard Gaussian law is invariant under a reflection that depends on an even event. -/
private lemma pdp_flip {A : Set (Rows r n)} (hA : MeasurableSet A) (heven : ∀ Q, -Q ∈ A ↔ Q ∈ A) [DecidablePred (· ∈ A)] :
    MeasurePreserving (fun Q => if Q ∈ A then Q else -Q) (stdGaussian (Rows r n)) (stdGaussian (Rows r n)) := by
  have hneg : (stdGaussian (Rows r n)).map (fun Q => -Q) = stdGaussian (Rows r n) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Rows r n))
  have hm : Measurable fun Q : Rows r n => if Q ∈ A then Q else -Q := Measurable.ite hA measurable_id measurable_neg
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  have e : (fun Q : Rows r n => if Q ∈ A then Q else -Q) ⁻¹' S = (S ∩ A) ∪ ((fun Q => -Q) ⁻¹' (S ∩ Aᶜ)) := by
    ext Q
    by_cases hQ : Q ∈ A
    · simp [hQ, heven]
    · simp [hQ, heven]
  have hd : Disjoint (S ∩ A) ((fun Q => -Q) ⁻¹' (S ∩ Aᶜ)) := by
    rw [Set.disjoint_left]
    rintro Q ⟨_, h1⟩ ⟨_, h2⟩
    exact h2 ((heven Q).2 h1)
  rw [e, measure_union hd (measurable_neg (hS.inter hA.compl)), ← Measure.map_apply measurable_neg (hS.inter hA.compl), hneg,
    ← Set.sdiff_eq, measure_inter_add_sdiff S hA]

/-- **The sharper bound for an odd rule.** If the rule has `IsOrthRule` and satisfies `O (-A) = -O A` (Gram–Schmidt does), then the raw
output of PowerDP is `(2/σ)`-GDP. The Gaussian start hides a common sign of the two factors, and for one of the two signs the distance of
the two factor pairs is at most `2 C`. -/
theorem PowerDP.rawPowerDP_gdp_of_odd {O : OrthRule r} (hO : IsOrthRule O) (hodd : ∀ d A, O d (-A) = -O d A) (k : ℕ) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) : DP (BoundedPair (m := m) (n := n) C) (Curve.gdp (2 / σ)) (rawPowerDP O k C σ) := by
  classical
  rintro W W' ⟨hW, hW'⟩
  set f := factors O k W with hf
  set g := factors O k W' with hg
  have hfm : Measurable f := measurable_factors hO W k
  have hgm : Measurable g := measurable_factors hO W' k
  set A : Set (Rows r n) := {Q | 0 ≤ ⟪(f Q).1, (g Q).1⟫ + ⟪(f Q).2, (g Q).2⟫} with hAdef
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have heven : ∀ Q, -Q ∈ A ↔ Q ∈ A := fun Q => by
    simp only [hAdef, mem_ofPred_eq, hf, hg, factors_neg hodd, Prod.fst_neg, Prod.snd_neg, inner_neg_neg]
  have hT := pdp_flip hA heven
  set T : Rows r n → Rows r n := fun Q => if Q ∈ A then Q else -Q with hTdef
  have hN : IsProbabilityMeasure (noise r m n (σ * C)) := by unfold noise; infer_instance
  have e : rawPowerDP O k C σ W' = ((stdGaussian (Rows r n)).prod (noise r m n (σ * C))).map fun p => g (T p.1) + p.2 := by
    have h1 : ((stdGaussian (Rows r n)).prod (noise r m n (σ * C))).map (Prod.map T id)
        = (stdGaussian (Rows r n)).prod (noise r m n (σ * C)) :=
      (hT.prod (MeasurePreserving.id _)).map_eq
    have hTm : Measurable T := hT.measurable
    have h2 : Measurable fun ω : Rows r n × (Rows r m × Rows r n) => g ω.1 + ω.2 := by fun_prop
    rw [rawPowerDP]
    conv_lhs => rw [← h1]
    rw [Measure.map_map h2 (hTm.prodMap measurable_id)]
    rfl
  change Indist _ _ _
  rw [e]
  refine pdp_mixture (by positivity) hfm (hgm.comp hT.measurable) fun Q => ?_
  have h := pdp_noise_indist (s := σ * C) (by positivity) (f := f Q) (g := g (T Q)) (Δ := 2 * C) (by positivity) ?_
  · rwa [mul_div_mul_right _ _ hC.ne'] at h
  · obtain ⟨a1, a2⟩ := factors_norm hO W k Q
    obtain ⟨b1, b2⟩ := factors_norm hO W' k Q
    have a1' := pow_le_pow_left₀ (norm_nonneg _) (a1.trans hW) 2
    have a2' := pow_le_pow_left₀ (norm_nonneg _) (a2.trans hW) 2
    have b1' := pow_le_pow_left₀ (norm_nonneg _) (b1.trans hW') 2
    have b2' := pow_le_pow_left₀ (norm_nonneg _) (b2.trans hW') 2
    by_cases hQ : Q ∈ A
    · have hq : 0 ≤ ⟪(f Q).1, (g Q).1⟫ + ⟪(f Q).2, (g Q).2⟫ := hQ
      have : T Q = Q := ite_eq_left hQ
      rw [this, norm_sub_sq_real, norm_sub_sq_real]
      nlinarith
    · have hq : ⟪(f Q).1, (g Q).1⟫ + ⟪(f Q).2, (g Q).2⟫ < 0 := not_le.1 hQ
      have : g (T Q) = -g Q := by rw [show T Q = -Q from ite_eq_right hQ, hg, factors_neg hodd]
      rw [this, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add, sub_neg_eq_add, norm_add_sq_real, norm_add_sq_real]
      nlinarith

/-- The sharper bound for the released output, for an odd rule with `IsOrthRule`. -/
theorem PowerDP.powerDP_gdp_of_odd {O : OrthRule r} (hO : IsOrthRule O) (hodd : ∀ d A, O d (-A) = -O d A) (k : ℕ) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 < σ) : DP (BoundedPair (m := m) (n := n) C) (Curve.gdp (2 / σ)) (powerDP O k C σ) :=
  fun _ _ h => pdp_post hO (rawPowerDP_gdp_of_odd hO hodd k hC hσ h)

/-- **The repaired calibration for Gram–Schmidt.** PowerDP with Gram–Schmidt is `(ε, δ)`-DP for each `ε ≥ 0` when
`δ(ε; 2/σ) ≤ δ`. -/
theorem PowerDP.powerDP_repair_gramSchmidt (r k : ℕ) {C σ ε : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (hδ : deltaGauss ε (2 / σ) ≤ δ) :
    DP (BoundedPair (m := m) (n := n) C) (Curve.approx ε δ) (powerDP (gramSchmidtRule r) k C σ) :=
  DP.mono (DP.approx_of_gdp (by positivity) hε
    (powerDP_gdp_of_odd (gramSchmidtRule_isOrthRule r) (gramSchmidtRule_neg r) k hC hσ)) (Curve.approx_mono le_rfl hδ)

/-! ### Part D: the direction and the length of a Gaussian vector -/

/-- The Euclidean space `ℝⁿ`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The product of `n` standard normal laws has the density `∏ φ(xᵢ)`. -/
private lemma pdp_pi_density (n : ℕ) : (Measure.pi fun _ : Fin n => gaussianReal 0 1)
    = (volume : Measure (Fin n → ℝ)).withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hi : ∀ i, Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) := fun i =>
    (integrable_gaussianPDFReal 0 1).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun _ x => gaussianPDFReal 0 1 x),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]

/-- The radial density of the standard Gaussian vector in dimension `n`. -/
private noncomputable def pdpRad (n : ℕ) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-r ^ 2 / 2))

private lemma measurable_pdpRad (n : ℕ) : Measurable (pdpRad n) := by unfold pdpRad; fun_prop

/-- The standard Gaussian vector has a density that depends on the norm only. -/
private lemma pdp_std_density (n : ℕ) : stdGaussian ((𝔼 n))
    = volume.withDensity fun x => pdpRad n ‖x‖ := by
  rw [← map_pi_eq_stdGaussian, pdp_pi_density]
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS, withDensity_apply _ (by measurability), withDensity_apply _ hS,
    ← (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage hS (by unfold pdpRad; fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [pdpRad]
  congr 1
  simp only [gaussianPDFReal]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  simp only [sub_zero, NNReal.coe_one, mul_one, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The law of the length of a standard Gaussian vector, as a measure on `(0, ∞)`. The constant is in the measure of the sphere. -/
private noncomputable def pdpRadial (n : ℕ) : Measure (Ioi (0 : ℝ)) :=
  (Measure.volumeIoiPow (n - 1)).withDensity fun r => pdpRad n r

private instance (n : ℕ) : SFinite (pdpRadial n) := by unfold pdpRadial; infer_instance

/-- Polar coordinates for the standard Gaussian vector: the direction and the length have a product law. -/
private lemma pdp_polar {n : ℕ} (hn : 0 < n) {f : (𝔼 n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(stdGaussian ((𝔼 n)))
      = ∫⁻ v, ∫⁻ r, f ((r : ℝ) • (v : (𝔼 n))) ∂(pdpRadial n)
          ∂((volume : Measure ((𝔼 n))).toSphere) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt : Nontrivial (𝔼 n) := inferInstance
  have hrm : Measurable fun x : 𝔼 n => pdpRad n ‖x‖ := (measurable_pdpRad n).comp measurable_norm
  have hcm : Measurable fun p : Metric.sphere (0 : 𝔼 n) 1 × Ioi (0 : ℝ) => (p.2 : ℝ) • (p.1 : 𝔼 n) := by fun_prop
  have hdim : Module.finrank ℝ (𝔼 n) = n := by simp
  have hG : Measurable fun p : Metric.sphere (0 : 𝔼 n) 1 × Ioi (0 : ℝ) => pdpRad n (p.2 : ℝ) * f ((p.2 : ℝ) • (p.1 : 𝔼 n)) :=
    ((measurable_pdpRad n).comp (measurable_subtype_coe.comp measurable_snd)).mul (hf.comp hcm)
  rw [pdp_std_density, lintegral_withDensity_eq_lintegral_mul _ hrm hf]
  change ∫⁻ x : 𝔼 n, pdpRad n ‖x‖ * f x = _
  calc ∫⁻ x : 𝔼 n, pdpRad n ‖x‖ * f x
      = ∫⁻ x in ({0}ᶜ : Set (𝔼 n)), pdpRad n ‖x‖ * f x := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set (𝔼 n)), pdpRad n ‖(x : 𝔼 n)‖ * f x ∂(Measure.comap Subtype.val volume) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : 𝔼 n => pdpRad n ‖x‖ * f x)).symm
    _ = ∫⁻ p, pdpRad n (p.2 : ℝ) * f ((p.2 : ℝ) • (p.1 : 𝔼 n))
          ∂((volume : Measure (𝔼 n)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (𝔼 n) - 1))) := by
        rw [← ((volume : Measure (𝔼 n)).measurePreserving_homeomorphUnitSphereProd).lintegral_comp hG]
        refine lintegral_congr fun x => ?_
        have hx : ‖(x : 𝔼 n)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
        rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
    _ = _ := by
        rw [hdim, lintegral_prod _ hG.aemeasurable]
        refine lintegral_congr fun v => ?_
        have h1 : Measurable fun r : Ioi (0 : ℝ) => pdpRad n r := (measurable_pdpRad n).comp measurable_subtype_coe
        rw [pdpRadial, lintegral_withDensity_eq_lintegral_mul _ h1 (by fun_prop)]
        rfl

/-- **The two lengths can be exchanged.** For two independent standard Gaussian vectors `x, y`, the pair
`(‖y‖ x / ‖x‖, ‖x‖ y / ‖y‖)` has the same law as `(x, y)`. -/
private lemma pdp_swap {n : ℕ} (hn : 0 < n) {f : (𝔼 n) → (𝔼 n) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, ∫⁻ y, f ((‖y‖ / ‖x‖) • x) ((‖x‖ / ‖y‖) • y) ∂(stdGaussian ((𝔼 n)))
        ∂(stdGaussian ((𝔼 n)))
      = ∫⁻ x, ∫⁻ y, f x y ∂(stdGaussian ((𝔼 n))) ∂(stdGaussian ((𝔼 n))) := by
  set ς := (volume : Measure (𝔼 n)).toSphere
  set ρ := pdpRadial n
  -- both sides are integrals over `(v, r, v', r')`
  have key : ∀ g : (𝔼 n) → (𝔼 n) → ℝ≥0∞, Measurable (Function.uncurry g) →
      ∫⁻ x, ∫⁻ y, g x y ∂(stdGaussian (𝔼 n)) ∂(stdGaussian (𝔼 n))
        = ∫⁻ v : Metric.sphere (0 : 𝔼 n) 1, ∫⁻ v' : Metric.sphere (0 : 𝔼 n) 1, ∫⁻ r : Ioi (0 : ℝ), ∫⁻ r' : Ioi (0 : ℝ),
            g ((r : ℝ) • (v : 𝔼 n)) ((r' : ℝ) • (v' : 𝔼 n)) ∂ρ ∂ρ ∂ς ∂ς := by
    intro g hg
    have hg' : ∀ x, Measurable (g x) := fun x => hg.comp measurable_prodMk_left
    have hgm : Measurable fun x => ∫⁻ y, g x y ∂(stdGaussian (𝔼 n)) := hg.lintegral_prod_right'
    rw [pdp_polar hn hgm]
    refine lintegral_congr fun v => ?_
    calc ∫⁻ r, ∫⁻ y, g ((r : ℝ) • (v : 𝔼 n)) y ∂(stdGaussian (𝔼 n)) ∂ρ
        = ∫⁻ r, ∫⁻ v', ∫⁻ r', g ((r : ℝ) • (v : 𝔼 n)) ((r' : ℝ) • (v' : 𝔼 n)) ∂ρ ∂ς ∂ρ :=
          lintegral_congr fun r => pdp_polar hn (hg' _)
      _ = _ := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          have : Measurable fun q : (Ioi (0 : ℝ) × Metric.sphere (0 : 𝔼 n) 1) × Ioi (0 : ℝ) =>
              Function.uncurry g (((q.1.1 : ℝ) • (v : 𝔼 n)), ((q.2 : ℝ) • (q.1.2 : 𝔼 n))) := hg.comp (by fun_prop)
          exact this.lintegral_prod_right'
  have hfm : Measurable (Function.uncurry fun x y : 𝔼 n => f ((‖y‖ / ‖x‖) • x) ((‖x‖ / ‖y‖) • y)) := by
    have h : Measurable fun p : (𝔼 n) × (𝔼 n) => (((‖p.2‖ / ‖p.1‖) • p.1, (‖p.1‖ / ‖p.2‖) • p.2) : (𝔼 n) × (𝔼 n)) := by fun_prop
    exact hf.comp h
  rw [key _ hfm, key _ hf]
  refine lintegral_congr fun v => lintegral_congr fun v' => ?_
  have hv : ‖(v : 𝔼 n)‖ = 1 := by simp
  have hv' : ‖(v' : 𝔼 n)‖ = 1 := by simp
  have e : ∀ r r' : Ioi (0 : ℝ), f ((‖(r' : ℝ) • (v' : 𝔼 n)‖ / ‖(r : ℝ) • (v : 𝔼 n)‖) • (r : ℝ) • (v : 𝔼 n))
      ((‖(r : ℝ) • (v : 𝔼 n)‖ / ‖(r' : ℝ) • (v' : 𝔼 n)‖) • (r' : ℝ) • (v' : 𝔼 n)) = f ((r' : ℝ) • (v : 𝔼 n)) ((r : ℝ) • (v' : 𝔼 n)) := by
    intro r r'
    have hr : (0 : ℝ) < r := r.2
    have hr' : (0 : ℝ) < r' := r'.2
    rw [norm_smul, norm_smul, hv, hv', Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le, smul_smul, smul_smul]
    congr 2 <;> field_simp
  simp_rw [e]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact hf.comp (g := Function.uncurry f) (f := fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => (((p.2 : ℝ) • (v : 𝔼 n)), ((p.1 : ℝ) • (v' : 𝔼 n))))
    (by fun_prop)

/-! ### Part E: moments of the squared length and a lower bound of an exponential integral -/

private lemma pdp_pow_integrable (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞) (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).1 (h.congr (ae_of_all _ fun x => ?_))
  simp

private lemma pdp_m2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

/-- The fourth moment of the standard normal law is `3` (integration by parts). -/
private lemma pdp_m4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hdens : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) = ∫ x, phi x * x ^ k := fun k => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl
  have hint : ∀ k : ℕ, Integrable (fun x => phi x * x ^ k) := fun k => by
    have h := pdp_pow_integrable k
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [toReal_gaussianPDF]
    rw [mul_comm]; rfl
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := fun x => by simpa using hasDerivAt_pow 3 x
  have hv : ∀ x : ℝ, HasDerivAt (fun x => -phi x) (x * phi x) x := fun x =>
    (hasDerivAt_phi x).neg.congr_deriv (by ring)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x ^ 3) (v := fun x => -phi x)
    (fun x _ => hu x) (fun x _ => hv x) ((hint 4).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    (((hint 2).const_mul (-3)).congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((hint 3).neg.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
  have e1 : ∫ x : ℝ, x ^ 3 * (x * phi x) = ∫ x, phi x * x ^ 4 := integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x : ℝ, 3 * x ^ 2 * -phi x = -(3 * ∫ x, phi x * x ^ 2) := by
    rw [← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e1, e2, neg_neg, ← hdens, ← hdens, pdp_m2] at h
  linarith

/-- The squared length of a vector. -/
private def pdpSq {N : ℕ} (y : Fin N → ℝ) : ℝ := ∑ i, y i ^ 2

private lemma pdpSq_nonneg {N : ℕ} (y : Fin N → ℝ) : 0 ≤ pdpSq y := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma measurable_pdpSq {N : ℕ} : Measurable (pdpSq (N := N)) := by unfold pdpSq; fun_prop

local notation "γ[" N "]" => Measure.pi fun _ : Fin N => gaussianReal 0 1

private lemma pdp_eval_memLp {N : ℕ} (i : Fin N) : MemLp (fun y : Fin N → ℝ => y i ^ 2) 2 (γ[N]) := by
  have h : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact (pdp_pow_integrable 4).congr (ae_of_all _ fun x => by simp only; ring)
  exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)

private lemma pdp_eval_integral {N : ℕ} (i : Fin N) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (y i) ∂(γ[N]) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := γ[N]) (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
  have e : (γ[N]).map (fun y => y i) = gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).map_eq
  rw [e] at h
  exact h.symm

private lemma pdpSq_memLp (N : ℕ) : MemLp (pdpSq (N := N)) 2 (γ[N]) := by
  have h := memLp_finsetSum (μ := γ[N]) Finset.univ (f := fun i (y : Fin N → ℝ) => y i ^ 2) fun i _ => pdp_eval_memLp i
  exact h

private lemma pdpSq_integral (N : ℕ) : ∫ y, pdpSq y ∂(γ[N]) = N := by
  unfold pdpSq
  rw [integral_finsetSum _ fun i _ => (pdp_eval_memLp i).integrable (by norm_num)]
  simp_rw [fun i : Fin N => pdp_eval_integral i (f := fun x => x ^ 2) (by fun_prop), pdp_m2]
  simp

/-- `E ‖G‖⁴ = N² + 2N` for a standard Gaussian vector in dimension `N`. -/
private lemma pdpSq_integral_sq (N : ℕ) : ∫ y, pdpSq y ^ 2 ∂(γ[N]) = N ^ 2 + 2 * N := by
  have hv : Var[fun y : Fin N → ℝ => ∑ i, y i ^ 2; γ[N]] = ∑ i : Fin N, Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] := by
    have h := variance_sum_pi (μ := fun _ : Fin N => gaussianReal 0 1) (X := fun _ (x : ℝ) => x ^ 2) fun i => by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact (pdp_pow_integrable 4).congr (ae_of_all _ fun x => by simp only; ring)
    convert h using 2
    ext y; simp
  have h1 : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
    rw [variance_eq_sub (by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      exact (pdp_pow_integrable 4).congr (ae_of_all _ fun x => by simp only; ring))]
    simp only [Pi.pow_apply, pdp_m2]
    simp_rw [← pow_mul]
    rw [pdp_m4]; norm_num
  have h2 := variance_eq_sub (pdpSq_memLp N)
  rw [show (pdpSq (N := N)) = fun y => ∑ i, y i ^ 2 from rfl, hv, h1] at h2
  have h3 := pdpSq_integral N
  simp only [Pi.pow_apply] at h2
  unfold pdpSq at h3 ⊢
  rw [h3] at h2
  simp at h2
  linarith

/-- The tangent form of the inequality of Jensen for the exponential function. -/
private lemma pdp_jensen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {u g : Ω → ℝ}
    (hg : Integrable g P) (hgu : ∀ ω, g ω ≤ u ω) {c : ℝ} (hc : c ≤ ∫ ω, g ω ∂P) :
    ENNReal.ofReal (Real.exp c) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (u ω)) ∂P := by
  have hi : Integrable (fun ω => Real.exp c * (1 + g ω - c)) P := (((integrable_const 1).add hg).sub (integrable_const c)).const_mul _
  have h1 : Real.exp c ≤ ∫ ω, Real.exp c * (1 + g ω - c) ∂P := by
    have h1g : Integrable (fun ω => 1 + g ω) P := (integrable_const 1).add hg
    rw [integral_const_mul, integral_sub h1g (integrable_const c), integral_add (integrable_const 1) hg]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [Real.exp_pos c]
  calc ENNReal.ofReal (Real.exp c) ≤ ENNReal.ofReal (∫ ω, max (Real.exp c * (1 + g ω - c)) 0 ∂P) :=
        ENNReal.ofReal_le_ofReal (h1.trans (integral_mono hi (hi.sup (integrable_const 0)) fun ω => le_max_left _ _))
    _ = ∫⁻ ω, ENNReal.ofReal (max (Real.exp c * (1 + g ω - c)) 0) ∂P :=
        ofReal_integral_eq_lintegral_ofReal (hi.sup (integrable_const 0)) (ae_of_all _ fun ω => le_max_right _ _)
    _ ≤ _ := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (max_le ?_ (Real.exp_pos _).le)
        calc Real.exp c * (1 + g ω - c) ≤ Real.exp c * Real.exp (g ω - c) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (g ω - c)]) (Real.exp_pos _).le
          _ = Real.exp (g ω) := by rw [← Real.exp_add]; ring_nf
          _ ≤ _ := Real.exp_le_exp.2 (hgu ω)

private lemma pdp_cubic {z : ℝ} (hz : 0 ≤ z) : z * (3 - z ^ 2) ≤ 2 := by
  nlinarith [mul_nonneg (sq_nonneg (z - 1)) (by linarith : (0 : ℝ) ≤ z + 2)]

/-- One Jensen step: the length of a Gaussian vector in dimension `N + 1`. -/
private lemma pdp_exp_len {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ENNReal.ofReal (Real.exp (κ * (N / √(N + 1)))) ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (κ * √(pdpSq y))) ∂(γ[N + 1]) := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  set r := √((N : ℝ) + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn
  have hr2 : r ^ 2 = N + 1 := Real.sq_sqrt hn.le
  have i1 : Integrable (pdpSq (N := N + 1)) (γ[N + 1]) := (pdpSq_memLp _).integrable (by norm_num)
  have i2 : Integrable (fun y => pdpSq (N := N + 1) y ^ 2) (γ[N + 1]) := (pdpSq_memLp _).integrable_sq
  have ii : Integrable (fun y => κ * (r / 2 * (3 / r ^ 2 * pdpSq y - 1 / r ^ 4 * pdpSq y ^ 2))) (γ[N + 1]) :=
    (((i1.const_mul _).sub (i2.const_mul _)).const_mul _).const_mul _
  refine pdp_jensen ii (fun y => ?_) (le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left ?_ hκ
    set s := √(pdpSq y) with hs
    have hs2 : pdpSq y = s ^ 2 := (Real.sq_sqrt (pdpSq_nonneg y)).symm
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h := pdp_cubic (div_nonneg hs0 hr0.le)
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [hs2]
    calc r / 2 * (3 / r ^ 2 * s ^ 2 - 1 / r ^ 4 * (s ^ 2) ^ 2) = s * (1 / 2) * (s / r * (3 - (s / r) ^ 2)) := by field_simp
      _ ≤ s * (1 / 2) * 2 := h'
      _ = s := by ring
  · rw [integral_const_mul, integral_const_mul, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      pdpSq_integral, pdpSq_integral_sq]
    push_cast
    have hN : (N : ℝ) = r ^ 2 - 1 := by linarith
    rw [hN]
    field_simp
    ring

/-- The second Jensen step: the inverse length with one fixed coordinate `x`. -/
private lemma pdp_exp_inv {N : ℕ} {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 < x) :
    ENNReal.ofReal (Real.exp (κ * (1 / √(x ^ 2 + N)))) ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (κ * (1 / √(x ^ 2 + pdpSq y)))) ∂(γ[N]) := by
  have ha : (0 : ℝ) < x ^ 2 + N := by positivity
  set r := √(x ^ 2 + N) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ha
  have hr2 : r ^ 2 = x ^ 2 + N := Real.sq_sqrt ha.le
  have i1 : Integrable (pdpSq (N := N)) (γ[N]) := (pdpSq_memLp _).integrable (by norm_num)
  have ii : Integrable (fun y => κ * (1 / (2 * r) * (3 - 1 / r ^ 2 * (x ^ 2 + pdpSq y)))) (γ[N]) :=
    (((integrable_const _).sub (((integrable_const _).add i1).const_mul _)).const_mul _).const_mul _
  refine pdp_jensen ii (fun y => ?_) (le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left ?_ hκ
    have hp : 0 < x ^ 2 + pdpSq y := by have := pdpSq_nonneg y; positivity
    set s := √(x ^ 2 + pdpSq y) with hs
    have hs2 : x ^ 2 + pdpSq y = s ^ 2 := (Real.sq_sqrt hp.le).symm
    have hs0 : 0 < s := Real.sqrt_pos.2 hp
    have h := pdp_cubic (div_nonneg hs0.le hr0.le)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / (2 * s))
    rw [hs2]
    calc 1 / (2 * r) * (3 - 1 / r ^ 2 * s ^ 2) = 1 / (2 * s) * (s / r * (3 - (s / r) ^ 2)) := by field_simp
      _ ≤ 1 / (2 * s) * 2 := h'
      _ = 1 / s := by field_simp
  · have i3 : Integrable (fun y => x ^ 2 + pdpSq (N := N) y) (γ[N]) := (integrable_const _).add i1
    rw [integral_const_mul, integral_const_mul, integral_sub (integrable_const _) (i3.const_mul _),
      integral_const_mul, integral_add (integrable_const _) i1, pdpSq_integral]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hr2]
    field_simp
    ring

/-- **The lower bound of the exponential integral.** -/
private lemma pdp_exp_ratio {N : ℕ} (hN : 0 < N) {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (l * x - l * x * (x ^ 2 + 1) / (2 * N)))
      ≤ ∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (l * (√(pdpSq y') / √(x ^ 2 + pdpSq y) * x))) ∂(γ[N + 1]) ∂(γ[N]) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc ENNReal.ofReal (Real.exp (l * x - l * x * (x ^ 2 + 1) / (2 * N)))
      ≤ ENNReal.ofReal (Real.exp (l * x * (N / √(N + 1)) * (1 / √(x ^ 2 + N)))) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hp : √((N : ℝ) + 1) * √(x ^ 2 + N) ≤ (2 * N + x ^ 2 + 1) / 2 := by
          nlinarith [sq_nonneg (√((N : ℝ) + 1) - √(x ^ 2 + N)), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N + 1),
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + N)]
        have h0 : 0 < √((N : ℝ) + 1) * √(x ^ 2 + N) := by positivity
        have h1 : 1 - (x ^ 2 + 1) / (2 * N) ≤ N / (√((N : ℝ) + 1) * √(x ^ 2 + N)) := by
          refine le_trans ?_ (div_le_div_of_nonneg_left hN'.le h0 hp)
          rw [sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (x ^ 2 + 1)]
        calc l * x - l * x * (x ^ 2 + 1) / (2 * N) = l * x * (1 - (x ^ 2 + 1) / (2 * N)) := by ring
          _ ≤ l * x * (N / (√((N : ℝ) + 1) * √(x ^ 2 + N))) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by field_simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (l * x * (N / √(N + 1)) * (1 / √(x ^ 2 + pdpSq y)))) ∂(γ[N]) :=
        pdp_exp_inv (by positivity) hx
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        refine le_trans (le_of_eq ?_) ((pdp_exp_len (N := N) (κ := l * x * (1 / √(x ^ 2 + pdpSq y))) (by positivity)).trans
          (le_of_eq ?_))
        · congr 2; ring
        · refine lintegral_congr fun y' => ?_
          congr 2; ring

/-! ### Part F: the two bounds for the released direction -/

open private stdGaussian_map_add expV measurable_ofReal_expV from DPLean.OneDirection.Kahane

/-- Integration over a standard Gaussian vector: the coordinate `a` and the other coordinates are independent. -/
private lemma pdp_split {N : ℕ} (a : Fin (N + 1)) {f : (𝔼 (N + 1)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G, f G ∂(stdGaussian (𝔼 (N + 1)))
      = ∫⁻ x, ∫⁻ y, f (WithLp.toLp 2 (a.insertNth x y)) ∂(γ[N]) ∂(gaussianReal 0 1) := by
  have hm : Measurable fun p : ℝ × (Fin N → ℝ) => (a.insertNth p.1 p.2 : Fin (N + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) a).symm.measurable
  rw [← map_pi_eq_stdGaussian, lintegral_map hf (by fun_prop),
    ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussianReal 0 1) a).symm).lintegral_comp (by fun_prop)]
  exact lintegral_prod _ ((hf.comp ((WithLp.measurable_toLp 2 _).comp hm))).aemeasurable

private lemma pdp_norm_insert {N : ℕ} (a : Fin (N + 1)) (x : ℝ) (y : Fin N → ℝ) :
    ‖(WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1))‖ = √(x ^ 2 + pdpSq y) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succAbove _ a]
  simp [pdpSq]

private lemma pdp_lintegral_norm {N : ℕ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G, f ‖G‖ ∂(stdGaussian (𝔼 N)) = ∫⁻ y, f (√(pdpSq y)) ∂(γ[N]) := by
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [EuclideanSpace.norm_eq]
  simp [pdpSq]

/-- The law of one coordinate. -/
private lemma pdp_coord {N : ℕ} (b : Fin N) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G : 𝔼 N, f (G b) ∂(stdGaussian (𝔼 N)) = ∫⁻ x, f x ∂(gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop),
    ← (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) b).lintegral_comp hf]

/-- The translation of the standard Gaussian vector as a density. -/
private lemma pdp_translate {N : ℕ} (v : 𝔼 N) {f : (𝔼 N) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G, f (v + G) ∂(stdGaussian (𝔼 N))
      = ∫⁻ G, ENNReal.ofReal (Real.exp (⟪v, G⟫ - ‖v‖ ^ 2 / 2)) * f G ∂(stdGaussian (𝔼 N)) := by
  rw [← lintegral_map (g := fun G => v + G) hf (by fun_prop), stdGaussian_map_add,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_expV v) hf]
  rfl

/-- A shift of a standard normal variable decreases the mean of a function that decreases in the absolute value. -/
private lemma pdp_shift_le (l : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hφt : ∀ x, φ x ≠ ⊤)
    (hanti : ∀ x y : ℝ, |x| ≤ |y| → φ y ≤ φ x) :
    ∫⁻ x, φ (l + x) ∂(gaussianReal 0 1) ≤ ∫⁻ x, φ x ∂(gaussianReal 0 1) := by
  have heven : ∀ x, φ (-x) = φ x := fun x => le_antisymm (hanti _ _ (by simp)) (hanti _ _ (by simp))
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  set w : ℝ → ℝ := fun x => Real.exp (-(l ^ 2 / 2)) * Real.cosh (l * x) with hw
  have hwm : Measurable w := by fun_prop
  have hw0 : ∀ x, 0 ≤ w x := fun x => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  -- the shift as a density, for `l` and `-l`
  have h1 : ∀ s : ℝ, ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (s + x) ∂(gaussianReal 0 1)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (s * x - s ^ 2 / 2)) * ψ x ∂(gaussianReal 0 1) := fun s ψ hψ => by
    have e : (gaussianReal 0 1).map (fun x => s + x) = gaussianReal s 1 := by rw [gaussianReal_map_const_add, zero_add]
    rw [← lintegral_map (g := fun x => s + x) hψ (by fun_prop), e, gaussianReal_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hψ]
    rfl
  have hneg : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (-x) ∂(gaussianReal 0 1) = ∫⁻ x, ψ x ∂(gaussianReal 0 1) := fun ψ hψ => by
    have e : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
    conv_rhs => rw [← e, lintegral_map hψ (by fun_prop)]
  have h2 : ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ → (∀ x, ψ (-x) = ψ x) →
      ∫⁻ x, ψ (l + x) ∂(gaussianReal 0 1) = ∫⁻ x, ENNReal.ofReal (w x) * ψ x ∂(gaussianReal 0 1) := fun ψ hψ he => by
    have e1 := h1 l ψ hψ
    have e2 := h1 (-l) ψ hψ
    have e3 : ∫⁻ x, ψ (-l + x) ∂(gaussianReal 0 1) = ∫⁻ x, ψ (l + x) ∂(gaussianReal 0 1) := by
      rw [← hneg (fun x => ψ (l + x)) (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [← he]; congr 1; ring
    have e4 : ∫⁻ x, ψ (l + x) ∂(gaussianReal 0 1) + ∫⁻ x, ψ (l + x) ∂(gaussianReal 0 1)
        = 2 * ∫⁻ x, ENNReal.ofReal (w x) * ψ x ∂(gaussianReal 0 1) := by
      conv_lhs => rw [e1]; rw [← e1]
      nth_rewrite 2 [← e3]
      rw [e1, e2, ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      simp only [hw]
      rw [Real.cosh_eq]
      have a1 : Real.exp (l * x - l ^ 2 / 2) = Real.exp (-(l ^ 2 / 2)) * Real.exp (l * x) := by rw [← Real.exp_add]; ring_nf
      have a2 : Real.exp (-l * x - (-l) ^ 2 / 2) = Real.exp (-(l ^ 2 / 2)) * Real.exp (-(l * x)) := by rw [← Real.exp_add]; ring_nf
      rw [a1, a2]; ring
    rw [← two_mul] at e4
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 e4
  have hmass : ∫⁻ x, ENNReal.ofReal (w x) ∂(gaussianReal 0 1) = 1 := by
    have h := h2 (fun _ => 1) measurable_const fun _ => rfl
    simp only [mul_one, lintegral_one, measure_univ] at h
    exact h.symm
  -- the point where the density is `1`
  obtain ⟨c, hc⟩ : ∃ c, w c = 1 := by
    have hcont : Continuous w := by unfold w; fun_prop
    have h0 : w 0 ≤ 1 := by
      simp only [hw, mul_zero, Real.cosh_zero, mul_one]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
    have h3 : 1 ≤ w ((l ^ 2 / 2 + 1) / l) := by
      have h6 : Real.exp (-(l ^ 2 / 2)) * Real.exp (l ^ 2 / 2 + 1) = Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simp only [hw]
      rw [mul_div_cancel₀ _ hl, Real.cosh_eq]
      have h8 := mul_pos (Real.exp_pos (-(l ^ 2 / 2))) (Real.exp_pos (-(l ^ 2 / 2 + 1)))
      nlinarith
    exact mem_range_of_exists_le_of_exists_ge hcont ⟨0, h0⟩ ⟨_, h3⟩
  have hwmono : ∀ x y : ℝ, |x| ≤ |y| → w x ≤ w y := fun x y h =>
    mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 (by rw [abs_mul, abs_mul]; gcongr)) (Real.exp_pos _).le
  have hpt : ∀ x, ENNReal.ofReal (w x) * φ x + φ c ≤ φ x + ENNReal.ofReal (w x) * φ c := by
    intro x
    rcases le_total |x| |c| with h | h
    · have h3 : ENNReal.ofReal (w x) ≤ 1 := by rw [← ENNReal.ofReal_one, ← hc]; exact ENNReal.ofReal_le_ofReal (hwmono _ _ h)
      obtain ⟨d, hd⟩ := exists_add_of_le (hanti _ _ h)
      rw [hd]
      calc ENNReal.ofReal (w x) * (φ c + d) + φ c = φ c + ENNReal.ofReal (w x) * φ c + ENNReal.ofReal (w x) * d := by ring
        _ ≤ φ c + ENNReal.ofReal (w x) * φ c + 1 * d := by gcongr
        _ = _ := by ring
    · have h3 : 1 ≤ ENNReal.ofReal (w x) := by rw [← ENNReal.ofReal_one, ← hc]; exact ENNReal.ofReal_le_ofReal (hwmono _ _ h)
      obtain ⟨d, hd⟩ := exists_add_of_le (hanti _ _ h)
      rw [hd]
      calc ENNReal.ofReal (w x) * φ x + (φ x + d) = φ x + ENNReal.ofReal (w x) * φ x + 1 * d := by ring
        _ ≤ φ x + ENNReal.ofReal (w x) * φ x + ENNReal.ofReal (w x) * d := by gcongr
        _ = _ := by ring
  have hsum : ∫⁻ x, ENNReal.ofReal (w x) * φ x ∂(gaussianReal 0 1) + φ c ≤ ∫⁻ x, φ x ∂(gaussianReal 0 1) + φ c := by
    calc ∫⁻ x, ENNReal.ofReal (w x) * φ x ∂(gaussianReal 0 1) + φ c
        = ∫⁻ x, (ENNReal.ofReal (w x) * φ x + φ c) ∂(gaussianReal 0 1) := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ ∫⁻ x, (φ x + ENNReal.ofReal (w x) * φ c) ∂(gaussianReal 0 1) := lintegral_mono hpt
      _ = _ := by
          rw [lintegral_add_left hφ, lintegral_mul_const _ (by fun_prop), hmass, one_mul]
  rw [h2 φ hφ heven]
  exact (ENNReal.add_le_add_iff_right (hφt c)).1 hsum

/-- **Upper bound for the other input.** The signal is in the coordinate `a` and the test reads the coordinate `b ≠ a`. The absolute value of
the coordinate, with an independent length, is stochastically dominated by the absolute value of a standard normal variable. -/
private lemma pdp_upper {N : ℕ} {a b : Fin (N + 1)} (hab : a ≠ b) (l : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hFt : ∀ x, F x ≠ ⊤) (hmono : ∀ x y : ℝ, |x| ≤ |y| → F x ≤ F y) :
    ∫⁻ G', ∫⁻ G : 𝔼 (N + 1), F (‖G'‖ / ‖l • EuclideanSpace.single a (1 : ℝ) + G‖ * (l • EuclideanSpace.single a (1 : ℝ) + G) b)
        ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1)))
      ≤ ∫⁻ x, F x ∂(gaussianReal 0 1) := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hab.symm
  have hins : ∀ (x : ℝ) (y : Fin N → ℝ),
      l • EuclideanSpace.single a (1 : ℝ) + (WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1))
      = WithLp.toLp 2 (a.insertNth (l + x) y : Fin (N + 1) → ℝ) := by
    intro x y
    ext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩ <;> simp
  have hval : ∀ (x : ℝ) (y : Fin N → ℝ), (WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1)) b = y j := by
    intro x y; rw [← hj]; simp
  have hm : Measurable fun p : ℝ × (Fin N → ℝ) => (a.insertNth p.1 p.2 : Fin (N + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) a).symm.measurable
  calc ∫⁻ G', ∫⁻ G : 𝔼 (N + 1), F (‖G'‖ / ‖l • EuclideanSpace.single a (1 : ℝ) + G‖ * (l • EuclideanSpace.single a (1 : ℝ) + G) b)
        ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1)))
      ≤ ∫⁻ G', ∫⁻ G : 𝔼 (N + 1), F (‖G'‖ / ‖G‖ * G b) ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) := by
        refine lintegral_mono fun G' => ?_
        have hswap : ∀ s : ℝ, ∫⁻ x, ∫⁻ y, F (‖G'‖ / √((s + x) ^ 2 + pdpSq y) * y j) ∂(γ[N]) ∂(gaussianReal 0 1)
            = ∫⁻ y, ∫⁻ x, F (‖G'‖ / √((s + x) ^ 2 + pdpSq y) * y j) ∂(gaussianReal 0 1) ∂(γ[N]) := fun s =>
          lintegral_lintegral_swap (Measurable.aemeasurable (by
            have := measurable_pdpSq (N := N)
            simp only [Function.uncurry_def]; fun_prop))
        rw [pdp_split a (by fun_prop), pdp_split a (by fun_prop)]
        have e1 : ∀ (x : ℝ) (y : Fin N → ℝ), F (‖G'‖ / ‖l • EuclideanSpace.single a (1 : ℝ) +
            (WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1))‖ *
            (l • EuclideanSpace.single a (1 : ℝ) + (WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1))) b)
            = F (‖G'‖ / √((l + x) ^ 2 + pdpSq y) * y j) := fun x y => by rw [hins, hval, pdp_norm_insert]
        have e2 : ∀ (x : ℝ) (y : Fin N → ℝ), F (‖G'‖ / ‖(WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1))‖ *
            (WithLp.toLp 2 (a.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1)) b)
            = F (‖G'‖ / √(x ^ 2 + pdpSq y) * y j) := fun x y => by rw [hval, pdp_norm_insert]
        refine le_of_eq_of_le (lintegral_congr fun x => lintegral_congr fun y => e1 x y)
          (le_of_le_of_eq ?_ (lintegral_congr fun x => lintegral_congr fun y => (e2 x y).symm))
        have h0 := hswap 0
        simp only [zero_add] at h0
        rw [hswap l, h0]
        refine lintegral_mono fun y => ?_
        refine pdp_shift_le l (φ := fun x => F (‖G'‖ / √(x ^ 2 + pdpSq y) * y j)) (by fun_prop) (fun x => hFt _) fun x x' hx => ?_
        refine hmono _ _ ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
        have hsq : x ^ 2 ≤ x' ^ 2 := sq_le_sq.2 hx
        rcases (add_nonneg (sq_nonneg x) (pdpSq_nonneg y)).eq_or_lt with h | h
        · have hy : pdpSq y = 0 := le_antisymm (by nlinarith [sq_nonneg x]) (pdpSq_nonneg y)
          have hyj : y j = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).1 hy j (Finset.mem_univ j)
            simpa using this
          simp [hyj]
        · gcongr
    _ = ∫⁻ G, ∫⁻ G' : 𝔼 (N + 1), F (‖G'‖ / ‖G‖ * G b) ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by simp only [Function.uncurry_def]; fun_prop))
    _ = ∫⁻ G : 𝔼 (N + 1), ∫⁻ _ : 𝔼 (N + 1), F (G b) ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) := by
        have h := pdp_swap (n := N + 1) N.succ_pos (f := fun G _ => F (G b)) (by simp only [Function.uncurry_def]; fun_prop)
        rw [← h]
        rfl
    _ = ∫⁻ x, F x ∂(gaussianReal 0 1) := by
        simp only [lintegral_const, measure_univ, mul_one]
        exact pdp_coord b hF

/-- **Lower bound for the input with the signal in the coordinate `b`** and the sign `+1`. The law of the coordinate, with an independent
length, is at least a constant times the restriction of `N(l, 1)` to `[0, h]`. -/
private lemma pdp_lower {N : ℕ} (hN : 0 < N) (b : Fin (N + 1)) {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (Real.exp (-(l * h * (h ^ 2 + 1) / (2 * N)))) * ∫⁻ x in Icc 0 h, F x ∂(gaussianReal l 1)
      ≤ ∫⁻ G', ∫⁻ G : 𝔼 (N + 1), F (‖G'‖ / ‖l • EuclideanSpace.single b (1 : ℝ) + G‖ * (l • EuclideanSpace.single b (1 : ℝ) + G) b)
        ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hv : ‖l • (EuclideanSpace.single b (1 : ℝ) : 𝔼 (N + 1))‖ ^ 2 = l ^ 2 := by simp [norm_smul]
  have hin : ∀ G : 𝔼 (N + 1), ⟪l • (EuclideanSpace.single b (1 : ℝ) : 𝔼 (N + 1)), G⟫ = l * G b := fun G => by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
  have hae : ∀ᵐ G : 𝔼 (N + 1) ∂(stdGaussian (𝔼 (N + 1))), G ≠ 0 := by
    rw [ae_iff]
    have h1 : ∫⁻ G : 𝔼 (N + 1), ({0} : Set ℝ).indicator 1 (G b) ∂(stdGaussian (𝔼 (N + 1))) = 0 := by
      rw [pdp_coord b (measurable_one.indicator (measurableSet_singleton _)), lintegral_indicator_one (measurableSet_singleton _)]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton _
    refine le_antisymm ?_ (by simp)
    rw [← h1, ← lintegral_indicator_one (by measurability)]
    refine lintegral_mono fun G => ?_
    by_cases hG : G = 0
    · simp [hG]
    · simp [hG]
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(l * h * (h ^ 2 + 1) / (2 * N)))) with hK
  calc K * ∫⁻ x in Icc 0 h, F x ∂(gaussianReal l 1)
      = ∫⁻ x in Icc 0 h, K * (ENNReal.ofReal (Real.exp (l * x - l ^ 2 / 2)) * F x) ∂(gaussianReal 0 1) := by
        rw [gaussianReal_eq_withDensity, restrict_withDensity measurableSet_Icc,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, ← lintegral_const_mul _ (by fun_prop)]
        rfl
    _ ≤ ∫⁻ x in Icc 0 h, ENNReal.ofReal (Real.exp (-(l ^ 2 / 2))) * F x *
          (∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (l * (√(pdpSq y') / √(x ^ 2 + pdpSq y) * x))) ∂(γ[N + 1]) ∂(γ[N]))
            ∂(gaussianReal 0 1) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (?_ : l * x + -(l * h * (h ^ 2 + 1) / (2 * N)) ≤ _))) _))
          (mul_le_mul_right (pdp_exp_ratio hN hl hx.1) _)
        · rw [hK, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_right_comm (ENNReal.ofReal _) (F x),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
          congr 3; ring
        · have h1 : l * x * (x ^ 2 + 1) ≤ l * h * (h ^ 2 + 1) := by
            have := hx.1; have := hx.2
            gcongr
          have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * N)
          linarith
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(l ^ 2 / 2))) * F x *
          (∫⁻ y, ∫⁻ y', ENNReal.ofReal (Real.exp (l * (√(pdpSq y') / √(x ^ 2 + pdpSq y) * x))) ∂(γ[N + 1]) ∂(γ[N])) ∂(gaussianReal 0 1) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ G : 𝔼 (N + 1), ∫⁻ G', ENNReal.ofReal (Real.exp (l * (‖G'‖ / ‖G‖ * G b) - l ^ 2 / 2)) * F (G b)
          ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) := by
        rw [pdp_split b (Measurable.lintegral_prod_right (by simp only [Function.uncurry_def]; fun_prop))]
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right (by
          have := measurable_pdpSq (N := N); have := measurable_pdpSq (N := N + 1)
          simp only [Function.uncurry_def]; fun_prop))]
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul _ (by have := measurable_pdpSq (N := N + 1); fun_prop), pdp_norm_insert]
        have hb : (WithLp.toLp 2 (b.insertNth x y : Fin (N + 1) → ℝ) : 𝔼 (N + 1)) b = x := by simp
        rw [hb, pdp_lintegral_norm (N := N + 1)
          (f := fun r => ENNReal.ofReal (Real.exp (l * (r / √(x ^ 2 + pdpSq y) * x) - l ^ 2 / 2)) * F x) (by fun_prop)]
        refine lintegral_congr fun y' => ?_
        rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3; ring
    _ = ∫⁻ G : 𝔼 (N + 1), ∫⁻ G', ENNReal.ofReal (Real.exp (l * G b - l ^ 2 / 2)) * F (‖G'‖ / ‖G‖ * G b)
          ∂(stdGaussian (𝔼 (N + 1))) ∂(stdGaussian (𝔼 (N + 1))) := by
        rw [← pdp_swap (n := N + 1) N.succ_pos (f := fun G G' => ENNReal.ofReal (Real.exp (l * G b - l ^ 2 / 2)) * F (‖G'‖ / ‖G‖ * G b))
          (by simp only [Function.uncurry_def]; fun_prop)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with G hG
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with G' hG'
        have h1 : ‖G‖ ≠ 0 := norm_ne_zero_iff.2 hG
        have h2 : ‖G'‖ ≠ 0 := norm_ne_zero_iff.2 hG'
        simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, norm_div, norm_norm]
        congr 2
        field_simp
    _ = _ := by
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by simp only [Function.uncurry_def]; fun_prop))]
        refine lintegral_congr fun G' => ?_
        rw [pdp_translate (l • EuclideanSpace.single b (1 : ℝ)) (f := fun G => F (‖G'‖ / ‖G‖ * G b)) (by fun_prop)]
        simp_rw [hin, hv]

/-! ### Part G: the probabilities of the test in terms of `Φ` -/

open private Phi_between le_exp_of exp_le_of z5_bounds from DPLean.Noise.ClassicalGaussianRange

/-- The probability that `|l + H + x| > τ` for a standard normal `H`. -/
private noncomputable def pdpF (l τ x : ℝ) : ℝ≥0∞ := gaussianReal 0 1 {g | τ < |l + g + x|}

private lemma pdpF_le_one (l τ x : ℝ) : pdpF l τ x ≤ 1 := prob_le_one

private lemma pdpF_ne_top (l τ x : ℝ) : pdpF l τ x ≠ ⊤ := measure_ne_top _ _

private lemma measurable_pdpF (l τ : ℝ) : Measurable (pdpF l τ) := by
  have h : MeasurableSet {p : ℝ × ℝ | τ < |l + p.2 + p.1|} := measurableSet_lt measurable_const (by fun_prop)
  exact measurable_measure_prodMk_left h

private lemma pdp_real_Iio (c : ℝ) : (gaussianReal 0 1).real (Iio c) = Phi c := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measureReal_congr Iio_ae_eq_Iic

private lemma pdp_Iio (c : ℝ) : gaussianReal 0 1 (Iio c) = ENNReal.ofReal (Phi c) := by
  rw [← pdp_real_Iio, ofReal_measureReal]

private lemma pdp_Ioi (m c : ℝ) : gaussianReal m 1 (Ioi c) = ENNReal.ofReal (Phi (m - c)) := by
  rw [← gaussianReal_real_Ioi, ofReal_measureReal]

private lemma pdp_Phi_mono {x y : ℝ} (h : x ≤ y) : Phi x ≤ Phi y := Phi_strictMono.monotone h

private lemma pdpF_zero {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : pdpF 0 τ x = ENNReal.ofReal (Phi (x - τ) + Phi (-x - τ)) := by
  have e : {g : ℝ | τ < |0 + g + x|} = Ioi (τ - x) ∪ Iio (-x - τ) := by
    ext g
    simp only [zero_add, mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have hd : Disjoint (Ioi (τ - x)) (Iio (-x - τ)) := by
    rw [Set.disjoint_left]; intro g h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2; linarith
  rw [pdpF, e, measure_union hd measurableSet_Iio, pdp_Ioi, pdp_Iio, ENNReal.ofReal_add (Phi_pos _).le (Phi_pos _).le,
    show 0 - (τ - x) = x - τ by ring]

private lemma pdpF_mono {τ : ℝ} (hτ : 0 ≤ τ) (x y : ℝ) (h : |x| ≤ |y|) : pdpF 0 τ x ≤ pdpF 0 τ y := by
  have habs : ∀ x, pdpF 0 τ x = pdpF 0 τ |x| := fun x => by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, pdpF_zero hτ, pdpF_zero hτ, neg_neg, add_comm]
  rw [habs x, habs y, pdpF_zero hτ, pdpF_zero hτ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : ∀ x, HasDerivAt (fun x => Phi (x - τ) + Phi (-x - τ)) (phi (x - τ) - phi (x + τ)) x := fun x => by
    have h1 := (hasDerivAt_Phi (x - τ)).comp x ((hasDerivAt_id x).sub_const τ)
    have h2 := (hasDerivAt_Phi (-x - τ)).comp x ((hasDerivAt_neg x).sub_const τ)
    refine (h1.add h2).congr_deriv ?_
    rw [← phi_neg (x + τ), show -(x + τ) = -x - τ by ring]; ring
  have hmono : MonotoneOn (fun x => Phi (x - τ) + Phi (-x - τ)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv, sub_nonneg, phi_eq, phi_eq]
    have : (0 : ℝ) < x := hx
    gcongr _ * Real.exp ?_
    nlinarith [mul_nonneg this.le hτ]
  exact hmono (abs_nonneg x) (abs_nonneg y) h

/-- The sum of two independent normal variables, scaled to variance one. -/
private lemma pdp_sum_tail (l m c : ℝ) :
    ∫⁻ x, gaussianReal 0 1 {g | c < l + g + x} ∂(gaussianReal m 1) = ENNReal.ofReal (Phi ((l + m - c) / √2)) := by
  have hs : MeasurableSet {p : ℝ × ℝ | c < l + p.2 + p.1} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : ∫⁻ x, gaussianReal 0 1 {g | c < l + g + x} ∂(gaussianReal m 1)
      = ((gaussianReal m 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | c < l + p.2 + p.1} := (Measure.prod_apply hs).symm
  have h2 : (gaussianReal m 1) ∗ (gaussianReal 0 1) = gaussianReal m 2 := by
    rw [gaussianReal_conv_gaussianReal, add_zero]; congr 1; norm_num
  have h3 : ((gaussianReal m 1).prod (gaussianReal 0 1)) {p : ℝ × ℝ | c < l + p.2 + p.1} = gaussianReal m 2 (Ioi (c - l)) := by
    rw [← h2, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1; ext p; simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have h2p : (0 : ℝ) < √2 := by positivity
  have h4 : (gaussianReal (m / √2) 1).map (fun x => √2 * x) = gaussianReal m 2 := by
    rw [gaussianReal_map_const_mul]; congr 1
    · field_simp
    · ext; simp
  rw [h1, h3, ← h4, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have h5 : (fun x => √2 * x) ⁻¹' Ioi (c - l) = Ioi ((c - l) / √2) := by
    ext x; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ h2p, mul_comm]
  rw [h5, pdp_Ioi]
  congr 2; ring

/-- The mean of the test under the null shift. -/
private lemma pdp_lintegral_F (t : ℝ) : ∫⁻ x, pdpF 0 (√2 * t) x ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (2 * Phi (-t)) := by
  have h2p : (0 : ℝ) < √2 := by positivity
  have hsub : ∀ x, pdpF 0 (√2 * t) x ≤ gaussianReal 0 1 {g | √2 * t < 0 + g + x} + gaussianReal 0 1 {g | √2 * t < 0 + g + -x} := fun x => by
    have e : gaussianReal 0 1 {g | √2 * t < 0 + g + -x} = gaussianReal 0 1 {g | √2 * t < 0 + -g + -x} := by
      have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← h, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
      rfl
    rw [e]
    refine le_trans (measure_mono fun g hg => ?_) (measure_union_le _ _)
    simp only [mem_ofPred_eq, lt_abs, mem_union] at hg ⊢
    rcases hg with h | h
    · left; exact h
    · right; linarith
  have hneg : ∫⁻ x, gaussianReal 0 1 {g | √2 * t < 0 + g + -x} ∂(gaussianReal 0 1)
      = ∫⁻ x, gaussianReal 0 1 {g | √2 * t < 0 + g + x} ∂(gaussianReal 0 1) := by
    have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by rw [gaussianReal_map_neg, neg_zero]
    have hm : Measurable fun x : ℝ => gaussianReal 0 1 {g | √2 * t < 0 + g + x} :=
      measurable_measure_prodMk_left (s := {p : ℝ × ℝ | √2 * t < 0 + p.2 + p.1}) (measurableSet_lt measurable_const (by fun_prop))
    have h' := lintegral_map (μ := gaussianReal 0 1) hm (measurable_neg (G := ℝ))
    rw [h] at h'
    exact h'.symm
  have hm : Measurable fun x : ℝ => gaussianReal 0 1 {g | √2 * t < 0 + g + x} :=
    measurable_measure_prodMk_left (s := {p : ℝ × ℝ | √2 * t < 0 + p.2 + p.1}) (measurableSet_lt measurable_const (by fun_prop))
  calc _ ≤ ∫⁻ x, (gaussianReal 0 1 {g | √2 * t < 0 + g + x} + gaussianReal 0 1 {g | √2 * t < 0 + g + -x}) ∂(gaussianReal 0 1) :=
        lintegral_mono hsub
    _ = _ := by
        rw [lintegral_add_left hm, hneg, pdp_sum_tail, ← ENNReal.ofReal_add (Phi_pos _).le (Phi_pos _).le, ← two_mul]
        congr 3; field_simp; ring

/-- The lower bound of the test under the signal. -/
private lemma pdp_lintegral_F_ge (l t h : ℝ) :
    ENNReal.ofReal (Phi (√2 * l - t) - Phi (l - h) - Phi (l - √2 * t)) ≤ ∫⁻ x in Icc 0 h, pdpF l (√2 * t) x ∂(gaussianReal l 1) := by
  set g : ℝ → ℝ≥0∞ := fun x => gaussianReal 0 1 {g | √2 * t < l + g + x} with hg
  have hm : Measurable g :=
    measurable_measure_prodMk_left (s := {p : ℝ × ℝ | √2 * t < l + p.2 + p.1}) (measurableSet_lt measurable_const (by fun_prop))
  have h1 : ∫⁻ x, g x ∂(gaussianReal l 1) = ENNReal.ofReal (Phi (√2 * l - t)) := by
    rw [hg, pdp_sum_tail]; congr 2
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_iff (by positivity)]
    linear_combination (-l) * h2
  have hpt : ∀ x, g x ≤ (Icc 0 h).indicator (pdpF l (√2 * t)) x + (Ioi h).indicator 1 x + ENNReal.ofReal (Phi (l - √2 * t)) := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · refine le_trans ?_ le_add_self
      have e : gaussianReal 0 1 (Ioi (√2 * t - l)) = ENNReal.ofReal (Phi (l - √2 * t)) := by rw [pdp_Ioi]; congr 2; ring
      rw [← e]
      refine measure_mono fun y hy => ?_
      simp only [mem_ofPred_eq, mem_Ioi] at hy ⊢; linarith
    · rcases lt_or_ge h x with hxh | hxh
      · refine le_trans ?_ le_self_add
        refine le_trans ?_ le_add_self
        rw [indicator_of_mem (mem_Ioi.2 hxh)]
        exact prob_le_one
      · refine le_trans ?_ le_self_add
        refine le_trans ?_ le_self_add
        rw [indicator_of_mem (mem_Icc.2 ⟨hx, hxh⟩)]
        exact measure_mono fun y (hy : √2 * t < l + y + x) => lt_of_lt_of_le hy (le_abs_self _)
  have h2 : ENNReal.ofReal (Phi (√2 * l - t)) ≤ ∫⁻ x in Icc 0 h, pdpF l (√2 * t) x ∂(gaussianReal l 1)
      + ENNReal.ofReal (Phi (l - h)) + ENNReal.ofReal (Phi (l - √2 * t)) := by
    rw [← h1]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_one.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Ioi, pdp_Ioi]
    simp
  rw [ENNReal.ofReal_sub _ (Phi_pos _).le, ENNReal.ofReal_sub _ (Phi_pos _).le]
  refine tsub_le_iff_right.2 (tsub_le_iff_right.2 (h2.trans (le_of_eq ?_)))
  ring

private lemma pdp_window {w : ℝ} (hw : 0 ≤ w) (l : ℝ) :
    gaussianReal 0 1 {g | |l + g| ≤ w} = ENNReal.ofReal (Phi (w - l) - Phi (-w - l)) := by
  have e : {g : ℝ | |l + g| ≤ w} = Iic (w - l) \ Iio (-w - l) := by
    ext g; simp only [mem_ofPred_eq, abs_le, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsub : Iio (-w - l) ⊆ Iic (w - l) := fun x hx => by
    simp only [mem_Iio, mem_Iic] at hx ⊢; linarith
  rw [e, ← ofReal_measureReal, measureReal_sdiff hsub measurableSet_Iio, pdp_real_Iio]
  rfl

/-! ### Part H: the certificates for the budgets `3`, `6` and `9` -/

/-- The lower bound of the probability of the test under the input with the signal in the tested coordinate. -/
private noncomputable def pdpLow (N : ℝ) (l : ℝ) : ℝ :=
  (Phi (5 / 4) - Phi (-(5 / 4))) * (Real.exp (-(l * (11 / 2) * ((11 / 2) ^ 2 + 1) / (2 * N)))
    * (Phi (√2 * l - 23 / 5) - Phi (l - 11 / 2) - Phi (l - √2 * (23 / 5))))

/-- The upper bound of the probability of the test under the other input. -/
private noncomputable def pdpUp (l : ℝ) : ℝ := (Phi (5 / 4 - l) - Phi (-(5 / 4) - l)) * (2 * Phi (-(23 / 5)))

private lemma pdp_sqrt_two : 1.41421 ≤ √2 ∧ √2 ≤ 1.41422 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

private lemma pdp_cert {N l lo hi x₁ x₂ x₃ x₄ x₅ er a b₁ b₂ pe u₁ v₁ u₃ e d : ℝ} (hN : 767 ≤ N) (h0 : 0 < lo) (h1 : lo ≤ l) (h2 : l ≤ hi)
    (hx1 : x₁ ≤ 1.41421 * lo - 23 / 5) (hx2 : hi - 11 / 2 ≤ x₂) (hx3 : hi - 1.41421 * (23 / 5) ≤ x₃) (hx4 : 5 / 4 - lo ≤ x₄)
    (hx5 : x₅ ≤ -(5 / 4) - hi) (her : hi * (11 / 2) * ((11 / 2) ^ 2 + 1) / 1534 ≤ er)
    (ha : a ≤ Phi x₁) (hb1 : Phi x₂ ≤ b₁) (hb2 : Phi x₃ ≤ b₂) (hw : 0.7887 ≤ Phi (5 / 4) - Phi (-(5 / 4)))
    (hpe : pe ≤ Real.exp (-er)) (hpe0 : 0 ≤ pe) (hab : 0 ≤ a - b₁ - b₂)
    (hu1 : Phi x₄ ≤ u₁) (hv1 : v₁ ≤ Phi x₅) (ht : Phi (-(23 / 5)) ≤ 0.00000212) (hu3 : Real.exp e ≤ u₃)
    (huv : 0 ≤ u₁ - v₁) (hd : d < 0.7887 * (pe * (a - b₁ - b₂)) - u₃ * ((u₁ - v₁) * (2 * 0.00000212))) :
    d < pdpLow N l - Real.exp e * pdpUp l := by
  obtain ⟨s1, s2⟩ := pdp_sqrt_two
  have hl : 0 < l := h0.trans_le h1
  have A : a - b₁ - b₂ ≤ Phi (√2 * l - 23 / 5) - Phi (l - 11 / 2) - Phi (l - √2 * (23 / 5)) := by
    have e1 : 1.41421 * lo ≤ √2 * l := mul_le_mul s1 h1 h0.le (by positivity)
    have i1 := ha.trans (pdp_Phi_mono (hx1.trans (by linarith : _ ≤ √2 * l - 23 / 5)))
    have i2 := (pdp_Phi_mono ((by linarith : l - 11 / 2 ≤ _).trans hx2)).trans hb1
    have i3 := (pdp_Phi_mono ((by linarith : l - √2 * (23 / 5) ≤ _).trans hx3)).trans hb2
    linarith
  have B : pe ≤ Real.exp (-(l * (11 / 2) * ((11 / 2) ^ 2 + 1) / (2 * N))) := by
    refine hpe.trans (Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ her)))
    have : 0 < hi := hl.trans_le h2
    refine div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
  have L : 0.7887 * (pe * (a - b₁ - b₂)) ≤ pdpLow N l := by
    unfold pdpLow
    exact mul_le_mul hw (mul_le_mul B A hab (Real.exp_pos _).le) (mul_nonneg hpe0 hab) (le_trans (by norm_num) hw)
  have C : Phi (5 / 4 - l) - Phi (-(5 / 4) - l) ≤ u₁ - v₁ := by
    have i1 := (pdp_Phi_mono ((by linarith : 5 / 4 - l ≤ _).trans hx4)).trans hu1
    have i2 := hv1.trans (pdp_Phi_mono (hx5.trans (by linarith : _ ≤ -(5 / 4) - l)))
    linarith
  have D : 0 ≤ Phi (5 / 4 - l) - Phi (-(5 / 4) - l) := sub_nonneg.2 (pdp_Phi_mono (by linarith))
  have U : Real.exp e * pdpUp l ≤ u₃ * ((u₁ - v₁) * (2 * 0.00000212)) := by
    unfold pdpUp
    have := (Phi_pos (-(23 / 5))).le
    refine mul_le_mul hu3 (mul_le_mul C (by linarith) (by positivity) huv) (mul_nonneg D (by positivity)) ((Real.exp_pos e).le.trans hu3)
  linarith

/-- A value of `Φ` at a negative rational point, from the series with `40` and `41` terms. -/
private lemma pdp_Phi_neg {x a b : ℝ} (hx : 0 ≤ x) (h1 : (1 / 2 - b) / 0.39894228040143267793 ≤ gaussSeries 40 x)
    (h2 : gaussSeries 41 x ≤ (1 / 2 - a) / 0.39894228040143267795) (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2) : a ≤ Phi (-x) ∧ Phi (-x) ≤ b := by
  have h := Phi_between (a := 1 - b) (b := 1 - a) hx (by rwa [show (1 - b - 1 / 2 : ℝ) = 1 / 2 - b by ring])
    (by rwa [show (1 - a - 1 / 2 : ℝ) = 1 / 2 - a by ring]) (by linarith) (by linarith)
  rw [Phi_neg]; constructor <;> linarith [h.1, h.2]

private lemma pdp_Phi_mills {t b E : ℝ} (ht : 0 < t) (hE0 : 0 < E) (hE : E ≤ Real.exp (t ^ 2 / 2)) (hb : 0.4 / (t * E) ≤ b) :
    Phi (-t) ≤ b := by
  refine (Phi_neg_lt_mills ht).le.trans (le_trans ?_ hb)
  have hk : (√(2 * Real.pi))⁻¹ ≤ 0.4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d6
    norm_num at this ⊢
    linarith
  have h1 : Real.exp (-t ^ 2 / 2) ≤ E⁻¹ := by
    rw [neg_div, Real.exp_neg]; exact inv_anti₀ hE0 hE
  rw [phi_eq]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) / t ≤ 0.4 * E⁻¹ / t := by gcongr
    _ = _ := by field_simp

private lemma pdp_Phi_window : 0.7887 ≤ Phi (5 / 4) - Phi (-(5 / 4)) := by
  have h := (pdp_Phi_neg (x := 5 / 4) (a := 0.10564) (b := 0.10565) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  have h2 := Phi_neg (5 / 4)
  linarith

private lemma pdp_Phi_46 : Phi (-(23 / 5)) ≤ 0.00000212 :=
  (pdp_Phi_neg (x := 23 / 5) (a := 0.000002) (b := 0.00000212) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2

private lemma pdp_l_bounds {e : ℝ} (he : 0 < e) : e / 4.845 ≤ e / √(2 * Real.log 125000) ∧ e / √(2 * Real.log 125000) ≤ e / 4.844 := by
  obtain ⟨h1, h2⟩ := z5_bounds
  have h0 : 0 < √(2 * Real.log 125000) := by linarith
  exact ⟨div_le_div_of_nonneg_left he.le h0 h2.le, div_le_div_of_nonneg_left he.le (by norm_num) h1.le⟩

private lemma pdp_cert_three {N : ℝ} (hN : 767 ≤ N) :
    0.0000115 < pdpLow N (3 / √(2 * Real.log 125000)) - Real.exp 3 * pdpUp (3 / √(2 * Real.log 125000)) := by
  obtain ⟨h1, h2⟩ := pdp_l_bounds (e := 3) (by norm_num)
  have ha := (pdp_Phi_neg (x := 3.72434) (a := 0.00009791) (b := 0.000098) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have hv := (pdp_Phi_neg (x := 1.86933) (a := 0.03078) (b := 0.03080) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have hu := (Phi_between (x := 0.63081) (a := 0.7358) (b := 0.73592) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  refine pdp_cert (lo := 0.61919) (hi := 0.61933) (x₁ := -3.72434) (x₂ := -4.88066) (x₃ := -5.88603) (x₄ := 0.63081) (x₅ := -1.86933)
      (er := 0.0694)
    (a := 0.00009791) (b₁ := 0.00000056) (b₂ := 0.000000003) (pe := 0.9329) (u₁ := 0.73592) (v₁ := 0.03078) (u₃ := 20.086)
    hN (by norm_num) (le_trans (by norm_num) h1) (h2.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha ?_ ?_ pdp_Phi_window ?_ (by norm_num) (by norm_num) hu hv pdp_Phi_46 ?_ (by norm_num) (by norm_num)
  · refine pdp_Phi_mills (E := 148500) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact le_exp_of (y := 0.99252) 12 12 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine pdp_Phi_mills (E := 24000000) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact le_exp_of (y := 0.962) 18 12 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact exp_le_of (y := 0.0694) 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact exp_le_of (y := 1) 3 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma pdp_cert_six {N : ℝ} (hN : 767 ≤ N) :
    0.00064 < pdpLow N (6 / √(2 * Real.log 125000)) - Real.exp 6 * pdpUp (6 / √(2 * Real.log 125000)) := by
  obtain ⟨h1, h2⟩ := pdp_l_bounds (e := 6) (by norm_num)
  have ha := (pdp_Phi_neg (x := 2.84866) (a := 0.0021951) (b := 0.0021953) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have hb := (pdp_Phi_neg (x := 4.26135) (a := 0.00001) (b := 0.00001017) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  have hv := (pdp_Phi_neg (x := 2.48865) (a := 0.00641) (b := 0.00642) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have hu := (Phi_between (x := 0.01162) (a := 0.5046) (b := 0.50464) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  refine pdp_cert (lo := 1.23839) (hi := 1.23865) (x₁ := -2.84866) (x₂ := -4.26135) (x₃ := -5.26671) (x₄ := 0.01162) (x₅ := -2.48865)
      (er := 0.1388)
    (a := 0.0021951) (b₁ := 0.00001017) (b₂ := 0.00000008) (pe := 0.8703) (u₁ := 0.50464) (v₁ := 0.00641) (u₃ := 403.43)
    hN (by norm_num) (le_trans (by norm_num) h1) (h2.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hb ?_ pdp_Phi_window ?_ (by norm_num) (by norm_num) hu hv pdp_Phi_46 ?_ (by norm_num) (by norm_num)
  · refine pdp_Phi_mills (E := 1040000) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact le_exp_of (y := 0.99) 14 12 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact exp_le_of (y := 0.1388) 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact exp_le_of (y := 1) 6 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma pdp_cert_nine {N : ℝ} (hN : 767 ≤ N) :
    0.006 < pdpLow N (9 / √(2 * Real.log 125000)) - Real.exp 9 * pdpUp (9 / √(2 * Real.log 125000)) := by
  obtain ⟨h1, h2⟩ := pdp_l_bounds (e := 9) (by norm_num)
  have ha := (pdp_Phi_neg (x := 1.973) (a := 0.02424) (b := 0.02425) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have hb := (pdp_Phi_neg (x := 3.64203) (a := 0.000135) (b := 0.000136) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  have hu := (pdp_Phi_neg (x := 0.60757) (a := 0.2717) (b := 0.27175) (by norm_num)
      (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).2
  refine pdp_cert (lo := 1.85758) (hi := 1.85797) (x₁ := -1.973) (x₂ := -3.64203) (x₃ := -4.64739) (x₄ := -0.60757) (x₅ := -3.10797)
      (er := 0.2082)
    (a := 0.02424) (b₁ := 0.000136) (b₂ := 0.0000018) (pe := 0.812) (u₁ := 0.27175) (v₁ := 0) (u₃ := 8103.1)
    hN (by norm_num) (le_trans (by norm_num) h1) (h2.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hb ?_ pdp_Phi_window ?_ (by norm_num) (by norm_num) hu (Phi_pos _).le pdp_Phi_46 ?_ (by norm_num) (by norm_num)
  · refine pdp_Phi_mills (E := 48000) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact le_exp_of (y := 0.98) 11 12 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact exp_le_of (y := 0.2082) 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · exact exp_le_of (y := 1) 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-! ### Part I: the rank-one pair -/

/-- The rank-one input `C · e_a e_bᵀ`: the matrix with the one nonzero entry `C` at the place `(a, b)`. -/
noncomputable def PowerDP.rankOne {m n : ℕ} (C : ℝ) (a : Fin m) (b : Fin n) : Matrix (Fin m) (Fin n) ℝ := Matrix.single a b C

/-- The rank-one input has the Frobenius norm `C`. So it satisfies the norm bound with equality. -/
theorem PowerDP.frob_rankOne {C : ℝ} (hC : 0 ≤ C) (a : Fin m) (b : Fin n) : frob (rankOne C a b) = C := by
  have h : ∑ i, ∑ j, rankOne C a b i j ^ 2 = C ^ 2 := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [rankOne]
    · intro j _ hj; simp [rankOne, Matrix.single, hj.symm]
    · simp
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [rankOne, Matrix.single, hi.symm]
    · simp
  rw [frob, h, Real.sqrt_sq hC]

private lemma pdp_gs_one {d : ℕ} (A : Rows 1 d) : (gramSchmidtRule 1 d A) 0 = ‖A 0‖⁻¹ • A 0 := by
  have h : InnerProductSpace.gramSchmidt ℝ (fun i => A i) (0 : Fin 1) = A 0 := by
    rw [InnerProductSpace.gramSchmidt_def, Finset.sum_eq_zero, sub_zero]
    exact fun j hj => absurd (Subsingleton.elim j 0) (Finset.mem_Iio.1 hj).ne
  simp only [gramSchmidtRule, InnerProductSpace.gramSchmidtNormed, h]
  rfl

private lemma pdp_left_one {C : ℝ} (a : Fin m) (b : Fin n) (Q : Rows 1 n) :
    (leftFactor (rankOne C a b) Q) 0 = (C * Q 0 b) • EuclideanSpace.single a (1 : ℝ) := by
  ext i
  simp only [leftFactor, rankOne, Matrix.mulVec, dotProduct, Matrix.single]
  by_cases hi : a = i
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private lemma pdp_right_one {C : ℝ} (a : Fin m) (b : Fin n) (P : Rows 1 m) :
    (rightFactor (rankOne C a b) P) 0 = (C * P 0 a) • EuclideanSpace.single b (1 : ℝ) := by
  ext i
  simp only [rightFactor, rankOne, Matrix.vecMul, dotProduct, Matrix.single]
  by_cases hi : b = i
  · subst hi; simp [mul_comm]
  · simp [hi, Ne.symm hi]

/-- The sign of a nonzero number, as a real number. -/
private noncomputable def pdpSgn (x : ℝ) : ℝ := x / |x|

private lemma pdpSgn_or {x : ℝ} (hx : x ≠ 0) : pdpSgn x = 1 ∨ pdpSgn x = -1 := by
  unfold pdpSgn
  rcases lt_or_gt_of_ne hx with h | h
  · right; rw [abs_of_neg h, div_neg, div_self hx]
  · left; rw [abs_of_pos h, div_self hx]

private lemma pdpSgn_mul {c x : ℝ} (hc : 0 < c) : pdpSgn (c * x) = pdpSgn x := by
  unfold pdpSgn; rw [abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

private lemma pdpSgn_sgn {x : ℝ} (hx : x ≠ 0) : pdpSgn (pdpSgn x) = pdpSgn x := by
  rcases pdpSgn_or hx with h | h <;> rw [h] <;> simp [pdpSgn]

private lemma pdp_normalize {d : ℕ} (c : ℝ) (a : Fin d) :
    ‖c • (EuclideanSpace.single a (1 : ℝ) : 𝔼 d)‖⁻¹ • c • (EuclideanSpace.single a (1 : ℝ) : 𝔼 d)
      = pdpSgn c • EuclideanSpace.single a (1 : ℝ) := by
  rw [norm_smul, smul_smul]; simp [pdpSgn, div_eq_inv_mul]

private lemma pdp_step_one {C : ℝ} (hC : 0 < C) (a : Fin m) (b : Fin n) {Q : Rows 1 n} (hQ : Q 0 b ≠ 0) :
    (powerStep (gramSchmidtRule 1) (rankOne C a b) Q).1 0 = pdpSgn (Q 0 b) • EuclideanSpace.single a (1 : ℝ) ∧
    (powerStep (gramSchmidtRule 1) (rankOne C a b) Q).2 0 = pdpSgn (Q 0 b) • EuclideanSpace.single b (1 : ℝ) := by
  have h1 : (powerStep (gramSchmidtRule 1) (rankOne C a b) Q).1 0 = pdpSgn (Q 0 b) • EuclideanSpace.single a (1 : ℝ) := by
    rw [powerStep, pdp_gs_one, pdp_left_one, pdp_normalize, pdpSgn_mul hC]
  refine ⟨h1, ?_⟩
  have h2 : (gramSchmidtRule 1 m (leftFactor (rankOne C a b) Q)) 0 a = pdpSgn (Q 0 b) := by
    have h3 : (gramSchmidtRule 1 m (leftFactor (rankOne C a b) Q)) 0 = pdpSgn (Q 0 b) • EuclideanSpace.single a (1 : ℝ) := h1
    rw [h3]; simp
  simp only [powerStep]
  rw [pdp_gs_one, pdp_right_one, pdp_normalize, h2, pdpSgn_mul hC, pdpSgn_sgn hQ]

private lemma pdp_iter_one {C : ℝ} (hC : 0 < C) (a : Fin m) (b : Fin n) (k : ℕ) {Q : Rows 1 n} (hQ : Q 0 b ≠ 0) :
    (powerIter (gramSchmidtRule 1) (rankOne C a b) k Q).1 0 = pdpSgn (Q 0 b) • EuclideanSpace.single a (1 : ℝ) ∧
    (powerIter (gramSchmidtRule 1) (rankOne C a b) k Q).2 0 = pdpSgn (Q 0 b) • EuclideanSpace.single b (1 : ℝ) := by
  induction k with
  | zero => exact pdp_step_one hC a b hQ
  | succ k ih =>
    have h1 : (powerIter (gramSchmidtRule 1) (rankOne C a b) k Q).2 0 b = pdpSgn (Q 0 b) := by rw [ih.2]; simp
    have h2 : (powerIter (gramSchmidtRule 1) (rankOne C a b) k Q).2 0 b ≠ 0 := by
      rw [h1]; rcases pdpSgn_or hQ with h | h <;> rw [h] <;> norm_num
    have h3 := pdp_step_one hC a b h2
    rw [h1, pdpSgn_sgn hQ] at h3
    exact h3

/-- **The law of the rank-one input.** The two factors without noise are `s C e_a` and `s C e_b` with the common sign `s` of the
coordinate `b` of the start. The number of iterations has no effect. -/
theorem PowerDP.factors_rankOne {C : ℝ} (hC : 0 < C) (a : Fin m) (b : Fin n) (k : ℕ) {Q : Rows 1 n} (hQ : Q 0 b ≠ 0) :
    (factors (gramSchmidtRule 1) k (rankOne C a b) Q).1 0 = (C * (Q 0 b / |Q 0 b|)) • EuclideanSpace.single a (1 : ℝ) ∧
    (factors (gramSchmidtRule 1) k (rankOne C a b) Q).2 0 = (C * (Q 0 b / |Q 0 b|)) • EuclideanSpace.single b (1 : ℝ) := by
  obtain ⟨h1, h2⟩ := pdp_iter_one hC a b k hQ
  constructor
  · simp only [factors]
    rw [pdp_left_one, h2]; simp [pdpSgn]
  · simp only [factors]
    rw [pdp_right_one, h1]; simp [pdpSgn]

/-- A `1 × d` matrix as one vector. -/
private noncomputable def pdpRow (d : ℕ) : Rows 1 d ≃ₗᵢ[ℝ] 𝔼 d where
  toFun X := X 0
  invFun v := WithLp.toLp 2 fun _ => v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext i j; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' X := by
    have h := PiLp.norm_sq_eq_of_L2 _ X
    rw [Fin.sum_univ_one] at h
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).symm

private lemma pdp_row_lintegral {d : ℕ} {f : (𝔼 d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X : Rows 1 d, f (X 0) ∂(stdGaussian (Rows 1 d)) = ∫⁻ v, f v ∂(stdGaussian (𝔼 d)) := by
  rw [← stdGaussian_map (pdpRow d), lintegral_map hf (pdpRow d).continuous.measurable]
  rfl

/-- The test, as a function of the released pair. It multiplies the released direction by the independent random radius `‖G'‖`. -/
private noncomputable def pdpTest (s w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (x : (𝔼 m) × (𝔼 n)) : ℝ≥0∞ :=
  (Icc (-w) w).indicator 1 (x.1 a₂ / s) * stdGaussian (𝔼 n) {G' | τ < |x.1 a₁ / s + ‖G'‖ * x.2 b₁|}

private lemma measurable_pdpTest (s w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) : Measurable (pdpTest s w τ a₁ a₂ b₁) := by
  unfold pdpTest
  refine Measurable.mul ((measurable_one.indicator measurableSet_Icc).comp (by fun_prop)) ?_
  have h : MeasurableSet {p : ((𝔼 m) × (𝔼 n)) × (𝔼 n) | τ < |p.1.1 a₁ / s + ‖p.2‖ * p.1.2 b₁|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact measurable_measure_prodMk_left h

private lemma pdpTest_le_one (s w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (x : (𝔼 m) × (𝔼 n)) : pdpTest s w τ a₁ a₂ b₁ x ≤ 1 := by
  refine mul_le_one' ?_ prob_le_one
  exact indicator_le_self' (fun _ _ => zero_le_one) _

private lemma pdpTest_neg (s w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (x : (𝔼 m) × (𝔼 n)) :
    pdpTest s w τ a₁ a₂ b₁ (-x.1, -x.2) = pdpTest s w τ a₁ a₂ b₁ x := by
  unfold pdpTest
  congr 1
  · simp only [PiLp.neg_apply, neg_div]
    have h : -(x.1 a₂ / s) ∈ Icc (-w) w ↔ x.1 a₂ / s ∈ Icc (-w) w := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h' : x.1 a₂ / s ∈ Icc (-w) w
    · rw [indicator_of_mem h', indicator_of_mem (h.2 h')]; rfl
    · rw [indicator_of_notMem h', indicator_of_notMem (mt h.1 h')]
  · congr 1; ext G'
    simp only [PiLp.neg_apply, mem_ofPred_eq]
    rw [← abs_neg]; ring_nf

/-- The mean of the test for the signal `(e_a, e_b)` with the sign `+1`. -/
private noncomputable def pdpMean (l w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (a : Fin m) (b : Fin n) : ℝ≥0∞ :=
  ∫⁻ H, ∫⁻ G, pdpTest 1 w τ a₁ a₂ b₁ (l • EuclideanSpace.single a (1 : ℝ) + H,
    ‖l • EuclideanSpace.single b (1 : ℝ) + G‖⁻¹ • (l • EuclideanSpace.single b (1 : ℝ) + G)) ∂(stdGaussian (𝔼 n)) ∂(stdGaussian (𝔼 m))

private lemma pdp_neg_lintegral {d : ℕ} {f : (𝔼 d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f (-v) ∂(stdGaussian (𝔼 d)) = ∫⁻ v, f v ∂(stdGaussian (𝔼 d)) := by
  have h : (stdGaussian (𝔼 d)).map (fun v => -v) = stdGaussian (𝔼 d) := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := 𝔼 d))
  have h' := lintegral_map (μ := stdGaussian (𝔼 d)) hf (measurable_neg (G := 𝔼 d))
  rw [h] at h'
  exact h'.symm

/-- The mean of the test for one sign of the hidden start. -/
private lemma pdp_mean_sign {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (a : Fin m) (b : Fin n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    ∫⁻ H, ∫⁻ G, pdpTest (σ * C) w τ a₁ a₂ b₁ ((C * s) • EuclideanSpace.single a (1 : ℝ) + (σ * C) • H,
      ‖(C * s) • EuclideanSpace.single b (1 : ℝ) + (σ * C) • G‖⁻¹ • ((C * s) • EuclideanSpace.single b (1 : ℝ) + (σ * C) • G))
      ∂(stdGaussian (𝔼 n)) ∂(stdGaussian (𝔼 m)) = pdpMean (1 / σ) w τ a₁ a₂ b₁ a b := by
  have hsc : 0 < σ * C := by positivity
  -- the scale
  have e1 : ∀ (d : ℕ) (a : Fin d) (H : 𝔼 d), (C * s) • EuclideanSpace.single a (1 : ℝ) + (σ * C) • H
      = (σ * C) • ((1 / σ * s) • EuclideanSpace.single a (1 : ℝ) + H) := fun d a H => by
    rw [smul_add, smul_smul]; congr 2; field_simp
  have e2 : ∀ (d : ℕ) (v : 𝔼 d), ‖(σ * C) • v‖⁻¹ • (σ * C) • v = ‖v‖⁻¹ • v := fun d v => by
    rw [norm_smul, Real.norm_of_nonneg hsc.le, smul_smul]; congr 1; field_simp
  have e3 : ∀ (u : 𝔼 m) (v : 𝔼 n), pdpTest (σ * C) w τ a₁ a₂ b₁ ((σ * C) • u, v) = pdpTest 1 w τ a₁ a₂ b₁ (u, v) := fun u v => by
    unfold pdpTest
    simp only [PiLp.smul_apply, smul_eq_mul, div_one, mul_div_cancel_left₀ _ hsc.ne']
  simp_rw [e1, e2, e3]
  rcases hs with rfl | rfl
  · simp only [mul_one]; rfl
  · have hm : Measurable fun p : (𝔼 m) × (𝔼 n) => pdpTest 1 w τ a₁ a₂ b₁ ((1 / σ * -1) • EuclideanSpace.single a (1 : ℝ) + p.1,
        ‖(1 / σ * -1) • EuclideanSpace.single b (1 : ℝ) + p.2‖⁻¹ • ((1 / σ * -1) • EuclideanSpace.single b (1 : ℝ) + p.2)) :=
      (measurable_pdpTest 1 w τ a₁ a₂ b₁).comp (by fun_prop)
    rw [← pdp_neg_lintegral hm.lintegral_prod_right']
    unfold pdpMean
    refine lintegral_congr fun H => ?_
    refine (pdp_neg_lintegral (hm.comp (measurable_prodMk_left (x := -H)))).symm.trans (lintegral_congr fun G => ?_)
    simp only [Function.comp_apply]
    rw [← pdpTest_neg]
    have e4 : ∀ (d : ℕ) (a : Fin d) (H : 𝔼 d), (1 / σ * -1) • EuclideanSpace.single a (1 : ℝ) + -H
        = -((1 / σ) • EuclideanSpace.single a (1 : ℝ) + H) := fun d a H => by
      rw [neg_add]; congr 1; rw [mul_neg_one, neg_smul]
    rw [e4, e4, norm_neg, smul_neg, neg_neg, neg_neg]

/-- The noise of a rank-one release, as two Gaussian vectors. -/
private lemma pdp_noise_lintegral (s : ℝ) {T : (𝔼 m) × (𝔼 n) → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ z, T (z.1 0, z.2 0) ∂(noise 1 m n s) = ∫⁻ H, ∫⁻ G, T (s • H, s • G) ∂(stdGaussian (𝔼 n)) ∂(stdGaussian (𝔼 m)) := by
  have hs : ∀ d : ℕ, Measurable fun x : Rows 1 d => s • x := fun d => (continuous_const_smul s).measurable
  have hm : Measurable fun p : (𝔼 m) × (𝔼 n) => T (s • p.1, s • p.2) := hT.comp (by fun_prop)
  have hz : Measurable fun z : Rows 1 m × Rows 1 n => T (z.1 0, z.2 0) := hT.comp (by fun_prop)
  have hn : noise 1 m n s = ((stdGaussian (Rows 1 m)).prod (stdGaussian (Rows 1 n))).map (Prod.map (fun x => s • x) (fun x => s • x)) := by
    rw [noise, isoGaussian, isoGaussian, Measure.map_prod_map _ _ (hs m) (hs n)]
  have hz' : Measurable fun z : Rows 1 m × Rows 1 n => T (s • z.1 0, s • z.2 0) :=
    hm.comp (g := fun p : (𝔼 m) × (𝔼 n) => T (s • p.1, s • p.2)) (f := fun z : Rows 1 m × Rows 1 n => (z.1 0, z.2 0)) (by fun_prop)
  have h1 : ∫⁻ z, T (z.1 0, z.2 0) ∂(noise 1 m n s)
      = ∫⁻ z : Rows 1 m × Rows 1 n, T (s • z.1 0, s • z.2 0) ∂((stdGaussian (Rows 1 m)).prod (stdGaussian (Rows 1 n))) := by
    rw [hn]; exact lintegral_map hz ((hs m).prodMap (hs n))
  rw [h1, lintegral_prod _ hz'.aemeasurable]
  refine Eq.trans ?_ (pdp_row_lintegral (d := m) (hm.lintegral_prod_right' (ν := stdGaussian (𝔼 n))))
  refine lintegral_congr fun X => ?_
  exact pdp_row_lintegral (d := n) (hm.comp (measurable_prodMk_left (x := X 0)))

/-- Each coordinate of the start is nonzero almost surely. -/
private lemma pdp_start_ae (b : Fin n) : ∀ᵐ Q : Rows 1 n ∂(stdGaussian (Rows 1 n)), Q 0 b ≠ 0 := by
  have hS : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  have hq : Measurable fun Q : Rows 1 n => Q 0 b := by fun_prop
  have h1 : ∫⁻ Q : Rows 1 n, ({0} : Set ℝ).indicator 1 (Q 0 b) ∂(stdGaussian (Rows 1 n)) = 0 := by
    rw [pdp_row_lintegral (f := fun v => ({0} : Set ℝ).indicator 1 (v b)) ((measurable_one.indicator hS).comp (by fun_prop)),
      pdp_coord b (measurable_one.indicator hS), lintegral_indicator_one hS]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton _
  rw [ae_iff]
  have h2 : {Q : Rows 1 n | ¬Q 0 b ≠ 0} = (fun Q : Rows 1 n => Q 0 b) ⁻¹' {0} := by ext Q; simp
  rw [h2, ← h1, ← lintegral_indicator_one (hq hS)]
  rfl

/-- The mean of the test under the released output of PowerDP. -/
private lemma pdp_mean_powerDP {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (w τ : ℝ) (a₁ a₂ : Fin m) (b₁ : Fin n) (a : Fin m) (b : Fin n) (k : ℕ) :
    ∫⁻ x, pdpTest (σ * C) w τ a₁ a₂ b₁ (x.1 0, x.2 0) ∂(powerDP (gramSchmidtRule 1) k C σ (rankOne C a b))
      = pdpMean (1 / σ) w τ a₁ a₂ b₁ a b := by
  have hO := gramSchmidtRule_isOrthRule 1
  have hT := measurable_pdpTest (σ * C) w τ a₁ a₂ b₁
  have hTm : Measurable fun x : Rows 1 m × Rows 1 n => pdpTest (σ * C) w τ a₁ a₂ b₁ (x.1 0, x.2 0) := hT.comp (by fun_prop)
  have hGm := hO.measurable n
  have hfm := measurable_factors hO (rankOne C a b) k
  have hN : IsProbabilityMeasure (noise 1 m n (σ * C)) := by unfold noise; infer_instance
  have hpost : Measurable fun x : Rows 1 m × Rows 1 n => (x.1, gramSchmidtRule 1 n x.2) := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hall : Measurable fun ω : Rows 1 n × (Rows 1 m × Rows 1 n) => factors (gramSchmidtRule 1) k (rankOne C a b) ω.1 + ω.2 := by fun_prop
  have hTp : Measurable fun x : Rows 1 m × Rows 1 n => pdpTest (σ * C) w τ a₁ a₂ b₁ (x.1 0, (gramSchmidtRule 1 n x.2) 0) := hTm.comp hpost
  have hTa : Measurable fun ω : Rows 1 n × (Rows 1 m × Rows 1 n) => pdpTest (σ * C) w τ a₁ a₂ b₁
      ((factors (gramSchmidtRule 1) k (rankOne C a b) ω.1 + ω.2).1 0,
        (gramSchmidtRule 1 n (factors (gramSchmidtRule 1) k (rankOne C a b) ω.1 + ω.2).2) 0) := hTp.comp hall
  rw [powerDP, lintegral_map hTm hpost, rawPowerDP]
  rw [lintegral_map hTp hall, lintegral_prod _ hTa.aemeasurable]
  have hconst : ∀ᵐ Q : Rows 1 n ∂(stdGaussian (Rows 1 n)),
      ∫⁻ z, pdpTest (σ * C) w τ a₁ a₂ b₁ ((factors (gramSchmidtRule 1) k (rankOne C a b) Q + z).1 0,
        (gramSchmidtRule 1 n (factors (gramSchmidtRule 1) k (rankOne C a b) Q + z).2) 0) ∂(noise 1 m n (σ * C))
        = pdpMean (1 / σ) w τ a₁ a₂ b₁ a b := by
    filter_upwards [pdp_start_ae b] with Q hQ
    obtain ⟨h1, h2⟩ := factors_rankOne hC a b k hQ
    set c : ℝ := C * (Q 0 b / |Q 0 b|) with hc
    have hm : Measurable fun p : (𝔼 m) × (𝔼 n) => pdpTest (σ * C) w τ a₁ a₂ b₁ (c • EuclideanSpace.single a (1 : ℝ) + p.1,
        ‖c • EuclideanSpace.single b (1 : ℝ) + p.2‖⁻¹ • (c • EuclideanSpace.single b (1 : ℝ) + p.2)) := hT.comp (by fun_prop)
    have h3 := pdp_noise_lintegral (σ * C) hm
    rw [← pdp_mean_sign hC hσ w τ a₁ a₂ b₁ a b (pdpSgn_or hQ)]
    refine Eq.trans (lintegral_congr fun z => ?_) h3
    rw [pdp_gs_one, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.add_apply, h1, h2]
  refine (lintegral_congr_ae hconst).trans ?_
  simp

/-- Two different coordinates of a standard Gaussian vector are independent. -/
private lemma pdp_two_coord {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ H : 𝔼 m, f (H a₂) * g (H a₁) ∂(stdGaussian (𝔼 m)) = (∫⁻ x, f x ∂(gaussianReal 0 1)) * ∫⁻ x, g x ∂(gaussianReal 0 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by have := a₁.2; omega⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
  rw [pdp_split a₂ (by fun_prop), ← lintegral_mul_const _ hf]
  refine lintegral_congr fun x => ?_
  have e : ∀ y : Fin M → ℝ, f ((WithLp.toLp 2 (a₂.insertNth x y : Fin (M + 1) → ℝ) : 𝔼 (M + 1)) a₂) *
      g ((WithLp.toLp 2 (a₂.insertNth x y : Fin (M + 1) → ℝ) : 𝔼 (M + 1)) (a₂.succAbove j)) = f x * g (y j) := fun y => by simp
  rw [lintegral_congr e, lintegral_const_mul _ (by fun_prop),
    (measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) j).lintegral_comp hg]

/-- The integration over the noise of the left factor. -/
private lemma pdpMean_eq {l w τ : ℝ} {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) (b₁ : Fin n) (a : Fin m) (b : Fin n) :
    pdpMean l w τ a₁ a₂ b₁ a b = gaussianReal 0 1 {g | |l * (if a₂ = a then 1 else 0) + g| ≤ w} *
      ∫⁻ G', ∫⁻ G : 𝔼 n, pdpF (l * (if a₁ = a then 1 else 0)) τ (‖G'‖ / ‖l • EuclideanSpace.single b (1 : ℝ) + G‖ *
        (l • EuclideanSpace.single b (1 : ℝ) + G) b₁) ∂(stdGaussian (𝔼 n)) ∂(stdGaussian (𝔼 n)) := by
  set d₁ : ℝ := l * (if a₁ = a then 1 else 0) with hd₁
  set d₂ : ℝ := l * (if a₂ = a then 1 else 0) with hd₂
  have hc : ∀ (i : Fin m) (H : 𝔼 m), (l • EuclideanSpace.single a (1 : ℝ) + H) i / 1 = l * (if i = a then 1 else 0) + H i := fun i H => by
    simp
  set V : (𝔼 n) → 𝔼 n := fun G => l • EuclideanSpace.single b (1 : ℝ) + G with hV
  have hVm : Measurable V := by fun_prop
  -- the three-fold integral over the right noise, the auxiliary vector and the coordinate `a₁`
  have hD : MeasurableSet {p : (ℝ × 𝔼 n) × 𝔼 n | τ < |d₁ + p.1.1 + ‖p.2‖ * ((‖V p.1.2‖⁻¹ • V p.1.2 : 𝔼 n) b₁)|} :=
    measurableSet_lt measurable_const (by fun_prop)
  set K : ℝ → (𝔼 n) → ℝ≥0∞ := fun x G => stdGaussian (𝔼 n) {G' | τ < |d₁ + x + ‖G'‖ * ((‖V G‖⁻¹ • V G : 𝔼 n) b₁)|} with hK
  have hKm : Measurable (Function.uncurry K) := measurable_measure_prodMk_left hD
  have hKG : ∀ x, Measurable fun G => K x G := fun x => hKm.comp measurable_prodMk_left
  have hKi : Measurable fun x => ∫⁻ G, K x G ∂(stdGaussian (𝔼 n)) := hKm.lintegral_prod_right'
  have hfm : Measurable fun x : ℝ => (Icc (-w) w).indicator (1 : ℝ → ℝ≥0∞) (d₂ + x) :=
    (measurable_one.indicator measurableSet_Icc).comp (by fun_prop)
  have h1 : pdpMean l w τ a₁ a₂ b₁ a b = ∫⁻ H : 𝔼 m, (Icc (-w) w).indicator (1 : ℝ → ℝ≥0∞) (d₂ + H a₂) *
      (fun x => ∫⁻ G, K x G ∂(stdGaussian (𝔼 n))) (H a₁) ∂(stdGaussian (𝔼 m)) := by
    refine lintegral_congr fun H => ?_
    refine Eq.trans ?_ (lintegral_const_mul _ (hKG _))
    refine lintegral_congr fun G => ?_
    simp only [pdpTest, hc]
    rfl
  rw [h1, pdp_two_coord ha hfm hKi]
  congr 1
  · have e : (fun x : ℝ => (Icc (-w) w).indicator (1 : ℝ → ℝ≥0∞) (d₂ + x)) = {g : ℝ | |d₂ + g| ≤ w}.indicator 1 := by
      funext x
      simp only [indicator, mem_Icc, mem_ofPred_eq, abs_le, Pi.one_apply]
    rw [e, lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
  · have hFm := measurable_pdpF d₁ τ
    rw [lintegral_lintegral_swap hKm.aemeasurable]
    refine Eq.trans ?_ (lintegral_lintegral_swap (by simp only [Function.uncurry_def]; fun_prop)).symm
    refine lintegral_congr fun G => ?_
    -- exchange the auxiliary vector and the coordinate `a₁`
    set u : ℝ := (V G) b₁ with hu
    have hS : MeasurableSet {p : ℝ × 𝔼 n | τ < |d₁ + p.1 + ‖p.2‖ / ‖V G‖ * u|} := measurableSet_lt measurable_const (by fun_prop)
    have e1 : ∀ x, K x G = stdGaussian (𝔼 n) (Prod.mk x ⁻¹' {p : ℝ × 𝔼 n | τ < |d₁ + p.1 + ‖p.2‖ / ‖V G‖ * u|}) := fun x => by
      simp only [hK]
      congr 1; ext G'
      simp only [mem_ofPred_eq, mem_preimage, PiLp.smul_apply, smul_eq_mul, hu]
      rw [← mul_assoc, ← div_eq_mul_inv]
    rw [lintegral_congr e1, ← Measure.prod_apply hS, Measure.prod_apply_symm hS]
    rfl

/-! ### Part J: the violation -/

private lemma pdp_test_lower {l : ℝ} (hl : 0 ≤ l) (hn : 768 ≤ n) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) (b₁ : Fin n) :
    ENNReal.ofReal (pdpLow (n - 1 : ℕ) l) ≤ pdpMean l (5 / 4) (√2 * (23 / 5)) a₁ a₂ b₁ a₁ b₁ := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [pdpMean_eq ha, ite_eq_right ha.symm, ite_eq_left rfl, mul_zero, mul_one, pdp_window (by norm_num), sub_zero, sub_zero, pdpLow]
  have h0 : 0 ≤ Phi (5 / 4) - Phi (-(5 / 4)) := sub_nonneg.2 (pdp_Phi_mono (by norm_num))
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  refine le_trans ?_ (pdp_lower (N := N) (by omega) b₁ hl (h := 11 / 2) (by norm_num) (measurable_pdpF l _))
  simp only [Nat.add_sub_cancel]
  gcongr
  exact pdp_lintegral_F_ge l (23 / 5) (11 / 2)

private lemma pdp_test_upper (l : ℝ) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂) :
    pdpMean l (5 / 4) (√2 * (23 / 5)) a₁ a₂ b₁ a₂ b₂ ≤ ENNReal.ofReal (pdpUp l) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := b₁.2; omega⟩
  rw [pdpMean_eq ha, ite_eq_right ha, ite_eq_left rfl, mul_zero, mul_one, pdp_window (by norm_num), pdpUp]
  have h0 : 0 ≤ Phi (5 / 4 - l) - Phi (-(5 / 4) - l) := sub_nonneg.2 (pdp_Phi_mono (by linarith))
  rw [ENNReal.ofReal_mul h0]
  gcongr
  refine (pdp_upper hb.symm l (measurable_pdpF 0 _) (pdpF_ne_top 0 _) (pdpF_mono (by positivity))).trans ?_
  exact pdp_lintegral_F (23 / 5)

/-- The general lower bound for the `δ` of the rank-one pair. -/
private lemma pdp_delta_lower {C σ ε d : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hn : 768 ≤ n) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin n}
    (hb : b₁ ≠ b₂) (k : ℕ) (hd : 0 ≤ d) (hcert : d < pdpLow (n - 1 : ℕ) (1 / σ) - Real.exp ε * pdpUp (1 / σ)) {δ : ℝ≥0∞}
    (h : Indist (Curve.approx ε δ) (powerDP (gramSchmidtRule 1) k C σ (rankOne C a₂ b₂))
      (powerDP (gramSchmidtRule 1) k C σ (rankOne C a₁ b₁))) : ENNReal.ofReal d < δ := by
  have hT : Measurable fun x : Rows 1 m × Rows 1 n => pdpTest (σ * C) (5 / 4) (√2 * (23 / 5)) a₁ a₂ b₁ (x.1 0, x.2 0) :=
    (measurable_pdpTest _ _ _ a₁ a₂ b₁).comp (by fun_prop)
  have h1 := h.approx_lintegral_le hT fun x => pdpTest_le_one _ _ _ a₁ a₂ b₁ _
  rw [pdp_mean_powerDP hC hσ, pdp_mean_powerDP hC hσ] at h1
  have h2 := (pdp_test_lower (l := 1 / σ) (by positivity) hn ha b₁).trans (h1.trans (add_le_add_left
    (mul_le_mul_right (pdp_test_upper (1 / σ) ha hb) _) _))
  by_contra hlt
  have h3 := h2.trans (add_le_add_right (not_lt.1 hlt) _)
  have hU : 0 ≤ pdpUp (1 / σ) := by
    unfold pdpUp
    exact mul_nonneg (sub_nonneg.2 (pdp_Phi_mono (by linarith))) (mul_nonneg (by norm_num) (Phi_pos _).le)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hU) hd,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  linarith

/-- The noise multiplier with equality in the noise condition in Theorem 5.2 of arXiv 2605.08443v1 (equation (21) in the arXiv HTML):
`σ = √(2 ln(1.25/δ₀)) / ε₀`. -/
noncomputable def PowerDP.paperSigma (ε δ : ℝ) : ℝ := √(2 * Real.log (1.25 / δ)) / ε

/-- The noise condition in Theorem 5.2, with equality, is the classical calibration for one Gaussian release with the sensitivity `1`. -/
theorem PowerDP.paperSigma_eq_classicalSigma (ε δ : ℝ) : paperSigma ε δ = classicalSigma (5 / 4) 1 ε δ := by
  rw [paperSigma, classicalSigma, classicalZ, one_mul]; norm_num

private lemma paperSigma_five (ε : ℝ) : 1 / paperSigma ε (1 / 100000) = ε / √(2 * Real.log 125000) := by
  rw [paperSigma, one_div_div]; norm_num

private lemma paperSigma_pos {ε : ℝ} (hε : 0 < ε) : 0 < paperSigma ε (1 / 100000) := by
  have h := z5_bounds.1
  have h0 : 0 < √(2 * Real.log (1.25 / (1 / 100000))) := by
    rw [show (1.25 : ℝ) / (1 / 100000) = 125000 by norm_num]; linarith
  exact div_pos h0 hε

private lemma pdp_cast (hn : 768 ≤ n) : (767 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 767 ≤ n - 1)

/-- **The rank-one pair at `ε₀ = 3`.** With equality in the noise condition in Theorem 5.2 for `(3, 10⁻⁵)`, each valid `δ` at
`ε = 3` is larger than `1.15 · 10⁻⁵`. -/
theorem PowerDP.delta_rankOne_three {C : ℝ} (hC : 0 < C) (hn : 768 ≤ n) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    (k : ℕ) {δ : ℝ≥0∞} (h : Indist (Curve.approx 3 δ) (powerDP (gramSchmidtRule 1) k C (paperSigma 3 (1 / 100000)) (rankOne C a₂ b₂))
      (powerDP (gramSchmidtRule 1) k C (paperSigma 3 (1 / 100000)) (rankOne C a₁ b₁))) : ENNReal.ofReal 0.0000115 < δ :=
  pdp_delta_lower hC (paperSigma_pos (by norm_num)) hn ha hb k (by norm_num) (by rw [paperSigma_five]; exact pdp_cert_three (pdp_cast hn)) h

/-- **The rank-one pair at `ε₀ = 6`.** With equality in the noise condition in Theorem 5.2 for `(6, 10⁻⁵)`, each valid `δ` at
`ε = 6` is larger than `6.4 · 10⁻⁴`. -/
theorem PowerDP.delta_rankOne_six {C : ℝ} (hC : 0 < C) (hn : 768 ≤ n) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    (k : ℕ) {δ : ℝ≥0∞} (h : Indist (Curve.approx 6 δ) (powerDP (gramSchmidtRule 1) k C (paperSigma 6 (1 / 100000)) (rankOne C a₂ b₂))
      (powerDP (gramSchmidtRule 1) k C (paperSigma 6 (1 / 100000)) (rankOne C a₁ b₁))) : ENNReal.ofReal 0.00064 < δ :=
  pdp_delta_lower hC (paperSigma_pos (by norm_num)) hn ha hb k (by norm_num) (by rw [paperSigma_five]; exact pdp_cert_six (pdp_cast hn)) h

/-- **The rank-one pair at `ε₀ = 9`.** With equality in the noise condition in Theorem 5.2 for `(9, 10⁻⁵)`, each valid `δ` at
`ε = 9` is larger than `6 · 10⁻³`. -/
theorem PowerDP.delta_rankOne_nine {C : ℝ} (hC : 0 < C) (hn : 768 ≤ n) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    (k : ℕ) {δ : ℝ≥0∞} (h : Indist (Curve.approx 9 δ) (powerDP (gramSchmidtRule 1) k C (paperSigma 9 (1 / 100000)) (rankOne C a₂ b₂))
      (powerDP (gramSchmidtRule 1) k C (paperSigma 9 (1 / 100000)) (rankOne C a₁ b₁))) : ENNReal.ofReal 0.006 < δ :=
  pdp_delta_lower hC (paperSigma_pos (by norm_num)) hn ha hb k (by norm_num) (by rw [paperSigma_five]; exact pdp_cert_nine (pdp_cast hn)) h

/-- **The guarantee of Theorem 5.2 as printed fails for these parameters**, for the adjacency `BoundedPair C` (our interpretation). Target
rank `1`, at least two rows, at least `768` columns, each positive number of power iterations, each norm bound `C > 0`, `δ₀ = 10⁻⁵`,
`ε₀ ∈ {3, 6, 9}`, and equality in the noise condition in Theorem 5.2: one call of PowerDP with Gram–Schmidt is not `(ε₀, δ₀)`-DP for the
inputs with Frobenius norm at most `C`. The observer sees only the two released factors (the noisy left factor and the orthonormalized
noisy right factor). The budgets are for one call. They are not the total budgets of the experiments of the paper. -/
theorem PowerDP.not_dp_paperSigma {C : ℝ} (hC : 0 < C) (hm : 2 ≤ m) (hn : 768 ≤ n) (k : ℕ) {ε : ℝ} (hε : ε = 3 ∨ ε = 6 ∨ ε = 9) :
    ¬ DP (BoundedPair (m := m) (n := n) C) (Curve.approx ε (ENNReal.ofReal (1 / 100000)))
      (powerDP (gramSchmidtRule 1) k C (paperSigma ε (1 / 100000))) := by
  intro h
  have ha : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have hb : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := @h (rankOne C ⟨1, by omega⟩ ⟨1, by omega⟩) (rankOne C ⟨0, by omega⟩ ⟨0, by omega⟩)
    ⟨(frob_rankOne hC.le _ _).le, (frob_rankOne hC.le _ _).le⟩
  rcases hε with rfl | rfl | rfl
  · exact absurd (delta_rankOne_three hC hn ha hb k h1) (not_lt.2 (ENNReal.ofReal_le_ofReal (by norm_num)))
  · exact absurd (delta_rankOne_six hC hn ha hb k h1) (not_lt.2 (ENNReal.ofReal_le_ofReal (by norm_num)))
  · exact absurd (delta_rankOne_nine hC hn ha hb k h1) (not_lt.2 (ENNReal.ofReal_le_ofReal (by norm_num)))

/-! ### Part K: two additional facts about the examples -/

/-- **The distance of the two inputs.** The two rank-one inputs of the violation have the Frobenius distance `√2 C`. So an adjacency relation
with the additional condition "distance at most `C`" would exclude this pair. Theorem 5.2 of the paper has no such condition. -/
theorem PowerDP.frob_rankOne_sub {C : ℝ} (hC : 0 ≤ C) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) (b₁ b₂ : Fin n) :
    frob (rankOne C a₁ b₁ - rankOne C a₂ b₂) = √2 * C := by
  have h (i : Fin m) (j : Fin n) : (rankOne C a₁ b₁ - rankOne C a₂ b₂) i j ^ 2 = rankOne C a₁ b₁ i j ^ 2 + rankOne C a₂ b₂ i j ^ 2 := by
    have h0 : rankOne C a₁ b₁ i j * rankOne C a₂ b₂ i j = 0 := by
      by_cases hi : a₁ = i
      · have h2 : a₂ ≠ i := fun h => ha (hi.trans h.symm)
        simp [rankOne, Matrix.single, h2]
      · simp [rankOne, Matrix.single, hi]
    rw [Matrix.sub_apply]
    linear_combination (-2) * h0
  have h1 := frob_sq (rankOne C a₁ b₁)
  have h2 := frob_sq (rankOne C a₂ b₂)
  rw [frob_rankOne hC] at h1 h2
  rw [frob, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib]
  rw [← h1, ← h2, ← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hC]

/-- **The classical calibration for one ordinary Gaussian release at `δ₀ = 10⁻⁵`.** With `z = √(2 log 125000)`, the exact least `δ` of one
release with an attained sensitivity is below `10⁻⁵` at `ε₀ = 3` and `ε₀ = 6`, and above `10⁻⁵` at `ε₀ = 9`. -/
theorem PowerDP.calibProfile_three_six_nine : calibProfile (√(2 * Real.log 125000)) 3 < 1 / 100000 ∧
    calibProfile (√(2 * Real.log 125000)) 6 < 1 / 100000 ∧ 1 / 100000 < calibProfile (√(2 * Real.log 125000)) 9 := by
  obtain ⟨h1, h2⟩ := z5_bounds
  have hz : 0 < √(2 * Real.log 125000) := by linarith
  have hmono := calibProfile_strictMonoOn hz
  refine ⟨(hmono (by norm_num) (by norm_num) (by norm_num)).trans calibProfile_delta5.1,
    (hmono (by norm_num) (by norm_num) (by norm_num)).trans calibProfile_delta5.1, ?_⟩
  have hl := (pdp_l_bounds (e := 9) (by norm_num)).1
  have low := (pdp_Phi_neg (x := 3.917) (a := 0.0000448) (b := 0.000045) (by norm_num)
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [gaussSeries, Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)).1
  have high : Phi (-5.772) ≤ 0.00000000421 := by
    refine pdp_Phi_mills (E := 16500000) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact le_exp_of (y := 0.979) 17 12 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have he : Real.exp 9 ≤ 8103.1 := exp_le_of (y := 1) 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  set z := √(2 * Real.log 125000)
  have hx : 9 / (2 * z) = 9 / z / 2 := by field_simp
  have hlo := low.trans (pdp_Phi_mono (y := 9 / (2 * z) - z) (by rw [hx]; linarith))
  have hhi := (pdp_Phi_mono (x := -9 / (2 * z) - z) (y := -5.772) (by rw [neg_div, hx]; linarith)).trans high
  have hmul := mul_le_mul he hhi (Phi_pos _).le (by norm_num)
  change 1 / 100000 < Phi (9 / (2 * z) - z) - Real.exp 9 * Phi (-9 / (2 * z) - z)
  linarith

/-- **One ordinary Gaussian release at `ε₀ = 9`, `δ₀ = 10⁻⁵`.** If an adjacent pair attains the sensitivity `Δ`, the Gaussian mechanism with
the classical noise scale is not `(9, 10⁻⁵)`-DP. So the failure of PowerDP at `9` is not only an effect of the joint release. -/
theorem PowerDP.classicalMech_fails_nine {D E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Adj : D → D → Prop} {f : D → E} {Δ : ℝ} (hΔ : 0 < Δ) (hf : Sens Adj Δ f)
    (hatt : ∃ a b, Adj a b ∧ dist (f a) (f b) = Δ) :
    ¬ DP Adj (Curve.approx 9 (ENNReal.ofReal (1 / 100000)))
      (classicalMech (c := 5 / 4) (ε := 9) (δ := 1 / 100000) hΔ (by norm_num) (by norm_num) (by norm_num) f) := by
  have hz : classicalZ (5 / 4) (1 / 100000) = √(2 * Real.log 125000) := by rw [classicalZ]; norm_num
  rw [classicalMech_dp_iff hΔ _ _ _ (by norm_num) hf hatt, hz, not_le]
  exact calibProfile_three_six_nine.2.2

end DPLean
