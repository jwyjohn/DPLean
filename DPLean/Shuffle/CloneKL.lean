import DPLean.Shuffle.StrongerClone
import DPLean.Shuffle.KLDivergence

/-!
# KL divergence and mutual information for adaptive shuffled runs

`stronger_clone` gives a bound for the KL divergence of two shuffled runs on neighbouring data sets:
`ε₀ (e^ε₀ - 1) / (2 n)` for each number `n = m + 1` of users and each adaptive sequence of `ε₀`-DP
local randomizers. The same number bounds the mutual information between the input of one user and
the shuffled run, if the law of the run is a measurable function of this input. This is a corollary of the clone theorem. The clone theorem of 2021 (arXiv
2012.12803) gives the same bound with an extra factor `2 e^ε₀ / (e^ε₀ + 1)`, which is less than 2.
For randomizers that do not depend on the position and on earlier reports,
`DPLean.Shuffle.MutualInformation` has a smaller bound for the mutual information.
-/

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal Nat

namespace DPLean

section CloneKLHelpers

/-! ### Means over the numbers of the two special symbols

The first lemmas are private copies of the helpers of `DPLean.Shuffle.StrongerClone`. -/

/-- The binomial sum `∑ C(u, i) g(i, u - i)`. -/
private noncomputable def CloneKL.binSum (u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal u, (u.choose ij.1 : ℝ) * g ij.1 ij.2

/-- The mean of `g(I, J)`, where `I` and `J` are the numbers of the symbols `0` and `1` among `k`
independent users; each of the two symbols has probability `r`. -/
private noncomputable def CloneKL.mean (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
    (k.choose uv.1 : ℝ) * (r ^ uv.1 * (1 - 2 * r) ^ uv.2 * CloneKL.binSum uv.1 g)

private lemma CloneKL.binSum_succ (u : ℕ) (g : ℕ → ℕ → ℝ) :
    CloneKL.binSum (u + 1) g
      = CloneKL.binSum u (fun i j => g (i + 1) j)
        + CloneKL.binSum u fun i j => g i (j + 1) := by
  rw [CloneKL.binSum, Finset.sum_antidiagonal_choose_succ_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]

private lemma CloneKL.binSum_add (u : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    CloneKL.binSum u (fun i j => a * g i j + b * g' i j)
      = a * CloneKL.binSum u g + b * CloneKL.binSum u g' := by
  simp only [CloneKL.binSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma CloneKL.mean_add (r : ℝ) (k : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    CloneKL.mean r k (fun i j => a * g i j + b * g' i j)
      = a * CloneKL.mean r k g + b * CloneKL.mean r k g' := by
  simp only [CloneKL.mean, CloneKL.binSum_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma CloneKL.mean_zero (r : ℝ) (g : ℕ → ℕ → ℝ) : CloneKL.mean r 0 g = g 0 0 := by
  simp [CloneKL.mean, CloneKL.binSum]

/-- Split off one user. -/
private lemma CloneKL.mean_succ (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    CloneKL.mean r (k + 1) g = r * CloneKL.mean r k (fun i j => g (i + 1) j)
      + r * CloneKL.mean r k (fun i j => g i (j + 1)) + (1 - 2 * r) * CloneKL.mean r k g := by
  rw [CloneKL.mean, Finset.sum_antidiagonal_choose_succ_mul
    fun u v => r ^ u * (1 - 2 * r) ^ v * CloneKL.binSum u g]
  have h : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose ij.2 : ℝ) = k.choose ij.1 := fun ij hij => by
    rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]
  have h' : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.2 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2 * CloneKL.binSum (ij.1 + 1) g)
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.1 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2
          * (CloneKL.binSum ij.1 (fun i j => g (i + 1) j)
            + CloneKL.binSum ij.1 fun i j => g i (j + 1))) :=
    Finset.sum_congr rfl fun ij hij => by rw [h ij hij, CloneKL.binSum_succ]
  rw [h']
  simp only [CloneKL.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The size-bias identity for the first number. -/
private lemma CloneKL.mean_fst_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    CloneKL.mean r (k + 1) (fun i j => (i : ℝ) * g i j)
      = (k + 1) * r * CloneKL.mean r k fun i j => g (i + 1) j := by
  induction k generalizing g with
  | zero => simp [CloneKL.mean_succ, CloneKL.mean_zero]
  | succ k ih =>
    have h : CloneKL.mean r (k + 1) (fun i j => ((i + 1 : ℕ) : ℝ) * g (i + 1) j)
        = CloneKL.mean r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
          + CloneKL.mean r (k + 1) fun i j => g (i + 1) j := by
      have := CloneKL.mean_add r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
        (fun i j => g (i + 1) j) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [CloneKL.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := CloneKL.mean_succ r k fun i j => g (i + 1) j
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The size-bias identity for the second number. -/
private lemma CloneKL.mean_snd_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    CloneKL.mean r (k + 1) (fun i j => (j : ℝ) * g i j)
      = (k + 1) * r * CloneKL.mean r k fun i j => g i (j + 1) := by
  induction k generalizing g with
  | zero => simp [CloneKL.mean_succ, CloneKL.mean_zero]
  | succ k ih =>
    have h : CloneKL.mean r (k + 1) (fun i j => ((j + 1 : ℕ) : ℝ) * g i (j + 1))
        = CloneKL.mean r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
          + CloneKL.mean r (k + 1) fun i j => g i (j + 1) := by
      have := CloneKL.mean_add r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
        (fun i j => g i (j + 1)) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [CloneKL.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := CloneKL.mean_succ r k fun i j => g i (j + 1)
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The mean is monotone. -/
private lemma CloneKL.mean_mono {r : ℝ} (hr : 0 ≤ r) (hr1 : 0 ≤ 1 - 2 * r) (k : ℕ)
    {g g' : ℕ → ℕ → ℝ} (h : ∀ i j, g i j ≤ g' i j) :
    CloneKL.mean r k g ≤ CloneKL.mean r k g' := by
  unfold CloneKL.mean CloneKL.binSum
  gcongr
  exact h _ _

private lemma CloneKL.mean_one (r : ℝ) (k : ℕ) : CloneKL.mean r k (fun _ _ => 1) = 1 := by
  induction k with
  | zero => rw [CloneKL.mean_zero]
  | succ k ih => rw [CloneKL.mean_succ, ih]; ring

private lemma CloneKL.mean_const_mul (r : ℝ) (k : ℕ) (c : ℝ) (g : ℕ → ℕ → ℝ) :
    CloneKL.mean r k (fun i j => c * g i j) = c * CloneKL.mean r k g := by
  simpa using CloneKL.mean_add r k g g c 0

/-- The two numbers are exchangeable. -/
private lemma CloneKL.mean_swap (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    CloneKL.mean r k (fun i j => g j i) = CloneKL.mean r k g := by
  induction k generalizing g with
  | zero => rw [CloneKL.mean_zero, CloneKL.mean_zero]
  | succ k ih =>
    rw [CloneKL.mean_succ, CloneKL.mean_succ, ih fun i j => g i (j + 1),
      ih fun i j => g (i + 1) j, ih g]
    ring

/-- The size-bias identity for a mixture of the two numbers. -/
private lemma CloneKL.mean_bias (r w w' : ℝ) (m : ℕ) (f : ℕ → ℕ → ℝ) :
    CloneKL.mean r (m + 1) (fun i j => (w * i + w' * j) * f i j)
      = (m + 1) * r * CloneKL.mean r m fun i j => w * f (i + 1) j + w' * f i (j + 1) := by
  have e : (fun i j : ℕ => (w * i + w' * j) * f i j)
      = fun i j : ℕ => w * ((i : ℝ) * f i j) + w' * ((j : ℝ) * f i j) := by
    funext i j; ring
  rw [e, CloneKL.mean_add r (m + 1) (fun i j => (i : ℝ) * f i j) fun i j => (j : ℝ) * f i j,
    CloneKL.mean_fst_mul, CloneKL.mean_snd_mul,
    CloneKL.mean_add r m (fun i j => f (i + 1) j) fun i j => f i (j + 1)]
  ring

/-- The mean of `N U ^ 2` is at most `1`, where `N = i + j` and `U = (i - j) / N` is the mean of
`N` fair signs. -/
private lemma CloneKL.mean_sq_le {r : ℝ} (hr : 0 ≤ r) (hr1 : 0 ≤ 1 - 2 * r) (m : ℕ) :
    CloneKL.mean r (m + 1) (fun i j => ((i : ℝ) - j) ^ 2 / (i + j)) ≤ 1 := by
  have h1 := CloneKL.mean_bias r 1 (-1) m fun i j => ((i : ℝ) - j) / (i + j)
  have h2 := CloneKL.mean_bias r 1 1 m fun i j => 1 / ((i : ℝ) + j)
  have e1 : (fun i j : ℕ => ((i : ℝ) - j) ^ 2 / (i + j))
      = fun i j : ℕ => (1 * (i : ℝ) + -1 * j) * (((i : ℝ) - j) / (i + j)) := by
    funext i j; ring
  have e2 : (fun i j : ℕ => 1 * ((((i + 1 : ℕ) : ℝ) - j) / ((i + 1 : ℕ) + j))
        + -1 * (((i : ℝ) - (j + 1 : ℕ)) / (i + (j + 1 : ℕ))))
      = fun i j : ℕ => 1 * (1 / (((i + 1 : ℕ) : ℝ) + j)) + 1 * (1 / ((i : ℝ) + (j + 1 : ℕ))) := by
    funext i j
    have h : (i : ℝ) + (j + 1) = i + 1 + j := by ring
    push_cast
    rw [h]
    ring
  rw [e1, h1, e2, ← h2]
  refine le_of_le_of_eq (CloneKL.mean_mono hr hr1 (m + 1) fun i j => ?_)
    (CloneKL.mean_one r (m + 1))
  rw [one_mul, one_mul, mul_one_div]
  exact div_self_le_one _

/-! ### Integrals for the clone pair -/

private lemma CloneKL.integrable_clonePair (ε₀ w : ℝ) (m : ℕ) (f : ℕ × ℕ → ℝ) :
    Integrable f (clonePair ε₀ w m) := by
  unfold clonePair
  refine integrable_finsetSum_measure.2 fun c _ => integrable_finsetSum_measure.2 fun a _ => ?_
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- The integral with respect to `clonePair`. -/
private lemma CloneKL.integral_clonePair {ε₀ w : ℝ} (hε₀ : 0 ≤ ε₀) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (m : ℕ) (f : ℕ × ℕ → ℝ) :
    ∫ z, f z ∂(clonePair ε₀ w m) = CloneKL.mean (1 / (Real.exp ε₀ + 1)) m
      fun i j => w * f (i + 1, j) + (1 - w) * f (i, j + 1) := by
  have he := Real.one_le_exp hε₀
  have hr1 : 0 ≤ 1 - 2 / (Real.exp ε₀ + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hw : 0 ≤ 1 - w := by linarith
  have hd : ∀ (c : ℝ) (z : ℕ × ℕ), Integrable f (ENNReal.ofReal c • Measure.dirac z) :=
    fun c z => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi : ∀ (c : ℝ) (z z' : ℕ × ℕ), Integrable f (ENNReal.ofReal c •
      (ENNReal.ofReal w • Measure.dirac z + ENNReal.ofReal (1 - w) • Measure.dirac z')) :=
    fun c z z' => ((hd _ _).add_measure (hd _ _)).smul_measure ENNReal.ofReal_ne_top
  rw [clonePair, integral_finsetSum_measure fun c _ =>
    integrable_finsetSum_measure.2 fun a _ => hi _ _ _]
  rw [CloneKL.mean, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum_measure fun a _ => hi _ _ _]
  rw [CloneKL.binSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_add_measure (hd _ _) (hd _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw0,
    ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (2 / (Real.exp ε₀ + 1)) ^ c * (1 / 2) ^ c = (1 / (Real.exp ε₀ + 1)) ^ c := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : 1 - 2 * (1 / (Real.exp ε₀ + 1)) = 1 - 2 / (Real.exp ε₀ + 1) := by ring
  rw [e2, ← e1]
  simp only [smul_eq_mul]
  ring

/-- The size-biased form of the integral. The weights of the two numbers are `w` and `1 - w`. -/
private lemma CloneKL.integral_bias {ε₀ w : ℝ} (hε₀ : 0 ≤ ε₀) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (m : ℕ) (f : ℕ × ℕ → ℝ) :
    (m + 1) * (1 / (Real.exp ε₀ + 1)) * ∫ z, f z ∂(clonePair ε₀ w m)
      = CloneKL.mean (1 / (Real.exp ε₀ + 1)) (m + 1)
          fun i j => (w * i + (1 - w) * j) * f (i, j) := by
  rw [CloneKL.integral_clonePair hε₀ hw0 hw1, CloneKL.mean_bias _ _ _ _ fun i j => f (i, j)]

/-! ### The log-likelihood ratio -/

/-- The log-likelihood ratio of the clone pair. -/
private noncomputable def CloneKL.logRatio (ε₀ : ℝ) (z : ℕ × ℕ) : ℝ :=
  Real.log ((Real.exp ε₀ * z.1 + z.2) / (z.1 + Real.exp ε₀ * z.2))

private lemma CloneKL.logRatio_swap (ε₀ : ℝ) (i j : ℕ) :
    CloneKL.logRatio ε₀ (j, i) = -CloneKL.logRatio ε₀ (i, j) := by
  rw [CloneKL.logRatio, CloneKL.logRatio, ← Real.log_inv, inv_div]
  congr 2 <;> ring

/-- `log ((1 + x) / (1 - x))` is convex for `0 ≤ x < 1`, so it is below its chord. -/
private lemma CloneKL.log_le {ε₀ a b : ℝ} (hε₀ : 0 ≤ ε₀) (hb : 0 ≤ b) (hab : b ≤ a)
    (h0 : 0 < a + b) :
    Real.log ((Real.exp ε₀ * a + b) / (a + Real.exp ε₀ * b)) ≤ ε₀ * ((a - b) / (a + b)) := by
  have hE := Real.one_le_exp hε₀
  set E := Real.exp ε₀ with hEdef
  have hE1 : 0 < E + 1 := by linarith
  set t := (E - 1) / (E + 1) with ht
  set s := (a - b) / (a + b) with hs
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hE1.le
  have ht1 : t < 1 := (div_lt_one hE1).2 (by linarith)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) h0.le
  have hs1 : s ≤ 1 := (div_le_one h0).2 (by linarith)
  have hts0 : 0 ≤ t * s := mul_nonneg ht0 hs0
  have hts : t * s < 1 := by nlinarith
  have h1 := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, ht1⟩)
  have h2 := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hts⟩)
  have h3 := hasSum_le (fun k => ?_) h2 (h1.mul_left s)
  · have e1 : (E * a + b) / (a + E * b) = (1 + t * s) / (1 - t * s) := by
      have h4 : a + E * b ≠ 0 := by nlinarith
      have h5 : 1 - t * s ≠ 0 := by linarith
      rw [div_eq_div_iff h4 h5, ht, hs]
      field_simp
      ring
    have e2 : Real.log (1 + t) - Real.log (1 - t) = ε₀ := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have : (1 + t) / (1 - t) = E := by
        rw [div_eq_iff (by linarith), ht]
        field_simp
        ring
      rw [this, hEdef, Real.log_exp]
    rw [e1, Real.log_div (by linarith) (by linarith)]
    rw [e2] at h3
    linarith
  · have h4 : s ^ (2 * k + 1) ≤ s := pow_le_of_le_one hs0 hs1 (by omega)
    have h5 : 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) := by positivity
    rw [mul_pow]
    calc _ = 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) * s ^ (2 * k + 1) := by ring
      _ ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) * s := by gcongr
      _ = _ := by ring

private lemma CloneKL.sub_mul_logRatio_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (i j : ℕ) :
    ((i : ℝ) - j) * CloneKL.logRatio ε₀ (i, j) ≤ ε₀ * (((i : ℝ) - j) ^ 2 / (i + j)) := by
  -- by antisymmetry it is sufficient to consider `j < i`
  have key : ∀ i j : ℕ, j < i →
      ((i : ℝ) - j) * CloneKL.logRatio ε₀ (i, j) ≤ ε₀ * (((i : ℝ) - j) ^ 2 / (i + j)) := by
    intro i j h
    have h' : (j : ℝ) < i := by exact_mod_cast h
    have hj : (0 : ℝ) ≤ j := by positivity
    have h1 := CloneKL.log_le hε₀ hj h'.le (by linarith)
    calc _ ≤ ((i : ℝ) - j) * (ε₀ * (((i : ℝ) - j) / (i + j))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  rcases lt_trichotomy i j with h | h | h
  · have h1 := key j i h
    rw [CloneKL.logRatio_swap] at h1
    calc _ = ((j : ℝ) - i) * -CloneKL.logRatio ε₀ (i, j) := by ring
      _ ≤ _ := h1
      _ = _ := by rw [add_comm (j : ℝ)]; ring
  · subst h; simp
  · exact key i j h

/-- The likelihood ratio of the clone pair. -/
private lemma CloneKL.withDensity_eq {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (m : ℕ) :
    strongerCloneP ε₀ m = (strongerCloneQ ε₀ m).withDensity
      fun z => ENNReal.ofReal (Real.exp (CloneKL.logRatio ε₀ z)) := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀⟩
  have hE := Real.exp_pos ε₀
  have hE1 : 0 < Real.exp ε₀ + 1 := by linarith
  refine Measure.ext_of_singleton fun z => ?_
  rw [withDensity_apply _ (measurableSet_singleton z), lintegral_singleton,
    ← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  -- one mass, with the size-bias identity
  have hmass : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      (m + 1) * (1 / (Real.exp ε₀ + 1)) * (clonePair ε₀ w m).real {z}
        = (w * z.1 + (1 - w) * z.2) * CloneKL.mean (1 / (Real.exp ε₀ + 1)) (m + 1)
          fun i j => ({z} : Set (ℕ × ℕ)).indicator 1 (i, j) := by
    intro w hw0 hw1
    rw [← integral_indicator_one (measurableSet_singleton z), CloneKL.integral_bias hε₀ hw0 hw1,
      ← CloneKL.mean_const_mul]
    congr 1
    funext i j
    by_cases h : (i, j) = z
    · subst h; rfl
    · rw [indicator_of_notMem (by simpa using h), mul_zero, mul_zero]
  have hP := hmass (Real.exp ε₀ / (Real.exp ε₀ + 1)) (by positivity)
    ((div_le_one hE1).2 (by linarith))
  have hQ := hmass (1 / (Real.exp ε₀ + 1)) (by positivity) ((div_le_one hE1).2 (by linarith))
  rw [← strongerCloneP] at hP
  rw [← strongerCloneQ] at hQ
  have hc : ((m : ℝ) + 1) * (1 / (Real.exp ε₀ + 1)) ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ?_
  rw [hP, mul_left_comm, hQ, ← mul_assoc]
  congr 1
  have e1 : 1 - Real.exp ε₀ / (Real.exp ε₀ + 1) = 1 / (Real.exp ε₀ + 1) := by field_simp; ring
  have e2 : 1 - 1 / (Real.exp ε₀ + 1) = Real.exp ε₀ / (Real.exp ε₀ + 1) := by field_simp; ring
  rw [e1, e2]
  obtain ⟨a, b⟩ := z
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  · have h' : (0 : ℝ) < a + b := by exact_mod_cast h
    have ha : (0 : ℝ) ≤ a := by positivity
    have hb : (0 : ℝ) ≤ b := by positivity
    have h1 : 0 < Real.exp ε₀ * a + b := by
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0] at h' ⊢; linarith
      · positivity
    have h2 : 0 < a + Real.exp ε₀ * b := by
      rcases hb.eq_or_lt with h0 | h0
      · rw [← h0] at h' ⊢; linarith
      · positivity
    simp only [CloneKL.logRatio]
    rw [Real.exp_log (by positivity)]
    field_simp

/-- The mean of the log-likelihood ratio. -/
private lemma CloneKL.integral_logRatio_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (m : ℕ) :
    ∫ z, CloneKL.logRatio ε₀ z ∂(strongerCloneP ε₀ m)
      ≤ ε₀ * (Real.exp ε₀ - 1) / (2 * (m + 1)) := by
  have hE := Real.one_le_exp hε₀
  have hE1 : 0 < Real.exp ε₀ + 1 := by linarith
  have h := CloneKL.integral_bias hε₀ (w := Real.exp ε₀ / (Real.exp ε₀ + 1)) (by positivity)
    ((div_le_one hE1).2 (by linarith)) m (CloneKL.logRatio ε₀)
  rw [← strongerCloneP] at h
  set I := ∫ z, CloneKL.logRatio ε₀ z ∂(strongerCloneP ε₀ m)
  set E := Real.exp ε₀ with hEdef
  set r := 1 / (E + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 0 ≤ 1 - 2 * r := by
    have : 1 - 2 * r = (E - 1) / (E + 1) := by rw [hr]; field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) hE1.le
  have e1 : E / (E + 1) = E * r := by rw [hr]; ring
  have e2 : 1 - E / (E + 1) = r := by rw [hr]; field_simp; ring
  rw [e2, e1] at h
  -- symmetrise
  have h2 := CloneKL.mean_add r (m + 1)
    (fun i j => (E * r * i + r * j) * CloneKL.logRatio ε₀ (i, j))
    (fun i j => (E * r * j + r * i) * CloneKL.logRatio ε₀ (j, i)) 1 1
  rw [CloneKL.mean_swap r (m + 1) fun i j => (E * r * i + r * j) * CloneKL.logRatio ε₀ (i, j),
    ← h] at h2
  have h3 := CloneKL.mean_mono hr0.le hr1 (m + 1)
    (g := fun i j => 1 * ((E * r * i + r * j) * CloneKL.logRatio ε₀ (i, j))
      + 1 * ((E * r * j + r * i) * CloneKL.logRatio ε₀ (j, i)))
    (g' := fun i j => r * (E - 1) * ε₀ * (((i : ℝ) - j) ^ 2 / (i + j))) fun i j => by
      have h4 := mul_le_mul_of_nonneg_left (CloneKL.sub_mul_logRatio_le hε₀ i j)
        (mul_nonneg hr0.le (by linarith : 0 ≤ E - 1))
      rw [CloneKL.logRatio_swap ε₀ i j]
      linarith
  rw [h2, CloneKL.mean_const_mul] at h3
  have h5 : r * (E - 1) * ε₀ * CloneKL.mean r (m + 1) (fun i j => ((i : ℝ) - j) ^ 2 / (i + j))
      ≤ r * (E - 1) * ε₀ * 1 := by
    have : 0 ≤ r * (E - 1) * ε₀ := mul_nonneg (mul_nonneg hr0.le (by linarith)) hε₀
    gcongr
    exact CloneKL.mean_sq_le hr0.le hr1 m
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hr0
  linarith

end CloneKLHelpers

/-- The KL divergence of the clone pair. -/
theorem klDiv_strongerClone_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (m : ℕ) :
    klDiv (strongerCloneP ε₀ m) (strongerCloneQ ε₀ m)
      ≤ ENNReal.ofReal (ε₀ * (Real.exp ε₀ - 1) / (2 * (m + 1))) := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀⟩
  have hac : strongerCloneP ε₀ m ≪ strongerCloneQ ε₀ m := by
    rw [CloneKL.withDensity_eq hε₀ m]
    exact withDensity_absolutelyContinuous _ _
  have hllr : llr (strongerCloneP ε₀ m) (strongerCloneQ ε₀ m)
      =ᵐ[strongerCloneP ε₀ m] CloneKL.logRatio ε₀ := by
    refine hac.ae_le ?_
    have h := Measure.rnDeriv_withDensity (strongerCloneQ ε₀ m)
      (f := fun z => ENNReal.ofReal (Real.exp (CloneKL.logRatio ε₀ z))) (Measurable.of_discrete)
    rw [← CloneKL.withDensity_eq hε₀ m] at h
    filter_upwards [h] with z hz
    rw [llr, hz, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hint : Integrable (CloneKL.logRatio ε₀) (strongerCloneP ε₀ m) :=
    CloneKL.integrable_clonePair _ _ _ _
  rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 hint), integral_congr_ae hllr,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (CloneKL.integral_logRatio_le hε₀ m)

variable {𝒳 Z : Type*} [MeasurableSpace Z]

/-- Two shuffled runs on neighbouring data sets, for adaptive `ε₀`-DP local randomizers. -/
theorem klDiv_shuffleRun_le {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z)
    [∀ t d, IsMarkovKernel (R t d)]
    (hR : ∀ t h d d' S, MeasurableSet S → R t d h S ≤ ENNReal.ofReal (Real.exp ε₀) * R t d' h S)
    {m : ℕ} (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i) :
    klDiv (shuffleRun R x) (shuffleRun R y)
      ≤ ENNReal.ofReal (ε₀ * (Real.exp ε₀ - 1) / (2 * (m + 1))) := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀⟩
  exact (stronger_clone hε₀ R hR x y i₀ hxy).klDiv_le.trans (klDiv_strongerClone_le hε₀ m)

/-- The mutual information between the input of user `i₀` and an adaptive shuffled run. The inputs
of the other users are fixed. The kernel `κ` is the shuffled run as a function of the input of
user `i₀`. So the theorem assumes that this function is measurable. -/
theorem mutualInfo_shuffleRun_le [MeasurableSpace 𝒳] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z) [∀ t d, IsMarkovKernel (R t d)]
    (hR : ∀ t h d d' S, MeasurableSet S → R t d h S ≤ ENNReal.ofReal (Real.exp ε₀) * R t d' h S)
    {m : ℕ} (x : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 (Fin (m + 1) → Z)) (hκ : ∀ d, κ d = shuffleRun R (Function.update x i₀ d)) :
    mutualInfo μ κ ≤ ENNReal.ofReal (ε₀ * (Real.exp ε₀ - 1) / (2 * (m + 1))) := by
  have : IsMarkovKernel κ := ⟨fun d => by rw [hκ d]; infer_instance⟩
  -- the reference law is the run on the data set `x`
  refine mutualInfo_le_of_klDiv_le (Q := shuffleRun R x) fun d => ?_
  rw [hκ d]
  exact klDiv_shuffleRun_le hε₀ R hR _ x i₀ fun i hi => Function.update_of_ne hi _ _

end DPLean
