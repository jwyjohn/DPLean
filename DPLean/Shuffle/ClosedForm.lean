import DPLean.Shuffle.StrongerClone

/-!
# The closed-form bound for shuffling

Theorem 3.2 of Feldman, McMillan and Talwar (arXiv 2208.04591) is a closed form of their general
bound. Their errata restrict it to a class of local randomizers. With `stronger_clone` it holds
for all adaptive `ε₀`-DP local randomizers, with the original constants.

Proof idea. Let `P`, `Q` be the pair `(P₀, P₁)`, `N` the number of the symbols of the two special
types, and `U` the mean of their signs. With respect to `(P + Q) / 2` the signs are fair coins
that do not depend on `N`. The densities of `P` and `Q` are `1 ± t U`, `t = (e^ε₀ - 1) / (e^ε₀ + 1)`.
Hoeffding's inequality bounds `|U|`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DPLean

/-- The central privacy parameter of Theorem 3.2 for `n` users. -/
noncomputable def shuffleEps (ε₀ δ : ℝ) (n : ℕ) : ℝ :=
  Real.log (1 + (Real.exp ε₀ - 1)
    * (4 * √(2 * Real.log (4 / δ)) / √((Real.exp ε₀ + 1) * n) + 4 / n))

section ClosedFormHelpers

/-! ### Means over the numbers of the two special symbols

The first lemmas are private copies of the helpers of `DPLean.Shuffle.StrongerClone`. -/

/-- The binomial sum `∑ C(u, i) g(i, u - i)`. -/
private noncomputable def ClosedForm.binSum (u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal u, (u.choose ij.1 : ℝ) * g ij.1 ij.2

/-- The mean of `g(I, J)`, where `I` and `J` are the numbers of the symbols `0` and `1` among `k`
independent users; each of the two symbols has probability `r`. -/
private noncomputable def ClosedForm.mean (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k,
    (k.choose uv.1 : ℝ) * (r ^ uv.1 * (1 - 2 * r) ^ uv.2 * ClosedForm.binSum uv.1 g)

private lemma ClosedForm.binSum_succ (u : ℕ) (g : ℕ → ℕ → ℝ) :
    ClosedForm.binSum (u + 1) g
      = ClosedForm.binSum u (fun i j => g (i + 1) j)
        + ClosedForm.binSum u fun i j => g i (j + 1) := by
  rw [ClosedForm.binSum, Finset.sum_antidiagonal_choose_succ_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]

private lemma ClosedForm.binSum_add (u : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    ClosedForm.binSum u (fun i j => a * g i j + b * g' i j)
      = a * ClosedForm.binSum u g + b * ClosedForm.binSum u g' := by
  simp only [ClosedForm.binSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma ClosedForm.mean_add (r : ℝ) (k : ℕ) (g g' : ℕ → ℕ → ℝ) (a b : ℝ) :
    ClosedForm.mean r k (fun i j => a * g i j + b * g' i j)
      = a * ClosedForm.mean r k g + b * ClosedForm.mean r k g' := by
  simp only [ClosedForm.mean, ClosedForm.binSum_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma ClosedForm.mean_zero (r : ℝ) (g : ℕ → ℕ → ℝ) : ClosedForm.mean r 0 g = g 0 0 := by
  simp [ClosedForm.mean, ClosedForm.binSum]

/-- Split off one user. -/
private lemma ClosedForm.mean_succ (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    ClosedForm.mean r (k + 1) g = r * ClosedForm.mean r k (fun i j => g (i + 1) j)
      + r * ClosedForm.mean r k (fun i j => g i (j + 1)) + (1 - 2 * r) * ClosedForm.mean r k g := by
  rw [ClosedForm.mean, Finset.sum_antidiagonal_choose_succ_mul
    fun u v => r ^ u * (1 - 2 * r) ^ v * ClosedForm.binSum u g]
  have h : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose ij.2 : ℝ) = k.choose ij.1 := fun ij hij => by
    rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hij).symm]
  have h' : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.2 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2 * ClosedForm.binSum (ij.1 + 1) g)
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (k.choose ij.1 : ℝ) * (r ^ (ij.1 + 1) * (1 - 2 * r) ^ ij.2
          * (ClosedForm.binSum ij.1 (fun i j => g (i + 1) j)
            + ClosedForm.binSum ij.1 fun i j => g i (j + 1))) :=
    Finset.sum_congr rfl fun ij hij => by rw [h ij hij, ClosedForm.binSum_succ]
  rw [h']
  simp only [ClosedForm.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The size-bias identity for the first number. -/
private lemma ClosedForm.mean_fst_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    ClosedForm.mean r (k + 1) (fun i j => (i : ℝ) * g i j)
      = (k + 1) * r * ClosedForm.mean r k fun i j => g (i + 1) j := by
  induction k generalizing g with
  | zero => simp [ClosedForm.mean_succ, ClosedForm.mean_zero]
  | succ k ih =>
    have h : ClosedForm.mean r (k + 1) (fun i j => ((i + 1 : ℕ) : ℝ) * g (i + 1) j)
        = ClosedForm.mean r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
          + ClosedForm.mean r (k + 1) fun i j => g (i + 1) j := by
      have := ClosedForm.mean_add r (k + 1) (fun i j => (i : ℝ) * g (i + 1) j)
        (fun i j => g (i + 1) j) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [ClosedForm.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := ClosedForm.mean_succ r k fun i j => g (i + 1) j
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The size-bias identity for the second number. -/
private lemma ClosedForm.mean_snd_mul (r : ℝ) (k : ℕ) (g : ℕ → ℕ → ℝ) :
    ClosedForm.mean r (k + 1) (fun i j => (j : ℝ) * g i j)
      = (k + 1) * r * ClosedForm.mean r k fun i j => g i (j + 1) := by
  induction k generalizing g with
  | zero => simp [ClosedForm.mean_succ, ClosedForm.mean_zero]
  | succ k ih =>
    have h : ClosedForm.mean r (k + 1) (fun i j => ((j + 1 : ℕ) : ℝ) * g i (j + 1))
        = ClosedForm.mean r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
          + ClosedForm.mean r (k + 1) fun i j => g i (j + 1) := by
      have := ClosedForm.mean_add r (k + 1) (fun i j => (j : ℝ) * g i (j + 1))
        (fun i j => g i (j + 1)) 1 1
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext i j
      push_cast
      ring
    rw [ClosedForm.mean_succ, h, ih fun i j => g (i + 1) j, ih fun i j => g i (j + 1), ih g]
    have h2 := ClosedForm.mean_succ r k fun i j => g i (j + 1)
    push_cast
    linear_combination (-(k + 1) * r) * h2

/-- The probability of an event under `clonePair`. -/
private lemma ClosedForm.clonePair_real {ε₀ w : ℝ} (hε₀ : 0 ≤ ε₀) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (m : ℕ) (S : Set (ℕ × ℕ)) :
    (clonePair ε₀ w m).real S = ClosedForm.mean (1 / (Real.exp ε₀ + 1)) m
      fun i j => w * S.indicator 1 (i + 1, j) + (1 - w) * S.indicator 1 (i, j + 1) := by
  have he := Real.one_le_exp hε₀
  have hr : 0 ≤ 2 / (Real.exp ε₀ + 1) := by positivity
  have hr1 : 0 ≤ 1 - 2 / (Real.exp ε₀ + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hw : 0 ≤ 1 - w := by linarith
  have hind : ∀ z : ℕ × ℕ, (S.indicator (1 : ℕ × ℕ → ℝ≥0∞) z).toReal
      = S.indicator (1 : ℕ × ℕ → ℝ) z := by
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  have hfin : ∀ z : ℕ × ℕ, S.indicator (1 : ℕ × ℕ → ℝ≥0∞) z ≠ ∞ := by
    intro z
    by_cases hz : z ∈ S <;> simp [hz]
  rw [measureReal_def, clonePair]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply]
  rw [ENNReal.toReal_sum fun c _ => ENNReal.sum_ne_top.2 fun a _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hfin _),
      ENNReal.mul_ne_top (by simp) (hfin _)⟩)]
  rw [ClosedForm.mean, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (hfin _),
      ENNReal.mul_ne_top (by simp) (hfin _)⟩)]
  rw [ClosedForm.binSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hfin _))
    (ENNReal.mul_ne_top (by simp) (hfin _)), ENNReal.toReal_mul, ENNReal.toReal_mul, hind, hind,
    ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (by positivity)]
  have e1 : (2 / (Real.exp ε₀ + 1)) ^ c * (1 / 2) ^ c = (1 / (Real.exp ε₀ + 1)) ^ c := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e2 : 1 - 2 * (1 / (Real.exp ε₀ + 1)) = 1 - 2 / (Real.exp ε₀ + 1) := by ring
  rw [e2, ← e1]
  ring

/-- The mean is monotone. -/
private lemma ClosedForm.mean_mono {r : ℝ} (hr : 0 ≤ r) (hr1 : 0 ≤ 1 - 2 * r) (k : ℕ)
    {g g' : ℕ → ℕ → ℝ} (h : ∀ i j, g i j ≤ g' i j) :
    ClosedForm.mean r k g ≤ ClosedForm.mean r k g' := by
  unfold ClosedForm.mean ClosedForm.binSum
  gcongr
  exact h _ _

/-- The generating function of the two numbers. -/
private lemma ClosedForm.mean_pow (r a b : ℝ) (k : ℕ) :
    ClosedForm.mean r k (fun i j => a ^ i * b ^ j) = (r * a + r * b + (1 - 2 * r)) ^ k := by
  induction k with
  | zero => simp [ClosedForm.mean_zero]
  | succ k ih =>
    have h1 := ClosedForm.mean_add r k (fun i j => a ^ i * b ^ j) (fun _ _ => 0) a 0
    have h2 := ClosedForm.mean_add r k (fun i j => a ^ i * b ^ j) (fun _ _ => 0) b 0
    have e1 : (fun i j : ℕ => a ^ (i + 1) * b ^ j)
        = fun i j => a * (a ^ i * b ^ j) + 0 * (fun _ _ : ℕ => (0 : ℝ)) i j := by
      funext i j; ring
    have e2 : (fun i j : ℕ => a ^ i * b ^ (j + 1))
        = fun i j => b * (a ^ i * b ^ j) + 0 * (fun _ _ : ℕ => (0 : ℝ)) i j := by
      funext i j; ring
    rw [ClosedForm.mean_succ, e1, e2, h1, h2, ih]
    ring

/-- The Chernoff weight. For `u ≥ 0` it is at least `1` if `|i - j| > u (i + j)`. -/
private noncomputable def ClosedForm.tail (u : ℝ) (i j : ℕ) : ℝ :=
  Real.exp (-u ^ 2 + u) ^ i * Real.exp (-u ^ 2 - u) ^ j
    + Real.exp (-u ^ 2 - u) ^ i * Real.exp (-u ^ 2 + u) ^ j

private lemma ClosedForm.tail_nonneg (u : ℝ) (i j : ℕ) : 0 ≤ ClosedForm.tail u i j := by
  unfold ClosedForm.tail; positivity

private lemma ClosedForm.one_le_tail {u : ℝ} (hu : 0 ≤ u) {i j : ℕ}
    (h : u * (i + j) < |(i : ℝ) - j|) : 1 ≤ ClosedForm.tail u i j := by
  have key : ∀ i j : ℕ, u * (i + j) < (i : ℝ) - j →
      1 ≤ Real.exp (-u ^ 2 + u) ^ i * Real.exp (-u ^ 2 - u) ^ j := by
    intro i j h
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have := mul_le_mul_of_nonneg_left h.le hu
    nlinarith
  rcases lt_abs.1 h with h | h
  · have h1 := key i j h
    have h2 : 0 ≤ Real.exp (-u ^ 2 - u) ^ i * Real.exp (-u ^ 2 + u) ^ j := by positivity
    unfold ClosedForm.tail
    linarith
  · have h1 := key j i (by linarith)
    have h2 : 0 ≤ Real.exp (-u ^ 2 + u) ^ i * Real.exp (-u ^ 2 - u) ^ j := by positivity
    unfold ClosedForm.tail
    linarith

/-- The mean of the Chernoff weight. For `u ≥ 0` and `0 ≤ w ≤ 1` it bounds the probability of
`|i - j| > u (i + j)` under `clonePair`. The bound does not depend on the weight `w`. -/
private lemma ClosedForm.mean_tail_le {r u : ℝ} (w : ℝ) (hr : 0 ≤ r) (hr1 : 0 ≤ 1 - 2 * r)
    (hu : u ^ 2 ≤ 1 / 6) (m : ℕ) :
    ClosedForm.mean r m (fun i j => w * ClosedForm.tail u (i + 1) j
        + (1 - w) * ClosedForm.tail u i (j + 1))
      ≤ 2 * Real.exp (-(3 / 4 * (r * (m + 1 : ℕ)) * u ^ 2)) := by
  set a := Real.exp (-u ^ 2 + u) with ha
  set b := Real.exp (-u ^ 2 - u) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have e1 : (fun i j : ℕ => w * ClosedForm.tail u (i + 1) j
        + (1 - w) * ClosedForm.tail u i (j + 1))
      = fun i j => (w * a + (1 - w) * b) * (a ^ i * b ^ j)
        + (w * b + (1 - w) * a) * (b ^ i * a ^ j) := by
    funext i j
    simp only [ClosedForm.tail, ← ha, ← hb]
    ring
  rw [e1, ClosedForm.mean_add r m (fun i j => a ^ i * b ^ j) fun i j => b ^ i * a ^ j,
    ClosedForm.mean_pow, ClosedForm.mean_pow]
  -- the moment generating function of a fair sign
  have hs : a + b ≤ 2 * (1 - 3 / 8 * u ^ 2) := by
    have h1 : a + b = 2 * (Real.exp (-u ^ 2) * Real.cosh u) := by
      rw [ha, hb, Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    have h2 : Real.exp (-u ^ 2) * Real.cosh u ≤ Real.exp (-(u ^ 2 / 2)) := by
      calc _ ≤ Real.exp (-u ^ 2) * Real.exp (u ^ 2 / 2) := by
            gcongr
            exact Real.cosh_le_exp_half_sq u
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-(u ^ 2 / 2)) ≤ 1 - 3 / 8 * u ^ 2 := by
      have h4 := Real.add_one_le_exp (u ^ 2 / 2)
      have h5 : 0 ≤ u ^ 2 := sq_nonneg u
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      refine le_trans ?_ h4
      rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  set B := r * a + r * b + (1 - 2 * r) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : (a + b) / 2 ≤ B := by
    have : 0 ≤ u ^ 2 := sq_nonneg u
    rw [hB]
    nlinarith
  have h2 : B ≤ Real.exp (-(3 / 4 * r * u ^ 2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [hB]
    nlinarith
  calc _ = 2 * ((a + b) / 2 * B ^ m) := by rw [hB]; ring
    _ ≤ 2 * (B * B ^ m) := by gcongr
    _ = 2 * B ^ (m + 1) := by ring
    _ ≤ 2 * Real.exp (-(3 / 4 * r * u ^ 2)) ^ (m + 1) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring

/-- The bound for one event with a free threshold `u`. Here `r = 1 / (e^ε₀ + 1)`. -/
private lemma ClosedForm.mean_event_le {r u κ : ℝ} (hr : 0 < r) (hr1 : 0 ≤ 1 - 2 * r) (hu : 0 ≤ u)
    (hu1 : u ^ 2 ≤ 1 / 6) (hκ : 1 + 4 * (1 - 2 * r) * u ≤ κ) (m : ℕ) {g : ℕ → ℕ → ℝ}
    (hg0 : ∀ i j, 0 ≤ g i j) (hg1 : ∀ i j, g i j ≤ 1) :
    ClosedForm.mean r m (fun i j => (1 - r) * g (i + 1) j + r * g i (j + 1))
      ≤ κ * ClosedForm.mean r m (fun i j => r * g (i + 1) j + (1 - r) * g i (j + 1))
        + 2 * Real.exp (-(3 / 4 * (r * (m + 1 : ℕ)) * u ^ 2)) := by
  -- size bias
  have hbias : ∀ (w : ℝ) (f : ℕ → ℕ → ℝ),
      ClosedForm.mean r (m + 1) (fun i j => (w * i + (1 - w) * j) * f i j)
        = (m + 1) * r * ClosedForm.mean r m fun i j => w * f (i + 1) j + (1 - w) * f i (j + 1) := by
    intro w f
    have e : (fun i j : ℕ => (w * i + (1 - w) * j) * f i j)
        = fun i j : ℕ => w * ((i : ℝ) * f i j) + (1 - w) * ((j : ℝ) * f i j) := by
      funext i j; ring
    rw [e, ClosedForm.mean_add r (m + 1) (fun i j => (i : ℝ) * f i j) fun i j => (j : ℝ) * f i j,
      ClosedForm.mean_fst_mul, ClosedForm.mean_snd_mul,
      ClosedForm.mean_add r m (fun i j => f (i + 1) j) fun i j => f i (j + 1)]
    ring
  have hu2 : u ≤ 1 / 2 := by nlinarith
  -- the bound for each point
  have hpt : ∀ i j : ℕ, ((1 - r) * i + (1 - (1 - r)) * j) * g i j
      ≤ κ * ((r * i + (1 - r) * j) * g i j)
        + 1 * (((1 - r) * i + (1 - (1 - r)) * j) * ClosedForm.tail u i j) := by
    intro i j
    have hi : (0 : ℝ) ≤ i := by positivity
    have hj : (0 : ℝ) ≤ j := by positivity
    have hr2 : 0 ≤ 1 - r := by linarith
    have hP : 0 ≤ (1 - r) * i + (1 - (1 - r)) * (j : ℝ) := by
      have : 0 ≤ 1 - (1 - r) := by linarith
      positivity
    have hQ : 0 ≤ r * i + (1 - r) * (j : ℝ) := by positivity
    have hκ0 : 0 ≤ κ := by
      have : 0 ≤ 4 * (1 - 2 * r) * u := by positivity
      linarith
    rcases lt_or_ge (u * (i + j)) |(i : ℝ) - j| with h | h
    · have h1 := mul_le_mul_of_nonneg_left ((hg1 i j).trans (ClosedForm.one_le_tail hu h)) hP
      have h2 : 0 ≤ κ * ((r * i + (1 - r) * j) * g i j) := by
        have := hg0 i j
        positivity
      linarith
    · have h0 := (abs_le.1 h).2
      have h3 : (1 - r) * i + (1 - (1 - r)) * j ≤ κ * (r * i + (1 - r) * j) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hκ hQ)
        -- `t = 1 - 2 r`, `d = i - j`, `N = i + j`
        obtain ⟨t, ht⟩ : ∃ t, t = 1 - 2 * r := ⟨_, rfl⟩
        have hr3 : r = (1 - t) / 2 := by linarith
        have ht0 : 0 ≤ t := by linarith
        have ht1 : t ≤ 1 := by linarith
        rw [hr3]
        have h5 : 0 ≤ t * (u * (i + j) - (i - j)) := mul_nonneg ht0 (by linarith)
        have h6 : t * u ≤ 1 / 2 := by nlinarith
        have h7 : 0 ≤ t * u * (t * (u * (i + j) - (i - j))) := by positivity
        have h8 : 0 ≤ t * u * (i + j) * (1 / 2 - t * u) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (hg0 i j)
      have h5 := mul_nonneg hP (ClosedForm.tail_nonneg u i j)
      linarith
  have h1 := ClosedForm.mean_mono hr.le hr1 (m + 1) hpt
  rw [ClosedForm.mean_add r (m + 1) (fun i j => (r * i + (1 - r) * j) * g i j)
    fun i j => ((1 - r) * i + (1 - (1 - r)) * j) * ClosedForm.tail u i j, hbias, hbias, hbias] at h1
  have h2 := ClosedForm.mean_tail_le (1 - r) hr.le hr1 hu1 m
  have hnr : 0 < ((m : ℝ) + 1) * r := by positivity
  simp only [sub_sub_cancel] at h1 h2
  refine le_trans ?_ (add_le_add_right h2 _)
  refine le_of_mul_le_mul_left ?_ hnr
  linarith

end ClosedFormHelpers

/-- The closed form for the comparison pair. The condition is the condition
`ε₀ ≤ log (n / (8 log (2 / δ)) - 1)` of the paper. -/
theorem strongerClone_closed_form {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ}
    (hn : 8 * Real.log (2 / δ) * (Real.exp ε₀ + 1) ≤ (m + 1 : ℕ)) :
    hockeyStick (shuffleEps ε₀ δ (m + 1)) (strongerCloneP ε₀ m) (strongerCloneQ ε₀ m)
      ≤ ENNReal.ofReal δ := by
  have : Fact (0 ≤ ε₀) := ⟨hε₀⟩
  have hE := Real.one_le_exp hε₀
  set E := Real.exp ε₀ with hEdef
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; positivity
  have hE1 : 0 < E + 1 := by linarith
  set L := Real.log (2 / δ) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hLL : L ≤ Real.log (4 / δ) := Real.log_le_log (by positivity) (by gcongr; norm_num)
  -- the threshold
  set u := √(4 * L * (E + 1) / (3 * n)) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 4 * L * (E + 1) / (3 * n) := Real.sq_sqrt (by positivity)
  have hu1 : u ^ 2 ≤ 1 / 6 := by
    rw [hu2, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the exponent
  set K := 4 * √(2 * Real.log (4 / δ)) / √((E + 1) * n) + 4 / n with hK
  have hK0 : 0 ≤ K := by positivity
  have hexp : Real.exp (shuffleEps ε₀ δ (m + 1)) = 1 + (E - 1) * K := by
    rw [shuffleEps, Real.exp_log]
    have : 0 ≤ (E - 1) * K := mul_nonneg (by linarith) hK0
    linarith
  have hr : 0 < 1 / (E + 1) := by positivity
  have hr2 : 1 - 2 * (1 / (E + 1)) = (E - 1) * (1 / (E + 1)) := by field_simp; ring
  have hr1 : 0 ≤ 1 - 2 * (1 / (E + 1)) := by
    rw [hr2]; exact mul_nonneg (by linarith) hr.le
  have hκ : 1 + 4 * (1 - 2 * (1 / (E + 1))) * u ≤ 1 + (E - 1) * K := by
    have h1 : 4 * (1 / (E + 1)) * u ≤ K := by
      have h2 : 1 / (E + 1) * u ≤ √(2 * Real.log (4 / δ)) / √((E + 1) * n) := by
        rw [← Real.sqrt_div (by linarith)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, hu2, div_pow, one_pow]
        have e : 1 / (E + 1) ^ 2 * (4 * L * (E + 1) / (3 * n)) = 4 / 3 * L / ((E + 1) * n) := by
          field_simp
        rw [e]
        gcongr
        linarith
      have h3 : 0 ≤ 4 / n := by positivity
      rw [hK, mul_div_assoc]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ E - 1)
    rw [hr2]
    linarith
  -- the tail is `δ`
  have hδ2 : 2 * Real.exp (-(3 / 4 * (1 / (E + 1) * n) * u ^ 2)) = δ := by
    have e : 3 / 4 * (1 / (E + 1) * n) * u ^ 2 = L := by
      rw [hu2]; field_simp
    rw [e, Real.exp_neg, hL, Real.exp_log (by positivity)]
    field_simp
  refine hockeyStick_le_iff.2 (indist_approx_iff.2 fun S _ => ?_)
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) hδ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : E / (E + 1) = 1 - 1 / (E + 1) := by field_simp; ring
  have hr3 : 1 / (E + 1) ≤ 1 := by linarith
  rw [hexp, strongerCloneP, strongerCloneQ, ← hEdef, hw,
    ClosedForm.clonePair_real hε₀ (by linarith) (by linarith),
    ClosedForm.clonePair_real hε₀ hr.le hr3, ← hEdef]
  have h := ClosedForm.mean_event_le hr hr1 hu0 hu1 hκ m
    (g := fun i j => S.indicator 1 (i, j))
    (fun i j => indicator_nonneg (fun _ _ => zero_le_one) _)
    (fun i j => indicator_le_self' (fun _ _ => zero_le_one) _)
  rw [hδ2] at h
  simpa only [sub_sub_cancel] using h

/-- **Theorem 3.2 of arXiv 2208.04591 for all local randomizers.** The shuffled run of `n = m + 1`
users with adaptive `ε₀`-DP local randomizers is `(shuffleEps ε₀ δ n, δ)`-DP. The hypotheses are
symmetric in `x` and `y`, so the bound holds in both directions. -/
theorem shuffle_closed_form {𝒳 Z : Type*} [MeasurableSpace Z] {ε₀ δ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (R : ∀ t : ℕ, 𝒳 → Kernel (Fin t → Z) Z)
    [∀ t d, IsMarkovKernel (R t d)]
    (hR : ∀ t h d d' S, MeasurableSet S → R t d h S ≤ ENNReal.ofReal (Real.exp ε₀) * R t d' h S)
    {m : ℕ} (hn : 8 * Real.log (2 / δ) * (Real.exp ε₀ + 1) ≤ (m + 1 : ℕ))
    (x y : Fin (m + 1) → 𝒳) (i₀ : Fin (m + 1)) (hxy : ∀ i, i ≠ i₀ → x i = y i) :
    hockeyStick (shuffleEps ε₀ δ (m + 1)) (shuffleRun R x) (shuffleRun R y)
      ≤ ENNReal.ofReal δ :=
  (stronger_clone hε₀ R hR x y i₀ hxy _).trans (strongerClone_closed_form hε₀ hδ hδ1 hn)

end DPLean
