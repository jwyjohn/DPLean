import DPLean.Allocation.ScalarCurvature

/-!
# The convex order of the shift and the Rényi moment of a Gaussian mixture

One step of DP-SGD adds Gaussian noise to a sum of clipped gradients. For one protected unit (a record, a user, a patient) the output is
`V + Z`: `Z` is the noise, and `V` is the random shift that the unit causes. The noise is independent of the shift (without
independence the law of `V` does not give the law of `V + Z`). The law of `V` depends on the sampler. In units of the
noise, the likelihood ratio of `V + Z` against `Z` at the point `z` is `mixRatio w v z = ∑ i, w i * exp (v i * z - v i ^ 2 / 2)`, where
the shift takes the value `v i` with the probability `w i`. For an order `α > 1` the Rényi divergence is
`log (mixMoment w v α) / (α - 1)`. At the order `1` each moment is `1`; the Kullback–Leibler divergence is `mixEntropy`.

The main theorem `mixMoment_le_of_convexLE`: if the shift `V` is smaller than the shift `V'` in the convex order, then the moment of
`V` is at most the moment of `V'`, for each real order `α ≥ 1`. `mixEntropy_le_of_convexLE` is the same for the Kullback–Leibler
divergence. The corollaries compare batch sizes and the samplers for a user with several records. In the corollaries for a user,
the shift is a number `J` of selected records times one common scalar contribution; they say nothing about records with different
gradients. The corollaries are stated for moments; their forms for `mixEntropy` are in `DPLean.Sampling.ConvexOrderKL`.

The theorems of this file are about the remove direction `D (V + Z ‖ Z)`. They are false for the orders below `1`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The convex order of two laws with finite support on the real line. The first law has the weight `w i` at the point `v i`. The
second law has the weight `w' j` at the point `v' j`. The first law is smaller if each convex function has a smaller or equal mean
under it. The definition does not check that the weights are probabilities. -/
def ConvexLE (w v : ι → ℝ) (w' v' : κ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → ∑ i, w i * f (v i) ≤ ∑ j, w' j * f (v' j)

/-- The likelihood ratio at `z` of a Gaussian with a random shift against the Gaussian without a shift. The noise is standard; the
shift is `v i` with the probability `w i`. -/
noncomputable def mixRatio (w v : ι → ℝ) (z : ℝ) : ℝ := ∑ i, w i * stepRatio (v i) z

/-- The moment of the order `α` of `mixRatio` under the standard Gaussian law. For probabilities `w` and `α > 1`, the Rényi divergence
of the order `α` of the shifted mixture from the noise is `log (mixMoment w v α) / (α - 1)`. -/
noncomputable def mixMoment (w v : ι → ℝ) (α : ℝ) : ℝ := ∫ z, mixRatio w v z ^ α ∂(gaussianReal 0 1)

/-- The entropy form (the order `1`): for probabilities `w` this is the Kullback–Leibler divergence of the shifted mixture from the
noise. -/
noncomputable def mixEntropy (w v : ι → ℝ) : ℝ :=
  ∫ z, mixRatio w v z * Real.log (mixRatio w v z) ∂(gaussianReal 0 1)

/-! ### Helper lemmas: growth, Gaussian shift, convexity -/

/-- Continuous with at most exponential growth. Such a function is integrable for the Gaussian law. -/
private def ExpGrowth (F : ℝ → ℝ) : Prop :=
  Continuous F ∧ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ z, |F z| ≤ C * Real.exp (c * |z|)

private lemma ExpGrowth.integrable {F : ℝ → ℝ} (h : ExpGrowth F) : Integrable F (gaussianReal 0 1) := by
  obtain ⟨hF, C, c, _, _, hb⟩ := h
  have h1 : Integrable (fun z : ℝ => Real.exp (c * |z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun z : ℝ => z) (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  exact (h1.const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hb)

private lemma ExpGrowth.const (k : ℝ) : ExpGrowth (fun _ => k) :=
  ⟨continuous_const, |k|, 0, abs_nonneg k, le_rfl, fun z => by simp⟩

private lemma ExpGrowth.add {F G : ℝ → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun z => F z + G z) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := hF
  obtain ⟨hG, D, d, hD, hd, hb'⟩ := hG
  refine ⟨hF.add hG, C + D, c + d, by positivity, by positivity, fun z => ?_⟩
  have e1 : Real.exp (c * |z|) ≤ Real.exp ((c + d) * |z|) := by gcongr; linarith
  have e2 : Real.exp (d * |z|) ≤ Real.exp ((c + d) * |z|) := by gcongr; linarith
  calc |F z + G z| ≤ |F z| + |G z| := abs_add_le _ _
    _ ≤ C * Real.exp ((c + d) * |z|) + D * Real.exp ((c + d) * |z|) :=
        add_le_add ((hb z).trans (by gcongr)) ((hb' z).trans (by gcongr))
    _ = _ := by ring

private lemma ExpGrowth.mul {F G : ℝ → ℝ} (hF : ExpGrowth F) (hG : ExpGrowth G) :
    ExpGrowth (fun z => F z * G z) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := hF
  obtain ⟨hG, D, d, hD, hd, hb'⟩ := hG
  refine ⟨hF.mul hG, C * D, c + d, by positivity, by positivity, fun z => ?_⟩
  calc |F z * G z| = |F z| * |G z| := abs_mul _ _
    _ ≤ (C * Real.exp (c * |z|)) * (D * Real.exp (d * |z|)) :=
        mul_le_mul (hb z) (hb' z) (abs_nonneg _) (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

omit [Fintype ι] in
private lemma ExpGrowth.sum {F : ι → ℝ → ℝ} (h : ∀ i, ExpGrowth (F i)) (s : Finset ι) :
    ExpGrowth (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpGrowth.const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private lemma ExpGrowth.rpow {F : ℝ → ℝ} (h : ExpGrowth F) (h0 : ∀ z, 0 ≤ F z) {β : ℝ} (hβ : 0 ≤ β) :
    ExpGrowth (fun z => F z ^ β) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := h
  refine ⟨hF.rpow_const fun _ => Or.inr hβ, C ^ β, c * β, by positivity, by positivity, fun z => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (h0 z) β)]
  calc F z ^ β ≤ (C * Real.exp (c * |z|)) ^ β :=
        Real.rpow_le_rpow (h0 z) ((le_abs_self _).trans (hb z)) hβ
    _ = _ := by
        rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

private lemma ExpGrowth.shift {F : ℝ → ℝ} (h : ExpGrowth F) (u : ℝ) : ExpGrowth (fun z => F (z + u)) := by
  obtain ⟨hF, C, c, hC, hc, hb⟩ := h
  refine ⟨by fun_prop, C * Real.exp (c * |u|), c, by positivity, hc, fun z => (hb _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  rw [add_comm |u|]; exact abs_add_le z u

private lemma stepRatio_growth (a : ℝ) : ExpGrowth (stepRatio a) := by
  refine ⟨by unfold stepRatio; fun_prop, 1, |a|, zero_le_one, abs_nonneg a, fun z => ?_⟩
  rw [stepRatio, abs_of_pos (Real.exp_pos _), one_mul, ← abs_mul]
  exact Real.exp_le_exp.2 (by nlinarith [le_abs_self (a * z), sq_nonneg a])

private lemma mixRatio_growth (w v : ι → ℝ) : ExpGrowth (mixRatio w v) :=
  ExpGrowth.sum (fun i => (ExpGrowth.const (w i)).mul (stepRatio_growth (v i))) univ

private lemma mixRatio_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (z : ℝ) : 0 ≤ mixRatio w v z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le

private lemma le_mixRatio {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (i : ι) (z : ℝ) :
    w i * stepRatio (v i) z ≤ mixRatio w v z :=
  Finset.single_le_sum (f := fun i => w i * stepRatio (v i) z)
    (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (mem_univ i)

private lemma mixRatio_pos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) {i : ι} (hi : 0 < w i) (z : ℝ) :
    0 < mixRatio w v z :=
  (mul_pos hi (Real.exp_pos _)).trans_le (le_mixRatio hw v i z)

/-- The Gaussian shift: the density `stepRatio u` moves the standard Gaussian by `u`. -/
private lemma integral_mul_stepRatio (F : ℝ → ℝ) (u : ℝ) :
    ∫ z, F z * stepRatio u z ∂(gaussianReal 0 1) = ∫ z, F (z + u) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (μ := volume) (fun x => gaussianPDFReal 0 1 x • (F x * stepRatio u x)) u]
  congr 1 with z
  have : gaussianPDFReal 0 1 (z + u) * stepRatio u (z + u) = gaussianPDFReal 0 1 z := by
    simp only [gaussianPDFReal, stepRatio]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  simp only [smul_eq_mul]
  rw [← this]; ring

private lemma integral_mul_mixRatio {F : ℝ → ℝ} (hF : ExpGrowth F) (w v : ι → ℝ) :
    ∫ z, F z * mixRatio w v z ∂(gaussianReal 0 1) = ∑ i, w i * ∫ z, F (z + v i) ∂(gaussianReal 0 1) := by
  have e : ∀ z, F z * mixRatio w v z = ∑ i, w i * (F z * stepRatio (v i) z) := fun z => by
    rw [mixRatio, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => ((hF.mul (stepRatio_growth (v i))).integrable).const_mul _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_mul_stepRatio]

/-- The convex order, applied to the mean of a convex function under the shifted Gaussian law. -/
private lemma integral_mul_mixRatio_le {w v : ι → ℝ} {w' v' : κ → ℝ} (h : ConvexLE w v w' v') {F : ℝ → ℝ}
    (hF : ExpGrowth F) (hc : ConvexOn ℝ Set.univ F) :
    ∫ z, F z * mixRatio w v z ∂(gaussianReal 0 1) ≤ ∫ z, F z * mixRatio w' v' z ∂(gaussianReal 0 1) := by
  rw [integral_mul_mixRatio hF, integral_mul_mixRatio hF]
  refine h (fun u => ∫ z, F (z + u) ∂(gaussianReal 0 1)) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hF.shift x).integrable.const_mul a) ((hF.shift y).integrable.const_mul b)]
  refine integral_mono (hF.shift _).integrable
    (((hF.shift x).integrable.const_mul a).add ((hF.shift y).integrable.const_mul b)) fun z => ?_
  have h1 := hc.2 (Set.mem_univ (z + x)) (Set.mem_univ (z + y)) ha hb hab
  simp only [smul_eq_mul] at h1
  have e : a * (z + x) + b * (z + y) = z + (a * x + b * y) := by linear_combination z * hab
  rwa [e] at h1

/-- The likelihood ratio of the mixture is log-convex (Hölder's inequality). -/
private lemma convexOn_log_mixRatio {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) (hpos : ∀ z, 0 < mixRatio w v z) :
    ConvexOn ℝ Set.univ (fun z => Real.log (mixRatio w v z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set A := Real.log (mixRatio w v x) with hA
  set B := Real.log (mixRatio w v y) with hB
  rw [Real.log_le_iff_le_exp (hpos _)]
  have eA : mixRatio w v x * Real.exp (-A) = 1 := by
    rw [Real.exp_neg, hA, Real.exp_log (hpos x), mul_inv_cancel₀ (hpos x).ne']
  have eB : mixRatio w v y * Real.exp (-B) = 1 := by
    rw [Real.exp_neg, hB, Real.exp_log (hpos y), mul_inv_cancel₀ (hpos y).ne']
  have key : mixRatio w v (a * x + b * y) * Real.exp (-(a * A + b * B))
      ≤ a * (mixRatio w v x * Real.exp (-A)) + b * (mixRatio w v y * Real.exp (-B)) := by
    simp only [mixRatio, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := convexOn_exp.2 (Set.mem_univ (v i * x - v i ^ 2 / 2 + -A))
      (Set.mem_univ (v i * y - v i ^ 2 / 2 + -B)) ha hb hab
    simp only [smul_eq_mul] at h1
    have e : a * (v i * x - v i ^ 2 / 2 + -A) + b * (v i * y - v i ^ 2 / 2 + -B)
        = v i * (a * x + b * y) - v i ^ 2 / 2 + -(a * A + b * B) := by
      linear_combination (-(v i ^ 2 / 2)) * hab
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
    simp only [stepRatio]
    linarith
  rw [eA, eB, mul_one, mul_one, hab, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at key
  exact key

private lemma convexOn_mixRatio_rpow {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun z => mixRatio w v z ^ β) := by
  by_cases h : ∃ i, 0 < w i
  · obtain ⟨i, hi⟩ := h
    have hpos := mixRatio_pos hw v hi
    have h1 := (convexOn_log_mixRatio hw v hpos).smul hβ
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
    have h2 := h1.2 hx hy ha hb hab
    have h3 := convexOn_exp.2 (Set.mem_univ (β * Real.log (mixRatio w v x)))
      (Set.mem_univ (β * Real.log (mixRatio w v y))) ha hb hab
    simp only [smul_eq_mul] at h2 h3 ⊢
    simp only [Real.rpow_def_of_pos (hpos _), mul_comm (Real.log _) β]
    exact (Real.exp_le_exp.2 h2).trans h3
  · have h0 : ∀ i, w i = 0 := fun i => le_antisymm (not_lt.1 fun hi => h ⟨i, hi⟩) (hw i)
    have : (fun z => mixRatio w v z ^ β) = fun _ => (0 : ℝ) ^ β := by
      funext z; simp [mixRatio, h0]
    rw [this]; exact convexOn_const _ convex_univ

/-- The tangent inequality for a real power. -/
private lemma rpow_tangent {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 1 ≤ α) :
    x ^ α + (α * x ^ (α - 1) * y - α * x ^ (α - 1) * x) ≤ y ^ α := by
  rcases hx.eq_or_lt with rfl | hx
  · rcases hα.eq_or_lt with rfl | hα
    · simp
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simpa using Real.rpow_nonneg hy α
  · have h := one_add_mul_self_le_rpow_one_add (s := y / x - 1) (by have := div_nonneg hy hx.le; linarith) hα
    rw [add_sub_cancel, Real.div_rpow hy hx.le, le_div_iff₀ (Real.rpow_pos_of_pos hx α)] at h
    have e : x ^ α = x ^ (α - 1) * x := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    refine le_trans (le_of_eq ?_) h
    rw [e]; field_simp

/-- The tangent inequality for `x log x`. -/
private lemma mul_log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log x + ((1 + Real.log x) * y - (1 + Real.log x) * x) ≤ y * Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  have e : y * (x / y - 1) = x - y := by field_simp
  rw [e] at h2
  linarith

private lemma log_mixRatio_growth {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (v : ι → ℝ) {i : ι} (hi : 0 < w i) :
    ExpGrowth (fun z => Real.log (mixRatio w v z)) := by
  have hpos := mixRatio_pos hw v hi
  have hinv : ExpGrowth (fun z => mixRatio w v z + (w i)⁻¹ * (Real.exp (v i ^ 2) * stepRatio (-v i) z)) :=
    (mixRatio_growth w v).add ((ExpGrowth.const _).mul ((ExpGrowth.const _).mul (stepRatio_growth _)))
  obtain ⟨_, C, c, hC, hc, hb⟩ := hinv
  refine ⟨(mixRatio_growth w v).1.log fun z => (hpos z).ne', C, c, hC, hc, fun z => ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (hb z))
  have e : (w i)⁻¹ * (Real.exp (v i ^ 2) * stepRatio (-v i) z) = (w i * stepRatio (v i) z)⁻¹ := by
    rw [mul_inv, stepRatio, stepRatio, ← Real.exp_add, ← Real.exp_neg]; congr 2; ring
  have h1 : (mixRatio w v z)⁻¹ ≤ (w i)⁻¹ * (Real.exp (v i ^ 2) * stepRatio (-v i) z) := by
    rw [e]; exact inv_anti₀ (mul_pos hi (Real.exp_pos _)) (le_mixRatio hw v i z)
  have h2 := Real.log_le_sub_one_of_pos (hpos z)
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 (hpos z))
  rw [Real.log_inv] at h3
  have h4 := hpos z
  have h5 := inv_pos.2 h4
  rw [abs_le]; constructor <;> linarith

private lemma exists_pos_of_sum_eq_one {w : ι → ℝ} (hw1 : ∑ i, w i = 1) : ∃ i, 0 < w i := by
  by_contra h
  push Not at h
  have := Finset.sum_nonpos fun i (_ : i ∈ univ) => h i
  linarith

/-- The binomial weights sum to `1`. -/
private lemma binomial_sum (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ K)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using h

/-- The mean of the binomial law. -/
private lemma binomial_mean (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j) * ((j : ℕ) : ℝ) = K * p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ K)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun j _ => by ring

/-- Jensen's inequality for two points, without a division. -/
private lemma convexOn_two {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {p q x y m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hm : (p + q) * m = p * x + q * y) : (p + q) * g m ≤ p * g x + q * g y := by
  have h := hg.2 (Set.mem_univ x) (Set.mem_univ y) (div_nonneg hp hpq.le) (div_nonneg hq hpq.le)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e : p / (p + q) * x + q / (p + q) * y = m := by field_simp; linarith
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hpq.le
  have e2 : (p + q) * (p / (p + q) * g x + q / (p + q) * g y) = p * g x + q * g y := by field_simp
  rwa [e2] at h2

/-- A convex function is above the line through `n` and `n + 1` at each integer. -/
private lemma chord_le {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (n j : ℤ) :
    g n + ((j : ℝ) - n) * (g (n + 1) - g n) ≤ g j := by
  rcases le_or_gt j n with h | h
  · have h' : (j : ℝ) ≤ n := by exact_mod_cast h
    have := convexOn_two hg (p := 1) (q := (n : ℝ) - j) (x := j) (y := n + 1) (m := n) zero_le_one
      (by linarith) (by linarith) (by ring)
    linarith
  · have h' : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
    have := convexOn_two hg (p := (j : ℝ) - n - 1) (q := 1) (x := n) (y := j) (m := n + 1) (by linarith)
      zero_le_one (by linarith) (by ring)
    linarith

private lemma convexOn_comp_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a : ℝ) :
    ConvexOn ℝ Set.univ (fun t => f (a * t)) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  have h := hf.2 (Set.mem_univ (a * x)) (Set.mem_univ (a * y)) hp hq hpq
  simp only [smul_eq_mul] at h ⊢
  have e : a * (p * x + q * y) = p * (a * x) + q * (a * y) := by ring
  rwa [e]

/-! ### The convex order -/

/-- A mean-preserving kernel gives the convex order: move the mass at `v i` to the points `v' j` with the weights `K i j`, and keep
the mean. -/
theorem convexLE_of_kernel {w v : ι → ℝ} {w' v' : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (K : ι → κ → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hK1 : ∀ i, ∑ j, K i j = 1) (hmarg : ∀ j, ∑ i, w i * K i j = w' j) (hmean : ∀ i, ∑ j, K i j * v' j = v i) :
    ConvexLE w v w' v' := by
  intro f hf
  calc ∑ i, w i * f (v i) ≤ ∑ i, w i * ∑ j, K i j * f (v' j) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        have h := hf.map_sum_le (t := univ) (w := K i) (p := v') (fun j _ => hK i j) (hK1 i)
          (fun _ _ => Set.mem_univ _)
        simpa only [smul_eq_mul, hmean i] using h
    _ = ∑ j, ∑ i, w i * K i j * f (v' j) := by
        simp only [Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ j, w' j * f (v' j) :=
        Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hmarg j]

/-- The point mass at the mean is the smallest law in the convex order. -/
theorem convexLE_mean {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ConvexLE (fun _ : Unit => (1 : ℝ)) (fun _ => ∑ i, w i * v i) w v := by
  intro f hf
  have h := hf.map_sum_le (t := univ) (w := w) (p := v) (fun i _ => hw i) hw1 (fun _ _ => Set.mem_univ _)
  simpa using h

/-! ### The main theorem -/

/-- **The convex order of the shift gives the order of the Rényi moments.** For each real order `α ≥ 1`: if the shift `(w, v)` is
smaller than the shift `(w', v')` in the convex order, then its moment is smaller or equal. -/
theorem mixMoment_le_of_convexLE {w v : ι → ℝ} {w' v' : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ j, 0 ≤ w' j)
    (h : ConvexLE w v w' v') {α : ℝ} (hα : 1 ≤ α) : mixMoment w v α ≤ mixMoment w' v' α := by
  have hβ : 0 ≤ α - 1 := by linarith
  have hα0 : 0 ≤ α := by linarith
  have hL := mixRatio_growth w v
  have hL' := mixRatio_growth w' v'
  have h0 := mixRatio_nonneg hw v
  have h0' := mixRatio_nonneg hw' v'
  -- the tangent slope is convex in `z`
  have hF : ExpGrowth (fun z => α * mixRatio w v z ^ (α - 1)) := (ExpGrowth.const α).mul (hL.rpow h0 hβ)
  have hc : ConvexOn ℝ Set.univ (fun z => α * mixRatio w v z ^ (α - 1)) :=
    (convexOn_mixRatio_rpow hw v hβ).smul hα0
  have key := integral_mul_mixRatio_le h hF hc
  have i1 := (hL.rpow h0 hα0).integrable
  have i2 := (hF.mul hL').integrable
  have i3 := (hF.mul hL).integrable
  have hm := integral_mono (i1.add (i2.sub i3)) (hL'.rpow h0' hα0).integrable
    fun z => rpow_tangent (h0 z) (h0' z) hα
  rw [integral_add' i1 (i2.sub i3), integral_sub' i2 i3] at hm
  unfold mixMoment
  linarith

/-- The same theorem for the Kullback–Leibler divergence (the order `1`). -/
theorem mixEntropy_le_of_convexLE {w v : ι → ℝ} {w' v' : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hw' : ∀ j, 0 ≤ w' j)
    (hw1' : ∑ j, w' j = 1) (h : ConvexLE w v w' v') : mixEntropy w v ≤ mixEntropy w' v' := by
  obtain ⟨i, hi⟩ := exists_pos_of_sum_eq_one hw1
  obtain ⟨j, hj⟩ := exists_pos_of_sum_eq_one hw1'
  have hL := mixRatio_growth w v
  have hL' := mixRatio_growth w' v'
  have h0 := mixRatio_pos hw v hi
  have h0' := mixRatio_pos hw' v' hj
  have hF : ExpGrowth (fun z => 1 + Real.log (mixRatio w v z)) :=
    (ExpGrowth.const 1).add (log_mixRatio_growth hw v hi)
  have hc : ConvexOn ℝ Set.univ (fun z => 1 + Real.log (mixRatio w v z)) :=
    (convexOn_const 1 convex_univ).add (convexOn_log_mixRatio hw v h0)
  have key := integral_mul_mixRatio_le h hF hc
  have i1 := (hL.mul (log_mixRatio_growth hw v hi)).integrable
  have i2 := (hF.mul hL').integrable
  have i3 := (hF.mul hL).integrable
  have hm := integral_mono (i1.add (i2.sub i3)) (hL'.mul (log_mixRatio_growth hw' v' hj)).integrable
    fun z => mul_log_tangent (h0 z) (h0' z)
  rw [integral_add' i1 (i2.sub i3), integral_sub' i2 i3] at hm
  unfold mixEntropy
  linarith

/-- The value for a shift without randomness. -/
theorem mixMoment_unit (m α : ℝ) :
    mixMoment (fun _ : Unit => (1 : ℝ)) (fun _ => m) α = Real.exp (α * (α - 1) * m ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (α * m)
  simp only [mgf, id] at h
  have e : ∀ z, mixRatio (fun _ : Unit => (1 : ℝ)) (fun _ => m) z ^ α
      = Real.exp (-(α * m ^ 2 / 2)) * Real.exp (α * m * z) := fun z => by
    simp only [mixRatio, Finset.univ_unique, Finset.sum_singleton, one_mul, stepRatio]
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp only [mixMoment, e]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1; push_cast; ring

/-- **A floor for each sampler.** The moment of a random shift is at least the moment of the constant shift with the same mean. So no
sampler has a Rényi curve below the Gaussian mechanism with the mean shift. -/
theorem exp_le_mixMoment {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {α : ℝ} (hα : 1 ≤ α) :
    Real.exp (α * (α - 1) * (∑ i, w i * v i) ^ 2 / 2) ≤ mixMoment w v α := by
  rw [← mixMoment_unit]
  exact mixMoment_le_of_convexLE (fun _ => zero_le_one) hw (convexLE_mean hw hw1) hα

/-! ### Poisson sampling: a larger batch at the same ratio of noise to batch -/

/-- The moment of a two-point shift is the moment of one Poisson step. -/
theorem mixMoment_bool (a α r : ℝ) :
    mixMoment (fun b : Bool => if b then r else 1 - r) (fun b => if b then a else 0) α = stepMoment a α r := by
  unfold mixMoment stepMoment
  congr 1 with z
  congr 1
  simp [mixRatio, stepRatio]; ring

/-- **A larger batch is never worse at a fixed ratio of noise to batch.** The sampling rate is `q` and the noise multiplier is
`σ = c q`, so the signal is `a = 1 / (c q)`. For each real order `α ≥ 1` the moment of one step does not increase when `q` grows. -/
theorem stepMoment_le_of_rate_le {c q₁ q₂ α : ℝ} (hc : 0 < c) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) (hα : 1 ≤ α) :
    stepMoment (1 / (c * q₂)) α q₂ ≤ stepMoment (1 / (c * q₁)) α q₁ := by
  have hq₂0 : 0 < q₂ := hq₁.trans_le hq
  rw [← mixMoment_bool, ← mixMoment_bool]
  refine mixMoment_le_of_convexLE ?_ ?_ ?_ hα
  · rintro (_ | _) <;> simp <;> linarith
  · rintro (_ | _) <;> simp <;> linarith
  intro f hf
  have h := convexOn_two hf (p := q₁) (q := q₂ - q₁) (x := 1 / (c * q₁)) (y := 0) (m := 1 / (c * q₂))
    hq₁.le (by linarith) (by linarith) (by field_simp; ring)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  linarith

/-- The same for `T` independent steps: a ratio of noise to batch that is enough for the smaller batch and the budget `B` is enough
for the larger batch. -/
theorem stepMoment_pow_le_of_rate_le {c q₁ q₂ α B : ℝ} (hc : 0 < c) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : q₂ ≤ 1) (hα : 1 ≤ α)
    (T : ℕ) (h : stepMoment (1 / (c * q₁)) α q₁ ^ T ≤ B) : stepMoment (1 / (c * q₂)) α q₂ ^ T ≤ B := by
  exact (pow_le_pow_left₀ (stepMoment_nonneg _ _ ⟨(hq₁.trans_le hq).le, hq₂⟩)
    (stepMoment_le_of_rate_le hc hq₁ hq hq₂ hα) T).trans h

/-! ### A user with several records -/

/-- **The worst sampler takes all the records together.** A user has `k` records. `J i` is the number of the records in the batch in
the case `i`, and the mean of `J` is `k p`. The signal of one record is `a`. Then the moment is at most the moment of the sampler
that takes all `k` records with the probability `p`. -/
theorem mixMoment_le_all_together {w J : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {k p a α : ℝ} (hk : 0 < k)
    (hJ : ∀ i, 0 ≤ J i ∧ J i ≤ k) (hmean : ∑ i, w i * J i = k * p) (hα : 1 ≤ α) :
    mixMoment w (fun i => a * J i) α ≤ stepMoment (a * k) α p := by
  have hp : 0 ≤ p := by
    have : 0 ≤ k * p := hmean ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hJ i).1
    exact nonneg_of_mul_nonneg_right this hk
  have hp1 : p ≤ 1 := by
    have : k * p ≤ k * 1 := by
      rw [← hmean, ← hw1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hw i, (hJ i).2]
    exact le_of_mul_le_mul_left this hk
  rw [← mixMoment_bool]
  refine mixMoment_le_of_convexLE hw ?_ ?_ hα
  · rintro (_ | _) <;> simp <;> linarith
  intro f hf
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  refine le_of_mul_le_mul_left ?_ hk
  calc k * ∑ i, w i * f (a * J i)
      ≤ ∑ i, (w i * J i * f (a * k) + (k * w i - w i * J i) * f 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h := convexOn_two hf (p := J i) (q := k - J i) (x := a * k) (y := 0) (m := a * J i)
          (hJ i).1 (by linarith [(hJ i).2]) (by linarith) (by ring)
        have := mul_le_mul_of_nonneg_left h (hw i)
        linarith
    _ = k * (p * f (a * k) + (1 - p) * f 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hmean, hw1]
        ring

/-- **The best sampler spreads the records.** If the number `J` of the records in the batch is an integer with the mean `n + θ`,
`0 ≤ θ ≤ 1`, then the moment is at least the moment of the sampler that takes `n + 1` records with the probability `θ` and `n` records
otherwise. -/
theorem two_point_le_mixMoment {w : ι → ℝ} {J : ι → ℤ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {n : ℤ} {θ a α : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hmean : ∑ i, w i * (J i : ℝ) = n + θ) (hα : 1 ≤ α) :
    mixMoment (fun b : Bool => if b then θ else 1 - θ) (fun b => if b then a * (n + 1) else a * n) α
      ≤ mixMoment w (fun i => a * (J i : ℝ)) α := by
  refine mixMoment_le_of_convexLE ?_ hw ?_ hα
  · rintro (_ | _) <;> simp <;> linarith
  intro f hf
  have hg := convexOn_comp_mul hf a
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  calc θ * f (a * (n + 1)) + (1 - θ) * f (a * n)
      = ∑ i, w i * (f (a * n) + ((J i : ℝ) - n) * (f (a * (n + 1)) - f (a * n))) := by
        have e : ∀ i, w i * (f (a * n) + ((J i : ℝ) - n) * (f (a * (n + 1)) - f (a * n)))
            = w i * (f (a * n) - n * (f (a * (n + 1)) - f (a * n)))
              + w i * (J i : ℝ) * (f (a * (n + 1)) - f (a * n)) := fun i => by ring
        simp only [e]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, hmean]
        ring
    _ ≤ ∑ i, w i * f (a * (J i : ℝ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord_le hg n (J i)) (hw i)

/-- **Example-level sampling against user-level sampling.** Example-level sampling takes each of the `K` records of the user with the
probability `p`, and the noise is `K` times larger, so one record has the signal `a / K`. User-level sampling takes the user with the
probability `p` and the signal `a`. For each real order `α ≥ 1` the moment of example-level sampling is smaller or equal. -/
theorem binomial_mixMoment_le (K : ℕ) (hK : 0 < K) {p a α : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hα : 1 ≤ α) :
    mixMoment (fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
      (fun j : Fin (K + 1) => a / K * (j : ℕ)) α ≤ stepMoment a α p := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1p : 0 ≤ 1 - p := by linarith
  have h := mixMoment_le_all_together
    (w := fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
    (J := fun j => ((j : ℕ) : ℝ)) (fun j => by positivity) (binomial_sum K p) (a := a / K) hK'
    (fun j => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩) (binomial_mean K p) hα
  rwa [div_mul_cancel₀ _ hK'.ne'] at h

/-- **One random record is better than independent sampling.** For `K p ≤ 1`: take one record of the user with the probability `K p`.
Its moment is at most the moment of independent sampling of the `K` records with the probability `p` each, at the same noise. -/
theorem stepMoment_le_binomial_mixMoment (K : ℕ) {p a α : ℝ} (hp : 0 ≤ p) (hKp : K * p ≤ 1) (hα : 1 ≤ α) :
    stepMoment a α (K * p)
      ≤ mixMoment (fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
          (fun j : Fin (K + 1) => a * (j : ℕ)) α := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [stepMoment, mixMoment, mixRatio, stepRatio]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1p : 0 ≤ 1 - p := by nlinarith
  have h := two_point_le_mixMoment
    (w := fun j : Fin (K + 1) => (K.choose j : ℝ) * p ^ (j : ℕ) * (1 - p) ^ (K - j))
    (J := fun j => ((j : ℕ) : ℤ)) (fun j => by positivity) (binomial_sum K p) (n := 0) (θ := K * p)
    (a := a) (by positivity) hKp (by simpa using binomial_mean K p) hα
  simpa [← mixMoment_bool] using h

end DPLean
