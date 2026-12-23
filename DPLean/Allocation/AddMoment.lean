import DPLean.Allocation.OrderBlocks

/-!
# The add direction against the add direction

Compare only the add directions of the two samplers at the same rate `k / T`. For each real order `α ≥ 1` the moment of random allocation is at
least the moment of Poisson sampling. So the order is the reverse of the order in `OrderBlocks.lean`, where the bound is the remove direction of
Poisson sampling.

For `k = 1` and arbitrary noise this is known (Vats, Zenodo 25511848, Theorem 4.4). The proof here is short: use the tangent of
`x ^ (1 - α)` at the likelihood ratio of Poisson sampling, and then the weighted inequality of the arithmetic and geometric means.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Two inequalities for real numbers -/

/-- The tangent of `x ^ (1 - α)` at the point `y`. -/
private lemma tangent_le_rpow {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 1 ≤ α) :
    α * y ^ (1 - α) - (α - 1) * (y ^ (-α) * x) ≤ x ^ (1 - α) := by
  have ht : 0 < x / y := div_pos hx hy
  -- the case `y = 1`
  have h1 : 1 + (1 - α) * (x / y - 1) ≤ (x / y) ^ (1 - α) := by
    rw [Real.rpow_def_of_pos ht]
    have h2 := Real.add_one_le_exp (Real.log (x / y) * (1 - α))
    nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 (Real.log_le_sub_one_of_pos ht))]
  have hy1 : y ^ (1 - α) = y * y ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
  have h3 : x ^ (1 - α) = y ^ (1 - α) * (x / y) ^ (1 - α) := by
    rw [← Real.mul_rpow hy.le ht.le, mul_div_cancel₀ _ hy.ne']
  have h4 : y ^ (-α) * x = y ^ (1 - α) * (x / y) := by rw [hy1]; field_simp
  rw [h3, h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le (1 - α))]

/-- The weighted inequality of the means for `k` numbers `d` and `T - k` numbers `b`. -/
private lemma pow_mul_pow_le {d b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) {k T : ℕ} (hT : 0 < T) (hk : k ≤ T) :
    d ^ k * b ^ (T - k) ≤ ((1 - (k : ℝ) / T) * b + (k : ℝ) / T * d) ^ T := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have h1 : (k : ℝ) / T ≤ 1 := (div_le_one hT').2 (Nat.cast_le.2 hk)
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg k.cast_nonneg hT'.le) (sub_nonneg.2 h1) hd hb
    (by ring)
  have h2 : (d ^ ((k : ℝ) / T) * b ^ (1 - (k : ℝ) / T)) ^ T = d ^ k * b ^ (T - k) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hd, ← Real.rpow_mul_natCast hb, div_mul_cancel₀ _ hT'.ne', sub_mul,
      div_mul_cancel₀ _ hT'.ne', one_mul, ← Nat.cast_sub hk, Real.rpow_natCast, Real.rpow_natCast]
  rw [← h2, add_comm]
  exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg hb _)) h T

/-! ### One step -/

private lemma stepRatio_pos (a z : ℝ) : 0 < stepRatio a z := Real.exp_pos _

private lemma measurable_stepRatio (a : ℝ) : Measurable (stepRatio a) := by unfold stepRatio; fun_prop

private lemma integrable_stepRatio_rpow (a s : ℝ) : Integrable (fun z => stepRatio a z ^ s) (gaussianReal 0 1) := by
  have h : ∀ z, stepRatio a z ^ s = Real.exp (-(s * a ^ 2 / 2)) * Real.exp (s * a * z) := fun z => by
    rw [stepRatio, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp only [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

/-- The likelihood ratio of one step of Poisson sampling with the rate `r`. -/
private noncomputable def stepLR (a r z : ℝ) : ℝ := 1 + r * (stepRatio a z - 1)

private lemma stepLR_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a z : ℝ) : 0 < stepLR a r z := by
  have hz := stepRatio_pos a z
  unfold stepLR
  rcases h0.eq_or_lt with rfl | h
  · simp
  · nlinarith [mul_pos h hz]

private lemma measurable_stepLR (a r : ℝ) : Measurable (stepLR a r) :=
  (((measurable_stepRatio a).sub_const 1).const_mul r).const_add 1

/-- A bound for the negative powers that does not depend on the rate. -/
private lemma stepLR_rpow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a z : ℝ) {s : ℝ} (hs : s ≤ 0) :
    stepLR a r z ^ s ≤ 1 + stepRatio a z ^ s := by
  have hz := stepRatio_pos a z
  have hz' := Real.rpow_nonneg hz.le s
  rcases le_total 1 (stepRatio a z) with h | h
  · have h2 : 1 ≤ stepLR a r z := by unfold stepLR; nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos h2 hs]
  · have h2 : stepRatio a z ≤ stepLR a r z := by
      unfold stepLR; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
    linarith [Real.rpow_le_rpow_of_nonpos hz h2 hs]

private lemma integrable_stepLR_rpow {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a : ℝ) {s : ℝ} (hs : s ≤ 0) :
    Integrable (fun z => stepLR a r z ^ s) (gaussianReal 0 1) :=
  ((integrable_const 1).add (integrable_stepRatio_rpow a s)).mono'
    ((measurable_stepLR a r).pow_const s).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (stepLR_pos h0 h1 a z).le s)]
      exact stepLR_rpow_le h0 h1 a z hs)

private lemma integrable_stepRatio_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a : ℝ) {s : ℝ} (hs : s ≤ 0) :
    Integrable (fun z => stepRatio a z * stepLR a r z ^ s) (gaussianReal 0 1) := by
  have h := (integrable_stepRatio_rpow a 1).add (integrable_stepRatio_rpow a (1 + s))
  refine h.mono' ((measurable_stepRatio a).mul ((measurable_stepLR a r).pow_const s)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hz := stepRatio_pos a z
  rw [Real.norm_of_nonneg (mul_nonneg hz.le (Real.rpow_nonneg (stepLR_pos h0 h1 a z).le s))]
  simp only [Pi.add_apply]
  rw [Real.rpow_add hz, Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left (stepLR_rpow_le h0 h1 a z hs) hz.le]

/-- The mean of `F ^ (1 - α)` is the mean of the two values `b` and `d` with the weights `1 - r` and `r`. -/
private lemma integral_stepLR_rpow {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∫ z, stepLR a r z ^ (1 - α) ∂(gaussianReal 0 1)
      = (1 - r) * ∫ z, stepLR a r z ^ (-α) ∂(gaussianReal 0 1)
        + r * ∫ z, stepRatio a z * stepLR a r z ^ (-α) ∂(gaussianReal 0 1) := by
  have hs : -α ≤ 0 := by linarith
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((integrable_stepLR_rpow h0 h1 a hs).const_mul _)
    ((integrable_stepRatio_mul h0 h1 a hs).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [sub_eq_add_neg 1 α, Real.rpow_add (stepLR_pos h0 h1 a z), Real.rpow_one]
  nth_rw 1 [stepLR]
  ring

/-! ### One epoch -/

omit [DecidableEq ι] in
private lemma measurable_samplerLR (π : Finset ι → ℝ) (a : ℝ) :
    Measurable fun z : ι → ℝ => samplerLR π (fun _ : ι => stepRatio a) z := by
  unfold samplerLR
  exact Finset.measurable_sum _ fun S _ => (Finset.measurable_prod _ fun i _ =>
    (measurable_stepRatio a).comp (measurable_pi_apply i)).const_mul _

/-- The likelihood ratio of Poisson sampling with one rate is a product. -/
private lemma samplerLR_poisson (a r : ℝ) (x : ι → ℝ) :
    samplerLR (poissonSampler fun _ : ι => r) (fun _ : ι => stepRatio a) x = ∏ i, stepLR a r (x i) := by
  have h := Fintype.prod_add (fun i => r * stepRatio a (x i)) fun _ : ι => 1 - r
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, r * stepRatio a (x i)) * ∏ i ∈ Sᶜ, (1 - r) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by rw [← h]; exact Finset.prod_congr rfl fun i _ => by rw [stepLR]; ring

/-- The moment of Poisson sampling with one rate, for all epochs. -/
private lemma samplerMoment_poisson {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a s : ℝ) :
    samplerMoment (poissonSampler fun _ : κ × ι => r) a s
      = ((∫ z, stepLR a r z ^ s ∂(gaussianReal 0 1)) ^ Fintype.card ι) ^ Fintype.card κ := by
  have h : poissonSampler (fun _ : κ × ι => r) = blockSampler fun _ : κ => poissonSampler fun _ : ι => r :=
    (blockSampler_poisson fun (_ : κ) (_ : ι) => r).symm
  rw [h, samplerMoment_block (isSampler_poisson (fun _ => h0) fun _ => h1).1,
    ← integral_fintype_prod_eq_pow (ι := ι) fun z => stepLR a r z ^ s]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [samplerLR_poisson, Real.finsetProd_rpow _ _ fun i _ => (stepLR_pos h0 h1 a (x i)).le]

/-- One set `S` of steps: the mean of `Y ^ s` times the likelihood ratio of `S` is a product over the steps. -/
private lemma integral_rpow_mul_prod {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a : ℝ) {s : ℝ} (hs : s ≤ 0) (S : Finset ι) :
    Integrable (fun z : ι → ℝ => (∏ i, stepLR a r (z i)) ^ s * ∏ i ∈ S, stepRatio a (z i))
        (Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ z, (∏ i, stepLR a r (z i)) ^ s * ∏ i ∈ S, stepRatio a (z i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        = (∫ z, stepRatio a z * stepLR a r z ^ s ∂(gaussianReal 0 1)) ^ #S
          * (∫ z, stepLR a r z ^ s ∂(gaussianReal 0 1)) ^ (Fintype.card ι - #S) := by
  set g : ι → ℝ → ℝ := fun i z => if i ∈ S then stepRatio a z * stepLR a r z ^ s else stepLR a r z ^ s with hg
  have h : (fun z : ι → ℝ => (∏ i, stepLR a r (z i)) ^ s * ∏ i ∈ S, stepRatio a (z i))
      = fun z => ∏ i, g i (z i) := by
    funext z
    rw [← Real.finsetProd_rpow _ _ fun i _ => (stepLR_pos h0 h1 a (z i)).le, ← Fintype.prod_ite_mem S,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hg]
    split_ifs <;> ring
  have hi : ∀ i, Integrable (g i) (gaussianReal 0 1) := fun i => by
    simp only [hg]
    split_ifs
    · exact integrable_stepRatio_mul h0 h1 a hs
    · exact integrable_stepLR_rpow h0 h1 a hs
  refine ⟨by rw [h]; exact Integrable.fintype_prod hi, ?_⟩
  rw [h, integral_fintype_prod_eq_prod, ← Finset.prod_mul_prod_compl S]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [hg, hi]
  · rw [← Finset.card_compl, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by simp [hg, Finset.mem_compl.1 hi]

/-- The negative powers of the likelihood ratio of random allocation are integrable: one set of `k` steps gives a lower bound. -/
private lemma samplerLR_uniform_pos_integrable {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {s : ℝ} (hs : s ≤ 0) :
    (∀ z : ι → ℝ, 0 < samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z) ∧
      Integrable (fun z : ι → ℝ => samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z ^ s)
        (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (by simpa using hk)
  set w := uniformSampler ι k S with hw
  have hw0 : 0 < w := by
    rw [hw, uniformSampler, ite_eq_left hS]
    exact inv_pos.2 (Nat.cast_pos.2 (Nat.choose_pos hk))
  have hp : ∀ z : ι → ℝ, 0 < ∏ i ∈ S, stepRatio a (z i) := fun z => Finset.prod_pos fun i _ => stepRatio_pos a _
  have hle : ∀ z : ι → ℝ, w * ∏ i ∈ S, stepRatio a (z i) ≤ samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z :=
    fun z => Finset.single_le_sum (f := fun S => uniformSampler ι k S * ∏ i ∈ S, stepRatio a (z i))
      (fun R _ => mul_nonneg ((isSampler_uniform hk).1 R) (Finset.prod_nonneg fun _ _ => (stepRatio_pos a _).le))
      (Finset.mem_univ S)
  have hpos := fun z => (mul_pos hw0 (hp z)).trans_le (hle z)
  refine ⟨hpos, ?_⟩
  have hi : Integrable (fun z : ι → ℝ => ∏ i, if i ∈ S then stepRatio a (z i) ^ s else 1)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun i z => if i ∈ S then stepRatio a z ^ s else 1) fun i => by
      split_ifs
      · exact integrable_stepRatio_rpow a s
      · exact integrable_const 1
  refine (hi.const_mul (w ^ s)).mono' ((measurable_samplerLR _ a).pow_const s).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos z).le s), Fintype.prod_ite_mem S fun i => stepRatio a (z i) ^ s,
    Real.finsetProd_rpow _ _ fun i _ => (stepRatio_pos a _).le, ← Real.mul_rpow hw0.le (hp z).le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hw0 (hp z)) (hle z) hs

/-- **One epoch.** -/
private lemma epoch_moment_le [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    (∫ z, stepLR a ((k : ℝ) / Fintype.card ι) z ^ (1 - α) ∂(gaussianReal 0 1)) ^ Fintype.card ι
      ≤ ∫ z, samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z ^ (1 - α)
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hT : 0 < Fintype.card ι := Fintype.card_pos
  have hT' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hT
  set r : ℝ := (k : ℝ) / Fintype.card ι with hr
  have h0 : 0 ≤ r := by positivity
  have h1 : r ≤ 1 := (div_le_one hT').2 (Nat.cast_le.2 hk)
  have hs : 1 - α ≤ 0 := by linarith
  have hs' : -α ≤ 0 := by linarith
  obtain ⟨hX0, hXi⟩ := samplerLR_uniform_pos_integrable hk a hs
  set M := ∫ z, stepLR a r z ^ (1 - α) ∂(gaussianReal 0 1) with hM
  set b := ∫ z, stepLR a r z ^ (-α) ∂(gaussianReal 0 1) with hb
  set d := ∫ z, stepRatio a z * stepLR a r z ^ (-α) ∂(gaussianReal 0 1) with hd
  set Y : (ι → ℝ) → ℝ := fun z => ∏ i, stepLR a r (z i) with hY
  have hY0 : ∀ z, 0 < Y z := fun z => Finset.prod_pos fun i _ => stepLR_pos h0 h1 a _
  -- the mean of the first term of the tangent
  have hA := integral_rpow_mul_prod h0 h1 a hs (∅ : Finset ι)
  simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] at hA
  -- the mean of the second term of the tangent
  have hBe : (fun z => Y z ^ (-α) * samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z)
      = fun z => ∑ S, uniformSampler ι k S * (Y z ^ (-α) * ∏ i ∈ S, stepRatio a (z i)) := by
    funext z
    rw [samplerLR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hBi : ∀ S ∈ (univ : Finset (Finset ι)), Integrable
      (fun z => uniformSampler ι k S * (Y z ^ (-α) * ∏ i ∈ S, stepRatio a (z i))) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    fun S _ => (integral_rpow_mul_prod h0 h1 a hs' S).1.const_mul _
  have hB : ∫ z, Y z ^ (-α) * samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = d ^ k * b ^ (Fintype.card ι - k) := by
    rw [hBe, integral_finsetSum _ hBi]
    calc _ = ∑ S, uniformSampler ι k S * (d ^ k * b ^ (Fintype.card ι - k)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [integral_const_mul, (integral_rpow_mul_prod h0 h1 a hs' S).2]
          by_cases hS : #S = k
          · rw [hS]
          · rw [uniformSampler, ite_eq_right hS, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, (isSampler_uniform hk).2, one_mul]
  have hBI : Integrable (fun z => Y z ^ (-α) * samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    rw [hBe]; exact integrable_finsetSum _ hBi
  -- the inequality of the means
  have hC : d ^ k * b ^ (Fintype.card ι - k) ≤ M ^ Fintype.card ι := by
    rw [hM, integral_stepLR_rpow h0 h1 a (by linarith)]
    exact pow_mul_pow_le
      (integral_nonneg fun z => mul_nonneg (stepRatio_pos a z).le (Real.rpow_nonneg (stepLR_pos h0 h1 a z).le _))
      (integral_nonneg fun z => Real.rpow_nonneg (stepLR_pos h0 h1 a z).le _) hT hk
  calc M ^ Fintype.card ι
      ≤ α * M ^ Fintype.card ι - (α - 1) * (d ^ k * b ^ (Fintype.card ι - k)) := by
        nlinarith [mul_le_mul_of_nonneg_left hC (sub_nonneg.2 hα)]
    _ = ∫ z, (α * Y z ^ (1 - α)
          - (α - 1) * (Y z ^ (-α) * samplerLR (uniformSampler ι k) (fun _ : ι => stepRatio a) z))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        rw [integral_sub (hA.1.const_mul _) (hBI.const_mul _), integral_const_mul, integral_const_mul, hB, hA.2]
    _ ≤ _ := integral_mono ((hA.1.const_mul _).sub (hBI.const_mul _)) hXi fun z =>
        tangent_le_rpow (hX0 z) (hY0 z) hα

/-! ### The main statement -/

/-- **Add direction against add direction**, for each number `k` of participations, each number of epochs
and each real `α ≥ 1`. (For `α = 1` both sides are `1`.) -/
theorem poisson_add_moment_le_uniform [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a (1 - α)
      ≤ samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - α) := by
  have hT' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h0 : (0 : ℝ) ≤ (k : ℝ) / Fintype.card ι := by positivity
  have h1 : (k : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hT').2 (Nat.cast_le.2 hk)
  rw [samplerMoment_poisson h0 h1, samplerMoment_block (isSampler_uniform hk).1]
  exact pow_le_pow_left₀ (pow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (stepLR_pos h0 h1 a z).le _) _)
    (epoch_moment_le hk a hα) _

end DPLean
