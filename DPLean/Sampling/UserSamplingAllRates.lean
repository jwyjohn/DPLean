import DPLean.Sampling.BinomialTVRatio

/-!
# Example-level sampling against user-level sampling at `ε = 0`: all rates

This file continues `DPLean.Sampling.UserSamplingConjecture`. The setting is Conjecture 1 of Charles et al. (arXiv 2407.07737): each
user has `K` records; example-level sampling (ELS) takes each record with the probability `p`, user-level sampling (ULS) takes the
whole user with the probability `p`. The conjecture says that the calibrated noise of ELS is at most `K` times that of ULS.

For one step and `ε = 0` the privacy measure is the total variation distance. At the same scale (ELS with the noise `K σ`, ULS with
the noise `σ`) the total shift divided by the noise is the same number `a` for both methods.

* `stepTV_lt_elsTV`: for each `K ≥ 2`, each rate `0 < p < 1` and each `a > 0`, the distance of ELS is strictly larger than the
  distance of ULS. (`DPLean.Sampling.UserSamplingConjecture` has the rate `1/2` only.)
* `tvNoise_binomial_gt_iff`: for one step, `ε = 0`, `K ≥ 2`, `0 < p < 1` and `δ > 0`, the calibrated noise of ELS is strictly larger
  than `K` times the calibrated noise of ULS **if and only if** `δ < 1 - (1 - p) ^ K`. So, in this case, the conjecture fails for
  exactly the `δ` with `0 < δ < 1 - (1 - p) ^ K`. For `0 < δ < p` both calibrated noises are positive (`tvNoise_uls_pos`).

`tvNoise` is the real infimum of the positive noise levels that are enough. For `δ > 0` this set is not empty. For `p > 0` and
`δ = 0` both sets are empty and both real infima are `0`, so the strict comparison is false there; this is why the theorem needs `δ > 0`.

Limits. This is one step and `ε = 0`. For `K ≥ 2`, `0 < p < 1` and a fixed noise `σ > 0` (ELS with the noise `K σ`, ULS with the
noise `σ`), in the remove direction, the comparison of the two values of `δ` changes its direction at one `ε* > 0`. This is a
result on paper, not in Lean; `ε*` is about `0.00009` to `0.058` in seven examples, and `ε* → ∞` for `σ → 0` at fixed `K` and `p`. The theorems of this file say nothing about many
steps; `DPLean.Literature.ElsUlsInterior` has other counterexamples with many steps.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

/-! ### Helper lemmas -/

private lemma Phi_zero' : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h; linarith

/-- `Φ` is concave on `[0, ∞)`, so on `[0, y]` it is above its chord. -/
private lemma chord_le_Phi {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : 0 ≤ y) :
    t * (Phi y - 1 / 2) ≤ Phi (t * y) - 1 / 2 := by
  have hc : ConcaveOn ℝ (Set.Ici 0) Phi := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_Phi.continuousOn
      (fun x _ => (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro s hs u _ hsu
    rw [(hasDerivAt_Phi s).deriv, (hasDerivAt_Phi u).deriv, phi_eq, phi_eq]
    have hs0 : (0 : ℝ) < s := hs
    gcongr
  have h := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Phi_zero'] at h
  linarith

private lemma val_le (K : ℕ) (j : Fin (K + 1)) : (j : ℕ) ≤ K := Nat.lt_succ_iff.1 j.2

private lemma val_rev' (K : ℕ) (j : Fin (K + 1)) : ((Fin.rev j : Fin (K + 1)) : ℕ) = K - j := by
  rw [Fin.val_rev]; omega

/-- The mean of the binomial law. -/
private lemma sum_binomWeight_mul (K : ℕ) (p : ℝ) : ∑ j, binomWeight K p j * ((j : ℕ) : ℝ) = K * p := by
  unfold binomWeight
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) * (j : ℝ))]
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ K)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  rw [← h]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma binomWeight_zero (K : ℕ) (p : ℝ) : binomWeight K p 0 = (1 - p) ^ K := by
  simp [binomWeight]

/-- For `p ≥ 1/2` the upper one of two symmetric points has the larger weight. -/
private lemma binomWeight_rev_le {K : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (j : Fin (K + 1)) (hj : K ≤ 2 * (j : ℕ)) :
    binomWeight K p (Fin.rev j) ≤ binomWeight K p j := by
  have hjK := val_le K j
  unfold binomWeight
  rw [val_rev', Nat.choose_symm hjK, Nat.sub_sub_self hjK, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = (K - j) + d := ⟨(j : ℕ) - (K - j), by omega⟩
  generalize K - (j : ℕ) = m at hd
  rw [hd, pow_add, pow_add]
  have h1 : (1 - p) ^ d ≤ p ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  have h2 : 0 ≤ p ^ m * (1 - p) ^ m := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- For `p ≥ 1/2` the mean of `Φ (a (X - 1/2))`, `X = Binomial(K, p) / K`, is at least the mean of its chord on `[0, 1]`. -/
private lemma chord_le_sum_Phi {K : ℕ} (hK : 0 < K) {a p : ℝ} (ha : 0 ≤ a) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    1 / 2 + (2 * p - 1) * (Phi (a / 2) - 1 / 2) ≤ ∑ j, binomWeight K p j * Phi (a / K * (j : ℕ) - a / 2) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set P := Phi (a / 2) - 1 / 2 with hP
  -- `g` is the function minus its chord
  set g : Fin (K + 1) → ℝ := fun j => Phi (a / K * (j : ℕ) - a / 2) - 1 / 2 - (2 * ((j : ℕ) : ℝ) / K - 1) * P with hg
  have hodd : ∀ j, g (Fin.rev j) = -g j := fun j => by
    simp only [hg]
    rw [val_rev', Nat.cast_sub (val_le K j),
      show a / K * ((K : ℝ) - (j : ℕ)) - a / 2 = -(a / K * (j : ℕ) - a / 2) by field_simp; ring, Phi_neg]
    field_simp
    ring
  have hpos : ∀ j : Fin (K + 1), K ≤ 2 * (j : ℕ) → 0 ≤ g j := fun j hj => by
    have h1 : (K : ℝ) ≤ 2 * ((j : ℕ) : ℝ) := by exact_mod_cast hj
    have h2 : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast val_le K j
    have h := chord_le_Phi (t := 2 * ((j : ℕ) : ℝ) / K - 1) (y := a / 2)
      (by rw [sub_nonneg, le_div_iff₀ hK0]; linarith) (by rw [sub_le_iff_le_add, div_le_iff₀ hK0]; linarith) (by linarith)
    rw [show (2 * ((j : ℕ) : ℝ) / K - 1) * (a / 2) = a / K * (j : ℕ) - a / 2 by field_simp, ← hP] at h
    simp only [hg]; linarith
  have hterm : ∀ j, 0 ≤ (binomWeight K p j - binomWeight K p (Fin.rev j)) * g j := fun j => by
    rcases le_total K (2 * (j : ℕ)) with hj | hj
    · exact mul_nonneg (sub_nonneg.2 (binomWeight_rev_le hp hp1 j hj)) (hpos j hj)
    · have hj' : K ≤ 2 * ((Fin.rev j : Fin (K + 1)) : ℕ) := by rw [val_rev']; have := val_le K j; omega
      have h1 := binomWeight_rev_le hp hp1 _ hj'
      have h2 := hpos _ hj'
      rw [Fin.rev_rev] at h1
      rw [hodd] at h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hrev : ∑ j, binomWeight K p (Fin.rev j) * g j = -∑ j, binomWeight K p j * g j := by
    rw [← Equiv.sum_comp Fin.revPerm fun j : Fin (K + 1) => binomWeight K p j * g j, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Fin.revPerm_apply, hodd]; ring
  have h0 := Finset.sum_nonneg fun j (_ : j ∈ univ) => hterm j
  simp only [sub_mul] at h0
  rw [Finset.sum_sub_distrib, hrev] at h0
  have e : ∑ j, binomWeight K p j * g j
      = ∑ j, binomWeight K p j * Phi (a / K * (j : ℕ) - a / 2) - (1 / 2 + (2 * p - 1) * P) := by
    have e1 : ∀ j, binomWeight K p j * g j = binomWeight K p j * Phi (a / K * (j : ℕ) - a / 2)
        - (binomWeight K p j * (1 / 2 - P) + binomWeight K p j * ((j : ℕ) : ℝ) * (2 / K * P)) := fun j => by
      simp only [hg]; ring
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_binomWeight,
      sum_binomWeight_mul]
    generalize ∑ j, binomWeight K p j * Phi (a / K * (j : ℕ) - a / 2) = S
    field_simp
    ring
  linarith

/-- The value of a threshold test for example-level sampling. -/
private lemma threshold_value {K : ℕ} {a p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (mixGauss (binomWeight K p) (fun j : Fin (K + 1) => a / K * (j : ℕ))).real (Set.Ioi t)
        - (gaussianReal 0 1).real (Set.Ioi t)
      = ∑ j, binomWeight K p j * Phi (a / K * (j : ℕ) - t) - Phi (-t) := by
  rw [mixGauss_real (binomWeight_nonneg_of_mem hp0 hp1)]
  simp only [gaussianReal_real_Ioi, zero_sub]

private lemma stepTV_one {a : ℝ} (ha : 0 ≤ a) : (∫ z, |stepRatio a z - 1| ∂(gaussianReal 0 1)) / 2 = 2 * Phi (a / 2) - 1 := by
  have h := stepTV_eq ha zero_le_one
  rw [one_mul, stepTV] at h
  rw [← h]
  simp

private lemma integrable_abs_stepRatio (a : ℝ) : Integrable (fun z => |stepRatio a z - 1|) (gaussianReal 0 1) := by
  have h := ((integrable_mixRatio (fun _ : Unit => (1 : ℝ)) (fun _ => a)).sub (integrable_const 1)).abs
  simpa [mixRatio] using h

/-- Convexity: the distance of the mixture is at most the mean of the distances. -/
private lemma elsTV_le_sum {K : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    elsTV K a p ≤ ∑ j : Fin (K + 1), binomWeight K p j * (2 * Phi (a / K * (j : ℕ) / 2) - 1) := by
  have hw := binomWeight_nonneg_of_mem (K := K) hp0 hp1
  have e : ∑ j : Fin (K + 1), binomWeight K p j * (2 * Phi (a / K * (j : ℕ) / 2) - 1)
      = (∫ z, ∑ j : Fin (K + 1), binomWeight K p j * |stepRatio (a / K * (j : ℕ)) z - 1| ∂(gaussianReal 0 1)) / 2 := by
    rw [integral_finsetSum _ fun j _ => (integrable_abs_stepRatio _).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← stepTV_one (by positivity)]; ring
  rw [e, elsTV, mixTV]
  refine div_le_div_of_nonneg_right (integral_mono ((integrable_mixRatio _ _).sub (integrable_const 1)).abs
    (integrable_finsetSum _ fun j _ => (integrable_abs_stepRatio _).const_mul _) fun z => ?_) two_pos.le
  have h1 : mixRatio (binomWeight K p) (fun j : Fin (K + 1) => a / K * (j : ℕ)) z - 1
      = ∑ j : Fin (K + 1), binomWeight K p j * (stepRatio (a / K * (j : ℕ)) z - 1) := by
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, sum_binomWeight, mixRatio]
  show |mixRatio (binomWeight K p) (fun j : Fin (K + 1) => a / K * (j : ℕ)) z - 1| ≤ _
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw j)]

/-- The probability of at least one record, as a sum. -/
private lemma sum_binomWeight_ne_zero (K : ℕ) (p : ℝ) :
    ∑ j : Fin (K + 1), binomWeight K p j * (if j = 0 then 0 else 1) = 1 - (1 - p) ^ K := by
  have h := sum_binomWeight K p
  rw [Fin.sum_univ_succ, binomWeight_zero] at h
  rw [Fin.sum_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, mul_zero, mul_one, zero_add]
  linarith

private lemma dist_le_ind {K : ℕ} (a : ℝ) (j : Fin (K + 1)) :
    2 * Phi (a / K * (j : ℕ) / 2) - 1 ≤ if j = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h, Phi_zero']
  · linarith [Phi_lt_one (a / K * (j : ℕ) / 2)]

private lemma elsTV_le {K : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : elsTV K a p ≤ 1 - (1 - p) ^ K := by
  rw [← sum_binomWeight_ne_zero]
  exact (elsTV_le_sum ha hp0 hp1).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (dist_le_ind a j) (binomWeight_nonneg_of_mem hp0 hp1 j))

/-- The condition on the noise for user-level sampling. -/
private lemma mixTV_uls {p σ : ℝ} (hp0 : 0 ≤ p) (hσ : 0 < σ) :
    mixTV (fun b : Bool => if b then p else 1 - p) (fun b : Bool => (if b then (1 : ℝ) else 0) / σ)
      = p * (2 * Phi (1 / (2 * σ)) - 1) := by
  have e : (fun b : Bool => (if b then (1 : ℝ) else 0) / σ) = fun b : Bool => if b then 1 / σ else 0 := by
    funext b; cases b <;> simp
  rw [e, ← stepTV_eq_mixTV, stepTV_eq (by positivity) hp0, show 1 / σ / 2 = 1 / (2 * σ) by field_simp]

/-- The calibrated noise of user-level sampling for `0 < δ < p`. -/
private lemma tvNoise_uls_eq {p δ : ℝ} (hδ : 0 < δ) (hδp : δ < p) :
    ∃ c : ℝ, 0 < c ∧ p * (2 * Phi c - 1) = δ ∧
      tvNoise (fun b : Bool => if b then p else 1 - p) (fun b : Bool => if b then (1 : ℝ) else 0) δ = 1 / (2 * c) := by
  have hp : 0 < p := hδ.trans hδp
  have h1 : 0 < δ / p := by positivity
  have h2 : δ / p < 1 := (div_lt_one hp).2 hδp
  have hPc : Phi (probit ((δ / p + 1) / 2)) = (δ / p + 1) / 2 := Phi_probit (by linarith) (by linarith)
  set c := probit ((δ / p + 1) / 2) with hc
  have hc0 : 0 < c := Phi_strictMono.lt_iff_lt.1 (by rw [hPc, Phi_zero']; linarith)
  have hv : p * (2 * Phi c - 1) = δ := by rw [hPc]; field_simp; ring
  refine ⟨c, hc0, hv, ?_⟩
  have hσ₀ : 0 < 1 / (2 * c) := by positivity
  have hiff : ∀ σ : ℝ, 0 < σ → (p * (2 * Phi (1 / (2 * σ)) - 1) ≤ δ ↔ 1 / (2 * c) ≤ σ) := fun σ hσ => by
    rw [← hv, mul_le_mul_iff_right₀ hp, sub_le_sub_iff_right, mul_le_mul_iff_right₀ two_pos, Phi_strictMono.le_iff_le,
      div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hset : {σ : ℝ | 0 < σ ∧ mixTV (fun b : Bool => if b then p else 1 - p)
      (fun b : Bool => (if b then (1 : ℝ) else 0) / σ) ≤ δ} = Set.Ici (1 / (2 * c)) := by
    ext σ
    rw [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := h.2
      rw [mixTV_uls hp.le h.1] at h3
      exact (hiff σ h.1).1 h3
    · have hσ := hσ₀.trans_le h
      exact ⟨hσ, by rw [mixTV_uls hp.le hσ]; exact (hiff σ hσ).2 h⟩
  rw [tvNoise, hset, csInf_Ici]

/-- The distance of example-level sampling with the noise `σ`. -/
private lemma mixTV_els {K : ℕ} (hK : 0 < K) (p σ : ℝ) :
    mixTV (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) = elsTV K (K / σ) p := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [elsTV]
  congr 1
  funext j
  rw [div_right_comm, div_self hK0, one_div, div_eq_inv_mul]

/-- If no noise up to `s > 0` is sufficient for example-level sampling, then the calibrated noise is larger than `s`. -/
private lemma lt_tvNoise_els {K : ℕ} {p δ s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hsmall : ∀ σ : ℝ, 0 < σ → σ ≤ s → δ < mixTV (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ)) :
    s < tvNoise (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ := by
  set F : ℝ → ℝ := fun σ => mixTV (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) with hF
  have hcont : Continuous (mixTV (binomWeight K p)) :=
    continuous_mixTV (binomWeight_nonneg_of_mem hp0 hp1) (sum_binomWeight K p)
  -- by continuity, a slightly larger noise is also not sufficient
  have hFc : ContinuousAt F s := by
    refine hcont.continuousAt.comp (f := fun (σ : ℝ) (j : Fin (K + 1)) => ((j : ℕ) : ℝ) / σ) ?_
    exact continuousAt_pi.2 fun j => continuousAt_const.div continuousAt_id hs.ne'
  obtain ⟨u, hu, hu2⟩ := exists_Ico_subset_of_mem_nhds
    (hFc.eventually (lt_mem_nhds (hsmall _ hs le_rfl))) (exists_gt _)
  -- a large noise is sufficient
  have hne : {σ : ℝ | 0 < σ ∧ F σ ≤ δ}.Nonempty := by
    have ht : Filter.Tendsto F Filter.atTop (nhds 0) := by
      rw [← mixTV_zero (sum_binomWeight K p)]
      refine (hcont.tendsto _).comp (f := fun (σ : ℝ) (j : Fin (K + 1)) => ((j : ℕ) : ℝ) / σ) ?_
      exact tendsto_pi_nhds.2 fun j => Filter.tendsto_id.const_div_atTop _
    obtain ⟨σ, h1, h2⟩ := ((Filter.eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hδ))).exists
    exact ⟨σ, h1, h2.le⟩
  refine lt_of_lt_of_le hu (le_csInf hne fun σ hσ => ?_)
  by_contra hlt
  rw [not_le] at hlt
  rcases le_total σ s with h | h
  · exact absurd hσ.2 (not_le.2 (hsmall σ hσ.1 h))
  · exact absurd hσ.2 (not_le.2 (hu2 ⟨h, hlt⟩))

/-! ### The results -/

/-- The case of a rate `p ≥ 1/2`: the test "the output is larger than `a / 2`" is already at least as good for ELS as the best
test for ULS, and it is not the best test for ELS. -/
theorem stepTV_lt_elsTV_of_half_le {K : ℕ} (hK : 2 ≤ K) {a p : ℝ} (ha : 0 < a) (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    stepTV a p < elsTV K a p := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hp0 : 0 < p := by linarith
  set w := binomWeight K p with hwdef
  set v : Fin (K + 1) → ℝ := fun j => a / K * (j : ℕ) with hv
  have hw : ∀ j, 0 ≤ w j := binomWeight_nonneg_of_mem hp0.le hp1.le
  have hw1 : ∑ j, w j = 1 := sum_binomWeight K p
  -- the event `z > a / 2` is at least as good as the best test for user-level sampling
  have hdiff : stepTV a p ≤ (mixGauss w v).real (Set.Ioi (a / 2)) - (gaussianReal 0 1).real (Set.Ioi (a / 2)) := by
    rw [threshold_value hp0.le hp1.le, stepTV_eq ha.le hp0.le, Phi_neg]
    linarith [chord_le_sum_Phi (K := K) (by omega) ha.le hp hp1.le]
  -- the likelihood ratio at `a / 2` is larger than `1`
  have hL : 1 < mixRatio w v (a / 2) := by
    have hexp : ∀ j : Fin (K + 1), v j * (a / 2) - v j ^ 2 / 2 = a ^ 2 / (2 * K ^ 2) * ((j : ℕ) * (K - (j : ℕ))) := fun j => by
      simp only [hv]; field_simp
    rw [← hw1]
    unfold mixRatio stepRatio
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · have hj : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast val_le K j
      refine le_mul_of_one_le_right (hw j) (Real.one_le_exp ?_)
      rw [hexp]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    · have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hw0 : 0 < w ⟨1, by omega⟩ := by
        have h1p : 0 < 1 - p := by linarith
        simp only [hwdef, binomWeight, Nat.choose_one_right]
        positivity
      refine lt_mul_of_one_lt_right hw0 (Real.one_lt_exp_iff.2 ?_)
      rw [hexp]
      refine mul_pos (by positivity) ?_
      push_cast
      linarith
  -- so a slightly smaller threshold `l` has a strictly larger value
  obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds
    ((isOpen_lt continuous_const (continuous_mixRatio w v)).mem_nhds hL) (exists_lt (a / 2))
  have hi : Integrable (fun z => mixRatio w v z - 1) (gaussianReal 0 1) :=
    (integrable_mixRatio w v).sub (integrable_const 1)
  have hpos : 0 < ∫ z in Set.Ioc l (a / 2), (mixRatio w v z - 1) ∂(gaussianReal 0 1) := by
    have h1 : ∀ z ∈ Set.Ioc l (a / 2), 0 < mixRatio w v z - 1 := fun z hz => sub_pos.2 (hl2 hz)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz => (h1 z hz).le)) hi.integrableOn,
      Set.inter_eq_right.2 (show Set.Ioc l (a / 2) ⊆ Function.support _ from fun z hz => (h1 z hz).ne')]
    refine pos_iff_ne_zero.2 fun h => ?_
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    linarith
  have hle := mixGauss_sub_le_mixTV (v := v) hw hw1 (A := Set.Ioi l) measurableSet_Ioi
  rw [← setIntegral_mixRatio_sub_one hw v measurableSet_Ioi, ← Set.Ioc_union_Ioi_eq_Ioi hl.le,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    setIntegral_mixRatio_sub_one hw v (measurableSet_Ioi (a := a / 2))] at hle
  show stepTV a p < mixTV w v
  linarith

/-- **At `ε = 0` and the same scale, example-level sampling is strictly worse than user-level sampling, for each rate.** -/
theorem stepTV_lt_elsTV {K : ℕ} (hK : 2 ≤ K) {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    stepTV a p < elsTV K a p := by
  rcases le_total (1 / 2) p with hp | hp
  · exact stepTV_lt_elsTV_of_half_le hK ha hp hp1
  -- for `p ≤ 1/2`: the quotient by the rate does not increase, so compare with the rate `1/2`
  have h1 : elsTV K a (1 / 2) / (1 / 2) ≤ elsTV K a p / p :=
    elsTV_div_antitoneOn (by omega) ha ⟨hp0, hp1.le⟩ ⟨by norm_num, by norm_num⟩ hp
  have h2 := stepTV_lt_elsTV_of_half_le hK ha (p := 1 / 2) le_rfl (by norm_num)
  rw [stepTV_eq ha.le (by norm_num)] at h2
  rw [le_div_iff₀ hp0] at h1
  rw [stepTV_eq ha.le hp0.le]
  refine lt_of_lt_of_le ?_ h1
  rw [mul_comm p]
  exact mul_lt_mul_of_pos_right (by linarith) hp0

/-- The distance of ELS is smaller than the probability that the user has a record in the batch. -/
theorem elsTV_lt {K : ℕ} (hK : 1 ≤ K) {a p : ℝ} (ha : 0 ≤ a) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    elsTV K a p < 1 - (1 - p) ^ K := by
  rw [← sum_binomWeight_ne_zero]
  refine (elsTV_le_sum ha hp0.le hp1).trans_lt (Finset.sum_lt_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (dist_le_ind a j) (binomWeight_nonneg_of_mem hp0.le hp1 j)) ⟨Fin.last K, mem_univ _, ?_⟩)
  -- the term `j = K` has a positive weight, and the distance for one shift is smaller than `1`
  have hw : 0 < binomWeight K p (Fin.last K) := by simp [binomWeight, hp0]
  have hne : Fin.last K ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this; omega
  rw [ite_eq_right hne]
  refine mul_lt_mul_of_pos_left ?_ hw
  linarith [Phi_lt_one (a / K * ((Fin.last K : Fin (K + 1)) : ℕ) / 2)]

/-- For a small noise (a large shift `a`) the distance of ELS comes near to this probability. -/
theorem tendsto_elsTV_atTop {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun a => elsTV K a p) Filter.atTop (nhds (1 - (1 - p) ^ K)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- the lower bound is the value of the test `z > a / (2 K)`
  have hlow : ∀ a : ℝ, 0 ≤ a → (1 - (1 - p) ^ K) * (2 * Phi (a / (2 * K)) - 1) ≤ elsTV K a p := fun a ha => by
    refine le_trans ?_ (mixGauss_sub_le_mixTV (binomWeight_nonneg_of_mem hp0 hp1) (sum_binomWeight K p)
      (A := Set.Ioi (a / (2 * K))) measurableSet_Ioi)
    rw [threshold_value hp0 hp1, ← sum_binomWeight_ne_zero, Finset.sum_mul]
    have e : Phi (-(a / (2 * K))) = ∑ j, binomWeight K p j * Phi (-(a / (2 * K))) := by
      rw [← Finset.sum_mul, sum_binomWeight, one_mul]
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (binomWeight_nonneg_of_mem hp0 hp1 j)
    split_ifs with h
    · simp [h]
    · have hj : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 => h (Fin.ext (by simpa using h0))
      have h1 : a / (2 * K) ≤ a / K * (j : ℕ) - a / (2 * K) := by
        have h2 : a / K * 1 ≤ a / K * (j : ℕ) := mul_le_mul_of_nonneg_left hj (by positivity)
        have h3 : a / K * 1 = a / (2 * K) + a / (2 * K) := by field_simp; ring
        linarith
      have h4 := Phi_strictMono.monotone h1
      rw [Phi_neg]
      linarith
  have ht : Filter.Tendsto (fun a : ℝ => (1 - (1 - p) ^ K) * (2 * Phi (a / (2 * K)) - 1)) Filter.atTop
      (nhds (1 - (1 - p) ^ K)) := by
    have h1 := tendsto_Phi_atTop.comp (Filter.tendsto_id.atTop_div_const (r := 2 * (K : ℝ)) (by positivity))
    have h2 := ((h1.const_mul 2).sub_const 1).const_mul (1 - (1 - p) ^ K)
    rw [show (1 - (1 - p) ^ K) * (2 * 1 - 1) = 1 - (1 - p) ^ K by ring] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with a ha using hlow a ha
  · filter_upwards [Filter.eventually_ge_atTop 0] with a ha using elsTV_le ha hp0 hp1

/-- For `0 < δ < p` the calibrated noise of user-level sampling is positive. -/
theorem tvNoise_uls_pos {p δ : ℝ} (hδ : 0 < δ) (hδp : δ < p) (_hp1 : p ≤ 1) :
    0 < tvNoise (fun b : Bool => if b then p else 1 - p) (fun b : Bool => if b then (1 : ℝ) else 0) δ := by
  obtain ⟨c, hc, -, h⟩ := tvNoise_uls_eq hδ hδp
  rw [h]; positivity

/-- For `δ ≥ p` each noise is sufficient for user-level sampling, so the infimum is `0`. -/
theorem tvNoise_uls_eq_zero {p δ : ℝ} (hp0 : 0 ≤ p) (hpδ : p ≤ δ) :
    tvNoise (fun b : Bool => if b then p else 1 - p) (fun b : Bool => if b then (1 : ℝ) else 0) δ = 0 := by
  have hset : {σ : ℝ | 0 < σ ∧ mixTV (fun b : Bool => if b then p else 1 - p)
      (fun b : Bool => (if b then (1 : ℝ) else 0) / σ) ≤ δ} = Set.Ioi 0 := by
    ext σ
    rw [Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun h => h.1, fun hσ => ⟨hσ, ?_⟩⟩
    rw [mixTV_uls hp0 hσ]
    nlinarith [Phi_lt_one (1 / (2 * σ))]
  rw [tvNoise, hset, csInf_Ioi]

/-- **Conjecture 1 of arXiv 2407.07737 for one step and `ε = 0`: the exact set of `δ` where it fails.** -/
theorem tvNoise_binomial_gt_iff {K : ℕ} (hK : 2 ≤ K) {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) :
    (K : ℝ) * tvNoise (fun b : Bool => if b then p else 1 - p) (fun b : Bool => if b then (1 : ℝ) else 0) δ <
      tvNoise (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ)) δ ↔ δ < 1 - (1 - p) ^ K := by
  have hKpos : 0 < K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
  -- Bernoulli's inequality in the simple form `(1 - p) ^ K ≤ 1 - p`
  have hB : (1 - p) ^ K ≤ 1 - p := pow_le_of_le_one (by linarith) (by linarith) hKpos.ne'
  rcases lt_or_ge δ p with hδp | hpδ
  · -- `0 < δ < p`: both calibrated noises are positive
    refine iff_of_true ?_ (by linarith)
    obtain ⟨c, hc, hv, h⟩ := tvNoise_uls_eq hδ hδp
    rw [h]
    refine lt_tvNoise_els hp0.le hp1.le hδ (by positivity) fun σ hσ hle => ?_
    rw [mixTV_els hKpos]
    refine lt_of_le_of_lt ?_ (stepTV_lt_elsTV hK (by positivity) hp0 hp1)
    rw [stepTV_eq (by positivity) hp0.le, ← hv]
    have h2 : c ≤ K / σ / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      rw [mul_one_div, le_div_iff₀ (by positivity)] at hle
      linarith
    have h3 := Phi_strictMono.monotone h2
    exact mul_le_mul_of_nonneg_left (by linarith) hp0.le
  rw [tvNoise_uls_eq_zero hp0.le hpδ, mul_zero]
  constructor
  · -- for `δ ≥ 1 - (1 - p) ^ K` each noise is sufficient
    intro h
    by_contra hge
    rw [not_lt] at hge
    have hset : {σ : ℝ | 0 < σ ∧ mixTV (binomWeight K p) (fun j : Fin (K + 1) => ((j : ℕ) : ℝ) / σ) ≤ δ} = Set.Ioi 0 := by
      ext σ
      rw [Set.mem_ofPred_eq, Set.mem_Ioi]
      refine ⟨fun h => h.1, fun hσ => ⟨hσ, ?_⟩⟩
      rw [mixTV_els hKpos]
      exact (elsTV_lt hKpos (by positivity) hp0 hp1.le).le.trans hge
    rw [tvNoise, hset, csInf_Ioi] at h
    exact lt_irrefl _ h
  · -- for `δ < 1 - (1 - p) ^ K` no small noise is sufficient
    intro h
    obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
      ((tendsto_elsTV_atTop hKpos hp0.le hp1.le).eventually (lt_mem_nhds h))
    have hm : 0 < max a₀ 1 := lt_max_of_lt_right one_pos
    have hs : 0 < K / max a₀ 1 := by positivity
    refine hs.trans (lt_tvNoise_els hp0.le hp1.le hδ hs fun σ hσ hle => ?_)
    rw [mixTV_els hKpos]
    refine ha₀ _ ((le_max_left a₀ 1).trans ?_)
    rw [le_div_iff₀ hm] at hle
    rw [le_div_iff₀ hσ]
    linarith

end DPLean
