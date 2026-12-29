import DPLean.Selection.StoppingTimeOnly
import DPLean.Selection.GaussianWinnerSup

/-!
# A fixed noisy reference and unchanged challengers

| Choice | Setting |
| --- | --- |
| Adjacency | Stopping time: only the real reference mean changes, by at most `Δ` in absolute value. Winner: any one of the `K` real counts changes by at most `Δ`; "reference" is then the name of the changed count. |
| Scores | The challengers have fixed real scores, identical on both data sets. |
| Sampling | The reference has one Gaussian draw with standard deviation `τ`. Each challenger has independent Gaussian noise with standard deviation `σ`, independent of the reference. |
| Observer | One release only, the stopping time or the winning index. All noisy scores stay hidden. |
| Stopping rule | Keep the same reference throughout. Report the earliest check at or above it, or `none`. |
| Winner rule | Include the reference among the candidates and use `τ = σ`. |
| Construction | Set all challenger scores to zero. Vary the reference mean and use the event that the reference survives, or its complement. |

For `T` challengers, `H T σ τ a` integrates `Φ((a + τ z)/σ)^T` against standard normal noise.
With `g = exp ε`, the two gains are `H(a+Δ) - g H(a)` and `1 - H(a) - g (1 - H(a+Δ))`.
`referenceProfile` is the larger of their suprema over real `a`.

* `stopValues_isGreatest` gives this maximum over all scores, admissible changes, both directions
  and all events of `stopTime`, for `T ≥ 1`, `σ > 0`, `τ > 0`, `Δ > 0` and fixed `ε ≥ 0`.
* `oneCountValues_isGreatest` gives the maximum of `winnerDelta` over all real counts with
  `OneCountAdj Δ`, for `K ≥ 2`, `T = K - 1`, `τ = σ > 0`, `Δ > 0` and fixed `ε ≥ 0`.
* `referenceProfile_one` gives `gaussProfile (Δ / (√2 * σ)) ε` for `T = 1`, `τ = σ > 0`,
  `Δ > 0` and `ε ≥ 0`.

## Proof

The derivative ratio for a positive shift of `Φ^T` decreases. Its tangent bounds pass to
products of at most `T` normal distribution functions by `prod_Phi_shift_le`, and to stopping
events by `stopProb_sub_le_oneBitGain`. For a winner event containing the reference, condition
on the noises of the other candidates inside the event. The highest score inside increases by
at most the reference shift. The outside candidates give a product, so the same affine bounds
hold after integration. Increasing the reference mean cannot increase any other candidate's
winning probability.

Match the conditional probability to a translated power of `Φ` at the crossing of the weighted
reference densities. The tangent bounds give the required order on each side. Integration works
for every positive multiplier, including `exp (-ε)` for the complementary event. Exponential
moment bounds give positive gains in both directions. Continuity and the limits at infinity
then give attainment at finite means.

## Scope and earlier work (not in Lean)

The winner theorem fits a noisy plurality vote in which one voter with one vote is added
or removed; for integer counts the value is an upper bound. The stopping theorem fits a
private baseline or threshold against challenger scores from public or disjoint data. If all
candidates are scored on the same private validation set, one patient can change all scores,
and the theorems do not apply. One moved vote changes two counts and is also outside. If all challengers move by the same amount and the reference does not move, subtract this
amount from every score. This is the setting above if the amount is at most `Δ` in absolute
value. The strict and weak stopping rules agree
in law because ties have probability zero. Joint releases, replacement of the reference during
the window, and attainment for integer vote counts are outside these results.

The simple bound is the Gaussian mechanism on the changed score alone,
`gaussProfile (Δ/τ) ε`. Numerical, not in Lean: for `T = 9`, `τ = σ = 2`, `Δ = 1`, `ε = 0.5`
the two suprema are `0.03487` and `0.03043`, and the simple bound is `0.05244`. For
`(1, 1e-5)` and `Δ = 1` the smallest `σ = τ` is `2.97` for `T = 2`, `3.35` for `T = 9` and
`3.54` for `T = 99`, against `3.73` from the simple bound. So the gain is small for many
challengers or for small challenger noise.

Numerical, not in Lean. The formula can fail if the challengers change by different amounts.
Stopping time, `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = ε = 1`, reference mean `0`: the challenger
scores `(0.25, 1.25)` against `(1.25, 1.25)` give about `0.1413`, and the formula gives
`0.1019`. Winner, `K = 4`, `σ = Δ = ε = 1`: the counts `(0, -1, 0, -1)` against
`(0, -2, 0, -2)` give about `0.0772`, and the formula gives `0.0675`. For the winner with
`τ = σ`, a change of one challenger alone is covered. For the winner with `τ ≠ σ`, which has
no theorem here, it is not: with `T = 2`, `τ = 1`, `σ = 0.5`, `Δ = 1`, `ε = 0`, all scores
zero and one challenger raised by `1`, the divergence is about `0.4641` against `0.3561`.

Not in Lean. In the search of 29 December 2026 we did not find either general formula.
*On the Privacy of Selection Mechanisms with Gaussian Noise* (arXiv 2402.06137v2) discusses Rényi bounds (Theorems 6 and 7). For bounded queries it gives a pure bound for
the noisy maximum (Theorem 8) and an ex-post bound for the stopping time (Theorem 10). *Privacy Profiles for Private
Selection* (arXiv 2402.06701v1) bounds selection using additive noise profiles (Theorems 3.2 and 3.3, upper bounds).
*Beyond Laplace and Gaussian* (arXiv 2506.12553v2, Theorem 2) gives the winner the guarantee
of the full noisy vector, for each number of candidates. For two candidates the value was already in `oneCountValues_two_isGreatest`;
`referenceProfile_one` proves in Lean that the two values agree.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace DPLean.FixedNoisyReference

open StopTime

variable {T : ℕ} {σ τ Δ ε : ℝ}

private lemma cdfRatio_anti {s : ℝ} (hs : 0 ≤ s) :
    Antitone fun x => Phi (x + s) / Phi x := by
  have hr : Antitone fun x => phi x / Phi x := by
    have hd (x : ℝ) := (hasDerivAt_phi x).div (hasDerivAt_Phi x) (Phi_pos x).ne'
    refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
    change deriv (phi / Phi) x ≤ 0
    rw [(hd x).deriv]
    have hx : 0 ≤ x * Phi x + phi x := by
      rcases le_or_gt 0 x with h | h
      · exact add_nonneg (mul_nonneg h (Phi_pos _).le) (phi_pos _).le
      · have hm := Phi_neg_lt_mills (neg_pos.mpr h)
        rw [neg_neg, phi_neg, lt_div_iff₀ (neg_pos.mpr h)] at hm
        linarith
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg (phi_pos x).le hx]) (sq_nonneg _)
  have hd (x : ℝ) := ((hasDerivAt_Phi (x + s)).comp_add_const x s).div
    (hasDerivAt_Phi x) (Phi_pos x).ne'
  refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
  change deriv ((fun y => Phi (y + s)) / Phi) x ≤ 0
  rw [(hd x).deriv]
  have h := (div_le_div_iff₀ (Phi_pos (x+s)) (Phi_pos x)).mp (hr (le_add_of_nonneg_right hs))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private def Majorant (T : ℕ) (s l c : ℝ) : Prop :=
  0 ≤ l ∧ 0 ≤ c ∧ 1 - l ≤ c ∧ ∀ x : ℝ, Phi (x + s) ^ T - l * Phi x ^ T ≤ c

private lemma powerTangent (hT : T ≠ 0) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    ∃ l, Majorant T s l (Phi (b + s) ^ T - l * Phi b ^ T) := by
  let D (x : ℝ) := T * Phi x ^ (T - 1) * phi x
  have hd (x : ℝ) : HasDerivAt (fun y => Phi y ^ T) (D x) x := (hasDerivAt_Phi x).pow T
  have hp (x : ℝ) : 0 < D x := by
    have := Phi_pos x
    have := phi_pos x
    unfold D
    positivity
  have hratio : Antitone fun x => D (x + s) / D x := by
    have he (x : ℝ) : D (x + s) / D x =
        (Phi (x + s) / Phi x) ^ (T - 1) * Real.exp (-s * x - s ^ 2 / 2) := by
      have hφ : phi (x + s) = phi x * Real.exp (-s * x - s ^ 2 / 2) := by
        rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add]
        ring_nf
      unfold D
      rw [hφ, div_pow]
      have := Phi_pos x
      have := phi_pos x
      field_simp
    intro x y hxy
    simp only [he]
    refine mul_le_mul (pow_le_pow_left₀ (div_pos (Phi_pos _) (Phi_pos _)).le
      (cdfRatio_anti hs hxy) _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (pow_nonneg (div_pos (Phi_pos _) (Phi_pos _)).le _)
    nlinarith
  let l := D (b + s) / D b
  let f := fun x => Phi (x + s) ^ T - l * Phi x ^ T
  have hf (x : ℝ) : HasDerivAt f (D (x+s) - l * D x) x :=
    ((hd (x+s)).comp_add_const x s).sub ((hd x).const_mul l)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hm (x : ℝ) : f x ≤ f b := by
    rcases le_total x b with hx | hx
    · refine monotoneOn_of_deriv_nonneg (convex_Iic b) hc.continuousOn
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hx self_mem_Iic hx
      rw [interior_Iic] at hy
      rw [(hf y).deriv, sub_nonneg, ← le_div_iff₀ (hp y)]
      exact hratio (le_of_lt hy)
    · refine antitoneOn_of_deriv_nonpos (convex_Ici b) hc.continuousOn
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) self_mem_Ici hx hx
      rw [interior_Ici] at hy
      rw [(hf y).deriv, sub_nonpos, ← div_le_iff₀ (hp y)]
      exact hratio (le_of_lt hy)
  have hl : Tendsto f atBot (𝓝 0) := by
    simpa [f, Function.comp_def, zero_pow hT] using
      ((tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).pow T).sub
        ((tendsto_Phi_atBot.pow T).const_mul l)
  have hu : Tendsto f atTop (𝓝 (1 - l)) := by
    simpa [f, Function.comp_def] using
      ((tendsto_Phi_atTop.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).pow T).sub
        ((tendsto_Phi_atTop.pow T).const_mul l)
  exact ⟨l, (div_pos (hp _) (hp _)).le, le_of_tendsto hl (Eventually.of_forall hm),
    le_of_tendsto hu (Eventually.of_forall hm), hm⟩

private structure Test (T : ℕ) (σ : ℝ) (F : ℝ → ℝ) : Prop where
  meas : Measurable F
  mem : ∀ x, F x ∈ Icc (0 : ℝ) 1
  shift : ∀ {x y l c : ℝ}, x ≤ y → Majorant T ((y - x) / σ) l c → F y - l * F x ≤ c

private lemma shiftBound {F : ℝ → ℝ} (hf : Test T σ F) (hT : T ≠ 0) (hσ : 0 < σ)
    {x y b : ℝ} (hxy : x ≤ y) (hx : F x ≤ Phi b ^ T) : F y ≤ Phi (b + (y - x) / σ) ^ T := by
  obtain ⟨l, hl⟩ := powerTangent hT (div_nonneg (sub_nonneg.mpr hxy) hσ.le) b
  linarith [hf.shift hxy hl, mul_le_mul_of_nonneg_left hx hl.1]

private lemma eqPower (hT : T ≠ 0) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ b, Phi b ^ T = p := by
  have h0 := Real.rpow_pos_of_pos hp (T : ℝ)⁻¹
  have h1 : p ^ ((T : ℝ)⁻¹) < 1 := Real.rpow_lt_one hp.le hp' (by positivity)
  exact ⟨probit (p ^ ((T : ℝ)⁻¹)), by rw [Phi_probit h0 h1, Real.rpow_inv_natCast_pow hp.le hT]⟩

private lemma power_lt (hT : T ≠ 0) (x : ℝ) : Phi x ^ T < 1 :=
  pow_lt_one₀ (Phi_pos _).le (Phi_lt_one _) hT

private lemma shiftStrict {F : ℝ → ℝ} (hf : Test T σ F) (hT : T ≠ 0) (hσ : 0 < σ)
    {x y b : ℝ} (hxy : x ≤ y) (hx : F x < Phi b ^ T) : F y < Phi (b + (y - x) / σ) ^ T := by
  obtain ⟨p, hp, hp'⟩ := exists_between hx
  obtain ⟨a, ha⟩ := eqPower hT ((hf.mem x).1.trans_lt hp) (hp'.trans (power_lt hT b))
  have hab : a < b := by
    by_contra! hn
    exact hp'.not_ge (ha ▸ pow_le_pow_left₀ (Phi_pos _).le (Phi_strictMono.monotone hn) T)
  exact (shiftBound hf hT hσ hxy (hp.le.trans ha.ge)).trans_lt
    (pow_lt_pow_left₀ (Phi_strictMono (add_lt_add_left hab _)) (Phi_pos _).le hT)

private def Crosses (F G : ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ x, r ≤ x → F x ≤ G x) ∧ (∀ x, x ≤ r → G x ≤ F x)

private lemma matchCurve {F : ℝ → ℝ} (hf : Test T σ F) (hT : T ≠ 0) (hσ : 0 < σ) (r : ℝ) :
    Crosses F (fun _ => 0) r ∨ Crosses F (fun _ => 1) r ∨
    ∃ a, Crosses F (fun x => Phi ((x + a) / σ) ^ T) r := by
  rcases (hf.mem r).1.eq_or_lt with he | h0
  · left
    refine ⟨fun x hx => ?_, fun x _ => (hf.mem x).1⟩
    by_contra! hn
    obtain ⟨p, hp, hp'⟩ := exists_between hn
    obtain ⟨b, hb⟩ := eqPower hT hp (hp'.trans_le (hf.mem x).2)
    have ht := shiftBound hf hT hσ hx (he.ge.trans (pow_pos (Phi_pos (b - (x-r)/σ)) T).le)
    rw [sub_add_cancel, hb] at ht
    exact hp'.not_ge ht
  rcases (hf.mem r).2.eq_or_lt with he | h1
  · right
    left
    refine ⟨fun x _ => (hf.mem x).2, fun x hx => ?_⟩
    by_contra! hn
    obtain ⟨p, hp, hp'⟩ := exists_between hn
    obtain ⟨b, hb⟩ := eqPower hT ((hf.mem x).1.trans_lt hp) hp'
    exact (power_lt hT _).not_ge (he.ge.trans (shiftBound hf hT hσ hx (hp.le.trans hb.ge)))
  obtain ⟨b, hb⟩ := eqPower hT h0 h1
  right
  right
  refine ⟨σ*b-r, fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [show (x + (σ*b-r)) / σ = b + (x-r)/σ by field_simp; ring]
    exact shiftBound hf hT hσ hx hb.ge
  · by_contra! hn
    have h := shiftStrict hf hT hσ hx hn
    rw [show (x + (σ*b-r)) / σ + (r-x)/σ = b by field_simp; ring, hb] at h
    exact lt_irrefl _ h

private noncomputable def avg (τ μ : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ z, F (μ + τ * z) ∂(gaussianReal 0 1)

private lemma avg_shift (τ μ t : ℝ) (F : ℝ → ℝ) :
    avg τ (μ + τ * t) F =
      ∫ z, Real.exp (t * z - t^2 / 2) * F (μ + τ * z) ∂(gaussianReal 0 1) := by
  rw [avg, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_sub_right_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change phi (z-t) * F (μ + τ * t + τ * (z-t)) =
    phi z * (Real.exp (t * z - t^2 / 2) * F (μ + τ * z))
  rw [show μ + τ * t + τ * (z-t) = μ + τ * z by ring, ← mul_assoc, phi_eq, phi_eq,
    mul_assoc _ _ (Real.exp (t*z-t^2/2)),
    ← Real.exp_add]
  ring_nf

private lemma unitInt {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hm : Measurable f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1) : Integrable f ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
  exact (hb z).2

private lemma avg_gap {F : ℝ → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (τ μ t e : ℝ) :
    avg τ (μ + τ * t) F - Real.exp e * avg τ μ F =
      (∫ z, (Real.exp (t*z - t^2/2) - Real.exp e) * F (μ + τ*z) ∂(gaussianReal 0 1)) ∧
    Integrable (fun z => (Real.exp (t*z - t^2/2) - Real.exp e) * F (μ + τ*z)) (gaussianReal 0 1) := by
  have hi : Integrable (fun z => Real.exp (t*z - t^2/2)) (gaussianReal 0 1) := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal t).mul_const _
  have hm' : Measurable (fun z => F (μ + τ*z)) := hm.comp (by fun_prop : Measurable (fun z => μ + τ*z))
  have hu : Integrable (fun z => F (μ + τ*z)) (gaussianReal 0 1) := unitInt hm' (fun _ => hb _)
  have hi' : Integrable (fun z => Real.exp (t*z - t^2/2) * F (μ + τ*z)) (gaussianReal 0 1) := by
    refine hi.mul_bdd (c := 1) hm'.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  simp_rw [sub_mul]
  refine ⟨?_, hi'.sub (hu.const_mul _)⟩
  rw [avg_shift, integral_sub hi' (hu.const_mul _), integral_const_mul, avg]

private lemma crossGap {F G : ℝ → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (gm : Measurable G) (gb : ∀ x, G x ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ)
    {μ t e : ℝ} (ht : 0 < t) (hc : Crosses F G (μ + τ * ((e + t^2/2)/t))) :
    avg τ (μ + τ * t) F - Real.exp e * avg τ μ F ≤
      avg τ (μ + τ * t) G - Real.exp e * avg τ μ G := by
  obtain ⟨ef, hf⟩ := avg_gap hm hb τ μ t e
  obtain ⟨eg, hg⟩ := avg_gap gm gb τ μ t e
  rw [ef, eg]
  refine integral_mono hf hg fun z => ?_
  rcases le_total ((e + t^2/2)/t) z with hz | hz
  · exact mul_le_mul_of_nonneg_left (hc.1 _ (by gcongr))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ ht).mp hz])))
  · exact mul_le_mul_of_nonpos_left (hc.2 _ (by gcongr))
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ ht).mp hz])))

/-- Probability of keeping a noisy reference of mean `a` against `T` challengers of score zero. -/
noncomputable def H (T : ℕ) (σ τ a : ℝ) : ℝ :=
  ∫ z, Phi ((a + τ*z) / σ) ^ T ∂(gaussianReal 0 1)

private lemma powerMem (x : ℝ) : Phi x ^ T ∈ Icc (0 : ℝ) 1 :=
  ⟨(pow_pos (Phi_pos _) _).le, pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le⟩

private lemma powerMeas (σ τ a : ℝ) (T : ℕ) :
    Measurable fun z => Phi ((a + τ*z) / σ) ^ T := by
  have := continuous_Phi
  fun_prop

private lemma Hmono (T : ℕ) (hσ : 0 < σ) (τ : ℝ) : Monotone (H T σ τ) := by
  intro a b hab
  unfold H
  refine integral_mono (unitInt (powerMeas ..) fun _ => powerMem _)
    (unitInt (powerMeas ..) fun _ => powerMem _) fun z => ?_
  exact pow_le_pow_left₀ (Phi_pos _).le (Phi_strictMono.monotone (by gcongr)) _

private lemma avg_mem {F : ℝ → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (τ μ : ℝ) : avg τ μ F ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun z => (hb _).1, ?_⟩
  have hi : Integrable (fun z => F (μ + τ*z)) (gaussianReal 0 1) := by
    exact unitInt (hm.comp (by fun_prop : Measurable (fun z => μ + τ*z))) fun _ => hb _
  simpa [avg] using integral_mono hi (integrable_const (1 : ℝ)) (fun z => (hb _).2)

private lemma directed {F : ℝ → ℝ} (hf : Test T σ F) (hT : T ≠ 0) (hσ : 0 < σ)
    (hτ : 0 < τ) {μ d e M : ℝ} (hd : 0 ≤ d) (hd' : d ≤ Δ) (h0 : 0 ≤ M)
    (h1 : 1 - Real.exp e ≤ M)
    (hM : ∀ a, H T σ τ (a + Δ) - Real.exp e * H T σ τ a ≤ M) :
    avg τ (μ + d) F - Real.exp e * avg τ μ F ≤ M := by
  rcases hd.eq_or_lt with he | hp
  · rw [← he, add_zero, ← one_sub_mul]
    have hh := avg_mem hf.meas hf.mem τ μ
    rcases le_total 0 (1 - Real.exp e) with h | h
    · exact (mul_le_of_le_one_right h hh.2).trans h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h hh.1).trans h0
  let t := d / τ
  have ht : 0 < t := div_pos hp hτ
  have heq : τ * t = d := mul_div_cancel₀ _ hτ.ne'
  rw [← heq]
  rcases matchCurve hf hT hσ (μ + τ * ((e + t^2/2)/t)) with hc | hc | ⟨a,hc⟩
  · refine (crossGap hf.meas hf.mem measurable_const (fun _ => ⟨le_rfl, zero_le_one⟩) hτ ht hc).trans ?_
    simpa [avg] using h0
  · refine (crossGap hf.meas hf.mem measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) hτ ht hc).trans ?_
    simpa [avg] using h1
  · have hm : Measurable fun x => Phi ((x + a) / σ) ^ T := by
      have := continuous_Phi
      fun_prop
    refine (crossGap hf.meas hf.mem hm (fun _ => powerMem _) hτ ht hc).trans ?_
    have hh (v : ℝ) : avg τ v (fun x => Phi ((x + a) / σ) ^ T) = H T σ τ (v+a) := by
      unfold avg H
      simp_rw [add_right_comm v _ a]
    rw [hh, hh, heq, add_right_comm μ d a]
    exact (sub_le_sub (Hmono T hσ τ (by linarith : μ + a + d ≤ μ + a + Δ)) le_rfl).trans (hM _)

private lemma weightedBound (hσ : 0 < σ) {f : ℝ → ℝ} (r B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ a, f a ≤ B * ∫ z, Phi ((a + r*z) / σ) ∂(gaussianReal 0 1))
    {c : ℝ} (hc : 0 < c) :
    BddAbove (range fun a => Real.exp (-(c*a)) * f a) := by
  let C := mgf (fun x : ℝ => x) (gaussianReal 0 1) (-(c*σ))
  have hu (x : ℝ) : Phi x ≤ Real.exp (c*σ*x) * C := by
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun z : ℝ => z) x
      (neg_nonpos.mpr (mul_pos hc hσ).le) (integrable_exp_mul_gaussianReal _)
    rw [neg_neg] at h
    exact h
  refine ⟨B * ∫ z, Real.exp (c*r*z) * C ∂(gaussianReal 0 1), ?_⟩
  rintro _ ⟨a, rfl⟩
  refine (mul_le_mul_of_nonneg_left (hf a) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) hB
  · exact (integrable_Phi (by fun_prop)).const_mul _
  · exact (integrable_exp_mul_gaussianReal _).mul_const _
  · intro z
    refine (mul_le_mul_of_nonneg_left (hu _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, show -(c*a) + c*σ*((a + r*z)/σ) = c*r*z by field_simp; ring]

private lemma grows {f : ℝ → ℝ} (hp : 0 < f 0) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hb : ∀ c : ℝ, 0 < c → BddAbove (range fun a => Real.exp (-(c*a)) * f a)) :
    ∃ a, Real.exp ε * f a < f (a + Δ) := by
  let c := (ε + 1) / Δ
  let w := fun a => Real.exp (-(c*a)) * f a
  have hc : 0 < c := by unfold c; positivity
  have hsup : 0 < ⨆ a, w a := (mul_pos (Real.exp_pos _) hp).trans_le (le_ciSup (hb c hc) 0)
  by_contra! hn
  have hu : (⨆ a, w a) ≤ Real.exp (-1) * (⨆ a, w a) := by
    refine ciSup_le fun x => ?_
    have hx := hn (x - Δ)
    rw [sub_add_cancel] at hx
    calc
      w x ≤ Real.exp (-(c*x)) * (Real.exp ε * f (x - Δ)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ = Real.exp (-1) * w (x - Δ) := by
        unfold w
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        have : c * Δ = ε+1 := div_mul_cancel₀ _ hΔ.ne'
        rw [show -(c*x) + ε = -1 + -(c*(x-Δ)) by linarith]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup (hb c hc) _) (Real.exp_pos _).le
  exact (mul_lt_of_lt_one_left hsup (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).not_ge hu

private lemma Hcontinuous (T : ℕ) (σ τ : ℝ) : Continuous (H T σ τ) := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun a => (powerMeas σ τ a T).aestronglyMeasurable)
    (fun a => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (powerMem _).1]
    exact (powerMem _).2
  · have := continuous_Phi
    fun_prop

private lemma Hlimit {l : Filter ℝ} [l.IsCountablyGenerated] {p : ℝ}
    (hl : ∀ z : ℝ, Tendsto (fun a => Phi ((a + τ*z)/σ) ^ T) l (𝓝 p)) :
    Tendsto (H T σ τ) l (𝓝 p) := by
  have he : (∫ _ : ℝ, p ∂(gaussianReal 0 1)) = p := by simp
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun a => (powerMeas σ τ a T).aestronglyMeasurable)
    (Eventually.of_forall fun a => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ hl)
  rw [Real.norm_of_nonneg (powerMem _).1]
  exact (powerMem _).2

private structure Peak (f : ℝ → ℝ) : Prop where
  pos : 0 < ⨆ a, f a
  upper : ∀ a, f a ≤ ⨆ x, f x
  attains : ∃ a, f a = ⨆ x, f x

private lemma peakOfLimits {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ}
    (hl : Tendsto f atBot (𝓝 l)) (hr : Tendsto f atTop (𝓝 r))
    (hl' : l ≤ 0) (hr' : r ≤ 0) {x : ℝ} (hx : 0 < f x) : Peak f := by
  have he : ∀ᶠ y in cocompact ℝ, f y ≤ f x := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨(hl.eventually_lt_const (hl'.trans_lt hx)).mono fun _ => le_of_lt,
      (hr.eventually_lt_const (hr'.trans_lt hx)).mono fun _ => le_of_lt⟩
  obtain ⟨a, ha⟩ := hf.exists_forall_ge' x he
  have hg : IsGreatest (range f) (f a) := ⟨⟨a, rfl⟩, by rintro _ ⟨b, rfl⟩; exact ha b⟩
  have heq := hg.isLUB.ciSup_eq
  exact ⟨hx.trans_le ((ha x).trans heq.ge), fun b => (ha b).trans heq.ge, a, heq.symm⟩

/-- Gain for retaining the reference when its mean increases by `Δ`. -/
noncomputable def keepGap (T : ℕ) (σ τ Δ ε a : ℝ) : ℝ :=
  H T σ τ (a + Δ) - Real.exp ε * H T σ τ a

/-- Gain for replacing the reference in the reverse comparison. -/
noncomputable def replaceGap (T : ℕ) (σ τ Δ ε a : ℝ) : ℝ :=
  1 - H T σ τ a - Real.exp ε * (1 - H T σ τ (a + Δ))

private lemma peaks (hT : T ≠ 0) (hσ : 0 < σ) (τ : ℝ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    Peak (keepGap T σ τ Δ ε) ∧ Peak (replaceGap T σ τ Δ ε) := by
  have hl : Tendsto (H T σ τ) atBot (𝓝 0) := by
    refine Hlimit fun z => ?_
    simpa [Function.comp_def, zero_pow hT] using
      (tendsto_Phi_atBot.comp ((tendsto_atBot_add_const_right atBot (τ*z) tendsto_id).atBot_div_const hσ)).pow T
  have hr : Tendsto (H T σ τ) atTop (𝓝 1) := by
    refine Hlimit fun z => ?_
    simpa [Function.comp_def] using
      (tendsto_Phi_atTop.comp ((tendsto_atTop_add_const_right atTop (τ*z) tendsto_id).atTop_div_const hσ)).pow T
  have hl' := hl.comp (tendsto_atBot_add_const_right atBot Δ tendsto_id)
  have hr' := hr.comp (tendsto_atTop_add_const_right atTop Δ tendsto_id)
  have hi (a : ℝ) : Integrable (fun z => Phi ((a + τ*z)/σ)^T) (gaussianReal 0 1) :=
    unitInt (powerMeas ..) fun _ => powerMem _
  have hu (a : ℝ) : H T σ τ a ≤ ∫ z, Phi ((a + τ*z)/σ) ∂(gaussianReal 0 1) :=
    integral_mono (hi a) (integrable_Phi (by fun_prop))
      fun _ => pow_le_of_le_one (Phi_pos _).le (Phi_lt_one _).le hT
  have h0 : 0 < H T σ τ 0 := by
    rw [H, integral_pos_iff_support_of_nonneg (fun _ => (powerMem _).1) (hi 0)]
    have hs : Function.support (fun z => Phi ((0 + τ*z)/σ)^T) = Set.univ :=
      Set.eq_univ_of_forall fun z => (pow_pos (Phi_pos _) T).ne'
    rw [hs, measure_univ]
    exact one_pos
  have h1 : H T σ τ 0 < 1 := (hu 0).trans_lt (integral_Phi_lt_one (by fun_prop))
  have hc := Hcontinuous T σ τ
  have hg := Real.one_le_exp hε
  constructor
  · obtain ⟨x, hx⟩ := grows h0 hΔ hε (fun _ h => weightedBound hσ τ 1 zero_le_one
      (fun a => by simpa using hu a) h)
    refine peakOfLimits (x := x) (by unfold keepGap; fun_prop)
      (hl'.sub (hl.const_mul (Real.exp ε))) (hr'.sub (hr.const_mul (Real.exp ε)))
      (by simp) (by linarith) (sub_pos.mpr hx)
  · let f := fun a => 1 - H T σ τ (-a)
    have hb (a : ℝ) : f a ≤ T * ∫ z, Phi ((a + -τ*z)/σ) ∂(gaussianReal 0 1) := by
      have he : f a = ∫ z, 1 - Phi ((-a + τ*z)/σ)^T ∂(gaussianReal 0 1) := by
        rw [integral_sub (integrable_const _) (hi _)]
        simp [f, H]
      rw [he, ← integral_const_mul]
      refine integral_mono ((integrable_const _).sub (hi _))
        ((integrable_Phi (by fun_prop)).const_mul _) fun z => ?_
      rw [show (a + -τ*z)/σ = -((-a + τ*z)/σ) by ring, Phi_neg]
      have h := one_add_mul_le_pow (a := Phi ((-a + τ*z)/σ) - 1)
        (by linarith [Phi_pos ((-a + τ*z)/σ)]) T
      rw [show 1 + (Phi ((-a + τ*z)/σ) - 1) = Phi ((-a + τ*z)/σ) by ring] at h
      linarith
    obtain ⟨x, hx⟩ := grows (f := f) (by simpa [f] using sub_pos.mpr h1) hΔ hε
      (fun _ h => weightedBound hσ (-τ) T (by positivity) hb h)
    refine peakOfLimits (x := -(x + Δ)) (by unfold replaceGap; fun_prop)
      ((hl.const_sub 1).sub ((hl'.const_sub 1).const_mul (Real.exp ε)))
      ((hr.const_sub 1).sub ((hr'.const_sub 1).const_mul (Real.exp ε)))
      (by linarith) (by simp) ?_
    rw [replaceGap, show -(x + Δ) + Δ = -x by ring]
    exact sub_pos.mpr hx

/-- The larger of the two suprema for one fixed privacy parameter. -/
noncomputable def referenceProfile (T : ℕ) (σ τ Δ ε : ℝ) : ℝ :=
  max (⨆ a, keepGap T σ τ Δ ε a) (⨆ a, replaceGap T σ τ Δ ε a)

private lemma bothBounds {F : ℝ → ℝ} (hf : Test T σ F) (hT : T ≠ 0) (hσ : 0 < σ)
    (hτ : 0 < τ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (μ : ℝ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ Δ) :
    avg τ (μ+d) F - Real.exp ε * avg τ μ F ≤ (⨆ a, keepGap T σ τ Δ ε a) ∧
    1 - avg τ μ F - Real.exp ε * (1 - avg τ (μ+d) F) ≤ (⨆ a, replaceGap T σ τ Δ ε a) := by
  obtain ⟨hl, hr⟩ := peaks hT hσ τ hΔ hε
  have hg := Real.one_le_exp hε
  refine ⟨directed hf hT hσ hτ hd hd' hl.pos.le (by linarith [hl.pos]) hl.upper, ?_⟩
  let R := ⨆ a, replaceGap T σ τ Δ ε a
  have hR : 0 < R := hr.pos
  have hp := Real.exp_pos ε
  have hu (a : ℝ) : H T σ τ (a+Δ) - Real.exp (-ε) * H T σ τ a ≤
      (R + Real.exp ε - 1) / Real.exp ε := by
    have h : replaceGap T σ τ Δ ε a ≤ R := hr.upper a
    unfold replaceGap at h
    rw [Real.exp_neg]
    field_simp
    linarith
  have h := directed hf hT hσ hτ (μ := μ) (e := -ε) hd hd' (div_nonneg
    (by linarith : 0 ≤ R + Real.exp ε - 1) hp.le) (by
      rw [Real.exp_neg]
      field_simp
      linarith) hu
  rw [Real.exp_neg] at h
  field_simp at h
  change _ ≤ R
  linarith

private lemma products {ι : Type*} {J : Finset ι} (hJ : J.card ≤ T) {s l c : ℝ}
    (hs : 0 ≤ s) (hm : Majorant T s l c) (a : ι → ℝ) :
    (∏ i ∈ J, Phi (a i + s)) - l * (∏ i ∈ J, Phi (a i)) ≤ c := by
  rcases J.eq_empty_or_nonempty with rfl | hn
  · simpa using hm.2.2.1
  obtain ⟨b, hb, h⟩ := prod_Phi_shift_le hn hJ hs a
  rw [hb]
  exact (sub_le_sub h le_rfl).trans (hm.2.2.2 b)

section Stopping

variable {ρ : ℝ≥0}

/-- Average the event probability for `stopTime` over one independent reference draw. -/
noncomputable def stopChance (ρ : ℝ≥0) (τ μ : ℝ) (v : Fin T → ℝ)
    (A : Finset (Option (Fin T))) : ℝ :=
  ∫ z, (scoreLaw ρ v).real (stopTime (fun _ => μ + τ*z) ⁻¹' A) ∂(gaussianReal 0 1)

/-- Gains of all stopping events for both orders of the reference means, with fixed challengers. -/
def stopValues (T : ℕ) (ρ : ℝ≥0) (τ Δ ε : ℝ) : Set ℝ :=
  {x | ∃ (v : Fin T → ℝ) (A : Finset (Option (Fin T))) (μ ν : ℝ),
    |μ - ν| ≤ Δ ∧ x = stopChance ρ τ μ v A - Real.exp ε * stopChance ρ τ ν v A}

private lemma stopTest (hρ : 0 < ρ) (v : Fin T → ℝ) (A : Finset (Option (Fin T))) :
    Test T ρ (fun x => (scoreLaw ρ v).real (stopTime (fun _ => x) ⁻¹' A)) := by
  have hσ : (0 : ℝ) < ρ := by exact_mod_cast hρ
  refine ⟨?_, fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩
  · simp_rw [scoreLaw_stopTime hρ.ne', stopProb]
    refine Finset.measurable_fun_sum _ fun o _ => ?_
    have hm := continuous_Phi.measurable
    cases o <;> simp only [stopLaw] <;> fun_prop
  intro x y l c hxy hm
  let s := (y-x)/(ρ : ℝ)
  let a := fun i => (x - v i)/(ρ : ℝ)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxy) hσ.le
  have he (i : Fin T) : (y - v i)/(ρ : ℝ) = a i + s := by unfold a s; ring
  simp only [scoreLaw_stopTime hρ.ne', he]
  refine (stopProb_sub_le_oneBitGain (p := fun i => 1 - Phi (a i + s))
    (q := fun i => 1 - Phi (a i)) (fun _ => sub_nonneg.mpr (Phi_lt_one _).le)
    (fun _ => sub_le_sub_left (Phi_strictMono.monotone (le_add_of_nonneg_right hs)) _)
    (fun _ => sub_le_self _ (Phi_pos _).le) hm.1 A).trans (max_le hm.2.1 ?_)
  unfold oneBitGain
  refine Finset.sup'_le _ _ fun J _ => ?_
  simp only [sub_sub_cancel]
  exact products (by simpa using J.card_le_univ) hs hm a

private lemma stopComplement (hρ : 0 < ρ) (τ μ : ℝ) (v : Fin T → ℝ)
    (A : Finset (Option (Fin T))) :
    stopChance ρ τ μ v Aᶜ = 1 - stopChance ρ τ μ v A := by
  have eq (x : ℝ) : (scoreLaw ρ v).real (stopTime (fun _ => x) ⁻¹' (Aᶜ : Finset _)) =
      1 - (scoreLaw ρ v).real (stopTime (fun _ => x) ⁻¹' A) := by
    have h := sum_stopLaw fun i => 1 - Phi ((x - v i) / ρ)
    rw [← Finset.sum_add_sum_compl A] at h
    rw [scoreLaw_stopTime hρ.ne', scoreLaw_stopTime hρ.ne', stopProb, stopProb]
    linarith
  have hf := stopTest hρ v A
  have hi : Integrable (fun z => (scoreLaw ρ v).real (stopTime (fun _ => μ + τ*z) ⁻¹' A))
      (gaussianReal 0 1) :=
    unitInt (hf.meas.comp (by fun_prop : Measurable (fun z => μ + τ*z))) fun _ => hf.mem _
  unfold stopChance
  simp_rw [eq]
  rw [integral_sub (integrable_const _) hi]
  simp

private lemma stopUpper (hT : T ≠ 0) (hρ : 0 < ρ) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (v : Fin T → ℝ) (A : Finset (Option (Fin T))) {μ ν : ℝ} (h : |μ - ν| ≤ Δ) :
    stopChance ρ τ μ v A - Real.exp ε * stopChance ρ τ ν v A ≤ referenceProfile T ρ τ Δ ε := by
  have hσ : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rcases le_total ν μ with he | he
  · have hu := (bothBounds (stopTest hρ v A) hT hσ hτ hΔ hε ν
      (sub_nonneg.mpr he) (abs_le.mp h).2).1
    rw [show ν + (μ - ν) = μ by ring] at hu
    exact hu.trans (le_max_left _ _)
  · have hu := (bothBounds (stopTest hρ v Aᶜ) hT hσ hτ hΔ hε μ
      (sub_nonneg.mpr he) (by linarith [(abs_le.mp h).1])).2
    rw [show μ + (ν - μ) = ν by ring] at hu
    change 1 - stopChance ρ τ μ v Aᶜ - Real.exp ε * (1 - stopChance ρ τ ν v Aᶜ) ≤ _ at hu
    rw [stopComplement hρ, stopComplement hρ, sub_sub_cancel, sub_sub_cancel] at hu
    exact hu.trans (le_max_right _ _)

private lemma noStop (hρ : 0 < ρ) (T : ℕ) (τ a : ℝ) :
    stopChance ρ τ a (fun _ : Fin T => 0) {none} = H T ρ τ a := by
  unfold stopChance H
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine (scoreLaw_stopTime hρ.ne' (fun _ => a + τ*z) (fun _ : Fin T => 0) {none}).trans ?_
  rw [stopProb, Finset.sum_singleton, stopLaw]
  simp

/-- For each fixed `ε`, equal challengers attain the upper bound for the stopping time. -/
theorem stopValues_isGreatest {T : ℕ} (hT : 1 ≤ T) {σ : ℝ≥0} (hσ : 0 < σ)
    {τ Δ ε : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (stopValues T σ τ Δ ε) (referenceProfile T σ τ Δ ε) := by
  have ht : T ≠ 0 := by omega
  obtain ⟨hl, hr⟩ := peaks ht (show (0 : ℝ) < σ by exact_mod_cast hσ) τ hΔ hε
  constructor
  · unfold referenceProfile
    rcases le_total (⨆ a, keepGap T σ τ Δ ε a) (⨆ a, replaceGap T σ τ Δ ε a) with he | he
    · obtain ⟨a, ha⟩ := hr.attains
      refine ⟨fun _ => 0, ({none} : Finset (Option (Fin T)))ᶜ, a, a+Δ, by
        rw [abs_le]; constructor <;> linarith, ?_⟩
      rw [max_eq_right he, ← ha, stopComplement hσ, stopComplement hσ, noStop hσ, noStop hσ]
      rfl
    · obtain ⟨a, ha⟩ := hl.attains
      refine ⟨fun _ => 0, {none}, a+Δ, a, by simp [abs_of_pos hΔ], ?_⟩
      rw [max_eq_left he, ← ha, noStop hσ, noStop hσ]
      rfl
  · rintro _ ⟨v, A, μ, ν, h, rfl⟩
    exact stopUpper ht hσ hτ hΔ hε v A h

end Stopping

section Winner

private noncomputable abbrev draws (I : Type) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi fun _ : I => gaussianReal 0 1

private lemma productReal {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set (X × Y)} (hs : MeasurableSet S) :
    (P.prod Q).real S = ∫ x, Q.real (Prod.mk x ⁻¹' S) ∂P := by
  rw [measureReal_def, Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

private lemma drawBox {I : Type} [Fintype I] (hσ : 0 < σ) (v : I → ℝ) (x : ℝ) :
    (draws I).real {z | ∀ i, v i + σ*z i < x} = ∏ i, Phi ((x - v i)/σ) := by
  have he : {z : I → ℝ | ∀ i, v i + σ*z i < x} =
      Set.univ.pi fun i => Iio ((x - v i)/σ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Iio, lt_div_iff₀ hσ]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [he, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => measureReal_congr Iio_ae_eq_Iic

variable {I : Type} [Fintype I]

private noncomputable def entry (σ : ℝ) (v : I → ℝ) (x : ℝ) (z : I → ℝ) : Option I → ℝ
  | none => x
  | some i => v i + σ*z i

private noncomputable def insideTop (σ : ℝ) (v : I → ℝ) (x : ℝ) (z : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (entry σ v x z)

private lemma topContinuous {X : Type} [TopologicalSpace X] (σ : ℝ) (v : I → ℝ)
    {x : X → ℝ} {z : X → I → ℝ} (hx : Continuous x) (hz : Continuous z) :
    Continuous fun u => insideTop σ v (x u) (z u) := by
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ => ?_
  cases j with
  | none => exact hx
  | some i => exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp hz))

private lemma topShift (σ : ℝ) (v : I → ℝ) {x y : ℝ} (hxy : x ≤ y) (z : I → ℝ) :
    insideTop σ v y z ≤ insideTop σ v x z + (y-x) := by
  refine Finset.sup'_le _ _ fun j _ => ?_
  have hj : entry σ v x z j ≤ insideTop σ v x z :=
    Finset.le_sup' (entry σ v x z) (Finset.mem_univ _)
  cases j <;> simp only [entry] at hj ⊢ <;> linarith

variable (p : Fin T → Prop) [DecidablePred p]

private def selected (σ : ℝ) (v : Fin T → ℝ) (x : ℝ) : Set (Fin T → ℝ) :=
  {z | ∀ i : {i // ¬p i}, v i + σ*z i <
    insideTop σ (fun j : Subtype p => v j) x (fun j => z j)}

private noncomputable def selectProb (σ : ℝ) (v : Fin T → ℝ) (x : ℝ) : ℝ :=
  (draws (Fin T)).real (selected p σ v x)

private lemma selectedMeas {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (σ : ℝ) (v : Fin T → ℝ) {x : X → ℝ} {z : X → Fin T → ℝ}
    (hx : Continuous x) (hz : Continuous z) :
    MeasurableSet {u | z u ∈ selected p σ v (x u)} := by
  change MeasurableSet {u | ∀ i : {i // ¬p i}, v i + σ*z u i <
    insideTop σ (fun j : Subtype p => v j) (x u) (fun j => z u j)}
  rw [Set.ofPred_forall]
  have ht := topContinuous σ (fun j : Subtype p => v j) hx
    (z := fun u j => z u j.val) (continuous_pi fun j => (continuous_apply j.val).comp hz)
  exact MeasurableSet.iInter fun i => (isOpen_lt
    (continuous_const.add (continuous_const.mul ((continuous_apply i.val).comp hz))) ht).measurableSet

private noncomputable def sectionProb (σ : ℝ) (v : Fin T → ℝ) (x : ℝ)
    (z : Subtype p → ℝ) : ℝ :=
  ∏ i : {i // ¬p i}, Phi ((insideTop σ (fun j : Subtype p => v j) x z - v i)/σ)

private lemma sectionEq (hσ : 0 < σ) (v : Fin T → ℝ) (x : ℝ) :
    selectProb p σ v x = ∫ z, sectionProb p σ v x z ∂(draws (Subtype p)) := by
  let S : Set ((Subtype p → ℝ) × ({i // ¬p i} → ℝ)) :=
    {r | ∀ i, v i.val + σ*r.2 i < insideTop σ (fun j : Subtype p => v j) x r.1}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) ?_
    exact (topContinuous _ _ continuous_const continuous_fst).measurable
  have he := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T => gaussianReal 0 1)
    p).measure_preimage hs.nullMeasurableSet
  have h : selectProb p σ v x =
      ((draws (Subtype p)).prod (draws {i // ¬p i})).real S := congrArg ENNReal.toReal he
  rw [h, productReal _ _ hs]
  exact integral_congr_ae (ae_of_all _ fun z =>
    drawBox hσ (fun i : {i // ¬p i} => v i) (insideTop σ (fun j : Subtype p => v j) x z))

private lemma sectionInt (σ : ℝ) (v : Fin T → ℝ) (x : ℝ) :
    Integrable (sectionProb p σ v x) (draws (Subtype p)) := by
  refine unitInt ?_ fun z => ⟨Finset.prod_nonneg fun i _ => (Phi_pos _).le,
    Finset.prod_le_one₀ (fun i _ => (Phi_pos _).le) fun i _ => (Phi_lt_one _).le⟩
  have ht : Continuous (insideTop σ (fun j : Subtype p => v j) x) :=
    topContinuous _ _ continuous_const continuous_id
  have hm := continuous_Phi.measurable
  unfold sectionProb
  fun_prop

private lemma selectTest (hσ : 0 < σ) (v : Fin T → ℝ) : Test T σ (selectProb p σ v) := by
  refine ⟨?_, fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩
  · have hs := selectedMeas p σ v (X := ℝ × (Fin T → ℝ)) continuous_fst continuous_snd
    exact (measurable_measure_prodMk_left (ν := draws (Fin T)) hs).ennreal_toReal
  intro x y l c hxy hm
  rw [sectionEq p hσ, sectionEq p hσ, ← integral_const_mul,
    ← integral_sub (sectionInt ..) ((sectionInt ..).const_mul _)]
  have he : (∫ _ : Subtype p → ℝ, c ∂(draws (Subtype p))) = c := by simp
  conv_rhs => rw [← he]
  refine integral_mono ((sectionInt ..).sub ((sectionInt ..).const_mul _)) (integrable_const _) fun z => ?_
  let m := fun w => insideTop σ (fun j : Subtype p => v j) w z
  have ht : m y ≤ m x + (y-x) := topShift _ _ hxy z
  have hn : (Finset.univ : Finset {i // ¬p i}).card ≤ T := by
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_injective (fun i : {i // ¬p i} => i.val)
      Subtype.val_injective).trans (Fintype.card_fin T).le
  refine le_trans (sub_le_sub ?_ le_rfl) (products hn (div_nonneg (sub_nonneg.mpr hxy) hσ.le)
    hm (fun i : {i // ¬p i} => (m x - v i)/σ))
  refine Finset.prod_le_prod₀ (fun i _ => (Phi_pos _).le) fun i _ => Phi_strictMono.monotone ?_
  change (m y - v i)/σ ≤ (m x - v i)/σ + (y-x)/σ
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hσ.le

private lemma winsSubset {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (A : Finset (Fin K))
    (S : Set (Fin K → ℝ))
    (hs : ∀ (z : Fin K → ℝ) j, j ∈ A → (∀ i, i ≠ j → n i + σ*z i < n j + σ*z j) → z ∈ S) :
    ∑ j ∈ A, winProb σ n j ≤ (draws (Fin K)).real S := by
  let W := fun j => {z : Fin K → ℝ | ∀ i, i ≠ j → n i + σ*z i < n j + σ*z j}
  have hm (j : Fin K) : MeasurableSet (W j) := by
    have he : W j = ⋂ i, ⋂ _ : i ≠ j, {z | n i + σ*z i < n j + σ*z j} := by
      ext z
      simp [W]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  have he : ∑ j ∈ A, winProb σ n j = (draws (Fin K)).real (⋃ j ∈ A, W j) := by
    rw [measureReal_biUnion_finset (μ := draws (Fin K)) (s := A) (f := W) (fun i _ j _ hij =>
      Set.disjoint_left.mpr fun _ hi hj => lt_asymm (hi j hij.symm) (hj i hij)) fun j _ => hm j]
    rfl
  rw [he]
  refine measureReal_mono fun z hz => ?_
  obtain ⟨j, hj, hw⟩ := Set.mem_iUnion₂.mp hz
  exact hs z j hj hw

private lemma classified {K : ℕ} (hK : 1 ≤ K) (hσ : 0 < σ) (n : Fin K → ℝ)
    (A : Finset (Fin K)) {S : Set (Fin K → ℝ)} (hm : MeasurableSet S)
    (hc : ∀ (z : Fin K → ℝ) j, (∀ i, i ≠ j → n i + σ*z i < n j + σ*z j) → (j ∈ A ↔ z ∈ S)) :
    ∑ j ∈ A, winProb σ n j = (draws (Fin K)).real S := by
  refine le_antisymm (winsSubset σ n A S fun z j hj h => (hc z j h).mp hj) ?_
  have h := winsSubset σ n Aᶜ Sᶜ fun z j hj hw hz => (Finset.mem_compl.mp hj) ((hc z j hw).mpr hz)
  rw [probReal_compl_eq_one_sub hm] at h
  have hs := sum_winProb hK hσ n
  rw [← Finset.sum_add_sum_compl A] at hs
  linarith

private lemma referenceGroupLaw (hσ : 0 < σ) (n : Fin (T+1) → ℝ) (a : Fin (T+1))
    (A : Finset (Fin (T+1))) (ha : a ∈ A) :
    ∑ j ∈ A, winProb σ n j = avg σ (n a)
      (selectProb (fun i => a.succAbove i ∈ A) σ (fun i => n (a.succAbove i))) := by
  let q := fun i => a.succAbove i ∈ A
  let v := fun i => n (a.succAbove i)
  let S : Set (ℝ × (Fin T → ℝ)) := {u | u.2 ∈ selected q σ v (n a + σ*u.1)}
  have hm : MeasurableSet S := selectedMeas q σ v (X := ℝ × (Fin T → ℝ)) (x := fun u => n a + σ*u.1)
    (z := Prod.snd) (by fun_prop) continuous_snd
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (T+1) => gaussianReal 0 1) a
  let R := {z : Fin (T+1) → ℝ | (z a, fun i => z (a.succAbove i)) ∈ S}
  have hr : MeasurableSet R := mp.measurable hm
  have he : (draws (Fin (T+1))).real R = ((gaussianReal 0 1).prod (draws (Fin T))).real S :=
    congrArg ENNReal.toReal (mp.measure_preimage hm.nullMeasurableSet)
  refine (classified (by omega) hσ n A hr ?_).trans (he.trans (productReal _ _ hm))
  intro z j hw
  let w := fun i => n i + σ*z i
  let f := entry σ (fun i : Subtype q => v i) (w a) (fun i => z (a.succAbove i))
  change j ∈ A ↔ ∀ i : {i // ¬q i}, w (a.succAbove i) <
    Finset.univ.sup' Finset.univ_nonempty f
  constructor
  · intro hj i
    have hi : a.succAbove i ≠ j := fun h => i.property (show a.succAbove i ∈ A from h.symm ▸ hj)
    refine (hw _ hi).trans_le ?_
    rcases eq_or_ne j a with rfl | hja
    · exact Finset.le_sup' f (Finset.mem_univ none)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hja
    exact Finset.le_sup' f (Finset.mem_univ (some ⟨k, hj⟩))
  · intro hz
    by_contra hj
    have hja : j ≠ a := fun h => hj (h.symm ▸ ha)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hja
    refine (hz ⟨k,hj⟩).not_ge (Finset.sup'_le _ _ fun i _ => ?_)
    cases i with
    | none => exact (hw a hja.symm).le
    | some i =>
      exact (hw (a.succAbove i) (fun h => hj (h ▸ (show a.succAbove i ∈ A from i.property)))).le

private lemma otherDecrease {K : ℕ} (σ : ℝ) (n : Fin K → ℝ) (a : Fin K)
    {d : ℝ} (hd : 0 ≤ d) (A : Finset (Fin K)) (ha : a ∉ A) :
    ∑ j ∈ A, winProb σ (n + Pi.single a d) j ≤ ∑ j ∈ A, winProb σ n j := by
  refine Finset.sum_le_sum fun j hj => measureReal_mono fun z hz => ?_
  have hj' : j ≠ a := fun h => ha (h ▸ hj)
  intro i hi
  have h := hz i hi
  rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hj', add_zero] at h
  rcases eq_or_ne i a with rfl | hia
  · rw [Pi.single_eq_same] at h
    linarith
  · rwa [Pi.single_eq_of_ne hia, add_zero] at h

private lemma groupBounds (hT : T ≠ 0) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (n : Fin (T+1) → ℝ) (a : Fin (T+1)) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ Δ)
    (A : Finset (Fin (T+1))) (ha : a ∈ A) :
    (∑ j ∈ A, winProb σ (n + Pi.single a d) j) - Real.exp ε * (∑ j ∈ A, winProb σ n j)
        ≤ referenceProfile T σ σ Δ ε ∧
    1 - (∑ j ∈ A, winProb σ n j) - Real.exp ε * (1 - ∑ j ∈ A, winProb σ (n + Pi.single a d) j)
        ≤ referenceProfile T σ σ Δ ε := by
  rw [referenceGroupLaw hσ _ a A ha, referenceGroupLaw hσ n a A ha]
  have he : (fun i => (n + Pi.single a d : Fin (T+1) → ℝ) (a.succAbove i)) =
      fun i => n (a.succAbove i) := by
    funext i
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succAbove_ne a i), add_zero]
  rw [he, Pi.add_apply, Pi.single_eq_same]
  have h := bothBounds (selectTest (fun i => a.succAbove i ∈ A) hσ (fun i => n (a.succAbove i)))
    hT hσ hσ hΔ hε (n a) hd hd'
  exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_right _ _)⟩

private lemma winnerEventBounds (hT : T ≠ 0) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (n : Fin (T+1) → ℝ) (a : Fin (T+1)) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ Δ)
    (A : Finset (Fin (T+1))) :
    (∑ j ∈ A, winProb σ (n + Pi.single a d) j) - Real.exp ε * (∑ j ∈ A, winProb σ n j)
        ≤ referenceProfile T σ σ Δ ε ∧
    (∑ j ∈ A, winProb σ n j) - Real.exp ε * (∑ j ∈ A, winProb σ (n + Pi.single a d) j)
        ≤ referenceProfile T σ σ Δ ε := by
  have hs (m : Fin (T+1) → ℝ) : (∑ j ∈ A, winProb σ m j) + ∑ j ∈ Aᶜ, winProb σ m j = 1 :=
    (Finset.sum_add_sum_compl A _).trans (sum_winProb (by omega) hσ m)
  have hc (m : Fin (T+1) → ℝ) : ∑ j ∈ A, winProb σ m j ≤ Real.exp ε * ∑ j ∈ A, winProb σ m j :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun j _ => (winProb_pos hσ m j).le) (Real.one_le_exp hε)
  have hp : 0 ≤ referenceProfile T σ σ Δ ε :=
    (peaks hT hσ σ hΔ hε).1.pos.le.trans (le_max_left _ _)
  by_cases ha : a ∈ A
  · refine ⟨(groupBounds hT hσ hΔ hε n a hd hd' A ha).1, le_trans (sub_nonpos.mpr ?_) hp⟩
    refine le_trans ?_ (hc _)
    have ho := otherDecrease σ n a hd Aᶜ (by simp [ha])
    linarith [hs n, hs (n + Pi.single a d)]
  · refine ⟨(sub_nonpos.mpr ((otherDecrease σ n a hd A ha).trans (hc n))).trans hp, ?_⟩
    have hu := (groupBounds hT hσ hΔ hε n a hd hd' Aᶜ (Finset.mem_compl.mpr ha)).2
    have he (m : Fin (T+1) → ℝ) : 1 - ∑ j ∈ Aᶜ, winProb σ m j = ∑ j ∈ A, winProb σ m j := by
      linarith [hs m]
    rwa [he, he] at hu

private lemma winnerUpper (hT : T ≠ 0) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    {n n' : Fin (T+1) → ℝ} (h : OneCountAdj Δ n n') :
    winnerDelta σ ε n n' ≤ referenceProfile T σ σ Δ ε := by
  obtain ⟨A, hA⟩ := (winnerDelta_isGreatest σ ε n n').1
  rw [hA]
  obtain ⟨a, d, hd, rfl⟩ := h
  rcases le_total 0 d with h | h
  · exact (winnerEventBounds hT hσ hΔ hε n a h ((le_abs_self _).trans hd) A).2
  · have hu := (winnerEventBounds hT hσ hΔ hε (n + Pi.single a d) a (neg_nonneg.mpr h)
      ((neg_le_abs _).trans hd) A).1
    rwa [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero] at hu

private lemma equalWin (T : ℕ) (hσ : 0 < σ) (a : ℝ) :
    winProb σ (Pi.single 0 a : Fin (T+1) → ℝ) 0 = H T σ σ a := by
  let S : Set (ℝ × (Fin T → ℝ)) := {p | ∀ j, 0 + σ*p.2 j < a + σ*p.1}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  let n : Fin (T+1) → ℝ := Pi.single 0 a
  let W := {z : Fin (T+1) → ℝ | ∀ i, i ≠ 0 → n i + σ*z i < n 0 + σ*z 0}
  have hw : W = {z | (z 0, fun i => z ((0 : Fin (T+1)).succAbove i)) ∈ S} := by
    ext z
    simp [W, n, S, Fin.forall_fin_succ, Pi.single_eq_of_ne]
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (T+1) => gaussianReal 0 1)
    0).measure_preimage hs.nullMeasurableSet
  change (draws (Fin (T+1))).real W = _
  rw [hw]
  refine (congrArg ENNReal.toReal h).trans ((productReal _ _ hs).trans ?_)
  unfold H
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine (drawBox hσ (fun _ : Fin T => 0) (a + σ*z)).trans ?_
  simp

private lemma winnerWitness (hT : T ≠ 0) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    referenceProfile T σ σ Δ ε ∈ oneCountValues (T+1) σ Δ ε := by
  let n := fun b => (Pi.single 0 b : Fin (T+1) → ℝ)
  have ha (b : ℝ) : OneCountAdj Δ (n b) (n (b+Δ)) :=
    ⟨0, Δ, (abs_of_pos hΔ).le, by unfold n; rw [← Pi.single_add]⟩
  obtain ⟨hl, hr⟩ := peaks hT hσ σ hΔ hε
  rcases le_total (⨆ b, keepGap T σ σ Δ ε b) (⨆ b, replaceGap T σ σ Δ ε b) with he | he
  · obtain ⟨b, hb⟩ := hr.attains
    refine ⟨n b, n (b+Δ), ha b, le_antisymm ?_ (winnerUpper hT hσ hΔ hε (ha b))⟩
    have h := le_finHockeyStick (Real.exp ε) (winProb σ (n b)) (winProb σ (n (b+Δ)))
      (Finset.univ.erase 0)
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      sum_winProb (by omega) hσ, sum_winProb (by omega) hσ] at h
    rw [referenceProfile, max_eq_right he, ← hb, replaceGap, ← equalWin T hσ, ← equalWin T hσ]
    exact h
  · obtain ⟨b, hb⟩ := hl.attains
    refine ⟨n (b+Δ), n b, (ha b).symm, le_antisymm ?_ (winnerUpper hT hσ hΔ hε (ha b).symm)⟩
    have h := le_finHockeyStick (Real.exp ε) (winProb σ (n (b+Δ))) (winProb σ (n b)) {0}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    rw [referenceProfile, max_eq_left he, ← hb, keepGap, ← equalWin T hσ, ← equalWin T hσ]
    exact h

/-- For a fixed number of candidates and one changed real count, equal rivals attain the profile. -/
theorem oneCountValues_isGreatest {K : ℕ} (hK : 2 ≤ K) {σ Δ ε : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (oneCountValues K σ Δ ε) (referenceProfile (K - 1) σ σ Δ ε) := by
  cases K with
  | zero => omega
  | succ T =>
    have ht : T ≠ 0 := by omega
    refine ⟨winnerWitness ht hσ hΔ hε, ?_⟩
    rintro _ ⟨n, n', h, rfl⟩
    exact winnerUpper ht hσ hΔ hε h

/-- The formula for two candidates agrees with the Gaussian test of their score difference. -/
theorem referenceProfile_one {σ Δ ε : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    referenceProfile 1 σ σ Δ ε = gaussProfile (Δ / (√2 * σ)) ε :=
  (oneCountValues_isGreatest (K := 2) le_rfl hσ hΔ hε).unique (oneCountValues_two_isGreatest hσ hΔ hε)

end Winner

end DPLean.FixedNoisyReference
