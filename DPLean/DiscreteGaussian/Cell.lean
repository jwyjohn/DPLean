import DPLean.OneDirection.Probit

/-!
# The normal mass of an interval: the second difference of its logarithm

`cellMass c δ` is the standard normal mass of the interval with the centre `c` and the length `δ > 0`. The file proves that the second
difference `log m (c + δ) - 2 log m (c) + log m (c - δ)` of its logarithm, for moves of the centre by the length `δ`, is strictly
decreasing in `c ≥ 0` (`cellLogDiff_strictAntiOn`).

Write `log (cellMass c δ) = -c² / 2 + K c`. Then `K c` is the logarithm of the moment generating function of a standard normal law
that is cut to the interval `[-δ/2, δ/2]`, plus the constant `log (cellMass 0 δ)`. `K` is even, and its third derivative is negative
for `c > 0` (the third central moment of the cut and tilted law is negative). So `K'` is odd and strictly concave on `[0, ∞)`, and
this gives the result. The sign of the third central moment of a normal law that is cut to an interval is known (an external review
of this project names Almanidis, Qian and Sickles on the truncated normal law as a source; we did not read it). The GHS inequality
of statistical mechanics is a fact of the same kind, but it does not give the strict inequality that is needed here.
**We do not claim the inequality as new.** The Lean proof uses an explicit antiderivative, no integrals.

This lemma is used in `DPLean.DiscreteGaussian.Centre`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- The standard normal mass of the interval with the centre `c` and the length `δ`. -/
noncomputable def cellMass (c δ : ℝ) : ℝ := Phi (c + δ / 2) - Phi (c - δ / 2)

theorem cellMass_pos (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : 0 < cellMass c δ :=
  sub_pos.2 (Phi_strictMono (by linarith))

theorem cellMass_neg (c δ : ℝ) : cellMass (-c) δ = cellMass c δ := by
  unfold cellMass
  rw [show -c + δ / 2 = -(c - δ / 2) by ring, show -c - δ / 2 = -(c + δ / 2) by ring, Phi_neg, Phi_neg]
  ring

/-- The second difference of the logarithm of the mass, for moves of the centre by the length of the interval. -/
noncomputable def cellLogDiff (δ c : ℝ) : ℝ :=
  Real.log (cellMass (c + δ) δ) - 2 * Real.log (cellMass c δ) + Real.log (cellMass (c - δ) δ)

/-! ### The sign of the third central moment

Everything is written with explicit antiderivatives in `phi` and `Phi`, so no integral occurs. -/

/-- `phi` decreases with the distance from `0`. -/
private theorem phi_lt_phi {x y : ℝ} (h : x ^ 2 < y ^ 2) : phi y < phi x := by
  rw [phi_eq, phi_eq]
  have h1 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) h1

/-- An antiderivative of `x ↦ ((x - μ)³ - s² (x - μ)) φ x`. -/
private noncomputable def cubicPrim (μ s x : ℝ) : ℝ :=
  -(x ^ 2 + 2) * phi x - 3 * μ * (Phi x - x * phi x) - (3 * μ ^ 2 - s ^ 2) * phi x
    + (s ^ 2 * μ - μ ^ 3) * Phi x

private theorem hasDerivAt_cubicPrim (μ s x : ℝ) :
    HasDerivAt (cubicPrim μ s) ((x - μ) * ((x - μ) ^ 2 - s ^ 2) * phi x) x := by
  have h1 := hasDerivAt_phi x
  have h2 := hasDerivAt_Phi x
  have h3 := (((hasDerivAt_pow 2 x).add_const 2).neg.mul h1).sub
    ((h2.sub ((hasDerivAt_id x).mul h1)).const_mul (3 * μ))
  have h4 := (h3.sub (h1.const_mul (3 * μ ^ 2 - s ^ 2))).add (h2.const_mul (s ^ 2 * μ - μ ^ 3))
  refine h4.congr_deriv ?_
  simp only [id, Pi.neg_apply]
  push_cast
  ring

/-- The part of the third moment on `[μ - s, μ + s]`, where the density is larger on the left. -/
private theorem cubicPrim_symm_pos {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    cubicPrim μ s (μ - s) < cubicPrim μ s (μ + s) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => cubicPrim μ s (μ + t) - cubicPrim μ s (μ - t))
      (t * (s ^ 2 - t ^ 2) * (phi (μ - t) - phi (μ + t))) t := by
    intro t
    have h1 := (hasDerivAt_cubicPrim μ s (μ + t)).comp t ((hasDerivAt_id t).const_add μ)
    have h2 := (hasDerivAt_cubicPrim μ s (μ - t)).comp t ((hasDerivAt_id t).const_sub μ)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 s)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      have h1 := ht.1
      have h2 : phi (μ + t) < phi (μ - t) := phi_lt_phi (by nlinarith [mul_pos hμ h1])
      have h3 : 0 < s ^ 2 - t ^ 2 := by nlinarith [ht.2]
      exact mul_pos (mul_pos h1 h3) (sub_pos.2 h2))
  have h := hm (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs
  simp only [add_zero, sub_zero, sub_self] at h
  linarith

/-- The third moment about `μ`, for a point `μ > 0` in the left half of `[b, a]`. -/
private theorem cubicPrim_pos {μ a b : ℝ} (hμ : 0 < μ) (hb : b < μ) (ha : 2 * μ ≤ a + b) :
    cubicPrim μ (μ - b) b < cubicPrim μ (μ - b) a := by
  have h1 := cubicPrim_symm_pos hμ (sub_pos.2 hb)
  rw [sub_sub_cancel] at h1
  refine h1.trans_le ?_
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (μ + (μ - b)))
    (fun t _ => (hasDerivAt_cubicPrim μ (μ - b) t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_cubicPrim μ (μ - b) t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      have ht' : μ + (μ - b) < t := ht
      rw [(hasDerivAt_cubicPrim μ (μ - b) t).deriv]
      have h2 : 0 ≤ t - μ := by linarith
      have h3 : 0 ≤ (t - μ) ^ 2 - (μ - b) ^ 2 := by nlinarith
      exact mul_nonneg (mul_nonneg h2 h3) (phi_pos t).le)
  exact hm self_mem_Ici (by simp only [mem_Ici]; linarith) (by linarith)

/-- The mean of the cut normal law is larger than the left end point. -/
private theorem left_mul_lt {a b : ℝ} (hab : b < a) : b * (Phi a - Phi b) < phi b - phi a := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -phi t - b * Phi t) ((t - b) * phi t) t := by
    intro t
    refine ((hasDerivAt_phi t).neg.sub ((hasDerivAt_Phi t).const_mul b)).congr_deriv ?_
    ring
  have hm := strictMonoOn_of_deriv_pos (convex_Ici b)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact mul_pos (sub_pos.2 ht) (phi_pos t))
  have h := hm self_mem_Ici (mem_Ici.2 hab.le) hab
  simp only at h
  linarith

/-- For a centre `c > 0`, the mean of the cut normal law is at most `c`. -/
private theorem mean_le_centre {c h : ℝ} (hc : 0 < c) (hh : 0 ≤ h) :
    phi (c - h) - phi (c + h) ≤ c * (Phi (c + h) - Phi (c - h)) := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t => c * (Phi (c + t) - Phi (c - t)) + (phi (c + t) - phi (c - t)))
      (t * (phi (c - t) - phi (c + t))) t := by
    intro t
    have e1 := (hasDerivAt_id t).const_add c
    have e2 := (hasDerivAt_id t).const_sub c
    have h1 := (hasDerivAt_Phi (c + t)).comp t e1
    have h2 := (hasDerivAt_Phi (c - t)).comp t e2
    have h3 := (hasDerivAt_phi (c + t)).comp t e1
    have h4 := (hasDerivAt_phi (c - t)).comp t e2
    refine (((h1.sub h2).const_mul c).add (h3.sub h4)).congr_deriv ?_
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      rw [(hd t).deriv]
      have h2 : phi (c + t) < phi (c - t) := phi_lt_phi (by nlinarith [mul_pos hc ht'])
      exact mul_nonneg ht'.le (sub_pos.2 h2).le)
  have h := hm self_mem_Ici (mem_Ici.2 hh) hh
  simp only [add_zero, sub_zero, sub_self, mul_zero] at h
  linarith

/-! ### The derivatives of the logarithm of the mass -/

/-- The first derivative of `c ↦ cellMass c δ`. -/
private noncomputable def massD1 (δ c : ℝ) : ℝ := phi (c + δ / 2) - phi (c - δ / 2)

/-- The second derivative of `c ↦ cellMass c δ`. -/
private noncomputable def massD2 (δ c : ℝ) : ℝ :=
  -(c + δ / 2) * phi (c + δ / 2) + (c - δ / 2) * phi (c - δ / 2)

/-- The third derivative of `c ↦ cellMass c δ`. -/
private noncomputable def massD3 (δ c : ℝ) : ℝ :=
  ((c + δ / 2) ^ 2 - 1) * phi (c + δ / 2) - ((c - δ / 2) ^ 2 - 1) * phi (c - δ / 2)

private theorem hasDerivAt_cellMass (δ c : ℝ) :
    HasDerivAt (fun c => cellMass c δ) (massD1 δ c) c := by
  have h1 := (hasDerivAt_Phi (c + δ / 2)).comp c ((hasDerivAt_id c).add_const (δ / 2))
  have h2 := (hasDerivAt_Phi (c - δ / 2)).comp c ((hasDerivAt_id c).sub_const (δ / 2))
  refine (h1.sub h2).congr_deriv ?_
  unfold massD1
  ring

private theorem hasDerivAt_massD1 (δ c : ℝ) : HasDerivAt (massD1 δ) (massD2 δ c) c := by
  have h1 := (hasDerivAt_phi (c + δ / 2)).comp c ((hasDerivAt_id c).add_const (δ / 2))
  have h2 := (hasDerivAt_phi (c - δ / 2)).comp c ((hasDerivAt_id c).sub_const (δ / 2))
  refine (h1.sub h2).congr_deriv ?_
  unfold massD2
  ring

private theorem hasDerivAt_massD2 (δ c : ℝ) : HasDerivAt (massD2 δ) (massD3 δ c) c := by
  have e1 := (hasDerivAt_id c).add_const (δ / 2)
  have e2 := (hasDerivAt_id c).sub_const (δ / 2)
  have h1 := (hasDerivAt_phi (c + δ / 2)).comp c e1
  have h2 := (hasDerivAt_phi (c - δ / 2)).comp c e2
  refine ((e1.neg.mul h1).add (e2.mul h2)).congr_deriv ?_
  simp only [massD3, id, Function.comp, Pi.neg_apply]
  ring

/-- The derivative of `c ↦ log (cellMass c δ)`. -/
private noncomputable def logMassD1 (δ c : ℝ) : ℝ := massD1 δ c / cellMass c δ

/-- The second derivative of `c ↦ log (cellMass c δ)`. -/
private noncomputable def logMassD2 (δ c : ℝ) : ℝ :=
  (massD2 δ c * cellMass c δ - massD1 δ c * massD1 δ c) / cellMass c δ ^ 2

private theorem hasDerivAt_logMass {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    HasDerivAt (fun c => Real.log (cellMass c δ)) (logMassD1 δ c) c :=
  (hasDerivAt_cellMass δ c).log (cellMass_pos c hδ).ne'

private theorem hasDerivAt_logMassD1 {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    HasDerivAt (logMassD1 δ) (logMassD2 δ c) c :=
  (hasDerivAt_massD1 δ c).div (hasDerivAt_cellMass δ c) (cellMass_pos c hδ).ne'

private theorem hasDerivAt_logMassD2 {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    HasDerivAt (logMassD2 δ)
      ((massD3 δ c * cellMass c δ ^ 2 - 3 * cellMass c δ * massD1 δ c * massD2 δ c
        + 2 * massD1 δ c ^ 3) / cellMass c δ ^ 3) c := by
  have h0 := (cellMass_pos c hδ).ne'
  have h1 := hasDerivAt_massD1 δ c
  have h2 := hasDerivAt_massD2 δ c
  have hm := hasDerivAt_cellMass δ c
  refine (((h2.mul hm).sub (h1.mul h1)).div (hm.pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The numerator of the third derivative of `log (cellMass c δ)` is negative for `c > 0`. -/
private theorem third_neg {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    massD3 δ c * cellMass c δ ^ 2 - 3 * cellMass c δ * massD1 δ c * massD2 δ c
        + 2 * massD1 δ c ^ 3 < 0 := by
  have hm := cellMass_pos c hδ
  have hlt : phi (c + δ / 2) < phi (c - δ / 2) := phi_lt_phi (by nlinarith [mul_pos hc hδ])
  have hleft := left_mul_lt (show c - δ / 2 < c + δ / 2 by linarith)
  have hmid := mean_le_centre hc (half_pos hδ).le
  -- the mean `μ` of the cut law
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * cellMass c δ = phi (c - δ / 2) - phi (c + δ / 2) :=
    ⟨(phi (c - δ / 2) - phi (c + δ / 2)) / cellMass c δ, div_mul_cancel₀ _ hm.ne'⟩
  change (c - δ / 2) * cellMass c δ < _ at hleft
  change _ ≤ c * cellMass c δ at hmid
  rw [← hμ] at hleft hmid
  have hμ0 : 0 < μ := pos_of_mul_pos_left (hμ ▸ sub_pos.2 hlt) hm.le
  have hμb := lt_of_mul_lt_mul_right hleft hm.le
  have hμc := le_of_mul_le_mul_right hmid hm
  have key := cubicPrim_pos (a := c + δ / 2) hμ0 hμb (by linarith)
  -- the numerator is `- m²` times the third central moment
  have e1 : massD1 δ c = -(μ * cellMass c δ) := by rw [hμ]; unfold massD1; ring
  have hB : phi (c - δ / 2) = μ * cellMass c δ + phi (c + δ / 2) := by rw [hμ]; ring
  have hP : Phi (c + δ / 2) = cellMass c δ + Phi (c - δ / 2) := by unfold cellMass; ring
  have e2 : massD3 δ c * cellMass c δ ^ 2 - 3 * cellMass c δ * massD1 δ c * massD2 δ c
        + 2 * massD1 δ c ^ 3 = -(cellMass c δ ^ 2 * (cubicPrim μ (μ - (c - δ / 2)) (c + δ / 2)
          - cubicPrim μ (μ - (c - δ / 2)) (c - δ / 2))) := by
    rw [e1]
    unfold massD2 massD3 cubicPrim
    rw [hB, hP]
    ring
  rw [e2]
  exact neg_neg_of_pos (mul_pos (pow_pos hm 2) (sub_pos.2 key))

/-! ### Concavity of the first derivative -/

private theorem logMassD1_strictConcaveOn {δ : ℝ} (hδ : 0 < δ) :
    StrictConcaveOn ℝ (Ici 0) (logMassD1 δ) := by
  have hanti : StrictAntiOn (logMassD2 δ) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ => (hasDerivAt_logMassD2 hδ t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_logMassD2 hδ t).deriv]
    exact div_neg_of_neg_of_pos (third_neg hδ ht) (pow_pos (cellMass_pos t hδ) 3)
  have hd : deriv (logMassD1 δ) = logMassD2 δ := funext fun t => (hasDerivAt_logMassD1 hδ t).deriv
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun t _ => (hasDerivAt_logMassD1 hδ t).continuousAt.continuousWithinAt) ?_
  rw [hd]
  exact hanti.mono interior_subset

private theorem logMassD1_neg (δ c : ℝ) : logMassD1 δ (-c) = -logMassD1 δ c := by
  unfold logMassD1 massD1
  rw [cellMass_neg, show -c + δ / 2 = -(c - δ / 2) by ring,
    show -c - δ / 2 = -(c + δ / 2) by ring, phi_neg, phi_neg]
  ring

/-- A strictly concave function on `[0, ∞)` with the value `0` at `0` is strictly subadditive. -/
private theorem strict_subadd {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Ici 0) f) (h0 : f 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f (x + y) < f x + f y := by
  have hs : 0 < x + y := add_pos hx hy
  have aux : ∀ u v : ℝ, 0 < u → 0 < v → u + v = x + y → u / (x + y) * f (x + y) < f u := by
    intro u v hu hv huv
    have h := hf.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hs.le) hs.ne (div_pos hv hs) (div_pos hu hs)
      (by rw [← add_div, add_comm v u, huv, div_self hs.ne'])
    simpa [h0, div_mul_cancel₀ _ hs.ne'] using h
  have h1 := aux x y hx hy rfl
  have h2 := aux y x hy hx (add_comm y x)
  have h3 : x / (x + y) * f (x + y) + y / (x + y) * f (x + y) = f (x + y) := by
    field_simp
  linarith

private theorem second_diff_neg {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    logMassD1 δ (c + δ) - 2 * logMassD1 δ c + logMassD1 δ (c - δ) < 0 := by
  have hf := logMassD1_strictConcaveOn hδ
  rcases le_or_gt δ c with h | h
  · -- strict concavity at the midpoint `c` of `c - δ` and `c + δ`
    have h1 := hf.2 (mem_Ici.2 (sub_nonneg.2 h)) (mem_Ici.2 (add_pos hc hδ).le)
      (by linarith : c - δ ≠ c + δ) (one_half_pos (α := ℝ)) one_half_pos (add_halves 1)
    simp only [smul_eq_mul] at h1
    rw [show 1 / 2 * (c - δ) + 1 / 2 * (c + δ) = c by ring] at h1
    linarith
  · have h0 : logMassD1 δ 0 = 0 := by
      have h1 := logMassD1_neg δ 0
      rw [neg_zero] at h1
      linarith
    have h1 := strict_subadd hf h0 hc hδ
    have h2 := strict_subadd hf h0 hc (sub_pos.2 h)
    rw [add_sub_cancel] at h2
    have h3 := logMassD1_neg δ (δ - c)
    rw [neg_sub] at h3
    linarith

/-- **The second difference is strictly decreasing in the centre `c ≥ 0`.** -/
theorem cellLogDiff_strictAntiOn {δ : ℝ} (hδ : 0 < δ) : StrictAntiOn (cellLogDiff δ) (Set.Ici 0) := by
  have hd : ∀ c : ℝ, HasDerivAt (cellLogDiff δ)
      (logMassD1 δ (c + δ) - 2 * logMassD1 δ c + logMassD1 δ (c - δ)) c := by
    intro c
    have h1 := (hasDerivAt_logMass hδ (c + δ)).comp c ((hasDerivAt_id c).add_const δ)
    have h2 := (hasDerivAt_logMass hδ (c - δ)).comp c ((hasDerivAt_id c).sub_const δ)
    refine ((h1.sub ((hasDerivAt_logMass hδ c).const_mul 2)).add h2).congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  exact second_diff_neg hδ ht

end DPLean
