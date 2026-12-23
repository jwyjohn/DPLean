import DPLean.Allocation.NegDep

/-!
# Strongly Rayleigh samplers

A law on the subsets of `ι` is strongly Rayleigh if its generating polynomial has no zero with all imaginary parts positive
(Borcea, Brändén and Liggett). Such a law has the property `StrongNegDep`. Independent sampling and independent epochs keep the property.
-/

open Finset
open scoped ComplexConjugate

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The generating polynomial has no zero in the open upper half-plane. -/
def StronglyRayleigh (π : Finset ι → ℝ) : Prop :=
  (∀ S, 0 ≤ π S) ∧ ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → ∑ S, (π S : ℂ) * ∏ i ∈ S, z i ≠ 0

/-! ### The Schwarz lemma for the slit plane -/

/-- If `0 < re u`, then `u ^ 2` is in the slit plane. -/
private lemma sq_mem_slitPlane {u : ℂ} (hu : 0 < u.re) : u ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : u.im = 0
  · left
    simp only [sq, Complex.mul_re, h, mul_zero, sub_zero]
    positivity
  · right
    have : (u ^ 2).im = 2 * u.re * u.im := by simp only [sq, Complex.mul_im]; ring
    rw [this]
    positivity

/-- The square root of a point of the slit plane has a positive real part. -/
private lemma cpow_half_re_pos {s : ℂ} (hs : s ∈ Complex.slitPlane) : 0 < (s ^ (2⁻¹ : ℂ)).re := by
  have hs0 := Complex.slitPlane_ne_zero hs
  have harg := (Complex.mem_slitPlane_iff_arg.1 hs).1
  have h1 := Complex.neg_pi_lt_arg s
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi s) harg
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h3 : (Complex.log s * 2⁻¹).im = s.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h3]
  constructor <;> linarith

/-- **The Schwarz lemma for the slit plane** at the point `1`. -/
private lemma norm_deriv_le_of_slitPlane {f : ℂ → ℂ} {f' : ℂ} (hd : DifferentiableOn ℂ f Complex.slitPlane)
    (hm : ∀ s ∈ Complex.slitPlane, f s ∈ Complex.slitPlane) {c : ℝ} (hc : 0 < c) (h1 : f 1 = c)
    (hf' : HasDerivAt f f' 1) : ‖f'‖ ≤ c := by
  -- the disc is mapped to the right half-plane, then to the slit plane
  set u : ℂ → ℂ := fun ζ => (1 + ζ) / (1 - ζ) with hu
  have hne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := by
    intro ζ hζ h
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h] at hζ
    simp at hζ
  have hure : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (u ζ).re := by
    intro ζ hζ
    have h2 : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 (hne ζ hζ)
    have h3 : Complex.normSq ζ < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have := mem_ball_zero_iff.1 hζ
      nlinarith [norm_nonneg ζ]
    have h4 : (u ζ).re = (1 - Complex.normSq ζ) / Complex.normSq (1 - ζ) := by
      simp only [hu, Complex.div_re, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
        Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [h4]
    exact div_pos (by linarith) h2
  have hudiff : DifferentiableOn ℂ u (Metric.ball 0 1) := fun ζ hζ =>
    (((differentiableAt_const _).add differentiableAt_id).div
      ((differentiableAt_const _).sub differentiableAt_id) (hne ζ hζ)).differentiableWithinAt
  have hu0 : u 0 = 1 := by simp [hu]
  have hu' : HasDerivAt u 2 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_add 1).div ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp)
    refine this.congr_deriv ?_
    norm_num
  set F : ℂ → ℂ := fun ζ => f (u ζ ^ 2) with hF
  have hFm : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, F ζ ∈ Complex.slitPlane := fun ζ hζ =>
    hm _ (sq_mem_slitPlane (hure ζ hζ))
  have hFdiff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hd.comp (hudiff.pow 2) fun ζ hζ => sq_mem_slitPlane (hure ζ hζ)
  have hF' : HasDerivAt F (f' * 4) 0 := by
    have h2 : HasDerivAt (fun ζ => u ζ ^ 2) 4 0 := by
      refine (hu'.pow 2).congr_deriv ?_
      rw [hu0]; norm_num
    exact HasDerivAt.comp (h₂ := f) (0 : ℂ) (by rw [hu0, one_pow]; exact hf') h2
  -- the square root
  set g : ℂ → ℂ := fun ζ => F ζ ^ (2⁻¹ : ℂ) with hg
  have hgsq : ∀ ζ, g ζ ^ 2 = F ζ := fun ζ => by
    exact Complex.cpow_nat_inv_pow (F ζ) (n := 2) two_ne_zero
  have hgre : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (g ζ).re := fun ζ hζ => cpow_half_re_pos (hFm ζ hζ)
  have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 1) := hFdiff.cpow_const hFm
  have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds _ one_pos
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  set a : ℝ := √c with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hc
  have hac : a ^ 2 = c := Real.sq_sqrt hc.le
  have hg0 : g 0 = a := by
    have h2 : g 0 ^ 2 = (a : ℂ) ^ 2 := by
      rw [hgsq, hF]
      simp only [hu0, one_pow, h1]
      rw [← hac]; push_cast; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h
    · have := hgre 0 h0mem
      rw [h] at this
      simp at this
      linarith
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt g g' 0 := ⟨_, ((hgdiff 0 h0mem).differentiableAt hball).hasDerivAt⟩
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hrel : 2 * a * g' = f' * 4 := by
    have h2 := hg'.pow 2
    have h3 : g ^ 2 = F := funext hgsq
    rw [h3] at h2
    have := h2.unique hF'
    rw [hg0] at this
    simpa using this
  -- the map of the disc to itself
  have hden : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ + a ≠ 0 := by
    intro ζ hζ h
    have := congrArg Complex.re h
    simp at this
    linarith [hgre ζ hζ]
  set h : ℂ → ℂ := fun ζ => (g ζ - a) / (g ζ + a) with hh
  have hh0 : h 0 = 0 := by simp [hh, hg0]
  have hhdiff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hgdiff.sub_const _).div (hgdiff.add_const _) hden
  have hhm : Set.MapsTo h (Metric.ball 0 1) (Metric.closedBall (h 0) 1) := by
    intro ζ hζ
    rw [hh0, mem_closedBall_zero_iff, hh]
    simp only
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden ζ hζ))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_pos (hgre ζ hζ) ha0]
  have hh' : HasDerivAt h (f' / c) 0 := by
    refine ((hg'.sub_const (a : ℂ)).div (hg'.add_const (a : ℂ)) (hden 0 h0mem)).congr_deriv ?_
    have hg'' : g' = f' * 2 / a := by
      rw [eq_div_iff haC]; linear_combination hrel / 2
    rw [hg0, hg'', ← hac]
    push_cast
    field_simp
    ring
  have key := Complex.norm_deriv_le_one_of_mapsTo_ball hhdiff hhm one_pos
  rw [hh'.deriv, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_le_one hc] at key
  exact key

/-! ### The generating polynomial -/

/-- The generating polynomial. -/
private noncomputable def gen (π : Finset ι → ℝ) (z : ι → ℂ) : ℂ := ∑ S, (π S : ℂ) * ∏ l ∈ S, z l

/-- The partial derivative of the generating polynomial for the variable `i`. -/
private noncomputable def genD (π : Finset ι → ℝ) (i : ι) (z : ι → ℂ) : ℂ :=
  ∑ S, if i ∈ S then (π S : ℂ) * ∏ l ∈ S.erase i, z l else 0

/-- The generating polynomial is affine in each variable. -/
private lemma gen_update (π : Finset ι → ℝ) (i : ι) (z : ι → ℂ) (x : ℂ) :
    gen π (Function.update z i x) = gen π z + (x - z i) * genD π i z := by
  rw [gen, gen, genD, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.prod_update_of_mem hi, ← Finset.mul_prod_erase S z hi, Finset.sdiff_singleton_eq_erase]
    ring
  · rw [ite_eq_right hi, Finset.prod_update_of_notMem hi]
    ring

private lemma StronglyRayleigh.im_nonpos {π : Finset ι → ℝ} (h : StronglyRayleigh π) (i : ι) {z : ι → ℂ}
    (hz : ∀ l, 0 < (z l).im) : (genD π i z * conj (gen π z)).im ≤ 0 := by
  set D := genD π i z with hD
  set F := gen π z with hF
  by_cases hD0 : D = 0
  · simp [hD0]
  have hN : 0 < Complex.normSq D := Complex.normSq_pos.2 hD0
  -- the zero of the polynomial in the variable `i`
  have h1 : gen π (Function.update z i (z i - F / D)) = 0 := by
    rw [gen_update, ← hD, ← hF]
    field_simp
    ring
  have h2 : (z i - F / D).im ≤ 0 := by
    by_contra hx
    push Not at hx
    refine h.2 (Function.update z i (z i - F / D)) (fun l => ?_) h1
    by_cases hl : l = i
    · subst hl; simpa using hx
    · simpa [Function.update_of_ne hl] using hz l
  have h3 : (F / D).im = -(D * conj F).im / Complex.normSq D := by
    rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.sub_im, h3] at h2
  have h4 : 0 < -(D * conj F).im / Complex.normSq D := by linarith [hz i]
  have h5 := (div_pos_iff_of_pos_right hN).1 h4
  linarith

/-- The same inequality on the closed half-plane. -/
private lemma StronglyRayleigh.im_nonpos' {π : Finset ι → ℝ} (h : StronglyRayleigh π) (i : ι) {z : ι → ℂ}
    (hz : ∀ l, 0 ≤ (z l).im) : (genD π i z * conj (gen π z)).im ≤ 0 := by
  have hc : Continuous fun t : ℝ => (genD π i (fun l => z l + t * Complex.I)
      * conj (gen π fun l => z l + t * Complex.I)).im := by
    have h1 : Continuous fun t : ℝ => gen π fun l => z l + t * Complex.I := by
      unfold gen; fun_prop
    have h2 : Continuous fun t : ℝ => genD π i fun l => z l + t * Complex.I := by
      unfold genD
      refine continuous_finsetSum _ fun S _ => ?_
      split_ifs <;> fun_prop
    exact Complex.continuous_im.comp (h2.mul (Complex.continuous_conj.comp h1))
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine h.im_nonpos i fun l => ?_
  have : 0 < t := ht
  simp
  linarith [hz l]

/-- The polynomial in one variable for the weights `a`. -/
private noncomputable def upoly (a : Finset ι → ℝ) (s : ℂ) : ℂ := ∑ S, (a S : ℂ) * s ^ #S

omit [DecidableEq ι] in
private lemma upoly_ofReal (a : Finset ι → ℝ) (s : ℝ) : upoly a s = ((∑ S, a S * s ^ #S : ℝ) : ℂ) := by
  simp [upoly]

omit [DecidableEq ι] in
private lemma upoly_conj (a : Finset ι → ℝ) (s : ℂ) : upoly a (conj s) = conj (upoly a s) := by
  simp [upoly, map_sum]

omit [DecidableEq ι] in
private lemma hasDerivAt_upoly (a : Finset ι → ℝ) : HasDerivAt (upoly a) ((∑ S, a S * #S : ℝ) : ℂ) 1 := by
  have h : HasDerivAt (upoly a) (∑ S, (a S : ℂ) * ((#S : ℂ) * 1 ^ (#S - 1))) 1 := by
    unfold upoly
    exact HasDerivAt.fun_sum fun S _ => (hasDerivAt_pow #S (1 : ℂ)).const_mul _
  refine h.congr_deriv ?_
  simp

omit [DecidableEq ι] in
private lemma differentiable_upoly (a : Finset ι → ℝ) : Differentiable ℂ (upoly a) := by
  unfold upoly; fun_prop

theorem StronglyRayleigh.strongNegDep {π : Finset ι → ℝ} (h : StronglyRayleigh π) : StrongNegDep π := by
  refine ⟨h.1, fun w hw i j hij => ?_, fun w hw i => ?_⟩
  · -- all variables are real, and the variable `j` has a positive imaginary part
    set z : ι → ℂ := fun l => (w l : ℂ) * if l = j then 1 + Complex.I else 1 with hzdef
    have hz : ∀ l, 0 ≤ (z l).im := by
      intro l
      by_cases hl : l = j
      · simp [hzdef, hl, (hw j).le]
      · simp [hzdef, hl]
    have hprod : ∀ S : Finset ι, ∏ l ∈ S, z l
        = ((∏ l ∈ S, w l : ℝ) : ℂ) * (1 + if j ∈ S then Complex.I else 0) := by
      intro S
      rw [hzdef, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      push_cast
      split_ifs <;> simp
    have hF : gen π z = (wsum π w fun _ => 1 : ℝ) + (wsum π w fun S => if j ∈ S then 1 else 0 : ℝ) * Complex.I := by
      simp only [gen, wsum, hprod]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> push_cast <;> ring
    have hD : (w i : ℂ) * genD π i z = (wsum π w fun S => if i ∈ S then 1 else 0 : ℝ)
        + (wsum π w fun S => if i ∈ S ∧ j ∈ S then 1 else 0 : ℝ) * Complex.I := by
      have hzi : (w i : ℂ) = z i := by simp [hzdef, hij]
      simp only [genD, wsum]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · have h1 := hprod S
        rw [← Finset.mul_prod_erase S z hi, ← hzi] at h1
        push_cast at h1
        simp only [hi, ite_true, true_and]
        rw [mul_left_comm, h1]
        split_ifs <;> push_cast <;> ring
      · simp [hi]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (hw i).le (h.im_nonpos' i hz)
    rw [← Complex.im_ofReal_mul, ← mul_assoc, hD, hF] at h1
    simp at h1
    linarith
  · -- the polynomials in one variable for the common factor `s` of the weights
    set a : Finset ι → ℝ := fun S => π S * (∏ l ∈ S, w l) * 1 with hadef
    set b : Finset ι → ℝ := fun S => π S * (∏ l ∈ S, w l) * if i ∈ S then 1 else 0 with hbdef
    have ha : ∀ S, 0 ≤ a S := fun S =>
      mul_nonneg (mul_nonneg (h.1 S) (Finset.prod_nonneg fun l _ => (hw l).le)) zero_le_one
    have hb : ∀ S, 0 ≤ b S := fun S =>
      mul_nonneg (mul_nonneg (h.1 S) (Finset.prod_nonneg fun l _ => (hw l).le)) (by split_ifs <;> norm_num)
    have hPgen : ∀ s : ℂ, gen π (fun l => s * w l) = upoly a s := by
      intro s
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, hadef]
      push_cast
      ring
    have hMgen : ∀ s : ℂ, s * w i * genD π i (fun l => s * w l) = upoly b s := by
      intro s
      rw [genD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · have h1 := Finset.mul_prod_erase S (fun l => s * (w l : ℂ)) hi
        simp only [hi, ite_true, hbdef]
        rw [mul_left_comm, h1, Finset.prod_mul_distrib, Finset.prod_const]
        push_cast
        ring
      · simp [hi, hbdef]
    -- the law is not zero
    obtain ⟨S₀, hS₀⟩ : ∃ S, 0 < π S := by
      by_contra hcon
      push Not at hcon
      refine h.2 (fun _ => Complex.I) (fun _ => by simp) (Finset.sum_eq_zero fun S _ => ?_)
      rw [le_antisymm (hcon S) (h.1 S)]
      simp
    have hPpos : ∀ r : ℝ, 0 < r → 0 < ∑ S, a S * r ^ #S := fun r hr =>
      Finset.sum_pos' (fun S _ => mul_nonneg (ha S) (by positivity)) ⟨S₀, Finset.mem_univ _, by
        have : 0 < ∏ l ∈ S₀, w l := Finset.prod_pos fun l _ => hw l
        simp only [hadef]
        positivity⟩
    have hMnn : ∀ r : ℝ, 0 < r → 0 ≤ ∑ S, b S * r ^ #S := fun r hr =>
      Finset.sum_nonneg fun S _ => mul_nonneg (hb S) (by positivity)
    have hPup : ∀ s : ℂ, 0 < s.im → upoly a s ≠ 0 := by
      intro s hs
      rw [← hPgen]
      exact h.2 _ fun l => by simpa using mul_pos hs (hw l)
    have hreal : ∀ s ∈ Complex.slitPlane, s.im = 0 → ∃ r : ℝ, 0 < r ∧ s = r := by
      intro s hs h0
      refine ⟨s.re, ?_, Complex.ext (by simp) (by simp [h0])⟩
      rcases Complex.mem_slitPlane_iff.1 hs with h1 | h1
      exacts [h1, absurd h0 h1]
    have hP : ∀ s ∈ Complex.slitPlane, upoly a s ≠ 0 := by
      intro s hs
      rcases lt_trichotomy s.im 0 with h0 | h0 | h0
      · have h1 := hPup (conj s) (by simpa using h0)
        rw [upoly_conj] at h1
        exact fun h2 => h1 (by rw [h2, map_zero])
      · obtain ⟨r, hr, rfl⟩ := hreal s hs h0
        rw [upoly_ofReal]
        exact_mod_cast (hPpos r hr).ne'
      · exact hPup s h0
    -- the function for the Schwarz lemma
    set f : ℂ → ℂ := fun s => (upoly b s / upoly a s + 1) / s with hf
    have hfup : ∀ s : ℂ, 0 < s.im → (f s).im < 0 := by
      intro s hs
      have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
      have h1 := h.im_nonpos i (z := fun l => s * w l) fun l => by simpa using mul_pos hs (hw l)
      rw [hPgen] at h1
      set D := genD π i fun l => s * w l with hDdef
      have h2 : f s = (w i : ℂ) * (D / upoly a s) + s⁻¹ := by
        rw [hf]
        simp only
        rw [← hMgen, ← hDdef]
        have := hPup s hs
        field_simp
      have h3 : (D / upoly a s).im = (D * conj (upoly a s)).im / Complex.normSq (upoly a s) := by
        rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [h2, Complex.add_im, Complex.im_ofReal_mul, h3, Complex.inv_im]
      have h4 : w i * ((D * conj (upoly a s)).im / Complex.normSq (upoly a s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hw i).le (div_nonpos_of_nonpos_of_nonneg h1 (Complex.normSq_nonneg _))
      have h5 : -s.im / Complex.normSq s < 0 := div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 hs0)
      linarith
    have hm : ∀ s ∈ Complex.slitPlane, f s ∈ Complex.slitPlane := by
      intro s hs
      rcases lt_trichotomy s.im 0 with h0 | h0 | h0
      · have h1 := hfup (conj s) (by simpa using h0)
        have h2 : f (conj s) = conj (f s) := by simp [hf, upoly_conj]
        rw [h2, Complex.conj_im] at h1
        exact Complex.mem_slitPlane_iff.2 (Or.inr (by linarith : 0 < (f s).im).ne')
      · obtain ⟨r, hr, rfl⟩ := hreal s hs h0
        have h1 : f r = (((∑ S, b S * r ^ #S) / (∑ S, a S * r ^ #S) + 1) / r : ℝ) := by
          rw [hf]
          simp only [upoly_ofReal]
          push_cast
          rfl
        rw [h1, Complex.ofReal_mem_slitPlane]
        have := div_nonneg (hMnn r hr) (hPpos r hr).le
        positivity
      · exact Complex.mem_slitPlane_iff.2 (Or.inr (hfup s h0).ne)
    have hd : DifferentiableOn ℂ f Complex.slitPlane := fun s hs =>
      ((((differentiable_upoly b s).div (differentiable_upoly a s) (hP s hs)).add_const 1).div
        differentiableAt_id (Complex.slitPlane_ne_zero hs)).differentiableWithinAt
    -- the values and the derivatives at the point `1`
    have hP1 : upoly a 1 = (wsum π w fun _ => 1 : ℝ) := by
      have := upoly_ofReal a 1
      simpa [wsum, hadef] using this
    have hM1 : upoly b 1 = (wsum π w fun S => if i ∈ S then 1 else 0 : ℝ) := by
      have := upoly_ofReal b 1
      simpa [wsum, hbdef] using this
    have hP1pos : 0 < wsum π w fun _ => 1 := by simpa [wsum, hadef] using hPpos 1 one_pos
    have hM1nn : 0 ≤ wsum π w fun S => if i ∈ S then 1 else 0 := by simpa [wsum, hbdef] using hMnn 1 one_pos
    have hP' : HasDerivAt (upoly a) (wsum π w fun S => (#S : ℝ) : ℝ) 1 := by
      have := hasDerivAt_upoly a
      simpa only [wsum, hadef, mul_one] using this
    have hM' : HasDerivAt (upoly b) (wsum π w fun S => if i ∈ S then (#S : ℝ) else 0 : ℝ) 1 := by
      have := hasDerivAt_upoly b
      simpa only [wsum, hbdef, mul_assoc, ite_mul, one_mul, zero_mul] using this
    set P := wsum π w fun _ => 1
    set P' := wsum π w fun S => (#S : ℝ)
    set M := wsum π w fun S => if i ∈ S then 1 else 0
    set M' := wsum π w fun S => if i ∈ S then (#S : ℝ) else 0
    have hf' : HasDerivAt f (((M' * P - M * P') / P ^ 2 - (M / P + 1) : ℝ) : ℂ) 1 := by
      refine (((hM'.div hP' (hP 1 Complex.one_mem_slitPlane)).add_const 1).div (hasDerivAt_id 1)
        one_ne_zero).congr_deriv ?_
      simp only [hP1, hM1, id, Pi.div_apply]
      push_cast
      ring
    have hf1 : f 1 = ((M / P + 1 : ℝ) : ℂ) := by
      simp only [hf, hP1, hM1]
      push_cast
      ring
    have key := norm_deriv_le_of_slitPlane hd hm (by positivity) hf1 hf'
    rw [Complex.norm_real, Real.norm_eq_abs] at key
    have h1 := (abs_le.1 key).1
    have h2 : 0 ≤ (M' * P - M * P') / P ^ 2 := by linarith
    have h3 := mul_nonneg h2 (sq_nonneg P)
    rw [div_mul_cancel₀ _ (by positivity)] at h3
    linarith

theorem stronglyRayleigh_poisson {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) : StronglyRayleigh (poissonSampler q) := by
  refine ⟨poissonSampler_nonneg h0 h1, fun z hz => ?_⟩
  -- the generating polynomial is a product of affine factors
  have h2 : ∑ S, (poissonSampler q S : ℂ) * ∏ i ∈ S, z i = ∏ i, ((q i : ℂ) * z i + (1 - q i)) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [poissonSampler, Finset.prod_mul_distrib]
    push_cast
    ring
  rw [h2]
  refine Finset.prod_ne_zero_iff.2 fun i _ h3 => ?_
  have h4 := congrArg Complex.im h3
  have h5 := congrArg Complex.re h3
  simp at h4 h5
  rcases h4 with h4 | h4
  · simp [h4] at h5
  · exact (hz i).ne' h4

theorem StronglyRayleigh.block {π : κ → Finset ι → ℝ} (h : ∀ e, StronglyRayleigh (π e)) : StronglyRayleigh (blockSampler π) := by
  refine ⟨fun S => Finset.prod_nonneg fun e _ => (h e).1 _, fun z hz => ?_⟩
  -- the generating polynomial is the product over the epochs
  have h1 : ∑ S, (blockSampler π S : ℂ) * ∏ x ∈ S, z x
      = ∏ e, ∑ S, (π e S : ℂ) * ∏ i ∈ S, z (e, i) := by
    rw [Fintype.prod_sum, ← (epochEquiv κ ι).sum_comp]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp [blockSampler, epochEquiv]
    · -- a product over `S` is a product over the epochs
      have h2 : ∏ x ∈ S, z x = ∏ x, if x ∈ S then z x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [h2, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun e _ => ?_
      have h3 : ∀ i, (e, i) ∈ S ↔ i ∈ epochEquiv κ ι S e := fun i => mem_epochPart.symm
      simp only [h3]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1]
  exact Finset.prod_ne_zero_iff.2 fun e _ => (h e).2 (fun i => z (e, i)) fun i => hz (e, i)

end DPLean
