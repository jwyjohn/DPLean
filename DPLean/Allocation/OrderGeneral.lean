import DPLean.Allocation.PowerHeat
import DPLean.Allocation.StronglyRayleigh
import DPLean.Allocation.OrderBlocks

/-!
# Real Rényi orders `α ≥ 3/2` for all numbers of participations

Let the sampler `π` have the property `StrongNegDep`. For each real order `p ≥ 3/2` the moment of its likelihood ratio is at most the moment
of the independent sampler with the same probabilities (`samplerLR_rpow_le_prod`). This holds for random allocation with each number `k` of
participations (`uniform_moment_le`), for each strongly Rayleigh sampler, and for each number of epochs. The noise is Gaussian.

Proof. Add the steps one by one (`gaussMoment_update_le`). The proof for one step is a maximum principle: the ratio of the two moments minus the
bound is a continuous function of the sampler and of the variances. At a maximum with a positive variance choose one coordinate with
`StrongNegDep.exists_incl_mul_le`. The heat equation and the curvature of `stepMoment` show that the derivative in the variance of this
coordinate is at most zero.
-/

open MeasureTheory ProbabilityTheory Finset

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- At a local maximum the second derivative is at most zero. -/
theorem second_deriv_nonpos_of_isLocalMax {f D : ℝ → ℝ} {x d₂ : ℝ} (hf : ∀ᶠ y in nhds x, HasDerivAt f (D y) y) (hD : HasDerivAt D d₂ x)
    (h : IsLocalMax f x) : d₂ ≤ 0 := by
  by_contra hd
  have h1 : deriv f =ᶠ[nhds x] D := hf.mono fun y hy => hy.deriv
  have h2 : deriv (deriv f) x = d₂ := h1.deriv_eq.trans hD.deriv
  -- `x` is also a local minimum, so `f` is constant near `x`
  have h3 : IsLocalMin f x := isLocalMin_of_deriv_deriv_pos (by rw [h2]; exact not_le.1 hd) h.deriv_eq_zero
    hf.self_of_nhds.continuousAt
  have h4 : f =ᶠ[nhds x] fun _ => f x := by
    filter_upwards [h, h3] with y hy hy'
    exact le_antisymm hy hy'
  have h5 : deriv f =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [h4.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, deriv_const]
  have h6 : d₂ = 0 := by rw [← h2, h5.deriv_eq, deriv_const]
  exact hd h6.le

/-- The derivative at the right end of an interval on which this end is the maximum. -/
private lemma deriv_nonneg_of_left_max {G : ℝ → ℝ} {T g : ℝ} (hT : 0 < T) (hG : HasDerivAt G g T)
    (h : ∀ v, 0 ≤ v → v ≤ T → G v ≤ G T) : 0 ≤ g := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio T) (by simp)).1 hG.hasDerivWithinAt
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with v hv
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (h v hv.1.le hv.2.le)) (sub_nonpos.2 hv.2.le)

/-- The two conditions at a maximum with respect to the log weight `x`. Here `M` is the bound as a function of `x`. -/
private lemma quotient_deriv_at_max {N D M N₁ D₁ M₁ : ℝ → ℝ} {n₂ d₂ M₂ : ℝ} (hN : ∀ x, HasDerivAt N (N₁ x) x) (hN2 : HasDerivAt N₁ n₂ 0)
    (hD : ∀ x, HasDerivAt D (D₁ x) x) (hD2 : HasDerivAt D₁ d₂ 0) (hD0 : ∀ x, 0 < D x)
    (hM : ∀ᶠ x in nhds 0, HasDerivAt M (M₁ x) x) (hM2 : HasDerivAt M₁ M₂ 0) (h : IsLocalMax (fun x => N x / D x - M x) 0) :
    (N₁ 0 * D 0 - N 0 * D₁ 0) / D 0 ^ 2 = M₁ 0 ∧
      (n₂ * D 0 - N 0 * d₂) / D 0 ^ 2 - 2 * (D₁ 0 / D 0) * ((N₁ 0 * D 0 - N 0 * D₁ 0) / D 0 ^ 2) ≤ M₂ := by
  have h1 : ∀ᶠ x in nhds 0, HasDerivAt (fun x => N x / D x - M x) ((N₁ x * D x - N x * D₁ x) / D x ^ 2 - M₁ x) x :=
    hM.mono fun x hx => ((hN x).div (hD x) (hD0 x).ne').sub hx
  have h2 := (((hN2.mul (hD 0)).sub ((hN 0).mul hD2)).div ((hD 0).pow 2) (pow_ne_zero 2 (hD0 0).ne')).sub hM2
  have h3 := h.hasDerivAt_eq_zero h1.self_of_nhds
  have h4 := second_deriv_nonpos_of_isLocalMax h1 h2 h
  refine ⟨by linarith, le_trans (le_of_eq ?_) (sub_nonpos.1 h4)⟩
  have := (hD0 0).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The final inequality. Here `C` is the covariance of the two coordinates. -/
private lemma final_ineq {p q r C h m₁ m₂ W₁ W₂ : ℝ} (hC : C ≤ 0) (hCq : -C ≤ q * r) (hh : p * q ≤ h)
    (hm1 : 0 ≤ m₁) (hm2 : 0 ≤ m₂) (hm : r * m₂ ≤ 2 * (p - 1) * m₁) (hq : 0 ≤ q)
    (hW1 : W₁ = m₁ * C) (hW2 : W₂ ≤ m₂ * C ^ 2 + m₁ * ((1 - 2 * q) * C)) : W₂ / 2 + (h - 1 / 2) * W₁ ≤ 0 := by
  have h1 : W₂ / 2 + (h - 1 / 2) * W₁ ≤ m₂ * C ^ 2 / 2 + (h - q) * (m₁ * C) := by rw [hW1]; linarith
  have h2 : (h - q) * (m₁ * C) ≤ (p - 1) * q * (m₁ * C) :=
    mul_le_mul_of_nonpos_right (by linarith) (mul_nonpos_of_nonneg_of_nonpos hm1 hC)
  have h3 : m₂ * C ^ 2 ≤ m₂ * ((-C) * (q * r)) := by
    refine mul_le_mul_of_nonneg_left ?_ hm2
    have := mul_le_mul_of_nonneg_left hCq (neg_nonneg.2 hC)
    linarith
  have h4 : (-C) * q * (r * m₂) ≤ (-C) * q * (2 * (p - 1) * m₁) :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg (neg_nonneg.2 hC) hq)
  linarith

/-- The probability of `j` as a function of the log weight of `i`. -/
private lemma hasDerivAt_rate {q r c : ℝ} (hd : ∀ x, 0 < 1 - q + Real.exp x * q) :
    (∀ x, HasDerivAt (fun x => (r - c + Real.exp x * c) / (1 - q + Real.exp x * q))
      (Real.exp x * (c - q * r) / (1 - q + Real.exp x * q) ^ 2) x) ∧
    HasDerivAt (fun x => Real.exp x * (c - q * r) / (1 - q + Real.exp x * q) ^ 2) ((1 - 2 * q) * (c - q * r)) 0 := by
  have h1 : ∀ A B x : ℝ, HasDerivAt (fun x => A + Real.exp x * B) (Real.exp x * B) x := fun A B x =>
    ((Real.hasDerivAt_exp x).mul_const B).const_add A
  refine ⟨fun x => ?_, ?_⟩
  · convert (h1 (r - c) c x).div (h1 (1 - q) q x) (hd x).ne' using 1
    ring
  · convert ((Real.hasDerivAt_exp 0).mul_const (c - q * r)).div ((h1 (1 - q) q 0).pow 2) (pow_ne_zero 2 (hd 0).ne') using 1
    simp
    ring

private lemma sum_tiltAt (π : Finset ι → ℝ) (hs : IsSampler π) (i : ι) (x : ℝ) :
    ∑ S, tiltAt π i x S = 1 - incl π i + Real.exp x * incl π i := by
  rw [← hs.2, incl, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold tiltAt
  split_ifs <;> ring

private lemma incl_tiltAt (π : Finset ι → ℝ) (i j : ι) (x : ℝ) :
    incl (tiltAt π i x) j = incl π j - incl₂ π i j + Real.exp x * incl₂ π i j := by
  rw [incl, incl, incl₂, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold tiltAt
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2]

private lemma incl_const_mul (π : Finset ι → ℝ) (c : ℝ) (j : ι) : incl (fun S => c * π S) j = c * incl π j := by
  rw [incl, incl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp

omit [Fintype ι] in
private lemma tiltAt_zero (π : Finset ι → ℝ) (i : ι) : tiltAt π i 0 = π := by
  funext S; simp [tiltAt]

omit [Fintype ι] in
private lemma tiltAt_nonneg {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (i : ι) (x : ℝ) (S : Finset ι) : 0 ≤ tiltAt π i x S := by
  unfold tiltAt
  split_ifs
  exacts [mul_nonneg (Real.exp_pos _).le (hπ S), hπ S]

private lemma incl₂_nonneg {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (i j : ι) : 0 ≤ incl₂ π i j :=
  Finset.sum_nonneg fun S _ => by split_ifs; exacts [hπ S, le_rfl]

private lemma add_sub_one_le_incl₂ {π : Finset ι → ℝ} (hs : IsSampler π) (i j : ι) : incl π i + incl π j - 1 ≤ incl₂ π i j := by
  rw [← hs.2, incl, incl, incl₂, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have := hs.1 S
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2, this]

/-- **No maximum with a positive variance.** The point `(ρ, u)` cannot be a maximum of the ratio minus the bound minus `ε` times the sum
of the variances. -/
private lemma no_max {p : ℝ} (hp : 3 / 2 ≤ p) {ρ : Finset ι → ℝ} (h : StrongNegDep ρ) (hs : IsSampler ρ) {u : ι → ℝ}
    {j : ι} (hj : u j = 0) (s : ℝ) (hne : ∃ i, 0 < u i) {ε : ℝ} (hε : 0 < ε)
    (hmax1 : ∀ ρ', StrongNegDep ρ' → IsSampler ρ' →
      gaussMoment p ρ' (Function.update u j s) / gaussMoment p ρ' u - stepMoment √s p (incl ρ' j)
        ≤ gaussMoment p ρ (Function.update u j s) / gaussMoment p ρ u - stepMoment √s p (incl ρ j))
    (hmax2 : ∀ i v, i ≠ j → 0 ≤ v → v ≤ u i →
      gaussMoment p ρ (Function.update (Function.update u i v) j s) / gaussMoment p ρ (Function.update u i v) - ε * v
        ≤ gaussMoment p ρ (Function.update u j s) / gaussMoment p ρ u - ε * u i) : False := by
  have hp1 : 1 ≤ p := by linarith
  have h1 : 0 < ∑ S, ρ S := by rw [hs.2]; exact one_pos
  -- the choice of the coordinate `i`
  obtain ⟨i, hi, hcov⟩ := h.exists_incl_mul_le hs (J := univ.filter fun i => 0 < u i)
    (let ⟨i, hi⟩ := hne; ⟨i, by simpa using hi⟩) (shiftMoment_mono hp1 h.nonneg u) (shiftMoment_inter p ρ u)
  have hi0 : 0 < u i := by simpa using hi
  have hij : i ≠ j := fun e => by rw [e, hj] at hi0; exact lt_irrefl _ hi0
  rw [sum_shiftMoment hp1 h.nonneg] at hcov
  -- the derivatives of the two moments
  have hui : Function.update u j s i = u i := Function.update_of_ne hij _ _
  obtain ⟨N₁, n₂, hN, hN2, hNt, -⟩ := gaussMoment_heat hp1 h.nonneg h1 (t := Function.update u j s) (i := i) (by rw [hui]; exact hi0)
  obtain ⟨D₁, d₂, hD, hD2, hDt, hDh⟩ := gaussMoment_heat hp1 h.nonneg h1 hi0
  rw [hui] at hNt
  have hq := incl_mem_Icc hs i
  have hr := incl_mem_Icc hs j
  have hC0 := h.incl₂_le hs hij
  have hc0 := incl₂_nonneg h.nonneg i j
  have hc1 := add_sub_one_le_incl₂ hs i j
  have hden : ∀ x, 0 < 1 - incl ρ i + Real.exp x * incl ρ i := fun x => by
    rcases hq.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := mul_pos (Real.exp_pos x) h0
      linarith [hq.2]
  have hDpos : ∀ x, 0 < gaussMoment p (tiltAt ρ i x) u := fun x =>
    gaussMoment_pos hp1 (tiltAt_nonneg h.nonneg i x) (by rw [sum_tiltAt ρ hs]; exact hden x) u
  -- the maximum with respect to the log weight of `i`
  have hx : IsLocalMax (fun x => gaussMoment p (tiltAt ρ i x) (Function.update u j s) / gaussMoment p (tiltAt ρ i x) u
      - stepMoment √s p ((incl ρ j - incl₂ ρ i j + Real.exp x * incl₂ ρ i j) / (1 - incl ρ i + Real.exp x * incl ρ i))) 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hc : 0 < (1 - incl ρ i + Real.exp x * incl ρ i)⁻¹ := inv_pos.2 (hden x)
    have h2 := hmax1 (fun S => (1 - incl ρ i + Real.exp x * incl ρ i)⁻¹ * tiltAt ρ i x S) ((h.tiltAt i x).const_mul hc.le)
      ⟨fun S => mul_nonneg hc.le (tiltAt_nonneg h.nonneg i x S), by
        rw [← Finset.mul_sum, sum_tiltAt ρ hs]; exact inv_mul_cancel₀ (hden x).ne'⟩
    rw [gaussMoment_const_mul p (tiltAt_nonneg h.nonneg i x) hc.le, gaussMoment_const_mul p (tiltAt_nonneg h.nonneg i x) hc.le,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne', incl_const_mul, incl_tiltAt, inv_mul_eq_div] at h2
    simpa [tiltAt_zero] using h2
  obtain ⟨hr1, hr2⟩ := hasDerivAt_rate (r := incl ρ j) (c := incl₂ ρ i j) hden
  -- the derivative in the variance of `i`
  have hu : Function.update (Function.update u j s) i (u i) = Function.update u j s := Function.update_eq_self_iff.2 hui.symm
  have hG := (hNt.div hDt (by rw [Function.update_eq_self]; exact (gaussMoment_pos hp1 h.nonneg h1 u).ne')).sub
    ((hasDerivAt_id (u i)).const_mul ε)
  have hW := deriv_nonneg_of_left_max hi0 hG fun v hv0 hv => by
    have := hmax2 i v hij hv0 hv
    simp only [Pi.sub_apply, Pi.div_apply, id, Function.update_eq_self]
    rw [Function.update_comm hij.symm s v u, hu]
    exact this
  rw [Function.update_eq_self, hu] at hW
  have hD0 := gaussMoment_pos hp1 h.nonneg h1 u
  -- the logarithmic derivative of the denominator
  have hh : p * incl ρ i ≤ D₁ 0 / gaussMoment p ρ u := by
    rw [le_div_iff₀ hD0, hDh, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcov (by linarith)
  -- the contradiction from the signs
  have key : ∀ W₁ W₂ : ℝ, W₁ = (N₁ 0 * gaussMoment p ρ u - gaussMoment p ρ (Function.update u j s) * D₁ 0) / gaussMoment p ρ u ^ 2 →
      W₂ = (n₂ * gaussMoment p ρ u - gaussMoment p ρ (Function.update u j s) * d₂) / gaussMoment p ρ u ^ 2
        - 2 * (D₁ 0 / gaussMoment p ρ u) * W₁ → W₂ / 2 + (D₁ 0 / gaussMoment p ρ u - 1 / 2) * W₁ ≤ 0 → False := by
    intro W₁ W₂ e1 e2 h0
    have e3 : W₂ / 2 + (D₁ 0 / gaussMoment p ρ u - 1 / 2) * W₁ = ((n₂ - N₁ 0) / 2 * gaussMoment p ρ u
        - gaussMoment p ρ (Function.update u j s) * ((d₂ - D₁ 0) / 2)) / gaussMoment p ρ u ^ 2 := by
      rw [e2, e1]
      field_simp
      ring
    rw [e3] at h0
    linarith
  rcases hC0.eq_or_lt with hC | hC
  · -- the covariance is zero: the rate of `j` does not depend on `x`
    have hconst : ∀ x, (incl ρ j - incl₂ ρ i j + Real.exp x * incl₂ ρ i j) / (1 - incl ρ i + Real.exp x * incl ρ i) = incl ρ j := by
      intro x
      rw [div_eq_iff (hden x).ne', hC]; ring
    simp only [hconst] at hx
    obtain ⟨e1, e2⟩ := quotient_deriv_at_max (M₁ := fun _ => 0) hN hN2 hD hD2 hDpos (Filter.Eventually.of_forall fun x => hasDerivAt_const _ _)
      (hasDerivAt_const _ _) hx
    simp only [tiltAt_zero] at e1 e2
    refine key _ _ rfl rfl ?_
    rw [e1] at e2 ⊢
    linarith
  · -- the covariance is negative: the rate of `j` is in the open interval
    have hqp : 0 < incl ρ i * incl ρ j := hc0.trans_lt hC
    have hr0 : 0 < incl ρ j := pos_of_mul_pos_right hqp hq.1
    have hr1' : incl ρ j < 1 := by
      refine lt_of_le_of_ne hr.2 fun e => ?_
      rw [e] at hC hc1
      linarith
    obtain ⟨m₁, m₂, hm⟩ := exists_stepMoment_deriv √s hp
    set R : ℝ → ℝ := fun x => (incl ρ j - incl₂ ρ i j + Real.exp x * incl₂ ρ i j) / (1 - incl ρ i + Real.exp x * incl ρ i) with hR
    have hR0 : R 0 = incl ρ j := by simp [hR]
    have hRn : ∀ᶠ x in nhds 0, R x ∈ Set.Ioo (0 : ℝ) 1 :=
      (hr1 0).continuousAt.eventually_mem (by
        change Set.Ioo (0 : ℝ) 1 ∈ nhds (R 0)
        rw [hR0]; exact Ioo_mem_nhds hr0 hr1')
    obtain ⟨-, hm12, hm1, hm2, hm3⟩ := hm _ ⟨hr0, hr1'⟩
    have hM2 := (HasDerivAt.comp (0 : ℝ) (h₂ := m₁) (h := R) (by rw [hR0]; exact hm12) (hr1 0)).mul hr2
    obtain ⟨e1, e2⟩ := quotient_deriv_at_max hN hN2 hD hD2 hDpos (hRn.mono fun x hx' => (hm _ hx').1.comp x (hr1 x)) hM2 hx
    simp only [tiltAt_zero] at e1 e2
    refine key _ _ rfl rfl (final_ineq (m₁ := m₁ (incl ρ j)) (m₂ := m₂ (incl ρ j)) (sub_nonpos.2 hC0) (r := incl ρ j) (q := incl ρ i)
      (by linarith) hh hm1 hm2 hm3 hq.1 ?_ (e2.trans_eq ?_))
    · rw [e1, hR0]; simp
    · simp only [Function.comp, hR0]; simp; ring

/-- The step for a fixed `ε`. -/
private lemma update_le_add {p : ℝ} (hp : 3 / 2 ≤ p) {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) {j : ι} (hj : t j = 0) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    gaussMoment p π (Function.update t j s) / gaussMoment p π t - stepMoment √s p (incl π j) - ε * ∑ i, t i ≤ 0 := by
  have hp1 : 1 ≤ p := by linarith
  set K : Set ((Finset ι → ℝ) × (ι → ℝ)) := {x | StrongNegDep x.1 ∧ IsSampler x.1 ∧ ∀ i, x.2 i ∈ Set.Icc 0 (t i)} with hK
  have hle1 : ∀ ρ : Finset ι → ℝ, IsSampler ρ → ∀ S, ρ S ≤ 1 := fun ρ hρ S =>
    hρ.2 ▸ Finset.single_le_sum (fun S _ => hρ.1 S) (Finset.mem_univ S)
  -- the set of the samplers and of the variances is compact
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := ((fun _ => 0, fun _ => 0) : (Finset ι → ℝ) × (ι → ℝ))) (b := (fun _ => 1, t))).of_isClosed_subset ?_ ?_
    · refine (isClosed_strongNegDep.preimage continuous_fst).inter (IsClosed.inter ?_ ?_)
      · refine IsClosed.inter (s₁ := {x : (Finset ι → ℝ) × (ι → ℝ) | ∀ S, 0 ≤ x.1 S}) ?_ (isClosed_eq (by fun_prop) continuous_const)
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun S => isClosed_le continuous_const (by fun_prop)
      · change IsClosed {x : (Finset ι → ℝ) × (ι → ℝ) | ∀ i, x.2 i ∈ Set.Icc 0 (t i)}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
    · rintro ⟨ρ, u⟩ ⟨-, h2, h3⟩
      exact ⟨⟨fun S => h2.1 S, fun i => (h3 i).1⟩, ⟨fun S => hle1 ρ h2 S, fun i => (h3 i).2⟩⟩
  have hpos : ∀ x ∈ K, 0 < gaussMoment p x.1 x.2 := fun x hx =>
    gaussMoment_pos hp1 hx.1.nonneg (by rw [hx.2.1.2]; exact one_pos) x.2
  -- the function is continuous
  set f : (Finset ι → ℝ) × (ι → ℝ) → ℝ := fun x =>
    gaussMoment p x.1 (Function.update x.2 j s) / gaussMoment p x.1 x.2 - stepMoment √s p (incl x.1 j) - ε * ∑ i, x.2 i with hf
  have hfc : ContinuousOn f K := by
    have c1 : ContinuousOn (fun x : (Finset ι → ℝ) × (ι → ℝ) => gaussMoment p x.1 (Function.update x.2 j s)) K :=
      (continuousOn_gaussMoment hp1).comp (f := fun x : (Finset ι → ℝ) × (ι → ℝ) => (x.1, Function.update x.2 j s))
        (continuous_fst.prodMk (continuous_snd.update j continuous_const)).continuousOn fun x hx => hx.1.nonneg
    have c2 : ContinuousOn (fun x : (Finset ι → ℝ) × (ι → ℝ) => gaussMoment p x.1 x.2) K :=
      (continuousOn_gaussMoment hp1).mono fun x hx => hx.1.nonneg
    have c3 : ContinuousOn (fun x : (Finset ι → ℝ) × (ι → ℝ) => stepMoment √s p (incl x.1 j)) K := by
      refine (continuousOn_stepMoment √s hp1).comp (f := fun x : (Finset ι → ℝ) × (ι → ℝ) => incl x.1 j) ?_
        fun x hx => incl_mem_Icc hx.2.1 j
      refine (continuous_finsetSum _ fun S _ => ?_).continuousOn
      split_ifs <;> fun_prop
    exact ((c1.div c2 fun x hx => (hpos x hx).ne').sub c3).sub (Continuous.continuousOn (by fun_prop))
  have hmem : (π, t) ∈ K := ⟨h, hs, fun i => ⟨ht i, le_rfl⟩⟩
  obtain ⟨⟨ρ, u⟩, hx, hmax⟩ := hKc.exists_isMaxOn ⟨_, hmem⟩ hfc
  refine (hmax hmem).trans ?_
  obtain ⟨g1, g2, g3⟩ := hx
  simp only at g1 g2 g3
  by_cases hne : ∃ i, 0 < u i
  · -- a positive variance is not possible
    have huj : u j = 0 := le_antisymm (hj ▸ (g3 j).2) (g3 j).1
    refine (no_max hp g1 g2 huj s hne hε (fun ρ' k1 k2 => ?_) fun i v hij hv0 hv => ?_).elim
    · have := hmax (show (ρ', u) ∈ K from ⟨k1, k2, g3⟩)
      simp only [hf, Set.mem_ofPred_eq] at this
      linarith
    · have := hmax (show (ρ, Function.update u i v) ∈ K from ⟨g1, g2, fun l => by
        by_cases hl : l = i
        · subst hl; simpa using ⟨hv0, hv.trans (g3 l).2⟩
        · simpa [hl] using g3 l⟩)
      simp only [hf, Set.mem_ofPred_eq] at this
      have e1 : ∑ l, Function.update u i v l = v + ∑ l ∈ univ \ {i}, u l := Finset.sum_update_of_mem (Finset.mem_univ i) _ _
      have e2 : ∑ l, u l = u i + ∑ l ∈ univ \ {i}, u l := by
        have := Finset.sum_update_of_mem (Finset.mem_univ i) u (u i)
        rwa [Function.update_eq_self] at this
      rw [e1, e2] at this
      linarith
  · -- all variances are zero
    have hu0 : u = 0 := funext fun i => le_antisymm (not_lt.1 fun hi => hne ⟨i, hi⟩) (g3 i).1
    simp only [hf, hu0]
    rw [gaussMoment_single p g2, gaussMoment_zero p g2]
    simp

/-- **One more step.** If the signal of the step `j` changes from `0` to `√s`, the moment increases at most by the factor of one Poisson step with
the rate `incl π j`. -/
theorem gaussMoment_update_le {p : ℝ} (hp : 3 / 2 ≤ p) {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) {j : ι} (hj : t j = 0) (s : ℝ) :
    gaussMoment p π (Function.update t j s) ≤ gaussMoment p π t * stepMoment √s p (incl π j) := by
  have hD : 0 < gaussMoment p π t := gaussMoment_pos (by linarith) h.nonneg (by rw [hs.2]; exact one_pos) t
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  rw [mul_comm, ← div_le_iff₀ hD]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := update_le_add hp h hs ht hj s (ε := δ / (∑ i, t i + 1)) (by positivity)
  have h2 : δ / (∑ i, t i + 1) * ∑ i, t i ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The product bound for the variances. -/
private lemma gaussMoment_le_prod {p : ℝ} (hp : 3 / 2 ≤ p) {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) : gaussMoment p π t ≤ ∏ i, stepMoment √(t i) p (incl π i) := by
  -- add the steps one by one
  have key : ∀ A : Finset ι, gaussMoment p π (fun i => if i ∈ A then t i else 0) ≤ ∏ i ∈ A, stepMoment √(t i) p (incl π i) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have e : (fun i => if i ∈ (∅ : Finset ι) then t i else 0) = 0 := by funext i; simp
      rw [e, gaussMoment_zero p hs, Finset.prod_empty]
    | insert j A hj ih =>
      have e : (fun i => if i ∈ insert j A then t i else 0) = Function.update (fun i => if i ∈ A then t i else 0) j (t j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      rw [e, Finset.prod_insert hj, mul_comm]
      exact (gaussMoment_update_le hp h hs (fun i => by split_ifs; exacts [ht i, le_rfl]) (by simp [hj]) _).trans
        (mul_le_mul_of_nonneg_right ih (stepMoment_nonneg _ _ (incl_mem_Icc hs j)))
  simpa using key univ

/-- **The product bound** for each order `p ≥ 3/2` and all signals. -/
theorem samplerLR_rpow_le_prod {p : ℝ} (hp : 3 / 2 ≤ p) {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) (a : ι → ℝ) :
    ∫ z, samplerLR π (fun i => stepRatio (a i)) z ^ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      ≤ ∏ i, stepMoment (a i) p (incl π i) := by
  have h1 := gaussMoment_le_prod hp h hs (t := fun i => a i ^ 2) fun i => sq_nonneg _
  rw [gaussMoment_sq] at h1
  simpa only [Real.sqrt_sq_eq_abs, stepMoment_abs] using h1

/-- The moment of Poisson sampling for one epoch. -/
private lemma integral_poisson_rpow_rates {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (a α : ℝ) :
    ∫ z, samplerLR (poissonSampler q) (fun _ : ι => stepRatio a) z ^ α ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∏ i, stepMoment a α (q i) := by
  unfold stepMoment
  rw [← integral_fintype_prod_eq_prod fun (i : ι) z => (1 - q i + q i * stepRatio a z) ^ α]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  have h2 : ∀ i ∈ (univ : Finset ι), 0 ≤ 1 - q i + q i * stepRatio a (x i) := fun i _ =>
    add_nonneg (sub_nonneg.2 (h1 i)) (mul_nonneg (h0 i) (Real.exp_pos _).le)
  rw [Real.finsetProd_rpow _ _ h2]
  congr 1
  have h := Fintype.prod_add (fun i => q i * stepRatio a (x i)) fun i => 1 - q i
  rw [samplerLR]
  calc _ = ∑ S : Finset ι, (∏ i ∈ S, q i * stepRatio a (x i)) * ∏ i ∈ Sᶜ, (1 - q i) :=
        Finset.sum_congr rfl fun S _ => by rw [poissonSampler, Finset.prod_mul_distrib]; ring
    _ = _ := by rw [← h]; exact Finset.prod_congr rfl fun i _ => add_comm _ _

/-- **Independent epochs** of one sampler with the property `StrongNegDep`. -/
theorem sampler_moment_le_poisson {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => π) a α ≤ samplerMoment (poissonSampler fun y : κ × ι => incl π y.2) a α := by
  have h0 : ∀ i, 0 ≤ incl π i := fun i => (incl_mem_Icc hs i).1
  have h1 : ∀ i, incl π i ≤ 1 := fun i => (incl_mem_Icc hs i).2
  have h2 : ∀ z, 0 ≤ samplerLR π (fun _ : ι => stepRatio a) z := fun z =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hs.1 S) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [← blockSampler_poisson fun (_ : κ) => incl π, samplerMoment_block hs.1, samplerMoment_block (isSampler_poisson h0 h1).1,
    integral_poisson_rpow_rates h0 h1]
  exact pow_le_pow_left₀ (integral_nonneg fun z => Real.rpow_nonneg (h2 z) _) (samplerLR_rpow_le_prod hα h hs fun _ => a) _

/-- **Strongly Rayleigh samplers.** -/
theorem stronglyRayleigh_moment_le_poisson {π : Finset ι → ℝ} (h : StronglyRayleigh π) (hs : IsSampler π) (a : ℝ) {α : ℝ}
    (hα : 3 / 2 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => π) a α ≤ samplerMoment (poissonSampler fun y : κ × ι => incl π y.2) a α :=
  sampler_moment_le_poisson h.strongNegDep hs a hα

/-- **Random allocation with `k` participations**: at most Poisson sampling at the same rate, for each real order `α ≥ 3/2`. -/
theorem uniform_moment_le [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a α := by
  simpa only [incl_uniform hk] using sampler_moment_le_poisson (κ := κ) (strongNegDep_uniform k) (isSampler_uniform hk) a hα

/-- **Both directions** of random allocation, for each real order `α ≥ 3/2`, each `k ≤ T` and each number of independent epochs. The noise is
independent and Gaussian. The right side is the remove direction of Poisson sampling with the rate `k / T`. -/
theorem uniform_two_sided [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (a : ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) :
    max (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a α)
        (samplerMoment (blockSampler fun _ : κ => uniformSampler ι k) a (1 - α))
      ≤ samplerMoment (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) a α :=
  max_le (uniform_moment_le hk a hα) ((uniform_add_moment_le hk a (by linarith)).trans (uniform_moment_le hk a hα))

end DPLean
