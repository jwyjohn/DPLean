import DPLean.Shuffle.ShuffleKL

/-!
# The exact leading term of the KL divergence of two shuffled runs

For `m ≥ 1` and densities with a common ratio bound (`IsRatioDensity`, `γ > 0`), the normal equation of
`ShuffleKL.lean` has a bounded measurable solution (`exists_score`). So the two-sided bound holds for each
configuration of the other users, on each measurable space.

`shuffleChi` is the leading constant. It is a maximum over all bounded measurable functions `f` (a dual form of the
χ²-divergence with respect to the mean covariance of the other users). If all other users have the
same law `R`, then it is `∫ (r - s)² / ρ dQ`, the χ²-type distance with respect to `R`.
-/

open MeasureTheory ProbabilityTheory Set Finset InformationTheory
open scoped ENNReal

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- The quadratic form: two times the mean difference of `f`, minus the mean variance of `f` under the
laws of the other users. -/
noncomputable def scoreForm (Q : Measure Z) (ρ : Fin (m + 1) → Z → ℝ) (i₀ : Fin (m + 1))
    (r s f : Z → ℝ) : ℝ :=
  2 * (∫ z, f z * (r z - s z) ∂Q)
    - (∑ i ∈ univ.erase i₀, ∫ z, (f z - ∫ y, f y * ρ i y ∂Q) ^ 2 * ρ i z ∂Q) / m

/-- The largest value of the quadratic form over all bounded measurable functions. Use it only for
`m ≥ 1`: for `m = 0` the set can be unbounded, and then `sSup` is `0`. -/
noncomputable def shuffleChi (Q : Measure Z) (ρ : Fin (m + 1) → Z → ℝ) (i₀ : Fin (m + 1))
    (r s : Z → ℝ) : ℝ :=
  sSup {v | ∃ f : Z → ℝ, Measurable f ∧ (∃ C, ∀ z, |f z| ≤ C) ∧ v = scoreForm Q ρ i₀ r s f}

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ : Fin (m + 1) → Z → ℝ} {r s : Z → ℝ}
  {e γ : ℝ} {i₀ : Fin (m + 1)}

/-! ### Bounded measurable functions -/

/-- A bounded measurable function. -/
private def BM (f : Z → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ z, |f z| ≤ C

private lemma BM.integrable {f : Z → ℝ} (hf : BM f) : Integrable f Q := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

private lemma BM.const (a : ℝ) : BM fun _ : Z => a := ⟨measurable_const, |a|, fun _ => le_rfl⟩

private lemma BM.add {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM fun z => f z + g z := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  exact ⟨hm.add hm', C + C', fun z => (abs_add_le _ _).trans (add_le_add (hC z) (hC' z))⟩

private lemma BM.mul {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM fun z => f z * g z := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  refine ⟨hm.mul hm', C * C', fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC z) (hC' z) (abs_nonneg _) ((abs_nonneg _).trans (hC z))

private lemma BM.sub {f g : Z → ℝ} (hf : BM f) (hg : BM g) : BM fun z => f z - g z := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hm', C', hC'⟩ := hg
  exact ⟨hm.sub hm', C + C', fun z => (abs_sub _ _).trans (add_le_add (hC z) (hC' z))⟩

private lemma BM.sum {ι : Type*} (S : Finset ι) {f : ι → Z → ℝ} (hf : ∀ i, BM (f i)) :
    BM fun z => ∑ i ∈ S, f i z := by
  choose hm C hC using hf
  exact ⟨Finset.measurable_fun_sum _ fun i _ => hm i, ∑ i ∈ S, C i, fun z =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i z)⟩

/-- The inverse of a function with a positive lower bound is bounded. -/
private lemma BM.inv {f : Z → ℝ} (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ) (h : ∀ z, δ ≤ f z) :
    BM fun z => (f z)⁻¹ := by
  refine ⟨hf.inv, δ⁻¹, fun z => ?_⟩
  rw [abs_of_pos (inv_pos.2 (hδ.trans_le (h z)))]
  exact inv_anti₀ hδ (h z)

omit [IsProbabilityMeasure Q] in
private lemma IsRatioDensity.bm {f : Z → ℝ} (h : IsRatioDensity Q f e γ) (hγ : 0 < γ) : BM f :=
  ⟨h.meas, e * γ, fun z => by rw [abs_of_pos (hγ.trans_le (h.lower z))]; exact h.upper z⟩

private lemma card_erase_eq (i₀ : Fin (m + 1)) :
    ((univ.erase i₀ : Finset (Fin (m + 1))).card : ℝ) = m := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

/-! ### The finite linear system -/

/-- A positive matrix with row sums and column sums `1`: the system `c - A c = b` has a solution for
each `b` with sum `0`. -/
private lemma exists_solution {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (hA : ∀ k i, 0 < A k i)
    (hrow : ∀ k, ∑ i, A k i = 1) (hcol : ∀ i, ∑ k, A k i = 1) (b : ι → ℝ) (hb : ∑ k, b k = 0) :
    ∃ c : ι → ℝ, ∀ k, c k - ∑ i, A k i * c i = b k := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun k => (hι.false k).elim⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the map `c ↦ c - A c + (∑ c) 1`
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c k => c k - ∑ i, A k i * c i + ∑ i, c i
      map_add' := fun x y => by
        funext k
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a x => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sub, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hL : ∀ c k, L c k = c k - ∑ i, A k i * c i + ∑ i, c i := fun _ _ => rfl
  have hsumL : ∀ c, ∑ k, L c k = Fintype.card ι * ∑ i, c i := fun c => by
    simp only [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul, sub_self, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 : ∑ i, c i = 0 := by
      have h := hsumL c
      rw [hc] at h
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hcard.ne'
    -- maximum principle
    obtain ⟨k, hk⟩ := Finite.exists_max c
    have h1 : ∑ i, A k i * (c k - c i) = 0 := by
      have h := congrFun hc k
      rw [hL, h0, Pi.zero_apply, add_zero] at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
      exact h
    have h2 : ∀ i, c i = c k := fun i => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hA k i).le (sub_nonneg.2 (hk i))).1 h1 i (Finset.mem_univ i)
      have := (mul_eq_zero.1 h).resolve_left (hA k i).ne'
      linarith
    have h3 : c k = 0 := by
      simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_left hcard.ne'
    funext i
    rw [h2 i, h3, Pi.zero_apply]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) b
  have h0 : ∑ i, c i = 0 := by
    have h := hsumL c
    rw [hc, hb] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hcard.ne'
  refine ⟨c, fun k => ?_⟩
  rw [← hc, hL, h0, add_zero]

/-- **The normal equation has a bounded solution.** -/
theorem exists_score (hm : 1 ≤ m) (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) :
    ∃ (f : Z → ℝ) (C : ℝ) (c : Fin (m + 1) → ℝ), Measurable f ∧ (∀ z, |f z| ≤ C) ∧
      (∀ i, ∫ z, f z * ρ i z ∂Q = c i) ∧
      ∀ z, ∑ i ∈ univ.erase i₀, (f z - c i) * ρ i z = m * (r z - s z) := by
  classical
  set I : Finset (Fin (m + 1)) := univ.erase i₀ with hI
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ0 : ∀ i z, 0 < ρ i z := fun i z => hγ.trans_le ((hρ i).lower z)
  have hρb : ∀ i, BM (ρ i) := fun i => (hρ i).bm hγ
  have hΔb : BM fun z => r z - s z := (hr.bm hγ).sub (hs.bm hγ)
  -- the sum of the densities of the other users, and its inverse
  set S : Z → ℝ := fun z => ∑ i ∈ I, ρ i z with hS
  have hSγ : ∀ z, m * γ ≤ S z := fun z => by
    have h := Finset.card_nsmul_le_sum I (fun i => ρ i z) γ fun i _ => (hρ i).lower z
    rwa [nsmul_eq_mul, card_erase_eq] at h
  have hS0 : ∀ z, 0 < S z := fun z => (mul_pos hm0 hγ).trans_le (hSγ z)
  have hSb : BM S := BM.sum I hρb
  set W : Z → ℝ := fun z => (S z)⁻¹ with hW
  have hWb : BM W := BM.inv hSb.1 (mul_pos hm0 hγ) hSγ
  have hW0 : ∀ z, 0 < W z := fun z => inv_pos.2 (hS0 z)
  have hSW : ∀ z, S z * W z = 1 := fun z => mul_inv_cancel₀ (hS0 z).ne'
  -- the matrix of the linear system
  have hAb : ∀ k i, BM fun z => ρ i z * (ρ k z * W z) := fun k i => (hρb i).mul ((hρb k).mul hWb)
  set A : Fin (m + 1) → Fin (m + 1) → ℝ := fun k i => ∫ z, ρ i z * (ρ k z * W z) ∂Q with hA
  have hA0 : ∀ k i, 0 < A k i := fun k i => by
    have hpos : ∀ z, 0 < ρ i z * (ρ k z * W z) := fun z =>
      mul_pos (hρ0 i z) (mul_pos (hρ0 k z) (hW0 z))
    refine (integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) (hAb k i).integrable).2 ?_
    rw [Function.support_eq_univ fun z => (hpos z).ne']
    simp
  have hAs : ∀ k i, A k i = A i k := fun k i =>
    integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  have hrow : ∀ k, ∑ i ∈ I, A k i = 1 := fun k => by
    rw [hA, ← integral_finsetSum _ fun i _ => (hAb k i).integrable, ← (hρ k).mean]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [← Finset.sum_mul]
    calc S z * (ρ k z * W z) = ρ k z * (S z * W z) := by ring
      _ = ρ k z := by rw [hSW, mul_one]
  -- the right side of the linear system
  have hBb : ∀ k, BM fun z => m * (r z - s z) * (ρ k z * W z) := fun k =>
    ((BM.const (m : ℝ)).mul hΔb).mul ((hρb k).mul hWb)
  set b : Fin (m + 1) → ℝ := fun k => ∫ z, m * (r z - s z) * (ρ k z * W z) ∂Q with hb
  have hbsum : ∑ k ∈ I, b k = 0 := by
    rw [hb, ← integral_finsetSum _ fun k _ => (hBb k).integrable]
    have h : ∀ z, ∑ k ∈ I, m * (r z - s z) * (ρ k z * W z) = m * (r z - s z) := fun z => by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      change m * (r z - s z) * (S z * W z) = _
      rw [hSW, mul_one]
    simp only [h]
    rw [integral_const_mul, integral_sub (hr.bm hγ).integrable (hs.bm hγ).integrable, hr.mean,
      hs.mean, sub_self, mul_zero]
  obtain ⟨c', hc'⟩ := exists_solution (ι := I) (fun k i => A k i) (fun k i => hA0 k i)
    (fun k => by rw [Finset.sum_coe_sort I fun i => A k i]; exact hrow k)
    (fun i => by
      rw [Finset.sum_coe_sort I fun k => A k i, ← hrow i]
      exact Finset.sum_congr rfl fun k _ => hAs k i)
    (fun k => b k) (by rw [Finset.sum_coe_sort I b]; exact hbsum)
  let c : Fin (m + 1) → ℝ := fun i => if h : i ∈ I then c' ⟨i, h⟩ else 0
  have hc : ∀ k ∈ I, b k + ∑ i ∈ I, c i * A k i = c k := fun k hk => by
    have h := hc' ⟨k, hk⟩
    have h1 : ∑ i : I, A k i * c' i = ∑ i ∈ I, c i * A k i := by
      rw [← Finset.sum_coe_sort I]
      exact Finset.sum_congr rfl fun i _ => by simp [c, mul_comm]
    simp only [h1] at h
    have h2 : c k = c' ⟨k, hk⟩ := by simp only [c, hk, dite_true]
    rw [h2]
    linarith
  -- the solution
  have hNb : BM fun z => m * (r z - s z) + ∑ i ∈ I, c i * ρ i z :=
    ((BM.const (m : ℝ)).mul hΔb).add (BM.sum I fun i => (BM.const (c i)).mul (hρb i))
  set f : Z → ℝ := fun z => (m * (r z - s z) + ∑ i ∈ I, c i * ρ i z) * W z with hf
  have hfb : BM f := hNb.mul hWb
  have hmean : ∀ k ∈ I, ∫ z, f z * ρ k z ∂Q = c k := fun k hk => by
    rw [← hc k hk]
    have h : ∀ z, f z * ρ k z
        = m * (r z - s z) * (ρ k z * W z) + ∑ i ∈ I, c i * (ρ i z * (ρ k z * W z)) := fun z => by
      have h1 : ∑ i ∈ I, c i * (ρ i z * (ρ k z * W z)) = (∑ i ∈ I, c i * ρ i z) * (ρ k z * W z) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hf]
      ring
    have h2 : ∀ i, BM fun z => c i * (ρ i z * (ρ k z * W z)) := fun i => (BM.const (c i)).mul (hAb k i)
    simp only [h]
    rw [integral_add (hBb k).integrable (BM.sum I h2).integrable,
      integral_finsetSum _ fun i _ => (h2 i).integrable]
    simp only [integral_const_mul, hb, hA]
  obtain ⟨C, hC⟩ := hfb.2
  refine ⟨f, C, fun i => ∫ z, f z * ρ i z ∂Q, hfb.1, hC, fun _ => rfl, fun z => ?_⟩
  have h0 : ∑ i ∈ I, (f z - ∫ y, f y * ρ i y ∂Q) * ρ i z = ∑ i ∈ I, (f z - c i) * ρ i z :=
    Finset.sum_congr rfl fun i hi => by rw [hmean i hi]
  refine h0.trans ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change f z * S z - _ = _
  have h : f z * S z = m * (r z - s z) + ∑ i ∈ I, c i * ρ i z := by
    rw [hf]
    calc (m * (r z - s z) + ∑ i ∈ I, c i * ρ i z) * W z * S z
        = (m * (r z - s z) + ∑ i ∈ I, c i * ρ i z) * (S z * W z) := by ring
      _ = _ := by rw [hSW, mul_one]
  rw [h]
  ring

/-- The leading constant is the mean variance of the solution. -/
theorem shuffleChi_eq (hm : 1 ≤ m) (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    {f : Z → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ z, |f z| ≤ C) {c : Fin (m + 1) → ℝ}
    (hc : ∀ i ≠ i₀, ∫ z, f z * ρ i z ∂Q = c i)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, (f z - c i) * ρ i z = m * (r z - s z)) :
    shuffleChi Q ρ i₀ r s = (∑ i ∈ univ.erase i₀, ∫ z, (f z - c i) ^ 2 * ρ i z ∂Q) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ0 : ∀ i z, 0 ≤ ρ i z := fun i z => hγ.le.trans ((hρ i).lower z)
  have hρb : ∀ i, BM (ρ i) := fun i => (hρ i).bm hγ
  have hfb : BM f := ⟨hf, C, hfC⟩
  have hgb : ∀ i, BM fun z => f z - c i := fun i => hfb.sub (BM.const _)
  -- the mean difference of `h` is the mean covariance of `h` and `f`
  have hcov : ∀ h : Z → ℝ, BM h → m * ∫ z, h z * (r z - s z) ∂Q
      = ∑ i ∈ univ.erase i₀, ∫ z, (h z - ∫ y, h y * ρ i y ∂Q) * (f z - c i) * ρ i z ∂Q := by
    intro h hh
    have h1 : ∀ i, BM fun z => h z * ((f z - c i) * ρ i z) := fun i => hh.mul ((hgb i).mul (hρb i))
    have h2 : m * ∫ z, h z * (r z - s z) ∂Q
        = ∑ i ∈ univ.erase i₀, ∫ z, h z * ((f z - c i) * ρ i z) ∂Q := by
      rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => (h1 i).integrable]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [← Finset.mul_sum, hsum z]
      ring
    rw [h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h3 : ∫ z, (f z - c i) * ρ i z ∂Q = 0 := by
      simp only [sub_mul]
      rw [integral_sub (hfb.mul (hρb i)).integrable ((BM.const (c i)).mul (hρb i)).integrable,
        integral_const_mul, (hρ i).mean, hc i (Finset.ne_of_mem_erase hi), mul_one, sub_self]
    have h4 : ∀ z, (h z - ∫ y, h y * ρ i y ∂Q) * (f z - c i) * ρ i z
        = h z * ((f z - c i) * ρ i z) - (∫ y, h y * ρ i y ∂Q) * ((f z - c i) * ρ i z) := fun z => by
      ring
    simp only [h4]
    rw [integral_sub (h1 i).integrable ((BM.const _).mul ((hgb i).mul (hρb i))).integrable,
      integral_const_mul, h3, mul_zero, sub_zero]
  have hform : ∀ h : Z → ℝ, BM h → scoreForm Q ρ i₀ r s h
      = (2 * (∑ i ∈ univ.erase i₀, ∫ z, (h z - ∫ y, h y * ρ i y ∂Q) * (f z - c i) * ρ i z ∂Q)
        - ∑ i ∈ univ.erase i₀, ∫ z, (h z - ∫ y, h y * ρ i y ∂Q) ^ 2 * ρ i z ∂Q) / m := by
    intro h hh
    rw [scoreForm, ← hcov h hh]
    field_simp
  refine IsGreatest.csSup_eq ⟨⟨f, hf, ⟨C, hfC⟩, ?_⟩, ?_⟩
  · -- the value at `f`
    rw [hform f hfb]
    congr 1
    rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i (Finset.ne_of_mem_erase hi)]
    simp only [← pow_two]
    ring
  · -- the upper bound
    rintro v ⟨h, hh, hhC, rfl⟩
    have hhb : BM h := ⟨hh, hhC⟩
    rw [hform h hhb]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hub : BM fun z => h z - ∫ y, h y * ρ i y ∂Q := hhb.sub (BM.const _)
    have b1 : BM fun z => (h z - ∫ y, h y * ρ i y ∂Q) * (f z - c i) * ρ i z :=
      (hub.mul (hgb i)).mul (hρb i)
    have b2 : BM fun z => (h z - ∫ y, h y * ρ i y ∂Q) ^ 2 * ρ i z := by
      simp only [pow_two]; exact (hub.mul hub).mul (hρb i)
    have b3 : BM fun z => (f z - c i) ^ 2 * ρ i z := by
      simp only [pow_two]; exact ((hgb i).mul (hgb i)).mul (hρb i)
    rw [← integral_const_mul, ← integral_sub ((BM.const 2).mul b1).integrable b2.integrable]
    refine integral_mono (((BM.const 2).mul b1).sub b2).integrable b3.integrable fun z => ?_
    have := mul_nonneg (sq_nonneg (h z - (∫ y, h y * ρ i y ∂Q) - (f z - c i))) (hρ0 i z)
    simp only
    nlinarith

/-- **Two-sided bound for each configuration.** -/
theorem klDiv_shuffleLaw_mem_Icc (hm : 1 ≤ m) (he : 1 ≤ e) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hr : IsRatioDensity Q r e γ)
    (hs : IsRatioDensity Q s e γ) :
    klDiv (shuffleLaw (slotLaws Q ρ i₀ r)) (shuffleLaw (slotLaws Q ρ i₀ s)) ∈ Icc
      (ENNReal.ofReal (shuffleChi Q ρ i₀ r s / (2 * (m + e))))
      (ENNReal.ofReal (shuffleChi Q ρ i₀ r s / (2 * m) * (1 + liftError e / m))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨f, C, c, hf, hfC, hc, hsum⟩ := exists_score (i₀ := i₀) hm hγ hρ hr hs
  have hchi := shuffleChi_eq hm hγ hρ hf hfC (fun i _ => hc i) hsum
  have hup : ∀ i z, e * γ ≤ e * ρ i z := fun i z =>
    mul_le_mul_of_nonneg_left ((hρ i).lower z) (zero_le_one.trans he)
  constructor
  · rw [hchi]
    exact le_klDiv_shuffleLaw_of_score hm hγ (fun i => (hρ i).meas) (fun i => (hρ i).lower)
      (fun i => (hρ i).upper) (fun i => (hρ i).mean) hr.meas hr.lower hr.upper hr.mean hs.meas
      hs.lower hs.upper hs.mean (fun i z => (hr.upper z).trans (hup i z))
      (fun i z => (hs.upper z).trans (hup i z)) hf hfC (fun i _ => hc i) hsum
  · obtain ⟨D, hD⟩ : ∃ D, ∀ i, |c i| ≤ D :=
      ⟨∑ i, |c i|, fun i => Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)⟩
    have h := klDiv_shuffleLaw_le_of_score (g := fun i z => f z - c i) (C := C + D) hm he hγ hρ hr hs
      (fun i => hf.sub_const _) (fun i z => (abs_sub _ _).trans (add_le_add (hfC z) (hD i)))
      (fun i _ => by
        have hfb : BM f := ⟨hf, C, hfC⟩
        have hρb := (hρ i).bm hγ
        simp only [sub_mul]
        rw [integral_sub (hfb.mul hρb).integrable ((BM.const (c i)).mul hρb).integrable,
          integral_const_mul, (hρ i).mean, hc i, mul_one, sub_self]) hsum
    refine h.trans (le_of_eq ?_)
    rw [hchi]
    congr 1
    field_simp

/-- If all other users have the same density, the leading constant is a χ²-type distance. -/
theorem shuffleChi_same (hm : 1 ≤ m) (hγ : 0 < γ) {ρ₀ : Z → ℝ} (hρ : IsRatioDensity Q ρ₀ e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) :
    shuffleChi Q (fun _ : Fin (m + 1) => ρ₀) i₀ r s = ∫ z, (r z - s z) ^ 2 / ρ₀ z ∂Q := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ0 : ∀ z, 0 < ρ₀ z := fun z => hγ.trans_le (hρ.lower z)
  have hΔb : BM fun z => r z - s z := (hr.bm hγ).sub (hs.bm hγ)
  have hfb : BM fun z => (r z - s z) * (ρ₀ z)⁻¹ := hΔb.mul (BM.inv hρ.meas hγ hρ.lower)
  have hfρ : ∀ z, (r z - s z) * (ρ₀ z)⁻¹ * ρ₀ z = r z - s z := fun z =>
    inv_mul_cancel_right₀ (hρ0 z).ne' _
  obtain ⟨C, hC⟩ := hfb.2
  rw [shuffleChi_eq (c := fun _ => 0) hm hγ (fun _ => hρ) hfb.1 hC (fun i _ => ?_) fun z => ?_]
  · have h : ∀ z, ((r z - s z) * (ρ₀ z)⁻¹ - 0) ^ 2 * ρ₀ z = (r z - s z) ^ 2 / ρ₀ z := fun z => by
      have := (hρ0 z).ne'
      field_simp
      ring
    simp only [h, Finset.sum_const, nsmul_eq_mul, card_erase_eq]
    field_simp
  · simp only [hfρ]
    rw [integral_sub (hr.bm hγ).integrable (hs.bm hγ).integrable, hr.mean, hs.mean, sub_self]
  · simp only [sub_zero, hfρ, Finset.sum_const, nsmul_eq_mul, card_erase_eq]

/-- The leading constant is at most the mean of its values for one common law. -/
theorem shuffleChi_le (hm : 1 ≤ m) (hγ : 0 < γ) (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ) :
    shuffleChi Q ρ i₀ r s
      ≤ (∑ i ∈ univ.erase i₀, ∫ z, (r z - s z) ^ 2 / ρ i z ∂Q) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hΔb : BM fun z => r z - s z := (hr.bm hγ).sub (hs.bm hγ)
  have hΔ0 : ∫ z, (r z - s z) ∂Q = 0 := by
    rw [integral_sub (hr.bm hγ).integrable (hs.bm hγ).integrable, hr.mean, hs.mean, sub_self]
  refine csSup_le ⟨_, fun _ => 0, measurable_const, ⟨0, fun _ => by simp⟩, rfl⟩ ?_
  rintro v ⟨h, hh, hhC, rfl⟩
  have hhb : BM h := ⟨hh, hhC⟩
  -- one user: complete the square
  have key : ∀ i, 2 * (∫ z, h z * (r z - s z) ∂Q)
      - ∫ z, (h z - ∫ y, h y * ρ i y ∂Q) ^ 2 * ρ i z ∂Q ≤ ∫ z, (r z - s z) ^ 2 / ρ i z ∂Q := by
    intro i
    have hρb := (hρ i).bm hγ
    set a := ∫ y, h y * ρ i y ∂Q
    have hub : BM fun z => h z - a := hhb.sub (BM.const _)
    have h1 : ∫ z, h z * (r z - s z) ∂Q = ∫ z, (h z - a) * (r z - s z) ∂Q := by
      simp only [sub_mul _ a]
      rw [integral_sub (hhb.mul hΔb).integrable ((BM.const a).mul hΔb).integrable,
        integral_const_mul, hΔ0, mul_zero, sub_zero]
    have b2 : BM fun z => (h z - a) ^ 2 * ρ i z := by
      simp only [pow_two]; exact (hub.mul hub).mul hρb
    have b3 : BM fun z => (r z - s z) ^ 2 / ρ i z := by
      simp only [pow_two, div_eq_mul_inv]
      exact (hΔb.mul hΔb).mul (BM.inv (hρ i).meas hγ (hρ i).lower)
    have b1 := (BM.const (Z := Z) 2).mul (hub.mul hΔb)
    rw [h1, ← integral_const_mul, ← integral_sub b1.integrable b2.integrable]
    refine integral_mono (b1.sub b2).integrable b3.integrable fun z => ?_
    have hρ0 : 0 < ρ i z := hγ.trans_le ((hρ i).lower z)
    simp only
    rw [le_div_iff₀ hρ0]
    nlinarith [sq_nonneg ((h z - a) * ρ i z - (r z - s z))]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ univ.erase i₀) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_erase_eq] at hs
  rw [scoreForm, le_div_iff₀ hm0, sub_mul, div_mul_cancel₀ _ hm0.ne']
  linarith

end DPLean
