import DPLean.Allocation.Defs

/-!
# Samplers with a strong form of negative dependence

A sampler `π` is a law on the subsets of `ι`. Multiply `π S` by a positive weight `w i` for each `i ∈ S`. The sampler has the property
`StrongNegDep` if, for all weights,

* two different coordinates have a covariance that is at most zero (`pair`);
* each coordinate has a covariance with the size of the set that is at least zero (`size`).

Uniform sampling of `k` elements has this property. So has each strongly Rayleigh law (see `DPLean/Allocation/StronglyRayleigh.lean`).
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `A` over all sets, with the weights `w`. -/
noncomputable def wsum (π : Finset ι → ℝ) (w : ι → ℝ) (A : Finset ι → ℝ) : ℝ := ∑ S, π S * (∏ i ∈ S, w i) * A S

/-- The covariance conditions for all positive weights. The law is not normalized here. -/
structure StrongNegDep (π : Finset ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ π S
  pair : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ i j, i ≠ j →
    wsum π w (fun _ => 1) * wsum π w (fun S => if i ∈ S ∧ j ∈ S then 1 else 0)
      ≤ wsum π w (fun S => if i ∈ S then 1 else 0) * wsum π w (fun S => if j ∈ S then 1 else 0)
  size : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ i,
    wsum π w (fun S => if i ∈ S then 1 else 0) * wsum π w (fun S => (#S : ℝ))
      ≤ wsum π w (fun _ => 1) * wsum π w (fun S => if i ∈ S then (#S : ℝ) else 0)

/-- The probability that the sampler takes `i`. -/
noncomputable def incl (π : Finset ι → ℝ) (i : ι) : ℝ := ∑ S, if i ∈ S then π S else 0

/-- The probability that the sampler takes `i` and `j`. -/
noncomputable def incl₂ (π : Finset ι → ℝ) (i j : ι) : ℝ := ∑ S, if i ∈ S ∧ j ∈ S then π S else 0

/-- Multiply the weight of the coordinate `i` by `exp x`. The result is not normalized. -/
noncomputable def tiltAt (π : Finset ι → ℝ) (i : ι) (x : ℝ) (S : Finset ι) : ℝ := if i ∈ S then Real.exp x * π S else π S

/-! ### Conditioning on one coordinate -/

/-- The part of the law with `i ∈ S`. -/
private noncomputable def condIn (π : Finset ι → ℝ) (i : ι) (S : Finset ι) : ℝ := if i ∈ S then π S else 0

/-- The part of the law with `i ∉ S`. -/
private noncomputable def condOut (π : Finset ι → ℝ) (i : ι) (S : Finset ι) : ℝ := if i ∈ S then 0 else π S

omit [Fintype ι] in
private lemma prod_update_mul (w : ι → ℝ) (i : ι) (t : ℝ) (S : Finset ι) :
    ∏ l ∈ S, Function.update w i (t * w i) l = (if i ∈ S then t else 1) * ∏ l ∈ S, w l := by
  split_ifs with h
  · rw [prod_update_of_mem h, ← mul_prod_erase S w h, sdiff_singleton_eq_erase, mul_assoc]
  · rw [prod_update_of_notMem h, one_mul]

omit [Fintype ι] in
private lemma update_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) {t : ℝ} (ht : 0 < t) (l : ι) :
    0 < Function.update w i (t * w i) l := by
  by_cases h : l = i
  · subst h; simpa using mul_pos ht (hw l)
  · simpa [h] using hw l

/-- The weighted sum is affine in the weight of one coordinate. -/
private lemma wsum_update (π : Finset ι → ℝ) (w : ι → ℝ) (i : ι) (t : ℝ) (A : Finset ι → ℝ) :
    wsum π (Function.update w i (t * w i)) A = wsum (condOut π i) w A + t * wsum (condIn π i) w A := by
  unfold wsum condOut condIn
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_update_mul]
  split_ifs <;> ring

private lemma wsum_tiltAt (π : Finset ι → ℝ) (w : ι → ℝ) (i : ι) (x : ℝ) (A : Finset ι → ℝ) :
    wsum (tiltAt π i x) w A = wsum π (Function.update w i (Real.exp x * w i)) A := by
  unfold wsum tiltAt
  refine sum_congr rfl fun S _ => ?_
  rw [prod_update_mul]
  split_ifs <;> ring

omit [DecidableEq ι] in
private lemma wsum_const_mul (π : Finset ι → ℝ) (w : ι → ℝ) (c : ℝ) (A : Finset ι → ℝ) :
    wsum (fun S => c * π S) w A = c * wsum π w A := by
  unfold wsum
  rw [mul_sum]
  exact sum_congr rfl fun S _ => by ring

omit [DecidableEq ι] in
private lemma wsum_one (π A : Finset ι → ℝ) : wsum π (fun _ => 1) A = ∑ S, π S * A S := by
  simp [wsum]

omit [DecidableEq ι] in
private lemma continuous_wsum (w : ι → ℝ) (A : Finset ι → ℝ) :
    Continuous fun π : Finset ι → ℝ => wsum π w A := by
  unfold wsum; fun_prop

/-- An inequality between two products of affine functions on `t > 0` gives the inequality at `t = 0`. -/
private lemma affine_zero {a b c d a' b' c' d' : ℝ}
    (h : ∀ t : ℝ, 0 < t → (a + t * b) * (c + t * d) ≤ (a' + t * b') * (c' + t * d')) :
    a * c ≤ a' * c' := by
  have h1 : Filter.Tendsto (fun t : ℝ => (a + t * b) * (c + t * d)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * c)) := by
    have : Continuous fun t : ℝ => (a + t * b) * (c + t * d) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun t : ℝ => (a' + t * b') * (c' + t * d')) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a' * c')) := by
    have : Continuous fun t : ℝ => (a' + t * b') * (c' + t * d') := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun t ht => h t ht)

/-- The same inequality gives the inequality between the coefficients of `t ^ 2`. -/
private lemma affine_top {a b c d a' b' c' d' : ℝ}
    (h : ∀ t : ℝ, 0 < t → (a + t * b) * (c + t * d) ≤ (a' + t * b') * (c' + t * d')) :
    b * d ≤ b' * d' := by
  refine affine_zero (b := a) (d := c) (b' := a') (d' := c') fun t ht => ?_
  have h1 := mul_le_mul_of_nonneg_left (h t⁻¹ (inv_pos.2 ht)) (sq_nonneg t)
  have e : ∀ x y z u : ℝ, t ^ 2 * ((x + t⁻¹ * y) * (z + t⁻¹ * u)) = (y + t * x) * (u + t * z) := by
    intro x y z u; field_simp; ring
  rwa [e, e] at h1

theorem StrongNegDep.tiltAt {π : Finset ι → ℝ} (h : StrongNegDep π) (i : ι) (x : ℝ) : StrongNegDep (tiltAt π i x) := by
  refine ⟨fun S => ?_, fun w hw j l hjl => ?_, fun w hw j => ?_⟩
  · unfold DPLean.tiltAt
    split_ifs
    · exact mul_nonneg (Real.exp_pos x).le (h.nonneg S)
    · exact h.nonneg S
  · simp only [wsum_tiltAt]
    exact h.pair _ (update_pos hw i (Real.exp_pos x)) j l hjl
  · simp only [wsum_tiltAt]
    exact h.size _ (update_pos hw i (Real.exp_pos x)) j

theorem StrongNegDep.const_mul {π : Finset ι → ℝ} (h : StrongNegDep π) {c : ℝ} (hc : 0 ≤ c) : StrongNegDep fun S => c * π S := by
  refine ⟨fun S => mul_nonneg hc (h.nonneg S), fun w hw j l hjl => ?_, fun w hw j => ?_⟩
  · simp only [wsum_const_mul]
    have := mul_le_mul_of_nonneg_left (h.pair w hw j l hjl) (mul_nonneg hc hc)
    linarith
  · simp only [wsum_const_mul]
    have := mul_le_mul_of_nonneg_left (h.size w hw j) (mul_nonneg hc hc)
    linarith

/-- The conditions are closed. -/
theorem isClosed_strongNegDep : IsClosed {π : Finset ι → ℝ | StrongNegDep π} := by
  have e : {π : Finset ι → ℝ | StrongNegDep π} =
      (⋂ S, {π | 0 ≤ π S}) ∩
      ((⋂ (w : ι → ℝ) (_ : ∀ i, 0 < w i) (i : ι) (j : ι) (_ : i ≠ j),
        {π | wsum π w (fun _ => 1) * wsum π w (fun S => if i ∈ S ∧ j ∈ S then 1 else 0)
          ≤ wsum π w (fun S => if i ∈ S then 1 else 0) * wsum π w (fun S => if j ∈ S then 1 else 0)}) ∩
      (⋂ (w : ι → ℝ) (_ : ∀ i, 0 < w i) (i : ι),
        {π | wsum π w (fun S => if i ∈ S then 1 else 0) * wsum π w (fun S => (#S : ℝ))
          ≤ wsum π w (fun _ => 1) * wsum π w (fun S => if i ∈ S then (#S : ℝ) else 0)})) := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.nonneg, h.pair, h.size⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine (isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le ((continuous_wsum _ _).mul (continuous_wsum _ _))
        ((continuous_wsum _ _).mul (continuous_wsum _ _))
  · exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_le ((continuous_wsum _ _).mul (continuous_wsum _ _)) ((continuous_wsum _ _).mul (continuous_wsum _ _))

theorem StrongNegDep.incl₂_le {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) {i j : ι} (hij : i ≠ j) :
    incl₂ π i j ≤ incl π i * incl π j := by
  have := h.pair (fun _ => 1) (fun _ => one_pos) i j hij
  simpa [wsum_one, hs.2, incl, incl₂] using this

/-- The two conditional laws keep the property. -/
private lemma strongNegDep_cond {π : Finset ι → ℝ} (h : StrongNegDep π) (i : ι) :
    StrongNegDep (condOut π i) ∧ StrongNegDep (condIn π i) := by
  have hp : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ j l, j ≠ l → ∀ t : ℝ, 0 < t → _ :=
    fun w hw j l hjl t ht => h.pair _ (update_pos hw i ht) j l hjl
  have hz : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ j, ∀ t : ℝ, 0 < t → _ :=
    fun w hw j t ht => h.size _ (update_pos hw i ht) j
  simp only [wsum_update] at hp hz
  refine ⟨⟨fun S => ?_, fun w hw j l hjl => affine_zero (hp w hw j l hjl), fun w hw j => affine_zero (hz w hw j)⟩,
    ⟨fun S => ?_, fun w hw j l hjl => affine_top (hp w hw j l hjl), fun w hw j => affine_top (hz w hw j)⟩⟩
  · unfold condOut; split_ifs
    exacts [le_rfl, h.nonneg S]
  · unfold condIn; split_ifs
    exacts [h.nonneg S, le_rfl]

/-! ### The covariance of the count -/

/-- An average with the size of `S ∩ J` is a sum over the coordinates of `J`. -/
private lemma sum_count (π : Finset ι → ℝ) (J : Finset ι) (B : Finset ι → ℝ) :
    ∑ S, π S * ((#(S ∩ J) : ℝ) * B S) = ∑ j ∈ J, ∑ S, if j ∈ S then π S * B S else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have : (#(S ∩ J) : ℝ) = ∑ j ∈ J, if j ∈ S then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
  rw [this, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

private lemma sum_count_one (π : Finset ι → ℝ) (J : Finset ι) :
    ∑ S, π S * (#(S ∩ J) : ℝ) = ∑ j ∈ J, incl π j := by
  simpa [incl] using sum_count π J fun _ => 1

omit [DecidableEq ι] in
private lemma sum_mul_eq_zero {ρ : Finset ι → ℝ} (h0 : ∀ S, 0 ≤ ρ S) (h : ∑ S, ρ S = 0) (A : Finset ι → ℝ) :
    ∑ S, ρ S * A S = 0 := by
  refine sum_eq_zero fun S _ => ?_
  rw [(sum_eq_zero_iff_of_nonneg fun S _ => h0 S).1 h S (mem_univ S), zero_mul]

/-- The law of total covariance for two groups with the weights `Z1` and `Z0`. -/
private lemma total_cov {Z1 Z0 a1 a0 b1 b0 c1 c0 : ℝ} (hZ1 : 0 < Z1) (hZ0 : 0 < Z0) (h1 : a1 * b1 ≤ Z1 * c1)
    (h0 : a0 * b0 ≤ Z0 * c0) (hP0 : 0 ≤ Z0 * (a1 + Z1) - Z1 * a0) (hP1 : Z0 * (a1 + Z1) - Z1 * a0 ≤ Z1 * Z0)
    (hD : (Z1 + Z0) * (c1 + b1 + c0) - (a1 + Z1 + a0) * (b1 + b0) < 0) :
    (Z1 + Z0) * b1 - Z1 * (b1 + b0) ≤ (Z1 + Z0) * (c1 + b1 + c0) - (a1 + Z1 + a0) * (b1 + b0) := by
  set D := (Z1 + Z0) * (c1 + b1 + c0) - (a1 + Z1 + a0) * (b1 + b0) with hDdef
  set P := Z0 * (a1 + Z1) - Z1 * a0 with hP
  have hQ : (Z1 + Z0) * b1 - Z1 * (b1 + b0) = Z0 * b1 - Z1 * b0 := by ring
  rw [hQ]
  set Q := Z0 * b1 - Z1 * b0 with hQdef
  have key : Z1 * Z0 * D = (Z1 + Z0) * (Z0 * (Z1 * c1 - a1 * b1) + Z1 * (Z0 * c0 - a0 * b0)) + P * Q := by
    rw [hDdef, hP, hQdef]; ring
  have hZ : 0 < Z1 * Z0 := mul_pos hZ1 hZ0
  have h2 : P * Q ≤ Z1 * Z0 * D := by
    rw [key]
    have : 0 ≤ (Z1 + Z0) * (Z0 * (Z1 * c1 - a1 * b1) + Z1 * (Z0 * c0 - a0 * b0)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hZ0.le (by linarith)) (mul_nonneg hZ1.le (by linarith)))
    linarith
  have h3 : Z1 * Z0 * D < 0 := mul_neg_of_pos_of_neg hZ hD
  have hQneg : Q < 0 := by
    by_contra hc
    have := mul_nonneg hP0 (not_lt.1 hc)
    linarith
  have h4 : Z1 * Z0 * Q ≤ P * Q := mul_le_mul_of_nonpos_right hP1 hQneg.le
  exact le_of_mul_le_mul_left (h4.trans h2) hZ

/-- The covariance of one coordinate `i ∈ J` with the size of `S ∩ J` is at least zero and at most the variance of the coordinate. -/
private lemma count_incl_bounds {π : Finset ι → ℝ} (h : StrongNegDep π) {J : Finset ι} {i : ι} (hi : i ∈ J) :
    0 ≤ (∑ S, π S) * (∑ j ∈ J, incl₂ π i j) - incl π i * ∑ j ∈ J, incl π j ∧
    (∑ S, π S) * (∑ j ∈ J, incl₂ π i j) - incl π i * ∑ j ∈ J, incl π j
      ≤ (∑ S, π S) * incl π i - incl π i * incl π i := by
  have e : ∀ K : Finset ι, (∑ S, π S) * (∑ j ∈ K, incl₂ π i j) - incl π i * ∑ j ∈ K, incl π j
      = ∑ j ∈ K, ((∑ S, π S) * incl₂ π i j - incl π i * incl π j) := by
    intro K; rw [sum_sub_distrib, mul_sum, mul_sum]
  have hneg : ∀ j, j ≠ i → (∑ S, π S) * incl₂ π i j - incl π i * incl π j ≤ 0 := by
    intro j hj
    have := h.pair (fun _ => 1) (fun _ => one_pos) i j hj.symm
    simp only [wsum_one, mul_one, mul_ite, mul_zero] at this
    exact sub_nonpos.2 this
  have hdiag : incl₂ π i i = incl π i := by simp [incl₂, incl]
  constructor
  · have hall : 0 ≤ (∑ S, π S) * (∑ j ∈ univ, incl₂ π i j) - incl π i * ∑ j ∈ univ, incl π j := by
      have h1 := h.size (fun _ => 1) (fun _ => one_pos) i
      simp only [wsum_one, mul_one, mul_ite, mul_zero] at h1
      have e1 : ∑ S, π S * (#S : ℝ) = ∑ j ∈ univ, incl π j := by simpa using sum_count_one π univ
      have e2 : (∑ S, if i ∈ S then π S * (#S : ℝ) else 0) = ∑ j ∈ univ, incl₂ π i j := by
        have := sum_count π univ fun S => if i ∈ S then 1 else 0
        simp only [inter_univ, mul_ite, mul_one, mul_zero] at this
        rw [this]
        refine sum_congr rfl fun j _ => sum_congr rfl fun S _ => ?_
        by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2]
      rw [e1, e2] at h1
      exact sub_nonneg.2 h1
    rw [e] at hall ⊢
    refine hall.trans (sum_le_sum_of_subset_of_nonpos (subset_univ J) fun j _ hj => hneg j ?_)
    rintro rfl; exact hj hi
  · rw [e, ← add_sum_erase J _ hi, hdiag]
    have := sum_nonpos fun j (hj : j ∈ J.erase i) => hneg j (ne_of_mem_erase hj)
    linarith

/-- One step of the induction: if the covariance is negative, the covariance of `g` with each coordinate of `J` is not larger. -/
private lemma count_cov_step {π : Finset ι → ℝ} (h : StrongNegDep π) {J : Finset ι} {i : ι} (hi : i ∈ J)
    (ih : ∀ {ρ : Finset ι → ℝ}, StrongNegDep ρ → ∀ {f : Finset ι → ℝ}, Monotone f →
      (∀ S, f S = f (S ∩ J.erase i)) →
      (∑ S, ρ S * (#(S ∩ J.erase i) : ℝ)) * (∑ S, ρ S * f S)
        ≤ (∑ S, ρ S) * ∑ S, ρ S * ((#(S ∩ J.erase i) : ℝ) * f S))
    {g : Finset ι → ℝ} (hg : Monotone g) (hgJ : ∀ S, g S = g (S ∩ J))
    (hD : (∑ S, π S) * (∑ S, π S * ((#(S ∩ J) : ℝ) * g S)) - (∑ S, π S * (#(S ∩ J) : ℝ)) * (∑ S, π S * g S) < 0) :
    (∑ S, π S) * (∑ S, if i ∈ S then π S * g S else 0) - incl π i * (∑ S, π S * g S)
      ≤ (∑ S, π S) * (∑ S, π S * ((#(S ∩ J) : ℝ) * g S)) - (∑ S, π S * (#(S ∩ J) : ℝ)) * (∑ S, π S * g S) := by
  obtain ⟨hO, hI⟩ := strongNegDep_cond h i
  -- the values of the count and of `g` in the two groups
  have hcI : ∀ S, i ∈ S → (#(S ∩ J) : ℝ) = #(S ∩ J.erase i) + 1 := by
    intro S hS
    rw [inter_erase]
    exact_mod_cast (card_erase_add_one (mem_inter.2 ⟨hS, hi⟩)).symm
  have hcO : ∀ S, i ∉ S → S ∩ J.erase i = S ∩ J := by
    intro S hS
    rw [inter_erase, erase_eq_of_notMem fun hc => hS (mem_inter.1 hc).1]
  have i1 := ih hI (f := fun S => g (insert i S)) (fun S T hST => hg (insert_subset_insert i hST)) (by
    intro S
    rw [hgJ (insert i S)]
    congr 1
    ext l
    by_cases hl : l = i
    · subst hl; simp [hi]
    · simp [hl])
  have i0 := ih hO (f := fun S => g (S.erase i)) (fun S T hST => hg (erase_subset_erase i hST)) (by
    intro S
    rw [hgJ (S.erase i)]
    congr 1
    ext l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl])
  have eZ : ∑ S, π S = ∑ S, condIn π i S + ∑ S, condOut π i S := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i ∈ S <;> simp [condIn, condOut, hS]
  have eN : ∑ S, π S * (#(S ∩ J) : ℝ) = ∑ S, condIn π i S * (#(S ∩ J.erase i) : ℝ) + ∑ S, condIn π i S
      + ∑ S, condOut π i S * (#(S ∩ J.erase i) : ℝ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i ∈ S
    · simp only [condIn, condOut, hS, ite_true, hcI S hS]; ring
    · simp only [condIn, condOut, hS, ite_false, hcO S hS]; ring
  have eG : ∑ S, π S * g S = ∑ S, condIn π i S * g (insert i S) + ∑ S, condOut π i S * g (S.erase i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i ∈ S
    · simp [condIn, condOut, hS]
    · simp [condIn, condOut, hS]
  have eNG : ∑ S, π S * ((#(S ∩ J) : ℝ) * g S)
      = ∑ S, condIn π i S * ((#(S ∩ J.erase i) : ℝ) * g (insert i S)) + ∑ S, condIn π i S * g (insert i S)
        + ∑ S, condOut π i S * ((#(S ∩ J.erase i) : ℝ) * g (S.erase i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i ∈ S
    · simp only [condIn, condOut, hS, ite_true, hcI S hS, insert_eq_of_mem hS]; ring
    · simp only [condIn, condOut, hS, ite_false, hcO S hS, erase_eq_of_notMem hS]; ring
  have eiG : (∑ S, if i ∈ S then π S * g S else 0) = ∑ S, condIn π i S * g (insert i S) := by
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : i ∈ S <;> simp [condIn, hS]
  have eI : incl π i = ∑ S, condIn π i S := rfl
  have eiN : ∑ j ∈ J, incl₂ π i j = ∑ S, condIn π i S * (#(S ∩ J.erase i) : ℝ) + ∑ S, condIn π i S := by
    have := sum_count π J fun S => if i ∈ S then 1 else 0
    calc _ = ∑ S, π S * ((#(S ∩ J) : ℝ) * if i ∈ S then 1 else 0) := by
          rw [this]
          refine sum_congr rfl fun j _ => sum_congr rfl fun S _ => ?_
          by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2]
      _ = _ := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun S _ => ?_
          by_cases hS : i ∈ S
          · simp only [condIn, hS, ite_true, hcI S hS]; ring
          · simp [condIn, hS]
  obtain ⟨p0, p1⟩ := count_incl_bounds h hi
  rw [← sum_count_one, eiN, eN, eI, eZ] at p0 p1
  rw [eZ, eN, eG, eNG] at hD ⊢
  rw [eiG, eI]
  have zI : ∑ S, condIn π i S = 0 → ∀ A : Finset ι → ℝ, ∑ S, condIn π i S * A S = 0 := sum_mul_eq_zero hI.nonneg
  have zO : ∑ S, condOut π i S = 0 → ∀ A : Finset ι → ℝ, ∑ S, condOut π i S * A S = 0 := sum_mul_eq_zero hO.nonneg
  have nI : 0 ≤ ∑ S, condIn π i S := sum_nonneg fun S _ => hI.nonneg S
  have nO : 0 ≤ ∑ S, condOut π i S := sum_nonneg fun S _ => hO.nonneg S
  rcases nI.eq_or_lt with z1 | z1
  · exfalso
    simp only [zI z1.symm, ← z1] at hD
    linarith
  rcases nO.eq_or_lt with z0 | z0
  · exfalso
    simp only [zO z0.symm, ← z0] at hD
    linarith
  exact total_cov z1 z0 i1 i0 (by linarith) (by linarith) hD

/-- **The size in a part of the coordinates.** The covariance (multiplied by the square of the total mass) of the size of `S ∩ J` with each
monotone function of `S ∩ J` is at least zero. This is also true if the total mass is zero. -/
theorem StrongNegDep.count_cov {π : Finset ι → ℝ} (h : StrongNegDep π) (J : Finset ι) {g : Finset ι → ℝ} (hg : Monotone g)
    (hgJ : ∀ S, g S = g (S ∩ J)) :
    (∑ S, π S * (#(S ∩ J) : ℝ)) * (∑ S, π S * g S) ≤ (∑ S, π S) * ∑ S, π S * ((#(S ∩ J) : ℝ) * g S) := by
  induction J using Finset.strongInduction generalizing π g with
  | H J ih =>
    by_contra hc
    have hD := sub_neg.2 (not_le.1 hc)
    have h1 := fun i (hi : i ∈ J) => count_cov_step h hi
      (fun hρ _ hf hfJ => ih (J.erase i) (erase_ssubset hi) hρ hf hfJ) hg hgJ hD
    -- the covariance is the sum of the covariances with the coordinates
    have h2 : (∑ S, π S) * (∑ S, π S * ((#(S ∩ J) : ℝ) * g S)) - (∑ S, π S * (#(S ∩ J) : ℝ)) * (∑ S, π S * g S)
        = ∑ i ∈ J, ((∑ S, π S) * (∑ S, if i ∈ S then π S * g S else 0) - incl π i * (∑ S, π S * g S)) := by
      rw [sum_count, sum_count_one, sum_sub_distrib, mul_sum, sum_mul]
    have h3 := sum_le_sum h1
    rw [← h2, sum_const, nsmul_eq_mul] at h3
    rcases Nat.lt_trichotomy #J 1 with h0 | h0 | h0
    · have : J = ∅ := by rw [← card_eq_zero]; omega
      subst this
      simp at hD
    · -- one coordinate
      obtain ⟨i, rfl⟩ := card_eq_one.1 h0
      rw [h2, sum_singleton] at hD
      have e1 : (∑ S, if i ∈ S then π S * g S else 0) = (∑ S, condIn π i S) * g {i} := by
        rw [sum_mul]
        refine sum_congr rfl fun S _ => ?_
        by_cases hS : i ∈ S
        · rw [hgJ S, inter_singleton_of_mem hS]; simp [condIn, hS]
        · simp [condIn, hS]
      have e2 : ∑ S, π S * g S = (∑ S, condIn π i S) * g {i} + (∑ S, condOut π i S) * g ∅ := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        by_cases hS : i ∈ S
        · rw [hgJ S, inter_singleton_of_mem hS]; simp [condIn, condOut, hS]
        · rw [hgJ S, inter_singleton_of_notMem hS]; simp [condIn, condOut, hS]
      have eZ : ∑ S, π S = ∑ S, condIn π i S + ∑ S, condOut π i S := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        by_cases hS : i ∈ S <;> simp [condIn, condOut, hS]
      have eI : incl π i = ∑ S, condIn π i S := rfl
      obtain ⟨hO, hI⟩ := strongNegDep_cond h i
      have nI : 0 ≤ ∑ S, condIn π i S := sum_nonneg fun S _ => hI.nonneg S
      have nO : 0 ≤ ∑ S, condOut π i S := sum_nonneg fun S _ => hO.nonneg S
      rw [e1, e2, eZ, eI] at hD
      have := mul_nonneg (mul_nonneg nI nO) (sub_nonneg.2 (hg (empty_subset {i})))
      linarith
    · have : (2 : ℝ) ≤ #J := by exact_mod_cast h0
      nlinarith

/-- **The choice of one coordinate.** A monotone function of `S ∩ J` has a covariance that is at least zero with one coordinate of `J`. -/
theorem StrongNegDep.exists_incl_mul_le {π : Finset ι → ℝ} (h : StrongNegDep π) (hs : IsSampler π) {J : Finset ι} (hJ : J.Nonempty)
    {g : Finset ι → ℝ} (hg : Monotone g) (hgJ : ∀ S, g S = g (S ∩ J)) :
    ∃ i ∈ J, incl π i * ∑ S, π S * g S ≤ ∑ S, if i ∈ S then π S * g S else 0 := by
  by_contra hc
  push Not at hc
  have h1 := sum_lt_sum_of_nonempty hJ hc
  have h2 := h.count_cov J hg hgJ
  rw [hs.2, one_mul, sum_count, sum_count_one, sum_mul] at h2
  exact absurd h1 (not_lt.2 h2)

/-! ### Uniform sampling -/

omit [Fintype ι] in
private lemma sum_powersetCard_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (r : ℕ) (F : Finset ι → ℝ) :
    ∑ S ∈ powersetCard (r + 1) (insert a s), F S
      = ∑ S ∈ powersetCard (r + 1) s, F S + ∑ S ∈ powersetCard r s, F (insert a S) := by
  rw [powersetCard_succ_insert ha, sum_union, sum_image]
  · intro S hS S' hS' h
    have h1 : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
    have h2 : a ∉ S' := fun h => ha ((mem_powersetCard.1 hS').1 h)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨S', -, rfl⟩ := mem_image.1 hS'
    exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self a S'))

/-- The elementary symmetric sum of degree `r` over the index set `s`. -/
private noncomputable def symSum (w : ι → ℝ) (s : Finset ι) (r : ℕ) : ℝ := ∑ S ∈ powersetCard r s, ∏ l ∈ S, w l

omit [Fintype ι] in
private lemma symSum_insert (w : ι → ℝ) {a : ι} {s : Finset ι} (ha : a ∉ s) (r : ℕ) :
    symSum w (insert a s) (r + 1) = symSum w s (r + 1) + w a * symSum w s r := by
  unfold symSum
  rw [sum_powersetCard_insert ha, mul_sum]
  congr 1
  exact sum_congr rfl fun S hS => prod_insert fun h => ha ((mem_powersetCard.1 hS).1 h)

omit [Fintype ι] [DecidableEq ι] in
private lemma symSum_zero (w : ι → ℝ) (s : Finset ι) : symSum w s 0 = 1 := by simp [symSum]

omit [Fintype ι] [DecidableEq ι] in
private lemma symSum_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : Finset ι) (r : ℕ) : 0 ≤ symSum w s r :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => (hw l).le

omit [Fintype ι] in
/-- The elementary symmetric sums of positive numbers are log-concave. -/
private lemma symSum_logConcave {w : ι → ℝ} (hw : ∀ i, 0 < w i) (s : Finset ι) :
    ∀ a b, a ≤ b → symSum w s a * symSum w s (b + 2) ≤ symSum w s (a + 1) * symSum w s (b + 1) := by
  induction s using Finset.induction_on with
  | empty =>
    intro a b _
    have : symSum w ∅ (b + 2) = 0 := by
      rw [symSum, powersetCard_eq_empty.2 (by simp), sum_empty]
    rw [this, mul_zero]
    exact mul_nonneg (symSum_nonneg hw _ _) (symSum_nonneg hw _ _)
  | insert x s hx ih =>
    intro a b hab
    have hn := symSum_nonneg hw s
    have hwx := (hw x).le
    have h1 := ih a b hab
    cases a with
    | zero =>
      rw [symSum_insert w hx, symSum_insert w hx, symSum_insert w hx, symSum_zero, symSum_zero]
      rw [symSum_zero] at h1
      nlinarith [mul_nonneg hwx (mul_nonneg (hn 1) (hn b)), mul_nonneg (mul_nonneg hwx hwx) (hn b)]
    | succ a =>
      obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have hab' : a ≤ b := by omega
      rw [symSum_insert w hx, symSum_insert w hx, symSum_insert w hx, symSum_insert w hx]
      -- the coefficient of `w x ^ 2`
      have h2 := ih a b hab'
      -- the coefficient of `w x`
      have h3 : symSum w s a * symSum w s (b + 1 + 2) ≤ symSum w s (a + 1 + 1) * symSum w s (b + 1) := by
        refine (ih a (b + 1) (by omega)).trans ?_
        rcases hab'.eq_or_lt with rfl | hlt
        · rw [mul_comm]
        · exact ih (a + 1) b hlt
      have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hwx hwx)
      have h3' := mul_le_mul_of_nonneg_left h3 hwx
      linarith

omit [DecidableEq ι] in
private lemma wsum_uniform (k : ℕ) (w : ι → ℝ) (A : Finset ι → ℝ) :
    wsum (uniformSampler ι k) w A
      = ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k univ, (∏ l ∈ S, w l) * A S := by
  rw [← sum_uniformSampler_mul]
  exact sum_congr rfl fun S _ => mul_assoc _ _ _

omit [Fintype ι] in
/-- A sum over the sets with `m + 2` elements, for a function that depends only on the coordinates `i` and `j`. -/
private lemma sum_two_coord (w : ι → ℝ) {i j : ι} {s : Finset ι} (hj : j ∉ s) (hi : i ∉ insert j s) (m : ℕ)
    {A : Finset ι → ℝ} {α β γ δ : ℝ} (h0 : ∀ S ⊆ s, A S = α) (h1 : ∀ S ⊆ s, A (insert j S) = β)
    (h2 : ∀ S ⊆ s, A (insert i S) = γ) (h3 : ∀ S ⊆ s, A (insert i (insert j S)) = δ) :
    ∑ S ∈ powersetCard (m + 2) (insert i (insert j s)), (∏ l ∈ S, w l) * A S
      = α * symSum w s (m + 2) + w j * β * symSum w s (m + 1) + w i * γ * symSum w s (m + 1)
        + w i * w j * δ * symSum w s m := by
  have hj' : ∀ S ⊆ s, j ∉ S := fun S hS h => hj (hS h)
  have hi' : ∀ S ⊆ s, i ∉ insert j S := fun S hS h => hi (insert_subset_insert j hS h)
  have hi'' : ∀ S ⊆ s, i ∉ S := fun S hS h => hi' S hS (mem_insert_of_mem h)
  rw [sum_powersetCard_insert hi, sum_powersetCard_insert hj, sum_powersetCard_insert hj]
  unfold symSum
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← add_assoc]
  refine congr_arg₂ _ (congr_arg₂ _ (congr_arg₂ _ ?_ ?_) ?_) ?_ <;> refine sum_congr rfl fun S hS => ?_
  all_goals have hS := (mem_powersetCard.1 hS).1
  · rw [h0 S hS]; ring
  · rw [h1 S hS, prod_insert (hj' S hS)]; ring
  · rw [h2 S hS, prod_insert (hi'' S hS)]; ring
  · rw [h3 S hS, prod_insert (hi' S hS), prod_insert (hj' S hS)]; ring

/-- Uniform sampling of `k` elements. It is a probability law if `k ≤ Fintype.card ι`. For larger `k` all weights are zero. -/
theorem strongNegDep_uniform (k : ℕ) : StrongNegDep (uniformSampler ι k) := by
  have h0 : ∀ S, 0 ≤ uniformSampler ι k S := by
    intro S; unfold uniformSampler; split_ifs <;> positivity
  have hn : ∀ w : ι → ℝ, (∀ i, 0 < w i) → ∀ A : Finset ι → ℝ, (∀ S, 0 ≤ A S) →
      0 ≤ wsum (uniformSampler ι k) w A :=
    fun w hw A hA => sum_nonneg fun S _ => mul_nonneg (mul_nonneg (h0 S) (prod_nonneg fun l _ => (hw l).le)) (hA S)
  refine ⟨h0, fun w hw i j hij => ?_, fun w hw i => ?_⟩
  · have hite : ∀ l : ι, ∀ S : Finset ι, (0 : ℝ) ≤ if l ∈ S then 1 else 0 := by
      intro l S; split_ifs <;> norm_num
    rcases lt_or_ge k 2 with hk | hk
    · -- no set has two elements
      have : wsum (uniformSampler ι k) w (fun S => if i ∈ S ∧ j ∈ S then 1 else 0) = 0 := by
        refine sum_eq_zero fun S _ => ?_
        by_cases hS : i ∈ S ∧ j ∈ S
        · have h2 : 2 ≤ #S := by
            rw [← card_pair hij]
            exact card_le_card (insert_subset hS.1 (singleton_subset_iff.2 hS.2))
          have : #S ≠ k := by omega
          simp [uniformSampler, this]
        · simp [hS]
      rw [this, mul_zero]
      exact mul_nonneg (hn w hw _ (hite i)) (hn w hw _ (hite j))
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      set s : Finset ι := (univ.erase i).erase j with hs
      have hj : j ∉ s := notMem_erase j _
      have hi : i ∉ insert j s := by simp [hs, hij]
      have hu : (univ : Finset ι) = insert i (insert j s) := by
        ext l
        by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp [hs, h1, h2]
      have hj' : ∀ S ⊆ s, j ∉ S := fun S hS h => hj (hS h)
      have hi' : ∀ S ⊆ s, i ∉ S := fun S hS h => hi (mem_insert_of_mem (hS h))
      simp only [wsum_uniform]
      rw [hu, sum_two_coord w hj hi m (α := 1) (β := 1) (γ := 1) (δ := 1) (by simp) (by simp) (by simp) (by simp),
        sum_two_coord w hj hi m (α := 0) (β := 0) (γ := 0) (δ := 1) (fun S hS => by simp [hj' S hS])
          (fun S hS => by simp [hi' S hS, hij]) (fun S hS => by simp [hj' S hS, hij.symm]) (by simp),
        sum_two_coord w hj hi m (α := 0) (β := 0) (γ := 1) (δ := 1) (fun S hS => by simp [hi' S hS])
          (fun S hS => by simp [hi' S hS, hij]) (by simp) (by simp),
        sum_two_coord w hj hi m (α := 0) (β := 1) (γ := 0) (δ := 1) (fun S hS => by simp [hj' S hS])
          (by simp) (fun S hS => by simp [hj' S hS, hij.symm]) (by simp)]
      set c : ℝ := ((Fintype.card ι).choose (m + 2) : ℝ)⁻¹
      have key := mul_le_mul_of_nonneg_left (symSum_logConcave hw s m m le_rfl)
        (mul_nonneg (mul_self_nonneg c) (mul_nonneg (hw i).le (hw j).le))
      linarith
  · -- the size is constant on the support
    have e1 : wsum (uniformSampler ι k) w (fun S => (#S : ℝ)) = k * wsum (uniformSampler ι k) w fun _ => 1 := by
      unfold wsum
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S = k
      · simp only [hS]; ring
      · simp [uniformSampler, hS]
    have e2 : wsum (uniformSampler ι k) w (fun S => if i ∈ S then (#S : ℝ) else 0)
        = k * wsum (uniformSampler ι k) w fun S => if i ∈ S then 1 else 0 := by
      unfold wsum
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S = k
      · simp only [hS]; split_ifs <;> ring
      · simp [uniformSampler, hS]
    rw [e1, e2]
    exact le_of_eq (by ring)

/-- For uniform sampling of `k` elements, each probability is `k / T`. -/
theorem incl_uniform [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) (i : ι) :
    incl (uniformSampler ι k) i = (k : ℝ) / Fintype.card ι := by
  have e : incl (uniformSampler ι k) i = ∑ S, uniformSampler ι k S * if i ∈ S then 1 else 0 := by simp [incl]
  rw [e, sum_uniformSampler_mul]
  have hT : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < (Fintype.card ι).choose k := by exact_mod_cast Nat.choose_pos hk
  cases k with
  | zero => simp
  | succ m =>
    have hi : i ∉ univ.erase i := notMem_erase i _
    -- the number of sets that contain `i`
    have h1 : (∑ S ∈ powersetCard (m + 1) (univ : Finset ι), if i ∈ S then (1 : ℝ) else 0)
        = (Fintype.card ι - 1).choose m := by
      rw [← insert_erase (mem_univ i), sum_powersetCard_insert hi]
      rw [sum_eq_zero fun S hS => ite_eq_right fun h => hi ((mem_powersetCard.1 hS).1 h)]
      simp [card_erase_of_mem]
    have h2 : (Fintype.card ι : ℝ) * (Fintype.card ι - 1).choose m = (Fintype.card ι).choose (m + 1) * (m + 1) := by
      obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
      rw [hn]
      exact_mod_cast Nat.add_one_mul_choose_eq n m
    rw [h1, inv_mul_eq_div, div_eq_div_iff hC.ne' hT.ne']
    push_cast
    linarith


theorem incl_mem_Icc {π : Finset ι → ℝ} (hs : IsSampler π) (i : ι) : incl π i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact sum_nonneg fun S _ => by split_ifs; exacts [hs.1 S, le_rfl]
  · rw [← hs.2]
    exact sum_le_sum fun S _ => by split_ifs; exacts [le_rfl, hs.1 S]

end DPLean
