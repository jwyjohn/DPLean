import DPLean.Shuffle.SignedLiftMoment

/-!
# A signed lift with three steps

For fixed `e > 1`, this lift has a smaller error than the lift of `SignedLift.lean` for all sufficiently large
`m`. The indices `i`, `j`, `k` are three different
users, all different from `i₀`. For a symmetric test function, the three terms

`g i (z i)`, `g i (z i) * U i j (z j)`, `g i (z i) * U i j (z j) * U j k (z k) * ρ k (z i₀) / q (z i₀)`

with `U i j = (ρ i - q) / ρ j` give the signed difference of the two laws after the mean over all ordered
triples, if `∑ i ∈ others i₀, g i z * ρ i z = m * (r z - s z)` for each `z`. The term of order `m⁻²` in the second
moment no longer has the factor `e`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

open private slotInt BddMeas prod_update_slot BddMeas.update integrable_slotInt slotInt_update_add
  slotInt_update_mul slotInt_update_sum slotInt_perm integral_pi_densLaw slotLaws_eq
  IsRatioDensity.bddMeas BddMeas.mul BddMeas.sub main_mul_prod from DPLean.Shuffle.SignedLift

namespace DPLean

variable {Z : Type*} [MeasurableSpace Z] {m : ℕ}

/-- The other users. -/
def others (i₀ : Fin (m + 1)) : Finset (Fin (m + 1)) := univ.erase i₀

/-- The score of the lift with three steps, for `m ≥ 3` and strictly positive densities. -/
noncomputable def chainScore (ρ g : Fin (m + 1) → Z → ℝ) (q : Z → ℝ) (i₀ : Fin (m + 1))
    (z : Fin (m + 1) → Z) : ℝ :=
  (∑ i ∈ others i₀, g i (z i)) / m
    + (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i,
        g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j))) / (m * (m - 1))
    + (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i, ∑ k ∈ ((others i₀).erase i).erase j,
        g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * ((ρ j (z k) - q (z k)) / ρ k (z k))
          * (ρ k (z i₀) / q (z i₀))) / (m * (m - 1) * (m - 2))

variable {Q : Measure Z} [IsProbabilityMeasure Q] {ρ g : Fin (m + 1) → Z → ℝ} {q r s : Z → ℝ}
  {e γ C : ℝ} {i₀ : Fin (m + 1)}

omit [MeasurableSpace Z] in
/-- The factor `u / f j` changes the function of slot `j` to `u`. -/
private lemma ratio_mul_prod (f : Fin (m + 1) → Z → ℝ) (j : Fin (m + 1)) (u : Z → ℝ)
    (z : Fin (m + 1) → Z) (h : f j (z j) ≠ 0) :
    u (z j) / f j (z j) * ∏ k, f k (z k) = ∏ k, Function.update f j u k (z k) := by
  rw [prod_update_slot, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
  field_simp

omit [MeasurableSpace Z] in
/-- The slots of the term with two factors. -/
private lemma two_mul_prod {ρ : Fin (m + 1) → Z → ℝ} (g : Fin (m + 1) → Z → ℝ) {q : Z → ℝ}
    (hρ : ∀ i x, ρ i x ≠ 0) {i₀ i j : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀) (hji : j ≠ i)
    (z : Fin (m + 1) → Z) :
    g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * ∏ k, Function.update ρ i₀ q k (z k)
      = ∏ k, Function.update (Function.update (Function.update ρ i fun x => g i x * ρ i x) j
          fun x => ρ i x - q x) i₀ q k (z k) := by
  have hv : Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀ q j = ρ j := by
    rw [Function.update_of_ne hj, Function.update_of_ne hji]
  have h := ratio_mul_prod (Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀ q) j
    (fun x => ρ i x - q x) z (by rw [hv]; exact hρ j _)
  rw [hv, ← main_mul_prod ρ g q hi z] at h
  rw [Function.update_comm hj, ← h]
  ring

omit [MeasurableSpace Z] in
/-- The slots of the term with three factors. -/
private lemma three_mul_prod {ρ : Fin (m + 1) → Z → ℝ} (g : Fin (m + 1) → Z → ℝ) {q : Z → ℝ}
    (hρ : ∀ i x, ρ i x ≠ 0) (hq : ∀ x, q x ≠ 0) {i₀ i j k : Fin (m + 1)} (hi : i ≠ i₀)
    (hj : j ≠ i₀) (hji : j ≠ i) (hk : k ≠ i₀) (hki : k ≠ i) (hkj : k ≠ j)
    (z : Fin (m + 1) → Z) :
    g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * ((ρ j (z k) - q (z k)) / ρ k (z k))
        * (ρ k (z i₀) / q (z i₀)) * ∏ l, Function.update ρ i₀ q l (z l)
      = ∏ l, Function.update (Function.update (Function.update (Function.update ρ i
          fun x => g i x * ρ i x) j fun x => ρ i x - q x) k fun x => ρ j x - q x) i₀ (ρ k)
          l (z l) := by
  have h2 := two_mul_prod g (q := q) hρ hi hj hji z
  set G := Function.update (Function.update ρ i fun x => g i x * ρ i x) j fun x => ρ i x - q x
    with hG
  have hv : Function.update G i₀ q k = ρ k := by
    rw [Function.update_of_ne hk, hG, Function.update_of_ne hkj, Function.update_of_ne hki]
  have h3 := ratio_mul_prod (Function.update G i₀ q) k (fun x => ρ j x - q x) z
    (by rw [hv]; exact hρ k _)
  have h4 := ratio_mul_prod (Function.update (Function.update G k fun x => ρ j x - q x) i₀ q) i₀
    (ρ k) z (by rw [Function.update_self]; exact hq _)
  rw [Function.update_self, Function.update_idem] at h4
  rw [hv, ← h2, ← Function.update_comm hk] at h3
  rw [← h4, ← h3]
  ring

/-- The exchange of the slots `j` and `i₀`. -/
private lemma slotInt_swap {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z)
    {G : Fin (m + 1) → Z → ℝ} (hG : ∀ k, BddMeas (G k)) {u v : Z → ℝ} (hu : BddMeas u)
    {i₀ j : Fin (m + 1)} (hj : j ≠ i₀) (hv : G j = v) :
    slotInt Q ψ (Function.update (Function.update G j u) i₀ v)
      = slotInt Q ψ (Function.update G i₀ u) := by
  rw [← slotInt_perm hψ hsymm (fun k => (BddMeas.update hG hu i₀ k).1) (Equiv.swap j i₀)]
  congr 1
  funext k
  rcases eq_or_ne k i₀ with rfl | hk
  · rw [Function.update_self, Equiv.swap_apply_right, Function.update_of_ne hj, hv]
  rw [Function.update_of_ne hk]
  rcases eq_or_ne k j with rfl | hkj
  · rw [Function.update_self, Equiv.swap_apply_left, Function.update_self]
  · rw [Function.update_of_ne hkj, Equiv.swap_apply_of_ne_of_ne hkj hk, Function.update_of_ne hk]

/-- The identity for three different users `i`, `j`, `k`, all different from `i₀`. -/
private lemma triple_identity (hρ : ∀ i, BddMeas (ρ i)) (hq : BddMeas q) (hg : ∀ i, BddMeas (g i))
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z)
    {i j k : Fin (m + 1)} (hi : i ≠ i₀) (hj : j ≠ i₀) (hji : j ≠ i) (hk : k ≠ i₀) (hki : k ≠ i)
    (hkj : k ≠ j) :
    slotInt Q ψ (Function.update (Function.update ρ i fun x => g i x * ρ i x) i₀ q)
      + slotInt Q ψ (Function.update (Function.update (Function.update ρ i
          fun x => g i x * ρ i x) j fun x => ρ i x - q x) i₀ q)
      + slotInt Q ψ (Function.update (Function.update (Function.update (Function.update ρ i
          fun x => g i x * ρ i x) j fun x => ρ i x - q x) k fun x => ρ j x - q x) i₀ (ρ k))
      = slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x) := by
  have hgρ : BddMeas fun x => g i x * ρ i x := BddMeas.mul (hg i) (hρ i)
  have hdi : BddMeas fun x => ρ i x - q x := BddMeas.sub (hρ i) hq
  have hdj : BddMeas fun x => ρ j x - q x := BddMeas.sub (hρ j) hq
  have hF := BddMeas.update hρ hgρ i
  have hG := BddMeas.update hF hdi j
  -- Exchange `k` and `i₀`, then add the term with two factors.
  rw [slotInt_swap hψ hsymm hG hdj hk
      (by rw [Function.update_of_ne hkj, Function.update_of_ne hki]), add_assoc,
    slotInt_update_add hψ hψC hG i₀ hq hdj (w := ρ j) fun x => by ring,
    -- Exchange `j` and `i₀`, then add the main term.
    slotInt_swap hψ hsymm hF hdi hj (Function.update_of_ne hji _ _),
    slotInt_update_add hψ hψC hF i₀ hq hdi (w := ρ i) fun x => by ring,
    -- Exchange `i` and `i₀`.
    slotInt_swap hψ hsymm hρ hgρ hi rfl]

/-- **The lift identity.** -/
theorem integral_symm_mul_chainScore (hm : 3 ≤ m) (hγ : 0 < γ)
    (hρ : ∀ i, IsRatioDensity Q (ρ i) e γ) (hq : IsRatioDensity Q q e γ)
    (hr : IsRatioDensity Q r e γ) (hs : IsRatioDensity Q s e γ)
    (hg : ∀ i, Measurable (g i)) (hgC : ∀ i z, |g i z| ≤ C)
    (hsum : ∀ z, ∑ i ∈ univ.erase i₀, g i z * ρ i z = m * (r z - s z))
    {ψ : (Fin (m + 1) → Z) → ℝ} (hψ : Measurable ψ) (hψC : ∀ z, |ψ z| ≤ C)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (m + 1))) z, ψ (fun i => z (σ i)) = ψ z) :
    ∫ z, ψ z * chainScore ρ g q i₀ z ∂(Measure.pi (slotLaws Q ρ i₀ q))
      = (∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ r)))
        - ∫ z, ψ z ∂(Measure.pi (slotLaws Q ρ i₀ s)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
  have hρb : ∀ k, BddMeas (ρ k) := fun k => IsRatioDensity.bddMeas (hρ k) hγ
  have hqb : BddMeas q := IsRatioDensity.bddMeas hq hγ
  have hrb : BddMeas r := IsRatioDensity.bddMeas hr hγ
  have hsb : BddMeas s := IsRatioDensity.bddMeas hs hγ
  have hgb : ∀ k, BddMeas (g k) := fun k => ⟨hg k, C, hgC k⟩
  have hρ0 : ∀ k x, ρ k x ≠ 0 := fun k x => (hγ.trans_le ((hρ k).lower x)).ne'
  have hq0 : ∀ x, q x ≠ 0 := fun x => (hγ.trans_le (hq.lower x)).ne'
  -- All laws are densities with respect to the common product law.
  have hlaw : ∀ {f : Z → ℝ}, IsRatioDensity Q f e γ → ∀ G : (Fin (m + 1) → Z) → ℝ,
      ∫ z, G z ∂(Measure.pi (slotLaws Q ρ i₀ f))
        = ∫ z, G z * ∏ k, Function.update ρ i₀ f k (z k) ∂(Measure.pi fun _ => Q) :=
    fun {f} hf G => by
      rw [slotLaws_eq]
      refine integral_pi_densLaw
        (BddMeas.update hρb (IsRatioDensity.bddMeas hf hγ) i₀) (fun k z => ?_) G
      rcases eq_or_ne k i₀ with rfl | hk
      · rw [Function.update_self]; exact hγ.le.trans (hf.lower z)
      · rw [Function.update_of_ne hk]; exact hγ.le.trans ((hρ k).lower z)
  rw [hlaw hq, hlaw hr, hlaw hs]
  change _ = slotInt Q ψ (Function.update ρ i₀ r) - slotInt Q ψ (Function.update ρ i₀ s)
  -- The slots of the three terms.
  set F : Fin (m + 1) → Fin (m + 1) → Z → ℝ := fun i =>
    Function.update ρ i fun x => g i x * ρ i x with hF
  set G : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Z → ℝ := fun i j =>
    Function.update (F i) j fun x => ρ i x - q x with hG
  set H : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Z → ℝ := fun i j k =>
    Function.update (G i j) k fun x => ρ j x - q x with hH
  have hFb : ∀ i k, BddMeas (F i k) := fun i =>
    BddMeas.update hρb (BddMeas.mul (hgb i) (hρb i)) i
  have hGb : ∀ i j k, BddMeas (G i j k) := fun i j =>
    BddMeas.update (hFb i) (BddMeas.sub (hρb i) hqb) j
  have hHb : ∀ i j k l, BddMeas (H i j k l) := fun i j k =>
    BddMeas.update (hGb i j) (BddMeas.sub (hρb j) hqb) k
  have hIA := fun i => integrable_slotInt (Q := Q) hψ hψC (BddMeas.update (hFb i) hqb i₀)
  have hIB := fun i j => integrable_slotInt (Q := Q) hψ hψC (BddMeas.update (hGb i j) hqb i₀)
  have hID := fun i j k =>
    integrable_slotInt (Q := Q) hψ hψC (BddMeas.update (hHb i j k) (hρb k) i₀)
  -- The integral of the score is a sum of the integrals of its terms.
  have hexp : ∫ z, ψ z * chainScore ρ g q i₀ z * ∏ k, Function.update ρ i₀ q k (z k)
      ∂(Measure.pi fun _ => Q)
      = (∑ i ∈ others i₀, slotInt Q ψ (Function.update (F i) i₀ q)) / m
        + (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i,
            slotInt Q ψ (Function.update (G i j) i₀ q)) / (m * (m - 1))
        + (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i, ∑ k ∈ ((others i₀).erase i).erase j,
            slotInt Q ψ (Function.update (H i j k) i₀ (ρ k))) / (m * (m - 1) * (m - 2)) := by
    have hJB := fun i => integrable_finsetSum ((others i₀).erase i) fun j _ => hIB i j
    have hJD := fun i j =>
      integrable_finsetSum (((others i₀).erase i).erase j) fun k _ => hID i j k
    have hKD := fun i => integrable_finsetSum ((others i₀).erase i) fun j _ => hJD i j
    have hLA := (integrable_finsetSum (others i₀) fun i _ => hIA i).div_const (m : ℝ)
    have hLB := (integrable_finsetSum (others i₀) fun i _ => hJB i).div_const ((m : ℝ) * (m - 1))
    have hLD := (integrable_finsetSum (others i₀) fun i _ => hKD i).div_const
      ((m : ℝ) * (m - 1) * (m - 2))
    have hLAB := hLA.add hLB
    simp only [Pi.add_def] at hLAB
    simp only [slotInt]
    simp only [← integral_finsetSum _ fun k _ => hID _ _ k]
    simp only [← integral_finsetSum _ fun j _ => hJD _ j]
    simp only [← integral_finsetSum _ fun j _ => hIB _ j]
    rw [← integral_finsetSum _ fun i _ => hIA i, ← integral_finsetSum _ fun i _ => hJB i,
      ← integral_finsetSum _ fun i _ => hKD i, ← integral_div, ← integral_div, ← integral_div,
      ← integral_add hLA hLB, ← integral_add hLAB hLD]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have e1 : ∑ i ∈ others i₀, ψ z * ∏ k, Function.update (F i) i₀ q k (z k)
        = ψ z * (∑ i ∈ others i₀, g i (z i)) * ∏ k, Function.update ρ i₀ q k (z k) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, main_mul_prod ρ g q (Finset.ne_of_mem_erase hi) z]
    have e2 : ∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i,
          ψ z * ∏ k, Function.update (G i j) i₀ q k (z k)
        = ψ z * (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i,
          g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)))
          * ∏ k, Function.update ρ i₀ q k (z k) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [mul_assoc, two_mul_prod g hρ0 (Finset.ne_of_mem_erase hi)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj) z]
    have e3 : ∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i, ∑ k ∈ ((others i₀).erase i).erase j,
          ψ z * ∏ l, Function.update (H i j k) i₀ (ρ k) l (z l)
        = ψ z * (∑ i ∈ others i₀, ∑ j ∈ (others i₀).erase i,
          ∑ k ∈ ((others i₀).erase i).erase j,
          g i (z i) * ((ρ i (z j) - q (z j)) / ρ j (z j)) * ((ρ j (z k) - q (z k)) / ρ k (z k))
            * (ρ k (z i₀) / q (z i₀))) * ∏ k, Function.update ρ i₀ q k (z k) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_of_mem_erase hk
      rw [mul_assoc, three_mul_prod g hρ0 hq0 (Finset.ne_of_mem_erase hi)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk')) (Finset.ne_of_mem_erase hk')
        (Finset.ne_of_mem_erase hk) z]
    rw [e1, e2, e3, chainScore]
    ring
  -- The numbers of the indices `j` and `k`.
  have hc0 : (others i₀).card = m := by
    rw [others, Finset.card_erase_of_mem (Finset.mem_univ i₀)]; simp
  have hc1 : ∀ i ∈ others i₀, (((others i₀).erase i).card : ℝ) = m - 1 := fun i hi => by
    rw [Finset.card_erase_of_mem hi, hc0, Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ∀ i ∈ others i₀, ∀ j ∈ (others i₀).erase i,
      ((((others i₀).erase i).erase j).card : ℝ) = m - 2 := fun i hi j hj => by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, hc0, Nat.sub_sub,
      Nat.cast_sub (by omega)]
    norm_num
  -- The sum over `k`.
  have hsumk : ∀ i ∈ others i₀, ∀ j ∈ (others i₀).erase i,
      ((m : ℝ) - 2) * slotInt Q ψ (Function.update (F i) i₀ q)
        + (m - 2) * slotInt Q ψ (Function.update (G i j) i₀ q)
        + ∑ k ∈ ((others i₀).erase i).erase j, slotInt Q ψ (Function.update (H i j k) i₀ (ρ k))
      = (m - 2) * slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x) := fun i hi j hj => by
    have h := Finset.sum_congr (rfl : ((others i₀).erase i).erase j = _) fun k hk =>
      triple_identity (Q := Q) (i₀ := i₀) hρb hqb hgb hψ hψC hsymm (Finset.ne_of_mem_erase hi)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc2 i hi j hj] at h
    exact h
  -- The sum over `j`.
  have hsumj : ∀ i ∈ others i₀,
      ((m : ℝ) - 1) * ((m - 2) * slotInt Q ψ (Function.update (F i) i₀ q))
        + (m - 2) * ∑ j ∈ (others i₀).erase i, slotInt Q ψ (Function.update (G i j) i₀ q)
        + ∑ j ∈ (others i₀).erase i, ∑ k ∈ ((others i₀).erase i).erase j,
            slotInt Q ψ (Function.update (H i j k) i₀ (ρ k))
      = (m - 1) * ((m - 2) * slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x)) :=
    fun i hi => by
      have h := Finset.sum_congr rfl (hsumk i hi)
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc1 i hi,
        ← Finset.mul_sum] at h
      exact h
  -- The sum over `i` puts the density `m (r - s)` in slot `i₀`.
  have hfin : ∑ i ∈ others i₀, slotInt Q ψ (Function.update ρ i₀ fun x => g i x * ρ i x)
      = m * (slotInt Q ψ (Function.update ρ i₀ r) - slotInt Q ψ (Function.update ρ i₀ s)) := by
    rw [slotInt_update_sum hψ hψC hρb i₀ _ fun i => BddMeas.mul (hgb i) (hρb i)]
    simp only [others, hsum]
    rw [slotInt_update_mul, ← slotInt_update_add hψ hψC hρb i₀ hsb (BddMeas.sub hrb hsb)
      (w := r) fun x => by ring]
    ring
  have hS := Finset.sum_congr rfl hsumj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
  rw [hfin] at hS
  rw [hexp]
  field_simp
  linarith

end DPLean
