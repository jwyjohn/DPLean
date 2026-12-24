import DPLean.Correlated.CircularNested

/-!
# Circular minimum separation against the nested sampler: Rényi order 3

`T = b M` steps with `b ≥ 1`, and `K` participations with `1 ≤ K` and `2 K ≤ M`. The nested sampler chooses a residue class modulo
`b` and then `K` of its `M` steps. The circular sampler is uniform on the sets of `K` steps with circular distance at least `b`. The inputs are aligned
and have the size `a = 1 / σ`. The noise is not correlated (`C = 1`). The direction is "remove": the law with the record against the
law without the record.

* `integral_samplerRatio_cube`, `lintegral_rnDeriv_samplerMix_cube`, `renyiLE_three_samplerMix_iff`: for each strategy matrix `C`, the
  third moment of the likelihood ratio is `gramMomentThree C F a`, a sum over three independent draws `S₁, S₂, S₃` of the sampler.
* `gramMomentThree_one`: for `C = 1` it is `tripleMoment F t = E t ^ (|S₁ ∩ S₂| + |S₁ ∩ S₃| + |S₂ ∩ S₃|)` with `t = exp (a²)`.
* `tripleMoment_circ_le_nested`: the moment of the circular sampler is at most the moment of the nested sampler, for each `t ≥ 1`.
* `tripleMoment_circ_lt_nested`: the inequality is strict if `2 ≤ b`, `2 ≤ K` and `1 < t`.
* `renyiLE_three_circ_of_nested`: the same for the Rényi divergence of order 3 of the Gaussian mixtures.

The proof writes `t = 1 + s` and expands the moment over three sets `A ⊆ S₁ ∩ S₂`, `B ⊆ S₁ ∩ S₃`, `C ⊆ S₂ ∩ S₃`. If one of the sets is
empty, the bound `P(J ⊆ S) ≤ c |J|` of the order-2 file is sufficient. If no set is empty, the bound is first used for `A ∪ B`. The
number `c |A ∪ B|` is then a sum over `L ⊆ A ∩ B` with nonnegative terms (`sum_presAbs`); this step uses `2 K ≤ M`. The terms are
regrouped into weighted squares of inclusion probabilities, and the bound is used once more.

Limits: order 3 only; `C = 1` only; `2 K ≤ M` only. For `2 K > M` nothing is proved here. The proof does not extend directly to that case,
because its nonnegative expansion needs `|A| + |B| ≤ M`.

Earlier work: McKenna and Ganesh (arXiv 2610.12712) define the two samplers; order 2 is `DPLean.Correlated.CircularNested`. The formula for
the moments of integer order is known (for example Lemma 3.1 of Che and Xu, arXiv 2609.01944).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean

open private measurable_stepRatio_smo stepRatio_nonneg_smo integrable_stepRatio_smo integral_stepRatio_smo samplerRatio_nonneg
  measurable_samplerRatio from DPLean.Correlated.SamplerOrder
open private nestedProb circ_prob_le nested_flat circ_card_pos nested_card_pos nestedFam_card mem_circFam card_nested_superset
  from DPLean.Correlated.CircularNested

/-- The third moment `E exp (a² (⟪C 1_S₁, C 1_S₂⟫ + ⟪C 1_S₁, C 1_S₃⟫ + ⟪C 1_S₂, C 1_S₃⟫))` for three independent uniform draws
from `F`. -/
noncomputable def gramMomentThree {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) : ℝ :=
  (∑ S₁ ∈ F, ∑ S₂ ∈ F, ∑ S₃ ∈ F, Real.exp (a ^ 2 * (∑ c, (∑ j ∈ S₁, C c j) * (∑ j ∈ S₂, C c j)
    + ∑ c, (∑ j ∈ S₁, C c j) * (∑ j ∈ S₃, C c j) + ∑ c, (∑ j ∈ S₂, C c j) * (∑ j ∈ S₃, C c j)))) / (F.card : ℝ) ^ 3

/-- The third moment `E t ^ (|S₁ ∩ S₂| + |S₁ ∩ S₃| + |S₂ ∩ S₃|)` for three independent uniform draws from `F`. -/
noncomputable def tripleMoment {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι)) (t : ℝ) : ℝ :=
  (∑ S₁ ∈ F, ∑ S₂ ∈ F, ∑ S₃ ∈ F, t ^ ((S₁ ∩ S₂).card + (S₁ ∩ S₃).card + (S₂ ∩ S₃).card)) / (F.card : ℝ) ^ 3

/-! ### The third moment of the likelihood ratio -/

private lemma stepRatio_mul_three (u v w z : ℝ) :
    stepRatio u z * stepRatio v z * stepRatio w z = Real.exp (u * v + u * w + v * w) * stepRatio (u + v + w) z := by
  simp only [stepRatio, ← Real.exp_add]; congr 1; ring

private lemma integrable_prod_three {T : ℕ} (u v w : Fin T → ℝ) :
    Integrable (fun y : Fin T → ℝ => (∏ c, stepRatio (u c) (y c)) * (∏ c, stepRatio (v c) (y c)) * ∏ c, stepRatio (w c) (y c))
      (Measure.pi fun _ : Fin T => gaussianReal 0 1) := by
  simp only [← Finset.prod_mul_distrib, stepRatio_mul_three]
  exact Integrable.fintype_prod
    (f := fun c z => Real.exp (u c * v c + u c * w c + v c * w c) * stepRatio (u c + v c + w c) z)
    fun c => (integrable_stepRatio_smo _).const_mul _

private lemma integral_prod_three {T : ℕ} (u v w : Fin T → ℝ) :
    ∫ y : Fin T → ℝ, (∏ c, stepRatio (u c) (y c)) * (∏ c, stepRatio (v c) (y c)) * ∏ c, stepRatio (w c) (y c)
      ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = Real.exp (∑ c, (u c * v c + u c * w c + v c * w c)) := by
  simp only [← Finset.prod_mul_distrib, stepRatio_mul_three]
  rw [integral_fintype_prod_eq_prod
    (fun c z => Real.exp (u c * v c + u c * w c + v c * w c) * stepRatio (u c + v c + w c) z), Real.exp_sum]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_stepRatio_smo, mul_one]

private lemma samplerRatio_cube {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) (y : Fin T → ℝ) :
    samplerRatio C F a y ^ 3 = (∑ S₁ ∈ F, ∑ S₂ ∈ F, ∑ S₃ ∈ F, (∏ c, stepRatio (a * ∑ j ∈ S₁, C c j) (y c))
      * (∏ c, stepRatio (a * ∑ j ∈ S₂, C c j) (y c)) * ∏ c, stepRatio (a * ∑ j ∈ S₃, C c j) (y c)) / (F.card : ℝ) ^ 3 := by
  rw [samplerRatio, div_pow, pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
  simp only [Finset.sum_mul_sum]

private lemma integrable_samplerRatio_cube {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    Integrable (fun y => samplerRatio C F a y ^ 3) (Measure.pi fun _ : Fin T => gaussianReal 0 1) := by
  simp only [samplerRatio_cube]
  exact (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_prod_three _ _ _).div_const _

/-- The third moment of the likelihood ratio is `gramMomentThree` (known). -/
theorem integral_samplerRatio_cube {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    ∫ y, samplerRatio C F a y ^ 3 ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = gramMomentThree C F a := by
  simp only [samplerRatio_cube]
  rw [integral_div, gramMomentThree, integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => integrable_prod_three _ _ _]
  congr 1
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_prod_three _ _ _]
  refine Finset.sum_congr rfl fun S₂ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_prod_three _ _ _]
  refine Finset.sum_congr rfl fun S₃ _ => ?_
  rw [integral_prod_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The same for the Radon–Nikodym derivative. -/
theorem lintegral_rnDeriv_samplerMix_cube {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a : ℝ) :
    ∫⁻ y, (samplerMix C F a).rnDeriv (Measure.pi fun _ : Fin T => gaussianReal 0 1) y ^ (3 : ℝ)
        ∂(Measure.pi fun _ : Fin T => gaussianReal 0 1) = ENNReal.ofReal (gramMomentThree C F a) := by
  rw [← integral_samplerRatio_cube, ofReal_integral_eq_lintegral_ofReal (integrable_samplerRatio_cube C F a)
    (ae_of_all _ fun y => pow_nonneg (samplerRatio_nonneg C F a y) 3), samplerMix_eq_withDensity]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity (Measure.pi fun _ : Fin T => gaussianReal 0 1)
    (measurable_samplerRatio C F a).ennreal_ofReal] with y hy
  rw [hy, ENNReal.ofReal_rpow_of_nonneg (samplerRatio_nonneg C F a y) zero_le_three]
  congr 1
  exact_mod_cast Real.rpow_natCast (samplerRatio C F a y) 3

/-- The Rényi divergence of order 3 of a sampler (remove direction) is at most `ε` if and only if `gramMomentThree ≤ exp (2 ε)`. -/
theorem renyiLE_three_samplerMix_iff {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (F : Finset (Finset (Fin T))) (a ε : ℝ) :
    RenyiLE 3 ε (samplerMix C F a) (Measure.pi fun _ : Fin T => gaussianReal 0 1)
      ↔ gramMomentThree C F a ≤ Real.exp (2 * ε) := by
  have hac : samplerMix C F a ≪ Measure.pi fun _ : Fin T => gaussianReal 0 1 := by
    rw [samplerMix_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  rw [RenyiLE, lintegral_rnDeriv_samplerMix_cube, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    show ((3 : ℝ) - 1) * ε = 2 * ε by ring]
  exact and_iff_right hac

/-- Without correlation (`C = 1`) the moment is `tripleMoment` with `t = exp (a²)`. -/
theorem gramMomentThree_one {T : ℕ} (F : Finset (Finset (Fin T))) (a : ℝ) :
    gramMomentThree (1 : Matrix (Fin T) (Fin T) ℝ) F a = tripleMoment F (Real.exp (a ^ 2)) := by
  have h : ∀ S S' : Finset (Fin T), ∑ c, (∑ j ∈ S, (1 : Matrix (Fin T) (Fin T) ℝ) c j)
      * (∑ j ∈ S', (1 : Matrix (Fin T) (Fin T) ℝ) c j) = ((S ∩ S').card : ℝ) := by
    intro S S'
    simp only [Matrix.one_apply, Finset.sum_ite_eq]
    simp [← ite_and, ← Finset.mem_inter, Finset.inter_comm S' S]
  rw [gramMomentThree, tripleMoment]
  congr 1
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun S₃ _ => ?_
  rw [h, h, h, ← Nat.cast_add, ← Nat.cast_add, mul_comm, Real.exp_nat_mul]

/-! ### Inclusion probabilities -/

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator of `J ⊆ S`. -/
private def ind (J S : Finset ι) : ℝ := if J ⊆ S then 1 else 0

/-- The probability `P(J ⊆ S)`. -/
private noncomputable def pr (F : Finset (Finset ι)) (J : Finset ι) : ℝ := ((F.filter fun S => J ⊆ S).card : ℝ) / F.card

omit [Fintype ι] in
private lemma pr_nonneg (F : Finset (Finset ι)) (J : Finset ι) : 0 ≤ pr F J := by unfold pr; positivity

omit [Fintype ι] in
private lemma pr_eq (F : Finset (Finset ι)) (J : Finset ι) : pr F J = (∑ S ∈ F, ind J S) / F.card := by
  simp [pr, ind]

omit [Fintype ι] in
private lemma ind_union (A B S : Finset ι) : ind (A ∪ B) S = ind A S * ind B S := by
  unfold ind
  by_cases h : A ⊆ S <;> by_cases h' : B ⊆ S <;> simp [union_subset_iff, h, h']

omit [Fintype ι] in
private lemma ind_inter (J S S' : Finset ι) : ind J (S ∩ S') = ind J S * ind J S' := by
  unfold ind
  by_cases h : J ⊆ S <;> by_cases h' : J ⊆ S' <;> simp [subset_inter_iff, h, h']

private lemma sum_powerset_ind (S : Finset ι) (f : Finset ι → ℝ) : ∑ J ∈ S.powerset, f J = ∑ J, f J * ind J S := by
  rw [show S.powerset = univ.filter fun J => J ⊆ S by ext; simp, sum_filter]
  exact sum_congr rfl fun J _ => by unfold ind; split_ifs <;> simp

private lemma one_add_pow_inter (s : ℝ) (S S' : Finset ι) :
    (1 + s) ^ (S ∩ S').card = ∑ J, s ^ J.card * (ind J S * ind J S') := by
  rw [← prod_const, prod_one_add, sum_powerset_ind]
  simp only [ind_inter, prod_const]

/-- Expansion of the third moment. -/
private lemma tripleMoment_eq (F : Finset (Finset ι)) (s : ℝ) :
    tripleMoment F (1 + s) = ∑ A, ∑ B, ∑ C, s ^ A.card * s ^ B.card * s ^ C.card
      * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C)) := by
  have h : ∀ S₁ S₂ S₃ : Finset ι, (1 + s) ^ ((S₁ ∩ S₂).card + (S₁ ∩ S₃).card + (S₂ ∩ S₃).card)
      = ∑ q : Finset ι × Finset ι × Finset ι, s ^ q.1.card * s ^ q.2.1.card * s ^ q.2.2.card
        * (ind (q.1 ∪ q.2.1) S₁ * ind (q.1 ∪ q.2.2) S₂ * ind (q.2.1 ∪ q.2.2) S₃) := by
    intro S₁ S₂ S₃
    rw [pow_add, pow_add, one_add_pow_inter, one_add_pow_inter, one_add_pow_inter, sum_mul_sum, sum_mul]
    simp only [Fintype.sum_prod_type, sum_mul_sum, ind_union]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => by ring
  have h2 : ∀ f : Finset ι → Finset ι → Finset ι → ℝ, ∑ S₁ ∈ F, ∑ S₂ ∈ F, ∑ S₃ ∈ F, f S₁ S₂ S₃
      = ∑ p ∈ F ×ˢ F ×ˢ F, f p.1 p.2.1 p.2.2 := fun f => by simp only [sum_product]
  rw [tripleMoment, h2 fun S₁ S₂ S₃ => (1 + s) ^ ((S₁ ∩ S₂).card + (S₁ ∩ S₃).card + (S₂ ∩ S₃).card)]
  simp only [h]
  rw [sum_comm, sum_div]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  rw [← mul_sum, mul_div_assoc]
  congr 1
  rw [pr_eq, pr_eq, pr_eq, div_mul_div_comm, div_mul_div_comm]
  congr 1
  · rw [sum_mul_sum, sum_mul]
    simp only [sum_product, sum_mul_sum]
  · ring

/-- A sum over pairs of subsets of `S` that uses only the sizes depends only on the size of `S`. -/
private lemma sum_pair_congr (f : ℕ → ℕ → ℕ → ℝ) {S S' : Finset ι} (h : S.card = S'.card) :
    ∑ B ∈ S.powerset, ∑ C ∈ S.powerset, f B.card C.card (B ∪ C).card
      = ∑ B ∈ S'.powerset, ∑ C ∈ S'.powerset, f B.card C.card (B ∪ C).card := by
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Finset.equivOfCardEq h
  let σ : Equiv.Perm ι := e.extendSubtype
  have hσ : S.map σ.toEmbedding = S' := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  have key : ∀ g : Finset ι → ℝ, ∑ B ∈ S'.powerset, g B = ∑ B ∈ S.powerset, g (B.map σ.toEmbedding) := by
    intro g
    rw [sum_powerset_ind, sum_powerset_ind, ← (Equiv.finsetCongr σ).sum_comp]
    refine sum_congr rfl fun B _ => ?_
    simp only [Equiv.finsetCongr_apply, ind, ← hσ, map_subset_map]
  rw [key]
  refine sum_congr rfl fun B _ => ?_
  rw [key]
  refine sum_congr rfl fun C _ => ?_
  rw [← map_union, card_map, card_map, card_map]

/-- A weighted sum of `P(B ∪ C ⊆ S)`, where the weight uses only the sizes, is the same for each family of `K`-sets. -/
private lemma pr_inv {F : Finset (Finset ι)} {K : ℕ} (hF : ∀ S ∈ F, S.card = K) (hF0 : F.Nonempty) (f : ℕ → ℕ → ℕ → ℝ)
    {S₀ : Finset ι} (h0 : S₀.card = K) :
    ∑ B, ∑ C, f B.card C.card (B ∪ C).card * pr F (B ∪ C)
      = ∑ B ∈ S₀.powerset, ∑ C ∈ S₀.powerset, f B.card C.card (B ∪ C).card := by
  have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF0.card_pos.ne'
  have h1 : ∀ S ∈ F, ∑ B, ∑ C, f B.card C.card (B ∪ C).card * ind (B ∪ C) S
      = ∑ B ∈ S₀.powerset, ∑ C ∈ S₀.powerset, f B.card C.card (B ∪ C).card := by
    intro S hS
    rw [← sum_pair_congr f ((hF S hS).trans h0.symm), sum_powerset_ind]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_powerset_ind, sum_mul]
    exact sum_congr rfl fun C _ => by rw [ind_union]; ring
  simp only [pr_eq, ← mul_div_assoc, ← sum_div]
  rw [div_eq_iff hN]
  simp only [mul_sum]
  rw [sum_congr rfl fun B _ => sum_comm, sum_comm, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_comm]

/-! ### One empty set: the bound of order 2 -/

/-- The part of the expansion with one empty set. -/
private noncomputable def twoPart (F : Finset (Finset ι)) (x y : ℕ → ℝ) : ℝ :=
  ∑ B, ∑ C, x B.card * y C.card * (pr F B * pr F C * pr F (B ∪ C))

omit [Fintype ι] in
private lemma pr_mono (F : Finset (Finset ι)) {J J' : Finset ι} (h : J ⊆ J') (h' : pr F J' ≠ 0) : pr F J ≠ 0 := by
  unfold pr at *
  have h1 : ((F.filter fun S => J' ⊆ S).card : ℝ) ≠ 0 := fun h => h' (by rw [h, zero_div])
  have h2 : (F.card : ℝ) ≠ 0 := fun h => h' (by rw [h, div_zero])
  refine div_ne_zero ?_ h2
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos] at h1 ⊢
  obtain ⟨S, hS⟩ := h1
  exact ⟨S, mem_filter.2 ⟨(mem_filter.1 hS).1, h.trans (mem_filter.1 hS).2⟩⟩

variable {F G : Finset (Finset ι)} {K : ℕ} {c : ℕ → ℝ}

/-- The common upper value of `twoPart`. -/
private lemma twoPart_nested (hF : ∀ S ∈ F, S.card = K) (hG : ∀ S ∈ G, S.card = K) (hF0 : F.Nonempty) (hG0 : G.Nonempty)
    (hGc : ∀ J, pr G J = 0 ∨ pr G J = c J.card) (x y : ℕ → ℝ) :
    twoPart G x y = ∑ B, ∑ C, x B.card * y C.card * (c B.card * c C.card * pr F (B ∪ C)) := by
  obtain ⟨S₀, hS₀⟩ := hG0
  have e1 := pr_inv hF hF0 (fun i j _ => x i * y j * (c i * c j)) (hG S₀ hS₀)
  have e2 := pr_inv hG ⟨S₀, hS₀⟩ (fun i j _ => x i * y j * (c i * c j)) (hG S₀ hS₀)
  have e3 : ∑ B, ∑ C, x B.card * y C.card * (c B.card * c C.card * pr F (B ∪ C))
      = ∑ B : Finset ι, ∑ C : Finset ι, x B.card * y C.card * (c B.card * c C.card) * pr F (B ∪ C) :=
    sum_congr rfl fun B _ => sum_congr rfl fun C _ => by ring
  rw [e3, e1, ← e2, twoPart]
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  by_cases h : pr G (B ∪ C) = 0
  · simp [h]
  rw [(hGc B).resolve_left (pr_mono G subset_union_left h), (hGc C).resolve_left (pr_mono G subset_union_right h)]
  ring

private lemma twoPart_le (hF : ∀ S ∈ F, S.card = K) (hG : ∀ S ∈ G, S.card = K) (hF0 : F.Nonempty) (hG0 : G.Nonempty)
    (hc0 : ∀ n, 0 ≤ c n) (hFc : ∀ J, pr F J ≤ c J.card) (hGc : ∀ J, pr G J = 0 ∨ pr G J = c J.card) {x y : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) : twoPart F x y ≤ twoPart G x y := by
  rw [twoPart_nested hF hG hF0 hG0 hGc]
  refine sum_le_sum fun B _ => sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx _) (hy _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hFc B) (hFc C) (pr_nonneg _ _) (hc0 _)) (pr_nonneg _ _)

private lemma twoPart_lt (hF : ∀ S ∈ F, S.card = K) (hG : ∀ S ∈ G, S.card = K) (hF0 : F.Nonempty) (hG0 : G.Nonempty)
    (hc0 : ∀ n, 0 ≤ c n) (hFc : ∀ J, pr F J ≤ c J.card) (hGc : ∀ J, pr G J = 0 ∨ pr G J = c J.card) {x y : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) {J : Finset ι} (hJ0 : 0 < pr F J) (hJ : pr F J < c J.card) (hxJ : 0 < x J.card)
    (hyJ : 0 < y J.card) : twoPart F x y < twoPart G x y := by
  rw [twoPart_nested hF hG hF0 hG0 hGc]
  have h : ∀ B C : Finset ι, x B.card * y C.card * (pr F B * pr F C * pr F (B ∪ C))
      ≤ x B.card * y C.card * (c B.card * c C.card * pr F (B ∪ C)) := fun B C =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (hFc B) (hFc C) (pr_nonneg _ _) (hc0 _))
      (pr_nonneg _ _)) (mul_nonneg (hx _) (hy _))
  refine sum_lt_sum (fun B _ => sum_le_sum fun C _ => h B C) ⟨J, mem_univ _, ?_⟩
  refine sum_lt_sum (fun C _ => h J C) ⟨J, mem_univ _, ?_⟩
  rw [union_self]
  gcongr

/-! ### Three nonempty sets -/

omit [Fintype ι] in
/-- The sum over the sets between `L` and `S`. -/
private lemma sum_between {L S : Finset ι} (h : L ⊆ S) (φ : ℕ → ℝ) :
    ∑ A ∈ S.powerset, (if L ⊆ A then φ A.card else 0)
      = ∑ m ∈ range (S.card - L.card + 1), ((S.card - L.card).choose m : ℝ) * φ (L.card + m) := by
  have h1 := sum_powerset_apply_card (fun m => φ (L.card + m)) (x := S \ L)
  rw [card_sdiff_of_subset h] at h1
  simp only [nsmul_eq_mul] at h1
  rw [← h1, ← sum_filter]
  refine sum_nbij' (fun A => A \ L) (fun X => X ∪ L) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA ⊢
    exact sdiff_subset_sdiff hA.1 subset_rfl
  · intro X hX
    simp only [mem_filter, mem_powerset] at hX ⊢
    exact ⟨union_subset (hX.trans sdiff_subset) h, subset_union_right⟩
  · intro A hA
    exact sdiff_union_of_subset (mem_filter.1 hA).2
  · intro X hX
    have : Disjoint X L := disjoint_of_subset_left (mem_powerset.1 hX) sdiff_disjoint
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint this]
  · intro A hA
    have h2 := (mem_filter.1 hA).2
    have := card_le_card h2
    rw [card_sdiff_of_subset h2]
    congr 1
    omega

/-- The coefficients of the expansion of the inner double sum. -/
private noncomputable def coef (K : ℕ) (w : ℕ → ℝ) (d : ℕ → ℕ → ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ m ∈ range (K - l + 1), ((K - l).choose m : ℝ)
    * ∑ m' ∈ range (K - l + 1), ((K - l).choose m' : ℝ) * (w (l + m) * w (l + m') * d (l + m) (l + m') l)

omit [Fintype ι] in
private lemma inner_expand {w : ℕ → ℝ} (hw0 : w 0 = 0) {d : ℕ → ℕ → ℕ → ℝ}
    (hd : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → A.card ≤ K → B.card ≤ K →
      c (A ∪ B).card = ∑ L ∈ (A ∩ B).powerset, d A.card B.card L.card)
    {S₁ S₂ : Finset ι} (h1 : S₁.card = K) (h2 : S₂.card = K) :
    ∑ A ∈ S₁.powerset, ∑ B ∈ S₂.powerset, w A.card * w B.card * c (A ∪ B).card
      = ∑ L ∈ (S₁ ∩ S₂).powerset, coef K w d L.card := by
  have e : ∀ A ∈ S₁.powerset, ∀ B ∈ S₂.powerset, w A.card * w B.card * c (A ∪ B).card
      = ∑ L ∈ (S₁ ∩ S₂).powerset, (if L ⊆ A then (if L ⊆ B then w A.card * w B.card * d A.card B.card L.card else 0) else 0) := by
    intro A hA B hB
    have hA := mem_powerset.1 hA
    have hB := mem_powerset.1 hB
    rcases A.eq_empty_or_nonempty with rfl | hA0
    · simp [hw0]
    rcases B.eq_empty_or_nonempty with rfl | hB0
    · simp [hw0]
    rw [hd A B hA0 hB0 (h1 ▸ card_le_card hA) (h2 ▸ card_le_card hB), mul_sum]
    simp only [← ite_and, ← subset_inter_iff]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext L
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans (inter_subset_inter hA hB), h⟩, fun h => h.2⟩
  rw [sum_congr rfl fun A hA => sum_congr rfl (e A hA)]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun L hL => ?_
  have hL := subset_inter_iff.1 (mem_powerset.1 hL)
  have e2 : ∀ A ∈ S₁.powerset,
      ∑ B ∈ S₂.powerset, (if L ⊆ A then (if L ⊆ B then w A.card * w B.card * d A.card B.card L.card else 0) else 0)
        = if L ⊆ A then ∑ m' ∈ range (K - L.card + 1), ((K - L.card).choose m' : ℝ)
            * (w A.card * w (L.card + m') * d A.card (L.card + m') L.card) else 0 := by
    intro A _
    split_ifs
    · rw [sum_between hL.2 fun n => w A.card * w n * d A.card n L.card, h2]
    · simp
  rw [sum_congr rfl e2, sum_between hL.1 fun n => ∑ m' ∈ range (K - L.card + 1), ((K - L.card).choose m' : ℝ)
            * (w n * w (L.card + m') * d n (L.card + m') L.card), h1, coef]

private lemma coef_nonneg {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {d : ℕ → ℕ → ℕ → ℝ} (hd : ∀ i j l, 0 ≤ d i j l) (l : ℕ) :
    0 ≤ coef K w d l :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (hw _) (hw _)) (hd _ _ _)))

/-- After the bound for `A ∪ B`, the part with three nonempty sets is a sum of squares of inclusion probabilities. -/
private lemma three_eq (hF : ∀ S ∈ F, S.card = K) {w : ℕ → ℝ} (hw0 : w 0 = 0) {d : ℕ → ℕ → ℕ → ℝ}
    (hd : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → A.card ≤ K → B.card ≤ K →
      c (A ∪ B).card = ∑ L ∈ (A ∩ B).powerset, d A.card B.card L.card) :
    ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (c (A ∪ B).card * pr F (A ∪ C) * pr F (B ∪ C))
      = ∑ C, ∑ L, w C.card * coef K w d L.card * (pr F (C ∪ L) * pr F (C ∪ L)) := by
  have hpp : ∀ D E : Finset ι, pr F D * pr F E = (∑ p ∈ F ×ˢ F, ind D p.1 * ind E p.2) / ((F.card : ℝ) * F.card) := by
    intro D E
    rw [pr_eq, pr_eq, div_mul_div_comm, sum_mul_sum, sum_product]
  have hl : ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (c (A ∪ B).card * pr F (A ∪ C) * pr F (B ∪ C))
      = (∑ p ∈ F ×ˢ F, ∑ q : Finset ι × Finset ι × Finset ι, w q.1.card * w q.2.1.card * w q.2.2.card
          * c (q.1 ∪ q.2.1).card * (ind (q.1 ∪ q.2.2) p.1 * ind (q.2.1 ∪ q.2.2) p.2)) / ((F.card : ℝ) * F.card) := by
    rw [sum_comm (s := F ×ˢ F), sum_div]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
    rw [← mul_sum, mul_div_assoc, ← hpp]
    ring
  have hr : ∑ C, ∑ L, w C.card * coef K w d L.card * (pr F (C ∪ L) * pr F (C ∪ L))
      = (∑ p ∈ F ×ˢ F, ∑ q : Finset ι × Finset ι, w q.1.card * coef K w d q.2.card
          * (ind (q.1 ∪ q.2) p.1 * ind (q.1 ∪ q.2) p.2)) / ((F.card : ℝ) * F.card) := by
    rw [sum_comm (s := F ×ˢ F), sum_div]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun C _ => sum_congr rfl fun L _ => ?_
    rw [← mul_sum, mul_div_assoc, ← hpp]
  rw [hl, hr]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_product.1 hp
  have key := inner_expand (c := c) hw0 hd (hF _ hp.1) (hF _ hp.2)
  have e1 : ∑ q : Finset ι × Finset ι × Finset ι, w q.1.card * w q.2.1.card * w q.2.2.card
          * c (q.1 ∪ q.2.1).card * (ind (q.1 ∪ q.2.2) p.1 * ind (q.2.1 ∪ q.2.2) p.2)
      = (∑ C, w C.card * ind C (p.1 ∩ p.2))
        * ∑ A ∈ p.1.powerset, ∑ B ∈ p.2.powerset, w A.card * w B.card * c (A ∪ B).card := by
    rw [sum_powerset_ind, mul_comm, sum_mul]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_powerset_ind, sum_mul, sum_mul]
    refine sum_congr rfl fun B _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [ind_union, ind_union, ind_inter]
    ring
  rw [e1, key, sum_powerset_ind, sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun C _ => sum_congr rfl fun L _ => ?_
  rw [ind_union, ind_union, ind_inter, ind_inter]
  ring

private lemma three_le (hF : ∀ S ∈ F, S.card = K) (hG : ∀ S ∈ G, S.card = K) (hF0 : F.Nonempty) (hG0 : G.Nonempty)
    (hFc : ∀ J, pr F J ≤ c J.card) (hGc : ∀ J, pr G J = 0 ∨ pr G J = c J.card)
    (hGu : ∀ A B C : Finset ι, A.Nonempty → C.Nonempty → pr G (A ∪ C) ≠ 0 → pr G (B ∪ C) ≠ 0 → pr G (A ∪ B) = c (A ∪ B).card)
    {w : ℕ → ℝ} (hw0 : w 0 = 0) (hw : ∀ n, 0 ≤ w n) {d : ℕ → ℕ → ℕ → ℝ} (hd0 : ∀ i j l, 0 ≤ d i j l)
    (hd : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → A.card ≤ K → B.card ≤ K →
      c (A ∪ B).card = ∑ L ∈ (A ∩ B).powerset, d A.card B.card L.card) :
    ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C))
      ≤ ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (pr G (A ∪ B) * pr G (A ∪ C) * pr G (B ∪ C)) := by
  have hG3 : ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (pr G (A ∪ B) * pr G (A ∪ C) * pr G (B ∪ C))
      = ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (c (A ∪ B).card * pr G (A ∪ C) * pr G (B ∪ C)) := by
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [hw0]
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp [hw0]
    by_cases h1 : pr G (A ∪ C) = 0
    · simp [h1]
    by_cases h2 : pr G (B ∪ C) = 0
    · simp [h2]
    rw [hGu A B C hA hC h1 h2]
  obtain ⟨S₀, hS₀⟩ := hG0
  let f : ℕ → ℕ → ℕ → ℝ := fun i j k => w i * coef K w d j * c k
  have e1 := pr_inv hF hF0 f (hG S₀ hS₀)
  have e2 := pr_inv hG ⟨S₀, hS₀⟩ f (hG S₀ hS₀)
  calc _ ≤ ∑ A, ∑ B, ∑ C, w A.card * w B.card * w C.card * (c (A ∪ B).card * pr F (A ∪ C) * pr F (B ∪ C)) := by
        refine sum_le_sum fun A _ => sum_le_sum fun B _ => sum_le_sum fun C _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hFc _) (pr_nonneg _ _)) (pr_nonneg _ _)
    _ = ∑ C, ∑ L, w C.card * coef K w d L.card * (pr F (C ∪ L) * pr F (C ∪ L)) := three_eq hF hw0 hd
    _ ≤ ∑ C : Finset ι, ∑ L : Finset ι, f C.card L.card (C ∪ L).card * pr F (C ∪ L) := by
        refine sum_le_sum fun C _ => sum_le_sum fun L _ => ?_
        simp only [f]
        rw [mul_assoc (w C.card * _)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hFc _) (pr_nonneg _ _))
          (mul_nonneg (hw _) (coef_nonneg hw hd0 _))
    _ = ∑ C : Finset ι, ∑ L : Finset ι, f C.card L.card (C ∪ L).card * pr G (C ∪ L) := e1.trans e2.symm
    _ = ∑ C, ∑ L, w C.card * coef K w d L.card * (pr G (C ∪ L) * pr G (C ∪ L)) := by
        refine sum_congr rfl fun C _ => sum_congr rfl fun L _ => ?_
        simp only [f]
        rcases hGc (C ∪ L) with h | h
        · simp [h]
        · rw [h]; ring
    _ = _ := (three_eq hG hw0 hd).symm
    _ = _ := hG3.symm

/-! ### The split of the expansion -/

/-- `1` at `0` and `0` elsewhere. -/
private def atZero (n : ℕ) : ℝ := if n = 0 then 1 else 0

/-- `s ^ n` for `n ≥ 1` and `0` at `0`. -/
private def posPow (s : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else s ^ n

omit [DecidableEq ι] in
private lemma sum_atZero (g : Finset ι → ℝ) : ∑ A : Finset ι, atZero A.card * g A = g ∅ := by
  rw [Fintype.sum_eq_single ∅]
  · simp [atZero]
  · intro A hA
    simp [atZero, hA]

private lemma tripleMoment_split (F : Finset (Finset ι)) (s : ℝ) :
    tripleMoment F (1 + s) = twoPart F (fun n => s ^ n) (fun n => s ^ n) + twoPart F (posPow s) (fun n => s ^ n)
      + twoPart F (posPow s) (posPow s)
      + ∑ A, ∑ B, ∑ C, posPow s A.card * posPow s B.card * posPow s C.card
        * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C)) := by
  have hs : ∀ n, s ^ n = atZero n + posPow s n := by
    intro n; unfold atZero posPow; split_ifs with h <;> simp [h]
  have e1 : twoPart F (fun n => s ^ n) (fun n => s ^ n) = ∑ A : Finset ι, ∑ B : Finset ι, ∑ C : Finset ι,
      atZero A.card * (s ^ B.card * s ^ C.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C))) := by
    simp only [← mul_sum]
    rw [sum_atZero fun A => ∑ B : Finset ι, ∑ C : Finset ι,
      (s ^ B.card * s ^ C.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C)))]
    simp only [empty_union, twoPart]
  have e2 : twoPart F (posPow s) (fun n => s ^ n) = ∑ A : Finset ι, ∑ B : Finset ι, ∑ C : Finset ι,
      atZero B.card * (posPow s A.card * s ^ C.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C))) := by
    simp only [← mul_sum, twoPart]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_atZero fun B => ∑ C : Finset ι, (posPow s A.card * s ^ C.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C)))]
    simp only [empty_union, union_empty]
    exact sum_congr rfl fun C _ => by ring
  have e3 : twoPart F (posPow s) (posPow s) = ∑ A : Finset ι, ∑ B : Finset ι, ∑ C : Finset ι,
      atZero C.card * (posPow s A.card * posPow s B.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C))) := by
    simp only [twoPart]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    rw [sum_atZero fun C => (posPow s A.card * posPow s B.card * (pr F (A ∪ B) * pr F (A ∪ C) * pr F (B ∪ C)))]
    simp only [union_empty]
    ring
  rw [tripleMoment_eq, e1, e2, e3]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
  rw [hs A.card, hs B.card, hs C.card]
  ring

end Abstract

/-! ### The nested probabilities as sums of nonnegative terms -/

/-- The number of `K`-subsets of an `M`-set that contain `j` given points and avoid `m` other given points. -/
private def presAbs (M K j m : ℕ) : ℕ := if j ≤ K then (M - j - m).choose (K - j) else 0

private lemma presAbs_succ {M K j m : ℕ} (h : j + m < M) :
    presAbs M K (j + 1) m + presAbs M K j (m + 1) = presAbs M K j m := by
  unfold presAbs
  rcases lt_trichotomy j K with hj | rfl | hj
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    obtain ⟨x, hx⟩ : ∃ x, M - j - m = x + 1 := ⟨M - j - m - 1, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, K - j = y + 1 := ⟨K - j - 1, by omega⟩
    rw [hx, hy, show M - (j + 1) - m = x by omega, show K - (j + 1) = y by omega, show M - j - (m + 1) = x by omega,
      Nat.choose_succ_succ]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Split on the points of `Q` that are present; `L` is the set of the absent points. -/
private lemma sum_presAbs {ι : Type*} [DecidableEq ι] {M K j : ℕ} (Q : Finset ι) (h : j + Q.card ≤ M) :
    ∑ L ∈ Q.powerset, presAbs M K (j + Q.card - L.card) L.card = presAbs M K j 0 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert x Q hx ih =>
    rw [card_insert_of_notMem hx] at h ⊢
    rw [sum_powerset_insert hx, ← ih (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun L hL => ?_
    have hL := mem_powerset.1 hL
    have h1 := card_le_card hL
    rw [card_insert_of_notMem fun h => hx (hL h), ← presAbs_succ (j := j + Q.card - L.card) (by omega)]
    congr 2 <;> omega

private lemma nestedProb_eq {b M K n : ℕ} (hn : n ≠ 0) :
    nestedProb b M K n = (presAbs M K n 0 : ℝ) / (nestedFam (b * M) b K).card := by
  unfold presAbs
  rw [nestedProb, ite_eq_right hn]
  by_cases h : n ≤ K
  · rw [ite_eq_right (by omega), ite_eq_left h, Nat.sub_zero]
  · rw [ite_eq_left (by omega), ite_eq_right h]; simp

private lemma nestedProb_nonneg (b M K n : ℕ) : 0 ≤ nestedProb b M K n := by
  unfold nestedProb; split_ifs <;> positivity

private lemma nestedProb_union {b M K : ℕ} (hKM : 2 * K ≤ M) (A B : Finset (Fin (b * M))) (hA : A.Nonempty) (hAK : A.card ≤ K)
    (hBK : B.card ≤ K) : nestedProb b M K (A ∪ B).card
      = ∑ L ∈ (A ∩ B).powerset, (presAbs M K (A.card + B.card - L.card) L.card : ℝ) / (nestedFam (b * M) b K).card := by
  have h := card_union_add_card_inter A B
  rw [nestedProb_eq (hA.mono subset_union_left).card_pos.ne', ← sum_div, ← sum_presAbs (A ∩ B) (by omega), h]
  push_cast
  rfl

/-- If `A ∪ C` and `B ∪ C` are inside nested sets and `C` is not empty, then `A ∪ B` is in one residue class. -/
private lemma nested_union {b M K : ℕ} (A B C : Finset (Fin (b * M))) (hA : A.Nonempty) (hC : C.Nonempty)
    (h1 : pr (nestedFam (b * M) b K) (A ∪ C) ≠ 0) (h2 : pr (nestedFam (b * M) b K) (B ∪ C) ≠ 0) :
    pr (nestedFam (b * M) b K) (A ∪ B) = nestedProb b M K (A ∪ B).card := by
  obtain ⟨p, hp⟩ := hC
  have key : ∀ D : Finset (Fin (b * M)), pr (nestedFam (b * M) b K) (D ∪ C) ≠ 0 → ∀ x ∈ D, (x : ℕ) % b = (p : ℕ) % b := by
    intro D hD x hx
    obtain ⟨S, hS⟩ : ((nestedFam (b * M) b K).filter fun S => D ∪ C ⊆ S).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      exact hD (by simp [pr, h])
    obtain ⟨hS, hDS⟩ := mem_filter.1 hS
    exact (mem_filter.1 hS).2 x (hDS (mem_union_left _ hx)) p (hDS (mem_union_right _ hp))
  obtain ⟨a, ha⟩ := hA
  have hAB : ∀ x ∈ A ∪ B, (x : ℕ) % b = (a : ℕ) % b := by
    intro x hx
    rw [key A h1 a ha]
    rcases mem_union.1 hx with hx | hx
    · exact key A h1 x hx
    · exact key B h2 x hx
  have ha' : a ∈ A ∪ B := mem_union_left _ ha
  rw [nestedProb_eq (card_pos.2 ⟨a, ha'⟩).ne', pr]
  congr 2
  unfold presAbs
  split_ifs with hK
  · rw [card_nested_superset ha' hK, ite_eq_left hAB, Nat.sub_zero]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS hJS
    have := card_le_card hJS
    have := nestedFam_card S hS
    omega

/-! ### Circular against nested -/

/-- **Circular minimum separation is at most the nested sampler** at the Rényi order 3, without correlated noise, for `2 K ≤ M`. -/
theorem tripleMoment_circ_le_nested {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : 2 * K ≤ M) {t : ℝ} (ht : 1 ≤ t) :
    tripleMoment (circFam (b * M) b K) t ≤ tripleMoment (nestedFam (b * M) b K) t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by ring⟩
  have hs : 0 ≤ s := by linarith
  have hKM' : K ≤ M := by omega
  have hF : ∀ S ∈ circFam (b * M) b K, S.card = K := fun S hS => (mem_circFam.1 hS).1
  have hF0 := card_pos.1 (circ_card_pos hb hK hKM')
  have hG0 := card_pos.1 (nested_card_pos hb hK hKM')
  have hc0 := nestedProb_nonneg b M K
  have hFc : ∀ J, pr (circFam (b * M) b K) J ≤ nestedProb b M K J.card := fun J => (circ_prob_le hb hK hKM' J).1
  have hGc : ∀ J, pr (nestedFam (b * M) b K) J = 0 ∨ pr (nestedFam (b * M) b K) J = nestedProb b M K J.card :=
    nested_flat hb hK hKM'
  have hp : ∀ n, 0 ≤ s ^ n := fun n => pow_nonneg hs n
  have hw : ∀ n, 0 ≤ posPow s n := fun n => by unfold posPow; split_ifs <;> simp [hp]
  rw [tripleMoment_split, tripleMoment_split]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact twoPart_le hF nestedFam_card hF0 hG0 hc0 hFc hGc hp hp
  · exact twoPart_le hF nestedFam_card hF0 hG0 hc0 hFc hGc hw hp
  · exact twoPart_le hF nestedFam_card hF0 hG0 hc0 hFc hGc hw hw
  · exact three_le hF nestedFam_card hF0 hG0 hFc hGc (fun A B C => nested_union A B C) (by simp [posPow]) hw
      (d := fun i j l => (presAbs M K (i + j - l) l : ℝ) / (nestedFam (b * M) b K).card) (fun i j l => by positivity)
      (fun A B hA _ => nestedProb_union hKM A B hA)

/-- The inequality is strict if `2 ≤ b`, `2 ≤ K`, `2 K ≤ M` and the noise is finite. -/
theorem tripleMoment_circ_lt_nested {b M K : ℕ} (hb : 2 ≤ b) (hK : 2 ≤ K) (hKM : 2 * K ≤ M) {t : ℝ} (ht : 1 < t) :
    tripleMoment (circFam (b * M) b K) t < tripleMoment (nestedFam (b * M) b K) t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by ring⟩
  have hs : 0 < s := by linarith
  have hKM' : K ≤ M := by omega
  have hb1 : 1 ≤ b := by omega
  have hK1 : 1 ≤ K := by omega
  have hF : ∀ S ∈ circFam (b * M) b K, S.card = K := fun S hS => (mem_circFam.1 hS).1
  have hF0 := card_pos.1 (circ_card_pos hb1 hK1 hKM')
  have hG0 := card_pos.1 (nested_card_pos hb1 hK1 hKM')
  have hc0 := nestedProb_nonneg b M K
  have hFc : ∀ J, pr (circFam (b * M) b K) J ≤ nestedProb b M K J.card := fun J => (circ_prob_le hb1 hK1 hKM' J).1
  have hGc : ∀ J, pr (nestedFam (b * M) b K) J = 0 ∨ pr (nestedFam (b * M) b K) J = nestedProb b M K J.card :=
    nested_flat hb1 hK1 hKM'
  have hp : ∀ n, 0 < s ^ n := fun n => pow_pos hs n
  have hw : ∀ n, 0 ≤ posPow s n := fun n => by unfold posPow; split_ifs <;> simp [(hp _).le]
  -- a pair inside a circular set gives a strict term
  obtain ⟨S, hS⟩ := id hF0
  obtain ⟨J, hJS, hJ⟩ := exists_subset_card_eq (s := S) (n := 2) (by rw [hF S hS]; exact hK)
  have hJ0 : 0 < pr (circFam (b * M) b K) J :=
    div_pos (Nat.cast_pos.2 (card_pos.2 ⟨S, mem_filter.2 ⟨hS, hJS⟩⟩)) (Nat.cast_pos.2 hF0.card_pos)
  have hJ1 : pr (circFam (b * M) b K) J < nestedProb b M K J.card :=
    (circ_prob_le hb1 hK1 hKM' J).2 hb (by omega) hJ hK
  rw [tripleMoment_split, tripleMoment_split]
  refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ?_ ?_) ?_) ?_
  · exact twoPart_lt hF nestedFam_card hF0 hG0 hc0 hFc hGc (fun n => (hp n).le) (fun n => (hp n).le) hJ0 hJ1 (hp _) (hp _)
  · exact twoPart_le hF nestedFam_card hF0 hG0 hc0 hFc hGc hw fun n => (hp n).le
  · exact twoPart_le hF nestedFam_card hF0 hG0 hc0 hFc hGc hw hw
  · exact three_le hF nestedFam_card hF0 hG0 hFc hGc (fun A B C => nested_union A B C) (by simp [posPow]) hw
      (d := fun i j l => (presAbs M K (i + j - l) l : ℝ) / (nestedFam (b * M) b K).card) (fun i j l => by positivity)
      (fun A B hA _ => nestedProb_union hKM A B hA)

/-- The same for the Gaussian mixtures: a Rényi bound of order 3 for the nested sampler is a bound for the circular sampler. -/
theorem renyiLE_three_circ_of_nested {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : 2 * K ≤ M) (a : ℝ) {ε : ℝ}
    (h : RenyiLE 3 ε (samplerMix 1 (nestedFam (b * M) b K) a) (Measure.pi fun _ : Fin (b * M) => gaussianReal 0 1)) :
    RenyiLE 3 ε (samplerMix 1 (circFam (b * M) b K) a) (Measure.pi fun _ : Fin (b * M) => gaussianReal 0 1) := by
  rw [renyiLE_three_samplerMix_iff, gramMomentThree_one] at h ⊢
  exact (tripleMoment_circ_le_nested hb hK hKM (Real.one_le_exp (sq_nonneg a))).trans h

end DPLean
