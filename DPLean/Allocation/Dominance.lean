import DPLean.Allocation.Defs

/-!
# Random allocation against Poisson sampling, for independent steps with general noise

Step `i` has the likelihood ratio `ξ i ≥ 0` with the mean `1`. The steps are independent. The likelihood ratio of the full output
is `samplerLR π ξ = ∑ S, π S * ∏ i ∈ S, ξ i`. The weights `π S` are nonnegative.

* `integral_samplerLR_le`: if `π ≤ π'` in the supermodular order, then `E φ (L_π) ≤ E φ (L_π')` for each convex `φ` with a convex
  derivative `ψ`. The integrals must exist: the hypotheses `hi`, `hi'` and `hψ` say this.
* `integral_samplerLR_rpow_le`: the case `φ x = x ^ α` with `α ≥ 2`, if each `ξ i` has a finite moment of order `α`. For
  probability samplers this compares the Rényi divergences of order `α` of the output from the noise.
* `integral_samplerLR_sq_le`: the case `φ x = (x - c)₊²`, if each `ξ i` has a finite second moment.

The function `(x - c)₊` does not have this order: see `DPLean.Allocation.TotalVariation`.

Proof: use the tangent of `φ` at `L_π`. The function `F S = E[φ' (L_π) ∏_{i ∈ S} ξ i]` is supermodular, because `φ'` is convex and
nondecreasing.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The likelihood ratio of a sampler. -/
noncomputable def samplerLR (π : Finset ι → ℝ) (ξ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∑ S, π S * ∏ i ∈ S, ξ i (x i)

/-- On `[0, ∞)` the function `ψ` is convex, and each `ψ x` is the slope of a supporting line of `φ` at `x`. An example is a convex
`φ` with a convex derivative `ψ`. The values of `φ` at negative numbers have no condition. -/
structure SecondOrderConvex (φ ψ : ℝ → ℝ) : Prop where
  tangent : ∀ x y, 0 ≤ x → 0 ≤ y → φ x + ψ x * (y - x) ≤ φ y
  convex : ConvexOn ℝ (Set.Ici 0) ψ

/-- `(x - c)₊²`. -/
theorem secondOrderConvex_sq (c : ℝ) : SecondOrderConvex (fun x => max (x - c) 0 ^ 2) fun x => 2 * max (x - c) 0 := by
  refine ⟨fun x y _ _ => ?_, ?_⟩
  · have h1 := le_max_left (y - c) 0
    have h2 := le_max_right (y - c) 0
    rcases le_total (x - c) 0 with h | h
    · simp only [max_eq_right h]; nlinarith [sq_nonneg (max (y - c) 0)]
    · simp only [max_eq_left h]
      nlinarith [sq_nonneg (max (y - c) 0 - (x - c)), mul_nonneg h (sub_nonneg.2 h1)]
  · have h : ConvexOn ℝ (Set.Ici (0 : ℝ)) fun x : ℝ => x - c :=
      (convexOn_id (convex_Ici 0)).sub (concaveOn_const c (convex_Ici 0))
    exact (h.sup (convexOn_const 0 (convex_Ici 0))).smul (c := (2 : ℝ)) zero_le_two

/-- `x ^ α` for `α ≥ 2`. -/
theorem secondOrderConvex_rpow {α : ℝ} (hα : 2 ≤ α) : SecondOrderConvex (fun x => x ^ α) fun x => α * x ^ (α - 1) := by
  refine ⟨fun x y hx hy => ?_, ?_⟩
  · have hc := convexOn_rpow (p := α) (by linarith)
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inr (by linarith))
    rcases lt_trichotomy x y with h | h | h
    · have h1 := hc.le_slope_of_hasDerivAt hx hy h hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      linarith
    · subst h; simp
    · have h1 := hc.slope_le_of_hasDerivAt hy hx h hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      linarith
  · exact (convexOn_rpow (p := α - 1) (by linarith)).smul (c := α) (by linarith)

/-- The call payoff is smaller than a square. -/
lemma call_le_sq (x c : ℝ) {t : ℝ} (ht : 0 ≤ t) : max (x - c) 0 * (4 * t) ≤ max (x - (c - t)) 0 ^ 2 := by
  rcases le_total (x - c) 0 with h | h
  · rw [max_eq_right h, zero_mul]; exact sq_nonneg _
  · rw [max_eq_left h, max_eq_left (by linarith)]; nlinarith [sq_nonneg (x - c - t)]

/-! ### The tangent of a second-order convex function -/

section Tangent

variable {φ ψ : ℝ → ℝ}

/-- The derivative `ψ` is nondecreasing. -/
lemma SecondOrderConvex.mono (h : SecondOrderConvex φ ψ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ψ x ≤ ψ y := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hcon
    have h1 := h.tangent x y hx (hx.trans hxy)
    have h2 := h.tangent y x (hx.trans hxy) hx
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hcon)) (sub_pos.2 hlt)]

/-- The derivative keeps increasing increments: `ψ` is convex and nondecreasing. -/
lemma SecondOrderConvex.mixed (h : SecondOrderConvex φ ψ) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c)
    (hd : b + c ≤ a + d) : ψ b + ψ c ≤ ψ a + ψ d := by
  have hmono : ψ (b + c - a) ≤ ψ d := h.mono (by linarith) (by linarith)
  rcases hab.eq_or_lt with rfl | hab'
  · have := h.mono (x := c) (y := d) (by linarith) (by linarith)
    linarith
  · have hpos : 0 < (b - a) + (c - a) := by linarith
    have hs : 0 ≤ (b - a) / ((b - a) + (c - a)) := div_nonneg (by linarith) hpos.le
    have ht : 0 ≤ (c - a) / ((b - a) + (c - a)) := div_nonneg (by linarith) hpos.le
    have hst : (b - a) / ((b - a) + (c - a)) + (c - a) / ((b - a) + (c - a)) = 1 := by
      rw [← add_div, div_self hpos.ne']
    have hd' : (0 : ℝ) ≤ b + c - a := by linarith
    have h1 := h.convex.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hd') ht hs (by linarith)
    have h2 := h.convex.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hd') hs ht hst
    have e1 : (c - a) / ((b - a) + (c - a)) * a + (b - a) / ((b - a) + (c - a)) * (b + c - a) = b := by
      field_simp; ring
    have e2 : (b - a) / ((b - a) + (c - a)) * a + (c - a) / ((b - a) + (c - a)) * (b + c - a) = c := by
      field_simp; ring
    simp only [smul_eq_mul, e1, e2] at h1 h2
    have h3 : ((c - a) / ((b - a) + (c - a)) * ψ a + (b - a) / ((b - a) + (c - a)) * ψ (b + c - a))
        + ((b - a) / ((b - a) + (c - a)) * ψ a + (c - a) / ((b - a) + (c - a)) * ψ (b + c - a))
        = ψ a + ψ (b + c - a) := by
      linear_combination (ψ a + ψ (b + c - a)) * hst
    linarith

/-- **The tangent argument.** Let `e S ≥ 0` be a family of densities and `L = ∑ S, π S * e S`. If the set function
`S ↦ ∫ ψ(L) e S` is supermodular, then a larger sampler has a larger mean of `φ`. -/
theorem SecondOrderConvex.integral_mixture_le (hφ : SecondOrderConvex φ ψ) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {e : Finset ι → X → ℝ} (he : ∀ S x, 0 ≤ e S x) {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S)
    (h : SupermodularLE π π') (hi : Integrable (fun x => φ (∑ S, π S * e S x)) μ)
    (hi' : Integrable (fun x => φ (∑ S, π' S * e S x)) μ)
    (hψ : ∀ S, Integrable (fun x => ψ (∑ R, π R * e R x) * e S x) μ)
    (hF : Supermodular fun S => ∫ x, ψ (∑ R, π R * e R x) * e S x ∂μ) :
    ∫ x, φ (∑ S, π S * e S x) ∂μ ≤ ∫ x, φ (∑ S, π' S * e S x) ∂μ := by
  have hI : ∀ p : Finset ι → ℝ, Integrable (fun x => ∑ S, p S * (ψ (∑ R, π R * e R x) * e S x)) μ := fun p =>
    integrable_finsetSum _ fun S _ => (hψ S).const_mul _
  have hE : ∀ p : Finset ι → ℝ, ∫ x, ∑ S, p S * (ψ (∑ R, π R * e R x) * e S x) ∂μ
      = ∑ S, p S * ∫ x, ψ (∑ R, π R * e R x) * e S x ∂μ := by
    intro p
    rw [integral_finsetSum _ fun S _ => (hψ S).const_mul _]
    simp only [integral_const_mul]
  have h1 : ∫ x, (∑ S, π' S * (ψ (∑ R, π R * e R x) * e S x) - ∑ S, π S * (ψ (∑ R, π R * e R x) * e S x)) ∂μ
      ≤ ∫ x, (φ (∑ S, π' S * e S x) - φ (∑ S, π S * e S x)) ∂μ := by
    refine integral_mono ((hI π').sub (hI π)) (hi'.sub hi) fun x => ?_
    have ht := hφ.tangent (∑ S, π S * e S x) (∑ S, π' S * e S x)
      (Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (he S x)) (Finset.sum_nonneg fun S _ => mul_nonneg (hπ' S) (he S x))
    have hs : ∀ p : Finset ι → ℝ, ∑ S, p S * (ψ (∑ R, π R * e R x) * e S x)
        = ψ (∑ R, π R * e R x) * ∑ S, p S * e S x := by
      intro p
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    simp only [hs]
    linarith
  rw [integral_sub (hI π') (hI π), integral_sub hi' hi, hE, hE] at h1
  linarith [h _ hF]

end Tangent

/-! ### Exchange of one coordinate between two independent copies -/

section Swap

/-- Exchange the coordinate `i` of two points. -/
private def swapAt (i : ι) (p : (∀ i, Ω i) × ∀ i, Ω i) : (∀ i, Ω i) × ∀ i, Ω i :=
  (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))

variable {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]

omit [Fintype ι] in
private lemma measurable_swapAt (i : ι) : Measurable (swapAt (Ω := Ω) i) := by
  unfold swapAt
  refine Measurable.prodMk ?_ ?_ <;>
  · refine Measurable.of_eval fun k => ?_
    rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hk]; fun_prop

/-- The exchange of one coordinate keeps the law of two independent copies. -/
private lemma measurePreserving_swapAt (i : ι) :
    MeasurePreserving (swapAt (Ω := Ω) i) ((Measure.pi Q).prod (Measure.pi Q)) ((Measure.pi Q).prod (Measure.pi Q)) := by
  refine ⟨measurable_swapAt i, ?_⟩
  symm
  set C : Set (Set (∀ i, Ω i)) := Set.pi Set.univ '' Set.pi Set.univ fun i => {s : Set (Ω i) | MeasurableSet s} with hC
  have hu : Set.univ ∈ C := ⟨fun _ => Set.univ, fun i _ => MeasurableSet.univ, Set.pi_univ _⟩
  have hspan : (Measure.pi Q).FiniteSpanningSetsIn C :=
    ⟨fun _ => Set.univ, fun _ => hu, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
  refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi hspan hspan ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hs' : ∀ k, MeasurableSet (s k) := fun k => hs k trivial
  have ht' : ∀ k, MeasurableSet (t k) := fun k => ht k trivial
  have hpre : swapAt i ⁻¹' (Set.pi Set.univ s ×ˢ Set.pi Set.univ t)
      = Set.pi Set.univ (Function.update s i (t i)) ×ˢ Set.pi Set.univ (Function.update t i (s i)) := by
    ext p
    simp only [swapAt, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> intro k <;> rcases eq_or_ne k i with rfl | hk
      · simpa using h2 k
      · simpa [hk] using h1 k
      · simpa using h1 k
      · simpa [hk] using h2 k
    · rintro ⟨h1, h2⟩
      constructor <;> intro k <;> rcases eq_or_ne k i with rfl | hk
      · simpa using h2 k
      · simpa [hk] using h1 k
      · simpa using h1 k
      · simpa [hk] using h2 k
  rw [Measure.map_apply (measurable_swapAt i)
    ((MeasurableSet.univ_pi hs').prod (MeasurableSet.univ_pi ht')), hpre, Measure.prod_prod]
  simp only [Measure.pi_pi]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases eq_or_ne k i with rfl | hk
  · simp only [Function.update_self]; exact mul_comm _ _
  · simp only [Function.update_of_ne hk]

variable {ξ : ∀ i, Ω i → ℝ}

omit [DecidableEq ι] [∀ i, MeasurableSpace (Ω i)] in
private lemma prod_eq_univ [DecidableEq ι] (S : Finset ι) (x : ∀ i, Ω i) :
    ∏ i ∈ S, ξ i (x i) = ∏ i, (if i ∈ S then ξ i else fun _ => 1) (x i) := by
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi; simp [hi]

private lemma integrable_prod_steps (hI : ∀ i, Integrable (ξ i) (Q i)) (S : Finset ι) :
    Integrable (fun x : ∀ i, Ω i => ∏ i ∈ S, ξ i (x i)) (Measure.pi Q) := by
  simp_rw [prod_eq_univ S]
  refine Integrable.fintype_prod_dep fun i => ?_
  by_cases hi : i ∈ S
  · simpa [hi] using hI i
  · simp only [hi, ite_false]; exact integrable_const _

private lemma integral_prod_steps (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1) (S : Finset ι) :
    ∫ x : ∀ i, Ω i, ∏ i ∈ S, ξ i (x i) ∂(Measure.pi Q) = 1 := by
  simp_rw [prod_eq_univ S]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) fun i => if i ∈ S then ξ i else fun _ => 1]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa [hi] using h1 i
  · simp [hi]

end Swap

/-! ### The set function of the comparison theorem is supermodular -/

section Pair

variable {φ ψ : ℝ → ℝ}

/-- The likelihood ratio as a function of the values `p` and `q` of the steps `i` and `j`. -/
private noncomputable def bil (w : Finset ι → ℝ) (i j : ι) (p q : ℝ) : ℝ :=
  ∑ R, w R * ((if i ∈ R then p else 1) * if j ∈ R then q else 1)

private lemma bil_mixed (hφ : SecondOrderConvex φ ψ) {w : Finset ι → ℝ} (hw : ∀ R, 0 ≤ w R) (i j : ι) {p p' q q' : ℝ}
    (hp : 0 ≤ p') (hpp : p' ≤ p) (hq : 0 ≤ q') (hqq : q' ≤ q) :
    ψ (bil w i j p' q) + ψ (bil w i j p q') ≤ ψ (bil w i j p' q') + ψ (bil w i j p q) := by
  refine hφ.mixed (Finset.sum_nonneg fun R _ => mul_nonneg (hw R) ?_)
    (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hw R))
    (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hw R)) ?_
  · split_ifs <;> positivity
  · split_ifs <;> nlinarith
  · split_ifs <;> nlinarith
  · unfold bil
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw R)
    split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hqq)]

/-- The mixed second difference of `ψ (bil w i j)` has the sign of `(p - p') * (q - q')`. -/
private lemma bil_sign (hφ : SecondOrderConvex φ ψ) {w : Finset ι → ℝ} (hw : ∀ R, 0 ≤ w R) (i j : ι) {p p' q q' : ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    0 ≤ (p - p') * (q - q')
      * (ψ (bil w i j p q) - ψ (bil w i j p' q) - ψ (bil w i j p q') + ψ (bil w i j p' q')) := by
  rcases le_total p' p with h | h <;> rcases le_total q' q with h' | h'
  · have := bil_mixed hφ hw i j hp' h hq' h'
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (by linarith)
  · have := bil_mixed hφ hw i j hp' h hq h'
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 h')) (by linarith)
  · have := bil_mixed hφ hw i j hp h hq' h'
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 h')) (by linarith)
  · have := bil_mixed hφ hw i j hp h hq h'
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 h')) (by linarith)

variable {ξ : ∀ i, Ω i → ℝ}

omit [∀ i, MeasurableSpace (Ω i)] in
/-- Change only the coordinates `i` and `j`. -/
private lemma samplerLR_two (π : Finset ι → ℝ) {i j : ι} (hij : i ≠ j) {x y : ∀ i, Ω i}
    (hxy : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    samplerLR π ξ y
      = bil (fun R => π R * ∏ k ∈ (R.erase i).erase j, ξ k (x k)) i j (ξ i (y i)) (ξ j (y j)) := by
  unfold samplerLR bil
  refine Finset.sum_congr rfl fun R _ => ?_
  have h1 : ∏ k ∈ (R.erase i).erase j, ξ k (x k) = ∏ k ∈ (R.erase i).erase j, ξ k (y k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h2 := Finset.mem_erase.1 hk
    rw [hxy k (Finset.mem_erase.1 h2.2).1 h2.1]
  have h2 : (∏ k ∈ (R.erase i).erase j, ξ k (y k)) * (if j ∈ R then ξ j (y j) else 1) = ∏ k ∈ R.erase i, ξ k (y k) := by
    by_cases hj : j ∈ R
    · rw [ite_eq_left hj, Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨hij.symm, hj⟩)]
    · rw [ite_eq_right hj, mul_one, Finset.erase_eq_of_notMem fun h => hj (Finset.mem_of_mem_erase h)]
  have h3 : (∏ k ∈ R.erase i, ξ k (y k)) * (if i ∈ R then ξ i (y i) else 1) = ∏ k ∈ R, ξ k (y k) := by
    by_cases hi : i ∈ R
    · rw [ite_eq_left hi, Finset.prod_erase_mul _ _ hi]
    · rw [ite_eq_right hi, mul_one, Finset.erase_eq_of_notMem hi]
  simp only []
  rw [h1, ← h3, ← h2]
  ring

variable {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]

/-- The set function `S ↦ ∫ ψ(L) ∏_{i ∈ S} ξ i` has increasing increments. The proof uses an independent copy of all steps and the
exchange of the coordinates `i` and `j`. -/
private lemma pair_le (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S)
    (hφ : SecondOrderConvex φ ψ)
    (hψ : ∀ S, Integrable (fun x => ψ (samplerLR π ξ x) * ∏ i ∈ S, ξ i (x i)) (Measure.pi Q))
    (S : Finset ι) (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    ∫ x, ψ (samplerLR π ξ x) * ∏ k ∈ insert i S, ξ k (x k) ∂(Measure.pi Q)
        + ∫ x, ψ (samplerLR π ξ x) * ∏ k ∈ insert j S, ξ k (x k) ∂(Measure.pi Q)
      ≤ ∫ x, ψ (samplerLR π ξ x) * ∏ k ∈ insert i (insert j S), ξ k (x k) ∂(Measure.pi Q)
        + ∫ x, ψ (samplerLR π ξ x) * ∏ k ∈ S, ξ k (x k) ∂(Measure.pi Q) := by
  set μ := Measure.pi Q with hμ
  set G : Finset ι → (∀ i, Ω i) → ℝ := fun R x => ψ (samplerLR π ξ x) * ∏ k ∈ R, ξ k (x k) with hG
  set P : Finset ι → (∀ i, Ω i) → ℝ := fun R x => ∏ k ∈ R, ξ k (x k) with hP
  have hξ : ∀ i, Integrable (ξ i) (Q i) := fun i => integrable_of_integral_eq_one (h1 i)
  have hPi : ∀ R, Integrable (P R) μ := fun R => integrable_prod_steps hξ R
  have hP1 : ∀ R, ∫ x, P R x ∂μ = 1 := fun R => integral_prod_steps h1 R
  have hij' : i ∉ insert j S := by simp [hij, hi]
  set K : (∀ i, Ω i) × (∀ i, Ω i) → ℝ := fun p =>
    G S p.1 * ((ξ i (p.1 i) - ξ i (p.2 i)) * (ξ j (p.1 j) - ξ j (p.2 j))) with hK
  have hKe : K = fun p => (G (insert i (insert j S)) p.1 * P ∅ p.2 - G (insert i S) p.1 * P {j} p.2)
      - (G (insert j S) p.1 * P {i} p.2 - G S p.1 * P {i, j} p.2) := by
    funext p
    simp only [hK, hG, hP, Finset.prod_insert hij', Finset.prod_insert hi, Finset.prod_insert hj, Finset.prod_empty,
      Finset.prod_singleton, Finset.prod_pair hij]
    ring
  have hterm : ∀ R R', Integrable (fun p : (∀ i, Ω i) × (∀ i, Ω i) => G R p.1 * P R' p.2) (μ.prod μ) :=
    fun R R' => (hψ R).mul_prod (hPi R')
  have hKi : Integrable K (μ.prod μ) := by
    rw [hKe]
    exact ((hterm _ _).sub (hterm _ _)).sub ((hterm _ _).sub (hterm _ _))
  have hint : ∀ R R', ∫ p, G R p.1 * P R' p.2 ∂(μ.prod μ) = ∫ x, G R x ∂μ := by
    intro R R'
    rw [integral_prod_mul (G R) (P R'), hP1, mul_one]
  have hKv : ∫ p, K p ∂(μ.prod μ) = (∫ x, G (insert i (insert j S)) x ∂μ - ∫ x, G (insert i S) x ∂μ)
      - (∫ x, G (insert j S) x ∂μ - ∫ x, G S x ∂μ) := by
    rw [hKe]
    refine (integral_sub ((hterm _ _).sub (hterm _ _)) ((hterm _ _).sub (hterm _ _))).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact (integral_sub (hterm _ _) (hterm _ _)).trans (congrArg₂ (· - ·) (hint _ _) (hint _ _))
    · exact (integral_sub (hterm _ _) (hterm _ _)).trans (congrArg₂ (· - ·) (hint _ _) (hint _ _))
  -- the exchanges do not change the integral
  have hcomp : ∀ {T : (∀ i, Ω i) × (∀ i, Ω i) → (∀ i, Ω i) × (∀ i, Ω i)}, MeasurePreserving T (μ.prod μ) (μ.prod μ) →
      Integrable (fun p => K (T p)) (μ.prod μ) ∧ ∫ p, K (T p) ∂(μ.prod μ) = ∫ p, K p ∂(μ.prod μ) := by
    intro T hT
    refine ⟨hT.integrable_comp_of_integrable hKi, ?_⟩
    have h := integral_map (μ := μ.prod μ) hT.measurable.aemeasurable (f := K)
      (by rw [hT.map_eq]; exact hKi.aestronglyMeasurable)
    rw [hT.map_eq] at h
    exact h.symm
  have hTi := measurePreserving_swapAt (Q := Q) i
  have hTj := measurePreserving_swapAt (Q := Q) j
  obtain ⟨hi1, he1⟩ := hcomp hTi
  obtain ⟨hi2, he2⟩ := hcomp hTj
  obtain ⟨hi3, he3⟩ := hcomp (hTi.comp hTj)
  have hpos : 0 ≤ ∫ p, ((K p + K (swapAt i p)) + (K (swapAt j p) + K ((swapAt i ∘ swapAt j) p))) ∂(μ.prod μ) := by
    refine integral_nonneg fun p => ?_
    -- the value of `G S` at a point that differs from `p.1` only at `i` and `j`
    have hval : ∀ y : ∀ i, Ω i, (∀ k, k ≠ i → k ≠ j → y k = p.1 k) →
        G S y = ψ (bil (fun R => π R * ∏ k ∈ (R.erase i).erase j, ξ k (p.1 k)) i j (ξ i (y i)) (ξ j (y j)))
          * ∏ k ∈ S, ξ k (p.1 k) := by
      intro y hy
      simp only [hG]
      rw [samplerLR_two π hij hy]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hy k (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))]
    have hsign := bil_sign hφ (w := fun R => π R * ∏ k ∈ (R.erase i).erase j, ξ k (p.1 k))
      (fun R => mul_nonneg (hπ R) (Finset.prod_nonneg fun k _ => h0 k _)) i j
      (h0 i (p.1 i)) (h0 i (p.2 i)) (h0 j (p.1 j)) (h0 j (p.2 j))
    have hS : 0 ≤ ∏ k ∈ S, ξ k (p.1 k) := Finset.prod_nonneg fun k _ => h0 k _
    have hji := hij.symm
    simp only [Pi.zero_apply, hK, Function.comp_apply, swapAt]
    rw [hval p.1 (fun _ _ _ => rfl), hval (Function.update p.1 i (p.2 i)) (fun k hk _ => by simp [hk]),
      hval (Function.update p.1 j (p.2 j)) (fun k _ hk => by simp [hk]),
      hval (Function.update (Function.update p.1 j (p.2 j)) i (Function.update p.2 j (p.1 j) i))
        (fun k hk hk' => by simp [hk, hk'])]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hji]
    have := mul_nonneg hsign hS
    linarith
  have hsum : ∫ p, ((K p + K (swapAt i p)) + (K (swapAt j p) + K ((swapAt i ∘ swapAt j) p))) ∂(μ.prod μ)
      = (∫ p, K p ∂(μ.prod μ) + ∫ p, K p ∂(μ.prod μ)) + (∫ p, K p ∂(μ.prod μ) + ∫ p, K p ∂(μ.prod μ)) := by
    refine (integral_add (hKi.add hi1) (hi2.add hi3)).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact (integral_add hKi hi1).trans (congrArg₂ (· + ·) rfl he1)
    · exact (integral_add hi2 hi3).trans (congrArg₂ (· + ·) he2 he3)
  rw [hsum, hKv] at hpos
  simp only [hG] at hpos
  linarith

end Pair

variable {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)] {ξ : ∀ i, Ω i → ℝ}

/-- **The comparison theorem.** The hypotheses `hi`, `hi'` and `hψ` say that the integrals exist. `hψ` is for each set `S`, also
for a set with the weight zero. -/
theorem integral_samplerLR_le (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1)
    {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S) (h : SupermodularLE π π') {φ ψ : ℝ → ℝ}
    (hφ : SecondOrderConvex φ ψ) (hi : Integrable (fun x => φ (samplerLR π ξ x)) (Measure.pi Q))
    (hi' : Integrable (fun x => φ (samplerLR π' ξ x)) (Measure.pi Q))
    (hψ : ∀ S, Integrable (fun x => ψ (samplerLR π ξ x) * ∏ i ∈ S, ξ i (x i)) (Measure.pi Q)) :
    ∫ x, φ (samplerLR π ξ x) ∂(Measure.pi Q) ≤ ∫ x, φ (samplerLR π' ξ x) ∂(Measure.pi Q) :=
  hφ.integral_mixture_le (e := fun S (x : ∀ i, Ω i) => ∏ i ∈ S, ξ i (x i))
    (fun _ _ => Finset.prod_nonneg fun i _ => h0 i _) hπ hπ' h hi hi' hψ
    (supermodular_of_pairs (pair_le h0 h1 hπ hφ hψ))


/-! ### Integrability -/

omit [DecidableEq ι] in
private lemma memLp_prod_steps (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) {r : ℝ} (hr : 0 < r)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal r) (Q i)) (S : Finset ι) :
    MemLp (fun x : ∀ i, Ω i => ∏ i ∈ S, ξ i (x i)) (ENNReal.ofReal r) (Measure.pi Q) := by
  classical
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hmS : Measurable fun x : ∀ i, Ω i => ∏ i ∈ S, ξ i (x i) :=
    Finset.measurable_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  rw [← integrable_norm_rpow_iff hmS.aestronglyMeasurable hr0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  have h1 : ∀ i, Integrable (fun x => ξ i x ^ r) (Q i) := by
    intro i
    have h := (integrable_norm_rpow_iff (hm i).aestronglyMeasurable hr0 ENNReal.ofReal_ne_top).2 (hL i)
    rw [ENNReal.toReal_ofReal hr.le] at h
    exact h.congr (ae_of_all _ fun x => by simp only [Real.norm_of_nonneg (h0 i x)])
  refine (integrable_prod_steps h1 S).congr (ae_of_all _ fun x => ?_)
  simp only
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => h0 i _), Real.finsetProd_rpow _ _ fun i _ => h0 i _]

omit [DecidableEq ι] in
private lemma memLp_samplerLR (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) {r : ℝ} (hr : 0 < r)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal r) (Q i)) (π : Finset ι → ℝ) :
    MemLp (samplerLR π ξ) (ENNReal.ofReal r) (Measure.pi Q) :=
  memLp_finsetSum _ fun S _ => (memLp_prod_steps hm h0 hr hL S).const_mul (π S)

omit [DecidableEq ι] [∀ i, MeasurableSpace (Ω i)] in
private lemma samplerLR_nonneg (h0 : ∀ i x, 0 ≤ ξ i x) {π : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (x : ∀ i, Ω i) :
    0 ≤ samplerLR π ξ x :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hπ S) (Finset.prod_nonneg fun i _ => h0 i _)

/-- A nonnegative function in `L^r` has an integrable power. -/
lemma integrable_rpow_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {r : ℝ}
    (hr : 0 < r) (h : MemLp f (ENNReal.ofReal r) μ) : Integrable (fun x => f x ^ r) μ := by
  have h1 := h.integrable_norm_rpow (by simpa using hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h1
  exact h1.congr (ae_of_all _ fun x => by simp only [Real.norm_of_nonneg (hf x)])

/-- **All real powers `α ≥ 2`**, if each `ξ i` has a finite moment of order `α`. For probability samplers this compares the Rényi
divergences of order `α` of the output from the noise. -/
theorem integral_samplerLR_rpow_le (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1)
    {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S) (h : SupermodularLE π π') {α : ℝ} (hα : 2 ≤ α)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal α) (Q i)) :
    ∫ x, samplerLR π ξ x ^ α ∂(Measure.pi Q) ≤ ∫ x, samplerLR π' ξ x ^ α ∂(Measure.pi Q) := by
  have hα0 : 0 < α := by linarith
  have hI : ∀ {p : Finset ι → ℝ}, (∀ S, 0 ≤ p S) → Integrable (fun x => samplerLR p ξ x ^ α) (Measure.pi Q) := fun hp =>
    integrable_rpow_of_memLp (samplerLR_nonneg h0 hp) hα0 (memLp_samplerLR hm h0 hα0 hL _)
  refine integral_samplerLR_le h0 h1 hπ hπ' h (secondOrderConvex_rpow hα) (hI hπ) (hI hπ') fun S => ?_
  have hP0 : ∀ x : ∀ i, Ω i, 0 ≤ ∏ i ∈ S, ξ i (x i) := fun x => Finset.prod_nonneg fun i _ => h0 i _
  have hPi := integrable_rpow_of_memLp hP0 hα0 (memLp_prod_steps hm h0 hα0 hL S)
  have hLm := (memLp_samplerLR hm h0 hα0 hL π).aestronglyMeasurable
  have hPm := (memLp_prod_steps hm h0 hα0 hL S).aestronglyMeasurable
  refine (((hI hπ).add hPi).const_mul α).mono'
    (((hLm.aemeasurable.pow_const (α - 1)).const_mul α).aestronglyMeasurable.mul hPm) (ae_of_all _ fun x => ?_)
  -- `a ^ (α - 1) * b ≤ a ^ α + b ^ α`
  have ha := samplerLR_nonneg h0 hπ x
  have hb := hP0 x
  have hpow : ∀ {z : ℝ}, 0 ≤ z → z ^ (α - 1) * z = z ^ α := by
    intro z hz
    rw [← Real.rpow_add_one' hz (by linarith), sub_add_cancel]
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ha _)) hb), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hα0.le
  rcases le_total (samplerLR π ξ x) (∏ i ∈ S, ξ i (x i)) with hab | hab
  · calc samplerLR π ξ x ^ (α - 1) * ∏ i ∈ S, ξ i (x i)
        ≤ (∏ i ∈ S, ξ i (x i)) ^ (α - 1) * ∏ i ∈ S, ξ i (x i) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab (by linarith)) hb
      _ = (∏ i ∈ S, ξ i (x i)) ^ α := hpow hb
      _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · calc samplerLR π ξ x ^ (α - 1) * ∏ i ∈ S, ξ i (x i)
        ≤ samplerLR π ξ x ^ (α - 1) * samplerLR π ξ x := mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg ha _)
      _ = samplerLR π ξ x ^ α := hpow ha
      _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg hb _)

omit [DecidableEq ι] in
private lemma memLp_call (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) (hL : ∀ i, MemLp (ξ i) 2 (Q i))
    (π : Finset ι → ℝ) (c : ℝ) : MemLp (fun x => max (samplerLR π ξ x - c) 0) 2 (Measure.pi Q) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := memLp_samplerLR (r := 2) hm h0 two_pos (by simpa only [h2] using hL) π
  rw [h2] at h
  exact (h.sub (memLp_const c)).pos_part

/-- **The functions `(x - c)₊²`**, if each `ξ i` has a finite second moment. -/
theorem integral_samplerLR_sq_le (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1)
    {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S) (h : SupermodularLE π π')
    (hL : ∀ i, MemLp (ξ i) 2 (Q i)) (c : ℝ) :
    ∫ x, max (samplerLR π ξ x - c) 0 ^ 2 ∂(Measure.pi Q) ≤ ∫ x, max (samplerLR π' ξ x - c) 0 ^ 2 ∂(Measure.pi Q) := by
  refine integral_samplerLR_le h0 h1 hπ hπ' h (secondOrderConvex_sq c) (memLp_call hm h0 hL π c).integrable_sq
    (memLp_call hm h0 hL π' c).integrable_sq fun S => ?_
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hP := memLp_prod_steps (r := 2) hm h0 two_pos (by simpa only [h2] using hL) S
  rw [h2] at hP
  exact ((memLp_call hm h0 hL π c).const_mul 2).integrable_mul hP

/-- **A bound for `δ`.** If `π` is a probability law and `c = e^ε`, the left side is `δ (ε)` of the output against the noise. The
bound is true for each `π'` that is larger in the supermodular order. `uniform_le_poisson` and `blocks_le_poisson` show this order
for Poisson sampling with the same rate. -/
theorem integral_samplerLR_call_le (hm : ∀ i, Measurable (ξ i)) (h0 : ∀ i x, 0 ≤ ξ i x) (h1 : ∀ i, ∫ x, ξ i x ∂(Q i) = 1)
    {π π' : Finset ι → ℝ} (hπ : ∀ S, 0 ≤ π S) (hπ' : ∀ S, 0 ≤ π' S) (h : SupermodularLE π π')
    (hL : ∀ i, MemLp (ξ i) 2 (Q i)) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, max (samplerLR π ξ x - c) 0 ∂(Measure.pi Q)
      ≤ (∫ x, max (samplerLR π' ξ x - (c - t)) 0 ^ 2 ∂(Measure.pi Q)) / (4 * t) := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (integral_samplerLR_sq_le hm h0 h1 hπ hπ' h hL (c - t)) (by positivity))
  rw [le_div_iff₀ (by positivity), ← integral_mul_const]
  refine integral_mono (((memLp_call hm h0 hL π c).integrable one_le_two).mul_const _)
    (memLp_call hm h0 hL π (c - t)).integrable_sq fun x => ?_
  exact call_le_sq _ c ht.le

end DPLean
