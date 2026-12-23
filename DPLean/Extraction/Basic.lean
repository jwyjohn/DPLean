import DPLean.Core.Indist
import DPLean.Sampling.PrivateSampler

/-!
# Extraction of a secret from a private model: definitions and the upper bound

The game (Che, Xu and Yuan, arXiv 2608.27782, Definition 3.3). A secret `z` has the prior `π` on a finite set `Z`. A mechanism trains
and releases a model. An attacker queries the model and gives a list of at most `m` candidates. The attacker wins if the secret is in
the list. All that the attacker does is post-processing, so we take the list as the output of the mechanism: a law on `Finset Z`.

The privacy guarantee is a curve `g = 1 - f`, where `f` is a symmetric trade-off function: `P A ≤ g (Q A)` for each event `A`
(`CurveLE`). The upper bound `ext_le`: if the secret occurs in `k` records, then the probability that the attacker wins is at most
`∑ z, π z * g^[k] (a z)`, where `a z` is the probability that the list contains `z` when the model is trained without the records.
The numbers `a z` are in `[0, 1]` and their sum is at most `m` (`hit_feasible`).
-/

open Finset
open scoped ENNReal

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The conditions on `g = 1 - f` for a symmetric trade-off function `f`: `g` is concave on `[0, 1]`, `0 ≤ g 0`, `g ≤ 1`, `g 1 = 1`,
and the region below `g` is symmetric (`symm`). -/
structure IsTradeoff (g : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Set.Icc 0 1) g
  nonneg : 0 ≤ g 0
  le_one : ∀ b ∈ Set.Icc (0 : ℝ) 1, g b ≤ 1
  one : g 1 = 1
  symm : ∀ b ∈ Set.Icc (0 : ℝ) 1, 1 - b ≤ g (1 - g b)

/-- `P A ≤ g (Q A)` for each event `A`, for two laws on a finite type. -/
def CurveLE {Ω : Type*} [Fintype Ω] (g : ℝ → ℝ) (P Q : Ω → ℝ) : Prop :=
  ∀ A : Finset Ω, ∑ ω ∈ A, P ω ≤ g (∑ ω ∈ A, Q ω)

/-- The guarantee in both directions. -/
def CurveClose {Ω : Type*} [Fintype Ω] (g : ℝ → ℝ) (P Q : Ω → ℝ) : Prop := CurveLE g P Q ∧ CurveLE g Q P

/-- The probability that the list contains `z`. -/
noncomputable def hit (P : Finset Z → ℝ) (z : Z) : ℝ := ∑ S, if z ∈ S then P S else 0

/-- Each list that can occur has at most `m` entries. -/
def Budget (m : ℕ) (P : Finset Z → ℝ) : Prop := ∀ S, P S ≠ 0 → S.card ≤ m

/-- The possible inclusion probabilities of a list with at most `m` entries. -/
def Feasible (m : ℕ) (a : Z → ℝ) : Prop := (∀ z, 0 ≤ a z ∧ a z ≤ 1) ∧ ∑ z, a z ≤ m

/-- A mechanism for the extraction game. A dataset is the multiset of the secrets of its records with the public prefix; the other
records do not change the output. The output is a list with at most `m` entries. If one record is added or removed, the two output
laws satisfy the guarantee `g` in both directions. -/
structure IsMechanism (g : ℝ → ℝ) (m : ℕ) (M : Multiset Z → Finset Z → ℝ) : Prop where
  law : ∀ D, IsLaw (M D)
  budget : ∀ D, Budget m (M D)
  close : ∀ D x, CurveClose g (M (x ::ₘ D)) (M D)

/-- The probability that the attacker wins, when the secret `z` has the prior `π` and occurs in `k` records that are added to the
dataset `D₀`. -/
noncomputable def ext (π : Z → ℝ) (M : Multiset Z → Finset Z → ℝ) (D₀ : Multiset Z) (k : ℕ) : ℝ :=
  ∑ z, π z * hit (M (Multiset.replicate k z + D₀)) z

/-! ### The curve -/

theorem IsTradeoff.le_self {g : ℝ → ℝ} (hg : IsTradeoff g) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) : b ≤ g b := by
  have h := hg.concave.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hb.2) hb.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hg.one] at h
  have := mul_nonneg (sub_nonneg.2 hb.2) hg.nonneg
  linarith

theorem IsTradeoff.monotoneOn {g : ℝ → ℝ} (hg : IsTradeoff g) : MonotoneOn g (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · have : y = x := le_antisymm (h1 ▸ hy.2) hxy
    rw [this]
  -- `y` is a convex combination of `x` and `1`
  have hd : 0 < 1 - x := by linarith
  have hl0 : 0 ≤ (1 - y) / (1 - x) := div_nonneg (by linarith [hy.2]) hd.le
  have hl1 : (1 - y) / (1 - x) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hl : (1 - y) / (1 - x) * (1 - x) = 1 - y := div_mul_cancel₀ _ hd.ne'
  generalize (1 - y) / (1 - x) = l at hl0 hl1 hl
  have h := hg.concave.2 hx (Set.right_mem_Icc.2 zero_le_one) hl0 (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul, mul_one, hg.one] at h
  have hy' : l * x + (1 - l) = y := by linarith
  rw [hy'] at h
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (hg.le_one x hx))]

theorem IsTradeoff.mapsTo {g : ℝ → ℝ} (hg : IsTradeoff g) : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1) := by
  exact fun b hb => ⟨hb.1.trans (hg.le_self hb), hg.le_one b hb⟩

theorem IsTradeoff.iterate_mem {g : ℝ → ℝ} (hg : IsTradeoff g) (k : ℕ) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    g^[k] b ∈ Set.Icc (0 : ℝ) 1 := by
  exact hg.mapsTo.iterate k hb

/-- The curve of `(ε, δ)`-differential privacy in both directions: `1 - f` for the trade-off function
`f x = max 0 (max (1 - δ - e^ε x) (e^(-ε) (1 - δ - x)))`. -/
noncomputable def approxCurve (ε δ : ℝ) (x : ℝ) : ℝ :=
  min 1 (min (Real.exp ε * x + δ) (1 - Real.exp (-ε) * (1 - δ - x)))

theorem isTradeoff_approxCurve {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsTradeoff (approxCurve ε δ) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hF : 0 < Real.exp (-ε) := Real.exp_pos _
  have hEF : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hF1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold approxCurve
  generalize Real.exp ε = E at *
  generalize Real.exp (-ε) = F at *
  refine ⟨⟨convex_Icc 0 1, ?_⟩, ?_, fun b _ => min_le_left _ _, ?_, ?_⟩
  · -- a minimum of affine functions is concave
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hx1 := min_le_left 1 (min (E * x + δ) (1 - F * (1 - δ - x)))
    have hx2 := (min_le_right 1 (min (E * x + δ) (1 - F * (1 - δ - x)))).trans (min_le_left _ _)
    have hx3 := (min_le_right 1 (min (E * x + δ) (1 - F * (1 - δ - x)))).trans (min_le_right _ _)
    have hy1 := min_le_left 1 (min (E * y + δ) (1 - F * (1 - δ - y)))
    have hy2 := (min_le_right 1 (min (E * y + δ) (1 - F * (1 - δ - y)))).trans (min_le_left _ _)
    have hy3 := (min_le_right 1 (min (E * y + δ) (1 - F * (1 - δ - y)))).trans (min_le_right _ _)
    generalize min 1 (min (E * x + δ) (1 - F * (1 - δ - x))) = u at *
    generalize min 1 (min (E * y + δ) (1 - F * (1 - δ - y))) = v at *
    obtain rfl : b = 1 - a := by linarith
    refine le_min ?_ (le_min ?_ ?_)
    · linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
    · linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
    · linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]
  · refine le_min zero_le_one (le_min (by linarith) ?_)
    nlinarith [mul_nonneg hF.le hδ]
  · refine min_eq_left (le_min (by linarith) ?_)
    nlinarith [mul_nonneg hF.le hδ]
  · intro b hb
    have hy2 := (min_le_right 1 (min (E * b + δ) (1 - F * (1 - δ - b)))).trans (min_le_left _ _)
    have hy3 := (min_le_right 1 (min (E * b + δ) (1 - F * (1 - δ - b)))).trans (min_le_right _ _)
    generalize min 1 (min (E * b + δ) (1 - F * (1 - δ - b))) = y at *
    have hE0 : 0 ≤ E := by linarith
    refine le_min (by linarith [hb.1]) (le_min ?_ ?_)
    · have h := mul_le_mul_of_nonneg_left hy3 hE0
      have h' : E * (F * (1 - δ - b)) = 1 - δ - b := by rw [← mul_assoc, hEF, one_mul]
      linarith
    · have h := mul_le_mul_of_nonneg_left hy2 hF.le
      have h' : F * (E * b) = b := by rw [← mul_assoc, mul_comm F E, hEF, one_mul]
      linarith

/-- For two laws, the guarantee `approxCurve ε δ` in both directions is the usual `(ε, δ)` condition in both directions. -/
theorem curveClose_approxCurve_iff {Ω : Type*} [Fintype Ω] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {P Q : Ω → ℝ} (hP : IsLaw P)
    (hQ : IsLaw Q) :
    CurveClose (approxCurve ε δ) P Q ↔
      ∀ A : Finset Ω, ∑ ω ∈ A, P ω ≤ Real.exp ε * ∑ ω ∈ A, Q ω + δ ∧ ∑ ω ∈ A, Q ω ≤ Real.exp ε * ∑ ω ∈ A, P ω + δ := by
  classical
  have hF : 0 < Real.exp (-ε) := Real.exp_pos _
  have hEF : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  -- one direction of the guarantee, from the `(ε, δ)` condition for the complement event
  have key : ∀ {P Q : Ω → ℝ}, IsLaw P → IsLaw Q →
      (∀ A : Finset Ω, ∑ ω ∈ A, P ω ≤ Real.exp ε * ∑ ω ∈ A, Q ω + δ) →
      (∀ A : Finset Ω, ∑ ω ∈ A, Q ω ≤ Real.exp ε * ∑ ω ∈ A, P ω + δ) →
      CurveLE (approxCurve ε δ) P Q := by
    intro P Q hP hQ h1 h2 A
    have hPc : ∑ ω ∈ A, P ω + ∑ ω ∈ Aᶜ, P ω = 1 := by rw [Finset.sum_add_sum_compl, hP.2]
    have hQc : ∑ ω ∈ A, Q ω + ∑ ω ∈ Aᶜ, Q ω = 1 := by rw [Finset.sum_add_sum_compl, hQ.2]
    have hPn : 0 ≤ ∑ ω ∈ Aᶜ, P ω := Finset.sum_nonneg fun ω _ => hP.1 ω
    refine le_min (by linarith) (le_min (h1 A) ?_)
    have h := mul_le_mul_of_nonneg_left (h2 Aᶜ) hF.le
    have h' : Real.exp (-ε) * (Real.exp ε * ∑ ω ∈ Aᶜ, P ω) = ∑ ω ∈ Aᶜ, P ω := by
      rw [← mul_assoc, mul_comm (Real.exp (-ε)), hEF, one_mul]
    have h'' : 1 - δ - ∑ ω ∈ A, Q ω = ∑ ω ∈ Aᶜ, Q ω - δ := by linarith
    rw [h'', mul_sub]
    linarith
  constructor
  · intro h A
    exact ⟨(h.1 A).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (h.2 A).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  · intro h
    exact ⟨key hP hQ (fun A => (h A).1) fun A => (h A).2,
      key hQ hP (fun A => (h A).2) fun A => (h A).1⟩

/-! ### Lists -/

theorem hit_nonneg {P : Finset Z → ℝ} (hP : IsLaw P) (z : Z) : 0 ≤ hit P z := by
  exact Finset.sum_nonneg fun S _ => by split_ifs <;> [exact hP.1 S; exact le_rfl]

theorem hit_le_one {P : Finset Z → ℝ} (hP : IsLaw P) (z : Z) : hit P z ≤ 1 := by
  rw [← hP.2]
  exact Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact hP.1 S]

/-- The inclusion probabilities of a random list with at most `m` entries are feasible. -/
theorem hit_feasible {P : Finset Z → ℝ} (hP : IsLaw P) {m : ℕ} (hm : Budget m P) : Feasible m (hit P) := by
  refine ⟨fun z => ⟨hit_nonneg hP z, hit_le_one hP z⟩, ?_⟩
  unfold hit
  rw [Finset.sum_comm]
  calc ∑ S : Finset Z, ∑ z, (if z ∈ S then P S else 0) = ∑ S : Finset Z, (S.card : ℝ) * P S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S : Finset Z, (m : ℝ) * P S := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases h : P S = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm S h) (hP.1 S)
    _ = m := by rw [← Finset.mul_sum, hP.2, mul_one]

theorem hit_le_of_curveLE {g : ℝ → ℝ} {P Q : Finset Z → ℝ} (h : CurveLE g P Q) (z : Z) : hit P z ≤ g (hit Q z) := by
  have := h (univ.filter fun S => z ∈ S)
  rwa [Finset.sum_filter, Finset.sum_filter] at this

/-! ### The upper bound -/

/-- `k` copies of one secret: the probability that the list contains it is at most the `k`-fold iterate of `g`. -/
theorem hit_replicate_le {g : ℝ → ℝ} (hg : IsTradeoff g) {m : ℕ} {M : Multiset Z → Finset Z → ℝ} (hM : IsMechanism g m M)
    (D₀ : Multiset Z) (k : ℕ) (z : Z) : hit (M (Multiset.replicate k z + D₀)) z ≤ g^[k] (hit (M D₀) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, Function.iterate_succ_apply']
    refine (hit_le_of_curveLE (hM.close _ z).1 z).trans ?_
    exact hg.monotoneOn ⟨hit_nonneg (hM.law _) z, hit_le_one (hM.law _) z⟩
      (hg.iterate_mem k ⟨hit_nonneg (hM.law _) z, hit_le_one (hM.law _) z⟩) ih

/-- **The upper bound for each prior.** The probability that the attacker wins is at most `∑ z, π z * g^[k] (a z)`, where
`a = hit (M D₀)` is feasible. -/
theorem ext_le {g : ℝ → ℝ} (hg : IsTradeoff g) {π : Z → ℝ} (hπ : ∀ z, 0 ≤ π z) {m : ℕ} {M : Multiset Z → Finset Z → ℝ}
    (hM : IsMechanism g m M) (D₀ : Multiset Z) (k : ℕ) :
    Feasible m (hit (M D₀)) ∧ ext π M D₀ k ≤ ∑ z, π z * g^[k] (hit (M D₀) z) := by
  exact ⟨hit_feasible (hM.law _) (hM.budget _), Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (hit_replicate_le hg hM D₀ k z) (hπ z)⟩

/-- The upper bound for a general output space, in the language of `Indist`: `Q` is the law of the released model without the
record, `P z` is the law with the secret `z`, and `Λ` is the attacker. -/
theorem measure_ext_le {Ω : Type*} [MeasurableSpace Ω] (c : Curve) (π : Z → ℝ≥0∞) (Q : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure Q] (P : Z → MeasureTheory.Measure Ω) (h : ∀ z, Indist c Q (P z)) (Λ : Ω → Finset Z)
    (hΛ : ∀ S, MeasurableSet (Λ ⁻¹' {S})) (m : ℕ) (hm : ∀ ω, (Λ ω).card ≤ m) :
    ∑ z, π z * P z {ω | z ∈ Λ ω} ≤ ∑ z, π z * c (Q {ω | z ∈ Λ ω}) ∧ ∑ z, Q {ω | z ∈ Λ ω} ≤ m := by
  have hS : ∀ z, MeasurableSet {ω | z ∈ Λ ω} := by
    intro z
    have : {ω | z ∈ Λ ω} = ⋃ T ∈ {T : Finset Z | z ∈ T}, Λ ⁻¹' {T} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun T _ => hΛ T
  refine ⟨Finset.sum_le_sum fun z _ => by gcongr; exact h z (hS z), ?_⟩
  -- the sum of the probabilities is the mean of the number of entries
  calc ∑ z, Q {ω | z ∈ Λ ω}
      = ∑ z, ∫⁻ ω, ({ω | z ∈ Λ ω} : Set Ω).indicator 1 ω ∂Q :=
        Finset.sum_congr rfl fun z _ => (MeasureTheory.lintegral_indicator_one (hS z)).symm
    _ = ∫⁻ ω, ∑ z, ({ω | z ∈ Λ ω} : Set Ω).indicator 1 ω ∂Q :=
        (MeasureTheory.lintegral_finsetSum _ fun z _ => measurable_one.indicator (hS z)).symm
    _ ≤ ∫⁻ _, (m : ℝ≥0∞) ∂Q := by
        refine MeasureTheory.lintegral_mono fun ω => ?_
        have : ∑ z, ({ω | z ∈ Λ ω} : Set Ω).indicator (1 : Ω → ℝ≥0∞) ω = ((Λ ω).card : ℝ≥0∞) := by
          simp [Set.indicator_apply]
        rw [this]
        exact Nat.cast_le.2 (hm ω)
    _ = m := by simp

/-! ### The best allocation -/

/-- A sufficient condition for the best allocation (the Lagrange condition): `a'` uses the whole budget, and `π z` times a slope of
`g` at `a' z` is the same number `lam ≥ 0` for each `z`. The statement does not ask that `a'` is feasible; to call `a'` the best
allocation, show `0 ≤ a' z ≤ 1` separately. -/
theorem alloc_le_of_slope {g : ℝ → ℝ} {π : Z → ℝ} (hπ : ∀ z, 0 ≤ π z) {m : ℕ} {a a' : Z → ℝ} (ha : Feasible m a)
    (hsum : ∑ z, a' z = m) {s : Z → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hslope : ∀ z, ∀ y ∈ Set.Icc (0 : ℝ) 1, g y ≤ g (a' z) + s z * (y - a' z)) (hstat : ∀ z, π z * s z = lam) :
    ∑ z, π z * g (a z) ≤ ∑ z, π z * g (a' z) := by
  have h1 : ∀ z, π z * g (a z) ≤ π z * g (a' z) + lam * (a z - a' z) := by
    intro z
    have := mul_le_mul_of_nonneg_left (hslope z (a z) (ha.1 z)) (hπ z)
    rw [← hstat z]
    linarith
  have h2 := Finset.sum_le_sum fun z (_ : z ∈ univ) => h1 z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum] at h2
  linarith [mul_nonneg hlam (sub_nonneg.2 ha.2)]

end Extraction

end DPLean
