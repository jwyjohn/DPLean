import DPLean.Extraction.Attain
import DPLean.Extraction.Replace

/-!
# Extraction: the maximum is attained; two completions for replace-one adjacency and discovery

* `IsTradeoff.continuousOn`: the five conditions of `IsTradeoff` give continuity on `[0, 1]`.
* `exists_isGreatest_ext`: for each number `k` of copies there is a feasible allocation `a` for which
  `∑ z, π z * g^[k] (a z)` is the greatest extraction risk over all mechanisms and all backgrounds. (`upperBounds_ext_eq` gives the
  equality of the upper bounds; here compactness gives a maximum.)
* `replace_uniform_le_of_budget`: the sharp condition for the uniform prior is necessary for lists with at most `m` entries (the
  theorem `replace_uniform_le` needs exactly `m` entries). `replace_uniform_iff`: the condition is necessary and sufficient.
* `discoverable_uniform_iff`: each nonempty list with at most `1 / q₀` entries is exactly the set of discoverable secrets of the
  uniform law on the list.
-/

open Finset

namespace DPLean

namespace Extraction

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A curve with the five conditions of `IsTradeoff` is continuous on `[0, 1]`. -/
theorem IsTradeoff.continuousOn {g : ℝ → ℝ} (hg : IsTradeoff g) : ContinuousOn g (Set.Icc 0 1) := by
  intro b hb
  rcases eq_or_lt_of_le hb.1 with h0 | h0
  · -- the point `0`: a jump contradicts the symmetry
    subst h0
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    have hup : ∃ δ > 0, ∀ c ∈ Set.Icc (0 : ℝ) 1, c < δ → g c < g 0 + η := by
      rcases lt_or_ge 1 (g 0 + η) with h1 | h1
      · exact ⟨1, one_pos, fun c hc _ => (hg.le_one c hc).trans_lt h1⟩
      have hy : 1 - g 0 - η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hg.nonneg]⟩
      refine ⟨1 - g (1 - g 0 - η), ?_, fun c hc hcd => ?_⟩
      · by_contra hcon
        have h2 : g (1 - g 0 - η) = 1 := le_antisymm (hg.le_one _ hy) (by linarith)
        have h3 := hg.symm _ hy
        rw [h2, sub_self] at h3
        linarith
      · by_contra hcon
        have hgc := hg.mapsTo hc
        have h2 := hg.monotoneOn (a := 1 - g c) ⟨by linarith [hgc.2], by linarith [hgc.1]⟩ hy
          (by linarith)
        linarith [hg.symm c hc]
    obtain ⟨δ, hδ, h⟩ := hup
    refine ⟨δ, hδ, fun {c} hc hcd => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1] at hcd
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hg.monotoneOn hz hc hc.1))]
    linarith [h c hc hcd]
  rcases eq_or_lt_of_le hb.2 with h1 | h1
  · -- the point `1`: `c ≤ g c ≤ 1`
    subst h1
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    refine ⟨η, hη, fun {c} hc hcd => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hc.2)] at hcd
    rw [Real.dist_eq, hg.one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hg.le_one c hc))]
    linarith [hg.le_self hc]
  · -- the interior: concavity
    have h := (hg.concave.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)).continuousOn isOpen_Ioo
    exact (h.continuousAt (Ioo_mem_nhds h0 h1)).continuousWithinAt

/-- **The maximum is attained.** For each `k` there is a feasible allocation whose value is the greatest extraction risk. -/
theorem exists_isGreatest_ext {g : ℝ → ℝ} (hg : IsTradeoff g) {π : Z → ℝ} (hπ : ∀ z, 0 ≤ π z) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∃ a : Z → ℝ, Feasible m a ∧
      IsGreatest {x : ℝ | ∃ (M : Multiset Z → Finset Z → ℝ) (D₀ : Multiset Z), IsMechanism g m M ∧ x = ext π M D₀ k}
        (∑ z, π z * g^[k] (a z)) := by
  have hK : IsCompact {a : Z → ℝ | Feasible m a} := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Z => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have h2 : IsClosed {a : Z → ℝ | ∑ z, a z ≤ m} := isClosed_le (by fun_prop) continuous_const
    convert h1.inter_right h2 using 1
    ext a
    simp only [Feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_imp_iff,
      Set.mem_Icc]
  have hne : {a : Z → ℝ | Feasible m a}.Nonempty := ⟨fun _ => 0, by simp [Feasible]⟩
  have hcont : ContinuousOn (fun a : Z → ℝ => ∑ z, π z * g^[k] (a z)) {a | Feasible m a} := by
    refine continuousOn_finsetSum _ fun z _ => continuousOn_const.mul ?_
    exact (hg.continuousOn.iterate hg.mapsTo k).comp (continuous_apply z).continuousOn
      fun a ha => ha.1 z
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨a, ha, ?_, ?_⟩
  · obtain ⟨M, hM, -, hk⟩ := exists_mechanism hg hm ha
    exact ⟨M, 0, hM, by simp only [ext, add_zero, hk]⟩
  · rw [upperBounds_ext_eq hg hπ hm k]
    rintro _ ⟨a', ha', rfl⟩
    exact hmax ha'

/-- The sharp condition for the uniform prior, for lists with at most `m` entries. -/
theorem replace_uniform_le_of_budget {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g) (hmono : MonotoneOn g (Set.Icc 0 1))
    {m : ℕ} (hmN : m < Fintype.card Z) {P : Z → Finset Z → ℝ} (hP : ∀ z, IsLaw (P z)) (hm : ∀ z S, P z S ≠ 0 → S.card ≤ m)
    (h : ∀ z z', CurveLE g (P z) (P z')) {x : ℝ} (hx : x = ∑ z, hit (P z) z / Fintype.card Z) :
    x * (Fintype.card Z - m) / (Fintype.card Z - 1) ≤ g (m * (1 - x) / (Fintype.card Z - 1)) := by
  rcases Nat.lt_or_ge (Fintype.card Z) 2 with hN | hN
  · -- one secret: both sides are divisions by zero
    have h1 : Fintype.card Z = 1 := by omega
    obtain ⟨z⟩ : Nonempty Z := Fintype.card_pos_iff.1 (by omega)
    have := h z z ∅
    simpa [h1] using this
  -- add entries to each list until it has exactly `m` entries
  have hex : ∀ S : Finset Z, ∃ T, S ⊆ T ∧ (S.card ≤ m → T.card = m) := by
    intro S
    by_cases hS : S.card ≤ m
    · obtain ⟨T, h1, h2⟩ := Finset.exists_superset_card_eq hS hmN.le
      exact ⟨T, h1, fun _ => h2⟩
    · exact ⟨S, subset_rfl, fun h => absurd h hS⟩
  choose pad hsub hpad using hex
  have hev : ∀ z (A : Finset (Finset Z)), ∑ T ∈ A, ∑ S with pad S = T, P z S =
      ∑ S with pad S ∈ A, P z S := by
    intro z A
    simp only [sum_filter]
    rw [sum_comm]
    simp
  have hP' : ∀ z, IsLaw fun T => ∑ S with pad S = T, P z S := by
    refine fun z => ⟨fun T => sum_nonneg fun S _ => (hP z).1 S, ?_⟩
    rw [hev z univ]
    simpa using (hP z).2
  have hm' : ∀ z T, ∑ S with pad S = T, P z S ≠ 0 → T.card = m := by
    intro z T hT
    obtain ⟨S, hS, hS0⟩ := exists_ne_zero_of_sum_ne_zero hT
    rw [← (mem_filter.1 hS).2]
    exact hpad S (hm z S hS0)
  have h' : ∀ z z', CurveLE g (fun T => ∑ S with pad S = T, P z S)
      (fun T => ∑ S with pad S = T, P z' S) := by
    intro z z' A
    rw [hev z A, hev z' A]
    exact h z z' _
  have hhit : ∀ z, hit (P z) z ≤ hit (fun T => ∑ S with pad S = T, P z S) z := by
    intro z
    have e : hit (fun T => ∑ S with pad S = T, P z S) z = ∑ S with z ∈ pad S, P z S := by
      have := hev z (univ.filter fun T => z ∈ T)
      rw [sum_filter] at this
      simpa [hit] using this
    rw [e, hit, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => (hP z).1 S
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact hsub S hS
  have key := replace_uniform_le hg hmono hmN hP' hm' h' rfl
  have hN0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast (by omega : 0 < Fintype.card Z)
  have hN1 : (0 : ℝ) < Fintype.card Z - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hN
    linarith
  have hmN1 : (m : ℝ) ≤ Fintype.card Z - 1 := by
    have : (m : ℝ) + 1 ≤ Fintype.card Z := by exact_mod_cast hmN
    linarith
  have hx0 : 0 ≤ x := hx ▸ sum_nonneg fun z _ => div_nonneg (hit_nonneg (hP z) z) hN0.le
  have hxx : x ≤ ∑ z, hit (fun T => ∑ S with pad S = T, P z S) z / Fintype.card Z :=
    hx ▸ sum_le_sum fun z _ => div_le_div_of_nonneg_right (hhit z) hN0.le
  have hx1 : ∑ z, hit (fun T => ∑ S with pad S = T, P z S) z / Fintype.card Z ≤ 1 := by
    rw [← sum_div, div_le_one hN0]
    calc _ ≤ ∑ _z : Z, (1 : ℝ) := sum_le_sum fun z _ => hit_le_one (hP' z) z
      _ = Fintype.card Z := by simp
  generalize ∑ z, hit (fun T => ∑ S with pad S = T, P z S) z / Fintype.card Z = x' at key hxx hx1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmem : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      m * (1 - y) / (Fintype.card Z - 1) ∈ Set.Icc (0 : ℝ) 1 := by
    intro y h0 h1
    refine ⟨div_nonneg (mul_nonneg hm0 (by linarith)) hN1.le, (div_le_one hN1).2 ?_⟩
    nlinarith
  -- the left side increases in the risk, the right side decreases
  refine le_trans ?_ (key.trans (hmono (hmem x' (hx0.trans hxx) hx1) (hmem x hx0 (hxx.trans hx1)) ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxx (by linarith)) hN1.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm0) hN1.le

/-- **Replace-one adjacency, uniform prior: the exact condition.** For `1 ≤ m < N`, a risk `x` with `m / N ≤ x ≤ 1` is the risk of a
mechanism with lists of at most `m` entries if and only if `x (N - m) / (N - 1) ≤ g (m (1 - x) / (N - 1))`. -/
theorem replace_uniform_iff {g : ℝ → ℝ} (hg : IsTradeoff g) {m : ℕ} (hm : 1 ≤ m) (hmN : m < Fintype.card Z) {x : ℝ}
    (hx : (m : ℝ) / Fintype.card Z ≤ x) (hx1 : x ≤ 1) :
    (∃ P : Z → Finset Z → ℝ, (∀ z, IsLaw (P z)) ∧ (∀ z S, P z S ≠ 0 → S.card ≤ m) ∧ (∀ z z', CurveLE g (P z) (P z')) ∧
        x = ∑ z, hit (P z) z / Fintype.card Z)
      ↔ x * (Fintype.card Z - m) / (Fintype.card Z - 1) ≤ g (m * (1 - x) / (Fintype.card Z - 1)) := by
  constructor
  · rintro ⟨P, hP, hb, h, hxP⟩
    exact replace_uniform_le_of_budget hg.concave hg.monotoneOn hmN hP hb h hxP
  · intro h
    obtain ⟨P, hP, hb, hc, hh⟩ := exists_replace_uniform hg hm hmN hx hx1 h
    refine ⟨P, hP, fun z S hS => (hb z S hS).le, hc, ?_⟩
    have hN0 : (Fintype.card Z : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card Z ≠ 0)
    simp only [hh, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- Each nonempty list with at most `1 / q₀` entries is exactly the set of discoverable secrets of the uniform law on the list. -/
theorem discoverable_uniform_iff {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (S : Finset Z) (hS : S.Nonempty)
    (hcard : (S.card : ℝ) * (1 - (1 - p) ^ (1 / (n : ℝ))) ≤ 1) :
    IsLaw (fun y => if y ∈ S then 1 / (S.card : ℝ) else 0) ∧
      ∀ z, Discoverable n p (fun y => if y ∈ S then 1 / (S.card : ℝ) else 0) z ↔ z ∈ S := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  refine ⟨⟨fun y => ?_, ?_⟩, fun z => ⟨fun h => ?_, discoverable_uniform hn hp hp1 S hS hcard z⟩⟩
  · dsimp only
    split_ifs <;> positivity
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel hc]
  · by_contra hz
    simp only [Discoverable, hz, ite_false, sub_zero, one_pow, sub_self] at h
    linarith

end Extraction

end DPLean
