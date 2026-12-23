import Mathlib

/-!
# Private multi-sampling over a finite alphabet: the best accuracy in total variation

One user has a probability law `P` on `k` symbols (for example the empirical law of the records of one patient, or a private model with
`k` possible answers). An `ε`-LDP sampler releases `m` symbols. The released symbols can depend on each other. The joint law of the `m`
symbols must be near to `P^m`. The accuracy `a` is an upper bound for the total variation distance between these two laws.

Asoodeh, *The Role of Dependence in Locally Private Multi-Sampling* (arXiv 2612.00407, Section 4), gives an upper bound for the best
accuracy (from the normalized maximum likelihood law) and the optimal scaling of `ε` for large `m`. The paper says that the exact value
for a finite alphabet is not characterized. Its Remark 4.5 gives the exact value `1 / 2` for `m = k = 2` and `ε = 0`. Rudd (Zenodo 25167006,
December 2026) also reduces the problem to one common measure (Lemma 2.1) and gives the exact error for `m = 3`, `k = 2` and the sharp
asymptotic constant.

* `privateSampler_iff`: let `ε ≥ 0` and `0 ≤ a ≤ 1`, let the output space be finite, and let the family of the target laws contain a
  point mass. Then a sampler with the accuracy `a` exists if and only if there is one common envelope `u`. The envelope is a nonnegative
  vector with the total mass at most `1 + (e^ε - 1) a`, and each target law exceeds `u` by at most `a` in total. So the two-sided privacy
  condition becomes a one-sided condition. The one-sided quantity is known from channel simulation (smooth max-information).
* `sampler_risk_lower`: the lower bound `(C - 1) / (e^ε + N - 1)`. Here `C` is the Shtarkov sum, and `N` is the number of types.
* `sampler_risk_exact`: a sampler attains this bound if `e^ε ≥ (2 m + 1) N²`.
* `sampler_risk_two_two`: for `m = k = 2` the exact value is `3 / (2 (e^ε + 2))` for each `ε ≥ 0`.

**Measurability.** In the paper a sampler is a Markov kernel, so its output law is measurable in the input. The definition `PrivateSampler`
does not contain this condition. The definition `MeasurablePrivateSampler` contains it. The theorem `PrivateSampler.exists_measurable` shows
that the condition does not change the best accuracy, if the target laws are measurable in the input and contain a point mass. The theorems
`sampler_risk_exact_measurable` and `sampler_risk_two_two_measurable` give the exact values for measurable samplers. The lower bound
applies to measurable samplers by `MeasurablePrivateSampler.privateSampler`.
-/

open Finset

namespace DPLean

/-- A probability vector. -/
def IsLaw {Y : Type*} [Fintype Y] (p : Y → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- The total mass of `p` above `u`. For two probability vectors it is the total variation distance. -/
noncomputable def excess {Y : Type*} [Fintype Y] (p u : Y → ℝ) : ℝ := ∑ y, max (p y - u y) 0

/-- There is an `ε`-LDP sampler for the family `P` of target laws with the accuracy `a`. Its output law for the input `θ` is `M θ`, and
the excess of `P θ` above `M θ` is at most `a`. If `P θ` is a probability vector, this excess is the total variation distance.
Measurability in `θ` is not a part of this definition; see `MeasurablePrivateSampler`. -/
def PrivateSampler {Θ Y : Type*} [Fintype Y] (P : Θ → Y → ℝ) (ε a : ℝ) : Prop :=
  ∃ M : Θ → Y → ℝ, (∀ θ, IsLaw (M θ)) ∧ (∀ θ θ' y, M θ y ≤ Real.exp ε * M θ' y) ∧ ∀ θ, excess (P θ) (M θ) ≤ a

/-- The excess decreases when the envelope increases. -/
private lemma excess_anti {Y : Type*} [Fintype Y] (p : Y → ℝ) {u v : Y → ℝ} (h : ∀ y, u y ≤ v y) :
    excess p v ≤ excess p u :=
  sum_le_sum fun y _ => max_le_max (by linarith [h y]) le_rfl

/-- The excess on a subset is at most the total excess. -/
private lemma sum_sub_le_excess {Y : Type*} [Fintype Y] (p u : Y → ℝ) (S : Finset Y) :
    ∑ y ∈ S, (p y - u y) ≤ excess p u :=
  (sum_le_sum fun _ _ => le_max_left _ (0 : ℝ)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => le_max_right _ _)

/-- For two vectors with the same total mass the excess is symmetric. -/
private lemma excess_comm {Y : Type*} [Fintype Y] {p q : Y → ℝ} (h : ∑ y, p y = ∑ y, q y) :
    excess p q = excess q p := by
  have : excess p q - excess q p = ∑ y, (p y - q y) := by
    rw [excess, excess, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases le_total (p y) (q y) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [sum_sub_distrib, h, sub_self] at this
  linarith

/-- The point with the mass one on the segment from `v` to `w`. When both masses are equal, the value is `v`. -/
private noncomputable def massMix {Y : Type*} [Fintype Y] (v w : Y → ℝ) (y : Y) : ℝ :=
  v y + (1 - ∑ z, v z) / (∑ z, w z - ∑ z, v z) * (w y - v y)

/-- If `v ≤ w`, the mass of `v` is at most one, and the mass of `w` is at least one, then `massMix v w` is between `v` and `w` and
has the mass one. -/
private lemma massMix_spec {Y : Type*} [Fintype Y] {v w : Y → ℝ} (h : ∀ y, v y ≤ w y)
    (hv : ∑ y, v y ≤ 1) (hw : 1 ≤ ∑ y, w y) :
    (∀ y, v y ≤ massMix v w y) ∧ (∀ y, massMix v w y ≤ w y) ∧ ∑ y, massMix v w y = 1 := by
  rcases (hv.trans hw).eq_or_lt with he | hlt
  · have h1 : massMix v w = v := funext fun y => by rw [massMix, he, sub_self, div_zero, zero_mul, add_zero]
    rw [h1]
    exact ⟨fun _ => le_rfl, h, by linarith⟩
  have hd : 0 < ∑ y, w y - ∑ y, v y := by linarith
  simp only [massMix]
  set c := (1 - ∑ y, v y) / (∑ y, w y - ∑ y, v y) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hd.le
  have hc1 : c ≤ 1 := (div_le_one hd).2 (by linarith)
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · nlinarith [h y]
  · nlinarith [h y]
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hc, div_mul_cancel₀ _ hd.ne']; ring

/-- If `v` and `w` depend on a parameter in a measurable way, then `massMix v w` does also. -/
private lemma measurable_massMix {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y] {v w : Θ → Y → ℝ}
    (hv : ∀ y, Measurable fun θ => v θ y) (hw : ∀ y, Measurable fun θ => w θ y) (y : Y) :
    Measurable fun θ => massMix (v θ) (w θ) y := by
  have h1 : Measurable fun θ => ∑ z, v θ z := Finset.measurable_sum _ fun z _ => hv z
  have h2 : Measurable fun θ => ∑ z, w θ z := Finset.measurable_sum _ fun z _ => hw z
  exact (hv y).add (((measurable_const.sub h1).div (h2.sub h1)).mul ((hw y).sub (hv y)))

/-- The target law `p` after the clip to the band from `l` to `u`. -/
private noncomputable def clip {Y : Type*} (l u p : Y → ℝ) (y : Y) : ℝ := max (l y) (min (p y) (u y))

/-- The output law for the target law `p`: clip `p` to the band from `l` to `u`. If the mass is then at most one, move to `u`.
If the mass is more than one, move to `l`. Stop at the mass one. -/
private noncomputable def bandLaw {Y : Type*} [Fintype Y] (l u p : Y → ℝ) : Y → ℝ :=
  if ∑ y, clip l u p y ≤ 1 then massMix (clip l u p) u else massMix l (clip l u p)

/-- If each coordinate of the target law is measurable in the parameter, then each coordinate of the output law is also. -/
private lemma measurable_bandLaw {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y] (l u : Y → ℝ) {P : Θ → Y → ℝ}
    (hP : ∀ y, Measurable fun θ => P θ y) (y : Y) : Measurable fun θ => bandLaw l u (P θ) y := by
  have hQ : ∀ z, Measurable fun θ => clip l u (P θ) z := fun z =>
    measurable_const.max ((hP z).min measurable_const)
  have hc : MeasurableSet {θ | ∑ z, clip l u (P θ) z ≤ 1} :=
    measurableSet_le (Finset.measurable_sum _ fun z _ => hQ z) measurable_const
  have h1 : (fun θ => bandLaw l u (P θ) y) = fun θ =>
      if ∑ z, clip l u (P θ) z ≤ 1 then massMix (clip l u (P θ)) u y else massMix l (clip l u (P θ)) y := by
    funext θ
    rw [bandLaw]
    split_ifs <;> rfl
  rw [h1]
  have h2 := measurable_massMix (w := fun _ => u) hQ (fun _ => measurable_const) y
  have h3 := measurable_massMix (v := fun _ => l) (fun _ => measurable_const) hQ y
  exact h2.ite hc h3

/-- **From one envelope to a sampler.** A common upper envelope `u₀` gives a band from `l` to `u`. The laws `bandLaw l u (P θ)` are an
`ε`-LDP sampler with the accuracy `a`. -/
private lemma exists_band {Θ Y : Type*} [Fintype Y] [DecidableEq Y] {P : Θ → Y → ℝ} (hP : ∀ θ, IsLaw (P θ)) (y₀ : Y)
    {ε a : ℝ} (hε : 0 ≤ ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {u₀ : Y → ℝ} (hu0 : ∀ y, 0 ≤ u₀ y)
    (hex0 : ∀ θ, excess (P θ) u₀ ≤ a) (hmass0 : ∑ y, u₀ y ≤ 1 + (Real.exp ε - 1) * a) :
    ∃ l u : Y → ℝ, (∀ θ, IsLaw (bandLaw l u (P θ))) ∧
      (∀ θ θ' y, bandLaw l u (P θ) y ≤ Real.exp ε * bandLaw l u (P θ') y) ∧
      ∀ θ, excess (P θ) (bandLaw l u (P θ)) ≤ a := by
  have hb : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hb0 : 0 < Real.exp ε := Real.exp_pos ε
  -- enlarge the envelope to the exact mass
  obtain ⟨u, hu, hex, hmass⟩ : ∃ u : Y → ℝ, (∀ y, 0 ≤ u y) ∧ (∀ θ, excess (P θ) u ≤ a) ∧
      ∑ y, u y = 1 + (Real.exp ε - 1) * a := by
    set r := 1 + (Real.exp ε - 1) * a - ∑ y, u₀ y with hr
    have hr0 : 0 ≤ r := by linarith
    have hs : ∀ y, 0 ≤ (Pi.single y₀ r : Y → ℝ) y := fun y => by
      by_cases h : y = y₀
      · subst h; simpa using hr0
      · simp [h]
    refine ⟨fun y => u₀ y + (Pi.single y₀ r : Y → ℝ) y, fun y => add_nonneg (hu0 y) (hs y),
      fun θ => (excess_anti _ fun y => by linarith [hs y]).trans (hex0 θ), ?_⟩
    rw [sum_add_distrib, sum_pi_single', ite_eq_left (mem_univ _)]; linarith
  set l : Y → ℝ := fun y => u y / Real.exp ε with hl
  have hl0 : ∀ y, 0 ≤ l y := fun y => div_nonneg (hu y) hb0.le
  have hlu : ∀ y, l y ≤ u y := fun y => div_le_self (hu y) hb
  have hul : ∀ y, u y = Real.exp ε * l y := fun y => by rw [hl]; field_simp
  have hlmass : Real.exp ε * ∑ y, l y = 1 + (Real.exp ε - 1) * a := by
    rw [mul_sum, ← hmass]; exact sum_congr rfl fun y _ => (hul y).symm
  have hl1 : ∑ y, l y ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 ha1)]
  have hu1 : 1 ≤ ∑ y, u y := by
    rw [hmass]; nlinarith [mul_nonneg (sub_nonneg.2 hb) ha0]
  -- the output law for one input
  have key : ∀ θ, (∀ y, l y ≤ bandLaw l u (P θ) y) ∧ (∀ y, bandLaw l u (P θ) y ≤ u y) ∧
      ∑ y, bandLaw l u (P θ) y = 1 ∧ excess (P θ) (bandLaw l u (P θ)) ≤ a := by
    intro θ
    -- the excess of the lower envelope
    have hD : excess l (P θ) ≤ a := by
      have h1 : Real.exp ε * excess l (P θ) + 1 ≤ ∑ y, u y + excess (P θ) u := by
        rw [excess, excess, mul_sum, ← sum_add_distrib, ← (hP θ).2, ← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        have hp := (hP θ).1 y
        rw [hul y]
        rcases le_total (l y) (P θ y) with h | h
        · rw [max_eq_right (by linarith : l y - P θ y ≤ 0)]
          linarith [le_max_left (P θ y - Real.exp ε * l y) 0]
        · rw [max_eq_left (by linarith : 0 ≤ l y - P θ y)]
          nlinarith [le_max_right (P θ y - Real.exp ε * l y) 0]
      have h2 := hex θ
      rw [hmass] at h1
      have h3 : Real.exp ε * excess l (P θ) ≤ Real.exp ε * a := by linarith
      exact le_of_mul_le_mul_left h3 hb0
    set Q : Y → ℝ := clip l u (P θ) with hQ
    have hlQ : ∀ y, l y ≤ Q y := fun y => le_max_left _ _
    have hQu : ∀ y, Q y ≤ u y := fun y => max_le (hlu y) (min_le_right _ _)
    by_cases hc : ∑ y, Q y ≤ 1
    · rw [show bandLaw l u (P θ) = massMix Q u from ite_eq_left hc]
      obtain ⟨h1, h2, h3⟩ := massMix_spec hQu hc hu1
      set M := massMix Q u
      refine ⟨fun y => (hlQ y).trans (h1 y), h2, h3, le_trans (sum_le_sum fun y _ => ?_) (hex θ)⟩
      have h4 : min (P θ y) (u y) ≤ M y := (le_max_right _ _).trans (h1 y)
      rcases le_total (P θ y) (u y) with h | h
      · rw [min_eq_left h] at h4
        rw [max_eq_right (by linarith)]; exact le_max_right _ _
      · rw [min_eq_right h] at h4
        exact max_le_max (by linarith) le_rfl
    · rw [show bandLaw l u (P θ) = massMix l Q from ite_eq_right hc]
      obtain ⟨h1, h2, h3⟩ := massMix_spec hlQ hl1 (not_le.1 hc).le
      set M := massMix l Q
      refine ⟨h1, fun y => (h2 y).trans (hQu y), h3, ?_⟩
      rw [excess_comm ((hP θ).2.trans h3.symm)]
      refine le_trans (sum_le_sum fun y _ => ?_) hD
      have h4 : M y ≤ max (l y) (P θ y) := (h2 y).trans (max_le_max le_rfl (min_le_left _ _))
      rcases le_total (l y) (P θ y) with h | h
      · rw [max_eq_right h] at h4
        rw [max_eq_right (by linarith)]; exact le_max_right _ _
      · rw [max_eq_left h] at h4
        exact max_le_max (by linarith) le_rfl
  refine ⟨l, u, fun θ => ⟨fun y => (hl0 y).trans ((key θ).1 y), (key θ).2.2.1⟩, fun θ θ' y => ?_,
    fun θ => (key θ).2.2.2⟩
  exact (((key θ).2.1 y).trans_eq (hul y)).trans (mul_le_mul_of_nonneg_left ((key θ').1 y) hb0.le)

/-- **Reduction to one envelope.** The envelope `u` can be less than a target law, and its mass can be different from one. The point mass
is necessary: the laws `(0.4, 0.6)` and `(0.6, 0.4)` have the sampler `(0.45, 0.55)`, `(0.55, 0.45)` with `a = 0.05` and `e^ε = 11 / 9`,
but each envelope for `a = 0.05` has at least the mass `1.1`, and `1 + (e^ε - 1) a < 1.02`. -/
theorem privateSampler_iff {Θ Y : Type*} [Fintype Y] [DecidableEq Y] {P : Θ → Y → ℝ} (hP : ∀ θ, IsLaw (P θ)) {θ₀ : Θ} {y₀ : Y}
    (h0 : P θ₀ = Pi.single y₀ 1) {ε a : ℝ} (hε : 0 ≤ ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    PrivateSampler P ε a ↔
      ∃ u : Y → ℝ, (∀ y, 0 ≤ u y) ∧ (∀ θ, excess (P θ) u ≤ a) ∧ ∑ y, u y ≤ 1 + (Real.exp ε - 1) * a := by
  have hb : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hb0 : 0 < Real.exp ε := Real.exp_pos ε
  constructor
  · rintro ⟨M, hM, hdp, hex⟩
    have : Nonempty Θ := ⟨θ₀⟩
    -- the lower envelope of all output laws
    set l : Y → ℝ := fun y => ⨅ θ, M θ y with hl
    have hbdd : ∀ y, BddBelow (Set.range fun θ => M θ y) := fun y =>
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact (hM θ).1 y⟩
    have hl0 : ∀ y, 0 ≤ l y := fun y => le_ciInf fun θ => (hM θ).1 y
    have hlM : ∀ θ y, l y ≤ M θ y := fun θ y => ciInf_le (hbdd y) θ
    have hMl : ∀ θ y, M θ y ≤ Real.exp ε * l y := fun θ y => by
      rw [← div_le_iff₀' hb0]
      exact le_ciInf fun θ' => (div_le_iff₀' hb0).2 (hdp θ θ' y)
    -- the mass of the lower envelope away from the point mass
    have hla : ∑ y ∈ univ.erase y₀, l y ≤ a := by
      refine le_trans ?_ (hex θ₀)
      rw [excess_comm ((hP θ₀).2.trans (hM θ₀).2.symm)]
      refine le_trans (sum_le_sum fun y hy => ?_) (sum_sub_le_excess _ _ (univ.erase y₀))
      rw [h0, Pi.single_eq_of_ne (ne_of_mem_erase hy), sub_zero]
      exact hlM θ₀ y
    refine ⟨fun y => if y = y₀ then min (Real.exp ε * l y) (1 - a) else Real.exp ε * l y,
      fun y => ?_, fun θ => ?_, ?_⟩
    · have := mul_nonneg hb0.le (hl0 y)
      dsimp only
      split_ifs
      · exact le_min this (by linarith)
      · exact this
    · by_cases hc : Real.exp ε * l y₀ ≤ 1 - a ∨ P θ y₀ ≤ 1 - a
      · refine le_trans (sum_le_sum fun y _ => ?_) (hex θ)
        have h1 := hMl θ y
        dsimp only
        split_ifs with hy
        · subst hy
          rcases hc with hc | hc
          · rw [min_eq_left hc]; exact max_le_max (by linarith) le_rfl
          · rcases le_total (Real.exp ε * l y) (1 - a) with h2 | h2
            · rw [min_eq_left h2]; exact max_le_max (by linarith) le_rfl
            · rw [min_eq_right h2, max_eq_right (by linarith : P θ y - (1 - a) ≤ 0)]
              exact le_max_right _ _
        · exact max_le_max (by linarith) le_rfl
      · push Not at hc
        have hs := (hP θ).2
        rw [← add_sum_erase _ _ (mem_univ y₀)] at hs
        rw [excess, ← add_sum_erase _ _ (mem_univ y₀)]
        have h1 : ∑ y ∈ univ.erase y₀, max (P θ y - if y = y₀ then min (Real.exp ε * l y) (1 - a)
            else Real.exp ε * l y) 0 ≤ ∑ y ∈ univ.erase y₀, P θ y := by
          refine sum_le_sum fun y hy => ?_
          rw [ite_eq_right (ne_of_mem_erase hy)]
          exact max_le (by linarith [mul_nonneg hb0.le (hl0 y)]) ((hP θ).1 y)
        rw [ite_eq_left rfl, min_eq_right hc.1.le, max_eq_left (by linarith [hc.2])]
        linarith
    · rw [← add_sum_erase _ _ (mem_univ y₀), ite_eq_left rfl]
      have h1 : ∑ y ∈ univ.erase y₀, (if y = y₀ then min (Real.exp ε * l y) (1 - a)
          else Real.exp ε * l y) = Real.exp ε * ∑ y ∈ univ.erase y₀, l y := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy)
      rw [h1]
      have h2 := min_le_right (Real.exp ε * l y₀) (1 - a)
      have h3 := mul_le_mul_of_nonneg_left hla hb0.le
      linarith
  · rintro ⟨u, hu, hex, hmass⟩
    obtain ⟨l, v, h⟩ := exists_band hP y₀ hε ha0 ha1 hu hex hmass
    exact ⟨fun θ => bandLaw l v (P θ), h⟩

/-- There is an `ε`-LDP sampler for the family `P` with the accuracy `a`, and its output law is measurable in the input. The output
space is finite, so such a sampler is the same as a Markov kernel from `Θ` to `Y` with these properties. -/
def MeasurablePrivateSampler {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y] (P : Θ → Y → ℝ) (ε a : ℝ) : Prop :=
  ∃ M : Θ → Y → ℝ, (∀ θ, IsLaw (M θ)) ∧ (∀ θ θ' y, M θ y ≤ Real.exp ε * M θ' y) ∧ (∀ θ, excess (P θ) (M θ) ≤ a) ∧
    ∀ y, Measurable fun θ => M θ y

/-- A measurable sampler is a sampler. -/
theorem MeasurablePrivateSampler.privateSampler {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y] {P : Θ → Y → ℝ} {ε a : ℝ}
    (h : MeasurablePrivateSampler P ε a) : PrivateSampler P ε a :=
  let ⟨M, h1, h2, h3, _⟩ := h
  ⟨M, h1, h2, h3⟩

/-- **A sampler can be measurable.** Assume that the target laws are measurable in the input and contain a point mass. If there is a
sampler with the accuracy `a`, then there is a measurable sampler with the same accuracy. -/
theorem PrivateSampler.exists_measurable {Θ Y : Type*} [MeasurableSpace Θ] [Fintype Y] [DecidableEq Y] {P : Θ → Y → ℝ}
    (hP : ∀ θ, IsLaw (P θ)) {θ₀ : Θ} {y₀ : Y} (h0 : P θ₀ = Pi.single y₀ 1) (hPm : ∀ y, Measurable fun θ => P θ y)
    {ε a : ℝ} (hε : 0 ≤ ε) (ha0 : 0 ≤ a) (h : PrivateSampler P ε a) : MeasurablePrivateSampler P ε a := by
  rcases le_total a 1 with ha1 | ha1
  · obtain ⟨u, hu, hex, hmass⟩ := (privateSampler_iff hP h0 hε ha0 ha1).1 h
    obtain ⟨l, v, h1, h2, h3⟩ := exists_band hP y₀ hε ha0 ha1 hu hex hmass
    exact ⟨fun θ => bandLaw l v (P θ), h1, h2, h3, measurable_bandLaw l v hPm⟩
  · -- the accuracy is trivial, so a constant output law is sufficient
    refine ⟨fun _ => P θ₀, fun _ => hP θ₀, fun _ _ y => ?_, fun θ => ?_, fun _ => measurable_const⟩
    · exact le_mul_of_one_le_left ((hP θ₀).1 y) (Real.one_le_exp hε)
    · refine le_trans (sum_le_sum fun y _ => ?_) ((hP θ).2.le.trans ha1)
      exact max_le (by linarith [(hP θ₀).1 y]) ((hP θ).1 y)

/-- The law of `m` independent symbols, for each law `p` on `k` symbols. -/
def iidLaw (m k : ℕ) (p : {p : Fin k → ℝ // IsLaw p}) (y : Fin m → Fin k) : ℝ := ∏ i, p.1 (y i)

/-- The Shtarkov sum for `m ≥ 1`: the sum over the ordered outputs `y` of the largest probability of `y` under the product laws
`iidLaw m k p`. The empirical law of `y` gives this largest value (`iidLaw_le_empirical`). -/
noncomputable def shtarkov (m k : ℕ) : ℝ := ∑ y : Fin m → Fin k, ∏ i, (#(univ.filter fun j => y j = y i) : ℝ) / m

/-- The number of types (count vectors of `m` symbols out of `k`). -/
def numTypes (m k : ℕ) : ℕ := (m + k - 1).choose m

/-- The number of positions with the symbol `s`. -/
private def cnt {m k : ℕ} (y : Fin m → Fin k) (s : Fin k) : ℕ := #(univ.filter fun j => y j = s)

/-- The largest probability of `y` under the product laws `iidLaw m k p` (for `m ≥ 1`). -/
private noncomputable def maxLik {m k : ℕ} (y : Fin m → Fin k) : ℝ := ∏ i, (cnt y (y i) : ℝ) / m

/-- The type of `y`: the multiset of its symbols. -/
private def ty {m k : ℕ} (y : Fin m → Fin k) : Sym (Fin k) m := ⟨univ.val.map y, by simp⟩

/-- The type class of `t`. -/
private def tc {m k : ℕ} (t : Sym (Fin k) m) : Finset (Fin m → Fin k) := univ.filter fun y => ty y = t

private lemma prod_symbols {m k : ℕ} (y : Fin m → Fin k) (f : Fin k → ℝ) :
    ∏ i, f (y i) = ∏ s, f s ^ cnt y s := by
  rw [← prod_fiberwise' univ y f]
  exact prod_congr rfl fun s _ => by rw [prod_const]; rfl

private lemma sum_symbols {m k : ℕ} (y : Fin m → Fin k) (f : Fin k → ℝ) :
    ∑ i, f (y i) = ∑ s, cnt y s * f s := by
  rw [← sum_fiberwise' univ y f]
  exact sum_congr rfl fun s _ => by rw [sum_const, nsmul_eq_mul]; rfl

private lemma sum_cnt {m k : ℕ} (y : Fin m → Fin k) : ∑ s, cnt y s = m := by
  have := card_eq_sum_card_fiberwise (f := y) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simpa [cnt] using this.symm

private lemma cnt_pos {m k : ℕ} (y : Fin m → Fin k) (i : Fin m) : 0 < cnt y (y i) :=
  card_pos.2 ⟨i, by simp⟩

private lemma count_ty {m k : ℕ} (y : Fin m → Fin k) (s : Fin k) :
    Multiset.count s (ty y).1 = cnt y s := by
  rw [ty, Multiset.count_map, cnt, card_def, filter_val]
  simp only [eq_comm]

private lemma ty_eq_iff {m k : ℕ} {y z : Fin m → Fin k} : ty y = ty z ↔ ∀ s, cnt y s = cnt z s := by
  rw [← Sym.coe_inj, Multiset.ext]
  exact forall_congr' fun s => by rw [← count_ty y, ← count_ty z]; rfl

private lemma ty_surjective {m k : ℕ} (t : Sym (Fin k) m) : ∃ y : Fin m → Fin k, ty y = t := by
  obtain ⟨t, ht⟩ := t
  induction t using Quotient.inductionOn with
  | h l =>
    have hl : l.length = m := by simpa using ht
    subst hl
    refine ⟨l.get, Subtype.ext ?_⟩
    simp [ty, Fin.univ_val_map]

private lemma card_types (m k : ℕ) : Fintype.card (Sym (Fin k) m) = numTypes m k := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, numTypes, add_comm]

/-- The empirical law of `y`. -/
private noncomputable def emp {m k : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin k) : {p : Fin k → ℝ // IsLaw p} :=
  ⟨fun s => cnt y s / m, fun _ => by positivity, by
    rw [← sum_div, ← Nat.cast_sum, sum_cnt, div_self (by positivity)]⟩

private lemma iidLaw_congr {m k : ℕ} (p : {p : Fin k → ℝ // IsLaw p}) {y z : Fin m → Fin k}
    (h : ty y = ty z) : iidLaw m k p y = iidLaw m k p z := by
  rw [iidLaw, iidLaw, prod_symbols y p.1, prod_symbols z p.1]
  exact prod_congr rfl fun s _ => by rw [ty_eq_iff.1 h s]

private lemma maxLik_eq {m k : ℕ} (hm : 1 ≤ m) {y z : Fin m → Fin k} (h : ty z = ty y) :
    maxLik z = iidLaw m k (emp hm y) z := by
  rw [maxLik, iidLaw]
  exact prod_congr rfl fun i _ => by rw [emp, ty_eq_iff.1 h]

private lemma iidLaw_isLaw {m k : ℕ} (p : {p : Fin k → ℝ // IsLaw p}) : IsLaw (iidLaw m k p) := by
  refine ⟨fun y => prod_nonneg fun i _ => p.2.1 _, ?_⟩
  have := Fintype.sum_pow p.1 m
  rw [p.2.2, one_pow] at this
  exact this.symm

/-- The sum over all outputs is the sum over the types of the sums over the type classes. -/
private lemma sum_types {m k : ℕ} (f : (Fin m → Fin k) → ℝ) :
    ∑ y, f y = ∑ t : Sym (Fin k) m, ∑ y ∈ tc t, f y :=
  (sum_fiberwise univ ty f).symm

/-- Weighted Gibbs inequality for one output. -/
private lemma prod_le_maxLik {m k : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin k) (w : Fin k → ℝ) (hw : ∀ s, 0 ≤ w s)
    {S : ℝ} (hS0 : 0 < S) (hS : ∑ s, w s ≤ S) : ∏ i, w (y i) ≤ S ^ m * maxLik y := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ i, w (y i) ≤ S * ((cnt y (y i) : ℝ) / m) * Real.exp (w (y i) * m / (cnt y (y i) * S) - 1) := by
    intro i
    have hc : (0 : ℝ) < cnt y (y i) := by exact_mod_cast cnt_pos y i
    have h2 := Real.add_one_le_exp (w (y i) * m / (cnt y (y i) * S) - 1)
    calc w (y i) = S * ((cnt y (y i) : ℝ) / m) * (w (y i) * m / (cnt y (y i) * S) - 1 + 1) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h3 : ∑ i, (w (y i) * m / (cnt y (y i) * S) - 1) ≤ 0 := by
    have h4 := sum_symbols y fun s => w s * m / (cnt y s * S)
    rw [sum_sub_distrib, h4]
    have h5 : ∑ s, (cnt y s : ℝ) * (w s * m / (cnt y s * S)) ≤ ∑ s, w s * (m / S) := by
      refine sum_le_sum fun s _ => ?_
      rcases Nat.eq_zero_or_pos (cnt y s) with h | h
      · rw [h]; simp only [Nat.cast_zero, zero_mul]
        exact mul_nonneg (hw s) (by positivity)
      · have : (0 : ℝ) < cnt y s := by exact_mod_cast h
        apply le_of_eq; field_simp
    rw [← sum_mul] at h5
    have h6 : (∑ s, w s) * (m / S) ≤ S * (m / S) := mul_le_mul_of_nonneg_right hS (by positivity)
    rw [mul_div_cancel₀ _ hS0.ne'] at h6
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  calc ∏ i, w (y i) ≤ ∏ i, S * ((cnt y (y i) : ℝ) / m) * Real.exp (w (y i) * m / (cnt y (y i) * S) - 1) :=
        prod_le_prod₀ (fun i _ => hw _) fun i _ => h1 i
    _ = S ^ m * maxLik y * Real.exp (∑ i, (w (y i) * m / (cnt y (y i) * S) - 1)) := by
        rw [prod_mul_distrib, prod_mul_distrib, Real.exp_sum, maxLik]; simp
    _ ≤ S ^ m * maxLik y * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 h3) ?_
        exact mul_nonneg (by positivity) (prod_nonneg fun i _ => by positivity)
    _ = _ := mul_one _

private lemma iidLaw_le_maxLik {m k : ℕ} (hm : 1 ≤ m) (p : {p : Fin k → ℝ // IsLaw p}) (y : Fin m → Fin k) :
    iidLaw m k p y ≤ maxLik y := by
  have h := prod_le_maxLik hm y p.1 p.2.1 one_pos p.2.2.le
  rwa [one_pow, one_mul] at h

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma for one bit. -/
private lemma bernoulli_mgf_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) :
    1 - p + p * Real.exp x ≤ Real.exp (x * p + x ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0 with hμ
  have hq : 0 ≤ 1 - p := by linarith
  have hint : ∀ f : ℝ → ℝ, ∫ ω, f ω ∂μ = p * f 1 + (1 - p) * f 0 := by
    intro f
    rw [hμ, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
  have : IsProbabilityMeasure μ := ⟨by
    simp [hμ, ← ENNReal.ofReal_add h0 hq]⟩
  have hb : ∀ᵐ ω ∂μ, (fun ω : ℝ => ω) ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hμ, ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _
    · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; simp) _
  have h2 := (hasSubgaussianMGF_of_mem_Icc (μ := μ) aemeasurable_id' hb).mgf_le x
  rw [mgf, hint, hint] at h2
  have h3 : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) * x ^ 2 / 2 = x ^ 2 / 8 := by
    simp; ring
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (x * p)).le
  rw [← Real.exp_add] at h4
  refine le_trans (le_of_eq ?_) h4
  have h5 : Real.exp (x * p) * Real.exp (x * (1 - p)) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (x * p) * Real.exp (x * (0 - p)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  simp only [mul_one, mul_zero, add_zero]
  linear_combination (-p) * h5 - (1 - p) * h6

/-- Pinsker's inequality for one symbol. -/
private lemma iidLaw_le_exp {m k : ℕ} (hm : 1 ≤ m) (p : {p : Fin k → ℝ // IsLaw p}) (y : Fin m → Fin k) (s : Fin k) :
    iidLaw m k p y ≤ maxLik y * Real.exp (-(2 * m * ((cnt y s : ℝ) / m - p.1 s) ^ 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set q := (cnt y s : ℝ) / m with hq
  set x := 4 * (q - p.1 s) with hx
  have hp1 : p.1 s ≤ 1 := by
    rw [← p.2.2]; exact single_le_sum (fun i _ => p.2.1 i) (mem_univ s)
  have h1 : ∑ r, p.1 r * Real.exp (if r = s then x else 0) ≤ Real.exp (x * p.1 s + x ^ 2 / 8) := by
    refine le_trans (le_of_eq ?_) (bernoulli_mgf_le (p.2.1 s) hp1 x)
    have h2 := p.2.2
    rw [← add_sum_erase _ _ (mem_univ s)] at h2 ⊢
    have h3 : ∑ r ∈ univ.erase s, p.1 r * Real.exp (if r = s then x else 0) = ∑ r ∈ univ.erase s, p.1 r :=
      sum_congr rfl fun r hr => by rw [ite_eq_right (ne_of_mem_erase hr), Real.exp_zero, mul_one]
    rw [h3, ite_eq_left rfl]; linarith
  have h4 := prod_le_maxLik hm y (fun r => p.1 r * Real.exp (if r = s then x else 0))
    (fun r => mul_nonneg (p.2.1 r) (Real.exp_pos _).le) (Real.exp_pos _) h1
  rw [prod_mul_distrib, ← Real.exp_sum, sum_symbols y fun r => if r = s then x else 0] at h4
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h4
  have h5 : iidLaw m k p y ≤ Real.exp (x * p.1 s + x ^ 2 / 8) ^ m * maxLik y * Real.exp (-(cnt y s * x)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h4
  refine h5.trans_eq ?_
  rw [← Real.exp_nat_mul, mul_comm _ (maxLik y), mul_assoc, ← Real.exp_add]
  congr 2
  have : (cnt y s : ℝ) = m * q := by rw [hq]; field_simp
  rw [this, hx]; ring

/-- The size of a type class times the product of the factorials of the counts is `m!`. -/
private lemma card_tc {m k : ℕ} (y : Fin m → Fin k) : #(tc (ty y)) * ∏ s, (cnt y s).factorial = m.factorial := by
  have h1 : ∀ z ∈ tc (ty y), #(univ.filter fun σ : Equiv.Perm (Fin m) => y ∘ σ = z) = ∏ s, (cnt y s).factorial := by
    intro z hz
    have hz : ∀ s, cnt z s = cnt y s := ty_eq_iff.1 (mem_filter.1 hz).2
    -- `z` is a permutation of `y`
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin m), ∀ i, y (τ i) = z i := by
      have e : ∀ s, Nonempty ({i // z i = s} ≃ {i // y i = s}) := fun s =>
        Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hz s)
      exact ⟨Equiv.ofFiberEquiv fun s => (e s).some, Equiv.ofFiberEquiv_map _⟩
    have h2 := DomMulAct.stabilizer_card y
    rw [Fintype.card_subtype] at h2
    have h3 : ∏ s, (Fintype.card {a // y a = s}).factorial = ∏ s, (cnt y s).factorial :=
      prod_congr rfl fun s _ => by rw [Fintype.card_subtype]; rfl
    rw [← h3, ← h2]
    refine card_bij (fun σ _ => σ * τ⁻¹) (fun σ hσ => ?_) (fun σ _ σ' _ h => mul_right_cancel h) fun σ hσ => ?_
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      funext i
      have := congrFun hσ (τ⁻¹ i)
      simp only [Function.comp_apply] at this
      rw [← hτ] at this
      simpa using this
    · simp only [mem_filter, mem_univ, true_and] at hσ
      refine ⟨σ * τ, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      funext i
      have := congrFun hσ (τ i)
      simpa [hτ] using this
  have h4 := card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin m) => y ∘ σ) (s := univ) (t := tc (ty y))
    (fun σ _ => by
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ty_eq_iff.2 fun s => ?_⟩)
      exact card_bij (fun i _ => σ i) (fun i hi => by simpa using hi) (fun _ _ _ _ h => σ.injective h)
        fun i hi => ⟨σ⁻¹ i, by simpa using hi, by simp⟩)
  rw [sum_congr rfl h1, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h4
  exact h4.symm

private lemma pow_mul_factorial_le (t z : ℕ) : t ^ z * t.factorial ≤ t ^ t * z.factorial := by
  rcases le_total t z with h | h
  · calc t ^ z * t.factorial = t ^ t * (t.factorial * t ^ (z - t)) := by
          rw [← Nat.add_sub_of_le h, pow_add, Nat.add_sub_cancel_left]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le t z)
    rw [Nat.sub_sub_self h] at h1
    calc t ^ z * t.factorial = t ^ z * (z.factorial * t.descFactorial (t - z)) := by rw [h1]
      _ ≤ t ^ z * (z.factorial * t ^ (t - z)) := by gcongr; exact Nat.descFactorial_le_pow _ _
      _ = t ^ t * z.factorial := by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h, mul_comm]

/-- The empirical law makes its own type the most probable type. -/
private lemma type_prob_le {m k : ℕ} (hm : 1 ≤ m) (y z : Fin m → Fin k) :
    (#(tc (ty z)) : ℝ) * iidLaw m k (emp hm y) z ≤ #(tc (ty y)) * maxLik y := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ x : Fin m → Fin k, iidLaw m k (emp hm y) x = (∏ s, (cnt y s : ℝ) ^ cnt x s) / m ^ m := by
    intro x
    rw [iidLaw, prod_symbols x (emp hm y).1]
    simp only [emp, div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, sum_cnt]
  rw [maxLik_eq hm rfl, h1, h1, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 : (∏ s, cnt y s ^ cnt z s) * ∏ s, (cnt y s).factorial ≤
      (∏ s, cnt y s ^ cnt y s) * ∏ s, (cnt z s).factorial := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod fun s _ => pow_mul_factorial_le _ _
  have h3 : #(tc (ty z)) * (∏ s, cnt y s ^ cnt z s) ≤ #(tc (ty y)) * ∏ s, cnt y s ^ cnt y s := by
    have hY : 0 < ∏ s, (cnt y s).factorial := prod_pos fun s _ => Nat.factorial_pos _
    have hZ : 0 < ∏ s, (cnt z s).factorial := prod_pos fun s _ => Nat.factorial_pos _
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hY hZ)
    calc _ = (#(tc (ty z)) * ∏ s, (cnt z s).factorial) *
          ((∏ s, cnt y s ^ cnt z s) * ∏ s, (cnt y s).factorial) := by ring
      _ ≤ (#(tc (ty y)) * ∏ s, (cnt y s).factorial) *
          ((∏ s, cnt y s ^ cnt y s) * ∏ s, (cnt z s).factorial) := by
          rw [card_tc, card_tc]; exact Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact_mod_cast h3

private lemma mem_tc {m k : ℕ} {y : Fin m → Fin k} {t : Sym (Fin k) m} : y ∈ tc t ↔ ty y = t := by
  simp [tc]

/-- The largest probability of a type is at least one over the number of types. -/
private lemma one_le_types_mul {m k : ℕ} (hm : 1 ≤ m) (y : Fin m → Fin k) :
    1 ≤ (numTypes m k : ℝ) * (#(tc (ty y)) * maxLik y) := by
  rw [← (iidLaw_isLaw (m := m) (emp hm y)).2, sum_types, ← card_types, ← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t _ => ?_
  obtain ⟨z, rfl⟩ := ty_surjective t
  refine le_trans (le_of_eq ?_) (type_prob_le hm y z)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => iidLaw_congr _ (mem_tc.1 hx)

/-- The empirical law of `y` gives the largest probability of `y` under the product laws `iidLaw m k p`. -/
theorem iidLaw_le_empirical {m k : ℕ} (hm : 1 ≤ m) (p : {p : Fin k → ℝ // IsLaw p}) (y : Fin m → Fin k) :
    iidLaw m k p y ≤ ∏ i, (#(univ.filter fun j => y j = y i) : ℝ) / m :=
  iidLaw_le_maxLik hm p y

private lemma maxLik_nonneg {m k : ℕ} (y : Fin m → Fin k) : 0 ≤ maxLik y :=
  prod_nonneg fun _ _ => by positivity

private lemma shtarkov_eq (m k : ℕ) : shtarkov m k = ∑ y : Fin m → Fin k, maxLik y := rfl

private lemma one_le_numTypes {m k : ℕ} (hk : 2 ≤ k) : 1 ≤ numTypes m k :=
  Nat.choose_pos (by omega)

/-- The family of the product laws contains a point mass. -/
private lemma exists_point_mass {m k : ℕ} (hk : 2 ≤ k) :
    ∃ (p : {p : Fin k → ℝ // IsLaw p}) (y₀ : Fin m → Fin k), iidLaw m k p = Pi.single y₀ 1 := by
  let s : Fin k := ⟨0, by omega⟩
  refine ⟨⟨Pi.single s 1, fun r => ?_, by simp⟩, fun _ => s, ?_⟩
  · by_cases h : r = s
    · subst h; simp
    · simp [h]
  · funext y
    by_cases h : y = fun _ => s
    · subst h; simp [iidLaw]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [Pi.single_eq_of_ne h, iidLaw]
      exact prod_eq_zero (mem_univ i) (by simp [hi])

private lemma one_le_shtarkov {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) : 1 ≤ shtarkov m k := by
  obtain ⟨p, -, -⟩ := exists_point_mass (m := m) hk
  rw [← (iidLaw_isLaw (m := m) p).2, shtarkov_eq]
  exact sum_le_sum fun y _ => iidLaw_le_maxLik hm p y

private lemma shtarkov_le {m k : ℕ} (hm : 1 ≤ m) : shtarkov m k ≤ (numTypes m k : ℝ) := by
  rw [shtarkov_eq, sum_types, ← card_types, ← card_univ, ← mul_one (#(univ : Finset (Sym (Fin k) m)) : ℝ),
    ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t _ => ?_
  obtain ⟨z, rfl⟩ := ty_surjective t
  rw [sum_congr rfl fun x hx => maxLik_eq hm (mem_tc.1 hx), ← (iidLaw_isLaw (m := m) (emp hm z)).2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (iidLaw_isLaw _).1 x

/-- The mass of each envelope. -/
private lemma envelope_mass {m k : ℕ} (hm : 1 ≤ m) {a : ℝ} {u : (Fin m → Fin k) → ℝ}
    (hu : ∀ p, excess (iidLaw m k p) u ≤ a) : shtarkov m k - numTypes m k * a ≤ ∑ y, u y := by
  have h : ∀ t : Sym (Fin k) m, ∑ y ∈ tc t, maxLik y - a ≤ ∑ y ∈ tc t, u y := by
    intro t
    obtain ⟨z, rfl⟩ := ty_surjective t
    have h1 := (sum_sub_le_excess (iidLaw m k (emp hm z)) u (tc (ty z))).trans (hu _)
    rw [sum_sub_distrib] at h1
    rw [sum_congr rfl fun x hx => maxLik_eq hm (mem_tc.1 hx)]
    linarith
  have h2 := sum_le_sum fun t (_ : t ∈ univ) => h t
  rw [sum_sub_distrib, ← sum_types, ← sum_types, sum_const, card_univ, card_types, nsmul_eq_mul] at h2
  exact h2

/-- **Lower bound for each sampler.** The accuracy is at least `(C - 1) / (e^ε + N - 1)`, with `C = shtarkov m k` and `N = numTypes m k`. -/
theorem sampler_risk_lower {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (h : PrivateSampler (iidLaw m k) ε a) : (shtarkov m k - 1) / (Real.exp ε + numTypes m k - 1) ≤ a := by
  have hb : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hN : (1 : ℝ) ≤ numTypes m k := by exact_mod_cast one_le_numTypes (m := m) hk
  rw [div_le_iff₀ (by linarith)]
  rcases le_total a 1 with ha1 | ha1
  · obtain ⟨p, y₀, h0⟩ := exists_point_mass (m := m) hk
    obtain ⟨u, -, hu, hmass⟩ := (privateSampler_iff (fun p => iidLaw_isLaw p) h0 hε ha ha1).1 h
    have := envelope_mass hm hu
    linarith
  · have h1 := shtarkov_le (k := k) hm
    nlinarith

/-- **The bound is exact for large `ε`.** If `e^ε ≥ (2 m + 1) N²` with `N = numTypes m k`, then a sampler attains the lower bound of
`sampler_risk_lower`. This condition is sufficient; the theorem does not say that it is necessary. -/
theorem sampler_risk_exact {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {ε : ℝ}
    (hε : (2 * m + 1) * (numTypes m k : ℝ) ^ 2 ≤ Real.exp ε) :
    PrivateSampler (iidLaw m k) ε ((shtarkov m k - 1) / (Real.exp ε + numTypes m k - 1)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (1 : ℝ) ≤ numTypes m k := by exact_mod_cast one_le_numTypes (m := m) hk
  have hC1 := one_le_shtarkov hm hk
  have hCN := shtarkov_le (k := k) hm
  set N : ℝ := (numTypes m k : ℝ) with hNdef
  set C := shtarkov m k with hCdef
  have hb : 1 ≤ Real.exp ε := by nlinarith [one_le_pow₀ (n := 2) hN]
  have hd : 0 < Real.exp ε + N - 1 := by linarith
  set a := (C - 1) / (Real.exp ε + N - 1) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have had : a * (Real.exp ε + N - 1) = C - 1 := div_mul_cancel₀ _ hd.ne'
  -- the accuracy is small
  have haN : N * ((2 * m + 1) * a) ≤ 1 := by
    have h1 : a * ((2 * m + 1) * N ^ 2) ≤ N := by nlinarith
    have h2 : N * (N * ((2 * m + 1) * a)) ≤ N * 1 := by linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hN2 : 1 ≤ N * (2 * m + 1) := one_le_mul_of_one_le_of_one_le hN (by linarith)
  have ha1 : a ≤ 1 := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 hN2)]
  obtain ⟨p₀, y₀, h0⟩ := exists_point_mass (m := m) hk
  refine (privateSampler_iff (fun p => iidLaw_isLaw p) h0 (Real.one_le_exp_iff.1 hb) ha0 ha1).2 ?_
  have hT : ∀ y : Fin m → Fin k, (0 : ℝ) < #(tc (ty y)) := fun y => by
    exact_mod_cast card_pos.2 ⟨y, mem_tc.2 rfl⟩
  -- each type has a large probability under its empirical law
  have hbig : ∀ y : Fin m → Fin k, (2 * m + 1) * (a / #(tc (ty y))) ≤ maxLik y := by
    intro y
    have h1 := one_le_types_mul hm y
    have h2 : N * ((2 * m + 1) * a) ≤ N * (#(tc (ty y)) * maxLik y) := haN.trans h1
    have h3 := le_of_mul_le_mul_left h2 (by linarith)
    rw [← mul_div_assoc, div_le_iff₀ (hT y)]
    linarith
  refine ⟨fun y => maxLik y - a / #(tc (ty y)), fun y => ?_, fun p => ?_, ?_⟩
  · have h1 := hbig y
    have h2 : 0 ≤ a / #(tc (ty y)) := div_nonneg ha0 (hT y).le
    nlinarith
  · -- at most one type has a positive excess
    have hsep : ∀ y z : Fin m → Fin k, 0 < iidLaw m k p y - (maxLik y - a / #(tc (ty y))) →
        0 < iidLaw m k p z - (maxLik z - a / #(tc (ty z))) → ty y = ty z := by
      have hfar : ∀ (y : Fin m → Fin k) (s : Fin k), 0 < iidLaw m k p y - (maxLik y - a / #(tc (ty y))) →
          (2 * (cnt y s - m * p.1 s)) ^ 2 < 1 := by
        intro y s hy
        by_contra hc
        push Not at hc
        have h1 := iidLaw_le_exp hm p y s
        have h2 : Real.exp (-(2 * m * ((cnt y s : ℝ) / m - p.1 s) ^ 2)) ≤ 2 * m / (2 * m + 1) := by
          have h3 : 1 / (2 * m : ℝ) ≤ 2 * m * ((cnt y s : ℝ) / m - p.1 s) ^ 2 := by
            have h4 : 2 * m * ((cnt y s : ℝ) / m - p.1 s) ^ 2 = (2 * (cnt y s - m * p.1 s)) ^ 2 / (2 * m) := by
              field_simp
            rw [h4]; gcongr
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
          refine le_trans (le_of_eq ?_) ((Real.add_one_le_exp _).trans (Real.exp_le_exp.2 h3))
          field_simp; ring
        have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (maxLik_nonneg y))
        have h6 := hbig y
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h5
        nlinarith
      intro y z hy hz
      refine ty_eq_iff.2 fun s => ?_
      have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hfar y s hy))
      have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hfar z s hz))
      have h3 : (cnt y s : ℝ) < cnt z s + 1 := by linarith [h1.2, h2.1]
      have h4 : (cnt z s : ℝ) < cnt y s + 1 := by linarith [h1.1, h2.2]
      have h5 : cnt y s < cnt z s + 1 := by exact_mod_cast h3
      have h6 : cnt z s < cnt y s + 1 := by exact_mod_cast h4
      omega
    by_cases hex : ∃ y, 0 < iidLaw m k p y - (maxLik y - a / #(tc (ty y)))
    · obtain ⟨y, hy⟩ := hex
      have h1 : excess (iidLaw m k p) (fun y => maxLik y - a / #(tc (ty y))) =
          ∑ z ∈ tc (ty y), max (iidLaw m k p z - (maxLik z - a / #(tc (ty z)))) 0 := by
        refine (sum_subset (subset_univ _) fun z _ hz => max_eq_right ?_).symm
        by_contra hc
        push Not at hc
        exact hz (mem_tc.2 (hsep z y hc hy))
      rw [h1]
      have h2 : ∀ z ∈ tc (ty y), max (iidLaw m k p z - (maxLik z - a / #(tc (ty z)))) 0 ≤ a / #(tc (ty y)) := by
        intro z hz
        rw [mem_tc.1 hz]
        exact max_le (by linarith [iidLaw_le_maxLik hm p z]) (div_nonneg ha0 (hT y).le)
      refine (sum_le_card_nsmul _ _ _ h2).trans_eq ?_
      rw [nsmul_eq_mul, mul_div_cancel₀ _ (hT y).ne']
    · push Not at hex
      exact (sum_nonpos fun y _ => max_le (hex y) le_rfl).trans ha0
  · have h1 : ∑ y : Fin m → Fin k, a / #(tc (ty y)) = N * a := by
      rw [sum_types, hNdef, ← card_types, ← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun t _ => ?_
      obtain ⟨z, rfl⟩ := ty_surjective t
      rw [sum_congr rfl fun x hx => by rw [mem_tc.1 hx], sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hT z).ne']
    rw [sum_sub_distrib, h1, ← shtarkov_eq, ← hCdef]
    linarith

/-- The product law is measurable in the law of one symbol. The parameter space has the Borel σ-algebra of the simplex. -/
theorem measurable_iidLaw (m k : ℕ) (y : Fin m → Fin k) :
    Measurable fun p : {p : Fin k → ℝ // IsLaw p} => iidLaw m k p y :=
  Finset.measurable_prod _ fun i _ => (measurable_pi_apply (y i)).comp measurable_subtype_coe

/-- For the product laws, a sampler and a measurable sampler have the same accuracies. -/
theorem measurablePrivateSampler_iidLaw_iff {m k : ℕ} (hk : 2 ≤ k) {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) :
    MeasurablePrivateSampler (iidLaw m k) ε a ↔ PrivateSampler (iidLaw m k) ε a := by
  obtain ⟨p, y₀, h0⟩ := exists_point_mass (m := m) hk
  exact ⟨fun h => h.privateSampler, fun h => h.exists_measurable (fun p => iidLaw_isLaw p) h0 (measurable_iidLaw m k) hε ha⟩

/-- **The bound is exact for large `ε`, with a measurable sampler.** If `e^ε ≥ (2 m + 1) N²` with `N = numTypes m k`, then a measurable
sampler attains the lower bound of `sampler_risk_lower`. -/
theorem sampler_risk_exact_measurable {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {ε : ℝ}
    (hε : (2 * m + 1) * (numTypes m k : ℝ) ^ 2 ≤ Real.exp ε) :
    MeasurablePrivateSampler (iidLaw m k) ε ((shtarkov m k - 1) / (Real.exp ε + numTypes m k - 1)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (1 : ℝ) ≤ numTypes m k := by exact_mod_cast one_le_numTypes (m := m) hk
  have hb : 1 ≤ Real.exp ε := by nlinarith [one_le_pow₀ (n := 2) hN]
  exact (measurablePrivateSampler_iidLaw_iff hk (Real.one_le_exp_iff.1 hb)
    (div_nonneg (by linarith [one_le_shtarkov hm hk]) (by linarith))).2 (sampler_risk_exact hm hk hε)

/-- A sum over two symbols. -/
private lemma sum_two_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ y, f y = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv]

/-- **Two samples of a bit: the exact value for each `ε ≥ 0`.** A sampler with the accuracy `a` exists if and only if
`a ≥ 3 / (2 (e^ε + 2))`. -/
theorem sampler_risk_two_two {ε a : ℝ} (hε : 0 ≤ ε) (ha0 : 0 ≤ a) :
    PrivateSampler (iidLaw 2 2) ε a ↔ 3 / (2 * (Real.exp ε + 2)) ≤ a := by
  have hb : 1 ≤ Real.exp ε := Real.one_le_exp hε
  constructor
  · intro h
    have h1 := sampler_risk_lower (by norm_num) le_rfl hε ha0 h
    have hC : shtarkov 2 2 = 5 / 2 := by
      have hc : ∀ (y : Fin 2 → Fin 2) (i : Fin 2),
          #(univ.filter fun j => y j = y i) = if y 0 = y 1 then 2 else 1 := by decide
      rw [shtarkov, sum_two_two]
      simp only [hc, Fin.prod_univ_two]
      norm_num
    have hN : (numTypes 2 2 : ℝ) = 3 := by norm_num [numTypes, Nat.choose]
    rw [hC, hN] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [div_eq_div_iff (by positivity) (by linarith)]
    ring
  · intro h
    set c := 3 / (2 * (Real.exp ε + 2)) with hc
    have hc0 : 0 ≤ c := by positivity
    have hcb : c * (2 * (Real.exp ε + 2)) = 3 := div_mul_cancel₀ _ (by positivity)
    have hc1 : c ≤ 1 / 2 := by nlinarith
    suffices hs : PrivateSampler (iidLaw 2 2) ε c by
      obtain ⟨M, h1, h2, h3⟩ := hs
      exact ⟨M, h1, h2, fun θ => (h3 θ).trans h⟩
    obtain ⟨p₀, y₀, h0⟩ := exists_point_mass (m := 2) (k := 2) le_rfl
    refine (privateSampler_iff (fun p => iidLaw_isLaw p) h0 hε hc0 (by linarith)).2 ?_
    refine ⟨fun y => if y 0 = y 1 then 1 - c else (1 / 2 - c) / 2, fun y => ?_, fun p => ?_, ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · have hp := p.2.2
      rw [Fin.sum_univ_two] at hp
      have hq0 := p.2.1 0
      have hq1 := p.2.1 1
      rw [excess, sum_two_two]
      simp only [iidLaw, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ite_true, Fin.isValue, zero_ne_one, one_ne_zero, ite_false]
      set q := p.1 0
      have hr : p.1 1 = 1 - q := by linarith
      rw [hr] at hq1 ⊢
      -- with `v = q (1 - q)` each case is linear
      obtain ⟨v, hv⟩ : ∃ v, v = q * (1 - q) := ⟨_, rfl⟩
      have e1 : q * q = q - v := by rw [hv]; ring
      have e2 : (1 - q) * q = v := by rw [hv]; ring
      have e3 : (1 - q) * (1 - q) = 1 - q - v := by rw [hv]; ring
      have v1 : 0 ≤ q - v := e1 ▸ mul_self_nonneg q
      have v2 : 0 ≤ 1 - q - v := e3 ▸ mul_self_nonneg (1 - q)
      have v3 : v ≤ 1 / 4 := by rw [hv]; nlinarith [sq_nonneg (q - 1 / 2)]
      have v4 : 0 ≤ v := by rw [hv]; exact mul_nonneg hq0 hq1
      rw [e1, e2, e3, ← hv]
      rcases max_cases (q - v - (1 - c)) 0 with h1 | h1 <;>
      rcases max_cases (v - (1 / 2 - c) / 2) 0 with h2 | h2 <;>
      rcases max_cases (1 - q - v - (1 - c)) 0 with h4 | h4 <;>
      rw [h1.1, h2.1, h4.1] <;> linarith
    · rw [sum_two_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Fin.isValue, zero_ne_one,
        one_ne_zero, ite_false]
      linarith

/-- **Two samples of a bit: the exact value for each `ε ≥ 0`, with a measurable sampler.** A measurable sampler with the accuracy `a`
exists if and only if `a ≥ 3 / (2 (e^ε + 2))`. -/
theorem sampler_risk_two_two_measurable {ε a : ℝ} (hε : 0 ≤ ε) (ha0 : 0 ≤ a) :
    MeasurablePrivateSampler (iidLaw 2 2) ε a ↔ 3 / (2 * (Real.exp ε + 2)) ≤ a :=
  (measurablePrivateSampler_iidLaw_iff le_rfl hε ha0).trans (sampler_risk_two_two hε ha0)

end DPLean
