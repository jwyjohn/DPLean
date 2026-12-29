import DPLean.Selection.FixedNoisyReference

/-!
# Gaussian selection when every score may change

| Choice | Setting |
| --- | --- |
| Adjacency | Two real score vectors on the same fixed list differ by at most `Δ` at each index. |
| Observer | Only the winning index in one release. |
| Sampling | Independent centred Gaussian noise with standard deviation `σ` on each score. |
| Construction | Scores are constant within each of two groups. Opposite shifts change the lead by `2 * Δ`. |
| Panel | Each candidate has a real score in `[0,1]` on each row. One patient replaces `k` rows. The mean uses divisor `N`. |

For `K ≥ 2`, `σ > 0`, `Δ > 0` and `ε ≥ 0`, `supValues_isGreatest` gives the exact
profile over all real scores and all sets of winners. For each `0 < j < K` put
`l = K - j` and let `t` be the lead of the group of size `j`, divided by `σ`.
The probability that the group wins is the integral `groupWin j l t` of
`Φ(x + t)^l` against the density `j Φ(x)^(j-1) φ(x)`. The profile is the largest of
`groupWin j l (t + 2*Δ/σ) - exp ε * groupWin j l t` over these sizes and real `t`.
The proof gives attainment in both `groupValues` and `supValues`.

For `K ≥ 2`, `σ > 0`, `Δ > 0` and `ε ≥ 0`, `referenceProfile_mem_supValues` gives an
attained lower bound on the profile over all events. With the same hypotheses and any
fixed `a : Fin K`, `namedValues_isGreatest` gives the exact value for the choice between
the event that `a` wins and its complement. For `2 ≤ K ≤ 3`, `supValues_isGreatest_small`
gives the exact profile over all events under the same conditions on `σ`, `Δ` and `ε`.
The value is `referenceProfile (K - 1) σ σ (2 * Δ) ε`.

For `K ≥ 2`, `N ≥ 1`, `0 ≤ k ≤ N`, `σ > 0` and `ε ≥ 0`, `panelValues_isGreatest`
gives the exact profile over panels. Put `d = k/(Nσ)` and `L = (N-k)/(Nσ)`.
The value is the maximum of zero and the gains
`groupWin j (K-j) (x+d) - exp ε * groupWin j (K-j) (x-d)`
for `0 < j < K` and `-L ≤ x ≤ L`.

## Proof

A common translation preserves all winning probabilities. It centres a change of one
score between the two allowed extremes. Conversely, each margin changes by at most
`2 * Δ`, so changing the named score alone bounds either event. The two gains for
equal rivals are continuous and have nonpositive limits at infinity. Exponential tail
bounds give positive values, hence finite maximizers. With at most three candidates
every nontrivial event is a singleton or its complement.

For larger events the two maxima are compared together. For a nonempty finite group
with real scores between `u` and `v`, `groupQuantile` transports the largest standard
normal draw to the largest shifted draw. The displacement is nondecreasing and
belongs to `[u,v]`. Fix the outside maximum minus the inside maximum before transport.
When this gap grows by `h ≥ 0`, the density ratios bound the matching inside quantile
between its old value minus `h` and its old value. This couples the two coordinates.
It makes the winning probability at a fixed gap nonincreasing in the gap. Each
level set therefore gives a threshold, up to a null endpoint. Integration over the
levels bounds the gain by a common lead. Each group size has a finite maximizing lead.

On a panel the shared rows bound the normalized lead by `L` in absolute value.
The two choices for the patient's rows favour opposite groups. The displacement
bounds keep every threshold in the permitted interval after translation. Constant
rows attain the required means, including at the endpoints.

## Scope and prior work (not in Lean)

There is no claim about repeated selection, composition or disclosure of scores.
For binary or integer scores the real upper bounds still apply. Attainment may require
real scores. For fixed positive `Δ/σ` and fixed `ε` the unrestricted profile tends to
one as `K` grows, by concentration of the two group maxima. Appendix B.1 of arXiv
2605.29388v1 has this argument for two equal halves. So one is the only bound that
holds for all `K`. A singleton can be insufficient from four candidates onwards.
Numerical example, not certified in Lean, at `K = 8`, `Δ/σ = 0.25` and `ε = 0.5` gives about `0.033488519` for the named test
and `0.053640476` for a group of four. The Gaussian mechanism on the full score vector
gives about `0.123725`. The panel theorem does not contradict arXiv 2608.26324v1, which
has a pure bound in another setting.

We did not find the exact profile in the search of 29 December 2026. The steps are
classical. Theorem 8 of arXiv 2402.06137v2 gives a pure bound for bounded queries.
Lemma E.1 and equation (26) of arXiv 2608.26324v1 use a pure bound for bounded rewards.
Theorems 3.2 and 3.3 of arXiv 2402.06701v1 give upper bounds. Theorem 2 of arXiv
2506.12553v2 passes the noisy vector guarantee to the winner. Appendix B of arXiv
2605.29388v1 uses two levels and swaps equal halves as an example without optimizing
over all pairs (Appendix B.1). Section VI of arXiv 2503.10945v3 calls a closed form
trade-off function or privacy profile for general noisy max an open problem. This file
treats one case, Gaussian noise with coordinate bounds and one release. The value is a
finite maximum over optimizations of one-dimensional integrals, not a closed form.
See arXiv 1909.13830 for bounded range
and exponential mechanisms, and arXiv 1404.5886v1, Theorem 6.1, for Efron's theorem
of 1965 on conditional monotonicity under log concavity. The quantile coupling proves the comparison
needed here directly.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace DPLean.WinnerAllScores
open FixedNoisyReference

variable {K : ℕ} {σ Δ ε : ℝ}

/-- Winner divergences for all pairs with the given coordinate bounds. -/
def supValues (K : ℕ) (σ Δ ε : ℝ) : Set ℝ :=
  {x | ∃ n n' : Fin K → ℝ, (∀ i, |n i - n' i| ≤ Δ) ∧ x = winnerDelta σ ε n n'}

private lemma winByMargins {n q : Fin K → ℝ} (σ : ℝ) (a : Fin K)
    (h : ∀ i, i ≠ a → n a - n i ≤ q a - q i) : winProb σ n a ≤ winProb σ q a := by
  refine measureReal_mono fun z hz i hi => ?_
  linarith [hz i hi, h i hi]

private lemma commonShift (σ : ℝ) (n : Fin K → ℝ) (d : ℝ) :
    winProb σ (fun i => n i - d) = winProb σ n := by
  funext a
  apply le_antisymm <;> apply winByMargins <;> intros <;> linarith

/-- A common translation turns a single change into an admissible pair. -/
theorem referenceProfile_mem_supValues (h2 : 2 ≤ K)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    referenceProfile (K - 1) σ σ (2 * Δ) ε ∈ supValues K σ Δ ε := by
  obtain ⟨n, q, ⟨a, d, hd, hq⟩, he⟩ :=
    (oneCountValues_isGreatest h2 hσ (show 0 < 2 * Δ by positivity) hε).1
  refine ⟨n, fun i => q i - d / 2, fun i => ?_, ?_⟩
  · simp only [hq, Pi.add_apply]
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    by_cases hi : i = a
    · rw [hi, Pi.single_eq_same]
      apply abs_le.mpr
      constructor <;> linarith
    · rw [Pi.single_eq_of_ne hi]
      apply abs_le.mpr
      constructor <;> linarith
  · rw [he, winnerDelta, winnerDelta, commonShift]

/-- Gains for the two events that a fixed candidate wins or loses. -/
def namedValues (a : Fin K) (σ Δ ε : ℝ) : Set ℝ :=
  {x | ∃ n q : Fin K → ℝ, (∀ i, |n i - q i| ≤ Δ) ∧
    (x = winProb σ n a - Real.exp ε * winProb σ q a ∨
     x = 1 - winProb σ n a - Real.exp ε * (1 - winProb σ q a))}

private lemma namedUpper (h2 : 2 ≤ K)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (a : Fin K) :
    referenceProfile (K - 1) σ σ (2 * Δ) ε ∈ upperBounds (namedValues a σ Δ ε) := by
  rintro _ ⟨n, q, h, hx⟩
  have bound (d : ℝ) (hd : |d| ≤ 2 * Δ) :=
    (oneCountValues_isGreatest h2 hσ (show 0 < 2 * Δ by positivity) hε).2
      (show winnerDelta σ ε (q + Pi.single a d) q ∈ oneCountValues K σ (2 * Δ) ε from
        ⟨_, _, OneCountAdj.symm ⟨a, d, hd, rfl⟩, rfl⟩)
  rcases hx with rfl | rfl
  · have hu := (winnerDelta_isGreatest σ ε (q + Pi.single a (2*Δ)) q).2
      ⟨{a}, rfl⟩
    rw [sum_singleton, sum_singleton] at hu
    refine le_trans (sub_le_sub_right ?_ _) (hu.trans (bound _ (abs_of_pos (by positivity)).le))
    apply winByMargins
    intro i hi
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi]
    linarith [(abs_le.mp (h i)).1, (abs_le.mp (h a)).2]
  · have hu := (winnerDelta_isGreatest σ ε (q + Pi.single a (-(2*Δ))) q).2
      ⟨univ.erase a, rfl⟩
    rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _),
      sum_winProb (by omega) hσ, sum_winProb (by omega) hσ] at hu
    refine le_trans (sub_le_sub_right (sub_le_sub_left ?_ 1) _)
      (hu.trans (bound _ (by rw [abs_neg, abs_of_pos (by positivity)])))
    apply winByMargins
    intro i hi
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi]
    linarith [(abs_le.mp (h i)).2, (abs_le.mp (h a)).1]

/-- The profile over all events for two or three candidates. -/
theorem supValues_isGreatest_small (h2 : 2 ≤ K) (h3 : K ≤ 3)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (supValues K σ Δ ε) (referenceProfile (K - 1) σ σ (2 * Δ) ε) := by
  have hm := referenceProfile_mem_supValues h2 hσ hΔ hε
  refine ⟨hm, ?_⟩
  obtain ⟨p, q, _, hp⟩ := hm
  have hz : 0 ≤ referenceProfile (K - 1) σ σ (2 * Δ) ε := by
    rw [hp]
    exact (winnerDelta_isGreatest σ ε p q).2 ⟨∅, by simp⟩
  rintro _ ⟨n, n', hn, rfl⟩
  obtain ⟨A, hA⟩ := (winnerDelta_isGreatest σ ε n n').1
  rw [hA]
  have hc := card_add_card_compl A
  rw [Fintype.card_fin] at hc
  have casesA : A.card = 0 ∨ Aᶜ.card = 0 ∨ A.card = 1 ∨ Aᶜ.card = 1 := by omega
  rcases casesA with h | h | h | h
  · simpa [card_eq_zero.mp h] using hz
  · have he : A = univ := by rw [← compl_compl A, card_eq_zero.mp h, compl_empty]
    rw [he, sum_winProb (by omega) hσ, sum_winProb (by omega) hσ, mul_one]
    exact (sub_nonpos.mpr (Real.one_le_exp hε)).trans hz
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    rw [sum_singleton, sum_singleton]
    exact namedUpper h2 hσ hΔ hε a ⟨n, n', hn, Or.inl rfl⟩
  · obtain ⟨a, ha⟩ := card_eq_one.mp h
    have he (v : Fin K → ℝ) : ∑ j ∈ A, winProb σ v j = 1 - winProb σ v a := by
      have ht := sum_winProb (by omega) hσ v
      rw [← sum_add_sum_compl A, ha, sum_singleton] at ht
      linarith
    rw [he, he]
    exact namedUpper h2 hσ hΔ hε a ⟨n, n', hn, Or.inr rfl⟩

private lemma integralSections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {S : Set (X × Y)} (hs : MeasurableSet S) :
    (P.prod Q).real S = ∫ x, Q.real (Prod.mk x ⁻¹' S) ∂P := by
  rw [measureReal_def, Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

private lemma belowAll {I : Type} [Fintype I] (hσ : 0 < σ) (v : I → ℝ) (x : ℝ) :
    (Measure.pi fun _ : I => gaussianReal 0 1).real {z | ∀ i, v i + σ*z i < x} =
      ∏ i, Phi ((x - v i)/σ) := by
  have he : {z : I → ℝ | ∀ i, v i + σ*z i < x} =
      Set.univ.pi fun i => Set.Iio ((x - v i)/σ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Iio, lt_div_iff₀ hσ]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [he, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => measureReal_congr Iio_ae_eq_Iic

private lemma namedLaw {m : ℕ} (a : Fin (m+1)) (hσ : 0 < σ) (b : ℝ) :
    winProb σ (Pi.single a b) a = H m σ σ b := by
  let S : Set (ℝ × (Fin m → ℝ)) := {p | ∀ j, 0 + σ*p.2 j < b + σ*p.1}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  let n : Fin (m+1) → ℝ := Pi.single a b
  let W := {z : Fin (m+1) → ℝ | ∀ i, i ≠ a → n i + σ*z i < n a + σ*z a}
  have hw : W = {z | (z a, fun i => z (a.succAbove i)) ∈ S} := by
    ext z
    constructor
    · intro h j
      simpa [n, Pi.single_eq_of_ne (Fin.succAbove_ne a j)] using h _ (Fin.succAbove_ne a j)
    · intro h i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [n, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succAbove_ne a j)]
      exact h j
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => gaussianReal 0 1)
    a).measure_preimage hs.nullMeasurableSet
  change (Measure.pi fun _ : Fin (m+1) => gaussianReal 0 1).real W = _
  rw [hw]
  refine (congrArg ENNReal.toReal h).trans ((integralSections _ _ hs).trans ?_)
  unfold H
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine (belowAll hσ (fun _ : Fin m => 0) (b + σ*z)).trans ?_
  simp

private lemma fixedNameAttains {m : ℕ} (a : Fin (m+1)) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (h : ∃ b, referenceProfile m σ σ (2*Δ) ε = keepGap m σ σ (2*Δ) ε b ∨
      referenceProfile m σ σ (2*Δ) ε = replaceGap m σ σ (2*Δ) ε b) :
    referenceProfile m σ σ (2*Δ) ε ∈ namedValues a σ Δ ε := by
  obtain ⟨b, hb⟩ := h
  let q : Fin (m+1) → ℝ := Pi.single a b
  let n := fun i => (Pi.single a (b + 2*Δ) : Fin (m+1) → ℝ) i - Δ
  have hn : ∀ i, |n i - q i| ≤ Δ := by
    intro i
    by_cases hi : i = a
    · simp only [hi, n, q, Pi.single_eq_same]
      rw [show b + 2*Δ - Δ - b = Δ by ring, abs_of_pos hΔ]
    · simp [n, q, Pi.single_eq_of_ne hi, abs_of_pos hΔ]
  rcases hb with hb | hb
  · refine ⟨n, q, hn, Or.inl ?_⟩
    rw [hb, keepGap, show winProb σ n = _ from commonShift σ (Pi.single a (b+2*Δ)) Δ,
      namedLaw a hσ (b+2*Δ), namedLaw a hσ b]
  · refine ⟨q, n, fun i => by rw [abs_sub_comm]; exact hn i, Or.inr ?_⟩
    rw [hb, replaceGap, show winProb σ n = _ from commonShift σ (Pi.single a (b+2*Δ)) Δ,
      namedLaw a hσ (b+2*Δ), namedLaw a hσ b]

private lemma positiveIncrement {f : ℝ → ℝ} (hp : 0 < f 0) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hb : ∀ c : ℝ, 0 < c → BddAbove (Set.range fun x => Real.exp (-(c*x)) * f x)) :
    ∃ x, Real.exp ε * f x < f (x + Δ) := by
  let c := (ε + 1) / Δ
  let w := fun x => Real.exp (-(c*x)) * f x
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < ⨆ x, w x := (mul_pos (Real.exp_pos _) hp).trans_le (le_ciSup (hb c hc) 0)
  by_contra! hn
  have hu : (⨆ x, w x) ≤ Real.exp (-1) * (⨆ x, w x) := by
    refine ciSup_le fun x => ?_
    have hx := hn (x - Δ)
    rw [sub_add_cancel] at hx
    calc
      w x ≤ Real.exp (-(c*x)) * (Real.exp ε * f (x - Δ)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ = Real.exp (-1) * w (x - Δ) := by
        unfold w
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        have : c * Δ = ε+1 := div_mul_cancel₀ _ hΔ.ne'
        rw [show -(c*x) + ε = -1 + -(c*(x-Δ)) by linarith]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup (hb c hc) _) (Real.exp_pos _).le
  exact (mul_lt_of_lt_one_left hs (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).not_ge hu

private lemma attainedGap {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ}
    (hl : Tendsto f atBot (𝓝 l)) (hr : Tendsto f atTop (𝓝 r))
    (hl' : l ≤ 0) (hr' : r ≤ 0) {x : ℝ} (hx : 0 < f x) :
    ∃ a, f a = ⨆ y, f y := by
  have he : ∀ᶠ y in cocompact ℝ, f y ≤ f x := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨(hl.eventually_lt_const (hl'.trans_lt hx)).mono fun _ => le_of_lt,
      (hr.eventually_lt_const (hr'.trans_lt hx)).mono fun _ => le_of_lt⟩
  obtain ⟨a, ha⟩ := hf.exists_forall_ge' x he
  have hg : IsGreatest (Set.range f) (f a) := ⟨⟨a, rfl⟩, by rintro _ ⟨b, rfl⟩; exact ha b⟩
  exact ⟨a, hg.isLUB.ciSup_eq.symm⟩

private lemma expTail (hσ : 0 < σ) {f : ℝ → ℝ} (r B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ a, f a ≤ B * ∫ z, Phi ((a + r*z) / σ) ∂(gaussianReal 0 1))
    {c : ℝ} (hc : 0 < c) :
    BddAbove (Set.range fun a => Real.exp (-(c*a)) * f a) := by
  let C := mgf (fun x : ℝ => x) (gaussianReal 0 1) (-(c*σ))
  have hu (x : ℝ) : Phi x ≤ Real.exp (c*σ*x) * C := by
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun z : ℝ => z) x
      (neg_nonpos.mpr (mul_pos hc hσ).le) (integrable_exp_mul_gaussianReal _)
    rw [neg_neg] at h
    exact h
  refine ⟨B * ∫ z, Real.exp (c*r*z) * C ∂(gaussianReal 0 1), ?_⟩
  rintro _ ⟨a, rfl⟩
  refine (mul_le_mul_of_nonneg_left (hf a) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) hB
  · exact (integrable_Phi (by fun_prop)).const_mul _
  · exact (integrable_exp_mul_gaussianReal _).mul_const _
  · intro z
    refine (mul_le_mul_of_nonneg_left (hu _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, show -(c*a) + c*σ*((a + r*z)/σ) = c*r*z by field_simp; ring]

private lemma referenceAttains {m : ℕ} (hm : m ≠ 0) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) :
    ∃ b, referenceProfile m σ σ Δ ε = keepGap m σ σ Δ ε b ∨
      referenceProfile m σ σ Δ ε = replaceGap m σ σ Δ ε b := by
  have hP := continuous_Phi
  have hb (z : ℝ) : ‖Phi z ^ m‖ ≤ (1 : ℝ) := by
    rw [Real.norm_of_nonneg (pow_pos (Phi_pos _) _).le]
    exact pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le
  have hc : Continuous (H m σ σ) := by
    refine continuous_of_dominated (bound := fun _ => 1)
      (fun a => Continuous.aestronglyMeasurable (by fun_prop))
      (fun a => ae_of_all _ fun z => hb _) (integrable_const _) (ae_of_all _ fun z => ?_)
    fun_prop
  have hlim {l : Filter ℝ} [l.IsCountablyGenerated] {p : ℝ}
      (hl : ∀ z : ℝ, Tendsto (fun a => Phi ((a + σ*z)/σ) ^ m) l (𝓝 p)) :
      Tendsto (H m σ σ) l (𝓝 p) := by
    have he : (∫ _ : ℝ, p ∂(gaussianReal 0 1)) = p := by simp
    conv_rhs => rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun a => ae_of_all _ fun z => hb _) (integrable_const _) (ae_of_all _ hl)
  have hl : Tendsto (H m σ σ) atBot (𝓝 0) := by
    refine hlim fun z => ?_
    simpa [Function.comp_def, zero_pow hm] using
      (tendsto_Phi_atBot.comp ((tendsto_atBot_add_const_right atBot (σ*z) tendsto_id).atBot_div_const hσ)).pow m
  have hr : Tendsto (H m σ σ) atTop (𝓝 1) := by
    refine hlim fun z => ?_
    simpa [Function.comp_def] using
      (tendsto_Phi_atTop.comp ((tendsto_atTop_add_const_right atTop (σ*z) tendsto_id).atTop_div_const hσ)).pow m
  have hl' := hl.comp (tendsto_atBot_add_const_right atBot Δ tendsto_id)
  have hr' := hr.comp (tendsto_atTop_add_const_right atTop Δ tendsto_id)
  have hi (a : ℝ) : Integrable (fun z => Phi ((a + σ*z)/σ)^m) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => hb _)
  have hu (a : ℝ) : H m σ σ a ≤ ∫ z, Phi ((a + σ*z)/σ) ∂(gaussianReal 0 1) :=
    integral_mono (hi a) (integrable_Phi (by fun_prop))
      fun _ => pow_le_of_le_one (Phi_pos _).le (Phi_lt_one _).le hm
  have hg := Real.one_le_exp hε
  unfold referenceProfile
  rcases le_total (⨆ b, replaceGap m σ σ Δ ε b) (⨆ b, keepGap m σ σ Δ ε b) with h | h
  · have h0 : 0 < H m σ σ 0 := by
      rw [H, integral_pos_iff_support_of_nonneg (fun _ => (pow_pos (Phi_pos _) _).le) (hi 0)]
      have hs : Function.support (fun z => Phi ((0 + σ*z)/σ)^m) = Set.univ :=
        Set.eq_univ_of_forall fun z => (pow_pos (Phi_pos _) m).ne'
      rw [hs, measure_univ]
      exact one_pos
    obtain ⟨x, hx⟩ := positiveIncrement h0 hΔ hε (fun _ h => expTail hσ σ 1 zero_le_one
      (fun a => by simpa using hu a) h)
    obtain ⟨y, hy⟩ := attainedGap (f := keepGap m σ σ Δ ε) (x := x) (by unfold keepGap; fun_prop)
      (hl'.sub (hl.const_mul (Real.exp ε))) (hr'.sub (hr.const_mul (Real.exp ε)))
      (by simp) (by linarith) (sub_pos.mpr hx)
    exact ⟨y, Or.inl ((max_eq_left h).trans hy.symm)⟩
  · let f := fun a => 1 - H m σ σ (-a)
    have h1 : H m σ σ 0 < 1 := (hu 0).trans_lt (integral_Phi_lt_one (by fun_prop))
    have ht (a : ℝ) : f a ≤ m * ∫ z, Phi ((a + -σ*z)/σ) ∂(gaussianReal 0 1) := by
      have he : f a = ∫ z, 1 - Phi ((-a + σ*z)/σ)^m ∂(gaussianReal 0 1) := by
        rw [integral_sub (integrable_const _) (hi _)]
        simp [f, H]
      rw [he, ← integral_const_mul]
      refine integral_mono ((integrable_const _).sub (hi _))
        ((integrable_Phi (by fun_prop)).const_mul _) fun z => ?_
      rw [show (a + -σ*z)/σ = -((-a + σ*z)/σ) by ring, Phi_neg]
      have hh := one_add_mul_le_pow (a := Phi ((-a + σ*z)/σ) - 1)
        (by linarith [Phi_pos ((-a + σ*z)/σ)]) m
      rw [show 1 + (Phi ((-a + σ*z)/σ) - 1) = Phi ((-a + σ*z)/σ) by ring] at hh
      linarith
    obtain ⟨x, hx⟩ := positiveIncrement (f := f) (by simpa [f] using sub_pos.mpr h1) hΔ hε
      (fun _ h => expTail hσ (-σ) m (by positivity) ht h)
    have hp : 0 < replaceGap m σ σ Δ ε (-(x + Δ)) := by
      rw [replaceGap, show -(x + Δ) + Δ = -x by ring]
      exact sub_pos.mpr hx
    obtain ⟨y, hy⟩ := attainedGap (f := replaceGap m σ σ Δ ε) (by unfold replaceGap; fun_prop)
      ((hl.const_sub 1).sub ((hl'.const_sub 1).const_mul (Real.exp ε)))
      ((hr.const_sub 1).sub ((hr'.const_sub 1).const_mul (Real.exp ε)))
      (by linarith) (by simp) hp
    exact ⟨y, Or.inr ((max_eq_right h).trans hy.symm)⟩

/-- Sharp bound when the observer tests whether the named candidate won or lost. -/
theorem namedValues_isGreatest (h2 : 2 ≤ K) (a : Fin K)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (namedValues a σ Δ ε) (referenceProfile (K - 1) σ σ (2 * Δ) ε) := by
  refine ⟨?_, namedUpper h2 hσ hΔ hε a⟩
  cases K with
  | zero => omega
  | succ m =>
    exact fixedNameAttains a hσ hΔ (referenceAttains (by omega) hσ (by positivity) hε)

/-! ### Coupling by cumulative probabilities -/

open Set

private lemma matchIncreasing {F G : ℝ → ℝ} (hf : StrictMono F) (hg : StrictMono G)
    (cf : Continuous F) (cg : Continuous G) {u v : ℝ} (hu : u ≤ v)
    (h : ∀ x, G (x+u) ≤ F x ∧ F x ≤ G (x+v)) :
    ∃ e : ℝ ≃o ℝ, ∀ x, G (e x) = F x := by
  choose e _ he using fun x => intermediate_value_Icc (show x+u ≤ x+v by linarith)
    cg.continuousOn (show F x ∈ Set.Icc (G (x+u)) (G (x+v)) from h x)
  have hs : StrictMono e := fun x y hxy => hg.lt_iff_lt.mp (by rw [he, he]; exact hf hxy)
  have ho : Function.Surjective e := by
    intro y
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show y-v ≤ y-u by linarith)
      cf.continuousOn (show G y ∈ Set.Icc (F (y-v)) (F (y-u)) from
        ⟨by simpa using (h (y-v)).2, by simpa using (h (y-u)).1⟩)
    exact ⟨x, hg.injective ((he x).trans hx)⟩
  exact ⟨hs.orderIsoOfSurjective e ho, he⟩

private structure PositiveDensity (p : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  cont : Continuous p
  int : Integrable p

variable {p q : ℝ → ℝ}

private lemma massPositive (hp : PositiveDensity p) : 0 < ∫ x, p x :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) hp.cont hp.int
    (fun x => (hp.pos x).le) (hp.pos 0).ne'

private lemma cumulativeStrict (hp : PositiveDensity p) :
    StrictMono fun t => ∫ x in Iic t, p x := by
  intro x y hxy
  apply sub_pos.mp
  rw [intervalIntegral.integral_Iic_sub_Iic hp.int.integrableOn hp.int.integrableOn]
  exact intervalIntegral.integral_pos hxy hp.cont.continuousOn (fun t _ => (hp.pos t).le)
    ⟨x, ⟨le_rfl, hxy.le⟩, hp.pos x⟩

private lemma cumulativeContinuous (hp : PositiveDensity p) :
    Continuous fun t => ∫ x in Iic t, p x := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (hp.int.integrableOn (s := Iic (t+1))).continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (by linarith : t < t+1))

private lemma cumulativeOrder (hp : PositiveDensity p) (hq : PositiveDensity q)
    (he : (∫ x, p x) = ∫ x, q x)
    (hr : ∀ x y, x ≤ y → p x * q y ≤ q x * p y) (t : ℝ) :
    (∫ x in Iic t, p x) ≤ ∫ x in Iic t, q x := by
  rcases le_total (p t) (q t) with h | h
  · refine setIntegral_mono_on hp.int.integrableOn hq.int.integrableOn measurableSet_Iic
      fun x hx => (mul_le_mul_iff_left₀ (hq.pos t)).mp ?_
    exact (hr x t hx).trans (mul_le_mul_of_nonneg_left h (hq.pos x).le)
  · have hh : (∫ x in (Iic t)ᶜ, q x) ≤ ∫ x in (Iic t)ᶜ, p x := by
      refine setIntegral_mono_on hq.int.integrableOn hp.int.integrableOn measurableSet_Iic.compl
        fun x hx => (mul_le_mul_iff_right₀ (hp.pos t)).mp ?_
      exact (hr t x (le_of_not_ge hx)).trans (mul_le_mul_of_nonneg_right h (hp.pos x).le)
    linarith [integral_add_compl (s := Iic t) measurableSet_Iic hp.int,
      integral_add_compl (s := Iic t) measurableSet_Iic hq.int]

private noncomputable def densityLaw (p : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (p x))

private lemma densityApply (hp : PositiveDensity p) {E : Set ℝ} (hE : MeasurableSet E) :
    densityLaw p E = ENNReal.ofReal (∫ x in E, p x) := by
  rw [densityLaw, withDensity_apply _ hE,
    ofReal_integral_eq_lintegral_ofReal hp.int.integrableOn (ae_of_all _ fun x => (hp.pos x).le)]

private lemma matchLaw {μ ν : Measure ℝ} [IsFiniteMeasure μ] (e : ℝ ≃o ℝ)
    (h : ∀ t, ν (Iic (e t)) = μ (Iic t)) : MeasurePreserving e μ ν := by
  refine ⟨e.continuous.measurable, Measure.ext_of_Iic _ _ fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Measure.map_apply e.continuous.measurable measurableSet_Iic, h]
  congr 1
  ext t
  simp

private lemma coupleEqual (hp : PositiveDensity p) (hq : PositiveDensity q)
    {h : ℝ} (hh : 0 ≤ h) (he : (∫ x, p x) = ∫ x, q x)
    (hr : ∀ x y, x ≤ y → p x * q y ≤ q x * p y)
    (hl : ∀ x y, x ≤ y → q (x-h) * p y ≤ p x * q (y-h)) :
    ∃ e : ℝ ≃o ℝ, (∀ x, x-h ≤ e x ∧ e x ≤ x) ∧
      MeasurePreserving e (densityLaw p) (densityLaw q) := by
  have hs : PositiveDensity (fun x => q (x-h)) := by
    refine ⟨fun x => hq.pos _, hq.cont.comp (by fun_prop : Continuous fun x : ℝ => x-h), ?_⟩
    exact (measurePreserving_sub_right volume h).integrable_comp_of_integrable hq.int
  have hb (x : ℝ) : (∫ y in Iic (x + -h), q y) ≤ (∫ y in Iic x, p y) ∧
      (∫ y in Iic x, p y) ≤ (∫ y in Iic (x + 0), q y) := by
    refine ⟨?_, by simpa using cumulativeOrder hp hq he hr x⟩
    have ht := cumulativeOrder hs hp ((integral_sub_right_eq_self q h).trans he.symm) hl x
    rw [← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self _ h]
    refine le_trans (le_of_eq ?_) ht
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [indicator, Set.mem_Iic, ← sub_eq_add_neg, sub_le_sub_iff_right]
  obtain ⟨e, heq⟩ := matchIncreasing (cumulativeStrict hp) (cumulativeStrict hq)
    (cumulativeContinuous hp) (cumulativeContinuous hq) (neg_nonpos.mpr hh) hb
  have : IsFiniteMeasure (densityLaw p) := isFiniteMeasure_withDensity_ofReal hp.int.2
  refine ⟨e, fun x => ?_, matchLaw e fun t => ?_⟩
  · have hx := hb x
    rw [← heq x] at hx
    simpa [sub_eq_add_neg] using And.intro ((cumulativeStrict hq).le_iff_le.mp hx.1)
      ((cumulativeStrict hq).le_iff_le.mp hx.2)
  · rw [densityApply hq measurableSet_Iic, densityApply hp measurableSet_Iic, heq]

private lemma scaledDensity (hp : PositiveDensity p) {c : ℝ} (hc : 0 < c) :
    PositiveDensity (fun x => c * p x) :=
  ⟨fun x => mul_pos hc (hp.pos x), continuous_const.mul hp.cont, hp.int.const_mul _⟩

private lemma moveSlice (hp : PositiveDensity p) (hq : PositiveDensity q)
    {h : ℝ} (hh : 0 ≤ h) (hr : ∀ x y, x ≤ y → p x * q y ≤ q x * p y)
    (hl : ∀ x y, x ≤ y → q (x-h) * p y ≤ p x * q (y-h))
    {E D : Set ℝ} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (he : ∀ x ∈ E, ∀ y, x-h ≤ y → y ≤ x → y ∈ D) :
    (∫ x, q x) * (∫ x in E, p x) ≤ (∫ x, p x) * (∫ x in D, q x) := by
  have ha := scaledDensity hp (massPositive hq)
  have hb := scaledDensity hq (massPositive hp)
  obtain ⟨e, heq, hm⟩ := coupleEqual ha hb hh
    (by rw [integral_const_mul, integral_const_mul, mul_comm])
    (fun x y hxy => by
      convert mul_le_mul_of_nonneg_left (hr x y hxy)
        (mul_pos (massPositive hp) (massPositive hq)).le using 1 <;> ring)
    (fun x y hxy => by
      convert mul_le_mul_of_nonneg_left (hl x y hxy)
        (mul_pos (massPositive hp) (massPositive hq)).le using 1 <;> ring)
  have hi := (measure_mono (μ := densityLaw (fun x => (∫ t, q t) * p x))
    (show E ⊆ e ⁻¹' D from fun x hx => he x hx _ (heq x).1 (heq x).2)).trans_eq
    (hm.measure_preimage hD.nullMeasurableSet)
  rw [densityApply ha hE, densityApply hb hD, integral_const_mul, integral_const_mul] at hi
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (massPositive hp).le
    (integral_nonneg fun x => (hq.pos x).le))).mp hi

/-- Quantile map for the largest of finitely many shifted standard normals.
Its displacement is increasing and lies between the given score bounds. -/
theorem groupQuantile {I : Type} [Fintype I] [Nonempty I] (b : I → ℝ)
    {u v : ℝ} (hl : ∀ i, u ≤ b i) (hr : ∀ i, b i ≤ v) :
    ∃ e : ℝ ≃o ℝ, (∀ x, ∏ i, Phi (e x - b i) = Phi x ^ Fintype.card I) ∧
      Monotone (fun x => e x - x) ∧ ∀ x, e x - x ∈ Set.Icc u v := by
  let F := fun x => Phi x ^ Fintype.card I
  let G := fun x => ∏ i, Phi (x - b i)
  have hf : StrictMono F := fun x y hxy =>
    pow_lt_pow_left₀ (Phi_strictMono hxy) (Phi_pos _).le Fintype.card_ne_zero
  have hg : StrictMono G := fun x y hxy => prod_lt_prod_of_nonempty₀
    (fun _ _ => Phi_pos _) (fun i _ => Phi_strictMono (sub_lt_sub_right hxy (b i)))
    Finset.univ_nonempty
  have hb (x : ℝ) : G (x+u) ≤ F x ∧ F x ≤ G (x+v) := by
    rw [show F x = ∏ _ : I, Phi x by simp [F]]
    exact ⟨prod_le_prod₀ (fun i _ => (Phi_pos _).le)
      (fun i _ => Phi_strictMono.monotone (by linarith [hl i])),
      prod_le_prod₀ (fun i _ => (Phi_pos _).le)
      (fun i _ => Phi_strictMono.monotone (by linarith [hr i]))⟩
  have := continuous_Phi
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨e, he⟩ := matchIncreasing hf hg (by unfold F; fun_prop) (by unfold G; fun_prop)
    ((hl i).trans (hr i)) hb
  refine ⟨e, he, ?_, fun x => ?_⟩
  · intro x y hxy
    obtain ⟨t, ht, hu⟩ := StopTime.prod_Phi_shift_le (Finset.univ_nonempty (α := I))
      (T := Fintype.card I) (by simp) (sub_nonneg.mpr hxy) (fun i => e x - b i)
    have te : x = t := hf.injective ((he x).symm.trans ht)
    subst t
    have hw : G (e x + (y-x)) ≤ G (e y) := by
      rw [he, show F y = Phi (x + (y-x)) ^ Fintype.card I by simp [F]]
      simpa only [G, add_sub_right_comm] using hu
    linarith [hg.le_iff_le.mp hw]
  · have hx := hb x
    rw [← he x] at hx
    constructor <;> linarith [hg.le_iff_le.mp hx.1, hg.le_iff_le.mp hx.2]

/-! ### Densities of the two maxima at a fixed gap -/

variable {j l : ℕ}

/-- Density of the largest of a positive number of independent standard normals. -/
noncomputable def topPDF (j : ℕ) (x : ℝ) : ℝ := j * Phi x ^ (j-1) * phi x

private lemma topBound (j : ℕ) (x : ℝ) : topPDF j x ≤ j * phi x :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (Phi_pos _).le (Phi_lt_one _).le)) (phi_pos x).le

private lemma topDensity (hj : 0 < j) : PositiveDensity (topPDF j) := by
  have hp (x : ℝ) : 0 < topPDF j x :=
    mul_pos (mul_pos (by positivity) (pow_pos (Phi_pos _) _)) (phi_pos x)
  have hc : Continuous (topPDF j) := (continuous_const.mul (continuous_Phi.pow _)).mul continuous_phi
  refine ⟨hp, hc, ((integrable_gaussianPDFReal 0 1).const_mul (j : ℝ)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_of_nonneg (hp x).le]
  exact topBound j x

private lemma topCDF (hj : 0 < j) (t : ℝ) :
    (∫ x in Iic t, topPDF j x) = Phi t ^ j := by
  have hd (x : ℝ) : HasDerivAt (fun y => Phi y ^ j) (topPDF j x) x := (hasDerivAt_Phi x).pow j
  simpa [zero_pow hj.ne'] using integral_Iic_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => hd x) (topDensity hj).int.integrableOn (tendsto_Phi_atBot.pow j)

private lemma topMass (hj : 0 < j) : (∫ x, topPDF j x) = 1 := by
  have hd (x : ℝ) : HasDerivAt (fun y => Phi y ^ j) (topPDF j x) x := (hasDerivAt_Phi x).pow j
  simpa [zero_pow hj.ne'] using integral_of_hasDerivAt_of_tendsto hd (topDensity hj).int
    (tendsto_Phi_atBot.pow j) (tendsto_Phi_atTop.pow j)

private lemma shiftedPhiRatio {s : ℝ} (hs : 0 ≤ s) :
    Antitone fun x => Phi (x + s) / Phi x := by
  have hr : Antitone fun x => phi x / Phi x := by
    have hd (x : ℝ) := (hasDerivAt_phi x).div (hasDerivAt_Phi x) (Phi_pos x).ne'
    refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
    change deriv (phi / Phi) x ≤ 0
    rw [(hd x).deriv]
    have hx : 0 ≤ x * Phi x + phi x := by
      rcases le_or_gt 0 x with h | h
      · exact add_nonneg (mul_nonneg h (Phi_pos _).le) (phi_pos _).le
      · have hm := Phi_neg_lt_mills (neg_pos.mpr h)
        rw [neg_neg, phi_neg, lt_div_iff₀ (neg_pos.mpr h)] at hm
        linarith
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg (phi_pos x).le hx]) (sq_nonneg _)
  have hd (x : ℝ) := ((hasDerivAt_Phi (x + s)).comp_add_const x s).div
    (hasDerivAt_Phi x) (Phi_pos x).ne'
  refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
  change deriv ((fun y => Phi (y + s)) / Phi) x ≤ 0
  rw [(hd x).deriv]
  have h := (div_le_div_iff₀ (Phi_pos (x+s)) (Phi_pos x)).mp (hr (le_add_of_nonneg_right hs))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private lemma shiftedTop (hj : 0 < j) {s x y : ℝ} (hs : 0 ≤ s) (hxy : x ≤ y) :
    topPDF j x * topPDF j (y+s) ≤ topPDF j (x+s) * topPDF j y := by
  have he (z : ℝ) : topPDF j (z+s) / topPDF j z =
      (Phi (z+s) / Phi z) ^ (j-1) * Real.exp (-s*z-s^2/2) := by
    have hφ : phi (z+s) = phi z * Real.exp (-s*z-s^2/2) := by
      rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add]
      ring_nf
    unfold topPDF
    rw [hφ, div_pow]
    have := Phi_pos z
    have := phi_pos z
    field_simp
  rw [mul_comm (topPDF j x), ← div_le_div_iff₀ ((topDensity hj).pos y) ((topDensity hj).pos x), he, he]
  exact mul_le_mul (pow_le_pow_left₀ (div_pos (Phi_pos _) (Phi_pos _)).le
    (shiftedPhiRatio hs hxy) _) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    (pow_nonneg (div_pos (Phi_pos _) (Phi_pos _)).le _)

private noncomputable def slicePDF (j l : ℕ) (d x : ℝ) := topPDF j x * topPDF l (x+d)

private lemma sliceDensity (hj : 0 < j) (hl : 0 < l) (d : ℝ) :
    PositiveDensity (slicePDF j l d) := by
  have ha := topDensity hj
  have hb := topDensity hl
  have hc : Continuous (fun x => topPDF l (x+d)) := hb.cont.comp (continuous_id.add continuous_const)
  refine ⟨fun x => mul_pos (ha.pos _) (hb.pos _), ha.cont.mul hc,
    ha.int.mul_bdd (c := l * phi 0) hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_of_nonneg (hb.pos _).le]
  refine (topBound l _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [phi_eq, phi_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (x+d)]

/-- Coupling inequality at two gaps. The outside maximum minus the inside maximum
increases by `h`. The inside coordinate decreases by an amount in `[0,h]`. -/
private lemma sliceTransport (hj : 0 < j) (hl : 0 < l) (d : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {E D : Set ℝ} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (he : ∀ x ∈ E, ∀ y, x-h ≤ y → y ≤ x → y ∈ D) :
    (∫ x, slicePDF j l (d+h) x) * (∫ x in E, slicePDF j l d x) ≤
    (∫ x, slicePDF j l d x) * (∫ x in D, slicePDF j l (d+h) x) := by
  refine moveSlice (sliceDensity hj hl d) (sliceDensity hj hl (d+h)) hh ?_ ?_ hE hD he
  · intro x y hxy
    unfold slicePDF
    rw [← add_assoc x, ← add_assoc y]
    convert mul_le_mul_of_nonneg_left (shiftedTop hl hh (add_le_add_left hxy d))
      (mul_pos ((topDensity hj).pos x) ((topDensity hj).pos y)).le using 1 <;> ring
  · intro x y hxy
    unfold slicePDF
    rw [show x-h+(d+h) = x+d by ring, show y-h+(d+h) = y+d by ring]
    have ht := shiftedTop hj hh (sub_le_sub_right hxy h)
    rw [sub_add_cancel, sub_add_cancel] at ht
    convert mul_le_mul_of_nonneg_right ht
      (mul_pos ((topDensity hl).pos (x+d)) ((topDensity hl).pos (y+d))).le using 1 <;> ring

/-- Probability that a group of size `j` with common lead `t` wins against `l` rivals. -/
noncomputable def groupWin (j l : ℕ) (t : ℝ) : ℝ :=
  ∫ x, topPDF j x * Phi (x+t) ^ l

private lemma byGap (hj : 0 < j) (hl : 0 < l) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Integrable (fun d => ∫ x in {x | (x,x+d) ∈ S}, slicePDF j l d x) ∧
    (∫ x, topPDF j x * ∫ y in {y | (x,y) ∈ S}, topPDF l y) =
      ∫ d, ∫ x in {x | (x,x+d) ∈ S}, slicePDF j l d x := by
  let f := S.indicator (fun z => topPDF j z.1 * topPDF l z.2)
  have hi : Integrable f (volume.prod volume) :=
    ((topDensity hj).int.mul_prod (topDensity hl).int).indicator hS
  have hu : Integrable (fun z : ℝ × ℝ => f (z.1,z.1+z.2)) (volume.prod volume) :=
    (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hi
  have hd (d : ℝ) : (∫ x in {x | (x,x+d) ∈ S}, slicePDF j l d x) = ∫ x, f (x,x+d) := by
    have hm : MeasurableSet {x : ℝ | (x,x+d) ∈ S} :=
      hS.preimage (by fun_prop : Measurable fun x : ℝ => (x,x+d))
    rw [← integral_indicator hm]
    rfl
  simp_rw [hd]
  refine ⟨hu.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun x d => f (x,x+d)) hu]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hm : MeasurableSet {y : ℝ | (x,y) ∈ S} :=
    hS.preimage (by fun_prop : Measurable fun y : ℝ => (x,y))
  dsimp only
  rw [← integral_const_mul, ← integral_indicator hm]
  exact (integral_add_left_eq_self (fun y => f (x,y)) x).symm

private noncomputable def gapPDF (j l : ℕ) (d : ℝ) := ∫ x, slicePDF j l d x

private lemma gapIntegral (hj : 0 < j) (hl : 0 < l) :
    Integrable (gapPDF j l) ∧ (∫ d, gapPDF j l d) = 1 := by
  have h := byGap hj hl MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true, setIntegral_univ, topMass hl, mul_one, topMass hj] at h
  exact ⟨h.1, h.2.symm⟩

private lemma gapCDF (hj : 0 < j) (hl : 0 < l) (t : ℝ) :
    (∫ d in Iio t, gapPDF j l d) = groupWin j l t := by
  have h := (byGap hj hl (S := {z | z.2 < z.1 + t})
    (measurableSet_lt (by fun_prop) (by fun_prop))).2
  have he (x : ℝ) : (∫ y in {y | y < x+t}, topPDF l y) = Phi (x+t) ^ l := by
    rw [← topCDF hl, integral_Iic_eq_integral_Iio]
    rfl
  simp only [Set.mem_ofPred_eq, he, add_lt_add_iff_left] at h
  rw [← integral_indicator measurableSet_Iio, groupWin, h]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  by_cases hd : d < t <;> simp [hd, gapPDF]

/-! ### Reduction to a threshold on the gap -/

private lemma thresholdBound {r w : ℝ → ℝ} (hr : Antitone r)
    (hb : ∀ x, r x ∈ Set.Icc (0:ℝ) 1) (hw : Integrable w)
    {a b M : ℝ} (ha : ∀ x < a, r x = 1) (hc : ∀ x, b ≤ x → r x = 0)
    (hM : ∀ t ∈ Set.Icc a b, (∫ x in Iio t, w x) ≤ M) :
    (∫ x, w x * r x) ≤ M := by
  let U := Set.Ioo (0:ℝ) 1
  let ν := volume.restrict U
  let f := fun u x => ({x | u < r x} : Set ℝ).indicator w x
  have hf : Integrable (Function.uncurry f) (ν.prod volume) := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 < r z.2} :=
      measurableSet_lt measurable_fst (hr.measurable.comp measurable_snd)
    have hi : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrable_const _
    have h := (hi.mul_prod hw).indicator hm
    simp only [one_mul] at h
    exact h
  have hinner (x : ℝ) : w x * r x = ∫ u, f u x ∂ν := by
    have he : (fun u => f u x) = (Iio (r x)).indicator (fun _ : ℝ => w x) := by
      ext u
      simp [f, indicator]
    rw [he, show ν = volume.restrict U from rfl, setIntegral_indicator measurableSet_Iio]
    have hs : U ∩ Iio (r x) = Set.Ioo 0 (r x) := by
      ext u
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (hb x).2⟩, h.2⟩⟩
    rw [hs, setIntegral_const, Real.volume_real_Ioo_of_le (hb x).1, sub_zero, smul_eq_mul, mul_comm]
  simp_rw [hinner]
  rw [← integral_integral_swap hf]
  have hconst : (∫ _ in U, M) = M := by simp [U, Real.volume_real_Ioo]
  refine le_trans ?_ hconst.le
  refine setIntegral_mono_on hf.integral_prod_left (integrable_const _) measurableSet_Ioo
    fun u hu => ?_
  let S := {x | u < r x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hr.measurable
  have hsmall (x : ℝ) (hx : x < a) : x ∈ S := by
    show u < r x
    rw [ha x hx]
    exact hu.2
  have hbig : b ∈ upperBounds S := by
    intro x hx
    by_contra! h
    exact (show u < r x from hx).not_ge ((hc x h.le).le.trans hu.1.le)
  have hn : S.Nonempty := ⟨a-1, hsmall _ (by linarith)⟩
  have hd : BddAbove S := ⟨b, hbig⟩
  have ht : a ≤ sSup S := by
    by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    exact hx.not_ge (le_csSup hd (hsmall x hx'))
  have he : S =ᵐ[volume] Iio (sSup S) := by
    filter_upwards [Iio_ae_eq_Iic (μ := volume) (a := sSup S)] with x hx
    apply propext
    constructor
    · intro hx'
      rw [hx]
      exact le_csSup hd hx'
    · intro hx'
      obtain ⟨y, hy, hy'⟩ := (lt_csSup_iff hd hn).mp hx'
      exact lt_of_lt_of_le (show u < r y from hy) (hr hy'.le)
  change (∫ x, S.indicator w x) ≤ M
  rw [integral_indicator hs, setIntegral_congr_set he]
  exact hM _ ⟨ht, csSup_le hn hbig⟩

private noncomputable def competition (j l : ℕ) (f g : ℝ → ℝ) (s : ℝ) :=
  ∫ x, topPDF j x * ∫ y in {y | g y < f x + s}, topPDF l y

private lemma competitionBound (hj : 0 < j) (hl : 0 < l) {f g : ℝ ≃o ℝ}
    (hf : Monotone fun x => f x - x) (hg : Monotone fun x => g x - x)
    {a b : ℝ} (hb : ∀ x y, f x - x - (g y - y) ∈ Set.Icc a b)
    {s : ℝ} (hs : 0 ≤ s) (ε M : ℝ)
    (hM : ∀ t ∈ Set.Icc a b, groupWin j l (t+s) - Real.exp ε * groupWin j l t ≤ M) :
    competition j l f g s - Real.exp ε * competition j l f g 0 ≤ M := by
  let E := fun t d : ℝ => {x : ℝ | g (x+d) < f x + t}
  let A := fun t d => ∫ x in E t d, slicePDF j l d x
  let p := gapPDF j l
  let r := fun d => A 0 d / p d
  have hm (t d : ℝ) : MeasurableSet (E t d) :=
    measurableSet_lt (g.continuous.comp (continuous_id.add continuous_const)).measurable
      (f.continuous.add continuous_const).measurable
  have he (t : ℝ) : Integrable (A t) ∧ competition j l f g t = ∫ d, A t d :=
    byGap hj hl (S := {z | g z.2 < f z.1 + t})
      (measurableSet_lt (g.continuous.measurable.comp measurable_snd)
        ((f.continuous.measurable.comp measurable_fst).add measurable_const))
  have hp (d : ℝ) : 0 < p d := massPositive (sliceDensity hj hl d)
  have hr (d : ℝ) : r d ∈ Set.Icc (0:ℝ) 1 := by
    have hd := sliceDensity hj hl d
    exact ⟨div_nonneg (integral_nonneg fun x => (hd.pos x).le) (hp d).le,
      (div_le_one (hp d)).mpr (setIntegral_le_integral hd.int (ae_of_all _ fun x => (hd.pos x).le))⟩
  have hmove (d t h : ℝ) (hh : 0 ≤ h) :
      A t (d+h) / p (d+h) ≤ A (t-h) d / p d := by
    apply (div_le_div_iff₀ (hp _) (hp _)).mpr
    rw [mul_comm (A t _), mul_comm (A (t-h) _)]
    -- The coupling carries a failure at the smaller gap to a failure at the larger gap.
    have hu := sliceTransport hj hl d hh (hm (t-h) d).compl (hm t (d+h)).compl
      (fun x hx y hy hy' => by
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx ⊢
        have h1 : f y - y ≤ f x - x := hf hy'
        have h2 : g (x+d) - (x+d) ≤ g (y+(d+h)) - (y+(d+h)) := hg (by linarith)
        linarith)
    rw [setIntegral_compl (hm (t-h) d) (sliceDensity hj hl d).int,
      setIntegral_compl (hm t (d+h)) (sliceDensity hj hl (d+h)).int] at hu
    change p (d+h) * (p d - A (t-h) d) ≤ p d * (p (d+h) - A t (d+h)) at hu
    linarith
  have hanti : Antitone r := by
    intro x y hxy
    have ha := hmove x (y-x) (y-x) (by linarith)
    rw [sub_self, add_sub_cancel] at ha
    refine le_trans (div_le_div_of_nonneg_right ?_ (hp y).le) ha
    exact setIntegral_mono_set (sliceDensity hj hl y).int.integrableOn
      (ae_of_all _ fun x => ((sliceDensity hj hl y).pos x).le)
      (Eventually.of_forall fun z hz => by
        simp only [E, Set.mem_ofPred_eq] at hz ⊢
        linarith)
  have hone (d : ℝ) (hd : d < a) : r d = 1 := by
    have hu : E 0 d = Set.univ := Set.eq_univ_of_forall fun x => by
      show g (x+d) < f x + 0
      linarith [(hb x (x+d)).1]
    unfold r A
    rw [hu, setIntegral_univ]
    exact div_self (hp d).ne'
  have hzero (d : ℝ) (hd : b ≤ d) : r d = 0 := by
    have hu : E 0 d = ∅ := Set.eq_empty_of_forall_notMem fun x => by
      show ¬g (x+d) < f x + 0
      linarith [(hb x (x+d)).2]
    simp [r, A, hu]
  let w := fun d => p (d+s) - Real.exp ε * p d
  have hi : Integrable p := (gapIntegral hj hl).1
  have hi' : Integrable (fun d => p (d+s)) :=
    (measurePreserving_add_right volume s).integrable_comp_of_integrable hi
  have hw : Integrable w := hi'.sub (hi.const_mul _)
  have hw' : Integrable (fun d => w d * r d) := by
    refine hw.mul_bdd (c := 1) hanti.measurable.aestronglyMeasurable (ae_of_all _ fun d => ?_)
    rw [Real.norm_of_nonneg (hr d).1]
    exact (hr d).2
  have his : Integrable (fun d => A s (d+s)) :=
    (measurePreserving_add_right volume s).integrable_comp_of_integrable (he s).1
  have hiz := (he 0).1.const_mul (Real.exp ε)
  rw [(he s).2, (he 0).2, ← integral_add_right_eq_self (A s) s,
    ← integral_const_mul, ← integral_sub his hiz]
  refine le_trans (integral_mono (his.sub hiz) hw' ?_) (thresholdBound hanti hr hw hone hzero ?_)
  · intro d
    have ht := hmove d s s hs
    rw [sub_self] at ht
    have hu := (div_le_iff₀ (hp _)).mp ht
    change A s (d+s) - Real.exp ε * A 0 d ≤ (p (d+s) - Real.exp ε * p d) * r d
    have hd : p d * r d = A 0 d := mul_div_cancel₀ _ (hp d).ne'
    change A s (d+s) ≤ r d * p (d+s) at hu
    rw [sub_mul, mul_assoc, hd, mul_comm (p (d+s))]
    exact sub_le_sub_right hu _
  · intro t ht
    unfold w
    rw [integral_sub hi'.integrableOn (hi.const_mul _).integrableOn, integral_const_mul]
    have hx : (∫ d in Iio t, p (d+s)) = ∫ d in Iio (t+s), p d := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_add_right_eq_self ((Iio (t+s)).indicator p) s]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [indicator]
    rw [hx]
    unfold p
    rw [gapCDF hj hl, gapCDF hj hl]
    exact hM t ht

/-! ### The winning index and the two groups -/

private noncomputable abbrev samples (I : Type) [Fintype I] :=
  Measure.pi fun _ : I => gaussianReal 0 1

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

private noncomputable def highest (b z : I → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b i + z i

private lemma continuousHighest (b : I → ℝ) : Continuous (highest b) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.add (continuous_apply i)

private lemma highestLaw (b : I → ℝ) (f : ℝ ≃o ℝ)
    (hf : ∀ x, ∏ i, Phi (f x - b i) = Phi x ^ Fintype.card I) :
    (samples I).map (highest b) = (densityLaw (topPDF (Fintype.card I))).map f := by
  have hi : 0 < Fintype.card I := Fintype.card_pos
  have : IsFiniteMeasure (densityLaw (topPDF (Fintype.card I))) :=
    isFiniteMeasure_withDensity_ofReal (topDensity hi).int.2
  symm
  refine (matchLaw f ?_).map_eq
  intro x
  have he : highest b ⁻¹' Iic (f x) = Set.univ.pi fun i => Iic (f x - b i) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, highest, Finset.sup'_le_iff,
      Set.mem_pi, Set.mem_univ, Finset.mem_univ, forall_const]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  rw [Measure.map_apply (continuousHighest b).measurable measurableSet_Iic,
    he, Measure.pi_pi, densityApply (topDensity hi) measurableSet_Iic, topCDF hi, ← hf]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (Phi_pos _).le)]
  simp [Phi, ofReal_measureReal]

private lemma pairedMaximaLaw (b : I → ℝ) (c : J → ℝ) (f g : ℝ ≃o ℝ)
    (hf : ∀ x, ∏ i, Phi (f x - b i) = Phi x ^ Fintype.card I)
    (hg : ∀ y, ∏ i, Phi (g y - c i) = Phi y ^ Fintype.card J) (t : ℝ) :
    ((samples I).prod (samples J)).real {z | highest c z.2 < highest b z.1 + t} =
      competition (Fintype.card I) (Fintype.card J) f g t := by
  have hj : 0 < Fintype.card I := Fintype.card_pos
  have hl : 0 < Fintype.card J := Fintype.card_pos
  have hprob {m : ℕ} (hm : 0 < m) : IsProbabilityMeasure (densityLaw (topPDF m)) :=
    ⟨by rw [densityApply (topDensity hm) MeasurableSet.univ, setIntegral_univ, topMass hm,
      ENNReal.ofReal_one]⟩
  have := hprob hj
  have := hprob hl
  let S := {z : ℝ × ℝ | z.2 < z.1 + t}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  have hb := (continuousHighest b).measurable
  have hc := (continuousHighest c).measurable
  have hm := f.continuous.measurable.prodMap g.continuous.measurable
  change ((samples I).prod (samples J)).real
    ((Prod.map (highest b) (highest c)) ⁻¹' S) = _
  rw [measureReal_def, ← Measure.map_apply (hb.prodMap hc) hs, ← Measure.map_prod_map _ _ hb hc,
    highestLaw b f hf, highestLaw c g hg, Measure.map_prod_map _ _ f.continuous.measurable
      g.continuous.measurable, Measure.map_apply hm hs, ← measureReal_def,
    integralSections _ _ (hs.preimage hm)]
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul
    (topDensity hj).cont.measurable.ennreal_ofReal (by simp)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hD : MeasurableSet {y | g y < f x + t} :=
    measurableSet_lt g.continuous.measurable measurable_const
  change (ENNReal.ofReal (topPDF _ x)).toReal •
    (densityLaw (topPDF (Fintype.card J))).real {y | g y < f x + t} = _
  rw [ENNReal.toReal_ofReal ((topDensity hj).pos x).le, measureReal_def,
    densityApply (topDensity hl) hD,
    ENNReal.toReal_ofReal (integral_nonneg fun y => ((topDensity hl).pos y).le)]
  rfl

private lemma sumWithin (σ : ℝ) (n : Fin K → ℝ) (A : Finset (Fin K))
    (S : Set (Fin K → ℝ))
    (hs : ∀ (z : Fin K → ℝ) j, j ∈ A → (∀ i, i ≠ j → n i + σ*z i < n j + σ*z j) → z ∈ S) :
    ∑ j ∈ A, winProb σ n j ≤ (samples (Fin K)).real S := by
  let W := fun j => {z : Fin K → ℝ | ∀ i, i ≠ j → n i + σ*z i < n j + σ*z j}
  have hm (j : Fin K) : MeasurableSet (W j) := by
    have he : W j = ⋂ i, ⋂ _ : i ≠ j, {z | n i + σ*z i < n j + σ*z j} := by
      ext z
      simp [W]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  have he : ∑ j ∈ A, winProb σ n j = (samples (Fin K)).real (⋃ j ∈ A, W j) := by
    rw [measureReal_biUnion_finset (μ := samples (Fin K)) (s := A) (f := W) (fun i _ j _ hij =>
      Set.disjoint_left.mpr fun _ hi hj => lt_asymm (hi j hij.symm) (hj i hij)) fun j _ => hm j]
    rfl
  rw [he]
  refine measureReal_mono fun z hz => ?_
  obtain ⟨j, hj, hw⟩ := Set.mem_iUnion₂.mp hz
  exact hs z j hj hw

private lemma compareGroup (hσ : 0 < σ) (A : Finset (Fin K))
    [Nonempty {i // i ∈ A}] [Nonempty {i // i ∉ A}]
    (b : Fin K → ℝ) (f g : ℝ ≃o ℝ)
    (hf : ∀ x, ∏ i : {i // i ∈ A}, Phi (f x - b i) = Phi x ^ Fintype.card {i // i ∈ A})
    (hg : ∀ y, ∏ i : {i // i ∉ A}, Phi (g y - b i) = Phi y ^ Fintype.card {i // i ∉ A})
    (n : Fin K → ℝ) (t : ℝ) :
    ((∀ i ∈ A, ∀ k ∉ A, n i - n k ≤ σ * (b i - b k + t)) →
      ∑ i ∈ A, winProb σ n i ≤ competition A.card (K-A.card) f g t) ∧
    ((∀ i ∈ A, ∀ k ∉ A, σ * (b i - b k + t) ≤ n i - n k) →
      competition A.card (K-A.card) f g t ≤ ∑ i ∈ A, winProb σ n i) := by
  let u := fun i : {i // i ∈ A} => b i
  let v := fun i : {i // i ∉ A} => b i
  let S : Set (({i // i ∈ A} → ℝ) × ({i // i ∉ A} → ℝ)) :=
    {z | highest v z.2 < highest u z.1 + t}
  have hm : MeasurableSet S := measurableSet_lt
    ((continuousHighest v).comp continuous_snd).measurable
    (((continuousHighest u).comp continuous_fst).add continuous_const).measurable
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin K => gaussianReal 0 1)
    (fun i => i ∈ A)
  let R := {z : Fin K → ℝ | highest v (fun i => z i) < highest u (fun i => z i) + t}
  have hr : MeasurableSet R := mp.measurable hm
  have he : (samples (Fin K)).real R =
      ((samples {i // i ∈ A}).prod (samples {i // i ∉ A})).real S := by
    refine (congrArg ENNReal.toReal (mp.measure_preimage hm.nullMeasurableSet)).trans ?_
    unfold samples
    rw [measureReal_def]
    congr
    exact Subsingleton.elim _ _
  have hq := he.trans (pairedMaximaLaw u v f g hf hg t)
  have hi : Fintype.card {i // i ∈ A} = A.card := Fintype.card_coe A
  have hk : Fintype.card {i // i ∉ A} = K-A.card := by
    rw [Fintype.card_subtype_compl, hi, Fintype.card_fin]
  rw [hi, hk] at hq
  rw [← hq]
  constructor
  · intro h
    refine sumWithin σ n A R fun z i hi' hw => ?_
    change highest v _ < highest u _ + t
    have hv : b i + z i ≤ highest u (fun i => z i) :=
      Finset.le_sup' (fun k => u k + z k) (Finset.mem_univ ⟨i,hi'⟩)
    rw [highest, Finset.sup'_lt_iff]
    intro k _
    have hk' : k.val ≠ i := fun he => k.property (he.symm ▸ hi')
    apply lt_of_lt_of_le _ (add_le_add_left hv t)
    change b k + z k < b i + z i + t
    apply (mul_lt_mul_iff_right₀ hσ).mp
    linarith [hw k hk', h i hi' k k.property]
  · intro h
    have ht := sumWithin σ n Aᶜ Rᶜ (fun z k hk' hw hz => by
      have hnot := Finset.mem_compl.mp hk'
      have hv : b k + z k ≤ highest v (fun i => z i) :=
        Finset.le_sup' (fun i => v i + z i) (Finset.mem_univ ⟨k,hnot⟩)
      apply (show highest v (fun i => z i) < highest u (fun i => z i) + t from hz).not_ge
      refine le_trans (le_sub_iff_add_le.mp ?_) hv
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi' : i.val ≠ k := fun he => hnot (he ▸ i.property)
      change b i + z i ≤ b k + z k - t
      apply (mul_le_mul_iff_right₀ hσ).mp
      linarith [hw i hi', h i i.property k hnot])
    rw [probReal_compl_eq_one_sub hr] at ht
    have hh : 0 < Fintype.card {i // i ∈ A} := Fintype.card_pos
    have hs := sum_winProb (K := K) (by have := A.card_le_univ; simp at this; omega) hσ n
    rw [← Finset.sum_add_sum_compl A] at hs
    linarith

private lemma outsideExists (A : Finset (Fin K)) (ha : A.card < K) :
    Nonempty {i // i ∉ A} := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  exact ⟨k, Finset.mem_compl.mp hk⟩

private lemma uniformGroup (hσ : 0 < σ) (A : Finset (Fin K))
    (ha : 0 < A.card) (hc : A.card < K) (n : Fin K → ℝ) (t : ℝ)
    (hn : ∀ i ∈ A, ∀ k ∉ A, n i - n k = σ * t) :
    ∑ i ∈ A, winProb σ n i = groupWin A.card (K-A.card) t := by
  have : Nonempty {i // i ∈ A} := Fintype.card_pos_iff.mp (by simpa using ha)
  have := outsideExists A hc
  have h := compareGroup hσ A (fun _ => 0) (OrderIso.refl ℝ) (OrderIso.refl ℝ)
    (by simp) (by simp) n t
  simp only [sub_self, zero_add] at h
  refine (le_antisymm (h.1 (fun i hi k hk => (hn i hi k hk).le))
    (h.2 (fun i hi k hk => (hn i hi k hk).ge))).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he := topCDF (show 0 < K-A.card by omega) (x+t)
  rw [integral_Iic_eq_integral_Iio] at he
  exact congrArg (topPDF A.card x * ·) he

private lemma eventUpper (hσ : 0 < σ) (A : Finset (Fin K)) (ha : 0 < A.card)
    (hc : A.card < K) (n q b : Fin K → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ i ∈ A, ∀ k ∉ A, n i - n k ≤ σ * (b i - b k + s))
    (hq : ∀ i ∈ A, ∀ k ∉ A, σ * (b i - b k) ≤ q i - q k)
    {u v w z M : ℝ} (hb : ∀ i ∈ A, b i ∈ Set.Icc u v)
    (hb' : ∀ i ∉ A, b i ∈ Set.Icc w z)
    (hM : ∀ t ∈ Set.Icc (u-z) (v-w), groupWin A.card (K-A.card) (t+s) -
      Real.exp ε * groupWin A.card (K-A.card) t ≤ M) :
    ∑ i ∈ A, winProb σ n i - Real.exp ε * ∑ i ∈ A, winProb σ q i ≤ M := by
  have : Nonempty {i // i ∈ A} := Fintype.card_pos_iff.mp (by simpa using ha)
  have := outsideExists A hc
  obtain ⟨f, hf, hf', hfb⟩ := groupQuantile (fun i : {i // i ∈ A} => b i)
    (fun i => (hb i i.property).1) (fun i => (hb i i.property).2)
  obtain ⟨g, hg, hg', hgb⟩ := groupQuantile (fun i : {i // i ∉ A} => b i)
    (fun i => (hb' i i.property).1) (fun i => (hb' i i.property).2)
  have h1 := (compareGroup hσ A b f g hf hg n s).1 hn
  have h2 := (compareGroup hσ A b f g hf hg q 0).2 (by simpa using hq)
  exact (sub_le_sub h1 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans
    (competitionBound ha (by omega) hf' hg' (fun x y =>
      ⟨sub_le_sub (hfb x).1 (hgb y).2, sub_le_sub (hfb x).2 (hgb y).1⟩) hs ε M hM)

private lemma testEvents (h2 : 2 ≤ K) (hσ : 0 < σ) (hε : 0 ≤ ε) {M : ℝ} (hm : 0 ≤ M)
    (n q : Fin K → ℝ)
    (h : ∀ A : Finset (Fin K), 0 < A.card → A.card < K →
      ∑ i ∈ A, winProb σ n i - Real.exp ε * ∑ i ∈ A, winProb σ q i ≤ M) :
    winnerDelta σ ε n q ≤ M := by
  obtain ⟨A, ha⟩ := (winnerDelta_isGreatest σ ε n q).1
  rw [ha]
  by_cases he : A = ∅
  · simpa [he] using hm
  by_cases hu : A = Finset.univ
  · rw [hu, sum_winProb (by omega) hσ, sum_winProb (by omega) hσ, mul_one]
    exact (sub_nonpos.mpr (Real.one_le_exp hε)).trans hm
  exact h A (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
    (by simpa using A.card_lt_iff_ne_univ.mpr hu)

/-! ### Attainment over all real scores -/

/-- The gain from a common normalized lead and an increase in that lead. -/
noncomputable def groupGain (j l : ℕ) (s ε t : ℝ) : ℝ :=
  groupWin j l (t+s) - Real.exp ε * groupWin j l t

private lemma groupContinuous (hj : 0 < j) (hl : 0 < l) :
    Continuous (groupWin j l) := by
  have he : groupWin j l = fun t => ∫ d in Iic t, gapPDF j l d := by
    funext t
    rw [integral_Iic_eq_integral_Iio, gapCDF hj hl]
  rw [he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ((gapIntegral hj hl).1.integrableOn (s := Iic (t+1))).continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (by linarith : t < t+1))

private lemma groupPeak (hj : 0 < j) (hl : 0 < l) {s : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    ∃ t, 0 < groupGain j l s ε t ∧ ∀ x, groupGain j l s ε x ≤ groupGain j l s ε t := by
  have hi := (gapIntegral hj hl).1
  have hp (t : ℝ) : 0 < gapPDF j l t := massPositive (sliceDensity hj hl t)
  have h0 : 0 < groupWin j l 0 := by
    rw [← gapCDF hj hl, integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi.integrableOn]
    have he : Function.support (gapPDF j l) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hp x).ne'
    rw [he, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp
  have ht (a : ℝ) : groupWin j l a ≤ (j : ℝ) *
      ∫ z, Phi ((a + 1*z)/1) ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_mono_of_nonneg
      (ae_of_all _ fun x => (mul_pos ((topDensity hj).pos x) (pow_pos (Phi_pos _) l)).le)
      (Integrable.const_mul (Integrable.mul_bdd (c := 1) (integrable_gaussianPDFReal _ _)
        (continuous_Phi.comp (by fun_prop : Continuous fun z : ℝ => (a+1*z)/1)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)) _) (ae_of_all _ fun x => ?_)
    · rw [Function.comp_apply, Real.norm_of_nonneg (Phi_pos _).le]
      exact (Phi_lt_one _).le
    · change topPDF j x * Phi (x+a) ^ l ≤ (j : ℝ) * (phi x * Phi ((a+1*x)/1))
      rw [one_mul, div_one, add_comm a, ← mul_assoc]
      exact mul_le_mul (topBound j x) (pow_le_of_le_one (Phi_pos _).le (Phi_lt_one _).le hl.ne')
        (pow_pos (Phi_pos _) _).le (mul_nonneg (by positivity) (phi_pos _).le)
  obtain ⟨x, hx⟩ := positiveIncrement h0 hs hε
    (fun _ h => expTail one_pos 1 j (by positivity) ht h)
  have hbot : Tendsto (groupWin j l) atBot (𝓝 0) := by
    simp_rw [show groupWin j l = fun t => ∫ d in Iio t, gapPDF j l d from
      funext fun t => (gapCDF hj hl t).symm]
    exact tendsto_integral_Iio_zero tendsto_id
  have htop : Tendsto (groupWin j l) atTop (𝓝 1) := by
    have h : Tendsto (fun t => ∫ d in Set.Ici t, gapPDF j l d) atTop (𝓝 0) :=
      tendsto_integral_Ici_zero tendsto_id
    have he (t : ℝ) : 1 - (∫ d in Set.Ici t, gapPDF j l d) = groupWin j l t := by
      rw [← Set.compl_Iio, setIntegral_compl measurableSet_Iio hi, gapCDF hj hl,
        (gapIntegral hj hl).2, sub_sub_cancel]
    simpa only [he, sub_zero] using h.const_sub 1
  have hc := groupContinuous hj hl
  have hl' := hbot.comp (tendsto_atBot_add_const_right atBot s tendsto_id)
  have hr' := htop.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
  have hx' : 0 < groupGain j l s ε x := sub_pos.mpr hx
  obtain ⟨t, ht⟩ := attainedGap (f := groupGain j l s ε) (by unfold groupGain; fun_prop)
    (hl'.sub (hbot.const_mul (Real.exp ε))) (hr'.sub (htop.const_mul (Real.exp ε)))
    (by simp) (by linarith [Real.one_le_exp hε]) hx'
  have hbound : BddAbove (Set.range (groupGain j l s ε)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    rw [groupGain, ← gapCDF hj hl, ← gapCDF hj hl]
    refine (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun d => (hp d).le))).trans ?_
    exact (setIntegral_le_integral hi (ae_of_all _ fun d => (hp d).le)).trans_eq (gapIntegral hj hl).2
  have hu (y : ℝ) := (le_ciSup hbound y).trans_eq ht.symm
  exact ⟨t, hx'.trans_le (hu x), hu⟩

private lemma maximizeGroups (h2 : 2 ≤ K) (F : ℕ → ℝ → ℝ) (D : Set ℝ)
    (h : ∀ j, 0 < j → j < K → ∃ t ∈ D, ∀ x ∈ D, F j x ≤ F j t) :
    ∃ j, 0 < j ∧ j < K ∧ ∃ t ∈ D, ∀ k, 0 < k → k < K → ∀ x ∈ D, F k x ≤ F j t := by
  choose! t ht hu using h
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (Finset.Ioo 0 K) (fun k => F k (t k))
    ⟨1, Finset.mem_Ioo.mpr (by omega)⟩
  obtain ⟨ha, hb⟩ := Finset.mem_Ioo.mp hj
  exact ⟨j, ha, hb, t j, ht j ha hb, fun k hk hk' x hx =>
    (hu k hk hk' x hx).trans (hj' k (Finset.mem_Ioo.mpr ⟨hk,hk'⟩))⟩

/-- All gains from a nonempty proper group with an arbitrary real lead. -/
def groupValues (K : ℕ) (s ε : ℝ) : Set ℝ :=
  {y | ∃ j, 0 < j ∧ j < K ∧ ∃ t, y = groupGain j (K-j) s ε t}

private lemma groupMaximum (h2 : 2 ≤ K) {s : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) :
    ∃ M, 0 < M ∧ IsGreatest (groupValues K s ε) M := by
  have hp (j : ℕ) (hj : 0 < j) (hk : j < K) := groupPeak hj (show 0 < K-j by omega) hs hε
  obtain ⟨j, hj, hk, t, _, ht⟩ := maximizeGroups h2 (fun k => groupGain k (K-k) s ε)
    Set.univ (fun k ha hb => by
      obtain ⟨x, _, hx⟩ := hp k ha hb
      exact ⟨x, Set.mem_univ _, fun y _ => hx y⟩)
  obtain ⟨x, hx, _⟩ := hp j hj hk
  refine ⟨_, hx.trans_le (ht j hj hk x (Set.mem_univ _)), ⟨j, hj, hk, t, rfl⟩, ?_⟩
  rintro _ ⟨k, ha, hb, y, rfl⟩
  exact ht k ha hb y (Set.mem_univ _)

private lemma allUpper (h2 : 2 ≤ K) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    {M : ℝ} (hm : 0 ≤ M) (hu : M ∈ upperBounds (groupValues K (2*Δ/σ) ε)) :
    M ∈ upperBounds (supValues K σ Δ ε) := by
  rintro _ ⟨n, q, hn, rfl⟩
  refine testEvents h2 hσ hε hm n q fun A ha hc => ?_
  let b := fun i => q i / σ
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u, _, hl⟩ := Finset.exists_min_image _ b hne
  obtain ⟨v, _, hr⟩ := Finset.exists_max_image _ b hne
  have hb (i : Fin K) : b i ∈ Set.Icc (b u) (b v) :=
    ⟨hl i (Finset.mem_univ i), hr i (Finset.mem_univ i)⟩
  refine eventUpper hσ A ha hc n q b (s := 2*Δ/σ) (by positivity) ?_ ?_
    (fun i _ => hb i) (fun i _ => hb i) (fun t _ => hu ⟨A.card, ha, hc, t, rfl⟩)
  · intro i _ k _
    unfold b
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne',
      mul_div_cancel₀ _ hσ.ne']
    linarith [(abs_le.mp (hn i)).2, (abs_le.mp (hn k)).1]
  · intro i _ k _
    unfold b
    rw [mul_sub, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']

private lemma twoLevels (hσ : 0 < σ) (hΔ : 0 < Δ) {M : ℝ}
    (hm : M ∈ groupValues K (2*Δ/σ) ε) :
    ∃ x ∈ supValues K σ Δ ε, M ≤ x := by
  obtain ⟨j, hj, hk, t, rfl⟩ := hm
  obtain ⟨A, _, ha⟩ := Finset.exists_subset_card_eq
    (show j ≤ (Finset.univ : Finset (Fin K)).card by simpa using hk.le)
  subst j
  let q := fun i => if i ∈ A then σ*t else 0
  let n := fun i => q i + if i ∈ A then Δ else -Δ
  have hadj (i : Fin K) : |n i - q i| ≤ Δ := by
    by_cases hi : i ∈ A <;> simp [n, hi, abs_of_pos hΔ]
  refine ⟨winnerDelta σ ε n q, ⟨n, q, hadj, rfl⟩, (winnerDelta_isGreatest σ ε n q).2 ⟨A, ?_⟩⟩
  rw [uniformGroup hσ A hj hk n (t+2*Δ/σ) ?_, uniformGroup hσ A hj hk q t ?_]
  · rfl
  · intro i hi k hkn
    simp [q, hi, hkn]
  · intro i hi k hkn
    simp [n, q, hi, hkn, mul_add, mul_div_cancel₀ _ hσ.ne']
    ring

/-- The two sets have the same greatest value. Both the group size and its lead
are attained, as is the divergence of an admissible real pair. -/
theorem supValues_isGreatest (h2 : 2 ≤ K) (hσ : 0 < σ) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest (supValues K σ Δ ε) (sSup (groupValues K (2*Δ/σ) ε)) ∧
    IsGreatest (groupValues K (2*Δ/σ) ε) (sSup (groupValues K (2*Δ/σ) ε)) := by
  obtain ⟨M, hm, hg⟩ := groupMaximum h2 (show 0 < 2*Δ/σ by positivity) hε
  have hu := allUpper h2 hσ hΔ hε hm.le hg.2
  obtain ⟨x, hx, hmx⟩ := twoLevels hσ hΔ hg.1
  rw [hg.csSup_eq]
  exact ⟨⟨(le_antisymm (hu hx) hmx) ▸ hx, hu⟩, hg⟩

/-! ### Replacement of a patient's rows -/

/-- Contribution of `m` rows to the mean of `N` rows. -/
def blockScores (K m N : ℕ) : Set (Fin K → ℝ) :=
  {b | ∃ r : Fin m → Fin K → ℝ, (∀ a i, r a i ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ i, b i = (∑ a, r a i) / (N : ℝ)}

/-- One block of shared rows and two choices for the rows of one patient. -/
def panelValues (K N k : ℕ) (σ ε : ℝ) : Set ℝ :=
  {y | ∃ b ∈ blockScores K (N-k) N, ∃ u ∈ blockScores K k N, ∃ v ∈ blockScores K k N,
    y = winnerDelta σ ε (b+u) (b+v)}

/-- The empty event and all gains for a group with bounded initial lead. -/
def panelGains (K : ℕ) (d L ε : ℝ) : Set ℝ :=
  {y | y = 0 ∨ ∃ j, 0 < j ∧ j < K ∧ ∃ x ∈ Set.Icc (-L) L,
    y = groupWin j (K-j) (x+d) - Real.exp ε * groupWin j (K-j) (x-d)}

variable {N k m : ℕ} {d L : ℝ}

private lemma rowSumBox (hN : 0 < N) (hσ : 0 < σ) (b : Fin K → ℝ) :
    (fun i => σ * b i) ∈ blockScores K m N ↔
      ∀ i, b i ∈ Set.Icc 0 ((m:ℝ) / (N*σ)) := by
  have hn : (0:ℝ) < N := by positivity
  constructor
  · rintro ⟨r, hr, he⟩ i
    have hi : b i = (∑ a, r a i) / (N*σ) := by
      rw [div_mul_eq_div_div, ← he i, mul_div_cancel_left₀ _ hσ.ne']
    rw [hi]
    refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hr a i).1) (by positivity),
      div_le_div_of_nonneg_right ?_ (by positivity)⟩
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hr a i).2))
  · intro hb
    by_cases hm : m = 0
    · subst m
      refine ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_⟩
      have h : b i = 0 := le_antisymm (by simpa using (hb i).2) (hb i).1
      simp [h]
    have hm' : (0:ℝ) < m := by positivity
    refine ⟨fun _ i => b i * (N*σ) / m, fun _ i => ?_, fun i => ?_⟩
    · exact ⟨div_nonneg (mul_nonneg (hb i).1 (by positivity)) hm'.le,
        (div_le_one hm').mpr ((le_div_iff₀ (by positivity : 0 < (N:ℝ)*σ)).mp (hb i).2)⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

private lemma panelRealize (hN : 0 < N) (hσ : 0 < σ) {y : ℝ} :
    y ∈ panelValues K N k σ ε ↔
    ∃ b u v : Fin K → ℝ,
      (∀ i, b i ∈ Set.Icc 0 (((N-k : ℕ):ℝ)/(N*σ))) ∧
      (∀ i, u i ∈ Set.Icc 0 ((k:ℝ)/(N*σ))) ∧
      (∀ i, v i ∈ Set.Icc 0 ((k:ℝ)/(N*σ))) ∧
      y = winnerDelta σ ε (fun i => σ * (b i + u i)) (fun i => σ * (b i + v i)) := by
  constructor
  · rintro ⟨b, hb, u, hu, v, hv, rfl⟩
    have hh {m : ℕ} (x : Fin K → ℝ) (hx : x ∈ blockScores K m N) :
        ∀ i, x i / σ ∈ Set.Icc 0 ((m:ℝ)/(N*σ)) :=
      (rowSumBox hN hσ (fun i => x i / σ)).mp (by simpa [mul_div_cancel₀ _ hσ.ne'] using hx)
    refine ⟨_, _, _, hh b hb, hh u hu, hh v hv, ?_⟩
    simp only [mul_add, mul_div_cancel₀ _ hσ.ne']
    rfl
  · rintro ⟨b, u, v, hb, hu, hv, rfl⟩
    refine ⟨_, (rowSumBox hN hσ b).mpr hb, _, (rowSumBox hN hσ u).mpr hu,
      _, (rowSumBox hN hσ v).mpr hv, ?_⟩
    simp only [mul_add]
    rfl

private lemma panelMax (h2 : 2 ≤ K) (hL : 0 ≤ L) (d ε : ℝ) :
    ∃ M, IsGreatest (panelGains K d L ε) M := by
  let F := fun j x => groupWin j (K-j) (x+d) - Real.exp ε * groupWin j (K-j) (x-d)
  have hm (j : ℕ) (hj : 0 < j) (hk : j < K) : Continuous (F j) := by
    have := groupContinuous hj (show 0 < K-j by omega)
    unfold F
    fun_prop
  obtain ⟨j, hj, hk, x, hx, hu⟩ := maximizeGroups h2 F (Set.Icc (-L) L)
    (fun j ha hb => isCompact_Icc.exists_isMaxOn ⟨0, neg_nonpos.mpr hL, hL⟩
      (hm j ha hb).continuousOn)
  refine ⟨max 0 (F j x), ?_, ?_⟩
  · rcases le_total 0 (F j x) with h | h
    · exact Or.inr ⟨j, hj, hk, x, hx, max_eq_right h⟩
    · exact Or.inl (max_eq_left h)
  · rintro _ (rfl | ⟨i, hi, hi', t, ht, rfl⟩)
    · exact le_max_left _ _
    · exact (hu i hi hi' t ht).trans (le_max_right _ _)

private lemma panelBound (h2 : 2 ≤ K) (hσ : 0 < σ) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    {M : ℝ} (hm : M ∈ upperBounds (panelGains K d L ε)) (b u v : Fin K → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc 0 L) (hu : ∀ i, u i ∈ Set.Icc 0 d)
    (hv : ∀ i, v i ∈ Set.Icc 0 d) :
    winnerDelta σ ε (fun i => σ * (b i + u i)) (fun i => σ * (b i + v i)) ≤ M := by
  refine testEvents h2 hσ hε (hm (Or.inl rfl)) _ _ fun A ha hc => ?_
  let q := fun i => if i ∈ A then b i - d else b i
  refine eventUpper hσ A ha hc _ _ q (s := 2*d) (by positivity)
    (u := -d) (v := L-d) (w := 0) (z := L) ?_ ?_ ?_ ?_ ?_
  · intro i hi k hk
    simp only [q, ite_eq_left hi, ite_eq_right hk, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    linarith [(hu i).2, (hu k).1]
  · intro i hi k hk
    simp only [q, ite_eq_left hi, ite_eq_right hk, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    linarith [(hv i).1, (hv k).2]
  · intro i hi
    rw [show q i = b i - d by simp [q, hi]]
    constructor <;> linarith [(hb i).1, (hb i).2]
  · intro i hi
    simpa [q, hi] using hb i
  · intro t ht
    refine hm (Or.inr ⟨A.card, ha, hc, t+d, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩)
    rw [show t+d+d = t+2*d by ring, add_sub_cancel_right]

private lemma panelWitness (hσ : 0 < σ) (hd : 0 ≤ d) (hL : 0 ≤ L)
    {M : ℝ} (hm : M ∈ panelGains K d L ε) :
    ∃ b u v : Fin K → ℝ, (∀ i, b i ∈ Set.Icc 0 L) ∧
      (∀ i, u i ∈ Set.Icc 0 d) ∧ (∀ i, v i ∈ Set.Icc 0 d) ∧
      M ≤ winnerDelta σ ε (fun i => σ * (b i + u i)) (fun i => σ * (b i + v i)) := by
  rcases hm with rfl | ⟨j, hj, hk, x, hx, rfl⟩
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, hL⟩,
      fun _ => ⟨le_rfl, hd⟩, fun _ => ⟨le_rfl, hd⟩, ?_⟩
    exact (winnerDelta_isGreatest σ ε _ _).2 ⟨∅, by simp⟩
  obtain ⟨A, _, ha⟩ := Finset.exists_subset_card_eq
    (show j ≤ (Finset.univ : Finset (Fin K)).card by simpa using hk.le)
  subst j
  let b := fun i => if i ∈ A then max x 0 else max (-x) 0
  let u := fun i => if i ∈ A then d else 0
  let v := fun i => if i ∈ A then 0 else d
  refine ⟨b, u, v, ?_, ?_, ?_, (winnerDelta_isGreatest σ ε _ _).2 ⟨A, ?_⟩⟩
  · intro i
    by_cases hi : i ∈ A <;> simp [b, hi, hx.2, hL, neg_le.mp hx.1]
  · intro i
    by_cases hi : i ∈ A <;> simp [u, hi, hd]
  · intro i
    by_cases hi : i ∈ A <;> simp [v, hi, hd]
  · have he : max x 0 - max (-x) 0 = x := by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [uniformGroup hσ A hj hk (fun i => σ * (b i + u i)) (x+d) ?_,
        uniformGroup hσ A hj hk (fun i => σ * (b i + v i)) (x-d) ?_]
    all_goals
      intro i hi k hk'
      simp only [u, v, b, ite_eq_left hi, ite_eq_right hk', ← mul_sub]
      congr 1
      linarith

/-- A patient may replace all of their `k` rows in a panel of `N` rows.
The shared rows have normalized range `L` and the replaced rows have range `d`. -/
theorem panelValues_isGreatest (h2 : 2 ≤ K) (hN : 0 < N) (hk : k ≤ N)
    (hσ : 0 < σ) (hε : 0 ≤ ε) :
    let d := (k:ℝ) / (N*σ)
    let L := ((N:ℝ)-k) / (N*σ)
    IsGreatest (panelValues K N k σ ε) (sSup (panelGains K d L ε)) ∧
    IsGreatest (panelGains K d L ε) (sSup (panelGains K d L ε)) := by
  dsimp only
  rw [← Nat.cast_sub hk]
  have hd : 0 ≤ (k:ℝ)/(N*σ) := by positivity
  have hL : 0 ≤ ((N-k:ℕ):ℝ)/(N*σ) := by positivity
  obtain ⟨M, hm⟩ := panelMax h2 hL ((k:ℝ)/(N*σ)) ε
  have hu : M ∈ upperBounds (panelValues K N k σ ε) := by
    intro y hy
    obtain ⟨b, u, v, hb, hw, hv, rfl⟩ := (panelRealize hN hσ).mp hy
    exact panelBound h2 hσ hε hd hm.2 b u v hb hw hv
  obtain ⟨b, u, v, hb, hw, hv, hl⟩ := panelWitness hσ hd hL hm.1
  rw [hm.csSup_eq]
  refine ⟨⟨(panelRealize hN hσ).mpr ⟨b, u, v, hb, hw, hv, le_antisymm hl ?_⟩, hu⟩, hm⟩
  exact panelBound h2 hσ hε hd hm.2 b u v hb hw hv

end DPLean.WinnerAllScores
