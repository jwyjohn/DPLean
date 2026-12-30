import DPLean.Auditing.FixedCountAudit
import DPLean.Auditing.PrintedBound

/-!
# Auditing a uniform half after one release

| Choice | Meaning |
| --- | --- |
| Privacy unit | One candidate is one patient with a single inclusion bit. |
| Sampling | Choose h of 2h candidates uniformly. With quotas, choose independently at each hospital. |
| Adjacency | Conditioning uses one bit change on the full cube. Pairing and quotas use one exchange within a fixed count. |
| Observer | The auditor sees the release. In the paired audit it also sees the unordered matching. |
| Guesses | Guess in or out, or abstain. For pairs the guess names one endpoint, or abstains. |
| Construction | A channel on six bits releases a triple. The hospital channel releases a roster. |

## Half splits

The half split results are corollaries and a small example. The input type is finite.
The output space can be any measurable space. In both bounds the laws are probability
measures and the guesses have measurable fibres. The guess limit holds almost surely
on every input used in the corresponding independent audit. The threshold is fixed.

* `card_balanced` counts the balanced vectors for 2h candidates.
  `half_upper` is a corollary of `oneRun_audit_upper` by conditioning. For h ≥ 1,
  1 ≤ v ≤ r ≤ 2h, real ε and δ, and `SecretDP` on **all** inclusion vectors,
  the chance of at least v correct guesses among at most r is at most
  `4^h / C(2h,h) · auditBound (2h) r 2 v ε δ`. The sum over balanced inputs
  is bounded by the sum over all inputs. For h ≥ 1, `half_factor_linear` and
  `half_factor_sqrt` bound the factor by 2h and by 2√h. The latter follows
  by induction from the recurrence for the central binomial coefficient.
* `six_channel` uses every inclusion vector on six candidates. On a balanced
  input the true triple has mass 6/101 and each other triple has mass 5/101.
  Off the balanced layer the
  law is uniform. The event inequality holds for every two inputs with
  ε = log(6/5), δ = 0. Reporting all six memberships from the output succeeds
  on a uniform half with probability 6/101. `six_numbers` gives the independent
  bound at r = v = 6 and proves `(6/11)^6 < 1/20 < 6/101`. The counts in
  `triple_count` and `six_fixed_pairs` are 20 and 8 for any fixed matching.
* For any h including zero, `pairing_law` equates expectations of every real
  function of the matching and its sides. For a uniform half, draw a fresh
  uniform bijection to its complement. Forgetting direction gives a uniform
  perfect matching, with h independent fair side bits conditional on it.
  A fixed enumeration labels each pair. Counting the same choices in both
  orders gives `pairing_count`.
* `matched_upper` assumes 2h candidates, 1 ≤ v ≤ r ≤ h, ε ≥ 0, δ ≥ 0 and
  `ExchangeDP` on the h element sets. For every matching and side vector
  the auditor makes at most r guesses almost surely. Changing a bit exchanges
  the two endpoints of its pair. Averaging the one run bound over matchings
  bounds the passing probability by `auditBound h r 2 v ε δ`.

## Recovering all hospitals

For a finite family of hospitals j with 0 < h_j < n_j, `Quota` uses candidates
in `Fin n_j`. The laws on valid rosters are probability measures. The auditor
has measurable fibres for each hospital. Privacy holds for one exchange at
one hospital, for every measurable event, with the same ε and δ throughout.
Write `Z_j = ∑ t, C(h_j,t) C(n_j-h_j,t) exp(-ε)^t` for t from 0 through h_j.
`quota_upper` bounds the probability of recovering every set by
`δ + (1-δ) / ∏ j, Z_j` for real ε and δ ≥ 0. `quota_attained` reaches it
for ε ≥ 0 and 0 ≤ δ ≤ 1, so this is the maximum in that range.

Restrict to releases correct at the hospitals already considered. Averaging
over permutations of the next hospital makes the retained mass and diagonal
constant. For success probabilities x before this hospital and y after it,
normalization and `fixedCount_upper` give `y - δ ≤ (x - δ) / Z_j`.
The attaining law mixes a reveal of the whole roster with a product of pure
channels from `fixedCount_attained`.

## Scope and prior work (not in Lean)

Numerical, not in Lean. The conditioning factor is about √(π h). It is about
12.6, 39.6 and 88.6 for 100, 1000 and 5000 candidates respectively.
The factor multiplies a probability, so the corrected bound can exceed 1.
Neither correction needs a new training run. For the paired audit, draw the
bijection after training with fresh randomness that does not use the release.
Give the auditor the unordered pairs and hide the sides. Score at most one guess
for each pair. An exchange is one removal and one addition. Thus add/remove
(ε, δ) privacy on subsets of every size gives exchange privacy with parameters
`(2ε, (1+exp(ε))δ)`. For an add/remove claim use these parameters in
`matched_upper`. At δ = 0 this halves the certified value of ε.
No sharpness claim is made for either
correction or the six candidate channel. The exact ceiling for presence guesses
under exchange privacy is in `FixedCountAudit.lean`. The hospital formula concerns
full recovery only. It gives no result about partial scores or training algorithms.

The random half comparison is partly known. `twoPatient_gap` gives an add/remove
example. Theorem 5.2 and Corollary 5.4 of arXiv 2305.08846v1 use independent bits.
Appendix A uses fixed pairs and replacement privacy. Theorem 9 of arXiv
2410.22235v1 uses a uniform product secret. A second work using a half split is
arXiv 2507.15836v1. Theorems 6.1 and 6.2 of arXiv 1109.6761v1 give a related
pure privacy bound on symmetric graphs. Theorem 1 of arXiv 2501.13278v1 treats
subset retrieval. The stratified audit of arXiv 2612.14300v1 uses independent bits.
In the search of 30 December 2026 we did not find the conditioning correction, the
six candidate example, the pairing repair after training or the product formula at
positive δ. The first is a corollary, and the others have short proofs.

The following reading concerns the remark after the change of notation, with
no theorem number. The six candidate parameters are outside the experiments.
The percentages are numerical, not in Lean.

In arXiv 2506.15349v1, Section 2.1, the statement that a random half split is
equivalent to the set design at K = 2 fails as printed for m = 6 canaries, if
the half is uniform over all halves and the pairs are fixed and public: 20
equally likely sets against 8. If the pairs are drawn uniformly at random and
are not used by the auditor, the two laws of the included set are equal. The
independent-bit bound (Corollary 5.4 of arXiv 2305.08846v1) is not proved for
the random half with m scored canaries. For m = 6, six guesses, δ = 0 and
e^ε = 6/5, a mechanism reaches 6/101 = 5.94 % against the binomial value 2.63 %.
Both cited theorems stay valid under their hypotheses. This does not show that
a reported number is too large.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean.RandomHalfAudit

open FixedCountAudit

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {h r v : ℕ} {ε δ : ℝ}

/-- Inclusion vectors with h true entries. -/
def balanced (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℕ) : Finset (ι → Bool) :=
  univ.filter fun u => #(univ.filter fun i => u i = true) = h

theorem card_balanced (hc : Fintype.card ι = 2 * h) :
    #(balanced ι h) = Nat.centralBinom h := by
  rw [Nat.centralBinom_eq_two_mul_choose, ← hc, ← card_univ, ← card_powersetCard]
  refine card_nbij' (fun u => univ.filter fun i => u i = true)
    (fun S i => decide (i ∈ S)) ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hu).2⟩
  · intro S hS
    have he : (univ.filter fun i => decide (i ∈ S) = true) = S := by ext; simp
    exact mem_filter.mpr ⟨mem_univ _, (congrArg card he).trans (mem_powersetCard.mp hS).2⟩
  · intro u _
    funext i
    simp
  · intro S _
    ext
    simp

/-- Passing probability for a uniform half when there are 2h candidates. -/
noncomputable def halfPower (h : ℕ) (M : (ι → Bool) → Measure Ω)
    (G : Ω → ι → Option Bool) (v : ℕ) : ℝ :=
  (∑ u ∈ balanced ι h, (M u).real {ω | v ≤ correctGuesses u (G ω)}) / Nat.centralBinom h

/-- Conditioning the independent audit on a uniform half. -/
theorem half_upper (hc : Fintype.card ι = 2 * h) (_hh : 1 ≤ h)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂M u, guessCount (G ω) ≤ r) (hrm : r ≤ 2*h) (hv : 1 ≤ v) (hvr : v ≤ r) :
    halfPower h M G v ≤ 4^h / (Nat.centralBinom h : ℝ) * auditBound (2*h) r 2 v ε δ := by
  have ha := oneRun_audit_upper (by simp) M hM G hG hr (by omega) hv hvr
  have hn : Fintype.card (ι → Bool) = 4^h := by
    rw [Fintype.card_fun, Fintype.card_bool, hc, pow_mul]
    rfl
  rw [auditPower, hn, hc, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ (by positivity)] at ha
  rw [halfPower, div_mul_eq_mul_div, mul_comm ((4 : ℝ)^h)]
  refine div_le_div_of_nonneg_right (le_trans ?_ ha) (Nat.cast_nonneg _)
  exact sum_le_univ_sum_of_nonneg (fun _ => measureReal_nonneg)

theorem half_factor_linear (hh : 1 ≤ h) :
    4^h / (Nat.centralBinom h : ℝ) ≤ 2*h := by
  have hp : (0 : ℝ) < Nat.centralBinom h := by exact_mod_cast Nat.centralBinom_pos h
  rw [div_le_iff₀ hp]
  exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom h hh

theorem half_factor_sqrt (hh : 1 ≤ h) :
    4^h / (Nat.centralBinom h : ℝ) ≤ 2 * Real.sqrt h := by
  have hs : ((4 : ℝ)^h)^2 ≤ 4*h*(Nat.centralBinom h : ℝ)^2 := by
    induction h, hh using Nat.le_induction with
    | base => norm_num [Nat.centralBinom, Nat.choose]
    | succ n _ ih =>
      have hc : ((n : ℝ)+1) * Nat.centralBinom (n+1) =
          2 * (2 * n + 1) * Nat.centralBinom n := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      rw [Nat.cast_succ, pow_succ]
      apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)+1 by positivity)
      calc
        _ = 16 * ((n : ℝ)+1) * ((4 : ℝ)^n)^2 := by ring
        _ ≤ 16 * ((n : ℝ)+1) * (4*n*(Nat.centralBinom n : ℝ)^2) := by gcongr
        _ ≤ 4 * (2 * (2 * (n : ℝ) + 1) * Nat.centralBinom n)^2 := by
          linarith [sq_nonneg (Nat.centralBinom n : ℝ)]
        _ = _ := by rw [← hc]; ring
  have hp : (0 : ℝ) < Nat.centralBinom h := by exact_mod_cast Nat.centralBinom_pos h
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact hs

theorem six_numbers :
    auditBound 6 6 2 6 (Real.log (6/5)) 0 = (6/11 : ℝ)^6 ∧
      (6/11 : ℝ)^6 < 1/20 ∧ (1/20 : ℝ) < 6/101 := by
  rw [auditBound_all (by norm_num) (by norm_num), guessProb, Real.exp_log (by norm_num)]
  norm_num

/-- The output names three of the six candidates. -/
abbrev Triple := ↥(balanced (Fin 6) 3)

theorem triple_count : Fintype.card Triple = 20 := by
  rw [Fintype.card_coe, card_balanced (by simp)]
  norm_num [Nat.centralBinom, Nat.choose]

def tripleGuess (t : Triple) (i : Fin 6) : Option Bool := some (t.val i)

/-- The extra unit of mass goes to the true triple. Other inputs use the uniform law. -/
noncomputable def tripleWeight (u : Fin 6 → Bool) (t : Triple) : ℝ :=
  if u ∈ balanced (Fin 6) 3 then 5/101 + (if t.val = u then 1/101 else 0) else 1/20

private lemma triple_total (u : Fin 6 → Bool) : ∑ t, tripleWeight u t = 1 := by
  by_cases hu : u ∈ balanced (Fin 6) 3
  · let a : Triple := ⟨u, hu⟩
    have he : ∀ t : Triple, t.val = u ↔ t = a :=
      fun t => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [tripleWeight, ite_eq_left hu, he, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, triple_count, sum_ite_eq', mem_univ, ite_true]
    norm_num
  · simp only [tripleWeight, ite_eq_right hu, sum_const, card_univ, nsmul_eq_mul, triple_count]
    norm_num

private lemma triple_perfect (u : Fin 6 → Bool) (t : Triple) :
    6 ≤ correctGuesses u (tripleGuess t) ↔ t.val = u := by
  have hc : #(univ : Finset (Fin 6)) = 6 := by simp
  unfold correctGuesses
  rw (occs := .pos [1]) [← hc]
  rw [(card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]
  simp [tripleGuess, funext_iff]

private lemma table_event {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ t, 0 ≤ w t) (A : Set α) [DecidablePred (· ∈ A)] :
    (tableLaw w).real A = ∑ t, if t ∈ A then w t else 0 := by
  rw [tableLaw, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun t _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ A <;> simp [h, hw t]
  · intro t _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ A <;> simp [h]

private lemma table_probability {α : Type*} [Fintype α] [MeasurableSpace α] {w : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hs : ∑ t, w t = 1) : IsProbabilityMeasure (tableLaw w) := by
  constructor
  rw [tableLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hw t, hs, ENNReal.ofReal_one]

/-- The event inequality holds for every pair of inputs, including every replacement. -/
theorem six_channel :
    letI : MeasurableSpace Triple := ⊤
    let M := fun u => tableLaw (tripleWeight u)
    (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP (Real.log (6/5)) 0 M ∧
      (∀ u w A, (M u).real A ≤ (6/5) * (M w).real A) ∧
      (∀ u t, (M u).real {t} = if u ∈ balanced (Fin 6) 3 then
        (if t.val = u then 6/101 else 5/101) else 1/20) ∧
      (∀ g, MeasurableSet (tripleGuess ⁻¹' {g})) ∧ (∀ t, guessCount (tripleGuess t) = 6) ∧
      halfPower 3 M tripleGuess 6 = 6/101 := by
  classical
  let _ : MeasurableSpace Triple := ⊤
  have : DiscreteMeasurableSpace Triple := ⟨fun _ => trivial⟩
  let M := fun u => tableLaw (tripleWeight u)
  have hn : ∀ u t, 0 ≤ tripleWeight u t := by
    intro u t
    unfold tripleWeight
    split_ifs <;> norm_num
  have hm : ∀ u A, (M u).real A = ∑ t, if t ∈ A then tripleWeight u t else 0 :=
    fun u A => table_event (hn u) A
  have dp : ∀ u w A, (M u).real A ≤ (6/5) * (M w).real A := by
    intro u w A
    rw [hm, hm, mul_sum]
    refine sum_le_sum fun t _ => ?_
    unfold tripleWeight
    split_ifs <;> norm_num
  refine ⟨fun u => table_probability (hn u) (triple_total u), ?_, dp, ?_, fun _ => trivial,
    fun t => by simp [guessCount, tripleGuess], ?_⟩
  · intro u i b A _
    rw [Real.exp_log (by norm_num), add_zero]
    exact dp u _ A
  · intro u t
    change (M u).real {t} = _
    rw [hm]
    simp only [Set.mem_singleton_iff, sum_ite_eq', mem_univ, ite_true, tripleWeight]
    split_ifs <;> norm_num
  · have win : ∀ u ∈ balanced (Fin 6) 3,
        (M u).real {t | 6 ≤ correctGuesses u (tripleGuess t)} = 6/101 := by
      intro u hu
      let a : Triple := ⟨u, hu⟩
      rw [hm, sum_eq_single_of_mem a (mem_univ a)]
      · norm_num [triple_perfect, a, tripleWeight, hu]
      · intro t _ ht
        exact ite_eq_right (fun h => ht (Subtype.ext ((triple_perfect u t).mp h)))
    change halfPower 3 M tripleGuess 6 = _
    rw [halfPower, sum_congr rfl win, sum_const, nsmul_eq_mul, card_balanced (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]

/-! ### Counting unordered matchings -/

/-- A perfect matching records the partner of each candidate. -/
abbrev Pairing (ι : Type*) := {p : ι → ι // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}

private def crosses (p : Pairing ι) (S : Finset ι) : Prop :=
  ∀ i, p.val i ∈ S ↔ i ∉ S

private def across (S : Finset ι) (e : ↥S ≃ ↥(Sᶜ)) (i : ι) : ι :=
  if hi : i ∈ S then e ⟨i, hi⟩ else (e.symm ⟨i, mem_compl.mpr hi⟩).val

private lemma across_mem (S : Finset ι) (e : ↥S ≃ ↥(Sᶜ)) (i : ι) :
    across S e i ∈ S ↔ i ∉ S := by
  by_cases hi : i ∈ S
  · rw [across, dite_eq_left hi]
    exact iff_of_false (mem_compl.mp (e ⟨i, hi⟩).property) (not_not.mpr hi)
  · rw [across, dite_eq_right hi]
    exact iff_of_true (e.symm ⟨i, mem_compl.mpr hi⟩).property hi

/-- Forget the direction of the bijection from included to excluded candidates. -/
def pairsOf (S : Finset ι) (e : ↥S ≃ ↥(Sᶜ)) : Pairing ι := by
  refine ⟨across S e, fun i => ?_, fun i he => ?_⟩
  · by_cases hi : i ∈ S
    · have hn := mem_compl.mp (e ⟨i, hi⟩).property
      rw [show across S e i = (e ⟨i, hi⟩).val by rw [across, dite_eq_left hi],
        across, dite_eq_right hn]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
    · have hm := (e.symm ⟨i, mem_compl.mpr hi⟩).property
      rw [show across S e i = (e.symm ⟨i, mem_compl.mpr hi⟩).val by
        rw [across, dite_eq_right hi], across, dite_eq_left hm]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i, mem_compl.mpr hi⟩)
  · have ht := across_mem S e i
    rw [he] at ht
    exact iff_not_self ht

private def crossEquiv (p : Pairing ι) (S : Finset ι) (hp : crosses p S) : ↥S ≃ ↥(Sᶜ) where
  toFun i := ⟨p.val i, mem_compl.mpr fun h => (hp i).mp h i.property⟩
  invFun i := ⟨p.val i, (hp i).mpr (mem_compl.mp i.property)⟩
  left_inv i := Subtype.ext (p.property.1 i)
  right_inv i := Subtype.ext (p.property.1 i)

open scoped Classical in
private lemma cross_sum (S : Finset ι) (f : Pairing ι → ℝ) :
    ∑ e : ↥S ≃ ↥(Sᶜ), f (pairsOf S e) =
      ∑ p : Pairing ι, if crosses p S then f p else 0 := by
  classical
  rw [← sum_filter]
  refine sum_bij' (fun e _ => pairsOf S e)
    (fun p hp => crossEquiv p S (mem_filter.mp hp).2)
    (fun e _ => mem_filter.mpr ⟨mem_univ _, across_mem S e⟩)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro e _
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change across S e i = _
    rw [across, dite_eq_left i.property]
  · intro p hp
    apply Subtype.ext
    funext i
    change across S (crossEquiv p S (mem_filter.mp hp).2) i = p.val i
    unfold across
    split <;> rfl

private lemma cross_card (hc : Fintype.card ι = 2*h) (p : Pairing ι) (S : Finset ι)
    (hp : crosses p S) : #S = h := by
  have he := Fintype.card_congr (crossEquiv p S hp)
  rw [Fintype.card_coe, Fintype.card_coe, card_compl] at he
  omega

/-- A fixed enumeration labels a pair by its earlier endpoint. -/
noncomputable def pairLabels (p : Pairing ι) : Finset ι :=
  univ.filter fun i => Fintype.equivFin ι i < Fintype.equivFin ι (p.val i)

omit [DecidableEq ι] in
private lemma label_cross (p : Pairing ι) : crosses p (pairLabels p) := by
  intro i
  have hn := (Fintype.equivFin ι).injective.ne (p.property.2 i)
  simp only [pairLabels, mem_filter, mem_univ, true_and, p.property.1, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left hn)

theorem pairLabels_card (hc : Fintype.card ι = 2*h) (p : Pairing ι) :
    Fintype.card ↥(pairLabels p) = h := by
  rw [Fintype.card_coe]
  exact cross_card hc p _ (label_cross p)

/-- The bit for a pair says whether its label is included. -/
def sideBits (p : Pairing ι) (S : Finset ι) (i : ↥(pairLabels p)) : Bool :=
  decide (i.val ∈ S)

/-- Choose one endpoint from each pair. -/
noncomputable def chosenHalf (p : Pairing ι) (b : ↥(pairLabels p) → Bool) : Finset ι :=
  univ.filter fun i => if hi : i ∈ pairLabels p then b ⟨i, hi⟩ = true
    else b ⟨p.val i, (label_cross p i).mpr hi⟩ = false

private lemma chosen_label (p : Pairing ι) (b : ↥(pairLabels p) → Bool) (i : ↥(pairLabels p)) :
    i.val ∈ chosenHalf p b ↔ b i = true := by
  rw [chosenHalf, mem_filter, dite_eq_left i.property, and_iff_right (mem_univ _)]

private lemma chosen_partner (p : Pairing ι) (b : ↥(pairLabels p) → Bool) (i : ↥(pairLabels p)) :
    p.val i ∈ chosenHalf p b ↔ b i = false := by
  have hn : p.val i ∉ pairLabels p := fun h => (label_cross p i).mp h i.property
  rw [chosenHalf, mem_filter, dite_eq_right hn, and_iff_right (mem_univ _)]
  rw [show (⟨_, (label_cross p _).mpr hn⟩ : ↥(pairLabels p)) = i from
    Subtype.ext (p.property.1 i)]

private lemma chosen_cross (p : Pairing ι) (b : ↥(pairLabels p) → Bool) :
    crosses p (chosenHalf p b) := by
  intro i
  by_cases hi : i ∈ pairLabels p
  · rw [chosen_partner p b ⟨i, hi⟩, chosen_label p b ⟨i, hi⟩]
    simp
  · let j : ↥(pairLabels p) := ⟨p.val i, (label_cross p i).mpr hi⟩
    have hj := chosen_partner p b j
    rw [show p.val j = i from p.property.1 i] at hj
    rw [chosen_label p b j, hj]
    simp

theorem sideBits_chosen (p : Pairing ι) (b : ↥(pairLabels p) → Bool) :
    sideBits p (chosenHalf p b) = b := by
  funext i
  simp [sideBits, chosen_label]

private lemma chosen_read (p : Pairing ι) (S : Finset ι) (hp : crosses p S) :
    chosenHalf p (sideBits p S) = S := by
  ext i
  rw [chosenHalf, mem_filter, and_iff_right (mem_univ _)]
  split <;> simp [sideBits, hp i]

private lemma matching_side_sum (hc : Fintype.card ι = 2*h) (F : Pairing ι → Finset ι → ℝ) :
    (∑ S ∈ powersetCard h univ, ∑ e : ↥S ≃ ↥(Sᶜ), F (pairsOf S e) S) =
      ∑ p : Pairing ι, ∑ b : ↥(pairLabels p) → Bool, F p (chosenHalf p b) := by
  classical
  have he := fun S : Finset ι => cross_sum S (fun p => F p S)
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter]
  symm
  refine sum_nbij' (chosenHalf p) (sideBits p) ?_ (fun _ _ => mem_univ _)
    (fun b _ => sideBits_chosen p b) (fun S hs => chosen_read p S (mem_filter.mp hs).2)
    (fun _ _ => rfl)
  intro b _
  have hb := chosen_cross p b
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, cross_card hc p _ hb⟩, hb⟩

theorem pairing_count (hc : Fintype.card ι = 2*h) :
    (Nat.centralBinom h : ℝ) * h.factorial = Fintype.card (Pairing ι) * (2 : ℝ)^h := by
  have hn : ∀ S ∈ powersetCard h (univ : Finset ι),
      Fintype.card (↥S ≃ ↥(Sᶜ)) = h.factorial := by
    intro S hs
    have hS := (mem_powersetCard.mp hs).2
    have he : Fintype.card ↥S = Fintype.card ↥(Sᶜ) := by
      rw [Fintype.card_coe, Fintype.card_coe, card_compl, hc, hS]
      omega
    rw [Fintype.card_equiv (Fintype.equivOfCardEq he), Fintype.card_coe, hS]
  have he := matching_side_sum hc (fun _ _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool,
    pairLabels_card hc, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [sum_congr rfl (fun S hs => congrArg Nat.cast (hn S hs)), sum_const, nsmul_eq_mul,
    card_powersetCard, card_univ, hc] at he
  exact he

/-- Average over a uniform half and a fresh uniform bijection to its complement. -/
noncomputable def pairedMean (h : ℕ) (F : Pairing ι → Finset ι → ℝ) : ℝ :=
  (∑ S ∈ powersetCard h univ, ∑ e : ↥S ≃ ↥(Sᶜ), F (pairsOf S e) S) /
    ((Nat.centralBinom h : ℝ) * h.factorial)

private lemma paired_average (hc : Fintype.card ι = 2*h) (F : Pairing ι → Finset ι → ℝ) :
    pairedMean h F = (∑ p : Pairing ι,
      (∑ b, F p (chosenHalf p b)) / (2 : ℝ)^h) / Fintype.card (Pairing ι) := by
  rw [pairedMean, matching_side_sum hc F, pairing_count hc, ← sum_div, div_div, mul_comm ((2 : ℝ)^h)]

/-- Equality of expectations for every test of the matching and its side bits. -/
theorem pairing_law (hc : Fintype.card ι = 2*h)
    (f : (p : Pairing ι) → (↥(pairLabels p) → Bool) → ℝ) :
    pairedMean h (fun p S => f p (sideBits p S)) =
      (∑ p : Pairing ι, (∑ b, f p b) / (2 : ℝ)^h) / Fintype.card (Pairing ι) := by
  rw [paired_average hc]
  simp only [sideBits_chosen]

theorem six_fixed_pairs (p : Pairing (Fin 6)) :
    #(univ.image (chosenHalf p)) = 8 := by
  have hinj : Function.Injective (chosenHalf p) :=
    Function.LeftInverse.injective (sideBits_chosen p)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_bool,
    pairLabels_card (h := 3) (by simp)]
  rfl

/-! ### One guess per pair -/

private lemma other_pairs (p : Pairing ι) (b : ↥(pairLabels p) → Bool)
    (i : ↥(pairLabels p)) (a : Bool) (x : ι) (hx : x ≠ i.val) (hy : x ≠ p.val i) :
    x ∈ chosenHalf p (Function.update b i a) ↔ x ∈ chosenHalf p b := by
  simp only [chosenHalf, mem_filter, mem_univ, true_and]
  split
  · rename_i h
    rw [Function.update_of_ne (show (⟨x,h⟩ : ↥(pairLabels p)) ≠ i from
      fun he => hx (congrArg Subtype.val he))]
  · rename_i h
    have hn : p.val x ≠ i.val := fun he => hy (by rw [← he, p.property.1])
    rw [Function.update_of_ne (show (⟨p.val x, (label_cross p x).mpr h⟩ : ↥(pairLabels p)) ≠ i
      from fun he => hn (congrArg Subtype.val he))]

private lemma pair_private (hc : Fintype.card ι = 2*h) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {M : Finset ι → Measure Ω} (hM : ExchangeDP h ε δ M) (p : Pairing ι) :
    SecretDP ε δ (fun b => M (chosenHalf p b)) := by
  intro b i a A hA
  dsimp only
  have hs := cross_card hc p _ (chosen_cross p b)
  by_cases he : a = b i
  · rw [he, Function.update_eq_self]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left measureReal_nonneg
      (Real.one_le_exp hε)) hδ
  have hn := p.property.2 i
  have ho := other_pairs p b i a
  cases hb : b i
  · have ha : a = true := by cases a <;> simp_all
    have eq : chosenHalf p (Function.update b i a) =
        insert i.val ((chosenHalf p b).erase (p.val i)) := by
      ext x
      by_cases hx : x = i.val
      · subst x
        simp [chosen_label, ha]
      by_cases hy : x = p.val i
      · subst x
        simp [chosen_partner, ha, hn]
      simp [hx, hy, ho x hx hy]
    rw [eq]
    exact hM _ hs _ ((chosen_partner p b i).mpr hb) _ (by simp [chosen_label, hb]) A hA
  · have ha : a = false := by cases a <;> simp_all
    have eq : chosenHalf p (Function.update b i a) =
        insert (p.val i) ((chosenHalf p b).erase i.val) := by
      ext x
      by_cases hx : x = i.val
      · subst x
        simp [chosen_label, ha, hn.symm]
      by_cases hy : x = p.val i
      · subst x
        simp [chosen_partner, ha]
      simp [hx, hy, ho x hx hy]
    rw [eq]
    exact hM _ hs _ ((chosen_label p b i).mpr hb) _ (by simp [chosen_partner, hb]) A hA

/-- The auditor sees the unordered matching and the release. -/
noncomputable def pairedPower (h : ℕ) (M : Finset ι → Measure Ω)
    (G : (p : Pairing ι) → Ω → ↥(pairLabels p) → Option Bool) (v : ℕ) : ℝ :=
  pairedMean h fun p S => (M S).real {ω | v ≤ correctGuesses (sideBits p S) (G p ω)}

/-- One guess or abstention per pair, with exchange privacy on the half layer. -/
theorem matched_upper (hc : Fintype.card ι = 2*h) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : (p : Pairing ι) → Ω → ↥(pairLabels p) → Option Bool)
    (hG : ∀ p g, MeasurableSet (G p ⁻¹' {g}))
    (hr : ∀ p b, ∀ᵐ ω ∂M (chosenHalf p b), guessCount (G p ω) ≤ r)
    (hrh : r ≤ h) (hv : 1 ≤ v) (hvr : v ≤ r) :
    pairedPower h M G v ≤ auditBound h r 2 v ε δ := by
  have hp : (0 : ℝ) < Fintype.card (Pairing ι) := by
    have ha := Nat.centralBinom_pos h
    have hb := Nat.factorial_pos h
    apply pos_of_mul_pos_left _ (show (0 : ℝ) ≤ 2^h by positivity)
    rw [← pairing_count hc]
    positivity
  rw [pairedPower, paired_average hc, div_le_iff₀ hp, mul_comm, ← card_univ, ← nsmul_eq_mul,
    ← sum_const]
  refine sum_le_sum fun p _ => ?_
  have hc' := pairLabels_card hc p
  have : ∀ b, IsProbabilityMeasure (M (chosenHalf p b)) :=
    fun b => hP _ (cross_card hc p _ (chosen_cross p b))
  have ha := oneRun_audit_upper (by simp) _ (pair_private hc hε hδ hM p) (G p) (hG p)
    (hr p) (hc'.symm ▸ hrh) hv hvr
  rw [auditPower, Fintype.card_fun, Fintype.card_bool, hc', Nat.cast_pow, Nat.cast_ofNat] at ha
  simp only [sideBits_chosen]
  exact ha

/-! ### Full recovery under separate hospital quotas -/

/-- The denominator in the single hospital recovery formula. -/
noncomputable def recoveryZ (n h : ℕ) (ε : ℝ) : ℝ :=
  ∑ t ∈ range (h+1), (h.choose t : ℝ) * (n-h).choose t * Real.exp (-ε) ^ t

private lemma recoveryZ_ge (n h : ℕ) (ε : ℝ) : 1 ≤ recoveryZ n h ε := by
  unfold recoveryZ
  simpa using single_le_sum (f := fun t => (h.choose t : ℝ) * (n-h).choose t *
    Real.exp (-ε) ^ t) (fun _ _ => by positivity) (mem_range.mpr (Nat.succ_pos h))

private lemma orbit_value (f : Finset ι → ℝ) (S : Finset ι) (hs : #S = h) :
    (∑ σ : Equiv.Perm ι, f (S.map σ.toEmbedding)) / Fintype.card (Equiv.Perm ι) =
      (∑ T ∈ powersetCard h univ, f T) / (Fintype.card ι).choose h := by
  let L := powersetCard h (univ : Finset ι)
  have hc : #L = (Fintype.card ι).choose h := by simp [L, card_powersetCard]
  have ht : ∀ T ∈ L, ∑ σ : Equiv.Perm ι, f (T.map σ.toEmbedding) =
      ∑ σ : Equiv.Perm ι, f (S.map σ.toEmbedding) := by
    intro T hT
    have he := (mem_powersetCard.mp hT).2
    let e : {i // i ∈ S} ≃ {i // i ∈ T} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hs, he])
    let τ := e.extendSubtype
    have hm : S.map τ.toEmbedding = T := by
      apply eq_of_subset_of_card_le _ (by rw [card_map, hs, he])
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact e.extendSubtype_mem i hi
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    rw [← hm, map_map]
    rfl
  have hu : ∀ σ : Equiv.Perm ι, ∑ T ∈ L, f (T.map σ.toEmbedding) = ∑ T ∈ L, f T := by
    intro σ
    refine sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hT).2⟩
    · intro T hT
      exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hT).2⟩
    · intro T _; ext; simp
    · intro T _; ext; simp
  have eq := sum_congr rfl ht
  rw [sum_comm, sum_const, nsmul_eq_mul, hc] at eq
  simp only [hu, sum_const, card_univ, nsmul_eq_mul] at eq
  have hn := Nat.choose_pos (hs ▸ card_le_univ S : h ≤ Fintype.card ι)
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by positivity), mul_comm,
    mul_comm _ (Fintype.card (Equiv.Perm ι) : ℝ)]
  exact eq.symm

private lemma constant_recovery (hh : 0 < h) (hn : h < Fintype.card ι) (hδ : 0 ≤ δ)
    (w : Finset ι → Finset ι → ℝ) (hw : ∀ S g, 0 ≤ w S g) {D R : ℝ}
    (hd : ∀ S, #S = h → ∑ g, w S g = D) (hr : ∀ S, #S = h → w S S = R)
    (hdp : ∀ S, #S = h → ∀ i ∈ S, ∀ l ∉ S, ∀ T : Finset (Finset ι),
      ∑ g ∈ T, w S g ≤ Real.exp ε * ∑ g ∈ T, w (insert l (S.erase i)) g + δ) :
    R - δ ≤ (D - δ) / recoveryZ (Fintype.card ι) h ε := by
  classical
  have hz := recoveryZ_ge (Fintype.card ι) h ε
  have hc : (0 : ℝ) < (Fintype.card ι).choose h := by exact_mod_cast Nat.choose_pos hn.le
  by_cases hsmall : D ≤ δ
  · obtain ⟨S, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := h)
      (by simpa using hn.le)
    have hle : R ≤ D := by
      rw [← hr S hs.2, ← hd S hs.2]
      exact single_le_sum (fun g _ => hw S g) (mem_univ S)
    have := div_le_self (sub_nonneg.mpr hsmall) hz
    rw [sub_div] at this ⊢
    linarith
  have hD : 0 < D := hδ.trans_lt (lt_of_not_ge hsmall)
  let _ : MeasurableSpace (Finset ι) := ⊤
  have : DiscreteMeasurableSpace (Finset ι) := ⟨fun _ => trivial⟩
  let M := fun S => tableLaw (fun g => w S g / D)
  have hm : ∀ S A, (M S).real A = (∑ g ∈ univ.filter (· ∈ A), w S g) / D := by
    intro S A
    unfold M
    rw [table_event (w := fun g => w S g / D)
      (fun g => div_nonneg (hw S g) hD.le), sum_div, sum_filter]
  have hp : ∀ S, #S = h → IsProbabilityMeasure (M S) := by
    intro S hs
    exact table_probability (fun g => div_nonneg (hw S g) hD.le)
      (by rw [← sum_div, hd S hs, div_self hD.ne'])
  have he : ExchangeDP h ε (δ/D) M := by
    intro S hs i hi l hl A _
    rw [hm, hm, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (hdp S hs i hi l hl _) hD.le
  let G := fun g : Finset ι => if #g ≤ h then g else ∅
  have hg : ∀ g, #(G g) ≤ h := by
    intro g
    unfold G
    split
    · assumption
    · simp
  have bound := fixedCount_upper hn.le hn.le (v := h) (by unfold InteriorCut; omega)
    M hp he G (fun _ => trivial) (fun _ _ => Filter.Eventually.of_forall hg)
  rw [fixedCount_perfect hh hn ε ((div_le_one hD).mpr (le_of_not_ge hsmall)), splitPower] at bound
  have hl : R / D ≤ δ / D + (1 - δ / D) / recoveryZ (Fintype.card ι) h ε := by
    refine le_trans ?_ bound
    rw [le_div_iff₀ hc, mul_comm, ← card_univ, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun S hs => ?_
    have hS := (mem_powersetCard.mp hs).2
    rw [hm, ← hr S hS]
    exact div_le_div_of_nonneg_right
      (single_le_sum (fun g _ => hw S g) (by simp [G, hS])) hD.le
  have hz' : 0 < recoveryZ (Fintype.card ι) h ε := by linarith
  field_simp at hl ⊢
  linarith

private lemma retained_recovery (hh : 0 < h) (hn : h < Fintype.card ι) (hδ : 0 ≤ δ)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (A : Set Ω) (hA : MeasurableSet A) :
    (∑ S ∈ powersetCard h univ, ((M S).real ((G ⁻¹' {S}) ∩ A) - δ)) ≤
      (∑ S ∈ powersetCard h univ, ((M S).real A - δ)) / recoveryZ (Fintype.card ι) h ε := by
  classical
  let P := (Fintype.card (Equiv.Perm ι) : ℝ)
  have hp : 0 < P := by unfold P; exact_mod_cast Fintype.card_pos
  let w := fun S g : Finset ι => (∑ σ : Equiv.Perm ι,
    (M (S.map σ.toEmbedding)).real ((G ⁻¹' {g.map σ.toEmbedding}) ∩ A)) / P
  have hw : ∀ S g, 0 ≤ w S g :=
    fun _ _ => div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) hp.le
  have hs : ∀ S, #S = h → ∀ T : Finset (Finset ι),
      ∑ g ∈ T, w S g = (∑ σ : Equiv.Perm ι,
        (M (S.map σ.toEmbedding)).real ((G ⁻¹' ↑(T.map (Equiv.finsetCongr σ).toEmbedding)) ∩ A)) / P := by
    intro S hS T
    unfold w
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    have := hP (S.map σ.toEmbedding) ((card_map _).trans hS)
    have he := sum_measureReal_preimage_singleton (μ := (M (S.map σ.toEmbedding)).restrict A)
      (T.map (Equiv.finsetCongr σ).toEmbedding) (f := G) (fun g _ => hG g)
    simp only [measureReal_restrict_apply' hA, sum_map] at he
    exact he
  have hd : ∀ S, #S = h → ∑ g, w S g =
      (∑ T ∈ powersetCard h univ, (M T).real A) / (Fintype.card ι).choose h := by
    intro S hS
    rw [hs S hS, ← orbit_value (fun T => (M T).real A) S hS]
    simp [P]
  have hr : ∀ S, #S = h → w S S =
      (∑ T ∈ powersetCard h univ, (M T).real ((G ⁻¹' {T}) ∩ A)) / (Fintype.card ι).choose h :=
    fun S hS => orbit_value (fun T => (M T).real ((G ⁻¹' {T}) ∩ A)) S hS
  have step := constant_recovery hh hn hδ (ε := ε) w hw hd hr (by
    intro S hS i hi l hl T
    have hT : #(insert l (S.erase i)) = h := by
      rw [card_insert_of_notMem (fun hx => hl (mem_of_mem_erase hx)), card_erase_of_mem hi]
      omega
    rw [hs S hS, hs _ hT, ← mul_div_assoc, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne',
      mul_sum, mul_comm δ P, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    rw [map_insert, map_erase]
    apply hM _ ((card_map _).trans hS) _ ((mem_map' σ.toEmbedding).mpr hi) _
      (mt (mem_map' σ.toEmbedding).mp hl)
    apply MeasurableSet.inter _ hA
    rw [← Set.biUnion_preimage_singleton]
    exact Finset.measurableSet_biUnion _ fun g _ => hG g)
  simp only [sum_sub_distrib, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have hc : (0 : ℝ) < (Fintype.card ι).choose h := by exact_mod_cast Nat.choose_pos hn.le
  have hz : 0 < recoveryZ (Fintype.card ι) h ε := lt_of_lt_of_le zero_lt_one (recoveryZ_ge _ _ _)
  field_simp at step ⊢
  linarith

/-- Candidate count and inclusion quota at one hospital. -/
structure Quota where
  n : ℕ
  h : ℕ
  pos : 0 < h
  lt : h < n

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Roster (q : J → Quota) := (j : J) → Finset (Fin (q j).n)

def rosters (q : J → Quota) : Finset (Roster q) :=
  Fintype.piFinset fun j => powersetCard (q j).h univ

private lemma roster_mem {q : J → Quota} {x : Roster q} :
    x ∈ rosters q ↔ ∀ j, #(x j) = (q j).h := by
  simp [rosters, Fintype.mem_piFinset]

private lemma rosters_pos (q : J → Quota) : (0 : ℝ) < #(rosters q) := by
  suffices (rosters q).Nonempty by exact_mod_cast this.card_pos
  refine Fintype.piFinset_nonempty.mpr fun j => card_pos.mp ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  exact Nat.choose_pos (q j).lt.le

private lemma roster_update {q : J → Quota} {x : Roster q} (hx : x ∈ rosters q)
    (j : J) {S : Finset (Fin (q j).n)} (hs : #S = (q j).h) :
    Function.update x j S ∈ rosters q := by
  refine roster_mem.mpr fun k => ?_
  by_cases hk : k = j
  · subst k
    rwa [Function.update_self]
  rw [Function.update_of_ne hk]
  exact roster_mem.mp hx k

/-- Exchanging two patients at one hospital keeps the other hospitals fixed. -/
def QuotaDP (q : J → Quota) (ε δ : ℝ) (M : Roster q → Measure Ω) : Prop :=
  ∀ x ∈ rosters q, ∀ j, ExchangeDP (q j).h ε δ (fun S => M (Function.update x j S))

noncomputable def recoveryPower (q : J → Quota) (M : Roster q → Measure Ω) (G : Ω → Roster q) : ℝ :=
  (∑ x ∈ rosters q, (M x).real (G ⁻¹' {x})) / #(rosters q)

noncomputable def quotaBound (q : J → Quota) (ε δ : ℝ) : ℝ :=
  δ + (1-δ) / ∏ j, recoveryZ (q j).n (q j).h ε

private lemma roster_sum (q : J → Quota) (j : J) (f : Roster q → ℝ) :
    (∑ x ∈ rosters q, ∑ S ∈ powersetCard (q j).h univ, f (Function.update x j S)) =
      ((q j).n.choose (q j).h : ℝ) * ∑ x ∈ rosters q, f x := by
  let L := powersetCard (q j).h (univ : Finset (Fin (q j).n))
  let e := fun z : Roster q × Finset (Fin (q j).n) => (Function.update z.1 j z.2, z.1 j)
  have he : ∀ z ∈ rosters q ×ˢ L, e z ∈ rosters q ×ˢ L := by
    rintro ⟨x,S⟩ hz
    obtain ⟨hx,hs⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨roster_update hx j (mem_powersetCard.mp hs).2,
      mem_powersetCard.mpr ⟨subset_univ _, roster_mem.mp hx j⟩⟩
  have hi : ∀ z ∈ rosters q ×ˢ L, e (e z) = z := by
    rintro ⟨x,S⟩ _
    simp [e]
  calc
    _ = ∑ x ∈ rosters q, ∑ _S ∈ L, f x := by
      rw [← sum_product', ← sum_product']
      exact sum_nbij' e e he he hi hi fun _ _ => rfl
    _ = _ := by simp [L, sum_const, card_powersetCard, ← mul_sum]

private def recovered {q : J → Quota} (G : Ω → Roster q) (I : Finset J) (x : Roster q) : Set Ω :=
  {ω | ∀ j ∈ I, G ω j = x j}

private lemma quota_step (q : J → Quota) (hδ : 0 ≤ δ)
    (M : Roster q → Measure Ω) (hP : ∀ x ∈ rosters q, IsProbabilityMeasure (M x))
    (hM : QuotaDP q ε δ M) (G : Ω → Roster q)
    (hG : ∀ j g, MeasurableSet ((fun ω => G ω j) ⁻¹' {g})) (I : Finset J) (j : J) (hj : j ∉ I) :
    (∑ x ∈ rosters q, ((M x).real (recovered G (insert j I) x) - δ)) ≤
      (∑ x ∈ rosters q, ((M x).real (recovered G I x) - δ)) / recoveryZ (q j).n (q j).h ε := by
  have hc : (0 : ℝ) < (q j).n.choose (q j).h := by exact_mod_cast Nat.choose_pos (q j).lt.le
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_div_assoc, ← roster_sum q j, ← roster_sum q j, sum_div]
  refine sum_le_sum fun x hx => ?_
  have ha : MeasurableSet (recovered G I x) := by
    rw [show recovered G I x = ⋂ k ∈ I, (fun ω => G ω k) ⁻¹' {x k} by ext; simp [recovered]]
    exact I.measurableSet_biInter fun k _ => hG k _
  have he : ∀ S, recovered G I (Function.update x j S) = recovered G I x := by
    intro S
    ext ω
    exact forall_congr' fun k => forall_congr' fun hk => by
      rw [Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))]
  have hu : ∀ S, recovered G (insert j I) (Function.update x j S) =
      ((fun ω => G ω j) ⁻¹' {S}) ∩ recovered G I x := by
    intro S
    rw [← he S]
    ext ω
    simp [recovered]
  simp only [he, hu]
  have ht := retained_recovery (q j).pos (by simpa using (q j).lt) hδ _
    (fun S hs => hP _ (roster_update hx j hs)) (hM x hx j) _ (hG j) _ ha
  simpa only [Fintype.card_fin] using ht

/-- Upper bound on full recovery for any finite family of nontrivial quotas. -/
theorem quota_upper (q : J → Quota) (hδ : 0 ≤ δ)
    (M : Roster q → Measure Ω) (hP : ∀ x ∈ rosters q, IsProbabilityMeasure (M x))
    (hM : QuotaDP q ε δ M) (G : Ω → Roster q)
    (hG : ∀ j g, MeasurableSet ((fun ω => G ω j) ⁻¹' {g})) :
    recoveryPower q M G ≤ quotaBound q ε δ := by
  have aux : ∀ I : Finset J, (∑ x ∈ rosters q, ((M x).real (recovered G I x) - δ)) ≤
      #(rosters q) * (1-δ) / ∏ j ∈ I, recoveryZ (q j).n (q j).h ε := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [prod_empty, div_one, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have := hP x hx
      simp [recovered]
    | @insert j I hj ih =>
      refine (quota_step q hδ M hP hM G hG I j hj).trans ?_
      rw [prod_insert hj, mul_comm (recoveryZ _ _ _), ← div_div]
      exact div_le_div_of_nonneg_right ih (zero_le_one.trans (recoveryZ_ge _ _ _))
  have he : ∀ x, recovered G univ x = G ⁻¹' {x} := by
    intro x
    ext ω
    simp [recovered, funext_iff]
  have ht := aux univ
  simp only [he, sum_sub_distrib, sum_const, nsmul_eq_mul] at ht
  rw [recoveryPower, quotaBound, div_le_iff₀ (rosters_pos q), mul_comm, mul_add, ← mul_div_assoc]
  linarith

private lemma site_table (q : Quota) (hε : 0 ≤ ε) :
    ∃ w : Finset (Fin q.n) → Finset (Fin q.n) → ℝ, (∀ S g, 0 ≤ w S g) ∧
      (∀ S, #S = q.h → ∑ g, w S g = 1) ∧
      (∀ S, #S = q.h → ∀ i ∈ S, ∀ l ∉ S, ∀ g,
        w S g ≤ Real.exp ε * w (insert l (S.erase i)) g) ∧
      (∑ S ∈ powersetCard q.h univ, w S S) = q.n.choose q.h / recoveryZ q.n q.h ε := by
  classical
  let _ : MeasurableSpace (Finset (Fin q.n)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Fin q.n)) := ⟨fun _ => trivial⟩
  have hn : q.h < Fintype.card (Fin q.n) := by simpa using q.lt
  have hi : InteriorCut (Fintype.card (Fin q.n)) q.h q.h q.h := by
    have := q.pos
    unfold InteriorCut
    omega
  obtain ⟨M, hp, hd, hs, he⟩ := fixedCount_attained hn.le hn.le hi hε (le_refl (0 : ℝ))
  refine ⟨fun S g => (M S).real {g}, fun _ _ => measureReal_nonneg, ?_, ?_, ?_⟩
  · intro S hS
    have := hp S hS
    rw [sum_measureReal_singleton]
    simp
  · intro S hS i hi l hl g
    simpa only [add_zero] using hd S hS i hi l hl {g} trivial
  · have eq : ∀ S ∈ powersetCard q.h univ,
        (M S).real {g | q.h ≤ #(S ∩ id g)} = (M S).real {S} := by
      intro S hS
      have h := (mem_powersetCard.mp hS).2
      apply measureReal_congr
      filter_upwards [hs S h] with g hg
      change (q.h ≤ #(S ∩ g)) = (g = S)
      apply propext
      constructor
      · intro hle
        have hsub : S ∩ g = g := eq_of_subset_of_card_le inter_subset_right (hg.trans_le hle)
        exact eq_of_subset_of_card_le (hsub ▸ inter_subset_left : g ⊆ S) (by omega)
      · rintro rfl
        simp [h]
    rw [splitPower, fixedCount_perfect q.pos hn ε zero_le_one, sum_congr rfl eq,
      Fintype.card_fin, zero_add, sub_zero] at he
    have hc : (q.n.choose q.h : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos q.lt.le).ne'
    rw [(div_eq_iff hc).mp he, recoveryZ]
    ring

private lemma product_table (q : J → Quota) (hε : 0 ≤ ε) :
    ∃ w : Roster q → Roster q → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x ∈ rosters q, ∑ y, w x y = 1) ∧
      (∀ x ∈ rosters q, ∀ j S, #S = (q j).h → ∀ i ∈ S, ∀ l ∉ S, ∀ y,
        w (Function.update x j S) y ≤ Real.exp ε *
          w (Function.update x j (insert l (S.erase i))) y) ∧
      (∑ x ∈ rosters q, w x x) = #(rosters q) / ∏ j, recoveryZ (q j).n (q j).h ε := by
  choose w hw hp hd he using fun j => site_table (q j) hε
  refine ⟨fun x y => ∏ j, w j (x j) (y j), fun x y => prod_nonneg fun j _ => hw j _ _,
    ?_, ?_, ?_⟩
  · intro x hx
    rw [← Fintype.prod_sum (fun j => w j (x j))]
    exact prod_eq_one fun j _ => hp j _ (roster_mem.mp hx j)
  · intro x _ j S hS i hi l hl y
    have hu : ∀ T, (∏ k, w k (Function.update x j T k) (y k)) =
        w j T (y j) * ∏ k ∈ univ.erase j, w k (x k) (y k) := by
      intro T
      rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
      congr 1
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    dsimp only
    rw [hu, hu, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd j S hS i hi l hl _) (prod_nonneg fun k _ => hw k _ _)
  · unfold rosters
    rw [← prod_univ_sum _ (fun j S => w j S S), Fintype.card_piFinset, Nat.cast_prod]
    simp only [he, card_powersetCard, card_univ, Fintype.card_fin, prod_div_distrib]

/-- One shared reveal with probability delta, otherwise independent pure channels. -/
theorem quota_attained (q : J → Quota) (hε : 0 ≤ ε) (hd : δ ∈ Set.Icc (0 : ℝ) 1) :
    letI : MeasurableSpace (Roster q) := ⊤
    ∃ M : Roster q → Measure (Roster q), (∀ x ∈ rosters q, IsProbabilityMeasure (M x)) ∧
      QuotaDP q ε δ M ∧ recoveryPower q M id = quotaBound q ε δ := by
  classical
  let _ : MeasurableSpace (Roster q) := ⊤
  have : DiscreteMeasurableSpace (Roster q) := ⟨fun _ => trivial⟩
  obtain ⟨w, hw, hp, hdp, he⟩ := product_table q hε
  have hδ := hd.1
  have hδ' := sub_nonneg.mpr hd.2
  let a := fun x y => (if y = x then δ else 0) + (1-δ) * w x y
  have ha : ∀ x y, 0 ≤ a x y := fun x y =>
    add_nonneg (by split; exacts [hδ, le_rfl]) (mul_nonneg hδ' (hw x y))
  let M := fun x => tableLaw (a x)
  have hm : ∀ x A, (M x).real A = (if x ∈ A then δ else 0) +
      (1-δ) * ∑ y ∈ univ.filter (· ∈ A), w x y := by
    intro x A
    rw [show (M x).real A = _ from table_event (ha x) A, ← sum_filter]
    simp [a, sum_add_distrib, ← mul_sum]
  refine ⟨M, fun x hx => table_probability (ha x) ?_, ?_, ?_⟩
  · simp [a, sum_add_distrib, ← mul_sum, hp x hx]
  · intro x hx j S hS i hi l hl A _
    dsimp only
    rw [hm, hm]
    let T := univ.filter (fun y : Roster q => y ∈ A)
    have ht := sum_le_sum (fun y (_ : y ∈ T) => hdp x hx j S hS i hi l hl y)
    rw [← mul_sum] at ht
    have hle := mul_le_mul_of_nonneg_left ht hδ'
    have hpos := mul_nonneg (Real.exp_pos ε).le hδ
    unfold T at hle
    split_ifs <;> linarith
  · have hx : ∀ x, (M x).real (id ⁻¹' {x}) = δ + (1-δ) * w x x := by
      intro x
      rw [hm]
      simp [sum_filter]
    rw [recoveryPower, sum_congr rfl (fun x _ => hx x), sum_add_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum, he, quotaBound]
    have hc := rosters_pos q
    field_simp

end DPLean.RandomHalfAudit
