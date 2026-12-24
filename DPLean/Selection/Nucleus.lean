import DPLean.Selection.BoxSoftmax

/-!
# Nucleus (top-p) and top-k truncation of softmax sampling: when privacy fails completely

A decoder with the scaled scores `s` (see `DPLean.Selection.BoxSoftmax`: `a = R / τ` is the scaled clip range and `b = D / τ` is the
scaled change of one score) often truncates the softmax law before it samples.

* **Top-k** keeps the `k` items with the largest scores (`1 ≤ k`).
* **Nucleus (top-p) sampling** with the target mass `π` (`0 < π ≤ 1`) keeps the shortest list of the most probable items whose
  total probability is at least `π`. `IsNucleus p π N` holds exactly when some order of the items by decreasing probability, with
  an arbitrary order inside ties, gives `N` as the shortest prefix with mass at least `π`.

After the truncation the decoder samples from the kept items only (`truncLaw`; it is a probability law if the kept set has
positive mass). The kept set depends on the private scores. If two neighbouring inputs have kept sets with no common item, an
observer can tell the two inputs apart with certainty: privacy fails completely (`trunc_profile_eq_one_of_disjoint`,
`trunc_profile_isGreatest_of_disjoint`: the privacy profile `δ(ε)` is `1` for each `ε`).

The definitions also allow `π ≤ 0` (then the empty set is a nucleus) and `k = 0`. These cases are not sampling mechanisms. The
theorems are true there, but they have no content.

Main results. Let `nucleusThreshold b = e^b / (1 + e^b)` (the logistic function of `b`).

* `nucleus_inter_nonempty`: if `π > nucleusThreshold b`, then two sets with softmax mass at least `π` under two neighbouring score
  vectors always have a common item. So nuclei of neighbouring inputs always overlap.
* `trunc_profile_le`: in that case `δ(ε) ≤ 1 - 1 / (1 + (V - 1) e^a) < 1` for each `ε ≥ 0`. This bound is weak. Pure differential
  privacy can still fail, because the two kept sets can be different.
* `nucleus_disjoint_of_le`: if `0 < b ≤ a`, the number of candidates is even and `π ≤ nucleusThreshold b`, there are two
  neighbouring score vectors in the box for which each nucleus of the first input and each nucleus of the second input are disjoint.
* `exists_disjoint_nuclei_iff`: so, for an even positive number of candidates and `0 < b ≤ a`, disjoint nuclei are possible
  **if and only if** `π ≤ nucleusThreshold b`.
* `exists_disjoint_topK`: for top-k with `2 k ≤ V` there are neighbouring inputs with disjoint top-k sets, for each `0 < b ≤ a`.
  So top-k with `1 ≤ k ≤ V / 2` has no safe range of `b`. (For `2 k > V` two sets of `k` items always have a common item.)

Example: for `π = 0.9` the threshold is `b = log 9 ≈ 2.1972`. At this value the usual pure differential privacy bound for softmax
sampling without truncation is `2 b ≈ 4.3944` for one token.

Earlier work. The loss of the support under top-k truncation is known (InvisibleInk, arXiv 2507.02974, Section 4). Zhao, Li and
Wang (arXiv 2402.05864, Appendix B.2) discuss the instability of top-k and top-p sampling. The inequality for the odds of an event
follows from the bounded-range property of the exponential mechanism (Durfee and Rogers, arXiv 1905.04273, Definition 4.2). In a
search on 23 and 24 December 2026 we did not find the sharp threshold `nucleusThreshold b` or the matching example.

Limits. The example needs an even number of candidates. For an odd number of candidates the sharp threshold can be smaller, and it
depends on `a` also; this file does not treat that case. The file does not give the exact privacy profile of nucleus sampling
above the threshold.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The threshold -/

/-- The threshold `e^b / (1 + e^b)`: the logistic function of `b`. -/
noncomputable def nucleusThreshold (b : ℝ) : ℝ := Real.exp b / (1 + Real.exp b)

theorem nucleusThreshold_pos (b : ℝ) : 0 < nucleusThreshold b := by
  unfold nucleusThreshold
  positivity

theorem nucleusThreshold_lt_one (b : ℝ) : nucleusThreshold b < 1 := by
  have h := Real.exp_pos b
  rw [nucleusThreshold, div_lt_one (by positivity)]
  linarith

theorem half_le_nucleusThreshold {b : ℝ} (hb : 0 ≤ b) : 1 / 2 ≤ nucleusThreshold b := by
  have h := Real.one_le_exp hb
  rw [nucleusThreshold, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem nucleusThreshold_strictMono : StrictMono nucleusThreshold := by
  intro x y hxy
  have h := Real.exp_lt_exp.2 hxy
  rw [nucleusThreshold, nucleusThreshold, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The mass `π` is at most the threshold if and only if `b ≥ log (π / (1 - π))`. -/
theorem le_nucleusThreshold_iff {b π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    π ≤ nucleusThreshold b ↔ Real.log (π / (1 - π)) ≤ b := by
  have h1 : 0 < 1 - π := by linarith
  rw [Real.log_le_iff_le_exp (div_pos hπ0 h1), div_le_iff₀ h1, nucleusThreshold, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Nuclei and truncated laws -/

/-- `N` is a nucleus of the probabilities `p` for the target mass `π`: each item of `N` is at least as probable as each item
outside `N`, the mass of `N` is at least `π`, and the mass of `N` without one of its items is less than `π`. -/
def IsNucleus (p : ι → ℝ) (π : ℝ) (N : Finset ι) : Prop :=
  (∀ i ∈ N, ∀ j ∉ N, p j ≤ p i) ∧ π ≤ ∑ i ∈ N, p i ∧ ∀ i ∈ N, ∑ j ∈ N.erase i, p j < π

/-- A nucleus exists if the target mass is at most the total mass. -/
theorem exists_isNucleus {p : ι → ℝ} {π : ℝ} (hπ : π ≤ ∑ i, p i) : ∃ N, IsNucleus p π N := by
  classical
  -- a set of the smallest cardinality among the sets with the first two properties
  obtain ⟨N, hN, hmin⟩ := exists_min_image
    (univ.filter fun N : Finset ι => (∀ i ∈ N, ∀ j ∉ N, p j ≤ p i) ∧ π ≤ ∑ i ∈ N, p i) card ⟨univ, by simp [hπ]⟩
  obtain ⟨-, htop, hmass⟩ := mem_filter.1 hN
  refine ⟨N, htop, hmass, fun i hi => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  -- remove the least probable item
  obtain ⟨m, hm, hmle⟩ := exists_min_image N p ⟨i, hi⟩
  have hmem : N.erase m ∈
      univ.filter fun N : Finset ι => (∀ i ∈ N, ∀ j ∉ N, p j ≤ p i) ∧ π ≤ ∑ i ∈ N, p i := by
    refine mem_filter.2 ⟨mem_univ _, fun x hx j hj => ?_, ?_⟩
    · have hxN := mem_of_mem_erase hx
      by_cases hjN : j ∈ N
      · have hjm : j = m := by
          by_contra hne
          exact hj (mem_erase.2 ⟨hne, hjN⟩)
        rw [hjm]
        exact hmle x hxN
      · exact htop x hxN j hjN
    · have h1 := add_sum_erase N p hi
      have h2 := add_sum_erase N p hm
      have h3 := hmle i hi
      linarith
  have h4 := hmin _ hmem
  have h5 := card_erase_lt_of_mem hm
  omega

/-- `N` is a top-`k` set of the scores `s`: it has `k` items, and each item of `N` has a score that is at least the score of each
item outside `N`. -/
def IsTopK (s : ι → ℝ) (k : ℕ) (N : Finset ι) : Prop :=
  N.card = k ∧ ∀ i ∈ N, ∀ j ∉ N, s j ≤ s i

/-- The law `p` truncated to the set `N` and normalised again. -/
noncomputable def truncLaw (p : ι → ℝ) (N : Finset ι) (i : ι) : ℝ := if i ∈ N then p i / ∑ j ∈ N, p j else 0

omit [Fintype ι] in
theorem truncLaw_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (N : Finset ι) (i : ι) : 0 ≤ truncLaw p N i := by
  unfold truncLaw
  split_ifs
  · exact div_nonneg (hp i) (sum_nonneg fun j _ => hp j)
  · exact le_rfl

omit [Fintype ι] in
theorem sum_truncLaw {p : ι → ℝ} {N : Finset ι} (hN : 0 < ∑ i ∈ N, p i) : ∑ i ∈ N, truncLaw p N i = 1 := by
  have h : ∑ i ∈ N, truncLaw p N i = ∑ i ∈ N, p i / ∑ j ∈ N, p j :=
    sum_congr rfl fun i hi => by simp [truncLaw, hi]
  rw [h, ← sum_div, div_self hN.ne']

omit [Fintype ι] in
/-- **Complete failure.** If the two kept sets are disjoint, the event "the output is in `N`" has the probability `1` for the
first input and `0` for the second. So `δ(ε) = 1` for each `ε`. -/
theorem trunc_profile_eq_one_of_disjoint {p p' : ι → ℝ} {N N' : Finset ι} (hd : Disjoint N N') (hN : 0 < ∑ i ∈ N, p i)
    (ε : ℝ) :
    ∑ i ∈ N, truncLaw p N i - Real.exp ε * ∑ i ∈ N, truncLaw p' N' i = 1 := by
  have h : ∑ i ∈ N, truncLaw p' N' i = 0 :=
    sum_eq_zero fun i hi => by simp [truncLaw, disjoint_left.1 hd hi]
  rw [sum_truncLaw hN, h, mul_zero, sub_zero]

/-- **Complete failure, as a largest value.** For nonnegative weights, a kept set `N` with positive mass and a disjoint kept set
`N'`: over all events `S`, the largest value of `P(S) - e^ε Q(S)` is `1`, for each real `ε`. Here `P` and `Q` are the two
truncated laws. So the privacy profile is `δ(ε) = 1`. -/
theorem trunc_profile_isGreatest_of_disjoint {p p' : ι → ℝ} {N N' : Finset ι} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hN : 0 < ∑ i ∈ N, p i) (hd : Disjoint N N') (ε : ℝ) :
    IsGreatest (Set.range fun S : Finset ι =>
      (∑ i ∈ S, truncLaw p N i) - Real.exp ε * ∑ i ∈ S, truncLaw p' N' i) 1 := by
  refine ⟨⟨N, trunc_profile_eq_one_of_disjoint hd hN ε⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h1 : ∑ i, truncLaw p N i = 1 := by
    rw [← sum_truncLaw hN]
    exact (sum_subset (subset_univ N) fun i _ hi => by simp [truncLaw, hi]).symm
  have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => truncLaw_nonneg hp N i)
  exact (sub_le_self _ (mul_nonneg (Real.exp_pos ε).le
    (sum_nonneg fun i _ => truncLaw_nonneg hp' N' i))).trans (h2.trans_eq h1)

/-! ### Above the threshold: nuclei overlap -/

/-- The odds of an event change by a factor of at most `e^(2b)`. Only `|s i - s' i| ≤ b` is used. -/
theorem softmax_odds_le {b : ℝ} {s s' : ι → ℝ} (h : ∀ i, |s i - s' i| ≤ b) (S : Finset ι) :
    (∑ i ∈ S, softmax s i) * (∑ i ∈ Sᶜ, softmax s' i) ≤
      Real.exp (2 * b) * ((∑ i ∈ S, softmax s' i) * (∑ i ∈ Sᶜ, softmax s i)) := by
  have key : ∀ (t t' : ι → ℝ), (∀ i, |t i - t' i| ≤ b) → ∀ T : Finset ι,
      ∑ i ∈ T, Real.exp (t i) ≤ Real.exp b * ∑ i ∈ T, Real.exp (t' i) := by
    intro t t' ht T
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (ht i)).2])
  have h1 := key s s' h S
  have h2 := key s' s (fun i => by rw [abs_sub_comm]; exact h i) Sᶜ
  have hnum : (∑ i ∈ S, Real.exp (s i)) * (∑ i ∈ Sᶜ, Real.exp (s' i)) ≤
      Real.exp (2 * b) * ((∑ i ∈ S, Real.exp (s' i)) * (∑ i ∈ Sᶜ, Real.exp (s i))) := by
    calc _ ≤ (Real.exp b * ∑ i ∈ S, Real.exp (s' i)) * (Real.exp b * ∑ i ∈ Sᶜ, Real.exp (s i)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [two_mul, Real.exp_add]; ring
  have hZ : 0 ≤ (∑ j, Real.exp (s j)) * ∑ j, Real.exp (s' j) := by positivity
  simp only [softmax, ← sum_div]
  calc _ = ((∑ i ∈ S, Real.exp (s i)) * (∑ i ∈ Sᶜ, Real.exp (s' i))) /
        ((∑ j, Real.exp (s j)) * ∑ j, Real.exp (s' j)) := div_mul_div_comm _ _ _ _
    _ ≤ (Real.exp (2 * b) * ((∑ i ∈ S, Real.exp (s' i)) * (∑ i ∈ Sᶜ, Real.exp (s i)))) /
        ((∑ j, Real.exp (s j)) * ∑ j, Real.exp (s' j)) := div_le_div_of_nonneg_right hnum hZ
    _ = _ := by
      rw [div_mul_div_comm, mul_div_assoc, mul_comm (∑ j, Real.exp (s j)) (∑ j, Real.exp (s' j))]

/-- **Overlap above the threshold.** If `π > nucleusThreshold b`, a set with mass at least `π` for `s` and a set with mass at least
`π` for `s'` have a common item. -/
theorem nucleus_inter_nonempty {b π : ℝ} {s s' : ι → ℝ} (h : ∀ i, |s i - s' i| ≤ b) (hπ : nucleusThreshold b < π)
    {N N' : Finset ι} (hN : π ≤ ∑ i ∈ N, softmax s i) (hN' : π ≤ ∑ i ∈ N', softmax s' i) : (N ∩ N').Nonempty := by
  have hπ0 : 0 < π := (nucleusThreshold_pos b).trans hπ
  by_contra hcon
  have hdisj : Disjoint N N' := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hcon)
  have hne : N.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at hN
    linarith
  have : Nonempty ι := ⟨hne.choose⟩
  have e1 := sum_add_sum_compl N (softmax s)
  have e2 := sum_add_sum_compl N (softmax s')
  rw [sum_softmax] at e1 e2
  have hsub : ∑ i ∈ N', softmax s' i ≤ ∑ i ∈ Nᶜ, softmax s' i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_compl.2 (disjoint_right.1 hdisj hi))
      fun i _ _ => (softmax_pos s' i).le
  have hodds := softmax_odds_le h N
  have hy0 : 0 ≤ ∑ i ∈ N, softmax s' i := sum_nonneg fun i _ => (softmax_pos s' i).le
  have hx0 : 0 ≤ ∑ i ∈ Nᶜ, softmax s i := sum_nonneg fun i _ => (softmax_pos s i).le
  have hq : 0 ≤ 1 - π := by linarith
  -- both masses on the wrong side are at most `1 - π`
  have hsq : π ^ 2 ≤ (Real.exp b * (1 - π)) ^ 2 := by
    calc π ^ 2 = π * π := sq π
      _ ≤ (∑ i ∈ N, softmax s i) * ∑ i ∈ Nᶜ, softmax s' i :=
          mul_le_mul hN (hN'.trans hsub) hπ0.le (hπ0.le.trans hN)
      _ ≤ _ := hodds
      _ ≤ Real.exp (2 * b) * ((1 - π) * (1 - π)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul (by linarith) (by linarith) hx0 hq
      _ = _ := by rw [two_mul, Real.exp_add]; ring
  have hle : π ≤ Real.exp b * (1 - π) := (sq_le_sq₀ hπ0.le (by positivity)).1 hsq
  have : π ≤ nucleusThreshold b := by
    rw [nucleusThreshold, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- In the box, each softmax probability is at least `1 / (1 + (V - 1) e^a)`. -/
theorem le_softmax_of_box {a : ℝ} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ a) (i : ι) :
    1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp a) ≤ softmax s i := by
  have hV : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hE : 0 ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp a :=
    mul_nonneg (by linarith) (Real.exp_pos a).le
  have hrest : ∑ j ∈ univ.erase i, Real.exp (s j) ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp a := by
    calc _ ≤ ∑ _j ∈ univ.erase i, Real.exp a := sum_le_sum fun j _ => Real.exp_le_exp.2 (hs j).2
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
          Nat.cast_sub (by exact_mod_cast hV), Nat.cast_one]
  have h1 : 1 ≤ Real.exp (s i) := Real.one_le_exp (hs i).1
  have h2 := mul_le_mul_of_nonneg_right h1 hE
  rw [softmax, ← add_sum_erase _ _ (mem_univ i), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The truncated law has total mass `1` over all items. -/
private theorem sum_univ_truncLaw {p : ι → ℝ} {N : Finset ι} (hN : 0 < ∑ i ∈ N, p i) : ∑ i, truncLaw p N i = 1 := by
  rw [← sum_truncLaw hN]
  exact (sum_subset (subset_univ N) fun i _ hi => by simp [truncLaw, hi]).symm

/-- A set with positive softmax mass keeps each of its items with at least the softmax probability. -/
private theorem softmax_le_truncLaw (s : ι → ℝ) {N : Finset ι} {i : ι} (hi : i ∈ N) :
    softmax s i ≤ truncLaw (softmax s) N i := by
  have : Nonempty ι := ⟨i⟩
  have h0 : 0 < ∑ j ∈ N, softmax s j := sum_pos (fun j _ => softmax_pos s j) ⟨i, hi⟩
  have h1 : ∑ j ∈ N, softmax s j ≤ 1 := by
    rw [← sum_softmax s]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ N) fun j _ _ => (softmax_pos s j).le
  rw [truncLaw, ite_eq_left hi]
  exact le_div_self (softmax_pos s i).le h0 h1

/-- **Above the threshold the failure is not complete.** For `π > nucleusThreshold b`, each `ε ≥ 0` and each event `S`, the
privacy profile of the two truncated laws is at most `1 - 1 / (1 + (V - 1) e^a)`. -/
theorem trunc_profile_le {a b π ε : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') (hπ : nucleusThreshold b < π) (hε : 0 ≤ ε)
    {N N' : Finset ι} (hN : π ≤ ∑ i ∈ N, softmax s i) (hN' : π ≤ ∑ i ∈ N', softmax s' i) (S : Finset ι) :
    ∑ i ∈ S, truncLaw (softmax s) N i - Real.exp ε * ∑ i ∈ S, truncLaw (softmax s') N' i ≤
      1 - 1 / (1 + ((Fintype.card ι : ℝ) - 1) * Real.exp a) := by
  have hπ0 : 0 < π := (nucleusThreshold_pos b).trans hπ
  obtain ⟨i₀, hi₀⟩ := nucleus_inter_nonempty h.2.2 hπ hN hN'
  obtain ⟨hi, hi'⟩ := mem_inter.1 hi₀
  have hP := (le_softmax_of_box h.1 i₀).trans (softmax_le_truncLaw s hi)
  have hQ := (le_softmax_of_box h.2.1 i₀).trans (softmax_le_truncLaw s' hi')
  have hP0 := truncLaw_nonneg (fun i => (softmax_pos s i).le) N
  have hQ0 := truncLaw_nonneg (fun i => (softmax_pos s' i).le) N'
  have hP1 := sum_univ_truncLaw (hπ0.trans_le hN)
  have hQS : 0 ≤ ∑ i ∈ S, truncLaw (softmax s') N' i := sum_nonneg fun i _ => hQ0 i
  have hexp := mul_le_mul_of_nonneg_right (Real.one_le_exp hε) hQS
  by_cases hS : i₀ ∈ S
  · -- the second law gives the common item enough mass inside `S`
    have h1 : ∑ i ∈ S, truncLaw (softmax s) N i ≤ 1 := by
      rw [← hP1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hP0 i
    have h2 : truncLaw (softmax s') N' i₀ ≤ ∑ i ∈ S, truncLaw (softmax s') N' i :=
      single_le_sum (fun i _ => hQ0 i) hS
    linarith
  · -- the first law gives the common item enough mass outside `S`
    have h1 : ∑ i ∈ insert i₀ S, truncLaw (softmax s) N i ≤ 1 := by
      rw [← hP1]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hP0 i
    rw [sum_insert hS] at h1
    linarith

/-! ### At or below the threshold: disjoint nuclei -/

/-- The scores `b` on the set `H` and `0` outside. -/
def halfScore (H : Finset ι) (b : ℝ) (i : ι) : ℝ := if i ∈ H then b else 0

omit [Fintype ι] in
/-- The scores `b` on `H` and the scores `b` on any other set `H'` are neighbours in the box. -/
private theorem boxAdj_halfScore_any {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (H H' : Finset ι) :
    BoxAdj a b (halfScore H b) (halfScore H' b) := by
  have hbox : ∀ (K : Finset ι) (i : ι), 0 ≤ halfScore K b i ∧ halfScore K b i ≤ b := by
    intro K i
    unfold halfScore
    split_ifs
    · exact ⟨hb, le_rfl⟩
    · exact ⟨le_rfl, hb⟩
  refine ⟨fun i => ⟨(hbox H i).1, (hbox H i).2.trans hba⟩, fun i => ⟨(hbox H' i).1, (hbox H' i).2.trans hba⟩,
    fun i => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(hbox H i).1, (hbox H' i).2]
  · linarith [(hbox H i).2, (hbox H' i).1]

/-- The scores `b` on `H` and the scores `b` on the complement of `H` are neighbours in the box. -/
theorem boxAdj_halfScore {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (H : Finset ι) :
    BoxAdj a b (halfScore H b) (halfScore Hᶜ b) := by
  exact boxAdj_halfScore_any hb hba H Hᶜ

/-- If `H` is one half of the candidates, its softmax mass for the scores `halfScore H b` is the threshold. -/
theorem sum_softmax_halfScore {b : ℝ} {H : Finset ι} (hH : 2 * H.card = Fintype.card ι) (hH0 : H.Nonempty) :
    ∑ i ∈ H, softmax (halfScore H b) i = nucleusThreshold b := by
  have hc : Hᶜ.card = H.card := by
    rw [card_compl]
    omega
  have hm : (0 : ℝ) < H.card := by exact_mod_cast hH0.card_pos
  have h1 : ∑ i ∈ H, Real.exp (halfScore H b i) = H.card * Real.exp b := by
    rw [sum_congr rfl fun i hi => by rw [halfScore, ite_eq_left hi], sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Hᶜ, Real.exp (halfScore H b i) = H.card := by
    rw [sum_congr rfl fun i hi => by rw [halfScore, ite_eq_right (mem_compl.1 hi), Real.exp_zero],
      sum_const, nsmul_eq_mul, mul_one, hc]
  simp only [softmax]
  rw [← sum_div, ← sum_add_sum_compl H, h1, h2, nucleusThreshold,
    show (H.card : ℝ) * Real.exp b + H.card = H.card * (1 + Real.exp b) by ring, mul_div_mul_left _ _ hm.ne']

/-- For `π ≤ nucleusThreshold b` and `b > 0`, each nucleus for the scores `halfScore H b` is inside `H`. -/
theorem isNucleus_halfScore_subset {b π : ℝ} (hb : 0 < b) (hπ : π ≤ nucleusThreshold b) {H : Finset ι}
    (hH : 2 * H.card = Fintype.card ι) (hH0 : H.Nonempty) {N : Finset ι} (hN : IsNucleus (softmax (halfScore H b)) π N) :
    N ⊆ H := by
  intro j hj
  by_contra hjH
  have : Nonempty ι := ⟨j⟩
  -- an item outside `H` can be kept only if all items of `H` are kept
  have hsub : H ⊆ N.erase j := by
    intro i hi
    refine mem_erase.2 ⟨fun h => hjH (h ▸ hi), ?_⟩
    by_contra hiN
    have h1 := hN.1 j hj i hiN
    have hZ : 0 < ∑ l, Real.exp (halfScore H b l) := sum_pos (fun l _ => Real.exp_pos _) univ_nonempty
    rw [softmax, softmax, div_le_div_iff_of_pos_right hZ, Real.exp_le_exp, halfScore, halfScore, ite_eq_left hi,
      ite_eq_right hjH] at h1
    linarith
  have h2 : ∑ i ∈ H, softmax (halfScore H b) i ≤ ∑ i ∈ N.erase j, softmax (halfScore H b) i :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (softmax_pos _ i).le
  rw [sum_softmax_halfScore hH hH0] at h2
  linarith [hN.2.2 j hj]

/-- **Disjoint nuclei at or below the threshold.** For an even number of candidates, `0 < b` and `π ≤ nucleusThreshold b`: each
nucleus for the scores `halfScore H b` and each nucleus for the neighbouring scores `halfScore Hᶜ b` are disjoint. -/
theorem nucleus_disjoint_of_le {b π : ℝ} (hb : 0 < b) (hπ : π ≤ nucleusThreshold b) {H : Finset ι}
    (hH : 2 * H.card = Fintype.card ι) (hH0 : H.Nonempty) {N N' : Finset ι}
    (hN : IsNucleus (softmax (halfScore H b)) π N) (hN' : IsNucleus (softmax (halfScore Hᶜ b)) π N') : Disjoint N N' := by
  have hc : Hᶜ.card = H.card := by
    rw [card_compl]
    omega
  have h1 := isNucleus_halfScore_subset hb hπ hH hH0 hN
  have h2 := isNucleus_halfScore_subset hb hπ (H := Hᶜ) (by omega)
    (card_pos.1 (by rw [hc]; exact hH0.card_pos)) hN'
  exact disjoint_of_subset_left h1 (disjoint_of_subset_right h2 disjoint_compl_right)

/-- **The sharp threshold.** For an even positive number of candidates and `0 < b ≤ a`: there are neighbouring score vectors
in the box with disjoint nuclei if and only if `π ≤ nucleusThreshold b`. The case of interest is `0 < π ≤ 1`. (For `π ≤ 0` both
sides are true for a trivial reason: the empty set is a nucleus.) -/
theorem exists_disjoint_nuclei_iff {a b π : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (hV : Even (Fintype.card ι)) (hV0 : 0 < Fintype.card ι) :
    (∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι,
        IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧ Disjoint N N') ↔ π ≤ nucleusThreshold b := by
  constructor
  · rintro ⟨s, s', hadj, N, N', hN, hN', hd⟩
    by_contra hcon
    have h := nucleus_inter_nonempty hadj.2.2 (not_le.1 hcon) hN.2.1 hN'.2.1
    rw [disjoint_iff_inter_eq_empty.1 hd] at h
    exact not_nonempty_empty h
  · intro hπ
    have hπ1 : π ≤ 1 := hπ.trans (nucleusThreshold_lt_one b).le
    have : Nonempty ι := Fintype.card_pos_iff.1 hV0
    obtain ⟨m, hm⟩ := hV
    obtain ⟨H, -, hH⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := m) (by rw [card_univ]; omega)
    have hH0 : H.Nonempty := card_pos.1 (by omega)
    obtain ⟨N, hN⟩ := exists_isNucleus (p := softmax (halfScore H b)) (π := π) (by rwa [sum_softmax])
    obtain ⟨N', hN'⟩ := exists_isNucleus (p := softmax (halfScore Hᶜ b)) (π := π) (by rwa [sum_softmax])
    exact ⟨_, _, boxAdj_halfScore hb.le hba H, N, N', hN, hN',
      nucleus_disjoint_of_le hb hπ (by omega) hH0 hN hN'⟩

/-! ### Top-k -/

omit [Fintype ι] in
/-- `H` is a top-`k` set of the scores `halfScore H b`. -/
private theorem isTopK_halfScore {b : ℝ} (hb : 0 < b) {k : ℕ} {H : Finset ι} (hH : H.card = k) :
    IsTopK (halfScore H b) k H := by
  refine ⟨hH, fun i hi j hj => ?_⟩
  rw [halfScore, halfScore, ite_eq_left hi, ite_eq_right hj]
  exact hb.le

omit [Fintype ι] in
/-- `H` is the only top-`k` set of the scores `halfScore H b`. -/
private theorem IsTopK.eq_of_halfScore {b : ℝ} (hb : 0 < b) {k : ℕ} {H N : Finset ι} (hH : H.card = k)
    (hN : IsTopK (halfScore H b) k N) : N = H := by
  refine eq_of_subset_of_card_le (fun j hj => ?_) (by rw [hH, hN.1])
  by_contra hjH
  -- all items of `H` are in `N`, and `j` is one more item
  have hsub : H ⊆ N.erase j := by
    intro i hi
    refine mem_erase.2 ⟨fun h => hjH (h ▸ hi), ?_⟩
    by_contra hiN
    have h1 := hN.2 j hj i hiN
    rw [halfScore, halfScore, ite_eq_left hi, ite_eq_right hjH] at h1
    linarith
  have h2 := card_le_card hsub
  have h3 := card_erase_lt_of_mem hj
  have h4 := hN.1
  omega

/-- **Top-k with `k ≤ V / 2` has no safe range.** For `0 < b ≤ a` and `2 k ≤ V` there are neighbouring score vectors in the box
such that top-`k` sets exist for both, and each top-`k` set of the first and each top-`k` set of the second are disjoint. (The
statement allows `k = 0`, where the sets are empty; the content is for `1 ≤ k`.) -/
theorem exists_disjoint_topK {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ (∃ N, IsTopK s k N) ∧ (∃ N', IsTopK s' k N') ∧
      ∀ N N', IsTopK s k N → IsTopK s' k N' → Disjoint N N' := by
  obtain ⟨H, -, hH⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k) (by rw [card_univ]; omega)
  obtain ⟨H', hsub, hH'⟩ := exists_subset_card_eq (s := Hᶜ) (n := k) (by rw [card_compl]; omega)
  refine ⟨halfScore H b, halfScore H' b, boxAdj_halfScore_any hb.le hba H H', ⟨H, isTopK_halfScore hb hH⟩,
    ⟨H', isTopK_halfScore hb hH'⟩, fun N N' hN hN' => ?_⟩
  rw [hN.eq_of_halfScore hb hH, hN'.eq_of_halfScore hb hH']
  exact disjoint_of_subset_right hsub disjoint_compl_right

end DPLean
