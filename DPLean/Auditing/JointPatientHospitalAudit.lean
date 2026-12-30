import DPLean.Auditing.TradeoffAuditExact

/-!
# All guesses correct in one audit with patient and hospital privacy

The same release has two privacy guarantees. We compute the largest probability of
`r` correct guesses in one run. Write `n = card ι`, `E = exp ε`, `H = exp η`,
`D = nδ/r`. The hospital slack is `b`. Pure hospital privacy means `b = 0`.

## Audit choices

| Choice | Mathematical meaning |
| :--- | :--- |
| Sampling | Each of the `n` patients has one independent uniform bit. `auditPower` averages over all vectors. |
| Patient adjacency | `SecretDP ε δ M` compares inputs after replacing one bit. |
| Hospital adjacency | `HospitalSecretDP η M` is pure for any replacement of the entire vector. |
| Observer | The auditor sees the release. Each guess vector has a measurable preimage. Each patient gets one guess or an abstention. |
| Success | Fix `r` in advance. For each input the auditor makes at most `r` guesses almost surely. Success requires `r` correct guesses. Fewer than `r` guesses count as a failure, also if all of them are correct. |
| Construction | A uniform subset of size `r` and an error pattern on that subset give the released guess vector. |

Not in Lean. A randomized auditor uses randomness independent of the mechanism
and the secrets. These coins form part of the observed release with both guarantees.

## Results

* `jointCeil_unique` and `jointCeil_spec` hold for any natural `r`, real `ε, η`
  and nonnegative `D, b`. The unique root in `[0,1]` is `jointCeil r ε η D b`.
  Its equation is
  `x + ∑_{i=1}^r C(r,i) max(0,(x-b)/H,(x-D)/E^i) = 1`.
* `joint_audit_upper` bounds `auditPower M G r` by this root for `b = 0`,
  `1 ≤ r ≤ n`, `ε, δ ≥ 0`, any real `η`, probability laws on any measurable
  output space, and the two guarantees and auditor above. For probability laws
  the pure hospital guarantee already forces `η ≥ 0` (take the whole space).
  `joint_audit_attained` attains it for all these counts and `ε, η, δ ≥ 0`.
  The output has the discrete measurable space. The auditor reads it directly.
* `joint_minimum` gives the same root for `b = 0`, any natural `r`, `ε, D ≥ 0`
  and real `η` as the least of `(1+D A)/(1+A+B/H)` over `0 ≤ k ≤ r`.
  Here `A = ∑_{i=1}^k C(r,i)/E^i` and `B = ∑_{i=k+1}^r C(r,i)`.
* `joint_patient_formula` expands `auditBound n r 2 r ε δ` for any `n`,
  positive `r` and real `ε, δ`. With the cap, `p = min(1,D+(1-D)(E/(1+E))^r)`.
  Put `h = H/(H+2^r-1)`. For `r ≥ 1`, `ε, D ≥ 0` and real `η`,
  `joint_comparison` gives equality of the pure hospital joint root with `p`
  iff `E^r p ≤ H(p-D)`, and with `h` iff `H(h-D) ≤ E h`.
  It is strictly below both iff both inequalities fail.
* `joint_seven` gives `160021/3284000 < 1/20 < min(p,h)` with that fraction
  as the joint root for `n = r = 7`, `E = 2`, `H = 10`, `δ = 1/100000`, `b = 0`.
* `joint_approx_upper` uses hospital privacy `(η,b)` for any two inputs,
  `n = r ≥ 1`, `ε, δ, b ≥ 0`, real `η`, probability laws and measurable guess
  fibres as above. Here `D = δ`. The bit vector itself limits the guess count.

## Proof

Padding guesses outside a null set can only increase the chance of success.
`auditLaw_mem_auditRegion` bounds the patient excess summed over counts.
`weighted_prefix` bounds partial sums of error probabilities using
`C(r,j+s) ≤ C(r-1,j) C(r,s)` for positive `s`. The hospital inequality follows
by flipping each possible error set and summing over the inputs.
`joint_cut` combines a patient prefix and a hospital suffix.
For attainment, give the empty error pattern probability `x`. Give each pattern
of positive size `i` probability `max(x/H,(x-D)/E^i)`. Only the empty pattern on
a subset containing the changed bit can contribute patient excess.

## Interpretation and limits (not in Lean)

A rejection concerns the pair of guarantees. It concerns `ε` alone only when
pure `η` is proved independently for the same release and background data.
A hospital guarantee from patient group privacy gives no independent evidence.
For `δ = 0` that argument gives `H = E^n ≥ E^r`, so the joint value equals `p`.
Attainment for approximate hospital privacy is not proved. The joint problem
with a threshold below `r` and a pure hospital guarantee is in
`JointAuditThreshold.lean` (`JointThreshold.joint_threshold_attained`).

Numerical, not in Lean. Every patient is guessed and some errors are allowed,
so these cases are outside the theorems of this file. At five percent with pure
guarantees, for `(patients, errors allowed)` equal to
`(10,1), (20,3), (30,5), (50,12)`, we compared the smallest `ε` that is not
rejected with and without the hospital guarantee. At `0.1` above the hospital
rejection boundary for `η` the gain in `ε` was between `0.28` and `0.68`.
At `0.5` above it the gain was between `0.05` and `0.22`. At `2` above it the
gain was below `0.04`. These comparisons concern those examples only.

## Prior work (not in Lean)

Partly known. The one-unit audit in arXiv 2305.08846 is followed by the
bounded-guess inequalities of arXiv 2410.22235v1, Theorem 9. For binary
independent secrets and one changed bit, those inequalities apply to the
patient constraint. The library gives the patient value in
`oneRun_audit_upper`, `oneRun_audit_attained` and `auditBound_all`.
The hospital value is standard for a uniform secret with `2^r` values.
For `δ = b = 0` the joint value `1 / ∑_{i=0}^r C(r,i) exp(-min(iε,η))` is
known in essence. The graph distance argument of arXiv 1109.6761,
Theorem 4.1, works with distance `min(iε,η)`. In the search of
30 December 2026 we did not find this joint result for `δ > 0`.
For the all-correct event this gives a small exact answer.
-/

open MeasureTheory Finset Real
open scoped ENNReal

namespace DPLean.JointAudit

noncomputable section

variable {r : ℕ} {ε η D b x : ℝ}

/-- The mass required by the two guarantees. Index `i` in the sum means `i + 1` errors.
Here `D = nδ/r` and `b` is the hospital slack. -/
def jointPhi (r : ℕ) (ε η D b x : ℝ) : ℝ :=
  x + ∑ i ∈ range r, (r.choose (i + 1) : ℝ) *
    max (max 0 ((x - b) / exp η)) ((x - D) / exp ε ^ (i + 1))

/-- The root for nonnegative slacks. Use `b = 0` for pure hospital privacy. -/
def jointCeil (r : ℕ) (ε η D b : ℝ) : ℝ :=
  Function.invFun (jointPhi r ε η D b) 1

private lemma jointPhi_strict (r : ℕ) (ε η D b : ℝ) : StrictMono (jointPhi r ε η D b) := by
  intro x y h
  unfold jointPhi
  exact add_lt_add_of_lt_of_le h (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (max_le_max (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub h.le le_rfl)
      (exp_pos _).le)) (div_le_div_of_nonneg_right (sub_le_sub h.le le_rfl)
        (by positivity))) (Nat.cast_nonneg _))

theorem jointCeil_unique (r : ℕ) (ε η : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ b) :
    ∃! x ∈ Set.Icc (0 : ℝ) 1, jointPhi r ε η D b x = 1 := by
  have hc : Continuous (jointPhi r ε η D b) := by unfold jointPhi; fun_prop
  have h0 : jointPhi r ε η D b 0 = 0 := by
    unfold jointPhi
    rw [zero_add]
    refine sum_eq_zero fun i _ => ?_
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : 0 - b ≤ 0) (exp_pos η).le),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : 0 - D ≤ 0) (by positivity)), mul_zero]
  have h1 : 1 ≤ jointPhi r ε η D b 1 :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨h0.le.trans zero_le_one, h1⟩)
  exact ⟨y, ⟨hy, he⟩, fun z hz => (jointPhi_strict r ε η D b).injective (hz.2.trans he.symm)⟩

theorem jointCeil_spec (r : ℕ) (ε η : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ b) :
    jointCeil r ε η D b ∈ Set.Icc (0 : ℝ) 1 ∧
      jointPhi r ε η D b (jointCeil r ε η D b) = 1 := by
  obtain ⟨y, ⟨hy, he⟩, -⟩ := jointCeil_unique r ε η hD hb
  have h : jointCeil r ε η D b = y := by
    apply (jointPhi_strict r ε η D b).injective
    rw [he]
    exact Function.invFun_eq ⟨y, he⟩
  rw [h]
  exact ⟨hy, he⟩

private lemma choose_exchange (hr : 1 ≤ r) (j s : ℕ) :
    r.choose (j + s + 1) ≤ (r - 1).choose j * r.choose (s + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  change (m + 1).choose (j + s + 1) ≤ m.choose j * (m + 1).choose (s + 1)
  have h : m.choose (j + s) ≤ m.choose j * m.choose s := by
    calc
      _ ≤ m.choose (j + s) * (j + s).choose j :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ = m.choose j * (m - j).choose s := by
        rw [Nat.choose_mul (show j ≤ j + s by omega), Nat.add_sub_cancel_left]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  apply le_of_mul_le_mul_right _ (show 0 < s + 1 by omega)
  calc
    _ ≤ (m + 1).choose (j + s + 1) * (j + s + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = (m + 1) * m.choose (j + s) := (Nat.add_one_mul_choose_eq _ _).symm
    _ ≤ (m + 1) * (m.choose j * m.choose s) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_assoc (m.choose j), ← Nat.add_one_mul_choose_eq]; ring

private lemma loss_prefix (q g : ℕ → ℝ) (hs : ∀ j, q j - exp ε * q (j+1) ≤ g j)
    (i : ℕ) : q 0 - exp ε ^ i * q i ≤ ∑ j ∈ range i, exp ε ^ j * g j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_left (hs i) (show 0 ≤ exp ε ^ i by positivity)]

private lemma weighted_prefix (q g : ℕ → ℝ) (hr : 1 ≤ r)
    (hg : ∀ j, 0 ≤ g j) (hs : ∀ j, q j - exp ε * q (j+1) ≤ g j)
    (hD : ∑ j ∈ range r, ((r-1).choose j : ℝ) * g j ≤ D) {k : ℕ} (hk : k ≤ r) :
    ∑ i ∈ range k, (r.choose (i+1) : ℝ) * ((q 0 - D) / exp ε ^ (i+1)) ≤
      ∑ i ∈ range k, (r.choose (i+1) : ℝ) * q (i+1) := by
  let a (i : ℕ) := (r.choose (i+1) : ℝ) / exp ε ^ (i+1)
  have ha : ∀ i, 0 ≤ a i := fun i => by unfold a; positivity
  have step : ∀ j s, a (j+s) * exp ε ^ j ≤ ((r-1).choose j : ℝ) * a s := by
    intro j s
    have hc : (r.choose (j+s+1) : ℝ) ≤ (r-1).choose j * (r.choose (s+1) : ℝ) :=
      by exact_mod_cast choose_exchange hr j s
    unfold a
    rw [show exp ε ^ (j+s+1) = exp ε ^ j * exp ε ^ (s+1) by rw [← pow_add, Nat.add_assoc]]
    field_simp
    exact hc
  have cost : ∑ i ∈ range k, a i * (q 0 - exp ε ^ (i+1) * q (i+1)) ≤
      D * ∑ i ∈ range k, a i := by
    calc
      _ ≤ ∑ i ∈ range k, a i * (∑ j ∈ range (i+1), exp ε ^ j * g j) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (loss_prefix q g hs _) (ha i)
      _ = ∑ i ∈ range k, ∑ j ∈ range k,
          if j ≤ i then a i * (exp ε ^ j * g j) else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [mul_sum, ← sum_filter]
        have := mem_range.mp hi
        congr 1
        ext j
        simp only [mem_filter, mem_range]
        omega
      _ ≤ (∑ j ∈ range k, ((r-1).choose j : ℝ) * g j) * ∑ i ∈ range k, a i := by
        rw [sum_comm, sum_mul]
        refine sum_le_sum fun j hj => ?_
        rw [← sum_filter, show (range k).filter (fun i => j ≤ i) = Ico j k by
          ext; simp [and_comm], sum_Ico_eq_sum_range]
        calc
          _ ≤ ((r-1).choose j : ℝ) * g j * ∑ s ∈ range (k-j), a s := by
            rw [mul_sum]
            refine sum_le_sum fun s _ => ?_
            linarith [mul_le_mul_of_nonneg_right (step j s) (hg j)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
            (range_subset_range.mpr (Nat.sub_le _ _)) fun i _ _ => ha i)
              (mul_nonneg (Nat.cast_nonneg _) (hg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr hk) fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hg j)).trans hD)
          (sum_nonneg fun i _ => ha i)
  rw [mul_sum, ← sub_nonpos, ← sum_sub_distrib] at cost
  rw [← sub_nonpos, ← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) cost
  unfold a
  field_simp
  ring

private lemma joint_cut (r : ℕ) (hε : 0 ≤ ε) (y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    ∃ k ≤ r, (∀ i < k, z ≤ y / exp ε ^ (i+1)) ∧
      ∀ i ∈ Ico k r, y / exp ε ^ (i+1) ≤ z := by
  let s := (range (r+1)).filter (fun j => j = 0 ∨ z * exp ε ^ j ≤ y)
  have hn : s.Nonempty := ⟨0, by simp [s]⟩
  have hm := mem_filter.mp (max'_mem s hn)
  refine ⟨s.max' hn, Nat.le_of_lt_succ (mem_range.mp hm.1), ?_, ?_⟩
  · intro i hi
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_exp hε) hi) hz).trans
      (hm.2.resolve_left (by omega))
  · intro i hi
    obtain ⟨hki, hir⟩ := mem_Ico.mp hi
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    have := le_max' s (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr h.le⟩)
    omega

private lemma joint_mass (q : ℕ → ℝ) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (hN : ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1)
    (hP : ∑ j ∈ range r, ((r-1).choose j : ℝ) * max 0 (q j - exp ε * q (j+1)) ≤ D)
    (hH : ∀ i ≤ r, max 0 ((q 0 - b) / exp η) ≤ q i) :
    jointPhi r ε η D b (q 0) ≤ 1 := by
  let z := max 0 ((q 0 - b) / exp η)
  obtain ⟨k, hk, hl, hu⟩ := joint_cut r hε (q 0 - D) (show 0 ≤ z from le_max_left _ _)
  rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm] at hN
  unfold jointPhi
  rw [← hN]
  apply add_le_add_right
  rw [← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico (fun i => (r.choose (i+1) : ℝ) *
    q (i+1)) hk]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (weighted_prefix q _ hr (fun _ => le_max_left _ _)
      (fun _ => le_max_right _ _) hP hk)
    exact sum_congr rfl fun i hi => by rw [max_eq_right (hl i (mem_range.mp hi))]
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [max_eq_left (hu i hi)]
    exact hH _ (mem_Ico.mp hi).2

private lemma joint_budget {n : ℕ} {δ : ℝ} (a q : ℕ → ℝ) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (ha : a ∈ auditRegion n r 2 (pairCurve ε δ))
    (hq : ∀ i ≤ r, a (r-i) = (r.choose i : ℝ) * q i) :
    ∑ j ∈ range r, ((r-1).choose j : ℝ) * max 0 (q j - exp ε * q (j+1)) ≤ n * δ / r := by
  have h := ha.2.2.2 ε hε
  norm_num [pairCurve] at h
  rw [← sum_range_reflect] at h
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) h
  have hjr := mem_range.mp hj
  have hc : ((r-1).choose j : ℝ) * r = (r.choose (j+1) : ℝ) * (j+1) := by
    have h1 := Nat.add_one_mul_choose_eq (r-1) j
    rw [Nat.sub_add_cancel hr, Nat.mul_comm r] at h1
    exact_mod_cast h1
  have hd : (r.choose (j+1) : ℝ) * (j+1) = (r.choose j : ℝ) * (r-j) := by
    rw [← Nat.cast_sub hjr.le]
    exact_mod_cast Nat.choose_succ_right_eq r j
  rw [show r-1-j+1 = r-j by omega, hq j hjr.le, show r-1-j = r-(j+1) by omega,
    hq (j+1) hjr, Nat.cast_sub hjr, Nat.cast_succ]
  rw [mul_right_comm, hc, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  linear_combination q j * hd

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {δ : ℝ}

/-- Pure privacy for any replacement of the vector of patient bits. -/
def HospitalSecretDP (η : ℝ) (M : (ι → Bool) → Measure Ω) : Prop :=
  ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S

private def guessed (g : ι → Option Bool) : Finset ι :=
  univ.filter fun i => (g i).isSome

private def errors (u : ι → Bool) (g : ι → Option Bool) : Finset ι :=
  (guessed g).filter fun i => g i ≠ some (u i)

omit [DecidableEq ι] in
private lemma error_count (u : ι → Bool) (g : ι → Option Bool) :
    correctGuesses u g + #(errors u g) = guessCount g := by
  have h := card_filter_add_card_filter_not (s := guessed g) (fun i => g i = some (u i))
  have e : (guessed g).filter (fun i => g i = some (u i)) =
      univ.filter (fun i => g i = some (u i)) := by
    ext i
    simp [guessed]
    intro h
    simp [h]
  rw [e] at h
  exact h

private lemma pad_joint (hrn : r ≤ Fintype.card ι) (g : ι → Option Bool) :
    ∃ g' : ι → Option Bool, guessCount g' = r ∧
      (guessCount g ≤ r → ∀ u, correctGuesses u g ≤ correctGuesses u g') := by
  let S := if guessCount g ≤ r then guessed g else ∅
  have hs : #S ≤ r := by
    unfold S
    split_ifs with h
    · exact h
    · simp
  obtain ⟨T, hT, -, hTr⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hrn)
  refine ⟨fun i => if i ∈ T then some ((g i).getD false) else none, ?_, ?_⟩
  · rw [← hTr, guessCount]
    congr 1
    ext i
    by_cases h : i ∈ T <;> simp [h]
  · intro hg u
    refine card_le_card fun i hi => ?_
    have e := (mem_filter.mp hi).2
    have : i ∈ T := hT (by simp [S, hg, guessed, e])
    simp [this, e]

private lemma padded_law (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrn : r ≤ Fintype.card ι) :
    ∃ F : Ω → ι → Option Bool, (∀ g, MeasurableSet (F ⁻¹' {g})) ∧
      (∀ ω, guessCount (F ω) = r) ∧ auditPower M G r ≤ auditLaw M F r := by
  classical
  choose e he using pad_joint hrn
  refine ⟨e ∘ G, ?_, fun ω => (he (G ω)).1, ?_⟩
  · intro g
    have : (e ∘ G) ⁻¹' {g} = ⋃ g' ∈ univ.filter (fun g' => e g' = g), G ⁻¹' {g'} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g' _ => hG g'
  · refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hr u] with ω hω
    change r ≤ correctGuesses u (G ω) → correctGuesses u (e (G ω)) = r
    have := (he (G ω)).2 hω u
    have h := error_count u (e (G ω))
    rw [(he _).1] at h
    omega

private def toggle (T : Finset ι) (u : ι → Bool) (i : ι) : Bool :=
  if i ∈ T then !(u i) else u i

omit [Fintype ι] in
private lemma toggle_twice (T : Finset ι) : Function.Involutive (toggle T) := by
  intro u
  funext i
  by_cases hi : i ∈ T <;> simp [toggle, hi]

private lemma toggle_errors (T : Finset ι) (u : ι → Bool) (g : ι → Option Bool) :
    errors (toggle T u) g = T ↔ T ⊆ guessed g ∧ errors u g = ∅ := by
  constructor
  · intro h
    refine ⟨by rw [← h]; exact filter_subset _ _, ?_⟩
    ext i
    have hi := Finset.ext_iff.mp h i
    by_cases ht : i ∈ T <;> cases hg : g i <;> cases hu : u i <;>
      simp [errors, guessed, toggle, hg, hu, ht] at hi ⊢ <;> grind
  · rintro ⟨hs, he⟩
    ext i
    have hi := Finset.ext_iff.mp he i
    have hsi : i ∈ T → i ∈ guessed g := fun h => hs h
    by_cases ht : i ∈ T <;> cases hg : g i <;> cases hu : u i <;>
      simp [errors, guessed, toggle, hg, hu, ht] at hi hsi ⊢ <;> grind

open scoped Classical in
private lemma count_events (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ ω, guessCount (G ω) = r) (u : ι → Bool)
    (I : Finset (Finset ι)) (P : Finset ι → Set (ι → Option Bool)) (c j : ℕ)
    (hp : ∀ g, guessCount g = r →
      #(I.filter fun T => g ∈ P T) = if correctGuesses u g = j then c else 0) :
    ∑ T ∈ I, μ.real (G ⁻¹' P T) = c * μ.real {ω | correctGuesses u (G ω) = j} := by
  have hf : ∀ S : Set (ι → Option Bool), μ.real (G ⁻¹' S) =
      ∑ g, if g ∈ S then μ.real (G ⁻¹' {g}) else 0 := by
    intro S
    rw [← sum_filter, sum_measureReal_preimage_singleton _ fun g _ => hG g]
    congr 1
    ext ω
    simp
  change _ = c * μ.real (G ⁻¹' {g | correctGuesses u g = j})
  rw [sum_congr rfl (fun T (_ : T ∈ I) => hf (P T)), hf {g | correctGuesses u g = j}]
  simp only [Set.mem_ofPred_eq]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hg : guessCount g = r
  · rw [hp g hg]
    split_ifs <;> simp
  · have e : G ⁻¹' {g} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hg (hr ω)
    simp [e]

private lemma hospital_count (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hh : ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S + b)
    (hb : b = 0 ∨ r = Fintype.card ι)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ ω, guessCount (G ω) = r) (i : ℕ) (hi : i ≤ r) :
    (r.choose i : ℝ) * (auditLaw M G r - b) ≤ exp η * auditLaw M G (r-i) := by
  classical
  let I := powersetCard i (univ : Finset ι)
  let P (u : ι → Bool) (T : Finset ι) := {g | errors u g = T}
  have meas : ∀ u T, MeasurableSet (G ⁻¹' P u T) := by
    intro u T
    rw [← Set.biUnion_preimage_singleton]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite _) fun g _ => hG g
  have left : ∀ u, ∑ T ∈ I, (M u).real (G ⁻¹' P (toggle T u) T) =
      r.choose i * (M u).real {ω | correctGuesses u (G ω) = r} := by
    intro u
    refine count_events (M u) G hG hr u I (fun T => P (toggle T u) T) _ _ ?_
    intro g hg
    have h := error_count u g
    by_cases he : correctGuesses u g = r
    · have hz : errors u g = ∅ := card_eq_zero.mp (by omega)
      rw [ite_eq_left he]
      refine Eq.trans (congrArg card (a₂ := powersetCard i (guessed g)) ?_) ?_
      · ext T
        simp [I, P, toggle_errors, hz, and_comm]
      · rw [card_powersetCard, show #(guessed g) = r from hg]
    · have hz : errors u g ≠ ∅ := fun e => he (by rw [e, card_empty] at h; omega)
      simp [P, toggle_errors, hz, he]
  have right : ∀ u, ∑ T ∈ I, (M u).real (G ⁻¹' P u T) =
      (M u).real {ω | correctGuesses u (G ω) = r-i} := by
    intro u
    refine Eq.trans (count_events (M u) G hG hr u I (P u) 1 (r-i) ?_) (by simp)
    intro g hg
    have h := error_count u g
    have e : (errors u g) ∈ I ↔ correctGuesses u g = r-i := by
      simp only [I, mem_powersetCard, subset_univ, true_and]
      omega
    refine Eq.trans (congrArg card (a₂ := if errors u g ∈ I then {errors u g} else ∅) ?_) ?_
    · ext T
      by_cases ht : errors u g ∈ I
      · simp [P, ht, eq_comm]
        grind
      · simp [P, ht]
        grind
    · simp [apply_ite card, e]
  have swap : ∑ u, ∑ T ∈ I, (M (toggle T u)).real (G ⁻¹' P (toggle T u) T) =
      ∑ u, (M u).real {ω | correctGuesses u (G ω) = r-i} := by
    simp_rw [← right]
    rw [sum_comm, sum_comm (s := univ) (t := I)]
    exact sum_congr rfl fun T _ => Equiv.sum_comp (toggle_twice T).toPerm
      (fun u => (M u).real (G ⁻¹' P u T))
  have step : ∀ u, r.choose i * (M u).real {ω | correctGuesses u (G ω) = r} ≤
      exp η * ∑ T ∈ I, (M (toggle T u)).real (G ⁻¹' P (toggle T u) T) + r.choose i * b := by
    intro u
    have hb' : (r.choose i : ℝ) * b = #I * b := by
      rcases hb with h | h
      · simp [h]
      · simp [I, h]
    rw [← left, hb', ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun T _ => hh u (toggle T u) _ (meas _ T)
  have h := sum_le_sum (s := univ) fun u _ => step u
  rw [← mul_sum, sum_add_distrib, ← mul_sum, swap, sum_const, card_univ, nsmul_eq_mul] at h
  have hn : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  unfold auditLaw
  field_simp
  linarith

private lemma joint_audit_upper_aux (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hp : SecretDP ε δ M)
    (hh : ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S + b)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r)
    (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) (hc : b = 0 ∨ r = Fintype.card ι) :
    auditPower M G r ≤ jointCeil r ε η (Fintype.card ι * δ / r) b := by
  obtain ⟨F, hF, hFr, hle⟩ := padded_law M G hG hr hrn
  have hd : CurveDP (pairCurve ε δ) M := by
    intro t _
    by_cases ht : t = ε
    · simpa [pairCurve, ht] using hp
    intro u i a S _
    simp only [pairCurve, ht, ite_false]
    exact measureReal_le_one.trans (le_add_of_nonneg_left
      (mul_nonneg (exp_pos _).le measureReal_nonneg))
  let a := auditLaw M F
  have ha : a ∈ auditRegion (Fintype.card ι) r 2 (pairCurve ε δ) := by
    simpa using auditLaw_mem_auditRegion (by simp : 2 ≤ Fintype.card Bool) M hd F hF hFr hrn
  let q (i : ℕ) := a (r-i) / r.choose i
  have hq : ∀ i ≤ r, a (r-i) = (r.choose i : ℝ) * q i := fun i hi =>
    (mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hi).ne' : (r.choose i : ℝ) ≠ 0)).symm
  have h0 : q 0 = auditLaw M F r := by simp [q, a]
  have hN : ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1 := by
    rw [← ha.2.2.1, ← sum_range_reflect a]
    exact sum_congr rfl fun i hi => by
      rw [Nat.add_sub_cancel, hq i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hH : ∀ i ≤ r, max 0 ((q 0 - b) / exp η) ≤ q i := by
    intro i hi
    refine max_le (div_nonneg (ha.1 _) (Nat.cast_nonneg _)) ?_
    rw [h0, div_le_iff₀ (exp_pos _)]
    have ht := hospital_count M hh hc F hF hFr i hi
    rw [show auditLaw M F (r-i) = _ from hq i hi] at ht
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r.choose i by exact_mod_cast Nat.choose_pos hi)
    linarith
  refine hle.trans ?_
  rw [← h0, ← (jointPhi_strict r ε η (Fintype.card ι * δ / r) b).le_iff_le,
    (jointCeil_spec r ε η (by positivity : 0 ≤ (Fintype.card ι : ℝ) * δ / r) hb).2]
  exact joint_mass q hr1 hε hN (joint_budget a q hr1 hε ha hq) hH

/-- Under both guarantees, `r` correct guesses require at least the mass in `jointPhi`. -/
theorem joint_audit_upper (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hp : SecretDP ε δ M) (hh : HospitalSecretDP η M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι) :
    auditPower M G r ≤ jointCeil r ε η (Fintype.card ι * δ / r) 0 :=
  joint_audit_upper_aux hε hδ le_rfl M hp (fun u v S h => by simpa using hh u v S h)
    G hG hr hr1 hrn (.inl rfl)

private lemma compare_mass (r : ℕ) (hD : 0 ≤ D) (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hf : ∀ i, f i ≤ max (x / exp η) ((x-D) / exp ε ^ (i+1)))
    (hs : x + ∑ i ∈ range r, (r.choose (i+1) : ℝ) * f i = 1) :
    jointCeil r ε η D 0 ≤ x ∧ (jointCeil r ε η D 0 = x ↔
      ∀ i < r, max (x / exp η) ((x-D) / exp ε ^ (i+1)) ≤ f i) := by
  have h := (jointCeil_spec r ε η hD le_rfl).2
  have hm := jointPhi_strict r ε η D 0
  let t (i : ℕ) := max (x / exp η) ((x-D) / exp ε ^ (i+1))
  have he : jointPhi r ε η D 0 x = x + ∑ i ∈ range r, (r.choose (i+1) : ℝ) * t i := by
    simp only [jointPhi, t, sub_zero, max_eq_right (div_nonneg hx (exp_pos η).le)]
  have hle : ∀ i ∈ range r, (r.choose (i+1) : ℝ) * f i ≤ (r.choose (i+1) : ℝ) * t i :=
    fun i _ => mul_le_mul_of_nonneg_left (hf i) (Nat.cast_nonneg _)
  constructor
  · rw [← hm.le_iff_le, h, he, ← hs]
    exact add_le_add le_rfl (sum_le_sum hle)
  · rw [← hm.injective.eq_iff, h, he, ← hs, add_right_inj, sum_eq_sum_iff_of_le hle]
    constructor
    · intro heq i hi
      have hp : (0 : ℝ) < r.choose (i+1) := by exact_mod_cast Nat.choose_pos hi
      exact (mul_left_cancel₀ hp.ne' (heq i (mem_range.mpr hi))).symm.le
    · intro ht i hi
      exact congrArg ((r.choose (i+1) : ℝ) * ·) (le_antisymm (hf i) (ht i (mem_range.mp hi)))

private lemma patient_mass (r : ℕ) (ε D : ℝ) :
    let y := D + (1-D) * (exp ε / (1+exp ε)) ^ r
    y + ∑ i ∈ range r, (r.choose (i+1) : ℝ) * ((y-D) / exp ε ^ (i+1)) = 1 := by
  intro y
  have h : ∑ i ∈ range (r+1), (r.choose i : ℝ) * ((y-D) / exp ε ^ i) =
      (y-D) * ((exp ε)⁻¹ + 1)^r := by
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, inv_pow]
    ring
  rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, div_one] at h
  have h1 : (y-D) * ((exp ε)⁻¹ + 1)^r = 1-D := by
    dsimp only [y]
    rw [add_sub_cancel_left, mul_assoc, ← mul_pow,
      show exp ε / (1 + exp ε) * ((exp ε)⁻¹ + 1) = 1 by field_simp, one_pow, mul_one]
  linarith

private lemma hospital_mass (r : ℕ) (η : ℝ) :
    let z := exp η / (exp η + 2^r - 1)
    0 < z ∧ (1 ≤ r → z < 1) ∧
      z + ∑ i ∈ range r, (r.choose (i+1) : ℝ) * (z / exp η) = 1 := by
  intro z
  have h2 : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hd : 0 < exp η + 2^r - 1 := by linarith [exp_pos η]
  refine ⟨div_pos (exp_pos _) hd, fun hr => (div_lt_one hd).mpr ?_, ?_⟩
  · linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr]
  · have h : ∑ i ∈ range (r+1), (r.choose i : ℝ) = 2^r := by exact_mod_cast Nat.sum_range_choose r
    rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at h
    rw [← sum_mul, show ∑ i ∈ range r, (r.choose (i+1) : ℝ) = 2^r - 1 by linarith]
    unfold z
    field_simp
    ring

private lemma hospital_test (hr : 1 ≤ r) (hε : 0 ≤ ε) (η : ℝ) (hD : 0 ≤ D) :
    let h := exp η / (exp η + 2^r - 1)
    jointCeil r ε η D 0 ≤ h ∧
      (jointCeil r ε η D 0 = h ↔ exp η * (h-D) ≤ exp ε * h) := by
  intro h
  obtain ⟨hz, -, hs⟩ := hospital_mass r η
  obtain ⟨hub, heq⟩ := compare_mass (ε := ε) r hD hz.le (fun _ => h / exp η)
    (fun _ => le_max_left _ _) hs
  refine ⟨hub, heq.trans ?_⟩
  simp only [h, max_le_iff, le_refl, true_and, div_le_div_iff₀ (pow_pos (exp_pos ε) _) (exp_pos η)]
  constructor
  · intro H
    simpa [h, mul_comm] using H 0 hr
  · intro H i _
    have hi : exp ε ≤ exp ε ^ (i+1) := by
      simpa using pow_le_pow_right₀ (one_le_exp hε) (show 1 ≤ i+1 by omega)
    linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ h from hz.le)]

private lemma patient_test (hr : 1 ≤ r) (hε : 0 ≤ ε) (η : ℝ) (hD : 0 ≤ D) :
    let p := min 1 (D + (1-D) * (exp ε / (1+exp ε)) ^ r)
    jointCeil r ε η D 0 ≤ p ∧
      (jointCeil r ε η D 0 = p ↔ exp ε ^ r * p ≤ exp η * (p-D)) := by
  let t := (exp ε / (1+exp ε)) ^ r
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := pow_le_one₀ (by positivity) (div_le_one (by positivity) |>.mpr (by linarith))
  by_cases hd : D ≤ 1
  · have hy : D + (1-D) * t ≤ 1 := by nlinarith
    have hy0 : 0 ≤ D + (1-D) * t := by nlinarith
    let y := D + (1-D) * t
    obtain ⟨hub, heq⟩ := compare_mass (η := η) r hD hy0
      (fun i => (y-D) / exp ε ^ (i+1)) (fun _ => le_max_right _ _) (patient_mass r ε D)
    dsimp only
    rw [min_eq_right hy]
    refine ⟨hub, heq.trans ?_⟩
    simp only [y, max_le_iff, le_refl, and_true, div_le_div_iff₀ (exp_pos η) (pow_pos (exp_pos ε) _)]
    constructor
    · intro H
      have h := H (r-1) (by omega)
      rw [Nat.sub_add_cancel hr] at h
      simpa only [y, t, mul_comm] using h
    · intro H i hi
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_exp hε) hi) hy0
      change y * exp ε ^ (i+1) ≤ (y-D) * exp η
      exact he.trans (by rw [mul_comm _ (exp ε ^ r), mul_comm _ (exp η)]; exact H)
  · have hy : 1 ≤ D + (1-D) * t := by nlinarith
    have hlt := (hospital_test hr hε η hD).1.trans_lt ((hospital_mass r η).2.1 hr)
    dsimp only
    rw [min_eq_left hy]
    have hn := mul_nonpos_of_nonneg_of_nonpos (exp_pos η).le (by linarith : 1-D ≤ 0)
    exact ⟨hlt.le, iff_of_false hlt.ne (by linarith [pow_pos (exp_pos ε) r])⟩

/-- The uncapped patient bound, with any number of patients and a positive guess count. -/
theorem joint_patient_formula (n : ℕ) (hr : 1 ≤ r) (ε δ : ℝ) :
    auditBound n r 2 r ε δ =
      n * δ / r + (1 - n * δ / r) * (exp ε / (1 + exp ε)) ^ r := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h : auditBound n r 2 r ε δ = auditBound r r 2 r ε (n * δ / r) := by
    unfold auditBound
    rw [mul_div_cancel_left₀ _ hr']
  have hq : guessProb ε 2 = exp ε / (1 + exp ε) := by
    unfold guessProb
    push_cast
    congr 1
    ring
  rw [h, auditBound_all hr (by norm_num), hq]

/-- Conditions for equality with each single guarantee, including the cap at one. -/
theorem joint_comparison (hr : 1 ≤ r) (hε : 0 ≤ ε) (η : ℝ) (hD : 0 ≤ D) :
    let p := min 1 (D + (1-D) * (exp ε / (1+exp ε)) ^ r)
    let h := exp η / (exp η + 2^r - 1)
    let c := jointCeil r ε η D 0
    (c = p ↔ exp ε ^ r * p ≤ exp η * (p-D)) ∧
    (c = h ↔ exp η * (h-D) ≤ exp ε * h) ∧
    (c < min p h ↔ exp η * (p-D) < exp ε ^ r * p ∧ exp ε * h < exp η * (h-D)) := by
  obtain ⟨hp, ep⟩ := patient_test hr hε η hD
  obtain ⟨hh, eh⟩ := hospital_test hr hε η hD
  refine ⟨ep, eh, ?_⟩
  rw [lt_min_iff, lt_iff_le_and_ne, lt_iff_le_and_ne (a := jointCeil r ε η D 0)
    (b := exp η / (exp η + 2^r - 1))]
  simp only [hp, hh, ne_eq, ep, eh, true_and, not_le]

theorem joint_seven :
    jointCeil 7 (log 2) (log 10) (7 * (1/100000) / 7) 0 = 160021/3284000 ∧
    (160021 : ℝ)/3284000 < 1/20 ∧
    (1 : ℝ)/20 < min (min 1 (auditBound 7 7 2 7 (log 2) (1/100000))) (10/(10 + 2^7 - 1)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · apply (jointPhi_strict _ _ _ _ _).injective
    rw [(jointCeil_spec 7 (log 2) (log 10) (by norm_num : (0 : ℝ) ≤ 7 * (1/100000) / 7) le_rfl).2]
    norm_num [jointPhi, sum_range_succ, Nat.choose, exp_log, max_def]
  · rw [auditBound_all (by norm_num) (by norm_num)]
    norm_num [guessProb, exp_log, min_def]

private lemma joint_fiber (u : ι → Bool) (S T : Finset ι) (ht : T ⊆ S) :
    ∃! g : ι → Option Bool, guessed g = S ∧ errors u g = T := by
  let g := fun i => if i ∈ S then some (toggle T u i) else none
  have hg : guessed g = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [guessed, g, hi]
  have he : errors (toggle T u) g = ∅ := by
    ext i
    by_cases hi : i ∈ S <;> simp [errors, guessed, g, hi]
  have h : errors (toggle T (toggle T u)) g = T :=
    (toggle_errors _ _ _).mpr ⟨hg.symm ▸ ht, he⟩
  rw [toggle_twice T u] at h
  refine ⟨g, ⟨hg, h⟩, ?_⟩
  rintro f ⟨hf, hf'⟩
  have hem : errors (toggle T u) f = ∅ := by
    apply ((toggle_errors T (toggle T u) f).mp ?_).2
    rw [toggle_twice T u, hf']
  funext i
  have hs := Finset.ext_iff.mp hf i
  have hi := Finset.ext_iff.mp hem i
  cases hfi : f i <;> simp [errors, guessed, hfi] at hs hi <;> simp [g, hs, hi]

private lemma sum_joint_guesses (u : ι → Bool) (r : ℕ) (F : Finset ι → Finset ι → ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then F (guessed g) (errors u g) else 0) =
      ∑ S ∈ powersetCard r (univ : Finset ι), ∑ T ∈ S.powerset, F S T := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := guessed) (t := powersetCard r univ)]
  · refine sum_congr rfl fun S hS => ?_
    have hs := (mem_powersetCard.mp hS).2
    rw [← sum_fiberwise_of_maps_to (g := errors u) (t := S.powerset)]
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨g, ⟨hg, he⟩, hu⟩ := joint_fiber u S T (mem_powerset.mp hT)
      have hc : guessCount g = r := (congrArg card hg).trans hs
      rw [sum_eq_single_of_mem g (by simp [hc, hg, he]), hg, he]
      intro f hf hne
      exact (hne (hu f ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2⟩)).elim
    · intro g hg
      rw [mem_powerset, ← (mem_filter.mp hg).2]
      exact filter_subset _ _
  · intro g hg
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hg).2⟩

private lemma joint_count_sets (i : ι) (hr : 1 ≤ r) :
    Fintype.card ι * #((powersetCard r (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose r * r := by
  have h := card_filter_powersetCard_subset {i} univ r (subset_univ _) (by simpa using hr)
  simp only [singleton_subset_iff, card_univ, card_singleton] at h
  rw [h]
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simpa only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr] using
    Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (r-1)

private lemma optimal_pattern (r : ℕ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hD : 0 ≤ D) :
    ∃ q : ℕ → ℝ, q 0 = jointCeil r ε η D 0 ∧ (∀ j, 0 ≤ q j) ∧
      (∑ j ∈ range (r+1), (r.choose j : ℝ) * q j = 1) ∧
      (∀ j k, q j ≤ exp η * q k) ∧
      ∀ j k, k ≤ j+1 → q j ≤ exp ε * q k + if j = 0 ∧ k ≠ 0 then D else 0 := by
  let x := jointCeil r ε η D 0
  obtain ⟨⟨hx, -⟩, he⟩ := jointCeil_spec r ε η hD le_rfl
  let q (i : ℕ) := if i = 0 then x else max (x / exp η) ((x-D) / exp ε ^ i)
  have hr : x / exp η ≤ x := div_le_self hx (one_le_exp hη)
  have hl : ∀ i, x / exp η ≤ q i := by
    intro i
    unfold q
    split_ifs
    · exact hr
    · exact le_max_left _ _
  have h0 : ∀ i, 0 ≤ q i := fun i => (div_nonneg hx (exp_pos _).le).trans (hl i)
  have hp : ∀ i, x-D ≤ q i * exp ε ^ i := by
    intro i
    by_cases hi : i = 0
    · simpa [q, hi] using hD
    · rw [← div_le_iff₀ (by positivity)]
      simp only [q, hi, ite_false, le_max_iff, le_refl, or_true]
  have hu : ∀ i, q i ≤ x := by
    intro i
    unfold q
    split_ifs
    · exact le_rfl
    · refine max_le hr ((div_le_iff₀ (by positivity)).mpr ?_)
      exact (sub_le_self _ hD).trans (le_mul_of_one_le_right hx (one_le_pow₀ (one_le_exp hε)))
  refine ⟨q, by simp [q, x], h0, ?_, ?_, ?_⟩
  · rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]
    simpa [q, x, jointPhi, max_eq_right (div_nonneg hx (exp_pos η).le)] using he
  · intro j k
    rw [mul_comm]
    exact (hu j).trans ((div_le_iff₀ (exp_pos η)).mp (hl k))
  · intro j k hk
    have h1 : x-D ≤ exp ε * q k * exp ε ^ j := by
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_exp hε) hk) (h0 k)
      rw [pow_succ] at ht
      exact (hp k).trans (ht.trans_eq (by ring))
    have h2 := le_mul_of_one_le_left (h0 k) (one_le_exp hε)
    by_cases hj : j = 0
    · subst j
      rw [pow_zero, mul_one] at h1
      by_cases hk0 : k = 0
      · subst k
        simpa using h2
      · rw [ite_eq_left ⟨rfl, hk0⟩, show q 0 = x by simp [q]]
        linarith
    · rw [ite_eq_right (by simp [hj]), add_zero, show q j = _ from
        (ite_eq_right hj : q j = max (x / exp η) ((x-D) / exp ε ^ j))]
      exact max_le ((hl k).trans h2) ((div_le_iff₀ (by positivity)).mpr h1)

private lemma updated_errors (u : ι → Bool) (i : ι) (a : Bool) (g : ι → Option Bool) :
    #(errors (Function.update u i a) g) ≤ #(errors u g) + 1 ∧
      (errors u g = ∅ → errors (Function.update u i a) g ≠ ∅ → i ∈ guessed g) := by
  have h : errors (Function.update u i a) g ⊆ insert i (errors u g) := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    · exact mem_insert.mpr (.inr (by simpa [errors, Function.update_of_ne hji] using hj))
  refine ⟨(card_le_card h).trans (card_insert_le _ _), ?_⟩
  intro he hu
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hu
  have hji : j = i := by simpa [he] using h hj
  exact hji ▸ (mem_filter.mp hj).1

private lemma joint_excess (hr : 1 ≤ r) (hrn : r ≤ Fintype.card ι)
    (u : ι → Bool) (i : ι) (δ : ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then
      if i ∈ guessed g ∧ errors u g = ∅ then
        (Fintype.card ι * δ / r) / (Fintype.card ι).choose r else 0 else 0) = δ := by
  let v := (Fintype.card ι * δ / r) / (Fintype.card ι).choose r
  rw [sum_joint_guesses u r (fun S T => if i ∈ S ∧ T = ∅ then v else 0)]
  have ht : ∀ S : Finset ι, ∑ T ∈ S.powerset, (if i ∈ S ∧ T = ∅ then v else 0) =
      if i ∈ S then v else 0 := by
    intro S
    by_cases h : i ∈ S <;> simp [h]
  simp only [ht]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hN : (0 : ℝ) < (Fintype.card ι).choose r := by exact_mod_cast Nat.choose_pos hrn
  have hc : (Fintype.card ι : ℝ) * #((powersetCard r (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose r * (r : ℝ) := by exact_mod_cast joint_count_sets i hr
  unfold v
  field_simp
  linarith [congrArg (fun x : ℝ => x * δ) hc]

private lemma joint_average (hrn : r ≤ Fintype.card ι) (u : ι → Bool) (q : ℕ → ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then
      q #(errors u g) / (Fintype.card ι).choose r else 0) =
        ∑ j ∈ range (r+1), (r.choose j : ℝ) * q j := by
  let N := ((Fintype.card ι).choose r : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hrn
  rw [sum_joint_guesses u r (fun _ T => q #T / N)]
  have h : ∀ S ∈ powersetCard r (univ : Finset ι), ∑ T ∈ S.powerset, q #T / N =
      (∑ j ∈ range (r+1), (r.choose j : ℝ) * q j) / N := by
    intro S hS
    rw [← sum_div, sum_powerset, (mem_powersetCard.mp hS).2]
    simp only [sum_powersetCard, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hN.ne'

private lemma joint_weights (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hr : 1 ≤ r) (hrn : r ≤ Fintype.card ι) :
    ∃ w : (ι → Bool) → (ι → Option Bool) → ℝ,
      (∀ u g, 0 ≤ w u g) ∧ (∀ u, ∑ g, w u g = 1) ∧
      (∀ u i a (T : Finset (ι → Option Bool)),
        ∑ g ∈ T, w u g ≤ exp ε * ∑ g ∈ T, w (Function.update u i a) g + δ) ∧
      (∀ u v g, w u g ≤ exp η * w v g) ∧
      (∀ u g, guessCount g ≠ r → w u g = 0) ∧
      ∀ u, ∑ g, (if r ≤ correctGuesses u g then w u g else 0) =
        jointCeil r ε η (Fintype.card ι * δ / r) 0 := by
  let N := ((Fintype.card ι).choose r : ℝ)
  let d := Fintype.card ι * δ / r
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hrn
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨q, hq, h0, h1, hh, hp⟩ := optimal_pattern r hε hη hd
  let w := fun (u : ι → Bool) (g : ι → Option Bool) =>
    if guessCount g = r then q #(errors u g) / N else 0
  refine ⟨w, ?_, fun u => (joint_average hrn u q).trans h1, ?_, ?_,
    fun u g hg => by simp [w, hg], ?_⟩
  · intro u g
    unfold w
    split_ifs
    · exact div_nonneg (h0 _) hN.le
    · exact le_rfl
  · intro u i a T
    let v := Function.update u i a
    let z := fun (g : ι → Option Bool) => if guessCount g = r then
      if i ∈ guessed g ∧ errors u g = ∅ then d / N else 0 else 0
    have hz : ∀ g, 0 ≤ z g := by
      intro g
      unfold z
      split_ifs <;> positivity
    have hpt : ∀ g, w u g ≤ exp ε * w v g + z g := by
      intro g
      by_cases hg : guessCount g = r
      swap
      · simp [w, z, hg]
      obtain ⟨hstep, hmem⟩ := updated_errors u i a g
      have ht := div_le_div_of_nonneg_right (hp _ _ hstep) hN.le
      rw [add_div, mul_div_assoc] at ht
      simp only [w, hg, ite_true, z, v]
      refine ht.trans (add_le_add le_rfl ?_)
      split_ifs with h h'
      · exact le_rfl
      · exact (h' ⟨hmem (card_eq_zero.mp h.1) (fun e => h.2 (card_eq_zero.mpr e)),
          card_eq_zero.mp h.1⟩).elim
      · exact (zero_div _).le.trans (div_nonneg hd hN.le)
      · exact (zero_div _).le
    calc
      _ ≤ ∑ g ∈ T, (exp ε * w v g + z g) := sum_le_sum fun g _ => hpt g
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add le_rfl ((sum_le_univ_sum_of_nonneg hz).trans_eq
          (joint_excess hr hrn u i δ))
  · intro u v g
    by_cases hg : guessCount g = r
    · simp only [w, hg, ite_true, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hh _ _) hN.le
    · simp [w, hg]
  · intro u
    let f := fun j => if j = 0 then q j else 0
    refine Eq.trans ?_ ((joint_average hrn u f).trans ?_)
    · refine sum_congr rfl fun g _ => ?_
      have := error_count u g
      by_cases hg : guessCount g = r
      · have he : r ≤ correctGuesses u g ↔ #(errors u g) = 0 := by omega
        simp [w, f, N, hg, he, ite_div]
      · simp [w, hg]
    · simp [f, hq, d]

private lemma joint_dirac {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- A discrete release attains the bound with exactly `r` guesses almost surely. -/
theorem joint_audit_attained (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hr : 1 ≤ r) (hrn : r ≤ Fintype.card ι) :
    letI : MeasurableSpace (ι → Option Bool) := ⊤
    ∃ M : (ι → Bool) → Measure (ι → Option Bool), (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP ε δ M ∧ HospitalSecretDP η M ∧ (∀ u, ∀ᵐ g ∂(M u), guessCount g = r) ∧
      auditPower M id r = jointCeil r ε η (Fintype.card ι * δ / r) 0 := by
  classical
  let _ : MeasurableSpace (ι → Option Bool) := ⊤
  have : DiscreteMeasurableSpace (ι → Option Bool) := ⟨fun _ => trivial⟩
  obtain ⟨w, h0, h1, hp, hh, hs, hx⟩ := joint_weights hε hη hδ hr hrn
  let M : (ι → Bool) → Measure (ι → Option Bool) := fun u =>
    ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g
  have hM : ∀ u S, (M u).real S = ∑ g, if g ∈ S then w u g else 0 :=
    fun u S => joint_dirac (h0 u) S
  have hprob : ∀ u, IsProbabilityMeasure (M u) := by
    intro u
    constructor
    unfold M
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 u g, h1, ENNReal.ofReal_one]
  refine ⟨M, hprob, ?_, ?_, ?_, ?_⟩
  · intro u i a S _
    rw [hM, hM]
    simpa only [sum_filter] using hp u i a (univ.filter (· ∈ S))
  · intro u v S _
    rw [hM, hM, ← sum_filter, ← sum_filter, mul_sum]
    exact sum_le_sum fun g _ => hh u v g
  · intro u
    have := hprob u
    rw [ae_iff, ← measureReal_eq_zero_iff, hM]
    refine sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · exact hs u g hg
    · rfl
  · have hN : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h : ∀ u, (M u).real {g | r ≤ correctGuesses u (id g)} =
        jointCeil r ε η (Fintype.card ι * δ / r) 0 := by
      intro u
      rw [hM, ← hx u]
      exact sum_congr rfl fun g _ => by simp
    unfold auditPower
    simp only [h, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- The bound for a hospital slack `b`. All patients are audited and the threshold
is their number. Attainment under this guarantee is not proved. The same formula
fails as an upper bound when fewer patients are guessed: see
`MonotoneObstruction.partial_exceeds_root` in `MonotoneLawObstruction.lean`. -/
theorem joint_approx_upper (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hp : SecretDP ε δ M)
    (hh : ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S + b)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hn : 1 ≤ Fintype.card ι) :
    auditPower M G (Fintype.card ι) ≤ jointCeil (Fintype.card ι) ε η δ b := by
  have hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ Fintype.card ι :=
    fun _ => Filter.Eventually.of_forall fun _ => (card_filter_le _ _).trans_eq card_univ
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card ι ≠ 0 by omega)
  have ht := joint_audit_upper_aux hε hδ hb M hp hh G hG hr hn le_rfl (.inr rfl)
  rwa [mul_div_cancel_left₀ δ hn'] at ht

/-- The expression for a cut after `k` errors, with `0 ≤ k ≤ r`. -/
def cutValue (r : ℕ) (ε η D : ℝ) (k : ℕ) : ℝ :=
  let A := ∑ i ∈ range k, (r.choose (i+1) : ℝ) / exp ε ^ (i+1)
  let B := ∑ i ∈ Ico k r, (r.choose (i+1) : ℝ)
  (1 + D*A) / (1 + A + B / exp η)

theorem joint_minimum (r : ℕ) (hε : 0 ≤ ε) (η : ℝ) (hD : 0 ≤ D) :
    IsLeast (cutValue r ε η D '' Set.Iic r) (jointCeil r ε η D 0) := by
  let x := jointCeil r ε η D 0
  let z := x / exp η
  obtain ⟨⟨hx, -⟩, he⟩ := jointCeil_spec r ε η hD le_rfl
  have hz : 0 ≤ z := div_nonneg hx (exp_pos _).le
  let p (i : ℕ) := (x-D) / exp ε ^ (i+1)
  let w (i : ℕ) := (r.choose (i+1) : ℝ)
  let A (k : ℕ) := ∑ i ∈ range k, w i / exp ε ^ (i+1)
  let B (k : ℕ) := ∑ i ∈ Ico k r, w i
  have hpos : ∀ k, 0 < 1 + A k + B k / exp η := by
    intro k
    unfold A B w
    positivity
  have hm : ∀ k ≤ r, x + ((∑ i ∈ range k, w i * max z (p i)) +
      ∑ i ∈ Ico k r, w i * max z (p i)) = 1 := by
    intro k hk
    rw [sum_range_add_sum_Ico _ hk]
    unfold jointPhi at he
    rw [sub_zero, max_eq_right hz] at he
    exact he
  have hs : ∀ k, x + ((∑ i ∈ range k, w i * p i) + ∑ i ∈ Ico k r, w i * z) =
      x * (1 + A k + B k / exp η) - D * A k := by
    intro k
    have e : ∑ i ∈ range k, w i * p i = (x-D) * A k := by
      unfold A p
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e, ← sum_mul]
    unfold B z
    ring
  constructor
  · obtain ⟨k, hk, hl, hu⟩ := joint_cut r hε (x-D) hz
    refine ⟨k, hk, ?_⟩
    have heq := hm k hk
    rw [sum_congr rfl (show ∀ i ∈ range k, w i * max z (p i) = w i * p i from
        fun i hi => by rw [max_eq_right (hl i (mem_range.mp hi))]),
      sum_congr rfl (show ∀ i ∈ Ico k r, w i * max z (p i) = w i * z from
        fun i hi => by rw [max_eq_left (hu i hi)]), hs] at heq
    change (1 + D*A k) / (1 + A k + B k / exp η) = x
    rw [div_eq_iff (hpos k).ne']
    linarith
  · rintro _ ⟨k, hk, rfl⟩
    change x ≤ (1 + D*A k) / (1 + A k + B k / exp η)
    rw [le_div_iff₀ (hpos k)]
    have h : x + ((∑ i ∈ range k, w i * p i) + ∑ i ∈ Ico k r, w i * z) ≤ 1 := by
      refine le_trans ?_ (hm k hk).le
      exact add_le_add le_rfl (add_le_add
        (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
        (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))
    rw [hs] at h
    linarith

end

end DPLean.JointAudit
