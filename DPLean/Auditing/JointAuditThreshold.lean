import DPLean.Auditing.JointPatientHospitalAudit

/-!
# A threshold on correct guesses under patient and hospital privacy

The largest passing probability under both guarantees is `jointThresholdValue`.
Write `n = card ι`, `E = exp ε`, `H = exp η` and `D = nδ/r`.

## Audit choices

| Choice | Meaning |
| :--- | :--- |
| Sampling | One hospital has `n` patients. Each patient has one independent uniform bit. |
| Patient adjacency | `SecretDP ε δ M` compares vectors after replacement of one bit. |
| Hospital adjacency | `HospitalSecretDP η M` is pure for any replacement of the vector. |
| Observer | Only the release is observed. Every guess vector has a measurable preimage. Each patient gets a bit guess or an abstention. |
| Threshold | Fix `r,t` in advance. For each input at most `r` guesses are made almost surely. Passing requires at least `r-t` correct guesses, even with fewer than `r` guesses. With exactly `r` guesses this allows at most `t` errors. |
| Construction | Choose a uniform subset of size `r`. Flip the bits of a random error set on that subset. Release the resulting guesses with abstentions elsewhere. |

## Results

* For natural `r,t`, real `ε,D` and `η ≥ 0`, `threshold_isGreatest` gives the
  maximum of `thresholdScore` over `1/(2^r H) ≤ a ≤ 1/2^r`, `a ≤ c ≤ H a`.
  There are `C(r,i)` patterns with `i` errors on a fixed set of guesses.
  Put `b = E c + D/C(r-1,t)`. The score is the lesser of
  `thresholdF`, the sum of `min(H a, E^(t-i) b)` for `i ≤ t`, and one minus
  `thresholdG`, the sum of `max(a, c/E^(i-t-1))` for `t < i ≤ r`, with these weights.
* Let `0 ≤ t < r ≤ n` and `ε,η,δ ≥ 0`. For probability laws on any measurable
  space with both guarantees and the auditor above, `joint_threshold_upper`
  bounds `auditPower M G (r-t)` by the score of some admissible pair and by
  `jointThresholdValue r t ε η D`. Under the same parameter conditions,
  `joint_threshold_realize` achieves at least the score of each admissible
  pair. It needs only membership in the domain for the condition on `η`.
  `joint_threshold_attained` gives the maximum over `thresholdPowers`, the
  powers of discrete releases with the identity auditor, both guarantees
  and exactly `r` guesses almost surely for every input.
* `threshold_four` gives the joint value `1609/2850` for `n = r = 4`, `t = 1`,
  `E = 2`, `H = 5`, `δ = 1/50`. It is below the capped patient bound
  `137/225` and the hospital value `25/36`. The latter uses `E = H`.
  For every real `η` and `δ ≥ 0`, `hospital_implies_patient` gives the patient
  inequality with `ε = η` from the pure hospital guarantee. The patient
  guarantee is then redundant, so `25/36` is the exact value for the hospital
  guarantee alone, for any `δ ≥ 0`.
* For `r ≥ 1` and `ε,η,D ≥ 0`, `joint_threshold_zero` gives `jointCeil r ε η D 0`
  at `t = 0`. For `0 ≤ t < r` and `η,D ≥ 0`, `joint_threshold_mono` proves
  monotonicity in `ε ≥ 0`.

## Proof

Padding preserves correct guesses. For each fixed guess vector, flipping a
specified subset of guessed bits pairs inputs having those errors with inputs
having no errors. The least probability of each guess vector over all inputs
gives a common lower bound `a` after averaging. Hospital privacy gives `H a`.
The patient constraint follows from `auditLaw_mem_auditRegion`.

`threshold_weighted` compares weighted sums. Moving patient excess toward
the threshold uses the binomial inequality
`C(r,i) C(r-1,j+1) ≤ C(r,i+1) C(r-1,j)` for `i ≤ j`.
Reflecting the indices gives the bound on the failing side.
Only the edge at `t` can cost patient slack in the constructed pattern law.
For total mass below one, raise the floor on every pattern by continuity.
For mass above one, lower the cap by continuity. Both operations preserve
the edge bounds. The former preserves or increases passing mass. The latter
preserves or decreases failing mass.

## Interpretation and limits (not in Lean)

The bit can select a whole bundle of patient records when the guarantees
hold for that adjacency. No training procedure or independent proof of
hospital privacy is supplied here. A rejection concerns the pair of guarantees.
It concerns `ε` alone only if `η` is proved independently for the same release
and background data. Deriving `η` by patient group privacy gives no such evidence.
A randomized auditor uses coins independent of the mechanism and the secrets.
These coins form part of the observed release with both guarantees.
The results do not cover hospital slack or a threshold selected after observation.

Numerical, not in Lean. In the following pure example the joint test helps
appreciably only near the boundary where hospital privacy alone rejects.
At five percent with `δ = 0`, `n = r = 10` and `t = 1`, the patient test alone gives
`0.430` as the smallest unrejected `ε`. The hospital boundary is about `1.58`.
For `η` above that boundary by `0.1, 0.5, 1, 2`, the corresponding joint
values of the smallest unrejected `ε` are `0.715, 0.480, 0.446, 0.430`.

## Prior work (not in Lean)

PARTLY KNOWN. The patient constraint is related to the one run audit in
arXiv 2305.08846 and the bounded guess inequalities of arXiv 2410.22235v1,
Theorem 9. For one guarantee, arXiv 2509.08704v1, Theorem 3, bounds the
probability of at most a fixed number of errors among the released guesses.
The graph distance argument in arXiv 1109.6761, Theorem 4.1,
is a precedent for pure privacy and guessing the whole secret.
NOT FOUND. In the search of 30 December 2026 we did not find the joint value
with a threshold under both guarantees. This is a small exact answer.
-/

open MeasureTheory Finset Real DPLean.JointAudit
open scoped ENNReal

namespace DPLean.JointThreshold

noncomputable section

variable {r t : ℕ} {ε η D δ : ℝ}

/-- Mass on the passing side of the threshold. -/
def thresholdF (r t : ℕ) (ε η a b : ℝ) : ℝ :=
  ∑ i ∈ range (t+1), (r.choose i : ℝ) * min (exp η * a) (exp ε ^ (t-i) * b)

/-- Mass on the failing side of the threshold. -/
def thresholdG (r t : ℕ) (ε a c : ℝ) : ℝ :=
  ∑ i ∈ Ico (t+1) (r+1), (r.choose i : ℝ) * max a (c / exp ε ^ (i-(t+1)))

/-- The common lower bound and the value at the start of the failing side. -/
def thresholdDomain (r : ℕ) (η : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 / (2^r * exp η) ≤ p.1 ∧ p.1 ≤ 1 / 2^r ∧ p.1 ≤ p.2 ∧ p.2 ≤ exp η * p.1}

/-- The lesser of the passing mass and the complement of the failing mass. -/
def thresholdScore (r t : ℕ) (ε η D : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (thresholdF r t ε η p.1 (exp ε * p.2 + D / (r-1).choose t))
    (1 - thresholdG r t ε p.1 p.2)

/-- The supremum of the two parameter objective, with patient budget `D = nδ/r`. -/
def jointThresholdValue (r t : ℕ) (ε η D : ℝ) : ℝ :=
  sSup (thresholdScore r t ε η D '' thresholdDomain r η)

theorem threshold_isGreatest (r t : ℕ) (ε : ℝ) (hη : 0 ≤ η) (D : ℝ) :
    IsGreatest (thresholdScore r t ε η D '' thresholdDomain r η)
      (jointThresholdValue r t ε η D) := by
  have hn : (thresholdDomain r η).Nonempty := by
    refine ⟨(1 / 2^r, 1 / 2^r), ?_, le_rfl, le_rfl, ?_⟩
    · exact one_div_le_one_div_of_le (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_exp hη))
    · exact le_mul_of_one_le_left (by positivity) (one_le_exp hη)
  have hc : IsCompact (thresholdDomain r η) := by
    apply (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ)))
      (b := ((1 : ℝ) / 2^r, exp η * (1 / 2^r)))).of_isClosed_subset
    · unfold thresholdDomain
      simp only [Set.ofPred_and]
      repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
    · rintro p ⟨hl, hu, hs, he⟩
      have h : 0 ≤ p.1 := (by positivity : (0 : ℝ) ≤ 1 / (2^r * exp η)).trans hl
      exact ⟨⟨h, h.trans hs⟩, hu, he.trans (mul_le_mul_of_nonneg_left hu (exp_pos _).le)⟩
  have hf : Continuous (thresholdScore r t ε η D) := by
    unfold thresholdScore thresholdF thresholdG
    fun_prop
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have h : IsGreatest (thresholdScore r t ε η D '' thresholdDomain r η)
      (thresholdScore r t ε η D p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hm hq
  rwa [jointThresholdValue, h.csSup_eq]

private lemma threshold_cross {i j : ℕ} (hij : i ≤ j) :
    r.choose i * (r-1).choose (j+1) ≤ r.choose (i+1) * (r-1).choose j := by
  apply le_of_mul_le_mul_right _ (Nat.succ_pos i)
  calc
    _ ≤ r.choose i * (r-1).choose (j+1) * (j+1) := Nat.mul_le_mul_left _ (by omega)
    _ = r.choose i * (r-1).choose j * (r-1-j) := by
      rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc]
    _ ≤ r.choose i * (r-1).choose j * (r-i) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_right_comm _ _ (i+1), Nat.choose_succ_right_eq, mul_right_comm]

/-- The coefficient of accumulated excess `B j` is `A j / e j`.
The weight comparison makes this coefficient nondecreasing. -/
private lemma threshold_weighted (ht : t < r) (L : ℝ) (hL : 0 ≤ L) (w d v : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hratio : ∀ i j, i ≤ j → j < t →
      w i * (r-1).choose (j+1) ≤ w (i+1) * (r-1).choose j)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i < t, d i ≤ L * d (i+1) + v i)
    (hend : d t + (∑ i ∈ range t, ((r-1).choose i : ℝ) * v i) / (r-1).choose t ≤ 0) :
    ∑ i ∈ range (t+1), w i * d i ≤ 0 := by
  let e (i : ℕ) := ((r-1).choose i : ℝ)
  let A (j : ℕ) := ∑ i ∈ range (j+1), w i * L^(j-i)
  let B (j : ℕ) := ∑ i ∈ range j, e i * v i
  have ep : ∀ j ≤ t, 0 < e j := fun j hj => by
    unfold e
    exact_mod_cast Nat.choose_pos (show j ≤ r-1 by omega)
  have ap : ∀ j, 0 ≤ A j := fun j => sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg hL _)
  have step : ∀ j, A (j+1) = A j * L + w (j+1) := by
    intro j
    unfold A
    rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, sum_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show j+1-i = j-i+1 by omega, pow_succ, mul_assoc]
  have ratio : ∀ j < t, A j / e j ≤ A (j+1) / e (j+1) := by
    intro j hj
    rw [div_le_div_iff₀ (ep j hj.le) (ep _ hj)]
    unfold A
    rw [sum_range_succ' _ (j+1), sum_mul, add_mul, sum_mul]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_)
      (mul_nonneg (mul_nonneg (hw _) (pow_nonneg hL _)) (ep _ hj.le).le)
    rw [Nat.succ_sub_succ_eq_sub, mul_right_comm, mul_right_comm (w (i+1))]
    exact mul_le_mul_of_nonneg_right (hratio i j (Nat.le_of_lt_succ (mem_range.mp hi)) hj)
      (pow_nonneg hL _)
  have bound : ∀ j ≤ t, ∑ i ∈ range (j+1), w i * d i ≤ A j * d j + A j / e j * B j := by
    intro j hj
    induction j with
    | zero => simp [A, B]
    | succ j ih =>
      have hm := mul_le_mul_of_nonneg_right (ratio j hj)
        (show 0 ≤ B j from sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hv _))
      have ha := mul_le_mul_of_nonneg_left (hd j hj) (ap j)
      have hb : A j * v j ≤ A (j+1) / e (j+1) * (e j * v j) := by
        have hh := mul_le_mul_of_nonneg_right (ratio j hj)
          (mul_nonneg (ep j (by omega)).le (hv j))
        rwa [← mul_assoc, div_mul_cancel₀ _ (ep j (by omega)).ne'] at hh
      rw [sum_range_succ, show B (j+1) = B j + e j * v j from sum_range_succ _ _,
        mul_add, step j]
      rw [step j] at hm hb
      linarith only [ih (by omega), hm, ha, hb]
  refine (bound t le_rfl).trans ?_
  have hs : d t + B t / e t ≤ 0 := hend
  convert mul_nonpos_of_nonneg_of_nonpos (ap t) hs using 1
  ring

private lemma threshold_mask (ht : t < r) (L : ℝ) (hL : 0 ≤ L) (d v f : ℕ → ℝ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i < t, P i → P (i+1))
    (hf : ∀ i ≤ t, f i ≤ if P i then d i else 0)
    (hv : ∀ i, 0 ≤ v i) (hd : ∀ i < t, d i ≤ L * d (i+1) + v i)
    (hend : d t + (∑ i ∈ range t, ((r-1).choose i : ℝ) * v i) / (r-1).choose t ≤ 0) :
    ∑ i ∈ range (t+1), (r.choose i : ℝ) * f i ≤ 0 := by
  let w := fun i => if P i then (r.choose i : ℝ) else 0
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w; split <;> positivity
  refine le_trans ?_ (threshold_weighted ht L hL w d v hw ?_ hv hd hend)
  · refine sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (hf i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (Nat.cast_nonneg (α := ℝ) (r.choose i))
    simpa [w, mul_ite, ite_mul] using h
  · intro i j hi hj
    by_cases h : P i
    · simp only [w, h, hP i (by omega) h, ite_true]
      exact_mod_cast threshold_cross (r := r) hi
    · rw [show w i = 0 by simp [w, h], zero_mul]
      exact mul_nonneg (hw _) (Nat.cast_nonneg _)

private lemma threshold_front (ht : t < r) (hε : 0 ≤ ε) (q u : ℕ → ℝ) (a b : ℝ)
    (hb : 0 ≤ b) (hh : ∀ i ≤ r, q i ≤ exp η * a)
    (hu : ∀ i, 0 ≤ u i) (hs : ∀ i, q i - exp ε * q (i+1) ≤ u i)
    (he : q t + (∑ i ∈ range t, ((r-1).choose i : ℝ) * u i) / (r-1).choose t ≤ b) :
    ∑ i ∈ range (t+1), (r.choose i : ℝ) * q i ≤ thresholdF r t ε η a b := by
  let z (i : ℕ) := exp ε ^ (t-i) * b
  have hz : ∀ i < t, z i = exp ε * z (i+1) := by
    intro i hi
    unfold z
    rw [show t-i = t-(i+1)+1 by omega, pow_succ', mul_assoc]
  unfold thresholdF
  rw [← sub_nonpos, ← sum_sub_distrib]
  simp only [← mul_sub]
  refine threshold_mask ht _ (exp_pos ε).le (fun i => q i - z i) u
    (fun i => q i - min (exp η * a) (z i)) (fun i => z i ≤ exp η * a) ?_ ?_ hu ?_ ?_
  · intro i hi h
    exact (le_mul_of_one_le_left (show 0 ≤ z (i+1) by unfold z; positivity)
      (one_le_exp hε)).trans ((hz i hi).symm.le.trans h)
  · intro i hi
    split_ifs with h
    · rw [min_eq_right h]
    · rw [min_eq_left (le_of_not_ge h)]
      exact sub_nonpos.mpr (hh i (by omega))
  · intro i hi
    rw [hz i hi]
    linarith only [hs i]
  · rw [show z t = b by simp [z]]
    linarith only [he]

private lemma threshold_total (r : ℕ) (a : ℝ) :
    ∑ j ∈ range (r+1), (r.choose j : ℝ) * a = 2^r * a := by
  rw [← sum_mul]
  congr 1
  exact_mod_cast Nat.sum_range_choose r

private lemma threshold_reflect (ht : t < r) (f : ℕ → ℝ) :
    ∑ i ∈ Ico (t+1) (r+1), f i = ∑ i ∈ range (r-1-t+1), f (r-i) := by
  rw [← Nat.Ico_zero_eq_range, sum_Ico_reflect _ 0 (show r-1-t+1 ≤ r+1 by omega),
    Nat.sub_zero, show r+1-(r-1-t+1) = t+1 by omega]

private lemma threshold_back (ht : t < r) (hε : 0 ≤ ε) (q u : ℕ → ℝ) (a y : ℝ)
    (ha : 0 ≤ a) (hl : ∀ i ≤ r, a ≤ q i)
    (hu : ∀ i, 0 ≤ u i) (hs : ∀ i, q i - exp ε * q (i+1) ≤ u i)
    (he : y + (∑ i ∈ Ico (t+1) r, ((r-1).choose i : ℝ) * u i) /
      (exp ε * (r-1).choose t) ≤ q (t+1)) :
    thresholdG r t ε a (max a y) ≤ ∑ i ∈ Ico (t+1) (r+1), (r.choose i : ℝ) * q i := by
  unfold thresholdG
  by_cases h : y ≤ a
  · rw [max_eq_left h]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (max_le le_rfl (div_le_self ha (one_le_pow₀ (one_le_exp hε)))).trans
      (hl _ (Nat.le_of_lt_succ (mem_Ico.mp hi).2))
  rw [max_eq_right (le_of_not_ge h), ← sub_nonpos, ← sum_sub_distrib, threshold_reflect ht]
  let m := r-1-t
  have hm : m < r := by unfold m; omega
  let z (i : ℕ) := y / exp ε ^ (m-i)
  let v (i : ℕ) := u (r-1-i) / exp ε
  have hz : ∀ i < m, z i = (exp ε)⁻¹ * z (i+1) := by
    intro i hi
    unfold z
    rw [show m-i = m-(i+1)+1 by omega, pow_succ]
    field_simp
  have hy := ha.trans (le_of_not_ge h)
  have hc : ∑ i ∈ range m, ((r-1).choose i : ℝ) * v i =
      (∑ i ∈ Ico (t+1) r, ((r-1).choose i : ℝ) * u i) / exp ε := by
    have e := sum_Ico_reflect (fun i => ((r-1).choose i : ℝ) * u i) 0
      (show m ≤ r-1+1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_zero,
      show r-m = t+1 by unfold m; omega, Nat.Ico_zero_eq_range] at e
    rw [← e, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.choose_symm (show i ≤ r-1 by omega), mul_div_assoc]
  refine le_trans (le_of_eq ?_) (threshold_mask hm _ (inv_nonneg.mpr (exp_pos ε).le)
    (fun i => z i - q (r-i)) v (fun i => max a (z i) - q (r-i))
    (fun i => a ≤ z i) ?_ ?_ (fun i => div_nonneg (hu _) (exp_pos _).le) ?_ ?_)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.choose_symm (show i ≤ r by omega), ← mul_sub,
      show r-i-(t+1) = m-i by unfold m; omega]
  · intro i hi hi'
    refine hi'.trans ?_
    unfold z
    exact div_le_div_of_nonneg_left hy (by positivity)
      (pow_le_pow_right₀ (one_le_exp hε) (by omega))
  · intro i hi
    split_ifs with h'
    · rw [max_eq_right h']
    · rw [max_eq_left (le_of_not_ge h')]
      exact sub_nonpos.mpr (hl _ (Nat.sub_le _ _))
  · intro i hi
    have eq : r-1-i+1 = r-i := by omega
    have hu' := hs (r-1-i)
    rw [eq] at hu'
    rw [hz i hi, show r-(i+1) = r-1-i by omega]
    unfold v
    field_simp
    linarith only [hu']
  · rw [show z m = y by simp [z], show r-m = t+1 by unfold m; omega, hc,
      show (r-1).choose m = (r-1).choose t from Nat.choose_symm (by omega : t ≤ r-1),
      div_div]
    linarith only [he]

private lemma threshold_reduce (ht : t < r) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (q : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hN : ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1)
    (hH : ∀ i ≤ r, a ≤ q i ∧ q i ≤ exp η * a)
    (hP : ∑ j ∈ range r, ((r-1).choose j : ℝ) * max 0 (q j - exp ε * q (j+1)) ≤ D) :
    ∃ c, (a,c) ∈ thresholdDomain r η ∧
      ∑ i ∈ range (t+1), (r.choose i : ℝ) * q i ≤ thresholdScore r t ε η D (a,c) := by
  let u (i : ℕ) := max 0 (q i - exp ε * q (i+1))
  let e (i : ℕ) := ((r-1).choose i : ℝ)
  let R := ∑ i ∈ Ico (t+1) r, e i * u i
  let B := ∑ i ∈ range t, e i * u i
  let y := q (t+1) - R / (exp ε * e t)
  let c := max a y
  have hu : ∀ i, 0 ≤ u i := fun i => le_max_left _ _
  have hs : ∀ i, q i - exp ε * q (i+1) ≤ u i := fun i => le_max_right _ _
  have hp : 0 < e t := by unfold e; exact_mod_cast Nat.choose_pos (by omega : t ≤ r-1)
  have hR : 0 ≤ R := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hu _)
  have hca : a ≤ c := le_max_left _ _
  have hq : c ≤ q (t+1) := max_le (hH _ ht).1 (sub_le_self _ (by positivity))
  have hl : 2^r * a ≤ 1 := by
    rw [← threshold_total, ← hN]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hH i (Nat.le_of_lt_succ (mem_range.mp hi))).1 (Nat.cast_nonneg _)
  have hh : 1 ≤ 2^r * (exp η * a) := by
    rw [← threshold_total, ← hN]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hH i (Nat.le_of_lt_succ (mem_range.mp hi))).2 (Nat.cast_nonneg _)
  refine ⟨c, ⟨?_, ?_, hca, hq.trans (hH _ ht).2⟩, le_min ?_ ?_⟩
  · change 1 / (2^r * exp η) ≤ a
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh]
  · change a ≤ 1 / 2^r
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hl
  · have hc := ha.trans hca
    have hsum : B + e t * u t + R ≤ D := by
      rw [← sum_range_add_sum_Ico _ ht, sum_range_succ] at hP
      exact hP
    have hcy : exp ε * q (t+1) ≤ exp ε * c + R / e t := by
      have hc' := mul_le_mul_of_nonneg_left (show y ≤ c from le_max_right _ _) (exp_pos ε).le
      unfold y at hc'
      rw [mul_sub, show exp ε * (R / (exp ε * e t)) = R / e t by field_simp] at hc'
      linarith only [hc']
    apply threshold_front ht hε q u a (exp ε * c + D / e t) (by positivity)
      (fun i hi => (hH i hi).2) hu hs
    change q t + B / e t ≤ _
    have hdiv : B / e t + u t + R / e t ≤ D / e t := by
      field_simp
      linarith only [hsum]
    linarith only [hs t, hcy, hdiv]
  · have hg := threshold_back ht hε q u a y ha (fun i hi => (hH i hi).1) hu hs
      (sub_add_cancel (q (t+1)) (R / (exp ε * e t))).le
    rw [← sum_range_add_sum_Ico _ (show t+1 ≤ r+1 by omega)] at hN
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hg).trans_eq hN)

private lemma threshold_four_upper (a c : ℝ) :
    thresholdScore 4 1 (log 2) (log 5) (1/50) (a,c) ≤ 1609/2850 := by
  let x := thresholdScore 4 1 (log 2) (log 5) (1/50) (a,c)
  have hf : x ≤ thresholdF 4 1 (log 2) (log 5) a
      (exp (log 2) * c + (1/50) / Nat.choose (4-1) 1) := min_le_left _ _
  have hg : x ≤ 1 - thresholdG 4 1 (log 2) a c := min_le_right _ _
  norm_num [thresholdF, thresholdG, sum_Ico_eq_sum_range, sum_range_succ, Nat.choose, exp_log] at hf hg
  have h1 : x ≤ 5*a + 8*c + 2/75 := by
    refine hf.trans ?_
    linarith only [min_le_left (5*a) (2*(2*c+1/50/3)), min_le_right (5*a) (2*c+1/50/3)]
  have h2 : x ≤ 1 - (6*c + 5*a) := by
    linarith only [hg, le_max_right a c, le_max_left a (c/2), le_max_left a (c/4)]
  have h3 : x ≤ 1 - (8*c + a) := by
    linarith only [hg, le_max_right a c, le_max_right a (c/2), le_max_left a (c/4)]
  change x ≤ _
  linarith only [h1, h2, h3]

private lemma threshold_four_hospital :
    jointThresholdValue 4 1 (log 5) (log 5) (1/50) = 25/36 := by
  have hm := threshold_isGreatest 4 1 (log 5) (log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) (1/50)
  apply le_antisymm
  · obtain ⟨⟨a,c⟩, -, h⟩ := hm.1
    rw [← h]
    let x := thresholdScore 4 1 (log 5) (log 5) (1/50) (a,c)
    have hf : x ≤ thresholdF 4 1 (log 5) (log 5) a
        (exp (log 5) * c + (1/50) / Nat.choose (4-1) 1) := min_le_left _ _
    have hg : x ≤ 1 - thresholdG 4 1 (log 5) a c := min_le_right _ _
    norm_num [thresholdF, thresholdG, sum_Ico_eq_sum_range, sum_range_succ,
      Nat.choose, exp_log] at hf hg
    change x ≤ _
    linarith only [hf, hg, min_le_left (5*a) (5*(5*c+1/50/3)), min_le_left (5*a) (5*c+1/50/3),
      le_max_left a c, le_max_left a (c/5), le_max_left a (c/25)]
  · apply hm.2
    refine ⟨(1/36, 1/36), ?_, ?_⟩
    · norm_num [thresholdDomain, exp_log]
    · norm_num [thresholdScore, thresholdF, thresholdG, sum_Ico_eq_sum_range, sum_range_succ,
        Nat.choose, exp_log, min_def, max_def]

/-- Four guesses with one error allowed. Equal privacy parameters give the hospital value. -/
theorem threshold_four :
    jointThresholdValue 4 1 (log 2) (log 5) (1/50) = 1609/2850 ∧
    min 1 (auditBound 4 4 2 3 (log 2) (1/50)) = 137/225 ∧
    jointThresholdValue 4 1 (log 5) (log 5) (1/50) = 25/36 ∧
    (1609 : ℝ)/2850 < min (137/225) (25/36) := by
  have hm := threshold_isGreatest 4 1 (log 2) (log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) (1/50)
  refine ⟨le_antisymm ?_ ?_, ?_, threshold_four_hospital, by norm_num⟩
  · obtain ⟨⟨a,c⟩, -, h⟩ := hm.1
    rw [← h]
    exact threshold_four_upper a c
  · apply hm.2
    refine ⟨(73/2850, 73/1425), ?_, ?_⟩
    · norm_num [thresholdDomain, exp_log]
    · norm_num [thresholdScore, thresholdF, thresholdG, sum_Ico_eq_sum_range, sum_range_succ,
        Nat.choose, exp_log, min_def, max_def]
  · have hi : Icc 3 4 = Ico 3 (5 : ℕ) := by ext; simp; omega
    norm_num [auditBound, binPoint, binTail, guessProb, hi, sum_Ico_eq_sum_range,
      sum_range_succ, Nat.choose, exp_log, min_def]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private def selectedBits (g : ι → Option Bool) : Finset ι :=
  univ.filter fun i => (g i).isSome

private def errorBits (u : ι → Bool) (g : ι → Option Bool) : Finset ι :=
  (selectedBits g).filter fun i => g i ≠ some (u i)

omit [DecidableEq ι] in
private lemma threshold_count (u : ι → Bool) (g : ι → Option Bool) :
    correctGuesses u g + #(errorBits u g) = guessCount g := by
  have h := card_filter_add_card_filter_not (s := selectedBits g) (fun i => g i = some (u i))
  have e : (selectedBits g).filter (fun i => g i = some (u i)) =
      univ.filter (fun i => g i = some (u i)) := by
    ext i
    simp [selectedBits]
    intro h
    simp [h]
  rw [e] at h
  exact h

private lemma threshold_extend (hrn : r ≤ Fintype.card ι) (g : ι → Option Bool) :
    ∃ f : ι → Option Bool, guessCount f = r ∧
      (guessCount g ≤ r → ∀ u, correctGuesses u g ≤ correctGuesses u f) := by
  let S := if guessCount g ≤ r then selectedBits g else ∅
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
    have : i ∈ T := hT (by simp [S, hg, selectedBits, e])
    simp [this, e]

private lemma threshold_pad (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrn : r ≤ Fintype.card ι) (v : ℕ) :
    ∃ F : Ω → ι → Option Bool, (∀ g, MeasurableSet (F ⁻¹' {g})) ∧
      (∀ ω, guessCount (F ω) = r) ∧ auditPower M G v ≤ auditPower M F v := by
  classical
  choose e he using threshold_extend hrn
  refine ⟨e ∘ G, ?_, fun ω => (he (G ω)).1, ?_⟩
  · intro g
    have : (e ∘ G) ⁻¹' {g} = ⋃ g' ∈ univ.filter (fun g' => e g' = g), G ⁻¹' {g'} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g' _ => hG g'
  · refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hr u] with ω hω
    exact fun h => le_trans h ((he (G ω)).2 hω u)

private def reverseBits (T : Finset ι) (u : ι → Bool) (i : ι) : Bool :=
  if i ∈ T then !(u i) else u i

omit [Fintype ι] in
private lemma reverseBits_twice (T : Finset ι) : Function.Involutive (reverseBits T) := by
  intro u
  funext i
  by_cases hi : i ∈ T <;> simp [reverseBits, hi]

private lemma reverseBits_errors (T : Finset ι) (u : ι → Bool) (g : ι → Option Bool)
    (hs : T ⊆ selectedBits g) :
    errorBits (reverseBits T u) g = T ↔ errorBits u g = ∅ := by
  have h : ∀ i, (i ∈ errorBits (reverseBits T u) g ↔ i ∈ T) ↔ i ∉ errorBits u g := by
    intro i
    have hi : i ∈ T → i ∈ selectedBits g := fun h => hs h
    simp only [errorBits, selectedBits, mem_filter, mem_univ, true_and] at hi ⊢
    by_cases ht : i ∈ T <;> cases hg : g i <;> cases hu : u i <;>
      simp [reverseBits, hg, hu, ht] at hi ⊢
  simp only [Finset.ext_iff, h, notMem_empty, iff_false]

private lemma threshold_inputs (g : ι → Option Bool) (hg : guessCount g = r)
    (i : ℕ) (hi : i ≤ r) (x : ℝ) :
    (∑ u : ι → Bool, if correctGuesses u g = r-i then x else 0) =
      (r.choose i : ℝ) * ∑ u : ι → Bool, if errorBits u g = ∅ then x else 0 := by
  let I := powersetCard i (selectedBits g)
  have h : ∀ u, (if correctGuesses u g = r-i then x else 0) =
      ∑ T ∈ I, if errorBits u g = T then x else 0 := by
    intro u
    have hc := threshold_count u g
    have he : errorBits u g ∈ I ↔ correctGuesses u g = r-i := by
      unfold I
      rw [mem_powersetCard, and_iff_right (show errorBits u g ⊆ selectedBits g from filter_subset _ _)]
      omega
    simp only [sum_ite_eq, he]
  simp_rw [h]
  rw [sum_comm, show r.choose i = #I by rw [card_powersetCard, show #(selectedBits g) = r from hg],
    ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  rw [← Equiv.sum_comp (reverseBits_twice T).toPerm
    (fun u => if errorBits u g = T then x else 0)]
  refine sum_congr rfl fun u _ => ?_
  change (if errorBits (reverseBits T u) g = T then x else 0) = _
  simp only [reverseBits_errors T u g (mem_powersetCard.mp hT).1]

private lemma threshold_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ ω, guessCount (G ω) = r) (P : (ι → Option Bool) → Prop) [DecidablePred P] :
    μ.real {ω | P (G ω)} = ∑ g ∈ univ.filter (fun g : ι → Option Bool => guessCount g = r),
      if P g then μ.real (G ⁻¹' {g}) else 0 := by
  rw [← sum_filter, sum_measureReal_preimage_singleton _ fun g _ => hG g]
  congr 1
  ext ω
  simp [hr]

private lemma threshold_tail (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ ω, guessCount (G ω) = r) (ht : t < r) :
    auditPower M G (r-t) = ∑ i ∈ range (t+1), auditLaw M G (r-i) := by
  unfold auditPower auditLaw
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [threshold_event (M u) G hG hr (fun g => r-t ≤ correctGuesses u g)]
  rw [sum_congr rfl (fun i (_ : i ∈ range (t+1)) =>
    threshold_event (M u) G hG hr (fun g => correctGuesses u g = r-i))]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have hc := threshold_count u g
  have hgr := (mem_filter.mp hg).2
  have he : r-t ≤ correctGuesses u g ↔ #(errorBits u g) ∈ range (t+1) := by
    rw [mem_range]; omega
  simp only [he]
  rw [← sum_ite_eq (range (t+1)) #(errorBits u g) (fun _ => (M u).real (G ⁻¹' {g}))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  simp only [show correctGuesses u g = r-i ↔ #(errorBits u g) = i by omega]

private lemma threshold_hospital (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hh : HospitalSecretDP η M) (G : Ω → ι → Option Bool)
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (hr : ∀ ω, guessCount (G ω) = r) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ i ≤ r, (r.choose i : ℝ) * a ≤ auditLaw M G (r-i) ∧
      auditLaw M G (r-i) ≤ (r.choose i : ℝ) * (exp η * a) := by
  let S := univ.filter fun g : ι → Option Bool => guessCount g = r
  let w := fun (u : ι → Bool) (g : ι → Option Bool) => (M u).real (G ⁻¹' {g})
  choose m _ hm using fun g => exists_min_image univ (fun u => w u g) univ_nonempty
  let N := (Fintype.card (ι → Bool) : ℝ)
  let z := fun g => ∑ u : ι → Bool, if errorBits u g = ∅ then w (m g) g else 0
  have hz : ∀ g, 0 ≤ z g := by
    intro g
    refine sum_nonneg fun u _ => ?_
    split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  have hn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(∑ g ∈ S, z g) / N, div_nonneg (sum_nonneg fun g _ => hz g) hn, fun i hi => ?_⟩
  let f := fun g => ∑ u : ι → Bool, if correctGuesses u g = r-i then w u g else 0
  have he : auditLaw M G (r-i) = (∑ g ∈ S, f g) / N := by
    unfold auditLaw
    rw [sum_congr rfl (fun u (_ : u ∈ univ) =>
      threshold_event (M u) G hG hr (fun g => correctGuesses u g = r-i))]
    rw [sum_comm]
  rw [he, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum, mul_sum]
  constructor
  · refine div_le_div_of_nonneg_right (sum_le_sum fun g hg => ?_) hn
    rw [show (r.choose i : ℝ) * z g = _ from
      (threshold_inputs g (mem_filter.mp hg).2 i hi (w (m g) g)).symm]
    refine sum_le_sum fun u _ => ?_
    split_ifs
    · exact hm g u (mem_univ _)
    · exact le_rfl
  · refine div_le_div_of_nonneg_right (sum_le_sum fun g hg => ?_) hn
    rw [mul_left_comm, show (r.choose i : ℝ) * z g = _ from
      (threshold_inputs g (mem_filter.mp hg).2 i hi (w (m g) g)).symm, mul_sum]
    refine sum_le_sum fun u _ => ?_
    split_ifs
    · exact hh u (m g) _ (hG g)
    · simp

private lemma threshold_budget {n : ℕ} (a q : ℕ → ℝ) (hr : 1 ≤ r) (hε : 0 ≤ ε)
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

/-- The threshold counts correct guesses even when the auditor abstains. -/
theorem joint_threshold_upper (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hp : SecretDP ε δ M) (hh : HospitalSecretDP η M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (ht : t < r) (hn : r ≤ Fintype.card ι) :
    let D := Fintype.card ι * δ / r
    (∃ a c, (a,c) ∈ thresholdDomain r η ∧
      auditPower M G (r-t) ≤ thresholdScore r t ε η D (a,c)) ∧
    auditPower M G (r-t) ≤ jointThresholdValue r t ε η D := by
  intro D
  obtain ⟨F, hF, hFr, hle⟩ := threshold_pad M G hG hr hn (r-t)
  have hd : CurveDP (pairCurve ε δ) M := by
    intro x _
    by_cases hx : x = ε
    · simpa [pairCurve, hx] using hp
    intro u i a S _
    simp only [pairCurve, hx, ite_false]
    exact measureReal_le_one.trans (le_add_of_nonneg_left
      (mul_nonneg (exp_pos _).le measureReal_nonneg))
  let p := auditLaw M F
  have hreg : p ∈ auditRegion (Fintype.card ι) r 2 (pairCurve ε δ) := by
    simpa using auditLaw_mem_auditRegion (by simp : 2 ≤ Fintype.card Bool) M hd F hF hFr hn
  let q (i : ℕ) := p (r-i) / r.choose i
  have hq : ∀ i ≤ r, p (r-i) = (r.choose i : ℝ) * q i := fun i hi =>
    (mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hi).ne' : (r.choose i : ℝ) ≠ 0)).symm
  have hN : ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1 := by
    rw [← hreg.2.2.1, ← sum_range_reflect p]
    exact sum_congr rfl fun i hi => by
      rw [Nat.add_sub_cancel, hq i (Nat.le_of_lt_succ (mem_range.mp hi))]
  obtain ⟨a, ha, hh'⟩ := threshold_hospital M hh F hF hFr
  have hH : ∀ i ≤ r, a ≤ q i ∧ q i ≤ exp η * a := by
    intro i hi
    have hi' := hh' i hi
    have hw : (0 : ℝ) < r.choose i := by exact_mod_cast Nat.choose_pos hi
    rw [show auditLaw M F (r-i) = _ from hq i hi, mul_le_mul_iff_right₀ hw,
      mul_le_mul_iff_right₀ hw] at hi'
    exact hi'
  obtain ⟨c, hc, hv⟩ := threshold_reduce ht hε (show 0 ≤ D by unfold D; positivity) q a ha
    hN hH (threshold_budget p q (by omega) hε hreg hq)
  have hs : auditPower M G (r-t) ≤ thresholdScore r t ε η D (a,c) := by
    refine hle.trans (le_trans (le_of_eq ?_) hv)
    rw [threshold_tail M F hF hFr ht]
    exact sum_congr rfl fun i hi => hq i (by have := mem_range.mp hi; omega)
  exact ⟨⟨a,c,hc,hs⟩, hs.trans ((threshold_isGreatest r t ε hη D).2 ⟨(a,c), hc, rfl⟩)⟩

omit [Fintype ι] in
theorem hospital_implies_patient (hδ : 0 ≤ δ) {M : (ι → Bool) → Measure Ω}
    (hh : HospitalSecretDP η M) : SecretDP η δ M := by
  intro u i a S hS
  exact (hh u _ S hS).trans (le_add_of_nonneg_right hδ)

private lemma threshold_normalize (r : ℕ) (a A : ℝ) (ha : a ≤ A)
    (hlo : 2^r * a ≤ 1) (hhi : 1 ≤ 2^r * A) (p : ℕ → ℝ) :
    ∃ l h, a ≤ l ∧ l ≤ h ∧ h ≤ A ∧ (h = A ∨ l = a) ∧
      ∑ i ∈ range (r+1), (r.choose i : ℝ) * max l (min h (p i)) = 1 := by
  let f (l h : ℝ) := ∑ i ∈ range (r+1), (r.choose i : ℝ) * max l (min h (p i))
  have hd : ∀ z, f z z = 2^r * z := by
    intro z
    simp only [f, max_eq_left (min_le_left z _), threshold_total]
  rcases le_total (f a A) 1 with hs | hs
  · have hc : Continuous (fun s => f s A) := by unfold f; fun_prop
    obtain ⟨s, ⟨h1,h2⟩, he⟩ := intermediate_value_Icc ha hc.continuousOn
      (show (1 : ℝ) ∈ Set.Icc (f a A) (f A A) from ⟨hs, hhi.trans_eq (hd A).symm⟩)
    exact ⟨s, A, h1, h2, le_rfl, .inl rfl, he⟩
  · have hc : Continuous (fun s => f a s) := by unfold f; fun_prop
    obtain ⟨s, ⟨h1,h2⟩, he⟩ := intermediate_value_Icc ha hc.continuousOn
      (show (1 : ℝ) ∈ Set.Icc (f a a) (f a A) from ⟨(hd a).le.trans hlo, hs⟩)
    exact ⟨a, s, le_rfl, h1, h2, .inr rfl, he⟩

private lemma threshold_clip {l h x y z E : ℝ} (hl : 0 ≤ l)
    (hE : 1 ≤ E) (hz : 0 ≤ z) (hxy : x ≤ E * y + z) :
    max l (min h x) ≤ E * max l (min h y) + z := by
  have hm : max l (min h y) ≤ E * max l (min h y) + z :=
    (le_mul_of_one_le_left (hl.trans (le_max_left _ _)) hE).trans (le_add_of_nonneg_right hz)
  refine max_le ((le_max_left _ _).trans hm) ?_
  rcases le_total h y with hy | hy
  · rw [min_eq_left hy] at hm ⊢
    exact (min_le_left _ _).trans ((le_max_right _ _).trans hm)
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans (hxy.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hE)) le_rfl))

private lemma threshold_shape (t : ℕ) (hε : 0 ≤ ε) (a A c z : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ A) (hz : 0 ≤ z) :
    let p := fun i : ℕ => if i ≤ t then min A (exp ε ^ (t-i) * (exp ε * c + z))
      else max a (c / exp ε ^ (i-(t+1)))
    (∀ i, a ≤ p i ∧ p i ≤ A) ∧ Antitone p ∧
    ∀ i, p i ≤ exp ε * p (i+1) + if i = t then z else 0 := by
  intro p
  have hE := one_le_exp hε
  have hc0 := ha.trans hac
  have hb : c ≤ exp ε * c + z :=
    (le_mul_of_one_le_left hc0 hE).trans (le_add_of_nonneg_right hz)
  have hb0 := hc0.trans hb
  have hA := ha.trans (hac.trans hc)
  have step : ∀ i, p (i+1) ≤ p i ∧ p i ≤ exp ε * p (i+1) + if i = t then z else 0 := by
    intro i
    rcases lt_trichotomy i t with hi | hi | hi
    · let x := exp ε ^ (t-(i+1)) * (exp ε * c + z)
      have hx : 0 ≤ x := by unfold x; positivity
      have h : exp ε ^ (t-i) * (exp ε * c + z) = exp ε * x := by
        rw [show t-i = t-(i+1)+1 by omega, pow_succ', mul_assoc]
      simp only [p, ite_eq_left hi.le, ite_eq_left (show i+1 ≤ t by omega), ite_eq_right hi.ne, h, add_zero]
      change min A x ≤ min A (exp ε * x) ∧ min A (exp ε * x) ≤ exp ε * min A x
      rw [mul_min_of_nonneg _ _ (exp_pos ε).le]
      exact ⟨min_le_min le_rfl (le_mul_of_one_le_left hx hE),
        min_le_min (le_mul_of_one_le_left hA hE) le_rfl⟩
    · subst i
      simp only [p, le_refl, ite_true, Nat.not_succ_le_self, ite_false, Nat.sub_self, pow_zero,
        one_mul, div_one, max_eq_right hac]
      exact ⟨le_min hc hb, min_le_right _ _⟩
    · have h : c / exp ε ^ (i-(t+1)) = exp ε * (c / exp ε ^ (i+1-(t+1))) := by
        rw [show i+1-(t+1) = i-(t+1)+1 by omega, pow_succ]
        field_simp
      simp only [p, ite_eq_right (not_le.mpr hi), ite_eq_right (show ¬ i+1 ≤ t by omega),
        ite_eq_right hi.ne', add_zero, h]
      rw [mul_max_of_nonneg _ _ (exp_pos ε).le]
      exact ⟨max_le_max le_rfl (le_mul_of_one_le_left (by positivity) hE),
        max_le_max (le_mul_of_one_le_left ha hE) le_rfl⟩
  refine ⟨?_, antitone_nat_of_succ_le fun i => (step i).1, fun i => (step i).2⟩
  intro i
  unfold p
  split
  · exact ⟨le_min (hac.trans hc) ((hac.trans hb).trans
      (le_mul_of_one_le_left hb0 (one_le_pow₀ hE))), min_le_left _ _⟩
  · exact ⟨le_max_left _ _, max_le (hac.trans hc) ((div_le_self hc0 (one_le_pow₀ hE)).trans hc)⟩

private lemma threshold_pattern (ht : t < r) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    {a c : ℝ} (hac : (a,c) ∈ thresholdDomain r η) :
    ∃ q : ℕ → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1) ∧
      (∀ i j, q i ≤ exp η * q j) ∧
      (∀ i j, j ≤ i+1 → q i ≤ exp ε * q j +
        if i = t ∧ i < j then D / (r-1).choose t else 0) ∧
      thresholdScore r t ε η D (a,c) ≤ ∑ i ∈ range (t+1), (r.choose i : ℝ) * q i := by
  change 1 / (2^r * exp η) ≤ a ∧ a ≤ 1 / 2^r ∧ a ≤ c ∧ c ≤ exp η * a at hac
  obtain ⟨ha1, ha2, hac, hc⟩ := hac
  have ha := le_trans (by positivity : (0 : ℝ) ≤ 1 / (2^r * exp η)) ha1
  rw [div_le_iff₀ (by positivity)] at ha1
  rw [le_div_iff₀ (by positivity)] at ha2
  let A := exp η * a
  let z := D / (r-1).choose t
  have hz : 0 ≤ z := by unfold z; positivity
  let p := fun i : ℕ => if i ≤ t then min A (exp ε ^ (t-i) * (exp ε * c + z))
    else max a (c / exp ε ^ (i-(t+1)))
  obtain ⟨hp, hm, he⟩ := threshold_shape t hε a A c z ha hac hc hz
  obtain ⟨l,h,hl,hlh,hh,hor,hN⟩ := threshold_normalize r a A (hac.trans hc)
    (by linarith only [ha2]) (by unfold A; linarith only [ha1]) p
  let q (i : ℕ) := max l (min h (p i))
  have hq : ∀ i, a ≤ q i := fun i => hl.trans (le_max_left _ _)
  have h0 : ∀ i, 0 ≤ q i := fun i => ha.trans (hq i)
  refine ⟨q, h0, hN, ?_, ?_, ?_⟩
  · intro i j
    exact (max_le (hlh.trans hh) ((min_le_left _ _).trans hh)).trans
      (mul_le_mul_of_nonneg_left (hq j) (exp_pos _).le)
  · intro i j hj
    by_cases hij : i < j
    · have hj' : j = i+1 := by omega
      subst j
      simp only [Nat.lt_succ_self, and_true]
      exact threshold_clip (ha.trans hl) (one_le_exp hε) (by split <;> positivity) (he i)
    · rw [ite_eq_right (show ¬ (i = t ∧ i < j) from fun e => hij e.2), add_zero]
      exact (max_le_max le_rfl (min_le_min le_rfl (hm (le_of_not_gt hij)))).trans
        (le_mul_of_one_le_left (h0 j) (one_le_exp hε))
  · rcases hor with hh' | hl'
    · refine (min_le_left _ _).trans (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hpi : p i = min A (exp ε ^ (t-i) * (exp ε * c + z)) := ite_eq_left hi'
      unfold q
      rw [hh', min_eq_right (hp i).2]
      exact hpi.symm.le.trans (le_max_right _ _)
    · refine (min_le_right _ _).trans ?_
      have hs : ∑ i ∈ Ico (t+1) (r+1), (r.choose i : ℝ) * q i ≤ thresholdG r t ε a c := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hpi : p i = max a (c / exp ε ^ (i-(t+1))) := ite_eq_right (by
          have := (mem_Ico.mp hi).1
          omega)
        unfold q
        rw [hl', ← hpi]
        exact max_le (hp i).1 (min_le_right _ _)
      change ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1 at hN
      rw [← sum_range_add_sum_Ico _ (show t+1 ≤ r+1 by omega)] at hN
      change 1 - thresholdG r t ε a c ≤ _
      linarith only [hN, hs]

private lemma threshold_fiber (u : ι → Bool) (S T : Finset ι) (ht : T ⊆ S) :
    ∃! g : ι → Option Bool, selectedBits g = S ∧ errorBits u g = T := by
  let g := fun i => if i ∈ S then some (reverseBits T u i) else none
  have hg : selectedBits g = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [selectedBits, g, hi]
  have he : errorBits (reverseBits T u) g = ∅ := by
    ext i
    by_cases hi : i ∈ S <;> simp [errorBits, selectedBits, g, hi]
  have h := (reverseBits_errors T (reverseBits T u) g (hg.symm ▸ ht)).mpr he
  rw [reverseBits_twice T u] at h
  refine ⟨g, ⟨hg, h⟩, ?_⟩
  rintro f ⟨hf, hf'⟩
  have hem : errorBits (reverseBits T u) f = ∅ := by
    apply (reverseBits_errors T (reverseBits T u) f (hf.symm ▸ ht)).mp
    rw [reverseBits_twice T u, hf']
  funext i
  have hs := Finset.ext_iff.mp hf i
  have hi := Finset.ext_iff.mp hem i
  cases hfi : f i <;> simp [errorBits, selectedBits, hfi] at hs hi <;> simp [g, hs, hi]

private lemma threshold_guesses (u : ι → Bool) (r : ℕ) (F : Finset ι → Finset ι → ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then F (selectedBits g) (errorBits u g) else 0) =
      ∑ S ∈ powersetCard r (univ : Finset ι), ∑ T ∈ S.powerset, F S T := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := selectedBits) (t := powersetCard r univ)]
  · refine sum_congr rfl fun S hS => ?_
    have hs := (mem_powersetCard.mp hS).2
    rw [← sum_fiberwise_of_maps_to (g := errorBits u) (t := S.powerset)]
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨g, ⟨hg, he⟩, hu⟩ := threshold_fiber u S T (mem_powerset.mp hT)
      have hc : guessCount g = r := (congrArg card hg).trans hs
      rw [sum_eq_single_of_mem g (by simp [hc, hg, he]), hg, he]
      intro f hf hne
      exact (hne (hu f ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2⟩)).elim
    · intro g hg
      rw [mem_powerset, ← (mem_filter.mp hg).2]
      exact filter_subset _ _
  · intro g hg
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hg).2⟩

private lemma threshold_average (hn : r ≤ Fintype.card ι) (u : ι → Bool) (q : ℕ → ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then
      q #(errorBits u g) / (Fintype.card ι).choose r else 0) =
        ∑ j ∈ range (r+1), (r.choose j : ℝ) * q j := by
  let N := ((Fintype.card ι).choose r : ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hn
  rw [threshold_guesses u r (fun _ T => q #T / N)]
  have h : ∀ S ∈ powersetCard r (univ : Finset ι), ∑ T ∈ S.powerset, q #T / N =
      (∑ j ∈ range (r+1), (r.choose j : ℝ) * q j) / N := by
    intro S hS
    rw [← sum_div, sum_powerset, (mem_powersetCard.mp hS).2]
    simp only [sum_powersetCard, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hN.ne'

private lemma threshold_sets (i : ι) (hr : 1 ≤ r) :
    Fintype.card ι * #((powersetCard r (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose r * r := by
  have h := card_filter_powersetCard_subset {i} univ r (subset_univ _) (by simpa using hr)
  simp only [singleton_subset_iff, card_univ, card_singleton] at h
  rw [h]
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  simpa only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr] using
    Nat.add_one_mul_choose_eq (Fintype.card ι - 1) (r-1)

private lemma threshold_excess (ht : t < r) (hn : r ≤ Fintype.card ι)
    (u : ι → Bool) (i : ι) (δ : ℝ) :
    ∑ g : ι → Option Bool, (if guessCount g = r then
      if i ∈ selectedBits g ∧ i ∉ errorBits u g ∧ #(errorBits u g) = t then
        (Fintype.card ι * δ / r) / (r-1).choose t / (Fintype.card ι).choose r else 0 else 0) = δ := by
  let v := (Fintype.card ι * δ / r) / (r-1).choose t / (Fintype.card ι).choose r
  rw [threshold_guesses u r (fun S T => if i ∈ S ∧ i ∉ T ∧ #T = t then v else 0)]
  have he : ∀ S ∈ powersetCard r (univ : Finset ι),
      ∑ T ∈ S.powerset, (if i ∈ S ∧ i ∉ T ∧ #T = t then v else 0) =
        if i ∈ S then ((r-1).choose t : ℝ) * v else 0 := by
    intro S hS
    by_cases hi : i ∈ S
    · have hf : S.powerset.filter (fun T => i ∈ S ∧ i ∉ T ∧ #T = t) =
          powersetCard t (S.erase i) := by
        ext T
        simp [hi, subset_erase, and_assoc]
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul, card_powersetCard, card_erase_of_mem hi,
        (mem_powersetCard.mp hS).2, ite_eq_left hi]
    · simp [hi]
  rw [sum_congr rfl he, ← sum_filter, sum_const, nsmul_eq_mul]
  have hr : 1 ≤ r := by omega
  have hN : (0 : ℝ) < (Fintype.card ι).choose r := by exact_mod_cast Nat.choose_pos hn
  have hT : (0 : ℝ) < (r-1).choose t := by exact_mod_cast Nat.choose_pos (by omega : t ≤ r-1)
  have hc : (Fintype.card ι : ℝ) * #((powersetCard r (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose r * (r : ℝ) := by exact_mod_cast threshold_sets i hr
  unfold v
  field_simp
  linarith [congrArg (fun x : ℝ => x * δ) hc]

private lemma threshold_update (u : ι → Bool) (i : ι) (a : Bool) (g : ι → Option Bool) :
    #(errorBits (Function.update u i a) g) ≤ #(errorBits u g) + 1 ∧
      (#(errorBits u g) < #(errorBits (Function.update u i a) g) →
        i ∈ selectedBits g ∧ i ∉ errorBits u g) := by
  have h : errorBits (Function.update u i a) g ⊆ insert i (errorBits u g) := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    · exact mem_insert.mpr (.inr (by simpa [errorBits, Function.update_of_ne hji] using hj))
  refine ⟨(card_le_card h).trans (card_insert_le _ _), ?_⟩
  intro he
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp
    (show ¬ (↑(errorBits (Function.update u i a) g) : Set ι) ⊆ ↑(errorBits u g)
      from fun hs => he.not_ge (card_le_card hs))
  have hji := (mem_insert.mp (h hj)).resolve_right hj'
  subst j
  exact ⟨(mem_filter.mp hj).1, hj'⟩

private lemma threshold_weights (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : t < r) (hn : r ≤ Fintype.card ι) {a c : ℝ} (hac : (a,c) ∈ thresholdDomain r η) :
    ∃ w : (ι → Bool) → (ι → Option Bool) → ℝ,
      (∀ u g, 0 ≤ w u g) ∧ (∀ u, ∑ g, w u g = 1) ∧
      (∀ u i b (T : Finset (ι → Option Bool)),
        ∑ g ∈ T, w u g ≤ exp ε * ∑ g ∈ T, w (Function.update u i b) g + δ) ∧
      (∀ u v g, w u g ≤ exp η * w v g) ∧
      (∀ u g, guessCount g ≠ r → w u g = 0) ∧
      ∀ u, thresholdScore r t ε η (Fintype.card ι * δ / r) (a,c) ≤
        ∑ g, (if r-t ≤ correctGuesses u g then w u g else 0) := by
  let N := ((Fintype.card ι).choose r : ℝ)
  let D := Fintype.card ι * δ / r
  let d := D / (r-1).choose t
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hn
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨q, h0, h1, hh, hp, hx⟩ := threshold_pattern ht hε hD hac
  let w := fun (u : ι → Bool) (g : ι → Option Bool) =>
    if guessCount g = r then q #(errorBits u g) / N else 0
  refine ⟨w, ?_, fun u => (threshold_average hn u q).trans h1, ?_, ?_,
    fun u g hg => by simp [w, hg], ?_⟩
  · intro u g
    unfold w
    split_ifs
    · exact div_nonneg (h0 _) hN.le
    · exact le_rfl
  · intro u i b T
    let v := Function.update u i b
    let z := fun (g : ι → Option Bool) => if guessCount g = r then
      if i ∈ selectedBits g ∧ i ∉ errorBits u g ∧ #(errorBits u g) = t then d / N else 0 else 0
    have hz : ∀ g, 0 ≤ z g := by
      intro g
      unfold z
      split_ifs <;> positivity
    have hpt : ∀ g, w u g ≤ exp ε * w v g + z g := by
      intro g
      by_cases hg : guessCount g = r
      swap
      · simp [w, z, hg]
      obtain ⟨hstep, hmem⟩ := threshold_update u i b g
      have he := div_le_div_of_nonneg_right (hp _ _ hstep) hN.le
      rw [add_div, mul_div_assoc] at he
      simp only [w, hg, ite_true, z, v]
      refine he.trans (add_le_add le_rfl ?_)
      split_ifs with h h'
      · exact le_rfl
      · exact (h' ⟨(hmem h.2).1, (hmem h.2).2, h.1⟩).elim
      · exact (zero_div _).le.trans (div_nonneg hd hN.le)
      · exact (zero_div _).le
    calc
      _ ≤ ∑ g ∈ T, (exp ε * w v g + z g) := sum_le_sum fun g _ => hpt g
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add le_rfl ((sum_le_univ_sum_of_nonneg hz).trans_eq
          (threshold_excess ht hn u i δ))
  · intro u v g
    by_cases hg : guessCount g = r
    · simp only [w, hg, ite_true, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hh _ _) hN.le
    · simp [w, hg]
  · intro u
    let f := fun j => if j ≤ t then q j else 0
    refine hx.trans_eq (Eq.trans ?_ ((threshold_average hn u f).symm.trans ?_))
    · simp only [f, mul_ite, mul_zero, ← sum_filter]
      rw [show (range (r+1)).filter (fun j => j ≤ t) = range (t+1) by
        ext j; simp only [mem_filter, mem_range]; omega]
    · refine sum_congr rfl fun g _ => ?_
      have := threshold_count u g
      by_cases hg : guessCount g = r
      · have he : r-t ≤ correctGuesses u g ↔ #(errorBits u g) ≤ t := by omega
        simp [w, f, N, hg, he, ite_div]
      · simp [w, hg]

private lemma threshold_dirac {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- Powers of discrete releases that make exactly `r` guesses almost surely. -/
def thresholdPowers (ι : Type*) [Fintype ι] [DecidableEq ι] (r t : ℕ) (ε η δ : ℝ) : Set ℝ :=
  letI : MeasurableSpace (ι → Option Bool) := ⊤
  {x | ∃ M : (ι → Bool) → Measure (ι → Option Bool), (∀ u, IsProbabilityMeasure (M u)) ∧
    SecretDP ε δ M ∧ HospitalSecretDP η M ∧ (∀ u, ∀ᵐ g ∂(M u), guessCount g = r) ∧
    auditPower M id (r-t) = x}

/-- Every admissible pair yields a discrete release with at least its score. -/
theorem joint_threshold_realize (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : t < r) (hn : r ≤ Fintype.card ι) {a c : ℝ} (hac : (a,c) ∈ thresholdDomain r η) :
    ∃ x ∈ thresholdPowers ι r t ε η δ,
      thresholdScore r t ε η (Fintype.card ι * δ / r) (a,c) ≤ x := by
  classical
  let _ : MeasurableSpace (ι → Option Bool) := ⊤
  have : DiscreteMeasurableSpace (ι → Option Bool) := ⟨fun _ => trivial⟩
  obtain ⟨w, h0, h1, hp, hh, hs, hx⟩ := threshold_weights hε hδ ht hn hac
  let M : (ι → Bool) → Measure (ι → Option Bool) := fun u =>
    ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g
  have hM : ∀ u S, (M u).real S = ∑ g, if g ∈ S then w u g else 0 :=
    fun u S => threshold_dirac (h0 u) S
  have hprob : ∀ u, IsProbabilityMeasure (M u) := by
    intro u
    constructor
    unfold M
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 u g, h1, ENNReal.ofReal_one]
  refine ⟨auditPower M id (r-t), ⟨M, hprob, ?_, ?_, ?_, rfl⟩, ?_⟩
  · intro u i b S _
    rw [hM, hM]
    simpa only [sum_filter] using hp u i b (univ.filter (· ∈ S))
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
  · have hN : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
    unfold auditPower
    rw [le_div_iff₀ hN, mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun u _ => ?_
    rw [hM]
    exact (hx u).trans_eq (sum_congr rfl fun g _ => by simp)

/-- The bound for arbitrary releases is attained by a discrete one. -/
theorem joint_threshold_attained (hε : 0 ≤ ε) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (ht : t < r) (hn : r ≤ Fintype.card ι) :
    IsGreatest (thresholdPowers ι r t ε η δ)
      (jointThresholdValue r t ε η (Fintype.card ι * δ / r)) := by
  let _ : MeasurableSpace (ι → Option Bool) := ⊤
  have hub : ∀ x ∈ thresholdPowers ι r t ε η δ,
      x ≤ jointThresholdValue r t ε η (Fintype.card ι * δ / r) := by
    rintro _ ⟨M, hM, hp, hh, hr, rfl⟩
    exact (joint_threshold_upper hε hη hδ M hp hh id (fun _ => trivial)
      (fun u => (hr u).mono fun _ h => h.le) ht hn).2
  obtain ⟨⟨a,c⟩, hac, he⟩ := (threshold_isGreatest r t ε hη (Fintype.card ι * δ / r)).1
  obtain ⟨x, hx, hle⟩ := joint_threshold_realize hε hδ ht hn hac
  have h := le_antisymm (hub x hx) (he.symm.le.trans hle)
  exact ⟨h ▸ hx, fun {_} h' => hub _ h'⟩

private lemma threshold_fin (ht : t < r) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hD : 0 ≤ D) :
    IsGreatest (thresholdPowers (Fin r) r t ε η D) (jointThresholdValue r t ε η D) := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  simpa only [Fintype.card_fin, mul_div_cancel_left₀ _ hr] using
    joint_threshold_attained hε hη hD ht (by simp : r ≤ Fintype.card (Fin r))

/-- With no errors allowed the value agrees with the all correct root. -/
theorem joint_threshold_zero (hr : 1 ≤ r) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hD : 0 ≤ D) :
    jointThresholdValue r 0 ε η D = jointCeil r ε η D 0 := by
  let _ : MeasurableSpace (Fin r → Option Bool) := ⊤
  have hn : r ≤ Fintype.card (Fin r) := by simp
  have hne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hm := threshold_fin (show 0 < r from hr) hε hη hD
  apply le_antisymm
  · obtain ⟨M, hM, hp, hh, hg, hv⟩ := hm.1
    rw [← hv, Nat.sub_zero]
    simpa only [Fintype.card_fin, mul_div_cancel_left₀ _ hne] using
      joint_audit_upper hε hD M hp hh id (fun _ => trivial)
        (fun u => (hg u).mono fun _ h => h.le) hr hn
  · obtain ⟨M, hM, hp, hh, hg, hv⟩ := joint_audit_attained hε hη hD hr hn
    refine hm.2 ⟨M, hM, hp, hh, hg, ?_⟩
    simpa only [Nat.sub_zero, Fintype.card_fin, mul_div_cancel_left₀ _ hne] using hv

/-- Increasing the patient parameter preserves every admissible release. -/
theorem joint_threshold_mono (ht : t < r) (hη : 0 ≤ η) (hD : 0 ≤ D) :
    MonotoneOn (fun ε => jointThresholdValue r t ε η D) (Set.Ici 0) := by
  intro x hx y hy hxy
  let _ : MeasurableSpace (Fin r → Option Bool) := ⊤
  obtain ⟨M, hM, hp, hh, hg, hv⟩ := (threshold_fin ht hx hη hD).1
  refine (threshold_fin ht hy hη hD).2 ⟨M, hM, ?_, hh, hg, hv⟩
  intro u i b S hS
  exact (hp u i b S hS).trans (add_le_add
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxy) measureReal_nonneg) le_rfl)

end

end DPLean.JointThreshold
