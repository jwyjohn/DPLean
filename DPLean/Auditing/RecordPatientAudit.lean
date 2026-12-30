import DPLean.Auditing.UserLevel

/-!
# Guessing patient bits under record and patient privacy

Write `n = card ι`, `E = exp ε`, `H = exp η` and `h = guessProb η 2 = H/(1+H)`.
Both guarantees are pure. They hold on all inputs, including partial blocks.

| Choice | Mathematical meaning |
| :--- | :--- |
| Records | Each of the `n` patients has `k` slots, each present or absent. |
| Record adjacency | `RecordSecretDP ε` compares a single slot flip with factor `E`. |
| Patient adjacency | `UserSecretDP η` compares any replacement of one block with factor `H`. |
| Sampling | One independent fair bit per patient fills all that patient's slots in `full k u`. |
| Observer | One release gives one guess per patient. Every guess vector has a measurable preimage. |
| Success | `blockPower_eq` averages the probability of guessing all bits correctly over all vectors. |
| Construction | The product channel counts matches in each block. The two-patient channel uses a table of distances. |

## Bounds and attainment

For any measurable output space, probability laws on all inputs and the observer above,
`patient_upper` gives `h^n` under patient privacy alone. This holds for all natural
`n,k` and real `η`. For real `ε,η`, `n ≥ 1` and any natural `k`, `record_patient_cut`
gives `h^(n-1) c` under both guarantees. In `endpoint_cut` the patient guarantee
only compares full and empty blocks on audit inputs. Here `c = copyAccuracy k E`
is `1 - 1/D`, where `D = copyScale k E` is `2 E^m` for `k = 2m` and
`(1+E) E^m` for `k = 2m+1`. For `H > D-1`, `cut_strict` puts the cut below `h^n`.
`six_patients` gives `28629151/575042085 < 1/20 < h^6` with that fraction
as the cut for `n = 6, k = 2, E = 5/4, H = 31/20`. So six correct guesses reject
the pair at level 5%. They do not reject the patient guarantee alone, because
`patient_block_attained` attains `h^6` with patient factor `H`.

`jointPowers` uses discrete guess vectors. For any counts and real parameters,
`blockPower_mem` puts every audit with both guarantees in this set.
For `k ≥ 1, η ≥ 0` and any `n`, `patient_block_attained` attains `h^n` with
record factor `H` and patient factor `H`. For `n,k ≥ 1, ε,η ≥ 0`,
`ceiling_iff` says that `h^n` is the greatest joint power iff `H ≤ D-1`.

For two patients indexed by `Bool`, two slots each and `ε,η ≥ 0`,
`pair_greatest` gives the greatest joint power
`pairValue ε η = min(h², h c, R)` with `R = recordTwo E`.
`pair_strict` puts it below both single ceilings iff
`2E-1 < H < min(E², 4E-3)`. The comparison of the formulas holds for any real `η`.
For these counts `record_two_upper` bounds every audit under record privacy
alone by `R` for real `ε`. For `ε ≥ 0`, `record_two_attained` attains it
with patient factor `min(E², 4E-3)`. For `E ≥ 1`, `recordTwo_eq` gives
`E(2E-1)/(2(E²+1))` for `E ≤ 3` and `1-3/(4E)` for `E > 3`.

## Proof

Flipping a patient bit pairs correct guesses with errors at that patient.
Requiring one more correct guess multiplies the bound by `h`. For the last patient follow
a path of slot changes from one endpoint to the other. The two errors at the
middle sum to one for even length. For odd length the central edge forces
their sum to be at least `2/(1+E)`. Propagate both errors to the endpoints.
In the product construction, the probability of a bit with `t` matches is
`min(E^t/(1+H), 1/2)` up to the middle and its reflection beyond it.

For two patients with two slots each, fix a guess. Compare the four full
inputs to inputs with one block half present. Summing two inequalities
from `corner_cost` over guesses gives the two terms in `recordTwo`.
Above the product range, `pair_witness` assigns the probability of a guess
by its two distances from the input, capping the patient factor at
`min(E², 4E-3)`.

## Scope and prior work (not in Lean)

Usual accountants for noisy gradient training give approximate guarantees or
trade-off curves. This audit uses two pure numbers for the same release.
A rejection concerns the pair. It concerns patient privacy alone only with
record privacy proved separately on the full domain for the same background data.
Approximate guarantees, abstentions and allowed errors are outside these results.
We do not determine the joint optimum for general counts above the product range.
The six-patient comparison does not compute the record-only power. Numerical,
not in Lean: a linear program gives about 0.05035 for it, also above 5%.
The library's `oneRun_audit_attained` uses one secret per patient and optional guesses.
At the all-correct threshold every success requires a guess at every patient.
Here a mechanism also specifies the laws at partial blocks.

Numerical, not in Lean. The gain is small. For two records and respectively
6, 8 and 10 patients, with the record parameter just above its own rejection
boundary and all guesses correct, the smallest patient parameter retained at 5%
is larger than in the test of patient privacy alone by about 0.009, 0.026 and 0.040.

Partly known (not in Lean). The single patient constant follows from
arXiv 2608.27782v1, Lemma 4.4 by converting advantage to accuracy, and from
the group trade-off in arXiv 1905.02383, Theorem 2.14. Binary extensions
on graphs appear in arXiv 2310.20486v1, Theorem 1. The single-unit audit
appears in arXiv 2305.08846, Corollary 5.4. Hybrid-PDP (arXiv 2611.40750v1,
Definition 4) requires pure record and user guarantees at the same time, with a
budget for each record and each user. Its user neighbors add or remove any subset
of one user's records. With the largest budgets as `ε` and `η` this gives the
hypotheses of `endpoint_cut`. We found mechanisms there, but no audit or
guessing bound. In the search of 30 December 2026
we did not find the joint result for two or more patients. The cut follows in
a few lines from the two single bounds. The criterion for attaining the patient
ceiling is a small exact answer.
-/

open MeasureTheory Finset Real Function
open scoped ENNReal

namespace DPLean.RecordPatientAudit

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {k : ℕ} {ε η E H : ℝ}

/-- All slots of a patient have the same presence bit. -/
def full (k : ℕ) (u : ι → Bool) : ι → Fin k → Bool := fun i _ => u i

/-- Toggle one slot on the entire input domain. -/
def flipSlot (x : ι → Fin k → Bool) (i : ι) (j : Fin k) :=
  update x i (update (x i) j (!(x i j)))

/-- Pure record privacy, including inputs with partially present patients. -/
def RecordSecretDP (ε : ℝ) (M : (ι → Fin k → Bool) → Measure Ω) : Prop :=
  ∀ x i j S, MeasurableSet S → (M x).real S ≤ exp ε * (M (flipSlot x i j)).real S

/-- The library audit with one bit per patient and every guess required. -/
def blockPower (M : (ι → Fin k → Bool) → Measure Ω) (G : Ω → ι → Bool) : ℝ :=
  auditPower (M ∘ full k) (fun ω i => some (G ω i)) (Fintype.card ι)

/-- The denominator in the single-block error bound. The threshold for H is this value minus one. -/
def copyScale (k : ℕ) (E : ℝ) : ℝ :=
  (if k % 2 = 0 then 2 else 1 + E) * E ^ (k / 2)

/-- The balanced accuracy bound for a path of k slot changes. -/
def copyAccuracy (k : ℕ) (E : ℝ) : ℝ := 1 - 1 / copyScale k E

theorem blockPower_eq (M : (ι → Fin k → Bool) → Measure Ω) (G : Ω → ι → Bool) :
    blockPower M G = (∑ u, (M (full k u)).real (G ⁻¹' {u})) / Fintype.card (ι → Bool) := by
  unfold blockPower auditPower
  congr 1
  refine sum_congr rfl fun u _ => ?_
  simp only [comp_apply]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, correctGuesses, Set.mem_preimage, Set.mem_singleton_iff]
  rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]
  simp [funext_iff]

private lemma binary_guess (η : ℝ) : guessProb η 2 = exp η / (1 + exp η) := by
  unfold guessProb
  push_cast
  congr 1
  ring

private lemma binary_pos (η : ℝ) : 0 < guessProb η 2 := by
  rw [binary_guess]
  positivity

omit [Fintype ι] in
theorem full_secret {M : (ι → Fin k → Bool) → Measure Ω} (hp : UserSecretDP η M) :
    SecretDP η 0 (M ∘ full k) := by
  intro u i a S hS
  have eq : full k (update u i a) = update (full k u) i (fun _ => a) := by
    funext l j
    by_cases h : l = i <;> simp [full, h]
  rw [comp_apply, comp_apply, eq, add_zero]
  exact hp _ _ _ _ hS

private def turnBit (i : ι) (u : ι → Bool) := update u i (!(u i))

omit [Fintype ι] in
private lemma turnBit_inv (i : ι) : Involutive (turnBit i) := by
  intro u
  simp [turnBit, update_idem]

private def agreesOn (G : Ω → ι → Bool) (S : Finset ι) (u : ι → Bool) : Set Ω :=
  {ω | ∀ j ∈ S, G ω j = u j}

omit [DecidableEq ι] in
private lemma agreesOn_meas (G : Ω → ι → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (S : Finset ι) (u : ι → Bool) : MeasurableSet (agreesOn G S u) := by
  change MeasurableSet (G ⁻¹' {g | ∀ j ∈ S, g j = u j})
  rw [← Set.biUnion_preimage_singleton]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite _) fun g _ => hG g

private def meanCorrect (M : (ι → Fin k → Bool) → Measure Ω)
    (G : Ω → ι → Bool) (S : Finset ι) :=
  (∑ u, (M (full k u)).real (agreesOn G S u)) / Fintype.card (ι → Bool)

variable (M : (ι → Fin k → Bool) → Measure Ω) [∀ x, IsProbabilityMeasure (M x)]
  (G : Ω → ι → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))

omit [∀ x, IsProbabilityMeasure (M x)] in
private lemma meanCorrect_all : blockPower M G = meanCorrect M G univ := by
  simp [blockPower_eq, meanCorrect, agreesOn, Set.preimage, funext_iff]

include hG in
private lemma patient_step (hp : SecretDP η 0 (M ∘ full k)) (S : Finset ι) {i : ι}
    (hi : i ∉ S) :
    meanCorrect M G (insert i S) ≤ guessProb η 2 * meanCorrect M G S := by
  let A := agreesOn G (insert i S)
  let p := fun u => (M (full k u)).real (A u)
  let q := fun u => (M (full k u)).real (agreesOn G S u)
  have partition (u : ι → Bool) : p u + (M (full k u)).real (A (turnBit i u)) = q u := by
    have ev (v : ι → Bool) (ω : Ω) : ω ∈ A v ↔ G ω i = v i ∧ ω ∈ agreesOn G S v := by
      simp [A, agreesOn]
    have same : agreesOn G S (turnBit i u) = agreesOn G S u := by
      ext ω
      simp only [agreesOn, Set.mem_ofPred_eq, turnBit]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [update_of_ne (show j ≠ i by grind)]
    have dis : Disjoint (A u) (A (turnBit i u)) := by
      rw [Set.disjoint_left]
      intro ω h h'
      simpa [turnBit, (ev _ _ |>.mp h).1] using (ev _ _ |>.mp h').1
    have union : A u ∪ A (turnBit i u) = agreesOn G S u := by
      ext ω
      rw [Set.mem_union, ev, ev, same]
      cases hu : u i <;> cases G ω i <;> simp [turnBit, hu]
    unfold p q
    rw [← measureReal_union (μ := M (full k u)) dis (agreesOn_meas G hG _ _), union]
  have step (u : ι → Bool) : p (turnBit i u) ≤ exp η * (q u - p u) := by
    rw [← partition, add_sub_cancel_left]
    have h := hp (turnBit i u) i (!(turnBit i u i)) (A (turnBit i u))
      (agreesOn_meas G hG _ _)
    rw [show update (turnBit i u) i _ = u from turnBit_inv i u, add_zero] at h
    exact h
  have h := sum_le_sum (s := univ) fun u _ => step u
  have reindex : ∑ u, p (turnBit i u) = ∑ u, p u := Equiv.sum_comp (turnBit_inv i).toPerm p
  rw [reindex, ← mul_sum, sum_sub_distrib] at h
  change (∑ u, p u) / _ ≤ guessProb η 2 * ((∑ u, q u) / _)
  rw [binary_guess, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

include hG in
private lemma patient_drop (hp : SecretDP η 0 (M ∘ full k)) (S T : Finset ι)
    (hd : Disjoint S T) :
    meanCorrect M G (S ∪ T) ≤ guessProb η 2 ^ #S * meanCorrect M G T := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (patient_step M G hG hp _ (notMem_union.mpr ⟨hi, hd.1⟩)).trans
      (mul_le_mul_of_nonneg_left (ih hd.2) (binary_pos _).le)

include hG in
/-- Patient privacy alone controls the probability of getting every bit right. -/
theorem patient_upper (hp : UserSecretDP η M) :
    blockPower M G ≤ guessProb η 2 ^ Fintype.card ι := by
  have h := patient_drop M G hG (full_secret hp) univ ∅ (by simp)
  have hc : meanCorrect M G ∅ = 1 := by
    simp [meanCorrect, agreesOn]
  rw [meanCorrect_all]
  simpa [hc] using h

private lemma path_cost (hE : 0 < E) (p q : ℕ → ℝ)
    (hs : ∀ t < k, q (t+1) ≤ E * q t ∧ p t ≤ E * p (t+1))
    (ht : ∀ t, p t + q t = 1) : p 0 + q k ≤ 2 * copyAccuracy k E := by
  have walk (m : ℕ) (hm : m ≤ k) :
      q m ≤ E^m * q 0 ∧ p (k-m) ≤ E^m * p k := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have s := (hs (k-(m+1)) (by omega)).2
      rw [show k-(m+1)+1 = k-m by omega] at s
      rw [pow_succ', mul_assoc, mul_assoc]
      exact ⟨(hs m hm).1.trans (mul_le_mul_of_nonneg_left a hE.le),
        s.trans (mul_le_mul_of_nonneg_left b hE.le)⟩
  let m := k / 2
  obtain ⟨a,b⟩ := walk m (by unfold m; omega)
  suffices h : 2 / copyScale k E ≤ q 0 + p k by
    unfold copyAccuracy
    simp only [div_eq_mul_inv] at h ⊢
    linarith [ht 0, ht k]
  change 2 / ((if k % 2 = 0 then 2 else 1 + E) * E ^ m) ≤ _
  split_ifs with he
  · rw [show k-m = m by unfold m; omega] at b
    rw [div_le_iff₀ (by positivity)]
    linarith [ht m]
  · rw [show k-m = m+1 by unfold m; omega] at b
    obtain ⟨s,t⟩ := hs m (by unfold m; omega)
    have mid : 2 ≤ (1+E) * (q m + p (m+1)) := by linarith [ht m, ht (m+1)]
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (add_le_add a b) (show 0 ≤ 1+E by positivity)]

omit [Fintype ι] in
private lemma flipSlot_twice (x : ι → Fin k → Bool) (i : ι) (j : Fin k) :
    flipSlot (flipSlot x i j) i j = x := by
  simp [flipSlot, update_idem]

omit [Fintype ι] in
private lemma record_pair (hr : RecordSecretDP ε M) (i : ι) (u : ι → Bool)
    (A : Set Ω) (hA : MeasurableSet A) :
    (M (full k u)).real A + (M (full k (turnBit i u))).real Aᶜ ≤
      2 * copyAccuracy k (exp ε) := by
  let x (t : ℕ) := update (full k u) i (fun j => if j.val < t then !(u i) else u i)
  have x0 : x 0 = full k u := by
    simp [x]
    rfl
  have xk : x k = full k (turnBit i u) := by
    funext l j
    by_cases h : l = i <;> simp [x, turnBit, full, h, j.isLt]
  have step (t : ℕ) (ht : t < k) : flipSlot (x t) i ⟨t,ht⟩ = x (t+1) := by
    funext l j
    by_cases h : l = i
    · subst l
      by_cases e : j = ⟨t,ht⟩
      · subst j
        simp [flipSlot, x]
      · have ne : j.val ≠ t := fun he => e (Fin.ext he)
        simp [flipSlot, x, update_of_ne e, show j.val < t+1 ↔ j.val < t by omega]
    · simp [flipSlot, x, h]
  rw [← x0, ← xk]
  refine path_cost (exp_pos ε) (fun t => (M (x t)).real A)
    (fun t => (M (x t)).real Aᶜ) (fun t ht => ?_) (fun t => ?_)
  · have s := hr (x t) i ⟨t,ht⟩ A hA
    have r := hr (flipSlot (x t) i ⟨t,ht⟩) i ⟨t,ht⟩ Aᶜ hA.compl
    rw [flipSlot_twice, step] at r
    rw [step] at s
    exact ⟨r,s⟩
  · simp [measureReal_add_measureReal_compl hA]

include hG in
private lemma record_single (hr : RecordSecretDP ε M) (i : ι) :
    meanCorrect M G {i} ≤ copyAccuracy k (exp ε) := by
  let f := fun u => (M (full k u)).real (agreesOn G {i} u)
  have pair (u : ι → Bool) : f u + f (turnBit i u) ≤ 2 * copyAccuracy k (exp ε) := by
    have eq : agreesOn G {i} (turnBit i u) = (agreesOn G {i} u)ᶜ := by
      ext ω
      cases hu : u i <;> cases hg : G ω i <;> simp [agreesOn, turnBit, hu, hg]
    unfold f
    rw [eq]
    exact record_pair M hr i u _ (agreesOn_meas G hG _ _)
  have h := sum_le_sum (s := univ) fun u _ => pair u
  have reindex : ∑ u, f (turnBit i u) = ∑ u, f u := Equiv.sum_comp (turnBit_inv i).toPerm f
  rw [sum_add_distrib, reindex, sum_const, card_univ, nsmul_eq_mul] at h
  change (∑ u, f u) / (Fintype.card (ι → Bool) : ℝ) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith

include hG in
/-- The patient comparison can be restricted to the audit inputs. -/
theorem endpoint_cut (hn : 1 ≤ Fintype.card ι) (hr : RecordSecretDP ε M)
    (hp : SecretDP η 0 (M ∘ full k)) :
    blockPower M G ≤ guessProb η 2 ^ (Fintype.card ι - 1) * copyAccuracy k (exp ε) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  have h := patient_drop M G hG hp (univ.erase i) {i} (by simp)
  rw [union_singleton, insert_erase (mem_univ i), card_erase_of_mem (mem_univ i), card_univ] at h
  rw [meanCorrect_all]
  exact h.trans (mul_le_mul_of_nonneg_left (record_single M G hG hr i)
    (pow_nonneg (binary_pos _).le _))

include hG in
/-- Apply patient privacy to all but one bit, then use record privacy for the last bit. -/
theorem record_patient_cut (hn : 1 ≤ Fintype.card ι) (hr : RecordSecretDP ε M)
    (hp : UserSecretDP η M) :
    blockPower M G ≤ guessProb η 2 ^ (Fintype.card ι - 1) * copyAccuracy k (exp ε) :=
  endpoint_cut M G hG hn hr (full_secret hp)

private lemma scale_pos (k : ℕ) (hE : 0 < E) : 0 < copyScale k E := by
  unfold copyScale
  split <;> positivity

/-- Above the threshold the cut is strictly smaller than the patient bound. -/
theorem cut_strict {n : ℕ} (hn : 1 ≤ n) (h : copyScale k (exp ε) - 1 < exp η) :
    guessProb η 2 ^ (n-1) * copyAccuracy k (exp ε) < guessProb η 2 ^ n := by
  have hlt : copyAccuracy k (exp ε) < guessProb η 2 := by
    rw [binary_guess, copyAccuracy, one_sub_div (scale_pos k (exp_pos ε)).ne',
      div_lt_div_iff₀ (scale_pos k (exp_pos ε)) (by positivity)]
    linarith
  exact (mul_lt_mul_of_pos_left hlt (pow_pos (binary_pos η) (n-1))).trans_eq
    (by rw [← pow_succ, Nat.sub_add_cancel hn])

/-- Six patients with two slots each, at a test level of five percent. -/
theorem six_patients :
    guessProb (log (31/20)) 2 ^ 5 * copyAccuracy 2 (5/4) = 28629151/575042085 ∧
    (28629151 : ℝ)/575042085 < 1/20 ∧ (1 : ℝ)/20 < guessProb (log (31/20)) 2 ^ 6 := by
  norm_num [binary_guess, exp_log, copyAccuracy, copyScale]

/-! ## A channel on a block -/

private def lowVote (E H : ℝ) (t : ℕ) := min (E^t / (1+H)) (1/2)

private def vote (k : ℕ) (E H : ℝ) (t : ℕ) :=
  if 2*t ≤ k then lowVote E H t else 1 - lowVote E H (k-t)

private lemma low_half (E H : ℝ) (t : ℕ) : lowVote E H t ≤ 1/2 := min_le_right _ _

private lemma low_vote_step (hE : 1 ≤ E) (hH : 1 ≤ H) (t : ℕ) :
    lowVote E H t ≤ lowVote E H (t+1) ∧
    lowVote E H (t+1) ≤ E * lowVote E H t ∧
    1 - lowVote E H t ≤ E * (1 - lowVote E H (t+1)) := by
  have ep : 0 < E := by linarith
  have hp : 0 < 1+H := by linarith
  have grow : lowVote E H (t+1) ≤ E * lowVote E H t := by
    unfold lowVote
    rw [mul_min_of_nonneg _ _ ep.le, pow_succ', mul_div_assoc]
    exact min_le_min le_rfl (by linarith)
  refine ⟨min_le_min (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hE (Nat.le_succ t)) hp.le) le_rfl, grow, ?_⟩
  apply le_of_mul_le_mul_left _ ep
  have hs := mul_le_mul_of_nonneg_left (low_half E H (t+1))
    (show 0 ≤ E^2 - 1 by nlinarith)
  nlinarith only [hs, grow, sq_nonneg (E-1)]

private lemma vote_sum (hH : 1 ≤ H) (h : H ≤ copyScale k E - 1) {t : ℕ} (ht : t ≤ k) :
    vote k E H t + vote k E H (k-t) = 1 := by
  unfold vote
  rw [Nat.sub_sub_self ht]
  split_ifs with a b b
  · have ht' : k-t = t := by omega
    have eq : lowVote E H t = 1/2 := by
      unfold copyScale at h
      rw [ite_eq_left (by omega), show k/2 = t by omega] at h
      exact min_eq_right ((le_div_iff₀ (by linarith : 0 < 1+H)).mpr (by linarith))
    rw [ht', eq]
    norm_num
  · ring
  · ring
  · omega

private lemma vote_step (hE : 1 ≤ E) (hH : 1 ≤ H) (h : H ≤ copyScale k E - 1)
    {t : ℕ} (ht : t < k) :
    vote k E H t ≤ vote k E H (t+1) ∧ vote k E H (t+1) ≤ E * vote k E H t := by
  by_cases a : 2*(t+1) ≤ k
  · simp only [vote, ite_eq_left a, ite_eq_left (show 2*t ≤ k by omega)]
    exact ⟨(low_vote_step hE hH t).1, (low_vote_step hE hH t).2.1⟩
  by_cases b : 2*t ≥ k
  · have l := vote_sum hH h ht.le
    have r := vote_sum hH h ht
    have he : k-t = k-(t+1)+1 := by omega
    rw [show vote k E H (k-t) = lowVote E H (k-t) from ite_eq_left (by omega), he] at l
    rw [show vote k E H (k-(t+1)) = lowVote E H (k-(t+1)) from ite_eq_left (by omega)] at r
    obtain ⟨lt', -, gt'⟩ := low_vote_step hE hH (k-(t+1))
    rw [show vote k E H t = 1 - lowVote E H (k-(t+1)+1) by linarith,
      show vote k E H (t+1) = 1 - lowVote E H (k-(t+1)) by linarith]
    exact ⟨by linarith, gt'⟩
  have he : k-(t+1) = t := by omega
  simp only [vote, ite_eq_right a, ite_eq_left (show 2*t ≤ k by omega), he]
  unfold copyScale at h
  rw [ite_eq_right (by omega), show k/2 = t by omega] at h
  have lower : 1 / (1+E) ≤ lowVote E H t := by
    apply le_min
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  rw [div_le_iff₀ (by linarith)] at lower
  constructor <;> linarith [low_half E H t]

private lemma vote_bounds (hE : 1 ≤ E) (hH : 1 ≤ H) (t : ℕ) :
    1 / (1+H) ≤ vote k E H t ∧ vote k E H t ≤ H / (1+H) := by
  have hp : 0 < 1+H := by linarith
  have a (s : ℕ) : 1 / (1+H) ≤ lowVote E H s :=
    le_min (div_le_div_of_nonneg_right (one_le_pow₀ hE) hp.le)
      ((div_le_iff₀ hp).mpr (by linarith))
  have b : 1 / (1+H) + H / (1+H) = 1 := by rw [← add_div, div_self hp.ne']
  unfold vote
  split
  · exact ⟨a _, by linarith [a t, low_half E H t]⟩
  · constructor <;> linarith [a (k-t), low_half E H (k-t)]

private def matchesBit (b : Fin k → Bool) (g : Bool) :=
  #(univ.filter fun j => b j = g)

private lemma matches_le (b : Fin k → Bool) (g : Bool) : matchesBit b g ≤ k :=
  (card_filter_le _ _).trans_eq (by simp)

private lemma matches_update (b : Fin k → Bool) (j : Fin k) (v g : Bool) :
    matchesBit (update b j v) g ≤ matchesBit b g + 1 := by
  refine le_trans (card_le_card (t := insert j (univ.filter fun l => b l = g)) ?_)
    (card_insert_le _ _)
  intro l hl
  by_cases ne : l = j
  · simp [ne]
  · simpa [ne] using hl

private lemma vote_record (hE : 1 ≤ E) (hH : 1 ≤ H) (h : H ≤ copyScale k E - 1)
    (b : Fin k → Bool) (j : Fin k) (g : Bool) :
    vote k E H (matchesBit b g) ≤ E * vote k E H (matchesBit (update b j (!b j)) g) := by
  let d := update b j (!b j)
  have a : matchesBit d g ≤ matchesBit b g + 1 := matches_update b j _ g
  have c : matchesBit b g ≤ matchesBit d g + 1 := by
    simpa [d, update_idem] using matches_update d j (b j) g
  change _ ≤ E * vote k E H (matchesBit d g)
  have d0 := matches_le d g
  have b0 := matches_le b g
  by_cases lt : matchesBit d g < matchesBit b g
  · rw [show matchesBit b g = matchesBit d g + 1 by omega]
    exact (vote_step hE hH h (lt.trans_le b0)).2
  have hp : 0 < H := by linarith
  have pos : 0 ≤ vote k E H (matchesBit d g) :=
    (show 0 ≤ 1/(1+H) by positivity).trans (vote_bounds hE hH _).1
  refine le_trans ?_ (le_mul_of_one_le_left pos hE)
  by_cases eq : matchesBit d g = matchesBit b g
  · rw [eq]
  · rw [show matchesBit d g = matchesBit b g + 1 by omega]
    exact (vote_step hE hH h (by omega)).1

private lemma matches_total (b : Fin k → Bool) :
    matchesBit b true + matchesBit b false = k := by
  simpa [matchesBit] using card_filter_add_card_filter_not
    (s := univ) (fun j => b j = true)

/-! ## Attainment on the full cube -/

/-- Success probabilities of the mechanisms with both guarantees that release a guess vector. -/
def jointPowers (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (ε η : ℝ) : Set ℝ :=
  letI : MeasurableSpace (ι → Bool) := ⊤
  {p | ∃ N : (ι → Fin k → Bool) → Measure (ι → Bool),
    (∀ x, IsProbabilityMeasure (N x)) ∧ RecordSecretDP ε N ∧ UserSecretDP η N ∧
    blockPower N id = p}

include hG in
/-- Every output space gives values in this same set by releasing the guesses. -/
theorem blockPower_mem (hr : RecordSecretDP ε M) (hp : UserSecretDP η M) :
    blockPower M G ∈ jointPowers ι k ε η := by
  let _ : MeasurableSpace (ι → Bool) := ⊤
  have hg : Measurable G := by
    intro S _
    rw [← Set.biUnion_preimage_singleton]
    exact Set.Finite.measurableSet_biUnion (Set.toFinite _) fun g _ => hG g
  have eq (x : ι → Fin k → Bool) (S : Set (ι → Bool)) :
      ((M x).map G).real S = (M x).real (G ⁻¹' S) := by
    rw [measureReal_def, Measure.map_apply hg (show MeasurableSet S from trivial)]
    rfl
  refine ⟨fun x => (M x).map G, fun x =>
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · intro x i j S hS
    rw [eq, eq]
    exact hr x i j _ (hg hS)
  · intro x i b S hS
    rw [eq, eq]
    exact hp x i b _ (hg hS)
  · simp [blockPower_eq, eq]

private lemma discrete_row {w : (ι → Bool) → ℝ} (hw : ∀ g, 0 ≤ w g)
    (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    letI : MeasurableSpace (ι → Bool) := ⊤
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  let _ : MeasurableSpace (ι → Bool) := ⊤
  have : DiscreteMeasurableSpace (ι → Bool) := ⟨fun _ => trivial⟩
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

private lemma realize_rows (w : (ι → Fin k → Bool) → (ι → Bool) → ℝ) {p : ℝ}
    (h0 : ∀ x g, 0 ≤ w x g) (h1 : ∀ x, ∑ g, w x g = 1)
    (hr : ∀ x i j g, w x g ≤ exp ε * w (flipSlot x i j) g)
    (hp : ∀ x i b g, w x g ≤ exp η * w (update x i b) g)
    (hc : ∀ u, w (full k u) u = p) : p ∈ jointPowers ι k ε η := by
  classical
  let _ : MeasurableSpace (ι → Bool) := ⊤
  let N : (ι → Fin k → Bool) → Measure (ι → Bool) :=
    fun x => ∑ g, ENNReal.ofReal (w x g) • Measure.dirac g
  have eq : ∀ x S, (N x).real S = ∑ g, if g ∈ S then w x g else 0 :=
    fun x S => discrete_row (h0 x) S
  refine ⟨N, fun x => ⟨?_⟩, ?_, ?_, ?_⟩
  · unfold N
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 x g, h1, ENNReal.ofReal_one]
  · intro x i j S _
    rw [eq, eq, ← sum_filter, ← sum_filter, mul_sum]
    exact sum_le_sum fun g _ => hr x i j g
  · intro x i b S _
    rw [eq, eq, ← sum_filter, ← sum_filter, mul_sum]
    exact sum_le_sum fun g _ => hp x i b g
  · have e (u : ι → Bool) : (N (full k u)).real (id ⁻¹' {u}) = p := by
      rw [eq]
      simp [hc]
    rw [blockPower_eq]
    simp only [e, sum_const, card_univ, nsmul_eq_mul]
    field_simp

private lemma product_change (f : (Fin k → Bool) → Bool → ℝ) (h0 : ∀ b g, 0 ≤ f b g)
    (x : ι → Fin k → Bool) (i : ι) (b : Fin k → Bool) (g : ι → Bool)
    (h : f (x i) (g i) ≤ H * f b (g i)) :
    ∏ l, f (x l) (g l) ≤ H * ∏ l, f (update x i b l) (g l) := by
  have e : ∏ l ∈ univ.erase i, f (update x i b l) (g l) =
      ∏ l ∈ univ.erase i, f (x l) (g l) :=
    prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ
    (fun l => f (update x i b l) (g l)) (mem_univ i), e, update_self, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun l _ => h0 _ _)

private lemma product_votes (hk : 1 ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : exp η ≤ copyScale k (exp ε) - 1) :
    guessProb η 2 ^ Fintype.card ι ∈ jointPowers ι k ε η := by
  let f := fun (b : Fin k → Bool) g => vote k (exp ε) (exp η) (matchesBit b g)
  have hf (b : Fin k → Bool) (g : Bool) :
      1 / (1+exp η) ≤ f b g ∧ f b g ≤ exp η / (1+exp η) :=
    vote_bounds (one_le_exp hε) (one_le_exp hη) _
  have h0 (b : Fin k → Bool) (g : Bool) : 0 ≤ f b g :=
    (show 0 ≤ 1/(1+exp η) by positivity).trans (hf b g).1
  refine realize_rows (fun x g => ∏ i, f (x i) (g i))
    (fun _ _ => prod_nonneg fun _ _ => h0 _ _) ?_ ?_ ?_ ?_
  · intro x
    rw [← Fintype.prod_sum fun i g => f (x i) g]
    refine prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    have s := vote_sum (one_le_exp hη) h (matches_le (x i) true)
    rw [show k - matchesBit (x i) true = matchesBit (x i) false by
      have := matches_total (x i)
      omega] at s
    exact s
  · intro x i j g
    exact product_change f h0 x i _ g (vote_record (one_le_exp hε) (one_le_exp hη) h _ j _)
  · intro x i b g
    refine product_change f h0 x i b g ((hf _ _).2.trans ?_)
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left (hf b (g i)).1 (exp_pos η).le
  · intro u
    have e : vote k (exp ε) (exp η) k = guessProb η 2 := by
      rw [vote, ite_eq_right (by omega), Nat.sub_self, lowVote, pow_zero,
        min_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith [one_le_exp hη])),
        binary_guess]
      field_simp
      ring
    simp [f, matchesBit, full, e]

/-- The patient ceiling is attained on the full cube with the same factor for each slot. -/
theorem patient_block_attained (hk : 1 ≤ k) (hη : 0 ≤ η) :
    guessProb η 2 ^ Fintype.card ι ∈ jointPowers ι k η η := by
  apply product_votes hk hη hη
  unfold copyScale
  split
  · have he := pow_le_pow_right₀ (one_le_exp hη) (show 1 ≤ k/2 by omega)
    rw [pow_one] at he
    linarith [one_le_exp hη]
  · linarith [le_mul_of_one_le_right (show 0 ≤ 1+exp η by positivity)
      (one_le_pow₀ (one_le_exp hη) : 1 ≤ exp η ^ (k/2))]

/-- The patient ceiling is the greatest joint power exactly in the stated range. -/
theorem ceiling_iff (hn : 1 ≤ Fintype.card ι) (hk : 1 ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsGreatest (jointPowers ι k ε η) (guessProb η 2 ^ Fintype.card ι) ↔
      exp η ≤ copyScale k (exp ε) - 1 := by
  let _ : MeasurableSpace (ι → Bool) := ⊤
  constructor
  · rintro ⟨⟨N, hN, hr, hp, e⟩, _⟩
    by_contra! h
    exact (record_patient_cut N id (fun _ => trivial) hn hr hp).not_gt
      (by rw [e]; exact cut_strict hn h)
  · refine fun h => ⟨product_votes hk hε hη h, ?_⟩
    rintro _ ⟨N, hN, _, hp, rfl⟩
    exact patient_upper N id (fun _ => trivial) hp

/-! ## Two patients and two slots -/

/-- Two bounds from the four full inputs and four inputs with one partial block. -/
def recordTwo (E : ℝ) := min (E*(2*E-1)/(2*(E^2+1))) (1 - 3/(4*E))

/-- The least of the patient bound, the cut and the record bound. -/
def pairValue (ε η : ℝ) :=
  min (guessProb η 2 ^ 2) (min (guessProb η 2 * copyAccuracy 2 (exp ε)) (recordTwo (exp ε)))

private def duo {α : Type*} (a b : α) (i : Bool) := if i then b else a

private lemma sum_duo (f : (Bool → Bool) → ℝ) :
    ∑ g, f g = ∑ a, ∑ b, f (duo a b) := by
  rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm f, Fintype.sum_prod_type]
  rfl

private lemma sum_bit (f : Bool → ℝ) (a : Bool) : ∑ b, f b = f a + f (!a) := by
  cases a <;> simp [add_comm]

private lemma corner_cost (hE : 0 < E) (F : Bool → Bool → ℝ) (A B : Bool → ℝ)
    (ha : ∀ i j, F i j ≤ E * A j ∧ A j ≤ E * F i j)
    (hb : ∀ i j, F i j ≤ E * B i ∧ B i ≤ E * F i j)
    (i j : Bool) :
    let loss := (∑ l, ∑ r, F l r) - F i j
    let edges := (∑ r, A r) + ∑ l, B l
    2 * F i j + E * edges ≤ 2 * E^2 * loss ∧ 3 * edges ≤ 4 * E * loss := by
  dsimp only
  rw [sum_bit A j, sum_bit B i, sum_bit _ i, sum_bit (F i) j, sum_bit (F (!i)) j]
  have h1 := (ha (!i) j).2
  have h2 := (hb i (!j)).2
  have h3 := (ha (!i) (!j)).2
  have h4 := (hb (!i) (!j)).2
  constructor
  · have hs : 2*A j + 2*B i + A (!j) + B (!i) ≤
        2*E * (F (!i) j + F i (!j) + F (!i) (!j)) := by linarith
    linarith only [(ha i j).1, (hb i j).1, mul_le_mul_of_nonneg_left hs hE.le]
  · linarith [(ha i (!j)).2, (hb (!i) j).2]

private def middleSlots : Fin 2 → Bool := duo true false ∘ fun j => decide (j.val = 1)

private lemma middle_left (a b : Bool) :
    flipSlot (full 2 (duo a b)) false (if a then 1 else 0) =
      duo middleSlots (fun _ => b) := by
  funext i j
  cases i <;> cases a <;> fin_cases j <;> rfl

private lemma middle_right (a b : Bool) :
    flipSlot (full 2 (duo a b)) true (if b then 1 else 0) =
      duo (fun _ => a) middleSlots := by
  funext i j
  cases i <;> cases b <;> fin_cases j <;> rfl

theorem record_two_upper (N : (Bool → Fin 2 → Bool) → Measure Ω)
    [∀ x, IsProbabilityMeasure (N x)] (hr : RecordSecretDP ε N)
    (F : Ω → Bool → Bool) (hf : ∀ g, MeasurableSet (F ⁻¹' {g})) :
    blockPower N F ≤ recordTwo (exp ε) := by
  let w := fun x g => (N x).real (F ⁻¹' {g})
  let p := fun g => w (full 2 g) g
  let loss := fun g => (∑ i, ∑ j, w (full 2 (duo i j)) g) - p g
  let edges := fun g => (∑ j, w (duo middleSlots (fun _ => j)) g) +
    ∑ i, w (duo (fun _ => i) middleSlots) g
  have row (x : Bool → Fin 2 → Bool) : ∑ g, w x g = 1 := by
    unfold w
    rw [sum_measureReal_preimage_singleton (μ := N x) univ (fun g _ => hf g)]
    simp
  have sl : ∑ g, loss g = 4 - ∑ g, p g := by
    unfold loss
    rw [sum_sub_distrib, sum_comm]
    simp_rw [sum_comm (f := fun g j => w (full 2 (duo _ j)) g)]
    norm_num [row]
  have se : ∑ g, edges g = 4 := by
    unfold edges
    rw [sum_add_distrib, sum_comm, sum_comm (f := fun g i => w (duo (fun _ => i) middleSlots) g)]
    norm_num [row]
  have cost (g : Bool → Bool) :
      2 * p g + exp ε * edges g ≤ 2 * exp ε ^ 2 * loss g ∧
      3 * edges g ≤ 4 * exp ε * loss g := by
    have step (x : Bool → Fin 2 → Bool) (i : Bool) (j : Fin 2) :
        w x g ≤ exp ε * w (flipSlot x i j) g ∧ w (flipSlot x i j) g ≤ exp ε * w x g := by
      refine ⟨hr _ _ _ _ (hf g), ?_⟩
      have r := hr (flipSlot x i j) i j _ (hf g)
      rw [flipSlot_twice] at r
      exact r
    have eq : duo (g false) (g true) = g := by funext i; cases i <;> rfl
    have h := corner_cost (exp_pos ε) (fun i j => w (full 2 (duo i j)) g)
      (fun j => w (duo middleSlots (fun _ => j)) g)
      (fun i => w (duo (fun _ => i) middleSlots) g)
      (fun i j => by rw [← middle_left i j]; exact step _ _ _)
      (fun i j => by rw [← middle_right i j]; exact step _ _ _) (g false) (g true)
    dsimp only at h
    rw [eq] at h
    exact h
  have a := sum_le_sum (s := univ) fun g _ => (cost g).1
  have b := sum_le_sum (s := univ) fun g _ => (cost g).2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, se, sl] at a
  rw [← mul_sum, ← mul_sum, se, sl] at b
  have ep := exp_pos ε
  rw [blockPower_eq, Fintype.card_fun, Fintype.card_bool]
  change (∑ g, p g) / ((2^2 : ℕ) : ℝ) ≤ _
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  apply le_min
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith

/-! ### A distribution indexed by the two distances to a guess -/

private def pairCell (E H y z : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => H*y
  | 0, 1 => E*y
  | 0, _ => y
  | 1, 0 => E*y
  | 1, 1 => 1/4
  | 1, _ => E*z
  | _, 0 => y
  | _, 1 => E*z
  | _, _ => z

private lemma cell_sym (E H y z : ℝ) {i j : ℕ} (a : i ≤ 2) (b : j ≤ 2) :
    pairCell E H y z i j = pairCell E H y z j i := by
  interval_cases i <;> interval_cases j <;> rfl

private def validRow (E H : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ 2 → j ≤ 2 → 0 ≤ f i ∧ f i ≤ H * f j ∧
    (i ≤ j+1 → j ≤ i+1 → f i ≤ E * f j)

private lemma row_test (hE : 1 ≤ E) (he : E ≤ H) (f : ℕ → ℝ)
    (a : 0 ≤ f 0) (b : 0 ≤ f 1) (c : 0 ≤ f 2)
    (ab : f 0 ≤ E * f 1) (ba : f 1 ≤ E * f 0)
    (bc : f 1 ≤ E * f 2) (cb : f 2 ≤ E * f 1)
    (ac : f 0 ≤ H * f 2) (ca : f 2 ≤ H * f 0) : validRow E H f := by
  have pos (i : ℕ) (hi : i ≤ 2) : 0 ≤ f i := by interval_cases i <;> assumption
  intro i j hi hj
  have near (l : i ≤ j+1) (r : j ≤ i+1) : f i ≤ E * f j := by
    have self := le_mul_of_one_le_left (pos j hj) hE
    interval_cases i <;> interval_cases j <;> first | assumption | omega
  refine ⟨pos i hi, ?_, near⟩
  by_cases h : i ≤ j+1 ∧ j ≤ i+1
  · exact (near h.1 h.2).trans (mul_le_mul_of_nonneg_right he (pos j hj))
  rcases show (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ac
  · exact ca

private lemma cell_rows (hE : 1 ≤ E) (hl : 2*E-1 ≤ H) (hu : H ≤ E^2)
    {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hzy : z ≤ y) (hyz : y ≤ H*z)
    (hyl : 1/4 ≤ E*y) (hyu : y ≤ 1/4) (hzl : 1/4 ≤ E^2*z)
    {i : ℕ} (hi : i ≤ 2) : validRow E H (pairCell E H y z i) := by
  have he : E ≤ H := by linarith
  have hH := hE.trans he
  have ep : 0 < E := by linarith
  have hp : 0 < H := by linarith
  have yE := le_mul_of_one_le_left hy hE
  have zE := le_mul_of_one_le_left hz hE
  have yH := le_mul_of_one_le_left hy hH
  have zH := le_mul_of_one_le_left hz hH
  have ey := mul_le_mul_of_nonneg_left hzy ep.le
  have y2 := mul_le_mul_of_nonneg_left yE ep.le
  have z2 := mul_le_mul_of_nonneg_left zE ep.le
  have eH := mul_le_mul_of_nonneg_left hyz ep.le
  have eyH := le_mul_of_one_le_left (mul_nonneg ep.le hy) hH
  interval_cases i
  · apply row_test hE he
    all_goals norm_num [pairCell]
    all_goals nlinarith [mul_le_mul_of_nonneg_right hu hy,
      mul_le_mul_of_nonneg_left yH ep.le, mul_le_mul_of_nonneg_left yH hp.le]
  · apply row_test hE he
    all_goals norm_num [pairCell]
    all_goals nlinarith [mul_le_mul_of_nonneg_left hyu ep.le]
  · apply row_test hE he
    all_goals norm_num [pairCell]
    all_goals nlinarith [mul_le_mul_of_nonneg_right hu hz]

private lemma cell_parameters (hE : 1 ≤ E) (hl : 2*E-1 ≤ H)
    (hu : H ≤ min (E^2) (4*E-3)) :
    ∃ y z, H*y = H/(1+H) * copyAccuracy 2 E ∧
      H*y+2*y+z = 1 ∧ 2*(E*y+E*z) = 1 ∧
      ∀ i ≤ 2, validRow E H (pairCell E H y z i) := by
  have ep : 0 < E := by linarith
  have hp : 0 < 1+H := by linarith
  let y := (1-1/(2*E))/(1+H)
  let z := 1/(2*E) - y
  have y0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by linarith))) hp.le
  have yn : (1+H)*y = 1-1/(2*E) := mul_div_cancel₀ _ hp.ne'
  have ys : 2*E*(1+H)*y = 2*E-1 := by
    rw [mul_assoc, yn]
    field_simp
  have zs : 2*(E*y + E*z) = 1 := by
    unfold z
    field_simp
    ring
  have yl : 1/4 ≤ E*y := by
    apply le_of_mul_le_mul_left _ hp
    linarith [(le_min_iff.mp hu).2]
  have zl : 1/4 ≤ E^2*z := by
    have t := mul_le_mul_of_nonneg_right (show 2*E ≤ 1+H by linarith)
      (mul_nonneg ep.le y0)
    linarith [congrArg (fun a => E*a) zs]
  have yu : y ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (pow_pos ep 2)
    linarith [congrArg (fun a => E*a) zs, sq_nonneg (E-1)]
  have z0 : 0 ≤ z := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ E^2*z) (pow_pos ep 2)
  have zy : z ≤ y := by apply le_of_mul_le_mul_left _ ep; linarith
  have yz : y ≤ H*z := by
    apply le_of_mul_le_mul_left _ ep
    linarith [congrArg (fun a => H*a) zs]
  refine ⟨y, z, ?_, ?_, zs, fun _ hi =>
    cell_rows hE hl (le_min_iff.mp hu).1 y0 z0 zy yz yl yu zl hi⟩
  · norm_num [copyAccuracy, copyScale, y]
    ring
  · unfold z
    linarith

private lemma cell_total {y z : ℝ} (s : H*y+2*y+z = 1) (m : 2*(E*y+E*z) = 1)
    {a b c d : ℕ} (p : a+b = 2) (q : c+d = 2) :
    let f := pairCell E H y z
    f a c + f a d + (f b c + f b d) = 1 := by
  have ha : a ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  rw [show b = 2-a by omega, show d = 2-c by omega]
  interval_cases a <;> interval_cases c <;> norm_num [pairCell] <;> linarith

private lemma pair_witness (hE : 1 ≤ exp ε) (hl : 2*exp ε-1 ≤ H)
    (hu : H ≤ min (exp ε^2) (4*exp ε-3)) (hb : H ≤ exp η) :
    H/(1+H) * copyAccuracy 2 (exp ε) ∈ jointPowers Bool 2 ε η := by
  obtain ⟨y,z,e,s,m,v⟩ := cell_parameters hE hl hu
  let d := fun (b : Fin 2 → Bool) (g : Bool) => matchesBit b (!g)
  have hd (b : Fin 2 → Bool) (g : Bool) : d b g ≤ 2 := matches_le _ _
  have total (b : Fin 2 → Bool) : d b true + d b false = 2 := by
    simpa [d, add_comm] using matches_total b
  let f := pairCell (exp ε) H y z
  have sign (a b : Fin 2 → Bool) (g l : Bool) : 0 ≤ f (d a g) (d b l) :=
    (v _ (hd a g) _ _ (hd b l) (hd b l)).1
  have recstep (a b : Fin 2 → Bool) (g l : Bool) (j : Fin 2) :
      f (d a g) (d b l) ≤ exp ε * f (d a g) (d (update b j (!b j)) l) := by
    refine (v _ (hd a g) _ _ (hd b l) (hd _ l)).2.2 ?_ (matches_update b j _ _)
    simpa [d, update_idem] using matches_update (update b j (!b j)) j (b j) (!l)
  have blockstep (a b c : Fin 2 → Bool) (g l : Bool) :
      f (d a g) (d b l) ≤ exp η * f (d a g) (d c l) :=
    (v _ (hd a g) _ _ (hd b l) (hd c l)).2.1.trans
      (mul_le_mul_of_nonneg_right hb (sign a c g l))
  let w := fun (x : Bool → Fin 2 → Bool) (g : Bool → Bool) =>
    f (d (x false) (g false)) (d (x true) (g true))
  refine realize_rows w (fun x g => sign _ _ _ _) ?_ ?_ ?_ ?_
  · intro x
    rw [sum_duo]
    simp only [Fintype.sum_bool, w, duo, Bool.false_eq_true, ite_false, ite_true]
    exact cell_total s m (total (x false)) (total (x true))
  · intro x i j g
    cases i
    · simp [w, flipSlot]
      unfold f
      rw [cell_sym _ _ _ _ (hd _ _) (hd _ _),
        cell_sym _ _ _ _ (hd (update _ _ _) _) (hd _ _)]
      exact recstep _ _ _ _ _
    · simpa [w, flipSlot] using recstep (x false) (x true) (g false) (g true) j
  · intro x i b g
    cases i
    · simp [w]
      unfold f
      rw [cell_sym _ _ _ _ (hd _ _) (hd _ _), cell_sym _ _ _ _ (hd b _) (hd _ _)]
      exact blockstep _ _ _ _ _
    · simpa [w] using blockstep (x false) (x true) b (g false) (g true)
  · intro u
    simpa [w, f, d, matchesBit, full, pairCell] using e

private lemma pair_limit (hE : 1 ≤ E) : 2*E-1 ≤ min (E^2) (4*E-3) :=
  le_min (by nlinarith [sq_nonneg (E-1)]) (by linarith)

private lemma pair_low (hE : 1 ≤ E) : copyAccuracy 2 E = (2*E-1)/(1+(2*E-1)) := by
  have ep : 0 < E := by linarith
  norm_num [copyAccuracy, copyScale]
  field_simp

private lemma pair_copy_pos (hE : 1 ≤ E) : 0 < copyAccuracy 2 E := by
  rw [pair_low hE]
  exact div_pos (by linarith) (by linarith)

private lemma pair_rate {U V : ℝ} (u : 0 < U) (v : 0 < V) :
    U/(1+U) ≤ V/(1+V) ↔ U ≤ V := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

private lemma pair_rate_min (hE : 1 ≤ E) {U V : ℝ} (u : 0 < U) (v : 0 < V) :
    let c := copyAccuracy 2 E
    min (U/(1+U)*c) (V/(1+V)*c) = min U V / (1+min U V) * c := by
  intro c
  rcases le_total U V with a | a
  · rw [min_eq_left a, min_eq_left (mul_le_mul_of_nonneg_right
      ((pair_rate u v).mpr a) (pair_copy_pos hE).le)]
  · rw [min_eq_right a, min_eq_right (mul_le_mul_of_nonneg_right
      ((pair_rate v u).mpr a) (pair_copy_pos hE).le)]

private lemma branches_two (hE : 1 ≤ E) :
    let c := copyAccuracy 2 E
    E^2/(1+E^2)*c = E*(2*E-1)/(2*(E^2+1)) ∧
    (4*E-3)/(1+(4*E-3))*c = 1-3/(4*E) := by
  have ep : 0 < E := by linarith
  dsimp only
  rw [pair_low hE, show 1+(2*E-1) = 2*E by ring, show 1+(4*E-3) = 2*(2*E-1) by ring]
  have e : 0 < 2*E-1 := by linarith
  constructor
  · field_simp
    ring
  · rw [div_mul_div_comm, one_sub_div (by positivity : 4*E ≠ 0),
      div_eq_div_iff (by positivity) (by positivity)]
    ring

private lemma pair_cap (hE : 1 ≤ E) :
    let U := min (E^2) (4*E-3)
    recordTwo E = U/(1+U) * copyAccuracy 2 E := by
  obtain ⟨a,b⟩ := branches_two hE
  have ep : 0 < E := by linarith
  unfold recordTwo
  rw [← a, ← b]
  exact pair_rate_min hE (pow_pos ep 2) (by linarith)

theorem recordTwo_eq (hE : 1 ≤ E) :
    recordTwo E = if E ≤ 3 then E*(2*E-1)/(2*(E^2+1)) else 1-3/(4*E) := by
  rw [pair_cap hE]
  split
  · rw [min_eq_left (show E^2 ≤ 4*E-3 by nlinarith)]
    exact (branches_two hE).1
  · rw [min_eq_right (show 4*E-3 ≤ E^2 by nlinarith)]
    exact (branches_two hE).2

theorem record_two_attained (hε : 0 ≤ ε) :
    recordTwo (exp ε) ∈ jointPowers Bool 2 ε (log (min (exp ε^2) (4*exp ε-3))) := by
  have he := one_le_exp hε
  have hl := pair_limit he
  rw [pair_cap he]
  exact pair_witness he hl le_rfl (exp_log (by linarith)).ge

private lemma pair_upper {p : ℝ} (h : p ∈ jointPowers Bool 2 ε η) : p ≤ pairValue ε η := by
  let _ : MeasurableSpace (Bool → Bool) := ⊤
  obtain ⟨N, hN, hr, hp, rfl⟩ := h
  have hf : ∀ g : Bool → Bool, MeasurableSet (id ⁻¹' {g}) := fun _ => trivial
  refine le_min ?_ (le_min ?_ (record_two_upper N hr id hf))
  · simpa using patient_upper N id hf hp
  · simpa using record_patient_cut N id hf (by simp) hr hp

/-- The two-patient value with two slots per patient, including an attaining channel. -/
theorem pair_greatest (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsGreatest (jointPowers Bool 2 ε η) (pairValue ε η) := by
  have he := one_le_exp hε
  have hl := pair_limit he
  refine ⟨?_, fun _ h => pair_upper h⟩
  by_cases lo : exp η ≤ 2*exp ε-1
  · have h : guessProb η 2 ^ 2 ∈ jointPowers Bool 2 ε η := by
      simpa using product_votes (ι := Bool) (k := 2) (by norm_num) hε hη
        (by simpa [copyScale] using lo)
    rw [le_antisymm (show pairValue ε η ≤ guessProb η 2 ^ 2 from min_le_left _ _) (pair_upper h)]
    exact h
  · let U := min (exp ε^2) (4*exp ε-3)
    have hu : 0 < U := by unfold U; linarith
    have h := pair_witness (η := η) he (le_min (le_of_not_ge lo) hl)
      (min_le_right _ _) (min_le_left _ _)
    suffices e : pairValue ε η ≤ min (exp η) U / (1 + min (exp η) U) * copyAccuracy 2 (exp ε) by
      rwa [le_antisymm e (pair_upper h)]
    refine (min_le_right _ _).trans ?_
    rw [binary_guess, pair_cap he]
    exact (pair_rate_min he (exp_pos η) hu).le

/-- The open interval where both single bounds strictly exceed the joint value. -/
theorem pair_strict (hε : 0 ≤ ε) (η : ℝ) :
    pairValue ε η < min (guessProb η 2 ^ 2) (recordTwo (exp ε)) ↔
      2*exp ε-1 < exp η ∧ exp η < min (exp ε^2) (4*exp ε-3) := by
  have he := one_le_exp hε
  have hl := pair_limit he
  have l : 0 < 2*exp ε-1 := by linarith
  rw [pairValue, min_left_comm, min_lt_iff, or_iff_left (lt_irrefl _), lt_min_iff,
    sq, mul_lt_mul_iff_right₀ (binary_pos η), pair_cap he, mul_lt_mul_iff_left₀ (pair_copy_pos he),
    pair_low he, binary_guess]
  simp only [← not_le, pair_rate (exp_pos η) l, pair_rate (l.trans_le hl) (exp_pos η)]

end

end DPLean.RecordPatientAudit
