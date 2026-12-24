import DPLean.Auditing.UserLevel

/-!
# User-level privacy auditing with one training run and approximate DP

**The setting.** There are `U` users (the type `υ`). Each user has `k` uniform independent secret bits. The mechanism is
`(ε, δ)`-DP for the replacement of all `k` bits of one user (`UserSecretADP`). The auditor sees the output and guesses all bits.
Fix a level `t` with `1 ≤ t ≤ k`. A user is successful if at least `t` of the `k` guesses are correct. `userSuccesses t s g` is
the number of successful users. The file `DPLean.Auditing.UserLevel` has the same model for `δ = 0`.

**The numbers.** A pattern is a vector in `{0,1}^k` that says which guesses of one user are correct. Let `m` be the number of
patterns with at least `t` correct guesses (`successSet`, `card_successSet`). Let `p = e^ε m / (e^ε m + 2^k - m)`
(`userSuccessProb`), `B = P[Bin(U, p) ≥ v]` and `b = P[Bin(U, p) = v]`. A transport moves mass from the successful patterns (mass
`2^k - m` each) to the other patterns (mass `m` each). Its cost is the sum, over the displacements `d` in `{0,1}^k`, of the largest
mass that moves from a pattern `z` to `z + d` (`transportCost`); the sum `z + d` is the bitwise sum modulo `2`. Let `s` be the smallest cost (`minTransportCost`).

**The results.** Let `1 ≤ v ≤ U`.

* `userAudit_successes_le`: `P[at least v successful users] ≤ min {1, B + (U s δ / ((2^k - m) v)) · B (1 - B) / b}`.
  `userAudit_successes_le_of_transport` is the same bound with the cost of any transport in place of `s`.
* `userAudit_successes_le_pure`: for `δ = 0` the bound is `B`, the tail of `Bin(U, p)`.
* `userAudit_successes_attained`: for `ε, δ ≥ 0` and each level `t`, a mechanism reaches the same formula with a factor `c` in
  place of `s / (2^k - m)`, if `c ≥ 0` and `c * crossCount k t d ≤ m` for each displacement `d` (`c = 0` is permitted).
* In three families the two factors are equal, so the bound is the exact maximum for each `v`: at least one correct bit
  (`userAudit_any_le`, `userAudit_any_attained`, factor `2^k - 1`); all bits correct (`userAudit_all_le`,
  `userAudit_all_attained`, factor `1`); a strict majority for `k = 2 n + 1` (`userAudit_majority_le`,
  `userAudit_majority_attained`, factor `1`). The values of `s` are `minTransportCost_one`, `minTransportCost_all` and
  `minTransportCost_majority`.
* `userAuditBound_example`: two users, two bits, `e^ε = 3`, `δ = 1/100`. Both users have both bits correct with probability at
  most `103/400`, in place of `1/4`. Both users have at least one correct bit with probability at most `8157/10000`, in place of
  `81/100`.

**One bit for each user.** The case `k = 1` is the record-level theorem of `DPLean.Auditing.OneRun`, for two values and an auditor
that guesses all secrets. The case `t = k` is that theorem with `2^k` values for each secret. `userAuditBound_eq_auditBound` shows
that the formulas agree.

**The proof.** Fix one user and a displacement `d` of the bits of this user. The DP inequality is used with a test function: a
function `h` of the number of successful users, times the transported mass from `z` to `z + d`. The sum over `d` uses only the row
sums and the column sums of the transport. The sum over the users gives an inequality for `h`, and the solution of the Stein equation
of the binomial law (from `DPLean.Auditing.OneRun`) gives the tail. The mechanism that reaches the bound starts with
independent threshold channels for the users. It mixes their joint law, with the weight `λ`, with the conditional law given at least
`v` successful users. The conditional law is in general not a product law.

**Limits.** The secret bits are uniform and independent. The level `t` and the number `v` are fixed before the audit, and the
mechanism that reaches the bound depends on them. The auditor guesses all bits; there is no abstention. For other levels the file
does not say that the bound is exact: for `k = 4` and `t = 2, 3` the factors of the upper bound and of the mechanism are different
(a numeric computation, not a theorem of this file). The upper bound can also be strictly larger than the true maximum: for one
user, `k = 4`, `t = 3`, `e^ε = 3` and `δ = 4/5` it is `25/26`, but the comparison of a secret with its bitwise complement gives
`P ≤ (e^ε + δ) / (e^ε + 1) = 19/20` (a paper computation of the review, not a theorem of this file).

**Earlier work.** Steinke, Nasr and Jagielski (arXiv 2305.08846) study the audit with one training run, for pure and
approximate DP at the record level. The bound for `δ = 0` follows easily from the proof of their Proposition 5.1.
Mahloujifar, Melis and Chaudhuri (arXiv 2410.22235), Theorem 9, is directly relevant: for approximate DP its
inequalities for subsets can be combined to the record-level Stein inequality. So the result is partly known, and the case
`t = k` is already in `DPLean.Auditing.OneRun`. We did not find the transport formula for a general level `t` of partial
correctness within one user.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

open private stein_solution binPoint_nonneg binPoint_pos binPoint_sum binTail_nonneg binTail_le_one binTail_pos dp_function
  card_mem_powersetCard real_sum_dirac from DPLean.Auditing.OneRun

variable {υ : Type*} [Fintype υ] [DecidableEq υ] {k : ℕ}

/-! ### Definitions -/

/-- `(ε, δ)`-DP for the replacement of all secret bits of one user. The definition is only the inequality for the events. -/
def UserSecretADP {Ω : Type*} [MeasurableSpace Ω] (ε δ : ℝ) (M : (υ → Fin k → Bool) → Measure Ω) : Prop :=
  ∀ s u (a : Fin k → Bool) S, MeasurableSet S → (M s).real S ≤ Real.exp ε * (M (Function.update s u a)).real S + δ

omit [Fintype υ] in
/-- For `δ = 0` the definition is the one of pure DP. -/
theorem userSecretADP_zero_iff {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} {M : (υ → Fin k → Bool) → Measure Ω} :
    UserSecretADP ε 0 M ↔ UserSecretDP ε M := by
  simp only [UserSecretADP, UserSecretDP, add_zero]

/-- The number of successful users: the users with at least `t` correct guesses. -/
def userSuccesses (t : ℕ) (s g : υ → Fin k → Bool) : ℕ := #(univ.filter fun u => t ≤ userCorrect s g u)

/-- The successful patterns of one user. A pattern `z` has `z i = true` if the guess `i` is correct. -/
def successSet (k t : ℕ) : Finset (Fin k → Bool) := univ.filter fun z => t ≤ #(univ.filter fun i => z i = true)

/-- The success probability of one user under `ε`-DP: `e^ε m / (e^ε m + 2^k - m)`, where `m` is the number of successful
patterns. -/
noncomputable def userSuccessProb (ε : ℝ) (k t : ℕ) : ℝ :=
  Real.exp ε * #(successSet k t) / (Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t)))

/-- The pattern `z` with the bits of `d` changed. -/
def flipBits (z d : Fin k → Bool) : Fin k → Bool := fun i => z i ^^ d i

/-- A transport between the successful patterns (each with the mass `2^k - m`) and the other patterns (each with the mass `m`). -/
structure IsSuccessTransport (k t : ℕ) (π : (Fin k → Bool) → (Fin k → Bool) → ℝ) : Prop where
  nonneg : ∀ z y, 0 ≤ π z y
  row : ∀ z, ∑ y, π z y = if z ∈ successSet k t then 2 ^ k - (#(successSet k t) : ℝ) else 0
  col : ∀ y, ∑ z, π z y = if y ∈ successSet k t then 0 else (#(successSet k t) : ℝ)

/-- The cost of a transport: the sum, over the displacements `d`, of the largest mass that moves by `d`. -/
noncomputable def transportCost (π : (Fin k → Bool) → (Fin k → Bool) → ℝ) : ℝ :=
  ∑ d, univ.sup' univ_nonempty fun z => π z (flipBits z d)

/-- The smallest cost of a transport (the number `s` of the module docstring). -/
noncomputable def minTransportCost (k t : ℕ) : ℝ := sInf {x | ∃ π, IsSuccessTransport k t π ∧ x = transportCost π}

/-- The bound before the cap at `1`: `B + (U c δ / v) · B (1 - B) / b`, with `B = P[Bin(U, p) ≥ v]` and `b = P[Bin(U, p) = v]`.
The formula has a meaning for `1 ≤ v ≤ U`. -/
noncomputable def userAuditBound (U v : ℕ) (p c δ : ℝ) : ℝ :=
  binTail U p v + U * c * δ / v * (binTail U p v * (1 - binTail U p v) / binPoint U p v)

/-- At `δ = 0` the bound is the tail of the binomial law. -/
theorem userAuditBound_zero (U v : ℕ) (p c : ℝ) : userAuditBound U v p c 0 = binTail U p v := by simp [userAuditBound]

/-! ### Patterns -/

private lemma flipBits_flipBits (z d : Fin k → Bool) : flipBits z (flipBits z d) = d := by
  funext i; simp [flipBits]

private lemma flipBits_flipBits_right (z d : Fin k → Bool) : flipBits (flipBits z d) d = z := by
  funext i; simp [flipBits]

private lemma sum_flipBits (z : Fin k → Bool) (f : (Fin k → Bool) → ℝ) : ∑ d, f (flipBits z d) = ∑ y, f y := by
  have h : Function.Involutive (flipBits z) := flipBits_flipBits z
  exact Equiv.sum_comp h.toPerm f

/-- The pattern of the user `u`. -/
private def pattern (s g : υ → Fin k → Bool) (u : υ) : Fin k → Bool := fun i => g u i == s u i

omit [Fintype υ] [DecidableEq υ] in
private lemma mem_successSet {t : ℕ} (s g : υ → Fin k → Bool) (u : υ) :
    pattern s g u ∈ successSet k t ↔ t ≤ userCorrect s g u := by
  simp [successSet, pattern, userCorrect]

omit [Fintype υ] in
private lemma pattern_update_self (s g : υ → Fin k → Bool) (u : υ) (d : Fin k → Bool) :
    pattern (Function.update s u (flipBits (s u) d)) g u = flipBits (pattern s g u) d := by
  funext i
  simp only [pattern, Function.update_self, flipBits]
  cases g u i <;> cases s u i <;> cases d i <;> rfl

omit [Fintype υ] in
private lemma pattern_update_of_ne (s g : υ → Fin k → Bool) {u x : υ} (a : Fin k → Bool) (h : x ≠ u) :
    pattern (Function.update s u a) g x = pattern s g x := by
  funext i
  simp [pattern, Function.update_of_ne h]

private lemma card_success_le (k t : ℕ) : (#(successSet k t) : ℝ) ≤ 2 ^ k := by
  have := card_le_univ (successSet k t)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact_mod_cast this

private lemma card_success_lt {t : ℕ} (ht : 1 ≤ t) : (#(successSet k t) : ℝ) < 2 ^ k := by
  have : #(successSet k t) < #(univ : Finset (Fin k → Bool)) := by
    refine card_lt_card ((ssubset_univ_iff).2 fun h => ?_)
    have := h ▸ mem_univ (fun _ : Fin k => false)
    simp [successSet] at this
    omega
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact_mod_cast this

private lemma card_success_pos {t : ℕ} (htk : t ≤ k) : (0 : ℝ) < #(successSet k t) := by
  have : (fun _ : Fin k => true) ∈ successSet k t := by simpa [successSet] using htk
  exact_mod_cast card_pos.2 ⟨_, this⟩

/-- The number of successful patterns is a sum of binomial coefficients. -/
theorem card_successSet (k t : ℕ) : #(successSet k t) = ∑ j ∈ Icc t k, k.choose j := by
  have hbij : Function.Bijective fun z : Fin k → Bool => univ.filter fun i => z i = true := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => ?_, by simp⟩
    funext i
    have h1 := Finset.ext_iff.1 hab i
    simp only [mem_filter, mem_univ, true_and] at h1
    exact Bool.eq_iff_iff.2 h1
  have h1 := hbij.sum_comp fun S : Finset (Fin k) => if t ≤ #S then 1 else 0
  have h2 := sum_powerset_apply_card (fun j => if t ≤ j then 1 else 0) (x := (univ : Finset (Fin k)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  rw [successSet, card_filter, h1, h2]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext j; simp only [mem_filter, mem_range, mem_Icc]; omega

private lemma successProb_pos (ε : ℝ) {t : ℕ} (htk : t ≤ k) : 0 < userSuccessProb ε k t := by
  have h1 := card_success_pos htk
  have h2 := card_success_le k t
  have h3 := mul_pos (Real.exp_pos ε) h1
  exact div_pos h3 (by linarith)

private lemma successProb_compl (ε : ℝ) {t : ℕ} (htk : t ≤ k) : 1 - userSuccessProb ε k t =
    (2 ^ k - #(successSet k t)) / (Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t))) := by
  have h1 := card_success_pos htk
  have h2 := card_success_le k t
  have h3 := mul_pos (Real.exp_pos ε) h1
  have : Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t) : ℝ) ≠ 0 := by linarith
  unfold userSuccessProb
  field_simp
  ring

private lemma successProb_lt_one (ε : ℝ) {t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) : userSuccessProb ε k t < 1 := by
  have h1 := card_success_pos htk
  have h2 := card_success_lt (k := k) ht
  have h3 := mul_pos (Real.exp_pos ε) h1
  have := successProb_compl ε htk
  have h4 : 0 < 1 - userSuccessProb ε k t := by rw [this]; exact div_pos (by linarith) (by linarith)
  linarith

/-! ### The upper bound -/

/-- The number of successful users different from `u`. -/
private def otherSuccesses (t : ℕ) (s : υ → Fin k → Bool) (u : υ) (g : υ → Fin k → Bool) : ℕ :=
  #((univ.erase u).filter fun x => pattern s g x ∈ successSet k t)

private lemma otherSuccesses_update (t : ℕ) (s : υ → Fin k → Bool) (u : υ) (a : Fin k → Bool) (g : υ → Fin k → Bool) :
    otherSuccesses t (Function.update s u a) u g = otherSuccesses t s u g := by
  unfold otherSuccesses
  congr 1
  exact filter_congr fun x hx => by rw [pattern_update_of_ne s g a (ne_of_mem_erase hx)]

omit [DecidableEq υ] in
private lemma userSuccesses_eq_pattern (t : ℕ) (s g : υ → Fin k → Bool) :
    userSuccesses t s g = #(univ.filter fun u => pattern s g u ∈ successSet k t) := by
  simp only [userSuccesses, mem_successSet]

private lemma userSuccesses_eq (t : ℕ) (s : υ → Fin k → Bool) (u : υ) (g : υ → Fin k → Bool) :
    userSuccesses t s g = otherSuccesses t s u g + if pattern s g u ∈ successSet k t then 1 else 0 := by
  rw [userSuccesses_eq_pattern]
  unfold otherSuccesses
  nth_rewrite 1 [← insert_erase (mem_univ u)]
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

private lemma transportCost_nonneg {t : ℕ} {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsSuccessTransport k t π) :
    0 ≤ transportCost π :=
  sum_nonneg fun d _ => (hπ.nonneg (fun _ => false) _).trans
    (le_sup' (fun z => π z (flipBits z d)) (mem_univ (fun _ => false)))

/-- **The main step.** The DP inequality for each displacement of the bits of one user, with the transport as the test function,
averaged over the secrets and summed over the users. -/
private lemma user_stein_step {E δ H : ℝ} {t : ℕ} (w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ)
    (hw : ∀ s u a (T : Finset (υ → Fin k → Bool)), ∑ g ∈ T, w s g ≤ E * ∑ g ∈ T, w (Function.update s u a) g + δ)
    {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsSuccessTransport k t π)
    (h : ℕ → ℝ) (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ H) :
    (2 ^ k - #(successSet k t)) * ∑ s, ∑ g, w s g * (userSuccesses t s g * h (userSuccesses t s g)) ≤
      E * #(successSet k t) *
        ∑ s, ∑ g, w s g * ((Fintype.card υ - userSuccesses t s g) * h (userSuccesses t s g + 1)) +
      Fintype.card υ * (δ * H * transportCost π * Fintype.card (υ → Fin k → Bool)) := by
  have hH : 0 ≤ H := (h0 0).trans (h1 0)
  set m : ℝ := (#(successSet k t) : ℝ) with hm
  -- one user
  have one : ∀ u, ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) *
        if pattern s g u ∈ successSet k t then 2 ^ k - m else 0) ≤
      E * ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) * if pattern s g u ∈ successSet k t then 0 else m) +
        δ * H * transportCost π * Fintype.card (υ → Fin k → Bool) := by
    intro u
    have hd : ∀ d, ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) *
          π (pattern s g u) (flipBits (pattern s g u) d)) ≤
        E * ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) * π (flipBits (pattern s g u) d) (pattern s g u)) +
          δ * (H * univ.sup' univ_nonempty fun z => π z (flipBits z d)) * Fintype.card (υ → Fin k → Bool) := by
      intro d
      have hinv : Function.Involutive fun s : υ → Fin k → Bool => Function.update s u (flipBits (s u) d) := by
        intro s
        simp [flipBits_flipBits_right]
      have hsw := Equiv.sum_comp hinv.toPerm fun s => ∑ g, w s g * (h (otherSuccesses t s u g + 1) *
        π (flipBits (pattern s g u) d) (pattern s g u))
      simp only [Function.Involutive.coe_toPerm, otherSuccesses_update, pattern_update_self,
        flipBits_flipBits_right] at hsw
      rw [← hsw]
      have hc : δ * (H * univ.sup' univ_nonempty fun z => π z (flipBits z d)) * Fintype.card (υ → Fin k → Bool) =
          ∑ _s : υ → Fin k → Bool, δ * (H * univ.sup' univ_nonempty fun z => π z (flipBits z d)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      rw [hc, mul_sum, ← sum_add_distrib]
      have hle : ∀ z, π z (flipBits z d) ≤ univ.sup' univ_nonempty fun z => π z (flipBits z d) := fun z =>
        le_sup' (fun z => π z (flipBits z d)) (mem_univ z)
      refine sum_le_sum fun s _ => dp_function (mul_nonneg hH ((hπ.nonneg _ _).trans (hle fun _ => false)))
        (hw s u _) _ (fun g => mul_nonneg (h0 _) (hπ.nonneg _ _)) fun g => ?_
      exact mul_le_mul (h1 _) (hle _) (hπ.nonneg _ _) hH
    have hs := sum_le_sum fun d (_ : d ∈ (univ : Finset (Fin k → Bool))) => hd d
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, ← mul_sum] at hs
    have e : ∀ F : (υ → Fin k → Bool) → (υ → Fin k → Bool) → (Fin k → Bool) → ℝ,
        ∑ d, ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) * F s g d) =
          ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) * ∑ d, F s g d) := by
      intro F
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun g _ => by rw [mul_sum, mul_sum]
    rw [e, e] at hs
    have hR : ∀ z, ∑ d, π z (flipBits z d) = if z ∈ successSet k t then 2 ^ k - m else 0 := fun z =>
      (sum_flipBits z (π z)).trans (hπ.row z)
    have hC : ∀ z, ∑ d, π (flipBits z d) z = if z ∈ successSet k t then 0 else m := fun z =>
      (sum_flipBits z fun y => π y z).trans (hπ.col z)
    simp only [hR, hC] at hs
    refine hs.trans_eq ?_
    rw [transportCost]
    ring
  have total := sum_le_sum fun u (_ : u ∈ (univ : Finset υ)) => one u
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at total
  have hcard : ∀ s g : υ → Fin k → Bool, ∑ u, (if pattern s g u ∈ successSet k t then (1 : ℝ) else 0) = userSuccesses t s g := by
    intro s g
    rw [sum_boole, userSuccesses_eq_pattern]
  have eL : ∑ u, ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) *
        if pattern s g u ∈ successSet k t then 2 ^ k - m else 0) =
      (2 ^ k - m) * ∑ s, ∑ g, w s g * (userSuccesses t s g * h (userSuccesses t s g)) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_sum, mul_left_comm]
    congr 1
    rw [← hcard, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [userSuccesses_eq t s u g]
    split_ifs <;> simp [mul_comm]
  have eR : ∑ u, ∑ s, ∑ g, w s g * (h (otherSuccesses t s u g + 1) *
        if pattern s g u ∈ successSet k t then 0 else m) =
      m * ∑ s, ∑ g, w s g * ((Fintype.card υ - userSuccesses t s g) * h (userSuccesses t s g + 1)) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have hc : (Fintype.card υ : ℝ) - userSuccesses t s g =
        ∑ u, (1 - if pattern s g u ∈ successSet k t then (1 : ℝ) else 0) := by
      rw [sum_sub_distrib, hcard]; simp
    rw [← mul_sum, mul_left_comm]
    congr 1
    rw [hc, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [userSuccesses_eq t s u g]
    split_ifs <;> simp [mul_comm]
  rw [eL, eR, ← mul_assoc] at total
  exact total

/-- **The upper bound for one transport.** -/
theorem userAudit_successes_le_of_transport {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {t v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsSuccessTransport k t π) :
    auditMean M G (fun s g => if v ≤ userSuccesses t s g then 1 else 0) ≤
      min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k t)
        (transportCost π / (2 ^ k - #(successSet k t))) δ) := by
  classical
  have hp := successProb_pos ε htk
  have hp1 := successProb_lt_one ε ht htk
  have hNm : (0 : ℝ) < 2 ^ k - #(successSet k t) := sub_pos.2 (card_success_lt ht)
  have hm := card_success_pos htk
  have hq : userSuccessProb ε k t / (1 - userSuccessProb ε k t) =
      Real.exp ε * #(successSet k t) / (2 ^ k - #(successSet k t)) := by
    have h3 := mul_pos (Real.exp_pos ε) hm
    rw [successProb_compl ε htk, userSuccessProb, div_div_div_cancel_right₀ (by linarith)]
  set p := userSuccessProb ε k t with hpdef
  obtain ⟨h, h0, h1, hS⟩ := stein_solution hp hp1 hv hvU
  set H := binTail (Fintype.card υ) p v * (1 - binTail (Fintype.card υ) p v) /
    (v * binPoint (Fintype.card υ) p v) with hHdef
  -- the law of the vector of guesses
  let w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ := fun s g => (M s).real (G ⁻¹' {g})
  have hsum : ∀ s (T : Finset (υ → Fin k → Bool)), ∑ g ∈ T, w s g = (M s).real (G ⁻¹' T) := fun s T =>
    sum_measureReal_preimage_singleton T fun g _ => hG g
  have hmeas : ∀ T : Finset (υ → Fin k → Bool), MeasurableSet (G ⁻¹' (T : Set (υ → Fin k → Bool))) := by
    intro T
    rw [← Set.biUnion_preimage_singleton]
    exact T.measurableSet_biUnion fun g _ => hG g
  have hone : ∀ s, ∑ g, w s g = 1 := by
    intro s
    rw [hsum]; simp
  have hN : (0 : ℝ) < Fintype.card (υ → Fin k → Bool) := by exact_mod_cast Fintype.card_pos
  have htot : ∀ c : ℝ, ∑ s, ∑ g, w s g * c = c * Fintype.card (υ → Fin k → Bool) := by
    intro c
    simp only [← sum_mul, hone, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [auditMean, div_le_iff₀ hN]
  refine le_trans ?_ (le_of_eq (min_mul_of_nonneg _ _ hN.le).symm)
  refine le_min ?_ ?_
  · rw [← htot 1]
    refine sum_le_sum fun s _ => sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    split_ifs <;> norm_num
  have step := user_stein_step w (fun s u a T => by rw [hsum, hsum]; exact hM s u a _ (hmeas T)) hπ h h0 h1
  -- the Stein equation
  have hst : ∑ s, ∑ g, w s g * (if v ≤ userSuccesses t s g then 1 else 0) =
      binTail (Fintype.card υ) p v * Fintype.card (υ → Fin k → Bool) +
        (∑ s, ∑ g, w s g * (userSuccesses t s g * h (userSuccesses t s g)) - p / (1 - p) *
          ∑ s, ∑ g, w s g * ((Fintype.card υ - userSuccesses t s g) * h (userSuccesses t s g + 1))) := by
    rw [← htot, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have := hS (userSuccesses t s g) (card_le_univ _)
    linear_combination (-w s g) * this
  change ∑ s, ∑ g, w s g * (if v ≤ userSuccesses t s g then 1 else 0) ≤ _
  rw [hst, hq]
  set X := ∑ s, ∑ g, w s g * (userSuccesses t s g * h (userSuccesses t s g))
  set Y := ∑ s, ∑ g, w s g * ((Fintype.card υ - userSuccesses t s g) * h (userSuccesses t s g + 1))
  have h2 : X - Real.exp ε * #(successSet k t) / (2 ^ k - #(successSet k t)) * Y ≤
      Fintype.card υ * (δ * H * transportCost π * Fintype.card (υ → Fin k → Bool)) / (2 ^ k - #(successSet k t)) := by
    rw [le_div_iff₀ hNm]
    have : (X - Real.exp ε * #(successSet k t) / (2 ^ k - #(successSet k t)) * Y) * (2 ^ k - #(successSet k t)) =
        (2 ^ k - #(successSet k t)) * X - Real.exp ε * #(successSet k t) * Y := by field_simp
    rw [this]
    linarith
  refine (add_le_add_right h2 _).trans_eq ?_
  unfold userAuditBound
  rw [hHdef]
  have hb := binPoint_pos hp hp1 hvU
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  field_simp

/-- There is a transport: the constant one. -/
private lemma exists_transport (k t : ℕ) : ∃ π, IsSuccessTransport k t π := by
  refine ⟨fun z y => if z ∈ successSet k t ∧ y ∉ successSet k t then 1 else 0, fun z y => ?_, fun z => ?_, fun y => ?_⟩
  · split_ifs <;> norm_num
  · by_cases hz : z ∈ successSet k t
    · simp only [hz, true_and, ite_true, sum_boole]
      rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl,
        Nat.cast_sub (card_le_univ _)]
      simp
    · simp [hz]
  · by_cases hy : y ∈ successSet k t
    · simp [hy]
    · simp [hy]

/-- **The upper bound.** Let `W` be the number of users with at least `t` correct guesses out of `k`. For `(ε, δ)`-DP at the user
level, `P[W ≥ v] ≤ min {1, B + (U s δ / ((2^k - m) v)) · B (1 - B) / b}`, where `s = minTransportCost k t`. -/
theorem userAudit_successes_le {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {t v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    auditMean M G (fun s g => if v ≤ userSuccesses t s g then 1 else 0) ≤
      min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k t)
        (minTransportCost k t / (2 ^ k - #(successSet k t))) δ) := by
  have key := fun π (hπ : IsSuccessTransport k t π) =>
    userAudit_successes_le_of_transport M hM G hG ht htk hv hvU hπ
  obtain ⟨π₀, h₀⟩ := exists_transport k t
  refine le_min ((key π₀ h₀).trans (min_le_left _ _)) ?_
  have hu : Nonempty υ := Fintype.card_pos_iff.1 (by omega)
  have hδ : 0 ≤ δ := by
    have := hM (fun _ _ => false) (Classical.arbitrary υ) (fun _ => false) ∅ MeasurableSet.empty
    simpa using this
  have hp := successProb_pos ε htk
  have hp1 := successProb_lt_one ε ht htk
  have hNm : (0 : ℝ) < 2 ^ k - #(successSet k t) := sub_pos.2 (card_success_lt ht)
  -- the bound is affine in the cost
  set A := auditMean M G (fun s g => if v ≤ userSuccesses t s g then 1 else 0)
  set B := binTail (Fintype.card υ) (userSuccessProb ε k t) v with hB
  set c := Fintype.card υ * δ / v * (B * (1 - B) / binPoint (Fintype.card υ) (userSuccessProb ε k t) v) /
    (2 ^ k - #(successSet k t)) with hc
  have hc0 : 0 ≤ c := by
    have h1 := binTail_nonneg hp hp1 (Fintype.card υ) v
    have h2 := sub_nonneg.2 (binTail_le_one hp hp1 (r := Fintype.card υ) (v := v) (by omega))
    have h3 := binPoint_pos hp hp1 hvU
    positivity
  have e : ∀ x, userAuditBound (Fintype.card υ) v (userSuccessProb ε k t) (x / (2 ^ k - #(successSet k t))) δ =
      B + c * x := by
    intro x
    rw [userAuditBound, hc]
    ring
  rw [e]
  have h1 : ∀ π, IsSuccessTransport k t π → A ≤ B + c * transportCost π := fun π hπ => by
    rw [← e]; exact (key π hπ).trans (min_le_right _ _)
  rcases hc0.eq_or_lt with hc1 | hc1
  · have := h1 π₀ h₀
    rw [← hc1] at this ⊢
    linarith
  · have h2 : (A - B) / c ≤ minTransportCost k t := by
      refine le_csInf ⟨_, π₀, h₀, rfl⟩ ?_
      rintro x ⟨π, hπ, rfl⟩
      rw [div_le_iff₀ hc1]
      linarith [h1 π hπ]
    rw [div_le_iff₀ hc1] at h2
    linarith

/-! ### The mechanism -/

/-- The number of successful patterns that the displacement `d` makes unsuccessful. -/
def crossCount (k t : ℕ) (d : Fin k → Bool) : ℕ := #((successSet k t).filter fun z => flipBits z d ∉ successSet k t)

/-- The probability of the pattern `z` of one user: `e^ε / D` for a successful pattern and `1 / D` for the others. -/
private noncomputable def patternProb (ε : ℝ) (k t : ℕ) (z : Fin k → Bool) : ℝ :=
  (if z ∈ successSet k t then Real.exp ε else 1) / (Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t)))

private lemma patternDen_pos (ε : ℝ) {t : ℕ} (htk : t ≤ k) :
    0 < Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t) : ℝ) := by
  have h1 := mul_pos (Real.exp_pos ε) (card_success_pos htk)
  linarith [card_success_le k t]

private lemma patternProb_pos (ε : ℝ) {t : ℕ} (htk : t ≤ k) (z : Fin k → Bool) : 0 < patternProb ε k t z := by
  refine div_pos ?_ (patternDen_pos ε htk)
  split_ifs <;> positivity

/-- The mass of a set of successful patterns, times `m`. -/
private lemma patternProb_sum_subset (ε : ℝ) {t : ℕ} {R : Finset (Fin k → Bool)}
    (hR : R ⊆ successSet k t) : #(successSet k t) * ∑ z ∈ R, patternProb ε k t z = #R * userSuccessProb ε k t := by
  have : ∀ z ∈ R, patternProb ε k t z =
      Real.exp ε / (Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t))) := fun z hz => by
    simp [patternProb, hR hz]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, userSuccessProb]
  ring

private lemma patternProb_sum_success (ε : ℝ) {t : ℕ} (htk : t ≤ k) :
    ∑ z ∈ successSet k t, patternProb ε k t z = userSuccessProb ε k t :=
  mul_left_cancel₀ (card_success_pos htk).ne' (patternProb_sum_subset ε subset_rfl)

private lemma patternProb_sum_compl (ε : ℝ) {t : ℕ} (htk : t ≤ k) :
    ∑ z ∈ (successSet k t)ᶜ, patternProb ε k t z = 1 - userSuccessProb ε k t := by
  have : ∀ z ∈ (successSet k t)ᶜ, patternProb ε k t z =
      1 / (Real.exp ε * #(successSet k t) + (2 ^ k - #(successSet k t))) := fun z hz => by
    simp [patternProb, mem_compl.1 hz]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, successProb_compl ε htk, card_compl,
    Nat.cast_sub (card_le_univ _)]
  simp [div_eq_mul_inv]

/-- The set of successful users of a table of patterns. -/
private def succUsers (t : ℕ) (Z : υ → Fin k → Bool) : Finset υ := univ.filter fun u => Z u ∈ successSet k t

/-- The probability that `A` is the set of successful users. -/
private lemma mass_succUsers (ε : ℝ) {t : ℕ} (htk : t ≤ k) (A : Finset υ) :
    ∑ Z : υ → Fin k → Bool, (if succUsers t Z = A then ∏ u, patternProb ε k t (Z u) else 0) =
      userSuccessProb ε k t ^ #A * (1 - userSuccessProb ε k t) ^ (Fintype.card υ - #A) := by
  have h : (univ.filter fun Z : υ → Fin k → Bool => succUsers t Z = A) =
      Fintype.piFinset fun u => if u ∈ A then successSet k t else (successSet k t)ᶜ := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, succUsers]
    refine forall_congr' fun u => ?_
    by_cases hu : u ∈ A <;> simp [hu]
  rw [← sum_filter, h, ← prod_univ_sum]
  have : ∀ u, ∑ z ∈ (if u ∈ A then successSet k t else (successSet k t)ᶜ), patternProb ε k t z =
      if u ∈ A then userSuccessProb ε k t else 1 - userSuccessProb ε k t := by
    intro u
    split_ifs
    exacts [patternProb_sum_success ε htk, patternProb_sum_compl ε htk]
  simp only [this, prod_ite, prod_const]
  rw [filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff,
    card_compl]

/-- The same for the event that the pattern of the user `x ∈ A` is in a set `R` of successful patterns. -/
private lemma mass_succUsers_mem (ε : ℝ) {t : ℕ} (htk : t ≤ k) {A : Finset υ} {x : υ} (hx : x ∈ A)
    {R : Finset (Fin k → Bool)} (hR : R ⊆ successSet k t) :
    #(successSet k t) * ∑ Z : υ → Fin k → Bool, (if succUsers t Z = A ∧ Z x ∈ R then ∏ u, patternProb ε k t (Z u) else 0) =
      #R * (userSuccessProb ε k t ^ #A * (1 - userSuccessProb ε k t) ^ (Fintype.card υ - #A)) := by
  have h : (univ.filter fun Z : υ → Fin k → Bool => succUsers t Z = A ∧ Z x ∈ R) =
      Fintype.piFinset (Function.update (fun u => if u ∈ A then successSet k t else (successSet k t)ᶜ) x R) := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, succUsers]
    constructor
    · rintro ⟨h1, h2⟩ u
      by_cases hu : u = x
      · subst hu; simpa using h2
      · rw [Function.update_of_ne hu]
        have := h1 u
        by_cases hA : u ∈ A <;> simp [hA] at this <;> simp [hA, this]
    · intro h1
      have h2 : Z x ∈ R := by simpa using h1 x
      refine ⟨fun u => ?_, h2⟩
      by_cases hu : u = x
      · subst hu; simp [hx, hR h2]
      · have := h1 u
        rw [Function.update_of_ne hu] at this
        by_cases hA : u ∈ A <;> simp [hA] at this <;> simp [hA, this]
  rw [← mass_succUsers ε htk A, ← sum_filter, ← sum_filter, h, ← prod_univ_sum]
  have h' : (univ.filter fun Z : υ → Fin k → Bool => succUsers t Z = A) =
      Fintype.piFinset fun u => if u ∈ A then successSet k t else (successSet k t)ᶜ := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, succUsers]
    refine forall_congr' fun u => ?_
    by_cases hu : u ∈ A <;> simp [hu]
  rw [h', ← prod_univ_sum, ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ
    (fun u => ∑ z ∈ (if u ∈ A then successSet k t else (successSet k t)ᶜ), patternProb ε k t z) (mem_univ x)]
  have e : ∏ u ∈ univ.erase x, ∑ z ∈ Function.update (fun u => if u ∈ A then successSet k t else (successSet k t)ᶜ) x R u,
      patternProb ε k t z =
      ∏ u ∈ univ.erase x, ∑ z ∈ (if u ∈ A then successSet k t else (successSet k t)ᶜ), patternProb ε k t z :=
    prod_congr rfl fun u hu => by rw [Function.update_of_ne (ne_of_mem_erase hu)]
  rw [e, Function.update_self, ite_eq_left hx, patternProb_sum_success ε htk, ← mul_assoc, ← mul_assoc,
    patternProb_sum_subset ε hR]

/-- The number of successful users has the law `Bin(U, p)`. -/
private lemma sum_patterns (ε : ℝ) {t : ℕ} (htk : t ≤ k) (F : ℕ → ℝ) :
    ∑ Z : υ → Fin k → Bool, (∏ u, patternProb ε k t (Z u)) * F #(succUsers t Z) =
      ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) (userSuccessProb ε k t) j * F j := by
  have h1 : ∀ Z : υ → Fin k → Bool, (∏ u, patternProb ε k t (Z u)) * F #(succUsers t Z) =
      ∑ A : Finset υ, (if succUsers t Z = A then ∏ u, patternProb ε k t (Z u) else 0) * F #A := by
    intro Z
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [h1]
  rw [sum_comm]
  simp only [← sum_mul, mass_succUsers ε htk]
  have h2 := sum_powerset_apply_card (fun j => userSuccessProb ε k t ^ j *
    (1 - userSuccessProb ε k t) ^ (Fintype.card υ - j) * F j) (x := (univ : Finset υ))
  rw [powerset_univ, card_univ] at h2
  rw [h2]
  refine sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, binPoint]
  ring

/-- The mass of the tables with `v` successful users for which the pattern of the user `x` is in `R`. -/
private lemma mass_violation (ε : ℝ) {t v : ℕ} (htk : t ≤ k) (hv : 1 ≤ v) (x : υ) {R : Finset (Fin k → Bool)}
    (hR : R ⊆ successSet k t) :
    Fintype.card υ * (#(successSet k t) * ∑ Z : υ → Fin k → Bool,
        (if #(succUsers t Z) = v ∧ Z x ∈ R then ∏ u, patternProb ε k t (Z u) else 0)) =
      #R * (v * binPoint (Fintype.card υ) (userSuccessProb ε k t) v) := by
  have h1 : ∀ Z : υ → Fin k → Bool, (if #(succUsers t Z) = v ∧ Z x ∈ R then ∏ u, patternProb ε k t (Z u) else 0) =
      ∑ A ∈ (powersetCard v (univ : Finset υ)).filter (fun A => x ∈ A),
        (if succUsers t Z = A ∧ Z x ∈ R then ∏ u, patternProb ε k t (Z u) else 0) := by
    intro Z
    simp only [ite_and, sum_ite_eq, mem_filter, mem_powersetCard, subset_univ, true_and]
    by_cases hZ : Z x ∈ R
    · have : x ∈ succUsers t Z := by simp [succUsers, hR hZ]
      simp [hZ, this]
    · simp [hZ]
  simp only [h1]
  rw [sum_comm, mul_sum]
  have h2 : ∀ A ∈ (powersetCard v (univ : Finset υ)).filter (fun A => x ∈ A),
      #(successSet k t) * ∑ Z : υ → Fin k → Bool,
        (if succUsers t Z = A ∧ Z x ∈ R then ∏ u, patternProb ε k t (Z u) else 0) =
      #R * (userSuccessProb ε k t ^ v * (1 - userSuccessProb ε k t) ^ (Fintype.card υ - v)) := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    rw [mass_succUsers_mem ε htk hA2 hR, (mem_powersetCard.1 hA1).2]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
  have h3 : (Fintype.card υ : ℝ) * #((powersetCard v (univ : Finset υ)).filter fun S => x ∈ S) =
      (Fintype.card υ).choose v * v := by exact_mod_cast card_mem_powersetCard x hv
  rw [binPoint]
  linear_combination (#R * (userSuccessProb ε k t ^ v * (1 - userSuccessProb ε k t) ^ (Fintype.card υ - v)) : ℝ) * h3

private lemma sum_pattern (s : υ → Fin k → Bool) (f : (υ → Fin k → Bool) → ℝ) :
    ∑ g, f (pattern s g) = ∑ Z, f Z := by
  have h : Function.Involutive (pattern s) := by
    intro g
    funext u i
    simp only [pattern]
    cases g u i <;> cases s u i <;> rfl
  exact Equiv.sum_comp h.toPerm f

set_option maxHeartbeats 400000 in
/-- **The mechanism as a table of real weights.** Independent threshold channels for the users; with the probability `lam` the
law is conditioned on the event of at least `v` successful users. -/
private lemma exists_user_weights {ε δ c : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {t v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) (hc0 : 0 ≤ c) (hc : ∀ d, c * crossCount k t d ≤ #(successSet k t)) :
    ∃ w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ, (∀ s g, 0 ≤ w s g) ∧ (∀ s, ∑ g, w s g = 1) ∧
      (∀ s u a (T : Finset (υ → Fin k → Bool)),
        ∑ g ∈ T, w s g ≤ Real.exp ε * ∑ g ∈ T, w (Function.update s u a) g + δ) ∧
      ∀ s, ∑ g, w s g * (if v ≤ userSuccesses t s g then 1 else 0) =
        min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k t) c δ) := by
  have hp := successProb_pos ε htk
  have hp1 := successProb_lt_one ε ht htk
  have hm := card_success_pos htk
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  unfold userAuditBound
  set p := userSuccessProb ε k t with hpdef
  set B := binTail (Fintype.card υ) p v with hBdef
  have hB0 : 0 < B := binTail_pos hp hp1 hvU
  have hB1 : 0 ≤ 1 - B := sub_nonneg.2 (binTail_le_one hp hp1 (by omega))
  have hb := binPoint_pos hp hp1 hvU
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hU0 : (0 : ℝ) < Fintype.card υ := by exact_mod_cast (show 0 < Fintype.card υ by omega)
  set b := binPoint (Fintype.card υ) p v with hbdef
  -- the probability of conditioning
  let lam₀ : ℝ := Fintype.card υ * c * δ * B / (v * b)
  have hlam₀ : 0 ≤ lam₀ := by simp only [lam₀]; positivity
  let lam : ℝ := min 1 lam₀
  have hl0 : 0 ≤ lam := le_min zero_le_one hlam₀
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.2 (min_le_left _ _)
  have hlδ : lam * (v * b) ≤ Fintype.card υ * c * δ * B := by
    have : lam ≤ Fintype.card υ * c * δ * B / (v * b) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  let F : ℕ → ℝ := fun j => (1 - lam) + lam / B * (if v ≤ j then 1 else 0)
  have hF0 : ∀ j, 0 ≤ F j := fun j => by
    simp only [F]
    have : (0 : ℝ) ≤ if v ≤ j then 1 else 0 := by split_ifs <;> norm_num
    positivity
  have hFmono : Monotone F := by
    intro a b hab
    simp only [F]
    have : (if v ≤ a then (1 : ℝ) else 0) ≤ if v ≤ b then 1 else 0 := by
      split_ifs <;> first | omega | norm_num
    gcongr
  have hFsucc : ∀ j, j + 1 ≠ v → F (j + 1) = F j := by
    intro j hj
    simp only [F]
    have : v ≤ j + 1 ↔ v ≤ j := by omega
    simp only [this]
  have hFv : F v ≤ F (v - 1) + lam / B := by
    simp only [F]
    rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
    linarith
  let w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ := fun s g =>
    (∏ u, patternProb ε k t (pattern s g u)) * F (userSuccesses t s g)
  have hP0 : ∀ s g : υ → Fin k → Bool, 0 ≤ ∏ u, patternProb ε k t (pattern s g u) := fun s g =>
    prod_nonneg fun u _ => (patternProb_pos ε htk _).le
  have hsucc : ∀ s g : υ → Fin k → Bool, userSuccesses t s g = #(succUsers t (pattern s g)) :=
    userSuccesses_eq_pattern t
  have hmean : ∀ (s : υ → Fin k → Bool) (f : ℕ → ℝ),
      ∑ g, (∏ u, patternProb ε k t (pattern s g u)) * f (userSuccesses t s g) =
        ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) p j * f j := by
    intro s f
    simp only [hsucc]
    rw [sum_pattern s fun Z => (∏ u, patternProb ε k t (Z u)) * f #(succUsers t Z), sum_patterns ε htk]
  have hBsum : ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) p j * (if v ≤ j then 1 else 0) = B := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [hBdef, binTail]
    congr 1
    ext j; simp only [mem_filter, mem_range, mem_Icc]; omega
  refine ⟨w, fun s g => mul_nonneg (hP0 s g) (hF0 _), fun s => ?_, fun s u a T => ?_, fun s => ?_⟩
  · simp only [w]
    rw [hmean]
    calc _ = (1 - lam) * ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) p j +
          lam / B * ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) p j * (if v ≤ j then 1 else 0) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by simp only [F]; ring
      _ = 1 := by rw [hBsum, binPoint_sum]; field_simp; ring
  · -- the only violation: exactly `v` successful users, and the change makes the user `u` unsuccessful
    obtain ⟨d, rfl⟩ : ∃ d, a = flipBits (s u) d := ⟨flipBits (s u) a, (flipBits_flipBits _ _).symm⟩
    let R := (successSet k t).filter fun z => flipBits z d ∉ successSet k t
    let viol : (υ → Fin k → Bool) → ℝ := fun g => (if #(succUsers t (pattern s g)) = v ∧ pattern s g u ∈ R then
      ∏ x, patternProb ε k t (pattern s g x) else 0) * (lam / B)
    have hviol0 : ∀ g, 0 ≤ viol g := fun g => by
      refine mul_nonneg ?_ (by positivity)
      split_ifs
      exacts [hP0 s g, le_rfl]
    have hpt : ∀ g, w s g ≤ Real.exp ε * w (Function.update s u (flipBits (s u) d)) g + viol g := by
      intro g
      have e1 := userSuccesses_eq t s u g
      have e2 := userSuccesses_eq t (Function.update s u (flipBits (s u) d)) u g
      rw [otherSuccesses_update, pattern_update_self] at e2
      have eP : ∏ x, patternProb ε k t (pattern (Function.update s u (flipBits (s u) d)) g x) =
          patternProb ε k t (flipBits (pattern s g u) d) *
            ∏ x ∈ univ.erase u, patternProb ε k t (pattern s g x) := by
        rw [← mul_prod_erase univ _ (mem_univ u), pattern_update_self]
        congr 1
        exact prod_congr rfl fun x hx => by rw [pattern_update_of_ne s g _ (ne_of_mem_erase hx)]
      have eP' := (mul_prod_erase univ (fun x => patternProb ε k t (pattern s g x)) (mem_univ u)).symm
      have hQ : 0 ≤ ∏ x ∈ univ.erase u, patternProb ε k t (pattern s g x) :=
        prod_nonneg fun x _ => (patternProb_pos ε htk _).le
      have hv1 := hviol0 g
      simp only [w, viol, ← hsucc] at hv1 ⊢
      rw [eP]
      rw [eP'] at hv1 ⊢
      set Q := ∏ x ∈ univ.erase u, patternProb ε k t (pattern s g x)
      set z := pattern s g u
      set n := userSuccesses t s g
      set n' := userSuccesses t (Function.update s u (flipBits (s u) d)) g
      have hz' := patternProb_pos ε htk (flipBits z d)
      have hz := patternProb_pos ε htk z
      by_cases hR : z ∈ R
      · obtain ⟨h1, h2⟩ := mem_filter.1 hR
        have h3 : patternProb ε k t z = Real.exp ε * patternProb ε k t (flipBits z d) := by
          simp only [patternProb, h1, h2, ite_true, ite_false]
          ring
        simp only [h1, h2, ite_true, ite_false, add_zero] at e1 e2
        by_cases hn : n = v
        · simp only [hn, hR, and_self, ite_true]
          have h4 : F v ≤ F n' + lam / B := by rwa [show n' = v - 1 by omega]
          have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hz.le hQ)
          rw [h3] at this ⊢
          linarith
        · simp only [hn, false_and, ite_false, zero_mul, add_zero]
          rw [show n = n' + 1 by omega, hFsucc n' (by omega), h3]
          exact le_of_eq (by ring)
      · have h3 : patternProb ε k t z ≤ Real.exp ε * patternProb ε k t (flipBits z d) := by
          unfold patternProb
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (patternDen_pos ε htk).le
          split_ifs <;> nlinarith
        have hnn : n ≤ n' := by
          have : z ∈ successSet k t → flipBits z d ∈ successSet k t := fun h => by
            by_contra h'
            exact hR (mem_filter.2 ⟨h, h'⟩)
          rw [e1, e2]
          split_ifs with h5 h6 <;> first | omega | exact absurd (this h5) h6
        have h4 : patternProb ε k t z * F n ≤ Real.exp ε * patternProb ε k t (flipBits z d) * F n' :=
          mul_le_mul h3 (hFmono hnn) (hF0 _) (by positivity)
        have := mul_le_mul_of_nonneg_right h4 hQ
        linarith
    have hvsum : ∑ g, viol g ≤ δ := by
      have h2 := mass_violation ε htk hv u (R := R) (filter_subset _ _)
      rw [← hpdef, ← hbdef] at h2
      have h3 : ∑ g, viol g = (∑ Z : υ → Fin k → Bool,
          (if #(succUsers t Z) = v ∧ Z u ∈ R then ∏ x, patternProb ε k t (Z x) else 0)) * (lam / B) := by
        simp only [viol]
        rw [← sum_mul, sum_pattern s fun Z => if #(succUsers t Z) = v ∧ Z u ∈ R then
          ∏ x, patternProb ε k t (Z x) else 0]
      rw [h3]
      set X := ∑ Z : υ → Fin k → Bool, (if #(succUsers t Z) = v ∧ Z u ∈ R then ∏ x, patternProb ε k t (Z x) else 0)
      have h4 : c * (#R : ℝ) ≤ #(successSet k t) := hc d
      refine le_of_mul_le_mul_left ?_ (mul_pos hU0 (mul_pos hm hB0))
      calc _ = (Fintype.card υ * (#(successSet k t) * X)) * lam := by field_simp
        _ = #R * (lam * (v * b)) := by rw [h2]; ring
        _ ≤ #R * (Fintype.card υ * c * δ * B) := by gcongr
        _ = (Fintype.card υ * δ * B) * (c * #R) := by ring
        _ ≤ (Fintype.card υ * δ * B) * #(successSet k t) := by gcongr
        _ = _ := by ring
    calc ∑ g ∈ T, w s g ≤ ∑ g ∈ T, (Real.exp ε * w (Function.update s u (flipBits (s u) d)) g + viol g) :=
          sum_le_sum fun g _ => hpt g
      _ = Real.exp ε * ∑ g ∈ T, w (Function.update s u (flipBits (s u) d)) g + ∑ g ∈ T, viol g := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
          have := sum_le_univ_sum_of_nonneg hviol0 (s := T)
          linarith
  · simp only [w, mul_assoc]
    rw [hmean s fun j => F j * if v ≤ j then 1 else 0]
    have h2 : ∑ j ∈ range (Fintype.card υ + 1), binPoint (Fintype.card υ) p j * (F j * if v ≤ j then 1 else 0) =
        (1 - lam + lam / B) * B := by
      rw [← hBsum, mul_sum, hBsum]
      refine sum_congr rfl fun j _ => ?_
      simp only [F]
      split_ifs <;> ring
    have h3 : (1 - lam + lam / B) * B = B + lam * (1 - B) := by field_simp; ring
    have h4 : B + Fintype.card υ * c * δ / v * (B * (1 - B) / b) = B + lam₀ * (1 - B) := by
      simp only [lam₀]; field_simp
    rw [h2, h3, ← mul_assoc (Fintype.card υ : ℝ) c δ, h4]
    simp only [lam]
    rcases le_total 1 lam₀ with h | h
    · rw [min_eq_left h, min_eq_left]
      · ring
      · nlinarith
    · rw [min_eq_right h, min_eq_right]
      nlinarith

/-- **A mechanism for each level `t`.** Let `c ≥ 0` be a number such that `c * crossCount k t d ≤ m` for each displacement `d`
(`crossCount` is the number of successful patterns that `d` makes unsuccessful; `c = 0` is permitted). Then the value of the bound with the factor `c` is reached. The output is the table of guesses. -/
theorem userAudit_successes_attained {ε δ c : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {t v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) (hc0 : 0 ≤ c) (hc : ∀ d, c * crossCount k t d ≤ #(successSet k t)) :
    letI : MeasurableSpace (υ → Fin k → Bool) := ⊤
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧
      auditMean M id (fun s g => if v ≤ userSuccesses t s g then 1 else 0) =
        min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k t) c δ) := by
  classical
  let _ : MeasurableSpace (υ → Fin k → Bool) := ⊤
  have : DiscreteMeasurableSpace (υ → Fin k → Bool) := ⟨fun _ => trivial⟩
  obtain ⟨w, h0, h1, hdp, hval⟩ := exists_user_weights (υ := υ) hε hδ ht htk hv hvU hc0 hc
  let M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool) := fun s => ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_dirac (h0 s) S
  refine ⟨M, fun s => ⟨?_⟩, fun s u a S _ => ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 s g, h1, ENNReal.ofReal_one]
  · rw [hM, hM]
    simpa only [sum_filter] using hdp s u a (univ.filter (· ∈ S))
  · have hN : (Fintype.card (υ → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e : ∀ s g, (M s).real (id ⁻¹' {g}) = w s g := fun s g => by rw [hM]; simp
    unfold auditMean
    simp only [e, hval, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-! ### The three families where the bound is exact -/

/-- A lower bound for the cost of each transport. If no displacement makes more than `τ` successful patterns unsuccessful, then the
cost is at least `m (2^k - m) / τ`. -/
theorem le_transportCost {t : ℕ} {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsSuccessTransport k t π) {τ : ℝ}
    (hτ : ∀ d, crossCount k t d ≤ τ) :
    #(successSet k t) * (2 ^ k - #(successSet k t)) ≤ τ * transportCost π := by
  classical
  have h1 : ∑ d, ∑ z, π z (flipBits z d) = #(successSet k t) * (2 ^ k - #(successSet k t)) := by
    rw [sum_comm]
    simp only [fun z => sum_flipBits z (π z), hπ.row]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [← h1, transportCost, mul_sum]
  refine sum_le_sum fun d _ => ?_
  have hz : ∀ z, π z (flipBits z d) ≤ if z ∈ (successSet k t).filter (fun z => flipBits z d ∉ successSet k t) then
      univ.sup' univ_nonempty (fun z => π z (flipBits z d)) else 0 := by
    intro z
    split_ifs with h
    · exact le_sup' (fun z => π z (flipBits z d)) (mem_univ z)
    · rw [mem_filter, not_and_or, not_not] at h
      rcases h with h | h
      · have := single_le_sum (fun y _ => hπ.nonneg z y) (mem_univ (flipBits z d))
        rwa [hπ.row, ite_eq_right h] at this
      · have := single_le_sum (fun y _ => hπ.nonneg y (flipBits z d)) (mem_univ z)
        rwa [hπ.col, ite_eq_left h] at this
  refine (sum_le_sum fun z _ => hz z).trans ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (hτ d) ((hπ.nonneg (fun _ => false) _).trans
    (le_sup' (fun z => π z (flipBits z d)) (mem_univ (fun _ => false))))

private lemma minTransportCost_eq {t : ℕ} {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsSuccessTransport k t π)
    {τ s : ℝ} (hτ0 : 0 < τ) (hτ : ∀ d, crossCount k t d ≤ τ) (hs : transportCost π ≤ s)
    (hτs : τ * s = #(successSet k t) * (2 ^ k - #(successSet k t))) : minTransportCost k t = s := by
  have h : ∀ π', IsSuccessTransport k t π' → s ≤ transportCost π' := fun π' h' => by
    have := le_transportCost h' hτ
    rw [← hτs] at this
    exact le_of_mul_le_mul_left this hτ0
  have hbdd : BddBelow {x | ∃ π, IsSuccessTransport k t π ∧ x = transportCost π} :=
    ⟨s, by rintro x ⟨π', h', rfl⟩; exact h π' h'⟩
  refine le_antisymm ((csInf_le hbdd ⟨π, hπ, rfl⟩).trans hs) (le_csInf ⟨_, π, hπ, rfl⟩ ?_)
  rintro x ⟨π', h', rfl⟩
  exact h π' h'

/-- The cost is at most the sum of bounds for the displacements. -/
private lemma transportCost_le {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} {f : (Fin k → Bool) → ℝ}
    (h : ∀ z d, π z (flipBits z d) ≤ f d) : transportCost π ≤ ∑ d, f d :=
  sum_le_sum fun d _ => sup'_le _ _ fun z _ => h z d

private lemma sum_ne_ite (a : Fin k → Bool) : ∑ d : Fin k → Bool, (if d = a then (0 : ℝ) else 1) = 2 ^ k - 1 := by
  have : ∀ d : Fin k → Bool, (if d = a then (0 : ℝ) else 1) = 1 - if d = a then 1 else 0 := fun d => by
    split_ifs <;> norm_num
  simp [this]

private lemma flipBits_eq_iff (z d y : Fin k → Bool) : flipBits z d = y ↔ z = flipBits y d :=
  ⟨fun h => by rw [← h, flipBits_flipBits_right], fun h => by rw [h, flipBits_flipBits_right]⟩

private lemma flipBits_false (z : Fin k → Bool) : flipBits z (fun _ => false) = z := by funext i; simp [flipBits]

/-- At least one correct bit: all patterns but one are successful. -/
private lemma successSet_one : successSet k 1 = univ.erase (fun _ => false) := by
  ext z
  simp only [successSet, mem_filter, mem_univ, true_and, mem_erase, and_true, one_le_card, filter_nonempty_iff, ne_eq,
    funext_iff, not_forall, Bool.not_eq_false]

/-- All bits correct: one pattern is successful. -/
private lemma successSet_all : successSet k k = {fun _ => true} := by
  ext z
  have h : k ≤ #(univ.filter fun i => z i = true) ↔ #(univ.filter fun i => z i = true) = #(univ : Finset (Fin k)) := by
    have := card_le_univ (univ.filter fun i => z i = true)
    rw [card_univ, Fintype.card_fin] at *
    omega
  simp only [successSet, mem_filter, mem_univ, true_and, mem_singleton, h, card_filter_eq_iff, funext_iff, forall_const]

private lemma card_success_one : (#(successSet k 1) : ℝ) = 2 ^ k - 1 := by
  rw [successSet_one, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos]
  simp

private lemma card_success_all : (#(successSet k k) : ℝ) = 1 := by rw [successSet_all]; simp

private lemma crossCount_one (d : Fin k → Bool) : (crossCount k 1 d : ℝ) ≤ 1 := by
  have : #((successSet k 1).filter fun z => flipBits z d ∉ successSet k 1) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [successSet_one, mem_filter, mem_erase, mem_univ, and_true, not_not, flipBits_eq_iff] at ha hb
    rw [ha.2, hb.2]
  exact_mod_cast this

private lemma crossCount_all (d : Fin k → Bool) : (crossCount k k d : ℝ) ≤ 1 := by
  have : #((successSet k k).filter fun z => flipBits z d ∉ successSet k k) ≤ 1 := by
    refine (card_filter_le _ _).trans ?_
    rw [successSet_all, card_singleton]
  exact_mod_cast this

/-- The majority for `k = 2 n + 1`: the complement of all bits exchanges the successful and the other patterns. -/
private lemma flip_all_mem (n : ℕ) (z : Fin (2 * n + 1) → Bool) :
    flipBits z (fun _ => true) ∈ successSet (2 * n + 1) (n + 1) ↔ z ∉ successSet (2 * n + 1) (n + 1) := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n + 1)))) fun i => z i = true
  have h2 : (univ.filter fun i => flipBits z (fun _ => true) i = true) = univ.filter fun i => ¬ z i = true := by
    ext i; simp [flipBits]
  rw [card_univ, Fintype.card_fin] at h1
  simp only [successSet, mem_filter, mem_univ, true_and, h2]
  omega

private lemma card_success_majority (n : ℕ) : (#(successSet (2 * n + 1) (n + 1)) : ℝ) = 2 ^ (2 * n) := by
  have hinv : Function.Involutive fun z : Fin (2 * n + 1) → Bool => flipBits z (fun _ => true) := fun z =>
    flipBits_flipBits_right _ _
  have h1 := Equiv.sum_comp hinv.toPerm fun z => if z ∈ successSet (2 * n + 1) (n + 1) then (1 : ℝ) else 0
  simp only [Function.Involutive.coe_toPerm, flip_all_mem] at h1
  have h2 : ∑ z : Fin (2 * n + 1) → Bool, ((if z ∉ successSet (2 * n + 1) (n + 1) then (1 : ℝ) else 0) +
      if z ∈ successSet (2 * n + 1) (n + 1) then 1 else 0) = 2 ^ (2 * n + 1) := by
    have : ∀ z : Fin (2 * n + 1) → Bool, ((if z ∉ successSet (2 * n + 1) (n + 1) then (1 : ℝ) else 0) +
      if z ∈ successSet (2 * n + 1) (n + 1) then 1 else 0) = 1 := fun z => by split_ifs <;> norm_num
    simp only [this]
    simp
  rw [sum_add_distrib, h1, sum_boole, filter_mem_eq_inter, univ_inter, pow_succ] at h2
  linarith

private lemma crossCount_le (k t : ℕ) (d : Fin k → Bool) : (crossCount k t d : ℝ) ≤ #(successSet k t) := by
  exact_mod_cast card_filter_le _ _

/-- **At least one correct bit**: `s = 2^k - 1`. -/
theorem minTransportCost_one (hk : 1 ≤ k) : minTransportCost k 1 = 2 ^ k - 1 := by
  classical
  have h2 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two (by omega)
  let π : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun z y =>
    if y = fun _ => false then (if z = fun _ => false then 0 else 1) else 0
  have hπ : IsSuccessTransport k 1 π := by
    refine ⟨fun z y => ?_, fun z => ?_, fun y => ?_⟩
    · simp only [π]; split_ifs <;> norm_num
    · simp only [π, sum_ite_eq', mem_univ, ite_true, successSet_one, mem_erase, and_true]
      split_ifs <;> simp_all
    · simp only [π, successSet_one, mem_erase, mem_univ, and_true]
      by_cases hy : y = fun _ => false
      · simp only [hy, ite_true, sum_ne_ite]; simp
      · simp [hy]
  refine minTransportCost_eq hπ one_pos crossCount_one ((transportCost_le
    (f := fun d => if d = fun _ => false then 0 else 1) fun z d => ?_).trans_eq (sum_ne_ite _)) ?_
  · simp only [π]
    by_cases hd : d = fun _ => false
    · subst hd; rw [flipBits_false]; split_ifs <;> norm_num
    · rw [ite_eq_right hd]; split_ifs <;> norm_num
  · rw [card_success_one]; ring

/-- **All bits correct**: `s = 2^k - 1`. -/
theorem minTransportCost_all : minTransportCost k k = 2 ^ k - 1 := by
  classical
  let π : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun z y =>
    if z = fun _ => true then (if y = fun _ => true then 0 else 1) else 0
  have hπ : IsSuccessTransport k k π := by
    refine ⟨fun z y => ?_, fun z => ?_, fun y => ?_⟩
    · simp only [π]; split_ifs <;> norm_num
    · simp only [π, successSet_all, mem_singleton, card_singleton, Nat.cast_one]
      by_cases hz : z = fun _ => true
      · simp only [hz, ite_true, sum_ne_ite]
      · simp [hz]
    · simp only [π, sum_ite_eq', mem_univ, ite_true, successSet_all, mem_singleton, card_singleton, Nat.cast_one]
  refine minTransportCost_eq hπ one_pos crossCount_all ((transportCost_le
    (f := fun d => if d = fun _ => false then 0 else 1) fun z d => ?_).trans_eq (sum_ne_ite _)) ?_
  · simp only [π]
    by_cases hd : d = fun _ => false
    · subst hd; rw [flipBits_false]; split_ifs <;> norm_num
    · rw [ite_eq_right hd]; split_ifs <;> norm_num
  · rw [card_success_all]

/-- **The strict majority for `k = 2 n + 1`**: `s = 2^k / 2`. -/
theorem minTransportCost_majority (n : ℕ) : minTransportCost (2 * n + 1) (n + 1) = 2 ^ (2 * n) := by
  classical
  have hN : (2 : ℝ) ^ (2 * n + 1) - 2 ^ (2 * n) = 2 ^ (2 * n) := by rw [pow_succ]; ring
  let π : (Fin (2 * n + 1) → Bool) → (Fin (2 * n + 1) → Bool) → ℝ := fun z y =>
    if y = flipBits z (fun _ => true) then (if z ∈ successSet (2 * n + 1) (n + 1) then 2 ^ (2 * n) else 0) else 0
  have hπ : IsSuccessTransport (2 * n + 1) (n + 1) π := by
    refine ⟨fun z y => ?_, fun z => ?_, fun y => ?_⟩
    · simp only [π]; split_ifs <;> positivity
    · simp only [π, sum_ite_eq', mem_univ, ite_true, card_success_majority, hN]
    · have : ∀ z, y = flipBits z (fun _ => true) ↔ z = flipBits y (fun _ => true) := fun z => by
        rw [eq_comm, flipBits_eq_iff]
      simp only [π, this, sum_ite_eq', mem_univ, ite_true, card_success_majority, flip_all_mem]
      split_ifs <;> rfl
  refine minTransportCost_eq (τ := 2 ^ (2 * n)) hπ (by positivity)
    (fun d => (crossCount_le _ _ d).trans_eq (card_success_majority n)) ((transportCost_le
    (f := fun d => if d = fun _ => true then 2 ^ (2 * n) else 0) fun z d => ?_).trans_eq (by simp)) ?_
  · have : flipBits z d = flipBits z (fun _ => true) ↔ d = fun _ => true :=
      ⟨fun h => by rw [← flipBits_flipBits z d, h, flipBits_flipBits], fun h => by rw [h]⟩
    simp only [π, this]
    split_ifs <;> first | exact le_rfl | positivity
  · rw [card_success_majority, hN]

/-- One user with at least one correct bit: `p = e^ε (2^k - 1) / (e^ε (2^k - 1) + 1)`. -/
theorem userSuccessProb_one (ε : ℝ) (k : ℕ) :
    userSuccessProb ε k 1 = Real.exp ε * (2 ^ k - 1) / (Real.exp ε * (2 ^ k - 1) + 1) := by
  rw [userSuccessProb, card_success_one]; ring_nf

/-- One user with all bits correct: randomized response with `2^k` values. -/
theorem userSuccessProb_all (ε : ℝ) (k : ℕ) : userSuccessProb ε k k = guessProb ε (2 ^ k) := by
  rw [userSuccessProb, card_success_all, guessProb]; push_cast; ring_nf

/-- One user with a strict majority of correct bits, `k = 2 n + 1`: randomized response with two values. -/
theorem userSuccessProb_majority (ε : ℝ) (n : ℕ) : userSuccessProb ε (2 * n + 1) (n + 1) = guessProb ε 2 := by
  have h1 : (0 : ℝ) < 2 ^ (2 * n) := by positivity
  have h2 := Real.exp_pos ε
  rw [userSuccessProb, card_success_majority, guessProb, pow_succ,
    show Real.exp ε * 2 ^ (2 * n) + ((2 : ℝ) ^ (2 * n) * 2 - 2 ^ (2 * n)) = (Real.exp ε + 1) * 2 ^ (2 * n) by ring,
    mul_div_mul_right _ _ h1.ne']
  push_cast
  ring_nf

/-- **Users with at least one correct bit, upper bound.** -/
theorem userAudit_any_le {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {v : ℕ} (hk : 1 ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    auditMean M G (fun s g => if v ≤ userSuccesses 1 s g then 1 else 0) ≤
      min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k 1) (2 ^ k - 1) δ) := by
  have h := userAudit_successes_le M hM G hG le_rfl hk hv hvU
  rwa [minTransportCost_one hk, card_success_one, sub_sub_cancel, div_one] at h

/-- **Users with at least one correct bit, the bound is reached.** -/
theorem userAudit_any_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {v : ℕ} (hk : 1 ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    letI : MeasurableSpace (υ → Fin k → Bool) := ⊤
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧
      auditMean M id (fun s g => if v ≤ userSuccesses 1 s g then 1 else 0) =
        min 1 (userAuditBound (Fintype.card υ) v (userSuccessProb ε k 1) (2 ^ k - 1) δ) := by
  have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
  refine userAudit_successes_attained hε hδ le_rfl hk hv hvU h2 fun d => ?_
  rw [card_success_one]
  exact mul_le_of_le_one_right h2 (crossCount_one d)

/-- **Users with all bits correct, upper bound.** -/
theorem userAudit_all_le {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {v : ℕ} (hk : 1 ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    auditMean M G (fun s g => if v ≤ userSuccesses k s g then 1 else 0) ≤
      min 1 (userAuditBound (Fintype.card υ) v (guessProb ε (2 ^ k)) 1 δ) := by
  have h2 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two (by omega)
  have h := userAudit_successes_le M hM G hG hk le_rfl hv hvU
  rwa [minTransportCost_all, card_success_all, div_self (by linarith), userSuccessProb_all] at h

/-- **Users with all bits correct, the bound is reached.** -/
theorem userAudit_all_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {v : ℕ} (hk : 1 ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    letI : MeasurableSpace (υ → Fin k → Bool) := ⊤
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧
      auditMean M id (fun s g => if v ≤ userSuccesses k s g then 1 else 0) =
        min 1 (userAuditBound (Fintype.card υ) v (guessProb ε (2 ^ k)) 1 δ) := by
  rw [← userSuccessProb_all]
  refine userAudit_successes_attained hε hδ hk le_rfl hv hvU zero_le_one fun d => ?_
  rw [card_success_all, one_mul]
  exact crossCount_all d

/-- **Users with a strict majority of correct bits (`k = 2 n + 1`), upper bound.** The bound does not depend on `n`. -/
theorem userAudit_majority_le {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (n : ℕ)
    (M : (υ → Fin (2 * n + 1) → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin (2 * n + 1) → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {v : ℕ}
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    auditMean M G (fun s g => if v ≤ userSuccesses (n + 1) s g then 1 else 0) ≤
      min 1 (userAuditBound (Fintype.card υ) v (guessProb ε 2) 1 δ) := by
  have h2 : (0 : ℝ) < 2 ^ (2 * n) := by positivity
  have h := userAudit_successes_le M hM G hG (t := n + 1) (by omega) (by omega) hv hvU
  rwa [minTransportCost_majority, card_success_majority, pow_succ,
    show (2 : ℝ) ^ (2 * n) * 2 - 2 ^ (2 * n) = 2 ^ (2 * n) by ring, div_self h2.ne', userSuccessProb_majority] at h

/-- **Users with a strict majority of correct bits (`k = 2 n + 1`), the bound is reached.** -/
theorem userAudit_majority_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (n : ℕ) {v : ℕ}
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    letI : MeasurableSpace (υ → Fin (2 * n + 1) → Bool) := ⊤
    ∃ M : (υ → Fin (2 * n + 1) → Bool) → Measure (υ → Fin (2 * n + 1) → Bool),
      (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧
      auditMean M id (fun s g => if v ≤ userSuccesses (n + 1) s g then 1 else 0) =
        min 1 (userAuditBound (Fintype.card υ) v (guessProb ε 2) 1 δ) := by
  rw [← userSuccessProb_majority ε n]
  refine userAudit_successes_attained hε hδ (by omega) (by omega) hv hvU zero_le_one fun d => ?_
  rw [one_mul]
  exact crossCount_le _ _ d

/-- At `δ = 0` the upper bound is the tail of `Bin(U, p)`, for each level `t`. -/
theorem userAudit_successes_le_pure {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretDP ε M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {t v : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : 1 ≤ v) (hvU : v ≤ Fintype.card υ) :
    auditMean M G (fun s g => if v ≤ userSuccesses t s g then 1 else 0) ≤
      binTail (Fintype.card υ) (userSuccessProb ε k t) v := by
  have h := (userAudit_successes_le M (userSecretADP_zero_iff.2 hM) G hG ht htk hv hvU).trans (min_le_right _ _)
  rwa [userAuditBound_zero] at h

/-- With the factor `1` and randomized response with `K` values, the bound is the one of the record-level audit with `U` secrets and
`U` guesses. For `K = 2` this is one secret bit for each user. -/
theorem userAuditBound_eq_auditBound (U v K : ℕ) (ε δ : ℝ) :
    userAuditBound U v (guessProb ε K) 1 δ = auditBound U U K v ε δ := by
  rw [userAuditBound, auditBound, mul_one]

/-! ### A numeric example: two users with two bits, `e^ε = 3` -/

/-- Both users have both bits correct: `1/4 + 3 δ / 4`. -/
theorem userAuditBound_example_all (δ : ℝ) :
    userAuditBound 2 2 (guessProb (Real.log 3) (2 ^ 2)) 1 δ = 1 / 4 + 3 / 4 * δ := by
  have hp : guessProb (Real.log 3) (2 ^ 2) = 1 / 2 := by
    rw [guessProb, Real.exp_log (by norm_num)]; norm_num
  rw [hp]
  norm_num [userAuditBound, binTail, binPoint]
  ring

/-- Both users have at least one correct bit: `81/100 + 57 δ / 100`. -/
theorem userAuditBound_example_any (δ : ℝ) :
    userAuditBound 2 2 (userSuccessProb (Real.log 3) 2 1) (2 ^ 2 - 1) δ = 81 / 100 + 57 / 100 * δ := by
  have hp : userSuccessProb (Real.log 3) 2 1 = 9 / 10 := by
    rw [userSuccessProb_one, Real.exp_log (by norm_num)]; norm_num
  rw [hp]
  norm_num [userAuditBound, binTail, binPoint]
  ring

/-- The numbers for `δ = 1/100`: `103/400` in place of `1/4`, and `8157/10000` in place of `81/100`. -/
theorem userAuditBound_example :
    userAuditBound 2 2 (guessProb (Real.log 3) (2 ^ 2)) 1 (1 / 100) = 103 / 400 ∧
      userAuditBound 2 2 (userSuccessProb (Real.log 3) 2 1) (2 ^ 2 - 1) (1 / 100) = 8157 / 10000 := by
  rw [userAuditBound_example_all, userAuditBound_example_any]
  norm_num

end DPLean
