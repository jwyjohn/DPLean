import DPLean.Auditing.GridMean
import DPLean.Auditing.UserLevelApprox

/-!
# The largest mean number of correct guesses in a user-level audit with approximate DP

**The setting.** There are `U` users (the type `υ`). Each user has `k` secret bits. All `U k` bits are independent and uniform. The
mechanism is `(ε, δ)`-DP for the replacement of all `k` bits of one user (`UserSecretADP`), with `ε ≥ 0` and `0 ≤ δ ≤ 1`. The auditor
sees one output of the mechanism and uses a measurable rule to guess all bits. The statistic is the mean of the total number of
correct guesses (`gridCorrect`). The maximum is over all mechanisms with probability laws and all measurable auditors.

The set `userMeanValues` uses outcome spaces in the universe of the type `υ`. This is not a restriction: the map from the outputs to
the guesses keeps the guarantee and the mean (`auditMean_mem_userMeanValues`, for an outcome space in any universe).

**The number.** Let `E = e^ε`. Let `μ = gridUserMean ε k` be the largest mean for one user at `δ = 0`. It is the maximum over
`0 ≤ t ≤ k + 1` of a ratio of two sums (`gridUserMean_eq_sup`). The candidate for `U` users is `U (δ k + (1 - δ) μ)`
(`userMeanADP ε δ k` is the value for one user).

**The results.**

* The lower bound, for all `k` and `U`: `userAudit_mean_attained_adp`. A mechanism has exactly the mean `U (δ k + (1 - δ) μ)`.
* The reduction, for all `k` and `U`: `userAudit_mean_le_of_oneUser`. A bound `c` for one user gives the bound `U c`.
* The certificate, for all `k`: `oneUser_mean_le_of_transport`. If a transport `IsMeanTransport k E (k - μ) π` exists, the mean of
  one user is at most `δ k + (1 - δ) μ`. `userAudit_mean_le_of_transport` is the bound for `U` users.
* The upper bound for `k = 1, 2, 3, 4`, all `ε ≥ 0`: `userAudit_mean_le_of_le_four`. So the value is the exact maximum
  (`isGreatest_userMean_of_le_four`, for `0 ≤ δ ≤ 1`).
* The exact maximum for each `k ≥ 1`, if `e^ε ≥ (k - 2) 2^(k-1) + 1`: `isGreatest_userMean_of_large`. This condition is equivalent
  to `μ ≥ k - 1` (`sub_one_le_gridUserMean_iff`).
* Explicit values. The formulas for one bit and two bits (`userMeanADP_one`, `userMeanADP_two`) hold for each `ε ≥ 0`. The formulas
  for `μ` with three bits (`gridUserMean_three`, in `DPLean.Auditing.GridMean`) and with four bits (`gridUserMean_four`) hold for
  `1 ≤ e^ε ≤ 5` and `1 ≤ e^ε ≤ 17`.

**What is open.** For `k ≥ 5` and `e^ε < (k - 2) 2^(k-1) + 1` this file has only a conditional upper bound: it needs the transport
certificate. Exact finite certificates outside Lean give the formula for each `k ≤ 20` and each `ε ≥ 0`. This is a computer-assisted
proof of the referee report `reviews/codex_scan8_audit_check.md` (Section 6), and the audit report
`reviews/codex_scan9_lean_audit_c2.md` ran the checks again. For `k > 20` below the large-budget threshold the formula is a
conjecture, except in special cases: the case `δ = 0` is a theorem for each `k` (`DPLean.Auditing.GridMean`), the case `δ = 1` is
immediate, and the case `ε = 0` follows from the bound for one bit (the last two cases are not separate theorems here). The
existence of the transport for arbitrary `k` is not resolved.

**The proof.** The lower bound: each user has an independent channel. With probability `δ` it shows the true vector; otherwise it is
the best channel for pure DP. The reduction: fix the bits of the other users; the guesses for one user are then the output of an
`(ε, δ)`-DP mechanism with one user. The certificate: let `A` be the set of wrong guesses, and let `B` be the target set in the
transport, a set of correct positions. For each set `D = A △ B`, change the secret bits outside `D` and use the DP inequality with
the test function `A ↦ π(A, A △ D)`, which is at most `π(∅, D)`. The sum over `D` uses only the row sums and the column sums of `π`.
It gives that the mean of `|A|` is at least `(1 - δ) (k - μ)`. If `k - μ ≤ 1` (a large budget), only the empty source set `A` has a
positive mass, and the transport is immediate. For `k = 3` and `k = 4` the transports are explicit rational functions of
`h = k - μ`.

**Limits.** The bits are uniform and independent. The neighbours differ by the replacement of all bits of one user. The auditor
guesses all bits. The result is for the mean only, not for the tail probabilities. The exact maximum is a statement about the class
of all mechanisms with the guarantee, not about a given training algorithm.

**Earlier work.** The verdict of the audit report is that the general formula was **not found** and that special cases are known. The
sources below are the ones that the audit report names.

* Known in this library: the case `δ = 0` for each `k` (`DPLean.Auditing.GridMean`).
* Follows easily: the formula for one bit, from binary private testing. The success probability is `(e^ε + δ) / (1 + e^ε)`.
* Known in this project: an earlier internal note has an argument for two bits.
* Related: Rawat and coauthors (arXiv 2606.09161v2) characterize the extreme points of `(0, δ)`-local-DP channels for input alphabets
  of size two and three. Nam, Park and Lee (arXiv 2605.02319v2) give structure and symmetry results for pure local DP.
  arXiv 2204.12057 studies a trade-off of privacy and distortion. arXiv 2410.22235v1, Theorem 9, gives inequalities for guesses
  in an audit with one run.
* Not found: a published closed form for the mean in this setting (approximate DP, uniform binary vectors, replacement of all bits of
  one user, accuracy for each bit). We did not find one in the sources that we examined.
-/

open MeasureTheory Finset

namespace DPLean

open private dp_function from DPLean.Auditing.OneRun
open private sum_update_user userKernel userKernel_pos userKernel_le userKernel_mean userKernel_sum
  from DPLean.Auditing.UserLevel
open private flipBits_flipBits flipBits_flipBits_right sum_flipBits from DPLean.Auditing.UserLevelApprox
open private meanGap meanGap_strictAnti meanGap_eq meanGap_gridUserMean sum_choose_sub_half sum_agr
  real_sum_pointMass' from DPLean.Auditing.GridMean

variable {υ : Type*} [Fintype υ] [DecidableEq υ] {k : ℕ}

/-! ### The number -/

/-- The formula of the referee report for the largest mean of one user under pure DP. The number is the library definition
`gridUserMean ε k`, with `E = e^ε`. -/
theorem gridUserMean_eq_sup (ε : ℝ) (k : ℕ) :
    gridUserMean ε k = (range (k + 2)).sup' nonempty_range_add_one fun t =>
      (∑ j ∈ range (k + 1), (j : ℝ) * k.choose j * (1 + (Real.exp ε - 1) * if t ≤ j then 1 else 0)) /
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (1 + (Real.exp ε - 1) * if t ≤ j then 1 else 0) := by
  have h2 : (2 ^ k : ℝ)⁻¹ ≠ 0 := by positivity
  unfold gridUserMean thresholdMax
  refine sup'_congr _ rfl fun t _ => ?_
  unfold thresholdVal
  rw [← mul_div_mul_left (∑ j ∈ range (k + 1), (j : ℝ) * k.choose j * _) _ h2, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> rw [binHalf] <;> split_ifs <;> ring

/-- The candidate for the largest mean of one user under `(ε, δ)`-DP: `δ k + (1 - δ) μ`, with `μ = gridUserMean ε k`. -/
noncomputable def userMeanADP (ε δ : ℝ) (k : ℕ) : ℝ := δ * k + (1 - δ) * gridUserMean ε k

/-! ### The transport certificate -/

/-- The number of elements of a set `A ⊆ {1, …, k}`, written as a vector of bits. -/
def patternSize (A : Fin k → Bool) : ℕ := #(univ.filter fun i => A i = true)

/-- **The transport certificate.** Sets are vectors of bits, and `flipBits A B` is the symmetric difference. The mass
`(h - |A|)₊` of `A` moves to the masses `(k - h - |B|)₊ / E`, and the mass from `A` to `B` is at most the mass from the empty set
to the symmetric difference of `A` and `B`. -/
structure IsMeanTransport (k : ℕ) (E h : ℝ) (π : (Fin k → Bool) → (Fin k → Bool) → ℝ) : Prop where
  nonneg : ∀ A B, 0 ≤ π A B
  row : ∀ A, ∑ B, π A B = max (h - patternSize A) 0
  col : ∀ B, ∑ A, π A B = max (k - h - patternSize B) 0 / E
  cap : ∀ A B, π A B ≤ π (fun _ => false) (flipBits A B)

private lemma patternSize_empty : patternSize (fun _ : Fin k => false) = 0 := by simp [patternSize]

private lemma patternSize_compl (z : Fin k → Bool) :
    (patternSize (flipBits z fun _ => true) : ℝ) = k - patternSize z := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) fun i => z i = true
  rw [card_univ, Fintype.card_fin] at h
  have e : patternSize (flipBits z fun _ => true) = #(univ.filter fun i => ¬z i = true) := by
    unfold patternSize
    congr 1
    ext i
    simp [flipBits]
  rw [e, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h

private lemma agree_eq (a y : Fin k → Bool) :
    (#(univ.filter fun i : Fin k => y i = a i) : ℝ) = k - patternSize (flipBits a y) := by
  rw [← patternSize_compl]
  have hb : ∀ p q : Bool, q = p ↔ ((p ^^ q) ^^ true) = true := by decide
  unfold patternSize
  refine congrArg _ (congrArg card (filter_congr fun i _ => ?_))
  exact hb (a i) (y i)

/-- The certificate gives the bound for a matrix of probabilities `w a y` (secret `a`, guess `y`). -/
private lemma sum_le_of_transport {E δ h : ℝ} (hE : 0 < E) (hh : 0 ≤ h) {π : (Fin k → Bool) → (Fin k → Bool) → ℝ}
    (hπ : IsMeanTransport k E h π) {w : (Fin k → Bool) → (Fin k → Bool) → ℝ}
    (hw : ∀ a a' (T : Finset (Fin k → Bool)), ∑ y ∈ T, w a y ≤ E * ∑ y ∈ T, w a' y + δ)
    (h1 : ∀ a, ∑ y, w a y = 1) :
    ∑ a, ∑ y, w a y * (#(univ.filter fun i : Fin k => y i = a i) : ℝ) ≤
      (δ * k + (1 - δ) * (k - h)) * Fintype.card (Fin k → Bool) := by
  set o : Fin k → Bool := fun _ => true with ho
  -- one displacement
  have hd : ∀ d, ∑ a, ∑ y, w a y * π (flipBits a y) (flipBits (flipBits a y) d) ≤
      E * ∑ a, ∑ y, w a y * π (flipBits (flipBits (flipBits a y) o) d) (flipBits (flipBits a y) o) +
        δ * π (fun _ => false) d * Fintype.card (Fin k → Bool) := by
    intro d
    have hinv : Function.Involutive fun a : Fin k → Bool => flipBits a (flipBits o d) :=
      fun a => flipBits_flipBits_right a _
    have hsw := Equiv.sum_comp hinv.toPerm fun a =>
      ∑ y, w a y * π (flipBits (flipBits (flipBits a y) o) d) (flipBits (flipBits a y) o)
    have e2 : ∀ a y, flipBits (flipBits (flipBits a (flipBits o d)) y) o = flipBits (flipBits a y) d := by
      intro a y; funext i; simp only [flipBits]
      cases a i <;> cases o i <;> cases d i <;> cases y i <;> rfl
    simp only [Function.Involutive.coe_toPerm, e2, flipBits_flipBits_right] at hsw
    have hc : δ * π (fun _ => false) d * Fintype.card (Fin k → Bool) =
        ∑ _a : Fin k → Bool, δ * π (fun _ => false) d := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    rw [← hsw, hc, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have hcap : ∀ y, π (flipBits a y) (flipBits (flipBits a y) d) ≤ π (fun _ => false) d := by
      intro y
      have := hπ.cap (flipBits a y) (flipBits (flipBits a y) d)
      rwa [flipBits_flipBits] at this
    exact dp_function (P := w a) (Q := w (flipBits a (flipBits o d))) (hπ.nonneg _ _) (hw a _)
      (fun y => π (flipBits a y) (flipBits (flipBits a y) d)) (fun y => hπ.nonneg _ _) hcap
  have hs := sum_le_sum fun d (_ : d ∈ (univ : Finset (Fin k → Bool))) => hd d
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, hπ.row, patternSize_empty, Nat.cast_zero, sub_zero,
    max_eq_left hh] at hs
  have e : ∀ F : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → ℝ,
      ∑ d, ∑ a, ∑ y, w a y * F a y d = ∑ a, ∑ y, w a y * ∑ d, F a y d := by
    intro F
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [mul_sum]
  rw [e, e] at hs
  have hR : ∀ z, ∑ d, π z (flipBits z d) = max (h - patternSize z) 0 := fun z =>
    (sum_flipBits z (π z)).trans (hπ.row z)
  have hC : ∀ z, ∑ d, π (flipBits z d) z = max (k - h - patternSize z) 0 / E := fun z =>
    (sum_flipBits z fun y => π y z).trans (hπ.col z)
  simp only [hR, hC, ho, patternSize_compl] at hs
  -- the row sums minus the column sums give `h - |A|`
  have key : ∑ a, ∑ y, w a y * (#(univ.filter fun i : Fin k => y i = a i) : ℝ) =
      (k - h) * Fintype.card (Fin k → Bool) + (∑ a, ∑ y, w a y * max (h - patternSize (flipBits a y)) 0 -
        E * ∑ a, ∑ y, w a y * (max (k - h - (k - patternSize (flipBits a y))) 0 / E)) := by
    have hc : ((k : ℝ) - h) * Fintype.card (Fin k → Bool) = ∑ a : Fin k → Bool, ∑ y, w a y * (k - h) := by
      simp only [← sum_mul, h1, sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [hc, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [agree_eq, mul_left_comm, mul_div_cancel₀ _ hE.ne']
    rcases le_total h (patternSize (flipBits a y)) with hl | hl
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [key]
  linarith

private lemma sum_userCorrect_fin_one (a : Fin k → Bool) (g : Fin 1 → Fin k → Bool) :
    (gridCorrect (fun _ : Fin 1 => a) g : ℝ) = #(univ.filter fun i : Fin k => g 0 i = a i) := by
  simp [gridCorrect, userCorrect]

private lemma sum_fin_one (f : (Fin 1 → Fin k → Bool) → ℝ) : ∑ s, f s = ∑ a : Fin k → Bool, f fun _ => a :=
  (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin k → Bool)).symm f).symm

omit [Fintype υ] in
/-- The law of the vector of guesses: sums over events. -/
private lemma sum_guess_event {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} {M : (υ → Fin k → Bool) → Measure Ω}
    [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M) {G : Ω → υ → Fin k → Bool}
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (s : υ → Fin k → Bool) (u : υ) (a : Fin k → Bool)
    (T : Finset (υ → Fin k → Bool)) :
    ∑ g ∈ T, (M s).real (G ⁻¹' {g}) ≤
      Real.exp ε * ∑ g ∈ T, (M (Function.update s u a)).real (G ⁻¹' {g}) + δ := by
  rw [sum_measureReal_preimage_singleton T fun g _ => hG g, sum_measureReal_preimage_singleton T fun g _ => hG g]
  refine hM s u a _ ?_
  rw [← Set.biUnion_preimage_singleton]
  exact T.measurableSet_biUnion fun g _ => hG g

/-- **The certificate theorem for one user, for each `h ≥ 0`.** If a transport exists for `e^ε` and `h`, then the mean number of
correct guesses is at most `δ k + (1 - δ) (k - h)`. -/
theorem oneUser_mean_le_of_transport' {Ω : Type*} [MeasurableSpace Ω] {ε δ h : ℝ} (hh : 0 ≤ h)
    {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsMeanTransport k (Real.exp ε) h π)
    (M : (Fin 1 → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → Fin 1 → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ δ * k + (1 - δ) * (k - h) := by
  classical
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have hcard : Fintype.card (Fin 1 → Fin k → Bool) = Fintype.card (Fin k → Bool) :=
    Fintype.card_congr (Equiv.funUnique (Fin 1) (Fin k → Bool))
  simp only [sum_fin_one, sum_userCorrect_fin_one, hcard]
  refine sum_le_of_transport (Real.exp_pos ε) hh hπ
    (w := fun a y => (M fun _ => a).real (G ⁻¹' {fun _ => y})) (fun a a' T => ?_) fun a => ?_
  · have := sum_guess_event hM hG (fun _ => a) 0 a' (T.image fun y _ => y)
    have hu : Function.update (fun _ : Fin 1 => a) 0 a' = fun _ => a' := by
      funext i; rw [Subsingleton.elim i 0]; simp
    have hinj : Set.InjOn (fun (y : Fin k → Bool) (_ : Fin 1) => y) T := fun x _ y _ hxy => congrFun hxy 0
    rwa [hu, sum_image hinj, sum_image hinj] at this
  · rw [← sum_fin_one fun g => (M fun _ => a).real (G ⁻¹' {g}),
      sum_measureReal_preimage_singleton univ fun g _ => hG g]
    simp

private lemma gridUserMean_le {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) : gridUserMean ε k ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine le_of_eq ((gridUserMean_eq_iff hε 0 _).2 ?_)
    simp
  · exact (gridUserMean_lt hε hk).le

/-- **The certificate theorem for one user** (Section 6.3 of the report). If a transport exists for `E = e^ε` and `h = k - μ`,
with `μ = gridUserMean ε k`, then the mean number of correct guesses of one user is at most `δ k + (1 - δ) μ`. -/
theorem oneUser_mean_le_of_transport {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε)
    {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsMeanTransport k (Real.exp ε) (k - gridUserMean ε k) π)
    (M : (Fin 1 → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → Fin 1 → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ userMeanADP ε δ k := by
  have := oneUser_mean_le_of_transport' (sub_nonneg.2 (gridUserMean_le hε k)) hπ M hM G hG
  rwa [sub_sub_cancel] at this

/-! ### The reduction to one user -/

/-- `c` bounds the mean number of correct guesses for one user, for each `(ε, δ)`-DP mechanism that outputs the guesses. -/
def OneUserMeanLe (ε δ : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ N : (Fin 1 → Fin k → Bool) → Measure (Fin 1 → Fin k → Bool), (∀ a, IsProbabilityMeasure (N a)) →
    UserSecretADP ε δ N → auditMean N id (fun s g => (gridCorrect s g : ℝ)) ≤ c

private lemma sum_map_guess {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] (P : Measure Ω) [IsFiniteMeasure P] {G : Ω → α}
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (q : α → β) (hq : Measurable fun ω => q (G ω)) (F : β → ℝ) :
    ∑ y, (P.map fun ω => q (G ω)).real {y} * F y = ∑ g, P.real (G ⁻¹' {g}) * F (q g) := by
  rw [← sum_fiberwise univ q]
  refine sum_congr rfl fun y _ => ?_
  have e : ∑ g ∈ univ.filter (fun g => q g = y), P.real (G ⁻¹' {g}) * F (q g) =
      (∑ g ∈ univ.filter (fun g => q g = y), P.real (G ⁻¹' {g})) * F y := by
    rw [sum_mul]
    exact sum_congr rfl fun g hg => by rw [(mem_filter.1 hg).2]
  rw [e, sum_measureReal_preimage_singleton _ fun g _ => hG g, map_measureReal_apply hq (measurableSet_singleton y)]
  congr 2
  ext ω
  simp

/-- **The reduction** (Section 6.2 of the report). A bound `c` for one user gives the bound `U c` for `U` users, for all outcome
spaces and all auditors. -/
theorem userAudit_mean_le_of_oneUser {Ω : Type*} [MeasurableSpace Ω] {ε δ c : ℝ} (hc : OneUserMeanLe ε δ k c)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ Fintype.card υ * c := by
  classical
  have : DiscreteMeasurableSpace (υ → Fin k → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  have : DiscreteMeasurableSpace (Fin 1 → Fin k → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  have hGm : Measurable G := measurable_to_countable' hG
  rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  -- one user `u`, with fixed bits of the other users
  have one : ∀ s u, ∑ a, ∑ g, (M (Function.update s u a)).real (G ⁻¹' {g}) *
      (userCorrect (Function.update s u a) g u : ℝ) ≤ c * Fintype.card (Fin k → Bool) := by
    intro s u
    have hq : Measurable fun ω => (fun _ : Fin 1 => G ω u) :=
      (Measurable.of_discrete (f := fun (g : υ → Fin k → Bool) (_ : Fin 1) => g u)).comp hGm
    let N : (Fin 1 → Fin k → Bool) → Measure (Fin 1 → Fin k → Bool) := fun a =>
      (M (Function.update s u (a 0))).map fun ω _ => G ω u
    have hN := hc N (fun a => (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance) (by
      intro a i b S hS
      rw [Subsingleton.elim i 0]
      simp only [N, Function.update_self]
      rw [map_measureReal_apply hq hS, map_measureReal_apply hq hS]
      have := hM (Function.update s u (a 0)) u b _ (hq hS)
      rwa [Function.update_idem] at this)
    have hcard : Fintype.card (Fin 1 → Fin k → Bool) = Fintype.card (Fin k → Bool) :=
      Fintype.card_congr (Equiv.funUnique (Fin 1) (Fin k → Bool))
    rw [auditMean, div_le_iff₀ (by exact_mod_cast Fintype.card_pos), hcard, sum_fin_one] at hN
    refine le_of_eq_of_le (sum_congr rfl fun a _ => ?_) hN
    refine Eq.trans ?_ (sum_map_guess (M (Function.update s u a)) hG (fun g (_ : Fin 1) => g u) hq
      fun y => (gridCorrect (fun _ : Fin 1 => a) y : ℝ)).symm
    refine sum_congr rfl fun g _ => ?_
    rw [sum_userCorrect_fin_one]
    simp [userCorrect]
  have hN : (0 : ℝ) < Fintype.card (Fin k → Bool) := by exact_mod_cast Fintype.card_pos
  have hu : ∀ u, ∑ s, ∑ g, (M s).real (G ⁻¹' {g}) * (userCorrect s g u : ℝ) ≤
      c * Fintype.card (υ → Fin k → Bool) := by
    intro u
    refine le_of_mul_le_mul_left ?_ hN
    rw [← sum_update_user u]
    refine (sum_le_sum fun s _ => one s u).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  have e : ∑ s, ∑ g, (M s).real (G ⁻¹' {g}) * (gridCorrect s g : ℝ) =
      ∑ u, ∑ s, ∑ g, (M s).real (G ⁻¹' {g}) * (userCorrect s g u : ℝ) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [gridCorrect, Nat.cast_sum, mul_sum]
  rw [e]
  refine (sum_le_sum fun u _ => hu u).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The certificate theorem for `U` users**: the certificate for one user and the reduction. -/
theorem userAudit_mean_le_of_transport {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε)
    {π : (Fin k → Bool) → (Fin k → Bool) → ℝ} (hπ : IsMeanTransport k (Real.exp ε) (k - gridUserMean ε k) π)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ Fintype.card υ * userMeanADP ε δ k :=
  userAudit_mean_le_of_oneUser (fun N _ hA => oneUser_mean_le_of_transport hε hπ N hA id
    fun _ => (Set.toFinite _).measurableSet) M hM G hG

/-! ### The mechanism -/

/-- The channel of one user: with probability `δ` the true vector, otherwise the threshold channel. -/
private noncomputable def mixKernel (ε δ : ℝ) (t : ℕ) (a y : Fin k → Bool) : ℝ :=
  δ * (if y = a then 1 else 0) + (1 - δ) * userKernel ε t a y

private lemma mixKernel_nonneg (ε : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (t : ℕ) (a y : Fin k → Bool) :
    0 ≤ mixKernel ε δ t a y := by
  have := (userKernel_pos ε t a y).le
  have h2 := sub_nonneg.2 h1
  unfold mixKernel
  split_ifs <;> positivity

private lemma mixKernel_sum (ε δ : ℝ) (t : ℕ) (a : Fin k → Bool) : ∑ y, mixKernel ε δ t a y = 1 := by
  simp only [mixKernel, sum_add_distrib, ← mul_sum, userKernel_sum]
  simp

private lemma mixKernel_le {ε δ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (t : ℕ) (a a' y : Fin k → Bool) :
    mixKernel ε δ t a y ≤ Real.exp ε * mixKernel ε δ t a' y + δ * if y = a then 1 else 0 := by
  have h2 := mul_le_mul_of_nonneg_left (userKernel_le hε t a a' y) (sub_nonneg.2 h1)
  have h3 : 0 ≤ Real.exp ε * (δ * if y = a' then 1 else 0) := by
    have := Real.exp_pos ε
    split_ifs <;> positivity
  unfold mixKernel
  linarith

private lemma mixKernel_mean (ε δ : ℝ) (t : ℕ) (a : Fin k → Bool) :
    ∑ y, mixKernel ε δ t a y * (#(univ.filter fun i : Fin k => y i = a i) : ℝ) =
      δ * k + (1 - δ) * thresholdVal ε k (fun j => (j : ℝ)) t := by
  rw [← userKernel_mean ε t a fun j => (j : ℝ), mul_sum]
  simp only [mixKernel, add_mul, sum_add_distrib, mul_assoc]
  congr 1
  simp

/-- A product law: the mean of a function of one coordinate. -/
private lemma sum_prod_coord {α : Type*} [Fintype α] [DecidableEq α] {q : υ → α → ℝ} (hq : ∀ v, ∑ y, q v y = 1)
    (u : υ) (f : α → ℝ) : ∑ g : υ → α, (∏ v, q v (g v)) * f (g u) = ∑ y, q u y * f y := by
  have e : ∀ g : υ → α, (∏ v, q v (g v)) * f (g u) = ∏ v, q v (g v) * if v = u then f (g v) else 1 := by
    intro g
    rw [prod_mul_distrib, prod_ite_eq' univ u fun v => f (g v), ite_eq_left (mem_univ u)]
  simp only [e]
  rw [← Fintype.prod_sum fun v y => q v y * if v = u then f y else 1, prod_eq_single u]
  · simp
  · intro v _ hv
    simp [hv, hq]
  · simp

/-- **The lower bound** (Section 6.2 of the report), for all `k`, all numbers of users, `ε ≥ 0` and `0 ≤ δ ≤ 1`. A user-level
`(ε, δ)`-DP mechanism has the mean number of correct guesses `U (δ k + (1 - δ) μ)`. In the proof each user has an independent
channel. -/
theorem userAudit_mean_attained_adp {ε δ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool), (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧
      auditMean M id (fun s g => (gridCorrect s g : ℝ)) = Fintype.card υ * userMeanADP ε δ k := by
  classical
  have : DiscreteMeasurableSpace (υ → Fin k → Bool) := ⟨fun S => S.toFinite.measurableSet⟩
  obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := k + 1)) (thresholdVal ε k fun j => (j : ℝ))
  have ht : gridUserMean ε k = thresholdVal ε k (fun j => (j : ℝ)) t := ht
  let w : (υ → Fin k → Bool) → (υ → Fin k → Bool) → ℝ := fun s g => ∏ u, mixKernel ε δ t (s u) (g u)
  have hw0 : ∀ s g, 0 ≤ w s g := fun s g => prod_nonneg fun u _ => mixKernel_nonneg ε h0 h1 t _ _
  have hw1 : ∀ s, ∑ g, w s g = 1 := by
    intro s
    simp only [w]
    rw [← Fintype.prod_sum fun u y => mixKernel ε δ t (s u) y]
    exact prod_eq_one fun u _ => mixKernel_sum ε δ t (s u)
  have hdp : ∀ s u a (T : Finset (υ → Fin k → Bool)),
      ∑ g ∈ T, w s g ≤ Real.exp ε * ∑ g ∈ T, w (Function.update s u a) g + δ := by
    intro s u a T
    -- the part of the user `u` that shows the true vector
    let q : υ → (Fin k → Bool) → ℝ := fun v y => if v = u then (if y = s u then 1 else 0) else mixKernel ε δ t (s v) y
    have hq0 : ∀ g : υ → Fin k → Bool, 0 ≤ ∏ v, q v (g v) := fun g => prod_nonneg fun v _ => by
      simp only [q]
      split_ifs <;> first | exact mixKernel_nonneg ε h0 h1 t _ _ | norm_num
    have hq1 : ∑ g : υ → Fin k → Bool, ∏ v, q v (g v) = 1 := by
      rw [← Fintype.prod_sum]
      refine prod_eq_one fun v _ => ?_
      by_cases hv : v = u
      · simp [q, hv]
      · simp [q, hv, mixKernel_sum]
    have hpt : ∀ g, w s g ≤ Real.exp ε * w (Function.update s u a) g + δ * ∏ v, q v (g v) := by
      intro g
      simp only [w]
      rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ
        (fun v => mixKernel ε δ t (Function.update s u a v) (g v)) (mem_univ u),
        ← mul_prod_erase univ (fun v => q v (g v)) (mem_univ u)]
      have e1 : ∏ v ∈ univ.erase u, mixKernel ε δ t (Function.update s u a v) (g v) =
          ∏ v ∈ univ.erase u, mixKernel ε δ t (s v) (g v) :=
        prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
      have e2 : ∏ v ∈ univ.erase u, q v (g v) = ∏ v ∈ univ.erase u, mixKernel ε δ t (s v) (g v) :=
        prod_congr rfl fun v hv => by simp only [q, ite_eq_right (ne_of_mem_erase hv)]
      have e3 : q u (g u) = if g u = s u then 1 else 0 := by simp [q]
      rw [e1, e2, e3, Function.update_self, ← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (mixKernel_le hε h0 h1 t _ _ _)
        (prod_nonneg fun v _ => mixKernel_nonneg ε h0 h1 t _ _)
    refine (sum_le_sum fun g _ => hpt g).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 : ∑ g ∈ T, ∏ v, q v (g v) ≤ 1 := hq1 ▸ sum_le_univ_sum_of_nonneg hq0
    have := mul_le_mul_of_nonneg_left h2 h0
    linarith
  let M : (υ → Fin k → Bool) → Measure (υ → Fin k → Bool) := fun s =>
    ∑ g, ENNReal.ofReal (w s g) • Measure.dirac g
  have hM : ∀ s S, (M s).real S = ∑ g, if g ∈ S then w s g else 0 := fun s S => real_sum_pointMass' (hw0 s) S
  refine ⟨M, fun s => ⟨?_⟩, ?_, ?_⟩
  · simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => hw0 s g, hw1, ENNReal.ofReal_one]
  · intro s u a S _
    rw [hM, hM]
    simpa only [sum_filter] using hdp s u a (univ.filter (· ∈ S))
  · have hN : (Fintype.card (υ → Fin k → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hs : ∀ s, ∑ g, (M s).real (id ⁻¹' {g}) * (gridCorrect s g : ℝ) = Fintype.card υ * userMeanADP ε δ k := by
      intro s
      have e : ∀ g, (M s).real (id ⁻¹' {g}) = w s g := fun g => by rw [hM]; simp
      simp only [e, gridCorrect, Nat.cast_sum, mul_sum]
      rw [sum_comm]
      have hu : ∀ u, ∑ g : υ → Fin k → Bool, w s g * (userCorrect s g u : ℝ) = userMeanADP ε δ k := by
        intro u
        rw [userMeanADP, ht, ← mixKernel_mean ε δ t (s u)]
        exact sum_prod_coord (q := fun v y => mixKernel ε δ t (s v) y) (fun v => mixKernel_sum ε δ t (s v)) u
          fun y => (#(univ.filter fun i : Fin k => y i = s u i) : ℝ)
      simp [hu]
    unfold auditMean
    simp only [hs, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN

/-! ### The exact maximum -/

universe v in
/-- The means of the number of correct guesses, for all outcome spaces in the universe of `υ`, all user-level `(ε, δ)`-DP mechanisms
with probability laws and all measurable auditors. By `auditMean_mem_userMeanValues` the universe is not a restriction. -/
def userMeanValues (υ : Type v) [Fintype υ] [DecidableEq υ] (ε δ : ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (M : (υ → Fin k → Bool) → Measure Ω) (G : Ω → υ → Fin k → Bool),
    (∀ s, IsProbabilityMeasure (M s)) ∧ UserSecretADP ε δ M ∧ (∀ g, MeasurableSet (G ⁻¹' {g})) ∧
      x = auditMean M G (fun s g => (gridCorrect s g : ℝ))}

/-- If a transport exists, the maximum is `U (δ k + (1 - δ) μ)`. -/
theorem isGreatest_userMean_of_transport {ε δ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hπ : ∃ π, IsMeanTransport k (Real.exp ε) (k - gridUserMean ε k) π) :
    IsGreatest (userMeanValues υ ε δ k) (Fintype.card υ * userMeanADP ε δ k) := by
  obtain ⟨π, hπ⟩ := hπ
  constructor
  · obtain ⟨M, hM, hA, h⟩ := userAudit_mean_attained_adp (υ := υ) (k := k) hε h0 h1
    exact ⟨_, _, M, id, hM, hA, fun g => (Set.toFinite _).measurableSet, h.symm⟩
  · rintro x ⟨Ω, _, M, G, hM, hA, hG, rfl⟩
    exact userAudit_mean_le_of_transport hε hπ M hA G hG

/-! ### Transports with one source: all `k`, large `e^ε` -/

private lemma sum_patternSize (F : ℕ → ℝ) :
    ∑ A : Fin k → Bool, F (patternSize A) = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * F j := by
  rw [← sum_agr (fun _ => true) F]
  refine sum_congr rfl fun A _ => congrArg F (congrArg card ?_)
  exact filter_congr fun i _ => eq_comm

/-- The relation between the masses of the two sides: `E ∑ (h - |A|)₊ = ∑ (k - h - |B|)₊` for `h = k - μ`. -/
private lemma mass_balance {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    Real.exp ε * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (k - gridUserMean ε k - j) 0 =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (gridUserMean ε k - j) 0 := by
  rw [← (gridUserMean_eq_iff hε k _).1 rfl, ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm hj', Nat.cast_sub hj']
  congr 2
  ring

/-- If `μ ≥ k - 1`, only the empty set has a positive mass, and a transport exists. -/
theorem exists_transport_of_le {ε : ℝ} (hε : 0 ≤ ε) (hμ : (k : ℝ) - 1 ≤ gridUserMean ε k) :
    ∃ π, IsMeanTransport k (Real.exp ε) (k - gridUserMean ε k) π := by
  have hE := Real.exp_pos ε
  have hb := mass_balance hε k
  have hle := gridUserMean_le hε k
  set μ := gridUserMean ε k
  have hs : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max (k - μ - j) 0 = k - μ := by
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simpa using hle
    · intro j _ hj
      have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      rw [max_eq_right (by linarith), mul_zero]
  have hpos : ∀ A : Fin k → Bool, A ≠ (fun _ => false) → (1 : ℝ) ≤ patternSize A := by
    intro A hA
    have : patternSize A ≠ 0 := fun h => hA (by
      funext i
      have := Finset.ext_iff.1 (card_eq_zero.1 h) i
      simpa using this)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hz : ∀ B : Fin k → Bool, flipBits (fun _ => false) B = B := fun B => by funext i; simp [flipBits]
  refine ⟨fun A B => if A = (fun _ => false) then max (μ - patternSize B) 0 / Real.exp ε else 0,
    fun A B => ?_, fun A => ?_, fun B => ?_, fun A B => ?_⟩
  · split_ifs <;> positivity
  · by_cases hA : A = fun _ => false
    · subst hA
      simp only [ite_true]
      rw [← sum_div, sum_patternSize fun j => max (μ - (j : ℝ)) 0, ← hb, hs, patternSize_empty,
        mul_div_cancel_left₀ _ hE.ne', Nat.cast_zero, sub_zero, max_eq_left (by linarith)]
    · have := hpos A hA
      simp only [hA, ite_false, sum_const_zero]
      rw [max_eq_right (by linarith)]
  · rw [sub_sub_cancel]; simp
  · by_cases hA : A = fun _ => false
    · subst hA
      rw [hz]
    · rw [ite_eq_right hA, ite_eq_left rfl]; positivity

/-- `μ ≥ k - 1` if and only if `e^ε ≥ (k - 2) 2^(k-1) + 1`. -/
theorem sub_one_le_gridUserMean_iff {ε : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    (k : ℝ) - 1 ≤ gridUserMean ε k ↔ ((k : ℝ) - 2) * 2 ^ (k - 1) + 1 ≤ Real.exp ε := by
  have hE := Real.exp_pos ε
  have hk2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have h2 : ∑ j ∈ range (k + 1), (k.choose j : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
  have hA : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - (k - 1)) 0 = 1 := by
    rw [sum_eq_single_of_mem k (by simp)]
    · simp
    · intro j hj hjk
      have : j ≤ k - 1 := by have := mem_range.1 hj; omega
      have : (j : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast this
      rw [max_eq_right (by linarith), mul_zero]
  have hB : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((k : ℝ) - 1 - j) 0 = (k - 2) * 2 ^ (k - 1) + 1 := by
    have e : ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((k : ℝ) - 1 - j) 0 =
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * max ((j : ℝ) - (k - 1)) 0 -
          ∑ j ∈ range (k + 1), (k.choose j : ℝ) * ((j : ℝ) - k / 2) +
          (k / 2 - 1) * ∑ j ∈ range (k + 1), (k.choose j : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases le_total (j : ℝ) (k - 1) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [e, hA, sum_choose_sub_half, h2, hk2]
    ring
  rw [← (meanGap_strictAnti hE k).le_iff_ge, meanGap_gridUserMean hε, meanGap_eq (Real.one_le_exp hε), hA, hB,
    mul_one, sub_nonneg]

/-- **The exact maximum for each `k ≥ 1` and a large budget**, `e^ε ≥ (k - 2) 2^(k-1) + 1`. -/
theorem isGreatest_userMean_of_large {ε δ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hk : 1 ≤ k)
    (hE : ((k : ℝ) - 2) * 2 ^ (k - 1) + 1 ≤ Real.exp ε) :
    IsGreatest (userMeanValues υ ε δ k) (Fintype.card υ * userMeanADP ε δ k) :=
  isGreatest_userMean_of_transport hε h0 h1 (exists_transport_of_le hε ((sub_one_le_gridUserMean_iff hε hk).2 hE))

/-! ### Transports for three and four bits -/

/-- A sum over the vectors with `n + 1` bits. -/
private lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ A, f A = ∑ A : Fin n → Bool, f (Matrix.vecCons true A) + ∑ A : Fin n → Bool, f (Matrix.vecCons false A) := by
  have h := Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool) f
  rw [← h, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private lemma forall_cons {n : ℕ} {p : (Fin (n + 1) → Bool) → Prop} (h : ∀ b A, p (Matrix.vecCons b A)) : ∀ A, p A := by
  intro A
  have := h (A 0) fun i => A i.succ
  rwa [show Matrix.vecCons (A 0) (fun i => A i.succ) = A from Fin.cons_self_tail A] at this

private lemma patternSize_cons {n : ℕ} (b : Bool) (A : Fin n → Bool) :
    patternSize (Matrix.vecCons b A) = (if b = true then 1 else 0) + patternSize A := by
  simp only [patternSize, card_filter, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rfl

private lemma flipBits_cons {n : ℕ} (b c : Bool) (A B : Fin n → Bool) :
    flipBits (Matrix.vecCons b A) (Matrix.vecCons c B) = Matrix.vecCons (b ^^ c) (flipBits A B) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [flipBits]

private lemma patternSize_nil (A : Fin 0 → Bool) : patternSize A = 0 := by simp [patternSize]

private lemma false_cons (n : ℕ) : (fun _ : Fin (n + 1) => false) = Matrix.vecCons false fun _ => false := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A transport that depends only on `|A|`, `|B|` and the size of the symmetric difference. -/
private lemma isMeanTransport_of_sizes {E h : ℝ} {f : ℕ → ℕ → ℕ → ℝ} (h0 : ∀ a b d, 0 ≤ f a b d)
    (hcap : ∀ a b d, f a b d ≤ f 0 d d)
    (hr : ∀ A : Fin k → Bool, ∑ B, f (patternSize A) (patternSize B) (patternSize (flipBits A B)) =
      max (h - patternSize A) 0)
    (hc : ∀ B : Fin k → Bool, ∑ A, f (patternSize A) (patternSize B) (patternSize (flipBits A B)) =
      max (k - h - patternSize B) 0 / E) :
    IsMeanTransport k E h fun A B => f (patternSize A) (patternSize B) (patternSize (flipBits A B)) := by
  refine ⟨fun _ _ => h0 _ _ _, hr, hc, fun A B => ?_⟩
  have hz : flipBits (fun _ => false) (flipBits A B) = flipBits A B := by funext i; simp [flipBits]
  rw [patternSize_empty, hz]
  exact hcap _ _ _

/-- The masses `(h - n)₊` for `1 ≤ h ≤ 2`. -/
private lemma max_mass_two {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (n : ℕ) :
    max (h - n) 0 = if n = 0 then h else if n = 1 then h - 1 else 0 := by
  split_ifs with a b
  · subst a; simp; linarith
  · subst b; simp; linarith
  · have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    exact max_eq_right (by linarith)

/-- The masses `(g - n)₊` for `2 ≤ g ≤ 3`. -/
private lemma max_mass_three {h : ℝ} (h1 : 2 ≤ h) (h2 : h ≤ 3) (n : ℕ) :
    max (h - n) 0 = if n = 0 then h else if n = 1 then h - 1 else if n = 2 then h - 2 else 0 := by
  split_ifs with a b c
  · subst a; simp; linarith
  · subst b; simp; linarith
  · subst c; simp; linarith
  · have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    exact max_eq_right (by linarith)

/-- The transport for `k = 3` and `1 ≤ h ≤ 3/2`. -/
private lemma exists_transport_three {E h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 3 / 2) (hE : E * (4 * h - 3) = 9 - 4 * h) :
    ∃ π, IsMeanTransport 3 E h π := by
  have hG : 0 < 9 - 4 * h := by linarith
  have hH : 0 < 4 * h - 3 := by linarith
  have hG' := hG.ne'
  have hH' := hH.ne'
  have hE' : E = (9 - 4 * h) / (4 * h - 3) := by rw [eq_div_iff hH.ne', hE]
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (2 * h - 3) ^ 2 / (9 - 4 * h) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (2 - h) * (4 * h - 3) / (9 - 4 * h) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hcb : h - 1 ≤ b := by rw [hb, le_div_iff₀ hG]; nlinarith
  have r0 : a + 3 * b = h := by rw [ha, hb]; linear_combination h * mul_inv_cancel₀ hG'
  have c0 : (3 - h) / E = a + 3 * (h - 1) := by
    rw [ha, hE', div_div_eq_mul_div]; linear_combination 3 * (h - 1) * mul_inv_cancel₀ hG'
  have c1 : (3 - h - 1) / E = b := by rw [hb, hE']; field_simp; ring
  refine ⟨_, isMeanTransport_of_sizes (k := 3) (f := fun x y d =>
    if x = 0 ∧ y = 0 ∧ d = 0 then a else if x = 0 ∧ y = 1 ∧ d = 1 then b else
      if x = 1 ∧ y = 0 ∧ d = 1 then h - 1 else 0) (fun x y d => ?_) (fun x y d => ?_) (fun A => ?_) fun B => ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;> first | linarith | omega
  · rw [max_mass_two h1 (by linarith)]
    revert A
    refine forall_cons fun b₁ => forall_cons fun b₂ => forall_cons fun b₃ A => ?_
    simp only [sum_cons, patternSize_cons, flipBits_cons, patternSize_nil, Fintype.sum_unique]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> first | (simp; done) | (simp; linarith)
  · push_cast
    rw [max_mass_two (by linarith) (by linarith)]
    revert B
    refine forall_cons fun b₁ => forall_cons fun b₂ => forall_cons fun b₃ A => ?_
    simp only [sum_cons, patternSize_cons, flipBits_cons, patternSize_nil, Fintype.sum_unique]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> first | (simp [c0, c1]; done) | (simp [c0]; linarith)

/-- The transport for `k = 4` as a function of the sizes of `A`, `B` and of the symmetric difference. -/
private noncomputable def massFour (a b c x y : ℝ) (u v d : ℕ) : ℝ :=
    if u = 0 ∧ v = 0 ∧ d = 0 then a else if u = 0 ∧ v = 1 ∧ d = 1 then b else
      if u = 0 ∧ v = 2 ∧ d = 2 then c else if u = 1 ∧ v = 1 ∧ d = 0 then x else
        if u = 1 ∧ v = 2 ∧ d = 1 then y else 0

private lemma massFour_row (a b c x y : ℝ) (A : Fin 4 → Bool) :
    ∑ B, massFour a b c x y (patternSize A) (patternSize B) (patternSize (flipBits A B)) =
      if patternSize A = 0 then a + 4 * b + 6 * c else if patternSize A = 1 then x + 3 * y else 0 := by
  revert A
  refine forall_cons fun b₁ => forall_cons fun b₂ => forall_cons fun b₃ => forall_cons fun b₄ A => ?_
  simp only [sum_cons, patternSize_cons, flipBits_cons, patternSize_nil, Fintype.sum_unique]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> norm_num [massFour] <;> ring

private lemma massFour_col (a b c x y : ℝ) (B : Fin 4 → Bool) :
    ∑ A, massFour a b c x y (patternSize A) (patternSize B) (patternSize (flipBits A B)) =
      if patternSize B = 0 then a else if patternSize B = 1 then b + x else
        if patternSize B = 2 then c + 2 * y else 0 := by
  revert B
  refine forall_cons fun b₁ => forall_cons fun b₂ => forall_cons fun b₃ => forall_cons fun b₄ B => ?_
  simp only [sum_cons, patternSize_cons, flipBits_cons, patternSize_nil, Fintype.sum_unique]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> norm_num [massFour] <;> ring

/-- The transport for `k = 4` and `1 ≤ h ≤ 2`. -/
private lemma exists_transport_four {E h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ 2) (hE : E * (5 * h - 4) = 28 - 11 * h) :
    ∃ π, IsMeanTransport 4 E h π := by
  have hG : 0 < 28 - 11 * h := by linarith
  have hH : 0 < 5 * h - 4 := by linarith
  have hG' := hG.ne'
  have hH' := hH.ne'
  have hE' : E = (28 - 11 * h) / (5 * h - 4) := by rw [eq_div_iff hH.ne', hE]
  have p1 := sub_nonneg.2 h1
  have p2 := sub_nonneg.2 h2
  obtain ⟨a, ha⟩ : ∃ a, a = (4 - h) * (5 * h - 4) / (28 - 11 * h) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (2 - h) / (28 - 11 * h) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = h * (2 - h) / (28 - 11 * h) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (h - 1) * (16 - 5 * h) / (28 - 11 * h) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (2 - h) * (h - 1) / (28 - 11 * h) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (mul_nonneg p1 (by linarith)) hG.le
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hxa : x ≤ a := by rw [hx, ha]; refine div_le_div_of_nonneg_right ?_ hG.le; nlinarith [sq_nonneg (h - 5 / 4)]
  have hyb : y ≤ b := by rw [hy, hb]; refine div_le_div_of_nonneg_right ?_ hG.le; nlinarith
  have r0 : a + 4 * b + 6 * c = h := by rw [ha, hb, hc]; linear_combination h * mul_inv_cancel₀ hG'
  have r1 : x + 3 * y = h - 1 := by rw [hx, hy]; linear_combination (h - 1) * mul_inv_cancel₀ hG'
  have c0 : (4 - h) / E = a := by rw [ha, hE']; field_simp
  have c1 : (4 - h - 1) / E = b + x := by rw [hb, hx, hE']; field_simp; ring
  have c2 : (4 - h - 2) / E = c + 2 * y := by rw [hc, hy, hE']; field_simp; ring
  refine ⟨_, isMeanTransport_of_sizes (k := 4) (f := massFour a b c x y) (fun u v d => ?_) (fun u v d => ?_) (fun A => ?_) fun B => ?_⟩
  · unfold massFour
    split_ifs <;> linarith
  · unfold massFour
    split_ifs <;> first | linarith | omega
  · rw [max_mass_two h1 h2, massFour_row, r0, r1]
  · push_cast
    rw [max_mass_three (by linarith) (by linarith), massFour_col]
    simp only [ite_div, zero_div, c0, c1, c2]

/-- The mean of one user with four bits under pure DP, for `e^ε ≤ 17`. -/
theorem gridUserMean_four {ε : ℝ} (hε : 0 ≤ ε) (h17 : Real.exp ε ≤ 17) :
    gridUserMean ε 4 = 16 * (1 + Real.exp ε) / (11 + 5 * Real.exp ε) := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [gridUserMean_eq_iff hε]
  generalize Real.exp ε = a at *
  have ha : 0 < 11 + 5 * a := by linarith
  have h1 : 2 ≤ 16 * (1 + a) / (11 + 5 * a) := by rw [le_div_iff₀ ha]; linarith
  have h2 : 16 * (1 + a) / (11 + 5 * a) ≤ 3 := by rw [div_le_iff₀ ha]; linarith
  have h3 : 16 * (1 + a) / (11 + 5 * a) * (11 + 5 * a) = 16 * (1 + a) := div_mul_cancel₀ _ ha.ne'
  generalize 16 * (1 + a) / (11 + 5 * a) = x at *
  have hc2 : Nat.choose 4 2 = 6 := rfl
  have hc3 : Nat.choose 4 3 = 4 := rfl
  simp only [sum_range_succ, range_zero, sum_empty, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
    hc2, hc3]
  push_cast
  rw [max_eq_right (by linarith : 0 - x ≤ 0), max_eq_right (by linarith : 1 - x ≤ 0),
    max_eq_right (by linarith : 2 - x ≤ 0), max_eq_left (by linarith : 0 ≤ 3 - x),
    max_eq_left (by linarith : 0 ≤ 4 - x), max_eq_left (by linarith : 0 ≤ x - 0),
    max_eq_left (by linarith : 0 ≤ x - 1), max_eq_left (by linarith : 0 ≤ x - 2),
    max_eq_right (by linarith : x - 3 ≤ 0), max_eq_right (by linarith : x - 4 ≤ 0)]
  linarith

/-- **For `1 ≤ k ≤ 4` a transport exists**, for each `ε ≥ 0`. -/
theorem exists_transport_of_le_four {ε : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ π, IsMeanTransport k (Real.exp ε) (k - gridUserMean ε k) π := by
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  by_cases hl : ((k : ℝ) - 2) * 2 ^ (k - 1) + 1 ≤ Real.exp ε
  · exact exists_transport_of_le hε ((sub_one_le_gridUserMean_iff hε hk).2 hl)
  interval_cases k
  · norm_num at hl; linarith
  · norm_num at hl; linarith
  · have h5 : Real.exp ε ≤ 5 := by norm_num at hl; linarith
    rw [gridUserMean_three hε h5]
    push_cast
    refine exists_transport_three ?_ ?_ ?_
    · rw [le_sub_comm, div_le_iff₀ (by linarith)]; linarith
    · rw [sub_le_comm, le_div_iff₀ (by linarith)]; linarith
    · field_simp; ring
  · have h17 : Real.exp ε ≤ 17 := by norm_num at hl; linarith
    rw [gridUserMean_four hε h17]
    push_cast
    refine exists_transport_four ?_ ?_ ?_
    · rw [le_sub_comm, div_le_iff₀ (by linarith)]; linarith
    · rw [sub_le_comm, le_div_iff₀ (by linarith)]; linarith
    · field_simp; ring

/-- **The upper bound for `1 ≤ k ≤ 4`**, for all `ε ≥ 0`, all numbers of users, all outcome spaces and all auditors. -/
theorem userAudit_mean_le_of_le_four {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ≤ Fintype.card υ * userMeanADP ε δ k := by
  obtain ⟨π, hπ⟩ := exists_transport_of_le_four hε hk hk4
  exact userAudit_mean_le_of_transport hε hπ M hM G hG

/-- **The exact maximum for `1 ≤ k ≤ 4`**: `U (δ k + (1 - δ) μ)`, for all `ε ≥ 0`, `0 ≤ δ ≤ 1` and all numbers of users. -/
theorem isGreatest_userMean_of_le_four {ε δ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    IsGreatest (userMeanValues υ ε δ k) (Fintype.card υ * userMeanADP ε δ k) :=
  isGreatest_userMean_of_transport hε h0 h1 (exists_transport_of_le_four hε hk hk4)

/-! ### Explicit values -/

/-- One bit: `δ + (1 - δ) e^ε / (1 + e^ε)`. -/
theorem userMeanADP_one {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    userMeanADP ε δ 1 = δ + (1 - δ) * (Real.exp ε / (1 + Real.exp ε)) := by
  rw [userMeanADP, gridUserMean, thresholdMax_one hε Nat.mono_cast]
  simp

/-- Two bits: `2 δ + (1 - δ) 2 (1 + e^ε) / (3 + e^ε)`. -/
theorem userMeanADP_two {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    userMeanADP ε δ 2 = 2 * δ + (1 - δ) * (2 * (1 + Real.exp ε) / (3 + Real.exp ε)) := by
  rw [userMeanADP, gridUserMean_two hε]
  push_cast
  ring

/-- Two bits, `e^ε = 3`, `δ = 1/5`: the value is `22/15`, as in the table of Section 6.5 of the report. -/
theorem userMeanADP_example : userMeanADP (Real.log 3) (1 / 5) 2 = 22 / 15 := by
  rw [userMeanADP_two (Real.log_nonneg (by norm_num)), Real.exp_log (by norm_num)]
  norm_num

/-! ### Outcome spaces in any universe -/

/-- The mean of each measurable auditor and each user-level `(ε, δ)`-DP mechanism is in `userMeanValues`, for an outcome space in any
universe. The proof releases the guesses instead of the output. So the universe in `userMeanValues` is not a restriction. -/
theorem auditMean_mem_userMeanValues {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (υ → Fin k → Bool) → Measure Ω) [∀ s, IsProbabilityMeasure (M s)] (hM : UserSecretADP ε δ M)
    (G : Ω → υ → Fin k → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    auditMean M G (fun s g => (gridCorrect s g : ℝ)) ∈ userMeanValues υ ε δ k := by
  have hGm : Measurable G := measurable_to_countable' hG
  refine ⟨υ → Fin k → Bool, inferInstance, fun s => (M s).map G, id,
    fun s => (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance, fun s u a S hS => ?_,
    fun g => (Set.toFinite _).measurableSet, ?_⟩
  · rw [map_measureReal_apply hGm hS, map_measureReal_apply hGm hS]
    exact hM s u a _ (hGm hS)
  · unfold auditMean
    simp only [Set.preimage_id, map_measureReal_apply hGm (Set.toFinite _).measurableSet]

end DPLean
