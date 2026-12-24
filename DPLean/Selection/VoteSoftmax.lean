import DPLean.Selection.BoxSoftmax

/-!
# Softmax sampling from vote counts: the exact privacy parameter when one person holds several shards

Private prediction by "shard and vote": the private data are split into `n` shards, each shard gives one vote (or one probability
vector) for the next token, and the release samples the token `y` with a probability in proportion to `exp (c y / τ)`, where `c y`
is the number of votes for `y`. This is the exponential mechanism on the vote counts (report-noisy-max with Gumbel noise).

One person can own several records, so one person can control `m` shards. Write `s = c / τ`, `a = n / τ` and `b = m / τ`.
`ShardAdj a b s s'` says that `s` and `s'` are two neighbouring vote vectors: nonnegative entries, total `a`, and half of the `ℓ₁`
distance at most `b`. (Probability vectors as votes satisfy the same constraints.)

The usual bound for the pure differential privacy parameter is `2 b`. For `b > 0` the box formula of `DPLean.Selection.BoxSoftmax`
with the clip range `a` and the change `b` is strictly smaller, but it does not use the fact that the total number of votes is fixed.

* `softmax_vote_iff`: for `V ≥ 2` candidates and `0 ≤ b ≤ a`, the smallest parameter `ε` that is correct for all neighbouring vote
  vectors is `voteEps V a b = b + log ((e^a + V - 1) / (e^(a - b) + e^b + V - 2))`. The value is attained
  (`softmax_vote_attains`): all `n` votes are for one token, then `m` of them move to the output token (a transfer of `b = m / τ`
  units of scaled score).
* `le_voteEps`, `voteEps_lt_two_mul`: `b ≤ voteEps V a b < 2 b` (for `b > 0`).
* `voteEps_le_boxEps`: `voteEps V a b ≤ boxEps V a b`, with equality for `V = 2` (`voteEps_two`) and a strict inequality for
  `V ≥ 3` and `0 < b ≤ a` (`voteEps_lt_boxEps`).
* `voteEps_le_add_log`: `voteEps V a b ≤ b + log (1 + e^a / V)`. So for a vocabulary that is much larger than `e^a`, the exact
  parameter is close to `b`: the usual factor `2` is not needed.

Limits. The parameter is the worst case over all vote vectors with the total `a`. It is not a data-dependent bound. The size of
the gain over `2 b` depends on `a`, `b` and `V`: for fixed `V` and `b` it tends to zero as `a` grows; at `b = a` the exact parameter is `b`.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two neighbouring vectors of scaled vote counts: nonnegative entries, the total `a`, and half of the `ℓ₁` distance at most `b`. -/
def ShardAdj (a b : ℝ) (s s' : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ s' i) ∧ ∑ i, s i = a ∧ ∑ i, s' i = a ∧ ∑ i, |s i - s' i| ≤ 2 * b

omit [DecidableEq ι] in
theorem ShardAdj.symm {a b : ℝ} {s s' : ι → ℝ} (h : ShardAdj a b s s') : ShardAdj a b s' s := by
  exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by simpa only [abs_sub_comm] using h.2.2.2.2⟩

omit [DecidableEq ι] in
/-- Neighbouring vote vectors are neighbouring score vectors in the box `[0, a]` with the change `b`. -/
theorem ShardAdj.boxAdj {a b : ℝ} {s s' : ι → ℝ} (h : ShardAdj a b s s') : BoxAdj a b s s' := by
  obtain ⟨h0, h0', hs, hs', hd⟩ := h
  refine ⟨fun i => ⟨h0 i, ?_⟩, fun i => ⟨h0' i, ?_⟩, fun i => ?_⟩
  · rw [← hs]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  · rw [← hs']; exact single_le_sum (fun j _ => h0' j) (mem_univ i)
  · -- the change of `i` is balanced by the changes of the other items
    classical
    have h1 := add_sum_erase univ (fun j => s j - s' j) (mem_univ i)
    have h2 := add_sum_erase univ (fun j => |s j - s' j|) (mem_univ i)
    have h3 := abs_sum_le_sum_abs (fun j => s j - s' j) (univ.erase i)
    have h4 : ∑ j, (s j - s' j) = 0 := by rw [sum_sub_distrib, hs, hs', sub_self]
    rw [h4] at h1
    rw [← neg_eq_of_add_eq_zero_right h1, abs_neg] at h3
    linarith

/-- The exact pure differential privacy parameter of softmax sampling from `V` vote counts with the total `a`, when half of the
`ℓ₁` distance of neighbours is at most `b`. -/
noncomputable def voteEps (V : ℕ) (a b : ℝ) : ℝ :=
  b + Real.log ((Real.exp a + ((V : ℝ) - 1)) / (Real.exp (a - b) + Real.exp b + ((V : ℝ) - 2)))

private theorem cast_sub_two_nonneg {V : ℕ} (hV : 2 ≤ V) : (0 : ℝ) ≤ (V : ℝ) - 2 :=
  sub_nonneg.2 (by exact_mod_cast hV)

private theorem voteDen_pos {V : ℕ} (hV : 2 ≤ V) (a b : ℝ) :
    0 < Real.exp (a - b) + Real.exp b + ((V : ℝ) - 2) := by
  have := cast_sub_two_nonneg hV
  positivity

private theorem exp_voteEps {V : ℕ} (hV : 2 ≤ V) (a b : ℝ) : Real.exp (voteEps V a b) =
    Real.exp b * ((Real.exp a + ((V : ℝ) - 1)) / (Real.exp (a - b) + Real.exp b + ((V : ℝ) - 2))) := by
  have hw := cast_sub_two_nonneg hV
  have hA := Real.exp_pos a
  rw [voteEps, Real.exp_add, Real.exp_log (div_pos (by linarith) (voteDen_pos hV a b))]

private theorem boxDen_pos {V : ℕ} (hV : 1 ≤ V) (x : ℝ) : 0 < 1 + ((V : ℝ) - 1) * Real.exp x := by
  have : (0 : ℝ) ≤ (V : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hV)
  positivity

private theorem exp_boxEps_eq {V : ℕ} (hV : 1 ≤ V) (a b : ℝ) : Real.exp (boxEps V a b) =
    (1 + ((V : ℝ) - 1) * Real.exp a) / (1 + ((V : ℝ) - 1) * Real.exp (a - 2 * b)) :=
  Real.exp_log (div_pos (boxDen_pos hV a) (boxDen_pos hV _))

private theorem exp_eq_mul_sub (a b : ℝ) : Real.exp a = Real.exp b * Real.exp (a - b) := by
  rw [← Real.exp_add]; congr 1; ring

private theorem exp_sub_two_mul (a b : ℝ) : Real.exp (a - 2 * b) = Real.exp (a - b) / Real.exp b := by
  rw [← Real.exp_sub]; congr 1; ring

theorem le_voteEps {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : b ≤ voteEps V a b := by
  have hw := cast_sub_two_nonneg hV
  have hB := Real.one_le_exp hb
  have hE := Real.one_le_exp (sub_nonneg.2 hba)
  have hD := voteDen_pos hV a b
  rw [← Real.exp_le_exp, exp_voteEps hV]
  refine le_mul_of_one_le_right (Real.exp_pos b).le ((one_le_div hD).2 ?_)
  rw [exp_eq_mul_sub a b]
  nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hE)]

theorem voteEps_lt_two_mul {V : ℕ} (hV : 2 ≤ V) (a : ℝ) {b : ℝ} (hb : 0 < b) : voteEps V a b < 2 * b := by
  have hw := cast_sub_two_nonneg hV
  have hB := Real.one_lt_exp_iff.2 hb
  have hD := voteDen_pos hV a b
  rw [← Real.exp_lt_exp, exp_voteEps hV, two_mul, Real.exp_add]
  refine mul_lt_mul_of_pos_left ((div_lt_iff₀ hD).2 ?_) (Real.exp_pos b)
  rw [exp_eq_mul_sub a b]
  nlinarith [mul_pos (sub_pos.2 hB) (sub_pos.2 hB), mul_nonneg (sub_pos.2 hB).le hw]

/-- For two candidates the vote formula is the box formula. -/
theorem voteEps_two (a b : ℝ) : voteEps 2 a b = boxEps 2 a b := by
  have hD := voteDen_pos le_rfl a b
  have hB := Real.exp_pos b
  have hE := Real.exp_pos (a - b)
  rw [← Real.exp_eq_exp, exp_voteEps le_rfl, exp_boxEps_eq one_le_two, exp_sub_two_mul, exp_eq_mul_sub a b]
  push_cast
  norm_num
  field_simp
  ring

/-- For three or more candidates and `0 < b ≤ a` the vote formula is strictly smaller than the box formula. -/
theorem voteEps_lt_boxEps {V : ℕ} (hV : 3 ≤ V) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : voteEps V a b < boxEps V a b := by
  have hw : (1 : ℝ) ≤ (V : ℝ) - 2 := by
    have : (3 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have hB := Real.one_lt_exp_iff.2 hb
  have hE := Real.one_le_exp (sub_nonneg.2 hba)
  have hD := voteDen_pos (by omega : 2 ≤ V) a b
  rw [← Real.exp_lt_exp, exp_voteEps (by omega), exp_boxEps_eq (by omega), exp_sub_two_mul, exp_eq_mul_sub a b]
  set B := Real.exp b
  set E := Real.exp (a - b)
  obtain ⟨w, hwV⟩ : ∃ w : ℝ, w = (V : ℝ) - 2 := ⟨_, rfl⟩
  have hv : (V : ℝ) - 1 = w + 1 := by rw [hwV]; ring
  rw [hv, ← hwV]
  rw [← hwV] at hw hD
  have hB0 : 0 < B := by linarith
  have hD' : 0 < 1 + (w + 1) * (E / B) := by positivity
  rw [← mul_div_assoc, div_lt_div_iff₀ hD hD']
  have e1 : B * (B * E + (w + 1)) * (1 + (w + 1) * (E / B)) = (B * E + (w + 1)) * (B + (w + 1) * E) := by
    field_simp
  rw [e1]
  -- the difference of the two sides
  have h1 : 0 < E * (B + 1) + (w + 1) * E - 1 := by nlinarith
  have key := mul_pos (mul_pos (by linarith : 0 < w) (sub_pos.2 hB)) h1
  linarith

theorem voteEps_le_boxEps {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : voteEps V a b ≤ boxEps V a b := by
  rcases hb.eq_or_lt with rfl | hb0
  · refine le_of_eq ?_
    have h := voteDen_pos hV a 0
    have h' : Real.exp a + ((V : ℝ) - 1) = Real.exp (a - 0) + Real.exp 0 + ((V : ℝ) - 2) := by
      rw [sub_zero, Real.exp_zero]; ring
    have h2 := exp_boxEps_eq (by omega : 1 ≤ V) a 0
    rw [← Real.exp_eq_exp, exp_voteEps hV, h2, h', div_self h.ne', mul_zero, sub_zero, div_self, Real.exp_zero, one_mul]
    exact (boxDen_pos (by omega) a).ne'
  · rcases hV.eq_or_lt with rfl | hV3
    · exact (voteEps_two a b).le
    · exact (voteEps_lt_boxEps hV3 hb0 hba).le

/-- For a large number of candidates the parameter is close to `b`. -/
theorem voteEps_le_add_log {V : ℕ} (hV : 2 ≤ V) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    voteEps V a b ≤ b + Real.log (1 + Real.exp a / V) := by
  have hw := cast_sub_two_nonneg hV
  have hB := Real.one_le_exp hb
  have hE := Real.one_le_exp (sub_nonneg.2 hba)
  have hA := Real.exp_pos a
  have hV0 : (0 : ℝ) < V := by linarith
  rw [voteEps]
  refine add_le_add_right (Real.log_le_log (div_pos (by linarith) (voteDen_pos hV a b)) ?_) b
  rw [one_add_div hV0.ne']
  apply div_le_div₀ <;> linarith

/-- Monotonicity in `b` for all real `a`, `b`, `b'`. -/
private theorem voteEps_mono_aux {V : ℕ} (hV : 2 ≤ V) {a b b' : ℝ} (hbb' : b ≤ b') :
    voteEps V a b ≤ voteEps V a b' := by
  have hw := cast_sub_two_nonneg hV
  have hB := Real.exp_pos b
  have hBB : Real.exp b ≤ Real.exp b' := Real.exp_le_exp.2 hbb'
  have hA := Real.exp_pos a
  rw [← Real.exp_le_exp, exp_voteEps hV, exp_voteEps hV, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (voteDen_pos hV a b) (voteDen_pos hV a b')]
  have h1 : Real.exp b * Real.exp (a - b') ≤ Real.exp b' * Real.exp (a - b) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
  have h2 := mul_le_mul_of_nonneg_right hBB hw
  have h3 : 0 ≤ Real.exp a + ((V : ℝ) - 1) := by linarith
  have key := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3
  linarith

/-- The parameter does not decrease when one person controls more shards. -/
theorem voteEps_mono {V : ℕ} (hV : 2 ≤ V) (a : ℝ) {b b' : ℝ} (hbb' : b ≤ b') :
    voteEps V a b ≤ voteEps V a b' := by
  exact voteEps_mono_aux hV hbb'

/-- Losses `z j ≥ 0`: the sum of the terms `e^(z j) - 1` is largest when one item has the whole loss. -/
private theorem sum_exp_sub_one_le {κ : Type*} (S : Finset κ) (z : κ → ℝ) (hz : ∀ j, 0 ≤ z j) :
    ∑ j ∈ S, (Real.exp (z j) - 1) ≤ Real.exp (∑ j ∈ S, z j) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj, Real.exp_add]
    have h1 := Real.one_le_exp (hz j)
    have h2 := Real.one_le_exp (sum_nonneg fun k (_ : k ∈ S) => hz k)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The data of the old vector `s'` and the new vector `s` that the upper bound uses. `D` is the total loss of the items `j ≠ i`,
and `T` is the largest value of `exp (min (s j) (s' j))` for `j ≠ i`. -/
private theorem exists_vote_loss {a b : ℝ} {s s' : ι → ℝ} (hV : 2 ≤ Fintype.card ι) (h : ShardAdj a b s s') (i : ι) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 ≤ D ∧ D ≤ b ∧ s i - s' i ≤ D ∧
      T + ((Fintype.card ι : ℝ) - 2) ≤ ∑ j ∈ univ.erase i, Real.exp (s j) ∧
      ∑ j ∈ univ.erase i, Real.exp (s' j) ≤ ∑ j ∈ univ.erase i, Real.exp (s j) + T * (Real.exp D - 1) ∧
      T * Real.exp D * Real.exp (s' i) ≤ Real.exp a := by
  obtain ⟨h0, h0', hs, hs', hd⟩ := h
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ]; omega
  obtain ⟨k, hk, hmax⟩ := exists_max_image (univ.erase i) (fun j => min (s j) (s' j)) hne
  have hm0 : ∀ j, 0 ≤ min (s j) (s' j) := fun j => le_min (h0 j) (h0' j)
  have hz0 : ∀ j, 0 ≤ s' j - min (s j) (s' j) := fun j => sub_nonneg.2 (min_le_right _ _)
  have e1 := add_sum_erase univ s (mem_univ i)
  have e2 := add_sum_erase univ s' (mem_univ i)
  rw [hs] at e1
  rw [hs'] at e2
  have hσ : s i - s' i ≤ ∑ j ∈ univ.erase i, (s' j - min (s j) (s' j)) := by
    have : ∑ j ∈ univ.erase i, (s' j - s j) ≤ ∑ j ∈ univ.erase i, (s' j - min (s j) (s' j)) :=
      sum_le_sum fun j _ => sub_le_sub_left (min_le_left _ _) _
    rw [sum_sub_distrib] at this
    linarith
  refine ⟨Real.exp (min (s k) (s' k)), ∑ j ∈ univ.erase i, (s' j - min (s j) (s' j)), Real.one_le_exp (hm0 k),
    sum_nonneg fun j _ => hz0 j, ?_, hσ, ?_, ?_, ?_⟩
  · -- the total loss is at most half of the `ℓ₁` distance
    have h1 : ∑ j ∈ univ.erase i, (s' j - min (s j) (s' j)) ≤ ∑ j, (s' j - min (s j) (s' j)) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => hz0 j
    have h2 : ∑ j, |s j - s' j| = ∑ j, (2 * (s' j - min (s j) (s' j)) + (s j - s' j)) := by
      refine sum_congr rfl fun j _ => ?_
      rcases le_total (s j) (s' j) with hj | hj
      · rw [min_eq_left hj, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hj, abs_of_nonneg (by linarith)]; ring
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib s s', hs, hs'] at h2
    linarith
  · rw [← add_sum_erase _ _ hk]
    have hc : (((univ.erase i).erase k).card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
      rw [card_erase_of_mem hk, card_erase_of_mem (mem_univ i), card_univ, Nat.sub_sub, Nat.cast_sub hV]
      norm_num
    have h1 : ((univ.erase i).erase k).card • (1 : ℝ) ≤ ∑ j ∈ (univ.erase i).erase k, Real.exp (s j) :=
      card_nsmul_le_sum _ _ _ fun j _ => Real.one_le_exp (h0 j)
    rw [nsmul_eq_mul, mul_one, hc] at h1
    exact add_le_add (Real.exp_le_exp.2 (min_le_left _ _)) h1
  · -- each loss is multiplied by at most `T`; then use the concentration lemma
    have h1 := mul_le_mul_of_nonneg_left (sum_exp_sub_one_le (univ.erase i) _ hz0) (Real.exp_pos (min (s k) (s' k))).le
    refine le_trans ?_ (add_le_add_right h1 _)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h2 : Real.exp (s' j) = Real.exp (min (s j) (s' j)) * Real.exp (s' j - min (s j) (s' j)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (min (s j) (s' j)) ≤ Real.exp (min (s k) (s' k)) := Real.exp_le_exp.2 (hmax j hj)
    have h4 : Real.exp (min (s j) (s' j)) ≤ Real.exp (s j) := Real.exp_le_exp.2 (min_le_left _ _)
    have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 (Real.one_le_exp (hz0 j)))
    linarith
  · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : min (s k) (s' k) ≤ ∑ j ∈ univ.erase i, min (s j) (s' j) :=
      single_le_sum (f := fun j => min (s j) (s' j)) (fun j _ => hm0 j) hk
    rw [sum_sub_distrib]
    linarith

/-- The algebra of the upper bound: `X = e^(s' i)`, `Z = e^(s i - s' i)`, `C = e^D`, `B = e^b`, `E = e^(a - b)`, `W = V - 2`. -/
private theorem vote_ratio_le {X Z C T B E W S S' : ℝ} (hX : 1 ≤ X) (hZ : 0 < Z) (hZC : Z ≤ C) (hC : 1 ≤ C) (hCB : C ≤ B)
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hW : 0 ≤ W) (hS : T + W ≤ S) (hS' : S' ≤ S + T * (C - 1)) (hS0 : 0 ≤ S')
    (hA : T * C * X ≤ B * E) :
    Z * (X + S') / (X * Z + S) ≤ B * ((B * E + (W + 1)) / (E + B + W)) := by
  have hB : 1 ≤ B := hC.trans hCB
  have hSpos : 0 < S := by linarith
  -- the ratio increases in `Z`
  have s1 : Z * (X + S') / (X * Z + S) ≤ C * (X + S') / (X * C + S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 hZC) hSpos.le) (by linarith : 0 ≤ X + S')
    linarith
  refine s1.trans ?_
  have hBK : B ≤ B * ((B * E + (W + 1)) / (E + B + W)) := by
    refine le_mul_of_one_le_right (by linarith) ((one_le_div (by positivity)).2 ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hE)]
  rcases le_total T X with hTX | hTX
  · -- the denominator does not decrease by more than the numerator: the ratio is at most `C`
    refine le_trans ?_ (hCB.trans hBK)
    rw [div_le_iff₀ (by positivity)]
    have := mul_nonneg (sub_nonneg.2 hTX) (sub_nonneg.2 hC)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · -- the ratio decreases in `S`
    have s2 : C * (X + S') / (X * C + S) ≤ C * (X + W + T * C) / (X * C + W + T) := by
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hS' (by positivity : 0 ≤ X * C + W + T)
      have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hTX) (sub_nonneg.2 hC)) (sub_nonneg.2 hS)
      linarith
    -- the ratio increases in `T`, up to `T = M / C` with `M = B E / X`
    obtain ⟨M, hM⟩ : ∃ M, M * X = B * E := ⟨B * E / X, div_mul_cancel₀ _ (by positivity)⟩
    have hTM : T * C ≤ M := le_of_mul_le_mul_right (hA.trans hM.ge) (by linarith)
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hTM
    have s3 : C * (X + W + T * C) / (X * C + W + T) ≤ C * (X + W + M) / (X * C + W + M / C) := by
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      obtain ⟨N, hN⟩ : ∃ N, N = M / C := ⟨_, rfl⟩
      have hMN : M = N * C := by rw [hN, div_mul_cancel₀ _ (by positivity)]
      rw [← hN, hMN]
      have hTN : T ≤ N := le_of_mul_le_mul_right (hTM.trans hMN.le) (by linarith)
      have h1 : 0 ≤ W * (C - 1) + X * (C * C - 1) := by
        have := mul_nonneg hW (sub_nonneg.2 hC)
        have : 0 ≤ X * (C * C - 1) := mul_nonneg (by linarith) (by nlinarith)
        linarith
      have h2 := mul_nonneg (sub_nonneg.2 hTN) h1
      linarith
    -- the ratio increases in `C`
    have s4 : C * (X + W + M) / (X * C + W + M / C) ≤ B * (X + W + M) / (X * B + W + M / B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : C * (M / B) ≤ B * (M / C) := by
        have : M / B ≤ M / C := by gcongr
        exact mul_le_mul hCB this (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hCB hW
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ X + W + M)
      linarith
    refine (s2.trans s3).trans (s4.trans ?_)
    -- the worst old vector has `X = 1`
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨N, hN⟩ : ∃ N, N = M / B := ⟨_, rfl⟩
    have hMN : M = N * B := by rw [hN, div_mul_cancel₀ _ (by positivity)]
    have hN0 : 0 < N := by rw [hN]; positivity
    have hEN : E = N * X := by
      have : B * E = B * (N * X) := by rw [← hM, hMN]; ring
      exact mul_left_cancel₀ (by positivity) this
    rw [← hN, hMN, hEN]
    have hX1 := sub_nonneg.2 hX
    have hB1 := sub_nonneg.2 hB
    have k1 : 0 ≤ W * ((X - 1) * ((N + 1) * (B - 1))) := by positivity
    have k2 : 0 ≤ N * ((X - 1) * (X + 1)) * ((B - 1) * (B + 1)) := by positivity
    linarith

/-- **The upper bound.** For neighbouring vote vectors, the probability of each item changes by a factor of at most
`exp (voteEps V a b)`, where `V` is the number of candidates. -/
theorem softmax_le_of_shardAdj {a b : ℝ} {s s' : ι → ℝ} (hV : 2 ≤ Fintype.card ι) (h : ShardAdj a b s s') (i : ι) :
    softmax s i ≤ Real.exp (voteEps (Fintype.card ι) a b) * softmax s' i := by
  obtain ⟨T, D, hT, hD0, hDb, hσ, hS, hS', hA⟩ := exists_vote_loss hV h i
  have hw := cast_sub_two_nonneg hV
  have hZ : Real.exp (s i) = Real.exp (s' i) * Real.exp (s i - s' i) := by
    rw [← Real.exp_add]; congr 1; ring
  have hS0 : 0 ≤ ∑ j ∈ univ.erase i, Real.exp (s' j) := sum_nonneg fun j _ => (Real.exp_pos _).le
  -- the hypotheses do not include `b ≤ a`: use `b₁ = min b a`, because the total loss `D` is also at most `a`
  have hDa : D ≤ a := by
    rw [← Real.exp_le_exp]
    refine le_trans ?_ hA
    have h1 := one_le_mul_of_one_le_of_one_le hT (Real.one_le_exp (h.2.1 i))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos D).le
    linarith
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = min b a := ⟨_, rfl⟩
  have hDb₁ : D ≤ b₁ := hb₁ ▸ le_min hDb hDa
  have hba : b₁ ≤ a := hb₁ ▸ min_le_right _ _
  have hmono : voteEps (Fintype.card ι) a b₁ ≤ voteEps (Fintype.card ι) a b :=
    voteEps_mono_aux hV (hb₁ ▸ min_le_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hmono) (softmax_pos s' i).le)
  rw [exp_eq_mul_sub a b₁] at hA
  rw [exp_voteEps hV, softmax, softmax, ← add_sum_erase univ (fun j => Real.exp (s j)) (mem_univ i),
    ← add_sum_erase univ (fun j => Real.exp (s' j)) (mem_univ i), hZ, exp_eq_mul_sub a b₁]
  have key := vote_ratio_le (Real.one_le_exp (h.2.1 i)) (Real.exp_pos (s i - s' i)) (Real.exp_le_exp.2 hσ)
    (Real.one_le_exp hD0) (Real.exp_le_exp.2 hDb₁) hT (Real.one_le_exp (sub_nonneg.2 hba)) hw hS hS' hS0 hA
  have e1 : (Fintype.card ι : ℝ) - 2 + 1 = (Fintype.card ι : ℝ) - 1 := by ring
  rw [e1] at key
  have hX := Real.exp_pos (s' i)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right key hX.le)
  ring

omit [DecidableEq ι] in
private theorem two_le_card {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) : 2 ≤ Fintype.card ι :=
  Fintype.one_lt_card_iff.2 ⟨i₀, i₁, h01⟩

/-- The sum of a function that is constant outside two items. -/
private theorem sum_two_add_const {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) (f : ι → ℝ) (c : ℝ) (hf : ∀ j, j ≠ i₀ → j ≠ i₁ → f j = c) :
    ∑ j, f j = f i₀ + f i₁ + ((Fintype.card ι : ℝ) - 2) * c := by
  have h1 : i₁ ∈ univ.erase i₀ := mem_erase.2 ⟨h01.symm, mem_univ _⟩
  rw [← add_sum_erase univ f (mem_univ i₀), ← add_sum_erase _ f h1, add_assoc,
    sum_congr rfl fun j hj => hf j (ne_of_mem_erase (mem_of_mem_erase hj)) (ne_of_mem_erase hj), sum_const,
    card_erase_of_mem h1, card_erase_of_mem (mem_univ i₀), card_univ, Nat.sub_sub, nsmul_eq_mul, Nat.cast_sub (two_le_card h01)]
  norm_num

/-- **The bound is attained.** All the scaled score `a` is on the item `i₁`; then `b` units of it move to the item `i₀`. -/
theorem softmax_vote_attains {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁) :
    ∃ s s' : ι → ℝ, ShardAdj a b s s' ∧
      softmax s i₀ = Real.exp (voteEps (Fintype.card ι) a b) * softmax s' i₀ := by
  have hV := two_le_card h01
  have hD := voteDen_pos hV a b
  have hw := cast_sub_two_nonneg hV
  refine ⟨fun j => if j = i₀ then b else if j = i₁ then a - b else 0, fun j => if j = i₁ then a else 0,
    ⟨fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only; split_ifs <;> linarith
  · dsimp only; split_ifs <;> linarith
  · rw [sum_two_add_const h01 _ 0 fun j h0 h1 => by simp [h0, h1]]
    simp [h01.symm]
  · simp
  · rw [sum_two_add_const h01 _ 0 fun j h0 h1 => by simp [h0, h1]]
    simp only [ite_true, h01, h01.symm, ite_false, sub_zero, mul_zero, add_zero]
    rw [abs_of_nonneg hb, show a - b - a = -b by ring, abs_neg, abs_of_nonneg hb]
    linarith
  · rw [exp_voteEps hV, softmax, softmax, sum_two_add_const h01 _ 1 fun j h0 h1 => by simp [h0, h1],
      sum_two_add_const h01 _ 1 fun j h0 h1 => by simp [h1]]
    simp only [ite_true, h01, h01.symm, ite_false, Real.exp_zero, mul_one]
    have hA := Real.exp_pos a
    have e1 : Real.exp b + Real.exp (a - b) + ((Fintype.card ι : ℝ) - 2) =
        Real.exp (a - b) + Real.exp b + ((Fintype.card ι : ℝ) - 2) := by ring
    have e2 : 1 + Real.exp a + ((Fintype.card ι : ℝ) - 2) = Real.exp a + ((Fintype.card ι : ℝ) - 1) := by ring
    have h2 : Real.exp a + ((Fintype.card ι : ℝ) - 1) ≠ 0 := by linarith
    rw [e1, e2]
    field_simp

/-- **The exact parameter.** For at least two candidates and `0 ≤ b ≤ a`, softmax sampling from the vote counts is `ε`-DP for all
neighbouring vote vectors if and only if `ε ≥ voteEps V a b`. -/
theorem softmax_vote_iff {a b ε : ℝ} (hV : 2 ≤ Fintype.card ι) (hb : 0 ≤ b) (hba : b ≤ a) :
    (∀ s s' : ι → ℝ, ShardAdj a b s s' → ∀ i, softmax s i ≤ Real.exp ε * softmax s' i) ↔
      voteEps (Fintype.card ι) a b ≤ ε := by
  constructor
  · intro h
    obtain ⟨i₀, i₁, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    obtain ⟨s, s', hs, he⟩ := softmax_vote_attains hb hba h01
    have h1 := h s s' hs i₀
    rw [he] at h1
    exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h1 (softmax_pos s' i₀))
  · intro h s s' hs i
    exact (softmax_le_of_shardAdj hV hs i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (softmax_pos s' i).le)

end DPLean
