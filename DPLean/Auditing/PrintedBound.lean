import DPLean.Auditing.OneRun

/-!
# The printed approximate-DP bound for auditing with one training run

**The setting.** Steinke, Nasr and Jagielski, *Privacy Auditing with One (1) Training Run* (arXiv 2305.08846, NeurIPS 2023), give
an upper bound for the number `W` of correct guesses of an auditor. There are `m` canaries. Each canary has one secret bit. The
bits are uniform and independent. The mechanism `M` is `(ε, δ)`-DP, and the neighbouring relation is the replacement of one secret
bit. The auditor makes at most `r` guesses. With `p = e^ε / (1 + e^ε)` and `f(v) = P[Bin(r, p) ≥ v]`, the inequality as printed is

`P[W ≥ v] ≤ f(v) + 2 m δ · max_{1 ≤ i ≤ m} (f(v - i) - f(v)) / i`.

This is Corollary 5.4 of the full paper. It is the case of ternary guesses of Theorem 5.2 of the full paper. Theorem 3.1 of the
conference paper has the same formula, for an algorithm with fixed numbers of positive and negative guesses. The right-hand side
is `printedBound m r v ε δ` here.

**The results.**

* *Two canaries.* For `m = r = 2`, `e^ε = 3`, `δ = 1/20`, `v = 1`, the inequality as printed fails. The explicit mechanism
  `twoMech` is `(log 3, 1/20)`-DP (`twoMech_dp`). It has `P[W ≥ 1] = 61/64` (`twoMech_power`). The printed value is
  `19/20 = 61/64 - 1/320` (`printedBound_two`, `printedBound_two_lt`). The exact bound of `DPLean.Auditing.OneRun` is also
  `61/64` (`auditBound_two`), so that theorem agrees with the example.
* *Six canaries, three positive and three negative guesses.* For `m = r = 6`, `e^ε = 1`, `δ = 1/20`, `v = 1`, the inequality as
  printed fails also with fixed numbers of guesses. The mechanism `sixMech` is `(0, 1/20)`-DP (`sixMech_dp`). Each output has
  three positive and three negative guesses (`sixMech_counts`). It has `P[W ≥ 1] = 1` (`sixMech_power`). The printed value is
  `159/160` (`printedBound_six`, `printedBound_six_lt`).
* *The part that stays valid.* If `f(v) ≤ p`, the inequality as printed is true for each mechanism and each auditor with at most
  `r` guesses (`printedBound_valid`). For `ε ≥ 0` this includes each case in which the printed value is at most `1/2`
  (`printedBound_valid_of_le_half`). So the usual small significance levels are safe. For `δ = 0` the printed value is `f(v)`
  (`printedBound_zero_delta`), and the inequality is true for all thresholds `1 ≤ v ≤ r` (`printedBound_valid_pure`).
* *The exact range of failure.* `printedBound_fails_iff` gives the necessary and sufficient condition on `m, r, v, ε, δ` for the
  existence of a mechanism for which the inequality as printed fails.

**The proof.** The two examples are finite tables. The sum of the positive parts of `P(t) - e^ε Q(t)` gives the DP inequality for
all events. For the valid part, let `B = f(v)`, `L = 1 - B`, `q = 1 - p`, `b = P[Bin(r, p) = v]`, let `A` be the printed maximum,
and let `D = E[(v - X)_+]` for `X ~ Bin(r, p)`. The definition of `A` gives `L² ≤ 2 A D`. A telescoping sum gives `D B ≤ q v b`. If
`B ≤ p`, then `q ≤ L`, and thus `B L / (v b) ≤ 2 A`. The upper bound `f(v) + m δ B L / (v b)` (`oneRun_audit_upper`; the exact
maximum is the minimum of this expression and `1`) is then at most the printed bound.

**The step in the published proof.** The referee report of this project locates the cause in the proof of Proposition 5.7 of the
full paper. That proof first shows a conditional domination for a truncated score and then uses an independent convolution. Also for
a fixed output, the count of failures can depend on the earlier secret bits, and thus on the earlier correct guesses. The joint
domination that the proof needs has no justification. This diagnosis comes from the referee report. This file does not formalize
that proof.

**Limits.** The mechanisms are mathematical mechanisms on secret bits. They are not training algorithms. The examples are about low
thresholds, where the reference tail is large (`15/16` and `63/64`). They do not show a failure at a usual significance level.
`printedBound_valid` is about ternary guesses with the binomial reference law (Corollary 5.4, and Theorem 3.1 of the conference
paper). It says nothing about real-valued guesses and general reference laws in Theorem 5.2. The threshold `v` is a natural
number. This is sufficient, because `W` is an integer. In the papers one secret bit says whether one auditing example is
in the data, so the replacement of one bit is the addition or the removal of one example. This file does not formalize the sorting
step of Algorithm 1 of the conference paper. The report explains how that algorithm can produce the six-canary mechanism.

**Earlier work.** The inequality is from Steinke, Nasr and Jagielski, arXiv 2305.08846. The report checked the arXiv version
history (one version, 15 May 2023), the conference paper and its supplement, and found no erratum. It also checked Mahloujifar,
Melis and Chaudhuri (arXiv 2410.22235), Xiang et al. (arXiv 2509.08704 and 2501.17750), Keinan et al. (arXiv 2503.07199), and arXiv
2606.12733, 2606.10481 and 2612.15603. Appendix C.3 of arXiv 2509.08704 discusses dependence between the errors for a different
theorem. We did not find an earlier note of the examples in this file or of the condition `f(v) ≤ p`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

/-- The slope `max_{1 ≤ i ≤ m} (f(v - i) - f(v)) / i` of the printed bound, with `f(v) = P[Bin(r, p) ≥ v]`. The index `i : Fin m`
stands for `i + 1`. The subtraction `v - i` is the subtraction of natural numbers. For `i > v` it gives `f(0) = 1`, and this is
the correct value of `P[Bin(r, p) ≥ v - i]` for the negative number `v - i`. For `m = 0` the value is `0`. -/
noncomputable def printedSlope (m r v : ℕ) (p : ℝ) : ℝ :=
  ⨆ i : Fin m, (binTail r p (v - (i + 1)) - binTail r p v) / ((i : ℝ) + 1)

/-- The right-hand side of the approximate-DP bound as printed in Corollary 5.4 of arXiv 2305.08846 (and Theorem 3.1 of the
conference paper): `f(v) + 2 m δ · max_{1 ≤ i ≤ m} (f(v - i) - f(v)) / i`, with `f(v) = P[Bin(r, p) ≥ v]` and
`p = e^ε / (1 + e^ε)`. For `i > v` the term `f(v - i)` is `1`; see `printedSlope`. There is no cap at `1`. -/
noncomputable def printedBound (m r v : ℕ) (ε δ : ℝ) : ℝ :=
  binTail r (guessProb ε 2) v + 2 * m * δ * printedSlope m r v (guessProb ε 2)

/-! ### The binomial law -/

private lemma gp_pos (ε : ℝ) : 0 < guessProb ε 2 := by
  have := Real.exp_pos ε
  unfold guessProb
  apply div_pos <;> push_cast <;> linarith

private lemma gp_lt_one (ε : ℝ) : guessProb ε 2 < 1 := by
  have := Real.exp_pos ε
  unfold guessProb
  rw [div_lt_one] <;> push_cast <;> linarith

private lemma bp_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r j : ℕ) : 0 ≤ binPoint r p j := by
  have : 0 < 1 - p := by linarith
  unfold binPoint; positivity

private lemma bp_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r j : ℕ} (hj : j ≤ r) : 0 < binPoint r p j := by
  have : 0 < 1 - p := by linarith
  have := Nat.choose_pos hj
  unfold binPoint; positivity

/-- `(1 - p) (j + 1) b_{j+1} = p (r - j) b_j`. -/
private lemma bp_succ (p : ℝ) {r j : ℕ} (hj : j ≤ r) :
    (1 - p) * (((j : ℝ) + 1) * binPoint r p (j + 1)) = p * ((r - j) * binPoint r p j) := by
  rcases hj.eq_or_lt with rfl | hlt
  · simp [binPoint]
  · have hc : ((r.choose (j + 1) : ℕ) : ℝ) * (j + 1) = r.choose j * (r - j) := by
      have := Nat.choose_succ_right_eq r j
      rw [← Nat.cast_sub hj]
      exact_mod_cast this
    unfold binPoint
    obtain ⟨d, rfl⟩ : ∃ d, r = j + 1 + d := ⟨r - (j + 1), by omega⟩
    rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega, pow_succ, pow_succ]
    linear_combination (1 - p) * p ^ j * p * (1 - p) ^ d * hc

/-- `P[Bin(r, p) < n]`. -/
private noncomputable def low (r : ℕ) (p : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, binPoint r p j

private lemma low_succ (r : ℕ) (p : ℝ) (n : ℕ) : low r p (n + 1) = low r p n + binPoint r p n :=
  sum_range_succ _ _

private lemma low_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r n : ℕ) : 0 ≤ low r p n :=
  sum_nonneg fun _ _ => bp_nonneg hp hp1 _ _

private lemma low_all (r : ℕ) (p : ℝ) : low r p (r + 1) = 1 := by
  have := add_pow p (1 - p) r
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  unfold binPoint; ring

private lemma tail_eq (r : ℕ) (p : ℝ) {v : ℕ} (hv : v ≤ r + 1) : binTail r p v = 1 - low r p v := by
  have h : low r p v + binTail r p v = low r p (r + 1) := sum_range_add_sum_Ico _ hv
  rw [low_all] at h
  linarith

private lemma tail_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r v : ℕ) : 0 ≤ binTail r p v :=
  sum_nonneg fun _ _ => bp_nonneg hp hp1 _ _

private lemma tail_zero (r : ℕ) (p : ℝ) : binTail r p 0 = 1 := by
  rw [tail_eq r p (Nat.zero_le _)]; simp [low]

private lemma tail_one (r : ℕ) (p : ℝ) : binTail r p 1 = 1 - (1 - p) ^ r := by
  rw [tail_eq r p (by omega)]; simp [low, binPoint]

private lemma tail_anti {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    binTail r p b ≤ binTail r p a :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left h) fun _ _ _ => bp_nonneg hp hp1 _ _

/-! ### The slope of the printed bound -/

private lemma le_slope {m r v i : ℕ} (p : ℝ) (hi : 1 ≤ i) (him : i ≤ m) :
    binTail r p (v - i) - binTail r p v ≤ i * printedSlope m r v p := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := le_ciSup (Set.finite_range fun i : Fin m =>
    (binTail r p (v - (i + 1)) - binTail r p v) / ((i : ℝ) + 1)).bddAbove ⟨k, by omega⟩
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hk] at h
  push_cast
  rw [mul_comm]
  exact h

private lemma slope_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (m r v : ℕ) : 0 ≤ printedSlope m r v p :=
  Real.iSup_nonneg fun i => div_nonneg (sub_nonneg.2 (tail_anti hp hp1 r (by omega))) (by positivity)

/-- For `v = 1` the maximum is at `i = 1`. -/
private lemma slope_one {p : ℝ} (hp1 : p < 1) {m : ℕ} (r : ℕ) (hm : 1 ≤ m) :
    printedSlope m r 1 p = (1 - p) ^ r := by
  have hq : 0 ≤ (1 - p) ^ r := pow_nonneg (by linarith) r
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    rw [show 1 - ((i : ℕ) + 1) = 0 by omega, tail_zero, tail_one, sub_sub_cancel]
    exact div_le_self hq (by linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)])
  · have := le_slope (r := r) (v := 1) p le_rfl hm
    simpa [tail_zero, tail_one] using this

/-- The printed value for the threshold `v = 1`: `1 - q^r + 2 m δ q^r` with `q = 1 - p`. -/
theorem printedBound_one {m : ℕ} (r : ℕ) (hm : 1 ≤ m) (ε δ : ℝ) :
    printedBound m r 1 ε δ = 1 - (1 - guessProb ε 2) ^ r + 2 * m * δ * (1 - guessProb ε 2) ^ r := by
  rw [printedBound, slope_one (gp_lt_one ε) r hm, tail_one]

/-- For `δ = 0` the printed value is the binomial tail. -/
theorem printedBound_zero_delta (m r v : ℕ) (ε : ℝ) :
    printedBound m r v ε 0 = binTail r (guessProb ε 2) v := by simp [printedBound]

/-! ### Mechanisms given by a finite table -/

/-- The law on a finite type with the point masses `w`. It is a probability law if `w ≥ 0` and `∑ t, w t = 1`. -/
noncomputable def tableLaw {α : Type*} [Fintype α] [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  ∑ t, ENNReal.ofReal (w t) • Measure.dirac t

private lemma tableLaw_real {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {w : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (S : Set α) [DecidablePred (· ∈ S)] :
    (tableLaw w).real S = ∑ t, if t ∈ S then w t else 0 := by
  rw [tableLaw, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun t _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ S <;> simp [h, hw t]
  · intro t _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : t ∈ S <;> simp [h]

private lemma tableLaw_prob {α : Type*} [Fintype α] [MeasurableSpace α] {w : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (h1 : ∑ t, w t = 1) : IsProbabilityMeasure (tableLaw w) := by
  constructor
  rw [tableLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hw t, h1, ENNReal.ofReal_one]

/-- The DP inequality for all events follows from the sum of the positive parts. -/
private lemma tableLaw_dp {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {w w' : α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hw' : ∀ t, 0 ≤ w' t) {E δ : ℝ} (h : ∑ t, max 0 (w t - E * w' t) ≤ δ) (S : Set α) :
    (tableLaw w).real S ≤ E * (tableLaw w').real S + δ := by
  classical
  rw [tableLaw_real hw, tableLaw_real hw', mul_sum, ← sub_le_iff_le_add', ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun t _ => ?_) h
  split_ifs
  · exact le_max_right _ _
  · simp

/-! ### Two canaries -/

/-- The mass of one vector of two guesses, as a function of the number of correct guesses: `15/320`, `61/320`, `183/320`. -/
noncomputable def twoMass : ℕ → ℝ
  | 0 => 15 / 320
  | 1 => 61 / 320
  | _ => 183 / 320

/-- The mass of the guess vector `t` for the secret bits `s`. -/
noncomputable def twoWeight (s t : Fin 2 → Bool) : ℝ :=
  twoMass ((if t 0 = s 0 then 1 else 0) + if t 1 = s 1 then 1 else 0)

private lemma twoWeight_nonneg (s t : Fin 2 → Bool) : 0 ≤ twoWeight s t := by
  unfold twoWeight twoMass
  split <;> norm_num

private lemma sum_two (F : (Fin 2 → Bool) → ℝ) :
    ∑ t, F t = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm F]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv]

/-- **The mechanism with two canaries.** The secrets are two bits `s`, and the output is a vector `t` of two bits, the two guesses.
The mass of `t` is `15/320` if no guess is correct, `61/320` if exactly one guess is correct, and `183/320` if both are correct.
This is the mixture, with the weights `3/4` and `1/4`, of randomized response with `p = 3/4` and of the same law conditioned on at
least one correct guess. It is a mathematical mechanism on secret bits, not a training algorithm. -/
noncomputable def twoMech (s : Fin 2 → Bool) : Measure (Fin 2 → Bool) := tableLaw (twoWeight s)

/-- The auditor that guesses each bit of the output. It never abstains. -/
def guessAll {m : ℕ} (t : Fin m → Bool) : Fin m → Option Bool := fun i => some (t i)

/-- The auditor `guessAll` makes `m` guesses. -/
theorem guessCount_guessAll {m : ℕ} (t : Fin m → Bool) : guessCount (guessAll t) = m := by
  simp [guessCount, guessAll]

private lemma bool_vec (s : Fin 2 → Bool) : s = ![s 0, s 1] := by
  funext i; fin_cases i <;> rfl

instance twoMech_prob (s : Fin 2 → Bool) : IsProbabilityMeasure (twoMech s) := by
  refine tableLaw_prob (twoWeight_nonneg s) ?_
  rw [sum_two]
  cases h0 : s 0 <;> cases h1 : s 1 <;> simp [twoWeight, twoMass, h0, h1] <;> norm_num

/-- The mechanism `twoMech` is `(log 3, 1/20)`-DP for the replacement of one secret bit. -/
theorem twoMech_dp : SecretDP (Real.log 3) (1 / 20) twoMech := by
  intro s i a S _
  rw [Real.exp_log (by norm_num)]
  refine tableLaw_dp (twoWeight_nonneg _) (twoWeight_nonneg _) ?_ S
  rw [sum_two]
  fin_cases i <;> cases a <;> cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [twoWeight, twoMass, h0, h1] <;> norm_num

private lemma correctGuesses_two (s t : Fin 2 → Bool) :
    correctGuesses s (guessAll t) = (if t 0 = s 0 then 1 else 0) + if t 1 = s 1 then 1 else 0 := by
  rw [correctGuesses, card_filter, Fin.sum_univ_two]
  simp only [guessAll, Option.some.injEq]

/-- The probability of at least one correct guess is `61/64`. -/
theorem twoMech_power : auditPower twoMech guessAll 1 = 61 / 64 := by
  classical
  have h : ∀ s, (twoMech s).real {t | 1 ≤ correctGuesses s (guessAll t)} = 61 / 64 := by
    intro s
    rw [twoMech, tableLaw_real (twoWeight_nonneg s), sum_two]
    cases h0 : s 0 <;> cases h1 : s 1 <;>
      simp [twoWeight, twoMass, h0, h1, correctGuesses_two] <;> norm_num
  simp [auditPower, h]

private lemma gp_log_three : guessProb (Real.log 3) 2 = 3 / 4 := by
  rw [guessProb, Real.exp_log (by norm_num)]; norm_num

/-- The printed value for `m = r = 2`, `v = 1`, `e^ε = 3`, `δ = 1/20` is `19/20`. -/
theorem printedBound_two : printedBound 2 2 1 (Real.log 3) (1 / 20) = 19 / 20 := by
  rw [printedBound_one 2 (by norm_num), gp_log_three]; norm_num

/-- The exact bound of `oneRun_audit_upper` for the same parameters is `61/64`. The mechanism `twoMech` attains it. -/
theorem auditBound_two : auditBound 2 2 2 1 (Real.log 3) (1 / 20) = 61 / 64 := by
  rw [auditBound, gp_log_three, tail_one]; norm_num [binPoint]

/-- **The inequality as printed fails for these parameters**: `m = r = 2`, `e^ε = 3`, `δ = 1/20`, `v = 1` (Theorem 5.2 and
Corollary 5.4 of arXiv 2305.08846). The neighbouring relation is the replacement of one secret bit. The difference is `1/320`. -/
theorem printedBound_two_lt :
    printedBound 2 2 1 (Real.log 3) (1 / 20) < auditPower twoMech guessAll 1 := by
  rw [printedBound_two, twoMech_power]; norm_num

/-! ### Six canaries, three positive and three negative guesses -/

/-- The vectors of six guesses with exactly three positive guesses. There are twenty. -/
def sixBalanced : Finset (Fin 6 → Bool) := univ.filter fun t => #(univ.filter fun i => t i = true) = 3

private lemma card_sixBalanced : #sixBalanced = 20 := by
  have h : #sixBalanced = #(powersetCard 3 (univ : Finset (Fin 6))) := by
    refine card_bij' (fun t _ => univ.filter fun i => t i = true) (fun T _ i => decide (i ∈ T)) ?_ ?_ ?_ ?_
    · intro t ht
      simpa [sixBalanced, mem_powersetCard] using ht
    · intro T hT
      simpa [sixBalanced, mem_powersetCard] using hT
    · intro t _
      funext i; simp
    · intro T _
      ext i; simp
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]
  rfl

/-- The vector in which each guess is wrong. -/
def sixOpposite (s : Fin 6 → Bool) : Fin 6 → Bool := fun i => !s i

/-- The mass of the guess vector `t` for the secret bits `s`: uniform on `sixBalanced` without `sixOpposite s`. -/
noncomputable def sixWeight (s t : Fin 6 → Bool) : ℝ :=
  if t ∈ sixBalanced.erase (sixOpposite s) then (#(sixBalanced.erase (sixOpposite s)) : ℝ)⁻¹ else 0

private lemma sixWeight_nonneg (s t : Fin 6 → Bool) : 0 ≤ sixWeight s t := by
  unfold sixWeight; split_ifs <;> positivity

/-- **The mechanism with six canaries.** For the secret bits `s`, the output is uniform on the vectors of six guesses with three
positive and three negative guesses, without the vector in which each guess is wrong. So it is uniform on nineteen vectors if `s`
has three ones, and on twenty vectors if not. It is a mathematical mechanism on secret bits, not a training algorithm. -/
noncomputable def sixMech (s : Fin 6 → Bool) : Measure (Fin 6 → Bool) := tableLaw (sixWeight s)

private lemma card_erase_pos (s : Fin 6 → Bool) : 0 < #(sixBalanced.erase (sixOpposite s)) := by
  have := pred_card_le_card_erase (s := sixBalanced) (a := sixOpposite s)
  rw [card_sixBalanced] at this
  omega

instance sixMech_prob (s : Fin 6 → Bool) : IsProbabilityMeasure (sixMech s) := by
  refine tableLaw_prob (sixWeight_nonneg s) ?_
  have := card_erase_pos s
  simp only [sixWeight]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- If one bit changes, the number of ones changes. So two neighbours are not both balanced. -/
private lemma opposite_update {s : Fin 6 → Bool} {i : Fin 6} {a : Bool} (ha : a ≠ s i)
    (h : sixOpposite s ∈ sixBalanced) : sixOpposite (Function.update s i a) ∉ sixBalanced := by
  intro h'
  simp only [sixBalanced, mem_filter, mem_univ, true_and, card_filter] at h h'
  rw [← add_sum_erase _ _ (mem_univ i)] at h h'
  have hrest : ∑ j ∈ univ.erase i, (if sixOpposite (Function.update s i a) j = true then 1 else 0) =
      ∑ j ∈ univ.erase i, if sixOpposite s j = true then 1 else 0 :=
    sum_congr rfl fun j hj => by simp [sixOpposite, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hrest] at h'
  have hi : a = !s i := by cases a <;> cases hs : s i <;> simp_all
  simp only [sixOpposite, Function.update_self, hi] at h h'
  cases hs : s i <;> simp [hs] at h h' <;> omega

/-- The mechanism `sixMech` is `(0, 1/20)`-DP for the replacement of one secret bit. -/
theorem sixMech_dp : SecretDP 0 (1 / 20) sixMech := by
  intro s i a S _
  rw [Real.exp_zero]
  refine tableLaw_dp (sixWeight_nonneg _) (sixWeight_nonneg _) ?_ S
  by_cases ha : a = s i
  · rw [ha, Function.update_eq_self]; simp
  by_cases h : sixOpposite s ∈ sixBalanced
  · -- nineteen points against twenty points
    have h' := opposite_update ha h
    have c : #(sixBalanced.erase (sixOpposite s)) = 19 := by rw [card_erase_of_mem h, card_sixBalanced]
    calc _ ≤ ∑ t, if t ∈ sixBalanced.erase (sixOpposite s) then (1 / 19 - 1 / 20 : ℝ) else 0 := by
          refine sum_le_sum fun t _ => ?_
          unfold sixWeight
          rw [c, erase_eq_of_notMem h', card_sixBalanced]
          by_cases ht : t ∈ sixBalanced.erase (sixOpposite s)
          · simp only [ht, mem_of_mem_erase ht, ite_true]; norm_num
          · simp only [ht, ite_false]
            split_ifs <;> norm_num
      _ = 1 / 20 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, c]; norm_num
  · rw [show (1 / 20 : ℝ) = ∑ t, if t = sixOpposite (Function.update s i a) then (1 / 20 : ℝ) else 0 by simp]
    refine sum_le_sum fun t _ => ?_
    unfold sixWeight
    rw [erase_eq_of_notMem h, card_sixBalanced]
    by_cases ht : t = sixOpposite (Function.update s i a)
    · simp only [ht, notMem_erase, ite_true, ite_false]
      split_ifs <;> norm_num
    · have hle : #(sixBalanced.erase (sixOpposite (Function.update s i a))) ≤ 20 := by
        rw [← card_sixBalanced]; exact card_erase_le
      have hpos := card_erase_pos (Function.update s i a)
      by_cases hb : t ∈ sixBalanced
      · simp only [hb, mem_erase, ne_eq, ht, not_false_eq_true, and_self, ite_true, ite_false]
        refine max_le le_rfl ?_
        rw [one_mul, sub_nonpos]
        exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle)
      · simp [hb, ht]

private lemma sixMech_ae {s : Fin 6 → Bool} {P : (Fin 6 → Bool) → Prop}
    (h : ∀ t ∈ sixBalanced, t ≠ sixOpposite s → P t) : ∀ᵐ t ∂(sixMech s), P t := by
  classical
  rw [ae_iff, ← measureReal_eq_zero_iff, sixMech, tableLaw_real (sixWeight_nonneg s)]
  refine sum_eq_zero fun t _ => ?_
  split_ifs with ht
  · unfold sixWeight
    rw [ite_eq_right]
    intro hm
    exact ht (h t (mem_of_mem_erase hm) (ne_of_mem_erase hm))
  · rfl

/-- Each output of `sixMech` has exactly three positive and exactly three negative guesses. -/
theorem sixMech_counts (s : Fin 6 → Bool) : ∀ᵐ t ∂(sixMech s),
    #(univ.filter fun i => guessAll t i = some true) = 3 ∧
      #(univ.filter fun i => guessAll t i = some false) = 3 := by
  refine sixMech_ae fun t ht _ => ?_
  simp only [sixBalanced, mem_filter, mem_univ, true_and] at ht
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun i => t i = true)
  rw [ht, card_univ, Fintype.card_fin] at h
  simp only [Bool.not_eq_true] at h
  simp only [guessAll, Option.some.injEq]
  exact ⟨ht, by omega⟩

/-- The mechanism `sixMech` always gives at least one correct guess. -/
theorem sixMech_power : auditPower sixMech guessAll 1 = 1 := by
  have h : ∀ s, (sixMech s).real {t | 1 ≤ correctGuesses s (guessAll t)} = 1 := by
    intro s
    rw [← probReal_univ (μ := sixMech s)]
    refine measureReal_congr ?_
    have hae : ∀ᵐ t ∂(sixMech s), 1 ≤ correctGuesses s (guessAll t) := by
      refine sixMech_ae fun t _ ht => ?_
      by_contra hc
      apply ht
      funext i
      have h0 : correctGuesses s (guessAll t) = 0 := by omega
      rw [correctGuesses, card_eq_zero, filter_eq_empty_iff] at h0
      have := h0 (mem_univ i)
      simp only [guessAll, Option.some.injEq] at this
      simp only [sixOpposite]
      cases h1 : t i <;> cases h2 : s i <;> simp_all
    filter_upwards [hae] with t ht
    exact propext ⟨fun _ => trivial, fun _ => ht⟩
  simp [auditPower, h]

/-- The printed value for `m = r = 6`, `v = 1`, `ε = 0`, `δ = 1/20` is `159/160`. -/
theorem printedBound_six : printedBound 6 6 1 0 (1 / 20) = 159 / 160 := by
  have : guessProb 0 2 = 1 / 2 := by rw [guessProb, Real.exp_zero]; norm_num
  rw [printedBound_one 6 (by norm_num), this]; norm_num

/-- **The inequality as printed fails for these parameters**, also with fixed numbers of positive and negative guesses:
`m = r = 6`, three positive and three negative guesses, `ε = 0`, `δ = 1/20`, `v = 1` (Theorem 3.1 of the conference paper). The
neighbouring relation is the replacement of one secret bit. -/
theorem printedBound_six_lt : printedBound 6 6 1 0 (1 / 20) < auditPower sixMech guessAll 1 := by
  rw [printedBound_six, sixMech_power]; norm_num

/-! ### The part that stays valid -/

/-- `D = E[(v - X)_+]`, as the sum of the lower tails. -/
private noncomputable def deficit (r : ℕ) (p : ℝ) (v : ℕ) : ℝ := ∑ k ∈ range v, low r p (k + 1)

/-- `D - (v - r p) P[X < v] = (1 - p) v P[X = v]`. -/
private lemma deficit_eq (p : ℝ) {r v : ℕ} (hv : v ≤ r + 1) :
    deficit r p v - (v - r * p) * low r p v = (1 - p) * (v * binPoint r p v) := by
  induction v with
  | zero => simp [deficit, low]
  | succ v ih =>
    have h1 := ih (by omega)
    have h2 := bp_succ p (show v ≤ r by omega)
    have h3 : deficit r p (v + 1) = deficit r p v + low r p (v + 1) := sum_range_succ _ _
    have h4 := low_succ r p v
    push_cast
    rw [h3, h4]
    linear_combination h1 - h2

/-- `v - r p ≤ D`. -/
private lemma mean_le_deficit {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r v : ℕ} (hv : v ≤ r + 1) :
    v - r * p ≤ deficit r p v := by
  have hall : deficit r p (r + 1) = (r + 1 : ℕ) - r * p := by
    have h := deficit_eq p (le_refl (r + 1))
    have h0 : binPoint r p (r + 1) = 0 := by simp [binPoint]
    rw [low_all, h0] at h
    linarith
  -- the difference `D_v - v` decreases
  have hstep : ∀ n, v ≤ n → n ≤ r + 1 → deficit r p n - n ≤ deficit r p v - v := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hn ih =>
      intro hnr
      have h1 := ih (by omega)
      have h3 : deficit r p (n + 1) = deficit r p n + low r p (n + 1) := sum_range_succ _ _
      have h4 := tail_eq r p hnr
      have h5 := tail_nonneg hp hp1 r (n + 1)
      push_cast
      linarith
  have := hstep (r + 1) hv le_rfl
  linarith

/-- `L² ≤ 2 A D`. -/
private lemma sq_le_slope {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {m r v : ℕ} (hvr : v ≤ r) (hvm : v ≤ m) :
    low r p v ^ 2 ≤ 2 * printedSlope m r v p * deficit r p v := by
  set A := printedSlope m r v p
  set L := low r p v
  have hA : 0 ≤ A := slope_nonneg hp hp1 m r v
  have hlow : ∀ i, i ≤ v → L - i * A ≤ low r p (v - i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [L]
    · have h := le_slope (r := r) (v := v) p hi0 (hi.trans hvm)
      rw [tail_eq r p (by omega), tail_eq r p (by omega)] at h
      linarith
  have htel : ∀ n, n ≤ v → L ^ 2 - max 0 (L - n * A) ^ 2 ≤ 2 * A * ∑ i ∈ range n, low r p (v - i) := by
    intro n
    induction n with
    | zero => intro _; simp [L, low_nonneg hp hp1 r v]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hlow n (by omega)
      have h3 := low_nonneg hp hp1 r (v - n)
      rw [sum_range_succ, mul_add]
      have key : max 0 (L - n * A) ^ 2 - max 0 (L - (n + 1 : ℕ) * A) ^ 2 ≤ 2 * A * low r p (v - n) := by
        push_cast
        have h4 : 2 * A * max 0 (L - n * A) ≤ 2 * A * low r p (v - n) :=
          mul_le_mul_of_nonneg_left (max_le h3 h2) (by positivity)
        refine le_trans ?_ h4
        rcases le_total (L - n * A) 0 with h | h
        · rw [max_eq_left h]
          nlinarith [sq_nonneg (max 0 (L - (n + 1) * A))]
        · rw [max_eq_right h]
          rcases le_total (L - (n + 1) * A) 0 with h' | h'
          · rw [max_eq_left h']; nlinarith
          · rw [max_eq_right h']; nlinarith [sq_nonneg A]
      linarith
  have hend := htel v le_rfl
  have hz : L - v * A ≤ 0 := by simpa [low] using hlow v le_rfl
  have hD : ∑ i ∈ range v, low r p (v - i) = deficit r p v := by
    rw [deficit, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1; omega
  rw [hD, max_eq_left hz] at hend
  linarith

/-- **The comparison of the slopes.** If `B = P[Bin(r, p) ≥ v] ≤ p`, then `B (1 - B) / (v b) ≤ 2 A`. -/
private lemma slope_compare {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {m r v : ℕ} (hv : 1 ≤ v) (hvr : v ≤ r) (hvm : v ≤ m)
    (hB : binTail r p v ≤ p) :
    binTail r p v * (1 - binTail r p v) / (v * binPoint r p v) ≤ 2 * printedSlope m r v p := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hvb : 0 < v * binPoint r p v := mul_pos hv0 (bp_pos hp hp1 hvr)
  have hA := slope_nonneg hp hp1 m r v
  have hB0 := tail_nonneg hp hp1 r v
  have hBL := tail_eq r p (show v ≤ r + 1 by omega)
  have h1 := sq_le_slope hp hp1 hvr hvm
  have h2 := deficit_eq p (show v ≤ r + 1 by omega)
  have h3 := mean_le_deficit hp hp1 (show v ≤ r + 1 by omega)
  set B := binTail r p v
  set L := low r p v
  set A := printedSlope m r v p
  set D := deficit r p v
  set y := v * binPoint r p v
  have hL : 0 < L := by linarith
  -- `D B ≤ q v b`
  have h4 : D * B ≤ (1 - p) * y := by
    have : (v - r * p) * L ≤ D * L := mul_le_mul_of_nonneg_right h3 hL.le
    rw [hBL]; linarith
  have h5 : (1 - p) * y ≤ L * y := mul_le_mul_of_nonneg_right (by linarith) hvb.le
  have h6 : L * (B * L) ≤ L * (2 * A * y) := by
    calc L * (B * L) = L ^ 2 * B := by ring
      _ ≤ 2 * A * D * B := mul_le_mul_of_nonneg_right h1 hB0
      _ = 2 * A * (D * B) := by ring
      _ ≤ 2 * A * (L * y) := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ hvb, show 1 - B = L by linarith]
  exact le_of_mul_le_mul_left h6 hL

private lemma auditBound_eq (m r v : ℕ) (ε δ : ℝ) :
    auditBound m r 2 v ε δ = binTail r (guessProb ε 2) v + m * δ * (binTail r (guessProb ε 2) v *
      (1 - binTail r (guessProb ε 2) v) / (v * binPoint r (guessProb ε 2) v)) := by
  rw [auditBound, div_mul_div_comm, mul_div_assoc]

/-- **The upper bound of the exact theorem is at most the printed bound** if the binomial tail is at most `p = e^ε / (1 + e^ε)`.
Here `auditBound` is the expression before the minimum with `1`. -/
theorem auditBound_le_printedBound {m r v : ℕ} {ε δ : ℝ} (hδ : 0 ≤ δ) (hv : 1 ≤ v) (hvr : v ≤ r) (hrm : r ≤ m)
    (hB : binTail r (guessProb ε 2) v ≤ guessProb ε 2) :
    auditBound m r 2 v ε δ ≤ printedBound m r v ε δ := by
  have h := slope_compare (gp_pos ε) (gp_lt_one ε) hv hvr (hvr.trans hrm) hB
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ m * δ by positivity)
  rw [auditBound_eq, printedBound]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The part that stays valid.** The inequality as printed in Corollary 5.4 is true if the reference tail
`f(v) = P[Bin(r, p) ≥ v]` is at most `p = e^ε / (1 + e^ε)`. The mechanism is any `(ε, δ)`-DP mechanism for the replacement of one
secret bit. The auditor is any measurable function of the output that makes at most `r` guesses with probability one. The numbers
of positive and negative guesses can be fixed or random, so Theorem 3.1 of the conference paper is included. There is no
condition on `v`: for `v = 0` the hypothesis `hB` is false, and for `v > r` the probability is zero. -/
theorem printedBound_valid {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ}
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι)
    (hB : binTail r (guessProb ε 2) v ≤ guessProb ε 2) :
    auditPower M G v ≤ printedBound (Fintype.card ι) r v ε δ := by
  have hp1 := gp_lt_one ε
  have hv : 1 ≤ v := by
    by_contra h
    obtain rfl : v = 0 := by omega
    rw [tail_zero] at hB
    linarith
  -- `δ` is not negative if there is a canary
  have hδ : 0 ≤ (Fintype.card ι : ℝ) * δ := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · simp
    · have := hM (fun _ => true) i true ∅ MeasurableSet.empty
      simp only [measureReal_empty, mul_zero, zero_add] at this
      positivity
  rcases le_or_gt v r with hvr | hvr
  · have hδ' : 0 ≤ δ := by
      have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
      exact nonneg_of_mul_nonneg_right hδ this
    have h := oneRun_audit_upper (by simp) M hM G hG hr hrm hv hvr
    rw [Fintype.card_bool] at h
    exact h.trans (auditBound_le_printedBound hδ' hv hvr hrm hB)
  · have h0 : auditPower M G v = 0 := by
      rw [auditPower, sum_eq_zero, zero_div]
      intro u _
      have hz : {ω | v ≤ correctGuesses u (G ω)} =ᵐ[M u] (∅ : Set Ω) := by
        filter_upwards [hr u] with ω hω
        have hle : correctGuesses u (G ω) ≤ guessCount (G ω) := card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          simp [hi]
        exact propext ⟨fun h => absurd (show v ≤ correctGuesses u (G ω) from h) (by omega), fun h => h.elim⟩
      rw [measureReal_congr hz, measureReal_empty]
    rw [h0, printedBound]
    have h1 := tail_nonneg (gp_pos ε) hp1 r v
    have h2 := mul_nonneg hδ (slope_nonneg (gp_pos ε) hp1 (Fintype.card ι) r v)
    linarith

/-- **Small significance levels.** For `ε ≥ 0`, a printed value of at most `1/2` is a valid upper bound for the probability. -/
theorem printedBound_valid_of_le_half {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι)
    (h : printedBound (Fintype.card ι) r v ε δ ≤ 1 / 2) :
    auditPower M G v ≤ printedBound (Fintype.card ι) r v ε δ := by
  refine printedBound_valid M hM G hG hr hrm ?_
  have h1 : (1 : ℝ) / 2 ≤ guessProb ε 2 := by
    have := Real.one_le_exp hε
    rw [guessProb, div_le_div_iff₀ (by norm_num) (by push_cast; linarith)]
    push_cast; linarith
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * δ * printedSlope (Fintype.card ι) r v (guessProb ε 2) :=
    mul_nonneg (by positivity) (slope_nonneg (gp_pos ε) (gp_lt_one ε) _ _ _)
  rw [printedBound] at h
  linarith

/-- **Pure differential privacy.** For `δ = 0` the inequality as printed is true for all thresholds `1 ≤ v ≤ r`. -/
theorem printedBound_valid_pure {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε 0 M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    auditPower M G v ≤ printedBound (Fintype.card ι) r v ε 0 := by
  have h := oneRun_audit_upper (by simp) M hM G hG hr hrm hv hvr
  rw [Fintype.card_bool, auditBound_eq] at h
  simpa [printedBound] using h

/-! ### The exact range of failure -/

private lemma power_le_one {Ω : Type*} [MeasurableSpace Ω] (M : (ι → Bool) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] (G : Ω → ι → Option Bool) (v : ℕ) : auditPower M G v ≤ 1 := by
  classical
  rw [auditPower, div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc _ ≤ ∑ _u : ι → Bool, (1 : ℝ) := sum_le_sum fun u _ => measureReal_le_one
    _ = _ := by simp

/-- **The exact range of failure**, for `ε, δ ≥ 0` and `1 ≤ v ≤ r ≤ m`. Let `B = P[Bin(r, p) ≥ v]`, `b = P[Bin(r, p) = v]`, and let
`A = printedSlope m r v p` be the printed maximum. There is an `(ε, δ)`-DP mechanism (replacement of one secret bit) with at most
`r` guesses for which the inequality as printed fails if and only if `2 A < B (1 - B) / (v b)`, `0 < δ` and `2 m δ A < 1 - B`. -/
theorem printedBound_fails_iff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {r v : ℕ} (hrm : r ≤ Fintype.card ι)
    (hv : 1 ≤ v) (hvr : v ≤ r) :
    letI : MeasurableSpace (ι → Option Bool) := ⊤
    (∃ M : (ι → Bool) → Measure (ι → Option Bool), (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP ε δ M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g ≤ r) ∧ printedBound (Fintype.card ι) r v ε δ < auditPower M id v) ↔
    2 * printedSlope (Fintype.card ι) r v (guessProb ε 2) <
        binTail r (guessProb ε 2) v * (1 - binTail r (guessProb ε 2) v) / (v * binPoint r (guessProb ε 2) v) ∧
      0 < δ ∧
      2 * Fintype.card ι * δ * printedSlope (Fintype.card ι) r v (guessProb ε 2) <
        1 - binTail r (guessProb ε 2) v := by
  let _ : MeasurableSpace (ι → Option Bool) := ⊤
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  trans printedBound (Fintype.card ι) r v ε δ < min 1 (auditBound (Fintype.card ι) r 2 v ε δ)
  · constructor
    · rintro ⟨M, h1, h2, h3, h4⟩
      have h := oneRun_audit_upper (by simp) M h2 id (fun _ => trivial) h3 hrm hv hvr
      rw [Fintype.card_bool] at h
      exact h4.trans_le (le_min (power_le_one M id v) h)
    · intro h
      obtain ⟨M, h1, h2, h3, h4⟩ := oneRun_audit_attained (ι := ι) (κ := Bool) hε hδ (by simp) hrm hv hvr
      rw [Fintype.card_bool] at h4
      exact ⟨M, h1, h2, h3, h4 ▸ h⟩
  · rw [lt_min_iff, auditBound_eq, printedBound]
    generalize binTail r (guessProb ε 2) v * (1 - binTail r (guessProb ε 2) v) /
      (v * binPoint r (guessProb ε 2) v) = H
    generalize printedSlope (Fintype.card ι) r v (guessProb ε 2) = A
    generalize binTail r (guessProb ε 2) v = B
    generalize (Fintype.card ι : ℝ) = m at hm
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 < m * δ * (H - 2 * A) := by linarith
      have h4 : 0 < δ := hδ.lt_of_ne fun h => by rw [← h] at h3; simp at h3
      have h5 := pos_of_mul_pos_right h3 (by positivity)
      exact ⟨by linarith, h4, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have : 0 < m * δ * (H - 2 * A) := mul_pos (by positivity) (by linarith)
      exact ⟨by linarith, by linarith⟩

end DPLean
