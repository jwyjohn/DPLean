import DPLean.Auditing.OneRun

/-!
# The two-sided audit with one training run

## The setting

There are `n` units. Each unit has one secret bit. The bits are uniform and independent. The mechanism is `ε`-DP for the
replacement of one bit (`SecretDP ε 0`, the model of `DPLean.Auditing.OneRun`). The auditor sees the output and guesses every bit.
Let `W` be the number of correct guesses.

The usual audit rejects when `W ≥ v`. A one-sided audit is valid for each score, but it can lose power when the auditor does not
know the sign of the signal: a wrong sign turns the correct guesses into wrong guesses. Then it is natural to reject when `W` is
large or small: `W ≥ v` or `W ≤ n - v`, with `v > n/2`. The same one-sided bound holds for each of the two tails, so a union bound
gives `2 P[B ≥ v]`. This file gives the exact value.

## The results

With `E = e^ε` and `B ~ Bin(n, E / (1 + E))`,

`max P[W ≥ v or W ≤ n - v] = P[B ≥ v] / (P[B > n/2] + (1/2) P[B = n/2])`.

* `twoSidedPower`, `twoSidedMax`: the rejection probability and the closed form.
* `twoSided_audit_upper`: the upper bound, for each output space, each `ε`-DP mechanism and each measurable vector of guesses.
* `majorityMech`, `majorityMech_secretDP`, `twoSided_audit_attained`: a mechanism that reaches the value. It gives the guess
  vector `g` a probability proportional to `E ^ max(W, n - W)`. It is `ε`-DP for `ε ≥ 0`, and it does not depend on `v`.
* `twoSided_audit_isGreatest`: the two parts in one statement.
* `twoSidedMax_two_two`, `twoSidedMax_three_three`, `twoSidedMax_four_three`, `twoSidedMax_at_three`: small cases.
* `twoSided_product_upper`, `twoSided_product_attained`: for two bits and `v = 2`, the largest value over the `ε`-DP product
  mechanisms (one channel for each bit, independent outputs, any joint guess) is `(E² + 1) / (E + 1)²`.
* `twoSided_product_lt`: for two bits, `v = 2` and `ε > 0`, each product mechanism is strictly below the maximum. At `E = 3` the
  two values are `5/8` and `3/4` (`twoSided_product_at_three`).

## The proof

Let `q C` be the mean probability that `C` is the set of the correct guesses. The replacement of one bit moves one element into
`C` or out of `C`. So `q` changes by a factor of at most `E` between neighbour sets, and the same is true for the mean `x j` of `q`
over the sets of size `j`. Put the layers `j` and `n - j` together: `s j = x j + x (n - j)`. On the upper half
`s (j + 1) ≤ E * s j`, so `s j / E ^ j` decreases. For `majorityMech` the folded masses of one pattern on the upper half are
proportional to `E ^ j`, so there is equality here; with the number of patterns in each layer this gives the binomial weights of the
upper half. Thus they put the largest part of the mass on the layers `j ≥ v`. The central layer `j = n/2` is its own mirror image, so it counts with the factor `1/2`.

For the product mechanisms: if `μ, μ'` and `ν, ν'` are the laws of the two channels, then `E μ - μ'` and `E ν' - ν` are
nonnegative measures. The nonnegative products of such measures give the bound.

## Limits

* Pure DP only (`δ = 0`), one bit for each unit, uniform independent bits.
* No abstention: the auditor guesses every bit. With abstention `n - W` is not the number of wrong guesses.
* The threshold `v` is fixed before the audit.
* The strict gap to the product mechanisms is proved only for `n = 2`, `v = 2`. There is no gap for `ε = 0`, and no gap when the
  event is certain (for odd `n` and `v = (n + 1) / 2` the value is `1`).

## Earlier work

* Steinke, Nasr and Jagielski, *Privacy Auditing with One (1) Training Run* (arXiv 2305.08846): the one-sided audit with one run.
* Alvim et al. (arXiv 1109.6761), Theorems 3 and 4: the optimal mechanism for exact reconstruction on suitable symmetric graphs.
  Its weights depend on the graph distance. This is the closest source that we know; the radial weights here are similar.

We did not find the exact two-sided formula for one run in earlier work. The argument is short and close to standard arguments with
distance-based weights and the likelihood-ratio order.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Definitions -/

/-- The number of correct guesses for a vector of guesses without abstention. -/
def correctBits (u g : ι → Bool) : ℕ := correctGuesses u fun i => some (g i)

/-- The two-sided event: at least `v` correct guesses, or at least `v` wrong guesses (`W ≤ n - v`). -/
def TwoSidedEvent (n v W : ℕ) : Prop := v ≤ W ∨ W + v ≤ n

instance (n v W : ℕ) : Decidable (TwoSidedEvent n v W) := by unfold TwoSidedEvent; infer_instance

/-- The probability that the two-sided test rejects, for uniform independent bits. The laws `M u` must be probability laws, and
the guess vector `G` must be measurable. -/
noncomputable def twoSidedPower {Ω : Type*} [MeasurableSpace Ω] (M : (ι → Bool) → Measure Ω) (G : Ω → ι → Bool) (v : ℕ) : ℝ :=
  (∑ u : ι → Bool, (M u).real {ω | TwoSidedEvent (Fintype.card ι) v (correctBits u (G ω))}) /
    Fintype.card (ι → Bool)

/-- `P[B > n/2] + (1/2) P[B = n/2]` for `B ~ Bin(n, p)`. The second term is present only for even `n`. -/
noncomputable def upperHalf (n : ℕ) (p : ℝ) : ℝ :=
  binTail n p (n / 2 + 1) + if Even n then binPoint n p (n / 2) / 2 else 0

/-- The closed form `P[B ≥ v] / (P[B > n/2] + (1/2) P[B = n/2])`, `B ~ Bin(n, e^ε / (1 + e^ε))`. It is the exact maximum for
`n < 2 v` and `v ≤ n`. -/
noncomputable def twoSidedMax (n : ℕ) (ε : ℝ) (v : ℕ) : ℝ :=
  binTail n (guessProb ε 2) v / upperHalf n (guessProb ε 2)

/-- The weight `e^{ε max(W, n - W)}` of a pattern with `W` correct guesses among `n`. -/
noncomputable def majorityWeight (n : ℕ) (ε : ℝ) (W : ℕ) : ℝ := Real.exp ε ^ max W (n - W)

/-- The sum of the weights of all patterns. -/
noncomputable def majorityMass (n : ℕ) (ε : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), n.choose j * majorityWeight n ε j

/-- **The worst mechanism.** The output is the vector of guesses `g`, with probability `e^{ε max(W, n - W)} / Z`, where `W` is the
number of correct bits of `g`. It does not depend on the threshold `v`. -/
noncomputable def majorityMech (ε : ℝ) (u : ι → Bool) : Measure (ι → Bool) :=
  ∑ g, ENNReal.ofReal (majorityWeight (Fintype.card ι) ε (correctBits u g) / majorityMass (Fintype.card ι) ε) •
    Measure.dirac g

/-! ### The finite problem for the layers -/

/-- The weight of the upper half: `1` above the centre, `1/2` at the centre. -/
private noncomputable def halfW (n j : ℕ) : ℝ := if n < 2 * j then 1 else if 2 * j = n then 1 / 2 else 0

private lemma halfW_nonneg (n j : ℕ) : 0 ≤ halfW n j := by
  unfold halfW; split_ifs <;> norm_num

private lemma halfW_add {n j : ℕ} (hj : j ≤ n) : halfW n j + halfW n (n - j) = 1 := by
  unfold halfW
  split_ifs <;> first | omega | norm_num

/-- Put the layers `j` and `n - j` together. -/
private lemma fold_layers (n : ℕ) (f x : ℕ → ℝ) (hf : ∀ j ≤ n, f (n - j) = f j) :
    ∑ j ∈ range (n + 1), f j * (n.choose j * x j) =
      ∑ j ∈ range (n + 1), f j * halfW n j * (n.choose j * (x j + x (n - j))) := by
  have h := sum_range_reflect (fun j => f j * halfW n j * (n.choose j * x (n - j))) (n + 1)
  have e : ∀ j, f j * halfW n j * (n.choose j * (x j + x (n - j))) =
      f j * halfW n j * (n.choose j * x j) + f j * halfW n j * (n.choose j * x (n - j)) :=
    fun j => by ring
  simp only [e]
  rw [sum_add_distrib, ← h, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [show n + 1 - 1 - j = n - j by omega, hf j hj, Nat.choose_symm hj, Nat.sub_sub_self hj]
  linear_combination (-(f j * (n.choose j * x j))) * halfW_add hj

private lemma event_symm {n v j : ℕ} (hj : j ≤ n) :
    (if TwoSidedEvent n v (n - j) then (1 : ℝ) else 0) = if TwoSidedEvent n v j then 1 else 0 := by
  have : TwoSidedEvent n v (n - j) ↔ TwoSidedEvent n v j := by unfold TwoSidedEvent; omega
  simp only [this]

private lemma event_half {n v j : ℕ} (hv : n < 2 * v) :
    (if TwoSidedEvent n v j then (1 : ℝ) else 0) * halfW n j = if v ≤ j then 1 else 0 := by
  unfold TwoSidedEvent halfW
  by_cases h1 : v ≤ j <;> by_cases h2 : j + v ≤ n <;> by_cases h3 : n < 2 * j <;> by_cases h4 : 2 * j = n <;>
    first | omega | simp [h1, h2, h3, h4]

private lemma binTail_eq (n v : ℕ) (p : ℝ) :
    binTail n p v = ∑ j ∈ range (n + 1), (if v ≤ j then 1 else 0) * binPoint n p j := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_Icc, mem_filter, mem_range]; omega

private lemma upperHalf_eq (n : ℕ) (p : ℝ) :
    upperHalf n p = ∑ j ∈ range (n + 1), halfW n j * binPoint n p j := by
  have e : ∀ j, halfW n j * binPoint n p j = (if n / 2 + 1 ≤ j then 1 else 0) * binPoint n p j +
      if n / 2 = j then (if Even n then binPoint n p (n / 2) / 2 else 0) else 0 := by
    intro j
    unfold halfW
    by_cases h1 : n / 2 = j
    · subst h1
      by_cases h2 : Even n
      · have := Nat.two_mul_div_two_of_even h2
        simp [h2, this]; ring
      · have : 2 * (n / 2) + 1 = n := Nat.two_mul_div_two_add_one_of_odd (Nat.not_even_iff_odd.1 h2)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [h2]
    · by_cases h3 : n / 2 + 1 ≤ j
      · rw [ite_eq_left (by omega)]; simp [h1, h3]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [h1, h3]
  simp only [e]
  rw [sum_add_distrib, ← binTail_eq, sum_ite_eq, ite_eq_left (by simp; omega)]
  rfl

private lemma prob_facts (ε : ℝ) : 0 < guessProb ε 2 ∧ 0 < 1 - guessProb ε 2 ∧
    guessProb ε 2 = Real.exp ε * (1 - guessProb ε 2) := by
  have h := Real.exp_pos ε
  have e : guessProb ε 2 = Real.exp ε / (Real.exp ε + 1) := by unfold guessProb; push_cast; ring_nf
  have e2 : 1 - guessProb ε 2 = 1 / (Real.exp ε + 1) := by rw [e]; field_simp; ring
  rw [e2, e]
  exact ⟨by positivity, by positivity, by ring⟩

private lemma binPoint_exp {n j : ℕ} (ε : ℝ) (hj : j ≤ n) :
    binPoint n (guessProb ε 2) j = (1 - guessProb ε 2) ^ n * (n.choose j * Real.exp ε ^ j) := by
  obtain ⟨_, _, h⟩ := prob_facts ε
  unfold binPoint
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show guessProb ε 2 ^ j = Real.exp ε ^ j * (1 - guessProb ε 2) ^ j by rw [← mul_pow, ← h],
    Nat.add_sub_cancel_left, pow_add]
  ring

private lemma upperHalf_pos {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) : 0 < upperHalf n (guessProb ε 2) := by
  obtain ⟨h1, h2, _⟩ := prob_facts ε
  rw [upperHalf_eq]
  refine sum_pos' (fun j _ => mul_nonneg (halfW_nonneg _ _) (by unfold binPoint; positivity))
    ⟨n, by simp, ?_⟩
  have : halfW n n = 1 := by unfold halfW; rw [ite_eq_left (by omega)]
  rw [this]; unfold binPoint; simp; positivity

/-- The upper bound for the layers. `x j` is the mean mass of one pattern with `j` correct guesses. -/
private lemma layers_upper {n v : ℕ} (hn : 1 ≤ n) (hv : n < 2 * v) (ε : ℝ) (x : ℕ → ℝ)
    (h1 : ∀ j < n, x (j + 1) ≤ Real.exp ε * x j) (h2 : ∀ j < n, x j ≤ Real.exp ε * x (j + 1))
    (hsum : ∑ j ∈ range (n + 1), n.choose j * x j = 1) :
    ∑ j ∈ range (n + 1), (if TwoSidedEvent n v j then 1 else 0) * (n.choose j * x j) ≤ twoSidedMax n ε v := by
  set E := Real.exp ε with hE
  have hE0 : 0 < E := Real.exp_pos ε
  obtain ⟨-, hq, -⟩ := prob_facts ε
  set s : ℕ → ℝ := fun j => x j + x (n - j) with hs
  -- the likelihood ratio `s j / E ^ j` decreases on the upper half
  have hstep : ∀ i, n ≤ 2 * i → ∀ j, i ≤ j → j ≤ n → s j * E ^ i ≤ s i * E ^ j := by
    intro i hi j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
      intro hj
      have a1 := h1 j (by omega)
      have a2 := h2 (n - (j + 1)) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at a2
      have a3 : s (j + 1) ≤ E * s j := by simp only [hs]; linarith
      calc s (j + 1) * E ^ i ≤ E * s j * E ^ i := by gcongr
        _ = E * (s j * E ^ i) := by ring
        _ ≤ E * (s i * E ^ j) := mul_le_mul_of_nonneg_left (ih (by omega)) hE0.le
        _ = _ := by ring
  rw [fold_layers n _ x fun j hj => event_symm hj]
  simp only [event_half hv]
  have hone : ∑ j ∈ range (n + 1), halfW n j * (n.choose j * s j) = 1 := by
    have := fold_layers n (fun _ => 1) x fun _ _ => rfl
    simp only [one_mul] at this
    rw [← this, hsum]
  unfold twoSidedMax
  rw [le_div_iff₀ (upperHalf_pos hn ε), binTail_eq, upperHalf_eq]
  refine le_of_le_of_eq (b := (∑ j ∈ range (n + 1), (if v ≤ j then 1 else 0) * binPoint n (guessProb ε 2) j) *
    ∑ j ∈ range (n + 1), halfW n j * (n.choose j * s j)) ?_ (by rw [hone, mul_one])
  -- split the upper half in the tail `j ≥ v` and the rest
  let l : ℕ → ℝ := fun i => halfW n i - if v ≤ i then 1 else 0
  have hl0 : ∀ i, 0 ≤ l i := by
    intro i; simp only [l, halfW]; split_ifs <;> first | omega | norm_num
  have hl1 : ∀ i, l i ≠ 0 → i < v ∧ n ≤ 2 * i := by
    intro i; simp only [l, halfW]; split_ifs <;> intro h <;> first | omega | norm_num at h
  have hw : ∀ i, halfW n i = (if v ≤ i then 1 else 0) + l i := fun i => by simp only [l]; ring
  change (∑ j ∈ range (n + 1), (if v ≤ j then 1 else 0) * (n.choose j * s j)) * _ ≤ _
  simp only [hw, add_mul _ _ (binPoint _ _ _), add_mul _ _ (_ * s _), sum_add_distrib]
  rw [mul_add, mul_add]
  have key : (∑ j ∈ range (n + 1), (if v ≤ j then 1 else 0) * (n.choose j * s j)) *
        ∑ i ∈ range (n + 1), l i * binPoint n (guessProb ε 2) i ≤
      (∑ j ∈ range (n + 1), (if v ≤ j then 1 else 0) * binPoint n (guessProb ε 2) j) *
        ∑ i ∈ range (n + 1), l i * (n.choose i * s i) := by
    rw [sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
    have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    by_cases hvj : v ≤ j
    · by_cases hli : l i = 0
      · simp [hli]
      · obtain ⟨b1, b2⟩ := hl1 i hli
        have := hstep i b2 j (by omega) hj
        rw [binPoint_exp ε hj, binPoint_exp ε hi, ite_eq_left hvj]
        have hc : 0 ≤ l i * (n.choose j * n.choose i * (1 - guessProb ε 2) ^ n) :=
          mul_nonneg (hl0 i) (by positivity)
        linarith [mul_le_mul_of_nonneg_left this hc]
    · simp [hvj]
  linarith

/-- Equality for the weights `e^{ε max(j, n - j)}`. -/
private lemma layers_attained {n v : ℕ} (hn : 1 ≤ n) (hv : n < 2 * v) (ε : ℝ) :
    ∑ j ∈ range (n + 1), (if TwoSidedEvent n v j then 1 else 0) * (n.choose j * majorityWeight n ε j) =
      twoSidedMax n ε v * majorityMass n ε := by
  obtain ⟨-, hq, -⟩ := prob_facts ε
  have hfold : ∀ j ∈ range (n + 1), ∀ c : ℝ, (halfW n j = 0 → c = 0) →
      c * (n.choose j * (majorityWeight n ε j + majorityWeight n ε (n - j))) =
        2 / (1 - guessProb ε 2) ^ n * (c * binPoint n (guessProb ε 2) j) := by
    intro j hj c hc
    have hj : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    by_cases h : n ≤ 2 * j
    · rw [binPoint_exp ε hj]
      unfold majorityWeight
      rw [show max j (n - j) = j by omega, show max (n - j) (n - (n - j)) = j by omega]
      field_simp; ring
    · rw [hc (by unfold halfW; rw [ite_eq_right (by omega), ite_eq_right (by omega)])]; simp
  have hmass : majorityMass n ε = 2 / (1 - guessProb ε 2) ^ n * upperHalf n (guessProb ε 2) := by
    have := fold_layers n (fun _ => 1) (majorityWeight n ε) fun _ _ => rfl
    simp only [one_mul] at this
    rw [majorityMass, this, upperHalf_eq, mul_sum]
    exact sum_congr rfl fun j hj => hfold j hj _ id
  rw [fold_layers n _ _ fun j hj => event_symm hj, hmass, twoSidedMax, binTail_eq]
  have hU := (upperHalf_pos hn ε).ne'
  rw [show ∀ a b c : ℝ, a / upperHalf n (guessProb ε 2) * (b * upperHalf n (guessProb ε 2)) =
    b * a from fun a b _ => by field_simp]
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [event_half hv]
    refine hfold j hj _ fun h => ?_
    rw [← event_half hv, h, mul_zero]
  · exact 0

/-! ### From the guesses to the layers -/

/-- The guess vector that is correct exactly on `C`. -/
private def patt (u : ι → Bool) (C : Finset ι) : ι → Bool := fun i => if i ∈ C then u i else !u i

omit [DecidableEq ι] in
private lemma correctBits_eq (u g : ι → Bool) : correctBits u g = #(univ.filter fun i => g i = u i) := by
  simp [correctBits, correctGuesses]

private lemma filter_patt (u : ι → Bool) (C : Finset ι) : (univ.filter fun i => patt u C i = u i) = C := by
  ext i; by_cases h : i ∈ C <;> simp [patt, h]

private lemma patt_filter (u g : ι → Bool) : patt u (univ.filter fun i => g i = u i) = g := by
  funext i
  by_cases h : g i = u i
  · simp [patt, h]
  · simp only [patt, mem_filter, mem_univ, true_and, h, ite_false]
    cases h1 : g i <;> cases h2 : u i <;> simp_all

private lemma correctBits_patt (u : ι → Bool) (C : Finset ι) : correctBits u (patt u C) = #C := by
  rw [correctBits_eq, filter_patt]

/-- Sum over the guess vectors = sum over the sets of correct positions. -/
private lemma sum_patt (u : ι → Bool) (F : (ι → Bool) → ℝ) : ∑ g, F g = ∑ C : Finset ι, F (patt u C) :=
  sum_bij' (fun g _ => univ.filter fun i => g i = u i) (fun C _ => patt u C) (by simp) (by simp)
    (fun g _ => patt_filter u g) (fun C _ => filter_patt u C) (fun g _ => by rw [patt_filter])

omit [DecidableEq ι] in
private lemma sum_layers (F : Finset ι → ℝ) :
    ∑ C, F C = ∑ j ∈ range (Fintype.card ι + 1), ∑ C ∈ powersetCard j univ, F C := by
  rw [← powerset_univ, sum_powerset, card_univ]

omit [Fintype ι] in
private lemma patt_update (u : ι → Bool) {i : ι} {C : Finset ι} (hi : i ∉ C) :
    patt (Function.update u i (!u i)) (insert i C) = patt u C ∧
      patt (Function.update u i (!u i)) C = patt u (insert i C) := by
  constructor <;> funext j <;> by_cases h : j = i
  · subst h; simp [patt, hi]
  · simp [patt, h]
  · subst h; simp [patt, hi]
  · simp [patt, h]

private lemma sum_flip (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ u, F (Function.update u i (!u i)) = ∑ u, F u := by
  have h : Function.Involutive fun u : ι → Bool => Function.update u i (!u i) := by
    intro u; simp
  exact Equiv.sum_comp h.toPerm F

/-- Pairs (a set of size `j + 1`, one element of it) = pairs (a set of size `j`, one element outside it). -/
private lemma sum_boundary (j : ℕ) (f : Finset ι → ι → ℝ) :
    ∑ C ∈ powersetCard (j + 1) univ, ∑ i ∈ C, f C i =
      ∑ D ∈ powersetCard j univ, ∑ i ∈ Dᶜ, f (insert i D) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun a _ => ⟨insert a.2 a.1, a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2]; omega, by simp⟩
  · rintro ⟨D, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2]; omega, by simp⟩
  · rintro ⟨C, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨D, i⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp [erase_insert h.2]
  · rintro ⟨C, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]

/-- The mean of `q` on the layers changes by a factor of at most `e^ε`. -/
private lemma layer_step {E : ℝ} (q : Finset ι → ℝ)
    (hq : ∀ i C, i ∉ C → q (insert i C) ≤ E * q C ∧ q C ≤ E * q (insert i C)) {j : ℕ} (hj : j < Fintype.card ι) :
    let x : ℕ → ℝ := fun j => (∑ C ∈ powersetCard j univ, q C) / (Fintype.card ι).choose j
    x (j + 1) ≤ E * x j ∧ x j ≤ E * x (j + 1) := by
  intro x
  set n := Fintype.card ι
  have hx : ∀ k, x k = (∑ C ∈ powersetCard k univ, q C) / n.choose k := fun _ => rfl
  have a1 : ∑ C ∈ powersetCard (j + 1) (univ : Finset ι), ∑ i ∈ C, q C =
      (j + 1) * ∑ C ∈ powersetCard (j + 1) univ, q C := by
    rw [mul_sum]
    refine sum_congr rfl fun C hC => ?_
    rw [sum_const, (mem_powersetCard.1 hC).2, nsmul_eq_mul]; push_cast; ring
  have a2 : ∑ D ∈ powersetCard j (univ : Finset ι), ∑ i ∈ Dᶜ, q D =
      (n - j) * ∑ C ∈ powersetCard j univ, q C := by
    rw [mul_sum]
    refine sum_congr rfl fun C hC => ?_
    rw [sum_const, card_compl, (mem_powersetCard.1 hC).2, nsmul_eq_mul, Nat.cast_sub hj.le]
  have b1 : (j + 1) * ∑ C ∈ powersetCard (j + 1) univ, q C ≤
      E * ((n - j) * ∑ C ∈ powersetCard j univ, q C) := by
    rw [← a1, ← a2, sum_boundary j fun C _ => q C, mul_sum]
    refine sum_le_sum fun D _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun i hi => (hq i D (mem_compl.1 hi)).1
  have b2 : (n - j) * ∑ C ∈ powersetCard j univ, q C ≤
      E * ((j + 1) * ∑ C ∈ powersetCard (j + 1) univ, q C) := by
    rw [← a1, ← a2, sum_boundary j fun C _ => q C, mul_sum]
    refine sum_le_sum fun D _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun i hi => (hq i D (mem_compl.1 hi)).2
  have hc : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    have := Nat.choose_succ_right_eq n j
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast this
  have c1 : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have c2 : (0 : ℝ) < n.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have c3 : (0 : ℝ) < n - j := by
    have : (j : ℝ) < n := by exact_mod_cast hj
    linarith
  have d1 : x (j + 1) = ((j + 1) * ∑ C ∈ powersetCard (j + 1) univ, q C) / (n.choose j * (n - j)) := by
    rw [hx, ← hc]; field_simp
  have d2 : x j = ((n - j) * ∑ C ∈ powersetCard j univ, q C) / (n.choose j * (n - j)) := by
    rw [hx]; field_simp
  have c4 : (0 : ℝ) < n.choose j * (n - j) := by positivity
  rw [d1, d2, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨by gcongr, by gcongr⟩

/-- The rejection probability as a finite sum. -/
private lemma power_eq_sum {Ω : Type*} [MeasurableSpace Ω] (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (G : Ω → ι → Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) (u : ι → Bool) (P : (ι → Bool) → Prop) [DecidablePred P] :
    (M u).real {ω | P (G ω)} = ∑ g, (if P g then 1 else 0) * (M u).real (G ⁻¹' {g}) := by
  have h : {ω | P (G ω)} = ⋃ g ∈ univ.filter P, G ⁻¹' {g} := by ext ω; simp
  rw [h, measureReal_biUnion_finset _ fun g _ => hG g]
  · rw [sum_filter]; simp only [ite_mul, one_mul, zero_mul]
  · intro g _ g' _ hne
    exact Set.disjoint_left.2 fun ω h1 h2 => hne (h1.symm.trans h2)

/-! ### The exact maximum -/

/-- **Upper bound**, for every `ε`-DP mechanism on any measurable space and every measurable vector of guesses. A randomized
auditor is included if its random numbers are independent of the mechanism: they can be a part of the output. -/
theorem twoSided_audit_upper {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ} (M : (ι → Bool) → Measure Ω)
    [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε 0 M) (G : Ω → ι → Bool)
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {v : ℕ} (hn : 1 ≤ Fintype.card ι) (hv : Fintype.card ι < 2 * v) :
    twoSidedPower M G v ≤ twoSidedMax (Fintype.card ι) ε v := by
  set n := Fintype.card ι
  have hN : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos
  -- the mean probability that the set of correct guesses is `C`
  let q : Finset ι → ℝ := fun C => (∑ u, (M u).real (G ⁻¹' {patt u C})) / Fintype.card (ι → Bool)
  have hq : ∀ i C, i ∉ C → q (insert i C) ≤ Real.exp ε * q C ∧ q C ≤ Real.exp ε * q (insert i C) := by
    intro i C hi
    simp only [q]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
    constructor
    · rw [← sum_flip i fun u => Real.exp ε * (M u).real (G ⁻¹' {patt u C})]
      gcongr with u _
      rw [(patt_update u hi).2]
      simpa using hM u i (!u i) _ (hG (patt u (insert i C)))
    · rw [← sum_flip i fun u => Real.exp ε * (M u).real (G ⁻¹' {patt u (insert i C)})]
      gcongr with u _
      rw [(patt_update u hi).1]
      simpa using hM u i (!u i) _ (hG (patt u C))
  let x : ℕ → ℝ := fun j => (∑ C ∈ powersetCard j univ, q C) / n.choose j
  have hx : ∀ j ∈ range (n + 1), n.choose j * x j = ∑ C ∈ powersetCard j univ, q C := by
    intro j hj
    have : (0 : ℝ) < n.choose j := by
      exact_mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hj)
    simp only [x]; field_simp
  -- for each function of the number of correct guesses
  have hsum : ∀ f : ℕ → ℝ, (∑ u, ∑ g, f (correctBits u g) * (M u).real (G ⁻¹' {g})) / Fintype.card (ι → Bool) =
      ∑ j ∈ range (n + 1), f j * (n.choose j * x j) := by
    intro f
    have e : ∀ u, ∑ g, f (correctBits u g) * (M u).real (G ⁻¹' {g}) =
        ∑ C : Finset ι, f #C * (M u).real (G ⁻¹' {patt u C}) := fun u => by
      rw [sum_patt u]; simp only [correctBits_patt]
    simp only [e]
    rw [sum_comm, sum_div, sum_layers]
    refine sum_congr rfl fun j hj => ?_
    rw [hx j hj, mul_sum]
    refine sum_congr rfl fun C hC => ?_
    rw [(mem_powersetCard.1 hC).2, ← mul_sum, mul_div_assoc]
  have hone : ∑ j ∈ range (n + 1), n.choose j * x j = 1 := by
    have h := hsum fun _ => 1
    simp only [one_mul] at h
    rw [← h]
    have e : ∀ u, ∑ g, (M u).real (G ⁻¹' {g}) = 1 := fun u => by
      have := power_eq_sum M G hG u fun _ => True
      simpa using this.symm
    simp only [e, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self hN.ne'
  have hp : twoSidedPower M G v =
      ∑ j ∈ range (n + 1), (if TwoSidedEvent n v j then 1 else 0) * (n.choose j * x j) := by
    rw [← hsum fun j => if TwoSidedEvent n v j then 1 else 0]
    unfold twoSidedPower
    congr 1
    exact sum_congr rfl fun u _ => power_eq_sum M G hG u fun g => TwoSidedEvent n v (correctBits u g)
  rw [hp]
  exact layers_upper hn hv ε x (fun j hj => (layer_step q hq hj).1) (fun j hj => (layer_step q hq hj).2) hone

/-- A finite sum of point masses. -/
private lemma real_sum_dirac' {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

private lemma majorityWeight_pos (n : ℕ) (ε : ℝ) (W : ℕ) : 0 < majorityWeight n ε W :=
  pow_pos (Real.exp_pos ε) _

private lemma majorityMass_pos (n : ℕ) (ε : ℝ) : 0 < majorityMass n ε :=
  sum_pos (fun j hj => mul_pos (by
    exact_mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hj)) (majorityWeight_pos n ε j)) ⟨0, by simp⟩

private lemma majority_sum (ε : ℝ) (u : ι → Bool) (f : ℕ → ℝ) :
    ∑ g, f (correctBits u g) * majorityWeight (Fintype.card ι) ε (correctBits u g) =
      ∑ j ∈ range (Fintype.card ι + 1), f j * ((Fintype.card ι).choose j * majorityWeight (Fintype.card ι) ε j) := by
  rw [sum_patt u, sum_layers]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun C hC => by rw [correctBits_patt, (mem_powersetCard.1 hC).2], sum_const,
    card_powersetCard, card_univ, nsmul_eq_mul]
  ring

private lemma majorityMech_real (ε : ℝ) (u : ι → Bool) (S : Set (ι → Bool)) [DecidablePred (· ∈ S)] :
    (majorityMech ε u).real S = ∑ g, if g ∈ S then
      majorityWeight (Fintype.card ι) ε (correctBits u g) / majorityMass (Fintype.card ι) ε else 0 :=
  real_sum_dirac' (fun _ => (div_pos (majorityWeight_pos _ _ _) (majorityMass_pos _ _)).le) S

instance majorityMech_prob (ε : ℝ) (u : ι → Bool) : IsProbabilityMeasure (majorityMech ε u) := by
  classical
  have h : (majorityMech ε u).real Set.univ = 1 := by
    rw [majorityMech_real]
    simp only [Set.mem_univ, ite_true]
    have := majority_sum ε u fun _ => 1
    simp only [one_mul] at this
    rw [← sum_div, this]
    exact div_self (majorityMass_pos _ _).ne'
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩

private lemma correctBits_update_le (u g : ι → Bool) (i : ι) (a : Bool) :
    correctBits u g ≤ correctBits (Function.update u i a) g + 1 := by
  rw [correctBits_eq, correctBits_eq]
  refine (card_le_card (t := insert i (univ.filter fun j => g j = Function.update u i a j)) ?_).trans
    (card_insert_le _ _)
  intro j hj
  by_cases h : j = i
  · simp [h]
  · simpa [h] using hj

/-- The mechanism is `ε`-DP for the replacement of one bit. -/
theorem majorityMech_secretDP {ε : ℝ} (hε : 0 ≤ ε) : SecretDP ε 0 (majorityMech (ι := ι) ε) := by
  classical
  intro u i a S _
  rw [majorityMech_real, majorityMech_real, add_zero, mul_sum]
  refine sum_le_sum fun g _ => ?_
  split_ifs
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (majorityMass_pos _ _).le
    unfold majorityWeight
    rw [← pow_succ']
    refine pow_le_pow_right₀ (Real.one_le_exp hε) ?_
    have h1 := correctBits_update_le u g i a
    have h2 := correctBits_update_le (Function.update u i a) g i (u i)
    rw [Function.update_idem, Function.update_eq_self] at h2
    omega
  · simp

/-- **The bound is reached** by the mechanism `majorityMech`, for all thresholds `v > n/2` at the same time. -/
theorem twoSided_audit_attained (ε : ℝ) {v : ℕ} (hn : 1 ≤ Fintype.card ι) (hv : Fintype.card ι < 2 * v) :
    twoSidedPower (majorityMech (ι := ι) ε) id v = twoSidedMax (Fintype.card ι) ε v := by
  classical
  have hN : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ u : ι → Bool, (majorityMech ε u).real
      {ω | TwoSidedEvent (Fintype.card ι) v (correctBits u (id ω))} = twoSidedMax (Fintype.card ι) ε v := by
    intro u
    rw [majorityMech_real, ← mul_div_cancel_right₀ (twoSidedMax _ ε v) (majorityMass_pos (Fintype.card ι) ε).ne',
      ← layers_attained hn hv, ← majority_sum ε u, sum_div]
    refine sum_congr rfl fun g _ => ?_
    simp only [Set.mem_ofPred_eq, id]
    split_ifs <;> simp
  unfold twoSidedPower
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- **The exact maximum**: `twoSidedMax n ε v` is the greatest rejection probability over all output spaces, all `ε`-DP
mechanisms and all measurable vectors of guesses, for `n ≥ 1` bits, `ε ≥ 0` and `v > n/2`. For `v > n` both sides are `0`. -/
theorem twoSided_audit_isGreatest {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) {v : ℕ}
    (hn : 1 ≤ Fintype.card ι) (hv : Fintype.card ι < 2 * v) :
    IsGreatest {x : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (M : (ι → Bool) → Measure Ω) (G : Ω → ι → Bool),
      (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP ε 0 M ∧ (∀ g, MeasurableSet (G ⁻¹' {g})) ∧
        x = twoSidedPower M G v} (twoSidedMax (Fintype.card ι) ε v) := by
  constructor
  · exact ⟨ι → Bool, inferInstance, majorityMech ε, id, fun u => majorityMech_prob ε u, majorityMech_secretDP hε,
      fun g => MeasurableSet.of_discrete, (twoSided_audit_attained ε hn hv).symm⟩
  · rintro x ⟨Ω, _, M, G, hp, hM, hG, rfl⟩
    exact twoSided_audit_upper M hM G hG hn hv

/-! ### Small cases -/

private lemma guessProb_two (ε : ℝ) : guessProb ε 2 = Real.exp ε / (1 + Real.exp ε) := by
  unfold guessProb; push_cast; ring_nf

/-- `n = 2`, `v = 2`: the value is `E / (1 + E)`. -/
theorem twoSidedMax_two_two (ε : ℝ) : twoSidedMax 2 ε 2 = Real.exp ε / (1 + Real.exp ε) := by
  have h := Real.exp_pos ε
  have e : 1 - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) := by field_simp; ring
  simp [twoSidedMax, upperHalf, binTail, binPoint, guessProb_two, e]
  field_simp
  try ring

/-- `n = 3`, `v = 3`: the value is `E / (E + 3)`. -/
theorem twoSidedMax_three_three (ε : ℝ) : twoSidedMax 3 ε 3 = Real.exp ε / (Real.exp ε + 3) := by
  have h := Real.exp_pos ε
  have e : 1 - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) := by field_simp; ring
  have h3 : ¬ Even 3 := by decide
  have i : Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  simp [twoSidedMax, upperHalf, binTail, binPoint, guessProb_two, e, h3, i, Nat.choose]
  field_simp
  try ring

/-- `n = 4`, `v = 3`: the value is `(E² + 4 E) / (E² + 4 E + 3)`. -/
theorem twoSidedMax_four_three (ε : ℝ) :
    twoSidedMax 4 ε 3 = (Real.exp ε ^ 2 + 4 * Real.exp ε) / (Real.exp ε ^ 2 + 4 * Real.exp ε + 3) := by
  have h := Real.exp_pos ε
  have e : 1 - Real.exp ε / (1 + Real.exp ε) = 1 / (1 + Real.exp ε) := by field_simp; ring
  have h4 : Even 4 := by decide
  have i : Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  simp [twoSidedMax, upperHalf, binTail, binPoint, guessProb_two, e, h4, i, Nat.choose]
  field_simp
  try ring

/-- The three values at `e^ε = 3`: `3/4`, `1/2`, `7/8`. -/
theorem twoSidedMax_at_three : twoSidedMax 2 (Real.log 3) 2 = 3 / 4 ∧ twoSidedMax 3 (Real.log 3) 3 = 1 / 2 ∧
    twoSidedMax 4 (Real.log 3) 3 = 7 / 8 := by
  rw [twoSidedMax_two_two, twoSidedMax_three_three, twoSidedMax_four_three, Real.exp_log (by norm_num)]
  norm_num

/-! ### Two bits and `ε > 0`: no product mechanism reaches the maximum at `v = 2` -/

/-- A product mechanism for two bits: each bit goes through its own channel, and the two outputs are independent. -/
noncomputable def productMech {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (K₁ : Bool → Measure Ω₁)
    (K₂ : Bool → Measure Ω₂) (u : Fin 2 → Bool) : Measure (Ω₁ × Ω₂) := (K₁ (u 0)).prod (K₂ (u 1))

/-- Randomized response for one bit: the true bit with probability `e^ε / (1 + e^ε)`. -/
noncomputable def rrBit (ε : ℝ) (b : Bool) : Measure Bool :=
  ENNReal.ofReal (guessProb ε 2) • Measure.dirac b + ENNReal.ofReal (1 - guessProb ε 2) • Measure.dirac (!b)

private lemma le_smul_of_real {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : ℝ} (hE : 0 ≤ E) (h : ∀ S, MeasurableSet S → μ.real S ≤ E * ν.real S) : μ ≤ ENNReal.ofReal E • ν := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ S),
    ← ENNReal.ofReal_toReal (measure_ne_top ν S), ← ENNReal.ofReal_mul hE]
  exact ENNReal.ofReal_le_ofReal (h S hS)

/-- `(E μ - μ') ⊗ (E ν' - ν) ≥ 0`, written without subtraction of measures. -/
private lemma prod_cross {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ μ' : Measure Ω₁} {ν ν' : Measure Ω₂}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {E : ℝ} (hE : 0 ≤ E)
    (h1 : ∀ S, MeasurableSet S → μ'.real S ≤ E * μ.real S) (h2 : ∀ S, MeasurableSet S → ν.real S ≤ E * ν'.real S)
    (S : Set (Ω₁ × Ω₂)) :
    E * (μ.prod ν).real S + E * (μ'.prod ν').real S ≤ E ^ 2 * (μ.prod ν').real S + (μ'.prod ν).real S := by
  set c := ENNReal.ofReal E with hc
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcr : c.toReal = E := ENNReal.toReal_ofReal hE
  have fin1 : IsFiniteMeasure (c • μ) := Measure.smul_finite μ hct
  have fin2 : IsFiniteMeasure (c • ν') := Measure.smul_finite ν' hct
  have e1 : c • μ - μ' + μ' = c • μ := Measure.sub_add_cancel_of_le (le_smul_of_real hE h1)
  have e2 : c • ν' - ν + ν = c • ν' := Measure.sub_add_cancel_of_le (le_smul_of_real hE h2)
  set A := c • μ - μ'
  set B := c • ν' - ν
  have fA : IsFiniteMeasure A := isFiniteMeasure_of_le (c • μ) Measure.sub_le
  have fB : IsFiniteMeasure B := isFiniteMeasure_of_le (c • ν') Measure.sub_le
  have r1 : E * (μ.prod ν).real S = (A.prod ν).real S + (μ'.prod ν).real S := by
    rw [← measureReal_add_apply, ← Measure.add_prod, e1, Measure.prod_smul_left, measureReal_ennreal_smul_apply, hcr]
  have r2 : E * (μ'.prod ν').real S = (μ'.prod B).real S + (μ'.prod ν).real S := by
    rw [← measureReal_add_apply, ← Measure.prod_add, e2, Measure.prod_smul_right, measureReal_ennreal_smul_apply, hcr]
  have r3 : E * (E * (μ.prod ν').real S) =
      (A.prod B).real S + (A.prod ν).real S + ((μ'.prod B).real S + (μ'.prod ν).real S) := by
    have : E * (μ.prod ν').real S = (A.prod ν').real S + (μ'.prod ν').real S := by
      rw [← measureReal_add_apply, ← Measure.add_prod, e1, Measure.prod_smul_left, measureReal_ennreal_smul_apply, hcr]
    have r4 : E * (A.prod ν').real S = (A.prod B).real S + (A.prod ν).real S := by
      rw [← measureReal_add_apply, ← Measure.prod_add, e2, Measure.prod_smul_right, measureReal_ennreal_smul_apply, hcr]
    rw [this, mul_add, r2, r4]
  have : 0 ≤ (A.prod B).real S := measureReal_nonneg
  nlinarith

private lemma sum_two_bits (F : (Fin 2 → Bool) → ℝ) :
    ∑ g, F g = F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv]

/-- **Two bits, product mechanisms.** For every `ε`-DP mechanism that sends each of two bits through its own channel, with
independent outputs, and for every measurable vector of guesses (each guess can use both outputs), the probability that the
number of correct guesses is `0` or `2` is at most `(E² + 1) / (E + 1)²`. -/
theorem twoSided_product_upper {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {ε : ℝ}
    (K₁ : Bool → Measure Ω₁) (K₂ : Bool → Measure Ω₂) [∀ b, IsProbabilityMeasure (K₁ b)]
    [∀ b, IsProbabilityMeasure (K₂ b)] (hM : SecretDP ε 0 (productMech K₁ K₂)) (G : Ω₁ × Ω₂ → Fin 2 → Bool)
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    twoSidedPower (productMech K₁ K₂) G 2 ≤ (Real.exp ε ^ 2 + 1) / (Real.exp ε + 1) ^ 2 := by
  have hE := Real.exp_pos ε
  have hprob : ∀ u, IsProbabilityMeasure (productMech K₁ K₂ u) := fun u => by
    unfold productMech; infer_instance
  -- each channel is `ε`-DP
  have d1 : ∀ a b S, MeasurableSet S → (K₁ a).real S ≤ Real.exp ε * (K₁ b).real S := by
    intro a b S hS
    have := hM ![a, true] 0 b (S ×ˢ Set.univ) (hS.prod MeasurableSet.univ)
    simpa [productMech, measureReal_prod_prod] using this
  have d2 : ∀ a b S, MeasurableSet S → (K₂ a).real S ≤ Real.exp ε * (K₂ b).real S := by
    intro a b S hS
    have := hM ![true, a] 1 b (Set.univ ×ˢ S) (MeasurableSet.univ.prod hS)
    simpa [productMech, measureReal_prod_prod] using this
  have hone : ∀ u, ∑ g, (productMech K₁ K₂ u).real (G ⁻¹' {g}) = 1 := fun u => by
    have := power_eq_sum (productMech K₁ K₂) G hG u fun _ => True
    simpa using this.symm
  have cr : ∀ a b S, Real.exp ε * ((K₁ a).prod (K₂ b)).real S + Real.exp ε * ((K₁ !a).prod (K₂ !b)).real S ≤
      Real.exp ε ^ 2 * ((K₁ a).prod (K₂ !b)).real S + ((K₁ !a).prod (K₂ b)).real S := fun a b S =>
    prod_cross hE.le (d1 _ _) (d2 _ _) S
  unfold twoSidedPower
  have hp : ∀ u, (productMech K₁ K₂ u).real {ω | TwoSidedEvent (Fintype.card (Fin 2)) 2 (correctBits u (G ω))} =
      ∑ g, (if TwoSidedEvent (Fintype.card (Fin 2)) 2 (correctBits u g) then 1 else 0) *
        (productMech K₁ K₂ u).real (G ⁻¹' {g}) := fun u =>
    power_eq_sum (productMech K₁ K₂) G hG u fun g => TwoSidedEvent (Fintype.card (Fin 2)) 2 (correctBits u g)
  simp only [hp]
  have ev : ∀ a b c d : Bool, TwoSidedEvent (Fintype.card (Fin 2)) 2 (correctBits ![a, b] ![c, d]) ↔
      ((c = a) ↔ (d = b)) := by decide
  rw [div_le_div_iff₀ (by simp) (by positivity)]
  simp only [sum_two_bits] at hone ⊢
  have o1 := hone ![true, true]
  have o2 := hone ![true, false]
  have o3 := hone ![false, true]
  have o4 := hone ![false, false]
  simp only [ev]
  simp only [productMech, Matrix.cons_val_zero, Matrix.cons_val_one] at o1 o2 o3 o4 ⊢
  have c1 := fun S => cr true true S
  have c2 := fun S => cr true false S
  have c3 := fun S => cr false true S
  have c4 := fun S => cr false false S
  simp only [Bool.not_true, Bool.not_false] at c1 c2 c3 c4
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
  rw [hcard]
  norm_num
  set E := Real.exp ε
  have k1 := c1 (G ⁻¹' {![true, true]})
  have k1' := c4 (G ⁻¹' {![true, true]})
  have k2 := c2 (G ⁻¹' {![true, false]})
  have k2' := c3 (G ⁻¹' {![true, false]})
  have k3 := c2 (G ⁻¹' {![false, true]})
  have k3' := c3 (G ⁻¹' {![false, true]})
  have k4 := c1 (G ⁻¹' {![false, false]})
  have k4' := c4 (G ⁻¹' {![false, false]})
  linear_combination k1 + k1' + k2 + k2' + k3 + k3' + k4 + k4' + (E ^ 2 + 1) * (o1 + o2 + o3 + o4)

private lemma rrBit_real (ε : ℝ) (b : Bool) (S : Set Bool) [DecidablePred (· ∈ S)] :
    (rrBit ε b).real S = (if b ∈ S then guessProb ε 2 else 0) + if (!b) ∈ S then 1 - guessProb ε 2 else 0 := by
  obtain ⟨h1, h2, -⟩ := prob_facts ε
  have h := real_sum_dirac' (w := fun g => if g = b then guessProb ε 2 else 1 - guessProb ε 2)
    (fun g => by split_ifs <;> linarith) S
  rw [show rrBit ε b = ∑ g, ENNReal.ofReal (if g = b then guessProb ε 2 else 1 - guessProb ε 2) • Measure.dirac g by
    unfold rrBit; cases b <;> simp [add_comm], h]
  cases b <;> simp [add_comm]

instance rrBit_prob (ε : ℝ) (b : Bool) : IsProbabilityMeasure (rrBit ε b) := by
  classical
  refine ⟨(ENNReal.toReal_eq_one_iff _).1 ?_⟩
  have := rrBit_real ε b Set.univ
  simpa [measureReal_def] using this

private lemma rrBit_le {ε : ℝ} (hε : 0 ≤ ε) (a b : Bool) (S : Set Bool) :
    (rrBit ε a).real S ≤ Real.exp ε * (rrBit ε b).real S := by
  classical
  obtain ⟨h1, h2, h3⟩ := prob_facts ε
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have h4 : 1 - guessProb ε 2 ≤ Real.exp ε * guessProb ε 2 := by nlinarith
  have h5 : guessProb ε 2 ≤ Real.exp ε * guessProb ε 2 := by nlinarith
  have h6 : 1 - guessProb ε 2 ≤ Real.exp ε * (1 - guessProb ε 2) := by nlinarith
  rw [rrBit_real, rrBit_real]
  by_cases t : true ∈ S <;> by_cases f : false ∈ S <;> cases a <;> cases b <;> simp [t, f] <;> linarith

/-- Randomized response for each of the two bits is `ε`-DP for the replacement of one bit. -/
theorem rrProduct_secretDP {ε : ℝ} (hε : 0 ≤ ε) : SecretDP ε 0 (productMech (rrBit ε) (rrBit ε)) := by
  have hE := (Real.exp_pos ε).le
  intro u i a S _
  rw [add_zero]
  have hm : ∀ c d : Bool, rrBit ε c ≤ ENNReal.ofReal (Real.exp ε) • rrBit ε d := fun c d =>
    le_smul_of_real hE fun T _ => rrBit_le hε c d T
  have key : productMech (rrBit ε) (rrBit ε) u ≤
      ENNReal.ofReal (Real.exp ε) • productMech (rrBit ε) (rrBit ε) (Function.update u i a) := by
    unfold productMech
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
      rw [← Measure.prod_smul_left]
      exact Measure.prod_mono (hm _ _) le_rfl
    · simp only [Fin.mk_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      rw [← Measure.prod_smul_right]
      exact Measure.prod_mono le_rfl (hm _ _)
  have fin : IsProbabilityMeasure (productMech (rrBit ε) (rrBit ε) (Function.update u i a)) := by
    unfold productMech; infer_instance
  have h := ENNReal.toReal_mono (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (key S)
  rwa [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hE] at h

/-- Randomized response reaches the bound of `twoSided_product_upper`. The guess is the output itself. -/
theorem twoSided_product_attained (ε : ℝ) :
    twoSidedPower (productMech (rrBit ε) (rrBit ε)) (fun y => ![y.1, y.2]) 2 =
      (Real.exp ε ^ 2 + 1) / (Real.exp ε + 1) ^ 2 := by
  classical
  have hE := Real.exp_pos ε
  have ev : ∀ a b c d : Bool, TwoSidedEvent (Fintype.card (Fin 2)) 2 (correctBits ![a, b] ![c, d]) ↔
      ((c = a) ↔ (d = b)) := by decide
  have h : ∀ a b : Bool, ((rrBit ε a).prod (rrBit ε b)).real {y | (y.1 = a) ↔ (y.2 = b)} =
      guessProb ε 2 ^ 2 + (1 - guessProb ε 2) ^ 2 := by
    intro a b
    have hs : {y : Bool × Bool | (y.1 = a) ↔ (y.2 = b)} = {a} ×ˢ {b} ∪ {!a} ×ˢ {!b} := by
      ext ⟨c, d⟩; revert a b c d; simp
    rw [hs, measureReal_union (by
      rw [Set.disjoint_left]; rintro ⟨c, d⟩; revert a b c d; simp) MeasurableSet.of_discrete,
      measureReal_prod_prod, measureReal_prod_prod]
    simp only [rrBit_real]
    cases a <;> cases b <;> simp <;> ring
  unfold twoSidedPower
  rw [sum_two_bits]
  simp only [ev, productMech, Matrix.cons_val_zero, Matrix.cons_val_one, h, guessProb_two]
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
  rw [hcard]
  field_simp
  ring

/-- **The optimum is not a product mechanism** (two bits, `v = 2`, every `ε > 0`). Each `ε`-DP product mechanism, with each
measurable vector of guesses, is strictly below the maximum `twoSidedMax 2 ε 2`. -/
theorem twoSided_product_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {ε : ℝ} (hε : 0 < ε)
    (K₁ : Bool → Measure Ω₁) (K₂ : Bool → Measure Ω₂) [∀ b, IsProbabilityMeasure (K₁ b)]
    [∀ b, IsProbabilityMeasure (K₂ b)] (hM : SecretDP ε 0 (productMech K₁ K₂)) (G : Ω₁ × Ω₂ → Fin 2 → Bool)
    (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) :
    twoSidedPower (productMech K₁ K₂) G 2 < twoSidedMax 2 ε 2 := by
  refine (twoSided_product_upper K₁ K₂ hM G hG).trans_lt ?_
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  rw [twoSidedMax_two_two, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hE) (show 0 < Real.exp ε + 1 by linarith)]

/-- The numbers at `e^ε = 3`: the largest value of a product mechanism is `5/8`, and the maximum over all mechanisms is `3/4`. -/
theorem twoSided_product_at_three :
    twoSidedPower (productMech (rrBit (Real.log 3)) (rrBit (Real.log 3))) (fun y => ![y.1, y.2]) 2 = 5 / 8 ∧
      twoSidedMax 2 (Real.log 3) 2 = 3 / 4 := by
  rw [twoSided_product_attained, Real.exp_log (by norm_num)]
  exact ⟨by norm_num, twoSidedMax_at_three.1⟩

end DPLean
