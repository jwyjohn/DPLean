import DPLean.Selection.NucleusProfile
import DPLean.Selection.MinP

/-!
# Adaptive truncated decoding over `T` tokens: the worst-case loss compounds

## The setting

A decoder releases `T` tokens. After each history (the list of the earlier tokens) the adversary chooses a new ordered pair of
neighbouring score vectors in the box (`BoxAdj a b s s'`: scores in `[0, a]`, each score changes by at most `b`). The decoder applies
softmax, truncates with its own private scores (nucleus or min-p), renormalises (`truncLaw`) and samples with fresh randomness. The
observer sees all `T` tokens.

* `transcriptLaw P T` is the law of the transcript for the conditional laws `P : List ι → ι → ℝ` (`P h` is the law of the next token
  after the history `h`). `transcriptLaw_eq_prod` is the usual product formula.
* `adaptiveValues C T ε` is the set of all values `P(S) - e^ε Q(S)`: after each history the pair of conditional laws is in the class
  `C`, and `S` is an event of transcripts. Its least upper bound is the worst-case privacy profile `δ(ε)` of `T` tokens.

## The results

*Generic, for a finite alphabet.* Let each conditional pair consist of probability laws and have a one-step hockey-stick value of at
most `Λ ≤ 1` at the level `e^ε₀`. This gives the upper bound only. The exact value needs more: a pair in the class with an event of
`Q`-mass `0` and `P`-mass `Λ` (then the bound is attained), or such pairs with `P`-masses arbitrarily close to `Λ` (then it is the least
upper bound). A class with equal laws only, for example, has the profile `0`.

* `transcript_value_le` (and `transcript_value_le_symm` for both directions): if each conditional pair has hockey-stick value at most
  `Λ ≤ 1` at the level `e^ε₀`, each transcript value for `ε ≥ T ε₀` is at most `1 - (1 - Λ)^T`.
* `transcript_value_lt`: the bound is strict if `Λ < 1`, `T ≥ 1` and the bound for the first token is strict.
* `le_product_value`, `le_transcript_value`: if an event has `Q`-mass `0` and `P`-mass at least `Λ` at each step, the value is
  at least `1 - (1 - Λ)^T`, for **every** real `ε`.
* `isGreatest_adaptiveValues`, `isLUB_adaptiveValues`: the exact worst case `1 - (1 - Λ)^T` for a class and `ε ≥ T ε₀`, attained or as a
  least upper bound, under the two hypotheses above.

*Nucleus sampling with target mass `π`, `0 < b`, `nucleusThreshold b < π < 1`.* Here `Λ = nucleusPlateau b π` and `ε₀ = nucleusCut b π`.

* `isGreatest_adaptiveNucleus`: **attained**. One finite vocabulary and each sufficiently wide box give the largest value
  `1 - (1 - Λ)^T` for each `T` and each `ε ≥ T ε₀`.
* `isLUB_adaptiveNucleus`: for each box with `2 b ≤ a`, the same number is the least upper bound over all finite vocabularies.
* `exists_adaptiveNucleus_ge`: the lower bound for every real `ε`.
* `exists_adaptiveNucleus_of_card`: a fixed vocabulary. Let `k = ⌈π V⌉` and `1 ≤ k ≤ V ≤ 2 k`. For all `a, b > 0` the lower bound is
  `1 - (1 - (V - k) / k)^T`, for each admissible choice inside ties and every real `ε`.

*Min-p sampling with cut `m`, `0 < b ≤ m < a`, `V ≥ 2`.* Here `Λ = minPDelta V m b` and `ε₀ = boxEps V a b`.

* `isLUB_adaptiveMinP`: the least upper bound for `ε ≥ T ε₀` is `1 - (1 - Λ)^T`. It is **not attained** for `T ≥ 1`
  (`adaptiveMinP_lt`, `not_isGreatest_adaptiveMinP`). `exists_adaptiveMinP_gt` is the lower bound for every real `ε`.

*Numbers.* For `π = 19/20` the one-token plateau tends to `1/19` as `b` goes to `0`, and it is larger than `1/19` for each `b > 0`.
`nucleus_floor_tokens` is about this limit floor: `1 - (1 - 1/19)^T` is above `99/100` for `T = 100`, above `1/2` for `T = 13` and
below `1/2` for `T = 12`. (The number for `T = 12` is not an upper bound of the privacy loss of `12` tokens.)
`exists_adaptiveNucleus_nineteen_twentieths`: for each `0 < b < log 19`, a finite vocabulary and each sufficiently wide box have
values above `99/100` (`T = 100`) and above `1/2` (`T = 13`), for every real `ε`. `exists_adaptiveNucleus_50257`: more than `0.9955`
for `100` tokens with `50257` candidates and `π = 0.95`, for all `a, b > 0`.

These numbers are a worst case over score vectors. They are not a statement about typical text or about one given language model.

## The proof

*Upper bound.* Induction on `T`. Let `d = 1 - (1 - Λ)^(T - 1)`. After the first token `i` the continuation probabilities satisfy
`p i ≤ d + e^((T - 1) ε₀) q i`. The excess `g i = max (p i - d) 0` is in `[0, 1 - d]`. So the one-step guarantee, used for the test
function `g`, adds at most `(1 - d) Λ`, and `d + (1 - d) Λ = 1 - (1 - Λ)^T`. *Strict bound.* Only the first token must have a strict
bound, because `1 - d > 0`. *Lower bound.* Use one pair at each step and the event "some token is in the lost set". It has
probability `1 - (1 - Λ)^T` under one input and `0` under the other input. (This is one construction, not a property of each decoder.)
*Nucleus, all vocabularies.* At the level `2 b` the larger of the two lost masses bounds each value (`trunc_sub_le_max_lostMass`). So
values near the plateau give lost masses near the plateau.

## Limits

* Worst case only. The class permits a new neighbouring score pair after each history. A real model restricts the possible scores.
* The number of tokens is fixed. A fixed number can represent an early stop: add a stop symbol to the alphabet and fill the other
  positions with it. After a public stop both conditional laws are the point mass on this symbol, and a pair of equal laws has the
  hockey-stick value `0` for each `ε₀ ≥ 0`. The generic theorems apply to the class with this additional pair. The file has no theorem
  for the decoder classes with this additional pair. Whether such a pair is already in `nucleusPairs` or `truncPairs` depends on the
  parameters.
* `T ε₀` is a sufficient level for the exact value. We have no proof that it is the smallest one. Below `T ε₀` the file gives only the
  lower bound.
* The exact nucleus value is uniform in the vocabulary, or for one special vocabulary. It is not the profile of each fixed vocabulary.
* Top-k is not in this file.

## Earlier work

The composition step is known. For `ε₀ ≥ 0` and one-step guarantees in both directions, the upper bound is the case `i = 0` of the
optimal composition theorem of Kairouz, Oh and Viswanath (arXiv 1311.0776v4, Theorem 3.3). `DPLean.Core.ApproxTight` has the same law for
two stages with measures and kernels (`approx_composes_sharp`). The proof for finite sums in this file also gives an inequality for one
direction and a strict version. The application to decoders follows easily from this law and the one-token results in
`DPLean.Selection.NucleusProfile` and `DPLean.Selection.MinP`. PMixED (arXiv 2403.15638, Section 5.1) leaves the extension to truncated
decoding open. In a search until 24 December 2026 we did not find these statements for nucleus and min-p transcripts.
-/

open Finset Filter Topology

namespace DPLean

/-! ### Adaptive transcripts on a finite alphabet -/

section Model

variable {ι : Type*}

/-- The law of the first `T` tokens. `P h` is the conditional law of the next token after the history `h` (the list of the earlier
tokens, the oldest token first). The recursion splits off the first token. `transcriptLaw_eq_prod` gives the product formula. -/
def transcriptLaw : (List ι → ι → ℝ) → (T : ℕ) → (Fin T → ι) → ℝ
  | _, 0, _ => 1
  | P, T + 1, y => P [] (y 0) * transcriptLaw (fun h => P (y 0 :: h)) T (Fin.tail y)

/-- **The product formula.** The probability of a transcript is the product of the conditional probabilities of its tokens. The
history before the token `t` is the list `y 0, …, y (t - 1)`. -/
theorem transcriptLaw_eq_prod (P : List ι → ι → ℝ) (T : ℕ) (y : Fin T → ι) :
    transcriptLaw P T y = ∏ t : Fin T, P (List.ofFn fun j : Fin t => y ⟨j, j.2.trans t.2⟩) (y t) := by
  induction T generalizing P with
  | zero => simp [transcriptLaw]
  | succ T ih =>
    rw [transcriptLaw, ih, Fin.prod_univ_succ]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    simp only [Fin.val_succ, List.ofFn_succ]
    rfl

/-- If the conditional laws do not depend on the history, the transcript law is the product law. -/
theorem transcriptLaw_const (p : ι → ℝ) (T : ℕ) (y : Fin T → ι) :
    transcriptLaw (fun _ => p) T y = ∏ t, p (y t) := transcriptLaw_eq_prod _ T y

theorem transcriptLaw_nonneg {P : List ι → ι → ℝ} {T : ℕ} (hP : ∀ h : List ι, h.length < T → ∀ i, 0 ≤ P h i)
    (y : Fin T → ι) : 0 ≤ transcriptLaw P T y := by
  rw [transcriptLaw_eq_prod]
  exact prod_nonneg fun t _ => hP _ (by simp) _

variable [Fintype ι]

/-- `p` is a probability law on the finite set `ι`. -/
def IsFinLaw (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem IsFinLaw.sum_le_one {p : ι → ℝ} (hp : IsFinLaw p) (S : Finset ι) : ∑ i ∈ S, p i ≤ 1 := by
  rw [← hp.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => hp.1 i

variable [DecidableEq ι]

/-- The mass of an event, split at the first token. -/
private theorem sum_transcriptLaw_succ (P : List ι → ι → ℝ) (T : ℕ) (S : Finset (Fin (T + 1) → ι)) :
    ∑ y ∈ S, transcriptLaw P (T + 1) y =
      ∑ i, P [] i * ∑ y ∈ univ.filter (fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S),
        transcriptLaw (fun h => P (i :: h)) T y := by
  have h1 : ∑ y ∈ S, transcriptLaw P (T + 1) y = ∑ y, if y ∈ S then transcriptLaw P (T + 1) y else 0 := by simp
  rw [h1, ← (Fin.consEquiv fun _ : Fin (T + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (Fin.consEquiv fun _ : Fin (T + 1) => ι) (i, y) = Fin.cons i y := rfl
  simp only [e, transcriptLaw, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_zero]

/-- The transcript law is a probability law. -/
theorem isFinLaw_transcriptLaw {P : List ι → ι → ℝ} {T : ℕ} (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) :
    IsFinLaw (transcriptLaw P T) := by
  refine ⟨transcriptLaw_nonneg fun h hh => (hP h hh).1, ?_⟩
  induction T generalizing P with
  | zero => simp [transcriptLaw]
  | succ T ih =>
    rw [sum_transcriptLaw_succ, ← (hP [] (by simp)).2]
    refine sum_congr rfl fun i _ => ?_
    simp only [mem_univ, filter_true]
    rw [ih fun h hh => hP (i :: h) (by simpa using hh), mul_one]

/-! ### The upper bound -/

omit [DecidableEq ι] in
/-- One step of the induction. The continuation probabilities satisfy `p i ≤ d + K q i`. Then some event `S` of the first token
bounds the loss of the two mixtures. -/
private theorem exists_step {P Q p q : ι → ℝ} {d K K₀ : ℝ} (hP : IsFinLaw P) (hQ : IsFinLaw Q) (hK₀ : 0 ≤ K₀) (hK : 0 ≤ K)
    (hd : d ≤ 1) (hp : ∀ i, p i ≤ 1) (hq : ∀ i, 0 ≤ q i) (h : ∀ i, p i ≤ d + K * q i) :
    ∃ S : Finset ι, ∑ i, P i * p i - K₀ * K * ∑ i, Q i * q i ≤
      d + (1 - d) * (∑ i ∈ S, P i - K₀ * ∑ i ∈ S, Q i) := by
  classical
  refine ⟨univ.filter fun i => 0 < P i - K₀ * Q i, ?_⟩
  have key : ∀ i, P i * p i - K₀ * K * (Q i * q i) ≤
      P i * d + if 0 < P i - K₀ * Q i then (1 - d) * (P i - K₀ * Q i) else 0 := by
    intro i
    -- the excess of the continuation probability over `d`
    obtain ⟨g, hg0, hg1, hgp, hgq⟩ : ∃ g, 0 ≤ g ∧ g ≤ 1 - d ∧ p i ≤ d + g ∧ g ≤ K * q i :=
      ⟨max (p i - d) 0, le_max_right _ _, max_le (by linarith [hp i]) (by linarith),
        by linarith [le_max_left (p i - d) 0], max_le (by linarith [h i]) (mul_nonneg hK (hq i))⟩
    have h1 := mul_le_mul_of_nonneg_left hgp (hP.1 i)
    have h2 := mul_le_mul_of_nonneg_left hgq (mul_nonneg hK₀ (hQ.1 i))
    have h3 : (P i - K₀ * Q i) * g ≤ if 0 < P i - K₀ * Q i then (1 - d) * (P i - K₀ * Q i) else 0 := by
      split_ifs with hc
      · rw [mul_comm (1 - d)]
        exact mul_le_mul_of_nonneg_left hg1 hc.le
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hg0
    linarith
  have h4 := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, hP.2, one_mul, ← sum_filter, ← mul_sum, sum_sub_distrib,
    ← mul_sum] at h4
  exact h4

private theorem one_sub_pow_le_one {Λ : ℝ} (hΛ : Λ ≤ 1) (T : ℕ) : 1 - (1 - Λ) ^ T ≤ 1 := by
  linarith [pow_nonneg (sub_nonneg.2 hΛ) T]

/-- The bound at the level `e^(T ε₀)`, and the reduction to the first token. -/
private theorem transcript_aux {ε₀ Λ : ℝ} (hΛ : Λ ≤ 1) (T : ℕ) :
    ∀ {P Q : List ι → ι → ℝ}, (∀ h : List ι, h.length < T → IsFinLaw (P h)) →
      (∀ h : List ι, h.length < T → IsFinLaw (Q h)) →
      (∀ h : List ι, h.length < T → ∀ S : Finset ι, ∑ i ∈ S, P h i - Real.exp ε₀ * ∑ i ∈ S, Q h i ≤ Λ) →
      ∀ S : Finset (Fin T → ι),
        ∑ y ∈ S, transcriptLaw P T y - Real.exp (T * ε₀) * ∑ y ∈ S, transcriptLaw Q T y ≤ 1 - (1 - Λ) ^ T := by
  induction T with
  | zero =>
    intro P Q _ _ _ S
    simp [transcriptLaw]
  | succ T ih =>
    intro P Q hP hQ h S
    have hs : ∀ (i : ι) (l : List ι), l.length < T → (i :: l).length < T + 1 := fun i l hl => by simpa using hl
    rw [sum_transcriptLaw_succ, sum_transcriptLaw_succ]
    obtain ⟨A, hA⟩ := exists_step (hP [] (by simp)) (hQ [] (by simp)) (Real.exp_pos ε₀).le (Real.exp_pos (T * ε₀)).le
      (one_sub_pow_le_one hΛ T)
      (fun i => (isFinLaw_transcriptLaw fun l hl => hP (i :: l) (hs i l hl)).sum_le_one
        (univ.filter fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S))
      (fun i => sum_nonneg fun y _ => transcriptLaw_nonneg (fun l hl => (hQ (i :: l) (hs i l hl)).1) y)
      (fun i => by
        have := ih (fun l hl => hP (i :: l) (hs i l hl)) (fun l hl => hQ (i :: l) (hs i l hl))
          (fun l hl => h (i :: l) (hs i l hl)) (univ.filter fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S)
        linarith)
    have he : Real.exp ((T + 1 : ℕ) * ε₀) = Real.exp ε₀ * Real.exp (T * ε₀) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (h [] (by simp) A) (pow_nonneg (sub_nonneg.2 hΛ) T)
    rw [pow_succ]
    linarith

/-- **The upper bound for `T` adaptive steps.** Assume that after each history of length less than `T` the two conditional laws have
hockey-stick value at most `Λ` at the level `e^ε₀`, with `Λ ≤ 1`. (The empty event shows that then `0 ≤ Λ` if `T ≥ 1`.) Then for each
`ε ≥ T ε₀` and each event `S` of transcripts, `P(S) - e^ε Q(S) ≤ 1 - (1 - Λ)^T`. This is one direction. For the other direction, use
the theorem with `P` and `Q` exchanged (`transcript_value_le_symm`). -/
theorem transcript_value_le {P Q : List ι → ι → ℝ} {T : ℕ} {ε₀ Λ ε : ℝ} (hΛ : Λ ≤ 1)
    (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) (hQ : ∀ h : List ι, h.length < T → IsFinLaw (Q h))
    (h : ∀ h : List ι, h.length < T → ∀ S : Finset ι, ∑ i ∈ S, P h i - Real.exp ε₀ * ∑ i ∈ S, Q h i ≤ Λ)
    (hε : T * ε₀ ≤ ε) (S : Finset (Fin T → ι)) :
    ∑ y ∈ S, transcriptLaw P T y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q T y ≤ 1 - (1 - Λ) ^ T := by
  have h0 : 0 ≤ ∑ y ∈ S, transcriptLaw Q T y := sum_nonneg fun y _ => transcriptLaw_nonneg (fun l hl => (hQ l hl).1) y
  linarith [transcript_aux hΛ T hP hQ h S, mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hε) h0]

/-- **Both directions.** If the one-step guarantee holds in both directions, the transcript guarantee holds in both directions. -/
theorem transcript_value_le_symm {P Q : List ι → ι → ℝ} {T : ℕ} {ε₀ Λ ε : ℝ} (hΛ : Λ ≤ 1)
    (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) (hQ : ∀ h : List ι, h.length < T → IsFinLaw (Q h))
    (h : ∀ h : List ι, h.length < T → ∀ S : Finset ι, ∑ i ∈ S, P h i - Real.exp ε₀ * ∑ i ∈ S, Q h i ≤ Λ ∧
      ∑ i ∈ S, Q h i - Real.exp ε₀ * ∑ i ∈ S, P h i ≤ Λ)
    (hε : T * ε₀ ≤ ε) (S : Finset (Fin T → ι)) :
    ∑ y ∈ S, transcriptLaw P T y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q T y ≤ 1 - (1 - Λ) ^ T ∧
      ∑ y ∈ S, transcriptLaw Q T y - Real.exp ε * ∑ y ∈ S, transcriptLaw P T y ≤ 1 - (1 - Λ) ^ T :=
  ⟨transcript_value_le hΛ hP hQ (fun l hl A => (h l hl A).1) hε S,
    transcript_value_le hΛ hQ hP (fun l hl A => (h l hl A).2) hε S⟩

/-- **A strict bound.** If `T ≥ 1`, `Λ < 1` and the bound for the *first* token is strict for each event, the bound for the
transcript is strict. The later tokens need only the bound `≤ Λ`. -/
theorem transcript_value_lt {P Q : List ι → ι → ℝ} {T : ℕ} {ε₀ Λ ε : ℝ} (hT : 1 ≤ T) (hΛ : Λ < 1)
    (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) (hQ : ∀ h : List ι, h.length < T → IsFinLaw (Q h))
    (h : ∀ h : List ι, h.length < T → ∀ S : Finset ι, ∑ i ∈ S, P h i - Real.exp ε₀ * ∑ i ∈ S, Q h i ≤ Λ)
    (h₀ : ∀ S : Finset ι, ∑ i ∈ S, P [] i - Real.exp ε₀ * ∑ i ∈ S, Q [] i < Λ)
    (hε : T * ε₀ ≤ ε) (S : Finset (Fin T → ι)) :
    ∑ y ∈ S, transcriptLaw P T y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q T y < 1 - (1 - Λ) ^ T := by
  obtain ⟨T, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hs : ∀ (i : ι) (l : List ι), l.length < T → (i :: l).length < T + 1 := fun i l hl => by simpa using hl
  have h0 : 0 ≤ ∑ y ∈ S, transcriptLaw Q (T + 1) y :=
    sum_nonneg fun y _ => transcriptLaw_nonneg (fun l hl => (hQ l hl).1) y
  have hmono := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hε) h0
  refine lt_of_le_of_lt (sub_le_sub_left hmono _) ?_
  rw [sum_transcriptLaw_succ, sum_transcriptLaw_succ]
  obtain ⟨A, hA⟩ := exists_step (hP [] (by simp)) (hQ [] (by simp)) (Real.exp_pos ε₀).le (Real.exp_pos (T * ε₀)).le
    (one_sub_pow_le_one hΛ.le T)
    (fun i => (isFinLaw_transcriptLaw fun l hl => hP (i :: l) (hs i l hl)).sum_le_one
      (univ.filter fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S))
    (fun i => sum_nonneg fun y _ => transcriptLaw_nonneg (fun l hl => (hQ (i :: l) (hs i l hl)).1) y)
    (fun i => by
      have := transcript_aux hΛ.le T (fun l hl => hP (i :: l) (hs i l hl)) (fun l hl => hQ (i :: l) (hs i l hl))
        (fun l hl => h (i :: l) (hs i l hl)) (univ.filter fun y : Fin T → ι => (Fin.cons i y : Fin (T + 1) → ι) ∈ S)
      linarith)
  have he : Real.exp ((T + 1 : ℕ) * ε₀) = Real.exp ε₀ * Real.exp (T * ε₀) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [he]
  have h1 := mul_lt_mul_of_pos_left (h₀ A) (pow_pos (sub_pos.2 hΛ) T)
  rw [pow_succ]
  linarith

/-! ### The lower bound -/

/-- The event "some token of the transcript is in `A`". -/
def someTokenIn (A : Finset ι) (T : ℕ) : Finset (Fin T → ι) := univ.filter fun y => ∃ t, y t ∈ A

/-- If each conditional law gives `A` at least the mass `Λ`, no token is in `A` with probability at most `(1 - Λ)^T`. -/
private theorem sum_avoid_le {P : List ι → ι → ℝ} {T : ℕ} {Λ : ℝ} {A : Finset ι} (hΛ : Λ ≤ 1)
    (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) (hA : ∀ h : List ι, h.length < T → Λ ≤ ∑ i ∈ A, P h i) :
    ∑ y ∈ (someTokenIn A T)ᶜ, transcriptLaw P T y ≤ (1 - Λ) ^ T := by
  induction T generalizing P with
  | zero =>
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => ?_).trans_eq ?_ <;> simp [transcriptLaw]
  | succ T ih =>
    have hs : ∀ (i : ι) (l : List ι), l.length < T → (i :: l).length < T + 1 := fun i l hl => by simpa using hl
    have h0 := hP [] (by simp)
    rw [sum_transcriptLaw_succ]
    calc _ ≤ ∑ i, if i ∈ Aᶜ then P [] i * (1 - Λ) ^ T else 0 := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with hi
          · refine mul_le_mul_of_nonneg_left ?_ (h0.1 i)
            refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
              (ih (fun l hl => hP (i :: l) (hs i l hl)) fun l hl => hA (i :: l) (hs i l hl))
            ext y
            simp [someTokenIn, Fin.forall_fin_succ, mem_compl.1 hi]
          · rw [filter_eq_empty_iff.2, sum_empty, mul_zero]
            intro y _
            simp only [someTokenIn, mem_compl, mem_filter, mem_univ, true_and, not_not]
            exact ⟨0, by simpa using hi⟩
      _ = (∑ i ∈ Aᶜ, P [] i) * (1 - Λ) ^ T := by
          rw [sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
      _ ≤ (1 - Λ) * (1 - Λ) ^ T := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.2 hΛ) T)
          have := sum_add_sum_compl A (P [])
          linarith [hA [] (by simp), h0.2]
      _ = _ := by rw [pow_succ, mul_comm]

/-- **The lower bound, for every real `ε`.** Assume that after each history of length less than `T` the event `A` has mass at least
`Λ` under `P` and mass `0` under `Q`. Then the event "some token is in `A`" has the value at least `1 - (1 - Λ)^T`. Its mass under
`Q` is `0`, so no `ε` helps. -/
theorem le_transcript_value {P Q : List ι → ι → ℝ} {T : ℕ} {Λ : ℝ} {A : Finset ι}
    (hP : ∀ h : List ι, h.length < T → IsFinLaw (P h)) (hQ : ∀ h : List ι, h.length < T → IsFinLaw (Q h))
    (hA : ∀ h : List ι, h.length < T → Λ ≤ ∑ i ∈ A, P h i) (hA' : ∀ h : List ι, h.length < T → ∑ i ∈ A, Q h i = 0) (ε : ℝ) :
    1 - (1 - Λ) ^ T ≤ ∑ y ∈ someTokenIn A T, transcriptLaw P T y -
      Real.exp ε * ∑ y ∈ someTokenIn A T, transcriptLaw Q T y := by
  have hQ0 : ∑ y ∈ someTokenIn A T, transcriptLaw Q T y = 0 := by
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht⟩ := (mem_filter.1 hy).2
    rw [transcriptLaw_eq_prod]
    have hlen : (List.ofFn fun j : Fin t => y ⟨j, j.2.trans t.2⟩).length < T := by simp
    exact prod_eq_zero (mem_univ t) ((sum_eq_zero_iff_of_nonneg fun i _ => (hQ _ hlen).1 i).1 (hA' _ hlen) _ ht)
  have h1 := sum_add_sum_compl (someTokenIn A T) (transcriptLaw P T)
  rw [(isFinLaw_transcriptLaw hP).2] at h1
  rw [hQ0, mul_zero, sub_zero]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using sum_nonneg fun y _ => transcriptLaw_nonneg (fun l hl => (hP l hl).1) y
  · have hΛ : Λ ≤ 1 := (hA [] hT).trans ((hP [] hT).sum_le_one A)
    linarith [sum_avoid_le hΛ hP hA]

/-- **The lower bound for one repeated pair.** If the event `A` has `Q`-mass `0` and `P`-mass `Λ`, the `T`-fold product pair has an
event with value at least `1 - (1 - Λ)^T`, for every real `ε`. -/
theorem le_product_value {p q : ι → ℝ} {Λ : ℝ} {A : Finset ι} (hp : IsFinLaw p) (hq : IsFinLaw q) (hA : ∑ i ∈ A, p i = Λ)
    (hA' : ∑ i ∈ A, q i = 0) (T : ℕ) (ε : ℝ) :
    1 - (1 - Λ) ^ T ≤ ∑ y ∈ someTokenIn A T, ∏ t, p (y t) - Real.exp ε * ∑ y ∈ someTokenIn A T, ∏ t, q (y t) := by
  simp only [← transcriptLaw_const]
  exact le_transcript_value (fun _ _ => hp) (fun _ _ => hq) (fun _ _ => hA.ge) (fun _ _ => hA') ε

/-! ### The worst case for a class of conditional pairs -/

/-- All values `P(S) - e^ε Q(S)` of `T` adaptive steps for a class `C` of ordered pairs of laws: after each history the adversary
chooses a pair from `C` for the next token, and `S` is an event of transcripts. -/
def adaptiveValues (C : Set ((ι → ℝ) × (ι → ℝ))) (T : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ∃ P Q : List ι → ι → ℝ, (∀ h, (P h, Q h) ∈ C) ∧ ∃ S : Finset (Fin T → ι),
    x = ∑ y ∈ S, transcriptLaw P T y - Real.exp ε * ∑ y ∈ S, transcriptLaw Q T y}

/-- The upper bound for a class. -/
theorem mem_upperBounds_adaptiveValues {C : Set ((ι → ℝ) × (ι → ℝ))} {ε₀ Λ ε : ℝ} {T : ℕ} (hΛ : Λ ≤ 1)
    (hC : ∀ c ∈ C, IsFinLaw c.1 ∧ IsFinLaw c.2)
    (h : ∀ c ∈ C, ∀ S : Finset ι, ∑ i ∈ S, c.1 i - Real.exp ε₀ * ∑ i ∈ S, c.2 i ≤ Λ) (hε : T * ε₀ ≤ ε) :
    1 - (1 - Λ) ^ T ∈ upperBounds (adaptiveValues C T ε) := by
  rintro _ ⟨P, Q, hPQ, S, rfl⟩
  exact transcript_value_le hΛ (fun l _ => (hC _ (hPQ l)).1) (fun l _ => (hC _ (hPQ l)).2) (fun l _ => h _ (hPQ l)) hε S

/-- The lower bound for a class, for every real `ε`: use one pair at each step. -/
theorem exists_adaptiveValues_ge {C : Set ((ι → ℝ) × (ι → ℝ))} {Λ : ℝ} {c : (ι → ℝ) × (ι → ℝ)} (hc : c ∈ C)
    (hC : IsFinLaw c.1 ∧ IsFinLaw c.2) {A : Finset ι} (hA : Λ ≤ ∑ i ∈ A, c.1 i) (hA' : ∑ i ∈ A, c.2 i = 0) (T : ℕ) (ε : ℝ) :
    ∃ x ∈ adaptiveValues C T ε, 1 - (1 - Λ) ^ T ≤ x :=
  ⟨_, ⟨fun _ => c.1, fun _ => c.2, fun _ => hc, someTokenIn A T, rfl⟩,
    le_transcript_value (fun _ _ => hC.1) (fun _ _ => hC.2) (fun _ _ => hA) (fun _ _ => hA') ε⟩

/-- **The exact worst case, attained.** Let each pair of the class `C` have hockey-stick value at most `Λ ≤ 1` at the level `e^ε₀`. Let
one pair of `C` have an event with `Q`-mass `0` and `P`-mass `Λ`. Then for each `ε ≥ T ε₀` the largest value of `T` adaptive steps is
`1 - (1 - Λ)^T`. -/
theorem isGreatest_adaptiveValues {C : Set ((ι → ℝ) × (ι → ℝ))} {ε₀ Λ ε : ℝ} {T : ℕ} (hΛ : Λ ≤ 1)
    (hC : ∀ c ∈ C, IsFinLaw c.1 ∧ IsFinLaw c.2)
    (h : ∀ c ∈ C, ∀ S : Finset ι, ∑ i ∈ S, c.1 i - Real.exp ε₀ * ∑ i ∈ S, c.2 i ≤ Λ)
    (hatt : ∃ c ∈ C, ∃ A : Finset ι, ∑ i ∈ A, c.1 i = Λ ∧ ∑ i ∈ A, c.2 i = 0) (hε : T * ε₀ ≤ ε) :
    IsGreatest (adaptiveValues C T ε) (1 - (1 - Λ) ^ T) := by
  have hub := mem_upperBounds_adaptiveValues hΛ hC h hε
  obtain ⟨c, hc, A, hA, hA'⟩ := hatt
  obtain ⟨x, hx, hle⟩ := exists_adaptiveValues_ge hc (hC c hc) hA.ge hA' T ε
  exact ⟨le_antisymm hle (hub hx) ▸ hx, hub⟩

/-- A number below `1 - (1 - Λ)^T` is below `1 - (1 - x)^T` for some `x < Λ`. -/
private theorem exists_lt_of_lt_one_sub_pow {Λ y : ℝ} {T : ℕ} (hy : y < 1 - (1 - Λ) ^ T) :
    ∃ x < Λ, y < 1 - (1 - x) ^ T := by
  have hcont : Continuous fun x : ℝ => 1 - (1 - x) ^ T := by fun_prop
  have h1 : ∀ᶠ x in 𝓝[<] Λ, y < 1 - (1 - x) ^ T :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually_const_lt hy)
  obtain ⟨x, hx, hxΛ⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨x, hxΛ, hx⟩

/-- **The lower bound for a class that only approaches `Λ`, for every real `ε`.** Some value is above each `y < 1 - (1 - Λ)^T`. -/
theorem exists_adaptiveValues_gt {C : Set ((ι → ℝ) × (ι → ℝ))} {Λ : ℝ} {T : ℕ}
    (hC : ∀ c ∈ C, IsFinLaw c.1 ∧ IsFinLaw c.2)
    (happ : ∀ x < Λ, ∃ c ∈ C, ∃ A : Finset ι, x < ∑ i ∈ A, c.1 i ∧ ∑ i ∈ A, c.2 i = 0) (ε : ℝ) {y : ℝ}
    (hy : y < 1 - (1 - Λ) ^ T) : ∃ x ∈ adaptiveValues C T ε, y < x := by
  obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_one_sub_pow hy
  obtain ⟨c, hc, A, hA, hA'⟩ := happ x hx
  obtain ⟨z, hz, hle⟩ := exists_adaptiveValues_ge hc (hC c hc) hA.le hA' T ε
  exact ⟨z, hz, hyx.trans_le hle⟩

/-- **The exact worst case, as a least upper bound.** Here the class has pairs whose `Q`-null events have `P`-mass arbitrarily close to
`Λ`. The value can be attained or not. -/
theorem isLUB_adaptiveValues {C : Set ((ι → ℝ) × (ι → ℝ))} {ε₀ Λ ε : ℝ} {T : ℕ} (hΛ : Λ ≤ 1)
    (hC : ∀ c ∈ C, IsFinLaw c.1 ∧ IsFinLaw c.2)
    (h : ∀ c ∈ C, ∀ S : Finset ι, ∑ i ∈ S, c.1 i - Real.exp ε₀ * ∑ i ∈ S, c.2 i ≤ Λ)
    (happ : ∀ x < Λ, ∃ c ∈ C, ∃ A : Finset ι, x < ∑ i ∈ A, c.1 i ∧ ∑ i ∈ A, c.2 i = 0) (hε : T * ε₀ ≤ ε) :
    IsLUB (adaptiveValues C T ε) (1 - (1 - Λ) ^ T) := by
  refine ⟨mem_upperBounds_adaptiveValues hΛ hC h hε, fun u hu => le_of_forall_lt fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := exists_adaptiveValues_gt hC happ ε hy
  exact hyx.trans_le (hu hx)

/-! ### Truncated softmax laws -/

/-- A law truncated to a set of positive mass is a probability law. -/
theorem isFinLaw_truncLaw {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {N : Finset ι} (hN : 0 < ∑ i ∈ N, p i) : IsFinLaw (truncLaw p N) := by
  refine ⟨truncLaw_nonneg hp N, ?_⟩
  rw [← sum_truncLaw hN]
  exact (sum_subset (subset_univ N) fun i _ hi => by simp [truncLaw, hi]).symm

omit [Fintype ι] in
/-- The other input gives the lost tokens the mass `0`. -/
private theorem sum_lost_eq_zero (p' : ι → ℝ) (N N' : Finset ι) : ∑ i ∈ N \ N', truncLaw p' N' i = 0 :=
  sum_eq_zero fun i hi => by simp [truncLaw, (mem_sdiff.1 hi).2]

end Model

/-! ### Nucleus sampling -/

section Nucleus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b π ε : ℝ}

/-- The ordered pairs of one-token laws of nucleus sampling: two neighbouring score vectors in the box, and a nucleus for each. -/
def nucleusPairs (ι : Type*) [Fintype ι] [DecidableEq ι] (a b π : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {c | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ N N' : Finset ι, IsNucleus (softmax s) π N ∧ IsNucleus (softmax s') π N' ∧
    c = (truncLaw (softmax s) N, truncLaw (softmax s') N')}

/-- For one token, the class gives the values `nucleusValues` of `DPLean.Selection.NucleusProfile`. -/
theorem nucleusValues_eq (a b π ε : ℝ) :
    nucleusValues ι a b π ε = {x | ∃ c ∈ nucleusPairs ι a b π, ∃ S : Finset ι,
      x = ∑ i ∈ S, c.1 i - Real.exp ε * ∑ i ∈ S, c.2 i} := by
  ext x
  constructor
  · rintro ⟨s, s', h, N, N', hN, hN', S, rfl⟩
    exact ⟨_, ⟨s, s', h, N, N', hN, hN', rfl⟩, S, rfl⟩
  · rintro ⟨_, ⟨s, s', h, N, N', hN, hN', rfl⟩, S, rfl⟩
    exact ⟨s, s', h, N, N', hN, hN', S, rfl⟩

theorem isFinLaw_nucleus (hπ : 0 < π) (s : ι → ℝ) {N : Finset ι} (hN : IsNucleus (softmax s) π N) :
    IsFinLaw (truncLaw (softmax s) N) := isFinLaw_truncLaw (fun i => (softmax_pos s i).le) (hπ.trans_le hN.2.1)

theorem isFinLaw_nucleusPairs (hπ : 0 < π) : ∀ c ∈ nucleusPairs ι a b π, IsFinLaw c.1 ∧ IsFinLaw c.2 := by
  rintro _ ⟨s, s', -, N, N', hN, hN', rfl⟩
  exact ⟨isFinLaw_nucleus hπ s hN, isFinLaw_nucleus hπ s' hN'⟩

/-- The one-token bound at the transition point `nucleusCut b π`. -/
private theorem nucleusPairs_le (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∀ c ∈ nucleusPairs ι a b π, ∀ S : Finset ι,
      ∑ i ∈ S, c.1 i - Real.exp (nucleusCut b π) * ∑ i ∈ S, c.2 i ≤ nucleusPlateau b π := by
  rintro _ ⟨s, s', h, N, N', hN, hN', rfl⟩ S
  rw [← nucleusDelta_of_cut_le hb ((nucleusThreshold_pos b).trans hπ) hπ1.le le_rfl]
  exact trunc_profile_le_nucleusDelta h hπ (nucleusCut_pos hb hπ hπ1.le).le hN.2.1 hN'.2.1 S

theorem nucleusPlateau_lt_one (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) : nucleusPlateau b π < 1 := by
  rw [← nucleusDelta_of_cut_le hb ((nucleusThreshold_pos b).trans hπ) hπ1.le le_rfl]
  exact nucleusDelta_lt_one hb hπ hπ1.le (nucleusCut_pos hb hπ hπ1.le).le

/-- **The upper bound for `T` nucleus tokens**, for each finite vocabulary and each box: for `ε ≥ T ε₀` with `ε₀ = nucleusCut b π`, each
value is at most `1 - (1 - nucleusPlateau b π)^T`. -/
theorem mem_upperBounds_adaptiveNucleus (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) {T : ℕ}
    (hε : T * nucleusCut b π ≤ ε) :
    1 - (1 - nucleusPlateau b π) ^ T ∈ upperBounds (adaptiveValues (nucleusPairs ι a b π) T ε) :=
  mem_upperBounds_adaptiveValues (nucleusPlateau_lt_one hb hπ hπ1).le
    (isFinLaw_nucleusPairs ((nucleusThreshold_pos b).trans hπ)) (nucleusPairs_le hb hπ hπ1) hε

/-- One pair with the lost mass `nucleusPlateau b π`, for a sufficiently wide box. -/
private theorem exists_nucleusPairs_plateau (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∃ c ∈ nucleusPairs (Fin n ⊕ Unit ⊕ Fin n) a b π,
      ∃ A : Finset (Fin n ⊕ Unit ⊕ Fin n), ∑ i ∈ A, c.1 i = nucleusPlateau b π ∧ ∑ i ∈ A, c.2 i = 0 := by
  obtain ⟨n, a₀, h⟩ := exists_eq_nucleusPlateau hb hπ hπ1
  refine ⟨n, a₀, fun a ha => ?_⟩
  obtain ⟨s, s', hadj, N, N', S, hN, hN', h0, hv⟩ := h a ha
  refine ⟨_, ⟨s, s', hadj, N, N', hN, hN', rfl⟩, S, ?_, h0⟩
  have := hv 0
  rwa [h0, mul_zero, sub_zero] at this

/-- **`T` adaptive nucleus tokens: the exact worst case, attained (`IsGreatest`).** Let `0 < b` and `nucleusThreshold b < π < 1`. There
are one finite vocabulary and one width `a₀` such that for each box width `a ≥ a₀`, each number of tokens `T` and each
`ε ≥ T ε₀` (`ε₀ = nucleusCut b π`) the largest value is `1 - (1 - nucleusPlateau b π)^T`. The same vocabulary works for each `T`. -/
theorem isGreatest_adaptiveNucleus (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∀ (T : ℕ), ∀ ε ≥ T * nucleusCut b π,
      IsGreatest (adaptiveValues (nucleusPairs (Fin n ⊕ Unit ⊕ Fin n) a b π) T ε) (1 - (1 - nucleusPlateau b π) ^ T) := by
  obtain ⟨n, a₀, h⟩ := exists_nucleusPairs_plateau hb hπ hπ1
  exact ⟨n, a₀, fun a ha T ε hε => isGreatest_adaptiveValues (nucleusPlateau_lt_one hb hπ hπ1).le
    (isFinLaw_nucleusPairs ((nucleusThreshold_pos b).trans hπ)) (nucleusPairs_le hb hπ hπ1) (h a ha) hε⟩

/-- **The lower bound for every real `ε`.** With the same vocabulary and box, some value is at least `1 - (1 - nucleusPlateau b π)^T` for
each real `ε`, also below `T ε₀`. -/
theorem exists_adaptiveNucleus_ge (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∀ (T : ℕ) (ε : ℝ),
      ∃ x ∈ adaptiveValues (nucleusPairs (Fin n ⊕ Unit ⊕ Fin n) a b π) T ε, 1 - (1 - nucleusPlateau b π) ^ T ≤ x := by
  obtain ⟨n, a₀, h⟩ := exists_nucleusPairs_plateau hb hπ hπ1
  refine ⟨n, a₀, fun a ha T ε => ?_⟩
  obtain ⟨c, hc, A, hA, hA'⟩ := h a ha
  exact exists_adaptiveValues_ge hc (isFinLaw_nucleusPairs ((nucleusThreshold_pos b).trans hπ) c hc) hA.ge hA' T ε

/-- For `2 b ≤ a` some finite vocabulary has a pair with a lost mass above each `x < nucleusPlateau b π`. -/
private theorem exists_nucleusPairs_lost (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) {x : ℝ}
    (hx : x < nucleusPlateau b π) :
    ∃ n : ℕ, ∃ c ∈ nucleusPairs (Fin n) a b π, ∃ A : Finset (Fin n), x < ∑ i ∈ A, c.1 i ∧ ∑ i ∈ A, c.2 i = 0 := by
  have hπ0 := (nucleusThreshold_pos b).trans hπ
  -- at the level `2 b` the profile is the plateau, and the larger lost mass bounds each value
  rw [← nucleusDelta_of_cut_le hb hπ0 hπ1.le (nucleusCut_lt hb hπ1).le] at hx
  obtain ⟨n, ⟨z, ⟨s, s', h, N, N', hN, hN', S, rfl⟩, hxz⟩, hn⟩ :=
    ((eventually_exists_nucleusValues hb hba hπ hπ1 (by linarith : 0 ≤ 2 * b) hx).and (eventually_ge_atTop 1)).exists
  have hε : boxEps (Fintype.card (Fin n)) a b ≤ 2 * b := (boxEps_lt_two_mul (by simpa using hn) a hb).le
  have key := trunc_sub_le_max_lostMass (fun i => (softmax_pos s i).le) (fun i => (softmax_pos s' i).le)
    (hπ0.trans_le hN.2.1) (hπ0.trans_le hN'.2.1) (softmax_cond_le h hε _) S
  rcases lt_max_iff.1 (hxz.trans_le key) with h1 | h1
  · exact ⟨n, _, ⟨s, s', h, N, N', hN, hN', rfl⟩, N \ N', h1, sum_lost_eq_zero _ N N'⟩
  · exact ⟨n, _, ⟨s', s, h.symm, N', N, hN', hN, rfl⟩, N' \ N, h1, sum_lost_eq_zero _ N' N⟩

/-- **`T` adaptive nucleus tokens, uniform in the vocabulary (`IsLUB`).** For each box with `2 b ≤ a` and each `ε ≥ T ε₀`, the least upper
bound over all finite vocabularies is `1 - (1 - nucleusPlateau b π)^T`. This theorem does not say if the value is attained in this
box. -/
theorem isLUB_adaptiveNucleus (hb : 0 < b) (hba : 2 * b ≤ a) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) {T : ℕ}
    (hε : T * nucleusCut b π ≤ ε) :
    IsLUB (⋃ n : ℕ, adaptiveValues (nucleusPairs (Fin n) a b π) T ε) (1 - (1 - nucleusPlateau b π) ^ T) := by
  refine ⟨fun x hx => ?_, fun u hu => le_of_forall_lt fun y hy => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact mem_upperBounds_adaptiveNucleus hb hπ hπ1 hε hn
  · obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_one_sub_pow hy
    obtain ⟨n, c, hc, A, hA, hA'⟩ := exists_nucleusPairs_lost hb hba hπ hπ1 hx
    obtain ⟨z, hz, hle⟩ := exists_adaptiveValues_ge hc
      (isFinLaw_nucleusPairs ((nucleusThreshold_pos b).trans hπ) c hc) hA.le hA' T ε
    exact (hyx.trans_le hle).trans_le (hu (Set.mem_iUnion.2 ⟨n, hz⟩))

/-- **A fixed vocabulary, for each tie rule and every real `ε`.** Let `V` be the number of candidates, let `k` be the smallest number with
`k / V ≥ π`, and let `V ≤ 2 k`. For **every** `a > 0` and `b > 0` there are two neighbouring score vectors and an event of transcripts
such that the use of these scores for each token gives a value of at least `1 - (1 - (V - k) / k)^T`. The nuclei `N h`, `N' h` can
depend on the history `h`, and the result holds for each choice inside ties. -/
theorem exists_adaptiveNucleus_of_card (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk0 : 0 < k) (hkV : k ≤ Fintype.card ι)
    (hk2 : Fintype.card ι ≤ 2 * k) (h1 : π ≤ (k : ℝ) / Fintype.card ι) (h2 : ((k : ℝ) - 1) / Fintype.card ι < π) (T : ℕ) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset (Fin T → ι), ∀ N N' : List ι → Finset ι,
      (∀ h, IsNucleus (softmax s) π (N h)) → (∀ h, IsNucleus (softmax s') π (N' h)) → ∀ ε : ℝ,
        1 - (1 - ((Fintype.card ι : ℝ) - k) / k) ^ T ≤
          ∑ y ∈ S, transcriptLaw (fun h => truncLaw (softmax s) (N h)) T y -
            Real.exp ε * ∑ y ∈ S, transcriptLaw (fun h => truncLaw (softmax s') (N' h)) T y := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hπ : 0 < π := (div_nonneg (by linarith) (Nat.cast_nonneg _)).trans_lt h2
  obtain ⟨s, s', h, A, hA⟩ := exists_nucleus_value_eq_of_card ha hb hk0 hkV hk2 h1 h2
  refine ⟨s, s', h, someTokenIn A T, fun N N' hN hN' ε => ?_⟩
  -- the value of `A` does not depend on `ε`, so its mass under the second law is `0`
  have h0 : ∀ l, ∑ i ∈ A, truncLaw (softmax s') (N' l) i = 0 := fun l => by
    have e1 := hA _ _ (hN l) (hN' l) 0
    have e2 := hA _ _ (hN l) (hN' l) (Real.log 2)
    rw [Real.exp_zero] at e1
    rw [Real.exp_log (by norm_num)] at e2
    linarith
  refine le_transcript_value (fun l _ => isFinLaw_nucleus hπ s (hN l)) (fun l _ => isFinLaw_nucleus hπ s' (hN' l))
    (fun l _ => ?_) (fun l _ => h0 l) ε
  have e1 := hA _ _ (hN l) (hN' l) 0
  rw [h0 l, mul_zero, sub_zero] at e1
  exact e1.ge

end Nucleus

/-! ### Truncation rules, and min-p sampling -/

section MinP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b m ε : ℝ}

/-- The ordered pairs of one-token laws of softmax sampling with the truncation rule `N`. -/
def truncPairs (N : (ι → ℝ) → Finset ι) (a b : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {c | ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧ c = (truncLaw (softmax s) (N s), truncLaw (softmax s') (N s'))}

theorem isFinLaw_truncPairs {N : (ι → ℝ) → Finset ι} (hN : ∀ s, (N s).Nonempty) :
    ∀ c ∈ truncPairs N a b, IsFinLaw c.1 ∧ IsFinLaw c.2 := by
  rintro _ ⟨s, s', -, rfl⟩
  exact ⟨isFinLaw_truncLaw (fun i => (softmax_pos s i).le) (sum_softmax_pos s (hN s)),
    isFinLaw_truncLaw (fun i => (softmax_pos s' i).le) (sum_softmax_pos s' (hN s'))⟩

/-- **Each deterministic truncation rule.** Let the one-token profile of the rule at `ε₀ ≥ boxEps V a b` have the least upper bound `Λ ≤ 1`.
Then for `T` adaptive tokens and `ε ≥ T ε₀` the least upper bound is `1 - (1 - Λ)^T`. -/
theorem isLUB_adaptiveTrunc {N : (ι → ℝ) → Finset ι} (hN : ∀ s, (N s).Nonempty) {ε₀ Λ : ℝ} (hΛ : Λ ≤ 1)
    (hε₀ : boxEps (Fintype.card ι) a b ≤ ε₀) (h : IsLUB (truncValues N a b ε₀) Λ) {T : ℕ} (hε : T * ε₀ ≤ ε) :
    IsLUB (adaptiveValues (truncPairs N a b) T ε) (1 - (1 - Λ) ^ T) := by
  refine isLUB_adaptiveValues hΛ (isFinLaw_truncPairs hN) ?_ (fun x hx => ?_) hε
  · rintro _ ⟨s, s', hs, rfl⟩ S
    exact h.1 ⟨s, s', hs, S, rfl⟩
  · obtain ⟨_, ⟨s, s', hs, rfl⟩, hxy, -⟩ := ((truncValues_isLUB_iff hN hε₀ Λ).1 h).exists_between hx
    exact ⟨_, ⟨s, s', hs, rfl⟩, N s \ N s', hxy, sum_lost_eq_zero _ _ _⟩

/-- **`T` adaptive min-p tokens: the exact worst case, a least upper bound (`IsLUB`).** For at least two items, `0 < b ≤ m < a` and
`ε ≥ T boxEps V a b` the least upper bound is `1 - (1 - X / (1 + X))^T` with `X = (V - 1) e^(2 b - m)` (`minPDelta`). It is not attained
for `T ≥ 1`: see `adaptiveMinP_lt`. -/
theorem isLUB_adaptiveMinP (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) (hbm : b ≤ m) (hma : m < a) {T : ℕ}
    (hε : T * boxEps (Fintype.card ι) a b ≤ ε) :
    IsLUB (adaptiveValues (truncPairs (fun s : ι → ℝ => minPSet s m) a b) T ε)
      (1 - (1 - minPDelta (Fintype.card ι) m b) ^ T) :=
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  isLUB_adaptiveTrunc (fun s => minPSet_nonempty s (hb.le.trans hbm)) (minPDelta_lt_one hV m b).le le_rfl
    (minP_isLUB hV hb hbm hma le_rfl) hε

/-- **The min-p value is not attained.** For `T ≥ 1` each value of `T` adaptive min-p tokens is strictly below the displayed number. For
`0 < b ≤ m < a` this number is the least upper bound (`isLUB_adaptiveMinP`). -/
theorem adaptiveMinP_lt (hV : 2 ≤ Fintype.card ι) (hb : 0 ≤ b) (hbm : b ≤ m) {T : ℕ} (hT : 1 ≤ T)
    (hε : T * boxEps (Fintype.card ι) a b ≤ ε) {x : ℝ}
    (hx : x ∈ adaptiveValues (truncPairs (fun s : ι → ℝ => minPSet s m) a b) T ε) :
    x < 1 - (1 - minPDelta (Fintype.card ι) m b) ^ T := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨P, Q, hPQ, S, rfl⟩ := hx
  have hlaw := isFinLaw_truncPairs (a := a) (b := b) fun s : ι → ℝ => minPSet_nonempty s (hb.trans hbm)
  have hlt : ∀ (l : List ι) (A : Finset ι), ∑ i ∈ A, P l i - Real.exp (boxEps (Fintype.card ι) a b) * ∑ i ∈ A, Q l i <
      minPDelta (Fintype.card ι) m b := fun l A => by
    obtain ⟨s, s', hs, he⟩ := hPQ l
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1, h2]
    exact minP_lt hV hb hbm le_rfl ⟨s, s', hs, A, rfl⟩
  exact transcript_value_lt hT (minPDelta_lt_one hV m b) (fun l _ => (hlaw _ (hPQ l)).1) (fun l _ => (hlaw _ (hPQ l)).2)
    (fun l _ A => (hlt l A).le) (hlt []) hε S

/-- For `T ≥ 1` the displayed number is not a largest value (`IsGreatest` fails). For `0 < b ≤ m < a` it is the least upper bound, so
there is no largest value. -/
theorem not_isGreatest_adaptiveMinP (hV : 2 ≤ Fintype.card ι) (hb : 0 ≤ b) (hbm : b ≤ m) {T : ℕ} (hT : 1 ≤ T)
    (hε : T * boxEps (Fintype.card ι) a b ≤ ε) :
    ¬ IsGreatest (adaptiveValues (truncPairs (fun s : ι → ℝ => minPSet s m) a b) T ε)
      (1 - (1 - minPDelta (Fintype.card ι) m b) ^ T) :=
  fun h => (adaptiveMinP_lt hV hb hbm hT hε h.1).false

/-- **The min-p lower bound for every real `ε`.** Some value is above each number below `1 - (1 - minPDelta V m b)^T`. -/
theorem exists_adaptiveMinP_gt (hV : 2 ≤ Fintype.card ι) (hb : 0 < b) (hbm : b ≤ m) (hma : m < a) (T : ℕ) (ε : ℝ) {y : ℝ}
    (hy : y < 1 - (1 - minPDelta (Fintype.card ι) m b) ^ T) :
    ∃ x ∈ adaptiveValues (truncPairs (fun s : ι → ℝ => minPSet s m) a b) T ε, y < x := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hN : ∀ s : ι → ℝ, (minPSet s m).Nonempty := fun s => minPSet_nonempty s (hb.le.trans hbm)
  refine exists_adaptiveValues_gt (isFinLaw_truncPairs hN) (fun x hx => ?_) ε hy
  obtain ⟨_, ⟨s, s', hs, rfl⟩, hxy, -⟩ :=
    ((truncValues_isLUB_iff hN le_rfl _).1 (minP_isLUB hV hb hbm hma le_rfl)).exists_between hx
  exact ⟨_, ⟨s, s', hs, rfl⟩, minPSet s m \ minPSet s' m, hxy, sum_lost_eq_zero _ _ _⟩

end MinP

/-! ### Numbers -/

section Numbers

variable {b : ℝ}

/-- **The floor for `π = 19/20`.** The one-token floor `(1 - π) / π` (the limit of the plateau for `b → 0`) is `1/19`. For `100`
tokens the value `1 - (1 - 1/19)^100` is above `99/100`. For `13` tokens the value is above `1/2`, and for `12` tokens it is below
`1/2`. These numbers are for the worst case over score vectors, which can be chosen again for each token. They are not a statement
about typical text. -/
theorem nucleus_floor_tokens :
    (1 - 19 / 20 : ℝ) / (19 / 20) = 1 / 19 ∧ (99 / 100 : ℝ) < 1 - (1 - 1 / 19) ^ 100 ∧
      (1 / 2 : ℝ) < 1 - (1 - 1 / 19) ^ 13 ∧ 1 - (1 - 1 / 19 : ℝ) ^ 12 < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The value for `T ≥ 1` tokens is larger than the value of the floor `(1 - π) / π`. -/
theorem floor_tokens_lt {π : ℝ} (hb : 0 < b) (hπ : nucleusThreshold b < π) (hπ1 : π < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - (1 - (1 - π) / π) ^ T < 1 - (1 - nucleusPlateau b π) ^ T := by
  have h1 := floor_lt_nucleusPlateau hb ((nucleusThreshold_pos b).trans hπ) hπ1
  have h2 := nucleusPlateau_lt_one hb hπ hπ1
  exact sub_lt_sub_left (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)) 1

/-- **`100` and `13` nucleus tokens at `π = 19/20`.** For each `b > 0` below the failure threshold (however small) there are a finite
vocabulary and a box in which, for every real `ε`, some value of `100` adaptive tokens is above `99/100` and some value of `13`
adaptive tokens is above `1/2`. This is a worst case over score vectors. It is not a statement about typical text. -/
theorem exists_adaptiveNucleus_nineteen_twentieths (hb : 0 < b) (hπ : nucleusThreshold b < 19 / 20) :
    ∃ (n : ℕ) (a₀ : ℝ), ∀ a ≥ a₀, ∀ ε : ℝ,
      (∃ x ∈ adaptiveValues (nucleusPairs (Fin n ⊕ Unit ⊕ Fin n) a b (19 / 20)) 100 ε, 99 / 100 < x) ∧
        ∃ x ∈ adaptiveValues (nucleusPairs (Fin n ⊕ Unit ⊕ Fin n) a b (19 / 20)) 13 ε, 1 / 2 < x := by
  obtain ⟨n, a₀, h⟩ := exists_adaptiveNucleus_ge hb hπ (by norm_num)
  obtain ⟨h0, h1, h2, -⟩ := nucleus_floor_tokens
  refine ⟨n, a₀, fun a ha ε => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hle⟩ := h a ha 100 ε
    have := floor_tokens_lt hb hπ (by norm_num) (T := 100) (by norm_num)
    rw [h0] at this
    exact ⟨x, hx, (h1.trans this).trans_le hle⟩
  · obtain ⟨x, hx, hle⟩ := h a ha 13 ε
    have := floor_tokens_lt hb hπ (by norm_num) (T := 13) (by norm_num)
    rw [h0] at this
    exact ⟨x, hx, (h2.trans this).trans_le hle⟩

/-- **`100` tokens with `50257` candidates and `π = 0.95`.** For every `a > 0` and `b > 0` there are two neighbouring score vectors and an
event of transcripts with a value above `0.9955`, for all nuclei and every real `ε`. The scores have many exact ties; this is a worst
case, and it is not a statement about typical text. -/
theorem exists_adaptiveNucleus_50257 {a : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s s' : Fin 50257 → ℝ, BoxAdj a b s s' ∧ ∃ S : Finset (Fin 100 → Fin 50257), ∀ N N' : List (Fin 50257) → Finset (Fin 50257),
      (∀ h, IsNucleus (softmax s) 0.95 (N h)) → (∀ h, IsNucleus (softmax s') 0.95 (N' h)) → ∀ ε : ℝ,
        0.9955 < ∑ y ∈ S, transcriptLaw (fun h => truncLaw (softmax s) (N h)) 100 y -
          Real.exp ε * ∑ y ∈ S, transcriptLaw (fun h => truncLaw (softmax s') (N' h)) 100 y := by
  obtain ⟨s, s', hadj, S, hS⟩ := exists_adaptiveNucleus_of_card (ι := Fin 50257) (π := 0.95) (k := 47745) ha hb
    (by norm_num) (by rw [Fintype.card_fin]; norm_num) (by rw [Fintype.card_fin]; norm_num)
    (by rw [Fintype.card_fin]; norm_num) (by rw [Fintype.card_fin]; norm_num) 100
  refine ⟨s, s', hadj, S, fun N N' hN hN' ε => lt_of_lt_of_le ?_ (hS N N' hN hN' ε)⟩
  rw [Fintype.card_fin]
  norm_num

end Numbers

end DPLean
