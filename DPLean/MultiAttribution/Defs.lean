import DPLean.OneDirection.RandomShift

/-!
# Subsampling with minimum separation when a record belongs to several users

Dong and Ganesh, *Privacy Amplification for BandMF via b-Min-Sep Subsampling* (arXiv 2602.09338 v2), Section 6. Each example has a
finite set of users. Two examples are neighbours if they share a user. In each step each example is sampled with probability `p`.
A sampled example is removed if a neighbour took part in one of the last `b - 1` steps (their Algorithm 4,
"participation-based blocking").

* `participationBatches`: the batches of Algorithm 4;
* `algFourLaw`: the law of the output of the matrix mechanism `C` with these batches, for fixed gradients;
* `singleUserLaw`: the law in their Theorem 6.1, where user `u` is alone with `k` examples;
* `SingleUserBoundValid`: their Conjecture 6.2, for fixed parameters and fixed scalar gradients.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The examples that share a user with `e`. -/
def neighbours {U : Type*} [DecidableEq U] (attr : E → Finset U) (e : E) : Finset E :=
  univ.filter fun e' => (attr e' ∩ attr e).Nonempty

/-- **Algorithm 4.** `S i` is the set of the sampled examples in step `i`. The batch in step `i` is `S i` without the neighbours of the
examples that took part in the steps `j < i` with `i < j + b`. -/
def participationBatches (nbr : E → Finset E) (b : ℕ) (S : ℕ → Finset E) (i : ℕ) : Finset E :=
  S i \ (range i).attach.biUnion fun j =>
    if i < j.1 + b then (participationBatches nbr b S j.1).biUnion nbr else ∅
termination_by i
decreasing_by exact mem_range.1 j.2

/-- The recursion without `attach`. -/
theorem participationBatches_eq (nbr : E → Finset E) (b : ℕ) (S : ℕ → Finset E) (i : ℕ) :
    participationBatches nbr b S i = S i \ (range i).biUnion fun j =>
      if i < j + b then (participationBatches nbr b S j).biUnion nbr else ∅ := by
  rw [participationBatches]
  congr 1
  ext e
  simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, exists_prop]

/-- The counts of a user who is alone: `c i` if there was no participation in the last `b - 1` steps, otherwise `0`. -/
def separatedCounts (b : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if ∃ j : {j // j ∈ range i}, i < j.1 + b ∧ 0 < separatedCounts b c j.1 then 0 else c i
termination_by i
decreasing_by all_goals exact mem_range.1 (Subtype.prop _)

theorem separatedCounts_eq (b : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    separatedCounts b c i = if ∃ j < i, i < j + b ∧ 0 < separatedCounts b c j then 0 else c i := by
  rw [separatedCounts]
  simp only [Subtype.exists, mem_range, exists_prop]

/-- A finite sequence as an infinite one. -/
def extendSeq {n : ℕ} {X : Type*} (d : X) (S : Fin n → X) (i : ℕ) : X := if h : i < n then S ⟨i, h⟩ else d

/-- The law of the output of Algorithm 4 with the matrix `C`, the noise `σ` and the gradients `g`. The batch sum of step `i` is
the sum of the gradients of the batch. This is a probability law for `0 ≤ p ≤ 1`. -/
noncomputable def algFourLaw {n : ℕ} (nbr : E → Finset E) (b : ℕ) (p : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ≥0)
    (g : E → ℝ) : Measure (Fin n → ℝ) :=
  ∑ S : Fin n → Finset E, ENNReal.ofReal (∏ i, (p ^ #(S i) * (1 - p) ^ #(S i)ᶜ)) •
    Measure.pi fun t => gaussianReal (∑ i, C t i * ∑ e ∈ participationBatches nbr b (extendSeq ∅ S) i, g e) (σ ^ 2)

/-- The law in Theorem 6.1: the counts are binomial with the parameters `k` and `p`, with the separation rule. This is a
probability law for `0 ≤ p ≤ 1`. -/
noncomputable def singleUserLaw {n : ℕ} (b k : ℕ) (p : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ≥0) :
    Measure (Fin n → ℝ) :=
  ∑ c : Fin n → Fin (k + 1),
    ENNReal.ofReal (∏ i, (k.choose (c i) * p ^ (c i : ℕ) * (1 - p) ^ (k - (c i : ℕ)))) •
      Measure.pi fun t => gaussianReal (∑ i, C t i * separatedCounts b (extendSeq 0 fun i => (c i : ℕ)) i) (σ ^ 2)

/-- `(ε, δ)`-indistinguishability in both directions. -/
def TwoSided {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (δ : ℝ≥0∞) (P Q : Measure Ω) : Prop :=
  hockeyStick ε P Q ≤ δ ∧ hockeyStick ε Q P ≤ δ

/-- **Conjecture 6.2**, for the parameters `n`, `b`, `p`, `σ`, `C` and for fixed real gradients of absolute value at most `1`. The
conjecture is about `0 ≤ p ≤ 1`, a separation `b ≥ 1` and a banded strategy `C` that the paper permits. The definition does not
check this.

Each user has at most `K` examples. The user `u` has at most `k` examples, and the single-user law uses exactly `k`. The case
`K = k` is one common bound for all users. Conjecture: each `(ε, δ)` guarantee of the single-user pair is a guarantee of Algorithm
4 for the change of all examples of `u` to the gradient `0`. -/
def SingleUserBoundValid (n b K k : ℕ) (p : ℝ) (σ : ℝ≥0) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (E U : Type) [Fintype E] [DecidableEq E] [DecidableEq U] (attr : E → Finset U) (u : U),
    (∀ v, #(univ.filter fun e => v ∈ attr e) ≤ K) → #(univ.filter fun e => u ∈ attr e) ≤ k →
    ∀ g : E → ℝ, (∀ e, |g e| ≤ 1) → ∀ (ε : ℝ) (δ : ℝ≥0∞), 0 ≤ ε →
      TwoSided ε δ (singleUserLaw b k p C σ) (noisePi fun _ => σ) →
      TwoSided ε δ (algFourLaw (neighbours attr) b p C σ g)
        (algFourLaw (neighbours attr) b p C σ fun e => if u ∈ attr e then 0 else g e)

end DPLean
