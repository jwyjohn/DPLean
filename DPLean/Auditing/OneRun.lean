import Mathlib

/-!
# The exact bound for privacy auditing with one training run

Steinke, Nasr and Jagielski, *Privacy Auditing with One (1) Training Run*, NeurIPS 2023 (arXiv 2305.08846), Corollary 5.4, study
binary secrets and an auditor that guesses or abstains. This file is about the same experiment with `K ≥ 2` values for each
secret.

There are `m` canaries. Each canary has a secret with `K` possible values, uniform and independent. The mechanism is `(ε, δ)`-DP
for the replacement of one secret. The auditor sees the output and guesses at most `r` secrets. Let `W` be the number of correct
guesses. The numbers `ε, δ ≥ 0` and `1 ≤ v ≤ r ≤ m` are fixed before the audit.

With `p = e^ε / (e^ε + K - 1)`, `B = P[Bin(r, p) ≥ v]` and `b = P[Bin(r, p) = v]`, this file proves

`sup P[W ≥ v] = min {1, B + (m δ / v) · B (1 - B) / b}`.

The supremum is over all mechanisms and auditors, for one fixed threshold `v` (`oneRun_audit_upper`, `oneRun_audit_attained`). The
upper bound uses the solution of the Stein equation of the binomial law. The worst mechanism depends on `v`. It guesses a uniform
set of `r` secrets with randomized response. With the probability `min {1, m δ B / (v b)}` this law is conditioned on the event
that at least `v` guesses are correct.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The success probability of `K`-ary randomized response. -/
noncomputable def guessProb (ε : ℝ) (K : ℕ) : ℝ := Real.exp ε / (Real.exp ε + K - 1)

/-- `P[Bin(r, p) = j]`. -/
noncomputable def binPoint (r : ℕ) (p : ℝ) (j : ℕ) : ℝ := r.choose j * p ^ j * (1 - p) ^ (r - j)

/-- `P[Bin(r, p) ≥ v]`. -/
noncomputable def binTail (r : ℕ) (p : ℝ) (v : ℕ) : ℝ := ∑ j ∈ Icc v r, binPoint r p j

/-- The number of correct guesses. The value `none` means that the auditor makes no guess. -/
def correctGuesses (u : ι → κ) (g : ι → Option κ) : ℕ := #(univ.filter fun i => g i = some (u i))

/-- The number of guesses. -/
def guessCount (g : ι → Option κ) : ℕ := #(univ.filter fun i => (g i).isSome)

/-- `(ε, δ)`-DP for the replacement of one secret, for probability laws `M u`. The definition is only the inequality for the
events. It does not check that `M u` is a probability law. -/
def SecretDP {Ω : Type*} [MeasurableSpace Ω] (ε δ : ℝ) (M : (ι → κ) → Measure Ω) : Prop :=
  ∀ u i a S, MeasurableSet S → (M u).real S ≤ Real.exp ε * (M (Function.update u i a)).real S + δ

/-- The probability of at least `v` correct guesses, for uniform independent secrets. The laws `M u` must be probability laws, `κ`
must be nonempty, and the guess vector `G` must be measurable. -/
noncomputable def auditPower {Ω : Type*} [MeasurableSpace Ω] (M : (ι → κ) → Measure Ω) (G : Ω → ι → Option κ) (v : ℕ) : ℝ :=
  (∑ u : ι → κ, (M u).real {ω | v ≤ correctGuesses u (G ω)}) / Fintype.card (ι → κ)

/-- The exact value before the cap at `1`, for `1 ≤ v ≤ r ≤ m`, `K ≥ 2` and `ε, δ ≥ 0`. The formula has no meaning for `v = 0`. -/
noncomputable def auditBound (m r K v : ℕ) (ε δ : ℝ) : ℝ :=
  binTail r (guessProb ε K) v + m * δ / v * (binTail r (guessProb ε K) v * (1 - binTail r (guessProb ε K) v) /
    binPoint r (guessProb ε K) v)

/-! ### The binomial law and its Stein equation -/

private lemma rrProb_pos {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) : 0 < guessProb ε K := by
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have := Real.exp_pos ε
  unfold guessProb
  apply div_pos <;> linarith

private lemma rrProb_lt_one {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) : guessProb ε K < 1 := by
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have := Real.exp_pos ε
  unfold guessProb
  rw [div_lt_one] <;> linarith

/-- The likelihood ratio of randomized response: `e^ε / (K - 1) = p / (1 - p)`. -/
private lemma rrProb_ratio {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) :
    Real.exp ε * ((1 - guessProb ε K) / (K - 1)) = guessProb ε K := by
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have := Real.exp_pos ε
  unfold guessProb
  have h1 : Real.exp ε + K - 1 ≠ 0 := by linarith
  have h2 : (K : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma binPoint_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r j : ℕ) :
    0 ≤ binPoint r p j := by
  have : 0 < 1 - p := by linarith
  unfold binPoint; positivity

private lemma binPoint_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r j : ℕ} (hj : j ≤ r) :
    0 < binPoint r p j := by
  have : 0 < 1 - p := by linarith
  have := Nat.choose_pos hj
  unfold binPoint; positivity

/-- `(j + 1) b_{j+1} = (r - j) (p / (1 - p)) b_j`. -/
private lemma binPoint_succ {p : ℝ} (hp1 : p < 1) {r j : ℕ} (hj : j ≤ r) :
    ((j : ℝ) + 1) * binPoint r p (j + 1) = (r - j) * (p / (1 - p)) * binPoint r p j := by
  have h1 : (1 - p) ≠ 0 := by linarith
  rcases hj.eq_or_lt with rfl | hlt
  · simp [binPoint]
  · have hc : ((r.choose (j + 1) : ℕ) : ℝ) * (j + 1) = r.choose j * (r - j) := by
      have := Nat.choose_succ_right_eq r j
      rw [← Nat.cast_sub hj]
      exact_mod_cast this
    unfold binPoint
    obtain ⟨d, rfl⟩ : ∃ d, r = j + 1 + d := ⟨r - (j + 1), by omega⟩
    rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega]
    rw [pow_succ, pow_succ]
    field_simp
    linear_combination p ^ (j + 1) * hc

private lemma binPoint_sum (r : ℕ) (p : ℝ) : ∑ j ∈ range (r + 1), binPoint r p j = 1 := by
  have := add_pow p (1 - p) r
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  unfold binPoint; ring

private lemma binTail_split (r : ℕ) (p : ℝ) {v : ℕ} (hv : v ≤ r + 1) :
    ∑ j ∈ range v, binPoint r p j + binTail r p v = 1 := by
  rw [← binPoint_sum r p, ← sum_range_add_sum_Ico _ hv]
  rfl

private lemma binTail_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (r v : ℕ) :
    0 ≤ binTail r p v := sum_nonneg fun _ _ => binPoint_nonneg hp hp1 _ _

private lemma binTail_le_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r v : ℕ} (hv : v ≤ r + 1) :
    binTail r p v ≤ 1 := by
  have h := binTail_split r p hv
  have : 0 ≤ ∑ j ∈ range v, binPoint r p j := sum_nonneg fun _ _ => binPoint_nonneg hp hp1 _ _
  linarith

private lemma binTail_succ (r : ℕ) (p : ℝ) {j : ℕ} (hj : j ≤ r) :
    binTail r p j = binPoint r p j + binTail r p (j + 1) := by
  have h1 := binTail_split r p (v := j) (by omega)
  have h2 := binTail_split r p (v := j + 1) (by omega)
  rw [sum_range_succ] at h2
  linarith

private lemma binTail_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r v : ℕ} (hv : v ≤ r) :
    0 < binTail r p v := by
  rw [binTail_succ r p hv]
  have := binPoint_pos hp hp1 hv
  have := binTail_nonneg hp hp1 r (v + 1)
  linarith

/-- The lower part of the Stein solution increases. -/
private lemma stein_lower_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r j : ℕ} (hj : 1 ≤ j)
    (hjr : j + 1 ≤ r) :
    (∑ i ∈ range j, binPoint r p i) / (j * binPoint r p j) ≤
      (∑ i ∈ range (j + 1), binPoint r p i) / ((j + 1 : ℕ) * binPoint r p (j + 1)) := by
  have hq : 0 < p / (1 - p) := div_pos hp (by linarith)
  have hb := binPoint_pos hp hp1 (show j ≤ r by omega)
  have hb' := binPoint_pos hp hp1 hjr
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hrj : (0 : ℝ) < r - j := by
    have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hjr
    linarith
  push_cast
  rw [binPoint_succ hp1 (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (∑ i ∈ range j, binPoint r p i) * ((r - j) * (p / (1 - p))) ≤
      (∑ i ∈ range (j + 1), binPoint r p i) * j := by
    rw [sum_range_succ', add_mul, sum_mul, sum_mul]
    have h0 : 0 ≤ binPoint r p 0 * j := mul_nonneg (binPoint_nonneg hp hp1 _ _) hj0.le
    refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) h0
    have hij : i < j := mem_range.1 hi
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hs := binPoint_succ (p := p) hp1 (show i ≤ r by omega)
    have h1 := binPoint_nonneg hp hp1 r i
    have h2 := binPoint_nonneg hp hp1 r (i + 1)
    calc binPoint r p i * ((r - j) * (p / (1 - p)))
        ≤ binPoint r p i * ((r - i) * (p / (1 - p))) := by gcongr
      _ = (i + 1) * binPoint r p (i + 1) := by rw [hs]; ring
      _ ≤ j * binPoint r p (i + 1) := by gcongr
      _ = _ := by ring
  calc _ = ((∑ i ∈ range j, binPoint r p i) * ((r - j) * (p / (1 - p)))) * binPoint r p j := by ring
    _ ≤ ((∑ i ∈ range (j + 1), binPoint r p i) * j) * binPoint r p j := by gcongr
    _ = _ := by ring

/-- The upper part of the Stein solution decreases. -/
private lemma stein_upper_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r j : ℕ} (hj : 1 ≤ j)
    (hjr : j + 1 ≤ r) :
    binTail r p (j + 1) / ((j + 1 : ℕ) * binPoint r p (j + 1)) ≤
      binTail r p j / (j * binPoint r p j) := by
  have hq : 0 < p / (1 - p) := div_pos hp (by linarith)
  have hb := binPoint_pos hp hp1 (show j ≤ r by omega)
  have hb' := binPoint_pos hp hp1 hjr
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hrj : (0 : ℝ) < r - j := by
    have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hjr
    linarith
  push_cast
  rw [binPoint_succ hp1 (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
  have hshift : binTail r p (j + 1) = ∑ i ∈ Icc j r, binPoint r p (i + 1) := by
    have h1 : ∑ i ∈ Ico j (r + 1), binPoint r p (i + 1) =
        ∑ i ∈ Ico (j + 1) (r + 1 + 1), binPoint r p i :=
      sum_Ico_add' (fun i => binPoint r p i) j (r + 1) 1
    have h2 : binPoint r p (r + 1) = 0 := by simp [binPoint]
    rw [sum_Ico_succ_top (show j + 1 ≤ r + 1 by omega), h2, add_zero] at h1
    exact h1.symm
  have key : binTail r p (j + 1) * j ≤ binTail r p j * ((r - j) * (p / (1 - p))) := by
    rw [hshift, binTail, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hji, hir⟩ := mem_Icc.1 hi
    have hij' : (j : ℝ) ≤ i := by exact_mod_cast hji
    have hs := binPoint_succ (p := p) hp1 hir
    have h1 := binPoint_nonneg hp hp1 r i
    have h2 := binPoint_nonneg hp hp1 r (i + 1)
    calc binPoint r p (i + 1) * j ≤ binPoint r p (i + 1) * (i + 1) := by gcongr; linarith
      _ = (r - i) * (p / (1 - p)) * binPoint r p i := by rw [← hs]; ring
      _ ≤ (r - j) * (p / (1 - p)) * binPoint r p i := by gcongr
      _ = _ := by ring
  calc _ = (binTail r p (j + 1) * j) * binPoint r p j := by ring
    _ ≤ (binTail r p j * ((r - j) * (p / (1 - p)))) * binPoint r p j := by gcongr
    _ = _ := by ring

/-- **The solution of the Stein equation of the binomial law** for the event `{j ≥ v}`, with its exact maximum. -/
private lemma stein_solution {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {r v : ℕ} (hv : 1 ≤ v) (hvr : v ≤ r) :
    ∃ h : ℕ → ℝ, (∀ j, 0 ≤ h j) ∧
      (∀ j, h j ≤ binTail r p v * (1 - binTail r p v) / (v * binPoint r p v)) ∧
      ∀ j ≤ r, j * h j - p / (1 - p) * (r - j) * h (j + 1) =
        (if v ≤ j then 1 else 0) - binTail r p v := by
  set B := binTail r p v with hB
  have hB0 : 0 ≤ B := binTail_nonneg hp hp1 r v
  have hB1 : 0 ≤ 1 - B := sub_nonneg.2 (binTail_le_one hp hp1 (by omega))
  have hLv : ∑ i ∈ range v, binPoint r p i = 1 - B := by
    have := binTail_split r p (v := v) (by omega)
    linarith
  have hbv := binPoint_pos hp hp1 hvr
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hmax0 : 0 ≤ B * (1 - B) / (v * binPoint r p v) := by positivity
  let L : ℕ → ℝ := fun j => (∑ i ∈ range j, binPoint r p i) / (j * binPoint r p j)
  let U : ℕ → ℝ := fun j => binTail r p j / (j * binPoint r p j)
  have hL : ∀ j, 1 ≤ j → ∀ n, j ≤ n → n ≤ r → L j ≤ L n := by
    intro j hj n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hn ih =>
      intro hnr
      exact (ih (by omega)).trans (stein_lower_step hp hp1 (by omega) hnr)
  have hU : ∀ n, v ≤ n → n ≤ r → U n ≤ U v := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ n hn ih =>
      intro hnr
      exact (stein_upper_step hp hp1 (by omega) hnr).trans (ih (by omega))
  have hL0 : ∀ j, 0 ≤ L j := fun j =>
    div_nonneg (sum_nonneg fun _ _ => binPoint_nonneg hp hp1 _ _)
      (mul_nonneg (Nat.cast_nonneg _) (binPoint_nonneg hp hp1 _ _))
  have hU0 : ∀ j, 0 ≤ U j := fun j =>
    div_nonneg (binTail_nonneg hp hp1 _ _)
      (mul_nonneg (Nat.cast_nonneg _) (binPoint_nonneg hp hp1 _ _))
  refine ⟨fun j => if j ≤ v then B * L j else (1 - B) * U j, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact mul_nonneg hB0 (hL0 j)
    · exact mul_nonneg hB1 (hU0 j)
  · intro j
    dsimp only
    split_ifs with hjv
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa [L] using hmax0
      · calc B * L j ≤ B * L v := mul_le_mul_of_nonneg_left (hL j hj v hjv hvr) hB0
          _ = _ := by simp only [L]; rw [hLv]; ring
    · rcases le_or_gt j r with hjr | hjr
      · calc (1 - B) * U j ≤ (1 - B) * U v :=
              mul_le_mul_of_nonneg_left (hU j (by omega) hjr) hB1
          _ = _ := by simp only [U]; rw [← hB]; ring
      · have : binPoint r p j = 0 := by simp [binPoint, Nat.choose_eq_zero_of_lt hjr]
        simpa [U, this] using hmax0
  · intro j hjr
    dsimp only
    have hbj := binPoint_pos hp hp1 hjr
    -- the value `(r - j) q · x / ((j + 1) b_{j+1}) = x / b_j`
    have hnext : j < r → ∀ x : ℝ, p / (1 - p) * (r - j) *
        (x / ((j + 1 : ℕ) * binPoint r p (j + 1))) = x / binPoint r p j := by
      intro hlt x
      have hrj : (0 : ℝ) < r - j := by
        have : (j : ℝ) < r := by exact_mod_cast hlt
        linarith
      have hq : 0 < p / (1 - p) := div_pos hp (by linarith)
      push_cast
      rw [binPoint_succ hp1 hjr, mul_div_assoc']
      rw [div_eq_div_iff (by positivity) hbj.ne']
      ring
    rcases lt_or_ge j v with hjv | hjv
    · rw [ite_eq_left hjv.le, ite_eq_left (show j + 1 ≤ v by omega), ite_eq_right (by omega)]
      have h2 := hnext (by omega) (∑ i ∈ range (j + 1), binPoint r p i)
      have h1 : (j : ℝ) * L j = (∑ i ∈ range j, binPoint r p i) / binPoint r p j := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · have : (0 : ℝ) < j := by exact_mod_cast hj
          simp only [L]; field_simp
      calc _ = B * ((j : ℝ) * L j) - B * (p / (1 - p) * (r - j) * L (j + 1)) := by ring
        _ = _ := by
          simp only [L] at h1 ⊢
          rw [h1, h2, sum_range_succ]
          field_simp
          ring
    · have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have h1 : (j : ℝ) * (if j ≤ v then B * L j else (1 - B) * U j) =
          (1 - B) * (binTail r p j / binPoint r p j) := by
        split_ifs with h
        · obtain rfl : j = v := by omega
          simp only [L]; rw [hLv, ← hB]; field_simp
        · simp only [U]; field_simp
      rw [h1, ite_eq_right (show ¬ j + 1 ≤ v by omega), ite_eq_left hjv]
      rcases hjr.eq_or_lt with rfl | hlt
      · have : binTail j p j = binPoint j p j := by simp [binTail]
        rw [this, div_self hbj.ne']; ring
      · have h2 := hnext hlt (binTail r p (j + 1))
        calc _ = (1 - B) * (binTail r p j / binPoint r p j) -
              (1 - B) * (p / (1 - p) * (r - j) * U (j + 1)) := by ring
          _ = _ := by
            simp only [U]
            rw [h2, binTail_succ r p hjr]
            field_simp
            ring

/-! ### The upper bound -/

omit [DecidableEq ι] [Fintype κ] in
private lemma correctGuesses_le (u : ι → κ) (g : ι → Option κ) :
    correctGuesses u g ≤ guessCount g :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simp [hi]

omit [Fintype κ] in
/-- Abstentions can be replaced by guesses until there are exactly `r` guesses. -/
private lemma exists_extension [Nonempty κ] {r : ℕ} (hrm : r ≤ Fintype.card ι) (g : ι → Option κ)
    (hg : guessCount g ≤ r) :
    ∃ g' : ι → Option κ, guessCount g' = r ∧ ∀ u, correctGuesses u g ≤ correctGuesses u g' := by
  classical
  obtain ⟨T, hT, -, hTr⟩ := exists_subsuperset_card_eq
    (subset_univ (univ.filter fun i => (g i).isSome)) hg (by simpa using hrm)
  refine ⟨fun i => if (g i).isSome then g i else if i ∈ T then some (Classical.arbitrary κ) else none,
    ?_, fun u => card_le_card fun i hi => ?_⟩
  · rw [← hTr, guessCount]
    congr 1
    ext i
    have := @hT i
    simp only [mem_filter, mem_univ, true_and] at this ⊢
    by_cases h : (g i).isSome
    · simp [h, this h]
    · by_cases h' : i ∈ T <;> simp [h, h']
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    simp [hi]

/-- `(ε, δ)`-DP for a function with values in `[0, H]`, on a finite type. -/
private lemma dp_function {α : Type*} [Fintype α] {P Q : α → ℝ} {E δ H : ℝ} (hH : 0 ≤ H)
    (h : ∀ T : Finset α, ∑ g ∈ T, P g ≤ E * ∑ g ∈ T, Q g + δ)
    (φ : α → ℝ) (h0 : ∀ g, 0 ≤ φ g) (h1 : ∀ g, φ g ≤ H) :
    ∑ g, P g * φ g ≤ E * ∑ g, Q g * φ g + δ * H := by
  classical
  have key : ∑ g, (P g - E * Q g) * φ g ≤ H * δ := by
    calc ∑ g, (P g - E * Q g) * φ g
        ≤ ∑ g, if 0 < P g - E * Q g then H * (P g - E * Q g) else 0 := by
          refine sum_le_sum fun g _ => ?_
          split_ifs with hg
          · nlinarith [h1 g]
          · nlinarith [h0 g]
      _ = H * ∑ g ∈ univ.filter (fun g => 0 < P g - E * Q g), (P g - E * Q g) := by
          rw [← sum_filter, mul_sum]
      _ ≤ H * δ := by
          refine mul_le_mul_of_nonneg_left ?_ hH
          have := h (univ.filter fun g => 0 < P g - E * Q g)
          rw [sum_sub_distrib, ← mul_sum]
          linarith
  have : ∑ g, (P g - E * Q g) * φ g = ∑ g, P g * φ g - E * ∑ g, Q g * φ g := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by ring
  linarith

/-- The number of correct guesses among the canaries different from `i`. -/
private def correctOthers (u : ι → κ) (i : ι) (g : ι → Option κ) : ℕ :=
  #((univ.erase i).filter fun j => g j = some (u j))

omit [Fintype κ] in
private lemma correctOthers_update (u : ι → κ) (i : ι) (a : κ) (g : ι → Option κ) :
    correctOthers (Function.update u i a) i g = correctOthers u i g := by
  unfold correctOthers
  congr 1
  refine filter_congr fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [Fintype κ] in
private lemma correctGuesses_eq (u : ι → κ) (i : ι) (g : ι → Option κ) :
    correctGuesses u g = correctOthers u i g + if g i = some (u i) then 1 else 0 := by
  unfold correctGuesses correctOthers
  rw [← insert_erase (mem_univ i), filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
    simp
  · simp

omit [DecidableEq κ] in
/-- Exchange of the secret `u i` and the value `a`. -/
private lemma sum_update_swap (i : ι) (F : (ι → κ) → κ → ℝ) :
    ∑ u : ι → κ, ∑ a, F (Function.update u i a) (u i) = ∑ u : ι → κ, ∑ a, F u a := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((ι → κ) × κ) → ((ι → κ) × κ) := fun x => (Function.update x.1 i x.2, x.1 i)
  have he : Function.Involutive e := fun x => by simp [e]
  exact Equiv.sum_comp he.toPerm fun x => F x.1 x.2

/-- **The main step.** The DP inequality for one secret, averaged over all secrets and summed over the canaries. -/
private lemma stein_step {E δ H : ℝ} (hκ : 2 ≤ Fintype.card κ) {r : ℕ}
    (w : (ι → κ) → (ι → Option κ) → ℝ)
    (hr : ∀ u g, w u g ≠ 0 → guessCount g = r)
    (hw : ∀ u i a (T : Finset (ι → Option κ)),
      ∑ g ∈ T, w u g ≤ E * ∑ g ∈ T, w (Function.update u i a) g + δ)
    (h : ℕ → ℝ) (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ H) :
    ∑ u, ∑ g, w u g * (correctGuesses u g * h (correctGuesses u g)) ≤
      E / (Fintype.card κ - 1) *
        ∑ u, ∑ g, w u g * ((r - correctGuesses u g) * h (correctGuesses u g + 1)) +
      Fintype.card ι * δ * H * Fintype.card (ι → κ) := by
  have hH : 0 ≤ H := (h0 0).trans (h1 0)
  have hK : (0 : ℝ) < Fintype.card κ - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  -- the test function
  let Φ : (ι → κ) → ι → κ → (ι → Option κ) → ℝ := fun u i a g =>
    if g i = some a then h (correctOthers u i g + 1) else 0
  have hΦ0 : ∀ u i a g, 0 ≤ Φ u i a g := fun u i a g => by
    simp only [Φ]; split_ifs; exacts [h0 _, le_rfl]
  have hΦ1 : ∀ u i a g, Φ u i a g ≤ H := fun u i a g => by
    simp only [Φ]; split_ifs; exacts [h1 _, hH]
  -- one canary
  have one : ∀ i, (Fintype.card κ - 1 : ℝ) * ∑ u, ∑ g, w u g * Φ u i (u i) g ≤
      E * ∑ u, ∑ g, w u g * (∑ a ∈ univ.erase (u i), Φ u i a g) +
        (Fintype.card κ - 1) * (δ * H * Fintype.card (ι → κ)) := by
    intro i
    have hcard : ∀ u : ι → κ, ((#(univ.erase (u i)) : ℕ) : ℝ) = Fintype.card κ - 1 := by
      intro u
      rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
    have hu : ∀ u : ι → κ, (Fintype.card κ - 1 : ℝ) * ∑ g, w u g * Φ u i (u i) g ≤
        ∑ a ∈ univ.erase (u i),
          (E * ∑ g, w (Function.update u i a) g * Φ u i (u i) g + δ * H) := by
      intro u
      rw [← hcard u, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun a _ =>
        dp_function hH (hw u i a) _ (hΦ0 u i (u i)) (hΦ1 u i (u i))
    have hswap : ∑ u : ι → κ, ∑ a ∈ univ.erase (u i),
          ∑ g, w (Function.update u i a) g * Φ u i (u i) g =
        ∑ u : ι → κ, ∑ a ∈ univ.erase (u i), ∑ g, w u g * Φ u i a g := by
      have := sum_update_swap i (κ := κ) (fun u a =>
        if a ≠ u i then ∑ g, w u g * Φ u i a g else 0)
      simp only [Function.update_self, ← sum_filter] at this
      have e1 : ∀ u : ι → κ, univ.filter (fun a => u i ≠ a) = univ.erase (u i) := fun u => by
        ext a; simp [eq_comm]
      have e2 : ∀ u : ι → κ, univ.filter (fun a => a ≠ u i) = univ.erase (u i) := fun u => by
        ext a; simp
      simp only [e1, e2] at this
      rw [← this]
      refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun g _ => ?_
      simp only [Φ, correctOthers_update]
    calc _ = ∑ u, (Fintype.card κ - 1 : ℝ) * ∑ g, w u g * Φ u i (u i) g := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun u _ => hu u
      _ = E * ∑ u : ι → κ, ∑ a ∈ univ.erase (u i),
            ∑ g, w (Function.update u i a) g * Φ u i (u i) g +
          (Fintype.card κ - 1) * (δ * H * Fintype.card (ι → κ)) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, card_univ]
        ring
      _ = _ := by
        rw [hswap]
        congr 2
        refine sum_congr rfl fun u _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun g _ => by rw [mul_sum]
  -- the sum over the canaries, left side
  have left : ∀ u g, ∑ i, Φ u i (u i) g = correctGuesses u g * h (correctGuesses u g) := by
    intro u g
    have : ∀ i, Φ u i (u i) g = if g i = some (u i) then h (correctGuesses u g) else 0 := by
      intro i
      simp only [Φ]
      split_ifs with hi
      · rw [correctGuesses_eq u i g]; simp [hi]
      · rfl
    simp only [this, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  -- the sum over the canaries, right side
  have right : ∀ u g, guessCount g = r → ∑ i, ∑ a ∈ univ.erase (u i), Φ u i a g =
      (r - correctGuesses u g) * h (correctGuesses u g + 1) := by
    intro u g hg
    have : ∀ i, ∑ a ∈ univ.erase (u i), Φ u i a g =
        ((if (g i).isSome then 1 else 0) - (if g i = some (u i) then 1 else 0)) *
          h (correctGuesses u g + 1) := by
      intro i
      simp only [Φ]
      rw [correctGuesses_eq u i g]
      rcases hgi : g i with _ | b
      · simp
      · by_cases hb : b = u i
        · subst hb
          rw [sum_eq_zero]
          · simp
          · intro a ha
            simp [(ne_of_mem_erase ha).symm]
        · rw [sum_eq_single_of_mem b (by simp [hb])]
          · simp [hb]
          · intro a _ hab
            simp [hab.symm]
    simp only [this, ← sum_mul, sum_sub_distrib, sum_boole]
    rw [← hg]
    rfl
  have total := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => one i
  have eL : ∑ i, (Fintype.card κ - 1 : ℝ) * ∑ u, ∑ g, w u g * Φ u i (u i) g =
      (Fintype.card κ - 1) *
        ∑ u, ∑ g, w u g * (correctGuesses u g * h (correctGuesses u g)) := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun g _ => by rw [← mul_sum, left]
  have eR : ∑ i, ∑ u, ∑ g, w u g * (∑ a ∈ univ.erase (u i), Φ u i a g) =
      ∑ u, ∑ g, w u g * ((r - correctGuesses u g) * h (correctGuesses u g + 1)) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_sum]
    by_cases hwg : w u g = 0
    · simp [hwg]
    · rw [right u g (hr u g hwg)]
  rw [eL, sum_add_distrib, ← mul_sum, eR, sum_const, card_univ, nsmul_eq_mul] at total
  refine le_of_mul_le_mul_left (total.trans_eq ?_) hK
  field_simp

/-- The upper bound for an auditor with exactly `r` guesses. -/
private lemma audit_upper_exact {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ} (hr : ∀ ω, guessCount (G ω) = r)
    (hv : 1 ≤ v) (hvr : v ≤ r) :
    auditPower M G v ≤ auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have hp := rrProb_pos hκ ε
  have hp1 := rrProb_lt_one hκ ε
  set p := guessProb ε (Fintype.card κ) with hpdef
  obtain ⟨h, h0, h1, hS⟩ := stein_solution hp hp1 hv hvr
  set H := binTail r p v * (1 - binTail r p v) / (v * binPoint r p v) with hHdef
  -- the law of the vector of guesses
  let w : (ι → κ) → (ι → Option κ) → ℝ := fun u g => (M u).real (G ⁻¹' {g})
  have hsum : ∀ u (T : Finset (ι → Option κ)), ∑ g ∈ T, w u g = (M u).real (G ⁻¹' T) := by
    intro u T
    exact sum_measureReal_preimage_singleton T fun g _ => hG g
  have hmeas : ∀ T : Finset (ι → Option κ), MeasurableSet (G ⁻¹' (T : Set (ι → Option κ))) := by
    intro T
    rw [← Set.biUnion_preimage_singleton]
    exact T.measurableSet_biUnion fun g _ => hG g
  have hone : ∀ u, ∑ g, w u g = 1 := by
    intro u
    rw [hsum]; simp
  have hwr : ∀ u g, w u g ≠ 0 → guessCount g = r := by
    intro u g hg
    by_contra hne
    apply hg
    have : G ⁻¹' {g} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hne (hr ω)
    simp [w, this]
  have step := stein_step hκ w hwr
    (fun u i a T => by rw [hsum, hsum]; exact hM u i a _ (hmeas T)) h h0 h1
  -- `e^ε / (K - 1) = p / (1 - p)`
  have hq : Real.exp ε / (Fintype.card κ - 1) = p / (1 - p) := by
    have h2 := rrProb_ratio hκ ε
    rw [← hpdef] at h2
    have h3 : (1 - p) ≠ 0 := by linarith
    rw [eq_div_iff h3]
    linear_combination h2
  rw [hq] at step
  -- the Stein equation
  have hstein : ∀ u, (M u).real {ω | v ≤ correctGuesses u (G ω)} - binTail r p v =
      ∑ g, w u g * (correctGuesses u g * h (correctGuesses u g)) -
        p / (1 - p) * ∑ g, w u g * ((r - correctGuesses u g) * h (correctGuesses u g + 1)) := by
    intro u
    have e1 : (M u).real {ω | v ≤ correctGuesses u (G ω)} =
        ∑ g, w u g * (if v ≤ correctGuesses u g then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      rw [hsum]
      congr 1
      ext ω; simp
    have e2 : binTail r p v = ∑ g, w u g * binTail r p v := by rw [← sum_mul, hone, one_mul]
    rw [e1]
    nth_rewrite 1 [e2]
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases hwg : w u g = 0
    · simp [hwg]
    · have := hS (correctGuesses u g) ((correctGuesses_le u g).trans_eq (hwr u g hwg))
      linear_combination (-w u g) * this
  have hN : (0 : ℝ) < Fintype.card (ι → κ) := by exact_mod_cast Fintype.card_pos
  have hfinal : ∑ u, (M u).real {ω | v ≤ correctGuesses u (G ω)} ≤
      (binTail r p v + Fintype.card ι * δ * H) * Fintype.card (ι → κ) := by
    have := sum_congr rfl fun u (_ : u ∈ (univ : Finset (ι → κ))) => hstein u
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  unfold auditPower
  rw [div_le_iff₀ hN]
  refine hfinal.trans_eq ?_
  congr 1
  unfold auditBound
  rw [← hpdef, hHdef]
  ring

/-- The upper bound for an auditor that never makes more than `r` guesses. -/
private theorem audit_upper_of_forall {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ} (hr : ∀ ω, guessCount (G ω) ≤ r)
    (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    auditPower M G v ≤ auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ := by
  classical
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  -- replace the abstentions by guesses
  choose! e he using fun g : ι → Option κ => exists_extension (κ := κ) hrm g
  have hG' : ∀ g, MeasurableSet ((e ∘ G) ⁻¹' {g}) := by
    intro g
    have : (e ∘ G) ⁻¹' {g} = ⋃ g' ∈ univ.filter (fun g' => e g' = g), G ⁻¹' {g'} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g' _ => hG g'
  refine le_trans ?_ (audit_upper_exact hκ M hM (e ∘ G) hG' (fun ω => (he _ (hr ω)).1) hv hvr)
  unfold auditPower
  gcongr with u _
  · exact measure_ne_top _ _
  · exact (he _ (hr _)).2 u

/-- **Upper bound.** The auditor can be any measurable function of the output. It makes at most `r` guesses, with probability one.
A randomized auditor is included, if its random numbers are independent of the mechanism: they can be a part of the output, and
the privacy guarantee does not change. This is not true for the private random numbers of the mechanism. -/
theorem oneRun_audit_upper {Ω : Type*} [MeasurableSpace Ω] {ε δ : ℝ} (hκ : 2 ≤ Fintype.card κ)
    (M : (ι → κ) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε δ M)
    (G : Ω → ι → Option κ) (hG : ∀ g, MeasurableSet (G ⁻¹' {g})) {r v : ℕ}
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    auditPower M G v ≤ auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ := by
  classical
  -- change the guesses on the null set where there are too many
  let e : (ι → Option κ) → ι → Option κ := fun g => if guessCount g ≤ r then g else fun _ => none
  have he : ∀ g, guessCount (e g) ≤ r := by
    intro g
    by_cases h : guessCount g ≤ r
    · simp only [e, h, ite_true]
    · simp only [e, h, ite_false]; simp [guessCount]
  have hG' : ∀ g, MeasurableSet ((e ∘ G) ⁻¹' {g}) := by
    intro g
    have : (e ∘ G) ⁻¹' {g} = ⋃ g' ∈ univ.filter (fun g' => e g' = g), G ⁻¹' {g'} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun g' _ => hG g'
  refine le_trans (le_of_eq ?_) (audit_upper_of_forall hκ M hM (e ∘ G) hG' (fun ω => he _) hrm hv hvr)
  unfold auditPower
  congr 1
  refine sum_congr rfl fun u _ => measureReal_congr ?_
  filter_upwards [hr u] with ω hω
  change (v ≤ correctGuesses u (G ω)) = (v ≤ correctGuesses u (e (G ω)))
  simp only [e, hω, ite_true]

/-! ### The worst mechanism -/

/-- The set of correct guesses. -/
private def correctSet (u : ι → κ) (g : ι → Option κ) : Finset ι :=
  univ.filter fun i => g i = some (u i)

/-- The set of wrong guesses. -/
private def wrongSet (u : ι → κ) (g : ι → Option κ) : Finset ι :=
  univ.filter fun i => (g i).isSome ∧ g i ≠ some (u i)

omit [DecidableEq ι] [Fintype κ] in
private lemma guessCount_split (u : ι → κ) (g : ι → Option κ) :
    guessCount g = correctGuesses u g + #(wrongSet u g) := by
  rw [guessCount, ← card_filter_add_card_filter_not (fun i => g i = some (u i)), filter_filter,
    filter_filter]
  congr 1
  refine congrArg card (filter_congr fun i _ => ?_)
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by simp [h], h⟩

private lemma card_guess_fiber (u : ι → κ) {S T : Finset ι} (hST : Disjoint S T) :
    #(univ.filter fun g : ι → Option κ => correctSet u g = S ∧ wrongSet u g = T) =
      (Fintype.card κ - 1) ^ #T := by
  have h : (univ.filter fun g : ι → Option κ => correctSet u g = S ∧ wrongSet u g = T) =
      Fintype.piFinset fun i => if i ∈ T then (univ.erase (u i)).map Function.Embedding.some
        else if i ∈ S then {some (u i)} else {none} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨rfl, rfl⟩ i
      rcases hg : g i with _ | b
      · simp [correctSet, wrongSet, hg]
      · by_cases hb : b = u i <;> simp [correctSet, wrongSet, hg, hb]
    · intro hg
      constructor
      · ext i
        have := hg i
        by_cases hT : i ∈ T
        · have hS : i ∉ S := fun hS => disjoint_left.1 hST hS hT
          simp only [hT, ite_true, mem_map, mem_erase, mem_univ, and_true] at this
          obtain ⟨b, hb, hb'⟩ := this
          simp [correctSet, ← hb', hb, hS]
        · by_cases hS : i ∈ S <;> simp [hT, hS] at this <;> simp [correctSet, this, hS]
      · ext i
        have := hg i
        by_cases hT : i ∈ T
        · simp only [hT, ite_true, mem_map, mem_erase, mem_univ, and_true] at this
          obtain ⟨b, hb, hb'⟩ := this
          simp [wrongSet, ← hb', hb, hT]
        · by_cases hS : i ∈ S <;> simp [hT, hS] at this <;> simp [wrongSet, this, hT]
  rw [h, Fintype.card_piFinset]
  have : ∀ i, #(if i ∈ T then (univ.erase (u i)).map Function.Embedding.some
        else if i ∈ S then {some (u i)} else {none}) = if i ∈ T then Fintype.card κ - 1 else 1 := by
    intro i
    split_ifs <;> simp [card_erase_of_mem, card_univ]
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The number of guess vectors with `r` guesses, `j` correct guesses, and a condition on the set of correct guesses. -/
private lemma card_guess_vectors (u : ι → κ) (P : Finset ι → Prop) [DecidablePred P] {r j : ℕ} (hj : j ≤ r) :
    #(univ.filter fun g : ι → Option κ =>
        guessCount g = r ∧ correctGuesses u g = j ∧ P (correctSet u g)) =
      #((powersetCard j (univ : Finset ι)).filter P) *
        ((Fintype.card ι - j).choose (r - j) * (Fintype.card κ - 1) ^ (r - j)) := by
  rw [card_eq_sum_card_fiberwise (f := correctSet u) (t := (powersetCard j univ).filter P)]
  · refine sum_const_nat fun S hS => ?_
    obtain ⟨hSj, hPS⟩ := mem_filter.1 hS
    have hSj := (mem_powersetCard.1 hSj).2
    rw [card_eq_sum_card_fiberwise (f := wrongSet u) (t := powersetCard (r - j) Sᶜ)]
    · have hc : #(powersetCard (r - j) Sᶜ) = (Fintype.card ι - j).choose (r - j) := by
        rw [card_powersetCard, card_compl, hSj]
      rw [← hc]
      refine sum_const_nat fun T hT => ?_
      obtain ⟨hTS, hTj⟩ := mem_powersetCard.1 hT
      have hST : Disjoint S T := by
        rw [disjoint_comm]; exact subset_compl_iff_disjoint_right.1 hTS
      rw [← hTj, ← card_guess_fiber u hST]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hcg : correctGuesses u g = j := by rw [← hSj, ← h1]; rfl
        refine ⟨⟨⟨?_, hcg, h1 ▸ hPS⟩, h1⟩, h2⟩
        rw [guessCount_split u g, hcg, h2, hTj]; omega
    · intro g hg
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
      obtain ⟨⟨h1, h2, -⟩, h3⟩ := hg
      rw [mem_coe, mem_powersetCard]
      constructor
      · intro i hi
        rw [mem_compl, ← h3]
        simp only [wrongSet, correctSet, mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.2
      · have := guessCount_split u g
        omega
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨⟨subset_univ _, hg.2.1⟩, hg.2.2⟩

/-- The number of sets of size `j` that contain `i`, times `m`. -/
private lemma card_mem_powersetCard (i : ι) {j : ℕ} (hj : 1 ≤ j) :
    Fintype.card ι * #((powersetCard j (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose j * j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hm : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have : #((powersetCard (k + 1) (univ : Finset ι)).filter fun S => i ∈ S) =
      #(powersetCard k ((univ : Finset ι).erase i)) := by
    refine card_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
      rw [mem_coe, mem_powersetCard]
      exact ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem hS.2]; omega⟩
    · intro T hT
      rw [mem_coe, mem_powersetCard] at hT
      have : i ∉ T := fun h => by simpa using hT.1 h
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
      exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem this, hT.2]⟩, mem_insert_self _ _⟩
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS
      exact insert_erase hS.2
    · intro T hT
      rw [mem_coe, mem_powersetCard] at hT
      have : i ∉ T := fun h => by simpa using hT.1 h
      exact erase_insert this
  rw [this, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, hm, Nat.add_sub_cancel]
  exact Nat.add_one_mul_choose_eq m k

/-- The probability of one vector with `r` guesses, `j` of them correct, under randomized response. -/
private noncomputable def rrWeight (r K : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  p ^ j * ((1 - p) / (K - 1)) ^ (r - j)

/-- The mass of the vectors with `j` correct guesses. -/
private lemma mass_correct (hκ : 2 ≤ Fintype.card κ) (u : ι → κ) (p : ℝ) {r j : ℕ} (hj : j ≤ r) :
    (#(univ.filter fun g : ι → Option κ => guessCount g = r ∧ correctGuesses u g = j) : ℝ) *
      rrWeight r (Fintype.card κ) p j = (Fintype.card ι).choose r * binPoint r p j := by
  have h := card_guess_vectors u (fun _ => True) hj
  simp only [and_true, filter_true, card_powersetCard, card_univ] at h
  have hK : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  have hc : ((Fintype.card ι).choose r : ℝ) * r.choose j =
      (Fintype.card ι).choose j * (Fintype.card ι - j).choose (r - j) := by
    exact_mod_cast Nat.choose_mul hj
  rw [h, rrWeight, binPoint]
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card κ by omega)]
  rw [div_pow]
  field_simp
  linear_combination (-p ^ j * (1 - p) ^ (r - j)) * hc

/-- The mass of the vectors with `j` correct guesses, for which the guess of canary `i` is correct. -/
private lemma mass_correct_mem (hκ : 2 ≤ Fintype.card κ) (u : ι → κ) (i : ι) (p : ℝ) {r j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ r) :
    Fintype.card ι * ((#(univ.filter fun g : ι → Option κ =>
        guessCount g = r ∧ correctGuesses u g = j ∧ g i = some (u i)) : ℝ) *
      rrWeight r (Fintype.card κ) p j) = (Fintype.card ι).choose r * (j * binPoint r p j) := by
  have h := card_guess_vectors u (fun S => i ∈ S) hj
  have h2 : (Fintype.card ι : ℝ) * #((powersetCard j (univ : Finset ι)).filter fun S => i ∈ S) =
      (Fintype.card ι).choose j * j := by exact_mod_cast card_mem_powersetCard i hj1
  simp only [correctSet, mem_filter, mem_univ, true_and] at h
  have hK : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  have hc : ((Fintype.card ι).choose r : ℝ) * r.choose j =
      (Fintype.card ι).choose j * (Fintype.card ι - j).choose (r - j) := by
    exact_mod_cast Nat.choose_mul hj
  rw [h, rrWeight, binPoint]
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card κ by omega)]
  rw [div_pow]
  field_simp
  linear_combination ((Fintype.card ι - j).choose (r - j) * p ^ j * (1 - p) ^ (r - j) : ℝ) * h2 -
    (j * p ^ j * (1 - p) ^ (r - j) : ℝ) * hc

/-- A sum over the vectors with `r` guesses is a binomial expectation. -/
private lemma sum_rrWeight (hκ : 2 ≤ Fintype.card κ) (u : ι → κ) (p : ℝ) (r : ℕ) (F : ℕ → ℝ) :
    ∑ g : ι → Option κ, (if guessCount g = r then
        rrWeight r (Fintype.card κ) p (correctGuesses u g) * F (correctGuesses u g) else 0) =
      (Fintype.card ι).choose r * ∑ j ∈ range (r + 1), binPoint r p j * F j := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := correctGuesses u) (t := range (r + 1))]
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
    rw [← mul_assoc, ← mass_correct hκ u p hj, filter_filter, mul_assoc, ← nsmul_eq_mul,
      ← sum_const]
    refine sum_congr rfl fun g hg => ?_
    rw [(mem_filter.1 hg).2.2]
  · intro g hg
    have := (mem_filter.1 hg).2
    have := correctGuesses_le u g
    rw [mem_range]; omega

/-- **The worst mechanism**, as a table of real weights. A uniform set of `r` canaries, randomized response on this set, and with
probability `lam` the law is conditioned on the event of at least `v` correct guesses. -/
private lemma exists_worst_weights {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hκ : 2 ≤ Fintype.card κ) {r v : ℕ}
    (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    ∃ w : (ι → κ) → (ι → Option κ) → ℝ, (∀ u g, 0 ≤ w u g) ∧ (∀ u, ∑ g, w u g = 1) ∧
      (∀ u i a (T : Finset (ι → Option κ)),
        ∑ g ∈ T, w u g ≤ Real.exp ε * ∑ g ∈ T, w (Function.update u i a) g + δ) ∧
      (∀ u g, guessCount g ≠ r → w u g = 0) ∧
      ∀ u, ∑ g, (if v ≤ correctGuesses u g then w u g else 0) =
        min 1 (auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ) := by
  have hp := rrProb_pos hκ ε
  have hp1 := rrProb_lt_one hκ ε
  have hratio := rrProb_ratio hκ ε
  unfold auditBound
  set p := guessProb ε (Fintype.card κ) with hpdef
  set B := binTail r p v with hBdef
  have hB0 : 0 < B := binTail_pos hp hp1 hvr
  have hB1 : 0 ≤ 1 - B := sub_nonneg.2 (binTail_le_one hp hp1 (by omega))
  have hb := binPoint_pos hp hp1 hvr
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hm0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hN : (0 : ℝ) < (Fintype.card ι).choose r := by exact_mod_cast Nat.choose_pos hrm
  have hK : (0 : ℝ) < Fintype.card κ - 1 := by
    have : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
    linarith
  have hE : 1 ≤ Real.exp ε := Real.one_le_exp hε
  set N : ℝ := (((Fintype.card ι).choose r : ℕ) : ℝ) with hNdef
  set m : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hmdef
  -- the probability of conditioning
  let lam₀ : ℝ := m * δ * B / (v * binPoint r p v)
  have hlam₀ : 0 ≤ lam₀ := by simp only [lam₀]; positivity
  let lam : ℝ := min 1 lam₀
  have hl0 : 0 ≤ lam := le_min zero_le_one hlam₀
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.2 (min_le_left _ _)
  have hlδ : lam * (v * binPoint r p v) ≤ m * δ * B := by
    have : lam ≤ m * δ * B / (v * binPoint r p v) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  -- the weights of randomized response
  let q : ℕ → ℝ := rrWeight r (Fintype.card κ) p
  have hs : 0 < (1 - p) / (Fintype.card κ - 1) := div_pos (by linarith) hK
  have hq0 : ∀ j, 0 ≤ q j := fun j => by
    simp only [q, rrWeight]; positivity
  have hqs : ∀ j, j + 1 ≤ r → q (j + 1) = Real.exp ε * q j := by
    intro j hj
    simp only [q, rrWeight]
    obtain ⟨d, rfl⟩ : ∃ d, r = j + 1 + d := ⟨r - (j + 1), by omega⟩
    rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega, pow_succ,
      pow_succ]
    linear_combination (-(p ^ j * ((1 - p) / (Fintype.card κ - 1)) ^ d)) * hratio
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
  let w : (ι → κ) → (ι → Option κ) → ℝ := fun u g =>
    N⁻¹ * if guessCount g = r then q (correctGuesses u g) * F (correctGuesses u g) else 0
  -- the binomial expectations
  have hBsum : ∑ j ∈ range (r + 1), binPoint r p j * (if v ≤ j then 1 else 0) = B := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [hBdef, binTail]
    congr 1
    ext j; simp only [mem_filter, mem_range, mem_Icc]; omega
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro u g
    simp only [w]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (hq0 _) (hF0 _))
    · simp
  · intro u
    simp only [w, q]
    rw [← mul_sum, sum_rrWeight hκ u p r F, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    calc _ = (1 - lam) * ∑ j ∈ range (r + 1), binPoint r p j +
          lam / B * ∑ j ∈ range (r + 1), binPoint r p j * (if v ≤ j then 1 else 0) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by simp only [F]; ring
      _ = 1 := by rw [hBsum, binPoint_sum]; field_simp; ring
  · intro u i a T
    -- the only violation: exactly `v` correct guesses, and the guess of canary `i` is correct
    let viol : (ι → Option κ) → ℝ := fun g =>
      if guessCount g = r ∧ correctGuesses u g = v ∧ g i = some (u i) then N⁻¹ * (q v * (lam / B))
      else 0
    have hviol0 : ∀ g, 0 ≤ viol g := fun g => by
      simp only [viol]
      have := hq0 v
      split_ifs
      · positivity
      · exact le_rfl
    have hpt : ∀ g, w u g ≤ Real.exp ε * w (Function.update u i a) g + viol g := by
      intro g
      by_cases hg : guessCount g = r
      swap
      · simp only [w, hg, ite_false, mul_zero, zero_add]; exact hviol0 g
      have e1 := correctGuesses_eq u i g
      have e2 := correctGuesses_eq (Function.update u i a) i g
      rw [correctOthers_update, Function.update_self] at e2
      have hc := correctGuesses_le u g
      have hc' := correctGuesses_le (Function.update u i a) g
      rw [hg] at hc hc'
      simp only [w, hg, ite_true]
      set c := correctGuesses u g
      set c' := correctGuesses (Function.update u i a) g
      have hred : ∀ x, q c * F c ≤ Real.exp ε * (q c' * F c') + x →
          N⁻¹ * (q c * F c) ≤ Real.exp ε * (N⁻¹ * (q c' * F c')) + N⁻¹ * x := by
        intro x hx
        calc _ ≤ N⁻¹ * (Real.exp ε * (q c' * F c') + x) := by gcongr
          _ = _ := by ring
      by_cases hcc : c ≤ c'
      · -- the number of correct guesses does not decrease
        have hqc : q c ≤ Real.exp ε * q c' := by
          have h1 : c' = c ∨ c' = c + 1 := by
            split_ifs at e1 e2 <;> omega
          rcases h1 with h1 | h1
          · rw [h1]; exact le_mul_of_one_le_left (hq0 _) hE
          · rw [h1, hqs c (by omega)]
            have := hq0 c
            calc q c ≤ Real.exp ε * q c := le_mul_of_one_le_left this hE
              _ ≤ Real.exp ε * (Real.exp ε * q c) :=
                le_mul_of_one_le_left (by positivity) hE
        have h2 := hred 0 (by
          rw [add_zero, ← mul_assoc]
          exact mul_le_mul hqc (hFmono hcc) (hF0 _) (mul_nonneg (by positivity) (hq0 _)))
        rw [mul_zero] at h2
        linarith [hviol0 g]
      · have h3 : c = c' + 1 ∧ g i = some (u i) := by
          split_ifs at e1 e2 with h4 h5 h6
          · omega
          · exact ⟨by omega, h4⟩
          · omega
          · omega
        obtain ⟨h3, h4⟩ := h3
        have h5 : q c = Real.exp ε * q c' := by rw [h3]; exact hqs c' (by omega)
        by_cases hcv : c = v
        · have : viol g = N⁻¹ * (q v * (lam / B)) := ite_eq_left ⟨hg, hcv, h4⟩
          rw [this]
          refine hred _ ?_
          rw [← mul_assoc, ← h5, hcv, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hq0 _)
          rwa [show c' = v - 1 by omega]
        · have h6 : F c = F c' := by rw [h3]; exact hFsucc c' (by omega)
          have h7 := hred 0 (by rw [h5, h6]; linarith)
          rw [mul_zero] at h7
          linarith [hviol0 g]
    have hvsum : ∑ g, viol g ≤ δ := by
      have h1 : m * ∑ g, viol g = lam * (v * binPoint r p v) / B := by
        have h2 := mass_correct_mem hκ u i p hv hvr
        rw [← hNdef, ← hmdef] at h2
        simp only [viol]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        calc _ = N⁻¹ * (lam / B) * (m * ((#(univ.filter fun g : ι → Option κ =>
              guessCount g = r ∧ correctGuesses u g = v ∧ g i = some (u i)) : ℝ) * q v)) := by ring
          _ = _ := by
            simp only [q]
            rw [h2]
            field_simp
      have h3 : lam * (v * binPoint r p v) / B ≤ m * δ := by
        rw [div_le_iff₀ hB0]; exact hlδ
      rw [← h1] at h3
      exact le_of_mul_le_mul_left h3 hm0
    calc ∑ g ∈ T, w u g ≤ ∑ g ∈ T, (Real.exp ε * w (Function.update u i a) g + viol g) :=
          sum_le_sum fun g _ => hpt g
      _ = Real.exp ε * ∑ g ∈ T, w (Function.update u i a) g + ∑ g ∈ T, viol g := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
          have := sum_le_univ_sum_of_nonneg hviol0 (s := T)
          linarith
  · intro u g hg
    simp [w, hg]
  · intro u
    have h1 : ∀ g, (if v ≤ correctGuesses u g then w u g else 0) =
        N⁻¹ * if guessCount g = r then q (correctGuesses u g) *
          (F (correctGuesses u g) * if v ≤ correctGuesses u g then 1 else 0) else 0 := by
      intro g
      simp only [w]
      split_ifs <;> simp
    simp only [h1, q]
    rw [← mul_sum, sum_rrWeight hκ u p r (fun j => F j * if v ≤ j then 1 else 0), ← mul_assoc,
      inv_mul_cancel₀ hN.ne', one_mul]
    have h2 : ∑ j ∈ range (r + 1), binPoint r p j * (F j * if v ≤ j then 1 else 0) =
        (1 - lam + lam / B) * B := by
      rw [← hBsum, mul_sum, hBsum]
      refine sum_congr rfl fun j _ => ?_
      simp only [F]
      split_ifs <;> ring
    have h3 : (1 - lam + lam / B) * B = B + lam * (1 - B) := by field_simp; ring
    have h4 : B + m * δ / v * (B * (1 - B) / binPoint r p v) = B + lam₀ * (1 - B) := by
      simp only [lam₀]; field_simp
    rw [h2, h3, h4]
    simp only [lam]
    rcases le_total 1 lam₀ with h | h
    · rw [min_eq_left h, min_eq_left]
      · ring
      · nlinarith
    · rw [min_eq_right h, min_eq_right]
      nlinarith

/-- A finite sum of point masses. -/
private lemma real_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hw : ∀ g, 0 ≤ w g) (S : Set α) [DecidablePred (· ∈ S)] :
    (∑ g, ENNReal.ofReal (w g) • Measure.dirac g).real S = ∑ g, if g ∈ S then w g else 0 := by
  rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h, hw g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases h : g ∈ S <;> simp [h]

/-- **The bound is reached**, for all `ε ≥ 0` and `δ ≥ 0`. The output of the mechanism is the vector of guesses, and the mechanism
depends on the threshold `v`. Together with `oneRun_audit_upper` this gives the exact value of the supremum for each fixed `v`. -/
theorem oneRun_audit_attained {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hκ : 2 ≤ Fintype.card κ) {r v : ℕ}
    (hrm : r ≤ Fintype.card ι) (hv : 1 ≤ v) (hvr : v ≤ r) :
    letI : MeasurableSpace (ι → Option κ) := ⊤
    ∃ M : (ι → κ) → Measure (ι → Option κ), (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP ε δ M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g ≤ r) ∧
      auditPower M id v = min 1 (auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ) := by
  classical
  let _ : MeasurableSpace (ι → Option κ) := ⊤
  have : DiscreteMeasurableSpace (ι → Option κ) := ⟨fun _ => trivial⟩
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, h0, h1, hdp, hr, hpow⟩ := exists_worst_weights (ι := ι) hε hδ hκ hrm hv hvr
  let M : (ι → κ) → Measure (ι → Option κ) := fun u =>
    ∑ g, ENNReal.ofReal (w u g) • Measure.dirac g
  have hM : ∀ u S, (M u).real S = ∑ g, if g ∈ S then w u g else 0 := fun u S =>
    real_sum_dirac (h0 u) S
  have hprob : ∀ u, IsProbabilityMeasure (M u) := by
    intro u
    constructor
    simp only [M]
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => h0 u g, h1, ENNReal.ofReal_one]
  refine ⟨M, hprob, ?_, ?_, ?_⟩
  · intro u i a S _
    rw [hM, hM]
    simpa only [sum_filter] using hdp u i a (univ.filter (· ∈ S))
  · intro u
    have := hprob u
    rw [ae_iff, ← measureReal_eq_zero_iff, hM]
    refine sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · refine hr u g fun h => ?_
      simp only [Set.mem_ofPred_eq] at hg
      exact hg h.le
    · rfl
  · unfold auditPower
    have hN : (Fintype.card (ι → κ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have : ∀ u, (M u).real {ω | v ≤ correctGuesses u (id ω)} =
        min 1 (auditBound (Fintype.card ι) r (Fintype.card κ) v ε δ) := by
      intro u
      rw [hM, ← hpow u]
      exact sum_congr rfl fun g _ => by simp
    simp only [this, sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- **All guesses correct.** The formula for `m = r = v = k ≥ 1`. With the two theorems above: for `ε ≥ 0`, `δ ∈ [0, 1]` and
`K ≥ 2`, the largest probability that all `k` secrets are correct is `δ + (1 - δ) p^k`. The mechanism protects one secret at a
time. The value is different for a mechanism that protects the full vector of the `k` secrets of one patient. -/
theorem auditBound_all {k K : ℕ} (hk : 1 ≤ k) (hK : 2 ≤ K) (ε δ : ℝ) :
    auditBound k k K k ε δ = δ + (1 - δ) * guessProb ε K ^ k := by
  have hp := pow_pos (rrProb_pos hK ε) k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [auditBound, binTail, Icc_self, sum_singleton, binPoint, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, pow_zero, mul_one]
  field_simp
  ring

end DPLean
