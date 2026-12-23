import Mathlib

/-!
# Two binomial counts: a bound for the probability of equal values

Let `q = k / (k + d)`, `0 ≤ ρ < 1`. Let the counts `B₁ ~ Bin(k, (1 - q) (1 - ρ))` and `B₂ ~ Bin(d, q (1 - ρ))` be independent. The probability of
`B₁ = B₂` is at most `P * exp (2 (-log (1 - ρ) - ρ))`, where `P` is its value for `ρ = 0`. This bounds a second moment in `OrderLargeK.lean`.
-/

open Finset

namespace DPLean

/-- For `x, y ∈ [0, 1]`, the probability that independent `Bin(k, x)` and `Bin(d, y)`
counts are equal. -/
noncomputable def matchProb (k d : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j * x ^ j * (1 - x) ^ (k - j)) * (d.choose j * y ^ j * (1 - y) ^ (d - j))

/-- The case `ρ = 0`. -/
theorem matchProb_zero {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    matchProb k d ((d : ℝ) / (k + d)) ((k : ℝ) / (k + d))
      = ((k + d).choose k : ℝ) * ((k : ℝ) / (k + d)) ^ k * ((d : ℝ) / (k + d)) ^ d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : 1 - (d : ℝ) / (k + d) = (k : ℝ) / (k + d) := by field_simp; ring
  have e2 : 1 - (k : ℝ) / (k + d) = (d : ℝ) / (k + d) := by field_simp; ring
  unfold matchProb
  rw [e1, e2]
  set q := (k : ℝ) / (k + d)
  set δ := (d : ℝ) / (k + d)
  -- Vandermonde
  have hV : (k + d).choose k = ∑ j ∈ range (k + 1), k.choose j * d.choose j := by
    rw [add_comm k d, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.choose_symm hj', mul_comm]
  rw [hV]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  rcases le_or_gt j d with h | h
  · calc _ = (k.choose j * d.choose j : ℝ) * (q ^ j * q ^ (k - j)) * (δ ^ j * δ ^ (d - j)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hj', Nat.add_sub_cancel' h]
  · simp [Nat.choose_eq_zero_of_lt h]

/-- One binomial weight. -/
private noncomputable def bw (k : ℕ) (x : ℝ) (j : ℕ) : ℝ := k.choose j * x ^ j * (1 - x) ^ (k - j)

private lemma bw_nonneg (k j : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 ≤ bw k x j := by
  have : 0 < 1 - x := by linarith
  unfold bw; positivity

private lemma bw_eq_zero {k j : ℕ} (x : ℝ) (h : k < j) : bw k x j = 0 := by
  simp [bw, Nat.choose_eq_zero_of_lt h]

/-- The ratio of two consecutive binomial weights. -/
private lemma bw_succ (k j : ℕ) (x : ℝ) :
    ((j : ℝ) + 1) * bw k x (j + 1) * (1 - x) = x * ((k : ℝ) - j) * bw k x j := by
  rcases lt_trichotomy j k with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
    have hc := Nat.choose_succ_right_eq (j + 1 + m) j
    have hc' : ((j + 1 + m).choose (j + 1) : ℝ) * (j + 1) = (j + 1 + m).choose j * (m + 1) := by
      have : j + 1 + m - j = m + 1 := by omega
      rw [this] at hc
      exact_mod_cast hc
    have e1 : j + 1 + m - (j + 1) = m := by omega
    have e2 : j + 1 + m - j = m + 1 := by omega
    unfold bw
    rw [e1, e2]
    push_cast
    linear_combination x ^ (j + 1) * (1 - x) ^ (m + 1) * hc'
  · subst h
    simp [bw_eq_zero]
  · rw [bw_eq_zero x h, bw_eq_zero x (by omega : k < j + 1)]; ring

/-- The derivative of a binomial weight in its parameter. -/
private lemma bw_hasDerivAt (k j : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun t => bw k t j) (bw k x j * ((j - k * x) / (x * (1 - x)))) x := by
  have hx : (1 - x) ≠ 0 := by linarith
  rcases le_or_gt j k with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : j + m - j = m := by omega
    have hd := (((hasDerivAt_id x).pow j).const_mul ((j + m).choose j : ℝ)).mul
      (((hasDerivAt_id x).const_sub 1).pow m)
    unfold bw
    rw [e]
    refine hd.congr_deriv ?_
    have p1 : (j : ℝ) * x ^ (j - 1) = j * x ^ j / x := by
      cases j with
      | zero => simp
      | succ j => field_simp; simp [pow_succ]
    have p2 : (m : ℝ) * (1 - x) ^ (m - 1) = m * (1 - x) ^ m / (1 - x) := by
      cases m with
      | zero => simp
      | succ m => field_simp; simp [pow_succ, mul_comm]
    simp only [id, Pi.pow_apply]
    push_cast
    calc _ = ((j + m).choose j : ℝ) * ((j * x ^ (j - 1)) * (1 - x) ^ m
          - x ^ j * (m * (1 - x) ^ (m - 1))) := by ring
      _ = _ := by rw [p1, p2]; field_simp; ring
  · have : (fun t => bw k t j) = fun _ => 0 := by
      funext t; exact bw_eq_zero t h
    rw [this, bw_eq_zero x h]
    simpa using hasDerivAt_const x (0 : ℝ)

/-- Chebyshev's sum inequality with weights, for the pair `j`, `g j` with `g` antitone. -/
private lemma cheb (N : ℕ) (v g : ℕ → ℝ) (hv : ∀ j ∈ range N, 0 ≤ v j)
    (hg : Antitone g) :
    (∑ j ∈ range N, v j) * (∑ j ∈ range N, (j : ℝ) * g j * v j)
      ≤ (∑ j ∈ range N, (j : ℝ) * v j) * (∑ j ∈ range N, g j * v j) := by
  have h : ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * (((i : ℝ) - j) * (g i - g j)) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hv i hi) (hv j hj)) ?_
    rcases le_total i j with hij | hij
    · exact mul_nonpos_of_nonpos_of_nonneg (by simpa using hij) (by simpa using hg hij)
    · exact mul_nonpos_of_nonneg_of_nonpos (by simpa using hij) (by simpa using hg hij)
  have e : ∑ i ∈ range N, ∑ j ∈ range N, v i * v j * (((i : ℝ) - j) * (g i - g j))
      = 2 * ((∑ j ∈ range N, v j) * (∑ j ∈ range N, (j : ℝ) * g j * v j))
        - 2 * ((∑ j ∈ range N, (j : ℝ) * v j) * (∑ j ∈ range N, g j * v j)) := by
    have : ∀ i j : ℕ, v i * v j * (((i : ℝ) - j) * (g i - g j))
        = ((i : ℝ) * g i * v i) * v j + v i * ((j : ℝ) * g j * v j)
          - ((i : ℝ) * v i) * (g j * v j) - (g i * v i) * ((j : ℝ) * v j) := by
      intros; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    ring
  linarith

/-- The key inequality: `m = E J` is close to `μ = k x = d y`. -/
private lemma key {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {x y ρ : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hρ0 : 0 < ρ) (hxy : 1 - x - y = ρ) (hμ : (k : ℝ) * x = d * y) :
    (1 + ρ) * ∑ j ∈ range (k + 1), ((k : ℝ) * x - j) * (bw k x j * bw d y j)
      ≤ 2 * ρ * (1 - x) * (1 - y) * ∑ j ∈ range (k + 1), bw k x j * bw d y j := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  set w : ℕ → ℝ := fun j => bw k x j * bw d y j with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    mul_nonneg (bw_nonneg k j hx0 (by linarith)) (bw_nonneg d j hy0 (by linarith))
  have hrec : ∀ j : ℕ, ((j : ℝ) + 1) ^ 2 * w (j + 1) * ((1 - x) * (1 - y))
      = x * y * ((k - j) * (d - j) * w j) := by
    intro j
    have h1 := bw_succ k j x
    have h2 := bw_succ d j y
    simp only [hw]
    linear_combination ((j : ℝ) + 1) * bw d y (j + 1) * (1 - y) * h1
      + x * ((k : ℝ) - j) * bw k x j * h2
  have hwk : w (k + 1) = 0 := by simp [hw, bw_eq_zero x (Nat.lt_succ_self k)]
  -- shift of a sum
  have hshift : ∀ f : ℕ → ℝ, f 0 = 0 →
      ∑ j ∈ range (k + 1), f j * w j = ∑ j ∈ range (k + 1), f (j + 1) * w (j + 1) := by
    intro f hf
    have h1 := Finset.sum_range_succ (fun j => f j * w j) (k + 1)
    have h2 := Finset.sum_range_succ' (fun j => f j * w j) (k + 1)
    simp only [hwk, hf] at h1 h2
    linarith
  set S0 := ∑ j ∈ range (k + 1), w j with hS0
  set S1 := ∑ j ∈ range (k + 1), (j : ℝ) * w j with hS1
  set S2 := ∑ j ∈ range (k + 1), (j : ℝ) ^ 2 * w j with hS2
  have hS0pos : 0 < S0 := by
    refine Finset.sum_pos' (fun j _ => hw0 j) ⟨0, by simp, ?_⟩
    simp only [hw, bw]
    simp
    positivity
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hw0 j)
  -- first identity
  have hI : (1 - x) * (1 - y) * S2 = x * y * (k * d * S0 - (k + d) * S1 + S2) := by
    have hS2' : S2 = ∑ j ∈ range (k + 1), (((j + 1 : ℕ) : ℝ)) ^ 2 * w (j + 1) :=
      hshift (fun j => (j : ℝ) ^ 2) (by simp)
    have hR : (k : ℝ) * d * S0 - (k + d) * S1 + S2
        = ∑ j ∈ range (k + 1), ((k : ℝ) - j) * (d - j) * w j := by
      rw [hS0, hS1, hS2]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hR, hS2', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination hrec j
  -- second inequality
  have hII : (k : ℝ) * S0 * (S2 - S1) ≤ (k - 1) * S1 ^ 2 := by
    set r := x * y / ((1 - x) * (1 - y)) with hr
    have hr0 : 0 < r := by positivity
    set g : ℕ → ℝ := fun j => ((d : ℝ) - j) / (j + 1) with hg
    have hganti : Antitone g := by
      intro i j hij
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      simp only [hg]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hstep : ∀ j : ℕ, ((j : ℝ) + 1) * w (j + 1) = r * (g j * ((k - j) * w j)) := by
      intro j
      have := hrec j
      simp only [hr, hg]
      field_simp
      linear_combination this
    have hc := cheb (k + 1) (fun j => ((k : ℝ) - j) * w j) g (fun j hj => by
      have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
      have : (j : ℝ) ≤ k := by exact_mod_cast hj'
      exact mul_nonneg (by linarith) (hw0 j)) hganti
    have a1 : ∑ j ∈ range (k + 1), ((k : ℝ) - j) * w j = k * S0 - S1 := by
      rw [hS0, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ j ∈ range (k + 1), (j : ℝ) * (((k : ℝ) - j) * w j) = k * S1 - S2 := by
      rw [hS2, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a3 : r * ∑ j ∈ range (k + 1), g j * (((k : ℝ) - j) * w j) = S1 := by
      rw [hS1, hshift (fun j => (j : ℝ)) (by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [hstep j]
    have a4 : r * ∑ j ∈ range (k + 1), (j : ℝ) * g j * (((k : ℝ) - j) * w j) = S2 - S1 := by
      have : S2 - S1 = ∑ j ∈ range (k + 1), ((j : ℝ) ^ 2 - j) * w j := by
        rw [hS2, hS1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hshift (fun j => (j : ℝ) ^ 2 - j) (by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      linear_combination -(j : ℝ) * hstep j
    rw [a1, a2] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hr0.le
    have : (k * S0 - S1) * (S2 - S1) ≤ (k * S1 - S2) * S1 := by
      calc _ = r * ((k * S0 - S1) *
            ∑ j ∈ range (k + 1), (j : ℝ) * g j * (((k : ℝ) - j) * w j)) := by rw [← a4]; ring
        _ ≤ _ := hc'
        _ = _ := by rw [← a3]; ring
    linarith
  have hsum : ∑ j ∈ range (k + 1), ((k : ℝ) * x - j) * w j = k * x * S0 - S1 := by
    rw [hS0, hS1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  set μ := (k : ℝ) * x with hμdef
  have hμ0 : 0 < μ := by positivity
  -- `ρ S₂ = μ² S₀ - μ (1 - ρ) S₁`
  have hI' : ρ * S2 = μ ^ 2 * S0 - μ * (1 - ρ) * S1 := by
    have h1 : x * y * (k * d) = μ ^ 2 := by rw [pow_two]; nth_rw 2 [hμ]; rw [hμdef]; ring
    have h2 : x * y * (k + d) = μ * (1 - ρ) := by
      rw [← hxy]; linear_combination (-x) * hμ
    rw [← hxy] at h2 ⊢
    linear_combination hI + S0 * h1 - S1 * h2
  -- `D = μ S₀ - S₁ ≤ ρ (1 - x) S₀`
  have hD : μ * S0 - S1 ≤ ρ * (1 - x) * S0 := by
    by_contra hcon
    push Not at hcon
    have hDpos : 0 < μ * S0 - S1 := lt_of_le_of_lt (by positivity) hcon
    have hS1le : S1 ≤ μ * S0 := by linarith
    have hρII := mul_le_mul_of_nonneg_left hII hρ0.le
    have p1 : 0 ≤ ρ * (k - 1) * S1 * (μ * S0 - S1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hρ0.le (by linarith)) hS1nn) hDpos.le
    have p2 : 0 ≤ ρ * k * S0 * (1 - x) * (μ * S0 - S1) := by positivity
    have h1 : k * (μ * S0) * (μ * S0 - S1) ≤ k * (μ * S0) * (ρ * (1 - x) * S0) := by
      have e : (k : ℝ) * (μ * S0) * (ρ * (1 - x) * S0) - k * (μ * S0) * (μ * S0 - S1)
          = (ρ * ((k - 1) * S1 ^ 2) - ρ * (k * S0 * (S2 - S1)))
            + ρ * (k - 1) * S1 * (μ * S0 - S1) + ρ * k * S0 * (1 - x) * (μ * S0 - S1) := by
        linear_combination ((k : ℝ) * S0) * hI' + ρ * S0 * S1 * hμdef
      linarith
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    linarith
  have hy2 : 1 + ρ ≤ 2 * (1 - y) := by
    have : y ≤ x := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  calc (1 + ρ) * (μ * S0 - S1) ≤ (1 + ρ) * (ρ * (1 - x) * S0) := by gcongr
    _ ≤ (2 * (1 - y)) * (ρ * (1 - x) * S0) := by gcongr
    _ = _ := by ring

private lemma matchProb_eq (k d : ℕ) (x y : ℝ) :
    matchProb k d x y = ∑ j ∈ range (k + 1), bw k x j * bw d y j := rfl

/-- The two counts can change places. -/
private lemma matchProb_comm (k d : ℕ) (x y : ℝ) : matchProb k d x y = matchProb d k y x := by
  have h : ∀ (k d : ℕ) (x y : ℝ), matchProb k d x y
      = ∑ j ∈ range (k + d + 1), bw k x j * bw d y j := by
    intro k d x y
    rw [matchProb_eq]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    have : k < j := by simpa [Nat.lt_succ_iff] using hj
    rw [bw_eq_zero x this, zero_mul]
  rw [h, h, add_comm d k]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The bound for `k ≤ d`. -/
private lemma matchProb_le_aux {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) :
    matchProb k d ((d : ℝ) / (k + d) * (1 - ρ)) ((k : ℝ) / (k + d) * (1 - ρ))
      * ((1 - ρ) ^ 2 * Real.exp (2 * ρ))
      ≤ matchProb k d ((d : ℝ) / (k + d)) ((k : ℝ) / (k + d)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast (hk.trans hkd)
  set δ := (d : ℝ) / (k + d) with hδ
  set q := (k : ℝ) / (k + d) with hq
  have hδ0 : 0 < δ := by positivity
  have hq0 : 0 < q := by positivity
  have hsum : δ + q = 1 := by rw [hδ, hq]; field_simp; ring
  have hbal : (k : ℝ) * δ = d * q := by rw [hδ, hq]; ring
  set F : ℝ → ℝ := fun t => matchProb k d (δ * (1 - t)) (q * (1 - t))
    * ((1 - t) ^ 2 * Real.exp (2 * t)) with hF
  -- the derivative of `F` in the open interval, with its sign
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ F' ≤ 0, HasDerivAt F F' t := by
    rintro t ⟨ht0, ht1⟩
    have hz : 0 < 1 - t := by linarith
    set x := δ * (1 - t) with hx
    set y := q * (1 - t) with hy
    have hx0 : 0 < x := by positivity
    have hy0 : 0 < y := by positivity
    have hxy : 1 - x - y = t := by rw [hx, hy]; linear_combination (-(1 - t)) * hsum
    have hμ : (k : ℝ) * x = d * y := by rw [hx, hy]; linear_combination (1 - t) * hbal
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have hkey := key hk hkd hx0 hy0 ht0 hxy hμ
    have dx : HasDerivAt (fun s : ℝ => δ * (1 - s)) (-δ) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul δ
    have dy : HasDerivAt (fun s : ℝ => q * (1 - s)) (-q) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul q
    have dw : ∀ j ∈ range (k + 1), HasDerivAt
        (fun s : ℝ => bw k (δ * (1 - s)) j * bw d (q * (1 - s)) j)
        ((1 + t) / ((1 - t) * ((1 - x) * (1 - y)))
          * (((k : ℝ) * x - j) * (bw k x j * bw d y j))) t := by
      intro j _
      have b1 := (bw_hasDerivAt k j hx0 (by linarith)).comp t dx
      have b2 := (bw_hasDerivAt d j hy0 (by linarith)).comp t dy
      refine (b1.mul b2).congr_deriv ?_
      have c1 : (((j : ℝ) - k * x) / (x * (1 - x))) * (-δ)
          = (k * x - j) / ((1 - t) * (1 - x)) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
        rw [hx]; ring
      have c2 : (((j : ℝ) - d * y) / (y * (1 - y))) * (-q)
          = (k * x - j) / ((1 - t) * (1 - y)) := by
        rw [hμ, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
        rw [hy]; ring
      have c3 : (k * x - j) / ((1 - t) * (1 - x)) + (k * x - j) / ((1 - t) * (1 - y))
          = (1 + t) / ((1 - t) * ((1 - x) * (1 - y))) * (k * x - j) := by
        have : 1 + t = (1 - x) + (1 - y) := by linarith
        rw [this]; field_simp; ring
      simp only [Function.comp]
      calc _ = bw k x j * bw d y j * ((((j : ℝ) - k * x) / (x * (1 - x))) * (-δ)
            + (((j : ℝ) - d * y) / (y * (1 - y))) * (-q)) := by ring
        _ = _ := by rw [c1, c2, c3]; ring
    have dM := HasDerivAt.fun_sum dw
    rw [← Finset.mul_sum] at dM
    set S0 := ∑ j ∈ range (k + 1), bw k x j * bw d y j with hS0
    set D := ∑ j ∈ range (k + 1), ((k : ℝ) * x - j) * (bw k x j * bw d y j) with hD
    have dE : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 * Real.exp (2 * s))
        (-(2 * t * (1 - t)) * Real.exp (2 * t)) t := by
      have e1 := ((hasDerivAt_id t).const_sub 1).pow 2
      have e2 := ((hasDerivAt_id t).const_mul 2).exp
      refine (e1.mul e2).congr_deriv ?_
      simp
      ring
    refine ⟨_, ?_, dM.mul dE⟩
    have hb : (1 + t) / ((1 - t) * ((1 - x) * (1 - y))) * D ≤ 2 * t / (1 - t) * S0 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hz]
      calc (1 + t) * D * (1 - t) ≤ (2 * t * (1 - x) * (1 - y) * S0) * (1 - t) := by gcongr
        _ = _ := by ring
    have hE : 0 < (1 - t) ^ 2 * Real.exp (2 * t) := by positivity
    calc _ ≤ 2 * t / (1 - t) * S0 * ((1 - t) ^ 2 * Real.exp (2 * t))
          + S0 * (-(2 * t * (1 - t)) * Real.exp (2 * t)) := by gcongr
      _ = 0 := by field_simp; ring
  have hanti : AntitoneOn F (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · refine Continuous.continuousOn ?_
      simp only [hF, matchProb]
      fun_prop
    · rw [interior_Ico]
      intro t ht
      obtain ⟨F', _, h⟩ := hder t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      obtain ⟨F', h', h⟩ := hder t ht
      rwa [h.deriv]
  have := hanti (⟨le_rfl, one_pos⟩ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1) ⟨h0, h1⟩ h0
  simpa [hF] using this

theorem matchProb_le {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    matchProb k d ((d : ℝ) / (k + d) * (1 - ρ)) ((k : ℝ) / (k + d) * (1 - ρ))
      ≤ ((k + d).choose k : ℝ) * ((k : ℝ) / (k + d)) ^ k * ((d : ℝ) / (k + d)) ^ d * Real.exp (2 * (-Real.log (1 - ρ) - ρ)) := by
  have hz : 0 < 1 - ρ := by linarith
  have hE : Real.exp (2 * (-Real.log (1 - ρ) - ρ)) = ((1 - ρ) ^ 2 * Real.exp (2 * ρ))⁻¹ := by
    have : 2 * (-Real.log (1 - ρ) - ρ) = -(2 * Real.log (1 - ρ) + 2 * ρ) := by ring
    rw [this, Real.exp_neg, Real.exp_add, two_mul (Real.log _), Real.exp_add, Real.exp_log hz,
      pow_two]
  rw [← matchProb_zero hk hd, hE, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total k d with h | h
  · exact matchProb_le_aux hk h h0 h1
  · have := matchProb_le_aux hd h h0 h1
    rwa [matchProb_comm k d, matchProb_comm k d, add_comm (k : ℝ) d]

end DPLean
