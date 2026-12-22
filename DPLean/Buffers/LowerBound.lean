import DPLean.Buffers.LogRatio
import DPLean.Buffers.Hardy

/-!
# A rational approximant of logarithmic degree is not enough

Buffered linear Toeplitz (BLT) mechanisms for private training store `d` noise buffers of the size
of the model. Dvijotham, McMahan, Pillutla, Steinke and Thakurta (arXiv 2404.16706) prove that
`d = O(log² n)` buffers give a near-optimal error for `n` steps. Their Conjecture 9.1 says that a
rational function of degree `d = O(log n)` satisfies two mean-square bounds with error `1 / n` on
the circle `|x| = e^(-1/n)`. This file proves that the first bound forces `d ≥ c log² n`. So the
conjecture is false. With the upper bound of the paper (not formalised here), `log² n` is the correct
order of the degree for this error level. The two bounds are sufficient conditions for a good
mechanism, so this is not a lower bound on the number of buffers for a near-optimal error.
-/

open MeasureTheory Set Real
open scoped ENNReal Polynomial

namespace DPLean

/-- `(1 - x)^(-1/2)`, with the principal branch. -/
noncomputable def invSqrtOneSub (x : ℂ) : ℂ := (1 - x) ^ (-(1 / 2) : ℂ)

/-- `(1 - x)^(-1/2)` is analytic on the unit disc. -/
private lemma differentiableOn_invSqrtOneSub :
    DifferentiableOn ℂ invSqrtOneSub (Metric.ball 0 1) := by
  intro x hx
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hs : 1 - x ∈ Complex.slitPlane := by
    refine Or.inl ?_
    have := (Complex.re_le_norm x).trans_lt hx1
    simpa using this
  have h1 : DifferentiableAt ℂ (fun x : ℂ => 1 - x) x := by fun_prop
  exact (h1.cpow_const (c := (-(1 / 2) : ℂ)) hs).differentiableWithinAt

/-- At the real point `1 - y²`, `y > 0`, the value is `1 / y`. -/
private lemma invSqrtOneSub_one_sub_sq {y : ℝ} (hy : 0 < y) :
    invSqrtOneSub (1 - (y : ℂ) ^ 2) = (y : ℂ)⁻¹ := by
  have h : ((y ^ 2 : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) = y⁻¹ := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_sq hy.le]
  unfold invSqrtOneSub
  rw [sub_sub_cancel, ← Complex.ofReal_inv, ← h, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- The point `x = 1 - y²` is far enough inside the circle of radius `ρ`. -/
private lemma one_sub_le_two_mul {x ρ : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hρ : (1 + x) / 2 ≤ ρ) :
    1 - x ≤ 2 * (1 - x ^ 2 / ρ ^ 2) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : x / ρ ≤ (1 + x) / 2 := by
    rw [div_le_iff₀ hρ0]
    nlinarith [sq_nonneg (1 - x)]
  have h0 : 0 ≤ x / ρ := by positivity
  rw [← div_pow]
  nlinarith

/-- The polynomial `H(y) = D(1 - y²) + y N(1 - y²)`. -/
private noncomputable def oddEvenPoly (N D : ℂ[X]) : ℂ[X] :=
  D.comp (1 - Polynomial.X ^ 2) + Polynomial.X * N.comp (1 - Polynomial.X ^ 2)

private lemma eval_oddEvenPoly (N D : ℂ[X]) (y : ℂ) :
    (oddEvenPoly N D).eval y = D.eval (1 - y ^ 2) + y * N.eval (1 - y ^ 2) := by
  simp [oddEvenPoly, Polynomial.eval_comp]

private lemma natDegree_oddEvenPoly_le {N D : ℂ[X]} {d : ℕ} (hN : N.natDegree ≤ d)
    (hD : D.natDegree ≤ d) : (oddEvenPoly N D).natDegree ≤ 2 * d + 1 := by
  have h2 : (1 - Polynomial.X ^ 2 : ℂ[X]).natDegree ≤ 2 := by compute_degree
  have hc : ∀ p : ℂ[X], p.natDegree ≤ d → (p.comp (1 - Polynomial.X ^ 2)).natDegree ≤ 2 * d := by
    intro p hp
    refine Polynomial.natDegree_comp_le.trans ?_
    calc _ ≤ d * 2 := Nat.mul_le_mul hp h2
      _ = 2 * d := mul_comm _ _
  refine Polynomial.natDegree_add_le_of_degree_le ((hc D hD).trans (by omega)) ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  have := hc N hN
  rw [Polynomial.natDegree_X]
  omega

/-- **Lower bound for the degree.** Let `n ≥ 3`. If a rational function `P / Q` of degree at most `d` has mean
square error at most `1 / n` from `(1 - x)^(-1/2)` on the circle `|x| = e^(-1/n)`, then
`(log (n / 2))² ≤ 2 π² (2 d + 1)`. -/
theorem blt_degree_lower_bound {n : ℕ} (hn : 3 ≤ n) {P Q : ℂ[X]} (hQ : Q ≠ 0) {d : ℕ}
    (hPd : P.natDegree ≤ d) (hQd : Q.natDegree ≤ d)
    (h : circleSq (exp (-1 / n)) (fun x => P.eval x / Q.eval x - invSqrtOneSub x)
      ≤ ENNReal.ofReal (1 / n)) :
    (log (n / 2)) ^ 2 ≤ 2 * π ^ 2 * (2 * d + 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ρ : ℝ := exp (-1 / n) with hρ
  have hρ0 : 0 < ρ := exp_pos _
  have hρ1 : ρ < 1 := by
    rw [hρ, exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hn0
  have hρn : 1 - 1 / n ≤ ρ := by
    have := add_one_le_exp (-1 / (n : ℝ))
    rw [neg_div] at this
    rw [hρ, neg_div]
    linarith
  -- a rational function without poles in the disc, close to `(1 - x)^(-1/2)` inside
  have hE : √(1 / (n : ℝ)) ^ 2 = 1 / n := sq_sqrt (by positivity)
  obtain ⟨N, D, hNd, hDd, hD0, hclose⟩ := exists_rational_close_inside hρ0 hρ1
    differentiableOn_invSqrtOneSub hQ hPd hQd (sqrt_nonneg (1 / (n : ℝ))) (by rw [hE]; exact h)
  set η : ℝ := √(2 / n) with hη
  have hη0 : 0 < η := sqrt_pos.2 (by positivity)
  have hη2 : η ^ 2 = 2 / n := sq_sqrt (by positivity)
  have h2n : 2 / (n : ℝ) ≤ 2 / 3 := by gcongr
  have hη1 : η ≤ 1 := by nlinarith
  have hlogη : log (1 / η) = log (n / 2) / 2 := by
    rw [hη, one_div, ← sqrt_inv, inv_div, log_sqrt (by positivity)]
  -- the approximation at `x = 1 - y²`
  have key : ∀ y ∈ Icc η 1, D.eval (1 - (y : ℂ) ^ 2) ≠ 0 ∧
      ‖(y : ℂ) * (N.eval (1 - (y : ℂ) ^ 2) / D.eval (1 - (y : ℂ) ^ 2)) - 1‖ ≤ η := by
    intro y hy
    have hy0 : 0 < y := hη0.trans_le hy.1
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hy2 : 2 / (n : ℝ) ≤ y ^ 2 := by
      rw [← hη2]
      exact pow_le_pow_left₀ hη0.le hy.1 2
    have hy21 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy.2
    have hnn : 2 / (n : ℝ) = 2 * (1 / n) := by ring
    have h1n : 0 < 1 / (n : ℝ) := by positivity
    have hnorm : ‖(1 - (y : ℂ) ^ 2)‖ = 1 - y ^ 2 := by
      rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        norm_eq_abs, abs_of_nonneg (by linarith)]
    have hxρ : ‖(1 - (y : ℂ) ^ 2)‖ < ρ := by
      rw [hnorm]
      linarith
    refine ⟨hD0 _ hxρ.le, ?_⟩
    have hc := hclose _ hxρ
    rw [invSqrtOneSub_one_sub_sq hy0, hnorm] at hc
    have hin := one_sub_le_two_mul (x := 1 - y ^ 2) (ρ := ρ) (by linarith) (by nlinarith)
      (by linarith)
    set w : ℝ := 1 - (1 - y ^ 2) ^ 2 / ρ ^ 2 with hw
    have hw0 : 0 < w := by nlinarith
    have e : (y : ℂ) * (N.eval (1 - (y : ℂ) ^ 2) / D.eval (1 - (y : ℂ) ^ 2)) - 1
        = (y : ℂ) * (N.eval (1 - (y : ℂ) ^ 2) / D.eval (1 - (y : ℂ) ^ 2) - (y : ℂ)⁻¹) := by
      rw [mul_sub, mul_inv_cancel₀ hyc]
    rw [e, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hy0]
    refine (mul_le_mul_of_nonneg_left hc hy0.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (sqrt_pos.2 hw0)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hE, hη2, sq_sqrt hw0.le]
    have h3 : y ^ 2 ≤ 2 * w := by linarith
    calc y ^ 2 * (1 / n) ≤ 2 * w * (1 / n) := by gcongr
      _ = 2 / n * w := by ring
  -- values of `H` at `y` and `-y`
  have hbounds : ∀ y ∈ Icc η 1, 0 < ‖D.eval (1 - (y : ℂ) ^ 2)‖ ∧
      ‖(oddEvenPoly N D).eval (-(y : ℂ))‖ ≤ η * ‖D.eval (1 - (y : ℂ) ^ 2)‖ ∧
      ‖D.eval (1 - (y : ℂ) ^ 2)‖ ≤ ‖(oddEvenPoly N D).eval (y : ℂ)‖ := by
    intro y hy
    obtain ⟨hD, hb⟩ := key y hy
    rw [eval_oddEvenPoly, eval_oddEvenPoly, neg_sq]
    set A := D.eval (1 - (y : ℂ) ^ 2)
    set B := N.eval (1 - (y : ℂ) ^ 2)
    have hA : 0 < ‖A‖ := norm_pos_iff.2 hD
    refine ⟨hA, ?_, ?_⟩
    · rw [show A + -(y : ℂ) * B = -((y * (B / A) - 1) * A) by field_simp; ring, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right hb hA.le
    · rw [show A + (y : ℂ) * B = (2 + (y * (B / A) - 1)) * A by field_simp; ring, norm_mul]
      refine le_mul_of_one_le_left hA.le ?_
      have h4 := norm_sub_le (2 + ((y : ℂ) * (B / A) - 1)) ((y : ℂ) * (B / A) - 1)
      rw [add_sub_cancel_right, Complex.norm_ofNat] at h4
      linarith
  have hH : oddEvenPoly N D ≠ 0 := by
    intro h0
    obtain ⟨p1, -, p3⟩ := hbounds 1 ⟨hη1, le_rfl⟩
    rw [h0, Polynomial.eval_zero, norm_zero] at p3
    linarith
  have hmain := natDegree_ge_of_ratio hH (κ := log (1 / η)) hη0 hη1 (fun y hy => by
      obtain ⟨-, p2, p3⟩ := hbounds y hy
      refine le_trans ?_ p3
      rw [exp_log (by positivity), one_div, inv_mul_le_iff₀ hη0]
      exact p2) (fun y hy h0 => by
      obtain ⟨p1, -, p3⟩ := hbounds y hy
      rw [h0, norm_zero] at p3
      linarith)
  have hdeg : ((oddEvenPoly N D).natDegree : ℝ) ≤ 2 * d + 1 := by
    exact_mod_cast natDegree_oddEvenPoly_le hNd hDd
  rw [hlogη] at hmain
  have hπ : 0 ≤ π ^ 2 / 2 := by positivity
  have := mul_le_mul_of_nonneg_right hdeg hπ
  nlinarith

/-- **The conjecture fails for all large `n`.** For each constant `C` and for each sufficiently
large `n`, no rational function `r = A / B` of degree at most `C (1 + log n)` satisfies the first
bound of Conjecture 9.1 of arXiv 2404.16706. -/
theorem blt_conjecture_fails_eventually (C : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ¬ ∃ A B : ℂ[X], A ≠ 0 ∧
      (A.natDegree : ℝ) ≤ C * (1 + log n) ∧ (B.natDegree : ℝ) ≤ C * (1 + log n) ∧
      circleSq (exp (-1 / n)) (fun x => 1 / (A.eval x / B.eval x) - invSqrtOneSub x)
        ≤ ENNReal.ofReal (1 / n) := by
  set K : ℝ := 20 * (6 * |C| + 1) + 1 with hK
  have hC1 : 0 ≤ |C| := abs_nonneg C
  have hK1 : 21 ≤ K := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * exp K)
  filter_upwards [Filter.eventually_ge_atTop N] with n hNn
  have hn : 2 * exp K ≤ n := hN.trans (by exact_mod_cast hNn)
  have hexp : K + 1 ≤ exp K := add_one_le_exp K
  have hn3 : (3 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  have hlog0 : 0 ≤ 1 + log n := by linarith [log_nonneg (by linarith : (1 : ℝ) ≤ n)]
  rintro ⟨A, B, hA, hAd, hBd, h1⟩
  replace hAd := hAd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlog0)
  replace hBd := hBd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlog0)
  have h1' : circleSq (exp (-1 / n)) (fun x => B.eval x / A.eval x - invSqrtOneSub x)
      ≤ ENNReal.ofReal (1 / n) := by
    simpa only [one_div_div] using h1
  have hb := blt_degree_lower_bound hn3' hA (d := max B.natDegree A.natDegree)
    (le_max_left _ _) (le_max_right _ _) h1'
  have hd : ((max B.natDegree A.natDegree : ℕ) : ℝ) ≤ |C| * (1 + log n) := by
    rw [Nat.cast_max]
    exact max_le hBd hAd
  set L : ℝ := log (n / 2) with hL
  have hKL : K ≤ L := by
    rw [hL, le_log_iff_exp_le (by positivity)]
    linarith
  have hlogn : log n ≤ L + 1 := by
    have : log n = L + log 2 := by
      rw [hL, log_div hn0.ne' (by norm_num)]
      ring
    linarith [log_two_lt_d9]
  have hd' : ((max B.natDegree A.natDegree : ℕ) : ℝ) ≤ |C| * (L + 2) :=
    hd.trans (mul_le_mul_of_nonneg_left (by linarith) hC1)
  have hπ : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hL1 : 1 ≤ L := by linarith
  have h5 : 2 * ((max B.natDegree A.natDegree : ℕ) : ℝ) + 1 ≤ (6 * |C| + 1) * L := by nlinarith
  have h6 : L ^ 2 ≤ 20 * ((6 * |C| + 1) * L) := by
    refine hb.trans (mul_le_mul (by linarith) h5 (by positivity) (by norm_num))
  nlinarith

/-- **Conjecture 9.1 of arXiv 2404.16706 is false.** There is no constant `C` such that for each
`n ≥ 1` a rational function `r = A / B` of degree at most `C (1 + log n)` satisfies the two bounds
of the conjecture. `blt_conjecture_fails_eventually` is stronger: only large `n` are used, and only
the first bound. -/
theorem not_blt_conjecture :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ A B : ℂ[X], A ≠ 0 ∧ B ≠ 0 ∧
      (A.natDegree : ℝ) ≤ C * (1 + log n) ∧ (B.natDegree : ℝ) ≤ C * (1 + log n) ∧
      circleSq (exp (-1 / n)) (fun x => 1 / (A.eval x / B.eval x) - invSqrtOneSub x)
        ≤ ENNReal.ofReal (1 / n) ∧
      circleSq (exp (-1 / n)) (fun x => A.eval x / B.eval x / (1 - x) - invSqrtOneSub x)
        ≤ ENNReal.ofReal (1 / n) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn, hn1⟩ :=
    ((blt_conjecture_fails_eventually C).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨A, B, hA, -, hAd, hBd, h1, -⟩ := hC n hn1
  exact hn ⟨A, B, hA, hAd, hBd, h1⟩

end DPLean
