import DPLean.Allocation.Balanced.Defs

/-!
# The polynomial inequality for balanced allocation

For `k ≥ 2`, let `c = 1/(2(2k − 1))`, `A = balA k 2` and
`B = A r² (balLog r)² (1 − 3c²r²/4)`. For `0 ≤ r ≤ 4/5` and
`0 ≤ τ ≤ min(2r², r(1 − r))`, both `balK k r − 1` and `balL k c r τ` are at most `B`.

Only even degrees of `balW` contribute. The corrected bound is nondecreasing in
`τ`, so it suffices to evaluate it at `τ = r s(r)`, where `s(r) = 2r` for `r < 1/3`
and `s(r) = 1 − r` otherwise. On each interval, write `Δ = B − balL k c r (r s(r))`
and let `s` denote the coefficient list of the corresponding linear polynomial.
For `2 ≤ k ≤ 23`, the polynomial `f` represented by `exN k s` satisfies
`A r² f(r) = (1 + c) Δ`. For `k ≥ 24`, the polynomial `g` represented by `unN s`
satisfies `A r² g(r) ≤ Δ`. These relations also hold at `r = 0`.

The kernel evaluates `ncheck`, which compares integer coefficients after the
substitution `r = (a + b y)/(m(1 + y))` for `y ≥ 0` and clearing denominators.
-/

open Finset

namespace DPLean

/-! ### The coefficients -/

private lemma balA_even {k m : ℕ} (_hm : m ≤ k) :
    balA k (2 * m) = (k.choose m : ℝ) ^ 2 / ((2 * k).choose (2 * m) : ℝ) := by
  have h : ((2 * k).choose (2 * m) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 * m ≤ 2 * k)).ne'
  have h2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [balA, balCoef, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m two_pos]
  rw [div_pow, mul_pow, h2]
  field_simp

private lemma balA_odd {k l : ℕ} (h : ¬ Even l) : balA k l = 0 := by
  simp [balA, balCoef, h]

private lemma balA_pos {k m : ℕ} (hm : m ≤ k) : 0 < balA k (2 * m) := by
  rw [balA_even hm]
  have h1 : (0 : ℝ) < ((2 * k).choose (2 * m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * m ≤ 2 * k)
  have h2 : (0 : ℝ) < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  positivity

private lemma balA_zero (k : ℕ) : balA k 0 = 1 := by
  simpa using balA_even (k := k) (m := 0) (Nat.zero_le _)

private lemma balA_self (k : ℕ) : balA k (2 * k) = 1 := by
  simpa using balA_even (k := k) (m := k) le_rfl

private lemma balA_symm {k m : ℕ} (hm : m ≤ k) : balA k (2 * (k - m)) = balA k (2 * m) := by
  rw [balA_even hm, balA_even (Nat.sub_le _ _), Nat.choose_symm hm, Nat.mul_sub,
    Nat.choose_symm (by omega)]

/-- The ratio of two successive coefficients. -/
private lemma balA_succ {k m j : ℕ} (h : m + j + 1 = k) :
    ((m : ℝ) + 1) * (2 * j + 1) * balA k (2 * (m + 1)) = (2 * m + 1) * (j + 1) * balA k (2 * m) := by
  rw [balA_even (by omega), balA_even (by omega)]
  have h1 := Nat.choose_succ_right_eq k m
  have h2 := Nat.choose_succ_right_eq (2 * k) (2 * m)
  have h3 := Nat.choose_succ_right_eq (2 * k) (2 * m + 1)
  rw [show k - m = j + 1 by omega] at h1
  rw [show 2 * k - 2 * m = 2 * (j + 1) by omega] at h2
  rw [show 2 * k - (2 * m + 1) = 2 * j + 1 by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h3
  have p0 : (0 : ℝ) < ((2 * k).choose (2 * m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * m ≤ 2 * k)
  have p1 : (0 : ℝ) < ((2 * k).choose (2 * (m + 1)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * (m + 1) ≤ 2 * k)
  have e1 : (k.choose (m + 1) : ℝ) * (m + 1) = k.choose m * (j + 1) := by exact_mod_cast h1
  have e2 : ((2 * k).choose (2 * m + 1) : ℝ) * (2 * m + 1) = (2 * k).choose (2 * m) * (2 * (j + 1)) := by
    exact_mod_cast h2
  have e3 : ((2 * k).choose (2 * (m + 1)) : ℝ) * (2 * (m + 1))
      = (2 * k).choose (2 * m + 1) * (2 * j + 1) := by exact_mod_cast h3
  have m1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have m2 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have f1 : (k.choose (m + 1) : ℝ) = k.choose m * (j + 1) / (m + 1) := by
    rw [eq_div_iff m1.ne', e1]
  have f2 : ((2 * k).choose (2 * m + 1) : ℝ) = (2 * k).choose (2 * m) * (2 * (j + 1)) / (2 * m + 1) := by
    rw [eq_div_iff m2.ne', e2]
  have f3 : ((2 * k).choose (2 * (m + 1)) : ℝ)
      = (2 * k).choose (2 * m) * (j + 1) * (2 * j + 1) / ((2 * m + 1) * (m + 1)) := by
    rw [eq_div_iff (by positivity)]
    rw [f2] at e3
    field_simp at e3
    linear_combination e3
  rw [f1, f3]
  field_simp

private lemma balA_one {k : ℕ} (hk : 1 ≤ k) : balA k 2 = k / (2 * k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := balA_succ (k := j + 1) (m := 0) (j := j) (by omega)
  have h2 : (0 : ℝ) < 2 * j + 1 := by positivity
  simp only [mul_zero, zero_add, balA_zero, mul_one, Nat.cast_zero, one_mul] at h
  push_cast
  rw [eq_div_iff (by linarith)]
  linarith

private lemma balA_le_aux {k : ℕ} : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ k + 1 → balA k (2 * m) ≤ balA k 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m hm ih =>
    intro h
    refine le_trans ?_ (ih (by omega))
    obtain ⟨j, hj⟩ : ∃ j, m + j + 1 = k := ⟨k - m - 1, by omega⟩
    have h1 := balA_succ hj
    have h2 : (m : ℝ) ≤ j := by exact_mod_cast (by omega : m ≤ j)
    have h3 := balA_pos (k := k) (m := m) (by omega)
    have h4 : (0 : ℝ) < (m + 1) * (2 * j + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) h3.le

/-- The coefficients in the middle are at most the one of degree two. -/
private lemma balA_le {k m : ℕ} (h1 : 1 ≤ m) (h2 : m < k) : balA k (2 * m) ≤ balA k 2 := by
  rcases le_total (2 * m) (k + 1) with h | h
  · exact balA_le_aux m h1 h
  · rw [← balA_symm h2.le]
    exact balA_le_aux (k - m) (by omega) (by omega)

private lemma balA_two_bounds {k : ℕ} (hk : 2 ≤ k) : 1 / 2 ≤ balA k 2 ∧ balA k 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [balA_one (by omega), le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

private lemma balA_le_one {k m : ℕ} (hk : 2 ≤ k) (h1 : 1 ≤ m) (h2 : m ≤ k) : balA k (2 * m) ≤ 1 := by
  rcases h2.lt_or_eq with h | rfl
  · exact (balA_le h1 h).trans (balA_two_bounds hk).2
  · exact (balA_self m).le

/-- For fixed `m ≥ 1`, the ratio `balA k (2m) / balA k 2` is nonincreasing for `k ≥ m`. -/
private lemma balA_ratio_le {k₀ k : ℕ} (hk : k₀ ≤ k) : ∀ m : ℕ, 1 ≤ m → m ≤ k₀ →
    balA k (2 * m) * balA k₀ 2 ≤ balA k₀ (2 * m) * balA k 2 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp [mul_comm]
  | succ m hm ih =>
    intro h
    have ih := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, m + j + 1 = k := ⟨k - m - 1, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, m + i + 1 = k₀ := ⟨k₀ - m - 1, by omega⟩
    have h1 := balA_succ hj
    have h2 := balA_succ hi
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
    have p1 : 0 < balA k 2 := balA_pos (m := 1) (by omega)
    have p2 : 0 < balA k₀ 2 := balA_pos (m := 1) (by omega)
    have p3 := balA_pos (k := k₀) (m := m) (by omega)
    have e1 : balA k (2 * (m + 1)) = (2 * m + 1) * (j + 1) * balA k (2 * m) / ((m + 1) * (2 * j + 1)) := by
      rw [eq_div_iff (by positivity), ← h1]; ring
    have e2 : balA k₀ (2 * (m + 1))
        = (2 * m + 1) * (i + 1) * balA k₀ (2 * m) / ((m + 1) * (2 * i + 1)) := by
      rw [eq_div_iff (by positivity), ← h2]; ring
    have e3 : ((j : ℝ) + 1) / (2 * j + 1) ≤ (i + 1) / (2 * i + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc balA k (2 * (m + 1)) * balA k₀ 2
        = (2 * m + 1) / (m + 1) * ((j + 1) / (2 * j + 1)) * (balA k (2 * m) * balA k₀ 2) := by
          rw [e1]; field_simp
      _ ≤ (2 * m + 1) / (m + 1) * ((i + 1) / (2 * i + 1)) * (balA k₀ (2 * m) * balA k 2) := by
          have := balA_pos (k := k) (m := m) (by omega)
          gcongr
      _ = _ := by rw [e2]; field_simp

/-! ### The sums over even degrees -/

private lemma sum_even (k : ℕ) (F : ℕ → ℝ) (h : ∀ l, ¬ Even l → F l = 0) :
    ∑ l ∈ range (2 * k + 1), F l = F 0 + ∑ m ∈ Ico 1 (k + 1), F (2 * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), h (2 * k + 1) (by simp)]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]; ring

private lemma sum_even' {k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℝ) (h : ∀ l, ¬ Even l → F l = 0) :
    ∑ l ∈ Icc 2 (2 * k), F l = ∑ m ∈ Ico 1 (k + 1), F (2 * m) := by
  have h1 := sum_even k F h
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega), h (0 + 1) (by simp)] at h1
  have h2 : Icc 2 (2 * k) = Ico (0 + 1 + 1) (2 * k + 1) := by ext; simp
  rw [h2]; linarith

/-- The factor of the degree `2 m` in the bound, at the critical exponent. -/
private noncomputable def balG (k m : ℕ) (r T : ℝ) : ℝ :=
  let c : ℝ := 1 / (2 * (2 * k - 1))
  2 - 2 * (1 - c) * balD k (2 * m) r
    + (1 - c) * ((2 - c) / 3) * (balD k (2 * m) r ^ 2 + balV k (2 * m) r T)

private lemma balK_eq (k : ℕ) (r : ℝ) :
    balK k r - 1 = ∑ m ∈ Ico 1 (k + 1), balA k (2 * m) * r ^ (2 * m) := by
  rw [balK, sum_even k _ (fun l hl => by rw [balA_odd hl]; ring), balA_zero]; ring

private lemma balL_eq {k : ℕ} (hk : 2 ≤ k) (r T : ℝ) {c : ℝ} (hc : c = 1 / (2 * (2 * k - 1))) :
    (1 + c) * balL k c r T
      = (1 - c) * ((2 - c) / 3) * (balD k 0 r ^ 2 + balV k 0 r T)
        + (1 - c) * (1 + c) / 3 * (balA k 2 * r ^ 2 * balD k 2 r)
        + ∑ m ∈ Ico 1 (k + 1), balA k (2 * m) * r ^ (2 * m) * balG k m r T := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 (by linarith)
  have e1 := balK_eq k r
  have e2 : balM k r = ∑ m ∈ Ico 1 (k + 1), balA k (2 * m) * r ^ (2 * m) * balD k (2 * m) r :=
    sum_even' (by omega) _ (fun l hl => by rw [balA_odd hl]; ring)
  have e3 : balZ k r T = (balD k 0 r ^ 2 + balV k 0 r T) + ∑ m ∈ Ico 1 (k + 1),
      balA k (2 * m) * r ^ (2 * m) * (balD k (2 * m) r ^ 2 + balV k (2 * m) r T) := by
    rw [balZ, sum_even k _ (fun l hl => by rw [balA_odd hl]; ring), balA_zero]; ring
  have e4 : ∑ m ∈ Ico 1 (k + 1), balA k (2 * m) * r ^ (2 * m) * balG k m r T
      = 2 * (balK k r - 1) - 2 * (1 - c) * balM k r + (1 - c) * ((2 - c) / 3)
        * (balZ k r T - (balD k 0 r ^ 2 + balV k 0 r T)) := by
    rw [e1, e2, e3, add_sub_cancel_left, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [balG, ← hc]; ring
  rw [e4, balL, balN]
  field_simp
  ring

private lemma balV_mono {k m : ℕ} (hm : m ≤ k) {r τ T : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ T) :
    balV k (2 * m) r τ ≤ balV k (2 * m) r T := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [balV]
  · have h1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
    have h2 : (0 : ℝ) < 2 * (2 * k - (2 * m : ℕ) - 1) := by push_cast; linarith
    have h3 : (0 : ℝ) ≤ (2 * k - (2 * m : ℕ)) / (2 * k - 1) ^ 2 :=
      div_nonneg (by push_cast; linarith) (sq_nonneg _)
    unfold balV
    gcongr

private lemma balL_mono {k : ℕ} (hk : 2 ≤ k) {r τ T : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ τ) (h : τ ≤ T) {c : ℝ}
    (hc : c = 1 / (2 * (2 * k - 1))) : balL k c r τ ≤ balL k c r T := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 (by linarith)
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + c)
  rw [balL_eq hk r τ hc, balL_eq hk r T hc]
  have f1 : 0 ≤ 1 - c := by linarith
  have f2 : 0 ≤ (2 - c) / 3 := by linarith
  have h3 := balV_mono (k := k) (m := 0) (r := r) (by omega) h0 h
  rw [mul_zero] at h3
  gcongr with m hm
  · exact mul_nonneg (balA_pos (by simp at hm; omega)).le (pow_nonneg hr _)
  · have := balV_mono (k := k) (m := m) (r := r) (by simp at hm; omega) h0 h
    simp only [balG, ← hc]
    gcongr

/-- Evaluation of a list of coefficients, lowest degree first. -/
private noncomputable def peval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, r => a + r * peval p r

/-- The sum of two polynomials. -/
private def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

/-- The product with a constant. -/
private def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: psmul c p

/-- The product of two polynomials. -/
private def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (psmul a q) (0 :: pmul p q)

private lemma peval_padd (p q : List ℤ) (r : ℝ) :
    peval (padd p q) r = peval p r + peval q r := by
  induction p generalizing q with
  | nil => simp [padd, peval]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons b q => simp only [padd, peval, ih]; push_cast; ring

private lemma peval_psmul (c : ℤ) (p : List ℤ) (r : ℝ) :
    peval (psmul c p) r = c * peval p r := by
  induction p with
  | nil => simp [psmul, peval]
  | cons a p ih => simp only [psmul, peval, ih]; push_cast; ring

private lemma peval_pmul (p q : List ℤ) (r : ℝ) :
    peval (pmul p q) r = peval p r * peval q r := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a p ih =>
    simp only [pmul, peval, peval_padd, peval_psmul, ih]; push_cast; ring

/-! ### The certificate: coefficients after the substitution `r = (a + b y) / (m (1 + y))`

Positive and negative parts are separate lists of natural numbers. This makes the evaluation
by the kernel fast. -/

private noncomputable def neval : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: p, y => a + y * neval p y

/-- The list of `(a + b y) h + b * prev`. -/
private def lstep (a b : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [Nat.mul b prev]
  | prev, h :: hs => Nat.add (Nat.mul a h) (Nat.mul b prev) :: lstep a b h hs

/-- The list of `c e + (a + b y) h + b * prev`. -/
private def hstep (c a b : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | prev, [], h => lstep a b prev h
  | prev, e :: es, [] => Nat.add (Nat.mul c e) (Nat.mul b prev) :: hstep c a b 0 es []
  | prev, e :: es, h :: hs =>
    Nat.add (Nat.mul c e) (Nat.add (Nat.mul a h) (Nat.mul b prev)) :: hstep c a b h es hs

/-- The list of `m (1 + y) e + m * prev`. -/
private def estep (m : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [Nat.mul m prev]
  | prev, e :: es => Nat.mul m (Nat.add prev e) :: estep m e es

/-- The power of `m (1 + y)`, the positive part and the negative part. -/
private def ntr (a b m : ℕ) : List ℤ → List ℕ × List ℕ × List ℕ
  | [] => ([1], [], [])
  | c :: p =>
    match ntr a b m p with
    | (e, h, g) => (estep m 0 e, hstep c.toNat a b 0 e h, hstep (-c).toNat a b 0 e g)

/-- Comparison of all coefficients. -/
private def nle : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => and (Nat.ble a b) (nle p q)

/-- The certificate for the interval `[a / m, b / m)`. -/
private def ncheck (a b m : ℕ) (p : List ℤ) : Bool :=
  match ntr a b m p with
  | (_, h, g) => nle g h

private lemma neval_nonneg (p : List ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ neval p y := by
  induction p with
  | nil => simp [neval]
  | cons a p ih => simp only [neval]; positivity

private lemma neval_le {p q : List ℕ} (h : nle p q = true) {y : ℝ} (hy : 0 ≤ y) :
    neval p y ≤ neval q y := by
  induction p generalizing q with
  | nil => simpa [neval] using neval_nonneg q hy
  | cons a p ih =>
    cases q with
    | nil => simp [nle] at h
    | cons b q =>
      simp only [nle, Bool.and_eq_true, Nat.ble_eq] at h
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast h.1
      have h2 := ih h.2
      simp only [neval]; gcongr

private lemma neval_lstep (a b prev : ℕ) (h : List ℕ) (y : ℝ) :
    neval (lstep a b prev h) y = (a + b * y) * neval h y + b * prev := by
  induction h generalizing prev with
  | nil => simp [lstep, neval]
  | cons x h ih =>
    simp only [lstep, neval, ih, Nat.add_eq, Nat.mul_eq]; push_cast; ring

private lemma neval_hstep (c a b prev : ℕ) (e h : List ℕ) (y : ℝ) :
    neval (hstep c a b prev e h) y = c * neval e y + (a + b * y) * neval h y + b * prev := by
  induction e generalizing prev h with
  | nil => simp [hstep, neval, neval_lstep]
  | cons x e ih =>
    cases h with
    | nil => simp only [hstep, neval, ih, Nat.add_eq, Nat.mul_eq]; push_cast; ring
    | cons z h => simp only [hstep, neval, ih, Nat.add_eq, Nat.mul_eq]; push_cast; ring

private lemma neval_estep (m prev : ℕ) (e : List ℕ) (y : ℝ) :
    neval (estep m prev e) y = m * (1 + y) * neval e y + m * prev := by
  induction e generalizing prev with
  | nil => simp [estep, neval]
  | cons x e ih => simp only [estep, neval, ih, Nat.add_eq, Nat.mul_eq]; push_cast; ring

private lemma ntr_spec (a b m : ℕ) (p : List ℤ) {r y : ℝ}
    (h : (m * (1 + y)) * r = a + b * y) :
    neval (ntr a b m p).1 y = (m * (1 + y)) ^ p.length ∧
      (m * (1 + y)) * (neval (ntr a b m p).2.1 y - neval (ntr a b m p).2.2 y)
        = (m * (1 + y)) ^ p.length * peval p r := by
  induction p with
  | nil => simp [ntr, neval, peval]
  | cons c p ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc : ((c.toNat : ℕ) : ℝ) - ((-c).toNat : ℕ) = c := by
      exact_mod_cast Int.toNat_sub_toNat_neg c
    simp only [ntr, peval, neval_estep, neval_hstep, h1, List.length_cons, pow_succ]
    push_cast
    refine ⟨by ring, ?_⟩
    linear_combination (a + b * y) * h2 - (m * (1 + y)) ^ p.length * peval p r * h
      + (m * (1 + y)) ^ p.length * (m * (1 + y)) * hc

/-- The certificate is sound. -/
private lemma ncheck_sound {a b m : ℕ} {p : List ℤ} (h : ncheck a b m p = true) (hm : 0 < m)
    {r : ℝ} (h1 : (a : ℝ) ≤ m * r) (h2 : m * r < b) : 0 ≤ peval p r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 < b - m * r := by linarith
  set y : ℝ := (m * r - a) / (b - m * r) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hb.le
  have hs : (m * (1 + y)) * r = a + b * y := by rw [hy]; field_simp; ring
  have hpos : (0 : ℝ) < m * (1 + y) := by positivity
  have h3 := (ntr_spec a b m p hs).2
  have h4 := mul_nonneg hpos.le (sub_nonneg.2 (neval_le (p := (ntr a b m p).2.2) h hy0))
  rw [h3] at h4
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

/-- A polynomial with integer coefficients and a common denominator. -/
private structure PQ where
  den : ℕ
  num : List ℤ

/-- The function `f` is the polynomial `p`. -/
private def Rep (p : PQ) (f : ℝ → ℝ) : Prop := 0 < p.den ∧ ∀ r, peval p.num r = p.den * f r

private def PQ.add (p q : PQ) : PQ :=
  ⟨p.den * q.den, padd (psmul q.den p.num) (psmul p.den q.num)⟩

private def PQ.mul (p q : PQ) : PQ := ⟨p.den * q.den, pmul p.num q.num⟩

private lemma Rep.add {p q : PQ} {f g : ℝ → ℝ} (hp : Rep p f) (hq : Rep q g) :
    Rep (p.add q) (fun r => f r + g r) := by
  refine ⟨Nat.mul_pos hp.1 hq.1, fun r => ?_⟩
  simp only [PQ.add, peval_padd, peval_psmul, hp.2, hq.2]; push_cast; ring

private lemma Rep.mul {p q : PQ} {f g : ℝ → ℝ} (hp : Rep p f) (hq : Rep q g) :
    Rep (p.mul q) (fun r => f r * g r) := by
  refine ⟨Nat.mul_pos hp.1 hq.1, fun r => ?_⟩
  simp only [PQ.mul, peval_pmul, hp.2, hq.2]; push_cast; ring

/-- Multiplication by `a / b * r²`. -/
private def PQ.shift (a b : ℕ) (p : PQ) : PQ := ⟨b * p.den, 0 :: 0 :: psmul a p.num⟩

private lemma Rep.shift {p : PQ} {f : ℝ → ℝ} (hp : Rep p f) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Rep (p.shift a b) (fun r => a / b * r ^ 2 * f r) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨Nat.mul_pos hb hp.1, fun r => ?_⟩
  simp only [PQ.shift, peval, peval_psmul, hp.2]; push_cast; field_simp; ring

private lemma Rep.congr {p : PQ} {f g : ℝ → ℝ} (hp : Rep p f) (h : ∀ r, f r = g r) : Rep p g :=
  ⟨hp.1, fun r => by rw [hp.2, h]⟩

private lemma Rep.nonneg {p : PQ} {f : ℝ → ℝ} (hp : Rep p f) {a b m : ℕ}
    (h : ncheck a b m p.num = true) (hm : 0 < m) {r : ℝ} (h1 : (a : ℝ) ≤ m * r)
    (h2 : m * r < b) : 0 ≤ f r := by
  have := ncheck_sound h hm h1 h2
  rw [hp.2] at this
  exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hp.1)

/-! ### The polynomials -/

/-- The square of a polynomial. -/
private def sqN (p : List ℤ) : List ℤ := pmul p p

/-- For `k = m + j`, the polynomial `dN m j` represents the numerator `2(2k − 1) · (balD k (2m) r)`. -/
private def dN (m j : ℤ) : List ℤ :=
  [4 * m * j + 2 * m, -(8 * m * j), 2 * j * (2 * m + 1)]

/-- The term `2 - 2 γ D + γ f (D² + V)` of degree `2 m`, for `w = 2 k - 1` and `k = m + j + 1`. -/
private def gN (w m j : ℕ) (s : List ℤ) : PQ :=
  let D := dN m (j + 1)
  let T := (0 : ℤ) :: s
  let V : List ℤ := padd (psmul (2 * (2 * j + 1)) (pmul T (sqN [2 * m, -(2 * m + 1)])))
    (psmul ((2 * m + 1) ^ 2) (sqN T))
  ⟨48 * w ^ 4 * (2 * j + 1),
    padd (psmul (2 * j + 1) (padd [96 * w ^ 4] (padd (psmul (-(24 * w ^ 2 * (2 * w - 1))) D)
      (psmul ((2 * w - 1) * (4 * w - 1)) (sqN D)))))
      (psmul (4 * (2 * w - 1) * (4 * w - 1) * (j + 1)) V)⟩

/-- The last term, of degree `2 k`. -/
private def gLast (w m : ℕ) : PQ :=
  let D := dN m 0
  ⟨48 * w ^ 4, padd [96 * w ^ 4] (padd (psmul (-(24 * w ^ 2 * (2 * w - 1))) D)
      (psmul ((2 * w - 1) * (4 * w - 1)) (sqN D)))⟩

/-- Horner evaluation of the sum over the degrees. -/
private def go (G : ℕ → ℕ → PQ) (B : PQ) : ℕ → ℕ → PQ
  | 0, _ => B
  | j + 1, m => (G m j).add
      ((go G B j (m + 1)).shift ((2 * m + 1) * (j + 1)) ((m + 1) * (2 * j + 1)))

/-- The polynomial `balLog r = ∑_{j=0}^{11} r^j/(j + 1)`. -/
private def logN : PQ := 
  ⟨27720, [27720, 13860, 9240, 6930, 5544, 4620, 3960, 3465, 3080, 2772, 2520, 2310]⟩

/-- The polynomial `f` satisfying `A r² f(r) = (1 + c) Δ` in the module description. -/
private def exN (k : ℕ) (s : List ℤ) : PQ :=
  let w := 2 * k - 1
  let T := (0 : ℤ) :: s
  ((((logN.mul logN).mul ⟨32 * w ^ 3, [16 * w ^ 2 * (2 * w + 1), 0, -(3 * (2 * w + 1))]⟩).add
    ⟨12 * w ^ 4, psmul (-((2 * w - 1) * (4 * w - 1)))
      (padd [0, 0, w * k] (padd (psmul (2 * w) T) (sqN s)))⟩).add
    ⟨24 * w ^ 3, psmul (-((2 * w - 1) * (2 * w + 1))) (dN 1 (k - 1))⟩).add
    (PQ.mul ⟨1, [-1]⟩ (go (fun m j => gN w m j s) (gLast w k) (k - 1) 1))

/-- The bracket for degree two, for `k ≥ 24`. -/
private def uOne (s : List ℤ) : PQ :=
  let T := (0 : ℤ) :: s
  let U : List ℤ := [0, 4, -3]
  ⟨26508, padd [26508] (padd (psmul 4418 (padd U (sqN U))) (psmul 8
    (padd (padd (psmul 47 (pmul T (sqN [2, -3]))) (psmul 9 (sqN T)))
      (padd [0, 0, 1128] (padd (psmul 94 T) (sqN s))))))⟩

/-- The bound for the term of degree `2 m`, for `k ≥ 24`. -/
private def uN (m : ℕ) (s : List ℤ) : PQ :=
  let T := (0 : ℤ) :: s
  let B : List ℤ := [2 * m, -(4 * m), 2 * m + 1]
  ⟨26508, padd [53016] (padd (psmul (-(558 * (48 - 2 * m))) B) (padd
    (psmul 2 (sqN (padd (psmul 47 B) [2 * m])))
    (psmul 8 (padd (psmul 47 (pmul T (sqN [2 * m, -(2 * m + 1)])))
      (psmul ((2 * m + 1) ^ 2) (sqN T))))))⟩

/-- The polynomial `g` satisfying `A r² g(r) ≤ Δ` for every `k ≥ 24` in the module description. -/
private def unN (s : List ℤ) : PQ :=
  ((logN.mul logN).mul ⟨35344, [35344, 0, -3]⟩).add
    (PQ.mul ⟨1, [-1]⟩ (go (fun m _ => if m = 1 then uOne s else uN m s) ⟨1, [2400]⟩ 23 1))

private lemma exCheck₁ : ∀ k ∈ List.range' 2 22, ncheck 0 1 3 (exN k [0, 2]).num = true := by
  decide +kernel

private lemma exCheck₂ : ∀ k ∈ List.range' 2 22, ncheck 16 39 48 (exN k [1, -1]).num = true := by
  decide +kernel

private lemma unCheck₁ : ncheck 0 1 3 (unN [0, 2]).num = true := by decide +kernel

private lemma unCheck₂ : ncheck 16 39 48 (unN [1, -1]).num = true := by decide +kernel

/-! ### The polynomials represent the bounds -/

private lemma logN_rep : Rep logN balLog := by
  refine ⟨by simp [logN], fun r => ?_⟩
  simp only [logN, peval, balLog, sum_range_succ, sum_range_zero]
  push_cast
  ring

private lemma go_rep {k : ℕ} {G : ℕ → ℕ → PQ} {B : PQ} {g : ℕ → ℝ → ℝ} {fB : ℝ → ℝ} (hB : Rep B fB)
    (hG : ∀ m j, 1 ≤ m → m + j + 1 = k → Rep (G m j) (g m)) : ∀ j m, 1 ≤ m → m + j = k →
    ∃ f, Rep (go G B j m) f ∧ ∀ r, balA k (2 * m) * r ^ (2 * m) * f r
      = ∑ i ∈ Ico m k, balA k (2 * i) * r ^ (2 * i) * g i r + balA k (2 * k) * r ^ (2 * k) * fB r := by
  intro j
  induction j with
  | zero =>
    intro m _ hm
    obtain rfl : m = k := by omega
    exact ⟨fB, hB, fun r => by simp⟩
  | succ j ih =>
    intro m hm hk
    obtain ⟨f, hf, h⟩ := ih (m + 1) (by omega) (by omega)
    refine ⟨_, (hG m j hm (by omega)).add (hf.shift ((2 * m + 1) * (j + 1))
      (b := (m + 1) * (2 * j + 1)) (by positivity)), fun r => ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), add_assoc, ← h r]
    have h1 := balA_succ (k := k) (m := m) (j := j) (by omega)
    have h2 : balA k (2 * (m + 1)) = (2 * m + 1) * (j + 1) * balA k (2 * m) / ((m + 1) * (2 * j + 1)) := by
      rw [eq_div_iff (by positivity), ← h1]; ring
    rw [h2]
    push_cast
    field_simp
    ring

private lemma gN_rep (m j : ℕ) (s : List ℤ) {w : ℕ} (hw : w = 2 * m + 2 * j + 1) :
    Rep (gN w m j s) (fun r => balG (m + j + 1) m r (r * peval s r)) := by
  have hw0 : 0 < w := by omega
  have hw1 : (0 : ℝ) < w := by exact_mod_cast hw0
  refine ⟨by simp only [gN]; positivity, fun r => ?_⟩
  have e1 : (2 * ((m + j + 1 : ℕ) : ℝ) - 1) = w := by rw [hw]; push_cast; ring
  have e2 : 2 * ((m + j + 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) = 2 * (j + 1) := by push_cast; ring
  simp only [gN, dN, sqN, peval, peval_padd, peval_psmul, peval_pmul, balG, balD, balV, e1, e2]
  rw [show (2 * ((j : ℝ) + 1) - 1) = 2 * j + 1 by ring]
  push_cast
  field_simp
  ring

private lemma gLast_rep {k : ℕ} (hk : 1 ≤ k) (s : List ℤ) :
    Rep (gLast (2 * k - 1) k) (fun r => balG k k r (r * peval s r)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * k - 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := by omega
  have hw1 : (0 : ℝ) < w := by exact_mod_cast hw0
  rw [← hw]
  refine ⟨by simp only [gLast]; positivity, fun r => ?_⟩
  have e1 : (2 * (k : ℝ) - 1) = w := by
    rw [hw]; push_cast [show 1 ≤ 2 * k by omega]; ring
  simp only [gLast, dN, sqN, peval, peval_padd, peval_psmul, peval_pmul, balG, balD, balV, e1]
  push_cast
  field_simp
  ring

/-- The bound at the special point `τ = r s`, for one value of `k`. -/
private lemma exN_rep {k : ℕ} (hk : 2 ≤ k) (s : List ℤ) {c : ℝ} (hc : c = 1 / (2 * (2 * k - 1))) :
    ∃ f, Rep (exN k s) f ∧ ∀ r, balA k 2 * r ^ 2 * f r
      = (1 + c) * (balA k 2 * r ^ 2 * balLog r ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2)
        - balL k c r (r * peval s r)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * k - 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := by omega
  have hw1 : (0 : ℝ) < w := by exact_mod_cast hw0
  have e1 : (2 * (k : ℝ) - 1) = w := by
    rw [hw]; push_cast [show 1 ≤ 2 * k by omega]; ring
  have e3 : (k : ℝ) = (w + 1) / 2 := by linarith
  obtain ⟨f, hf, h⟩ := go_rep (k := k) (G := fun m j => gN w m j s) (B := gLast w k)
    (g := fun m r => balG k m r (r * peval s r)) (hw ▸ gLast_rep (by omega) s)
    (fun m j _ hm => by subst hm; exact gN_rep m j s (by omega)) (k - 1) 1 le_rfl (by omega)
  have r1 : Rep ⟨32 * w ^ 3, [16 * w ^ 2 * (2 * w + 1), 0, -(3 * (2 * w + 1))]⟩
      (fun r => (1 + c) * (1 - 3 / 4 * c ^ 2 * r ^ 2)) := by
    refine ⟨by positivity, fun r => ?_⟩
    simp only [peval, hc, e1]; push_cast; field_simp; ring
  have r2 : Rep ⟨12 * w ^ 4, psmul (-((2 * w - 1) * (4 * w - 1)))
      (padd [0, 0, w * k] (padd (psmul (2 * w) (0 :: s)) (sqN s)))⟩
      (fun r => -((1 - c) * ((2 - c) / 3) * (balA k 2 * r ^ 2 + 2 * (r * peval s r) / w
        + peval s r ^ 2 / w ^ 2))) := by
    refine ⟨by positivity, fun r => ?_⟩
    simp only [peval, sqN, peval_padd, peval_psmul, peval_pmul, hc, e1, balA_one (by omega : 1 ≤ k)]
    push_cast; field_simp; ring
  have r3 : Rep ⟨24 * w ^ 3, psmul (-((2 * w - 1) * (2 * w + 1))) (dN 1 (k - 1))⟩
      (fun r => -((1 - c) * (1 + c) / 3 * balD k 2 r)) := by
    refine ⟨by positivity, fun r => ?_⟩
    simp only [peval, dN, peval_psmul, hc, balD, e1]
    push_cast; field_simp; rw [e3]; ring
  have r4 : Rep ⟨1, [-1]⟩ (fun _ => (-1 : ℝ)) := ⟨by simp, fun r => by simp [peval]⟩
  have hR := ((((logN_rep.mul logN_rep).mul r1).add r2).add r3).add (r4.mul hf)
  refine ⟨_, by simp only [exN, ← hw]; exact hR, fun r => ?_⟩
  · have h1 := h r
    rw [mul_one, ← Finset.sum_Ico_succ_top (by omega)] at h1
    have h2 := balL_eq hk r (r * peval s r) hc
    rw [← h1] at h2
    have hM : balD k 0 r ^ 2 + balV k 0 r (r * peval s r)
        = balA k 2 * r ^ 2 * (balA k 2 * r ^ 2 + 2 * (r * peval s r) / w + peval s r ^ 2 / w ^ 2) := by
      simp only [balD, balV, balA_one (by omega : 1 ≤ k), Nat.cast_zero, sub_zero, e1]
      field_simp; ring
    linear_combination h2 + (1 - c) * ((2 - c) / 3) * hM

/-! ### The uniform bound for `k ≥ 24` -/

/-- The bound for degree two. -/
private noncomputable def balU1 (r S : ℝ) : ℝ :=
  let u := 2 * r - 3 / 2 * r ^ 2
  1 + u * (1 / 3 + 2 / 3 * u) + 2 / 3 * (r * S * (2 - 3 * r) ^ 2 / 47 + (r * S) ^ 2 * 9 / 47 ^ 2
    + (24 / 47 * r ^ 2 + 2 * (r * S) / 47 + S ^ 2 / 47 ^ 2))

/-- The bound for degree `2 m`. -/
private noncomputable def balUm (m : ℕ) (r S : ℝ) : ℝ :=
  let B := (2 * m * (1 - r) ^ 2 + r ^ 2) / 2
  2 - 2 * (93 / 94) * ((1 - (2 * m - 1) / 47) * B) + 2 / 3 * ((B + m / 47) ^ 2
    + (r * S * (2 * m - (2 * m + 1) * r) ^ 2 / 47 + (r * S) ^ 2 * (2 * m + 1) ^ 2 / 47 ^ 2))

private lemma uOne_rep (s : List ℤ) : Rep (uOne s) (fun r => balU1 r (peval s r)) := by
  refine ⟨by simp [uOne], fun r => ?_⟩
  simp only [uOne, sqN, peval, peval_padd, peval_psmul, peval_pmul, balU1]
  push_cast; ring

private lemma uN_rep (m : ℕ) (s : List ℤ) : Rep (uN m s) (fun r => balUm m r (peval s r)) := by
  refine ⟨by simp [uN], fun r => ?_⟩
  simp only [uN, sqN, peval, peval_padd, peval_psmul, peval_pmul, balUm]
  push_cast; ring

private lemma unN_rep (s : List ℤ) :
    ∃ f, Rep (unN s) f ∧ ∀ r, balA 24 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 35344 * r ^ 2) - f r)
      = balA 24 2 * r ^ 2 * balU1 r (peval s r)
        + ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r (peval s r)
        + r ^ 48 * 2400 := by
  have hB : Rep ⟨1, [2400]⟩ (fun _ => (2400 : ℝ)) := ⟨by simp, fun r => by simp [peval]⟩
  obtain ⟨f, hf, h⟩ := go_rep (k := 24) (G := fun m _ => if m = 1 then uOne s else uN m s)
    (g := fun m r => if m = 1 then balU1 r (peval s r) else balUm m r (peval s r)) hB
    (fun m j _ _ => by
      by_cases h1 : m = 1
      · simpa [h1] using uOne_rep s
      · simpa [h1] using uN_rep m s) 23 1 le_rfl rfl
  have r1 : Rep ⟨35344, [35344, 0, -3]⟩ (fun r => 1 - 3 / 35344 * r ^ 2) := by
    refine ⟨by simp, fun r => ?_⟩
    simp only [peval]; push_cast; ring
  have r4 : Rep ⟨1, [-1]⟩ (fun _ => (-1 : ℝ)) := ⟨by simp, fun r => by simp [peval]⟩
  refine ⟨_, ((logN_rep.mul logN_rep).mul r1).add (r4.mul hf), fun r => ?_⟩
  have h1 := h r
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), balA_self 24, ite_eq_left rfl] at h1
  have h2 : ∑ m ∈ Ico (1 + 1) 24, balA 24 (2 * m) * r ^ (2 * m)
        * (if m = 1 then balU1 r (peval s r) else balUm m r (peval s r))
      = ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r (peval s r) := by
    refine sum_congr rfl fun m hm => ?_
    rw [ite_eq_right (by simp at hm; omega)]
  rw [h2] at h1
  norm_num at h1 ⊢
  linarith

/-- The geometric bound for the tail. -/
private lemma tail_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 16 / 25) {K : ℕ} (hK : 24 ≤ K) :
    ∑ m ∈ Ico 24 K, (m : ℝ) ^ 2 * q ^ m ≤ 2304 * q ^ 24 := by
  suffices h : ∑ m ∈ Ico 24 K, (m : ℝ) ^ 2 * q ^ m + 4 * (K : ℝ) ^ 2 * q ^ K ≤ 2304 * q ^ 24 by
    have : 0 ≤ 4 * (K : ℝ) ^ 2 * q ^ K := by positivity
    linarith
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK]
    have h1 : (24 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (K : ℝ) ^ 2 + 4 * (K + 1) ^ 2 * q ≤ 4 * (K : ℝ) ^ 2 := by
      have a1 : ((K : ℝ) + 1) ^ 2 ≤ (25 / 24 * K) ^ 2 := by gcongr; linarith
      have a2 := mul_le_mul a1 hq hq0 (by positivity)
      linarith [sq_nonneg (K : ℝ)]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0 K)
    push_cast
    rw [pow_succ q K]
    linarith

section uniform

variable {k m : ℕ} {r T x : ℝ}

private lemma balD_eq (hx : x = 1 / (2 * k - 1)) :
    balD k (2 * m) r = (2 * k - 2 * m) * x * ((2 * m * (1 - r) ^ 2 + r ^ 2) / 2) + m * x := by
  rw [balD, hx, mul_comm (2 : ℝ) (2 * (k : ℝ) - 1), ← div_div, div_eq_mul_one_div _ (2 * (k : ℝ) - 1)]
  push_cast; ring

private lemma balV_le (hx : x = 1 / (2 * k - 1)) (hx0 : 0 < x) (hmk : m < k) (hT : 0 ≤ T) (hm : 1 ≤ m) :
    0 ≤ balV k (2 * m) r T ∧ balV k (2 * m) r T
      ≤ x * (T * (2 * m - (2 * m + 1) * r) ^ 2) + x ^ 2 * (T ^ 2 * (2 * m + 1) ^ 2) := by
  have h1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (0 : ℝ) < 2 * (2 * k - 2 * m - 1) := by linarith
  have e : balV k (2 * m) r T = (2 * k - 2 * m) * x * (x * (T * (2 * m - (2 * m + 1) * r) ^ 2))
      + (2 * k - 2 * m) / (2 * (2 * k - 2 * m - 1)) * (x ^ 2 * (T ^ 2 * (2 * m + 1) ^ 2)) := by
    rw [balV, hx]; push_cast
    have : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
    have : (2 * (k : ℝ) - 2 * m - 1) ≠ 0 := by linarith
    field_simp
  have q0 : 0 ≤ (2 * k - 2 * m) * x := mul_nonneg (by linarith) hx0.le
  have q1 : (2 * k - 2 * m) * x ≤ 1 := by
    rw [hx, mul_one_div, div_le_one (by linarith)]; linarith
  have p0 : 0 ≤ (2 * k - 2 * m) / (2 * (2 * (k : ℝ) - 2 * m - 1)) := div_nonneg (by linarith) h3.le
  have p1 : (2 * k - 2 * m) / (2 * (2 * (k : ℝ) - 2 * m - 1)) ≤ 1 := by
    rw [div_le_one h3]; linarith
  have t1 : 0 ≤ x * (T * (2 * m - (2 * m + 1) * r) ^ 2) := by positivity
  have t2 : 0 ≤ x ^ 2 * (T ^ 2 * (2 * m + 1) ^ 2) := by positivity
  rw [e]
  exact ⟨by positivity, add_le_add (mul_le_of_le_one_left t1 q1) (mul_le_of_le_one_left t2 p1)⟩

private lemma balG_eq {c : ℝ} (hc : c = 1 / (2 * (2 * k - 1))) : balG k m r T
    = 2 - 2 * (1 - c) * balD k (2 * m) r
      + (1 - c) * ((2 - c) / 3) * (balD k (2 * m) r ^ 2 + balV k (2 * m) r T) := by
  rw [hc]; rfl

/-- For `k ≥ 24` and `1 ≤ m < 24`, bound the factor `balG` for degree `2m` by `balUm`. -/
private lemma balG_le (hx : x = 1 / (2 * k - 1)) (hk : 24 ≤ k) (h1 : 1 ≤ m) (h2 : m < 24)
    {S : ℝ} (hT : 0 ≤ r * S) :
    0 ≤ balG k m r (r * S) ∧ balG k m r (r * S) ≤ balUm m r S := by
  have hk' : (24 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hm2 : (m : ℝ) + 1 ≤ 24 := by exact_mod_cast h2
  have hx0 : 0 < x := by rw [hx]; exact one_div_pos.2 (by linarith)
  have hx1 : x ≤ 1 / 47 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hxk : (2 * k - 1) * x = 1 := by rw [hx]; field_simp [show (2 * (k : ℝ) - 1) ≠ 0 by linarith]
  have hc : x / 2 = 1 / (2 * (2 * k - 1)) := by rw [hx, div_div, mul_comm]
  obtain ⟨v0, v1⟩ := balV_le (r := r) hx hx0 (by omega : m < k) hT h1
  have hD := balD_eq (m := m) (r := r) hx
  rw [balG_eq hc]
  set D := balD k (2 * m) r
  set V := balV k (2 * m) r (r * S)
  set B := (2 * m * (1 - r) ^ 2 + r ^ 2) / 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have q0 : (2 * k - 2 * m) * x = 1 - (2 * m - 1) * x := by linear_combination hxk
  have q1 : (2 * m - 1) * x ≤ (2 * m - 1) / 47 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hx1 (by linarith)
  have q2 : 0 ≤ (2 * m - 1) * x := mul_nonneg (by linarith) hx0.le
  have q3 : 0 ≤ m * x := by positivity
  have q4 : m * x ≤ m / 47 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hx1 (by linarith)
  have q5 : 0 ≤ 1 - (2 * (m : ℝ) - 1) / 47 := by linarith
  have d1 : (1 - (2 * m - 1) / 47) * B ≤ D := by
    rw [hD, q0]
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - (2 * (m : ℝ) - 1) / 47 ≤ 1 - (2 * m - 1) * x) hB0
    linarith
  have d2 : D ≤ B + m / 47 := by
    rw [hD, q0]
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - (2 * (m : ℝ) - 1) * x ≤ 1) hB0
    linarith
  have d0 : 0 ≤ (1 - (2 * m - 1) / 47) * B := mul_nonneg q5 hB0
  have hV : V ≤ r * S * (2 * m - (2 * m + 1) * r) ^ 2 / 47 + (r * S) ^ 2 * (2 * m + 1) ^ 2 / 47 ^ 2 := by
    refine v1.trans (add_le_add ?_ ?_)
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hx1) (by positivity)
    · rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := pow_le_pow_left₀ hx0.le hx1 2
      simpa using this
  have g0 : 93 / 94 ≤ 1 - x / 2 := by linarith
  have g1 : 0 ≤ (1 - x / 2) * ((2 - x / 2) / 3) := mul_nonneg (by linarith) (by linarith)
  have g2 : (1 - x / 2) * ((2 - x / 2) / 3) ≤ 2 / 3 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  constructor
  · have e1 : 0 ≤ (1 - x / 2) * ((2 - x / 2) / 3) * V := mul_nonneg g1 v0
    have e2 : (1 - x / 2) * (1 / 2) ≤ (1 - x / 2) * ((2 - x / 2) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 := mul_le_mul_of_nonneg_right e2 (sq_nonneg D)
    have e4 : 0 ≤ (1 - x / 2) * (D - 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · have e1 : 93 / 94 * ((1 - (2 * m - 1) / 47) * B) ≤ (1 - x / 2) * D :=
      mul_le_mul g0 d1 d0 (by linarith)
    have e2 : D ^ 2 ≤ (B + m / 47) ^ 2 := pow_le_pow_left₀ (d0.trans d1) d2 2
    have e3 := mul_le_mul g2 (add_le_add e2 hV) (by positivity) (by norm_num)
    simp only [balUm, ← hB]
    linarith

/-- The terms of large degree. -/
private lemma balG_le_sq (hx : x = 1 / (2 * k - 1)) (h1 : 24 ≤ m) (h2 : m ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hT : 0 ≤ T) (hT1 : T ≤ 1 / 4) : balG k m r T ≤ m ^ 2 := by
  have hm1 : (24 : ℝ) ≤ m := by exact_mod_cast h1
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast h2
  have hx0 : 0 < x := by rw [hx]; exact one_div_pos.2 (by linarith)
  have hx1 : x ≤ 1 / 47 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hxk : (2 * k - 1) * x = 1 := by rw [hx]; field_simp [show (2 * (k : ℝ) - 1) ≠ 0 by linarith]
  have hc : x / 2 = 1 / (2 * (2 * k - 1)) := by rw [hx, div_div, mul_comm]
  have hD := balD_eq (m := m) (r := r) hx
  have q0 : 0 ≤ (2 * k - 2 * m) * x := mul_nonneg (by linarith) hx0.le
  have q1 : (2 * k - 2 * m) * x + x ≤ 1 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * m - 2) hx0.le
    linarith
  have hB : (2 * m * (1 - r) ^ 2 + r ^ 2) / 2 ≤ m := by
    linarith [mul_nonneg hr0 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : 0 ≤ 1 - r)),
      mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ m - r / 2)]
  have hB0 : 0 ≤ (2 * m * (1 - r) ^ 2 + r ^ 2) / 2 := by positivity
  have d0 : 0 ≤ balD k (2 * m) r := by rw [hD]; positivity
  have d1 : balD k (2 * m) r ≤ m := by
    rw [hD]
    linarith [mul_le_mul_of_nonneg_left hB q0,
      mul_le_mul_of_nonneg_left q1 (by linarith : (0 : ℝ) ≤ m)]
  have hV : balV k (2 * m) r T ≤ m ^ 2 / 40 := by
    rcases h2.eq_or_lt with rfl | h
    · simp only [balV]; push_cast; rw [sub_self]; simp; positivity
    · refine (balV_le (r := r) hx hx0 h hT (by omega)).2.trans ?_
      have a1 : (2 * m - (2 * m + 1) * r) ^ 2 ≤ (2 * m) ^ 2 := by
        apply sq_le_sq'
        · linarith [mul_le_mul_of_nonneg_left hr1 (by linarith : (0 : ℝ) ≤ 2 * m + 1)]
        · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * m + 1) hr0]
      have a2 : T * (2 * m - (2 * m + 1) * r) ^ 2 ≤ 1 / 4 * (2 * m) ^ 2 :=
        mul_le_mul hT1 a1 (sq_nonneg _) (by norm_num)
      have a3 : x * (T * (2 * m - (2 * m + 1) * r) ^ 2) ≤ 1 / 47 * (1 / 4 * (2 * m) ^ 2) :=
        mul_le_mul hx1 a2 (by positivity) (by norm_num)
      have a4 : T ^ 2 * (2 * m + 1) ^ 2 ≤ (1 / 4) ^ 2 * (2 * m + 1) ^ 2 := by gcongr
      have a5 : x ^ 2 * (T ^ 2 * (2 * m + 1) ^ 2) ≤ (1 / 47) ^ 2 * ((1 / 4) ^ 2 * (2 * m + 1) ^ 2) := by
        gcongr
      have a6 : (2 * (m : ℝ) + 1) ^ 2 ≤ (3 * m) ^ 2 := by gcongr; linarith
      linarith [sq_nonneg (m : ℝ)]
  have g1 : 0 ≤ (1 - x / 2) * ((2 - x / 2) / 3) := mul_nonneg (by linarith) (by linarith)
  have g2 : (1 - x / 2) * ((2 - x / 2) / 3) ≤ 2 / 3 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  have g3 : 0 ≤ (1 - x / 2) * balD k (2 * m) r := mul_nonneg (by linarith) d0
  have g4 : balD k (2 * m) r ^ 2 + balV k (2 * m) r T ≤ m ^ 2 + m ^ 2 / 40 :=
    add_le_add (pow_le_pow_left₀ d0 d1 2) hV
  have g5 := (mul_le_mul_of_nonneg_left g4 g1).trans
    (mul_le_mul_of_nonneg_right g2 (by positivity : (0 : ℝ) ≤ m ^ 2 + m ^ 2 / 40))
  rw [balG_eq hc]
  have g6 : (24 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
  linarith

private lemma two_aux {x u : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) :
    (1 - x / 2) * (((1 - x) * u) * (1 - (2 - x / 2) / 3 * (1 - (1 - x) * u)))
      ≤ (1 + x / 2) * (u * (1 / 3 + 2 / 3 * u)) := by
  have hv0 : 0 ≤ (1 - x) * u := mul_nonneg (by linarith) hu0
  have hv1 : (1 - x) * u ≤ u := mul_le_of_le_one_left hu0 (by linarith)
  set v := (1 - x) * u
  have a1 : (1 - x / 2) * (1 - (2 - x / 2) / 3 * (1 - v)) ≤ (1 + x / 2) * (1 / 3 + 2 / 3 * v) := by
    have e : (1 + x / 2) * (1 / 3 + 2 / 3 * v) - (1 - x / 2) * (1 - (2 - x / 2) / 3 * (1 - v))
        = x / 2 * (1 / 3 + x / 6 + v * (5 - x / 2) / 3) := by ring
    have h : 0 ≤ v * (5 - x / 2) := mul_nonneg hv0 (by linarith)
    have h' : 0 ≤ x / 2 * (1 / 3 + x / 6 + v * (5 - x / 2) / 3) := by positivity
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 hv0
  have a3 : v * (1 / 3 + 2 / 3 * v) ≤ u * (1 / 3 + 2 / 3 * u) := by gcongr
  have a4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 1 + x / 2)
  linarith

/-- The terms of degree zero and two. -/
private lemma balG_one_le (hx : x = 1 / (2 * k - 1)) (hk : 24 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {S : ℝ} (hS : 0 ≤ S) :
    (1 - x / 2) * ((2 - x / 2) / 3) * (balD k 0 r ^ 2 + balV k 0 r (r * S))
        + (1 - x / 2) * (1 + x / 2) / 3 * (balA k 2 * r ^ 2 * balD k 2 r)
        + balA k 2 * r ^ 2 * balG k 1 r (r * S)
      ≤ (1 + x / 2) * (balA k 2 * r ^ 2 * balU1 r S) := by
  have hk' : (24 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 < x := by rw [hx]; exact one_div_pos.2 (by linarith)
  have hx1 : x ≤ 1 / 47 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hw : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
  have hxk : (2 * k - 1) * x = 1 := by rw [hx]; field_simp
  have hkx : (k : ℝ) * x = (1 + x) / 2 := by linarith
  have hc : x / 2 = 1 / (2 * (2 * k - 1)) := by rw [hx, div_div, mul_comm]
  have hA : balA k 2 = (1 + x) / 2 := by rw [balA_one (by omega), ← hkx, hx]; ring
  have hT : 0 ≤ r * S := mul_nonneg hr0 hS
  have hA0 : 0 < balA k 2 := by rw [hA]; linarith
  obtain ⟨v0, v1⟩ := balV_le (m := 1) (r := r) hx hx0 (by omega) hT le_rfl
  have hD := balD_eq (m := 1) (r := r) hx
  set u : ℝ := 2 * r - 3 / 2 * r ^ 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith [mul_nonneg hr0 (by linarith : 0 ≤ 1 - r)]
  have hD1 : balD k (2 * 1) r = 1 - (1 - x) * u := by
    rw [hD, hu]; push_cast; linear_combination (2 * (1 - r) ^ 2 + r ^ 2) * hkx
  have hM : balD k 0 r ^ 2 + balV k 0 r (r * S)
      = balA k 2 * r ^ 2 * (balA k 2 * r ^ 2 + 2 * x * (r * S) + x ^ 2 * S ^ 2) := by
    have e1 : balD k 0 r = balA k 2 * r ^ 2 := by
      rw [balD, balA_one (by omega)]; push_cast; field_simp; ring
    have e2 : balV k 0 r (r * S) = balA k 2 * r ^ 2 * (2 * x * (r * S) + x ^ 2 * S ^ 2) := by
      simp only [balV, balA_one (by omega : 1 ≤ k), hx, Nat.cast_zero, sub_zero]; field_simp; ring
    rw [e1, e2]; ring
  rw [hM, balG_eq hc, show balD k 2 r = 1 - (1 - x) * u from hD1]
  set V := balV k (2 * 1) r (r * S)
  have hx2 : x ^ 2 ≤ (1 / 47) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
  have m1 : balA k 2 * r ^ 2 + 2 * x * (r * S) + x ^ 2 * S ^ 2
      ≤ 24 / 47 * r ^ 2 + 2 * (r * S) / 47 + S ^ 2 / 47 ^ 2 := by
    have a1 : balA k 2 * r ^ 2 ≤ 24 / 47 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith) (sq_nonneg r)
    have a2 := mul_le_mul_of_nonneg_right hx1 hT
    have a3 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg S)
    linarith
  have m2 : V ≤ r * S * (2 - 3 * r) ^ 2 / 47 + (r * S) ^ 2 * 9 / 47 ^ 2 := by
    have a2 := mul_le_mul_of_nonneg_right hx1 (by positivity : 0 ≤ r * S * (2 - 3 * r) ^ 2)
    have a3 := mul_le_mul_of_nonneg_right hx2 (by positivity : 0 ≤ (r * S) ^ 2 * 9)
    push_cast at v1
    ring_nf at v1 a2 a3 ⊢
    linarith
  have m0 : 0 ≤ balA k 2 * r ^ 2 + 2 * x * (r * S) + x ^ 2 * S ^ 2 := by positivity
  set M := balA k 2 * r ^ 2 + 2 * x * (r * S) + x ^ 2 * S ^ 2
  set M' := 24 / 47 * r ^ 2 + 2 * (r * S) / 47 + S ^ 2 / 47 ^ 2
  set V' := r * S * (2 - 3 * r) ^ 2 / 47 + (r * S) ^ 2 * 9 / 47 ^ 2
  have g1 : 0 ≤ (1 - x / 2) * ((2 - x / 2) / 3) := mul_nonneg (by linarith) (by linarith)
  have g2 : (1 - x / 2) * ((2 - x / 2) / 3) ≤ 2 / 3 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  have n1 : (1 - x / 2) * ((2 - x / 2) / 3) * (V + M) ≤ (1 + x / 2) * (2 / 3 * (V' + M')) := by
    have a1 := mul_le_mul g2 (add_le_add m2 m1) (add_nonneg v0 m0) (by norm_num)
    have a2 : 0 ≤ x / 2 * (2 / 3 * (V' + M')) :=
      mul_nonneg (by linarith) (by linarith [v0.trans m2, m0.trans m1])
    linarith
  have n2 := two_aux hx0 (hx1.trans (by norm_num)) hu0
  have hfin : (1 - x / 2) * ((2 - x / 2) / 3) * M + (1 - x / 2) * (1 + x / 2) / 3 * (1 - (1 - x) * u)
      + (2 - 2 * (1 - x / 2) * (1 - (1 - x) * u)
        + (1 - x / 2) * ((2 - x / 2) / 3) * ((1 - (1 - x) * u) ^ 2 + V))
      ≤ (1 + x / 2) * balU1 r S := by
    have e : balU1 r S = 1 + u * (1 / 3 + 2 / 3 * u) + 2 / 3 * (V' + M') := rfl
    rw [e]
    linarith
  have := mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ balA k 2 * r ^ 2)
  linarith

end uniform

/-- The bound for `k ≥ 24`, at the special point `τ = r s`. -/
private lemma balL_le_uniform {k : ℕ} (hk : 24 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) (s : List ℤ)
    (hS : 0 ≤ peval s r) (hT : r * peval s r ≤ 1 / 4) {f : ℝ} (hf : 0 ≤ f)
    (h : balA 24 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 35344 * r ^ 2) - f)
      = balA 24 2 * r ^ 2 * balU1 r (peval s r)
        + ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r (peval s r)
        + r ^ 48 * 2400) {c : ℝ} (hc : c = 1 / (2 * (2 * k - 1))) :
    balL k c r (r * peval s r)
      ≤ balA k 2 * r ^ 2 * balLog r ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2) := by
  have hk' : (24 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (2 * k - 1) := ⟨_, rfl⟩
  have hcx : c = x / 2 := by rw [hc, hx, div_div, mul_comm (2 : ℝ)]
  have hx0 : 0 < x := by rw [hx]; exact one_div_pos.2 (by linarith)
  have hx1 : x ≤ 1 / 47 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hT0 : 0 ≤ r * peval s r := mul_nonneg hr0 hS
  have hA := balA_two_bounds (k := k) (by omega)
  have hA0 : balA 24 2 = 24 / 47 := by rw [balA_one (by omega)]; norm_num
  have hA1 : 0 < balA 24 2 := by rw [hA0]; norm_num
  set S := peval s r
  set ρ := balA k 2 / balA 24 2 with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hA1
  have hρA : ρ * balA 24 2 = balA k 2 := div_mul_cancel₀ _ hA1.ne'
  have h1 := balL_eq (k := k) (by omega) r (r * S) hc
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega),
    ← Finset.sum_Ico_consecutive _ (by omega : 1 + 1 ≤ 24) (by omega : 24 ≤ k + 1)] at h1
  have b1 := balG_one_le hx hk hr0 (by linarith) hS
  rw [← hcx] at b1
  -- the middle part
  have b2 : ∑ m ∈ Ico (1 + 1) 24, balA k (2 * m) * r ^ (2 * m) * balG k m r (r * S)
      ≤ ρ * ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r S := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    simp only [mem_Ico] at hm
    obtain ⟨g0, g1⟩ := balG_le (k := k) (m := m) hx hk (by omega) hm.2 hT0
    have a1 : balA k (2 * m) ≤ ρ * balA 24 (2 * m) := by
      have := balA_ratio_le hk m (by omega) (by omega)
      rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hA1]; linarith
    have a2 := balA_pos (k := k) (m := m) (by omega)
    have a3 := balA_pos (k := 24) (m := m) (by omega)
    calc balA k (2 * m) * r ^ (2 * m) * balG k m r (r * S)
        ≤ ρ * balA 24 (2 * m) * r ^ (2 * m) * balUm m r S := by gcongr
      _ = _ := by ring
  -- the tail
  have b3 : ∑ m ∈ Ico 24 (k + 1), balA k (2 * m) * r ^ (2 * m) * balG k m r (r * S)
      ≤ ρ * (r ^ 48 * 2400) := by
    have a1 : ∑ m ∈ Ico 24 (k + 1), balA k (2 * m) * r ^ (2 * m) * balG k m r (r * S)
        ≤ ∑ m ∈ Ico 24 (k + 1), (m : ℝ) ^ 2 * (r ^ 2) ^ m := by
      refine sum_le_sum fun m hm => ?_
      simp only [mem_Ico] at hm
      have g1 := balG_le_sq (r := r) hx hm.1 (by omega) hr0 (by linarith) hT0 hT
      have g2 := balA_le_one (k := k) (m := m) (by omega) (by omega) (by omega)
      have g3 := balA_pos (k := k) (m := m) (by omega)
      have g4 : 0 ≤ r ^ (2 * m) := pow_nonneg hr0 _
      calc balA k (2 * m) * r ^ (2 * m) * balG k m r (r * S)
          ≤ balA k (2 * m) * r ^ (2 * m) * m ^ 2 := by gcongr
        _ ≤ 1 * r ^ (2 * m) * m ^ 2 := by gcongr
        _ = _ := by rw [← pow_mul]; ring
    have a2 := tail_le (q := r ^ 2) (sq_nonneg r) (by nlinarith) (by omega : 24 ≤ k + 1)
    rw [← pow_mul] at a2
    have a3 : 47 / 48 ≤ ρ := by rw [hρ, hA0, le_div_iff₀ (by norm_num)]; linarith
    have a4 : 0 ≤ r ^ 48 := pow_nonneg hr0 _
    have a5 := mul_le_mul_of_nonneg_right a3 a4
    norm_num at a2
    linarith
  -- the sum
  have hU : 0 ≤ ρ * ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r S := by
    refine mul_nonneg hρ0.le (sum_nonneg fun m hm => ?_)
    simp only [mem_Ico] at hm
    obtain ⟨g0, g1⟩ := balG_le (k := k) (m := m) hx hk (by omega) hm.2 hT0
    exact mul_nonneg (mul_nonneg (balA_pos (by omega)).le (pow_nonneg hr0 _)) (g0.trans g1)
  have hc0 : 0 < c := by rw [hcx]; linarith
  have b4 : (1 + c) * balL k c r (r * S)
      ≤ (1 + c) * (ρ * (balA 24 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 35344 * r ^ 2) - f))) := by
    rw [h1, h]
    have a1 : 0 ≤ c * (ρ * ∑ m ∈ Ico 2 24, balA 24 (2 * m) * r ^ (2 * m) * balUm m r S) :=
      mul_nonneg hc0.le hU
    have a2 : 0 ≤ c * (ρ * (r ^ 48 * 2400)) := by positivity
    have a3 : ρ * (balA 24 2 * r ^ 2 * balU1 r S) = balA k 2 * r ^ 2 * balU1 r S := by
      rw [← hρA]; ring
    rw [mul_add ρ, mul_add ρ, a3]
    linarith
  refine (le_of_mul_le_mul_left b4 (by linarith)).trans ?_
  have hc1 : c ^ 2 ≤ (1 / 94) ^ 2 := pow_le_pow_left₀ hc0.le (by linarith) 2
  have hP : 0 ≤ balA k 2 * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
  calc ρ * (balA 24 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 35344 * r ^ 2) - f))
      = balA k 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 35344 * r ^ 2) - f) := by rw [← hρA]; ring
    _ ≤ balA k 2 * r ^ 2 * (balLog r ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hP
        have a1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg r)
        have a2 := mul_le_mul_of_nonneg_left (by linarith :
          1 - 3 / 35344 * r ^ 2 ≤ 1 - 3 / 4 * c ^ 2 * r ^ 2) (sq_nonneg (balLog r))
        linarith
    _ = _ := by ring

/-- The bound at the special point `τ = r s`, on an interval with a certificate. -/
private lemma balL_le_special {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) (s : List ℤ)
    (hS : 0 ≤ peval s r) (hT : r * peval s r ≤ 1 / 4) {a b m : ℕ} (hm : 0 < m)
    (h1 : (a : ℝ) ≤ m * r) (h2 : m * r < b)
    (hex : k < 24 → ncheck a b m (exN k s).num = true) (hun : ncheck a b m (unN s).num = true)
    {c : ℝ} (hc : c = 1 / (2 * (2 * k - 1))) :
    balL k c r (r * peval s r)
      ≤ balA k 2 * r ^ 2 * balLog r ^ 2 * (1 - 3 / 4 * c ^ 2 * r ^ 2) := by
  rcases lt_or_ge k 24 with h | h
  · obtain ⟨f, hf, e⟩ := exN_rep hk s hc
    have hf0 := hf.nonneg (hex h) hm h1 h2
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 (by linarith)
    have h3 : 0 ≤ balA k 2 * r ^ 2 * f r := by
      have := balA_two_bounds hk
      exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg r)) hf0
    rw [e r] at h3
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (by linarith))
  · obtain ⟨f, hf, e⟩ := unN_rep s
    exact balL_le_uniform h hr0 hr1 s hS hT (hf.nonneg hun hm h1 h2) (e r) hc

/-- The polynomial for the second moment. -/
private def varN : PQ :=
  ((logN.mul logN).mul ⟨48, [48, 0, -49, 0, 1]⟩).add ⟨1, [-1, 0, -1, 0, 1]⟩

private lemma varN_rep : Rep varN (fun r => balLog r * balLog r * ((1 - r ^ 2) * (1 - r ^ 2 / 48))
    + (-1 - (1 - r ^ 2) * r ^ 2)) := by
  refine ((logN_rep.mul logN_rep).mul ⟨by simp, fun r => ?_⟩).add ⟨by simp, fun r => ?_⟩
  · simp only [peval]; push_cast; ring
  · simp only [peval]; push_cast; ring

private lemma varN_check : ncheck 0 13 16 varN.num = true := by decide +kernel

/-- The bound for the second moment. -/
theorem balK_le {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) :
    balK k r - 1 ≤ balA k 2 * r ^ 2 * balLog r ^ 2 * (1 - 3 / 4 * (1 / (2 * (2 * k - 1))) ^ 2 * r ^ 2) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (2 * (2 * k - 1)) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; exact one_div_pos.2 (by linarith)
  have hc1 : c ≤ 1 / 6 := by rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hA, hA'⟩ := balA_two_bounds hk
  have hP := varN_rep.nonneg varN_check (by norm_num) (r := r) (by push_cast; linarith)
    (by push_cast; linarith)
  have hq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hq1 : r ^ 2 ≤ 16 / 25 := by nlinarith
  have hA0 : 0 ≤ balA k 2 * r ^ 2 := mul_nonneg (by linarith) hq0
  -- the geometric sum
  have h1 : balK k r - 1 ≤ balA k 2 * ∑ m ∈ Ico 1 k, (r ^ 2) ^ m + (r ^ 2) ^ k := by
    rw [balK_eq, Finset.sum_Ico_succ_top (by omega), balA_self, one_mul, pow_mul r 2 k, mul_sum]
    refine add_le_add (sum_le_sum fun m hm => ?_) le_rfl
    simp only [mem_Ico] at hm
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right (balA_le hm.1 hm.2) (pow_nonneg hq0 _)
  have h2 : (∑ m ∈ Ico 1 k, (r ^ 2) ^ m) * (1 - r ^ 2) = r ^ 2 - (r ^ 2) ^ k := by
    have := geom_sum_Ico_mul_neg (r ^ 2) (by omega : 1 ≤ k)
    simpa using this
  have h3 : (r ^ 2) ^ k ≤ r ^ 2 * r ^ 2 := by
    have := pow_le_pow_of_le_one hq0 (by linarith : r ^ 2 ≤ 1) hk
    rwa [pow_two (r ^ 2)] at this
  have h4 : (1 - r ^ 2) * (balK k r - 1) ≤ balA k 2 * r ^ 2 * (1 + (1 - r ^ 2) * r ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - r ^ 2)
    have a2 : (1 - r ^ 2) * (r ^ 2) ^ k ≤ (1 - r ^ 2) * (r ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have a3 : 0 ≤ (r ^ 2) ^ k := pow_nonneg hq0 _
    have a4 : 0 ≤ (1 - r ^ 2) * (r ^ 2 * r ^ 2) := mul_nonneg (by linarith) (by positivity)
    have a5 : (1 - r ^ 2 - balA k 2) * (r ^ 2) ^ k ≤ balA k 2 * ((1 - r ^ 2) * (r ^ 2 * r ^ 2)) := by
      have a6 : (1 - r ^ 2 - balA k 2) ≤ balA k 2 * (1 - r ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right hA' hq0]
      have a7 := mul_le_mul_of_nonneg_right a6 a3
      have a8 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ balA k 2)
      linarith
    have a9 : (1 - r ^ 2) * (balA k 2 * ∑ m ∈ Ico 1 k, (r ^ 2) ^ m + (r ^ 2) ^ k)
        = balA k 2 * (r ^ 2 - (r ^ 2) ^ k) + (1 - r ^ 2) * (r ^ 2) ^ k := by rw [← h2]; ring
    linarith
  -- the polynomial inequality
  refine le_of_mul_le_mul_left (h4.trans ?_) (by linarith : 0 < 1 - r ^ 2)
  have h5 : 1 - r ^ 2 / 48 ≤ 1 - 3 / 4 * c ^ 2 * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0.le hc1 2) hq0
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5
    (mul_nonneg (mul_self_nonneg (balLog r)) (by linarith : 0 ≤ 1 - r ^ 2))
  have h7 := mul_le_mul_of_nonneg_left (by linarith : 1 + (1 - r ^ 2) * r ^ 2
    ≤ balLog r * balLog r * (1 - r ^ 2) * (1 - 3 / 4 * c ^ 2 * r ^ 2)) hA0
  linarith

/-- Bound the corrected sum at the critical offset `α = 1/(2(2k − 1))` for order `p = 1 + α`. -/
theorem balL_le {k : ℕ} (hk : 2 ≤ k) {r τ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 2 * r ^ 2)
    (hτ2 : τ ≤ r * (1 - r)) :
    balL k (1 / (2 * (2 * k - 1))) r τ
      ≤ balA k 2 * r ^ 2 * balLog r ^ 2 * (1 - 3 / 4 * (1 / (2 * (2 * k - 1))) ^ 2 * r ^ 2) := by
  have hex : k < 24 → k ∈ List.range' 2 22 := fun h => List.mem_range'_1.2 ⟨hk, by omega⟩
  rcases lt_or_ge r (1 / 3) with h | h
  · have e : peval [0, 2] r = 2 * r := by simp [peval]; ring
    refine (balL_mono hk hr0 hτ0 (T := r * peval [0, 2] r) (by rw [e]; linarith) rfl).trans ?_
    exact balL_le_special hk hr0 hr1 _ (by rw [e]; linarith) (by rw [e]; nlinarith)
      (by norm_num : 0 < 3) (by push_cast; linarith) (by push_cast; linarith)
      (fun h => exCheck₁ k (hex h)) unCheck₁ rfl
  · have e : peval [1, -1] r = 1 - r := by simp [peval]; ring
    refine (balL_mono hk hr0 hτ0 (T := r * peval [1, -1] r) (by rw [e]; linarith) rfl).trans ?_
    exact balL_le_special hk hr0 hr1 _ (by rw [e]; linarith) (by rw [e]; nlinarith [sq_nonneg (r - 1 / 2)])
      (by norm_num : 0 < 48) (by push_cast; linarith) (by push_cast; linarith)
      (fun h => exCheck₂ k (hex h)) unCheck₂ rfl

end DPLean
