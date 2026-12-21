import Mathlib

/-!
# Privacy curves

A *privacy curve* is a monotone function `c : [0, ∞] → [0, ∞]`.
We read `c x` as: "if the first distribution gives probability `x` to an event,
then the second distribution gives at most `c x` to that event".

All the usual notions of differential privacy are curves:

* pure `ε`-DP is the curve `x ↦ e^ε * x` (`Curve.pureDP`);
* `(ε, δ)`-DP is the curve `x ↦ e^ε * x + δ` (`Curve.approx`);
* `μ`-Gaussian DP is a *shift curve* of the normal CDF (`Curve.gdp`).

Curves form a monoid under composition. Composition is the algebra of
group privacy: a chain of two steps with curves `c` and `d` has curve `d * c`.
-/

open scoped ENNReal NNReal

namespace DPLean

/-- A privacy curve: a monotone map on `[0, ∞]`. -/
structure Curve where
  /-- The bound on the second probability as a function of the first. -/
  toFun : ℝ≥0∞ → ℝ≥0∞
  /-- A curve is monotone. -/
  mono' : Monotone toFun

namespace Curve

instance : CoeFun Curve (fun _ => ℝ≥0∞ → ℝ≥0∞) := ⟨Curve.toFun⟩

theorem mono (c : Curve) : Monotone c := c.mono'

@[ext]
theorem ext {c d : Curve} (h : ∀ x, c x = d x) : c = d := by
  cases c; cases d; congr; funext x; exact h x

/-- The identity curve: no privacy loss. -/
instance : One Curve := ⟨⟨id, monotone_id⟩⟩

/-- Composition of curves: `(c * d) x = c (d x)`. -/
instance : Mul Curve := ⟨fun c d => ⟨fun x => c (d x), fun _ _ h => c.mono (d.mono h)⟩⟩

@[simp] theorem one_apply (x : ℝ≥0∞) : (1 : Curve) x = x := rfl

@[simp] theorem mul_apply (c d : Curve) (x : ℝ≥0∞) : (c * d) x = c (d x) := rfl

instance : Monoid Curve where
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl

/-- Curves are ordered pointwise. A smaller curve is a stronger guarantee. -/
instance : PartialOrder Curve where
  le c d := ∀ x, c x ≤ d x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x => le_antisymm (h₁ x) (h₂ x)

theorem le_def {c d : Curve} : c ≤ d ↔ ∀ x, c x ≤ d x := Iff.rfl

/-- Composition is monotone in both curves. -/
theorem mul_mono {a b c d : Curve} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  fun x => (a.mono (h₂ x)).trans (h₁ _)

/-- A power of a curve is the iterated function. -/
theorem pow_apply (c : Curve) (n : ℕ) (x : ℝ≥0∞) : (c ^ n) x = (c : ℝ≥0∞ → ℝ≥0∞)^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply, ih, Function.iterate_succ_apply]

/-- Powers are monotone in the curve. -/
theorem pow_mono {c d : Curve} (h : c ≤ d) (n : ℕ) : c ^ n ≤ d ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_mono ih h

/-- A curve is *inflationary* when it never goes below the identity.
All curves of privacy notions with a nonnegative parameter are inflationary. -/
def Inflationary (c : Curve) : Prop := (1 : Curve) ≤ c

theorem Inflationary.le_apply {c : Curve} (h : c.Inflationary) (x : ℝ≥0∞) : x ≤ c x := h x

/-- For an inflationary curve, more steps give a larger curve. -/
theorem Inflationary.pow_le_pow {c : Curve} (h : c.Inflationary) {m n : ℕ} (hmn : m ≤ n) :
    c ^ m ≤ c ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    intro x
    rw [← add_assoc, pow_succ, mul_apply]
    exact (c ^ (m + k)).mono (h x)

/-! ### The `(ε, δ)` curve and the pure curve -/

/-- The `(ε, δ)`-DP curve `x ↦ e^ε * x + δ`. -/
noncomputable def approx (ε : ℝ) (δ : ℝ≥0∞) : Curve where
  toFun x := ENNReal.ofReal (Real.exp ε) * x + δ
  mono' := fun _ _ h => by dsimp only; gcongr

/-- The pure `ε`-DP curve `x ↦ e^ε * x`. -/
noncomputable def pureDP (ε : ℝ) : Curve := approx ε 0

@[simp] theorem approx_apply (ε : ℝ) (δ x : ℝ≥0∞) :
    approx ε δ x = ENNReal.ofReal (Real.exp ε) * x + δ := rfl

@[simp] theorem pureDP_apply (ε : ℝ) (x : ℝ≥0∞) :
    pureDP ε x = ENNReal.ofReal (Real.exp ε) * x := by simp [pureDP]

theorem approx_zero_zero : approx 0 0 = 1 := by
  ext x; simp

theorem pureDP_zero : pureDP 0 = 1 := approx_zero_zero

/-- The `(ε, δ)` curve is monotone in both parameters. -/
theorem approx_mono {ε ε' : ℝ} {δ δ' : ℝ≥0∞} (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    approx ε δ ≤ approx ε' δ' := by
  intro x
  simp only [approx_apply]
  gcongr

/-- Composition law of `(ε, δ)` curves. The `δ` of the inner curve is multiplied by `e^ε`
of the outer curve. This is the source of the growth of `δ` in group privacy. -/
theorem approx_mul_approx (ε₁ ε₂ : ℝ) (δ₁ δ₂ : ℝ≥0∞) :
    approx ε₁ δ₁ * approx ε₂ δ₂ =
      approx (ε₁ + ε₂) (ENNReal.ofReal (Real.exp ε₁) * δ₂ + δ₁) := by
  ext x
  simp only [mul_apply, approx_apply, Real.exp_add]
  rw [ENNReal.ofReal_mul (Real.exp_pos ε₁).le, mul_add, mul_assoc, add_assoc]

theorem pureDP_mul_pureDP (ε₁ ε₂ : ℝ) : pureDP ε₁ * pureDP ε₂ = pureDP (ε₁ + ε₂) := by
  simp [pureDP, approx_mul_approx]

/-- `κ` pure steps of size `ε` give one pure step of size `κ * ε`. -/
theorem pureDP_pow (ε : ℝ) (n : ℕ) : pureDP ε ^ n = pureDP (n * ε) := by
  induction n with
  | zero => simp [pureDP_zero]
  | succ n ih =>
    rw [pow_succ, ih, pureDP_mul_pureDP]
    congr 1
    push_cast
    ring

/-- `κ` steps of size `(ε, δ)` give `(κ ε, δ * Σ_{i<κ} e^{iε})`.
This is the exact group-privacy formula for `(ε, δ)`-DP. -/
theorem approx_pow (ε : ℝ) (δ : ℝ≥0∞) (n : ℕ) :
    approx ε δ ^ n =
      approx (n * ε) (δ * ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (i * ε))) := by
  induction n with
  | zero => simp [Curve.approx_zero_zero]
  | succ n ih =>
    rw [pow_succ, ih, Curve.approx_mul_approx, Finset.sum_range_succ]
    congr 1
    · push_cast; ring
    · rw [mul_add, add_comm]
      congr 1
      · rw [mul_comm]

/-- The geometric sum in `approx_pow` in closed form (for `ε ≠ 0`). -/
theorem geom_sum_exp (ε : ℝ) (hε : ε ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.exp (i * ε) = (Real.exp (n * ε) - 1) / (Real.exp ε - 1) := by
  have h1 : Real.exp ε ≠ 1 := by
    intro h; exact hε (Real.exp_eq_one_iff ε |>.mp h)
  simp_rw [Real.exp_nat_mul]
  exact geom_sum_eq h1 n

/-- The `(ε, δ)` curve with `ε ≥ 0` is inflationary. -/
theorem approx_inflationary {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ≥0∞) : (approx ε δ).Inflationary := by
  intro x
  simp only [one_apply, approx_apply]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc x = 1 * x := (one_mul x).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * x := by gcongr
    _ ≤ _ := le_self_add

/-! ### Shift curves and Gaussian DP -/

/-- The *shift curve* of a function `Φ`. It is the best bound `q` such that
`p ≤ Φ t` implies `q ≤ Φ (t + μ)` for all `t`.
With `Φ` the normal CDF this is the curve of `μ`-Gaussian DP. -/
noncomputable def shift (Φ : ℝ → ℝ≥0∞) (μ : ℝ) : Curve where
  toFun p := ⨅ (t : ℝ) (_ : p ≤ Φ t), Φ (t + μ)
  mono' := fun _ _ h => le_iInf₂ fun t ht => iInf₂_le t (h.trans ht)

/-- The defining property of a shift curve. -/
theorem le_shift_iff {Φ : ℝ → ℝ≥0∞} {μ : ℝ} {p q : ℝ≥0∞} :
    q ≤ shift Φ μ p ↔ ∀ t, p ≤ Φ t → q ≤ Φ (t + μ) := le_iInf₂_iff

theorem shift_apply_le {Φ : ℝ → ℝ≥0∞} {μ : ℝ} {p : ℝ≥0∞} {t : ℝ} (h : p ≤ Φ t) :
    shift Φ μ p ≤ Φ (t + μ) := iInf₂_le t h

/-- Shift curves compose additively. No property of `Φ` is needed. -/
theorem shift_mul_le (Φ : ℝ → ℝ≥0∞) (μ₁ μ₂ : ℝ) :
    shift Φ μ₁ * shift Φ μ₂ ≤ shift Φ (μ₁ + μ₂) := by
  intro p
  rw [mul_apply]
  refine le_shift_iff.mpr fun t ht => ?_
  have h2 : shift Φ μ₂ p ≤ Φ (t + μ₂) := shift_apply_le ht
  have h1 : shift Φ μ₁ (shift Φ μ₂ p) ≤ Φ (t + μ₂ + μ₁) := shift_apply_le h2
  have e : t + (μ₁ + μ₂) = t + μ₂ + μ₁ := by ring
  rw [e]; exact h1

/-- `κ` shift steps of size `μ` are bounded by one shift step of size `κ * μ`. -/
theorem shift_pow_le (Φ : ℝ → ℝ≥0∞) (μ : ℝ) (n : ℕ) (h0 : (1 : Curve) ≤ shift Φ 0) :
    shift Φ μ ^ n ≤ shift Φ (n * μ) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ]
    refine (mul_mono ih le_rfl).trans ((shift_mul_le Φ _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    ring

/-- For a monotone `Φ`, the shift curve is monotone in the shift `μ`. -/
theorem shift_mono {Φ : ℝ → ℝ≥0∞} (hΦ : Monotone Φ) {μ μ' : ℝ} (h : μ ≤ μ') :
    shift Φ μ ≤ shift Φ μ' := by
  intro p
  refine le_shift_iff.mpr fun t ht => (shift_apply_le ht).trans (hΦ ?_)
  linarith

/-- For any `Φ`, the shift curve at `0` is inflationary. -/
theorem one_le_shift_zero (Φ : ℝ → ℝ≥0∞) : (1 : Curve) ≤ shift Φ 0 := by
  intro p
  refine le_shift_iff.mpr fun t ht => ?_
  simpa using ht

/-- The standard normal CDF with values in `[0, ∞]`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.gaussianReal 0 1 (Set.Iic t)

theorem stdNormalCDF_mono : Monotone stdNormalCDF := fun _ _ h =>
  MeasureTheory.measure_mono (Set.Iic_subset_Iic.mpr h)

/-- The curve of `μ`-Gaussian DP (`μ`-GDP).

For `p < 1` the value is the shift curve of the normal CDF, `Φ (Φ⁻¹ p + μ)`. No `t` has
`Φ t = 1`, so the shift curve alone gives `⊤` at `p = 1`. We cap the curve by
`max p 1`. Then a probability goes to a probability. For probability measures the cap
adds no condition (`Indist.gdp_of_shift`).

The curve is the power bound of Gaussian DP: for `0 ≤ μ`, `gdp μ p` is the largest
power of a test with level `p` between `N(0, 1)` and `N(μ, 1)`. The trade-off function
of Dong, Roth and Su is `G_μ(p) = 1 - gdp μ p`. This statistical reading needs `0 ≤ μ`
(`Core/GDPTest.lean`). -/
noncomputable def gdp (μ : ℝ) : Curve where
  toFun p := min (shift stdNormalCDF μ p) (max p 1)
  mono' := fun _ _ h => min_le_min ((shift stdNormalCDF μ).mono' h) (max_le_max h le_rfl)

theorem gdp_apply (μ : ℝ) (p : ℝ≥0∞) :
    gdp μ p = min (shift stdNormalCDF μ p) (max p 1) := rfl

/-- The GDP curve is below the shift curve of the normal CDF. -/
theorem gdp_le_shift (μ : ℝ) : gdp μ ≤ shift stdNormalCDF μ := fun _ => min_le_left _ _

/-- The GDP curve never goes above `max p 1`. -/
theorem gdp_apply_le_max (μ : ℝ) (p : ℝ≥0∞) : gdp μ p ≤ max p 1 := min_le_right _ _

/-- The GDP curve sends a probability to a probability. -/
theorem gdp_apply_le_one (μ : ℝ) {p : ℝ≥0∞} (hp : p ≤ 1) : gdp μ p ≤ 1 :=
  (gdp_apply_le_max μ p).trans (max_le hp le_rfl)

/-- The defining property of the GDP curve. -/
theorem le_gdp_iff {μ : ℝ} {p q : ℝ≥0∞} :
    q ≤ gdp μ p ↔ (∀ t, p ≤ stdNormalCDF t → q ≤ stdNormalCDF (t + μ)) ∧ q ≤ max p 1 := by
  rw [gdp_apply, le_min_iff, le_shift_iff]

/-- GDP parameters add under composition of curves. -/
theorem gdp_mul_le (μ₁ μ₂ : ℝ) : gdp μ₁ * gdp μ₂ ≤ gdp (μ₁ + μ₂) := by
  intro p
  rw [mul_apply]
  refine le_min ?_ ?_
  · calc gdp μ₁ (gdp μ₂ p) ≤ shift stdNormalCDF μ₁ (gdp μ₂ p) := gdp_le_shift μ₁ _
      _ ≤ shift stdNormalCDF μ₁ (shift stdNormalCDF μ₂ p) :=
          (shift stdNormalCDF μ₁).mono' (gdp_le_shift μ₂ p)
      _ ≤ shift stdNormalCDF (μ₁ + μ₂) p := shift_mul_le _ _ _ p
  · calc gdp μ₁ (gdp μ₂ p) ≤ max (gdp μ₂ p) 1 := gdp_apply_le_max μ₁ _
      _ ≤ max (max p 1) 1 := max_le_max (gdp_apply_le_max μ₂ p) le_rfl
      _ = max p 1 := by rw [max_assoc, max_self]

/-- The GDP curve with parameter `0` is inflationary. -/
theorem one_le_gdp_zero : (1 : Curve) ≤ gdp 0 := fun p =>
  le_min (one_le_shift_zero stdNormalCDF p) (le_max_left p 1)

/-- `n` GDP steps of size `μ` are bounded by one GDP step of size `n * μ`. -/
theorem gdp_pow_le (μ : ℝ) (n : ℕ) : gdp μ ^ n ≤ gdp (n * μ) := by
  induction n with
  | zero => simpa using one_le_gdp_zero
  | succ n ih =>
    rw [pow_succ]
    refine (mul_mono ih le_rfl).trans ((gdp_mul_le _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    ring

/-- The GDP curve is monotone in the parameter `μ`. -/
theorem gdp_mono {μ μ' : ℝ} (h : μ ≤ μ') : gdp μ ≤ gdp μ' := fun p =>
  min_le_min (shift_mono stdNormalCDF_mono h p) le_rfl

end Curve

end DPLean
