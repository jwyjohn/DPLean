import DPLean.Shuffle.Functional

/-!
# The parametrised clone bound is false

The original Lemma 3.5 of arXiv 2208.04591 (and the variation-ratio reduction that uses the same
argument) gives a bound that depends on a parameter `r ≤ 1 / (e^ε₀ + 1)` of the randomizer. For
`r < 1 / (e^ε₀ + 1)` the differing user has a part that is common to both data values. The original
argument merges this part with the rest of the other users. This file shows that the resulting
bound is false. There are two counterexamples, both with `n = 2` users, `e^ε₀ = 4` and `γ = 3`:

* `not_parametrised_clone`: a randomizer with three data values and four outputs, `r = 1 / 10`.
  The true divergence is at least `23 / 500` and the claimed bound is at most `1 / 100`. Both users
  have the same randomizer. The total variation bound holds for the two inputs of the differing
  user, not for all pairs of inputs.
* `not_parametrised_clone_rr4`: randomized response on four values, `r = 1 / 7`. The true
  divergence is at least `3 / 49` and the claimed bound is at most `2 / 49`.

The second example also refutes Theorem 4.7 of arXiv 2304.05007 (the variation-ratio reduction)
with its parameters `p = q = 4` and `β = 3 / 7`. All users have the same randomizer, and the total
variation distance between the outputs for two different data values is `3 / 7`. The pair of that
theorem is `(paramCloneP 4 r 1, paramCloneQ 4 r 1)` with `r = β p / ((p - 1) q) = 1 / 7`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DPLean

/-- The claimed pair for the parameters `e = e^ε₀` and `r`: the law of
`(A + Δ₁, C - A + Δ₂)` with `C ∼ Bin(m, 2 r)`, `A ∼ Bin(C, 1 / 2)`, and `(Δ₁, Δ₂)` equal to
`(1, 0)`, `(0, 1)`, `(0, 0)` with the probabilities `w₁`, `w₂`, `1 - w₁ - w₂`. It is a probability law
for `0 ≤ 2 r ≤ 1`, `0 ≤ w₁`, `0 ≤ w₂` and `w₁ + w₂ ≤ 1`. -/
noncomputable def paramPair (r w₁ w₂ : ℝ) (m : ℕ) : Measure (ℕ × ℕ) :=
  ∑ c ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (c + 1),
    ENNReal.ofReal ((m.choose c : ℝ) * (2 * r) ^ c * (1 - 2 * r) ^ (m - c)
        * ((c.choose a : ℝ) * (1 / 2) ^ c)) •
      (ENNReal.ofReal w₁ • Measure.dirac (a + 1, c - a)
        + ENNReal.ofReal w₂ • Measure.dirac (a, c - a + 1)
        + ENNReal.ofReal (1 - w₁ - w₂) • Measure.dirac (a, c - a))

/-- `P₀(ε₀, r)` of the original paper, with `e = e^ε₀`. -/
noncomputable def paramCloneP (e r : ℝ) (m : ℕ) : Measure (ℕ × ℕ) := paramPair r (e * r) r m

/-- `P₁(ε₀, r)` of the original paper, with `e = e^ε₀`. -/
noncomputable def paramCloneQ (e r : ℝ) (m : ℕ) : Measure (ℕ × ℕ) := paramPair r r (e * r) m

/-- The local randomizer of the counterexample: three data values, four outputs. -/
noncomputable def badRandomizer : Fin 3 → Measure (Fin 4) := fun x =>
  ∑ z, ENNReal.ofReal ((!![4 / 10, 1 / 10, 32 / 100, 18 / 100;
      1 / 10, 4 / 10, 32 / 100, 18 / 100;
      1 / 10, 1 / 10, 8 / 100, 72 / 100] : Matrix (Fin 3) (Fin 4) ℝ) x z) • Measure.dirac z

/-- The weights of `badRandomizer`, with the values of the measure on events. -/
private lemma badRandomizer_apply (x : Fin 3) (S : Set (Fin 4)) :
    badRandomizer x S = ∑ z, ENNReal.ofReal
      ((!![4 / 10, 1 / 10, 32 / 100, 18 / 100;
        1 / 10, 4 / 10, 32 / 100, 18 / 100;
        1 / 10, 1 / 10, 8 / 100, 72 / 100] : Matrix (Fin 3) (Fin 4) ℝ) x z)
        * S.indicator 1 z := by
  simp [badRandomizer, Measure.finsetSum_apply]

/-- The value of an indicator is `ENNReal.ofReal` of a real number in `[0, 1]`. -/
private lemma exists_indicator {Ω : Type*} (S : Set Ω) (z : Ω) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ S.indicator (1 : Ω → ℝ≥0∞) z = ENNReal.ofReal t := by
  by_cases h : z ∈ S
  · exact ⟨1, by norm_num, le_rfl, by simp [h]⟩
  · exact ⟨0, le_rfl, by norm_num, by simp [h]⟩

instance badRandomizer_isProbabilityMeasure (x : Fin 3) :
    IsProbabilityMeasure (badRandomizer x) := by
  constructor
  rw [badRandomizer_apply]
  fin_cases x <;>
  · simp only [Fin.sum_univ_four, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_one]
    · congr 1
      norm_num [Matrix.of_apply, Matrix.cons_val]
    all_goals norm_num [Matrix.of_apply, Matrix.cons_val]

/-- The randomizer is `log 4`-DP. -/
theorem badRandomizer_dp (x x' : Fin 3) (S : Set (Fin 4)) :
    badRandomizer x S ≤ 4 * badRandomizer x' S := by
  rw [badRandomizer_apply, badRandomizer_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  gcongr
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  fin_cases x <;> fin_cases x' <;> fin_cases z <;>
    norm_num [Matrix.of_apply, Matrix.cons_val]

/-- A mixture of the point masses at `2` and `3` is a probability measure. -/
private lemma isProbabilityMeasure_two_atoms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac (2 : Fin 4) + ENNReal.ofReal b • Measure.dirac 3) := by
  constructor
  simp [← ENNReal.ofReal_add ha hb, hab]

/-- The decomposition of Corollary 3.4 of the original paper with `r = 1 / 10`. -/
theorem badRandomizer_decomposition :
    ∃ Q₀ Q₁ Q Q' : Measure (Fin 4), IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q₁ ∧
      IsProbabilityMeasure Q ∧ IsProbabilityMeasure Q' ∧
      badRandomizer 0 = ENNReal.ofReal (4 / 10) • Q₀ + ENNReal.ofReal (1 / 10) • Q₁
        + ENNReal.ofReal (5 / 10) • Q ∧
      badRandomizer 1 = ENNReal.ofReal (1 / 10) • Q₀ + ENNReal.ofReal (4 / 10) • Q₁
        + ENNReal.ofReal (5 / 10) • Q ∧
      badRandomizer 2 = ENNReal.ofReal (1 / 10) • Q₀ + ENNReal.ofReal (1 / 10) • Q₁
        + ENNReal.ofReal (8 / 10) • Q' := by
  -- `Q₀`, `Q₁` are point masses; `Q`, `Q'` have two atoms
  refine ⟨Measure.dirac 0, Measure.dirac 1,
    ENNReal.ofReal (64 / 100) • Measure.dirac 2 + ENNReal.ofReal (36 / 100) • Measure.dirac 3,
    ENNReal.ofReal (1 / 10) • Measure.dirac 2 + ENNReal.ofReal (9 / 10) • Measure.dirac 3,
    inferInstance, inferInstance, isProbabilityMeasure_two_atoms (by norm_num) (by norm_num)
      (by norm_num), isProbabilityMeasure_two_atoms (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_⟩ <;>
  · simp only [badRandomizer, Fin.sum_univ_four, smul_add, smul_smul]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← add_assoc]
    norm_num [Matrix.of_apply, Matrix.cons_val]

/-- The two shuffled runs with the data sets `(0, 2)` and `(1, 2)`. -/
noncomputable def badRun (x : Fin 3) : Measure (Fin 2 → Fin 4) :=
  shuffleRun (m := 1) (fun _ d => Kernel.const _ (badRandomizer d)) ![x, 2]

/-- One step of a run with constant kernels, on a single point. -/
private lemma adaptiveRun_const_succ {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : ℕ → Measure Y) [∀ t, IsProbabilityMeasure (ν t)] (T : ℕ) (s : Fin (T + 1) → Y) :
    adaptiveRun (fun t => Kernel.const (Fin t → Y) (ν t)) (T + 1) {s}
      = adaptiveRun (fun t => Kernel.const (Fin t → Y) (ν t)) T {Fin.init s}
        * ν T {s (Fin.last T)} := by
  have hpre : (fun p : (Fin T → Y) × Y => (Fin.snoc p.1 p.2 : Fin (T + 1) → Y)) ⁻¹' {s}
      = {Fin.init s} ×ˢ {s (Fin.last T)} := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · rintro rfl
      simp
    · rintro ⟨rfl, rfl⟩
      exact Fin.snoc_init_self s
  rw [adaptiveRun, Measure.map_apply measurable_snoc (measurableSet_singleton s), hpre,
    Measure.compProd_const, Measure.prod_prod]

/-- A run with two constant kernels, on a single point. -/
private lemma adaptiveRun_const_two {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : ℕ → Measure Y) [∀ t, IsProbabilityMeasure (ν t)] (s : Fin 2 → Y) :
    adaptiveRun (fun t => Kernel.const (Fin t → Y) (ν t)) 2 {s} = ν 0 {s 0} * ν 1 {s 1} := by
  have h0 : adaptiveRun (fun t => Kernel.const (Fin t → Y) (ν t)) 0
      {Fin.init (Fin.init s)} = 1 := by
    rw [show ({Fin.init (Fin.init s)} : Set (Fin 0 → Y)) = univ from
      Set.eq_univ_of_forall fun x => Subsingleton.elim _ _]
    exact measure_univ
  rw [adaptiveRun_const_succ, adaptiveRun_const_succ, h0, one_mul]
  rfl

/-- The shuffled run of two users with data `x` and `y`, on a single pair of reports. -/
private lemma shuffleRun_two_singleton {𝒳 : Type*} (ν : 𝒳 → Measure (Fin 4))
    [∀ d, IsProbabilityMeasure (ν d)] (x y : 𝒳) (s : Fin 2 → Fin 4) :
    shuffleRun (m := 1) (fun _ d => Kernel.const _ (ν d)) ![x, y] {s}
      = 2⁻¹ * (ν x {s 0} * ν y {s 1} + ν y {s 0} * ν x {s 1}) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h (π : Equiv.Perm (Fin 2)) := adaptiveRun_const_two
    (fun t => ν ((![x, y] : Fin 2 → 𝒳) (π (Fin.ofNat 2 t)))) s
  simp only [shuffleRun, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  rw [hu, Finset.sum_pair hne, h, h]
  simp

/-- The true divergence is at least `23 / 500`. -/
theorem badRun_hockeyStick :
    ENNReal.ofReal (23 / 500) ≤ hockeyStick (Real.log 3) (badRun 0) (badRun 1) := by
  have hz (x : Fin 3) (z : Fin 4) : badRandomizer x {z} = ENNReal.ofReal
      ((!![4 / 10, 1 / 10, 32 / 100, 18 / 100;
        1 / 10, 4 / 10, 32 / 100, 18 / 100;
        1 / 10, 1 / 10, 8 / 100, 72 / 100] : Matrix (Fin 3) (Fin 4) ℝ) x z) := by
    rw [badRandomizer_apply, Finset.sum_eq_single z] <;> simp +contextual
  -- the event `{(0, 0), (0, 3), (3, 0)}`
  let S : Finset (Fin 2 → Fin 4) := {![0, 0], ![0, 3], ![3, 0]}
  have hS (x : Fin 3) : badRun x S
      = badRun x {![0, 0]} + (badRun x {![0, 3]} + badRun x {![3, 0]}) := by
    rw [← sum_measure_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h0 : badRun 0 S = ENNReal.ofReal (346 / 1000) := by
    rw [hS]
    simp only [badRun, shuffleRun_two_singleton, hz, h2]
    norm_num [Matrix.of_apply, Matrix.cons_val, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have h1 : badRun 1 S = ENNReal.ofReal (100 / 1000) := by
    rw [hS]
    simp only [badRun, shuffleRun_two_singleton, hz, h2]
    norm_num [Matrix.of_apply, Matrix.cons_val, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set (Fin 2 → Fin 4))
    (_ : MeasurableSet S) => badRun 0 S - ENNReal.ofReal (Real.exp (Real.log 3)) * badRun 1 S)
    (S : Set (Fin 2 → Fin 4)) S.measurableSet)
  rw [h0, h1, Real.exp_log (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- The claimed pair for `m = 1` on an event. -/
private lemma paramPair_one_apply (r w₁ w₂ : ℝ) (S : Set (ℕ × ℕ)) :
    paramPair r w₁ w₂ 1 S
      = ENNReal.ofReal (1 - 2 * r) * (ENNReal.ofReal w₁ * S.indicator 1 (1, 0)
          + ENNReal.ofReal w₂ * S.indicator 1 (0, 1)
          + ENNReal.ofReal (1 - w₁ - w₂) * S.indicator 1 (0, 0))
        + (ENNReal.ofReal r * (ENNReal.ofReal w₁ * S.indicator 1 (1, 1)
          + ENNReal.ofReal w₂ * S.indicator 1 (0, 2)
          + ENNReal.ofReal (1 - w₁ - w₂) * S.indicator 1 (0, 1))
        + ENNReal.ofReal r * (ENNReal.ofReal w₁ * S.indicator 1 (2, 0)
          + ENNReal.ofReal w₂ * S.indicator 1 (1, 1)
          + ENNReal.ofReal (1 - w₁ - w₂) * S.indicator 1 (1, 0))) := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hr : 2 * r * (1 / 2) = r := by ring
  simp only [paramPair, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  norm_num [hr]

/-- The claimed bound is at most `1 / 100`. -/
theorem paramClone_hockeyStick :
    hockeyStick (Real.log 3) (paramCloneP 4 (1 / 10) 1) (paramCloneQ 4 (1 / 10) 1)
      ≤ ENNReal.ofReal (1 / 100) := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S _
  rw [Real.exp_log (by norm_num), paramCloneP, paramCloneQ, paramPair_one_apply,
    paramPair_one_apply]
  obtain ⟨a, ha, ha', hae⟩ := exists_indicator S (1, 0)
  obtain ⟨b, hb, hb', hbe⟩ := exists_indicator S (0, 1)
  obtain ⟨c, hc, hc', hce⟩ := exists_indicator S (0, 0)
  obtain ⟨d, hd, hd', hde⟩ := exists_indicator S (1, 1)
  obtain ⟨e, he, he', hee⟩ := exists_indicator S (0, 2)
  obtain ⟨f, hf, hf', hfe⟩ := exists_indicator S (2, 0)
  rw [hae, hbe, hce, hde, hee, hfe]
  norm_num only
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **The parametrised clone bound is false.** -/
theorem not_parametrised_clone :
    ¬ Dominates (paramCloneP 4 (1 / 10) 1) (paramCloneQ 4 (1 / 10) 1) (badRun 0) (badRun 1) := by
  intro h
  have h1 := (badRun_hockeyStick.trans (h (Real.log 3))).trans paramClone_hockeyStick
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-! ### Randomized response -/

/-- Randomized response on four values with `e^ε₀ = 4`. -/
noncomputable def rr4 : Fin 4 → Measure (Fin 4) := fun x =>
  ∑ z, ENNReal.ofReal (if z = x then 4 / 7 else 1 / 7) • Measure.dirac z

/-- The value of `rr4` on an event. -/
private lemma rr4_apply (x : Fin 4) (S : Set (Fin 4)) :
    rr4 x S = ∑ z, ENNReal.ofReal (if z = x then 4 / 7 else 1 / 7) * S.indicator 1 z := by
  simp [rr4, Measure.finsetSum_apply]

/-- The value of `rr4` on a point. -/
private lemma rr4_singleton (x z : Fin 4) :
    rr4 x {z} = ENNReal.ofReal (if z = x then 4 / 7 else 1 / 7) := by
  rw [rr4_apply, Finset.sum_eq_single z] <;> simp +contextual

instance rr4_isProbabilityMeasure (x : Fin 4) : IsProbabilityMeasure (rr4 x) := by
  constructor
  rw [rr4_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity, ← ENNReal.ofReal_one]
  congr 1
  rw [Fin.sum_univ_four]
  fin_cases x <;> simp <;> norm_num

/-- Randomized response is `log 4`-DP. -/
theorem rr4_dp (x x' : Fin 4) (S : Set (Fin 4)) : rr4 x S ≤ 4 * rr4 x' S := by
  rw [rr4_apply, rr4_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  gcongr
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs <;> norm_num

/-- The decomposition of Corollary 3.4 of the original paper for the data `0`, `1` and the other
user's data `2`, with `r = 1 / 7`. -/
theorem rr4_decomposition :
    ∃ Q₀ Q₁ Q Q' : Measure (Fin 4), IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q₁ ∧
      IsProbabilityMeasure Q ∧ IsProbabilityMeasure Q' ∧
      rr4 0 = ENNReal.ofReal (4 / 7) • Q₀ + ENNReal.ofReal (1 / 7) • Q₁
        + ENNReal.ofReal (2 / 7) • Q ∧
      rr4 1 = ENNReal.ofReal (1 / 7) • Q₀ + ENNReal.ofReal (4 / 7) • Q₁
        + ENNReal.ofReal (2 / 7) • Q ∧
      rr4 2 = ENNReal.ofReal (1 / 7) • Q₀ + ENNReal.ofReal (1 / 7) • Q₁
        + ENNReal.ofReal (5 / 7) • Q' := by
  refine ⟨Measure.dirac 0, Measure.dirac 1,
    ENNReal.ofReal (1 / 2) • Measure.dirac 2 + ENNReal.ofReal (1 / 2) • Measure.dirac 3,
    ENNReal.ofReal (4 / 5) • Measure.dirac 2 + ENNReal.ofReal (1 / 5) • Measure.dirac 3,
    inferInstance, inferInstance, isProbabilityMeasure_two_atoms (by norm_num) (by norm_num)
      (by norm_num), isProbabilityMeasure_two_atoms (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_⟩ <;>
  · simp (disch := positivity) only [rr4, Fin.sum_univ_four, smul_add, smul_smul,
      ← ENNReal.ofReal_mul, ← add_assoc]
    norm_num [Fin.ext_iff]

/-- The two shuffled runs of randomized response with the data sets `(0, 2)` and `(1, 2)`. -/
noncomputable def rr4Run (x : Fin 4) : Measure (Fin 2 → Fin 4) :=
  shuffleRun (m := 1) (fun _ d => Kernel.const _ (rr4 d)) ![x, 2]

/-- The true divergence for randomized response is at least `3 / 49`. -/
theorem rr4Run_hockeyStick :
    ENNReal.ofReal (3 / 49) ≤ hockeyStick (Real.log 3) (rr4Run 0) (rr4Run 1) := by
  -- the event `{(0, 0), (0, 2), (2, 0)}`
  let S : Finset (Fin 2 → Fin 4) := {![0, 0], ![0, 2], ![2, 0]}
  have hS (x : Fin 4) : rr4Run x S
      = rr4Run x {![0, 0]} + (rr4Run x {![0, 2]} + rr4Run x {![2, 0]}) := by
    rw [← sum_measure_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h0 : rr4Run 0 S = ENNReal.ofReal (3 / 7) := by
    rw [hS]
    simp only [rr4Run, shuffleRun_two_singleton, rr4_singleton, h2]
    norm_num [Fin.ext_iff, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have h1 : rr4Run 1 S = ENNReal.ofReal (6 / 49) := by
    rw [hS]
    simp only [rr4Run, shuffleRun_two_singleton, rr4_singleton, h2]
    norm_num [Fin.ext_iff, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set (Fin 2 → Fin 4))
    (_ : MeasurableSet S) => rr4Run 0 S - ENNReal.ofReal (Real.exp (Real.log 3)) * rr4Run 1 S)
    (S : Set (Fin 2 → Fin 4)) S.measurableSet)
  rw [h0, h1, Real.exp_log (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-- The claimed bound for randomized response is at most `2 / 49`. -/
theorem paramClone_rr4_hockeyStick :
    hockeyStick (Real.log 3) (paramCloneP 4 (1 / 7) 1) (paramCloneQ 4 (1 / 7) 1)
      ≤ ENNReal.ofReal (2 / 49) := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S _
  rw [Real.exp_log (by norm_num), paramCloneP, paramCloneQ, paramPair_one_apply,
    paramPair_one_apply]
  obtain ⟨a, ha, ha', hae⟩ := exists_indicator S (1, 0)
  obtain ⟨b, hb, hb', hbe⟩ := exists_indicator S (0, 1)
  obtain ⟨c, hc, hc', hce⟩ := exists_indicator S (0, 0)
  obtain ⟨d, hd, hd', hde⟩ := exists_indicator S (1, 1)
  obtain ⟨e, he, he', hee⟩ := exists_indicator S (0, 2)
  obtain ⟨f, hf, hf', hfe⟩ := exists_indicator S (2, 0)
  rw [hae, hbe, hce, hde, hee, hfe]
  norm_num only
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

/-- **The parametrised clone bound is false for randomized response.** -/
theorem not_parametrised_clone_rr4 :
    ¬ Dominates (paramCloneP 4 (1 / 7) 1) (paramCloneQ 4 (1 / 7) 1) (rr4Run 0) (rr4Run 1) := by
  intro h
  have h1 := (rr4Run_hockeyStick.trans (h (Real.log 3))).trans paramClone_rr4_hockeyStick
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

end DPLean
