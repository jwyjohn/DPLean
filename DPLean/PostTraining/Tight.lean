import DPLean.PostTraining.Coverage
import DPLean.PostTraining.Pate
import DPLean.PostTraining.Pipeline
import DPLean.PostTraining.Tradeoff
import DPLean.Core.GaussianTight
import DPLean.Core.PureTight

/-!
# Post-training DP: the main bounds are the best possible

This file shows that upper bounds of `Coverage.lean`, `Pate.lean`, `Pipeline.lean`
and `Tradeoff.lean` are reached. For pipelines, this file covers pure DP only (`δ = 0`).
With positive `δ` values the sum of the `δ` of `pipeline_touched` is not the best value;
the best one is `1 - ∏ (1 - δ_s)` (`Core/ApproxTight.lean`).

* **Coverage** (`coverage_chain_exact`). One record `(input, label)` of two bits.
  Randomized response on the input bit with `ε_X` and on the label bit with `ε_L`
  (`rrRecord`) is label-only DP with exactly `ε_L`, input-only DP with exactly `ε_X`,
  and full-record DP with exactly `ε_X + ε_L`. So the sum in `full_of_label_input_pure`
  cannot be made smaller.
* **PATE with Gaussian noise.** `pate_gdp_iff`: if an adjacent pair changes the
  aggregate by exactly `τ Δ₁`, the mechanism of `pate_gdp` is `μ`-GDP if and only if
  `τ Δ₁ / σ ≤ μ`. `pate_gdp_exact` and `pate_approx_exact` apply this to the data of
  `pate_spread_tight`. `pate_gdp_spread_exact`: for each split and each group there is a
  teacher ensemble whose best group-level GDP parameter is exactly `spread / σ`.
* **Pipelines** (`pipeline_both_exact`, `pipeline_first_exact`). A two-stage pipeline
  with randomized response `ε₁` on record 0 and `ε₂` on record 1. The group of both
  records has the exact cost `ε₁ + ε₂`, the group of record 0 has the exact cost `ε₁`.
  These are the `ε` sums of `pipeline_touched` (`rrPipeline_touched_sum`), for pure DP.
* **Round-robin** (`roundRobin_load_spread_exact`). If `n ∣ T`, the round-robin split
  has the smallest load bound `T / n` and `spread × load = T`. So the bound
  `card_le_spread_mul_load` is an equality for this split.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace DPLean.PostTraining

/-- The probability of the true bit `b'`, from the probability under the bit `b`: the
factor is `e^ε` if the bits differ and `1` otherwise. -/
private theorem rr_self_eq (ε : ℝ) (b b' : Bool) :
    rr ε b' {b'} = ENNReal.ofReal (Real.exp (if b = b' then 0 else ε)) * rr ε b {b'} := by
  simp only [rr_singleton]
  by_cases hb : b = b'
  · simp [hb]
  · simp only [hb, ↓reduceIte, Ne.symm hb]
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le, mul_one_div]

/-- Randomized response gives each outcome a positive probability. -/
private theorem rr_singleton_ne_zero (ε : ℝ) (b a : Bool) : rr ε b {a} ≠ 0 := by
  rw [rr_singleton]
  split_ifs <;> simp <;> positivity

/-- Each measure is `0`-pure DP close to itself. -/
private theorem pureDP_zero_refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    Indist (Curve.pureDP 0) P P := by
  rw [Curve.pureDP, Curve.approx_zero_zero]; exact Indist.refl _

/-! ### Products of two randomized responses -/

/-- Upper bound for a measure on `Bool × Bool` whose singletons are products of two
randomized responses. -/
private theorem prodRR_indist {ε₁ ε₂ c₁ c₂ : ℝ} {M M' : Measure (Bool × Bool)}
    {x x' y y' : Bool} (hM : ∀ a b, M {(a, b)} = rr ε₁ x {a} * rr ε₂ y {b})
    (hM' : ∀ a b, M' {(a, b)} = rr ε₁ x' {a} * rr ε₂ y' {b})
    (h1 : Indist (Curve.pureDP c₁) (rr ε₁ x) (rr ε₁ x'))
    (h2 : Indist (Curve.pureDP c₂) (rr ε₂ y) (rr ε₂ y')) :
    Indist (Curve.pureDP (c₁ + c₂)) M M' := by
  apply indist_pureDP_of_singleton
  rintro ⟨a, b⟩
  rw [hM, hM']
  calc rr ε₁ x' {a} * rr ε₂ y' {b}
      ≤ (ENNReal.ofReal (Real.exp c₁) * rr ε₁ x {a}) *
          (ENNReal.ofReal (Real.exp c₂) * rr ε₂ y {b}) :=
        mul_le_mul' (h1.pureDP_singleton a) (h2.pureDP_singleton b)
    _ = ENNReal.ofReal (Real.exp (c₁ + c₂)) * (rr ε₁ x {a} * rr ε₂ y {b}) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ring

/-- Lower bound for the same measures: the parameter is at least the sum of the
parameters of the bits that differ. -/
private theorem prodRR_lower {ε₁ ε₂ ε : ℝ} {M M' : Measure (Bool × Bool)}
    {x x' y y' : Bool} (hM : ∀ a b, M {(a, b)} = rr ε₁ x {a} * rr ε₂ y {b})
    (hM' : ∀ a b, M' {(a, b)} = rr ε₁ x' {a} * rr ε₂ y' {b})
    (h : Indist (Curve.pureDP ε) M M') :
    (if x = x' then 0 else ε₁) + (if y = y' then 0 else ε₂) ≤ ε := by
  have hb := h.pureDP_singleton (x', y')
  rw [hM, hM', rr_self_eq ε₁ x x', rr_self_eq ε₂ y y'] at hb
  have hR0 : rr ε₁ x {x'} * rr ε₂ y {y'} ≠ 0 :=
    mul_ne_zero (rr_singleton_ne_zero _ _ _) (rr_singleton_ne_zero _ _ _)
  have hRt : rr ε₁ x {x'} * rr ε₂ y {y'} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hb' : ENNReal.ofReal (Real.exp ((if x = x' then 0 else ε₁) +
      (if y = y' then 0 else ε₂))) * (rr ε₁ x {x'} * rr ε₂ y {y'}) ≤
      ENNReal.ofReal (Real.exp ε) * (rr ε₁ x {x'} * rr ε₂ y {y'}) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    calc _ = _ := by ring
      _ ≤ _ := hb
  have := (ENNReal.mul_le_mul_iff_left hR0 hRt).1 hb'
  rwa [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at this

/-! ### Coverage: the chain rule is exact -/

/-- Randomized response on the input bit with `εX` and, independently, on the label
bit with `εL`, for one record `(input, label)`. The output is the pair of reported
bits. -/
noncomputable def rrRecord (εX εL : ℝ) (D : Unit → Bool × Bool) : Measure (Bool × Bool) :=
  (rr εX (D ()).1).prod (rr εL (D ()).2)

/-- The probability of one output pair is the product of the two randomized responses. -/
theorem rrRecord_singleton (εX εL : ℝ) (D : Unit → Bool × Bool) (a b : Bool) :
    rrRecord εX εL D {(a, b)} = rr εX (D ()).1 {a} * rr εL (D ()).2 {b} := by
  rw [rrRecord, ← Set.singleton_prod_singleton, Measure.prod_prod]

/-- Each two data sets of one record are adjacent at record level. -/
private theorem adj_unit {r : RecRel (fun _ : Unit => Bool × Bool)} {D D' : Unit → Bool × Bool}
    (h : r () (D ()) (D' ())) : (Grouping.record Unit).Adj r D D' :=
  ⟨(), fun _ => h, fun _ hi => (hi rfl).elim⟩

/-- **The coverage chain rule is exact.** Let `0 ≤ ε_X` and `0 ≤ ε_L`. For one record
`(input, label)` and randomized response on each bit (`rrRecord ε_X ε_L`):

* it is `ε`-pure DP for label-only changes if and only if `ε_L ≤ ε`;
* it is `ε`-pure DP for input-only changes if and only if `ε_X ≤ ε`;
* it is `ε`-pure DP for full-record changes if and only if `ε_X + ε_L ≤ ε`.

So the parameter `ε_X + ε_L` of `full_of_label_input_pure` is reached. The upper bound
of the third item comes from `full_of_label_input_pure`. -/
theorem coverage_chain_exact {εX εL : ℝ} (hX : 0 ≤ εX) (hL : 0 ≤ εL) (ε : ℝ) :
    (DP ((Grouping.record Unit).Adj
        (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.pureDP ε) (rrRecord εX εL) ↔ εL ≤ ε) ∧
    (DP ((Grouping.record Unit).Adj
        (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
        (Curve.pureDP ε) (rrRecord εX εL) ↔ εX ≤ ε) ∧
    (DP ((Grouping.record Unit).Adj (RecRel.replace (α := fun _ : Unit => Bool × Bool)))
        (Curve.pureDP ε) (rrRecord εX εL) ↔ εX + εL ≤ ε) := by
  have hs := rrRecord_singleton εX εL
  -- the label-only and input-only guarantees
  have hLab : DP ((Grouping.record Unit).Adj
      (RecRel.labelOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.pureDP εL) (rrRecord εX εL) := by
    rintro D D' ⟨u, hall, -⟩
    have hx : (D ()).1 = (D' ()).1 := hall ()
    have := prodRR_indist (hs D) (hs D') (by rw [← hx]; exact pureDP_zero_refl _)
      (rr_indist hL _ _)
    rwa [zero_add] at this
  have hInp : DP ((Grouping.record Unit).Adj
      (RecRel.inputOnly (X := fun _ : Unit => Bool) (Y := fun _ : Unit => Bool)))
      (Curve.pureDP εX) (rrRecord εX εL) := by
    rintro D D' ⟨u, hall, -⟩
    have hy : (D ()).2 = (D' ()).2 := hall ()
    have := prodRR_indist (hs D) (hs D') (rr_indist hX _ _)
      (by rw [← hy]; exact pureDP_zero_refl _)
    rwa [add_zero] at this
  refine ⟨⟨fun h => ?_, fun h => hLab.mono (Curve.approx_mono h le_rfl)⟩,
    ⟨fun h => ?_, fun h => hInp.mono (Curve.approx_mono h le_rfl)⟩,
    ⟨fun h => ?_, fun h => (full_of_label_input_pure _ hLab hInp).mono
      (Curve.approx_mono h le_rfl)⟩⟩
  · have := prodRR_lower (hs fun _ => (false, false)) (hs fun _ => (false, true))
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (false, true)) rfl))
    simpa using this
  · have := prodRR_lower (hs fun _ => (false, false)) (hs fun _ => (true, false))
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (true, false)) rfl))
    simpa using this
  · have := prodRR_lower (hs fun _ => (false, false)) (hs fun _ => (true, true))
      (h (adj_unit (D := fun _ => (false, false)) (D' := fun _ => (true, true)) trivial))
    simpa using this

section PateGeneral

variable {ι : Type*} {U : Type*} {K : Type*} [Fintype K] {α : ι → Type*} {Cls : Type*}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### PATE with Gaussian noise: the parameter is exact -/

/-- **PATE with Gaussian noise: equivalence.** Take the hypotheses of `pate_gdp`. If
`0 < τ Δ₁` and some adjacent pair changes the aggregate by exactly `τ Δ₁`, the mechanism
of `pate_gdp` is `μ`-GDP if and only if `τ Δ₁ / σ ≤ μ`.

Without the pair hypothesis the bound of `pate_gdp` can be too large: the best parameter
is the exact sensitivity divided by `σ` (`gaussian_mechanism_gdp_iff`), and the exact
sensitivity can be smaller than `τ Δ₁`. -/
theorem pate_gdp_iff (G : Grouping ι U) (r : RecRel α) (π : ι → K)
    (vote : K → (∀ i, α i) → Cls) (hread : ∀ k, ReadsOnly (block π k) (vote k)) (h : Cls → E)
    {Δ₁ : ℝ} (hΔ0 : 0 ≤ Δ₁) (hΔ : ∀ c c', ‖h c - h c'‖ ≤ Δ₁) {τ : ℕ}
    (hτ : ∀ u, ∃ S : Finset K, S.card ≤ τ ∧ ∀ i, G.mem i u → π i ∈ S) {σ : ℝ} (hσ : 0 < σ)
    (hpos : 0 < τ * Δ₁)
    (hatt : ∃ D D', G.Adj r D D' ∧ dist (pateAgg vote h D) (pateAgg vote h D') = τ * Δ₁)
    (μ : ℝ) :
    DP (G.Adj r) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg vote h)) ↔ τ * Δ₁ / σ ≤ μ :=
  gaussian_mechanism_gdp_iff hσ hpos (pate_sens G r π vote hread h hΔ0 hΔ hτ) hatt

end PateGeneral

/-- **PATE with Gaussian noise, the data of `pate_spread_tight`.** `τ > 0` teachers, one
bit record for each teacher, one group with all records, and teacher `k` votes its own
bit (`Δ₁ = 1`). The noisy aggregate is `μ`-GDP for the group if and only if
`τ / σ ≤ μ`. This is the parameter `τ Δ₁ / σ` of `pate_gdp`. -/
theorem pate_gdp_exact (τ : ℕ) (hτ : 0 < τ) {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    DP ((Grouping.ofFun fun _ : Fin τ => ()).Adj (RecRel.replace (α := fun _ : Fin τ => Bool)))
        (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
            (fun b : Bool => if b then (1 : ℝ) else 0))) ↔ (τ : ℝ) / σ ≤ μ := by
  have hiff := pate_gdp_iff (Grouping.ofFun fun _ : Fin τ => ())
    (RecRel.replace (α := fun _ : Fin τ => Bool)) id (fun k D => D k)
    (fun k D D' hD => hD k rfl) (fun b : Bool => if b then (1 : ℝ) else 0) zero_le_one
    (by intro c c'; cases c <;> cases c' <;> norm_num) (τ := τ)
    (fun _ => ⟨Finset.univ, by simp, fun i _ => Finset.mem_univ _⟩) hσ
    (by rw [mul_one]; exact_mod_cast hτ)
    ⟨fun _ => false, fun _ => true, ⟨(), fun _ => trivial, fun i hi => (hi rfl).elim⟩,
      by rw [pate_spread_tight, mul_one]⟩ μ
  rwa [mul_one] at hiff

/-- **PATE with Gaussian noise, `(ε, δ)` form.** For the data of `pate_gdp_exact` and
`ε ≥ 0`, the noisy aggregate is `(ε, δ)`-DP for the group if and only if
`deltaGauss ε (τ / σ) ≤ δ`. -/
theorem pate_approx_exact (τ : ℕ) (hτ : 0 < τ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 ≤ ε)
    (δ : ℝ≥0∞) :
    DP ((Grouping.ofFun fun _ : Fin τ => ()).Adj (RecRel.replace (α := fun _ : Fin τ => Bool)))
        (Curve.approx ε δ)
        ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg (K := Fin τ) (α := fun _ : Fin τ => Bool) (fun k D => D k)
            (fun b : Bool => if b then (1 : ℝ) else 0))) ↔ deltaGauss ε ((τ : ℝ) / σ) ≤ δ := by
  have hsens := pate_sens (Grouping.ofFun fun _ : Fin τ => ())
    (RecRel.replace (α := fun _ : Fin τ => Bool)) id (fun k D => D k)
    (fun k D D' hD => hD k rfl) (fun b : Bool => if b then (1 : ℝ) else 0) zero_le_one
    (by intro c c'; cases c <;> cases c' <;> norm_num) (τ := τ)
    (fun _ => ⟨Finset.univ, by simp, fun i _ => Finset.mem_univ _⟩)
  rw [mul_one] at hsens
  exact gaussian_mechanism_approx_iff hσ (by exact_mod_cast hτ) hsens
    ⟨fun _ => false, fun _ => true, ⟨(), fun _ => trivial, fun i hi => (hi rfl).elim⟩,
      pate_spread_tight τ⟩ hε

section PateSplit

variable {ι : Type*} {K : Type*} [Fintype K] [DecidableEq K]

/-- **For each split, the spread is the exact factor.** Let `π` be a split and `R` a
nonempty group of records. There is a teacher ensemble (teacher `k` reads only block `k`)
with these properties. Its aggregate with Gaussian noise `σ` is `(1 / σ)`-GDP at
record level. For the grouping with the single group `R`, it is `μ`-GDP if and only if
`spread / σ ≤ μ`, where `spread` is the number of blocks that hold a record of `R`. So the
factor `τ` of `pate_gdp` cannot be made smaller than the spread. -/
theorem pate_gdp_spread_exact (π : ι → K) (R : Finset ι) (hR : R.Nonempty) {σ : ℝ}
    (hσ : 0 < σ) :
    ∃ vote : K → (ι → Bool) → Bool,
      (∀ k, ReadsOnly (α := fun _ : ι => Bool) (block π k) (vote k)) ∧
      DP ((Grouping.record ι).Adj (RecRel.replace (α := fun _ : ι => Bool)))
        (Curve.gdp (1 / σ))
        ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
          (pateAgg (α := fun _ : ι => Bool) vote fun b : Bool => if b then (1 : ℝ) else 0)) ∧
      ∀ μ : ℝ,
        DP ((Grouping.ofSets fun i : ι => {_u : Unit | i ∈ R}).Adj
            (RecRel.replace (α := fun _ : ι => Bool))) (Curve.gdp μ)
          ((ShiftNoise.ofGDP (isoGaussian ℝ σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech
            (pateAgg (α := fun _ : ι => Bool) vote fun b : Bool => if b then (1 : ℝ) else 0)) ↔
          ((R.image π).card : ℝ) / σ ≤ μ := by
  classical
  obtain ⟨vote, hread, hs1, D, D', hD, hdist⟩ := pate_sens_lower π R
  refine ⟨vote, hread, gaussian_mechanism_gdp_iso hσ hs1, fun μ => ?_⟩
  have hiff := pate_gdp_iff (Grouping.ofSets fun i : ι => {_u : Unit | i ∈ R})
    (RecRel.replace (α := fun _ : ι => Bool)) π vote hread
    (fun b : Bool => if b then (1 : ℝ) else 0) zero_le_one
    (by intro c c'; cases c <;> cases c' <;> norm_num) (τ := (R.image π).card)
    (fun _ => ⟨R.image π, le_rfl, fun i hi => Finset.mem_image_of_mem π (by simpa using hi)⟩)
    hσ (by rw [mul_one]; exact_mod_cast (hR.image π).card_pos)
    ⟨D, D', ⟨(), fun _ => trivial, fun i hi => hD i fun hiR => hi (by simpa using hiR)⟩,
      by rw [hdist, mul_one]⟩ μ
  rwa [mul_one] at hiff

end PateSplit

/-! ### Round-robin: load × spread is reached -/

/-- **Round-robin reaches `load × spread = T`.** Let `0 < n` and `n ∣ T`. The round-robin
split `j ↦ (o + j) % n` of the `T` records `0, ..., T - 1`:

* puts at most `T / n` records in each block;
* has spread times `T / n` equal to `T`;
* a number `L` bounds all loads if and only if `T / n ≤ L`.

So `card_le_spread_mul_load` is an equality for this split and its best load bound. -/
theorem roundRobin_load_spread_exact {n T : ℕ} (hn : 0 < n) (hdvd : n ∣ T) (o : ℕ) :
    (∀ k, ((range T).filter fun j => (o + j) % n = k).card ≤ T / n) ∧
      ((range T).image fun j => (o + j) % n).card * (T / n) = T ∧
      ∀ L : ℕ, (∀ k, ((range T).filter fun j => (o + j) % n = k).card ≤ L) ↔ T / n ≤ L := by
  have hceil : (T + n - 1) / n = T / n := by
    obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.add_sub_assoc hn, Nat.mul_add_div hn, Nat.mul_div_cancel_left _ hn,
      Nat.div_eq_of_lt (by omega), add_zero]
  have hload : ∀ k, ((range T).filter fun j => (o + j) % n = k).card ≤ T / n := fun k =>
    hceil ▸ card_roundRobin_le n T o k hn
  have hspread := roundRobin_spread hn T o
  have hprod : ((range T).image fun j => (o + j) % n).card * (T / n) = T := by
    rw [hspread]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · rw [min_eq_left (Nat.le_of_dvd hT hdvd)]; exact Nat.mul_div_cancel' hdvd
  refine ⟨hload, hprod, fun L => ⟨fun hL => ?_, fun hL k => (hload k).trans hL⟩⟩
  have h := card_le_spread_mul_load (range T) (fun j => (o + j) % n) hL
  rw [card_range, hspread] at h
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [min_eq_left (Nat.le_of_dvd hT hdvd)] at h
    exact Nat.div_le_of_le_mul h

/-! ### Pipelines: the sum over the touched stages is reached -/

/-- Stage 1: randomized response with `ε₁` on record `0`. The result is the first bit
of the state. The second bit stays. The stage reads only record `0`. -/
noncomputable def rrStageFst (ε₁ : ℝ) :
    DataStage (fun _ : Fin 2 => Bool) (Bool × Bool) (ℝ × ℝ≥0∞) where
  reads := {0}
  kernel D := Kernel.ofFunOfCountable fun ω => (rr ε₁ (D 0)).map fun a => (a, ω.2)
  markov D := ⟨fun ω => by simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩
  readsOnly D D' h := by simp only; rw [h 0 rfl]
  θ := (ε₁, 0)

/-- Stage 2: randomized response with `ε₂` on record `1`. The result is the second bit
of the state. The first bit stays. The stage reads only record `1`. -/
noncomputable def rrStageSnd (ε₂ : ℝ) :
    DataStage (fun _ : Fin 2 => Bool) (Bool × Bool) (ℝ × ℝ≥0∞) where
  reads := {1}
  kernel D := Kernel.ofFunOfCountable fun ω => (rr ε₂ (D 1)).map fun b => (ω.1, b)
  markov D := ⟨fun ω => by simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩
  readsOnly D D' h := by simp only; rw [h 1 rfl]
  θ := (ε₂, 0)

/-- From the start state `(false, false)`, the final state of the two stages is the
pair of the two independent randomized responses. -/
theorem rrPipeline_singleton (ε₁ ε₂ : ℝ) (D : Fin 2 → Bool) (a b : Bool) :
    runPipeline (Measure.dirac (false, false)) [rrStageFst ε₁, rrStageSnd ε₂] D {(a, b)} =
      rr ε₁ (D 0) {a} * rr ε₂ (D 1) {b} := by
  simp only [runPipeline, List.map_cons, List.map_nil, runStages_cons, runStages_nil]
  rw [Measure.dirac_bind (Kernel.measurable _), Measure.bind_apply (measurableSet_singleton _)
    (Kernel.aemeasurable _)]
  simp only [rrStageFst, rrStageSnd, Kernel.ofFunOfCountable, Kernel.coe_mk]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have hpt : ∀ a' : Bool, ((rr ε₂ (D 1)).map fun b' => (a', b')) {(a, b)} =
      ({a} : Set Bool).indicator (fun _ => rr ε₂ (D 1) {b}) a' := by
    intro a'
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    by_cases h : a' = a
    · subst h; simp [Set.preimage]
    · simp [h, Set.preimage]
  simp only [hpt]
  rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]


/-- The sums of `pipeline_touched` for the two stages. The group of both records
touches both stages (sum `ε₁ + ε₂`). The group of record `0` touches stage 1 only
(sum `ε₁`). The `δ` sums are `0`. -/
theorem rrPipeline_touched_sum (ε₁ ε₂ : ℝ) :
    ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [rrStageFst ε₁, rrStageSnd ε₂]).map (·.θ.1)).sum = ε₁ + ε₂ ∧
      ((touchedStages (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}) ()
        [rrStageFst ε₁, rrStageSnd ε₂]).map (·.θ.1)).sum = ε₁ ∧
      ((touchedStages (Grouping.ofFun fun _ : Fin 2 => ()) ()
        [rrStageFst ε₁, rrStageSnd ε₂]).map (·.θ.2)).sum = 0 ∧
      ((touchedStages (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}) ()
        [rrStageFst ε₁, rrStageSnd ε₂]).map (·.θ.2)).sum = 0 := by
  simp [touchedStages, Touches, rrStageFst, rrStageSnd]

/-- Each of the two stages is `(ε_s, 0)`-DP for each grouping, from each state. This
is the stage hypothesis of `pipeline_touched`. -/
theorem rrStages_dp {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) {U : Type*}
    (G : Grouping (Fin 2) U) :
    ∀ s ∈ [rrStageFst ε₁, rrStageSnd ε₂], ∀ D D',
      G.Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)) D D' → ∀ ω,
      Indist (Curve.approx s.θ.1 s.θ.2) (s.kernel D ω) (s.kernel D' ω) := by
  intro s hs D D' _ ω
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [rrStageFst, Kernel.ofFunOfCountable, Kernel.coe_mk]
    exact (rr_indist h₁ _ _).map (measurable_of_countable _)
  · simp only [rrStageSnd, Kernel.ofFunOfCountable, Kernel.coe_mk]
    exact (rr_indist h₂ _ _).map (measurable_of_countable _)

/-- **The group of both records pays `ε₁ + ε₂` exactly.** For `0 ≤ ε₁` and `0 ≤ ε₂`,
the two-stage pipeline is `ε`-pure DP for the group of both records if and only if
`ε₁ + ε₂ ≤ ε`. The upper bound is `pipeline_touched`. -/
theorem pipeline_both_exact {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (ε : ℝ) :
    DP ((Grouping.ofFun fun _ : Fin 2 => ()).Adj (RecRel.replace (α := fun _ : Fin 2 => Bool)))
        (Curve.pureDP ε)
        (runPipeline (Measure.dirac (false, false)) [rrStageFst ε₁, rrStageSnd ε₂]) ↔
      ε₁ + ε₂ ≤ ε := by
  have hs := rrPipeline_singleton ε₁ ε₂
  constructor
  · intro h
    have hadj : (Grouping.ofFun fun _ : Fin 2 => ()).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool)) (fun _ => false) (fun _ => true) :=
      ⟨(), fun _ => trivial, fun i hi => (hi rfl).elim⟩
    have := prodRR_lower (hs _) (hs _) (h hadj)
    simpa using this
  · -- the upper bound is `pipeline_touched`
    rintro h D D' ⟨⟨⟩, hr, hD⟩
    have := pipeline_touched _ _ _ (rrStages_dp h₁ h₂ _) (Measure.dirac (false, false)) () hr hD
    rw [(rrPipeline_touched_sum ε₁ ε₂).1, (rrPipeline_touched_sum ε₁ ε₂).2.2.1] at this
    exact this.mono (Curve.approx_mono h le_rfl)

/-- **The group of record `0` pays `ε₁` exactly.** For `0 ≤ ε₁`, the two-stage pipeline
is `ε`-pure DP for the grouping whose only group is record `0` if and only if
`ε₁ ≤ ε`. -/
theorem pipeline_first_exact {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (ε : ℝ) :
    DP ((Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool))) (Curve.pureDP ε)
        (runPipeline (Measure.dirac (false, false)) [rrStageFst ε₁, rrStageSnd ε₂]) ↔
      ε₁ ≤ ε := by
  have hs := rrPipeline_singleton ε₁ ε₂
  constructor
  · intro h
    have hadj : (Grouping.ofSets fun i : Fin 2 => {_u : Unit | i = 0}).Adj
        (RecRel.replace (α := fun _ : Fin 2 => Bool)) (fun _ => false) (fun i => decide (i = 0)) :=
      ⟨(), fun _ => trivial, fun i hi => by simp_all⟩
    have := prodRR_lower (hs _) (hs _) (h hadj)
    simpa using this
  · -- stage 2 reads only record 1, which is outside the group
    rintro h D D' ⟨u, -, hout⟩
    have h1 : D 1 = D' 1 := hout 1 (by simp)
    have := prodRR_indist (hs D) (hs D') (rr_indist h₁ _ _)
      (by rw [← h1]; exact pureDP_zero_refl _)
    rw [add_zero] at this
    exact this.mono (Curve.approx_mono h le_rfl)

end DPLean.PostTraining
