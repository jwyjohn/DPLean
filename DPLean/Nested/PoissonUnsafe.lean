import DPLean.Nested.FixedBatch

/-!
# The accounting of Poisson sampling is not valid for fixed batches with zero-out adjacency

With Poisson sampling and zero-out adjacency, the contributions of the other records are common to
the two data sets, and one can remove them. The result is the scalar pair
`((1 - q) N(0, σ²) + q N(C, σ²), N(0, σ²))`. With a fixed batch size this step is not valid: the other
records in the batch depend on the participation of the changed record.

`poisson_pair_lt_fixedBatch` shows that the Poisson pair with `q = b / n` is too small for each
`ε > 0`, each batch size `0 < b < n`, each noise and each clipping norm, for one step. So the Poisson
pair is not a valid bound for fixed batches with this adjacency.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean

open private hockeyStick_mixStep_lt from DPLean.Nested.TwoMixture
open private mixStep_zero from DPLean.Nested.ThreeNorm

/-- The scalar pair `(a, 0)` has a smaller divergence than `(2 a, a)`, for each `ε > 0`. -/
theorem hockeyStick_one_zero_lt_two_one {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) :
    hockeyStick ε (mixStep (ENNReal.ofReal q) 1 a) (gaussianReal 0 1)
      < hockeyStick ε (mixStep (ENNReal.ofReal q) 1 (2 * a)) (mixStep (ENNReal.ofReal q) 1 a) := by
  have h := hockeyStick_mixStep_lt (E := ℝ) hq0 hq1 ha (s := 2 * a) (by linarith) (v := a) (v' := 0)
    (by rw [Real.norm_of_nonneg ha.le]; linarith) (by simp [abs_of_pos ha])
    (fun h => by rw [Real.norm_of_nonneg ha.le] at h; linarith [h.1]) hε
  rwa [hockeyStick_symPair hq0.le hq1.le ha (by linarith) hε.le,
    show 2 * a - a = a by ring, mixStep_zero hq1.le] at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **The Poisson pair is too small for a fixed batch.** One step, `n = card U` records, batch size
`0 < b < n`, noise `σ > 0`, clipping norm `C > 0`. The record `u₀` has the contribution `C e`, all
other records have `- C e`. For each `ε > 0` the divergence between the step and the step with `u₀`
zeroed is larger than the divergence of the Poisson pair with rate `b / n`. -/
theorem poisson_pair_lt_fixedBatch {b : ℕ} (hb0 : 0 < b) (hb : b < Fintype.card U) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {C : ℝ} (hC : 0 < C) {e : E} (he : ‖e‖ = 1) (u₀ : U) {ε : ℝ} (hε : 0 < ε) :
    let g : ∀ t : ℕ, (Fin t → E) → U → E := fun _ _ u => if u = u₀ then C • e else -(C • e)
    have hg : ∀ t u, Measurable fun h => g t h u := fun _ _ => measurable_const
    hockeyStick ε (mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (C / σ))
        (gaussianReal 0 1)
      < hockeyStick ε (fixedBatchRun (fun _ => b) (fun _ => σ) g hg 1)
          (fixedBatchRun (fun _ => b) (fun _ => σ) (zeroOut g u₀) (measurable_zeroOut hg u₀) 1) := by
  intro g hg
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hb0.trans hb
  have hq0 : 0 < (b : ℝ) / Fintype.card U := div_pos (by exact_mod_cast hb0) hn
  have hq1 : (b : ℝ) / Fintype.card U < 1 := (div_lt_one hn).2 (by exact_mod_cast hb)
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast pos_iff_ne_zero.2 hσ
  refine (hockeyStick_one_zero_lt_two_one hq0 hq1 (div_pos hC hσ') hε).trans_le ?_
  have hlow := fixedBatch_zeroOut_lower (b := fun _ => b) (fun _ => hb0) (fun _ => hb)
    (σ := fun _ => σ) (fun _ => hσ) (fun _ => C) he u₀ 1 ε
  refine le_trans ?_ hlow
  have hq : ENNReal.ofReal ((b : ℝ) / Fintype.card U) ≤ 1 := by simpa using hq1.le
  have := fun v : ℝ => mixStep_isProbabilityMeasure hq 1 v
  have h := hockeyStick_map_le ε
    (Measure.pi fun _ : Fin 1 => mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (2 * C / σ : ℝ))
    (Measure.pi fun _ : Fin 1 => mixStep (ENNReal.ofReal ((b : ℝ) / Fintype.card U)) 1 (C / σ : ℝ))
    (measurable_pi_apply (0 : Fin 1))
  rw [(measurePreserving_eval _ (0 : Fin 1)).map_eq, (measurePreserving_eval _ (0 : Fin 1)).map_eq] at h
  simpa only [mul_div_assoc] using h

end DPLean
