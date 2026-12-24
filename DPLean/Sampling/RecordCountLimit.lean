import DPLean.OneDirection.GroupStep
import DPLean.Sampling.ConvexOrderLimits
import DPLean.Sampling.ConvexOrderKL
import DPLean.Core.Composition

/-!
# Many records for each user at a fixed compute budget: the curve converges, each Rényi order above one diverges

## The setting

Fix `m, C, σ > 0`, an integer `T ≥ 1` and an integer `K ≥ m`. One user has `K` records. Each record is sampled independently with the
rate `m / K`. So the expected number of sampled records of the user in one step is `m` for each `K`: this is the compute budget of the
user. We study the aligned scalar pair: the law `recordStep m C σ K` of `J C + σ Z` with `J ~ Binomial(K, m / K)` and an independent
standard normal `Z`, against `N(0, σ²)`. The limit law is `poissonStep m C σ`: the same with `J ~ Poisson(m)`.
For ONE step this pair is the worst case for the hockey-stick divergence, in each direction, for a user with at most `K` records and
contributions of norm at most `C`. The theorems are in `DPLean.OneDirection.GroupStep` (`dominates_groupStep_remove`,
`dominates_groupStep_add`, `groupStep_reaches`). The results for `T` steps below are for independent products of these laws. The Rényi
results are for this scalar pair; they are not statements about each mechanism with vector gradients.
The hockey-stick divergence at `ε` is the least `δ` for this `ε`.

## The results

* `tendsto_recordRenyi_atTop` (main theorem): for each order `α > 1` the Rényi divergence of one step from the noise (remove
  direction, `D_α (step ‖ noise)`) tends to infinity as `K → ∞`. All Rényi and Kullback–Leibler results here are for this direction.
  `recordRenyi` is the exact divergence (`isLeast_recordRenyi`); it is finite for each `K`. The explicit bound is
  `recordRenyi_lower`: `D_α ≥ α K² C² / (2 σ²) - α / (α - 1) K log (K / m)`. `tendsto_recordStep_moment` is the form for the moments
  of the likelihood ratio. `renyi_recordStep_lower` is a (weaker) explicit bound for `T` steps.
* `not_renyiLE_poissonStep`: the limit law has no finite Rényi bound, for each order `α > 1`.
* `hockeyStick_recordStep_remove`, `hockeyStick_recordStep_add`: the value of `δ` at each `ε` for `K` records and the value for the
  Poisson law differ by at most `T m² / K` (remove direction) and `e^ε T m² / K` (add direction).
  `tendsto_hockeyStick_recordStep` is the limit at each fixed `ε`. `groupStep_curve_le` gives the one-step bound in the remove direction
  for vector contributions of a user with at most `K` records.
* `exists_eps_all_recordCounts`: for each `δ > 0` one finite `ε` is sufficient for all `K ≥ m`, in both directions.
* `renyi_conversion_diverges`: for fixed `0 < δ < 1` the usual conversion `ρ + log (1 / δ) / (α - 1)` exceeds each prescribed bound for
  all sufficiently large `K`, uniformly over all real orders `α > 1` and all valid Rényi bounds `ρ` (remove direction) of the `T`-step
  product. So the infimum over the orders also tends to infinity. `recordCount_separation` puts the last two results together.
* `recordEntropy_le`: the Kullback–Leibler divergence (the order `1`; `mixEntropy`) stays at most `(m + m²) C² / (2 σ²)`.
* `convexLE_record_succ`, `recordRenyi_le_succ`: the Rényi divergence of each order `α > 1` does not decrease from `K` to `K + 1`.

## What it means for the number of records of each user

At a fixed expected number of sampled records, both directed privacy curves converge at each fixed `ε`. For each fixed `δ > 0`, one
finite `ε` is sufficient for all admissible numbers of records. But the usual Rényi conversion (remove direction, `0 < δ < 1`)
diverges, also after the optimization over the orders. This is a separation of two accounting methods for the aligned Gaussian mixture experiment.
It is not a statement about a
specific privacy accountant in software. The file does not prove that the least `ε` at a fixed `δ` converges.
The reason for the divergence is the event that all `K` records are sampled. Its probability is `(m / K)^K`. This component alone gives
the lower bound `(m / K)^(α K) exp (α (α - 1) K² C² / (2 σ²))` for the moment of order `α`. For each fixed `α > 1` the logarithm of this
bound tends to infinity, because the positive quadratic term is larger than the negative term of order `K log K`.
Numerical example, outside the Lean proofs (`m = 0.5`, `C = σ = 1`, one step, remove direction): the Rényi divergence of order `2` is
approximately `0.357374` for `K = 1`, `2.901998` for `K = 5`, `40.102728` for `K = 10` and `2039.482981` for `K = 50`. At `ε = 0.5` the
value of `δ` for `K = 20` differs from the Poisson value by approximately `0.000186478`.

## The proof

Rényi divergence: the likelihood ratio is a sum of nonnegative terms. The term `j = K` has a positive weight for each admissible `K`,
because `m > 0`. Keep only this term and integrate its power. For `T` steps use
the event that each output is at least `K C`. Convergence: one bit with the rate `p` and a Poisson variable with the mean `p` have a total
variation distance of at most `p²`. The union bound over the `K` records gives `K (m / K)² = m² / K` (Le Cam). The noise does not increase
the distance, and the union bound over the steps gives the factor `T`. Monotonicity: the rates `(m/K, ..., m/K, 0)` move to equal rates;
the derivative of each convex mean on this path is not negative.

## Limits

* The Poisson curve is a limit; it need not be an upper bound for each `K`. The error is at most `T m² / K` in the remove direction and
  `e^ε T m² / K` in the add direction. For finite `K` and `ε ≥ 0` the remove direction has the larger value
  (`remove_dominates_add_patient`), so it determines the two-sided curve.
* `exists_eps_all_recordCounts` gives no explicit value of `ε`.
* `renyi_conversion_diverges` is for the usual conversion, not for the tighter conversions in the literature.
* `recordRenyi_lower` permits `σ = 0` as an algebraic statement about `recordRenyi`. The identification with the Rényi divergence
  (`isLeast_recordRenyi`) needs `σ ≠ 0`.
* Lean proves that the Rényi divergence does not decrease in `K` (`recordRenyi_le_succ`). Section 4.5 of the referee report
  `reviews/codex_scan8_train_check.md` gives a strict comparison on paper for `m, C, σ > 0` and real orders `α > 1`.
* The records are sampled independently. The theorems say nothing about other samplers.

## Earlier work

The separation follows from known ingredients. The tight binomial mixture of Gaussian laws for a group is in arXiv 2401.10294 (Ganesh,
Theorem 3.1 and Section 3.3). The setting with a fixed compute budget is in arXiv 2407.07737 (Charles et al., Section 3). The Poisson
approximation is the bound of Le Cam (1960). The comparison of equal and unequal rates is due to Hoeffding (1956) and gives the convex
order. We did not find an earlier source that explicitly combines the convergence of these privacy curves with the divergence of each
fixed Rényi order above one and the resulting accounting separation.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-- One noisy step of a user with `K` records and the expected number `m` of sampled records: each record has the sampling rate
`m / K`, each sampled record adds `C` to the sum, and the noise is `N(0, σ²)`. This is the first law of the dominating pair of
`dominates_groupStep_remove`; the second law is `gaussianReal 0 (σ ^ 2)`. -/
noncomputable def recordStep (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) (K : ℕ) : Measure ℝ :=
  patientStep (ENNReal.ofReal (m / K)) (fun _ : Fin K => C) σ

/-- The shifted Gaussian law as a kernel: `j` sampled records give `N(j C, σ²)`. -/
noncomputable def countKernel (C : ℝ) (σ : ℝ≥0) : Kernel ℕ ℝ :=
  ⟨fun j : ℕ => gaussianReal (j * C) (σ ^ 2), .of_discrete⟩

/-- The limit step: the number of sampled records has the Poisson law with the mean `m`. -/
noncomputable def poissonStep (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  (poissonMeasure m).bind (countKernel C σ)

instance (C : ℝ) (σ : ℝ≥0) : IsMarkovKernel (countKernel C σ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩

instance (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) : IsProbabilityMeasure (poissonStep m C σ) := by
  unfold poissonStep; infer_instance

/-- The rate `m / K` is a probability. -/
private lemma rate_mem_Icc {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) : 0 ≤ (m : ℝ) / K ∧ (m : ℝ) / K ≤ 1 := by
  have h : (m : ℝ) ≤ K := by exact_mod_cast hmK
  exact ⟨by positivity, div_le_one_of_le₀ h (Nat.cast_nonneg K)⟩

/-- The limit of one step is the Poisson mixture `∑ e^(-m) m^j / j! N(j C, σ²)`. -/
theorem poissonStep_apply (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    poissonStep m C σ S
      = ∑' j : ℕ, ENNReal.ofReal (Real.exp (-m) * m ^ j / j.factorial) * gaussianReal (j * C) (σ ^ 2) S := by
  rw [poissonStep, Measure.bind_apply hS (countKernel C σ).aemeasurable, poissonMeasure, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

/-! ### Total variation: products and one record -/

/-- The distance at `ε = 0` in terms of events. -/
private lemma tv_le_iff {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {t : ℝ≥0∞} :
    hockeyStick 0 P Q ≤ t ↔ ∀ S, MeasurableSet S → P S ≤ Q S + t := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  simp

/-- The distance at `ε = 0` is symmetric for probability measures. -/
private lemma tv_symm {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {t : ℝ≥0∞} (h : hockeyStick 0 P Q ≤ t) : hockeyStick 0 Q P ≤ t := by
  rw [tv_le_iff] at h ⊢
  intro S hS
  have h1 := h Sᶜ hS.compl
  refine (ENNReal.add_le_add_iff_right (measure_ne_top P Sᶜ)).1 ?_
  calc Q S + P Sᶜ ≤ Q S + (Q Sᶜ + t) := by gcongr
    _ = P S + P Sᶜ + t := by
        rw [← add_assoc, measure_add_measure_compl hS, measure_add_measure_compl hS, measure_univ, measure_univ]
    _ = P S + t + P Sᶜ := by ring

/-- The union bound for `T` independent copies. -/
private lemma tv_pi_le_mul {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {t : ℝ≥0∞} (h : hockeyStick 0 P Q ≤ t) (T : ℕ) :
    hockeyStick 0 (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => Q) ≤ T * t := by
  induction T with
  | zero =>
    rw [tv_le_iff]
    intro S _
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
    exact le_self_add
  | succ T ih =>
    have h1 := hockeyStick_map_equiv 0 (Measure.pi fun _ : Fin (T + 1) => P) (Measure.pi fun _ : Fin (T + 1) => Q)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => Ω) (Fin.last T))
    rw [pi_map_piFinSuccAbove_last (fun _ => P) T, pi_map_piFinSuccAbove_last (fun _ => Q) T] at h1
    rw [← h1]
    have h2 := (approx_composes 0 0 t (T * t)).comp Q P (Kernel.const _ (Measure.pi fun _ : Fin T => Q))
      (Kernel.const _ (Measure.pi fun _ : Fin T => P)) (hockeyStick_le_iff.1 h)
      (fun _ => by simpa using hockeyStick_le_iff.1 ih)
    rw [Measure.compProd_const, Measure.compProd_const, add_zero, ← hockeyStick_le_iff] at h2
    refine h2.trans (le_of_eq ?_)
    push_cast
    ring

/-- One sampled record as a law on the counts `0` and `1`. -/
private noncomputable def bitLaw (p : ℝ) : Measure ℕ := mix (ENNReal.ofReal p) (Measure.dirac 0) (Measure.dirac 1)

private lemma isProb_bitLaw {p : ℝ} (h1 : p ≤ 1) : IsProbabilityMeasure (bitLaw p) :=
  mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.2 h1) _ _

/-- **One record.** The law of one bit with the rate `p` is at most `p²` away from the Poisson law with the mean `p`. -/
private lemma tv_bit_poisson {p : ℝ≥0} (h1 : p ≤ 1) :
    hockeyStick 0 (bitLaw p) (poissonMeasure p) ≤ ENNReal.ofReal ((p : ℝ) ^ 2) := by
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast h1
  have hp0 : (0 : ℝ) ≤ p := p.2
  have he : 1 - (p : ℝ) ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-(p : ℝ))]
  rw [tv_le_iff]
  intro S hS
  have h0 : (1 - ENNReal.ofReal (p : ℝ)) ≤ poissonMeasure p {0} := by
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0]
    exact ENNReal.ofReal_le_ofReal (by simpa using he)
  have h2 : ENNReal.ofReal (p : ℝ) ≤ poissonMeasure p {1} + ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simp; nlinarith)
  rw [bitLaw, mix_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
  by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S
  · have h3 : poissonMeasure p {0} + poissonMeasure p {1} ≤ poissonMeasure p S := by
      rw [← measure_union (by simp) (measurableSet_singleton _)]
      exact measure_mono (by rintro x (rfl | rfl) <;> assumption)
    simp only [indicator_of_mem, a, b, Pi.one_apply, mul_one]
    calc _ ≤ poissonMeasure p {0} + (poissonMeasure p {1} + ENNReal.ofReal ((p : ℝ) ^ 2)) := add_le_add h0 h2
      _ ≤ _ := by rw [← add_assoc]; gcongr
  · simp only [indicator_of_mem, indicator_of_notMem, a, b, Pi.one_apply, mul_one, mul_zero, add_zero, not_false_eq_true]
    exact h0.trans ((measure_mono (singleton_subset_iff.2 a)).trans le_self_add)
  · simp only [indicator_of_mem, indicator_of_notMem, a, b, Pi.one_apply, mul_one, mul_zero, zero_add, not_false_eq_true]
    exact h2.trans (by gcongr; exact singleton_subset_iff.2 b)
  · simp [indicator_of_notMem, a, b]

/-- The sum of `K` independent Poisson counts. -/
private lemma poisson_sum (p : ℝ≥0) (K : ℕ) :
    (Measure.pi fun _ : Fin K => poissonMeasure p).map (fun c => ∑ j, c j) = poissonMeasure (K * p) := by
  induction K with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.map_dirac' .of_discrete]
    refine Measure.ext_of_singleton fun k => ?_
    rw [poissonMeasure_singleton]
    cases k <;> simp
  | succ K ih =>
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => poissonMeasure p) 0).map_eq
    have e : (fun c : Fin (K + 1) → ℕ => ∑ j, c j)
        = (fun x : ℕ × (Fin K → ℕ) => x.1 + ∑ j, x.2 j) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℕ) 0) := by
      funext c
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [e, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), h]
    have e2 : (fun x : ℕ × (Fin K → ℕ) => x.1 + ∑ j, x.2 j)
        = (fun x : ℕ × ℕ => x.1 + x.2) ∘ Prod.map id (fun c : Fin K → ℕ => ∑ j, c j) := rfl
    rw [e2, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_id, ih, ← Measure.conv, poissonMeasure_conv_poissonMeasure]
    congr 1
    push_cast; ring

private lemma isProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → Y} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ]; simp⟩

/-- The step of a user with `K` records: first the count, then the noise. -/
private lemma recordStep_eq_bind {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) :
    recordStep m C σ K
      = ((Measure.pi fun _ : Fin K => bitLaw (m / K)).map fun c => ∑ j, c j).bind (countKernel C σ) := by
  have hr := (rate_mem_Icc hmK).2
  have : IsProbabilityMeasure (mix (ENNReal.ofReal ((m : ℝ) / K)) (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.2 hr) _ _
  have hbit : (mix (ENNReal.ofReal ((m : ℝ) / K)) (Measure.dirac false) (Measure.dirac true)).map
      (fun b : Bool => if b then 1 else 0) = bitLaw (m / K) := by
    rw [mix, Measure.map_add _ _ .of_discrete, Measure.map_smul _ .of_discrete, Measure.map_smul _ .of_discrete,
      Measure.map_dirac' .of_discrete, Measure.map_dirac' .of_discrete]
    rfl
  have hprob := isProb_bitLaw hr
  have hpi : (bernoulliMask (Fin K) (ENNReal.ofReal ((m : ℝ) / K))).map (fun b j => if b j then 1 else 0)
      = Measure.pi fun _ : Fin K => bitLaw (m / K) := by
    rw [bernoulliMask, ← hbit]
    exact Measure.pi_map_pi (f := fun (_ : Fin K) (b : Bool) => if b then 1 else 0) (fun _ => .of_discrete)
  ext S hS
  rw [recordStep, patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS (countKernel C σ).aemeasurable, ← hpi, Measure.map_map .of_discrete .of_discrete,
    lintegral_map .of_discrete .of_discrete]
  refine lintegral_congr fun b => ?_
  change _ = gaussianReal _ _ S
  congr 2
  rw [← Finset.sum_filter]
  simp

theorem isProbabilityMeasure_recordStep {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (recordStep m C σ K) := by
  have := isProb_bitLaw (rate_mem_Icc hmK).2
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => bitLaw ((m : ℝ) / K)).map fun c => ∑ j, c j) :=
    isProb_map Measurable.of_discrete.aemeasurable
  rw [recordStep_eq_bind hmK]
  infer_instance

/-- **Le Cam's bound for the released step.** The step with `K` records and the Poisson step differ by at most `m² / K` in total
variation (the value of the hockey-stick divergence at `ε = 0`). -/
theorem tv_recordStep_poissonStep {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) :
    hockeyStick 0 (recordStep m C σ K) (poissonStep m C σ) ≤ ENNReal.ofReal ((m : ℝ) ^ 2 / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr := (rate_mem_Icc hmK).2
  have := isProb_bitLaw hr
  set p : ℝ≥0 := m / K with hp
  have hpc : (p : ℝ) = m / K := by simp [hp]
  have hp1 : p ≤ 1 := by rw [← NNReal.coe_le_coe, hpc]; simpa using hr
  have h1 : hockeyStick 0 (bitLaw ((m : ℝ) / K)) (poissonMeasure p) ≤ ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hpc]; exact tv_bit_poisson hp1
  have h2 := (hockeyStick_map_le 0 _ _ (T := fun c : Fin K → ℕ => ∑ j, c j) .of_discrete).trans
    (tv_pi_le_mul _ _ h1 K)
  have hKp : (K : ℝ≥0) * p = m := by
    rw [hp]; field_simp
  rw [poisson_sum, hKp, tv_le_iff] at h2
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => bitLaw ((m : ℝ) / K)).map fun c => ∑ j, c j) :=
    isProb_map Measurable.of_discrete.aemeasurable
  have h3 := (approx_composes 0 0 (K * ENNReal.ofReal ((p : ℝ) ^ 2)) 0).bind
    (κ := countKernel C σ) (η := countKernel C σ) (hockeyStick_le_iff.1 (tv_le_iff.2 h2))
    (fun ω => by rw [indist_approx_iff]; intro S _; simp)
  rw [add_zero, add_zero, ← hockeyStick_le_iff, ← recordStep_eq_bind hmK] at h3
  refine h3.trans (le_of_eq ?_)
  rw [hpc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK'.le]
  congr 1
  field_simp

/-! ### The `(ε, δ)` curve converges -/

/-- The bound for `T` steps. -/
private lemma tv_pi_record {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) (T : ℕ) :
    hockeyStick 0 (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => poissonStep m C σ)
      ≤ ENNReal.ofReal (T * (m : ℝ) ^ 2 / K) := by
  have := isProbabilityMeasure_recordStep hmK C σ
  refine (tv_pi_le_mul _ _ (tv_recordStep_poissonStep hK hmK C σ) T).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T), mul_div_assoc]

/-- Replace the first law. -/
private lemma hs_left {Ω : Type*} [MeasurableSpace Ω] {P P' Q : Measure Ω} {t : ℝ≥0∞} (h : hockeyStick 0 P P' ≤ t)
    (ε : ℝ) : hockeyStick ε P Q ≤ hockeyStick ε P' Q + t := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  calc P S ≤ P' S + t := tv_le_iff.1 h S hS
    _ ≤ ENNReal.ofReal (Real.exp ε) * Q S + hockeyStick ε P' Q + t := by gcongr; exact apply_le_hockeyStick ε P' Q hS
    _ = _ := by rw [add_assoc]

/-- Replace the second law. The factor `e^ε` appears. -/
private lemma hs_right {Ω : Type*} [MeasurableSpace Ω] {P P' Q : Measure Ω} {t : ℝ≥0∞} (h : hockeyStick 0 P' P ≤ t)
    (ε : ℝ) : hockeyStick ε Q P ≤ hockeyStick ε Q P' + ENNReal.ofReal (Real.exp ε) * t := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  calc Q S ≤ ENNReal.ofReal (Real.exp ε) * P' S + hockeyStick ε Q P' := apply_le_hockeyStick ε Q P' hS
    _ ≤ ENNReal.ofReal (Real.exp ε) * (P S + t) + hockeyStick ε Q P' := by gcongr; exact tv_le_iff.1 h S hS
    _ = _ := by ring

/-- **The curve of `K` records is close to the Poisson curve, remove direction, `T` steps.** For each real `ε` the two values
differ by at most `T m² / K`. -/
theorem hockeyStick_recordStep_remove {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => poissonStep m C σ) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
          + ENNReal.ofReal (T * (m : ℝ) ^ 2 / K) ∧
      hockeyStick ε (Measure.pi fun _ : Fin T => poissonStep m C σ) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
          + ENNReal.ofReal (T * (m : ℝ) ^ 2 / K) := by
  have := isProbabilityMeasure_recordStep hmK C σ
  have h := tv_pi_record hK hmK C σ T
  exact ⟨hs_left h ε, hs_left (tv_symm h) ε⟩

/-- **The curve of `K` records is close to the Poisson curve, add direction, `T` steps.** The error has the additional factor
`e^ε`. -/
theorem hockeyStick_recordStep_add {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Fin T => recordStep m C σ K)
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Fin T => poissonStep m C σ)
          + ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (T * (m : ℝ) ^ 2 / K) ∧
      hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Fin T => poissonStep m C σ)
        ≤ hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Fin T => recordStep m C σ K)
          + ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (T * (m : ℝ) ^ 2 / K) := by
  have := isProbabilityMeasure_recordStep hmK C σ
  have h := tv_pi_record hK hmK C σ T
  exact ⟨hs_right (tv_symm h) ε, hs_right h ε⟩

/-- The error term tends to `0`. -/
private lemma tendsto_err (m : ℝ≥0) (T : ℕ) :
    Tendsto (fun K : ℕ => ENNReal.ofReal (T * (m : ℝ) ^ 2 / K)) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)

/-- For large `K` the rate is a probability and there is at least one record. -/
private lemma eventually_ok (m : ℝ≥0) : ∀ᶠ K : ℕ in atTop, 0 < K ∧ m ≤ K := by
  obtain ⟨n, hn⟩ := exists_nat_ge m
  filter_upwards [eventually_ge_atTop (max n 1)] with K hK
  exact ⟨by omega, hn.trans (by exact_mod_cast (le_max_left n 1).trans hK)⟩

private lemma tendsto_of_two_sided {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ K in atTop, f K ≤ a + e K ∧ a ≤ f K + e K) : Tendsto f atTop (𝓝 a) := by
  have h1 : Tendsto (fun K => a + e K) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add he
  have h2 : Tendsto (fun K => a - e K) atTop (𝓝 a) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := a)) he (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 (h.mono fun K hK => tsub_le_iff_right.2 hK.2)
    (h.mono fun K hK => hK.1)

/-- **The `(ε, δ)` curve converges to the Poisson curve**, in both directions, for each number of steps and each real `ε`. -/
theorem tendsto_hockeyStick_recordStep (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) :
    Tendsto (fun K : ℕ => hockeyStick ε (Measure.pi fun _ : Fin T => recordStep m C σ K)
        (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))) atTop
      (𝓝 (hockeyStick ε (Measure.pi fun _ : Fin T => poissonStep m C σ)
        (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)))) ∧
    Tendsto (fun K : ℕ => hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
        (Measure.pi fun _ : Fin T => recordStep m C σ K)) atTop
      (𝓝 (hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
        (Measure.pi fun _ : Fin T => poissonStep m C σ))) := by
  constructor
  · exact tendsto_of_two_sided (tendsto_err m T)
      ((eventually_ok m).mono fun K hK => hockeyStick_recordStep_remove hK.1 hK.2 C σ T ε)
  · refine tendsto_of_two_sided (e := fun K : ℕ => ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (T * (m : ℝ) ^ 2 / K)) ?_
      ((eventually_ok m).mono fun K hK => hockeyStick_recordStep_add hK.1 hK.2 C σ T ε)
    simpa using ENNReal.Tendsto.const_mul (tendsto_err m T) (Or.inr ENNReal.ofReal_ne_top)

/-! ### The true `ε` stays bounded -/

private lemma hockeyStick_anti {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) {ε ε' : ℝ} (h : ε ≤ ε') :
    hockeyStick ε' P Q ≤ hockeyStick ε P Q := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  refine (apply_le_hockeyStick ε P Q hS).trans ?_
  gcongr

/-- If `P ≪ Q`, the hockey-stick divergence tends to `0` for large `ε`. -/
private lemma exists_eps_of_ac {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P ≪ Q) {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ ε : ℝ, 0 ≤ ε ∧ hockeyStick ε P Q ≤ δ := by
  obtain ⟨η, hη, H⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := Q) (f := P.rnDeriv Q)
    (Measure.lintegral_rnDeriv_lt_top P Q).ne hδ
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hη.ne' ENNReal.one_ne_top
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rcases lt_or_ge (Q S) η with h1 | h1
  · have h2 := H S h1
    rw [Measure.setLIntegral_rnDeriv h] at h2
    exact h2.le.trans le_add_self
  · have h3 : (n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp n) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (n : ℝ)])
    calc P S ≤ 1 := prob_le_one
      _ ≤ n * η := hn.le
      _ ≤ ENNReal.ofReal (Real.exp n) * Q S := by gcongr
      _ ≤ _ := le_self_add

private lemma gaussian_ac (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) : gaussianReal a (σ ^ 2) ≪ gaussianReal 0 (σ ^ 2) :=
  (gaussianReal_absolutelyContinuous _ (pow_ne_zero 2 hσ)).trans (gaussianReal_absolutelyContinuous' _ (pow_ne_zero 2 hσ))

private lemma poissonStep_ac (m : ℝ≥0) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) : poissonStep m C σ ≪ gaussianReal 0 (σ ^ 2) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [poissonStep_apply _ _ _ hS]
  simp [gaussian_ac _ hσ h0]

private lemma recordStep_ac (m : ℝ≥0) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (K : ℕ) :
    recordStep m C σ K ≪ gaussianReal 0 (σ ^ 2) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [recordStep, patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  simp [gaussian_ac _ hσ h0]

private lemma pi_ac {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ≪ Q) (T : ℕ) :
    (Measure.pi fun _ : Fin T => P) ≪ Measure.pi fun _ : Fin T => Q := by
  induction T with
  | zero => rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
  | succ T ih =>
    have h1 := h.prod ih
    rw [← pi_map_piFinSuccAbove_last (fun _ => P) T, ← pi_map_piFinSuccAbove_last (fun _ => Q) T] at h1
    have h2 := h1.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) => ℝ) (Fin.last T)).symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h2

/-- **The true `ε` stays bounded.** Fix the budget `m`, the number of steps and `δ > 0`. One finite `ε` is sufficient for all
numbers of records `K ≥ m`, in both directions. -/
theorem exists_eps_all_recordCounts (m : ℝ≥0) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ∀ K : ℕ, 0 < K → m ≤ K →
      hockeyStick ε (Measure.pi fun _ : Fin T => recordStep m C σ K)
          (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) ≤ δ ∧
        hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
          (Measure.pi fun _ : Fin T => recordStep m C σ K) ≤ δ := by
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  obtain ⟨e, he0, he⟩ := exists_eps_of_ac (pi_ac (poissonStep_ac m C hσ) T) hδ2
  -- the finitely many small values of `K`
  have hs : ∀ K : ℕ, ∃ ε : ℝ, 0 ≤ ε ∧ (m ≤ K → hockeyStick ε (Measure.pi fun _ : Fin T => recordStep m C σ K)
      (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) ≤ δ) := by
    intro K
    by_cases hmK : m ≤ K
    · have := isProbabilityMeasure_recordStep hmK C σ
      obtain ⟨x, hx0, hx⟩ := exists_eps_of_ac (pi_ac (recordStep_ac m C hσ K) T) hδ
      exact ⟨x, hx0, fun _ => hx⟩
    · exact ⟨0, le_rfl, fun h => absurd h hmK⟩
  choose x hx0 hx using hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_err m T).eventually_le_const (pos_iff_ne_zero.2 hδ2))
  have hsum : 0 ≤ ∑ K ∈ Finset.range N, x K := Finset.sum_nonneg fun K _ => hx0 K
  refine ⟨e + ∑ K ∈ Finset.range N, x K, by positivity, fun K hK hmK => ?_⟩
  have hrem : hockeyStick (e + ∑ K ∈ Finset.range N, x K) (Measure.pi fun _ : Fin T => recordStep m C σ K)
      (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) ≤ δ := by
    rcases lt_or_ge K N with h | h
    · refine (hockeyStick_anti _ _ ?_).trans (hx K hmK)
      have := Finset.single_le_sum (fun K _ => hx0 K) (Finset.mem_range.2 h)
      linarith
    · refine (hockeyStick_anti _ _ (by linarith : e ≤ _)).trans ?_
      refine (hockeyStick_recordStep_remove hK hmK C σ T e).1.trans ?_
      calc _ ≤ δ / 2 + δ / 2 := add_le_add he (hN K h)
        _ = δ := ENNReal.add_halves δ
  refine ⟨hrem, le_trans ?_ hrem⟩
  exact remove_dominates_add_patient (J := Fin K) (fun _ => ENNReal.ofReal (m / K))
    (fun _ => ENNReal.ofReal_le_one.2 (rate_mem_Icc hmK).2) (fun _ _ => C) (fun _ => σ) (fun _ => hσ) (by positivity)

/-! ### Each Rényi order diverges: a bound from one event -/

private lemma half_le_gaussian_Ici (a : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ENNReal.ofReal (1 / 2) ≤ gaussianReal a (σ ^ 2) (Ici a) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have h := gaussianReal_Ici_eq_stdNormalCDF hσ a (-(a / σ))
  have e : -((σ : ℝ) * -(a / σ)) = a := by field_simp
  rw [e, neg_add_cancel] at h
  have h1 := Phi_neg 0
  rw [neg_zero] at h1
  rw [h, ← ofReal_Phi]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The Chernoff bound for the centred Gaussian law. -/
private lemma gaussian_Ici_le {a : ℝ} (ha : 0 ≤ a) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    gaussianReal 0 (σ ^ 2) (Ici a) ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by
  have hσ' : (0 : ℝ) < σ := by positivity
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 (σ ^ 2)) (X := id) a (t := a / σ ^ 2) (by positivity)
    (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 (σ ^ 2)) (Ici a))]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  congr 1
  push_cast
  field_simp
  ring

/-- If a law has the part `w • N(a, σ²)`, then the event "each step is at least `a`" gives a lower bound for each Rényi bound
of `T` steps. -/
private lemma renyi_event_bound {P : Measure ℝ} [IsProbabilityMeasure P] {w a : ℝ} (hw : 0 < w) (ha : 0 ≤ a) {σ : ℝ≥0}
    (hσ : σ ≠ 0) (hP : ENNReal.ofReal w * gaussianReal a (σ ^ 2) (Ici a) ≤ P (Ici a)) {α ε : ℝ} (hα : 1 < α) {T : ℕ}
    (hR : RenyiLE α ε (Measure.pi fun _ : Fin T => P) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))) :
    T * (a ^ 2 / (2 * σ ^ 2) - α / (α - 1) * (-Real.log w + Real.log 2)) ≤ ε := by
  have hα1 : 0 < α - 1 := by linarith
  have h := hR.measure_rpow_le hα (S := univ.pi fun _ => Ici a) (MeasurableSet.univ_pi fun _ => measurableSet_Ici)
  rw [Measure.pi_pi, Measure.pi_pi] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have h1 : ENNReal.ofReal (Real.exp (Real.log w - Real.log 2)) ≤ P (Ici a) := by
    refine le_trans ?_ hP
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (half_le_gaussian_Ici a hσ) _)
    rw [← ENNReal.ofReal_mul hw.le, Real.exp_sub, Real.exp_log hw, Real.exp_log two_pos]
    congr 1; ring
  have h2 : ENNReal.ofReal (Real.exp (α * (T * (Real.log w - Real.log 2))))
      ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε - (α - 1) * (T * (a ^ 2 / (2 * σ ^ 2))))) := by
    calc _ = (ENNReal.ofReal (Real.exp (Real.log w - Real.log 2)) ^ T) ^ α := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2; ring
      _ ≤ (P (Ici a) ^ T) ^ α := by gcongr
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε))
          * (ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) ^ T) ^ (α - 1) := by
          gcongr; exact gaussian_Ici_le ha hσ
      _ = _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
            ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          congr 2; ring
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp] at h2
  have h3 : (α - 1) * (T * (a ^ 2 / (2 * σ ^ 2) - α / (α - 1) * (-Real.log w + Real.log 2)))
      = (α - 1) * (T * (a ^ 2 / (2 * σ ^ 2))) + α * (T * (Real.log w - Real.log 2)) := by
    field_simp; ring
  exact le_of_mul_le_mul_left (by rw [h3]; linarith) hα1

/-- The step has the part "all `K` records are sampled", with the mass `(m / K) ^ K`. -/
private lemma recordStep_ge {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (((m : ℝ) / K) ^ K) * gaussianReal (K * C) (σ ^ 2) S ≤ recordStep m C σ K S := by
  have : IsProbabilityMeasure (mix (ENNReal.ofReal ((m : ℝ) / K)) (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.2 (rate_mem_Icc hmK).2) _ _
  rw [recordStep, patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_fintype]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ fun _ : Fin K => true))
  rw [bernoulliMask, Measure.pi_singleton]
  simp [mix_apply, ENNReal.ofReal_pow (rate_mem_Icc hmK).1, mul_comm]

private lemma poissonStep_ge (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) (j : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (Real.exp (-m) * m ^ j / j.factorial) * gaussianReal (j * C) (σ ^ 2) S ≤ poissonStep m C σ S := by
  rw [poissonStep_apply _ _ _ hS]
  exact ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal (Real.exp (-m) * m ^ j / j.factorial)
    * gaussianReal (j * C) (σ ^ 2) S) j

/-- **Lower bound for `T` steps, each Rényi order.** If the Rényi divergence of order `α > 1` of `T` steps with `K` records is at
most `ε`, then `ε` is at least `T (K² C² / (2 σ²) - α / (α - 1) (K log (K / m) + log 2))`. -/
theorem renyi_recordStep_lower {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C) {σ : ℝ≥0} (hσ : σ ≠ 0) {K : ℕ} (hmK : m ≤ K)
    {T : ℕ} {α ε : ℝ} (hα : 1 < α)
    (hR : RenyiLE α ε (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))) :
    T * ((K * C) ^ 2 / (2 * σ ^ 2) - α / (α - 1) * (K * Real.log (K / m) + Real.log 2)) ≤ ε := by
  have := isProbabilityMeasure_recordStep hmK C σ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (0 : ℝ) < K := by exact_mod_cast hm.trans_le hmK
  have h := renyi_event_bound (w := ((m : ℝ) / K) ^ K) (by positivity) (by positivity) hσ
    (recordStep_ge hmK C σ measurableSet_Ici) hα hR
  rwa [Real.log_pow, ← mul_neg, ← Real.log_inv, inv_div] at h

/-- Quadratic growth beats `j log j`. -/
private lemma tendsto_quad {A : ℝ} (hA : 0 < A) (c l d : ℝ) :
    Tendsto (fun j : ℕ => A * (j : ℝ) ^ 2 - c * (j * Real.log j - j * l + d)) atTop atTop := by
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun j : ℕ => Real.log j / (j : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hj
  have h2 : Tendsto (fun j : ℕ => l / (j : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat l
  have h3 : Tendsto (fun j : ℕ => d / (j : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hj)
  have h4 : Tendsto (fun j : ℕ => A - c * (Real.log j / (j : ℝ) - l / j + d / (j : ℝ) ^ 2)) atTop (𝓝 A) := by
    simpa using tendsto_const_nhds.sub (((h1.sub h2).add h3).const_mul c)
  refine (((tendsto_pow_atTop two_ne_zero).comp hj).atTop_mul_pos hA h4).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj0
  have : (j : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

/-- **The usual Rényi conversion diverges**, uniformly over all orders greater than one and all valid Rényi bounds in the remove
direction. Fix `m, C, σ > 0`, `T ≥ 1` steps and `0 < δ < 1`. For each target `B` and all sufficiently large `K`: each order `α > 1` and
each valid Rényi bound `ε` of that order give the value `ε + log (1 / δ) / (α - 1) ≥ B`. The threshold for `K` does not depend on `α`
or on the bound `ε`. -/
theorem renyi_conversion_diverges {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 < C) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ α ε : ℝ, 1 < α →
      RenyiLE α ε (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) →
      B ≤ ε + Real.log (1 / δ) / (α - 1) := by
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ' : (0 : ℝ) < σ := by positivity
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  -- below the order `1 + s` the conversion term is at least `B`
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℝ, 0 < s ∧ B * s ≤ Real.log (1 / δ) := by
    refine ⟨Real.log (1 / δ) / (|B| + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self B]
  have hq := tendsto_quad (A := C ^ 2 / (2 * σ ^ 2)) (by positivity) ((1 + s) / s) (Real.log m) (Real.log 2)
  filter_upwards [eventually_ok m, hq.eventually_ge_atTop (max B 0)] with K hK hKB α ε hα hR
  have hα1 : 0 < α - 1 := by linarith
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK.1
  have hKm : (1 : ℝ) ≤ K / m := by rw [one_le_div hm']; exact_mod_cast hK.2
  rcases le_total (α - 1) s with h | h
  · -- the conversion term is large; a Rényi bound of probability measures is nonnegative
    have hε : 0 ≤ ε := by
      have := isProbabilityMeasure_recordStep hK.2 C σ
      have h1 := hR.measure_rpow_le hα MeasurableSet.univ
      simp only [measure_univ, ENNReal.one_rpow, mul_one] at h1
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.one_le_exp_iff] at h1
      exact nonneg_of_mul_nonneg_right h1 hα1
    have h2 : B ≤ Real.log (1 / δ) / (α - 1) := by
      rw [le_div_iff₀ hα1]
      rcases le_total 0 B with hB | hB
      · exact (mul_le_mul_of_nonneg_left h hB).trans hsB
      · exact (mul_nonpos_of_nonpos_of_nonneg hB hα1.le).trans hL.le
    linarith
  · have h1 := renyi_recordStep_lower hm hC.le hσ hK.2 hα hR
    have h2 : α / (α - 1) ≤ (1 + s) / s := by
      rw [div_le_div_iff₀ hα1 hs]; nlinarith
    have h3 : 0 ≤ (K : ℝ) * Real.log (K / m) + Real.log 2 := by
      have := Real.log_nonneg hKm
      have := Real.log_pos one_lt_two
      positivity
    have h4 : max B 0 ≤ (K * C) ^ 2 / (2 * σ ^ 2) - α / (α - 1) * (K * Real.log (K / m) + Real.log 2) := by
      refine hKB.trans ?_
      have h5 := mul_le_mul_of_nonneg_right h2 h3
      have e1 : (K : ℝ) * Real.log (K / m) + Real.log 2 = K * Real.log K - K * Real.log m + Real.log 2 := by
        rw [Real.log_div (by positivity) hm'.ne']; ring
      have e2 : (K * C) ^ 2 / (2 * (σ : ℝ) ^ 2) = C ^ 2 / (2 * σ ^ 2) * K ^ 2 := by ring
      rw [e2]
      rw [e1] at h5 ⊢
      linarith
    have h6 : 0 ≤ Real.log (1 / δ) / (α - 1) := by positivity
    have h7 := (le_max_right B 0).trans h4
    have h8 := (le_max_left B 0).trans h4
    nlinarith

/-- **The limit step has no finite Rényi bound**, for each order `α > 1` and each number `T ≥ 1` of steps. -/
theorem not_renyiLE_poissonStep {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 < C) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (hT : 0 < T)
    {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    ¬ RenyiLE α ε (Measure.pi fun _ : Fin T => poissonStep m C σ) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) := by
  intro hR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ' : (0 : ℝ) < σ := by positivity
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hα1 : 0 < α - 1 := by linarith
  have hq := tendsto_quad (A := C ^ 2 / (2 * σ ^ 2)) (by positivity) (α / (α - 1)) (Real.log m) (m + Real.log 2)
  obtain ⟨j, hj, hj0⟩ := ((hq.eventually_gt_atTop (max ε 0)).and (eventually_gt_atTop 0)).exists
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have h := renyi_event_bound (w := Real.exp (-m) * m ^ j / j.factorial) (by positivity) (by positivity) hσ
    (poissonStep_ge m C σ j measurableSet_Ici) hα hR
  have hlog : -Real.log (Real.exp (-m) * m ^ j / j.factorial) ≤ j * Real.log j - j * Real.log m + m := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
    have h1 : Real.log (j.factorial : ℝ) ≤ j * Real.log j := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow j)
    linarith
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hlog (Real.log 2)) (by positivity : 0 ≤ α / (α - 1))
  have e2 : (j * C) ^ 2 / (2 * (σ : ℝ) ^ 2) = C ^ 2 / (2 * σ ^ 2) * j ^ 2 := by ring
  have h3 : max ε 0 < (j * C) ^ 2 / (2 * σ ^ 2)
      - α / (α - 1) * (-Real.log (Real.exp (-m) * m ^ j / j.factorial) + Real.log 2) := by
    rw [e2]; refine hj.trans_le ?_; rw [add_assoc] at h2; linarith
  have h7 := (le_max_right ε 0).trans_lt h3
  have h8 := (le_max_left ε 0).trans_lt h3
  nlinarith

/-! ### The exact Rényi divergence of one step -/

/-- The binomial weights: the probability that `j` of the `K` records are sampled with the rate `m / K`. -/
noncomputable def recordWeight (m : ℝ≥0) (K : ℕ) (j : Fin (K + 1)) : ℝ :=
  (K.choose j : ℝ) * ((m : ℝ) / K) ^ (j : ℕ) * (1 - (m : ℝ) / K) ^ (K - j)

/-- The shifts in units of the noise: `j C / σ`. -/
noncomputable def recordShift (C : ℝ) (σ : ℝ≥0) (K : ℕ) (j : Fin (K + 1)) : ℝ := C / σ * (j : ℕ)

/-- The Rényi divergence of order `α > 1` of one step with `K` records from the noise (`isLeast_recordRenyi`). -/
noncomputable def recordRenyi (m : ℝ≥0) (C : ℝ) (σ : ℝ≥0) (α : ℝ) (K : ℕ) : ℝ :=
  Real.log (mixMoment (recordWeight m K) (recordShift C σ K) α) / (α - 1)

private lemma recordWeight_nonneg {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (j : Fin (K + 1)) : 0 ≤ recordWeight m K j := by
  have h := rate_mem_Icc hmK
  have h1 : 0 ≤ 1 - (m : ℝ) / K := by linarith [h.2]
  have h0 := h.1
  unfold recordWeight; positivity

private lemma recordWeight_sum (m : ℝ≥0) (K : ℕ) : ∑ j, recordWeight m K j = 1 := by
  unfold recordWeight
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * ((m : ℝ) / K) ^ j * (1 - (m : ℝ) / K) ^ (K - j))]
  have h := congrArg (Polynomial.eval ((m : ℝ) / K)) (bernsteinPolynomial.sum ℝ K)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial] using h

/-- The step is the binomial mixture of shifted Gaussian laws. -/
theorem recordStep_apply {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    recordStep m C σ K S = ∑ j, ENNReal.ofReal (recordWeight m K j) * gaussianReal ((j : ℕ) * C) (σ ^ 2) S := by
  obtain ⟨h0, h1⟩ := rate_mem_Icc hmK
  have : IsProbabilityMeasure (mix (ENNReal.ofReal ((m : ℝ) / K)) (Measure.dirac false) (Measure.dirac true)) :=
    mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.2 h1) _ _
  -- the masks are the sets of records
  let f : Finset (Fin K) ≃ (Fin K → Bool) :=
    { toFun := fun A j => decide (j ∈ A)
      invFun := fun b => Finset.univ.filter fun r => b r = true
      left_inv := fun A => by ext r; simp
      right_inv := fun b => by funext j; simp }
  have hmask : ∀ A : Finset (Fin K), bernoulliMask (Fin K) (ENNReal.ofReal ((m : ℝ) / K)) {f A}
      = ENNReal.ofReal (((m : ℝ) / K) ^ A.card * (1 - (m : ℝ) / K) ^ (K - A.card)) := by
    intro A
    have hbit : ∀ j, mix (ENNReal.ofReal ((m : ℝ) / K)) (Measure.dirac false) (Measure.dirac true) {f A j}
        = ENNReal.ofReal (if j ∈ A then (m : ℝ) / K else 1 - (m : ℝ) / K) := by
      intro j
      rw [mix_apply]
      by_cases hj : j ∈ A <;> simp [f, hj, ENNReal.ofReal_sub _ h0]
    rw [bernoulliMask, Measure.pi_singleton]
    simp only [hbit]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by split_ifs <;> linarith, Finset.prod_ite]
    have hc : (Finset.univ.filter fun j => j ∉ A).card = K - A.card := by
      rw [← Finset.compl_filter, Finset.card_compl]; simp
    simp only [Finset.prod_const, hc, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum : ∀ A : Finset (Fin K), (∑ j, if f A j then C else 0) = A.card * C := fun A => by simp [f]
  rw [recordStep, patientStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, lintegral_fintype, ← f.sum_comp]
  simp only [hmask, hsum]
  have h2 := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin K))) (fun c : ℕ => gaussianReal (c * C) (σ ^ 2) S
    * ENNReal.ofReal (((m : ℝ) / K) ^ c * (1 - (m : ℝ) / K) ^ (K - c)))
  rw [Finset.powerset_univ] at h2
  rw [h2, Finset.card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range (fun c : ℕ => K.choose c • (gaussianReal (c * C) (σ ^ 2) S
    * ENNReal.ofReal (((m : ℝ) / K) ^ c * (1 - (m : ℝ) / K) ^ (K - c))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [recordWeight, mul_assoc (K.choose j : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]
  ring

/-- The step in units of the noise. -/
private lemma recordStep_eq_map {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    recordStep m C σ K = (mixGauss (recordWeight m K) (recordShift C σ K)).map (fun x => (σ : ℝ) * x) ∧
      gaussianReal 0 (σ ^ 2) = (gaussianReal 0 1).map (fun x => (σ : ℝ) * x) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hg : ∀ a : ℝ, (gaussianReal a 1).map (fun x => (σ : ℝ) * x) = gaussianReal (σ * a) (σ ^ 2) := fun a => by
    rw [gaussianReal_map_const_mul]
    congr 1
    ext; simp
  refine ⟨?_, by rw [hg, mul_zero]⟩
  have hm : Measurable fun x : ℝ => (σ : ℝ) * x := by fun_prop
  ext S hS
  rw [recordStep_apply hmK C σ hS, Measure.map_apply hm hS, mixGauss]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Measure.map_apply hm hS, hg, recordShift]
  congr 3
  field_simp

private lemma renyiLE_map_embedding {α ε : ℝ} {P Q : Measure ℝ} [SigmaFinite P] [SigmaFinite Q] {f : ℝ → ℝ}
    (hf : MeasurableEmbedding f) : RenyiLE α ε (P.map f) (Q.map f) ↔ RenyiLE α ε P Q := by
  have h1 : ∫⁻ x, (P.map f).rnDeriv (Q.map f) x ^ α ∂(Q.map f) = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q := by
    rw [hf.lintegral_map]
    refine lintegral_congr_ae ?_
    filter_upwards [hf.rnDeriv_map P Q] with z hz
    rw [hz]
  rw [RenyiLE, RenyiLE, h1]
  refine and_congr_left fun _ => ⟨fun h => Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_, fun h => h.map hf.measurable⟩
  have h2 : ∀ M : Measure ℝ, M.map f (f '' S) = M S := fun M => by
    rw [hf.map_apply, preimage_image_eq _ hf.injective]
  rw [← h2 P]
  exact h (by rw [h2 Q, h0])

/-- A Rényi bound for one step is a bound for the moment of the binomial mixture. -/
theorem renyiLE_recordStep_iff {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    RenyiLE α ε (recordStep m C σ K) (gaussianReal 0 (σ ^ 2))
      ↔ mixMoment (recordWeight m K) (recordShift C σ K) α ≤ Real.exp ((α - 1) * ε) := by
  have hσ' : (σ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have := isProbabilityMeasure_mixGauss (v := recordShift C σ K) (recordWeight_nonneg hmK) (recordWeight_sum m K)
  obtain ⟨h1, h2⟩ := recordStep_eq_map hmK C hσ
  rw [h1, h2, renyiLE_map_embedding (measurableEmbedding_mulLeft₀ hσ'), renyiLE_mixGauss_iff (recordWeight_nonneg hmK) hα]

private lemma recordMoment_pos {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) {α : ℝ} (hα : 1 ≤ α) :
    0 < mixMoment (recordWeight m K) (recordShift C σ K) α :=
  (Real.exp_pos _).trans_le (exp_le_mixMoment (recordWeight_nonneg hmK) (recordWeight_sum m K) hα)

/-- `recordRenyi` is the Rényi divergence of one step: the least valid bound. In particular the divergence is finite for each
finite `K`. -/
theorem isLeast_recordRenyi {m : ℝ≥0} {K : ℕ} (hmK : m ≤ K) (C : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {α : ℝ} (hα : 1 < α) :
    IsLeast {ε | RenyiLE α ε (recordStep m C σ K) (gaussianReal 0 (σ ^ 2))} (recordRenyi m C σ α K) := by
  have hα1 : 0 < α - 1 := by linarith
  have hpos := recordMoment_pos hmK C σ hα.le
  constructor
  · rw [mem_ofPred_eq, renyiLE_recordStep_iff hmK C hσ hα, recordRenyi, mul_div_cancel₀ _ hα1.ne', Real.exp_log hpos]
  · intro ε hε
    rw [mem_ofPred_eq, renyiLE_recordStep_iff hmK C hσ hα] at hε
    rw [recordRenyi, div_le_iff₀ hα1, mul_comm]
    exact (Real.log_le_iff_le_exp hpos).2 hε

/-- **Lower bound for one step**: `D_α ≥ α K² C² / (2 σ²) - α / (α - 1) K log (K / m)`. It keeps only the event that all `K` records
are sampled. -/
theorem recordRenyi_lower {m : ℝ≥0} (hm : 0 < m) {K : ℕ} (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) {α : ℝ} (hα : 1 < α) :
    α * (K * C) ^ 2 / (2 * σ ^ 2) - α / (α - 1) * (K * Real.log (K / m)) ≤ recordRenyi m C σ α K := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK' : (0 : ℝ) < K := by exact_mod_cast hm.trans_le hmK
  have hα1 : 0 < α - 1 := by linarith
  have hw := recordWeight_nonneg hmK
  set r : ℝ := ((m : ℝ) / K) ^ K with hr
  have hr0 : 0 < r := by positivity
  set v := recordShift C σ K (Fin.last K) with hv
  have hlast : recordWeight m K (Fin.last K) = r := by simp [recordWeight, hr]
  -- the integral of the moment is not zero, so the integrand is integrable
  have hint : Integrable (fun z => mixRatio (recordWeight m K) (recordShift C σ K) z ^ α) (gaussianReal 0 1) := by
    by_contra h
    exact (recordMoment_pos hmK C σ hα.le).ne' (integral_undef h)
  have h1 : r ^ α * Real.exp (α * (α - 1) * v ^ 2 / 2) ≤ mixMoment (recordWeight m K) (recordShift C σ K) α := by
    rw [← mixMoment_unit, mixMoment, mixMoment, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hint (ae_of_all _ fun z => ?_)
    · simp only [mixRatio, stepRatio, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply]; positivity
    · simp only
      have hs : 0 ≤ mixRatio (fun _ : Unit => (1 : ℝ)) (fun _ => v) z := by
        simp only [mixRatio, stepRatio, Finset.univ_unique, Finset.sum_singleton]; positivity
      rw [← Real.mul_rpow hr0.le hs]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have h2 := Finset.single_le_sum (f := fun i => recordWeight m K i * stepRatio (recordShift C σ K i) z)
        (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ (Fin.last K))
      simp only [hlast] at h2
      simpa [mixRatio] using h2
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hr0, hr, Real.log_pow] at h3
  have hv2 : v = K * C / σ := by simp [hv, recordShift]; ring
  have hlog : Real.log ((K : ℝ) / m) = -Real.log (m / K) := by rw [← Real.log_inv, inv_div]
  rw [recordRenyi, le_div_iff₀ hα1]
  refine le_trans (le_of_eq ?_) h3
  rw [hlog, hv2]
  field_simp
  ring

/-- **Each Rényi order diverges.** Fix the budget `m > 0`, the clipping norm `C > 0` and the noise `σ > 0`. For each order `α > 1`
the Rényi divergence of one step from the noise tends to infinity as the number of records `K` tends to infinity. -/
theorem tendsto_recordRenyi_atTop {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 < C) {σ : ℝ≥0} (hσ : σ ≠ 0) {α : ℝ} (hα : 1 < α) :
    Tendsto (recordRenyi m C σ α) atTop atTop := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ' : (0 : ℝ) < σ := by positivity
  have hq := tendsto_quad (A := α * C ^ 2 / (2 * σ ^ 2)) (by positivity) (α / (α - 1)) (Real.log m) 0
  refine tendsto_atTop_mono' _ ?_ hq
  filter_upwards [eventually_ok m] with K hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK.1
  refine le_trans (le_of_eq ?_) (recordRenyi_lower hm hK.2 C σ hα)
  rw [Real.log_div hK'.ne' hm'.ne']
  ring

/-- **The moments of the likelihood ratio diverge.** The form of `tendsto_recordRenyi_atTop` for the moment of order `α > 1` of
the density. -/
theorem tendsto_recordStep_moment {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 < C) {σ : ℝ≥0} (hσ : σ ≠ 0) {α : ℝ} (hα : 1 < α) :
    Tendsto (fun K : ℕ => ∫⁻ x, (recordStep m C σ K).rnDeriv (gaussianReal 0 (σ ^ 2)) x ^ α ∂(gaussianReal 0 (σ ^ 2)))
      atTop (𝓝 ⊤) := by
  have hα1 : 0 < α - 1 := by linarith
  refine ENNReal.tendsto_nhds_top fun n => ?_
  filter_upwards [eventually_ok m, (tendsto_recordRenyi_atTop hm hC hσ hα).eventually_gt_atTop (n / (α - 1))] with K hK hn
  by_contra h
  refine absurd ((isLeast_recordRenyi hK.2 C hσ hα).2 ⟨recordStep_ac m C hσ K, (not_lt.1 h).trans ?_⟩) (not_le.2 hn)
  rw [mul_div_cancel₀ _ hα1.ne', ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (n : ℝ)])

/-! ### The Kullback–Leibler divergence stays bounded -/

/-- The second moment of the binomial law. -/
private lemma recordWeight_sq {m : ℝ≥0} {K : ℕ} (hK : 0 < K) :
    ∑ j, recordWeight m K j * ((j : ℕ) : ℝ) ^ 2 = m * (1 - m / K) + m ^ 2 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h1 := congrArg (Polynomial.eval ((m : ℝ) / K)) (bernsteinPolynomial.sum_smul ℝ K)
  have h2 := congrArg (Polynomial.eval ((m : ℝ) / K)) (bernsteinPolynomial.sum_mul_smul ℝ K)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] at h1 h2
  unfold recordWeight
  rw [Fin.sum_univ_eq_sum_range (fun j => (K.choose j : ℝ) * ((m : ℝ) / K) ^ j * (1 - (m : ℝ) / K) ^ (K - j) * (j : ℝ) ^ 2)]
  have e : ∀ j : ℕ, ((j * (j - 1) : ℕ) : ℝ) = (j : ℝ) ^ 2 - j := fun j => by
    cases j <;> simp; ring
  rw [e] at h2
  simp only [e] at h2
  have h3 : ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * ((m : ℝ) / K) ^ j * (1 - (m : ℝ) / K) ^ (K - j) * (j : ℝ) ^ 2
      = ((K : ℝ) ^ 2 - K) * ((m : ℝ) / K) ^ 2 + K * ((m : ℝ) / K) := by
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  field_simp
  ring

/-- **The order `1` stays bounded.** The Kullback–Leibler divergence of one step from the noise (`mixEntropy`, in units of the
noise) is at most `(m + m²) C² / (2 σ²)` for each number of records. -/
theorem recordEntropy_le {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) :
    mixEntropy (recordWeight m K) (recordShift C σ K) ≤ (m + m ^ 2) * C ^ 2 / (2 * σ ^ 2) := by
  have hw := recordWeight_nonneg hmK
  have hu : ∀ a : ℝ, Integrable (fun z => stepRatio a z * Real.log (stepRatio a z)) (gaussianReal 0 1) ∧
      ∫ z, stepRatio a z * Real.log (stepRatio a z) ∂(gaussianReal 0 1) = a ^ 2 / 2 := by
    intro a
    have h := mixEntropy_unit a
    simp only [mixEntropy, mixRatio, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
    refine ⟨?_, h⟩
    by_contra hn
    rw [integral_undef hn] at h
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    subst ha
    exact hn (by simp [stepRatio])
  have hsum : ∑ j, recordWeight m K j * (recordShift C σ K j ^ 2 / 2) ≤ (m + m ^ 2) * C ^ 2 / (2 * σ ^ 2) := by
    have e : ∑ j, recordWeight m K j * (recordShift C σ K j ^ 2 / 2)
        = C ^ 2 / (2 * σ ^ 2) * ∑ j, recordWeight m K j * ((j : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [recordShift]; ring
    rw [e, recordWeight_sq hK, mul_comm, mul_div_assoc]
    have : (0 : ℝ) ≤ m * (m / K) := by positivity
    gcongr
    linarith
  refine le_trans ?_ hsum
  rw [mixEntropy]
  by_cases hi : Integrable (fun z => mixRatio (recordWeight m K) (recordShift C σ K) z
      * Real.log (mixRatio (recordWeight m K) (recordShift C σ K) z)) (gaussianReal 0 1)
  · have hi2 : ∀ j ∈ Finset.univ, Integrable (fun z => recordWeight m K j
        * (stepRatio (recordShift C σ K j) z * Real.log (stepRatio (recordShift C σ K j) z))) (gaussianReal 0 1) :=
      fun j _ => (hu _).1.const_mul _
    calc _ ≤ ∫ z, ∑ j, recordWeight m K j
          * (stepRatio (recordShift C σ K j) z * Real.log (stepRatio (recordShift C σ K j) z)) ∂(gaussianReal 0 1) := by
          refine integral_mono hi (integrable_finsetSum _ hi2) fun z => ?_
          have h := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := recordWeight m K)
            (p := fun j => stepRatio (recordShift C σ K j) z) (fun j _ => hw j) (recordWeight_sum m K)
            (fun j _ => (Real.exp_pos _).le)
          simpa only [smul_eq_mul, mixRatio] using h
      _ = _ := by
          rw [integral_finsetSum _ hi2]
          exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (hu _).2]
  · rw [integral_undef hi]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)

/-! ### More records are never better for a Rényi order -/

/-- The mean of `f` for a sum of `n` bits with the rate `p`. -/
private noncomputable def binAvg : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, f, _ => f 0
  | n + 1, f, p => (1 - p) * binAvg n f p + p * binAvg n (fun j => f (j + 1)) p

private lemma binAvg_sub (n : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    binAvg n (fun j => f j - g j) p = binAvg n f p - binAvg n g p := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [binAvg, ih]; ring

private lemma binAvg_nonneg (n : ℕ) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ binAvg n f p := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih =>
    have := ih hf
    have := ih fun j => hf (j + 1)
    have : 0 ≤ 1 - p := by linarith
    simp only [binAvg]; positivity

private lemma hasDerivAt_binAvg (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (binAvg n f) (n * binAvg (n - 1) (fun j => f (j + 1) - f j) p) p := by
  induction n generalizing f with
  | zero => simpa [binAvg] using hasDerivAt_const p (f 0)
  | succ n ih =>
    have h := (((hasDerivAt_id p).const_sub 1).mul (ih f)).add ((hasDerivAt_id p).mul (ih fun j => f (j + 1)))
    refine h.congr_deriv ?_
    have e := binAvg_sub n (fun j => f (j + 1)) f p
    simp only [id, Nat.add_sub_cancel, e]
    cases n with
    | zero => simp [binAvg]; ring
    | succ k =>
      have e2 : binAvg (k + 1) (fun j => f (j + 1)) p - binAvg (k + 1) f p
          = (1 - p) * binAvg k (fun j => f (j + 1) - f j) p + p * binAvg k (fun j => f (j + 1 + 1) - f (j + 1)) p := by
        rw [← binAvg_sub]; rfl
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination (-(k + 1 : ℝ)) * e2

private lemma binAvg_eq_sum (n : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    binAvg n f p = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * f j := by
  induction n generalizing f with
  | zero => simp [binAvg]
  | succ n ih =>
    rw [binAvg, ih, ih, Finset.sum_range_succ' _ (n + 1)]
    have h1 : (1 - p) * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * f j
        = ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * f (j + 1)
          + (1 - p) ^ (n + 1) * f 0 := by
      rw [Finset.sum_range_succ (fun j => (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * f (j + 1)),
        Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have : n - j = n - (j + 1) + 1 := by have := Finset.mem_range.1 hj; omega
        rw [this, pow_succ]; ring
      · simp; ring
    rw [h1, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
      push_cast; ring
    · simp

/-- Equal rates for `K + 1` records give a larger convex mean than equal rates for `K` records with the same total rate. -/
private lemma binAvg_le_succ {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ (f (j + 1 + 1) - f (j + 1)) - (f (j + 1) - f j)) {m : ℝ} (hm : 0 ≤ m)
    (n : ℕ) (hmn : m ≤ (n + 1 : ℕ)) : binAvg (n + 1) f (m / (n + 1 : ℕ)) ≤ binAvg (n + 2) f (m / (n + 2 : ℕ)) := by
  set k : ℝ := ((n + 1 : ℕ) : ℝ) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : ((n + 2 : ℕ) : ℝ) = k + 1 := by rw [hk]; push_cast; ring
  -- one record has the rate `p`, the other `n + 1` records have the rate `(m - p) / (n + 1)`
  let g : ℝ → ℝ := fun p => (1 - p) * binAvg (n + 1) f ((m - p) / k) + p * binAvg (n + 1) (fun j => f (j + 1)) ((m - p) / k)
  have hd : ∀ p, HasDerivAt g (((m - p) / k - p) * binAvg n (fun j => (f (j + 1 + 1) - f (j + 1)) - (f (j + 1) - f j)) ((m - p) / k)) p := by
    intro p
    have hs : HasDerivAt (fun p : ℝ => (m - p) / k) (-1 / k) p := ((hasDerivAt_id p).const_sub m).div_const k
    have h1 := (hasDerivAt_binAvg (n + 1) f ((m - p) / k)).comp p hs
    have h2 := (hasDerivAt_binAvg (n + 1) (fun j => f (j + 1)) ((m - p) / k)).comp p hs
    have h := (((hasDerivAt_id p).const_sub 1).mul h1).add ((hasDerivAt_id p).mul h2)
    refine h.congr_deriv ?_
    have e2 : binAvg (n + 1) (fun j => f (j + 1)) ((m - p) / k) - binAvg (n + 1) f ((m - p) / k)
        = (1 - (m - p) / k) * binAvg n (fun j => f (j + 1) - f j) ((m - p) / k)
          + (m - p) / k * binAvg n (fun j => f (j + 1 + 1) - f (j + 1)) ((m - p) / k) := by
      rw [← binAvg_sub]; rfl
    have e3 := binAvg_sub n (fun j => f (j + 1 + 1) - f (j + 1)) (fun j => f (j + 1) - f j) ((m - p) / k)
    have e4 : k * (-1 / k) = -1 := by field_simp
    simp only [id, Function.comp_apply, Nat.add_sub_cancel, e3, ← hk]
    linear_combination e2 + ((1 - p) * binAvg n (fun j => f (j + 1) - f j) ((m - p) / k)
      + p * binAvg n (fun j => f (j + 1 + 1) - f (j + 1)) ((m - p) / k)) * e4
  have hr : 0 ≤ m / (k + 1) := by positivity
  have hmono : MonotoneOn g (Icc 0 (m / (k + 1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun p _ => (hd p).continuousAt.continuousWithinAt)
      (fun p _ => (hd p).differentiableAt.differentiableWithinAt) fun p hp => ?_
    rw [interior_Icc] at hp
    rw [(hd p).deriv]
    have h1 := (lt_div_iff₀ (by positivity)).1 hp.2
    have h2 : p ≤ (m - p) / k := by rw [le_div_iff₀ hk0]; linarith
    refine mul_nonneg (by linarith) (binAvg_nonneg n hf (hp.1.le.trans h2) ?_)
    rw [div_le_one hk0]; linarith [hp.1]
  have h := hmono (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
  have e : (m - m / (k + 1)) / k = m / (k + 1) := by field_simp; ring
  simp only [g, sub_zero, one_mul, zero_mul, add_zero, e] at h
  rw [hk2]
  exact h

/-- **More records give a larger count in the convex order**, for a fixed budget `m`. -/
theorem convexLE_record_succ {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) :
    ConvexLE (recordWeight m K) (recordShift C σ K) (recordWeight m (K + 1)) (recordShift C σ (K + 1)) := by
  intro F hF
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hs : ∀ L : ℕ, ∑ j, recordWeight m L j * F (recordShift C σ L j) = binAvg L (fun j => F (C / σ * j)) (m / L) := fun L => by
    rw [binAvg_eq_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => (L.choose j : ℝ) * ((m : ℝ) / L) ^ j * (1 - (m : ℝ) / L) ^ (L - j) * F (C / σ * j))]
    rfl
  rw [hs, hs]
  refine binAvg_le_succ (fun j => ?_) m.2 n (by exact_mod_cast hmK)
  have h := hF.2 (mem_univ (C / σ * (j : ℝ))) (mem_univ (C / σ * ((j + 1 + 1 : ℕ) : ℝ))) 
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (C / σ * (j : ℝ)) + (1 / 2 : ℝ) • (C / σ * ((j + 1 + 1 : ℕ) : ℝ)) = C / σ * ((j + 1 : ℕ) : ℝ) := by
    simp only [smul_eq_mul]; push_cast; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

/-- **The Rényi divergence of each order `α > 1` does not decrease in the number of records.** -/
theorem recordRenyi_le_succ {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K) (C : ℝ) (σ : ℝ≥0) {α : ℝ} (hα : 1 < α) :
    recordRenyi m C σ α K ≤ recordRenyi m C σ α (K + 1) := by
  have hmK' : m ≤ (K + 1 : ℕ) := hmK.trans (by push_cast; exact le_self_add)
  have h := mixMoment_le_of_convexLE (recordWeight_nonneg hmK) (recordWeight_nonneg hmK')
    (convexLE_record_succ hK hmK C σ) hα.le
  have hα1 : 0 < α - 1 := by linarith
  unfold recordRenyi
  have := Real.log_le_log (recordMoment_pos hmK C σ hα.le) h
  gcongr

/-! ### Two consequences -/

/-- **One step with vector contributions, remove direction.** `D` is the data set, `A ⊆ D` are the records of one user, at most `K`
records with contributions of norm at most `C`. For each real `ε`, the curve of the step (all records against the records without the
user) is at most the Poisson curve plus `m² / K`. -/
theorem groupStep_curve_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Type*} [Fintype U] [DecidableEq U] {m : ℝ≥0} {K : ℕ} (hK : 0 < K) (hmK : m ≤ K)
    {C : ℝ} (hC : 0 ≤ C) {σ : ℝ≥0} (hσ : σ ≠ 0) (D A : Finset U) (hA : A ⊆ D) (hAK : A.card ≤ K) (g : U → E)
    (hg : ∀ u ∈ A, ‖g u‖ ≤ C) (ε : ℝ) :
    hockeyStick ε (sampledStep (ENNReal.ofReal (m / K)) σ D g) (sampledStep (ENNReal.ofReal (m / K)) σ (D \ A) g)
      ≤ hockeyStick ε (poissonStep m C σ) (gaussianReal 0 (σ ^ 2)) + ENNReal.ofReal ((m : ℝ) ^ 2 / K) :=
  (dominates_groupStep_remove (ENNReal.ofReal_le_one.2 (rate_mem_Icc hmK).2) hσ hC D A hA hAK g hg ε).trans
    (hs_left (tv_recordStep_poissonStep hK hmK C σ) ε)

/-- **The separation**, for the `T`-step products of the aligned pair. Fix `m, C, σ > 0`, `T ≥ 1` and `0 < δ < 1`. One finite `ε₀` is a
valid bound at `δ` for all `K ≥ m` in both directions. But for each target `B` and all sufficiently large `K`, each Rényi bound (remove
direction) of each order `α > 1` gives at least `B` after the usual conversion. -/
theorem recordCount_separation {m : ℝ≥0} (hm : 0 < m) {C : ℝ} (hC : 0 < C) {σ : ℝ≥0} (hσ : σ ≠ 0) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ∀ K : ℕ, m ≤ K →
      hockeyStick ε₀ (Measure.pi fun _ : Fin T => recordStep m C σ K)
          (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) ≤ ENNReal.ofReal δ ∧
        hockeyStick ε₀ (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
          (Measure.pi fun _ : Fin T => recordStep m C σ K) ≤ ENNReal.ofReal δ) ∧
    ∀ B : ℝ, ∀ᶠ K : ℕ in atTop, ∀ α ε : ℝ, 1 < α →
      RenyiLE α ε (Measure.pi fun _ : Fin T => recordStep m C σ K) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) →
      B ≤ ε + Real.log (1 / δ) / (α - 1) := by
  refine ⟨?_, renyi_conversion_diverges hm hC hσ hT hδ hδ1⟩
  obtain ⟨ε₀, h0, h⟩ := exists_eps_all_recordCounts m C hσ T (ENNReal.ofReal_pos.2 hδ).ne'
  exact ⟨ε₀, h0, fun K hmK => h K (by exact_mod_cast hm.trans_le hmK) hmK⟩

end DPLean
