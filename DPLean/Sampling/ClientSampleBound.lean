import DPLean.Core.GaussianProfile
import DPLean.OneDirection.SampledStep

/-!
# Client sampling and a printed central guarantee: two explicit examples

This file is about one printed statement: Theorem 2 of arXiv 2509.25906 (versions v1 and v2; v2 is dated
29 May 2026). For the parameters below, the guarantee of Theorem 2 of v2 as printed fails (with the number `δ'` that
the theorem defines: the actual probability of the bad count event). Example A is also against the guarantee of v1,
under one reading of the aggregation rule of v1. The section "Verdicts for each version" gives the details.

We did not read the paper for this file. The source is the referee report
`reviews/codex_scan6_sampling_check.md`, section "Theorem 2 of 2509.25906". The section "Modelling choices" lists
what we took from the report, so that a person can compare it with the paper. A later audit
(`reviews/codex_scan7_lean_audit_b4.md`) compared each modelling choice with the two versions of the paper. The
sections below include its results.

## The setting

There are `N` clients. Client `i` takes part in the round with probability `p i`, independently. Client `i` has
`n i` records. It takes one local SGD step with batch size one, so its record sampling rate is `q i = 1 / n i`.
It clips the update to norm `1 / 2` and adds Gaussian noise. The server releases the average of the updates of the
clients that take part. The neighbouring relation is the replacement of ONE record of one client. According to
the report this is the paper's own sample-level relation: datasets that differ in one sample (Definition 2; in v2 also
Definition 1).

Theorem 2 as printed gives a central sample-level guarantee `(ε_c, δ_c)`:

* `exp ε_c = 1 + max_i p_i (exp (2 q_i ε_ℓ) - 1) / (1 - δ')`  (`csbFactor`, `csbEps`);
* `δ_c = δ' + max_i p_i q_i δ_ℓ / (1 - δ')`  (`csbDelta`).

The number `δ'` is about the event that the number of participants is far from its mean. In v1 it is a Hoeffding
expression. In v2, Theorem 2 (Equation (16)) defines it as the actual probability of this event, and Appendix A
(Equation (A.2)) uses the Hoeffding upper bound under the same symbol. The two formulas for `ε_c` and `δ_c` are
Equations (15a) and (15b) in both versions. The paper gives an upper bound for `ε_c`; this file tests the guarantee at
this upper endpoint. If the guarantee fails at the endpoint, no smaller `ε_c` can hold with the same `δ_c`.

## The results

All examples have two clients, `ε_ℓ = 0.5`, `δ_ℓ = 10⁻⁶`, and noise scale `s = √(8 log 1250000) ≈ 10.5976`
(`csbSigma_eq`). The changed record belongs to client 1 (index `0` in Lean). Its update is `+e/2` in one dataset
and `-e/2` in the other. All other updates are zero.

* `csb_local_dp`: with this noise scale the noisy update of a client is `(0.5, 10⁻⁶)`-indistinguishable for each
  pair of updates at distance at most one. So the local hypothesis is true in the examples.
* `csb_example_law`: the released law is an explicit mixture of a point mass and Gaussian laws.
* **Example A (v1 and v2)**: `p = (0.001, 1)`, `n = (1, 1000)`, so `q = (1, 0.001)`; 1025 public coordinates.
  Client 2 always takes part, so there is no empty round. `csb_v1v2_values`: `exp ε_c < 1.001719` and
  `δ_c < 1.001 · 10⁻⁹`. `csb_v1v2_gain`: an explicit event has `P - exp ε_c · Q > 2.4 · 10⁻⁵`.
  `csb_v1_fails` (v1, `δ'` is the Hoeffding bound; this is a statement about v1 only under the participating-client
  sum reading of Equation (13), see modelling choice 1) and `csb_v2_fails_no_empty` (v2, `δ'` is the exact
  probability, which is zero): the guarantee of Theorem 2 as printed fails for these parameters.
  `csb_v1v2_fails` gives the same for each `δ'` in `[0, 10⁻⁶]`.
* **Example B (v2 only)**: `p = (0.001, 0.001)`, `n = (4, 4)`, so `q = (1/4, 1/4)`; one public coordinate.
  `csb_v2_prob` gives the exact probability that the released coordinate is positive. `csb_v2_values`:
  `exp ε_c < 1.0002841` and `δ_c < 1.0003 · 10⁻⁶`. `csb_v2_gain`: the event "the coordinate is positive" has
  `P - exp ε_c · Q > 8 · 10⁻⁶`. `csb_v2_fails`: the guarantee of Theorem 2 as printed fails for these parameters.

## The proof

The average of `k` independent noises `N(0, s² I)` is `N(0, (s² / k) I)` (`csb_noise_average`). So the
number of participants changes the covariance of the released average. In Example A the coordinates that contain
only noise permit an accurate inference about participation. In Example B the event "the coordinate is positive"
excludes the empty rounds.

Example B: an empty round releases exactly zero, and zero is not positive. The event removes the empty rounds. In the
other rounds the two datasets give `Φ(x)` and `Φ(-x)`. The bound `Φ x ≥ 1/2 + 0.39 x` on `[0, 1/20]` is sufficient.

Example A: coordinates 2 to 1025 contain only noise. The event asks that the sum of their squares is below
`768 s²` and that the first coordinate is positive. If client 1 is absent, the sum has mean `1024 s²`, and
the Chernoff bound gives probability at most `10⁻⁸`. If client 1 takes part, the sum has mean `512 s²`, and the
complement has probability at most `10⁻²⁰`. So, if the event occurs, client 1 took part with high posterior
probability. The factor `p 1` then multiplies both probabilities and does not reduce their ratio.

## Where the printed proof does not go through, according to the report

* Equation (A.1) compares the original aggregate with an experiment in which client `i` gives no update.
* Equation (B.4) uses the local sample-level guarantee to compare an aggregate that contains the client with an
  aggregate that does not contain it. The local sample-level guarantee does not give this inequality. The absence of
  the client also changes the denominator of the average and the noise variance.
* Equation (B.2) removes the condition "client `i` does not take part" from the probability of the
  participating set. This is not possible in general. The condition that the number of participants is near its
  mean can also make the participations dependent.

## Modelling choices (from the report; compare them with the paper)

1. *Aggregation*: the release is the average over the clients that take part, not the sum and not the average over
   all clients. This agrees with Equation (13) of v2. Equation (13) of v1 has a factor `1 / ν` and its summation
   index does not agree with the index of the summand, so the printed expression has no unique meaning. Example A
   uses the reading "sum over the participating clients". Then `ν = 1` in Example A, because client 2 always takes
   part, and there is no empty round. The general model has no factor `ν`, so Example B is not a claim about v1.
2. *Empty round*: in v2 an empty round keeps the previous model. The previous public coordinates are zero, so the
   release is zero (`csbAverage ∅ u = 0`). Example A has no empty round.
3. *Noise*: each participating client adds its own noise `N(0, s² I)` with `s = Δ √(2 log (1.25 / δ_ℓ)) / ε_ℓ`
   (`csbSigma`). The sensitivity is `Δ = 1`, because the clipping threshold is `1 / 2`. The server averages the
   noisy updates.
4. *Local sampling*: one local step, batch size one, sampling without replacement, `q i = 1 / n i`.
5. *Losses*: the losses are linear, so the update depends only on the record. We identify a record with its update.
   A private coordinate can stay fixed; it is not in the model.
6. *The observer* sees only the released public coordinates, not the set of participants and not their number.
   The paper gives the server more information (in v2 also the number of received messages). The events of the two
   examples use only the released public coordinates. More information for the observer cannot repair a violation
   that is already present on the released model.
7. *The number `δ'`*: `2 exp (-2 β² N)` in v1 (`csbHoeffding`) and the exact probability of the bad count
   event (Equation (16)) in v2 (`csbBadCount`). Equation (16) of v2 uses the inclusive threshold
   `|count - mean| ≥ β N`. This file uses the strict threshold `|count - mean| > β N`. The two probabilities are
   different in general (two clients, `p = (1/2, 1/2)`, `β = 1/2`: the inclusive value is `1/2`, the strict value is
   `0`). In Examples A and B no count is exactly at the threshold, so the two probabilities are equal (`10⁻⁶` for
   Example B with `β = 0.75`, and `0` for Example A with `β = 3`); the later audit has a proof of this.
8. *The formulas for `ε_c` and `δ_c`*: the report prints them only with numbers. The general form with the two maxima
   is from the script that the referee used for the numbers (a working file; it is not in the repository).

## Verdicts for each version (from the later audit)

* v2, Example A: the guarantee as printed fails. This is also true with the Hoeffding value of Appendix A for `δ'`
  (`csb_v1v2_fails` covers each `δ'` in `[0, 10⁻⁶]`).
* v2, Example B: the guarantee as printed fails with the actual count probability of Equation (16), which is `10⁻⁶`.
  With the Hoeffding value for `β = 0.75` (about `0.21`) the event of Example B is not against the bound.
* v1, Example A: this depends on a reading. With the reading "sum over the participating clients" of Equation (13)
  the guarantee fails. The printed expression itself has no unique meaning.
* v1, Example B: no claim.

## Limits

* Each example is a mathematical instance with linear losses. It is not an attack on a trained model.
* The examples are about Theorem 2 only. According to the report, Theorem 1 has the extra assumption `ε_ℓ ≤ 1`, and
  Theorem 2 does not repeat it. The examples use `ε_ℓ = 0.5`, so this assumption does not exclude them.
  This file proves nothing about Theorem 1.
* Example A uses `β = 3`. Then `β N` is more than the number of clients. According to the later audit, Theorem 2
  permits each positive `β` in both versions (v2 says that values below one are typical), and no other condition of
  Theorem 2 (a minimum number of clients, a minimum sampling rate, a minimum number of local steps) excludes the
  examples. For v2 the value `β = 0.75` in Example B is sufficient.
* The local guarantee of each client is not affected (`csb_local_dp`). The file does not give a corrected central
  bound.

## Earlier work

The statement is from arXiv 2509.25906. The report checked v1 and v2, and did not read the journal text. The report
found no earlier note of these examples.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### The model of one round -/

/-- The data: record `j` of client `i` is identified with its (noiseless, clipped) local update `D i j`. This is
possible for linear losses and one local step with batch size one. -/
abbrev CsbData (N d : ℕ) (n : Fin N → ℕ) := ∀ i : Fin N, Fin (n i) → EuclideanSpace ℝ (Fin d)

/-- All updates have norm at most `1 / 2` (the clipping threshold). -/
def CsbClipped {N d : ℕ} {n : Fin N → ℕ} (D : CsbData N d n) : Prop := ∀ i j, ‖D i j‖ ≤ 1 / 2

/-- The sample-level neighbouring relation: the two datasets differ at most in ONE record `j` of ONE client `i`
(replacement; the sizes stay the same). -/
def CsbNeighbour {N d : ℕ} {n : Fin N → ℕ} (D D' : CsbData N d n) : Prop :=
  ∃ i, ∃ j, (∀ i', i' ≠ i → D i' = D' i') ∧ ∀ j', j' ≠ j → D i j' = D' i j'

/-- The Gaussian calibration for sensitivity one: `s = √(2 log (1.25 / δ)) / ε`. -/
noncomputable def csbSigma (ε δ : ℝ) : ℝ := √(2 * Real.log (5 / 4 / δ)) / ε

/-- The probability that exactly the clients in `S` take part. -/
noncomputable def csbPartWeight {N : ℕ} (p : Fin N → ℝ) (S : Finset (Fin N)) : ℝ :=
  ∏ i, if i ∈ S then p i else 1 - p i

/-- The average of the vectors `u i` over the participating set `S`. For `S = ∅` the value is `0`: the
release of an empty round is the previous model, and the previous public coordinates are zero (rule of v2). -/
noncomputable def csbAverage {N d : ℕ} (S : Finset (Fin N))
    (u : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, u i

/-- **The law of the released public coordinates after one round.** The set `S` of participants has weight
`csbPartWeight p S`. Client `i` draws one record `J i` uniformly from its `n i` records. Each client has its own noise
`z i` with law `N(0, s² I)`. The release is the average of `D i (J i) + z i` over `S`. -/
noncomputable def csbRoundLaw {N d : ℕ} {n : Fin N → ℕ} (p : Fin N → ℝ) (s : ℝ)
    (D : CsbData N d n) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ S : Finset (Fin N), ∑ J : (∀ i, Fin (n i)),
    ENNReal.ofReal (csbPartWeight p S * ∏ i, (n i : ℝ)⁻¹) •
      (Measure.pi fun _ : Fin N => isoGaussian (EuclideanSpace ℝ (Fin d)) s).map
        fun z => csbAverage S fun i => D i (J i) + z i

/-! ### The guarantee as printed -/

/-- The multiplier `exp ε_c` of Theorem 2 of arXiv 2509.25906 as printed:
`1 + max_i p_i (exp (2 q_i ε_ℓ) - 1) / (1 - δ')`. -/
noncomputable def csbFactor {N : ℕ} (p q : Fin N → ℝ) (ε δ' : ℝ) : ℝ :=
  1 + (⨆ i, p i * (Real.exp (2 * q i * ε) - 1)) / (1 - δ')

/-- The central `ε_c` of Theorem 2 as printed: the logarithm of `csbFactor`. -/
noncomputable def csbEps {N : ℕ} (p q : Fin N → ℝ) (ε δ' : ℝ) : ℝ := Real.log (csbFactor p q ε δ')

/-- The central `δ_c` of Theorem 2 as printed: `δ' + max_i p_i q_i δ_ℓ / (1 - δ')`. -/
noncomputable def csbDelta {N : ℕ} (p q : Fin N → ℝ) (δ δ' : ℝ) : ℝ :=
  δ' + (⨆ i, p i * q i * δ) / (1 - δ')

/-- The value of `δ'` in v1: the Hoeffding bound `2 exp (-2 β² N)`. -/
noncomputable def csbHoeffding (N : ℕ) (β : ℝ) : ℝ := 2 * Real.exp (-2 * β ^ 2 * N)

/-- The value of `δ'` in v2: the probability that the number of participants differs from its mean by more than
`β N` (the bad count event, Equation (16) of v2, with a strict threshold; see modelling choice 7). -/
noncomputable def csbBadCount {N : ℕ} (p : Fin N → ℝ) (β : ℝ) : ℝ :=
  ∑ S : Finset (Fin N), if β * N < |(S.card : ℝ) - ∑ i, p i| then csbPartWeight p S else 0

/-- **The guarantee of Theorem 2 as printed, for the model of this file.** For all clipped neighbouring datasets
the two released laws are `(ε_c, δ_c)`-close, where the noise has the calibration `csbSigma ε δ` and `q i = 1 / n i`.
The relation `CsbNeighbour` is symmetric, so this contains both directions. -/
def CsbPrintedGuarantee {N : ℕ} (d : ℕ) (n : Fin N → ℕ) (p : Fin N → ℝ) (ε δ δ' : ℝ) : Prop :=
  ∀ D D' : CsbData N d n, CsbClipped D → CsbClipped D' → CsbNeighbour D D' →
    Indist (Curve.approx (csbEps p (fun i => (n i : ℝ)⁻¹) ε δ')
        (ENNReal.ofReal (csbDelta p (fun i => (n i : ℝ)⁻¹) δ δ')))
      (csbRoundLaw p (csbSigma ε δ) D) (csbRoundLaw p (csbSigma ε δ) D')

/-! ### The example data -/

/-- The example data: record `0` of client 1 (index `0`) has the update `a · e₀`. All other records have the
update zero. -/
noncomputable def csbExample {d : ℕ} (n : Fin 2 → ℕ) (a : ℝ) : CsbData 2 (d + 1) n := fun i j =>
  if i = 0 ∧ (j : ℕ) = 0 then EuclideanSpace.single 0 a else 0

/-- The law `N(v, σ² I)`. -/
noncomputable def csbShift {d : ℕ} (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (isoGaussian (EuclideanSpace ℝ (Fin d)) σ).map fun x => v + x

instance {d : ℕ} (σ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (csbShift σ v) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The explicit mixture for two clients. The terms are: empty round; only client 2; only client 1, with the special
record drawn or not drawn; both clients, with the special record drawn or not drawn. -/
noncomputable def csbMixture (d : ℕ) (p₁ p₂ q s a : ℝ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  ENNReal.ofReal ((1 - p₁) * (1 - p₂)) • Measure.dirac 0 +
  ENNReal.ofReal ((1 - p₁) * p₂) • csbShift s 0 +
  ENNReal.ofReal (p₁ * (1 - p₂) * q) • csbShift s (EuclideanSpace.single 0 a) +
  ENNReal.ofReal (p₁ * (1 - p₂) * (1 - q)) • csbShift s 0 +
  ENNReal.ofReal (p₁ * p₂ * q) • csbShift (s / √2) (EuclideanSpace.single 0 (a / 2)) +
  ENNReal.ofReal (p₁ * p₂ * (1 - q)) • csbShift (s / √2) 0

/-! ### Gaussian facts -/

/-- The characteristic function of `N(0, σ² I)`. -/
private theorem csb_charFun_iso {d : ℕ} (σ : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (isoGaussian (EuclideanSpace ℝ (Fin d)) σ) t
      = Complex.exp (((-(σ ^ 2 * ‖t‖ ^ 2) / 2 : ℝ)) : ℂ) := by
  rw [isoGaussian, charFun_map_smul, charFun_stdGaussian, norm_smul, ← Complex.ofReal_pow, mul_pow,
    Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-- The average is a measurable function. -/
private theorem csb_measurable_average {N d : ℕ} (S : Finset (Fin N)) :
    Measurable (csbAverage (d := d) S) := by
  unfold csbAverage
  fun_prop

/-- **The average of `k` independent noises `N(0, s² I)` is `N(0, (s² / k) I)`.** -/
theorem csb_noise_average {N d : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty) (s : ℝ) :
    (Measure.pi fun _ : Fin N => isoGaussian (EuclideanSpace ℝ (Fin d)) s).map (csbAverage S)
      = isoGaussian (EuclideanSpace ℝ (Fin d)) (s / √(S.card : ℝ)) := by
  have : IsProbabilityMeasure ((Measure.pi fun _ : Fin N =>
      isoGaussian (EuclideanSpace ℝ (Fin d)) s).map (csbAverage S)) :=
    (Measure.isProbabilityMeasure_map_iff (csb_measurable_average S).aemeasurable).2 inferInstance
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply Measure.ext_of_charFun
  ext t
  rw [csb_charFun_iso, charFun_apply, integral_map (csb_measurable_average S).aemeasurable
    (by fun_prop)]
  have h : ∀ z : Fin N → EuclideanSpace ℝ (Fin d),
      Complex.exp ((inner ℝ (csbAverage S z) t : ℝ) * Complex.I)
        = ∏ i, (if i ∈ S then
          Complex.exp ((inner ℝ (z i) ((S.card : ℝ)⁻¹ • t) : ℝ) * Complex.I) else 1) := by
    intro z
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← Complex.exp_sum, csbAverage, real_inner_smul_left,
      sum_inner, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    simp [real_inner_smul_right]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : EuclideanSpace ℝ (Fin d)) => if i ∈ S then
          Complex.exp ((inner ℝ x ((S.card : ℝ)⁻¹ • t) : ℝ) * Complex.I) else 1)]
  have h2 : ∀ i, (∫ x : EuclideanSpace ℝ (Fin d), (if i ∈ S then
          Complex.exp ((inner ℝ x ((S.card : ℝ)⁻¹ • t) : ℝ) * Complex.I) else 1)
          ∂(isoGaussian (EuclideanSpace ℝ (Fin d)) s))
      = if i ∈ S then Complex.exp (((-(s ^ 2 * ‖(S.card : ℝ)⁻¹ • t‖ ^ 2) / 2 : ℝ)) : ℂ) else 1 := by
    intro i
    split_ifs
    · rw [← charFun_apply, csb_charFun_iso]
    · simp
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, div_pow, Real.sq_sqrt hc.le, Real.norm_eq_abs, mul_pow, sq_abs]
  push_cast
  have : (S.card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

/-- The probability of the half-space `{x | 0 < x i}` under `N(v, σ² I)` is `Φ (v i / σ)`. -/
theorem csb_half {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((isoGaussian (EuclideanSpace ℝ (Fin d)) σ).map fun x => v + x).real {x | 0 < x i}
      = Phi (v i / σ) := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 := isoGaussian_map_inner (E := EuclideanSpace ℝ (Fin d)) 1
    (e := -EuclideanSpace.single i 1) (by simp)
  have h0 : isoGaussian (EuclideanSpace ℝ (Fin d)) ((1 : ℝ≥0) : ℝ) = stdGaussian _ := by
    simp [isoGaussian]
  rw [h0, one_pow] at h1
  rw [Phi, ← h1, isoGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    map_measureReal_apply (by fun_prop) hm, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hae : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun x => inner ℝ (-EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d)) x) {v i / σ} = 0 := by
    rw [h1]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton _
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hae
  refine measureReal_congr ?_
  have hae' := measure_eq_zero_iff_ae_notMem.1 hae
  filter_upwards [hae'] with x hx
  simp only [mem_preimage, mem_singleton_iff, inner_neg_left, EuclideanSpace.inner_single_left,
    map_one, one_mul] at hx
  refine propext ?_
  change (0 < (v + σ • x) i) ↔ inner ℝ (-EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d)) x ≤ v i / σ
  simp only [inner_neg_left, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [le_iff_lt_or_eq, or_iff_left hx, lt_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- The moment generating function of the square of a standard normal variable. -/
private theorem csb_mgf_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)
      = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  have : 1 / 2 - t ≠ 0 := by linarith
  have : 1 - 2 * t ≠ 0 := by linarith
  field_simp

/-- The function `exp (t x²)` is integrable for `t < 1 / 2`. -/
private theorem csb_integrable_sq {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have h1 := csb_mgf_sq ht
  rw [integral_undef h] at h1
  have : 0 < (√(1 - 2 * t))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  linarith

/-- The moment generating function of a sum of `T.card` squares of standard normal variables. -/
private theorem csb_mgf_sum {d : ℕ} (T : Finset (Fin d)) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun y : Fin d → ℝ => Real.exp (t * ∑ j ∈ T, y j ^ 2))
        (Measure.pi fun _ => gaussianReal 0 1) ∧
      mgf (fun y : Fin d → ℝ => ∑ j ∈ T, y j ^ 2) (Measure.pi fun _ => gaussianReal 0 1) t
        = (√(1 - 2 * t))⁻¹ ^ T.card := by
  have h : (fun y : Fin d → ℝ => Real.exp (t * ∑ j ∈ T, y j ^ 2))
      = fun y => ∏ j, (if j ∈ T then Real.exp (t * y j ^ 2) else 1) := by
    funext y
    rw [Finset.prod_ite_mem, Finset.univ_inter, ← Real.exp_sum, Finset.mul_sum]
  constructor
  · rw [h]
    refine Integrable.fintype_prod (f := fun j x => if j ∈ T then Real.exp (t * x ^ 2) else 1) ?_
    intro j
    by_cases hj : j ∈ T
    · simpa [hj] using csb_integrable_sq ht
    · simp [hj]
  · rw [mgf, h, integral_fintype_prod_eq_prod
      (f := fun j (x : ℝ) => if j ∈ T then Real.exp (t * x ^ 2) else 1)]
    have h2 : ∀ j, ∫ x : ℝ, (if j ∈ T then Real.exp (t * x ^ 2) else 1) ∂(gaussianReal 0 1)
        = if j ∈ T then (√(1 - 2 * t))⁻¹ else 1 := by
      intro j
      split_ifs
      · exact csb_mgf_sq ht
      · simp
    simp_rw [h2]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Isotropic noise has independent normal coordinates. -/
private theorem csb_iso_eq_pi {d : ℕ} (σ : ℝ) :
    isoGaussian (EuclideanSpace ℝ (Fin d)) σ = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      fun y => σ • WithLp.toLp 2 y := by
  rw [isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The Chernoff bound for the lower tail of a sum of squares of noise coordinates. -/
theorem csb_chi_low {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (T : Finset (Fin d)) {c t : ℝ} (ht : 0 ≤ t) :
    (isoGaussian (EuclideanSpace ℝ (Fin d)) σ).real {x | ∑ j ∈ T, x j ^ 2 < c * σ ^ 2}
      ≤ Real.exp (t * c) * (√(1 + 2 * t))⁻¹ ^ T.card := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∑ j ∈ T, x j ^ 2 < c * σ ^ 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [csb_iso_eq_pi, map_measureReal_apply (by fun_prop) hm]
  obtain ⟨h1, h2⟩ := csb_mgf_sum T (t := -t) (by linarith)
  have h := measure_le_le_exp_mul_mgf c (neg_nonpos.2 ht) h1
  rw [h2] at h
  simp only [neg_neg, mul_neg, sub_neg_eq_add] at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [mem_preimage, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum] at hy ⊢
  have : 0 < σ ^ 2 := by positivity
  nlinarith

/-- The Chernoff bound for the upper tail of a sum of squares of noise coordinates. -/
theorem csb_chi_high {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (T : Finset (Fin d)) {c t : ℝ} (ht : 0 ≤ t)
    (ht' : t < 1 / 2) :
    (isoGaussian (EuclideanSpace ℝ (Fin d)) σ).real {x | c * σ ^ 2 ≤ ∑ j ∈ T, x j ^ 2}
      ≤ Real.exp (-(t * c)) * (√(1 - 2 * t))⁻¹ ^ T.card := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | c * σ ^ 2 ≤ ∑ j ∈ T, x j ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [csb_iso_eq_pi, map_measureReal_apply (by fun_prop) hm]
  obtain ⟨h1, h2⟩ := csb_mgf_sum T ht'
  have h := measure_ge_le_exp_mul_mgf c ht h1
  rw [h2, neg_mul] at h
  refine (measureReal_mono ?_).trans h
  intro y hy
  simp only [mem_preimage, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum] at hy ⊢
  have : 0 < σ ^ 2 := by positivity
  nlinarith

/-- A linear lower bound of the normal CDF near zero. -/
theorem csb_Phi_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 20) : 1 / 2 + 39 / 100 * x ≤ Phi x := by
  have h0 : Phi 0 = 1 / 2 := by
    have := Phi_neg 0
    rw [neg_zero] at this
    linarith
  have hphi : ∀ y ∈ Icc (0 : ℝ) (1 / 20), 39 / 100 ≤ phi y := by
    intro y hy
    rw [phi_eq]
    have h1 : √(2 * Real.pi) ≤ 251 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [Real.pi_lt_d4]
    have h2 : 1 - 1 / 800 ≤ Real.exp (-y ^ 2 / 2) := by
      have := Real.add_one_le_exp (-y ^ 2 / 2)
      nlinarith [hy.1, hy.2]
    have h3 : (100 / 251 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [show (100 / 251 : ℝ) = (251 / 100)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) h1
    calc (39 / 100 : ℝ) ≤ 100 / 251 * (1 - 1 / 800) := by norm_num
      _ ≤ _ := by gcongr
  have := (convex_Icc (0 : ℝ) (1 / 20)).mul_sub_le_image_sub_of_le_deriv
    (f := Phi) continuous_Phi.continuousOn
    (fun y _ => (hasDerivAt_Phi y).differentiableAt.differentiableWithinAt)
    (C := 39 / 100) (fun y hy => by
      rw [(hasDerivAt_Phi y).deriv]; exact hphi y (interior_subset hy))
    0 ⟨le_rfl, by norm_num⟩ x ⟨hx, hx'⟩ hx
  rw [h0] at this
  linarith

/-- The Gaussian tail bound of Mills type: `x Φ(-x) ≤ φ(x)`. -/
private theorem csb_mills (x : ℝ) : x * Phi (-x) ≤ phi x := by
  have hlim : Tendsto phi atBot (𝓝 0) := by
    have h : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
    rw [h, ← mul_zero (√(2 * Real.pi))⁻¹]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    have h2 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_abs_atBot_atTop |>.congr fun x => sq_abs x
    refine (tendsto_neg_atTop_atBot.comp (h2.atTop_div_const (r := 2) (by norm_num))).congr ?_
    intro y
    simp [neg_div]
  have hint : Integrable fun t : ℝ => -t * phi t := by
    have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (-(√(2 * Real.pi))⁻¹)
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [phi_eq]
    rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
    ring
  have h1 : ∫ t in Iic (-x), -t * phi t = phi (-x) - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_phi t) hint.integrableOn hlim
  have h2 : Phi (-x) = ∫ t in Iic (-x), phi t := by
    unfold Phi
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        fun t _ => gaussianPDFReal_nonneg 0 1 t)]
    rfl
  rw [phi_neg, sub_zero] at h1
  rw [h2, ← h1, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul x)
    hint.integrableOn measurableSet_Iic fun t ht => ?_
  have : x ≤ -t := by linarith [mem_Iic.1 ht]
  exact mul_le_mul_of_nonneg_right this (phi_pos t).le

/-! ### The law of one round for the example data -/

/-- The released law for a fixed set of participants and fixed records. -/
private theorem csb_law_of_set {N d : ℕ} (S : Finset (Fin N)) (s : ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : Fin N => isoGaussian (EuclideanSpace ℝ (Fin d)) s).map
        (fun z => csbAverage S fun i => u i + z i)
      = if S = ∅ then Measure.dirac 0 else csbShift (s / √(S.card : ℝ)) (csbAverage S u) := by
  split_ifs with h
  · subst h
    simp [csbAverage, Measure.map_const]
  · rw [csbShift, ← csb_noise_average (Finset.nonempty_iff_ne_empty.2 h) s,
      Measure.map_map (by fun_prop) (csb_measurable_average S)]
    congr 1
    funext z
    simp [csbAverage, Finset.sum_add_distrib, smul_add]

private theorem csb_sum_draw {n : Fin 2 → ℕ} (h0 : 0 < n 0) (h1 : 0 < n 1) (A B : ℝ) :
    ∑ J : (∀ i, Fin (n i)), (n 0 : ℝ)⁻¹ * (n 1 : ℝ)⁻¹ * (if (J 0 : ℕ) = 0 then A else B)
      = (n 0 : ℝ)⁻¹ * A + (1 - (n 0 : ℝ)⁻¹) * B := by
  have h : ∀ k : ℕ, 0 < k → ∑ j : Fin k, (if (j : ℕ) = 0 then A else B) = A + (k - 1) * B := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Fin.sum_univ_succ]
    simp
  have h0' : (n 0 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (n 1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [← Finset.mul_sum, Fintype.sum_equiv (piFinTwoEquiv fun i => Fin (n i))
    (fun J => if (J 0 : ℕ) = 0 then A else B) (fun x => if (x.1 : ℕ) = 0 then A else B)
    (fun J => rfl), Fintype.sum_prod_type]
  have h2 : ∀ x : Fin (n 0), ∑ _y : Fin (n 1), (if (x : ℕ) = 0 then A else B)
      = (n 1 : ℝ) * (if (x : ℕ) = 0 then A else B) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => h2 x, ← Finset.mul_sum, h _ h0]
  field_simp

private theorem csb_real_smul_add {Ω : Type*} [MeasurableSpace Ω] {w : ℝ} (hw : 0 ≤ w)
    (P : Measure Ω) (A : Set Ω) : (ENNReal.ofReal w • P).real A = w * P.real A := by
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hw]

/-- The probability of an event as a finite sum. -/
private theorem csb_roundLaw_real {N d : ℕ} {n : Fin N → ℕ} {p : Fin N → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (s : ℝ) (D : CsbData N d n) (A : Set (EuclideanSpace ℝ (Fin d))) :
    (csbRoundLaw p s D).real A = ∑ S : Finset (Fin N), csbPartWeight p S *
      ∑ J : (∀ i, Fin (n i)), (∏ i, (n i : ℝ)⁻¹) *
        ((if S = ∅ then Measure.dirac 0
          else csbShift (s / √(S.card : ℝ)) (csbAverage S fun i => D i (J i)))).real A := by
  have hw : ∀ S, 0 ≤ csbPartWeight p S := fun S => Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact hp0 i
    · linarith [hp1 i]
  have hprod : 0 ≤ ∏ i, (n i : ℝ)⁻¹ := Finset.prod_nonneg fun i _ => by positivity
  simp only [csbRoundLaw, csb_law_of_set, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul]
  have hfin : ∀ (S : Finset (Fin N)) (J : ∀ i, Fin (n i)),
      ENNReal.ofReal (csbPartWeight p S * ∏ i, (n i : ℝ)⁻¹) *
        (if S = ∅ then Measure.dirac 0
          else csbShift (s / √(S.card : ℝ)) (csbAverage S fun i => D i (J i))) A ≠ ⊤ := by
    intro S J
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    split_ifs <;> exact measure_ne_top _ _
  rw [ENNReal.toReal_sum fun S _ => ENNReal.sum_ne_top.2 fun J _ => hfin S J]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.toReal_sum fun J _ => hfin S J, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hw S) hprod), mul_assoc]

/-- The released law is a finite measure for all parameters. -/
instance csbRoundLaw_finite {N d : ℕ} {n : Fin N → ℕ} (p : Fin N → ℝ) (s : ℝ)
    (D : CsbData N d n) : IsFiniteMeasure (csbRoundLaw p s D) := by
  refine ⟨?_⟩
  simp only [csbRoundLaw, csb_law_of_set, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul]
  refine ENNReal.sum_lt_top.2 fun S _ => ENNReal.sum_lt_top.2 fun J _ => ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  split_ifs <;> exact measure_lt_top _ _

/-- The probability of an event for the example data. -/
theorem csb_example_real {d : ℕ} {n : Fin 2 → ℕ} (h0 : 0 < n 0) (h1 : 0 < n 1) {p : Fin 2 → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (s a : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    (csbRoundLaw p s (csbExample n a)).real A =
      (1 - p 0) * (1 - p 1) * (Measure.dirac 0 : Measure (EuclideanSpace ℝ (Fin (d + 1)))).real A +
      (1 - p 0) * p 1 * (csbShift s 0).real A +
      p 0 * (1 - p 1) * ((n 0 : ℝ)⁻¹ * (csbShift s (EuclideanSpace.single 0 a)).real A +
        (1 - (n 0 : ℝ)⁻¹) * (csbShift s 0).real A) +
      p 0 * p 1 * ((n 0 : ℝ)⁻¹ * (csbShift (s / √2) (EuclideanSpace.single 0 (a / 2))).real A +
        (1 - (n 0 : ℝ)⁻¹) * (csbShift (s / √2) 0).real A) := by
  have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [csb_roundLaw_real hp0 hp1, hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← csb_sum_draw h0 h1, ← csb_sum_draw h0 h1]
  have hc : ∀ x : ℝ, ∑ J : (∀ i, Fin (n i)), (n 0 : ℝ)⁻¹ * (n 1 : ℝ)⁻¹ * x = x := by
    intro x
    have := csb_sum_draw h0 h1 x x
    simp only [ite_self] at this
    rw [this]; ring
  have e0 : ∀ J : (∀ i, Fin (n i)), csbAverage {0} (fun i => csbExample (d := d) n a i (J i))
      = if (J 0 : ℕ) = 0 then EuclideanSpace.single 0 a else 0 := by
    intro J; simp [csbAverage, csbExample]
  have e1 : ∀ J : (∀ i, Fin (n i)), csbAverage {1} (fun i => csbExample (d := d) n a i (J i))
      = 0 := by
    intro J; simp [csbAverage, csbExample]
  have e2 : ∀ J : (∀ i, Fin (n i)), csbAverage {0, 1} (fun i => csbExample (d := d) n a i (J i))
      = if (J 0 : ℕ) = 0 then EuclideanSpace.single 0 (a / 2) else 0 := by
    intro J
    rw [csbAverage, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    simp only [csbExample, true_and, one_ne_zero, false_and, ite_false, add_zero]
    split_ifs
    · ext k
      by_cases hk : k = 0 <;> simp [hk]; ring
    · simp
  have c2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  simp only [e0, e1, e2, c2, Fin.prod_univ_two, csbPartWeight, ite_true, hc,
    Finset.singleton_ne_empty, ite_false, Finset.card_singleton, Nat.cast_one, Real.sqrt_one, div_one,
    Finset.insert_ne_empty, Nat.cast_ofNat, Finset.notMem_empty, Finset.mem_singleton,
    Finset.mem_insert, zero_ne_one, one_ne_zero, or_true, or_false]
  have hs : ∀ (c : Prop) [Decidable c] (σ : ℝ) (v w : EuclideanSpace ℝ (Fin (d + 1))),
      (csbShift σ (if c then v else w)).real A
        = if c then (csbShift σ v).real A else (csbShift σ w).real A := by
    intro c _ σ v w; split_ifs <;> rfl
  simp only [hs]
  ring

/-- **The released law for the example data is the explicit mixture `csbMixture`.** -/
theorem csb_example_law {d : ℕ} {n : Fin 2 → ℕ} (h0 : 0 < n 0) (h1 : 0 < n 1) {p : Fin 2 → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (s a : ℝ) :
    csbRoundLaw p s (csbExample (d := d) n a)
      = csbMixture d (p 0) (p 1) (n 0 : ℝ)⁻¹ s a := by
  have hq0 : 0 ≤ (n 0 : ℝ)⁻¹ := by positivity
  have hq1 : (n 0 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h0)
  have a0 := hp0 0
  have a1 := hp0 1
  have b0 := sub_nonneg.2 (hp1 0)
  have b1 := sub_nonneg.2 (hp1 1)
  have b2 := sub_nonneg.2 hq1
  have hf : ∀ (w : ℝ) (P : Measure (EuclideanSpace ℝ (Fin (d + 1)))) [IsFiniteMeasure P],
      IsFiniteMeasure (ENNReal.ofReal w • P) := fun w P _ => P.smul_finite ENNReal.ofReal_ne_top
  have hf2 : IsFiniteMeasure (csbMixture d (p 0) (p 1) (n 0 : ℝ)⁻¹ s a) := by
    unfold csbMixture
    infer_instance
  ext A hA
  rw [← measureReal_eq_measureReal_iff, csb_example_real h0 h1 hp0 hp1, csbMixture]
  repeat rw [measureReal_add_apply]
  repeat rw [csb_real_smul_add (by positivity)]
  ring

/-! ### The noise scale and the local guarantee -/

private theorem csb_exp_quarter : Real.exp (1 / 4) < 1.28403 := by
  refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  norm_num
  exact Real.exp_one_lt_d9.trans (by norm_num)

private theorem csb_exp_neg_half : Real.exp (-(1 / 2)) < 0.6066 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  norm_num
  exact Real.exp_neg_one_lt_d9.trans (by norm_num)

/-- The noise scale of the examples is `√(8 log 1250000)`. -/
theorem csbSigma_eq : csbSigma (1 / 2) (1 / 10 ^ 6) = √(8 * Real.log 1250000) := by
  rw [csbSigma, show (5 / 4 / (1 / 10 ^ 6) : ℝ) = 1250000 by norm_num,
    show 8 * Real.log 1250000 = 2 ^ 2 * (2 * Real.log 1250000) by ring,
    Real.sqrt_mul (by positivity) (2 * Real.log 1250000), Real.sqrt_sq (by norm_num)]
  ring

/-- The noise scale of the examples is between 10 and 11 (its value is `10.5976...`). -/
theorem csbSigma_bounds : 10 < csbSigma (1 / 2) (1 / 10 ^ 6) ∧
    csbSigma (1 / 2) (1 / 10 ^ 6) < 11 := by
  rw [csbSigma_eq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    have : (13 : ℝ) < Real.log 1250000 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num), show (13 : ℝ) = (13 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc Real.exp 1 ^ 13 < 2.7182818286 ^ 13 := by
            gcongr; exact Real.exp_one_lt_d9
        _ < _ := by norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    have : Real.log 1250000 < 15 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num), show (15 : ℝ) = (15 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (1250000 : ℝ) < 2.7182818283 ^ 15 := by norm_num
        _ < _ := by gcongr; exact Real.exp_one_gt_d9
    linarith

/-- **The local guarantee is true.** With the calibration of the examples, two updates at distance at most one
give `(0.5, 10⁻⁶)`-close noisy updates. -/
theorem csb_local_dp {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖x - y‖ ≤ 1) :
    Indist (Curve.approx (1 / 2) (ENNReal.ofReal (1 / 10 ^ 6)))
      (csbShift (csbSigma (1 / 2) (1 / 10 ^ 6)) x) (csbShift (csbSigma (1 / 2) (1 / 10 ^ 6)) y) := by
  obtain ⟨hs1, -⟩ := csbSigma_bounds
  have hsq : csbSigma (1 / 2) (1 / 10 ^ 6) ^ 2 = 8 * Real.log 1250000 := by
    rw [csbSigma_eq, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
  set s := csbSigma (1 / 2) (1 / 10 ^ 6)
  have hs : 0 < s := by linarith
  have h1 := ((isoGaussian_isGDPNoise (E := EuclideanSpace ℝ (Fin d)) hs).shift (y - x)).mono
    (Curve.gdp_mono (show ‖y - x‖ / s ≤ 1 / s by rw [norm_sub_rev]; gcongr))
  have h2 := (h1.approx_of_gdp (by positivity) (ε := 1 / 2) (by norm_num)).map
    (f := fun z => x + z) (by fun_prop)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have e : (fun z => x + z) ∘ (fun z => z + (y - x)) = fun z => y + z := by
    funext z; simp only [Function.comp]; abel
  rw [e] at h2
  refine h2.mono (Curve.approx_mono le_rfl ?_)
  refine tsub_le_self.trans ?_
  rw [← ofReal_Phi]
  refine ENNReal.ofReal_le_ofReal ?_
  set r := s / 2 - 1 / (2 * s) with hr
  have harg : -(1 / 2) / (1 / s) + 1 / s / 2 = -r := by
    rw [hr]; field_simp; ring
  rw [harg]
  have hinv : 1 / (2 * s) ≤ 1 / 20 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr2 : s ^ 2 / 4 - 1 / 2 ≤ r ^ 2 := by
    have : r ^ 2 = s ^ 2 / 4 - 1 / 2 + (1 / (2 * s)) ^ 2 := by
      rw [hr]; field_simp; ring
    rw [this]
    linarith [sq_nonneg (1 / (2 * s))]
  have hm := csb_mills r
  have hP := Phi_pos (-r)
  have hexp : Real.exp (-r ^ 2 / 2) ≤ 1.28403 / 1250000 := by
    calc Real.exp (-r ^ 2 / 2) ≤ Real.exp (1 / 4 - Real.log 1250000) := by
          apply Real.exp_le_exp.2; rw [hsq] at hr2; linarith
      _ = Real.exp (1 / 4) / 1250000 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
      _ ≤ _ := by gcongr; exact csb_exp_quarter.le
  have hpi : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le ?_)
    nlinarith [Real.pi_gt_three]
  have : phi r ≤ 1 / 2 * (1.28403 / 1250000) := by
    rw [phi_eq]; gcongr
  have h3 : Phi (-r) ≤ r * Phi (-r) := by nlinarith
  linarith [show (1 / 2 * (1.28403 / 1250000) : ℝ) ≤ 1 / 10 ^ 6 by norm_num]

/-- One event with a sufficient gain excludes an `(ε, δ)` bound. -/
private theorem csb_not_indist {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {A : Set Ω} (hA : MeasurableSet A) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : Real.exp ε * Q.real A + δ < P.real A) :
    ¬ Indist (Curve.approx ε (ENNReal.ofReal δ)) Q P := by
  intro hI
  have h1 := indist_approx_iff.1 hI A hA
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ] at h2
  simp only [measureReal_def] at h
  linarith

/-- The two example datasets differ in one record of client 1. -/
theorem csb_example_neighbour {d : ℕ} {n : Fin 2 → ℕ} (h0 : 0 < n 0) (a b : ℝ) :
    CsbNeighbour (csbExample (d := d) n a) (csbExample n b) := by
  refine ⟨0, ⟨0, h0⟩, fun i hi => ?_, fun j hj => ?_⟩
  · funext j; simp [csbExample, hi]
  · have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [csbExample, this]

/-- The example data obey the clipping threshold. -/
theorem csb_example_clipped {d : ℕ} {n : Fin 2 → ℕ} {a : ℝ} (ha : |a| ≤ 1 / 2) :
    CsbClipped (csbExample (d := d) n a) := by
  intro i j
  unfold csbExample
  split_ifs
  · simpa using ha
  · simp

/-- The three parts of the printed bound under bounds on the two maxima. -/
private theorem csb_printed_le {N : ℕ} [NeZero N] {p q : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {ε δ δ' c c' : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h0 : 0 ≤ δ')
    (h1 : δ' ≤ 1 / 10 ^ 6)
    (hc : ∀ i, p i * (Real.exp (2 * q i * ε) - 1) ≤ c) (hc' : ∀ i, p i * q i * δ ≤ c') :
    Real.exp (csbEps p q ε δ') = csbFactor p q ε δ' ∧
      csbFactor p q ε δ' ≤ 1 + c * 1.000002 ∧
      0 ≤ csbDelta p q δ δ' ∧ csbDelta p q δ δ' ≤ δ' + c' * 1.000002 := by
  have hd : 0 < 1 - δ' := by linarith
  have hinv : (1 - δ')⁻¹ ≤ 1.000002 := by
    rw [inv_le_comm₀ hd (by norm_num)]
    refine le_trans ?_ (sub_le_sub_left h1 1)
    norm_num
  have a1 : 0 ≤ ⨆ i, p i * (Real.exp (2 * q i * ε) - 1) := Real.iSup_nonneg fun i =>
    mul_nonneg (hp i) (sub_nonneg.2 (Real.one_le_exp (by have := hq i; positivity)))
  have a2 : 0 ≤ ⨆ i, p i * q i * δ := Real.iSup_nonneg fun i => by
    have := hp i; have := hq i; positivity
  have b1 := ciSup_le hc
  have b2 := ciSup_le hc'
  have hdi : 0 ≤ (1 - δ')⁻¹ := (inv_pos.2 hd).le
  refine ⟨Real.exp_log ?_, ?_, ?_, ?_⟩
  · unfold csbFactor; positivity
  · unfold csbFactor; rw [div_eq_mul_inv]; gcongr; exact a1.trans b1
  · unfold csbDelta; positivity
  · unfold csbDelta; rw [div_eq_mul_inv]; gcongr; exact a2.trans b2

private theorem csb_Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this
  linarith

/-! ### Example B: version v2, one public coordinate -/

/-- Example B: with `β = 0.75` the bad count event is "both clients take part", with probability `10⁻⁶`. -/
theorem csb_v2_badCount : csbBadCount (fun _ : Fin 2 => (1 / 1000 : ℝ)) (3 / 4) = 1 / 10 ^ 6 := by
  have hU : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have c2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [csbBadCount, hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, c2]
  simp only [csbPartWeight, Fin.sum_univ_two, Fin.prod_univ_two, Finset.card_empty,
    Finset.card_singleton]
  norm_num [abs_of_pos, abs_of_neg]

/-- **Example B, exact probability** that the released coordinate is positive. The term after `p (2 - p)` is the
difference `D` of the report. It changes its sign with `a`. -/
theorem csb_v2_prob {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s) (a : ℝ) :
    (csbRoundLaw (fun _ => p) s (csbExample (d := 0) (fun _ => 4) a)).real {x | 0 < x 0}
      = (p * (2 - p) + p * (1 / 4) * ((1 - p) * (2 * Phi (a / s) - 1)
          + p * (2 * Phi (a / (√2 * s)) - 1))) / 2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < x 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hz : (Measure.dirac (0 : EuclideanSpace ℝ (Fin (0 + 1)))).real {x | 0 < x 0} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ hm]
    simp
  rw [csb_example_real (by norm_num) (by norm_num) (fun _ => hp0) (fun _ => hp1), hz]
  simp only [csbShift, csb_half hs, csb_half (div_pos hs h2)]
  have e : a / 2 / (s / √2) = a / (√2 * s) := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    rw [this]
  simp only [PiLp.single_apply, PiLp.zero_apply, zero_div, ite_true, e, csb_Phi_zero]
  push_cast
  ring

/-- Example B: the printed values `exp ε_c < 1.0002841` and `δ_c < 1.0003 · 10⁻⁶`. -/
theorem csb_v2_values :
    csbFactor (fun _ : Fin 2 => (1 / 1000 : ℝ)) (fun _ => ((4 : ℕ) : ℝ)⁻¹) (1 / 2) (1 / 10 ^ 6)
        < 1.0002841 ∧
      csbDelta (fun _ : Fin 2 => (1 / 1000 : ℝ)) (fun _ => ((4 : ℕ) : ℝ)⁻¹) (1 / 10 ^ 6)
        (1 / 10 ^ 6) < 1.0003 / 10 ^ 6 := by
  obtain ⟨-, h1, -, h2⟩ := csb_printed_le (p := fun _ : Fin 2 => (1 / 1000 : ℝ))
    (q := fun _ => ((4 : ℕ) : ℝ)⁻¹) (ε := 1 / 2) (δ := 1 / 10 ^ 6) (δ' := 1 / 10 ^ 6)
    (c := 0.00028403) (c' := 1 / 4 / 10 ^ 9) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ => by
      have := csb_exp_quarter
      rw [show 2 * ((4 : ℕ) : ℝ)⁻¹ * (1 / 2) = 1 / 4 by norm_num]
      linarith) (fun _ => by norm_num)
  exact ⟨h1.trans_lt (by norm_num), h2.trans_lt (by norm_num)⟩

/-- **Example B, the violation.** For the event "the coordinate is positive" the gain `P - exp ε_c · Q` is more
than `8 · 10⁻⁶`. The printed `δ_c` is less than `1.0003 · 10⁻⁶`. -/
theorem csb_v2_gain :
    csbFactor (fun _ : Fin 2 => (1 / 1000 : ℝ)) (fun _ => ((4 : ℕ) : ℝ)⁻¹) (1 / 2) (1 / 10 ^ 6) *
        (csbRoundLaw (fun _ => 1 / 1000) (csbSigma (1 / 2) (1 / 10 ^ 6))
          (csbExample (d := 0) (fun _ => 4) (-(1 / 2)))).real {x | 0 < x 0} + 8 / 10 ^ 6
      < (csbRoundLaw (fun _ => 1 / 1000) (csbSigma (1 / 2) (1 / 10 ^ 6))
          (csbExample (d := 0) (fun _ => 4) (1 / 2))).real {x | 0 < x 0} := by
  obtain ⟨hs1, hs2⟩ := csbSigma_bounds
  have hm := csb_v2_values.1
  set s := csbSigma (1 / 2) (1 / 10 ^ 6)
  have hs : 0 < s := by linarith
  rw [csb_v2_prob (by norm_num) (by norm_num) hs, csb_v2_prob (by norm_num) (by norm_num) hs,
    neg_div, neg_div, Phi_neg, Phi_neg]
  have h1 : 1 / 2 + 39 / 100 * 0.0454 ≤ Phi (1 / 2 / s) := by
    refine (csb_Phi_lower (by norm_num) (by norm_num)).trans (Phi_strictMono.monotone ?_)
    rw [le_div_iff₀ hs]
    linarith
  have h2 : 1 / 2 ≤ Phi (1 / 2 / (√2 * s)) :=
    csb_Phi_zero.symm.le.trans (Phi_strictMono.monotone (by positivity))
  set x := Phi (1 / 2 / s)
  set y := Phi (1 / 2 / (√2 * s))
  set m := csbFactor (fun _ : Fin 2 => (1 / 1000 : ℝ)) (fun _ => ((4 : ℕ) : ℝ)⁻¹) (1 / 2)
    (1 / 10 ^ 6)
  have hx1 : x < 1 := Phi_lt_one _
  have hy1 : y < 1 := Phi_lt_one _
  set Q := (1 / 1000 * (2 - 1 / 1000) + 1 / 1000 * (1 / 4) * ((1 - 1 / 1000) * (2 * (1 - x) - 1)
      + 1 / 1000 * (2 * (1 - y) - 1))) / 2 with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; linarith
  have hQ1 : Q ≤ 1 / 1000 := by rw [hQ]; linarith
  have h3 : m * Q ≤ Q + 0.0002841 * (1 / 1000) := by nlinarith
  refine (add_le_add_left h3 _).trans_lt ?_
  rw [hQ]
  linarith

/-- **Example B (v2).** The guarantee of Theorem 2 of arXiv 2509.25906v2 as printed fails for these parameters:
`p = (0.001, 0.001)`, four records for each client, `ε_ℓ = 0.5`, `δ_ℓ = 10⁻⁶`, `β = 0.75`, one public coordinate. -/
theorem csb_v2_fails :
    ¬ CsbPrintedGuarantee 1 (fun _ : Fin 2 => 4) (fun _ => 1 / 1000) (1 / 2) (1 / 10 ^ 6)
      (csbBadCount (fun _ : Fin 2 => (1 / 1000 : ℝ)) (3 / 4)) := by
  rw [csb_v2_badCount]
  intro h
  have h1 := h (csbExample (d := 0) (fun _ => 4) (-(1 / 2))) (csbExample (fun _ => 4) (1 / 2))
    (csb_example_clipped (by norm_num [abs_of_pos])) (csb_example_clipped (by norm_num [abs_of_pos]))
    (csb_example_neighbour (by norm_num) _ _)
  obtain ⟨e, -, hd, -⟩ := csb_printed_le (p := fun _ : Fin 2 => (1 / 1000 : ℝ))
    (q := fun _ => ((4 : ℕ) : ℝ)⁻¹) (ε := 1 / 2) (δ := 1 / 10 ^ 6) (δ' := 1 / 10 ^ 6)
    (c := 1) (c' := 1) (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ => by
      have := csb_exp_quarter
      rw [show 2 * ((4 : ℕ) : ℝ)⁻¹ * (1 / 2) = 1 / 4 by norm_num]
      linarith) (fun _ => by norm_num)
  have hA : MeasurableSet {x : EuclideanSpace ℝ (Fin (0 + 1)) | 0 < x 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine csb_not_indist hA hd ?_ h1
  rw [e]
  have hg := csb_v2_gain
  have hv := csb_v2_values.2
  have h8 : (1.0003 / 10 ^ 6 : ℝ) < 8 / 10 ^ 6 := by norm_num
  linarith

/-- The released law of the example data is a probability measure. -/
theorem csb_law_isProbability {d : ℕ} {n : Fin 2 → ℕ} (h0 : 0 < n 0) (h1 : 0 < n 1)
    {p : Fin 2 → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (s a : ℝ) :
    IsProbabilityMeasure (csbRoundLaw p s (csbExample (d := d) n a)) := by
  refine ⟨?_⟩
  have h := csb_example_real (d := d) h0 h1 hp0 hp1 s a univ
  simp only [probReal_univ] at h
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, h]
  ring

/-! ### Example A: versions v1 and v2, no empty round -/

/-- Example A: the participation probabilities `(0.001, 1)`. -/
noncomputable def csbRatesA : Fin 2 → ℝ := ![1 / 1000, 1]

/-- Example A: the dataset sizes `(1, 1000)`, so the record sampling rates are `(1, 0.001)`. -/
def csbSizesA : Fin 2 → ℕ := ![1, 1000]

private theorem csbRatesA_mem (i : Fin 2) : 0 ≤ csbRatesA i ∧ csbRatesA i ≤ 1 := by
  fin_cases i <;> norm_num [csbRatesA]

/-- Example A: the event. Coordinate `0` is positive, and the sum of the squares of the other 1024 coordinates is
less than `768 s² = 0.75 · 1024 s²`. -/
def csbEventA (s : ℝ) : Set (EuclideanSpace ℝ (Fin (1024 + 1))) :=
  {x | 0 < x 0 ∧ ∑ j ∈ Finset.univ.erase 0, x j ^ 2 < 768 * s ^ 2}

private theorem csb_card : (Finset.univ.erase (0 : Fin (1024 + 1))).card = 1024 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The event of Example A is measurable. -/
theorem csb_measurableSet_eventA (s : ℝ) : MeasurableSet (csbEventA s) := by
  have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin (1024 + 1)) | 0 < x 0} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin (1024 + 1)) |
      ∑ j ∈ Finset.univ.erase 0, x j ^ 2 < 768 * s ^ 2} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

/-- If client 1 is absent, the event has probability at most `10⁻⁸`. -/
theorem csb_absent_le {s : ℝ} (hs : 0 < s) : (csbShift s 0).real (csbEventA s) ≤ 1 / 10 ^ 8 := by
  have h := csb_chi_low (d := 1024 + 1) hs (Finset.univ.erase 0) (c := 768) (t := 1 / 6)
    (by norm_num)
  have e : csbShift s (0 : EuclideanSpace ℝ (Fin (1024 + 1))) = isoGaussian _ s := by
    simp [csbShift]
  rw [e]
  refine (measureReal_mono fun x hx => hx.2).trans (h.trans ?_)
  have hsq : (√(1 + 2 * (1 / 6) : ℝ))⁻¹ ^ 2 = 3 / 4 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [csb_card, show (1024 : ℕ) = 2 * 512 by norm_num, pow_mul, hsq,
    show (1 / 6 * 768 : ℝ) = (512 : ℕ) * (1 / 4) by norm_num, Real.exp_nat_mul, ← mul_pow]
  calc (Real.exp (1 / 4) * (3 / 4)) ^ 512 ≤ (1.28403 * (3 / 4) : ℝ) ^ 512 := by
        gcongr; exact csb_exp_quarter.le
    _ = ((1.28403 * (3 / 4) : ℝ) ^ 8) ^ 64 := by rw [← pow_mul]
    _ ≤ (0.7405 : ℝ) ^ 64 := by gcongr; norm_num
    _ ≤ _ := by norm_num

/-- If client 1 takes part, the noise energy is at least `768 s²` with probability at most `10⁻²⁰`. -/
theorem csb_present_compl {s : ℝ} (hs : 0 < s) (b : ℝ) :
    (csbShift (s / √2) (EuclideanSpace.single (0 : Fin (1024 + 1)) b)).real
      {x | 768 * s ^ 2 ≤ ∑ j ∈ Finset.univ.erase 0, x j ^ 2} ≤ 1 / 10 ^ 20 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h := csb_chi_high (d := 1024 + 1) (div_pos hs h2) (Finset.univ.erase 0) (c := 1536)
    (t := 1 / 6) (by norm_num) (by norm_num)
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin (1024 + 1)) |
      768 * s ^ 2 ≤ ∑ j ∈ Finset.univ.erase 0, x j ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : (fun x => EuclideanSpace.single (0 : Fin (1024 + 1)) b + x) ⁻¹'
      {x : EuclideanSpace ℝ (Fin (1024 + 1)) |
        768 * s ^ 2 ≤ ∑ j ∈ Finset.univ.erase 0, x j ^ 2}
      = {x | 1536 * (s / √2) ^ 2 ≤ ∑ j ∈ Finset.univ.erase 0, x j ^ 2} := by
    ext x
    have hsum : ∑ j ∈ Finset.univ.erase 0,
        (EuclideanSpace.single (0 : Fin (1024 + 1)) b + x) j ^ 2
        = ∑ j ∈ Finset.univ.erase 0, x j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [PiLp.add_apply, PiLp.single_apply, ite_eq_right (Finset.ne_of_mem_erase hj), zero_add]
    have hvar : 1536 * (s / √2) ^ 2 = 768 * s ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    simp only [mem_preimage, mem_ofPred_eq, hsum, hvar]
  rw [csbShift, map_measureReal_apply (by fun_prop) hm, hpre]
  refine h.trans ?_
  have hsq : (√(1 - 2 * (1 / 6) : ℝ))⁻¹ ^ 2 = 3 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [csb_card, show (1024 : ℕ) = 2 * 512 by norm_num, pow_mul, hsq,
    show (-(1 / 6 * 1536) : ℝ) = (512 : ℕ) * (-(1 / 2)) by norm_num, Real.exp_nat_mul, ← mul_pow]
  calc (Real.exp (-(1 / 2)) * (3 / 2)) ^ 512 ≤ (0.6066 * (3 / 2) : ℝ) ^ 512 := by
        gcongr; exact csb_exp_neg_half.le
    _ = ((0.6066 * (3 / 2) : ℝ) ^ 8) ^ 64 := by rw [← pow_mul]
    _ ≤ (0.471 : ℝ) ^ 64 := by gcongr; norm_num
    _ ≤ _ := by norm_num

/-- **Example A, the released law**: `0.999 · N(0, s² I) + 0.001 · N(a e₀ / 2, (s² / 2) I)`. -/
theorem csb_exampleA_law (s a : ℝ) :
    csbRoundLaw csbRatesA s (csbExample (d := 1024) csbSizesA a)
      = ENNReal.ofReal (1 - 1 / 1000) • csbShift s 0 +
        ENNReal.ofReal (1 / 1000) • csbShift (s / √2) (EuclideanSpace.single 0 (a / 2)) := by
  rw [csb_example_law (by simp [csbSizesA]) (by simp [csbSizesA]) (fun i => (csbRatesA_mem i).1)
    (fun i => (csbRatesA_mem i).2)]
  simp [csbMixture, csbRatesA, csbSizesA]

private theorem csb_exampleA_real (s a : ℝ) (A : Set (EuclideanSpace ℝ (Fin (1024 + 1)))) :
    (csbRoundLaw csbRatesA s (csbExample (d := 1024) csbSizesA a)).real A
      = (1 - 1 / 1000) * (csbShift s 0).real A +
        1 / 1000 * (csbShift (s / √2) (EuclideanSpace.single 0 (a / 2))).real A := by
  have hf : ∀ (w : ℝ) (P : Measure (EuclideanSpace ℝ (Fin (1024 + 1)))) [IsFiniteMeasure P],
      IsFiniteMeasure (ENNReal.ofReal w • P) := fun w P _ => P.smul_finite ENNReal.ofReal_ne_top
  rw [csb_exampleA_law, measureReal_add_apply, csb_real_smul_add (by norm_num),
    csb_real_smul_add (by norm_num)]

private theorem csb_printedA {δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' ≤ 1 / 10 ^ 6) :
    Real.exp (csbEps csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 2) δ')
        = csbFactor csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 2) δ' ∧
      csbFactor csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 2) δ' < 1.001719 ∧
      0 ≤ csbDelta csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 10 ^ 6) δ' ∧
      csbDelta csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 10 ^ 6) δ' ≤ δ' + 1.000002 / 10 ^ 9 := by
  obtain ⟨a1, a2, a3, a4⟩ := csb_printed_le (p := csbRatesA) (q := fun i => (csbSizesA i : ℝ)⁻¹)
    (ε := 1 / 2) (δ := 1 / 10 ^ 6) (c := 0.0017182818286) (c' := 1 / 10 ^ 9)
    (fun i => (csbRatesA_mem i).1) (fun i => by positivity) (by norm_num) (by norm_num) h0 h1
    (fun i => by
      fin_cases i
      · have := Real.exp_one_lt_d9
        norm_num [csbRatesA, csbSizesA]
        linarith
      · have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 1000) (by norm_num)
          (by norm_num)
        norm_num [csbRatesA, csbSizesA] at h ⊢
        linarith)
    (fun i => by fin_cases i <;> norm_num [csbRatesA, csbSizesA])
  exact ⟨a1, a2.trans_lt (by norm_num), a3, a4.trans (by norm_num)⟩

/-- Example A: the printed values `exp ε_c < 1.001719` and `δ_c < 1.001 · 10⁻⁹`, for each `δ' ≤ 5 · 10⁻¹⁶`. This
contains v1 (`csb_v1_hoeffding`) and v2 (`csb_v2_badCountA`). -/
theorem csb_v1v2_values {δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' ≤ 5 / 10 ^ 16) :
    csbFactor csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 2) δ' < 1.001719 ∧
      csbDelta csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 10 ^ 6) δ' < 1.001 / 10 ^ 9 := by
  obtain ⟨-, a2, -, a4⟩ := csb_printedA h0 (h1.trans (by norm_num))
  exact ⟨a2, (a4.trans (add_le_add_left h1 _)).trans_lt (by norm_num)⟩

/-- **Example A, the violation.** For the event `csbEventA` the gain `P - exp ε_c · Q` is more than `2.4 · 10⁻⁵`. -/
theorem csb_v1v2_gain {δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' ≤ 1 / 10 ^ 6) :
    csbFactor csbRatesA (fun i => (csbSizesA i : ℝ)⁻¹) (1 / 2) δ' *
        (csbRoundLaw csbRatesA (csbSigma (1 / 2) (1 / 10 ^ 6))
          (csbExample (d := 1024) csbSizesA (-(1 / 2)))).real
            (csbEventA (csbSigma (1 / 2) (1 / 10 ^ 6))) + 24 / 10 ^ 6
      < (csbRoundLaw csbRatesA (csbSigma (1 / 2) (1 / 10 ^ 6))
          (csbExample (d := 1024) csbSizesA (1 / 2))).real
            (csbEventA (csbSigma (1 / 2) (1 / 10 ^ 6))) := by
  obtain ⟨hs1, hs2⟩ := csbSigma_bounds
  have hm := (csb_printedA h0 h1).2.1
  set s := csbSigma (1 / 2) (1 / 10 ^ 6)
  have hs : 0 < s := by linarith
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [csb_exampleA_real, csb_exampleA_real]
  have ha := csb_absent_le hs
  -- the half-line probabilities when client 1 takes part
  have hhalf : ∀ b : ℝ, (csbShift (s / √2) (EuclideanSpace.single (0 : Fin (1024 + 1)) b)).real
      {x | 0 < x 0} = Phi (b / (s / √2)) := by
    intro b
    rw [csbShift, csb_half (div_pos hs h2)]
    simp
  set t := 1 / 2 / 2 / (s / √2) with ht
  have hPhi : 1 / 2 + 39 / 100 * 0.032 ≤ Phi t := by
    refine (csb_Phi_lower (by norm_num) (by norm_num)).trans (Phi_strictMono.monotone ?_)
    rw [ht, le_div_iff₀ (div_pos hs h2), mul_div_assoc', div_le_iff₀ h2]
    linarith
  have hQ : (csbShift (s / √2) (EuclideanSpace.single (0 : Fin (1024 + 1)) (-(1 / 2) / 2))).real
      (csbEventA s) ≤ 1 - Phi t := by
    have hsub : csbEventA s ⊆ {x | 0 < x 0} := fun x hx => hx.1
    have h := measureReal_mono (μ := csbShift (s / √2)
      (EuclideanSpace.single (0 : Fin (1024 + 1)) (-(1 / 2) / 2))) hsub
    have e : -(1 / 2) / 2 / (s / √2) = -t := by rw [ht]; ring
    rwa [hhalf, e, Phi_neg] at h
  have hP : Phi t - 1 / 10 ^ 20 ≤
      (csbShift (s / √2) (EuclideanSpace.single (0 : Fin (1024 + 1)) (1 / 2 / 2))).real
        (csbEventA s) := by
    have hc := csb_present_compl hs (1 / 2 / 2)
    have hsub : {x : EuclideanSpace ℝ (Fin (1024 + 1)) | 0 < x 0} ⊆ csbEventA s ∪
        {x | 768 * s ^ 2 ≤ ∑ j ∈ Finset.univ.erase 0, x j ^ 2} := by
      intro x hx
      rcases lt_or_ge (∑ j ∈ Finset.univ.erase 0, x j ^ 2) (768 * s ^ 2) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have hu := (measureReal_mono (μ := csbShift (s / √2)
      (EuclideanSpace.single (0 : Fin (1024 + 1)) (1 / 2 / 2))) hsub).trans
      (measureReal_union_le _ _)
    rw [hhalf, ← ht] at hu
    linarith
  have hA0 : 0 ≤ (csbShift s (0 : EuclideanSpace ℝ (Fin (1024 + 1)))).real (csbEventA s) :=
    measureReal_nonneg
  have hQ0 : 0 ≤ (csbShift (s / √2)
      (EuclideanSpace.single (0 : Fin (1024 + 1)) (-(1 / 2) / 2))).real (csbEventA s) :=
    measureReal_nonneg
  generalize (csbShift s (0 : EuclideanSpace ℝ (Fin (1024 + 1)))).real (csbEventA s) = A at *
  generalize (csbShift (s / √2)
      (EuclideanSpace.single (0 : Fin (1024 + 1)) (-(1 / 2) / 2))).real (csbEventA s) = Q at *
  generalize (csbShift (s / √2)
      (EuclideanSpace.single (0 : Fin (1024 + 1)) (1 / 2 / 2))).real (csbEventA s) = P at *
  have h3 := mul_le_mul_of_nonneg_right hm.le
    (show 0 ≤ (1 - 1 / 1000) * A + 1 / 1000 * Q by linarith)
  linarith

/-- Example A: the printed guarantee fails for each `δ'` in `[0, 10⁻⁶]`. -/
theorem csb_v1v2_fails {δ' : ℝ} (h0 : 0 ≤ δ') (h1 : δ' ≤ 1 / 10 ^ 6) :
    ¬ CsbPrintedGuarantee (1024 + 1) csbSizesA csbRatesA (1 / 2) (1 / 10 ^ 6) δ' := by
  intro h
  have hI := h (csbExample (d := 1024) csbSizesA (-(1 / 2))) (csbExample csbSizesA (1 / 2))
    (csb_example_clipped (by norm_num [abs_of_pos])) (csb_example_clipped (by norm_num [abs_of_pos]))
    (csb_example_neighbour (by simp [csbSizesA]) _ _)
  obtain ⟨e, -, hd, hd'⟩ := csb_printedA h0 h1
  refine csb_not_indist (csb_measurableSet_eventA (csbSigma (1 / 2) (1 / 10 ^ 6))) hd ?_ hI
  rw [e]
  have hg := csb_v1v2_gain h0 h1
  have h8 : (1 / 10 ^ 6 + 1.000002 / 10 ^ 9 : ℝ) < 24 / 10 ^ 6 := by norm_num
  linarith

/-- Example A in v1: with `β = 3` the Hoeffding term is less than `5 · 10⁻¹⁶`. -/
theorem csb_v1_hoeffding : csbHoeffding 2 3 < 5 / 10 ^ 16 := by
  rw [csbHoeffding, show (-2 * 3 ^ 2 * ((2 : ℕ) : ℝ)) = (36 : ℕ) * (-1) by norm_num,
    Real.exp_nat_mul]
  calc 2 * Real.exp (-1) ^ 36 ≤ 2 * (0.36788 : ℝ) ^ 36 := by
        gcongr; exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    _ < _ := by norm_num

/-- Example A in v2: with `β = 3` the bad count event has probability zero. -/
theorem csb_v2_badCountA : csbBadCount csbRatesA 3 = 0 := by
  refine Finset.sum_eq_zero fun S _ => ite_eq_right ?_
  have h1 : (S.card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have h2 : (0 : ℝ) ≤ S.card := by positivity
  have h3 : ∑ i, csbRatesA i = 1.001 := by
    rw [Fin.sum_univ_two]; norm_num [csbRatesA]
  rw [h3, not_lt, abs_le]
  constructor <;> push_cast <;> linarith

/-- **Example A (v1).** The guarantee of Theorem 2 of arXiv 2509.25906v1 as printed fails for these parameters:
`p = (0.001, 1)`, dataset sizes `(1, 1000)`, `ε_ℓ = 0.5`, `δ_ℓ = 10⁻⁶`, `β = 3`, 1025 public coordinates. -/
theorem csb_v1_fails :
    ¬ CsbPrintedGuarantee (1024 + 1) csbSizesA csbRatesA (1 / 2) (1 / 10 ^ 6)
      (csbHoeffding 2 3) :=
  csb_v1v2_fails (by unfold csbHoeffding; positivity)
    (csb_v1_hoeffding.le.trans (by norm_num))

/-- **Example A (v2).** The same parameters as in `csb_v1_fails`, with the `δ'` of v2. No round is empty. -/
theorem csb_v2_fails_no_empty :
    ¬ CsbPrintedGuarantee (1024 + 1) csbSizesA csbRatesA (1 / 2) (1 / 10 ^ 6)
      (csbBadCount csbRatesA 3) :=
  csb_v1v2_fails csb_v2_badCountA.ge (csb_v2_badCountA.le.trans (by norm_num))

end DPLean
