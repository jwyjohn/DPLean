import DPLean.Sampling.PrivateSamplingRate
import DPLean.Sampling.RepeatedVersions

/-!
# Repeated DP-SGD releases with a sampling rate computed from the private size

| Choice | Setting |
|---|---|
| Adjacency | Add or remove the same record in every version. |
| Sampling | Independent Poisson bits and Gaussian noise with public standard deviation `σ` at each step. |
| Schedule | Fixed common sets and batch sizes. Step counts are public. The release has no divisor. A divisor must be public. |
| Observer | The lower bound uses one vector sum per version. The upper bound covers every noisy step. |
| Construction | In `jumpGrad` every common record contributes the unit vector `e`. The added record contributes zero. The norm bound follows from `PrivateRate.norm_jumpGrad_le`. |
| Space | A finite dimensional real inner product space with its Borel sets. The example requires a unit vector. |

## Results

* `versionSums_ge` takes any finite number `J` of versions, any natural shared counts `n j`
  and step counts `T j`, rates `q j, p j ∈ [0,1]` without and with the record, and `σ ≥ 0`.
  Each `V j` is positive and at least `σ² + n j · max (q j) (p j)`.
  For `d j = n j · (q j - p j)` and `L = Σ T j · (d j)² / V j`, the hockey stick divergence
    in both directions is at least `1 - (1 + exp ε)/(1 + L/4)` for every real `ε`.
  This is positive only for `L > 4 exp ε`.
  `versionSums_le_steps` transfers this lower bound to the observer of all steps.
* `tendsto_loaderLoss` takes batch sizes `k = j + m` for `j ≥ 0`, any integer `m ≥ 1`,
  sizes `k²` and `k² + 1`, any positive public counts `T j` and `σ ≥ 0`.
  The loader uses the reciprocal of the rounded up number of batches. For the example,
  both divergences tend to one for every real `ε` as the number of versions tends to infinity.
* `ratioLoss_le` takes any number `M` of steps, a finite set `D` with record `x`,
  shared active sets `A t ⊆ D.erase x` of size `N t`, integers `1 ≤ B t ≤ N t / 2`,
  and `σ > 0`. The same measurable contribution rule can use all earlier outputs.
  Only the contribution of `x` has a norm bound, one for every step and history.
  For rates `B t / N t` and `B t / (N t + 1)`, any `S ≥ Σ (B t / N t)²` and every real `ε`,
  both divergences are at most `exp((2 + 2a) S - ε)/4` where `a = exp(1/σ²) - 1`.
* `squareRatio_le` and `squareRatio_budget` use these same conditions, any constant
  public count `T ≥ 0` per version and `k = j + 2` with `B = k` and `N = k²`.
  The choice `S = T` covers all finite prefixes. For each positive real `δ` there is one
  nonnegative `ε` for all these runs.
* `square_fates` gives both conclusions on that schedule with the same `σ > 0` and
  `T ≥ 1` in any such space with a unit vector. The loader part is about the example
  `jumpGrad`, written as a product of separate version laws. The ratio part is about every
  admissible adaptive run on one cohort. Not in Lean: the example is also such a run on
  one cohort, because its contributions do not depend on earlier outputs.
* `patient_rate_gap` is an algebraic identity for any positive common count `n`
  and natural batch size `B` and added count `k`. With `p = B/(n+k)` and `q = B/n`,
  the change `n(p-q)` is `-kp` and has magnitude `kp`.

## Proof

The statistic weights each sum along `e` by `d j / V j`. Its mean gap is `L` and both
variances are at most `L`. The midpoint test uses the one sided variance inequality.
The loader changes from `1/k` to `1/(k+1)` at every version. The gap per step is at least
`1/2`, so a positive multiple of the harmonic sum bounds `L` from below.

For the ratio rule, `dominates_rateRun` gives a product of the common sampling bits
and the noisy contribution of `x`. Inactive bits have rate zero. The second moments
multiply. The mixture density relative to noise is `f ≥ 1/2`, so the reverse moment
uses `1/f ≤ 4 - 5f + 2f²`. The sum of squared rates is bounded by telescoping.

## Scope (not in Lean)

The size sequences are fixed. A guarantee over all data sets needs the supremum over
possible sequences. The loader example has a jump at every version, the worst position.
Not in Lean: jumps at every second version are also enough. The batch size must grow. With a fixed
batch size, one more batch per version and a constant step count, `L` stays bounded. Numerical, not in Lean,
for a uniform position within each batch and constant step count the expected contribution
of jumps to the series is finite. The chance of a jump is `1/k`.

Not in Lean. Reading a version sum from a final iterate requires a known starting point
and a known nonzero constant learning rate within each version, with no projection,
momentum or weight decay. Fixed epochs with a size dependent step count are outside
the result. These bounds give no practical choice of epsilon. The loader limit can be slow:
for one step per version and `σ = 1`, `L` is about `log J - 1.6` (numerical, not in Lean). There is no general
series criterion here for varying patient counts, rates and noise.

## Earlier work (not in Lean)

Partly known. For fixed contributions the product measure distinction follows from
*On equivalence of infinite product measures*. The private size issue appears in
arXiv 2405.20769v2, Section 9, and arXiv 2602.17454v1, Section 4.3.7 and Figure 8.
Neither passage quantifies the lifetime effect. *Differential Privacy for Growing
Databases* (arXiv 1803.06416) studies repeated analysis with decreasing budgets.
arXiv 1909.01502 and arXiv 2203.03594 give finite budgets for endless releases by other methods
(seen in search results only).
In this library, `PrivateSamplingRate` has one run at one jump and `RepeatedVersions` has public rates.
We did not find the comparison on this schedule. It follows easily from second
moments and the one sided variance inequality.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace DPLean.LifetimePrivateRates

open PrivateRate RepeatedVersions

noncomputable section

private lemma independent_stats {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 (μ i)) :
    MemLp (fun y : ι → Ω => ∑ i, f i (y i)) 2 (Measure.pi μ) ∧
    (∫ y, ∑ i, f i (y i) ∂Measure.pi μ) = ∑ i, ∫ x, f i x ∂μ i ∧
    Var[fun y => ∑ i, f i (y i); Measure.pi μ] = ∑ i, Var[f i; μ i] := by
  have h (i : ι) : MemLp (fun y : ι → Ω => f i (y i)) 2 (Measure.pi μ) :=
    (hf i).comp_measurePreserving (measurePreserving_eval μ i)
  refine ⟨memLp_finsetSum _ (fun i _ => h i), ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (h i).integrable (by norm_num)]
    exact Finset.sum_congr rfl fun i _ => integral_comp_eval (hf i).aestronglyMeasurable
  · rw [show (fun y : ι → Ω => ∑ i, f i (y i)) = ∑ i, fun y : ι → Ω => f i (y i) by
      funext y; simp]
    exact variance_sum_pi hf

section Lower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Record zero is present precisely when `b` is true. -/
def cohort (n : ℕ) (b : Bool) : Finset (Fin (n + 1)) :=
  if b then Finset.univ else Finset.univ.erase 0

/-- A version with `n` common records and the constant contributions of `jumpGrad`. -/
def blockLaw (n T : ℕ) (r : ℝ≥0∞) (σ : ℝ≥0) (e : E) (b : Bool) : Measure (Fin T → E) :=
  dpsgd (fun _ => r) (fun _ => σ) (jumpGrad e (0 : Fin (n+1)))
    (measurable_jumpGrad e 0) T (cohort n b)

private lemma block_prob (n T : ℕ) {r : ℝ≥0∞} (hr : r ≤ 1) (σ : ℝ≥0) (e : E) (b : Bool) :
    IsProbabilityMeasure (blockLaw n T r σ e b) :=
  isProbabilityMeasure_dpsgd (fun _ => hr) _ _ _ _

private lemma block_stats (n T : ℕ) {r : ℝ≥0∞} (hr : r ≤ 1) (σ : ℝ≥0) {e : E}
    (he : ‖e‖ = 1) (b : Bool) :
    let μ := (blockLaw n T r σ e b).map (fun y => ∑ t, y t)
    MemLp (fun y => inner ℝ e y) 2 μ ∧
    (∫ y, inner ℝ e y ∂μ) = T * (n * r.toReal) ∧
    Var[fun y => inner ℝ e y; μ] ≤ T * (n * r.toReal + (σ : ℝ)^2) := by
  let A : Finset (Fin (n+1)) := Finset.univ.erase 0
  have ha : A.card = n := by simp [A, Finset.card_erase_of_mem]
  have hsub : A ⊆ cohort n b := by cases b <;> simp [cohort, A]
  have hd : ∀ u ∈ cohort n b, u ∉ A → u = 0 := by simp [A]
  have hmap := dpsgd_jumpGrad_map hr σ he 0 hsub (Finset.notMem_erase _ _) hd T
  have := isProbabilityMeasure_countLaw hr σ A
  have hs := independent_stats (fun _ : Fin T => countLaw r σ A) (fun _ x => x)
    (fun _ => memLp_countLaw hr σ A)
  have hsum : Measurable (fun y : Fin T → E => ∑ t, y t) := by fun_prop
  have hinner : Measurable (fun y : E => inner ℝ e y) := by fun_prop
  have hp : Measurable (fun (y : Fin T → E) t => inner ℝ e (y t)) := by fun_prop
  have hs' : Measurable (fun y : Fin T → ℝ => ∑ t, y t) := by fun_prop
  rw [← hmap, memLp_map_measure_iff hs'.aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable hs'.aestronglyMeasurable,
    variance_map hs'.aemeasurable hp.aemeasurable] at hs
  dsimp only
  rw [memLp_map_measure_iff hinner.aestronglyMeasurable hsum.aemeasurable,
    integral_map hsum.aemeasurable hinner.aestronglyMeasurable,
    variance_map hinner.aemeasurable hsum.aemeasurable]
  simp only [Function.comp_def, inner_sum, blockLaw]
  refine ⟨hs.1, ?_, hs.2.2.le.trans ?_⟩
  · simpa [Function.comp_def, mean_countLaw hr, ha] using hs.2.1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T)
    simpa [ha] using variance_countLaw_le hr σ A

/-- The observer gets one vector sum for each version. -/
def versionSums (n T : ℕ → ℕ) (r : ℕ → ℝ≥0∞) (σ : ℝ≥0) (e : E) (b : Bool) (J : ℕ) :
    Measure (Fin J → E) :=
  Measure.pi fun j : Fin J => (blockLaw (n j) (T j) (r j) σ e b).map (fun y => ∑ t, y t)

private lemma sums_prob (n T : ℕ → ℕ) {r : ℕ → ℝ≥0∞} (σ : ℝ≥0) (e : E) (b : Bool)
    {J : ℕ} (hr : ∀ j : Fin J, r j ≤ 1) :
    IsProbabilityMeasure (versionSums n T r σ e b J) := by
  have : ∀ j : Fin J, IsProbabilityMeasure
      ((blockLaw (n j) (T j) (r j) σ e b).map (fun y => ∑ t, y t)) := fun j => by
    have := block_prob (n j) (T j) (hr j) σ e b
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  unfold versionSums
  infer_instance

private lemma weighted_stats (n T : ℕ → ℕ) {r : ℕ → ℝ≥0∞} (σ : ℝ≥0) {e : E}
    (he : ‖e‖ = 1) (b : Bool) {J : ℕ} (hr : ∀ j : Fin J, r j ≤ 1)
    (w V : ℕ → ℝ) (hV : ∀ j : Fin J, n j * (r j).toReal + (σ : ℝ)^2 ≤ V j) :
    let μ := versionSums n T r σ e b J
    let X := fun y : Fin J → E => ∑ j : Fin J, w j * inner ℝ e (y j)
    MemLp X 2 μ ∧
    (∫ y, X y ∂μ) = ∑ j : Fin J, w j * (T j * (n j * (r j).toReal)) ∧
    Var[X; μ] ≤ ∑ j : Fin J, w j ^ 2 * (T j * V j) := by
  let μ := fun j : Fin J => (blockLaw (n j) (T j) (r j) σ e b).map (fun y => ∑ t, y t)
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => by
    have := block_prob (n j) (T j) (hr j) σ e b
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h (j : Fin J) := block_stats (n j) (T j) (hr j) σ he b
  have hs := independent_stats μ (fun j y => w j * inner ℝ e y)
    (fun j => (h j).1.const_mul _)
  refine ⟨hs.1, hs.2.1.trans ?_, hs.2.2.le.trans ?_⟩
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (h j).2.1]
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [variance_const_mul]
    exact mul_le_mul_of_nonneg_left ((h j).2.2.trans
      (mul_le_mul_of_nonneg_left (hV j) (Nat.cast_nonneg _))) (sq_nonneg _)

/-- Squared mean gaps divided by the common variance bounds, summed over steps. -/
def separation (n T : ℕ → ℕ) (q p : ℕ → ℝ≥0∞) (V : ℕ → ℝ) (J : ℕ) : ℝ :=
  ∑ j : Fin J, T j * (n j * ((q j).toReal - (p j).toReal))^2 / V j

/-- Both directions for the observer of sums. Any positive common variance bounds suffice. -/
theorem versionSums_ge (n T : ℕ → ℕ) {q p : ℕ → ℝ≥0∞} (σ : ℝ≥0) {e : E}
    (he : ‖e‖ = 1) (V : ℕ → ℝ) (J : ℕ) (hq : ∀ j : Fin J, q j ≤ 1)
    (hp : ∀ j : Fin J, p j ≤ 1) (hv : ∀ j : Fin J, 0 < V j)
    (hV : ∀ j : Fin J, n j * max (q j).toReal (p j).toReal + (σ : ℝ)^2 ≤ V j) (ε : ℝ) :
    let P := versionSums n T q σ e false J
    let Q := versionSums n T p σ e true J
    ENNReal.ofReal (1 - (1 + Real.exp ε) / (1 + separation n T q p V J / 4)) ≤
      min (hockeyStick ε P Q) (hockeyStick ε Q P) := by
  intro P Q
  let d := fun j : ℕ => (n j : ℝ) * ((q j).toReal - (p j).toReal)
  let w := fun j => d j / V j
  let L := separation n T q p V J
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hv j).le
  rcases hL.eq_or_lt with hz | hl
  · change (0 : ℝ) = separation n T q p V J at hz
    rw [← hz, zero_div, add_zero, div_one, ENNReal.ofReal_of_nonpos (by linarith [Real.exp_pos ε])]
    exact zero_le
  have : IsProbabilityMeasure P := sums_prob n T σ e false hq
  have : IsProbabilityMeasure Q := sums_prob n T σ e true hp
  let X := fun y : Fin J → E => ∑ j : Fin J, w j * inner ℝ e (y j)
  have hm : Measurable X := by unfold X; fun_prop
  have h₁ := weighted_stats n T σ he false hq w V fun j =>
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) _) (hV j)
  have h₂ := weighted_stats n T σ he true hp w V fun j =>
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)) _) (hV j)
  have hvar : (∑ j : Fin J, w j ^ 2 * (T j * V j)) = L := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hv j
    unfold w d
    field_simp
  have hgap : (∫ y, X y ∂P) - (∫ y, X y ∂Q) = L := by
    rw [h₁.2.1, h₂.2.1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w d
    ring
  have v₁ : Var[X; P] ≤ L := h₁.2.2.trans_eq hvar
  have v₂ : Var[X; Q] ≤ L := h₂.2.2.trans_eq hvar
  have hh : 0 < L / 2 := by positivity
  have hs : (L / 2)^2 / L = L / 4 := by field_simp; ring
  have f := hockeyStick_ge_of_means hm h₁.1 h₂.1 hh hl (by linarith) v₁ v₂ ε
  have g := hockeyStick_ge_of_means hm.neg h₂.1.neg h₁.1.neg hh hl
    (by simp only [Pi.neg_apply, integral_neg]; linarith)
    (by rw [variance_neg]; exact v₂) (by rw [variance_neg]; exact v₁) ε
  rw [hs] at f g
  exact le_min f g

/-- Summing each version is measurable postprocessing of the full transcript. -/
theorem versionSums_le_steps (n T : ℕ → ℕ) {q p : ℕ → ℝ≥0∞} (σ : ℝ≥0) (e : E)
    (b c : Bool) (J : ℕ) (hq : ∀ j : Fin J, q j ≤ 1) (hp : ∀ j : Fin J, p j ≤ 1) (ε : ℝ) :
    hockeyStick ε (versionSums n T q σ e b J) (versionSums n T p σ e c J) ≤
    hockeyStick ε (Measure.pi fun j : Fin J => blockLaw (n j) (T j) (q j) σ e b)
      (Measure.pi fun j : Fin J => blockLaw (n j) (T j) (p j) σ e c) := by
  have h₁ : ∀ j : Fin J, IsProbabilityMeasure (blockLaw (n j) (T j) (q j) σ e b) :=
    fun j => block_prob _ _ (hq j) _ _ _
  have h₂ : ∀ j : Fin J, IsProbabilityMeasure (blockLaw (n j) (T j) (p j) σ e c) :=
    fun j => block_prob _ _ (hp j) _ _ _
  let f := fun (j : Fin J) (y : Fin (T j) → E) => ∑ t, y t
  have hf : ∀ j, Measurable (f j) := by intro j; unfold f; fun_prop
  refine le_trans ?_ (hockeyStick_map_le ε _ _
    (T := fun (y : (j : Fin J) → Fin (T j) → E) j => f j (y j))
    (by unfold f; fun_prop))
  rw [Measure.pi_map_pi (f := f) (fun j => (hf j).aemeasurable),
    Measure.pi_map_pi (f := f) (fun j => (hf j).aemeasurable)]
  exact le_rfl

/-- The loader reads the size of the cohort, including record zero when present. -/
def squareLoader (m : ℕ) (b : Bool) (j : ℕ) : ℝ≥0∞ :=
  loaderRate (j + m) ((j + m)^2 + if b then 1 else 0)

private lemma square_loader_facts (σ : ℝ≥0) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    let k := j + m
    let q := squareLoader m false j
    let p := squareLoader m true j
    q ≤ 1 ∧ p ≤ 1 ∧
    ((k^2 : ℕ) : ℝ) * max q.toReal p.toReal + (σ : ℝ)^2 ≤ k + (σ : ℝ)^2 ∧
    1 / 2 ≤ ((k^2 : ℕ) : ℝ) * (q.toReal - p.toReal) := by
  have hk : 0 < j + m := by omega
  let k := j + m
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have eq : squareLoader m false j = (k : ℝ≥0∞)⁻¹ := by
    simpa [squareLoader, pow_two, k] using loaderRate_mul (m := j + m) hk
  have ep : squareLoader m true j = ((k+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simpa [squareLoader, pow_two, k] using loaderRate_mul_add_one (m := j + m) hk
  dsimp only
  rw [eq, ep]
  refine ⟨ENNReal.inv_le_one.2 (by exact_mod_cast hk),
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 k), ?_⟩
  change ((k^2 : ℕ) : ℝ) * _ + _ ≤ (k : ℝ) + _ ∧ 1 / 2 ≤ ((k^2 : ℕ) : ℝ) * _
  rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  have hle : ((k : ℝ)+1)⁻¹ ≤ (k : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hk0 (show (k : ℝ) ≤ k + 1 by linarith)
  rw [max_eq_left hle]
  constructor
  · field_simp; exact le_rfl
  · rw [show (k : ℝ)^2 * ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹) = k / ((k : ℝ)+1) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    linarith

private lemma loader_term (σ : ℝ≥0) {m : ℕ} (hm : 0 < m) (j t : ℕ) (ht : 0 < t) :
    1 / ((j + m : ℕ) : ℝ) ≤ 4 * (1 + (σ : ℝ)^2) *
      (t * (((j + m)^2 : ℕ) * ((squareLoader m false j).toReal -
        (squareLoader m true j).toReal))^2 / (((j+m : ℕ) : ℝ) + (σ : ℝ)^2)) := by
  let k : ℝ := (j + m : ℕ)
  let d : ℝ := (((j + m)^2 : ℕ) : ℝ) *
    ((squareLoader m false j).toReal - (squareLoader m true j).toReal)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ j + m by omega)
  have h0 : 0 < k := by linarith
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hd : 1 / 2 ≤ d := (square_loader_facts σ hm j).2.2.2
  have hs : 1 ≤ 4 * ((t : ℝ) * d^2) := by
    nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg d)]
  change 1 / k ≤ 4 * (1 + (σ : ℝ)^2) * (t * d^2 / (k + (σ : ℝ)^2))
  rw [← mul_div_assoc, div_le_div_iff₀ h0 (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (σ : ℝ)),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ k * (1 + (σ : ℝ)^2) by positivity)]

private lemma loader_diverges (σ : ℝ≥0) {m : ℕ} (hm : 0 < m) {T : ℕ → ℕ} (hT : ∀ j, 0 < T j) :
    Tendsto (separation (fun j => (j+m)^2) T (squareLoader m false) (squareLoader m true)
      (fun j => ((j+m : ℕ) : ℝ) + (σ : ℝ)^2)) atTop atTop := by
  let f := fun j : ℕ => (T j : ℝ) * ((((j + m)^2 : ℕ) : ℝ) *
    ((squareLoader m false j).toReal - (squareLoader m true j).toReal))^2 /
    (((j+m : ℕ) : ℝ) + (σ : ℝ)^2)
  have hn : ¬ Summable f := by
    intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff m).mp
    exact Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => loader_term σ hm j _ (hT j)) (h.mul_left (4 * (1 + (σ : ℝ)^2)))
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := f) (fun j => by unfold f; positivity)).mp hn
  exact h.congr fun J => (Fin.sum_univ_eq_sum_range f J).symm

/-- Direction `b` compares the run with presence bit `b` against its neighbour. -/
def loaderLoss (m : ℕ) (T : ℕ → ℕ) (σ : ℝ≥0) (e : E) (ε : ℝ) (b : Bool) (J : ℕ) : ℝ≥0∞ :=
  hockeyStick ε (versionSums (fun j => (j+m)^2) T (squareLoader m b) σ e b J)
    (versionSums (fun j => (j+m)^2) T (squareLoader m (!b)) σ e (!b) J)

/-- Positive public step counts, starting batch size at least one. -/
theorem tendsto_loaderLoss {m : ℕ} (hm : 0 < m) {T : ℕ → ℕ} (hT : ∀ j, 0 < T j)
    (σ : ℝ≥0) {e : E} (he : ‖e‖ = 1) (ε : ℝ) (b : Bool) :
    Tendsto (loaderLoss m T σ e ε b) atTop (𝓝 1) := by
  let V := fun j => ((j+m : ℕ) : ℝ) + (σ : ℝ)^2
  let L := separation (fun j => (j+m)^2) T (squareLoader m false) (squareLoader m true) V
  have h : Tendsto (fun J => 1 + L J / 4) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((loader_diverges σ hm hT).atTop_div_const (by norm_num))
  have hl : Tendsto (fun J => ENNReal.ofReal (1 - (1 + Real.exp ε) / (1 + L J / 4)))
      atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((h.const_div_atTop (1 + Real.exp ε)).const_sub 1)
  have hf := square_loader_facts σ hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro J
    have hg := versionSums_ge (fun j => (j+m)^2) T σ he V J
      (fun j => (hf j).1) (fun j => (hf j).2.1) (fun j => by unfold V; positivity)
      (fun j => (hf j).2.2.1) ε
    cases b
    · exact (le_min_iff.mp hg).1
    · exact (le_min_iff.mp hg).2
  · intro J
    have hr : ∀ j : Fin J, squareLoader m b j ≤ 1 := by
      intro j
      cases b
      · exact (hf j).1
      · exact (hf j).2.1
    have := sums_prob (fun j => (j+m)^2) T σ e b hr
    exact iSup₂_le fun _ _ => tsub_le_self.trans prob_le_one

end Lower

section Moments

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private def HasMomentBound (P Q : Measure Ω) (c : ℝ) : Prop :=
  ∃ f : Ω → ℝ≥0∞, Measurable f ∧ P = Q.withDensity f ∧
    (∫⁻ x, f x ^ 2 ∂Q) ≤ ENNReal.ofReal (Real.exp c)

private lemma HasMomentBound.increase {P Q : Measure Ω} {c d : ℝ} (h : HasMomentBound P Q c)
    (hle : c ≤ d) : HasMomentBound P Q d := by
  obtain ⟨f, hf, e, h2⟩ := h
  exact ⟨f, hf, e, h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle))⟩

private lemma moment_equal (Q : Measure Ω) [IsProbabilityMeasure Q] : HasMomentBound Q Q 0 := by
  exact ⟨fun _ => 1, measurable_const, by simp, by simp⟩

private lemma HasMomentBound.product {P Q : Measure Ω} {R S : Measure Ω'}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure S] {c d : ℝ}
    (h : HasMomentBound P Q c) (k : HasMomentBound R S d) :
    HasMomentBound (P.prod R) (Q.prod S) (c+d) := by
  obtain ⟨f, hf, rfl, h2⟩ := h
  obtain ⟨g, hg, rfl, k2⟩ := k
  refine ⟨fun z => f z.1 * g z.2, (hf.comp measurable_fst).mul (hg.comp measurable_snd),
    prod_withDensity hf hg, ?_⟩
  simp only [mul_pow]
  rw [lintegral_prod_mul (f := fun x => f x ^ 2) (g := fun y => g y ^ 2)
    (by fun_prop) (by fun_prop), Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul h2 k2 zero_le zero_le

open Set in
private lemma moment_tensor {ι : Type*} [Fintype ι] {P Q : ι → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {c : ι → ℝ} (h : ∀ i, HasMomentBound (P i) (Q i) (c i)) :
    HasMomentBound (Measure.pi P) (Measure.pi Q) (∑ i, c i) := by
  choose f hf he h2 using h
  refine ⟨fun y => ∏ i, f i (y i),
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i), ?_, ?_⟩
  · refine Measure.pi_eq fun s hs => ?_
    have e : ∀ x : ι → Ω, (univ.pi s).indicator (fun y => ∏ i, f i (y i)) x =
        ∏ i, (s i).indicator (f i) (x i) := fun x => by
      by_cases hx : x ∈ univ.pi s
      · rw [indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ => by rw [indicator_of_mem (hx i (mem_univ i))]
      · rw [indicator_of_notMem hx]
        obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa using hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
      lintegral_congr e, lintegral_pi_prod Q fun i => (hf i).indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [he i, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  · simp only [← Finset.prod_pow]
    rw [lintegral_pi_prod Q (f := fun i x => f i x ^ 2) (fun i => by fun_prop),
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    exact Finset.prod_le_prod fun i _ => h2 i

private lemma HasMomentBound.curve {P Q : Measure Ω} {c : ℝ} (h : HasMomentBound P Q c) (ε : ℝ) :
    hockeyStick ε P Q ≤ ENNReal.ofReal (1 / 4 * Real.exp (c - ε)) := by
  obtain ⟨f, hf, rfl, h2⟩ := h
  refine (hockeyStick_le_secondMoment Q hf ε).trans ((mul_le_mul_right h2 _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.exp_add]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Moments

open private rateBit_real from DPLean.Sampling.PrivateSamplingRate

private lemma bit_mass {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (b : Bool) :
    rateBit (ENNReal.ofReal q) {b} = ENNReal.ofReal (if b then q else 1 - q) := by
  have := isProbabilityMeasure_rateBit (ENNReal.ofReal_le_one.mpr h1.le)
  rw [← ofReal_measureReal, rateBit_real h0.le h1.le]

private lemma bit_moment {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    HasMomentBound (rateBit (ENNReal.ofReal p)) (rateBit (ENNReal.ofReal q))
      ((p-q)^2 / (q * (1-q))) := by
  have hq1 : 0 < 1 - q := by linarith
  have hp1 : 0 < 1 - p := by linarith
  let f := fun b : Bool => ENNReal.ofReal (if b then p / q else (1-p) / (1-q))
  refine ⟨f, .of_discrete, ?_, ?_⟩
  · refine Measure.ext_of_singleton fun b => ?_
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      bit_mass hp hp', bit_mass hq hq']
    cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;>
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  · rw [lintegral_fintype, Fintype.sum_bool, bit_mass hq hq', bit_mass hq hq']
    simp only [f, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (p/q)^2 * q = p^2/q by field_simp,
      show ((1-p)/(1-q))^2 * (1-q) = (1-p)^2/(1-q) by field_simp, bit_order_two hq hq',
      add_comm]
    exact Real.add_one_le_exp _

open private pairP_eq measurable_rateRatio integrable_rateRatio_sq integrable_rateRatio
  shiftRatio_pos integrable_shiftRatio integral_shiftRatio from DPLean.Sampling.RepeatedVersions

private def shiftExcess (σ : ℝ≥0) := Real.exp (1 / (σ : ℝ)^2) - 1

private lemma excess_nonneg (σ : ℝ≥0) : 0 ≤ shiftExcess σ :=
  sub_nonneg.mpr (Real.one_le_exp (by positivity))

private lemma reciprocal_poly {z : ℝ} (h : 1 / 2 ≤ z) :
    z * z⁻¹ ^ 2 ≤ 4 - 5 * z + 2 * z^2 := by
  have hz : 0 < z := by linarith
  rw [show z * z⁻¹ ^ 2 = 1 / z by field_simp, div_le_iff₀ hz]
  nlinarith only [mul_nonneg (show 0 ≤ 2*z-1 by linarith) (sq_nonneg (z-1))]

private lemma gaussian_moments {σ : ℝ≥0} (hσ : σ ≠ 0) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) :
    HasMomentBound (pairP (ENNReal.ofReal p) 1 σ) (gaussianReal 0 (σ^2)) (2 * shiftExcess σ * p^2) ∧
    HasMomentBound (gaussianReal 0 (σ^2)) (pairP (ENNReal.ofReal p) 1 σ) (2 * shiftExcess σ * p^2) := by
  let f := rateRatio σ p
  let μ := gaussianReal 0 (σ^2)
  have hf : Measurable f := measurable_rateRatio _
  have hf' (x) : 1 / 2 ≤ f x := by
    unfold f rateRatio
    linarith [mul_pos hp (shiftRatio_pos (σ := σ) x)]
  have hpos (x) : 0 < f x := by linarith [hf' x]
  have hd := pairP_eq hσ hp.le (show p ≤ 1 by linarith)
  have hi : Integrable f μ := integrable_rateRatio _
  have hi2 : Integrable (fun x => f x ^ 2) μ := integrable_rateRatio_sq _
  have he : ∫ x, f x ∂μ = 1 := by
    unfold f rateRatio μ
    rw [integral_add (integrable_const _) (integrable_shiftRatio.const_mul _),
      integral_const_mul, integral_shiftRatio hσ]
    simp
  have he2 : ∫ x, f x ^ 2 ∂μ = 1 + p^2 * shiftExcess σ := integral_rateRatio_sq hσ _
  have hexp := Real.add_one_le_exp (2 * shiftExcess σ * p^2)
  constructor
  · refine ⟨fun x => ENNReal.ofReal (f x), hf.ennreal_ofReal, hd, ?_⟩
    simp_rw [← ENNReal.ofReal_pow (hpos _).le]
    rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun x => sq_nonneg _), he2]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hexp, mul_nonneg (excess_nonneg σ) (sq_nonneg p)]
  · let g := fun x => ENNReal.ofReal (f x)⁻¹
    have hg : Measurable g := hf.inv.ennreal_ofReal
    rw [hd]
    refine ⟨g, hg, ?_, ?_⟩
    · rw [← withDensity_mul _ hf.ennreal_ofReal hg]
      have h1 : ((fun x => ENNReal.ofReal (f x)) * g) = fun _ => 1 := by
        funext x
        rw [Pi.mul_apply, show g x = ENNReal.ofReal (f x)⁻¹ from rfl,
          ← ENNReal.ofReal_mul (hpos x).le, mul_inv_cancel₀ (hpos x).ne', ENNReal.ofReal_one]
      rw [h1]
      simp
    · let H := fun x => 4 - 5 * f x + 2 * f x ^ 2
      have hH (x) : f x * (f x)⁻¹ ^ 2 ≤ H x := reciprocal_poly (hf' x)
      have hH0 (x) : 0 ≤ H x := (mul_nonneg (hpos x).le (sq_nonneg _)).trans (hH x)
      have hHi : Integrable H μ :=
        ((integrable_const _).sub (hi.const_mul _)).add (hi2.const_mul _)
      rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (by fun_prop)]
      refine le_trans (b := ∫⁻ x, ENNReal.ofReal (H x) ∂μ) (lintegral_mono fun x => ?_) ?_
      · simp only [Pi.mul_apply, g]
        rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (hpos x).le), ← ENNReal.ofReal_mul (hpos x).le]
        exact ENNReal.ofReal_le_ofReal (hH x)
      rw [← ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)]
      unfold H
      have hsub : Integrable (fun x => 4 - 5 * f x) μ :=
        (integrable_const _).sub (hi.const_mul _)
      rw [integral_add hsub (hi2.const_mul _),
        integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
        integral_const_mul, he, he2, integral_const, probReal_univ, one_smul]
      apply ENNReal.ofReal_le_ofReal
      linarith only [hexp]

private lemma mask_cost {n p q r : ℝ} (hn : 0 < n) (hp : 0 < p) (hpq : p ≤ q)
    (hgap : q - p = p / n) (hq : 1 ≤ n*q) (hr : p ≤ r) (hr' : r ≤ 1/2) :
    n * ((q-p)^2 / (r * (1-r))) ≤ 2 * q^2 := by
  have hr0 : 0 < r := hp.trans_le hr
  have hr1 : 0 < 1-r := by linarith
  rw [hgap]
  calc
    _ ≤ n * ((p/n)^2 / (p * (1/2))) := by
      gcongr
      linarith
    _ = 2 * p / n := by field_simp
    _ ≤ 2 * q^2 := by
      rw [div_le_iff₀ hn]
      nlinarith only [hpq, mul_le_mul_of_nonneg_left hq (hp.le.trans hpq)]

private lemma ratio_range {B N : ℕ} (hB : 0 < B) (hN : 2 * B ≤ N) :
    let p := (B : ℝ) / (N + 1)
    let q := (B : ℝ) / N
    0 < p ∧ p ≤ q ∧ q ≤ 1/2 ∧
    N * ((p-q)^2 / (q * (1-q))) ≤ 2 * q^2 ∧
    N * ((q-p)^2 / (p * (1-p))) ≤ 2 * q^2 := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hn : (2 : ℝ) * B ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  intro p q
  have hp : 0 < p := by unfold p; positivity
  have hpq : p ≤ q := by unfold p q; gcongr; linarith
  have hq : q ≤ 1/2 := by unfold q; rw [div_le_iff₀ hn0]; linarith
  have hg : q - p = p / N := by unfold p q; field_simp; ring
  have h1 : 1 ≤ N*q := by unfold q; rw [mul_div_cancel₀ _ hn0.ne']; exact hb
  refine ⟨hp, hpq, hq, ?_, mask_cost hn0 hp hpq hg h1 le_rfl (hpq.trans hq)⟩
  rw [sub_sq_comm]
  exact mask_cost hn0 hp hpq hg h1 hpq hq

section Mask

variable {U : Type*} [DecidableEq U]

/-- Common records in `A` and the distinguished record have the specified rate. -/
def activeRate (x : U) (A : Finset U) (p : ℝ) (u : U) : ℝ≥0∞ :=
  if u = x ∨ u ∈ A then ENNReal.ofReal p else 0

private lemma active_le (x : U) (A : Finset U) {p : ℝ} (hp : p ≤ 1) (u : U) :
    activeRate x A p u ≤ 1 := by
  unfold activeRate
  split
  · exact ENNReal.ofReal_le_one.mpr hp
  · exact zero_le

private lemma active_mask (D : Finset U) (x : U) (A : Finset U) (hA : A ⊆ D.erase x)
    {p q : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    HasMomentBound (rateMask (restrictRate (D.erase x) (activeRate x A p)))
      (rateMask (restrictRate (D.erase x) (activeRate x A q)))
      (A.card * ((p-q)^2 / (q * (1-q)))) := by
  let c := (p-q)^2 / (q * (1-q))
  let cost := fun u => if u ∈ A then c else 0
  have hs : (∑ u : {u // u ∈ D.erase x}, cost u.val) = A.card * c := by
    rw [← Finset.sum_subtype (D.erase x) (fun _ => Iff.rfl) cost]
    unfold cost
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA, Finset.sum_const, nsmul_eq_mul]
  have hprob (r : ℝ) (hr : r ≤ 1) (u : {u // u ∈ D.erase x}) :
      IsProbabilityMeasure (rateBit (restrictRate (D.erase x) (activeRate x A r) u)) :=
    isProbabilityMeasure_rateBit (active_le x A hr u)
  have := hprob p hp'.le
  have := hprob q hq'.le
  rw [← hs]
  unfold rateMask
  refine moment_tensor fun u => ?_
  have hx := (Finset.mem_erase.mp u.property).1
  by_cases hu : u.val ∈ A
  · simpa [restrictRate, activeRate, hu, cost, c] using bit_moment hp hp' hq hq'
  · have := isProbabilityMeasure_rateBit (q := 0) zero_le
    simpa [restrictRate, activeRate, hu, hx, cost] using moment_equal (rateBit 0)

/-- Inactive records have rate zero. The length of the public run is `M`. -/
def ratioRates (Dₜ : ℕ → Finset U) (x : U) (B : ℕ → ℕ) (M : ℕ) (b : Bool) (t : ℕ) : U → ℝ≥0∞ :=
  if t < M then
    activeRate x (Dₜ t) (B t / (((Dₜ t).card : ℝ) + if b then 1 else 0))
  else fun _ => 0

private lemma rates_valid {A : ℕ → Finset U} (x : U) {B : ℕ → ℕ} {M : ℕ}
    (hB : ∀ t < M, 0 < B t ∧ 2 * B t ≤ (A t).card) (b : Bool) :
    ∀ t u, ratioRates A x B M b t u ≤ 1 := by
  intro t u
  unfold ratioRates
  split
  · rename_i ht
    have ⟨_, h, h', _⟩ := ratio_range (hB t ht).1 (hB t ht).2
    apply active_le
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith
  · exact zero_le

private lemma pair_moments (D : Finset U) (x : U) {A : ℕ → Finset U} {B : ℕ → ℕ}
    {M t : ℕ} (ht : t < M) (hA : A t ⊆ D.erase x) (hb : 0 < B t) (hn : 2 * B t ≤ (A t).card)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    let P := withPair (ratioRates A x B M true) (fun _ => 1) (fun _ => σ) (D.erase x) x t
    let Q := withoutPair (ratioRates A x B M false) (fun _ => σ) (D.erase x) t
    let c := (2 + 2 * shiftExcess σ) * ((B t : ℝ) / (A t).card)^2
    HasMomentBound P Q c ∧ HasMomentBound Q P c := by
  let p := (B t : ℝ) / ((A t).card + 1)
  let q := (B t : ℝ) / (A t).card
  obtain ⟨hp, hpq, hq, hf, hr⟩ := ratio_range hb hn
  have hp1 : p < 1 := (hpq.trans hq).trans_lt (by norm_num)
  have hq1 : q < 1 := hq.trans_lt (by norm_num)
  have hq0 : 0 < q := hp.trans_le hpq
  have hprob (r : ℝ) (h : r < 1) : IsProbabilityMeasure
      (rateMask (restrictRate (D.erase x) (activeRate x (A t) r))) :=
    isProbabilityMeasure_rateMask fun u => active_le x (A t) h.le u
  have := hprob p hp1
  have := hprob q hq1
  have := SGD.isProbabilityMeasure_pairP (ENNReal.ofReal_le_one.mpr hp1.le) 1 σ
  have hg := gaussian_moments hσ hp (hpq.trans hq)
  have ha := (active_mask D x (A t) hA hp hp1 hq0 hq1).increase hf
  have hb' := (active_mask D x (A t) hA hq0 hq1 hp hp1).increase hr
  have hc : 2 * q^2 + 2 * shiftExcess σ * p^2 ≤ (2 + 2 * shiftExcess σ) * q^2 := by
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpq _)
      (mul_nonneg (by norm_num) (excess_nonneg _)))
  have hx : activeRate x (A t) p x = ENNReal.ofReal p := by simp [activeRate]
  simp only [withPair, withoutPair, ratioRates, ht, ↓reduceIte, Bool.false_eq_true, add_zero]
  rw [hx]
  exact ⟨(ha.product hg.1).increase hc, (hb'.product hg.2).increase hc⟩

end Mask

section Adaptive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Both directions of the adaptive run, with `A t` the common records active at step `t`. -/
def ratioLoss (D : Finset U) (x : U) (A : ℕ → Finset U) (B : ℕ → ℕ) (M : ℕ) (σ : ℝ≥0)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t u, Measurable fun h => g t h u)
    (ε : ℝ) : ℝ≥0∞ :=
  let P := rateRun (ratioRates A x B M true) (fun _ => σ) g hg M D
  let Q := rateRun (ratioRates A x B M false) (fun _ => σ) g hg M (D.erase x)
  max (hockeyStick ε P Q) (hockeyStick ε Q P)

/-- A bound for every public length, for positive batch sizes at most half the active count. -/
theorem ratioLoss_le {D : Finset U} {x : U} (hx : x ∈ D) {A : ℕ → Finset U} {B : ℕ → ℕ}
    {M : ℕ} (hA : ∀ t < M, A t ⊆ D.erase x) (hB : ∀ t < M, 0 < B t ∧ 2 * B t ≤ (A t).card)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {g : ∀ t : ℕ, (Fin t → E) → U → E}
    (hg : ∀ t u, Measurable fun h => g t h u) (hC : ∀ t h, ‖g t h x‖ ≤ 1)
    {S : ℝ} (hS : ∑ t ∈ Finset.range M, ((B t : ℝ) / (A t).card)^2 ≤ S) (ε : ℝ) :
    ratioLoss D x A B M σ g hg ε ≤
      ENNReal.ofReal (1 / 4 * Real.exp ((2 + 2 * (Real.exp (1 / (σ : ℝ)^2) - 1)) * S - ε)) := by
  have hq := rates_valid x hB false
  have hp := rates_valid x hB true
  have hd := dominates_rateRun hq hp (σ := fun _ => σ) (fun _ => hσ)
    (C := fun _ => 1) hg M D hx hC
  let P := fun t : Fin M => withPair (ratioRates A x B M true) (fun _ => 1)
    (fun _ => σ) (D.erase x) x t
  let Q := fun t : Fin M => withoutPair (ratioRates A x B M false) (fun _ => σ) (D.erase x) t
  let c := fun t : ℕ => (2 + 2 * shiftExcess σ) * ((B t : ℝ) / (A t).card)^2
  have : ∀ t, IsProbabilityMeasure (P t) := fun t => by
    have := isProbabilityMeasure_rateMask
      (r := restrictRate (D.erase x) (ratioRates A x B M true t)) (fun u => hp t u)
    have := SGD.isProbabilityMeasure_pairP (hp t x) 1 σ
    unfold P withPair
    infer_instance
  have : ∀ t, IsProbabilityMeasure (Q t) := fun t => by
    have := isProbabilityMeasure_rateMask
      (r := restrictRate (D.erase x) (ratioRates A x B M false t)) (fun u => hq t u)
    unfold Q withoutPair
    infer_instance
  have hs (t : Fin M) : HasMomentBound (P t) (Q t) (c t) ∧ HasMomentBound (Q t) (P t) (c t) :=
    pair_moments D x t.isLt (hA t t.isLt) (hB t t.isLt).1 (hB t t.isLt).2 hσ
  have hc : (∑ t : Fin M, c t) ≤ (2 + 2 * shiftExcess σ) * S := by
    rw [Fin.sum_univ_eq_sum_range c]
    unfold c
    rw [← Finset.mul_sum]
    have := excess_nonneg σ
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  exact max_le ((hd.1 ε).trans (((moment_tensor fun t => (hs t).1).increase hc).curve ε))
    ((hd.2 ε).trans (((moment_tensor fun t => (hs t).2).increase hc).curve ε))

end Adaptive

open private sum_versionRate from DPLean.Sampling.RepeatedVersions

/-- The batch sizes start at two. Each version has `T` public steps. -/
def squareBatch (T t : ℕ) : ℕ := versionOf (fun _ => T) t + 2

private lemma square_sum (T J : ℕ) :
    (∑ t ∈ Finset.range (stepsUpTo (fun _ => T) J), (1 / (squareBatch T t : ℝ))^2) ≤ (T : ℝ) := by
  let r := fun j : ℕ => 1 / ((j+2 : ℕ) : ℝ)
  change (∑ t ∈ Finset.range (stepsUpTo (fun _ => T) J),
    versionRate (fun _ => T) r t ^ 2) ≤ (T : ℝ)
  rw [sum_versionRate, ← Finset.mul_sum]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  let f := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have h (j : ℕ) : r j ^ 2 ≤ f j - f (j+1) := by
    unfold r f
    push_cast
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
    field_simp
    linarith
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [Finset.sum_range_sub' f]
  have h0 : f 0 = 1 := by norm_num [f]
  rw [h0]
  exact sub_le_self _ (by unfold f; positivity)

/-- One bound across all finite prefixes, cohorts and admissible adaptive contributions. -/
def SquareRatioBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : ℕ) (σ : ℝ≥0) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ (J : ℕ) {U : Type*} [Fintype U] [DecidableEq U] {D : Finset U} {x : U}, x ∈ D →
    ∀ {A : ℕ → Finset U}, (∀ t < stepsUpTo (fun _ => T) J,
      A t ⊆ D.erase x ∧ (A t).card = (squareBatch T t)^2) →
    ∀ {g : ∀ t : ℕ, (Fin t → E) → U → E} (hg : ∀ t u, Measurable fun h => g t h u),
    (∀ t h, ‖g t h x‖ ≤ 1) →
    ratioLoss D x A (squareBatch T) (stepsUpTo (fun _ => T) J) σ g hg ε ≤ δ

section Schedule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `j ≥ 2`, size `j²` and batch size `j`, the squared rates sum to at most `T`. -/
theorem squareRatio_le (T : ℕ) {σ : ℝ≥0} (hσ : σ ≠ 0) (ε : ℝ) :
    SquareRatioBound E T σ ε
      (ENNReal.ofReal (1 / 4 * Real.exp ((2 + 2 * (Real.exp (1 / (σ : ℝ)^2) - 1)) * T - ε))) := by
  intro J U _ _ D x hx A hA g hg hC
  refine ratioLoss_le hx (fun t ht => (hA t ht).1) ?_ hσ hg hC (S := T) ?_ ε
  · intro t ht
    rw [(hA t ht).2, sq]
    have h : 2 ≤ squareBatch T t := by unfold squareBatch; omega
    exact ⟨by omega, Nat.mul_le_mul_right _ h⟩
  · refine le_trans (le_of_eq ?_) (square_sum T J)
    refine Finset.sum_congr rfl fun t ht => ?_
    have h : 0 < (squareBatch T t : ℝ) := by unfold squareBatch; positivity
    rw [(hA t (Finset.mem_range.mp ht)).2, Nat.cast_pow]
    field_simp

/-- For each positive delta one nonnegative epsilon covers every finite prefix. -/
theorem squareRatio_budget (T : ℕ) {σ : ℝ≥0} (hσ : σ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 ≤ ε ∧ SquareRatioBound E T σ ε (ENNReal.ofReal δ) := by
  let c := (2 + 2 * (Real.exp (1 / (σ : ℝ)^2) - 1)) * T
  let ε := max 0 (c - Real.log (4 * δ))
  refine ⟨ε, le_max_left _ _, ?_⟩
  intro J U _ _ D x hx A hA g hg hC
  refine (squareRatio_le T hσ ε J hx hA hg hC).trans (ENNReal.ofReal_le_ofReal ?_)
  have h : c - ε ≤ Real.log (4 * δ) := by
    linarith [show c - Real.log (4 * δ) ≤ ε from le_max_right _ _]
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by positivity)] at h'
  change 1 / 4 * Real.exp (c - ε) ≤ δ
  linarith

/-- The same sizes `k²`, batch sizes `k ≥ 2`, noise and positive step count for both rules. -/
theorem square_fates {T : ℕ} (hT : 0 < T) {σ : ℝ≥0} (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 ≤ ε ∧ SquareRatioBound E T σ ε (ENNReal.ofReal δ)) ∧
    (∀ ε b, Tendsto (loaderLoss 2 (fun _ => T) σ e ε b) atTop (𝓝 1)) :=
  ⟨fun _ hδ => squareRatio_budget T hσ hδ,
    fun ε b => tendsto_loaderLoss (by norm_num) (fun _ => hT) σ he ε b⟩

end Schedule

/-- With `n > 0` common records and `k` added records the magnitude of the change
equals `k p`. For valid rates this is the expected number of added records sampled. -/
theorem patient_rate_gap {n : ℕ} (hn : 0 < n) (B k : ℕ) :
    let p := (B : ℝ) / (n + k)
    let q := (B : ℝ) / n
    n * (p - q) = -(k * p) ∧ |n * (p - q)| = k * p := by
  intro p q
  have h : n * (p - q) = -(k * p) := by
    unfold p q
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h, abs_neg, abs_of_nonneg (by unfold p; positivity)]

end
end DPLean.LifetimePrivateRates
