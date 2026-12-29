import DPLean.Core.Noise
import DPLean.Core.Sampling

/-!
# A concentration test and a filtered mean

For Theorem 3.2 of arXiv 2311.03797v1, the privacy inequality as printed fails for
the parameters of `gate450` and the reading R1 below (T = 1, one real value for each
user, γ = δ). This is a statement about the printed user count. It is not a statement
about the other results of that paper. The interpretation of the source is not in Lean.

<table>
<tr><th>Choice</th><th>Algorithm 2 in Section 3</th></tr>
<tr><td>Adjacency</td><td>Replace one of n users. Each supplies one real value.</td></tr>
<tr><td>Observer</td><td>One real output for T = 1. A halt gives zero.</td></tr>
<tr><td>Sampling</td><td>Independent Laplace draws, independent user coins at their
own rates, and an independent centered Gaussian.</td></tr>
<tr><td>Construction</td><td>A score from ordered pairs including self pairs.
After a pass, divide the kept sum by the number kept. Use zero for an empty mean.
Add Gaussian noise even when this mean is empty.</td></tr>
</table>

`gateMech_prob` gives a probability law for positive Laplace scales bT and bq.
`gateSigma_sq` gives the printed variance for ε > 0 and 0 < δ < 1.
`gatePrivate` uses this variance and record replacement for one record per user.
`gatePrivate_iff` writes it as the usual (ε, δ) inequality for every pair of inputs
that differ in at most one user and every measurable set.
`gate450_not_private` states that the instance of `gate450` refutes this predicate.

* `gate450` and `gate450_data` use R1, n = 450, ε = 1/2, γ = δ = 1/1000000 and
  τ = 1/1000. The scales are 8 and 16. The printed count condition holds.
  The score is 101252/450. There are 226 positive users with keep rate 1/75 and
  224 negative users with rate zero. All rates after replacement are zero.
  For the event output > 1/4, the probability on the original data minus
  exp(ε) times the probability after replacement exceeds 36/1000000.
* `gate_small_radius` takes n ≥ 3, bT,bq > 0, ε ≥ 0, c ≥ 0 and
  0 ≤ δ < A, where A = (3/16) exp(−3n/(10 bq)). A single pair violates the
  inequality for every sufficiently small τ > 0 and every 0 ≤ σ ≤ cτ.
  `gate_printed_noise` gives failure of DP at the printed scale for ε,δ > 0
  under the same count and scale conditions and δ < A.
* `gate_R1` uses 4/ε and 8/ε with γ = δ, 0 < ε < 10 and 0 < δ ≤ 1/200.
  `gate_R1_prime` uses 2/ε and 4/ε with γ = 1/2, 0 < ε < 10 and 0 < δ ≤ 1/10000.
  For each such ε and δ, each gives one n ≥ 3 with
  n ≥ (8 log(1/γ) + 8 log(1/δ))/ε and one radius τ > 0 at which DP fails.
  They do not cover every n above the count.
* `gate_necessary` gives n ≥ 80 log(3/(16δ))/(3ε) for n ≥ 3 and ε,δ > 0
  if R1 is private at every τ > 0.

## Proof

The values are 1/2 and −1/2. A strict positive majority of size ⌊n/2⌋ + 1
loses one user to the other group. For n ≥ 3, 0 < τ < 1/2 and bT,bq > 0,
`gate_majority_lower` bounds the event probability below by A(1 − 16σ²).
The score is at least n/2. Laplace draws at least 0 and 3n/10 suffice for a pass.
`gate_majority_rate` gives the majority rate for n ≥ 3. It is 6/n for even n
and 3/n for odd n, capped at 1.
With probability at least 3/4 the sample is nonempty and includes only positive users.
After replacement the kept mean is nonpositive almost surely.
`gate_minority_upper` gives the upper bound 16σ² by Chebyshev's inequality.

## Scope and sources

For ε > 0 and 0 < δ < 1, `gate_prop36` gives A < δ for R1 under the count
n ≥ 40 log(4/δ)/ε of Proposition 3.6. `gate_R1_prime_equal` gives A < δ
for R1' when γ = δ and n ≥ 16 log(1/δ)/ε.
Here A is only the lower bound of this family. These two theorems do not prove privacy,
and they do not prove Proposition 3.6. They show that this lower bound gives no violation
there. At the parameters of `gate450` Proposition 3.6 needs at least 1217 users (numerical).

### Reading of the source (not in Lean)

R1 reads the ε/2 call in Algorithm 2 using Algorithm 1.
R1' uses the scales 2/ε and 4/ε in the text after Lemma 3.4, which writes them for
Algorithm 1. Under R1' with γ = δ this family gives no violation. The source gives no
range for γ. The privacy statement covers all inputs; concentration is an assumption of
the utility part only. The coins are independent, as in the proof of Lemma 3.4.
The parameters are our choice and are not from an experiment of that paper.
The utility statements, the privacy guarantee of Proposition 3.6 and multiple
queries are outside the results here.

### Prior art (not in Lean)

We did not find a public statement of this violation.
The arXiv history listed only v1 on 29 December 2026. We did not read the conference
version, and we make no statement about it. Algorithm 2 and Lemma B.2 of arXiv 2611.28460v1
use the same filter with a larger public user count, a single Laplace draw at
a larger scale and a larger Gaussian noise. An empty set gives 0 there. Algorithm 1 of arXiv 2410.18391v1 uses the same filter for groups of users, with a
larger group count and a Laplace draw at scale 20/ε. We found no comment on the count
of Theorem 3.2 in these papers. The same test and filter occur in Algorithm 3 of
arXiv 2406.14322v1 and Algorithm 2 of arXiv 2502.17515v1, with a different noise formula.
This file does not model those algorithms.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

noncomputable section

namespace DPLean.ConcentrationGateMean

variable {n : ℕ} {bT bq σ τ ε δ : ℝ}

/-- The upper tail of the library Laplace law on the nonnegative half line. -/
theorem laplace_Ici_half {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    (laplaceMeasure b).real (Set.Ici a) = exp (-a / b) / 2 := by
  let f : ℝ → ℝ := fun x => exp (-|x| / b) / (2 * b)
  have hi : ∫ x in Set.Ici a, f x = exp (-a / b) / 2 := by
    rw [integral_Ici_eq_integral_Ioi]
    calc
      _ = ∫ x in Set.Ioi a, exp ((-1 / b) * x) / (2 * b) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp [f]
        rw [abs_of_nonneg (ha.trans (le_of_lt hx)), show -x / b = -1 / b * x by ring]
      _ = _ := by
        rw [integral_div, integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) hb),
          show -1 / b * a = -a / b by ring]
        field_simp
  have hf : Integrable f (volume.restrict (Set.Ici a)) :=
    Integrable.of_integral_ne_zero (by rw [hi]; positivity)
  rw [Measure.real, laplaceMeasure, withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall fun x => by dsimp [f]; positivity),
    hi, ENNReal.toReal_ofReal (by positivity)]

private def gateSmallNoise : Set ℝ := {z | 1 / 4 ≤ |z|}ᶜ

private theorem gaussian_smallNoise (σ : ℝ) :
    1 - 16 * σ ^ 2 ≤ (gaussianReal 0 (σ ^ 2).toNNReal).real gateSmallNoise := by
  have h := meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal (μ := 0) (v := (σ ^ 2).toNNReal) 2) (c := 1 / 4) (by norm_num)
  rw [variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)] at h
  have hi : ∫ x, id x ∂gaussianReal 0 (σ ^ 2).toNNReal = 0 := integral_id_gaussianReal
  rw [hi] at h
  simp only [id_eq, sub_zero] at h
  have hm : MeasurableSet {z : ℝ | 1 / 4 ≤ |z|} :=
    measurableSet_le measurable_const measurable_id.abs
  rw [gateSmallNoise, probReal_compl_eq_one_sub hm]
  apply sub_le_sub_left
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht.trans (by ring_nf; exact le_rfl)

/-- The number of users within distance r, including the user at i for r ≥ 0. -/
def gateCount (r : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => |y i - y j| ≤ r).card

/-- The number of ordered close pairs divided by the number of users. -/
def gateScore (τ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, (gateCount τ y i : ℝ)) / n

def filterRate (n k : ℕ) : ℝ :=
  if (k : ℝ) < (n : ℝ) / 2 then 0
  else if 2 * (n : ℝ) / 3 ≤ k then 1
  else (k - (n : ℝ) / 2) / ((n : ℝ) / 6)

def gateKeep (τ : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  filterRate n (gateCount (2 * τ) y i)

private lemma filterRate_mem (n k : ℕ) : filterRate n k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold filterRate
  split_ifs with h₁ h₂
  · simp
  · simp
  · have hn : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2
      (by linarith)⟩

/-- The printed standard deviation for a single query. -/
def gateSigma (n : ℕ) (ε δ τ : ℝ) : ℝ :=
  τ * √(8 * log (exp ε / δ) * log (exp (ε / 2) / δ) / ((n : ℝ) ^ 2 * ε ^ 2))

def gateBlock (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then 1 / 2 else -1 / 2

theorem gateCount_block (s : Finset (Fin n)) (i : Fin n) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    gateCount r (gateBlock s) i = if i ∈ s then s.card else sᶜ.card := by
  unfold gateCount
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
    congr 1
    ext j
    by_cases hj : j ∈ s <;> norm_num [gateBlock, h, hj, hr, not_le.mpr hr']
  · rw [ite_eq_right h]
    congr 1
    ext j
    by_cases hj : j ∈ s <;> norm_num [gateBlock, h, hj, hr, not_le.mpr hr']

theorem gateKeep_block (s : Finset (Fin n)) (i : Fin n) (ht : 0 < τ) (ht' : τ < 1 / 2) :
    gateKeep τ (gateBlock s) i =
      if i ∈ s then filterRate n s.card else filterRate n sᶜ.card := by
  rw [gateKeep, gateCount_block s i (by positivity) (by linarith), apply_ite (filterRate n)]

theorem gateScore_block (s : Finset (Fin n)) (ht : 0 < τ) (ht' : τ < 1 / 2) :
    gateScore τ (gateBlock s) = ((s.card : ℝ) ^ 2 + (sᶜ.card : ℝ) ^ 2) / n := by
  unfold gateScore
  rw [← Finset.sum_add_sum_compl s]
  have h₁ : ∀ i ∈ s, (gateCount τ (gateBlock s) i : ℝ) = s.card := by
    intro i hi
    rw [gateCount_block s i ht.le (by linarith), ite_eq_left hi]
  have h₂ : ∀ i ∈ sᶜ, (gateCount τ (gateBlock s) i : ℝ) = sᶜ.card := by
    intro i hi
    rw [gateCount_block s i ht.le (by linarith), ite_eq_right (Finset.mem_compl.mp hi)]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂]
  simp [sq]

private lemma block_compl_card (s : Finset (Fin n)) :
    (s.card : ℝ) + sᶜ.card = n := by
  exact_mod_cast (show s.card + sᶜ.card = n by
    rw [add_comm, Finset.card_compl_add_card, Fintype.card_fin])

private lemma gateScore_half (s : Finset (Fin n)) (hn : 3 ≤ n)
    (ht : 0 < τ) (ht' : τ < 1 / 2) : (n : ℝ) / 2 ≤ gateScore τ (gateBlock s) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [gateScore_block s ht ht', le_div_iff₀ hn', ← block_compl_card s]
  nlinarith [sq_nonneg ((s.card : ℝ) - sᶜ.card)]

private lemma filterRate_zero {k : ℕ} (hn : 3 ≤ n) (hk : 2 * k ≤ n) :
    filterRate n k = 0 := by
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast hk
  have h' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold filterRate
  split_ifs with h₁ h₂
  · rfl
  · linarith
  · rw [show (k : ℝ) - n / 2 = 0 by linarith, zero_div]

private lemma filterRate_majority {k : ℕ} (hn : 3 ≤ n) (hk : n < 2 * k) :
    3 / (n : ℝ) ≤ filterRate n k := by
  have h : (n : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hk
  have h' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  unfold filterRate
  split_ifs
  · linarith
  · exact (div_le_one hp).2 h'
  · field_simp
    linarith

/-- The keep rate of the positive group before the replacement, including saturation. -/
theorem gate_majority_rate (hn : 3 ≤ n) :
    filterRate n (n / 2 + 1) =
      min 1 (if n % 2 = 0 then 6 / (n : ℝ) else 3 / (n : ℝ)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (n : ℝ) < 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n < 2 * (n / 2 + 1) by omega)
  have he : (((n / 2 + 1 : ℕ) : ℝ) - n / 2) / ((n : ℝ) / 6) =
      (if n % 2 = 0 then 6 / (n : ℝ) else 3 / (n : ℝ)) := by
    split
    · have h : 2 * ((n / 2 + 1 : ℕ) : ℝ) = n + 2 := by
        exact_mod_cast (show 2 * (n / 2 + 1) = n + 2 by omega)
      field_simp
      linarith
    · have h : 2 * ((n / 2 + 1 : ℕ) : ℝ) = n + 1 := by
        exact_mod_cast (show 2 * (n / 2 + 1) = n + 1 by omega)
      field_simp
      linarith
  rw [← he, filterRate, ite_eq_right (by linarith)]
  split
  · exact (min_eq_left ((one_le_div (by positivity)).mpr (by linarith))).symm
  · exact (min_eq_right ((div_le_one (by positivity)).mpr (by linarith))).symm

private def gateCoin (τ : ℝ) (y : Fin n → ℝ) (i : Fin n) : Measure Bool :=
  mix (ENNReal.ofReal (gateKeep τ y i)) (Measure.dirac false) (Measure.dirac true)

private instance gateCoin_prob (τ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    IsProbabilityMeasure (gateCoin τ y i) :=
  mix_isProbabilityMeasure _ (ENNReal.ofReal_le_one.mpr (filterRate_mem _ _).2) _ _

def gateMask (τ : ℝ) (y : Fin n → ℝ) : Measure (Fin n → Bool) :=
  Measure.pi (gateCoin τ y)

instance gateMask_prob (τ : ℝ) (y : Fin n → ℝ) : IsProbabilityMeasure (gateMask τ y) := by
  unfold gateMask
  infer_instance

private def gateMisses (s : Finset (Fin n)) : Set (Fin n → Bool) :=
  (s : Set (Fin n)).pi (fun _ => {false})

private lemma misses_prob {y : Fin n → ℝ} (s : Finset (Fin n)) {p : ℝ}
    (hp : ∀ i ∈ s, gateKeep τ y i = p) :
    (gateMask τ y).real (gateMisses s) = (1 - p) ^ s.card := by
  rw [Measure.real, gateMask, gateMisses, Measure.pi_pi_finset, ENNReal.toReal_prod,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : gateKeep τ y i ∈ Set.Icc (0 : ℝ) 1 := filterRate_mem _ _
  simp only [gateCoin, mix_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr h.2) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal h.1, ← hp i hi]

private lemma misses_small {k : ℕ} (hn : 3 ≤ n) (hk : n < 2 * k) :
    (1 - filterRate n k) ^ k ≤ 1 / 4 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (n : ℝ) < 2 * k := by exact_mod_cast hk
  calc
    _ ≤ exp (-(3 / (n : ℝ))) ^ k := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr (filterRate_mem n k).2)
      linarith [filterRate_majority hn hk, add_one_le_exp (-(3 / (n : ℝ)))]
    _ ≤ exp (-(3 / 2)) := by
      rw [← exp_nat_mul, exp_le_exp]
      field_simp
      linarith
    _ ≤ 1 / 4 := by
      rw [exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9, add_one_le_exp (1 / 2)]

/-- The denominator is the number kept. Division by zero gives zero. -/
def gateMean (y : Fin n → ℝ) (m : Fin n → Bool) : ℝ :=
  let s := Finset.univ.filter fun i => m i = true
  (∑ i ∈ s, y i) / s.card

private lemma gateMean_pos_block (s : Finset (Fin n)) {m : Fin n → Bool}
    (hm : m ∈ gateMisses sᶜ \ gateMisses s) : gateMean (gateBlock s) m = 1 / 2 := by
  let t := Finset.univ.filter fun i => m i = true
  have ht : t.Nonempty := by
    by_contra h
    apply hm.2
    intro i _
    cases hi : m i
    · rfl
    · exact (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
  have he : ∀ i ∈ t, gateBlock s i = (1 : ℝ) / 2 := by
    intro i hi
    apply ite_eq_left
    by_contra hh
    have hf : m i = false := hm.1 i (Finset.mem_compl.mpr hh)
    exact Bool.false_ne_true (hf.symm.trans (Finset.mem_filter.mp hi).2)
  change (∑ i ∈ t, gateBlock s i) / t.card = _
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  have htc : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  field_simp

private lemma gateMean_nonpos_block (s : Finset (Fin n)) {m : Fin n → Bool}
    (hm : m ∈ gateMisses s) : gateMean (gateBlock s) m ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply Finset.sum_nonpos
  intro i hi
  have h : i ∉ s := fun h => Bool.false_ne_true
    ((show m i = false from hm i h).symm.trans (Finset.mem_filter.mp hi).2)
  norm_num [gateBlock, h]

private def gateOutput (τ : ℝ) (y : Fin n → ℝ)
    (z : ℝ × ℝ × (Fin n → Bool) × ℝ) : ℝ :=
  if 4 * (n : ℝ) / 5 - z.1 ≤ gateScore τ y + z.2.1
  then gateMean y z.2.2.1 + z.2.2.2 else 0

private lemma measurable_gateOutput (τ : ℝ) (y : Fin n → ℝ) :
    Measurable (gateOutput τ y) := by
  have hm : Measurable (gateMean y) := .of_discrete
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    ((hm.comp (by fun_prop)).add (by fun_prop)) measurable_const

/-- The law of the single real output, including the halt value. -/
def gateMech (bT bq σ τ : ℝ) (y : Fin n → ℝ) : Measure ℝ :=
  ((laplaceMeasure bT).prod ((laplaceMeasure bq).prod
    ((gateMask τ y).prod (gaussianReal 0 (σ ^ 2).toNNReal)))).map (gateOutput τ y)

theorem gateMech_prob (ht : 0 < bT) (hq : 0 < bq) (σ τ : ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (gateMech bT bq σ τ y) := by
  have := laplaceMeasure_isProbabilityMeasure ht
  have := laplaceMeasure_isProbabilityMeasure hq
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gateOutput τ y).aemeasurable).2
    inferInstance

private lemma gate_rectangle (ht : 0 < bT) (hq : 0 < bq) (σ τ : ℝ) (y : Fin n → ℝ)
    (U V : Set ℝ) (B : Set (Fin n → Bool)) (E : Set ℝ) (hE : MeasurableSet E)
    (h : ∀ u ∈ U, ∀ v ∈ V, ∀ m ∈ B, ∀ z ∈ gateSmallNoise, gateOutput τ y (u, v, m, z) ∈ E) :
    (laplaceMeasure bT).real U * ((laplaceMeasure bq).real V *
      ((gateMask τ y).real B * (gaussianReal 0 (σ ^ 2).toNNReal).real gateSmallNoise)) ≤
        (gateMech bT bq σ τ y).real E := by
  have := laplaceMeasure_isProbabilityMeasure ht
  have := laplaceMeasure_isProbabilityMeasure hq
  rw [gateMech, map_measureReal_apply (measurable_gateOutput τ y) hE,
    ← measureReal_prod_prod, ← measureReal_prod_prod, ← measureReal_prod_prod]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ⟨u, v, m, z⟩ ⟨hu, hv, hm, hz⟩
  exact h u hu v hv m hm z hz

def gateFloor (n : ℕ) (bq : ℝ) : ℝ :=
  3 / 16 * exp (-(3 * (n : ℝ)) / (10 * bq))

/-- With a strict positive majority a pass and a nonempty sample suffice. -/
theorem gate_majority_lower (hn : 3 ≤ n) (hT : 0 < bT) (hq : 0 < bq)
    (ht : 0 < τ) (ht' : τ < 1 / 2) (σ : ℝ) (s : Finset (Fin n)) (hs : n < 2 * s.card) :
    gateFloor n bq * (1 - 16 * σ ^ 2) ≤
      (gateMech bT bq σ τ (gateBlock s)).real (Set.Ioi (1 / 4)) := by
  have hc : 2 * sᶜ.card ≤ n := by
    have h : sᶜ.card + s.card = n := by rw [Finset.card_compl_add_card, Fintype.card_fin]
    omega
  have hm : 3 / 4 ≤ (gateMask τ (gateBlock s)).real (gateMisses sᶜ \ gateMisses s) := by
    refine le_trans ?_ (le_measureReal_sdiff (measure_ne_top _ _))
    rw [misses_prob sᶜ (p := 0) (fun i hi => by
          rw [gateKeep_block s i ht ht', ite_eq_right (Finset.mem_compl.mp hi),
            filterRate_zero hn hc]),
        misses_prob s (p := filterRate n s.card) (fun i hi => by
          rw [gateKeep_block s i ht ht', ite_eq_left hi]), sub_zero, one_pow]
    linarith [misses_small hn hs]
  have hp : 0 ≤ 3 * (n : ℝ) / 10 := by positivity
  have hr := gate_rectangle hT hq σ τ (gateBlock s) (Set.Ici 0)
    (Set.Ici (3 * n / 10)) (gateMisses sᶜ \ gateMisses s) (Set.Ioi (1 / 4)) measurableSet_Ioi (by
      intro u hu v hv m h z hz
      have hpass : 4 * (n : ℝ) / 5 - u ≤ gateScore τ (gateBlock s) + v := by
        rw [Set.mem_Ici] at hu hv
        linarith [gateScore_half s hn ht ht']
      have hz' : |z| < 1 / 4 := lt_of_not_ge hz
      simp only [gateOutput, ite_eq_left hpass, gateMean_pos_block s h, Set.mem_Ioi]
      linarith [(abs_lt.mp hz').1])
  rw [laplace_Ici_half hT le_rfl, laplace_Ici_half hq hp, neg_zero, zero_div, exp_zero,
    show -(3 * (n : ℝ) / 10) / bq = -(3 * (n : ℝ)) / (10 * bq) by ring] at hr
  refine le_trans ?_ hr
  have hg := gaussian_smallNoise σ
  have hg' : 3 / 4 * (1 - 16 * σ ^ 2) ≤
      (gateMask τ (gateBlock s)).real (gateMisses sᶜ \ gateMisses s) *
        (gaussianReal 0 (σ ^ 2).toNNReal).real gateSmallNoise :=
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans
      (mul_le_mul_of_nonneg_right hm measureReal_nonneg)
  unfold gateFloor
  linarith only [mul_le_mul_of_nonneg_left hg' (exp_pos (-(3 * (n : ℝ)) / (10 * bq))).le]

/-- With at most half positive, the kept mean is nonpositive almost surely. -/
theorem gate_minority_upper (hn : 3 ≤ n) (hT : 0 < bT) (hq : 0 < bq)
    (ht : 0 < τ) (ht' : τ < 1 / 2) (σ : ℝ) (s : Finset (Fin n)) (hs : 2 * s.card ≤ n) :
    (gateMech bT bq σ τ (gateBlock s)).real (Set.Ioi (1 / 4)) ≤ 16 * σ ^ 2 := by
  have := laplaceMeasure_isProbabilityMeasure hT
  have := laplaceMeasure_isProbabilityMeasure hq
  have := gateMech_prob hT hq σ τ (gateBlock s)
  have hr := gate_rectangle hT hq σ τ (gateBlock s) Set.univ Set.univ (gateMisses s)
    (Set.Ioi (1 / 4))ᶜ measurableSet_Ioi.compl (by
      intro u _ v _ m h z hz
      have hz' : |z| < 1 / 4 := lt_of_not_ge hz
      simp only [Set.mem_compl_iff, Set.mem_Ioi, gateOutput, not_lt]
      split
      · linarith [gateMean_nonpos_block s h, (abs_lt.mp hz').2]
      · norm_num)
  rw [probReal_univ, probReal_univ, misses_prob s (p := 0) (fun i hi => by
      rw [gateKeep_block s i ht ht', ite_eq_left hi, filterRate_zero hn hs]),
    sub_zero, one_pow, one_mul, one_mul, one_mul,
    probReal_compl_eq_one_sub measurableSet_Ioi] at hr
  linarith [gaussian_smallNoise σ]

theorem gateBlock_replace (i : Fin n) :
    ∃! j, gateBlock (Finset.Iic i) j ≠ gateBlock (Finset.Iio i) j := by
  refine ⟨i, by norm_num [gateBlock], ?_⟩
  intro j hj
  by_contra h
  exact hj (by simp [gateBlock, le_iff_lt_or_eq, h])

private lemma exp_sixteenths (x : ℝ) (hx : 0 ≤ x) :
    (x / 16 + 1) ^ 16 ≤ exp x := by
  calc
    _ ≤ exp (x / 16) ^ 16 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = exp x := by rw [← exp_nat_mul]; congr 1; push_cast; ring

private lemma gate_log_million : log 1000000 ≤ 139 / 10 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h : (2718 / 1000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    _ ≤ (2718 / 1000 : ℝ) ^ 13 * ((9 / 10) / 16 + 1) ^ 16 := by norm_num
    _ ≤ exp 1 ^ 13 * exp (9 / 10) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) (exp_sixteenths _ (by norm_num))
        (by norm_num) (by positivity)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; norm_num

private lemma gate_exp_135 : 1 / 4700 ≤ exp (-(135 / 16)) := by
  rw [exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [← mul_le_mul_iff_left₀ (exp_pos (9 / 16)), ← exp_add]
  have h : exp 1 ≤ (2719 / 1000 : ℝ) := by linarith [exp_one_lt_d9]
  calc
    _ = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (2719 / 1000 : ℝ) ^ 9 := pow_le_pow_left₀ (exp_pos _).le h _
    _ ≤ 4700 * ((9 / 16) / 16 + 1) ^ 16 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_sixteenths _ (by norm_num)) (by norm_num)

theorem gateSigma_sq (n : ℕ) (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1) (τ : ℝ) :
    gateSigma n ε δ τ ^ 2 =
      8 * τ ^ 2 * log (exp ε / δ) * log (exp (ε / 2) / δ) / ((n : ℝ) ^ 2 * ε ^ 2) := by
  have hp (x : ℝ) (hx : 0 < x) : 0 ≤ log (exp x / δ) :=
    log_nonneg ((one_le_div hd).mpr (hd'.le.trans (one_le_exp hx.le)))
  have h₁ := hp ε hε
  have h₂ := hp (ε / 2) (by positivity)
  rw [gateSigma, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma gate450_variance :
    gateSigma 450 (1 / 2) (1 / 1000000) (1 / 1000) ^ 2 ≤ 33 / 1000000000 := by
  rw [gateSigma_sq _ (by norm_num) (by norm_num) (by norm_num),
    log_div (exp_pos _).ne' (by norm_num), log_div (exp_pos _).ne' (by norm_num),
    log_exp, log_exp, log_div one_ne_zero (by norm_num), log_one]
  have h := gate_log_million
  have h' : 0 ≤ log 1000000 := log_nonneg (by norm_num)
  norm_num
  nlinarith [mul_self_le_mul_self h' h]

/-- The score, counts and coin parameters on each side of the replacement. -/
theorem gate450_data :
    let i : Fin 450 := 225
    let x := gateBlock (Finset.Iic i)
    let x' := gateBlock (Finset.Iio i)
    gateScore (1 / 1000) x = 101252 / 450 ∧ gateScore (1 / 1000) x' = 225 ∧
    ∀ j, gateCount (2 * (1 / 1000)) x j = (if j ≤ i then 226 else 224) ∧
      gateCount (2 * (1 / 1000)) x' j = 225 ∧
      gateKeep (1 / 1000) x j = (if j ≤ i then 1 / 75 else 0) ∧
      gateKeep (1 / 1000) x' j = 0 := by
  intro i x x'
  have hi : i.val = 225 := rfl
  have h : (0 : ℝ) < 1 / 1000 := by norm_num
  have h' : (1 : ℝ) / 1000 < 1 / 2 := by norm_num
  dsimp only [x, x']
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [gateScore_block _ h h']
    norm_num [Finset.card_compl, Fin.card_Iic, hi]
  · rw [gateScore_block _ h h']
    norm_num [Finset.card_compl, Fin.card_Iio, hi]
  · rw [gateCount_block _ _ (by norm_num) (by norm_num),
      gateCount_block _ _ (by norm_num) (by norm_num),
      gateKeep_block _ _ h h', gateKeep_block _ _ h h']
    norm_num [Finset.card_compl, Fin.card_Iic, Fin.card_Iio, hi, filterRate]

/-- The printed count condition and a strict gap for R1, T = 1 and γ = δ. -/
theorem gate450 :
    let x := gateBlock (Finset.Iic (225 : Fin 450))
    let x' := gateBlock (Finset.Iio (225 : Fin 450))
    let σ := gateSigma 450 (1 / 2) (1 / 1000000) (1 / 1000)
    let p := fun y : Fin 450 → ℝ => (gateMech 8 16 σ (1 / 1000) y).real (Set.Ioi (1 / 4))
    (8 * log 1000000 + 8 * log 1000000) / (1 / 2) ≤ 450 ∧
    (∃! j, x j ≠ x' j) ∧ σ ^ 2 ≤ 33 / 1000000000 ∧
    37 / 1000000 ≤ p x ∧ p x' ≤ 53 / 100000000 ∧
    36 / 1000000 < p x - exp (1 / 2) * p x' ∧
    exp (1 / 2) * p x' + 1 / 1000000 < p x := by
  intro x x' σ p
  let i : Fin 450 := 225
  have hi : i.val = 225 := rfl
  have hv : σ ^ 2 ≤ 33 / 1000000000 := gate450_variance
  have hl : gateFloor 450 16 * (1 - 16 * σ ^ 2) ≤ p x :=
    gate_majority_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) σ (Finset.Iic i) (by rw [Fin.card_Iic, hi]; norm_num)
  have hu : p x' ≤ 16 * σ ^ 2 :=
    gate_minority_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) σ (Finset.Iio i) (by rw [Fin.card_Iio, hi])
  have hf : 3 / 16 * (1 / 4700) ≤ gateFloor 450 16 := by
    unfold gateFloor
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    convert gate_exp_135 using 2
    norm_num
  have hl' : 37 / 1000000 ≤ p x := by
    refine le_trans ?_ hl
    have h := mul_le_mul hf (show 1 - 16 * (33 / 1000000000) ≤ 1 - 16 * σ ^ 2 by
      linarith only [hv]) (by norm_num) (by unfold gateFloor; positivity)
    exact le_trans (by norm_num) h
  have hu' : p x' ≤ 53 / 100000000 := by linarith only [hu, hv]
  have he : exp (1 / 2) ≤ 5 / 3 := by
    have h : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_d9]
  have hq := mul_le_mul_of_nonneg_left hu' (exp_pos (1 / 2)).le
  exact ⟨by linarith [gate_log_million], gateBlock_replace i, hv, hl', hu',
    by linarith only [hl', hq, he], by linarith only [hl', hq, he]⟩

/-- One pair works for every sufficiently small radius and every scale in [0,cτ]. -/
theorem gate_small_radius (hn : 3 ≤ n) (hT : 0 < bT) (hq : 0 < bq)
    (_hε : 0 ≤ ε) (_hd : 0 ≤ δ) (h : δ < gateFloor n bq) {c : ℝ} (hc : 0 ≤ c) :
    ∃ x x' : Fin n → ℝ, (∃! j, x j ≠ x' j) ∧ ∃ r > 0, ∀ τ ∈ Set.Ioc 0 r,
      ∀ σ ∈ Set.Icc 0 (c * τ),
        exp ε * (gateMech bT bq σ τ x').real (Set.Ioi (1 / 4)) + δ <
          (gateMech bT bq σ τ x).real (Set.Ioi (1 / 4)) := by
  let i : Fin n := ⟨n / 2, by omega⟩
  have hi : i.val = n / 2 := rfl
  have hp : 0 < gateFloor n bq := by unfold gateFloor; positivity
  let d := (gateFloor n bq - δ) / (32 * (gateFloor n bq + exp ε))
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨gateBlock (Finset.Iic i), gateBlock (Finset.Iio i), gateBlock_replace i,
    min (1 / 4) (√d / (1 + c)), by positivity, ?_⟩
  rintro τ ⟨ht, hr⟩ σ ⟨hs, hs'⟩
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.mp hr
  have ht' : τ < 1 / 2 := by linarith
  have hσ : σ ≤ √d := by
    rw [le_div_iff₀ (by positivity)] at hr₂
    linarith only [hr₂, ht, hs']
  have hs2 := (Real.le_sqrt hs hd.le).mp hσ
  unfold d at hs2
  rw [le_div_iff₀ (by positivity)] at hs2
  have hl := gate_majority_lower hn hT hq ht ht' σ (Finset.Iic i)
    (by rw [Fin.card_Iic, hi]; omega)
  have hu := gate_minority_upper hn hT hq ht ht' σ (Finset.Iio i)
    (by rw [Fin.card_Iio, hi]; omega)
  linarith only [h, hl, hs2, mul_le_mul_of_nonneg_left hu (exp_pos ε).le]

/-- Approximate DP for replacement of a single real entry at the printed variance. -/
def gatePrivate (n : ℕ) (bT bq ε δ τ : ℝ) : Prop :=
  DP ((Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ => ℝ)))
    (Curve.approx ε (ENNReal.ofReal δ)) (gateMech bT bq (gateSigma n ε δ τ) τ)

theorem gate_printed_noise (hn : 3 ≤ n) (hT : 0 < bT) (hq : 0 < bq)
    (hε : 0 < ε) (hd : 0 < δ) (h : δ < gateFloor n bq) :
    ∃ τ > 0, ¬ gatePrivate n bT bq ε δ τ := by
  let c := √(8 * log (exp ε / δ) * log (exp (ε / 2) / δ) / ((n : ℝ) ^ 2 * ε ^ 2))
  obtain ⟨x, x', ⟨j, _, hj⟩, r, hr, hbad⟩ :=
    gate_small_radius hn hT hq hε.le hd.le h (show 0 ≤ c by positivity)
  let σ := gateSigma n ε δ r
  have hs : σ ∈ Set.Icc 0 (c * r) := by
    change r * c ∈ Set.Icc 0 (c * r)
    exact ⟨by positivity, (mul_comm _ _).le⟩
  refine ⟨r, hr, fun hdp => (hbad r ⟨hr, le_rfl⟩ σ hs).not_ge ?_⟩
  have hadj : (Grouping.record (Fin n)).Adj (RecRel.replace (α := fun _ => ℝ)) x' x := by
    refine ⟨j, fun _ => trivial, fun i hi => ?_⟩
    symm
    by_contra hne
    exact hi (hj i hne)
  have he := indist_approx_iff.mp (dp_iff.mp hdp x' x hadj) (Set.Ioi (1 / 4)) measurableSet_Ioi
  have := gateMech_prob hT hq σ r x'
  have hm : gateMech bT bq σ r x' (Set.Ioi (1 / 4)) ≠ ∞ := measure_ne_top _ _
  have he' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,
      ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal hd.le] at he'
  exact he'

private lemma gateFloor_lt_iff {b : ℝ} (hb : 0 < b) (hε : 0 < ε) (hd : 0 < δ) :
    δ < gateFloor n (b / ε) ↔
      3 * (n : ℝ) * ε < 10 * b * (log (3 / 16) + log (1 / δ)) := by
  have he : -(3 * (n : ℝ)) / (10 * (b / ε)) = -(3 * (n : ℝ) * ε) / (10 * b) := by
    field_simp
  rw [gateFloor, he, mul_comm (3 / 16 : ℝ), ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 16),
    ← log_lt_iff_lt_exp (by positivity), log_div hd.ne' (by norm_num),
    log_div one_ne_zero hd.ne', log_one, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma gate_exp_nat (k : ℕ) : exp k ≤ (3 : ℝ) ^ k := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le k

private lemma gate_log_200 (hd : 0 < δ) (hd' : δ ≤ 1 / 200) :
    4 ≤ log (1 / δ) := by
  rw [le_log_iff_exp_le (by positivity)]
  have h : exp 4 ≤ (3 : ℝ) ^ 4 := by simpa using gate_exp_nat 4
  have h' : 200 ≤ 1 / δ := (le_div_iff₀ hd).mpr (by linarith)
  linarith

private lemma gate_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hε : 0 < ε) (hε' : ε < 10) (hd : 0 < δ) (hd' : δ ≤ 1 / 200)
    (hgap : 3 * (8 * a + 8 * log (1 / δ) + 10) ≤
      10 * b * (log (3 / 16) + log (1 / δ))) :
    ∃ n : ℕ, 3 ≤ n ∧ (8 * a + 8 * log (1 / δ)) / ε ≤ n ∧ δ < gateFloor n (b / ε) := by
  let t := (8 * a + 8 * log (1 / δ)) / ε
  have ht : 3 ≤ t := (le_div_iff₀ hε).mpr (by linarith [gate_log_200 hd hd'])
  have hn : (3 : ℝ) ≤ ⌈t⌉₊ := ht.trans (Nat.le_ceil t)
  refine ⟨⌈t⌉₊, by exact_mod_cast hn, Nat.le_ceil t, (gateFloor_lt_iff hb hε hd).mpr ?_⟩
  have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by linarith : 0 ≤ t)) hε
  rw [add_mul, one_mul, show t * ε = 8 * a + 8 * log (1 / δ) from div_mul_cancel₀ _ hε.ne'] at hc
  linarith only [hgap, hε', hc]

/-- R1 with γ = δ and one query. The range here is 0 < δ ≤ 1/200. -/
theorem gate_R1 (hε : 0 < ε) (hε' : ε < 10) (hd : 0 < δ) (hd' : δ ≤ 1 / 200) :
    ∃ n : ℕ, 3 ≤ n ∧ (8 * log (1 / δ) + 8 * log (1 / δ)) / ε ≤ n ∧
      ∃ τ > 0, ¬ gatePrivate n (4 / ε) (8 / ε) ε δ τ := by
  have h₁ : 2 ≤ log ((200 : ℝ) ^ 2 * (3 / 16) ^ 5) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h : exp 2 ≤ (3 : ℝ) ^ 2 := by simpa using gate_exp_nat 2
    exact h.trans (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at h₁
  push_cast at h₁
  have h₂ : log 200 ≤ log (1 / δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have ha : 0 ≤ log (1 / δ) := by linarith [gate_log_200 hd hd']
  obtain ⟨n, hn, ht, hg⟩ := gate_window ha (by norm_num : (0 : ℝ) < 8)
    hε hε' hd hd' (by linarith only [h₁, h₂])
  exact ⟨n, hn, ht, gate_printed_noise hn (by positivity) (by positivity) hε hd hg⟩

/-- R1' with γ = 1/2 and one query. The range here is 0 < δ ≤ 1/10000. -/
theorem gate_R1_prime (hε : 0 < ε) (hε' : ε < 10) (hd : 0 < δ) (hd' : δ ≤ 1 / 10000) :
    ∃ n : ℕ, 3 ≤ n ∧ (8 * log 2 + 8 * log (1 / δ)) / ε ≤ n ∧
      ∃ τ > 0, ¬ gatePrivate n (2 / ε) (4 / ε) ε δ τ := by
  have h₁ : 4 ≤ log ((10000 : ℝ) ^ 2 * (3 / 16) ^ 5 / 2 ^ 3) := by
    rw [le_log_iff_exp_le (by norm_num)]
    have h : exp 4 ≤ (3 : ℝ) ^ 4 := by simpa using gate_exp_nat 4
    exact h.trans (by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at h₁
  push_cast at h₁
  have h₂ : log 10000 ≤ log (1 / δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have ha : 0 ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨n, hn, ht, hg⟩ := gate_window ha (by norm_num : (0 : ℝ) < 4)
    hε hε' hd (by linarith) (by linarith only [h₁, h₂])
  exact ⟨n, hn, ht, gate_printed_noise hn (by positivity) (by positivity) hε hd hg⟩

/-- A necessary user count for R1 when privacy must hold for every positive radius. -/
theorem gate_necessary (hn : 3 ≤ n) (hε : 0 < ε) (hd : 0 < δ)
    (h : ∀ τ > 0, gatePrivate n (4 / ε) (8 / ε) ε δ τ) :
    80 / (3 * ε) * log (3 / (16 * δ)) ≤ n := by
  have hle : gateFloor n (8 / ε) ≤ δ := by
    by_contra! hlt
    obtain ⟨τ, ht, hf⟩ := gate_printed_noise hn (by positivity : 0 < 4 / ε)
      (by positivity) hε hd hlt
    exact hf (h τ ht)
  have hm := mt (gateFloor_lt_iff (n := n) (by norm_num : (0 : ℝ) < 8) hε hd).mpr
    (not_lt.mpr hle)
  rw [show (3 : ℝ) / (16 * δ) = 3 / 16 * (1 / δ) by ring,
    log_mul (by norm_num) (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

private lemma gateFloor_below {b : ℝ} (hb : 0 < b) (hε : 0 < ε) (hd : 0 < δ)
    (h : 10 * b * log (1 / δ) ≤ 3 * (n : ℝ) * ε) :
    gateFloor n (b / ε) < δ := by
  unfold gateFloor
  refine lt_of_lt_of_le (mul_lt_of_lt_one_left (exp_pos _) (by norm_num)) ?_
  rw [← le_log_iff_exp_le hd,
    show -(3 * (n : ℝ)) / (10 * (b / ε)) = -(3 * (n : ℝ) * ε) / (10 * b) by field_simp,
    div_le_iff₀ (by positivity)]
  rw [log_div one_ne_zero hd.ne', log_one] at h
  linarith

/-- At γ = δ the printed count puts the R1' lower bound below δ. -/
theorem gate_R1_prime_equal (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hn : (8 * log (1 / δ) + 8 * log (1 / δ)) / ε ≤ n) :
    gateFloor n (4 / ε) < δ := by
  rw [div_le_iff₀ hε] at hn
  apply gateFloor_below (by norm_num) hε hd
  linarith [log_nonneg ((one_le_div hd).mpr hd'.le)]

/-- The count in Proposition 3.6 puts the R1 lower bound below δ. -/
theorem gate_prop36 (hε : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hn : 40 * log (4 / δ) / ε ≤ n) :
    gateFloor n (8 / ε) < δ := by
  rw [div_le_iff₀ hε] at hn
  have hl : log (1 / δ) ≤ log (4 / δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hd.le)
  apply gateFloor_below (by norm_num) hε hd
  linarith [log_nonneg ((one_le_div hd).mpr hd'.le)]

/-- `gatePrivate` in plain words: the usual `(ε, δ)` inequality for every pair of inputs
that differ in at most one user and every measurable set. -/
theorem gatePrivate_iff (n : ℕ) (bT bq ε δ τ : ℝ) : gatePrivate n bT bq ε δ τ ↔
    ∀ x x' : Fin n → ℝ, (∃ j, ∀ i, i ≠ j → x i = x' i) → ∀ S : Set ℝ, MeasurableSet S →
      gateMech bT bq (gateSigma n ε δ τ) τ x' S ≤
        ENNReal.ofReal (Real.exp ε) * gateMech bT bq (gateSigma n ε δ τ) τ x S
          + ENNReal.ofReal δ := by
  unfold gatePrivate
  rw [dp_iff]
  constructor
  · rintro h x x' ⟨j, hj⟩ S hS
    exact indist_approx_iff.mp (h x x' ⟨j, fun _ => trivial, fun i hi => hj i hi⟩) S hS
  · rintro h x x' ⟨j, _, hj⟩
    exact indist_approx_iff.mpr (h x x' ⟨j, fun i hi => hj i hi⟩)

/-- The instance of `gate450` refutes the DP predicate at the radius `1/1000`:
450 users, `ε = 1/2`, `δ = 1/1000000`, Laplace scales 8 and 16. -/
theorem gate450_not_private :
    ¬ gatePrivate 450 8 16 (1 / 2) (1 / 1000000) (1 / 1000) := by
  rw [gatePrivate_iff]
  intro h
  obtain ⟨_, ⟨j, _, hj⟩, _, _, _, _, hbad⟩ := gate450
  have h1 := h (gateBlock (Finset.Iio (225 : Fin 450))) (gateBlock (Finset.Iic (225 : Fin 450)))
    ⟨j, fun i hi => by by_contra hne; exact hi (hj i (Ne.symm hne))⟩
    (Set.Ioi (1 / 4)) measurableSet_Ioi
  have := gateMech_prob (n := 450) (bT := 8) (bq := 16) (by norm_num) (by norm_num)
    (gateSigma 450 (1 / 2) (1 / 1000000) (1 / 1000)) (1 / 1000)
    (gateBlock (Finset.Iio (225 : Fin 450)))
  have hm := measure_ne_top (gateMech 8 16 (gateSigma 450 (1 / 2) (1 / 1000000) (1 / 1000))
    (1 / 1000) (gateBlock (Finset.Iio (225 : Fin 450)))) (Set.Ioi (1 / 4))
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (by norm_num)] at h2
  exact absurd h2 (not_le.mpr hbad)

end DPLean.ConcentrationGateMean
