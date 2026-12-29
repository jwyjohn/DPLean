import DPLean.OneDirection.ProfileSGD
import DPLean.OneDirection.DPSGD
import DPLean.Literature.GroupSampling
import DPLean.Sampling.TwoLevelHospital
import DPLean.Sampling.NestedCaps

/-!
# Sampling notes or patients before a signed degree cap

For a patient with at most `K` notes, let `X` count successes in `K` independent trials
of rate `q`. Set `r = Pr[X ≥ D]`. Among patient rates in the open unit interval,
`r` is the largest rate whose scalar curve is never above the note curve for nonnegative
privacy levels (`largest_rate`, under the conditions below).

## Choices in the definitions

| Choice | Meaning |
| :--- | :--- |
| Adjacency | Add or remove one patient and every note of that patient. |
| Observer | All noisy decoded sums. Sampling coins and accepted sets stay hidden. |
| Sampling E | Each note independently with rate `q` at each step. |
| Sampling P | Each patient independently with rate `p` at each step, including all their notes. |
| Projection | For each coordinate use `NoteTable.signedSum` with fixed identifier ties and fresh caps for each sign. |
| Capacities | Each patient and clinician has cap `D`. One hospital has capacity equal to the size of the note universe. |
| Output | Apply a fixed real linear map `U` to the sums and add isotropic Gaussian noise of scale `σ`. |
| Construction | A star with one patient, `K` notes, distinct clinicians and equal vectors at a vertex of the clipping box. |

## Scalar results

`δE` and `δP` use `profileCurve` with the same noise and `T` independent scalar steps.
The note shift is `a min(X,D)`. The patient shift is `a D` with probability `p` and zero
otherwise. The reference distribution in each step is centred Gaussian noise.
So these are the curves for removal of the patient (mixture against noise). For `ε ≥ 0`
they also bound the addition direction (`multigroup_one_direction`).

* For integers `2 ≤ D ≤ K`, `T ≥ 1`, real `a > 0`, `0 < q < 1`, `0 < p < 1` and
  `σ : ℝ≥0` nonzero, `patient_le_iff` gives the comparison at all `ε ≥ 0` iff `p ≤ r`.
  `largest_rate` includes attainment at `p = r`. For `p > r`, `eventually_patient_gt`
  gives a strictly larger patient curve for all sufficiently large `ε`.
* With `2 ≤ D ≤ K` and `0 < q < 1`, `matched_rate_gt` gives `r < p` whenever
  `p D = E[min(X,D)]`. Thus at equal mean kept counts P is strictly worse at large
  `ε` for every positive run length under the scalar conditions above.
* Under those scalar conditions with `T = 1`, `p = q` and `r < q`, `one_crossing`
  gives a unique positive crossing. P is strictly lower from zero up to the crossing
  and strictly higher above it.

For `p ≤ r`, thinning the event `X ≥ D` gives the smaller shift on the same probability
space. Domination composes. In the other direction the full diagonal shift occurs with
probabilities `r^T` and `p^T`. All other note shifts have strictly smaller norm.
Finiteness gives a common strict bound. Projection on the diagonal bounds P from below.
`mixGauss_unique_crossing` compares the resulting mixtures. For one step it also applies
directly to the capped weights. Restriction to `D` trials and `hospital_unique_crossing`
give the strict inequality at zero.

## Graph results

The notes have a finite linearly ordered identifier type. Patient and clinician identifiers
have decidable equality. The dimension `n` of the input and the dimension of the real
inner product output space are arbitrary and finite. The output uses its Borel sets.
For `C ≥ 0` each weight has absolute value at most `C` for each history, note and coordinate.
The scale `radius U C` is `C` times the largest norm of the image of a sign vector.

* `accepted_trim` preserves the accepted set when each patient cap is reduced to the
  available count on a containing set. `signed_cap` applies the patient bound to both
  scans. `cube_bound` uses the convex hull of the vertices. This gives `decoded_bound`
  with scale `radius U C`.
* `note_private` and `patient_private` give both directions by `multigroup_one_direction`
  for all natural `D,T`, rates in the closed unit interval, `σ ≠ 0` and `ε ≥ 0`.
  Both assume `hF`, measurability in the history for every step and sample.
  E needs at most `K` notes of the protected patient. P needs a finite patient type.
* For `D ≤ K`, `C > 0` and `radius U C > 0`, `star_reached` constructs a single choice
  of clipped vectors for both samplers. By `multigroup_reached` both divergences agree
  with those of their respective scalar pairs for every rate in the closed unit interval,
  every `σ ≠ 0`, natural `T` and real `ε`.

## Interpretation and limits (not in Lean)

Equal rates give equal expected work when counting gradient evaluations. This does not
imply equal utility. P can compute up to `K` gradients of a patient and keep only `D`
in a scan. The matched mean concerns the scalar counts, before any competing clinician
constraint. Numerical results for long runs indicate that the crossing can occur at
a negligible `δ`. The criterion alone cannot select a sampler for a utility target.

In a numerical example with `K = 3`, `D = 2`, `p = q = 1/4`, `a = σ = 1`,
`r = 5/32` and the one-step crossing is near `ε = 1.6172443335`, `δ = 0.0510256503`.

The file does not prove a frame conversion, adaptive measurability from the sorting
procedure, utility, or uniqueness of a crossing across several steps. The attainment
claim concerns arbitrary bounded contributions. It makes no claim of attainment for
gradients of a specified loss.

## Prior work (not in Lean)

* arXiv 2611.38585v1, Theorems 4 and 6 and Appendix A, Algorithms 2 and 3, supply
  the signed projection. Algorithm 1 and Theorem 5 address full batches. Section IV
  discusses stochastic gradients. The full batch result stands. The source protects each node of
  a general graph; this file protects only the patients of a bipartite graph. The fixed
  tie rule, sampling before projection and the note ceiling are additions of this file.
* The exact curve is partly known. The upper bound follows easily from the random norm
  comparison in arXiv 2401.10294v2, Lemma 2.9, and the binomial pair in Theorem 3.1,
  once the capped sensitivity is established.
* arXiv 2407.07737v1, Conjecture 1 and Lemma 1, compare equal sampling rates with
  contribution limits before sampling and give an integer order Rényi result.
* arXiv 2611.33672v1, Theorem 5.3, projects once at a separate privacy cost, releases a
  degree bound `D'`, samples the retained edges and uses group privacy of size `D'`.
  Our remark: the sampled count of one node is then dominated by a binomial count with
  `D'` trials, so no ceiling `K` is needed. We do not compare that method here.
* arXiv 2611.37840v1, Theorems 4.3 and 4.4, use binomial counts for structured
  subsampling under a degree bound.
* arXiv 2506.08347v3 caps node degrees before sampling and scales gradients by node
  counts in the sampled batch. It gives no comparison of the two samplers of this file.
* In the search of 29 December 2026 we did not find the criterion `p ≤ r` for a cap
  applied after sampling. This is a small exact answer of low to medium practical importance.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DPLean.CappedSampler

noncomputable section

variable {K D T : ℕ} {a p q : ℝ} {σ : ℝ≥0}

def capE (D : ℕ) (a : ℝ) (m : ℕ) : ℝ := a * (min m D : ℕ)

def capP (D : ℕ) (a : ℝ) : ℕ → ℝ := capE 1 (a * D)

def δE (K D : ℕ) (a q : ℝ) (σ : ℝ≥0) :=
  profileCurve K (fun _ => ENNReal.ofReal q) (fun _ => capE D a) (fun _ => σ)

def δP (D : ℕ) (a p : ℝ) (σ : ℝ≥0) :=
  profileCurve 1 (fun _ => ENNReal.ofReal p) (fun _ => capP D a) (fun _ => σ)

/-- Binomial mass from D through K, including both endpoints. -/
def capTail (K D : ℕ) (q : ℝ) : ℝ :=
  ∑ j : Fin (K + 1) with D ≤ j.val, binomWeight K q j

def keptMean (K D : ℕ) (q : ℝ) : ℝ :=
  ∑ j : Fin (K + 1), (min j.val D : ℕ) * binomWeight K q j

private lemma capTail_one (p : ℝ) : capTail 1 1 p = p := by
  simp [capTail, Finset.sum_filter, Fin.sum_univ_succ, binomWeight]

private lemma weightPos (hq : 0 < q) (hq' : q < 1) (j : Fin (K+1)) :
    0 < binomWeight K q j := by
  have := Nat.choose_pos (show j.val ≤ K by omega)
  have := sub_pos.mpr hq'
  unfold binomWeight
  positivity

theorem capTail_mem (hD : 0 < D) (hK : D ≤ K) (hq : 0 < q) (hq' : q < 1) :
    0 < capTail K D q ∧ capTail K D q < 1 := by
  unfold capTail
  constructor
  · exact Finset.sum_pos (fun j _ => weightPos hq hq' j)
      ⟨⟨D, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  · rw [← sum_binomWeight K q]
    exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ 0)
      (by simp [hD.ne']) (weightPos hq hq' _) (fun j _ _ => (weightPos hq hq' j).le)

/-- The contribution from a single sampled note makes the matched rate strictly larger. -/
theorem matched_rate_gt (hD : 2 ≤ D) (hK : D ≤ K) (hq : 0 < q) (hq' : q < 1)
    (hm : p * D = keptMean K D q) : capTail K D q < p := by
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  rw [hm, capTail, Finset.sum_filter, Finset.sum_mul, keptMean]
  refine Finset.sum_lt_sum (fun j _ => ?_) ?_
  · split
    · next h => rw [min_eq_right h, mul_comm]
    · rw [zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (weightPos hq hq' j).le
  · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simpa [show ¬D ≤ 1 by omega, min_eq_left (show 1 ≤ D by omega)] using
      weightPos hq hq' (⟨1, by omega⟩ : Fin (K+1))

private lemma maskIntegral (K : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) (g : ℕ → ℝ≥0∞) :
    (∫⁻ b, g (sampledSet b).card ∂bernoulliMask (Fin K) (ENNReal.ofReal q)) =
      ∑ j : Fin (K+1), ENNReal.ofReal (binomWeight K q j) * g j.val := by
  unfold sampledSet
  rw [lintegral_mask_card (ENNReal.ofReal_le_one.2 hq')
    (show (Finset.univ : Finset (Fin K)).card = K by simp), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [binomWeight, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hq, ENNReal.ofReal_pow (sub_nonneg.2 hq'), ENNReal.ofReal_sub _ hq,
    ENNReal.ofReal_one, ENNReal.ofReal_natCast]

private def hit (K D : ℕ) : Set (Fin K → Bool) := {b | D ≤ (sampledSet b).card}

private lemma hitMass (K D : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    bernoulliMask (Fin K) (ENNReal.ofReal q) (hit K D) = ENNReal.ofReal (capTail K D q) := by
  classical
  rw [← lintegral_indicator_one MeasurableSet.of_discrete, capTail,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => binomWeight_nonneg_of_mem hq hq' j),
    Finset.sum_filter]
  have e (b : Fin K → Bool) : (hit K D).indicator (1 : (Fin K → Bool) → ℝ≥0∞) b =
      if D ≤ (sampledSet b).card then 1 else 0 := by
    by_cases h : D ≤ (sampledSet b).card <;> simp [Set.indicator, hit, h]
  simp_rw [e]
  simpa using maskIntegral K hq hq' (fun n => if D ≤ n then 1 else 0)

section Mixture

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

private lemma binaryShift (ρ : Measure J) [IsProbabilityMeasure ρ] (S : Set J)
    [DecidablePred (· ∈ S)] (L M : ℝ) (σ : ℝ≥0) :
    (ρ.bind fun b => gaussianReal (if b ∈ S then M else L) (σ ^ 2)) =
      mix (ρ S) (gaussianReal L (σ ^ 2)) (gaussianReal M (σ ^ 2)) := by
  have hs : MeasurableSet S := .of_discrete
  ext A hA
  rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable, mix_apply]
  have e (b : J) : gaussianReal (if b ∈ S then M else L) (σ ^ 2) A =
      S.piecewise (fun _ => gaussianReal M (σ ^ 2) A)
        (fun _ => gaussianReal L (σ ^ 2) A) b := by
    by_cases hb : b ∈ S <;> simp [hb]
  simp_rw [e]
  rw [lintegral_piecewise hs, setLIntegral_const, setLIntegral_const, prob_compl_eq_one_sub hs]
  ring

private lemma scalarOrder (ρ : Measure J) [IsProbabilityMeasure ρ] {f g : J → ℝ}
    (hf : ∀ b, 0 ≤ f b) (hle : ∀ b, f b ≤ g b) (hσ : σ ≠ 0) :
    Dominates (ρ.bind fun b => gaussianReal (g b) (σ ^ 2)) (gaussianReal 0 (σ ^ 2))
      (ρ.bind fun b => gaussianReal (f b) (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) := by
  have e : isoGaussian ℝ σ = gaussianReal 0 (σ ^ 2) := by
    simpa using isoGaussian_map_inner (E := ℝ) σ (e := 1) (by simp)
  have h := dominates_shiftedIso_remove ρ (a := f) (w := g)
    (fun b => by rw [Real.norm_of_nonneg (hf b)]; exact hle b) hσ
  simpa only [shiftedIso, e, gaussianReal_map_const_add, zero_add] using h

end Mixture

private lemma patientStepEq (hp : 0 ≤ p) (hp' : p ≤ 1) (D : ℕ) (a : ℝ) (σ : ℝ≥0) :
    profileStep 1 (ENNReal.ofReal p) (capP D a) σ = pairP (ENNReal.ofReal p) (a * D) σ := by
  classical
  have : Fact (ENNReal.ofReal p ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hp'⟩
  have e (b : Fin 1 → Bool) : capP D a (sampledSet b).card =
      if b ∈ hit 1 1 then a * D else 0 := by
    split
    · next h =>
        change 1 ≤ (sampledSet b).card at h
        rw [capP, capE, min_eq_right h, Nat.cast_one, mul_one]
    · next h =>
        change ¬1 ≤ (sampledSet b).card at h
        rw [capP, capE, show (sampledSet b).card = 0 by omega]
        simp
  unfold profileStep pairP
  simp_rw [e]
  rw [binaryShift, hitMass _ _ hp hp', capTail_one]

private lemma stepOrder (hD : 0 < D) (hK : D ≤ K) (ha : 0 < a) (hq : 0 < q) (hq' : q < 1)
    (hp : 0 < p) (hp' : p < 1) (hσ : σ ≠ 0) (h : p ≤ capTail K D q) :
    Dominates (profileStep K (ENNReal.ofReal q) (capE D a) σ) (gaussianReal 0 (σ ^ 2))
      (profileStep 1 (ENNReal.ofReal p) (capP D a) σ) (gaussianReal 0 (σ ^ 2)) := by
  classical
  let r := capTail K D q
  have hr : 0 < r := (capTail_mem hD hK hq hq').1
  have hc := (div_le_one hr).2 h
  have : Fact (ENNReal.ofReal q ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hq'.le⟩
  have : Fact (ENNReal.ofReal (p / r) ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hc⟩
  let μ := bernoulliMask (Fin K) (ENNReal.ofReal q)
  let ν := bernoulliMask (Fin 1) (ENNReal.ofReal (p / r))
  let S := hit K D ×ˢ hit 1 1
  have hS : μ.prod ν S = ENNReal.ofReal p := by
    rw [Measure.prod_prod, hitMass _ _ hq.le hq'.le, hitMass _ _ (div_pos hp hr).le hc,
      capTail_one, ← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  have e : ((μ.prod ν).bind fun b => gaussianReal (capE D a (sampledSet b.1).card) (σ ^ 2))
      = profileStep K (ENNReal.ofReal q) (capE D a) σ := by
    ext A hA
    rw [profileStep, Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
    simp [μ]
  rw [← e, patientStepEq hp.le hp'.le, pairP, ← hS, ← binaryShift]
  refine scalarOrder _ (fun b => by split <;> positivity) (fun b => ?_) hσ
  split
  · next hb =>
      have hb' : D ≤ (sampledSet b.1).card := hb.1
      simp [capE, min_eq_right hb']
  · unfold capE
    positivity

private lemma stepProb (K : ℕ) (hq : q ≤ 1) (s : ℕ → ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (profileStep K (ENNReal.ofReal q) s σ) := by
  have : Fact (ENNReal.ofReal q ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hq⟩
  constructor
  rw [profileStep, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  simp

private lemma repeatOrder {A B N : Measure ℝ} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure N] (h : Dominates A N B N) (T : ℕ) :
    Dominates (Measure.pi fun _ : Fin T => A) (Measure.pi fun _ : Fin T => N)
      (Measure.pi fun _ : Fin T => B) (Measure.pi fun _ : Fin T => N) := by
  have eq (C : Measure ℝ) [IsProbabilityMeasure C] :
      adaptiveRun (fun t : ℕ => Kernel.const (Fin t → ℝ) C) T = Measure.pi fun _ : Fin T => C := by
    simpa using SGD.adaptiveRun_map_eq_pi (fun t : ℕ => Kernel.const (Fin t → ℝ) C)
      measurable_id (fun _ => C) (fun _ _ => by simp) T
  have hh := dominates_adaptiveRun (P := fun _ => A) (Q := fun _ => N)
    (κ := fun t => Kernel.const (Fin t → ℝ) B) (κ' := fun t => Kernel.const (Fin t → ℝ) N)
    (fun _ _ => by simpa using h) T
  rwa [eq, eq] at hh

private abbrev Vec (T : ℕ) := EuclideanSpace ℝ (Fin T)

private lemma gaussianProduct (w : Fin T → ℝ) (σ : ℝ≥0) :
    (Measure.pi fun t => gaussianReal (w t) (σ ^ 2)).map (MeasurableEquiv.toLp 2 (Fin T → ℝ))
      = (isoGaussian (Vec T) σ).map fun z => WithLp.toLp 2 w + z := by
  have e (m : ℝ) : (gaussianReal 0 1).map (fun x => (σ : ℝ) * x + m) = gaussianReal m (σ ^ 2) := by
    rw [show (fun x : ℝ => (σ : ℝ) * x + m) = (fun x => x + m) ∘ (fun x => (σ : ℝ) * x)
      from rfl, ← Measure.map_map (measurable_add_const m) (measurable_const_mul (σ : ℝ)),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp
  have h : (Measure.pi fun t => gaussianReal (w t) (σ ^ 2)) =
      (Measure.pi fun _ : Fin T => gaussianReal 0 1).map (fun x i => (σ : ℝ) * x i + w i) := by
    rw [Measure.pi_map_pi (f := fun i y => (σ : ℝ) * y + w i)
      (fun _ => (measurable_id.const_mul _ |>.add_const _).aemeasurable)]
    simp_rw [e]
  simp_rw [add_comm (WithLp.toLp 2 w)]
  rw [h, isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (MeasurableEquiv.measurable _)
    (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp _ _)]
  congr 1

private def shifts (D : ℕ) (a : ℝ) (b : Fin T → Fin K → Bool) : Vec T :=
  WithLp.toLp 2 fun t => capE D a (sampledSet (b t)).card

private def masks (T K : ℕ) (q : ℝ) :=
  Measure.pi fun _ : Fin T => bernoulliMask (Fin K) (ENNReal.ofReal q)

private lemma masksProb (T K : ℕ) (hq : q ≤ 1) : IsProbabilityMeasure (masks T K q) := by
  have : Fact (ENNReal.ofReal q ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hq⟩
  unfold masks
  infer_instance

private def allHit (T K D : ℕ) := Set.univ.pi fun _ : Fin T => hit K D

private lemma allHitMass (T K D : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    masks T K q (allHit T K D) = ENNReal.ofReal (capTail K D q ^ T) := by
  have : Fact (ENNReal.ofReal q ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hq'⟩
  have hr : 0 ≤ capTail K D q :=
    Finset.sum_nonneg fun j _ => binomWeight_nonneg_of_mem hq hq' j
  rw [masks, allHit, Measure.pi_pi, ENNReal.ofReal_pow hr]
  simp [hitMass K D hq hq']

private lemma curveIso (K D T : ℕ) (hq : q ≤ 1) (a : ℝ) (σ : ℝ≥0) (ε : ℝ) :
    δE K D a q σ T ε =
      hockeyStick ε (shiftedIso (masks T K q) (shifts D a) σ) (isoGaussian (Vec T) σ) := by
  have : Fact (ENNReal.ofReal q ≤ 1) := ⟨ENNReal.ofReal_le_one.2 hq⟩
  let κ : Fin T → Kernel (Fin K → Bool) ℝ := fun _ =>
    ⟨fun b => gaussianReal (capE D a (sampledSet b).card) (σ ^ 2), .of_discrete⟩
  have hκ : ∀ t, IsMarkovKernel (κ t) := fun _ =>
    ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  have law : (Measure.pi fun _ : Fin T => profileStep K (ENNReal.ofReal q) (capE D a) σ) =
      (masks T K q).bind fun b => Measure.pi fun t => gaussianReal
        (capE D a (sampledSet (b t)).card) (σ ^ 2) :=
    @pi_bind_eq_bind_pi (Fin T) _ (fun _ => Fin K → Bool) (fun _ => ℝ) _ _
      (fun _ => bernoulliMask (Fin K) (ENNReal.ofReal q)) _ κ hκ
  have h0 := gaussianProduct (fun _ : Fin T => 0) σ
  have hz : (WithLp.toLp 2 fun _ : Fin T => (0 : ℝ)) = (0 : Vec T) := rfl
  simp only [hz, zero_add, Measure.map_id'] at h0
  rw [δE, profileCurve, ← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.toLp 2 (Fin T → ℝ)), law, h0]
  congr 1
  ext S hS
  have hm := (MeasurableEquiv.toLp 2 (Fin T → ℝ)).measurable
  rw [Measure.map_apply hm hS, Measure.bind_apply (hm hS) Measurable.of_discrete.aemeasurable,
    shiftedIso, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [← Measure.map_apply hm hS, gaussianProduct]
  rfl

private def diagonal (T : ℕ) (c : ℝ) : Vec T := WithLp.toLp 2 fun _ => c

private lemma diagPos (hT : 1 ≤ T) {c : ℝ} (hc : 0 < c) : 0 < ‖diagonal T c‖ := by
  apply norm_pos_iff.2
  intro he
  exact hc.ne' (congrArg (fun z : Vec T => z ⟨0, by omega⟩) he)

private lemma fullShift {b : Fin T → Fin K → Bool} (hb : b ∈ allHit T K D) (a : ℝ) :
    shifts D a b = diagonal T (a * D) := by
  ext t
  have ht : D ≤ (sampledSet (b t)).card := Set.mem_univ_pi.mp hb t
  change capE D a _ = _
  rw [capE, min_eq_right ht]
  rfl

private lemma shiftGap (ha : 0 < a) {b : Fin T → Fin K → Bool} (hb : b ∉ allHit T K D) :
    ‖shifts D a b‖ < ‖diagonal T (a * D)‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change ∑ t, (a * (min (sampledSet (b t)).card D : ℕ)) ^ 2 < ∑ _ : Fin T, (a * D) ^ 2
  refine Finset.sum_lt_sum (fun t _ => ?_) ?_
  · gcongr
    exact min_le_right _ _
  · rw [allHit, Set.mem_univ_pi] at hb
    obtain ⟨t, ht⟩ := not_forall.mp hb
    change ¬D ≤ (sampledSet (b t)).card at ht
    refine ⟨t, Finset.mem_univ _, ?_⟩
    rw [min_eq_left (lt_of_not_ge ht).le]
    gcongr
    exact lt_of_not_ge ht

private lemma noteUpper (K : ℕ) (hD : 0 < D) (hT : 1 ≤ T) (ha : 0 < a)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hσ : σ ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ L < ‖diagonal T (a * D)‖ ∧ ∀ ε,
      δE K D a q σ T ε ≤ hockeyStick ε
        (mix (ENNReal.ofReal (capTail K D q ^ T)) (gaussianReal L (σ ^ 2))
          (gaussianReal ‖diagonal T (a * D)‖ (σ ^ 2))) (gaussianReal 0 (σ ^ 2)) := by
  classical
  have hρ := masksProb T K hq'
  let M := ‖diagonal T (a * D)‖
  have hM : 0 < M := diagPos hT (by positivity)
  let f := fun b : Fin T → Fin K → Bool =>
    if b ∈ allHit T K D then 0 else ‖shifts D a b‖
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hfb : f b < M := by
    unfold f
    split
    · exact hM
    · next h => exact shiftGap ha h
  have h0 : 0 ≤ f b := by unfold f; split <;> positivity
  obtain ⟨L, hL, hL'⟩ := exists_between hfb
  refine ⟨L, h0.trans_lt hL, hL', fun ε => ?_⟩
  rw [curveIso K D T hq', ← allHitMass T K D hq hq', ← binaryShift]
  refine dominates_shiftedIso_remove _ (fun x => ?_) hσ ε
  split
  · next hx => exact le_of_eq (congrArg norm (fullShift hx a))
  · next hx =>
      have h := (hb x (Finset.mem_univ x)).trans hL.le
      simpa only [f, ite_eq_right hx] using h

private lemma projectLaw {J : Type*} [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (ρ : Measure J) (f : J → Vec T) {e : Vec T} (he : ‖e‖ = 1) (σ : ℝ≥0) :
    (shiftedIso ρ f σ).map (fun x => inner ℝ e x) =
      ρ.bind fun j => gaussianReal (inner ℝ e (f j)) (σ ^ 2) := by
  have hi : Measurable fun x => inner ℝ e x := by fun_prop
  ext S hS
  rw [Measure.map_apply hi hS, shiftedIso, Measure.bind_apply (hi hS)
    Measurable.of_discrete.aemeasurable, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun j => ?_
  have eq : (fun x => inner ℝ e x) ∘ (fun x => f j + x) =
      (fun y => inner ℝ e (f j) + y) ∘ fun x => inner ℝ e x := by
    funext x
    exact inner_add_right _ _ _
  rw [← Measure.map_apply hi hS, Measure.map_map hi (measurable_const_add _), eq,
    ← Measure.map_map (measurable_const_add _) hi, isoGaussian_map_inner σ he,
    gaussianReal_map_const_add, zero_add]

private lemma patientLower (hD : 0 < D) (hT : 1 ≤ T) (ha : 0 < a)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (pairP (ENNReal.ofReal (p ^ T)) ‖diagonal T (a * D)‖ σ)
      (gaussianReal 0 (σ ^ 2)) ≤ δP D a p σ T ε := by
  classical
  let d := diagonal T (a * D)
  have hd : 0 < ‖d‖ := diagPos hT (by positivity)
  let e := ‖d‖⁻¹ • d
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hd.ne']
  have hρ := masksProb T 1 hp'
  have hmass := allHitMass T 1 1 hp hp'
  rw [capTail_one] at hmass
  change _ ≤ δE 1 1 (a * D) p σ T ε
  rw [curveIso _ _ _ hp', pairP, ← hmass, ← binaryShift]
  have h := hockeyStick_map_le ε (shiftedIso (masks T 1 p) (shifts 1 (a * D)) σ)
    (isoGaussian (Vec T) σ) (T := fun x => inner ℝ e x) (by fun_prop)
  rw [projectLaw _ _ he, isoGaussian_map_inner σ he] at h
  refine le_trans ?_ h
  refine scalarOrder _ (fun b => by split <;> positivity) (fun b => ?_) hσ ε
  split
  · next hb =>
      rw [fullShift hb, Nat.cast_one, mul_one]
      change ‖d‖ ≤ inner ℝ (‖d‖⁻¹ • d) d
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hd.ne']
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change 0 ≤ capE 1 (a * D) (sampledSet (b i)).card * (‖d‖⁻¹ * (a * D))
    unfold capE
    positivity

private lemma rescaleNormal (hσ : (σ : ℝ) ≠ 0) (m : ℝ) :
    (gaussianReal (m / σ) 1).map (MeasurableEquiv.mulLeft₀ (σ : ℝ) hσ) =
      gaussianReal m (σ ^ 2) := by
  change (gaussianReal (m / σ) 1).map (fun x => (σ : ℝ) * x) = _
  rw [gaussianReal_map_const_mul, mul_div_cancel₀ _ hσ]
  congr 1
  · ext; simp

private lemma rescaleMix (L M p : ℝ) (hσ : σ ≠ 0) (ε : ℝ) :
    hockeyStick ε (mix (ENNReal.ofReal p) (gaussianReal L (σ ^ 2))
      (gaussianReal M (σ ^ 2))) (gaussianReal 0 (σ ^ 2)) =
    hockeyStick ε (mix (ENNReal.ofReal p) (gaussianReal (L / σ) 1)
      (gaussianReal (M / σ) 1)) (gaussianReal 0 1) := by
  have hn : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  have h0 := rescaleNormal hn 0
  rw [zero_div] at h0
  rw [← rescaleNormal hn L, ← rescaleNormal hn M, ← h0,
    ← mix_map _ _ _ (MeasurableEquiv.measurable _), hockeyStick_map_equiv]

private lemma binaryCross {r L M : ℝ} (hr : 0 ≤ r) (hrp : r < p) (hp : p < 1)
    (hL : 0 < L) (hM : L < M) (hσ : σ ≠ 0) :
    ∃ ε₀, ∀ ε > ε₀,
      hockeyStick ε (mix (ENNReal.ofReal r) (gaussianReal L (σ ^ 2))
        (gaussianReal M (σ ^ 2))) (gaussianReal 0 (σ ^ 2)) <
      hockeyStick ε (pairP (ENNReal.ofReal p) M σ) (gaussianReal 0 (σ ^ 2)) := by
  let u : Fin 3 → ℝ := ![1-p, 0, p]
  let w : Fin 3 → ℝ := ![0, 1-r, r]
  let v : Fin 3 → ℝ := ![0, L / σ, M / σ]
  have hσ' : (0 : ℝ) < σ := by positivity
  have hl := div_pos hL hσ'
  have hm := div_lt_div_of_pos_right hM hσ'
  have hu : ∀ i, 0 ≤ u i := by intro i; fin_cases i <;> simp [u] <;> linarith
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> simp [w] <;> linarith
  have hu1 : ∑ i, u i = 1 := by simp [u, Fin.sum_univ_succ]
  have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]
  have hv : ∀ i, i ≠ 0 → 0 < v i := by intro i; fin_cases i <;> simp [v] <;> linarith
  have hv' : ∀ i, i ≠ 2 → v i < v 2 := by intro i; fin_cases i <;> simp [v] <;> linarith
  have hs : ∀ i, 0 ≤ (u i - w i) * ((v i - L / σ) * (v i - L / σ)) := by
    intro i
    by_cases hi : i = 1
    · simp [hi, v]
    · refine mul_nonneg ?_ (mul_self_nonneg _)
      fin_cases i <;> simp [u, w] at hi ⊢ <;> linarith
  obtain ⟨ε₀, _, _, _, _, h⟩ := mixGauss_unique_crossing hu hw hu1 hw1
    (show v 0 = 0 from rfl) hv hv' (show w 0 < u 0 from sub_pos.mpr hp) hrp hl hl hs
  refine ⟨ε₀, fun ε hε => ?_⟩
  rw [pairP, rescaleMix _ _ _ hσ, rescaleMix _ _ _ hσ, zero_div]
  simpa [mixGauss, Fin.sum_univ_succ, u, v, w, mix, ENNReal.ofReal_sub _ hr,
    ENNReal.ofReal_sub _ (hr.trans hrp.le)] using h ε hε

/-- Above the tail probability the patient curve eventually exceeds the note curve. -/
theorem eventually_patient_gt (hD : 2 ≤ D) (hK : D ≤ K) (hT : 1 ≤ T)
    (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (hp' : p < 1)
    (hσ : σ ≠ 0) (h : capTail K D q < p) :
    ∃ ε₀, ∀ ε > ε₀, δE K D a q σ T ε < δP D a p σ T ε := by
  have hD0 : 0 < D := by omega
  have hr := (capTail_mem hD0 hK hq hq').1
  obtain ⟨L, hL, hM, upper⟩ := noteUpper K hD0 hT ha hq.le hq'.le hσ
  obtain ⟨ε₀, cross⟩ := binaryCross (pow_nonneg hr.le T) (pow_lt_pow_left₀ h hr.le (by omega))
    (pow_lt_one₀ hp.le hp' (by omega)) hL hM hσ
  exact ⟨ε₀, fun ε hε => lt_of_le_of_lt (upper ε) ((cross ε hε).trans_le
    (patientLower hD0 hT ha hp.le hp'.le hσ ε))⟩

/-- Ordering at every nonnegative level is equivalent to a bound on the patient rate. -/
theorem patient_le_iff (hD : 2 ≤ D) (hK : D ≤ K) (hT : 1 ≤ T)
    (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (hp' : p < 1) (hσ : σ ≠ 0) :
    (∀ ε ≥ 0, δP D a p σ T ε ≤ δE K D a q σ T ε) ↔ p ≤ capTail K D q := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨x, hx⟩ := eventually_patient_gt hD hK hT ha hq hq' hp hp' hσ hgt
    exact (hx (max 0 x + 1) (by grind)).not_ge (h _ (by grind))
  · intro h ε _
    have hE := stepProb K hq'.le (capE D a) σ
    have hP := stepProb 1 hp'.le (capP D a) σ
    exact repeatOrder (stepOrder (by omega) hK ha hq hq' hp hp' hσ h) T ε

/-- The tail probability is itself an admissible rate and bounds every admissible rate. -/
theorem largest_rate (hD : 2 ≤ D) (hK : D ≤ K) (hT : 1 ≤ T)
    (ha : 0 < a) (hq : 0 < q) (hq' : q < 1) (hσ : σ ≠ 0) :
    IsGreatest {p : ℝ | 0 < p ∧ p < 1 ∧ ∀ ε ≥ 0, δP D a p σ T ε ≤ δE K D a q σ T ε}
      (capTail K D q) := by
  obtain ⟨hr, hr'⟩ := capTail_mem (by omega) hK hq hq'
  exact ⟨⟨hr, hr', (patient_le_iff hD hK hT ha hq hq' hr hr' hσ).2 le_rfl⟩,
    fun _ h => (patient_le_iff hD hK hT ha hq hq' h.1 h.2.1 hσ).1 h.2.2⟩

section Graph

variable {ι P B : Type*} [LinearOrder ι] [DecidableEq P] [DecidableEq B] {C : ℝ}

/-- Reducing each patient capacity to the number of available notes preserves the accepted
set on every subset, including either sign and the sample after deletion. -/
theorem accepted_trim (A : NoteTable ι P B Unit) {R S : Finset ι} (hR : R ⊆ S)
    (D : ℕ) (s : B → ℕ) (h : Unit → ℕ) :
    A.accepted (fun x => min (S.filter fun i => A.patient i = x).card D) s h R =
      A.accepted (fun _ => D) s h R := by
  let L := A.accepted (fun _ => D) s h R
  obtain ⟨hsub, hpat, hcl, hh, hrej⟩ := A.accepted_eq_iff.mp (show A.accepted
    (fun _ => D) s h R = L from rfl)
  refine A.accepted_eq_iff.mpr ⟨hsub, fun x => le_min ?_ (hpat x), hcl, hh, ?_⟩
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (hsub.trans hR))
  · exact fun i hi hn => (hrej i hi hn).imp_left (fun hfull => (min_le_right _ _).trans hfull)

private lemma trimSigned (A : NoteTable ι P B Unit) {R S : Finset ι} (hR : R ⊆ S)
    (D : ℕ) (s : B → ℕ) (h : Unit → ℕ) :
    A.signedSum (fun x => min (S.filter fun i => A.patient i = x).card D) s h R =
      A.signedSum (fun _ => D) s h R := by
  have trim (V : NoteTable ι P B Unit) (f : ι → Prop) [DecidablePred f] :
      V.cappedSum (fun x => min (S.filter fun i => V.patient i = x).card D) s h (R.filter f) =
        V.cappedSum (fun _ => D) s h (R.filter f) := by
    rw [NoteTable.cappedSum, NoteTable.cappedSum,
      accepted_trim V ((Finset.filter_subset f R).trans hR)]
  exact congrArg₂ (· - ·) (trim A (fun i => 0 < A.weight i))
    (trim A.neg (fun i => A.weight i < 0))

theorem signed_cap (A : NoteTable ι P B Unit) (S : Finset ι) (p₀ : P) (D : ℕ) (h : Unit → ℕ)
    (hC : 0 ≤ C) (hw : ∀ i ∈ S, |A.weight i| ≤ C) :
    |A.signedSum (fun _ => D) (fun _ => D) h S -
      A.signedSum (fun _ => D) (fun _ => D) h (A.removePatient S p₀)| ≤
        (min (S.filter fun i => A.patient i = p₀).card D : ℕ) * C := by
  have hn : A.Nested S := fun _ _ _ _ _ => Subsingleton.elim _ _
  have hs := A.signedSum_patient hn hC hw
    (fun x => min (S.filter fun i => A.patient i = x).card D) (fun _ => D) h p₀
  rwa [trimSigned A (Finset.Subset.refl S), trimSigned A
    (show A.removePatient S p₀ ⊆ S from Finset.filter_subset _ _)] at hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def signs (b : Fin n → Bool) : Fin n → ℝ := fun i => if b i then 1 else -1

def radius (U : (Fin n → ℝ) →ₗ[ℝ] E) (C : ℝ) : ℝ :=
  C * Finset.univ.sup' Finset.univ_nonempty (fun b => ‖U (signs b)‖)

private lemma radiusNonneg (U : (Fin n → ℝ) →ₗ[ℝ] E) (hC : 0 ≤ C) : 0 ≤ radius U C :=
  mul_nonneg hC (Finset.le_sup'_of_le _ (Finset.mem_univ (fun _ => false)) (norm_nonneg _))

/-- A linear decoder on the box of coordinate differences. -/
theorem cube_bound (U : (Fin n → ℝ) →ₗ[ℝ] E) (hC : 0 ≤ C) (m : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ m * C) : ‖U x‖ ≤ radius U C * m := by
  let r := (m : ℝ) * C
  have hr : 0 ≤ r := by unfold r; positivity
  let V := Set.univ.pi fun _ : Fin n => ({-r, r} : Set ℝ)
  have hc : x ∈ convexHull ℝ V := by
    refine mem_convexHull_pi (fun i _ => ?_)
    rw [convexHull_pair, segment_eq_Icc (neg_le_self hr)]
    exact abs_le.mp (hx i)
  rw [← mem_closedBall_zero_iff]
  refine convexHull_min ?_ ((convex_closedBall (0 : E) (radius U C * m)).linear_preimage U) hc
  intro y hy
  let b : Fin n → Bool := fun i => decide (y i = r)
  have he : y = r • signs b := by
    funext i
    have hi : y i = -r ∨ y i = r := Set.mem_univ_pi.mp hy i
    by_cases h : y i = r
    · simp [b, signs, h]
    · simp only [Pi.smul_apply, smul_eq_mul, signs, b, decide_eq_true_eq, ite_eq_right h,
        mul_neg, mul_one]
      exact hi.resolve_right h
  rw [Set.mem_preimage, mem_closedBall_zero_iff, he, map_smul, norm_smul, Real.norm_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z => ‖U (signs z)‖)
    (Finset.mem_univ b)) hr).trans_eq (by unfold radius r; ring)

variable [Fintype ι]

def byPatient (pt : ι → P) (p₀ : P) : Finset ι :=
  Finset.univ.filter fun i => pt i = p₀

def decoded (pt : ι → P) (cl : ι → B) (D : ℕ) (U : (Fin n → ℝ) →ₗ[ℝ] E)
    (w : ι → Fin n → ℝ) (S : Finset ι) : E :=
  U fun j => (NoteTable.mk pt cl (fun _ => ()) (fun i => w i j)).signedSum
    (fun _ => D) (fun _ => D) (fun _ => Fintype.card ι) S

theorem decoded_bound (pt : ι → P) (cl : ι → B) (D : ℕ) (U : (Fin n → ℝ) →ₗ[ℝ] E)
    (hC : 0 ≤ C) {w : ι → Fin n → ℝ} (hw : ∀ i j, |w i j| ≤ C) (S : Finset ι) (p₀ : P) :
    ‖decoded pt cl D U w S - decoded pt cl D U w (S \ byPatient pt p₀)‖ ≤
      capE D (radius U C) (S ∩ byPatient pt p₀).card := by
  have eq : S ∩ byPatient pt p₀ = S.filter (fun i => pt i = p₀) := by
    ext i
    simp [byPatient]
  rw [eq, capE, decoded, decoded, ← map_sub]
  refine cube_bound U hC _ _ fun j => ?_
  let A := NoteTable.mk pt cl (fun _ => ()) (fun i => w i j)
  have rem : S \ byPatient pt p₀ = A.removePatient S p₀ := by
    ext i
    simp [byPatient, A, NoteTable.removePatient]
  rw [rem]
  exact signed_cap A S p₀ D (fun _ => Fintype.card ι) hC (fun i _ => hw i j)

def noteAgg (pt : ι → P) (cl : ι → B) (D : ℕ) (U : (Fin n → ℝ) →ₗ[ℝ] E)
    (w : ∀ t : ℕ, (Fin t → E) → ι → Fin n → ℝ) (t : ℕ) (h : Fin t → E) : Finset ι → E :=
  decoded pt cl D U (w t h)

def patientAgg (pt : ι → P) (cl : ι → B) (D : ℕ) (U : (Fin n → ℝ) →ₗ[ℝ] E)
    (w : ∀ t : ℕ, (Fin t → E) → ι → Fin n → ℝ) (t : ℕ) (h : Fin t → E) (S : Finset P) : E :=
  decoded pt cl D U (w t h) (Finset.univ.filter fun i => pt i ∈ S)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Both directions for the observed transcript of noisy decoded sums. -/
def Protects {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    {F : ∀ t : ℕ, (Fin t → E) → Finset V → E} (hF : ∀ t S, Measurable fun h => F t h S)
    (q : ℝ) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  SymIndist (Curve.approx ε δ)
    (aggSGD (fun _ => ENNReal.ofReal q) (fun _ => σ) F hF T)
    (aggSGD (fun _ => ENNReal.ofReal q) (fun _ => σ) (dropGroup F A)
      (fun t S => hF t (S \ A)) T)

private lemma runBound {V : Type*} [Fintype V] [DecidableEq V] {A : Finset V}
    (hK : A.card ≤ K) (hq : q ≤ 1) (hσ : σ ≠ 0)
    {F : ∀ t : ℕ, (Fin t → E) → Finset V → E} (hF : ∀ t S, Measurable fun h => F t h S)
    {s : ℕ → ℝ} (hs : Monotone s)
    (hb : ∀ t h S, ‖F t h S - F t h (S \ A)‖ ≤ s (S ∩ A).card) (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Protects A hF q σ T ε (profileCurve K (fun _ => ENNReal.ofReal q) (fun _ => s)
      (fun _ => σ) T ε) := by
  refine multigroup_one_direction (G := fun _ : Unit => {A}) (K := fun _ => K)
    (s := fun _ _ => s) ?_ (fun _ => ENNReal.ofReal_le_one.2 hq) (fun _ => hσ)
    hF (fun _ _ => hs) ?_ T () (Set.mem_singleton _) hε
  · rintro _ _ rfl
    exact hK
  · rintro _ _ rfl
    exact hb

private lemma capMono (D : ℕ) (ha : 0 ≤ a) : Monotone (capE D a) := by
  intro x y h
  unfold capE
  gcongr

variable {pt : ι → P} {cl : ι → B} {U : (Fin n → ℝ) →ₗ[ℝ] E}
  {w : ∀ t : ℕ, (Fin t → E) → ι → Fin n → ℝ} {ε : ℝ}

/-- Note sampling. The protected patient's notes number at most K. -/
theorem note_private (p₀ : P) (hK : (byPatient pt p₀).card ≤ K) (hC : 0 ≤ C)
    (hw : ∀ t h i j, |w t h i j| ≤ C)
    (hF : ∀ t S, Measurable fun h => noteAgg pt cl D U w t h S)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ≠ 0) (T : ℕ) (hε : 0 ≤ ε) :
    Protects (byPatient pt p₀) hF q σ T ε (δE K D (radius U C) q σ T ε) :=
  runBound hK hq.2 hσ hF (capMono D (radiusNonneg U hC))
    (fun t h S => decoded_bound pt cl D U hC (hw t h) S p₀) T hε

/-- Patient sampling. There is no limit on the number of notes of a patient. -/
theorem patient_private [Fintype P] (p₀ : P) (hC : 0 ≤ C)
    (hw : ∀ t h i j, |w t h i j| ≤ C)
    (hF : ∀ t S, Measurable fun h => patientAgg pt cl D U w t h S)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ≠ 0) (T : ℕ) (hε : 0 ≤ ε) :
    Protects {p₀} hF p σ T ε (δP D (radius U C) p σ T ε) := by
  have ha := radiusNonneg U hC
  refine runBound (show ({p₀} : Finset P).card ≤ 1 by simp) hp.2 hσ hF
    (capMono 1 (mul_nonneg ha (Nat.cast_nonneg D))) (fun t h S => ?_) T hε
  by_cases hs : p₀ ∈ S
  · let R := Finset.univ.filter fun i => pt i ∈ S
    have he : (Finset.univ.filter fun i => pt i ∈ S \ {p₀}) = R \ byPatient pt p₀ := by
      ext i
      simp [R, byPatient]
    rw [patientAgg, patientAgg, he, Finset.inter_singleton_of_mem hs, Finset.card_singleton]
    refine (decoded_bound pt cl D U hC (hw t h) R p₀).trans ?_
    simp only [capE, min_self, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) ha
  · simp [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hs,
      Finset.inter_singleton_of_notMem hs, capE]

end Graph

section OneStep

private def kept (D : ℕ) (j : Fin (K+1)) : Fin (D+1) := ⟨min j.val D, by omega⟩

private def keptWeight (K D : ℕ) (q : ℝ) (i : Fin (D+1)) :=
  ∑ j : Fin (K+1) with kept D j = i, binomWeight K q j

private lemma keptNonneg (K D : ℕ) (hq : 0 ≤ q) (hq' : q ≤ 1) (i : Fin (D+1)) :
    0 ≤ keptWeight K D q i :=
  Finset.sum_nonneg fun j _ => binomWeight_nonneg_of_mem hq hq' j

private lemma keptSum (K D : ℕ) (q : ℝ) : ∑ i, keptWeight K D q i = 1 := by
  simp only [keptWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [sum_binomWeight]

private lemma keptZero (K : ℕ) (hD : 0 < D) (q : ℝ) : keptWeight K D q 0 = (1-q)^K := by
  have e (j : Fin (K+1)) : kept D j = 0 ↔ j = 0 := by
    simp only [Fin.ext_iff, kept, Fin.val_zero]
    omega
  simp [keptWeight, Finset.sum_filter, e, binomWeight]

private lemma keptLast (K D : ℕ) (q : ℝ) : keptWeight K D q (Fin.last D) = capTail K D q := by
  have e (j : Fin (K+1)) : kept D j = Fin.last D ↔ D ≤ j.val := by
    simp only [Fin.ext_iff, kept, Fin.val_last]
    omega
  simp [keptWeight, capTail, e]

private lemma keptSelf (D : ℕ) (q : ℝ) : keptWeight D D q = binomWeight D q := by
  have e (j : Fin (D+1)) : kept D j = j := Fin.ext (min_eq_left (by omega))
  funext i
  simp [keptWeight, Finset.sum_filter, e]

private lemma patientMass (D : ℕ) (q : ℝ) (i : Fin (D+1)) :
    hospitalWeight D q 1 i = (if i = 0 then 1-q else 0) +
      (if i = Fin.last D then q else 0) := by
  by_cases h : i = Fin.last D
  · simp [h, hospitalWeight, binomWeight]
  · have h' : D - i.val ≠ 0 := by simp only [Fin.ext_iff, Fin.val_last] at h; omega
    simp [hospitalWeight, binomWeight, h, zero_pow h']

private def levels (D : ℕ) (a : ℝ) (σ : ℝ≥0) (i : Fin (D+1)) : ℝ := a * i.val / σ

private lemma oneFactor (P : Measure ℝ) (σ : ℝ≥0) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin 1 => P)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 (σ ^ 2)) =
        hockeyStick ε P (gaussianReal 0 (σ ^ 2)) := by
  have e (R : Measure ℝ) :
      (Measure.pi fun _ : Fin 1 => R).map (MeasurableEquiv.funUnique (Fin 1) ℝ) = R :=
    (measurePreserving_funUnique R (Fin 1)).map_eq
  rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.funUnique (Fin 1) ℝ), e, e]

private lemma noteStandard (K D : ℕ) (a : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hσ : σ ≠ 0)
    (ε : ℝ) : δE K D a q σ 1 ε =
      hockeyStick ε (mixGauss (keptWeight K D q) (levels D a σ)) (gaussianReal 0 1) := by
  have hn : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ
  let f := MeasurableEquiv.mulLeft₀ (σ : ℝ) hn
  have e : (mixGauss (keptWeight K D q) (levels D a σ)).map f =
      profileStep K (ENNReal.ofReal q) (capE D a) σ := by
    ext S hS
    rw [Measure.map_apply f.measurable hS, profileStep,
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      maskIntegral K hq hq' (fun j => gaussianReal (capE D a j) (σ ^ 2) S)]
    have mass (i : Fin (D+1)) : ENNReal.ofReal (keptWeight K D q i) =
        ∑ j : Fin (K+1) with kept D j = i, ENNReal.ofReal (binomWeight K q j) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ => binomWeight_nonneg_of_mem hq hq' j
    simp only [mixGauss, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, mass,
      Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Measure.map_apply f.measurable hS]
    unfold levels f
    rw [rescaleNormal]
    rfl
  have h0 := rescaleNormal hn 0
  rw [zero_div] at h0
  rw [δE, profileCurve, oneFactor, ← e, ← h0, hockeyStick_map_equiv]

private lemma patientStandard (D : ℕ) (a : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (hσ : σ ≠ 0)
    (ε : ℝ) : δP D a q σ 1 ε =
      hockeyStick ε (mixGauss (hospitalWeight D q 1) (levels D a σ)) (gaussianReal 0 1) := by
  rw [δP, profileCurve, oneFactor, patientStepEq hq hq', pairP, rescaleMix _ _ _ hσ, zero_div]
  have e (i : Fin (D+1)) : ENNReal.ofReal (hospitalWeight D q 1 i) =
      (if i = 0 then 1 - ENNReal.ofReal q else 0) +
      (if i = Fin.last D then ENNReal.ofReal q else 0) := by
    rw [patientMass, ENNReal.ofReal_add (by split <;> linarith) (by split <;> linarith)]
    split_ifs <;> simp [ENNReal.ofReal_sub _ hq]
  simp [mixGauss, mix, e, add_smul, ite_smul, Finset.sum_add_distrib, levels]

private lemma fewerTrials (hK : D ≤ K) (ha : 0 < a) (hq : q ≤ 1) (hσ : σ ≠ 0) :
    δE D D a q σ 1 0 ≤ δE K D a q σ 1 0 := by
  let r := ENNReal.ofReal q
  have hr : r ≤ 1 := ENNReal.ofReal_le_one.mpr hq
  have : Fact (r ≤ 1) := ⟨hr⟩
  let f := Fin.castLE hK
  let π := mix r (Measure.dirac false) (Measure.dirac true)
  have : IsProbabilityMeasure π := mix_isProbabilityMeasure r hr _ _
  have hmask : (bernoulliMask (Fin K) r).map (fun b i => b (f i)) = bernoulliMask (Fin D) r := by
    have hi := (iIndepFun_pi (μ := fun _ : Fin K => π) (X := fun _ x => x)
      fun _ => aemeasurable_id).precomp (Fin.castLE_injective hK)
    rw [iIndepFun_iff_map_fun_eq_pi_map fun _ => Measurable.of_discrete.aemeasurable] at hi
    change (Measure.pi fun _ : Fin K => π).map (fun b i => b (Fin.castLE hK i)) =
      Measure.pi fun _ : Fin D => π
    rw [hi]
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ : Fin K => π) (f i)).map_eq
  let count := fun b : Fin K → Bool => (sampledSet (fun i => b (f i))).card
  have law : profileStep D r (capE D a) σ = (bernoulliMask (Fin K) r).bind
      fun b => gaussianReal (capE D a (count b)) (σ ^ 2) := by
    ext S hS
    rw [profileStep, ← hmask, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
      lintegral_map .of_discrete .of_discrete, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  rw [δE, δE, profileCurve, profileCurve, oneFactor, oneFactor, law, profileStep]
  refine scalarOrder _ (fun b => by unfold capE; positivity) (fun b => capMono D ha.le ?_) hσ 0
  exact Finset.card_le_card_of_injOn f (fun i hi => by simpa [sampledSet] using hi)
    (Fin.castLE_injective hK).injOn

private lemma zeroStrict (hD : 2 ≤ D) (hK : D ≤ K) (ha : 0 < a)
    (hq : 0 < q) (hq' : q < 1) (hσ : σ ≠ 0) :
    δP D a q σ 1 0 < δE K D a q σ 1 0 := by
  refine lt_of_lt_of_le ?_ (fewerTrials hK ha hq'.le hσ)
  let τ : ℝ≥0 := ⟨(σ : ℝ) / a, by positivity⟩
  have ht : τ ≠ 0 := (show 0 < τ from NNReal.coe_pos.mp (by change 0 < (σ : ℝ) / a; positivity)).ne'
  obtain ⟨s, hs, _, _, hlow, _⟩ :=
    hospital_unique_crossing hD hq hq' (show (0 : ℝ) < 1 by norm_num) le_rfl ht
  have hx := hlow 0 (by rw [Real.exp_zero, mul_one]
                        exact pow_lt_one₀ (by linarith) (by linarith) (by omega)) hs
  have e : (fun i : Fin (D+1) => (i.val : ℝ) / τ) = levels D a σ := by
    funext i
    change (i.val : ℝ) / ((σ : ℝ) / a) = a * i.val / σ
    rw [div_div_eq_mul_div, mul_comm]
  rw [mul_one, (hockeyStick_hospitalOutput _ ht _).1, (hockeyStick_hospitalOutput _ ht _).1,
    e] at hx
  rw [patientStandard _ _ hq.le hq'.le hσ, noteStandard _ _ _ hq.le hq'.le hσ, keptSelf]
  exact hx

/-- At equal rates above the tail probability, the one-step curves cross once on [0,∞). -/
theorem one_crossing (hD : 2 ≤ D) (hK : D ≤ K) (ha : 0 < a) (hq : 0 < q)
    (hq' : q < 1) (hσ : σ ≠ 0) (hr : capTail K D q < q) :
    ∃ s > 0, δP D a q σ 1 s = δE K D a q σ 1 s ∧
      (∀ ε ≥ 0, ε < s → δP D a q σ 1 ε < δE K D a q σ 1 ε) ∧
      ∀ ε > s, δE K D a q σ 1 ε < δP D a q σ 1 ε := by
  have hn : (0 : ℝ) < σ := by positivity
  have h0 : (0 : Fin (D+1)) ≠ Fin.last D := by
    intro eq
    have : 0 = D := congrArg Fin.val eq
    omega
  have hw0 : keptWeight K D q 0 < hospitalWeight D q 1 0 := by
    rw [keptZero _ (by omega), patientMass, ite_eq_left rfl, ite_eq_right h0, add_zero]
    exact pow_lt_self_of_lt_one₀ (by linarith) (by linarith) (by omega)
  have hw1 : keptWeight K D q (Fin.last D) < hospitalWeight D q 1 (Fin.last D) := by
    rw [keptLast, patientMass, ite_eq_right (Ne.symm h0), ite_eq_left rfl, zero_add]
    exact hr
  let v := levels D a σ
  have hv0 : v 0 = 0 := by simp [v, levels]
  have hmono : StrictMono v := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Nat.cast_lt.mpr (show i.val < j.val from hij)) ha) hn
  have hv (i : Fin (D+1)) (hi : i ≠ 0) : 0 < v i :=
    hv0.symm.trans_lt (hmono (Fin.pos_of_ne_zero hi))
  have hv' (i) (hi : i ≠ Fin.last D) : v i < v (Fin.last D) :=
    hmono (lt_of_le_of_ne (Fin.le_last i) hi)
  have hy := hv _ (Ne.symm h0)
  have hx := div_pos ha hn
  have hw := keptNonneg K D hq.le hq'.le
  have sign (i) : 0 ≤ (hospitalWeight D q 1 i - keptWeight K D q i) *
      ((v i - a / σ) * (v i - v (Fin.last D))) := by
    by_cases hi : i = 0
    · subst i
      rw [hv0]
      exact mul_nonneg (sub_nonneg.mpr hw0.le)
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    by_cases hi' : i = Fin.last D
    · simp [hi']
    have hle : a / σ ≤ v i := by
      have hi1 : (1 : ℝ) ≤ i.val := Nat.one_le_cast.mpr (Fin.pos_of_ne_zero hi)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right ha.le hi1) hn.le
    have hz : hospitalWeight D q 1 i = 0 := by simp [patientMass, hi, hi']
    rw [hz]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw i))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr (hv' i hi').le))
  obtain ⟨s, _, eq, _, low, high⟩ := mixGauss_unique_crossing
    (hospitalWeight_nonneg hq.le hq'.le zero_le_one le_rfl) hw
    (sum_hospitalWeight D q 1) (keptSum K D q) hv0 hv hv' hw0 hw1 hx hy sign
  have tv := zeroStrict hD hK ha hq hq' hσ
  simp only [patientStandard D a hq.le hq'.le hσ, noteStandard K D a hq.le hq'.le hσ] at tv ⊢
  have hs : 0 < s := by
    rcases lt_trichotomy 0 s with h | h | h
    · exact h
    · subst s; exact (tv.ne eq).elim
    · exact (tv.asymm (high 0 h)).elim
  refine ⟨s, hs, eq, fun ε hε h => low _ ?_ h, high⟩
  rw [keptZero _ (by omega)]
  exact lt_of_lt_of_le (pow_lt_one₀ (by linarith) (by linarith) (by omega))
    (Real.one_le_exp_iff.mpr hε)

end OneStep

section Star

private def spokeTable (K : ℕ) (c : ℝ) : NoteTable (Fin K) Unit (Fin K) Unit :=
  ⟨fun _ => (), id, fun _ => (), fun _ => c⟩

private lemma spokeSum (hK : D ≤ K) (S : Finset (Fin K)) (c : ℝ) :
    (spokeTable K c).cappedSum (fun _ => D) (fun _ => D) (fun _ => K) S =
      (min S.card D : ℕ) * c := by
  let A := spokeTable K c
  let L := A.accepted (fun _ => D) (fun _ => D) (fun _ => K) S
  obtain ⟨hsub, hp, _, _, hr⟩ := A.accepted_eq_iff.mp
    (show A.accepted (fun _ => D) (fun _ => D) (fun _ => K) S = L from rfl)
  have leD : L.card ≤ D := by simpa [A, spokeTable] using hp ()
  have he : L.card = min S.card D := by
    refine le_antisymm (le_min (Finset.card_le_card hsub) leD) ?_
    by_cases h : S ⊆ L
    · exact (min_le_left _ _).trans (Finset.card_le_card h)
    obtain ⟨i, hi, hil⟩ := Finset.not_subset.mp h
    refine (min_le_right _ _).trans ?_
    rcases hr i hi hil with hh | hh | hh
    · exact hh.trans (Finset.card_filter_le _ _)
    · exact hh.trans (Finset.card_filter_le _ _)
    · exact hK.trans (hh.trans (Finset.card_filter_le _ _))
  change ∑ _ ∈ L, c = _
  rw [Finset.sum_const, nsmul_eq_mul, he]

private lemma spokeSigned (hK : D ≤ K) (S : Finset (Fin K)) (c : ℝ) :
    (spokeTable K c).signedSum (fun _ => D) (fun _ => D) (fun _ => K) S =
      (min S.card D : ℕ) * c := by
  rw [NoteTable.signedSum]
  change (spokeTable K c).cappedSum _ _ _ (S.filter fun _ => 0 < c) -
    (spokeTable K (-c)).cappedSum _ _ _ (S.filter fun _ => c < 0) = _
  rw [spokeSum hK, spokeSum hK]
  rcases lt_trichotomy c 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  {U : (Fin n → ℝ) →ₗ[ℝ] E} {C : ℝ}

private lemma starDecoded (hK : D ≤ K) (U : (Fin n → ℝ) →ₗ[ℝ] E) (x : Fin n → ℝ)
    (S : Finset (Fin K)) :
    decoded (fun _ => ()) id D U (fun _ => x) S = (min S.card D : ℕ) • U x := by
  rw [decoded, Fintype.card_fin, ← map_nsmul]
  congr 1
  funext j
  change (spokeTable K (x j)).signedSum _ _ _ S = (min S.card D : ℕ) • x j
  rw [spokeSigned hK, nsmul_eq_mul]

def starWeights (K : ℕ) (E : Type*) (x : Fin n → ℝ) :
    ∀ t : ℕ, (Fin t → E) → Fin K → Fin n → ℝ := fun _ _ _ => x

private lemma starAligned (hK : D ≤ K) (hC : 0 < C) (ha : 0 < radius U C) :
    ∃ (x : Fin n → ℝ) (e : E), (∀ j, |x j| ≤ C) ∧ ‖e‖ = 1 ∧
      noteAgg (fun _ => ()) id D U (starWeights K E x) =
        alignedAgg (fun _ => capE D (radius U C)) Finset.univ e ∧
      patientAgg (fun _ => ()) id D U (starWeights K E x) =
        alignedAgg (fun _ => capP D (radius U C)) {()} e := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b => ‖U (signs b)‖)
  let x := C • signs b
  have he : ‖U x‖ = radius U C := by
    rw [radius, hb, show x = C • signs b from rfl, map_smul, norm_smul, Real.norm_of_nonneg hC.le]
  let e := (radius U C)⁻¹ • U x
  have heq : U x = radius U C • e := (smul_inv_smul₀ ha.ne' _).symm
  have hS (S : Finset (Fin K)) :
      decoded (fun _ => ()) id D U (fun _ => x) S = capE D (radius U C) S.card • e := by
    rw [starDecoded hK, heq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm, capE]
  refine ⟨x, e, fun j => ?_, ?_, ?_, ?_⟩
  · simp only [x, Pi.smul_apply, smul_eq_mul, signs]
    split <;> simp [abs_of_pos hC]
  · unfold e
    rw [norm_smul, he, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  · funext t h S
    simp only [noteAgg, alignedAgg, Finset.inter_univ]
    exact hS S
  · funext t h S
    change decoded (fun _ : Fin K => ()) id D U (fun _ => x)
      (Finset.univ.filter fun _ => () ∈ S) = capP D (radius U C) (S ∩ {()}).card • e
    rw [hS]
    by_cases hs : () ∈ S
    · simp [hs, Finset.inter_singleton_of_mem hs, capP, capE, min_eq_right hK]
    · simp [hs, Finset.inter_singleton_of_notMem hs, capP, capE]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The same aggregation map gives the scalar pair's two divergences, for every rate,
noise scale, run length and real level. -/
def Reaches {V : Type*} [Fintype V] [DecidableEq V]
    (F : ∀ t : ℕ, (Fin t → E) → Finset V → E) (A : Finset V) (k : ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ hF : ∀ t S, Measurable fun h => F t h S,
    ∀ (q : ℝ≥0∞), q ≤ 1 → ∀ (σ : ℝ≥0), σ ≠ 0 → ∀ (T : ℕ) (ε : ℝ),
      let P := aggSGD (fun _ => q) (fun _ => σ) F hF T
      let Q := aggSGD (fun _ => q) (fun _ => σ) (dropGroup F A)
        (fun t S => hF t (S \ A)) T
      hockeyStick ε P Q = profileCurve k (fun _ => q) (fun _ => s) (fun _ => σ) T ε ∧
        hockeyStick ε Q P = hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
          (Measure.pi fun _ : Fin T => profileStep k q s σ)

private lemma reachedAligned {V : Type*} [Fintype V] [DecidableEq V] {e : E} (he : ‖e‖ = 1)
    {A : Finset V} (hk : A.card = K) {s : ℕ → ℝ} (hz : s 0 = 0) (hs : Monotone s) :
    Reaches (alignedAgg (fun _ => s) A e) A K s := by
  refine ⟨measurable_alignedAgg _ _ _, fun q hq σ hσ T ε => ?_⟩
  have h := multigroup_reached he hk (q := fun _ => q) (σ := fun _ => σ) (s := fun _ => s)
    (fun _ => hq) (fun _ => hσ) (fun _ => hz) (fun _ => hs) T
  exact ⟨h.2.1 ε, h.2.2 ε⟩

/-- One star attains both pairs. Positive radius permits a unit vector along the decoded shift. -/
theorem star_reached (hK : D ≤ K) (hC : 0 < C) (ha : 0 < radius U C) :
    ∃ x : Fin n → ℝ, (∀ j, |x j| ≤ C) ∧
      Reaches (noteAgg (fun _ => ()) id D U (starWeights K E x)) (byPatient (fun _ => ()) ())
        K (capE D (radius U C)) ∧
      Reaches (patientAgg (fun _ => ()) id D U (starWeights K E x)) {()}
        1 (capP D (radius U C)) := by
  obtain ⟨x, e, hx, he, hE, hP⟩ := starAligned hK hC ha
  refine ⟨x, hx, ?_⟩
  rw [hE, hP, show byPatient (fun _ : Fin K => ()) () = Finset.univ by simp [byPatient]]
  exact ⟨reachedAligned he (by simp) (by simp [capE]) (capMono D ha.le),
    reachedAligned he (by simp) (by simp [capP, capE])
      (capMono 1 (mul_nonneg ha.le (Nat.cast_nonneg D)))⟩

end Star

end

end DPLean.CappedSampler
