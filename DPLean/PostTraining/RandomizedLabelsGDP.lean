import DPLean.PostTraining.Coverage
import DPLean.Core.GDPTest
import DPLean.Core.GaussianTight
import DPLean.Literature.LabelProfile
import DPLean.OneDirection.ImpliedGDP
import DPLean.OneDirection.SampledStep
import DPLean.Paper.Result6Steps

/-!
# Randomized labels, then Gaussian-private training: exact curves for three units

## The setting

A data set is a pair: the input of a patient (the prompt) and a vector of binary labels at a
finite set of positions. The parameters `ε₀`, `μX`, `μL` are nonnegative. Each label goes **once**,
independently, through randomized response with parameter `ε₀`. Write `p = e^ε₀ / (1 + e^ε₀)`. Then
a training kernel `M` reads the patient input and the randomized labels (`trainOnRR`). The
observer sees the complete output of `M`. The observer does not see the randomized labels.

The kernel is arbitrary: many steps and adaptive steps are permitted. It has two hypotheses
(`GDPTraining`), uniform over all other inputs:

* a change of one randomized label gives `μL`-Gaussian DP;
* a permitted change of the patient input gives `μX`-Gaussian DP.

The three relations are as follows. *Annotator* (`annotatorAdj`): the patient input is fixed, and the
labels at any `k` or fewer positions change. The definition does not record an owner. It includes
a fixed group of an annotator with at most `k` labels (`hammingDist_le_of_group`). *Patient*
(`patientAdj`): the labels are fixed. *Joint* (`jointAdj`): both changes are permitted.

We ask for the exact `(s, δ)` curve of the full mechanism for three privacy units: an annotator
with at most `k` labels, a patient, and both together. "Exact" means the maximum over all kernels
that satisfy the two hypotheses. It is not the loss of one given training algorithm.

## The results

Let `P_i = C(k,i) p^i (1-p)^(k-i)` and `Q_i = C(k,i) (1-p)^i p^(k-i)` (`onesWeight`).

* `annotatorCurve_isGreatest`: for at most `k` changed labels the maximum is the hockey-stick
  divergence of `Σ_i P_i N(i μL, 1)` and `Σ_i Q_i N(i μL, 1)`.
* `patientCurve_isGreatest`: for a changed patient input the maximum is the Gaussian profile
  `deltaGauss s μX`. The noise on the labels does not help the patient in the worst case.
* `jointCurve_isGreatest`: for both changes the maximum is the divergence of
  `Σ_i P_i N(μX + i t, 1)` and `Σ_i Q_i N(i t, 1)`, with the label shift
  `t = min μL (2 ε₀ / μX)` (`jointShift`; `t = μL` for `μX = 0`). This holds for each `k`. The
  shift `t` does not depend on `s` or on `k`.

Each maximum is attained by a scalar Gaussian mechanism from the family `countMech`. The parameters
of the mechanism depend on the privacy unit: patient shift `0` and label shift `μL` for the
annotator; patient shift `μX` and no counted label for the patient; patient shift `μX` and label
shift `t` for both. There is no single mechanism here for all three units. Within one unit, one
mechanism and one neighbouring pair attain the curve for all levels `s ≥ 0` at the same time
(`annotator_attained`, `patient_attained`, `joint_attained`). The upper bounds hold for each
measurable output space (`annotator_dp`, `patient_dp`, `joint_dp`). The formal maxima
(`divergences`) are over kernels with real output and over ordered neighbouring pairs.

More facts:

* `shiftCurve_eq_thresholdSup`: the curves with the optimal shift are suprema over upper-threshold
  events. This is not a statement about each other shift.
* `shiftCurve_le_jointCurve`: no other label shift in `[-μL, μL]` gives more, and the curve is
  nondecreasing in `k`.
* `annotatorCurve_one`: the closed form for one label, `0 < μL` and `0 ≤ s < ε₀`.
  `annotatorCurve_eq_zero`: for `k` labels the annotator curve is zero for `s ≥ k ε₀`.
* `jointCurve_one`: the joint curve for one label, written out. `jointCurve_eq_of_le`: the joint
  curve without a supremum when `0 < μX` and `2 ε₀ ≤ μX μL`.
* `patientCurve_lt_jointCurve`: for positive `ε₀`, `μX`, `μL` and `k ≥ 1`, the joint curve is strictly
  larger than the patient curve at each `s ≥ 0`. For `k = 0` or `ε₀ = 0` or `μL = 0` the two
  curves are equal (not a theorem of this file).
* `three_units_ordered`: for `ε₀ = μX = μL = 1` and one label, annotator < patient < both, at
  each level `s ≥ 0`.

## What the curves mean for a clinical language model

Alignment data can have two owners. The patient supplies the prompt and the clinician supplies the
preference label. One training run gives them different guarantees. Under the hypotheses above, the
worst-case curve of the clinician uses the label noise and the training noise together. The
worst-case curve of the patient depends only on the patient-input parameter `μX`. If the protected
change includes both contributions, use the joint curve.

## The proof

Fix one event. Let `j ≤ k` be the number of labels that change. Take the average over the
randomized labels at the unchanged positions. If the event probabilities are strictly between
zero and one, they are `Φ` of a function that changes by at most `μL` when one label changes. The
probabilities zero and one have a separate argument. Take the changed labels in a random order.
The sum over all label vectors is the average, over the orders, of a sum along a growing chain
with `j + 1` points (`sum_finset_le_of_chains`). So it is sufficient to bound each chain. Let
`0 < μX`. For a chain `z_0, ..., z_j`, summand `i` has one peak, and the peaks have constant distance
`2 ε₀ / μX`. One affine chain lies between `z_i` and the peak for all `i`
(`exists_affine_between`), so it has at least the same gain. For `μX = 0` there is no finite peak,
and the proof uses the monotonicity of the summands. An affine chain is one threshold event of the
Gaussian mechanism. The referee report uses a coupling of uniform subsets instead of the average
over orders.

## Limits

* `μX` must cover the complete change that belongs to one patient. A bound for one example is not
  sufficient for a patient with many records.
* Each label is randomized one time. The training can read the same randomized label many times.
  New randomized response in each step is a different mechanism.
* The labels are binary, and the randomization is independent for each label.
* The curves are worst-case values. A model with more structure can have a smaller loss.
* Attainment for the annotator needs a nonempty set of patient inputs. Attainment for the patient
  and for both needs two different neighbouring patient inputs. Attainment for the annotator and
  for both needs at least `k` label positions.

## Earlier work

* Annotator curve: partly known. arXiv 2403.04867v3, Theorems 3.7 and 3.8, has a closely related
  construction with binomial mixtures of Gaussians, for subsampling and a Gaussian base
  mechanism. The weights and the hypotheses here are different. The group bound `k μ` is
  Theorem 2.14 of arXiv 1905.02383v3. The closed form for one label is an elementary
  calculation. It is closely related to Theorem 2 of arXiv 1807.01647v2.
* Patient curve: it follows easily from Gaussian DP (arXiv 1905.02383).
* Joint curve: in the examined sources we did not find the curve for randomized labels together
  with a patient input, with this explicit optimal shift.
* In this library, `PostTraining.full_of_label_input_gdp` adds the input parameter and the label
  parameter of a whole group, for a common grouping, without label noise.
  `PostTraining.rrLabels_exact` gives the exact pure parameter `k ε` of independent randomized
  response without training noise, if the largest group has `k` labels.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DPLean

namespace RandomizedLabels

/-! ### Part A. Two real-variable lemmas -/

/-- The function `u ↦ Φ (u + ρ) - e^c Φ u` has its peak at `u = -c/ρ - ρ/2`. -/
private theorem peak_deriv (ρ c u : ℝ) :
    HasDerivAt (fun u => Phi (u + ρ) - Real.exp c * Phi u)
      (phi u * (Real.exp (-ρ * u - ρ ^ 2 / 2) - Real.exp c)) u := by
  have h1 := ((hasDerivAt_Phi (u + ρ)).comp_add_const u ρ).sub
    ((hasDerivAt_Phi u).const_mul (Real.exp c))
  refine h1.congr_deriv ?_
  rw [phi_eq, phi_eq, mul_sub, mul_assoc, ← Real.exp_add,
    show -u ^ 2 / 2 + (-ρ * u - ρ ^ 2 / 2) = -(u + ρ) ^ 2 / 2 by ring]
  ring

private theorem peak_strictMono {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    StrictMonoOn (fun u => Phi (u + ρ) - Real.exp c * Phi u) (Iic (-c / ρ - ρ / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun u _ => (peak_deriv ρ c u).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Iic, mem_Iio] at hu
  rw [(peak_deriv ρ c u).deriv]
  refine mul_pos (phi_pos u) (sub_pos.2 (Real.exp_lt_exp.2 ?_))
  have h := mul_lt_mul_of_pos_left hu hρ
  have e : ρ * (-c / ρ - ρ / 2) = -c - ρ ^ 2 / 2 := by field_simp
  linarith

private theorem peak_strictAnti {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    StrictAntiOn (fun u => Phi (u + ρ) - Real.exp c * Phi u) (Ici (-c / ρ - ρ / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun u _ => (peak_deriv ρ c u).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Ici, mem_Ioi] at hu
  rw [(peak_deriv ρ c u).deriv]
  refine mul_neg_of_pos_of_neg (phi_pos u) (sub_neg.2 (Real.exp_lt_exp.2 ?_))
  have h := mul_lt_mul_of_pos_left hu hρ
  have e : ρ * (-c / ρ - ρ / 2) = -c - ρ ^ 2 / 2 := by field_simp
  linarith

/-- A move towards the peak does not decrease the function. -/
private theorem peak_towards {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {z v : ℝ}
    (hv : v ∈ uIcc z (-c / ρ - ρ / 2)) :
    Phi (z + ρ) - Real.exp c * Phi z ≤ Phi (v + ρ) - Real.exp c * Phi v := by
  rcases le_total z (-c / ρ - ρ / 2) with h | h
  · rw [uIcc_of_le h] at hv
    exact (peak_strictMono hρ c).monotoneOn (mem_Iic.2 h) (mem_Iic.2 hv.2) hv.1
  · rw [uIcc_of_ge h] at hv
    exact (peak_strictAnti hρ c).antitoneOn (mem_Ici.2 hv.1) (mem_Ici.2 h) hv.2

/-- **An affine chain between two chains.** The chain `z` has steps at most `L`. The chain `u`
has steps at least `L`. Then one affine chain `a + i L` lies between `z i` and `u i` for each
index `i ≤ k`. -/
private theorem exists_affine_between (k : ℕ) (L : ℝ) (z u : ℕ → ℝ)
    (hz : ∀ i < k, z (i + 1) ≤ z i + L) (hu : ∀ i < k, u i + L ≤ u (i + 1)) :
    ∃ a : ℝ, ∀ i ≤ k, a + i * L ∈ uIcc (z i) (u i) := by
  have hz' : ∀ j ≤ k, ∀ i ≤ j, z j - j * L ≤ z i - i * L := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl := Nat.le_zero.1 hi; exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · have h1 := ih (by omega) i (by omega)
        have h2 := hz j (by omega)
        push_cast; linarith
      · obtain rfl : i = j + 1 := by omega
        exact le_rfl
  have hu' : ∀ j ≤ k, ∀ i ≤ j, u i - i * L ≤ u j - j * L := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl := Nat.le_zero.1 hi; exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · have h1 := ih (by omega) i (by omega)
        have h2 := hu j (by omega)
        push_cast; linarith
      · obtain rfl : i = j + 1 := by omega
        exact le_rfl
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.range (k + 1)).sup' hne fun i => min (z i - i * L) (u i - i * L), ?_⟩
  intro j hj
  have hjm : j ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
  have h1 := Finset.le_sup' (fun i : ℕ => min (z i - i * L) (u i - i * L)) hjm
  have h2 : (Finset.range (k + 1)).sup' hne (fun i : ℕ => min (z i - i * L) (u i - i * L))
      ≤ max (z j - j * L) (u j - j * L) := by
    refine Finset.sup'_le _ _ fun i hi => ?_
    have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
    rcases le_total i j with h | h
    · exact (min_le_right _ _).trans ((hu' j hj i h).trans (le_max_right _ _))
    · exact (min_le_left _ _).trans ((hz' i hi' j h).trans (le_max_left _ _))
  rw [min_sub_sub_right] at h1
  rw [max_sub_sub_right] at h2
  exact ⟨by linarith, by linarith⟩

/-! ### Part B. The weights and the chain bound -/

/-- The probability of `i` ones among `k` randomized labels when all `k` true labels are `b`:
`C(k, i) p^i (1 - p)^(k - i)` for `b = true`, and `C(k, i) (1 - p)^i p^(k - i)` for `b = false`,
with `p = rrProb ε₀ = e^ε₀ / (1 + e^ε₀)`. -/
noncomputable def onesWeight (ε₀ : ℝ) (k : ℕ) (b : Bool) (i : ℕ) : ℝ :=
  (k.choose i : ℝ) * bif b then rrProb ε₀ ^ i * (1 - rrProb ε₀) ^ (k - i)
    else (1 - rrProb ε₀) ^ i * rrProb ε₀ ^ (k - i)

/-- The probability of one pattern with `i` ones: `onesWeight` without the binomial factor. -/
private noncomputable def patWeight (ε₀ : ℝ) (k : ℕ) (b : Bool) (i : ℕ) : ℝ :=
  bif b then rrProb ε₀ ^ i * (1 - rrProb ε₀) ^ (k - i)
    else (1 - rrProb ε₀) ^ i * rrProb ε₀ ^ (k - i)

private theorem onesWeight_eq (ε₀ : ℝ) (k : ℕ) (b : Bool) (i : ℕ) :
    onesWeight ε₀ k b i = (k.choose i : ℝ) * patWeight ε₀ k b i := rfl

theorem onesWeight_nonneg (ε₀ : ℝ) (k : ℕ) (b : Bool) (i : ℕ) : 0 ≤ onesWeight ε₀ k b i := by
  have h1 := rrProb_nonneg ε₀
  have h2 := one_sub_rrProb_nonneg ε₀
  cases b <;> simp only [onesWeight, Bool.cond_true, Bool.cond_false] <;> positivity

theorem sum_onesWeight (ε₀ : ℝ) (k : ℕ) (b : Bool) :
    ∑ i ∈ Finset.range (k + 1), onesWeight ε₀ k b i = 1 := by
  cases b
  · have h := add_pow (1 - rrProb ε₀) (rrProb ε₀) k
    rw [sub_add_cancel, one_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by simp only [onesWeight, Bool.cond_false]; ring
  · have h := add_pow (rrProb ε₀) (1 - rrProb ε₀) k
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by simp only [onesWeight, Bool.cond_true]; ring

/-- The likelihood ratio of the number of ones: `P_i = e^{(2 i - k) ε₀} Q_i`. -/
theorem onesWeight_ratio (ε₀ : ℝ) {k i : ℕ} (hi : i ≤ k) :
    onesWeight ε₀ k true i = Real.exp ((2 * i - k) * ε₀) * onesWeight ε₀ k false i := by
  simp only [onesWeight, Bool.cond_true, Bool.cond_false]
  rw [mul_comm ((1 - rrProb ε₀) ^ i), rrProb_pow_mul, rrProb_pow_mul, Nat.add_sub_cancel' hi,
    Nat.sub_add_cancel hi, Nat.cast_sub hi,
    show (i : ℝ) * ε₀ = (2 * i - k) * ε₀ + (k - i) * ε₀ by ring, Real.exp_add]
  ring

/-- The gain `P(A) - e^s Q(A)` of the upper-threshold event with offset `a`, for the pair of
mixtures with patient shift `ρ` and label shift `t`. -/
noncomputable def thresholdGain (ε₀ : ℝ) (k : ℕ) (ρ t s a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (onesWeight ε₀ k true i * Phi (a + ρ + i * t) -
    Real.exp s * (onesWeight ε₀ k false i * Phi (a + i * t)))

/-- **The optimal label shift** when the patient input and the labels change together:
`min μL (2 ε₀ / μX)`, and `μL` when `μX = 0`. It does not depend on `s` or on `k`. -/
noncomputable def jointShift (ε₀ μX μL : ℝ) : ℝ :=
  if μX = 0 then μL else min μL (2 * ε₀ / μX)

@[simp] theorem jointShift_zero (ε₀ μL : ℝ) : jointShift ε₀ 0 μL = μL := ite_eq_left rfl

/-- One summand, written with the function of Part A. -/
private theorem summand_eq (ε₀ s ρ v : ℝ) {k i : ℕ} (hi : i ≤ k) :
    onesWeight ε₀ k true i * Phi (v + ρ) - Real.exp s * (onesWeight ε₀ k false i * Phi v) =
      onesWeight ε₀ k true i *
        (Phi (v + ρ) - Real.exp (s - (2 * i - k) * ε₀) * Phi v) := by
  have h : Real.exp s = Real.exp (s - (2 * i - k) * ε₀) * Real.exp ((2 * i - k) * ε₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [onesWeight_ratio ε₀ hi, h]; ring

/-- The point where summand `i` has its peak. -/
private noncomputable def peakAt (ε₀ ρ s : ℝ) (k i : ℕ) : ℝ :=
  -(s - (2 * i - k) * ε₀) / ρ - ρ / 2

private theorem peakAt_eq (ε₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) (k i : ℕ) :
    peakAt ε₀ ρ s k i = peakAt ε₀ ρ s k 0 + i * (2 * ε₀ / ρ) := by
  unfold peakAt; field_simp; push_cast; ring

/-- **The optimisation over chains.** Each chain with steps at most `μL` has at most the gain
of one affine chain with step `jointShift ε₀ ρ μL`. -/
private theorem chain_le_affine {ε₀ ρ : ℝ} (hε : 0 ≤ ε₀) (hρ : 0 ≤ ρ) (μL s : ℝ) (k : ℕ)
    (z : ℕ → ℝ) (hz : ∀ i < k, z (i + 1) ≤ z i + μL) :
    ∃ a, ∑ i ∈ Finset.range (k + 1), (onesWeight ε₀ k true i * Phi (z i + ρ) -
      Real.exp s * (onesWeight ε₀ k false i * Phi (z i))) ≤
        thresholdGain ε₀ k ρ (jointShift ε₀ ρ μL) s a := by
  suffices h : ∃ a, ∀ i ≤ k,
      onesWeight ε₀ k true i * Phi (z i + ρ) - Real.exp s * (onesWeight ε₀ k false i * Phi (z i))
      ≤ onesWeight ε₀ k true i * Phi ((a + i * jointShift ε₀ ρ μL) + ρ) -
        Real.exp s * (onesWeight ε₀ k false i * Phi (a + i * jointShift ε₀ ρ μL)) by
    obtain ⟨a, ha⟩ := h
    refine ⟨a, Finset.sum_le_sum fun i hi => ?_⟩
    rw [show a + ρ + i * jointShift ε₀ ρ μL = a + i * jointShift ε₀ ρ μL + ρ by ring]
    exact ha i (by have := Finset.mem_range.1 hi; omega)
  rcases hρ.eq_or_lt with rfl | hρ
  · -- labels only: each summand is monotone or antitone
    rw [jointShift_zero]
    simp only [add_zero]
    let R : ℝ := ∑ i ∈ Finset.range (k + 1), |z i - i * μL|
    let u : ℕ → ℝ := fun i => i * μL + if s ≤ (2 * i - k) * ε₀ then R else -R
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hzR : ∀ i ≤ k, |z i - i * μL| ≤ R := fun i hi =>
      Finset.single_le_sum (f := fun i : ℕ => |z i - i * μL|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have hu : ∀ i < k, u i + μL ≤ u (i + 1) := by
      intro i _
      have hm : (2 * (i : ℝ) - k) * ε₀ ≤ (2 * ((i + 1 : ℕ) : ℝ) - k) * ε₀ := by
        push_cast; nlinarith
      simp only [u]
      split_ifs with h1 h2 h2
      · push_cast; linarith
      · exact absurd (h1.trans hm) h2
      · push_cast; linarith
      · push_cast; linarith
    obtain ⟨a, ha⟩ := exists_affine_between k μL z u hz hu
    refine ⟨a, fun i hi => ?_⟩
    have hai := ha i hi
    have hzi := abs_le.1 (hzR i hi)
    have hw := onesWeight_nonneg ε₀ k true i
    have e1 := summand_eq ε₀ s 0 (z i) hi
    have e2 := summand_eq ε₀ s 0 (a + i * μL) hi
    simp only [add_zero] at e1 e2
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hw
    simp only [u] at hai
    split_ifs at hai with h1
    · rw [uIcc_of_le (by linarith)] at hai
      have h3 := Phi_strictMono.monotone hai.1
      have h4 : Real.exp (s - (2 * i - k) * ε₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    · rw [uIcc_of_ge (by linarith)] at hai
      have h3 := Phi_strictMono.monotone hai.2
      have h4 : 1 ≤ Real.exp (s - (2 * i - k) * ε₀) := Real.one_le_exp (by linarith)
      nlinarith
  · have hj : jointShift ε₀ ρ μL = min μL (2 * ε₀ / ρ) := ite_eq_right hρ.ne'
    have hbet : ∃ a, ∀ i ≤ k,
        a + i * jointShift ε₀ ρ μL ∈ uIcc (z i) (peakAt ε₀ ρ s k i) := by
      rw [hj]
      rcases le_total μL (2 * ε₀ / ρ) with h | h
      · rw [min_eq_left h]
        refine exists_affine_between k μL z _ hz fun i _ => ?_
        rw [peakAt_eq ε₀ hρ s k i, peakAt_eq ε₀ hρ s k (i + 1)]
        push_cast; linarith
      · rw [min_eq_right h]
        exact ⟨peakAt ε₀ ρ s k 0, fun i _ => by rw [← peakAt_eq ε₀ hρ]; exact right_mem_uIcc⟩
    obtain ⟨a, ha⟩ := hbet
    refine ⟨a, fun i hi => ?_⟩
    rw [summand_eq ε₀ s ρ _ hi, summand_eq ε₀ s ρ _ hi]
    exact mul_le_mul_of_nonneg_left (peak_towards hρ _ (ha i hi)) (onesWeight_nonneg ε₀ k true i)

/-- A `gdp` step from a probability below one stays below one. -/
private theorem gdp_lt_one {μ : ℝ} {p : ℝ≥0∞} (hp : p < 1) : Curve.gdp μ p < 1 := by
  rcases eq_or_ne p 0 with rfl | h0
  · rw [Curve.gdp_apply_zero]; exact one_pos
  · obtain ⟨t, rfl⟩ := Curve.exists_stdNormalCDF_eq (pos_iff_ne_zero.2 h0) hp
    rw [Curve.gdp_stdNormalCDF]; exact Curve.stdNormalCDF_lt_one _

/-- **The chain bound for probabilities.** `z i` and `w i` are the probabilities of one event.
The endpoint values `0` and `1` are included. -/
private theorem chain_bound {ε₀ ρ μL s B : ℝ} (hε : 0 ≤ ε₀) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) {k : ℕ}
    (hB : 0 ≤ B) (hBa : ∀ a, thresholdGain ε₀ k ρ (jointShift ε₀ ρ μL) s a ≤ B)
    {z w : ℕ → ℝ≥0∞} (hz1 : ∀ i ≤ k, z i ≤ 1) (hw1 : ∀ i ≤ k, w i ≤ 1)
    (hup : ∀ i < k, z (i + 1) ≤ Curve.gdp μL (z i))
    (hdn : ∀ i < k, z i ≤ Curve.gdp μL (z (i + 1)))
    (hw : ∀ i ≤ k, w i ≤ Curve.gdp ρ (z i)) :
    ∑ i ∈ Finset.range (k + 1), (onesWeight ε₀ k true i * (w i).toReal -
      Real.exp s * (onesWeight ε₀ k false i * (z i).toReal)) ≤ B := by
  have hmem : ∀ i ∈ Finset.range (k + 1), i ≤ k := fun i hi => by
    have := Finset.mem_range.1 hi; omega
  rcases eq_or_ne (z 0) 0 with h0 | h0
  · have hall : ∀ i ≤ k, z i = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro hi
        have := hup i (by omega)
        rw [ih (by omega), Curve.gdp_apply_zero] at this
        exact le_antisymm this zero_le
    refine (Finset.sum_nonpos fun i hi => ?_).trans hB
    have h := hw i (hmem i hi)
    rw [hall i (hmem i hi), Curve.gdp_apply_zero] at h
    rw [hall i (hmem i hi), le_antisymm h zero_le]
    simp
  rcases eq_or_ne (z 0) 1 with h1 | h1
  · have hall : ∀ i ≤ k, z i = 1 := by
      intro i
      induction i with
      | zero => exact fun _ => h1
      | succ i ih =>
        intro hi
        by_contra hne
        have := gdp_lt_one (μ := μL) (lt_of_le_of_ne (hz1 _ hi) hne)
        have h2 := hdn i (by omega)
        rw [ih (by omega)] at h2
        exact absurd h2 (not_le.2 this)
    refine le_trans ?_ hB
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), (onesWeight ε₀ k true i -
          Real.exp s * onesWeight ε₀ k false i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h2 : (w i).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hw1 i (hmem i hi))
          rw [hall i (hmem i hi), ENNReal.toReal_one, mul_one]
          have := mul_le_mul_of_nonneg_left h2 (onesWeight_nonneg ε₀ k true i)
          linarith
      _ = 1 - Real.exp s := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_onesWeight, sum_onesWeight, mul_one]
      _ ≤ 0 := by linarith [Real.one_le_exp hs]
  · have hin : ∀ i ≤ k, 0 < z i ∧ z i < 1 := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨pos_iff_ne_zero.2 h0, lt_of_le_of_ne (hz1 0 (by omega)) h1⟩
      | succ i ih =>
        intro hi
        obtain ⟨h2, h3⟩ := ih (by omega)
        refine ⟨pos_iff_ne_zero.2 fun h => ?_, (hup i (by omega)).trans_lt (gdp_lt_one h3)⟩
        have := hdn i (by omega)
        rw [h, Curve.gdp_apply_zero] at this
        exact absurd this (not_le.2 h2)
    have hx : ∀ i, ∃ x : ℝ, i ≤ k → Curve.stdNormalCDF x = z i := by
      intro i
      by_cases hi : i ≤ k
      · obtain ⟨x, hx⟩ := Curve.exists_stdNormalCDF_eq (hin i hi).1 (hin i hi).2
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hx
    have hstep : ∀ i < k, x (i + 1) ≤ x i + μL := by
      intro i hi
      have := hup i hi
      rwa [← hx i hi.le, ← hx (i + 1) hi, Curve.gdp_stdNormalCDF,
        Curve.stdNormalCDF_le_iff] at this
    obtain ⟨a, ha⟩ := chain_le_affine hε hρ μL s k x hstep
    refine (Finset.sum_le_sum fun i hi => ?_).trans (ha.trans (hBa a))
    have hik := hmem i hi
    have h2 := hw i hik
    rw [← hx i hik, Curve.gdp_stdNormalCDF, ← ofReal_Phi] at h2
    have h3 : (w i).toReal ≤ Phi (x i + ρ) := ENNReal.toReal_le_of_le_ofReal (Phi_pos _).le h2
    have h4 : (z i).toReal = Phi (x i) := by
      rw [← hx i hik, ← ofReal_Phi, ENNReal.toReal_ofReal (Phi_pos _).le]
    rw [h4]
    have := mul_le_mul_of_nonneg_left h3 (onesWeight_nonneg ε₀ k true i)
    linarith

/-! ### Part C. An average over random orders of the labels -/

/-- **From chains to all sets.** `F i A` is a value for each set `A` with `i` elements. If the
binomial sum along each growing chain of sets is at most `B`, the sum over all sets is at most
`B`. The proof takes the average over all permutations of `κ`. -/
private theorem sum_finset_le_of_chains {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : ℕ → Finset κ → ℝ) (B : ℝ)
    (h : ∀ T : ℕ → Finset κ, (∀ i < Fintype.card κ, ∃ x, T (i + 1) = insert x (T i)) →
      ∑ i ∈ Finset.range (Fintype.card κ + 1),
        ((Fintype.card κ).choose i : ℝ) * F i (T i) ≤ B) :
    ∑ A : Finset κ, F A.card A ≤ B := by
  classical
  let e := Fintype.equivFin κ
  let T₀ : ℕ → Finset κ := fun i => Finset.univ.filter fun x => (e x).val < i
  have hT₀ : ∀ i ≤ Fintype.card κ, (T₀ i).card = i := by
    intro i hi
    have h1 : T₀ i = (Finset.univ.filter fun j : Fin (Fintype.card κ) => j.val < i).map
        e.symm.toEmbedding := by
      ext x; simp [T₀, Finset.mem_map_equiv]
    rw [h1, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hi]
  -- each permutation gives a chain
  have hσ : ∀ σ : Equiv.Perm κ, ∑ i ∈ Finset.range (Fintype.card κ + 1),
      ((Fintype.card κ).choose i : ℝ) * F i ((T₀ i).map σ.toEmbedding) ≤ B := by
    intro σ
    refine h (fun i => (T₀ i).map σ.toEmbedding) fun i hi => ⟨σ (e.symm ⟨i, hi⟩), ?_⟩
    have h1 : T₀ (i + 1) = insert (e.symm ⟨i, hi⟩) (T₀ i) := by
      ext x
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Equiv.eq_symm_apply, Fin.ext_iff]
      omega
    simp only [h1, Finset.map_insert, Equiv.coe_toEmbedding]
  -- the sum over the permutations depends on the size of the set only
  have horb : ∀ A : Finset κ, ∑ σ : Equiv.Perm κ, F A.card (A.map σ.toEmbedding) =
      ∑ σ : Equiv.Perm κ, F A.card ((T₀ A.card).map σ.toEmbedding) := by
    intro A
    have hc : (T₀ A.card).card = A.card := hT₀ _ (Finset.card_le_univ A)
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm κ, (T₀ A.card).map τ.toEmbedding = A := by
      obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := κ) (t := Finset.univ)
        (by simp) (s := T₀ A.card)
        (f := fun x => if hx : x ∈ T₀ A.card then
          ((Finset.equivOfCardEq hc) ⟨x, hx⟩ : κ) else x) (by simp) (by
          intro x hx y hy hxy
          have hx' : x ∈ T₀ A.card := hx
          have hy' : y ∈ T₀ A.card := hy
          simp only [hx', hy', dite_eq_left] at hxy
          simpa using (Finset.equivOfCardEq hc).injective (Subtype.ext hxy))
      refine ⟨g.trans (Equiv.subtypeUnivEquiv (by simp)), ?_⟩
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map, hc])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      have := hg x hx
      simp only [hx, dite_eq_left] at this
      simp only [Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply, this]
      exact Subtype.property _
    calc ∑ σ : Equiv.Perm κ, F A.card (A.map σ.toEmbedding)
        = ∑ σ : Equiv.Perm κ, F A.card (((T₀ A.card).map τ.toEmbedding).map σ.toEmbedding) := by
          rw [hτ]
      _ = _ := Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by
          rw [Finset.map_map]; rfl
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm κ) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hcard
  calc (Fintype.card (Equiv.Perm κ) : ℝ) * ∑ A : Finset κ, F A.card A
      = ∑ σ : Equiv.Perm κ, ∑ A : Finset κ, F A.card (A.map σ.toEmbedding) := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine (Fintype.sum_equiv σ.finsetCongr _ _ fun A => ?_).symm
        simp [Equiv.finsetCongr_apply]
    _ = ∑ A : Finset κ, ∑ σ : Equiv.Perm κ, F A.card ((T₀ A.card).map σ.toEmbedding) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun A _ => horb A
    _ = ∑ i ∈ Finset.range (Fintype.card κ + 1), (Fintype.card κ).choose i •
          ∑ σ : Equiv.Perm κ, F i ((T₀ i).map σ.toEmbedding) := by
        rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
          (fun i => ∑ σ : Equiv.Perm κ, F i ((T₀ i).map σ.toEmbedding)), Finset.card_univ]
    _ = ∑ σ : Equiv.Perm κ, ∑ i ∈ Finset.range (Fintype.card κ + 1),
          ((Fintype.card κ).choose i : ℝ) * F i ((T₀ i).map σ.toEmbedding) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul, Finset.mul_sum]
    _ ≤ ∑ _σ : Equiv.Perm κ, B := Finset.sum_le_sum fun σ _ => hσ σ
    _ = (Fintype.card (Equiv.Perm κ) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Part D. The weights of label randomized response -/

section Labels

variable {ι : Type*} [Fintype ι]

/-- The probability of the outcome `z` for the true labels `y`. -/
private noncomputable def labelWeight (ε₀ : ℝ) (y z : ι → Bool) : ℝ :=
  ∏ i, if z i = y i then rrProb ε₀ else 1 - rrProb ε₀

private theorem rr_factor_nonneg (ε₀ : ℝ) (c : Prop) [Decidable c] :
    0 ≤ if c then rrProb ε₀ else 1 - rrProb ε₀ := by
  split_ifs
  · exact rrProb_nonneg ε₀
  · exact one_sub_rrProb_nonneg ε₀

private theorem labelWeight_nonneg (ε₀ : ℝ) (y z : ι → Bool) : 0 ≤ labelWeight ε₀ y z :=
  Finset.prod_nonneg fun _ _ => rr_factor_nonneg ε₀ _

private theorem rrLabels_singleton_real (ε₀ : ℝ) (y z : ι → Bool) :
    PostTraining.rrLabels ε₀ y {z} = ENNReal.ofReal (labelWeight ε₀ y z) := by
  rw [PostTraining.rrLabels_singleton, labelWeight,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => rr_factor_nonneg ε₀ _]
  exact Finset.prod_congr rfl fun i _ => rr_singleton_real ε₀ _ _

private theorem sum_labelWeight [DecidableEq ι] (ε₀ : ℝ) (y : ι → Bool) : ∑ z, labelWeight ε₀ y z
  = 1 := by
  classical
  have h : ∑ z, PostTraining.rrLabels ε₀ y {z} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  simp only [rrLabels_singleton_real] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => labelWeight_nonneg ε₀ y z,
    ENNReal.ofReal_eq_one] at h
  exact h

variable (p : ι → Prop) [DecidablePred p]

/-- The label vector that agrees with `o` on the set `A`, has the opposite value on the other
labels with property `p`, and has the value `c` on the labels without property `p`. -/
private noncomputable def glue (o : ι → Bool) (c : {i // ¬ p i} → Bool) (A : Finset {i // p i}) :
  ι → Bool :=
  open Classical in fun i => if h : p i then (if (⟨i, h⟩ : {i // p i}) ∈ A then o i else !o i)
    else c ⟨i, h⟩

omit [Fintype ι] in
private theorem glue_pos (o : ι → Bool) (c : {i // ¬ p i} → Bool) (A : Finset {i // p i})
    (i : {i // p i}) [Decidable (i ∈ A)] :
    glue p o c A i = if i ∈ A then o i else !o i := by
  unfold glue
  rw [dite_eq_left i.2]
  congr

omit [Fintype ι] in
private theorem glue_neg (o : ι → Bool) (c : {i // ¬ p i} → Bool) (A : Finset {i // p i})
    (i : {i // ¬ p i}) : glue p o c A i = c i := by
  unfold glue
  rw [dite_eq_right i.2]

/-- The sum over all label vectors, split into the labels with and without property `p`. -/
private theorem sum_split [DecidableEq ι] (ε₀ : ℝ) (y o : ι → Bool) (b : Bool)
    (hb : ∀ i, p i → y i = bif b then o i else !o i) (hc : ∀ i, ¬ p i → y i = o i)
    (f : (ι → Bool) → ℝ) :
    ∑ z, labelWeight ε₀ y z * f z =
      ∑ c : {i // ¬ p i} → Bool, labelWeight ε₀ (fun i : {i // ¬ p i} => o i) c *
        ∑ A : Finset {i // p i},
          patWeight ε₀ (Fintype.card {i // p i}) b A.card * f (glue p o c A) := by
  classical
  let E : (({i // ¬ p i} → Bool) × Finset {i // p i}) ≃ (ι → Bool) :=
    { toFun := fun q => glue p o q.1 q.2
      invFun := fun z => (fun i => z i, Finset.univ.filter fun i : {i // p i} => z i = o i)
      left_inv := by
        rintro ⟨c, A⟩
        refine Prod.ext (funext fun i => glue_neg p o c A i) ?_
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, glue_pos]
        by_cases hi : i ∈ A <;> simp [hi]
      right_inv := by
        intro z
        funext i
        by_cases hi : p i
        · refine (glue_pos p o _ _ ⟨i, hi⟩).trans ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact h.symm
          · revert h; cases z i <;> cases o i <;> simp
        · exact glue_neg p o _ _ ⟨i, hi⟩ }
  have hW : ∀ c A, labelWeight ε₀ y (glue p o c A) =
      labelWeight ε₀ (fun i : {i // ¬ p i} => o i) c *
        patWeight ε₀ (Fintype.card {i // p i}) b A.card := by
    intro c A
    unfold labelWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype p, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [glue_neg, hc i i.2]
    · have h1 : ∀ i : {i // p i}, (if glue p o c A i = y i then rrProb ε₀ else 1 - rrProb ε₀) =
          if i ∈ A then (bif b then rrProb ε₀ else 1 - rrProb ε₀)
            else (bif b then 1 - rrProb ε₀ else rrProb ε₀) := by
        intro i
        rw [glue_pos, hb i i.2]
        by_cases hi : i ∈ A <;> cases b <;> simp [hi]
      rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const]
      have h2 : (Finset.univ.filter fun i => i ∈ A) = A := by ext; simp
      have h3 : (Finset.univ.filter fun i => i ∉ A).card =
          Fintype.card {i // p i} - A.card := by
        rw [← Finset.card_compl]; congr 1; ext; simp
      rw [h2, h3]
      cases b <;> rfl
  rw [← Fintype.sum_equiv E (fun q => labelWeight ε₀ y (E q) * f (E q)) _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  show labelWeight ε₀ y (glue p o c A) * f (glue p o c A) = _
  rw [hW]; ring

/-- One more element in `A` changes one label. -/
private theorem hammingDist_glue_insert (o : ι → Bool) (c : {i // ¬ p i} → Bool)
    [DecidableEq {i // p i}] (A : Finset {i // p i}) (x : {i // p i}) :
    hammingDist (glue p o c A) (glue p o c (insert x A)) ≤ 1 := by
  classical
  unfold hammingDist
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  have key : ∀ i ∈ Finset.univ.filter fun i => glue p o c A i ≠ glue p o c (insert x A) i,
      i = x := by
    intro i hi
    have hne := (Finset.mem_filter.1 hi).2
    by_contra hix
    apply hne
    by_cases h : p i
    · rw [show i = ((⟨i, h⟩ : {i // p i}) : ι) from rfl, glue_pos, glue_pos]
      have : (⟨i, h⟩ : {i // p i}) ≠ x := fun e => hix (congrArg Subtype.val e)
      simp only [Finset.mem_insert, this, false_or]
    · rw [glue_neg p o c A ⟨i, h⟩, glue_neg p o c _ ⟨i, h⟩]
  rw [key i hi, key j hj]

end Labels

/-- The binomial sum over all patterns of ones. -/
private theorem sum_patWeight {κ : Type*} [Fintype κ] (ε₀ : ℝ) (b : Bool) (h : ℕ → ℝ) :
    ∑ A : Finset κ, patWeight ε₀ (Fintype.card κ) b A.card * h A.card =
      ∑ i ∈ Finset.range (Fintype.card κ + 1), onesWeight ε₀ (Fintype.card κ) b i * h i := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun i => patWeight ε₀ (Fintype.card κ) b i * h i), Finset.card_univ]
  exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul, onesWeight_eq]; ring

/-- The number of ones on the labels with property `p`, all with the true value `b`, has the
weights `onesWeight`. The other labels have no effect. -/
private theorem sum_count' {ι : Type*} [Fintype ι] [DecidableEq ι] (ε₀ : ℝ) (p : ι → Prop)
    [DecidablePred p] (b : Bool) (y : ι → Bool) (hy : ∀ i, p i → y i = b) (h : ℕ → ℝ) :
    ∑ z, labelWeight ε₀ y z * h (Finset.univ.filter fun i => p i ∧ z i = true).card =
      ∑ i ∈ Finset.range (Fintype.card {i // p i} + 1),
        onesWeight ε₀ (Fintype.card {i // p i}) b i * h i := by
  rw [sum_split p ε₀ y (fun i => if p i then true else y i) b
    (fun i hi => by rw [hy i hi]; cases b <;> simp [hi]) (fun i hi => by simp [hi])]
  have h1 : ∀ (c : {i // ¬ p i} → Bool) (A : Finset {i // p i}),
      (Finset.univ.filter fun i => p i ∧ glue p (fun i => if p i then true else y i) c A i
        = true).card = A.card := by
    intro c A
    rw [← Finset.card_map (Function.Embedding.subtype p) (s := A)]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨hi, h2⟩
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      by_contra hA
      have h3 := (glue_pos p (fun i => if p i then true else y i) c A ⟨i, hi⟩).symm.trans h2
      simp [hA, hi] at h3
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j.2, ?_⟩
      rw [glue_pos]
      simp [hj, j.2]
  simp only [h1]
  rw [← Finset.sum_mul, sum_labelWeight, one_mul, sum_patWeight]

private theorem sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (ε₀ : ℝ) (D : Finset ι)
    (b : Bool) (y : ι → Bool) (hy : ∀ i ∈ D, y i = b) (h : ℕ → ℝ) :
    ∑ z, labelWeight ε₀ y z * h (D.filter fun i => z i = true).card =
      ∑ i ∈ Finset.range (D.card + 1), onesWeight ε₀ D.card b i * h i := by
  have h1 := sum_count' ε₀ (fun i => decide (i ∈ D) = true) b y
    (fun i hi => hy i (of_decide_eq_true hi)) h
  have h2 : Fintype.card {i // decide (i ∈ D) = true} = D.card := by
    rw [Fintype.card_subtype]; congr 1; ext; simp
  rw [h2] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 3
  ext; simp

/-! ### Part E. Training on the randomized labels -/

section Train

variable {X ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- **The full mechanism.** A data set is a pair (patient input, true labels). Each label goes
once through randomized response with parameter `ε₀`. Then the training kernel `M` reads the
patient input and the randomized labels. The output is the output of `M` only. -/
noncomputable def trainOnRR (ε₀ : ℝ) (M : X → (ι → Bool) → Measure Ω) (d : X × (ι → Bool)) :
    Measure Ω :=
  (PostTraining.rrLabels ε₀ d.2).bind (M d.1)

/-- **The hypotheses on the training kernel.** It is `μL`-GDP for a change of one randomized
label (from each patient input), and `μX`-GDP for a change of the patient input (from each
vector of randomized labels). `AdjX` is the relation between the two patient inputs. It covers
the complete change that belongs to one patient. -/
structure GDPTraining (AdjX : X → X → Prop) (μX μL : ℝ) (M : X → (ι → Bool) → Measure Ω) :
    Prop where
  prob : ∀ x z, IsProbabilityMeasure (M x z)
  label : ∀ x z z', hammingDist z z' ≤ 1 → Indist (Curve.gdp μL) (M x z) (M x z')
  patient : ∀ x x', AdjX x x' → ∀ z, Indist (Curve.gdp μX) (M x z) (M x' z)

/-- The patient input is equal and the label vectors differ at `k` or fewer positions. The positions
are arbitrary. A change of all labels of an annotator with at most `k` labels is included
(`hammingDist_le_of_group`). -/
def annotatorAdj (k : ℕ) (d d' : X × (ι → Bool)) : Prop :=
  d.1 = d'.1 ∧ hammingDist d.2 d'.2 ≤ k

/-- Two data sets differ in the input of one patient. -/
def patientAdj (AdjX : X → X → Prop) (d d' : X × (ι → Bool)) : Prop :=
  AdjX d.1 d'.1 ∧ d.2 = d'.2

/-- Two data sets differ in the input of one patient and in at most `k` labels. -/
def jointAdj (AdjX : X → X → Prop) (k : ℕ) (d d' : X × (ι → Bool)) : Prop :=
  AdjX d.1 d'.1 ∧ hammingDist d.2 d'.2 ≤ k

/-- The link with the groupings of the library: if group `u` has at most `k` labels, two label
vectors that differ in this group only have Hamming distance at most `k`. -/
theorem hammingDist_le_of_group {U : Type*} (G : Grouping ι U) {u : U} {k : ℕ}
    (hk : PostTraining.groupSize G u ≤ k) {y y' : ι → Bool}
    (h : ∀ i, ¬ G.mem i u → y i = y' i) : hammingDist y y' ≤ k := by
  classical
  refine le_trans ?_ hk
  unfold hammingDist PostTraining.groupSize
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hm
  exact hi (h i hm)

private theorem trainOnRR_apply [DecidableEq ι] (ε₀ : ℝ) {M : X → (ι → Bool) → Measure Ω}
    (hM : ∀ x z, IsProbabilityMeasure (M x z)) (d : X × (ι → Bool)) {S : Set Ω}
    (hS : MeasurableSet S) :
    trainOnRR ε₀ M d S = ENNReal.ofReal (∑ z, labelWeight ε₀ d.2 z * (M d.1 z).real S) := by
  classical
  unfold trainOnRR
  rw [Measure.bind_apply hS (Measurable.of_discrete).aemeasurable, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (labelWeight_nonneg ε₀ _ z) measureReal_nonneg]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [rrLabels_singleton_real, ENNReal.ofReal_mul (labelWeight_nonneg ε₀ _ z), mul_comm,
    ofReal_measureReal]

private theorem sum_real_nonneg [DecidableEq ι] (ε₀ : ℝ) (M : X → (ι → Bool) → Measure Ω)
    (d : X × (ι → Bool)) (S : Set Ω) :
    0 ≤ ∑ z, labelWeight ε₀ d.2 z * (M d.1 z).real S :=
  Finset.sum_nonneg fun z _ => mul_nonneg (labelWeight_nonneg ε₀ _ z) measureReal_nonneg

/-- The supremum of the gains of all upper-threshold events. -/
noncomputable def thresholdSup (ε₀ : ℝ) (k : ℕ) (ρ t s : ℝ) : ℝ≥0∞ :=
  ⨆ a : ℝ, ENNReal.ofReal (thresholdGain ε₀ k ρ t s a)

private theorem thresholdGain_le_one (ε₀ : ℝ) (k : ℕ) (ρ t s a : ℝ) :
    thresholdGain ε₀ k ρ t s a ≤ 1 := by
  rw [← sum_onesWeight ε₀ k true]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := mul_le_mul_of_nonneg_left (Phi_lt_one (a + ρ + i * t)).le
    (onesWeight_nonneg ε₀ k true i)
  have h2 := mul_nonneg (Real.exp_pos s).le
    (mul_nonneg (onesWeight_nonneg ε₀ k false i) (Phi_pos (a + i * t)).le)
  linarith

private theorem thresholdSup_ne_top (ε₀ : ℝ) (k : ℕ) (ρ t s : ℝ) :
    thresholdSup ε₀ k ρ t s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| iSup_le fun a => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (thresholdGain_le_one ε₀ k ρ t s a)

/-- **The upper bound for all three units.** The labels `y`, `y'` are arbitrary. The number of
changed labels is their Hamming distance. For the annotator take `x = x'` and `ρ = 0`. -/
theorem hockeyStick_trainOnRR_le {ε₀ ρ μL s : ℝ} (hε : 0 ≤ ε₀) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    {M : X → (ι → Bool) → Measure Ω} (hM : ∀ x z, IsProbabilityMeasure (M x z))
    (hL : ∀ x z z', hammingDist z z' ≤ 1 → Indist (Curve.gdp μL) (M x z) (M x z'))
    {x x' : X} (hx : ∀ z, Indist (Curve.gdp ρ) (M x' z) (M x z)) (y y' : ι → Bool) :
    hockeyStick s (trainOnRR ε₀ M (x, y)) (trainOnRR ε₀ M (x', y')) ≤
      thresholdSup ε₀ (hammingDist y y') ρ (jointShift ε₀ ρ μL) s := by
  classical
  set K := thresholdSup ε₀ (hammingDist y y') ρ (jointShift ε₀ ρ μL) s with hK
  have hKt : K ≠ ⊤ := thresholdSup_ne_top _ _ _ _ _
  have hBa : ∀ a, thresholdGain ε₀ (hammingDist y y') ρ (jointShift ε₀ ρ μL) s a ≤ K.toReal :=
    fun a => (ENNReal.ofReal_le_iff_le_toReal hKt).1 (le_iSup (fun a => ENNReal.ofReal
      (thresholdGain ε₀ (hammingDist y y') ρ (jointShift ε₀ ρ μL) s a)) a)
  have hcard : Fintype.card {i // y i ≠ y' i} = hammingDist y y' := Fintype.card_subtype _
  refine iSup₂_le fun S hS => ?_
  rw [trainOnRR_apply ε₀ hM _ hS, trainOnRR_apply ε₀ hM _ hS,
    ← ENNReal.ofReal_mul (Real.exp_pos s).le, ← ENNReal.ofReal_sub _
      (mul_nonneg (Real.exp_pos s).le (sum_real_nonneg ε₀ M (x', y') S))]
  refine (ENNReal.ofReal_le_iff_le_toReal hKt).2 ?_
  dsimp only
  rw [sum_split (fun i => y i ≠ y' i) ε₀ y y true (fun _ _ => rfl) (fun _ _ => rfl),
    sum_split (fun i => y i ≠ y' i) ε₀ y' y false
      (fun i hi => by revert hi; cases y i <;> cases y' i <;> simp)
      (fun i hi => (not_not.1 hi).symm),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ c : {i // ¬ y i ≠ y' i} → Bool, 
          labelWeight ε₀ (fun i : {i // ¬ y i ≠ y' i} => y i) c * K.toReal := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [mul_left_comm, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (labelWeight_nonneg ε₀ _ c)
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine sum_finset_le_of_chains (fun i A =>
          patWeight ε₀ (Fintype.card {i // y i ≠ y' i}) true i *
              (M x (glue (fun i => y i ≠ y' i) y c A)).real S -
            Real.exp s * (patWeight ε₀ (Fintype.card {i // y i ≠ y' i}) false i *
              (M x' (glue (fun i => y i ≠ y' i) y c A)).real S)) _ fun T hT => ?_
        rw [hcard] at hT ⊢
        have hd : ∀ i < hammingDist y y', hammingDist (glue (fun i => y i ≠ y' i) y c (T i))
            (glue (fun i => y i ≠ y' i) y c (T (i + 1))) ≤ 1 := by
          intro i hi
          obtain ⟨j, hj⟩ := hT i hi
          rw [hj]
          exact hammingDist_glue_insert _ y c (T i) j
        refine le_trans (le_of_eq ?_) (chain_bound (μL := μL) hε hρ hs ENNReal.toReal_nonneg hBa
          (z := fun i => M x' (glue (fun i => y i ≠ y' i) y c (T i)) S)
          (w := fun i => M x (glue (fun i => y i ≠ y' i) y c (T i)) S)
          (fun i _ => have := hM; prob_le_one) (fun i _ => have := hM; prob_le_one)
          (fun i hi => hL x' _ _ (hd i hi) hS)
          (fun i hi => hL x' _ _ (by rw [hammingDist_comm]; exact hd i hi) hS)
          (fun i _ => hx _ hS))
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [onesWeight_eq, onesWeight_eq]
        simp only [measureReal_def]
        ring
    _ = K.toReal := by rw [← Finset.sum_mul, sum_labelWeight, one_mul]

end Train

/-! ### Part F. The three pairs and the three curves -/

/-- The mixture `Σ_i w_i N(m + i t, 1)`. The weight `w_i = onesWeight ε₀ k b i` is the
probability of `i` ones among `k` randomized labels with true value `b`. -/
noncomputable def onesMixture (ε₀ : ℝ) (k : ℕ) (b : Bool) (m t : ℝ) : Measure ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    ENNReal.ofReal (onesWeight ε₀ k b i) • gaussianReal (m + i * t) 1

private theorem onesMixture_apply (ε₀ : ℝ) (k : ℕ) (b : Bool) (m t : ℝ) (S : Set ℝ) :
    onesMixture ε₀ k b m t S = ENNReal.ofReal (∑ i ∈ Finset.range (k + 1),
      onesWeight ε₀ k b i * (gaussianReal (m + i * t) 1).real S) := by
  rw [onesMixture, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (onesWeight_nonneg ε₀ k b i) measureReal_nonneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (onesWeight_nonneg ε₀ k b i),
    ofReal_measureReal]

instance onesMixture_isProbabilityMeasure (ε₀ : ℝ) (k : ℕ) (b : Bool) (m t : ℝ) :
    IsProbabilityMeasure (onesMixture ε₀ k b m t) := by
  constructor
  rw [onesMixture_apply]
  simp [sum_onesWeight]

/-- The hockey-stick curve of the pair with patient shift `ρ` and label shift `t`:
`Σ_i P_i N(ρ + i t, 1)` against `Σ_i Q_i N(i t, 1)`. -/
noncomputable def shiftCurve (ε₀ : ℝ) (k : ℕ) (ρ t s : ℝ) : ℝ≥0∞ :=
  hockeyStick s (onesMixture ε₀ k true ρ t) (onesMixture ε₀ k false 0 t)

/-- **The annotator curve**: `k` labels change, the patient input does not change. -/
noncomputable def annotatorCurve (ε₀ μL : ℝ) (k : ℕ) (s : ℝ) : ℝ≥0∞ := shiftCurve ε₀ k 0 μL s

/-- **The patient curve**: `N(μX, 1)` against `N(0, 1)`. -/
noncomputable def patientCurve (μX s : ℝ) : ℝ≥0∞ :=
  hockeyStick s (gaussianReal μX 1) (gaussianReal 0 1)

/-- **The joint curve**: the patient input and `k` labels change. The label shift is
`jointShift ε₀ μX μL`. -/
noncomputable def jointCurve (ε₀ μX μL : ℝ) (k : ℕ) (s : ℝ) : ℝ≥0∞ :=
  shiftCurve ε₀ k μX (jointShift ε₀ μX μL) s

/-- Each threshold event gives a lower bound, for each label shift `t`. -/
theorem thresholdSup_le_shiftCurve (ε₀ : ℝ) (k : ℕ) (ρ t s : ℝ) :
    thresholdSup ε₀ k ρ t s ≤ shiftCurve ε₀ k ρ t s := by
  refine iSup_le fun a => ?_
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (S : Set ℝ) (_ : MeasurableSet S) =>
    onesMixture ε₀ k true ρ t S - ENNReal.ofReal (Real.exp s) * onesMixture ε₀ k false 0 t S)
    (Ioi (-a)) measurableSet_Ioi)
  rw [onesMixture_apply, onesMixture_apply, ← ENNReal.ofReal_mul (Real.exp_pos s).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos s).le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (onesWeight_nonneg ε₀ k false i) measureReal_nonneg)),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gaussianReal_real_Ioi, gaussianReal_real_Ioi,
    show ρ + i * t - -a = a + ρ + i * t by ring, show 0 + i * t - -a = a + i * t by ring]

/-! ### Part G. The Gaussian mechanism that attains the curves -/

section Attain

variable {X ι : Type*} [Fintype ι]

open Classical in
/-- **The family of attaining mechanisms** (the parameters `μX`, `t`, `D` depend on the unit): standard Gaussian noise on
`μX · 1[x = x₁] + t · (number of randomized ones in D)`. -/
noncomputable def countMech (μX t : ℝ) (x₁ : X) (D : Finset ι) (x : X) (z : ι → Bool) :
    Measure ℝ :=
  gaussianReal ((if x = x₁ then μX else 0) + (D.filter fun i => z i = true).card * t) 1

private theorem count_le (D : Finset ι) (z z' : ι → Bool) :
    (D.filter fun i => z i = true).card ≤
      (D.filter fun i => z' i = true).card + hammingDist z z' := by
  classical
  unfold hammingDist
  refine le_trans (Finset.card_le_card fun i hi => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
  by_cases h : z i = z' i
  · exact Or.inl ⟨hi.1, h ▸ hi.2⟩
  · exact Or.inr h

/-- The attaining mechanism satisfies both GDP hypotheses if `0 ≤ μX` and `|t| ≤ μL`. -/
theorem countMech_gdp (AdjX : X → X → Prop) {μX μL t : ℝ} (hX : 0 ≤ μX) (ht : |t| ≤ μL)
    (x₁ : X) (D : Finset ι) : GDPTraining AdjX μX μL (countMech μX t x₁ D) where
  prob x z := by unfold countMech; infer_instance
  label x z z' h := by
    unfold countMech
    rw [gaussianReal_gdp_iff one_ne_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
    have h1 : (((D.filter fun i => z i = true).card : ℕ) : ℝ) ≤
        (D.filter fun i => z' i = true).card + 1 := by
      exact_mod_cast (count_le D z z').trans (by omega)
    have h2 : (((D.filter fun i => z' i = true).card : ℕ) : ℝ) ≤
        (D.filter fun i => z i = true).card + 1 := by
      exact_mod_cast (count_le D z' z).trans (by rw [hammingDist_comm]; omega)
    have h3 : |(((D.filter fun i => z' i = true).card : ℕ) : ℝ) -
        (D.filter fun i => z i = true).card| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_left (abs_nonneg t) h3).trans ht
  patient x x' _ z := by
    unfold countMech
    rw [gaussianReal_gdp_iff one_ne_zero, NNReal.coe_one, Real.sqrt_one, div_one,
      add_sub_add_right_eq_sub]
    split_ifs <;> simp [abs_of_nonneg hX, hX]

/-- The output law of the attaining mechanism is a mixture of the pair. The labels outside `D`
have no effect. -/
theorem trainOnRR_countMech (ε₀ μX t : ℝ) (x₁ : X) (D : Finset ι) (b : Bool) (x : X)
    (y : ι → Bool) (hy : ∀ i ∈ D, y i = b) [Decidable (x = x₁)] :
    trainOnRR ε₀ (countMech μX t x₁ D) (x, y) =
      onesMixture ε₀ D.card b (if x = x₁ then μX else 0) t := by
  classical
  ext S hS
  rw [trainOnRR_apply ε₀ (fun x z => by unfold countMech; infer_instance) _ hS,
    onesMixture_apply,
    ← sum_count ε₀ D b y hy fun i =>
      (gaussianReal ((if x = x₁ then μX else 0) + i * t) 1).real S]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold countMech
  congr!

/-- **Attainment.** With `D` a set of `k` labels, all labels of `D` true against all labels
false, and the patient inputs `x₁` and `x₀`, the divergence is `shiftCurve`, for each `s`. -/
theorem countMech_attains (ε₀ μX t : ℝ) {x₁ x₀ : X} (hx : x₀ ≠ x₁) (D : Finset ι)
    {y y' : ι → Bool} (hy : ∀ i ∈ D, y i = true) (hy' : ∀ i ∈ D, y' i = false) (s : ℝ) :
    hockeyStick s (trainOnRR ε₀ (countMech μX t x₁ D) (x₁, y))
      (trainOnRR ε₀ (countMech μX t x₁ D) (x₀, y')) = shiftCurve ε₀ D.card μX t s := by
  classical
  rw [trainOnRR_countMech ε₀ μX t x₁ D true x₁ y hy,
    trainOnRR_countMech ε₀ μX t x₁ D false x₀ y' hy', ite_eq_left rfl, ite_eq_right hx]
  rfl

end Attain

/-- **Fewer labels or another label shift do not give more.** For `k ≤ k'` and `|t| ≤ μL`, the
curve of the pair with shift `t` is below the threshold supremum with the optimal shift. -/
theorem shiftCurve_le_thresholdSup {ε₀ ρ μL t s : ℝ} (hε : 0 ≤ ε₀) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ht : |t| ≤ μL) {k k' : ℕ} (hk : k ≤ k') :
    shiftCurve ε₀ k ρ t s ≤ thresholdSup ε₀ k' ρ (jointShift ε₀ ρ μL) s := by
  obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin k'))) (n := k) (by simpa using hk)
  have hG := countMech_gdp (X := Bool) (fun _ _ => True) hρ ht true D
  have h := hockeyStick_trainOnRR_le hε hρ hs hG.prob hG.label
    (x := true) (x' := false) (fun z => hG.patient _ _ trivial z)
    (fun _ : Fin k' => true) (fun _ => false)
  rw [countMech_attains ε₀ ρ t (by simp) D (fun _ _ => rfl) (fun _ _ => rfl), hD] at h
  have h2 : hammingDist (fun _ : Fin k' => true) (fun _ => false) = k' := by
    simp [hammingDist]
  rwa [h2] at h

private theorem abs_jointShift_le {ε₀ μX μL : ℝ} (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hL : 0 ≤ μL) :
    |jointShift ε₀ μX μL| ≤ μL := by
  unfold jointShift
  split_ifs
  · exact (abs_of_nonneg hL).le
  · rw [abs_of_nonneg (le_min hL (by positivity))]; exact min_le_left _ _

/-- **The curve with the optimal shift is a supremum over upper thresholds.** -/
theorem shiftCurve_eq_thresholdSup {ε₀ ρ μL s : ℝ} (hε : 0 ≤ ε₀) (hρ : 0 ≤ ρ) (hL : 0 ≤ μL)
    (hs : 0 ≤ s) (k : ℕ) :
    shiftCurve ε₀ k ρ (jointShift ε₀ ρ μL) s =
      thresholdSup ε₀ k ρ (jointShift ε₀ ρ μL) s :=
  le_antisymm (shiftCurve_le_thresholdSup hε hρ hs (abs_jointShift_le hε hρ hL) le_rfl)
    (thresholdSup_le_shiftCurve _ _ _ _ _)

/-- **`jointShift` is the optimal label shift**, for all `s ≥ 0` at the same time, and the joint
curve is nondecreasing in the number of labels. -/
theorem shiftCurve_le_jointCurve {ε₀ μX μL t s : ℝ} (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hs : 0 ≤ s)
    (ht : |t| ≤ μL) {k k' : ℕ} (hk : k ≤ k') :
    shiftCurve ε₀ k μX t s ≤ jointCurve ε₀ μX μL k' s :=
  (shiftCurve_le_thresholdSup hε hX hs ht hk).trans (thresholdSup_le_shiftCurve _ _ _ _ _)

/-- The annotator curve is nondecreasing in the number of labels. -/
theorem annotatorCurve_mono {ε₀ μL s : ℝ} (hε : 0 ≤ ε₀) (hL : 0 ≤ μL) (hs : 0 ≤ s) {k k' : ℕ}
    (hk : k ≤ k') : annotatorCurve ε₀ μL k s ≤ annotatorCurve ε₀ μL k' s := by
  have h := shiftCurve_le_jointCurve (μL := μL) (t := μL) hε le_rfl hs (abs_of_nonneg hL).le hk
  rwa [jointCurve, jointShift_zero] at h

/-! ### Part H. The three exact theorems -/

section Exact

variable {X ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {AdjX : X → X → Prop} {ε₀ μX μL s : ℝ}

/-- **Annotator, upper bound.** Each training kernel that satisfies the hypotheses gives an
annotator with at most `k` labels the guarantee `(s, annotatorCurve ε₀ μL k s)`. -/
theorem annotator_dp {M : X → (ι → Bool) → Measure Ω} (hM : GDPTraining AdjX μX μL M)
    (hε : 0 ≤ ε₀) (hL : 0 ≤ μL) (hs : 0 ≤ s) (k : ℕ) :
    DP (annotatorAdj k) (Curve.approx s (annotatorCurve ε₀ μL k s)) (trainOnRR ε₀ M) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hd⟩
  obtain rfl : x = x' := hx
  refine hockeyStick_le_iff.1 ?_
  have h := hockeyStick_trainOnRR_le hε le_rfl hs hM.prob hM.label (x := x) (x' := x)
    (fun z => by rw [Curve.gdp_zero]; exact Indist.refl _) y' y
  rw [jointShift_zero] at h
  refine h.trans ((thresholdSup_le_shiftCurve _ _ _ _ _).trans
    (annotatorCurve_mono hε hL hs ?_))
  rw [hammingDist_comm]; exact hd

/-- **Patient, upper bound.** The labels do not change. Only the patient hypothesis is
necessary, and the bound holds for each law of the randomized labels. -/
theorem patient_dp {M : X → (ι → Bool) → Measure Ω} (hM : GDPTraining AdjX μX μL M)
    (hX : 0 ≤ μX) (hs : 0 ≤ s) :
    DP (patientAdj AdjX) (Curve.approx s (deltaGauss s μX)) (trainOnRR ε₀ M) := by
  classical
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩
  obtain rfl : y = y' := hy
  have hx : AdjX x x' := hx
  have hz : ∀ z, Indist (Curve.approx s (deltaGauss s μX)) (M x z) (M x' z) := by
    intro z
    have := hM.prob
    rcases hX.eq_or_lt with h0 | h0
    · have h1 := hM.patient x x' hx z
      rw [← h0, Curve.gdp_zero] at h1
      exact h1.mono (Curve.approx_inflationary hs _)
    · exact Indist.approx_of_gdp h0 hs (hM.patient x x' hx z)
  refine hockeyStick_le_iff.1 ?_
  exact hockeyStick_bind_le _ Measurable.of_discrete Measurable.of_discrete fun z =>
    hockeyStick_le_iff.2 (hz z)

/-- **Both together, upper bound.** -/
theorem joint_dp {M : X → (ι → Bool) → Measure Ω} (hM : GDPTraining AdjX μX μL M)
    (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hL : 0 ≤ μL) (hs : 0 ≤ s) (k : ℕ) :
    DP (jointAdj AdjX k) (Curve.approx s (jointCurve ε₀ μX μL k s)) (trainOnRR ε₀ M) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hd⟩
  have := hM.prob
  refine hockeyStick_le_iff.1 ?_
  refine (hockeyStick_trainOnRR_le hε hX hs hM.prob hM.label (x := x') (x' := x)
    (fun z => hM.patient x x' hx z) y' y).trans ?_
  refine (thresholdSup_le_shiftCurve _ _ _ _ _).trans
    (shiftCurve_le_jointCurve hε hX hs (abs_jointShift_le hε hX hL) ?_)
  rw [hammingDist_comm]; exact hd

/-- `N(μX, 1)` against `N(0, 1)`: the curve is the exact Gaussian profile. -/
theorem patientCurve_eq (hX : 0 ≤ μX) (hs : 0 ≤ s) : patientCurve μX s = deltaGauss s μX := by
  rcases hX.eq_or_lt with rfl | h0
  · rw [Paper.deltaGauss_zero hs, ← nonpos_iff_eq_zero]
    refine hockeyStick_le_iff.2 ?_
    exact (Indist.refl _).mono (Curve.approx_inflationary hs _)
  · refine le_antisymm (hockeyStick_le_iff.2 (Indist.approx_of_gdp h0 hs ?_)) ?_
    · rw [gaussianReal_gdp_iff one_ne_zero]
      simp [abs_of_nonneg hX]
    · refine (deltaGauss_exact h0 s _).1 ?_
      have h := (hockeyStick_le_iff (ε := s) (P := gaussianReal μX 1) (Q := gaussianReal 0 1)).1
        le_rfl
      have h1 := h.map (measurable_neg (G := ℝ))
      rwa [show (Neg.neg : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg,
        gaussianReal_map_neg, neg_zero] at h1

/-- All values of the hockey-stick divergence at level `s` over all training kernels with real
output that satisfy the hypotheses, and over all ordered neighbouring pairs of data sets. -/
def divergences (ι : Type*) [Fintype ι] (AdjX : X → X → Prop) (ε₀ μX μL s : ℝ)
    (Adj : X × (ι → Bool) → X × (ι → Bool) → Prop) : Set ℝ≥0∞ :=
  {d | ∃ M : X → (ι → Bool) → Measure ℝ, GDPTraining AdjX μX μL M ∧
    ∃ a b, Adj a b ∧ d = hockeyStick s (trainOnRR ε₀ M b) (trainOnRR ε₀ M a)}

private theorem exists_labels {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ (D : Finset ι) (y : ι → Bool), D.card = k ∧ (∀ i ∈ D, y i = true) ∧
      hammingDist (fun _ => false) y ≤ k := by
  classical
  obtain ⟨D, -, hD⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k)
    (by simpa using hk)
  refine ⟨D, fun i => decide (i ∈ D), hD, fun i hi => by simp [hi], ?_⟩
  rw [← hD]
  refine Finset.card_le_card fun i hi => ?_
  simpa using hi

/-- **Annotator, attainment.** One Gaussian mechanism and one pair of data sets attain the
annotator curve for all `s` at the same time. -/
theorem annotator_attained [Nonempty X] (AdjX : X → X → Prop) (ε₀ : ℝ) (hX : 0 ≤ μX)
    (hL : 0 ≤ μL) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ M : X → (ι → Bool) → Measure ℝ, GDPTraining AdjX μX μL M ∧ ∃ a b, annotatorAdj k a b ∧
      ∀ s, hockeyStick s (trainOnRR ε₀ M b) (trainOnRR ε₀ M a) = annotatorCurve ε₀ μL k s := by
  classical
  obtain ⟨D, y, hD, hy, hd⟩ := exists_labels hk
  let x : X := Classical.arbitrary X
  -- the patient shift is `0` here, so the kernel is `0`-GDP and thus `μX`-GDP for the patient
  have hG := countMech_gdp AdjX le_rfl (abs_of_nonneg hL).le x D
  refine ⟨countMech 0 μL x D, ⟨hG.prob, hG.label, fun x x' h z =>
    (hG.patient x x' h z).mono (Curve.gdp_mono hX)⟩, (x, fun _ => false), (x, y), ⟨rfl, hd⟩, ?_⟩
  intro s
  rw [trainOnRR_countMech ε₀ 0 μL x D true x y hy,
    trainOnRR_countMech ε₀ 0 μL x D false x _ (fun _ _ => rfl), ite_eq_left rfl, hD]
  rfl

/-- **Both together, attainment**, for all `s` at the same time. The relation `AdjX` must have
one pair of different patient inputs. -/
theorem joint_attained (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hL : 0 ≤ μL) {x₀ x₁ : X}
    (hadj : AdjX x₀ x₁) (hne : x₀ ≠ x₁) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ M : X → (ι → Bool) → Measure ℝ, GDPTraining AdjX μX μL M ∧ ∃ a b, jointAdj AdjX k a b ∧
      ∀ s, hockeyStick s (trainOnRR ε₀ M b) (trainOnRR ε₀ M a) = jointCurve ε₀ μX μL k s := by
  obtain ⟨D, y, hD, hy, hd⟩ := exists_labels hk
  refine ⟨countMech μX (jointShift ε₀ μX μL) x₁ D,
    countMech_gdp AdjX hX (abs_jointShift_le hε hX hL) x₁ D, (x₀, fun _ => false), (x₁, y),
    ⟨hadj, hd⟩, fun s => ?_⟩
  rw [countMech_attains ε₀ μX _ hne D hy (fun _ _ => rfl), hD]
  rfl

/-- **Patient, attainment**, for all `s` at the same time. The mechanism ignores all labels. -/
theorem patient_attained (ε₀ : ℝ) (hX : 0 ≤ μX) (hL : 0 ≤ μL) {x₀ x₁ : X} (hadj : AdjX x₀ x₁)
    (hne : x₀ ≠ x₁) :
    ∃ M : X → (ι → Bool) → Measure ℝ, GDPTraining AdjX μX μL M ∧ ∃ a b, patientAdj AdjX a b ∧
      ∀ s, hockeyStick s (trainOnRR ε₀ M b) (trainOnRR ε₀ M a) = patientCurve μX s := by
  refine ⟨countMech μX 0 x₁ ∅, countMech_gdp AdjX hX (by simpa using hL) x₁ ∅,
    (x₀, fun _ => false), (x₁, fun _ => false), ⟨hadj, rfl⟩, fun s => ?_⟩
  rw [countMech_attains ε₀ μX _ hne ∅ (by simp) (by simp), patientCurve]
  simp [shiftCurve, onesMixture, onesWeight]

/-- **The annotator curve is exact.** It is the greatest hockey-stick divergence over all
training kernels that satisfy the hypotheses and all data sets with at most `k` changed labels.
The maximum is attained. -/
theorem annotatorCurve_isGreatest [Nonempty X] (AdjX : X → X → Prop) (hε : 0 ≤ ε₀)
    (hX : 0 ≤ μX) (hL : 0 ≤ μL) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsGreatest (divergences ι AdjX ε₀ μX μL s (annotatorAdj k)) (annotatorCurve ε₀ μL k s) := by
  constructor
  · obtain ⟨M, hM, a, b, hab, h⟩ := annotator_attained AdjX ε₀ hX hL hk
    exact ⟨M, hM, a, b, hab, (h s).symm⟩
  · rintro d ⟨M, hM, a, b, hab, rfl⟩
    exact hockeyStick_le_iff.2 (annotator_dp hM hε hL hs k hab)

/-- **The patient curve is exact** (a corollary of the exact Gaussian profile). The maximum is
attained. -/
theorem patientCurve_isGreatest (hX : 0 ≤ μX) (hL : 0 ≤ μL) (hs : 0 ≤ s) {x₀ x₁ : X}
    (hadj : AdjX x₀ x₁) (hne : x₀ ≠ x₁) :
    IsGreatest (divergences ι AdjX ε₀ μX μL s (patientAdj AdjX)) (deltaGauss s μX) := by
  constructor
  · obtain ⟨M, hM, a, b, hab, h⟩ := patient_attained (ι := ι) ε₀ hX hL hadj hne
    exact ⟨M, hM, a, b, hab, by rw [h s, patientCurve_eq hX hs]⟩
  · rintro d ⟨M, hM, a, b, hab, rfl⟩
    exact hockeyStick_le_iff.2 (patient_dp hM hX hs hab)

/-- **The joint curve is exact**, for each number `k` of labels. The maximum is attained. -/
theorem jointCurve_isGreatest (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hL : 0 ≤ μL) (hs : 0 ≤ s)
    {x₀ x₁ : X} (hadj : AdjX x₀ x₁) (hne : x₀ ≠ x₁) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsGreatest (divergences ι AdjX ε₀ μX μL s (jointAdj AdjX k)) (jointCurve ε₀ μX μL k s) := by
  constructor
  · obtain ⟨M, hM, a, b, hab, h⟩ := joint_attained hε hX hL hadj hne hk
    exact ⟨M, hM, a, b, hab, (h s).symm⟩
  · rintro d ⟨M, hM, a, b, hab, rfl⟩
    exact hockeyStick_le_iff.2 (joint_dp hM hε hX hL hs k hab)

end Exact

/-! ### Part I. Closed forms -/

/-- The supremum over thresholds for two unit Gaussians is the Gaussian profile. -/
private theorem iSup_threshold_gauss {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ⨆ a : ℝ, ENNReal.ofReal (Phi (a + ρ) - Real.exp c * Phi a) = deltaGauss c ρ := by
  have h : deltaGauss c ρ = ENNReal.ofReal (Phi (-c / ρ - ρ / 2 + ρ) -
      Real.exp c * Phi (-c / ρ - ρ / 2)) := by
    rw [ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (Phi_pos _).le),
      ENNReal.ofReal_mul (Real.exp_pos c).le, ofReal_Phi, ofReal_Phi, deltaGauss]
    congr 2; ring
  rw [h]
  refine le_antisymm (iSup_le fun a => ENNReal.ofReal_le_ofReal
    (peak_towards hρ c right_mem_uIcc)) (le_iSup (fun a => ENNReal.ofReal
      (Phi (a + ρ) - Real.exp c * Phi a)) _)

/-- **The annotator curve is zero from `k ε₀` on.** -/
theorem annotatorCurve_eq_zero {ε₀ μL s : ℝ} (hε : 0 ≤ ε₀) (hL : 0 ≤ μL) (hs : 0 ≤ s) {k : ℕ}
    (hk : k * ε₀ ≤ s) : annotatorCurve ε₀ μL k s = 0 := by
  have h := shiftCurve_eq_thresholdSup (ρ := 0) hε le_rfl hL hs k
  rw [jointShift_zero] at h
  rw [annotatorCurve, h, thresholdSup, ENNReal.iSup_eq_zero]
  intro a
  refine ENNReal.ofReal_eq_zero.2 (Finset.sum_nonpos fun i hi => ?_)
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have hc : (i : ℝ) ≤ k := by exact_mod_cast hi'
  rw [add_zero, onesWeight_ratio ε₀ hi']
  have h1 : Real.exp ((2 * i - k) * ε₀) ≤ Real.exp s := by
    refine Real.exp_le_exp.2 (le_trans ?_ hk)
    exact mul_le_mul_of_nonneg_right (by linarith) hε
  have h2 := mul_le_mul_of_nonneg_right h1
    (mul_nonneg (onesWeight_nonneg ε₀ k false i) (Phi_pos (a + i * μL)).le)
  linarith

/-- **One label, closed form.** For `0 ≤ s < ε₀`, with `p = rrProb ε₀` and `q = 1 - p`,
`δ_L(s) = (p - e^s q) δ_Gauss(log ((e^s p - q) / (p - e^s q)); μL)`. -/
theorem annotatorCurve_one {ε₀ μL s : ℝ} (hL : 0 < μL) (hs : 0 ≤ s) (hsε : s < ε₀) :
    annotatorCurve ε₀ μL 1 s =
      ENNReal.ofReal (rrProb ε₀ - Real.exp s * (1 - rrProb ε₀)) *
        deltaGauss (Real.log ((Real.exp s * rrProb ε₀ - (1 - rrProb ε₀)) /
          (rrProb ε₀ - Real.exp s * (1 - rrProb ε₀)))) μL := by
  have hε : 0 ≤ ε₀ := hs.trans hsε.le
  have hD : 0 < 1 + Real.exp ε₀ := by positivity
  have hc : 0 < rrProb ε₀ - Real.exp s * (1 - rrProb ε₀) := by
    rw [one_sub_rrProb, rrProb, mul_one_div, ← sub_div]
    exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 hsε)) hD
  have hn : 0 < Real.exp s * rrProb ε₀ - (1 - rrProb ε₀) := by
    rw [one_sub_rrProb, rrProb, ← mul_div_assoc, ← sub_div]
    refine div_pos ?_ hD
    have h1 := Real.one_le_exp hs
    have h2 : 1 < Real.exp ε₀ := Real.one_lt_exp_iff.2 (hs.trans_lt hsε)
    nlinarith
  have h := shiftCurve_eq_thresholdSup (ρ := 0) hε le_rfl hL.le hs 1
  rw [jointShift_zero] at h
  rw [annotatorCurve, h, thresholdSup, ← iSup_threshold_gauss hL, ENNReal.mul_iSup]
  refine iSup_congr fun a => ?_
  rw [← ENNReal.ofReal_mul hc.le, Real.exp_log (div_pos hn hc), mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hc.ne']
  congr 1
  simp only [thresholdGain, onesWeight, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_self, Nat.choose_zero_right, Bool.cond_true, Bool.cond_false, Nat.cast_one,
    Nat.cast_zero, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, mul_one,
    add_zero, zero_add]
  ring

/-- **One label and the patient input**, as an explicit supremum over the threshold `a`, with
`t = jointShift ε₀ μX μL`. -/
theorem jointCurve_one {ε₀ μX μL s : ℝ} (hε : 0 ≤ ε₀) (hX : 0 ≤ μX) (hL : 0 ≤ μL)
    (hs : 0 ≤ s) :
    jointCurve ε₀ μX μL 1 s = ⨆ a : ℝ, ENNReal.ofReal
      (rrProb ε₀ * Phi (a + μX + jointShift ε₀ μX μL) + (1 - rrProb ε₀) * Phi (a + μX) -
        Real.exp s * ((1 - rrProb ε₀) * Phi (a + jointShift ε₀ μX μL) +
          rrProb ε₀ * Phi a)) := by
  rw [jointCurve, shiftCurve_eq_thresholdSup hε hX hL hs, thresholdSup]
  refine iSup_congr fun a => ?_
  congr 1
  simp only [thresholdGain, onesWeight, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_self, Nat.choose_zero_right, Bool.cond_true, Bool.cond_false, Nat.cast_one,
    Nat.cast_zero, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, mul_one,
    add_zero, zero_add]
  ring

/-- **The joint curve without a supremum**, when `0 < μX` and `2 ε₀ ≤ μX μL`. Then the best threshold is
`a = -(s + k ε₀) / μX - μX / 2`, because all summands have their peak on one affine chain. -/
theorem jointCurve_eq_of_le {ε₀ μX μL s : ℝ} (hε : 0 ≤ ε₀) (hX : 0 < μX) (hL : 0 ≤ μL)
    (hs : 0 ≤ s) (h : 2 * ε₀ ≤ μX * μL) (k : ℕ) :
    jointCurve ε₀ μX μL k s = ENNReal.ofReal
      (thresholdGain ε₀ k μX (2 * ε₀ / μX) s (-(s + k * ε₀) / μX - μX / 2)) := by
  have hj : jointShift ε₀ μX μL = 2 * ε₀ / μX := by
    rw [jointShift, ite_eq_right hX.ne', min_eq_right]
    rw [div_le_iff₀ hX]; linarith
  rw [jointCurve, shiftCurve_eq_thresholdSup hε hX.le hL hs, hj]
  refine le_antisymm (iSup_le fun a => ENNReal.ofReal_le_ofReal ?_)
    (le_iSup (fun a => ENNReal.ofReal (thresholdGain ε₀ k μX (2 * ε₀ / μX) s a)) _)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have h0 : -(s + k * ε₀) / μX - μX / 2 = peakAt ε₀ μX s k 0 := by
    unfold peakAt; push_cast; congr 2; ring
  rw [h0, show ∀ b : ℝ, b + μX + i * (2 * ε₀ / μX) = b + i * (2 * ε₀ / μX) + μX from
    fun b => by ring, show peakAt ε₀ μX s k 0 + μX + i * (2 * ε₀ / μX) =
      peakAt ε₀ μX s k 0 + i * (2 * ε₀ / μX) + μX by ring, ← peakAt_eq ε₀ hX,
    summand_eq ε₀ s μX _ hi', summand_eq ε₀ s μX _ hi']
  exact mul_le_mul_of_nonneg_left (peak_towards hX _ right_mem_uIcc)
    (onesWeight_nonneg ε₀ k true i)

/-! ### Part J. The order of the three curves -/

/-- The Gaussian profile is strictly positive. -/
private theorem peak_pos {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    0 < Phi (-c / ρ - ρ / 2 + ρ) - Real.exp c * Phi (-c / ρ - ρ / 2) := by
  set u := -c / ρ - ρ / 2 with hu
  have hlim : Filter.Tendsto (fun v => Phi (v + ρ) - Real.exp c * Phi v) Filter.atBot
      (nhds 0) := by
    have h1 := tendsto_Phi_atBot.comp (Filter.tendsto_atBot_add_const_right _ ρ Filter.tendsto_id)
    simpa using h1.sub (tendsto_Phi_atBot.const_mul (Real.exp c))
  have h1 : 0 ≤ Phi (u - 1 + ρ) - Real.exp c * Phi (u - 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_le_atBot (u - 1)] with v hv
    exact (peak_strictMono hρ c).monotoneOn (mem_Iic.2 (by linarith [hu])) (mem_Iic.2 (by
      linarith [hu])) hv
  exact h1.trans_lt (peak_strictMono hρ c (mem_Iic.2 (by linarith [hu])) self_mem_Iic (by linarith))

/-- **The joint loss is strictly larger than the patient loss**, at each level `s ≥ 0`, when all
three parameters are positive and at least one label changes. -/
theorem patientCurve_lt_jointCurve {ε₀ μX μL s : ℝ} (hε : 0 < ε₀) (hX : 0 < μX) (hL : 0 < μL)
    (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) : patientCurve μX s < jointCurve ε₀ μX μL k s := by
  set t := min μL (ε₀ / μX) with ht
  have ht0 : 0 < t := lt_min hL (div_pos hε hX)
  set a := -s / μX - μX / 2 with ha
  have hp : 0 < rrProb ε₀ := by unfold rrProb; positivity
  -- the gain from the changed label
  have hD := peak_strictMono hX (s - ε₀) (a := a) (b := a + t)
    (mem_Iic.2 (by
      have : -(s - ε₀) / μX = -s / μX + ε₀ / μX := by ring
      have := div_pos hε hX
      linarith))
    (mem_Iic.2 (by
      have : -(s - ε₀) / μX = -s / μX + ε₀ / μX := by ring
      have := min_le_right μL (ε₀ / μX)
      linarith)) (by linarith)
  dsimp only at hD
  have hq : Real.exp s * (1 - rrProb ε₀) = rrProb ε₀ * Real.exp (s - ε₀) := by
    rw [one_sub_rrProb, rrProb, Real.exp_sub]; field_simp
  have hgain : Phi (a + μX) - Real.exp s * Phi a < thresholdGain ε₀ 1 μX t s a := by
    have e : thresholdGain ε₀ 1 μX t s a = Phi (a + μX) - Real.exp s * Phi a +
        (rrProb ε₀ * (Phi (a + μX + t) - Phi (a + μX)) -
          Real.exp s * (1 - rrProb ε₀) * (Phi (a + t) - Phi a)) := by
      simp only [thresholdGain, onesWeight, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.choose_self, Nat.choose_zero_right, Bool.cond_true, Bool.cond_false, Nat.cast_one,
        Nat.cast_zero, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, zero_mul, one_mul, mul_one,
        add_zero, zero_add]
      ring
    rw [e, hq, show a + μX + t = a + t + μX by ring]
    have := mul_pos hp (sub_pos.2 hD)
    linarith
  have hpos : 0 < Phi (a + μX) - Real.exp s * Phi a := peak_pos hX s
  have h1 : patientCurve μX s = ENNReal.ofReal (Phi (a + μX) - Real.exp s * Phi a) := by
    rw [patientCurve_eq hX.le hs, ← iSup_threshold_gauss hX]
    exact le_antisymm (iSup_le fun b => ENNReal.ofReal_le_ofReal
      (peak_towards hX s right_mem_uIcc)) (le_iSup (fun a => ENNReal.ofReal
        (Phi (a + μX) - Real.exp s * Phi a)) a)
  rw [h1]
  refine ((ENNReal.ofReal_lt_ofReal_iff (hpos.trans hgain)).2 hgain).trans_le ?_
  refine (le_iSup (fun a => ENNReal.ofReal (thresholdGain ε₀ 1 μX t s a)) a).trans
    ((thresholdSup_le_shiftCurve ε₀ 1 μX t s).trans (shiftCurve_le_jointCurve hε.le hX.le hs ?_ hk))
  rw [abs_of_pos ht0]; exact min_le_left _ _

/-- The patient curve is strictly positive when `μX > 0`. -/
theorem patientCurve_pos {μX s : ℝ} (hX : 0 < μX) (hs : 0 ≤ s) : 0 < patientCurve μX s := by
  rw [patientCurve_eq hX.le hs, ← iSup_threshold_gauss hX]
  exact (ENNReal.ofReal_pos.2 (peak_pos hX s)).trans_le (le_iSup (fun a => ENNReal.ofReal
    (Phi (a + μX) - Real.exp s * Phi a)) _)

/-- **One label costs less than the prompt**, at each level `s ≥ 0`, when the label parameter
`μL` of the training is at most its patient parameter `μX`. -/
theorem annotatorCurve_one_lt_patientCurve {ε₀ μX μL s : ℝ} (hε : 0 ≤ ε₀) (hL : 0 < μL)
    (hLX : μL ≤ μX) (hs : 0 ≤ s) : annotatorCurve ε₀ μL 1 s < patientCurve μX s := by
  have hX : 0 < μX := hL.trans_le hLX
  have hpos := patientCurve_pos hX hs
  rcases le_or_gt ε₀ s with h | h
  · rw [annotatorCurve_eq_zero hε hL.le hs (by simpa using h)]
    exact hpos
  have hD : 0 < 1 + Real.exp ε₀ := by positivity
  have hq : 0 < 1 - rrProb ε₀ := by rw [one_sub_rrProb]; positivity
  have hc : 0 < rrProb ε₀ - Real.exp s * (1 - rrProb ε₀) := by
    rw [one_sub_rrProb, rrProb, mul_one_div, ← sub_div]
    exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 h)) hD
  have h1 := Real.one_le_exp hs
  have hc1 : rrProb ε₀ - Real.exp s * (1 - rrProb ε₀) < 1 := by nlinarith
  -- the inner level is at least `s`
  have hs' : s ≤ Real.log ((Real.exp s * rrProb ε₀ - (1 - rrProb ε₀)) /
      (rrProb ε₀ - Real.exp s * (1 - rrProb ε₀))) := by
    have h2 : Real.exp s ≤ (Real.exp s * rrProb ε₀ - (1 - rrProb ε₀)) /
        (rrProb ε₀ - Real.exp s * (1 - rrProb ε₀)) := by
      rw [le_div_iff₀ hc]
      have h3 : 1 ≤ Real.exp s * Real.exp s := by nlinarith
      nlinarith
    exact (Real.le_log_iff_exp_le ((Real.exp_pos s).trans_le h2)).2 h2
  have hmono : deltaGauss s μL ≤ patientCurve μX s := by
    rw [patientCurve_eq hX.le hs]
    rcases hLX.eq_or_lt with rfl | h4
    · exact le_rfl
    · exact (deltaGauss_strictMono s hL h4).le
  have htop : patientCurve μX s ≠ ⊤ := by
    rw [patientCurve_eq hX.le hs]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (tsub_le_self.trans (Curve.stdNormalCDF_le_one _))
  rw [annotatorCurve_one hL hs h]
  calc _ ≤ ENNReal.ofReal (rrProb ε₀ - Real.exp s * (1 - rrProb ε₀)) * patientCurve μX s := by
        gcongr
        exact (Paper.deltaGauss_antitone hL.le hs').trans hmono
    _ < 1 * patientCurve μX s := by
        refine ENNReal.mul_lt_mul_left hpos.ne' htop ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hc1
    _ = _ := one_mul _

/-- **The three units have three different losses.** One changed label, all parameters equal to
`1`. At each level `s ≥ 0` the annotator loss is strictly below the patient loss, and the
patient loss is strictly below the joint loss. -/
theorem three_units_ordered {s : ℝ} (hs : 0 ≤ s) :
    annotatorCurve 1 1 1 s < patientCurve 1 s ∧ patientCurve 1 s < jointCurve 1 1 1 1 s :=
  ⟨annotatorCurve_one_lt_patientCurve zero_le_one one_pos le_rfl hs,
    patientCurve_lt_jointCurve one_pos one_pos one_pos hs le_rfl⟩

/-- **The level `s = 1`.** Here the annotator loss is exactly zero, and the patient loss is
positive and strictly below the joint loss. -/
theorem three_units_at_one :
    annotatorCurve 1 1 1 1 = 0 ∧ 0 < patientCurve 1 1 ∧ patientCurve 1 1 < jointCurve 1 1 1 1 1 :=
  ⟨annotatorCurve_eq_zero zero_le_one zero_le_one zero_le_one (by simp),
    patientCurve_pos one_pos zero_le_one, (three_units_ordered zero_le_one).2⟩

end RandomizedLabels
end DPLean
