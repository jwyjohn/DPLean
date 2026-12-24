import DPLean.Core.Sensitivity
import DPLean.Core.GaussianTight
import DPLean.OneDirection.GroupStep
import DPLean.OneDirection.ImpliedParameter
import DPLean.Sampling.TwoLevelMultiStep

/-!
# Averaging the notes of each patient: the exact sensitivity for one clinician

## The setting

A data set is a finite list of clinical notes. Each note has a patient, a clinician and a vector (for example a gradient). The query makes one
vector for each patient from the notes of this patient, and it adds these vectors over the patients. The protected unit is one CLINICIAN.
The clinician can have many notes for one patient. The neighbouring data set is the data set after the removal of all notes of the
clinician (`avnRemove`); the notes of the other clinicians stay. The means are computed again, with the note counts after the removal. A
patient without notes gives the vector `0`. A second relation is zero-out (`avnZeroOut`): the vectors of the clinician become `0`, and the
note counts do not change.

The patient identifiers form a finite set. We assume a nonzero real normed vector space and at least two clinician identifiers. For exact
counts, the protected clinician has `s` notes for `m` different patients, where `1 ≤ m ≤ s`, and at least `m` patient identifiers are
available. The sensitivity formulas hold for `C ≥ 0`. The statements about equality of the scaled bounds assume `C > 0`. All sensitivities are
exact largest changes, and all of them are attained (`IsGreatest`).

This file makes no claim about a published guarantee.

## The results

Clip only the average of each patient (`avnClipMean`, the raw notes have no norm bound):

* `avnClipMean_remove_isGreatest`: the exact sensitivity is `2 m C`. It does not depend on `s`.
* `avnClipMean_remove_isGreatest_of_rest`: if the clinician wrote every note of each of the `m` patients, the exact value is `m C`. So
  the value `2 m C` needs surviving notes.
* `avnClipMean_zeroOut_isGreatest`: zero-out does not help here. The exact value is again `2 m C`.

Clip each note, then average (`avnMeanClip`). Write `a = ⌊s / m⌋` and `b = s - m a`.

* `avnMeanClip_remove_isGreatest`: for exact counts `1 ≤ m ≤ s`, the exact sensitivity is
  `C [(m - b) 2 a / (a + 1) + b 2 (a + 1) / (a + 2)]` (`avnValue m s · C`).
  `avnMeanClip_remove_atMost_isGreatest`: the same formula is the maximum under the public upper limits "AT MOST `s` notes for AT MOST `m`
  patients", for `m ≥ 1` and `s ≥ 0`. For `s < m` its value is `s C` (`avnValue_of_lt`).
* `avnMeanClip_counts_isGreatest`: if the clinician wrote `j i` notes for patient `i`, the exact value is `∑ i, 2 j i / (j i + 1) · C`.
* `avnMeanClip_harmonic`, `avnValue_le_harmonic`, `avnValue_eq_harmonic_iff`: the harmonic expression `2 m s / (m + s) · C` is an upper
  bound. For `C > 0` and exact counts `1 ≤ m ≤ s`, it is attained if and only if `m` divides `s`. The gap is explicit (`avn_harmonic_sub`).
  `avnMeanClip_two_three`: for `m = 2`, `s = 3`, `C = 1` the exact value is `7/3`, and the harmonic expression is `12/5`.
* `avn_sum_ratio_le`, `avn_sum_ratio_eq_iff`: the integer bound and its equality condition. The arithmetic sum is maximal exactly when each
  count is `a` or `a + 1` (balanced counts). `avnMeanClip_eq_imp_balanced`: for `C > 0`, each data set that attains the sensitivity has
  balanced positive counts. Balanced counts alone are not sufficient: the note vectors must also attain the bound.
* `avnMeanClip_zeroOut_isGreatest`: under zero-out with clipped notes, the exact maximum is `m C`. `avnMeanClip_zeroOut_isGreatest_of_rest`:
  if each of the `m` patients also has at least one note of another clinician, the exact maximum is `C · avnValue m s / 2`, half of the value
  for removal. The surviving note can have the vector zero.
* `avnMeanClip_gaussian_gdp_iff`, `avnClipMean_gaussian_gdp_iff`: one isotropic Gaussian release with the noise `N(0, σ² I)` in a nonzero
  finite-dimensional real inner-product space, with `C, σ > 0`. The adjacency is the addition or the removal of one clinician under the public
  UPPER LIMITS `s, m` (`AvnAdj`). Clipping each note before the average gives `μ`-GDP (Gaussian differential privacy) if and only if
  `C · avnValue m s / σ ≤ μ`, for `s, m ≥ 1`. Clipping only the average gives `μ`-GDP if and only if `2 m C / σ ≤ μ`, for `1 ≤ m ≤ s`.

Fixed public divisor `r ≥ 1` (`avnFixed`; each note is clipped, and the raw data satisfy the promise that each patient has at most `r` notes,
`AvnCap`):

* `avnFixed_note_isGreatest`, `avnFixed_patient_isGreatest`, `avnFixed_clinician_isGreatest`: the exact sensitivities for the removal of one
  note, one patient and one clinician are `C / r`, `C` and `s C / r`. The clinician statement assumes `1 ≤ m ≤ s ≤ m r`.
* `avnSelected_isGreatest`: without the promise on the raw counts, a rule selects the first `r` notes of each patient in the order of the list,
  and it runs again after the removal. The exact clinician value is then `2 s C / r`, for the same range `1 ≤ m ≤ s ≤ m r`.
  `avnSelected_one`: for `r = s = m = 1` it is `2 C`, and `s C / r` is `C`.

For `r = 8`, `m = 5`, `s = 20` the three clinician values are `10 C` (clip only the average), `8 C` (clip each note, then average) and
`2.5 C` (fixed divisor): `avn_example`.

Patient sampling with a clinician as the protected unit. This result is about a separate query, the plain sum of notes without an average.
Each of `T` adaptive steps releases the sum of the contributions of all notes of the independently sampled patients (rate `q`), plus
independent `N(0, σ² I)` noise. The observer receives the complete sequence of the `T` noisy sums. The patient sampling coins stay hidden.
Every note contributes a measurable function of the previous noisy sums and its own data, WITH NORM AT MOST ONE at every history. Each pair
of a patient and a clinician has at most one note. The protected clinician has at most `s` notes. The patient roster, the sampling law and the
contribution rules of the surviving notes are the same for both inputs.

* `patientNoteRun_le`, `isLUB_clinicianValues`: for `0 ≤ q ≤ 1`, `σ > 0` and `ε ≥ 0`, the least upper bound of the hockey-stick divergence is
  `E [g_ε (√(∑ t, K_t²) / σ)]` with independent `K_t` of the law `Bin(s, q)` (`clinicianSamplingValue`), in each of the two directions. Here
  `g_ε` is the profile of Gaussian differential privacy (`gdpProfile`). The least upper bound is over all such finite instances, with no limit
  on the number of notes of one patient, and it is the same in each nonzero finite dimension. The upper bound `patientNoteRun_le` needs the
  norm bound and the limit of one note for each patient only for the notes of the protected clinician.
* `lintegral_hockeyStick_le_of_separated`: the general lemma for the lower bound, about shifts with a growing distance.

## The proof

Clip only the average: two clipped vectors have a distance of at most `2 C`. For the equality each patient keeps one note `-C u`, and the
removed notes are `(j + 2) / j · C u`, so that the mean moves from `C u` to `-C u`.

Clip each note, then average: for `j ≥ 1` removed and `k ≥ 1` surviving notes the mean changes by `j / (j + k)` times the distance of the two
partial means, so by at most `2 j C / (j + k)`. With no surviving note the change is at most `C`. One surviving note in the opposite
direction attains `2 j C / (j + 1)`, which is the largest of these values. For the integer optimization, the line through the values of
`f(j) = 2 j / (j + 1)` at `a` and `a + 1` is above `f` at each integer (`avnRatio_gap`). The sum of the line depends only on `m` and `s`. This
secant inequality gives the exact integer maximum.

Patient sampling: for fixed coins the clinician moves step `t` by at most `K_t`. The public-coin lemma of `TwoLevelMultiStep.lean` gives the
upper bound. For the lower bound, `M + 1` clinicians have one note with the same unit vector for each of the `s` patients. The common notes
shift the sum by `M K_t`. This separates the conditional Gaussian laws. As `M` tends to infinity, the probability of a wrong decoding of the
count vector tends to zero. So a number that bounds the hidden-mixture divergences for all `M` also bounds the average divergence with
public counts. At a fixed finite `M` the decoding is not exact in general, because Gaussian noise is unbounded.

## Modelling choices

| Choice | This file |
|---|---|
| data for the averages | finite list of notes with patient, clinician, vector; two equal notes are possible |
| data for the sampling theorem | finite set of note identifiers with a patient map and a clinician map |
| relation for averages | removal of all notes of one clinician; means and counts are computed again; the norm of the change is the same for addition |
| patient without notes | contributes `0` |
| zero-out | vectors of the clinician become `0`; the divisor of each patient stays |
| counts | exactly `s` notes and exactly `m` patients (`AvnWrites`), or upper limits `≤ s`, `≤ m` (`AvnAdj`) |
| norm | any real norm; the Gaussian theorems need a finite-dimensional inner product space |
| number of notes of one patient | no limit, except for the fixed divisor (`AvnCap`) |
| sampling theorem, the two inputs | a common patient roster, a common sampling law and common contribution rules for the surviving notes |
| sampling theorem, the released object | the complete noisy transcript; a release of only the last iterate is a different problem |

## Limits

* The sensitivities of the averages are for ONE unsampled sum. A division by a number that depends on the data (for example the number of
  patients in the data) needs one more argument, which is not in this file.
* The values are worst cases over the data. A given data set can change less.
* Replacement of the notes of a clinician by other notes is not in this file.
* The data sets that attain `2 m C` for clipping only the average have raw notes with a norm larger than `C`. The file has no statement for
  this query under a norm bound on the raw notes.
* The sampling theorem needs the norm bound one. Another norm bound changes the Gaussian shift and the value.
* The sampling theorem gives a least upper bound. It does not say whether a data set attains it, and it needs `ε ≥ 0`.

Numerical checks, not in Lean. A working script that is not in the repository and an independent enumeration of the audit report compared the
integer formula with all positive count compositions for `1 ≤ m ≤ 6` and `m ≤ s ≤ 15`. The maximum and the equality condition agreed in
every case. For `q = 0.3`, `σ = 1`, `s = 2`, `ε = 0.5`, numerical evaluation of `clinicianSamplingValue` gives approximately `0.15406` for
`T = 1` and `0.27840` for `T = 2`.

## Earlier work

The verdicts are those of the referee report `reviews/codex_scan9_units_check.md` and of the audit report
`reviews/codex_scan10_lean_audit_d3.md`.

* Clip only the average: FOLLOWS EASILY from the diameter of the clipping ball, the familiar bound for whole-update clipping
  (`SiloUserNaive.lean`, `sun_sum_sens_isGreatest`). Related mechanisms are in *Mind the Privacy Unit* (arXiv 2406.14322v3, Algorithm 2: it
  averages selected records of each user and then clips; its sampling details are different) and in *ULDP-FL* (arXiv 2308.12210v3, a baseline
  that clips whole updates). Zero-out for this query: FOLLOWS EASILY from the same diameter and raw vectors without a bound.
* The exact balanced integer formula: NOT FOUND. The nearest source is *Subject Granular Differential Privacy in Federated Learning* (arXiv
  2206.03617v2, Section 3.2), which clips individual gradients and averages them for each subject. We did not find an earlier exact balanced
  integer sensitivity formula for the removal of an overlapping clinician. The discrete balancing argument is elementary.
* The same formula for public upper limits: FOLLOWS EASILY from the integer inequality and a balanced data set.
* Zero-out for clipped notes, with and without surviving notes: FOLLOWS EASILY from the bound for each patient, which is already in the
  earlier referee report.
* Fixed divisor: FOLLOWS EASILY from bounded sums. *It's My Data Too* (arXiv 2503.03622v1, Section 2) has the adjacency for data with several
  owners; it does not state these averaging constants.
* Repeated selection of the first `r` notes: PARTLY KNOWN. The audit report names Aden-Ali et al., *Node Differential Privacy via Node-Stable
  Graph Projections* (arXiv 2611.33672v1, Appendix A). It already bounds the number of entries that a deletion removes from an ordered prefix
  and the number of entries that then enter it, and gets the sensitivity `2 D` for a sum of bounded vectors. Here the removal is distributed
  over the patients, the public divisor is included, and the sharp value is given for `1 ≤ m ≤ s ≤ m r`.
* The Gaussian equivalences: FOLLOW EASILY from the exact Gaussian trade-off function (*Gaussian Differential Privacy*, arXiv 1905.02383,
  Theorem 2.7) and an attained sensitivity (`Core/GaussianTight.lean`, `gaussian_mechanism_gdp_iff`).
* Patient sampling with `s` affected patients: FOLLOWS EASILY from the public-coin theorem and the decoding construction of
  `TwoLevelMultiStep.lean`. Bun et al. (*Controlling Privacy Loss in Sampling Schemes*, arXiv 2007.12674v2, Theorem 5.3) give an earlier
  connection between the inference of the included clusters and the loss of privacy amplification; their model selects a fixed number of
  clusters. We did not find an external source with the complete formula for this ownership model.
-/

namespace DPLean

/-! ### The integer formula -/

section Integer

/-- The change factor of one patient mean with `j` removed notes and one surviving note: `2 j / (j + 1)`. -/
noncomputable def avnRatio (j : ℕ) : ℝ := 2 * j / (j + 1)

/-- The exact integer formula of `s` notes for `m` patients, for the norm bound `1`. With `a = ⌊s / m⌋` and `b = s - m a` it is
`(m - b) · 2 a / (a + 1) + b · 2 (a + 1) / (a + 2)`. -/
noncomputable def avnValue (m s : ℕ) : ℝ :=
  ((m : ℝ) - (s % m : ℕ)) * avnRatio (s / m) + (s % m : ℕ) * avnRatio (s / m + 1)

@[simp] lemma avnRatio_zero : avnRatio 0 = 0 := by simp [avnRatio]

lemma avnRatio_nonneg (j : ℕ) : 0 ≤ avnRatio j := by unfold avnRatio; positivity

/-- The identity of the integer optimization: the gap between the secant line through `a, a + 1` and the ratio at `j`. -/
theorem avnRatio_gap (a j : ℕ) :
    avnRatio a + 2 * ((j : ℝ) - a) / ((a + 1) * (a + 2)) - avnRatio j
      = 2 * (((j : ℝ) - a) * (j - a - 1)) / ((a + 1) * (a + 2) * (j + 1)) := by
  unfold avnRatio
  field_simp
  ring

/-- `(j - a) (j - a - 1) ≥ 0` for integers. -/
private lemma avn_int_nonneg (a j : ℕ) : 0 ≤ ((j : ℝ) - a) * (j - a - 1) := by
  rcases Nat.lt_or_ge a j with h | h
  · have : (a : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have : (j : ℝ) ≤ a := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- **Pointwise bound.** The ratio is at most the secant line through the points `a` and `a + 1`. -/
theorem avnRatio_le_secant (a j : ℕ) :
    avnRatio j ≤ avnRatio a + 2 * ((j : ℝ) - a) / ((a + 1) * (a + 2)) := by
  have h := avnRatio_gap a j
  have h2 : 0 ≤ 2 * (((j : ℝ) - a) * (j - a - 1)) / ((a + 1) * (a + 2) * (j + 1)) := by
    have := avn_int_nonneg a j
    positivity
  linarith

/-- Equality in the pointwise bound holds only at `a` and `a + 1`. -/
theorem avnRatio_eq_secant_iff (a j : ℕ) :
    avnRatio j = avnRatio a + 2 * ((j : ℝ) - a) / ((a + 1) * (a + 2)) ↔ j = a ∨ j = a + 1 := by
  have h := avnRatio_gap a j
  have hd : ((a : ℝ) + 1) * (a + 2) * (j + 1) ≠ 0 := by positivity
  constructor
  · intro e
    rw [e, sub_self, eq_comm, div_eq_zero_iff, or_iff_left hd] at h
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left two_ne_zero) with h | h
    · left; exact_mod_cast sub_eq_zero.1 h
    · right
      have : (j : ℝ) = a + 1 := by linarith
      exact_mod_cast this
  · rintro (rfl | rfl)
    · simp
    · unfold avnRatio; push_cast; field_simp; ring

/-- The formula as a linear function of `s` for a fixed quotient. -/
theorem avnValue_eq {m s : ℕ} :
    avnValue m s = m * avnRatio (s / m) + 2 * ((s : ℝ) - m * (s / m : ℕ)) / (((s / m : ℕ) + 1) * ((s / m : ℕ) + 2)) := by
  have h : (s : ℝ) - m * (s / m : ℕ) = (s % m : ℕ) := by
    have : ((m * (s / m) + s % m : ℕ) : ℝ) = s := by rw [Nat.div_add_mod]
    push_cast at this
    linarith
  rw [h, avnValue, avnRatio, avnRatio]
  push_cast
  field_simp
  ring

/-- The same formula with positive coefficients of `m` and `s`. -/
theorem avnValue_eq' {m s : ℕ} :
    avnValue m s = m * (2 * (s / m : ℕ) / ((s / m : ℕ) + 2)) + s * (2 / (((s / m : ℕ) + 1) * ((s / m : ℕ) + 2))) := by
  rw [avnValue_eq, avnRatio]
  field_simp
  ring

lemma avnValue_nonneg (m s : ℕ) : 0 ≤ avnValue m s := by
  rw [avnValue_eq']; positivity

/-- **The integer bound.** For `m` positive counts with the sum `s`, the sum of the ratios is at most the integer formula. -/
theorem avn_sum_ratio_le {ι : Type*} (S : Finset ι) (j : ι → ℕ) :
    ∑ i ∈ S, avnRatio (j i) ≤ avnValue S.card (∑ i ∈ S, j i) := by
  set a := (∑ i ∈ S, j i) / S.card
  refine (Finset.sum_le_sum fun i _ => avnRatio_le_secant a (j i)).trans (le_of_eq ?_)
  rw [avnValue_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]

/-- **Equality in the integer bound.** The bound is attained exactly when each count is `a` or `a + 1`, with `a = ⌊s / m⌋`. -/
theorem avn_sum_ratio_eq_iff {ι : Type*} (S : Finset ι) (j : ι → ℕ) :
    ∑ i ∈ S, avnRatio (j i) = avnValue S.card (∑ i ∈ S, j i) ↔
      ∀ i ∈ S, j i = (∑ i ∈ S, j i) / S.card ∨ j i = (∑ i ∈ S, j i) / S.card + 1 := by
  set a := (∑ i ∈ S, j i) / S.card with ha
  have e : avnValue S.card (∑ i ∈ S, j i) = ∑ i ∈ S, (avnRatio a + 2 * ((j i : ℝ) - a) / ((a + 1) * (a + 2))) := by
    rw [avnValue_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [e, Finset.sum_eq_sum_iff_of_le fun i _ => avnRatio_le_secant a (j i)]
  exact forall₂_congr fun i _ => avnRatio_eq_secant_iff a (j i)

/-- The formula grows with the number of patients and with the number of notes: it bounds the sum of the ratios of at most `m`
counts with a sum of at most `s`. -/
theorem avn_sum_ratio_le_of_le {ι : Type*} (S : Finset ι) (j : ι → ℕ) {m s : ℕ} (hS : S.card ≤ m) (hs : ∑ i ∈ S, j i ≤ s) :
    ∑ i ∈ S, avnRatio (j i) ≤ avnValue m s := by
  set a := s / m with ha
  have hS' : (S.card : ℝ) ≤ m := by exact_mod_cast hS
  have hs' : ∑ i ∈ S, (j i : ℝ) ≤ s := by exact_mod_cast hs
  calc ∑ i ∈ S, avnRatio (j i)
      ≤ ∑ i ∈ S, (2 * (a : ℝ) / (a + 2) + j i * (2 / ((a + 1) * (a + 2)))) := by
        refine Finset.sum_le_sum fun i _ => (avnRatio_le_secant a (j i)).trans (le_of_eq ?_)
        rw [avnRatio]; field_simp; ring
    _ = S.card * (2 * (a : ℝ) / (a + 2)) + (∑ i ∈ S, (j i : ℝ)) * (2 / ((a + 1) * (a + 2))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ avnValue m s := by rw [avnValue_eq']; gcongr

/-- The gap between the harmonic expression `2 m s / (m + s)` and the integer formula, with `a = ⌊s / m⌋` and `b = s mod m`. -/
theorem avn_harmonic_sub {m s : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) * s / (m + s) - avnValue m s
      = 2 * (s % m : ℕ) * (m - (s % m : ℕ)) / (((s / m : ℕ) + 1) * ((s / m : ℕ) + 2) * (m + s)) := by
  have h : (s : ℝ) = m * (s / m : ℕ) + (s % m : ℕ) := by exact_mod_cast (Nat.div_add_mod s m).symm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [avnValue, avnRatio, avnRatio]
  generalize s / m = a at *
  generalize s % m = b at *
  rw [h]
  have : (0 : ℝ) < m + (m * a + b) := by positivity
  push_cast
  field_simp
  ring

/-- **The harmonic expression is an upper bound** of the integer formula. -/
theorem avnValue_le_harmonic {m s : ℕ} (hm : 1 ≤ m) : avnValue m s ≤ 2 * (m : ℝ) * s / (m + s) := by
  have h := avn_harmonic_sub (s := s) hm
  have h2 : ((s % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt s hm).le
  have h3 : 0 ≤ 2 * ((s % m : ℕ) : ℝ) * (m - (s % m : ℕ)) / (((s / m : ℕ) + 1) * ((s / m : ℕ) + 2) * (m + s)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith

/-- **The harmonic expression is exact if and only if `m` divides `s`.** -/
theorem avnValue_eq_harmonic_iff {m s : ℕ} (hm : 1 ≤ m) : avnValue m s = 2 * (m : ℝ) * s / (m + s) ↔ m ∣ s := by
  have h := avn_harmonic_sub (s := s) hm
  have h2 : ((s % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt s hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : (((s / m : ℕ) : ℝ) + 1) * ((s / m : ℕ) + 2) * (m + s) ≠ 0 := by positivity
  rw [Nat.dvd_iff_mod_eq_zero, eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left hd, mul_eq_zero, mul_eq_zero,
    or_iff_left (by linarith), or_iff_right two_ne_zero, Nat.cast_eq_zero]

/-- Two patients and three notes: the integer formula is `7/3`, and the harmonic expression is `12/5`. -/
theorem avnValue_two_three : avnValue 2 3 = 7 / 3 ∧ 2 * ((2 : ℕ) : ℝ) * (3 : ℕ) / ((2 : ℕ) + (3 : ℕ)) = 12 / 5 := by
  constructor <;> norm_num [avnValue, avnRatio]

/-- Five patients and twenty notes: the integer formula is `8`. -/
theorem avnValue_five_twenty : avnValue 5 20 = 8 := by norm_num [avnValue, avnRatio]

/-- The clinician values for `m = 5` patients, `s = 20` notes and the public divisor `r = 8`: `2 m C = 10 C`, `avnValue m s · C = 8 C` and
`s C / r = 2.5 C`. -/
theorem avn_example (C : ℝ) :
    2 * ((5 : ℕ) : ℝ) * C = 10 * C ∧ avnValue 5 20 * C = 8 * C ∧ ((20 : ℕ) : ℝ) * C / ((8 : ℕ) : ℝ) = 2.5 * C := by
  refine ⟨by norm_num, by rw [avnValue_five_twenty], by push_cast; ring⟩

/-- One note for each patient: the integer formula is `m`. -/
theorem avnValue_self {m : ℕ} (hm : 1 ≤ m) : avnValue m m = m := by
  simp [avnValue, avnRatio, Nat.div_self hm]
  norm_num

end Integer

/-! ### The model -/

section Model

variable {P K E : Type*}

/-- One clinical note: the patient, the clinician who wrote it, and its vector (for example a gradient or an embedding). -/
structure ClinNote (P K E : Type*) where
  /-- the patient of the note -/
  patient : P
  /-- the clinician who wrote the note -/
  clinician : K
  /-- the vector of the note, before clipping -/
  vec : E

variable [DecidableEq P] [DecidableEq K]

/-- The notes of patient `i`, in the order of the data set. A data set is a list of notes. -/
def avnAt (D : List (ClinNote P K E)) (i : P) : List (ClinNote P K E) := D.filter fun e => e.patient = i

/-- Removal of clinician `c`: all notes of `c` are deleted, and each other note stays. -/
def avnRemove (c : K) (D : List (ClinNote P K E)) : List (ClinNote P K E) := D.filter fun e => e.clinician ≠ c

/-- Zero-out of clinician `c`: the vector of each note of `c` becomes zero. The note stays, so no note count changes. -/
def avnZeroOut [Zero E] (c : K) (D : List (ClinNote P K E)) : List (ClinNote P K E) :=
  D.map fun e => if e.clinician = c then ⟨e.patient, e.clinician, 0⟩ else e

/-- The number of notes that clinician `c` wrote. -/
def avnNotes (c : K) (D : List (ClinNote P K E)) : ℕ := (D.filter fun e => e.clinician = c).length

/-- The number of patients for whom clinician `c` wrote at least one note. -/
def avnPatients (c : K) (D : List (ClinNote P K E)) : ℕ := ((D.filter fun e => e.clinician = c).map ClinNote.patient).toFinset.card

/-- The number of notes that clinician `c` wrote for patient `i`. -/
def avnCount (c : K) (D : List (ClinNote P K E)) (i : P) : ℕ := ((avnAt D i).filter fun e => e.clinician = c).length

/-- The number of notes of patient `i` that other clinicians wrote. -/
def avnRest (c : K) (D : List (ClinNote P K E)) (i : P) : ℕ := ((avnAt D i).filter fun e => e.clinician ≠ c).length

/-- Clinician `c` wrote exactly `s` notes, for exactly `m` different patients. -/
def AvnWrites (s m : ℕ) (c : K) (D : List (ClinNote P K E)) : Prop := avnNotes c D = s ∧ avnPatients c D = m

/-- The set of all changes `‖Q D - Q (R c D)‖` of the query `Q` when the data of clinician `c` are changed by the rule `R` (removal
or zero-out), over all data sets `D` and clinicians `c` with the property `H c D`. The norm is symmetric, so the set is the same for
the addition of a clinician. -/
def avnChanges [Norm E] [Sub E] (H : K → List (ClinNote P K E) → Prop)
    (R : K → List (ClinNote P K E) → List (ClinNote P K E)) (Q : List (ClinNote P K E) → E) : Set ℝ :=
  {v | ∃ c D, H c D ∧ v = ‖Q D - Q (R c D)‖}

section Query

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of `f x` over the vectors `x` of a list of notes. The mean of the empty list is `0`. -/
noncomputable def avnMean (f : E → E) (L : List (ClinNote P K E)) : E := (L.length : ℝ)⁻¹ • (L.map fun e => f e.vec).sum

variable [Fintype P]

/-- **Clip only the average.** The raw notes of each patient are averaged, the average is clipped to norm `C`, and the results are
added over the patients. -/
noncomputable def avnClipMean (C : ℝ) (D : List (ClinNote P K E)) : E := ∑ i, clip C (avnMean id (avnAt D i))

/-- **Clip each note, then average.** Each note is clipped to norm `C`, the clipped notes of each patient are averaged, and the
averages are added over the patients. -/
noncomputable def avnMeanClip (C : ℝ) (D : List (ClinNote P K E)) : E := ∑ i, avnMean (clip C) (avnAt D i)

/-- **Fixed divisor.** Each note is clipped to norm `C`. The sum of the clipped notes of each patient is divided by the public number
`r`, whatever the number of notes is. -/
noncomputable def avnFixed (r : ℕ) (C : ℝ) (D : List (ClinNote P K E)) : E :=
  ∑ i, (r : ℝ)⁻¹ • ((avnAt D i).map fun e => clip C e.vec).sum

/-- **Fixed divisor after a selection rule.** For each patient only the notes `1, …, r` in the order of the data set are used. The
selection runs again after a change of the data. -/
noncomputable def avnSelected (r : ℕ) (C : ℝ) (D : List (ClinNote P K E)) : E :=
  ∑ i, (r : ℝ)⁻¹ • (((avnAt D i).take r).map fun e => clip C e.vec).sum

end Query

/-! ### Counts -/

lemma avnAt_remove (c : K) (D : List (ClinNote P K E)) (i : P) :
    avnAt (avnRemove c D) i = (avnAt D i).filter fun e => e.clinician ≠ c := by
  simp only [avnAt, avnRemove, List.filter_filter]
  exact List.filter_congr fun e _ => Bool.and_comm _ _

lemma avnAt_zeroOut [Zero E] (c : K) (D : List (ClinNote P K E)) (i : P) :
    avnAt (avnZeroOut c D) i = avnZeroOut c (avnAt D i) := by
  simp only [avnAt, avnZeroOut, List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  simp only [Function.comp]
  split_ifs <;> rfl

lemma avnCount_add_rest (c : K) (D : List (ClinNote P K E)) (i : P) :
    avnCount c D i + avnRest c D i = (avnAt D i).length := by
  unfold avnCount avnRest
  induction avnAt D i with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.clinician = c <;> simp [h] at ih ⊢ <;> omega

/-- The notes of `c` are counted patient by patient. -/
lemma avnNotes_eq_sum [Fintype P] (c : K) (D : List (ClinNote P K E)) : avnNotes c D = ∑ i, avnCount c D i := by
  unfold avnNotes avnCount avnAt
  induction D with
  | nil => simp
  | cons e L ih =>
    have h1 : ∀ i, (((e :: L).filter fun e => e.patient = i).filter fun e => e.clinician = c).length
        = (if e.patient = i then (if e.clinician = c then 1 else 0) else 0)
          + ((L.filter fun e => e.patient = i).filter fun e => e.clinician = c).length := fun i => by
      by_cases h : e.patient = i <;> by_cases h' : e.clinician = c <;> simp [h, h', add_comm]
    simp_rw [h1, Finset.sum_add_distrib, ← ih]
    by_cases h' : e.clinician = c <;> simp [h', add_comm]

/-- The patients of `c` are the patients with a positive count. -/
lemma avnPatients_eq_card [Fintype P] (c : K) (D : List (ClinNote P K E)) :
    avnPatients c D = (Finset.univ.filter fun i => avnCount c D i ≠ 0).card := by
  unfold avnPatients avnCount avnAt
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  push Not
  exact ⟨fun ⟨e, ⟨h1, h2⟩, h3⟩ => ⟨e, ⟨h1, h3⟩, h2⟩, fun ⟨e, ⟨h1, h3⟩, h2⟩ => ⟨e, ⟨h1, h2⟩, h3⟩⟩

private lemma avn_filter_of_count {c : K} {D : List (ClinNote P K E)} {i : P} (h : avnCount c D i = 0) :
    ((avnAt D i).filter fun e => e.clinician ≠ c) = avnAt D i := by
  rw [avnCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  exact List.filter_eq_self.2 fun e he => by simpa using h e he

private lemma avn_sum_support [Fintype P] (c : K) (D : List (ClinNote P K E)) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (avnCount c D i) = ∑ i ∈ Finset.univ.filter (fun i => avnCount c D i ≠ 0), f (avnCount c D i) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : avnCount c D i = 0 <;> simp [h, hf]

private lemma avn_notes_support [Fintype P] (c : K) (D : List (ClinNote P K E)) :
    ∑ i ∈ Finset.univ.filter (fun i => avnCount c D i ≠ 0), avnCount c D i = avnNotes c D := by
  rw [avnNotes_eq_sum, Finset.sum_filter_ne_zero]

/-! ### Sums over lists -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq P] [NormedSpace ℝ E] in
private lemma avn_sum_split (c : K) (f : E → E) (L : List (ClinNote P K E)) :
    (L.map fun e => f e.vec).sum = ((L.filter fun e => e.clinician = c).map fun e => f e.vec).sum
      + ((L.filter fun e => e.clinician ≠ c).map fun e => f e.vec).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases h : e.clinician = c
    · simp [h] at ih ⊢; rw [ih, add_assoc]
    · simp [h] at ih ⊢; rw [ih, add_left_comm]

omit [DecidableEq P] [DecidableEq K] in
private lemma avn_norm_sum_le {C : ℝ} (hC : 0 ≤ C) (L : List (ClinNote P K E)) :
    ‖(L.map fun e => clip C e.vec).sum‖ ≤ L.length * C := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (clip C e.vec) (L.map fun e => clip C e.vec).sum, norm_clip_le hC e.vec]

omit [DecidableEq P] in
/-- The clipped sum after zero-out is the clipped sum of the notes of the other clinicians. -/
private lemma avn_sum_zeroOut (c : K) (C : ℝ) (L : List (ClinNote P K E)) :
    ((avnZeroOut c L).map fun e => clip C e.vec).sum
      = ((L.filter fun e => e.clinician ≠ c).map fun e => clip C e.vec).sum := by
  induction L with
  | nil => simp [avnZeroOut]
  | cons e L ih =>
    by_cases h : e.clinician = c
    · simp [avnZeroOut, h] at ih ⊢; exact ih
    · simp [avnZeroOut, h] at ih ⊢; exact ih

/-! ### Upper bounds -/

omit [NormedSpace ℝ E] in
private lemma avn_zeroOut_of_count {c : K} {D : List (ClinNote P K E)} {i : P} (h : avnCount c D i = 0) :
    avnZeroOut c (avnAt D i) = avnAt D i := by
  rw [avnCount, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  unfold avnZeroOut
  conv_rhs => rw [← List.map_id (avnAt D i)]
  refine List.map_congr_left fun e he => ?_
  have h1 : ¬ e.clinician = c := by simpa using h e he
  simp [h1]

/-- **The change of one mean.** `U` is a sum of `j` vectors of norm at most `C`, and `V` is a sum of `k` vectors of norm at most `C`.
The mean of all `j + k` vectors and the mean of the `k` remaining vectors differ by at most `2 j / (j + 1) · C`. For `k = 0` the
remaining mean is `0`. -/
theorem avn_mean_change_le {j k : ℕ} {C : ℝ} (hC : 0 ≤ C) {U V : E} (hU : ‖U‖ ≤ j * C) (hV : ‖V‖ ≤ k * C) :
    ‖((j + k : ℕ) : ℝ)⁻¹ • (U + V) - (k : ℝ)⁻¹ • V‖ ≤ avnRatio j * C := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : U = 0 := by simpa using hU
    simp [this]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : V = 0 := by simpa using hV
    simp only [h0, add_zero, smul_zero, sub_zero, norm_smul, norm_inv, Real.norm_natCast]
    calc (j : ℝ)⁻¹ * ‖U‖ ≤ (j : ℝ)⁻¹ * (j * C) := by gcongr
      _ = 1 * C := by field_simp
      _ ≤ avnRatio j * C := by
          gcongr
          rw [avnRatio, le_div_iff₀ (by positivity)]
          linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have e : ((j + k : ℕ) : ℝ)⁻¹ • (U + V) - (k : ℝ)⁻¹ • V
        = ((j : ℝ) + k)⁻¹ • U - ((j : ℝ) / (k * (j + k))) • V := by
      have : (k : ℝ)⁻¹ = ((j : ℝ) + k)⁻¹ + (j : ℝ) / (k * (j + k)) := by field_simp; ring
      rw [this, smul_add, add_smul]
      push_cast
      abel
    rw [e]
    calc ‖((j : ℝ) + k)⁻¹ • U - ((j : ℝ) / (k * (j + k))) • V‖
        ≤ ((j : ℝ) + k)⁻¹ * ‖U‖ + ((j : ℝ) / (k * (j + k))) * ‖V‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ ((j : ℝ) + k)⁻¹ * (j * C) + ((j : ℝ) / (k * (j + k))) * (k * C) := by gcongr
      _ = 2 * j / (j + k) * C := by field_simp; ring
      _ ≤ avnRatio j * C := by rw [avnRatio]; gcongr

variable [Fintype P]

/-- **Clip only the average, upper bound.** After removal of a clinician, the sum over the patients changes by at most `2 C` for each
patient of this clinician. The number of notes has no effect. -/
theorem avnClipMean_remove_le {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) :
    ‖avnClipMean C D - avnClipMean C (avnRemove c D)‖ ≤ 2 * avnPatients c D * C := by
  rw [avnClipMean, avnClipMean, ← Finset.sum_sub_distrib, avnPatients_eq_card, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [avnAt_remove]
  by_cases h : avnCount c D i = 0
  · rw [avn_filter_of_count h]; simp [h]
  · simpa [h] using norm_clip_sub_clip_le_two hC (avnMean id (avnAt D i)) _

/-- The same bound for zero-out. -/
theorem avnClipMean_zeroOut_le {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) :
    ‖avnClipMean C D - avnClipMean C (avnZeroOut c D)‖ ≤ 2 * avnPatients c D * C := by
  rw [avnClipMean, avnClipMean, ← Finset.sum_sub_distrib, avnPatients_eq_card, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [avnAt_zeroOut]
  by_cases h : avnCount c D i = 0
  · rw [avn_zeroOut_of_count h]; simp [h]
  · simpa [h] using norm_clip_sub_clip_le_two hC (avnMean id (avnAt D i)) _

/-- **Clip only the average, no surviving note.** If the removed clinician wrote every note of each of their patients, the change is at
most `C` for each patient. -/
theorem avnClipMean_remove_le_of_rest {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E))
    (h1 : ∀ i, avnCount c D i ≠ 0 → avnRest c D i = 0) :
    ‖avnClipMean C D - avnClipMean C (avnRemove c D)‖ ≤ avnPatients c D * C := by
  rw [avnClipMean, avnClipMean, ← Finset.sum_sub_distrib, avnPatients_eq_card, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [avnAt_remove]
  by_cases h : avnCount c D i = 0
  · rw [avn_filter_of_count h]; simp [h]
  · have h2 := h1 i h
    rw [avnRest, List.length_eq_zero_iff] at h2
    rw [h2]
    simpa [h, avnMean] using norm_clip_le hC (avnMean id (avnAt D i))

omit [Fintype P] in
/-- The change of the mean of the clipped notes of one patient. -/
private lemma avn_patient_change_le {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) (i : P) :
    ‖avnMean (clip C) (avnAt D i) - avnMean (clip C) (avnAt (avnRemove c D) i)‖ ≤ avnRatio (avnCount c D i) * C := by
  rw [avnAt_remove, avnMean, avnMean, avn_sum_split c, ← avnCount_add_rest c D i]
  exact avn_mean_change_le hC (avn_norm_sum_le hC _) (avn_norm_sum_le hC _)

/-- **Clip each note, then average, upper bound for given counts.** The change is at most the sum of `2 j / (j + 1) · C` over the
patients, where `j` is the number of notes of the removed clinician at the patient. -/
theorem avnMeanClip_remove_le_sum {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) :
    ‖avnMeanClip C D - avnMeanClip C (avnRemove c D)‖ ≤ (∑ i, avnRatio (avnCount c D i)) * C := by
  rw [avnMeanClip, avnMeanClip, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => avn_patient_change_le hC c D i

/-- **Clip each note, then average, upper bound.** If clinician `c` wrote at most `s` notes for at most `m` patients, the removal of `c`
changes the sum over the patients by at most `avnValue m s · C`. -/
theorem avnMeanClip_remove_le {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (c : K) (D : List (ClinNote P K E)) (hs : avnNotes c D ≤ s)
    (hm : avnPatients c D ≤ m) : ‖avnMeanClip C D - avnMeanClip C (avnRemove c D)‖ ≤ avnValue m s * C := by
  refine (avnMeanClip_remove_le_sum hC c D).trans (mul_le_mul_of_nonneg_right ?_ hC)
  rw [avn_sum_support c D _ avnRatio_zero]
  exact avn_sum_ratio_le_of_le _ _ (by rwa [← avnPatients_eq_card]) (by rwa [avn_notes_support])

omit [Fintype P] in
/-- The change of the mean of the clipped notes of one patient under zero-out: at most `j / (j + k) · C`, where `j` notes are from the
protected clinician and `k` notes are from other clinicians. -/
private lemma avn_patient_zeroOut_le {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) (i : P) :
    ‖avnMean (clip C) (avnAt D i) - avnMean (clip C) (avnAt (avnZeroOut c D) i)‖
      ≤ (avnCount c D i : ℝ) / (avnCount c D i + avnRest c D i) * C := by
  have hl : (avnZeroOut c (avnAt D i)).length = (avnAt D i).length := List.length_map _
  rw [avnAt_zeroOut, avnMean, avnMean, hl, avn_sum_zeroOut, avn_sum_split c, ← smul_sub, add_sub_cancel_right,
    ← avnCount_add_rest c D i, norm_smul, Real.norm_of_nonneg (by positivity)]
  push_cast
  calc _ ≤ ((avnCount c D i : ℝ) + avnRest c D i)⁻¹ * (avnCount c D i * C) := by
        gcongr; exact avn_norm_sum_le hC _
    _ = _ := by ring

/-- **Zero-out, upper bound.** With the original note counts as divisors, the zero-out of clinician `c` changes the sum of the patient
averages by at most `C` for each patient of `c`. -/
theorem avnMeanClip_zeroOut_le {C : ℝ} (hC : 0 ≤ C) (c : K) (D : List (ClinNote P K E)) :
    ‖avnMeanClip C D - avnMeanClip C (avnZeroOut c D)‖ ≤ avnPatients c D * C := by
  rw [avnMeanClip, avnMeanClip, ← Finset.sum_sub_distrib, avnPatients_eq_card, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => (avn_patient_zeroOut_le hC c D i).trans ?_
  by_cases h : avnCount c D i = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, ite_true]
    gcongr
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg (avnRest c D i) : (0 : ℝ) ≤ _)]) (by positivity)

/-- **Zero-out, upper bound with surviving notes.** If each patient of `c` also has a note from another clinician, the bound is half of
the bound for removal. -/
theorem avnMeanClip_zeroOut_le_of_rest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (c : K) (D : List (ClinNote P K E)) (hs : avnNotes c D ≤ s)
    (hm : avnPatients c D ≤ m) (h1 : ∀ i, avnCount c D i ≠ 0 → avnRest c D i ≠ 0) :
    ‖avnMeanClip C D - avnMeanClip C (avnZeroOut c D)‖ ≤ avnValue m s / 2 * C := by
  have h2 : ‖avnMeanClip C D - avnMeanClip C (avnZeroOut c D)‖ ≤ ∑ i, avnRatio (avnCount c D i) / 2 * C := by
    rw [avnMeanClip, avnMeanClip, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun i _ => (avn_patient_zeroOut_le hC c D i).trans (mul_le_mul_of_nonneg_right ?_ hC)
    by_cases h : avnCount c D i = 0
    · simp [h]
    · have : (1 : ℝ) ≤ avnRest c D i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (h1 i h)
      calc (avnCount c D i : ℝ) / (avnCount c D i + avnRest c D i) ≤ avnCount c D i / (avnCount c D i + 1) := by gcongr
        _ = avnRatio (avnCount c D i) / 2 := by rw [avnRatio]; ring
  refine h2.trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div, avn_sum_support c D _ avnRatio_zero]
  gcongr
  exact avn_sum_ratio_le_of_le _ _ (by rwa [← avnPatients_eq_card]) (by rwa [avn_notes_support])

/-- **Fixed divisor, clinician level, upper bound.** The change is at most `C / r` for each note of the clinician. -/
theorem avnFixed_remove_le {C : ℝ} (hC : 0 ≤ C) (r : ℕ) (c : K) (D : List (ClinNote P K E)) :
    ‖avnFixed r C D - avnFixed r C (avnRemove c D)‖ ≤ avnNotes c D * C / r := by
  rw [avnFixed, avnFixed, ← Finset.sum_sub_distrib, avnNotes_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [avnAt_remove, ← smul_sub, avn_sum_split c, add_sub_cancel_right, norm_smul, norm_inv, Real.norm_natCast,
    inv_mul_eq_div]
  gcongr
  exact avn_norm_sum_le hC _

omit [DecidableEq P] [Fintype P] in
/-- The change of the selected clipped sum of one patient: at most `2 C` for each removed note. -/
private lemma avn_take_change_le {C : ℝ} (hC : 0 ≤ C) (c : K) (L : List (ClinNote P K E)) : ∀ r : ℕ,
    ‖((L.take r).map fun e => clip C e.vec).sum
        - (((L.filter fun e => e.clinician ≠ c).take r).map fun e => clip C e.vec).sum‖
      ≤ (L.filter fun e => e.clinician = c).length * (2 * C) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    intro r
    cases r with
    | zero => simp; positivity
    | succ r =>
      by_cases h : e.clinician = c
      · -- the removed note leaves the sum, and at most one other note becomes eligible
        have h1 : ((e :: L).filter fun e => e.clinician ≠ c) = L.filter fun e => e.clinician ≠ c := by simp [h]
        have h2 : ((e :: L).filter fun e => e.clinician = c).length = (L.filter fun e => e.clinician = c).length + 1 := by
          simp [h]
        rw [h1, h2, List.take_succ_cons, List.map_cons, List.sum_cons, List.take_add_one]
        set M := L.filter fun e => e.clinician ≠ c
        have h3 : ‖((M[r]?.toList).map fun e => clip C e.vec).sum‖ ≤ C := by
          cases M[r]? with
          | none => simpa using hC
          | some x => simpa using norm_clip_le hC x.vec
        have h4 := ih r
        rw [List.map_append, List.sum_append]
        calc _ = ‖clip C e.vec + (((L.take r).map fun e => clip C e.vec).sum - ((M.take r).map fun e => clip C e.vec).sum)
                - ((M[r]?.toList).map fun e => clip C e.vec).sum‖ := by congr 1; abel
          _ ≤ C + (L.filter fun e => e.clinician = c).length * (2 * C) + C :=
              (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_clip_le hC _) h4)) h3)
          _ = _ := by push_cast; ring
      · have h1 : ((e :: L).filter fun e => e.clinician ≠ c) = e :: L.filter fun e => e.clinician ≠ c := by simp [h]
        have h2 : ((e :: L).filter fun e => e.clinician = c).length = (L.filter fun e => e.clinician = c).length := by
          simp [h]
        rw [h1, h2, List.take_succ_cons, List.take_succ_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          add_sub_add_left_eq_sub]
        exact ih r

/-- **Fixed divisor after a selection that runs again, upper bound.** The change is at most `2 C / r` for each note of the clinician. -/
theorem avnSelected_remove_le {C : ℝ} (hC : 0 ≤ C) (r : ℕ) (c : K) (D : List (ClinNote P K E)) :
    ‖avnSelected r C D - avnSelected r C (avnRemove c D)‖ ≤ 2 * avnNotes c D * C / r := by
  rw [avnSelected, avnSelected, ← Finset.sum_sub_distrib, avnNotes_eq_sum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [avnAt_remove, ← smul_sub, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((avn_take_change_le hC c _ r).trans (le_of_eq ?_)) (Nat.cast_nonneg r)
  rw [avnCount]; ring

/-! ### The data sets that attain the bounds -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Balanced counts: `s` notes for `m` patients, with `⌊s / m⌋` or `⌊s / m⌋ + 1` notes for each of these patients. -/
private lemma avn_exists_counts (P : Type*) [Fintype P] {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    ∃ j : P → ℕ, ∑ i, j i = s ∧ (Finset.univ.filter fun i => j i ≠ 0).card = m ∧
      (∀ i, j i ≠ 0 → j i = s / m ∨ j i = s / m + 1) ∧ ∀ r, s ≤ m * r → ∀ i, j i ≤ r := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (by simpa using hP)
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := s % m) (by rw [hS]; exact (Nat.mod_lt s hm).le)
  have ha : 1 ≤ s / m := (Nat.one_le_div_iff hm).2 hms
  have hsum := Nat.div_add_mod s m
  refine ⟨fun i => (if i ∈ S then s / m else 0) + if i ∈ B then 1 else 0, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    simp [hS, hB, hsum]
  · refine (congrArg Finset.card ?_).trans hS
    ext i
    by_cases h : i ∈ S
    · simp only [h, ite_true, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.ne_of_gt (Nat.add_pos_left ha _)
    · have : i ∉ B := fun h' => h (hBS h')
      simp [h, this]
  · intro i
    by_cases h : i ∈ S
    · by_cases h' : i ∈ B <;> simp [h, h']
    · have : i ∉ B := fun h' => h (hBS h')
      simp [h, this]
  · intro r hr i
    by_cases h' : i ∈ B
    · have h1 : 0 < s % m := hB ▸ Finset.card_pos.2 ⟨i, h'⟩
      have h2 : m * (s / m) < m * r := by omega
      have := Nat.lt_of_mul_lt_mul_left h2
      simp [h', hBS h']; omega
    · have h2 : s / m ≤ r := Nat.div_le_of_le_mul hr
      by_cases h : i ∈ S <;> simp [h, h', h2]

/-- The data set in which patient `i` has `j i` notes with the vector `u i` from clinician `c`, and then `k i` notes with the
vector `v i` from clinician `c'`. -/
private noncomputable def avnWit (c c' : K) (j k : P → ℕ) (u v : P → E) : List (ClinNote P K E) :=
  (Finset.univ : Finset P).toList.flatMap fun i =>
    List.replicate (j i) ⟨i, c, u i⟩ ++ List.replicate (k i) ⟨i, c', v i⟩

omit [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma avnAt_wit (c c' : K) (j k : P → ℕ) (u v : P → E) (i : P) :
    avnAt (avnWit c c' j k u v) i = List.replicate (j i) ⟨i, c, u i⟩ ++ List.replicate (k i) ⟨i, c', v i⟩ := by
  have key : ∀ L : List P, L.Nodup → avnAt (L.flatMap fun i =>
      List.replicate (j i) (⟨i, c, u i⟩ : ClinNote P K E) ++ List.replicate (k i) ⟨i, c', v i⟩) i
        = if i ∈ L then List.replicate (j i) ⟨i, c, u i⟩ ++ List.replicate (k i) ⟨i, c', v i⟩ else [] := by
    intro L
    induction L with
    | nil => intro _; simp [avnAt]
    | cons q L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      have ih' := ih hL.2
      unfold avnAt at ih' ⊢
      rw [List.flatMap_cons, List.filter_append, ih', List.filter_append, List.filter_replicate, List.filter_replicate]
      by_cases h : q = i
      · subst h; simp [hL.1]
      · have h' : i ≠ q := fun e => h e.symm
        simp [h, h']
  rw [avnWit, key _ (Finset.nodup_toList _), ite_eq_left (by simp)]

section Wit

variable {c c' : K} (hc : c' ≠ c) (j k : P → ℕ) (u v : P → E)
include hc

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma avnCount_wit (i : P) : avnCount c (avnWit c c' j k u v) i = j i := by
  rw [avnCount, avnAt_wit]; simp [List.filter_append, hc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma avnRest_wit (i : P) : avnRest c (avnWit c c' j k u v) i = k i := by
  rw [avnRest, avnAt_wit]; simp [List.filter_append, hc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma avnAt_remove_wit (i : P) :
    avnAt (avnRemove c (avnWit c c' j k u v)) i = List.replicate (k i) ⟨i, c', v i⟩ := by
  rw [avnAt_remove, avnAt_wit]; simp [List.filter_append, hc]

omit [NormedSpace ℝ E] in
private lemma avnAt_zeroOut_wit (i : P) : avnAt (avnZeroOut c (avnWit c c' j k u v)) i
    = List.replicate (j i) ⟨i, c, 0⟩ ++ List.replicate (k i) ⟨i, c', v i⟩ := by
  rw [avnAt_zeroOut, avnAt_wit]; simp [avnZeroOut, hc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma avnWrites_wit {s m : ℕ} (hs : ∑ i, j i = s) (hm : (Finset.univ.filter fun i => j i ≠ 0).card = m) :
    AvnWrites s m c (avnWit c c' j k u v) := by
  rw [AvnWrites, avnNotes_eq_sum, avnPatients_eq_card]
  simp_rw [avnCount_wit hc]
  exact ⟨hs, hm⟩

end Wit

omit [DecidableEq P] [DecidableEq K] [Fintype P] in
private lemma avn_mean_two (f : E → E) (j k : ℕ) (a b : ClinNote P K E) :
    avnMean f (List.replicate j a ++ List.replicate k b) = ((j : ℝ) + k)⁻¹ • ((j : ℝ) • f a.vec + (k : ℝ) • f b.vec) := by
  simp [avnMean, Nat.cast_smul_eq_nsmul]

omit [DecidableEq P] [DecidableEq K] [Fintype P] in
private lemma avn_mean_one (f : E → E) (k : ℕ) (b : ClinNote P K E) :
    avnMean f (List.replicate k b) = (k : ℝ)⁻¹ • (k : ℝ) • f b.vec := by
  simp [avnMean, Nat.cast_smul_eq_nsmul]

omit [DecidableEq P] in
/-- Aligned changes add up. -/
private lemma avn_norm_aligned {e : E} (he : ‖e‖ = 1) (g g' : P → E) (t : P → ℝ) (ht : ∀ i, 0 ≤ t i)
    (h : ∀ i, g i - g' i = t i • e) : ‖∑ i, g i - ∑ i, g' i‖ = ∑ i, t i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_smul, norm_smul, he, mul_one,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => ht i)]

private lemma avn_clip_smul {C : ℝ} (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) : clip C (C • e) = C • e :=
  clip_of_norm_le (by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hC])

private lemma avn_clip_neg_smul {C : ℝ} (hC : 0 ≤ C) {e : E} (he : ‖e‖ = 1) : clip C (-(C • e)) = -(C • e) :=
  clip_of_norm_le (by rw [norm_neg, norm_smul, he, mul_one, Real.norm_of_nonneg hC])

omit [DecidableEq P] in
private lemma avn_sum_ite_card (j : P → ℕ) {m : ℕ} (hm : (Finset.univ.filter fun i => j i ≠ 0).card = m) (x : ℝ) :
    ∑ i, (if j i = 0 then 0 else x) = m * x := by
  have : ∀ i, (if j i = 0 then 0 else x) = if j i ≠ 0 then x else 0 := fun i => by by_cases h : j i = 0 <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_filter, Finset.sum_const, hm, nsmul_eq_mul]

/-! ### The exact values -/

variable [Nontrivial E] [Nontrivial K]

/-- **Clip only the average: the exact clinician-level sensitivity is `2 m C`.** The largest change over all data sets in which one
clinician wrote exactly `s` notes for exactly `m` patients (`1 ≤ m ≤ s`), after the removal of this clinician. The value does not depend on
`s`. The raw notes have no norm bound. The value is attained. -/
theorem avnClipMean_remove_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnClipMean C)) (2 * m * C) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, -⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun i => if j i = 0 then 0 else 1) (fun i => (((j i : ℝ) + 2) / j i * C) • e)
      (fun _ => -(C • e)), avnWrites_wit hc.symm _ _ _ _ h1 h2, ?_⟩
    rw [avnClipMean, avnClipMean, avn_norm_aligned he _ _ (fun i => if j i = 0 then 0 else 2 * C)
      (fun i => by split_ifs <;> positivity), avn_sum_ite_card j h2]
    · ring
    · intro i
      rw [avnAt_wit, avnAt_remove_wit hc.symm, avn_mean_two, avn_mean_one]
      by_cases h : j i = 0
      · simp [h]
      · have hj : (0 : ℝ) < j i := by exact_mod_cast Nat.pos_of_ne_zero h
        have e1 : ((j i : ℝ) + 1)⁻¹ • ((j i : ℝ) • (((j i : ℝ) + 2) / j i * C) • e + (1 : ℝ) • -(C • e)) = C • e := by
          rw [one_smul, ← neg_smul, smul_smul, ← add_smul, smul_smul]
          congr 1
          field_simp
          ring
        simp only [h, ite_false, id, Nat.cast_one, inv_one, one_smul] at e1 ⊢
        rw [e1, avn_clip_smul hC he, avn_clip_neg_smul hC he, sub_neg_eq_add, ← two_smul ℝ (C • e), smul_smul]
  · rintro _ ⟨c, D, ⟨-, h⟩, rfl⟩
    rw [← h]
    exact avnClipMean_remove_le hC c D

/-- **Clip each note, then average, for given counts.** Over all data sets in which clinician `c` wrote `j i` notes for patient `i`, the
largest change after the removal of `c` is the sum of `2 j / (j + 1) · C` over the patients. The value is attained. -/
theorem avnMeanClip_counts_isGreatest {C : ℝ} (hC : 0 ≤ C) (c : K) (j : P → ℕ) :
    IsGreatest (avnChanges (E := E) (fun c₁ D => c₁ = c ∧ ∀ i, avnCount c D i = j i) avnRemove (avnMeanClip C))
      ((∑ i, avnRatio (j i)) * C) := by
  constructor
  · obtain ⟨c', hc⟩ := exists_ne c
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    refine ⟨c, avnWit c c' j (fun i => if j i = 0 then 0 else 1) (fun _ => C • e) (fun _ => -(C • e)),
      ⟨rfl, avnCount_wit hc _ _ _ _⟩, ?_⟩
    rw [avnMeanClip, avnMeanClip, avn_norm_aligned he _ _ (fun i => avnRatio (j i) * C)
      (fun i => mul_nonneg (avnRatio_nonneg _) hC), Finset.sum_mul]
    intro i
    rw [avnAt_wit, avnAt_remove_wit hc, avn_mean_two, avn_mean_one, avn_clip_smul hC he, avn_clip_neg_smul hC he]
    by_cases h : j i = 0
    · simp [h]
    · simp only [h, ite_false, Nat.cast_one, inv_one, one_smul, avnRatio]
      rw [← neg_smul, smul_smul, ← add_smul, smul_smul, ← sub_smul]
      congr 1
      field_simp
      ring
  · rintro _ ⟨_, D, ⟨rfl, h⟩, rfl⟩
    simp_rw [← h]
    exact avnMeanClip_remove_le_sum hC _ D

private lemma avn_mem_value {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    avnValue m s * C ∈ avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnMeanClip C) := by
  obtain ⟨j, h1, h2, h3, -⟩ := avn_exists_counts P hm hms hP
  obtain ⟨c, -⟩ := exists_pair_ne K
  obtain ⟨c₁, D, ⟨rfl, h4⟩, h5⟩ := (avnMeanClip_counts_isGreatest (E := E) hC c j).1
  refine ⟨c₁, D, ⟨?_, ?_⟩, ?_⟩
  · rw [avnNotes_eq_sum, ← h1]; exact Finset.sum_congr rfl fun i _ => h4 i
  · rw [avnPatients_eq_card, ← h2]; simp_rw [h4]
  · rw [← h5]
    congr 1
    have h6 : ∑ i ∈ Finset.univ.filter (fun i => j i ≠ 0), j i = s := by rw [Finset.sum_filter_ne_zero, h1]
    have h7 := avn_sum_ratio_eq_iff (Finset.univ.filter fun i => j i ≠ 0) j
    rw [h6, h2] at h7
    rw [← h7.2 fun i hi => h3 i (Finset.mem_filter.1 hi).2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j i = 0 <;> simp [h]

/-- **Clip each note, then average: the exact clinician-level sensitivity.** With `a = ⌊s / m⌋` and `b = s - m a`, the largest change
over all data sets in which one clinician wrote exactly `s` notes for exactly `m` patients (`1 ≤ m ≤ s`) is
`C [(m - b) 2 a / (a + 1) + b 2 (a + 1) / (a + 2)]`. The value is attained. -/
theorem avnMeanClip_remove_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnMeanClip C)) (avnValue m s * C) := by
  refine ⟨avn_mem_value hC hm hms hP, ?_⟩
  rintro _ ⟨c, D, ⟨h1, h2⟩, rfl⟩
  exact avnMeanClip_remove_le hC c D h1.le h2.le

/-- **The same value for public upper limits.** Over all data sets in which one clinician wrote at most `s` notes for at most `m`
patients, the largest change is also `avnValue m s · C`, for each `m ≥ 1` and each `s ≥ 0`. (For `s < m` the value is `s C`, see
`avnValue_of_lt`.) -/
theorem avnMeanClip_remove_atMost_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (fun (c : K) (D : List (ClinNote P K E)) => avnNotes c D ≤ s ∧ avnPatients c D ≤ m) avnRemove
      (avnMeanClip C)) (avnValue m s * C) := by
  constructor
  · rcases le_or_gt m s with hms | hms
    · obtain ⟨c, D, ⟨h1, h2⟩, h3⟩ := avn_mem_value (P := P) (K := K) (E := E) hC hm hms hP
      exact ⟨c, D, ⟨h1.le, h2.le⟩, h3⟩
    · have e : avnValue m s = s := by simp [avnValue, avnRatio, Nat.div_eq_of_lt hms, Nat.mod_eq_of_lt hms]; norm_num
      rw [e]
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · obtain ⟨c, -⟩ := exists_pair_ne K
        exact ⟨c, [], by simp [avnNotes, avnPatients], by simp [avnRemove]⟩
      · obtain ⟨c, D, ⟨h1, h2⟩, h3⟩ := avn_mem_value (P := P) (K := K) (E := E) hC hs le_rfl (hms.le.trans hP)
        rw [avnValue_self hs] at h3
        exact ⟨c, D, ⟨h1.le, h2.le.trans hms.le⟩, h3⟩
  · rintro _ ⟨c, D, ⟨h1, h2⟩, rfl⟩
    exact avnMeanClip_remove_le hC c D h1 h2

/-- **The harmonic expression is an upper bound, and it is attained exactly when `m` divides `s`.** For `C > 0` and `1 ≤ m ≤ s`, each
change is at most `2 m s / (m + s) · C`, and some data set reaches this number if and only if `m ∣ s`. -/
theorem avnMeanClip_harmonic {C : ℝ} (hC : 0 < C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    2 * (m : ℝ) * s / (m + s) * C ∈ upperBounds (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnMeanClip C)) ∧
      (2 * (m : ℝ) * s / (m + s) * C ∈ avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnMeanClip C) ↔ m ∣ s) := by
  have h := avnMeanClip_remove_isGreatest (P := P) (K := K) (E := E) hC.le hm hms hP
  have h1 := mul_le_mul_of_nonneg_right (avnValue_le_harmonic (s := s) hm) hC.le
  refine ⟨fun v hv => (h.2 hv).trans h1, fun h2 => ?_, fun h2 => ?_⟩
  · exact (avnValue_eq_harmonic_iff hm).1 (le_antisymm (avnValue_le_harmonic hm) (le_of_mul_le_mul_right (h.2 h2) hC))
  · rw [← (avnValue_eq_harmonic_iff hm).2 h2]; exact h.1

/-- Two patients, three notes, `C = 1`: the exact sensitivity is `7/3`. The harmonic expression `12/5` is larger. -/
theorem avnMeanClip_two_three (hP : 2 ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) 3 2) avnRemove (avnMeanClip 1)) (7 / 3) ∧
      (7 / 3 : ℝ) < 2 * (2 : ℕ) * (3 : ℕ) / ((2 : ℕ) + (3 : ℕ)) := by
  have h := avnMeanClip_remove_isGreatest (P := P) (K := K) (E := E) (C := 1) zero_le_one (m := 2) (s := 3) (by norm_num)
    (by norm_num) hP
  rw [avnValue_two_three.1, mul_one] at h
  exact ⟨h, by norm_num⟩

omit [Nontrivial E] [Nontrivial K] in
/-- **Only balanced counts attain the bound.** Let `C > 0`. If the change is equal to the bound, then clinician `c` wrote `⌊s / m⌋` or
`⌊s / m⌋ + 1` notes for each of the `m` patients. The converse is not true: the note vectors must also attain the bound. -/
theorem avnMeanClip_eq_imp_balanced {C : ℝ} (hC : 0 < C) {m s : ℕ} (c : K) (D : List (ClinNote P K E)) (hD : AvnWrites s m c D)
    (h : ‖avnMeanClip C D - avnMeanClip C (avnRemove c D)‖ = avnValue m s * C) (i : P) (hi : avnCount c D i ≠ 0) :
    avnCount c D i = s / m ∨ avnCount c D i = s / m + 1 := by
  have h1 := avnMeanClip_remove_le_sum hC.le c D
  rw [h, avn_sum_support c D _ avnRatio_zero] at h1
  have h2 := le_of_mul_le_mul_right h1 hC
  have h3 := avn_sum_ratio_eq_iff (Finset.univ.filter fun i => avnCount c D i ≠ 0) (avnCount c D)
  have h4 := avn_sum_ratio_le (Finset.univ.filter fun i => avnCount c D i ≠ 0) (avnCount c D)
  rw [avn_notes_support, ← avnPatients_eq_card, hD.1, hD.2] at h3 h4
  exact h3.1 (le_antisymm h4 h2) i (by simpa using hi)

/-! ### Zero-out -/

/-- **Zero-out: the exact sensitivity is `m C`.** Each note is clipped, each patient keeps the original number of notes as the divisor,
and the vectors of the protected clinician are replaced by zero. The value is attained by data in which the protected clinician wrote
every note of the `m` patients. -/
theorem avnMeanClip_zeroOut_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnZeroOut (avnMeanClip C)) (m * C) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, -⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun _ => 0) (fun _ => C • e) (fun _ => 0), avnWrites_wit hc.symm _ _ _ _ h1 h2, ?_⟩
    rw [avnMeanClip, avnMeanClip, avn_norm_aligned he _ _ (fun i => if j i = 0 then 0 else C)
      (fun i => by split_ifs <;> positivity), avn_sum_ite_card j h2]
    intro i
    rw [avnAt_wit, avnAt_zeroOut_wit hc.symm, avn_mean_two, avn_mean_two, avn_clip_smul hC he]
    by_cases h : j i = 0
    · simp [h]
    · simp [h, smul_smul]
  · rintro _ ⟨c, D, ⟨-, h⟩, rfl⟩
    rw [← h]
    exact avnMeanClip_zeroOut_le hC c D

/-- **Zero-out with a surviving note at each patient: the exact value is half of the value for removal.** The data sets are restricted
to those in which each patient of the protected clinician also has a note from another clinician. The vector of this note can be zero. -/
theorem avnMeanClip_zeroOut_isGreatest_of_rest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (fun (c : K) (D : List (ClinNote P K E)) => AvnWrites s m c D ∧
      ∀ i, avnCount c D i ≠ 0 → avnRest c D i ≠ 0) avnZeroOut (avnMeanClip C)) (avnValue m s / 2 * C) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, h3, -⟩ := avn_exists_counts P hm hms hP
    have hW := avnWrites_wit hc.symm j (fun _ => 1) (fun _ => C • e) (fun _ => 0) h1 h2
    refine ⟨c, avnWit c c' j (fun _ => 1) (fun _ => C • e) (fun _ => 0), ⟨hW, fun i _ => ?_⟩, ?_⟩
    · rw [avnRest_wit hc.symm]; exact one_ne_zero
    rw [avnMeanClip, avnMeanClip, avn_norm_aligned he _ _ (fun i => avnRatio (j i) / 2 * C)
      (fun i => mul_nonneg (div_nonneg (avnRatio_nonneg _) zero_le_two) hC)]
    · have h6 : ∑ i ∈ Finset.univ.filter (fun i => j i ≠ 0), j i = s := by rw [Finset.sum_filter_ne_zero, h1]
      have h7 := avn_sum_ratio_eq_iff (Finset.univ.filter fun i => j i ≠ 0) j
      rw [h6, h2] at h7
      rw [← Finset.sum_mul, ← Finset.sum_div, ← h7.2 fun i hi => h3 i (Finset.mem_filter.1 hi).2, Finset.sum_filter]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : j i = 0 <;> simp [h]
    · intro i
      rw [avnAt_wit, avnAt_zeroOut_wit hc.symm, avn_mean_two, avn_mean_two, avn_clip_smul hC he]
      simp only [clip_zero, smul_zero, add_zero, sub_zero, smul_smul, Nat.cast_one, avnRatio]
      congr 1
      field_simp
  · rintro _ ⟨c, D, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact avnMeanClip_zeroOut_le_of_rest hC c D h1.le h2.le h3

/-- **Clip only the average, no surviving note: the exact value is `m C`.** The data sets are restricted to those in which the removed
clinician wrote every note of each of their patients. -/
theorem avnClipMean_remove_isGreatest_of_rest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (fun (c : K) (D : List (ClinNote P K E)) => AvnWrites s m c D ∧
      ∀ i, avnCount c D i ≠ 0 → avnRest c D i = 0) avnRemove (avnClipMean C)) (m * C) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, -⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun _ => 0) (fun _ => C • e) (fun _ => 0), ⟨avnWrites_wit hc.symm _ _ _ _ h1 h2, fun i _ => ?_⟩, ?_⟩
    · rw [avnRest_wit hc.symm]
    rw [avnClipMean, avnClipMean, avn_norm_aligned he _ _ (fun i => if j i = 0 then 0 else C)
      (fun i => by split_ifs <;> positivity), avn_sum_ite_card j h2]
    intro i
    rw [avnAt_wit, avnAt_remove_wit hc.symm, avn_mean_two, avn_mean_one]
    by_cases h : j i = 0
    · simp [h]
    · have hj : (j i : ℝ) ≠ 0 := by exact_mod_cast h
      simp [h, inv_smul_smul₀ hj, avn_clip_smul hC he]
  · rintro _ ⟨c, D, ⟨⟨-, h⟩, h3⟩, rfl⟩
    rw [← h]
    exact avnClipMean_remove_le_of_rest hC c D h3

/-- **If only the average is clipped, zero-out does not help**: the exact sensitivity is `2 m C`, as for removal. -/
theorem avnClipMean_zeroOut_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnZeroOut (avnClipMean C)) (2 * m * C) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, -⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun i => if j i = 0 then 0 else 1) (fun i => (2 * ((j i : ℝ) + 1) / j i * C) • e)
      (fun i => (-((j i : ℝ) + 1) * C) • e), avnWrites_wit hc.symm _ _ _ _ h1 h2, ?_⟩
    rw [avnClipMean, avnClipMean, avn_norm_aligned he _ _ (fun i => if j i = 0 then 0 else 2 * C)
      (fun i => by split_ifs <;> positivity), avn_sum_ite_card j h2]
    · ring
    · intro i
      rw [avnAt_wit, avnAt_zeroOut_wit hc.symm, avn_mean_two, avn_mean_two]
      by_cases h : j i = 0
      · simp [h]
      · have hj : (0 : ℝ) < j i := by exact_mod_cast Nat.pos_of_ne_zero h
        have e1 : ((j i : ℝ) + 1)⁻¹ • ((j i : ℝ) • (2 * ((j i : ℝ) + 1) / j i * C) • e + (1 : ℝ) • (-((j i : ℝ) + 1) * C) • e)
            = C • e := by
          rw [one_smul, smul_smul, ← add_smul, smul_smul]
          congr 1
          field_simp
          ring
        have e2 : ((j i : ℝ) + 1)⁻¹ • ((j i : ℝ) • (0 : E) + (1 : ℝ) • (-((j i : ℝ) + 1) * C) • e) = -(C • e) := by
          rw [one_smul, smul_zero, zero_add, smul_smul, ← neg_smul]
          congr 1
          field_simp
        simp only [h, ite_false, id, Nat.cast_one] at e1 e2 ⊢
        rw [e1, e2, avn_clip_smul hC he, avn_clip_neg_smul hC he, sub_neg_eq_add, ← two_smul ℝ (C • e), smul_smul]
  · rintro _ ⟨c, D, ⟨-, h⟩, rfl⟩
    rw [← h]
    exact avnClipMean_zeroOut_le hC c D

/-! ### A fixed public divisor -/

/-- The promise on the raw data: each patient has at most `r` notes. -/
def AvnCap (r : ℕ) (D : List (ClinNote P K E)) : Prop := ∀ i, (avnAt D i).length ≤ r

omit [DecidableEq P] [DecidableEq K] [Fintype P] [Nontrivial E] [Nontrivial K] in
private lemma avn_sum_replicate (C : ℝ) (j : ℕ) (a : ClinNote P K E) :
    ((List.replicate j a).map fun e => clip C e.vec).sum = (j : ℝ) • clip C a.vec := by
  simp [Nat.cast_smul_eq_nsmul]

/-- **Fixed divisor, clinician level: the exact sensitivity is `s C / r`**, for exact counts `1 ≤ m ≤ s ≤ m r`. The data sets satisfy the
promise of at most `r` notes for each patient. The condition `s ≤ m r` is necessary for the existence of such data. -/
theorem avnFixed_clinician_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s r : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hsr : s ≤ m * r)
    (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (fun (c : K) (D : List (ClinNote P K E)) => AvnWrites s m c D ∧ AvnCap r D) avnRemove (avnFixed r C))
      (s * C / r) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, h4⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun _ => 0) (fun _ => C • e) (fun _ => 0), ⟨avnWrites_wit hc.symm _ _ _ _ h1 h2, fun i => ?_⟩, ?_⟩
    · rw [avnAt_wit]; simpa using h4 r hsr i
    rw [avnFixed, avnFixed, avn_norm_aligned he _ _ (fun i => (j i : ℝ) * C / r) (fun i => by positivity), ← Finset.sum_div,
      ← Finset.sum_mul, ← h1, Nat.cast_sum]
    intro i
    rw [avnAt_wit, avnAt_remove_wit hc.symm, List.map_append, List.sum_append, avn_sum_replicate, avn_sum_replicate,
      avn_clip_smul hC he]
    simp only [Nat.cast_zero, zero_smul, add_zero, smul_zero, sub_zero, smul_smul]
    congr 1
    ring
  · rintro _ ⟨c, D, ⟨⟨h, -⟩, -⟩, rfl⟩
    rw [← h]
    exact avnFixed_remove_le hC r c D

omit [DecidableEq K] in
/-- **Fixed divisor, patient level: the exact sensitivity is `C`.** All notes of one patient are removed, under the promise of at most
`r ≥ 1` notes for each patient. -/
theorem avnFixed_patient_isGreatest [Nonempty P] {C : ℝ} (hC : 0 ≤ C) {r : ℕ} (hr : 1 ≤ r) :
    IsGreatest {v : ℝ | ∃ (i : P) (D : List (ClinNote P K E)), AvnCap r D ∧
      v = ‖avnFixed r C D - avnFixed r C (D.filter fun e => e.patient ≠ i)‖} C := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h0 : ∀ (i q : P) (D : List (ClinNote P K E)), avnAt (D.filter fun e => e.patient ≠ i) q = if q = i then [] else avnAt D q := by
    intro i q D
    simp only [avnAt, List.filter_filter]
    split_ifs with h
    · subst h; simp
    · refine List.filter_congr fun e _ => ?_
      by_cases h' : e.patient = q
      · subst h'; simp [h]
      · simp [h']
  have h1 : ∀ (i : P) (D : List (ClinNote P K E)), avnFixed r C D - avnFixed r C (D.filter fun e => e.patient ≠ i)
      = (r : ℝ)⁻¹ • ((avnAt D i).map fun e => clip C e.vec).sum := by
    intro i D
    rw [avnFixed, avnFixed, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [h0]; simp
    · intro q _ hq; rw [h0, ite_eq_right hq, sub_self]
    · simp
  constructor
  · obtain ⟨i⟩ := ‹Nonempty P›
    obtain ⟨c, -⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have h2 : ∀ q, avnAt (List.replicate r (⟨i, c, C • e⟩ : ClinNote P K E)) q = if i = q then List.replicate r ⟨i, c, C • e⟩ else [] :=
      fun q => by simp [avnAt, List.filter_replicate]
    refine ⟨i, List.replicate r ⟨i, c, C • e⟩, fun q => ?_, ?_⟩
    · rw [h2]; split_ifs <;> simp
    · rw [h1, h2, ite_eq_left rfl, avn_sum_replicate, avn_clip_smul hC he, inv_smul_smul₀ hr'.ne', norm_smul, he, mul_one,
        Real.norm_of_nonneg hC]
  · rintro _ ⟨i, D, hD, rfl⟩
    rw [h1, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hr']
    refine (avn_norm_sum_le hC _).trans ?_
    gcongr
    exact hD i

omit [DecidableEq K] in
/-- **Fixed divisor, note level: the exact sensitivity is `C / r`.** One note is removed, under the promise of at most `r ≥ 1` notes for
each patient. -/
theorem avnFixed_note_isGreatest [Nonempty P] {C : ℝ} (hC : 0 ≤ C) {r : ℕ} (hr : 1 ≤ r) :
    IsGreatest {v : ℝ | ∃ (L₁ L₂ : List (ClinNote P K E)) (x : ClinNote P K E), AvnCap r (L₁ ++ x :: L₂) ∧
      v = ‖avnFixed r C (L₁ ++ x :: L₂) - avnFixed r C (L₁ ++ L₂)‖} (C / r) := by
  have h1 : ∀ (L₁ L₂ : List (ClinNote P K E)) (x : ClinNote P K E),
      avnFixed r C (L₁ ++ x :: L₂) - avnFixed r C (L₁ ++ L₂) = (r : ℝ)⁻¹ • clip C x.vec := by
    intro L₁ L₂ x
    rw [avnFixed, avnFixed, ← Finset.sum_sub_distrib, Finset.sum_eq_single x.patient]
    · rw [← smul_sub]
      congr 1
      simp only [avnAt, List.filter_append, List.filter_cons, decide_true, ite_true, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons]
      abel
    · intro q _ hq
      have : ¬ x.patient = q := fun h => hq h.symm
      simp [avnAt, List.filter_append, this]
    · simp
  constructor
  · obtain ⟨i⟩ := ‹Nonempty P›
    obtain ⟨c, -⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    refine ⟨[], [], ⟨i, c, C • e⟩, fun q => (List.length_filter_le _ _).trans (by simpa using hr), ?_⟩
    rw [h1, avn_clip_smul hC he, norm_smul, norm_smul, he, mul_one, Real.norm_of_nonneg hC, norm_inv, Real.norm_natCast, inv_mul_eq_div]
  · rintro _ ⟨L₁, L₂, x, -, rfl⟩
    rw [h1, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
    gcongr
    exact norm_clip_le hC _

/-- **A selection rule that runs again doubles the sensitivity.** For each patient the notes `1, …, r` are selected, and the raw data have
no limit on the number of notes. After the removal of a clinician other notes become eligible. The exact clinician-level sensitivity is
then `2 s C / r` for `1 ≤ m ≤ s ≤ m r`. Under the promise `AvnCap r` on the raw counts it is `s C / r` (`avnFixed_clinician_isGreatest`). -/
theorem avnSelected_isGreatest {C : ℝ} (hC : 0 ≤ C) {m s r : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hsr : s ≤ m * r)
    (hP : m ≤ Fintype.card P) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) s m) avnRemove (avnSelected r C)) (2 * s * C / r) := by
  constructor
  · obtain ⟨c, c', hc⟩ := exists_pair_ne K
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    obtain ⟨j, h1, h2, -, h4⟩ := avn_exists_counts P hm hms hP
    refine ⟨c, avnWit c c' j (fun _ => r) (fun _ => C • e) (fun _ => -(C • e)), avnWrites_wit hc.symm _ _ _ _ h1 h2, ?_⟩
    rw [avnSelected, avnSelected, avn_norm_aligned he _ _ (fun i => 2 * (j i : ℝ) * C / r) (fun i => by positivity),
      ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← h1, Nat.cast_sum]
    intro i
    have h5 := h4 r hsr i
    rw [avnAt_wit, avnAt_remove_wit hc.symm, List.take_append, List.take_replicate, List.take_replicate, List.take_replicate,
      List.length_replicate, min_eq_right h5, min_eq_left (Nat.sub_le r _), min_self, List.map_append, List.sum_append,
      avn_sum_replicate, avn_sum_replicate, avn_sum_replicate, avn_clip_smul hC he, avn_clip_neg_smul hC he, Nat.cast_sub h5,
      ← smul_sub, ← neg_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  · rintro _ ⟨c, D, ⟨h, -⟩, rfl⟩
    rw [← h]
    exact avnSelected_remove_le hC r c D

/-- The case `r = s = m = 1` of the selection rule: the exact clinician value is `2 C`. Under the promise `AvnCap 1` it is `C`
(`avnFixed_clinician_isGreatest`). -/
theorem avnSelected_one [Nonempty P] {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest (avnChanges (AvnWrites (P := P) (K := K) (E := E) 1 1) avnRemove (avnSelected 1 C)) (2 * C) := by
  simpa using avnSelected_isGreatest (P := P) (K := K) (E := E) hC (m := 1) (s := 1) (r := 1) le_rfl le_rfl (by norm_num)
    Fintype.card_pos

/-! ### The Gaussian mechanism at clinician level -/

/-- Clinician adjacency for public limits: the two data sets differ by the addition or the removal of all notes of one clinician, who
wrote at most `s` notes for at most `m` patients. -/
def AvnAdj (s m : ℕ) (D D' : List (ClinNote P K E)) : Prop :=
  ∃ c : K, (avnNotes c D ≤ s ∧ avnPatients c D ≤ m ∧ D' = avnRemove c D) ∨
    (avnNotes c D' ≤ s ∧ avnPatients c D' ≤ m ∧ D = avnRemove c D')

omit [Nontrivial E] [Nontrivial K] in
/-- The sensitivity statement for `avnMeanClip` in the form of the library (`Sens`), for addition and removal. -/
theorem avnMeanClip_sens {C : ℝ} (hC : 0 ≤ C) (s m : ℕ) :
    Sens (AvnAdj (P := P) (K := K) (E := E) s m) (avnValue m s * C) (avnMeanClip C) := by
  rintro D D' ⟨c, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
  · rw [dist_eq_norm]; exact avnMeanClip_remove_le hC c D h1 h2
  · rw [dist_comm, dist_eq_norm]; exact avnMeanClip_remove_le hC c D' h1 h2

omit [Nontrivial E] [Nontrivial K] in
/-- The sensitivity statement for `avnClipMean` in the form of the library (`Sens`), for addition and removal. -/
theorem avnClipMean_sens {C : ℝ} (hC : 0 ≤ C) (s m : ℕ) :
    Sens (AvnAdj (P := P) (K := K) (E := E) s m) (2 * m * C) (avnClipMean C) := by
  have h : ∀ (c : K) (D : List (ClinNote P K E)), avnPatients c D ≤ m →
      ‖avnClipMean C D - avnClipMean C (avnRemove c D)‖ ≤ 2 * m * C := fun c D h =>
    (avnClipMean_remove_le hC c D).trans (by gcongr)
  rintro D D' ⟨c, ⟨-, h2, rfl⟩ | ⟨-, h2, rfl⟩⟩
  · rw [dist_eq_norm]; exact h c D h2
  · rw [dist_comm, dist_eq_norm]; exact h c D' h2

end Model

section Gaussian

open MeasureTheory

variable {P K E : Type*} [DecidableEq P] [DecidableEq K] [Fintype P] [Nontrivial K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **One noisy release, clip each note and then average.** The sum of the patient averages plus `N(0, σ² I)` is `μ`-GDP for one
clinician with at most `s` notes for at most `m` patients if and only if `avnValue m s · C / σ ≤ μ`. The assumptions are `C, σ > 0` and
`m, s ≥ 1`. The adjacency `AvnAdj` has public upper limits, and it permits addition and removal. (GDP: Gaussian differential privacy.) -/
theorem avnMeanClip_gaussian_gdp_iff {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hP : m ≤ Fintype.card P) {μ : ℝ} :
    DP (AvnAdj (P := P) (K := K) (E := E) s m) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (avnMeanClip C)) ↔
      avnValue m s * C / σ ≤ μ := by
  have hv : 0 < avnValue m s := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    rw [avnValue_eq']; positivity
  refine gaussian_mechanism_gdp_iff hσ (mul_pos hv hC) (avnMeanClip_sens hC.le s m) ?_
  obtain ⟨c, D, ⟨h1, h2⟩, h3⟩ := (avnMeanClip_remove_atMost_isGreatest (P := P) (K := K) (E := E) hC.le (s := s) hm hP).1
  exact ⟨D, avnRemove c D, ⟨c, Or.inl ⟨h1, h2, rfl⟩⟩, by rw [dist_eq_norm, h3]⟩

/-- **One noisy release, clip only the average.** The noisy sum is `μ`-GDP for one clinician with at most `s` notes for at most `m`
patients (`1 ≤ m ≤ s`) if and only if `2 m C / σ ≤ μ`. The assumptions are `C, σ > 0`. The adjacency is again `AvnAdj`. -/
theorem avnClipMean_gaussian_gdp_iff {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C) {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s)
    (hP : m ≤ Fintype.card P) {μ : ℝ} :
    DP (AvnAdj (P := P) (K := K) (E := E) s m) (Curve.gdp μ)
        ((ShiftNoise.ofGDP (isoGaussian E σ) σ hσ (isoGaussian_isGDPNoise hσ)).mech (avnClipMean C)) ↔
      2 * m * C / σ ≤ μ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine gaussian_mechanism_gdp_iff hσ (by positivity) (avnClipMean_sens hC.le s m) ?_
  obtain ⟨c, D, ⟨h1, h2⟩, h3⟩ := (avnClipMean_remove_isGreatest (P := P) (K := K) (E := E) hC.le hm hms hP).1
  exact ⟨D, avnRemove c D, ⟨c, Or.inl ⟨h1.le, h2.le, rfl⟩⟩, by rw [dist_eq_norm, h3]⟩

end Gaussian

/-! ### Patient sampling with a clinician as the protected unit -/

section Sampling

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Separate

variable {C G : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Separating shifts reveal a hidden coin in the limit.** The coin `c` selects the pair `(μ (a c), ν (a c))` and a shift `M • a c`,
which is the same for both laws. Different values of `a` have a distance of at least `1`. If `B` bounds the divergence of the two
mixtures for each natural `M`, then `B` bounds the average of the conditional divergences. -/
theorem lintegral_hockeyStick_le_of_separated (π : Measure C) [IsProbabilityMeasure π] (a : C → G)
    (ha : ∀ c c', a c ≠ a c' → 1 ≤ ‖a c - a c'‖) (μ ν : G → Measure G) [∀ v, IsProbabilityMeasure (μ v)]
    [∀ v, IsProbabilityMeasure (ν v)] (ε : ℝ) {B : ℝ≥0∞}
    (hB : ∀ M : ℕ, hockeyStick ε (π.bind fun c => (μ (a c)).map fun x => (M : ℝ) • a c + x)
      (π.bind fun c => (ν (a c)).map fun x => (M : ℝ) • a c + x) ≤ B) :
    ∫⁻ c, hockeyStick ε (μ (a c)) (ν (a c)) ∂π ≤ B := by
  choose A hA hle heq using fun v => exists_hockeyStick_eq ε (μ v) (ν v)
  set k := ENNReal.ofReal (Real.exp ε) with hk
  have hk0 : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hadd : ∀ v : G, Measurable fun x : G => v + x := fun v => measurable_const_add v
  -- the inequality for a finite radius `R`, with the shift factor `M = 2 R + 1`
  have hR : ∀ R : ℕ, ∫⁻ c, μ (a c) (A (a c) ∩ Metric.ball 0 R) ∂π
      ≤ k * (∫⁻ c, ν (a c) (A (a c)) ∂π + ∫⁻ c, ν (a c) (Metric.ball 0 R)ᶜ ∂π) + B := by
    intro R
    set M : ℕ := 2 * R + 1
    set S : Set G := ⋃ v ∈ range a, (fun y => -((M : ℝ) • v) + y) ⁻¹' (A v ∩ Metric.ball 0 R) with hS
    have hSm : MeasurableSet S :=
      MeasurableSet.biUnion (countable_range a) fun v _ => hadd _ ((hA v).inter Metric.isOpen_ball.measurableSet)
    have hmem : ∀ c x, (M : ℝ) • a c + x ∈ S ↔ ∃ v ∈ range a, -((M : ℝ) • v) + ((M : ℝ) • a c + x) ∈ A v ∩ Metric.ball 0 R := by
      intro c x; simp only [hS, mem_iUnion, mem_preimage, exists_prop]
    have h1 := (apply_le_hockeyStick ε (π.bind fun c => (μ (a c)).map fun x => (M : ℝ) • a c + x)
      (π.bind fun c => (ν (a c)).map fun x => (M : ℝ) • a c + x) hSm).trans (add_le_add_right (hB M) _)
    rw [Measure.bind_apply hSm Measurable.of_discrete.aemeasurable, Measure.bind_apply hSm Measurable.of_discrete.aemeasurable] at h1
    refine le_trans (lintegral_mono fun c => ?_) (h1.trans ?_)
    · rw [Measure.map_apply (hadd _) hSm]
      refine measure_mono fun x hx => (hmem c x).2 ⟨a c, mem_range_self c, ?_⟩
      rwa [neg_add_cancel_left]
    · rw [← hk]
      gcongr
      rw [← lintegral_add_left .of_discrete]
      refine lintegral_mono fun c => ?_
      rw [Measure.map_apply (hadd _) hSm]
      refine (measure_mono fun x hx => ?_).trans (measure_union_le (A (a c)) (Metric.ball 0 R)ᶜ)
      obtain ⟨_, ⟨c', rfl⟩, h2, h3⟩ := (hmem c x).1 hx
      by_cases h : a c = a c'
      · left; rwa [← h, neg_add_cancel_left] at h2
      · right
        intro hx'
        rw [mem_ball_zero_iff] at h3 hx'
        have h4 : (M : ℝ) * 1 ≤ ‖(M : ℝ) • (a c - a c')‖ := by
          rw [norm_smul, Real.norm_natCast]; gcongr; exact ha c c' h
        have h5 : (M : ℝ) • (a c - a c') = (-((M : ℝ) • a c') + ((M : ℝ) • a c + x)) - x := by rw [smul_sub]; abel
        have h6 := norm_sub_le (-((M : ℝ) • a c') + ((M : ℝ) • a c + x)) x
        rw [← h5] at h6
        have h7 : (M : ℝ) = 2 * R + 1 := by simp [M]
        linarith
  -- the limit `R → ∞`
  have hball : ⋃ R : ℕ, Metric.ball (0 : G) R = univ := Metric.iUnion_ball_nat 0
  have hmono : Monotone fun R : ℕ => Metric.ball (0 : G) R := fun R R' h => Metric.ball_subset_ball (by exact_mod_cast h)
  have l1 : Tendsto (fun R : ℕ => ∫⁻ c, μ (a c) (A (a c) ∩ Metric.ball 0 R) ∂π) atTop (𝓝 (∫⁻ c, μ (a c) (A (a c)) ∂π)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun _ => .of_discrete) (fun _ => ae_of_all _ fun _ => prob_le_one)
      (by simp) (ae_of_all _ fun c => ?_)
    have h := tendsto_measure_iUnion_atTop (μ := μ (a c)) (s := fun R : ℕ => A (a c) ∩ Metric.ball 0 R)
      fun R R' h => inter_subset_inter_right _ (hmono h)
    rwa [← inter_iUnion, hball, inter_univ] at h
  have l2 : Tendsto (fun R : ℕ => ∫⁻ c, ν (a c) (Metric.ball 0 R)ᶜ ∂π) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := π)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun _ => .of_discrete) (fun _ => ae_of_all _ fun _ => prob_le_one)
      (by simp) (ae_of_all _ fun c => ?_)
    have h := tendsto_measure_iInter_atTop (μ := ν (a c)) (s := fun R : ℕ => (Metric.ball (0 : G) R)ᶜ)
      (fun R => Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet) (fun R R' h => compl_subset_compl.2 (hmono h))
      ⟨0, measure_ne_top _ _⟩
    rwa [← compl_iUnion, hball, compl_univ, measure_empty] at h
  have hfin : ∫⁻ c, k * ν (a c) (A (a c)) ∂π ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := k * 1) (by simpa using hk0) ?_
    rw [← measure_univ (μ := π), ← lintegral_const]
    exact lintegral_mono fun c => (mul_le_mul_right prob_le_one k).trans_eq (mul_one k)
  have h2 : ∫⁻ c, μ (a c) (A (a c)) ∂π ≤ k * (∫⁻ c, ν (a c) (A (a c)) ∂π + 0) + B :=
    le_of_tendsto_of_tendsto' l1 (((ENNReal.Tendsto.const_mul (l2.const_add _) (Or.inr hk0))).add_const B) hR
  simp_rw [heq]
  rw [lintegral_sub .of_discrete hfin (ae_of_all _ fun c => hle (a c)), tsub_le_iff_left, lintegral_const_mul _ .of_discrete]
  simpa using h2

end Separate

section GaussPi

/-- The divergence of a Gaussian shift, for `ε ≥ 0`. -/
private lemma cps_hockeyStick_iso {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {σ : ℝ} (hσ : 0 < σ) (v : F) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε ((isoGaussian F σ).map fun z => z + v) (isoGaussian F σ) = gdpProfile ε (‖v‖ / σ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have : (isoGaussian F σ).map (fun z => z + 0) = isoGaussian F σ := by simp
    rw [this, hockeyStick_self, norm_zero, zero_div, gdpProfile, ite_eq_left rfl, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
      ENNReal.ofReal_one]
  · rw [gdpProfile_of_pos (div_pos (norm_pos_iff.2 hv) hσ)]
    exact eq_of_forall_ge_iff fun δ => hockeyStick_le_iff.trans (isoGaussian_approx_iff hσ hv hε)

/-- A product of Gaussian laws with the same variance is a shifted isotropic law. -/
private lemma cps_pi_eq_iso {T : ℕ} (w : Fin T → ℝ) (σ : ℝ≥0) :
    (Measure.pi fun t => gaussianReal (w t) (σ ^ 2)).map (MeasurableEquiv.toLp 2 (Fin T → ℝ))
      = (isoGaussian (EuclideanSpace ℝ (Fin T)) σ).map fun z => z + WithLp.toLp 2 w := by
  have h0 : ∀ m : ℝ, (gaussianReal 0 1).map (fun x => (σ : ℝ) * x + m) = gaussianReal m (σ ^ 2) := fun m => by
    have e : (fun x : ℝ => (σ : ℝ) * x + m) = (fun x => x + m) ∘ (fun x => (σ : ℝ) * x) := rfl
    rw [e, ← Measure.map_map (measurable_add_const m) (measurable_const_mul (σ : ℝ)), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp
  have h1 : (Measure.pi fun t => gaussianReal (w t) (σ ^ 2)) =
      (Measure.pi fun _ : Fin T => gaussianReal 0 1).map (fun x i => (σ : ℝ) * x i + w i) := by
    rw [Measure.pi_map_pi (f := fun i y => (σ : ℝ) * y + w i) (fun _ => (measurable_id.const_mul _ |>.add_const _).aemeasurable)]
    simp_rw [h0]
  rw [h1, isoGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (WithLp.measurable_toLp _ _)]
  congr 1

/-- **The divergence of `T` independent Gaussian shifts `w t`**, for `ε ≥ 0`, in both directions. -/
theorem hockeyStick_pi_gaussian_shift {T : ℕ} (w : Fin T → ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (Measure.pi fun t => gaussianReal (w t) (σ ^ 2)) (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
        = gdpProfile ε (√(∑ t, w t ^ 2) / σ) ∧
      hockeyStick ε (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) (Measure.pi fun t => gaussianReal (w t) (σ ^ 2))
        = gdpProfile ε (√(∑ t, w t ^ 2) / σ) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have h0 := cps_pi_eq_iso (fun _ : Fin T => (0 : ℝ)) σ
  have e0 : (WithLp.toLp 2 fun _ : Fin T => (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin T)) := rfl
  simp only [e0, add_zero, Measure.map_id'] at h0
  have hn : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin T))‖ = √(∑ t, w t ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp
  constructor
  · rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.toLp 2 (Fin T → ℝ)), cps_pi_eq_iso, h0, cps_hockeyStick_iso hσ' _ hε, hn]
  · rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.toLp 2 (Fin T → ℝ)), h0, cps_pi_eq_iso,
      ← hockeyStick_map_const_add ε _ _ (-(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin T))),
      Measure.map_map (by fun_prop) (by fun_prop)]
    have e1 : ((fun x => -(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin T)) + x) ∘ fun z => z + WithLp.toLp 2 w) = id := by
      funext z; simp
    rw [e1, Measure.map_id]
    simp_rw [add_comm (-(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin T)))]
    rw [cps_hockeyStick_iso hσ' _ hε, norm_neg, hn]

end GaussPi

section PatientSampling

/-! ### The number of sampled patients -/

/-- The number of successes of `n` coins. Under `bernoulliMask (Fin n) q` it has the binomial law with `n` trials and the rate `q`. -/
def coinCount {W : Type*} [Fintype W] (b : W → Bool) : ℕ := (Finset.univ.filter fun i => b i = true).card

/-- The averaged Gaussian profile `E [g_ε (√(∑ t, K_t²) / σ)]`: the counts `K_1, …, K_T` are independent, and each one is the number of
successes of `s` independent coins with the rate `q`. -/
noncomputable def clinicianSamplingValue (q : ℝ≥0∞) (σ : ℝ≥0) (s T : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ b, gdpProfile ε (√(∑ t, (coinCount (b t) : ℝ) ^ 2) / σ) ∂(Measure.pi fun _ : Fin T => bernoulliMask (Fin s) q)

/-- An injective choice of coordinates of a mask is a mask with the same rate. -/
private lemma cps_mask_map {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℝ≥0∞} (hq : q ≤ 1)
    {f : W → V} (hf : Function.Injective f) : (bernoulliMask V q).map (fun b w => b (f w)) = bernoulliMask W q := by
  have : IsProbabilityMeasure (mix q (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure q hq _ _
  unfold bernoulliMask
  have h1 := (iIndepFun_pi (μ := fun _ : V => mix q (Measure.dirac false) (Measure.dirac true)) (X := fun _ x => x)
    fun _ => aemeasurable_id).precomp hf
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ => Measurable.of_discrete.aemeasurable] at h1
  rw [h1]
  congr 1
  funext w
  exact (measurePreserving_eval (fun _ : V => mix q (Measure.dirac false) (Measure.dirac true)) (f w)).map_eq

/-- The averaged profile can be computed with the coins of any finite set of patients that contains the `n` affected patients. -/
private lemma cps_value_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) {n : ℕ} (T : ℕ) (ε : ℝ)
    {f : Fin n → V} (hf : Function.Injective f) :
    clinicianSamplingValue q σ n T ε = ∫⁻ b, gdpProfile ε (√(∑ t, (coinCount (fun w => b t (f w)) : ℝ) ^ 2) / σ)
      ∂(Measure.pi fun _ : Fin T => bernoulliMask V q) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  have h : (Measure.pi fun _ : Fin T => bernoulliMask V q).map (fun b t w => b t (f w))
      = Measure.pi fun _ : Fin T => bernoulliMask (Fin n) q := by
    have : IsProbabilityMeasure ((bernoulliMask V q).map fun (b : V → Bool) w => b (f w)) := by rw [cps_mask_map hq hf]; infer_instance
    rw [Measure.pi_map_pi (f := fun _ (b : V → Bool) w => b (f w)) fun _ => Measurable.of_discrete.aemeasurable]
    simp_rw [cps_mask_map hq hf]
  rw [clinicianSamplingValue, ← h, lintegral_map .of_discrete .of_discrete]

private lemma coinCount_comp_le {V W : Type*} [Fintype V] [Fintype W] {f : W → V} (hf : Function.Injective f) (b : V → Bool) :
    coinCount (fun w => b (f w)) ≤ coinCount b :=
  Finset.card_le_card_of_injOn f (fun w hw => by simpa using hw) hf.injOn

/-- The averaged profile grows with the number of affected patients. -/
theorem clinicianSamplingValue_mono {q : ℝ≥0∞} (hq : q ≤ 1) (σ : ℝ≥0) {n s : ℕ} (h : n ≤ s) (T : ℕ) (ε : ℝ) :
    clinicianSamplingValue q σ n T ε ≤ clinicianSamplingValue q σ s T ε := by
  rw [cps_value_eq hq σ T ε (Fin.castLE_injective h), clinicianSamplingValue]
  refine lintegral_mono fun b => (gdpProfile_strictMonoOn ε).monotoneOn (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ?_
  gcongr
  exact coinCount_comp_le (Fin.castLE_injective h) _

/-! ### The mechanism -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι V K : Type*}

/-- The coin of patient `i` in step `t` (steps after the end have no sample). -/
def coinAt {T : ℕ} (b : Fin T → V → Bool) (t : ℕ) (i : V) : Bool := if h : t < T then b ⟨t, h⟩ i else false

private lemma coinAt_fin {T : ℕ} (b : Fin T → V → Bool) (t : Fin T) (i : V) : coinAt b t i = b t i := by simp [coinAt]

/-- Step `t` for fixed patient coins `b`: the sum of the contributions of all notes of the sampled patients, plus `N(0, σ² I)`. The
contribution `x t y e` of note `e` can depend on the earlier noisy sums `y`. -/
noncomputable def patientNoteKernel {T : ℕ} (σ : ℝ≥0) (pt : ι → V) (x : ∀ t : ℕ, (Fin t → E) → ι → E)
    (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (b : Fin T → V → Bool) (t : ℕ) : Kernel (Fin t → E) E where
  toFun y := (isoGaussian E σ).map fun z => (∑ e ∈ D with coinAt b t (pt e) = true, x t y e) + z
  measurable' := SGD.measurable_map_add_left (Finset.measurable_fun_sum _ fun e _ => hx t e) _

/-- **The mechanism.** In each of `T` steps each patient is sampled independently with the rate `q`. The step releases the noisy sum of the
contributions of all notes of the sampled patients. The output is the complete sequence of the `T` noisy sums. The patient coins are hidden.
`D` is the set of the notes in the data. -/
noncomputable def patientNoteRun [Fintype V] [DecidableEq V] (q : ℝ≥0∞) (σ : ℝ≥0) (pt : ι → V) (x : ∀ t : ℕ, (Fin t → E) → ι → E)
    (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (T : ℕ) : Measure (Fin T → E) :=
  (Measure.pi fun _ : Fin T => bernoulliMask V q).bind fun b => adaptiveRun (patientNoteKernel σ pt x hx D b) T

instance patientNoteKernel_isMarkovKernel {T : ℕ} (σ : ℝ≥0) (pt : ι → V) (x : ∀ t : ℕ, (Fin t → E) → ι → E)
    (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (b : Fin T → V → Bool) (t : ℕ) :
    IsMarkovKernel (patientNoteKernel σ pt x hx D b t) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (measurable_const_add _).aemeasurable).2 inferInstance⟩

/-! ### The upper bound -/

variable [DecidableEq K]

/-- One step for fixed coins: the pair is dominated by two scalar Gaussian laws with the distance `#(sampled notes of clinician c)`. -/
private lemma cps_step {T : ℕ} {σ : ℝ≥0} (hσ : σ ≠ 0) (pt : ι → V) (cl : ι → K) (x : ∀ t : ℕ, (Fin t → E) → ι → E)
    (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (c : K) (h1 : ∀ t y, ∀ e ∈ D, cl e = c → ‖x t y e‖ ≤ 1)
    (b : Fin T → V → Bool) (t : ℕ) (y : Fin t → E) {w : ℝ}
    (hw : w = ((D.filter fun e => cl e = c).filter fun e => coinAt b t (pt e) = true).card) :
    Dominates (gaussianReal w (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) (patientNoteKernel σ pt x hx D b t y)
        (patientNoteKernel σ pt x hx (D.filter fun e => cl e ≠ c) b t y) ∧
      Dominates (gaussianReal 0 (σ ^ 2)) (gaussianReal w (σ ^ 2)) (patientNoteKernel σ pt x hx (D.filter fun e => cl e ≠ c) b t y)
        (patientNoteKernel σ pt x hx D b t y) := by
  set d : E := ∑ e ∈ (D.filter fun e => cl e = c).filter (fun e => coinAt b t (pt e) = true), x t y e with hd
  set r : E := ∑ e ∈ (D.filter fun e => cl e ≠ c).filter (fun e => coinAt b t (pt e) = true), x t y e with hr
  have hdn : ‖d‖ ≤ w := by
    rw [hw, ← nsmul_one, ← Finset.sum_const]
    refine norm_sum_le_of_le _ fun e he => ?_
    simp only [Finset.mem_filter] at he
    exact h1 t y e he.1.1 he.1.2
  have hsum : ∑ e ∈ D with coinAt b t (pt e) = true, x t y e = r + d := by
    rw [hd, hr, Finset.filter_comm (fun e => cl e = c), Finset.filter_comm (fun e => cl e ≠ c), add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have k1 : patientNoteKernel σ pt x hx D b t y = (shiftedIso (Measure.dirac ()) (fun _ => d) σ).map fun z => r + z := by
    change (isoGaussian E σ).map (fun z => (∑ e ∈ D with coinAt b t (pt e) = true, x t y e) + z) = _
    rw [shiftedIso, Measure.dirac_bind .of_discrete, Measure.map_map (by fun_prop) (by fun_prop), hsum]
    congr 1
    funext z
    simp [add_assoc]
  have k2 : patientNoteKernel σ pt x hx (D.filter fun e => cl e ≠ c) b t y = (isoGaussian E σ).map fun z => r + z := rfl
  have e1 := dominates_shiftedIso_remove (Measure.dirac ()) (a := fun _ => d) (w := fun _ => w) (fun _ => hdn) hσ
  have e2 := dominates_shiftedIso_add (Measure.dirac ()) (a := fun _ => d) (w := fun _ => w) (fun _ => hdn) hσ
  rw [Measure.dirac_bind .of_discrete] at e1 e2
  rw [k1, k2]
  exact ⟨e1.map_const_add r, e2.map_const_add r⟩

/-- **Patient sampling, clinician level, upper bound.** Clinician `c` has at most `s` notes, at most one note for each patient, and each
of these notes has a contribution of norm at most `1` at each history. The other notes have the same contribution rule for both inputs.
For `ε ≥ 0` both divergences are at most `clinicianSamplingValue`. -/
theorem patientNoteRun_le [Fintype V] [DecidableEq V] {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (pt : ι → V) (cl : ι → K)
    (x : ∀ t : ℕ, (Fin t → E) → ι → E) (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (c : K) {s : ℕ}
    (h1 : ∀ t y, ∀ e ∈ D, cl e = c → ‖x t y e‖ ≤ 1) (h2 : ∀ e ∈ D, ∀ e' ∈ D, cl e = c → cl e' = c → pt e = pt e' → e = e')
    (h3 : (D.filter fun e => cl e = c).card ≤ s) (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    hockeyStick ε (patientNoteRun q σ pt x hx D T) (patientNoteRun q σ pt x hx (D.filter fun e => cl e ≠ c) T)
        ≤ clinicianSamplingValue q σ s T ε ∧
      hockeyStick ε (patientNoteRun q σ pt x hx (D.filter fun e => cl e ≠ c) T) (patientNoteRun q σ pt x hx D T)
        ≤ clinicianSamplingValue q σ s T ε := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  set A := D.filter fun e => cl e = c with hA
  set w : (Fin T → V → Bool) → ℕ → ℝ := fun b t => ((A.filter fun e => coinAt b t (pt e) = true).card : ℝ) with hw
  -- the affected patients
  let f : Fin A.card → V := fun i => pt (A.equivFin.symm i)
  have hf : Function.Injective f := fun i i' h => by
    have hi := Finset.mem_filter.1 (A.equivFin.symm i).2
    have hi' := Finset.mem_filter.1 (A.equivFin.symm i').2
    exact A.equivFin.symm.injective (Subtype.ext (h2 _ hi.1 _ hi'.1 hi.2 hi'.2 h))
  have hcount : ∀ (b : Fin T → V → Bool) (t : Fin T), w b t = coinCount fun i => b t (f i) := fun b t => by
    simp only [hw, coinCount, coinAt_fin]
    congr 1
    rw [← Finset.card_map A.equivFin.symm.toEmbedding, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨he, hb⟩
      exact ⟨⟨e, he⟩, ⟨A.equivFin ⟨e, he⟩, by simpa using hb, by simp⟩, rfl⟩
    · rintro ⟨e', ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨(A.equivFin.symm i).2, hi⟩
  have hval : ∫⁻ b, gdpProfile ε (√(∑ t : Fin T, w b t ^ 2) / σ) ∂(Measure.pi fun _ : Fin T => bernoulliMask V q)
      ≤ clinicianSamplingValue q σ s T ε := by
    simp_rw [hcount]
    rw [← cps_value_eq hq σ T ε hf]
    exact clinicianSamplingValue_mono hq σ h3 T ε
  have r1 := (hockeyStick_publicCoin_adaptiveRun_le (Measure.pi fun _ : Fin T => bernoulliMask V q)
    (P := fun b t => gaussianReal (w b t) (σ ^ 2)) (Q := fun _ _ => gaussianReal 0 (σ ^ 2))
    (fun b t y => (cps_step hσ pt cl x hx D c h1 b t y rfl).1) T ε).2
  have r2 := (hockeyStick_publicCoin_adaptiveRun_le (Measure.pi fun _ : Fin T => bernoulliMask V q)
    (P := fun _ _ => gaussianReal 0 (σ ^ 2)) (Q := fun b t => gaussianReal (w b t) (σ ^ 2))
    (fun b t y => (cps_step hσ pt cl x hx D c h1 b t y rfl).2) T ε).2
  simp_rw [fun b => (hockeyStick_pi_gaussian_shift (fun t : Fin T => w b t) hσ hε).1] at r1
  simp_rw [fun b => (hockeyStick_pi_gaussian_shift (fun t : Fin T => w b t) hσ hε).2] at r2
  exact ⟨r1.trans hval, r2.trans hval⟩

/-! ### The exact supremum -/

/-- The hypotheses of the sampling model for a data set `D` and the protected clinician `c`: each pair of a patient and a clinician has at
most one note, each contribution has norm at most `1` at each history, and `c` has at most `s` notes. There is no limit on the number of
notes of one patient. -/
structure SampledNotes (pt : ι → V) (cl : ι → K) (x : ∀ t : ℕ, (Fin t → E) → ι → E) (D : Finset ι) (c : K) (s : ℕ) : Prop where
  /-- each pair of a patient and a clinician has at most one note -/
  one_note : ∀ e ∈ D, ∀ e' ∈ D, pt e = pt e' → cl e = cl e' → e = e'
  /-- each contribution has norm at most `1` -/
  norm_le : ∀ t y, ∀ e ∈ D, ‖x t y e‖ ≤ 1
  /-- the protected clinician has at most `s` notes -/
  card_le : (D.filter fun e => cl e = c).card ≤ s

variable (E) in
/-- All divergences "data with clinician `c`" against "data without `c`" of the mechanism, over all finite data sets, all adaptive
contributions and all protected clinicians that satisfy `SampledNotes`. -/
def clinicianRemoveValues (q : ℝ≥0∞) (σ : ℝ≥0) (s T : ℕ) (ε : ℝ) : Set ℝ≥0∞ :=
  {v | ∃ (ι V K : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : DecidableEq K) (pt : ι → V) (cl : ι → K)
    (x : ∀ t : ℕ, (Fin t → E) → ι → E) (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (c : K), SampledNotes pt cl x D c s ∧
      v = hockeyStick ε (patientNoteRun q σ pt x hx D T) (patientNoteRun q σ pt x hx (D.filter fun e => cl e ≠ c) T)}

variable (E) in
/-- The same set for the other direction, "data without `c`" against "data with `c`". -/
def clinicianAddValues (q : ℝ≥0∞) (σ : ℝ≥0) (s T : ℕ) (ε : ℝ) : Set ℝ≥0∞ :=
  {v | ∃ (ι V K : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : DecidableEq K) (pt : ι → V) (cl : ι → K)
    (x : ∀ t : ℕ, (Fin t → E) → ι → E) (hx : ∀ t e, Measurable fun y => x t y e) (D : Finset ι) (c : K), SampledNotes pt cl x D c s ∧
      v = hockeyStick ε (patientNoteRun q σ pt x hx (D.filter fun e => cl e ≠ c) T) (patientNoteRun q σ pt x hx D T)}

/-- In the direction `e`, a run with the constant contribution `e` for each note gives independent Gaussian values for fixed coins. -/
private lemma cps_run_map [Fintype V] [DecidableEq V] {T : ℕ} (q : ℝ≥0∞) (σ : ℝ≥0) (pt : ι → V) {e : E} (he : ‖e‖ = 1)
    (hx : ∀ (t : ℕ) (_ : ι), Measurable fun _ : Fin t → E => e) (D : Finset ι) :
    (patientNoteRun q σ pt (fun _ _ _ => e) hx D T).map (fun y t => inner ℝ e (y t))
      = (Measure.pi fun _ : Fin T => bernoulliMask V q).bind fun b =>
        Measure.pi fun t => gaussianReal ((D.filter fun j => b t (pt j) = true).card : ℝ) (σ ^ 2) := by
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  have hF : Measurable fun (y : Fin T → E) t => inner ℝ e (y t) := by fun_prop
  ext S hS
  rw [Measure.map_apply hF hS, patientNoteRun, Measure.bind_apply (hF hS) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [← Measure.map_apply hF hS, SGD.adaptiveRun_map_eq_pi (patientNoteKernel σ pt (fun _ _ _ => e) hx D b) hin
    (fun t => gaussianReal ((D.filter fun j => coinAt b t (pt j) = true).card : ℝ) (σ ^ 2))]
  · simp_rw [coinAt_fin]
  · intro t y
    change ((isoGaussian E σ).map fun z => (∑ j ∈ D with coinAt b t (pt j) = true, e) + z).map _ = _
    rw [Measure.map_map hin (by fun_prop), Finset.sum_const]
    have h : ((fun x : E => inner ℝ e x) ∘ fun z => ((D.filter fun j => coinAt b t (pt j) = true).card • e) + z)
        = (fun u : ℝ => ((D.filter fun j => coinAt b t (pt j) = true).card : ℝ) + u) ∘ fun z => inner ℝ e z := by
      funext z
      simp only [Function.comp, inner_add_right, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    rw [h, ← Measure.map_map (by fun_prop) hin, isoGaussian_map_inner σ he, gaussianReal_map_const_add, zero_add]

/-- The data sets of the lower bound: `s` patients and `M + 1` clinicians, and each clinician has one note for each patient. -/
private lemma cps_lower [Nontrivial E] {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (s T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {B : ℝ≥0∞} :
    ((∀ v ∈ clinicianRemoveValues E q σ s T ε, v ≤ B) → clinicianSamplingValue q σ s T ε ≤ B) ∧
      ((∀ v ∈ clinicianAddValues E q σ s T ε, v ≤ B) → clinicianSamplingValue q σ s T ε ≤ B) := by
  have : Fact (q ≤ 1) := ⟨hq⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  set π := Measure.pi fun _ : Fin T => bernoulliMask (Fin s) q
  let a : (Fin T → Fin s → Bool) → Fin T → ℝ := fun b t => coinCount (b t)
  have ha : ∀ b b', a b ≠ a b' → 1 ≤ ‖a b - a b'‖ := by
    intro b b' h
    obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    refine le_trans ?_ (norm_le_pi_norm (a b - a b') t)
    have h1 : (coinCount (b t) : ℤ) - coinCount (b' t) ≠ 0 := by
      intro h2; exact ht (by simp only [a]; exact_mod_cast sub_eq_zero.1 h2)
    have h2 : (1 : ℝ) ≤ |((coinCount (b t) : ℤ) - coinCount (b' t) : ℤ)| := by exact_mod_cast Int.one_le_abs h1
    simpa [a, Real.norm_eq_abs] using h2
  -- the data set with `M + 1` clinicians
  let pt : ∀ M : ℕ, Fin s × Fin (M + 1) → Fin s := fun _ => Prod.fst
  let cl : ∀ M : ℕ, Fin s × Fin (M + 1) → Fin (M + 1) := fun _ => Prod.snd
  have hx : ∀ (M t : ℕ) (_ : Fin s × Fin (M + 1)), Measurable fun _ : Fin t → E => e := fun _ _ _ => measurable_const
  have hN : ∀ M : ℕ, SampledNotes (pt M) (cl M) (fun (t : ℕ) (_ : Fin t → E) _ => e) Finset.univ (0 : Fin (M + 1)) s := fun M => by
    refine ⟨fun j _ j' _ h h' => Prod.ext h h', fun _ _ _ _ => he.le, le_of_eq ?_⟩
    have : (Finset.univ.filter fun j : Fin s × Fin (M + 1) => cl M j = 0) = Finset.univ ×ˢ {0} := by
      ext ⟨i, j⟩; simp [cl, eq_comm]
    rw [this, Finset.card_product]; simp
  have hc1 : ∀ (M : ℕ) (b : Fin s → Bool), ((Finset.univ : Finset (Fin s × Fin (M + 1))).filter fun j => b (pt M j) = true).card
      = coinCount b * (M + 1) := fun M b => by
    have : ((Finset.univ : Finset (Fin s × Fin (M + 1))).filter fun j => b (pt M j) = true)
        = (Finset.univ.filter fun i => b i = true) ×ˢ Finset.univ := by ext j; simp [pt]
    rw [this, Finset.card_product, coinCount]; simp
  have hc2 : ∀ (M : ℕ) (b : Fin s → Bool), (((Finset.univ : Finset (Fin s × Fin (M + 1))).filter fun j => cl M j ≠ 0).filter
      fun j => b (pt M j) = true).card = coinCount b * M := fun M b => by
    have : (((Finset.univ : Finset (Fin s × Fin (M + 1))).filter fun j => cl M j ≠ 0).filter fun j => b (pt M j) = true)
        = (Finset.univ.filter fun i => b i = true) ×ˢ (Finset.univ.erase 0) := by ext j; simp [pt, cl, and_comm]
    rw [this, Finset.card_product, coinCount]; simp
  have hin : Measurable fun (y : Fin T → E) t => inner ℝ e (y t) := by fun_prop
  -- the shifted laws of the abstract lemma
  have hshift : ∀ (M : ℕ) (b : Fin T → Fin s → Bool) (v : Fin T → ℝ),
      (Measure.pi fun t => gaussianReal (v t) (σ ^ 2)).map (fun z => (M : ℝ) • a b + z)
        = Measure.pi fun t => gaussianReal ((M : ℝ) * a b t + v t) (σ ^ 2) := fun M b v => by
    have h := Measure.pi_map_pi (μ := fun t => gaussianReal (v t) (σ ^ 2)) (f := fun t (z : ℝ) => (M : ℝ) * a b t + z)
      fun t => (measurable_const_add _).aemeasurable
    simp_rw [gaussianReal_map_const_add, add_comm (v _)] at h
    exact h
  have hrun1 : ∀ M : ℕ, (patientNoteRun q σ (pt M) (fun _ _ _ => e) (hx M) Finset.univ T).map (fun y t => inner ℝ e (y t))
      = π.bind fun b => (Measure.pi fun t => gaussianReal (a b t) (σ ^ 2)).map fun z => (M : ℝ) • a b + z := fun M => by
    rw [cps_run_map q σ (pt M) he (hx M)]
    simp_rw [hshift, hc1]
    congr 1
    funext b
    congr 1
    funext t
    congr 1
    push_cast; ring
  have hrun2 : ∀ M : ℕ, (patientNoteRun q σ (pt M) (fun _ _ _ => e) (hx M) (Finset.univ.filter fun j => cl M j ≠ 0) T).map
      (fun y t => inner ℝ e (y t))
      = π.bind fun b => (Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)).map fun z => (M : ℝ) • a b + z := fun M => by
    rw [cps_run_map q σ (pt M) he (hx M)]
    simp_rw [hshift, hc2]
    congr 1
    funext b
    congr 1
    funext t
    congr 1
    push_cast; ring
  constructor
  · intro hB
    have h := lintegral_hockeyStick_le_of_separated π a ha (fun v => Measure.pi fun t => gaussianReal (v t) (σ ^ 2))
      (fun _ => Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2)) ε (B := B) fun M => by
        rw [← hrun1, ← hrun2]
        exact (hockeyStick_map_le ε _ _ hin).trans (hB _ ⟨_, _, _, _, _, _, pt M, cl M, _, hx M, _, 0, hN M, rfl⟩)
    simp_rw [fun v => (hockeyStick_pi_gaussian_shift v hσ hε).1] at h
    exact h
  · intro hB
    have h := lintegral_hockeyStick_le_of_separated π a ha (fun _ => Measure.pi fun _ : Fin T => gaussianReal 0 (σ ^ 2))
      (fun v => Measure.pi fun t => gaussianReal (v t) (σ ^ 2)) ε (B := B) fun M => by
        rw [← hrun1, ← hrun2]
        exact (hockeyStick_map_le ε _ _ hin).trans (hB _ ⟨_, _, _, _, _, _, pt M, cl M, _, hx M, _, 0, hN M, rfl⟩)
    simp_rw [fun v => (hockeyStick_pi_gaussian_shift v hσ hε).2] at h
    exact h

/-- **Patient sampling, clinician level: the exact least upper bound in both directions.** Let `0 ≤ q ≤ 1`, `σ > 0` and `ε ≥ 0`. The observer
receives the complete sequence of the `T` noisy sums. The least upper bound is over all finite data sets and all adaptive contributions of
norm at most `1`, with at most one note for each pair of a patient and a clinician, at most `s` notes of the protected clinician, and no
limit on the number of notes of a patient (`SampledNotes`). It is `clinicianSamplingValue` for the removal and for the addition of the
clinician, and in each nonzero finite dimension. The theorem does not say whether a data set attains it. -/
theorem isLUB_clinicianValues [Nontrivial E] {q : ℝ≥0∞} (hq : q ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (s T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (clinicianRemoveValues E q σ s T ε) (clinicianSamplingValue q σ s T ε) ∧
      IsLUB (clinicianAddValues E q σ s T ε) (clinicianSamplingValue q σ s T ε) := by
  refine ⟨⟨?_, fun B hB => (cps_lower hq hσ s T hε).1 hB⟩, ⟨?_, fun B hB => (cps_lower hq hσ s T hε).2 hB⟩⟩
  · rintro _ ⟨ι, V, K, _, _, _, pt, cl, x, hx, D, c, h, rfl⟩
    exact (patientNoteRun_le hq hσ pt cl x hx D c (fun t y e he _ => h.norm_le t y e he)
      (fun e he e' he' h1 h2 h3 => h.one_note e he e' he' h3 (h1.trans h2.symm)) h.card_le T hε).1
  · rintro _ ⟨ι, V, K, _, _, _, pt, cl, x, hx, D, c, h, rfl⟩
    exact (patientNoteRun_le hq hσ pt cl x hx D c (fun t y e he _ => h.norm_le t y e he)
      (fun e he e' he' h1 h2 h3 => h.one_note e he e' he' h3 (h1.trans h2.symm)) h.card_le T hε).2

end PatientSampling

end Sampling

/-- For `s < m` the integer formula is `s`: the value of `avnMeanClip_remove_atMost_isGreatest` is then `s C`. -/
theorem avnValue_of_lt {m s : ℕ} (h : s < m) : avnValue m s = s := by
  simp [avnValue, avnRatio, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  norm_num

end DPLean
