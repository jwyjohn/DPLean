import DPLean.Auditing.JointPatientHospitalAudit

/-!
# Monotone error laws can underestimate success in a group audit

## Audit choices

| Choice | Meaning |
| :--- | :--- |
| Sampling | One hospital has `n` patients. Each has an independent fair bit. |
| Patient adjacency | `SecretDP ε δ` compares inputs after replacing one bit. |
| Hospital adjacency | `HospitalApproxDP η b` compares every pair of inputs with slack `b`. |
| Observer | The auditor sees one release. In the examples the release is a guess or an abstention for each patient, with the discrete measurable space. |
| Success | The examples make exactly `r` guesses almost surely on each input. All must be correct. |
| Construction | `patternChannel` selects a uniform set of size `r ≤ n`. On that set each error pattern of size `i` has probability `q i`. |

Only the entries from `0` through `r` matter. They are nonnegative and
`∑ i ∈ range (r+1), C(r,i) q i = 1`. The success probability is `q 0`.
Monotonicity means that these per-pattern probabilities decrease weakly with the error count.

## Results

* `four_witness` takes `n = 4`, `r = 2`, patient privacy `(log 2, 0)` and hospital
  privacy `(log (3/2), 1/20)`. The law `fourLaw` gives weights `(148,81,90)/400`.
  Success is `37/100`. By `four_nonmonotone` the last weight exceeds the middle one.
* `four_root` gives `jointCeil 2 (log 2) (log (3/2)) 0 (1/20) = 11/30`.
  Under the same conditions as `four_witness`, `partial_exceeds_root` gives a release
  above that value. The formula of `joint_approx_upper` cannot in general be extended
  from `r = n` to partial guessing.
* `four_monotone_bound` gives `q 0 ≤ 11/30` for every such pattern law with
  `q 2 ≤ q 1` and the stated hospital guarantee alone. Thus a single group
  guarantee with slack suffices for the separation.
* `ten_witness` takes `n = 10`, `r = 6`, patient privacy `(log (7/4), 0)` and hospital
  privacy `(log 3, 1/100)`. The law `tenLaw` gives weights
  `(4004,2288,1308,841,1276,892,1336)/80000`. Success is `1001/20000 > 1/20`.
  Under both guarantees `ten_monotone_bound` bounds every monotone pattern law
  by `931/19050 < 1/20`. Suppose that an audit rejects when all six guesses are
  correct and takes its error level from the monotone bound. It then claims a level
  below five percent, but the release of `ten_witness` satisfies both guarantees and
  is rejected with probability `1001/20000`. This example uses six guesses for ten
  patients and a hospital guarantee with slack.
* `full_witness` takes `n = r = 4`, patient privacy `(log 4, 0)` and hospital
  privacy `(log (5/4), 2/5)`. The law `fullLaw` gives weights `(300,75,29,29,60)/950`.
  Success is `6/19`. By `full_nonmonotone` the last weight exceeds the preceding
  one and `71/230 < 6/19`. Under both guarantees `full_monotone_bound` gives
  `q 0 ≤ 71/230` for every monotone pattern law. The proof uses `q 0 ≤ 4 * q 1` from
  patient privacy. For hospital privacy it compares the all-zero and all-one inputs
  on the event that at most one guess is a one.
  By `full_monotone_attained` the monotone law `(284,71,32,32,32)/920` reaches
  `71/230`. By `full_root`, `jointCeil 4 (log 4) (log (5/4)) 0 (2/5) = 528/1295`
  and `fullLaw 0 ≤ 528/1295`.
* `report_upper` takes a finite patient type of size `n`, `1 ≤ r ≤ n`, `ε, δ ≥ 0`,
  real `η`, patient privacy `(ε,δ)` and pure hospital privacy `η`. The release has
  probability laws on any measurable space. The guessing function has measurable
  fibres and makes at most `r` guesses almost surely per input. A report is exactly
  `r` guesses. If the average report probability `ρ` is positive, the chance of
  reporting and getting all guesses right is at most
  `ρ * jointCeil r ε η (n*δ/(r*ρ)) 0`. For `n = 100`, `r = 7`, `ε = log 2`,
  `η = log 10`, `δ = 1/100000`, `ρ = 1/100`, `report_seven` gives the root `15/262`.
  This theorem is for an auditor who often makes no report. After division by `ρ` the
  bound concerns the chance that all guesses are right given a report. The auditor
  must know `ρ`. Not in Lean: with a report in every run the same root is
  `1603/32840 < 1/20`, and `15/262 > 1/20`. So a ceiling for an auditor who always
  reports is not valid given a rare report.

## Proof

A patient change affects at most one error. For a hospital change of `d` bits,
`C(d,j) C(n-d,r-j)` selected sets meet the change in `j` places. With `i`
errors there and `k` elsewhere, the error counts are `i+k` and `j-i+k`.
Summing positive excesses over these classes bounds the excess of every event.
In the other direction, flipping every bit and testing for all correct guesses
gives `q 0 ≤ exp η * q r + b`. For six guesses we also test individual outputs
at consecutive error counts. For reporting we average over bit translations
of inputs and guesses. Conditioning this average on reporting divides the
patient slack by `ρ` and preserves pure hospital privacy. Then `joint_audit_upper` applies.

## Scope and prior work (not in Lean)

In the search of 30 December 2026 we did not find this separation. Theorem 9 of
arXiv 2410.22235v1, *Auditing f-Differential Privacy in One Run*, bounds the
count law for bounded guesses. We read its neighbours as secret vectors that differ
in one coordinate. Its proof uses permutation averaging and counting. We found no
monotone error law in it. Abstention on single guesses is part of that theorem and
of arXiv 2503.07199. The step from `δ` to `δ/ρ` in `report_upper` is the usual cost
of conditioning. Graph symmetry also appears in arXiv 1109.6761 and arXiv 2007.05975.
The examples here are mathematical choices. No printed theorem is challenged.

The library's reduction to monotone laws for a single trade-off function stays
valid when neighbours differ in one secret (`exists_monotone_feasible` and
`exists_mechanism_of_monotone`). It can fail when neighbours differ in several
secrets and group privacy has slack. In this setting a search over monotone laws
alone can give an invalid audit ceiling. For four patients, `full_witness`,
`full_nonmonotone` and `full_monotone_bound` prove this in Lean even when the
auditor guesses every secret. The example satisfies the bound of
`joint_approx_upper` by `full_root`. For this example `full_monotone_attained`
proves in Lean that the monotone bound is attained. For the two examples with
partial guessing, attainment of the monotone bounds is not in Lean.
With pure hospital privacy the attaining law of `joint_audit_attained` is monotone,
so `joint_audit_upper` and `joint_audit_attained` are unaffected. We do not prove
attainment for the reporting bound. The theorems do not give the optimum over all
pattern laws for any of the three examples. For the full guessing example they give
only that this optimum is at least `6/19`.

## Numerical comparisons (not in Lean)

Under the guarantees of `four_witness` the optimum over all pattern laws is `10/27`.
Under those of `ten_witness` it is `43022/859125`, about `0.050077`. The bounds
`11/30` and `931/19050` are attained by monotone laws. Under the guarantees of
`full_witness` the optimum over all pattern laws is `6/19`, attained by `fullLaw`.
With the hospital guarantee alone, monotone laws reach `29/65`. So the bound
`71/230` needs the patient guarantee.
For `n = r = 4`, `exp ε = 3`, `δ = 0`, `exp η = 4`, `b = 3/10`, the numerical
root is `1161/3670` and the numerical optimum is `3/10`.
The following numerical results compare unrestricted and monotone pattern laws
under Gaussian differential privacy. The patient and hospital columns give the
Gaussian parameter `μ` of each guarantee. An empty patient column means hospital
privacy alone.

| Patients | Guesses | Patient | Hospital | Unrestricted | Monotone |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 4 | 2 | | 0.5 | 0.383101 | 0.376691 |
| 6 | 3 | | 0.8 | 0.315653 | 0.311673 |
| 12 | 7 | | 0.815 | 0.052762 | 0.052685 |
| 12 | 7 | | 0.788 | 0.0500234 | 0.0499527 |
| 12 | 7 | 0.45 | 0.815 | 0.0501648 | 0.0498073 |
-/

open MeasureTheory Finset Real DPLean.JointAudit
open scoped ENNReal

namespace DPLean.MonotoneObstruction

noncomputable section

variable {n r : ℕ} {q : ℕ → ℝ} {ε η b : ℝ}

/-- The event inequality in `joint_approx_upper` for any two inputs. -/
def HospitalApproxDP {ι Ω : Type*} [MeasurableSpace Ω] (η b : ℝ)
    (M : (ι → Bool) → Measure Ω) : Prop :=
  ∀ u v S, MeasurableSet S → (M u).real S ≤ exp η * (M v).real S + b

local instance guessSpace (n : ℕ) : MeasurableSpace (Fin n → Option Bool) := ⊤

local instance guessDiscrete (n : ℕ) : DiscreteMeasurableSpace (Fin n → Option Bool) :=
  ⟨fun _ => trivial⟩

private def patternBits (g : Fin n → Option Bool) : Finset (Fin n) :=
  univ.filter fun i => (g i).isSome

private def wrongBits (u : Fin n → Bool) (g : Fin n → Option Bool) : Finset (Fin n) :=
  (patternBits g).filter fun i => g i ≠ some (u i)

private lemma wrong_count (u : Fin n → Bool) (g : Fin n → Option Bool) :
    correctGuesses u g + #(wrongBits u g) = guessCount g := by
  have h := card_filter_add_card_filter_not (s := patternBits g) (fun i => g i = some (u i))
  have e : (patternBits g).filter (fun i => g i = some (u i)) =
      univ.filter (fun i => g i = some (u i)) := by
    ext i
    simp [patternBits]
    intro hi
    simp [hi]
  rw [e] at h
  exact h

private def patternWeight (r : ℕ) (q : ℕ → ℝ) (u : Fin n → Bool)
    (g : Fin n → Option Bool) : ℝ :=
  if guessCount g = r then q #(wrongBits u g) / n.choose r else 0

/-- Each fixed error pattern of size `i` has weight `q i` given the selected set. -/
def patternChannel (n r : ℕ) (q : ℕ → ℝ) (u : Fin n → Bool) : Measure (Fin n → Option Bool) :=
  ∑ g, ENNReal.ofReal (patternWeight r q u g) • Measure.dirac g

private lemma pattern_nonneg (hq : ∀ i ≤ r, 0 ≤ q i) (u : Fin n → Bool)
    (g : Fin n → Option Bool) : 0 ≤ patternWeight r q u g := by
  have := wrong_count u g
  unfold patternWeight
  split
  · exact div_nonneg (hq _ (by omega)) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma pattern_event (hq : ∀ i ≤ r, 0 ≤ q i) (u : Fin n → Bool)
    (S : Set (Fin n → Option Bool)) [DecidablePred (· ∈ S)] :
    (patternChannel n r q u).real S = ∑ g, if g ∈ S then patternWeight r q u g else 0 := by
  rw [patternChannel, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun g _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hg : g ∈ S <;> simp [hg, pattern_nonneg hq u g]
  · intro g _
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hg : g ∈ S <;> simp [hg]

private lemma pattern_fiber (u : Fin n → Bool) (S T : Finset (Fin n)) (ht : T ⊆ S) :
    ∃! g, patternBits g = S ∧ wrongBits u g = T := by
  let g := fun i => if i ∈ S then some (if i ∈ T then !(u i) else u i) else none
  have hs : patternBits g = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [patternBits, g, hi]
  refine ⟨g, ⟨hs, ?_⟩, ?_⟩
  · ext i
    rw [wrongBits, hs]
    by_cases hi : i ∈ T
    · simp [g, hi, ht hi]
    · by_cases h : i ∈ S <;> simp [g, hi, h]
  · rintro f ⟨hf, he⟩
    funext i
    have h := Finset.ext_iff.mp hf i
    have k := Finset.ext_iff.mp he i
    cases ha : f i <;> cases hb : u i <;>
      simp [wrongBits, patternBits, ha, hb] at h k <;> simp [g, h, hb] <;> grind

private lemma sum_pattern_pairs (u : Fin n → Bool) (r : ℕ)
    (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ g, (if guessCount g = r then F (patternBits g) (wrongBits u g) else 0) =
      ∑ S ∈ powersetCard r univ, ∑ T ∈ S.powerset, F S T := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := patternBits) (t := powersetCard r univ)]
  · refine sum_congr rfl fun S hS => ?_
    rw [← sum_fiberwise_of_maps_to (g := wrongBits u) (t := S.powerset)]
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨g, ⟨hg, he⟩, hu⟩ := pattern_fiber u S T (mem_powerset.mp hT)
      have hc : guessCount g = r := (congrArg card hg).trans (mem_powersetCard.mp hS).2
      rw [sum_eq_single_of_mem g (by simp [hc, hg, he]), hg, he]
      intro f hf hne
      exact (hne (hu f ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2⟩)).elim
    · intro g hg
      rw [mem_powerset, ← (mem_filter.mp hg).2]
      exact filter_subset _ _
  · intro g hg
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hg).2⟩

private lemma pattern_total (hr : r ≤ n) (u : Fin n → Bool) (q : ℕ → ℝ) :
    ∑ g, patternWeight r q u g = ∑ j ∈ range (r+1), (r.choose j : ℝ) * q j := by
  unfold patternWeight
  rw [sum_pattern_pairs u r (fun _ T => q #T / n.choose r)]
  have h : ∀ S ∈ powersetCard r (univ : Finset (Fin n)), ∑ T ∈ S.powerset, q #T / n.choose r =
      (∑ j ∈ range (r+1), (r.choose j : ℝ) * q j) / n.choose r := by
    intro S hS
    rw [← sum_div, sum_powerset, (mem_powersetCard.mp hS).2]
    simp only [sum_powersetCard, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hr).ne')

private lemma pattern_probability (hr : r ≤ n) (hq : ∀ i ≤ r, 0 ≤ q i)
    (hm : ∑ i ∈ range (r+1), (r.choose i : ℝ) * q i = 1) (u : Fin n → Bool) :
    IsProbabilityMeasure (patternChannel n r q u) := by
  constructor
  rw [patternChannel, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => pattern_nonneg hq u g,
    pattern_total hr, hm, ENNReal.ofReal_one]

private lemma pattern_count_ae (hq : ∀ i ≤ r, 0 ≤ q i)
    (hp : ∀ u, IsProbabilityMeasure (patternChannel n r q u)) (u : Fin n → Bool) :
    ∀ᵐ g ∂(patternChannel n r q u), guessCount g = r := by
  have := hp u
  rw [ae_iff, ← measureReal_eq_zero_iff, pattern_event hq]
  refine sum_eq_zero fun g _ => ?_
  by_cases h : guessCount g = r <;> simp [patternWeight, h]

private lemma pattern_power (hr : r ≤ n) (hq : ∀ i ≤ r, 0 ≤ q i) :
    auditPower (patternChannel n r q) id r = q 0 := by
  have h : ∀ u, (patternChannel n r q u).real {g | r ≤ correctGuesses u (id g)} = q 0 := by
    intro u
    rw [pattern_event hq]
    let f := fun j => if j = 0 then q j else 0
    refine Eq.trans ?_ ((pattern_total hr u f).trans ?_)
    · refine sum_congr rfl fun g _ => ?_
      have := wrong_count u g
      by_cases hg : guessCount g = r
      · have he : r ≤ correctGuesses u g ↔ #(wrongBits u g) = 0 := by omega
        simp [patternWeight, f, hg, he, ite_div]
      · simp [patternWeight, hg]
    · simp [f]
  unfold auditPower
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  have hn : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private lemma pattern_update (u : Fin n → Bool) (i : Fin n) (a : Bool)
    (g : Fin n → Option Bool) :
    #(wrongBits (Function.update u i a) g) ≤ #(wrongBits u g) + 1 := by
  have h : wrongBits (Function.update u i a) g ⊆ insert i (wrongBits u g) := by
    intro j hj
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    · exact mem_insert.mpr (.inr (by simpa [wrongBits, Function.update_of_ne hji] using hj))
  exact (card_le_card h).trans (card_insert_le _ _)

private lemma pattern_patient (n : ℕ) (hq : ∀ i ≤ r, 0 ≤ q i)
    (h : ∀ j ≤ r, ∀ k ≤ r, k ≤ j + 1 → j ≤ k + 1 → q j ≤ exp ε * q k) :
    SecretDP ε 0 (patternChannel n r q) := by
  classical
  intro u i a S _
  rw [pattern_event hq, pattern_event hq, add_zero, mul_sum]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : g ∈ S
  · by_cases hc : guessCount g = r
    · have h₁ := pattern_update u i a g
      have h₂ := pattern_update (Function.update u i a) i (u i) g
      rw [Function.update_idem, Function.update_eq_self] at h₂
      have hu := wrong_count u g
      have hv := wrong_count (Function.update u i a) g
      simp only [hg, ite_true, patternWeight, hc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h _ (by omega) _ (by omega) h₁ h₂) (Nat.cast_nonneg _)
    · simp [patternWeight, hc]
  · simp [hg]

private lemma shifted_count (u v : Fin n → Bool) (g : Fin n → Option Bool) :
    let D := univ.filter fun i => u i ≠ v i
    let T := wrongBits u g
    card (wrongBits v g) = #(patternBits g ∩ D) - #(T ∩ D) + #(T \ D) := by
  intro D T
  have h : wrongBits v g = ((patternBits g ∩ D) \ (T ∩ D)) ∪ (T \ D) := by
    ext i
    cases hg : g i <;> cases hu : u i <;> cases hv : v i <;>
      simp [wrongBits, patternBits, T, D, hg, hu, hv]
  have hs : T ⊆ patternBits g := filter_subset _ _
  rw [h, card_union_of_disjoint, card_sdiff_of_subset (inter_subset_inter_right hs)]
  exact disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hj).2 (mem_inter.mp (mem_sdiff.mp hi).1).2

private lemma split_counts (S D : Finset (Fin n)) (f : ℕ → ℕ → ℕ) :
    ∑ T ∈ S.powerset, f #(T ∩ D) #(T \ D) =
      ∑ i ∈ range (#(S ∩ D) + 1), ∑ k ∈ range (#(S \ D) + 1),
        (#(S ∩ D)).choose i * ((#(S \ D)).choose k * f i k) := by
  calc
    _ = ∑ p ∈ (S ∩ D).powerset ×ˢ (S \ D).powerset, f #p.1 #p.2 := by
      refine sum_bij' (fun T _ => (T ∩ D, T \ D)) (fun p _ => p.2 ∪ p.1) ?_ ?_
        (fun T _ => sdiff_union_inter T D) ?_ (fun _ _ => rfl)
      · intro T hT
        simp only [mem_product, mem_powerset] at *
        grind
      · rintro ⟨A, B⟩ hp
        simp only [mem_product, mem_powerset] at *
        grind
      · rintro ⟨A, B⟩ hp
        simp only [mem_product, mem_powerset] at hp
        apply Prod.ext <;> ext <;> simp only [mem_union, mem_inter, mem_sdiff] <;> grind
    _ = _ := by
      rw [sum_product, sum_powerset]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_powersetCard i _ (fun a => ∑ B ∈ (S \ D).powerset, f a #B),
        smul_eq_mul, sum_powerset, mul_sum]
      simp only [sum_powersetCard, smul_eq_mul]

private lemma sum_overlap (D : Finset (Fin n)) (r : ℕ) (f : ℕ → ℕ) :
    ∑ S ∈ powersetCard r univ, f #(S ∩ D) =
      ∑ j ∈ range (r+1), (#D).choose j * (n - #D).choose (r-j) * f j := by
  rw [← sum_fiberwise_of_maps_to (g := fun S => #(S ∩ D)) (t := range (r+1))]
  · refine sum_congr rfl fun j hj => ?_
    have hjr := mem_range.mp hj
    let P := powersetCard j D ×ˢ powersetCard (r-j) (univ \ D)
    refine Eq.trans (b := ∑ _p ∈ P, f j) ?_ ?_
    · refine sum_bij' (fun S _ => (S ∩ D, S \ D)) (fun p _ => p.2 ∪ p.1) ?_ ?_
        (fun S _ => sdiff_union_inter S D) ?_ (fun S h => congrArg f (mem_filter.mp h).2)
      · intro S hS
        have := card_sdiff_add_card_inter S D
        simp only [P, mem_filter, mem_powersetCard, mem_product] at *
        grind
      · rintro ⟨A, B⟩ hp
        simp only [P, mem_product, mem_powersetCard] at hp
        have hd : Disjoint B A := by rw [disjoint_left]; grind
        have he : (B ∪ A) ∩ D = A := by ext; grind
        rw [mem_filter, mem_powersetCard, card_union_of_disjoint hd, he]
        exact ⟨⟨subset_univ _, by omega⟩, hp.1.2⟩
      · rintro ⟨A, B⟩ hp
        simp only [P, mem_product, mem_powersetCard] at hp
        apply Prod.ext <;> ext <;> simp only [mem_union, mem_inter, mem_sdiff] <;> grind
    · rw [sum_const, smul_eq_mul]
      simp [P, card_sdiff_of_subset (subset_univ D)]
  · intro S hS
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp hS).2]
    exact card_le_card inter_subset_left

private def overlapLoss (F : ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ∑ i ∈ range (j+1), ∑ k ∈ range (r-j+1),
    j.choose i * ((r-j).choose k * F (i+k) (j-i+k))

private def shiftLoss (F : ℕ → ℕ → ℕ) (n r d : ℕ) : ℕ :=
  ∑ j ∈ range (r+1), d.choose j * (n-d).choose (r-j) * overlapLoss F r j

private lemma sum_shift_loss (u v : Fin n → Bool) (r : ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ g, (if guessCount g = r then (F #(wrongBits u g) #(wrongBits v g) : ℝ) else 0) =
      (shiftLoss F n r #(univ.filter fun i => u i ≠ v i) : ℝ) := by
  let D := univ.filter fun i => u i ≠ v i
  let G := fun (S T : Finset (Fin n)) => F (#(T ∩ D) + #(T \ D))
    (#(S ∩ D) - #(T ∩ D) + #(T \ D))
  have he : ∀ g, F #(wrongBits u g) #(wrongBits v g) = G (patternBits g) (wrongBits u g) := by
    intro g
    unfold G
    rw [card_inter_add_card_sdiff, shifted_count u v g]
  simp_rw [he]
  rw [sum_pattern_pairs u r (fun S T => (G S T : ℝ))]
  have hs : ∑ S ∈ powersetCard r univ, ∑ T ∈ S.powerset, G S T = shiftLoss F n r #D := by
    unfold shiftLoss
    rw [← sum_overlap D r (overlapLoss F r)]
    refine sum_congr rfl fun S hS => ?_
    have ht : #(S \ D) = r - #(S ∩ D) := by
      have := card_sdiff_add_card_inter S D
      rw [(mem_powersetCard.mp hS).2] at this
      omega
    unfold G overlapLoss
    rw [split_counts S D (fun i k => F (i+k) (#(S ∩ D)-i+k)), ht]
  exact_mod_cast hs

private lemma pattern_hospital (hq : ∀ i ≤ r, 0 ≤ q i)
    (F : ℕ → ℕ → ℕ) {L : ℝ} (hL : 0 < L)
    (he : ∀ i k, q i ≤ exp η * q k + F i k / L)
    (hs : ∀ d ≤ n, (shiftLoss F n r d : ℝ) / L / n.choose r ≤ b) :
    HospitalApproxDP η b (patternChannel n r q) := by
  classical
  intro u v S _
  let z := fun g => (if guessCount g = r then
    (F #(wrongBits u g) #(wrongBits v g) : ℝ) else 0) / L / n.choose r
  have hz : ∀ g, 0 ≤ z g := by
    intro g
    unfold z
    split <;> positivity
  have hz' : ∑ g, z g ≤ b := by
    unfold z
    rw [← sum_div, ← sum_div, sum_shift_loss]
    exact hs _ ((card_filter_le _ _).trans_eq (by simp))
  rw [pattern_event hq, pattern_event hq, ← sum_filter, ← sum_filter]
  refine le_trans ?_ (add_le_add (le_refl _) ((sum_le_univ_sum_of_nonneg
    (s := univ.filter (· ∈ S)) hz).trans hz'))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : guessCount g = r
  · simp only [patternWeight, hg, ite_true, z, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (he _ _) (Nat.cast_nonneg _)
  · simp [patternWeight, hg, z]

private lemma certify_pattern (hr : r ≤ n) (w : ℕ → ℕ) {s a c t p m : ℕ}
    (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (hε : exp ε = (p : ℝ) / t) (hη : exp η = (c : ℝ) / a)
    (hm : ∑ i ∈ range (r+1), r.choose i * w i = s)
    (hp : ∀ i j : Fin (r+1), j.val ≤ i.val+1 → i.val ≤ j.val+1 → t*w i ≤ p*w j)
    (hh : ∀ d : Fin (n+1), shiftLoss (fun i k => a*w i - c*w k) n r d ≤ m)
    (hb : (m : ℝ) / (a * (s : ℝ)) / n.choose r ≤ b) :
    let M := patternChannel n r (fun i => (w i : ℝ) / s)
    (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP ε 0 M ∧ HospitalApproxDP η b M ∧
    (∀ u, ∀ᵐ g ∂(M u), guessCount g = r) ∧ auditPower M id r = (w 0 : ℝ) / s := by
  intro M
  have hq : ∀ i ≤ r, 0 ≤ (w i : ℝ) / s := fun _ _ => by positivity
  have hn : ∀ u, IsProbabilityMeasure (M u) := by
    apply pattern_probability hr hq
    simp only [← mul_div_assoc, ← sum_div]
    rw [div_eq_iff (by positivity : (s : ℝ) ≠ 0), one_mul]
    exact_mod_cast hm
  refine ⟨hn, pattern_patient n hq ?_, pattern_hospital hq
    (fun i k => a*w i - c*w k) (by positivity : (0 : ℝ) < a * (s : ℝ)) ?_ ?_,
    pattern_count_ae hq hn, pattern_power hr hq⟩
  · intro i hi j hj hji hij
    rw [hε]
    have h := hp ⟨i, by omega⟩ ⟨j, by omega⟩ hji hij
    change t * w i ≤ p * w j at h
    field_simp
    simpa only [mul_comm] using (show (t : ℝ) * w i ≤ p * (w j : ℝ) by exact_mod_cast h)
  · intro i k
    have h : a*w i ≤ c*w k + (a*w i - c*w k) := by omega
    have h' : (a : ℝ)*w i ≤ c*(w k : ℝ) + ↑(a*w i - c*w k) := by exact_mod_cast h
    rw [hη]
    field_simp
    linarith
  · intro d hd
    refine le_trans ?_ hb
    gcongr
    exact hh ⟨d, by omega⟩

private def fourWeights : ℕ → ℕ
  | 0 => 148
  | 1 => 81
  | _ => 90

/-- The per-pattern masses for two guesses. -/
def fourLaw (i : ℕ) : ℝ := fourWeights i / (400 : ℝ)

theorem four_witness :
    ∃ M : (Fin 4 → Bool) → Measure (Fin 4 → Option Bool),
      M = patternChannel 4 2 fourLaw ∧ (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP (log 2) 0 M ∧ HospitalApproxDP (log (3/2)) (1/20) M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g = 2) ∧ auditPower M id 2 = 37/100 := by
  refine ⟨patternChannel 4 2 fourLaw, rfl, ?_⟩
  have h := certify_pattern (by decide : 2 ≤ 4) fourWeights (s := 400)
    (a := 2) (c := 3) (t := 1) (p := 2) (m := 240) (b := 1/20)
    (ε := log 2) (η := log (3/2)) (by decide) (by decide) (by decide)
    (by norm_num [exp_log]) (by norm_num [exp_log]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num [Nat.choose])
  simp only [Nat.cast_ofNat, show (fourWeights 0 : ℝ) / 400 = 37/100 by
    norm_num [fourWeights]] at h
  exact h

theorem four_root : jointCeil 2 (log 2) (log (3/2)) 0 (1/20) = 11/30 := by
  apply (jointCeil_unique 2 (log 2) (log (3/2)) le_rfl (by norm_num : (0 : ℝ) ≤ 1/20)).unique
    (jointCeil_spec _ _ _ le_rfl (by norm_num))
  constructor
  · norm_num [Set.mem_Icc]
  · norm_num [jointPhi, sum_range_succ, Nat.choose, exp_log, max_def]

theorem partial_exceeds_root :
    ∃ M : (Fin 4 → Bool) → Measure (Fin 4 → Option Bool),
      (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP (log 2) 0 M ∧
      HospitalApproxDP (log (3/2)) (1/20) M ∧ (∀ u, ∀ᵐ g ∂(M u), guessCount g = 2) ∧
      jointCeil 2 (log 2) (log (3/2)) 0 (1/20) < auditPower M id 2 := by
  obtain ⟨M, _, hm, hp, hh, hg, hx⟩ := four_witness
  exact ⟨M, hm, hp, hh, hg, by rw [four_root, hx]; norm_num⟩

private lemma hospital_reversal (hr : r ≤ n) (hq : ∀ i ≤ r, 0 ≤ q i)
    (hh : HospitalApproxDP η b (patternChannel n r q)) :
    q 0 ≤ exp η * q r + b := by
  let u : Fin n → Bool := fun _ => false
  let v : Fin n → Bool := fun _ => true
  let A := {g | wrongBits u g = ∅}
  have he (x : Fin n → Bool) (i : ℕ)
      (h : ∀ g, guessCount g = r → wrongBits u g = ∅ → #(wrongBits x g) = i) :
      (patternChannel n r q x).real A = q i := by
    unfold A
    rw [pattern_event hq]
    refine Eq.trans ?_ ((pattern_total hr u (fun j => if j = 0 then q i else 0)).trans (by simp))
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : guessCount g = r
    · by_cases hw : wrongBits u g = ∅
      · simp [patternWeight, hg, h g hg hw, hw]
      · simp [patternWeight, hg, hw]
    · simp [patternWeight, hg]
  have hu := he u 0 fun _ _ hw => card_eq_zero.mpr hw
  have hv : (patternChannel n r q v).real A = q r := by
    apply he
    intro g hg hw
    have h := shifted_count u v g
    simpa [u, v, hw, show #(patternBits g) = r from hg] using h
  rw [← hu, ← hv]
  exact hh u v A (by trivial)

theorem four_nonmonotone : fourLaw 1 < fourLaw 2 ∧ (11 : ℝ)/30 < fourLaw 0 := by
  norm_num [fourLaw, fourWeights]

/-- Only the last monotonicity inequality and the hospital guarantee are needed. -/
theorem four_monotone_bound (q : ℕ → ℝ) (hq : ∀ i ≤ 2, 0 ≤ q i)
    (hm : q 0 + 2 * q 1 + q 2 = 1) (hmono : q 2 ≤ q 1)
    (hh : HospitalApproxDP (log (3/2)) (1/20) (patternChannel 4 2 q)) :
    q 0 ≤ 11/30 := by
  have h := hospital_reversal (by decide) hq hh
  rw [exp_log (by norm_num)] at h
  linarith

private def tenWeights : ℕ → ℕ
  | 0 => 4004
  | 1 => 2288
  | 2 => 1308
  | 3 => 841
  | 4 => 1276
  | 5 => 892
  | _ => 1336

/-- The per-pattern masses for six guesses. -/
def tenLaw (i : ℕ) : ℝ := tenWeights i / (80000 : ℝ)

theorem ten_witness :
    ∃ M : (Fin 10 → Bool) → Measure (Fin 10 → Option Bool),
      M = patternChannel 10 6 tenLaw ∧ (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP (log (7/4)) 0 M ∧ HospitalApproxDP (log 3) (1/100) M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g = 6) ∧
      auditPower M id 6 = 1001/20000 ∧ 1/20 < auditPower M id 6 := by
  refine ⟨patternChannel 10 6 tenLaw, rfl, ?_⟩
  have h := certify_pattern (by decide : 6 ≤ 10) tenWeights (s := 80000)
    (a := 1) (c := 3) (t := 4) (p := 7) (m := 168000) (b := 1/100)
    (ε := log (7/4)) (η := log 3) (by decide) (by decide) (by decide)
    (by norm_num [exp_log]) (by norm_num [exp_log]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num [Nat.choose])
  simp only [Nat.cast_ofNat, show (tenWeights 0 : ℝ) / 80000 = 1001/20000 by
    norm_num [tenWeights]] at h
  obtain ⟨hm, hp, hh, hg, hx⟩ := h
  exact ⟨hm, hp, hh, hg, hx, lt_of_lt_of_eq (by norm_num : (1 : ℝ)/20 < 1001/20000) hx.symm⟩

private lemma patient_step (hr : r ≤ n) (hq : ∀ i ≤ r, 0 ≤ q i)
    (hp : SecretDP ε 0 (patternChannel n r q)) {j : ℕ} (hj : j < r) :
    q j ≤ exp ε * q (j+1) := by
  let u : Fin n → Bool := fun _ => false
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr
    (show r ≤ #(univ : Finset (Fin n)) by simpa using hr)
  have hs := (mem_powersetCard.mp hS).2
  obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr (show j ≤ #S by omega)
  obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (show #T < #S by omega)
  obtain ⟨g, ⟨hg, he⟩, _⟩ := pattern_fiber u S T ht
  have hgi : g i = some (u i) := by
    by_contra h
    exact hi' (by rw [← he, wrongBits, hg]; exact mem_filter.mpr ⟨hi, h⟩)
  have hv : wrongBits (Function.update u i true) g = insert i T := by
    ext k
    by_cases h : k = i
    · subst k
      simp [wrongBits, hg, hi, hgi, u]
    · rw [← he]
      simp [wrongBits, h]
  have h := hp u i true {g} (by trivial)
  rw [pattern_event hq, pattern_event hq] at h
  have hgr : guessCount g = r := (congrArg card hg).trans hs
  simp only [Set.mem_singleton_iff, sum_ite_eq', mem_univ, ite_true, patternWeight, hgr,
    he, hc, hv, card_insert_of_notMem hi', add_zero, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by exact_mod_cast Nat.choose_pos hr :
    (0 : ℝ) < n.choose r)).mp h

theorem ten_monotone_bound (q : ℕ → ℝ) (hq : ∀ i ≤ 6, 0 ≤ q i)
    (hm : ∑ i ∈ range 7, (Nat.choose 6 i : ℝ) * q i = 1) (hmono : AntitoneOn q (Set.Iic 6))
    (hp : SecretDP (log (7/4)) 0 (patternChannel 10 6 q))
    (hh : HospitalApproxDP (log 3) (1/100) (patternChannel 10 6 q)) :
    q 0 ≤ 931/19050 ∧ (931 : ℝ)/19050 < 1/20 := by
  have h₀ := patient_step (by decide) hq hp (by decide : 0 < 6)
  have h₁ := patient_step (by decide) hq hp (by decide : 1 < 6)
  have h := hospital_reversal (by decide) hq hh
  have ht (i : ℕ) (hi : i ≤ 6) : q 6 ≤ q i :=
    hmono (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr (le_refl 6)) hi
  norm_num [exp_log, sum_range_succ, Nat.choose] at h₀ h₁ h hm
  exact ⟨by linarith [ht 3 (by decide), ht 4 (by decide), ht 5 (by decide)], by norm_num⟩

private def fullWeights : ℕ → ℕ
  | 0 => 300
  | 1 => 75
  | 2 => 29
  | 3 => 29
  | _ => 60

/-- The per-pattern masses when all four patients are guessed. -/
def fullLaw (i : ℕ) : ℝ := fullWeights i / (950 : ℝ)

theorem full_witness :
    ∃ M : (Fin 4 → Bool) → Measure (Fin 4 → Option Bool),
      M = patternChannel 4 4 fullLaw ∧ (∀ u, IsProbabilityMeasure (M u)) ∧
      SecretDP (log 4) 0 M ∧ HospitalApproxDP (log (5/4)) (2/5) M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g = 4) ∧ auditPower M id 4 = 6/19 := by
  refine ⟨patternChannel 4 4 fullLaw, rfl, ?_⟩
  have h := certify_pattern (by decide : 4 ≤ 4) fullWeights (s := 950)
    (a := 4) (c := 5) (t := 1) (p := 4) (m := 1520) (b := 2/5)
    (ε := log 4) (η := log (5/4)) (by decide) (by decide) (by decide)
    (by norm_num [exp_log]) (by norm_num [exp_log]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num [Nat.choose])
  simp only [Nat.cast_ofNat, show (fullWeights 0 : ℝ) / 950 = 6/19 by
    norm_num [fullWeights]] at h
  exact h

theorem full_nonmonotone : fullLaw 3 < fullLaw 4 ∧ (71 : ℝ)/230 < fullLaw 0 := by
  norm_num [fullLaw, fullWeights]

private lemma full_hospital_ball (hq : ∀ i ≤ 4, 0 ≤ q i)
    (hh : HospitalApproxDP η b (patternChannel 4 4 q)) :
    q 0 + 4 * q 1 ≤ exp η * (q 4 + 4 * q 3) + b := by
  let u : Fin 4 → Bool := fun _ => false
  let v : Fin 4 → Bool := fun _ => true
  let A := {g | #(wrongBits u g) ≤ 1}
  have he (x : Fin 4 → Bool) (f : ℕ → ℕ)
      (h : ∀ g, guessCount g = 4 → #(wrongBits x g) = f #(wrongBits u g)) :
      (patternChannel 4 4 q x).real A = q (f 0) + 4 * q (f 1) := by
    unfold A
    rw [pattern_event hq]
    refine Eq.trans ?_ ((pattern_total (le_refl 4) u
      (fun j => if j ≤ 1 then q (f j) else 0)).trans (by
        norm_num [sum_range_succ, Nat.choose]))
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : guessCount g = 4
    · simp [patternWeight, hg, h g hg]
    · simp [patternWeight, hg]
  have hu := he u id fun _ _ => rfl
  have hv := he v (fun i => 4 - i) (by
    intro g hg
    have ht (s : Finset (Fin 4)) : s \ univ = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (subset_univ s)
    simpa [u, v, ht, show #(patternBits g) = 4 from hg] using shifted_count u v g)
  have h := hh u v A (by trivial)
  rw [hu, hv] at h
  exact h

theorem full_monotone_bound (q : ℕ → ℝ) (hq : ∀ i ≤ 4, 0 ≤ q i)
    (hm : ∑ i ∈ range 5, (Nat.choose 4 i : ℝ) * q i = 1) (hmono : AntitoneOn q (Set.Iic 4))
    (hp : SecretDP (log 4) 0 (patternChannel 4 4 q))
    (hh : HospitalApproxDP (log (5/4)) (2/5) (patternChannel 4 4 q)) :
    q 0 ≤ 71/230 := by
  have h₀ := patient_step (by decide) hq hp (by decide : 0 < 4)
  have h := full_hospital_ball hq hh
  have h₃ : q 3 ≤ q 2 := hmono (by decide) (by decide) (by decide)
  have h₄ : q 4 ≤ q 3 := hmono (by decide) (by decide) (by decide)
  norm_num [exp_log, sum_range_succ, Nat.choose] at h₀ h hm
  linear_combination (25/138) * hm + (22/69) * h + (1/2) * h₀ + (25/23) * h₃ + (5/23) * h₄

theorem full_root :
    jointCeil 4 (log 4) (log (5/4)) 0 (2/5) = 528/1295 ∧ fullLaw 0 ≤ 528/1295 := by
  refine ⟨?_, by norm_num [fullLaw, fullWeights]⟩
  apply (jointCeil_unique 4 (log 4) (log (5/4)) le_rfl (by norm_num : (0 : ℝ) ≤ 2/5)).unique
    (jointCeil_spec _ _ _ le_rfl (by norm_num))
  constructor
  · norm_num [Set.mem_Icc]
  · norm_num [jointPhi, sum_range_succ, Nat.choose, exp_log, max_def]

private def fullMonoWeights : ℕ → ℕ
  | 0 => 284
  | 1 => 71
  | _ => 32

theorem full_monotone_attained :
    ∃ q : ℕ → ℝ, (∀ i ≤ 4, 0 ≤ q i) ∧ (∑ i ∈ range 5, (Nat.choose 4 i : ℝ) * q i) = 1 ∧
      AntitoneOn q (Set.Iic 4) ∧ q 0 = 71/230 ∧
      let M := patternChannel 4 4 q
      (∀ u, IsProbabilityMeasure (M u)) ∧ SecretDP (log 4) 0 M ∧
      HospitalApproxDP (log (5/4)) (2/5) M ∧
      (∀ u, ∀ᵐ g ∂(M u), guessCount g = 4) ∧ auditPower M id 4 = 71/230 := by
  refine ⟨fun i => (fullMonoWeights i : ℝ) / 920, fun _ _ => by positivity,
    ?_, ?_, by norm_num [fullMonoWeights], ?_⟩
  · norm_num [sum_range_succ, Nat.choose, fullMonoWeights]
  · intro i hi j hj hij
    have hw : ∀ a b : Fin 5, a.val ≤ b.val → fullMonoWeights b ≤ fullMonoWeights a := by
      decide +kernel
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Nat.cast_le.mpr (hw ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ hij)
  · have h := certify_pattern (by decide : 4 ≤ 4) fullMonoWeights (s := 920)
      (a := 4) (c := 5) (t := 1) (p := 4) (m := 1472) (b := 2/5)
      (ε := log 4) (η := log (5/4)) (by decide) (by decide) (by decide)
      (by norm_num [exp_log]) (by norm_num [exp_log]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by norm_num [Nat.choose])
    simp only [Nat.cast_ofNat, show (fullMonoWeights 0 : ℝ) / 920 = 71/230 by
      norm_num [fullMonoWeights]] at h
    exact h

section Reporting

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- The report probability averaged over the uniform input. -/
def reportChance (M : (ι → Bool) → Measure Ω) (G : Ω → ι → Option Bool) (r : ℕ) : ℝ :=
  (∑ u, (M u).real {ω | guessCount (G ω) = r}) / Fintype.card (ι → Bool)

private def maskInput (u z : ι → Bool) (i : ι) : Bool := xor (u i) (z i)

private def maskGuess (z : ι → Bool) (g : ι → Option Bool) (i : ι) : Option Bool :=
  (g i).map fun a => xor a (z i)

private lemma mask_sum (u : ι → Bool) (f : (ι → Bool) → ℝ) :
    ∑ z, f (maskInput u z) = ∑ z, f z := by
  have h : Function.Involutive (maskInput u) := by
    intro z
    funext i
    unfold maskInput
    cases u i <;> cases z i <;> rfl
  exact Equiv.sum_comp h.toPerm f

omit [Fintype ι] in
private lemma mask_update (u z : ι → Bool) (i : ι) (a : Bool) :
    maskInput (Function.update u i a) z = Function.update (maskInput u z) i (xor a (z i)) := by
  funext j
  by_cases h : j = i <;> simp [maskInput, h]

omit [DecidableEq ι] in
private lemma mask_count (z : ι → Bool) (g : ι → Option Bool) :
    guessCount (maskGuess z g) = guessCount g := by
  simp [guessCount, maskGuess]

omit [DecidableEq ι] in
private lemma mask_score (u z : ι → Bool) (g : ι → Option Bool) :
    correctGuesses u (maskGuess z g) = correctGuesses (maskInput u z) g := by
  have h (i : ι) : maskGuess z g i = some (u i) ↔ g i = some (maskInput u z i) := by
    unfold maskGuess maskInput
    cases g i with
    | none => simp
    | some a => cases a <;> cases u i <;> cases z i <;> decide
  unfold correctGuesses
  exact congrArg card (filter_congr fun i _ => h i)

omit [DecidableEq ι] in
private lemma guess_preimages (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (B : Set (ι → Option Bool)) : MeasurableSet (G ⁻¹' B) := by
  rw [← Set.biUnion_preimage_singleton]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite _) fun g _ => hG g

private lemma report_channel [MeasurableSpace (ι → Option Bool)] [DiscreteMeasurableSpace (ι → Option Bool)]
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (R : Set Ω) {c : ℝ} (hc : 0 < c) :
    ∃ N : (ι → Bool) → Measure (ι → Option Bool), ∀ u B,
      (N u).real B = (∑ z, (M (maskInput u z)).real ((maskGuess z ∘ G) ⁻¹' B ∩ R)) / c := by
  have ht (z : ι → Bool) : Measurable (maskGuess z ∘ G) :=
    fun B _ => guess_preimages G hG (maskGuess z ⁻¹' B)
  refine ⟨fun u => ENNReal.ofReal c⁻¹ • ∑ z,
    ((M (maskInput u z)).restrict R).map (maskGuess z ∘ G), ?_⟩
  intro u B
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum, inv_mul_eq_div]
  · congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [Measure.map_apply (ht z) hB, Measure.restrict_apply ((ht z) hB)]
    rfl
  · exact fun _ _ => measure_ne_top _ _

omit [DecidableEq ι] in
private lemma correct_le_count (u : ι → Bool) (g : ι → Option Bool) :
    correctGuesses u g ≤ guessCount g := by
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp [(mem_filter.mp hi).2]

/-- With at most `r` guesses, reaching `r` correct guesses entails a report.
The report probability is an input average. -/
theorem report_upper {δ ρ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (M : (ι → Bool) → Measure Ω) [∀ u, IsProbabilityMeasure (M u)]
    (hp : SecretDP ε δ M) (hh : HospitalSecretDP η M)
    (G : Ω → ι → Option Bool) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hr : ∀ u, ∀ᵐ ω ∂(M u), guessCount (G ω) ≤ r) (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card ι)
    (hρ : 0 < ρ) (havg : reportChance M G r = ρ) :
    auditPower M G r ≤ ρ * jointCeil r ε η (Fintype.card ι * δ / (r * ρ)) 0 := by
  classical
  let _ : MeasurableSpace (ι → Option Bool) := ⊤
  have : DiscreteMeasurableSpace (ι → Option Bool) := ⟨fun _ => trivial⟩
  let R := {ω | guessCount (G ω) = r}
  have hR : MeasurableSet R := guess_preimages G hG {g | guessCount g = r}
  let m : ℝ := Fintype.card (ι → Bool)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hc : 0 < m * ρ := mul_pos hm hρ
  obtain ⟨N, he⟩ := report_channel M G hG R hc
  have hn : ∀ u, IsProbabilityMeasure (N u) := by
    intro u
    refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
    change (N u).real Set.univ = 1
    rw [he]
    simp only [Set.preimage_univ, Set.univ_inter]
    rw [mask_sum u (fun v => (M v).real R), div_eq_iff hc.ne', one_mul, mul_comm]
    exact (div_eq_iff hm.ne').mp havg
  have hB (z : ι → Bool) (B : Set (ι → Option Bool)) :
      MeasurableSet ((maskGuess z ∘ G) ⁻¹' B ∩ R) :=
    (guess_preimages G hG (maskGuess z ⁻¹' B)).inter hR
  have hh' : HospitalSecretDP η N := by
    intro u v B _
    rw [he, he, ← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun z _ =>
      hh (maskInput u z) (maskInput v z) _ (hB z B)) hc.le
  have hp' : SecretDP ε (δ / ρ) N := by
    intro u i a B _
    rw [he, he, ← mul_div_assoc, show δ / ρ = (∑ _z : ι → Bool, δ) / (m * ρ) by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact (mul_div_mul_left δ ρ hm.ne').symm, ← add_div, mul_sum, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hc.le
    refine sum_le_sum fun z _ => ?_
    rw [mask_update]
    exact hp _ _ _ _ (hB z B)
  have hr' : ∀ u, ∀ᵐ g ∂(N u), guessCount (id g) ≤ r := by
    intro u
    have := hn u
    rw [ae_iff, ← measureReal_eq_zero_iff, he]
    apply div_eq_zero_iff.mpr
    left
    refine sum_eq_zero fun z _ => ?_
    have h : (maskGuess z ∘ G) ⁻¹' {g | ¬guessCount (id g) ≤ r} ∩ R = ∅ := by
      ext ω
      simp [R, mask_count]
      omega
    rw [h, measureReal_empty]
  have hx (u : ι → Bool) :
      (N u).real {g | r ≤ correctGuesses u (id g)} = auditPower M G r / ρ := by
    rw [he, auditPower, div_div, ← mask_sum u
      (fun v => (M v).real {ω | r ≤ correctGuesses v (G ω)})]
    refine congrArg (· / (m * ρ)) (sum_congr rfl fun z _ => measureReal_congr ?_)
    filter_upwards [hr (maskInput u z)] with ω hω
    change (r ≤ correctGuesses u (maskGuess z (G ω)) ∧ guessCount (G ω) = r) =
      (r ≤ correctGuesses (maskInput u z) (G ω))
    rw [mask_score]
    have := correct_le_count (maskInput u z) (G ω)
    exact propext ⟨And.left, fun h => ⟨h, by omega⟩⟩
  have heq : auditPower N id r = auditPower M G r / ρ := by
    unfold auditPower at hx ⊢
    rw [sum_congr rfl (fun u _ => hx u), sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hm.ne'
  have h := joint_audit_upper hε (div_nonneg hδ hρ.le) N hp' hh' id
    (fun _ => by trivial) hr' hr1 hrn
  rw [heq, div_le_iff₀ hρ, mul_comm _ ρ] at h
  rwa [show (Fintype.card ι : ℝ) * δ / (r * ρ) = Fintype.card ι * (δ / ρ) / r by ring]

theorem report_seven :
    jointCeil 7 (log 2) (log 10) (100 * (1/100000) / (7 * (1/100))) 0 = 15/262 := by
  have hd : (0 : ℝ) ≤ 100 * (1/100000) / (7 * (1/100)) := by norm_num
  apply (jointCeil_unique 7 (log 2) (log 10) hd le_rfl).unique
    (jointCeil_spec _ _ _ hd le_rfl)
  constructor
  · norm_num [Set.mem_Icc]
  · norm_num [jointPhi, sum_range_succ, Nat.choose, exp_log, max_def]

end Reporting

end

end DPLean.MonotoneObstruction
