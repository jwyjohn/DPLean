import DPLean.Auditing.OneRun
import DPLean.Core.GaussianTight
import DPLean.Core.GDPTest
import DPLean.OneDirection.RandomShift

/-!
# A limit on the power of every valid privacy audit

## The setting

Fix the input space, the output space, the neighbour relation and the law of the audit state. The state contains the audit inputs
(for example the secret bits of the canaries) and the private random numbers of the auditor. It determines all `R ≥ 1` inputs before
the first run. For a given state the `R` runs of the mechanism `M` are independent. The auditor tests the hypothesis "`M` is
`(ε₀, δ₀)`-DP". The test can be any measurable randomized function of the state and the `R` outputs. The test is *valid at level
`α`* if it rejects with probability at most `α` for each Markov kernel on these two spaces that is `(ε₀, δ₀)`-DP
(`Audit.ValidAt`). The *power* against `M` is the probability that the test rejects `M` (`Audit.rejectProb`).

The profile `δ_M(ε)` is the smallest `δ` such that `M` is `(ε, δ)`-DP (`profile`, `profile_le_iff`).

## The results

* `Audit.power_le_oneRun`: for one run, `power ≤ α * max (1, δ_M(ε₀) / δ₀)`. The hypotheses are `ε₀ ≥ 0` and `δ₀ > 0`.
* `Audit.power_le`: for `R` independent runs, `power ≤ min {1, α * max (1, δ_M(ε₀) / δ₀) ^ R}`. The runs can use the same
  input or fresh inputs.
* `Audit.power_le_of_profile`: the hypothesis is a full profile `d₀` on `[0, ∞)`. Let
  `lam = min {1, inf d₀(ε) / δ_M(ε)}`, where the infimum is over the `ε ≥ 0` with `δ_M(ε) > 0`. An empty infimum gives `lam = 1`.
  If `lam > 0`, the limit is `min {1, α / lam ^ R}`.
* `Audit.ratio_ge_of_power`: the power `β > α` needs `(δ_M(ε₀) / δ₀) ^ R ≥ β / α`.
* `Audit.nineteen_mul_le_profile`: the numbers `α = 1/20` and `β = 19/20` for one run and `0 < δ₀ ≤ 1`:
  `19 * δ₀ ≤ δ_M(ε₀)`.
* `secret_power_le`: the limit for one run in the model of `DPLean.Auditing.OneRun` (many uniform independent secrets from a finite
  alphabet). The rejection event can be any measurable event that depends on the secrets and the output. The number `δ` is any
  budget that `M` satisfies.
* `gdpOne_power_four`, `gdpOne_power_37`, `gaussBit_not_dp`: an example with numbers. For an audit with one run, `δ₀ = 10⁻⁵` and
  level `1/20`, each 1-GDP mechanism is rejected with probability at most `1/4` for `ε₀ = 4`, and at most `4/5` for `ε₀ = 3.7`.
  But the Gaussian mechanism with the output laws `N(0, 1)` and `N(1, 1)` is not `(4.3, 10⁻⁵)`-DP.
* `oneRun_factor_sharp`: let `ε₀ ≥ 0` and `0 < α ≤ δ₀ ≤ d ≤ 1`. Over all finite input and output spaces, all mechanisms with
  `δ_M(ε₀) = d` and all valid audits with one run, the least upper bound of the power is `α d / δ₀`. The examples come near to this
  value when the alphabet of the secret grows. The theorem does not say that a mechanism attains it.

## What this means for an audit of user-level private fine-tuning

At level `0.05`, a valid audit with one training run needs `δ_M(ε₀) ≥ 19 δ₀` for a power of at least `0.95`. This necessary
condition holds for each choice of the canaries, the attack and the statistic in this model. So it is one possible reason for a gap
between the audit result and the proved `ε`: the gap is not always a weakness of the attack. The theorem does not list all the
changes that can improve an audit.

## The proof

Let `lam = 1 / max {1, δ_M(ε₀) / δ₀}`. The mechanism `mixKernel lam M N` runs `M` with probability `lam`, and otherwise it gives a
sample from a fixed law `N` that does not depend on the input. Its profile is at most `lam * δ_M(ε)` for each `ε ≥ 0` (it can be
smaller). So the mixture is `(ε₀, δ₀)`-DP, and the test rejects it with probability at most `α`. In `R` runs all the independent
coins select `M` with probability `lam ^ R`. Thus `lam ^ R * power ≤ α`. The coin is
private, so the output space does not change. The example uses the tail bounds `stdNormalCDF_neg_le` and
`le_stdNormalCDF_neg`.

## Limits

* The theorem bounds the probability of rejection over repetitions of the experiment. One realization can still reject the
  hypothesis, or give a large reported value.
* The hypothesis contains all `(ε₀, δ₀)`-DP mechanisms. The limit does not apply to a test that is valid only for a smaller
  class, for example for mechanisms with independent canaries.
* For one fixed mechanism the limit can be loose.
* The inputs do not depend on the earlier outputs. The adaptive protocol is not in this file.
* `oneRun_factor_sharp` is for one run and `0 < α ≤ δ₀ ≤ d ≤ 1`. The referee report `reviews/codex_scan8_audit_check.md`
  (Section 2.4) proves on paper that ideal independent Gaussian canaries approach the limit for all `0 < α < 1` when the number of
  canaries grows. Its construction for `R` runs uses fresh independent audit inputs in each run. It gives no sharpness for one
  secret vector that is used again. This result is not in this file.

## Earlier work

The result is partly known. Steinke, Nasr and Jagielski, *Privacy Auditing with One (1) Training Run* (arXiv 2305.08846v1,
Algorithm 4 and the text near it), give the essential construction with common randomness. For `0 < m δ ≤ r β` it shows the factor
`m / (r β)` on `δ` (their `β` is the probability of a branch, not the power). We did not find there the inequality for all tests or
the theorem for `R` runs. arXiv 2503.07199v4 studies the efficacy of audits and has an all-or-nothing example. arXiv 2501.17750v1
studies the transmission of bits and has an audit principle with an independence hypothesis. arXiv 2606.12733 studies Gaussian
approximations for white-box canary observations; we did not find a universal limit on the power there.

One possibly related document was **not read**: *Few-run privacy auditing: trading off computational cost and tightness*. We know
its title only from an internship listing, which links to a PDF. So an overlap with the theorem for `R` runs is possible.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace DPLean

variable {S Ω Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]

/-! ### Definitions -/

/-- The privacy profile of a mechanism: the largest hockey-stick divergence `sup_A (M b A - e^ε M a A)` over the
ordered neighbours `Adj a b`. It is the smallest `δ` such that `M` is `(ε, δ)`-DP (`profile_le_iff`). -/
noncomputable def profile (Adj : S → S → Prop) (M : S → Measure Ω) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (a : S) (b : S) (_ : Adj a b), hockeyStick ε (M b) (M a)

/-- An audit with `R` runs. The protocol state `θ` has the law `law`. It contains the audit inputs and, if necessary, the
private random numbers of the auditor. Run `i` has the input `input θ i`. All runs can have the same input, or each run can
have a fresh input. The test sees `θ` and the `R` outputs and rejects with the probability `reject (θ, y)`. -/
structure Audit (S Ω Θ : Type*) [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ] (R : ℕ) where
  /-- The law of the protocol state. -/
  law : Measure Θ
  /-- The law is a probability law. -/
  isProb : IsProbabilityMeasure law
  /-- The input of each run. -/
  input : Θ → Fin R → S
  /-- The inputs are measurable. -/
  measurable_input : Measurable input
  /-- The probability that the test rejects. -/
  reject : Θ × (Fin R → Ω) → ℝ≥0∞
  /-- The test is measurable. -/
  measurable_reject : Measurable reject
  /-- The test has values in `[0, 1]`. -/
  reject_le_one : ∀ x, reject x ≤ 1

/-- The rejection probability of the audit if the mechanism is `M`. The `R` runs are independent for a given `θ`. -/
noncomputable def Audit.rejectProb {R : ℕ} (A : Audit S Ω Θ R) (M : S → Measure Ω) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ y, A.reject (θ, y) ∂(Measure.pi fun i => M (A.input θ i)) ∂A.law

/-- The audit has level `α` for the hypothesis "the mechanism is `(ε, d₀ ε)`-DP for each `ε ∈ T`". The mechanisms are all
Markov kernels with the same input space and the same output space. -/
def Audit.ValidOn {R : ℕ} (A : Audit S Ω Θ R) (Adj : S → S → Prop) (T : Set ℝ) (d₀ : ℝ → ℝ≥0∞) (α : ℝ≥0∞) : Prop :=
  ∀ N : Kernel S Ω, IsMarkovKernel N → (∀ ε ∈ T, DP Adj (Curve.approx ε (d₀ ε)) N) → A.rejectProb N ≤ α

/-- The audit has level `α` for the hypothesis "the mechanism is `(ε₀, δ₀)`-DP". -/
def Audit.ValidAt {R : ℕ} (A : Audit S Ω Θ R) (Adj : S → S → Prop) (ε₀ : ℝ) (δ₀ α : ℝ≥0∞) : Prop :=
  ∀ N : Kernel S Ω, IsMarkovKernel N → DP Adj (Curve.approx ε₀ δ₀) N → A.rejectProb N ≤ α

/-- The mechanism that runs `M` with probability `lam` and otherwise samples from `N`. The coin is private. The output
space does not change. -/
noncomputable def mixKernel (lam : ℝ≥0∞) (M : Kernel S Ω) (N : Measure Ω) : Kernel S Ω where
  toFun s := lam • M s + (1 - lam) • N
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((M.measurable_coe hA).const_mul _).add_const _

/-! ### The profile and the mixture -/

omit [MeasurableSpace S] in
/-- `profile Adj M ε ≤ δ` says that `M` is `(ε, δ)`-DP. -/
theorem profile_le_iff {Adj : S → S → Prop} {M : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} :
    profile Adj M ε ≤ δ ↔ DP Adj (Curve.approx ε δ) M := by
  simp only [profile, iSup_le_iff, hockeyStick_le_iff]
  exact Iff.rfl

omit [MeasurableSpace S] in
/-- A mechanism is `(ε, δ_M(ε))`-DP. -/
theorem dp_profile (Adj : S → S → Prop) (M : S → Measure Ω) (ε : ℝ) :
    DP Adj (Curve.approx ε (profile Adj M ε)) M := profile_le_iff.1 le_rfl

/-- The profile of a probability kernel is at most 1. -/
theorem profile_le_one (Adj : S → S → Prop) (M : Kernel S Ω) [IsMarkovKernel M] (ε : ℝ) : profile Adj M ε ≤ 1 :=
  profile_le_iff.2 fun _ _ _ _ _ => prob_le_one.trans le_add_self

theorem mixKernel_apply (lam : ℝ≥0∞) (M : Kernel S Ω) (N : Measure Ω) (s : S) :
    mixKernel lam M N s = lam • M s + (1 - lam) • N := rfl

theorem mixKernel_isMarkov {lam : ℝ≥0∞} (hl : lam ≤ 1) (M : Kernel S Ω) [IsMarkovKernel M] (N : Measure Ω)
    [IsProbabilityMeasure N] : IsMarkovKernel (mixKernel lam M N) :=
  ⟨fun s => ⟨by simp [mixKernel_apply, add_tsub_cancel_of_le hl]⟩⟩

/-- If `M` is `(ε, δ)`-DP, the mixture is `(ε, lam * δ)`-DP, for each `ε ≥ 0`. -/
theorem mixKernel_dp {Adj : S → S → Prop} {lam : ℝ≥0∞} {M : Kernel S Ω} {ε : ℝ} (hε : 0 ≤ ε) {δ : ℝ≥0∞}
    (h : DP Adj (Curve.approx ε δ) M) (N : Measure Ω) :
    DP Adj (Curve.approx ε (lam * δ)) (mixKernel lam M N) := by
  intro a b hab A hA
  have h1 := h hab hA
  have hE : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp hε
  simp only [mixKernel_apply, Curve.approx_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h1 ⊢
  calc lam * M b A + (1 - lam) * N A
      ≤ lam * (ENNReal.ofReal (Real.exp ε) * M a A + δ) + ENNReal.ofReal (Real.exp ε) * ((1 - lam) * N A) := by
        exact add_le_add (mul_le_mul_right h1 _) (le_mul_of_one_le_left zero_le hE)
    _ = _ := by ring

/-! ### The product law of `R` runs -/

/-- If each factor dominates `lam` times another factor, the product law dominates `lam ^ R` times the other product law. -/
theorem pow_smul_pi_le {R : ℕ} {lam : ℝ≥0∞} {P Q : Fin R → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    (h : ∀ i, lam • P i ≤ Q i) : lam ^ R • Measure.pi P ≤ Measure.pi Q := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 : (lam ^ R • Measure.pi P).toOuterMeasure ≤ OuterMeasure.pi fun i => (Q i).toOuterMeasure := by
    refine OuterMeasure.le_pi.2 fun s _ => ?_
    calc (lam ^ R • Measure.pi P) (univ.pi s) = ∏ i, lam * P i (s i) := by
          simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]
      _ ≤ ∏ i, Q i (s i) := Finset.prod_le_prod fun i _ => by simpa using h i (s i)
  calc (lam ^ R • Measure.pi P) A ≤ (OuterMeasure.pi fun i => (Q i).toOuterMeasure) A := h1 A
    _ = Measure.pi Q A := by rw [Measure.pi, toMeasure_apply _ _ hA]

/-- The rejection probability of the mixture is at least `lam ^ R` times the rejection probability of `M`. -/
theorem Audit.pow_mul_rejectProb_le {R : ℕ} (A : Audit S Ω Θ R) (lam : ℝ≥0∞) (M : Kernel S Ω) [IsMarkovKernel M]
    (N : Measure Ω) : lam ^ R * A.rejectProb M ≤ A.rejectProb (mixKernel lam M N) := by
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun θ => ?_)
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' (pow_smul_pi_le fun i => ?_) le_rfl
  exact Measure.le_add_right le_rfl

theorem Audit.rejectProb_le_one {R : ℕ} (A : Audit S Ω Θ R) (M : Kernel S Ω) [IsMarkovKernel M] :
    A.rejectProb M ≤ 1 := by
  have := A.isProb
  calc A.rejectProb M ≤ ∫⁻ _, 1 ∂A.law := lintegral_mono fun θ =>
        (lintegral_mono fun y => A.reject_le_one (θ, y)).trans (by simp)
    _ = 1 := by simp

/-! ### The limit on the power -/

/-- The core inequality. If `lam ≤ 1` and `lam * profile M ε ≤ d₀ ε` for each `ε ∈ T`, then `lam ^ R` times the power is at
most `α`. -/
theorem Audit.pow_mul_power_le {R : ℕ} (A : Audit S Ω Θ R) {Adj : S → S → Prop} {T : Set ℝ} (hT : ∀ ε ∈ T, 0 ≤ ε)
    {d₀ : ℝ → ℝ≥0∞} {α : ℝ≥0∞} (hA : A.ValidOn Adj T d₀ α) (M : Kernel S Ω) [IsMarkovKernel M] {lam : ℝ≥0∞}
    (hl : lam ≤ 1) (h : ∀ ε ∈ T, lam * profile Adj M ε ≤ d₀ ε) : lam ^ R * A.rejectProb M ≤ α := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have h1 : lam ^ R ≤ 1 := pow_le_one₀ zero_le hl
    exact (mul_le_of_le_one_left zero_le h1).trans (hA M inferInstance fun _ _ a => (hS.false a).elim)
  · refine (A.pow_mul_rejectProb_le lam M (M s₀)).trans (hA _ (mixKernel_isMarkov hl M _) fun ε hε => ?_)
    exact (mixKernel_dp (hT ε hε) (dp_profile Adj M ε) (M s₀)).mono (Curve.approx_mono le_rfl (h ε hε))

/-- **The limit on the power of every audit with `R` runs.** Let `ε₀ ≥ 0` and `δ₀ > 0`. If an audit has level `α` for all
`(ε₀, δ₀)`-DP mechanisms, then it rejects each mechanism `M` with probability at most
`min {1, α * max (1, δ_M(ε₀) / δ₀) ^ R}`. -/
theorem Audit.power_le {R : ℕ} (A : Audit S Ω Θ R) {Adj : S → S → Prop} {ε₀ : ℝ} (hε : 0 ≤ ε₀) {δ₀ α : ℝ≥0∞}
    (hδ : 0 < δ₀) (hA : A.ValidAt Adj ε₀ δ₀ α) (M : Kernel S Ω) [IsMarkovKernel M] :
    A.rejectProb M ≤ min 1 (α * max 1 (profile Adj M ε₀ / δ₀) ^ R) := by
  refine le_min (A.rejectProb_le_one M) ?_
  set F := max 1 (profile Adj M ε₀ / δ₀) with hF
  have hF1 : 1 ≤ F := le_max_left _ _
  have hFt : F ≠ ⊤ := max_ne_top ENNReal.one_ne_top
    (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (profile_le_one Adj M ε₀)) hδ.ne')
  have hF0 : F ≠ 0 := (zero_lt_one.trans_le hF1).ne'
  have key := A.pow_mul_power_le (T := {ε₀}) (d₀ := fun _ => δ₀) (lam := F⁻¹) (by simpa using hε)
    (fun N hN h => hA N hN (h ε₀ rfl)) M (ENNReal.inv_le_one.2 hF1) (by
      rintro ε rfl
      rcases eq_or_ne δ₀ ⊤ with rfl | ht
      · exact le_top
      rw [mul_comm, ← div_eq_mul_inv]
      refine ENNReal.div_le_of_le_mul ?_
      calc profile Adj M ε = δ₀ * (profile Adj M ε / δ₀) := (ENNReal.mul_div_cancel hδ.ne' ht).symm
        _ ≤ δ₀ * F := by gcongr; exact le_max_right _ _)
  rw [← ENNReal.inv_pow, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (pow_ne_zero _ hF0) (ENNReal.pow_ne_top hFt)] at key
  exact key

/-- The factor `lam` of a full profile `d₀`: `min {1, inf d₀ ε / δ_M(ε)}`. The infimum is over the `ε ≥ 0` with
`δ_M(ε) > 0`. An empty infimum gives `lam = 1`. -/
noncomputable def profileFactor (Adj : S → S → Prop) (M : S → Measure Ω) (d₀ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  min 1 (⨅ (ε : ℝ) (_ : 0 ≤ ε) (_ : 0 < profile Adj M ε), d₀ ε / profile Adj M ε)

/-- **The limit for a full privacy profile.** If an audit with `R` runs has level `α` for all mechanisms that are
`(ε, d₀ ε)`-DP for each `ε ≥ 0`, and if the factor `lam` is positive, then the power is at most `min {1, α / lam ^ R}`. -/
theorem Audit.power_le_of_profile {R : ℕ} (A : Audit S Ω Θ R) {Adj : S → S → Prop} {d₀ : ℝ → ℝ≥0∞} {α : ℝ≥0∞}
    (hA : A.ValidOn Adj (Ici 0) d₀ α) (M : Kernel S Ω) [IsMarkovKernel M] (hl : 0 < profileFactor Adj M d₀) :
    A.rejectProb M ≤ min 1 (α / profileFactor Adj M d₀ ^ R) := by
  refine le_min (A.rejectProb_le_one M) ?_
  have hl1 : profileFactor Adj M d₀ ≤ 1 := min_le_left _ _
  have key := A.pow_mul_power_le (fun _ h => h) hA M hl1 (fun ε hε => by
    rcases eq_or_ne (profile Adj M ε) 0 with h0 | h0
    · simp [h0]
    refine ENNReal.mul_le_of_le_div ((min_le_right _ _).trans ?_)
    exact iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _ (pos_iff_ne_zero.2 h0))))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hl.ne'))
    (Or.inl (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hl1))), mul_comm]
  exact key

/-- **One run.** Let `ε₀ ≥ 0` and `δ₀ > 0`. An audit with one run and level `α` for all `(ε₀, δ₀)`-DP mechanisms rejects `M`
with probability at most `α * max (1, δ_M(ε₀) / δ₀)`. -/
theorem Audit.power_le_oneRun (A : Audit S Ω Θ 1) {Adj : S → S → Prop} {ε₀ : ℝ} (hε : 0 ≤ ε₀) {δ₀ α : ℝ≥0∞}
    (hδ : 0 < δ₀) (hA : A.ValidAt Adj ε₀ δ₀ α) (M : Kernel S Ω) [IsMarkovKernel M] :
    A.rejectProb M ≤ α * max 1 (profile Adj M ε₀ / δ₀) := by
  simpa using (A.power_le hε hδ hA M).trans (min_le_right _ _)

/-- **The necessary condition.** If the power is at least `β` and `α < β`, then `β / α ≤ (δ_M(ε₀) / δ₀) ^ R`. This
is the condition `δ_M(ε₀) ≥ δ₀ (β / α) ^ (1 / R)`. -/
theorem Audit.ratio_ge_of_power {R : ℕ} (A : Audit S Ω Θ R) {Adj : S → S → Prop} {ε₀ : ℝ} (hε : 0 ≤ ε₀)
    {δ₀ α β : ℝ≥0∞} (hδ : 0 < δ₀) (hA : A.ValidAt Adj ε₀ δ₀ α) (M : Kernel S Ω) [IsMarkovKernel M]
    (hαβ : α < β) (hβ : β ≤ A.rejectProb M) : β / α ≤ (profile Adj M ε₀ / δ₀) ^ R := by
  have h := hβ.trans ((A.power_le hε hδ hA M).trans (min_le_right _ _))
  rcases le_total (profile Adj M ε₀ / δ₀) 1 with h1 | h1
  · rw [max_eq_left h1, one_pow, mul_one] at h
    exact absurd h (not_le.2 hαβ)
  · rw [max_eq_right h1] at h
    exact ENNReal.div_le_of_le_mul' h

/-- **The numbers `0.05` and `0.95`.** Let `0 < δ₀ ≤ 1`. An audit with one run and level `1/20` can have a power of at least `19/20` only if
`δ_M(ε₀) ≥ 19 δ₀`. -/
theorem Audit.nineteen_mul_le_profile (A : Audit S Ω Θ 1) {Adj : S → S → Prop} {ε₀ : ℝ} (hε : 0 ≤ ε₀) {δ₀ : ℝ≥0∞}
    (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hA : A.ValidAt Adj ε₀ δ₀ (1 / 20)) (M : Kernel S Ω) [IsMarkovKernel M]
    (hβ : 19 / 20 ≤ A.rejectProb M) : 19 * δ₀ ≤ profile Adj M ε₀ := by
  have hz : (20 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (20 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have h := A.ratio_ge_of_power hε hδ hA M (ENNReal.div_lt_div_right hz ht (by norm_num)) hβ
  rw [pow_one, one_div, div_eq_mul_inv, inv_inv, ENNReal.div_mul_cancel hz ht] at h
  exact (ENNReal.le_div_iff_mul_le (Or.inl hδ.ne') (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top hδ1))).mp h

/-- The rejection probability of an audit with one run, as an integral over one output. -/
theorem Audit.rejectProb_oneRun (A : Audit S Ω Θ 1) (M : Kernel S Ω) [IsMarkovKernel M] :
    A.rejectProb M = ∫⁻ θ, ∫⁻ ω, A.reject (θ, fun _ => ω) ∂(M (A.input θ 0)) ∂A.law := by
  refine lintegral_congr fun θ => ?_
  have h := (measurePreserving_funUnique (M (A.input θ 0)) (Fin 1)).symm
  have h2 := h.lintegral_comp (f := fun y => A.reject (θ, y)) (A.measurable_reject.comp measurable_prodMk_left)
  have h3 : (fun i => M (A.input θ i)) = fun _ => M (A.input θ 0) := by
    funext i; rw [Subsingleton.elim i 0]
  rw [h3]
  exact h2.symm

/-! ### A uniform secret and one event for each secret -/

/-- The audit with one run and a uniform input `s`. If the output is in `E s`, the test rejects with probability `q`. -/
noncomputable def uniformAudit [Fintype S] [Nonempty S] [DiscreteMeasurableSpace S] (E : S → Set Ω)
    (hE : ∀ s, MeasurableSet (E s)) (q : ℝ≥0∞) (hq : q ≤ 1) : Audit S Ω S 1 where
  law := (PMF.uniformOfFintype S).toMeasure
  isProb := inferInstance
  input s _ := s
  measurable_input := Measurable.of_discrete
  reject x := (E x.1).indicator (fun _ => q) (x.2 0)
  measurable_reject := measurable_from_prod_countable_right fun s =>
    (measurable_const.indicator (hE s)).comp (measurable_pi_apply 0)
  reject_le_one _ := (indicator_le_self' (fun _ _ => zero_le) _).trans hq

theorem uniformAudit_rejectProb [Fintype S] [Nonempty S] [DiscreteMeasurableSpace S] (E : S → Set Ω)
    (hE : ∀ s, MeasurableSet (E s)) (q : ℝ≥0∞) (hq : q ≤ 1) (N : Kernel S Ω) [IsMarkovKernel N] :
    (uniformAudit E hE q hq).rejectProb N = ENNReal.ofReal ((∑ s, (N s).real (E s)) / Fintype.card S) * q := by
  rw [Audit.rejectProb_oneRun]
  simp only [uniformAudit]
  rw [lintegral_fintype]
  have h1 : ∀ s, ∫⁻ ω, (E s).indicator (fun _ => q) ω ∂(N s) = q * N s (E s) := fun s =>
    lintegral_indicator_const (hE s) q
  have h2 : ∀ s : S, (PMF.uniformOfFintype S).toMeasure {s} = (Fintype.card S : ℝ≥0∞)⁻¹ := fun s => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), PMF.uniformOfFintype_apply]
  have h3 : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos h3, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg, ENNReal.ofReal_natCast,
    div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1, h2, ofReal_measureReal]
  ring

/-! ### Many secrets in one run: the model of `OneRun` -/

/-- `a` and `b` differ in at most one secret. -/
def SecretAdj {ι κ : Type*} [DecidableEq ι] (a b : ι → κ) : Prop := ∃ i c, a = Function.update b i c

/-- The definition `SecretDP` of `OneRun` is `DP` for the relation `SecretAdj`. -/
theorem secretDP_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ε δ : ℝ} (hδ : 0 ≤ δ)
    {M : (ι → κ) → Measure Ω} [∀ u, IsProbabilityMeasure (M u)] :
    SecretDP ε δ M ↔ DP SecretAdj (Curve.approx ε (ENNReal.ofReal δ)) M := by
  have key : ∀ u v A, M u A ≤ ENNReal.ofReal (Real.exp ε) * M v A + ENNReal.ofReal δ ↔
      (M u).real A ≤ Real.exp ε * (M v).real A + δ := fun u v A => by
    rw [← ofReal_measureReal (μ := M u), ← ofReal_measureReal (μ := M v), ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
      ← ENNReal.ofReal_add (by positivity) hδ, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  constructor
  · rintro h _ b ⟨i, c, rfl⟩ A hA
    exact (key _ _ _).2 (h b i c A hA)
  · intro h u i a A hA
    exact (key _ _ _).1 (h ⟨i, a, rfl⟩ hA)

/-- **The limit for the audit of `OneRun`.** There are finitely many uniform independent secrets. The test rejects if the
output is in `E u`, where `u` is the vector of secrets. An example is `E u = {ω | v ≤ correctGuesses u (G ω)}`; then the two
averages are values of `auditPower`. If the test has level `α` for all `(ε₀, δ₀)`-DP mechanisms and `M` is `(ε₀, δ)`-DP, then
the power is at most `α * max (1, δ / δ₀)`. The number of secrets is not in the bound. -/
theorem secret_power_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ε₀ δ₀ δ α : ℝ}
    (hε : 0 ≤ ε₀) (hδ₀ : 0 < δ₀) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (E : (ι → κ) → Set Ω) (hE : ∀ u, MeasurableSet (E u))
    (hvalid : ∀ N : (ι → κ) → Measure Ω, (∀ u, IsProbabilityMeasure (N u)) → SecretDP ε₀ δ₀ N →
      (∑ u, (N u).real (E u)) / Fintype.card (ι → κ) ≤ α)
    (M : (ι → κ) → Measure Ω) [hP : ∀ u, IsProbabilityMeasure (M u)] (hM : SecretDP ε₀ δ M) :
    (∑ u, (M u).real (E u)) / Fintype.card (ι → κ) ≤ α * max 1 (δ / δ₀) := by
  have hF : 0 ≤ α * max 1 (δ / δ₀) := mul_nonneg hα (zero_le_one.trans (le_max_left _ _))
  rcases isEmpty_or_nonempty (ι → κ) with h0 | h0
  · simpa using hF
  let _ : MeasurableSpace (ι → κ) := ⊤
  have : DiscreteMeasurableSpace (ι → κ) := ⟨fun _ => trivial⟩
  let K : Kernel (ι → κ) Ω := ⟨M, measurable_from_top⟩
  have : IsMarkovKernel K := ⟨hP⟩
  have hA : (uniformAudit E hE 1 le_rfl).ValidAt SecretAdj ε₀ (ENNReal.ofReal δ₀) (ENNReal.ofReal α) := by
    intro N hN hdp
    rw [uniformAudit_rejectProb, mul_one]
    exact ENNReal.ofReal_le_ofReal (hvalid N (fun u => inferInstance) ((secretDP_iff hδ₀.le).2 hdp))
  have h := Audit.power_le_oneRun _ hε (ENNReal.ofReal_pos.2 hδ₀) hA K
  have h1 : profile SecretAdj K ε₀ ≤ ENNReal.ofReal δ := profile_le_iff.2 ((secretDP_iff hδ).1 hM)
  rw [uniformAudit_rejectProb, mul_one] at h
  refine (ENNReal.ofReal_le_ofReal_iff hF).1 (h.trans ?_)
  rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hδ₀]
  gcongr

/-! ### Tail bounds for the normal law and the profile of 1-GDP -/

private lemma hasDerivAt_gpdf (y : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-(y * gaussianPDFReal 0 1 y)) y := by
  have h : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-y) y := by
    have := ((((hasDerivAt_id y).sub_const 0).pow 2).neg).div_const (2 * ((1 : NNReal) : ℝ))
    refine this.congr_deriv ?_
    simp only [id, NNReal.coe_one]
    norm_num
    ring
  have h2 := (h.exp).const_mul (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹
  refine h2.congr_deriv ?_
  simp only [gaussianPDFReal]; ring

private lemma gpdf_nonneg (y : ℝ) : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg 0 1 y

/-- `Φ(-x)` is the integral of the density over `(x, ∞)`. -/
private lemma cdf_neg_eq (x : ℝ) : Curve.stdNormalCDF (-x) = ∫⁻ t in Ioi x, ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  have h : gaussianReal 0 1 (Iic (-x)) = gaussianReal 0 1 (Ici x) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [← this]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext t; simp
  have h2 : gaussianReal 0 1 (Ici x) = gaussianReal 0 1 (Ioi x) := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact (measure_congr Ioi_ae_eq_Ici).symm
  rw [Curve.stdNormalCDF, h, h2, gaussianReal_apply 0 one_ne_zero]
  rfl

/-- The integral of `-F'` over `(x, ∞)`, for `F = φ r` that tends to 0. -/
private lemma lintegral_tail {F f : ℝ → ℝ} {x : ℝ} (hd : ∀ t ∈ Ici x, HasDerivAt F (-f t) t)
    (hf : ∀ t ∈ Ioi x, 0 ≤ f t) (hF : Tendsto F atTop (𝓝 0)) :
    ∫⁻ t in Ioi x, ENNReal.ofReal (f t) = ENNReal.ofReal (F x) := by
  have hn : ∀ t ∈ Ioi x, -f t ≤ 0 := fun t ht => neg_nonpos.2 (hf t ht)
  have h1 := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn hF
  have h2 := (integrableOn_Ioi_deriv_of_nonpos' hd hn hF).neg
  rw [integral_neg, zero_sub, neg_inj] at h1
  rw [← h1, ofReal_integral_eq_lintegral_ofReal]
  · simpa [IntegrableOn, Pi.neg_def] using h2
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hf)

private lemma tendsto_gpdf : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-t)) atTop (𝓝 ((√(2 * Real.pi))⁻¹ * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall gpdf_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop 2] with t ht
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  gcongr
  nlinarith

private lemma tendsto_invpow (n : ℕ) (hn : n ≠ 0) : Tendsto (fun t : ℝ => (t ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hn)

private lemma hasDerivAt_invpow (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => (t ^ n)⁻¹) (-(n * (t ^ (n + 1))⁻¹)) t := by
  refine ((hasDerivAt_pow n t).fun_inv (pow_ne_zero n ht)).congr_deriv ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]; field_simp; ring

/-- **Upper tail bound**: `Φ(-x) ≤ φ(x) (1/x - 1/x³ + 3/x⁵)` for `x > 0`. -/
theorem stdNormalCDF_neg_le {x : ℝ} (hx : 0 < x) :
    Curve.stdNormalCDF (-x) ≤
      ENNReal.ofReal (gaussianPDFReal 0 1 x * ((x ^ 1)⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹)) := by
  rw [cdf_neg_eq, ← lintegral_tail (f := fun t => gaussianPDFReal 0 1 t * (1 + 15 * (t ^ 6)⁻¹))
    (F := fun t => gaussianPDFReal 0 1 t * ((t ^ 1)⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹))]
  · refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (t ^ 6)⁻¹ := by positivity
    nlinarith [gpdf_nonneg t, mul_nonneg (gpdf_nonneg t) this]
  · intro t ht
    have ht0 : t ≠ 0 := (hx.trans_le ht).ne'
    refine ((hasDerivAt_gpdf t).mul (((hasDerivAt_invpow 1 ht0).sub (hasDerivAt_invpow 3 ht0)).add
      ((hasDerivAt_invpow 5 ht0).const_mul 3))).congr_deriv ?_
    push_cast; simp only [Pi.add_apply, Pi.sub_apply]; field_simp; ring
  · intro t _
    have := gpdf_nonneg t; positivity
  · simpa using tendsto_gpdf.mul (((tendsto_invpow 1 (by norm_num)).sub (tendsto_invpow 3 (by norm_num))).add
      ((tendsto_invpow 5 (by norm_num)).const_mul 3))

/-- **Lower tail bound**: `φ(x) (1/x - 1/x³ + 3/x⁵ - 15/x⁷) ≤ Φ(-x)` for `x ≥ 2`. -/
theorem le_stdNormalCDF_neg {x : ℝ} (hx : 2 ≤ x) :
    ENNReal.ofReal (gaussianPDFReal 0 1 x * ((x ^ 1)⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹ - 15 * (x ^ 7)⁻¹)) ≤
      Curve.stdNormalCDF (-x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [cdf_neg_eq, ← lintegral_tail (f := fun t => gaussianPDFReal 0 1 t * (1 - 105 * (t ^ 8)⁻¹))
    (F := fun t => gaussianPDFReal 0 1 t * ((t ^ 1)⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹ - 15 * (t ^ 7)⁻¹))]
  · refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (t ^ 8)⁻¹ := by positivity
    nlinarith [gpdf_nonneg t, mul_nonneg (gpdf_nonneg t) this]
  · intro t ht
    have ht0 : t ≠ 0 := (hx0.trans_le ht).ne'
    refine ((hasDerivAt_gpdf t).mul ((((hasDerivAt_invpow 1 ht0).sub (hasDerivAt_invpow 3 ht0)).add
      ((hasDerivAt_invpow 5 ht0).const_mul 3)).sub ((hasDerivAt_invpow 7 ht0).const_mul 15))).congr_deriv ?_
    push_cast; simp only [Pi.add_apply, Pi.sub_apply]; field_simp; ring
  · intro t ht
    refine mul_nonneg (gpdf_nonneg t) ?_
    have h2 : (2 : ℝ) ^ 8 ≤ t ^ 8 := by gcongr; exact hx.trans (le_of_lt ht)
    have : (t ^ 8)⁻¹ ≤ (2 ^ 8)⁻¹ := by gcongr
    norm_num at this; linarith
  · simpa using tendsto_gpdf.mul ((((tendsto_invpow 1 (by norm_num)).sub (tendsto_invpow 3 (by norm_num))).add
      ((tendsto_invpow 5 (by norm_num)).const_mul 3)).sub ((tendsto_invpow 7 (by norm_num)).const_mul 15))

/-- `e^ε φ(ε + 1/2) = φ(ε - 1/2)`. -/
private lemma exp_mul_gpdf (ε : ℝ) :
    Real.exp ε * gaussianPDFReal 0 1 (ε + 1 / 2) = gaussianPDFReal 0 1 (ε - 1 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

private lemma deltaGauss_one (ε : ℝ) : deltaGauss ε 1 = Curve.stdNormalCDF (-(ε - 1 / 2)) -
    ENNReal.ofReal (Real.exp ε) * Curve.stdNormalCDF (-(ε + 1 / 2)) := by
  rw [deltaGauss]; congr 3 <;> ring

private lemma sqrt_two_pi_bounds : (5 / 2 : ℝ) ≤ √(2 * Real.pi) ∧ √(2 * Real.pi) ≤ 2.51 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num at *; linarith
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num at *; linarith

private lemma gpdf_le {x : ℝ} (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 / 2 = n + r) :
    gaussianPDFReal 0 1 x ≤ (2 / 5) * ((10000000000 / 27182818283) ^ n * (1 + r)⁻¹) := by
  have e : -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -(n * 1 : ℝ) + -r := by
    simp only [NNReal.coe_one, sub_zero]; linarith
  have h1 : Real.exp (-1) ≤ 10000000000 / 27182818283 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; norm_num at *; linarith
  rw [gaussianPDFReal, e, Real.exp_add, ← mul_neg, Real.exp_nat_mul, NNReal.coe_one, mul_one]
  have h3 : (√(2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; have := sqrt_two_pi_bounds.1; norm_num at *; linarith
  have h4 : Real.exp (-r) ≤ (1 + r)⁻¹ := by
    rw [Real.exp_neg]; gcongr; linarith [Real.add_one_le_exp r]
  gcongr

private lemma le_gpdf {x : ℝ} (n : ℕ) {r : ℝ} (hr : r ≤ 1) (h : x ^ 2 / 2 = n + r) :
    (100 / 251) * ((10000000000 / 27182818286) ^ n * (1 - r)) ≤ gaussianPDFReal 0 1 x := by
  have e : -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) = -(n * 1 : ℝ) + -r := by
    simp only [NNReal.coe_one, sub_zero]; linarith
  have h1 : 10000000000 / 27182818286 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9; norm_num at *; linarith
  rw [gaussianPDFReal, e, Real.exp_add, ← mul_neg, Real.exp_nat_mul, NNReal.coe_one, mul_one]
  have h3 : 100 / 251 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; have := sqrt_two_pi_bounds.2; norm_num at *; linarith
  have h4 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have h5 : 0 ≤ 1 - r := by linarith
  gcongr

/-- The upper bound for the profile of 1-GDP from the two tail bounds. -/
theorem deltaGauss_one_le {ε : ℝ} (hε : 3 / 2 ≤ ε) :
    deltaGauss ε 1 ≤ ENNReal.ofReal (gaussianPDFReal 0 1 (ε - 1 / 2) *
      (((ε - 1 / 2) ^ 1)⁻¹ - ((ε - 1 / 2) ^ 3)⁻¹ + 3 * ((ε - 1 / 2) ^ 5)⁻¹ -
        (((ε + 1 / 2) ^ 1)⁻¹ - ((ε + 1 / 2) ^ 3)⁻¹ + 3 * ((ε + 1 / 2) ^ 5)⁻¹ - 15 * ((ε + 1 / 2) ^ 7)⁻¹))) := by
  rw [deltaGauss_one, mul_sub, ← exp_mul_gpdf ε, mul_assoc (Real.exp ε) _ (_ - _)]
  refine tsub_le_iff_right.2 ?_
  refine (stdNormalCDF_neg_le (by linarith)).trans ?_
  rw [← exp_mul_gpdf ε]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (le_stdNormalCDF_neg (x := ε + 1 / 2) (by linarith)) _) _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith

/-- The lower bound for the profile of 1-GDP from the two tail bounds. -/
theorem le_deltaGauss_one {ε : ℝ} (hε : 5 / 2 ≤ ε) :
    ENNReal.ofReal (gaussianPDFReal 0 1 (ε - 1 / 2) *
      (((ε - 1 / 2) ^ 1)⁻¹ - ((ε - 1 / 2) ^ 3)⁻¹ + 3 * ((ε - 1 / 2) ^ 5)⁻¹ - 15 * ((ε - 1 / 2) ^ 7)⁻¹ -
        (((ε + 1 / 2) ^ 1)⁻¹ - ((ε + 1 / 2) ^ 3)⁻¹ + 3 * ((ε + 1 / 2) ^ 5)⁻¹))) ≤ deltaGauss ε 1 := by
  rw [deltaGauss_one, mul_sub, ENNReal.ofReal_sub]
  · refine tsub_le_tsub (le_stdNormalCDF_neg (by linarith)) ?_
    rw [← exp_mul_gpdf ε, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos ε).le]
    gcongr
    exact stdNormalCDF_neg_le (by linarith)
  · have h0 : 0 < ε + 1 / 2 := by linarith
    refine mul_nonneg (gpdf_nonneg _) ?_
    have : ((ε + 1 / 2) ^ 3)⁻¹ ≤ ((ε + 1 / 2) ^ 1)⁻¹ := by
      gcongr <;> linarith
    have : 0 ≤ ((ε + 1 / 2) ^ 5)⁻¹ := by positivity
    linarith

/-- For 1-GDP: `δ(4) ≤ 5 · 10⁻⁵`. -/
theorem deltaGauss_four_le : deltaGauss 4 1 ≤ ENNReal.ofReal (5 / 100000) := by
  refine (deltaGauss_one_le (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := gpdf_le (x := 4 - 1 / 2) 6 (r := 1 / 8) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans ?_
  norm_num

/-- For 1-GDP: `δ(3.7) ≤ 16 · 10⁻⁵`. -/
theorem deltaGauss_37_le : deltaGauss (37 / 10) 1 ≤ ENNReal.ofReal (16 / 100000) := by
  refine (deltaGauss_one_le (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := gpdf_le (x := 37 / 10 - 1 / 2) 5 (r := 3 / 25) (by norm_num) (by norm_num)
  refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans ?_
  norm_num

/-- For 1-GDP: `10⁻⁵ < δ(4.3)`. -/
theorem lt_deltaGauss_43 : ENNReal.ofReal (1 / 100000) < deltaGauss (43 / 10) 1 := by
  refine lt_of_lt_of_le ?_ (le_deltaGauss_one (by norm_num))
  have h := le_gpdf (x := 43 / 10 - 1 / 2) 7 (r := 11 / 50) (by norm_num) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 469 / 10000 by norm_num)
  have h3 : (1 / 100000 : ℝ) < gaussianPDFReal 0 1 (43 / 10 - 1 / 2) * (469 / 10000) :=
    lt_of_lt_of_le (by norm_num) h2
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h3) (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (gpdf_nonneg _)
  norm_num

/-! ### The Gaussian example -/

/-- The Gaussian mechanism on one secret bit: the output law is `N(μ b, 1)`. -/
noncomputable def gaussBit (μ : ℝ) : Kernel Bool ℝ where
  toFun b := gaussianReal (if b then μ else 0) 1
  measurable' := Measurable.of_discrete

instance gaussBit_isMarkov (μ : ℝ) : IsMarkovKernel (gaussBit μ) :=
  ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal (if b then μ else 0) 1))⟩

/-- The mechanism `gaussBit μ` is `μ`-GDP. -/
theorem gaussBit_gdp {μ : ℝ} (hμ : 0 < μ) : DP (· ≠ ·) (Curve.gdp μ) (gaussBit μ) := by
  intro a b hab
  refine (gaussianReal_gdp_iff one_ne_zero).2 ?_
  cases a <;> cases b <;> simp_all [abs_of_pos]

/-- The exact profile of the Gaussian mechanism on one bit. -/
theorem gaussBit_profile {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 ≤ ε) :
    profile (· ≠ ·) (gaussBit μ) ε = deltaGauss ε μ := by
  refine le_antisymm (profile_le_iff.2 ((gaussBit_gdp hμ).approx_of_gdp hμ hε)) ?_
  have h : Indist (Curve.approx ε (profile (· ≠ ·) (gaussBit μ) ε)) (gaussianReal 0 1) (gaussianReal μ 1) :=
    dp_profile (· ≠ ·) (gaussBit μ) ε (a := false) (b := true) (by decide)
  have h2 := h.map measurable_neg
  have e : ∀ m : ℝ, (gaussianReal m 1).map Neg.neg = gaussianReal (-m) 1 := fun m => gaussianReal_map_neg
  rw [e, e, neg_zero] at h2
  exact (deltaGauss_exact hμ ε _).1 h2

/-- The Gaussian mechanism with `μ = 1` is not `(4.3, 10⁻⁵)`-DP. -/
theorem gaussBit_not_dp :
    ¬ DP (· ≠ ·) (Curve.approx (43 / 10) (ENNReal.ofReal (1 / 100000))) (gaussBit 1) := fun h =>
  absurd (profile_le_iff.2 h) (not_le.2 (by
    rw [gaussBit_profile one_pos (by norm_num)]; exact lt_deltaGauss_43))

private lemma gdpOne_power_le (A : Audit S Ω Θ 1) {Adj : S → S → Prop} (M : Kernel S Ω) [IsMarkovKernel M]
    (hM : DP Adj (Curve.gdp 1) M) {ε₀ : ℝ} (hε : 0 ≤ ε₀) {x : ℝ} (hx : 1 ≤ x)
    (hd : deltaGauss ε₀ 1 ≤ ENNReal.ofReal (x / 100000))
    (hA : A.ValidAt Adj ε₀ (ENNReal.ofReal (1 / 100000)) (ENNReal.ofReal (1 / 20))) :
    A.rejectProb M ≤ ENNReal.ofReal (x / 20) := by
  refine (A.power_le_oneRun hε (ENNReal.ofReal_pos.2 (by norm_num)) hA M).trans ?_
  have h1 := (profile_le_iff.2 (hM.approx_of_gdp one_pos hε)).trans hd
  have h2 : max 1 (profile Adj M ε₀ / ENNReal.ofReal (1 / 100000)) ≤ ENNReal.ofReal x := by
    refine max_le (by simpa using hx) ((ENNReal.div_le_div_right h1 _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; ring
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Example, `ε₀ = 4`.** Let `M` be a 1-GDP mechanism, for example a Gaussian mechanism with `μ = 1`. An audit with one run
and level `1/20` for all `(4, 10⁻⁵)`-DP mechanisms rejects `M` with probability at most `1/4`. -/
theorem gdpOne_power_four (A : Audit S Ω Θ 1) {Adj : S → S → Prop} (M : Kernel S Ω) [IsMarkovKernel M]
    (hM : DP Adj (Curve.gdp 1) M)
    (hA : A.ValidAt Adj 4 (ENNReal.ofReal (1 / 100000)) (ENNReal.ofReal (1 / 20))) :
    A.rejectProb M ≤ ENNReal.ofReal (1 / 4) := by
  have := gdpOne_power_le A M hM (by norm_num) (x := 5) (by norm_num) deltaGauss_four_le hA
  norm_num at this ⊢; exact this

/-- **Example, `ε₀ = 3.7`.** An audit with one run and level `1/20` for all `(3.7, 10⁻⁵)`-DP mechanisms rejects each 1-GDP
mechanism with probability at most `4/5`. So the power `0.95` is not possible. But `gaussBit 1` is 1-GDP and is not
`(4.3, 10⁻⁵)`-DP (`gaussBit_not_dp`). -/
theorem gdpOne_power_37 (A : Audit S Ω Θ 1) {Adj : S → S → Prop} (M : Kernel S Ω) [IsMarkovKernel M]
    (hM : DP Adj (Curve.gdp 1) M)
    (hA : A.ValidAt Adj (37 / 10) (ENNReal.ofReal (1 / 100000)) (ENNReal.ofReal (1 / 20))) :
    A.rejectProb M ≤ ENNReal.ofReal (4 / 5) := by
  have := gdpOne_power_le A M hM (by norm_num) (x := 16) (by norm_num) deltaGauss_37_le hA
  norm_num at this ⊢; exact this

/-! ### The factor is the best possible for one run and `α ≤ δ₀` -/

/-- The mechanism that shows the secret `s` with probability `d`. Otherwise it gives the output `(0, false)`, which has no
information. -/
noncomputable def revealKernel (n : ℕ) (d : ℝ) : Kernel (Fin (n + 2)) (Fin (n + 2) × Bool) where
  toFun s := ENNReal.ofReal d • Measure.dirac (s, true) + ENNReal.ofReal (1 - d) • Measure.dirac (0, false)
  measurable' := Measurable.of_discrete

theorem revealKernel_apply (n : ℕ) (d : ℝ) (s : Fin (n + 2)) (A : Set (Fin (n + 2) × Bool)) :
    revealKernel n d s A = ENNReal.ofReal d * A.indicator 1 (s, true) +
      ENNReal.ofReal (1 - d) * A.indicator 1 ((0 : Fin (n + 2)), false) := by
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  change (ENNReal.ofReal d • Measure.dirac (s, true) + ENNReal.ofReal (1 - d) • Measure.dirac (0, false) :
    Measure (Fin (n + 2) × Bool)) A = _
  simp [Measure.dirac_apply' _ hA]

theorem revealKernel_isMarkov (n : ℕ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : IsMarkovKernel (revealKernel n d) :=
  ⟨fun s => ⟨by
    rw [revealKernel_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩⟩

/-- The profile of `revealKernel n d` is `d` for each `ε ≥ 0`. -/
theorem revealKernel_profile (n : ℕ) (d : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    profile (· ≠ ·) (revealKernel n d) ε = ENNReal.ofReal d := by
  refine le_antisymm (profile_le_iff.2 fun a b _ A _ => ?_) ?_
  · have hE : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp hε
    rw [Curve.approx_apply, revealKernel_apply, revealKernel_apply, add_comm]
    refine add_le_add ((le_mul_of_one_le_left zero_le hE).trans (mul_le_mul_right le_add_self _)) ?_
    exact mul_le_of_le_one_right zero_le (indicator_le_self' (fun _ _ => zero_le) _)
  · have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    have h := dp_profile (· ≠ ·) (revealKernel n d) ε h01 (MeasurableSet.of_discrete (s := {((1 : Fin (n + 2)), true)}))
    rw [Curve.approx_apply, revealKernel_apply, revealKernel_apply] at h
    simpa using h

/-- The limit for one guess of a uniform secret with `n + 2` values: `(e^ε + (n+1) δ) / (e^ε + n + 1)`. -/
noncomputable def oneGuessBound (n : ℕ) (ε δ : ℝ) : ℝ := (Real.exp ε + (n + 1) * δ) / (Real.exp ε + (n + 1))

/-- One guess of a uniform secret: each `(ε, δ)`-DP mechanism gives a correct guess with probability at most
`oneGuessBound n ε δ`. -/
theorem oneGuess_le (n : ℕ) {ε δ : ℝ} (hδ : 0 ≤ δ) (K : Kernel (Fin (n + 2)) (Fin (n + 2) × Bool)) [IsMarkovKernel K]
    (hK : DP (· ≠ ·) (Curve.approx ε (ENNReal.ofReal δ)) K) :
    (∑ s, (K s).real {(s, true)}) / Fintype.card (Fin (n + 2)) ≤ oneGuessBound n ε δ := by
  set E := Real.exp ε
  have hE : 0 < E := Real.exp_pos ε
  set p : Fin (n + 2) → ℝ := fun s => (K s).real {(s, true)} with hp
  have h1 : ∀ t s, p s ≤ E * (K t).real {(s, true)} + δ + if s = t then p s - E * p s - δ else 0 := by
    intro t s
    split_ifs with hst
    · subst hst; simp only [hp]; linarith
    · have h := hK (Ne.symm hst) (S := {(s, true)}) MeasurableSet.of_discrete
      rw [Curve.approx_apply, ← ofReal_measureReal (μ := K s), ← ofReal_measureReal (μ := K t),
        ← ENNReal.ofReal_mul hE.le, ← ENNReal.ofReal_add (by positivity) hδ,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      simpa using h
  have h2 : ∀ t, ∑ s, (K t).real {(s, true)} ≤ 1 := fun t => by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab => by simpa using hab) fun _ _ => MeasurableSet.of_discrete]
    exact measureReal_le_one
  have h3 : ∀ t, ∑ s, p s ≤ E + (n + 2) * δ + (p t - E * p t - δ) := fun t => by
    refine (Finset.sum_le_sum fun s _ => h1 t s).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ t]
    have := mul_le_mul_of_nonneg_left (h2 t) hE.le
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
    push_cast; linarith
  have h4 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h3 t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  rw [oneGuessBound, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

/-- **The factor cannot be smaller.** Let `0 < δ₀ ≤ d ≤ 1` and `0 ≤ α ≤ δ₀`. For each `c < α * (d / δ₀)` there are a
mechanism with the profile value `δ_M(ε₀) = d` and an audit with one run and level `α` for all `(ε₀, δ₀)`-DP mechanisms, with
power more than `c`. So for `α > 0` the number `α * (d / δ₀)` is the least upper bound over all finite input and output spaces, and
no smaller factor is correct. For `α = 0` the theorem says nothing about the factor. It does not say that a mechanism attains the
bound. -/
theorem oneRun_factor_sharp {ε₀ δ₀ d α c : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 < δ₀) (hd : δ₀ ≤ d) (hd1 : d ≤ 1) (hα : 0 ≤ α)
    (hαδ : α ≤ δ₀) (hc : c < α * (d / δ₀)) :
    ∃ (n : ℕ) (M : Kernel (Fin (n + 2)) (Fin (n + 2) × Bool))
      (A : Audit (Fin (n + 2)) (Fin (n + 2) × Bool) (Fin (n + 2)) 1),
      IsMarkovKernel M ∧ profile (· ≠ ·) M ε₀ = ENNReal.ofReal d ∧
      A.ValidAt (· ≠ ·) ε₀ (ENNReal.ofReal δ₀) (ENNReal.ofReal α) ∧ c < (A.rejectProb M).toReal := by
  have hE := Real.exp_pos ε₀
  have hlim : Tendsto (fun n : ℕ => d * (α / oneGuessBound n ε₀ δ₀)) atTop (𝓝 (α * (d / δ₀))) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp ε₀ + ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := ((tendsto_const_nhds (x := Real.exp ε₀ * (1 - δ₀))).div_atTop h1).const_add δ₀
    rw [add_zero] at h2
    have h3 : (fun n : ℕ => δ₀ + Real.exp ε₀ * (1 - δ₀) / (Real.exp ε₀ + ((n : ℝ) + 1))) =
        fun n => oneGuessBound n ε₀ δ₀ := by
      funext n
      have : Real.exp ε₀ + ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [oneGuessBound]; field_simp; ring
    rw [h3] at h2
    have h4 := ((tendsto_const_nhds (x := α)).div h2 hδ.ne').const_mul d
    rwa [show d * (α / δ₀) = α * (d / δ₀) by ring] at h4
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hc)).exists
  have hb : δ₀ ≤ oneGuessBound n ε₀ δ₀ := by
    rw [oneGuessBound, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hd.trans hd1) hE.le]
  have hb0 := hδ.trans_le hb
  have hq : α / oneGuessBound n ε₀ δ₀ ≤ 1 := (div_le_one hb0).2 (hαδ.trans hb)
  have hq0 : 0 ≤ α / oneGuessBound n ε₀ δ₀ := div_nonneg hα hb0.le
  have := revealKernel_isMarkov n (hδ.le.trans hd) hd1
  refine ⟨n, revealKernel n d, uniformAudit (fun s => {(s, true)}) (fun _ => MeasurableSet.of_discrete)
    (ENNReal.ofReal (α / oneGuessBound n ε₀ δ₀)) (by simpa using hq), this, revealKernel_profile n d hε, ?_, ?_⟩
  · intro N hN hdp
    rw [uniformAudit_rejectProb, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (oneGuess_le n hδ.le N hdp) hq0).trans ?_)
    rw [mul_div_cancel₀ _ hb0.ne']
  · have h1 : ∀ s, (revealKernel n d s).real {(s, true)} = d := fun s => by
      rw [Measure.real, revealKernel_apply]; simp [hδ.le.trans hd]
    rw [uniformAudit_rejectProb, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by simp only [Fintype.card_fin]; positivity)]
    exact hn

end DPLean
