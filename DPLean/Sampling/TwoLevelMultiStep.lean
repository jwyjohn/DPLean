import DPLean.Sampling.TwoLevelPatient

/-!
# Two-level sampling over many adaptive steps: the exact privacy of one patient

## The setting

Training has `T` steps. One hospital has `K` patients. A schedule `s : Fin T → Bool` says in which steps the hospital takes part. The
schedule has a law `π`, and it is hidden. Let `0 ≤ u ≤ 1` and `σ > 0`. In a step with participation, each patient is sampled with the
probability `u`, with fresh coins. The step releases the sum of the sampled gradients plus fresh Gaussian noise `N(0, σ² I)`. In a step
without participation it releases the noise only. The gradient of each patient is a Borel measurable function of the earlier noisy
outputs, and it has a norm of at most `1`. At a fixed history, each common patient uses the same gradient rule on both inputs. The
observer sees all noisy sums. The privacy unit is one patient (add or remove); the hospital exists for both inputs. The mechanism is
`hospitalRun`.

**The independence hypothesis, exactly.** The schedule has the same law for both inputs, and this law does not depend on the data.
Conditional on the schedule, the sampling coins of the patients and the Gaussian noise keep their original independent laws. In the
file this is the bind over `π` in `hospitalRun`, together with the kernels `scheduledKernel`. The participations of different steps can
be dependent on each other. Independence from the data alone is not sufficient: a dependence between the schedule and the noise can
make the bound false (`noise_dependent_schedule_breaks` is one example).

Write `d_n⁻(ε)` for `sgdCurve u σ n ε` and `d_n⁺(ε)` for `sgdAddCurve u σ n ε`. These are the remove curve and the add curve of the
scalar product pair for `n` steps of ordinary DP-SGD with the rate `u` (`sgdCurve` is `removeCurve` of the library). The curve of one
particular DP-SGD program can be smaller.
`participations s` is the number of steps with participation.

## The results

* `dominates_publicCoin_adaptiveRun`, `hockeyStick_publicCoin_adaptiveRun_le` (the public-coin lemma, general): a coin `c` with any law
  on a countable set is released with the transcript, and it can control all steps. If for each `c`, each step and each history the pair
  of the step is dominated by `(P c t, Q c t)`, then the divergence is at most the average over `c` of the divergences of the products.
  The same bound holds if the coin is hidden. `hockeyStick_revealCoin`: with a released coin, the divergence is equal to the average of
  the conditional divergences.
* `hospitalRun_remove_le`, `hospitalRun_add_le` (upper bound): for each law `π`, each number of patients, each finite dimension, all
  adaptive gradients and each real `ε`, the remove divergence is at most the average of `d_n⁻(ε)` over the number `n` of
  participations, and the add divergence is at most the average of `d_n⁺(ε)`. Both bounds hold for a released schedule and for a
  hidden schedule. For `ε ≥ 0` the average of the remove curves bounds both directions (`sgdAddCurve_le`). For `ε < 0` this is not so
  in general (by a numerical example of the external audit).
* `dominates_hospitalRun_fresh` (fresh coins, probability `h` in each step): the `T`-step pair is dominated by the `T`-fold product of
  the released-indicator pair (`releasedStep`). `hockeyStick_pi_releasedStep_remove`, `hockeyStick_pi_releasedStep_add`: the divergence of
  this product is `∑ n, C(T, n) h^n (1 - h)^(T - n) d_n(ε)`, with the curve `d_n⁻` or `d_n⁺` of the same direction.
* `isLUB_removeValues`, `isLUB_addValues`, `isLUB_patientValues` (exact value, `ε ≥ 0`): over all hospital sizes, adaptive gradients of
  norm at most `1` and targets, the least upper bound is the average curve of the same direction. This holds in each nonzero finite
  dimension, also in dimension one. For both directions together it is the average of the remove curves.
  `isLUB_patientValues_fresh`, `isLUB_addValues_fresh`: fresh coins. `isLUB_patientValues_two`: two steps with any joint law.
* `tendsto_hospitalRun_smallCoPatients`: for `u > 0`, one sequence of finite hospitals approaches the suprema of both directions at
  each fixed real `ε`. For `u = 0` the privacy loss is zero for `ε ≥ 0`.
* `isLUB_patientValues_count`: if the number of participations is always `m`, the two-sided supremum is `d_m⁻(ε)` for `ε ≥ 0`.
* `isGreatest_patientValues_deterministic`, `isGreatest_addValues_deterministic`: a deterministic schedule with `j` participations has
  the same optimal privacy values, in each direction, as `j` steps of ordinary DP-SGD at the rate `u`. One patient with a constant unit
  gradient attains both values. `revealCoin_onePatient`: for a released schedule one patient also attains the average curves.
* `lt_of_mem_patientValues`, `lt_of_mem_patientValues_fresh`: for a hidden schedule the two-sided supremum is NOT attained if `ε > 0`, `u > 0` and the
  probability of no participation at all is not `0` and not `1`. This includes fresh coins with `0 < h < 1` and `T ≥ 1`.
* `noise_dependent_schedule_breaks`: one step, one patient, `u = σ = 1`, `ε = 0`, participation if and only if the noise is `≥ 0`. The
  divergence is larger than the formula. (By numbers: `0.3413` against `0.1915`.)

By numbers, for fresh coins with `T = 2`, `h = 0.5`, `u = 0.2`, `σ = 1`, `ε = 0.1`: the supremum is `0.04741` for the remove direction and
`0.02758` for the add direction. The remove divergence of the hospital with `n` small co-patients is `0.04088` for `n = 100` and `0.04740` for `n = 10^6`, so the
convergence is slow (from a working script that is not in the repository).

## The proof

Upper bound: release the schedule. For a fixed schedule and a fixed history, a step with participation is dominated by the scalar pair with
the rate `u` (`dominates_sampledStep_remove`), and a step without participation has the same law for both inputs. Adaptive composition
(`dominates_adaptiveRun`) gives the product, and the common factors can be removed (`hockeyStick_pi_schedule`). Then average over the
schedule. Lower bound for `u > 0`: the target has the gradient `e`, and each of `n` co-patients has the gradient `n^(-3/4) e`. The sum of the sampled
co-patients is near `m = u n^(1/4)`, and its deviation tends to zero. A decoder reads "participation" if the coordinate is larger than
`m / 2`, and then it subtracts `m`. In the other steps it reports a null symbol. The decoded transcript is near the tagged scalar
experiment (`taggedPi`) in total variation, with an error of at most `T` times the error of one step. No attainment:
an optimal event would have the probability zero in the branch without participation, because `ε > 0`. All transcripts are absolutely
continuous with respect to this branch, so the event would be a null set in each branch.

## Limits

* The rate `u`, the noise `σ` and the norm bound `1` are the same in each step. If they change, the number of participations alone is not
  sufficient; the public-coin lemma still applies.
* There is one hospital. One can condition on the sum of the other independent hospitals; this step is not in the file. There is no
  clipping of the sum of a hospital and no division by the realized batch size.
* The exact value is a supremum over hospital sizes and gradients. A given hospital can have a smaller value.
* For hidden schedules, the file proves that the two-sided supremum is not attained if `u > 0`, `ε > 0` and the empty schedule has a
  probability strictly between `0` and `1`. The referee report (`reviews/codex_scan8_multi_check.md`, Section 2.5) has a broader
  classification. Its other cases are not in this file: for example attainment for a law on two different nonempty schedules, and
  attainment at `ε = 0` (the upper bounds and the suprema include `ε = 0`). The file
  also does not prove strict nonattainment of the add supremum separately. The Rényi form of the supremum is not in the file.

## Earlier work

The result is partly known. Theorem 5.2 of arXiv 2205.01556 gives the one-step guarantee with a released client indicator, and Section
5.2 discusses the convergence to that guarantee when the local data set grows. Theorem 10 of arXiv 2106.08567, restated as Theorem 27,
gives the adaptive composition of dominating pairs. The Type II analysis of arXiv 2401.16251 gives the corresponding Rényi upper bound
for fresh participation coins. We did not find the exact hockey-stick suprema of the two directions for any independent hidden
schedule, with the approximation in each positive finite dimension.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DPLean

/-! ### Public coins -/

section PublicCoin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The supremum in the hockey-stick divergence is attained** by the Neyman–Pearson event, for finite measures. -/
theorem exists_hockeyStick_eq (ε : ℝ) (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∃ S, MeasurableSet S ∧ ENNReal.ofReal (Real.exp ε) * Q S ≤ P S ∧
      hockeyStick ε P Q = P S - ENNReal.ofReal (Real.exp ε) * Q S := by
  obtain ⟨μ, p, q, hp, hq, rfl, rfl⟩ : ∃ (μ : Measure Ω) (p q : Ω → ℝ≥0∞), Measurable p ∧
      Measurable q ∧ P = μ.withDensity p ∧ Q = μ.withDensity q := by
    refine ⟨P + Q, P.rnDeriv (P + Q), Q.rnDeriv (P + Q), Measure.measurable_rnDeriv _ _,
      Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ ?_).symm,
      (Measure.withDensity_rnDeriv_eq _ _ ?_).symm⟩
    · exact Measure.AbsolutelyContinuous.rfl.add_right _
    · rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  set c := ENNReal.ofReal (Real.exp ε) with hc
  have hopt := fun {T : Set Ω} (hT : MeasurableSet T) => neymanPearson_optimal (μ := μ) hp hq 1 c hT
  simp only [one_mul] at hopt
  have hS : MeasurableSet {y | c * q y < p y} := measurableSet_lt (hq.const_mul c) hp
  have h0 : c * μ.withDensity q {y | c * q y < p y} ≤ μ.withDensity p {y | c * q y < p y} := by
    simpa using hopt MeasurableSet.empty
  have hfin : c * μ.withDensity q {y | c * q y < p y} ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨_, hS, h0, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun T hT => ?_
    rw [← hc, tsub_le_iff_left, ← ENNReal.add_le_add_iff_right hfin, add_assoc, tsub_add_cancel_of_le h0]
    exact hopt hT
  · exact le_iSup₂_of_le _ hS le_rfl

variable {C : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]

/-- The joint law of a public coin `c` with the law `π` and of an output with the law `K c`. The observer sees both. -/
noncomputable def revealCoin (π : Measure C) (K : C → Measure Ω) : Measure (C × Ω) :=
  π.bind fun c => (K c).map (Prod.mk c)

/-- A hidden coin: the divergence of the two mixtures is at most the average of the conditional divergences. -/
theorem hockeyStick_bind_le_lintegral (π : Measure C) (K L : C → Measure Ω) (ε : ℝ) :
    hockeyStick ε (π.bind K) (π.bind L) ≤ ∫⁻ c, hockeyStick ε (K c) (L c) ∂π := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
    ← lintegral_const_mul _ .of_discrete, ← lintegral_add_left .of_discrete]
  exact lintegral_mono fun c => apply_le_hockeyStick ε (K c) (L c) hS

/-- If the output shows the coin (`dec` recovers it with probability one), the divergence of the two mixtures is equal to the
average of the conditional divergences. -/
theorem hockeyStick_bind_of_decode (π : Measure C) [IsFiniteMeasure π] (K L : C → Measure Ω) [∀ c, IsProbabilityMeasure (K c)]
    [∀ c, IsProbabilityMeasure (L c)] {dec : Ω → C} (hdec : Measurable dec) (hK : ∀ c, ∀ᵐ x ∂(K c), dec x = c)
    (hL : ∀ c, ∀ᵐ x ∂(L c), dec x = c) (ε : ℝ) :
    hockeyStick ε (π.bind K) (π.bind L) = ∫⁻ c, hockeyStick ε (K c) (L c) ∂π := by
  refine le_antisymm (hockeyStick_bind_le_lintegral π K L ε) ?_
  choose A hA hle heq using fun c => exists_hockeyStick_eq ε (K c) (L c)
  -- the union of the best events of the branches
  set S : Set Ω := {x | x ∈ A (dec x)} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ c, dec ⁻¹' {c} ∩ A c := by ext x; simp [hS]
    rw [this]
    exact MeasurableSet.iUnion fun c => (hdec (measurableSet_singleton c)).inter (hA c)
  have e : ∀ (M : C → Measure Ω), (∀ c, ∀ᵐ x ∂(M c), dec x = c) → ∀ c, M c S = M c (A c) := fun M hM c => by
    refine measure_congr ?_
    filter_upwards [hM c] with x hx
    change (x ∈ A (dec x)) = (x ∈ A c)
    rw [hx]
  have hfin : ∫⁻ c, ENNReal.ofReal (Real.exp ε) * L c (A c) ∂π ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp ε)) (measure_ne_top π univ)) ?_
    rw [← lintegral_const]
    exact lintegral_mono fun c => mul_le_of_le_one_right' prob_le_one
  simp_rw [heq]
  rw [lintegral_sub .of_discrete hfin (ae_of_all _ hle), tsub_le_iff_left]
  refine le_trans (le_of_eq ?_) ((apply_le_hockeyStick ε (π.bind K) (π.bind L) hSm).trans (le_of_eq ?_))
  · rw [Measure.bind_apply hSm Measurable.of_discrete.aemeasurable]
    simp_rw [e K hK]
  · rw [Measure.bind_apply hSm Measurable.of_discrete.aemeasurable]
    simp_rw [e L hL]
    rw [lintegral_const_mul _ .of_discrete]

/-- **The tagged-mixture identity.** If a public coin is released with the output, the divergence is the average of the conditional
divergences. -/
theorem hockeyStick_revealCoin (π : Measure C) [IsFiniteMeasure π] (K L : C → Measure Ω) [∀ c, IsProbabilityMeasure (K c)]
    [∀ c, IsProbabilityMeasure (L c)] (ε : ℝ) :
    hockeyStick ε (revealCoin π K) (revealCoin π L) = ∫⁻ c, hockeyStick ε (K c) (L c) ∂π := by
  have ht : ∀ (M : C → Measure Ω) (c : C), ∀ᵐ x ∂((M c).map (Prod.mk c)), x.1 = c := fun M c => by
    exact (ae_map_iff (p := fun x : C × Ω => x.1 = c) measurable_prodMk_left.aemeasurable
      (measurable_fst (measurableSet_singleton c))).2 (ae_of_all _ fun _ => rfl)
  rw [revealCoin, revealCoin, hockeyStick_bind_of_decode π _ _ measurable_fst (ht K) (ht L)]
  refine lintegral_congr fun c => le_antisymm (hockeyStick_map_le ε _ _ measurable_prodMk_left) ?_
  have h := hockeyStick_map_le ε ((K c).map (Prod.mk c)) ((L c).map (Prod.mk c)) measurable_snd
  rwa [Measure.map_map measurable_snd measurable_prodMk_left, Measure.map_map measurable_snd measurable_prodMk_left,
    show Prod.snd ∘ Prod.mk c = (id : Ω → Ω) from rfl, Measure.map_id, Measure.map_id] at h

/-- An observer that discards the coin sees the mixture. -/
theorem revealCoin_map_snd (π : Measure C) (K : C → Measure Ω) : (revealCoin π K).map Prod.snd = π.bind K := by
  ext S hS
  rw [Measure.map_apply measurable_snd hS, revealCoin, Measure.bind_apply (measurable_snd hS) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun c => ?_
  rw [Measure.map_apply measurable_prodMk_left (measurable_snd hS)]
  rfl

/-- **The public-coin lemma: adaptive composition of dominating pairs with a public coin.** The coin `c` has any law `π` on a
countable set. For each value of the coin, each step `t` and each history, the pair of the step is dominated by `(P c t, Q c t)`.
Then the pair "coin and transcript" is dominated by the pair "coin and product", for each real `ε`. One coin can control all steps, so
the steps can be dependent. The coin has the same law for both inputs, and each kernel uses fresh noise. -/
theorem dominates_publicCoin_adaptiveRun {Y : Type*} [MeasurableSpace Y] (π : Measure C) [IsFiniteMeasure π]
    {κ κ' : C → ∀ t : ℕ, Kernel (Fin t → Y) Y} [∀ c t, IsMarkovKernel (κ c t)] [∀ c t, IsMarkovKernel (κ' c t)]
    {P Q : C → ℕ → Measure Ω} [∀ c t, IsProbabilityMeasure (P c t)] [∀ c t, IsProbabilityMeasure (Q c t)]
    (h : ∀ c t hist, Dominates (P c t) (Q c t) (κ c t hist) (κ' c t hist)) (T : ℕ) :
    Dominates (revealCoin π fun c => Measure.pi fun t : Fin T => P c t) (revealCoin π fun c => Measure.pi fun t : Fin T => Q c t)
      (revealCoin π fun c => adaptiveRun (κ c) T) (revealCoin π fun c => adaptiveRun (κ' c) T) := by
  intro ε
  rw [hockeyStick_revealCoin, hockeyStick_revealCoin]
  exact lintegral_mono fun c => dominates_adaptiveRun (h c) T ε

/-- **The public-coin lemma, weighted form.** The divergence of the transcripts with a released coin is at most the average of the
divergences of the products. A hidden coin gives the same bound. -/
theorem hockeyStick_publicCoin_adaptiveRun_le {Y : Type*} [MeasurableSpace Y] (π : Measure C) [IsFiniteMeasure π]
    {κ κ' : C → ∀ t : ℕ, Kernel (Fin t → Y) Y} [∀ c t, IsMarkovKernel (κ c t)] [∀ c t, IsMarkovKernel (κ' c t)]
    {P Q : C → ℕ → Measure Ω} [∀ c t, IsProbabilityMeasure (P c t)] [∀ c t, IsProbabilityMeasure (Q c t)]
    (h : ∀ c t hist, Dominates (P c t) (Q c t) (κ c t hist) (κ' c t hist)) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (revealCoin π fun c => adaptiveRun (κ c) T) (revealCoin π fun c => adaptiveRun (κ' c) T)
        ≤ ∫⁻ c, hockeyStick ε (Measure.pi fun t : Fin T => P c t) (Measure.pi fun t : Fin T => Q c t) ∂π ∧
      hockeyStick ε (π.bind fun c => adaptiveRun (κ c) T) (π.bind fun c => adaptiveRun (κ' c) T)
        ≤ ∫⁻ c, hockeyStick ε (Measure.pi fun t : Fin T => P c t) (Measure.pi fun t : Fin T => Q c t) ∂π := by
  have h1 : hockeyStick ε (revealCoin π fun c => adaptiveRun (κ c) T) (revealCoin π fun c => adaptiveRun (κ' c) T)
      ≤ ∫⁻ c, hockeyStick ε (Measure.pi fun t : Fin T => P c t) (Measure.pi fun t : Fin T => Q c t) ∂π :=
    (dominates_publicCoin_adaptiveRun π h T ε).trans_eq (hockeyStick_revealCoin π _ _ ε)
  refine ⟨h1, le_trans ?_ h1⟩
  rw [← revealCoin_map_snd, ← revealCoin_map_snd]
  exact hockeyStick_map_le ε _ _ measurable_snd

end PublicCoin

/-! ### Steps without participation -/

section Drop

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- For equal probability measures the divergence is `(1 - e^ε)₊`. -/
theorem hockeyStick_self (ε : ℝ) (M : Measure Ω) [IsProbabilityMeasure M] :
    hockeyStick ε M M = 1 - ENNReal.ofReal (Real.exp ε) := by
  refine le_antisymm (iSup₂_le fun S _ => ?_) (le_iSup₂_of_le univ MeasurableSet.univ (by simp))
  rcases le_total (ENNReal.ofReal (Real.exp ε)) 1 with h | h
  · calc M S - ENNReal.ofReal (Real.exp ε) * M S = (1 - ENNReal.ofReal (Real.exp ε)) * M S := by
          rw [ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one
  · rw [tsub_eq_zero_of_le (le_mul_of_one_le_left' h)]
    exact zero_le

/-- An independent common factor does not change the divergence. -/
theorem hockeyStick_prod_common (ε : ℝ) (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (R : Measure Ω')
    [IsProbabilityMeasure R] : hockeyStick ε (P.prod R) (Q.prod R) = hockeyStick ε P Q := by
  refine le_antisymm ?_ ?_
  · rw [hockeyStick_le_iff, indist_approx_iff]
    intro S hS
    rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hS,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hS)]
    calc _ ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp ε) * Q ((fun x => (x, y)) ⁻¹' S) + hockeyStick ε P Q) ∂(R) :=
          lintegral_mono fun y => apply_le_hockeyStick ε P Q (measurable_prodMk_right hS)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  · have h := hockeyStick_map_le ε (P.prod R) (Q.prod R) measurable_fst
    rwa [Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, one_smul, one_smul] at h

/-- The number of participations of a schedule. -/
def participations {T : ℕ} (s : Fin T → Bool) : ℕ := (Finset.univ.filter fun t => s t = true).card

/-- **Steps without participation can be removed.** If the two product laws have the same factor `R` at each step without
participation, the divergence depends only on the number of participations. -/
theorem hockeyStick_pi_schedule {T : ℕ} (s : Fin T → Bool) (P Q R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (ε : ℝ) :
    hockeyStick ε (Measure.pi fun t => if s t = true then P else R) (Measure.pi fun t => if s t = true then Q else R)
      = hockeyStick ε (Measure.pi fun _ : Fin (participations s) => P) (Measure.pi fun _ : Fin (participations s) => Q) := by
  have hp : ∀ (M : Measure Ω) [IsProbabilityMeasure M] (t : Fin T), IsProbabilityMeasure (if s t = true then M else R) :=
    fun M _ t => by split_ifs <;> infer_instance
  have := hp P
  have := hp Q
  let e : Fin (participations s) ≃ {t : Fin T // s t = true} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; rfl)).symm
  have key : ∀ (M : Measure Ω) [IsProbabilityMeasure M],
      (Measure.pi fun t => if s t = true then M else R).map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T => Ω) fun t => s t = true)
        = ((Measure.pi fun _ : Fin (participations s) => M).map (MeasurableEquiv.piCongrLeft (fun _ => Ω) e)).prod
          (Measure.pi fun _ : {t : Fin T // ¬s t = true} => R) := by
    intro M _
    have := hp M
    rw [(measurePreserving_piEquivPiSubtypeProd (fun t => if s t = true then M else R) fun t => s t = true).map_eq,
      (measurePreserving_piCongrLeft (fun _ : {t : Fin T // s t = true} => M) e).map_eq]
    congr 2
    · funext t; rw [ite_eq_left t.2]
    · funext t; rw [ite_eq_right t.2]
  have hq : ∀ (M : Measure Ω) [IsProbabilityMeasure M],
      IsProbabilityMeasure ((Measure.pi fun _ : Fin (participations s) => M).map (MeasurableEquiv.piCongrLeft (fun _ => Ω) e)) :=
    fun M _ => inferInstance
  have := hq P
  have := hq Q
  rw [← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T => Ω) fun t => s t = true), key P, key Q,
    hockeyStick_prod_common, hockeyStick_map_equiv]

end Drop

/-! ### The T-fold product of the released-indicator pair -/

section Fresh

/-- One step of the released-indicator experiment for a scalar law `M`: with the probability `1 - h` the output is the null symbol
`(false, 0)`, and with the probability `h` it is `(true, x)` with `x` from `M`. The pair `(P*, Q*)` of the one-step theorem is
`(releasedStep h (pairP u 1 σ), releasedStep h (N(0, σ²)))`. -/
noncomputable def releasedStep (h : ℝ≥0∞) (M : Measure ℝ) : Measure (Bool × ℝ) :=
  mix h (Measure.dirac (false, 0)) (M.map (Prod.mk true))

/-- The released-indicator experiment for a fixed schedule: null symbols, and tagged independent samples of `M` at the
participations. -/
noncomputable def taggedPi {T : ℕ} (M : Measure ℝ) (s : Fin T → Bool) : Measure (Fin T → Bool × ℝ) :=
  Measure.pi fun t => if s t = true then M.map (Prod.mk true) else Measure.dirac (false, 0)

private instance taggedPi_prob_aux {Ω : Type*} [MeasurableSpace Ω] (b : Bool) (M R : Measure Ω) [IsProbabilityMeasure M]
    [IsProbabilityMeasure R] : IsProbabilityMeasure (if b = true then M else R) := by
  split_ifs <;> infer_instance

instance taggedPi_isProbabilityMeasure {T : ℕ} (M : Measure ℝ) [IsProbabilityMeasure M] (s : Fin T → Bool) :
    IsProbabilityMeasure (taggedPi M s) := by
  unfold taggedPi; infer_instance

/-- The tags show the schedule. -/
private lemma taggedPi_ae {T : ℕ} (M : Measure ℝ) [IsProbabilityMeasure M] (s : Fin T → Bool) :
    ∀ᵐ y ∂(taggedPi M s), (fun t => (y t).1) = s := by
  have h : ∀ t, ∀ᵐ y ∂(taggedPi M s), (y t).1 = s t := fun t => by
    have h1 : ∀ᵐ z ∂(if s t = true then M.map (Prod.mk true) else Measure.dirac ((false, 0) : Bool × ℝ)), z.1 = s t := by
      have hm : MeasurableSet {z : Bool × ℝ | z.1 = s t} := measurable_fst (measurableSet_singleton (s t))
      cases hs : s t
      · simp
      · rw [hs] at hm
        simpa using (ae_map_iff (μ := M) (f := Prod.mk true) measurable_prodMk_left.aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
    exact (measurePreserving_eval (fun t => if s t = true then M.map (Prod.mk true) else Measure.dirac ((false, 0) : Bool × ℝ))
      t).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h] with y hy
  exact funext hy

/-- The divergence of the tagged experiment for a fixed schedule. -/
private lemma hockeyStick_taggedPi {T : ℕ} (s : Fin T → Bool) (M N : Measure ℝ) [IsProbabilityMeasure M] [IsProbabilityMeasure N]
    (ε : ℝ) : hockeyStick ε (taggedPi M s) (taggedPi N s)
      = hockeyStick ε (Measure.pi fun _ : Fin (participations s) => M) (Measure.pi fun _ : Fin (participations s) => N) := by
  rw [taggedPi, taggedPi, hockeyStick_pi_schedule]
  have key : ∀ (M : Measure ℝ) [IsProbabilityMeasure M], (Measure.pi fun _ : Fin (participations s) => M).map
      (fun x t => ((true, x t) : Bool × ℝ)) = Measure.pi fun _ : Fin (participations s) => M.map (Prod.mk true) := fun M _ =>
    Measure.pi_map_pi fun _ => measurable_prodMk_left.aemeasurable
  refine le_antisymm ?_ ?_
  · rw [← key M, ← key N]
    exact hockeyStick_map_le ε _ _ (by fun_prop)
  · have h := hockeyStick_map_le ε (Measure.pi fun _ : Fin (participations s) => M.map (Prod.mk true))
      (Measure.pi fun _ : Fin (participations s) => N.map (Prod.mk true)) (T := fun x t => (x t).2) (by fun_prop)
    rw [← key M, ← key N, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [← key M, ← key N]
    simpa [Function.comp_def] using h

/-- The average over any schedule law of the divergences for the number of participations is the divergence of the tagged
experiment. -/
theorem hockeyStick_bind_taggedPi {T : ℕ} (π : Measure (Fin T → Bool)) [IsFiniteMeasure π] (M N : Measure ℝ)
    [IsProbabilityMeasure M] [IsProbabilityMeasure N] (ε : ℝ) :
    hockeyStick ε (π.bind (taggedPi M)) (π.bind (taggedPi N)) = ∫⁻ s, hockeyStick ε
      (Measure.pi fun _ : Fin (participations s) => M) (Measure.pi fun _ : Fin (participations s) => N) ∂π := by
  rw [hockeyStick_bind_of_decode π _ _ (dec := fun y t => (y t).1) (by fun_prop) (taggedPi_ae M) (taggedPi_ae N)]
  simp_rw [hockeyStick_taggedPi]

/-- The `T`-fold product of the released-indicator law is the tagged experiment with fresh participation coins. -/
theorem pi_releasedStep {h : ℝ≥0∞} (hh : h ≤ 1) (T : ℕ) (M : Measure ℝ) [IsProbabilityMeasure M] :
    (Measure.pi fun _ : Fin T => releasedStep h M) = (bernoulliMask (Fin T) h).bind (taggedPi M) := by
  let κ : Kernel Bool (Bool × ℝ) := ⟨fun b => if b = true then M.map (Prod.mk true) else Measure.dirac (false, 0), .of_discrete⟩
  have : IsMarkovKernel κ := ⟨fun b => taggedPi_prob_aux b _ _⟩
  have : IsProbabilityMeasure (mix h (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure h hh _ _
  have e : releasedStep h M = (mix h (Measure.dirac false) (Measure.dirac true)).bind κ := by
    ext S hS
    rw [Measure.bind_apply hS κ.aemeasurable, mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, releasedStep, mix_apply]
    simp [κ]
  rw [e, pi_bind_eq_bind_pi (fun _ : Fin T => mix h (Measure.dirac false) (Measure.dirac true)) fun _ => κ]
  rfl

/-- The probability of one schedule with fresh coins. -/
theorem bernoulliMask_singleton {h : ℝ≥0∞} (hh : h ≤ 1) {T : ℕ} (s : Fin T → Bool) :
    bernoulliMask (Fin T) h {s} = h ^ participations s * (1 - h) ^ (T - participations s) := by
  have : IsProbabilityMeasure (mix h (Measure.dirac false) (Measure.dirac true)) := mix_isProbabilityMeasure h hh _ _
  rw [bernoulliMask, Measure.pi_singleton]
  have h2 : ∀ t, mix h (Measure.dirac false) (Measure.dirac true) {s t} = if s t = true then h else 1 - h := fun t => by
    rw [mix_apply]; cases s t <;> simp
  simp_rw [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, participations]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T))) (fun t => s t = true)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The number of participations with fresh coins has the binomial law. -/
theorem lintegral_bernoulliMask_participations {h : ℝ≥0∞} (hh : h ≤ 1) (T : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ s, f (participations s) ∂(bernoulliMask (Fin T) h)
      = ∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * f n := by
  rw [lintegral_fintype]
  simp_rw [bernoulliMask_singleton hh]
  -- sum over the sets of participations
  let e : (Fin T → Bool) ≃ Finset (Fin T) :=
    { toFun := fun s => Finset.univ.filter fun t => s t = true
      invFun := fun A t => decide (t ∈ A)
      left_inv := fun s => by funext t; simp
      right_inv := fun A => by ext t; simp }
  have h3 := e.sum_comp fun A => f A.card * (h ^ A.card * (1 - h) ^ (T - A.card))
  refine (Eq.trans ?_ h3).trans ?_
  · rfl
  · rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card fun n => f n * (h ^ n * (1 - h) ^ (T - n)), Finset.card_univ,
      Fintype.card_fin]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [nsmul_eq_mul]
    ring

end Fresh

/-! ### The curves of ordinary DP-SGD -/

/-- The remove curve `d_n⁻(ε)` of `n` steps of ordinary DP-SGD with the rate `u`, the noise `σ` and the norm bound `1`: it is
`removeCurve` with constant parameters. -/
noncomputable def sgdCurve (u : ℝ≥0∞) (σ : ℝ≥0) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  removeCurve (fun _ => u) (fun _ => 1) (fun _ => σ) n ε

/-- The add curve `d_n⁺(ε)` of `n` steps of ordinary DP-SGD: the same product pair in the other order. -/
noncomputable def sgdAddCurve (u : ℝ≥0∞) (σ : ℝ≥0) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  hockeyStick ε (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2)) (Measure.pi fun _ : Fin n => pairP u 1 σ)

theorem sgdAddCurve_le {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    sgdAddCurve u σ n ε ≤ sgdCurve u σ n ε :=
  conjecture_twelve n hu hσ hε

/-- No participation gives no loss. -/
theorem sgdCurve_zero_steps (u : ℝ≥0∞) (σ : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) : sgdCurve u σ 0 ε = 0 := by
  have h : ∀ M : Measure ℝ, (Measure.pi fun _ : Fin 0 => M) = Measure.dirac Fin.elim0 := fun M => Measure.pi_of_empty _ _
  rw [sgdCurve, removeCurve, h, h, hockeyStick_self, tsub_eq_zero_of_le]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)

theorem sgdCurve_one_step (u : ℝ≥0∞) (hu : u ≤ 1) (σ : ℝ≥0) (ε : ℝ) : sgdCurve u σ 1 ε = flatPatientDelta u σ ε := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have e : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (Measure.pi fun _ : Fin 1 => μ).map (MeasurableEquiv.funUnique (Fin 1) ℝ) = μ := fun μ _ =>
    (measurePreserving_funUnique μ (Fin 1)).map_eq
  rw [sgdCurve, removeCurve, flatPatientDelta, ← hockeyStick_map_equiv ε _ _ (MeasurableEquiv.funUnique (Fin 1) ℝ), e, e]

/-- **The `T`-fold product of the released-indicator pair, remove direction**: its divergence is the binomial average of the curves of
ordinary DP-SGD with the rate `u`. -/
theorem hockeyStick_pi_releasedStep_remove {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
      = ∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * sgdCurve u σ n ε := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  rw [pi_releasedStep hh, pi_releasedStep hh, hockeyStick_bind_taggedPi, ← lintegral_bernoulliMask_participations hh]
  rfl

/-- The same identity in the add direction. -/
theorem hockeyStick_pi_releasedStep_add {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) (σ : ℝ≥0) (T : ℕ) (ε : ℝ) :
    hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
      = ∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * sgdAddCurve u σ n ε := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  rw [pi_releasedStep hh, pi_releasedStep hh, hockeyStick_bind_taggedPi, ← lintegral_bernoulliMask_participations hh]
  rfl

/-! ### The mechanism -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {U : Type*} [Fintype U]

/-- The hospital takes part in step `t` of the schedule `s` (steps after the end of the schedule have no participation). -/
def activeAt {T : ℕ} (s : Fin T → Bool) (t : ℕ) : Bool := if h : t < T then s ⟨t, h⟩ else false

lemma activeAt_fin {T : ℕ} (s : Fin T → Bool) (t : Fin T) : activeAt s t = s t := by simp [activeAt]

/-- Step `t` for the schedule `s`. If the hospital takes part, this is the step of adaptive DP-SGD with the rate `u` (`sgdKernel`): each
patient of `D` is sampled with probability `u`, the gradient `g t hist i` can depend on all earlier outputs, and the noise is
`N(0, σ² I)`. If the hospital does not take part, the output is the noise. -/
noncomputable def scheduledKernel {T : ℕ} (u : ℝ≥0∞) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) (s : Fin T → Bool) (t : ℕ) : Kernel (Fin t → E) E :=
  if activeAt s t = true then sgdKernel (fun _ => u) (fun _ => σ) g D hg t else Kernel.const _ (isoGaussian E σ)

/-- The transcript of `T` adaptive steps for a fixed schedule `s`. -/
noncomputable def scheduledRun {T : ℕ} (u : ℝ≥0∞) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) (s : Fin T → Bool) : Measure (Fin T → E) :=
  adaptiveRun (scheduledKernel u σ g hg D s) T

/-- **The mechanism**: draw a schedule `s` from the law `π`, run the `T` adaptive steps with fresh sampling coins and fresh noise, and
release only the noisy sums. The schedule is hidden. The bind over `π` is the independence hypothesis: the schedule is independent of
the data, of the sampling coins of the patients and of the Gaussian noise. The law `π` is arbitrary, so the participations of
different steps can be dependent. -/
noncomputable def hospitalRun {T : ℕ} (π : Measure (Fin T → Bool)) (u : ℝ≥0∞) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) : Measure (Fin T → E) :=
  π.bind (scheduledRun u σ g hg D)

theorem isMarkovKernel_scheduledKernel {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) (s : Fin T → Bool) (t : ℕ) :
    IsMarkovKernel (scheduledKernel u σ g hg D s t) := by
  have := isMarkovKernel_sgdKernel (fun _ => hu) (fun _ => σ) g D hg t
  unfold scheduledKernel
  split_ifs <;> infer_instance

theorem isProbabilityMeasure_scheduledRun {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) (s : Fin T → Bool) :
    IsProbabilityMeasure (scheduledRun u σ g hg D s) := by
  have := isMarkovKernel_scheduledKernel hu σ g hg D s
  exact adaptiveRun_isProbabilityMeasure _ T

/-- A run depends only on the kernels of its steps. -/
private lemma adaptiveRun_congr {Y : Type*} [MeasurableSpace Y] {κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y} :
    ∀ T : ℕ, (∀ t < T, κ t = κ' t) → adaptiveRun κ T = adaptiveRun κ' T
  | 0, _ => rfl
  | T + 1, h => by
    rw [adaptiveRun, adaptiveRun, adaptiveRun_congr T fun t ht => h t (ht.trans T.lt_succ_self), h T T.lt_succ_self]

/-- If the hospital takes part in each step, the run is ordinary adaptive DP-SGD (`dpsgd`) with the rate `u`. -/
theorem scheduledRun_all {T : ℕ} (u : ℝ≥0∞) (σ : ℝ≥0) (g : ∀ t : ℕ, (Fin t → E) → U → E)
    (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) :
    scheduledRun (T := T) u σ g hg D (fun _ => true) = dpsgd (fun _ => u) (fun _ => σ) g hg T D := by
  refine adaptiveRun_congr T fun t ht => ?_
  rw [scheduledKernel, ite_eq_left (by simp [activeAt, ht])]

variable [DecidableEq U]

/-! ### The upper bound -/

/-- For a fixed schedule, the pair of each step and each history is dominated by the scalar pair at the participations and by two equal
noise laws at the other steps. -/
private lemma dominates_scheduledKernel {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) {i₀ : U} (hi : i₀ ∈ D)
    (hC : ∀ t y, ‖g t y i₀‖ ≤ 1) (s : Fin T → Bool) (t : ℕ) (y : Fin t → E) :
    Dominates (if activeAt s t = true then pairP u 1 σ else gaussianReal 0 (σ ^ 2))
        (if activeAt s t = true then gaussianReal 0 (σ ^ 2) else gaussianReal 0 (σ ^ 2))
        (scheduledKernel u σ g hg D s t y) (scheduledKernel u σ g hg (D.erase i₀) s t y) ∧
      Dominates (if activeAt s t = true then gaussianReal 0 (σ ^ 2) else gaussianReal 0 (σ ^ 2))
        (if activeAt s t = true then pairP u 1 σ else gaussianReal 0 (σ ^ 2))
        (scheduledKernel u σ g hg (D.erase i₀) s t y) (scheduledKernel u σ g hg D s t y) := by
  unfold scheduledKernel
  split_ifs with ha
  · exact ⟨dominates_sampledStep_remove hu hσ D (g t y) hi (hC t y), dominates_sampledStep_add hu hσ D (g t y) hi (hC t y)⟩
  · have h : Dominates (gaussianReal 0 (σ ^ 2)) (gaussianReal 0 (σ ^ 2)) (isoGaussian E σ) (isoGaussian E σ) := fun ε => by
      rw [hockeyStick_self, hockeyStick_self]
    exact ⟨h, h⟩

/-- **Upper bound with a released schedule and with a hidden schedule, remove direction.** For each law `π` of the schedule, each real
`ε`, all adaptive gradient rules and each number of patients, the divergence is at most the average of the curve of ordinary DP-SGD over
the number of participations. Only the target `i₀` needs the norm bound. -/
theorem hospitalRun_remove_le {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) {i₀ : U} (hi : i₀ ∈ D)
    (hC : ∀ t y, ‖g t y i₀‖ ≤ 1) (ε : ℝ) :
    hockeyStick ε (revealCoin π (scheduledRun u σ g hg D)) (revealCoin π (scheduledRun u σ g hg (D.erase i₀)))
        ≤ ∫⁻ s, sgdCurve u σ (participations s) ε ∂π ∧
      hockeyStick ε (hospitalRun π u σ g hg D) (hospitalRun π u σ g hg (D.erase i₀)) ≤ ∫⁻ s, sgdCurve u σ (participations s) ε ∂π := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have := fun s : Fin T → Bool => isMarkovKernel_scheduledKernel hu σ g hg D s
  have := fun s : Fin T → Bool => isMarkovKernel_scheduledKernel hu σ g hg (D.erase i₀) s
  have h := hockeyStick_publicCoin_adaptiveRun_le π
    (fun s t y => (dominates_scheduledKernel hu hσ g hg D hi hC s t y).1) T ε
  simp only [activeAt_fin, hockeyStick_pi_schedule] at h
  exact h

/-- **Upper bound, add direction.** -/
theorem hospitalRun_add_le {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) {i₀ : U} (hi : i₀ ∈ D)
    (hC : ∀ t y, ‖g t y i₀‖ ≤ 1) (ε : ℝ) :
    hockeyStick ε (revealCoin π (scheduledRun u σ g hg (D.erase i₀))) (revealCoin π (scheduledRun u σ g hg D))
        ≤ ∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π ∧
      hockeyStick ε (hospitalRun π u σ g hg (D.erase i₀)) (hospitalRun π u σ g hg D)
        ≤ ∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have := fun s : Fin T → Bool => isMarkovKernel_scheduledKernel hu σ g hg D s
  have := fun s : Fin T → Bool => isMarkovKernel_scheduledKernel hu σ g hg (D.erase i₀) s
  have h := hockeyStick_publicCoin_adaptiveRun_le π
    (fun s t y => (dominates_scheduledKernel hu hσ g hg D hi hC s t y).2) T ε
  simp only [activeAt_fin, hockeyStick_pi_schedule] at h
  exact h

/-- **Fresh participation coins: domination by the `T`-fold product of the released-indicator pair**, for each real `ε` and in both
directions. The hospital takes part in each step with the probability `h`, independently. -/
theorem dominates_hospitalRun_fresh {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset U) {i₀ : U} (hi : i₀ ∈ D)
    (hC : ∀ t y, ‖g t y i₀‖ ≤ 1) :
    Dominates (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
        (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (hospitalRun (bernoulliMask (Fin T) h) u σ g hg D) (hospitalRun (bernoulliMask (Fin T) h) u σ g hg (D.erase i₀)) ∧
      Dominates (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))
        (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
        (hospitalRun (bernoulliMask (Fin T) h) u σ g hg (D.erase i₀)) (hospitalRun (bernoulliMask (Fin T) h) u σ g hg D) := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  refine ⟨fun ε => ?_, fun ε => ?_⟩
  · rw [hockeyStick_pi_releasedStep_remove hh hu, ← lintegral_bernoulliMask_participations hh]
    exact (hospitalRun_remove_le _ hu hσ g hg D hi hC ε).2
  · rw [hockeyStick_pi_releasedStep_add hh hu, ← lintegral_bernoulliMask_participations hh]
    exact (hospitalRun_add_le _ hu hσ g hg D hi hC ε).2

end Model

/-! ### Approximation in total variation -/

section Approx

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `P S ≤ P' S + η` for each event `S`. For probability measures this says that the total variation distance is at most `η`. -/
private def TvLE (η : ℝ≥0∞) (P P' : Measure Ω) : Prop := ∀ S, MeasurableSet S → P S ≤ P' S + η

private lemma TvLE.symm {η : ℝ≥0∞} {P P' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h : TvLE η P P') :
    TvLE η P' P := fun S hS => by
  have h1 := h Sᶜ hS.compl
  have h2 := prob_add_prob_compl (μ := P) hS
  have h3 := prob_add_prob_compl (μ := P') hS
  refine (ENNReal.add_le_add_iff_right (measure_ne_top P' Sᶜ)).1 ?_
  calc P' S + P' Sᶜ = P S + P Sᶜ := by rw [h2, h3]
    _ ≤ P S + (P' Sᶜ + η) := by gcongr
    _ = _ := by ring

private lemma TvLE.prod {η₁ η₂ : ℝ≥0∞} {P P' : Measure Ω} {Q Q' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] (h₁ : TvLE η₁ P P') (h₂ : TvLE η₂ Q Q') :
    TvLE (η₁ + η₂) (P.prod Q) (P'.prod Q') := fun S hS => by
  calc P.prod Q S = ∫⁻ x, Q (Prod.mk x ⁻¹' S) ∂P := Measure.prod_apply hS
    _ ≤ ∫⁻ x, (Q' (Prod.mk x ⁻¹' S) + η₂) ∂P := lintegral_mono fun x => h₂ _ (measurable_prodMk_left hS)
    _ = P.prod Q' S + η₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, Measure.prod_apply hS]
    _ = ∫⁻ y, P ((fun x => (x, y)) ⁻¹' S) ∂Q' + η₂ := by rw [Measure.prod_apply_symm hS]
    _ ≤ ∫⁻ y, (P' ((fun x => (x, y)) ⁻¹' S) + η₁) ∂Q' + η₂ := by
        gcongr with y
        exact h₁ _ (measurable_prodMk_right hS)
    _ = P'.prod Q' S + (η₁ + η₂) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, Measure.prod_apply_symm hS, add_assoc]

private lemma TvLE.pi {η : ℝ≥0∞} : ∀ {n : ℕ} {P P' : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (P' i)], (∀ i, TvLE η (P i) (P' i)) → TvLE (n * η) (Measure.pi P) (Measure.pi P')
  | 0, P, P', _, _, _ => fun S _ => by
    rw [Measure.pi_of_empty P Fin.elim0, Measure.pi_of_empty P' Fin.elim0]
    exact le_self_add
  | n + 1, P, P', _, _, h => fun S hS => by
    have h1 := (h 0).prod (TvLE.pi (P := fun i : Fin n => P i.succ) (P' := fun i => P' i.succ) fun i => h i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
    have h2 : ∀ (R : Fin (n + 1) → Measure Ω) [∀ i, IsProbabilityMeasure (R i)],
        Measure.pi R S = ((R 0).prod (Measure.pi fun i : Fin n => R i.succ)) (e.symm ⁻¹' S) := fun R _ => by
      have h3 := (measurePreserving_piFinSuccAbove R 0).map_eq
      simp only [Fin.zero_succAbove] at h3
      rw [← h3, Measure.map_apply e.measurable (e.symm.measurable hS), ← preimage_comp]
      simp
    rw [h2 P, h2 P']
    refine (h1 _ (e.symm.measurable hS)).trans (le_of_eq ?_)
    push_cast
    ring

private lemma TvLE.bind {C : Type*} [MeasurableSpace C] [DiscreteMeasurableSpace C] (π : Measure C) [IsProbabilityMeasure π]
    {η : ℝ≥0∞} {K K' : C → Measure Ω} (h : ∀ c, TvLE η (K c) (K' c)) : TvLE η (π.bind K) (π.bind K') := fun S hS => by
  rw [Measure.bind_apply hS Measurable.of_discrete.aemeasurable, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  calc _ ≤ ∫⁻ c, (K' c S + η) ∂π := lintegral_mono fun c => h c S hS
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The hockey-stick divergence is continuous for the total variation distance. -/
private lemma TvLE.hockeyStick_le {η : ℝ≥0∞} {P P' Q Q' : Measure Ω} (hP : TvLE η P P') (hQ : TvLE η Q' Q) (ε : ℝ) :
    hockeyStick ε P Q ≤ hockeyStick ε P' Q' + (1 + ENNReal.ofReal (Real.exp ε)) * η := by
  rw [hockeyStick_le_iff, indist_approx_iff]
  intro S hS
  calc P S ≤ P' S + η := hP S hS
    _ ≤ ENNReal.ofReal (Real.exp ε) * Q' S + hockeyStick ε P' Q' + η := by gcongr; exact apply_le_hockeyStick ε P' Q' hS
    _ ≤ ENNReal.ofReal (Real.exp ε) * (Q S + η) + hockeyStick ε P' Q' + η := by gcongr; exact hQ S hS
    _ = _ := by ring

end Approx

/-! ### The lower bound: small equal co-patients -/

section Lower

open private tlp_sampledStep_map_inner tlp_isoGaussian_real tlp_abs_avg_sub_le tlp_cfg_moments tlp_tendsto_Iic
  from DPLean.Sampling.TwoLevelPatient

/-- The decoder of one step. If the output is larger than `m / 2`, it reports a participation and subtracts `m`. If not, it reports the
null symbol. -/
private noncomputable def decodeStep (m x : ℝ) : Bool × ℝ := if m / 2 < x then (true, x - m) else (false, 0)

private lemma measurable_decodeStep (m : ℝ) : Measurable (decodeStep m) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const

/-- The error of the decoder at one step, for `n` co-patients with the gradient `c`. -/
private noncomputable def stepError (u : ℝ≥0∞) (σ : ℝ≥0) (n : ℕ) (c : ℝ) : ℝ :=
  √(n * c ^ 2) / σ + (gaussianReal 0 (σ ^ 2)).real (Iic (-(u.toReal * (n * c) / 2)))
    + (gaussianReal 1 (σ ^ 2)).real (Iic (-(u.toReal * (n * c) / 2)))

private lemma mix_one' {Ω : Type*} [MeasurableSpace Ω] (R P : Measure Ω) : mix 1 R P = P := by
  ext S _; simp [mix_apply]

private lemma le_add_of_real_le {Ω : Type*} [MeasurableSpace Ω] {P P' : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {A B : Set Ω} {η : ℝ} (hη : 0 ≤ η) (h : P.real A ≤ P'.real B + η) : P A ≤ P' B + ENNReal.ofReal η := by
  rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := P'), ← ENNReal.ofReal_add measureReal_nonneg hη]
  exact ENNReal.ofReal_le_ofReal h

/-- The decoded output of one step without participation. -/
private lemma decode_inactive (u : ℝ≥0∞) (σ : ℝ≥0) (n : ℕ) (c : ℝ) :
    TvLE (ENNReal.ofReal (stepError u σ n c)) (Measure.dirac ((false, 0) : Bool × ℝ))
      ((gaussianReal 0 (σ ^ 2)).map (decodeStep (u.toReal * (n * c)))) := by
  set m := u.toReal * (n * c) with hm
  intro S hS
  rw [Measure.map_apply (measurable_decodeStep m) hS, Measure.dirac_apply' _ hS]
  by_cases h0 : ((false, 0) : Bool × ℝ) ∈ S
  · have h1 : (gaussianReal 0 (σ ^ 2)).real (Ioi (m / 2)) ≤ (gaussianReal 0 (σ ^ 2)).real (Iic (-(m / 2))) := by
      have e : (gaussianReal 0 (σ ^ 2)).map (fun x => -x) = gaussianReal 0 (σ ^ 2) := by rw [gaussianReal_map_neg, neg_zero]
      nth_rw 2 [← e]
      rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
      have : m / 2 < x := hx
      simp only [mem_preimage, mem_Iic]
      linarith
    have h2 : (gaussianReal 0 (σ ^ 2)).real (Iic (m / 2)) ≤ (gaussianReal 0 (σ ^ 2)).real (decodeStep m ⁻¹' S) :=
      measureReal_mono fun x hx => by
        have : ¬m / 2 < x := not_lt.2 hx
        simpa [decodeStep, this] using h0
    have h3 := probReal_add_probReal_compl (μ := gaussianReal 0 (σ ^ 2)) (measurableSet_Iic (a := m / 2))
    rw [compl_Iic] at h3
    have h4 : 1 ≤ (gaussianReal 0 (σ ^ 2)).real (decodeStep m ⁻¹' S) + stepError u σ n c := by
      have h5 : 0 ≤ √(n * c ^ 2) / σ := by positivity
      have h6 : 0 ≤ (gaussianReal 1 (σ ^ 2)).real (Iic (-(m / 2))) := measureReal_nonneg
      rw [stepError, ← hm]
      linarith
    have h7 : 0 ≤ stepError u σ n c := by unfold stepError; positivity
    rw [indicator_of_mem h0, Pi.one_apply, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg h7, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h4
  · rw [indicator_of_notMem h0]
    exact zero_le

/-- The decoded outputs of one step with participation, with the target and without the target. -/
private lemma decode_active {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (n : ℕ) (c : ℝ) :
    TvLE (ENNReal.ofReal (stepError u σ n c)) ((pairP u 1 σ).map (Prod.mk true))
        ((sampledStep u σ Finset.univ (smallCoPatients n c)).map (decodeStep (u.toReal * (n * c)))) ∧
      TvLE (ENNReal.ofReal (stepError u σ n c)) ((gaussianReal 0 (σ ^ 2)).map (Prod.mk true))
        ((sampledStep u σ (Finset.univ.erase 0) (smallCoPatients n c)).map (decodeStep (u.toReal * (n * c)))) := by
  have : Fact (u ≤ 1) := ⟨hu⟩
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) Finset.univ (smallCoPatients n c)
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) (Finset.univ.erase 0) (smallCoPatients n c)
  have hu1 : u.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
  have hu0 : 0 ≤ u.toReal := ENNReal.toReal_nonneg
  have h7 : 0 ≤ stepError u σ n c := by unfold stepError; positivity
  set m := u.toReal * (n * c) with hm
  -- the mean over the co-patients, for one event
  have key : ∀ {S : Set (Bool × ℝ)}, MeasurableSet S → ∀ a : ℝ, a = 0 ∨ a = 1 →
      (gaussianReal a (σ ^ 2)).real (Prod.mk true ⁻¹' S) ≤ ∫ b, (gaussianReal
        (a + ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i) (σ ^ 2)).real
          {x | m / 2 < x ∧ x - m ∈ Prod.mk true ⁻¹' S} ∂(bernoulliMask (Fin (n + 1)) u) + stepError u σ n c := by
    intro S hS a ha
    have h := (abs_le.1 (tlp_abs_avg_sub_le (bernoulliMask (Fin (n + 1)) u)
      (fun b => ∑ i ∈ Finset.univ.erase 0 with b i = true, smallCoPatients n c i) hσ a
      (tlp_cfg_moments n c hu).1 (tlp_cfg_moments n c hu).2 (measurable_prodMk_left (x := true) hS))).1
    have h5 : 0 ≤ (gaussianReal 0 (σ ^ 2)).real (Iic (-(m / 2))) := measureReal_nonneg
    have h6 : 0 ≤ (gaussianReal 1 (σ ^ 2)).real (Iic (-(m / 2))) := measureReal_nonneg
    rw [stepError, ← hm]
    rcases ha with rfl | rfl <;> linarith
  have hsub : ∀ S : Set (Bool × ℝ), {x | m / 2 < x ∧ x - m ∈ Prod.mk true ⁻¹' S} ⊆ decodeStep m ⁻¹' S := fun S x hx => by
    simpa [decodeStep, hx.1] using hx.2
  have hAm : ∀ {S : Set (Bool × ℝ)}, MeasurableSet S → MeasurableSet {x | m / 2 < x ∧ x - m ∈ Prod.mk true ⁻¹' S} := fun hS =>
    (measurableSet_lt measurable_const measurable_id).inter ((measurable_id.sub_const m) (measurable_prodMk_left hS))
  constructor
  · intro S hS
    rw [Measure.map_apply measurable_prodMk_left hS, Measure.map_apply (measurable_decodeStep m) hS]
    refine le_add_of_real_le h7 (le_trans ?_ (add_le_add_left (measureReal_mono (hsub S)) _))
    have h1 := twoLevelPatient_with_real (h := 1) le_rfl hu σ (smallCoPatients n c) 0 (hAm hS)
    have h2 := twoLevelPatient_with_real (h := 1) (U := Unit) le_rfl hu σ (fun _ => 1) () (measurable_prodMk_left (x := true) hS)
    rw [twoLevelPatientStep, mix_one'] at h1
    have k0 := key hS 0 (Or.inl rfl)
    have k1 := key hS 1 (Or.inr rfl)
    simp only [zero_add] at k0
    have h3 : (pairP u 1 σ).real (Prod.mk true ⁻¹' S) = (1 - u.toReal) * (gaussianReal 0 (σ ^ 2)).real (Prod.mk true ⁻¹' S)
        + u.toReal * (gaussianReal 1 (σ ^ 2)).real (Prod.mk true ⁻¹' S) := by
      have hut : u ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
      rw [pairP, measureReal_def, mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top hut (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_sub_of_le hu ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    rw [h1, h3, show smallCoPatients n c 0 = 1 by simp [smallCoPatients], ENNReal.toReal_one]
    nlinarith [mul_le_mul_of_nonneg_left k0 (sub_nonneg.2 hu1), mul_le_mul_of_nonneg_left k1 hu0]
  · intro S hS
    rw [Measure.map_apply measurable_prodMk_left hS, Measure.map_apply (measurable_decodeStep m) hS]
    refine le_add_of_real_le h7 (le_trans ?_ (add_le_add_left (measureReal_mono (hsub S)) _))
    have h1 := twoLevelPatient_without_real (h := 1) le_rfl hu σ (smallCoPatients n c) 0 (hAm hS)
    rw [twoLevelPatientStep, mix_one'] at h1
    have k0 := key hS 0 (Or.inl rfl)
    simp only [zero_add] at k0
    rw [h1, ENNReal.toReal_one]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For constant gradients in the direction `e`, a function of the coordinates in this direction gives independent steps for each fixed
schedule. -/
private lemma scheduledRun_map {U Z : Type*} [Fintype U] [MeasurableSpace Z] {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) (σ : ℝ≥0) (a : U → ℝ)
    {e : E} (he : ‖e‖ = 1) (D : Finset U) (hg : ∀ (t : ℕ) (i : U), Measurable fun _ : Fin t → E => a i • e) {f : ℝ → Z}
    (hf : Measurable f) (s : Fin T → Bool) :
    (scheduledRun u σ (fun _ _ i => a i • e) hg D s).map (fun y t => f (inner ℝ e (y t)))
      = Measure.pi fun t => if s t = true then (sampledStep u σ D a).map f else (gaussianReal 0 (σ ^ 2)).map f := by
  have hin : Measurable fun x : E => inner ℝ e x := by fun_prop
  have := isMarkovKernel_scheduledKernel (T := T) hu σ (fun _ _ i => a i • e) hg D s
  have := SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) D a
  have h := SGD.adaptiveRun_map_eq_pi (scheduledKernel u σ (fun _ _ i => a i • e) hg D s) (hf.comp hin)
    (fun t => if activeAt s t = true then (sampledStep u σ D a).map f else (gaussianReal 0 (σ ^ 2)).map f) (fun t y => by
      unfold scheduledKernel
      split_ifs
      · rw [← tlp_sampledStep_map_inner u σ D a he, Measure.map_map hf hin]
        rfl
      · rw [Kernel.const_apply, ← isoGaussian_map_inner σ he, Measure.map_map hf hin]) T
  simp only [activeAt_fin] at h
  exact h

/-- **Explicit error of the lower bound.** One hospital with `n` co-patients that all have the gradient `c • e`, and the target with the
gradient `e`. In both directions the divergence is at least the average curve minus `(1 + e^ε) T` times the error of one step. -/
private lemma lower_with_error {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) (n : ℕ) (c : ℝ)
    (hg : ∀ (t : ℕ) (i : Fin (n + 1)), Measurable fun _ : Fin t → E => smallCoPatients n c i • e) (ε : ℝ) :
    ∫⁻ s, sgdCurve u σ (participations s) ε ∂π ≤ hockeyStick ε
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n c i • e) hg Finset.univ)
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n c i • e) hg (Finset.univ.erase 0))
          + (1 + ENNReal.ofReal (Real.exp ε)) * (T * ENNReal.ofReal (stepError u σ n c)) ∧
      ∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π ≤ hockeyStick ε
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n c i • e) hg (Finset.univ.erase 0))
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n c i • e) hg Finset.univ)
          + (1 + ENNReal.ofReal (Real.exp ε)) * (T * ENNReal.ofReal (stepError u σ n c)) := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have hstep := fun D : Finset (Fin (n + 1)) => SGD.isProbabilityMeasure_sampledStep hu (σ : ℝ) D (smallCoPatients n c)
  set f := decodeStep (u.toReal * (n * c)) with hf
  have hfm : Measurable f := measurable_decodeStep _
  set K : Finset (Fin (n + 1)) → (Fin T → Bool) → Measure (Fin T → Bool × ℝ) := fun D s =>
    Measure.pi fun t => if s t = true then (sampledStep u σ D (smallCoPatients n c)).map f else (gaussianReal 0 (σ ^ 2)).map f with hK
  have hKp : ∀ D s, IsProbabilityMeasure (K D s) := fun D s => by rw [hK]; infer_instance
  have hF : Measurable fun (y : Fin T → E) t => f (inner ℝ e (y t)) := by fun_prop
  -- the decoded transcripts
  have hmap : ∀ D, (hospitalRun π u σ (fun _ _ i => smallCoPatients n c i • e) hg D).map (fun y t => f (inner ℝ e (y t)))
      = π.bind (K D) := fun D => by
    ext S hS
    rw [Measure.map_apply hF hS, hospitalRun, Measure.bind_apply (hF hS) Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [← Measure.map_apply hF hS, scheduledRun_map hu σ _ he D hg hfm s]
  have hbp : ∀ (L : (Fin T → Bool) → Measure (Fin T → Bool × ℝ)) [∀ s, IsProbabilityMeasure (L s)],
      IsProbabilityMeasure (π.bind L) := fun L _ => by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp
  -- the decoded experiment is close to the tagged experiment
  have h1 : TvLE (T * ENNReal.ofReal (stepError u σ n c)) (π.bind (taggedPi (pairP u 1 σ))) (π.bind (K Finset.univ)) :=
    TvLE.bind π fun s => TvLE.pi fun t => by
      split_ifs
      · exact (decode_active hu hσ n c).1
      · exact decode_inactive u σ n c
  have h2 : TvLE (T * ENNReal.ofReal (stepError u σ n c)) (π.bind (taggedPi (gaussianReal 0 (σ ^ 2))))
      (π.bind (K (Finset.univ.erase 0))) :=
    TvLE.bind π fun s => TvLE.pi fun t => by
      split_ifs
      · exact (decode_active hu hσ n c).2
      · exact decode_inactive u σ n c
  have := hbp (K Finset.univ)
  have := hbp (K (Finset.univ.erase 0))
  have := hbp (taggedPi (pairP u 1 σ))
  have := hbp (taggedPi (gaussianReal 0 (σ ^ 2)))
  constructor
  · refine (hockeyStick_bind_taggedPi π _ _ ε).symm.trans_le ((TvLE.hockeyStick_le h1 h2.symm ε).trans ?_)
    rw [← hmap, ← hmap]
    gcongr
    exact hockeyStick_map_le ε _ _ hF
  · refine (hockeyStick_bind_taggedPi π _ _ ε).symm.trans_le ((TvLE.hockeyStick_le h2 h1.symm ε).trans ?_)
    rw [← hmap, ← hmap]
    gcongr
    exact hockeyStick_map_le ε _ _ hF

private lemma tendsto_stepError {u : ℝ≥0∞} (hu : u ≤ 1) (hu0 : u ≠ 0) (σ : ℝ≥0) :
    Tendsto (fun n : ℕ => stepError u σ n ((n : ℝ) ^ (-(3 / 4) : ℝ))) atTop (𝓝 0) := by
  have hu' : 0 < u.toReal := ENNReal.toReal_pos hu0 (ne_top_of_le_ne_top ENNReal.one_ne_top hu)
  have hc1 : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ) ^ (-(3 / 4) : ℝ)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply]
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num
  have hc2 : Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    nth_rw 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    norm_num
  have hm := hc1.const_mul_atTop hu'
  have h1 := ((Real.continuous_sqrt.tendsto 0).comp hc2).div_const (σ : ℝ)
  rw [Real.sqrt_zero, zero_div] at h1
  simpa [stepError] using (h1.add (tlp_tendsto_Iic 0 σ hm)).add (tlp_tendsto_Iic 1 σ hm)

/-- **The bound is approached in both directions by one sequence.** The target has the gradient `e` (a unit vector), and `n` co-patients
have the gradient `n^(-3/4) • e`. The gradients are constant, so adaptivity does not help the adversary. For `u ≠ 0` and each real `ε`,
the two divergences tend to the average curves. -/
theorem tendsto_hospitalRun_smallCoPatients {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1)
    (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) (ε : ℝ) :
    Tendsto (fun n : ℕ => hockeyStick ε
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) i • e) (fun _ _ => measurable_const) Finset.univ)
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) i • e) (fun _ _ => measurable_const)
          (Finset.univ.erase 0))) atTop (𝓝 (∫⁻ s, sgdCurve u σ (participations s) ε ∂π)) ∧
      Tendsto (fun n : ℕ => hockeyStick ε
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) i • e) (fun _ _ => measurable_const)
          (Finset.univ.erase 0))
        (hospitalRun π u σ (fun _ _ i => smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) i • e) (fun _ _ => measurable_const) Finset.univ))
          atTop (𝓝 (∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π)) := by
  have herr : Tendsto (fun n : ℕ => (1 + ENNReal.ofReal (Real.exp ε)) *
      (T * ENNReal.ofReal (stepError u σ n ((n : ℝ) ^ (-(3 / 4) : ℝ))))) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_stepError hu hu0 σ)
    rw [ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := (T : ℝ≥0∞)) h1 (Or.inr (by simp))
    have h3 := ENNReal.Tendsto.const_mul (a := 1 + ENNReal.ofReal (Real.exp ε)) h2 (Or.inr (by simp))
    simpa using h3
  -- squeeze between `V - error` and `V`
  have squeeze : ∀ (V : ℝ≥0∞) (x : ℕ → ℝ≥0∞), (∀ n, x n ≤ V) → (∀ n : ℕ, V ≤ x n + (1 + ENNReal.ofReal (Real.exp ε)) *
      (T * ENNReal.ofReal (stepError u σ n ((n : ℝ) ^ (-(3 / 4) : ℝ))))) → V ≠ ∞ → Tendsto x atTop (𝓝 V) := by
    intro V x h1 h2 hV
    have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := V)) herr (Or.inl hV)
    rw [tsub_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => tsub_le_iff_right.2 (h2 n)) h1
  have hnorm : ∀ n : ℕ, ∀ (t : ℕ) (_ : Fin t → E), ‖smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) 0 • e‖ ≤ 1 := fun n _ _ => by
    simp [smallCoPatients, he]
  have hle1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P], hockeyStick ε P Q ≤ 1 := fun P Q _ =>
    iSup₂_le fun S _ => tsub_le_self.trans prob_le_one
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  constructor
  · refine squeeze _ _ (fun n => (hospitalRun_remove_le π hu hσ _ _ Finset.univ (Finset.mem_univ 0) (hnorm n) ε).2)
      (fun n => (lower_with_error π hu hσ he n _ (fun _ _ => measurable_const) ε).1) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono fun s => hle1 _ _
      _ = 1 := by simp
  · refine squeeze _ _ (fun n => (hospitalRun_add_le π hu hσ _ _ Finset.univ (Finset.mem_univ 0) (hnorm n) ε).2)
      (fun n => (lower_with_error π hu hσ he n _ (fun _ _ => measurable_const) ε).2) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono fun s => hle1 _ _
      _ = 1 := by simp

end Lower

/-! ### The exact supremum -/

section Sup

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- All values of the remove divergence at the level `ε`: for each number `K` of patients of the hospital, all measurable adaptive
gradient rules `g` in `E` of norm at most `1`, and each target `i₀`. -/
def removeValues {T : ℕ} (π : Measure (Fin T → Bool)) (u : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : Set ℝ≥0∞ :=
  {x | ∃ (K : ℕ) (g : ∀ t : ℕ, (Fin t → E) → Fin K → E) (hg : ∀ t i, Measurable fun y => g t y i) (i₀ : Fin K),
    (∀ t y i, ‖g t y i‖ ≤ 1) ∧
      x = hockeyStick ε (hospitalRun π u σ g hg Finset.univ) (hospitalRun π u σ g hg (Finset.univ.erase i₀))}

/-- All values of the add divergence at the level `ε`, for the same mechanisms. -/
def addValues {T : ℕ} (π : Measure (Fin T → Bool)) (u : ℝ≥0∞) (σ : ℝ≥0) (ε : ℝ) : Set ℝ≥0∞ :=
  {x | ∃ (K : ℕ) (g : ∀ t : ℕ, (Fin t → E) → Fin K → E) (hg : ∀ t i, Measurable fun y => g t y i) (i₀ : Fin K),
    (∀ t y i, ‖g t y i‖ ≤ 1) ∧
      x = hockeyStick ε (hospitalRun π u σ g hg (Finset.univ.erase i₀)) (hospitalRun π u σ g hg Finset.univ)}

variable {E}

private lemma sgdCurve_zero_rate (σ : ℝ≥0) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : sgdCurve 0 σ n ε = 0 ∧ sgdAddCurve 0 σ n ε = 0 := by
  have e : pairP 0 1 σ = gaussianReal 0 (σ ^ 2) := by ext S _; simp [pairP, mix_apply]
  have h : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp ε) = 0 := by
    rw [tsub_eq_zero_of_le]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  constructor
  · rw [sgdCurve, removeCurve, e, hockeyStick_self, h]
  · rw [sgdAddCurve, e, hockeyStick_self, h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_smallCoPatients_smul_le {e : E} (he : ‖e‖ = 1) (n : ℕ) (i : Fin (n + 1)) :
    ‖smallCoPatients n ((n : ℝ) ^ (-(3 / 4) : ℝ)) i • e‖ ≤ 1 := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  unfold smallCoPatients
  split_ifs
  · simp
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

/-- **The exact supremum, remove direction.** For each law `π` of the hidden schedule, each `u ∈ [0, 1]`, `σ > 0`, `ε ≥ 0` and in each
space `E` of dimension at least one, the least upper bound of the remove divergence is the curve of ordinary DP-SGD with the rate `u`,
averaged over the number of participations. -/
theorem isLUB_removeValues [Nontrivial E] {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (removeValues E π u σ ε) (∫⁻ s, sgdCurve u σ (participations s) ε ∂π) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro x ⟨K, g, hg, i₀, hC, rfl⟩
    exact (hospitalRun_remove_le π hu hσ g hg _ (Finset.mem_univ i₀) (fun t y => hC t y i₀) ε).2
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp [(sgdCurve_zero_rate σ _ hε).1]
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    exact le_of_tendsto' (tendsto_hospitalRun_smallCoPatients π hu hu0 hσ he ε).1 fun n =>
      hb ⟨n + 1, _, _, 0, fun _ _ i => norm_smallCoPatients_smul_le he n i, rfl⟩

/-- **The exact supremum, add direction.** -/
theorem isLUB_addValues [Nontrivial E] {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (addValues E π u σ ε) (∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro x ⟨K, g, hg, i₀, hC, rfl⟩
    exact (hospitalRun_add_le π hu hσ g hg _ (Finset.mem_univ i₀) (fun t y => hC t y i₀) ε).2
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp [(sgdCurve_zero_rate σ _ hε).2]
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    exact le_of_tendsto' (tendsto_hospitalRun_smallCoPatients π hu hu0 hσ he ε).2 fun n =>
      hb ⟨n + 1, _, _, 0, fun _ _ i => norm_smallCoPatients_smul_le he n i, rfl⟩

/-- **The exact two-sided privacy profile**: the least upper bound over both directions is the average remove curve. -/
theorem isLUB_patientValues [Nontrivial E] {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (removeValues E π u σ ε ∪ addValues E π u σ ε) (∫⁻ s, sgdCurve u σ (participations s) ε ∂π) := by
  have h := (isLUB_removeValues (E := E) π hu hσ hε).union (isLUB_addValues (E := E) π hu hσ hε)
  rwa [sup_eq_left.2 (lintegral_mono fun s => sgdAddCurve_le hu hσ _ hε)] at h

/-- **Fresh participation coins**: the hospital takes part in each step with the probability `h`, independently. The exact two-sided
profile is the binomial average of the curves of ordinary DP-SGD with the rate `u`, and it is equal to the divergence of the `T`-fold
product of the released-indicator pair. -/
theorem isLUB_patientValues_fresh [Nontrivial E] {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsLUB (removeValues E (bernoulliMask (Fin T) h) u σ ε ∪ addValues E (bernoulliMask (Fin T) h) u σ ε)
        (∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * sgdCurve u σ n ε) ∧
      IsLUB (removeValues E (bernoulliMask (Fin T) h) u σ ε ∪ addValues E (bernoulliMask (Fin T) h) u σ ε)
        (hockeyStick ε (Measure.pi fun _ : Fin T => releasedStep h (pairP u 1 σ))
          (Measure.pi fun _ : Fin T => releasedStep h (gaussianReal 0 (σ ^ 2)))) := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  have h1 := isLUB_patientValues (E := E) (bernoulliMask (Fin T) h) hu hσ hε
  rw [lintegral_bernoulliMask_participations hh T fun n => sgdCurve u σ n ε] at h1
  exact ⟨h1, by rwa [hockeyStick_pi_releasedStep_remove hh hu]⟩

/-- **Fresh participation coins, add direction.** -/
theorem isLUB_addValues_fresh [Nontrivial E] {h u : ℝ≥0∞} (hh : h ≤ 1) (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) (T : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsLUB (addValues E (bernoulliMask (Fin T) h) u σ ε)
      (∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * sgdAddCurve u σ n ε) := by
  have : Fact (h ≤ 1) := ⟨hh⟩
  have h1 := isLUB_addValues (E := E) (bernoulliMask (Fin T) h) hu hσ hε
  rwa [lintegral_bernoulliMask_participations hh T fun n => sgdAddCurve u σ n ε] at h1

/-- **Two steps, any joint law of the two participations**: the value is `P(one participation) d₁(ε) + P(two participations) d₂(ε)`. -/
theorem isLUB_patientValues_two [Nontrivial E] (π : Measure (Fin 2 → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (removeValues E π u σ ε ∪ addValues E π u σ ε)
      ((π {![true, false]} + π {![false, true]}) * sgdCurve u σ 1 ε + π {![true, true]} * sgdCurve u σ 2 ε) := by
  have h1 := isLUB_patientValues (E := E) π hu hσ hε
  have h2 : (Finset.univ : Finset (Fin 2 → Bool)) = {![false, false], ![true, false], ![false, true], ![true, true]} := by decide
  have p0 : participations ![false, false] = 0 := by decide
  have p1 : participations ![true, false] = 1 := by decide
  have p2 : participations ![false, true] = 1 := by decide
  have p3 : participations ![true, true] = 2 := by decide
  rw [lintegral_fintype, h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, p0, p1, p2, p3, sgdCurve_zero_steps u σ hε] at h1
  convert h1 using 1
  ring

/-- **A fixed number of participations.** If each possible schedule has exactly `m` participations (the steps can be random), the exact
two-sided profile is the curve of ordinary DP-SGD with `m` steps and the rate `u`. -/
theorem isLUB_patientValues_count [Nontrivial E] {T m : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π]
    (hm : ∀ᵐ s ∂π, participations s = m) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLUB (removeValues E π u σ ε ∪ addValues E π u σ ε) (sgdCurve u σ m ε) := by
  have h1 := isLUB_patientValues (E := E) π hu hσ hε
  rwa [lintegral_congr_ae (g := fun _ => sgdCurve u σ m ε) (by filter_upwards [hm] with s hs; rw [hs]), lintegral_const,
    measure_univ, mul_one] at h1

/-! ### Attainment: a known schedule -/

/-- One patient with the constant gradient `e` reaches the curves of ordinary DP-SGD for each fixed schedule, for each real `ε` and in
both directions. -/
theorem scheduledRun_onePatient {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) (s : Fin T → Bool)
    (ε : ℝ) :
    hockeyStick ε (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ s)
        (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) (Finset.univ.erase 0) s)
          = sgdCurve u σ (participations s) ε ∧
      hockeyStick ε (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) (Finset.univ.erase 0) s)
        (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ s)
          = sgdAddCurve u σ (participations s) ε := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have hF : Measurable fun (y : Fin T → E) t => id (inner ℝ e (y t)) := by fun_prop
  have hr := sampledStep_reaches (E := ℝ) (U := Fin 1) hu hσ 1 (e := 1) (by simp) 0
  have hid : (fun x : ℝ => inner ℝ (1 : ℝ) x) = id := by funext x; simp
  rw [hid, Measure.map_id, Measure.map_id] at hr
  simp only [smul_eq_mul, mul_one] at hr
  have h1 := scheduledRun_map hu σ (fun _ : Fin 1 => (1 : ℝ)) he Finset.univ (fun _ _ => measurable_const) measurable_id s
  have h2 := scheduledRun_map hu σ (fun _ : Fin 1 => (1 : ℝ)) he (Finset.univ.erase 0) (fun _ _ => measurable_const) measurable_id s
  simp only [one_smul, Measure.map_id] at h1 h2
  rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl, hr.1] at h1
  rw [show (Finset.univ : Finset (Fin 1)).erase 0 = ∅ from rfl, hr.2] at h2
  have hup1 := (hospitalRun_remove_le (Measure.dirac s) hu hσ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ
    (Finset.mem_univ 0) (fun _ _ => he.le) ε).2
  have hup2 := (hospitalRun_add_le (Measure.dirac s) hu hσ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ
    (Finset.mem_univ 0) (fun _ _ => he.le) ε).2
  rw [hospitalRun, hospitalRun, Measure.dirac_bind .of_discrete, Measure.dirac_bind .of_discrete, lintegral_dirac] at hup1 hup2
  constructor
  · refine le_antisymm hup1 (le_trans (le_of_eq ?_) (hockeyStick_map_le ε _ _ hF))
    change _ = hockeyStick ε (Measure.map _ (scheduledRun u σ _ _ {0} s)) (Measure.map _ (scheduledRun u σ _ _ ∅ s))
    rw [h1, h2, hockeyStick_pi_schedule]
    rfl
  · refine le_antisymm hup2 (le_trans (le_of_eq ?_) (hockeyStick_map_le ε _ _ hF))
    change _ = hockeyStick ε (Measure.map _ (scheduledRun u σ _ _ ∅ s)) (Measure.map _ (scheduledRun u σ _ _ {0} s))
    rw [h1, h2, hockeyStick_pi_schedule]
    rfl

/-- **A released schedule: the average curve is attained by one patient**, for each real `ε` and in both directions. -/
theorem revealCoin_onePatient {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {e : E} (he : ‖e‖ = 1) (ε : ℝ) :
    hockeyStick ε (revealCoin π (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ))
        (revealCoin π (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) (Finset.univ.erase 0)))
          = ∫⁻ s, sgdCurve u σ (participations s) ε ∂π ∧
      hockeyStick ε (revealCoin π (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) (Finset.univ.erase 0)))
        (revealCoin π (scheduledRun u σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) Finset.univ))
          = ∫⁻ s, sgdAddCurve u σ (participations s) ε ∂π := by
  have := fun D => isProbabilityMeasure_scheduledRun (T := T) hu σ (fun _ _ (_ : Fin 1) => e) (fun _ _ => measurable_const) D
  rw [hockeyStick_revealCoin, hockeyStick_revealCoin]
  exact ⟨lintegral_congr fun s => (scheduledRun_onePatient hu hσ he s ε).1,
    lintegral_congr fun s => (scheduledRun_onePatient hu hσ he s ε).2⟩

/-- **A deterministic schedule has the privacy values of ordinary DP-SGD.** For a fixed schedule `s` with `j = participations s` participations, the greatest
value over both directions is the curve of ordinary DP-SGD with `j` steps at the rate `u`. One patient attains it. -/
theorem isGreatest_patientValues_deterministic [Nontrivial E] {T : ℕ} (s : Fin T → Bool) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest (removeValues E (Measure.dirac s) u σ ε ∪ addValues E (Measure.dirac s) u σ ε) (sgdCurve u σ (participations s) ε) := by
  have h1 := (isLUB_patientValues (E := E) (Measure.dirac s) hu hσ hε).1
  rw [lintegral_dirac] at h1
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨Or.inl ⟨1, fun _ _ _ => e, fun _ _ => measurable_const, 0, fun _ _ _ => he.le, ?_⟩, h1⟩
  rw [hospitalRun, hospitalRun, Measure.dirac_bind .of_discrete, Measure.dirac_bind .of_discrete]
  exact (scheduledRun_onePatient hu hσ he s ε).1.symm

/-- The same statement for the add direction. -/
theorem isGreatest_addValues_deterministic [Nontrivial E] {T : ℕ} (s : Fin T → Bool) {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0}
    (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest (addValues E (Measure.dirac s) u σ ε) (sgdAddCurve u σ (participations s) ε) := by
  have h1 := (isLUB_addValues (E := E) (Measure.dirac s) hu hσ hε).1
  rw [lintegral_dirac] at h1
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨⟨1, fun _ _ _ => e, fun _ _ => measurable_const, 0, fun _ _ _ => he.le, ?_⟩, h1⟩
  rw [hospitalRun, hospitalRun, Measure.dirac_bind .of_discrete, Measure.dirac_bind .of_discrete]
  exact (scheduledRun_onePatient hu hσ he s ε).2.symm

end Sup

/-! ### No attainment for a hidden schedule -/

section Strict

/-- A mixture with a common branch: if the common branch has positive weight and all laws are absolutely continuous with respect to it,
then the average of the conditional bounds is not reached for `ε > 0`. -/
private lemma hockeyStick_bind_lt {C Ω : Type*} [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C] [MeasurableSpace Ω]
    (π : Measure C) [IsProbabilityMeasure π] (K L : C → Measure Ω) [∀ c, IsProbabilityMeasure (K c)]
    [∀ c, IsProbabilityMeasure (L c)] {c₀ : C} (hc : π {c₀} ≠ 0) (h0 : K c₀ = L c₀) (hac : ∀ c, K c ≪ K c₀) {H : C → ℝ≥0∞} {ε : ℝ}
    (hε : 0 < ε) (hH : ∀ c, hockeyStick ε (K c) (L c) ≤ H c) (hpos : 0 < ∫⁻ c, H c ∂π) :
    hockeyStick ε (π.bind K) (π.bind L) < ∫⁻ c, H c ∂π := by
  have hbp : ∀ (M : C → Measure Ω) [∀ s, IsProbabilityMeasure (M s)], IsProbabilityMeasure (π.bind M) := fun M _ => by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp
  have := hbp K
  have := hbp L
  obtain ⟨S, hS, hle, heq⟩ := exists_hockeyStick_eq ε (π.bind K) (π.bind L)
  rw [heq]
  have hKS : π.bind K S = ∫⁻ c, K c S ∂π := Measure.bind_apply hS Measurable.of_discrete.aemeasurable
  rcases eq_or_ne (K c₀ S) 0 with hz | hz
  · -- the event is a null set for each branch
    have : π.bind K S = 0 := by rw [hKS]; simp [fun c => hac c hz]
    rwa [this, zero_tsub]
  · refine ENNReal.sub_lt_of_lt_add hle ?_
    rw [hKS, Measure.bind_apply hS Measurable.of_discrete.aemeasurable, ← lintegral_const_mul _ .of_discrete,
      ← lintegral_add_left .of_discrete]
    have hpt : ∀ c, K c S ≤ H c + ENNReal.ofReal (Real.exp ε) * L c S := fun c => by
      rw [add_comm]
      exact (apply_le_hockeyStick ε (K c) (L c) hS).trans (by gcongr; exact hH c)
    refine lintegral_strict_mono_of_ae_le_of_frequently_ae_lt Measurable.of_discrete.aemeasurable ?_ (ae_of_all _ hpt) ?_
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono fun c => prob_le_one
        _ = 1 := by simp
    · rw [frequently_ae_iff]
      refine fun h => hc (measure_mono_null (fun c hc' => ?_) h)
      rw [mem_singleton_iff.1 hc', mem_ofPred_eq, ← h0]
      refine (lt_of_lt_of_le ?_ (le_add_self : ENNReal.ofReal (Real.exp ε) * K c₀ S ≤ _)).ne
      have h1 : 1 < ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos ε)).2 (Real.one_lt_exp_iff.2 hε)
      calc K c₀ S = 1 * K c₀ S := (one_mul _).symm
        _ < _ := ENNReal.mul_lt_mul_left hz (measure_ne_top _ _) h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A shifted Gaussian law is absolutely continuous with respect to the centred law. -/
private lemma isoGaussian_shift_ac {σ : ℝ≥0} (hσ : σ ≠ 0) (v : E) : (isoGaussian E σ).map (fun x => v + x) ≪ isoGaussian E σ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have h := (isoGaussian_isGDPNoise (E := E) (σ := σ) (by positivity)).shift v hS
  rw [h0] at h
  have h1 : ∀ t : ℝ, (isoGaussian E σ).map (fun x => v + x) S ≤ ENNReal.ofReal (Phi (t + ‖v‖ / σ)) := fun t => by
    rw [ofReal_Phi]
    simp_rw [add_comm v]
    exact h.trans ((Curve.gdp_le_shift _ _).trans (Curve.shift_apply_le (zero_le (a := Curve.stdNormalCDF t))))
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (Phi (t + ‖v‖ / σ))) atBot (𝓝 0) := by
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right atBot (‖v‖ / σ) tendsto_id))
    simpa [Function.comp_def] using h3
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h2 h1)

private lemma sampledStep_ac {U : Type*} [Fintype U] (u : ℝ≥0∞) {σ : ℝ≥0} (hσ : σ ≠ 0) (D : Finset U) (g : U → E) :
    sampledStep u σ D g ≪ isoGaussian E σ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [sampledStep, Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
  simp [fun v => isoGaussian_shift_ac hσ v h0]

private lemma adaptiveRun_ac {Y : Type*} [MeasurableSpace Y] (κ κ' : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)]
    [∀ t, IsMarkovKernel (κ' t)] (hk : ∀ t y, κ t y ≪ κ' t y) (n : ℕ) : adaptiveRun κ n ≪ adaptiveRun κ' n := by
  induction n with
  | zero => rw [adaptiveRun, adaptiveRun]
  | succ n ih =>
    rw [adaptiveRun, adaptiveRun]
    exact (ih.compProd (ae_of_all _ (hk n))).map measurable_snoc

private lemma scheduledRun_ac {U : Type*} [Fintype U] {T : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (g : ∀ t : ℕ, (Fin t → E) → U → E) (hg : ∀ t i, Measurable fun y => g t y i) (D D' : Finset U) (s : Fin T → Bool) :
    scheduledRun u σ g hg D s ≪ scheduledRun u σ g hg D' (fun _ : Fin T => false) := by
  have := isMarkovKernel_scheduledKernel hu σ g hg D s
  have := isMarkovKernel_scheduledKernel hu σ g hg D' (fun _ : Fin T => false)
  refine adaptiveRun_ac _ _ (fun t y => ?_) T
  have h1 : ¬activeAt (fun _ : Fin T => false) t = true := by simp [activeAt]
  rw [scheduledKernel, scheduledKernel, ite_eq_right h1, Kernel.const_apply]
  split_ifs
  · exact sampledStep_ac u hσ D (g t y)
  · rw [Kernel.const_apply]

/-- With at least one step and `u > 0` the curve of ordinary DP-SGD is positive at each `ε ≥ 0`. -/
theorem sgdCurve_pos {u : ℝ≥0∞} (hu : u ≤ 1) (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < sgdCurve u σ n ε := by
  have := SGD.isProbabilityMeasure_pairP hu 1 σ
  have h1 : flatPatientDelta u σ ε ≤ sgdCurve u σ n ε := by
    have h := hockeyStick_map_le ε (Measure.pi fun _ : Fin n => pairP u 1 σ) (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2))
      (measurable_pi_apply (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n))
    have e : ∀ (M : Measure ℝ) [IsProbabilityMeasure M], (Measure.pi fun _ : Fin n => M).map
        (fun x => x ⟨0, Nat.pos_of_ne_zero hn⟩) = M := fun M _ => (measurePreserving_eval (fun _ : Fin n => M) _).map_eq
    rwa [e, e] at h
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) h1
  -- a zero price at one level contradicts the strict comparison of the rates `u / 2` and `u`
  have h2 := flatPatientDelta_eq hu0 hu hσ (ε := ε) hε
  have h3 := flatPatientDelta_eq hu0 hu hσ (ε := ε + 1) (by linarith)
  have h4 := flatPatientDelta_mul_lt (h := 2⁻¹) (by simp) (ENNReal.inv_lt_one.2 (by norm_num)) hu0 hu hσ (ε := ε + 1) (by linarith)
  have h5 : flatPatientDelta u σ (ε + 1) ≤ flatPatientDelta u σ ε := by
    refine iSup₂_mono fun S _ => tsub_le_tsub_left ?_ _
    gcongr
    linarith
  rw [h0, nonpos_iff_eq_zero] at h5
  rw [h5, mul_zero] at h4
  exact not_lt_zero h4

/-- **No attainment for a hidden random schedule.** Assume that the hospital has no participation at all with a probability that is not
`0` and not `1`, that `u > 0` and that `ε > 0`. Then each hospital size, each adaptive gradient rule, each target and each direction gives
a value strictly below the least upper bound. -/
theorem lt_of_mem_patientValues {T : ℕ} (π : Measure (Fin T → Bool)) [IsProbabilityMeasure π] (h0 : π {fun _ => false} ≠ 0)
    (h1 : π {fun _ => false} ≠ 1) {u : ℝ≥0∞} (hu : u ≤ 1) (hu0 : u ≠ 0) {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) {x : ℝ≥0∞}
    (hx : x ∈ removeValues E π u σ ε ∪ addValues E π u σ ε) : x < ∫⁻ s, sgdCurve u σ (participations s) ε ∂π := by
  -- the average curve is positive
  have hpos : 0 < ∫⁻ s, sgdCurve u σ (participations s) ε ∂π := by
    refine pos_iff_ne_zero.2 fun h => h1 ?_
    rw [lintegral_eq_zero_iff .of_discrete] at h
    refine (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).1 ?_
    filter_upwards [h] with s hs
    by_contra hne
    refine (sgdCurve_pos hu hu0 hσ (n := participations s) (fun hn => hne ?_) hε.le).ne' hs
    rw [participations, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    exact funext fun t => by simpa using hn (Finset.mem_univ t)
  have hempty : ∀ {K : ℕ} (g : ∀ t : ℕ, (Fin t → E) → Fin K → E) (hg : ∀ t i, Measurable fun y => g t y i) (D D' : Finset (Fin K)),
      scheduledRun (T := T) u σ g hg D (fun _ => false) = scheduledRun u σ g hg D' (fun _ => false) := fun g hg D D' =>
    adaptiveRun_congr T fun t _ => by simp [scheduledKernel, activeAt]
  have hp := fun {K : ℕ} (g : ∀ t : ℕ, (Fin t → E) → Fin K → E) (hg : ∀ t i, Measurable fun y => g t y i) (D : Finset (Fin K)) =>
    isProbabilityMeasure_scheduledRun (T := T) hu σ g hg D
  rcases hx with ⟨K, g, hg, i₀, hC, rfl⟩ | ⟨K, g, hg, i₀, hC, rfl⟩
  · have := hp g hg Finset.univ
    have := hp g hg (Finset.univ.erase i₀)
    refine hockeyStick_bind_lt π _ _ h0 (hempty g hg _ _) (scheduledRun_ac hu hσ g hg _ _) hε (fun s => ?_) hpos
    have h := (hospitalRun_remove_le (Measure.dirac s) hu hσ g hg Finset.univ (Finset.mem_univ i₀) (fun t y => hC t y i₀) ε).2
    rwa [hospitalRun, hospitalRun, Measure.dirac_bind .of_discrete, Measure.dirac_bind .of_discrete, lintegral_dirac] at h
  · have := hp g hg Finset.univ
    have := hp g hg (Finset.univ.erase i₀)
    refine hockeyStick_bind_lt π _ _ h0 (hempty g hg _ _) (scheduledRun_ac hu hσ g hg _ _) hε (fun s => ?_) hpos
    have h := (hospitalRun_add_le (Measure.dirac s) hu hσ g hg Finset.univ (Finset.mem_univ i₀) (fun t y => hC t y i₀) ε).2
    rw [hospitalRun, hospitalRun, Measure.dirac_bind .of_discrete, Measure.dirac_bind .of_discrete, lintegral_dirac] at h
    exact h.trans (sgdAddCurve_le hu hσ _ hε.le)

/-- **Fresh coins with `0 < h < 1`: the binomial average is a least upper bound that is not attained**, for `T ≥ 1`, `u > 0` and
`ε > 0`. -/
theorem lt_of_mem_patientValues_fresh {T : ℕ} (hT : T ≠ 0) {h u : ℝ≥0∞} (hh0 : h ≠ 0) (hh : h < 1) (hu : u ≤ 1) (hu0 : u ≠ 0)
    {σ : ℝ≥0} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) {x : ℝ≥0∞}
    (hx : x ∈ removeValues E (bernoulliMask (Fin T) h) u σ ε ∪ addValues E (bernoulliMask (Fin T) h) u σ ε) :
    x < ∑ n ∈ Finset.range (T + 1), (T.choose n : ℝ≥0∞) * h ^ n * (1 - h) ^ (T - n) * sgdCurve u σ n ε := by
  have : Fact (h ≤ 1) := ⟨hh.le⟩
  have e : bernoulliMask (Fin T) h {fun _ => false} = (1 - h) ^ T := by
    rw [bernoulliMask_singleton hh.le]; simp [participations]
  rw [← lintegral_bernoulliMask_participations hh.le T fun n => sgdCurve u σ n ε]
  refine lt_of_mem_patientValues _ ?_ ?_ hu hu0 hσ hε hx
  · rw [e]; exact pow_ne_zero _ (tsub_pos_of_lt hh).ne'
  · rw [e]; exact (pow_lt_one₀ zero_le (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hh0) hT).ne

end Strict

/-! ### A schedule that depends on the noise -/

/-- **Independence from the data alone is not sufficient.** One step, one patient, `u = σ = 1`, `ε = 0`. The noise is `Z` with the law
`N(0, 1)`, and the hospital takes part if and only if `0 ≤ Z`. This rule does not use the data, and the probability of a participation is
`1/2`. The output is `Z + 1` or `Z` with the patient, and `Z` without the patient. The divergence is strictly larger than the value
`d₁(0) / 2` of an independent schedule with the same probability. -/
theorem noise_dependent_schedule_breaks :
    gaussianReal 0 1 (Ici 0) = 2⁻¹ ∧
      2⁻¹ * sgdCurve 1 1 1 0 < hockeyStick 0 ((gaussianReal 0 1).map fun z => z + if 0 ≤ z then 1 else 0) (gaussianReal 0 1) := by
  have hN : ∀ t : ℝ, gaussianReal 0 1 (Ici (-t)) = ENNReal.ofReal (Phi t) := fun t => by
    have h := gaussianReal_Ici_eq_stdNormalCDF (σ := 1) one_ne_zero 0 t
    rw [one_pow, NNReal.coe_one, one_mul, zero_div, add_zero] at h
    rw [h, ofReal_Phi]
  have h0 : Phi 0 = 1 / 2 := by have := Phi_neg 0; rw [neg_zero] at this; linarith
  have h1 : gaussianReal 0 1 (Ici 0) = 2⁻¹ := by
    have := hN 0
    rw [neg_zero, h0] at this
    rw [this, one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  refine ⟨h1, ?_⟩
  have hm : Measurable fun z : ℝ => z + if 0 ≤ z then (1 : ℝ) else 0 :=
    measurable_id.add (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hge := le_iSup₂ (f := fun (S : Set ℝ) (_ : MeasurableSet S) => (gaussianReal 0 1).map
    (fun z : ℝ => z + if 0 ≤ z then (1 : ℝ) else 0) S - ENNReal.ofReal (Real.exp 0) * gaussianReal 0 1 S) (Ici 1) measurableSet_Ici
  refine lt_of_lt_of_le ?_ hge
  have hpre : (fun z : ℝ => z + if 0 ≤ z then (1 : ℝ) else 0) ⁻¹' Ici 1 = Ici 0 := by
    ext z
    simp only [mem_preimage, mem_Ici]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by linarith⟩
    · exact ⟨fun h' => absurd (by linarith) h, fun h' => absurd h' h⟩
  have h2 := hN (-1)
  rw [neg_neg] at h2
  rw [Measure.map_apply hm measurableSet_Ici, hpre, h1, h2, Real.exp_zero, ENNReal.ofReal_one, one_mul, sgdCurve_one_step 1 le_rfl,
    flatPatientDelta_zero le_rfl one_ne_zero, one_mul, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_sub _ (Phi_pos _).le]
  have h3 : Phi (1 / 2) < Phi 1 := Phi_strictMono (by norm_num)
  have h4 : Phi 1 < 1 := by have := Phi_pos (-1); rw [Phi_neg] at this; linarith
  have h5 := Phi_neg 1
  have h6 : Phi 0 < Phi 1 := Phi_strictMono one_pos
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  norm_num
  norm_num at h3
  linarith

end DPLean
