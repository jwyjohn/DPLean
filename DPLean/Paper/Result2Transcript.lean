import DPLean.Paper.Result2Tight

/-!
# Result 2, adaptive DP-SGD: one run reaches the bound for every group and grouping

`DPLean.Paper.dpsgd_gdp_lower` shows that the bound of `prop2_dpsgd` is reached, but its
instance uses an update rule that depends on the chosen group `u`. This file uses one
instance that does not depend on any grouping: DP-SGD that keeps the full transcript.
Records are real numbers, the gradient of a record is the record itself, the state is
`ω : Fin T → ℝ`, and step `t` writes its noisy query into the coordinate `t`
(`upd t (ω, y) = Function.update ω t y`). The first state is `0`. This is the usual
analysis model, where all iterates are released.

* `map_bind_of_intertwine`: a map that intertwines two kernels carries one bind to the
  other.
* `runStages_coord_map_dirac`: the weighted sum `Σ_t c t * ω t` of a coordinate pipeline
  is the affine pipeline of `Result2Tight.lean`.
* `dpsgd_transcript_map`: the weighted sum of the transcript is the matched-filter run of
  `Result2Tight.lean`.
* `dpsgd_transcript_gdp_lower`: each GDP parameter `μ` of the transcript run satisfies
  `sqrt (Σ_t W_u(t)²) / σ ≤ μ`, for each group `u` with `Σ_t W_u(t)² > 0`.
* `dpsgd_transcript_gdp_iff`: the transcript run is `μ`-GDP for a grouping if and only if
  `B / σ ≤ μ`, where `B` is the largest value of `sqrt (Σ_t W_u(t)²)`.
* `dpsgd_transcript_multi_iff`: the same for all groupings of a `MultiGrouping` at once,
  on one run. So `prop2_dpsgd_multi` cannot be improved for any grouping.
* `gaussianCoordStages_gdp_iff`: the bound of `runStages_indist_gdp` is reached. Stage `s`
  writes an independent `N(m s * b, 1)` value into coordinate `s` (`b` is the secret bit).
  The two final laws are `μ`-GDP close if and only if `sqrt (Σ_s (m s)²) ≤ μ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean.Paper

/-- **Intertwining.** If `(κ ω).map g = κ' (f ω)` for each state `ω`, then the image
of `P.bind κ` under `g` is `(P.map f).bind κ'`. -/
theorem map_bind_of_intertwine {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (κ : Kernel Ω Ω) (κ' : Kernel Ω' Ω') {f g : Ω → Ω'}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ ω, (κ ω).map g = κ' (f ω)) :
    (P.bind κ).map g = (P.map f).bind κ' := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ hg, Measure.lintegral_bind κ.aemeasurable
      (by exact (hφ.comp hg).aemeasurable : AEMeasurable (fun a => φ (g a)) _),
    Measure.lintegral_bind κ'.aemeasurable hφ.aemeasurable,
    lintegral_map (hφ.lintegral_kernel) hf]
  refine lintegral_congr fun ω => ?_
  rw [← h, lintegral_map hφ hg]

/-- The weighted sum of the coordinates that are not in `l`. -/
private noncomputable def tailSum {T : ℕ} (c : Fin T → ℝ) (l : List (Fin T))
    (ω : Fin T → ℝ) : ℝ :=
  ∑ s, (if s ∈ l then 0 else c s) * ω s

private theorem measurable_tailSum {T : ℕ} (c : Fin T → ℝ) (l : List (Fin T)) :
    Measurable (tailSum c l) := by
  unfold tailSum
  fun_prop

private theorem tailSum_update {T : ℕ} (c : Fin T → ℝ) {l : List (Fin T)} {t : Fin T}
    (ht : t ∉ l)    (ω : Fin T → ℝ) (y : ℝ) :
    tailSum c l (Function.update ω t y) = tailSum c (t :: l) ω + c t * y := by
  unfold tailSum
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (g := fun s => if s = t then c t * y else 0) fun s _ => ?_]
  · simp
  · by_cases hs : s = t
    · subst hs; simp [ht]
    · simp [hs]

/-- One coordinate step, seen through the weighted sum: it is one affine step on `ℝ`. -/
private theorem noisyStep_coord_map {T : ℕ} {D : Type*} (s : ℝ) (k : D → ℝ)
    (c : Fin T → ℝ) {l : List (Fin T)} {t : Fin T} (ht : t ∉ l) (d : D) (ω : Fin T → ℝ) :
    (noisyStep (isoGaussian ℝ s) (fun _ => k)
        (fun p : (Fin T → ℝ) × ℝ => Function.update p.1 t p.2) d ω).map (tailSum c l) =
      noisyStep (isoGaussian ℝ s) (fun _ => k)
        (fun p : ℝ × ℝ => p.1 + c t * p.2) d (tailSum c (t :: l) ω) := by
  rw [noisyStep_apply _ _ _ _ ((measurable_update' (a := t)).comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd))),
    noisyStep_apply _ _ _ _
      (measurable_fst.add (measurable_const.mul (measurable_const.add measurable_snd))),
    Measure.map_map (measurable_tailSum c l) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, tailSum_update c ht]

private theorem runStages_coord_map {T : ℕ} {D : Type*} (s : ℝ) (k : Fin T → D → ℝ)
    (c : Fin T → ℝ)    (d : D) (l : List (Fin T)) (hl : l.Nodup) (P : Measure (Fin T → ℝ)) :
    (runStages P (l.map fun t => noisyStep (isoGaussian ℝ s) (fun _ => k t)
        (fun p : (Fin T → ℝ) × ℝ => Function.update p.1 t p.2) d)).map (tailSum c []) =
      runStages (P.map (tailSum c l)) (l.map fun t => noisyStep (isoGaussian ℝ s)
        (fun _ => k t) (fun p : ℝ × ℝ => p.1 + c t * p.2) d) := by
  induction l generalizing P with
  | nil => simp
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.map_cons, runStages_cons, runStages_cons, ih hl.2,
      map_bind_of_intertwine _ _ _ (measurable_tailSum c _) (measurable_tailSum c _)
        (noisyStep_coord_map s (k t) c hl.1 d)]

/-- **Coordinate pipelines.** Step `t` writes `k t d + z` (with `z ~ N(0, s²)`) into the
coordinate `t`; the first state is `0`. The law of `Σ_t c t * ω t` at the end is the law of
the final state of the affine pipeline on `ℝ` with the steps `x ↦ x + c t * (k t d + z)`. -/
theorem runStages_coord_map_dirac {T : ℕ} {D : Type*} (s : ℝ) (k : Fin T → D → ℝ)
    (c : Fin T → ℝ) (d : D) :
    (runStages (Measure.dirac 0) ((List.finRange T).map fun t =>
        noisyStep (isoGaussian ℝ s) (fun _ => k t)
          (fun p : (Fin T → ℝ) × ℝ => Function.update p.1 t p.2) d)).map
        (fun ω => ∑ t, c t * ω t) =
      runStages (Measure.dirac 0) ((List.finRange T).map fun t => noisyStep (isoGaussian ℝ s)
        (fun _ => k t) (fun p : ℝ × ℝ => p.1 + c t * p.2) d) := by
  have h := runStages_coord_map s k c d (List.finRange T) (List.nodup_finRange T)
    (Measure.dirac 0)
  rw [Measure.map_dirac' (measurable_tailSum c _)] at h
  have e1 : tailSum c [] = fun ω => ∑ t, c t * ω t := by
    funext ω; simp [tailSum]
  have e2 : tailSum c (List.finRange T) 0 = 0 := by simp [tailSum]
  rw [e1, e2] at h
  exact h

variable {ι : Type*} [Fintype ι]

/-- **The transcript, seen through a weighted sum.** The law of `Σ_t c t * ω t` under the
transcript run of DP-SGD is the law of the final state of the matched-filter run
(update `ω + c t * y`) of `Result2Tight.lean`, for each data set `D`. -/
theorem dpsgd_transcript_map (T : ℕ) (w : Fin T → ι → ℝ) (C σ : ℝ) (c : Fin T → ℝ)
    (D : ι → ℝ) :
    (dpsgd (α := fun _ : ι => ℝ) (Ω := Fin T → ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => Function.update p.1 t p.2) (Measure.dirac 0) D).map
        (fun ω => ∑ t, c t * ω t) =
      dpsgd (α := fun _ : ι => ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => p.1 + c t * p.2) (Measure.dirac 0) D := by
  exact runStages_coord_map_dirac (σ * C)
    (fun t D => sgdQuery (α := fun _ : ι => ℝ) (w t) C (fun (_ : ℝ) _ x => x) (0 : ℝ) D) c D

variable {U : Type*}

/-- **The bound of `prop2_dpsgd` is reached by the transcript run, for each group.** The
transcript run (real records, gradient = record, update `Function.update ω t y`, first
state `0`) does not depend on the grouping. If it is `μ`-GDP for the grouping `G`, then
`sqrt (Σ_t W_u(t)²) / σ ≤ μ` for each group `u` with `Σ_t W_u(t)² > 0`. The proof
post-processes with `ω ↦ Σ_t W_u(t) * ω t` and uses `dpsgd_gdp_lower`. -/
theorem dpsgd_transcript_gdp_lower (G : Grouping ι U) (T : ℕ) (w : Fin T → ι → ℝ)
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (u : U) (hpos : 0 < ∑ t, (G.weight (w t) u) ^ 2)
    {μ : ℝ}
    (h : DP (G.Adj (RecRel.zeroOut fun _ => (0 : ℝ))) (Curve.gdp μ)
      (dpsgd (α := fun _ : ι => ℝ) (Ω := Fin T → ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => Function.update p.1 t p.2) (Measure.dirac 0))) :
    Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) / σ ≤ μ := by
  have h' := h.postprocess
    (f := fun ω : Fin T → ℝ => ∑ t, G.weight (w t) u * ω t) (by fun_prop)
  have e := funext fun D => dpsgd_transcript_map T w C σ (fun t => G.weight (w t) u) D
  rw [e] at h'
  exact dpsgd_gdp_lower G T w hC hσ u hpos h'

/-- The measurability hypothesis of `prop2_dpsgd` for the transcript run. -/
theorem measurable_transcript_update (T : ℕ) (w : Fin T → ι → ℝ) (C : ℝ) (t : Fin T)
    (D : ι → ℝ) : Measurable fun p : (Fin T → ℝ) × ℝ =>
      Function.update p.1 t
        (sgdQuery (α := fun _ : ι => ℝ) (w t) C (fun _ _ x => x) p.1 D + p.2) :=
  (measurable_update' (a := t)).comp
    (measurable_fst.prodMk (measurable_const.add measurable_snd))

/-- **The exact GDP parameter of the transcript run.** Let the weights be nonnegative and
let `B > 0` be the largest value of `sqrt (Σ_t W_u(t)²)` over the groups `u` of `G` (it
bounds all groups and one group reaches it). Then the transcript run is `μ`-GDP for `G`
if and only if `B / σ ≤ μ`. The direction `←` is `prop2_dpsgd`. -/
theorem dpsgd_transcript_gdp_iff (G : Grouping ι U) (T : ℕ) (w : Fin T → ι → ℝ)
    (hw : ∀ t i, 0 ≤ w t i) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) ≤ B)
    (hex : ∃ u, Real.sqrt (∑ t, (G.weight (w t) u) ^ 2) = B) {μ : ℝ} :
    DP (G.Adj (RecRel.zeroOut fun _ => (0 : ℝ))) (Curve.gdp μ)
      (dpsgd (α := fun _ : ι => ℝ) (Ω := Fin T → ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => Function.update p.1 t p.2) (Measure.dirac 0)) ↔
    B / σ ≤ μ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := hex
    have hpos : 0 < ∑ t, (G.weight (w t) u) ^ 2 := Real.sqrt_pos.mp (hu ▸ hB0)
    rw [← hu]
    exact dpsgd_transcript_gdp_lower G T w hC hσ u hpos h
  · intro h
    exact (prop2_dpsgd (α := fun _ : ι => ℝ) G (fun _ => 0) T w hw hC hσ (fun _ _ _ x => x)
      (fun _ _ _ => rfl) _ (measurable_transcript_update T w C) hB (Measure.dirac 0)).mono
      (Curve.gdp_mono h)

/-- **One run, all groupings.** Let `B j > 0` be the largest value of
`sqrt (Σ_t W_u(t)²)` over the groups `u` of grouping `j`. Then the one transcript run is
`(μ j)`-GDP for each grouping `j` if and only if `B j / σ ≤ μ j` for each `j`. So the
parameters `B j / σ` of `prop2_dpsgd_multi` are reached at the same time, on one fixed
instance. -/
theorem dpsgd_transcript_multi_iff {J : Type*} (𝒢 : MultiGrouping ι J) (T : ℕ)
    (w : Fin T → ι → ℝ) (hw : ∀ t i, 0 ≤ w t i) {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (B : J → ℝ) (hB0 : ∀ j, 0 < B j)
    (hB : ∀ j u, Real.sqrt (∑ t, ((𝒢.grouping j).weight (w t) u) ^ 2) ≤ B j)
    (hex : ∀ j, ∃ u, Real.sqrt (∑ t, ((𝒢.grouping j).weight (w t) u) ^ 2) = B j)
    (μ : J → ℝ) :
    (∀ j, DP ((𝒢.grouping j).Adj (RecRel.zeroOut fun _ => (0 : ℝ))) (Curve.gdp (μ j))
      (dpsgd (α := fun _ : ι => ℝ) (Ω := Fin T → ℝ) (E := ℝ) T w C σ (fun _ _ _ x => x)
        (fun t p => Function.update p.1 t p.2) (Measure.dirac 0))) ↔
    ∀ j, B j / σ ≤ μ j :=
  forall_congr' fun j =>
    dpsgd_transcript_gdp_iff (𝒢.grouping j) T w hw hC hσ (hB0 j) (hB j) (hex j)

/-- A list of Gaussian stages on `Fin n → ℝ`. Stage `s` writes `m s * b + z` with
`z ~ N(0, 1)` into the coordinate `s`. The number `b` is the secret (`0` or `1`). -/
noncomputable def gaussianCoordStages {n : ℕ} (m : Fin n → ℝ) (b : ℝ) :
    List (Kernel (Fin n → ℝ) (Fin n → ℝ)) :=
  (List.finRange n).map fun s => noisyStep (isoGaussian ℝ 1) (fun _ b => m s * b)
    (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s p.2) b

/-- **The bound of `runStages_indist_gdp` is reached.** For each list of numbers
`m 0, …, m (n-1)` with `Σ_s (m s)² > 0`, the final laws of the Gaussian stages for `b = 0`
and `b = 1` (first state `0`) are `μ`-GDP close if and only if `sqrt (Σ_s (m s)²) ≤ μ`.
The direction `←` is `runStages_indist_gdp` (stage `s` is `|m s|`-GDP). -/
theorem gaussianCoordStages_gdp_iff {n : ℕ} (m : Fin n → ℝ) (hpos : 0 < ∑ s, m s ^ 2)
    {μ : ℝ} :
    Indist (Curve.gdp μ) (runStages (Measure.dirac 0) (gaussianCoordStages m 0))
      (runStages (Measure.dirac 0) (gaussianCoordStages m 1)) ↔
    Real.sqrt (∑ s, m s ^ 2) ≤ μ := by
  have hmeas : ∀ (s : Fin n) (b : ℝ), Measurable fun p : (Fin n → ℝ) × ℝ =>
      Function.update p.1 s (m s * b + p.2) :=
    fun s b => (measurable_update' (a := s)).comp
      (measurable_fst.prodMk (measurable_const.add measurable_snd))
  constructor
  · intro h
    have h' := h.map (f := fun ω : Fin n → ℝ => ∑ s, m s * ω s) (by fun_prop)
    unfold gaussianCoordStages at h'
    rw [runStages_coord_map_dirac 1 (fun s b => m s * b) m 0,
      runStages_coord_map_dirac 1 (fun s b => m s * b) m 1, ← gaussianReal_zero_var,
      runStages_affine n 1 m (fun _ => 0) _ 0 (fun _ _ => mul_zero _) 0 0,
      runStages_affine n 1 m m _ 1 (fun _ _ => mul_one _) 0 0] at h'
    have hv : ((1 : ℝ) ^ 2 * ∑ s, m s ^ 2).toNNReal ≠ 0 := by simpa using hpos
    have h2 := gaussianReal_gdp_lower hv (by simpa using h')
    rw [Real.coe_toNNReal _ (by positivity), one_pow, one_mul, sub_zero] at h2
    have hS : 0 < Real.sqrt (∑ s, m s ^ 2) := Real.sqrt_pos.mpr hpos
    have e : ∑ t, m t * m t = Real.sqrt (∑ s, m s ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hpos.le]; simp only [sq]
    rw [e, abs_of_nonneg (by positivity), sq, mul_div_assoc, div_self hS.ne', mul_one] at h2
    exact h2
  · intro h
    let N := ShiftNoise.ofGDP (isoGaussian ℝ 1) 1 one_pos (isoGaussian_isGDPNoise one_pos)
    have : SFinite N.ν := (inferInstance : SFinite (isoGaussian ℝ 1))
    let mk : Fin n → Stage (Fin n → ℝ) gdpFam := fun s =>
      @Stage.mk (Fin n → ℝ) _ ℝ≥0 gdpFam
        (noisyStep (isoGaussian ℝ 1) (fun _ b => m s * b)
          (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s p.2) 0)
        (noisyStep (isoGaussian ℝ 1) (fun _ b => m s * b)
          (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s p.2) 1)
        ⟨|m s|, abs_nonneg _⟩
        (noisyStep_isMarkovKernel _ _ _ _ (hmeas s 0))
        (noisyStep_isMarkovKernel _ _ _ _ (hmeas s 1))
        (fun ω => by
          have := noisyStep_indist N (fun _ b => m s * b)
            (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 s p.2) (hmeas s 0) (hmeas s 1)
            (ω := ω) (Δ := |m s|) (by simp)
          rw [ShiftNoise.ofGDP_curve, div_one] at this
          exact this)
    let stages := (List.finRange n).map mk
    have h0 : Indist (Curve.gdp ((0 : ℝ≥0) : ℝ)) (Measure.dirac (0 : Fin n → ℝ))
        (Measure.dirac 0) := by
      simpa using (Indist.refl _).mono Curve.one_le_gdp_zero
    have hr := runStages_indist_gdp stages h0
    have hκ : stages.map (·.κ) = gaussianCoordStages m 0 := by
      simp [stages, mk, gaussianCoordStages, List.map_map, Function.comp_def]
    have hη : stages.map (·.η) = gaussianCoordStages m 1 := by
      simp [stages, mk, gaussianCoordStages, List.map_map, Function.comp_def]
    have hsum : (stages.map fun s => ((s.θ : ℝ≥0) : ℝ) ^ 2).sum = ∑ s, m s ^ 2 := by
      rw [Fin.sum_univ_def]
      simp only [stages, mk, List.map_map, Function.comp_def]
      exact congrArg List.sum (List.map_congr_left fun x _ => sq_abs (m x))
    rw [hκ, hη, hsum] at hr
    refine hr.mono (Curve.gdp_mono ?_)
    simpa using h

end DPLean.Paper
