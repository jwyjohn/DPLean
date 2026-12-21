import DPLean.Core.Noise
import DPLean.Core.Composition

/-!
# Adaptive noisy steps

A training step with noise is a kernel on the state (the model). From the state `ω`
the step computes a query `q ω a` on the data `a`, adds noise and updates the state.
The query can depend on the state, so a list of such steps is an adaptive mechanism.

* `noisyStep`: the kernel of one step.
* `noisyStep_indist`: if the query changes by at most `Δ` at the state `ω`, the two
  next-state distributions are close with the curve of the noise at `Δ`.

With `runStages` and a composition law this gives a guarantee for a whole training run
(`DPLean.Paper.prop2_dpsgd`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DPLean

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [MeasurableAdd E] {D : Type*}

/-- One adaptive noisy step. From the state `ω`: compute the query `q ω a` on the data
`a`, add the noise `z` (drawn from `ν`), and go to the state `upd (ω, q ω a + z)`.

This reading needs a measurable transition `(ω, z) ↦ upd (ω, q ω a + z)` and a
probability measure `ν`. The theorems below take these as hypotheses. (For a map that
is not measurable, `Kernel.map` gives the zero kernel.) -/
noncomputable def noisyStep (ν : Measure E) (q : Ω → D → E) (upd : Ω × E → Ω) (a : D) :
    Kernel Ω Ω :=
  (Kernel.id ×ₖ Kernel.const Ω ν).map fun p => upd (p.1, q p.1 a + p.2)

omit [MeasurableAdd E] in
/-- The step at the state `ω` is the image of the noise under
`z ↦ upd (ω, q ω a + z)`. -/
theorem noisyStep_apply (ν : Measure E) [SFinite ν] (q : Ω → D → E) (upd : Ω × E → Ω) (a : D)
    (hm : Measurable fun p : Ω × E => upd (p.1, q p.1 a + p.2)) (ω : Ω) :
    noisyStep ν q upd a ω = ν.map fun z => upd (ω, q ω a + z) := by
  rw [noisyStep, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

omit [MeasurableAdd E] in
/-- The step is a Markov kernel. -/
theorem noisyStep_isMarkovKernel (ν : Measure E) [IsProbabilityMeasure ν] (q : Ω → D → E)
    (upd : Ω × E → Ω) (a : D)
    (hm : Measurable fun p : Ω × E => upd (p.1, q p.1 a + p.2)) :
    IsMarkovKernel (noisyStep ν q upd a) := by
  unfold noisyStep
  exact Kernel.IsMarkovKernel.map _ hm

/-- **One adaptive noisy step.** If the query changes by at most `Δ` at the state `ω`,
the next-state distributions for the two data sets are `N.curve Δ`-close. The update
of the state is post-processing. -/
theorem noisyStep_indist (N : ShiftNoise E) [SFinite N.ν] (q : Ω → D → E) (upd : Ω × E → Ω)
    {a b : D} (hma : Measurable fun p : Ω × E => upd (p.1, q p.1 a + p.2))
    (hmb : Measurable fun p : Ω × E => upd (p.1, q p.1 b + p.2)) {ω : Ω} {Δ : ℝ}
    (h : ‖q ω a - q ω b‖ ≤ Δ) :
    Indist (N.curve Δ) (noisyStep N.ν q upd a ω) (noisyStep N.ν q upd b ω) := by
  rw [noisyStep_apply _ _ _ _ hma, noisyStep_apply _ _ _ _ hmb]
  -- the update at `ω` is post-processing of the noise
  set g : E → Ω := fun y => upd (ω, q ω a + y) with hg_def
  have hg : Measurable g := hma.comp measurable_prodMk_left
  set v := q ω b - q ω a
  have hcomp : (fun z => upd (ω, q ω b + z)) = g ∘ (fun z => z + v) := by
    funext z
    simp only [hg_def, Function.comp, v]
    congr 2
    abel
  rw [hcomp, ← Measure.map_map hg (measurable_add_const v)]
  exact (N.shift_indist v Δ (by rwa [norm_sub_rev])).map hg

end DPLean
