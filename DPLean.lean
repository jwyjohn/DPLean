import DPLean.Core.Curve
import DPLean.Core.Indist
import DPLean.Core.Grouping
import DPLean.Core.Sensitivity
import DPLean.Core.Hierarchy
import DPLean.Core.Noise
import DPLean.Core.GaussianMulti
import DPLean.Core.Composition
import DPLean.Core.Subsampling
import DPLean.Core.Sampling
import DPLean.Core.Capacity
import DPLean.Core.Dispatch
import DPLean.Core.Discrete
import DPLean.Core.NormalCDF
import DPLean.Core.GaussianComposition
import DPLean.Core.GaussianTight
import DPLean.Core.PureTight
import DPLean.Core.Duality
import DPLean.Core.GDPTest
import DPLean.Core.ApproxTight
import DPLean.Core.SamplingTight
import DPLean.Core.Training
import DPLean.Core.GaussianProfile
import DPLean.Paper.Result1
import DPLean.Paper.Result2
import DPLean.Paper.Result2Adaptive
import DPLean.Paper.Result2Tight
import DPLean.Paper.Result2Transcript
import DPLean.Paper.Result3
import DPLean.Paper.Result4
import DPLean.Paper.Result5
import DPLean.Paper.Result6
import DPLean.Paper.Result6Gauss
import DPLean.Paper.Result6Tight
import DPLean.Paper.Result6Sandwich
import DPLean.Paper.Result6Direction
import DPLean.Paper.Result6Steps
import DPLean.Paper.Tight
import DPLean.Paper.Tight2
import DPLean.Paper.Result5Remove
import DPLean.Paper.Result1Tight
import DPLean.Paper.Result1Cover
import DPLean.PostTraining.Coverage
import DPLean.PostTraining.Pate
import DPLean.PostTraining.Pipeline
import DPLean.PostTraining.Tradeoff
import DPLean.PostTraining.Tight
import DPLean.PostTraining.Tight2
import DPLean.PostTraining.PipelineSharp
import DPLean.PostTraining.PipelineExact
import DPLean.Examples
import DPLean.Literature.Audit
import DPLean.Literature.ClusterSampling
import DPLean.Literature.MatrixMechanism
import DPLean.Literature.LabelProfile
import DPLean.Literature.GroupSampling
import DPLean.Literature.PrivacyUnits
import DPLean.Literature.Alignment
import DPLean.Literature.ReplaceSampling
import DPLean.Literature.ElsUlsDefs
import DPLean.Literature.ElsUlsPositive
import DPLean.Literature.ElsUlsRefute
import DPLean.Literature.ElsUlsInf
import DPLean.Literature.ElsUlsSteps
import DPLean.Literature.ElsUlsInterior

/-!
# DPLean

A Lean 4 framework for proofs about differentially private LLM training.

* `DPLean.Core`: the framework (curves, groupings, sensitivity, noise, composition,
  the composition theorem of Gaussian DP, adaptive training steps, the Gaussian
  `(ε, δ)` profile, sampling, capacity and LP duality, dispatch), and the proofs that
  the main bounds are exact (`GaussianTight`, `PureTight`).
* `DPLean.Paper`: the six results of the multi-grouping DP paper.
* `DPLean.PostTraining`: post-training mechanisms (coverage, PATE, pipelines, split
  trade-off).
* `DPLean.Literature`: results of recent papers restated in the framework (auditing,
  cluster sampling, the matrix mechanism, label profiles, group sampling, privacy units,
  alignment pipelines, amplification for the replace relation), and results on
  Conjecture 1 of Charles et al. (`ElsUlsDefs`, `ElsUlsRefute`, `ElsUlsPositive`,
  `ElsUlsInf`, `ElsUlsSteps`, `ElsUlsInterior`). Most statements of the other files are
  known results or direct corollaries; `docs/文献对照.md` gives the sources.
* `DPLean.Examples`: short examples of the use of the framework.
-/
