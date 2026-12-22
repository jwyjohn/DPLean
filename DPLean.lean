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
import DPLean.OneDirection.Probit
import DPLean.OneDirection.HeatFlow
import DPLean.OneDirection.EhrhardLine
import DPLean.OneDirection.EhrhardPi
import DPLean.OneDirection.Compare
import DPLean.OneDirection.ConvexLLR
import DPLean.OneDirection.RandomShift
import DPLean.OneDirection.Conjecture12
import DPLean.OneDirection.Mixtures
import DPLean.OneDirection.ImpliedGDP
import DPLean.OneDirection.ImpliedParameter
import DPLean.OneDirection.Dominate
import DPLean.OneDirection.SampledStep
import DPLean.OneDirection.GroupStep
import DPLean.OneDirection.DPSGD
import DPLean.OneDirection.PatientSGD
import DPLean.OneDirection.ProfileSGD
import DPLean.OneDirection.SubstitutionRefute
import DPLean.OneDirection.PaperConjectures
import DPLean.OneDirection.Kahane
import DPLean.Shuffle.OneStep
import DPLean.Shuffle.Functional
import DPLean.Shuffle.StrongerClone
import DPLean.Shuffle.ParametrisedFalse
import DPLean.Shuffle.ClosedForm
import DPLean.Shuffle.KLDivergence
import DPLean.Shuffle.BlanketMoments
import DPLean.Shuffle.BlanketShuffle
import DPLean.Shuffle.MutualInformation
import DPLean.Shuffle.MutualInformationTight
import DPLean.Shuffle.CloneKL
import DPLean.Shuffle.MutualInfoDensity
import DPLean.Shuffle.SharpConstant
import DPLean.Shuffle.KLInterpolation
import DPLean.Shuffle.SignedLift
import DPLean.Shuffle.SignedLiftMoment
import DPLean.Shuffle.ShuffleKL
import DPLean.Shuffle.ShuffleKLExact
import DPLean.Shuffle.SharpBound
import DPLean.Shuffle.ChainLift
import DPLean.Shuffle.ChainLiftMoment
import DPLean.Shuffle.SharpBoundChain
import DPLean.Buffers.LogRatio
import DPLean.Buffers.Hardy
import DPLean.Buffers.LowerBound
import DPLean.Nested.TwoMixture
import DPLean.Nested.NotTight
import DPLean.Nested.ThreeNorm
import DPLean.Nested.FixedBatch
import DPLean.Nested.PoissonUnsafe
import DPLean.Nested.FixedBatchNotTight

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
* `DPLean.OneDirection`: for a Gaussian mechanism with a random shift, the remove direction is the
  worst case for `ε ≥ 0` (Conjecture 12 of Lebeda et al., arXiv 2405.20769); adaptive DP-SGD at
  record, patient and multi-group level; a counterexample to the substitution conjecture of the
  same paper; Ehrhard's inequality.
* `DPLean.Shuffle`: the stronger clone theorem for all adaptive local randomizers (Theorem 3.1 of
  Feldman, McMillan and Talwar, arXiv 2208.04591), and counterexamples to its parametrised form;
  bounds for the mutual information and the KL divergence for each number of users; the exact leading
  constant of the worst-case mutual information for each fixed `ε₀` (`SharpBound`).
* `DPLean.Buffers`: a lower bound for the degree in Conjecture 9.1 of arXiv 2404.16706; the
  conjecture is false.
* `DPLean.Nested`: pairs of two mixtures. A protected group inside one sampled patient; fixed batch
  sizes with zero-out adjacency (a conjecture in Section 3.2 of arXiv 2508.15089).
* `DPLean.Examples`: short examples of the use of the framework.
-/
