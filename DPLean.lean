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
import DPLean.Correlated.BandedGap
import DPLean.Correlated.BandedPrice
import DPLean.Correlated.Classification
import DPLean.Correlated.CyclicOptimal
import DPLean.Correlated.EqualityClass
import DPLean.Correlated.Existence
import DPLean.Correlated.MinSep
import DPLean.Correlated.Participation
import DPLean.Allocation.Adaptive
import DPLean.Allocation.Defs
import DPLean.Allocation.Dominance
import DPLean.Allocation.GaussianDominance
import DPLean.Allocation.KOutOfT
import DPLean.Allocation.Main
import DPLean.Allocation.Patient
import DPLean.Allocation.RenyiTwoSided
import DPLean.Allocation.BlockInequality
import DPLean.Allocation.OrderBlocks
import DPLean.Allocation.NegDep
import DPLean.Allocation.StronglyRayleigh
import DPLean.Allocation.ScalarCurvature
import DPLean.Allocation.PowerHeat
import DPLean.Allocation.OrderGeneral
import DPLean.Allocation.NegAssoc
import DPLean.Allocation.AddMoment
import DPLean.Allocation.OrderSharpK
import DPLean.Allocation.CountBound
import DPLean.Allocation.LabelScalar
import DPLean.Allocation.OrderLargeK
import DPLean.Allocation.Extensions
import DPLean.Allocation.Balanced.Defs
import DPLean.Allocation.Balanced.Fractional
import DPLean.Allocation.Balanced.Tilt
import DPLean.Allocation.Balanced.Moments
import DPLean.Allocation.Balanced.Polynomial
import DPLean.Allocation.Balanced.Core
import DPLean.Allocation.Balanced.Main
import DPLean.Allocation.OrderSharp
import DPLean.Allocation.OrderThreshold
import DPLean.Allocation.SymmetricInequality
import DPLean.Allocation.TotalVariation
import DPLean.Allocation.WeightedNewton
import DPLean.MultiAttribution.Defs
import DPLean.MultiAttribution.Refute
import DPLean.Renyi.Basic
import DPLean.Renyi.GroupPrivacy
import DPLean.Renyi.LargeCounts
import DPLean.Renyi.LargerGroups
import DPLean.Auditing.OneRun
import DPLean.Selection.GaussianVote
import DPLean.Selection.PermuteFlip
import DPLean.Noise.ExponentialMoment
import DPLean.Sampling.PrivateSampler
import DPLean.OneDirection.CrossingRange
import DPLean.OneDirection.DPSGDCrossing
import DPLean.OneDirection.StrictCrossing
import DPLean.Correlated.CircularNested
import DPLean.Correlated.Frustrated
import DPLean.Correlated.SamplerOrder
import DPLean.Extraction.Attain
import DPLean.Extraction.Basic
import DPLean.Extraction.Gaussian
import DPLean.Extraction.Maximum
import DPLean.Extraction.OneGuess
import DPLean.Extraction.Replace
import DPLean.Extraction.MultiTurnSecret
import DPLean.Extraction.SecretComposition
import DPLean.Sampling.ConvexOrder
import DPLean.Sampling.ConvexOrderKL
import DPLean.Sampling.ConvexOrderLimits
import DPLean.Sampling.FixedEpochs
import DPLean.Sampling.UserSamplingConjecture
import DPLean.DiscreteGaussian.Basic
import DPLean.DiscreteGaussian.Tradeoff
import DPLean.DiscreteGaussian.Cell
import DPLean.DiscreteGaussian.Centre
import DPLean.Selection.BoxSoftmax
import DPLean.Selection.BoxPermuteFlip
import DPLean.Selection.BoxReversal
import DPLean.Sampling.BinomialTVRatio
import DPLean.Sampling.UserSamplingAllRates
import DPLean.Auditing.UserLevel
import DPLean.Selection.BoxReversalRatio
import DPLean.Selection.BoxDominance
import DPLean.Auditing.UserLevelExample
import DPLean.Auditing.UserLevelIndependent
import DPLean.DiscreteGaussian.Shift
import DPLean.DiscreteGaussian.Vector
import DPLean.Selection.Nucleus
import DPLean.Selection.VoteSoftmax
import DPLean.Auditing.OverlappingUnits
import DPLean.Auditing.TwoUsersExact
import DPLean.Auditing.RecursionTwo
import DPLean.Selection.NucleusOdd
import DPLean.Lattice.Criterion
import DPLean.Selection.VotePermuteFlip
import DPLean.Correlated.CircularNestedThree
import DPLean.Sampling.FixedEpochsReal
import DPLean.Sampling.JointSchedule
import DPLean.Auditing.PrintedBound
import DPLean.Auditing.UserLevelApprox
import DPLean.Auditing.ManyUsersTwo
import DPLean.Auditing.TwoSided
import DPLean.Auditing.GridMean
import DPLean.Auditing.GridTwoRows
import DPLean.Auditing.GridTwoThree
import DPLean.Auditing.BoxTwoTwoTwo
import DPLean.Prediction.FixedOrderMixing
import DPLean.Prediction.FusionBound
import DPLean.Selection.NucleusProfile
import DPLean.Selection.MinP
import DPLean.Sampling.ClientFirstBound
import DPLean.Sampling.ClientSampleBound
import DPLean.Sampling.TwoLevelHospital
import DPLean.Sampling.TwoLevelPatient
import DPLean.DiscreteGaussian.VectorStrict
import DPLean.DiscreteGaussian.WorstDirection
import DPLean.Auditing.PowerCeiling
import DPLean.Auditing.TradeoffAuditExact
import DPLean.Auditing.ProfileInfimum
import DPLean.Auditing.UserLevelApproxMean
import DPLean.Auditing.ThreeCanaries
import DPLean.Selection.TopKProfile
import DPLean.Selection.AdaptiveTruncation
import DPLean.Selection.MinPProfile
import DPLean.Selection.GumbelTopKRelease
import DPLean.Selection.LimitedDomainVote
import DPLean.Selection.FindBestK
import DPLean.Selection.BoxNoDominatingPair
import DPLean.Selection.KeywordStability
import DPLean.Selection.BestOfKPatient
import DPLean.Selection.BestOfKProfile
import DPLean.Selection.BucketExponential
import DPLean.Selection.GaussianWinnerSup
import DPLean.Prediction.ProductDecoder
import DPLean.Sampling.TwoLevelMultiStep
import DPLean.Sampling.RandomRoundsBound
import DPLean.Sampling.TwoLevelReversal
import DPLean.Sampling.TwoLevelThreeCrossings
import DPLean.Sampling.TwoLevelSplit
import DPLean.Sampling.FixedCountCrossing
import DPLean.Sampling.RealizedDivisor
import DPLean.Sampling.SiloUserNaive
import DPLean.Sampling.RecordCountLimit
import DPLean.Sampling.RecordCountCrossing
import DPLean.Sampling.AveragedNotes
import DPLean.Sampling.LocalStepsAggregation
import DPLean.Sampling.NestedCaps
import DPLean.DiscreteGaussian.WorstDirectionTwo
import DPLean.DiscreteGaussian.SumOfNoise
import DPLean.DiscreteGaussian.DistributedPrinted
import DPLean.Noise.BinomialPrintedBound
import DPLean.Noise.ClassicalGaussianRange
import DPLean.Noise.TokenDependentNoise
import DPLean.Noise.GaussianNecessaryScale
import DPLean.Noise.PowerIterationRelease
import DPLean.Noise.SecretSketch
import DPLean.Noise.TruncatedLaplaceVector
import DPLean.Renyi.NormRelease
import DPLean.PostTraining.LabelDPPrintedBound
import DPLean.PostTraining.RandomizedLabelsGDP
import DPLean.PostTraining.ObjectivePerturbationLabels
import DPLean.PostTraining.AnnotatorMinimax
import DPLean.PostTraining.RankingRelease
import DPLean.PostTraining.CountCenterRelease
import DPLean.PostTraining.ExactSizeHistogram
import DPLean.Allocation.BudgetMixture
import DPLean.Correlated.ErrorFeedbackRelease
import DPLean.DataPipeline.NearDuplicateRemoval
import DPLean.DataPipeline.NoisyMaxScores
import DPLean.DataPipeline.ScalingSensitivity
import DPLean.MultiAttribution.FrequencyClipping
import DPLean.Noise.LogitLossSensitivity
import DPLean.PostTraining.ReversedRanking
import DPLean.Prediction.SpeculativeDecoding
import DPLean.Sampling.MergedLocalModels
import DPLean.Correlated.ErrorFeedbackThreshold
import DPLean.Noise.ExpertCapacity
import DPLean.Noise.LowPrecisionSum
import DPLean.Noise.WeightBeforeClip
import DPLean.PostTraining.RewardBaselines
import DPLean.Prediction.SpeculativeAccount
import DPLean.Prediction.SpeculativeTwoPairs
import DPLean.Sampling.MergedNonexpansive
import DPLean.Sampling.PrivateSamplingRate
import DPLean.Sampling.RepeatedVersions
import DPLean.Selection.GaussianAboveThreshold
import DPLean.Selection.HiddenCandidates
import DPLean.Selection.StoppingTimeOnly
import DPLean.Selection.GaussianThresholdBinary
import DPLean.Noise.LoadBalanceRelease
import DPLean.Prediction.SpeculativeManyTokens
import DPLean.DataPipeline.TokenBudgetLoader
import DPLean.Sampling.ConcentrationGateMean
import DPLean.Selection.GaussianThresholdInRange
import DPLean.PostTraining.WhiteningPatientUnit
import DPLean.Selection.FixedNoisyReference
import DPLean.Sampling.LifetimePrivateRates
import DPLean.Prediction.PairSelectionOrderTwo
import DPLean.Selection.GaussianWinnerAllScores
import DPLean.PostTraining.ComparisonGraphLaplace
import DPLean.Prediction.IndividualFilterRetrieval
import DPLean.DataPipeline.SuccessiveTokenBatches
import DPLean.MultiAttribution.FrequencyClippingMechanism
import DPLean.Sampling.CappedSamplerComparison
import DPLean.Selection.TwoAdaptiveDuels
import DPLean.Sampling.FixedBatchGroupPure
import DPLean.Selection.PrivateCurvatureChoice
import DPLean.Auditing.JointPatientHospitalAudit
import DPLean.Selection.BinaryTeacherVote
import DPLean.Sampling.ProjectedAdapterMerge
import DPLean.Auditing.FixedCountAudit
import DPLean.PostTraining.CentredComparisonScores
import DPLean.Noise.HiddenGaussianDirection
import DPLean.DataPipeline.EqualFloorBatches
import DPLean.Auditing.JointAuditThreshold
import DPLean.Auditing.RecordPatientAudit
import DPLean.Auditing.RandomHalfAudit
import DPLean.Auditing.MonotoneLawObstruction
import DPLean.Auditing.AuditDesignComparison
import DPLean.Unlearning.AmbiguousTarget
import DPLean.Correlated.MixtureSecondMoment
import DPLean.Unlearning.AdaptiveReleaseNoise
import DPLean.Prediction.SubsetSelectionOrderTwo

/-!
# DPLean

A Lean 4 framework for proofs about differentially private LLM training.

* `DPLean.Core`: the framework (curves, groupings, sensitivity, noise, composition,
  the composition theorem of Gaussian DP, adaptive training steps, the Gaussian
  `(ε, δ)` profile, sampling, capacity and LP duality, dispatch), and the proofs that
  the main bounds are exact (`GaussianTight`, `PureTight`).
* `DPLean.Paper`: the six results of the multi-grouping DP paper.
* `DPLean.PostTraining`: post-training mechanisms (coverage, PATE, pipelines, split
  trade-off); label privacy: a printed bound for preference learning (`LabelDPPrintedBound`), randomized labels followed by
  Gaussian-private training (`RandomizedLabelsGDP`), objective perturbation (`ObjectivePerturbationLabels`); the minimax risk of an
  estimate from the labels of one annotator (`AnnotatorMinimax`); the release of a ranking (`RankingRelease`, `ReversedRanking`);
  reward baselines in policy-gradient training with clipping (`RewardBaselines`).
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
* `DPLean.Allocation`: random allocation of the participations of a record against Poisson sampling, order by order; the account for a
  random budget of the full path (`BudgetMixture`).
* `DPLean.Correlated`: samplers and schedules with correlated noise; error feedback, where a stored gradient is released late
  (`ErrorFeedbackRelease`), and the threshold below which error feedback with two clip radii is DP-SGD (`ErrorFeedbackThreshold`).
* `DPLean.MultiAttribution`: records with several owners. A counterexample to Conjecture 6.2 of arXiv 2602.09338 (`Refute`); clipping
  by the frequency of the owners in a batch (`FrequencyClipping`).
* `DPLean.Buffers`: a lower bound for the degree in Conjecture 9.1 of arXiv 2404.16706; the
  conjecture is false.
* `DPLean.Nested`: pairs of two mixtures. A protected group inside one sampled patient; fixed batch
  sizes with zero-out adjacency (a conjecture in Section 3.2 of arXiv 2508.15089).
* `DPLean.Auditing`: one-run privacy audits. The exact record-level bound; user-level audits; the printed approximate-DP bound of
  arXiv 2305.08846 and the range where it is valid (`PrintedBound`); approximate DP at user level (`UserLevelApprox`); exact tails
  for many users with two canaries (`ManyUsersTwo`); the two-sided audit (`TwoSided`); two and three privacy units together
  (`OverlappingUnits`, `GridMean`, `GridTwoRows`, `GridTwoThree`, `BoxTwoTwoTwo`); a ceiling for the power of every audit
  (`PowerCeiling`); the audit under a whole trade-off curve or privacy profile (`TradeoffAuditExact`, `ProfileInfimum`);
  the largest mean score at user level under approximate DP (`UserLevelApproxMean`); three canaries for each user (`ThreeCanaries`).
* `DPLean.Selection`: private selection and decoding. Exact parameters of softmax sampling and permute-and-flip on clipped scores;
  truncated decoding (`Nucleus`, `NucleusOdd`, `NucleusProfile`, `MinP`, `TopKProfile`, `MinPProfile`, `AdaptiveTruncation`);
  one released item after a top-`k` selection (`GumbelTopKRelease`); a vote with a limited domain (`LimitedDomainVote`); the
  stability of a keyword set at patient level (`KeywordStability`); a printed bound for the private choice of the number of
  keywords (`FindBestK`); dominating pairs inside the box of clipped scores (`BoxNoDominatingPair`); private tuning with a random number
  of runs, for a patient with many records (`BestOfKPatient`) and with an exact profile (`BestOfKProfile`); a printed bound for a
  bucketized exponential mechanism (`BucketExponential`); the winner of a noisy vote (`GaussianWinnerSup`); one text selected by a private judge
  among hidden candidates (`HiddenCandidates`); early stopping when only the stopping time is published (`StoppingTimeOnly`);
  AboveThreshold with Gaussian noise and the number of checks (`GaussianAboveThreshold`).
* `DPLean.Prediction`: private prediction by mixing with a public law. A Rényi constraint at one fixed order gives no bound
  between the outputs (`FixedOrderMixing`, `FusionBound`); a product of projected laws (`ProductDecoder`); what the accept bits and
  the rejected drafts of speculative decoding with a public draft model show (`SpeculativeDecoding`); an account for each number of
  tokens (`SpeculativeAccount`) and the exact value for two tokens in a range (`SpeculativeTwoPairs`).
* `DPLean.Sampling`: convex order of sampling schemes; two-level sampling (hospital, then patient) against flat sampling at
  hospital level and at patient level (`TwoLevelHospital`, `TwoLevelPatient`); two printed bounds for client sampling
  (`ClientFirstBound`, `ClientSampleBound`); many steps with a participation schedule (`TwoLevelMultiStep`, `TwoLevelReversal`,
  `TwoLevelThreeCrossings`); a printed server bound for random participation (`RandomRoundsBound`); a printed bound for users
  across silos (`SiloUserNaive`); a patient with many records (`RecordCountLimit`, `RecordCountCrossing`); the split
  of a fixed sampling rate between two levels (`TwoLevelSplit`); a fixed against a random number of participations
  (`FixedCountCrossing`); a printed server bound with the realized divisor (`RealizedDivisor`); contribution caps for patients,
  clinicians and hospitals (`NestedCaps`); a clinician when the notes of each patient are averaged (`AveragedNotes`); a printed bound
  for federated training with many local steps (`LocalStepsAggregation`); the least valid parameter of merged local models
  (`MergedLocalModels`), and its value for nonexpansive clipped steps (`MergedNonexpansive`); a sampling rate that a program computes
  from the size of the data set (`PrivateSamplingRate`); model versions that are published for ever (`RepeatedVersions`).
* `DPLean.DiscreteGaussian`, `DPLean.Lattice`: the exact Gaussian DP parameter of integer noise; vector queries (`Vector`,
  `VectorStrict`, `WorstDirection`, `WorstDirectionTwo`); sums of discrete Gaussians (`SumOfNoise`); a printed bound for the
  distributed discrete Gaussian (`DistributedPrinted`).
* `DPLean.Renyi`: Rényi divergence at group level; the release of the norm of a noisy vector, where a local amplification factor
  holds for all inputs exactly at orders up to 2 (`NormRelease`).
* `DPLean.Noise`: a printed bound for the binomial mechanism (`BinomialPrintedBound`); the exact range of the classical
  calibration of the Gaussian mechanism (`ClassicalGaussianRange`); noise with a scale that depends on the token
  (`TokenDependentNoise`); the exact range of `δ` for the necessary noise scale `Δ/√(2ε)` (`GaussianNecessaryScale`); three more
  printed bounds: truncated Laplace noise on a word vector (`TruncatedLaplaceVector`), a secret sketch of a gradient (`SecretSketch`),
  one noisy power iteration (`PowerIterationRelease`); the exact sensitivity of a clipped contrastive loss, and two printed bounds
  (`LogitLossSensitivity`); the clipped sum when a program rounds it to few bits (`LowPrecisionSum`), multiplies the gradients by
  weights that depend on other records before the clip (`WeightBeforeClip`), or counts an expert capacity over the batch
  (`ExpertCapacity`).
* `DPLean.DataPipeline`: private data before the training: the removal of near duplicates (`NearDuplicateRemoval`), standard scaling
  (`ScalingSensitivity`), and the release of noisy maximum scores for data selection (`NoisyMaxScores`). Each file tests a printed bound.
* `DPLean.Examples`: short examples of the use of the framework.
-/
