MAJOR

1. Indist.lean:106,144 and Noise.lean:26,69
   Indist, DP, ShiftNoise, IsGDPNoise

   None requires probability measures. Lean confirms that the constant zero measure satisfies DP for every curve and IsGDPNoise for every scale. Such mechanisms cannot generate samples.

   Fix. Keep Indist general for measure algebra. Require IsProbabilityMeasure for mechanism outputs and noise distributions. Prove normalization for laplaceMeasure with positive scale.

2. Curve.lean:178,233
   Curve.shift, Curve.gdp

   Lean confirms gdp μ 1 = ⊤ because no finite normal quantile attains probability 1. Consequently gdp 0 ≠ 1, and gdp μ ≤ approx ε δ fails for every finite δ. Probability event bounds remain correct.

   Fix. Define gdp μ p = p for p ≥ 1. Prove equivalence to the randomized-test trade-off definition for μ ≥ 0 using concavity and layer cake.

3. Noise.lean:67–72
   IsGDPNoise

   The isotropic Gaussian claim requires the Euclidean norm. Lean's ordinary ℝ × ℝ uses the maximum norm. For independent standard Gaussians and shift (1,1), the event x + y ≥ 0 changes probability from 1/2 to Φ(√2), exceeding the claimed Φ(1).

   Fix. State the multidimensional Gaussian result for EuclideanSpace ℝ (Fin n), or explicitly require a norm dominating the Euclidean norm.

4. Indist.lean:106,110,144
   Indist, SymIndist, DP

   Directed adjacency permits strictly weaker privacy than ordinary symmetric DP. For the sole edge a → b, let M a be a fair bit and M b always return false. Pure log 2 passes forward. The reverse inequality fails on {true}.

   Fix. Require symmetric adjacency or SymIndist at the standard DP interface. Preserve directional Indist for chaining. The supplied replace and zeroOut relations are symmetric.

5. Noise.lean:26,39,69
   ShiftNoise, ShiftNoise.mech, IsGDPNoise

   Translation measurability is absent from these definitions. Mathlib v4.34.1 defines Measure.map of a nonzero measure under a non-AEMeasurable function as an arbitrary Dirac mass. The resulting shift law can describe an unintended distribution.

   Fix. Require MeasurableAdd E when constructing the noise interface. Require joint measurability when constructing state-dependent Markov kernels.

6. Composition.lean:103,115,133
   runStages, Stage, runStages_indist

   Successive binds retain only the final state. A stage can release a bit and the following stage can overwrite it with a constant. The theorem's conclusion then concerns only the constant. The module's transcript interpretation requires additional structure.

   Fix. Accumulate the transcript explicitly with compProd, or require measurable recovery of every released output from the final state.

MINOR

7. Grouping.lean:44,67
   RecRel.zeroOut, Grouping.Adj

   Within a group, (x,0) and (0,y) are adjacent. This permits simultaneous insertion and deletion at different coordinates, imposing stronger privacy than whole-user addition or removal.

   Fix. Document coordinatewise zero-out explicitly. Define whole-group removal separately by requiring one dataset to be null throughout the group.

8. Subsampling.lean:29,46,54,63
   mix, Indist.mix_common, Indist.mix_amplify, Indist.mix_amplify_symm

   For q = 2 and probability inputs, mix has mass 2 because ENNReal subtraction truncates. The amplification lemmas establish mixture inequalities. An actual Poisson sampler and its conditional decomposition are absent.

   Fix. Restrict the sampling interface to q ∈ [0,1]. Establish the mixture decomposition from independent record inclusion before applying amplification.

9. Composition.lean:81
   compMech

   The definition accepts arbitrary measures and kernels. Mathlib's compProd returns zero for non-SFinite measures or kernels lacking IsSFiniteKernel. Composes.dp already excludes these cases.

   Fix. Require the probability and Markov instances at construction.

10. Discrete.lean:59,84
    rr_tight, rrVec_tight

    The inequalities are valid, but the tightness claim fails for negative ε. With ε = −1 and one differing bit, the optimal parameter is 1. The theorem establishes only −1 ≤ ε′.

    Fix. Require 0 ≤ ε or state tightness using |ε|.

11. Capacity.lean:56
    Grouping.optimal_of_certificate

    The module promises primal and dual optimality. The conclusion establishes only primal optimality. The hypothesis _hv is unused.

    Fix. Add the dual comparison against every feasible fractional cover using weak_duality hv.

12. Capacity.lean:101
    userRecordWeight

    The documented μ₀ = ∞ specialization is unavailable because μ₀ : ℝ.

    Fix. State the equivalent nonbinding condition 0 ≤ μ₁ ≤ μ₀.

13. Dispatch.lean:95
    card_roundRobin_le

    The statement counts literal remainders. For n = 2 and i = 2 it counts zero indices, including when o = j = 0 satisfies the documented congruence.

    Fix. Compare against i % n or require i < n.

14. Sensitivity.lean:77 and Noise.lean:103
    clip, laplaceMeasure

    Invalid parameters remain representable. Lean confirms clip (-2) 1 = -2 and laplaceMeasure b = 0 whenever b ≤ 0. The downstream bounds have appropriate positivity hypotheses.

    Fix. Use nonnegative clipping radii and strictly positive Laplace scales at the public interface.

CHECKED AND BELIEVED CORRECT

I found no false theorem statement or essential missing proof hypothesis among the ten files.

- Curve.approx_pow, shift_mul_le, gdp_pow_le. Correct constants and composition order.
- Indist.approx_lintegral_le, approx_bind. No additional finiteness assumption required.
- Grouping.transfer, MultiGrouping.transfer. Correct cover order and reflexivity requirements.
- Grouping.sens_transfer and both clipSum sensitivity bounds. Multiplicative ℝ correctly encodes addition.
- gaussianReal_isGDPNoise, laplace_shift_indist.
- approx_composes. The additive δ bound works with directional Indist by integrating the truncated difference η(ω)(Sω) ∸ δ₂.
- Composes.bind, runStages_indist_approx, runStages_indist_gdp. Universe parameters and fold order are consistent. GDP composition remains an explicit assumption.
- Both mix_amplify directions, including q = 0 and q = 1.
- weak_duality, userRecord_attained, grid_attained.
- card_offsets_mem, rrVec_singleton, rrVec_indist.

Verification used read-only source inspection and Lean probes. No files were edited or created, and no build was run.