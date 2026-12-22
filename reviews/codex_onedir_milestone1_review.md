## Findings

1. **Major. `Conjecture12.lean:118–127`, `DPSGD.lean:184–206`, `PatientSGD.lean:7–10,140–160`.** The Milestone 1 theorem proves the correct product inequality. The adaptive statements establish a sharp pointwise worst-case bound over admissible `g`. Paper Definition 4 concerns a fixed mechanism. The attainment statements quantify `∀ ε, ∃ g,D`, which also leaves single-pair realization unproved.

   The distinction matters. Take one unit, two steps, `q = σ = 1`, `ε = 1`, first contribution `1`, second contribution `1` exactly when the first output satisfies `|x| < 1/2`. Numerical integration gives removal `0.144040` and addition `0.220305`. Both satisfy the proposed bound.

   **Fix.** Formalize the paper’s scalar sum mechanism and its three privacy curves. Establish their equality and ordering with a fixed attaining dataset pair. Describe adaptive tightness explicitly as a worst case over mechanisms.

2. **Major. `SubstitutionRefute.lean:27–36,533–544`.** The proposed counterexample is mathematically correct. Proposition 9 and Theorems 8 and 10 give precisely the comparator used here. The larger dataset has `n=m+1` records, the smaller has `m`, the batch size is `m`, and `γ=m/(m+1)`. Translating both remove outputs by `m−1` gives the stated Gaussian means.

   The first-order substitution advantage is \(4\Phi(a/2)-2\Phi(a)-1>0\), where \(a=\sqrt2/\sigma\). The Lean statement leaves the identification of the comparator with the worst-case removal curve external.

   **Fix.** Formalize bounded datasets, substitution adjacency and the universal removal upper bound for these two dataset sizes. Require `b ≤ n` for `worStep` to represent a probability distribution.

3. **Major. `ImpliedGDP.lean:7–17`, `Core/GaussianProfile.lean:28–30`.** The claimed universal existence of an implied GDP parameter is false with the current definition. For `q=1/2` and `ε=log(1/2)`, removal equals `1/2`. Every positive `μ` gives a strictly larger Gaussian profile. Lean evaluates `deltaGauss ε 0` to `1/4`. I verified both boundary calculations in scratch. Also, deterministic shifts give equality everywhere, so optimism is weak.

   **Fix.** Define the zero-parameter profile as \((1-e^\varepsilon)_+\), then establish existence and uniqueness on `μ ≥ 0`.

4. **Minor. `Conjecture12.lean:101–110`, `Mixtures.lean:7–25,170–181,189–202`.** The training examples describe independent-noise shift models with a centred Gaussian baseline. General training pipelines, fixed-size sampling with other records, and adaptive DP-FTRL require separate domination results. `Mixtures` already acknowledges the adaptive restriction. The signed shift `m i` has sensitivity magnitude `|m i|`.

   **Fix.** State the precise distributional assumptions alongside each application.

5. **Minor. `HeatFlow.lean:65–70`, `ConvexLLR.lean:146–153`, `RandomShift.lean:53–83`.** The heat theorem provides two spatial derivatives and one time derivative. Full smoothness is stronger. Blueprint Theorem A includes two density identities, whereas Milestone 1 establishes the integral comparison and sufficient one-sided divergence bounds.

   **Fix.** Distinguish the regularity and identities actually formalized.

6. **Minor. `SampledStep.lean:252–258`, `Kahane.lean:25–27`.** The contribution norm is `|C|` for unrestricted real `C`. `mixLR` represents a probability-mixture likelihood ratio only for nonnegative normalized weights.

   **Fix.** Qualify both docstrings.

## Verification

All nine Milestone 1 files passed `lake env lean`. All 32 axiom checks, including every requested theorem and every theorem in `Mixtures`, returned exactly `propext`, `Classical.choice`, `Quot.sound`. I found no trust bypass, misleading notation or vacuous instance.

The divergence, mixture, Gaussian variance, independent products, random shifts, patient masks, correlated noise and `Indist` orientation are correct. Truncated subtraction preserves the supremum because the empty event achieves zero.

* `q=0` or `k=0` gives zero in both directions.
* `q=1` or `ε=0` gives equality.
* Zero noise is excluded explicitly. The scalar conjecture also holds there, with removal \(1-(1-q)^k\) and addition \((1-e^\varepsilon(1-q)^k)_+\).

The conditional GDP certificates, `gdp_fit_is_optimistic`, ROC bounds, `kahane_call`, `kahane_put`, adaptive domination, `dominates_groupStep_*` and `patient_*` are mathematically sound as stated. I found no false or vacuous theorem among those statements. Their proofs were outside this review.

## Final verdict

**Accept Milestone 1 as a machine-checked proof of the positive-noise hockey-stick inequality behind Conjecture 12 and its stated distributional generalizations.** The mechanism-level formulation and Section 8 refutation still require the formal connections identified above. The implied GDP existence claim requires correction.