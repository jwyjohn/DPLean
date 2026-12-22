## Major findings

1. **`docs/洗牌与缓冲区猜想.md:27,31,130–131`**. The protocol description permits arbitrary user-specific randomizers. `Functional.lean:530–533` permutes users before applying position-specific adaptive kernels. A user-specific randomizer could append the user's identity while preserving local DP. State the position-specific model explicitly.

2. **`StrongerClone.lean:7–10,734–742`, docs 13, 55, 187**. `stronger_clone` establishes every real hockey-stick comparison. [FMT Theorem 3.1](https://arxiv.org/pdf/2208.04591v2#page=6) covers every divergence satisfying data processing. The Blackwell argument remains external. Its kernel may depend on the fixed neighboring pair. Limit downstream claims to the particular dependency established.

3. **Docs 85–89, 115, 124, 126, 181**. Specify the pairwise assumptions and parameter range
   \[
   p>1,\quad 0\le\beta\le\frac{p-1}{p+1},\quad q\ge1+\beta.
   \]
   The extremizer uses one shared `cloneSymbol` randomizer and generally violates global local DP. Tightness holds for the pairwise class. Recovering A requires \(p=q=e^{\varepsilon_0}\), with zero handled separately.

4. **`LowerBound.lean:5–12`, docs 15, 140, 144, 154, 168**. The lower bound concerns rational degree under [Conjecture 9.1](https://arxiv.org/pdf/2404.16706#page=71). It establishes no general buffer lower bound for near-optimal training error. Question 5.10 concerns the optimal max-loss rate \(\log(n)/\pi\).

## Minor findings

* **Docs 48**. Bilateral DP requires the maximum of both directed divergences.
* **Docs 73–79**. Residuals can reveal sender information. The induction bounds a scaled payoff. The chord argument requires \(1/p\le\gamma\le p\).
* **Docs 109, 201**. `badRun` uses the same randomizer for both users.
* **`LogRatio.lean:6–8,150`**. Include nonvanishing hypotheses. The maximizing root is \(-R\).
* **`StrongerClone.lean:359,667`, `ParametrisedFalse.lean:214,328`**. The declarations establish one-sided inequalities. Their docstrings claim equality.
* **Docs 158–161**. State the interior error factor \(1/\sqrt{1-|x|^2/\rho^2}\).

Complete sentence-level findings, corrections and numerical results (local file, not included). The document changed during review. These references use its updated 204-line version. Its referenced prior-art note was absent, and the ePrint priority question remains unverified.

## Verification

**Trust passed.** All eight files elaborated. All ten requested `#print axioms` checks returned exactly `propext`, `Classical.choice`, `Quot.sound`. No prohibited constructs or misleading instances found.

**Shuffle passed.** Uniform permutation, adaptive histories, comparison counts, both directions and Theorem 3.2 constants check out. The closed form requires \(0<\delta\le1\). One user and zero local privacy loss are handled correctly.

**Counterexamples passed.** Independent exact enumeration at \(\gamma=3\) gives

* `badRun` \(23/500>1/100\).
* `rr4Run` \(3/49>2/49\).

Both refute original Lemma 3.5. RR4 also refutes original Theorem 5.2 and [Wang Theorem 4.7](https://arxiv.org/pdf/2304.05007#page=6). The first example has global TV \(27/50\), exceeding its selected-pair TV \(3/10\). The general Wang comparison needs distinct weights when \(p\ne q\).

**BLT passed.** Degree, principal branch, radius, normalization, both errors and asymptotic quantifiers match. Constants have `natDegree = 0`. Genuine circle poles and measurable square-nonintegrable traces give `∞`. Totalized division creates no loophole.

Both numerical tables reproduce at their displayed precision using unrounded ε. The added ternary example also checks.

Lean axioms (local file, not included) · Lean edge checks (local file, not included) · Independent calculations (local file, not included)

## Final verdict

**No critical findings. Accept the Lean results. Major revisions required for the exposition.** Project files remained untouched. `lake build` was never invoked.