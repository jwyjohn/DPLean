> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

| Public theorem | Verdict | Finding |
|---|---|---|
| `matchProb_zero` | OK | Correct binomial identity. |
| `matchProb_le` | OK | Correct for positive counts and \(0\le\rho<1\). |
| `label_variance_mem` | OK | Strict upper bound follows from the posterior assumptions. |
| `label_odds` | OK | Natural, satisfiable balance equation. |
| `label_exponent` | OK | Correct scalar inequality, including equality in the sufficient condition. |
| `uniform_rpow_le_of_large` | Wording | One epoch, \(1<p\le2\). The module documentation misses a normalization factor. |
| `uniform_block_rpow_le_of_large` | Wording | Same result for any finite number of independent epochs. |
| `uniform_two_sided_of_large` | OK | Independent Gaussian coordinates with a common standardized shift. |
| `poisson_lt_uniform_moment` | Wording | Fixed order, positive epoch count. The documented expansion is per epoch. |
| `samplerLR_neg_rpow_le_prod` | Wording | Add direction compared with matched Poisson **remove**. |
| `negAssoc_rpow_le` | Wording | Output independence needs qualification under the allocation mixture. |
| `uniform_rpow_le_of_order` | Wording | Correct full disjunction in E. The finite likelihood ratio moment assumption belongs in the documentation. |

[Full review report, including exact replacement docstrings](codex_night2_lean_review5_full.md)

## 1. Compilation and axioms

All five files passed separate `lake env lean` invocations with exit status 0 and no diagnostics.

Every public theorem in the table returned exactly the following dependencies from `#print axioms`.

```lean
[propext, Classical.choice, Quot.sound]
```

No `sorryAx` or additional axioms appeared.

I also compiled three independent review files.

| File | Result |
|---|---|
| Axioms.lean | All 12 declarations checked |
| Integrability.lean | Three independent integrability proofs passed |
| Response.lean | Both exact numerical comparisons passed |

All project files remained untouched. I used the existing compiled imports and ran no build.

## 2. Integrability and nonvacuity

**Both sides of E are integrable throughout the stated range, including \(p\ge2\).** No public comparison depends on Lean's convention of assigning zero to a nonintegrable Bochner integral.

For any probability sampler \(\pi\), write

\[
Y_S=\prod_{i\in S}\xi_i,\qquad
L_\pi=\sum_S\pi(S)Y_S.
\]

Pointwise Jensen and independence under the reference law give

\[
E L_\pi^p
\le \sum_S\pi(S)E Y_S^p
=\sum_S\pi(S)\prod_{i\in S}E\xi_i^p
<\infty.
\]

This handles both samplers, heterogeneous step laws, and finite products of epochs. The independent scratch proof establishes this directly in Lean.

The existing proof in `Dominance.lean:407` through line 451 also constructs integrability for both samplers through `MemLp`.

For Gaussian negative powers, choose any \(S\) with \(\pi(S)>0\). Then

\[
0<L_\pi^{1-p}
\le \left(\pi(S)\prod_{i\in S}\xi_i\right)^{1-p}.
\]

Every real power of a Gaussian step likelihood ratio is integrable. I verified this argument separately in `Review.gaussian_powers`.

The scalar hypotheses are attainable. For example, let \(r\) take values \(1/4,3/4\) with equal probabilities. Then

\[
q=\tfrac12,\quad \rho=\tfrac14,\quad
\alpha=1,\quad s=\tfrac38,\quad T=4
\]

satisfies the balance equation, odds inequality and sufficient order condition.

### Edge cases

| Case | Result |
|---|---|
| \(k=0\) | Both moments equal one. |
| \(k=T\) | Both remove moments equal \((E\xi^p)^{nT}\). |
| \(T=1\) | Only the preceding two cases occur. |
| Empty epoch type | Both block moments equal one. G explicitly excludes this case. |
| Zero Gaussian signal | Both moments equal one. G requires \(a>0\). |

At \(k=0,T\), the variance condition is impossible. E covers both endpoints through its \(p\ge2\) branch. Equality also holds directly for lower orders.

## 3. E and arbitrary noise

Let \(P\) be the participating step law, \(Q\) the absent step law, and \(\xi=dP/dQ\).

Every pair satisfying

\[
P\ll Q,\qquad E_Q[\xi^p]<\infty
\]

is covered, on an arbitrary measurable output space. The Radon–Nikodym derivative admits a measurable nonnegative finite version after modification on a null set.

The mechanism consists of hidden selected subsets, with independent step outputs conditional on those subsets. Selected coordinates use \(P\), and unselected coordinates use \(Q\).

For one epoch,

\[
L_U=\binom Tk^{-1}\sum_{|S|=k}\prod_{i\in S}\xi_i,
\qquad
L_B=\prod_i(1-q+q\xi_i).
\]

These are precisely the likelihood ratios represented by `samplerLR`. Applying

\[
D_p(P_\pi\Vert Q_0)=
\frac{\log E_{Q_0}L_\pi^p}{p-1}
\]

gives E at the divergence level.

Three qualifications matter.

* **Singular step laws.** If \(P\not\ll Q\), \(k>0\) and there is at least one epoch, both extended remove divergences are infinite. The Lean theorem excludes these pairs.
* **Infinite moments.** Absolute continuity alone is insufficient. If \(E_Q\xi^p=\infty\), the one-coordinate marginal already has infinite remove divergence for positive inclusion probability.
* **Mechanism scope.** E gives no general add-direction comparison or adaptive transcript comparison. Revealed participation, correlated reference outputs and history-dependent step laws require separate arguments.

## 4. F, G and H

### F

The Gaussian claim is correct for a common standardized signal \(a\), independent Gaussian steps and independent epochs.

The proof covers every real \(p>1\) satisfying \(p(p-1)v\ge2\). It invokes the existing Gaussian theorem above \(3/2\) and the general likelihood ratio comparison below \(3/2\).

### G

The strict reversal is correct for each fixed order in the stated open interval.

I independently checked the fourth-order coefficient. For one epoch, putting \(b=(T-k)/(2k(T-1))\),

\[
M_B-M_U=
\frac{p(p-1)k^3(T-k)}{2T^3}
(p-1-b)a^4+O(a^5).
\]

For \(n\) epochs the leading coefficient is multiplied by \(n\).

The claimed threshold bounds also follow. Define the failure set

\[
\mathcal F=\{p>1:\exists a>0,\ M_U(p,a)>M_B(p,a)\}.
\]

Gaussian moment integrability gives continuity in \(p\) by dominated convergence. Consequently \(\mathcal F\) is open, nonempty by G and bounded above by F and the existing \(3/2\) theorem.

Its supremum is the least eventual threshold, giving

\[
\boxed{
\frac{T-k}{2k(T-1)}
\le p_*-1\le
\min\left\{\frac12,
\frac{\sqrt{1+8/v}-1}{2}\right\}.
}
\]

This existence argument is an additional mathematical deduction. The five files establish the underlying comparisons without formalizing \(p_*\) or a single-crossing theorem.

### H

The Gaussian theorem proves sampler add versus matched independent remove. This distinction is essential.

For example, take \(T=2,k=1,p=2,a_1=a_2=3\). On the event that both standard normals are nonpositive,

\[
L_U\le e^{-9/2}.
\]

Therefore

\[
E L_U^{-1}\ge e^{9/2}/4>4,
\qquad E L_B^{-1}\le4.
\]

An add versus add interpretation would be false.

The negatively associated sampler theorem correctly allows different step laws and different epoch samplers. The reference law is a product measure. Present outputs are conditionally independent given the sampled sets, and generally dependent after averaging over those sets.

## 5. Exact non-Gaussian examples

Use binary randomized response with truth probability \(3/4\). The absent input is zero and the present input is one.

\[
Q(1)=1/4,\quad P(1)=3/4,\quad
\xi(1)=3,\quad \xi(0)=1/3.
\]

Both examples use \(p=4/3\), rate \(q=1/2\), and one epoch.

| \(k\) | \(T\) | \(p(p-1)v\) | Allocation moment | Poisson moment | Comparison |
|---:|---:|---:|---:|---:|---|
| 9 | 18 | \(2\) | 2.943657544952 | 3.199876944572 | Allocation smaller |
| 1 | 2 | \(2/9\) | 1.141446471809 | 1.137957178233 | Allocation larger |

For \(m\) observed ones, the exact allocation likelihood is

\[
u_m=\frac{\sum_{j=0}^k
\binom mj\binom{T-m}{k-j}3^{2j-k}}{\binom Tk}.
\]

The exact moments are

\[
M_U=\sum_{m=0}^T
\binom Tm\frac{3^{T-m}}{4^T}\sqrt[3]{u_m^4},
\]

\[
M_B=\left[
\tfrac14 2^{4/3}+
\tfrac34(2/3)^{4/3}
\right]^T.
\]

`Response.lean` checks rational enclosures for every cube root and computes outward-rounded bounds. Both signs are certified without floating point arithmetic.

## 6. Referee assessment and prior work

I found no published theorem giving the full finite-\(T\), arbitrary-law comparison in E with the exact rate and constant one.

For \(p\ge2\), there is a short proof using size biasing, supermodularity and Hölder. The relevant general comparison is due to [Christofides and Vaggelatou](https://www.sciencedirect.com/science/article/pii/S0047259X03000642).

For \(1<p<2\), the closest probability result I found is [Han and Niles-Weed, Corollary 1.4](https://arxiv.org/pdf/2607.23836). Its specialization gives

\[
EW^2-1\le C\frac{\rho^2}{1-\rho},
\]

with an available constant \(C=24\). The count estimate used here achieves leading coefficient one near zero. That difference matters at the sufficient order boundary.

[Feldman and Shenfeld](https://arxiv.org/abs/2502.08202) establish an asymptotic rate comparison. [Che and Xu](https://arxiv.org/abs/2609.01944) establish matched Gaussian remove dominance at integer orders and explicitly discuss the extensions in O4 and O5.

I also derived a shorter proof of the count estimate using pairwise negative correlation after conditioning independent Bernoulli variables on their total. The complete derivation is in the report.

## 7. Documentation corrections

The substantive normalization issue is in `OrderLargeK.lean`, lines 13 to 16, 317 and 387.

With \(C\) the conditional probability of exactly \(k\) labels, \(b=\Pr(\operatorname{Bin}(T,q)=k)\), and \(W=C/b\), the correct identities are

\[
EC^2=b\,\mathrm{matchProb},
\qquad
EW^2=\frac{\mathrm{matchProb}}b.
\]

The proof uses the correct normalization.

The exact replacement for the public H add-direction docstring is

```lean
/-- For a probability sampler satisfying `StrongNegDep` and independent Gaussian
steps with fixed shifts `a i`, the add moment at real order `p ≥ 3/2` is at most
the remove moment of independent sampling with rates `incl π i`. -/
```

The exact replacement for the public E docstring is

```lean
/-- For any finite number of independent epochs, uniform allocation of k out of
T steps has remove moment at most the Poisson remove moment at rate `k / T`.
Under the reference product law each step uses the same measurable nonnegative
likelihood ratio of mean one and finite moment of order p. Assume `p ≥ 2` or
both `p > 1` and `p (p - 1) k (T - k) / T ≥ 2`. -/
```

The [complete replacement text](codex_night2_lean_review5_full.md#exact-replacement-text) includes all affected module, public theorem and private lemma docstrings, indexed by file and line.