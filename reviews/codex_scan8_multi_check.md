# codex review (multi-step two-level sampling check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan8_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan8.md`; its claim names differ from the theorem names of the final document `docs/曲线审计、解码、多步抽样、整数噪声与标签隐私.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| M1. Exact patient supremum for an arbitrary independent participation schedule | **FULLY PROVED** | **PARTLY KNOWN** | [2205.01556](https://arxiv.org/abs/2205.01556), 3 May 2022. [2106.08567](https://arxiv.org/abs/2106.08567), 31 May 2022 | Medium |
| M1. Exact Rényi supremum for fresh participation | **FULLY PROVED** | **PARTLY KNOWN** | [2401.16251v3](https://arxiv.org/abs/2401.16251), 29 June 2024 | High |
| M1. Schedule independent of the data but allowed to depend on the Gaussian noise | **FALSE** | **NOT FOUND** | The independence assumptions in the Gaussian sampling mechanisms above | Low |
| M2. Printed server guarantee under Poisson participation | **FALSE** | **NOT FOUND** for the counterexample | [2401.16251v3, §5.1](https://arxiv.org/html/2401.16251v3), 29 June 2024 | Low |
| M2. Replacement server guarantee using the logarithm of the mixture of moments | **FULLY PROVED** | **FOLLOWS EASILY** | [2401.16251v3, §5.2](https://arxiv.org/html/2401.16251v3), 29 June 2024 | High |
| M3. Patient ordering at fixed \(hu\), fresh coins | **FULLY PROVED** | **FOLLOWS EASILY** | [2205.01556, Theorem 5.2](https://arxiv.org/pdf/2205.01556), 3 May 2022 | Medium to high |
| M3. Hospital Rényi ordering, removal direction, and opposite one-step TV ordering | **FULLY PROVED** | **PARTLY KNOWN** | [2407.07737, Lemma 1](https://arxiv.org/pdf/2407.07737), 10 July 2024 | Medium |
| M4. Fixed participation count minimizes Rényi divergence | **FULLY PROVED** | **FOLLOWS EASILY** | [2401.16251v3](https://arxiv.org/html/2401.16251v3), 29 June 2024 | High |
| M4. Exactly one crossing for \(u=1\) | **FULLY PROVED** | **NOT FOUND** | [2609.01944, §6](https://arxiv.org/html/2609.01944v1), 1 September 2026, for a different observation model | Low to medium |
| M4. Exactly one crossing for \(0<u<1\) | **ONLY NUMERIC** | **NOT FOUND** | [2605.07072](https://arxiv.org/html/2605.07072v1), 8 May 2026. [2609.01944](https://arxiv.org/html/2609.01944v1), 1 September 2026 | Medium |
| M5. Reversal of the hospital TV comparison after composition | **FULLY PROVED** | **NOT FOUND** | [2401.10294, Theorem 3.1](https://arxiv.org/pdf/2401.10294), 13 March 2024 | Low |
| M6. At most one hospital crossing after composition | **FALSE** | **NOT FOUND** for the counterexample | [2407.07737, Conjecture 1](https://arxiv.org/pdf/2407.07737), 10 July 2024 | Low |
| M6. Gaussian limit and ratio of limiting parameters, with the bounded-scale hypotheses below | **FULLY PROVED** | **FOLLOWS EASILY** | [1911.11607](https://arxiv.org/pdf/1911.11607), 22 July 2020. [2401.10294](https://arxiv.org/pdf/2401.10294), 13 March 2024 | High |

## 1. M2. The printed server guarantee

### 1.1. Version-specific verdicts

The stable reference is Section 5.1, equation (8), note (2), together with the preceding Type I equation.

There is a numbering discrepancy between the HTML rendering and the typeset text. The v3 HTML calls the result Theorem 3. The typeset text calls it Theorem 1.

I checked the typeset text of all three arXiv versions through the web reader. I also checked the HTML of v3.

| Version and example | Verdict | Basis |
|---|---|---|
| [v1, 29 January 2024](https://arxiv.org/pdf/2401.16251v1), Section 5 Gaussian mechanism, one round | **CONFIRMED AS PRINTED FAILS** | Theorem 1, equation (8), note (2). Poisson client selection. |
| [v2, 30 January 2024](https://arxiv.org/pdf/2401.16251v2), same example | **CONFIRMED AS PRINTED FAILS** | The relevant formula and hypotheses agree with v1. |
| [v3, 29 June 2024](https://arxiv.org/pdf/2401.16251v3), same example | **CONFIRMED AS PRINTED FAILS** | The typeset Theorem 1 and HTML Theorem 3 contain the same server formula. |
| v1, Algorithm 3 with its realized batch divisor | **CONFIRMED AS PRINTED FAILS** | A separate two-record example works with nonzero clipped gradients. |
| v2, Algorithm 3 with its realized batch divisor | **CONFIRMED AS PRINTED FAILS** | The same two-record example applies. |
| v3, Algorithm 3 with its realized batch divisor | **CONFIRMED AS PRINTED FAILS** | The same two-record example applies. |
| All three versions, an exactly fixed count of participations, with a valid local RDP guarantee | **NOT CONFIRMED** | The stated composition bound is valid under this changed sampling law. |
| All three versions, Figure 5 parameters at \(q=1\), integer orders | **NOT CONFIRMED** | The exact divergence is below \(10^{-3}\) for the integer-order minimum. |
| All three versions, Figure 5 parameters at \(q=1\), real orders | **CONFIRMED AS PRINTED FAILS** | The ordinary Gaussian RDP formula is valid at real orders. Order \(3/2\) already gives a violation. |
| ACM CCS 2024, all examples | **NOT CONFIRMED** | Published text not read. |

The last two Figure 5 entries are important. The note's statement about these parameters needs an integer-order qualification.

### 1.2. Statement and hypotheses

The paper considers \(M\) clients with local datasets. Each record has its own privacy requirement and sampling probability.

At each of \(T\) communication rounds, the server independently selects clients with common probability \(\lambda\). Each selected client performs \(\tau\) local steps. Records are sampled by independent Bernoulli variables with their prescribed probabilities.

The server receives the selected clients' local updates. It averages them to obtain the global update.

The privacy unit is a single record. The adjacent local datasets are \(D_i\) and \(D_i\setminus\{d_{i,j}\}\). The other clients' data remain unchanged.

The definition of personalized privacy in equation (6) explicitly includes the removal inequality. The counterexample uses precisely that direction.

Section 5.1 analyzes the algorithm with the sampling probabilities given. Its local Gaussian mechanism has sensitivity \(L\) and Gaussian standard deviation \(\sigma L\). The paper sets \(L=1\).

There are two observation models.

* Type I is the honest-but-curious server. It observes the individual uploaded local updates.
* Type II covers untrusted clients or third parties. The relevant observations are global model parameters. The v3 text explicitly includes intermediate and final global models.

For integer \(\alpha>1\), write

\[
A_\alpha(q,\sigma)=
\sum_{\ell=0}^{\alpha}
\binom{\alpha}{\ell}
(1-q)^{\alpha-\ell}q^\ell
\exp\left(\frac{\ell(\ell-1)}{2\sigma^2}\right).
\]

The paper's displayed local bound is

\[
r_\alpha
=
\frac{\tau}{\alpha-1}\log A_\alpha(q,\sigma).
\]

Its global privacy guarantee is

\[
\widehat\varepsilon
=
\min_\alpha
\left(
\rho_{\mathrm{FL}}(\alpha)
+\frac{\log(1/\delta)}{\alpha-1}
\right),
\qquad 0<\delta<1.
\]

The two choices of the global RDP parameter are

\[
\rho_{\mathrm{II}}(\alpha)
=
\frac{T}{\alpha-1}
\log\left(1-\lambda+
\lambda e^{(\alpha-1)r_\alpha}\right)
\]

and

\[
\boxed{\rho_{\mathrm{I}}(\alpha)=\lambda T r_\alpha.}
\]

At \(q=1\), the local Gaussian expression reduces to

\[
r_\alpha=\frac{\tau\alpha}{2\sigma^2}.
\]

This expression holds for every real \(\alpha>1\).

The relevant sources are [v1, §§3–5](https://arxiv.org/pdf/2401.16251v1), [v2, §§3–5](https://arxiv.org/pdf/2401.16251v2), and [v3, §§3–5 and Algorithm 3](https://arxiv.org/html/2401.16251v3).

I found no restriction requiring \(\lambda T\) to be an integer. I found no minimum number of local steps, minimum participation probability, minimum number of communication rounds, or upper restriction excluding \(q=1\).

The paper discusses choosing a finite list of Rényi orders in practice. This does not exclude order 49.

### 1.3. Modelling choices

| Modelling choice | Verdict | Reason |
|---|---|---|
| Record addition or removal | **MATCHES THE PAPER** | Equation (6) and the local adjacent datasets in Section 5. |
| Target record present in the first dataset | **MATCHES THE PAPER** | This orientation directly tests the displayed personalized privacy inequality. |
| Client selection by independent Bernoulli variables | **MATCHES THE PAPER** | Stage 1, Algorithms 1 and 3, and the client sampling definition. |
| Independently repeated selection across rounds | **MATCHES THE PAPER** | The sampling procedure runs anew in each round. The one-round example needs no assumption across rounds. |
| The server knows whether the target client participated | **MATCHES THE PAPER** | The server selects clients and receives their individual updates. |
| Outside observer receives the selection indicator and individual updates | **DIFFERS** | The Type II observation is the global model. |
| Linear loss, constant unit gradient | **MATCHES THE PAPER** | The gradient is clipped at one. No excluded loss hypothesis was found. |
| One-dimensional model | **MATCHES THE PAPER** | No minimum model dimension is imposed. |
| \(T=\tau=q=\sigma=L=1\) | **MATCHES THE PAPER** | All are permitted values. |
| \(\lambda=1/100,\ \delta=10^{-5}\) | **MATCHES THE PAPER** | Both values are within the stated ranges. |
| Fixed public normalization of the noisy sum | **MATCHES THE PAPER** | This is covered by the Gaussian query in Section 5, followed by data-independent scaling. |
| Fixed public normalization as a literal reading of Algorithm 3 | **DIFFERS** | Line 14 divides by the realized local batch size. |
| Division by the realized local batch size | **MATCHES THE PAPER** | Algorithm 3, line 14. |
| Taking \(\eta=1\) | **MATCHES THE PAPER** | This also removes any ambiguity from the two occurrences of the learning rate in the local update. |
| Treating \(\lambda T\) as a deterministic participation count | **DIFFERS** | The stated sampling scheme is Poisson. |
| Using the minimum over all real orders at \(q=1\) | **MATCHES THE PAPER** | Section 3 discusses real orders. The Gaussian formula at \(q=1\) is valid for them. |
| Using a particular finite list of orders in the experiments | **CANNOT TELL** | I did not independently inspect the executable implementation or experiment configuration. |
| Empty global communication round | **MATCHES THE PAPER** for the one-round server event | The proof includes a data-independent empty selection branch. The event used below excludes this branch. |
| Empty local batch when \(q<1\) | **CANNOT TELL** for literal Algorithm 3 | The displayed divisor requires a convention. The main counterexample has no empty local batch. |

One small indexing issue in the definition of the adjacent federated dataset does not affect the example. Choosing the first record of the first client makes the indices agree.

### 1.4. The exact one-round counterexample

Let

\[
\lambda=\frac1{100},\quad
T=\tau=q=\sigma=L=1,\quad
\delta=10^{-5}.
\]

Take a local Gaussian query whose value changes by one when the target is removed. Use a fixed public normalization.

Let \(B\) be the client participation indicator.

The server's pair of distributions is

\[
P=.99\delta_\bot+.01N(1,1),
\qquad
Q=.99\delta_\bot+.01N(0,1),
\]

where the null symbol is disjoint from the real line.

The Gaussian part is exactly attainable using a linear loss. Other clients can have arbitrary independent updates. The server can discard them.

At order 49, the printed guarantee gives

\[
\begin{aligned}
\widehat\varepsilon
&\le \frac{49}{200}+\frac{\log 100000}{48}\\
&=0.48485261385354642541854077652962127162511473839883\ldots.
\end{aligned}
\]

The exact removal divergence is

\[
H_\varepsilon(P\Vert Q)
=
\frac1{100}\left[
\Phi(1/2-\varepsilon)
-e^\varepsilon\Phi(-1/2-\varepsilon)
\right].
\]

At the order-49 value it is

\[
0.0024239961401384735504281491027410593003876649225961
\ldots.
\]

The ratio to the requested \(\delta\) is approximately \(242.399614\).

At the rounded value \(0.4849\), I obtained

\[
0.0024238712113573775775148910648221479789765919871940
\ldots.
\]

The real-order minimum is

\[
0.48485259121880812075673688689048015276543772651458
\ldots.
\]

Its exact divergence is approximately \(0.002423996199813397\).

All three evaluations violate the stated privacy inequality.

### 1.5. A short complete proof for Lean

**Theorem M2A.** Let \(\bot\) be a separate point. Define probability measures on \(\{\bot\}\sqcup\mathbb R\) by

\[
P=\frac{99}{100}\delta_\bot+\frac1{100}N(1,1),
\qquad
Q=\frac{99}{100}\delta_\bot+\frac1{100}N(0,1).
\]

Put

\[
e_{49}=\frac{49}{200}+\frac{\log(100000)}{48}.
\]

Then

\[
e_{49}<\frac12
\quad\text{and}\quad
H_{e_{49}}(P\Vert Q)>\frac1{100000}.
\]

**Proof.**

The positive exponential series gives

\[
e^{12}>
\sum_{j=0}^{16}\frac{12^j}{j!}>100000.
\]

Consequently,

\[
e_{49}<\frac{49}{200}+\frac{12}{48}
=\frac{99}{200}<\frac12.
\]

Consider the measurable event \(A=[3/2,2]\) on the real branch.

The likelihood ratio on that branch is \(e^{x-1/2}\). On \(A\), it is at least \(e\). Hence

\[
P(A)-e^{1/2}Q(A)
\ge (1-e^{-1/2})P(A).
\]

Since \(e^{1/2}>3/2\), the first factor exceeds \(1/3\).

For \(x\in[3/2,2]\),

\[
\frac{1}{\sqrt{2\pi}}e^{-(x-1)^2/2}
\ge \frac{e^{-1/2}}{\sqrt{2\pi}}
>\frac16.
\]

The last inequality follows from \(e^{1/2}<2\) and \(\sqrt{2\pi}<3\).

Therefore

\[
P(A)>\frac1{100}\frac12\frac16=\frac1{1200}.
\]

It follows that

\[
H_{e_{49}}(P\Vert Q)
\ge P(A)-e^{1/2}Q(A)
>\frac1{3600}>\frac1{100000}.
\]

This proves the claim. \(\square\)

This statement requires no evaluation of the Gaussian CDF. It requires one density lower bound on a compact interval.

### 1.6. Algorithm 3 and its realized batch divisor

The noisy Gaussian sum and the output of line 14 in Algorithm 3 are different experiments under removal adjacency.

For the construction in the note, take \(n\) records, one target gradient equal to one and the other gradients zero. With \(q=1\) and \(\eta=1\), use the sign of the uploaded update that makes the gradient positive.

The selected-client laws are

\[
P_n=N(1/n,1/n^2),
\qquad
Q_n=N(0,1/(n-1)^2).
\]

For the event that the client participated and \(nX>c\),

\[
P(A)-e^\varepsilon Q(A)
=
\lambda
\left[
\Phi(1-c)-e^\varepsilon
\Phi\left(-c\frac{n-1}{n}\right)
\right].
\]

I independently obtained the following numbers at \(e_{49}\).

| \(n\) | Threshold \(c\) | Event discrepancy | Exact divergence using the optimal interval |
|---:|---:|---:|---:|
| 2 | 0.35 | 0.000429849339 | 0.001493950226 |
| 10 | 1 | 0.002010982015 | 0.002012566751 |
| 100 | 1 | 0.002384049820 | 0.002384520538 |

The optimal event is an interval. The two Gaussian variances differ.

There is an even simpler example for the literal algorithm. It uses two nonzero gradients. It avoids the expression for clipping a zero gradient.

**Theorem M2B.** Take the same parameters as M2A. Let the selected client contain two records, both with constant gradient one. Remove the first record in the adjacent dataset. Apply Algorithm 3 with \(\eta=1\).

The server's output on participation has laws

\[
P_2=N(1,1/4),
\qquad
Q_2=N(1,1).
\]

Then the event

\[
A=\{\text{client selected},\ |X-1|\le 1/2\}
\]

violates the claimed guarantee.

**Proof.**

Write \(\kappa=1/\sqrt{2\pi}\).

The selected-client probabilities of this event are

\[
2\kappa\int_0^1e^{-x^2/2}\,dx
\quad\text{and}\quad
2\kappa\int_0^{1/2}e^{-x^2/2}\,dx.
\]

Use

\[
e^{-x^2/2}\ge1-x^2/2
\quad\text{and}\quad e^{-x^2/2}\le1.
\]

These give the respective bounds \(2\kappa(5/6)\) and \(2\kappa(1/2)\).

The exponential series gives \(e^{1/2}<33/20\). Also \(\kappa>1/3\).

Thus

\[
\begin{aligned}
P(A)-e^{e_{49}}Q(A)
&>\frac{2\kappa}{100}
\left(\frac56-\frac{33}{40}\right)\\
&=\frac{2\kappa}{12000}\\
&>\frac1{18000}>\frac1{100000}.
\end{aligned}
\]

The continuous Gaussian noise makes the inclusion of the interval endpoints immaterial. \(\square\)

The exact event discrepancy is approximately \(0.000608440608272\).

This second construction exposes an additional normalization issue. The means of the two uploaded gradients are identical. The two variances still reveal the sample count.

I also checked a case where the realized divisor is retained and the local RDP bound is valid at the order used to contradict the server calculation.

Take \(n=200\), target gradient one, and all 199 other gradients \(0.4\). Apply the common affine transformation \(Y=200(X-0.4)\).

The selected-client laws become

\[
P=N(0.6,1),\qquad Q=N(0,(200/199)^2).
\]

The two order-49 Rényi divergences are approximately \(5.90574\) and \(17.08245\). Both are below the local Gaussian bound \(24.5\).

The event \(Y>0.6\), restricted to participation, gives discrepancy \(0.00053005720736\).

The random participation problem therefore persists with a valid local order-49 bound in this example.

### 1.7. Other parameters

I recomputed the full-participation-inside-client cases using 75 decimal digits of working precision.

For \(q=1\), let

\[
G(\varepsilon,s)
=
\Phi\left(\frac{\sqrt s}{2}-\frac{\varepsilon}{\sqrt s}\right)
-
e^\varepsilon
\Phi\left(-\frac{\sqrt s}{2}-\frac{\varepsilon}{\sqrt s}\right),
\]

with \(G(\varepsilon,0)=0\) for \(\varepsilon\ge0\).

For linear gradients and a fixed public normalization, a participating round produces a Gaussian shift with squared standardized length \(\tau/\sigma^2\).

The exact server divergence is

\[
\sum_{k=0}^{T}
\binom Tk\lambda^k(1-\lambda)^{T-k}
G\left(\varepsilon,\frac{k\tau}{\sigma^2}\right).
\]

The local updates observed by the server suffice to attain this expression. With constant gradients, accumulating the \(\tau\) Gaussian steps retains the full likelihood ratio.

| \(\lambda,T,\tau,\sigma\) | \(q\) | \(\delta\) | Printed integer-order minimum | Actual divergence | Verdict for all three arXiv versions |
|---|---:|---:|---:|---:|---|
| \(0.01,1,1,1\) | 1 | \(10^{-5}\) | 0.484852614 | 0.00242399614 | CONFIRMED AS PRINTED FAILS |
| \(0.5,20,5,1\) | 1 | \(10^{-5}\) | 61.51292546 | 0.000112496641 | CONFIRMED AS PRINTED FAILS |
| \(0.1,20,5,1\) | 1 | \(10^{-5}\) | 20.75646273 | 0.003207570416 | CONFIRMED AS PRINTED FAILS |
| \(0.1,20,5,1\) | 0.6 | \(10^{-5}\) | 14.60128224 | 0.0001690133 to 0.0001690585 | CONFIRMED AS PRINTED FAILS for the Section 5 mechanism |
| \(0.01,100,50,10\) | 1 | \(10^{-5}\) | 3.644703638 | 0.000472737377 | CONFIRMED AS PRINTED FAILS |
| \(0.01,1,1,1\) | 0.1 | \(10^{-5}\) | 0.461347058 | 0.000024554891 | CONFIRMED AS PRINTED FAILS for the Section 5 mechanism |
| \(0.5,20,5,1\) | 1 | \(10^{-3}\) | 56.90775528 | 0.000529120187 | NOT CONFIRMED at integer orders |

For the \(q<1\) examples, I used a fixed common scaling of the noisy sum. Recomputing an expected batch size separately on adjacent datasets would change the experiment.

For the \(q=0.6\) example, I also established a lower bound using a single explicit family of events. Conditional on \(n\) participations, put \(s=5n\). The sum of the signed noisy updates has laws

\[
\operatorname{Bin}(s,0.6)+N(0,s),
\qquad N(0,s).
\]

Use the threshold \(0.3s+14.61/0.6\). Keep the count branches with positive discrepancy. Rational bounds on the normal tails give total discrepancy greater than \(0.00007390\) at \(\varepsilon=14.61\).

That lower bound alone proves the violation.

### 1.8. Figure 5

The Figure 5 caption specifies \(T=20,\tau=5,\lambda=0.5,\sigma=1,\delta=10^{-3}\). I considered its \(q=1\) endpoint. [v3, §6.1](https://arxiv.org/html/2401.16251v3).

For integer orders, the minimum occurs at \(\alpha=2\). The divergence is \(0.000529120187\). I also bounded it above by \(0.000701\) using rational Gaussian tail calculations.

For real orders,

\[
\widehat\varepsilon
=
25+2\sqrt{25\log1000}
=
51.28260884878465989315\ldots.
\]

The exact divergence is

\[
0.00289555057324378341218\ldots.
\]

A direct certificate avoids optimizing over real orders.

Order \(3/2\) gives

\[
\widehat\varepsilon
\le37.5+2\log1000<51.5.
\]

Let \(L\) be the server privacy loss. Conditional on \(N=n\) under the dataset with the target,

\[
L\sim N(5n/2,5n).
\]

Use the event \(L>52.5\). Its discrepancy at \(51.5\) is at least

\[
(1-e^{-1})\Pr_P(L>52.5).
\]

I bounded this quantity below by \(0.00158115\) using the finite binomial average and rational bounds on the normal CDF.

Thus the real-order interpretation fails at these parameters.

This conclusion concerns the analytic server formula. The caption alone does not identify the accountant or order list used to generate the figure.

### 1.9. Where the proof fails

All three versions contain the Type I equality in Section 5.1.

It identifies the total Rényi divergence with the expected count of participations multiplied by the local divergence.

Section 5.2.2 establishes a mixture-of-moments bound for global aggregation. The end of Section 5.2.3 invokes adaptive RDP composition.

I found no displayed derivation that justifies the distinct Type I equality.

In particular, I found no explicit zCDP argument. The paper uses RDP.

The problematic mathematical operation can be identified exactly.

Suppose a selected client has an exact order-\(\alpha\) divergence \(r>0\). Put \(a=(\alpha-1)r\).

For one public participation bit, the Rényi moment is

\[
(1-\lambda)+\lambda e^a.
\]

Its divergence is

\[
\frac{\log(1-\lambda+\lambda e^a)}{\alpha-1}.
\]

Strict convexity of the exponential gives

\[
1-\lambda+\lambda e^a>e^{\lambda a}
\]

whenever \(0<\lambda<1\). Therefore

\[
\frac{\log(1-\lambda+\lambda e^a)}{\alpha-1}
>\lambda r.
\]

For \(T\) independent rounds, the logarithm of the moment is multiplied by \(T\).

Equivalently, conditional on the realized count \(N\), the relevant moment is \(e^{aN}\). Averaging yields \(\mathbb E e^{aN}\). The printed expression corresponds to \(e^{a\mathbb E N}\).

The latter is strictly smaller for a nonconstant count.

The equality in the paper's Type I display and its use in equation (8) are the precise locations of the problem.

The adaptive composition theorem is valid. Its assumptions require a suitable conditional privacy bound for each composed operation.

### 1.10. Smallest change and complete proof

**Theorem M2C.** Fix \(\alpha>1\). Suppose that, for every possible preceding transcript, a selected target client releases an update satisfying order-\(\alpha\) RDP with parameter \(r_\alpha\) in both directions.

Suppose client selection is independent of the data and has conditional probability \(\lambda\) in every round. When the client is absent, its contribution to the server's observation is independent of the target record. Given the preceding transcript, other clients' observations carry no further information about that record conditional on the target client's update and the selection outcomes.

Then the entire \(T\)-round server transcript satisfies order-\(\alpha\) RDP with parameter

\[
\boxed{
R_\alpha=
\frac{T}{\alpha-1}
\log\left(1-\lambda+
\lambda e^{(\alpha-1)r_\alpha}\right).
}
\]

For \(0<\delta<1\), it satisfies

\[
\left(
\inf_{\alpha>1}
\left[R_\alpha+
\frac{\log(1/\delta)}{\alpha-1}\right],
\delta
\right)\text{-DP}
\]

over the orders for which the local bound is established.

**Proof.**

Fix a history and let \(P_1,Q_1\) be the selected-client conditional laws.

Let \(R_0\) be the common conditional law on nonparticipation.

The tagged pair is

\[
P=(1-\lambda)\delta_0\otimes R_0+
\lambda\delta_1\otimes P_1,
\]

\[
Q=(1-\lambda)\delta_0\otimes R_0+
\lambda\delta_1\otimes Q_1.
\]

The likelihood ratio is one on the first branch. It is \(dP_1/dQ_1\) on the second branch. Hence

\[
\int \left(\frac{dP}{dQ}\right)^\alpha dQ
=
1-\lambda+\lambda
\int\left(\frac{dP_1}{dQ_1}\right)^\alpha dQ_1
\le 1-\lambda+\lambda e^{(\alpha-1)r_\alpha}.
\]

The same calculation holds in reverse.

Any other observations allowed by the assumptions are post-processing of this tagged experiment.

For the full transcript, write its likelihood ratio as the product of the successive conditional likelihood ratios. Apply conditional expectation to the final factor. Its conditional \(\alpha\)-moment is bounded by the expression just obtained, uniformly in previous histories.

Repeat for all \(T\) factors. This bounds the full moment by

\[
(1-\lambda+\lambda e^{(\alpha-1)r_\alpha})^T.
\]

Taking its logarithm proves the RDP statement.

For completeness, let \(L=\log(dP/dQ)\) under \(P\). Then

\[
\mathbb E_P e^{(\alpha-1)L}
\le e^{(\alpha-1)R_\alpha}.
\]

Markov's inequality gives

\[
\Pr_P\left[
L>R_\alpha+\frac{\log(1/\delta)}{\alpha-1}
\right]\le\delta.
\]

Splitting any measurable event according to this threshold proves the DP inequality. Reversing the inputs proves its other direction. Taking the infimum follows by continuity of hockey-stick divergence in \(\varepsilon\). \(\square\)

The smallest textual change to the server formula is to use the same logarithmic expression already displayed for Type II.

That repair assumes that the local bound applies to the actual local release.

### 1.11. Fixed participation count

Suppose instead that the schedule is drawn independently of the data and has exactly \(m=\lambda T\) participations almost surely.

Condition on the schedule. Each active round contributes at most \(r_\alpha\). Each inactive round contributes zero.

The conditional moment is therefore at most \(e^{(\alpha-1)mr_\alpha}\). Averaging over schedules leaves the same upper bound.

Thus \(mr_\alpha\) is valid, including when the server observes the schedule.

This argument requires a valid local RDP bound.

For the primary one-round example, the fixed-count interpretation is unavailable because \(\lambda T=0.01\).

For the other full-record-sampling examples, I obtained the following fixed-count divergences at the printed integer-order bounds.

| \(\lambda,T,\tau,\sigma,\delta\) | Exact fixed-count divergence |
|---|---:|
| \(0.5,20,5,1,10^{-3}\) | \(1.90919\cdot10^{-6}\) |
| \(0.5,20,5,1,10^{-5}\) | \(6.85151\cdot10^{-8}\) |
| \(0.1,20,5,1,10^{-5}\) | \(1.17437\cdot10^{-7}\) |
| \(0.01,100,50,10,10^{-5}\) | \(9.52984\cdot10^{-8}\) |

### 1.12. Which statements survive

| Statement | Finding |
|---|---|
| RDP-to-DP conversion | Valid. |
| Adaptive RDP composition | Valid. |
| Post-processing by averaging, given a valid joint guarantee | Valid. |
| Local Poisson-sampled Gaussian bound with a fixed sensitivity query and fixed noise scale | Valid under its stated order and sensitivity hypotheses. |
| Conditional local analysis with nonuniform record probabilities | Valid by conditioning on the other record selections. Their probabilities must remain unchanged across the adjacent datasets. |
| Enhanced two-stage amplification, typeset Lemma 6 and HTML Lemma 2 | Valid as a conditional implication from an actual local RDP guarantee. |
| Type II composition bound | Valid under that same local premise. |
| Type I with fixed participation count | Valid under the local premise. |
| Type I with \(\lambda=1\) | Valid under the local premise. |
| Numerical local Gaussian bound applied directly to the realized divisor in Algorithm 3 | The proof does not establish this application. The two-record variance example gives a separate failure. |
| Privacy parameters produced by the fitted inverse function | I did not verify these as certified bounds. |
| Reported utility results | No demonstrated effect from the Type I discrepancy. |

There is also a normalization issue in the local mixture calculation in Section 5.2.1. The displayed restricted sums use weights defined for entire indicator vectors. Conditional sums require normalized probabilities of the other indicators.

The direct derivation is short. Let \(C\) denote the indicators of all other records, with common law \(\nu\). For the fixed-scale Gaussian query, condition on \(C=c\). The target-present distribution is

\[
(1-q)Q_c+qP_c,
\]

and the target-absent distribution is \(Q_c\).

Conditionally, \(P_c,Q_c\) are equally noisy Gaussian releases with means differing by at most one. The usual Gaussian mixture bound therefore applies. Averaging over the common law preserves the upper bound.

The realized divisor can change the Gaussian scale across adjacent datasets. This breaks the equal-noise argument.

For example, take the two equal gradients from M2B, set \(\lambda=1\), and increase \(\sigma\) to 10. The order-49 printed calculation again gives an epsilon below \(1/2\). After centering and scaling, the two normal variances have the same ratio as in M2B. Its event again violates the guarantee.

Thus fixing client participation alone cannot justify the realized-divisor implementation.

### 1.13. Experiments and prior reporting

The v3 experimental table gives full client participation for Heart-Disease. It gives participation probability \(0.5\) for MNIST, CIFAR10, and SNLI. [Section 7](https://arxiv.org/html/2401.16251v3).

The note reports that the public accountant uses the logarithmic formula. I read the [Zenodo artifact description](https://zenodo.org/records/11046430). I did not download its archive. I did not independently inspect the repository code, because the requested external-request restrictions excluded requests containing the project name.

Consequently, the code observation remains a statement from the supplied note.

I found no evidence establishing that the reported experiments used the incompatible server expression. I also cannot certify that every experimental privacy parameter used a compatible local normalization.

I searched for corrections, errata, discussions of the Type I bound, and later analyses of the two-stage amplification formula. I inspected the citation titles listed on the [publication record](https://www.researchgate.net/publication/386597481_Cross-silo_Federated_Learning_with_Record-level_Personalized_Differential_Privacy). I checked relevant passages in citing works including [2505.13655](https://arxiv.org/pdf/2505.13655) and [2511.19015](https://arxiv.org/pdf/2511.19015).

I found no report of this particular discrepancy.

**Prior-art verdict for the counterexample: NOT FOUND.**

### 1.14. Public-note wording

> In arXiv:2401.16251v3, Section 5.1, equation (8), note (2), the server privacy parameter is calculated using \(\lambda T\rho^\tau\). Under the Poisson client-selection procedure described in Section 4.1, the inequality as printed fails for \(\lambda=0.01\), \(T=\tau=q=\sigma=L=1\), and \(\delta=10^{-5}\). Order 49 gives \(\varepsilon\le0.484853\). A one-dimensional Gaussian update with a unit change in its mean has server hockey-stick divergence greater than \(0.00242\) at this privacy level. The server observes whether the client participates. Under a valid conditional local RDP guarantee, the logarithmic expression given for the other observation model also provides a valid server bound. An exactly fixed participation count permits the linear composition formula. This calculation concerns the stated analytic guarantee. It establishes no effect on the reported experimental results. The ACM publication was not compared.

## 2. M1. Exact patient privacy for arbitrary participation schedules

### 2.1. Complete statement

Let \(E\) be a nontrivial finite-dimensional real inner product space. Equip it with its Borel measurable structure.

Let \(T\) be a nonnegative integer, \(u\in[0,1]\), and \(\sigma>0\).

Let \(S\) be a random subset of \(\{1,\ldots,T\}\). Its law \(\pi\) is shared by both adjacent datasets. Draw the schedule independently of all data, patient sampling coins, and Gaussian noise.

At each active step, sample every patient independently with probability \(u\). Use fresh patient sampling coins at each step. Add independent Gaussian noise \(N(0,\sigma^2I_E)\) at every step, including inactive steps.

For each patient \(i\), let

\[
g_{t,i}:E^{t-1}\longrightarrow E
\]

be Borel measurable, with

\[
\|g_{t,i}(y)\|\le1
\]

for every history \(y\).

The same rule applies to each common patient under both inputs. A change in the protected record cannot directly change another patient's gradient at a fixed history.

The observation is the complete trajectory of noisy sums. The schedule and patient sampling indicators are hidden.

The adjacent datasets differ by removing a single target patient. The hospital continues to exist under both inputs.

Define

\[
P_u=(1-u)N(0,\sigma^2)+uN(1,\sigma^2),
\qquad Q=N(0,\sigma^2).
\]

For \(n\ge0\), define

\[
d_n^-(\varepsilon)
=
H_\varepsilon(P_u^{\otimes n}\Vert Q^{\otimes n}),
\]

\[
d_n^+(\varepsilon)
=
H_\varepsilon(Q^{\otimes n}\Vert P_u^{\otimes n}).
\]

The superscripts denote removal and addition, respectively.

Then, for every \(\varepsilon\ge0\),

\[
\boxed{
\sup_{K,g,i_0}H_\varepsilon(\mathcal P_{K,g}\Vert\mathcal Q_{K,g})
=
\mathbb E_\pi d_{|S|}^-(\varepsilon).
}
\]

The analogous statement in the addition direction is

\[
\boxed{
\sup_{K,g,i_0}H_\varepsilon(\mathcal Q_{K,g}\Vert\mathcal P_{K,g})
=
\mathbb E_\pi d_{|S|}^+(\varepsilon).
}
\]

The supremum ranges over all finite positive hospital sizes, all targets, and all admissible adaptive gradient families.

The two-sided privacy profile is

\[
\boxed{
D_S(\varepsilon)=
\mathbb E_\pi d_{|S|}^-(\varepsilon).
}
\]

The same lower-bound sequence works simultaneously for both directions and all fixed privacy levels.

The theorem holds separately in every positive finite dimension.

### 2.2. The required public-coin lemma

For probability measures \(P,Q\), write

\[
H_\varepsilon(P\Vert Q)
=\sup_A(P(A)-e^\varepsilon Q(A)).
\]

Define domination by comparison of this quantity for every real \(\varepsilon\).

**Lemma.** Let \(C\) be a finite set of public coin outcomes. Let \(\pi\) be a probability distribution on \(C\).

For every \(c\in C\), suppose that the directed pair of conditional kernels at step \(t\), given any preceding transcript \(y\), is dominated by a fixed pair \((P_{c,t},Q_{c,t})\).

Then

\[
\begin{aligned}
&H_\varepsilon\left(
\sum_c\pi_c\delta_c\otimes\operatorname{Run}(K_c)
\ \middle\Vert\
\sum_c\pi_c\delta_c\otimes\operatorname{Run}(K'_c)
\right)\\
&\qquad\le
\sum_c\pi_c
H_\varepsilon\left(
\bigotimes_t P_{c,t}
\ \middle\Vert\
\bigotimes_t Q_{c,t}
\right).
\end{aligned}
\]

The left side equals the average of the conditional transcript divergences.

Discarding the public coin preserves the displayed upper bound.

**Proof.**

A measurable event in the tagged space has measurable sections \(A_c\). Its discrepancy is

\[
\sum_c\pi_c
\left[
\operatorname{Run}(K_c)(A_c)
-e^\varepsilon\operatorname{Run}(K'_c)(A_c)
\right].
\]

Each term is bounded by its conditional hockey-stick divergence.

For the reverse inequality, choose a maximizing event in each branch using the positive part of the signed measure. Alternatively, choose an arbitrarily close approximation in each branch. The finite union of the tagged events is measurable.

This proves the average identity.

For each fixed coin outcome, apply adaptive composition of dominating pairs. Its hypothesis holds at every history. The result is the corresponding product bound.

Finally, projection onto the transcript is post-processing. \(\square\)

The external composition theorem is indeed [Theorem 10 of 2106.08567](https://arxiv.org/pdf/2106.08567), restated there as Theorem 27. Its footnote requires uniform domination over the preceding output.

The existing Lean theorem `dominates_adaptiveRun` has the required history quantifier.

The existing `hockeyStick_bind_le` takes a **common scalar upper bound** for all mixture branches. Its statement alone does not give the weighted average appearing here.

The additional Lean result is the finite tagged-mixture identity, together with the corresponding weighted inequality after projection. The general adaptive composition theorem already exists.

### 2.3. Proof of the upper bound

Fix the participation schedule \(s\).

At an active step, condition on a common previous transcript and the mask of the other patients. Let \(a\) be their resulting sum. Let \(v\) be the target gradient, with \(\|v\|\le1\).

The conditional laws are

\[
(1-u)N(a,\sigma^2I)+uN(a+v,\sigma^2I)
\]

and

\[
N(a,\sigma^2I).
\]

They are post-processing of \(P_u,Q\).

An explicit kernel takes a scalar \(X\) and releases

\[
a+vX+Z',
\]

where

\[
Z'\sim N(0,\sigma^2(I-vv^\top))
\]

is independent.

The covariance matrix is positive semidefinite because \(\|v\|\le1\).

Under \(Q\), this gives the required centered conditional normal distribution. Under the shifted branch of \(P_u\), it adds mean \(v\).

The same kernel works in reverse.

Averaging over the other patients' common mask gives domination of the active step. This is the content of `dominates_sampledStep_remove` and `dominates_sampledStep_add`.

At an inactive step the two laws coincide.

For fixed \(s\), apply `dominates_adaptiveRun` with the scalar distribution pair at active steps and identical noise distributions at inactive steps.

The inactive coordinates of the dominating experiment can be removed. Its divergence is exactly \(d_{|s|}^\pm(\varepsilon)\).

The public-coin lemma gives the average upper bound. The actual observer can discard the revealed schedule.

For \(\varepsilon\ge0\), the project's `remove_dominates_add_pipeline` gives

\[
d_n^+(\varepsilon)\le d_n^-(\varepsilon).
\]

The theorem `dpsgd_one_direction` combines the directed bounds and this comparison.

Averaging proves the two-sided upper bound. \(\square\)

This argument allows adaptive gradients. The conditioning is on a common history in the two input experiments. It does not equate the distributions of those histories.

### 2.4. Complete lower-bound proof in one dimension

The orthogonal construction in the note works in dimension at least two. The scalar construction establishes the exact dimension-independent statement.

Assume \(u>0\). The case \(u=0\) is immediate.

Fix a unit vector \(e\in E\). Use target gradient \(e\). Give each of \(n\) other patients the constant gradient

\[
n^{-3/4}e.
\]

Project every released vector onto \(e\).

At an active step, the co-patient contribution is

\[
A_n=n^{-3/4}\operatorname{Bin}(n,u).
\]

Its mean is

\[
m_n=un^{1/4},
\]

and

\[
\operatorname{Var}(A_n)=u(1-u)n^{-1/2}.
\]

Consequently,

\[
\mathbb E|A_n-m_n|
\le \sqrt{u(1-u)}n^{-1/4}.
\]

Two normals with common standard deviation \(\sigma\) and mean difference \(a\) have TV distance at most

\[
\frac{|a|}{\sigma\sqrt{2\pi}}.
\]

This follows by integrating the normal density between the two midpoint thresholds.

Replace \(A_n\) by \(m_n\) at each active step. Averaging over \(A_n\) bounds the resulting one-step TV error by

\[
b_n=\frac{\sqrt{u(1-u)}}{\sigma\sqrt{2\pi}}n^{-1/4}.
\]

The additional Bernoulli target contribution is common to this comparison and leaves the bound unchanged.

Conditionally on the schedule, the step distributions are independent for these constant gradients.

The TV distance between two products is at most the sum of the coordinate TV distances. This follows by changing one coordinate at a time and using the triangle inequality.

The error for the entire trajectory is therefore at most \(Tb_n\), under either input. Averaging over schedules preserves this bound.

For the resulting experiment with deterministic active offset \(m_n\), classify step \(t\) as active exactly when

\[
X_t>m_n/2.
\]

At an inactive step, the false-positive probability is

\[
\Phi(-m_n/(2\sigma)).
\]

At an active step, the target contribution is nonnegative. The false-negative probability is at most the same quantity.

By the union bound, the probability of any erroneous decision is at most

\[
T\Phi(-m_n/(2\sigma)).
\]

On each recovered active coordinate, subtract \(m_n\). Replace all recovered inactive coordinates by the null symbol.

When every decision is correct, the decoded experiment equals the tagged product experiment for the true schedule.

Thus, under both inputs, the decoded laws are within TV distance

\[
r_n=T\left[
b_n+\Phi(-m_n/(2\sigma))
\right]
\]

of the desired tagged laws.

For any probability measures \(P,Q,P',Q'\),

\[
H_\varepsilon(P'\Vert Q')
\ge
H_\varepsilon(P\Vert Q)
-\operatorname{TV}(P,P')
-e^\varepsilon\operatorname{TV}(Q,Q').
\]

Apply this with the tagged ideal experiment and its decoded approximation.

The decoded experiment is post-processing of the actual noisy sums. Hence the actual removal divergence is at least

\[
\mathbb E d_{|S|}^-(\varepsilon)
-(1+e^\varepsilon)r_n.
\]

The corresponding addition bound follows by interchanging the two inputs.

Since \(m_n\to\infty\) and \(b_n\to0\), the error tends to zero.

The upper and lower bounds prove the exact suprema. \(\square\)

### 2.5. Finite attainment

For the hidden-schedule model with the gradient rules in Section 2.1, there is a stronger conclusion than the note establishes.

Assume \(u>0,\sigma>0\), finite hospital size, and finite \(\varepsilon>0\).

If the schedule law gives positive probability to two different schedules, the removal supremum is **strictly unattainable**.

Here is a proof.

Under the target-absent law, condition on any fixed realization of all co-patient masks that has positive probability under every schedule. Taking all co-patients sampled whenever active works for \(u>0\).

For a schedule \(s\), write the target-absent output recursively as

\[
Y_t=a_{s,t}(Y_{<t})+\sigma Z_t.
\]

At an active time, \(a_{s,t}\) is the sum of the common gradients. At an inactive time, it is zero.

All these transcript laws have positive Lebesgue densities everywhere because \(\sigma>0\).

Let \(v_t\) denote the target gradient at the current history.

Introduce independent standard normal auxiliary variables \(\xi_t\). At an active time define

\[
X_t=
\langle v_t,Y_t-a_{s,t}\rangle
+\sigma\sqrt{1-\|v_t\|^2}\xi_t.
\]

At each active time, conditional on the past, \(X_t\sim N(0,\sigma^2)\). The tilted scalar likelihood factor

\[
R_t=1-u+u\exp((X_t-1/2)/\sigma^2)
\]

produces the correct target-present output distribution after the auxiliaries are forgotten.

The ideal likelihood ratio for schedule \(s\) is

\[
R_s=\prod_{t\in s}R_t.
\]

The same active-coordinate formula can be defined at every time using the sum of the common gradients that would be present on activation. This gives common measurable factors on the auxiliary transcript space.

Under a reference law with all those active sums present, the scalar variables \(X_t\) are independent centered normals. Every schedule's augmented reference law is equivalent to this law, by positivity of its conditional Gaussian densities.

For two distinct schedules \(s,s'\), the factors have support

\[
(1-u,\infty)
\]

or \((0,\infty)\) when \(u=1\).

If \(s\setminus s'\) is nonempty, choose a factor there sufficiently large. Choose all the other factors sufficiently close to one. Then

\[
R_s>e^\varepsilon>R_{s'}.
\]

If the difference is in the other direction, interchange the schedules. This event has positive probability.

The ideal maximizing test requires acceptance on the first schedule and rejection on the second. The observed transcript does not reveal the schedule. No single measurable event can implement these contradictory decisions on the common positive-measure set.

Equivalently, averaging the signed densities gives a strict loss when their signs disagree.

The same argument applies to any finite set of common masks with positive probability. Equality after forgetting the masks and schedule is impossible.

This proves strict nonattainment for removal. \(\square\)

At \(\varepsilon=0\), the empty schedule has likelihood ratio one and makes no contribution.

Two distinct nonempty schedules still give conflicting likelihood-ratio signs around one. If one is contained in the other, choose the common product slightly below one and an extra factor large enough to cross one.

The resulting attainment classification for the two-sided curve is as follows.

| Situation | Finite attainment |
|---|---|
| Deterministic schedule | Yes. One target patient suffices. |
| Schedule publicly released | Yes. One target patient suffices. |
| Random hidden schedule, \(\varepsilon>0\), at least two schedules in its support | No. The value is a least upper bound. |
| Random hidden schedule, \(\varepsilon=0\), at least two distinct nonempty schedules | No. |
| Support consisting of the empty schedule and one nonempty schedule, \(\varepsilon=0\) | Yes. The common empty branch cancels in TV. |
| \(u=0\), or no possible participation | Yes. The value is zero. |

The addition supremum has the corresponding strictness whenever the ideal addition divergence is positive and the schedules differ in relevant active coordinates. Addition can also vanish identically. For \(u<1\), its value is zero whenever

\[
\varepsilon\ge -n_{\max}\log(1-u),
\]

where \(n_{\max}\) is the largest possible participation count.

### 2.6. Why independence from the data alone is insufficient

There is a literal reading of the claim under which it fails.

Take \(T=1\), \(u=\sigma=1\), one patient, and a standard normal \(Z\).

Set the participation indicator to

\[
B=\mathbf1_{\{Z\ge0\}}.
\]

It is independent of the data and has probability \(1/2\). It shares randomness with the released noise.

The two output laws are those of \(Z+B\) and \(Z\).

At \(\varepsilon=0\), the event \(\{X\ge1\}\) gives discrepancy

\[
\frac12-\Phi(-1)=0.341344746\ldots.
\]

The proposed formula gives

\[
\frac12(2\Phi(1/2)-1)=0.191462461\ldots.
\]

This violates the proposed upper bound.

The independent sampling assumption in the project's Gaussian mechanisms excludes the example. The formal theorem needs that assumption explicitly.

### 2.7. Fresh participation and deterministic counts

For fresh hospital coins,

\[
N=|S|\sim\operatorname{Bin}(T,h).
\]

The exact patient supremum is

\[
\sum_{n=0}^T
\binom Tn h^n(1-h)^{T-n}d_n^-(\varepsilon).
\]

The tagged experiment factorizes as

\[
P^*=(1-h)\delta_\bot+hP_u,
\qquad
Q^*=(1-h)\delta_\bot+hQ.
\]

Thus the same expression is

\[
H_\varepsilon((P^*)^{\otimes T}\Vert(Q^*)^{\otimes T}).
\]

For an exactly fixed count \(m\), the answer is \(d_m^-(\varepsilon)\).

For a single participation coin shared by the entire run, the answer is \(h d_T^-(\varepsilon)\).

With different step probabilities and noise levels, the conditional product must retain those step parameters. The count alone then need not determine the answer.

### 2.8. Exact Rényi supremum

Let \(\alpha>1\) and put

\[
M_\alpha(u)=\mathbb E_Q[(dP_u/dQ)^\alpha].
\]

Then

\[
\boxed{
\sup D_\alpha(\mathcal P\Vert\mathcal Q)
=
\frac1{\alpha-1}\log\mathbb E[M_\alpha(u)^{|S|}].
}
\]

The upper bound follows from conditional RDP composition and the tagged moment identity.

For the lower bound, use the same scalar decoding sequence as for hockey-stick divergence.

Rényi divergence is lower semicontinuous under TV convergence of both probability measures. In this setting, a direct proof uses the variational representation

\[
\int \left(\frac{dP}{dQ}\right)^\alpha dQ
=
\sup_{f\ge0,\ f\text{ bounded}}
\left[
\alpha\int f\,dP
-(\alpha-1)\int f^{\alpha/(\alpha-1)}\,dQ
\right].
\]

Young's inequality gives the upper bound on the expression inside the supremum. Truncations of \((dP/dQ)^{\alpha-1}\) give equality in the limit.

For every bounded test function the expression is continuous under TV convergence. Taking the supremum proves lower semicontinuity.

Apply data processing to the decoder and take the lower limit. This proves the exact supremum.

The reverse direction uses \(M_\alpha^+=\int(dQ/dP_u)^\alpha dP_u\).

For fresh participation,

\[
R_{\mathrm{fresh}}=
\frac{T}{\alpha-1}
\log(1-h+hM_\alpha(u)).
\]

For an exact count \(m\),

\[
R_{\mathrm{fixed}}=
\frac{m}{\alpha-1}\log M_\alpha(u).
\]

The finite nonattainment argument also applies to strictly convex Rényi moments. Equality in conditional Jensen requires the ideal likelihood ratio to be measurable from the observed transcript. The conflicting schedule likelihood ratios prevent this.

### 2.9. Numerical checks

I used direct high-precision conditional integration for \(T=2\).

The following values have \(\sigma=1\).

| \(h\) | \(u\) | \(\varepsilon\) | Removal | Addition |
|---:|---:|---:|---:|---:|
| 0.5 | 0.2 | 0 | 0.0669815401493 | 0.0669815401493 |
| 0.5 | 0.2 | 0.1 | 0.0474108833432 | 0.0275769959735 |
| 0.5 | 0.2 | 0.5 | Positive | 0 |
| 1 | 0.1 | 0 | 0.0584441259616 | 0.0584441259616 |
| 1 | 0.1 | 0.1 | 0.0333398136254 | 0.0111589499033 |

These distinguish the exact directional suprema.

For \(h=u=0.2,\sigma=1,T=100,\varepsilon=2\), the independent PLD computation gave the fresh-participation bound between \(0.04428986\) and \(0.04432850\).

I also checked the orthogonal marker calculation of Section 2.2 of the note.

The quoted errors use the prior-weighted error probability

\[
(1-h)\Phi(-c/\sigma)
+
h\Pr[\operatorname{Bin}(n,u)+\sigma Z\le c].
\]

At \(n=100,c=4.7\), the full bound is \(0.00369390868708\).

At \(n=200,c=7\), it is \(3.34198994232\cdot10^{-9}\).

The maximum of the two conditional errors is a valid uniform bound, but it does not reproduce these particular numerical values. The smaller numbers use the marginal probability \(h=0.2\).

### 2.10. Is \(T=2\) enough to show the idea?

Yes.

The two-step statement already requires all the important ingredients.

* The second gradient depends on the first noisy output.
* Domination must hold for every first-step history.
* A common participation schedule can correlate the two steps.
* The tagged experiment gives an average over four possible schedules.
* The Gaussian marker construction recovers both participation decisions.
* A product TV inequality controls the approximation.

For an arbitrary law on subsets of \(\{1,2\}\), the result is

\[
(\pi_{\{1\}}+\pi_{\{2\}})d_1^-(\varepsilon)
+
\pi_{\{1,2\}}d_2^-(\varepsilon).
\]

The empty branch contributes zero.

The general \(T\) result adds finite-product and schedule bookkeeping. The adaptive composition induction is already present in the library.

## 3. M6. A counterexample to the hospital crossing conjecture

### 3.1. Complete statement

Take

\[
\boxed{
K=2,\quad T=2,\quad h=\frac12,\quad
u=1,\quad \sigma=\frac1{100}.
}
\]

Let \(W\) be the two-level count. Its probabilities on \(0,1,2\) are

\[
(1/2,0,1/2).
\]

Let \(F\sim\operatorname{Bin}(2,1/2)\). Its probabilities are

\[
(1/4,1/2,1/4).
\]

For two independent rounds, let \(P_W\) and \(P_F\) be the respective laws of the count vector plus \(N(0,\sigma^2I_2)\). Let \(Q=N(0,\sigma^2I_2)\).

Define

\[
D(\varepsilon)
=
H_\varepsilon(P_W\Vert Q)
-
H_\varepsilon(P_F\Vert Q).
\]

Then

\[
\begin{aligned}
D(2500)&<0,\\
D(7500)&>0,\\
D(22500)&<0,\\
D(27500)&>0.
\end{aligned}
\]

Consequently the two curves cross at least three times on positive privacy levels.

The experiment is attained with two patients whose gradients are constantly equal to one.

### 3.2. Complete proof

For a deterministic count vector \(v\in\{0,1,2\}^2\), write

\[
P_v=N(v,\sigma^2I_2).
\]

Let \(L_v\) be its log likelihood ratio against \(Q\).

Under \(P_v\),

\[
L_v\sim
N\left(\frac{\|v\|^2}{2\sigma^2},
\frac{\|v\|^2}{\sigma^2}\right).
\]

Since \(\sigma=1/100\),

\[
\mathbb E_{P_v} L_v=5000\|v\|^2,
\qquad
\operatorname{Var}_{P_v}L_v
=10000\|v\|^2\le80000.
\]

Let

\[
r\in\left\{\frac12,\frac32,\frac92,\frac{11}2\right\},
\qquad
\varepsilon_r=5000r.
\]

Every squared norm is an integer. Therefore its distance from \(r\) is at least \(1/2\).

Let \(V\) have any law on those nine vectors, and define

\[
P=\sum_v\Pr[V=v]P_v,
\qquad
p_r=\Pr[\|V\|^2>r].
\]

I claim that

\[
\left|H_{\varepsilon_r}(P\Vert Q)-p_r\right|<\frac1{64}.
\]

**Upper bound.**

Convexity of hockey-stick divergence in its first argument gives

\[
H_{\varepsilon_r}(P\Vert Q)
\le\sum_v\Pr[V=v]H_{\varepsilon_r}(P_v\Vert Q).
\]

For \(\|v\|^2>r\), bound each divergence by one.

For \(\|v\|^2<r\),

\[
H_{\varepsilon_r}(P_v\Vert Q)
\le\Pr_{P_v}(L_v>\varepsilon_r).
\]

Its mean is at least 2500 below the threshold. Chebyshev's inequality gives

\[
\Pr_{P_v}(L_v>\varepsilon_r)
\le\frac{80000}{2500^2}<\frac1{64}.
\]

Hence

\[
H_{\varepsilon_r}(P\Vert Q)<p_r+\frac1{64}.
\]

**Lower bound.**

Take the event

\[
A_r=
\bigcup_{\|v\|^2>r}
\{L_v>\varepsilon_r+10\}.
\]

Under \(Q\),

\[
Q(L_v>\varepsilon_r+10)
\le e^{-\varepsilon_r-10}
\]

by Markov's inequality applied to \(e^{L_v}\).

There are at most nine vectors, so

\[
e^{\varepsilon_r}Q(A_r)
\le9e^{-10}<\frac1{1000}.
\]

For any \(v\) with \(\|v\|^2>r\), its likelihood-ratio mean is at least 2500 above \(\varepsilon_r\).

Chebyshev's inequality gives

\[
P_v(A_r)\ge1-\frac{80000}{2490^2}.
\]

Therefore

\[
\begin{aligned}
H_{\varepsilon_r}(P\Vert Q)
&\ge P(A_r)-e^{\varepsilon_r}Q(A_r)\\
&\ge p_r-\frac{80000}{2490^2}-\frac1{1000}\\
&>p_r-\frac1{64}.
\end{aligned}
\]

This proves the claim.

It remains to compare four elementary probabilities. I verified them independently with exact rational arithmetic.

| \(r\) | \(\varepsilon_r\) | \(\Pr[W_1^2+W_2^2>r]\) | \(\Pr[F_1^2+F_2^2>r]\) | Difference |
|---:|---:|---:|---:|---:|
| \(1/2\) | 2500 | \(3/4\) | \(15/16\) | \(-3/16\) |
| \(3/2\) | 7500 | \(3/4\) | \(11/16\) | \(1/16\) |
| \(9/2\) | 22500 | \(1/4\) | \(5/16\) | \(-1/16\) |
| \(11/2\) | 27500 | \(1/4\) | \(1/16\) | \(3/16\) |

The combined error in each comparison is less than \(2/64=1/32\).

Every listed probability difference has absolute value at least \(1/16\). All four signs survive.

Finally, \(H_\varepsilon(P\Vert Q)\) is continuous in \(\varepsilon\). Indeed,

\[
|H_\varepsilon-H_{\varepsilon'}|
\le |e^\varepsilon-e^{\varepsilon'}|.
\]

The intermediate value theorem gives a crossing in each of the three disjoint intervals between the four test levels. \(\square\)

The project's theorem `hockeyStick_shiftMix` applies to the two-dimensional random shifts. It shows that removal dominates addition at nonnegative privacy levels. The counterexample therefore also applies to the two-sided privacy curves.

### 3.3. Why the random search missed it

The note sampled noise levels between \(0.5\) and \(5\).

The counterexample exploits the separated Gaussian components at small noise. The sampling laws produce different probabilities for several distinct squared norms of the two-step shift vector.

I also performed direct one-dimensional conditional integrations for these two-step mixtures.

For \(K=T=2,u=1,\sigma=0.1,h=0.62\), the approximate differences were

| \(\varepsilon\) | Two-level minus flat |
|---:|---:|
| 80 | \(+0.03659\) |
| 225 | \(-0.03589\) |
| 370 | \(+0.19981\) |

This additional example is numerical. The preceding rational and Chebyshev proof provides the certified counterexample.

I found no counterexample in the note's specified noise range. The unrestricted conjecture is settled by the smaller-noise construction.

## 4. M5. Reversal of the hospital TV ordering

### 4.1. Complete statement

Let

\[
K=10,\quad h=\frac1{100},\quad u=1,\quad
\sigma=2.
\]

Define

\[
Q=N(0,4),
\]

\[
P_W=\frac{99}{100}N(0,4)+\frac1{100}N(10,4),
\]

and

\[
P_F=\sum_{j=0}^{10}
\binom{10}{j}
\left(\frac1{100}\right)^j
\left(\frac{99}{100}\right)^{10-j}
N(j,4).
\]

Then

\[
\operatorname{TV}(P_W,Q)
<
\operatorname{TV}(P_F,Q),
\]

but

\[
\boxed{
\operatorname{TV}(P_W^{\otimes100},Q^{\otimes100})>0.5944
}
\]

and

\[
\boxed{
\operatorname{TV}(P_F^{\otimes100},Q^{\otimes100})<0.2909.
}
\]

The hospital worst case is attained by ten constant aligned unit gradients.

### 4.2. Proof of the one-step inequality

The existing theorem `hospital_tv_lt` applies directly.

Its assumptions are \(K\ge2\), \(0<h<1\), \(0<u\le1\), and \(\sigma>0\). All hold.

Independent high-precision evaluation gave

\[
\operatorname{TV}(P_W,Q)
=0.00987580669348447729666043790851615558\ldots,
\]

\[
\operatorname{TV}(P_F,Q)
=0.01963901789471291717540625498051844524\ldots.
\]

### 4.3. Proof of the two-level lower bound

Use the product event

\[
A=\{\max_{1\le t\le100} X_t>7\}.
\]

Write

\[
a=\Phi(7/2),\qquad b=\Phi(-3/2).
\]

Under the noise law,

\[
Q^{\otimes100}(A)=1-a^{100}.
\]

Under the two-level law,

\[
P_W^{\otimes100}(A)=
1-\left(\frac{99a+b}{100}\right)^{100}.
\]

Consequently,

\[
\operatorname{TV}(P_W^{\otimes100},Q^{\otimes100})
\ge
a^{100}-\left(\frac{99a+b}{100}\right)^{100}.
\]

The right side is decreasing in \(b\).

For \(a\ge b\), its derivative with respect to \(a\) is

\[
100a^{99}
-99\left(\frac{99a+b}{100}\right)^{99}
\ge a^{99}>0.
\]

The following rational bounds suffice.

\[
a>0.9997672,\qquad b<0.066808.
\]

Substitution gives the rational lower bound

\[
0.9997672^{100}
-
(0.99\cdot0.9997672+0.01\cdot0.066808)^{100}
>0.59441505.
\]

Thus the TV distance exceeds \(0.5944\).

For the CDF bounds, define

\[
S_n(x)=\sum_{j=0}^{n-1}
\frac{(-1)^jx^{2j+1}}{2^j j!(2j+1)}.
\]

The existing `Phi_series_alternating` gives alternating upper and lower bounds on

\[
\Phi(x)-\frac12
=
\frac1{\sqrt{2\pi}}\int_0^x e^{-z^2/2}\,dz.
\]

Use

\[
0.3989422<\frac1{\sqrt{2\pi}}<0.3989424.
\]

Squaring reduces these inequalities to rational arithmetic with

\[
3.141592<\pi<3.141593.
\]

The even partial sums give

\[
\frac12+0.3989422 S_{30}(7/2)>0.9997672,
\]

\[
\frac12+0.3989422 S_{10}(3/2)>0.933192.
\]

The second inequality and Gaussian symmetry give the required upper bound on \(b\).

I checked both partial-sum inequalities with exact fractions. \(\square\)

### 4.4. Proof of the flat upper bound

Let \(J,J'\) be independent \(\operatorname{Bin}(10,1/100)\) variables.

With \(L=dP_F/dQ\),

\[
L(x)=\mathbb E_J
\exp\left(\frac{Jx}{4}-\frac{J^2}{8}\right).
\]

Expanding the square and using the Gaussian moment-generating function gives

\[
\begin{aligned}
\mathbb E_Q L^2
&=\mathbb E_{J,J'}e^{JJ'/4}\\
&=
\sum_{j=0}^{10}
\binom{10}j
\frac{99^{10-j}}{100^{10}}
\left(\frac{99+e^{j/4}}{100}\right)^{10}.
\end{aligned}
\]

Write \(c=\mathbb E_Q L^2-1\).

The exponential series gives

\[
e^{1/4}
\le
\sum_{j=0}^{5}\frac{(1/4)^j}{j!}
+
\frac{(1/4)^6}{6!}
\frac1{1-1/28}
<1.284026.
\]

Using \(e^{j/4}\le1.284026^j\) in the finite sum gives

\[
c<
\sum_{j=0}^{10}
\binom{10}j
\frac{99^{10-j}}{100^{10}}
\left(\frac{99+1.284026^j}{100}\right)^{10}-1
<0.002919.
\]

I evaluated the last rational expression exactly. Its value is approximately \(0.002918929508\).

For the product likelihood ratio \(L_T\),

\[
\mathbb E_{Q^{\otimes T}}L_T^2=(1+c)^T.
\]

Cauchy–Schwarz gives

\[
\operatorname{TV}(P_F^{\otimes T},Q^{\otimes T})
=\frac12\mathbb E|L_T-1|
\le\frac12\sqrt{(1+c)^T-1}.
\]

Finally,

\[
(1.002919)^{100}<1+4(0.2909)^2.
\]

This is an exact rational inequality.

It follows that the flat TV distance is below \(0.2909\). \(\square\)

### 4.5. Independent numerical checks

My high-precision computations gave

\[
\chi^2(P_F\Vert Q)
=
0.00291892334500563653119595292325895291329517776034
\ldots.
\]

| Steps | Two-level event lower bound | Flat \(\chi^2\) upper bound |
|---:|---:|---:|
| 50 | 0.372112350946688 | 0.198045402997611 |
| 100 | 0.594425525260402 | 0.290856354021550 |

The independent PLD computation gave these tighter estimates for the actual TV distances at \(T=100\).

| Sampler | Numerical lower estimate | Numerical upper estimate |
|---|---:|---:|
| Two-level | 0.59462193 | 0.59467979 |
| Flat | 0.20734868 | 0.20836132 |

The elementary analytic certificate is independent of this PLD computation.

I also checked the Chernoff information examples in the note through high-precision Gaussian integration.

| \(K,h,u,\sigma\) | Two-level | Flat |
|---|---:|---:|
| \(3,0.3,0.7,0.4\) | 0.196251349615 | 0.217602344446 |
| \(3,0.3,0.7,1\) | 0.0602834660233 | 0.0487942310514 |

These agree with the note.

When the two Chernoff informations differ, the larger information gives the larger TV distance for all sufficiently large \(T\). This follows from the exponential rate of the optimal equal-prior testing error,

\[
\lim_{T\to\infty}
-\frac1T\log(1-\operatorname{TV}(P^{\otimes T},Q^{\otimes T}))
=C(P,Q).
\]

The two numerical examples do not establish a universal boundary between noise regimes.

## 5. M3. Comparing the split of a fixed sampling probability

### 5.1. Complete patient theorem

Fix \(T\ge1\), \(\sigma>0\), and

\[
0<q\le h<h'\le1.
\]

Set \(u=q/h\), \(u'=q/h'\).

Use fresh independent hospital participation coins and the patient model of M1.

Then for every \(\varepsilon\ge0\),

\[
D^-_{h',u',T}(\varepsilon)
\le
D^-_{h,u,T}(\varepsilon),
\]

and likewise for addition.

For removal the inequality is strict when \(\varepsilon>0\). It is also strict when \(\varepsilon=0\) and \(T\ge2\).

At \(T=1,\varepsilon=0\), there is equality.

The two-sided patient profile satisfies the same removal comparison.

### 5.2. Complete proof

By M1 it suffices to compare the tagged experiments.

For one step define a Markov kernel that keeps every non-null observation unchanged.

Given a null observation, replace it by an independent \(N(0,\sigma^2)\) draw with probability

\[
r=\frac{h'-h}{1-h}.
\]

Otherwise retain the null symbol.

Under the target-absent input, the new null probability is

\[
(1-h)(1-r)=1-h'.
\]

The remaining observations are pure Gaussian noise.

Under the target-present input, the probability of a shifted noisy observation remains

\[
hu=q.
\]

The probability of an unshifted real observation is

\[
h(1-u)+(1-h)r=h'-q.
\]

The output pair is therefore exactly the tagged pair with probabilities \((h',q/h')\).

Apply the kernel independently in every coordinate. Data processing gives both directed inequalities.

For strictness, write the original tagged likelihood ratio as one on the null branch and

\[
R(x)=1-u+u\exp((x-1/2)/\sigma^2)
\]

on the real branch.

Given a real output of the new kernel, the original observation could have been real or null. Both possibilities have positive probability under the target-absent law.

For a product experiment, choose one such coordinate. Let \(A\) denote the product of the other original likelihood ratios.

The two possible original likelihood ratios include \(A\) and \(AR(x)\).

When \(\varepsilon>0\), choose the other factors close to one and choose \(R(x)\) sufficiently large. Then

\[
A<e^\varepsilon<AR(x).
\]

These conditions hold on a set of positive probability.

The function \(z\mapsto(z-e^\varepsilon)_+\) has a strict conditional Jensen loss when values occur on both sides of the threshold.

This proves strict removal ordering.

When \(\varepsilon=0\) and \(T\ge2\), choose another active factor slightly below one. Then \(A<1\), and a sufficiently large \(R(x)\) gives \(AR(x)>1\).

When \(T=1,\varepsilon=0\), the null branch is exactly at the threshold. Direct calculation gives the common TV value

\[
q\left(2\Phi(1/(2\sigma))-1\right).
\]

This proves every stated case. \(\square\)

The corresponding addition inequality need not be strict. At sufficiently large epsilon, both addition divergences can vanish.

The theorem compares suprema over hospital sizes. It does not order two arbitrary fixed collections of gradients.

It also requires the specified participation law. An arbitrary schedule with a given marginal participation rate need not obey the fresh-coin comparison.

### 5.3. Independent patient computations

For \(q=0.04,T=100,\sigma=1,\varepsilon=2\), my independent PLD computation gave

| \(h\) | \(u\) | Lower estimate | Upper estimate |
|---:|---:|---:|---:|
| 0.2 | 0.2 | 0.04428986 | 0.04432850 |
| 0.5 | 0.08 | 0.00499483 | 0.00501257 |
| 1 | 0.04 | 0.00030765 | 0.00031099 |

The two-step high-precision results in Section 2.9 also verify strictness at \(\varepsilon=0\).

### 5.4. Hospital Rényi theorem

Let \(K\ge2\), \(0<q\le h<h'\le1\), and \(\sigma>0\).

Define

\[
W_h=B_hJ_h,
\]

where \(B_h\sim\operatorname{Ber}(h)\) and \(J_h\sim\operatorname{Bin}(K,q/h)\) are independent.

Let \(P_h\) be the law of \(W_h+N(0,\sigma^2)\), and let \(Q=N(0,\sigma^2)\).

For every real \(\alpha>1\) and integer \(T\ge1\),

\[
\boxed{
D_\alpha(P_{h'}^{\otimes T}\Vert Q^{\otimes T})
<
D_\alpha(P_h^{\otimes T}\Vert Q^{\otimes T}).
}
\]

The same comparison holds for removal KL divergence.

At one step,

\[
\boxed{\operatorname{TV}(P_h,Q)<\operatorname{TV}(P_{h'},Q).}
\]

### 5.5. Complete proof of the hospital theorem

Put \(r=h/h'\) and \(u=q/h\). Then \(q/h'=ru\).

Draw \(B'\sim\operatorname{Ber}(h')\), \(B\sim\operatorname{Ber}(r)\), and \(J\sim\operatorname{Bin}(K,u)\) independently.

The product \(B'BJ\) has the law of \(W_h\).

Given \(B'=1\), the comparison is between

\[
BJ\quad\text{and}\quad
F\sim\operatorname{Bin}(K,ru).
\]

The existing `hospital_convexLE` applies with hospital probability \(r\). Therefore \(F\) is smaller than \(BJ\) in convex order.

For completeness, condition on \(J=j\). Generate \(F\) by thinning the \(j\) successes independently with probability \(r\). This gives the required unconditional binomial law.

For every convex function \(f\) and \(0\le x\le j\),

\[
f(x)\le(1-x/j)f(0)+(x/j)f(j)
\]

when \(j>0\).

Conditionally on \(J=j\),

\[
\mathbb E f(F)
\le(1-r)f(0)+rf(j)
=\mathbb E f(Bj).
\]

For \(j=0\) there is equality.

For strictly convex \(f\), there is strict inequality whenever \(j\ge2\), since the thinned count takes interior values with positive probability.

Multiplying both counts by the common independent \(B'\) preserves convex order and strictness.

Thus

\[
W_{h'}<_{\mathrm{cx}} W_h.
\]

For the Gaussian mixtures, work in standardized noise units. Write \(L_0\) for the likelihood ratio of the less dispersed count law and \(L_1\) for that of the more dispersed count law.

Let \(\psi(x)=x^\alpha\).

Convexity gives

\[
\mathbb E_Q[\psi(L_1)-\psi(L_0)]
\ge
\mathbb E_Q[\psi'(L_0)(L_1-L_0)].
\]

For a standard normal \(Z\), the right side equals

\[
\mathbb E G(W_h/\sigma)-\mathbb E G(W_{h'}/\sigma),
\]

where

\[
G(v)=\mathbb E[\psi'(L_0(Z+v))].
\]

The log likelihood ratio is the logarithm of a finite positive sum of exponentials with at least two distinct slopes.

Its second derivative is the variance of the slopes under their exponential tilt. This is positive everywhere.

Consequently

\[
\psi'(L_0(x))=\alpha\exp((\alpha-1)\log L_0(x))
\]

is strictly convex.

Gaussian integration preserves strict convexity. The expectations are finite because the shift support is finite.

Strict convex order gives strict positivity of the difference of the moments.

Taking logarithms and dividing by \(\alpha-1\) establishes the one-step removal Rényi ordering. Independence multiplies each divergence by \(T\).

For KL, take \(\psi(x)=x\log x\). Then \(\psi'(x)=1+\log x\). The same argument applies.

For TV, let \(V(p)\) denote the TV distance between the binomial Gaussian mixture at rate \(p\) and pure noise.

The common inactive component gives

\[
\operatorname{TV}(P_h,Q)=hV(u).
\]

The existing strict one-step hospital TV result, applied at probability \(r\), gives

\[
rV(u)<V(ru).
\]

Multiplying by \(h'\) proves

\[
hV(u)<h'V(ru).
\]

This completes the proof. \(\square\)

The thinning argument also removes the need for a new sign-pattern proof in the Lean extension to two arbitrary values of \(h\).

### 5.6. Direction qualification for Rényi divergence

The note's hospital Rényi statement needs the removal-direction qualification.

The reverse-order interpretation is false.

Take \(K=2,q=1/2,h=1/2,h'=1\).

The zero-count masses are \(1/2\) and \(1/4\), respectively.

For \(\alpha>1\),

\[
D_\alpha(Q\Vert P_h)
=
\frac1{\alpha-1}\log\mathbb E_Q L_h^{1-\alpha}.
\]

Under \(Q\), write the observation as \(\sigma Z\). As \(\sigma\downarrow0\), every positive-shift likelihood ratio tends to zero almost surely.

Thus \(L_h\) tends to the zero-count mass \(w_0\). Since \(L_h\ge w_0>0\), dominated convergence gives

\[
D_\alpha(Q\Vert P_h)\longrightarrow-\log w_0.
\]

The two limits are \(\log2\) and \(\log4\).

The reverse divergence increases with \(h\) in this example for sufficiently small positive noise.

### 5.7. Hospital attainment

The hospital product pair is exactly attainable.

At any history, condition on the contributions of the other hospitals. For a sampled subset of size \(j\), the protected hospital's shift has norm at most \(j\).

For a Gaussian event of reference probability \(a\), the maximum probability under a shift of norm at most \(j\) is

\[
\Phi(\Phi^{-1}(a)+j/\sigma).
\]

The Gaussian likelihood-ratio test proves this statement.

All subset sizes attain their respective maxima simultaneously when every protected gradient is the same unit vector. The maximizing half-spaces then share a normal direction.

Averaging over subset sizes gives the scalar count-mixture domination. Complementary events give the reverse direction.

Adaptive composition gives the product bound. Constant aligned gradients attain the product law whenever the full trajectory is released.

This argument applies to M3, M5, and M6.

## 6. M4. Fixed counts against fresh participation

### 6.1. Rényi theorem

Let \(N\) be supported on \(\{0,\ldots,T\}\), with integer mean \(m\). Let \(\alpha>1\), \(u>0\), and \(\sigma>0\).

For the patient supremum,

\[
R_N(\alpha)=
\frac{\log\mathbb E[M_\alpha(u)^N]}{\alpha-1}.
\]

Then

\[
R_N(\alpha)\ge
\frac{m\log M_\alpha(u)}{\alpha-1}.
\]

Equality holds exactly when \(N=m\) almost surely.

**Proof.**

The two conditional Gaussian mixture laws differ when \(u>0\). Strict convexity gives \(M_\alpha(u)>1\).

The function \(x\mapsto M_\alpha(u)^x\) is strictly convex. Jensen's inequality gives

\[
\mathbb E M_\alpha(u)^N\ge M_\alpha(u)^{\mathbb E N}.
\]

Take logarithms and divide by \(\alpha-1\).

The equality condition follows from strict convexity. \(\square\)

Convex ordering of participation counts gives the corresponding ordering of the Rényi suprema.

The proof also works in the reverse direction with its own Rényi moment.

For \(h=u=0.1,\sigma=1,T=100,\alpha=2\), I obtained

\[
R_{\mathrm{fixed}}=0.17036863236176549786\ldots,
\]

\[
R_{\mathrm{fresh}}=0.17168072711330980834\ldots.
\]

### 6.2. Exactly one crossing for \(u=1\)

The derivative formula provides a direct proof that avoids counting sign changes of signed loss distributions with atoms.

**Theorem.** Let \(N\) be any nonconstant random variable supported on \(\{0,\ldots,T\}\) with integer mean \(m\ge1\). Let \(\sigma>0\). Set

\[
S=N/\sigma^2,\qquad a=m/\sigma^2.
\]

Define

\[
D(\varepsilon)=\mathbb E G(\varepsilon,S)-G(\varepsilon,a).
\]

There is a unique \(\varepsilon_*>0\) with \(D(\varepsilon_*)=0\).

Moreover,

\[
D(\varepsilon)<0\quad(0\le\varepsilon<\varepsilon_*),
\]

\[
D(\varepsilon)>0\quad(\varepsilon>\varepsilon_*).
\]

This includes the fresh binomial count at integer \(hT\).

**Proof.**

For \(s>0\), differentiation yields

\[
\frac{\partial G}{\partial s}(\varepsilon,s)
=
\frac{1}{2\sqrt s}
\phi\left(\frac{\sqrt s}{2}-\frac{\varepsilon}{\sqrt s}\right).
\]

Expanding the square gives

\[
\frac{\partial G}{\partial s}(\varepsilon,s)
=
e^{\varepsilon/2}w(s)e^{-\varepsilon^2/(2s)},
\]

where

\[
w(s)=\frac{e^{-s/8}}{2\sqrt{2\pi s}}>0.
\]

The singularity of \(w\) at zero is integrable.

For \(s>a\),

\[
G(\varepsilon,s)-G(\varepsilon,a)
=
e^{\varepsilon/2}
\int_a^s w(t)e^{-\varepsilon^2/(2t)}\,dt.
\]

For \(s<a\), the difference is the negative of the integral from \(s\) to \(a\).

Average over the finite law of \(S\). Let \(b=\max\operatorname{supp}S\).

Then

\[
\begin{aligned}
e^{-\varepsilon/2}D(\varepsilon)
={}&
\int_a^b
\Pr(S\ge t)w(t)e^{-\varepsilon^2/(2t)}\,dt\\
&-
\int_0^a
\Pr(S\le t)w(t)e^{-\varepsilon^2/(2t)}\,dt.
\end{aligned}
\]

Endpoint conventions for the finite atoms have no effect on the integrals.

Multiply by \(e^{\varepsilon^2/(2a)}\). This does not change the sign.

Define

\[
F(\varepsilon)
=e^{-\varepsilon/2+\varepsilon^2/(2a)}D(\varepsilon).
\]

The resulting integrands contain the factor

\[
\exp\left(
\frac{\varepsilon^2}{2}\left(\frac1a-\frac1t\right)
\right).
\]

For \(t>a\), this factor is strictly increasing in \(\varepsilon\ge0\).

For \(0<t<a\), it is strictly decreasing.

Both integrals have positive weights on sets of positive measure. A nonconstant random variable with mean \(a\) must take values above and below \(a\).

Therefore \(F\) is continuous and strictly increasing.

At zero,

\[
G(0,s)=2\Phi(\sqrt s/2)-1.
\]

Its derivative is \(w(s)\), which is strictly decreasing. Thus \(G(0,s)\) is strictly concave on \([0,\infty)\).

By strict Jensen,

\[
F(0)=D(0)<0.
\]

There exists \(b_0>a\) with \(\Pr(S\ge b_0)>0\).

Choose \(a<c<d<b_0\). On \([c,d]\), the exponent coefficient \(1/a-1/t\) is bounded below by a positive constant. The first integral therefore tends to infinity as \(\varepsilon\to\infty\).

The second integral is bounded by \(\int_0^a w(t)\,dt\).

Hence \(F(\varepsilon)\to+\infty\).

Continuity and strict monotonicity give exactly one zero. The positive prefactor transfers the sign conclusions to \(D\). \(\square\)

This proof also covers count laws other than binomial laws.

The Gaussian shift experiments are symmetric between addition and removal. The result applies to both directed profiles.

### 6.3. Numerical verification of the Gaussian crossing

I computed the roots at 75 decimal digits of working precision.

| \(T\) | Mean \(m\) | \(\sigma\) | Crossing |
|---:|---:|---:|---:|
| 2 | 1 | 1 | 0.81515762277739519708662730092651345690 |
| 10 | 1 | 1 | 0.87136558708501781312753261746091359450 |
| 100 | 10 | 2 | 1.94501260355456133195753386259719639608 |

At the respective zero privacy levels, fresh minus fixed TV was

\[
-0.0613374918,\quad
-0.0897025550,\quad
-0.00881474762.
\]

The note's two reported roots agree.

### 6.4. General \(0<u<1\)

**Correctness verdict: ONLY NUMERIC.**

I did not establish uniqueness of the crossing.

I independently checked 336 parameter combinations. The design used \(T=10\), six choices of integer mean, eight record-sampling probabilities from \(0.005\) to \(0.999\), and seven noise levels from \(0.08\) to \(4\).

I retained a sign only when the upper and lower numerical bounds separated the two curves.

| Resolved sign sequence | Number of cases |
|---|---:|
| Negative followed by positive | 290 |
| Positive only | 31 |
| Negative only | 2 |
| No reliably separated sign | 13 |

No resolved sequence had two sign reversals.

The 46 cases without a fully resolved negative-to-positive sequence cannot be counted as independently established crossings.

For \(h=u=0.1,T=100,\sigma=1\), the finer PLD calculation gave

| \(\varepsilon\) | Fresh participation | Fixed count 10 |
|---:|---:|---:|
| 0 | 0.1400853 to 0.1401864 | 0.1419595 to 0.1420610 |
| 0.5 | 0.0342522 to 0.0342836 | 0.0340980 to 0.0341281 |
| 2.855 | \(1.3770\cdot10^{-5}\) to \(1.3792\cdot10^{-5}\) | \(9.9753\cdot10^{-6}\) to \(9.9890\cdot10^{-6}\) |
| 2.945 | \(9.9971\cdot10^{-6}\) to \(1.0013\cdot10^{-5}\) | \(7.1350\cdot10^{-6}\) to \(7.1455\cdot10^{-6}\) |

This confirms that using the fixed-count curve at epsilon 2.855 is unsafe for the fresh-coin patient supremum.

There is a partial analytic result for the upper tail.

Let \(n>m\) have positive count probability. In the \(n\)-step experiment, all \(n\) target sampling coins equal one with probability \(u^n\).

Therefore

\[
d_n^-(\varepsilon)
\ge
u^nG(\varepsilon-n\log u,n/\sigma^2).
\]

The fixed-count profile is at most \(G(\varepsilon,m/\sigma^2)\), by revealing its target sampling outcomes and bounding the shift length by \(\sqrt m\).

For each fixed \(s>0\),

\[
\log G(\varepsilon,s)
=
-\frac{\varepsilon^2}{2s}+O(\varepsilon+\log\varepsilon).
\]

For an elementary proof, upper-bound the divergence by the target-present probability of privacy loss exceeding \(\varepsilon\). Lower-bound it by \(1-e^{-1}\) times the probability of privacy loss exceeding \(\varepsilon+1\). Both use a normal loss with mean \(s/2\) and variance \(s\). Gaussian tail bounds give the stated leading logarithmic term.

Since \(n>m\), the positive contribution from the \(n\)-step branch eventually exceeds the fixed-count profile.

Thus fresh participation is eventually worse at sufficiently large epsilon.

The missing general argument concerns the sign at zero and the number of intervening sign changes.

## 7. Gaussian limits

### 7.1. Patient privacy

Fix \(\sigma>0\). Let \(u_T\to0\), and write

\[
v=e^{1/\sigma^2}-1.
\]

Assume

\[
Th_Tu_T^2v\longrightarrow\mu^2,
\qquad Th_T\longrightarrow\infty.
\]

For the fresh tagged pair, the one-step likelihood ratio under the reference law is

\[
1+X_T,
\qquad
X_T=u_TB_T(Y-1),
\]

where

\[
B_T\sim\operatorname{Ber}(h_T),
\quad
Y=e^{Z/\sigma-1/(2\sigma^2)},
\quad Z\sim N(0,1).
\]

The variables \(B_T,Y\) are independent.

We have

\[
\mathbb E X_T=0,\qquad
\mathbb E X_T^2=h_Tu_T^2v.
\]

For \(k=3,4\),

\[
\mathbb E|X_T|^k=O(h_Tu_T^k).
\]

Also \(X_T\ge-u_T\ge-1/2\) eventually.

Taylor's theorem gives

\[
\log(1+X_T)=X_T-X_T^2/2+R_T,
\qquad
|R_T|\le C|X_T|^3.
\]

The sum of absolute remainders tends to zero in \(L^1\), since \(Th_Tu_T^3\to0\).

The sum of squares converges in probability to \(\mu^2\). Its variance is bounded by \(T\mathbb E X_T^4\to0\).

The Lyapunov central limit theorem gives convergence of the linear sum to \(N(0,\mu^2)\).

The total log likelihood therefore converges under the reference law to

\[
N(-\mu^2/2,\mu^2).
\]

For removal, use the bounded continuous function

\[
H_\varepsilon(P\Vert Q)
=
1-\mathbb E_Q\min(e^L,e^\varepsilon).
\]

For addition, use

\[
H_\varepsilon(Q\Vert P)
=
\mathbb E_Q(1-e^\varepsilon e^L)_+.
\]

Both converge to \(G(\varepsilon,\mu^2)\).

The fixed-count proof uses \(m_T=h_TT\) active factors. The same estimates apply with \(m_Tu_T^2v\to\mu^2\).

For flat sampling, the parameter is determined by

\[
T(h_Tu_T)^2v.
\]

When \(h_T\to h\), its limiting squared parameter is \(h\mu^2\).

This proves the claimed factor \(1/\sqrt h\) when \(h>0\).

For an arbitrary independent count with

\[
\frac{N_T}{\mathbb E N_T}\Rightarrow R,
\qquad
\mathbb E N_T\,u_T^2v\to\mu^2,
\]

the limiting profile is

\[
\mathbb E[G(\varepsilon,\mu^2R)].
\]

To justify the interchange, take any deterministic sequence of counts whose normalized counts converge to \(r\). The preceding estimates give convergence of its conditional profile to \(G(\varepsilon,\mu^2r)\), including \(r=0\).

This convergence is uniform on every compact interval of normalized counts. Otherwise a violating sequence would have a convergent subsequence contradicting the deterministic conclusion.

Tightness of the normalized counts and boundedness of the profiles complete the averaging argument.

The external Gaussian composition precedent is [1911.11607, Section 3](https://arxiv.org/pdf/1911.11607). The underlying distributional limit is also developed in [1905.02383](https://arxiv.org/pdf/1905.02383).

### 7.2. Hospital privacy

Let \(V\) be a finite nonnegative random shift in standardized noise units.

Under \(Q=N(0,1)\),

\[
L(Z)=\mathbb E_V e^{VZ-V^2/2}.
\]

For \(V'\) an independent copy,

\[
\chi^2(P\Vert Q)=\mathbb E e^{VV'}-1.
\]

This identity follows by expanding \(L^2\) and applying the normal moment-generating function.

With \(J,J'\) independent \(\operatorname{Bin}(K,u)\) variables and \(F,F'\) independent \(\operatorname{Bin}(K,hu)\) variables,

\[
\chi^2_W=h^2\left(\mathbb E e^{JJ'/\sigma^2}-1\right),
\]

\[
\chi^2_F=\mathbb E e^{FF'/\sigma^2}-1.
\]

Consequently,

\[
\boxed{
\frac{\mu_W^2}{\mu_F^2}
=
\frac{h^2(\mathbb E e^{JJ'/\sigma^2}-1)}
{\mathbb E e^{FF'/\sigma^2}-1}
}
\]

with each Gaussian approximation parameter defined by \(\mu^2=T\chi^2\).

When \(K\ge2,0<h<1,u>0\), this ratio is strictly larger than one.

Indeed, the hospital Rényi comparison at order two gives the strict inequality.

An elementary expansion gives another proof.

\[
\mathbb E e^{VV'}-1
=
\sum_{j=1}^\infty
\frac{(\mathbb E V^j)^2}{j!}.
\]

The first moments of the two count laws coincide. Every higher positive integer moment for the two-level count is strictly larger by strict convex order.

### 7.3. Complete convergence argument for the bounded-scale regime

Consider a triangular array of nonnegative random shifts \(V_T\) with

\[
0\le V_T\le C
\]

for a finite constant \(C\).

Assume

\[
\chi_T^2\to0,
\qquad T\chi_T^2\to\mu^2.
\]

Write \(b_T=\mathbb E V_T\).

The expansion above gives \(b_T^2\le\chi_T^2\).

By the mean value theorem,

\[
|e^{vZ-v^2/2}-1|
\le v(|Z|+C)e^{C|Z|+C^2/2}
\]

for \(0\le v\le C\).

Consequently the likelihood increment \(X_T=L_T-1\) satisfies

\[
\mathbb E|X_T|^k\le C_k b_T^k,
\qquad k=3,4.
\]

Therefore

\[
T\mathbb E|X_T|^3\to0,
\qquad
T\mathbb E X_T^4\to0.
\]

Use the Taylor estimate for \(\log(1+x)\) on \(|x|\le1/2\).

The probability that any of the \(T\) increments lies outside this interval is at most

\[
8T\mathbb E|X_T|^3\to0.
\]

On the complementary event the sum of absolute Taylor remainders tends to zero in probability.

The quadratic term converges to \(\mu^2\) in probability. The linear term obeys the Lyapunov central limit theorem.

The bounded test functions from Section 7.1 then establish convergence of both directional hockey-stick curves to \(G(\varepsilon,\mu^2)\).

This gives a precise sufficient meaning for the note's bounded loss scale condition. For fixed \(K\), a uniform positive lower bound on \(\sigma\) suffices.

The two conditions involving \(\chi^2\) alone do not imply the Gaussian limit.

For example, take a one-patient shift of size \(1/\sigma_T\), occurring with probability \(h_T=T^{-2}\), and choose

\[
e^{1/\sigma_T^2}=1+T^3.
\]

The one-step \(\chi^2\) equals \(1/T\). Yet the product TV is at most \(Th_T=1/T\), which tends to zero. A positive Gaussian limiting parameter would give a positive limiting TV.

### 7.4. Limiting ratios

For fixed nondegenerate \(K,h,u\), as \(\sigma\to\infty\),

\[
\mathbb E e^{JJ'/\sigma^2}-1
=
\frac{K^2u^2}{\sigma^2}+O(\sigma^{-4}).
\]

The flat expression has leading term \(K^2h^2u^2/\sigma^2\). The ratio tends to one.

For fixed \(K,h,\sigma\), as \(u\to0\), the event \(J=J'=1\) gives the leading nonzero term. Hence

\[
\mathbb E e^{JJ'/\sigma^2}-1
=
K^2u^2(e^{1/\sigma^2}-1)+O(u^3).
\]

Again the ratio tends to one.

For fixed \(K,u,\sigma\), as \(h\to0\),

\[
\frac{\mu_W^2}{\mu_F^2}
\longrightarrow
\frac{\mathbb E e^{JJ'/\sigma^2}-1}
{K^2u^2(e^{1/\sigma^2}-1)}.
\]

For \(K\ge2,u>0\), the limit exceeds one.

To see strictness directly, use \(e^{kx}-1\ge k(e^x-1)\) for nonnegative integers \(k\), with strict inequality for \(k>1,x>0\). Apply this to \(k=JJ'\).

Independent high-precision values were

| \(K,h,u\) | \(\sigma\) | \(\mu_W/\mu_F\) |
|---|---:|---:|
| \(10,0.1,0.1\) | 2 | 1.25732886846468091535 |
| \(10,0.1,0.1\) | 5 | 1.02584739050651456778 |
| \(10,0.1,0.1\) | 20 | 1.00151964445099532270 |

For \(K=5,u=0.4,\sigma=3\), the limit as \(h\to0\) is approximately \(1.20983697479332\).

The limiting Gaussian curves are strictly ordered at each fixed finite privacy level when their limiting parameters are positive and unequal.

This convergence statement gives no uniform guarantee over an unbounded range of epsilon.

## 8. Prior art

### 8.1. M1

[Privacy Amplification via Random Participation in Federated Learning, 3 May 2022](https://arxiv.org/pdf/2205.01556) is the closest match.

Section 5.1.2 analyzes disclosure of the participating clients. Theorem 5.2 gives the corresponding one-iteration Gaussian privacy guarantee. Section 5.2 discusses convergence toward that guarantee as the local dataset grows.

I checked the displayed formula. Its reparameterization is consistent with the one-step value \(h d_1^-(\varepsilon)\).

The multistep upper bound follows by combining that observation model with [Theorem 10 of 2106.08567](https://arxiv.org/pdf/2106.08567).

The further ingredients of M1 are the exact arbitrary-schedule identity, the scalar approximation for every positive dimension, and the finite-attainment classification.

I did not find those conclusions together.

[Controlling Privacy Loss in Sampling Schemes, revised 21 June 2023](https://arxiv.org/pdf/2007.12674), Section 5, develops the general difficulty caused by identifying selected clusters.

[The Complexities of Differential Privacy for Survey Data, August 2024](https://arxiv.org/pdf/2408.07006), Section 3, discusses the concentration of useful amplification at the final individual-selection stage.

[Privacy amplification by random allocation, revised 14 January 2026](https://arxiv.org/pdf/2502.08202), Lemma D.2, decomposes Poisson participation into random allocation conditional on a binomial count. Its observation model generally hides the allocation.

[Efficient privacy loss accounting for subsampling and random allocation, February 2026](https://arxiv.org/html/2602.17284v1) develops accounting for this related hidden-allocation problem.

[Counting on Dummies, 30 October 2026](https://arxiv.org/pdf/2610.42139) treats observable batch counts. The public count there is the number of participating elements at a step. M1 uses the number of steps involving the target hospital.

**Verdict: PARTLY KNOWN.**

### 8.2. M2

The closest formula is already present in the same paper's aggregation analysis.

The repair follows from the tagged Rényi moment calculation, the conditional participation probability, and adaptive composition.

The independent one-round numerical counterexample and its elementary certificate appear distinct from that prior statement.

I found no erratum or subsequent paper explicitly identifying the Type I inequality at these parameters.

**Counterexample verdict: NOT FOUND.**

**Repair verdict: FOLLOWS EASILY.**

### 8.3. M3

[2205.01556](https://arxiv.org/pdf/2205.01556) discusses the role of the two sampling probabilities at a fixed product. Its disclosed-client model gives the two distributions needed for the Markov-kernel comparison.

The additional step consists of changing some null outputs into fresh centered Gaussian outputs.

The patient ordering then follows by post-processing, product formation, and M1.

**Patient verdict: FOLLOWS EASILY.**

[Fine-Tuning Large Language Models with User-Level Differential Privacy, 10 July 2024](https://arxiv.org/pdf/2407.07737), Lemma 1, proves the integer-order removal Rényi comparison for the user-sampling boundary after rescaling.

[Tight Group-Level DP Guarantees for DP-SGD, revised 13 March 2024](https://arxiv.org/pdf/2401.10294), Theorem 3.1, gives the binomial Gaussian mixture and its composition for flat sampling. Section 3.3 gives attainment with aligned gradients.

[Unified Mechanism-Specific Amplification, revised 31 October 2024](https://arxiv.org/pdf/2403.04867), Theorem 3.8, supplies related Gaussian group-mixture analysis.

[Calibrating Noise for Group Privacy in Subsampled Mechanisms, August 2024](https://arxiv.org/pdf/2408.09943), Theorem 4.1, gives a binomial average of Gaussian moment bounds.

[Structured Subsampling for Time Series Forecasting, August 2025](https://arxiv.org/pdf/2502.02410) discusses the trade-off between sampling levels in its structured setting.

The general arbitrary-split result follows readily from the project's strict TV and convex-order theorems, using the common outer Bernoulli factor proved in Section 5.5.

I did not find the full arbitrary-split comparison in an external source.

**Hospital verdict: PARTLY KNOWN.**

### 8.4. M4

The fixed-count Rényi comparison is a direct consequence of the moment mixture formula and Jensen's inequality.

[Less Random, More Private, 8 May 2026](https://arxiv.org/html/2605.07072v1) studies balanced iteration sampling against Poisson sampling, including extreme-noise regimes.

[Privacy Amplification Without Independence, 1 September 2026](https://arxiv.org/html/2609.01944v1) establishes several comparisons for negatively dependent participation. Its Section 6 establishes an upper-tail ordering and poses a uniqueness conjecture for a hidden-allocation comparison.

The hidden allocation and the revealed hospital schedule yield different likelihood ratios. Their crossing statements cannot be substituted for one another.

I found no external proof of the Gaussian random-count crossing theorem in Section 6.2.

**Rényi verdict: FOLLOWS EASILY.**

**Gaussian crossing verdict: NOT FOUND.**

**General subsampled crossing verdict: NOT FOUND.**

### 8.5. M5 and M6

The product Gaussian mixture machinery is established in [2401.10294](https://arxiv.org/pdf/2401.10294).

The comparison of user and example sampling is central to [2407.07737](https://arxiv.org/pdf/2407.07737).

I did not find a concrete finite-\(T\) TV-order reversal of the form in M5.

I did not find a multiple-crossing construction for the two hospital count distributions.

For the limit calculation, combining the Gaussian likelihood-ratio second-moment identity with the usual small-increment composition argument gives the ratio in Section 7.

**M5 verdict: NOT FOUND.**

**M6 counterexample verdict: NOT FOUND.**

**M6 Gaussian limit verdict: FOLLOWS EASILY.**

### 8.6. Coverage of citing works

I searched for the specified papers by identifier and title, including federated amplification, record sampling conditional on client selection, Gaussian mixture accounting, random participation, observable counts, balanced participation, and convex ordering.

I also searched for corrections involving the publication DOI of 2401.16251.

I examined citation titles available through the publication records for 2401.16251, 2205.01556, and 2407.07737.

For the later research I inspected relevant passages or references in the following works.

* [2505.13655](https://arxiv.org/pdf/2505.13655), including its discussion of record-level personalized privacy and reference to the CCS paper.
* [2511.19015](https://arxiv.org/pdf/2511.19015), including the reference to the CCS paper.
* [2509.25906](https://arxiv.org/pdf/2509.25906), on local sampling and random client participation with model splitting.
* [2512.21521](https://arxiv.org/pdf/2512.21521), on partial participation and multiple local steps.
* [2406.14322](https://arxiv.org/pdf/2406.14322), including its mixture-of-Gaussians accounting discussion.
* [2310.15526](https://arxiv.org/pdf/2310.15526), on amplification for matrix mechanisms and its related Gaussian mixture arguments.
* [2405.20769](https://arxiv.org/pdf/2405.20769), on directed dominating pairs under composition.
* The 2026 papers identified in Sections 8.1 and 8.4.

The citation-index endpoints I tried did not provide complete accessible citing lists. Title and full-text searches have incomplete coverage.

The collision assessments concern the specific mathematical statements and counterexamples. They do not establish priority against unpublished work or unindexed papers.

## 9. Independent numerical methods

I wrote and ran seven independent scripts in the permitted scratch directory.

| Script | Purpose |
|---|---|
| `exact.py` | High-precision server calculations, Gaussian crossings, moments, TV bounds, and a rational search over squared count vectors |
| `small.py` | Independent two-step integration, marker errors, realized-divisor calculations, Gaussian parameter ratios |
| `certificate.py` | Exact rational normal-series bounds, exponential bounds, M5 inequalities, M6 count probabilities |
| `rounds.py` | Rational event certificates for the additional M2 examples and the Figure 5 distinction |
| `bounds.py` | Independent lower and upper PLD discretizations for larger compositions |
| `scan.py` | General-\(u\) fixed-count comparison over 336 combinations |
| `two.py` | Independent two-step hospital conditional integration and Chernoff information calculations |

The exact and scalar numerical scripts used 65 to 75 decimal digits of working precision where applicable.

The rational certificates used `fractions.Fraction`.

### 9.1. PLD construction and error control

For a scalar Gaussian mixture with weights \(w_j\), the log likelihood ratio against centered Gaussian noise is

\[
\ell(x)=\log\sum_jw_j
\exp\left(\frac{jx-j^2/2}{\sigma^2}\right).
\]

It is increasing in \(x\).

Under the target-present distribution, draw the component \(j\) and a standard normal \(Z\). The observation is \(j+\sigma Z\).

I partitioned \(Z\in[-9,9]\) into intervals.

For each interval I assigned its exact mathematical Gaussian probability to two separate approximations.

* The lower approximation uses the loss at its left endpoint and rounds downward on the loss grid.
* The upper approximation uses the loss at its right endpoint and rounds upward.

The tagged inactive branch contributes a mass at zero loss.

After composition, the exact loss lies between the two sums of discretized losses whenever the Gaussian variables lie in the retained intervals.

The function used to compute the removal divergence is

\[
g_\varepsilon(l)=(1-e^{\varepsilon-l})_+.
\]

It is increasing and bounded by one. Evaluating it on the two approximations gives the corresponding mathematical bounds.

For addition I used the target-absent loss with the reversed sign and exchanged endpoints.

The computations used zero-padded linear FFT convolutions. They did not use circular wrap-around approximations.

The larger-\(T\) computations used grid widths \(10^{-4}\) and \(2.5\cdot10^{-5}\).

For these runs, discarded Gaussian tails have total probability at most \(2T\Phi(-9)\). The convolution routine also trimmed extreme probability tails at a nominal threshold of \(2\cdot10^{-14}\) per side.

I checked mass conservation and negative numerical mass at intermediate convolutions. I added \(10^{-9}\) to the numerical error allowance in each direction.

These are controlled numerical intervals. The floating-point FFT and normal CDF implementations were not evaluated with directed-rounding interval arithmetic. The printed intervals are therefore numerical checks rather than formally certified real-number enclosures.

The M2, M5, and M6 proof verdicts rely on the independent elementary certificates.

### 9.2. Reading and execution record

**Local material read**

* The complete `scan8_two_level_multistep.md`.
* The sampling model, S1 through S4 material, and limitations in Section 4 of the supplied background document.
* The relevant A1 through A4 arguments, directed comparisons, prior-art discussions, and limiting arguments in `codex_scan6_sampling_check.md`.
* The version-specific verdict format and relevant S1 and S2 discussions in `codex_scan7_lean_audit_b4.md`.
* The pertinent definitions, theorem statements, proof passages, and limitations in `TwoLevelHospital.lean` and `TwoLevelPatient.lean`.
* The model descriptions in `ClientFirstBound.lean` and `ClientSampleBound.lean`, and the Gaussian series certificate in `ClientFirstBound.lean`.
* Relevant declarations in `Dominate.lean`, `SampledStep.lean`, `DPSGD.lean`, `Conjecture12.lean`, `RandomShift.lean`, `ConvexOrder.lean`, `BinomialTVRatio.lean`, and the finite-mixture argument in `Allocation/Adaptive.lean`.
* The supplied `server.py`, `server2.py`, `server_ex.py`, `pld.py`, `rate.py`, `hosp.py`, `patient.py`, `u1.py`, `check.py`, and relevant portions of `more.py`.

I did not read every line of the four background Lean files or the two earlier reports. I did not execute the supplied numerical scripts.

**External material read**

For 2401.16251, I read the relevant definitions, client and record sampling descriptions, privacy objectives, local and global mechanisms, theorem statements, and proof sections in all three arXiv versions. I compared the v1 and v2 text. I checked the v3 HTML against the typeset text. I read the v3 Algorithm 3, Figure 5 caption, order-selection discussion, and experiment table.

For the other papers, I read the specific sections, theorem statements, and passages identified in Section 8. I did not read every paper from beginning to end.

I read 2026 papers through accessible web text, including 2605.07072, 2609.01944, and 2610.42139.

**Not read**

* The published ACM full text of 2401.16251, DOI `10.1145/3658644.3670351`.
* The PMC copy. It displayed a browser check.
* The PubMed page beyond its browser check.
* The public repository implementation and the contents of the archived source-code distribution.
* ePrint.
* OpenReview.
* Project Euclid.
* Complete citing-paper corpora.
* Full texts that the web reader could not retrieve, including the attempted 2610.02414 and 2610.33333 pages.

The web reader supplied remote text for the typeset arXiv versions. I did not save PDFs or external source files to disk.

The sandbox denied the initial `uv run` cache access. Its escalation request failed automatic approval. I used an existing local Python environment containing the required numerical libraries. Bytecode writing was disabled. Every new script was placed inside the permitted scratch directory.

I did not run `lake build`. I did not modify any project source file.

## 10. Ranking for Lean formalization

The ranking weighs the relevance to patient-level and hospital-level clinical language-model training, the distinctness of the result, and the expected proof complexity.

The line estimates are judgments based on the existing declarations. They have not been validated by compiling a formalization.

| Rank | Result | Clinical training relevance | Collision risk | Estimated additional Lean lines |
|---:|---|---|---|---:|
| 1 | M2A plus M2C. Concrete server counterexample and correct participation formula | High | Low for the counterexample | 180–400 |
| 2 | M1. Exact arbitrary-schedule patient supremum | High | Medium | 500–1,000 |
| 3 | M5. Certified hospital TV reversal | High for hospital-level accounting | Low | 250–500 |
| 4 | M6. Three crossings with two patients and two steps | Medium | Low | 300–600 |
| 5 | M4. Unique Gaussian crossing for arbitrary nonconstant participation count | Medium to high | Low to medium | 250–550 |
| 6 | M3. Patient post-processing order for all splits | High | Medium to high | 120–250 |
| 7 | M2B. Realized-divisor variance counterexample | High | Low to medium | 120–250 |
| 8 | M3. Hospital strict Rényi and one-step TV ordering for arbitrary splits | Medium | Medium | 100–250 |
| 9 | M4. Fixed-count Rényi extremality | High | High | 50–120 |
| 10 | M1. Strict finite nonattainment for hidden random schedules | Medium | Low | 450–900 |
| 11 | M6. Hospital \(\chi^2\) ratio and its elementary limits | Medium | High | 200–450 |
| 12 | M1 and M6. Full triangular-array Gaussian convergence | Medium | High | 1,000–2,500 |
| 13 | M4. General-\(u\) unique crossing | Potentially high | Medium | Unknown. A complete mathematical proof remains open. |

### Rank 1. M2A and M2C

The complete statements and proofs are in Sections 1.5 and 1.10.

The shortest concrete statement uses the public null symbol, two unit-variance Gaussian measures, order 49, and the test interval \([3/2,2]\).

Its proof uses elementary exponential estimates and a lower bound on a Gaussian density. The corrected composition formula is an independent theorem about tagged conditional Rényi moments.

### Rank 2. M1

The complete statement and proof are in Sections 2.1 through 2.4.

The public-coin lemma in Section 2.2 gives the missing general composition interface. The scalar lower-bound proof handles every positive finite dimension. The \(T=2\) statement already contains the essential adaptive and hidden-schedule arguments.

The exact theorem concerns a supremum over all finite hospital sizes. Finite attainment depends on the schedule support as specified in Section 2.5.

### Rank 3. M5

The complete statement and proof are in Sections 4.1 through 4.4.

The concrete Lean theorem can use the existing `hospital_tv_lt` for the one-step comparison. The remaining ingredients are a product-event probability, `Phi_series_alternating`, the Gaussian second-moment identity, and a product Cauchy–Schwarz bound.

The rational endpoints \(0.5944\) and \(0.2909\) have independent certificates.

### Rank 4. M6

The complete statement and proof are in Sections 3.1 and 3.2.

The central reusable lemma concerns a Gaussian mixture with at most nine possible shifts. A half-integer threshold for the squared shift length approximates its hockey-stick divergence with error below \(1/64\).

The proof uses Gaussian likelihood-ratio means and variances, Chebyshev's inequality, a finite union bound, and exact count probabilities.

The result disproves the unrestricted multistep crossing conjecture.

### Rank 5. M4

The complete statement and proof are in Section 6.2.

The key lemma is strict monotonicity of

\[
e^{-\varepsilon/2+\varepsilon^2/(2a)}
\left(
\mathbb E G(\varepsilon,S)-G(\varepsilon,a)
\right),
\qquad a=\mathbb E S.
\]

Its integral representation simultaneously handles the zero-count atom, all finite count distributions of the stated mean, and uniqueness of the crossing. The proof uses the derivative of the Gaussian profile and elementary integral inequalities.