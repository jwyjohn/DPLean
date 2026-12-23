> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

## A1. Exact reduction for locally private sampling

**Verdict. Correct.** The equivalence holds with the stated point-mass assumption. Two additional conclusions in the notes require qualifications concerning the minimum privacy budget and smooth max-information.

### Proof

Write \(b=e^\varepsilon\geq1\), and use the convention
\[
\operatorname{TV}(P,Q)=\sum_y(P(y)-Q(y))_+.
\]

Suppose an admissible kernel exists. Define
\[
\ell(y)=\inf_{P\in\mathcal F}M_P(y),\qquad u(y)=b\ell(y).
\]
The infimum matters because \(\mathcal F\) need not be closed.

By local privacy, \(\ell\leq M_P\leq u\) coordinatewise. Consequently,
\[
\sum_y(P(y)-u(y))_+\leq a.
\]

Choose \(y_0\) with \(\delta_{y_0}\in\mathcal F\). The accuracy condition gives
\[
\sum_{y\ne y_0}\ell(y)\leq a.
\]
Replace \(u(y_0)\) by \(\min\{u(y_0),1-a\}\). This preserves feasibility. Indeed, whenever the replacement increases the excess, the new excess is at most
\[
P(y_0)-(1-a)+\sum_{y\ne y_0}P(y)=a.
\]
Thus \(C_a\leq ba+1-a\).

Conversely, take a feasible \(u\) and increase its coordinates until
\[
|u|:=\sum_yu(y)=1+(b-1)a.
\]
Put \(\ell=u/b\). Then \(|\ell|\leq1\leq |u|\). For every \(P\), define
\[
E=\sum_y(P(y)-u(y))_+,\qquad
D=\sum_y(\ell(y)-P(y))_+.
\]
We have \(E\leq a\), and
\[
D=|\ell|-\sum_y\min\{\ell(y),P(y)\}
\leq\frac{|u|-(1-E)}b\leq a.
\]

Clip \(P\) coordinatewise to \([\ell,u]\), obtaining \(Q\) of mass \(1-E+D\).

* When \(E\geq D\), add \(E-D\) units within the available upper capacities.
* When \(D>E\), remove \(D-E\) units within the available lower capacities.

The resulting probability law \(M_P\) satisfies
\[
\ell\leq M_P\leq u,\qquad
\operatorname{TV}(P,M_P)=\max\{E,D\}\leq a.
\]
The common band gives \(b\)-LDP. A fixed ordering of the coordinates makes the construction measurable.

This proves the equivalence.

### Necessary qualifications

The correct minimum budget is
\[
\boxed{\varepsilon_*(a)=
\log\max\left\{1,1+\frac{C_a-1}{a}\right\}.}
\]

For example, if \(\mathcal F=\{\delta_1\}\), then \(C_a=1-a\), while zero privacy budget suffices.

The point-mass assumption is substantive. Consider
\[
\mathcal F=\{\operatorname{Bern}(0.4),\operatorname{Bern}(0.6)\},
\qquad a=0.05.
\]
Here \(C_a=1.1\). The two output laws with respective parameters \(0.45,0.55\) achieve the required accuracy with \(b=11/9\). Yet
\[
1+(b-1)a=1.01111\ldots<1.1.
\]
Thus necessity fails for general families. A point mass in the closure of \(\mathcal F\) suffices by the same argument.

### Stronger formulation

For arbitrary families, the exact two-sided formulation is
\[
\begin{aligned}
R_\varepsilon(\mathcal F)
=\min_{\ell\geq0,\;1/b\leq|\ell|\leq1}
\sup_{P\in\mathcal F}\max\Big\{
&\sum_y(P(y)-b\ell(y))_+,\\
&\sum_y(\ell(y)-P(y))_+
\Big\}.
\end{aligned}
\]
The clipping argument proves this directly. A1 identifies a condition under which one side can be eliminated.

There is also a finite dual formula that gives the risk directly, avoiding inversion of \(C_a\).

Define
\[
h(S)=\sup_{P\in\mathcal F}P(S),
\qquad
\Lambda=\left\{\lambda_S\geq0:
\sum_{S\ni y}\lambda_S\leq1\ \forall y\right\},
\]
where \(S\) ranges over nonempty subsets of \(Y\). Under the point-mass assumption,
\[
\boxed{
R_\varepsilon(\mathcal F)=
\max_{\substack{\lambda\in\Lambda\\\sum_S\lambda_S>0}}
\frac{\sum_S\lambda_Sh(S)-1}
{b-1+\sum_S\lambda_S}.
}
\]

Indeed, the excess constraints are precisely
\[
u(S)\geq h(S)-a\qquad\forall S.
\]
Linear programming duality gives
\[
C_a=\max_{\lambda\in\Lambda}
\sum_S\lambda_S(h(S)-a).
\]
Substitution into A1 proves the formula. The choice \(\lambda_Y=1\) guarantees that the maximum is nonnegative.

This is an exact finite characterization even for an infinite input family. Computing the set function \(h\) can still be difficult.

### Prior art and novelty

The closest precedent is unusually close.

* [Cao, Ramakrishnan, Berta and Tomamichel, *Channel Simulation: Finite Blocklengths and Broadcast Channels*](https://arxiv.org/pdf/2212.11666), equations (5), (6), Theorems 2 and 4, and especially Proposition 18, equations (146) and (147). They characterize the normalized smooth channel max-information through an optimization over nearby channels and common upper envelopes.
* [Oufkir, Fawzi and Berta, *Optimality of Meta-Converse for Channel Simulation*](https://arxiv.org/pdf/2410.08140), Section 2.2, equation (2), Lemma A.1 and Proposition 2.1. Their nonsignaling simulation program contains essentially the same common-envelope constraints.
* [*Fine asymptotics for approximate simulation of symmetric channels*](https://arxiv.org/pdf/2610.15877), Lemma 2.4, Corollary 2.5 and Lemma 3.1, develops related mass removal arguments for symmetric channels.
* [Park, Asoodeh and Lee, NeurIPS 2024](https://proceedings.neurips.cc/paper_files/paper/2024/file/13f972adf12bdf886583d48cd528002f-Paper-Conference.pdf), Theorems 3.1 and 3.3 and Proposition 3.4, establishes optimal single-sample clipping and its divergence projection interpretation.
* [Asoodeh, *The Role of Dependence in Locally Private Multi-Sampling*](https://arxiv.org/pdf/2612.00407), Theorem 5.1 and Proposition 5.3, establishes the corresponding joint clipping formulation for reference-bounded density classes.

For the usual normalized, worst-case TV smoothing convention, the precise identity is
\[
I_{\max}^{a}(W)=\log\max\{1,C_a(\mathcal F)\},
\]
with consistent logarithm bases. To see this, any normalized nearby channel dominated by \(u\) gives the excess constraints. Conversely, when \(|u|\geq1\), clipping from above and completing the missing mass constructs such a channel. When \(|u|<1\), enlarge the envelope to mass one.

The communication interpretation additionally involves integer message counts and the available shared resources. Ordinary shared-randomness simulation has its own achievability bounds.

The contribution I could identify for A1 is the exact conversion between the existing one-sided simulation quantity and the two-sided LDP constraint, using the point mass. I found no earlier statement of that conversion.

**Rating: solid.** The mechanism behind the proof is elementary, but eliminating an entire family of lower-envelope constraints is useful.

**Post-training relevance: medium to high.** The formulation directly covers a user holding a private distribution over a finite candidate set, including empirical distributions and finite collections of possible texts. It provides privacy for the entire input distribution. Applications to a centrally trained model require a separate argument connecting that privacy model to individual training records.

---

## A2. Dependent multisampling over a finite alphabet

**Verdict. Correct**, including the stated sufficient threshold for equality and the special case \(m=k=2\).

Assume \(m\geq1\), \(k\geq2\), and allow all input distributions on \([k]\). The target is the joint law \(P^{\otimes m}\), and the released coordinates may be dependent.

### Proof

Let \(\mathcal T\) be the set of types, with
\[
N=|\mathcal T|=\binom{m+k-1}{k-1}.
\]
For \(t=(t_1,\ldots,t_k)\in\mathcal T\), write
\[
p_P(t)=\frac{m!}{\prod_i t_i!}\prod_iP_i^{t_i},
\qquad
g_t=p_{t/m}(t).
\]
Then
\[
C=\sum_{t\in\mathcal T}g_t
\]
is the Shtarkov sum.

The envelope problem reduces exactly to types. Averaging an envelope over permutations of the \(m\) positions preserves its mass and feasibility by convexity. Conversely, a type envelope lifts to a sequence envelope by distributing mass uniformly over each type class.

For each \(t\), the constraint at \(P=t/m\) implies
\[
u_t\geq g_t-a.
\]
Hence
\[
C_a\geq C-Na.
\]
Applying A1 yields
\[
\boxed{R_m(\varepsilon)\geq
\frac{C-1}{e^\varepsilon+N-1}.}
\]

For equality, consider \(u_t=g_t-a\). We have the identity
\[
p_P(t)=g_t\exp\{-mD(t/m\Vert P)\}.
\]

For distinct \(t,s\),
\[
\|t/m-s/m\|_1\geq 2/m.
\]
The triangle inequality and Pinsker's inequality imply
\[
\max\{D(t/m\Vert P),D(s/m\Vert P)\}
\geq\frac1{2m^2}.
\]

The remaining fact needed in the notes is \(g_t\geq1/N\). Here is a proof.

Take independent \(X_i\sim\operatorname{Poisson}(t_i)\). Each \(t_i\) is a mode of its corresponding Poisson distribution. Therefore \(t\) maximizes the joint probability over all count vectors, including those of total count \(m\). Conditioning on \(\sum_iX_i=m\) gives the multinomial law with parameter \(t/m\). Its largest type probability is at least \(1/N\).

For at least one member \(v\) of each distinct pair \(t,s\),
\[
g_v-p_P(v)
\geq\frac1N(1-e^{-1/(2m)})
\geq\frac1{N(2m+1)}.
\]

Consequently, whenever
\[
a\leq \frac1{N(2m+1)},
\]
the envelope is nonnegative and at most one type can contribute a strictly positive excess. That contribution is at most \(a\). Thus
\[
C_a=C-Na.
\]

Setting \(a=(C-1)/(b+N-1)\) proves equality whenever
\[
b\geq (2m+1)N(C-1)-N+1.
\]
Since \(C\leq N\), the threshold asserted in the notes follows.

The existing NML construction supplies the upper bound
\[
R_m(\varepsilon)\leq\frac{C-1}{b+C-1}.
\]

### Exact threshold for the closed form

There is a sharper characterization with little additional work.

For \(S\subseteq\mathcal T\), put
\[
g(S)=\sum_{t\in S}g_t,\qquad
h(S)=\max_P p_P(S).
\]
Define
\[
a_0=\min\left\{
\min_tg_t,\quad
\min_{|S|\geq2}\frac{g(S)-h(S)}{|S|-1}
\right\}.
\]

Then
\[
\boxed{
R_m(\varepsilon)=\frac{C-1}{b+N-1}
\quad\Longleftrightarrow\quad
\frac{C-1}{b+N-1}\leq a_0.
}
\]

Indeed, equality in the singleton lower bounds forces every coordinate of the envelope to equal \(g_t-a\). This envelope is feasible precisely when it is nonnegative and
\[
g(S)-|S|a\geq h(S)-a
\]
for every subset \(S\).

This gives the exact transition point. The dual formula from A1 gives the remaining regimes.

### The case \(m=k=2\)

Here
\[
g=(1,\tfrac12,1),\qquad C=\tfrac52,\qquad N=3.
\]

For each two-element subset \(S\), the maximum \(h(S)\) equals one, since every such subset contains a pure type. The minimum two-element gap is \(1/2\). For the entire set, the normalized gap is \(3/4\). Thus \(a_0=1/2\).

As \(b\geq1\),
\[
\boxed{R_2(\varepsilon)=\frac{3}{2(b+2)}}
\]
throughout the privacy range.

### A sharper asymptotic threshold

For fixed \(k\geq2\), the exact onset of the closed form satisfies
\[
\boxed{e^{\varepsilon_{\rm onset}}=\Theta_k(m^k).}
\]

This follows from the preceding proof.

Stirling's bounds give, uniformly in \(t\),
\[
g_t\asymp_k
\frac{\sqrt m}{\prod_i\sqrt{t_i+1}}.
\]
In particular, \(\min_tg_t\asymp_k m^{-(k-1)/2}\). Replacing \(1/N\) by this minimum in the Pinsker argument proves
\[
a_0=\Omega_k(m^{-(k+1)/2}).
\]

For the reverse inequality, choose adjacent types \(t,s\) whose coordinates are all within a fixed constant of \(m/k\). Then
\[
D(s/m\Vert t/m)=O_k(m^{-2}).
\]
Evaluating the two-element constraint at \(P=t/m\) gives
\[
a_0\leq g_s-p_{t/m}(s)
=O_k(m^{-(k+1)/2}).
\]

Finally, \(C\asymp_k m^{(k-1)/2}\), whereas \(N\asymp_k m^{k-1}\). Inverting the exact threshold criterion gives the claim.

This explains the quadratic transition observed numerically for binary alphabets.

### Prior art and novelty

[Asoodeh, arXiv 2612.00407](https://arxiv.org/pdf/2612.00407) is the principal comparison.

* Proposition 4.2 proves the NML upper bound.
* Theorem 4.3 proves the optimal logarithmic scaling of the required privacy budget for fixed \(k\).
* Remark 4.5 gives the exact value \(R_2(0)=1/2\) for \(m=k=2\). The discussion preceding it explicitly identifies the exact dependent minimax risk as uncharacterized.
* Theorem 5.1 solves a related reference-bounded continuous problem.

[Lee, Ghoukasian and Asoodeh, arXiv 2612.22436](https://arxiv.org/pdf/2612.22436) uses a different utility criterion. Section 2.2 measures the divergence between \(P\) and the individual sampling distribution \(Q_1(P)\). Theorems 4.1 and 4.6 concern independent releases. The open question on page 14 concerning exact finite-sample risk explicitly concerns approximate LDP.

For the marginal criterion, arbitrary dependence already permits releasing one optimal private draw repeatedly. Joint TV approximation is the condition that makes the multisampling problem mathematically interesting.

[Park, Asoodeh and Lee, Theorem 3.1](https://proceedings.neurips.cc/paper_files/paper/2024/file/13f972adf12bdf886583d48cd528002f-Paper-Conference.pdf) contains the \(m=1\) result for general \(f\)-divergences.

I found no earlier proof of the displayed lower bound, its eventual equality, or the exact transition criterion.

**Rating: solid.** A1 and A2 together constitute a coherent mathematical result. The exact transition criterion and its fixed-alphabet asymptotics strengthen the contribution appreciably.

**Post-training relevance: medium.** The strongest use case is releasing several synthetic records from one private source distribution. For language models, a symbol can represent an entire candidate completion. The alphabet size and computation of the optimal envelope become serious obstacles for unrestricted text generation.

---

## B1. Sharp exponential-moment bound for Gaussian differential privacy

**Verdict. Correct**, provided symmetry means symmetry about zero, \(\Delta,\mu,L>0\), and the stated tradeoff constraint is imposed at shift \(\Delta\).

The equality assertion needs a distinction between equality of the numerical lower bound with the Gaussian value and attainment of the lower bound by an admissible law. Both can be characterized.

### Proof for arbitrary noise laws

Let \(F\) be the CDF of \(\xi\), let \(Z\sim N(0,1)\), and define the generalized quantile map
\[
g(z)=F^{-1}(\Phi(z)).
\]
By symmetry, \(g(-z)=-g(z)\) almost everywhere. Atoms are allowed.

A threshold test gives
\[
F(x-\Delta)\geq
\Phi\big(\Phi^{-1}(F(x))-\mu\big).
\]
Taking \(x=g(z)\) and using the generalized inverse gives
\[
g(z)-g(z-\mu)\geq\Delta.
\]

Put
\[
s=\Delta/\mu,\qquad d=Ls,\qquad p(z)=g(z)-sz.
\]
Then \(p(z+\mu)\geq p(z)\).

By symmetry,
\[
\mathbb E e^{L\xi}
=\frac12\int_{\mathbb R}\phi(z)
\left(e^{Lg(z)}+e^{-Lg(z)}\right)\,dz.
\]

Partition the integral into progressions \(z_j=r+j\mu\), with \(0\leq r<\mu\). On each progression define
\[
A_j=\phi(z_j)e^{dz_j},\qquad
B_j=\phi(z_j)e^{-dz_j},\qquad q_j=Lp(z_j).
\]
Both \(A_j/B_j\) and \(q_j\) are nondecreasing.

Writing \(A=\sum_jA_j\), \(B=\sum_jB_j\), monotone likelihood-ratio ordering gives
\[
\frac{\sum_j A_je^{q_j}}A
\geq\frac{\sum_j B_je^{q_j}}B.
\]
Cauchy–Schwarz therefore yields
\[
\left(\sum_j A_je^{q_j}\right)
\left(\sum_j B_je^{-q_j}\right)\geq AB.
\]
These inequalities can first be applied to finite intervals of indices and then passed to the limit. Arithmetic-geometric mean gives the required lower bound on the sum of the two terms.

Since
\[
A=e^{d^2/2}w(r-d),\qquad
B=e^{d^2/2}w(r+d),
\]
integration proves
\[
\boxed{
\log\mathbb E e^{L\xi}\geq
\frac{L^2\Delta^2}{2\mu^2}
+\log\int_0^\mu\sqrt{w(r-d)w(r+d)}\,dr .
}
\]

An infinite exponential moment satisfies the inequality automatically.

### Arithmetic equality condition

The wrapped Gaussian \(w\) is a positive probability density on the circle of circumference \(\mu\). Cauchy–Schwarz gives \(\mathrm{BC}(L)\leq1\), with equality precisely when the two translates agree.

Its Fourier coefficients are proportional to
\[
e^{-2\pi^2j^2/\mu^2}.
\]
In particular, its first Fourier coefficient is nonzero. Its fundamental period is exactly \(\mu\).

Consequently,
\[
\boxed{\mathrm{BC}(L)=1
\iff 2L\Delta/\mu^2\in\mathbb Z.}
\]

### Stronger result. The exact optimizer at one shift

The bound is genuinely sharp under the single-shift constraint. The optimizer has the explicit quantile map
\[
\boxed{
g_*(z)=sz+
\frac1{2L}\log\frac{w(z+d)}{w(z-d)}.
}
\]

Equality in the progression inequalities requires \(p\) to be constant on each progression and the two exponential sums to be equal. These conditions give exactly the displayed expression.

It remains to establish that this expression is a valid quantile map. Define
\[
H(x)=\log\sum_{j\in\mathbb Z}
\exp\left(-\frac{j^2\mu^2}{2}-j\mu x\right).
\]
Expanding \(w\) gives
\[
g_*(z)=\frac{H(z+d)-H(z-d)}{2L}.
\]
The second derivative \(H''(x)\) is the variance of \(j\mu\) under the corresponding positive exponential weights. It is strictly positive. Hence \(g_*'(z)>0\).

Further, \(g_*\) is odd, differs from \(sz\) by a bounded periodic function, and satisfies
\[
g_*(z+\mu)=g_*(z)+\Delta.
\]
Thus
\[
(\xi_*,\xi_*+\Delta)
\overset{\rm law}{=}
(g_*(Z),g_*(Z+\mu)).
\]
The common increasing bijection preserves the Gaussian testing experiment exactly. The optimizer attains \(G_\mu\) at shift \(\Delta\).

This also proves uniqueness of the minimizing law under the stated symmetry and single-shift assumptions.

At the integer values, \(g_*(z)=sz\), so the Gaussian is the unique minimizer. At noninteger values, the sharp optimizer is non-Gaussian.

The single-shift construction alone does not establish privacy at every smaller shift. That distinction matters for the application to private statistics.

**Rating: deep.** The exact wrapped-Gaussian variational formula, its optimizer, and the arithmetic equality condition together are the mathematically strongest part of the notes.

---

## B2. Optimality among symmetric log-concave GDP noises

**Verdict. Correct for log-growth.** The log-concave perturbation argument can be completed rigorously. The published open question has statistical power as its explicit objective, so that objective requires separate treatment.

### Complete log-concave construction

The argument works for every \(L>0\). Suppose
\[
2L\Delta/\mu^2\notin\mathbb Z.
\]
Set \(\omega=2\pi/\mu\) and
\[
h(z)=-\operatorname{sgn}(\sin(\omega d))\sin(\omega z).
\]
Then \(h\) is smooth, odd, periodic, and bounded by one. Exponential tilting gives
\[
\mathbb E h(Z+d)
=-e^{-\omega^2/2}|\sin(\omega d)|<0.
\]

Take \(R>\mu\) and a smooth nonincreasing cutoff \(\eta_R\) on the positive half-line, equal to one up to \(R\) and zero beyond \(R+1\). Define for \(z\geq0\)
\[
h_R(z)=1+\eta_R(z)(h(z)-1)
\]
and extend by oddness.

The construction ensures
\[
h_R(z+\mu)\geq h_R(z).
\]
For nonnegative \(z\), this follows from periodicity, the cutoff's monotonicity and \(h(z)\leq1\). Negative progressions follow by symmetry. Progressions crossing zero lie inside the unchanged periodic region.

By dominated convergence, sufficiently large \(R\) gives
\[
\mathbb E h_R(Z+d)<0.
\]

Now take
\[
g_\theta(z)=sz+\theta h_R(z)
\]
for sufficiently small \(\theta>0\).

This is an increasing smooth bijection and satisfies
\[
g_\theta(z+\mu)-g_\theta(z)\geq\Delta.
\]

To verify log-concavity, write \(f_\theta\) for the density of \(g_\theta(Z)\). Then
\[
\log f_\theta(g_\theta(z))
=-\frac{z^2}{2}-\log g_\theta'(z)-\frac12\log(2\pi).
\]
Outside a fixed compact interval, \(g_\theta\) is affine, so the second derivative of \(\log f_\theta\) with respect to its argument equals \(-1/s^2\). On the compact interval it converges uniformly to \(-1/s^2\) as \(\theta\to0\). Therefore \(f_\theta\) is strictly log-concave for small positive \(\theta\).

Log-concavity makes threshold tests optimal. The quantile inequality therefore establishes GDP at shift \(\Delta\), and monotonicity gives the same guarantee at every smaller absolute shift.

Finally,
\[
\left.\frac{d}{d\theta}\log\mathbb E e^{Lg_\theta(Z)}
\right|_{\theta=0}
=L\mathbb E h_R(Z+d)<0.
\]
This proves strict improvement.

Combining with B1 gives
\[
\boxed{
N(0,\Delta^2/\mu^2)
\text{ minimizes }\mathbb E e^{L\xi}
\iff
2L\Delta/\mu^2\in\mathbb Z.
}
\]
The equivalence holds both for the class of symmetric log-concave full-sensitivity GDP noises and for the larger symmetric full-sensitivity GDP class.

### Relation to the published open problem

[Kuang, Gang and Xia, arXiv 2605.29388v2](https://arxiv.org/pdf/2605.29388), Theorems 1 and 2, establishes the Gaussian characterization under exact privacy exhaustion and optimizes its location parameter. **Section 7, page 29, explicitly asks whether the Gaussian strictly maximizes statistical power** under the relaxed tradeoff constraint.

For independent centered symmetric noise \(X\), the universally valid, mean-preserving construction is
\[
E_{\rm priv}=E\,e^{-X-\tau_X},
\qquad
\tau_X=\log\mathbb E e^X.
\]
Then
\[
\mathbb E_{H_1}\log E_{\rm priv}
=\mathbb E_{H_1}\log E-\tau_X.
\]
This establishes the connection to B2, assuming finite expectations and the usual universal e-value validity requirement.

For a particular null distribution with slack in its e-value expectation, the optimal shift can include the additional constant \(\log\mathbb E_{H_0}E\).

### Statistical power. A direct counterexample

Take two neighboring datasets \(D_0,D_1\), with the null concentrated on \(D_0\), the alternative concentrated on \(D_1\), and
\[
E(D_0)=1,\qquad E(D_1)=e.
\]
The log-sensitivity is \(\Delta=1\). Set \(\mu=1\) and use the rejection threshold \(c=e^2\).

For Gaussian noise with standard deviation \(v\geq1\) and validity shift \(v^2/2\), power is
\[
\Pr(E_{\rm priv}\geq c\mid D_1)
=\Phi(-1/v-v/2).
\]

At the canonical standard deviation \(v=1\), power is \(\Phi(-3/2)\). At \(v=\sqrt2\), power is \(\Phi(-\sqrt2)\), which is strictly larger.

Both mechanisms satisfy the required GDP inequality, are symmetric about their respective means, have log-concave densities, and preserve the null expectation exactly.

Thus the answer to the published general optimality question is **no**, including at an integer arithmetic parameter \(2\Delta/\mu^2=2\).

### Stronger result. Exact conditional power criterion

For fixed input e-value \(x>0\) and threshold \(c>0\), define
\[
z=\frac{\log(x/c)-s^2/2}{s}.
\]
The Gaussian's conditional power equals \(\Phi(z)\).

Within the symmetric log-concave class with the validity normalization above, the Gaussian maximizes this conditional power precisely when
\[
\boxed{
2\Delta/\mu^2\in\mathbb Z,\qquad
z\in\frac{\mu}{2}\mathbb Z_{\geq0}.
}
\]

For sufficiency, the first condition gives \(\tau_X\geq s^2/2\) by B1. For \(z=n\mu/2\geq0\), iterating the quantile inequality and using symmetry gives
\[
2g(z)=g(z)-g(-z)\geq n\Delta,
\]
so \(g(z)\geq sz\). Therefore the competing power is at most \(\Phi(z)\).

For necessity, a perturbation \(g_\theta=sz+\theta h_R\) strictly increases power whenever
\[
h_R(z)+\mathbb E h_R(Z+s)<0.
\]
This is the derivative of \(g_\theta(z)+\tau_\theta\) at zero.

* For \(z<0\), use a smooth odd nondecreasing function bounded by one and equal to \(-1\) at \(z\). Its tilted expectation is strictly below one.
* For \(z\notin(\mu/2)\mathbb Z\), use a smooth odd periodic function bounded by one and taking value \(-1\) at \(z\), followed by the cutoff construction. Again its expectation is strictly below one.
* For \(z\in(\mu/2)\mathbb Z_{\geq0}\) and noninteger \(2\Delta/\mu^2\), the sinusoidal perturbation above vanishes at \(z\) and has strictly negative tilted expectation.

Each perturbation preserves log-concavity and full-sensitivity GDP for small enough amplitude.

This characterizes pointwise power. Optimizing average power for an arbitrary alternative distribution remains a different variational problem because a single noise law must serve all input e-values.

### Prior art and novelty

* [Awan and Vadhan, *Canonical Noise Distributions and Private Hypothesis Tests*, Annals of Statistics 2023](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/23-aos2259.pdf), Definition 3.1, Lemma 3.6, Theorem 3.9 and Corollary 4.3, establishes the canonical noise recursion, its existence and the connection between tradeoff constraints and transformed quantiles.
* [Awan and Dong, NeurIPS 2022](https://arxiv.org/pdf/2206.04572), Theorem 3.3 and Example 3.4, establishes the unique log-concave canonical distribution for an infinitely divisible tradeoff family, including Gaussian DP.
* [Awan and Ramasethu, JMLR 2024](https://www.jmlr.org/papers/volume25/23-1624/23-1624.pdf), Theorem 5 and Corollary 11, establishes sharp anti-concentration at half-integer multiples of sensitivity. These results directly account for the grid appearing in the conditional power criterion.
* Their Theorem 16 proves stochastic optimality under the stronger family of constraints \(T(X,X+t)\geq G_{\mu t/\Delta}\) for **every** \(t\geq0\). Ordinary sensitivity-\(\Delta\) GDP only requires the common lower bound \(G_\mu\) for shifts up to \(\Delta\).
* [Dong, Roth and Su, *Gaussian Differential Privacy*](https://arxiv.org/pdf/1905.02383), Proposition A.3, gives the threshold characterization for log-concave noise.

I found no earlier statement of the wrapped-density exponential-moment formula or the arithmetic optimality criterion.

The practical scale of the improvement is limited. My numerical integration gives
\[
-\log\mathrm{BC}(1)=
\begin{cases}
0.0000517265,&(\mu,\Delta)=(2,1),\\
0.00521220,&(\mu,\Delta)=(3,1).
\end{cases}
\]
These are upper bounds on the attainable improvement in expected log-growth. The smaller-\(\mu\) regime suppresses the effect exponentially.

**Rating: solid for B2 independently, deep together with B1.** The conditional power criterion also gives a more precise connection to the stated open question.

**Post-training relevance: low.** The result is directly relevant to private hypothesis testing, validation and statistical evidence release. Its connection to language-model reward learning or synthetic generation requires an application using exponential utility of scalar additive noise.

---

## D. Gaussian-noised voting under one added vote

**Verdict.** The one-round divergence and directional Fisher bounds are correct and sharp when the class count is unrestricted. The adaptive composition statement requires a worst-case interpretation. There is an exact finite-round theorem for both Rényi privacy and approximate DP.

Assume a fixed public class set of size \(K\), independent Gaussian noises of common standard deviation \(\sigma>0\), and neighboring score vectors \(n,n+e_j\). Write \(\mu=1/\sigma\).

### One-round divergence theorem

For \(K\geq2\), condition on all noisy scores except that of class \(j\). Let
\[
W=\max_{i\ne j}(n_i+\sigma Z_i),\qquad
J=\arg\max_{i\ne j}(n_i+\sigma Z_i),
\qquad T=\frac{n_j-W}{\sigma}.
\]
The conditional output is either \(j\) or \(J\). Its probability of being \(j\) is
\[
q_T=\Phi(T),\qquad p_T=\Phi(T+\mu)
\]
on the respective datasets.

The conditioning variable has exactly the same distribution under both datasets. Revealing it and the winning bit gives an experiment whose \(f\)-divergence is the expectation of the conditional binary divergences. Data processing therefore proves
\[
\boxed{
D_f(M_{n+e_j}\Vert M_n)
\leq
\sup_{t\in\mathbb R}
D_f(\operatorname{Bern}(p_t)\Vert\operatorname{Bern}(q_t)).
}
\]

The reverse direction has the same supremum by complementing the bit and substituting \(t\mapsto-t-\mu\).

This holds for convex \(f\) with \(f(1)=0\), allowing extended-real divergences.

**Tie-breaking.** Every pairwise score difference is a nondegenerate Gaussian, so the probability of any tie is zero. Any measurable tie-breaking rule gives the same output law. With finite-precision or discrete noise, ties require a separate analysis and a fixed data-independent rule.

**Only one class.** For \(K=1\), the mechanism always returns that class. All divergences and its Fisher information are zero. The maximum over competing classes is unnecessary in this case.

**Sharpness.** Give \(K-1\) competitors identical means. If \(b_N=\Phi^{-1}(1-1/N)\), then the maximum of \(N\) standard Gaussians minus \(b_N\) converges in probability to zero. Set the distinguished mean to \(\sigma(b_{K-1}+t)\). The observable event that the distinguished class wins converges to the desired Bernoulli experiment. Data processing in the opposite direction establishes sharpness in the limit.

Integer vote counts also permit subsequences approaching each \(t\), since \(b_N\to\infty\) and \(b_{N+1}-b_N\to0\). A bound on the total number of votes would restrict this construction.

### Fisher information

In the direction of the added coordinate, the conditional Fisher information is
\[
\frac1{\sigma^2}
\frac{\phi(T)^2}{\Phi(T)\Phi(-T)}.
\]

The scalar inequality admits a short proof. Define
\[
A(t)=\int_0^\infty e^{-u^2/2+tu}\,du.
\]
Then
\[
\Phi(t)=\phi(t)A(t),\qquad
\Phi(-t)=\phi(t)A(-t).
\]
Cauchy–Schwarz gives
\[
A(t)A(-t)\geq A(0)^2=\pi/2.
\]
Therefore
\[
\boxed{\phi(t)^2\leq\frac2\pi\Phi(t)\Phi(-t),}
\]
with equality exactly at \(t=0\).

Revealing the competing scores can only increase Fisher information, giving
\[
\boxed{I_j(n)\leq\frac{2}{\pi\sigma^2}.}
\]
The large-class construction at \(t=0\) attains this in the limit.

This is a directional statement. For two classes the exact maximum in the add-one direction is \(1/(\pi\sigma^2)\), since the difference noise has variance \(2\sigma^2\).

### Exact finite-round RDP theorem

For \(\alpha>1\), define
\[
r_\alpha(\mu)=
\frac1{\alpha-1}\log
\sup_t\left[
p_t^\alpha q_t^{1-\alpha}
+(1-p_t)^\alpha(1-q_t)^{1-\alpha}
\right].
\]

Suppose that in each of \(k\) adaptive rounds, conditional on any common transcript, the two score vectors differ by one added or removed vote, and fresh independent Gaussian noise is used. Then
\[
\boxed{D_\alpha(P_{1:k}\Vert Q_{1:k})
\leq k r_\alpha(\mu).}
\]

More generally, for deterministic round-dependent noise scales it is bounded by \(\sum_i r_\alpha(\mu_i)\).

**Proof.** Apply the one-round theorem to \(f(x)=x^\alpha-1\), then take logarithms. Conditional likelihood-ratio moments satisfy
\[
\mathbb E_Q[R_i^\alpha\mid\mathcal H_{i-1}]
\leq e^{(\alpha-1)r_\alpha(\mu)}.
\]
Iterating conditional expectation proves the assertion. Repeating the same nearly optimal binary experiment proves sharpness over unrestricted class counts.

For every finite \(\alpha>1\) and \(\mu>0\),
\[
r_\alpha(\mu)<\frac{\alpha\mu^2}{2}.
\]
Indeed, at every finite threshold the Gaussian likelihood ratio has nonzero conditional variation within the threshold cells, giving strict Jensen inequality. The binary divergence tends to zero at either infinite threshold, so the supremum is attained.

For fixed \(\alpha\),
\[
r_\alpha(\mu)=\frac{\alpha\mu^2}{\pi}+O_\alpha(\mu^3)
\quad(\mu\to0).
\]
The uniformity in the threshold follows from the Gaussian likelihood-ratio moment argument used below.

At large orders,
\[
\lim_{\alpha\to\infty}
\frac{r_\alpha(\mu)}{\alpha\mu^2/2}=1.
\]
For the lower bound take \(t=-\alpha\mu\) and use the Gaussian tail expansion in the first term of the binary Rényi formula. Gaussian data processing gives the upper bound.

Thus the unrestricted-class zCDP parameter remains \(\mu^2/2\).

A directly computable approximate-DP consequence is
\[
\boxed{
\delta_k(\varepsilon)\leq
\inf_{\alpha>1}
\frac{(\alpha-1)^{\alpha-1}}{\alpha^\alpha}
e^{(\alpha-1)(kr_\alpha(\mu)-\varepsilon)}.
}
\]
This follows by maximizing \((x-e^\varepsilon)_+/x^\alpha\) over \(x>0\).

I independently reproduced the numerical examples in the notes using this conversion.

| \(\sigma\) | Rounds | Binary RDP bound on \(\varepsilon\) | Gaussian RDP bound |
|---:|---:|---:|---:|
| 40 | 1,000 | 2.8063 | 3.6170 |
| 10 | 100 | 3.6681 | 4.7284 |
| 4 | 100 | 10.7448 | 14.1305 |

Here \(\delta=10^{-5}\). These numbers are numerical optimizations of valid accounting formulas. The numerical search itself does not furnish interval-certified upper bounds.

### Exact finite-round approximate-DP theorem

A stronger characterization is available directly in terms of the hockey-stick divergence. It handles adaptive threshold choice exactly.

Fix \(\lambda=e^\varepsilon\), and define
\[
V_0(x)=(x-\lambda)_+.
\]
Recursively define
\[
\boxed{
V_{i+1}(x)=\sup_{t\in\mathbb R}
\left[
q_t V_i\left(x\frac{p_t}{q_t}\right)
+(1-q_t)V_i\left(x\frac{1-p_t}{1-q_t}\right)
\right].
}
\]

Then the optimal worst-case guarantee over unrestricted class counts and score vectors is
\[
\boxed{\delta_k^*(\varepsilon)=V_k(1).}
\]

**Proof.** Under \(Q\), let \(x\) be the likelihood ratio accumulated so far. Revealing the competing scores leaves \(x\) unchanged, because their conditional law is common. The winning bit then multiplies \(x\) by \(p_t/q_t\) or by \((1-p_t)/(1-q_t)\). Backward induction proves the upper bound.

For tightness, an adaptive binary strategy with finitely many rounds has finitely many decision nodes. At each node, approximate the selected threshold by the equal-competitor Gaussian maximum construction. The distinguished winner bit is observed from the released class. A common sufficiently large class count approximates all nodes, with the scores selected according to the preceding outputs. The terminal hockey-stick divergence converges to that of the binary strategy. Arbitrarily close maximizers give equality of the suprema.

The same recursion handles reversed adjacency by complementing the bit.

For one round, optimizing \(p_t-\lambda q_t\) gives
\[
V_1(1)=
\Phi\left(\frac\mu2-\frac{\varepsilon}{\mu}\right)
-e^\varepsilon
\Phi\left(-\frac\mu2-\frac{\varepsilon}{\mu}\right).
\]
This is precisely the Gaussian privacy profile.

For \(k\geq2\), \(\mu>0\) and finite \(\varepsilon\), the recursion gives a strictly smaller worst-case hockey-stick divergence than the full \(k\)-dimensional Gaussian experiment. To prove strictness, reveal the first threshold bit and all remaining unquantized Gaussian observations. The optimal full Gaussian likelihood-ratio test uses a threshold on the first observation that depends continuously on the remaining observations. A single fixed first bit cannot recover that test. Strictness follows from uniqueness of the Neyman–Pearson test almost surely. Continuity in the first threshold, including its two infinite limits, makes the inequality strict after optimization.

This is a useful finite-round improvement with no Gaussian-limit approximation.

### Adaptive composition limit

The statement that every adaptive composition converges to the same GDP experiment is false. A one-class mechanism has zero privacy loss for every \(k\). Even a fixed two-class mechanism at balanced scores has a smaller local information coefficient.

The precise worst-case assertion is
\[
\boxed{
\lim_{k\to\infty}
\delta_k^*(\varepsilon)
=\delta_{G_{\sqrt{2/\pi}\,c}}(\varepsilon),
\qquad \mu_k=c/\sqrt{k}.
}
\]

Here is a proof covering arbitrary adaptive choices, including thresholds escaping to infinity.

Let \(R\) be a one-step likelihood ratio under the baseline law. Every binary threshold experiment is a post-processing of the Gaussian likelihood ratio
\[
H_\mu=\exp(\mu Z-\mu^2/2).
\]
In particular,
\[
R=\mathbb E[H_\mu\mid B].
\]

For each fixed finite moment order, Taylor expansion of \(H_\mu\) and conditional expectation contraction give, uniformly over thresholds,
\[
R-1=\mu\mathbb E[Z\mid B]+O_{L^p}(\mu^2).
\]
Consequently,
\[
\mathbb E(R-1)^2
=\mu^2 I(t)+O(\mu^3),\qquad
\mathbb E|R-1|^3=O(\mu^3),
\]
where \(I(t)=\phi(t)^2/(\Phi(t)\Phi(-t))\).

Let
\[
v_\mu=\sup_t\mathbb E(R-1)^2
=\frac2\pi\mu^2+O(\mu^3).
\]

For each adaptive step, denote its conditional second central moment by \(v_i\). Augment the experiment with an independent conditional Gaussian likelihood ratio of variance parameter
\[
b_i=\log\frac{1+v_\mu}{1+v_i}\geq0.
\]
The augmented increment is
\[
U_i=R_i\exp(\sqrt{b_i}Z_i-b_i/2).
\]
It has conditional mean one, conditional second central moment exactly \(v_\mu\), and conditional third absolute central moment \(O(\mu^3)\), uniformly in the history.

For fixed real \(u\), Taylor expansion of \(x^{iu}\) around one gives
\[
\mathbb E[U_i^{iu}\mid\mathcal H_{i-1}]
=1+\frac{iu(iu-1)}2v_\mu+O_u(\mu^3).
\]
The remainder bound holds globally because \(x^{iu}\) is bounded near zero and its Taylor remainder is controlled away from zero.

Iterating conditional expectations and using \(k\mu_k^3\to0\) shows that under \(Q\),
\[
\sum_i\log U_i
\Rightarrow N(-v/2,v),
\qquad v=2c^2/\pi.
\]
The terminal likelihood ratios have uniformly bounded second moments, since
\[
\mathbb E_Q\prod_i U_i^2=(1+v_\mu)^k.
\]
Uniform integrability gives convergence of the hockey-stick divergences. Removing the auxiliary observations can only decrease them. This proves the adaptive upper limit.

For the lower limit, repeat the binary threshold \(t=0\). Its Fisher information is \(2/\pi\), so the same expansion without augmentation gives the matching Gaussian likelihood-ratio limit. The voting approximation establishes sharpness.

This proof also explains why the one-step Fisher calculation alone is insufficient.

### Exact GDP at fixed class count

There is an additional distinction concerning finite-round GDP guarantees.

For fixed \(K\geq2\), unrestricted score vectors and one added vote, the smallest uniform GDP parameter is exactly
\[
\boxed{\mu_K=\mu\sqrt{1-1/K}.}
\]

For the upper bound, project the noisy score vector onto the orthogonal complement of the all-ones vector. Argmax is invariant under this projection, and the projected shift has Euclidean norm \(\sqrt{1-1/K}\).

For the lower bound, put the distinguished class \(b\) standardized units below each competitor. Its baseline winning probability is
\[
q_b=\Pr(Z_1-Z_i\geq b,\quad i=2,\ldots,K).
\]
As \(b\to\infty\),
\[
\log q_b=-\frac{K-1}{2K}b^2+O_K(\log b).
\]
The upper bound follows by averaging the competitors. The lower bound follows by integrating Gaussian density on a box of side proportional to \(1/b\) around the minimum-norm feasible point
\[
((K-1)b/K,-b/K,\ldots,-b/K).
\]

The neighboring winning probability is \(q_{b-\mu}\). Gaussian tail inversion gives
\[
\Phi^{-1}(q_{b-\mu})-\Phi^{-1}(q_b)
\longrightarrow\mu\sqrt{1-1/K}.
\]
Every GDP guarantee must bound this difference.

Repeating the rare winning event independently in \(k\) rounds establishes the exact uniform parameter \(\sqrt{k}\mu_K\). The Gaussian composition upper bound matches it.

Thus, with unrestricted \(K\), the exact finite-\(k\) GDP parameter remains \(\sqrt{k}\mu\), even though the worst-case privacy profile converges at each fixed \(\varepsilon\) to the smaller parameter derived above. The extreme tails determine the former.

### Replacement adjacency

The normal PATE adjacency changes two histogram coordinates. The conditioning argument for one added vote does not apply directly.

For two classes, releasing the argmax is exactly a Gaussian threshold experiment with standardized shift \(\sqrt2\mu\) under vote replacement.

For three classes the universal directional factor \(2/\pi\) fails. Consider unit noise and scores \((0,0,-h)\) perturbed in direction \((1,-1,0)\). If \(p(h)\) is the first class's winning probability and \(d(h)\) its directional derivative, direct Gaussian integration gives
\[
p(h)=\frac13+
\int_0^h\frac{e^{-x^2/4}}{2\sqrt\pi}
\Phi(-x/\sqrt6)\,dx,
\]
\[
d(h)=\frac1{\sqrt\pi}
\Phi(\sqrt{2/3}\,h)
+\frac{e^{-h^2/4}}{2\sqrt\pi}\Phi(-h/\sqrt6).
\]
The Fisher information is \(2d(h)^2/p(h)\).

At \(h=3.3\), numerical integration gives approximately \(1.2733100\), exceeding \(4/\pi\approx1.2732395\). The strict inequality also follows analytically for sufficiently large \(h\) from the Gaussian Mills expansion. In that expansion,
\[
\tfrac12-p(h)=\Theta(e^{-h^2/3}/h^2),\qquad
1/\sqrt\pi-d(h)=O(e^{-h^2/3}/h^3).
\]
The denominator correction dominates.

I could verify the failure of the proposed replacement factor. I could not reproduce the specific value \(1.2799\) quoted in the notes.

### Prior art and novelty

There is significant prior art on the factor \(2/\pi\).

* [Barnes, Han and Özgür, *A Geometric Characterization of Fisher Information from Quantized Samples*, Allerton 2018](https://web.stanford.edu/~aozgur/FisherAllerton.pdf), Section IV, Theorem 3 and the calculation immediately following it, explicitly derives the maximum Gaussian one-bit Fisher information \(2/(\pi\sigma^2)\).
* [Hu et al., *Privacy Amplification for the Gaussian Mechanism via Bounded Support*](https://arxiv.org/pdf/2403.05598), Section 4.1 immediately following Theorem 4.2, displays the Gaussian stochastic-sign Fisher information formula underlying D.
* [Jin and Dai, *Noisy SIGNSGD Is More Differentially Private Than You (Might) Think*, ICML 2025](https://openreview.net/pdf?id=thCqMz1ZXw), Theorem 1, Theorem 2 and Remark 2, treats Gaussian sign compression and explicitly states the asymptotic \(\sqrt{2/\pi}\) GDP factor and corresponding \(\pi/2\) increase in training steps. Their vector setting and extremizer argument differ from adaptive voting. This is an important overlap.
* [Papernot et al., *Scalable Private Learning with PATE*, ICLR 2018](https://arxiv.org/pdf/1802.08908), Theorem 6, Propositions 7, 8 and 10, gives the data-dependent GNMax analysis and the data-independent RDP guarantee \(\alpha/\sigma^2\) under vote replacement.
* [Lebensold, Precup and Balle, AISTATS 2024](https://arxiv.org/pdf/2402.06137), Theorem 8 and Appendix Theorem 12, gives Gaussian report-noisy-max pure-DP bounds for bounded queries. Bounded score ranges are an important additional assumption.
* [Wu et al., *Privacy-Preserving In-Context Learning for Large Language Models*](https://arxiv.org/pdf/2305.01639), Section 3.1 and Appendix B.1, Theorem 3, analyzes Gaussian voting by the full noisy histogram and replacement sensitivity \(\sqrt2\).
* [Xia et al., *Tight and Practical Privacy Auditing for Differentially Private In-Context Learning*](https://arxiv.org/pdf/2511.13502), Lemma 3.1 and its appendix proof, analyzes the Gaussian difference statistic in the binary voting setting.
* [Dong, Durfee and Rogers, ICML 2020](https://proceedings.mlr.press/v119/dong20a/dong20a.pdf), Theorem 3, supplies a close methodological precedent for exact adaptive composition through a recursion over binary experiments.
* [Dong, Roth and Su](https://arxiv.org/pdf/1905.02383), Theorem 3.2, Corollary 3.3 and Theorem 3.5, provides the general testing-based composition and central limit framework. [Mironov](https://arxiv.org/pdf/1702.07476), Propositions 4 and 7, supplies adaptive RDP composition and the Gaussian Rényi formula.

I found no earlier statement combining the multiclass add-one reduction, sharp unrestricted-class binary RDP envelope, exact adaptive hockey-stick recursion and adaptive Gaussian limit.

**Rating: easy remark for the original one-round Fisher bound, solid for the strengthened finite-round and adaptive results.**

**Post-training relevance: high, conditional on adjacency.** Private prediction, dynamically selected reward labels and teacher-vote aggregation are natural applications. The privacy improvement directly applies when one person's participation contributes one extra vote. Standard PATE partitions and many private in-context learning constructions allow an existing prediction to change classes. Those applications need the replacement analysis. The numerical improvements in the notes cannot automatically be transferred to them.

---

## Ranking

| Rank | Result | Mathematical value | Post-training relevance | Prior-art overlap |
|---|---|---|---|---|
| 1 | B1 and B2, including the explicit optimizer and power criterion | Deep | Low | Low to medium |
| 2 | A1 and A2, including the exact transition and its asymptotic order | Solid | Medium to high | Medium to high |
| 3 | D with exact finite-round composition and adaptive limit | Solid | High under add/remove voting | Medium to high |
| 4 | D restricted to the original Fisher inequality and one-round reduction | Easy remark | Medium | High |

For a thesis specifically centered on private language-model post-training, my ranking is **A1+A2, strengthened D, B1+B2**. For mathematical originality independently of that application, **B1+B2 ranks first**.