> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

PARTIAL

# Moment comparison under negative association

Let \(V_i=\exp(a_i Z_i-a_i^2/2)\) for independent standard normal \(Z_i\).
Write \(V^A=\prod_{i\in A}V_i\) and \(F_\mu=\sum_A\mu(A)V^A\).
All expectations outside the sampling law are over the Gaussian variables.

**Theorem.** If \(\pi\) is negatively associated and \(3/2\le p<2\), then
\[
 \mathbb E F_\pi^p\le\prod_i\mathbb E(1-q_i+q_iV_i)^p
 \tag{1}
\]
in each of the following cases.

* There are at most three coordinates with \(a_i\ne0\).
* \(|S\cap\{i:a_i\ne0\}|\le2\) almost surely.
* \(\max_i(e^{a_i^2}-1)\le\epsilon_n\) for some \(\epsilon_n>0\) depending
  only on dimension, uniformly over the law and \(p\).

Discard zero signals. The first two cases extend to laws admitting a removal
order in which, until three coordinates remain, each removed coordinate
can occur with at most one other remaining coordinate at a time.
The removal proof uses only stochastic domination of the remaining law
given selection of the removed coordinate by its unconditional marginal.

## 1. A scalar comparison for Gaussian mixtures

For any probability law \(\mu\), let \(D=F_\mu\). Then
\[
                  \mathbb E D^{p-2}\le\mathbb E D^p. \tag{2}
\]
All real moments are finite, since \(\log D\) is a Lipschitz convex function
of the normal vector. Indeed its gradient is a convex combination of the
vectors \((a_i1_{i\in A})_i\), and its Hessian is their covariance matrix
under the weights proportional to \(\mu(A)V^A\).

We give the Gaussian quantile argument in detail. Assume \(D\) is nonconstant.
By changing Gaussian signs take all \(a_i\ge0\). The distribution of
\(h=\log D\) is atomless since it is strictly increasing in some coordinate.
Its support is an interval by continuity and full support of the Gaussian.
For \(G\) standard normal we can write \(h\) in distribution as \(H(G)\)
for an increasing convex function \(H\). Here is a proof of convexity.

Denote the normal distribution function and density by \(\Phi,\varphi\).
For a positive integer \(k\), define for \(z=(x,y)\in\mathbb R^{d+1}\)
\[
 u(t,z)=\Phi^{-1}\mathbb E\Phi\big(k[y-h(x+\sqrt t\,Z)]\big),
 \qquad 0\le t\le1,
\]
where \(Z\) is a fresh standard normal vector of dimension \(d\).
This solves \(u_t=(\Delta_x u-u|\nabla_x u|^2)/2\) for \(t>0\) by the
heat equation. Its full spatial gradient is uniformly bounded by the
Lipschitz constant of \(k[y-h(x)]\), by differentiation and Jensen's
inequality for the concave function \(\varphi\circ\Phi^{-1}\)
(its derivative is \(-\Phi^{-1}\)). In particular
\(|u(t,z)|\le C(1+|z|)\) uniformly by continuity at the origin.

To see that concavity persists, put \(m=(z+w)/2\) and
\(J=u(t,m)-(u(t,z)+u(t,w))/2\).
Add \(P=\epsilon e^{Kt}(1+|z|^2+|w|^2)\) to \(J\).
If \(J+P\) first touches zero, it does so at a finite spatial minimum at
positive time, by linear growth and initial concavity. At that point the
gradients of \(u\) at \(z,w\) differ from the gradient at \(m\) by
\(4\epsilon e^{Kt}z,4\epsilon e^{Kt}w\), respectively. Write
\(\mathcal D=\sum_{\ell=1}^d(\partial_{z_\ell}+\partial_{w_\ell})^2\).
The equation implies there that
\[
 (\partial_t-\mathcal D/2)J
 \ge -|\nabla_x u(t,m)|^2 J/2-C'P .
\]
Indeed replacing each squared gradient by the midpoint value costs at
most a constant times \(\epsilon e^{Kt}(|z|+|z|^2+|w|+|w|^2)\) by the
two bounds on \(u\) and its gradient. Also
\((\partial_t-\mathcal D/2)P\ge(K-2d)P\).
Choosing \(K>C'+2d\) contradicts the nonpositive value of this operator
on \(J+P\) at first contact. Letting \(\epsilon\) decrease to zero gives
midpoint concavity and hence concavity. At \(t=1,x=0\), letting \(k\)
increase to infinity shows that \(y\mapsto\Phi^{-1}\mathbb P(h(Z)\le y)\)
is concave on the interior of the support. Its inverse is \(H\).

Choose \(s>0\) so that \(s^2/2=\mathbb E D\log D\), positive by strict
convexity. Put \(B=\exp(sG-s^2/2)\) and couple \(D=\exp H(G)\).
Then \(\mathbb E B=\mathbb E D=1\) and
\(\mathbb E B\log B=\mathbb E D\log D\).
Unless \(D=B\) almost surely, \(D-B\) has signs \(+,-,+\) in that order,
allowing zeros. Convexity of \(H(g)-sg+s^2/2\) gives at most two sign
changes. Equal means require both signs. A single change at \(D=B=c\)
is impossible because \(x\log x-(1+\log c)x\) decreases below \(c\) and
increases above \(c\), giving a strict difference of expectations.

Set \(f(x)=x^{3/2}-x^{-1/2}\). Its derivative at \(e^v\) is
\((3e^{v/2}+e^{-3v/2})/2\), strictly convex in \(v\).
Subtract a linear combination of \(x\) and \(x\log x\) from \(f\) to get
a function \(f_0\) whose derivative vanishes at the two crossing values.
This subtracts the secant line from \(f'(e^v)\), so \(f_0'\) has signs
\(+,-,+\). Both variables are increasing in \(G\), whence
\(f_0(D)\ge f_0(B)\) pointwise. Thus \(\mathbb E f(D)\ge\mathbb E f(B)=0\)
by the lognormal moment formula. This proves (2) at \(p=3/2\).
For larger \(p<2\), convexity of \(s\mapsto\mathbb E D^s\) and its equal
values at zero and one give (2). The constant case is immediate.

## 2. A weighted second moment under stochastic domination

Say \(\nu\preceq\mu\) if every increasing function has expectation under
\(\nu\) at most its expectation under \(\mu\). Write \(L=F_\mu,N=F_\nu\).
We prove
\[
                   \mathbb E N^2 L^{p-2}\le \mathbb E L^p \tag{3}
\]
when \(\nu\preceq\mu\) and either the ground set has size at most two
or \(\nu\) is supported on sets of size at most one.

Here is a useful reduction for any downward closed family \(\mathcal A\)
supporting \(\nu\). For each strict total order of \(\mathcal A\), map
each input set \(S\) to the highest ranked \(T\in\mathcal A\) with
\(T\subseteq S\). It suffices to check (3) for the output laws of these
maps with input law \(\mu\). In fact \(\nu\) belongs to their convex hull.
For every real function \(c\) on \(\mathcal A\), the increasing function
\(S\mapsto\max_{T\in\mathcal A,\,T\subseteq S} c(T)\) majorizes \(c\)
on \(\mathcal A\). Its expectation under \(\mu\) is attained as the
expectation of \(c\) under one output law, by ordering according to \(c\).
Separation of a point from a compact convex hull proves the assertion.
The left side of (3) is convex in \(\nu\) for fixed \(\mu\).

Whenever an output rule keeps \(i\) on every input containing \(i\),
we may fix \(V_i=v>0\), reweight input probabilities by \(v^{1_{i\in S}}\),
and erase \(i\) from input and output. Both polynomials have the same
normalizing factor \(1-\mu(i\in S)+v\mu(i\in S)\). After division by it,
the reduced output law is dominated by the reduced input law because
the output is a subset of the input. Thus (3) in the reduced problem
implies the original bound after multiplying by the factor to power \(p\)
and integrating over \(V_i\).

For outputs of size at most one, take \(\mathcal A\) to consist of the
empty set and all singletons. If the empty set ranks first then (2)
applies. Otherwise the highest singleton is always kept when present.
The preceding reduction proves (3) by induction on dimension, including
the trivial case of dimension zero.

For two coordinates use all four subsets as \(\mathcal A\). Unless the
pair ranks first, all outputs have size at most one. If it ranks first
and a singleton ranks above the empty set, its coordinate is always kept
when present. This leaves just the rule keeping the pair and sending
both singletons to the empty set.

Write \(c=\mu(\{1,2\})\), \(R=cV_1V_2\), \(d=1-c\). In the remaining
case \(L=A+R,N=d+R\), where \(A\) has nonnegative coefficients and
\(\mathbb E A=d\). Take \(d>0\), since \(d=0\) gives equality.
With \(r=p-1\), (2) applied to \(A/d\) gives
\[
 \mathbb E(A-d)^2 A^{p-2}\le 2\mathbb E(A-d)A^r.
\]
The left side decreases weakly when its weight changes to \(L^{p-2}\).
The right side increases weakly when its weight changes to \(L^r\).
Indeed \(L^r-A^r\) is coordinatewise increasing. In log coordinates,
\(\partial_i R=R\) and \(0\le\partial_i A\le A\), so
\[
 \partial_i(L^r-A^r)/r
 = L^{r-1}R+(L^{r-1}-A^{r-1})\partial_i A
 \ge L^r-A^r\ge0.
\]
Increasing functions of independent variables have nonnegative covariance,
by the independent-copy covariance formula in one variable and induction
using conditional covariance. Apply this to \(A,L^r-A^r\).
Since \(L-N=A-d\), expanding the resulting inequality gives (3).

## 3. Adding a coordinate

For an independent mean-one lognormal \(V\), put \(m(u)=\mathbb E(1-u+uV)^p\).
The scalar lemma in Section 3 of the supplied review gives that
\(s\mapsto m(\sqrt{s})\) is nondecreasing and concave on \([0,1]\).
For completeness, \(m'(0)=0,m''\ge0\), and for nonconstant \(V\) one
has \(m''''>0\). These derivatives exist up to the endpoints by the bound
\(1-u+uV\ge\min(1,V)\) and finiteness of all lognormal moments.
The derivative of \(m'-um''\) is \(-um'''\), so its minimum is at
an endpoint. At zero it vanishes. At one, writing
\(\alpha=p-1,\beta=2-p,t=\operatorname{Var}(\log V)\), its value divided
by \(p\mathbb E V^{p-1}\) is
\[
 \beta(e^{\alpha t}-1)-\alpha(e^{\beta t}-1)\ge0
\]
by \(\alpha\ge\beta\). This proves concavity by differentiation on
\((0,1)\) and continuity. Constant \(V\) gives constant \(m\).

Remove coordinate \(j\) and let \(\mu\) be the remaining marginal.
When \(q_j>0\), let \(\nu\) be the remaining law given \(j\in S\).
Negative association applied to \(1_{j\in S}\) and any increasing
function of the other coordinates gives \(\nu\preceq\mu\).
With \(L,N\) as in Section 2, put \(U=q_j N/L\in[0,1]\). Then
\[
 F_\pi=L(1-U+UV_j),\qquad
 \frac{\mathbb E L^p U^2}{\mathbb E L^p}\le q_j^2
\]
whenever (3) holds. Jensen's inequality under density
\(L^p/\mathbb E L^p\), with \(V=V_j\) in \(m\), gives
\[
                 \mathbb E F_\pi^p=\mathbb E[L^p m(U)]
                    \le \mathbb E L^p\,m(q_j).
\]
The case \(q_j=0\) gives equality in this step. Negative association
passes to marginals directly from its definition. Repetition proves the
first two cases of (1).

For example, on three coordinates assign each set of size \(0,1,2,3\)
respective mass \(1,3,2,2\) divided by 18. The singleton, pair and triple
inclusion probabilities are \(1/2,2/9,1/9\). For one coordinate against
the other two, the nonconstant increasing events on those two are the
two singletons' inclusion events, their intersection and their union.
Their probabilities conditional on selection of the first coordinate are
\(4/9,4/9,2/9,2/3\), bounded by \(1/2,1/2,2/9,7/9\), respectively.
Symmetry and decomposition into level sets prove negative association.
The conditional covariance is \(2/9-(4/9)^2=2/81>0\), so the covariance
condition under all positive reweightings fails by taking that weight to infinity.

## 4. Uniform small signals in every fixed dimension

Discard deterministic coordinates, which factor out. Write
\(z_i=e^{a_i^2}-1\le\epsilon\le1,\ w_i=q_i^2 z_i,\ d_i=(1-q_i)/q_i\),
\(b=p-3/2,\ R=p(p-1)/2\), and
\[
 c_A=\frac{\mathbb P(A\subseteq S)}{\prod_{i\in A}q_i},\quad
 \delta_{ij}=1-c_{ij},\qquad c_{ij}=c_{\{i,j\}}.
\]
By negative association \(0\le c_A\le1\) and \(c_A\) decreases under
inclusion. Join \(i,j\) by an edge if \(c_{ij}\le1/4\).
For an edge, \(1-q_i\ge\delta_{ij}q_j\) by the union bound, and
\(d_i d_j\ge\delta_{ij}^2\) by Cauchy-Schwarz. Define
\[
 B=\sum_{i<j} w_i w_j\delta_{ij}(c_{ij}+b),\qquad
 D=\sum_{ij\ {\rm edge}} w_i w_j(d_i w_i+d_j w_j),
\]
counting each edge once. We show that the log gap
\(H=\log\mathbb E Y^p-\log\mathbb E X^p\), with
\(X=F_\pi,\ Y=\prod_i(1-q_i+q_i V_i)\), satisfies
\[
 H\ge (3/8) B+(9/32)(1-4/9)D-O_n(\epsilon)(B+D). \tag{4}
\]
All bounds below are uniform for \(3/2\le p\le2\).

**Derivative bounds.** For \(J\) of size at least two, let
\(G_J=(\prod_{i\in J}q_i^{-2}\partial_{z_i})H\) with outside signals zero.
By repeated use of the fundamental theorem of calculus, \(H\) is the sum
over such \(J\) of \(w_J=\prod_{i\in J}w_i\) times the average of \(G_J\)
on the box \(\prod_{i\in J}[0,z_i]\). Lower dimensional terms vanish for
zero or one signal. We omit zero volume terms.

We use that \(G_J,\ q_i^{-1}\partial_{z_i}G_J,\ q_i^{-1}\partial_{z_i}^2G_J\)
for \(i\in J\) are bounded and Lipschitz in \(p,(q_j),(c_A)\) for fixed
signals, with constants depending only on \(n\). To verify this, set
\(T_i=v_i^2\partial_{v_i}^2/2\). The \(k\)-th \(z_i\) derivative of
an expectation acts inside it by
\((1+z_i)^{-k}T_i(T_i-1)\cdots(T_i-k+1)\), by the Gaussian heat equation
in time \(\log(1+z_i)\). For \(k=1\) this differentiates twice in \(v_i\).
For \(k=2,3\) each term has at least three derivatives there, since the
operator is a sum of multiples of \(v_i^l\partial_{v_i}^l\) and annihilates
degrees zero through two. Each \(v_i\) derivative supplies one factor \(q_i\)
in the chain rule by multiaffinity and the expansion
\[
 F_\pi(v)=\sum_{A\subseteq J} c_A\prod_{i\in A}q_i(v_i-1).
\]
These factors also suffice in products from differentiating the logarithm.
After cancellation all expressions involve bounded coefficients, Gaussian
expectations of polynomials times powers of \(F_\pi\), and denominators
made from \(\mathbb E F_\pi^p\ge1\). The product of the \(\min(1,V_i)\)
and the product of the \(\max(1,V_i)\) bound \(F_\pi\) below and above.
They have uniformly bounded moments of every fixed real order. This
justifies differentiation, continuity at zero signals and the Lipschitz
assertions by taking differences of the expressions (including powers by
the mean value theorem). The bounds extend to parameter limits after
cancellation. The same reasoning applies to a single log moment.

For disjoint \(A,C\) we have
\[
 0\le c_A c_C-c_{A\cup C}
 \le\sum_{i\in A,j\in C}
 \frac{\delta_{ij}}{\prod_{k\in(A\cup C)\setminus\{i,j\}} q_k}.
 \tag{5}
\]
Indeed the negative covariance of two inclusion indicators is bounded
by the negative covariance of the two counts, since count minus inclusion
indicator is increasing on each block. Divide by the marginal products.
Consequently splitting \(J\) into independent blocks across nonedges
changes \(w_J G_J\) by \(O_n(\epsilon B)\) when \(|J|\ge3\).
Here all cross pairs must be nonedges. Apply (5) to each changed coefficient
and use \(w_k/q_k\le\epsilon\) on remaining indices and \(c_{ij}>1/4\).
For independent blocks the mixed log derivative vanishes.

**Pairs.** At zero \(G_{ij}=R\delta_{ij}(c_{ij}+2b)\).
For a nonedge its variation on the box is \(O_n(\epsilon\delta_{ij})\)
by the derivative bounds compared with independence. For an edge its
box average is
\[
 G_{ij}(0)+(9/32)(d_i w_i+d_j w_j)
 +O_n(\epsilon)(c_{ij}+b+d_i w_i+d_j w_j). \tag{6}
\]
Write \(P_l=p(p-1)\cdots(p-l+1)\).
At zero the mixed coefficient of the raw moment divided by \(q_i^2 q_j^2\)
is \(R c_{ij}^2+P_3 c_{ij}+P_4/4\) by the operators above. Subtracting
from the product value gives the stated log gap coefficient.
At \(b=c_{ij}=0\) that gap coefficient vanishes, so the next coefficient
of the log gap agrees with that of the raw difference. For \(z_i^2 z_j\)
divided by \(q_i^2 q_j^2\) it is
\[
 R(P_3 q_i/2+P_4 q_i^2/8)-P_5 q_i/4-P_6 q_i^2/16
 =(9/32)q_i(1-q_i),
\]
using \(T_i(T_i-1)=v_i^3\partial_{v_i}^3+v_i^4\partial_{v_i}^4/4\).
These zero-signal calculations are polynomial identities, so substituting
\(c_{ij}=0\) in the coefficients works for all \(q_i,q_j\).
Changing \(b,c_{ij}\) costs \(O_n(q_i(b+c_{ij}))\) in the initial slope
of \(G_{ij}\) in \(z_i\), by polynomiality after division by \(q_i\).
The second derivative in \(z_i\) is \(O_n(q_i(1-q_i+b+c_{ij}))\).
Indeed its normalized expression vanishes at \(q_i=1,q_j=0,b=c_{ij}=0\).
To see this, at \(q_j=0\) after cancellation, differentiating the log
moment once in \(z_j\) and dividing by \(q_j^2\) gives
\(R\mathbb E V_i^{p-2}/\mathbb E V_i^p=R\) at these parameters,
independently of both signals. This follows by \(T_j\) and
\(\mathbb E V_j^2=1+z_j\). Apply Lipschitz continuity and
\(q_j\le4(1-q_i)/3\). Finally \(\partial_{z_i}\partial_{z_j}G_{ij}\)
is \(O_n(q_i q_j)\) by the same operator argument. Taylor expansion
along the axes and integration of the cross derivative now give (6),
since \(q_i z_i q_j z_j\le(4/3)\epsilon d_i w_i\).

**Larger sets.** We bound each box contribution with \(|J|\ge3\).
Disconnected graphs cost \(O_n(\epsilon B)\) by (5). If there are two
disjoint edges with respective weight products \(u,v\), then
\(D\ge(3/2)(u^{3/2}+v^{3/2})\) by \(x+y\ge2\sqrt{xy}\) and \(d_i d_j\ge9/16\).
Hence \(w_J\le uv\le\epsilon D\), sufficient by boundedness.
A connected graph with pairwise intersecting edges is a star or a
triangle, as is seen by considering two incident edges.

For a star with center \(h\), replacing \(z_h\) by zero in \(G_J\)
costs \(O_n(q_h z_h w_J)\) after weighting, hence \(O_n(\epsilon D)\).
Indeed for two distinct leaves \(i,k\), \(w_k\le(4/3)\epsilon(1-q_h)\),
leaving the term \(w_h w_i d_h w_h\). At \(z_h=0\), the normalized
first derivative of the log moment of \(X\) in \(z_h\) is
\[
 R\,\mathbb E[N^2 L^{p-2}]/\mathbb E L^p ,
\]
where \(L\) is the leaves' polynomial and \(N\) their conditional
polynomial given selection of \(h\). Replace \(N\) by 1 and the leaves
in \(L\) by independent indicators of the same marginals. The cost in
\(w_J G_J\) is \(O_n(\epsilon B)\). Indeed the changed nonconstant
normalized coefficients in \(N\) satisfy \(c_{A\cup\{h\}}\le c_{ih}\)
for any \(i\in A\), and the changes for \(L\) are bounded by iterating
(5) on the leaves. The same derivative bounds apply directly to this
ratio since only \(L\) occurs with negative powers.

The resulting mixed derivative of the gap is
\(-R\prod_{i\in J\setminus\{h\}} (q_i^{-2}\partial_{z_i} M_i)\), where
\(M_i=\mathbb E(1-q_i+q_i V_i)^{p-2}/\mathbb E(1-q_i+q_i V_i)^p\).
Each factor is \(O_n(b+d_i w_i)\). At \(b=0\) the initial derivative
vanishes and the second derivative divided by \(q_i^3\) is bounded,
Lipschitz in \(q_i\) and zero at \(q_i=1\), by the operator argument
and lognormal moments. Variation in \(p\) costs \(O_n(b)\) after
normalization. Using this bound on one leaf and boundedness on the
others gives \(O_n(\epsilon)(B+D)\) after weighting.

For a triangle the contribution is \(-(9/16)w_J+O_n(\epsilon)(B+D)\).
Indeed the variation in signals costs \(O_n(\epsilon w_J)\).
At zero, substituting \(b=0\) and all pair and triple \(c_A=0\) costs
\(O_n(w_J(b+\sum c_{ij}))=O_n(\epsilon B)\) by polynomiality.
The log gap then has the raw difference coefficient since the lower
terms agree. This is \(R^3-P_6/8=-9/16\) after normalization by the
three squared marginals. To sum the triangles, the covariance matrix
of \(1_{i\in S}/q_i\) has diagonal \(d_i\) and off-diagonal
\(-\delta_{ij}\). Test it on the vector \(w\) restricted to the neighbors
of each vertex \(h\), multiply by \(w_h\), and sum in \(h\). Dropping
nonedge terms on the right gives
\[
 D\ge 2(3/4)\cdot3\sum_{J\ {\rm triangle}}w_J .
\]
Consequently all triangle losses together are at most
\((9/32)(4/9)D+O_n(\epsilon)(B+D)\). Summing with (6) proves (4).
Taking \(\epsilon_n\) sufficiently small proves the third case of (1).

## 5. Diverging signals and the open case

Fix the law and the signals off \(K\), with \(q_i>0\) on \(K\).
As all \(|a_i|\) on \(K\) tend to infinity, the ratio in (1) tends to
\(c_K^p\,\mathbb E F_\nu^p/\mathbb E Y_{K^c}^p\), where \(\nu\) is the
law off \(K\) given \(K\subseteq S\) and \(Y_{K^c}\) uses only that complement.
The limit is zero if the conditioning event has probability zero.
Indeed after dividing each \(L^p\) norm by \(\prod_{i\in K}\|V_i\|_p\),
every term missing any of \(K\) vanishes in norm by independence.
For the unconditional marginal \(\mu\) off \(K\), negative association
gives \(\nu\preceq\mu\). Thus \(\mathbb E F_\nu^p\le\mathbb E F_\mu^p\)
by convexity at \(F_\nu\), since \(A\mapsto\mathbb E[V^A F_\nu^{p-1}]\)
is increasing by Gaussian translation. The limit is therefore bounded
by the ratio for the marginal off \(K\), since \(c_K\le1\).

I have no proof or counterexample for general signals and arbitrary
negatively associated laws. For example, (3) remains unproved here on
three coordinates for the rule that keeps a specified pair whenever
present and otherwise returns the empty set. Establishing (3) for
all ordered deletion rules would suffice. Its failure for a general
dominated pair alone would not disprove (1).
