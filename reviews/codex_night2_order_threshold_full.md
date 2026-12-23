> Note for this repository: this is the original text of the review. The files in `scratch/` and other working files that it names are not in this repository. Links to them were removed. The findings were applied after the review.

PROVED

# The exact uniform Rényi threshold

## 1. Statements

Write \(M_p(W)=\mathbb E W^p\). For independent standard normal variables \(Z_i\), put
\[
 V_i=\exp(a_i Z_i-a_i^2/2),\qquad A_i=1+q_i(V_i-1),\qquad
 S_I=1+\sum_{i\in I} q_i(V_i-1).
\]
Let \(a_i\ge0,\ q_i\ge0,\ \sum_iq_i\le1\), with finitely many indices.

**Theorem 1.** For \(3/2\le p<2\) and disjoint sets \(I,J\),
\[
 M_p(S_{I\cup J})\le M_p(S_I)M_p(S_J).
 \tag{1}
\]
The inequality is strict when both blocks are nonconstant. Consequently
\[
 M_p(S_{\{1,\ldots,T\}})\le\prod_i M_p(A_i),
 \tag{2}
\]
strictly when at least two \(q_i a_i\) are positive. In particular \(q_i=1/T,\ a_i=a>0\) gives
\(\mathbb E X^p<\mathbb E Y^p\) for every \(T\ge2\).
For every fixed \(T\ge2\) and \(1<p<3/2\), the reverse strict inequality holds for all sufficiently small positive \(a\).

The positive result also holds for independent variables \(V_i=\exp F_i(G_i)\) of mean one with \(M_p(V_i)<\infty\), where the \(G_i\) are independent finite dimensional standard Gaussians and each \(F_i\) is finite and convex on its whole Euclidean space. In particular a sufficient condition directly on a positive law with quantile \(Q\) is convexity of \(x\mapsto\log Q(\Phi(x))\), where \(\Phi\) is the standard normal CDF and \(Q(u)=\inf\{v:\mathbb P(V\le v)\ge u\}\). This follows by taking a single Gaussian coordinate and using that \(\Phi(G)\) is uniform.

**Theorem 2 (noise laws).** Consider nonnegative laws with mean one and finite moments of every order \(1<p<2\). Define condition \(\mathcal C\) by
\[
                 M_{-1/2}(W)\le M_{3/2}(W).
 \tag{3}
\]
An atom at zero makes the left side infinite.

* If \(V,W\) independently satisfy \(\mathcal C\), then (2) holds for these two variables with all admissible weights. For two iid variables of finite variance this condition is also necessary for the inequality to hold for all weights at \(p=3/2\).
* A sufficient condition for (1) is that every convex combination of independent draws from the allowed laws, with the constant one also allowed, satisfies \(\mathcal C\). For any family containing a nonconstant law of finite variance, this is **necessary and sufficient** even for the step adding just one variable, uniformly over all weights and lengths. Necessity uses only \(p=3/2\). Repetitions of laws are allowed.
* Section 6 gives a separate necessary and sufficient test for the full product inequality (2), including the original equal weight version. It describes the class by countably many univariate polynomial tests on the marginal Laplace transform. It covers strict and weak inequalities, including laws of infinite variance. This is an analytic characterization, with no claim of a finite decision procedure.

Reciprocal symmetry alone can fail for (2), even in the iid equal weight case. Section 7 gives an integer certificate.

## 2. A scalar comparison

Fix \(p=2-b,\ 0<b\le1/2\). For \(V\) satisfying (3), let \(D=V-1\) and set
\[
 K_k(\lambda)=\mathbb E\!\left[D^2\int_0^1(1-t)(1+\lambda tD)^{-k}\,dt\right],
 \qquad 0<\lambda\le1.
\]
Taylor's formula with integral remainder gives
\[
 K_k(\lambda)=
 \frac{M_{2-k}(1+\lambda D)-1}{(2-k)(1-k)\lambda^2}
 \tag{4}
\]
when the denominator is nonzero and the moment exists. The first order term integrates to zero. In particular \(K_b,K_{b+1},K_{b+2}\) are finite for these \(\lambda\). The scalar comparison allows \(\mathbb E D^2=\infty\).

**Lemma 1.** If \(V\) is nonconstant, then for \(0<\lambda<1\)
\[
 K_b(\lambda)>K_{b+1}(\lambda),\qquad
 K_b(\lambda)>K_{b+2}(\lambda).
 \tag{5}
\]
Also \(K_b\) is strictly decreasing on \((0,1]\), and \(K_{b+2}\) is convex there.

**Proof.** At \(\lambda=1\), the function \(k\mapsto K_k(1)\) is convex on \([b,5/2]\) by the integral definition and finiteness at both endpoints. By (3) and (4),
\(K_{1/2}(1)\ge K_{5/2}(1)\), since both denominators equal \(3/4\).
Increments of fixed length two of a convex function are nondecreasing. Thus
\(K_b(1)\ge K_{b+2}(1)\).

For \(v=tD>-1\) the difference of the two integrands, divided by \(\lambda\) and omitting the common weight, is
\[
 \frac{(1+\lambda v)^{-b}-(1+\lambda v)^{-b-2}}{\lambda}
 =\frac{v(2+\lambda v)}{(1+\lambda v)^{b+2}}.
\]
Its derivative is
\[
 -\frac{v^2(2b+3+(b+1)\lambda v)}{(1+\lambda v)^{b+3}},
\]
strictly negative for \(v\ne0\). Comparing to \(\lambda=1\) and integrating proves the second inequality in (5). Convexity in \(k\) gives the first. Finally
\[
 \lambda K_b'(\lambda)=b(K_{b+1}(\lambda)-K_b(\lambda)).
\]
Differentiation on compact subintervals of \((0,1)\) is justified since the differentiated kernel is bounded by a constant times the original kernel there, uniformly by comparison with a fixed interior value. Continuity at 1 follows from (4) by domination by \(1+V^p+V^{-1/2}\). Convexity in \(\lambda\) of \(K_{b+2}\) follows pointwise. \(\square\)

**Lemma 2.** Suppose \(0<q<1\), \(B\ge q,\ \mathbb E B=1,\ M_p(B)<\infty\), and \(B\) is independent of \(V\) satisfying (3). Then
\[
 M_p(B+qD)-M_p(B)
 \ \le\ (M_p(1+qD)-1) M_{-b}(B).
 \tag{6}
\]
The inequality is strict if both \(B,V\) are nonconstant.

**Proof.** The constant case is immediate. Put \(c=K_b(q)\) and
\[
 J(x)=x^{-b}\big(K_b(q/x)-c\big),\qquad x\ge q.
\]
By (4),
\[
 x^{-b}K_b(q/x)=\frac{\mathbb E(x+qD)^p-x^p}{p(p-1)q^2}.
 \tag{7}
\]
Differentiating the integral defining \(J\), whose first term uses the kernel \((x+qtD)^{-b}\), gives, for \(x>q\),
\[
 J'(x)=b x^{-b-1}\big(c-K_{b+1}(q/x)\big),\qquad
 J''(x)=b(b+1)x^{-b-2}\big(K_{b+2}(q/x)-c\big).
\]
On compact interior intervals the extra factors \(1/(x+qtD)\) are bounded. Equation (7) gives continuity at \(q\).

We have \(J(1)=0,\ J'(1)>0\). By Lemma 1,
\[
 K_{b+2}(1)\le K_b(1)<c,\qquad K_{b+2}(q)<c.
\]
The strict sublevel set \(\{\lambda:K_{b+2}(\lambda)<c\}\) is an interval containing \([q,1]\). Thus \(J\) is strictly concave from \(q\) through a neighborhood of 1, and remains so until a possible last interval where it is convex. More explicitly, the region \(J''<0\) in \(x>q\) is \((q,R)\) for some \(R>1\), possibly infinite. For finite \(R\), \(J''\ge0\) on \([R,\infty)\).

The right side of (7) is nonincreasing in \(x\), because
\(\mathbb E(x+qD)^{p-1}\le x^{p-1}\) by concavity. Hence \(J\) is bounded above. A convex function bounded above on a right half line is nonincreasing there. It follows that
\[
                       J(x)\le J'(1)(x-1)\qquad(x\ge q)
 \tag{8}
\]
with equality only at 1. Indeed strict concavity gives the strict tangent bound up to \(R\), including the finite endpoints by integrating the derivative on the interior. Beyond \(R\), the tangent increases and \(J\) does not increase.

Average (8) at \(x=B\). The right side has mean zero. Using (7) twice yields (6) and its strictness. \(\square\)

For any \(B\) satisfying (3),
\[
 M_{-b}(B)\le M_{-1/2}(B)\le M_{3/2}(B)\le M_p(B).
 \tag{9}
\]
This follows from convexity of the moment function and \(M_0=M_1=1\). Thus (6) immediately yields the product bound whenever \(B\) satisfies (3).

## 3. The Gaussian moment comparison

**Lemma 3.** Let \(G\) be a finite dimensional standard Gaussian and \(F\) a finite convex function on its whole space with \(\mathbb E\exp(3F(G)/2)<\infty\). Then
\[
                  W=\frac{\exp F(G)}{\mathbb E\exp F(G)}
                  \quad\text{satisfies (3).}
\]

**Proof.** First take \(F\) smooth and Lipschitz with bounded second derivatives. Write \(\Phi,\varphi\) for the standard normal CDF and density. Fix \(\varepsilon>0\), and define for \(0\le t\le1,\ z=(r,x)\)
\[
 h(t,z)=\Phi^{-1}\mathbb E\Phi\!\left(\frac{r-F(x+\sqrt t\,G)}{\varepsilon}\right).
\]
We will show that \(h(t,\cdot)\) is concave. The heat equation for \(\Phi(h)\) in the \(x\) variables gives
\[
                     2h_t=\Delta_x h-h|\nabla_x h|^2. \tag{10}
\]
Indeed differentiating at \(t>0\) and integrating each Gaussian coordinate by parts gives \(2\partial_t\Phi(h)=\Delta_x\Phi(h)\). All derivatives needed inside the expectation are controlled by the assumed derivative bounds and Gaussian moments.

There is a global Lipschitz bound \(L=\sqrt{1+\operatorname{Lip}(F)^2}/\varepsilon\) in \(z\). To see this, \(I=\varphi\circ\Phi^{-1}\) has \(I''=-1/I<0\). Writing \(f=(r-F(x+\sqrt t\,G))/\varepsilon\), we have
\[
 \varphi(h)|\nabla_z h|\le L\,\mathbb E I(\Phi(f))\le L\varphi(h).
\]
Consequently \(|h(t,z)|\le C(1+|z|)\) uniformly, since \(h(t,0)\) is continuous on \([0,1]\).

For two points \(z_i=(r_i,x_i)\) and their midpoint \(z_m\), abbreviate \(h_j=h(t,z_j)\), \(p_j=\nabla_x h_j\), and set
\[
 D=h_m-(h_1+h_2)/2,\quad
 P=1+|z_1|^2+|z_2|^2,\quad U=D+\eta P,\quad \eta=\delta e^{Kt}.
\]
Here \(\delta>0\). Initially \(D\ge0\) by convexity of \(F\). The growth bound ensures \(U\) tends to \(+\infty\) at spatial infinity uniformly in time. At a first zero of \(U\) we have \(U_t\le0\) and the spatial gradients vanish. In particular
\(p_i=p_m+4\eta x_i\) for \(i=1,2\).
Let \(\mathcal L=\sum_j(\partial_{x_{1j}}+\partial_{x_{2j}})^2\), the sum of second derivatives under simultaneous translations. At the zero \(\mathcal L U\ge0\). Equation (10) gives
\[
 (2\partial_t-\mathcal L)D
 =-D|p_m|^2+\tfrac12\sum_{i=1}^2 h_i(|p_i|^2-|p_m|^2)
 \ \ge -C_1\eta P.
\]
Here \(D=-\eta P\) and
\(\big||p_i|^2-|p_m|^2\big|\le8L\eta |x_i|\), so one can take \(C_1=16LC\).
Writing \(d\) for the dimension of \(G\), we have \(\mathcal L P=4d\). Choosing \(2K>C_1+4d\) gives
\((2\partial_t-\mathcal L)U>0\), a contradiction. Letting \(\delta\downarrow0\) proves midpoint concavity, hence concavity by continuity.

Take an independent standard normal \(N\) and let
\[
 H=F(G)+\varepsilon N-\log\mathbb E\exp(F(G)+\varepsilon N).
\]
At \(t=1,x=0\) the preceding concavity says that
\(u\mapsto\Phi^{-1}\mathbb P(H\le u)\) is concave, since normalization just translates the argument. All exponential moments exist by the Lipschitz bound.

Choose a normal \(H_0=\sigma N-\sigma^2/2\) with
\[
 \sigma^2=\tfrac83\log\mathbb E e^{-H/2}>0.
\]
Strict Jensen gives positivity, since \(e^H\) is nonconstant of mean one. The two laws match at exponential orders \(1,-1/2\), and
\(\mathbb E e^{3H_0/2}=\mathbb E e^{-H_0/2}\).
For the continuous CDF difference
\[
 d(u)=\mathbb P(H_0\le u)-\mathbb P(H\le u)
\]
the region \(d<0\) is an interval, by comparing the concave function above with the affine normal quantile transform. For \(s\ne0\),
\[
 \int_{\mathbb R} e^{su}d(u)\,du
             =(\mathbb E e^{sH}-\mathbb E e^{sH_0})/s. \tag{11}
\]
This follows by integrating the difference of the two indicators between the two random endpoints. Absolute integrability follows from the two moments.

If \(d\) is not identically zero, the two zero integrals at \(s=1,-1/2\) force the negative interval to have two finite endpoints \(l<r\). Indeed one sign alone is impossible, and for a single sign change at \(c\), \(e^u(e^{-3u/2}-e^{-3c/2})d(u)\) would have a fixed sign and nonzero integral. Put \(z(u)=e^{-3u/2}\). Let \(L_0\) be the secant line of \(z^{-1/3}\) through the arguments \(z(l),z(r)\). Convexity shows
\[
                e^u\big(z(u)^{-1/3}-L_0(z(u))\big)d(u)\ge0.
\]
The affine part integrates to zero by the two matched moments. Thus (11) gives
\(\mathbb E e^{3H/2}\ge\mathbb E e^{3H_0/2}=\mathbb E e^{-H/2}\), also true when \(d\equiv0\).
Finally \(e^H=W e^{\varepsilon N-\varepsilon^2/2}\). The independent factor has identical moments at the two orders, so it cancels exactly.

For a general finite convex \(F\), take a supporting affine function \(\ell_j\) at each point of a countable dense set. These exist by the supporting hyperplane theorem applied to the epigraph, since the domain is all of Euclidean space. Their supremum equals \(F\), as both are finite convex functions, hence continuous, and agree on the dense set. Set
\[
 F_n(x)=\frac1n\log\left(\frac1n\sum_{j=1}^n e^{n\ell_j(x)}\right).
\]
This is smooth, convex and Lipschitz with bounded second derivatives, since its gradient is a weighted average of the finitely many slopes and its Hessian is \(n\) times their weighted covariance. It lies between \(\max_{j\le n}\ell_j-(\log n)/n\) and \(\max_{j\le n}\ell_j\), so it converges to \(F\) from below in the sense \(F_n\le F\). Dominated convergence at orders \(1,3/2\) and Fatou's lemma at order \(-1/2\) give (3) for the normalized limit. \(\square\)

## 4. Assembly and the exact condition for the block step

For a nonempty block \(I\) write \(q=\sum_{i\in I}q_i\). When \(0<q<1\) take
\[
 V=\sum_{i\in I}(q_i/q)V_i,\qquad B=S_J.
\]
Then \(B\ge q\) and \(S_{I\cup J}=B+q(V-1)\). Both \(V\) and \(B\) are convex combinations of the variables and the constant one. For lognormals, the logarithm of either combination is a log of a sum of exponentials of affine functions, including a possible constant term. Its gradient is the weighted average of the slopes with weights proportional to the exponential terms, and its Hessian is their covariance. In particular it is convex, Lipschitz and has bounded second derivatives, so the smooth case of Lemma 3 suffices. In the general case, convexity follows because the log of a sum of exponentials is convex and increasing in each argument, so it remains convex on composition with the convex \(F_i\). Positive weights are included by adding their logarithms inside the exponentials. Terms of weight zero can be omitted. The required positive moments are finite by convexity of the power function.

Lemma 3 now gives (3) for both variables. Lemma 2 and (9) prove (1), strictly when both blocks are nonconstant. If \(q=0\) or \(q=1\) at least one block is constant and equality follows directly. Iteration gives (2), and independence identifies its right side with the moment of the product. Strictness persists once two nonconstant terms have been included.

This argument also proves the stated sufficient condition for general families. For just two variables, (3) passes from \(W\) to \(1+r(W-1)\), \(0\le r\le1\), by (4) and (5) at \(b=1/2\), with the endpoints immediate. Thus (3) for each variable suffices in that case.

For necessity, take any admissible block \(B\) of total weight \(w<1\). Add an independent draw \(V\) with \(0<\operatorname{Var} V<\infty\), at weight \(q\downarrow0\). At \(p=3/2\),
\[
 \lim_{q\downarrow0}
 \frac{M_p(B)M_p(1+qD)-M_p(B+qD)}{q^2}
 =
 \frac{p(p-1)}2\,\mathbb E D^2
 \big(M_p(B)-M_{-1/2}(B)\big).
 \tag{12}
\]
Taylor's integral remainder proves this by domination by a constant times \(D^2\), since \(B+tqD\ge(1-w)/2\) for small \(q\). Nonnegative gaps imply (3). For a block of total weight one apply the result to \(1+s(B-1)\) as \(s\uparrow1\). Fatou's lemma on the negative moment and dominated convergence on the positive moment prove (3), including exclusion of an atom at zero. Taking \(B\) to be a single scaled copy proves the two variable necessity. This proves the block assertions of Theorem 2.

## 5. Sharpness for each fixed length

For fixed \(p\in(1,2)\) and weights as above, as \(a\to0\) with every \(a_i=a\),
\[
 \prod_i M_p(A_i)-M_p(S_{\{1,\ldots,T\}})
 =p(p-1)(p-3/2)a^4\sum_{i<j}q_i^2q_j^2+o(a^4).
 \tag{13}
\]
To check the expansion, put \(u_i=q_i(V_i-1)\). In the fourth degree Taylor polynomial at 1 all terms involving a single variable cancel. Independence and centering leave only \(u_i^2u_j^2\), with coefficient
\(\binom p2^2-6\binom p4=p(p-1)(p-3/2)\).
Here \(\mathbb E u_i^2=q_i^2(e^{a^2}-1)\). For justification, on \(x\ge-1\) the remainder for \((1+x)^p\) after degree four is bounded by \(C_p|x|^5\), by Taylor on \(|x|\le1/2\) and direct growth outside. Each \(u_i\) has fifth absolute moment \(O(|a|^5)\) by \(|e^v-1|\le |v|e^{|v|}\) and Gaussian integrability. The same bound holds for their fixed finite sum. This proves (13) and the claimed reversal.

## 6. Exact marginal tests for the full product inequality

The following characterization uses only samples of the Laplace transform \(L(s)=\mathbb E e^{-sV}\) of a single draw and upper bounds on its moments. In particular, for finite variance the only additional input needed is any finite upper bound on \(\mathbb E V^2\). No convolutions or moments of random sums are required as inputs. The tests are independent of the block hypothesis (3).

Fix a length \(n\ge2\) and a weight vector \(q\) in the simplex \(\sum q_i\le1,\ q_i\ge0\). For each integer \(k\ge3\) put
\[
 p_* = 2-1/k,\qquad p_*<r\le2,\qquad B\ge M_r(V).
\]
Choose any such \(r,B\) with \(B<\infty\), for example \(r=2-1/(2k)\) with its own moment bound. The tests below are exact for every such choice. Define functions with labels \(0,i,S\) by
\[
 \begin{aligned}
 h_0(s)&=e^{-s}-1+s,\\
 h_i(s)&=e^{-(1-q_i)s}L(q_i s)-1+s,\\
 h_S(s)&=e^{-(1-\sum_i q_i)s}\prod_i L(q_i s)-1+s .
 \end{aligned}
\]
For every integer \(m\ge2\), form Laurent polynomials, one for each label \(d\),
\[
 \begin{aligned}
 P_d(z)&=\frac1m\sum_{j=-m^2}^{m^2} h_d(e^{j/m})\,z^j,\\
 L_d(z)&=(1-m^{-2})P_d(z),\\
 U_d(z)&=(1+m^{-2})P_d(z)+
       \frac{B e^{-m(r-p_*)}}{r-p_*}+2e^{-m/2}.
 \end{aligned}
\]
All polynomial comparisons below are on the entire closed interval
\[
                       e^{-p_*/m}\le z\le e^{-3/(2m)}.
\]
Negative powers can be cleared by multiplying by \(z^{nm^2}>0\).

**Equal weights.** Use \(q_i=1/n\) for every \(n\).

* The class satisfying the weak inequality is given by the tests
\[
                \prod_i U_i\ \ge\ L_S L_0^{\,n-1}
                \quad\text{for every }n,k,m. \tag{14}
\]
* The class satisfying the strict inequality is given by
\[
                \prod_i L_i\ >\ U_S U_0^{\,n-1}
                \quad\text{for every }n,k\text{ and some }m=m(n,k).
 \tag{15}
\]

**All admissible weights.** For weak inequalities impose (14) for every rational simplex vector. For strict inequalities whenever at least two weights are positive, use the following test for every \(n,k\). There must exist an \(m\ge2\) such that for **every** simplex vector on the grid of spacing \(1/(km)\) with at least two coordinates \(\ge1/k\),
\[
         \prod_i L_i >
         \left(U_S+\frac{4Bn}{km}U_0\right)U_0^{\,n-1}. \tag{16}
\]
The strict tests here describe nonconstant laws. For a list of different nonconstant laws the same tests apply with their respective Laplace transforms and a common bound \(B\) for the list. In the arbitrary weight problem constant draws can be dropped while retaining all other weights.

**Proof of the tests.** In the same order as the labels, take \(W=1,A_i,S\). All have mean one, with \(M_r(W)\le B\) by convexity. Each \(h_d(s)=\mathbb E H(sW)\) for \(H(v)=e^{-v}-1+v\). Substitution and nonnegative integration yield
\[
 I_d(p)=\int_{\mathbb R}e^{-pu}h_d(e^u)\,du
        =I_0(p) M_p(W),\qquad I_0(p)>0.
\]
The integral converges since \(0\le H(v)\le\min(v^2/2,v)\) for \(v\ge0\). In particular \(H(v)\le v^r\). Uniformly for \(3/2\le p\le p_*\), the integrals on \(u<-m\) and \(u>m\) are bounded by the respective additive terms in \(U_d\).

For clarity, the midpoint error can be bounded without any asymptotic quadrature formula. Write \(h=h_d,\ s=e^u,\ f(u)=e^{-pu}h(s)\). The inequalities
\[
 0\le sh'(s)\le2h(s),\qquad 0\le s^2h''(s)\le2h(s)
\]
follow from their pointwise versions for \(H\). Indeed \(H(v)/v^2=\int_0^1(1-t)e^{-tv}dt\) is decreasing and at least \(e^{-v}/2\). Differentiation under expectation at \(s>0\) is justified by exponential damping and the finite mean. Consequently
\[
 |f'|\le2 f,\qquad
 |f''|=e^{-pu}|p^2h+(1-2p)sh'+s^2h''|\le6 f .
\]
In the last estimate the positive part is at most \((p^2+2)h\), the negative part at most \(2(2p-1)h\), before multiplication by \(e^{-pu}\). On a cell of length \(1/m\) centered at \(v\), \(f\le e f(v)\). Taylor integration gives midpoint error at most \(6e f(v)/(24m^3)<f(v)/m^3\). The cells centered at \(j/m,\ |j|\le m^2\), cover \([-m,m]\) and extend half a cell beyond it at each end. Thus at \(z=e^{-p/m}\)
\[
                   L_d(z)\le I_d(p)\le U_d(z).
\]
The bounds converge uniformly in \(p,q\), since \(I_d\) is uniformly bounded by the same tail estimates starting at zero and \(P_d\le I_d/(1-m^{-2})\).

The desired comparison is \(\prod I_i\ge I_S I_0^{n-1}\). The enclosures prove (14) in both directions by taking limits. Strict positivity on a compact order interval has a positive minimum, which proves (15) by uniform convergence. Continuity in the weights gives the rational test for weak inequalities.

For (16), round each weight down to the grid, writing the result as \(q'\). Two coordinates \(\ge1/k\) remain so. Each factor moment is nondecreasing in its weight by convexity and minimality at zero. Along a line segment in the simplex each partial derivative of \(M_p(S)\) has absolute value bounded by
\[
 p\,\mathbb E |V_i-1|S^{p-1}
 \le p\,\|V_i-1\|_p\|S\|_p^{p-1}\le4B.
\]
This estimate follows also by integrating the pointwise derivative along the segment and applying Hölder, including at the boundary. Here \(M_p(V_i),M_p(S)\le B\) by \(x^p\le(1-\theta)x+\theta x^r\) for \(p=1+\theta(r-1)\).
Hence the increase of \(M_p(S)\) from the grid point is at most \(4Bn/(km)\). This proves sufficiency of (16), taking \(k\) large enough to cover the chosen weights and order. Conversely the indicated weight region is compact, as is the order interval. Strict positivity gives a uniform positive minimum there. Uniform convergence and the vanishing grid penalty imply (16) for large \(m\). This completes the characterization. \(\square\)

## 7. A certified counterexample to reciprocal symmetry as a sufficient condition

Let \(V=10\) with probability \(1/11\), and \(V=1/10\) with probability \(10/11\). Then \(\mathbb E f(V)=\mathbb E V f(1/V)\), so (3) is an equality for one draw. Take \(n=60,\ q_i=1/60,\ p=3/2\). The gap \(\mathbb E Y^p-\mathbb E X^p\) is **less than** \(-8\cdot10^{-7}\).

Here is a certificate using only integers. Write \(D=10^{18}\) and
\[
 b(h)=\left\lfloor\sqrt{\left\lfloor h^3D^2/600^3\right\rfloor}\right\rfloor.
\]
Then \(b(h)/D\le(h/600)^{3/2}<(b(h)+1)/D\). With \(j\) high draws, \(X=(60+99j)/600\). A product factor has values \(690/600,591/600\). Compute
\[
 A=\sum_{j=0}^{60}\binom{60}j10^{60-j}b(60+99j),\qquad
 C=b(690)+1+10(b(591)+1).
\]
The lower bound on \(\mathbb E X^p-\mathbb E Y^p\) is
\((AD^{59}-C^{60})/(11D)^{60}\). The integer check is
\[
 \left\lfloor\frac{10^{15}(AD^{59}-C^{60})}{(11D)^{60}}\right\rfloor
 =893827389 .
\]
It can be reproduced with integer square root, multiplication and floor division as in the function `certificate` in `discrete.py`. This also illustrates why the moment condition on a whole block matters.

## 8. Numerical checks

All four Python scripts in this directory use mpmath 1.3.0 at 75 decimal digits. Running each as a script reproduces the checks. These are diagnostic computations. The proofs in Sections 2 through 6 are analytic. The only numerical certificate used for a theorem is the integer calculation in Section 7.

**Scalar estimates.** In `check.py`, the function `remainder_test` uses reciprocal pairs with high values \(1.00001,2,1000\), the law on \((0.5,3)\) with masses \((0.8,0.2)\), and the law on \((0.25,0.75,4.25)\) with masses \((0.2,0.7,0.1)\). It evaluates (4) for \(b=0.5,0.3,0.001\), with \(1/\lambda\) in \(\{1,1.0001,1.5,2,50,10^5\}\). It checked 45 convex increment comparisons, 225 comparisons of the normalized differences from Lemma 1, 225 midpoint convexity comparisons for \(K_{b+2}\), and 540 tangent bounds (8) by using \(x=q y\) with both \(y,1/q\) on this grid. The endpoint \(q=1\) in the numerical tangent checks uses the right derivative. The tolerance for signs was \(10^{-59}\). For (6) it used all 25 ordered pairs of laws with \(B=q+(1-q)W\) and \(q=0.01,0.25,0.49,0.8,0.999\). All 375 differences between the right and left sides were positive, the smallest about \(8.31\cdot10^{-41}\).

**Gaussian comparison.** In `gaussian.py` the heat equation check uses
\(F(x)=\log((1+\exp(0.7x-0.7^2/2))/2)\), \(\varepsilon=0.8\). For \(t=1/4,1\) it integrates separately the time and space derivatives at \((r,x)=(1,2),(-1,-0.5),(0,0.75)\) against the Gaussian density on \([-22,22]\), subdividing at \(-8,-3,0,3,8\). All six residuals in (10) were below \(2\cdot10^{-57}\). The smallest midpoint concavity difference for those pairs was \(0.1196683\). At \(x=0\) for \(r=-1,0,1\) the smallest was \(0.00099683\). For the matched normal, the CDF differences \(d(u)\) at consecutive integers from \(-3\) to 3 were approximately
\[
 (0.0002490,\ 0.0017593,\ -0.0008457,\ -0.0048433,\ 0.0001727,\ 0.0004966,\ 0.000003638).
\]
The smoothed difference \(M_{3/2}(e^H)-M_{-1/2}(e^H)\) was \(0.01400665\). The secant sign was also checked at those seven arguments with endpoints \(-1.2,1.7\).

For the nonsmooth case \(F(x)=(\max(x,0))^2/4\), the unnormalized moments are \((1+(1-p/2)^{-1/2})/2\) for \(p<2\), by a half Gaussian integral. The second moment is infinite. The two approximation bounds in Lemma 3 were checked on 24 combinations of arguments and tangent grids, with the exponential scale \(n\) in those bounds replaced by the square of the grid resolution parameter. For the normalized draw \(W\), the difference in (3) with the larger moment first was \(0.09033782\), and direct integration gave \(0.02509255\) for \((1+W)/2\).

**Direct lognormal comparisons.** At \(a=0.1\), tensor product Gauss Hermite quadratures with 36 and 56 nodes per coordinate agreed in all 46 printed significant digits. Each node \(z\) for the weight \(e^{-z^2}\) is replaced by \(\sqrt2 z\), and its weight divided by \(\sqrt\pi\). The gaps in (2), in order for \(p=1.5,1.85\), were

* \(q=(1/2,1/2)\) gave \(8.7801463463\cdot10^{-9},\ 3.4749597853\cdot10^{-6}\).
* \(q=(1/3,1/3,1/3)\) gave \(3.8766111821\cdot10^{-9},\ 2.0598637117\cdot10^{-6}\).
* \(q=(0.1,0.3,0.55)\) gave \(3.7194146527\cdot10^{-9},\ 1.7320372780\cdot10^{-6}\).

The smallest directly checked gap for adding the last term was \(2.329428714\cdot10^{-9}\).
For two equal weights, rotating the two Gaussians into the normalized sum and difference gives
\[
 M_p(X)=e^{p(p-2)a^2/4}\,\mathbb E\cosh(aZ/\sqrt2)^p .
\]
Indeed the sum coordinate supplies the independent exponential factor and the difference supplies the hyperbolic cosine. Using the same subdivided Gaussian integration as in the heat check, the gaps for \(p=1.5,1.99\) were \(0.00913792384,0.176666163\) at \(a=1\) and \(95.4637316,3178344.75\) at \(a=3\). For (13), with 36 nodes, \(a=10^{-3},10^{-6},10^{-10}\) and \(p=1.3,1.499,1.5,1.7\), the gap divided by \(a^4\) agreed with the coefficient within \(a^2\) in all twelve checks. At the smallest \(a\) the four ratios were approximately \(-0.004875,-0.0000467500625,8.78906\cdot10^{-23},0.014875\).

**Law tests.** In `discrete.py`, (12) was tested with the reciprocal law of high value \(1.1\) and two existing weights \(0.4999\). For added weights \(10^{-5},10^{-10},10^{-15},10^{-20}\), the scaled gaps approached \(-1.75017383468056\cdot10^{-8}\) with decreasing errors. In Section 7 the directly summed gap was \(-8.938273891076722\cdot10^{-7}\).

In `law.py`, for \(n=2\) with equal weights, \(k=3,\ r=2,\ B=M_2(V)\), the midpoint bounds were compared to direct moments times \(I_0(p)=\Gamma(2-p)/(p(p-1))\), obtained by two integrations by parts. The orders were \(1.5,1.57,5/3\). The 18 enclosures all held, as did 450 curvature checks and 24 weight rounding checks. At \(p=1.5\) the computed bounds on the product gap for the equiprobable law on \(\{0,2\}\) with \(m=42\) were approximately \([-0.010081,-0.004614]\), containing \(-0.00734725\). For the reciprocal pair with high value 30 and \(m=32\) they were \([1.58708,1.63127]\), containing \(1.60924\). These sample evaluations test the estimates used in the polynomial criterion.

## 9. Failed approaches

* Global convexity of \(M_p(1+qD)(1+z)^p-M_p(1+qD+z)\) fails at \(p=3/2,q=1/2,z=-1/2\) for the reciprocal pair of high value 2, where the second derivative divided by \(p(p-1)(1+z)^{p-2}\) is \(-0.13312616\).
* Global concavity of \(J\) fails for that same law and weight, since \(K_{5/2}(0)-K_{1/2}(1/2)\approx0.00794593>0\), with \(K_{5/2}(0)\) defined by continuity.
* Closing (3) under independent averaging of reciprocal pairs fails for the two existing weights in the check of (12).
* Reducing the full conjecture to arbitrary mixtures of reciprocal pairs fails already for the single pair certified in Section 7.
