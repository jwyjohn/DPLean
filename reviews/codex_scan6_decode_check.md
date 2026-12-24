# codex review (truncated decoding and vector discrete Gaussian check), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md` and earlier notes), the files in `scratch/` and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan6.md`; its claim names differ from the theorem names of the final document `docs/审计的精确值、截断解码、固定阶的混合与两级抽样.md`. Claims that are not in the final document were not used. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| T1. Nucleus profile above the failure threshold | FULLY PROVED | NOT FOUND | [Bounded-range profile, Theorem 3.1](https://arxiv.org/html/2610.17249v1), 12 Oct 2026 | Low to medium |
| T1. Positive limit as \(b\downarrow0\), with growing vocabulary | FULLY PROVED | NOT FOUND | [Decoder stability, Appendix B.2](https://arxiv.org/html/2402.05864v3), 8 Feb 2024 | Low |
| T1. The same exact limit for every fixed vocabulary | FALSE | NOT FOUND | [Nucleus sampling, Section 3.1](https://arxiv.org/pdf/1904.09751), Apr 2019 | Low |
| T2. Min-p failure threshold and exact profile for large \(\varepsilon\) | FULLY PROVED | NOT FOUND | [Min-p sampling](https://arxiv.org/pdf/2407.01082), 1 Jul 2024 | Low |
| T3. Deterministic support characterization and nucleus cutoff | FULLY PROVED | FOLLOWS EASILY | [InvisibleInk, Section 4](https://arxiv.org/html/2507.02974v3), 30 Jun 2025 | High |
| T4. Exact top-k profile for \(2k>V\) and large \(\varepsilon\) | FULLY PROVED | PARTLY KNOWN | [Decoder stability, Appendix B.2](https://arxiv.org/html/2402.05864v3), 8 Feb 2024 | Low to medium |
| T5. Public support and nonuniform public prior | FULLY PROVED | FOLLOWS EASILY | [Exponential mechanism, Theorem 3.4](https://arxiv.org/pdf/1805.00904), 2 May 2018 | High |
| T6. Exact separation by lost mass | FULLY PROVED | FOLLOWS EASILY | [Private top-k, Lemmas 5.6 and 5.7](https://arxiv.org/pdf/1905.04273), 10 May 2019 | High |
| B1, V4(a). Worst direction at large \(\sigma\) | FULLY PROVED | NOT FOUND | [Exact vector privacy loss, Theorem 15](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Low to medium |
| B1, V4(b). Worst direction at small \(\sigma\) | FULLY PROVED | NOT FOUND | [Exact vector privacy loss, Theorem 15](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Low |
| B1, V4(c). Strictness of \(\Delta\mu_*\) for \(\Delta>1\) | FULLY PROVED | NOT FOUND | [GDP composition, Corollary 3.3](https://arxiv.org/pdf/1905.02383), 7 May 2019 | Medium |
| B1, V4(d). Fixed \(\sigma\), sufficiently large integer \(\Delta\) | FULLY PROVED | NOT FOUND | [Discrete Gaussian, Proposition 5](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Medium |
| B2, V5. Lower bound counting odd coordinates | FULLY PROVED | FOLLOWS EASILY | [Discrete Gaussian, Proposition 5](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Medium to high |
| B3, V3. Transfer to a scalar central window | FULLY PROVED | NOT FOUND | [Distributed discrete Gaussian, Theorem 11](https://arxiv.org/pdf/2102.06387), 12 Feb 2021 | Low to medium |
| B4, V2. Central window for all ones at sufficiently large and sufficiently small \(\sigma\) | FULLY PROVED | NOT FOUND | [Exact composed trade-off, Proposition 3.4](https://arxiv.org/html/2606.29835v1), 29 Jun 2026 | Low to medium |
| B4, V2. Central window for all ones at every \(\sigma>0\) | PROVED UP TO A NAMED GAP | NOT FOUND | [Exact composed trade-off, Proposition 3.4](https://arxiv.org/html/2606.29835v1), 29 Jun 2026 | Medium |
| B5, V1. Reduction to \(X\cdot D\) | FULLY PROVED | KNOWN | [Theorem 15](https://arxiv.org/pdf/2004.00010), 31 Mar 2020, and [Proposition 3.4](https://arxiv.org/html/2606.29835v1), 29 Jun 2026 | High |
| B5, V1. Finite GDP search certificate | FULLY PROVED | NOT FOUND | [Exact privacy accounting, Section 4](https://arxiv.org/html/2606.29835v1), 29 Jun 2026 | Medium |
| B6, V6. Aggregation with shift divisible by the client count | FULLY PROVED | FOLLOWS EASILY | [Discrete Gaussian, Theorem 15](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | High |
| Central-window counterexample \(D=(2,1)\), \(\sigma=1\) | FULLY PROVED | NOT FOUND | [Exact composed trade-off](https://arxiv.org/html/2606.29835v1), 29 Jun 2026 | Low |
| Direction change for \(\Delta=2\) near \(0.2744622\) | FULLY PROVED for existence and bracket | NOT FOUND | [Exact vector privacy loss](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Low |
| Uniqueness of the direction change and the complete intermediate phase diagram | ONLY NUMERIC | NOT FOUND | [Exact vector privacy loss](https://arxiv.org/pdf/2004.00010), 31 Mar 2020 | Low |
| V5 consequence. Fixed-\(\sigma\) limit of \(\mu(\mathbf1_d)/\sqrt d\) | FULLY PROVED | NOT FOUND | [Theta product, equation 20.5.3](https://dlmf.nist.gov/20.5), classical identity | Medium |

## 1. Scope and verification standard

I use the full box adjacency from `BoxSoftmax.lean`. In particular, \(0<b\le a\), unless a limiting or degenerate case is stated explicitly.

The decoder profile takes the supremum over ordered neighboring pairs. Its event form is

\[
H_\varepsilon(P,Q)
=\sum_i(P_i-e^\varepsilon Q_i)_+.
\]

I use the smallest admissible GDP parameter for the actual pair of distributions. I denote it by \(\mu(D)\). The composition bound in `Vector.lean` is denoted by

\[
B(D)=\sqrt{\sum_i\mu(|D_i|)^2}.
\]

These quantities can differ strictly.

The correctness verdicts concern mathematical proofs. I took the existing scalar G1 to G5 results and the established GDP composition theorem as available lemmas. I checked their relevant statements and assumptions. I did not run Lean.

The literature search is through 24 December 2026. A NOT FOUND verdict records the scope of this search. It does not establish priority.

# Part A. Truncated decoding

## 2. T1. The exact uniform nucleus profile

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

Write

\[
E=e^b,\qquad R=E^2,\qquad r=1-\pi,\qquad
D=\pi+Rr.
\]

Assume

\[
\frac{E}{1+E}<\pi<1.
\]

Then \(1<D<E\). Consequently,

\[
\varepsilon_0=2\log(E/D)
\]

belongs to \((0,2b)\).

The claimed uniform envelope is correct:

\[
\boxed{
\Delta(\varepsilon)=
\begin{cases}
\displaystyle
\frac{(E-e^{\varepsilon/2})^2/(E^2-1)
+e^\varepsilon(1-\pi)}{\pi},
&0\le\varepsilon\le\varepsilon_0,\\[6pt]
\displaystyle
\frac{E^2(1-\pi)}{\pi D},
&\varepsilon\ge\varepsilon_0.
\end{cases}}
\]

For every finite \(V\), this is an upper bound. For nucleus sampling and \(a\ge2b\), it is the exact supremum over vocabulary sizes.

### 2.1 Complete upper-bound proof

Let \(p,q\) be the original softmax laws. Let \(N,N'\) be arbitrary retained sets with respective masses \(A,B\ge\pi\).

For an event \(S\), put \(U=S\cap N\) and \(u=p(U)\).

The event odds inequality gives

\[
q(U)\ge h(u)
=\frac{u}{u+R(1-u)}.
\]

This follows directly by summing

\[
p_iq_j\le Rq_ip_j
\]

over \(i\in U\) and \(j\notin U\).

Since \(q(U\setminus N')\le1-B\),

\[
\begin{aligned}
P(S)-e^\varepsilon Q(S)
&\le \frac{u}{A}
-e^\varepsilon\frac{h(u)+B-1}{B}\\
&\le \frac{u-e^\varepsilon h(u)+e^\varepsilon r}{\pi}.
\end{aligned}
\]

The last step uses \(A,B\ge\pi\) and \(h(u)\le1\). It remains valid when the first lower bound on \(Q(S)\) is negative.

Put \(z=e^{\varepsilon/2}\) and \(w=R-(R-1)u\). Then

\[
\frac{(E-z)^2}{R-1}
-\left(u-z^2h(u)\right)
=
\frac{(w-Ez)^2}{(R-1)w}\ge0.
\]

This proves the first branch.

At \(z=E/D\), substitution gives

\[
\frac{(E-z)^2/(R-1)+z^2r}{\pi}
=\frac{Rr}{\pi D}.
\]

Every event expression decreases with \(\varepsilon\). The same holds for its supremum. This proves the second branch.

The proof uses no order or minimality condition on the retained sets.

It applies to any rule retaining mass at least \(\pi\), with the same temperature used to calculate mass and sample.

### 2.2 Complete sharpness proof

For \(0\le\varepsilon\le\varepsilon_0\), define

\[
u_*=\frac{R-Ee^{\varepsilon/2}}{R-1}.
\]

Then

\[
\frac{Rr}{D}\le u_*\le\frac{E}{1+E}<\pi
\]

and \(h(u_*)\ge r\).

For each sufficiently large \(V\), choose a set \(U_V\) with

\[
\frac{|U_V|}{V}\longrightarrow u_*.
\]

Give every candidate score \(b\) on the first input. Give candidates in \(U_V\) score zero on the second input. Give the other candidates score \(2b\).

The pair is admissible.

The first law is uniform. Choose its shortest qualifying prefix \(N_V\) to contain \(U_V\). Its cardinality is \(\lceil\pi V\rceil\).

On the second input, the complement of \(U_V\) comes first. Include enough members of \(U_V\) to reach mass \(\pi\). The remaining members form \(L_V\).

The maximum atom tends to zero. Therefore

\[
p(N_V)\to\pi,\qquad q(N'_V)\to\pi,
\]

\[
p(U_V)\to u_*,\qquad q(U_V)\to h(u_*),
\qquad q(L_V)\to r.
\]

Use the event \(U_V\). Its limiting hockey-stick value is

\[
\frac{u_*-e^\varepsilon(h(u_*)-r)}{\pi}.
\]

The square in Section 2.1 vanishes at \(u_*\). This yields the claimed first branch.

For the second branch, take \(u_*=Rr/D\). Then \(h(u_*)=r\). Choose the integer sizes approaching this value from below. The second nucleus excludes all of \(U_V\).

The limiting lost mass is \(Rr/(\pi D)\).

This proves sharpness.

### 2.3 Fixed tie breaking and the endpoint \(a=2b\)

The Lean predicate `IsNucleus` permits every admissible ordering inside ties.

The limiting construction also works with **one fixed deterministic tie rule**. It even works when every score is required to be distinct.

Here is a construction covering \(a=2b\) exactly.

Choose \(b'<b\) tending to \(b\). Construct the preceding pair using \(b'\). This leaves positive slack in the adjacency inequalities and in the upper score bound.

Move the second input's zero scores slightly upwards. Apply sufficiently small, distinct perturbations to all scores. Order the first input so that \(U_V\) comes first. Preserve the two blocks of the second input.

Take perturbations tending to zero as \(V\) grows.

The limiting group masses are unchanged. Each maximum atom is still \(O(1/V)\). The number of retained candidates in a boundary block can change, but its total limiting mass is fixed by the target \(\pi\).

Finally let \(b'\uparrow b\). The formulas are continuous.

This closes the endpoint issue in the note's perturbation argument.

### 2.4 The finite witness for the plateau

Let

\[
u_0=\frac{Rr}{D}.
\]

Use three groups \(L,C,G\) of sizes \(n,1,n\), respectively. Set their first-law atom probabilities to

\[
\frac{u_0}{n},\qquad \pi-u_0,\qquad \frac r n.
\]

Choose

\[
n\ge\frac r{\pi-u_0}.
\]

The first nucleus can be \(L\cup C\). Its mass is exactly \(\pi\).

Multiply the unnormalized weights by \(E^{-1}\) on \(L\) and by \(E\) on \(C\cup G\).

The resulting normalization factor is \(E/D\). The second probability of \(L\) is exactly \(r\).

The ordering conditions hold because

\[
u_0\ge r,\qquad \pi-u_0\ge r/n.
\]

After reweighting, the smallest retained atom has probability at least the largest excluded atom.

Thus the second nucleus can be \(C\cup G\). Its mass is exactly \(\pi\).

The lost mass is \(u_0/\pi\).

A common additive score translation puts both vectors inside a sufficiently wide box. The necessary width is the range of the combined list of the two sets of log weights.

The finite witness is valid. The width qualification matters.

## 3. T1. The small-\(b\) limit

**The positive floor is a real effect of private support selection.**

It occurs with strictly ordered scores. Adversarial resolution of exact ties is unnecessary.

Three distinct limits matter.

### 3.1 Growing vocabulary

Fix \(1/2<\pi<1\). Let \(a>0\) be fixed.

For every fixed \(\varepsilon\ge0\),

\[
\boxed{
\lim_{b\downarrow0}\sup_V\delta_{V,a,b}(\varepsilon)
=\frac{1-\pi}{\pi}.}
\]

The proof follows from T1, since eventually \(a\ge2b\).

At \(\varepsilon=0\),

\[
\Delta(0)=\frac{\tanh(b/2)+1-\pi}{\pi}.
\]

For fixed positive \(\varepsilon\), eventually the plateau applies.

Both expressions have the same limit.

### 3.2 Fixed vocabulary

Let \(k=\lceil\pi V\rceil\). Suppose \(2k\ge V\).

For every positive \(a,b\),

\[
\delta_{V,a,b}(\varepsilon)\ge\frac{V-k}{k}.
\]

Choose two subsets of cardinality \(k\) having intersection size \(2k-V\).

Give each selected subset an arbitrarily small score advantage on its respective input. Use distinct perturbations preserving the order.

At the uniform law, \(k-1\) candidates have mass strictly below \(\pi\). For sufficiently small perturbations this remains true. The first \(k\) candidates have mass at least \(k/V\ge\pi\).

Consequently both supports are the required nuclei.

Their lost mass tends to \((V-k)/k\).

For \(V=50257,\pi=0.95\), this gives

\[
k=47745,\qquad
\frac{2512}{47745}=0.0526128390407\ldots.
\]

My strict-score calculation with score changes bounded by \(10^{-8}\) gave \(0.0526128392775\).

The exact uniform envelope need not be attained at fixed \(V\).

**Counterexample.** Take \(V=3\), \(a=1/2\), \(\pi=0.95\).

Every softmax atom is at least

\[
\frac1{1+2e^{1/2}}>0.23.
\]

Every nucleus contains all three candidates.

Hence

\[
\lim_{b\downarrow0}\delta_{3,1/2,b}(\varepsilon)=0.
\]

The proposed universal fixed-\(V\) value would be \(1/19\).

### 3.3 Exact condition for the fixed-\(V\) limit to reach the uniform envelope

I obtained the following stronger characterization.

Fix \(V\), \(a>0\), \(1/2<\pi<1\), and \(\varepsilon\ge0\).

The right limit equals \((1-\pi)/\pi\) if and only if there is an integer \(j\) satisfying

\[
\boxed{
V(1-\pi)\le j<\frac V2,\qquad
\frac{j(2\pi-1)}{(V-2j)(1-\pi)}\le e^a.}
\]

Here is the proof.

Take a sequence of neighboring pairs as \(b\downarrow0\). By compactness and finiteness of the support choices, pass to a subsequence with both score vectors converging to the same vector and both supports fixed.

Write \(p\) for the limiting law.

Let their limiting retained masses be \(A,B\ge\pi\).

At \(\varepsilon=0\), the total variation distance between the two conditional laws is

\[
1-\frac{p(N\cap N')}{\max(A,B)}.
\]

Assume \(A\ge B\). Then

\[
1-\frac{p(N\cap N')}{A}
\le\frac{1-B}{A}
\le\frac{1-\pi}{\pi}.
\]

Equality requires \(A=B=\pi\) and \(N\cup N'\) to cover the vocabulary.

All members of \(N\setminus N'\) and \(N'\setminus N\) must have the same limiting probability. Each group lies above the other under one of the two prefix orders.

Both groups have total mass \(1-\pi\). Thus they have the same cardinality \(j\), and each atom has mass \((1-\pi)/j\).

The remaining \(V-2j\) atoms have total mass \(2\pi-1\). Each has mass between \((1-\pi)/j\) and \(e^a(1-\pi)/j\).

These are precisely the displayed conditions.

The same necessity holds for positive \(\varepsilon\), since the hockey-stick value is bounded above by total variation.

Conversely, give the two boundary groups \(j\) atoms each, of probability \((1-\pi)/j\). Give each central atom probability \((2\pi-1)/(V-2j)\).

The conditions guarantee an admissible score range.

Give opposite infinitesimal advantages to the two boundary groups. Both nuclei select the central group and their preferred boundary group. Their lost mass tends to \((1-\pi)/\pi\).

At equality of score levels, perturb the central group upwards as well, or move the lower group downwards within the box. The same limit follows.

I tested this construction in 189 finite cases.

### 3.4 When the limit is positive

For fixed \(V\ge2\) and fixed \(a>0\), T3 gives a simpler positivity criterion:

\[
\lim_{b\downarrow0}\delta_{V,a,b}(\varepsilon)>0
\quad\Longleftrightarrow\quad
\pi\le1-\frac1{1+(V-1)e^a}.
\]

The forward and reverse implications follow from support constancy and the uniform minimum atom bound.

If temperature increases with the clipping range and sensitivity held fixed, both \(a\) and \(b\) decrease.

When \(a\downarrow0\), every law converges uniformly to the uniform law. The nucleus cardinality is eventually exactly \(k=\lceil\pi V\rceil\). The limiting profile is then

\[
\frac{V-k}{k}
\]

for \(2k\ge V\).

At \(b=0\) itself, a deterministic decoder receives identical neighboring score vectors. Its profile is zero.

The right limit can therefore be discontinuous at zero.

The positive floor concerns the worst case over the full score box. Any restriction on reachable scores, persistent ranking margins, or a public retained support can change the conclusion.

### 3.5 Prior art

The untruncated term is exactly Theorem 3.1 of [Tight End-to-End Accounting for Differentially Private Synthetic Data](https://arxiv.org/html/2610.17249v1), with bounded range \(2b\).

[PMixED, Section 5.1](https://arxiv.org/pdf/2403.15638) identifies additional leakage from truncated decoding and leaves its analysis open.

[SubMix, page 10](https://arxiv.org/pdf/2201.00971) discusses the same concern.

[Decoder stability, Appendix B.2](https://arxiv.org/html/2402.05864v3) discusses support instability. Its top-p example uses logits whose actual two largest softmax probabilities sum to \(0.909969\ldots\). At target \(0.95\), that example retains all three tokens.

I found no source deriving T1, its transition point, its exact plateau, or its positive small-sensitivity limit.

## 4. T2. Min-p sampling

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

Let

\[
m=\log(1/p_{\min}),\qquad 0<p_{\min}<1,\qquad V\ge2.
\]

The support is

\[
N(s)=\{i:s_i\ge\max_j s_j-m\}.
\]

The inclusive inequality is essential.

### 4.1 No truncation

The support is always full exactly when \(a\le m\).

If \(a>m\), the vector \((a,0,\ldots,0)\) excludes at least one item.

### 4.2 Complete failure

Let \(x,y\) maximize \(s,s'\), respectively.

Disjoint supports imply

\[
s_x-s_y>m,\qquad s'_y-s'_x>m.
\]

Adding gives

\[
2m<(s_x-s'_x)+(s'_y-s_y)\le2b.
\]

Also \(m<a\).

Conversely, let \(c=\min(a,b)>m\). Use

\[
s=(c,0,\ldots,0),\qquad s'=(0,c,0,\ldots,0).
\]

Their supports are disjoint singletons.

Thus complete failure occurs exactly when

\[
\boxed{\min(a,b)>m.}
\]

At equality, complete failure is impossible.

### 4.3 Exact profile for \(b\le m<a\)

Put

\[
X=(V-1)e^{2b-m}.
\]

Then, for \(\varepsilon\ge\varepsilon_{\rm SM}(V)\),

\[
\boxed{\delta(\varepsilon)=\frac X{1+X}.}
\]

For the upper bound, write \(w_i=e^{s_i}\), \(M=\max_iw_i\), and use primes for the second input.

Every lost item satisfies

\[
w_i<Ep_{\min}M'.
\]

Every gained item satisfies

\[
w'_i<Ep_{\min}M.
\]

At least one of the two maximizing items belongs to the common support.

Indeed, if both maxima were lost or gained respectively, then

\[
M<Ep_{\min}M',\qquad
M'<Ep_{\min}M.
\]

This contradicts \(Ep_{\min}\le1\).

Suppose a common item \(z\) maximizes the second scores. Then

\[
w_z\ge M'/E,\qquad w'_z=M'.
\]

Every lost item has \(w_i<p_{\min}E^2w_z\). Every gained item has \(w'_i<p_{\min}E^2w'_z\).

The other case follows by exchanging the two inputs.

Summing over at most \(V-1\) items gives

\[
w(L)\le Xw(C),\qquad w'(G)\le Xw'(C).
\]

T6 proves the upper bound.

For the lower bound choose a sufficiently small \(\eta>0\). Take

\[
s=(a-b,a-m+b-\eta,\ldots,a-m+b-\eta),
\]

\[
s'=(a,a-m-\eta,\ldots,a-m-\eta).
\]

Choose \(\eta<\min(a-m,2b)\).

Both vectors belong to the box. All items survive on the first input. Only the first survives on the second.

The lost mass is

\[
\frac{Xe^{-\eta}}{1+Xe^{-\eta}}.
\]

Let \(\eta\downarrow0\).

This also proves the result at \(b=m\). The supremum is generally unattained because the discarded items must lie strictly below the cutoff.

For \(V=50257\) and \(p_{\min}=0.05\), the small-\(b\) lower limit is

\[
0.9996021958787493\ldots
\]

provided \(a>\log20\).

That qualification matters when interpreting a temperature change.

### 4.4 Prior art

[Turning Up the Heat, Section 3](https://arxiv.org/pdf/2407.01082) gives the relative threshold defining min-p sampling.

I found no differential-privacy analysis giving either threshold in T2 or the finite-\(V\) expression \(X/(1+X)\).

## 5. T3. Deterministic support characterization

**Correctness: FULLY PROVED. Prior art: FOLLOWS EASILY.**

Let \(K(s)\) be a deterministic, nonempty retained set.

Suppose the mechanism satisfies finite pure DP.

For neighboring inputs \(s,s'\), if \(i\in K(s)\setminus K(s')\), the singleton event \(\{i\}\) has positive probability on the first input and zero probability on the second. This contradicts finite pure DP.

Thus neighboring inputs have identical supports.

For arbitrary \(s,t\in[0,a]^V\), choose

\[
n=\max(1,\lceil a/b\rceil).
\]

The vectors

\[
s_j=(1-j/n)s+(j/n)t,\qquad 0\le j\le n,
\]

belong to the box. Consecutive vectors differ by at most \(b\) in every coordinate.

Induction gives \(K(s)=K(t)\).

Conversely, a constant support gives a softmax mechanism on a fixed finite vocabulary. H1 gives the exact parameter \(\varepsilon_{\rm SM}(|K|)\).

For nonconstant support, the same chain produces a neighboring support change. Every retained item has probability at least

\[
q_{\min}=\frac1{1+(V-1)e^a}.
\]

Consequently

\[
\delta(\varepsilon)\ge q_{\min}
\]

for every finite \(\varepsilon\).

### Nucleus cutoff

The smallest possible softmax atom is \(q_{\min}\). Hence the largest possible mass of a proper subset is \(1-q_{\min}\).

For \(\pi>1-q_{\min}\), every nucleus retains the full vocabulary.

For \(\pi\le1-q_{\min}\), give one candidate score zero and every other candidate score \(a\). The low candidate is excluded. Permuting its position produces a nonconstant support.

Therefore

\[
\boxed{
\text{Finite pure DP}\iff
\pi>1-\frac1{1+(V-1)e^a}.}
\]

The strict inequality is correct.

The fixed score cutoff example in the note also works for \(0<c\le a\). Its two witnesses have nonempty supports. The rule still needs a complete definition at inputs with no surviving candidates.

### Prior art

[InvisibleInk, Section 4](https://arxiv.org/html/2507.02974v3) explicitly identifies infinite privacy loss when an item leaves a private top-k support.

The additional steps are connectivity of the adjacency graph, the softmax lower bound, and the maximum proper-subset mass.

[DP-Prompt, Section 4.5](https://arxiv.org/pdf/2310.16111) also discusses the dependence of its guarantee on full-vocabulary sampling.

## 6. T4. Top-k above half the vocabulary

**Correctness: FULLY PROVED. Prior art: PARTLY KNOWN.**

Set

\[
j=V-k,\qquad d=\min(2b,a),\qquad \rho=e^d.
\]

For \(V/2<k<V\),

\[
\boxed{
\delta(\varepsilon)=\frac{j\rho}{j\rho+2k-V},
\qquad\varepsilon\ge\varepsilon_{\rm SM}(V).}
\]

For \(l\in L\) and \(c\in C\), the second ordering gives

\[
s'_l\le s'_c.
\]

Therefore

\[
s_l-s_c\le2b,\qquad s_l-s_c\le a.
\]

Thus \(w_l\le\rho w_c\).

Let \(\ell=|L|\). Summing the pairwise inequalities gives

\[
(k-\ell)w(L)\le\ell\rho w(C).
\]

Since \(\ell\le j\),

\[
P(L)\le\frac{j\rho}{j\rho+k-j}.
\]

The same argument applies to \(Q(G)\). T6 proves the upper bound.

For equality, partition the candidates into \(L,C,G\) of sizes \(j,2k-V,j\).

Assign first scores \(d,0,0\) on these groups. Assign second scores \(d-b,b,b\).

The first top-k set can be \(L\cup C\). The second can be \(C\cup G\).

Their lost mass is exactly the displayed fraction.

The first vector has a boundary tie between \(C\) and \(G\) for every \(a\). The second has an additional boundary tie when \(a\ge2b\).

The supremum survives deterministic tie breaking. Replace the first scores by \(d-\eta,\eta/4,0\), and the second scores by \(d-b-\eta,b,b\), for sufficiently small positive \(\eta\). When \(d=b\), use second lost scores zero instead. These choices preserve adjacency and separate the relevant boundary groups. Further small perturbations eliminate internal ties if needed.

The limit as \(b\downarrow0\) is \((V-k)/k\).

The proposed formula for smaller \(\varepsilon\) remains a numerical conjecture. I have not proved it.

### Prior art

[Decoder stability, Appendix B.2](https://arxiv.org/html/2402.05864v3) contains a private top-2 example with three candidates.

[InvisibleInk](https://arxiv.org/html/2507.02974v3) gives the private-support leakage argument.

I found no matching finite-\(V\) formula involving \(e^{\min(2b,a)}\).

## 7. T5. Public prior

**Correctness: FULLY PROVED. Prior art: FOLLOWS EASILY.**

Let the fixed support be \(S\). Let \(u_i>0\) sum to one over \(S\).

For an item \(i\), put

\[
A_i(s)=\sum_{j\ne i}\frac{u_j}{u_i}e^{s_j-s_i}.
\]

Then

\[
P_s(i)=\frac1{1+A_i(s)}.
\]

For neighbors,

\[
A_i(s)\ge e^{-2b}A_i(s'),\qquad
A_i(s')\le\frac{1-u_i}{u_i}e^a.
\]

Hence

\[
\frac{P_s(i)}{P_{s'}(i)}
\le
\frac{1+A_i(s')}{1+e^{-2b}A_i(s')}.
\]

The right-hand side increases with \(A_i(s')\).

It is maximized by the smallest \(u_i\).

Choose that item \(i\). Give it scores \(b,0\) on the two inputs. Give every other item scores \(a-b,a\).

Both inequalities become equalities. Therefore

\[
\boxed{
\varepsilon=
\log\frac{1+re^a}{1+re^{a-2b}},
\qquad r=\frac1{\min_i u_i}-1.}
\]

The singleton-support case gives zero.

### Application to public expanded top-k

I checked [InvisibleInk, equations (3), (4), Property 1 and Algorithm 1](https://arxiv.org/html/2507.02974v3).

Under its replace-by-null adjacency, the note's substitutions are correct:

\[
a=\frac{2C}{\tau},\qquad
b=\frac{C}{B\tau}.
\]

The public prior is the temperature-scaled public softmax restricted to the public candidate set.

The extremal clipped differences realize the formula in the abstract clipped-difference model. Exact attainability by a particular language model requires the corresponding reachable private logits.

The characterization of the expanded public set is also correct.

Let \(\ell\) be the \(k\)-th largest public logit. Put \(c=C/B\).

An item \(y\) can belong to some admissible top-k set exactly when

\[
\phi_{\rm pub}(y)\ge\ell-2c.
\]

Necessity follows from the lower bound \(\ell-c\) on the perturbed \(k\)-th score.

For sufficiency, raise \(y\) by \(c\) and lower every other item by \(c\). At most \(k-1\) items are then strictly above \(y\).

The equality case uses admissible tie choices.

This statement concerns one contribution with perturbation radius \(C/B\). An aggregate of clipped contributions can move by \(C\).

### Prior art

[Theorem 3.4 of the 2018 exponential-mechanism paper](https://arxiv.org/pdf/1805.00904) uses the same odds comparison in the uniform case.

Replacing the count of competing candidates by their total relative prior weight gives T5.

Public candidate restriction also appears in [AdaPMixED](https://arxiv.org/pdf/2410.02016) and [Differentially Private In-context Learning via Sampling Few-shot Mixed with Zero-shot Outputs](https://arxiv.org/pdf/2501.19287).

I did not find the exact minimum-prior formula printed in those sources.

## 8. T6. Separation by lost mass

**Correctness: FULLY PROVED. Prior art: FOLLOWS EASILY.**

For a fixed pair, write

\[
\lambda=\max(P(L),Q(G)).
\]

There is a stronger pairwise identity:

\[
\boxed{
\max\{H_\varepsilon(P,Q),H_\varepsilon(Q,P)\}
=\lambda}
\]

whenever \(\varepsilon\ge\varepsilon_{\rm SM}(|C|)\) and \(C\ne\varnothing\).

If \(C=\varnothing\), the value is one.

To prove the identity, take \(C_1=S\cap C\) and \(C_0=C\setminus C_1\).

Conditional on \(C\), both distributions are softmax laws on the same support. H1 gives

\[
P(C_1\mid C)\le e^\varepsilon Q(C_1\mid C).
\]

Thus

\[
P(C_0\mid C)+e^\varepsilon Q(C_1\mid C)\ge1.
\]

Since \(P(C),Q(C)\ge1-\lambda\),

\[
P(C_0)+e^\varepsilon Q(C_1)\ge1-\lambda.
\]

Therefore

\[
P(S)-e^\varepsilon Q(S)
\le1-P(C_0)-e^\varepsilon Q(C_1)
\le\lambda.
\]

Exchange the inputs for the reverse bound.

The events \(L\) and \(G\) attain the corresponding lost masses.

Finally, \(\varepsilon_{\rm SM}(|C|)\le\varepsilon_{\rm SM}(V)\). Taking suprema over both orientations gives T6.

The assumption that the supremum of lost mass is strictly below one is unnecessary.

The orientation matters. The forward hockey-stick value alone can exceed the forward lost mass when the reverse lost mass is larger.

### Prior art

[Durfee and Rogers, Lemmas 5.6 and 5.7](https://arxiv.org/pdf/1905.04273) separate common outcomes from exceptional outcomes. Their proof uses the maximum of the two exceptional probabilities.

Apply their conditioning argument with pure DP on the common support. Set its additive error to zero. Use the exceptional events for the lower bound.

These steps give T6.

## 9. Independent decoder tests

I wrote `decoder.py` and `endpoints.py` independently of the note's scripts.

The grid used

- \(V\in\{3,4,5\}\).
- \(a\in\{0.5,1,2\}\).
- \(b/a\in\{0.25,0.5,0.75,1\}\).
- All admissible ordered score pairs on the three levels \(0,a/2,a\).
- Continuous random pairs and explicit boundary witnesses.
- Fixed stable ordering for ties.
- Inclusive min-p thresholds.

| Test | Cases | Result |
|---|---:|---|
| Neighboring score pairs | 425,700 | All adjacency checks passed |
| T1 profile settings | 180 | No upper-bound violation |
| T2 settings | 180 | All thresholds and limiting witnesses passed |
| T3 nucleus cutoff settings | 180 | All passed |
| T4 settings | 48 | All bounds and limiting witnesses passed |
| T5 prior settings | 180 | All bounds and exact witnesses passed |
| T6 additional arbitrary-support settings | 36 | All pairwise identities passed |
| Fixed-\(V\) nucleus limit witnesses | 189 | All passed |

For T1 I also tested arbitrary retained sets of sufficient mass.

For sharply ordered approximations to the T1 construction, the largest observed gap from the envelope was:

| \(V\) | Largest gap |
|---:|---:|
| 500 | \(1.82234\cdot10^{-3}\) |
| 5,000 | \(2.22341\cdot10^{-4}\) |
| 50,000 | \(1.61538\cdot10^{-5}\) |

The numerical table in Section 3.4 of the truncation note agrees with my recomputation to its displayed precision.

# Part B. Vector discrete Gaussians

## 10. B5, V1. Exact reduction and finite search

**Correctness: FULLY PROVED. Prior art: KNOWN for the reduction.**

Let

\[
N=\|D\|_2^2,\qquad S=D\cdot X,\qquad
g(i)=\Phi^{-1}(\Pr[S\le i]).
\]

Assume \(D\ne0\).

### 10.1 Reduction

The likelihood ratio is

\[
\frac{Q(x)}{P(x)}
=\exp\left(\frac{D\cdot x-N/2}{\sigma^2}\right).
\]

It is constant on each fiber of \(x\mapsto D\cdot x\).

The conditional laws on each fiber agree under the two hypotheses. Thus the projection is sufficient. Its two marginal laws are \(S\) and \(S+N\).

The likelihood ratio increases with the projected value. The optimal tests are upper thresholds with possible randomization at one atom.

At threshold \(i\), the GDP inequality is

\[
g(i)-g(i-N)\le\mu.
\]

Between successive thresholds, the optimal power curve is linear. The Gaussian power curve is concave. The inequalities at the endpoints imply all the intermediate inequalities.

Reflection \(x\mapsto D-x\) exchanges the hypotheses.

Consequently,

\[
\boxed{
\mu(D)=\sup_{i\in\mathbb Z}
\bigl(g(i)-g(i-N)\bigr).}
\]

For \(c=\gcd(D)\), the projected lattice is \(c\mathbb Z\). Missing integer points simply repeat knots.

### 10.2 Finite-search certificate

Let

\[
T_i=\Pr[S>i],\quad
\nu=\frac{\sqrt N}{\sigma},\quad
\rho=e^{-N/(2\sigma^2)}.
\]

The translation \(x\mapsto x+D\) gives

\[
\Pr[S=k+N]
=e^{-(k+N/2)/\sigma^2}\Pr[S=k].
\]

For \(i\ge0\),

\[
\frac{T_{i+N}}{T_i}
=
\mathbb E\left[
e^{-(S+N/2)/\sigma^2}\mid S>i
\right].
\]

Jensen's inequality gives the corresponding lower bound with the conditional mean in the exponent.

The block relation implies

\[
\Pr[S>i+jN\mid S>i]\le\rho^j.
\]

Therefore

\[
\mathbb E[S-i\mid S>i]
\le N\sum_{j\ge0}\rho^j
=\frac N{1-\rho}.
\]

Write \(Q_{\rm n}=1-\Phi\) and \(v=g(i)\).

Direct integration gives

\[
\frac{Q_{\rm n}(v+B)}{Q_{\rm n}(v)}
\le e^{-Bv-B^2/2}.
\]

Hence

\[
Bv+\frac{B^2}{2}
\ge
\frac{i+N/(1-\rho)+N/2}{\sigma^2}
\]

implies \(g(i+N)-g(i)\le B\).

The discrete Gaussian MGF bound gives

\[
T_i\le
e^{-(i+1)^2/(2N\sigma^2)}.
\]

This bound follows from the Poisson representation of the translated theta sum. It also appears in [The Discrete Gaussian for Differential Privacy](https://arxiv.org/pdf/2004.00010).

Put

\[
v_0(i)=Q_{\rm n}^{-1}
\left(e^{-(i+1)^2/(2N\sigma^2)}\right).
\]

Then \(v\ge v_0(i)\).

For completeness, let \(H(x)=\phi(x)/Q_{\rm n}(x)\). The conditional variance of a standard normal above \(x\) is \(1-H'(x)>0\).

Consequently

\[
\frac{d}{dx}
\left[-2\log Q_{\rm n}(x)-H(x)^2\right]
=2H(x)(1-H'(x))>0.
\]

The expression tends to zero at negative infinity. Thus

\[
H(x)\le\sqrt{-2\log Q_{\rm n}(x)}.
\]

Implicit differentiation yields

\[
v_0'(i)\ge\frac1{\sqrt N\sigma}.
\]

For \(B>\nu\), the difference between the two sides of the certificate with \(v_0\) is eventually positive and strictly increasing.

The tail can therefore be excluded after finitely many windows.

Section 11 proves that the windows tend to \(\nu\). Section 12 proves that their supremum exceeds \(\nu\). These facts ensure termination when searching for a strict lower candidate \(B>\nu\).

### 10.3 Prior art

I checked [Theorem 15, equations (23) to (26)](https://arxiv.org/pdf/2004.00010). It gives the exact privacy-loss variable for arbitrary integer vector shifts and independent coordinate scales.

I checked [Propositions 3.3 and 3.4](https://arxiv.org/html/2606.29835v1). They express the exact privacy profile and testing curve of the Census composition through weighted sums, including randomized boundary tests.

I also checked [Theorem A.7 of the 2024 Census accounting paper](https://arxiv.org/pdf/2410.09296). It gives the scalar discrete Gaussian trade-off.

The vector reduction is known in substance. The particular GDP stopping certificate was absent from the passages I examined.

## 11. B3, V3. Transfer to a scalar discrete Gaussian

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

Write

\[
D=cA,\qquad c=\gcd(D)>0,\qquad n=\|A\|_2^2.
\]

The vector \(A\) is primitive.

Use \(Y=A\cdot X\) as the sufficient statistic. Its shift is \(l=cn\).

Let

\[
p_k=\Pr[Y=k],\qquad
r_k=p_k e^{k^2/(2n\sigma^2)},\qquad
\eta=\log\frac{\max r_k}{\min r_k}.
\]

### 11.1 Periodicity and positivity

Primitivity gives an integer solution of \(A\cdot x=k\) for every integer \(k\). Thus \(p_k>0\).

Translation by \(A\) gives

\[
p_{k+n}=p_ke^{-(k+n/2)/\sigma^2}.
\]

Therefore \(r_{k+n}=r_k\).

Let \(q\) be the scalar discrete Gaussian with scale \(\sqrt n\,\sigma\). Then

\[
p_k=\frac{q_kr_k}{\sum_j q_jr_j}.
\]

For every event \(U\),

\[
e^{-\eta}q(U)\le p(U)\le e^\eta q(U).
\]

### 11.2 Quantile comparison

Let \(g_p,g_q\) be the two normal quantile functions at integer cuts.

For \(i\ge0\), both levels are positive by symmetry.

The derivative of \(Q_{\rm n}^{-1}(e^t)\) is \(-1/H(Q_{\rm n}^{-1}(e^t))\).

On the nonnegative half-line,

\[
H(x)\ge H(0)=\sqrt{2/\pi}.
\]

The mean value theorem yields

\[
|g_p(i)-g_q(i)|
\le\frac{\eta}{\sqrt{2/\pi}}.
\]

Reflection gives the same inequality for negative \(i\).

Every window therefore differs from its scalar counterpart by at most \(2\eta/\sqrt{2/\pi}\).

G5 identifies the largest scalar window.

Thus

\[
\boxed{
|\mu(D)-\mu_q(D)|
\le\frac{2\eta}{\sqrt{2/\pi}}.}
\]

Here \(\mu_q(D)\) is the scalar central window of length \(cn\) at scale \(\sqrt n\,\sigma\).

The exactness criterion

\[
\frac{4\eta}{\sqrt{2/\pi}}
<
\text{scalar gap to the next distinct window}
\]

follows immediately.

### 11.3 Exponential bound with explicit constants

Let \(r\) now denote the number of nonzero coordinates of \(A\). Discard zero coordinates.

Define the lattice

\[
L=\{x\in\mathbb Z^r:A\cdot x=0\}
\]

in the hyperplane \(A^\perp\).

Each fiber of the projection is a translate of \(L\). Orthogonal decomposition gives the factorization into the scalar Gaussian weight and the Gaussian mass of that translate.

The dual lattice is the orthogonal projection of \(\mathbb Z^r\) onto \(A^\perp\).

To verify this, choose \(v\in\mathbb Z^r\) with \(A\cdot v=1\). Then

\[
\mathbb Z^r=L\oplus\mathbb Zv.
\]

Every integer-valued linear functional on \(L\) extends to one on \(\mathbb Z^r\) by assigning zero to \(v\). Its representing integer vector projects to the required dual vector.

For \(z\in\mathbb Z^r\),

\[
n\|\operatorname{proj}_{A^\perp}z\|^2
=n\|z\|^2-(A\cdot z)^2
=\sum_{i<j}(A_iz_j-A_jz_i)^2.
\]

A nonzero projection therefore has squared norm at least \(1/n\).

Set

\[
U=\sum_{y\in L^*\setminus\{0\}}
e^{-2\pi^2\sigma^2\|y\|^2}.
\]

Poisson summation gives

\[
\eta\le\log\frac{1+U}{1-U}
\]

whenever \(U<1\).

An elementary explicit upper bound is available. Fix an index with \(A_1\ne0\). The map

\[
z\longmapsto(A_1z_j-A_jz_1)_{j=2}^r
\]

is injective on projected lattice points. The sum of squares of these coordinates is bounded by the complete sum above.

Thus, with \(q=e^{-2\pi^2\sigma^2/n}\),

\[
U\le
\left(1+2\sum_{k\ge1}q^{k^2}\right)^{r-1}-1
\le
\left(1+\frac{2q}{1-q}\right)^{r-1}-1.
\]

This proves the claimed exponential rate, including an explicit coefficient bound.

For one nonzero coordinate, \(\eta=0\).

### 11.4 Tail limit

The periodic coefficients are bounded above and below by positive constants.

For \(i\to\infty\),

\[
\Pr[Y>i]
=e^{-(i+1)^2/(2n\sigma^2)+O(1)}.
\]

The normal tail bounds imply

\[
g_p(i)=\frac{i+1}{\sqrt n\,\sigma}
+O\left(\frac{\log i}{i}\right).
\]

Consequently,

\[
g_p(i)-g_p(i-cn)\longrightarrow
\frac{c\sqrt n}{\sigma}
=\frac{\|D\|}{\sigma}.
\]

This supplies the limiting assertion used in V1 and V4(c).

### 11.5 Large-scale expansion and scalar gap

The missing detail for the central-window argument is a quantitative lower order for the scalar gap.

Put \(h=1/(\sqrt n\,\sigma)\), \(t=j+1/2\).

For each fixed integer \(j\), expansion of the discrete Gaussian CDF about its central point gives

\[
\begin{aligned}
g_q(j)
={}&th+\frac{t}{24}h^3
+\frac{7t}{1920}h^5\\
&+\left(\frac{31t}{64512}-\frac{t^3}{2880}\right)h^7
+O_j(h^9).
\end{aligned}
\]

Here is a direct derivation.

For \(j\ge0\),

\[
F(j)-\frac12
=
\frac{\frac12+\sum_{k=1}^j e^{-k^2h^2/2}}
{\sum_{k\in\mathbb Z}e^{-k^2h^2/2}}.
\]

Poisson summation makes the reciprocal denominator \(h/\sqrt{2\pi}\) up to an exponentially small relative error.

Use

\[
\sum_{k=1}^jk^2=\frac{t^3}3-\frac t{12},
\]

\[
\sum_{k=1}^jk^4=\frac{t^5}5-\frac{t^3}6+\frac{7t}{240},
\]

\[
\sum_{k=1}^jk^6=\frac{t^7}7-\frac{t^5}4+
\frac{7t^3}{48}-\frac{31t}{1344}.
\]

Substitute these sums into the exponential series. Match coefficients with

\[
\Phi(x)-\frac12
=\phi(0)\left(x-\frac{x^3}{6}
+\frac{x^5}{40}-\frac{x^7}{336}+O(x^9)\right).
\]

This yields the expansion. Reflection covers the negative cuts.

For a window of length \(l\), put \(x=j+1/2-l/2\).

The first position-dependent term in the window is

\[
-\frac{3lx^2+l^3/4}{2880}h^7.
\]

Therefore the gap from the largest window to the next distinct one is

\[
\begin{cases}
\displaystyle \frac{l}{960}h^7+O_l(h^9),&l\text{ odd},\\[4pt]
\displaystyle \frac{l}{480}h^7+O_l(h^9),&l\text{ even}.
\end{cases}
\]

G5 establishes the ordering of the scalar windows at all distances.

The polynomial gap eventually dominates the exponential transfer error. This proves central exactness for every fixed \(D\) at sufficiently large \(\sigma\).

The same expansion gives

\[
\boxed{
\mu(D)=\frac{\|D\|}{\sigma}
+\frac{c^2}{24\|D\|\sigma^3}
+O_D(\sigma^{-5}).}
\]

### 11.6 Numerical checks

All 32 transfer comparisons passed.

At \(\sigma=1\):

| \(D\) | \(\mu(D)-\mu_q(D)\) | Transfer bound |
|---|---:|---:|
| \((1,1)\) | \(2.33392135\cdot10^{-6}\) | \(0.000518603206\) |
| \((1,1,1)\) | \(1.47062706\cdot10^{-6}\) | \(0.000043475530\) |
| \((2,1)\) | \(0.001418766856\) | \(0.174427698\) |
| \((2,2)\) | \(-0.000003497515\) | \(0.000518603206\) |
| \((3,1)\) | \(0.01967578408\) | \(1.429262714\) |

The sign can be either positive or negative.

At \(\sigma=5\), the scaled coefficient

\[
24\sigma^2\|D\|^2
\left(\frac{\mu(D)\sigma}{\|D\|}-1\right)
\]

was \(1.00351519,4.01397931,1.00174874,1.00069739,4.00695461,4.00274783\) for the six vectors listed in the note, in the same order.

### 11.7 Prior art

[The distributed discrete Gaussian paper, Theorem 11 and Corollary 12](https://arxiv.org/pdf/2102.06387) bounds the discrepancy between sums and a scalar discrete Gaussian.

[The June 2026 Census accounting paper, Section 6](https://arxiv.org/html/2606.29835v1) studies approximation errors using an Edgeworth expansion.

The periodic fiber representation and Poisson summation are established mathematical tools.

I found no prior source with this quantile transfer inequality, the gcd-dependent GDP expansion, or the scalar-gap criterion.

## 12. B2, V5. Odd-coordinate lower bound

**Correctness: FULLY PROVED. Prior art: FOLLOWS EASILY.**

For two probability laws, define

\[
\mathcal B(P,Q)=\sum_x\sqrt{P(x)Q(x)}.
\]

For Gaussian laws of common unit variance and mean difference \(\mu\),

\[
\mathcal B_G=e^{-\mu^2/8}.
\]

A \(\mu\)-GDP pair has affinity at least this value.

One proof invokes [Theorem 2.10 of Gaussian Differential Privacy](https://arxiv.org/pdf/1905.02383) and monotonicity of affinity under a Markov kernel.

There is also a direct proof using the event inequalities already present in the project.

### 12.1 Direct integral proof

For nonnegative \(p,q\),

\[
\sqrt{pq}
=\frac14\int_0^\infty
\min(p,tq)t^{-3/2}\,dt.
\]

Split the integral at \(t=p/q\). Each part contributes \(2\sqrt{pq}\) before multiplication by \(1/4\).

Sum over the countable output space. Tonelli applies.

Since

\[
\sum_x\min(P_x,tQ_x)
=1-\sum_x(P_x-tQ_x)_+,
\]

we obtain

\[
\mathcal B(P,Q)
=\frac14\int_0^\infty
(1-H_t(P,Q))t^{-3/2}\,dt,
\]

where here \(H_t=\sum(P-tQ)_+\).

GDP gives \(H_t(P,Q)\le H_t(P_G,Q_G)\) for every \(t>0\), by maximizing the event expression under the Gaussian power bound.

Integration gives

\[
\mathcal B(P,Q)\ge e^{-\mu^2/8}.
\]

This proof needs no construction of a Blackwell kernel.

### 12.2 Evaluation for the discrete Gaussian

For a scalar shift \(n\),

\[
\begin{aligned}
\sum_k\sqrt{p_kp_{k-n}}
&=\frac1{\theta_0}
\sum_k
\exp\left(-\frac{k^2+(k-n)^2}{4\sigma^2}\right)\\
&=e^{-n^2/(8\sigma^2)}
\frac{\theta_{n/2}}{\theta_0}.
\end{aligned}
\]

The translated theta sum has period one.

For even \(n\), the ratio is one. For odd \(n\), it equals \(\theta_{1/2}/\theta_0\).

Affinity multiplies under independent products.

Poisson summation gives

\[
\theta_0-\theta_{1/2}
=4\sqrt{2\pi}\sigma
\sum_{\substack{k\ge1\\k\ {\rm odd}}}
e^{-2\pi^2\sigma^2k^2}>0.
\]

Taking logarithms proves

\[
\boxed{
\mu(D)^2\ge
\frac{\|D\|^2}{\sigma^2}
+8\,\#\operatorname{odd}(D)
\log\frac{\theta_0}{\theta_{1/2}}.}
\]

All tested partitions of squared norm at most ten passed at \(\sigma=0.3,0.5,0.8,1.2\).

### 12.3 Strict lower bound for every nonzero shift

The previous formula gives a positive correction immediately when some coordinate is odd.

A general argument covers the remaining shifts.

Let \(\nu=\|D\|/\sigma\). The exact likelihood ratio calculation gives

\[
\mathbb E_Q\left[\left(\frac{dP}{dQ}\right)^2\right]
=e^{\nu^2}.
\]

The Gaussian pair with parameter \(\nu\) has exactly the same second moment.

Suppose the lattice pair satisfies \(\nu\)-GDP. The Blackwell theorem supplies a kernel from the Gaussian experiment to the lattice experiment.

Let \(L\) be the continuous Gaussian likelihood ratio, and \(Y\) the countable output of the kernel.

The lattice likelihood ratio is \(\mathbb E[L\mid Y]\).

Equality of the second moments implies

\[
\mathbb E\operatorname{Var}(L\mid Y)=0.
\]

Thus \(L\) is almost surely a function of a countable random variable. This contradicts its continuous lognormal distribution.

Therefore

\[
\mu(D)>\frac{\|D\|}{\sigma}
\]

for every nonzero integer vector.

This also justifies the strict lower starting point required by the finite search in V1.

### 12.4 Prior art

The proof of [Proposition 5 in the 2020 discrete Gaussian paper](https://arxiv.org/pdf/2004.00010) completes the same quadratic expression with a translated theta sum.

Its stated Rényi order range is \(\alpha\ge1\).

The calculation itself applies at \(\alpha=1/2\). Combining that calculation with affinity monotonicity, product multiplicativity and parity gives V5.

The displayed odd-coordinate GDP inequality was absent from the sources I checked. Its derivation is short enough to warrant FOLLOWS EASILY.

## 13. B1, V4(a). Worst direction for large noise

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

Let

\[
m=\lfloor\Delta^2\rfloor\ge1.
\]

Up to sign, permutation and deletion of zero coordinates, the admissible integer vectors form a finite set.

For each vector with squared norm \(N\), the expansion from Section 11 gives

\[
\mu(D)=\frac{\sqrt N}{\sigma}
+\frac{\gcd(D)^2}{24\sqrt N\,\sigma^3}
+O_D(\sigma^{-5}).
\]

The finite family makes the remainder uniform.

Any vector with \(N<m\) eventually loses at order \(1/\sigma\).

For \(N=m\), the gcd squared divides \(m\).

Let \(c^2\) be the largest square dividing \(m\). The vector having \(m/c^2\) entries equal to \(c\) realizes that gcd.

Any smaller gcd eventually loses at order \(1/\sigma^3\).

Therefore every sufficiently large-scale maximizer satisfies

\[
\|D\|^2=m,\qquad \gcd(D)=c.
\]

For integer \(\Delta\), \(m=\Delta^2\) and \(c=\Delta\). Only a single nonzero coordinate can attain that gcd and norm.

Thus

\[
\boxed{
M(\Delta,\sigma)=\mu(\Delta)
\quad\text{for all sufficiently large }\sigma.}
\]

This proves the note's existential theorem.

### 13.1 An explicit sufficient range for every integer sensitivity

I obtained the following concrete version.

For every integer \(\Delta\ge2\),

\[
\boxed{
\sigma\ge2\Delta\sqrt{1+\log\Delta}
\quad\Longrightarrow\quad
M(\Delta,\sigma)=\mu(\Delta).}
\]

The bound is conservative. It is a uniform analytic guarantee.

Here is the proof.

Put \(h=1/\sigma\).

The scalar cell inequality from the earlier discrete Gaussian review gives

\[
\mu_*(1/h)<h+\frac{h^3}{20},
\qquad 0<h\le1.
\]

For clarity, its elementary proof uses

\[
\int_0^x e^{-t^2/8}\,dt\ge x-x^3/24
\]

at \(x=h+h^3/20\), together with the Poisson upper bound on the central discrete mass.

For a competitor with at least two nonzero coordinates, write \(D=cA\) and \(n=\|A\|^2\ge2\).

G5 and the scalar upper bound imply

\[
\mu_q(D)
\le cn\left(\frac h{\sqrt n}
+\frac{h^3}{20n^{3/2}}\right)
\le\Delta h+\frac{\Delta h^3}{40}.
\]

Next, the coordinate shift has the lower bound

\[
\mu(\Delta)\ge\Delta h+\frac{\Delta h^3}{32}
\]

whenever \(\sigma\ge2\Delta\).

To verify it, compare the \(\Delta\) central discrete masses with the masses of the corresponding normal intervals of width \(h\).

All these intervals lie inside \([-3/8,3/8]\).

Throughout this range,

\[
-\phi''(x)=(1-x^2)\phi(x)>0.79\phi(0).
\]

Taylor's theorem around each midpoint gives a normal interval mass at most

\[
h\phi(jh)-\frac{0.79}{24}\phi(0)h^3.
\]

The discrete mass is

\[
\frac{h\phi(jh)}
{1+2\sum_{k\ge1}e^{-2\pi^2k^2/h^2}}.
\]

For \(h\le1/4\), the loss from the denominator is below \(0.001\phi(0)h^3\).

Since \(0.79/24-0.001>1/32\), each discrete mass exceeds its corresponding interval mass by at least \(\phi(0)h^3/32\).

For odd \(\Delta\), apply this to the whole symmetric central interval. For even \(\Delta\), apply it separately to the two positive half intervals in the formula \(g(\Delta/2)+g(\Delta/2-1)\). The central atom is split equally.

The normal CDF is \(\phi(0)\)-Lipschitz. The required increase in quantile length is at least \(\Delta h^3/32\).

It remains to control the transfer error.

Let \(x=\sigma/\Delta\). The explicit theta bound in Section 11 gives

\[
U\le6\Delta^2e^{-2\pi^2x^2},
\]

in the stated range, by \(r\le\Delta^2\), \(n\le\Delta^2\), and the elementary exponential bound on \((1+3q)^{r-1}\).

Here \(U<1/2\), so

\[
\frac{2\eta}{\sqrt{2/\pi}}\le8U
\le48\Delta^2e^{-2\pi^2x^2}.
\]

For \(x\ge2\sqrt{1+\log\Delta}\),

\[
48\Delta^2e^{-2\pi^2x^2}
<\frac{\Delta}{200\sigma^3}.
\]

Indeed, after multiplication by \(200\sigma^3/\Delta\), the left side is bounded by

\[
9600x^3e^{-(2\pi^2-1)x^2-4}<1.
\]

Consequently every competitor with at least two nonzero coordinates satisfies

\[
\mu(D)
<
\Delta h+\Delta h^3\left(\frac1{40}+\frac1{200}\right)
<
\Delta h+\frac{\Delta h^3}{32}.
\]

For a competitor with only one nonzero coordinate of smaller magnitude, use `dgMuShift_strictMono`.

This proves the explicit range.

### 13.2 Sharper continuous ranges for \(\Delta=2,3\)

I also obtained

\[
\boxed{M(2,\sigma)=\mu(2)\quad\text{for every }\sigma\ge1,}
\]

\[
\boxed{M(3,\sigma)=\mu(3)\quad\text{for every }\sigma\ge1.5.}
\]

The proof uses sharper counting in the dual lattice.

First, for \(h\le1\),

\[
\mu_*>h+\frac{h^3}{24}.
\]

For a direct verification, let \(L=h+h^3/24\).

Then

\[
\int_0^L e^{-t^2/8}\,dt
\le L-L^3/24+L^5/640
<h-0.003h^5.
\]

The Poisson correction in the discrete central mass is less than \(0.003h^5\). This proves the inequality.

G3 now gives

\[
\mu(\Delta)>\Delta h+\frac{h^3}{24}.
\]

For smaller squared norms, G6 suffices. At \(\Delta=2\) the largest competing norm is \(\sqrt3\). At \(\Delta=3\) it is \(\sqrt8\).

In the respective ranges,

\[
\sqrt3(1+1/20)<2,
\qquad
\sqrt8(1+1/45)<3.
\]

For the full norm, the competing partitions are

\[
\begin{array}{c|l}
\Delta&\text{Competitors}\\ \hline
2&\mathbf1_4\\
3&\mathbf1_9,\ (2,\mathbf1_5),\ (2,2,1).
\end{array}
\]

Every competitor is primitive.

The scalar upper bound is

\[
\mu_q(D)\le\Delta h+\frac{h^3}{20\Delta}.
\]

For a nonzero projected dual vector, put

\[
j=\sum_{i<k}(A_iz_k-A_kz_i)^2.
\]

At least \(r-1\) terms are nonzero. To see this, partition the coordinates according to the ratios \(z_i/A_i\). Different classes contribute all cross pairs. The smallest possible number of cross pairs is \(r-1\).

The injection used in Section 11 bounds the count at value \(j\) by \((3\sqrt j)^{r-1}\).

Thus

\[
U\le\sum_{j\ge r-1}(3\sqrt j)^{r-1}q^j,
\qquad q=e^{-2\pi^2\sigma^2/\Delta^2}.
\]

At each stated lower endpoint, \(q<0.0072\).

The ratio of successive summands is at most \(e^{1/2}q<0.012\).

For \(\Delta=2\), \(r=4\), so \(U<0.000054\).

For \(\Delta=3\), the possible values of \(r\) are \(3,6,9\). The largest bound is at \(r=3\), giving \(U<0.000945\).

At these small values of \(U\),

\[
\frac{2\eta}{\sqrt{2/\pi}}<5.1U.
\]

The resulting errors at the endpoints are smaller than

\[
h^3\left(\frac1{24}-\frac1{20\Delta}\right).
\]

The ratio of each exponential summand to \(h^3\) decreases throughout the corresponding range. This follows by differentiating \(\sigma^3e^{-2\pi^2j\sigma^2/\Delta^2}\).

The inequality therefore persists for every larger \(\sigma\).

This proves both continuous ranges.

### 13.3 What the accountant can use

For integer \(\Delta\), the following statements have complete proofs in this report.

| Sensitivity | Proved continuous range for \(\mu(\Delta)\) | Additional individually certified values |
|---|---|---|
| \(1\) | Every \(\sigma>0\) | All |
| \(2\) | \(\sigma\ge1\) | \(0.27446221,\ 0.5\) |
| \(3\) | \(\sigma\ge1.5\) | \(0.32621902,\ 0.5,\ 1\) |
| \(4\) | \(\sigma\ge8\sqrt{1+\log4}\) | \(0.5\) |
| Integer \(\Delta\ge5\) | \(\sigma\ge2\Delta\sqrt{1+\log\Delta}\) | None certified here |

The individual certifications use the interval method in Section 18.

These guarantees concern the maximum over all allowed integer shifts. A particular query attains equality only if its reachable shifts attain the maximum.

For fixed dimension, every coordinate witness remains available. The small-noise all-ones witness requires sufficient dimension.

The project currently has the composition guarantee in Lean. The stronger direction results in this report are paper proofs and computer-assisted interval certificates.

## 14. B1, V4(b). Small-noise worst direction

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

The argument in the note proves the limiting maximum. A strictness argument is needed to conclude eventual uniqueness of the all-ones direction.

### 14.1 Fixed-vector limit

Change signs so that \(D_i\ge0\). Put

\[
e(k)=\min\{\|x\|^2:x\in\mathbb Z^d,\ x\cdot D\ge k\}.
\]

For each fixed positive \(k\),

\[
-2\sigma^2\log\Pr[S\ge k]\longrightarrow e(k).
\]

For the lower probability bound, retain one minimizing lattice point.

For the upper probability bound, sum by squared norm. The number of points of squared norm at most \(j\) is bounded by \((2\sqrt j+1)^d\). The resulting polynomial factor does not change the exponential rate.

Normal tail inversion gives

\[
\sigma g(t)\longrightarrow\sqrt{e(t+1)}
\]

for each fixed \(t\ge0\).

For \(0\le t<N\),

\[
\sigma\bigl(g(t)-g(t-N)\bigr)
\longrightarrow
\sqrt{e(t+1)}+\sqrt{e(N-t)}.
\]

### 14.2 The discrete path inequality

Walk from \(0\) to \(D\) using positive coordinate unit steps.

Let \(x\) be the first point satisfying \(x\cdot D\ge t+1\). Suppose it was reached by a step \(e_i\).

Then \(x-e_i\) has inner product at most \(t\). Consequently \(D-x+e_i\) has inner product at least \(N-t\).

Thus

\[
\begin{aligned}
e(t+1)+e(N-t)
&\le\|x\|^2+\|D-x+e_i\|^2\\
&=N+1-2x\cdot(D-x)+2(D_i-x_i)\\
&\le N+1.
\end{aligned}
\]

The last inequality uses

\[
x\cdot(D-x)\ge x_i(D_i-x_i)\ge D_i-x_i.
\]

Among positive integers with sum at most \(N+1\), the maximum of the sum of square roots occurs at the two nearest integers to \((N+1)/2\).

Therefore the limiting window is at most

\[
L_N=
\sqrt{\lfloor(N+1)/2\rfloor}
+\sqrt{\lceil(N+1)/2\rceil}.
\]

For \(\mathbf1_N\), \(e(k)=k\) for \(1\le k\le N\), since \(\sum x_i^2\ge\sum x_i\) for integer coordinates. Equality is attained with \(k\) unit entries.

The central window attains \(L_N\).

### 14.3 Strictness for every other direction

Suppose \(D\) has a coordinate \(D_i=d\ge2\). Then \(N\ge4\).

Use a path with the following order:

1. Take the first unit step in coordinate \(i\).
2. Complete all other coordinates.
3. Complete coordinate \(i\).

If the crossing occurs at the first step, \(e(t+1)=1\).

If the crossing occurs at the last step, \(e(N-t)=1\).

Neither case can attain the balanced maximum because \(N\ge4\).

If the crossing occurs during step 2, coordinate \(i\) is strictly between its endpoints. Its contribution to \(x\cdot(D-x)\) is positive. The final inequality in the path proof is strict.

If the crossing occurs during step 3 before the last step, then

\[
1<x_i<D_i.
\]

Hence

\[
x_i(D_i-x_i)>D_i-x_i.
\]

The path inequality is strict again.

Every window of such a vector has a strictly smaller limiting value than \(L_N\).

This proves the required uniqueness among vectors of norm squared \(N\).

### 14.4 Uniform exclusion of distant windows

For \(t\ge N\),

\[
e(t+1)\le
\left(\sqrt{e(t+1-N)}+\sqrt N\right)^2
\]

by adding \(D\) to a minimizing vector.

Thus each fixed outer window has limiting scaled value at most \(\sqrt N\).

For a uniform bound, choose

\[
\sqrt N<A<L_N,\qquad B=A/\sigma.
\]

In the certificate of Section 10, for fixed \(i\),

\[
\sigma v_0(i)\longrightarrow\frac{i+1}{\sqrt N}.
\]

After multiplying the certificate by \(\sigma^2\), the limiting left side is

\[
\frac{A(i+1)}{\sqrt N}+\frac{A^2}{2}.
\]

The limiting right side is \(i+3N/2\).

Since \(A/\sqrt N>1\), choose one sufficiently large fixed \(i\). The certificate then applies to every larger index for all sufficiently small \(\sigma\).

Only finitely many windows remain. The preceding strict comparisons apply to that finite set.

The family of admissible partitions is also finite.

Hence for sufficiently small \(\sigma\), the unique maximizing direction, up to signs, order and zeros, is \(\mathbf1_m\).

In particular,

\[
\boxed{
\lim_{\sigma\downarrow0}\sigma M(\Delta,\sigma)
=
\sqrt{\lfloor(m+1)/2\rfloor}
+\sqrt{\lceil(m+1)/2\rceil}.}
\]

I independently checked all 702 partitions with squared norm at most 40. The path bound and the strict equality characterization both passed. My computation optimized over nonnegative integer vectors with the required squared-norm budget.

## 15. B1, V4(c) and V4(d). Strictness and large sensitivity

### 15.1 Strictness of the composition bound

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

The kernel-boundary argument in the note needs a measurable justification. The following proof avoids that issue.

For a likelihood ratio \(L=dP/dQ\), write

\[
F_L(t)=\mathbb E_Q(L-t)_+.
\]

GDP with parameter \(u\) implies

\[
F_L(t)\le F_{G_u}(t)
\]

for every \(t>0\), where \(G_u\) is the Gaussian likelihood ratio.

For a nonzero discrete coordinate, \(F_L\) is affine between consecutive likelihood-ratio atoms.

The Gaussian counterpart is strictly convex on every positive interval. Its second derivative is the positive lognormal density.

Therefore the inequality is strict on some nonempty open interval.

Now take at least two nonzero independent coordinates.

Let \(L_1\) be the first coordinate likelihood ratio. Let \(L_2\) be the likelihood ratio for the entire remaining product.

Put

\[
u=\mu(|D_1|),\qquad
v=\sqrt{\sum_{i\ge2}\mu(|D_i|)^2}>0.
\]

The remaining product satisfies \(v\)-GDP by composition.

For each \(t>0\), condition first on \(L_1\). This gives

\[
F_{L_1L_2}(t)\le F_{L_1G_v}(t).
\]

Condition next on \(G_v\). Then

\[
F_{L_1G_v}(t)
=
\mathbb E\left[
G_vF_{L_1}(t/G_v)\right].
\]

Since \(G_v\) has full positive support, \(t/G_v\) enters the strict interval with positive probability.

Hence

\[
F_{L_1G_v}(t)
<
F_{G_uG_v}(t)
=
F_{G_{\sqrt{u^2+v^2}}}(t).
\]

Thus every positive-threshold hockey-stick inequality against the composed Gaussian is strict.

Suppose a finite window attained the parameter \(B(D)=\sqrt{u^2+v^2}\).

Its threshold test would touch the Gaussian power curve at an interior point. The Gaussian tangent there has strictly positive finite slope. Equality at that point implies equality in the corresponding hockey-stick inequality, contradicting strictness.

Section 11 gives the limiting window value \(\|D\|/\sigma\). G3 gives

\[
\frac{\|D\|}{\sigma}<B(D).
\]

Thus equality cannot occur through an escaping sequence of windows either.

We have proved the stronger statement

\[
\boxed{\mu(D)<B(D)}
\]

whenever at least two coordinates change.

For a single coordinate of magnitude \(n\ge2\), G5 gives

\[
\mu(n)<n\mu_*.
\]

For a single unit coordinate and \(\Delta>1\), obviously \(\mu_*<\Delta\mu_*\).

Finally, the set of admissible partitions is finite. Therefore

\[
\boxed{M(\Delta,\sigma)<\Delta\mu_*}
\]

for every \(\Delta>1\) and \(\sigma>0\).

At \(\Delta=1\), equality holds.

### 15.2 Fixed noise and increasing sensitivity

**Correctness: FULLY PROVED. Prior art: NOT FOUND.**

Define

\[
C(\sigma)=
\sqrt{\frac1{\sigma^2}
+8\log\frac{\theta_0}{\theta_{1/2}}}.
\]

V5 gives

\[
\mu(\mathbf1_m)\ge\sqrt m\,C(\sigma).
\]

The scalar tail asymptotic gives

\[
\frac{\mu(n)}n\longrightarrow\frac1\sigma.
\]

Since \(C(\sigma)>1/\sigma\), for every fixed \(\sigma\), sufficiently large integer \(\Delta\) satisfies

\[
\mu(\mathbf1_{\Delta^2})>\mu(\Delta).
\]

Thus no fixed finite \(\sigma\) makes the coordinate direction universally optimal over all integer sensitivities.

My numerical recomputation gave the following first integer values where the V5 lower bound alone exceeds the coordinate parameter.

| \(\sigma\) | First \(\Delta\) |
|---:|---:|
| 0.30 | 4 |
| 0.40 | 8 |
| 0.50 | 31 |
| 0.55 | 76 |
| 0.60 | 204 |
| 0.65 | None below 300 |

These are sufficient comparisons. They need not locate the earliest actual change of maximizing direction.

The claimed order of growth \(\sigma_0(\Delta)\asymp\sqrt{\log\Delta}\) remains unproved. V4(d) proves divergence of any eventual universal threshold.

## 16. B4, V2. All-ones central window

**Correctness: FULLY PROVED in both limiting regimes. PROVED UP TO A NAMED GAP for every scale.**

Let \(D=\mathbf1_d\), and let \(g\) correspond to the sum of \(d\) independent discrete Gaussians.

The conjecture is

\[
\mu(\mathbf1_d)=
g(\lfloor d/2\rfloor)-g(\lfloor d/2\rfloor-d).
\]

### 16.1 Large noise

Section 11 proves the scalar gap is asymptotically a positive constant times \(\sigma^{-7}\) for fixed \(d\).

The transfer error is exponentially small.

The center is therefore exact for every sufficiently large \(\sigma\).

The periodic modulation is genuinely nonconstant for \(d\ge2\).

The zero fiber corresponds to the untranslated orthogonal lattice. The fiber at one gives a nontrivial translate. Poisson summation strictly reduces the translated theta sum because at least one dual character has nontrivial phase.

Thus its logarithmic second differences include a nonconstant periodic term.

A nonconstant periodic sequence cannot be eventually nondecreasing. This excludes direct use of the existing curvature criterion.

### 16.2 Small noise

Section 14 gives

\[
\lim_{\sigma\downarrow0}
\sigma\bigl(g(t)-g(t-d)\bigr)
=
\sqrt{t+1}+\sqrt{d-t},
\qquad 0\le t<d.
\]

Strict concavity of the square root identifies the central maximum and its reflected partner.

The uniform tail certificate excludes all sufficiently distant windows. Finiteness handles the rest.

This proves the result for sufficiently small \(\sigma\) for each fixed \(d\).

### 16.3 Intermediate scales

The named gap is a uniform comparison of every competing window with the central window throughout the remaining compact range of \(\sigma\).

The transfer criterion alone can fail there. Nonmonotonicity of individual windows also prevents a proof by successive outward comparisons.

I found no counterexample for an all-ones vector.

### 16.4 Independent interval certifications

I certified the central maximum for all 90 combinations of

\[
d\in\{2,3,4,5,6,8,9,12,16\}
\]

and

\[
\sigma\in\{0.2,0.3,0.4,0.5,0.6,0.7,0.85,1,1.5,2\}.
\]

For the first eight scales, I used explicit tail exclusion and interval quantile comparisons. For \(1.5\) and \(2\), I used the scalar gap with a rigorous modulation bound.

For the latter bound, iterative convolution gives, for \(j=1,\ldots,d-1\), a translated Gaussian sum of variance \(j\sigma^2/(j+1)\).

Poisson summation bounds each normalized factor between \(1-u\) and \(1+u\), where

\[
u=\frac{2e^{-\pi^2\sigma^2}}
{1-e^{-\pi^2\sigma^2}}.
\]

Induction therefore gives

\[
\eta\le(d-1)\log\frac{1+u}{1-u}.
\]

The interval-certified scalar gap exceeds \(4\eta/\sqrt{2/\pi}\) in each of those cases.

The smallest numerically observed gap among the 90 comparisons was

\[
1.5993458774769988\cdot10^{-8}
\]

at \(d=16,\sigma=2\).

I also independently certified the eight reported transfer-test points.

| \(d\) | \(\sigma\) | Scalar gap | \(4\eta/\sqrt{2/\pi}\) |
|---:|---:|---:|---:|
| 2 | 1.08 | \(2.56664\cdot10^{-4}\) | \(2.00735\cdot10^{-4}\) |
| 3 | 1.02 | \(6.64574\cdot10^{-5}\) | \(5.10959\cdot10^{-5}\) |
| 4 | 0.96 | \(9.60593\cdot10^{-5}\) | \(9.52442\cdot10^{-5}\) |
| 5 | 1.00 | \(2.01185\cdot10^{-5}\) | \(1.25772\cdot10^{-5}\) |
| 6 | 0.96 | \(3.35166\cdot10^{-5}\) | \(3.13730\cdot10^{-5}\) |
| 8 | 0.98 | \(1.38411\cdot10^{-5}\) | \(1.00291\cdot10^{-5}\) |
| 12 | 1.00 | \(4.27645\cdot10^{-6}\) | \(3.33517\cdot10^{-6}\) |
| 16 | 1.02 | \(1.79690\cdot10^{-6}\) | \(1.39563\cdot10^{-6}\) |

Each row establishes a result at that specific scale.

The claim that the displayed point is a valid threshold for every larger real scale requires an additional uniform argument.

### 16.5 Recomputed values

| \(\sigma\) | \(d\) | Certified central parameter, rounded |
|---:|---:|---:|
| 0.3 | 2 | 6.60402352445 |
| 0.5 | 2 | 3.18143171272 |
| 0.5 | 9 | 6.30413815821 |
| 1 | 2 | 1.44492591836 |
| 1 | 3 | 1.75678461808 |
| 1 | 16 | 4.01045186858 |
| 2 | 4 | 1.00261811274 |

The displayed digits come from 60-digit numerical evaluation. The independent interval enclosures certify the maximizing location and contain the reported values. Their endpoint precision is about \(2\cdot10^{-10}\) for each window.

## 17. Counterexamples and direction crossings

### 17.1 General vectors can have off-center maxima

**Correctness: FULLY PROVED.**

Take \(D=(2,1)\) and \(\sigma=1\).

Here \(N=5\).

My calculation gives

\[
W(2)=2.2533731308286949\ldots,
\]

\[
W(6)=2.2564132566691507\ldots.
\]

Therefore the central-window claim fails.

The off-center maximum was enclosed in

\[
[2.25641325646915,\ 2.25641325686916].
\]

I certified all competing windows and excluded the infinite tail.

The winning cuts are \(6\) and its reflected cut \(-2\).

The numerical comparisons also reproduce the other examples.

| \(D\) | Central window | Largest observed window | Winning nonnegative cut |
|---|---:|---:|---:|
| \((2,1)\) | 2.253373130829 | 2.256413256669 | 6 |
| \((2,2,1)\) | 3.013603130279 | 3.014413334412 | 10 |
| \((2,1,1)\) | 2.466593217338 | 2.466881138851 | 4 |

### 17.2 The crossing at \(\Delta=2\)

The 60-digit numerical root calculation gave

\[
\sigma=
0.27446220275460665859693198514757079666171081518435
\ldots
\]

for equality of the two central expressions.

The following endpoint comparisons are interval-certified over every admissible partition of squared norm at most four.

| \(\sigma\) | \(\mu(2)\) | \(\mu(\mathbf1_4)\) | Winner |
|---:|---:|---:|---|
| 0.27446220 | 9.892385264342 | 9.892385276089 | \(\mathbf1_4\) |
| 0.27446221 | 9.892384842485 | 9.892384811588 | \((2)\) |
| 0.5 | 4.710450214643 | 4.309775399189 | \((2)\) |
| 1 | 2.089873284515 | 2.021247813625 | \((2)\) |

Each displayed competing value has an enclosure of radius at most \(2.1\cdot10^{-10}\).

The first two rows prove a change of maximizing direction.

The relevant parameters are continuous in \(\sigma\). Each individual window is continuous. On a compact neighborhood of a fixed positive scale, the periodic coefficients are bounded uniformly, and the tail convergence in Section 11 is uniform. The supremum is therefore continuous.

There is at least one equality point in the open interval

\[
\boxed{(0.27446220,\ 0.27446221).}
\]

I have no uniqueness proof.

### 17.3 Other integer sensitivities

The numerical equality points of the two proposed central directions are:

| \(\Delta\) | Numerical root |
|---:|---:|
| 2 | 0.274462202754606659 |
| 3 | 0.326219009501934340 |
| 4 | 0.356967941101549421 |
| 5 | 0.375946610813927271 |

For \(\Delta=3\), I additionally certified all admissible partitions at \(0.32621900\) and \(0.32621902\).

The all-ones vector wins at the first point. The coordinate wins at the second.

For \(\Delta=4,5\), the displayed crossing values concern the two central expressions. I did not certify that these are global direction changes.

The independent scan over all partitions for \(\Delta=2,3\) used scales \(0.20\) through \(0.60\) in steps of \(0.01\), followed by \(0.65,0.70,0.75,0.85,1,1.5,2.5\).

It found no intermediate winning direction.

At \(\sigma=0.5\), my interval computation additionally proves

\[
M(4,0.5)=\mu(4)=9.046932547983\ldots.
\]

It compared all squared norms up to 16.

The coordinate and composition values illustrate the accounting improvement.

| \(\Delta\) | \(\sigma\) | Exact universal GDP parameter | \(\Delta\mu_*\) | Reduction |
|---:|---:|---:|---:|---:|
| 2 | 0.5 | 4.710450 | 4.976764 | 5.35% |
| 3 | 0.5 | 6.932519 | 7.465146 | 7.14% |
| 4 | 0.5 | 9.046933 | 9.953528 | 9.11% |
| 3 | 1 | 3.133986 | 3.137280 | 0.105% |

## 18. Independent numerical certification method

I used `mpmath` at 60 decimal digits for numerical evaluation and 78 decimal digits for directed interval arithmetic.

The numerical scripts compute the projected distribution by direct convolution of unnormalized scalar Gaussian polynomials.

They invert the normal upper tail directly. This avoids cancellation from subtracting an extremely small tail from one.

The interval calculation uses the following separate proof.

### 18.1 Enclosing the projected law

For \(\sigma\le1\), truncate each input coordinate at absolute value 25. For \(1<\sigma\le2\), truncate at 50.

The sub-Gaussian tail bound and a union bound over at most 16 coordinates show that the discarded probability is below \(10^{-105}\).

For every residue \(0\le j<n\), enclose its probability by the finite convolution value plus the interval

\[
[-10^{-105},10^{-105}].
\]

Multiply by the Gaussian correction factor to enclose the periodic coefficients \(r_j\).

Extend to all integer points using exact periodicity.

Upper tails beyond the finite summation point \(J\) are enclosed by

\[
\left[0,\exp\left(-\frac{(J+1)^2}{2n\sigma^2}\right)\right].
\]

### 18.2 Enclosing the normal quantiles

For \(z\le9\), use the positive series

\[
\Phi(z)-\frac12=
\phi(z)\sum_{j\ge0}\frac{z^{2j+1}}{(2j+1)!!}.
\]

I used 220 terms and bounded the remainder by the preceding term.

For \(z>9\), repeated integration by parts gives alternating upper and lower Mills expansions. I used consecutive truncations through the term of order \(z^{-29}\).

For each computed quantile candidate \(z\), I verified the strict interval inequalities

\[
Q_{\rm n}(z-10^{-10})>T,
\qquad Q_{\rm n}(z+10^{-10})<T.
\]

This encloses each window to radius \(2\cdot10^{-10}\).

### 18.3 Excluding the infinite tail

I used an additional certificate with a smaller numerical cutoff.

Let \(k\ge1\), \(z=k/(\sqrt n\,\sigma)\), \(l=cn\), and \(\nu=c\sqrt n/\sigma\).

Let \(R_r=\max r/\min r\) and \(d_k=e^{-k/(n\sigma^2)}\).

For \(j\ge1\),

\[
\frac{p_{k+j}}{p_k}
\le R_r d_k^j.
\]

Thus

\[
\Pr[Y\ge k]\le p_k
\left(1+\frac{R_rd_k}{1-d_k}\right).
\]

Translation by \(l\) gives

\[
\frac{p_{k+l}}{p_k}
=
e^{-\nu z-\nu^2/2}.
\]

Consequently,

\[
\frac{\Pr[Y\ge k+l]}{\Pr[Y\ge k]}
\ge
\frac{e^{-\nu z-\nu^2/2}}
{1+R_rd_k/(1-d_k)}.
\]

For \(z\ge16\), the normal Mills lower bound implies

\[
Q_{\rm n}(z-1/4)>e^{-z^2/2}.
\]

The sub-Gaussian bound therefore gives \(g(k-1)>z-1/4\).

Every subsequent window is smaller than \(B\) when \(B>\nu\) and

\[
(B-\nu)z+\frac{B^2-\nu^2}{2}-\frac B4
>
\log\left(1+\frac{R_rd_k}{1-d_k}\right).
\]

The left side increases with \(k\). The right side decreases.

This certifies the entire remaining tail from one comparison.

For \(D=(2,1)\), \(\sigma=1\), the certificate succeeded with \(B=2.256\) and \(k=59\).

For the \(\Delta=2\) crossing endpoints, \(B=9.88\) sufficed. For the \(\Delta=3\) crossing endpoints, \(B=11\) sufficed.

These are computer-assisted mathematical certificates. Their trusted numerical component is `mpmath` interval arithmetic. They have no Lean verification.

## 19. V5 consequence. The fixed-noise large-dimension limit

The note leaves the maximization of the large-deviation expression open.

I obtained a proof.

**Correctness: FULLY PROVED. Prior art: NOT FOUND for this limit.**

For every fixed \(\sigma>0\),

\[
\boxed{
\lim_{d\to\infty}
\frac{\mu(\mathbf1_d)}{\sqrt d}
=
\sqrt{\frac1{\sigma^2}
+8\log\frac{\theta_0}{\theta_{1/2}}}.}
\]

### 19.1 Rate function

Let \(I\) be the Cramér rate function of one scalar discrete Gaussian.

Completing the square in its MGF gives

\[
I(x)=\frac{x^2}{2\sigma^2}+R(x),
\]

where

\[
R(x)=
\sup_{t\in\mathbb R}
\left(
\log\frac{\theta_0}{\theta_t}
-\frac{(x-t)^2}{2\sigma^2}
\right).
\]

The function \(R\) is even, one-periodic and nonnegative.

Write

\[
L=\log\frac{\theta_0}{\theta_{1/2}}>0.
\]

### 19.2 A theta inequality

The Jacobi product [DLMF 20.5.3](https://dlmf.nist.gov/20.5#E3), combined with Poisson summation, gives

\[
\frac{\theta_t}{\theta_{1/2}}
=
\prod_{j\ge1}
\left(1+
\frac{4q^{2j-1}}{(1-q^{2j-1})^2}
\cos^2(\pi t)\right),
\]

where \(q=e^{-2\pi^2\sigma^2}\).

For \(a>0\) and \(0\le u\le1\), concavity gives

\[
\log(1+au)\ge u\log(1+a).
\]

Therefore

\[
\log\frac{\theta_t}{\theta_{1/2}}
\ge L\cos^2(\pi t).
\]

For \(0\le t\le1\),

\[
|\cos(\pi t)|\ge2|t-1/2|.
\]

Hence

\[
\log\frac{\theta_0}{\theta_t}
\le L-4L(t-1/2)^2.
\]

For \(x\in[0,1]\), periodicity and reflection allow the supremum defining \(R(x)\) to be restricted to \(t\in[0,1]\). Folding any other \(t\) into that interval preserves the theta value and can only reduce its distance to \(x\).

Minimizing the two quadratic penalties gives

\[
R(x)\le
L-\frac{4L(x-1/2)^2}{1+8\sigma^2L}.
\]

Equality holds at \(x=1/2\).

### 19.3 Maximizing the limiting window

For \(0\le x\le1\), define

\[
w(x)=\sqrt{2I(x)}+\sqrt{2I(1-x)}.
\]

Reflection and periodicity give \(R(x)=R(1-x)\).

Set \(C^2=\sigma^{-2}+8L\).

The preceding quadratic inequality is equivalent to

\[
\sqrt{\frac{x^2}{\sigma^2}+2R(x)}
+
\sqrt{\frac{(1-x)^2}{\sigma^2}+2R(x)}
\le C.
\]

One can verify the equivalence by squaring twice. The intermediate right-hand sides are nonnegative under the displayed bound.

At \(x=1/2\), equality holds.

For \(x\ge1\),

\[
w(x)=
\sqrt{\frac{x^2}{\sigma^2}+2R(x)}
-
\sqrt{\frac{(x-1)^2}{\sigma^2}+2R(x)}
\le\frac1\sigma<C.
\]

The inequality follows because the derivative of
\(\sqrt{y^2/\sigma^2+2R(x)}\) is bounded by \(1/\sigma\) for positive \(y\), with \(R(x)\) fixed.

Reflection covers negative \(x\).

Thus the global maximum of the limiting expression is \(C\).

### 19.4 Interchanging the maximum and limit

For a sequence of integer cuts \(t_d\) with \(t_d/d\to x\), Cramér's theorem gives the corresponding exponential upper-tail rates.

Normal quantile inversion converts these rates to the displayed \(w(x)\).

At zero-rate boundary points, monotonicity and a squeeze by fixed positive deviations give the same conclusion.

It remains to exclude cuts escaping faster than \(d\).

Use the certificate of Section 10 with \(N=d\) and \(B=C\sqrt d\).

For \(i/d\to\infty\),

\[
v_0(i)=\frac{i+1}{\sqrt d\,\sigma}
+o\left(\frac{i}{\sqrt d}\right).
\]

The leading coefficient on the left of the certificate is \(C/\sigma\). The coefficient on the right is \(1/\sigma^2\).

Since \(C>1/\sigma\), the certificate holds uniformly beyond \(i=Kd\) for a sufficiently large fixed \(K\) and all sufficiently large \(d\).

Every maximizing subsequence can therefore be restricted to a compact interval of normalized cuts, or it already satisfies the desired upper bound.

The V5 lower bound gives the matching \(\liminf\).

This completes the proof.

### 19.5 Numeric checks

At \(\sigma=0.5\),

\[
C=2.0567343385998706\ldots.
\]

The recomputed central values divided by \(\sqrt d\) were:

| \(d\) | Central value divided by \(\sqrt d\) |
|---:|---:|
| 1 | 2.488381904226 |
| 4 | 2.154887699594 |
| 16 | 2.081260314301 |
| 64 | 2.062844212009 |
| 144 | 2.059447541802 |

I also checked the one-variable rate-function grid for the five stated scales. Every maximum occurred at \(1/2\).

### 19.6 The fixed-\(\nu\) statement

Suppose \(\|D\|\to\infty\) and \(\sigma=\|D\|/\nu\), with fixed \(\nu>0\).

The strict lower bound and G6 give

\[
\nu<\mu(D)\le\|D\|\mu_*(\sigma)
=\nu+O(\|D\|^{-2}).
\]

Thus the exact parameter tends to \(\nu\) from above.

This proof is uniform over directions.

The condition \(\|D\|\to\infty\) is necessary. Increasing ambient dimension by padding a fixed vector with zeros leaves its exact parameter unchanged.

For the two special families in the note, the reported leading excesses also hold.

For \(\mathbf1_d\), the scalar comparison has mesh \(h=\nu/d\). For a coordinate shift of magnitude \(\sqrt d\), the mesh is \(h=\nu/\sqrt d\).

The midpoint expansion of the discrete CDF on a fixed bounded normal interval is

\[
F(j)=\Phi(x)+\frac{h^2}{24}x\phi(x)+O(h^4),
\qquad x=(j+1/2)h.
\]

It follows by summing the midpoint Taylor errors, including the Gaussian normalization correction. Inverting gives

\[
g(j)=x+\frac{h^2x}{24}+O(h^4).
\]

The central endpoints remain bounded. Their distance is \(\nu\).

For \(\mathbf1_d\), the iterative convolution bound in Section 16 makes the modulation error exponentially small in \(d\).

Consequently the two excesses are asymptotic to

\[
\frac{\nu^3}{24d^2},
\qquad
\frac{\nu^3}{24d},
\]

respectively.

The coordinate example requires an integer \(\sqrt d\).

## 20. B6, V6. Distributed sums

**Correctness: FULLY PROVED. Prior art: FOLLOWS EASILY.**

Let \(X_1,\ldots,X_n\) be independent vector discrete Gaussians of common scale \(\sigma\). Let \(Y=\sum_iX_i\).

Under the alternative, translate every client by the same integer vector \(E\).

The joint likelihood ratio is

\[
\exp\left(
\frac{E\cdot\sum_i x_i-n\|E\|^2/2}{\sigma^2}
\right).
\]

It depends only on the sum.

Conditioning on any sum gives identical conditional distributions under the two hypotheses.

Therefore the sum is sufficient. The joint experiment and the aggregated experiment have identical trade-off functions.

In particular,

\[
\boxed{
\mu_n(nE)=\mu(E,\ldots,E).}
\]

For a scalar unit \(E\),

\[
\boxed{
\mu_n(n)=\mu(\mathbf1_n)\le\sqrt n\,\mu_*.}
\]

For an arbitrary split \(s=\sum_iE_i\), postprocessing gives

\[
\mu_n(s)\le\mu(E_1,\ldots,E_n).
\]

The sum is sufficient for this split only when all \(E_i\) agree.

Indeed, change two client values by \(v\) and \(-v\). The sum is unchanged. The log likelihood ratio changes by \((E_i-E_j)\cdot v/\sigma^2\).

This vanishes for all integer \(v\) exactly when \(E_i=E_j\).

The exact shift-one problem for the sum remains open in general.

### 20.1 Numeric checks

I recomputed the affinity lower bound, the central unit cell and the central shift-\(n\) window divided by \(n\).

| \(\sigma\) | \(n\) | \(b_n\) | Central unit cell | Central shift-\(n\) value divided by \(n\) |
|---:|---:|---:|---:|---:|
| 0.5 | 2 | 1.531415753 | 1.835908374 | 1.590715856 |
| 0.5 | 32 | 0.381296734 | 0.386567442 | 0.365745823 |
| 0.6 | 32 | 0.298117038 | 0.299672142 | 0.297159220 |
| 0.7 | 8 | 0.505686903 | 0.511818726 | 0.510867552 |
| 1 | 32 | 0.176776714 | 0.177007531 | 0.177007029 |

These agree with the note.

For \(n=32,\sigma=0.5\), the value \(0.386567442\) is a lower bound for the exact shift-one parameter until central optimality is proved.

The claimed upper endpoint based on that value remains conditional on S3.

### 20.2 Prior art

[Theorem 15 of the discrete Gaussian paper](https://arxiv.org/pdf/2004.00010) gives the likelihood-ratio calculation for the joint experiment.

Assigning the same shift to each client makes that ratio a function of the aggregate. Sufficiency gives V6 immediately.

[The distributed discrete Gaussian paper, Proposition 13](https://arxiv.org/pdf/2102.06387) analyzes privacy of sums through concentrated-DP bounds.

I found no explicit statement of the equality for divisible shifts. The derivation is elementary.

# 21. Ranking for Lean formalization

| Rank | Result | Language-model relevance | Collision risk | Expected proof length |
|---|---|---|---|---|
| 1 | T1, including the small-sensitivity floor | High for private inference | Low to medium | Short for the upper bound, medium for sharpness |
| 2 | T2, using T6 | High for truncated private inference | Low | Short to medium |
| 3 | V4(a), using V3 | High for quantized private training | Low to medium | Long |

### Rank 1. T1

The main result is the complete privacy profile above the established nucleus threshold.

It resolves the missing regime in `Nucleus.lean`.

Its upper bound uses the existing `softmax_odds_le`, finite sums, a single square inequality and monotonicity of the hockey-stick profile.

The fixed-vocabulary lower bound requires only nearly uniform laws and two prescribed supports.

The large-vocabulary sharpness proof requires convergence of finite group masses. It is the longest part of the decoder result.

The inference significance is direct. A worst-case support floor can dominate the effect of reducing score sensitivity by several orders of magnitude.

### Rank 2. T2

The relative min-p threshold is a common inference operation. Its privacy behavior differs considerably from the nucleus envelope.

The reusable T6 lemma supplies nearly all of the event-level analysis.

The remaining proof consists of maximum-weight comparisons, finite sums and a one-parameter limiting witness.

The inclusive boundary at \(b=\log(1/p_{\min})\) gives a useful exact specification for implementations.

I found less direct prior-art overlap here than for the public-prior formula or the general support characterization.

### Rank 3. V4(a)

This result changes the universal GDP accountant for integer sensitivity in proved noise ranges.

It uses existing exact scalar results and connects them to an optimization problem that G6 leaves open.

The main formal dependencies are the projected lattice law, periodicity, comparison of normal quantiles, a quantitative smoothing bound and a scalar midpoint estimate.

The explicit sufficient ranges in Section 13 avoid needing a general asymptotic expansion merely to prove eventual coordinate optimality for integer sensitivity.

V5 has a shorter proof. Its main calculation follows readily from established affinity and theta identities. V4(a) has greater independent mathematical content.

# 22. Reading record and limits

### Local material read

I read both research notes in full.

- `scan6_truncation.md`
- `scan6_vector_dgauss.md`

I read Sections 2 and 3 of `docs/离散高斯、解码、抽样率与审计.md`.

I examined the relevant definitions, theorem statements, constructions and selected proofs in:

- `Selection/BoxSoftmax.lean`
- `Selection/Nucleus.lean`
- `Selection/NucleusOdd.lean`
- `DiscreteGaussian/Basic.lean`
- `DiscreteGaussian/Cell.lean`
- `DiscreteGaussian/Centre.lean`
- `DiscreteGaussian/Tradeoff.lean`
- `DiscreteGaussian/Shift.lean`
- `DiscreteGaussian/Vector.lean`

I did not reread every internal Lean proof.

I examined the relevant sections of the three earlier reviews:

- `codex_scan5_lean_audit_a.md`, especially Sections 1, 2, 4 and 7.
- `codex_scan4_dgauss_check.md`, especially Sections 9, 10 and the interval calculation for \((1,1)\).
- `codex_scan5_lattice_check.md`, especially Sections 3, 4 and 6.4.

I read all Python source files in `trunc6/` and `vecdg6/`. I did not rely on their stored logs for the independent results.

### External papers read in relevant passages

| Source | Material examined |
|---|---|
| [1904.09751](https://arxiv.org/pdf/1904.09751) | Nucleus definition in Section 3.1 |
| [1805.00904](https://arxiv.org/pdf/1805.00904) | Theorem 3.4, proof and surrounding bounds |
| [1905.04273](https://arxiv.org/pdf/1905.04273) | Definition 4.2, common and exceptional outcomes, Lemmas 5.6 and 5.7 |
| [1909.13830](https://arxiv.org/pdf/1909.13830) | Selected bounded-range passages |
| [1905.02383](https://arxiv.org/pdf/1905.02383) | Blackwell characterization, GDP composition, affinity-related passages |
| [2004.00010](https://arxiv.org/pdf/2004.00010) | Proposition 5 and its calculation, Theorem 15, MGF and tail bounds |
| [2102.06387](https://arxiv.org/pdf/2102.06387) | Theorem 11, Corollary 12 and Proposition 13 |
| [2201.00971](https://arxiv.org/pdf/2201.00971) | Discussion of truncated decoding |
| [2308.08343](https://arxiv.org/pdf/2308.08343) | Examples 8 and 10 concerning the discrete Gaussian |
| [2310.16111](https://arxiv.org/pdf/2310.16111) | Section 4.5 |
| [2402.05864v3](https://arxiv.org/html/2402.05864v3) | Appendix B.2 and the decoder examples |
| [2403.15638](https://arxiv.org/pdf/2403.15638) | Section 5.1 on sampling assumptions |
| [2407.01082](https://arxiv.org/pdf/2407.01082) | Min-p definition and sampling procedure |
| [2410.02016](https://arxiv.org/pdf/2410.02016) | Public top-k screening passages |
| [2410.09296](https://arxiv.org/pdf/2410.09296) | Theorem A.7 and surrounding trade-off formulas |
| [2501.19287](https://arxiv.org/pdf/2501.19287) | Public support selection and truncation passages |
| [2507.02974v3](https://arxiv.org/html/2507.02974v3) | Section 4, clipping, sensitivity, Algorithm 1 and public expanded vocabulary |
| [2507.19116](https://arxiv.org/pdf/2507.19116) | Selected passages around Appendix A.4, Lemma 4 |
| [2606.29835v1](https://arxiv.org/html/2606.29835v1) | Sections 3.1 and 3.2, Propositions 3.3 and 3.4, selected approximation passages in Section 6 |
| [2610.17249v1](https://arxiv.org/html/2610.17249v1) | Theorem 3.1 and its bounded-range privacy profile |
| [2611.01218](https://arxiv.org/pdf/2611.01218) | Section 4 discussion of direct discrete Gaussian GDP analysis |
| [DLMF 20.5](https://dlmf.nist.gov/20.5) | Theta product identity 20.5.3 |

The papers were read through browser-accessible text. I did not read every listed paper from beginning to end.

### Not read

- eprint.iacr.org. Not read.
- OpenReview. Not read.
- Project Euclid. Not read.
- arXiv 2610.02414. Search result only. The paper text was inaccessible.
- arXiv 2611.28790. Not read. The paper text was inaccessible.
- arXiv 2206.04572, 2507.04531, 2607.06320, 2608.00144, 2610.26442, 2612.07928 and 2612.33609. Not independently read in this review.
- The Zenodo and repository searches described in the two notes were not independently reproduced.
- Complete forward citation lists for the closest sources were not examined.

My search included private nucleus sampling, private top-k decoding, min-p truncation, private candidate support, bounded-range mechanisms, public base measures, discrete Gaussian GDP, exact composed trade-off curves, vector sensitivity directions, affinity bounds and distributed discrete Gaussian noise.

### Independent work performed

The seven independent scripts are `decoder.py`, `endpoints.py`, `vector.py`, `sweep.py`, `limits.py`, `cert.py` and `centres.py`.

All are confined to the authorized scratch directory. I used an existing local Python environment containing NumPy and mpmath. The default `uv` cache operation was blocked by the sandbox.

No project source, documentation or review file was changed. I ran no `lake build`. No paper was saved to disk.