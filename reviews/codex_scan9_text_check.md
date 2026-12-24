# codex review (check of claims: text privatization), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| T1. Theorem 3, noisy embedding, all eight experimental settings | FALSE | NOT FOUND for the counterexample | [2410.08027v1](https://arxiv.org/html/2410.08027v1), 10 October 2024 | Low to medium |
| T1. Exact privacy loss for a fixed displacement | FULLY PROVED | FOLLOWS EASILY | [1810.00877v2](https://arxiv.org/html/1810.00877v2), 5 February 2019 | Medium |
| T1. Exact worst displacement and minimum corrected half-width under the stated concavity condition | FULLY PROVED | NOT FOUND | [1810.00877v2](https://arxiv.org/html/1810.00877v2), 5 February 2019 | Low to medium |
| T1. Released word, the note's three-word example at the four small budgets | FULLY PROVED | NOT FOUND | [2410.08027v1](https://arxiv.org/html/2410.08027v1), 10 October 2024 | Low |
| T1. Released word, counterexamples at all eight budgets | FULLY PROVED | NOT FOUND | [2410.08027v1](https://arxiv.org/html/2410.08027v1), 10 October 2024 | Low |
| T1. Validity in dimension one | FULLY PROVED | FOLLOWS EASILY | [1810.00877v2](https://arxiv.org/html/1810.00877v2), 5 February 2019 | High |
| T2. Theorem 4.1, bucketized exponential mechanism | FALSE | NOT FOUND for the counterexample | [2505.05922v1](https://arxiv.org/html/2505.05922v1), 9 May 2025 | Low to medium |
| T2. Repair by adding \(\log N_b\) | FULLY PROVED | FOLLOWS EASILY | [2505.05922v2](https://arxiv.org/html/2505.05922v2), 15 May 2025 | High |
| T2. Absence of violations for \(\epsilon\ge6\), with 50 buckets | FALSE under the same-output sensitivity reading. FULLY PROVED under the full-range reading | NOT FOUND | [2505.05922v2](https://arxiv.org/html/2505.05922v2), 15 May 2025 | Low to medium |
| T2. Equal numbers of nonempty buckets suffice | FALSE under the same-output sensitivity reading. FULLY PROVED under the full-range reading | NOT FOUND for the distinction | [2505.05922v2](https://arxiv.org/html/2505.05922v2), 15 May 2025 | Low |
| T3. Exact pure privacy parameter of the uniform fallback mechanism | FULLY PROVED | FOLLOWS EASILY | [2410.22699](https://arxiv.org/html/2410.22699v1), 30 October 2024, and [2510.09485](https://arxiv.org/html/2510.09485v1), 10 October 2025 | High |
| T4. The historical observation about the proof in v1 and its absence in v2 and v3 | FULLY PROVED | KNOWN for the version history. NOT FOUND for an earlier public diagnosis | [2106.07094v1](https://arxiv.org/html/2106.07094v1), 13 June 2021 | Low as a historical remark |

## 1. T1. High-dimensional truncated Laplacian noise

### 1.1. Version-specific verdicts

I checked the [arXiv submission history](https://arxiv.org/abs/2410.08027). It contains one version.

The [EMNLP 2024 proceedings entry](https://aclanthology.org/2024.emnlp-main.231/) identifies the main-track paper, pages 3980 to 3993. Its HTML contains the abstract and publication information. The mathematical text is available through a PDF link. I did not read that PDF.

| Version and example | Verdict | Reason |
|---|---|---|
| arXiv v1, Theorem 3, noisy vector, displacement along one coordinate | CONFIRMED AS PRINTED FAILS | An event has probability zero under one input and probability greater than the advertised \(\delta\) under the other. |
| arXiv v1, Theorem 3, diagonal displacement in 300 dimensions | CONFIRMED AS PRINTED FAILS | The exact loss is between 0.84294 and 0.98693 at the six relevant budgets. |
| arXiv v1, unrestricted diagonal displacement in 500 or 1700 dimensions | CONFIRMED AS PRINTED FAILS | These are admissible instances of Theorem 3. |
| arXiv v1, 300 original dimensions with fixed dummy coordinates | CONFIRMED AS PRINTED FAILS | The two losses are 0.370893 and 0.122908. |
| arXiv v1, Algorithm 1, note's three-word vocabulary, \(\epsilon\le0.5\) at the four experimental budgets | CONFIRMED AS PRINTED FAILS | The output word itself distinguishes the two inputs. |
| arXiv v1, Algorithm 1, same vocabulary, \(\epsilon\ge1\) | NOT CONFIRMED | This particular vocabulary satisfies pure privacy at those budgets. |
| arXiv v1, Algorithm 1, new three-word vocabulary, all eight budgets | CONFIRMED AS PRINTED FAILS | Equation (2) uses the original public embeddings as projection sites. |
| arXiv v1, Algorithm 1, new vocabulary consisting entirely of unit vectors, all eight budgets | CONFIRMED AS PRINTED FAILS | The construction also works when every projection site already satisfies the clipping constraint. |
| arXiv v1, literal interpretation of the repeated coordinate in Theorem 3 | DEPENDS ON A READING | Perfectly correlated coordinates have a different, immediate support failure. The surrounding text explicitly specifies independence. |
| EMNLP proceedings, all examples | NOT CONFIRMED | I could not inspect the proceedings theorem and proof in HTML. |

The last distinction matters for a public statement. The verified mathematical claims concern arXiv v1.

### 1.2. What is released

I read Definition 2, Sections 4 and 5, Algorithm 1, Equations (1) to (3), Theorems 1 to 4, the relevant experimental descriptions, and Appendix B of [arXiv v1](https://arxiv.org/html/2410.08027v1).

Definition 2 compares every pair of words in a fixed discrete vocabulary. The output may belong to a general output space.

Write \(\phi(w)\in\mathbb R^d\) for the public embedding. Define

\[
x(w)=\phi(w)\min\left(1,\frac{C}{\|\phi(w)\|_2}\right),
\qquad C>0.
\]

Theorem 3 specifies the mechanism

\[
M(w)=x(w)+\eta.
\]

The observer in this theorem receives the noisy embedding.

Algorithm 1 performs a further calculation. Its returned value is a string of replacement words. At one position the replacement is

\[
\widehat w=\arg\min_{v\in\mathcal W}
       \|\phi(v)-M(w)\|_2.
\]

The projection sites in Equation (2) are the original public embeddings \(\phi(v)\).

The paper explicitly describes independent, identically distributed noise coordinates before Theorem 3. The theorem contains a repeated subscript in its vector notation. I used the independent-coordinate interpretation throughout the main analysis.

The note reads the two output mechanisms correctly.

### 1.3. Exact hypotheses and modelling choices

Let

\[
D=2C,\qquad D_1=2C\sqrt d,\qquad
p=\delta^{1/d},\qquad \alpha=\frac{\epsilon}{D_1}.
\]

The printed parameters are

\[
A=-\frac1\alpha\log\left(1-\frac{\epsilon}{2p\sqrt d}\right),
\qquad B=\frac{2C}{p}.
\]

Each coordinate has density

\[
f(z)=\frac{e^{-\alpha|z|}}B\mathbf 1_{\{|z|\le A\}}.
\]

The theorem claims word-level \((\epsilon,\delta)\)-DP for \(M\), subject to the printed restriction

\[
\epsilon\le 2p\sqrt d.
\]

For finite \(A\), I use \(0<\epsilon<2p\sqrt d\) and \(0<\delta<1\). At equality the logarithm has argument zero. The limiting distribution is ordinary Laplace.

| Modelling choice | Verdict | Check |
|---|---|---|
| Any two distinct vocabulary words | MATCHES THE PAPER | Definition 2 explicitly quantifies over all word pairs. |
| One changed word in a sentence of fixed length | MATCHES THE PAPER | A sentence of length one suffices. |
| Public embedding table | MATCHES THE PAPER | Section 2 describes the table as public. |
| Euclidean clipping | MATCHES THE PAPER | Equation (1). |
| Arbitrary positive clipping threshold | MATCHES THE PAPER | The threshold is a hyperparameter. |
| Setting \(C=1\) | MATCHES THE PAPER | Positive rescaling preserves every relevant probability. |
| Independent coordinates | MATCHES THE PAPER | Section 4 states this explicitly. |
| Observing the noisy vector in Theorem 3 | MATCHES THE PAPER | This is the mechanism displayed in the theorem. |
| Observing only the projected word in Algorithm 1 | MATCHES THE PAPER | The returned object is a string. |
| Projection onto original embeddings | MATCHES THE PAPER | Equation (2). |
| Requiring every original embedding to satisfy the clipping norm | DIFFERS | Equation (1) permits larger original embeddings. I also give an example satisfying this extra restriction. |
| Artificial vocabulary | MATCHES THE PAPER | The theorem imposes no distributional or training constraint on the embedding table. |
| Vocabulary of exactly \(10^4\) words | DIFFERS for the small examples | This is an experimental choice. The constructions can be enlarged to this size. |
| Arbitrary displacement in all padded coordinates | DIFFERS for the padding experiment | Fixed dummy coordinates have zero displacement. |
| Actual GloVe, fastText or trained random embeddings realizing the examples | CANNOT TELL | I did not inspect those tables. |
| The public implementation performing the stated clipping | CANNOT TELL | I did not independently inspect the implementation. |

No mathematical hypothesis of Theorem 3 excludes the examples.

### 1.4. Independent numerical reconstruction

I used 95-digit arithmetic. I evaluated the distribution function directly. I calculated the probabilities of all three Voronoi intervals in the note's word example.

For the vector mechanism, the following are exact worst-case values over unrestricted clipped embeddings, rounded for display. The proof of optimality appears in Section 1.7.

| \(d\) | \(\epsilon\) | Printed \(\delta\) | Printed \(A/C\) | Loss along one coordinate | Worst vector loss |
|---:|---:|---:|---:|---:|---:|
| 300 | 0.05 | \(2.40992\,10^{-181}\) | 4.011592 | 0.248915730 | 0.986920118 |
| 300 | 0.1 | \(2.40992\,10^{-181}\) | 4.023273 | 0.247827978 | 0.986588957 |
| 300 | 0.2 | \(2.40992\,10^{-181}\) | 4.046912 | 0.245641983 | 0.985901180 |
| 300 | 0.5 | \(2.40992\,10^{-181}\) | 4.120116 | 0.238999304 | 0.983618061 |
| 300 | 1 | \(2.40992\,10^{-181}\) | 4.250415 | 0.227640677 | 0.978958535 |
| 300 | 5 | \(2.40992\,10^{-181}\) | 5.966648 | 0.122493357 | 0.842945558 |
| 500 | 10 | \(9.33264\,10^{-302}\) | 10.054947 | 0.033282535 | 0.449245882 |
| 1700 | 20 | \(3.14786\,10^{-1024}\) | 14.477540 | 0.009606713 | 0.266266763 |

The experimental setup uses 300-dimensional embeddings. It introduces dummy dimensions at the two largest budgets.

With 300 informative coordinates and the rest fixed, the exact worst losses are as follows.

| Original dimension | Dimension used to calibrate noise | \(\epsilon\) | Worst loss |
|---:|---:|---:|---:|
| 300 | 500 | 10 | 0.370893232 |
| 300 | 1700 | 20 | 0.122907503 |

The corresponding unrestricted 500-dimensional and 1700-dimensional values in the note are correct. They describe a larger class of input embeddings.

I also obtained the following checks.

* \(d=2,\epsilon=1/2,\delta=1/16\) gives diagonal loss \(0.114186964931\).
* \(d=1,\epsilon=1/4,\delta=1/4\) gives loss \(0.142012708344\).
* \(d=300,\delta=10^{-5}\) gives diagonal losses \(0.999999963442\), \(0.999999560899\) and \(0.999066147307\) at \(\epsilon=0.05,5,20\), respectively.

### 1.5. The failing proof step

Appendix B defines two translated support boxes \(\mathcal S_1,\mathcal S_2\).

The density-ratio argument on their intersection works.

The subsequent volume inequality fails. Write \(s\) for the difference of the two centers. The exact volume of one support outside the other is

\[
|\mathcal S_2\setminus\mathcal S_1|
=(2A)^d-\prod_{i=1}^d(2A-|s_i|)_+.
\]

Appendix B bounds this volume by \(D^d\).

For \(s=(D,0,\ldots,0)\) and \(D<2A\), the actual volume is

\[
D(2A)^{d-1}.
\]

The proof uses a coordinatewise intersection of exceptional conditions. The support difference is their union.

There are two further issues in the printed argument.

* The natural upper bound on the joint density is \(B^{-d}\).
* The common part of the event decomposition must use \(\mathcal S_1\cap\mathcal S_2\). The displayed definition of \(\mathcal T_0\) uses a union and therefore does not give the claimed disjoint decomposition.

Correcting these two expressions leaves the volume problem intact.

### 1.6. Complete proof of the exact fixed-displacement result

**Statement.** Let \(d\ge1\), \(\alpha>0\), \(A>0\), and

\[
B=\frac{2(1-e^{-\alpha A})}{\alpha}.
\]

Let \(\eta\) have independent coordinates with density \(f\) defined in Section 1.3.

Let \(P\) and \(Q\) be the laws of \(x+\eta\) and \(x'+\eta\). Set \(s=x-x'\). Suppose

\[
\alpha\|s\|_1\le\epsilon.
\]

Define

\[
T_A(r)=\Pr(\eta_1>A-r),\qquad r\ge0.
\]

Then

\[
\boxed{
\sup_E\{P(E)-e^\epsilon Q(E)\}
=1-\prod_{i=1}^d(1-T_A(|s_i|)).
}
\]

The same value holds with \(P,Q\) exchanged. Both suprema are attained.

**Proof.**

Let \(S_x=x+[-A,A]^d\), and define \(S_{x'}\) similarly.

The two distributions have densities. On \(S_x\cap S_{x'}\),

\[
\frac{dP}{dQ}(z)
=\exp\left(\alpha\sum_i
       (|z_i-x_i'|-|z_i-x_i|)\right)
\le e^{\alpha\|s\|_1}
\le e^\epsilon.
\]

For any measurable \(E\), split it into its intersection with \(S_{x'}\) and its complement. The density bound gives

\[
P(E)-e^\epsilon Q(E)
\le P(S_x\setminus S_{x'}).
\]

Taking \(E=S_x\setminus S_{x'}\) gives equality, since \(Q(E)=0\).

Under \(P\), membership in \(S_{x'}\) requires

\[
-A\le \eta_i+s_i\le A
\]

for every coordinate.

For \(s_i\ge0\), this condition has probability \(1-T_A(s_i)\). Symmetry gives the same formula with \(|s_i|\) for negative \(s_i\).

Independence gives

\[
P(S_{x'})=\prod_i(1-T_A(|s_i|)).
\]

Taking the complement proves the result. Symmetry gives the reverse direction. ∎

The complete scalar formula is

\[
T_A(r)=
\begin{cases}
\displaystyle\frac{e^{-\alpha A}(e^{\alpha r}-1)}
{\alpha B},&0\le r\le A,\\[6pt]
\displaystyle1-\frac{e^{-\alpha A}
(e^{\alpha(2A-r)}-1)}{\alpha B},
&A\le r\le2A,\\[6pt]
1,&r\ge2A.
\end{cases}
\]

It follows by integrating the density and using reflection symmetry.

For a fixed finite embedding table, the exact vector privacy parameter is the maximum of this expression over its word pairs.

Over all clipped embedding tables, the admissible displacements form the closed Euclidean ball of radius \(2C\). Every such displacement is realizable using \(s/2\) and \(-s/2\).

The objective is continuous. The ball is compact. Therefore the maximum is attained.

### 1.7. Complete proof of the worst displacement

This proves the note's concavity criterion. It also proves that the criterion holds throughout the printed family \(\delta=4^{-d}\).

**Statement.** Let \(R>0\), \(\alpha>0\), \(A\ge R\), and

\[
\kappa=\frac{1}{2(e^{\alpha A}-1)},\qquad c=\alpha R.
\]

Suppose

\[
0<c<1,\qquad
\kappa e^c\le(1+\kappa)(1-c).
\tag{1}
\]

Among all \(s\in\mathbb R^m\) with \(\|s\|_2\le R\),

\[
1-\prod_i(1-T_A(|s_i|))
\]

has maximum

\[
\boxed{1-\left(1-T_A(R/\sqrt m)\right)^m.}
\]

A displacement with every coordinate equal to \(R/\sqrt m\) attains it.

**Proof.**

For \(0\le r\le R\),

\[
T_A(r)=\kappa(e^{\alpha r}-1).
\]

Put

\[
F(u)=-\log(1+\kappa-\kappa e^{\alpha\sqrt u}),
\qquad 0\le u\le R^2.
\]

Its logarithm has positive argument. Indeed \(T_A(r)\le1/2\) in this range.

For \(u>0\), write \(t=\alpha\sqrt u\). Differentiation gives

\[
F'(u)=\frac{\alpha^2\kappa}{2}
\frac{e^t}{t(1+\kappa-\kappa e^t)}.
\]

The derivative with respect to \(t\) of the fraction on the right has the sign of

\[
\kappa e^t-(1+\kappa)(1-t).
\]

This expression is increasing in \(t\). Condition (1) makes it nonpositive throughout \(0<t\le c\).

Thus \(F\) is increasing and concave on the open interval. Its continuity at zero extends concavity to the closed interval.

Jensen's inequality now gives

\[
\sum_{i=1}^m F(s_i^2)
\le mF\left(\frac{\sum_i s_i^2}{m}\right)
\le mF(R^2/m).
\]

The original objective equals

\[
1-\exp\left(-\sum_iF(s_i^2)\right).
\]

This is increasing in the sum. Equal coordinate magnitudes and norm \(R\) attain the bound. ∎

**Application to the paper.**

Take \(R=2C\) and \(p=1/4\). Then

\[
c=\frac{\epsilon}{\sqrt d},\qquad
0<c<\frac12,\qquad
e^{-\alpha A}=1-2c,
\qquad
\kappa=\frac{1-2c}{4c}.
\]

Also,

\[
A\ge \frac{1}{\alpha}(2c)=4C.
\]

Condition (1) becomes

\[
(1-2c)e^c\le(1+2c)(1-c).
\]

For \(0<c<1\), \(e^c\le1/(1-c)\). It therefore suffices to prove

\[
1-2c\le(1+2c)(1-c)^2.
\]

The difference of the right and left sides is

\[
2c-3c^2+2c^3=c(2-3c+2c^2)>0.
\]

This proves the condition for every admissible \(\epsilon\) in the printed \(p=1/4\) family.

In particular, the random optimization in the note can be replaced by a theorem.

With \(m\) informative coordinates, and \(d\) dimensions used to calibrate the noise, the exact formula is

\[
\boxed{
1-\left[
1-\frac{1-2c}{4c}
       \left(e^{c/\sqrt m}-1\right)
\right]^m.
}
\]

It includes fixed dummy coordinates by taking \(m<d\).

The concavity condition has real content outside this family. For example, at \(d=3,p=0.9,\epsilon=1,C=1\), I obtained

\[
\begin{aligned}
\text{diagonal}&=0.803768201546,\\
s=(0.71,0.71,\sqrt{4-2(0.71)^2})
&\quad\Longrightarrow\quad 0.807480998109.
\end{aligned}
\]

This numerical witness supports the note's warning about unrestricted diagonal optimality.

### 1.8. A short elementary counterexample

The counterexample needs just one coordinate.

**Statement.** Let \(C>0\), \(\delta=4^{-d}\), \(d\ge2\), and \(0<\epsilon<\sqrt d/2\). Use the printed parameters. If

\[
\frac{1-2\epsilon/\sqrt d}{4}>4^{-d},
\tag{2}
\]

the printed privacy inequality fails.

**Proof.**

Take the embeddings \(Ce_1\) and \(-Ce_1\).

Let \(E=\{z:z_1>A-C\}\).

Under the second input, \(z_1\le A-C\) almost surely. Hence \(Q(E)=0\).

Under the first input,

\[
P(E)=\int_{A-2C}^A \frac{e^{-\alpha |u|}}{8C}\,du.
\]

Since \(A\ge4C\), the integration interval lies in the positive half of the support. Its density is at least \(e^{-\alpha A}/(8C)\). Consequently,

\[
P(E)\ge \frac{e^{-\alpha A}}4
=\frac{1-2\epsilon/\sqrt d}{4}.
\]

Condition (2) proves the violation. ∎

All eight experimental settings satisfy (2).

For a small concrete instance, use

\[
d=4,\quad C=1,\quad \epsilon=\frac12,\quad
\delta=\frac1{256}.
\]

Then

\[
\alpha=\frac18,\quad A=8\log2,\quad B=8.
\]

The event has probability at least \(1/8\) under one input and zero under the other.

The margin is a factor of 32.

This example avoids numerical integration and high-dimensional optimization.

### 1.9. Dimension one

**Statement.** For \(d=1\), the printed mechanism satisfies the advertised approximate privacy inequality whenever its finite parameters are defined.

**Proof.**

The displacement satisfies \(|s|\le2C\). The common-support likelihood ratio is at most \(e^\epsilon\).

The exceptional interval has length at most \(2C\). Its density is at most \(1/B\). Therefore its mass is at most

\[
\frac{2C}{B}=\delta.
\]

Section 1.6 finishes both directions. ∎

The condition in Section 1.8 is sufficient. The printed guarantee can also become valid arbitrarily close to the upper endpoint of the admissible \(\epsilon\) interval.

Indeed, for fixed \(d\) and \(p=1/4\), the exact maximum in Section 1.7 converges to zero as \(c\uparrow1/2\).

### 1.10. The note's released-word example

Set \(C=1\), \(h=1/1000\), and use the three public embeddings

\[
-e_1,\qquad (1-h)e_1,\qquad e_1.
\]

All clipping operations leave them unchanged.

The Voronoi boundaries are

\[
-\frac h2,\qquad 1-\frac h2.
\]

The event that the released word is \(e_1\) has probabilities

\[
P=\Pr(\eta_1>-h/2),\qquad
Q=\Pr(\eta_1>2-h/2)
\]

for input \(e_1\) and input \(-e_1\), respectively.

I obtained the following values.

| \(\epsilon\) | \(P-e^\epsilon Q\) |
|---:|---:|
| 0.05 | 0.236800230795 |
| 0.1 | 0.222905039187 |
| 0.2 | 0.192880171990 |
| 0.5 | 0.081889594848 |

There is also a short proof covering all four budgets.

For these parameters \(B=8\), \(A\ge4\), and \(\alpha<0.015\).

By symmetry \(P\ge1/2\). On \([0,1.9995]\),

\[
f(u)\ge\frac{1-0.03}{8}.
\]

Thus

\[
Q\le\frac12-\frac{1.9995(0.97)}8<0.258.
\]

Since \(e^{1/2}<5/3\),

\[
P-e^\epsilon Q>\frac12-\frac53(0.258)=0.07.
\]

This exceeds \(4^{-300}\).

For completeness, I also checked the entire three-word channel.

For the rightmost output, the largest probability is at most \(1/2+h/16\). The smallest is at least \(1/4\). Their ratio is less than \(2.001\).

For the leftmost output, every probability lies between \(1/2-(1+h/2)/8\) and \(1/2+(1+h/2)/8\). Their ratio is less than \(1.7\).

The middle interval lies inside every translated support. Its probability ratio is at most \(e^{2\alpha}\le e^\epsilon\).

Consequently this specific vocabulary satisfies pure \(\epsilon\)-DP for every \(\epsilon\ge1\) in the paper's finite parameter family.

### 1.11. A three-word counterexample for every experimental budget

The large-budget question in the note can be closed using Equation (2) of the paper.

**Statement.** Let \(C>0\), \(A>2C\), and let the noise have the independent truncated Laplace law. Use the public vocabulary

\[
\phi(w_- )=-Ce_1,\qquad
\phi(w_+)=Ce_1,\qquad
\phi(v)=(2A-3C)e_1.
\]

Compare inputs \(w_+\) and \(w_-\). Assume \(A>2C\), so the third site is strictly to the right of \(Ce_1\).

The released-word event \(v\) has probabilities

\[
P(v)=T_A(2C),\qquad Q(v)=0.
\]

**Proof.**

The boundary between \(Ce_1\) and \((2A-3C)e_1\) is

\[
\frac{C+2A-3C}{2}=A-C.
\]

Because all sites are collinear, the other coordinates cancel in every distance comparison.

The released word is \(v\) exactly when the first noisy coordinate exceeds \(A-C\), up to a null boundary.

For input \(w_-\), that coordinate is at most \(A-C\). Thus \(Q(v)=0\).

For input \(w_+\), the condition is \(\eta_1>A-2C\). Its probability is \(T_A(2C)\). ∎

The third public embedding is permitted by Equation (1). Clipping takes place when a word is the input. The projection in Equation (2) uses \(\phi(v)\) directly.

The counterexample therefore realizes the entire one-coordinate support loss in the released word.

At \(\epsilon=20\) it gives probability \(0.009606712696\) against zero. The printed \(\delta\) is approximately \(3.15\,10^{-1024}\).

The vocabulary can contain \(10^4\) words by adding distinct sites strictly between \(-Ce_1\) and \(Ce_1\). The rightmost Voronoi boundary is unchanged.

### 1.12. A released-word counterexample with every embedding inside the clipping ball

This construction removes dependence on the distinction between original and clipped projection sites.

**Statement.** Set \(C=1\). Suppose at least 295 informative dimensions are available. Let the printed parameters satisfy

\[
4\le A<15,\qquad
0<\alpha<\frac14,\qquad
B=8,\qquad
e^{-\alpha A}>\frac1{35},
\qquad 0<\epsilon\le20,\qquad d\ge300.
\]

Use the 590 embedding vectors

\[
e_1,\quad -e_1,\quad
\frac{15}{17}e_1\pm\frac8{17}e_j,
\quad j=2,\ldots,295.
\]

Compare the two inputs \(e_1,-e_1\). Let \(E\) be the event that the released word is \(e_1\).

Then

\[
P(E)-e^\epsilon Q(E)>4^{-d}.
\]

Every embedding has Euclidean norm one.

**Proof.**

For unit-norm sites, nearest-neighbour selection maximizes the scalar product with the noisy vector.

Writing its coordinates as \(z_i\), the word \(e_1\) wins exactly when

\[
z_1\ge0,\qquad |z_j|\le z_1/4
\quad(2\le j\le295),
\]

up to null boundaries.

The second condition follows from

\[
z_1\ge\frac{15}{17}z_1\pm\frac8{17}z_j.
\]

Define

\[
G(u)=\Pr(|\eta_1|\le u/4)
=\frac{1-e^{-\alpha u/4}}{1-e^{-\alpha A}}
\]

for \(0\le u\le A+1\).

Condition on \(\eta_1=t\). The conditional probabilities of \(E\) under the positive and negative inputs are respectively

\[
G(t+1)^{294}\mathbf1_{t\ge-1},
\qquad
G(t-1)^{294}\mathbf1_{t\ge1}.
\]

For \(0<u\le A+1\),

\[
\frac{d}{du}\log G(u)
=\frac{\alpha}{4(e^{\alpha u/4}-1)}.
\]

Put \(v=\alpha u/4\). The hypotheses imply \(v<1\).

The function \(v/(e^v-1)\) decreases on the positive half-line. On \((0,1]\) it is at least \(1/(e-1)>4/7\).

It follows that

\[
\frac{d}{du}\log G(u)
=\frac1u\frac{v}{e^v-1}
>\frac1{28}.
\]

For \(1<t\le A\), integration from \(t-1\) to \(t+1\) gives

\[
294\log\frac{G(t+1)}{G(t-1)}>21.
\]

Integrating the conditional probabilities against the same density of \(t\) proves

\[
P(E)\ge e^{21}Q(E).
\]

A lower bound on \(P(E)\) is also needed.

When \(t>A-1\), we have \(t+1>A\). Concavity of \(1-e^{-x}\) gives \(G(A)\ge1/4\). Moreover,

\[
\Pr(\eta_1>A-1)\ge\frac{e^{-\alpha A}}8>\frac1{280}.
\]

Therefore

\[
P(E)>\frac{4^{-294}}{280}.
\]

Since \(\epsilon\le20\),

\[
\begin{aligned}
P(E)-e^\epsilon Q(E)
&\ge(1-e^{-1})P(E)\\
&>\frac{4^{-294}}{560}\\
&>4^{-300}\\
&\ge4^{-d}.
\end{aligned}
\]

This proves the claim. ∎

All eight experimental parameter settings satisfy the hypotheses.

For example, let \(c=\epsilon/\sqrt d\). The largest value in the experiments is \(20/\sqrt{1700}<17/35\). Thus

\[
1-2c>1/35,\quad \alpha=c/2<1/4.
\]

The function \(-2\log(1-2c)/c\) is increasing. At \(c=17/35\) its value is \((70/17)\log35<15\). This bounds \(A\).

I independently integrated the conditional probabilities.

| \(\epsilon\) | \(P(E)\) | \(Q(E)\) | \(\log(P(E)/Q(E))\) |
|---:|---:|---:|---:|
| 0.05 | \(9.797\,10^{-152}\) | \(6.152\,10^{-217}\) | 150.1333 |
| 0.1 | \(1.484\,10^{-151}\) | \(1.632\,10^{-216}\) | 149.5724 |
| 0.2 | \(3.428\,10^{-151}\) | \(1.160\,10^{-215}\) | 148.4487 |
| 0.5 | \(4.508\,10^{-150}\) | \(4.516\,10^{-213}\) | 145.0610 |
| 1 | \(4.137\,10^{-148}\) | \(1.245\,10^{-208}\) | 139.3562 |
| 5 | \(1.897\,10^{-125}\) | \(2.240\,10^{-164}\) | 89.6346 |
| 10 | \(1.605\,10^{-88}\) | \(1.210\,10^{-107}\) | 44.0317 |
| 20 | \(1.043\,10^{-63}\) | \(7.646\,10^{-75}\) | 25.6388 |

The proof uses the elementary bounds above. Its validity does not depend on the numerical quadrature.

Additional distinct unit sites can be included without changing the winning cone. Take sites

\[
\cos(\theta)e_1+\sin(\theta)e_2
\]

with \(\tan(\theta/2)>1/4\) and \(0<\theta<\pi\). Their constraints follow from \(z_2\le z_1/4\). This gives a vocabulary of exactly \(10^4\) words.

### 1.13. Exact worst-case loss after word projection

A stronger equality holds for the projection rule actually displayed in the paper.

**Statement.** Fix two distinct centers \(x,x'\) of norm at most \(C\), with \(A>2C\). Allow arbitrary additional public projection sites. Then the maximum privacy loss at level \(\epsilon\) of the projected word, over finite public embedding tables containing these centers, equals the vector loss in Section 1.6.

**Proof.**

Post-processing gives the upper bound.

For the lower bound, let

\[
K=x'+[-A,A]^d.
\]

Both centers lie strictly inside \(K\).

Start with the two projection sites \(x,x'\). For each of the \(2d\) bounding hyperplanes of \(K\), add the reflection of each original site across that hyperplane.

For a point \(z\) in the interior of \(K\), every reflected site is farther from \(z\) than its corresponding original site. Hence an original site wins.

For a point outside \(K\), choose a violated bounding hyperplane. Reflection across this hyperplane makes each original site strictly closer to \(z\). In particular, the nearest original site is beaten by a reflected site.

Thus the output belongs to the set of reflected words exactly when \(z\notin K\), outside a null boundary.

The probability of this event under \(Q\) is zero. Its probability under \(P\) is the entire exceptional mass from Section 1.6.

Coincident projection sites can be identified. The construction uses at most \(4d+2\) sites. ∎

Together with Section 1.7, this proves that the worst-case projected-word losses over public embedding tables attain the vector values in Section 1.4.

For the dummy-dimension experiment, apply the construction in the 300 original coordinates.

This is a worst-case result over possible public vocabularies. It makes no assertion about the observed nearest-neighbour partitions of a trained embedding model.

### 1.14. Exact corrected calibration

Keep \(\alpha\) fixed. Let \(m\) be the number of informative dimensions and \(R=2C\).

Define

\[
t_*=1-(1-\delta)^{1/m},
\]

and

\[
\boxed{
A_*=\frac1\alpha\log\left(
1+\frac{e^{\alpha R/\sqrt m}-1}{2t_*}
\right).
}
\tag{3}
\]

Set

\[
B_*=\frac{2(1-e^{-\alpha A_*})}{\alpha}.
\]

**Statement.** Suppose \(A_*\ge R\) and condition (1) holds at \(A_*\). Then \(A_*\) is the smallest half-width giving \((\epsilon,\delta)\)-DP over the entire clipping ball, with the prescribed rate \(\alpha\), provided \(\alpha R\sqrt m\le\epsilon\).

**Proof.**

Equation (3) gives

\[
\frac{e^{\alpha R/\sqrt m}-1}
     {2(e^{\alpha A_*}-1)}=t_*.
\]

Consequently the diagonal displacement has exceptional mass

\[
1-(1-t_*)^m=\delta.
\]

Theorem 1.7 proves that every other admissible displacement has no greater exceptional mass. The likelihood-ratio condition holds because

\[
\alpha\|s\|_1\le\alpha R\sqrt m\le\epsilon.
\]

Thus the calibration is sufficient.

For necessity, put \(r=R/\sqrt m\). For \(A\ge r\),

\[
T_A(r)=\frac{e^{\alpha r}-1}{2(e^{\alpha A}-1)}
\]

is strictly decreasing in \(A\).

If \(r\le A<A_*\), the diagonal displacement has loss strictly greater than \(\delta\).

If \(A<r\), then \(T_A(r)>1/2\). Since \(A_*\ge R\ge r\), we have \(t_*\le1/2\). The same diagonal displacement again exceeds the target.

This proves minimality. ∎

When \(m=d\), Equation (3) reduces to the calibration in the note.

For the printed \(\delta=4^{-d}\), the original diagonal loss exceeds \(\delta\) at all eight settings. Therefore \(A_*\) exceeds the original half-width. Increasing \(A\) decreases \(\kappa\) and preserves condition (1). The required hypotheses follow from Section 1.7.

| \(d\) | \(\epsilon\) | Printed \(A/C\) | Minimum corrected \(A_*/C\), unrestricted dimension |
|---:|---:|---:|---:|
| 300 | 0.05 | 4.01159 | 285580.1992 |
| 300 | 0.1 | 4.02327 | 143030.2417 |
| 300 | 0.2 | 4.04691 | 71635.2063 |
| 300 | 0.5 | 4.12012 | 28717.5997 |
| 300 | 1 | 4.25041 | 14382.8400 |
| 300 | 5 | 5.96665 | 2887.7648 |
| 500 | 10 | 10.05495 | 3107.0908 |
| 1700 | 20 | 14.47754 | 9726.4428 |

For 300 informative coordinates at the last two settings, the corrected widths are \(3105.9617C\) and \(9722.9004C\).

The word projection equality in Section 1.13 also establishes necessity of this calibration for a guarantee uniform over arbitrary original public embedding tables.

### 1.15. Variance and other statements

Let \(h=\alpha A\). Direct integration yields

\[
\operatorname{Var}(\eta_i)
=\frac2{\alpha^2}
\left(1-\frac{h(h+2)}{2(e^h-1)}\right).
\]

This establishes a strict improvement over the ordinary Laplace variance for every finite \(A\).

For \(\delta\le e^{-d}\), the ordinary Laplace variance per coordinate satisfies

\[
\frac{8dC^2}{\epsilon^2}
<
\frac{8C^2\log(1.25/\delta)}{\epsilon^2}.
\]

Thus the noise-variance comparison of Theorem 4 survives, interpreting variance around the clipped center.

At \(\delta=4^{-300}\), the corrected noise variance agrees with ordinary Laplace to the displayed precision.

For \(d=300,\delta=10^{-5}\), I obtained these ratios of corrected variance to ordinary Laplace variance.

| \(\epsilon\) | Corrected \(A_*/C\) | Variance ratio |
|---:|---:|---:|
| 0.05 | 5420.9894 | 0.984626759 |
| 0.5 | 701.6537 | 0.997545609 |
| 1 | 374.8664 | 0.998614835 |
| 5 | 86.1699 | 0.999643847 |

The following statements survive the counterexample.

* The standard Laplace mechanism in Theorem 1, using the usual symmetric Laplace density.
* The Gaussian mechanism guarantee in Theorem 2 under its stated sufficient conditions.
* The common-support likelihood-ratio argument.
* The one-dimensional privacy statement.
* The comparison of noise variances under the stated restriction on \(\delta\).
* Post-processing of a mechanism with a valid privacy guarantee.

The printed ordinary Laplace density in Theorem 1 omits the absolute value in its exponent. The standard symmetric distribution is the mathematically meaningful interpretation.

I found no basis for disputing the measured utility or attack scores. The universal privacy label used to interpret those measurements fails. The variance calculation supports a substantial change in the noise distribution after repair. It cannot establish the downstream accuracy of the repaired system.

### 1.16. Prior art

I found three particularly relevant sources.

**Scalar truncated Laplace.** [Privacy and Utility Tradeoff in Approximate Differential Privacy](https://arxiv.org/html/1810.00877), originally submitted 1 October 2018, revised 5 February 2019.

I read its scalar distribution, Equation (4), Theorem 1 and proof. Its half-width is

\[
\frac{\Delta}{\epsilon}
\log\left(1+\frac{e^\epsilon-1}{2\delta}\right).
\]

The supplied note correctly identifies the missing subtraction in the later paper's description of this earlier formula.

The fixed-displacement product calculation follows easily from the scalar argument. Identify the exceptional interval in each coordinate. Multiply the probabilities of remaining inside the translated support. Take the complement.

**Earlier multidimensional application.** [Distributed Least-Squares Optimization Solvers with Differential Privacy](https://arxiv.org/html/2403.01435v1), March 2024.

I checked its adjacency definition, independent truncated noise construction, Equation (6), and the relevant proof passage. Its adjacency requires that exactly one parameter coordinate change. That restriction makes the scalar support calculation applicable. It does not give the arbitrary-displacement result of Section 1.7.

**Discrete antecedent.** [2106.07094v1](https://arxiv.org/html/2106.07094v1), 13 June 2021.

The EMNLP paper explicitly attributes the motivation of its proof to this work. Section 4 below checks the connection.

I found no earlier public statement of the counterexample against Theorem 3, the diagonal concavity criterion, the sharp high-dimensional calibration under that criterion, or the projected-word constructions above.

### 1.17. Public wording

The following wording is supported by the checked sources.

> In arXiv 2410.08027v1, the inequality in Theorem 3 fails for the stated independent-coordinate mechanism. The support-difference estimate in Appendix B omits points that exit only some coordinates. At \(d=300\), \(\epsilon=0.05\) and \(\delta=4^{-300}\), the exact worst-case vector loss is approximately \(0.986920\). Artificial public vocabularies also give counterexamples for the word returned by Algorithm 1. These are worst-case mathematical examples. They do not establish the privacy loss of a particular trained embedding table.

## 2. T2. Cape

### 2.1. Version-specific verdicts

I checked the [submission history](https://arxiv.org/abs/2505.05922), [v1](https://arxiv.org/html/2505.05922v1) and [v2](https://arxiv.org/html/2505.05922v2).

The relevant theorem, bucket construction, sampling probabilities and proof have the same mathematical content in both versions.

The [ICML proceedings entry](https://proceedings.mlr.press/v267/wu25g.html) identifies PMLR volume 267, pages 67184 to 67201, July 2025. Its HTML contains the abstract and citation information. The paper is linked as a PDF.

| Version and example | Verdict | Reason |
|---|---|---|
| v1, \(V=30522,N_b=50,\epsilon=1,2,3,4,5\) | CONFIRMED AS PRINTED FAILS | The skipped buckets change the normalization. |
| v2, same example | CONFIRMED AS PRINTED FAILS | Same sampling rule and proof. |
| v1 and v2, \(V=50257,N_b=50\), same budgets | CONFIRMED AS PRINTED FAILS | The example works at the GPT-2 vocabulary size. |
| v1 and v2, \(V=8,N_b=5,\epsilon=1/2\) | CONFIRMED AS PRINTED FAILS | A small strict counterexample. |
| v1 and v2, note's \(N_b=50\) example at \(\epsilon\ge6\) | NOT CONFIRMED | Its loss is within the printed bound there. |
| v1 and v2, \(N_b=200,\epsilon=6,7\) | CONFIRMED AS PRINTED FAILS | The ablation bucket count permits these additional violations. |
| v1 and v2, new default-weight example at \(N_b=50,\epsilon=6\) | DEPENDS ON A READING | It fails with sensitivity measured across inputs at the same output token. |
| v1 and v2, new example with equal numbers of nonempty buckets | DEPENDS ON A READING | It fails under the same-output sensitivity reading. |
| v1 and v2, literal linear weights suggested by Equation (2) | DEPENDS ON A READING | The note's principal example still violates the bound at \(\epsilon=1\). Equations (8) and (11) specify exponential weights. |
| ICML proceedings, all examples | NOT CONFIRMED | The proceedings theorem and proof were unavailable as HTML. |

### 2.2. Exact mechanism and hypotheses

I read Definitions 3.1 and 3.2, the threat model, Equations (1) to (11), both algorithms, Theorem 4.1, Section 4.2, the relevant experiments, Appendix A and Appendix C in both arXiv versions.

Let \(\mathcal V\) contain \(V\) tokens. Let \(x\) be the input token at one position.

The utility for output token \(y\) is

\[
u_x(y)=L_y^{\lambda_L}
       \exp(-\lambda_D D_x(y)),
\]

where \(D_x(y)\) is the min-max normalized embedding distance.

The logits \(L_y\) come from a client-side model given the context. The model can use preceding context or both preceding and following context.

The default parameters are

\[
\lambda_L=0.5,\qquad \lambda_D=1,\qquad N_b=50.
\]

The utility interval of the current input is divided into \(N_b\) equal-width intervals. Empty buckets are skipped.

For a nonempty bucket \(b\), define its mean utility

\[
\mu_x(b)=\frac1{|b|}\sum_{y\in b}u_x(y).
\]

Let \(b_x(y)\) be the bucket containing \(y\). Write

\[
n_x(y)=|b_x(y)|,\qquad m_x(y)=\mu_x(b_x(y)).
\]

With

\[
r=\frac{\epsilon}{2\Delta},
\]

Algorithm 2 samples a nonempty bucket with weight \(e^{r\mu_x(b)}\), then samples a token uniformly inside that bucket.

Thus the exact output probability is

\[
\boxed{
P_x(y)=
\frac{e^{r m_x(y)}}{n_x(y)Z_x},
\qquad
Z_x=\sum_{b\in\mathcal B_x}e^{r\mu_x(b)}.
}
\tag{4}
\]

Theorem 4.1 claims pure privacy with parameter

\[
\epsilon+\epsilon',
\qquad
\epsilon'=\log\max_{i,j}\frac{|b_i|}{|b_j|}.
\]

Appendix C compares an original token with any other token from the vocabulary. It permits any possible output token.

The server receives the perturbed prompt. The counterexample uses a single sensitive token with fixed context. It therefore concerns exactly one observable output token.

### 2.3. The sensitivity ambiguity

The paper gives the ordinary exponential mechanism sensitivity as the maximum change in utility for a fixed output.

Below Equation (11), it describes the sensitivity using bucket utilities and a maximization over candidate tokens. The definition of neighbouring buckets is incomplete.

I tested two mathematically natural interpretations.

**Reading A. Full range.**

A common public \(\Delta>0\) bounds the full utility range of each row.

\[
\max_y u_x(y)-\min_y u_x(y)\le\Delta.
\tag{5}
\]

A global bound on all differences between bucket utilities also suffices for the relevant comparisons.

**Reading B. Same output token.**

A common public \(\Delta>0\) bounds changes in the representative score of each particular output token.

\[
|m_x(y)-m_{x'}(y)|\le\Delta
\tag{6}
\]

for all neighbouring inputs and all \(y\).

The note's main example has the same sensitivity under both readings. The entire range is attained by moving from a token to its opposite endpoint.

The repair and the claims concerning large \(\epsilon\) require more care.

### 2.4. Modelling choices

| Choice | Verdict | Check |
|---|---|---|
| Replacing one sensitive token | MATCHES THE PAPER | Appendix C uses any other token. |
| Same context under both inputs | MATCHES THE PAPER | A length-one prompt suffices. |
| Server observes the replacement token | MATCHES THE PAPER | Section 3.4 and Algorithm 2. |
| Candidate set equals the whole vocabulary | MATCHES THE PAPER | Sections 3 and 4. |
| Original token included as a candidate | MATCHES THE PAPER | Equations (4) to (6) include every vocabulary item. |
| Euclidean distance | MATCHES THE PAPER | The default metric. |
| Min-max normalization computed for each input | MATCHES THE PAPER | Equations (4) to (6) and the surrounding description. |
| Positive constant clipped logits | MATCHES THE PAPER | No nonconstancy requirement appears in the theorem. |
| A clipping threshold admitting logits equal to one | MATCHES THE PAPER | The threshold is selected from calibration values. |
| \(\lambda_L=0.5,\lambda_D=1\) | MATCHES THE PAPER | Experimental defaults. |
| Equal-width utility intervals | MATCHES THE PAPER | Section 4.1.2. |
| Skipping empty buckets | MATCHES THE PAPER | Explicitly stated in the description. |
| Sampling one bucket by exponential weights | MATCHES THE PAPER | Algorithm 2 and Equation (11). |
| Sampling uniformly inside the chosen bucket | MATCHES THE PAPER | Explicit pseudocode. |
| Tracking token identities through sorting | MATCHES THE PAPER | Required by the described bucketing operation. |
| Exact convention at internal bucket boundaries | CANNOT TELL | The example places intermediate scores strictly inside their intervals. |
| \(V=30522\) and \(V=50257\) | MATCHES THE PAPER | Appendix A. |
| \(N_b=20,50,200\) | MATCHES THE PAPER | Section 5.3.2. |
| Maximum bucket size ratio across both inputs | MATCHES THE PAPER | This supports the size-ratio step used in Appendix C. |
| Equal number of nonempty buckets for all inputs | DIFFERS | The paper explicitly allows skipped buckets. |
| Artificial client model and embedding table | MATCHES THE PAPER | The theorem imposes no trained-model restriction. |
| Actual BERT or GPT-2 scores realizing the example | CANNOT TELL | I did not evaluate model weights. |

Equation (2) omits the exponential operation in its displayed proportionality. Equations (8) and (11), the surrounding explanation, and Appendix C all use exponential weights. The main verdict uses those equations.

### 2.5. Independent reconstruction of the main counterexample

Let

\[
q=e^{-1},\qquad W=1-q,\qquad N=N_b.
\]

Set all clipped logits to one.

For input \(t\), assign utility 1 to \(t\), and utility \(q\) to every other token.

For input \(t'\), assign utility 1 to \(t'\). Assign \(V-N+1\) tokens utility \(q\), including \(t\). Assign the remaining \(N-2\) tokens the utilities

\[
q+W\frac{j-1/100}{N},
\qquad j=2,\ldots,N-1.
\]

These scores occupy the intermediate buckets individually.

Input \(t\) has two nonempty buckets. Input \(t'\) has exactly \(N\).

The largest bucket size is \(V-1\). The smallest is one. The printed extra parameter is therefore \(\log(V-1)\).

The maximum difference in utility is \(W\), attained by the output token \(t\). Its bucket means also attain the same difference. Both readings permit \(\Delta=W\).

**Geometric realization.**

Take \(t'=(0,0)\), \(t=(1,0)\).

For any required intermediate utility \(u\), put \(a=-\log u\). Then \(0<a<1\).

The point

\[
\left(\frac{a^2}{2},\sqrt{a^2-\frac{a^4}{4}}\right)
\]

has distance \(a\) from \(t'\) and distance one from \(t\).

The remaining tokens can use points at distance one from both inputs. Repeated embeddings are permitted. Distinct realizations are available in three dimensions by rotating around the line through \(t,t'\).

The minimum and maximum distances for both input rows are zero and one. The required normalized distances follow exactly.

**Probability calculation.**

Write

\[
b=\frac\epsilon2,\qquad E=e^b,
\]

and

\[
S_N(b)=1+E+\sum_{j=2}^{N-1}
       e^{b(j-1/100)/N}.
\]

The probability of output \(t\) is

\[
P_t(t)=\frac{E}{1+E},
\qquad
P_{t'}(t)=\frac{1}{(V-N+1)S_N(b)}.
\]

Hence

\[
\boxed{
L=\log\frac{P_t(t)}{P_{t'}(t)}
=\log(V-N+1)+b+\log S_N(b)-\log(1+E).
}
\tag{7}
\]

The printed inequality fails exactly when

\[
(V-N+1)S_N(b)>(V-1)E(1+E).
\tag{8}
\]

### 2.6. Numerical values and exact certificates

For \(V=30522,N=50\), my independent calculation gives the following.

| \(\epsilon\) | Printed total | Witnessed loss | Excess |
|---:|---:|---:|---:|
| 1 | 11.326170250 | 14.027683131 | 2.701512881 |
| 2 | 12.326170250 | 14.474241578 | 2.148071327 |
| 3 | 13.326170250 | 14.891676402 | 1.565506152 |
| 4 | 14.326170250 | 15.290434125 | 0.964263875 |
| 5 | 15.326170250 | 15.679989340 | 0.353819090 |
| 6 | 16.326170250 | 16.067450435 | −0.258719815 |
| 7 | 17.326170250 | 16.457436716 | −0.868733535 |
| 8 | 18.326170250 | 16.852567297 | −1.473602953 |

The loss at \(\epsilon=1\) rounds to 14.03. A strict lower bound of 14.03 would exceed the value established by this example. A safe strict lower bound is 14.027.

The following additional cases were checked.

| \(V\) | \(N\) | Largest failing integer budget in the tested family | Witnessed loss there | Excess |
|---:|---:|---:|---:|---:|
| 30522 | 20 | 4 | 14.402964804 | 0.076794554 |
| 30522 | 50 | 5 | 15.679989340 | 0.353819090 |
| 30522 | 200 | 7 | 17.813358972 | 0.487188721 |
| 50257 | 50 | 5 | 16.179322671 | 0.354437449 |

For the small case \(V=8,N=5,\epsilon=1/2\), I obtained

\[
\epsilon+\log7=2.445910149055,\qquad
L=2.563146523749.
\]

I also checked every inequality in these grids using exact rational arithmetic.

For rational \(x\ge0\), let

\[
L_{60}(x)=\sum_{j=0}^{60}\frac{x^j}{j!}.
\]

For \(x<61\),

\[
L_{60}(x)\le e^x
\le L_{60}(x)+\frac{x^{60}}{60!}\frac{x}{61-x}.
\]

The upper bound follows by bounding successive tail ratios by \(x/61\).

I applied these lower and upper bounds separately to the two sides of (8). Every comparison was strict. The floating-point results agree with the rational certificates.

These are attained event losses. The table makes no claim of global optimality over embedding tables.

### 2.7. A complete elementary proof at the experimental default

**Statement.** In the construction of Section 2.5, take

\[
V=30522,\qquad N=50,\qquad\epsilon=1.
\]

Then the output token violates \((1+\log30521)\)-DP.

**Proof.**

Here \(E=e^{1/2}<2\). Every summand of \(S_{50}(1/2)\) is at least one. There are 50 summands.

Therefore

\[
(V-N+1)S_{50}(1/2)\ge30473\cdot50.
\]

On the other side of (8),

\[
(V-1)E(1+E)<30521\cdot6.
\]

The integer inequality

\[
30473\cdot50>30521\cdot6
\]

is immediate. Section 2.5 proves the claim. ∎

This proof requires no approximation of logarithms.

There is also a proof covering the entire interval \(0<\epsilon\le5\).

The function

\[
\frac{S_N(b)}{e^b(1+e^b)}
\]

is strictly decreasing for \(b\ge0\). Each exponent coefficient in \(S_N\) belongs to \([0,1]\). Each individual quotient

\[
\frac{e^{bu}}{e^b(1+e^b)}
=\frac{e^{-b(1-u)}}{1+e^b}
\]

is strictly decreasing. Their sum is strictly decreasing.

The rational certificate at \(\epsilon=5\) consequently establishes the entire interval.

The same observation proves that the note's specific \(N=50\) example gives no violation at any \(\epsilon\ge6\).

### 2.8. The failing step of Appendix C

In both versions, the proof represents the first probability in the ratio using a denominator of the form

\[
\sum_{j=1}^{V}e^{r m_x(y_j)}.
\]

This sum equals

\[
\sum_{b\in\mathcal B_x}|b|e^{r\mu_x(b)}.
\]

Algorithm 2 uses

\[
\sum_{b\in\mathcal B_x}e^{r\mu_x(b)}.
\]

The first displayed equality of the proof therefore fails for the stated algorithm.

The later argument also switches from representative scores \(u_b\) to individual utilities \(u\). These functions can differ.

Using the correct probabilities gives the identity

\[
\frac{P_x(y)}{P_{x'}(y)}
=
e^{r(m_x(y)-m_{x'}(y))}
\frac{Z_{x'}}{Z_x}
\frac{n_{x'}(y)}{n_x(y)}.
\tag{9}
\]

The normalization ratio is precisely the missing issue.

### 2.9. A complete repair with the same-output sensitivity

**Statement.** Let \(\mathcal V\) be a finite nonempty vocabulary. Each input \(x\) defines a partition \(\mathcal B_x\) into at most \(N\) nonempty buckets.

Suppose \(N\ge1,\epsilon\ge0,\Delta>0\). Let \(P_x\) be given by (4). Assume (6).

Let \(R\ge1\) satisfy

\[
n_{x'}(y)\le Rn_x(y)
\]

for every ordered neighbouring pair and output token.

Then the mechanism is

\[
\boxed{(\epsilon+\log R+\log N)\text{-DP}.}
\]

**Proof.**

Fix two neighbouring inputs.

For every bucket \(b'\in\mathcal B_{x'}\), choose a token \(y\in b'\).

By (6),

\[
\mu_{x'}(b')=m_{x'}(y)\le m_x(y)+\Delta.
\]

Thus

\[
e^{r\mu_{x'}(b')}
\le e^{\epsilon/2}e^{r m_x(y)}
\le e^{\epsilon/2}Z_x.
\]

Summing over the nonempty buckets of \(x'\) gives

\[
Z_{x'}\le|\mathcal B_{x'}|e^{\epsilon/2}Z_x
\le Ne^{\epsilon/2}Z_x.
\]

The numerator ratio for any individual output is at most \(e^{\epsilon/2}\). The size ratio is at most \(R\).

Equation (9) gives

\[
P_x(y)\le Ne^\epsilon R P_{x'}(y).
\]

Summation over any event proves the event inequality. Exchanging the inputs proves the reverse direction. ∎

This repair requires representative-score sensitivity. If a mechanism calibrates with the raw utility sensitivity, a separate argument must bound changes in bucket means.

One valid bound is available directly. If \(\Delta_u\) bounds raw utility changes and each row has utility range at most \(H\), equal-width bucketing gives

\[
|m_x(y)-u_x(y)|\le H/N.
\]

Consequently

\[
|m_x(y)-m_{x'}(y)|
\le\Delta_u+2H/N.
\]

Using this last quantity as the sampling sensitivity makes the preceding proof applicable.

The \(\log N\) repair is a sufficient upper bound. I have no sharpness claim for it.

### 2.10. A stronger repair under the full-range reading

Let \(M_x=|\mathcal B_x|\).

Assume the representative scores of every row lie in an interval of length at most \(\Delta\).

Then each bucket selection probability lies between

\[
\frac{e^{-\epsilon/2}}{M_x}
\quad\text{and}\quad
\frac{e^{\epsilon/2}}{M_x}.
\]

Indeed, its numerator is bounded by the largest and smallest row weights. Its denominator is a sum of \(M_x\) weights in the same interval.

After dividing by the bucket size, comparison of the two rows gives

\[
\boxed{
\frac{P_x(y)}{P_{x'}(y)}
\le e^\epsilon
\frac{M_{x'}}{M_x}
\frac{n_{x'}(y)}{n_x(y)}.
}
\tag{10}
\]

Thus the note's proposed count-ratio correction is valid under this hypothesis.

For a uniform two-sided guarantee, define

\[
M_{\min}=\min_x M_x,\qquad M_{\max}=\max_x M_x.
\]

A sufficient parameter is

\[
\epsilon+\log R+\log(M_{\max}/M_{\min}).
\]

Equal counts recover the printed bound under this reading.

When every utility row has positive range and \(N\ge2\), the first and last buckets are occupied. Hence \(M_{\min}\ge2\). In that case \(\log(N/2)\) is another valid uniform correction under the full-range hypothesis.

### 2.11. The large-budget question under the full-range reading

A stronger result holds for \(N=50\).

**Statement.** Suppose the buckets use equal-width intervals of each row's raw utility range. Suppose that range is at most \(\Delta\). Then for every \(\epsilon\ge6\), the mechanism satisfies the printed bound \(\epsilon+\log R\).

**Proof.**

Write \(b=\epsilon/2\), so \(b\ge3\).

Fix an output token in a nonempty bucket of a row. Subtract the minimum raw utility of that row from all utilities. This leaves all probabilities unchanged.

The maximum representative score in interval \(j\) is at most \(j\Delta/50\), for \(j=1,\ldots,50\).

The reciprocal of the bucket selection probability is therefore at most

\[
\sum_{j=1}^{50}e^{bj/50}
\le\frac{e^b}{1-e^{-b/50}}.
\]

For \(b\ge3\),

\[
e^b(1-e^{-b/50})
\ge e^3(1-e^{-3/50})>1.
\]

For the last inequality, use \(e^3>20\) and \(e^{3/50}>1+3/50\). This gives a lower bound of \(60/53>1\).

Thus every nonempty bucket has selection probability at least \(e^{-2b}=e^{-\epsilon}\).

For an arbitrary other row the bucket selection probability is at most one. Including the size ratio gives

\[
\frac{P_x(y)}{P_{x'}(y)}
\le e^\epsilon\frac{n_{x'}(y)}{n_x(y)}
\le e^\epsilon R.
\]

This proves the claim. ∎

The proof also covers an input row with a single bucket if the bucketing rule explicitly defines that case.

### 2.12. A default-weight counterexample at \(\epsilon=6\) under the same-output reading

The preceding large-budget result requires a range assumption.

I constructed a second example satisfying the default distance and logit weights. It violates the theorem under reading B.

Use

\[
V=30522,\quad N=50,\quad\epsilon=6,\quad
\lambda_L=\tfrac12,\quad\lambda_D=1.
\]

Let \(a,b,c_0,\ldots,c_7\) be token types. Use one copy of \(a\), 30513 copies of \(b\), and one copy of each \(c_j\).

Take

\[
a=e_1,\qquad b=-e_1,\qquad
c_j=h_j e_{j+2},
\qquad h_j=-\log(1-0.016j).
\]

In particular \(c_0=0\).

Set the square roots of the clipped logits to 0.596 for \(a,b\), and to one for the eight center tokens.

All candidate logits are positive. The same logits are used for every input.

**Row for input \(a\).**

The largest distance is two. The utilities are

\[
u_a(a)=0.596,\qquad u_a(b)=0.596/e,
\]

and

\[
u_a(c_j)=\exp(-\sqrt{1+h_j^2}/2).
\]

The eight center utilities occupy the top bucket. Token \(a\) occupies a singleton bucket. The copies of \(b\) occupy the bottom bucket.

**Row for input \(c_0\).**

The largest distance is one. Here

\[
u_{c_0}(a)=u_{c_0}(b)=0.596/e,\qquad
u_{c_0}(c_j)=1-0.016j.
\]

The eight center tokens occupy eight distinct buckets. The bottom bucket has 30514 tokens, including \(a\).

**A valid common sensitivity.**

Every \(h_j<0.12\).

For either endpoint input, each center utility lies between 0.60 and 0.607. For every center input, all center utilities lie between 0.78 and one.

The endpoint utilities lie in \([0.596/e,0.596]\).

For endpoint inputs the endpoint and center tokens occupy separate buckets. The largest center score exceeds 0.606, the smallest center score exceeds 0.604, and the top interval starts above 0.598. The endpoint score 0.596 lies below that interval.

For center inputs the two endpoint types are at the same normalized distance one. Their bucket is separated from all center utilities.

Thus the representative scores of a fixed center token vary within \([0.60,1]\). The representative scores of a fixed endpoint token vary within \([0.596/e,0.596]\).

Consequently \(\Delta=0.4\) suffices for (6).

The actual maximum representative-score change in my calculation is \(0.394212709372888\).

**Strict violation.**

For the output \(a\), denote the two bucket selection probabilities by \(p,q\), for the inputs \(a,c_0\).

Use sampling sensitivity \(\Delta=0.4\). The exponent coefficient is \(7.5\).

In the first row there are three buckets. Their scores are at most 0.607. Therefore

\[
p\ge \frac13 e^{7.5(0.596-0.607)}.
\]

In the second row, the eight singleton center scores have average \(0.944\). Jensen's inequality gives

\[
q\le\frac18e^{7.5(0.220-0.944)}.
\]

It follows that

\[
\frac pq\ge\frac83 e^{7.5(0.713)}
=\frac83 e^{5.3475}.
\]

This exceeds \(e^6\), since \(8/3>e^{0.6525}\).

The size ratio for the output \(a\) is 30514. This is also the largest bucket size ratio across the entire table. The other input rows have the same endpoint grouping or the reflected endpoint configuration.

Hence

\[
\frac{P_a(a)}{P_{c_0}(a)}>30514e^6.
\]

The inequality remains strict at the exact smaller sensitivity. The preceding bound applies with \(7.5\) replaced by \(3/\Delta\), which increases its exponent.

My independent calculations gave the following values.

| Sensitivity | Printed total | Witnessed loss |
|---:|---:|---:|
| 0.394212709373 | 16.325940874 | 17.201764817 |
| 0.4 | 16.325940874 | 17.120322510 |
| 0.780743853062, full range | 16.325940874 | 14.386418797 |

This example is at the default numerical hyperparameters of the paper. Its embeddings and logits are artificial.

The note's large-budget observation is correct for its own example. A universal assertion requires the range hypothesis in Section 2.11.

### 2.13. Equal counts under the same-output reading

I also checked whether equal counts alone repair the theorem under (6).

They do not.

Take \(V=30522,N=50,\epsilon=6\), with four types \(a,b,c,d\). Use one \(a\), 30519 copies of \(b\), one \(c\), and one \(d\).

Choose

\[
\lambda_L=\frac12,\qquad
\lambda_D=\log(100/99).
\]

Let the square roots of the logits be \(0.96,0.96,1,1\), respectively.

All distinct type distances are one except for

\[
\operatorname{dist}(c,d)
=\frac{-\log(0.9988)}{\log(100/99)}.
\]

This is a Euclidean distance table. Place \(a,b\) one unit apart. The points at distance one from both lie on a circle of radius \(\sqrt3/2\) in three dimensions. The required distance between \(c,d\) is a possible chord of that circle.

Each row has maximum distance one.

The utility rows are

| Input | \(a\) | \(b\) | \(c\) | \(d\) |
|---|---:|---:|---:|---:|
| \(a\) | 0.96 | 0.9504 | 0.99 | 0.99 |
| \(b\) | 0.9504 | 0.96 | 0.99 | 0.99 |
| \(c\) | 0.9504 | 0.9504 | 1 | 0.9988 |
| \(d\) | 0.9504 | 0.9504 | 0.9988 | 1 |

Every row has three nonempty buckets. All entries equal their respective bucket means.

The exact same-output sensitivity is 0.01. The largest size ratio is 30520.

Compare output \(a\) for inputs \(a,c\). Put \(r=300\).

The bucket selection probability ratio is

\[
\frac{p}{q}
=
e^{2.88}
\frac{e^{285.12}+e^{300}+e^{299.64}}
     {e^{288}+e^{285.12}+e^{297}}.
\]

Divide the numerator and denominator of the fraction by \(e^{297}\). This gives

\[
\frac{p}{q}
=
e^{5.88}
\frac{1+e^{-0.36}+e^{-14.88}}
     {1+e^{-9}+e^{-11.88}}.
\]

Using \(e^{-0.36}>0.64\), \(e^{-9}<1/1000\), and \(e^{0.12}<1/(1-0.12)\), the ratio exceeds \(e^6\).

The additional token-size ratio is exactly 30520.

My numerical calculation gives

\[
\log\frac{P_a(a)}{P_c(a)}
=16.7352678087
>16.3261374854.
\]

Under the full-range interpretation, the sensitivity is 0.0496. The same comparison then gives loss \(11.9682079733\).

This establishes the dependence of the equal-count repair on the definition of sensitivity.

### 2.14. Other statements and experiments

The following arguments survive.

* The ordinary exponential mechanism in Equation (8), with a valid sensitivity bound.
* The general mathematical observations about large sampling vocabularies.
* The description of a bucket sampler as exponential sampling followed by uniform selection.
* The empirical measurements of utility, attack success, entropy and inference time.
* The equal-count guarantee under the full-range hypothesis of Section 2.10.

The paper explicitly discusses the distinction between its input budget and its estimated total budget in Section 5.2. It estimates an additional cost around eight for its evaluated configurations.

The counterexample has an additional size term around 10.326 and further normalization loss.

The reported budget comparison can therefore exceed the formal guarantee supported by the proof.

The experiment tables include \(\epsilon=1,2,3,6,10,14,20\). The main example directly covers the first three. The additional construction in Section 2.12 covers six under reading B. The note's examples at four and five are within the stated experimental range, although those values are absent from the principal tabulated grid.

The paper uses \(N_b=20,50,100,150,200\) in its ablation study.

The examples establish failures at practical numerical parameters. They do not establish that the corresponding BERT or GPT-2 embedding tables have the same probability ratios.

There is a separate scope issue concerning contextual prompts. A one-token privacy theorem requires additional reasoning before it establishes privacy of an entire perturbed prompt when the changed token also affects the context used at other positions. The counterexample here uses one position, so it is independent of that additional issue.

### 2.15. Prior art

The closest directly relevant publication I found is [PrivRewrite](https://www.mdpi.com/2076-3417/15/22/11930), published in November 2025.

I inspected its discussion of Cape. It describes the bucketized approach and its motivation. The relevant passage contains no diagnosis of the changing normalization constant.

[DP3](https://aclanthology.org/2026.findings-acl.924/), ACL Findings 2026, describes a two-stage bucketed exponential mechanism in its abstract. I could not inspect its mathematical treatment in HTML. Its full theorem is **not read**.

I also inspected later citing material listed in Section 6. The available passages describe Cape or use it as a baseline. I found no earlier public counterexample to Theorem 4.1.

The \(\log N_b\) repair follows easily from the sampling probabilities already supplied in Cape. The proof is in Section 2.9.

### 2.16. Public wording

> In arXiv 2505.05922v1 and v2, the inequality in Theorem 4.1 fails for the bucket sampler specified by Algorithms 1 and 2 and Equation (11). Appendix C uses a token-indexed normalization where the sampling algorithm normalizes over nonempty buckets. At \(V=30522\), \(N_b=50\), and \(\epsilon=1\), a realizable artificial embedding table gives a log probability ratio of approximately \(14.02768\), exceeding the stated bound of \(11.32617\). The construction uses the default utility weights. It does not measure the privacy loss of a trained BERT model.

## 3. T3. Restricted candidate sets with a uniform fallback

### 3.1. Correctness verdict

**FULLY PROVED.**

The formula is exact over the class of mechanisms described in the note. It is attained on finite vocabularies.

For a particular fixed mechanism, the formula can be a strict upper bound.

### 3.2. Complete statement and proof

Let \(\mathcal V\) be a finite vocabulary of size \(V\). Let \(1\le k<V\), \(a\ge0\), and \(0<\beta\le1\).

Each input \(x\) determines a set \(C_x\subseteq\mathcal V\) of size \(k\), and scores \(s_x(y)\in[0,a]\) for \(y\in C_x\).

Define

\[
P_x(y)=\frac{\beta}{V}
+(1-\beta)\mathbf1_{\{y\in C_x\}}
\frac{e^{s_x(y)}}{\sum_{z\in C_x}e^{s_x(z)}}.
\]

Allow arbitrary candidate sets and arbitrary admissible scores for the two neighbouring inputs.

Put

\[
p=\frac{e^a}{e^a+k-1}.
\]

Then the smallest uniform pure privacy parameter is

\[
\boxed{
\epsilon_*=\log\left(1+\frac{(1-\beta)Vp}{\beta}\right).
}
\]

**Proof.**

For any input and output,

\[
P_x(y)\ge\frac{\beta}{V}.
\]

For \(y\in C_x\), the restricted softmax probability satisfies

\[
\begin{aligned}
\frac{e^{s_x(y)}}{\sum_{z\in C_x}e^{s_x(z)}}
&=\frac1{1+\sum_{z\ne y}e^{s_x(z)-s_x(y)}}\\
&\le\frac1{1+(k-1)e^{-a}}\\
&=p.
\end{aligned}
\]

Consequently,

\[
P_x(y)\le\frac{\beta}{V}+(1-\beta)p.
\]

Combining the two inequalities gives

\[
\frac{P_x(y)}{P_{x'}(y)}
\le1+\frac{(1-\beta)Vp}{\beta}.
\]

Summation over events proves the upper bound.

For attainment, fix a token \(y\). Choose a set \(C_x\) containing \(y\), and a set \(C_{x'}\) excluding \(y\). Both exist because \(k<V\).

Set \(s_x(y)=a\). Give all other tokens in \(C_x\) score zero.

Then

\[
P_x(y)=\frac\beta V+(1-\beta)p,
\qquad
P_{x'}(y)=\frac\beta V.
\]

The resulting ratio is exactly the claimed value. ∎

Disjoint candidate sets are unnecessary. A single missing output is sufficient.

The case \(k>V/2\) therefore has the same formula.

### 3.3. Exact calibration

For target privacy parameter \(\epsilon\ge0\), the preceding inequality is equivalent to

\[
(1-\beta)Vp\le\beta(e^\epsilon-1).
\]

Solving for \(\beta\) gives the attained minimum

\[
\boxed{
\beta_{\min}=\frac{Vp}{Vp+e^\epsilon-1}.
}
\]

At \(\epsilon=0\), this is one.

For \(\beta=0\), any neighbouring pair with different candidate sets has an output with positive probability under one input and zero probability under the other. No finite pure privacy parameter exists for that pair.

The distinction between unrestricted adjacent candidate sets and common candidate sets is essential. If every adjacent pair shares its candidate set, then the zero-probability argument no longer applies.

### 3.4. Independent numerical verification

I enumerated all candidate sets and all endpoint score vectors at the five small parameter settings used by the note.

| \(V\) | \(k\) | \(a\) | \(\beta\) | Exact worst loss, rounded |
|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 0.3 | 2.057095390938 |
| 5 | 2 | 0.5 | 0.1 | 3.367663690045 |
| 6 | 3 | 2 | 0.5 | 1.744303758549 |
| 5 | 3 | 1 | 0.2 | 2.527514065121 |
| 3 | 2 | 1 | 0.3 | 1.811138812575 |

Every enumeration agrees with the formula.

For \(V=30522,k=20,\epsilon=1\),

\[
\begin{aligned}
a=0&:\quad\beta_{\min}=0.998875336256349,\\
a=1&:\quad\beta_{\min}=0.999550409533749.
\end{aligned}
\]

### 3.5. Prior art

The closest mathematical sources are stronger than the subset-selection analogy in the note.

[Exactly Minimax-Optimal Locally Differentially Private Sampling](https://arxiv.org/html/2410.22699v1), 30 October 2024, discusses a linear private sampler in Section III, including the achievability discussion and Remark III.5.

Its mechanism mixes a sample from an input distribution \(P\) with a sample from a common reference distribution \(\mu\).

[Locally Optimal Private Sampling: Beyond the Global Minimax](https://arxiv.org/html/2510.09485v1), 10 October 2025, studies the same mixture structure. Proposition C.2 gives a mixing coefficient whose pure privacy specialization is

\[
\lambda=\frac{e^\epsilon-1}
{(1-c_1)e^\epsilon+c_2-1}.
\]

Here \(c_1,c_2\) bound the density relative to a reference distribution.

For the candidate-set problem, choose the uniform reference law and put

\[
c_1=0,\qquad c_2=Vp.
\]

The resulting coefficient is

\[
\lambda=\frac{e^\epsilon-1}{e^\epsilon+Vp-1}.
\]

Since \(\lambda=1-\beta\), this gives the same calibration as Section 3.3.

The cited proposition also has assumptions for its minimax result, including a decomposability condition. The candidate-set calculation only needs the elementary privacy argument for the mixture. Its own attainment proof uses inclusion and exclusion of one word.

My prior-art verdict is **FOLLOWS EASILY**. I did not find the exact candidate-set specialization stated separately with the softmax expression for \(p\).

I also checked [CusText](https://arxiv.org/html/2207.01193). Its adjacency definition restricts comparisons to tokens sharing an output set. T3 concerns a stronger adjacency allowing different sets. It does not refute the stated restricted-adjacency guarantee of CusText.

## 4. T4. Historical observation about QTDL

### 4.1. Version history

I checked the [submission history](https://arxiv.org/abs/2106.07094) and obtained all three arXiv HTML versions in memory.

| Version | Date | Observation |
|---|---|---|
| [v1](https://arxiv.org/html/2106.07094v1) | 13 June 2021 | Section 4 introduces QTDL. Theorem 1 claims \((\epsilon,2^{-d})\)-DP. Appendix B contains the disputed support-cardinality inequality. |
| [v2](https://arxiv.org/html/2106.07094v2) | 24 October 2021 | The privacy analysis uses Gaussian noise. The QTDL theorem and its proof are absent. |
| [v3](https://arxiv.org/html/2106.07094v3) | 16 April 2022 | The privacy mechanism and analysis concern Gaussian noise. The QTDL theorem and its proof are absent. |

The note's historical observation is correct.

### 4.2. The exact connection

The v1 mechanism quantizes a unit vector coordinatewise onto the grid with spacing \(1/s\). It adds independent truncated discrete Laplace noise.

The integer-valued noise has probability proportional to

\[
e^{-\alpha|j|},\qquad -m\le j\le m.
\]

The theorem uses grid-scaled sensitivities \(\Delta_\infty,\Delta_1\), with

\[
\epsilon<e^{-1}\frac{\Delta_1}{\Delta_\infty},
\qquad
\alpha=\frac{\epsilon}{\Delta_1},
\]

and

\[
m=\left\lceil
-\frac1\alpha
\log\big(1-(e^\alpha-1)\Delta_\infty\big)
\right\rceil.
\]

Appendix B bounds the cardinality of one translated support outside the other by \(\Delta_\infty^d\).

For an integer displacement \((h,0,\ldots,0)\) with \(0<h\le2m+1\), the actual cardinality is

\[
h(2m+1)^{d-1}.
\]

This is the same mathematical failure as T1.

The v1 text explicitly uses \(2s\) and \(2ds\) as worst-case sensitivity bounds in its experimental discussion.

With the note's parameters,

\[
d=1000,\quad s=4,\quad\epsilon=10,\quad
\Delta_\infty=8,\quad\Delta_1=8000,
\]

I independently obtained

\[
\alpha=0.00125,\qquad m=9,\qquad
\Pr(\text{exceptional first-coordinate levels})
=0.420650401063108.
\]

The inputs \(e_1,-e_1\) are exactly representable grid vectors. Their quantization is deterministic.

There is a distinction between using a sensitivity upper bound and insisting on equality with the theorem's displayed suprema.

For an exact-sensitivity version of the same calculation, consider a single-record dataset with four possible values. Map them to

\[
e_1,\quad -e_1,\quad v,\quad -v,
\]

where \(v\) has exactly sixteen coordinates equal to \(1/4\), with the remaining coordinates zero.

All four vectors are unit vectors. Every one is exactly representable with \(s=4\).

Their exact scaled sensitivities are

\[
\Delta_\infty=8,\qquad \Delta_1=32.
\]

Take \(\epsilon=0.04\). The theorem's strict budget condition holds. The rate and support radius remain \(\alpha=0.00125,m=9\).

The pair \(e_1,-e_1\) therefore has the same exceptional probability \(0.420650401063108\).

I found no explanation from the version history establishing why the authors changed the mechanism. The historical observation is limited to the text of the three versions.

## 5. Earlier critiques and searches for collisions

### 5.1. Published critiques listed in the note

| Source checked | Subject of the criticism | Relation to T1 and T2 |
|---|---|---|
| [2109.03175](https://arxiv.org/abs/2109.03175), September 2021 | ADePT and sensitivity calibration | Different mechanism. |
| [2202.12138](https://arxiv.org/abs/2202.12138), February 2022 | Reparametrization in private representation learning | Different mechanism. |
| [2205.02130](https://arxiv.org/abs/2205.02130), May 2022 | Limitations of word-level differential privacy and text anonymization | Broader limitations. |
| [CluSanT](https://aclanthology.org/2025.naacl-long.187/), NAACL 2025 | Clustering and private token sanitization | Related to T3. The abstract alone does not establish its full discussion of CusText adjacency. |
| [2411.13784](https://arxiv.org/abs/2411.13784), November 2024 | Nearest-neighbour behaviour of multidimensional Laplace noise under metric privacy | A utility phenomenon for a different noise distribution. |

I found no evidence that these publications already report either of the two counterexamples reviewed here.

The first three also predate both target papers.

### 5.2. T1 searches

I searched by the mechanism names **TrLap**, **TrLaplace**, **TrLaplacian**, **high dimensional truncated Laplacian mechanism**, the paper title and its arXiv identifier.

The queries included combinations with differential privacy, proof, sensitivity, support, incorrect, violation, counterexample, flaw, correction and erratum.

I checked the following sources.

* The arXiv submission history and the ACL Anthology entry.
* OpenAlex citation metadata. It returned five citing works for the target.
* Semantic Scholar citation metadata. It returned four records, including available citation contexts.
* The relevant HTML passages of [PrivBench](https://arxiv.org/html/2608.29624v1), together with its [EMNLP 2026 demonstration abstract](https://aclanthology.org/2026.emnlp-demos.39/).
* The metadata description of the December 2026 systematic review [Text embedding inversion attacks and privacy-preserving defenses in language models](https://zenodo.org/records/25403366).
* Relevant publicly indexed review material, including the [Deep Paper discussion](https://deep-paper.org/en/paper/2410.08027/) and the [Moonlight review](https://www.themoonlight.io/en/review/private-language-models-via-truncated-laplacian-mechanism).
* GitHub issue searches by title, identifier and mechanism name.
* The Zenodo searches described in Section 5.4.

I also inspected relevant passages of [2512.06253v1](https://arxiv.org/html/2512.06253v1), December 2025. It develops a different product-noise analysis based on concentration.

No checked source reported the exceptional-volume counterexample or its sharp correction.

### 5.3. T2 searches

I searched for **Cape**, **CAPE**, **bucketized exponential mechanism**, the full paper title and its arXiv identifier.

The queries included nonempty buckets, skipped buckets, normalization, privacy guarantee, proof, privacy budget, violation, counterexample, critique, correction and erratum.

OpenAlex reported a citation count of 14. Its citing-work query returned 13 records. I examined their titles and available metadata.

I inspected relevant passages or keyword occurrences in the following citing material.

* [PrivRewrite](https://www.mdpi.com/2076-3417/15/22/11930), November 2025.
* [OSNIP](https://arxiv.org/html/2601.22752v1), January 2026.
* [A Survey on Split Learning for LLM Fine-Tuning](https://arxiv.org/html/2604.24468v1), April 2026.
* [PromptPET](https://arxiv.org/html/2607.02932v1), July 2026.
* [Differentially Private Semantic Plans for Aggregate Insight Generation](https://arxiv.org/html/2609.16283v1), September 2026.
* [Privacy in Context Is Being Overlooked in the Age of General-Purpose LLMs](https://arxiv.org/html/2610.29925v1), October 2026.
* [SABER](https://arxiv.org/html/2612.03659v1), December 2026.

Some occurrences were confined to bibliographies. These checks do not constitute a full review of every citing paper.

GitHub issue searches by title and identifier produced no relevant mathematical criticism. The publicly indexed Cape review material that I could inspect described the mechanism and empirical trade-off.

Semantic Scholar returned HTTP 429 for the Cape citation query. I did not obtain that citation list independently.

I found no checked source reporting the missing normalization factor.

### 5.4. Zenodo, including the last 60 days

I searched Zenodo directly through its public metadata service. I used the period 25 October through 24 December 2026, inclusive of the specified review date.

The searches covered the titles and identifiers of both target papers, their mechanism names, truncated Laplace, truncated Laplacian, bucketized exponential sampling, prompt perturbation, text privatization, word-level privacy, formal counterexamples and privacy-loss corrections.

A broader combination of differential privacy terms and relevant technical keywords produced 78 records. I examined the available titles and searched the returned metadata descriptions for direct matches. Several large metadata responses exceeded the command-output limit. I performed additional individual-record queries for those results.

No relevant correction was found.

The recent systematic review of embedding inversion is related to the application area. Its metadata describes a review of empirical privacy protection. I did not read its downloadable manuscript.

### 5.5. Meaning of the prior-art verdicts

**NOT FOUND** means that the checked literature and public records did not establish the particular result.

OpenReview discussions remain an important unresolved source of collision risk. An unpublished referee may have identified either issue.

The strongest originality claims supported by my search concern the specific printed counterexamples, the exact diagonal optimization of T1, the released-word constructions, and the sensitivity distinctions in T2.

The scalar truncated Laplace argument, uniform reference mixture, and elementary bounds on finite probability ratios have substantial prior art.

## 6. Ranking for Lean formalization

| Rank | Target | Importance for private language model training or inference | Collision risk | Estimated proof length |
|---:|---|---|---|---|
| 1 | T1. One-coordinate vector and three-word released-output counterexample | High for word-level preprocessing and inference | Low to medium | Short |
| 2 | T1. Exact product loss, diagonal optimality and minimum corrected width | High for repeated vector perturbation and calibration | Low to medium | Medium to long |
| 3 | T2. Default-parameter counterexample and general repair | Medium to high for private prompt inference | Low to medium | Short to medium |
| 4 | T1. Unit-vector released-word counterexample | High for robustness to competing interpretations | Low | Medium to long |
| 5 | T2. Distinction between the two sensitivities, including the equal-count example | Medium | Low | Medium |
| 6 | T3. Exact uniform-fallback formula | Medium for vocabulary restriction | High | Very short |
| 7 | T4. Superseded discrete theorem | Low as an independent result | Low | Short |

These mechanisms protect individual words under the specified adjacency. A patient, clinician or hospital can contribute many words. The mathematical statements above do not directly imply privacy for those larger units.

The library already studies patient-level and hospital-level accounting, token-dependent noise, softmax selection, truncated decoding and adaptive transcripts. The most useful connection here is an exact characterization of the privacy cost of one preprocessing operation before any higher-level accounting.

For instance, independent replacements of \(k\) words under the T1 vector mechanism can already have an exceptional event of probability

\[
1-(1-\lambda)^k
\]

when each changed word realizes exceptional mass \(\lambda\). This follows by taking the union of the zero-probability events across the independent releases.

### 6.1. Rank 1. Concrete T1 statement for Lean

The following choice avoids an exponential evaluation at an irrational parameter.

**Theorem.** Let

\[
d=4,\quad C=1,\quad\epsilon=1/2,\quad\delta=1/256,
\]

\[
\alpha=1/8,\quad A=8\log2,\quad B=8.
\]

Let \(\eta\in\mathbb R^4\) have independent coordinates with density

\[
f(z)=\frac18e^{-|z|/8}\mathbf1_{\{|z|\le A\}}.
\]

Let \(X_+=e_1+\eta\) and \(X_-=-e_1+\eta\).

Let the vocabulary consist of \(-e_1,e_1,(2A-3)e_1\). Define the released token by Euclidean nearest-neighbour projection onto these three sites.

Then the noisy vector and the released token both fail \((1/2,1/256)\)-DP.

**Complete proof.**

The chosen parameters coincide with the printed formulas, since

\[
\delta^{1/4}=1/4,\quad
D_1=4,\quad
1-\frac{\epsilon}{2\delta^{1/4}\sqrt d}=\frac12.
\]

The density integrates to one because

\[
2\int_0^A \frac18 e^{-u/8}\,du
=2(1-e^{-A/8})=1.
\]

The inequality \(e^{1/2}<2\) gives \(\log2>1/2\), hence \(A>4\).

For \(S=\{z:z_1>A-1\}\),

\[
\Pr(X_-\in S)=0.
\]

Moreover,

\[
\begin{aligned}
\Pr(X_+\in S)
&=\int_{A-2}^A \frac18e^{-u/8}\,du\\
&\ge2\cdot\frac18e^{-A/8}\\
&=\frac18>\frac1{256}.
\end{aligned}
\]

This proves the vector violation.

The third site is strictly to the right of the other sites. Its Voronoi boundary with \(e_1\) is \(A-1\). The remaining coordinates cancel in the squared distances.

The third word is therefore selected exactly on \(S\), apart from a null boundary. Its two probabilities satisfy the same inequalities. ∎

A separate parameter lemma using (2) extends the result to the eight experimental budgets.

**Attainment.** Both violations use explicit measurable events. No limiting argument is necessary.

### 6.2. Rank 2. Exact T1 profile and calibration

The complete statements and proofs are in Sections 1.6, 1.7 and 1.14.

For formalization, the mathematical dependencies can be separated into four theorems.

| Theorem | Precise content |
|---|---|
| Fixed shift | Under \(\alpha\|s\|_1\le\epsilon\), the least admissible \(\delta\) is \(1-\prod_i(1-T_A(|s_i|))\). |
| Worst shift | Under \(A\ge R\) and (1), the maximum over \(\|s\|_2\le R\) is attained by equal coordinate magnitudes. |
| Printed family | For \(p=1/4\) and \(0<\epsilon<\sqrt d/2\), condition (1) holds automatically. |
| Corrected width | Under the stated width and concavity hypotheses, Equation (3) gives the attained least admissible half-width at fixed rate. |

The one-dimensional tail measure, finite product of interval probabilities, and concavity argument have separate mathematical interfaces.

The exact projection result of Section 1.13 can be stated independently as a finite geometric realization theorem.

**Attainment.** The fixed-shift event, the maximizing displacement, the minimum corrected width, and the finite-vocabulary projected realization are all attained.

### 6.3. Rank 3. Small T2 statement for Lean

A convenient finite version uses the note's eight-token construction.

**Theorem.** Let \(V=8,N=5,\epsilon=1/2\), and let

\[
q=e^{-1},\qquad W=1-q,\qquad \Delta=W.
\]

Use one utility row containing one entry 1 and seven entries \(q\).

Use another row containing one entry 1, four entries \(q\), and the three entries

\[
q+W\frac{199}{500},\qquad
q+W\frac{299}{500},\qquad
q+W\frac{399}{500}.
\]

Arrange the designated output token to be the first row's unique maximum and one of the second row's minima.

Apply equal-width bucketing with five intervals. Sample by (4).

Then the mechanism fails \((1/2+\log7)\)-DP.

**Proof.**

The normalized intermediate utility values are \(199/500,299/500,399/500\). They lie strictly in the second, third and fourth intervals, respectively.

The first row has two nonempty buckets. The second has five. The maximum size ratio is seven.

Write \(E=e^{1/4}\) and

\[
S=1+E+e^{199/2000}+e^{299/2000}+e^{399/2000}.
\]

The event ratio exceeds the claimed bound precisely when

\[
4S>7E(1+E).
\]

The inequality \(e^x\ge1+x\) gives

\[
S\ge5+\frac14+\frac{199+299+399}{2000}
=5.6985.
\]

The inequality \(e^{1/4}<4/3\) follows from \(e^x<1/(1-x)\) for \(0<x<1\).

Hence

\[
4S\ge22.794,
\qquad
7E(1+E)<7\cdot\frac43\cdot\frac73
=\frac{196}{9}<22.
\]

This proves the violation. ∎

The geometric embedding realization is supplied in Section 2.5. It only requires the identity

\[
\left(\frac{a^2}{2}-1\right)^2+
a^2-\frac{a^4}{4}=1.
\]

The experimental-size version is even simpler once the bucketed probability formula is available. Its complete proof appears in Section 2.7.

The general repair is Section 2.9.

**Attainment.** The finite example attains the stated singleton probability ratio. The repair is a sufficient uniform upper bound.

### 6.4. Rank 4. T1 with bounded public projection sites

The complete theorem and proof are in Section 1.12.

The constants were chosen to permit elementary inequalities.

\[
\frac{15^2+8^2}{17^2}=1,\qquad
\frac{17-15}{8}=\frac14.
\]

The proof uses a one-dimensional conditional integral, a finite product of 294 identical factors, and the scalar estimate

\[
\frac{d}{du}\log(1-e^{-\alpha u/4})>\frac1{28}.
\]

The strict final comparison reduces to

\[
4^6>560.
\]

This formalization establishes failure even for unit-norm original embeddings. It provides a second independent witness for Algorithm 1.

**Attainment.** A finite vocabulary and a single released word witness the violation.

### 6.5. Rank 5. T2 with equal bucket counts

The four-row table in Section 2.13 supplies a concrete statement with rational utilities, explicit integer multiplicities and equal nonempty bucket counts.

For an even shorter abstract statement, the duplicate multiplicity can be replaced by one. Then \(V=4\), the maximum size ratio is two, and every row still has three nonempty buckets.

The bucket means and the entire exponential comparison are unchanged. The theorem to prove becomes

\[
P_a(a)>2e^6P_c(a).
\]

The complete probability calculation and strict inequalities in Section 2.13 apply unchanged.

That four-token theorem isolates the sensitivity issue without requiring a large finite type.

**Attainment.** The displayed event achieves the violation. The distance table has an explicit Euclidean realization.

### 6.6. Rank 6. T3

The complete theorem and proof are in Sections 3.2 and 3.3.

The essential finite statement can be formulated directly in terms of positive weights \(w_y\in[1,e^a]\). A selected weight has normalized probability at most

\[
\frac{e^a}{e^a+k-1}.
\]

The endpoint construction realizes equality.

This is closely related to the library's existing finite softmax results. The novelty of a separate formalization is limited by the earlier private-sampling literature.

**Attainment.** The worst privacy parameter and the smallest fallback probability are both attained for every admissible finite \(V,k,a,\beta\).

### 6.7. Rank 7. T4

The discrete support identity is sufficient for its role as historical context.

For the box \(\{-m,\ldots,m\}^d\) and a displacement of \(h\) integer units along the first coordinate, with \(0<h\le2m+1\), the exceptional cardinality is exactly

\[
h(2m+1)^{d-1}.
\]

The proof counts the \(h\) exceptional levels in the first coordinate and all \(2m+1\) possible levels in every remaining coordinate.

The result concerns a superseded version of the mechanism.

## 7. Reading and verification record

### 7.1. Local material read

I read the complete research note `scan9_text_privatization.md`.

I inspected all seven Python files in its script directory.

* `ax.py`
* `trlap.py`
* `trlap_words.py`
* `trlap_repair.py`
* `cape.py`
* `fallback.py`
* `das_v1.py`

I read the relevant README material across Sections 3.1 to 3.10, with particular attention to Sections 3.7, 3.9 and 3.10. Portions of the longer background sections were inspected through excerpts.

I read the requested verdict-table sections of the two earlier reports.

* `codex_scan8_fresh_check.md`, Section 3.1.
* `codex_scan8_infer_check.md`, Sections 2.1 and 2.3.

I inspected relevant module documentation in `BoxSoftmax.lean`, `TopKProfile.lean`, `AdaptiveTruncation.lean` and `TokenDependentNoise.lean`.

I did not read every Lean module or independently verify the existing Lean proofs.

### 7.2. Primary external material read

| Source | Material inspected |
|---|---|
| [2410.08027v1](https://arxiv.org/html/2410.08027v1) | Definitions, mechanism, public embeddings, clipping, projection, theorem statements, experimental parameters, relevant evaluation discussion, Appendix B proofs and cited discrete antecedent. |
| [2505.05922v1](https://arxiv.org/html/2505.05922v1) | Definitions, threat model, utility equations, bucketing, token sampling, theorem, Appendix C proof, experimental and vocabulary settings. |
| [2505.05922v2](https://arxiv.org/html/2505.05922v2) | Same material, including the formal-budget discussion and bucket-number ablation. |
| [2106.07094v1](https://arxiv.org/html/2106.07094v1) | HTML passages containing the QTDL algorithm, noise law, theorem, sensitivity definitions and bounds, Appendix B support estimate, and experimental sensitivity choice. |
| [2106.07094v2](https://arxiv.org/html/2106.07094v2) and [v3](https://arxiv.org/html/2106.07094v3) | Version titles, theorem and Gaussian-mechanism passages, full HTML keyword searches for truncated noise and QTDL. |
| [1810.00877](https://arxiv.org/html/1810.00877) | Scalar approximate privacy constraint, truncated Laplace density and calibration, Theorem 1 and proof. |
| [2403.01435v1](https://arxiv.org/html/2403.01435v1) | Adjacency, independent truncated Laplace vector, density and relevant privacy argument. |
| [2207.01193](https://arxiv.org/html/2207.01193) | CusText adjacency, mapping restrictions and candidate scoring. |
| [2410.22699v1](https://arxiv.org/html/2410.22699v1) | Linear mixture construction and relevant discussion in Section III. |
| [2510.09485v1](https://arxiv.org/html/2510.09485v1) | Linear sampler discussion, main minimax statements, Proposition C.2, its coefficient and relevant privacy-proof expressions. |
| [2512.06253v1](https://arxiv.org/html/2512.06253v1) | Relevant introduction, description of its product-noise method and concentration analysis. |

The remaining sources were inspected at the levels specified in Sections 1.16, 2.15 and 5.

### 7.3. Not read

* EMNLP 2024 proceedings PDF for T1.
* ICML 2025 proceedings PDF for T2.
* OpenReview reviews, discussions and PDF copies for both targets.
* eprint.iacr.org material.
* Project Euclid material.
* DP3 full paper and theorem.
* CluSanT full paper and theorem.
* Downloadable manuscripts and attachments on Zenodo.
* Every full citing paper returned by the citation databases.
* The inaccessible Cape review pages beyond their indexed excerpts.
* The public implementations of T1 and T2.
* Real embedding tables, model checkpoints and experimental datasets.

The unavailable sources prevent a definitive claim that no one has previously identified either issue.

### 7.4. Independent computations and workspace

I wrote and ran `scratch/night9/codex_s9_text/referee.py`.

It uses 95-digit arithmetic and exact rational certificates. It independently checks the vector losses, padded dimensions, corrected widths, word probabilities, bounded-vocabulary construction, bucket counterexamples, both sensitivity readings, fallback enumeration and historical discrete calculation.

The final run completed successfully.

The requested `uv run` invocation encountered a sandbox cache-access restriction. The escalation request failed. I ran the script using an existing cached Python interpreter containing `mpmath`.

I did not run `lake build`. I did not save downloaded papers or other external material to disk. I did not modify any project file outside the authorized scratch directory.

The working tree showed an existing modification to `DPLean.lean` when I checked it. I did not edit or revert that file.