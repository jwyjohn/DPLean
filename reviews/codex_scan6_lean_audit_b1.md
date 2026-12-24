# codex review (lean audit b1: integer noise and decoding), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names (`scan6_*.md`, `scan5_*.md`, `scan4_*.md`), the files in `scratch/` and other working files are not in this repository. The findings were applied after the review. The line numbers refer to working versions of the documents, of `README.md` and of the Lean files at the time of the review; they differ from the line numbers in this repository.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Item | Verdict | Finding |
|---|---|---|
| G7. Lean definitions | OK | They describe a positive, symmetric probability law on the integers. |
| G7. Exact GDP theorems | OK | The strict cell inequalities and both GDP equivalences are substantive. |
| G7. Generalization of G5 | PROBLEM | The Gaussian lower bound \(n/\sigma\) does not generalize. |
| G7. Log-concavity | OK | Condition C and summability imply log-concavity under the stated symmetry assumption. |
| G7. Discrete Laplace and Gaussian instances | OK | Both instances satisfy C. The Laplace formula is exact. |
| G7. Numerical table | OK | All four values round correctly. |
| G7. Known GDP conversion | OK | The conversion is known. Earlier results also imply its attainment by discrete Laplace. |
| G7. Proof description | PROBLEM | The comparison concerns second differences of logarithms of masses. |
| G7. Skellam discussion | PROBLEM | The symmetry assumption and the status of the Bessel inequality need clarification. |
| H8. Lean theorem and formula | OK | The threshold, equality criterion and constructions are correct. |
| H8. Numerical examples | OK | Both numerical examples are correct. |
| H8. Hypotheses in the short descriptions | PROBLEM | The table and README omit restrictions appearing in the main theorem. |
| H8. Ties | OK | The existential interpretation is accurate. A fixed priority order also permits attainment after relabelling. |
| H9. Lean theorem and properties | OK | All stated inequalities hold under their respective hypotheses. |
| H10. Lean theorem and properties | OK | The integral ratio is exact throughout \(0\le b\le a\). |
| H9 and H10. Vote model | OK | The real-valued relaxation is explicit. An integer pair attains both bounds. |
| H9. Numerical table | OK | All twelve entries round correctly. |
| H9. Explanation of the last row | PROBLEM | The comparison between \(e^a\) and \(V\) alone is insufficient. |
| H9 and H10. Module descriptions | PROBLEM | The descriptions confuse raw votes with scaled scores. The H10 proof description also overstates one lemma's role. |
| Novelty claims | OK | The qualified absence claims agree with the earlier reports. |
| Attribution of earlier results | PROBLEM | Several citations need a more precise description of what their theorems establish. |
| Section 9. File rows and model notes | PROBLEM | The theorem names are correct. The G7 note needs a nonzero-shift qualification. |
| Authorship paragraph | PROBLEM | The mathematical attribution is supported. The description of the L4 proof needs qualification. |
| README. English summary | PROBLEM | Several statements omit essential scope restrictions. |
| README. Chinese items | PROBLEM | The G7 cross-reference, H8 assumptions and H9 strict comparison need correction. |

Throughout this report, **the document** means `docs/离散高斯、解码、抽样率与审计.md`. Line numbers refer to the files examined on 24 December 2026.

## 1. G7. The general lattice criterion

### 1.1. Definitions and mathematical content

**`DPLean/Lattice/Criterion.lean`, lines 58 to 72, 133 to 142, 257 to 261, 748 to 749.**

Every requested definition has the intended meaning.

| Definition | Meaning in Lean |
|---|---|
| `IsSymmLatticeLaw` | Strict positivity at every integer, symmetry about zero and `HasSum p 1`. |
| `latCurv` | The second difference of \(\log p_j\). |
| `CurvatureMono` | \(s_j\le s_{j+1}\) for every integer \(j\ge0\). |
| `latCDF` | \(\sum_{k\le j}p_k\). |
| `latLevel` | \(\Phi^{-1}(F(j))\). |
| `latStep` | \(g(j)-g(j-1)\). |
| `latMuStar` | \(2\Phi^{-1}((1+p_0)/2)\). |
| `latMeasure` | The weighted sum of Dirac probability measures at the integers. |
| `latShift` | The image of this measure under \(x\mapsto x+D\). |
| `latMuShift` | \(g(\lfloor D/2\rfloor)-g(\lfloor D/2\rfloor-D)\), for natural \(D\). |

The positivity and summability assumptions matter. Lines 158 to 166 establish \(0<F(j)<1\). Thus every probit evaluation uses an interior probability.

Lines 266 to 307 identify the masses of both measures and establish that they are probability measures.

The subtraction inside `latMuShift` takes place in the integers. There is no accidental truncation at zero.

**`Criterion.lean`, lines 676 to 693, 729 to 745, 786 to 838 and 851 to 882.**

The file proves:

* Strict shortening for every \(j\ge0\).
* The exact parameter for a unit shift.
* The exact parameter for every nonzero integer shift, in both directions.
* The central-window upper bound for every window.
* Strict increase of the exact parameter with the shift magnitude.
* The strict upper bound \(\mu(n)<n\mu(1)\) for \(n\ge2\).

The definitions of `Indist` and `SymIndist` in `DPLean/Core/Indist.lean`, lines 104 to 110, quantify over measurable events. The latter contains both directions.

`DPLean/Core/GDPTest.lean`, lines 67 to 73, supplies the equivalence with randomized tests for nonnegative \(\mu\).

The final exactness theorems genuinely dispense with a separate assumption \(\mu\ge0\). The central event supplies a positive lower bound. See lines 543 to 554 and 838 to 856.

I found no vacuity or hidden assumption that presupposes the desired conclusion.

### 1.2. Condition C implies log-concavity

**Document, line 208. `Criterion.lean`, lines 84 to 128.**

The statement is correct in the given setting.

Write

\[
r_j=\log p_{j+1}-\log p_j.
\]

Then \(s_j=r_j-r_{j-1}\).

Suppose \(s_m=c>0\) for some \(m\ge0\). Condition C gives \(s_{m+k}\ge c\) for every \(k\ge0\). Consequently,

\[
r_{m+k}\ge r_{m-1}+(k+1)c.
\]

The increments eventually become positive. The masses then increase along an infinite tail. This contradicts positivity and summability.

Symmetry gives \(s_{-j}=s_j\). Hence every second difference is nonpositive.

The Lean proof follows this argument.

### 1.3. The generalization of G5

**Document, lines 29, 200 and 218. README.md, lines 5 and 228.**

This is a material overstatement.

The original G5 includes

\[
\frac n\sigma<\mu(n)<n\mu(1)
\qquad(n\ge2).
\]

See the document, lines 139 to 143, and `DPLean/DiscreteGaussian/Shift.lean`, lines 103 to 115.

The lower bound uses `lt_dgStep`. It depends on the discrete Gaussian distribution.

G7 proves the central-window formula and the upper inequality. It has no parameter \(\sigma\).

Even interpreting \(\sigma\) as the standard deviation of a general lattice law fails. Consider discrete Laplace with \(\epsilon=1\) and \(n=10\). Direct calculation gives

\[
\mu(10)=g(5)+g(4)\approx5.49013,
\qquad
10/\operatorname{sd}(X)\approx7.36940.
\]

The claim at line 200 that the Gaussian formula enters the earlier proofs in only one place is also too strong. `DPLean/DiscreteGaussian/Tradeoff.lean`, lines 130 to 144, uses the explicit Gaussian likelihood ratio. `Centre.lean`, lines 35 to 46, uses the explicit log curvature.

**Replacement for document line 29**

> Under condition C, the cells get strictly shorter away from the centre. The exact unit-shift parameter is \(2\Phi^{-1}((1+p_0)/2)\). For every nonzero integer shift, the exact parameter is the central-window length.

**Replacement for document line 200**

> The central-window argument extends to positive symmetric integer laws under condition C. Log-concavity gives the likelihood-ratio comparison. Condition C also gives strict shortening of the cells.

**Replacement for document line 218**

> The discrete Gaussian has constant log curvature \(-1/\sigma^2\). G7 therefore gives G1, G2 and the central-window formula and upper bound in G5. The lower bound \(n/\sigma<\mu(n)\) uses an additional Gaussian property.

### 1.4. Discrete Laplace and discrete Gaussian

**`Criterion.lean`, lines 886 to 1016. Document, lines 218 to 228.**

For \(\epsilon>0\), put \(q=e^{-\epsilon}\). The definition is exactly

\[
p_k=\frac{1-q}{1+q}q^{|k|}.
\]

The normalization is proved at lines 898 to 926.

The log curvatures are

\[
s_0=-2\epsilon,\qquad s_j=0\quad(j\ge1).
\]

Lines 933 to 954 establish both facts and condition C.

Since

\[
\frac{1+p_0}{2}=\frac1{1+q}
=\frac{e^\epsilon}{1+e^\epsilon},
\]

the theorem at lines 977 to 981 has the advertised value.

The discrete Gaussian instance has curvature \(-a^2\), where \(a=1/\sigma\). Lines 992 to 1016 establish the hypotheses and the agreement of the measures.

I also checked in Lean that the general nonzero-shift theorem specializes directly to `dgMeasure`, `dgShift` and `dgMuShift`.

### 1.5. Numerical table

**Document, lines 221 to 226.**

| \(\epsilon\) | Recomputed GDP parameter | Printed value | Verdict |
|---:|---:|---:|---|
| 0.1 | 0.125309012212 | 0.1253 | OK |
| 0.5 | 0.623892592099 | 0.6239 | OK |
| 1 | 1.232035385345 | 1.2320 | OK |
| 2 | 2.357961485647 | 2.3580 | OK |

### 1.6. Exactness of the pure-DP conversion

**Document, lines 228 and 719. `Criterion.lean`, lines 956 to 981.**

The mathematical assertion is correct.

Let \(P\) be the law of \(X\) and \(Q\) the law of \(X+1\). The likelihood ratio takes precisely two values:

\[
\frac{Q(k)}{P(k)}
=
\begin{cases}
e^{-\epsilon},&k\le0,\\
e^\epsilon,&k\ge1.
\end{cases}
\]

Thus the mechanism satisfies \(\epsilon\)-DP for unit sensitivity.

The event \(A=\{k\ge1\}\) gives

\[
P(A)=\frac1{1+e^\epsilon},\qquad
Q(A)=\frac{e^\epsilon}{1+e^\epsilon}.
\]

The GDP inequality for this event requires

\[
\mu\ge
2\Phi^{-1}\left(\frac{e^\epsilon}{1+e^\epsilon}\right).
\]

The known conversion gives the matching upper bound.

This also explains why the result follows immediately from earlier work. The Lean file proves the exact GDP parameter directly. It accurately discloses that the separate pure-DP conversion theorem is absent.

### 1.7. Proof description and Skellam noise

**Document, line 230. `Criterion.lean`, lines 37 to 40.**

Both descriptions omit the logarithm in the comparison of second differences.

`DPLean/DiscreteGaussian/Cell.lean`, lines 37 to 39 and 307, defines and studies the second difference of the logarithm of the normal interval mass.

`Criterion.lean`, lines 592 to 621, uses precisely this quantity.

**Replacement for both passages**

> The second differences of the logarithms of the normal interval masses strictly decrease. The second differences of the logarithms of the lattice masses do not decrease, by condition C.

**Document, lines 233 to 234. `Criterion.lean`, lines 43 to 44.**

The weaker sufficient condition is supported by `reviews/codex_scan5_lattice_check.md`, lines 197 to 216 and 222 to 253. The claim that C is sufficient and unnecessary is defensible.

The Skellam sentence needs greater precision.

The earlier report studies the symmetric Skellam distribution. It derives monotonicity of the Bessel double ratio with respect to its order. See lines 375 to 423 and 445 to 459.

[Segura, Theorem 6](https://arxiv.org/pdf/2105.02524#page=16) establishes monotonicity with respect to the argument. The earlier report derives the required order monotonicity from the associated differential equations.

**Replacement for document line 234 and the Skellam sentence in `Criterion.lean`**

> The difference of two independent Poisson variables with the same positive mean also satisfies condition C. The paper proof derives the required Bessel ratio inequality from known differential equations. This argument has not been formalized here.

### 1.8. Other G7 module wording

**`Criterion.lean`, line 28.**

The reduction theorem at lines 494 to 496 retains the positive symmetric law assumption. It also requires \(\mu\ge0\) and a natural shift \(D\ge1\).

**Replacement**

> For a positive symmetric lattice law with log-concave masses, \(D\ge1\) and \(\mu\ge0\), `indist_gdp_latShift_iff` reduces the GDP condition to the window inequalities.

**`Criterion.lean`, line 141.**

The documentation of `latMuStar` states exactness without mentioning the sufficient condition. Symmetry alone does not establish exactness.

**Replacement**

> The length of the central cell. Under condition C, this is the exact GDP parameter for a unit shift.

## 2. H8. Nucleus sampling with an odd vocabulary

### 2.1. Definitions and theorem

**`DPLean/Selection/NucleusOdd.lean`, lines 46 to 56, 85 to 122, 338 to 345 and 501 to 539.**

The three definitions agree with the document:

\[
R_1=\frac{mTE}{mT+E},
\qquad
R_2=\min\left(E,\frac{mT}{m+1},\frac{mE^2}{m+1}\right),
\]

\[
R=\max(R_1,R_2),
\qquad
\theta_{\rm odd}=\frac R{1+R}.
\]

The arithmetic uses real division. The exponent in \(E^2\) is correct.

`exists_disjoint_nuclei_odd_iff` requires

\[
m\ge1,\qquad 0<b\le a,\qquad V=2m+1.
\]

It quantifies over two score vectors and two nuclei. The nuclei satisfy the complete `IsNucleus` predicate.

`DPLean/Selection/Nucleus.lean`, lines 88 to 91, requires:

* Every selected probability is at least every excluded probability.
* The selected mass reaches the target.
* Removing any selected candidate drops the mass below the target.

For softmax probabilities, these conditions characterize the shortest qualifying sorted prefix with some ordering of ties.

The theorem therefore expresses the intended existential statement.

The construction theorem actually accepts \(b=0\). The upper bound also holds there. I checked the corresponding equivalence in scratch Lean.

For \(\pi\le0\), the empty nucleus makes the existence statement trivial. The module explicitly discloses this at lines 30 to 33 and 515 to 517.

For \(\pi>1\), both sides are false. The sampling domain \(0<\pi\le1\) avoids both issues.

### 2.2. Upper bounds and attainment

**`NucleusOdd.lean`, lines 220 to 334 and 373 to 513. Document, lines 372 to 382.**

The proof distinguishes the correct two cases.

When a candidate lies outside both nuclei, the additional candidate contributes at least one unit of exponential weight. This yields \(R_1\).

When the disjoint nuclei cover all candidates, the smaller nucleus has at most \(m\) members. The larger has at least \(m+1\). The ordinary odds bound, the score range and the ranking constraint give the three terms in \(R_2\).

The constructions implement the earlier derivation in `reviews/codex_scan5_lean_audit_a.md`, lines 493 to 524.

The first construction uses groups of sizes \(m,m,1\). The second uses groups of sizes \(m,m+1\), with

\[
u=\min\left(a,2b,b+\log\frac{m+1}{m}\right).
\]

The existence proofs produce qualifying nuclei inside the respective groups. The theorem imposes no unnecessary requirement that a nucleus occupy its entire group for smaller targets.

The equality criterion is also correct. Since \(R_1<E\), equality with the even threshold requires \(R_2=E\). This is equivalent to

\[
b\ge\log\frac{m+1}{m},
\qquad
a-b\ge\log\frac{m+1}{m}.
\]

### 2.3. Numerical examples

**Document, lines 367 and 380.**

For \(V=3,\ a=4,\ b=0.5\), I obtained

| Quantity | Value |
|---|---:|
| \(R_1\) | 1.600393572369 |
| \(R_2\) | 1.359140914230 |
| Odd threshold | 0.615442827337 |
| Even threshold | 0.622459331202 |

The printed values 0.6154 and 0.6225 are correct.

For \(V=50001\), \(m=25000\), and

\[
\log(25001/25000)=0.0000399992000213.
\]

The stated approximation is correct.

For \(V=3,\ a=b=\log 2\), the two thresholds are \(1/2\) and \(2/3\). Lean proves these values explicitly at lines 124 to 139.

### 2.4. Ties and fixed priority orders

**Document, line 382. `NucleusOdd.lean`, lines 30 to 33 and 421 to 422.**

The wording about a particular boundary example failing under a fixed tie rule is correct.

There is a useful distinction. For \(b>0\), a fixed candidate priority order still permits attainment of the threshold over all score vectors.

In the second construction, the problematic case is \(u=2b\). The second vector then gives every candidate the same score. Assign the group of \(m+1\) candidates to the first \(m+1\) positions of the fixed priority order.

The construction now works with that fixed order.

This observation concerns the mathematical construction. The Lean theorem itself uses existential tie choices.

The module's statement about the largest odds is mathematically sound. The formal attainment lemmas establish existence of disjoint nuclei. They do not separately state a maximum over pairs required to cover the vocabulary.

**More precise replacement for `NucleusOdd.lean`, lines 11 to 16**

> For disjoint nuclei, the target odds are bounded by \(R_1\) when at least one candidate lies outside both nuclei, and by \(R_2\) when their union contains every candidate. The two constructions give disjoint nuclei up to their respective thresholds.

### 2.5. Missing hypotheses in the short descriptions

**Document, line 37. README.md, line 237.**

Both descriptions omit \(m\ge1\). Their equality criterion contains division by \(m\).

The main theorem also assumes \(0<b\le a\). Its sampling interpretation uses \(0<\pi\le1\).

The single-candidate case is treated separately at `NucleusOdd.lean`, lines 527 to 539.

**Replacement for both passages**

> Let \(V=2m+1\), \(m\ge1\), \(0<b\le a\) and \(0<\pi\le1\). Allow arbitrary ordering within ties. Neighbouring score vectors with disjoint nuclei exist exactly when \(\pi\le R/(1+R)\), with \(R\) defined below.

The formulas and equality criterion can follow unchanged.

## 3. H9 and H10. The vote model

### 3.1. Is `ShardAdj` faithful?

**`DPLean/Selection/VoteSoftmax.lean`, lines 36 to 59. Document, lines 388 to 392 and 791.**

Yes, under the specified fixed-total model.

The definition requires

\[
s_i,s'_i\ge0,\qquad
\sum_i s_i=\sum_i s'_i=a,\qquad
\sum_i|s_i-s'_i|\le2b.
\]

For \(\tau>0\), substitution of \(s=c/\tau\), \(a=n/\tau\) and \(b=m/\tau\) gives exactly

\[
\sum_i c_i=\sum_i c'_i=n,\qquad
\frac12\sum_i|c_i-c'_i|\le m.
\]

For integer histograms, the minimum number of vote replacements is

\[
n-\sum_i\min(c_i,c'_i)
=\frac12\sum_i|c_i-c'_i|.
\]

Keep the common votes. Transfer the surplus votes to the deficient candidates. This proves the converse as well as the necessary inequality.

The real-valued model is also meaningful when a shard contributes a probability vector. Replacing one such vector changes the aggregate by at most two in \(\ell_1\) distance.

The document accurately discloses the real-valued relaxation at lines 390 and 791.

The model assumes a fixed number of votes. It does not represent adding or deleting entire voting shards. A particular training procedure can also restrict which vote pairs are reachable. The document's worst-case qualification at line 420 is appropriate.

### 3.2. The integer extremal pair

**`VoteSoftmax.lean`, lines 390 to 417. `DPLean/Selection/VotePermuteFlip.lean`, lines 527 to 572. Document, lines 400 and 417.**

Both constructions use the same pair. In raw counts it is

\[
c'=(0,n,0,\ldots,0),
\qquad
c=(m,n-m,0,\ldots,0).
\]

In scaled scores it is

\[
s'=(0,a,0,\ldots,0),
\qquad
s=(b,a-b,0,\ldots,0).
\]

The output is candidate 0. The relevant ratio is its new probability divided by its old probability.

For integer \(0\le m\le n\), the raw pair is integral and realizable by exactly \(m\) vote replacements.

The upper bounds hold over the larger real-valued domain. The integral witness reaches both upper bounds. Therefore both exact parameters remain exact over integer histograms.

One formal distinction matters. Both `*_vote_attains` statements are existential. The explicit shape of the witness appears in their proofs. Neither theorem exposes an integer-count predicate in its conclusion.

The document's mathematical assertion is correct. Its description of the formal scope could be more explicit.

**Replacement for document line 791**

> `ShardAdj` is defined on real scaled scores. Both upper bounds therefore apply to integer vote counts. For integer \(0\le m\le n\), the witnesses constructed in the proofs have raw counts \((0,n,0,\ldots)\) and \((m,n-m,0,\ldots)\). Thus the same exact parameters apply to integer counts.

## 4. H9. Softmax voting

### 4.1. Exact formula and properties

**`VoteSoftmax.lean`, lines 61 to 64, 94 to 174 and 343 to 433. Document, lines 38 and 394 to 400.**

The formula is correct:

\[
\epsilon_{\rm vote}
=b+\log\frac{e^a+V-1}{e^{a-b}+e^b+V-2}.
\]

The witness gives precisely this expression. The proof of the upper bound handles arbitrary real score vectors satisfying `ShardAdj`.

`softmax_vote_iff` quantifies over every neighbouring pair and every candidate. The converse uses the positive probability of the extremal output.

The following claims are all present.

| Property | Lean lines | Verdict |
|---|---:|---|
| \(b\le\epsilon_{\rm vote}\) | 94 to 102 | OK |
| \(\epsilon_{\rm vote}<2b\) for \(b>0\) | 104 to 111 | OK |
| Equality with H1 for \(V=2\) | 114 to 122 | OK |
| Strict improvement over H1 for \(V\ge3,\ 0<b\le a\) | 124 to 149 | OK |
| Weak comparison with H1 | 150 to 161 | OK |
| \(\epsilon_{\rm vote}\le b+\log(1+e^a/V)\) | 163 to 174 | OK |

The boundary \(b=0\) gives zero. The boundary \(b=a\) gives exactly \(b\).

The two finite-output laws are positive and normalized. See `DPLean/Selection/BoxSoftmax.lean`, lines 35 to 50. Summing the pointwise inequalities over an arbitrary event gives ordinary pure DP.

### 4.2. Numerical table

**Document, lines 402 to 409. README.md, line 238.**

For \(V=50000\), my calculations give:

| \(n\) | \(m\) | \(\tau\) | \(2b\) | H1 | H9 |
|---:|---:|---:|---:|---:|---:|
| 100 | 5 | 10 | 1.000 | 0.999999998440 | 0.628196856191 |
| 10 | 1 | 1 | 2.000 | 1.999999994199 | 1.214788643857 |
| 100 | 1 | 10 | 0.200 | 0.199999999799 | 0.129532505185 |
| 1000 | 10 | 50 | 0.400 | 0.399999999999978 | 0.399977185256 |

All printed values are correct to three decimal places.

The README's value of 0.628 is also correct.

### 4.3. Explanation of the last row

**Document, line 411. `VoteSoftmax.lean`, lines 26 to 27.**

The explanation is correct for the displayed example. Its generalization is false.

The exact gap is

\[
2b-\epsilon_{\rm vote}
=
\log\left(
1+\frac{(e^b-1)(e^b+V-1)}{e^a+V-1}
\right).
\]

For fixed \(V\) and \(b\), this gap approaches zero as \(a\) increases.

In the last row, \(a=20\) and \(b=0.2\). The original winning candidate has probability approximately \(0.999897\) before the transfer and \(0.999874\) afterwards. It dominates both normalization constants.

The gain is approximately \(0.000022815\). It disappears after rounding to three decimal places.

The unrestricted claim fails when \(b=a\). For example, use \(V=50000,\ n=m=1000,\ \tau=50\). Then \(e^a\) is much larger than \(V\), yet

\[
\epsilon_{\rm vote}=20,\qquad 2b=40.
\]

I verified the identity `voteEps V a a = a` in Lean.

**Replacement for document line 411**

> In the first three rows, \(a=10\) and \(e^a/V\approx0.441\). The fixed total gives a substantial improvement. In the last row, \(a=20\) and \(b=0.2\). The initial winner dominates both normalization constants, so the exact value is \(0.3999772\). For fixed \(V\) and \(b\), the exact value approaches \(2b\) as \(a\) increases.

**Replacement for `VoteSoftmax.lean`, lines 26 to 27**

> The size of the improvement depends on \(a,b,V\). For fixed \(V\) and \(b\), the improvement over \(2b\) tends to zero as \(a\) increases. At \(b=a\), the exact parameter is \(b\).

### 4.4. Other H9 module wording

**`VoteSoftmax.lean`, lines 14 to 15.**

The box bound equals \(2b\) when \(b=0\).

**Replacement**

> For \(b>0\), the box formula is strictly smaller than \(2b\). It uses the score range and coordinatewise change bound.

**`VoteSoftmax.lean`, lines 19 and 390.**

The phrase “\(b\) of them move” confuses vote counts and scaled score units.

**Replacement**

> Initially one candidate receives all \(n\) votes. Moving \(m\) votes to the output candidate transfers \(b=m/\tau\) units of scaled score.

## 5. H10. Permute-and-flip voting

### 5.1. Exact formula

**`DPLean/Selection/VotePermuteFlip.lean`, lines 38 to 45, 339 to 360, 397 to 525 and 527 to 587. Document, lines 39 and 413 to 417.**

The definitions are correct:

\[
J_V(t,h)=\int_0^h(1-v)(1-ve^{-t})^{V-2}\,dv,
\]

\[
\epsilon_{\rm PF,vote}
=2b+\log
\frac{J_V(a-b,\min(1,e^{a-2b}))}
{J_V(a,1)}.
\]

The use of natural subtraction in \(V-2\) is valid under \(V\ge2\).

Both integrals are positive in the stated domain. The file proves the required positivity at lines 331 to 355 and 599 to 602.

The upper integration limit is important. It handles the case \(2b>a\), where the recipient becomes the highest-scoring candidate.

For the extremal pair, direct evaluation gives

\[
P_{\rm old}(0)=e^{-a}J_V(a,1)
\]

and

\[
P_{\rm new}(0)
=e^{2b-a}J_V(a-b,\min(1,e^{a-2b})).
\]

Their ratio gives the claimed formula.

The underlying `pfLaw` is the actual recursive permute-and-flip law. See `DPLean/Selection/PermuteFlip.lean`, lines 25 to 32, and `BoxPermuteFlip.lean`, lines 77 to 109.

The final equivalence is a genuine pure-DP statement over all neighbouring vectors.

### 5.2. Comparisons and boundaries

**`VotePermuteFlip.lean`, lines 604 to 641.**

All three claims are correct.

* For \(V\ge3\) and \(0<b\le a\), the parameter is strictly below \(2b\).
* At \(b=0\), it equals zero.
* For \(V\ge2\) and \(0\le b\le a\), it is at most the H2 box parameter.

The restriction \(V\ge3\) in the strict inequality is necessary. For \(V=2\) and \(2b\le a\), the two integrals are both \(1/2\). The exact parameter then equals \(2b\).

### 5.3. Module description

**`VotePermuteFlip.lean`, line 16.**

The same units problem occurs here.

**Replacement**

> All \(n\) votes initially go to one candidate. Moving \(m\) votes to the output candidate transfers \(b=m/\tau\) units of scaled score and attains the bound.

**`VotePermuteFlip.lean`, lines 23 to 25.**

The claim that each step uses `integral_cross_le` is inaccurate.

That lemma is invoked at lines 236 and 269. Concentration uses the pointwise product inequality at lines 459 to 471. Removing the old output score uses vanishing and interval monotonicity at lines 482 to 496. The final transfer comparison uses `integral_extremal_mono`.

**Replacement**

> The proof concentrates the transferred score on one competitor using a pointwise product inequality. Two comparisons use `integral_cross_le`. Vanishing of the integrand and interval monotonicity remove the old output score. The final comparison increases the transfer to \(b\).

## 6. Prior work and novelty

### 6.1. Consistency with the three earlier reports

| Claim | Earlier report | Assessment |
|---|---|---|
| G7 curvature criterion | `reviews/codex_scan5_lattice_check.md`, lines 3 to 5 and 1304 to 1331 | The qualified absence claim is supported. |
| G7 window reduction | Same report, lines 4 and 1316 to 1320 | An elementary consequence of earlier testing results. |
| Discrete Laplace unit shift | Same report, lines 1324 to 1329 | An immediate consequence of earlier results. Weak independent novelty. |
| H8 odd threshold | `reviews/codex_scan5_lean_audit_a.md`, lines 411 to 547 | The formula and construction appear there. That review did not establish a separate odd-vocabulary literature search. |
| H9 exact vote formula | `reviews/codex_scan5_post_check.md`, lines 4 and 678 to 694 | The exact fixed-total formula was not found. |
| H10 exact vote formula | Same report, lines 7, 955 to 980 and 1248 to 1258 | The exact formula and extremal pair were not found. |

The document's Section 0, line 52, correctly limits the G7 absence claim to the criterion. It accurately records the earlier treatment of H8. The H9 and H10 statements are consistent with the cited review.

The qualification at line 54 is important. A literature search cannot establish priority.

### 6.2. New search for the discrete Laplace result

I found a particularly direct earlier argument.

**Kairouz, Oh and Viswanath, [The Composition Theorem for Differential Privacy](https://arxiv.org/pdf/1311.0776#page=25), Theorem 4.4 and Appendix C.**

Appendix C analyzes the geometric mechanism for a unit change in the count. It establishes the two likelihood-ratio values. It explicitly identifies the resulting testing problem with the canonical binary pure-DP experiment.

This is enough to transfer the exact randomized-response GDP parameter to the geometric mechanism.

**Awan and Ramasethu, [Optimizing Noise for f-Differential Privacy via Anti-Concentration and Stochastic Dominance](https://www.jmlr.org/papers/volume25/23-1624/23-1624.pdf#page=16), JMLR 2024, Example 7 and Lemma 2.**

Example 7 identifies the discrete Laplace law as the discrete canonical noise distribution for pure DP at sensitivity one. Lemma 2 supplies the central trade-off comparison.

**Gomez et al., [Gaussian DP for Reporting Differential Privacy Guarantees in Machine Learning](https://arxiv.org/pdf/2503.10945#page=8), Proposition VI.1.**

This proposition explicitly gives the conversion

\[
\mu=-2\Phi^{-1}\left(\frac1{e^\epsilon+1}\right).
\]

**Chen, Pandey and Awan, [Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy](https://arxiv.org/pdf/2611.01218#page=5), Proposition 5.**

This proposition explicitly establishes the exact GDP parameter of binary randomized response. The discussion following Theorem 13 also records the sharp pure-DP conversion.

I found no source in this short search that explicitly prints the GDP formula specifically for the discrete Laplace mechanism. The combination of Appendix C of the first paper and Proposition 5 of the last paper establishes it immediately.

The present wording can accurately claim a direct Lean proof. The mechanism-specific exactness has a clear earlier mathematical derivation.

**Replacement for document line 228**

> For unit sensitivity, discrete Laplace satisfies \(\epsilon\)-DP. Its testing problem is equivalent to binary randomized response, as shown by Kairouz, Oh and Viswanath in Appendix C. The known sharp pure-DP conversion therefore gives its exact GDP parameter. The Lean file proves this parameter directly.

### 6.3. New search for the odd nucleus threshold

I searched for odd vocabulary sizes, disjoint nucleus supports, neighbouring logits, bounded score changes, top-p stability and sharp support-overlap thresholds.

I found no earlier statement of \(R_1\), \(R_2\), their maximum, or the two logarithmic conditions for equality with the even threshold.

The closest relevant sources remain:

* Zhao, Li and Wang, [Permute-and-Flip: An Optimally Stable and Watermarkable Decoder for LLMs](https://arxiv.org/pdf/2402.05864#page=18), Appendix B.2. They discuss instability of top-p sampling.
* [SubMix: Practical Private Prediction for Large-Scale Language Models](https://arxiv.org/pdf/2201.00971#page=10), page 10. It discusses additional privacy leakage from truncation.
* Durfee and Rogers, [Practical Differentially Private Top-k Selection with Pay-what-you-get Composition](https://arxiv.org/pdf/1905.04273#page=12), Definition 4.2. Its bounded-range property supplies the general odds comparison.

The odd-cardinality optimization remains an additional step.

The original historical statement in Section 0 and Section 7 was accurate. The present search supplies a separate, limited check.

**Updated sentence for document lines 52 and 727**

> H8 was derived during the earlier Lean review. A separate short literature search on 24 December 2026 found no earlier statement of the exact odd-vocabulary threshold.

### 6.4. G7 references in Section 7

**Document, line 719. `Criterion.lean`, lines 46 to 47.**

The reference to Awan and Ramasethu is appropriate.

The description of Su, Su and Wang needs qualification. [Theorem A.7](https://arxiv.org/pdf/2410.09296#page=12) concerns the scalar discrete Gaussian pair. It gives the trade-off function and its values at the knots.

The general log-concave reduction requires an additional monotone-likelihood-ratio argument.

**Replacement**

> Awan and Ramasethu establish the central testing bound and discrete canonical-noise results. Su, Su and Wang give the scalar discrete Gaussian trade-off function in Theorem A.7. The window reduction extends to log-concave lattice laws through monotone likelihood ratios and interpolation between testing knots.

### 6.5. H9 and H10 references in Section 7

**Document, lines 423 and 728.**

The novelty conclusions are appropriate. The description of the existing results conflates two distinct range conditions.

[Weggenmann and Kerschbaum, Theorem 3.4](https://arxiv.org/pdf/1805.00904#page=5) use a finite output alphabet and a bound on the within-input score range.

[Durfee and Rogers, Definition 4.2](https://arxiv.org/pdf/1905.04273#page=12) define a bound on the range of privacy loss. [Dong, Durfee and Rogers](https://arxiv.org/pdf/1909.13830) study its composition.

**Replacement**

> Weggenmann and Kerschbaum give a finite-output improvement using the score range. Durfee and Rogers introduce bounded-range privacy. Dong, Durfee and Rogers study its composition. The searches found no exact formula for the fixed-total vote model.

**Document, line 728. `VotePermuteFlip.lean`, lines 30 to 31.**

[Ding et al., Theorem 5](https://arxiv.org/pdf/2105.07260#page=6) establishes equality in distribution between permute-and-flip and report-noisy-max with exponential noise.

The integral formula follows by conditioning on the selected candidate's noise. The theorem itself states the distributional equivalence.

This distinction is explicit in `reviews/codex_scan5_post_check.md`, lines 982 to 995.

**Replacement**

> McKenna and Sheldon introduced permute-and-flip. Ding et al., Theorem 5, established its equivalence to report-noisy-max with independent exponential noise. Conditioning on one noise variable gives the integral representation used here.

## 7. Section 9 and the authorship paragraph

### 7.1. File rows

**Document, lines 763 and 770 to 772.**

All listed theorem names exist and describe the assigned results.

The imports are present in `DPLean.lean`, lines 207 and 211 to 213.

I also checked the names in the new auditing rows at lines 778 to 780. They agree with the declarations in `TwoUsersExact.lean`, `RecursionTwo.lean` and `OverlappingUnits.lean`.

### 7.2. Model notes

**Document, line 790.**

The description of `IsSymmLatticeLaw`, `latMeasure` and `latShift` is accurate.

The phrase covering every integer shift is slightly broader than the cited theorem at `Criterion.lean`, lines 859 to 861. That theorem requires \(D\ne0\).

**Replacement**

> The unit-shift theorem and the theorem for every nonzero integer shift require no separate assumption \(\mu\ge0\).

**Document, line 791.**

The real-valued relaxation and integral attainment are correct. The explicit replacement appears in Section 3.2 of this report.

**Document, line 792.**

The model description is correct for the \(2\times2\) application.

`DPLean/Auditing/OverlappingUnits.lean`, lines 52 to 56, defines `ColSecretDP` for a general user type and column count. The application to two users and two hospitals has exactly the stated interpretation.

### 7.3. Who did what

**Document, line 799.**

The mathematical attribution to the earlier reviews is supported.

* The H8 formula and its derivation appear in `reviews/codex_scan5_lean_audit_a.md`, lines 417 to 547.
* The missing H10 upper bound and the extension to \(2b>a\) appear in `reviews/codex_scan5_post_check.md`, lines 955 to 1227.

The repository alone cannot establish model identity, the division of authorship, or the claimed manual checking process. The paragraph already acknowledges this limitation.

The sentence about L4 requires a distinction. The proof avoids the general integer-level characterization of optimal likelihood matrices. It still uses integer-valued levels in the extremal family.

See `DPLean/Auditing/TwoUsersExact.lean`, lines 37 to 49, 238 to 252 and 461 to 478. Compare `reviews/codex_scan5_audit_check.md`, line 291.

**Replacement for the L4 sentence**

> The L4 upper bound in Lean uses row and column minima and an integral decomposition. It avoids the general integer-level characterization used in the first paper proof. The extremal family still uses levels \(0,1,2\).

## 8. README

### 8.1. English summary

**`README.md`, line 5, sentence beginning “Also added on 24 December 2026”.**

The lattice statement needs strict positivity at every integer. It also needs a precise description of the conclusions inherited from the Gaussian case.

The odd-vocabulary statement needs at least three candidates and the target-mass convention.

The voting statement needs a worst-case qualification over vote histograms.

There are additional scope issues in the remaining clauses of the same sentence.

* `DPLean/Auditing/RecursionTwo.lean`, lines 6 to 25, gives the general recursion comparison for two canaries per user.
* `DPLean/Auditing/OverlappingUnits.lean`, lines 510, 547 and 632, requires \(\epsilon_1\le\epsilon_2\le2\epsilon_1\) for the displayed joint extremal constructions.
* `DPLean/Sampling/FixedEpochsReal.lean`, lines 873 to 874, requires \(rq\le1\).
* `DPLean/Sampling/JointSchedule.lean`, lines 600 to 612 and 755 to 761, specifies the objective, fixed quantities and privacy budget.
* `DPLean/Correlated/CircularNestedThree.lean`, lines 658 to 660, concerns identity noise strategy and the remove direction.

I checked these additional clauses against their declarations. I did not conduct separate full proof audits of those additional modules.

**Replacement for the English passage**

> Also added on 24 December 2026, with Lean proofs. For positive symmetric integer noise laws satisfying the log-curvature condition, the Gaussian quantile cells strictly shorten away from the centre. The central window gives the exact GDP parameter for every nonzero scalar integer shift. Discrete Laplace and discrete Gaussian are instances. For odd vocabularies of at least three candidates, we give the sharp threshold for disjoint nuclei under the stated score bounds and tie convention. For at least two candidates, we give the exact pure-DP parameters of softmax and permute-and-flip over all vote histograms with \(n\) votes and at most \(m\) replacements. For two-user auditing, we give the exact largest tail probability for every common canary count, threshold and \(\epsilon\ge0\). We characterize the recursion bound for two canaries per user. We give five exact maxima for a \(2\times2\) grid when \(0\le\epsilon_{\rm user}\le\epsilon_{\rm hospital}\le2\epsilon_{\rm user}\). The hospital guarantee leaves two of these maxima unchanged. We also prove the remove-direction fixed-epochs Rényi comparison for real batch ratios \(r\ge1\) with \(rq\le1\). At fixed step count, total sampling rate and positive Rényi budget of order \(\alpha>1\), the constant schedule uniquely minimizes \(\sum_t\sigma_t^2/q_t^2\). For independent Gaussian noise and aligned inputs, we prove the remove-direction order-three comparison of circular and nested participation sampling when \(1\le K\) and \(2K\le M\).

### 8.2. Discrete Gaussian mechanism, item 6

**`README.md`, line 228.**

The reference to all of item 4 incorrectly includes the Gaussian lower bound. The Laplace sentence also omits the unit shift and \(\epsilon>0\).

**Replacement**

> Let \(p_k>0\) be symmetric probability masses on the integers. Suppose the second differences of \(\log p_k\) are nondecreasing for \(k\ge0\). Then the cells strictly shorten away from the centre. The exact GDP parameter for a unit shift is \(2\Phi^{-1}((1+p_0)/2)\). The central-window formula gives the exact parameter for every nonzero integer shift, with \(\mu(n)<n\mu(1)\) for \(n\ge2\). Discrete Gaussian and discrete Laplace satisfy this condition. For discrete Laplace with \(\epsilon>0\), the unit-shift parameter is \(2\Phi^{-1}(e^\epsilon/(1+e^\epsilon))\). This attains the known pure-DP conversion.

### 8.3. Clipped-score decoding, item 6

**`README.md`, line 237.**

The formulas are correct. The omitted domain restrictions are discussed in Section 2.5.

The equality condition can also be presented as an equivalence. Lean proves both directions.

**Replacement**

> For \(V=2m+1\), \(m\ge1\), \(0<b\le a\) and \(0<\pi\le1\), disjoint nuclei exist for some neighbouring score vectors and admissible tie choices exactly when \(\pi\le R/(1+R)\). Here \(R=\max(R_1,R_2)\), \(R_1=mTE/(mT+E)\), \(R_2=\min(E,mT/(m+1),mE^2/(m+1))\), \(E=e^b\) and \(T=e^a\). The threshold equals the even formula exactly when both \(b\) and \(a-b\) are at least \(\log((m+1)/m)\).

### 8.4. Clipped-score decoding, item 7

**`README.md`, line 238.**

The strict comparison with H1 omits \(b>0\).

At \(m=0\), both parameters are zero, including for \(V\ge3\).

The formula also requires \(V\ge2\). With one candidate, the output is constant.

**Replacement**

> Let \(V\ge2\), \(\tau>0\) and \(0\le m\le n\). Each of the \(n\) shards gives one vote. One person can change at most \(m\) votes. Put \(a=n/\tau\) and \(b=m/\tau\). The exact worst-case pure-DP parameter of softmax sampling is \(b+\log((e^a+V-1)/(e^{a-b}+e^b+V-2))\). It is at least \(b\), and is strictly below \(2b\) when \(b>0\). For \(V\ge3\) and \(b>0\), it is strictly below the parameter in item 1. For \(V=50000,\ n=100,\ m=5,\ \tau=10\), the usual bound is 1.000 and the exact value is 0.628. Permute-and-flip has an exact integral formula. Both values are attained by integer vote histograms when \(m,n\) are integers.

## 9. Verification performed

I ran individual Lean checks on all four requested files. All four exited successfully.

I also compiled `scratch/night6/codex_lean_b1/IndependentCheck.lean` with `import DPLean`.

The independent Lean checks covered:

* The lattice equivalence with the expanded central-window expression.
* Direct specialization to the discrete Gaussian measures and parameters.
* The discrete Laplace formula.
* The odd-vocabulary equivalence extended to \(b=0\).
* Both vote equivalences with the advertised parameter expressions.
* The identity \(\epsilon_{\rm vote}(V,a,a)=a\).

The numerical checks used `scratch/night6/codex_lean_b1/recompute.py`.

I enumerated every integer histogram and every admissible ordered neighbouring pair for \(V=2,3,4\), \(0\le n\le5\), \(0\le m\le n\), and temperatures \(0.7,1,3.5\).

For permute-and-flip, I evaluated the sequential acceptance probabilities over every permutation. I compared the results with the integral formula evaluated by polynomial expansion.

Across 378 mechanism and parameter combinations, both the unrestricted integer maximum and the proposed witness agreed with the respective formulas. The largest numerical discrepancy was \(1.23\times10^{-15}\) or less.

I also checked 204 odd-vocabulary boundary constructions using exact rational exponential weights. These checks covered both constructions, the shortest-prefix condition, disjointness, coverage and the equality criterion.

All writes were confined to the permitted scratch directory. I did not run `lake build`, repeat the library-wide axiom audit, or save external documents to disk.