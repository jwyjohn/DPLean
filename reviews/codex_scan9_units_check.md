# codex review (check of claims: caps, averages and sampling for overlapping units), 24 December 2026

> Note for this repository: this is the original text of the review. The scouting notes that it names, the files in `scratch/` (including the reviewer's own check files) and other working files are not in this repository. The list of claims that the reviewer checked is `reviews/claims_scan9.md`; its claim names differ from the theorem names of the final document `docs/归属上限与调参、合成文本、联邦训练与文本私有化.md`. Claims that are not in the final document were not used. Where a later audit report `reviews/codex_scan10_lean_audit_*.md` gives another verdict, the later report is valid. The line numbers refer to working versions of the Lean files at the time of the review. Where the review compares a statement with a paper, the comparison is the reviewer's reading of that paper; a person should compare it with the paper before any outside use.

Model: gpt-6.3-astra, reasoning effort xhigh, review-only.

| Claim | Correctness verdict | Prior-art verdict | Closest source with date | Collision risk |
|---|---|---|---|---|
| O1a. Nested greedy sum, patient and hospital monotonicity | **FULLY PROVED**. Both constants attained. | **NOT FOUND** for the nested constraints | [2611.33672, §4](https://arxiv.org/html/2611.33672v1#S4), 25 Nov 2026 | Medium |
| O1b. Nested greedy sum, clinician sensitivity | **FULLY PROVED**. The gap is closed. The sharp constant is \(\min(s,h)\). | **NOT FOUND** | [2611.38585, §II](https://arxiv.org/html/2611.38585v1#S2), 28 Nov 2026 | Medium |
| O1c. Signed nested greedy sum | **FULLY PROVED**. Sharp constants \(r,2\min(s,h),h\). | **PARTLY KNOWN**. The signed construction is known. | [2611.38585, Theorem 4](https://arxiv.org/html/2611.38585v1#Thmtheorem4), 28 Nov 2026 | Medium |
| O1d. Crossing ownership, linear instability | **FULLY PROVED**. The tree attains the sharp bound \(\lceil n/3\rceil\) at its sizes. | **NOT FOUND** for this scalar greedy algorithm | [2611.33672, §1](https://arxiv.org/html/2611.33672v1#S1), 25 Nov 2026 | Medium |
| O2a. Independent note sampling | **FULLY PROVED**. Attained. | **KNOWN** | [2401.10294v2, Theorem 3.1](https://arxiv.org/html/2401.10294v2#S3.SS1), 13 Mar 2024 | Certain |
| O2b. Patient sampling, one affected patient | **FULLY PROVED**. Generally a least upper bound. | **KNOWN** in the library | `TwoLevelMultiStep.lean`, 24 Dec 2026. [2007.12674v2, §5](https://arxiv.org/html/2007.12674v2#S5), 21 Jun 2023 | Certain |
| O2c. Patient sampling, \(s\) independently sampled affected patients | **FULLY PROVED**. Generally a least upper bound. | **FOLLOWS EASILY** from the library's public-coin theorem and decoding construction | `TwoLevelMultiStep.lean`, 24 Dec 2026 | Medium to high |
| O2d. Note sampling is no worse for the note and clinician units | **FULLY PROVED** for worst cases. **FALSE** for every fixed data pair. | **FOLLOWS EASILY** for worst cases | [2401.10294v2](https://arxiv.org/html/2401.10294v2), 13 Mar 2024, and `TwoLevelMultiStep.lean` | High |
| O2e. Numerical separation at 1,000 steps | **FULLY PROVED** for the inequalities below by finite arithmetic certificates. The value 1.88 is conservative. | **NOT FOUND** for the five-note example | [2007.12674v2, Theorem 5.3](https://arxiv.org/html/2007.12674v2#S5.SS2), 21 Jun 2023 | Low for the particular certificate |
| O3a. Clip only the patient average | **FULLY PROVED**. \(2mC\) is attained. | **FOLLOWS EASILY** from whole-update clipping sensitivity | `SiloUserNaive.lean`, 24 Dec 2026. [2406.14322v3, Algorithm 2](https://arxiv.org/html/2406.14322v3), 16 Aug 2024 | High |
| O3b. Clip notes before averaging | **FALSE** as an exact sensitivity for arbitrary fixed \(m,s\). **FULLY PROVED** as an upper bound with the stated divisibility condition. Exact integer formula below. | **NOT FOUND** for the integer formula | [2206.03617v2, §3.2](https://arxiv.org/html/2206.03617v2#S3.SS2), 15 Jun 2023 | Low to medium |
| O3c. Zero-out and fixed divisor | **FULLY PROVED** under fixed membership. Attained. | **FOLLOWS EASILY** from bounded sums | [2503.03622, §2](https://arxiv.org/html/2503.03622v1#S2), 5 Mar 2025 | High |
| O4. Sequential caps under removal | **FULLY PROVED**. Sharp constants \(2rC\) and \((\min(N,s)+2N)C\). | **PARTLY KNOWN**. I did not find these exact constants or the order distinction. | [2511.20125, §4.2](https://arxiv.org/html/2511.20125v1#S4.SS2), 25 Nov 2025 | Medium |
| O5. Near-maximum selection costs \(\Omega(1/\eta)\) | **FULLY PROVED** under the note's hypotheses. A stronger constant holds. | **FOLLOWS EASILY**. The randomized inverse-error lower bound is already known. | [2009.04556, Theorem 4.3](https://arxiv.org/html/2009.04556v1#S4.Thmtheorem3), 9 Sep 2020 | Very high |

## 1. O1. Greedy sums with three owners

### 1.1. Exact statement

Let \(P,D,H\) be finite sets of patients, clinicians and hospitals. Each note has a distinct identifier.

In the nested model, fix a map \(b:D\to H\). A note \(e\) has owners

\[
p(e),\quad d(e),\quad b(d(e)).
\]

Repeated patient and clinician pairs are permitted.

Each note has a scalar weight \(w(e)\in[0,1]\). Sort the notes by decreasing weight. Resolve ties by a fixed total order on identifiers. The order of common notes must survive deletion.

The capacities are positive integers \(r,s,h\). Scan the list once. Accept a note exactly when all three remaining capacities are positive. Decrease each of those capacities by one.

Write \(F(E)\) for the sum of accepted weights. Let \(E-v\) delete every note incident to owner \(v\). All other notes and their weights remain unchanged.

Put \(d_*=\min(s,h)\). Then

\[
\begin{aligned}
0&\le F(E)-F(E-p)\le r,\\
0&\le F(E)-F(E-H_0)\le h,\\
-d_*&\le F(E)-F(E-d)\le d_*.
\end{aligned}
\]

All four nonzero endpoints are attainable. This assumes sufficiently many available owners.

The same proof permits different capacities for different owners.

### 1.2. Complete proof of the nested result

The following proof avoids the interaction between two alternating paths.

Represent a remaining execution by a suffix \(L\) and three maps of nonnegative integer capacities \(A,B,J\). They give the remaining patient, clinician and hospital capacities.

Write

\[
G(L;A,B,J)
\]

for the result of executing the greedy algorithm on this suffix.

An owner of capacity zero remains unavailable throughout the suffix. In particular, when \(J(H_0)=0\), the capacities of clinicians in \(H_0\) have no effect on the result.

We need two simultaneous inductive statements.

**Lemma P.** Increasing one patient capacity by one increases \(G\) by an amount in \([0,M]\), provided the suffix weights are nonincreasing and lie in \([0,M]\).

**Lemma H.** Increasing the capacity of one hospital \(H_0\) by one, optionally together with the capacity of one clinician in \(H_0\) by one, increases \(G\) by an amount in \([0,M]\).

The optional clinician increment in Lemma H is the important part.

**Proof.** Use simultaneous strong induction on the length of \(L\). The empty suffix gives zero.

Compare the larger-capacity execution \(U\) with the smaller-capacity execution \(V\).

Until the first different decision, both executions accept and reject precisely the same notes. Their capacity difference therefore stays unchanged. If there is no different decision, the two sums agree.

At the first difference, \(U\) accepts a note of weight \(w\), and \(V\) rejects it. The remaining suffix has weights in \([0,w]\).

For Lemma P, the smaller patient capacity must be zero. The larger capacity is one.

After accepting the note, the patient capacities agree. Execution \(V\) now has one additional unit of hospital capacity and one additional unit of capacity for that note's clinician.

These two increments satisfy Lemma H. By induction, the remaining sum in \(V\) exceeds that in \(U\) by some \(z\in[0,w]\).

The whole difference is \(w-z\in[0,w]\).

For Lemma H, the first differing note belongs to \(H_0\). There are two possibilities.

* The note uses the clinician whose capacity was increased. After acceptance, both the hospital and that clinician have equal capacities in the two executions.
* The note uses another clinician, or there was no clinician increment. Its acceptance must have been blocked by the smaller hospital capacity. That capacity was zero. Both hospital capacities are now zero. Every residual clinician-capacity difference inside this hospital is irrelevant.

All capacities outside \(H_0\) agree on the clinician and hospital side.

In both cases, \(V\) has one additional unit of patient capacity. Lemma P on the remaining suffix gives a difference \(z\in[0,w]\). Again the whole difference is \(w-z\).

This completes the simultaneous induction. ∎

**Lemma D.** Increasing one clinician capacity by one changes \(G\) by an amount in \([-M,M]\).

**Proof.** Compare the two executions up to their first different decision. If none exists, the difference is zero.

At that decision, the execution with greater clinician capacity accepts a note of weight \(w\). The other execution rejects it because the clinician has no remaining capacity.

After acceptance, the clinician capacities agree. The rejecting execution has exactly two extra units of capacity.

* One unit belongs to the patient.
* One unit belongs to the hospital.

All other capacities agree.

Construct an intermediate suffix execution by increasing only the patient capacity of the accepting execution.

Lemma P bounds the difference between the intermediate execution and the accepting execution by \([0,w]\).

Lemma H, with no clinician increment, bounds the difference between the rejecting execution and the intermediate execution by \([0,w]\).

The suffix difference is their sum. It belongs to \([0,2w]\).

Consequently, the total difference is

\[
w-z_1-z_2\in[-w,w].
\]

The intermediate execution is defined directly from the remaining capacities. No assumption about subsequent alternating paths is needed. ∎

**Completion of the theorem.** Setting one owner's capacity to zero has exactly the same effect as deleting its incident notes.

Increase its capacity one unit at a time. Telescope the corresponding lemma.

For a clinician, increasing the capacity beyond the hospital capacity has no effect. At most \(h\) notes from that clinician can ever be accepted.

This gives the three stated bounds. ∎

### 1.3. Sharpness

The patient upper endpoint is reached by giving one patient \(r\) weight-one notes. Use different clinicians in different hospitals.

The hospital upper endpoint is reached by giving one hospital \(h\) weight-one notes. Use different patients and clinicians.

The positive clinician endpoint is reached by giving one clinician \(d_*\) weight-one notes from different patients.

Here is a construction for the negative endpoint for all positive \(r,s,h\).

Set \(k=\min(s,h)\). Fix a clinician \(v\) in hospital \(H_0\). Take patients \(p_1,\ldots,p_k\).

All notes have weight one. Assign identifiers in the following order.

1. Put \(h-k\) notes in \(H_0\), using other fresh patients and clinicians.
2. Give each \(p_i\) exactly \(r-1\) notes in fresh hospitals, using fresh clinicians.
3. Give each \(p_i\) one note from \(v\).
4. Put \(k\) notes in \(H_0\), using fresh patients and clinicians.
5. Give each \(p_i\) one note in a fresh hospital with a fresh clinician.

The first two groups are accepted in both executions.

With \(v\), the third group is accepted. It fills the hospital and the remaining patient capacities. Groups four and five are rejected.

Without \(v\), groups four and five are accepted.

Hence

\[
F(E)-F(E-v)=k-2k=-k.
\]

For \(h\ge s\), this gives exactly \(-s\).

The claim about nonmonotonicity is therefore fully established.

### 1.4. Signed sums

Define the signed query by two independent greedy executions.

The positive execution handles positive notes with their original weights. The negative execution handles negative notes with their absolute weights. Each execution starts with fresh capacities. Zero weights may be omitted.

Let

\[
S(E)=F_+(E)-F_-(E).
\]

For a patient, each of the two changes lies in \([0,r]\). Their difference lies in \([-r,r]\).

For a hospital, the same argument gives \([-h,h]\).

For a clinician, each change lies in \([-d_*,d_*]\). Their difference lies in \([-2d_*,2d_*]\).

All constants are attained.

For the clinician, use the preceding negative-endpoint construction for positive notes. Add \(k\) negative notes from \(v\), with fresh patients. The negative execution accepts all \(k\) of them.

The total change is \(-k-k=-2k\).

At capacities one, four notes suffice. The positive notes, in order, are

\[
(p_0,v,H_0),\qquad
(p_1,d_1,H_0),\qquad
(p_0,d_2,H_1).
\]

The negative note is \((p_2,v,H_0)\).

The signed sum is zero with \(v\), and two without \(v\).

**Important hypothesis.** The two executions have separate capacities. Their union may contain up to twice the stated number of notes per owner. A single selection retaining both signs is a different algorithm.

### 1.5. Crossing ownership

Allow each note to have its own hospital. All three capacities are one. All note weights are one.

Construct a rooted binary tree of notes.

The root has three fresh owners. Designate its patient as the incoming owner.

For every internal note, create two children. Each child inherits one of the parent's two owners other than its incoming owner. Give the child two fresh owners of the other kinds. The inherited owner becomes the child's incoming owner.

Order notes by depth. Resolve ties with fixed identifiers.

Each shared owner occurs in exactly two notes, a parent and a child. The root patient occurs only at the root.

With the root patient present, exactly the even levels are selected. After deleting that patient, exactly the odd levels are selected.

This follows by induction on depth. A child is blocked precisely when its parent is selected.

At depth \(L\), including the root at depth zero,

\[
n=2^{L+1}-1,
\qquad
F(E)-F(E-p)=\sum_{j=0}^{L}(-2)^j
=\frac{1-(-2)^{L+1}}3.
\]

The absolute difference is \(\lceil n/3\rceil\).

For example, seven notes give three. Fifteen give five. A total of 511 notes gives 171.

There is a general upper bound explaining this constant.

**Theorem.** For any three-owner instance at unit capacities, with fixed common order and all weights one, deletion of one patient changes the greedy cardinality by at most \(\lceil n/3\rceil\).

**Proof.** Let \(X\) be the notes selected exclusively with the patient. Let \(Y\) be the notes selected exclusively without the patient. Write \(x=|X|\), \(y=|Y|\).

At most one member of \(X\) belongs to the removed patient.

Every other member of \(X\) must have been blocked by an earlier member of \(Y\). A common selected note cannot block it because that note also occurs in the execution accepting it.

Every member of \(Y\) must similarly have been blocked by an earlier member of \(X\).

Choose one earlier blocker for each such note. Direct the dependency from blocker to blocked note.

Every note with an incoming dependency has at most two outgoing dependencies. Its incoming dependency uses one of its three owners. The other execution already selected the earlier note at that owner. No further note selected in that execution can use it.

The possible root in \(X\) also has at most two outgoing dependencies. Its patient is absent from the other execution.

Each outgoing dependency must use a different owner because the blocked notes belong to the same selected matching.

Thus

\[
x\le 2y+1,\qquad y\le2x,\qquad x+y\le n.
\]

If \(x\ge y\), then

\[
3(x-y)\le x+y+2\le n+2.
\]

If \(y\ge x\), then \(3(y-x)\le x+y\le n\).

Integrality gives the claimed bound. ∎

The bound is sharp for every positive \(n\). Start from a single root. Repeatedly attach a child and its two children to an available even-depth leaf. Each such operation adds three notes and increases the signed cardinality difference by one. Add up to two disjoint notes selected in both executions to obtain the desired size.

This also shows that a bound on the raw degree of the deleted patient alone does not resolve the instability. The patient in the construction has one note.

### 1.6. Prior art

I checked both November papers directly.

[2611.33672, footnote 1 and §4](https://arxiv.org/html/2611.33672v1#S4) explicitly confines the main analysis to simple graphs. Its Algorithm 3 sorts edges by weight. Theorem 4.2 concerns the weighted degree list. Corollary 4.3 gives the scalar Lipschitz extension.

The paper states the extension to hypergraphs as an open problem. Its alternating-path argument is the closest proof technique.

[2611.38585, Theorem 4 and Appendix A](https://arxiv.org/html/2611.38585v1#A1) proves monotonicity for the nonnegative graph query and uses separate positive and negative executions. Its discussion explicitly identifies the difficulty with hypergraphs.

[2403.04630v2](https://arxiv.org/html/2403.04630v2) studies two streaming projections. One uses degrees in the original graph. The other uses degrees in the selected graph. Its stability results concern changes of edges and nodes, with restrictions on excessive degrees.

[2511.20125, Algorithm 2](https://arxiv.org/html/2511.20125v1#S4.SS2) selects edges that occur in the initial segment at both endpoints. It gives a linear instability example for that rule.

[1904.10210](https://arxiv.org/abs/1904.10210) studies hierarchical capacity constraints. Its abstract describes maximum-cardinality optimization under nested constraints. I found no stability result there.

[2503.03622, Definitions 2.1 and 2.2](https://arxiv.org/html/2503.03622v1#S2) distinguishes fixed-hypergraph privacy from actual node removal. Its contribution-bounding experiments use the former. It identifies efficient node-private learning under multiple attribution as an open question.

The distinction matters for the prior-art verdict. The nested result gives a particular efficient scalar extension. The crossing example refutes this particular greedy extension on general three-owner records. Neither settles the general existence of useful hypergraph extensions.

I also located a submission titled *Node-Private Learning from Multi-Attribution Data via Stable Contribution Bounding*. Its indexed description mentions quadratic regularization and randomized rounding. The underlying OpenReview text was **not read**. This is a material uncertainty in the collision assessment.

### 1.7. Practitioner rule

The scalar query supports simultaneous sensitivity accounting at three ownership levels when the nesting is guaranteed.

For signed coordinates bounded by \(C\), the sensitivities are

\[
rC,\qquad 2\min(s,h)C,\qquad hC.
\]

For a \(d\)-coordinate release with these coordinate bounds, the elementary Euclidean sensitivity guarantee includes a factor \(\sqrt d\).

A gradient norm bound alone does not establish a dimension-independent guarantee for this coordinatewise algorithm. Different coordinates can select different notes.

The ordinary set of accepted notes can also be unstable. Releasing that set requires its own privacy analysis.

An institutional account for a clinician must correspond to the actual protected unit. Splitting one person into several hospital accounts provides an account-level guarantee. The person's combined privacy guarantee requires separate accounting.

## 2. O2. Sampling patients with clinician-level protection

### 2.1. Exact model

Fix an integer \(T\ge1\), a noise standard deviation \(\sigma>0\), and \(0\le q\le1\).

There is a fixed finite collection of note slots and ownership labels.

Each step releases the sampled sum plus independent noise \(N(0,\sigma^2I)\). The observer receives the complete sequence of noisy sums.

At a fixed history, each note contribution is a measurable function of that history and its own data. Its Euclidean norm is at most one.

Common notes have identical contribution rules on the two inputs at every common history.

There is no further clipping of a patient's sum. There is no division by the realized number of selected notes.

Each patient and clinician pair has at most one note. A patient has at most \(r\) notes. The protected clinician has at most \(s\) notes.

The sampling coins are independent of the data and noise. They are independent across steps. Under patient sampling, different patients have independent coins within a step.

The clinician adjacency deletes all of the clinician's notes. Equivalently, these contributions can be zeroed while retaining a common roster and sampling law. Empty patients contribute zero.

Replacement by arbitrary new notes is outside this statement.

Write

\[
H_\varepsilon(P,Q)
=\sup_A \bigl(P(A)-e^\varepsilon Q(A)\bigr).
\]

Define

\[
g_\varepsilon(\mu)=
\Phi\left(\frac{\mu}{2}-\frac{\varepsilon}{\mu}\right)
-e^\varepsilon
\Phi\left(-\frac{\mu}{2}-\frac{\varepsilon}{\mu}\right)
\]

for \(\mu>0\), with \(g_\varepsilon(0)=0\) for \(\varepsilon\ge0\).

### 2.2. Independent note sampling

For a protected group of at most \(a\) notes, the exact worst product pair is

\[
\left(
\left[\sum_{j=0}^a
\binom aj q^j(1-q)^{a-j}N(j,\sigma^2)\right]^{\otimes T},
\quad
N(0,\sigma^2)^{\otimes T}
\right).
\]

The values of \(a\) are one for a note, \(r\) for a patient and \(s\) for a clinician.

**Proof.** Condition on the sampled common notes. Their sum is a common translation.

Conditional on selecting \(j\) protected notes, the shift has norm at most \(j\).

For any event with a given probability under centered Gaussian noise, a half-space in the direction of the shift maximizes its probability under shifted noise. The scalar upper half-line with the same null probability works as an upper bound for every such shift.

Average this inequality over \(j\). This gives the scalar dominating pair in one step.

Apply adaptive domination at every history and compose the scalar pairs.

For attainment, use a group of exactly \(a\) notes. Give each the same constant unit contribution. Set every common contribution to zero.

The scalar pair is then realized in every step. ∎

The library already has this result in `OneDirection/PatientSGD.lean`. The relevant statements are `dominates_patient_remove`, `dominates_patient_add`, `patient_one_direction` and `patient_remove_reached`.

The external result is [2401.10294v2, Theorem 3.1](https://arxiv.org/html/2401.10294v2#S3.SS1). The more general Gaussian group bound also appears in [2403.04867v3, Theorem 3.8](https://arxiv.org/html/2403.04867v3#S3.Thmtheorem8).

### 2.3. Patient sampling with a clinician as the protected unit

**Theorem.** Under Section 2.1's assumptions, take the supremum over finite data sets, all admissible contributions and arbitrarily large patient capacities \(r\).

The exact supremum in either direction is

\[
\boxed{
D_s(\varepsilon)=
\mathbb E\,
g_\varepsilon\left(
\frac{\sqrt{\sum_{t=1}^T K_t^2}}{\sigma}
\right),
\qquad
K_t\overset{\mathrm{iid}}{\sim}\operatorname{Bin}(s,q).
}
\]

The same supremum holds in dimension one.

The case \(s=1\) gives note-level protection under patient sampling.

#### Upper bound

Reveal the entire schedule of patient participation.

The schedule has the same distribution on both inputs. Given that schedule and a common history, the clinician changes the step sum by a vector of norm at most \(K_t\).

The conditional step is therefore \(K_t/\sigma\)-GDP.

Adaptive Gaussian composition gives

\[
\mu=\frac{\sqrt{\sum_tK_t^2}}{\sigma}.
\]

Its conditional hockey-stick divergence in either direction is at most \(g_\varepsilon(\mu)\).

For a publicly tagged mixture with common mixing weights, the divergence is the average of the conditional divergences. This follows by choosing an optimal event separately for each tag.

Forgetting the schedule is postprocessing. Hence the desired bound follows.

If the clinician has fewer than \(s\) patients, add independent unused coins to the count. The GDP curve is nondecreasing in its parameter.

#### Lower bound in one dimension

Fix an integer \(M>2s\).

Construct \(s\) patients. Each has one note from the protected clinician and \(M\) common notes from other clinicians.

Give every note scalar contribution one. Use fresh clinicians for the common notes.

Each patient and clinician pair occurs at most once. The patient capacity is \(r=M+1\).

With the protected clinician, the output at step \(t\) is

\[
X_t=(M+1)K_t+\sigma Z_t.
\]

Without the clinician, it is

\[
Y_t=MK_t+\sigma Z_t.
\]

From either output vector, estimate \(K_t\) by rounding the observed coordinate divided by \(M\) to the nearest integer, restricted to \(\{0,\ldots,s\}\). Resolve rounding ties by a fixed convention.

If

\[
|\sigma Z_t|<M/2-s,
\]

the estimate is correct under either input.

The total probability of an erroneous estimate is at most

\[
a_M=2T\Phi\left(-\frac{M/2-s}{\sigma}\right).
\]

After estimating the count vector, subtract \(M\) times that estimate.

With probability at least \(1-a_M\), the resulting tagged experiment is exactly

\[
(K,K+\sigma Z)
\quad\text{against}\quad
(K,\sigma Z).
\]

For each \(K\), take the optimal Gaussian likelihood-ratio event for the required direction. Apply it to the decoded output.

Each of the two event probabilities differs from its ideal value by at most \(a_M\). Therefore

\[
H_\varepsilon(X,Y)
\ge D_s(\varepsilon)-(1+e^\varepsilon)a_M.
\]

The same calculation holds in the reverse direction.

Let \(M\) tend to infinity. This proves the lower bound and the least-upper-bound assertion. ∎

This construction simplifies the scout's orthogonal-coordinate proof. It encodes only the sampled count at each step. The dimension is fixed at one.

### 2.4. Attainment

Suppose \(s,T\ge1\), \(0<q<1\) and \(\varepsilon>0\).

The supremum is **strictly unattainable** by any finite instance.

**Proof.** The schedule in which no affected patient participates has positive probability.

On that schedule, the two conditional output laws coincide. Call the common law \(R\).

The contribution of an event \(A\) to the conditional hockey-stick difference is

\[
(1-e^\varepsilon)R(A).
\]

To attain the conditional optimum zero, one must have \(R(A)=0\).

Each finite conditional transcript law has an everywhere-positive density with respect to Lebesgue measure. This remains true with adaptive Gaussian updates. Its joint density is a product of positive conditional Gaussian densities.

Consequently, an \(R\)-null event has probability zero under every other schedule.

The ideal upper bound is positive. An optimal event for the hidden mixture exists by the likelihood-ratio characterization. Such an event cannot attain the tagged upper bound. ∎

For \(\varepsilon=0\), the situation depends on the number of steps.

* At \(T=1\), the supremum is attained. Give each affected patient one common contribution \(-1/2\) and one protected contribution \(1\). The conditional means are \(k/2\) and \(-k/2\). The event \(x>0\) is simultaneously optimal for every \(k\).
* At \(T\ge2\), the supremum is unattainable for \(0<q<1\). Consider two schedules with exactly one affected note sampled. In the first schedule it participates only at the first step. In the second it participates only at the second step. Attainment requires a unit shift on both schedules. The first optimal event is a nontrivial half-space decision on the first output. The second must be a nontrivial conditional half-space decision on the second output for almost every first output. The positive Gaussian conditional densities prevent these events from agreeing almost everywhere.

For \(q=0\), the value is zero. For \(q=1\), constant aligned protected contributions attain the formula. The same trivial zero case covers \(s=0\) or \(T=0\).

### 2.5. Comparison of sampling units

The following table distinguishes the worst-case experiments.

| Protected unit | Sample notes independently | Sample whole patients |
|---|---|---|
| One note | Bernoulli Gaussian mixture | \(D_1(\varepsilon)\), supremum over patient sizes |
| One patient | Binomial Gaussian mixture with parameter \(r\) | Shift \(rB\), \(B\sim\operatorname{Bern}(q)\) |
| One clinician | Binomial Gaussian mixture with parameter \(s\) | \(D_s(\varepsilon)\), supremum over patient sizes |

For the patient unit, the whole-patient experiment is attained by \(r\) aligned unit notes.

For the clinician unit, independent note sampling is no worse at every \(\varepsilon\ge0\).

**Proof.** In the worst scalar note-sampling experiment, introduce the hidden sampled counts \(K_1,\ldots,K_T\).

Reveal those counts on both sides. The resulting experiment has divergence exactly \(D_s(\varepsilon)\). Forgetting them gives the original note-sampling experiment.

Postprocessing proves the claim. The note-unit comparison follows by setting \(s=1\). ∎

There is also a stronger finite-cap observation. For every fixed \(r\ge1\), the worst patient-sampling experiment permits a data set with exactly one note per affected patient. Its aligned contributions realize the independent note-sampling worst pair. Thus the ordering of worst cases holds at every finite cap too.

The comparison reverses under an exchange of patient and clinician labels when the sampler chooses clinicians instead.

#### The fixed-data interpretation is false

Take one patient with two notes. Their values are \(1\) and \(-1/2\). Remove the clinician responsible for the first note.

Take \(q=1/2\), \(\sigma=1\), \(T=1\), \(\varepsilon=3\).

Write \(\phi_a\) for the density of \(N(a,1)\).

Under patient sampling, the two densities are

\[
P=\tfrac12(\phi_0+\phi_{1/2}),
\qquad
Q=\tfrac12(\phi_0+\phi_{-1/2}).
\]

Under independent note sampling, the first density becomes

\[
P'=\tfrac14(\phi_0+\phi_{-1/2}+\phi_1+\phi_{1/2}).
\]

The second density is still \(Q\).

For patient sampling,

\[
\frac{P(x)}{Q(x)}
\le 1+\exp(x/2-1/8).
\]

The likelihood ratio can exceed \(e^3\) only for \(x>6\). Thus

\[
H_3(P,Q)<e^{-5.5^2/2}<3\cdot10^{-7}.
\]

Reflection gives the same bound for the reverse direction.

For note sampling, use the event \(5\le x\le5.1\). On this interval,

\[
P'(x)\ge \tfrac14e^{4.5}\phi_0(x),
\qquad
Q(x)\le0.55\phi_0(x).
\]

Since \(e^{4.5}/4>22\) and \(e^3<21\), the integrand exceeds \(10\phi_0(x)\). Its integral exceeds \(\phi_0(5.1)>8\cdot10^{-7}\).

This proves the reversed ordering on the same data pair.

My numerical integration gave approximately \(5.87044\cdot10^{-5}\) under note sampling and \(2.00037\cdot10^{-10}\) under patient sampling in the remove direction.

### 2.6. Rényi comparison for the patient unit

Let \(J\sim\operatorname{Bin}(r,q)\) and \(B\sim\operatorname{Bern}(q)\).

For every convex function \(f\) on \([0,r]\),

\[
f(j)\le(1-j/r)f(0)+(j/r)f(r).
\]

Taking expectations gives

\[
J\le_{\mathrm{cx}}rB.
\]

Apply `mixMoment_le_of_convexLE` to the shifts divided by \(\sigma\). This proves the remove-direction Rényi comparison at every real order \(\alpha>1\). Product composition preserves it.

The two-sided worst-case Rényi comparison follows from removal dominance. To see the last step, use the hockey-stick integral identity

\[
\mathbb E_Q[(dP/dQ)^\alpha]-1
=
\alpha(\alpha-1)\int_1^\infty
\left[
t^{\alpha-2}H_{\log t}(P,Q)
+t^{-\alpha-1}H_{\log t}(Q,P)
\right]dt.
\]

The identity follows by integrating the second derivative of \(x^\alpha\) separately on the two sides of \(1\).

For \(t\ge1\), the first coefficient dominates the second. The library's one-direction theorem therefore shows that the remove-direction moment is the larger moment.

A direction-by-direction statement in the reverse direction would be false. `hospital_split_reverse_renyi` in `TwoLevelSplit.lean` gives that reversal for sufficiently small noise.

The one-step approximate-DP comparison also has a different order near zero. It is already covered by `hospitalCurve_unique_crossing`, with \(K=r,h=q,u=1\).

For \(r=2,q=1/2,\sigma=1\), my independent calculations gave

| Quantity | Note sampling | Patient sampling |
|---|---:|---:|
| One-step total variation | 0.353284 | 0.341345 |
| Remove-direction second moment | 6.376719 | 14.399538 |

### 2.7. What is already in the library

| Module | Existing result | Consequence for O2 |
|---|---|---|
| `TwoLevelPatient.lean` | `iSup_twoLevelPatientWorst` | Set \(h=q,u=1\). This gives \(qg_\varepsilon(1/\sigma)\) for one step and one affected patient. |
| `TwoLevelMultiStep.lean` | `isLUB_patientValues_fresh` | Set \(h=q,u=1\). This gives the complete \(s=1\) formula for every \(T\). |
| `TwoLevelMultiStep.lean` | `hockeyStick_publicCoin_adaptiveRun_le` | Use the entire array of patient coins as the public coin. This gives the O2 upper bound. |
| `TwoLevelMultiStep.lean` | `hockeyStick_revealCoin` | Gives equality for the tagged experiment. |
| `TwoLevelMultiStep.lean` | `lt_of_mem_patientValues_fresh` | Already establishes positive-\(\varepsilon\) nonattainment for \(s=1\). |
| `TwoLevelHospital.lean` | `hospital_renyi_lt`, `hospitalCurve_unique_crossing` | Gives the patient-unit comparisons. |
| `TwoLevelSplit.lean` | `patient_split_le`, `patient_split_lt`, `hospital_split_renyi_lt` | Contains more general sampling-rate splits. |
| `TwoLevelReversal.lean` and `TwoLevelThreeCrossings.lean` | Reversals under composition | Prevent extrapolating the one-step patient-unit ordering to arbitrary \(T\). |
| `Nested/TwoMixture.lean` | `TwoMix.hockeyStick_mixStep_le_line` | Gives the exact finite-\(r\), one-step, \(s=1\) worst case. |

The last observation resolves part of the finite-cap question in the scout's note.

For one affected patient and one step, let \(v\) be the patient's sum with the target note and \(v'\) the sum without it. Then

\[
\|v\|\le r,\qquad
\|v'\|\le r-1,\qquad
\|v-v'\|\le1.
\]

After dividing by \(\sigma\), the library's line-pair lemma gives the upper bound corresponding to the two mixtures with sampled means \(r\) and \(r-1\).

For the reverse direction, use the same lemma with the roles interchanged and the common upper norm bound \(r\).

The forward bound is attained by \(r\) positive unit notes. Thus the exact two-sided maximum is the remove divergence of

\[
(1-q)N(0,\sigma^2)+qN(r,\sigma^2)
\]

against

\[
(1-q)N(0,\sigma^2)+qN(r-1,\sigma^2).
\]

This argument concerns \(u=1\). The counterexample in `ClientFirstBound.lean` has additional within-client sampling.

I did not establish the complete finite-\(r\) adaptive supremum for \(T>1\).

### 2.8. Comparison with the cluster-sampling paper

[2007.12674v2, Theorems 5.1 and 5.2](https://arxiv.org/html/2007.12674v2#S5.SS1) analyze simple random sampling of a fixed number of whole clusters. They use a deletion-DP guarantee for an arbitrary base mechanism.

The two bounds depend on the affected cluster size and the minimum or maximum size of the other clusters. For equal cluster sizes they agree.

Theorem 5.3 explicitly connects the loss of amplification to the ability to infer cluster inclusion.

That paper establishes the statistical phenomenon used by O2. It does not give the Gaussian expectation over squared binomial counts for multiple independently sampled clusters.

[2205.01556, §5.1.2](https://arxiv.org/html/2205.01556v1#S5.SS1.SSS2) also considers the case in which participating client identities are disclosed.

The particular contribution of O2 is the interpretation of a second ownership unit spread across independent sampling groups. The existing library already provides the main machinery. The scalar decoding proof makes the remaining extension short.

### 2.9. Independent numerical certificates

I used \(q=0.01,\sigma=1,T=1000,\delta=10^{-5}\) and \(s=1\).

| Experiment | Independently checked result |
|---|---:|
| Independent note sampling | \(1.824<\varepsilon_*<1.829\) |
| Patient sampling, supremum over patient sizes | \(23.391<\varepsilon_*<23.392\) |
| Patient sampling, explicit five-note data | \(\varepsilon_*>20.35\) |

Here \(\varepsilon_*\) is the least epsilon satisfying the specified delta guarantee.

The note's 1.88 is a valid conservative numerical value. It exceeds the true threshold. Its upward rounding grid explains the difference.

#### Certificate for the five-note example

Take one protected note with contribution \((1,0)\). Give the patient four other notes with contribution \((0,1)\) each. Use distinct other clinicians.

The one-step law with the protected clinician is

\[
P=0.99N((0,0),I)+0.01N((1,4),I).
\]

Without the clinician it is

\[
Q=0.99N((0,0),I)+0.01N((0,4),I).
\]

I used a finite measurable partition of the output plane.

* Partition the second coordinate at \(2.5,2.625,\ldots,7\). Include both infinite tails.
* For the lowest second-coordinate bin, discard the first coordinate.
* In the remaining bins, partition the first coordinate at \(-5,-4.875,\ldots,6\). Include both infinite tails.

Each resulting cell has probabilities \(p_i,q_i\).

For each cell, choose an integer \(j_i\) satisfying

\[
e^{j_i/100}q_i\le p_i.
\]

I verified this inequality with outward integer bounds on the exponential and Gaussian probabilities.

Accumulate lower bounds on the \(P\)-probabilities in each loss bin. Use units of \(1/(3\cdot10^9)\).

Compose the histogram 1,000 times by ordinary integer convolution. After each multiplication, round down and discard indices outside \([-1000,4000]\). These operations preserve a lower bound on the probability mass at every retained index.

Let \(a_j\) be the resulting lower probabilities. Then

\[
H_\varepsilon(P^{\otimes1000},Q^{\otimes1000})
\ge
\sum_{j>100\varepsilon}
a_j(1-e^{\varepsilon-j/100}).
\]

For \(\varepsilon=20.35\), the certificate gives the rational lower bound

\[
\frac{33064915112081780790643528725898544}
{3\cdot10^{39}}
>1.1021\cdot10^{-5}.
\]

This proves the claimed separation at a finite patient cap.

#### Certificate for independent note sampling

For one step under centered noise, the likelihood ratio is

\[
L(x)=0.99+0.01e^{x-1/2}.
\]

I bounded its call function

\[
C(t)=\mathbb E_Q[(L-t)_+]
\]

using the grid \(t_j=e^{j/1000}\).

For the upper experiment, use linear interpolation of call values between consecutive grid points. Convexity places this interpolation above the true call function.

For the lower experiment, use affine functions from likelihood-ratio threshold events at intermediate grid points. Each affine function lies below the true call function. At a shared knot use the smaller adjacent affine value. The resulting segment lies below the affine bound for its interval.

The lower calculation enforces nondecreasing slopes by taking successive maxima of upper slope bounds. It sets the final slope to zero and integrates from the right. This can only decrease the resulting lower call function.

The jumps in slope give the discrete \(Q\)-masses. Multiplication by the grid likelihood ratios gives the corresponding \(P\)-masses.

Call-function domination is preserved under independent products. Indeed, conditioning on a likelihood ratio \(Z\ge0\) reduces the product call to \(ZC(t/Z)\). This proves the product comparison by induction.

I truncated the Gaussian integration above eight and charged the missing mass to the upper bound. The convolution uses integer arithmetic with denominator \(10^{15}\). The final missing mass in the upper calculation was \(4117743/10^{15}\). It was charged in full.

The checked inequalities were

\[
\begin{aligned}
H_{1.824}&>1.00233\cdot10^{-5},\\
H_{1.829}&<9.99867\cdot10^{-6}.
\end{aligned}
\]

The library's removal dominance covers the other direction.

For both certificates, normal probabilities use the alternating integrated Gaussian series with explicit remainder bounds. The normalizing constant is enclosed through Machin's identity for \(\pi\). Exponentials use Taylor bounds and integer interval arithmetic.

These are finite computer-assisted proofs. They have not been translated into Lean.

#### Other numerical rows

I independently computed the revealed-count column by repeated nonnegative convolution of the distribution of \(K_t^2\).

| \(s\) | \(\sigma\) | \(T\) | Supremum epsilon |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 3.138671 |
| 1 | 1 | 1000 | 23.391371 |
| 1 | 2 | 1000 | 9.175917 |
| 5 | 2 | 1000 | 23.388737 |
| 20 | 4 | 1000 | 24.160235 |
| 50 | 8 | 1000 | 20.136802 |

The additional rows are **ONLY NUMERIC**.

For the orthogonal five-note construction, a separate floating-point computation with auxiliary-coordinate bins of width \(0.05\) and privacy-loss bins of width \(0.00005\) gave epsilon estimates between 20.642 and 20.692. I used the preceding integer certificate for the formal numerical inequality.

### 2.10. Practitioner rule

Whole-patient sampling can disclose the participation of a clinician's notes through the other notes of those patients.

The standard independent-note Poisson accountant seriously understates that risk in the checked example.

The revealed-count expectation is a valid upper bound at every finite patient size. It is sharp when patient sizes are unrestricted.

For independent note sampling, the ordinary binomial mixture accountant applies to both patients and clinicians under fixed contribution bounds.

The comparison assumes one note per patient and clinician pair. For multiplicities \(a_i\), the relevant conditional count becomes

\[
K_t=\sum_i a_iB_{it}.
\]

The same conditional Gaussian argument applies. The binomial distribution generally changes.

## 3. O3. Averaging notes within patients

### 3.1. Hypotheses

There is one unsampled sum of patient contributions. A clinician has \(s\) notes distributed among exactly \(m\) patients, with \(1\le m\le s\).

A patient can have multiple notes from this clinician. This differs from O2's incidence assumption.

Write \(j_i\ge1\) for the clinician's notes at patient \(i\), with \(\sum_i j_i=s\). Let \(b_i\ge0\) denote the number of remaining notes at that patient.

The clinician is removed. Every common note stays fixed. Patient means are recomputed. An empty patient contributes zero.

The norm is any real norm with a unit vector. Assume \(C>0\). There is no patient note cap in Sections 3.2 and 3.3.

### 3.2. Clipping only the average

Let

\[
g_i=\operatorname{clip}_C\left(
\frac{\sum_{\ell=1}^{j_i+b_i}x_{i\ell}}{j_i+b_i}
\right).
\]

Raw notes have no norm bound.

The exact clinician sensitivity is

\[
\boxed{2mC}.
\]

**Proof.** Both the original and recomputed contributions have norm at most \(C\). Each patient's change has norm at most \(2C\). Sum over the \(m\) affected patients.

Fix a unit vector \(u\). Give patient \(i\) one surviving note \(-Cu\). Give each of the \(j_i\) removed notes value

\[
\frac{j_i+2}{j_i}Cu.
\]

The original mean is \(Cu\). The remaining mean is \(-Cu\). All changes point in the same direction.

The sum changes by exactly \(2mC\). ∎

The phrase about one note per patient means one removed note per patient when \(s=m\). Each patient also needs a surviving note to achieve the diameter \(2C\).

If the removed clinician supplied every note of a patient, that patient's maximum change is \(C\).

The diameter argument is already represented by `sun_silo_sens_isGreatest` and `sun_sum_sens_isGreatest` in `SiloUserNaive.lean`.

[2406.14322v3, Algorithm 2](https://arxiv.org/html/2406.14322v3) averages selected records within each user and then clips the user contribution. Its sampling details differ from this deterministic full-patient query.

### 3.3. Clipping every note first

Let every note have norm at most \(C\). This may be enforced by clipping before averaging.

For integer counts \(m,s\), define

\[
a=\left\lfloor\frac{s}{m}\right\rfloor,
\qquad b=s-ma,\qquad 0\le b<m.
\]

The exact sensitivity is

\[
\boxed{
C\left[
(m-b)\frac{2a}{a+1}
+b\frac{2(a+1)}{a+2}
\right].
}
\]

This value is attained.

It equals \(2msC/(m+s)\) precisely when \(m\mid s\).

#### Complete proof

Fix a patient with \(j\) removed notes and \(k\) surviving notes.

For \(k>0\), write \(u\) and \(v\) for their respective means. Both have norm at most \(C\).

The change of the patient mean is

\[
\frac{ju+kv}{j+k}-v
=\frac{j}{j+k}(u-v).
\]

Therefore

\[
\left\|\frac{ju+kv}{j+k}-v\right\|
\le\frac{2j}{j+k}C
\le\frac{2j}{j+1}C.
\]

For \(k=0\), the change is at most \(C\). Since \(j\ge1\),

\[
C\le\frac{2j}{j+1}C.
\]

For every \(j\), equality is obtained with \(j\) copies of \(Cu\) and one surviving copy of \(-Cu\), where \(u\) is a unit vector.

It remains to maximize

\[
\sum_{i=1}^m f(j_i),
\qquad
f(j)=\frac{2j}{j+1}.
\]

The following elementary identity handles the integer optimization:

\[
f(a)+\frac{2(j-a)}{(a+1)(a+2)}-f(j)
=
\frac{2(j-a)(j-a-1)}
{(a+1)(a+2)(j+1)}.
\]

For integer \(j\), the right side is nonnegative. Equality occurs precisely at \(j=a\) or \(j=a+1\).

Sum the inequality over the patients. Because \(\sum_i(j_i-a)=b\),

\[
\sum_i f(j_i)
\le mf(a)+\frac{2b}{(a+1)(a+2)}
=(m-b)f(a)+bf(a+1).
\]

Choose \(m-b\) patients with \(a\) removed notes and \(b\) patients with \(a+1\) removed notes. Give every patient the antipodal construction above in the same direction.

This attains the maximum.

Finally, subtract the maximum from the proposed harmonic expression. Direct algebra gives

\[
\frac{2ms}{m+s}
-\left((m-b)f(a)+bf(a+1)\right)
=
\frac{2b(m-b)}
{(a+1)(a+2)(m+s)}.
\]

The difference is zero exactly when \(b=0\). ∎

#### Counterexample to exactness

Take \(m=2,s=3,C=1\).

The only possible count split is \(1,2\), up to permutation.

The exact sensitivity is

\[
1+\frac43=\frac73.
\]

The proposed expression gives \(12/5\), which is strictly greater.

The harmonic expression is therefore not even the least upper bound for this fixed integer pair.

For the scout's example \(m=5,s=20\), the harmonic expression is exact. It gives \(8C\).

### 3.4. Zero-out

Keep each patient's original denominator. Replace the protected clinician's note vectors by zero.

For patient \(i\), the change is bounded by

\[
\frac{j_i}{j_i+b_i}C\le C.
\]

Thus the exact global maximum is \(mC\). It is attained by giving every affected patient only notes from the protected clinician. Give all these notes the same unit direction and norm \(C\).

If every affected patient must retain another nonzero note slot, this particular equality construction is excluded. The per-patient upper bound becomes \(j_i C/(j_i+1)\).

### 3.5. Fixed divisor

Suppose each patient already has at most \(r\) notes. Every note has norm at most \(C\). Define

\[
g_p=\frac1r\sum_{e:p(e)=p}x_e.
\]

Here \(r\) is fixed publicly. There is no membership change among surviving notes.

The sharp add/remove sensitivities are

\[
\Delta_{\rm note}=\frac Cr,\qquad
\Delta_{\rm patient}=C,\qquad
\Delta_{\rm clinician}=\frac{sC}{r}.
\]

All follow by the triangle inequality. Aligned vectors attain equality whenever the relevant counts are available.

If a preprocessing rule selects the first \(r\) patient notes and runs again after clinician removal, the clinician bound can fail.

For \(r=s=1\), let the first note be \(+C\) from the protected clinician. The next note is \(-C\) from another clinician. Removing the first makes the second eligible. The change is \(2C\).

The fixed-divisor result therefore needs either a raw-count promise or a fixed selected membership.

### 3.6. Prior art and practitioner rule

[2206.03617v2, §3.2](https://arxiv.org/html/2206.03617v2#S3.SS2) explicitly clips individual gradients and averages them by subject. Its hierarchical averaging algorithm supplies a close precedent for the query.

[2308.12210v3](https://arxiv.org/html/2308.12210v3) addresses users distributed across silos. Its baseline analysis motivates the same issue with clipping whole updates. The library has already formalized the diameter effect for that setting.

I found no source giving the exact balanced integer formula for removal of an overlapping clinician.

For a training system with bounded notes, clipping before averaging reduces clinician sensitivity. A fixed public divisor can reduce it further when membership stays fixed.

For the example \(r=8,m=5,s=20\), the three sensitivities are \(10C,8C,2.5C\).

These are sensitivities of a sum of patient contributions. A further data-dependent normalization requires additional analysis.

## 4. O4. Sequential patient and clinician caps

### 4.1. Exact statement

Assume positive integer capacities \(r,s\).

Each note has a patient, a clinician, a unique identifier and a vector of norm at most \(C\).

Fix an ordering of note identifiers that survives deletion.

The algorithm performs two passes.

1. For each patient, retain its first \(r\) notes.
2. Within the resulting set, retain the first \(s\) notes for each clinician.

Release the sum of the selected vectors.

The neighboring data set removes all original notes of one owner. Both passes are recomputed.

Write \(N\) for the number of raw notes of the removed clinician.

The exact worst-case sensitivities are

\[
\boxed{\Delta_P=2rC}
\]

and

\[
\boxed{\Delta_D=(\min(N,s)+2N)C}.
\]

The second formula reduces to the scout's expression when \(N\ge s\).

### 4.2. Ordered-prefix lemma

For a finite ordered set \(A\), write \(T_k(A)\) for its first \(k\) elements, or all elements when \(|A|<k\).

If \(A\subseteq B\), then

\[
T_k(B)\cap A\subseteq T_k(A).
\]

Indeed, an element among the first \(k\) members of \(B\) cannot have more predecessors in \(A\) than it had in \(B\).

Consequently,

\[
|T_k(B)\setminus T_k(A)|\le |B\setminus A|.
\]

The reverse difference has cardinality at most the same amount. This follows from \(|T_k(A)|\le |T_k(B)|\).

These statements also hold after summation over separate owner classes.

### 4.3. Patient removal

After the first pass, deleting a patient removes at most \(r\) notes. The initial segments of every other patient remain unchanged.

Apply the ordered-prefix lemma separately to each clinician's second pass.

At most \(r\) selected notes disappear. At most \(r\) previously unselected notes enter.

Thus the symmetric difference has size at most \(2r\). The triangle inequality gives \(2rC\).

For equality, give the target patient \(r\) early notes, each from a different clinician.

Give every such clinician \(s\) later notes, each from a distinct fresh patient.

The first pass retains all these notes. Before deletion, each clinician selects its target note and \(s-1\) later notes. After deletion, each selects all \(s\) later notes.

Give the disappearing notes value \(Cu\) and the entering notes value \(-Cu\), where \(\|u\|=1\).

The change is exactly \(2rC\). ∎

### 4.4. Clinician removal

Let \(a\) be the number of notes from the protected clinician surviving the first pass. Then \(a\le N\).

For each patient, deletion of that clinician's notes can admit at most as many new notes as the number of deleted first-pass notes at that patient.

Every surviving first-pass note from another clinician remains eligible. This follows from the ordered-prefix lemma.

Thus, after the first pass, at most \(a\) new notes from other clinicians enter.

The protected clinician loses exactly \(\min(a,s)\) selected notes.

For every other clinician, the second pass processes its former eligible set together with additional notes. Each additional note can cause at most one new selection and one displacement.

Therefore the symmetric difference is bounded by

\[
\min(a,s)+2a
\le\min(N,s)+2N.
\]

Multiplication by \(C\) gives the sensitivity upper bound.

For equality, take \(N\) different patients \(p_i\).

1. Give each \(p_i\) an early note from the protected clinician \(v\).
2. Give each \(p_i\) another \(r-1\) notes from fresh clinicians.
3. Give each \(p_i\) one further note from a fresh clinician \(d_i\).
4. Give each \(d_i\) exactly \(s\) later notes from fresh patients.

Before deletion, the third group is excluded by the patient cap. Each \(d_i\) selects its \(s\) later notes.

After deletion, the third group becomes eligible. Each \(d_i\) selects its newly eligible note and displaces one later note.

Exactly \(\min(N,s)\) selected notes from \(v\) disappear. Exactly \(N\) notes enter. Exactly \(N\) other notes are displaced.

Give the disappearing and displaced notes value \(Cu\). Give the entering notes value \(-Cu\).

The norm of the change is exactly

\[
(\min(N,s)+2N)C.
\]

This construction works for every \(r,s\ge1\), including \(N<s\). ∎

### 4.5. Consequences for training

Reversing the order of the two passes exchanges the protected roles.

The owner class capped first has a finite add/remove sensitivity controlled by its cap. The class capped second has unbounded sensitivity when its raw count is unrestricted.

Under zero-out with a fixed selected set, the corresponding upper bounds are \(rC\) and \(sC\). Under arbitrary replacement of selected vectors, the elementary bounds are \(2rC\) and \(2sC\).

The distinction is operationally important. A preprocessing pipeline can produce an output satisfying both degree caps while having unbounded clinician sensitivity under deletion.

### 4.6. Prior art

[2511.20125, §4.2](https://arxiv.org/html/2511.20125v1#S4.SS2) analyzes a related simultaneous initial-segment intersection. Its cycle example demonstrates linear instability under node addition.

[2507.23432, Algorithm 1](https://arxiv.org/html/2507.23432v1#S2) uses distributed proposals. A hyperedge enters when all its owners propose it. Its inclusion procedure differs from the two sequential truncations here.

I checked [2512.03238v2, §7.2](https://arxiv.org/html/2512.03238v2#S7.SS2). It discusses preprocessing for contribution bounding, multi-attribution greedy selection and distributed selection. I did not find a deletion-stability theorem for these ordered two-pass caps.

The general warning about unstable preprocessing is known. The exact constants, their attainability and the distinction between the two orders are the contribution I did not find elsewhere.

## 5. O5. The cost of near-maximum selection

### 5.1. Precise model

Use a bipartite graph with patients on one side and clinicians on the other. Both capacities are one.

A selector may return a random matching. Write \(x_e(G)\) for its probability of including edge \(e\).

Alternatively, allow a fractional matching directly. Assume

\[
x_e(G)\ge0,\qquad
\sum_{e\ni v}x_e(G)\le1
\]

at each vertex.

Extend the vector by zero on absent edges.

Assume on every graph that

\[
\sum_e x_e(G)\ge(1-\eta)\nu(G),
\]

where \(\nu(G)\) is the maximum matching cardinality.

Measure sensitivity by

\[
\sum_e |x_e(G)-x_e(G-p)|.
\]

No assumption about shared random seeds is needed. There is no prescribed tie rule.

### 5.2. Stronger theorem

For every positive integer \(n\) and \(0\le n\eta\le1/2\), some graph with maximum degree two has a patient removal of cost at least

\[
\boxed{n-(2n-1)n\eta}.
\]

When \(n=1/(4\eta)\) is a positive integer, this becomes

\[
\boxed{\frac1{8\eta}+\frac14}.
\]

The scout's lower bound follows immediately.

### 5.3. Complete proof, including fractional selectors

Take a path of \(2n\) edges \(e_1,\ldots,e_{2n}\). Both endpoints are patients.

Call the marginal vectors on the full path, the left-deleted path and the right-deleted path \(x,y,z\), respectively.

Every path has maximum matching size \(n\).

Set \(a=n\eta\).

On the left-deleted path, \(y_1=0\).

Fix an even-indexed edge \(e_{2i}\). Remove this coordinate temporarily from the sum.

The remaining edges to its left can be paired into \(i-1\) adjacent pairs. The remaining edges to its right can be paired into \(n-i\) adjacent pairs.

Each pair has total fractional weight at most one. Hence

\[
\sum_{j\ne2i}y_j\le n-1.
\]

Since \(\sum_jy_j\ge n-a\),

\[
y_{2i}\ge1-a.
\]

Every surviving odd-indexed edge is adjacent to an even-indexed edge. Its weight is at most \(a\).

By reflection, the right-deleted path satisfies

\[
z_{2i-1}\ge1-a,\qquad z_{2i}\le a,\qquad z_{2n}=0.
\]

The two endpoint coordinates therefore contribute at least \(1-a\) each to \(\|y-z\|_1\).

Each of the other \(2n-2\) coordinates contributes at least \(1-2a\).

Thus

\[
\begin{aligned}
\|y-z\|_1
&\ge 2(1-a)+(2n-2)(1-2a)\\
&=2n-2(2n-1)a.
\end{aligned}
\]

The triangle inequality gives

\[
\max\{\|x-y\|_1,\|x-z\|_1\}
\ge n-(2n-1)a.
\]

Substitute \(a=n\eta\). ∎

This proof only uses linear capacity inequalities. It avoids any need to decompose a fractional matching into a distribution over integral matchings.

### 5.4. Integer restrictions and sharpness

For \(0<\eta\le1/2\), the original \(1/(8\eta)\) lower bound also holds without the divisibility requirement.

Choose a positive integer \(n\) nearest to \(1/(4\eta)\). Then \(n\eta\le1/2\), and

\[
n-(2n-1)n\eta
=
\frac1{8\eta}
-2\eta\left(n-\frac1{4\eta}\right)^2
+n\eta
\ge\frac1{8\eta}.
\]

For \(\eta=0\), let \(n\) grow arbitrarily. The lower bound is \(n\).

The stronger expression is sharp for the three particular paths used in the proof.

To see this, let the left-deleted vector assign \(1-a\) to even edges and \(a\) to its surviving odd edges. Let the right-deleted vector be its reflection. Each has total weight \(n-a\).

Take the midpoint of these two vectors on the full path. It is feasible and has total weight \(n-a\). Each distance to the midpoint is exactly \(n-(2n-1)a\).

These marginal vectors can also be realized by random matchings. On the left-deleted path, mix the even matching with probability \(1-a\) and the surviving odd matching with probability \(a\). Use reflection on the right. Use their equal mixture on the full path.

This proves sharpness for the three-instance comparison. It does not establish a matching global upper bound for selectors on all graphs.

The unrestricted phrase “any \(\eta\)” needs a range. At \(\eta=1\), the empty selector is a counterexample to a positive lower bound.

### 5.5. Prior art

The relevant earlier result is [2009.04556, Theorem 4.3](https://arxiv.org/html/2009.04556v1#S4.Thmtheorem3), dated 9 September 2020.

It proves an \(\Omega(1/\epsilon)\) sensitivity lower bound for randomized near-maximum matching algorithms. Its construction uses an even cycle with two disjoint optimal matchings. Deleting an edge forces a particular optimum.

The proof already uses the central observation that small expected approximation loss forces high probability on optimal matchings.

The transfer to O5 takes three steps.

1. Use the even-length path with patient endpoints.
2. Compare the two endpoint deletions. Each leaves a different unique optimum.
3. Apply the triangle inequality to the marginal vectors.

The fractional argument in Section 5.3 gives a direct extension and improves the constant.

[2511.16918, §6](https://arxiv.org/html/2511.16918v1#S6) gives a lower bound on the parameter required by its Gibbs-distribution construction. That result concerns the particular sampling algorithm.

The 2020 theorem is the decisive prior-art finding for O5.

### 5.6. Practitioner rule

Near-maximum utilization is incompatible with uniformly small marginal selection changes in this model as \(\eta\) tends to zero.

This limits a privacy proof that relies on stable selection probabilities.

The theorem concerns selection. A direct privacy analysis of a noisy statistic may still succeed. O1 gives an example of a statistic that remains stable despite many changed selections.

## 6. Independent tests

All four scripts are in `scratch/night9/codex_s9_units/`. I ran them against the actual mathematical models. All completed successfully.

| Script | Independent checks | Result |
|---|---|---|
| `check.py` | 466,560 nested greedy comparisons, with repeated notes and unequal capacities | All bounds passed |
| `check.py` | 103,680 signed comparisons | Sharp clinician ratio two reached |
| `check.py` | 64 parameter triples for the general clinician sharpness construction | Both endpoints attained |
| `check.py` | 65,536 crossing comparisons and explicit trees through depth ten | All counting inequalities passed |
| `check.py` | 73,728 sequential-cap comparisons | Both upper bounds passed |
| `check.py` | 192 sequential-cap sharpness instances | Equality throughout |
| `check.py` | Exact rational note means and 9,948 positive count compositions | Balanced integer formula passed |
| `check.py` | Linear programs for the three O5 paths, \(1\le n\le12\), at zero error and \(1/(4n)\) | Exact stronger expression reproduced numerically |
| `sampling_checks.py` | 54 small sampling laws by enumeration of complete masks | Agreed with squared-count convolution |
| `sampling_checks.py` | Gaussian integration, fixed-data reversal, revealed-count calculations and auxiliary-coordinate discretization | Passed |
| `certificate.py` | Five-note example using rational bounds and integer convolution | \(\varepsilon_*>20.35\) |
| `note_bounds.py` | Discrete upper and lower experiments for note sampling, interval evaluation of the revealed-count formula | \(1.824<\varepsilon_*<1.829\) and \(23.391<\varepsilon_*<23.392\) |

For the nested exhaustive check, I used every ordered sequence of five notes over two patients and three clinicians. Two clinicians share one hospital. The third belongs to another hospital.

The capacities ranged over \(r,s\in\{1,2\}\) and \(h\in\{1,2,3\}\).

I checked every prefix of each ordered sequence. This covers arbitrary nonincreasing nonnegative weights through the identity

\[
\sum_{i=1}^n w_i d_i
=
\sum_{i=1}^n (w_i-w_{i+1})
\sum_{j=1}^i d_j,
\qquad w_{n+1}=0,
\]

where \(d_i\) is the difference in the acceptance indicators.

The crossing tree results were

| Notes | Difference with patient minus without |
|---:|---:|
| 1 | 1 |
| 3 | −1 |
| 7 | 3 |
| 15 | −5 |
| 31 | 11 |
| 63 | −21 |
| 127 | 43 |
| 255 | −85 |
| 511 | 171 |
| 1023 | −341 |
| 2047 | 683 |

For O3, I enumerated scalar sums of bounded removed and surviving notes for removed counts through nine. I allowed empty survivor sets. For the allocation test, I enumerated positive compositions through total count fifteen and at most six patients.

For O5, the linear programs minimized the larger of the two endpoint-removal distances, subject to all fractional capacity and approximation constraints. At \(\eta=1/(4n)\), the optimum was \(n/2+1/4\) throughout the tested range.

The finite calculations support the mathematical proofs. The general proofs do not rely on exhaustive search.

## 7. Lean proof ranking

| Rank | Target | Training importance | Collision risk | Estimated additional Lean lines |
|---:|---|---|---|---:|
| 1 | O1 nested greedy theorem, including signed clinician sharpness | High for overlapping clinical ownership | Medium | 350 to 650 |
| 2 | O3 exact integer sensitivity of clipped patient means | High for practical user-level training | Low to medium | 120 to 250 |
| 3 | O2 multiple affected patients, scalar decoding and exact supremum | High for privacy accounting | Medium to high | 250 to 500 |
| 4 | O4 ordered truncation, sharp constants | High for preprocessing audits | Medium | 180 to 350 |
| 5 | O1 crossing instability | Medium to high | Medium | 70 to 150 for a concrete witness, 250 to 450 for an infinite family |
| 6 | O5 fractional lower bound | Medium | Very high | 100 to 200 |

The estimates assume reuse of the existing library and mathlib. I did not compile a Lean implementation.

I would select ranks one through five for formalization. My choice reflects the combination of clinical relevance, scope of existing results and proof length.

### 7.1. Rank 1. Nested greedy caps

The shortest reusable statement is the simultaneous marginal-capacity theorem from Section 1.2.

Use arbitrary natural-valued capacity functions. Represent a nested note by a patient, a clinician and a nonnegative real weight. Compute the hospital from the clinician.

Take the input as an already ordered list. Require that weights are nonincreasing and bounded above by \(M\). This avoids formalizing sorting and identifiers within the main theorem.

Define `greedySum` recursively. An accepted note decreases the three relevant capacities. A rejected note leaves all capacities unchanged.

Prove simultaneously, for every suffix and all capacities,

\[
\begin{aligned}
0&\le G(A+\mathbf1_p,B,J)-G(A,B,J)\le M,\\
0&\le G(A,B,J+\mathbf1_H)-G(A,B,J)\le M,\\
0&\le G(A,B+\mathbf1_d,J+\mathbf1_{b(d)})-G(A,B,J)\le M.
\end{aligned}
\]

One additional auxiliary lemma suffices.

If \(J(H)=0\), changing the remaining capacities of clinicians mapped to \(H\) leaves the result unchanged.

Its proof is list induction. Every note in that hospital fails its hospital-capacity test. Every other note uses a clinician whose capacity is unchanged.

The complete induction for the three displayed inequalities is in Section 1.2. Implement the first-difference argument by induction on the list head. When both executions make the same decision, the induction hypothesis applies to the tail. When their decisions differ, the tail bound uses the head's weight as its upper weight bound.

Next prove

\[
\left|G(A,B+\mathbf1_d,J)-G(A,B,J)\right|\le M.
\]

The two intermediate suffix comparisons in Lemma D prove this directly.

Finally prove that setting an owner's capacity to zero equals filtering out its notes. Telescope each unit increment. Apply the signed subtraction argument.

A concrete four-note example establishes the nonmonotone clinician behavior and the signed factor two. The general sharpness construction of Section 1.3 can be stated separately.

### 7.2. Rank 2. Integer bound for averaging

Use a split statement. The first theorem works in an arbitrary real normed vector space. The second theorem is an arithmetic inequality.

**Vector theorem.** Let \(j\ge1\), \(k\ge0\) be natural numbers. Let \(u,v\) be vectors with norms at most \(C\), where \(C\ge0\).

Define

\[
A=\frac{ju+kv}{j+k},\qquad
B=\begin{cases}
v&k>0,\\
0&k=0.
\end{cases}
\]

Then

\[
\|A-B\|\le\frac{2j}{j+1}C.
\]

The proof is exactly the two cases in Section 3.3. Taking \(k=1,v=-u,\|u\|=C\) proves equality.

**Integer theorem.** Let \(m\ge1\), \(a\ge1\), \(0\le b<m\). Let \(j:\operatorname{Fin}(m)\to\mathbb N\) satisfy \(1\le j_i\) and

\[
\sum_i j_i=ma+b.
\]

Then

\[
\sum_i\frac{2j_i}{j_i+1}
\le
(m-b)\frac{2a}{a+1}
+b\frac{2(a+1)}{a+2}.
\]

Equality holds exactly when every \(j_i\) belongs to \(\{a,a+1\}\).

The proof uses the pointwise rational identity in Section 3.3. Nonnegativity of \((j-a)(j-a-1)\) follows by the integer cases \(j\le a\) and \(a+1\le j\).

The equality criterion follows because every summand of the gap is nonnegative.

To produce an equality witness, choose \(j_i=a+1\) on the first \(b\) indices and \(a\) elsewhere.

The final arithmetic corollary is the displayed difference between the harmonic expression and the exact maximum. It uses only positive denominators and polynomial normalization.

This formulation avoids calculus, Jensen's inequality and a separate discrete optimization framework.

### 7.3. Rank 3. Multiple affected patients

A short abstraction isolates the new content.

Let \(T,s\) be positive natural numbers. Let \(\pi\) be a probability law on the finite set

\[
\{0,\ldots,s\}^{T}.
\]

For \(k\) in this set, let \(P_k\) and \(Q_k\) be the product Gaussian measures with means \(k\) and zero and coordinate variance \(\sigma^2>0\).

Define

\[
B_\pi(\varepsilon)=
\sum_k\pi(k)H_\varepsilon(P_k,Q_k).
\]

For natural \(M\), define two scalar transcript mixtures

\[
P^{(M)}=\sum_k\pi(k)N((M+1)k,\sigma^2I),
\qquad
Q^{(M)}=\sum_k\pi(k)N(Mk,\sigma^2I).
\]

The recommended statement is

\[
\sup_{M\in\mathbb N}
H_\varepsilon(P^{(M)},Q^{(M)})
=B_\pi(\varepsilon).
\]

The reverse-direction equality also holds.

**Complete proof.** Revealing \(k\) gives the upper bound by `hockeyStick_revealCoin`. Translation by \(-Mk\) reduces each conditional pair to \(P_k,Q_k\).

For the lower bound, take \(M>2s\). Decode each coordinate by rounding to the nearest count, as in Section 2.3.

The decoding error is at most

\[
2T\Phi(-(M/2-s)/\sigma).
\]

A still simpler elementary bound follows from the Gaussian second moment and the union bound:

\[
a_M\le\frac{T\sigma^2}{(M/2-s)^2}.
\]

For every \(k\), choose an optimal measurable event \(A_k\) for the Gaussian pair. `exists_hockeyStick_eq` supplies this event.

Take the union over \(k\) of the event that the decoder returns \(k\) and that the translated output belongs to \(A_k\).

The loss in the first probability is at most \(a_M\). The increase in the second probability is at most \(a_M\). Hence the hidden divergence is at least

\[
B_\pi(\varepsilon)-(1+e^\varepsilon)a_M.
\]

The error tends to zero. The claimed least upper bound follows. ∎

A separate corollary identifies the conditional divergence using `isoGaussian_approx_iff` and \(\|k\|_2=\sqrt{\sum_tk_t^2}\).

For the clinical application, take \(\pi\) to be the product of binomial count laws. The upper bound for arbitrary adaptive contributions follows from `hockeyStick_publicCoin_adaptiveRun_le` with the Gaussian dominating pair in each step.

This avoids rebuilding the scalar Gaussian composition theory.

### 7.4. Rank 4. Sequential caps

The reusable theorem concerns finite initial segments and symmetric differences.

Use a finite set of unique note identifiers with a fixed linear order. Let \(P_r\) and \(D_s\) select initial segments separately within patient and clinician classes.

Define \(S(E)=D_s(P_r(E))\).

The main statements are

\[
|S(E)\triangle S(E-p)|\le2r
\]

and

\[
|S(E)\triangle S(E-d)|
\le \min(N,s)+2N,
\]

where \(N=|\{e\in E:d(e)=d\}|\).

The prefix lemma and both complete proofs appear in Sections 4.2 through 4.4.

A generic norm corollary is

\[
\left\|\sum_{e\in A}x_e-\sum_{e\in B}x_e\right\|
\le C|A\triangle B|.
\]

Cancel the common terms. Apply the triangle inequality to each finite difference sum. Use \(\|x_e\|\le C\).

For sharpness, work with real weights in \(\{-1,1\}\).

The most useful unboundedness specialization sets \(r=s=1\). For each \(N\ge1\), use exactly \(3N\) notes:

* \(N\) target-clinician notes at distinct patients.
* \(N\) later notes pairing those patients with distinct other clinicians.
* \(N\) final notes pairing fresh patients with those other clinicians.

The selected-set difference is \(2N+1\). Its scalar sum difference also equals \(2N+1\) with the signs from Section 4.4.

This gives the unlimited clinician-sensitivity result with very little arithmetic.

### 7.5. Rank 5. Crossing counterexample

For a short concrete witness, a seven-note instance suffices.

All weights and capacities are one. Process the following rows in exactly this order.

| Identifier | Patient | Clinician | Hospital |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 1 | 0 | 1 |
| 3 | 2 | 1 | 0 |
| 4 | 1 | 2 | 2 |
| 5 | 3 | 3 | 1 |
| 6 | 2 | 4 | 3 |
| 7 | 4 | 1 | 4 |

The execution with patient zero accepts notes \(1,4,5,6,7\). Its sum is five.

The execution without patient zero accepts notes \(2,3\). Its sum is two.

Thus the change is three, exceeding the unit patient cap.

For an unbounded family, use the alternating tree in Section 1.5.

An alternative short inductive construction starts with one accepted root. Attaching a child and two grandchildren at a free even-depth leaf changes the two acceptance counts by \(2\) and \(1\), respectively.

Fresh labels guarantee no interaction with existing notes. Induction gives \(1+3k\) total notes and difference \(1+k\).

This proves unboundedness with an affine formula.

## 8. Reading and verification record

### 8.1. Local material read

I read the complete `scan9_overlapping_units.md` research note.

I read all six supplied Python scripts in `scratch/night9/overlapping_units/`:

* `greedy.py`
* `signed.py`
* `sampling.py`
* `finite_r.py`
* `mean.py`
* `cap_order.py`

I also read `greedy.out`.

I read README Sections 3.1 through 3.10. I checked the requested verdict examples in `codex_scan8_fresh_check.md`, Section 3.1, and `codex_scan8_infer_check.md`, Sections 2.1 and 2.3.

I read relevant module introductions, theorem statements and selected proof bodies in the following modules.

* `Sampling/TwoLevelPatient.lean`
* `Sampling/TwoLevelHospital.lean`
* `Sampling/TwoLevelMultiStep.lean`
* `Sampling/TwoLevelReversal.lean`
* `Sampling/TwoLevelThreeCrossings.lean`
* `Sampling/TwoLevelSplit.lean`
* `Sampling/ConvexOrder.lean`
* `Sampling/SiloUserNaive.lean`
* `Sampling/ClientFirstBound.lean`
* `Sampling/RealizedDivisor.lean`
* `OneDirection/PatientSGD.lean`
* `OneDirection/ProfileSGD.lean`
* `OneDirection/GroupStep.lean`
* `OneDirection/RandomShift.lean`
* `Nested/TwoMixture.lean`
* `Nested/NotTight.lean`
* `Core/GaussianComposition.lean`
* `Core/GaussianTight.lean`
* `MultiAttribution/Defs.lean`
* `Auditing/OverlappingUnits.lean`

I did not audit every proof body in these modules. I did not read every module in the repository.

### 8.2. External material read directly

The following are the primary texts I used. The reading scope identifies the portions checked.

| Source | Date of version | Reading scope |
|---|---|---|
| [2611.33672v1](https://arxiv.org/html/2611.33672v1) | 25 Nov 2026 | Abstract, model and hypergraph footnote, projections, prior-work discussion, Algorithm 3, Theorem 4.2, Corollary 4.3 and alternating-path proof |
| [2611.38585v1](https://arxiv.org/html/2611.38585v1) | 28 Nov 2026 | Abstract, related work, signed projection, Theorem 4, Appendix A's monotonicity argument and hypergraph limitation |
| [2503.03622v1](https://arxiv.org/html/2503.03622v1) | 5 Mar 2025 | Adjacencies, fixed graph, node deletion, contribution bounding, ILP comparison and open questions |
| [2403.04630v2](https://arxiv.org/html/2403.04630v2) | 5 Nov 2025 | Projection definitions, stability discussion and alternating lower-bound construction |
| [2511.20125v1](https://arxiv.org/html/2511.20125v1) | 25 Nov 2025 | Section 4.2, Algorithm 2 and instability example |
| [2507.23432v1](https://arxiv.org/html/2507.23432v1) | 31 Jul 2025 | Problem formulation and distributed contribution-bounding algorithm |
| [2512.03238v2](https://arxiv.org/html/2512.03238v2) | 9 Jul 2026 | Section 7.2 and surrounding privacy-unit discussion. I also checked the corresponding v1 section. |
| [2007.12674v2](https://arxiv.org/html/2007.12674v2) | 21 Jun 2023 | Section 5, Theorems 5.1 through 5.3, their displayed bounds and the related discussion in Section 6 |
| [2205.01556v1](https://arxiv.org/html/2205.01556v1) | 3 May 2022 | Sampling model and Section 5.1.2, including Theorem 5.2 |
| [2401.10294v2](https://arxiv.org/html/2401.10294v2) | 13 Mar 2024 | Theorem 3.1 and proof setup. I also checked v1's Poisson theorem and tightness example. |
| [2403.04867v3](https://arxiv.org/html/2403.04867v3) | 31 Oct 2024 | Theorem 3.8, Gaussian mixture formula and relevant binomial weights |
| [2406.14322v3](https://arxiv.org/html/2406.14322v3) | 16 Aug 2024 | Algorithm 2 and user-wise averaging and clipping description |
| [2206.03617v2](https://arxiv.org/html/2206.03617v2) | 15 Jun 2023 | Section 3.2 and hierarchical gradient averaging algorithm |
| [2308.12210v3](https://arxiv.org/html/2308.12210v3) | 16 Jun 2024 | Whole-silo sensitivity discussion and per-user clipping distinction |
| [2009.04556v1](https://arxiv.org/html/2009.04556v1) | 9 Sep 2020 | Abstract, Section 4.3, Theorem 4.3 and its cycle construction |
| [2511.16918v1](https://arxiv.org/html/2511.16918v1) | 21 Nov 2025 | Abstract, sensitivity definition, prior-work discussion and Section 6's lower-bound statement |

I checked the abstract of [1904.10210](https://arxiv.org/abs/1904.10210), dated 23 April 2019. I also checked the abstract of [2503.19268v2](https://arxiv.org/abs/2503.19268), dated 24 April 2025, and located its hypergraph discussion in the HTML contents. I did not verify its detailed hypergraph theorem.

### 8.3. Citation and literature searches

I searched for node-private graph and hypergraph projections, weighted Lipschitz extensions, greedy truncation, hierarchical matching, stable contribution bounding, matching sensitivity, cluster participation, group sampling, hierarchical gradient averaging and overlapping privacy units.

I checked citation metadata through OpenAlex and Semantic Scholar.

For 2611.33672, both services returned two citing works. One was 2611.38585. For 2611.38585, both returned zero citing works.

OpenAlex returned seven citing records for 2503.03622 and one for 2507.23432. I checked the titles for relevance. The Semantic Scholar request for 2503.03622 returned a rate-limit error.

These searches do not establish priority. In particular, the two November papers have existed for about one month.

### 8.4. Not read

* eprint.iacr.org — not read.
* OpenReview — not read.
* Project Euclid — not read.
* *Node-Private Learning from Multi-Attribution Data via Stable Contribution Bounding* — underlying submission not read. I saw indexed descriptive text.
* The full 2016 graph degree-distribution paper — not read. The publisher page was unavailable.
* The full 2022 *Shifted Inverse* paper — not read. The publisher page was unavailable.
* The full hierarchical b-matching paper — not read.
* The full hypergraph privacy-wrapper proof in 2503.19268 — not read.
* The separate external formalization repositories and the two modules mentioned at the end of the scout's note — not read.
* Hybrid-PDP 2611.40750 — not read.
* Publisher PDFs, supplementary PDFs and blocked-source copies — not read.

### 8.5. Workspace verification

I created and ran only the four retained verification scripts inside the authorized scratch directory.

I used an existing local Python environment containing NumPy and SciPy. I used Python's exact fractions and integer arithmetic for the numerical certificates.

I did not run `lake build`. I did not edit Lean sources, research notes, README files or existing review reports. I did not save any paper or downloaded source to disk. No process termination command was used.