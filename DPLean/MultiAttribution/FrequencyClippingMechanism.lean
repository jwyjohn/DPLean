import DPLean.Renyi.Basic
import DPLean.Allocation.Defs
import DPLean.MultiAttribution.FrequencyClipping

/-!
# Frequency clipping with one released Gaussian update

**Reading of the source (not in Lean).** Corollary 4.1 of arXiv 2506.08347v3 has no sensitivity hypothesis.
For one released update with σ = 1/2, K = 5, k_neg = 4 and sampling rates 1 (smaller graph) and 10000/10005
(larger graph), the inequality as printed fails at order 2. This is for two readings: the tuple frequencies are
computed in the sampled batch, and the degree cap does not change a graph with all degrees at most K. Theorem 4.2
assumes a sensitivity bound and is not affected. We have no violation at the sampling rate of the experiments.

**Scope of that reading (not in Lean).** The source is *Differentially Private Relational Learning with
Entity-level Privacy Guarantees*, version of 3 February 2026. The statement about experiments refers to
the settings in Section 5.1, including K = 5 and rate 10⁻⁵. The example uses the default K, k_neg, C and σ
of that section. The graph and sampling rates differ. Algorithm 3 writes the updated parameter with index
`t+1` and returns the parameter with index `T`. We count one update that reaches the observer.

## Modelling choices

| Item | Construction in Lean | Interpretation of the source (not in Lean) |
|---|---|---|
| Adjacency | `starAdjacency` removes the centre `none` and its incident positive edges. | Definition 3.1 applies to input graphs before sampling. |
| Graph | `r` edges from the centre to distinct nodes, each followed by one matching edge, `d` disjoint padding edges and `n` isolated nodes. | Reading: the cap leaves graphs within the degree limit unchanged. For the literal sampler of the cited work see the numerical paragraph. |
| Positive sample | `edgeWeight` uses `poissonSampler` independently on each edge. | Algorithm 3 uses the expected batch size divided by the number of retained edges. |
| Negative sample | Uniform injection of all slots into all nodes, independent of the positive sample. `uniformRestriction` proves uniformity on selected slots. | Algorithm 2 pairs the draw with a random positive endpoint. This choice does not change the node set or the fixed gradients. |
| Gradients | One real coordinate. The edges at the centre have gradient +1, their matching edges −1, padding 0. | The loss is an input. No restriction to the experimental loss is assumed. Both gradient functions agree under the inclusion of the nodes (by definition, not stated as a theorem). |
| Clipping | `algorithmOne` with C = 1 counts each tuple containing the node once, even with a repeated endpoint. The radius is one over twice the largest tuple frequency. | Algorithm 1 reads only the sampled batch. Proposition 4.1 uses a different radius. |
| Observer | One scalar noisy sum, or the updated parameter in `printedUpdate`. Independent Gaussian noise by convolution. | The sample and all negative draws remain hidden. |

## Statements and proof

* `renyiTwo_exp_test` applies to any two probability measures on the real line with almost surely
  bounded absolute values, a common Gaussian variance `v > 0`, real budget ε and any real t.
  Cauchy–Schwarz applied to the likelihood ratio and `exp (-t*x)`, then the Gaussian exponential
  moment, gives a necessary inequality on the two laws before noise.
* `starDegree` gives the positive degree bound `r` with equality at the centre for `r ≥ 2`.
  `pairedBatch_lower` allows arbitrary padding and any number of negative slots. It assumes five
  pairs with a shared endpoint in each, gradients +1 and −1, zero padding gradients, positive
  degrees at most five and negative degrees at most one in the batch. In `starSum_lower` this
  gives `−5/2 + s/3` as a lower bound for every sample with s centre edges and every injection.
  A sampled centre edge contributes at least 1/12. Its matching edge costs at most 1/4.
* `matchingSum_mass` allows any r, d, n, k and fixed selection with `(r+d)k ≤ 2(r+d)+n`.
  The probability of −1/2 times the selected special edge count is at least
  `1 − (2rk(r+d) + 2rkd)/(2(r+d)+n)`. The union bound counts any draw hitting a special
  endpoint and any special draw hitting a padding endpoint.
* `commonRateOne` uses ten and five edges, no padding, at least 1000 nodes after removal,
  all edges sampled, four negatives per tuple and noise variance 1/4. For every ε ≤ 8,
  `RenyiLE 2 ε` fails from the smaller graph to the larger graph.
* `printedRates` gives this failure for 10000 and 10005 edges, 9995 padding edges, 9979999 isolated
  nodes, 10000000 nodes before removal, four negatives per tuple, rates 1 and 10000/10005 and
  noise variance 1/4. `printedUpdate` proves it for the parameter itself, for any common starting
  value and positive step size, with divisor 10000. Both proofs use t = 6.
* `printedFactor` bounds the closed form `1 + Γ²(exp 4 − 1)` by `exp 4` for Γ in [0,1].
  `effectiveRate_mem` gives this range for all rates in [0,1], natural K, positive node count N and
  `ℓ k ≤ N`. `printedAverage` bounds the log of the average by 4 for any finite nonnegative
  weights of sum one. `printedGeneralAverage` replaces 4 by any nonnegative exponent.
* `anyCommonRate` allows any common rate in (0,1], positive variance v, natural k and real ε.
  With no padding there are `r ≥ 2` and n with enough nodes on both sides for which `RenyiLE 2 ε`
  fails. The proof uses `x = 1 + γ/2` and `t = 2 log x`. The ratio of the squared lower moment
  factor to the upper moment factor exceeds one. Its powers exceed any fixed threshold.

## Interpretation and limits (not in Lean)

Definition 3.3 uses the factor 1/α. Equation (3) uses 1/(α−1). At order two the usual divergence
is twice the value in Definition 3.3. Thus the bound 4 would require a library budget of 4 or 8,
respectively for the usual convention or Definition 3.3. For variance v the corresponding closed
form uses exponent 1/v. The Gaussian mixture integral giving that closed form is not derived here.

The common rate in Appendix B cannot equal one on both graphs for a single batch size under the
printed rule. The separate rates in `printedRates` use that rule. Changing K in `anyCommonRate`
does not test the experimental graph or validate an extrapolation to unequal rates.

The sensitivity hypothesis of Theorem 4.2 is not met. With the same clip norms in both graphs
the sensitivity bound holds under the conditions of `FrequencyClipping.fixedNorms_algorithmOne_le`,
and this example does not apply. Recomputing degrees separately before sampling can still change
the clip norms. A scalar linear encoder with active hinge terms gives the same clipped values
when the negatives avoid special nodes. No claim about all hinge gradients or multiple updates is made.

**Numerical, not in Lean.** Algorithm 1 of arXiv 2111.15521 keeps an incoming edge with probability
K/(2 · in-degree). We cap this probability at one and count all edges of the centre as incoming. Then the
centre can lose edges at K = 5, and the theorems of this file do not apply. The unchanged graph calculation
then needs K = 10. At K = 5 with this sampler, an approximate calculation (approximate treatment of the negative
nodes) for the node numbers of `printedRates` gives an order-two divergence from the larger to the smaller graph
of about 3.0 with the factor of Definition 3.3 of the source, which is below the printed 4, and about 6.0 with
the usual factor. We make no statement about K = 5 under this sampler. For the separate rates, the unchanged
graph and the lower bound s/(2 max(s+1,3)) − s/4 − (5−s)/2 for the larger graph (sharper than −5/2 + s/3), the
Gaussian tail test below −3.5 gives approximate probability bounds 0.0209306 and 5.009786e-8. The corresponding lower bounds
are about 9.076 in the usual convention and 4.5381 in Definition 3.3.

## Prior art (not in Lean)

NOT FOUND in public in the search of 29 December 2026. We did not find this example for the
released parameter, a later version, an erratum or a citing work in the accessible results.
The search covered arXiv, the web, GitHub including the issue tracker of the code of the source, and indexed Zenodo
pages. OpenAlex lists no citing work. OpenReview and Semantic Scholar were not readable, and the NeurIPS 2025
proceedings version was not compared. The exponential test is related to
the bounds on exponential integrals in arXiv 1310.6391. *Fully Node-Private Gradient Descent*
(arXiv 2611.38585) studies a different algorithm. *Learning Privately from Graphs: Privacy Amplification via Structured
Subsampling* (arXiv 2611.37840) uses a fixed clip threshold. We found no mention of the source in either paper. The contribution here is a remark with a fully
specified example at the level of the mechanism. The earlier frequency clipping results concern
sensitivity before noise.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal

namespace DPLean.FrequencyMechanism

open FrequencyClipping

noncomputable section

private lemma expConv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hb : ∃ B : ℝ, ∀ᵐ x ∂μ, |x| ≤ B) (v : ℝ≥0) (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (a*x)) ∂(μ ∗ gaussianReal 0 v) =
      ENNReal.ofReal ((∫ x, exp (a*x) ∂μ) * exp (v * a^2 / 2)) := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable (fun x => exp (a*x)) μ := by
    refine Integrable.mono' (integrable_const (exp (|a| * B))) (by fun_prop) ?_
    filter_upwards [hB] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hg : Integrable (fun x => exp (a*x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal a
  have he : ∫ x, exp (a*x) ∂gaussianReal 0 v = exp (v * a^2 / 2) := by
    simpa [mgf] using mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 v)) a
  rw [Measure.lintegral_conv (by fun_prop)]
  simp only [mul_add, Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  simp_rw [lintegral_const_mul _ (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (exp (a*x))))]
  rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (exp_pos _).le), ← ofReal_integral_eq_lintegral_ofReal hg
    (ae_of_all _ fun x => (exp_pos _).le), he, ENNReal.ofReal_mul (by positivity)]

private lemma renyiTest {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (h : RenyiLE 2 ε P Q) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (exp (a*x)) ∂P)^2 ≤ ENNReal.ofReal (exp ε) *
      ∫⁻ x, ENNReal.ofReal (exp (2*a*x)) ∂Q := by
  have hp : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (exp (a*x))) := by fun_prop
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hp
    (Measure.measurable_rnDeriv P Q).aemeasurable hm.aemeasurable
  simp only [Pi.mul_apply] at hh
  rw [lintegral_rnDeriv_mul h.1 hm.aemeasurable] at hh
  refine (pow_le_pow_left₀ (by simp) hh 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast,
    show 1 / (2 : ℝ) * (2 : ℕ) = (1 : ℝ) by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
  have hε := h.2
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hε
  refine mul_le_mul' hε (le_of_eq (lintegral_congr fun x => ?_))
  rw [mul_assoc, two_mul, Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.rpow_two, pow_two]

/-- An exponential test for two laws convolved with the same Gaussian. -/
theorem renyiTwo_exp_test {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ B : ℝ, ∀ᵐ x ∂μ, |x| ≤ B) (hν : ∃ B : ℝ, ∀ᵐ x ∂ν, |x| ≤ B)
    {v : ℝ≥0} (_hv : 0 < v) {ε : ℝ}
    (h : RenyiLE 2 ε (μ ∗ gaussianReal 0 v) (ν ∗ gaussianReal 0 v)) (t : ℝ) :
    (∫ a, exp (-t*a) ∂μ)^2 ≤ exp ε * exp (v*t^2) * ∫ b, exp (-2*t*b) ∂ν := by
  have ht := renyiTest h (-t)
  rw [expConv hμ, expConv hν, show 2 * -t = -2*t by ring] at ht
  have hj : 0 ≤ ∫ x, exp (-t*x) ∂μ := integral_nonneg fun _ => (exp_pos _).le
  have hk : 0 ≤ ∫ x, exp (-2*t*x) ∂ν := integral_nonneg fun _ => (exp_pos _).le
  have hr := ENNReal.toReal_mono (by finiteness) ht
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    mul_pow, ← Real.exp_nat_mul, show (2:ℕ) * (v * (-t)^2 / 2) = (v:ℝ)*t^2 by push_cast; ring,
    show (v:ℝ)*(-2*t)^2/2 = v*t^2 + v*t^2 by ring, Real.exp_add] at hr
  apply le_of_mul_le_mul_right _ (exp_pos ((v:ℝ)*t^2))
  exact hr.trans_eq (by ring)

/-! ## Edges, nodes and clipped sums -/

/-- The matching consists of special edges and padding edges. -/
abbrev Matching (r d : ℕ) := Fin r ⊕ Fin d

/-- The extra edges all start at the removed node. -/
abbrev WithStar (r d : ℕ) := Fin r ⊕ Matching r d

/-- Both ends of every matching edge, plus the isolated nodes. -/
abbrev Vertex (r d n : ℕ) := (Matching r d × Bool) ⊕ Fin n

/-- A random assignment without replacement. Slots of unsampled edges are ignored. -/
abbrev Draw (I V : Type) (k : ℕ) := (I × Fin k) ↪ V

def batch {I : Type} [Fintype I] (s : I → Bool) := univ.filter (fun i => s i = true)

variable {r d n k : ℕ}

def matchTuple (z : Draw (Matching r d) (Vertex r d n) k) (e : Matching r d) :
    EdgeTuple (Vertex r d n) k :=
  ⟨.inl (e,false), .inl (e,true), fun j => z (e,j)⟩

def starTuple (z : Draw (WithStar r d) (Option (Vertex r d n)) k) (e : WithStar r d) :
    EdgeTuple (Option (Vertex r d n)) k :=
  match e with
  | .inl i => ⟨none, some (.inl (.inl i,false)), fun j => z (e,j)⟩
  | .inr a => ⟨some (.inl (a,false)), some (.inl (a,true)), fun j => z (e,j)⟩

def matchingGradient (t : EdgeTuple (Vertex r d n) k) : ℝ :=
  match t.src with
  | .inl (.inl _, _) => -1
  | _ => 0

def starGradient (t : EdgeTuple (Option (Vertex r d n)) k) : ℝ :=
  match t.src with
  | none => 1
  | some (.inl (.inl _, _)) => -1
  | _ => 0

def matchingSum (s : Matching r d → Bool) (z : Draw (Matching r d) (Vertex r d n) k) :=
  algorithmOne 1 matchingGradient (batch s) (matchTuple z)

def starSum (s : WithStar r d → Bool) (z : Draw (WithStar r d) (Option (Vertex r d n)) k) :=
  algorithmOne 1 starGradient (batch s) (starTuple z)

private def radius {I V : Type} [DecidableEq V] (S : Finset I) (T : I → EdgeTuple V k) (e : I) :=
  halfMaxRule (freqs (fun i => (T i).nodes) S e)

private lemma radius_le {I V : Type} [DecidableEq V] {S : Finset I} (T : I → EdgeTuple V k)
    {e : I} (he : e ∈ S) : radius S T e ≤ 1/2 := by
  have hx : (T e).src ∈ (T e).nodes := by simp [EdgeTuple.nodes, EdgeTuple.pos]
  have h : 1 ≤ (freqs (fun i => (T i).nodes) S e).sup :=
    (freq_pos (own := fun i => (T i).nodes) he hx).trans (Finset.le_sup (f := freq _ S) hx)
  unfold radius halfMaxRule
  apply one_div_le_one_div_of_le (by norm_num)
  have : (1 : ℝ) ≤ ((freqs (fun i => (T i).nodes) S e).sup : ℝ) := by exact_mod_cast h
  linarith

private lemma unit_clip {I V : Type} [DecidableEq V] {S : Finset I} (T : I → EdgeTuple V k)
    {e : I} (he : e ∈ S) : clip (radius S T e) (1 : ℝ) = radius S T e := by
  simp [clip, min_eq_right ((radius_le T he).trans (by norm_num : (1:ℝ)/2 ≤ 1))]

section Star

variable (s : WithStar r d → Bool) (z : Draw (WithStar r d) (Option (Vertex r d n)) k)

private lemma starPosDegree (hr : 2 ≤ r) (x : Option (Vertex r d n)) :
    freq (fun e => (starTuple z e).pos) (batch s) x ≤ r := by
  unfold freq
  cases x with
  | none =>
    apply le_trans (card_le_card (t := univ.image (Sum.inl : Fin r → WithStar r d)) ?_)
    · exact card_image_le.trans (by simp)
    intro e he
    cases e with
    | inl i => exact mem_image_of_mem _ (mem_univ i)
    | inr a => simp [starTuple, EdgeTuple.pos] at he
  | some v =>
    cases v with
    | inr j =>
      have he : ∀ e : WithStar r d, some (Sum.inr j) ∉ (starTuple z e).pos := by
        intro e
        cases e <;> simp [starTuple, EdgeTuple.pos]
      simp [he]
    | inl p =>
      obtain ⟨a, b⟩ := p
      let i : Fin r := ⟨0, by omega⟩
      let j := Sum.elim id (fun _ => i) a
      apply le_trans (card_le_card (t := ({Sum.inl j, Sum.inr a} : Finset (WithStar r d))) ?_)
      · simpa using hr
      intro e he
      rcases e with l | l
      · simp [starTuple, EdgeTuple.pos] at he
        simp [j, he.2.1]
      · simp [starTuple, EdgeTuple.pos] at he
        rcases he.2 with h | h <;> simp [h.1]

/-- In the full graph every positive degree is at most `r`, attained at the centre. -/
theorem starDegree (hr : 2 ≤ r) :
    (∀ x, freq (fun e => (starTuple z e).pos) univ x ≤ r) ∧
      freq (fun e => (starTuple z e).pos) univ none = r := by
  constructor
  · intro x
    simpa [batch] using starPosDegree (fun _ => true) z hr x
  · have h : univ.filter (fun e => none ∈ (starTuple z e).pos) =
        univ.image (Sum.inl : Fin r → WithStar r d) := by
      ext e
      cases e <;> simp [starTuple, EdgeTuple.pos]
    rw [freq, h, card_image_of_injective _ Sum.inl_injective]
    simp

/-- Removing the centre and all incident positive edges leaves the matching,
with the same endpoints under the inclusion of the smaller vertex set. -/
theorem starAdjacency (w : Draw (Matching r d) (Vertex r d n) k) :
    removeEntity (fun e => (starTuple z e).pos) univ none =
      univ.image (Sum.inr : Matching r d → WithStar r d) ∧
    ∀ a, (starTuple z (.inr a)).pos = (matchTuple w a).pos.image some := by
  constructor
  · ext e
    cases e <;> simp [removeEntity, starTuple, EdgeTuple.pos]
  · intro a
    simp [starTuple, matchTuple, EdgeTuple.pos]

private lemma starNegDegree (x : Option (Vertex r d n)) :
    freq (fun e => (starTuple z e).negs) (batch s) x ≤ 1 := by
  refine card_le_one.mpr fun e he f hf => ?_
  have hz (a : WithStar r d) (j : Fin k) : (starTuple z a).neg j = z (a,j) := by
    cases a <;> rfl
  obtain ⟨j, _, hj⟩ := mem_image.mp (mem_filter.mp he).2
  obtain ⟨l, _, hl⟩ := mem_image.mp (mem_filter.mp hf).2
  rw [hz] at hj hl
  exact congrArg Prod.fst (z.injective (hj.trans hl.symm))

end Star

section Pairs

variable {V : Type} [DecidableEq V] (s : WithStar r d → Bool) (T : WithStar r d → EdgeTuple V k)

private lemma sixOccurrences (x : V)
    (hp : freq (fun e => (T e).pos) (batch s) x ≤ 5)
    (hn : freq (fun e => (T e).negs) (batch s) x ≤ 1) :
    freq (fun e => (T e).nodes) (batch s) x ≤ 6 := by
  refine le_trans ?_ (Nat.add_le_add hp hn)
  unfold freq
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨he, hx⟩ := mem_filter.mp he
  rcases mem_union.mp hx with hp | hn
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨he, hp⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨he, hn⟩))

private lemma shared_radius (i : Fin r) (h : s (.inl i) = true) (g : s (.inr (.inl i)) = true)
    (hv : (T (.inl i)).dst = (T (.inr (.inl i))).src) :
    radius (batch s) T (.inr (.inl i)) ≤ 1/4 := by
  let x := (T (.inl i)).dst
  let own := fun e => (T e).nodes
  have hx : x ∈ own (.inr (.inl i)) := by simp [x, own, hv, EdgeTuple.nodes, EdgeTuple.pos]
  have hh : 2 ≤ freq own (batch s) x := by
    have sub : ({.inl i, .inr (.inl i)} : Finset (WithStar r d)) ⊆
        (batch s).filter (fun e => x ∈ own e) := by
      refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨by simp [batch, h], ?_⟩,
        singleton_subset_iff.mpr (mem_filter.mpr ⟨by simp [batch, g], hx⟩)⟩
      simp [own, x, EdgeTuple.nodes, EdgeTuple.pos]
    simpa [freq] using card_le_card sub
  have hm : (2:ℝ) ≤ ((freqs own (batch s) (.inr (.inl i))).sup : ℝ) := by
    exact_mod_cast hh.trans (Finset.le_sup (f := freq own (batch s)) hx)
  change 1 / (2 * ((freqs own (batch s) (.inr (.inl i))).sup : ℝ)) ≤ _
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma starExpand (grad : EdgeTuple V k → ℝ)
    (hu : ∀ i, grad (T (.inl i)) = 1) (hv : ∀ i, grad (T (.inr (.inl i))) = -1)
    (hz : ∀ a, grad (T (.inr (.inr a))) = 0) :
    algorithmOne 1 grad (batch s) T = ∑ i : Fin r,
      ((if s (.inl i) then radius (batch s) T (.inl i) else 0) +
      if s (.inr (.inl i)) then -radius (batch s) T (.inr (.inl i)) else 0) := by
  unfold algorithmOne clippedSum
  rw [show batch s = univ.filter (fun i => s i = true) from rfl, sum_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type, sum_add_distrib]
  simp only [one_mul, hz, hu, hv, clip_zero, ite_self, sum_const_zero, add_zero, clip_neg_eq]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact unit_clip T (show Sum.inl i ∈ batch s by simp [batch, hi])
    · rfl
  · refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact congrArg Neg.neg (unit_clip T
        (show Sum.inr (Sum.inl i) ∈ batch s by simp [batch, hi]))
    · rfl

end Pairs

/-- Five pairs with a shared endpoint in each pair. The padding edges may overlap. -/
theorem pairedBatch_lower {V : Type} [DecidableEq V] (s : WithStar 5 d → Bool)
    (T : WithStar 5 d → EdgeTuple V k) (grad : EdgeTuple V k → ℝ)
    (hp : ∀ x, freq (fun e => (T e).pos) (batch s) x ≤ 5)
    (hn : ∀ x, freq (fun e => (T e).negs) (batch s) x ≤ 1)
    (hj : ∀ i, (T (.inl i)).dst = (T (.inr (.inl i))).src)
    (hu : ∀ i, grad (T (.inl i)) = 1) (hv : ∀ i, grad (T (.inr (.inl i))) = -1)
    (hz : ∀ a, grad (T (.inr (.inr a))) = 0) :
    ∑ i : Fin 5, (-1/2 + if s (.inl i) then (1:ℝ)/3 else 0) ≤ algorithmOne 1 grad (batch s) T := by
  rw [starExpand s T grad hu hv hz]
  refine sum_le_sum fun i _ => ?_
  have hl : s (.inl i) = true → 1/12 ≤ radius (batch s) T (.inl i) := by
    let own := fun e => (T e).nodes
    have hm : (freqs own (batch s) (.inl i)).sup ≤ 6 :=
      Finset.sup_le fun x _ => sixOccurrences s T x (hp x) (hn x)
    intro hi
    have he : Sum.inl i ∈ batch s := by simp [batch, hi]
    have hx : (T (.inl i)).src ∈ own (.inl i) := by simp [own, EdgeTuple.nodes, EdgeTuple.pos]
    have hb : 1 ≤ (freqs own (batch s) (.inl i)).sup :=
      (freq_pos (own := own) he hx).trans (Finset.le_sup (f := freq own (batch s)) hx)
    change _ ≤ 1 / (2 * ((freqs own (batch s) (.inl i)).sup : ℝ))
    have hm' : ((freqs own (batch s) (.inl i)).sup : ℝ) ≤ 6 := by exact_mod_cast hm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  split_ifs with a b b
  · linarith [hl a, shared_radius s T i a b (hj i)]
  · linarith [hl a]
  · linarith [radius_le T (show Sum.inr (Sum.inl i) ∈ batch s by simp [batch, b])]
  · norm_num

/-- The bound for every subset of the edges and every assignment without replacement. -/
theorem starSum_lower (s : WithStar 5 d → Bool) (z : Draw (WithStar 5 d) (Option (Vertex 5 d n)) k) :
    ∑ i : Fin 5, (-1/2 + if s (.inl i) then (1:ℝ)/3 else 0) ≤ starSum s z :=
  pairedBatch_lower s (starTuple z) starGradient (starPosDegree s z (by norm_num))
    (starNegDegree s z) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ## Sampling without replacement -/

open scoped BigOperators

private lemma uniformFiber {Z V : Type} [Fintype Z] [Fintype V] [DecidableEq V]
    [Nonempty Z] (f : Z → V) (x : V)
    (he : ∀ y, ∃ e : Equiv.Perm Z, ∀ z, f z = x ↔ f (e z) = y) :
    (𝔼 z, if f z = x then (1 : ℝ) else 0) = 1 / Fintype.card V := by
  have : Nonempty V := ⟨x⟩
  let p := fun y : V => 𝔼 z, if f z = y then (1 : ℝ) else 0
  have hp (y : V) : p x = p y := by
    obtain ⟨e, h⟩ := he y
    exact Fintype.expect_equiv e _ _ fun z => by simp only [h z]
  apply (eq_div_iff (by positivity : (Fintype.card V : ℝ) ≠ 0)).mpr
  calc p x * Fintype.card V = ∑ _y : V, p x := by simp [mul_comm]
    _ = ∑ y, p y := sum_congr rfl fun y _ => hp y
    _ = 1 := by unfold p; rw [← expect_sum_comm]; simp

private lemma injectionMarginal {I V : Type} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] [Nonempty (I ↪ V)] (i : I) (x : V) :
    (𝔼 z : I ↪ V, if z i = x then (1 : ℝ) else 0) = 1 / Fintype.card V := by
  refine uniformFiber (fun z : I ↪ V => z i) x fun y =>
    ⟨Equiv.embeddingCongr (Equiv.refl I) (Equiv.swap x y), fun z => ?_⟩
  change z i = x ↔ Equiv.swap x y (z i) = y
  simp only [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]

open scoped Classical in
/-- Restricting a uniform assignment to any selected slots gives a uniform injection. -/
theorem uniformRestriction {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq I] [DecidableEq J] [Nonempty (I ↪ V)] (slots : J ↪ I) (x : J ↪ V) :
    (𝔼 z : I ↪ V, if slots.trans z = x then (1:ℝ) else 0) = 1 / Fintype.card (J ↪ V) := by
  refine uniformFiber (fun z : I ↪ V => slots.trans z) x fun y => ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
  refine ⟨Equiv.embeddingCongr (Equiv.refl I) σ, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply Function.Embedding.ext
    intro j
    change σ ((slots.trans z) j) = y j
    rw [h, hσ]
  · apply Function.Embedding.ext
    intro j
    apply σ.injective
    rw [hσ]
    exact congrArg (fun e : J ↪ V => e j) h

private lemma avoidPairs {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
    [DecidableEq I] [DecidableEq V] [Nonempty (I ↪ V)] (pairs : J → I × V)
    (f : (I ↪ V) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (ha : ∀ z, (∀ j, z (pairs j).1 ≠ (pairs j).2) → 1 ≤ f z) :
    1 - (Fintype.card J : ℝ) / Fintype.card V ≤ 𝔼 z, f z := by
  let hit := fun (z : I ↪ V) j => if z (pairs j).1 = (pairs j).2 then (1:ℝ) else 0
  have hs : (𝔼 z, ∑ j, hit z j) = (Fintype.card J : ℝ) / Fintype.card V := by
    rw [expect_sum_comm]
    simp [hit, injectionMarginal, div_eq_mul_inv]
  rw [← hs, ← Fintype.expect_one (ι := I ↪ V), ← expect_sub_distrib]
  refine expect_le_expect fun z _ => ?_
  have hn (j : J) (_ : j ∈ univ) : 0 ≤ hit z j := by unfold hit; split <;> simp
  by_cases h : ∀ j, z (pairs j).1 ≠ (pairs j).2
  · exact (sub_le_self _ (sum_nonneg hn)).trans (ha z h)
  push Not at h
  obtain ⟨j, hj⟩ := h
  have h1 := single_le_sum hn (mem_univ j)
  rw [show hit z j = 1 by simp [hit, hj]] at h1
  exact (sub_nonpos.mpr h1).trans (hf z)

private abbrev Collision (r d k : ℕ) :=
  ((Matching r d × Fin k) × (Fin r × Bool)) ⊕ ((Fin r × Fin k) × (Fin d × Bool))

private def pairAt : Collision r d k → (Matching r d × Fin k) × Vertex r d n
  | .inl (j, i, b) => (j, .inl (.inl i, b))
  | .inr ((i, j), l, b) => ((.inl i, j), .inl (.inr l, b))

private lemma cleanMatching (s : Matching r d → Bool) (z : Draw (Matching r d) (Vertex r d n) k)
    (h : ∀ j : Collision r d k, z (pairAt (n := n) j).1 ≠ (pairAt j).2) :
    matchingSum s z = ∑ i : Fin r, if s (.inl i) then (-1:ℝ)/2 else 0 := by
  let own := fun e => (matchTuple z e).nodes
  have only (i : Fin r) (e : Matching r d) (x : Vertex r d n)
      (hx : x ∈ own (.inl i)) (hy : x ∈ own e) : e = .inl i := by
    have ha (a : Matching r d) (ha : x ∈ own a) :
        (∃ b, x = Sum.inl (a,b)) ∨ (∃ j, z (a,j) = x) := by
      rcases mem_union.mp ha with hp | hn
      · simp only [matchTuple, EdgeTuple.pos, mem_insert, mem_singleton] at hp
        exact .inl (hp.elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩))
      · obtain ⟨j, _, hj⟩ := mem_image.mp hn
        exact .inr ⟨j, hj⟩
    rcases ha _ hx with ⟨b, rfl⟩ | ⟨j, hj⟩
    · rcases ha _ hy with ⟨c, hc⟩ | ⟨l, hl⟩
      · exact (congrArg Prod.fst (Sum.inl.inj hc)).symm
      · exact (h (.inl ((e,l),i,b)) hl).elim
    · rcases ha _ hy with ⟨c, rfl⟩ | ⟨l, hl⟩
      · rcases e with u | u
        · exact (h (.inl ((.inl i,j),u,c)) hj).elim
        · exact (h (.inr ((i,j),u,c)) hj).elim
      · exact congrArg Prod.fst (z.injective (hl.trans hj.symm))
  have hrad (i : Fin r) (hi : s (.inl i) = true) :
      radius (batch s) (matchTuple z) (.inl i) = 1/2 := by
    have he : Sum.inl i ∈ batch s := by simp [batch, hi]
    have hm : (freqs own (batch s) (.inl i)).sup = 1 := by
      rw [sup_freqs]
      refine le_antisymm (Finset.sup_le fun x hx => ?_) ?_
      · apply card_le_one.mpr
        intro e he f hf
        exact (only i e x hx (mem_filter.mp he).2).trans (only i f x hx (mem_filter.mp hf).2).symm
      · have hx : Sum.inl (Sum.inl i,false) ∈ own (.inl i) := by
          simp [own, matchTuple, EdgeTuple.nodes, EdgeTuple.pos]
        exact (freq_pos (own := own) he hx).trans (Finset.le_sup (f := freq own (batch s)) hx)
    change 1 / (2 * ((freqs own (batch s) (.inl i)).sup : ℝ)) = _
    simp [hm]
  unfold matchingSum algorithmOne clippedSum
  rw [show batch s = univ.filter (fun i => s i = true) from rfl, sum_filter, Fintype.sum_sum_type]
  have hz (a : Fin d) : matchingGradient (matchTuple z (.inr a)) = 0 := rfl
  have hv (i : Fin r) : matchingGradient (matchTuple z (.inl i)) = -1 := rfl
  simp only [one_mul, hz, hv, clip_zero, ite_self, sum_const_zero, add_zero, clip_neg_eq]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have he : Sum.inl i ∈ batch s := by simp [batch, hi]
    change -clip (radius (batch s) (matchTuple z) (.inl i)) (1:ℝ) = _
    rw [unit_clip _ he, hrad _ hi, neg_div]
  · rfl

/-- The probability of the isolated value under a uniform injection, conditional on any edge sample. -/
theorem matchingSum_mass (r d n k : ℕ) (s : Matching r d → Bool)
    (hsize : (r+d)*k ≤ (r+d)*2+n) :
    1 - (((r:ℝ)+d)*k*(r*2) + r*k*(d*2)) / (((r:ℝ)+d)*2+n) ≤
      𝔼 z : Draw (Matching r d) (Vertex r d n) k,
        if matchingSum s z = ∑ i : Fin r, if s (.inl i) then (-1:ℝ)/2 else 0
        then (1:ℝ) else 0 := by
  have : Nonempty (Draw (Matching r d) (Vertex r d n) k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Matching, Vertex] using hsize)
  have hh := avoidPairs (pairAt (r := r) (d := d) (k := k) (n := n))
    (fun z => if matchingSum s z = ∑ i : Fin r, if s (.inl i) then (-1:ℝ)/2 else 0
      then (1:ℝ) else 0)
    (by intro z; split <;> simp)
    (by intro z hz; simp only [cleanMatching s z hz, ↓reduceIte, le_refl])
  simpa only [Collision, Vertex, Matching, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hh

/-! ## Laws of the sums before the Gaussian noise -/

section Finite

variable {A Z I : Type} [Fintype A] [Fintype Z] [Fintype I] [DecidableEq I]

/-- Give the edge sample weight `w a` and average over all assignments of negative nodes. -/
def sampleLaw (w : A → ℝ) (X : A → Z → ℝ) : Measure ℝ :=
  ∑ p : A × Z, ENNReal.ofReal (w p.1 / Fintype.card Z) • Measure.dirac (X p.1 p.2)

private lemma sampleProbability [Nonempty Z] {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a, w a = 1) (X : A → Z → ℝ) : IsProbabilityMeasure (sampleLaw w X) := by
  constructor
  simp only [sampleLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => div_nonneg (hw p.1) (by positivity)),
    Fintype.sum_prod_type]
  have hc : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  simp [mul_div_cancel₀ _ hc, hs]

private lemma sampleBound (w : A → ℝ) (X : A → Z → ℝ) :
    ∃ B : ℝ, ∀ᵐ x ∂sampleLaw w X, |x| ≤ B := by
  refine ⟨∑ p : A × Z, |X p.1 p.2|, ae_finsetSum_measure_iff.mpr fun p _ => ?_⟩
  refine Measure.ae_smul_measure ?_ _
  simp only [ae_dirac_eq, Filter.eventually_pure]
  exact single_le_sum (f := fun q : A × Z => |X q.1 q.2|) (fun _ _ => abs_nonneg _) (mem_univ p)

private lemma sampleIntegral {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) (X : A → Z → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂sampleLaw w X = ∑ a, w a * 𝔼 z, f (X a z) := by
  unfold sampleLaw
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (hw a) (Nat.cast_nonneg _)), ← mul_sum,
    Fintype.expect_eq_sum_div_card]
  ring

def edgeWeight (γ : ℝ) (s : I → Bool) : ℝ :=
  poissonSampler (fun _ => γ) (batch s)

private lemma edgeNonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) (s : I → Bool) :
    0 ≤ edgeWeight γ s :=
  poissonSampler_nonneg (fun _ => hγ.1) (fun _ => hγ.2) _

private lemma edgeProduct (γ : ℝ) (f : I → Bool → ℝ) :
    ∑ s, edgeWeight γ s * ∏ i, f i (s i) =
      ∏ i, ((1-γ)*f i false + γ*f i true) := by
  let g := fun i b => (if b = true then γ else 1-γ) * f i b
  calc
    _ = ∑ s : I → Bool, ∏ i, g i (s i) := by
      refine sum_congr rfl fun s _ => ?_
      rw [edgeWeight, poissonSampler_eq_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by simp [batch, g]
    _ = _ := by
      rw [← Fintype.prod_sum g]
      simp [g, add_comm]

private lemma edgeTotal (γ : ℝ) : ∑ s : I → Bool, edgeWeight γ s = 1 := by
  simpa using edgeProduct γ (fun (_ : I) _ => 1)

end Finite

def matchingLaw (r d n k : ℕ) (γ : ℝ) : Measure ℝ :=
  sampleLaw (edgeWeight γ) (matchingSum (r := r) (d := d) (n := n) (k := k))

def starWeight (γ : ℝ) (p : (Fin r → Bool) × (Matching r d → Bool)) : ℝ :=
  edgeWeight γ p.1 * edgeWeight γ p.2

def starLaw (r d n k : ℕ) (γ : ℝ) : Measure ℝ :=
  sampleLaw (starWeight γ) (fun p => starSum (n := n) (k := k) (r := r) (d := d)
    (Sum.elim p.1 p.2))

private lemma starNonneg {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (p : (Fin r → Bool) × (Matching r d → Bool)) : 0 ≤ starWeight γ p :=
  mul_nonneg (edgeNonneg hγ _) (edgeNonneg hγ _)

private lemma starTotal (γ : ℝ) :
    ∑ p : (Fin r → Bool) × (Matching r d → Bool), starWeight γ p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [starWeight, ← mul_sum, edgeTotal, mul_one]

private lemma graphTest {γ δ ε : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hsize : (r+d)*k ≤ (r+d)*2+n) (hbig : (r+(r+d))*k ≤ (r+d)*2+n+1)
    {v : ℝ≥0} (hv : 0 < v) (h : RenyiLE 2 ε (matchingLaw r d n k γ ∗ gaussianReal 0 v)
      (starLaw r d n k δ ∗ gaussianReal 0 v)) (t : ℝ) :
    (∫ x, exp (-t*x) ∂matchingLaw r d n k γ)^2 ≤
      exp ε * exp (v*t^2) * ∫ x, exp (-2*t*x) ∂starLaw r d n k δ := by
  have : Nonempty (Draw (Matching r d) (Vertex r d n) k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Matching, Vertex] using hsize)
  have : Nonempty (Draw (WithStar r d) (Option (Vertex r d n)) k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [WithStar, Matching, Vertex] using hbig)
  have : IsProbabilityMeasure (matchingLaw r d n k γ) :=
    sampleProbability (edgeNonneg hγ) (edgeTotal _) _
  have : IsProbabilityMeasure (starLaw r d n k δ) :=
    sampleProbability (starNonneg hδ) (starTotal _) _
  exact renyiTwo_exp_test (μ := matchingLaw r d n k γ) (ν := starLaw r d n k δ)
    (sampleBound _ _) (sampleBound _ _) hv h t

private lemma matchingProduct (γ : ℝ) (d : ℕ) (f : Fin r → Bool → ℝ) :
    ∑ s : Matching r d → Bool, edgeWeight γ s * ∏ i, f i (s (.inl i)) =
      ∏ i, ((1-γ)*f i false + γ*f i true) := by
  have h := edgeProduct γ (Sum.elim f (fun (_ : Fin d) _ => 1))
  simpa [Fintype.prod_sum_type] using h

private lemma matchingMoment {γ p : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) (t : ℝ)
    (hsize : (r+d)*k ≤ (r+d)*2+n)
    (hp : p ≤ 1 - (((r:ℝ)+d)*k*(r*2) + r*k*(d*2)) / (((r:ℝ)+d)*2+n)) :
    p * (1-γ+γ*exp (t/2))^r ≤ ∫ x, exp (-t*x) ∂matchingLaw r d n k γ := by
  let f := fun (_ : Fin r) (b : Bool) => exp (-t * (if b then (-1:ℝ)/2 else 0))
  have hh : ∑ s : Matching r d → Bool, edgeWeight γ s * ∏ i, f i (s (.inl i)) =
      (1-γ+γ*exp (t/2))^r := by
    rw [matchingProduct]
    simp [f, show -t * (-1/2) = t/2 by ring]
  rw [matchingLaw, sampleIntegral (edgeNonneg hγ), ← hh, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (edgeNonneg hγ s)
  let y := ∑ i : Fin r, if s (.inl i) then (-1:ℝ)/2 else 0
  have hy : ∏ i, f i (s (.inl i)) = exp (-t*y) := by
    unfold y
    rw [mul_sum, exp_sum]
  rw [hy]
  refine (mul_le_mul_of_nonneg_right (hp.trans (matchingSum_mass r d n k s hsize))
    (exp_pos _).le).trans ?_
  rw [expect_mul]
  refine expect_le_expect fun z _ => ?_
  split_ifs with hz
  · rw [one_mul, hz]
  · rw [zero_mul]
    exact (exp_pos _).le

private lemma starMoment {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) (t : ℝ)
    (hbig : (r+(r+d))*k ≤ (r+d)*2+n+1) (f : Bool → Bool → ℝ)
    (hf : ∀ (s : WithStar r d → Bool) (z : Draw (WithStar r d) (Option (Vertex r d n)) k),
      exp (-2*t*starSum s z) ≤ ∏ i, f (s (.inl i)) (s (.inr (.inl i)))) :
    (∫ x, exp (-2*t*x) ∂starLaw r d n k γ) ≤
      ((1-γ)*((1-γ)*f false false + γ*f false true) +
        γ*((1-γ)*f true false + γ*f true true))^r := by
  have : Nonempty (Draw (WithStar r d) (Option (Vertex r d n)) k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [WithStar, Matching, Vertex] using hbig)
  rw [starLaw, sampleIntegral (starNonneg hγ), Fintype.sum_prod_type]
  let g := fun (_ : Fin r) b => (1-γ)*f b false + γ*f b true
  calc
    _ ≤ ∑ a : Fin r → Bool, edgeWeight γ a * ∏ i, g i (a i) := by
      refine sum_le_sum fun a _ => ?_
      have h := matchingProduct γ d (fun i => f (a i))
      unfold g
      rw [← h, mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (starNonneg hγ (a,b))
      refine (expect_le_expect (s := univ) fun z _ => hf (Sum.elim a b) z).trans_eq ?_
      exact Fintype.expect_const _
    _ = _ := by rw [edgeProduct]; simp [g]

private lemma starAtSix {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hbig : (5+(5+d))*k ≤ (5+d)*2+n+1) :
    (∫ x, exp (-2*6*x) ∂starLaw 5 d n k γ) ≤ exp 30 * (1-γ+γ*exp (-4))^5 := by
  let f := fun (a _ : Bool) => exp (-2*6*(-1/2 + if a then (1:ℝ)/3 else 0))
  have hh : ∀ (s : WithStar 5 d → Bool) (z : Draw (WithStar 5 d) (Option (Vertex 5 d n)) k),
      exp (-2*6*starSum s z) ≤ ∏ i, f (s (.inl i)) (s (.inr (.inl i))) := by
    intro s z
    have hl := mul_le_mul_of_nonpos_left (starSum_lower s z) (by norm_num : (-2:ℝ)*6 ≤ 0)
    rw [mul_sum] at hl
    exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_sum _ _)
  refine (starMoment hγ 6 hbig f hh).trans_eq ?_
  have h0 (a : Bool) : f false a = exp 6 := by norm_num [f]
  have h1 (a : Bool) : f true a = exp 6 * exp (-4) := by rw [← exp_add]; norm_num [f]
  simp only [h0, h1]
  rw [show exp 30 = exp 6 ^ 5 by rw [← exp_nat_mul]; norm_num, ← mul_pow]
  congr 1
  ring

private lemma gapAtSix {γ ε : ℝ} (hγ : (2000:ℝ)/2001 ≤ γ) (hε : ε ≤ 8) :
    exp ε * exp 9 * (exp 30 * (1-γ+γ*exp (-4))^5) < ((4:ℝ)/5 * exp 15)^2 := by
  have he : exp (-4) ≤ 1 / 52 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh : (27/10:ℝ)^4 ≤ exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hb : 1-γ+γ*exp (-4) ≤ 1/50 := by nlinarith
  have hu : exp ε * exp 9 ≤ (3:ℝ)^17 := by
    rw [← exp_add]
    refine (Real.exp_le_exp.mpr (show ε + 9 ≤ (17:ℕ) * (1:ℝ) by push_cast; linarith)).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  have hpow : (1-γ+γ*exp (-4))^5 ≤ (1/50:ℝ)^5 :=
    (show Odd 5 from ⟨2, rfl⟩).strictMono_pow.monotone hb
  rw [mul_pow, ← exp_nat_mul, show (2:ℕ) * (15:ℝ) = 30 by norm_num]
  calc
    _ ≤ exp ε * exp 9 * (exp 30 * (1/50:ℝ)^5) := by gcongr
    _ ≤ 3^17 * (exp 30 * (1/50:ℝ)^5) := by gcongr
    _ = ((3:ℝ)^17 * (1/50)^5) * exp 30 := by ring
    _ < _ := mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)

private lemma highRate {γ ε : ℝ} (hγ : (2000:ℝ)/2001 ≤ γ) (hu : γ ≤ 1) (hε : ε ≤ 8)
    (hsize : (5+d)*4 ≤ (5+d)*2+n) (hbig : (5+(5+d))*4 ≤ (5+d)*2+n+1)
    (hp : (4:ℝ)/5 ≤ 1 - (((5:ℝ)+d)*4*(5*2) + 5*4*(d*2)) / (((5:ℝ)+d)*2+n)) :
    ¬ RenyiLE 2 ε (matchingLaw 5 d n 4 1 ∗ gaussianReal 0 (1/4))
      (starLaw 5 d n 4 γ ∗ gaussianReal 0 (1/4)) := by
  intro h
  have hg : γ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, hu⟩
  have ho : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha := graphTest ho hg hsize hbig (by norm_num : (0:ℝ≥0) < 1/4) h 6
  rw [show ((↑((1:ℝ≥0)/4) : ℝ)*6^2) = 9 by norm_num] at ha
  have hb := matchingMoment ho 6 hsize hp
  rw [sub_self, one_mul, zero_add, ← exp_nat_mul,
    show (5:ℕ) * ((6:ℝ)/2) = 15 by norm_num] at hb
  exact (gapAtSix hγ hε).not_ge ((pow_le_pow_left₀ (by positivity) hb 2).trans
    (ha.trans (mul_le_mul_of_nonneg_left (starAtSix hg hbig) (by positivity))))

/-- The common rate of Appendix B, with all matching edges and all star edges included.
Here `n` counts isolated nodes. The smaller graph has at least 1000 nodes. -/
theorem commonRateOne (n : ℕ) (hn : 1000 ≤ 10+n) {ε : ℝ} (hε : ε ≤ 8) :
    ¬ RenyiLE 2 ε (matchingLaw 5 0 n 4 1 ∗ gaussianReal 0 (1/4))
      (starLaw 5 0 n 4 1 ∗ gaussianReal 0 (1/4)) := by
  refine highRate (by norm_num) le_rfl hε (by omega) (by omega) ?_
  have h : (1000:ℝ) ≤ 10+n := by exact_mod_cast hn
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- One noisy scalar sum with the two printed rates for batch size 10000. -/
theorem printedRates {ε : ℝ} (hε : ε ≤ 8) :
    ¬ RenyiLE 2 ε (matchingLaw 5 9995 9979999 4 1 ∗ gaussianReal 0 (1/4))
      (starLaw 5 9995 9979999 4 (10000/10005) ∗ gaussianReal 0 (1/4)) := by
  exact highRate (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) (by norm_num)

private lemma recoverSum {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε : ℝ} (θ η : ℝ) (hη : 0 < η)
    (h : RenyiLE 2 ε (P.map fun x => θ - η*(x/10000)) (Q.map fun x => θ - η*(x/10000))) :
    RenyiLE 2 ε P Q := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x => θ - η*(x/10000)
      invFun := fun y => (θ-y)*10000/η
      left_inv := by intro x; field_simp; ring
      right_inv := by intro y; field_simp; ring
      measurable_toFun := by
        change Measurable (fun x : ℝ => θ - η*(x/10000))
        fun_prop
      measurable_invFun := by
        change Measurable (fun y : ℝ => (θ-y)*10000/η)
        fun_prop }
  change RenyiLE 2 ε (P.map e) (Q.map e) at h
  have ha := h.1.map e.symm.measurable
  rw [e.map_symm_map, e.map_symm_map] at ha
  refine ⟨ha, le_trans (le_of_eq ?_) h.2⟩
  rw [e.measurableEmbedding.lintegral_map]
  refine lintegral_congr_ae ?_
  filter_upwards [e.measurableEmbedding.rnDeriv_map P Q] with x hx
  exact congrArg (fun y : ℝ≥0∞ => y ^ (2:ℝ)) hx.symm

/-- Releasing the parameter after one gradient step with a known start and positive step size. -/
theorem printedUpdate (θ η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : ε ≤ 8) :
    ¬ RenyiLE 2 ε
      ((matchingLaw 5 9995 9979999 4 1 ∗ gaussianReal 0 (1/4)).map fun x => θ - η*(x/10000))
      ((starLaw 5 9995 9979999 4 (10000/10005) ∗ gaussianReal 0 (1/4)).map
        fun x => θ - η*(x/10000)) := by
  have : Nonempty (Draw (Matching 5 9995) (Vertex 5 9995 9979999) 4) :=
    Function.Embedding.nonempty_of_card_le (by norm_num [Matching, Vertex])
  have : Nonempty (Draw (WithStar 5 9995) (Option (Vertex 5 9995 9979999)) 4) :=
    Function.Embedding.nonempty_of_card_le (by norm_num [WithStar, Matching, Vertex])
  have : IsProbabilityMeasure (matchingLaw 5 9995 9979999 4 1) :=
    sampleProbability (edgeNonneg (γ := 1) (by norm_num [Set.mem_Icc])) (edgeTotal _) _
  have : IsProbabilityMeasure (starLaw 5 9995 9979999 4 (10000/10005)) :=
    sampleProbability (starNonneg (γ := 10000/10005) (by norm_num [Set.mem_Icc])) (starTotal _) _
  exact fun h => printedRates hε (recoverSum θ η hη h)

/-- The effective rate is in the unit interval whenever the negative sample fits. -/
theorem effectiveRate_mem (K : ℕ) {ℓ k N : ℕ} (hN : 0 < N) (hfit : ℓ*k ≤ N)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) :
    1 - (1-γ)^K * (1 - (ℓ:ℝ)*k/N) ∈ Set.Icc (0:ℝ) 1 := by
  have h : (ℓ:ℝ)*k/N ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hfit
  have hg := sub_nonneg.mpr hγ.2
  have hp := pow_le_one₀ hg (sub_le_self _ hγ.1) (n := K)
  have hm := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)
  rw [one_mul] at hm
  exact ⟨sub_nonneg.mpr (hm.trans (sub_le_self _ (by positivity))),
    sub_le_self _ (mul_nonneg (pow_nonneg hg _) (sub_nonneg.mpr h))⟩

private lemma printedGeneralFactor {c Γ : ℝ} (hc : 0 ≤ c) (hΓ : Γ ∈ Set.Icc (0:ℝ) 1) :
    1 + Γ^2 * (exp c - 1) ≤ exp c := by
  have h1 : Γ^2 ≤ 1 := by nlinarith [hΓ.1, hΓ.2]
  have h2 : 0 ≤ exp c - 1 := sub_nonneg.mpr (Real.one_le_exp hc)
  linarith [mul_le_mul_of_nonneg_right h1 h2]

/-- The closed form inside Equation (3) at order two and noise multiplier one half. -/
theorem printedFactor {Γ : ℝ} (hΓ : Γ ∈ Set.Icc (0:ℝ) 1) :
    1 + Γ^2 * (exp 4 - 1) ≤ exp 4 :=
  printedGeneralFactor (by norm_num) hΓ

/-- For Gaussian variance `v > 0`, take `c = 1/v`. -/
theorem printedGeneralAverage {c : ℝ} (hc : 0 ≤ c) {I : Type} [Fintype I]
    (w Γ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hΓ : ∀ i, Γ i ∈ Set.Icc (0:ℝ) 1) :
    log (∑ i, w i * (1 + Γ i ^ 2 * (exp c - 1))) ≤ c := by
  have h2 : 0 ≤ exp c - 1 := sub_nonneg.mpr (Real.one_le_exp hc)
  apply (Real.log_le_iff_le_exp ?_).mpr
  · calc
      _ ≤ ∑ i, w i * exp c :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (printedGeneralFactor hc (hΓ i)) (hw i)
      _ = exp c := by rw [← sum_mul, hs, one_mul]
  · refine lt_of_lt_of_le (show 0 < ∑ i, w i by rw [hs]; norm_num) (sum_le_sum fun i _ => ?_)
    exact le_mul_of_one_le_right (hw i) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h2))

/-- Averaging the order two formula over any finite probability weights, including binomial weights. -/
theorem printedAverage {I : Type} [Fintype I] (w Γ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hΓ : ∀ i, Γ i ∈ Set.Icc (0:ℝ) 1) :
    log (∑ i, w i * (1 + Γ i ^ 2 * (exp 4 - 1))) ≤ 4 :=
  printedGeneralAverage (by norm_num) w Γ hw hs hΓ

/-! ## Arbitrary common rates -/

private def pairCost (a b : Bool) : ℝ :=
  if b then (if a then -1/4 else -1/2) else 0

private lemma pairCost_le (s : WithStar r d → Bool)
    (z : Draw (WithStar r d) (Option (Vertex r d n)) k) :
    ∑ i : Fin r, pairCost (s (.inl i)) (s (.inr (.inl i))) ≤ starSum s z := by
  rw [starSum, starExpand s (starTuple z) starGradient (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 ≤ radius (batch s) (starTuple z) (.inl i) := by
    unfold radius halfMaxRule
    positivity
  by_cases b : s (.inr (.inl i)) = true
  · by_cases a : s (.inl i) = true
    · simp only [pairCost, a, b, ↓reduceIte]
      linarith [shared_radius s (starTuple z) i a b rfl]
    · simp [pairCost, a, b]
      linarith [radius_le (starTuple z) (show Sum.inr (Sum.inl i) ∈ batch s by simp [batch, b])]
  · cases s (.inl i) <;> simp [pairCost, b, hp]

private lemma starPairMoment {γ x : ℝ} (hγ : γ ∈ Set.Icc (0:ℝ) 1) (t : ℝ)
    (ht : 0 < t) (hx : exp (t/2) = x) (hbig : (r+(r+d))*k ≤ (r+d)*2+n+1) :
    (∫ u, exp (-2*t*u) ∂starLaw r d n k γ) ≤
      ((1-γ)*(1-γ+γ*x^2) + γ*(1-γ+γ*x))^r := by
  let f := fun a b => exp (-2*t*pairCost a b)
  have hh : ∀ (s : WithStar r d → Bool) (z : Draw (WithStar r d) (Option (Vertex r d n)) k),
      exp (-2*t*starSum s z) ≤ ∏ i, f (s (.inl i)) (s (.inr (.inl i))) := by
    intro s z
    have hl := mul_le_mul_of_nonpos_left (pairCost_le s z) (by linarith : -2*t ≤ 0)
    rw [mul_sum] at hl
    exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_sum _ _)
  refine (starMoment hγ t hbig f hh).trans_eq ?_
  have h0 (a : Bool) : f a false = 1 := by simp [f, pairCost]
  have h1 : f false true = x^2 := by
    rw [← hx, ← exp_nat_mul]
    simp [f, pairCost]
    ring_nf
  have h2 : f true true = x := by
    rw [← hx]
    simp [f, pairCost]
    ring_nf
  simp only [h0, h1, h2, mul_one]

private lemma largePower {A D : ℝ} (hD : 0 < D) (hA : D < A^2) (c : ℝ) :
    ∃ r : ℕ, 2 ≤ r ∧ c * D^r < ((1:ℝ)/2 * A^r)^2 := by
  have h : 1 < A^2/D := (one_lt_div hD).mpr hA
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4*c) h
  refine ⟨m+2, by omega, ?_⟩
  have hh := hm.trans_le (pow_le_pow_right₀ h.le (show m ≤ m+2 by omega))
  rw [div_pow, lt_div_iff₀ (pow_pos hD _), ← pow_mul, Nat.mul_comm, pow_mul] at hh
  rw [mul_pow]
  linarith

private lemma enoughNodes (r k : ℕ) (hr : 2 ≤ r) :
    ∃ n : ℕ, (r+0)*k ≤ (r+0)*2+n ∧ (r+(r+0))*k ≤ (r+0)*2+n+1 ∧
      (1:ℝ)/2 ≤ 1 - (((r:ℝ)+(0:ℕ))*k*(r*2) + r*k*((0:ℕ)*2)) / (((r:ℝ)+(0:ℕ))*2+n) := by
  refine ⟨4*r*r*k, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right k (show r ≤ 4*r*r by nlinarith)
    simp only [Nat.add_zero]
    omega
  · have h := Nat.mul_le_mul_right k (show r+r ≤ 4*r*r by nlinarith)
    simp only [Nat.add_zero]
    omega
  · push_cast
    have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith

/-- With a common rate in (0,1] and any positive variance, the cost can exceed any given
finite budget at order two. The degree and number of isolated nodes may depend on the budget. -/
theorem anyCommonRate {γ : ℝ} (hγ : γ ∈ Set.Ioc (0:ℝ) 1) {v : ℝ≥0} (hv : 0 < v)
    (k : ℕ) (ε : ℝ) :
    ∃ r n : ℕ, 2 ≤ r ∧ (r+r)*k ≤ 2*r+n+1 ∧ r*k ≤ 2*r+n ∧
      ¬ RenyiLE 2 ε (matchingLaw r 0 n k γ ∗ gaussianReal 0 v)
        (starLaw r 0 n k γ ∗ gaussianReal 0 v) := by
  have hg : γ ∈ Set.Icc (0:ℝ) 1 := ⟨hγ.1.le, hγ.2⟩
  have hg0 := hγ.1
  have hg1 := sub_nonneg.mpr hγ.2
  let x := 1+γ/2
  let t := 2*log x
  let A := 1-γ+γ*x
  let D := (1-γ)*(1-γ+γ*x^2) + γ*A
  have hx : 1 < x := by unfold x; linarith
  have hx0 : 0 < x := by linarith
  have ht : 0 < t := mul_pos (by norm_num) (Real.log_pos hx)
  have he : exp (t/2) = x := by rw [show t/2 = log x by unfold t; ring, exp_log hx0]
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hgap : D < A^2 := by
    have iden : A^2 - D = γ^2/2*(γ/2+γ^2) := by unfold D A x; ring
    exact sub_pos.mp (iden.symm ▸ (by positivity : 0 < γ^2/2*(γ/2+γ^2)))
  obtain ⟨r, hr, hpow⟩ := largePower hD hgap (exp ε * exp (v*t^2))
  obtain ⟨n, hs, hb, hp⟩ := enoughNodes r k hr
  refine ⟨r, n, hr, by simpa [Nat.mul_comm r 2] using hb,
    by simpa [Nat.mul_comm r 2] using hs, fun h => ?_⟩
  have htest := graphTest hg hg hs hb hv h t
  have hl := matchingMoment hg t hs hp
  rw [he] at hl
  have hu := starPairMoment hg t ht he hb
  exact hpow.not_ge ((pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hA.le _)) hl 2).trans
    (htest.trans (mul_le_mul_of_nonneg_left hu (by positivity))))

end

end DPLean.FrequencyMechanism
