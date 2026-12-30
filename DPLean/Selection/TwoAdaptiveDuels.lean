import DPLean.Selection.GaussianWinnerAllScores

/-!
# Two Gaussian comparisons on the same panel

This is a small exact answer for two binary releases.

| Choice | Definition |
| --- | --- |
| Adjacency | At each node a shared lead `x ∈ [-C,C]` has two patient contributions `a,b ∈ [-s/2,s/2]`. |
| Observer | Both winning bits. Each event specifies a test of the second bit for each root outcome. |
| Sampling | The panel is used in full. Fresh independent Gaussian noise gives true probabilities `Phi (x+a)` and `Phi (x+b)`. |
| Construction | The root and both continuations use admissible probability pairs. A fixed rule repeats the same continuation on both branches. |

For any tree and weight, `mem_strategyGains` identifies the branch tests
with all finite events of the two bits. The gain is `P(E) - w Q(E)`.
The bounds on `a` and `b` are the same, so exchange of the two data sets is included.
Write `p = pUp s` and `q = pDn s`.

For `s > 0`, `C > 0` and positive weights `u,v`, `leaf_isGreatest` gives the
largest weighted gain at one node. Clip `log (u/v) / s` to `[-C,C]` to get
`y`. The value is the largest of zero, `u-v` and `u*p(y)-v*q(y)`.
The derivative of the single winner gain changes sign at the unclipped lead.

For `s > 0`, `C > 0` and `w > 0`, `adaptiveDuels_isGreatest` gives the largest
adaptive gain and an attaining root lead in `[-C,C]`.
The root adds the two leaf values with weights `p(x), w*q(x)` and
`1-p(x), w*(1-q(x))`.
With branch tests fixed the root gain is affine in each probability. The
opposite endpoints suffice because the tests can also be swapped or repeated.

For `s > 0`, `C > 0` and `w > 0`, `fixedDuels_isGreatest` gives the largest
fixed gain and an attaining lead `t ∈ [-C,C]`. Take the largest of zero,
`1-w`, `p(t)-w*q(t)`, `p(t)^2-w*q(t)^2` and `1-q(t)^2-w*(1-p(t)^2)`.
The full event contributes `1-w ≤ 0` when `w ≥ 1`. The common lead preserves
one product of probabilities and increases the other weakly.

For `s > 0`, `C > 0` and `w = 1`, `fixed_lt_adaptive` gives an adaptive event
above every fixed gain. One common lead bounds the fixed product by
`p(t)^2 - q(t)^2`. For `t < C`, choosing `-C` after false adds a positive gain
since `p/q` strictly decreases. For `t = C`, use root zero and leads `C` and
`-C`. The improvement follows from the strict peak of `p-q` at zero.

For `s > 0`, `C > 0` and `w ≥ p(-C)/q(-C)`, `adaptive_eq_fixed` gives a fixed
gain at least as large as any given adaptive gain. The unfavoured branch
contributes at most zero. Every fixed rule is an adaptive rule
by `fixedDuels_subset`, for all parameters.

For `s > 0` and `C > 0`, `no_single_strategy` gives, for every admissible
tree, a weight `w ≥ 1` and an adaptive gain above all its events. If a root
outcome reaches the ratio `R = p(-C)/q(-C)`, the fixed bound applies at
weight one. Otherwise all events of the tree have nonpositive gain at
some weight below `R^2`, where two leads `-C` still give a positive gain.

## Rows and limits

One patient replaces `k` of `N` rows, with `0 < k < N`. Each candidate has
a real utility in `[0,1]` per row. Add independent noise of standard deviation
`z/N` to each of the two means, with `z > 0`. Normalize the difference by
`√2 z/N`. For these conditions `panelPairs_eq_duelPairs` identifies the
two-candidate pairs at each node with `duelPairs` at `C = (N-k)/(√2 z)`
and `s = √2 k/z`. Constant rows realize every allowed lead.
The product of the two rounds is the definition of a tree. Not in Lean: with
distinct candidates at the three nodes, one pair of data sets realizes any three
allowed pairs, since each candidate has its own utility column.

Not in Lean. The results do not cover reusing a hidden score, requiring
the winner to compete again, or a sharp threshold for equality.

Numerical, not in Lean. With `w = exp ε`, take the six cases `(N,k,z) = (20,5,10)`,
`(1000,5,10)`, `(1000,5,20)`, `(1000,5,50)`, `(1000,1,5)` and `(200,5,100)`. The
increase in δ at ε zero is between 6.2 and 6.8 per cent of the fixed value. For
`(20,5,10)` the values are 0.354729 adaptive and 0.333747 fixed. At `δ = 1e-5` the
difference in ε is at most about `1e-4` in all six cases. The increase is not of
this size for all parameters: for `(20,5,100)` it is about 0.04 per cent.
Not in Lean. Accounting for both noisy scores as released in each duel
already covers adaptive choice by Gaussian composition and postprocessing.

## Prior work (not in Lean)

The recursion is known. The gap between adaptive and fixed composition is known
for bounded range mechanisms. The nearest source is arXiv 1909.13830v2.
Lemma 3.2 gives the recursion, Theorem 4 treats `k` rounds, and Lemma 6.4 gives
a strict gap for two rounds near ε zero. The papers arXiv 2602.15815
and 2602.06756 treat adaptive composition with privacy loss distributions or
trade-off functions that are not totally ordered. The ratio in
arXiv 2402.06137v2, Theorem 8, gives the
one-round pure privacy factor for two bounded scores. Its logarithm is the
corresponding ε. In the search of 29 December 2026 and the follow-up search
we did not find the bounded Gaussian panel formula or the strict gap for all
positive shifts and radii. They follow easily from the recursion, the monotone
likelihood ratio and the common threshold inequality.
-/

open Set

noncomputable section

namespace DPLean.TwoDuels

variable {s C w u v x y : ℝ} {r c a b : ℝ × ℝ}

def pUp (s x : ℝ) := Phi (x + s/2)
def pDn (s x : ℝ) := Phi (x - s/2)

def duelPairs (s C : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ x ∈ Icc (-C) C, ∃ a ∈ Icc (-(s/2)) (s/2), ∃ b ∈ Icc (-(s/2)) (s/2),
    r = (Phi (x+a), Phi (x+b))}

private def ends (s x : ℝ) := (pUp s x, pDn s x)
private def other (r : ℝ × ℝ) := (1-r.1, 1-r.2)

private lemma up_pos (s x : ℝ) : 0 < pUp s x := Phi_pos _
private lemma dn_pos (s x : ℝ) : 0 < pDn s x := Phi_pos _
private lemma up_lt (s x : ℝ) : pUp s x < 1 := Phi_lt_one _
private lemma dn_lt (s x : ℝ) : pDn s x < 1 := Phi_lt_one _

private lemma dn_lt_up (hs : 0 < s) (x : ℝ) : pDn s x < pUp s x :=
  Phi_strictMono (by linarith)

private lemma up_neg (s x : ℝ) : pUp s (-x) = 1 - pDn s x := by
  rw [pUp, pDn, ← Phi_neg, neg_sub, sub_eq_neg_add]

private lemma dn_neg (s x : ℝ) : pDn s (-x) = 1 - pUp s x := by
  rw [pDn, pUp, ← Phi_neg, neg_add, sub_eq_add_neg]

private lemma neg_mem {x C : ℝ} (hx : x ∈ Icc (-C) C) : -x ∈ Icc (-C) C :=
  ⟨neg_le_neg hx.2, neg_le.mp (by simpa using hx.1)⟩

private lemma ends_mem (hs : 0 < s) (hx : x ∈ Icc (-C) C) : ends s x ∈ duelPairs s C :=
  ⟨x, hx, s/2, ⟨by linarith, le_rfl⟩, -(s/2), ⟨le_rfl, by linarith⟩, by
    simp [ends, pUp, pDn, sub_eq_add_neg]⟩

private lemma other_mem (hr : r ∈ duelPairs s C) : other r ∈ duelPairs s C := by
  obtain ⟨x,hx,a,ha,b,hb,rfl⟩ := hr
  exact ⟨-x, neg_mem hx, -a, neg_mem ha, -b, neg_mem hb, by
    simp [other, ← Phi_neg, add_comm]⟩

private lemma pair_bounds (hr : r ∈ duelPairs s C) :
    ∃ x ∈ Icc (-C) C, r.1 ∈ Icc (pDn s x) (pUp s x) ∧ r.2 ∈ Icc (pDn s x) (pUp s x) := by
  obtain ⟨x,hx,a,ha,b,hb,rfl⟩ := hr
  have h : ∀ t ∈ Icc (-(s/2)) (s/2), Phi (x+t) ∈ Icc (pDn s x) (pUp s x) := by
    rintro t ⟨hl,hu⟩
    exact ⟨Phi_strictMono.monotone (by linarith), Phi_strictMono.monotone (by linarith)⟩
  exact ⟨x,hx,h a ha,h b hb⟩

def singleGain (s u v x : ℝ) := u * pUp s x - v * pDn s x

private lemma gain_shape (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    StrictMonoOn (singleGain s u v) (Iic (Real.log (u/v)/s)) ∧
    StrictAntiOn (singleGain s u v) (Ici (Real.log (u/v)/s)) := by
  have hd (t : ℝ) : HasDerivAt (singleGain s u v)
      (u * phi (t+s/2) - v * phi (t-s/2)) t :=
    (((hasDerivAt_Phi _).comp_add_const t (s/2)).const_mul u).sub
      (((hasDerivAt_Phi _).comp_sub_const t (s/2)).const_mul v)
  have hc : Continuous (singleGain s u v) := continuous_iff_continuousAt.2 fun t =>
    (hd t).continuousAt
  have he (t : ℝ) : phi (t-s/2) = Real.exp (t*s) * phi (t+s/2) := by
    rw [phi_eq, phi_eq, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun t ht => ?_
    rw [interior_Iic, mem_Iio, lt_div_iff₀ hs, Real.lt_log_iff_exp_lt (div_pos hu hv),
      lt_div_iff₀ hv] at ht
    rw [(hd t).deriv, sub_pos, he, ← mul_assoc, mul_comm v]
    exact mul_lt_mul_of_pos_right ht (phi_pos _)
  · refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn fun t ht => ?_
    rw [interior_Ici, mem_Ioi, div_lt_iff₀ hs, Real.log_lt_iff_lt_exp (div_pos hu hv),
      div_lt_iff₀ hv] at ht
    rw [(hd t).deriv, sub_neg, he, ← mul_assoc, mul_comm v]
    exact mul_lt_mul_of_pos_right ht (phi_pos _)

def clippedLead (s C u v : ℝ) := max (-C) (min C (Real.log (u/v)/s))

def leaf (s C u v : ℝ) :=
  max (max 0 (u-v)) (singleGain s u v (clippedLead s C u v))

private lemma clip_bound (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Icc (-C) C) :
    singleGain s u v x ≤ singleGain s u v (clippedLead s C u v) := by
  obtain ⟨hm,ha⟩ := gain_shape hs hu hv
  rcases le_total x (Real.log (u/v)/s) with h|h
  · exact hm.monotoneOn h (max_le (hx.1.trans h) (min_le_right _ _))
      (le_max_of_le_right (le_min hx.2 h))
  · exact ha.antitoneOn (le_max_of_le_right (le_min (h.trans hx.2) le_rfl)) h
      (max_le hx.1 (min_le_of_right_le h))

/-- The four possible events of a bit, as pairs of probabilities. -/
def bitTests (r : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {a | a = (0,0) ∨ a = (1,1) ∨ a = r ∨ a = other r}

def testGain (u v : ℝ) (a : ℝ × ℝ) := u*a.1 - v*a.2

private lemma test_le_leaf (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c) : testGain u v a ≤ leaf s C u v := by
  have bound {d : ℝ × ℝ} (hd : d ∈ duelPairs s C) : testGain u v d ≤ leaf s C u v := by
    obtain ⟨t,ht,hp,hq⟩ := pair_bounds hd
    exact le_max_of_le_right (le_trans
      (sub_le_sub (mul_le_mul_of_nonneg_left hp.2 hu.le) (mul_le_mul_of_nonneg_left hq.1 hv.le))
      (clip_bound hs hu hv ht))
  rcases ha with rfl|rfl|rfl|rfl
  · simp [testGain, leaf]
  · simp only [testGain, mul_one]
    exact le_max_of_le_left (le_max_right _ _)
  · exact bound hc
  · exact bound (other_mem hc)

private lemma leaf_witness (hs : 0 < s) (hC : 0 < C) (u v : ℝ) :
    ∃ c ∈ duelPairs s C, ∃ a ∈ bitTests c, leaf s C u v = testGain u v a := by
  have ht : clippedLead s C u v ∈ Icc (-C) C :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨_,ends_mem hs ht,?_⟩
  unfold leaf
  rcases max_choice (max 0 (u-v)) (singleGain s u v (clippedLead s C u v)) with h|h
  · rw [h]
    rcases max_choice (0:ℝ) (u-v) with h'|h'
    · exact ⟨(0,0), Or.inl rfl, by simp [h', testGain]⟩
    · exact ⟨(1,1), Or.inr (Or.inl rfl), by simp [h', testGain]⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩

/-- The clipped lead and a choice of bit event attain the weighted leaf value. -/
theorem leaf_isGreatest (hs : 0 < s) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) :
    IsGreatest {g | ∃ c ∈ duelPairs s C, ∃ a ∈ bitTests c, g = testGain u v a}
      (leaf s C u v) := by
  refine ⟨leaf_witness hs hC u v,?_⟩
  rintro _ ⟨c,hc,a,ha,rfl⟩
  exact test_le_leaf hs hu hv hc ha

/-- The event uses test `a` after true and test `b` after false. -/
def duelGain (w : ℝ) (r a b : ℝ × ℝ) :=
  testGain r.1 (w*r.2) a + testGain (1-r.1) (w*(1-r.2)) b

def strategyGains (w : ℝ) (r : ℝ × ℝ) (c : Bool → ℝ × ℝ) : Set ℝ :=
  {g | ∃ a ∈ bitTests (c true), ∃ b ∈ bitTests (c false), g = duelGain w r a b}

def duelBit (t : ℝ) (i : Bool) := if i then t else 1-t

private def testOf (c : ℝ × ℝ) (i j : Bool) : ℝ × ℝ :=
  if i then (if j then (1,1) else c) else (if j then other c else (0,0))

private lemma testOf_mem (c : ℝ × ℝ) (i j : Bool) : testOf c i j ∈ bitTests c := by
  cases i <;> cases j <;> simp [testOf,bitTests]

private lemma testOf_exists (ha : a ∈ bitTests c) : ∃ i j, a = testOf c i j := by
  rcases ha with rfl|rfl|rfl|rfl
  · exact ⟨false,false,rfl⟩
  · exact ⟨true,true,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨false,true,rfl⟩

private lemma test_sum (w u v : ℝ) (c : ℝ × ℝ) (A B : Prop) [Decidable A] [Decidable B] :
    (if A then u*c.1 - w*(v*c.2) else 0) +
    (if B then u*(1-c.1) - w*(v*(1-c.2)) else 0) =
    testGain u (w*v) (testOf c (decide A) (decide B)) := by
  by_cases ha : A <;> by_cases hb : B <;> simp [testOf,other,testGain,ha,hb] <;> ring

/-- The branch tests describe exactly the finite events of the two winning bits. -/
theorem mem_strategyGains {g : ℝ} {d : Bool → ℝ × ℝ} :
    g ∈ strategyGains w r d ↔ ∃ E : Finset (Bool × Bool), g = ∑ e ∈ E,
      (duelBit r.1 e.1 * duelBit (d e.1).1 e.2 - w * (duelBit r.2 e.1 * duelBit (d e.1).2 e.2)) := by
  have he (E : Finset (Bool × Bool)) :
      (∑ e ∈ E, (duelBit r.1 e.1 * duelBit (d e.1).1 e.2 -
        w * (duelBit r.2 e.1 * duelBit (d e.1).2 e.2))) =
      duelGain w r
        (testOf (d true) (decide ((true,true) ∈ E)) (decide ((true,false) ∈ E)))
        (testOf (d false) (decide ((false,true) ∈ E)) (decide ((false,false) ∈ E))) := by
    rw [← Fintype.sum_ite_mem, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, duelBit, ite_true, Bool.false_eq_true, ite_false]
    exact congrArg₂ (· + ·) (test_sum _ _ _ _ _ _) (test_sum _ _ _ _ _ _)
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨i,j,rfl⟩ := testOf_exists ha
    obtain ⟨k,l,rfl⟩ := testOf_exists hb
    refine ⟨Finset.univ.filter (fun e => if e.1 then (if e.2 then i else j)
      else (if e.2 then k else l)),?_⟩
    rw [he]
    simp
  · rintro ⟨E,rfl⟩
    exact ⟨_,testOf_mem _ _ _,_,testOf_mem _ _ _,he E⟩

def adaptiveDuels (s C w : ℝ) : Set ℝ :=
  {g | ∃ r ∈ duelPairs s C, ∃ c : Bool → ℝ × ℝ,
    (∀ i, c i ∈ duelPairs s C) ∧ g ∈ strategyGains w r c}

def fixedDuels (s C w : ℝ) : Set ℝ :=
  {g | ∃ r ∈ duelPairs s C, ∃ c ∈ duelPairs s C, g ∈ strategyGains w r (fun _ => c)}

theorem fixedDuels_subset : fixedDuels s C w ⊆ adaptiveDuels s C w := by
  rintro g ⟨r,hr,c,hc,hg⟩
  exact ⟨r,hr,fun _ => c,fun _ => hc,hg⟩

def rootVal (s C w x : ℝ) :=
  leaf s C (pUp s x) (w * pDn s x) + leaf s C (1 - pUp s x) (w * (1 - pDn s x))

private lemma join_branches {d : ℝ × ℝ} (hr : r ∈ duelPairs s C)
    (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c)
    (hd : d ∈ duelPairs s C) (hb : b ∈ bitTests d) :
    duelGain w r a b ∈ adaptiveDuels s C w := by
  refine ⟨r,hr,fun i => if i then c else d,?_,a,ha,b,hb,rfl⟩
  rintro (_|_)
  · exact hd
  · exact hc

private lemma root_mem (hs : 0 < s) (hC : 0 < C) (w : ℝ) (hx : x ∈ Icc (-C) C) :
    rootVal s C w x ∈ adaptiveDuels s C w := by
  obtain ⟨_,hc,_,ha,he⟩ := leaf_witness hs hC (pUp s x) (w * pDn s x)
  obtain ⟨_,hd,_,hb,hf⟩ := leaf_witness hs hC (1 - pUp s x) (w * (1 - pDn s x))
  rw [rootVal, he, hf]
  exact join_branches (w := w) (ends_mem hs hx) hc ha hd hb

private lemma root_bound (hs : 0 < s) (hw : 0 < w) (x : ℝ)
    {d : ℝ × ℝ} (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c)
    (hd : d ∈ duelPairs s C) (hb : b ∈ bitTests d) :
    duelGain w (ends s x) a b ≤ rootVal s C w x :=
  add_le_add (test_le_leaf hs (up_pos s x) (mul_pos hw (dn_pos s x)) hc ha)
    (test_le_leaf hs (sub_pos.mpr (up_lt s x)) (mul_pos hw (sub_pos.mpr (dn_lt s x))) hd hb)

private lemma endpoint_gain {M : ℝ} (hr : r ∈ duelPairs s C) (hw : 0 < w)
    (h : ∀ x ∈ Icc (-C) C, ∀ i ∈ ({a,b} : Set (ℝ × ℝ)),
      ∀ j ∈ ({a,b} : Set (ℝ × ℝ)), duelGain w (ends s x) i j ≤ M) :
    duelGain w r a b ≤ M := by
  obtain ⟨x,hx,hp,hq⟩ := pair_bounds hr
  have ha : a ∈ ({a,b} : Set (ℝ × ℝ)) := by simp
  have hb : b ∈ ({a,b} : Set (ℝ × ℝ)) := by simp
  rcases le_total b.1 a.1 with h1|h1 <;> rcases le_total b.2 a.2 with h2|h2
  · have H := h x hx a ha b hb
    simp only [duelGain, testGain, ends] at H ⊢
    linarith only [H, mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h1),
      mul_nonneg hw.le (mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr h2))]
  · have H := h x hx a ha a ha
    have hp' := hp.2.trans (up_lt _ _).le
    have hq' := hq.2.trans (up_lt _ _).le
    simp only [duelGain, testGain, ends] at H ⊢
    linarith only [H, mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h1),
      mul_nonneg hw.le (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr h2))]
  · have H := h x hx b hb b hb
    have hp' := (dn_pos _ _).le.trans hp.1
    have hq' := (dn_pos _ _).le.trans hq.1
    simp only [duelGain, testGain, ends] at H ⊢
    linarith only [H, mul_nonneg hp' (sub_nonneg.mpr h1),
      mul_nonneg hw.le (mul_nonneg hq' (sub_nonneg.mpr h2))]
  · have H := h (-x) (neg_mem hx) b hb a ha
    simp only [duelGain, testGain, ends, up_neg, dn_neg] at H ⊢
    linarith only [H, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h1),
      mul_nonneg hw.le (mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr h2))]

private lemma continuous_leaf {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ t, 0 < f t) (hg' : ∀ t, 0 < g t) (s C : ℝ) :
    Continuous fun t => leaf s C (f t) (g t) := by
  have ht : Continuous fun t => clippedLead s C (f t) (g t) :=
    continuous_const.max (continuous_const.min
      (((hf.div hg fun t => (hg' t).ne').log fun t => (div_pos (hf' t) (hg' t)).ne').div_const s))
  exact (continuous_const.max (hf.sub hg)).max
    ((hf.mul (continuous_Phi.comp (ht.add continuous_const))).sub
      (hg.mul (continuous_Phi.comp (ht.sub continuous_const))))

private lemma root_max (hC : 0 < C) (hw : 0 < w) (s : ℝ) :
    IsGreatest (rootVal s C w '' Icc (-C) C) (sSup (rootVal s C w '' Icc (-C) C)) := by
  have hp : Continuous (pUp s) := continuous_Phi.comp (continuous_id.add continuous_const)
  have hq : Continuous (pDn s) := continuous_Phi.comp (continuous_id.sub continuous_const)
  have hc : Continuous (rootVal s C w) :=
    (continuous_leaf hp (continuous_const.mul hq) (up_pos s)
      (fun t => mul_pos hw (dn_pos s t)) s C).add
    (continuous_leaf (continuous_const.sub hp) (continuous_const.mul (continuous_const.sub hq))
      (fun t => sub_pos.mpr (up_lt s t)) (fun t => mul_pos hw (sub_pos.mpr (dn_lt s t))) s C)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,neg_nonpos.mpr hC.le,hC.le⟩ hc.continuousOn
  have h : IsGreatest (rootVal s C w '' Icc (-C) C) (rootVal s C w x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm ht
  rwa [h.csSup_eq]

/-- For positive shift, radius and weight, the two adaptive duels attain the
largest value of the clipped formula, at an admissible root lead. -/
theorem adaptiveDuels_isGreatest (hs : 0 < s) (hC : 0 < C) (hw : 0 < w) :
    IsGreatest (adaptiveDuels s C w) (sSup (rootVal s C w '' Icc (-C) C)) ∧
    sSup (rootVal s C w '' Icc (-C) C) ∈ rootVal s C w '' Icc (-C) C := by
  have hm := root_max hC hw s
  refine ⟨⟨?_,?_⟩,hm.1⟩
  · obtain ⟨x,hx,he⟩ := hm.1
    rw [← he]
    exact root_mem hs hC w hx
  · rintro _ ⟨r,hr,c,hc,a,ha,b,hb,rfl⟩
    apply endpoint_gain hr hw
    intro x hx i hi j hj
    apply le_trans _ (hm.2 (show rootVal s C w x ∈ _ from ⟨x,hx,rfl⟩))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact root_bound hs hw x (hc true) ha (hc true) ha
    · exact root_bound hs hw x (hc true) ha (hc false) hb
    · exact root_bound hs hw x (hc false) hb (hc true) ha
    · exact root_bound hs hw x (hc false) hb (hc false) hb

private lemma common_lead (hs : 0 < s) (hx : x ∈ Icc (-C) C) (hy : y ∈ Icc (-C) C) :
    ∃ t ∈ Icc (-C) C, pDn s x * pDn s y = pDn s t ^ 2 ∧
      pUp s x * pUp s y ≤ pUp s t ^ 2 := by
  obtain ⟨z,he,hl⟩ := StopTime.prod_Phi_shift_le
    (J := (Finset.univ : Finset Bool)) Finset.univ_nonempty (T := 2) (by simp) hs.le
    (fun i => (if i then x else y) - s/2)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at he hl
  rw [show x-s/2+s = x+s/2 by ring, show y-s/2+s = y+s/2 by ring] at hl
  have hlow : Phi (-C-s/2) ^ 2 ≤ Phi z ^ 2 := by
    rw [← he, sq]
    exact mul_le_mul (Phi_strictMono.monotone (sub_le_sub_right hx.1 _))
      (Phi_strictMono.monotone (sub_le_sub_right hy.1 _)) (Phi_pos _).le (Phi_pos _).le
  have hhigh : Phi z ^ 2 ≤ Phi (C-s/2) ^ 2 := by
    rw [← he, sq]
    exact mul_le_mul (Phi_strictMono.monotone (sub_le_sub_right hx.2 _))
      (Phi_strictMono.monotone (sub_le_sub_right hy.2 _)) (Phi_pos _).le (Phi_pos _).le
  have h₁ : -C-s/2 ≤ z := by
    by_contra! h
    have hh := Phi_strictMono h
    nlinarith [Phi_pos z]
  have h₂ : z ≤ C-s/2 := by
    by_contra! h
    have hh := Phi_strictMono h
    nlinarith [Phi_pos (C-s/2)]
  refine ⟨z+s/2,⟨by linarith, by linarith⟩,?_,?_⟩
  · simpa only [pDn, add_sub_cancel_right] using he
  · unfold pUp
    rw [show z+s/2+s/2 = z+s by ring]
    exact hl

private lemma direction (hc : c ∈ duelPairs s C) :
    ∃ y ∈ Icc (-C) C, ∀ a ∈ bitTests c, a.1 ≤ a.2 ∨ (a.1 ≤ pUp s y ∧ pDn s y ≤ a.2) := by
  rcases le_total c.2 c.1 with h|h
  · obtain ⟨y,hy,hp,hq⟩ := pair_bounds hc
    refine ⟨y,hy,?_⟩
    rintro t (rfl|rfl|rfl|rfl)
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
    · exact Or.inr ⟨hp.2,hq.1⟩
    · exact Or.inl (sub_le_sub_left h 1)
  · obtain ⟨y,hy,hp,hq⟩ := pair_bounds (other_mem hc)
    refine ⟨y,hy,?_⟩
    rintro t (rfl|rfl|rfl|rfl)
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
    · exact Or.inl h
    · exact Or.inr ⟨hp.2,hq.1⟩

private lemma simple_test_bound (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c)
    (h : a.1 ≤ a.2 ∨ (a.1 ≤ pUp s y ∧ pDn s y ≤ a.2)) (hu : 0 < u) (hv : 0 < v) :
    testGain u v a ≤ max (max 0 (u-v)) (singleGain s u v y) := by
  rcases h with h|h
  · have ht : a.2 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨t,_,_,hq⟩ := pair_bounds hc
      have hl := (dn_pos _ _).le.trans hq.1
      have hh := hq.2.trans (up_lt _ _).le
      rcases ha with rfl|rfl|rfl|rfl
      · exact ⟨le_rfl,zero_le_one⟩
      · exact ⟨zero_le_one,le_rfl⟩
      · exact ⟨hl,hh⟩
      · exact ⟨sub_nonneg.mpr hh,sub_le_self _ hl⟩
    apply le_max_of_le_left
    unfold testGain
    rcases le_total u v with h'|h'
    · apply le_max_of_le_left
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h hu.le |>.trans
        (mul_le_mul_of_nonneg_right h' ht.1))
    · apply le_max_of_le_right
      linarith only [mul_le_mul_of_nonneg_left h hu.le,
        mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr ht.2)]
  · exact le_max_of_le_right (sub_le_sub (mul_le_mul_of_nonneg_left h.1 hu.le)
      (mul_le_mul_of_nonneg_left h.2 hv.le))

private lemma combine_tests {M p q P Q : ℝ} (h0 : 0 ≤ M) (h1 : 1-w ≤ M) (hw : 0 < w)
    (hp : 0 < p) (hp' : p < 1) (hq : q < p) (hQ : 0 < Q) (hQ' : Q < 1)
    (hx : p-w*q ≤ M) (hy : P-w*Q ≤ M)
    (hand : p*P-w*q*Q ≤ M) (hor : 1-(1-p)*(1-P)-w*(1-(1-q)*(1-Q)) ≤ M) :
    max (max 0 (p-w*q)) (p*P-w*q*Q) +
      max (max 0 (1-p-w*(1-q))) ((1-p)*P-w*(1-q)*Q) ≤ M := by
  have hpM := mul_nonneg hp.le h0
  have hd := mul_nonneg hw.le (sub_nonneg.mpr hq.le)
  have hf := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hp').le
  rw [← max_add_add_left, ← max_add_add_left]
  refine max_le (max_le ?_ ?_) ?_
  · rw [add_zero]
    exact max_le (max_le h0 hx) hand
  · rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (max_le (by linarith only [hpM,hd,hf]) (by linarith only [h1])) ?_
    linarith only [hf, mul_le_mul_of_nonneg_left hy hp.le, mul_nonneg hd (sub_nonneg.mpr hQ'.le)]
  · rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (max_le ?_ (by linarith only [hor])) (by linarith only [hy])
    linarith only [hpM, mul_le_mul_of_nonneg_left hy (sub_pos.mpr hp').le, mul_nonneg hd hQ.le]

private lemma fixed_upper {M f : ℝ} (hs : 0 < s) (hw : 0 < w) (hm : 0 ≤ M) (hfull : 1-w ≤ M)
    (hsingle : ∀ t ∈ Icc (-C) C, pUp s t - w*pDn s t ≤ M)
    (hand : ∀ t ∈ Icc (-C) C, pUp s t ^ 2 - w*pDn s t ^ 2 ≤ M)
    (hor : ∀ t ∈ Icc (-C) C, 1-pDn s t ^ 2 - w*(1-pUp s t ^ 2) ≤ M)
    (hf : f ∈ fixedDuels s C w) : f ≤ M := by
  obtain ⟨r,hr,c,hc,a,ha,b,hb,rfl⟩ := hf
  obtain ⟨y,hy,hdir⟩ := direction hc
  apply endpoint_gain hr hw
  intro x hx i hi j hj
  have htest : ∀ t ∈ ({a,b} : Set (ℝ × ℝ)), t ∈ bitTests c := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact ha
    · exact hb
  have hi' := simple_test_bound hc (htest i hi) (hdir i (htest i hi))
    (up_pos s x) (mul_pos hw (dn_pos s x))
  have hj' := simple_test_bound hc (htest j hj) (hdir j (htest j hj))
    (sub_pos.mpr (up_lt s x)) (mul_pos hw (sub_pos.mpr (dn_lt s x)))
  refine (add_le_add hi' hj').trans (combine_tests hm hfull hw (up_pos s x) (up_lt s x)
    (dn_lt_up hs x) (dn_pos s y) (dn_lt s y) (hsingle x hx) (hsingle y hy) ?_ ?_)
  · obtain ⟨t,ht,he,hl⟩ := common_lead hs hx hy
    rw [mul_assoc, he]
    exact (sub_le_sub_right hl _).trans (hand t ht)
  · obtain ⟨t,ht,he,hl⟩ := common_lead hs (neg_mem hx) (neg_mem hy)
    rw [dn_neg, dn_neg] at he
    rw [up_neg, up_neg] at hl
    rw [he]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) hw.le) _).trans
      (hor t ht)

private lemma lead_ratio (hs : 0 < s) : StrictAnti fun t => pUp s t / pDn s t := by
  have hr : StrictAnti fun x => phi x / Phi x := by
    refine strictAnti_of_deriv_neg fun t => ?_
    change deriv (phi / Phi) t < 0
    rw [((hasDerivAt_phi t).div (hasDerivAt_Phi t) (Phi_pos t).ne').deriv]
    have ht : 0 < t * Phi t + phi t := by
      rcases le_or_gt 0 t with h|h
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h (Phi_pos _).le) (phi_pos _)
      · have hm := Phi_neg_lt_mills (neg_pos.mpr h)
        rw [neg_neg, phi_neg, lt_div_iff₀ (neg_pos.mpr h)] at hm
        linarith
    exact div_neg_of_neg_of_pos (by linarith only [mul_pos (phi_pos t) ht]) (pow_pos (Phi_pos t) 2)
  refine strictAnti_of_deriv_neg fun t => ?_
  have hp : HasDerivAt (pUp s) (phi (t+s/2)) t := (hasDerivAt_Phi _).comp_add_const t _
  have hq : HasDerivAt (pDn s) (phi (t-s/2)) t := (hasDerivAt_Phi _).comp_sub_const t _
  change deriv (pUp s / pDn s) t < 0
  rw [(hp.div hq (dn_pos s t).ne').deriv]
  have h := (div_lt_div_iff₀ (Phi_pos _) (Phi_pos _)).mp (hr (by linarith : t-s/2 < t+s/2))
  unfold pUp pDn
  exact div_neg_of_neg_of_pos (by linarith only [h]) (pow_pos (Phi_pos _) 2)

private lemma single_peak (hs : 0 < s) :
    StrictMonoOn (fun x => pUp s x - pDn s x) (Iic 0) ∧
    StrictAntiOn (fun x => pUp s x - pDn s x) (Ici 0) := by
  have he : singleGain s 1 1 = fun x => pUp s x - pDn s x := by
    funext t
    simp [singleGain]
  simpa only [he, div_one, Real.log_one, zero_div] using gain_shape hs one_pos one_pos

private lemma zero_sum (s : ℝ) : pUp s 0 + pDn s 0 = 1 := by
  have h := up_neg s 0
  rw [neg_zero] at h
  linarith

private lemma fixed_one_bound (hs : 0 < s) (hC : 0 < C) :
    ∃ t ∈ Icc (-C) C, ∀ f ∈ fixedDuels s C 1, f ≤ pUp s t ^ 2 - pDn s t ^ 2 := by
  have hp : Continuous (pUp s) := continuous_Phi.comp (continuous_id.add continuous_const)
  have hq : Continuous (pDn s) := continuous_Phi.comp (continuous_id.sub continuous_const)
  have hz : (0:ℝ) ∈ Icc (-C) C := ⟨neg_nonpos.mpr hC.le,hC.le⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩
    ((hp.pow 2).sub (hq.pow 2)).continuousOn
  have h0 : pUp s 0 - pDn s 0 ≤ pUp s t ^ 2 - pDn s t ^ 2 := by
    have h : pUp s 0 ^ 2 - pDn s 0 ^ 2 ≤ pUp s t ^ 2 - pDn s t ^ 2 := hm hz
    rw [sq_sub_sq, zero_sum, one_mul] at h
    exact h
  have hpos := (sub_pos.mpr (dn_lt_up hs 0)).le.trans h0
  refine ⟨t,ht,fun f hf => fixed_upper hs one_pos hpos (by simpa using hpos) ?_ ?_ ?_ hf⟩
  · intro x _
    rw [one_mul]
    apply le_trans _ h0
    rcases le_total x 0 with hx|hx
    · exact (single_peak hs).1.monotoneOn hx self_mem_Iic hx
    · exact (single_peak hs).2.antitoneOn self_mem_Ici hx hx
  · intro x hx
    rw [one_mul]
    exact hm hx
  · intro x hx
    rw [one_mul, show 1 - pDn s x ^ 2 - (1 - pUp s x ^ 2) = pUp s x ^ 2 - pDn s x ^ 2 by ring]
    exact hm hx

private lemma use_true (c : ℝ × ℝ) : c ∈ bitTests c := Or.inr (Or.inr (Or.inl rfl))

private lemma adaptive_improves (hs : 0 < s) (hC : 0 < C) (hx : x ∈ Icc (-C) C) :
    ∃ g ∈ adaptiveDuels s C 1, pUp s x ^ 2 - pDn s x ^ 2 < g := by
  have hc : C ∈ Icc (-C) C := ⟨by linarith,le_rfl⟩
  have hn := ends_mem hs (neg_mem hc)
  rcases hx.2.lt_or_eq with h|rfl
  · have hm := ends_mem hs hx
    refine ⟨_, join_branches hm hm (use_true _) hn (use_true _),?_⟩
    have hl := (div_lt_div_iff₀ (dn_pos s (-x)) (dn_pos s (-C))).mp
      (lead_ratio hs (neg_lt_neg h))
    rw [up_neg s x, dn_neg s x] at hl
    simp only [duelGain, testGain, ends]
    linarith only [hl]
  · have hz := ends_mem hs (show (0:ℝ) ∈ Icc (-x) x from ⟨neg_nonpos.mpr hC.le,hC.le⟩)
    refine ⟨_, join_branches hz (ends_mem hs hc) (use_true _) hn (use_true _),?_⟩
    have hsum : 0 < pUp s x + pDn s x - 1 := by
      have h : pUp s (-x) < pUp s x := Phi_strictMono (by linarith)
      rw [up_neg] at h
      linarith
    have hdiff : pUp s x - pDn s x < pUp s 0 - pDn s 0 :=
      (single_peak hs).2 self_mem_Ici hC.le hC
    simp only [duelGain, testGain, ends, up_neg, dn_neg]
    linarith only [mul_pos hsum (sub_pos.mpr hdiff),
      congrArg (fun t => t * pUp s x) (zero_sum s),
      congrArg (fun t => t * pDn s x) (zero_sum s), zero_sum s]

/-- At weight one, for every positive shift and radius, an adaptive event
strictly exceeds every fixed event. -/
theorem fixed_lt_adaptive (hs : 0 < s) (hC : 0 < C) :
    ∃ g ∈ adaptiveDuels s C 1, ∀ f ∈ fixedDuels s C 1, f < g := by
  obtain ⟨t,ht,hm⟩ := fixed_one_bound hs hC
  obtain ⟨g,hg,hgt⟩ := adaptive_improves hs hC ht
  exact ⟨g,hg,fun f hf => (hm f hf).trans_lt hgt⟩

private lemma ratio_gt_one (hs : 0 < s) (C : ℝ) : 1 < pUp s (-C) / pDn s (-C) :=
  (one_lt_div (dn_pos s (-C))).mpr (dn_lt_up hs _)

private lemma pair_pos (hr : r ∈ duelPairs s C) : 0 < r.1 ∧ 0 < r.2 := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hr
  exact ⟨Phi_pos _, Phi_pos _⟩

private lemma test_ratio (hs : 0 < s) (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c) :
    0 ≤ a.2 ∧ a.1 ≤ (pUp s (-C) / pDn s (-C)) * a.2 := by
  have h {d : ℝ × ℝ} (hd : d ∈ duelPairs s C) :
      0 ≤ d.2 ∧ d.1 ≤ (pUp s (-C) / pDn s (-C)) * d.2 := by
    obtain ⟨x,hx,hp,hq⟩ := pair_bounds hd
    have h0 := (pair_pos hd).2
    refine ⟨h0.le,(div_le_iff₀ h0).mp (le_trans ?_ ((lead_ratio hs).antitone hx.1))⟩
    exact div_le_div₀ (up_pos _ _).le hp.2 (dn_pos _ _) hq.1
  rcases ha with rfl|rfl|rfl|rfl
  · simp
  · simpa using (ratio_gt_one hs C).le
  · exact h hc
  · exact h (other_mem hc)

private lemma branch_nonpos (hs : 0 < s) (hr : r ∈ duelPairs s C)
    (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c)
    (hw : r.1 * (pUp s (-C) / pDn s (-C)) ≤ w*r.2) :
    testGain r.1 (w*r.2) a ≤ 0 := by
  obtain ⟨hn,h⟩ := test_ratio hs hc ha
  apply sub_nonpos.mpr
  apply (mul_le_mul_of_nonneg_left h (pair_pos hr).1.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw hn

private lemma empty_test (c : ℝ × ℝ) : (0,0) ∈ bitTests c := Or.inl rfl

/-- For positive shift and radius, at weights at least the largest one-duel
likelihood ratio, a fixed comparison suffices. -/
theorem adaptive_eq_fixed (hs : 0 < s) (hC : 0 < C)
    (hw : pUp s (-C) / pDn s (-C) ≤ w) :
    ∀ g ∈ adaptiveDuels s C w, ∃ f ∈ fixedDuels s C w, g ≤ f := by
  rintro _ ⟨r,hr,c,hc,a,ha,b,hb,rfl⟩
  have hw' : 0 < w := (div_pos (up_pos s 0) (dn_pos s 0)).trans_le
    (((lead_ratio hs).antitone (neg_nonpos.mpr hC.le)).trans hw)
  have small {d t e : ℝ × ℝ} (hd : d ∈ duelPairs s C) (h : d.1 ≤ d.2)
      (ht : t ∈ duelPairs s C) (he : e ∈ bitTests t) : testGain d.1 (w*d.2) e ≤ 0 := by
    apply branch_nonpos hs hd ht he
    rw [mul_comm d.1]
    exact mul_le_mul hw h (pair_pos hd).1.le hw'.le
  rcases le_total r.1 r.2 with h|h
  · refine ⟨_,⟨r,hr,c false,hc false,_,empty_test _,_,hb,rfl⟩,?_⟩
    unfold duelGain
    refine add_le_add ?_ le_rfl
    simpa [testGain] using small hr h (hc true) ha
  · refine ⟨_,⟨r,hr,c true,hc true,_,ha,_,empty_test _,rfl⟩,?_⟩
    unfold duelGain
    exact add_le_add le_rfl (by
      simpa [testGain, other] using small (other_mem hr) (sub_le_sub_left h 1) (hc false) hb)

def fixedVal (s w t : ℝ) :=
  max (max (max 0 (1-w)) (pUp s t - w*pDn s t))
    (max (pUp s t ^ 2 - w*pDn s t ^ 2) (1-pDn s t ^ 2 - w*(1-pUp s t ^ 2)))

private lemma full_test (c : ℝ × ℝ) : (1,1) ∈ bitTests c := Or.inr (Or.inl rfl)

private lemma fixed_witness (hs : 0 < s) (hx : x ∈ Icc (-C) C) (w : ℝ) :
    fixedVal s w x ∈ fixedDuels s C w := by
  have h := ends_mem hs hx
  have hn := ends_mem hs (neg_mem hx)
  have hm {a b : ℝ} (ha : a ∈ fixedDuels s C w) (hb : b ∈ fixedDuels s C w) :
      max a b ∈ fixedDuels s C w := by
    rcases max_choice a b with e|e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb
  refine hm (hm (hm ?_ ?_) ?_) (hm ?_ ?_)
  · exact ⟨_,h,_,h,_,empty_test _,_,empty_test _,by simp [duelGain,testGain]⟩
  · refine ⟨_,h,_,h,_,full_test _,_,full_test _,?_⟩
    simp only [duelGain,testGain]
    ring
  · exact ⟨_,h,_,h,_,full_test _,_,empty_test _,by simp [duelGain,testGain,ends]⟩
  · refine ⟨_,h,_,h,_,use_true _,_,empty_test _,?_⟩
    simp only [duelGain,testGain,ends]
    ring
  · refine ⟨_,hn,_,hn,_,full_test _,_,use_true _,?_⟩
    simp only [duelGain,testGain,ends,up_neg,dn_neg]
    ring

/-- At every positive weight, for positive shift and radius, the fixed
profile is attained with one common lead. -/
theorem fixedDuels_isGreatest (hs : 0 < s) (hC : 0 < C) (hw : 0 < w) :
    IsGreatest (fixedDuels s C w) (sSup (fixedVal s w '' Icc (-C) C)) ∧
    sSup (fixedVal s w '' Icc (-C) C) ∈ fixedVal s w '' Icc (-C) C := by
  have hp : Continuous (pUp s) := continuous_Phi.comp (continuous_id.add continuous_const)
  have hq : Continuous (pDn s) := continuous_Phi.comp (continuous_id.sub continuous_const)
  have hc : Continuous (fixedVal s w) := by
    unfold fixedVal
    fun_prop
  have hz : (0:ℝ) ∈ Icc (-C) C := ⟨neg_nonpos.mpr hC.le,hC.le⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ hc.continuousOn
  have him : IsGreatest (fixedVal s w '' Icc (-C) C) (fixedVal s w x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [him.csSup_eq]
  refine ⟨⟨fixed_witness hs hx w,?_⟩,him.1⟩
  intro f hf
  exact fixed_upper hs hw (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    (fun t ht => (le_max_of_le_left (le_max_right _ _)).trans (hm ht))
    (fun t ht => (le_max_of_le_right (le_max_left _ _)).trans (hm ht))
    (fun t ht => (le_max_of_le_right (le_max_right _ _)).trans (hm ht)) hf

private lemma accept_all (hs : 0 < s) (hr : r ∈ duelPairs s C)
    (hc : c ∈ duelPairs s C) (ha : a ∈ bitTests c)
    (h : (pUp s (-C) / pDn s (-C)) * r.2 ≤ r.1) :
    testGain r.1 (1*r.2) a ≤ testGain r.1 (1*r.2) (1,1) := by
  have hswap : (c.2,c.1) ∈ duelPairs s C := by
    obtain ⟨t,ht,x,hx,y,hy,rfl⟩ := hc
    exact ⟨t,ht,y,hy,x,hx,rfl⟩
  have htest : (1-a.2,1-a.1) ∈ bitTests (c.2,c.1) := by
    rcases ha with rfl|rfl|rfl|rfl
    · simpa using full_test (c.2,c.1)
    · simpa using empty_test (c.2,c.1)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simpa [other] using use_true (c.2,c.1)
  obtain ⟨hn,hrev⟩ := test_ratio hs hswap htest
  dsimp only at hn hrev
  simp only [testGain]
  linarith only [mul_le_mul_of_nonneg_left hrev (pair_pos hr).2.le,
    mul_le_mul_of_nonneg_right h hn]

private lemma below_square (hs : 0 < s) (hC : 0 < C)
    (hw : w < (pUp s (-C) / pDn s (-C)) ^ 2) :
    ∃ g ∈ adaptiveDuels s C w, 0 < g := by
  have hn := ends_mem hs (show -C ∈ Icc (-C) C from ⟨le_rfl, by linarith⟩)
  refine ⟨_,join_branches hn hn (use_true _) hn (empty_test _),?_⟩
  rw [div_pow, lt_div_iff₀ (pow_pos (dn_pos _ _) _)] at hw
  simp only [duelGain,testGain,ends]
  linarith only [hw]

/-- For positive shift and radius, each admissible tree loses at some
weight at least one, even allowing its event to depend on the weight. -/
theorem no_single_strategy (hs : 0 < s) (hC : 0 < C) (hr : r ∈ duelPairs s C)
    {d : Bool → ℝ × ℝ} (hd : ∀ i, d i ∈ duelPairs s C) :
    ∃ w ≥ 1, ∃ g ∈ adaptiveDuels s C w, ∀ f ∈ strategyGains w r d, f < g := by
  let L := pUp s (-C) / pDn s (-C)
  obtain ⟨g,hg,hm⟩ := fixed_lt_adaptive hs hC
  by_cases h : L * r.2 ≤ r.1
  · refine ⟨1,le_rfl,g,hg,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact lt_of_le_of_lt (add_le_add (accept_all hs hr (hd true) ha h) le_rfl)
      (hm _ ⟨r,hr,d false,hd false,_,full_test _,b,hb,rfl⟩)
  by_cases h' : L * (other r).2 ≤ (other r).1
  · refine ⟨1,le_rfl,g,hg,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact lt_of_le_of_lt (add_le_add le_rfl (accept_all hs (other_mem hr) (hd false) hb h'))
      (hm _ ⟨r,hr,d true,hd true,a,ha,_,full_test _,rfl⟩)
  let M := max 1 (max (r.1/r.2) ((other r).1/(other r).2))
  have hL : 1 < L := ratio_gt_one hs C
  have hL0 := zero_lt_one.trans hL
  have hM : M < L := max_lt hL (max_lt
    ((div_lt_iff₀ (pair_pos hr).2).mpr (lt_of_not_ge h))
    ((div_lt_iff₀ (pair_pos (other_mem hr)).2).mpr (lt_of_not_ge h')))
  have hsq : M * L < L ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right hM hL0
  obtain ⟨g',hg',hg0⟩ := below_square hs hC hsq
  refine ⟨M * L, one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL.le,g',hg',?_⟩
  have bound {t : ℝ × ℝ} (ht : t ∈ duelPairs s C) (h : t.1/t.2 ≤ M) :
      t.1 * L ≤ M * L * t.2 := by
    rw [mul_right_comm M]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pair_pos ht).2).mp h) hL0.le
  rintro _ ⟨a,ha,b,hb,rfl⟩
  apply lt_of_le_of_lt _ hg0
  exact add_nonpos
    (branch_nonpos hs hr (hd true) ha (bound hr (le_max_of_le_right (le_max_left _ _))))
    (branch_nonpos hs (other_mem hr) (hd false) hb
      (bound (other_mem hr) (le_max_of_le_right (le_max_right _ _))))

open WinnerAllScores

variable {m N k : ℕ} {z : ℝ}

/-- Winner probabilities for two real utility columns with the same shared rows. -/
def panelPairs (N k : ℕ) (z : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ b ∈ blockScores 2 (N-k) N, ∃ u ∈ blockScores 2 k N, ∃ v ∈ blockScores 2 k N,
    r = (winProb (z/N) (b+u) 0, winProb (z/N) (b+v) 0)}

private def blockLead (N : ℕ) (z : ℝ) (b : Fin 2 → ℝ) :=
  (b 0 - b 1) / (√2 * (z/N))

private lemma block_range (hm : 0 < m) (hN : 0 < N) (hz : 0 < z) :
    blockLead N z '' blockScores 2 m N = Icc (-(m/(√2*z))) (m/(√2*z)) := by
  have hD : 0 < √2 * z := by positivity
  have hm' : (0:ℝ) < m := by positivity
  have hn : (0:ℝ) < N := by positivity
  ext x
  constructor
  · rintro ⟨b,⟨f,hf,he⟩,rfl⟩
    have hb (i : Fin 2) : (∑ j, f j i) ∈ Icc (0:ℝ) (m:ℝ) := by
      refine ⟨Finset.sum_nonneg fun j _ => (hf j i).1, ?_⟩
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hf j i).2)
    have h : blockLead N z b = ((∑ j, f j 0) - ∑ j, f j 1) / (√2*z) := by
      rw [blockLead, he, he]
      field_simp
    rw [h, ← neg_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith [(hb 0).1,(hb 1).2]) hD.le,
      div_le_div_of_nonneg_right (by linarith [(hb 0).2,(hb 1).1]) hD.le⟩
  · rintro ⟨hl,hu⟩
    rw [← neg_div, div_le_iff₀ hD] at hl
    rw [le_div_iff₀ hD] at hu
    let d := x * (√2*z) / m
    have hd : -1 ≤ d := (le_div_iff₀ hm').mpr (by linarith)
    have hd' : d ≤ 1 := (div_le_iff₀ hm').mpr (by linarith)
    let f : Fin 2 → ℝ := fun i => if i = 0 then (1+d)/2 else (1-d)/2
    refine ⟨fun i => m * f i / N, ⟨fun _ => f,?_,?_⟩,?_⟩
    · intro _ i
      by_cases hi : i = 0 <;> simp only [f,hi,ite_true,ite_false,Set.mem_Icc] <;>
        constructor <;> linarith
    · intro i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · simp only [blockLead, f, d, ite_true, one_ne_zero, ite_false]
      field_simp
      ring

/-- For two candidates, positive noise scale and a patient replacing strictly
between zero and all rows, the scaled interval description holds in both directions. -/
theorem panelPairs_eq_duelPairs (hk : 0 < k) (hkN : k < N) (hz : 0 < z) :
    panelPairs N k z = duelPairs (√2*k/z) (((N:ℝ)-k)/(√2*z)) := by
  have hN := hk.trans hkN
  have hσ : 0 < z / N := by positivity
  have hscale : √2 * k / z / 2 = (k:ℝ)/(√2*z) := by
    have h : (√2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [congrArg (fun t : ℝ => t*k) h]
  have law (b u : Fin 2 → ℝ) :
      winProb (z/N) (b+u) 0 = Phi (blockLead N z b + blockLead N z u) := by
    rw [winProb_two_zero hσ]
    simp only [blockLead, Pi.add_apply]
    congr 1
    ring
  have hshared := block_range (Nat.sub_pos_of_lt hkN) hN hz
  rw [Nat.cast_sub hkN.le] at hshared
  have hpatient := block_range hk hN hz
  ext r
  simp only [panelPairs, duelPairs, Set.mem_ofPred_eq, law, hscale, ← hshared, ← hpatient]
  constructor
  · rintro ⟨b,hb,u,hu,v,hv,he⟩
    exact ⟨_,⟨b,hb,rfl⟩,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,he⟩
  · rintro ⟨_,⟨b,hb,rfl⟩,_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,he⟩
    exact ⟨b,hb,u,hu,v,hv,he⟩

end DPLean.TwoDuels

end
