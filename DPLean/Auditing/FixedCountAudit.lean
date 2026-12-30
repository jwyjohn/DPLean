import DPLean.Auditing.OneRun

/-!
# Guessing patients after one release with a fixed training count

| Choice | Meaning |
| --- | --- |
| Sampling | The training set S is uniform among the h element subsets of n candidates. |
| Privacy unit | A candidate is one patient. All records of that patient move together. |
| Adjacency | Exchange one included patient for one excluded patient. |
| Observer | The auditor sees one release and reports a set G of patients guessed present. |
| Score | Success means that the overlap J of S and G reaches the given threshold. |
| Construction | A channel releases a guess set of size r. Its law depends on the threshold v. |

## Statements

The candidates form a finite type of size n. The output space is any measurable space.
On each input of size h the law is a probability measure. The exchange inequality holds
for every measurable event. The guess function has measurable fibres. Each restriction
on the number of guesses holds almost surely for each such input.

For fixed r put E = exp(ε). On indices j from 0 through r, normalize the weights
`C(h,j) C(n-h,r-j) E^j` to obtain P(j). Write B for the sum of P(j) from v through r.
The number of exchanges that decrease the overlap is `α(j) = j (n-h-(r-j))` on its
support. The factors in this expression use natural subtraction. Put
`K = B (1-B) / (α(v) P(v))` and `D = h (n-h)`.

* `fixedCount_upper` bounds the probability of success for at most r guesses by
  `min 1 (B + δ D K)`. The conditions are h and r at most n and
  `max(0,h+r-n) < v ≤ min(h,r)` (the predicate `InteriorCut`). They imply
  `1 ≤ h < n` and `1 ≤ r < n`. The numbers r and v are fixed before the release. The
  excluded thresholds are trivial. For `v ≤ max(0,h+r-n)` every set of r names succeeds,
  and for `v > min(h,r)` no set of at most r names succeeds. The upper bound only needs the stated exchange
  inequalities, for real ε and δ.
* `fixedCount_attained` constructs a channel reaching this value for the same counts,
  ε ≥ 0 and δ ≥ 0. Thus this is the maximum for each fixed threshold, including δ = 0.
* `fixedCount_variable` allows h from 0 through n, a nonempty set R of sizes from 0
  through n and any predetermined natural threshold V(k) for each size k. Under the
  same law, exchange and measurability conditions, with the reported size in R, the
  bound is `max B(k) + δ D max K(k)`, taking both maxima over R. Constant events have
  K(k) = 0. For δ = 0 only the largest tail remains. This is only an upper bound. It has
  no cap at 1 and need not be attained.
* `fixedCount_perfect` evaluates the bound at r = v = h for `0 < h < n`, real ε
  and δ ≤ 1. The value is `δ + (1-δ) / ∑ t, C(h,t) C(n-h,t) exp(-ε)^t`
  with t from 0 through h.
* `twoPatient_gap` uses a separate adjacency. For every ε > 0 a channel on all subsets
  of two candidates satisfies pure add/remove privacy and names one candidate. For a
  uniform singleton input its success probability is `1 - exp(-ε)/2 > E/(1+E)`.

## Proof

Filling G to size r can only increase J. Detailed balance gives a Stein equation for
the tilted overlap law. The two cumulative sums divided by the boundary flow move in
opposite directions. This bounds the test function by K. Reversing each directed
exchange in the sum of the privacy inequalities gives the two terms of the equation.
The attaining law mixes the tilted distribution on guess sets with its conditional
law given success. Only exchanges crossing the threshold contribute positive excess.

## Scope and interpretation (not in Lean)

The construction specifies a channel. It gives no training algorithm or power guarantee.
An exchange can be reversed, so the exchange inequality holds in both directions. An
exchange is one removal and one addition. Thus add/remove (ε, δ) privacy on subsets of
every size implies exchange privacy with parameters `(2ε, (1+exp(ε))δ)`.
Only names of patients guessed present are scored. Guesses of absence are not covered.
The count is a count of patients. Copies of an inclusion bit describe one secret.
With a constant release and k ≥ 1 copies of a fair bit, always guessing the same
fixed bit for every copy gives probability 1/2 of getting them all right. For a fixed
patient count the ceiling is independent of the number of records per patient.

Numerical, not in Lean. For n = 4, h = 2, E = 2, δ = 1/20, R = {1,2} and V(k) = k
the variable size bound is 547/780. It need not be attained. Scaling the test for
size 2 by 26/27 gives both tests the same cost D K = 2/3 and bounds success by 7/10,
which size 1 reaches.

Numerical, not in Lean. At level 5% and δ = 10⁻⁶, for 100 candidates and 50
included, perfect guesses give an exchange ceiling of 6.103. For an add/remove claim,
using exchange parameters `(2ε, (1+exp(ε))δ)` gives 3.051. This is below 3.493, the
ceiling for 100 independent fair bits that are all guessed correctly. Among the designs
with 100 candidates and perfect guesses with r = h, the exchange ceiling is largest at
h = 50. These numbers do not compare the power of training procedures.

## Prior work (not in Lean)

Nothing printed is contradicted. Theorem 5.2 and Corollary 5.4 of arXiv 2305.08846v1
use independent fair inclusion bits. Theorem 9 of arXiv 2410.22235v1 uses a uniform
secret on a product space. A fixed count of included patients lies outside that
independence hypothesis. The two patient example concerns using the binomial bound
outside its hypotheses. Appendix A of arXiv 2305.08846v1 is the natural comparison.
It includes one example of each pair, with independent choices across the pairs, and
uses replacement privacy. The two designs are compared for perfect guesses in
`AuditDesignComparison.lean`. Random half splits
appear in arXiv 2506.15349v1 and arXiv 2507.15836v1.

For δ = 0 the tilt is the ordinary Fisher noncentral hypergeometric law. Perfect
recovery in that case also follows from Theorems 6.1 and 6.2 of arXiv 1109.6761v1
on the distance regular Johnson graph. For h = 1 and δ = 0 the attaining channel is the
subset mechanism of local privacy (arXiv 1607.08025), with success probability
`r E / (r E + n - r)`. Definition 1 and Theorem 1 of arXiv 2501.13278v1 study the same
exchange privacy for a secret subset of fixed size, with accuracy measured by the
distance between the subsets. They bound δ from both sides, with a gap, and give no
formula for the largest success probability. The δ term uses the method of the library's
one run audit. We did not find the general fixed count formula in the search of
30 December 2026. This is a small exact answer, of medium importance at most.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace DPLean.FixedCountAudit

open private dp_function real_sum_dirac from DPLean.Auditing.OneRun

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {n h r v j : ℕ} {ε δ : ℝ}

/-- The nontrivial thresholds for the overlap of sets of sizes h and r. -/
def InteriorCut (n h r v : ℕ) : Prop := h + r - n < v ∧ v ≤ min h r

/-- Exchange privacy is required only on the layer of size h. -/
def ExchangeDP (h : ℕ) (ε δ : ℝ) (M : Finset ι → Measure Ω) : Prop :=
  ∀ S, #S = h → ∀ i ∈ S, ∀ l ∉ S, ∀ A, MeasurableSet A →
    (M S).real A ≤ Real.exp ε * (M (insert l (S.erase i))).real A + δ

/-- Average success under a uniform training subset. The threshold may depend on the number of guesses. -/
noncomputable def splitPower (h : ℕ) (M : Finset ι → Measure Ω) (G : Ω → Finset ι) (V : ℕ → ℕ) : ℝ :=
  (∑ S ∈ powersetCard h univ, (M S).real {ω | V #(G ω) ≤ #(S ∩ G ω)}) /
    (Fintype.card ι).choose h

noncomputable def overlapWeight (n h r : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  h.choose j * ((n - h).choose (r - j) : ℝ) * Real.exp ε ^ j

noncomputable def overlapZ (n h r : ℕ) (ε : ℝ) : ℝ :=
  ∑ j ∈ range (r + 1), overlapWeight n h r ε j

noncomputable def overlapPoint (n h r : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  overlapWeight n h r ε j / overlapZ n h r ε

noncomputable def overlapTail (n h r : ℕ) (ε : ℝ) (v : ℕ) : ℝ :=
  ∑ j ∈ Ico v (r + 1), overlapPoint n h r ε j

/-- Exchanges that decrease the overlap. The second factor counts patients outside both sets. -/
def downCount (n h r j : ℕ) : ℝ := j * ((n - h - (r - j) : ℕ) : ℝ)

private def upCount (h r j : ℕ) : ℝ := ((h - j : ℕ) : ℝ) * ((r - j : ℕ) : ℝ)

noncomputable def cutCost (n h r : ℕ) (ε : ℝ) (v : ℕ) : ℝ :=
  overlapTail n h r ε v * (1 - overlapTail n h r ε v) /
    (downCount n h r v * overlapPoint n h r ε v)

noncomputable def splitBound (n h r v : ℕ) (ε δ : ℝ) : ℝ :=
  min 1 (overlapTail n h r ε v + δ * (h * ((n - h : ℕ) : ℝ)) * cutCost n h r ε v)

private lemma weight_pos_on {i : ℕ} (hh : h ≤ n) (hi : h + r - n ≤ i) (hib : i ≤ min h r)
    (ε : ℝ) : 0 < overlapWeight n h r ε i := by
  have := Nat.choose_pos (show i ≤ h by omega)
  have := Nat.choose_pos (show r - i ≤ n - h by omega)
  unfold overlapWeight
  positivity

private lemma overlapZ_pos (hh : h ≤ n) (hr : r ≤ n) (ε : ℝ) : 0 < overlapZ n h r ε := by
  refine sum_pos' (fun i _ => by unfold overlapWeight; positivity)
    ⟨min h r, mem_range.mpr (by omega), weight_pos_on hh (by omega) le_rfl ε⟩

private lemma overlap_nonneg (n h r : ℕ) (ε : ℝ) (i : ℕ) : 0 ≤ overlapPoint n h r ε i := by
  unfold overlapPoint overlapWeight overlapZ
  exact div_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold overlapWeight; positivity)

private lemma overlap_pos (hh : h ≤ n) (hr : r ≤ n) (hi : h + r - n ≤ j)
    (hb : j ≤ min h r) (ε : ℝ) : 0 < overlapPoint n h r ε j :=
  div_pos (weight_pos_on hh hi hb ε) (overlapZ_pos hh hr ε)

private lemma overlap_total (hh : h ≤ n) (hr : r ≤ n) (ε : ℝ) :
    ∑ j ∈ range (r + 1), overlapPoint n h r ε j = 1 := by
  unfold overlapPoint
  rw [← sum_div]
  exact div_self (overlapZ_pos hh hr ε).ne'

private lemma overlap_split (hh : h ≤ n) (hr : r ≤ n) (hj : j ≤ r + 1) (ε : ℝ) :
    ∑ i ∈ range j, overlapPoint n h r ε i + overlapTail n h r ε j = 1 := by
  rw [overlapTail, sum_range_add_sum_Ico _ hj, overlap_total hh hr]

private lemma overlap_tail_bounds (hh : h ≤ n) (hr : r ≤ n) (hv : InteriorCut n h r v) (ε : ℝ) :
    0 < overlapTail n h r ε v ∧ overlapTail n h r ε v ≤ 1 := by
  obtain ⟨ha, hb⟩ := hv
  constructor
  · exact sum_pos' (fun _ _ => overlap_nonneg _ _ _ _ _)
      ⟨v, mem_Ico.mpr ⟨le_rfl, by omega⟩, overlap_pos hh hr ha.le hb ε⟩
  · exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => overlap_nonneg _ _ _ _ _))
      (overlap_split hh hr (j := v) (by omega) ε).le

private lemma flow_pos (hh : h ≤ n) (hr : r ≤ n) (hv : InteriorCut n h r v) (ε : ℝ) :
    0 < downCount n h r v * overlapPoint n h r ε v := by
  obtain ⟨ha, hb⟩ := hv
  refine mul_pos ?_ (overlap_pos hh hr ha.le hb ε)
  have : 0 < n - h - (r - v) := by omega
  have : 0 < v := by omega
  unfold downCount
  positivity

private lemma overlap_balance (n h r : ℕ) (ε : ℝ) {i : ℕ} (hi : i < r) :
    downCount n h r (i+1) * overlapPoint n h r ε (i+1) =
      Real.exp ε * upCount h r i * overlapPoint n h r ε i := by
  have x : (h.choose (i+1) : ℝ) * ↑(i+1) = h.choose i * ((h-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq h i
  have y : ((n-h).choose (r-i-1) : ℝ) * ↑(n-h-(r-i-1)) =
      (n-h).choose (r-i) * ((r-i : ℕ) : ℝ) := by
    have eq := Nat.choose_succ_right_eq (n-h) (r-i-1)
    rw [show r-i-1+1 = r-i by omega] at eq
    exact_mod_cast eq.symm
  unfold downCount upCount overlapPoint overlapWeight
  rw [show r-(i+1) = r-i-1 by omega, pow_succ]
  have xy := congrArg₂ (· * ·) x y
  linear_combination (Real.exp ε ^ (i+1) / overlapZ n h r ε) * xy

private lemma cut_ratios (hh : h ≤ n) (hr : r ≤ n) (ha : h + r - n < j)
    (hb : j < min h r) (ε : ℝ) :
    let P := overlapPoint n h r ε
    let C := fun i => downCount n h r i * P i
    (∑ i ∈ range j, P i) / C j ≤ (∑ i ∈ range (j+1), P i) / C (j+1) ∧
    overlapTail n h r ε (j+1) / C (j+1) ≤ overlapTail n h r ε j / C j := by
  intro P C
  let D := downCount n h r
  let A := fun i => Real.exp ε * upCount h r i
  have hd : Monotone D := by
    intro a b hab
    simp only [D, downCount]
    gcongr
  have hu : Antitone A := by
    intro a b hab
    simp only [A, upCount]
    gcongr
  have hD : 0 ≤ D j := by unfold D downCount; positivity
  have hA : 0 ≤ A j := by unfold A upCount; positivity
  have hp : ∀ i, 0 ≤ P i := overlap_nonneg _ _ _ _
  have hbal : ∀ i < r, A i * P i = D (i+1) * P (i+1) :=
    fun i hi => (overlap_balance n h r ε hi).symm
  have hc : 0 < C j := flow_pos hh hr ⟨ha, hb.le⟩ ε
  have hc' : 0 < C (j+1) := flow_pos hh hr ⟨by omega, hb⟩ ε
  have help : ∀ x y : ℝ, A j * x ≤ D j * y → x / C j ≤ y / C (j+1) := by
    intro x y hxy
    rw [div_le_div_iff₀ hc hc']
    change x * (D (j+1) * P (j+1)) ≤ y * (D j * P j)
    rw [← hbal j (by omega)]
    convert mul_le_mul_of_nonneg_right hxy (hp j) using 1 <;> ring
  constructor
  · apply help
    rw [sum_range_succ', mul_add, mul_sum, mul_sum]
    refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (mul_nonneg hD (hp 0))
    have hij := mem_range.mp hi
    calc A j * P i ≤ A i * P i := mul_le_mul_of_nonneg_right (hu hij.le) (hp _)
      _ = D (i+1) * P (i+1) := hbal i (by omega)
      _ ≤ D j * P (i+1) := mul_le_mul_of_nonneg_right (hd hij) (hp _)
  · rw [div_le_div_iff₀ hc' hc]
    have key : D j * overlapTail n h r ε (j+1) ≤ A j * overlapTail n h r ε j := by
      change D j * (∑ i ∈ Ico (j+1) (r+1), P i) ≤ A j * (∑ i ∈ Ico j (r+1), P i)
      rw [← sum_Ico_add' P j r 1, sum_Ico_succ_top (show j ≤ r by omega),
        mul_add, mul_sum, mul_sum]
      refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (mul_nonneg hA (hp r))
      obtain ⟨hji, hir⟩ := mem_Ico.mp hi
      calc D j * P (i+1) ≤ D (i+1) * P (i+1) :=
              mul_le_mul_of_nonneg_right (hd (by omega)) (hp _)
        _ = A i * P i := (hbal i hir).symm
        _ ≤ A j * P i := mul_le_mul_of_nonneg_right (hu hji) (hp _)
    have ce : C (j+1) = A j * P j := (hbal j (by omega)).symm
    rw [ce, show C j = D j * P j from rfl]
    convert mul_le_mul_of_nonneg_right key (hp j) using 1 <;> ring

private lemma overlap_stein (hh : h ≤ n) (hr : r ≤ n) (hv : InteriorCut n h r v) (ε : ℝ) :
    ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧ (∀ j, H j ≤ cutCost n h r ε v) ∧
      ∀ j, h + r - n ≤ j → j ≤ min h r →
        downCount n h r j * H j - Real.exp ε * upCount h r j * H (j+1) =
          (if v ≤ j then 1 else 0) - overlapTail n h r ε v := by
  classical
  let P := overlapPoint n h r ε
  let L := fun i => ∑ k ∈ range i, P k
  let U := overlapTail n h r ε
  let B := U v
  let C := fun i => downCount n h r i * P i
  have hp : ∀ i, 0 ≤ P i := overlap_nonneg _ _ _ _
  have hc : ∀ i, 0 ≤ C i := fun i => mul_nonneg (by unfold downCount; positivity) (hp i)
  have hl : ∀ i, 0 ≤ L i := fun _ => sum_nonneg fun _ _ => hp _
  have hu : ∀ i, 0 ≤ U i := fun _ => sum_nonneg fun _ _ => hp _
  have hB : 0 ≤ B := hu _
  have hB' : 0 ≤ 1 - B := sub_nonneg.mpr (overlap_tail_bounds hh hr hv ε).2
  have hcv : 0 < C v := flow_pos hh hr hv ε
  have hmax : 0 ≤ cutCost n h r ε v := div_nonneg (mul_nonneg hB hB') hcv.le
  obtain ⟨ha, hb⟩ := hv
  have splitP : ∀ i ≤ r + 1, L i + U i = 1 := fun _ hi => overlap_split hh hr hi ε
  have hlv : L v = 1 - B := eq_sub_of_add_eq (splitP v (by omega))
  let W := fun i => if i ≤ v then B * L i else (1 - B) * U i
  let H := fun i => if InteriorCut n h r i then W i / C i else 0
  have low : ∀ i, h + r - n < i → ∀ k, i ≤ k → k ≤ v → L i / C i ≤ L k / C k := by
    intro i hi k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro hkv
      exact (ih (by omega)).trans (cut_ratios hh hr (j := k) (by omega) (by omega) ε).1
  have high : ∀ i, v ≤ i → i ≤ min h r → U i / C i ≤ U v / C v := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      intro hib
      exact (cut_ratios hh hr (j := i) (by omega) hib ε).2.trans (ih (by omega))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    simp only [H, W]
    split_ifs
    · exact div_nonneg (mul_nonneg hB (hl _)) (hc _)
    · exact div_nonneg (mul_nonneg hB' (hu _)) (hc _)
    · exact le_rfl
  · intro i
    change H i ≤ B * (1 - B) / C v
    simp only [H, W]
    split_ifs with hi hiv
    · rw [mul_div_assoc, mul_div_assoc]
      have h := low i hi.1 v hiv le_rfl
      rw [hlv] at h
      exact mul_le_mul_of_nonneg_left h hB
    · rw [mul_div_assoc, mul_comm B, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (high i (by omega) hi.2) hB'
    · exact hmax
  · have hw : ∀ i, C i * H i = W i := by
      intro i
      dsimp only [H]
      split_ifs with hi
      · exact mul_div_cancel₀ _ (flow_pos hh hr hi ε).ne'
      rw [mul_zero]
      by_cases hil : i ≤ h + r - n
      · have hzero : L i = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have := mem_range.mp hk
          simp [P, overlapPoint, overlapWeight, Nat.choose_eq_zero_of_lt
            (show n - h < r - k by omega)]
        simp [W, show i ≤ v by omega, hzero]
      · have hir : min h r < i := by unfold InteriorCut at hi; omega
        have hzero : U i = 0 := by
          refine sum_eq_zero fun k hk => ?_
          obtain ⟨_, _⟩ := mem_Ico.mp hk
          simp [overlapPoint, overlapWeight, Nat.choose_eq_zero_of_lt (show h < k by omega)]
        simp [W, show ¬i ≤ v by omega, hzero]
    intro i hi hib
    have hpi : 0 < P i := overlap_pos hh hr hi hib ε
    have hdiff : W i - W (i+1) = ((if v ≤ i then 1 else 0) - B) * P i := by
      have hL : L (i+1) = L i + P i := sum_range_succ _ _
      by_cases hiv : i < v
      · simp only [W, ite_eq_left hiv.le, ite_eq_left (show i+1 ≤ v by omega),
          ite_eq_right (not_le.mpr hiv), hL]
        ring
      · have hU : U i = P i + U (i+1) := by
          linarith [splitP i (by omega), splitP (i+1) (by omega)]
        have hWi : W i = (1 - B) * U i := by
          rcases (le_of_not_gt hiv).eq_or_lt with he | he
          · subst i
            simp only [W, ite_eq_left le_rfl, hlv]
            exact mul_comm _ _
          · exact ite_eq_right (not_le.mpr he)
        rw [hWi, show W (i+1) = (1-B)*U (i+1) from ite_eq_right (by omega), hU,
          ite_eq_left (show v ≤ i by omega)]
        ring
    have bal : C (i+1) * H (i+1) = Real.exp ε * upCount h r i * P i * H (i+1) := by
      by_cases hir : i < r
      · exact congrArg (· * H (i+1)) (overlap_balance n h r ε hir)
      · have hn : ¬InteriorCut n h r (i+1) := by unfold InteriorCut; omega
        simp [H, hn]
    rw [← hw, ← hw, bal] at hdiff
    apply mul_right_cancel₀ hpi.ne'
    change _ = ((if v ≤ i then 1 else 0) - B) * P i
    rw [← hdiff, show C i = downCount n h r i * P i from rfl]
    ring

private def swapPatient (S : Finset ι) (p : ι × ι) := insert p.2 (S.erase p.1)

private lemma swap_properties {S : Finset ι} {p : ι × ι} (hp : p ∈ S ×ˢ Sᶜ) :
    #(swapPatient S p) = #S ∧ p.swap ∈ swapPatient S p ×ˢ (swapPatient S p)ᶜ ∧
      swapPatient (swapPatient S p) p.swap = S := by
  obtain ⟨hi, hl⟩ := mem_product.mp hp
  have ho := mem_compl.mp hl
  have he : p.2 ∉ S.erase p.1 := fun h => ho (mem_of_mem_erase h)
  have hne : p.1 ≠ p.2 := ne_of_mem_of_not_mem hi ho
  have := card_pos.mpr ⟨_, hi⟩
  unfold swapPatient
  refine ⟨by rw [card_insert_of_notMem he, card_erase_of_mem hi]; omega, ?_, ?_⟩
  · simp [hne]
  · simp only [Prod.fst_swap, Prod.snd_swap, erase_insert he, insert_erase hi]

private lemma reverse_exchanges (h : ℕ) (f : Finset ι → ι × ι → ℝ) :
    (∑ S ∈ powersetCard h univ, ∑ p ∈ S ×ˢ Sᶜ, f (swapPatient S p) p.swap) =
       ∑ S ∈ powersetCard h univ, ∑ p ∈ S ×ˢ Sᶜ, f S p := by
  let A := (powersetCard h (univ : Finset ι)).sigma fun S => S ×ˢ Sᶜ
  let e : (Σ _ : Finset ι, ι × ι) → (Σ _ : Finset ι, ι × ι) :=
    fun x => ⟨swapPatient x.1 x.2, x.2.swap⟩
  have he : ∀ x ∈ A, e x ∈ A := by
    rintro ⟨S, p⟩ hx
    obtain ⟨hs, hp⟩ := mem_sigma.mp hx
    obtain ⟨hc, hm, _⟩ := swap_properties hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, hc.trans (mem_powersetCard.mp hs).2⟩, hm⟩
  have hi : ∀ x ∈ A, e (e x) = x := by
    rintro ⟨S, p⟩ hx
    have hp : p ∈ S ×ˢ Sᶜ := (mem_sigma.mp hx).2
    simp [e, (swap_properties hp).2.2]
  rw [sum_sigma', sum_sigma']
  exact sum_nbij' e e he he hi hi fun _ _ => rfl

omit [Fintype ι] in
private lemma swap_overlap {S g : Finset ι} {p : ι × ι} (hi : p.1 ∈ S) (hl : p.2 ∉ S) :
    #(swapPatient S p ∩ g) + (if p.1 ∈ g then 1 else 0) =
      #(S ∩ g) + (if p.2 ∈ g then 1 else 0) := by
  have he : p.2 ∉ S.erase p.1 ∩ g := fun h => hl (mem_of_mem_erase (mem_inter.mp h).1)
  have h1 : #(S.erase p.1 ∩ g) + (if p.1 ∈ g then 1 else 0) = #(S ∩ g) := by
    rw [erase_inter]
    by_cases hg : p.1 ∈ g
    · have hm := mem_inter.mpr ⟨hi, hg⟩
      have := card_pos.mpr ⟨_, hm⟩
      rw [card_erase_of_mem hm, ite_eq_left hg]
      omega
    · rw [erase_eq_of_notMem (by simp [hg]), ite_eq_right hg, add_zero]
  unfold swapPatient
  by_cases hg : p.2 ∈ g
  · rw [insert_inter_of_mem hg, card_insert_of_notMem he, ite_eq_left hg]
    omega
  · rw [insert_inter_of_notMem hg, ite_eq_right hg, add_zero, h1]

private def edgeTest (H : Finset ι → ℕ → ℝ) (S : Finset ι) (p : ι × ι) (g : Finset ι) : ℝ :=
  if p.1 ∈ g ∧ p.2 ∉ g then H g #(S ∩ g) else 0

private lemma exchange_counts (H : Finset ι → ℕ → ℝ) (S g : Finset ι) :
    (∑ p ∈ S ×ˢ Sᶜ, edgeTest H S p g) =
      downCount (Fintype.card ι) #S #g #(S ∩ g) * H g #(S ∩ g) ∧
    (∑ p ∈ S ×ˢ Sᶜ, edgeTest H (swapPatient S p) p.swap g) =
      upCount #S #g #(S ∩ g) * H g (#(S ∩ g)+1) := by
  have h1 := card_sdiff_add_card_inter S g
  have h2 := card_sdiff_add_card_inter g S
  rw [inter_comm g S] at h2
  have h3 := card_union_add_card_inter S g
  constructor
  · have he : (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ g ∧ p.2 ∉ g) = (S ∩ g) ×ˢ (S ∪ g)ᶜ := by
      ext p
      simp only [mem_filter, mem_product, mem_compl, mem_inter, mem_union]
      tauto
    unfold edgeTest downCount
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, card_compl,
      show Fintype.card ι - #(S ∪ g) = Fintype.card ι - #S - (#g - #(S ∩ g)) by omega]
  · have he : (S ×ˢ Sᶜ).filter (fun p => p.2 ∈ g ∧ p.1 ∉ g) = (S \ g) ×ˢ (g \ S) := by
      ext p
      simp only [mem_filter, mem_product, mem_compl, mem_sdiff]
      tauto
    have heq : ∀ p ∈ S ×ˢ Sᶜ, edgeTest H (swapPatient S p) p.swap g =
        if p.2 ∈ g ∧ p.1 ∉ g then H g (#(S ∩ g)+1) else 0 := by
      intro p hp
      simp only [edgeTest, Prod.fst_swap, Prod.snd_swap]
      split_ifs with hg
      · have hs := swap_overlap (g := g) (p := p) (mem_product.mp hp).1
          (mem_compl.mp (mem_product.mp hp).2)
        rw [ite_eq_right hg.2, ite_eq_left hg.1, add_zero] at hs
        rw [hs]
      · rfl
    rw [sum_congr rfl heq, ← sum_filter, he, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul,
      show #(S \ g) = #S - #(S ∩ g) by omega, show #(g \ S) = #g - #(S ∩ g) by omega]
    rfl

private lemma sum_exchange_tests {K : ℝ} (hK : 0 ≤ K)
    (w : Finset ι → Finset ι → ℝ)
    (hw : ∀ S, #S = h → ∀ p ∈ S ×ˢ Sᶜ, ∀ T : Finset (Finset ι),
      ∑ g ∈ T, w S g ≤ Real.exp ε * ∑ g ∈ T, w (swapPatient S p) g + δ)
    (H : Finset ι → ℕ → ℝ) (hH : ∀ g j, 0 ≤ H g j ∧ H g j ≤ K) :
    (∑ S ∈ powersetCard h univ, ∑ g, w S g *
      (downCount (Fintype.card ι) h #g #(S ∩ g) * H g #(S ∩ g) -
        Real.exp ε * upCount h #g #(S ∩ g) * H g (#(S ∩ g)+1))) ≤
      ((Fintype.card ι).choose h : ℝ) * (δ * (h * ((Fintype.card ι - h : ℕ) : ℝ)) * K) := by
  let A := powersetCard h (univ : Finset ι)
  let F := fun S p => ∑ g, w S g * edgeTest H S p g
  let R := fun S p => ∑ g, w S g * edgeTest H (swapPatient S p) p.swap g
  have hs : ∀ S ∈ A, #S = h := fun _ hS => (mem_powersetCard.mp hS).2
  have step : ∀ S ∈ A, ∀ p ∈ S ×ˢ Sᶜ,
      F S p ≤ Real.exp ε * R (swapPatient S p) p.swap + δ * K := by
    intro S hS p hp
    simp only [F, R, (swap_properties hp).2.2, Prod.swap_swap]
    have ht : ∀ g, 0 ≤ edgeTest H S p g ∧ edgeTest H S p g ≤ K := by
      intro g
      unfold edgeTest
      split_ifs
      · exact hH _ _
      · exact ⟨le_rfl, hK⟩
    exact dp_function hK (hw S (hs S hS) p hp) _ (fun g => (ht g).1) (fun g => (ht g).2)
  have total := sum_le_sum fun S hS => sum_le_sum (step S hS)
  have eqR : (∑ S ∈ A, ∑ p ∈ S ×ˢ Sᶜ, R (swapPatient S p) p.swap) =
      ∑ S ∈ A, ∑ p ∈ S ×ˢ Sᶜ, R S p := reverse_exchanges h R
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [eqR] at total
  have ec : (∑ S ∈ A, ∑ _p ∈ S ×ˢ Sᶜ, δ * K) =
      ((Fintype.card ι).choose h : ℝ) * (δ * (h * ((Fintype.card ι - h : ℕ) : ℝ)) * K) := by
    rw [show (Fintype.card ι).choose h = #A by simp [A, card_powersetCard],
      ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_const, nsmul_eq_mul, card_product, card_compl, hs S hS, Nat.cast_mul]
    ring
  simp only [← mul_sum] at ec
  rw [ec, ← sub_le_iff_le_add'] at total
  rw [mul_sum, ← sum_sub_distrib] at total
  refine le_trans (le_of_eq ?_) total
  refine sum_congr rfl fun S hS => ?_
  unfold F R
  rw [sum_comm, sum_comm (s := S ×ˢ Sᶜ), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum, ← mul_sum, (exchange_counts H S g).1, (exchange_counts H S g).2, hs S hS]
  ring

private lemma all_cut_stein (hh : h ≤ n) (hr : r ≤ n) (v : ℕ) (ε : ℝ) :
    ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧ (∀ j, H j ≤ cutCost n h r ε v) ∧
      ∀ j, h + r - n ≤ j → j ≤ min h r →
        downCount n h r j * H j - Real.exp ε * upCount h r j * H (j+1) =
          (if v ≤ j then 1 else 0) - overlapTail n h r ε v := by
  by_cases hv : InteriorCut n h r v
  · exact overlap_stein hh hr hv ε
  unfold InteriorCut at hv
  rcases le_or_gt v (h+r-n) with hl | hl
  · have ht : overlapTail n h r ε v = 1 := by
      have hz : ∑ j ∈ range v, overlapPoint n h r ε j = 0 := by
        refine sum_eq_zero fun j hj => ?_
        have := mem_range.mp hj
        simp [overlapPoint, overlapWeight, Nat.choose_eq_zero_of_lt (show n-h < r-j by omega)]
      have hs := overlap_split hh hr (j := v) (by omega) ε
      rwa [hz, zero_add] at hs
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => by simp [cutCost, ht], fun j hj _ => ?_⟩
    simp [ht, hl.trans hj]
  · have ht : overlapTail n h r ε v = 0 := by
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨_, _⟩ := mem_Ico.mp hj
      simp [overlapPoint, overlapWeight, Nat.choose_eq_zero_of_lt (show h < j by omega)]
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => by simp [cutCost, ht], fun j _ hj => ?_⟩
    simp [ht, show ¬ v ≤ j by omega]

private lemma split_upper_aux (hh : h ≤ Fintype.card ι)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (V : ℕ → ℕ) (R : Finset ℕ) (hg : ∀ S, #S = h → ∀ᵐ ω ∂M S, #(G ω) ∈ R)
    {B K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ k ∈ R, overlapTail (Fintype.card ι) h k ε (V k) ≤ B ∧
      cutCost (Fintype.card ι) h k ε (V k) ≤ K) :
    splitPower h M G V ≤ min 1 (B + δ * (h * ((Fintype.card ι - h : ℕ) : ℝ)) * K) := by
  classical
  let w := fun S g => (M S).real (G ⁻¹' {g})
  have hsum : ∀ S, #S = h → ∀ T : Finset (Finset ι), ∑ g ∈ T, w S g = (M S).real (G ⁻¹' T) := by
    intro S hS T
    have := hP S hS
    exact sum_measureReal_preimage_singleton T fun g _ => hG g
  have hsupp : ∀ S, #S = h → ∀ g, w S g ≠ 0 → #g ∈ R := by
    intro S hS g hw
    by_contra hn
    apply hw
    have hnull : M S (G ⁻¹' {g}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hg S hS))
      intro ω hω
      change #(G ω) ∉ R
      rwa [show G ω = g from hω]
    exact by simp [w, measureReal_def, hnull]
  have hex : ∀ g : Finset ι, ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j ∧ H j ≤ K) ∧
      (#g ∈ R → ∀ S : Finset ι, #S = h →
        (if V #g ≤ #(S ∩ g) then 1 else 0) - B ≤
          downCount (Fintype.card ι) h #g #(S ∩ g) * H #(S ∩ g) -
            Real.exp ε * upCount h #g #(S ∩ g) * H (#(S ∩ g)+1)) := by
    intro g
    by_cases hgr : #g ∈ R
    · obtain ⟨hb, hk⟩ := hR _ hgr
      obtain ⟨H, h0, h1, he⟩ := all_cut_stein hh (card_le_univ g) (V #g) ε
      refine ⟨H, fun j => ⟨h0 j, (h1 j).trans hk⟩, fun _ S hS => ?_⟩
      have hu := card_union_add_card_inter S g
      have := card_le_univ (S ∪ g)
      have := card_le_card (inter_subset_left (s₁ := S) (s₂ := g))
      have := card_le_card (inter_subset_right (s₁ := S) (s₂ := g))
      rw [he _ (by omega) (by omega)]
      exact sub_le_sub_left hb _
    · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, hK⟩, fun h => (hgr h).elim⟩
  choose H hH he using hex
  have step := sum_exchange_tests (h := h) (ε := ε) (δ := δ) hK w (by
    intro S hS p hp T
    rw [hsum S hS, hsum _ ((swap_properties hp).1.trans hS)]
    apply hM S hS p.1 (mem_product.mp hp).1 p.2 (mem_compl.mp (mem_product.mp hp).2)
    rw [← Set.biUnion_preimage_singleton]
    exact T.measurableSet_biUnion fun g _ => hG g) H hH
  let prob := fun S => (M S).real {ω | V #(G ω) ≤ #(S ∩ G ω)}
  let A := powersetCard h (univ : Finset ι)
  have hA : #A = (Fintype.card ι).choose h := by simp [A, card_powersetCard]
  have hN : (0 : ℝ) < (Fintype.card ι).choose h := by exact_mod_cast Nat.choose_pos hh
  unfold splitPower
  apply le_min
  · rw [div_le_iff₀ hN, one_mul, ← hA]
    calc (∑ S ∈ A, prob S) ≤ ∑ _S ∈ A, (1 : ℝ) := by
          refine sum_le_sum fun S hS => ?_
          have := hP S (mem_powersetCard.mp hS).2
          exact measureReal_le_one
      _ = _ := by simp
  · have hconst : ((Fintype.card ι).choose h : ℝ) * B = ∑ _S ∈ A, B := by
      rw [sum_const, nsmul_eq_mul, hA]
    rw [div_le_iff₀ hN, mul_comm _ ((↑((Fintype.card ι).choose h)) : ℝ), mul_add, hconst,
      ← sub_le_iff_le_add', ← sum_sub_distrib]
    refine le_trans ?_ step
    refine sum_le_sum fun S hs => ?_
    have hS := (mem_powersetCard.mp hs).2
    have := hP S hS
    have hq : prob S = ∑ g, w S g * (if V #g ≤ #(S ∩ g) then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hsum S hS, prob]
      congr 1
      ext ω
      simp
    have hone : ∑ g, w S g = 1 := by rw [hsum S hS]; simp
    change prob S - B ≤ _
    rw [hq, show B = ∑ g, w S g * B by rw [← sum_mul, hone, one_mul], ← sum_sub_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    by_cases hw : w S g = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (he g (hsupp S hS g hw) S hS) measureReal_nonneg

/-- A uniform training subset and at most r guesses per release. The inequality uses only
the exchange inequalities and the probability laws on the specified layer. -/
theorem fixedCount_upper (hh : h ≤ Fintype.card ι) (hr : r ≤ Fintype.card ι)
    (hv : InteriorCut (Fintype.card ι) h r v)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (hg : ∀ S, #S = h → ∀ᵐ ω ∂M S, #(G ω) ≤ r) :
    splitPower h M G (fun _ => v) ≤ splitBound (Fintype.card ι) h r v ε δ := by
  classical
  choose! e he using fun g : Finset ι => fun hgr : #g ≤ r =>
    exists_subsuperset_card_eq (subset_univ g) hgr (by simpa using hr)
  have heG : ∀ g, MeasurableSet ((e ∘ G) ⁻¹' {g}) := by
    intro g
    have eq : (e ∘ G) ⁻¹' {g} = ⋃ a ∈ univ.filter (fun a => e a = g), G ⁻¹' {a} := by
      ext ω
      simp
    rw [eq]
    exact Finset.measurableSet_biUnion _ fun a _ => hG a
  have hek : ∀ S, #S = h → ∀ᵐ ω ∂M S, #((e ∘ G) ω) ∈ ({r} : Finset ℕ) := by
    intro S hS
    filter_upwards [hg S hS] with ω hω
    exact mem_singleton.mpr (he _ hω).2.2
  have hk : 0 ≤ cutCost (Fintype.card ι) h r ε v := by
    obtain ⟨hp, hq⟩ := overlap_tail_bounds hh hr hv ε
    exact div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq)) (flow_pos hh hr hv ε).le
  refine le_trans ?_ (split_upper_aux hh M hP hM (e ∘ G) heG (fun _ => v) {r} hek hk ?_)
  · unfold splitPower
    refine div_le_div_of_nonneg_right (sum_le_sum fun S hs => ?_) (Nat.cast_nonneg _)
    have hS := (mem_powersetCard.mp hs).2
    have := hP S hS
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hg S hS] with ω hω
    intro hwin
    exact le_trans hwin (card_le_card (inter_subset_inter (Subset.refl S) (he _ hω).1))
  · intro k hk'
    obtain rfl := mem_singleton.mp hk'
    exact ⟨le_rfl, le_rfl⟩

/-- The auditor may choose a size in R after observing the release. The threshold function V
is fixed in advance. At zero delta the second term vanishes. For positive delta the bound
need not be attained (numerical example in the module description, not in Lean). -/
theorem fixedCount_variable (hh : h ≤ Fintype.card ι)
    (M : Finset ι → Measure Ω) (hP : ∀ S, #S = h → IsProbabilityMeasure (M S))
    (hM : ExchangeDP h ε δ M) (G : Ω → Finset ι) (hG : ∀ g, MeasurableSet (G ⁻¹' {g}))
    (V : ℕ → ℕ) (R : Finset ℕ) (hne : R.Nonempty) (hr : ∀ k ∈ R, k ≤ Fintype.card ι)
    (hg : ∀ S, #S = h → ∀ᵐ ω ∂M S, #(G ω) ∈ R) :
    splitPower h M G V ≤
      R.sup' hne (fun k => overlapTail (Fintype.card ι) h k ε (V k)) +
      δ * (h * ((Fintype.card ι - h : ℕ) : ℝ)) *
        R.sup' hne (fun k => cutCost (Fintype.card ι) h k ε (V k)) := by
  refine le_trans (split_upper_aux hh M hP hM G hG V R hg ?_ ?_) (min_le_right _ _)
  · obtain ⟨k, hk⟩ := hne
    obtain ⟨H, h0, h1, _⟩ := all_cut_stein hh (hr k hk) (V k) ε
    exact ((h0 0).trans (h1 0)).trans (le_sup' (fun j => cutCost (Fintype.card ι) h j ε (V j)) hk)
  · intro k hk
    exact ⟨le_sup' (fun j => overlapTail (Fintype.card ι) h j ε (V j)) hk,
      le_sup' (fun j => cutCost (Fintype.card ι) h j ε (V j)) hk⟩

/-! ### Counting the outputs of the attaining channel -/

private lemma overlap_fibres (S : Finset ι) (hj : j ≤ r)
    (P Q : Finset ι → Prop) [DecidablePred P] [DecidablePred Q] :
    #(univ.filter fun g : Finset ι =>
        #g = r ∧ #(S ∩ g) = j ∧ P (S ∩ g) ∧ Q (g \ S)) =
      #((powersetCard j S).filter P) * #((powersetCard (r-j) Sᶜ).filter Q) := by
  have inv : ∀ a b : Finset ι, a ⊆ S → b ⊆ Sᶜ →
      S ∩ (a ∪ b) = a ∧ (a ∪ b) \ S = b ∧ Disjoint a b := by
    intro a b ha hb
    have hn : ∀ i ∈ b, i ∉ S := fun _ hi => mem_compl.mp (hb hi)
    refine ⟨?_, ?_, disjoint_left.mpr (fun _ hi hj => hn _ hj (ha hi))⟩
    · ext i
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.2.elim id (fun hi => (hn _ hi h.1).elim), fun hi => ⟨ha hi, .inl hi⟩⟩
    · ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.elim (fun hi => (h.2 (ha hi)).elim) id, fun hi => ⟨.inr hi, hn _ hi⟩⟩
  rw [← card_product]
  refine card_nbij' (fun g => (S ∩ g, g \ S)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg
    obtain ⟨hgr, hgj, hp, hq⟩ := hg
    have hs := card_sdiff_add_card_inter g S
    rw [inter_comm g S, hgj, hgr] at hs
    rw [mem_coe, mem_product, mem_filter, mem_filter, mem_powersetCard, mem_powersetCard]
    exact ⟨⟨⟨inter_subset_left, hgj⟩, hp⟩,
      ⟨⟨fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2, show #(g \ S) = r-j by omega⟩, hq⟩⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_coe, mem_product, mem_filter, mem_powersetCard] at hp
    obtain ⟨⟨⟨ha, haj⟩, hP⟩, ⟨⟨hb, hbj⟩, hQ⟩⟩ := hp
    obtain ⟨hx, hy, hd⟩ := inv a b ha hb
    simp only [mem_coe, mem_filter, mem_univ, true_and, hx, hy, card_union_of_disjoint hd]
    exact ⟨by omega, haj, hP, hQ⟩
  · intro g _
    change S ∩ g ∪ g \ S = g
    rw [union_comm, inter_comm S g, sdiff_union_inter]
  · rintro ⟨a,b⟩ hp
    simp only [mem_coe, mem_product, mem_filter, mem_powersetCard] at hp
    obtain ⟨hx, hy, _⟩ := inv a b hp.1.1.1 hp.2.1.1
    exact Prod.ext hx hy

private noncomputable def guessMass (n h r : ℕ) (ε : ℝ) (j : ℕ) :=
  Real.exp ε ^ j / overlapZ n h r ε

private lemma guess_expectation {S : Finset ι} (hS : #S = h) (r : ℕ) (ε : ℝ) (F : ℕ → ℝ) :
    (∑ g : Finset ι, if #g = r then guessMass (Fintype.card ι) h r ε #(S ∩ g) *
      F #(S ∩ g) else 0) =
    ∑ j ∈ range (r+1), overlapPoint (Fintype.card ι) h r ε j * F j := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun g => #(S ∩ g)) (t := range (r+1))]
  · refine sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hc := overlap_fibres S hjr (fun _ => True) (fun _ => True)
    simp only [and_true, filter_true, card_powersetCard, card_compl, hS] at hc
    rw [filter_filter]
    let A := univ.filter (fun g : Finset ι => #g = r ∧ #(S ∩ g) = j)
    have eq : ∀ g ∈ A, guessMass (Fintype.card ι) h r ε #(S ∩ g) * F #(S ∩ g) =
        guessMass (Fintype.card ι) h r ε j * F j := by
      intro g hg
      rw [(mem_filter.mp hg).2.2]
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
    unfold A
    rw [hc, Nat.cast_mul, guessMass, overlapPoint, overlapWeight]
    ring
  · intro g hg
    have hle : #(S ∩ g) ≤ #g := card_le_card inter_subset_right
    have := (mem_filter.mp hg).2
    exact mem_range.mpr (by omega)

private lemma cut_fibre_card {S : Finset ι} (hS : #S = h) {i l : ι} (hi : i ∈ S) (hl : l ∉ S)
    (hv : InteriorCut (Fintype.card ι) h r v) :
    #(univ.filter fun g : Finset ι => #g = r ∧ #(S ∩ g) = v ∧ i ∈ g ∧ l ∉ g) =
      (h-1).choose (v-1) * (Fintype.card ι - h - 1).choose (r-v) := by
  obtain ⟨ha, hb⟩ := hv
  have hc := overlap_fibres S (show v ≤ r by omega) (fun a => {i} ⊆ a) (fun b => l ∉ b)
  have hleft := card_filter_powersetCard_subset {i} S v (by simpa using hi) (by simp; omega)
  have hright : (powersetCard (r-v) Sᶜ).filter (fun b => l ∉ b) =
      powersetCard (r-v) (Sᶜ.erase l) := by
    ext b
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hs, he⟩, hn⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun e => hn (e ▸ hx), hs hx⟩, he⟩
    · rintro ⟨hs, he⟩
      exact ⟨⟨fun _ hx => mem_of_mem_erase (hs hx), he⟩, fun hm => notMem_erase _ _ (hs hm)⟩
  rw [hleft, hright, card_powersetCard, card_erase_of_mem (mem_compl.mpr hl), card_compl,
    hS, card_singleton] at hc
  simpa [hi, hl] using hc

private lemma cut_mass {S : Finset ι} (hS : #S = h) {i l : ι} (hi : i ∈ S) (hl : l ∉ S)
    (hv : InteriorCut (Fintype.card ι) h r v) (ε : ℝ) :
    (h * ((Fintype.card ι - h : ℕ) : ℝ)) *
      (#(univ.filter fun g : Finset ι => #g = r ∧ #(S ∩ g) = v ∧ i ∈ g ∧ l ∉ g) *
        guessMass (Fintype.card ι) h r ε v) =
      downCount (Fintype.card ι) h r v * overlapPoint (Fintype.card ι) h r ε v := by
  rw [cut_fibre_card hS hi hl hv, Nat.cast_mul]
  obtain ⟨ha, hb⟩ := hv
  have eq1 : (h : ℝ) * (h-1).choose (v-1) = (h.choose v : ℝ) * v := by
    have hc := Nat.add_one_mul_choose_eq (h-1) (v-1)
    rw [show h-1+1 = h by omega, show v-1+1 = v by omega] at hc
    exact_mod_cast hc
  have eq2 : ((Fintype.card ι - h : ℕ) : ℝ) * (Fintype.card ι - h - 1).choose (r-v) =
      ((Fintype.card ι - h).choose (r-v) : ℝ) * ↑(Fintype.card ι - h - (r-v)) := by
    have hc := Nat.choose_mul_succ_eq (Fintype.card ι - h - 1) (r-v)
    rw [show Fintype.card ι - h - 1 + 1 = Fintype.card ι - h by omega, mul_comm] at hc
    exact_mod_cast hc
  unfold guessMass downCount overlapPoint overlapWeight
  have eq := congrArg₂ (· * ·) eq1 eq2
  linear_combination (Real.exp ε ^ v / overlapZ (Fintype.card ι) h r ε) * eq

private noncomputable def boost (v : ℕ) (t B : ℝ) (j : ℕ) : ℝ :=
  1 - t + t / B * (if v ≤ j then 1 else 0)

private lemma boost_nonneg {t B : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B) (v j : ℕ) :
    0 ≤ boost v t B j := by
  unfold boost
  exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg (div_nonneg ht.1 hb.le)
    (by split_ifs <;> norm_num))

private noncomputable def splitWeight (h r v : ℕ) (ε t B : ℝ) (S g : Finset ι) : ℝ :=
  if #g = r then guessMass (Fintype.card ι) h r ε #(S ∩ g) * boost v t B #(S ∩ g) else 0

private lemma split_rows {S : Finset ι} (hS : #S = h) (hr : r ≤ Fintype.card ι)
    (hv : InteriorCut (Fintype.card ι) h r v) (ε t : ℝ) :
    let B := overlapTail (Fintype.card ι) h r ε v
    let w := splitWeight h r v ε t B S
    (∑ g, w g) = 1 ∧ (∑ g, if v ≤ #(S ∩ g) then w g else 0) = B + t * (1-B) := by
  intro B w
  have hh : h ≤ Fintype.card ι := hS ▸ card_le_univ S
  have hb : 0 < B := (overlap_tail_bounds hh hr hv ε).1
  let P := overlapPoint (Fintype.card ι) h r ε
  let I := fun j => if v ≤ j then (1 : ℝ) else 0
  have he : (∑ j ∈ range (r+1), P j * I j) = B := by
    simp only [I, mul_ite, mul_one, mul_zero, ← sum_filter]
    have eq : (range (r+1)).filter (fun j => v ≤ j) = Ico v (r+1) := by
      ext j
      simp [and_comm]
    rw [eq]
    rfl
  have hsum : (∑ j ∈ range (r+1), P j) = 1 := overlap_total hh hr ε
  constructor
  · unfold w splitWeight
    rw [guess_expectation hS r ε (boost v t B)]
    calc _ = (1-t) * (∑ j ∈ range (r+1), P j) + t / B * ∑ j ∈ range (r+1), P j * I j := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by simp only [P, boost, I]; ring
      _ = 1 := by rw [hsum, he, div_mul_cancel₀ _ hb.ne']; ring
  · have htail : ∀ g, (if v ≤ #(S ∩ g) then w g else 0) =
        if #g = r then guessMass (Fintype.card ι) h r ε #(S ∩ g) *
          (boost v t B #(S ∩ g) * I #(S ∩ g)) else 0 := by
      intro g
      simp only [w, splitWeight, I]
      split_ifs <;> simp
    simp only [htail]
    rw [guess_expectation hS r ε (fun j => boost v t B j * I j)]
    calc _ = (1-t+t/B) * ∑ j ∈ range (r+1), P j * I j := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          simp only [P, boost, I]
          split_ifs <;> ring
      _ = _ := by rw [he, add_mul, div_mul_cancel₀ _ hb.ne']; ring

private lemma split_private {S : Finset ι} (hS : #S = h) {i l : ι} (hi : i ∈ S) (hl : l ∉ S)
    (hr : r ≤ Fintype.card ι) (hv : InteriorCut (Fintype.card ι) h r v) (hε : 0 ≤ ε)
    {t B : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B)
    (hc : t * (downCount (Fintype.card ι) h r v * overlapPoint (Fintype.card ι) h r ε v) ≤
      δ * (h * ((Fintype.card ι - h : ℕ) : ℝ)) * B) (T : Finset (Finset ι)) :
    let w := splitWeight (ι := ι) h r v ε t B
    ∑ g ∈ T, w S g ≤ Real.exp ε * ∑ g ∈ T, w (insert l (S.erase i)) g + δ := by
  intro w
  let q := guessMass (Fintype.card ι) h r ε
  let F := boost v t B
  let D := (h * ((Fintype.card ι - h : ℕ) : ℝ))
  have hh : h ≤ Fintype.card ι := hS ▸ card_le_univ S
  have hd : 0 < D := by
    obtain ⟨ha,hv'⟩ := hv
    have : 0 < h := by omega
    have : 0 < Fintype.card ι - h := by omega
    unfold D
    positivity
  have hq : ∀ j, 0 ≤ q j := fun _ => div_nonneg (by positivity) (overlapZ_pos hh hr ε).le
  have hf : ∀ j, 0 ≤ F j := boost_nonneg ht hb v
  have hE := Real.one_le_exp hε
  let extra := fun g : Finset ι =>
    if #g = r ∧ #(S ∩ g) = v ∧ i ∈ g ∧ l ∉ g then q v * (t/B) else 0
  have hx : ∀ g, 0 ≤ extra g := by
    intro g
    unfold extra
    split_ifs
    · exact mul_nonneg (hq v) (div_nonneg ht.1 hb.le)
    · exact le_rfl
  have point : ∀ g, w S g ≤ Real.exp ε * w (insert l (S.erase i)) g + extra g := by
    intro g
    by_cases hg : #g = r
    swap
    · simpa [w, splitWeight, hg] using hx g
    let a := #(S ∩ g)
    let b := #(insert l (S.erase i) ∩ g)
    change (if #g = r then q a * F a else 0) ≤
      Real.exp ε * (if #g = r then q b * F b else 0) + extra g
    rw [ite_eq_left hg, ite_eq_left hg]
    by_cases hab : a ≤ b
    · have hq' : q a ≤ q b := div_le_div_of_nonneg_right (pow_le_pow_right₀ hE hab)
        (overlapZ_pos hh hr ε).le
      have hf' : F a ≤ F b := by
        unfold F boost
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (div_nonneg ht.1 hb.le)
        split_ifs <;> norm_num
        omega
      exact le_add_of_le_of_nonneg
        ((mul_le_mul hq' hf' (hf a) (hq b)).trans
          (le_mul_of_one_le_left (mul_nonneg (hq b) (hf b)) hE)) (hx g)
    · have he : b + (if i ∈ g then 1 else 0) = a + (if l ∈ g then 1 else 0) :=
        swap_overlap (p := (i,l)) hi hl
      have ha : a = b+1 ∧ i ∈ g ∧ l ∉ g := by
        split_ifs at he with hi' hl'
        · omega
        · exact ⟨by omega, hi', hl'⟩
        · omega
        · omega
      have heq : q a = Real.exp ε * q b := by
        unfold q guessMass
        rw [ha.1, pow_succ]
        ring
      rw [← mul_assoc, ← heq]
      by_cases hav : a = v
      · have hxg : extra g = q a * (t / B) := by
          rw [hav]
          exact ite_eq_left ⟨hg, hav, ha.2⟩
        rw [hxg, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hq a)
        simp [F, boost, hav, show ¬ v ≤ b by omega]
      · have hiff : v ≤ a ↔ v ≤ b := by omega
        have heF : F a = F b := by simp only [F, boost, hiff]
        rw [heF]
        exact le_add_of_nonneg_right (hx g)
  have bound : (∑ g, extra g) ≤ δ := by
    apply le_of_mul_le_mul_left _ hd
    unfold extra
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc _ (q v) (t/B),
      ← mul_assoc D _ (t/B)]
    have hm := cut_mass hS hi hl hv ε
    unfold D q
    rw [hm]
    rw [← mul_div_assoc, div_le_iff₀ hb]
    convert hc using 1 <;> ring
  refine (sum_le_sum (fun g (_ : g ∈ T) => point g)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl ((sum_le_univ_sum_of_nonneg hx).trans bound)

private noncomputable def atomicLaw {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) : Measure α := ∑ g, ENNReal.ofReal (w g) • Measure.dirac g

private lemma atomic_probability {α : Type*} [Fintype α] [MeasurableSpace α] {w : α → ℝ}
    (hw : ∀ g, 0 ≤ w g) (hs : ∑ g, w g = 1) : IsProbabilityMeasure (atomicLaw w) := by
  constructor
  rw [atomicLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun g _ => hw g, hs, ENNReal.ofReal_one]

private lemma cap_conditioning (hh : h ≤ n) (hr : r ≤ n) (hv : InteriorCut n h r v)
    (ε : ℝ) (hδ : 0 ≤ δ) :
    let B := overlapTail n h r ε v
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * (downCount n h r v * overlapPoint n h r ε v) ≤ δ * (h * ((n-h : ℕ) : ℝ)) * B ∧
      B + t * (1-B) = splitBound n h r v ε δ := by
  intro B
  let C := downCount n h r v * overlapPoint n h r ε v
  let d := δ * (h * ((n-h : ℕ) : ℝ))
  let u := d * B / C
  have hc : 0 < C := flow_pos hh hr hv ε
  obtain ⟨hb, hb1⟩ : 0 < B ∧ B ≤ 1 := overlap_tail_bounds hh hr hv ε
  have hd : 0 ≤ d := by unfold d; positivity
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hd hb.le) hc.le
  refine ⟨min 1 u, ⟨le_min zero_le_one hu, min_le_left _ _⟩,
    (le_div_iff₀ hc).mp (min_le_right 1 u), ?_⟩
  change _ = min 1 (B + d * (B * (1-B)/C))
  rw [show d * (B * (1-B)/C) = u * (1-B) by unfold u; ring]
  rcases le_total 1 u with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith : 1 ≤ B + u * (1-B))]
    ring
  · rw [min_eq_right h, min_eq_right (by nlinarith : B + u * (1-B) ≤ 1)]

/-- The channel depends on the threshold. It produces a guess set of size r, for every
nonnegative privacy pair, including pure privacy. -/
theorem fixedCount_attained (hh : h ≤ Fintype.card ι) (hr : r ≤ Fintype.card ι)
    (hv : InteriorCut (Fintype.card ι) h r v) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    letI : MeasurableSpace (Finset ι) := ⊤
    ∃ M : Finset ι → Measure (Finset ι), (∀ S, #S = h → IsProbabilityMeasure (M S)) ∧
      ExchangeDP h ε δ M ∧ (∀ S, #S = h → ∀ᵐ g ∂M S, #g = r) ∧
      splitPower h M id (fun _ => v) = splitBound (Fintype.card ι) h r v ε δ := by
  classical
  let _ : MeasurableSpace (Finset ι) := ⊤
  have : DiscreteMeasurableSpace (Finset ι) := ⟨fun _ => trivial⟩
  let B := overlapTail (Fintype.card ι) h r ε v
  have hb : 0 < B := (overlap_tail_bounds hh hr hv ε).1
  obtain ⟨t, ht, hc, he⟩ := cap_conditioning hh hr hv ε hδ
  let w := splitWeight (ι := ι) h r v ε t B
  have h0 : ∀ S g, 0 ≤ w S g := by
    intro S g
    unfold w splitWeight
    split_ifs
    · exact mul_nonneg (div_nonneg (by positivity) (overlapZ_pos hh hr ε).le)
        (boost_nonneg ht hb _ _)
    · exact le_rfl
  let M := fun S => atomicLaw (w S)
  have hm : ∀ S A, (M S).real A = ∑ g, if g ∈ A then w S g else 0 :=
    fun S A => real_sum_dirac (h0 S) A
  have hp : ∀ S, #S = h → IsProbabilityMeasure (M S) := fun S hS =>
    atomic_probability (h0 S) (split_rows hS hr hv ε t).1
  refine ⟨M, hp, ?_, ?_, ?_⟩
  · intro S hS i hi l hl A _
    rw [hm, hm]
    simpa only [sum_filter] using split_private hS hi hl hr hv hε ht hb hc (univ.filter (· ∈ A))
  · intro S hS
    have := hp S hS
    rw [ae_iff, ← measureReal_eq_zero_iff, hm]
    refine sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · change #g ≠ r at hg
      exact ite_eq_right hg
    · rfl
  · have hs : ∀ S ∈ powersetCard h (univ : Finset ι),
        (M S).real {g | v ≤ #(S ∩ id g)} = splitBound (Fintype.card ι) h r v ε δ := by
      intro S hS
      rw [hm, ← he, ← (split_rows (mem_powersetCard.mp hS).2 hr hv ε t).2]
      exact sum_congr rfl fun g _ => by simp [w, B]
    have hn : (0 : ℝ) < (Fintype.card ι).choose h := by exact_mod_cast Nat.choose_pos hh
    rw [splitPower, sum_congr rfl hs, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
    field_simp

/-! ### Add or remove one patient -/

/-- One of two patients is included. A release names a single patient and satisfies both
directions of pure add/remove privacy on the full powerset. -/
theorem twoPatient_gap (hε : 0 < ε) :
    letI : MeasurableSpace (Fin 2) := ⊤
    ∃ M : Finset (Fin 2) → Measure (Fin 2), (∀ S, IsProbabilityMeasure (M S)) ∧
      (∀ S i, i ∉ S → ∀ A, MeasurableSet A →
        (M S).real A ≤ Real.exp ε * (M (insert i S)).real A ∧
        (M (insert i S)).real A ≤ Real.exp ε * (M S).real A) ∧
      splitPower 1 M (fun i => {i}) (fun _ => 1) = 1 - Real.exp (-ε) / 2 ∧
      guessProb ε 2 < 1 - Real.exp (-ε) / 2 := by
  classical
  let _ : MeasurableSpace (Fin 2) := ⊤
  have : DiscreteMeasurableSpace (Fin 2) := ⟨fun _ => trivial⟩
  let q := Real.exp (-ε) / 2
  have hE := Real.one_lt_exp_iff.mpr hε
  have hp := Real.exp_pos ε
  have hq : 0 < q := by unfold q; positivity
  have he : Real.exp ε * q = 1 / 2 := by
    unfold q
    rw [Real.exp_neg]
    field_simp
  have hl : q ≤ 1 / 2 := by nlinarith
  have hu : 1 - q ≤ Real.exp ε / 2 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (Real.exp ε - 1)]
  let w := fun (S : Finset (Fin 2)) (i : Fin 2) =>
    if #S = 1 then (if i ∈ S then 1 - q else q) else 1 / 2
  have hw : ∀ S i, q ≤ w S i ∧ w S i ≤ Real.exp ε / 2 := by
    intro S i
    unfold w
    split_ifs <;> constructor <;> linarith
  have h0 : ∀ S i, 0 ≤ w S i := fun S i => hq.le.trans (hw S i).1
  have h1 : ∀ S, ∑ i, w S i = 1 := by
    intro S
    by_cases hs : #S = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hs
      fin_cases i <;> norm_num [w, Fin.sum_univ_succ]
    · norm_num [w, hs]
  let M := fun S => atomicLaw (w S)
  have hm : ∀ S A, (M S).real A = ∑ i, if i ∈ A then w S i else 0 :=
    fun S A => real_sum_dirac (h0 S) A
  have dp : ∀ S T, (#S ≠ 1 ∨ #T ≠ 1) → ∀ A, (M S).real A ≤ Real.exp ε * (M T).real A := by
    intro S T h A
    rw [hm, hm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs
    · rcases h with h | h
      · rw [show w S i = 1 / 2 from ite_eq_right h, ← he]
        exact mul_le_mul_of_nonneg_left (hw T i).1 hp.le
      · rw [show w T i = 1 / 2 from ite_eq_right h, ← mul_div_assoc, mul_one]
        exact (hw S i).2
    · simp
  refine ⟨M, fun S => atomic_probability (h0 S) (h1 S), ?_, ?_, ?_⟩
  · intro S i hi A _
    have hd : #S ≠ 1 ∨ #(insert i S) ≠ 1 := by rw [card_insert_of_notMem hi]; omega
    exact ⟨dp _ _ hd A, dp _ _ hd.symm A⟩
  · have hs : ∀ S ∈ powersetCard 1 (univ : Finset (Fin 2)),
        (M S).real {i | 1 ≤ #(S ∩ {i})} = 1 - q := by
      intro S hS
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hS).2
      rw [hm, sum_eq_single_of_mem i (mem_univ i)]
      · simp [w]
      · intro j _ hji
        simp [singleton_inter_of_notMem (show i ∉ ({j} : Finset (Fin 2)) by simp [hji.symm])]
    change splitPower 1 M (fun i => {i}) (fun _ => 1) = 1 - q
    rw [splitPower, sum_congr rfl hs, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
    norm_num
  · rw [guessProb, Real.exp_neg]
    push_cast
    rw [show Real.exp ε + 2 - 1 = Real.exp ε + 1 by ring]
    field_simp
    linarith

/-- For perfect recovery with r = v = h, the exchange bound has this form for delta at
most one. The algebraic identity holds for every real epsilon and delta at most one. -/
theorem fixedCount_perfect (hh : 0 < h) (hn : h < n) (ε : ℝ) (hd : δ ≤ 1) :
    splitBound n h h h ε δ = δ + (1-δ) /
      ∑ t ∈ range (h+1), (h.choose t : ℝ) * (n-h).choose t * Real.exp (-ε) ^ t := by
  have hv : InteriorCut n h h h := by unfold InteriorCut; omega
  have hB : overlapTail n h h ε h = overlapPoint n h h ε h := by simp [overlapTail]
  obtain ⟨hp, hq⟩ := overlap_tail_bounds hn.le hn.le hv ε
  rw [hB] at hp hq
  have hu : 0 < (h * ((n-h : ℕ) : ℝ)) := by
    have : 0 < n-h := by omega
    positivity
  have hD : downCount n h h h = h * ((n-h : ℕ) : ℝ) := by simp [downCount]
  have he : δ * (h * ((n-h : ℕ) : ℝ)) * cutCost n h h ε h =
      δ * (1 - overlapPoint n h h ε h) := by
    rw [cutCost, hB, hD, mul_assoc δ]
    have hu' : (h * ((n-h : ℕ) : ℝ)) ≠ 0 := hu.ne'
    rw [show (h * ((n-h : ℕ) : ℝ)) *
        (overlapPoint n h h ε h * (1 - overlapPoint n h h ε h) /
          (h * ((n-h : ℕ) : ℝ) * overlapPoint n h h ε h)) =
        1 - overlapPoint n h h ε h by
          rw [mul_div_assoc', div_eq_iff (mul_ne_zero hu' hp.ne')]
          ring]
  have hz : (∑ t ∈ range (h+1), (h.choose t : ℝ) * (n-h).choose t * Real.exp (-ε) ^ t) =
      overlapZ n h h ε / Real.exp ε ^ h := by
    rw [overlapZ, ← sum_range_reflect (overlapWeight n h h ε) (h+1), sum_div]
    refine sum_congr rfl fun t ht => ?_
    have hth := Nat.le_of_lt_succ (mem_range.mp ht)
    have hpos := Real.exp_pos ε
    rw [overlapWeight, Nat.add_sub_cancel, Nat.choose_symm hth,
      show h - (h - t) = t by omega, Real.exp_neg, inv_pow, pow_sub₀ _ hpos.ne' hth]
    field_simp
  rw [splitBound, he, hB, min_eq_right (by nlinarith :
    overlapPoint n h h ε h + δ * (1 - overlapPoint n h h ε h) ≤ 1), hz]
  simp only [overlapPoint, overlapWeight, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, one_mul, div_div_eq_mul_div]
  ring

end DPLean.FixedCountAudit
