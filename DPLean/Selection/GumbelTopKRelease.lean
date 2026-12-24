import DPLean.Selection.Nucleus

/-!
# Gumbel top-k, then the release of one item: a truncation rule with a finite privacy cost

**The setting.** A decoder has private scaled scores `s i` for `V` items. Two neighbouring inputs change each score by at most `b`.
For the exact results the scores are also in the box `[0, a]` with `0 ≤ b ≤ a` (`BoxAdj`, see `DPLean.Selection.BoxSoftmax`).
Step 1 chooses `k` items by Gumbel top-k: add independent standard Gumbel noise to each score and keep the `k` largest values. The
chosen set stays secret. Step 2 releases ONE item of the chosen set.

* Rule U (`releaseU`): the released item is uniform on the chosen set.
* Rule S (`releaseS`): the released item is a second softmax draw on the same private scores, restricted to the chosen set, with new
  randomness.

**The model.** `gumbelTopK s J` is the probability of the ordered tuple `J`. It is the law of successive sampling without
replacement: a product of `k` ratios `exp (s (J ℓ)) / ∑ exp (s i)` with the sum over the items that remain (`gumbelTopK_eq_prod`).
The product formula is for tuples of distinct items; a tuple with a repeated item has the probability `0`. The equality of this law
and the law of the noisy top-k items is the usual Gumbel top-k identity. This file uses the finite law as the definition and does
not prove the identity. For `1 ≤ k ≤ V` the ordered law and the two release laws have the total mass `1` (`sum_gumbelTopK`,
`sum_releaseU`, `sum_releaseS`).

**The results for rule S.**

* `releaseS_le`: the probability of each item changes by a factor of at most `exp (2 k b)`. No box is necessary.
* `releaseS_universal_iff`: for fixed `k ≥ 1` and `b ≥ 0`, the number `2 k b` is the smallest parameter that is correct for all
  vocabulary sizes `V ≥ k` and all box widths `a ≥ b`.
* `releaseS_isLUB`, `releaseS_not_attained`: `2 k b` is the least upper bound of the logarithmic ratios. For `b > 0` it is not a
  maximum: each fixed pair of inputs has a strictly smaller ratio (`releaseS_lt`). The proof approaches the value with growing `V`
  and `a`.
* `releaseS_four_mul_fails`: for `V = 54`, `k = 3`, `b = log 2` and `a = log 144` there are neighbouring inputs in the box with a ratio
  above `exp (4 b) = 16`. So `4 b` is not a universal bound. This refutes a conjecture of our own research note, not of a published
  paper. The note conjectured that inputs with equal competitors give the exact parameter, and derived that the resulting two-level
  expression is at most `4 b`. This general comparison is not a theorem of this file. For these numbers the expression is below `4 b`
  (`twoLevelS_lt`). The file does not say that the example with 54 items is the worst one for its parameters. By the note and its
  review it is the value of the inputs with equal competitors (this is not a theorem of this file), but it is not the exact parameter.
  By `releaseS_universal_iff`, for `b > 0` no bound `C b` with a constant `C` that does not depend on `k` is correct.

**The results for rule U.** Let `f_U(x) = (1 - ∏_{j=1}^k (V - j) / (V - j + x)) / k` (`gumbelUniformProb`).

* `releaseU_box_iff`: for `1 ≤ k ≤ V` and `0 ≤ b ≤ a` the exact pure differential privacy parameter in the box is
  `gumbelUniformEps V k a b = log (f_U(e^(2 b - a)) / f_U(e^(-a)))`. The value is attained (`releaseU_attains`).
* `gumbelUniformEps_one`: for `k = 1` it is the parameter `boxEps V a b` of softmax sampling. `gumbelUniformEps_self`: for `k = V` it
  is `0`.
* `gumbelUniformEps_succ_lt`: it decreases strictly from `k` to `k + 1` for `1 ≤ k`, `k + 1 < V`, `b > 0`. So it is strictly below
  `boxEps V a b` for `1 < k < V` (`gumbelUniformEps_lt_boxEps`).

**Comparison with the unsafe rules.** Top-k, nucleus and min-p truncation on the private scores can have a positive floor of `δ`:
for some neighbouring inputs the kept sets differ, and no finite pure parameter is correct (see `DPLean.Selection.Nucleus` for
disjoint kept sets). The noisy rule S has a finite pure cost for each `k`, but its universal cost `2 k b` grows with `k`; the
second step of rule U does not use the scores, and rule U never costs more than softmax sampling.

**The proof.** Rule S, upper bound: fix the ordered tuple and the released item. Each of the `k` normalizers costs at most `b`, the
released item costs at most `b`, and the chosen items together with the normalizer of the second draw cost at most `(k - 1) b`.
Rule S, sharpness: take `N^k` light items, `k` heavy items and the weight ratio `N^(k+1)`. A light release comes almost always from
a tuple with light items only; the other tuples contribute a term of a smaller order. The recursion `twoGroupProb` gives the exact
probability for two groups, and it also gives the example with 54 items. Rule U: the probability to miss an item in `k` draws
increases with the weights of its competitors (`missP_mono`). For equal competitor weights in the two inputs, an induction on the
draws shows that the largest ratio occurs when all competitors have the largest weight (`compare_missP`). The referee report uses
exponential clocks for these two steps; the proofs here are finite inductions.

**Limits.** For `1 < k < V` the exact parameter of rule S for a fixed box and a fixed vocabulary is not in this file, and we do not
know a closed form. For `k = 1` and for `k = V` the law of rule S is the law of softmax sampling (a simple observation, not a theorem
of this file). The proof of the sharpness of `2 k b` lets `V` and `a` grow; this is sufficient. The file does not say that both must
grow. For example, for `k = 1` and `V = 2` the value `boxEps 2 a b` tends to `2 b` when only `a` grows. The exact results are for the
law of one released item, with a secret chosen set. The proof of the upper bound `2 k b` for rule S compares each pair (ordered tuple,
released item), so it also bounds the joint law of the two. The exact formula for rule U is only for the release of the item alone.

**Earlier work.** Gumbel top-k sampling as sampling without replacement: Kool, van Hoof and Welling (arXiv 1903.06059, Theorem 1).
The upper bound `2 k b` is partly known from private ranked top-k selection: Durfee and Rogers (arXiv 1905.04273, Lemma 4.2 and
Corollary 4.1). Rule S uses the private scores again after the selection, so post-processing of the chosen tuple is not sufficient
for it. This file proves that the same upper bound holds with this second use, and that it is sharp over all vocabularies and box
widths even if only one item is released. In a search until 24 December 2026 we did not find this sharpness, the example against
`4 b`, or the exact parameter of rule U for a finite box.
-/

open Finset

namespace DPLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The model: successive draws without replacement -/

/-- The items that are still available before the draw `ℓ`: not in the set `A`, and not one of the earlier draws `J m`, `m < ℓ`.
The set `A` is empty in the mechanism. A general `A` is useful for the induction. -/
def remaining (A : Finset ι) {k : ℕ} (J : Fin k → ι) (ℓ : Fin k) : Finset ι :=
  univ.filter fun i => i ∉ A ∧ ∀ m, m < ℓ → J m ≠ i

/-- The probability of the ordered tuple `J` when one draws `k` items one after the other, without replacement, in proportion to
the weights `w`, from the items outside `A`. The factor of the draw `ℓ` is `w (J ℓ) / ∑ w` with the sum over the remaining items.
The factor is `0` if the item `J ℓ` is not available any more, so a tuple with a repeated item has the probability `0`. -/
noncomputable def seqProb (w : ι → ℝ) (A : Finset ι) {k : ℕ} (J : Fin k → ι) : ℝ :=
  ∏ ℓ, truncLaw w (remaining A J ℓ) (J ℓ)

/-- The law of the ordered top-`k` tuple of `s i + G i` with independent standard Gumbel variables `G i`, in its exact finite form:
successive sampling without replacement with the weights `exp (s i)`. -/
noncomputable def gumbelTopK (s : ι → ℝ) {k : ℕ} (J : Fin k → ι) : ℝ := seqProb (fun j => Real.exp (s j)) ∅ J

/-- Rule U: the released item is uniform on the secret set of `k` chosen items. -/
noncomputable def releaseU (s : ι → ℝ) (k : ℕ) (i : ι) : ℝ :=
  ∑ J : Fin k → ι, gumbelTopK s J * if i ∈ univ.image J then 1 / (k : ℝ) else 0

/-- Rule S: the released item is a second, independent softmax draw on the same scores, restricted to the secret set of `k` chosen
items. -/
noncomputable def releaseS (s : ι → ℝ) (k : ℕ) (i : ι) : ℝ :=
  ∑ J : Fin k → ι, gumbelTopK s J * truncLaw (fun j => Real.exp (s j)) (univ.image J) i

/-- The expectation of `F (A ∪ {chosen items})` after `k` draws from the items outside `A`. -/
private noncomputable def drawE (w : ι → ℝ) (k : ℕ) (A : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ J : Fin k → ι, seqProb w A J * F (A ∪ univ.image J)

private theorem drawE_zero (w : ι → ℝ) (A : Finset ι) (F : Finset ι → ℝ) : drawE w 0 A F = F A := by
  simp [drawE, seqProb]

private theorem remaining_cons_zero (A : Finset ι) {k : ℕ} (i : ι) (J : Fin k → ι) :
    remaining A (Fin.cons i J : Fin (k + 1) → ι) 0 = Aᶜ := by
  ext x; simp [remaining]

private theorem remaining_cons_succ (A : Finset ι) {k : ℕ} (i : ι) (J : Fin k → ι) (ℓ : Fin k) :
    remaining A (Fin.cons i J : Fin (k + 1) → ι) ℓ.succ = remaining (insert i A) J ℓ := by
  ext x
  simp only [remaining, mem_filter, mem_univ, true_and, mem_insert, not_or, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_lt_succ_iff, Fin.succ_pos, forall_const]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
  · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, fun h => h2 h.symm, h3⟩

/-- The first draw, then the other draws. -/
private theorem drawE_succ (w : ι → ℝ) (k : ℕ) (A : Finset ι) (F : Finset ι → ℝ) :
    drawE w (k + 1) A F = ∑ i ∈ Aᶜ, w i / (∑ j ∈ Aᶜ, w j) * drawE w k (insert i A) F := by
  have h1 : drawE w (k + 1) A F = ∑ i, truncLaw w Aᶜ i * drawE w k (insert i A) F := by
    unfold drawE
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    have h2 : A ∪ univ.image (Fin.cons i J : Fin (k + 1) → ι) = insert i A ∪ univ.image J := by
      ext x
      simp only [mem_union, mem_image, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_insert]
      constructor
      · rintro (h | h | h)
        exacts [Or.inl (Or.inr h), Or.inl (Or.inl h.symm), Or.inr h]
      · rintro ((h | h) | h)
        exacts [Or.inr (Or.inl h.symm), Or.inl h, Or.inr (Or.inr h)]
    change seqProb w A (Fin.cons i J : Fin (k + 1) → ι) * F (A ∪ univ.image (Fin.cons i J : Fin (k + 1) → ι)) = _
    rw [h2, seqProb, Fin.prod_univ_succ, remaining_cons_zero, seqProb]
    simp only [remaining_cons_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [h1, ← sum_subset (subset_univ Aᶜ) fun i _ hi => by rw [truncLaw, ite_eq_right hi, zero_mul]]
  exact sum_congr rfl fun i hi => by rw [truncLaw, ite_eq_left hi]

/-- The probabilities of the `k`-tuples have the sum `1` if at least `k` items are available. -/
private theorem drawE_one {w : ι → ℝ} (hw : ∀ i, 0 < w i) (k : ℕ) :
    ∀ A : Finset ι, k ≤ (Aᶜ).card → drawE w k A (fun _ => 1) = 1 := by
  induction k with
  | zero => intro A _; rw [drawE_zero]
  | succ k ih =>
    intro A hA
    have hne : (Aᶜ).Nonempty := card_pos.1 (by omega)
    have hS : 0 < ∑ j ∈ Aᶜ, w j := sum_pos (fun j _ => hw j) hne
    rw [drawE_succ, sum_congr rfl fun i hi => by
      rw [ih (insert i A) (by rw [compl_insert, card_erase_of_mem hi]; omega), mul_one], ← sum_div, div_self hS.ne']

private theorem seqProb_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (A : Finset ι) {k : ℕ} (J : Fin k → ι) : 0 ≤ seqProb w A J :=
  prod_nonneg fun _ _ => truncLaw_nonneg (fun i => (hw i).le) _ _

theorem gumbelTopK_nonneg (s : ι → ℝ) {k : ℕ} (J : Fin k → ι) : 0 ≤ gumbelTopK s J :=
  seqProb_nonneg (fun _ => Real.exp_pos _) _ _

/-- A tuple with a repeated item has the probability `0`. -/
theorem gumbelTopK_eq_zero (s : ι → ℝ) {k : ℕ} {J : Fin k → ι} (hJ : ¬ Function.Injective J) : gumbelTopK s J = 0 := by
  obtain ⟨m, ℓ, hlt, he⟩ : ∃ m ℓ, m < ℓ ∧ J m = J ℓ := by
    simp only [Function.Injective, not_forall] at hJ
    obtain ⟨x, y, h, hne⟩ := hJ
    rcases lt_or_gt_of_ne hne with h' | h'
    exacts [⟨x, y, h', h⟩, ⟨y, x, h', h.symm⟩]
  rw [gumbelTopK, seqProb]
  refine prod_eq_zero (mem_univ ℓ) ?_
  rw [truncLaw, ite_eq_right]
  simp only [remaining, mem_filter, not_and, not_forall]
  exact fun _ _ => ⟨m, hlt, fun h => h he⟩

/-- For distinct items the probability is the product of the softmax ratios on the remaining items. -/
theorem gumbelTopK_eq_prod (s : ι → ℝ) {k : ℕ} {J : Fin k → ι} (hJ : Function.Injective J) :
    gumbelTopK s J = ∏ ℓ, Real.exp (s (J ℓ)) / ∑ i ∈ remaining ∅ J ℓ, Real.exp (s i) := by
  rw [gumbelTopK, seqProb]
  refine prod_congr rfl fun ℓ _ => ?_
  rw [truncLaw, ite_eq_left]
  simp only [remaining, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and]
  exact fun m hm h => hm.ne (hJ h)

/-- The ordered top-`k` law is a probability law for `k ≤ V`. -/
theorem sum_gumbelTopK (s : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) : ∑ J : Fin k → ι, gumbelTopK s J = 1 := by
  have h := drawE_one (w := fun j => Real.exp (s j)) (fun _ => Real.exp_pos _) k ∅ (by simpa using hk)
  simpa [drawE, gumbelTopK] using h

/-- Rule U gives a probability law for `1 ≤ k ≤ V`. -/
theorem sum_releaseU (s : ι → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) : ∑ i, releaseU s k i = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  simp only [releaseU]
  rw [sum_comm]
  refine (sum_congr rfl fun J _ => ?_).trans (sum_gumbelTopK s hk)
  by_cases hJ : Function.Injective J
  · rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, card_image_of_injective _ hJ, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp [gumbelTopK_eq_zero s hJ]

/-- Rule S gives a probability law for `1 ≤ k ≤ V`. -/
theorem sum_releaseS (s : ι → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) : ∑ i, releaseS s k i = 1 := by
  simp only [releaseS]
  rw [sum_comm]
  refine (sum_congr rfl fun J _ => ?_).trans (sum_gumbelTopK s hk)
  have hne : (univ.image J).Nonempty := ⟨J ⟨0, hk1⟩, mem_image_of_mem _ (mem_univ _)⟩
  have h := sum_truncLaw (p := fun j => Real.exp (s j)) (N := univ.image J) (sum_pos (fun j _ => Real.exp_pos _) hne)
  rw [← mul_sum, ← sum_subset (subset_univ (univ.image J)) fun i _ hi => by rw [truncLaw, ite_eq_right hi], h, mul_one]

theorem releaseS_nonneg (s : ι → ℝ) (k : ℕ) (i : ι) : 0 ≤ releaseS s k i :=
  sum_nonneg fun _ _ => mul_nonneg (gumbelTopK_nonneg _ _) (truncLaw_nonneg (fun _ => (Real.exp_pos _).le) _ _)

/-! ### Rule S: the upper bound `2 k b` -/

section UpperS

variable {s s' : ι → ℝ} {b : ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem exp_le_mul (h : ∀ i, |s i - s' i| ≤ b) (i : ι) : Real.exp (s i) ≤ Real.exp b * Real.exp (s' i) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.1 (h i)).2]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_exp_le_mul (h : ∀ i, |s i - s' i| ≤ b) (N : Finset ι) :
    ∑ i ∈ N, Real.exp (s i) ≤ Real.exp b * ∑ i ∈ N, Real.exp (s' i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => exp_le_mul h i

omit [Fintype ι] in
/-- The chosen items and the normalizer of the second draw together cost at most `(k - 1) b`. -/
private theorem prod_mul_sum_le (h : ∀ i, |s i - s' i| ≤ b) (S : Finset ι) :
    Real.exp b * ((∏ j ∈ S, Real.exp (s j)) * ∑ m ∈ S, Real.exp (s' m)) ≤
      Real.exp b ^ S.card * ((∏ j ∈ S, Real.exp (s' j)) * ∑ m ∈ S, Real.exp (s m)) := by
  simp only [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have h1 : ∏ j ∈ S.erase m, Real.exp (s j) ≤ Real.exp b ^ (S.erase m).card * ∏ j ∈ S.erase m, Real.exp (s' j) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => exp_le_mul h j
  rw [← mul_prod_erase S _ hm, ← mul_prod_erase S (fun j => Real.exp (s' j)) hm, ← card_erase_add_one hm, pow_succ]
  have h2 : 0 ≤ Real.exp b * Real.exp (s m) * Real.exp (s' m) := by positivity
  calc _ = Real.exp b * Real.exp (s m) * Real.exp (s' m) * ∏ j ∈ S.erase m, Real.exp (s j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-- One latent tuple `J` and one released item `i`. -/
private theorem term_le (h : ∀ i, |s i - s' i| ≤ b) {k : ℕ} (J : Fin k → ι) (i : ι) :
    gumbelTopK s J * truncLaw (fun j => Real.exp (s j)) (univ.image J) i ≤
        Real.exp (2 * k * b) * (gumbelTopK s' J * truncLaw (fun j => Real.exp (s' j)) (univ.image J) i) ∧
      (0 < b → Function.Injective J → i ∈ univ.image J →
        gumbelTopK s J * truncLaw (fun j => Real.exp (s j)) (univ.image J) i <
          Real.exp (2 * k * b) * (gumbelTopK s' J * truncLaw (fun j => Real.exp (s' j)) (univ.image J) i)) := by
  by_cases hJ : Function.Injective J
  swap
  · simp [gumbelTopK_eq_zero _ hJ, hJ]
  by_cases hi : i ∈ univ.image J
  swap
  · simp [truncLaw, hi]
  have h' : ∀ i, |s' i - s i| ≤ b := fun i => by rw [abs_sub_comm]; exact h i
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    obtain ⟨x, _, _⟩ := mem_image.1 hi
    exact ⟨k - 1, by have := x.2; omega⟩
  set B := Real.exp b with hB
  have hB0 : 0 < B := Real.exp_pos b
  have hBk : Real.exp (2 * ((m + 1 : ℕ) : ℝ) * b) = B ^ m * B ^ (m + 2) := by
    rw [← pow_add, hB, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  let Z : Fin (m + 1) → ℝ := fun ℓ => ∑ j ∈ remaining ∅ J ℓ, Real.exp (s j)
  let Z' : Fin (m + 1) → ℝ := fun ℓ => ∑ j ∈ remaining ∅ J ℓ, Real.exp (s' j)
  have hrem : ∀ ℓ, J ℓ ∈ remaining ∅ J ℓ := fun ℓ => by
    simp only [remaining, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and]
    exact fun m hm h => hm.ne (hJ h)
  have hZ : ∀ ℓ, 0 < Z ℓ := fun ℓ => sum_pos (fun _ _ => Real.exp_pos _) ⟨_, hrem ℓ⟩
  have hZ' : ∀ ℓ, 0 < Z' ℓ := fun ℓ => sum_pos (fun _ _ => Real.exp_pos _) ⟨_, hrem ℓ⟩
  have hW : 0 < ∑ j ∈ univ.image J, Real.exp (s j) := sum_pos (fun _ _ => Real.exp_pos _) ⟨_, hi⟩
  have hW' : 0 < ∑ j ∈ univ.image J, Real.exp (s' j) := sum_pos (fun _ _ => Real.exp_pos _) ⟨_, hi⟩
  -- the chosen items
  have hC : (∏ ℓ, Real.exp (s (J ℓ))) * ∑ j ∈ univ.image J, Real.exp (s' j) ≤
      B ^ m * ((∏ ℓ, Real.exp (s' (J ℓ))) * ∑ j ∈ univ.image J, Real.exp (s j)) := by
    have h1 := prod_mul_sum_le h (univ.image J)
    rw [prod_image fun x _ y _ h => hJ h, prod_image fun x _ y _ h => hJ h, card_image_of_injective _ hJ, card_univ,
      Fintype.card_fin, pow_succ, mul_comm (Real.exp b ^ m), mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 hB0
  -- the later normalizers
  have hT : ∏ ℓ : Fin m, Z' ℓ.succ ≤ B ^ m * ∏ ℓ : Fin m, Z ℓ.succ := by
    calc ∏ ℓ : Fin m, Z' ℓ.succ ≤ ∏ ℓ : Fin m, B * Z ℓ.succ :=
          prod_le_prod₀ (fun ℓ _ => (hZ' _).le) fun ℓ _ => sum_exp_le_mul h' _
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hT0 : 0 < ∏ ℓ : Fin m, Z' ℓ.succ := prod_pos fun ℓ _ => hZ' _
  -- the released item and the first normalizer
  have hwi := exp_le_mul h i
  have h0 := sum_exp_le_mul h' (remaining ∅ J 0)
  have hF : Real.exp (s i) * Z' 0 ≤ B ^ 2 * (Real.exp (s' i) * Z 0) := by
    calc _ ≤ (B * Real.exp (s' i)) * (B * Z 0) := mul_le_mul hwi h0 (hZ' 0).le (by positivity)
      _ = _ := by ring
  have hFlt : 0 < b → Real.exp (s i) * Z' 0 < B ^ 2 * (Real.exp (s' i) * Z 0) := by
    intro hb
    have hB1 : 1 < B := Real.one_lt_exp_iff.2 hb
    have hr : i ∈ remaining ∅ J 0 := by simp [remaining]
    have e1 : Z' 0 = Real.exp (s' i) + ∑ j ∈ (remaining ∅ J 0).erase i, Real.exp (s' j) := (add_sum_erase _ _ hr).symm
    have e2 : Z 0 = Real.exp (s i) + ∑ j ∈ (remaining ∅ J 0).erase i, Real.exp (s j) := (add_sum_erase _ _ hr).symm
    have h3 := sum_exp_le_mul h' ((remaining ∅ J 0).erase i)
    have h4 : 0 ≤ ∑ j ∈ (remaining ∅ J 0).erase i, Real.exp (s' j) := sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h5 := mul_le_mul hwi h3 h4 (by positivity)
    have h6 : Real.exp (s i) * Real.exp (s' i) < B ^ 2 * (Real.exp (s' i) * Real.exp (s i)) := by
      have h7 : 0 < Real.exp (s i) * Real.exp (s' i) := by positivity
      have h8 : 1 < B ^ 2 := one_lt_pow₀ hB1 two_ne_zero
      rw [mul_comm (Real.exp (s' i))]
      exact lt_mul_of_one_lt_left h7 h8
    rw [e1, e2]
    nlinarith
  rw [gumbelTopK_eq_prod s hJ, gumbelTopK_eq_prod s' hJ, truncLaw, truncLaw, ite_eq_left hi, ite_eq_left hi, hBk,
    prod_div_distrib, prod_div_distrib, div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  have hP : 0 < (∏ ℓ, Z ℓ) * ∑ j ∈ univ.image J, Real.exp (s j) := mul_pos (prod_pos fun ℓ _ => hZ ℓ) hW
  have hP' : 0 < (∏ ℓ, Z' ℓ) * ∑ j ∈ univ.image J, Real.exp (s' j) := mul_pos (prod_pos fun ℓ _ => hZ' ℓ) hW'
  have hC0 : 0 < (∏ ℓ, Real.exp (s (J ℓ))) * ∑ j ∈ univ.image J, Real.exp (s' j) :=
    mul_pos (prod_pos fun _ _ => Real.exp_pos _) hW'
  have hG0 : 0 < B ^ 2 * (Real.exp (s' i) * Z 0) := by have := hZ 0; positivity
  have eL : ((∏ ℓ, Real.exp (s (J ℓ))) * Real.exp (s i)) * ((∏ ℓ, Z' ℓ) * ∑ j ∈ univ.image J, Real.exp (s' j)) =
      ((∏ ℓ, Real.exp (s (J ℓ))) * ∑ j ∈ univ.image J, Real.exp (s' j)) *
        ((Real.exp (s i) * Z' 0) * ∏ ℓ : Fin m, Z' ℓ.succ) := by
    rw [Fin.prod_univ_succ Z']; ring
  have eR : (B ^ m * B ^ (m + 2) * ((∏ ℓ, Real.exp (s' (J ℓ))) * Real.exp (s' i))) *
        ((∏ ℓ, Z ℓ) * ∑ j ∈ univ.image J, Real.exp (s j)) =
      (B ^ m * ((∏ ℓ, Real.exp (s' (J ℓ))) * ∑ j ∈ univ.image J, Real.exp (s j))) *
        ((B ^ 2 * (Real.exp (s' i) * Z 0)) * (B ^ m * ∏ ℓ : Fin m, Z ℓ.succ)) := by
    rw [Fin.prod_univ_succ Z]; ring
  constructor
  · refine (div_le_div_iff₀ hP hP').2 ?_
    change _ * ((∏ ℓ, Z' ℓ) * _) ≤ _ * ((∏ ℓ, Z ℓ) * _)
    rw [eL, eR]
    exact mul_le_mul hC (mul_le_mul hF hT hT0.le hG0.le)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hZ' 0).le) hT0.le) (hC0.le.trans hC)
  · intro hb _ _
    refine (div_lt_div_iff₀ hP hP').2 ?_
    change _ * ((∏ ℓ, Z' ℓ) * _) < _ * ((∏ ℓ, Z ℓ) * _)
    rw [eL, eR]
    exact mul_lt_mul' hC (mul_lt_mul (hFlt hb) hT hT0 hG0.le)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hZ' 0).le) hT0.le) (hC0.trans_le hC)

end UpperS

/-- **Rule S, the upper bound.** If each score changes by at most `b`, then the probability of each released item changes by a
factor of at most `exp (2 k b)`. The scores do not need to be in a box, and `k` is arbitrary (for `k = 0` and for `k > V` both
sides are `0`). -/
theorem releaseS_le {s s' : ι → ℝ} {b : ℝ} (h : ∀ i, |s i - s' i| ≤ b) (k : ℕ) (i : ι) :
    releaseS s k i ≤ Real.exp (2 * k * b) * releaseS s' k i := by
  rw [releaseS, releaseS, mul_sum]
  exact sum_le_sum fun J _ => (term_le h J i).1

/-- **The bound `2 k b` is never attained** for `b > 0` and `1 ≤ k ≤ V`. -/
theorem releaseS_lt {s s' : ι → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ i, |s i - s' i| ≤ b) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) (i : ι) : releaseS s k i < Real.exp (2 * k * b) * releaseS s' k i := by
  rw [releaseS, releaseS, mul_sum]
  refine sum_lt_sum (fun J _ => (term_le h J i).1) ?_
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := ι) (by simpa using hk)
  refine ⟨fun x => Equiv.swap (e ⟨0, hk1⟩) i (e x), mem_univ _, (term_le h _ i).2 hb ?_ ?_⟩
  · exact (Equiv.injective _).comp e.injective
  · exact mem_image.2 ⟨⟨0, hk1⟩, mem_univ _, Equiv.swap_apply_left _ _⟩

theorem releaseS_pos (s : ι → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (i : ι) : 0 < releaseS s k i := by
  have h := releaseS_lt (s := s) (s' := s) one_pos (fun j => by simp) hk1 hk i
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ((releaseS_nonneg s k i).trans_lt h)

/-! ### Rule S on two groups of items -/

/-- Two groups: `l` light items with the weight `x` and `H` heavy items with the weight `y`. `twoGroupProb l H x y t r h` is the
probability that the released item is light, when `r` light items and `h` heavy items are chosen and `t` draws are left. -/
noncomputable def twoGroupProb (l H : ℕ) (x y : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, r, h => r * x / (r * x + h * y)
  | t + 1, r, h => (((l : ℝ) - r) * x * twoGroupProb l H x y t (r + 1) h + ((H : ℝ) - h) * y * twoGroupProb l H x y t r (h + 1)) /
      (((l : ℝ) - r) * x + ((H : ℝ) - h) * y)

omit [Fintype ι] in
private theorem sum_two (L N : Finset ι) (f : ι → ℝ) (u v : ℝ) (hu : ∀ i ∈ N, i ∈ L → f i = u) (hv : ∀ i ∈ N, i ∉ L → f i = v) :
    ∑ i ∈ N, f i = (N ∩ L).card * u + (N \ L).card * v := by
  rw [← sum_inter_add_sum_sdiff N L, sum_congr rfl fun i hi => hu i (mem_inter.1 hi).1 (mem_inter.1 hi).2,
    sum_congr rfl fun i hi => hv i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

private theorem drawE_lump (L : Finset ι) (x y : ℝ) (t : ℕ) : ∀ A : Finset ι,
    drawE (fun j => if j ∈ L then x else y) t A
        (fun N => ∑ i ∈ L, truncLaw (fun j => if j ∈ L then x else y) N i) =
      twoGroupProb L.card (Lᶜ).card x y t (A ∩ L).card (A \ L).card := by
  induction t with
  | zero =>
    intro A
    rw [drawE_zero, twoGroupProb]
    simp only [truncLaw]
    rw [sum_ite_mem, inter_comm L A, ← sum_div, sum_two L A _ x y (fun i _ h => by simp [h]) (fun i _ h => by simp [h]),
      sum_congr rfl fun i hi => by rw [ite_eq_left (mem_inter.1 hi).2], sum_const, nsmul_eq_mul]
  | succ t ih =>
    intro A
    have c1 : ((Aᶜ ∩ L).card : ℝ) = (L.card : ℝ) - (A ∩ L).card := by
      have h := card_sdiff_add_card_inter L A
      have e : Aᶜ ∩ L = L \ A := by ext i; simp [and_comm]
      rw [e, inter_comm A L, ← h]; push_cast; ring
    have c2 : ((Aᶜ \ L).card : ℝ) = ((Lᶜ).card : ℝ) - (A \ L).card := by
      have h := card_sdiff_add_card_inter Lᶜ A
      have e : Aᶜ \ L = Lᶜ \ A := by ext i; simp [and_comm]
      have e' : A \ L = Lᶜ ∩ A := by ext i; simp [and_comm]
      rw [e, e', ← h]; push_cast; ring
    rw [drawE_succ, twoGroupProb, sum_two L Aᶜ (fun j => if j ∈ L then x else y) x y (fun i _ h => by simp [h])
      (fun i _ h => by simp [h]), c1, c2]
    rw [sum_two L Aᶜ _
      (x / (((L.card : ℝ) - (A ∩ L).card) * x + (((Lᶜ).card : ℝ) - (A \ L).card) * y) *
        twoGroupProb L.card (Lᶜ).card x y t ((A ∩ L).card + 1) (A \ L).card)
      (y / (((L.card : ℝ) - (A ∩ L).card) * x + (((Lᶜ).card : ℝ) - (A \ L).card) * y) *
        twoGroupProb L.card (Lᶜ).card x y t (A ∩ L).card ((A \ L).card + 1)) ?_ ?_, c1, c2]
    · ring
    · intro i hi hL
      have hA : i ∉ A := mem_compl.1 hi
      rw [ih, ite_eq_left hL, insert_inter_of_mem hL, insert_sdiff_of_mem _ hL, card_insert_of_notMem (by simp [hA])]
    · intro i hi hL
      have hA : i ∉ A := mem_compl.1 hi
      rw [ih, ite_eq_right hL, insert_inter_of_notMem hL, insert_sdiff_of_notMem _ hL, card_insert_of_notMem (by simp [hA])]

/-- The two-level scores: `u` on the light set `L` and `v` on the other items. The probability that rule S releases a light item
is given by the recursion `twoGroupProb`. -/
theorem sum_releaseS_two (L : Finset ι) (u v : ℝ) (k : ℕ) :
    ∑ i ∈ L, releaseS (fun j => if j ∈ L then u else v) k i = twoGroupProb L.card (Lᶜ).card (Real.exp u) (Real.exp v) k 0 0 := by
  have h := drawE_lump L (Real.exp u) (Real.exp v) k ∅
  rw [empty_inter, empty_sdiff, card_empty] at h
  have e : (fun j => Real.exp (if j ∈ L then u else v)) = fun j => if j ∈ L then Real.exp u else Real.exp v := by
    ext j; split_ifs <;> rfl
  rw [← h, drawE]
  simp only [releaseS, gumbelTopK, e, empty_union, mul_sum]
  rw [sum_comm]

omit [Fintype ι] in
private theorem boxAdj_two (L : Finset ι) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    BoxAdj a b (fun j => if j ∈ L then b else a - b) (fun j => if j ∈ L then 0 else a) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> dsimp only <;> split_ifs
  all_goals first | (constructor <;> linarith) | (rw [abs_le]; constructor <;> linarith)

/-! ### Rule S: the bound `4 b` fails -/

private def lightSet (n m : ℕ) : Finset (Fin (n + m)) := univ.map (Fin.castAddEmb m)

private theorem card_lightSet (n m : ℕ) : (lightSet n m).card = n := by simp [lightSet]

private theorem card_lightSet_compl (n m : ℕ) : ((lightSet n m)ᶜ).card = m := by
  rw [card_compl, card_lightSet, Fintype.card_fin]; omega

/-- **The bound `4 b` fails for rule S.** Vocabulary `54`, `k = 3`, `b = log 2`, `a = log 144`: there are two neighbouring score
vectors in the box and one item whose probability changes by a factor above `exp (4 b) = 16`. (The bound `4 b` was a conjecture of
our own research note, not of a published paper.) -/
theorem releaseS_four_mul_fails : ∃ s s' : Fin 54 → ℝ, BoxAdj (Real.log 144) (Real.log 2) s s' ∧
    ∃ i, Real.exp (4 * Real.log 2) * releaseS s' 3 i < releaseS s 3 i := by
  let L : Finset (Fin 54) := lightSet 50 4
  have hL : L.card = 50 := card_lightSet 50 4
  have hL' : (Lᶜ).card = 4 := card_lightSet_compl 50 4
  refine ⟨_, _, boxAdj_two L (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) (by norm_num)), ?_⟩
  have h16 : Real.exp (4 * Real.log 2) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  by_contra hcon
  push Not at hcon
  have h := sum_le_sum fun i (_ : i ∈ L) => hcon i
  rw [← mul_sum, sum_releaseS_two, sum_releaseS_two, hL, hL', h16, Real.exp_sub, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num), Real.exp_zero] at h
  revert h
  simp only [twoGroupProb]
  norm_num

/-- The two-level expression of our research note for rule S: `f_S(e^(2 b - a)) / f_S(e^(-a))` with
`f_S(x) = (1 - ∏_{j=1}^k (V - j) / (V - j + x)) * x / (x + k - 1)`. -/
noncomputable def twoLevelS (V k : ℕ) (x : ℝ) : ℝ :=
  (1 - ∏ j ∈ range k, ((V : ℝ) - (j + 1)) / ((V : ℝ) - (j + 1) + x)) * (x / (x + k - 1))

/-- For the parameters of `releaseS_four_mul_fails` the two-level expression is below `16`. So it is not the exact parameter of
rule S. -/
theorem twoLevelS_lt : twoLevelS 54 3 (Real.exp (2 * Real.log 2 - Real.log 144)) / twoLevelS 54 3 (Real.exp (-Real.log 144)) <
    Real.exp (4 * Real.log 2) := by
  have h16 : Real.exp (4 * Real.log 2) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  rw [h16, Real.exp_sub, h4, Real.exp_neg, Real.exp_log (by norm_num)]
  simp only [twoLevelS, prod_range_succ, prod_range_zero]
  norm_num

/-! ### Rule S: the constant `2 k` is sharp -/

private theorem lump_nonneg {l H : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℕ) :
    ∀ r h, r + t ≤ l → h + t ≤ H → 0 ≤ twoGroupProb l H x y t r h := by
  induction t with
  | zero => intro r h _ _; rw [twoGroupProb]; positivity
  | succ t ih =>
    intro r h hr hh
    have h1 := ih (r + 1) h (by omega) (by omega)
    have h2 := ih r (h + 1) (by omega) (by omega)
    have h3 : (0 : ℝ) ≤ (l : ℝ) - r := sub_nonneg.2 (by exact_mod_cast (by omega : r ≤ l))
    have h4 : (0 : ℝ) ≤ (H : ℝ) - h := sub_nonneg.2 (by exact_mod_cast (by omega : h ≤ H))
    rw [twoGroupProb]
    positivity

/-- The lower bound: all chosen items are light. -/
private theorem le_lump {l H : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℕ) :
    ∀ r, 1 ≤ r + t → r + t ≤ l → t ≤ H →
      ∏ j ∈ range t, ((l : ℝ) - (r + j)) * x / (((l : ℝ) - (r + j)) * x + H * y) ≤ twoGroupProb l H x y t r 0 := by
  induction t with
  | zero =>
    intro r hr _ _
    have : (0 : ℝ) < r := by exact_mod_cast hr
    rw [twoGroupProb, prod_range_zero, Nat.cast_zero, zero_mul, add_zero, div_self (by positivity)]
  | succ t ih =>
    intro r _ hr ht
    have h1 := ih (r + 1) (by omega) (by omega) (by omega)
    have h2 := lump_nonneg hx hy t r 1 (l := l) (H := H) (by omega) (by omega)
    have h3 : (0 : ℝ) < (l : ℝ) - r := sub_pos.2 (by exact_mod_cast (by omega : r < l))
    have h4 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rw [prod_range_succ', twoGroupProb, Nat.cast_zero, add_zero, sub_zero, zero_add, add_div]
    have e : ∏ j ∈ range t, ((l : ℝ) - (r + (j + 1 : ℕ))) * x / (((l : ℝ) - (r + (j + 1 : ℕ))) * x + H * y) =
        ∏ j ∈ range t, ((l : ℝ) - ((r + 1 : ℕ) + j)) * x / (((l : ℝ) - ((r + 1 : ℕ) + j)) * x + H * y) := by
      refine prod_congr rfl fun j _ => ?_
      push_cast; rw [show (r : ℝ) + (j + 1) = r + 1 + j by ring]
    rw [e, mul_comm]
    have h5 : 0 ≤ (H : ℝ) * y * twoGroupProb l H x y t r 1 / (((l : ℝ) - r) * x + H * y) := by positivity
    have h6 : 0 ≤ ((l : ℝ) - r) * x / (((l : ℝ) - r) * x + H * y) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h1 h6
    rw [mul_div_right_comm (((l : ℝ) - r) * x)]
    linarith

section LumpUpper

variable {l H : ℕ} {M : ℝ}

/-- The probability of a light draw is at most `l / M` while a heavy item is available. -/
private theorem light_le (hM : 0 < M) {r h : ℕ} (hr : r ≤ l) (hh : h < H) :
    0 < ((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M ∧ 0 ≤ ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M) ∧
      ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M) ≤ l / M ∧
      ((H : ℝ) - h) * M / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M) =
        1 - ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M) ∧
      ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M) ≤ 1 := by
  have h1 : (0 : ℝ) ≤ (l : ℝ) - r := sub_nonneg.2 (by exact_mod_cast hr)
  have h2 : (1 : ℝ) ≤ (H : ℝ) - h := by
    have : ((h + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hh
    push_cast at this; linarith
  have h3 : M ≤ ((H : ℝ) - h) * M := le_mul_of_one_le_left hM.le h2
  have h4 : 0 < ((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M := by linarith
  refine ⟨h4, by positivity, ?_, ?_, ?_⟩
  · exact div_le_div₀ (Nat.cast_nonneg l) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hM (by linarith)
  · rw [eq_sub_iff_add_eq, ← add_div, add_comm, div_self h4.ne']
  · exact (div_le_one h4).2 (by linarith)

/-- With at least one heavy item in the chosen set the final light probability is of the order `1 / M`. -/
private theorem lump_le_mixed (hM : 0 < M) (t : ℕ) : ∀ r h, 1 ≤ h → r + t ≤ l → h + t ≤ H →
    twoGroupProb l H 1 M t r h ≤ (r + t * (l / M)) / M := by
  induction t with
  | zero =>
    intro r h hh _ _
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have h2 : M ≤ h * M := le_mul_of_one_le_left hM.le h1
    rw [twoGroupProb, Nat.cast_zero, zero_mul, add_zero, mul_one]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hM (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  | succ t ih =>
    intro r h hh hr hH
    obtain ⟨h0, h1, h2, h3, h4⟩ := light_le (l := l) (H := H) hM (r := r) (h := h) (by omega) (by omega)
    have i1 := ih (r + 1) h hh (by omega) (by omega)
    have i2 := ih r (h + 1) (by omega) (by omega) (by omega)
    rw [twoGroupProb, add_div, mul_div_right_comm, mul_div_right_comm _ (twoGroupProb l H 1 M t r (h + 1)), h3]
    set q := ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + ((H : ℝ) - h) * M)
    calc _ ≤ q * (((r + 1 : ℕ) + t * (l / M)) / M) + (1 - q) * ((r + t * (l / M)) / M) :=
          add_le_add (mul_le_mul_of_nonneg_left i1 h1) (mul_le_mul_of_nonneg_left i2 (by linarith))
      _ = (r + t * (l / M) + q) / M := by push_cast; ring
      _ ≤ _ := by
        push_cast
        exact div_le_div_of_nonneg_right (by linarith) hM.le

/-- With no heavy item in the chosen set: the all-light term plus an error. -/
private theorem lump_le_light (hM : 0 < M) (hlM : (l : ℝ) ≤ M) (K : ℕ) (t : ℕ) : ∀ r, r + t ≤ K → r + t ≤ l → t ≤ H →
    twoGroupProb l H 1 M t r 0 ≤
      ∏ j ∈ range t, ((l : ℝ) - (r + j)) * 1 / (((l : ℝ) - (r + j)) * 1 + H * M) + t * (K / M) := by
  induction t with
  | zero =>
    intro r _ _ _
    rw [twoGroupProb, prod_range_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero, add_zero]
    exact div_self_le_one _
  | succ t ih =>
    intro r hK hr hH
    obtain ⟨h0, h1, h2, h3, h4⟩ := light_le (l := l) (H := H) hM (r := r) (h := 0) (by omega) (by omega)
    have i1 := ih (r + 1) (by omega) (by omega) (by omega)
    have i2 := lump_le_mixed (l := l) (H := H) hM t r 1 le_rfl (by omega) (by omega)
    have hp : (l : ℝ) / M ≤ 1 := (div_le_one hM).2 hlM
    have i3 : (r + t * ((l : ℝ) / M)) / M ≤ K / M := by
      refine div_le_div_of_nonneg_right ?_ hM.le
      have h5 : (t : ℝ) * (l / M) ≤ t * 1 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t)
      have h6 : ((r + t : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : r + t ≤ K)
      push_cast at h6; linarith
    have hKM : (0 : ℝ) ≤ K / M := div_nonneg (Nat.cast_nonneg K) hM.le
    have e : ∏ j ∈ range t, ((l : ℝ) - (r + (j + 1 : ℕ))) * 1 / (((l : ℝ) - (r + (j + 1 : ℕ))) * 1 + H * M) =
        ∏ j ∈ range t, ((l : ℝ) - ((r + 1 : ℕ) + j)) * 1 / (((l : ℝ) - ((r + 1 : ℕ) + j)) * 1 + H * M) := by
      refine prod_congr rfl fun j _ => ?_
      push_cast; rw [show (r : ℝ) + (j + 1) = r + 1 + j by ring]
    rw [twoGroupProb, add_div, mul_div_right_comm, mul_div_right_comm _ (twoGroupProb l H 1 M t r (0 + 1)), h3, prod_range_succ', e]
    rw [Nat.cast_zero, sub_zero] at h1 h4 ⊢
    rw [add_zero, zero_add]
    set q := ((l : ℝ) - r) * 1 / (((l : ℝ) - r) * 1 + (H : ℝ) * M)
    set P := ∏ j ∈ range t, ((l : ℝ) - ((r + 1 : ℕ) + j)) * 1 / (((l : ℝ) - ((r + 1 : ℕ) + j)) * 1 + H * M)
    have hD : (0 : ℝ) ≤ t * (K / M) := mul_nonneg (Nat.cast_nonneg t) hKM
    have j1 := mul_le_mul_of_nonneg_left i1 h1
    have j2 := mul_le_mul_of_nonneg_left (i2.trans i3) (sub_nonneg.2 h4)
    have j3 : q * (t * (K / M)) ≤ t * (K / M) := mul_le_of_le_one_left hD h4
    have j4 : (1 - q) * (K / M) ≤ K / M := mul_le_of_le_one_left hKM (by linarith)
    push_cast
    nlinarith

/-- The upper bound for the event "the released item is light". -/
private theorem lump_le (hM : 0 < M) (hlM : (l : ℝ) ≤ M) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    twoGroupProb l k 1 M k 0 0 ≤
      ∏ j ∈ range k, ((l : ℝ) - j) * 1 / (((l : ℝ) - j) * 1 + k * M) + 2 * k ^ 2 * (l / M / M) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := light_le (l := l) (H := m + 1) hM (r := 0) (h := 0) (by omega) (by omega)
  have i1 := lump_le_light (H := m + 1) hM hlM (m + 1) m 1 (by omega) (by omega) (by omega)
  have i2 := lump_le_mixed (l := l) (H := m + 1) hM m 0 1 le_rfl (by omega) (by omega)
  have e : ∏ j ∈ range m, ((l : ℝ) - (j + 1 : ℕ)) * 1 / (((l : ℝ) - (j + 1 : ℕ)) * 1 + (m + 1 : ℕ) * M) =
      ∏ j ∈ range m, ((l : ℝ) - ((1 : ℕ) + j)) * 1 / (((l : ℝ) - ((1 : ℕ) + j)) * 1 + (m + 1 : ℕ) * M) := by
    refine prod_congr rfl fun j _ => ?_
    push_cast; rw [add_comm (j : ℝ) 1]
  rw [twoGroupProb, add_div, mul_div_right_comm, mul_div_right_comm _ (twoGroupProb l (m + 1) 1 M m 0 (0 + 1)), h3, prod_range_succ', e]
  rw [Nat.cast_zero, sub_zero, sub_zero] at h1 h2 h4 ⊢
  rw [Nat.cast_zero, zero_add] at i2
  rw [zero_add]
  set q := (l : ℝ) * 1 / ((l : ℝ) * 1 + ((m + 1 : ℕ) : ℝ) * M)
  set P := ∏ j ∈ range m, ((l : ℝ) - ((1 : ℕ) + j)) * 1 / (((l : ℝ) - ((1 : ℕ) + j)) * 1 + (m + 1 : ℕ) * M)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : 0 ≤ (l : ℝ) / M := div_nonneg (Nat.cast_nonneg l) hM.le
  have hpM : 0 ≤ (l : ℝ) / M / M := div_nonneg hp hM.le
  have j1 := mul_le_mul_of_nonneg_left i1 h1
  have j2 := mul_le_mul_of_nonneg_left i2 (sub_nonneg.2 h4)
  have j3 : q * (m * (((m + 1 : ℕ) : ℝ) / M)) ≤ (l / M) * (m * (((m + 1 : ℕ) : ℝ) / M)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have j4 : (1 - q) * (m * ((l : ℝ) / M) / M) ≤ m * ((l : ℝ) / M) / M := mul_le_of_le_one_left (by positivity) (by linarith)
  have j5 : (l / M) * (m * (((m + 1 : ℕ) : ℝ) / M)) + m * ((l : ℝ) / M) / M = (m * (m + 1) + m) * (l / M / M) := by
    push_cast; ring
  have j6 : ((m : ℝ) * (m + 1) + m) * (l / M / M) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (l / M / M) := by
    refine mul_le_mul_of_nonneg_right ?_ hpM
    push_cast; nlinarith
  linarith

end LumpUpper

/-- The limit of one scaled factor. -/
private theorem tendsto_factor (k j : ℕ) (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) * (((N : ℝ) ^ k - j) / (((N : ℝ) ^ k - j) + k * (ρ * (N : ℝ) ^ (k + 1)))))
      Filter.atTop (nhds (1 / (k * ρ))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun N : ℕ => 1 - (j : ℝ) * ((N : ℝ)⁻¹) ^ k) Filter.atTop (nhds (1 - j * 0 ^ k)) :=
    ((h1.pow k).const_mul _).const_sub _
  rw [zero_pow (by omega), mul_zero, sub_zero] at h2
  have h3 := h2.div ((h2.mul h1).add_const (k * ρ)) (by positivity)
  rw [mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : (N : ℝ) ^ k - j = (N : ℝ) ^ k * (1 - (j : ℝ) * ((N : ℝ)⁻¹) ^ k) := by
    rw [inv_pow]; field_simp
  have e2 : (N : ℝ) ^ k * (1 - (j : ℝ) * ((N : ℝ)⁻¹) ^ k) + k * (ρ * (N : ℝ) ^ (k + 1)) =
      (N : ℝ) ^ k * N * ((1 - (j : ℝ) * ((N : ℝ)⁻¹) ^ k) * (N : ℝ)⁻¹ + k * ρ) := by
    rw [pow_succ]; field_simp
  rw [Pi.div_apply, e1, e2, ← mul_div_assoc, ← mul_assoc, mul_comm (N : ℝ) ((N : ℝ) ^ k),
    mul_div_mul_left _ _ (by positivity)]

/-- **Sharpness.** If `exp ε` bounds the ratio for all vocabularies and all box widths, then `2 k b ≤ ε`. -/
theorem two_mul_le_of_releaseS {k : ℕ} (hk1 : 1 ≤ k) {b ε : ℝ} (hb : 0 ≤ b)
    (hε : ∀ (V : ℕ) (a : ℝ), k ≤ V → b ≤ a → ∀ s s' : Fin V → ℝ, BoxAdj a b s s' →
      ∀ i, releaseS s k i ≤ Real.exp ε * releaseS s' k i) : 2 * k * b ≤ ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set E := Real.exp b with hE
  have hE0 : 0 < E := Real.exp_pos b
  -- the two-group inputs with `N ^ k` light items, `k` heavy items and the weight ratio `N ^ (k + 1)`
  have key : ∀ᶠ N : ℕ in Filter.atTop,
      ∏ j ∈ range k, ((N : ℝ) * (((N : ℝ) ^ k - j) / (((N : ℝ) ^ k - j) + k * ((E ^ 2)⁻¹ * (N : ℝ) ^ (k + 1))))) ≤
        Real.exp ε * (∏ j ∈ range k, ((N : ℝ) * (((N : ℝ) ^ k - j) / (((N : ℝ) ^ k - j) + k * (1 * (N : ℝ) ^ (k + 1))))) +
          2 * k ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹)) := by
    filter_upwards [Filter.eventually_ge_atTop (max k 1), tendsto_natCast_atTop_atTop.eventually_ge_atTop E] with N hN hNE
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hkN : k ≤ N := (le_max_left _ _).trans hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hkl : k ≤ N ^ k := hkN.trans (Nat.le_self_pow (by omega) N)
    set M : ℝ := (N : ℝ) ^ (k + 1) with hM
    have hM0 : 0 < M := by positivity
    have hlM : ((N ^ k : ℕ) : ℝ) ≤ M := by
      push_cast; exact pow_le_pow_right₀ hN1' (by omega)
    have hEM : E ≤ M := hNE.trans (le_self_pow₀ hN1' (by omega))
    have hba : b ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 hEM
    let L := lightSet (N ^ k) k
    have h := sum_le_sum fun i (_ : i ∈ L) =>
      hε (N ^ k + k) (Real.log M) (by omega) hba _ _ (boxAdj_two L hb hba) i
    rw [← mul_sum, sum_releaseS_two, sum_releaseS_two, card_lightSet, card_lightSet_compl, Real.exp_sub, Real.exp_log hM0,
      Real.exp_zero, ← hE] at h
    have h1 := le_lump (l := N ^ k) (H := k) hE0 (div_pos hM0 hE0) k 0 (by omega) (by omega) le_rfl
    have h2 := lump_le (l := N ^ k) hM0 hlM hk1 hkl
    have h3 := (h1.trans h).trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le)
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hN0.le k)
    have e1 : (N : ℝ) ^ k * ∏ j ∈ range k, (((N ^ k : ℕ) : ℝ) - ((0 : ℕ) + j)) * E /
        ((((N ^ k : ℕ) : ℝ) - ((0 : ℕ) + j)) * E + k * (M / E)) =
        ∏ j ∈ range k, ((N : ℝ) * (((N : ℝ) ^ k - j) / (((N : ℝ) ^ k - j) + k * ((E ^ 2)⁻¹ * M)))) := by
      rw [prod_mul_distrib, prod_const, card_range]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      push_cast
      rw [zero_add, ← mul_div_mul_right ((N : ℝ) ^ k - j) _ hE0.ne']
      congr 1
      field_simp
    have e2 : (N : ℝ) ^ k * ∏ j ∈ range k, (((N ^ k : ℕ) : ℝ) - j) * 1 / ((((N ^ k : ℕ) : ℝ) - j) * 1 + k * M) =
        ∏ j ∈ range k, ((N : ℝ) * (((N : ℝ) ^ k - j) / (((N : ℝ) ^ k - j) + k * (1 * M)))) := by
      rw [prod_mul_distrib, prod_const, card_range]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      push_cast
      rw [mul_one, one_mul]
    have e3 : (N : ℝ) ^ k * (2 * k ^ 2 * (((N ^ k : ℕ) : ℝ) / M / M)) = 2 * k ^ 2 * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by
      rw [hM, pow_succ]; push_cast; field_simp; ring
    rw [e1] at h4
    refine h4.trans_eq ?_
    rw [← e2, ← e3]
    ring
  have t1 := tendsto_finsetProd (range k) fun j _ => tendsto_factor k j hk1 (inv_pos.2 (pow_pos hE0 2))
  have t2 := tendsto_finsetProd (range k) fun j _ => tendsto_factor k j hk1 one_pos
  have t0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_nhds_zero_nat
  have t3 := (t2.add ((t0.mul t0).const_mul (2 * (k : ℝ) ^ 2))).const_mul (Real.exp ε)
  have h := le_of_tendsto_of_tendsto t1 t3 key
  simp only [prod_const, card_range, mul_zero, add_zero, mul_one] at h
  have e : (1 / ((k : ℝ) * (E ^ 2)⁻¹)) ^ k = Real.exp (2 * k * b) * (1 / (k : ℝ)) ^ k := by
    rw [show 2 * (k : ℝ) * b = (k : ℝ) * (((2 : ℕ) : ℝ) * b) by push_cast; ring, Real.exp_nat_mul, Real.exp_nat_mul, ← hE,
      ← mul_pow]
    congr 1; field_simp
  rw [e] at h
  exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h (by positivity))

/-- **Rule S, the exact universal constant.** For fixed `k ≥ 1` and `b ≥ 0`, a number `ε` is a correct pure differential privacy
parameter for all vocabulary sizes `V ≥ k` and all box widths `a ≥ b` if and only if `2 k b ≤ ε`. -/
theorem releaseS_universal_iff {k : ℕ} (hk1 : 1 ≤ k) {b ε : ℝ} (hb : 0 ≤ b) :
    (∀ (V : ℕ) (a : ℝ), k ≤ V → b ≤ a → ∀ s s' : Fin V → ℝ, BoxAdj a b s s' →
      ∀ i, releaseS s k i ≤ Real.exp ε * releaseS s' k i) ↔ 2 * k * b ≤ ε := by
  refine ⟨two_mul_le_of_releaseS hk1 hb, fun h V a _ _ s s' hs i => (releaseS_le hs.2.2 k i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (releaseS_nonneg _ _ _)

/-- The logarithmic probability ratios of rule S over all vocabulary sizes `V ≥ k`, all box widths `a ≥ b`, all neighbouring score
vectors and all released items. -/
def releaseSRatios (k : ℕ) (b : ℝ) : Set ℝ :=
  {r | ∃ (V : ℕ) (a : ℝ) (s s' : Fin V → ℝ) (i : Fin V), k ≤ V ∧ b ≤ a ∧ BoxAdj a b s s' ∧
    r = Real.log (releaseS s k i / releaseS s' k i)}

/-- The value `2 k b` is the least upper bound of the logarithmic ratios. -/
theorem releaseS_isLUB {k : ℕ} (hk1 : 1 ≤ k) {b : ℝ} (hb : 0 ≤ b) : IsLUB (releaseSRatios k b) (2 * k * b) := by
  constructor
  · rintro r ⟨V, a, s, s', i, hV, _, hs, rfl⟩
    have hp := releaseS_pos s hk1 (by simpa using hV) i
    have hp' := releaseS_pos s' hk1 (by simpa using hV) i
    rw [Real.log_le_iff_le_exp (div_pos hp hp'), div_le_iff₀ hp']
    exact releaseS_le hs.2.2 k i
  · intro ε hε
    refine two_mul_le_of_releaseS hk1 hb fun V a hV hba s s' hs i => ?_
    have hp := releaseS_pos s hk1 (by simpa using hV) i
    have hp' := releaseS_pos s' hk1 (by simpa using hV) i
    have h := hε ⟨V, a, s, s', i, hV, hba, hs, rfl⟩
    rwa [Real.log_le_iff_le_exp (div_pos hp hp'), div_le_iff₀ hp'] at h

/-- The least upper bound `2 k b` is not a maximum: no input attains it for `b > 0`. -/
theorem releaseS_not_attained {k : ℕ} (hk1 : 1 ≤ k) {b : ℝ} (hb : 0 < b) : 2 * k * b ∉ releaseSRatios k b := by
  rintro ⟨V, a, s, s', i, hV, _, hs, h⟩
  have hp := releaseS_pos s hk1 (by simpa using hV) i
  have hp' := releaseS_pos s' hk1 (by simpa using hV) i
  have h1 := releaseS_lt hb hs.2.2 hk1 (by simpa using hV) i
  rw [← div_lt_iff₀ hp', ← Real.log_lt_iff_lt_exp (div_pos hp hp'), ← h] at h1
  exact lt_irrefl _ h1

/-! ### Rule U: the probability that one item is not chosen -/

/-- The probability that `k` draws without replacement miss a marked item of the weight `r`, when the other available items are
the set `N` with the weights `w`. -/
private noncomputable def missP (w : ι → ℝ) (r : ℝ) : ℕ → Finset ι → ℝ
  | 0, _ => 1
  | k + 1, N => (∑ j ∈ N, w j * missP w r k (N.erase j)) / (r + ∑ j ∈ N, w j)

private theorem drawE_miss_zero (w : ι → ℝ) (k : ℕ) {A : Finset ι} {i : ι} (hi : i ∈ A) :
    drawE w k A (fun N => if i ∈ N then 0 else 1) = 0 := by
  simp [drawE, hi]

private theorem drawE_miss (w : ι → ℝ) (i : ι) (k : ℕ) : ∀ A : Finset ι, i ∉ A →
    drawE w k A (fun N => if i ∈ N then 0 else 1) = missP w (w i) k (Aᶜ.erase i) := by
  induction k with
  | zero => intro A hi; rw [drawE_zero, missP, ite_eq_right hi]
  | succ k ih =>
    intro A hi
    have hiA : i ∈ Aᶜ := mem_compl.2 hi
    rw [drawE_succ, missP, ← add_sum_erase _ _ hiA, drawE_miss_zero w k (mem_insert_self i A), mul_zero, zero_add, sum_div,
      ← add_sum_erase _ w hiA]
    refine sum_congr rfl fun j hj => ?_
    have hji := ne_of_mem_erase hj
    rw [ih (insert j A) (by simp [hi, hji.symm]), compl_insert, erase_right_comm]
    ring

private theorem releaseU_eq (s : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) (i : ι) :
    releaseU s k i = (1 - missP (fun j => Real.exp (s j)) (Real.exp (s i)) k (univ.erase i)) / k := by
  have h := drawE_miss (fun j => Real.exp (s j)) i k ∅ (notMem_empty i)
  rw [compl_empty] at h
  have e : releaseU s k i = ((∑ J : Fin k → ι, gumbelTopK s J) -
      drawE (fun j => Real.exp (s j)) k ∅ fun N => if i ∈ N then 0 else 1) / k := by
    rw [drawE, ← sum_sub_distrib, sum_div, releaseU]
    refine sum_congr rfl fun J _ => ?_
    rw [empty_union, gumbelTopK]
    split_ifs <;> ring
  rw [e, sum_gumbelTopK s hk, h]

section Miss

variable {w w' : ι → ℝ} {r : ℝ}

omit [Fintype ι] in
private theorem missP_nonneg (hw : ∀ j, 0 < w j) (hr : 0 < r) (k : ℕ) : ∀ N, 0 ≤ missP w r k N := by
  induction k with
  | zero => intro N; rw [missP]; exact zero_le_one
  | succ k ih =>
    intro N
    rw [missP]
    exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw j).le (ih _)) (add_nonneg hr.le (sum_nonneg fun j _ => (hw j).le))

omit [Fintype ι] in
private theorem missP_le_one (hw : ∀ j, 0 < w j) (hr : 0 < r) (k : ℕ) : ∀ N, missP w r k N ≤ 1 := by
  induction k with
  | zero => intro N; rw [missP]
  | succ k ih =>
    intro N
    have hS : 0 ≤ ∑ j ∈ N, w j := sum_nonneg fun j _ => (hw j).le
    rw [missP, div_le_one (by linarith)]
    have h : ∑ j ∈ N, w j * missP w r k (N.erase j) ≤ ∑ j ∈ N, w j :=
      sum_le_sum fun j _ => mul_le_of_le_one_right (hw j).le (ih _)
    linarith

omit [Fintype ι] in
private theorem missP_eq_zero (k : ℕ) : ∀ N : Finset ι, N.card < k → missP w r k N = 0 := by
  induction k with
  | zero => intro N h; omega
  | succ k ih =>
    intro N h
    rw [missP, sum_eq_zero, zero_div]
    intro j hj
    have := card_pos.2 ⟨j, hj⟩
    rw [ih _ (by rw [card_erase_of_mem hj]; omega), mul_zero]

omit [Fintype ι] in
/-- To miss the marked item in `k + 1` draws is less probable than to miss it in `k` draws after the removal of one competitor. -/
private theorem missP_succ_le (hw : ∀ j, 0 < w j) (hr : 0 < r) (k : ℕ) :
    ∀ (N : Finset ι) (a : ι), a ∈ N → missP w r (k + 1) N ≤ missP w r k (N.erase a) := by
  induction k with
  | zero => intro N a _; rw [show missP w r 0 (N.erase a) = 1 from rfl]; exact missP_le_one hw hr _ _
  | succ k ih =>
    intro N a ha
    have hS : ∀ N' : Finset ι, 0 < r + ∑ j ∈ N', w j := fun N' =>
      add_pos_of_pos_of_nonneg hr (sum_nonneg fun j _ => (hw j).le)
    have hX : missP w r (k + 1) (N.erase a) * (r + ∑ j ∈ N.erase a, w j) =
        ∑ j ∈ N.erase a, w j * missP w r k ((N.erase a).erase j) := by
      rw [missP, div_mul_cancel₀ _ (hS _).ne']
    rw [missP, div_le_iff₀ (hS N), ← add_sum_erase _ _ ha, ← add_sum_erase _ w ha]
    have h1 : ∑ j ∈ N.erase a, w j * missP w r (k + 1) (N.erase j) ≤
        ∑ j ∈ N.erase a, w j * missP w r k ((N.erase a).erase j) := by
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j).le
      rw [erase_right_comm]
      exact ih _ a (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, ha⟩)
    linarith

omit [Fintype ι] in
/-- Larger weights of the competitors make it more probable to miss the marked item. -/
private theorem missP_mono (hw : ∀ j, 0 < w j) (hww : ∀ j, w j ≤ w' j) (hr : 0 < r) (k : ℕ) :
    ∀ N, missP w r k N ≤ missP w' r k N := by
  have hw' : ∀ j, 0 < w' j := fun j => (hw j).trans_le (hww j)
  induction k with
  | zero => intro N; rw [missP, missP]
  | succ k ih =>
    intro N
    have hS : 0 < r + ∑ j ∈ N, w j := add_pos_of_pos_of_nonneg hr (sum_nonneg fun j _ => (hw j).le)
    have hS' : 0 < r + ∑ j ∈ N, w' j := add_pos_of_pos_of_nonneg hr (sum_nonneg fun j _ => (hw' j).le)
    have hX : missP w' r (k + 1) N * (r + ∑ j ∈ N, w' j) = ∑ j ∈ N, w' j * missP w' r k (N.erase j) := by
      rw [missP, div_mul_cancel₀ _ hS'.ne']
    rw [show missP w r (k + 1) N = (∑ j ∈ N, w j * missP w r k (N.erase j)) / (r + ∑ j ∈ N, w j) from rfl, div_le_iff₀ hS]
    have h1 : ∑ j ∈ N, w j * missP w r k (N.erase j) ≤ ∑ j ∈ N, w j * missP w' r k (N.erase j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (hw j).le
    have h2 : ∑ j ∈ N, (w' j - w j) * missP w' r (k + 1) N ≤ ∑ j ∈ N, (w' j - w j) * missP w' r k (N.erase j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (missP_succ_le hw' hr k N j hj) (sub_nonneg.2 (hww j))
    rw [← sum_mul, sum_sub_distrib] at h2
    simp only [sub_mul] at h2
    rw [sum_sub_distrib] at h2
    linarith

omit [Fintype ι] in
/-- A common factor of all weights has no effect. -/
private theorem missP_smul {c : ℝ} (hc : 0 < c) (k : ℕ) : ∀ N, missP (fun j => c * w j) (c * r) k N = missP w r k N := by
  induction k with
  | zero => intro N; rw [missP, missP]
  | succ k ih =>
    intro N
    rw [missP, missP]
    simp only [ih, mul_assoc]
    rw [← mul_sum, ← mul_sum, ← mul_add, mul_div_mul_left _ _ hc.ne']

end Miss

/-! ### Rule U: the comparison of two weights of the marked item -/

/-- The product `∏_{j<k} (1 + x / (n - j))`. -/
private noncomputable def oddsProd (k n : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range k, (1 + x / ((n : ℝ) - j))

private theorem oddsProd_succ' (k n : ℕ) (x : ℝ) : oddsProd (k + 1) (n + 1) x = (1 + x / (n + 1 : ℕ)) * oddsProd k n x := by
  rw [oddsProd, prod_range_succ', mul_comm, oddsProd]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    push_cast; congr 2; ring

/-- The relation between the products `a = ∏ (1 + R u)` and `b = ∏ (1 + u)` that the comparison needs. -/
private def Good (R a b : ℝ) : Prop := 1 ≤ b ∧ b ≤ a ∧ R * (b - 1) ≤ a - 1

private theorem Good.mul {R a b u : ℝ} (hR : 1 ≤ R) (h : Good R a b) (hu : 0 ≤ u) : Good R (a * (1 + R * u)) (b * (1 + u)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hRu : u ≤ R * u := le_mul_of_one_le_left hu hR
  refine ⟨one_le_mul_of_one_le_of_one_le h1 (by linarith), mul_le_mul h2 (by linarith) (by linarith) (by linarith), ?_⟩
  have h4 : b * (R * u) ≤ a * (R * u) := mul_le_mul_of_nonneg_right h2 (by linarith)
  linarith

/-- One factor moves from the numbers `v` to `u`. -/
private theorem cross_le {R a b u v : ℝ} (hR : 1 ≤ R) (h : Good R a b) (hv : 0 ≤ v) (huv : v ≤ u) :
    (1 - 1 / (a * (1 + R * u))) * (1 - 1 / (b * (1 + v))) ≤ (1 - 1 / (a * (1 + R * v))) * (1 - 1 / (b * (1 + u))) ∧
      (b < a → v < u → (1 - 1 / (a * (1 + R * u))) * (1 - 1 / (b * (1 + v))) <
        (1 - 1 / (a * (1 + R * v))) * (1 - 1 / (b * (1 + u)))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : 0 ≤ u := hv.trans huv
  have hR0 : 0 < R := by linarith
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hp : 0 < 1 + R * u := by positivity
  have hp' : 0 < 1 + R * v := by positivity
  have hq : 0 < 1 + u := by positivity
  have hq' : 0 < 1 + v := by positivity
  have e : (1 - 1 / (a * (1 + R * v))) * (1 - 1 / (b * (1 + u))) - (1 - 1 / (a * (1 + R * u))) * (1 - 1 / (b * (1 + v))) =
      (u - v) * (a * (1 + R * u) * (1 + R * v) - R * b * (1 + u) * (1 + v) + (R - 1)) /
        (a * b * (1 + R * u) * (1 + R * v) * (1 + u) * (1 + v)) := by
    field_simp; ring
  have hD : 0 < a * b * (1 + R * u) * (1 + R * v) * (1 + u) * (1 + v) := by positivity
  have k1 : 0 ≤ (a - b) * (R * (u + v)) := mul_nonneg (by linarith) (by positivity)
  have k2 : R * b * (u * v) ≤ a * R * R * (u * v) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc R * b ≤ R * a := mul_le_mul_of_nonneg_left h2 hR0.le
      _ ≤ R * a * R := le_mul_of_one_le_right (by positivity) hR
      _ = _ := by ring
  have k3 : (a - b) * (R * (u + v)) ≤ a * (1 + R * u) * (1 + R * v) - R * b * (1 + u) * (1 + v) + (R - 1) := by
    linarith
  constructor
  · rw [← sub_nonneg, e]
    exact div_nonneg (mul_nonneg (by linarith) (k1.trans k3)) hD.le
  · intro hab hlt
    rw [← sub_pos, e]
    have : 0 < (a - b) * (R * (u + v)) := mul_pos (by linarith) (mul_pos hR0 (by linarith))
    exact div_pos (mul_pos (by linarith) (this.trans_le k3)) hD

private theorem good_oddsProd {R x : ℝ} (hR : 1 ≤ R) (hx : 0 < x) {k n : ℕ} (hk : k ≤ n) :
    Good R (oddsProd k n (R * x)) (oddsProd k n x) := by
  induction k with
  | zero => simp [oddsProd, Good]
  | succ k ih =>
    have h0 : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hk)
    have h := (ih (by omega)).mul hR (div_pos hx h0).le
    rw [← mul_div_assoc] at h
    rwa [oddsProd, prod_range_succ, oddsProd, prod_range_succ]

omit [Fintype ι] in
/-- **The comparison.** All competitor weights are at most `1 / x`. The ratio of the two inclusion probabilities of the marked
item, for its weights `R` and `1`, is at most the ratio for equal competitor weights `1 / x`. -/
private theorem compare_missP {w : ι → ℝ} (hw : ∀ j, 0 < w j) {R x : ℝ} (hR : 1 ≤ R) (hx : 0 < x) (k : ℕ) :
    ∀ (N : Finset ι) (a b : ℝ), k ≤ N.card → (∀ j ∈ N, w j * x ≤ 1) → Good R a b →
      (1 - missP w R k N / a) * (1 - 1 / (b * oddsProd k N.card x)) ≤
        (1 - 1 / (a * oddsProd k N.card (R * x))) * (1 - missP w 1 k N / b) := by
  induction k with
  | zero => intro N a b _ _ _; simp [missP, oddsProd]
  | succ k ih =>
    intro N a b hk hN hg
    obtain ⟨n, hn⟩ : ∃ n, N.card = n + 1 := ⟨N.card - 1, by omega⟩
    have hne : N.Nonempty := card_pos.1 (by omega)
    set S := ∑ j ∈ N, w j with hSdef
    have hS : 0 < S := sum_pos (fun j _ => hw j) hne
    have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb0 : 0 < b := by linarith [hg.1]
    have ha0 : 0 < a := by linarith [hg.1, hg.2.1]
    -- the first normalizer
    have hSx : x / ((n + 1 : ℕ) : ℝ) ≤ 1 / S := by
      rw [div_le_div_iff₀ hn0 hS, one_mul, mul_comm x, hSdef, sum_mul, ← hn, ← nsmul_one, ← sum_const]
      exact sum_le_sum hN
    have hu : 0 < 1 / S := by positivity
    have hv : 0 < x / ((n + 1 : ℕ) : ℝ) := by positivity
    set P := oddsProd k n (R * x) with hP
    set Q := oddsProd k n x with hQ
    have hPQ : Good R P Q := good_oddsProd hR hx (by omega)
    have hQ1 := hPQ.1
    have hP1 : 1 ≤ P := hPQ.1.trans hPQ.2.1
    have hg1 := hg.mul hR hu.le
    -- the first draw as an average
    have avg : ∀ ρ c : ℝ, 0 < ρ → 0 < c → 1 - missP w ρ (k + 1) N / c =
        ∑ j ∈ N, w j / S * (1 - missP w ρ k (N.erase j) / (c * (1 + ρ * (1 / S)))) := by
      intro ρ c hρ hc
      simp only [mul_sub, mul_one]
      rw [sum_sub_distrib, ← sum_div, ← hSdef, div_self hS.ne', missP, ← hSdef, sum_div, sum_div]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      field_simp
      ring
    have step : (1 - missP w R (k + 1) N / a) * (1 - 1 / (b * (1 + 1 / S) * Q)) ≤
        (1 - 1 / (a * (1 + R * (1 / S)) * P)) * (1 - missP w 1 (k + 1) N / b) := by
      rw [avg R a (by linarith) ha0, avg 1 b one_pos hb0, one_mul, sum_mul, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hc : (N.erase j).card = n := by rw [card_erase_of_mem hj]; omega
      have h := ih (N.erase j) _ _ (by omega) (fun i hi => hN i (mem_of_mem_erase hi)) hg1
      rw [hc] at h
      have h' := mul_le_mul_of_nonneg_left h (div_pos (hw j) hS).le
      calc _ = w j / S * ((1 - missP w R k (N.erase j) / (a * (1 + R * (1 / S)))) * (1 - 1 / (b * (1 + 1 / S) * Q))) := by ring
        _ ≤ _ := h'
        _ = _ := by ring
    -- the change of the first factor
    have hgQ : Good R (a * P) (b * Q) := by
      obtain ⟨g1, g2, g3⟩ := hg
      obtain ⟨p1, p2, p3⟩ := hPQ
      refine ⟨one_le_mul_of_one_le_of_one_le g1 p1, mul_le_mul g2 p2 (by linarith) ha0.le, ?_⟩
      have t1 : R * (b - 1) * Q ≤ (a - 1) * P := mul_le_mul g3 p2 (by linarith) (by linarith)
      linarith
    have hcr := (cross_le hR hgQ hv.le hSx).1
    have eP : oddsProd (k + 1) (n + 1) (R * x) = (1 + R * (x / ((n + 1 : ℕ) : ℝ))) * P := by
      rw [oddsProd_succ', mul_div_assoc]
    rw [hn, eP, oddsProd_succ', ← hQ]
    have r1 : a * P * (1 + R * (1 / S)) = a * (1 + R * (1 / S)) * P := by ring
    have r2 : b * Q * (1 + x / ((n + 1 : ℕ) : ℝ)) = b * ((1 + x / ((n + 1 : ℕ) : ℝ)) * Q) := by ring
    have r3 : a * P * (1 + R * (x / ((n + 1 : ℕ) : ℝ))) = a * ((1 + R * (x / ((n + 1 : ℕ) : ℝ))) * P) := by ring
    have r4 : b * Q * (1 + 1 / S) = b * (1 + 1 / S) * Q := by ring
    rw [r1, r2, r3, r4] at hcr
    have hM : 0 ≤ 1 - missP w 1 (k + 1) N / b :=
      sub_nonneg.2 ((div_le_one hb0).2 ((missP_le_one hw one_pos _ _).trans hg.1))
    have hY : 0 ≤ 1 - 1 / (b * ((1 + x / ((n + 1 : ℕ) : ℝ)) * Q)) := by
      refine sub_nonneg.2 ((div_le_one (by positivity)).2 ?_)
      exact one_le_mul_of_one_le_of_one_le hg.1 (one_le_mul_of_one_le_of_one_le (by linarith) hQ1)
    have hY1 : 0 < 1 - 1 / (b * (1 + 1 / S) * Q) := by
      refine sub_pos.2 ((div_lt_one (by positivity)).2 ?_)
      have t1 : 1 < b * (1 + 1 / S) := one_lt_mul_of_le_of_lt hg.1 (by linarith)
      exact one_lt_mul_of_lt_of_le t1 hQ1
    refine le_of_mul_le_mul_right ?_ hY1
    have s1 := mul_le_mul_of_nonneg_right step hY
    have s2 := mul_le_mul_of_nonneg_right hcr hM
    linarith

/-! ### Rule U: the exact parameter -/

/-- The probability that rule U releases a marked item of the weight `x`, when the other `V - 1` items have the weight `1`:
`f_U(x) = (1 - ∏_{j=1}^k (V - j) / (V - j + x)) / k`. -/
noncomputable def gumbelUniformProb (V k : ℕ) (x : ℝ) : ℝ :=
  (1 - ∏ j ∈ range k, ((V : ℝ) - (j + 1)) / ((V : ℝ) - (j + 1) + x)) / k

/-- The exact pure differential privacy parameter of rule U in the box: `log (f_U(e^(2 b - a)) / f_U(e^(-a)))`. -/
noncomputable def gumbelUniformEps (V k : ℕ) (a b : ℝ) : ℝ :=
  Real.log (gumbelUniformProb V k (Real.exp (2 * b - a)) / gumbelUniformProb V k (Real.exp (-a)))

private theorem gumbelUniformProb_eq {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    gumbelUniformProb (n + 1) k x = (1 - 1 / oddsProd k n x) / k := by
  rw [gumbelUniformProb, oddsProd, one_div, ← prod_inv_distrib]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  have h : (0 : ℝ) < (n : ℝ) - j := sub_pos.2 (by exact_mod_cast (mem_range.1 hj).trans_le hk)
  push_cast
  rw [show (n : ℝ) + 1 - (j + 1) = n - j by ring, one_add_div h.ne', inv_div]

theorem gumbelUniformProb_self {V : ℕ} (hV : 1 ≤ V) (x : ℝ) : gumbelUniformProb V V x = 1 / V := by
  rw [gumbelUniformProb, prod_eq_zero (i := V - 1) (mem_range.2 (by omega)), sub_zero]
  rw [Nat.cast_sub hV]; simp

private theorem one_lt_oddsProd {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {x : ℝ} (hx : 0 < x) : 1 < oddsProd k n x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := (good_oddsProd (R := 1) le_rfl hx (show m ≤ n by omega)).1
  have h0 : (0 : ℝ) < (n : ℝ) - m := sub_pos.2 (by exact_mod_cast hk)
  rw [oddsProd, prod_range_succ]
  exact one_lt_mul_of_le_of_lt h1 (by linarith [div_pos hx h0])

theorem gumbelUniformProb_pos {V k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ V) {x : ℝ} (hx : 0 < x) : 0 < gumbelUniformProb V k x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  rcases hk.eq_or_lt with rfl | hlt
  · rw [gumbelUniformProb_self hk1]; positivity
  · obtain ⟨n, rfl⟩ : ∃ n, V = n + 1 := ⟨V - 1, by omega⟩
    have h := one_lt_oddsProd hk1 (show k ≤ n by omega) hx
    rw [gumbelUniformProb_eq (by omega) x]
    exact div_pos (sub_pos.2 ((div_lt_one (by linarith)).2 h)) hk0

/-- **Rule U, the upper bound.** -/
theorem releaseU_le_of_boxAdj {a b : ℝ} {s s' : ι → ℝ} (h : BoxAdj a b s s') {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (i : ι) : releaseU s k i ≤ Real.exp (gumbelUniformEps (Fintype.card ι) k a b) * releaseU s' k i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hb : 0 ≤ b := (abs_nonneg _).trans (h.2.2 i)
  have hp := gumbelUniformProb_pos hk1 hk (Real.exp_pos (2 * b - a))
  have hp' := gumbelUniformProb_pos hk1 hk (Real.exp_pos (-a))
  rw [gumbelUniformEps, Real.exp_log (div_pos hp hp'), div_mul_eq_mul_div, le_div_iff₀ hp', releaseU_eq s hk, releaseU_eq s' hk]
  have hc : (univ.erase i).card + 1 = Fintype.card ι := by rw [card_erase_add_one (mem_univ i), card_univ]
  rcases hk.eq_or_lt with hkV | hlt
  · rw [missP_eq_zero k _ (by omega), missP_eq_zero k _ (by omega), ← hkV, gumbelUniformProb_self hk1, gumbelUniformProb_self hk1]
    exact (mul_comm _ _).le
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
    have hcn : (univ.erase i).card = n := by omega
    set R := Real.exp (2 * b) with hR
    have hR1 : 1 ≤ R := Real.one_le_exp (by linarith)
    -- the normalized competitor weights
    let q : ι → ℝ := fun j => Real.exp (s' j - s' i)
    let p : ι → ℝ := fun j => R * Real.exp (s j - s i)
    have eQ : missP (fun j => Real.exp (s' j)) (Real.exp (s' i)) k (univ.erase i) = missP q 1 k (univ.erase i) := by
      rw [← missP_smul (Real.exp_pos (-s' i))]
      congr 1
      · ext j; rw [← Real.exp_add]; congr 1; ring
      · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have eP : missP (fun j => Real.exp (s j)) (Real.exp (s i)) k (univ.erase i) = missP p R k (univ.erase i) := by
      rw [← missP_smul (c := R * Real.exp (-s i)) (by positivity)]
      congr 1
      · ext j; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hqp : ∀ j, q j ≤ p j := fun j => by
      change Real.exp _ ≤ R * Real.exp _
      rw [hR, ← Real.exp_add, Real.exp_le_exp]
      linarith [(abs_le.1 (h.2.2 j)).1, (abs_le.1 (h.2.2 i)).2]
    have hmono := missP_mono (fun j => Real.exp_pos _) hqp (show 0 < R by linarith) k (univ.erase i)
    have hcmp := compare_missP (w := q) (fun j => Real.exp_pos _) hR1 (Real.exp_pos (-a)) k (univ.erase i) 1 1 (by omega)
      (fun j _ => by
        change Real.exp _ * _ ≤ 1
        rw [← Real.exp_add, Real.exp_le_one_iff]
        linarith [(h.2.1 j).2, (h.2.1 i).1]) ⟨le_rfl, le_rfl, by simp⟩
    have hRx : R * Real.exp (-a) = Real.exp (2 * b - a) := by rw [hR, ← Real.exp_add]; congr 1
    rw [hcn, hRx, div_one, div_one, one_mul, one_mul] at hcmp
    rw [eP, eQ, hn, gumbelUniformProb_eq (by omega) (Real.exp _), gumbelUniformProb_eq (by omega) (Real.exp _),
      div_mul_div_comm, div_mul_div_comm]
    refine div_le_div_of_nonneg_right (le_trans ?_ hcmp) (by positivity)
    refine mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ?_)
    have := one_lt_oddsProd hk1 (show k ≤ n by omega) (Real.exp_pos (-a))
    exact (div_le_one (by linarith)).2 this.le

omit [Fintype ι] in
/-- Equal competitor weights. -/
private theorem missP_const {w : ι → ℝ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (k : ℕ) : ∀ N : Finset ι, (∀ j ∈ N, w j = c) →
    missP w r k N = ∏ j ∈ range k, ((N.card : ℝ) - j) / ((N.card : ℝ) - j + r / c) := by
  induction k with
  | zero => intro N _; rw [missP, prod_range_zero]
  | succ k ih =>
    intro N hN
    rw [missP, prod_range_succ', sum_congr rfl hN, sum_const, nsmul_eq_mul]
    rcases N.eq_empty_or_nonempty with rfl | hne
    · simp
    have hn : (0 : ℝ) < N.card := by exact_mod_cast card_pos.2 hne
    rw [sum_congr rfl fun j hj => by
      rw [hN j hj, ih (N.erase j) fun i hi => hN i (mem_of_mem_erase hi), card_erase_of_mem hj, Nat.cast_sub (card_pos.2 hne)],
      sum_const, nsmul_eq_mul]
    have e : ∏ j ∈ range k, ((N.card : ℝ) - (1 : ℕ) - j) / ((N.card : ℝ) - (1 : ℕ) - j + r / c) =
        ∏ j ∈ range k, ((N.card : ℝ) - (j + 1 : ℕ)) / ((N.card : ℝ) - (j + 1 : ℕ) + r / c) := by
      refine prod_congr rfl fun j _ => ?_
      push_cast; rw [show (N.card : ℝ) - 1 - j = N.card - (j + 1) by ring]
    rw [e, Nat.cast_zero, sub_zero]
    field_simp
    ring

/-- The two-level input: the marked item has the score `u`, all other items have the score `v`. -/
theorem releaseU_two (i₀ : ι) (u v : ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    releaseU (fun j => if j ∈ ({i₀} : Finset ι) then u else v) k i₀ =
      gumbelUniformProb (Fintype.card ι) k (Real.exp (u - v)) := by
  rw [releaseU_eq _ hk, missP_const (Real.exp_pos v) (Real.exp_pos _) k _ fun j hj => by simp [ne_of_mem_erase hj],
    gumbelUniformProb, card_erase_of_mem (mem_univ i₀), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i₀⟩),
    ite_eq_left (mem_singleton_self i₀), ← Real.exp_sub]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  push_cast; rw [show (Fintype.card ι : ℝ) - 1 - j = Fintype.card ι - (j + 1) by ring]

/-- **Rule U, the bound is attained.** -/
theorem releaseU_attains {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (i₀ : ι) :
    ∃ s s' : ι → ℝ, BoxAdj a b s s' ∧
      releaseU s k i₀ = Real.exp (gumbelUniformEps (Fintype.card ι) k a b) * releaseU s' k i₀ := by
  refine ⟨_, _, boxAdj_two {i₀} hb hba, ?_⟩
  have hp := gumbelUniformProb_pos hk1 hk (Real.exp_pos (2 * b - a))
  have hp' := gumbelUniformProb_pos hk1 hk (Real.exp_pos (-a))
  rw [releaseU_two i₀ _ _ hk, releaseU_two i₀ _ _ hk, gumbelUniformEps, Real.exp_log (div_pos hp hp'),
    show b - (a - b) = 2 * b - a by ring, zero_sub, div_mul_cancel₀ _ hp'.ne']

/-- **Rule U, the exact pure differential privacy parameter** for `1 ≤ k ≤ V` and `0 ≤ b ≤ a`. -/
theorem releaseU_box_iff [Nonempty ι] {a b ε : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (∀ s s' : ι → ℝ, BoxAdj a b s s' → ∀ i, releaseU s k i ≤ Real.exp ε * releaseU s' k i) ↔
      gumbelUniformEps (Fintype.card ι) k a b ≤ ε := by
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 := h _ _ (boxAdj_two {i₀} hb hba) i₀
    have hp := gumbelUniformProb_pos hk1 hk (Real.exp_pos (2 * b - a))
    have hp' := gumbelUniformProb_pos hk1 hk (Real.exp_pos (-a))
    rw [releaseU_two i₀ _ _ hk, releaseU_two i₀ _ _ hk, show b - (a - b) = 2 * b - a by ring, zero_sub] at h1
    rwa [gumbelUniformEps, Real.log_le_iff_le_exp (div_pos hp hp'), div_le_iff₀ hp']
  · intro h s s' hs i
    refine (releaseU_le_of_boxAdj hs hk1 hk i).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) ?_)
    refine sum_nonneg fun J _ => mul_nonneg (gumbelTopK_nonneg _ _) ?_
    split_ifs <;> positivity

/-- For `k = V` all items are chosen, and the uniform release does not depend on the scores. -/
theorem gumbelUniformEps_self {V : ℕ} (hV : 1 ≤ V) (a b : ℝ) : gumbelUniformEps V V a b = 0 := by
  have : (V : ℝ) ≠ 0 := by positivity
  rw [gumbelUniformEps, gumbelUniformProb_self hV, gumbelUniformProb_self hV, div_self (by positivity), Real.log_one]

/-- For `k = 1` rule U is softmax sampling, and the parameter is `boxEps`. -/
theorem gumbelUniformEps_one {V : ℕ} (hV : 1 ≤ V) (a b : ℝ) : gumbelUniformEps V 1 a b = boxEps V a b := by
  have hV' : (0 : ℝ) ≤ (V : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hV)
  have h : ∀ y : ℝ, gumbelUniformProb V 1 (Real.exp (-y)) = 1 / (1 + ((V : ℝ) - 1) * Real.exp y) := by
    intro y
    have hy := Real.exp_pos y
    rw [gumbelUniformProb, prod_range_one, Real.exp_neg, Nat.cast_zero, zero_add, Nat.cast_one, div_one]
    have h1 : 0 < 1 + ((V : ℝ) - 1) * Real.exp y := by positivity
    have h2 : 0 < (V : ℝ) - 1 + (Real.exp y)⁻¹ := by positivity
    field_simp
    ring
  rw [gumbelUniformEps, boxEps, show 2 * b - a = -(a - 2 * b) by ring, h, h, div_div_div_eq, one_mul, mul_one]

/-- One more chosen item makes rule U strictly more private, for `1 ≤ k` and `k + 1 < V`. -/
theorem gumbelUniformEps_succ_lt {V k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 < V) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    gumbelUniformEps V (k + 1) a b < gumbelUniformEps V k a b := by
  obtain ⟨n, rfl⟩ : ∃ n, V = n + 1 := ⟨V - 1, by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set R := Real.exp (2 * b) with hR
  have hR1 : 1 < R := Real.one_lt_exp_iff.2 (by linarith)
  set x := Real.exp (-a)
  have hx : 0 < x := Real.exp_pos _
  have hRx : Real.exp (2 * b - a) = R * x := by rw [hR, ← Real.exp_add]; congr 1
  have hg := good_oddsProd hR1.le hx (show k ≤ n by omega)
  have h1 := one_lt_oddsProd hk1 (show k ≤ n by omega) hx
  have h2 : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast (by omega : k < n))
  have hlt : oddsProd k n x < oddsProd k n (R * x) := by nlinarith [hg.2.2]
  have hc := (cross_le hR1.le hg le_rfl (div_pos hx h2).le).2 hlt (div_pos hx h2)
  have e : ∀ y, oddsProd (k + 1) n y = oddsProd k n y * (1 + y / ((n : ℝ) - k)) := fun y => by
    rw [oddsProd, prod_range_succ, oddsProd]
  rw [mul_zero, add_zero, mul_one, mul_one, ← mul_div_assoc, ← e, ← e] at hc
  have p1 := gumbelUniformProb_pos (V := n + 1) (k := k + 1) (by omega) (by omega) hx
  have p2 := gumbelUniformProb_pos (V := n + 1) (k := k + 1) (by omega) (by omega) (mul_pos (zero_lt_one.trans hR1) hx)
  have p3 := gumbelUniformProb_pos (V := n + 1) hk1 (by omega) hx
  rw [gumbelUniformEps, gumbelUniformEps, hRx]
  refine Real.log_lt_log (div_pos p2 p1) ((div_lt_div_iff₀ p1 p3).2 ?_)
  rw [gumbelUniformProb_eq (by omega) x, gumbelUniformProb_eq (by omega) x,
    gumbelUniformProb_eq (by omega) (R * x),
    gumbelUniformProb_eq (by omega) (R * x), div_mul_div_comm, div_mul_div_comm,
    mul_comm (k : ℝ)]
  exact div_lt_div_of_pos_right hc (by positivity)

/-- **Rule U costs strictly less than softmax sampling** for `1 < k < V` and `b > 0`. -/
theorem gumbelUniformEps_lt_boxEps {V k : ℕ} (hk1 : 1 < k) (hk : k < V) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    gumbelUniformEps V k a b < boxEps V a b := by
  induction k, hk1 using Nat.le_induction with
  | base => rw [← gumbelUniformEps_one (by omega)]; exact gumbelUniformEps_succ_lt le_rfl hk a hb
  | succ k hk2 ih => exact (gumbelUniformEps_succ_lt (by omega) hk a hb).trans (ih (by omega))

end DPLean
