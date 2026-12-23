import DPLean.OneDirection.RandomShift

/-!
# Samplers for the batches of DP-SGD and the supermodular order

One example takes part in a random set `S` of the steps `ι`. A sampler is the law of this set, given by weights on `Finset ι`. The
formulas below give real weights. They are a probability law only if `IsSampler` holds, so each formula has a condition:

* `poissonSampler q`: step `i` is selected with probability `q i`, independently, for `0 ≤ q i ≤ 1`;
* `uniformSampler k`: a uniform set of `k` steps, for `k ≤ #ι` (random allocation; `k = 1` is balls-in-bins);
* `singleSampler a`: one step, step `i` with probability `a i`, for `a i ≥ 0` with the sum `1`;
* `blockSampler π`: one independent sampler for each epoch, if each `π e` is a probability law.

`SupermodularLE π π'` is the supermodular order. Random allocation is smaller than Poisson sampling with the same rate
(`uniform_le_poisson`), also for several epochs (`blocks_le_poisson`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace DPLean

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A set function with increasing increments. -/
def Supermodular (F : Finset ι → ℝ) : Prop := ∀ S T, F S + F T ≤ F (S ∪ T) + F (S ∩ T)

/-- It is sufficient to test two new elements. -/
theorem supermodular_of_pairs {F : Finset ι → ℝ}
    (h : ∀ S i j, i ∉ S → j ∉ S → i ≠ j → F (insert i S) + F (insert j S) ≤ F (insert i (insert j S)) + F S) :
    Supermodular F := by
  -- the increment of one new element grows with the set
  have h1 : ∀ (A D : Finset ι) (i : ι), Disjoint A D → i ∉ A → i ∉ D →
      F (insert i A) + F (A ∪ D) ≤ F (insert i (A ∪ D)) + F A := by
    intro A D i
    induction D using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert d D hd ih =>
      intro hAD hiA hiD
      rw [Finset.disjoint_insert_right] at hAD
      rw [Finset.mem_insert, not_or] at hiD
      have h2 := ih hAD.2 hiA hiD.2
      have h3 := h (A ∪ D) i d (by simp [hiA, hiD.2]) (by simp [hd, hAD.1]) hiD.1
      rw [Finset.union_insert]
      linarith
  -- the increment of a set of new elements grows with the set
  have h2 : ∀ (A C D : Finset ι), Disjoint A C → Disjoint (A ∪ C) D →
      F (A ∪ D) + F (A ∪ C) ≤ F (A ∪ C ∪ D) + F A := by
    intro A C D hAC
    induction D using Finset.induction_on with
    | empty => intro _; simp [add_comm]
    | insert d D hd ih =>
      intro hD
      rw [Finset.disjoint_insert_right] at hD
      have h3 := ih hD.2
      have hdA : d ∉ A := fun hh => hD.1 (Finset.mem_union_left _ hh)
      have hdC : d ∉ C := fun hh => hD.1 (Finset.mem_union_right _ hh)
      have hCD : Disjoint C D := (Finset.disjoint_union_left.1 hD.2).2
      have h4 := h1 (A ∪ D) C d (Finset.disjoint_union_left.2 ⟨hAC, hCD.symm⟩)
        (by simp [hdA, hd]) hdC
      rw [Finset.union_right_comm A D C] at h4
      rw [Finset.union_insert, Finset.union_insert]
      linarith
  intro S T
  have h3 := h2 (S ∩ T) (T \ S) (S \ T)
    (Finset.disjoint_left.2 fun x hx hx' => by simp at hx hx'; tauto)
    (Finset.disjoint_left.2 fun x hx hx' => by simp at hx hx'; tauto)
  have e1 : S ∩ T ∪ S \ T = S := by ext x; simp; tauto
  have e2 : S ∩ T ∪ T \ S = T := by ext x; simp; tauto
  have e3 : S ∩ T ∪ T \ S ∪ S \ T = S ∪ T := by ext x; simp; tauto
  rwa [e3, e1, e2] at h3

/-- The supermodular order of two samplers. It is defined for all real weights. It does not say that the weights are a probability
law. -/
def SupermodularLE (π π' : Finset ι → ℝ) : Prop :=
  ∀ F : Finset ι → ℝ, Supermodular F → ∑ S, π S * F S ≤ ∑ S, π' S * F S

/-- Independent sampling. Step `i` has the rate `q i`, with `0 ≤ q i ≤ 1`. -/
noncomputable def poissonSampler (q : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i)

/-- Random allocation: a uniform set of `k` steps, for `k ≤ #ι`. For a larger `k` all weights are zero. -/
noncomputable def uniformSampler (ι : Type*) [Fintype ι] (k : ℕ) (S : Finset ι) : ℝ :=
  if #S = k then ((Fintype.card ι).choose k : ℝ)⁻¹ else 0

/-- One step, step `i` with probability `a i`, for `a i ≥ 0` with the sum `1`. -/
noncomputable def singleSampler (a : ι → ℝ) (S : Finset ι) : ℝ := ∑ i, if S = {i} then a i else 0

/-- The steps of epoch `e`. -/
def epochPart (S : Finset (κ × ι)) (e : κ) : Finset ι := univ.filter fun i => (e, i) ∈ S

/-- Independent samplers `π e` for the epochs `e`. Each `π e` must be a probability law. -/
noncomputable def blockSampler (π : κ → Finset ι → ℝ) (S : Finset (κ × ι)) : ℝ := ∏ e, π e (epochPart S e)

/-- A sampler is a probability law. -/
def IsSampler (π : Finset ι → ℝ) : Prop := (∀ S, 0 ≤ π S) ∧ ∑ S, π S = 1

omit [DecidableEq ι] in
/-- The Poisson weights as one product over all steps. -/
theorem poissonSampler_eq_prod [DecidableEq ι] (q : ι → ℝ) (S : Finset ι) :
    poissonSampler q S = ∏ i, if i ∈ S then q i else 1 - q i := by
  rw [poissonSampler, ← Finset.prod_mul_prod_compl S]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]

theorem poissonSampler_nonneg {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (S : Finset ι) :
    0 ≤ poissonSampler q S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => h0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i))

theorem sum_poissonSampler (q : ι → ℝ) : ∑ S, poissonSampler q S = 1 := by
  have h := Fintype.prod_add q fun i => 1 - q i
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

/-- For rates in `[0, 1]`: step `i` is selected with probability `q i`. The identity is true for all real `q`. -/
theorem sum_poissonSampler_mem (q : ι → ℝ) (i : ι) :
    ∑ S, poissonSampler q S * (if i ∈ S then 1 else 0) = q i := by
  have h := Fintype.prod_add q fun j => if j = i then 0 else 1 - q j
  have h1 : ∏ j, (q j + if j = i then 0 else 1 - q j) = q i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [poissonSampler, mul_assoc]
  congr 1
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun e => Finset.mem_compl.1 hj (e ▸ hi)
    simp [hji]
  · simp only [hi, ite_false, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_compl.2 hi) (by simp)).symm

theorem isSampler_poisson {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) : IsSampler (poissonSampler q) :=
  ⟨poissonSampler_nonneg h0 h1, sum_poissonSampler q⟩

omit [DecidableEq ι] in
/-- For `k ≤ #ι`: an average over random allocation is an average over the sets of size `k`. -/
theorem sum_uniformSampler_mul (k : ℕ) (F : Finset ι → ℝ) :
    ∑ S, uniformSampler ι k S * F S
      = ((Fintype.card ι).choose k : ℝ)⁻¹ * ∑ S ∈ powersetCard k univ, F S := by
  rw [Finset.mul_sum, ← Finset.univ_filter_card_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold uniformSampler
  split_ifs <;> simp

theorem isSampler_uniform {k : ℕ} (hk : k ≤ Fintype.card ι) : IsSampler (uniformSampler ι k) := by
  refine ⟨fun S => ?_, ?_⟩
  · unfold uniformSampler
    split_ifs <;> positivity
  · have h := sum_uniformSampler_mul (ι := ι) k fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul] at h
    rw [h]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne')

theorem sum_singleSampler_mul (a : ι → ℝ) (F : Finset ι → ℝ) :
    ∑ S, singleSampler a S * F S = ∑ i, a i * F {i} := by
  simp only [singleSampler, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

theorem isSampler_single {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) : IsSampler (singleSampler a) := by
  refine ⟨fun S => Finset.sum_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    exacts [h0 i, le_rfl]
  · have h := sum_singleSampler_mul a fun _ => 1
    simpa [h1] using h

/-- A set of pairs (epoch, step) is a family of sets of steps. -/
def epochEquiv (κ ι : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Finset (κ × ι) ≃ (κ → Finset ι) where
  toFun S := epochPart S
  invFun s := univ.filter fun x => x.2 ∈ s x.1
  left_inv S := by ext x; simp [epochPart]
  right_inv s := by ext e i; simp [epochPart]

omit [DecidableEq ι] [Fintype κ] in
theorem mem_epochPart [DecidableEq ι] {S : Finset (κ × ι)} {e : κ} {i : ι} :
    i ∈ epochPart S e ↔ (e, i) ∈ S := by
  simp [epochPart]

theorem mem_epochEquiv_symm {s : κ → Finset ι} {x : κ × ι} :
    x ∈ (epochEquiv κ ι).symm s ↔ x.2 ∈ s x.1 := by
  simp [epochEquiv]

/-- A sum over the block sampler is a sum over families of sets. -/
theorem sum_blockSampler_mul (π : κ → Finset ι → ℝ) (F : Finset (κ × ι) → ℝ) :
    ∑ S, blockSampler π S * F S
      = ∑ s : κ → Finset ι, (∏ e, π e (s e)) * F ((epochEquiv κ ι).symm s) := by
  rw [← (epochEquiv κ ι).sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Equiv.symm_apply_apply]
  rfl

theorem isSampler_block {π : κ → Finset ι → ℝ} (h : ∀ e, IsSampler (π e)) : IsSampler (blockSampler π) := by
  refine ⟨fun S => Finset.prod_nonneg fun e _ => (h e).1 _, ?_⟩
  have h1 := sum_blockSampler_mul π fun _ => 1
  simp only [mul_one] at h1
  rw [h1, ← Fintype.prod_sum fun e S => π e S]
  exact Finset.prod_eq_one fun e _ => (h e).2

omit [Fintype ι] in
/-- A supermodular function is larger than its linear part at the empty set. -/
theorem Supermodular.linear_le {F : Finset ι → ℝ} (hF : Supermodular F) (S : Finset ι) :
    F ∅ + ∑ i ∈ S, (F {i} - F ∅) ≤ F S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h := hF S {i}
    rw [Finset.inter_singleton_of_notMem hi, Finset.union_comm, ← Finset.insert_eq] at h
    rw [Finset.sum_insert hi]
    linarith

/-- One random step against independent steps with the same rates. -/
theorem single_le_poisson {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) :
    SupermodularLE (singleSampler a) (poissonSampler a) := by
  intro F hF
  have ha : ∀ i, a i ≤ 1 := fun i =>
    h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  rw [sum_singleSampler_mul]
  calc ∑ i, a i * F {i}
      = F ∅ * ∑ S, poissonSampler a S
        + ∑ i, (F {i} - F ∅) * ∑ S, poissonSampler a S * (if i ∈ S then 1 else 0) := by
        simp only [sum_poissonSampler, sum_poissonSampler_mem, sub_mul, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, h1]
        simp [mul_comm]
    _ = ∑ S, poissonSampler a S * (F ∅ + ∑ i ∈ S, (F {i} - F ∅)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun S _ => mul_comm _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun i hi => by simp [hi, mul_comm]
          · exact fun i _ hi => by simp [hi]
    _ ≤ ∑ S, poissonSampler a S * F S :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hF.linear_le S) (poissonSampler_nonneg h0 ha S)

/-- Double counting: a set of size `j` and a new element, or a set of size `j + 1` and one of its elements. -/
theorem sum_powersetCard_compl_insert (j : ℕ) (G : Finset ι → ι → ℝ) :
    ∑ S ∈ powersetCard j univ, ∑ i ∈ Sᶜ, G (insert i S) i
      = ∑ S ∈ powersetCard (j + 1) univ, ∑ i ∈ S, G S i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_insert_of_notMem h.2, h.1], mem_insert_self _ _⟩
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at h ⊢
    exact ⟨by rw [card_erase_of_mem h.2, h.1]; rfl, notMem_erase _ _⟩
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma, mem_compl] at h
    simp [erase_insert h.2]
  · rintro ⟨S, i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨S, i⟩ _
    rfl

/-- The sums of a supermodular function over the sets of one size have increasing increments (weighted form). -/
theorem Supermodular.sum_powersetCard {F : Finset ι → ℝ} (hF : Supermodular F) (j : ℕ) :
    2 * ((Fintype.card ι - j - 1 : ℝ) * ((j + 1) * ∑ S ∈ powersetCard (j + 1) univ, F S))
      ≤ (j + 1) * ((j + 2) * ∑ S ∈ powersetCard (j + 2) univ, F S)
        + (Fintype.card ι - j) * ((Fintype.card ι - j - 1) * ∑ S ∈ powersetCard j univ, F S) := by
  set T := Fintype.card ι
  -- sum of the pair inequality over `S` and `l ≠ i` outside `S`
  have hpair : ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ i ∈ (insert l S)ᶜ,
        (F (insert i S) + F (insert l S))
      ≤ ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ i ∈ (insert l S)ᶜ,
        (F (insert i (insert l S)) + F S) := by
    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun l hl =>
      Finset.sum_le_sum fun i hi => ?_
    simp only [mem_compl, mem_insert, not_or] at hl hi
    have h := hF (insert i S) (insert l S)
    have e1 : insert i S ∪ insert l S = insert i (insert l S) := by ext x; simp; tauto
    have e2 : insert i S ∩ insert l S = S := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | h1, rfl | h2⟩
        exacts [absurd rfl hi.1, h2, h1, h1]
      · exact fun h => ⟨Or.inr h, Or.inr h⟩
    rwa [e1, e2] at h
  simp only [Finset.sum_add_distrib] at hpair
  -- the number of elements outside a set
  have hcard : ∀ (n : ℕ) (S : Finset ι), S ∈ powersetCard n univ → (#Sᶜ : ℝ) = T - n := by
    intro n S hS
    have h1 : #S = n := (mem_powersetCard.1 hS).2
    rw [card_compl, Nat.cast_sub (card_le_univ S), h1]
  have hb : ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ _i ∈ (insert l S)ᶜ, F (insert l S)
      = (T - j - 1) * ((j + 1) * ∑ S ∈ powersetCard (j + 1) univ, F S) := by
    rw [sum_powersetCard_compl_insert j fun S _ => ∑ _i ∈ Sᶜ, F S, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard _ S hS,
      (mem_powersetCard.1 hS).2]
    push_cast
    ring
  have ha : ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ i ∈ (insert l S)ᶜ, F (insert i S)
      = ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ _i ∈ (insert l S)ᶜ, F (insert l S) := by
    refine Finset.sum_congr rfl fun S _ => Finset.sum_comm' fun l i => ?_
    simp only [mem_compl, mem_insert, not_or]
    tauto
  have hc : ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ i ∈ (insert l S)ᶜ, F (insert i (insert l S))
      = (j + 1) * ((j + 2) * ∑ S ∈ powersetCard (j + 2) univ, F S) := by
    rw [sum_powersetCard_compl_insert j fun S _ => ∑ i ∈ Sᶜ, F (insert i S)]
    have h1 : ∑ S ∈ powersetCard (j + 1) univ, ∑ _l ∈ S, ∑ i ∈ Sᶜ, F (insert i S)
        = (j + 1) * ∑ S ∈ powersetCard (j + 1) univ, ∑ i ∈ Sᶜ, F (insert i S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.1 hS).2]
      push_cast
      ring
    rw [h1, sum_powersetCard_compl_insert (j + 1) fun S _ => F S]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.1 hS).2]
    push_cast
    ring
  have hd : ∑ S ∈ powersetCard j univ, ∑ l ∈ Sᶜ, ∑ _i ∈ (insert l S)ᶜ, F S
      = (T - j) * ((T - j - 1) * ∑ S ∈ powersetCard j univ, F S) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← hcard _ S hS, ← mul_assoc, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h1 : insert l S ∈ powersetCard (j + 1) univ := by
      simp [card_insert_of_notMem (mem_compl.1 hl), (mem_powersetCard.1 hS).2]
    rw [Finset.sum_const, nsmul_eq_mul, hcard _ _ h1, hcard _ S hS]
    push_cast
    ring
  rw [ha, hb, hc, hd] at hpair
  linarith

/-- A convex sequence on `{0, …, T}` has a supporting line at each point. -/
theorem exists_supporting_line {T : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j, j + 2 ≤ T → 2 * f (j + 1) ≤ f (j + 2) + f j) {k : ℕ} (hk : k ≤ T) :
    ∃ c : ℝ, ∀ j ≤ T, f k + c * ((j : ℝ) - k) ≤ f j := by
  -- the increments are nondecreasing
  have hmono : ∀ i n, i + n + 1 ≤ T → f (i + 1) - f i ≤ f (i + n + 1) - f (i + n) := by
    intro i n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hf (i + n) (by omega)
      have e : i + (n + 1) + 1 = i + n + 2 := by ring
      have e' : i + (n + 1) = i + n + 1 := by ring
      rw [e, e']
      linarith
  obtain ⟨c, hlow, hhigh⟩ : ∃ c : ℝ, (∀ i < k, f (i + 1) - f i ≤ c) ∧
      ∀ i, k ≤ i → i < T → c ≤ f (i + 1) - f i := by
    rcases hk.lt_or_eq with h | rfl
    · refine ⟨f (k + 1) - f k, fun i hi => ?_, fun i hi hiT => ?_⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi.le
        exact hmono i n (by omega)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
        exact hmono k n (by omega)
    · refine ⟨f k - f (k - 1), fun i hi => ?_, fun i hi hiT => absurd hiT (by omega)⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hi
      exact hmono i n le_rfl
  refine ⟨c, fun j hj => ?_⟩
  rcases le_total k j with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hhigh (k + n) (by omega) (by omega)
      rw [← add_assoc]
      push_cast at h1 ⊢
      linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    clear h hj
    induction n generalizing j with
    | zero => simp [hn]
    | succ n ih =>
      have h1 := ih (j + 1) (by omega)
      have h2 := hlow j (by omega)
      push_cast at h1
      linarith

/-- The mean of `F` over the sets of size `j`, for `j ≤ #ι`. For a larger `j` the value is zero. -/
noncomputable def sizeMean (F : Finset ι → ℝ) (j : ℕ) : ℝ :=
  ((Fintype.card ι).choose j : ℝ)⁻¹ * ∑ S ∈ powersetCard j univ, F S

omit [DecidableEq ι] in
theorem sum_powersetCard_eq_sizeMean (F : Finset ι → ℝ) {j : ℕ} (hj : j ≤ Fintype.card ι) :
    ∑ S ∈ powersetCard j univ, F S = (Fintype.card ι).choose j * sizeMean F j := by
  have h : ((Fintype.card ι).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hj).ne'
  rw [sizeMean, mul_inv_cancel_left₀ h]

/-- The means of a supermodular function are a convex sequence in the size. -/
theorem Supermodular.sizeMean_convex {F : Finset ι → ℝ} (hF : Supermodular F) {j : ℕ}
    (hj : j + 2 ≤ Fintype.card ι) :
    2 * sizeMean F (j + 1) ≤ sizeMean F (j + 2) + sizeMean F j := by
  have h := hF.sum_powersetCard j
  rw [sum_powersetCard_eq_sizeMean F hj, sum_powersetCard_eq_sizeMean F (by omega : j + 1 ≤ _),
    sum_powersetCard_eq_sizeMean F (by omega : j ≤ _)] at h
  set T := Fintype.card ι
  have hT : (j : ℝ) + 2 ≤ T := by exact_mod_cast hj
  have c1 : (T.choose (j + 1) : ℝ) * (j + 1) = T.choose j * (T - j) := by
    have := Nat.choose_succ_right_eq T j
    rw [← Nat.cast_sub (by omega : j ≤ T)]
    exact_mod_cast this
  have c2 : (T.choose (j + 2) : ℝ) * (j + 2) = T.choose (j + 1) * (T - j - 1) := by
    have := Nat.choose_succ_right_eq T (j + 1)
    have e : (T : ℝ) - j - 1 = ((T - (j + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j + 1 ≤ T)]
      push_cast
      ring
    rw [e]
    exact_mod_cast this
  have hC : (0 : ℝ) < T.choose j := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hpos : (0 : ℝ) < T.choose j * ((T - j) * (T - j - 1)) :=
    mul_pos hC (mul_pos (by linarith) (by linarith))
  refine le_of_mul_le_mul_left ?_ hpos
  have e1 : (T - j - 1 : ℝ) * ((j + 1) * (T.choose (j + 1) * sizeMean F (j + 1)))
      = T.choose j * ((T - j) * (T - j - 1)) * sizeMean F (j + 1) := by
    linear_combination (T - j - 1 : ℝ) * sizeMean F (j + 1) * c1
  have e2 : (j + 1 : ℝ) * ((j + 2) * (T.choose (j + 2) * sizeMean F (j + 2)))
      = T.choose j * ((T - j) * (T - j - 1)) * sizeMean F (j + 2) := by
    linear_combination (j + 1 : ℝ) * sizeMean F (j + 2) * c2
      + (T - j - 1 : ℝ) * sizeMean F (j + 2) * c1
  rw [e1, e2] at h
  linarith

/-- With a constant rate, `F` can be replaced by its mean over the sets of the same size. -/
theorem sum_poissonSampler_const (q : ℝ) (F : Finset ι → ℝ) :
    ∑ S : Finset ι, poissonSampler (fun _ => q) S * F S
      = ∑ S : Finset ι, poissonSampler (fun _ => q) S * sizeMean F #S := by
  have hs : ∀ G : Finset ι → ℝ, ∑ S, G S
      = ∑ j ∈ range (Fintype.card ι + 1), ∑ S ∈ powersetCard j univ, G S := fun G => by
    rw [← card_univ, ← Finset.sum_powerset, powerset_univ]
  rw [hs, hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjT : j ≤ Fintype.card ι := by simpa [Nat.lt_succ_iff] using hj
  have hw : ∀ S ∈ powersetCard j (univ : Finset ι),
      poissonSampler (fun _ => q) S = q ^ j * (1 - q) ^ (Fintype.card ι - j) := by
    intro S hS
    have h1 : #S = j := (mem_powersetCard.1 hS).2
    simp [poissonSampler, card_compl, h1]
  calc _ = ∑ S ∈ powersetCard j univ, q ^ j * (1 - q) ^ (Fintype.card ι - j) * F S :=
        Finset.sum_congr rfl fun S hS => by rw [hw S hS]
    _ = ∑ S ∈ powersetCard j (univ : Finset ι),
          q ^ j * (1 - q) ^ (Fintype.card ι - j) * sizeMean F j := by
        rw [← Finset.mul_sum, sum_powersetCard_eq_sizeMean F hjT, Finset.sum_const,
          card_powersetCard, card_univ, nsmul_eq_mul]
        ring
    _ = _ := Finset.sum_congr rfl fun S hS => by rw [hw S hS, (mem_powersetCard.1 hS).2]

/-- The mean number of steps. -/
theorem sum_poissonSampler_card (q : ι → ℝ) : ∑ S, poissonSampler q S * (#S : ℝ) = ∑ i, q i := by
  have h : ∀ S : Finset ι, (#S : ℝ) = ∑ i, if i ∈ S then (1 : ℝ) else 0 := fun S => by simp
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_poissonSampler_mem q i

/-- **Random allocation is smaller than Poisson sampling with the same rate**, in the supermodular order. -/
theorem uniform_le_poisson [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    SupermodularLE (uniformSampler ι k) (poissonSampler fun _ => (k : ℝ) / Fintype.card ι) := by
  intro F hF
  have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set q : ℝ := (k : ℝ) / Fintype.card ι with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hT).2 (Nat.cast_le.2 hk)
  obtain ⟨c, hc⟩ := exists_supporting_line (fun j hj => hF.sizeMean_convex hj) hk
  have hmean : ∑ S : Finset ι, poissonSampler (fun _ => q) S * (#S : ℝ) = k := by
    rw [sum_poissonSampler_card, Finset.sum_const, card_univ, nsmul_eq_mul, hq,
      mul_div_cancel₀ _ hT.ne']
  rw [sum_uniformSampler_mul, sum_poissonSampler_const]
  calc sizeMean F k
      = (sizeMean F k - c * k) * ∑ S : Finset ι, poissonSampler (fun _ => q) S
        + c * ∑ S : Finset ι, poissonSampler (fun _ => q) S * (#S : ℝ) := by
        rw [hmean, sum_poissonSampler]
        ring
    _ = ∑ S : Finset ι, poissonSampler (fun _ => q) S * (sizeMean F k + c * ((#S : ℝ) - k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ S : Finset ι, poissonSampler (fun _ => q) S * sizeMean F #S :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hc _ (card_le_univ S))
          (poissonSampler_nonneg (fun _ => hq0) (fun _ => hq1) S)

/-- Change of the sampler of one epoch `e`. -/
theorem sum_prod_le_of_epoch {ρ ρ' : κ → Finset ι → ℝ} (e : κ) (hρ : ∀ j S, 0 ≤ ρ j S)
    (hne : ∀ j, j ≠ e → ρ' j = ρ j) (he : SupermodularLE (ρ e) (ρ' e))
    {F : Finset (κ × ι) → ℝ} (hF : Supermodular F) :
    ∑ s : κ → Finset ι, (∏ j, ρ j (s j)) * F ((epochEquiv κ ι).symm s)
      ≤ ∑ s : κ → Finset ι, (∏ j, ρ' j (s j)) * F ((epochEquiv κ ι).symm s) := by
  -- split a family `s` into the set `t` of epoch `e` and the sets `r` of the other epochs
  set E := (Equiv.funSplitAt e (Finset ι)).symm with hE
  have hEe : ∀ t r, E (t, r) e = t := fun t r => by simp [hE, Equiv.funSplitAt, Equiv.piSplitAt]
  have hEj : ∀ t r (j : {j // j ≠ e}), E (t, r) j = r j := fun t r j => by
    simp [hE, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  have hsplit : ∀ τ : κ → Finset ι → ℝ,
      ∑ s : κ → Finset ι, (∏ j, τ j (s j)) * F ((epochEquiv κ ι).symm s)
        = ∑ r : {j // j ≠ e} → Finset ι, (∏ j, τ j.1 (r j)) *
            ∑ t, τ e t * F ((epochEquiv κ ι).symm (E (t, r))) := by
    intro τ
    rw [← E.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ e, hEe]
    simp only [hEj]
    ring
  rw [hsplit, hsplit]
  refine Finset.sum_le_sum fun r _ => ?_
  have h1 : ∏ j : {j // j ≠ e}, ρ' j.1 (r j) = ∏ j : {j // j ≠ e}, ρ j.1 (r j) :=
    Finset.prod_congr rfl fun j _ => by rw [hne j.1 j.2]
  rw [h1]
  refine mul_le_mul_of_nonneg_left (he _ ?_) (Finset.prod_nonneg fun j _ => hρ _ _)
  -- with fixed `r`, the function of `t` is supermodular
  intro t t'
  have hmem : ∀ t (x : κ × ι), x ∈ (epochEquiv κ ι).symm (E (t, r)) ↔
      if h : x.1 = e then x.2 ∈ t else x.2 ∈ r ⟨x.1, h⟩ := by
    rintro t ⟨j, i⟩
    rw [mem_epochEquiv_symm]
    by_cases h : j = e
    · subst h
      simp [hEe]
    · simp only [h, dite_false]
      rw [← hEj t r ⟨j, h⟩]
  have e1 : (epochEquiv κ ι).symm (E (t ∪ t', r))
      = (epochEquiv κ ι).symm (E (t, r)) ∪ (epochEquiv κ ι).symm (E (t', r)) := by
    ext x
    rw [mem_union, hmem, hmem, hmem]
    split_ifs <;> simp
  have e2 : (epochEquiv κ ι).symm (E (t ∩ t', r))
      = (epochEquiv κ ι).symm (E (t, r)) ∩ (epochEquiv κ ι).symm (E (t', r)) := by
    ext x
    rw [mem_inter, hmem, hmem, hmem]
    split_ifs <;> simp
  simp only [e1, e2]
  exact hF _ _

/-- The order is stable under independent epochs. -/
theorem SupermodularLE.block {π π' : κ → Finset ι → ℝ} (hπ : ∀ e, IsSampler (π e)) (hπ' : ∀ e, IsSampler (π' e))
    (h : ∀ e, SupermodularLE (π e) (π' e)) : SupermodularLE (blockSampler π) (blockSampler π') := by
  intro F hF
  rw [sum_blockSampler_mul, sum_blockSampler_mul]
  -- change the epochs one at a time
  have key : ∀ A : Finset κ,
      ∑ s : κ → Finset ι, (∏ j, π j (s j)) * F ((epochEquiv κ ι).symm s)
        ≤ ∑ s : κ → Finset ι, (∏ j, (if j ∈ A then π' j else π j) (s j))
            * F ((epochEquiv κ ι).symm s) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert e A he ih =>
      refine ih.trans (sum_prod_le_of_epoch (ρ := fun j => if j ∈ A then π' j else π j)
        (ρ' := fun j => if j ∈ insert e A then π' j else π j) e ?_ ?_ ?_ hF)
      · intro j S
        split_ifs
        exacts [(hπ' j).1 S, (hπ j).1 S]
      · intro j hj
        simp [hj]
      · simpa [he] using h e
  simpa using key univ

theorem blockSampler_poisson (q : κ → ι → ℝ) :
    blockSampler (fun e => poissonSampler (q e)) = poissonSampler fun x : κ × ι => q x.1 x.2 := by
  funext S
  rw [poissonSampler_eq_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => ?_
  refine (poissonSampler_eq_prod (q e) (epochPart S e)).trans ?_
  exact Finset.prod_congr rfl fun i _ => by simp only [mem_epochPart]

/-- Random allocation in each epoch against Poisson sampling with the same rate. -/
theorem blocks_le_poisson [Nonempty ι] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    SupermodularLE (blockSampler fun _ : κ => uniformSampler ι k)
      (poissonSampler fun _ : κ × ι => (k : ℝ) / Fintype.card ι) := by
  have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h := SupermodularLE.block (κ := κ) (fun _ => isSampler_uniform hk)
    (fun _ => isSampler_poisson (fun _ => by positivity)
      fun _ => (div_le_one hT).2 (Nat.cast_le.2 hk)) fun _ => uniform_le_poisson hk
  rwa [blockSampler_poisson] at h

/-- The law of the output of the matrix mechanism, if `π` is a probability law. Step `i` of the example adds the column `i` of
`C`, and the noise has the standard deviation `σ` in each coordinate. For `C = 1` this is the scalar experiment for DP-SGD with a
shift of `1` in each selected step. -/
noncomputable def samplerLaw (C : Matrix κ ι ℝ) (σ : ℝ≥0) (π : Finset ι → ℝ) : Measure (κ → ℝ) :=
  ∑ S, ENNReal.ofReal (π S) • Measure.pi fun t => gaussianReal (∑ i ∈ S, C t i) (σ ^ 2)

end DPLean
