import DPLean.Core.Sensitivity

/-!
# Expert capacity in a mixture of experts: the sensitivity of the clipped sum

In a mixture-of-experts layer each token asks `k` experts. Some programs give each expert a capacity `κ` for the whole batch. The expert serves the
first `κ` requests in a priority order and drops the others. A dropped token gets another computation. So the gradient of a record can depend on the
other records of the batch. DP-SGD clips the gradient of each record to the norm `C`. The usual bound `C` for one added record needs gradients that
depend only on the own record. This file bounds the change of the clipped sum if the capacity is counted over the batch.

No printed privacy statement fails here. The file is about implementations. One public implementation counts the capacity for each sequence. If a record
is one sequence and there is no other coupling, one added record then changes the sum by at most `C`. Other public code counts for each group of tokens. This is a reading of the code, not a Lean theorem.

## The model

`RoutedModel` describes the routing for one training step. The network parameters are fixed. The histories are computed layer by layer, from the served
bits (`RoutedModel.hist`). These are the hypotheses.

| Item | Hypothesis |
|---|---|
| neighbours | one record is added (main theorems), one record is replaced, or two arbitrary batches |
| public numbers | the capacity of each expert in each layer, the number `T` of token places for each record, the number `k` of choices and the number `M` of layers are the same for both batches |
| expert of a request | any function of the layer, the own record, the slot, and the own served bits of the earlier layers |
| priority key | the same: it depends only on the layer, the own record, the slot and the own earlier bits, not on another record |
| ties | requests of different records or slots have different keys in each layer (a fixed rule breaks the ties) |
| service | a request is served if fewer than `κ` requests to the same expert have a smaller key |
| raw gradient | any function of the own record and of its own served bits in all layers |
| no other coupling | no batch normalisation, and no loss term that uses the whole batch |
| release | the clipped sum of one step, before the noise |

The position in the batch, "all first choices before all second choices", and a router score with a fixed rule for ties are such keys, if adding a
record does not change the relative order of the old requests. The router and the gradient are free functions. The file does not show that a trained
network realises the examples.

## The results

*One expert.*
* `card_served_ne_le` (window lemma): the requests `U` are in both cases, and the other requests are `X` or `X'`. At most `|X| + |X'|`
  requests of `U` are served in exactly one of the two cases. This is a statement about finite sets.
* `card_served_le`: an expert serves at most `κ` requests.

*One layer and `M` layers.* A record is *affected* if its own history is different in the two batches. The number of slots is `k T`.
* `RoutedModel.card_newly_affected_le`, `RoutedModel.card_affected_succ_le`: if `a` old records are affected before a layer and one record is added, at
  most `(2 a + 1) k T` more old records are affected after it.
* `RoutedModel.two_mul_card_affected_insert_le`: after `M` layers, `2 a_M + 1 ≤ (2 k T + 1)^M`.

*The clipped sum, `n` old records, at most `T` tokens for each record, `M` layers.* The upper bounds hold in each real normed space.
* `RoutedModel.norm_clippedSum_insert_sub_le`: one added record changes the sum by at most `C min(2 n + 1, (2 k T + 1)^M)`.
* `RoutedModel.norm_clippedSum_replace_sub_le`: one replaced record, `n` common records: at most `2 C min(n + 1, (2 k T + 1)^M)`.
* `RoutedModel.norm_clippedSum_sub_le`: two arbitrary batches.
* `isGreatest_change`: the bound for one added record is the largest change, for each `n` and `M`, each `T ≥ 1` and `k ≥ 1`, each nontrivial
  normed space, and `N k` experts with `N ≥ (2 k T + 1)^(M - 1) + 1`. The example uses the capacity `κ = T`. Each token asks `k` different experts.
* `isGreatest_change_oneLayer`: one layer and `N k` experts with `N ≥ 2`: `C min(2 n + 1, 2 k T + 1)`.
* `isGreatest_change_twoLayers`: two layers, four old records, one token for each record, `k = 1`, four experts: `9 C`.
* `abs_oneExpert_change`: the smallest example. One layer, one expert with the capacity `1`, one old record, one token for each record. The sum goes
  from `C` to `-2 C`, so it changes by `3 C`.

*The repair, one added record, each `M`.* The bound is `C`.
* `RoutedModel.norm_ownState_insert_sub_le`: the state of a record depends only on this record.
* `RoutedModel.norm_perRecordSum_insert_sub_le`: the capacity is counted for each record alone.
* `RoutedModel.norm_clippedSum_insert_sub_le_of_cap`: each capacity is at least the number `(n + 1) |S|` of all slots, so no request is dropped.

*The load-balancing term.* This is a separate release, `(Σ_i J_i) · mean(ℓ)` (`balanceRelease`). The load vector `ℓ_i` is in the simplex of `ℝ^E`. The
matrix `J_i` has an operator norm of at most `C'`. Both depend only on the record `i`. There are `n ≥ 1` old records, and one record is added.
* `norm_balanceRelease_insert_sub_le`, `balance_value_lt`: the change is at most `C' (√(n² + 1) + √2 n)/(n + 1)`. The factor is less than `1 + √2`.
* `isGreatest_balance`: this is the largest change for each `n ≥ 1`, if there are at least two experts and the output space is nontrivial.

*A loader with a token budget.* The loader takes records in a fixed order and stops at the first record that does not fit.
* `taken_le_takenOld_add`: all old lengths are at least `ℓ ≥ 1`, and the new length is at most `L`. The new record pushes out at most `⌈L/ℓ⌉` old records.
* `taken_eq_takenOld_add`: an example with equality for each budget `W = j ℓ ≥ L`. The bound for the clipped sum is not in Lean.

## The proof

*Window lemma.* Let `r(u)` be the number of requests of `U` before `u`. This rank is injective on `U`, because the keys are different. If `u` is served with
`X'` but not with `X`, then `κ - |X| ≤ r(u) < κ`. So there are at most `|X|` such requests. The other direction is the same.

*Layer step.* The unaffected old records send the same requests with the same keys in both batches. The affected records and the new record send the other
requests: at most `a k T` in the first batch and `(a + 1) k T` in the second batch. Use the window lemma for each expert and add.

*Clipped sum.* An unaffected record has the same gradient. An affected record moves the sum by at most `2 C`, and the new record by at most `C`.

*Equality.* The new record is first in the order. An affected record sends all its tokens to one block of `k` experts in the first batch and to another
block in the second batch. The new record uses one more block. These are `2 a + 1` blocks. With the capacity `T` each of these experts is full in one batch,
and has no early requests in the other batch. The next `(2 a + 1) k T` records send one request each to these experts, `T` requests to each expert.
All other requests go to one more block, which has the same requests in both batches. The gradients of the affected records change from `C v` to `-C v`
for a unit vector `v`. The new record has the gradient `-C v`, and the others have the gradient `0`.

*Load balancing.* Let `m` be the old mean, `ℓ` the new load vector, and `t = ⟨m, ℓ⟩`. The change is at most `C' (n ‖ℓ - m‖ + ‖n m + ℓ‖)/(n + 1)`. Use
`‖ℓ - m‖ ≤ √2 (1 - t/2)` and `‖n m + ℓ‖ ≤ √(n² + 1) + n t/√(n² + 1)`. The coefficient of `t` in the sum is not positive for `n ≥ 1`.

## Limits

* The value of `isGreatest_change` is proved only for enough experts. With fewer experts the theorem gives only the upper bound, and the largest
  change can be smaller. *Numerical, not in Lean*: for `k = 1`, `T = 1`, `M = 2`,
  two experts, `n = 4`, one common capacity and priority by position, a search over all routings gives `7 C`, not `9 C`.
* If the program computes `κ` from the real batch, one added record can also change `κ`. Then the bound needs an additional term. This is not modelled.
* The largest change is over free routers and gradients. A typical step can move the sum much less (not in Lean).
* The file has no statement about noise, sampled batches or many steps.
* The load-balancing theorem is about a separate release with bounded matrices, not about a balancing loss inside the clipped gradient.

## Rule for a practitioner

This rule is advice, not a theorem. Count the capacity for each record, or use no capacity. The capacity must be a public constant or a
function of the own record, not of the padded length of the batch. Padding must not take places before real tokens. Then the capacity does not
couple the records.

## Earlier work

* The leak of information through a shared expert capacity: KNOWN (arXiv 2402.05526, arXiv 2410.22884).
* arXiv 2512.03238, on training with differential privacy, names capped routing as a dependence between examples and recommends uncapped routing.
* The dependence between examples through a load-balancing loss: KNOWN (arXiv 2512.03238, Section 7.3).
* A bound on the number of affected records, and the formula `C min(2 n + 1, (2 k T + 1)^M)`: NOT FOUND in the inspected sources.
* The value for the load-balancing release: NOT FOUND in the inspected sources. The bound for the loader FOLLOWS EASILY from counting.
* The search is not complete.
-/

open Finset

namespace DPLean.ExpertCapacity

/-! ## One expert: the window lemma -/

section Window

variable {α K : Type*} [LinearOrder K]

/-- An expert with the capacity `κ` has the finite set `A` of requests. It serves the request `u` if fewer than `κ` requests of `A` have a
smaller key. -/
def Served (key : α → K) (κ : ℕ) (A : Finset α) (u : α) : Prop :=
  #{x ∈ A | key x < key u} < κ

/-- The rank in `U` is injective if the keys in `U` are different. -/
private theorem rank_injOn {key : α → K} {U : Finset α} (hinj : Set.InjOn key U) :
    Set.InjOn (fun u => #{x ∈ U | key x < key u}) U := by
  have hlt : ∀ u ∈ U, ∀ v ∈ U, key u < key v →
      #{x ∈ U | key x < key u} < #{x ∈ U | key x < key v} := by
    intro u hu v _ huv
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨u, by simp [hu, huv], by simp⟩
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans huv⟩
  intro u hu v hv h
  rcases lt_trichotomy (key u) (key v) with h1 | h1 | h1
  · exact absurd h (hlt u hu v hv h1).ne
  · exact hinj hu hv h1
  · exact absurd h (hlt v hv u hu h1).ne'

/-- An expert serves at most `κ` requests, if the keys are different. -/
theorem card_served_le [DecidableEq α] {key : α → K} {A : Finset α} (hinj : Set.InjOn key A) (κ : ℕ)
    [DecidablePred (Served key κ A)] : #{u ∈ A | Served key κ A u} ≤ κ := by
  calc _ ≤ #(range κ) := by
        apply card_le_card_of_injOn (fun u => #{x ∈ A | key x < key u})
        · intro u hu
          simp only [coe_filter, Set.mem_ofPred_eq] at hu
          simpa [Served] using hu.2
        · exact (rank_injOn hinj).mono (coe_subset.2 (filter_subset _ _))
    _ = κ := card_range κ

/-- One direction of the window lemma: the ranks in `U` of the requests that lose their place are in a window of the length `|X|`. -/
private theorem window_one [DecidableEq α] {key key' : α → K} {U : Finset α} (X X' : Finset α)
    (hkey : ∀ u ∈ U, key u = key' u) (hinj : Set.InjOn key U) (κ : ℕ)
    [DecidablePred fun u => Served key' κ (U ∪ X') u ∧ ¬ Served key κ (U ∪ X) u] :
    #{u ∈ U | Served key' κ (U ∪ X') u ∧ ¬ Served key κ (U ∪ X) u} ≤ #X := by
  calc _ ≤ #(Ico (κ - #X) κ) := by
        apply card_le_card_of_injOn (fun u => #{x ∈ U | key x < key u})
        · intro u hu
          simp only [coe_filter, Set.mem_ofPred_eq, Served, not_lt] at hu
          obtain ⟨hu, h1, h2⟩ := hu
          have e1 : #{x ∈ U | key x < key u} ≤ #{x ∈ U ∪ X' | key' x < key' u} := by
            apply card_le_card
            intro x hx
            simp only [mem_filter, mem_union] at hx ⊢
            exact ⟨Or.inl hx.1, by rw [← hkey x hx.1, ← hkey u hu]; exact hx.2⟩
          have e2 : #{x ∈ U ∪ X | key x < key u} ≤ #{x ∈ U | key x < key u} + #X := by
            rw [filter_union]
            exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)
          simp only [coe_Ico, Set.mem_Ico]
          omega
        · exact (rank_injOn hinj).mono (coe_subset.2 (filter_subset _ _))
    _ ≤ #X := by rw [Nat.card_Ico]; omega

/-- **Window lemma for one expert.** The requests `U` are in both cases, with the same keys, and these keys are different. The other requests are
`X` in the first case and `X'` in the second case. Then at most `|X| + |X'|` requests of `U` are served in exactly one of the two cases. -/
theorem card_served_ne_le [DecidableEq α] {key key' : α → K} {U : Finset α} (X X' : Finset α)
    (hkey : ∀ u ∈ U, key u = key' u) (hinj : Set.InjOn key U) (κ : ℕ)
    [DecidablePred fun u => ¬ (Served key κ (U ∪ X) u ↔ Served key' κ (U ∪ X') u)] :
    #{u ∈ U | ¬ (Served key κ (U ∪ X) u ↔ Served key' κ (U ∪ X') u)} ≤ #X + #X' := by
  classical
  have hinj' : Set.InjOn key' U := by
    intro u hu v hv h
    exact hinj hu hv (by rw [hkey u hu, hkey v hv, h])
  have h1 := window_one X X' hkey hinj κ
  have h2 := window_one X' X (fun u hu => (hkey u hu).symm) hinj' κ
  refine le_trans (le_trans (card_le_card ?_) (card_union_le _ _)) (add_le_add h1 h2)
  intro u hu
  simp only [mem_filter, mem_union] at hu ⊢
  tauto

end Window

/-! ## The routed model -/

/-- The routing part of a network with expert capacity, for one step of training (the network parameters are fixed).
`ρ` is the type of records, `S` the finite type of request slots of a record in one layer (token and choice), `E` the type of experts, and `K`
a linear order of priority keys. The list `h : List (S → Bool)` is the history of the record: its own served bits of the
earlier layers, the last layer first.

* `route m r h s` is the expert that the slot `s` of the record `r` asks in layer `m`. The value `none` is an empty slot.
* `key m r h s` is the priority key of this request. A smaller key is served earlier.
* `cap m e` is the capacity of the expert `e` in layer `m`. It does not depend on the batch.
* `key_inj`: requests of different records or of different slots have different keys in each layer.

So the types contain the hypothesis on the routing layer: the expert and the key depend only on the layer, on the own record and on
the own history of this record. They do not depend on another record. -/
structure RoutedModel (ρ S E K : Type*) where
  route : ℕ → ρ → List (S → Bool) → S → Option E
  key : ℕ → ρ → List (S → Bool) → S → K
  cap : ℕ → E → ℕ
  key_inj : ∀ m r h s r' h' s', key m r h s = key m r' h' s' → r = r' ∧ s = s'

namespace RoutedModel

variable {ρ S E K : Type*} [Fintype S] [LinearOrder K]

/-- The priority key of the request `p = (record, slot)`, if `H` gives the histories. -/
def keyAt (L : RoutedModel ρ S E K) (m : ℕ) (H : ρ → List (S → Bool)) (p : ρ × S) : K :=
  L.key m p.1 (H p.1) p.2

open scoped Classical in
/-- All requests of the records in `B` to the expert `e` in layer `m`. -/
noncomputable def requests (L : RoutedModel ρ S E K) (m : ℕ) (B : Finset ρ) (H : ρ → List (S → Bool)) (e : E) :
    Finset (ρ × S) :=
  {p ∈ B ×ˢ (univ : Finset S) | L.route m p.1 (H p.1) p.2 = some e}

open scoped Classical in
/-- The served bit of the slot `s` of the record `r` in layer `m`: the slot asks an expert `e`, and `e` serves the request. The capacity is
counted over the whole batch `B`. -/
noncomputable def bit (L : RoutedModel ρ S E K) (m : ℕ) (B : Finset ρ) (H : ρ → List (S → Bool)) (r : ρ) (s : S) : Bool :=
  decide (∃ e, L.route m r (H r) s = some e ∧ Served (L.keyAt m H) (L.cap m e) (L.requests m B H e) (r, s))

/-- The history of the record `r` after `m` layers, if the batch is `B`. -/
noncomputable def hist (L : RoutedModel ρ S E K) (B : Finset ρ) : ℕ → ρ → List (S → Bool)
  | 0, _ => []
  | m + 1, r => L.bit m B (L.hist B m) r :: L.hist B m r

@[simp] theorem hist_zero (L : RoutedModel ρ S E K) (B : Finset ρ) (r : ρ) : L.hist B 0 r = [] := rfl

theorem hist_succ (L : RoutedModel ρ S E K) (B : Finset ρ) (m : ℕ) (r : ρ) :
    L.hist B (m + 1) r = L.bit m B (L.hist B m) r :: L.hist B m r := rfl

open scoped Classical in
/-- The records of both batches with different histories after `m` layers. -/
noncomputable def affected (L : RoutedModel ρ S E K) (B B' : Finset ρ) (m : ℕ) : Finset ρ :=
  {r ∈ B ∩ B' | L.hist B m r ≠ L.hist B' m r}

theorem mem_affected [DecidableEq ρ] {L : RoutedModel ρ S E K} {B B' : Finset ρ} {m : ℕ} {r : ρ} :
    r ∈ L.affected B B' m ↔ (r ∈ B ∧ r ∈ B') ∧ L.hist B m r ≠ L.hist B' m r := by
  simp [affected]

omit [LinearOrder K] in
/-- Each slot asks at most one expert, so the requests of `A` to all experts are at most `|A| |S|`. -/
private theorem sum_requests_le [Fintype E] (L : RoutedModel ρ S E K) (m : ℕ) (A : Finset ρ)
    (H : ρ → List (S → Bool)) : ∑ e, #(L.requests m A H e) ≤ #A * Fintype.card S := by
  classical
  rw [← card_biUnion]
  · calc _ ≤ #(A ×ˢ (univ : Finset S)) := by
          apply card_le_card
          intro p hp
          simp only [mem_biUnion, requests, mem_filter] at hp
          obtain ⟨_, _, hp, _⟩ := hp
          exact hp
      _ = _ := by rw [card_product, card_univ]
  · intro e _ e' _ hne
    refine disjoint_left.2 fun p hp hp' => hne ?_
    simp only [requests, mem_filter] at hp hp'
    exact Option.some.inj (hp.2.symm.trans hp'.2)

/-- **Layer step.** Let `H` and `H'` be the histories before layer `m` with the batches `B` and `B'`, and let `a` records of both batches have
different histories. Then at most `(2 a + |B \ B'| + |B' \ B|) |S|` records with equal histories get different served bits in this layer. -/
theorem card_newly_affected_le [Fintype E] [DecidableEq ρ] (L : RoutedModel ρ S E K) (m : ℕ) (B B' : Finset ρ)
    (H H' : ρ → List (S → Bool)) [DecidablePred fun r => H r ≠ H' r]
    [DecidablePred fun r => H r = H' r ∧ L.bit m B H r ≠ L.bit m B' H' r] :
    #{r ∈ B ∩ B' | H r = H' r ∧ L.bit m B H r ≠ L.bit m B' H' r} ≤
      (2 * #{r ∈ B ∩ B' | H r ≠ H' r} + #(B \ B') + #(B' \ B)) * Fintype.card S := by
  classical
  set A := {r ∈ B ∩ B' | H r ≠ H' r} with hA
  set G := {r ∈ B ∩ B' | H r = H' r} with hG
  set X := A ∪ B \ B'
  set X' := A ∪ B' \ B
  have hreq : ∀ e, L.requests m B H e = L.requests m G H e ∪ L.requests m X H e := by
    intro e; ext p
    simp only [requests, mem_filter, mem_product, mem_union, mem_univ, and_true, hG, hA, X, mem_inter, mem_sdiff]
    tauto
  have hreq' : ∀ e, L.requests m B' H' e = L.requests m G H e ∪ L.requests m X' H' e := by
    intro e; ext p
    simp only [requests, mem_filter, mem_product, mem_union, mem_univ, and_true, hG, hA, X', mem_inter, mem_sdiff]
    by_cases h : H p.1 = H' p.1
    · rw [h]; tauto
    · tauto
  let W : E → Finset (ρ × S) := fun e =>
    {u ∈ L.requests m G H e | ¬ (Served (L.keyAt m H) (L.cap m e) (L.requests m G H e ∪ L.requests m X H e) u ↔
      Served (L.keyAt m H') (L.cap m e) (L.requests m G H e ∪ L.requests m X' H' e) u)}
  have hW : ∀ e, #(W e) ≤ #(L.requests m X H e) + #(L.requests m X' H' e) := by
    intro e
    apply card_served_ne_le
    · intro u hu
      simp only [requests, hG, mem_filter, mem_product] at hu
      simp only [keyAt, hu.1.1.2]
    · intro u _ v _ h
      have := L.key_inj _ _ _ _ _ _ _ h
      exact Prod.ext this.1 this.2
  have hsub : {r ∈ B ∩ B' | H r = H' r ∧ L.bit m B H r ≠ L.bit m B' H' r} ⊆ (univ.biUnion W).image Prod.fst := by
    intro r hr
    simp only [mem_filter] at hr
    obtain ⟨hrB, hrH, hne⟩ := hr
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
    have hrG : r ∈ G := by simp only [hG, mem_filter]; exact ⟨hrB, hrH⟩
    simp only [bit, ne_eq, decide_eq_decide, ← hrH] at hs
    cases hroute : L.route m r (H r) s with
    | none => simp [hroute] at hs
    | some e =>
      simp only [hroute, Option.some.injEq, exists_eq_left'] at hs
      rw [hreq e, hreq' e] at hs
      refine mem_image.2 ⟨(r, s), mem_biUnion.2 ⟨e, mem_univ _, ?_⟩, rfl⟩
      simp only [W, mem_filter]
      exact ⟨by simp [requests, hrG, hroute], hs⟩
  have hX : #X ≤ #A + #(B \ B') := card_union_le _ _
  have hX' : #X' ≤ #A + #(B' \ B) := card_union_le _ _
  calc _ ≤ #((univ.biUnion W).image Prod.fst) := card_le_card hsub
    _ ≤ #(univ.biUnion W) := card_image_le
    _ ≤ ∑ e, #(W e) := card_biUnion_le
    _ ≤ ∑ e, (#(L.requests m X H e) + #(L.requests m X' H' e)) := sum_le_sum fun e _ => hW e
    _ ≤ #X * Fintype.card S + #X' * Fintype.card S := by
        rw [sum_add_distrib]; exact add_le_add (L.sum_requests_le _ _ _) (L.sum_requests_le _ _ _)
    _ ≤ (#A + #(B \ B')) * Fintype.card S + (#A + #(B' \ B)) * Fintype.card S := by gcongr
    _ = _ := by ring

/-- The layer step for the number of affected records: `a_{m+1} ≤ a_m + (2 a_m + |B \ B'| + |B' \ B|) |S|`. -/
theorem card_affected_succ_le [Fintype E] [DecidableEq ρ] (L : RoutedModel ρ S E K) (B B' : Finset ρ) (m : ℕ) :
    #(L.affected B B' (m + 1)) ≤ #(L.affected B B' m) +
      (2 * #(L.affected B B' m) + #(B \ B') + #(B' \ B)) * Fintype.card S := by
  classical
  have hA : L.affected B B' m = {r ∈ B ∩ B' | L.hist B m r ≠ L.hist B' m r} := by
    ext r; simp [mem_affected]
  have h := L.card_newly_affected_le m B B' (L.hist B m) (L.hist B' m)
  rw [← hA] at h
  refine le_trans (le_trans (card_le_card ?_) (card_union_le _ _)) (Nat.add_le_add_left h _)
  intro r hr
  rw [mem_affected] at hr
  rw [mem_union, mem_affected, mem_filter, mem_inter]
  by_cases he : L.hist B m r = L.hist B' m r
  · refine Or.inr ⟨hr.1, he, fun hb => hr.2 ?_⟩
    rw [hist_succ, hist_succ, hb, he]
  · exact Or.inl ⟨hr.1, he⟩

/-- **Recursion.** Let `d = |B \ B'| + |B' \ B|`. After `M` layers the number `a` of affected records satisfies
`2 a + d ≤ d (2 |S| + 1)^M`. -/
theorem two_mul_card_affected_le [Fintype E] [DecidableEq ρ] (L : RoutedModel ρ S E K) (B B' : Finset ρ) (M : ℕ) :
    2 * #(L.affected B B' M) + (#(B \ B') + #(B' \ B)) ≤
      (#(B \ B') + #(B' \ B)) * (2 * Fintype.card S + 1) ^ M := by
  induction M with
  | zero =>
    have : L.affected B B' 0 = ∅ := by ext r; simp [mem_affected]
    simp [this]
  | succ M ih =>
    have h := L.card_affected_succ_le B B' M
    calc _ ≤ (2 * #(L.affected B B' M) + (#(B \ B') + #(B' \ B))) * (2 * Fintype.card S + 1) := by nlinarith
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; gcongr


/-- **Recursion for one added record.** After `M` layers the number `a` of affected old records satisfies `2 a + 1 ≤ (2 k T + 1)^M`. -/
theorem two_mul_card_affected_insert_le [Fintype E] [DecidableEq ρ] {T k : ℕ} (L : RoutedModel ρ (Fin T × Fin k) E K)
    {B : Finset ρ} {z : ρ} (hz : z ∉ B) (M : ℕ) :
    2 * #(L.affected B (insert z B) M) + 1 ≤ (2 * k * T + 1) ^ M := by
  have h := L.two_mul_card_affected_le B (insert z B) M
  have h2 : B \ insert z B = ∅ := sdiff_eq_empty_iff_subset.2 (subset_insert _ _)
  have h3 : #(insert z B \ B) = 1 := by rw [insert_sdiff_of_notMem _ hz, sdiff_self]; simp
  have h4 : 2 * Fintype.card (Fin T × Fin k) + 1 = 2 * k * T + 1 := by simp; ring
  rwa [h2, h3, h4, card_empty, zero_add, one_mul] at h

/-! ## The clipped sum -/

section Sum

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum of the clipped gradients of one step with the batch `B`, after `M` routed layers. The raw gradient `grad r h` is any function of the
own record `r` and of its own history `h`. -/
noncomputable def clippedSum (L : RoutedModel ρ S E K) (M : ℕ) (C : ℝ) (grad : ρ → List (S → Bool) → V)
    (B : Finset ρ) : V :=
  ∑ r ∈ B, clip C (grad r (L.hist B M r))

/-- The change of the clipped sum is at most `C (2 a + |B \ B'| + |B' \ B|)`, where `a` is the number of affected records. -/
theorem norm_clippedSum_sub_le_affected [DecidableEq ρ] (L : RoutedModel ρ S E K) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (grad : ρ → List (S → Bool) → V) (B B' : Finset ρ) :
    ‖L.clippedSum M C grad B' - L.clippedSum M C grad B‖ ≤
      C * (2 * #(L.affected B B' M) + (#(B \ B') + #(B' \ B)) : ℕ) := by
  set f : ρ → V := fun r => clip C (grad r (L.hist B M r)) with hf
  set f' : ρ → V := fun r => clip C (grad r (L.hist B' M r)) with hf'
  have e1 : L.clippedSum M C grad B = ∑ r ∈ B \ B', f r + ∑ r ∈ B ∩ B', f r := by
    rw [add_comm, sum_inter_add_sum_sdiff]; rfl
  have e2 : L.clippedSum M C grad B' = ∑ r ∈ B' \ B, f' r + ∑ r ∈ B ∩ B', f' r := by
    rw [add_comm, inter_comm, sum_inter_add_sum_sdiff]; rfl
  have e3 : ∑ r ∈ B ∩ B', f' r - ∑ r ∈ B ∩ B', f r = ∑ r ∈ L.affected B B' M, (f' r - f r) := by
    rw [← sum_sub_distrib]
    symm
    apply sum_subset
    · intro r hr; rw [mem_affected] at hr; exact mem_inter.2 hr.1
    · intro r hr hn
      rw [mem_affected, not_and, not_not] at hn
      simp only [hf, hf', hn (mem_inter.1 hr), sub_self]
  have b1 : ‖∑ r ∈ B \ B', f r‖ ≤ #(B \ B') * C := by
    simpa using norm_sum_le_of_le (B \ B') (fun r _ => norm_clip_le hC (grad r (L.hist B M r)))
  have b2 : ‖∑ r ∈ B' \ B, f' r‖ ≤ #(B' \ B) * C := by
    simpa using norm_sum_le_of_le (B' \ B) (fun r _ => norm_clip_le hC (grad r (L.hist B' M r)))
  have b3 : ‖∑ r ∈ L.affected B B' M, (f' r - f r)‖ ≤ #(L.affected B B' M) * (2 * C) := by
    simpa using norm_sum_le_of_le (L.affected B B' M)
      (fun r _ => norm_clip_sub_clip_le_two hC (grad r (L.hist B' M r)) (grad r (L.hist B M r)))
  have e4 : L.clippedSum M C grad B' - L.clippedSum M C grad B =
      ∑ r ∈ B' \ B, f' r - ∑ r ∈ B \ B', f r + ∑ r ∈ L.affected B B' M, (f' r - f r) := by
    rw [← e3, e1, e2]; abel
  rw [e4]
  calc _ ≤ ‖∑ r ∈ B' \ B, f' r‖ + ‖∑ r ∈ B \ B', f r‖ + ‖∑ r ∈ L.affected B B' M, (f' r - f r)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ #(B' \ B) * C + #(B \ B') * C + #(L.affected B B' M) * (2 * C) := by gcongr
    _ = _ := by push_cast; ring

/-- **Sensitivity for two batches.** Let `d = |B \ B'| + |B' \ B|`. The clipped sum changes by at most
`C min(2 |B ∩ B'| + d, d (2 |S| + 1)^M)`. -/
theorem norm_clippedSum_sub_le [Fintype E] [DecidableEq ρ] (L : RoutedModel ρ S E K) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (grad : ρ → List (S → Bool) → V) (B B' : Finset ρ) :
    ‖L.clippedSum M C grad B' - L.clippedSum M C grad B‖ ≤
      C * (min (2 * #(B ∩ B') + (#(B \ B') + #(B' \ B)))
        ((#(B \ B') + #(B' \ B)) * (2 * Fintype.card S + 1) ^ M) : ℕ) := by
  refine (L.norm_clippedSum_sub_le_affected M hC grad B B').trans ?_
  gcongr
  refine le_min ?_ (L.two_mul_card_affected_le B B' M)
  gcongr
  intro r hr
  rw [mem_affected] at hr
  exact mem_inter.2 hr.1

/-- **One added record.** A batch `B` of `n` records gets one new record `z`. Each record has at most `T` tokens, and each token asks at most
`k` experts in each of the `M` layers. Then the clipped sum changes by at most `C min(2 n + 1, (2 k T + 1)^M)`. -/
theorem norm_clippedSum_insert_sub_le [Fintype E] [DecidableEq ρ] {T k : ℕ} (L : RoutedModel ρ (Fin T × Fin k) E K) (M : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (grad : ρ → List (Fin T × Fin k → Bool) → V) {B : Finset ρ} {z : ρ} (hz : z ∉ B) :
    ‖L.clippedSum M C grad (insert z B) - L.clippedSum M C grad B‖ ≤
      C * (min (2 * #B + 1) ((2 * k * T + 1) ^ M) : ℕ) := by
  have h := L.norm_clippedSum_sub_le M hC grad B (insert z B)
  have h1 : B ∩ insert z B = B := inter_eq_left.2 (subset_insert _ _)
  have h2 : B \ insert z B = ∅ := sdiff_eq_empty_iff_subset.2 (subset_insert _ _)
  have h3 : #(insert z B \ B) = 1 := by rw [insert_sdiff_of_notMem _ hz, sdiff_self]; simp
  have h4 : 2 * Fintype.card (Fin T × Fin k) + 1 = 2 * k * T + 1 := by simp; ring
  rwa [h1, h2, h3, h4, card_empty, zero_add, one_mul] at h

/-- **One replaced record.** The two batches have `n` common records and one different record each. Then the clipped sum changes by at most
`2 C min(n + 1, (2 k T + 1)^M)`. -/
theorem norm_clippedSum_replace_sub_le [Fintype E] [DecidableEq ρ] {T k : ℕ} (L : RoutedModel ρ (Fin T × Fin k) E K) (M : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (grad : ρ → List (Fin T × Fin k → Bool) → V) {B : Finset ρ} {y z : ρ} (hy : y ∉ B) (hz : z ∉ B)
    (hyz : y ≠ z) :
    ‖L.clippedSum M C grad (insert z B) - L.clippedSum M C grad (insert y B)‖ ≤
      2 * C * (min (#B + 1) ((2 * k * T + 1) ^ M) : ℕ) := by
  have h := L.norm_clippedSum_sub_le M hC grad (insert y B) (insert z B)
  have h1 : insert y B ∩ insert z B = B := by
    ext r; simp only [mem_inter, mem_insert]; constructor
    · rintro ⟨rfl | h, rfl | h'⟩ <;> first | exact absurd rfl hyz | assumption
    · tauto
  have h2 : insert y B \ insert z B = {y} := by
    ext r; simp only [mem_sdiff, mem_insert, mem_singleton]; constructor
    · tauto
    · rintro rfl; tauto
  have h3 : insert z B \ insert y B = {z} := by
    ext r; simp only [mem_sdiff, mem_insert, mem_singleton]; constructor
    · tauto
    · rintro rfl; exact ⟨Or.inl rfl, by rintro (h | h); exacts [hyz h.symm, hz h]⟩
  have h4 : 2 * Fintype.card (Fin T × Fin k) + 1 = 2 * k * T + 1 := by simp; ring
  rw [h1, h2, h3, h4, card_singleton, card_singleton] at h
  refine h.trans (le_of_eq ?_)
  rw [show 2 * #B + (1 + 1) = 2 * (#B + 1) by ring, show 1 + 1 = 2 from rfl, Nat.mul_min_mul_left]
  push_cast; ring

end Sum

/-! ## The repair -/

section Repair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fintype S] [LinearOrder K] in
/-- **The repair, abstract form.** The state of each record is a function `st r` of the own record only. Then one added record changes the
clipped sum by at most `C`. -/
theorem norm_ownState_insert_sub_le [DecidableEq ρ] {St : Type*} (st : ρ → St) {C : ℝ} (hC : 0 ≤ C) (grad : ρ → St → V)
    {B : Finset ρ} {z : ρ} (hz : z ∉ B) :
    ‖∑ r ∈ insert z B, clip C (grad r (st r)) - ∑ r ∈ B, clip C (grad r (st r))‖ ≤ C := by
  rw [sum_insert hz, add_sub_cancel_right]
  exact norm_clip_le hC _

/-- The clipped sum if the capacity is counted for each record alone: the history of `r` is the history in the batch `{r}`. -/
noncomputable def perRecordSum (L : RoutedModel ρ S E K) (M : ℕ) (C : ℝ) (grad : ρ → List (S → Bool) → V)
    (B : Finset ρ) : V :=
  ∑ r ∈ B, clip C (grad r (L.hist {r} M r))

/-- **Capacity for each record.** One added record changes the clipped sum by at most `C`, for each number of layers. -/
theorem norm_perRecordSum_insert_sub_le [DecidableEq ρ] (L : RoutedModel ρ S E K) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (grad : ρ → List (S → Bool) → V) {B : Finset ρ} {z : ρ} (hz : z ∉ B) :
    ‖L.perRecordSum M C grad (insert z B) - L.perRecordSum M C grad B‖ ≤ C :=
  norm_ownState_insert_sub_le (fun r => L.hist {r} M r) hC grad hz

/-- If no capacity is reached, the history of a record is the same as in the batch `{r}`. -/
theorem hist_eq_singleton (L : RoutedModel ρ S E K) {B : Finset ρ} (hcap : ∀ m e, #B * Fintype.card S ≤ L.cap m e)
    (m : ℕ) {r : ρ} (hr : r ∈ B) : L.hist B m r = L.hist {r} m r := by
  classical
  have key : ∀ (B : Finset ρ), (∀ m e, #B * Fintype.card S ≤ L.cap m e) → r ∈ B → ∀ m H s e,
      L.route m r (H r) s = some e → Served (L.keyAt m H) (L.cap m e) (L.requests m B H e) (r, s) := by
    intro B hB hr m H s e he
    refine lt_of_lt_of_le (card_lt_card (t := B ×ˢ (univ : Finset S)) ?_) (by simpa using hB m e)
    rw [ssubset_iff_of_subset]
    · exact ⟨(r, s), by simp [hr], by simp⟩
    · intro p hp
      simp only [requests, mem_filter] at hp
      exact hp.1.1
  have h1 : ∀ m e, #({r} : Finset ρ) * Fintype.card S ≤ L.cap m e := fun m e =>
    le_trans (Nat.mul_le_mul_right _ (by rw [card_singleton]; exact card_pos.2 ⟨r, hr⟩)) (hcap m e)
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hist_succ, hist_succ]
    refine congrArg₂ _ (funext fun s => ?_) ih
    simp only [bit, decide_eq_decide]
    refine exists_congr fun e => ?_
    constructor
    · rintro ⟨he, _⟩
      rw [ih] at he
      exact ⟨he, key _ h1 (mem_singleton_self r) _ _ _ _ he⟩
    · rintro ⟨he, _⟩
      rw [← ih] at he
      exact ⟨he, key _ hcap hr _ _ _ _ he⟩

/-- **No capacity.** If each capacity is at least the number of slots of the larger batch, one added record changes the clipped sum by at
most `C`. -/
theorem norm_clippedSum_insert_sub_le_of_cap [DecidableEq ρ] (L : RoutedModel ρ S E K) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (grad : ρ → List (S → Bool) → V) {B : Finset ρ} {z : ρ} (hz : z ∉ B)
    (hcap : ∀ m e, (#B + 1) * Fintype.card S ≤ L.cap m e) :
    ‖L.clippedSum M C grad (insert z B) - L.clippedSum M C grad B‖ ≤ C := by
  have e1 : L.clippedSum M C grad (insert z B) = L.perRecordSum M C grad (insert z B) :=
    sum_congr rfl fun r hr => by
      rw [L.hist_eq_singleton (fun m e => by rw [card_insert_of_notMem hz]; exact hcap m e) M hr]
  have e2 : L.clippedSum M C grad B = L.perRecordSum M C grad B :=
    sum_congr rfl fun r hr => by
      rw [L.hist_eq_singleton (fun m e => (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (hcap m e)) M hr]
  rw [e1, e2]
  exact L.norm_perRecordSum_insert_sub_le M hC grad hz

end Repair


end RoutedModel

/-! ## A routing that attains the bound -/

/-- The numbers `a_0 = 0`, `a_{m+1} = a_m + (2 a_m + 1) q` of the recursion for one added record. -/
def cascade (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cascade q m + (2 * cascade q m + 1) * q

/-- The closed form of the recursion. -/
theorem two_mul_cascade_add_one (q m : ℕ) : 2 * cascade q m + 1 = (2 * q + 1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ← ih, cascade]; ring

private theorem cascade_le_succ (q m : ℕ) : cascade q m ≤ cascade q (m + 1) := Nat.le_add_right _ _

namespace RoutedModel

/-- Each token asks exactly `k` different experts, in each layer. -/
def AsksDistinct {ρ E K : Type*} {T k : ℕ} (L : RoutedModel ρ (Fin T × Fin k) E K) : Prop :=
  ∀ m r h t, (∀ c, L.route m r h (t, c) ≠ none) ∧ Function.Injective fun c => L.route m r h (t, c)

end RoutedModel

section Attained

variable {T k N : ℕ}

/-- The keys of the example: first the number of the record, then the token, then the choice. -/
abbrev SlotOrder (T k : ℕ) : Type := ℕ ×ₗ (Fin T ×ₗ Fin k)

/-- A model with the capacity `T` at each expert and the priority order `SlotOrder`. -/
def orderedModel (R : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k) :
    RoutedModel ℕ (Fin T × Fin k) (Fin N × Fin k) (SlotOrder T k) where
  route m r h s := some (R m r h s)
  key _ r _ s := toLex (r, toLex s)
  cap _ _ := T
  key_inj := by
    intro m r h s r' h' s' he
    have h1 := toLex.injective he
    simp only [Prod.mk.injEq] at h1
    exact ⟨h1.1, toLex.injective h1.2⟩

/-- The served bit in an ordered model. -/
private theorem bit_eq_true_iff (R : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k) (m : ℕ)
    (B : Finset ℕ) (H : ℕ → List (Fin T × Fin k → Bool)) (r : ℕ) (s : Fin T × Fin k) :
    (orderedModel R).bit m B H r s = true ↔
      #{p ∈ B ×ˢ (univ : Finset (Fin T × Fin k)) | R m p.1 (H p.1) p.2 = R m r (H r) s ∧
        toLex (p.1, toLex p.2) < toLex (r, toLex s)} < T := by
  simp only [RoutedModel.bit, orderedModel, Option.some.injEq, exists_eq_left', decide_eq_true_eq, Served,
    RoutedModel.requests, RoutedModel.keyAt, filter_filter]

/-- The histories before layer `m` do not depend on the routes in layer `m` and later. -/
private theorem hist_congr {R R' : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k} (B : Finset ℕ)
    (m : ℕ) (h : ∀ i < m, R i = R' i) : (orderedModel R).hist B m = (orderedModel R').hist B m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih := ih fun i hi => h i (by omega)
    funext r
    rw [RoutedModel.hist_succ, RoutedModel.hist_succ, ih]
    refine congrArg₂ _ ?_ rfl
    funext s
    rw [Bool.eq_iff_iff, bit_eq_true_iff, bit_eq_true_iff, h m (by omega)]

/-- The route of the example in one layer. The records `r ≤ a` are affected; `new` says that the record has the history of the larger batch.
The next `(2 a + 1) k T` records send one request each to the experts of the affected records. -/
private def attRoute (hT : 0 < T) (hk : 0 < k) (hN : 0 < N) (a r : ℕ) (new : Prop) [Decidable new] (s : Fin T × Fin k) :
    Fin N × Fin k :=
  if r ≤ a then (⟨(if new then 2 * r else 2 * r - 1) % N, Nat.mod_lt _ hN⟩, s.2)
  else if s = (⟨0, hT⟩, ⟨0, hk⟩) ∧ r - (a + 1) < (2 * a + 1) * k * T then
    (⟨((r - (a + 1)) / T / k) % N, Nat.mod_lt _ hN⟩, ⟨(r - (a + 1)) / T % k, Nat.mod_lt _ hk⟩)
  else (⟨(2 * a + 1) % N, Nat.mod_lt _ hN⟩, s.2)

private theorem block_lt {a i : ℕ} (hi : i < (2 * a + 1) * k * T) : i / T / k < 2 * a + 1 := by
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; nlinarith)

private theorem attRoute_injective (hT : 0 < T) (hk : 0 < k) (hN : 0 < N) {a : ℕ} (haN : 2 * a + 2 ≤ N) (r : ℕ)
    (new : Prop) [Decidable new] (t : Fin T) : Function.Injective fun c => attRoute hT hk hN a r new (t, c) := by
  intro c c' h
  have hb := @block_lt T k a (r - (a + 1))
  by_cases h1 : r ≤ a
  · simp only [attRoute, h1, ite_true] at h
    exact (Prod.mk.inj h).2
  simp only [attRoute, h1, ite_false] at h
  by_cases h2 : (t, c) = (⟨0, hT⟩, ⟨0, hk⟩) ∧ r - (a + 1) < (2 * a + 1) * k * T <;>
    by_cases h3 : (t, c') = (⟨0, hT⟩, ⟨0, hk⟩) ∧ r - (a + 1) < (2 * a + 1) * k * T
  · exact (Prod.mk.inj h2.1).2.trans (Prod.mk.inj h3.1).2.symm
  · rw [ite_eq_left h2, ite_eq_right h3] at h
    have h4 := congrArg Fin.val (Prod.mk.inj h).1
    have h5 := hb h2.2
    simp only at h4
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    omega
  · rw [ite_eq_right h2, ite_eq_left h3] at h
    have h4 := congrArg Fin.val (Prod.mk.inj h).1
    have h5 := hb h3.2
    simp only at h4
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    omega
  · rw [ite_eq_right h2, ite_eq_right h3] at h
    exact (Prod.mk.inj h).2

/-- One layer of the example: the first `(2 a + 1) k T` records after the affected ones get different bits. -/
private theorem bit_ne (hT : 0 < T) (hk : 0 < k) (hN : 0 < N) {a : ℕ} (haN : 2 * a + 2 ≤ N) {n : ℕ}
    (R : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k) (m : ℕ)
    (H H' : ℕ → List (Fin T × Fin k → Bool))
    (h0 : ∀ r ∈ Icc 1 n, ∀ s, R m r (H r) s = attRoute hT hk hN a r False s)
    (h1 : ∀ r ∈ insert 0 (Icc 1 n), ∀ s, R m r (H' r) s = attRoute hT hk hN a r True s)
    {r : ℕ} (hr : r ∈ Icc 1 n) (har : a < r) (hra : r - (a + 1) < (2 * a + 1) * k * T) :
    (orderedModel R).bit m (Icc 1 n) H r ≠ (orderedModel R).bit m (insert 0 (Icc 1 n)) H' r := by
  classical
  set i := r - (a + 1) with hi
  set s0 : Fin T × Fin k := (⟨0, hT⟩, ⟨0, hk⟩) with hs0
  have hblk := block_lt hra
  set c := i / T / k with hc
  -- the expert of the request
  have hexp : ∀ new : Prop, ∀ [Decidable new], attRoute hT hk hN a r new s0 =
      (⟨c % N, Nat.mod_lt _ hN⟩, ⟨i / T % k, Nat.mod_lt _ hk⟩) := by
    intro new _
    rw [attRoute, ite_eq_right (by omega), ite_eq_left ⟨rfl, hra⟩]
  -- an affected record that sends all tokens to the block `c` fills the expert
  have hfull : ∀ (B : Finset ℕ) (G : ℕ → List (Fin T × Fin k → Bool)) (j : ℕ), j ∈ B → j < r →
      (∀ s, R m j (G j) s = (⟨c % N, Nat.mod_lt _ hN⟩, s.2)) →
      R m r (G r) s0 = (⟨c % N, Nat.mod_lt _ hN⟩, ⟨i / T % k, Nat.mod_lt _ hk⟩) →
      (orderedModel R).bit m B G r s0 = false := by
    intro B G j hj hjr hs hr0
    rw [← Bool.not_eq_true, bit_eq_true_iff, not_lt]
    calc T = #(univ : Finset (Fin T)) := by simp
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun t => (j, (t, ⟨i / T % k, Nat.mod_lt _ hk⟩)))
        · intro t _
          simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, and_true]
          exact ⟨hj, by rw [hs, hr0], Prod.Lex.toLex_lt_toLex.2 (Or.inl hjr)⟩
        · intro t _ t' _ h
          simpa using h
  -- without such a record, fewer than `T` requests are earlier
  have hfree : ∀ (B : Finset ℕ) (G : ℕ → List (Fin T × Fin k → Bool)) (new : Prop) [Decidable new],
      (∀ j ∈ B, ∀ s, R m j (G j) s = attRoute hT hk hN a j new s) → r ∈ B →
      (∀ j ∈ B, j ≤ a → (if new then 2 * j else 2 * j - 1) ≠ c) →
      (orderedModel R).bit m B G r s0 = true := by
    intro B G new _ hs hrB hj
    rw [bit_eq_true_iff]
    calc _ ≤ #((Ico (r - i % T) r).image fun j => (j, s0)) := by
          apply card_le_card
          rintro ⟨j, s⟩ hp
          simp only [mem_filter, mem_product, mem_univ, and_true] at hp
          obtain ⟨hjB, he, hlt⟩ := hp
          rw [hs j hjB, hs r hrB, hexp, attRoute] at he
          have hcN : c % N = c := Nat.mod_eq_of_lt (by omega)
          split_ifs at he with g1 g2 g2
          all_goals have he1 := congrArg Fin.val (Prod.mk.inj he).1
          all_goals simp only [hcN] at he1
          · rw [Nat.mod_eq_of_lt (by omega)] at he1
            exact absurd he1 (by simpa [*] using hj j hjB g1)
          · rw [Nat.mod_eq_of_lt (by omega)] at he1
            exact absurd he1 (by simpa [*] using hj j hjB g1)
          · have hb := block_lt g2.2
            rw [Nat.mod_eq_of_lt (by omega)] at he1
            have he2 := congrArg Fin.val (Prod.mk.inj he).2
            simp only at he2
            have hdiv : (j - (a + 1)) / T = i / T := by
              rw [← Nat.div_add_mod ((j - (a + 1)) / T) k, ← Nat.div_add_mod (i / T) k, he1, he2]
            have hjr : j < r := by
              rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨_, h⟩
              · exact h
              · rw [g2.1] at h; exact absurd h (lt_irrefl _)
            rw [mem_image]
            refine ⟨j, ?_, by rw [g2.1]⟩
            rw [mem_Ico]
            have d1 := Nat.div_add_mod (j - (a + 1)) T
            have d2 := Nat.div_add_mod i T
            rw [hdiv] at d1
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at he1
            omega
      _ ≤ #(Ico (r - i % T) r) := card_image_le
      _ < T := by
          rw [Nat.card_Ico]
          have := Nat.mod_lt i hT
          omega
  have hr' : r ∈ insert 0 (Icc 1 n) := mem_insert_of_mem hr
  rw [mem_Icc] at hr
  intro heq
  have heq := congrFun heq s0
  rcases Nat.even_or_odd' c with ⟨j, hj | hj⟩
  · -- the block of the record `j` in the larger batch
    rw [hfree _ H False h0 (mem_Icc.2 hr) (by
        intro l hl _; rw [mem_Icc] at hl; simp only [ite_false]; omega),
      hfull _ H' j (by rw [mem_insert, mem_Icc]; omega) (by omega) (by
        intro s; rw [h1 j (by rw [mem_insert, mem_Icc]; omega), attRoute, ite_eq_left (by omega)]; simp [hj])
        (by rw [h1 r hr', hexp])] at heq
    exact absurd heq (by simp)
  · -- the block of the record `j + 1` in the smaller batch
    rw [hfree _ H' True h1 hr' (by intro l hl _; simp only [ite_true]; omega),
      hfull _ H (j + 1) (by rw [mem_Icc]; omega) (by omega) (by
        intro s; rw [h0 (j + 1) (by rw [mem_Icc]; omega), attRoute, ite_eq_left (by omega)]
        simp [hj, show 2 * (j + 1) - 1 = 2 * j + 1 by omega])
        (by rw [h0 r (mem_Icc.2 hr), hexp])] at heq
    exact absurd heq (by simp)

/-- **The example.** The old records are `1, …, n` and the new record is `0`. Each expert has the capacity `T`, there are `N k` experts with
`N ≥ 2 (a_{M-1} + 1)`, and each token asks `k` different experts. Then the first `min(n, a_M)` old records are affected. -/
theorem exists_affected (hT : 0 < T) (hk : 0 < k) (n M : ℕ) (hN : 2 * cascade (k * T) (M - 1) + 2 ≤ N) :
    ∃ R : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k,
      (orderedModel R).AsksDistinct ∧
      ∀ r ∈ Icc 1 n, r ≤ cascade (k * T) M → r ∈ (orderedModel R).affected (Icc 1 n) (insert 0 (Icc 1 n)) M := by
  classical
  have hN0 : 0 < N := by omega
  induction M with
  | zero =>
    refine ⟨fun _ _ _ s => (⟨0, hN0⟩, s.2), ?_, ?_⟩
    · intro m r h t
      refine ⟨fun c => by simp [orderedModel], fun c c' h => ?_⟩
      simpa [orderedModel] using h
    · intro r hr h0
      rw [mem_Icc] at hr
      simp only [cascade] at h0
      omega
  | succ M ih =>
    rw [Nat.add_sub_cancel] at hN
    have hM : cascade (k * T) (M - 1) ≤ cascade (k * T) M := by
      cases M with
      | zero => exact le_rfl
      | succ M => exact cascade_le_succ _ _
    obtain ⟨R, hR, haff⟩ := ih (by omega)
    set a := cascade (k * T) M with ha
    set B := Icc 1 n with hB
    set H := (orderedModel R).hist B M with hH
    set H' := (orderedModel R).hist (insert 0 B) M with hH'
    let R' : ℕ → ℕ → List (Fin T × Fin k → Bool) → Fin T × Fin k → Fin N × Fin k := fun m r h s =>
      if m = M then attRoute hT hk hN0 a r (h = H' r) s else R m r h s
    have hRR : ∀ i < M, R i = R' i := by
      intro i hi; funext r h s; simp only [R']; rw [ite_eq_right (by omega)]
    have e1 : (orderedModel R').hist B M = H := (hist_congr B M hRR).symm
    have e2 : (orderedModel R').hist (insert 0 B) M = H' := (hist_congr (insert 0 B) M hRR).symm
    refine ⟨R', ?_, ?_⟩
    · intro m r h t
      refine ⟨fun c => by simp [orderedModel], ?_⟩
      by_cases hm : m = M
      · intro c c' hcc
        apply attRoute_injective hT hk hN0 hN r (h = H' r) t
        simpa [orderedModel, R', hm] using hcc
      · intro c c' hcc
        apply (hR m r h t).2
        simpa [orderedModel, R', hm] using hcc
    · intro r hr hra
      rw [RoutedModel.mem_affected, RoutedModel.hist_succ, RoutedModel.hist_succ, e1, e2]
      refine ⟨⟨hr, mem_insert_of_mem hr⟩, fun heq => ?_⟩
      obtain ⟨hbit, hhist⟩ := List.cons.inj heq
      by_cases hle : r ≤ a
      · have := haff r hr hle
        rw [RoutedModel.mem_affected] at this
        exact this.2 hhist
      · refine bit_ne hT hk hN0 hN R' M H H' ?_ ?_ hr (by omega) ?_ hbit
        · intro j hj s
          simp only [R', ite_true]
          by_cases hja : j ≤ a
          · have := haff j hj hja
            rw [RoutedModel.mem_affected] at this
            have hne : H j ≠ H' j := this.2
            simp [attRoute, hne]
          · simp [attRoute, hja]
        · intro j _ s
          simp [R']
        · simp only [cascade, ← ha] at hra
          have : (2 * a + 1) * (k * T) = (2 * a + 1) * k * T := by ring
          omega

end Attained

/-! ## The exact value for one added record -/

section Exact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The largest change for one added record.** There are `n` old records with `T ≥ 1` tokens, `k ≥ 1` different experts for each token, `M`
layers and `N k` experts with `N ≥ (2 k T + 1)^(M - 1) + 1`. The set contains the change of the clipped sum for each routing, each common
capacity `κ` and each gradient function. Its greatest element is `C min(2 n + 1, (2 k T + 1)^M)`. The new record is `0`, the old
records are `1, …, n`. The routers and the gradients are free functions. In the example an affected record has opposite gradients in the two
batches. The theorem does not say that a trained network does this. -/
theorem isGreatest_change [Nontrivial V] {C : ℝ} (hC : 0 ≤ C) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) (n M : ℕ) {N : ℕ}
    (hN : (2 * k * T + 1) ^ (M - 1) + 1 ≤ N) :
    IsGreatest {x : ℝ | ∃ (L : RoutedModel ℕ (Fin T × Fin k) (Fin N × Fin k) (SlotOrder T k)) (κ : ℕ)
        (grad : ℕ → List (Fin T × Fin k → Bool) → V), L.AsksDistinct ∧ (∀ m e, L.cap m e = κ) ∧
        x = ‖L.clippedSum M C grad (insert 0 (Icc 1 n)) - L.clippedSum M C grad (Icc 1 n)‖}
      (C * (min (2 * n + 1) ((2 * k * T + 1) ^ M) : ℕ)) := by
  classical
  have hq : ∀ m, 2 * cascade (k * T) m + 1 = (2 * k * T + 1) ^ m := by
    intro m; rw [two_mul_cascade_add_one, mul_assoc]
  constructor
  · obtain ⟨R, hR, haff⟩ := exists_affected (N := N) hT hk n M (by have := hq (M - 1); omega)
    obtain ⟨v, hv⟩ := exists_norm_eq V hC
    set B := Icc 1 n with hB
    set L := orderedModel R
    set a := cascade (k * T) M with ha
    let grad : ℕ → List (Fin T × Fin k → Bool) → V := fun r h =>
      if r ≤ a then (if h = L.hist (insert 0 B) M r then -v else v) else 0
    refine ⟨L, T, grad, hR, fun _ _ => rfl, ?_⟩
    have cv : clip C v = v := clip_of_norm_le hv.le
    have cv' : clip C (-v) = -v := clip_of_norm_le (by rw [norm_neg, hv])
    have hcard : #{r ∈ B | r ≤ a} = min n a := by
      have : {r ∈ B | r ≤ a} = Icc 1 (min n a) := by
        ext r; simp only [hB, mem_filter, mem_Icc]; omega
      rw [this, Nat.card_Icc]; omega
    have s1 : L.clippedSum M C grad B = (min n a : ℕ) • v := by
      rw [RoutedModel.clippedSum, ← hcard, ← sum_const, sum_filter]
      refine sum_congr rfl fun r hr => ?_
      by_cases h : r ≤ a
      · have := haff r hr h
        rw [RoutedModel.mem_affected] at this
        simp only [grad, ite_eq_left h, ite_eq_right this.2, cv]
      · simp [grad, h]
    have s2 : L.clippedSum M C grad (insert 0 B) = -v + (min n a : ℕ) • (-v) := by
      rw [RoutedModel.clippedSum, sum_insert (by simp [hB]), ← hcard, ← sum_const, sum_filter]
      congr 1
      · simp [grad, cv']
      · refine sum_congr rfl fun r _ => ?_
        by_cases h : r ≤ a
        · simp [grad, h, cv']
        · simp [grad, h]
    have hmin : min (2 * n + 1) ((2 * k * T + 1) ^ M) = 2 * min n a + 1 := by
      rw [← hq M]; omega
    have s3 : -v + (min n a : ℕ) • (-v) - (min n a : ℕ) • v = -((2 * min n a + 1 : ℕ) • v) := by
      rw [add_smul, mul_smul, two_smul]; simp only [smul_neg, one_smul]; abel
    rw [s1, s2, s3, norm_neg, hmin, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hv, Real.norm_natCast, mul_comm]
  · rintro x ⟨L, κ, grad, _, _, rfl⟩
    simpa using L.norm_clippedSum_insert_sub_le M hC grad (B := Icc 1 n) (z := 0) (by simp)

end Exact

/-! ## Small cases -/

section Small

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One layer: the largest change is `C min(2 n + 1, 2 k T + 1)`, if there are `N k` experts with `N ≥ 2`. For `k = 1` and `n = T` this is
`(2 T + 1) C`. -/
theorem isGreatest_change_oneLayer [Nontrivial V] {C : ℝ} (hC : 0 ≤ C) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) (n : ℕ) {N : ℕ}
    (hN : 2 ≤ N) :
    IsGreatest {x : ℝ | ∃ (L : RoutedModel ℕ (Fin T × Fin k) (Fin N × Fin k) (SlotOrder T k)) (κ : ℕ)
        (grad : ℕ → List (Fin T × Fin k → Bool) → V), L.AsksDistinct ∧ (∀ m e, L.cap m e = κ) ∧
        x = ‖L.clippedSum 1 C grad (insert 0 (Icc 1 n)) - L.clippedSum 1 C grad (Icc 1 n)‖}
      (C * (min (2 * n + 1) (2 * k * T + 1) : ℕ)) := by
  simpa only [pow_one] using isGreatest_change (V := V) hC hT hk n 1 (N := N) (by simpa using hN)

/-- Two layers, four old records, one token for each record, one choice for each token, four experts: the largest change is `9 C`. -/
theorem isGreatest_change_twoLayers [Nontrivial V] {C : ℝ} (hC : 0 ≤ C) :
    IsGreatest {x : ℝ | ∃ (L : RoutedModel ℕ (Fin 1 × Fin 1) (Fin 4 × Fin 1) (SlotOrder 1 1)) (κ : ℕ)
        (grad : ℕ → List (Fin 1 × Fin 1 → Bool) → V), L.AsksDistinct ∧ (∀ m e, L.cap m e = κ) ∧
        x = ‖L.clippedSum 2 C grad (insert 0 (Icc 1 4)) - L.clippedSum 2 C grad (Icc 1 4)‖}
      (9 * C) := by
  have h := isGreatest_change (V := V) hC (T := 1) (k := 1) one_pos one_pos 4 2 (N := 4) (by norm_num)
  have e : C * (min (2 * 4 + 1) ((2 * 1 * 1 + 1) ^ 2) : ℕ) = 9 * C := by norm_num [mul_comm]
  rwa [e] at h

/-- The model of the smallest example: one expert with the capacity `1`. The record with the smaller number is served first. -/
def oneExpert : RoutedModel ℕ (Fin 1 × Fin 1) (Fin 1 × Fin 1) (SlotOrder 1 1) :=
  orderedModel fun _ _ _ _ => (0, 0)

/-- The raw gradient of the smallest example, in dimension 1: `C` for a served record `1`, and `-C` in the other cases. -/
noncomputable def oneExpertGrad (C : ℝ) (r : ℕ) (h : List (Fin 1 × Fin 1 → Bool)) : ℝ :=
  if r = 1 ∧ h = [fun _ => true] then C else -C

/-- **The smallest example.** One layer, one expert with the capacity `1`, one old record and one new record with one token each. The new
record takes the place of the old record. The clipped sum goes from `C` to `-2 C`, so it changes by `3 C`. -/
theorem abs_oneExpert_change {C : ℝ} (hC : 0 ≤ C) :
    oneExpert.clippedSum 1 C (oneExpertGrad C) {1} = C ∧
    oneExpert.clippedSum 1 C (oneExpertGrad C) {0, 1} = -2 * C ∧
    |oneExpert.clippedSum 1 C (oneExpertGrad C) {0, 1} - oneExpert.clippedSum 1 C (oneExpertGrad C) {1}| = 3 * C := by
  have b1 : oneExpert.hist {1} 1 1 = [fun _ => true] := by
    rw [RoutedModel.hist_succ, RoutedModel.hist_zero]
    refine congrArg₂ _ (funext fun s => ?_) rfl
    rw [oneExpert, bit_eq_true_iff, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨r, t⟩ hp ⟨_, h⟩
    simp only [mem_product, mem_singleton, mem_univ, and_true] at hp
    rw [hp, Subsingleton.elim t s] at h
    exact lt_irrefl _ h
  have b2 : oneExpert.hist {0, 1} 1 1 ≠ [fun _ => true] := by
    rw [RoutedModel.hist_succ, RoutedModel.hist_zero]
    intro h
    have h := congrFun (List.cons.inj h).1 (0, 0)
    rw [oneExpert, bit_eq_true_iff, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff] at h
    exact h (x := (0, (0, 0))) (by simp) ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl one_pos)⟩
  have c1 : clip C C = C := clip_of_norm_le (by rw [Real.norm_of_nonneg hC])
  have c2 : clip C (-C) = -C := clip_of_norm_le (by rw [norm_neg, Real.norm_of_nonneg hC])
  have s1 : oneExpert.clippedSum 1 C (oneExpertGrad C) {1} = C := by
    simp [RoutedModel.clippedSum, oneExpertGrad, b1, c1]
  have s2 : oneExpert.clippedSum 1 C (oneExpertGrad C) {0, 1} = -2 * C := by
    rw [RoutedModel.clippedSum, sum_pair (by norm_num)]
    simp only [oneExpertGrad, b2, and_false, zero_ne_one, false_and, ite_false, c2]
    ring
  refine ⟨s1, s2, ?_⟩
  rw [s1, s2, show -2 * C - C = -(3 * C) by ring, abs_neg, abs_of_nonneg (by positivity)]

end Small

/-! ## The load-balancing term -/

section Balance

variable {ρ ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The load vector `x` is in the simplex: the entries are nonnegative and have the sum `1`. -/
def IsLoad (x : EuclideanSpace ℝ ι) : Prop := (∀ e, 0 ≤ x e) ∧ ∑ e, x e = 1

/-- The separate release for the load-balancing term: the sum of the matrices `J r`, applied to the mean of the load vectors. -/
noncomputable def balanceRelease (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι) (B : Finset ρ) : V :=
  (∑ r ∈ B, J r) ((#B : ℝ)⁻¹ • ∑ r ∈ B, l r)

private theorem IsLoad.inner_mem {x y : EuclideanSpace ℝ ι} (hx : IsLoad x) (hy : IsLoad y) :
    0 ≤ inner ℝ x y ∧ inner ℝ x y ≤ 1 := by
  have hle : ∀ e, y e ≤ 1 := fun e => by
    rw [← hy.2]; exact single_le_sum (f := fun e => y e) (fun i _ => hy.1 i) (mem_univ e)
  have he : inner ℝ x y = ∑ e, x e * y e := by
    simp [PiLp.inner_apply, mul_comm]
  rw [he]
  refine ⟨sum_nonneg fun e _ => mul_nonneg (hx.1 e) (hy.1 e), ?_⟩
  rw [← hx.2]
  exact sum_le_sum fun e _ => mul_le_of_le_one_right (hx.1 e) (hle e)

/-- The bound for two load vectors, without calculus. -/
private theorem load_norms_le {x y : EuclideanSpace ℝ ι} (hx : IsLoad x) (hy : IsLoad y) {n : ℝ} (hn : 1 ≤ n) :
    n * ‖y - x‖ + ‖n • x + y‖ ≤ Real.sqrt (n ^ 2 + 1) + Real.sqrt 2 * n := by
  obtain ⟨t0, t1⟩ := hx.inner_mem hy
  have hx1 := (hx.inner_mem hx).2
  have hy1 := (hy.inner_mem hy).2
  rw [real_inner_self_eq_norm_sq] at hx1 hy1
  set t := inner ℝ x y with ht
  set A := Real.sqrt (n ^ 2 + 1) with hA
  have hA2 : A ^ 2 = n ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA1 : Real.sqrt 2 ≤ A := Real.sqrt_le_sqrt (by nlinarith)
  have hA0 : 0 < A := hs0.trans_le hA1
  have h1 : ‖y - x‖ ≤ Real.sqrt 2 * (1 - t / 2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs0.le (by linarith))).1 ?_
    rw [norm_sub_sq_real, real_inner_comm, ← ht, mul_pow, hs2]
    nlinarith [sq_nonneg t]
  have h2 : ‖n • x + y‖ ≤ A + n * t / A := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, ← ht, mul_pow, Real.norm_eq_abs, sq_abs]
    have e : (A + n * t / A) ^ 2 = A ^ 2 + 2 * (n * t) + (n * t / A) ^ 2 := by field_simp; ring
    rw [e, hA2]
    nlinarith [sq_nonneg (n * t / A), mul_le_mul_of_nonneg_left hx1 (sq_nonneg n)]
  have h3 : n * t / A ≤ n * (Real.sqrt 2 * (t / 2)) := by
    rw [div_le_iff₀ hA0]
    have : 2 ≤ Real.sqrt 2 * A := by nlinarith
    have hnt : 0 ≤ n * t := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n)]

/-- The mean of load vectors is a load vector. -/
private theorem isLoad_mean {l : ρ → EuclideanSpace ℝ ι} {B : Finset ρ} (hB : B.Nonempty) (hl : ∀ r ∈ B, IsLoad (l r)) :
    IsLoad ((#B : ℝ)⁻¹ • ∑ r ∈ B, l r) := by
  have hc : (#B : ℝ) ≠ 0 := by simpa using hB.ne_empty
  have e : ∀ i, ((#B : ℝ)⁻¹ • ∑ r ∈ B, l r) i = (#B : ℝ)⁻¹ * ∑ r ∈ B, l r i := by intro i; simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]; exact mul_nonneg (by positivity) (sum_nonneg fun r hr => (hl r hr).1 i)
  · simp only [e]
    rw [← mul_sum, sum_comm, sum_congr rfl fun r hr => (hl r hr).2]
    simp [hc]

omit [Fintype ι] in
/-- The change of the release for one added record. -/
private theorem balanceRelease_insert_sub [DecidableEq ρ] (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι)
    {B : Finset ρ} {z : ρ} (hz : z ∉ B) (hB : B.Nonempty) :
    balanceRelease J l (insert z B) - balanceRelease J l B =
      (#B + 1 : ℝ)⁻¹ • ((∑ r ∈ B, J r) (l z - (#B : ℝ)⁻¹ • ∑ r ∈ B, l r) +
        J z ((#B : ℝ) • ((#B : ℝ)⁻¹ • ∑ r ∈ B, l r) + l z)) := by
  have hc : (#B : ℝ) ≠ 0 := by simpa using hB.ne_empty
  have hc1 : (#B + 1 : ℝ) ≠ 0 := by positivity
  set m := (#B : ℝ)⁻¹ • ∑ r ∈ B, l r with hm
  have hs : ∑ r ∈ B, l r = (#B : ℝ) • m := by rw [hm, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [balanceRelease, balanceRelease, ← hm, sum_insert hz, sum_insert hz, card_insert_of_notMem hz, hs, Nat.cast_add, Nat.cast_one]
  generalize ∑ r ∈ B, J r = G
  have h1 : G m = (#B + 1 : ℝ)⁻¹ • ((#B + 1 : ℝ) • G m) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
  rw [h1, map_smul, ← smul_sub]
  congr 1
  rw [add_apply]
  simp only [map_add, map_sub, map_smul, add_smul, one_smul]
  abel

/-- **The load-balancing term, upper bound.** There are `n ≥ 1` old records. The load vector and the matrix of a record depend only on this
record, each load vector is in the simplex, and each matrix has an operator norm of at most `C'`. Then one added record changes the release by at
most `C' (√(n² + 1) + √2 n) / (n + 1)`. -/
theorem norm_balanceRelease_insert_sub_le [DecidableEq ρ] {C' : ℝ} (hC : 0 ≤ C') {J : ρ → EuclideanSpace ℝ ι →L[ℝ] V}
    {l : ρ → EuclideanSpace ℝ ι} (hJ : ∀ r, ‖J r‖ ≤ C') (hl : ∀ r, IsLoad (l r)) {B : Finset ρ} {z : ρ} (hz : z ∉ B)
    (hB : B.Nonempty) :
    ‖balanceRelease J l (insert z B) - balanceRelease J l B‖ ≤
      C' * ((Real.sqrt ((#B : ℝ) ^ 2 + 1) + Real.sqrt 2 * #B) / (#B + 1)) := by
  have hn : (1 : ℝ) ≤ #B := by exact_mod_cast hB.card_pos
  have hG : ‖∑ r ∈ B, J r‖ ≤ #B * C' := by simpa using norm_sum_le_of_le B (fun r _ => hJ r)
  rw [balanceRelease_insert_sub J l hz hB, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := load_norms_le (isLoad_mean hB fun r _ => hl r) (hl z) hn
  set m := (#B : ℝ)⁻¹ • ∑ r ∈ B, l r
  calc _ ≤ (#B + 1 : ℝ)⁻¹ * (#B * C' * ‖l z - m‖ + C' * ‖(#B : ℝ) • m + l z‖) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hJ z)
    _ = (#B + 1 : ℝ)⁻¹ * (C' * (#B * ‖l z - m‖ + ‖(#B : ℝ) • m + l z‖)) := by ring
    _ ≤ (#B + 1 : ℝ)⁻¹ * (C' * (Real.sqrt ((#B : ℝ) ^ 2 + 1) + Real.sqrt 2 * #B)) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The value is less than `1 + √2` for each `n`. -/
theorem balance_value_lt (n : ℕ) :
    (Real.sqrt ((n : ℝ) ^ 2 + 1) + Real.sqrt 2 * n) / (n + 1) < 1 + Real.sqrt 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h : Real.sqrt ((n : ℝ) ^ 2 + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- For each vector `d` there is a map with an operator norm of at most `C'` that sends `d` to `C' ‖d‖ v`, `‖v‖ = 1`. -/
private theorem exists_aligned {C' : ℝ} (hC : 0 ≤ C') {v : V} (hv : ‖v‖ = 1) (d : EuclideanSpace ℝ ι) :
    ∃ J : EuclideanSpace ℝ ι →L[ℝ] V, ‖J‖ ≤ C' ∧ J d = (C' * ‖d‖) • v := by
  refine ⟨(C' * ‖d‖⁻¹) • (innerSL ℝ d).smulRight v, ?_, ?_⟩
  · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, hv, innerSL_apply_norm, mul_one,
      Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_of_le_one_right hC (inv_mul_le_one)
  · simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_smul]
    congr 1
    rcases eq_or_ne ‖d‖ 0 with h | h
    · simp [h]
    · field_simp

/-- **The load-balancing term, largest change.** For each batch of `n ≥ 1` old records and at least two experts, the largest change for one
added record is `C' (√(n² + 1) + √2 n) / (n + 1)`, over all load vectors in the simplex and all matrices with an operator norm of at
most `C'`. For `n = 1` this is `√2 C'`. -/
theorem isGreatest_balance [DecidableEq ρ] [Nontrivial ι] [Nontrivial V] {C' : ℝ} (hC : 0 ≤ C') {B : Finset ρ} {z : ρ}
    (hz : z ∉ B) (hB : B.Nonempty) :
    IsGreatest {x : ℝ | ∃ (J : ρ → EuclideanSpace ℝ ι →L[ℝ] V) (l : ρ → EuclideanSpace ℝ ι),
        (∀ r, ‖J r‖ ≤ C') ∧ (∀ r, IsLoad (l r)) ∧ x = ‖balanceRelease J l (insert z B) - balanceRelease J l B‖}
      (C' * ((Real.sqrt ((#B : ℝ) ^ 2 + 1) + Real.sqrt 2 * #B) / (#B + 1))) := by
  classical
  constructor
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
    have hc : (#B : ℝ) ≠ 0 := by simpa using hB.ne_empty
    let e : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
    have he : ∀ i, IsLoad (e i) := by
      intro i
      refine ⟨fun a => ?_, by simp [e]⟩
      simp only [e, PiLp.single_apply]; split_ifs <;> norm_num
    have hen : ∀ i, ‖e i‖ = 1 := by intro i; simp [e]
    have hin : inner ℝ (e i) (e j) = 0 := by simp [e, hij, EuclideanSpace.inner_single_left]
    have n1 : ‖e j - e i‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, real_inner_comm, hin, hen, hen]; norm_num
    have n2 : ‖(#B : ℝ) • e i + e j‖ = Real.sqrt ((#B : ℝ) ^ 2 + 1) := by
      rw [← Real.sqrt_sq (norm_nonneg ((#B : ℝ) • e i + e j)), norm_add_sq_real, real_inner_smul_left, hin, norm_smul, hen, hen]
      simp
    obtain ⟨J1, hJ1, a1⟩ := exists_aligned hC hv (e j - e i)
    obtain ⟨J2, hJ2, a2⟩ := exists_aligned hC hv ((#B : ℝ) • e i + e j)
    refine ⟨fun r => if r = z then J2 else J1, fun r => if r = z then e j else e i, ?_, ?_, ?_⟩
    · intro r; dsimp only; split_ifs <;> assumption
    · intro r; dsimp only; split_ifs <;> exact he _
    · have hne : ∀ r ∈ B, r ≠ z := fun r hr h => hz (h ▸ hr)
      rw [balanceRelease_insert_sub _ _ hz hB, sum_congr rfl fun r hr => ite_eq_right (hne r hr),
        sum_congr rfl fun r hr => ite_eq_right (hne r hr), sum_const, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]
      simp only [ite_true, smul_apply, a1, a2, n1, n2]
      rw [smul_smul, ← add_smul, smul_smul, norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      ring
  · rintro x ⟨J, l, hJ, hl, rfl⟩
    exact norm_balanceRelease_insert_sub_le hC hJ hl hz hB

end Balance

/-! ## A loader with a token budget -/

section Loader

/-- The number of records that a loader takes. It reads the lengths in the given order and stops at the first record that does not fit in the
rest `W` of the token budget. -/
def taken : ℕ → List ℕ → ℕ
  | _, [] => 0
  | W, x :: xs => if x ≤ W then taken (W - x) xs + 1 else 0

/-- The number of *old* records that the loader takes, if a new record of the length `s` is between the old records `pre` and `post`. -/
def takenOld (W : ℕ) (pre : List ℕ) (s : ℕ) (post : List ℕ) : ℕ :=
  if pre.length < taken W (pre ++ s :: post) then taken W (pre ++ s :: post) - 1 else taken W (pre ++ s :: post)

/-- The records that the loader takes fit in the budget. -/
private theorem taken_mul_le {l : ℕ} (xs : List ℕ) (hl : ∀ x ∈ xs, l ≤ x) (W : ℕ) : taken W xs * l ≤ W := by
  induction xs generalizing W with
  | nil => simp [taken]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have := ih (fun y hy => hl y (by simp [hy])) (W - x)
    simp only [taken]
    split_ifs with h
    · rw [Nat.succ_mul]; omega
    · simp

/-- A smaller budget loses at most `c` records, if `c` records of the smallest length fill the difference. -/
private theorem taken_le_add {l c : ℕ} (xs : List ℕ) (hl : ∀ x ∈ xs, l ≤ x) (W W' : ℕ)
    (h : W ≤ W' + c * l) : taken W xs ≤ taken W' xs + c := by
  induction xs generalizing W W' with
  | nil => simp [taken]
  | cons x xs ih =>
    have hl' : ∀ y ∈ xs, l ≤ y := fun y hy => hl y (by simp [hy])
    by_cases h1 : x ≤ W
    · by_cases h2 : x ≤ W'
      · have := ih hl' (W - x) (W' - x) (by omega)
        simp only [taken, h1, h2, ite_true]; omega
      · simp only [taken, h1, h2, ite_true, ite_false]
        have h3 := taken_mul_le xs hl' (W - x)
        have h4 : taken (W - x) xs * l < c * l := by omega
        have := Nat.lt_of_mul_lt_mul_right h4
        omega
    · simp [taken, h1]

/-- **Token budget.** All old lengths are at least `l ≥ 1`, and the new record has a length `s ≤ Lmax`. Then the new record pushes out
at most `⌈Lmax / l⌉` old records, for each budget `W` and each position of the new record. -/
theorem taken_le_takenOld_add {l Lmax s : ℕ} (hl0 : 0 < l) (hs : s ≤ Lmax) (W : ℕ) (pre post : List ℕ)
    (hl : ∀ x ∈ pre ++ post, l ≤ x) :
    taken W (pre ++ post) ≤ takenOld W pre s post + (Lmax + l - 1) / l := by
  have hc : s ≤ (Lmax + l - 1) / l * l := by
    have h1 := Nat.div_add_mod (Lmax + l - 1) l
    have h2 := Nat.mod_lt (Lmax + l - 1) hl0
    rw [mul_comm] at h1
    omega
  induction pre generalizing W with
  | nil =>
    simp only [List.nil_append, takenOld, List.length_nil, taken] at hl ⊢
    by_cases h : s ≤ W
    · have := taken_le_add (c := (Lmax + l - 1) / l) post hl W (W - s) (by omega)
      simpa [h] using this
    · have h1 := taken_mul_le post hl W
      have h2 : taken W post ≤ (Lmax + l - 1) / l := Nat.le_of_mul_le_mul_right (by omega) hl0
      simpa [h] using h2
  | cons x pre ih =>
    have := ih (W - x) (fun y hy => hl y (by simp at hy ⊢; tauto))
    simp only [takenOld, List.cons_append, List.length_cons, taken] at this ⊢
    by_cases h : x ≤ W
    · simp only [h, ite_true]
      split_ifs at this ⊢ <;> omega
    · simp [h]

/-- The loader with equal lengths. -/
private theorem taken_replicate {l : ℕ} (hl0 : 0 < l) (m W : ℕ) : taken W (List.replicate m l) = min m (W / l) := by
  induction m generalizing W with
  | zero => simp [taken]
  | succ m ih =>
    rw [List.replicate_succ, taken, ih]
    split_ifs with h
    · have : W / l = (W - l) / l + 1 := by
        rw [← Nat.add_div_right _ hl0, Nat.sub_add_cancel h]
      omega
    · rw [Nat.div_eq_of_lt (by omega)]; simp

/-- The bound of `taken_le_takenOld_add` is attained for each budget `W = j l ≥ Lmax`: `j` old records of the length `l`, and the new record of
the length `Lmax` in front. -/
theorem taken_eq_takenOld_add {l Lmax j : ℕ} (hl0 : 0 < l) (hW : Lmax ≤ j * l) :
    taken (j * l) (List.replicate j l) = takenOld (j * l) [] Lmax (List.replicate j l) + (Lmax + l - 1) / l := by
  have hdiv : (j * l - Lmax) / l + (Lmax + l - 1) / l = j := by
    have a1 := Nat.div_add_mod (Lmax + l - 1) l
    have a2 := Nat.mod_lt (Lmax + l - 1) hl0
    set c := (Lmax + l - 1) / l
    have hcj : c ≤ j := by
      by_contra hc
      have := Nat.mul_le_mul_left l (Nat.lt_of_not_le hc)
      rw [Nat.succ_eq_add_one, mul_add, mul_comm l j] at this
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcj
    have : ((c + d) * l - Lmax) / l = d := by
      rw [Nat.div_eq_iff hl0]
      rw [add_mul, mul_comm c l]
      constructor <;> omega
    omega
  simp only [takenOld, List.nil_append, List.length_nil, taken, hW, ite_true, taken_replicate hl0, Nat.mul_div_cancel _ hl0]
  simp only [Nat.succ_pos, ite_true]
  rw [min_self, min_eq_right (Nat.le.intro hdiv), Nat.add_sub_cancel, hdiv]

end Loader

end DPLean.ExpertCapacity
