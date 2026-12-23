import DPLean.Correlated.SamplerOrder

/-!
# Circular minimum separation against the nested sampler

`T = b M` steps and `K ≤ M` participations. The nested sampler chooses a residue class modulo `b` and then `K` of its `M` steps.
The circular sampler is uniform on the sets of `K` steps with circular distance at least `b`. Both samplers are from McKenna and
Ganesh (arXiv 2610.12712, Appendix B).

`pairMoment_circ_le_nested`: without correlated noise (`C = 1`), the Rényi moment of order 2 of the circular sampler is at most the
moment of the nested sampler, for each noise. `pairMoment_circ_lt_nested`: the inequality is strict if `2 ≤ b` and `2 ≤ K < M`.
`renyiLE_two_circ_of_nested`: the same for the Rényi divergence of order 2 of the Gaussian mixtures.

The proof compares the probabilities `P(J ⊆ S)`. `card_circFam_mul` is the number of circular sets (Theorem 8 of McKenna and Ganesh,
known). `card_circFam_superset_le` bounds the number of circular sets that contain a given set `J`.

Limits: order 2 only; `C = 1` only. `DPLean.band_nested_lt_circ` shows that the comparison is false for a banded strategy.
-/

open Finset

namespace DPLean

/-! ### Separated sets on a line -/

/-- `r`-subsets of `range n` with consecutive distances larger than `c`. -/
private def lineFam (c n r : ℕ) : Finset (Finset ℕ) :=
  (powersetCard r (range n)).filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → i + c < j

private lemma mem_lineFam {c n r : ℕ} {S : Finset ℕ} :
    S ∈ lineFam c n r ↔ ((∀ x ∈ S, x < n) ∧ S.card = r) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → i + c < j := by
  simp [lineFam, mem_powersetCard, subset_iff]

/-- The members of `lineFam` that contain `J`. -/
private def lineCnt (c n r : ℕ) (J : Finset ℕ) : ℕ := ((lineFam c n r).filter fun S => J ⊆ S).card

/-- Split on the last position `n`. -/
private lemma lineCnt_succ (c n r : ℕ) (J : Finset ℕ) :
    lineCnt c (n + 1) (r + 1) J
      = (if n ∈ J then 0 else lineCnt c n (r + 1) J) + lineCnt c (n - c) r (J.erase n) := by
  classical
  unfold lineCnt
  rw [← card_filter_add_card_filter_not (s := (lineFam c (n + 1) (r + 1)).filter fun S => J ⊆ S)
    (fun S => n ∉ S)]
  congr 1
  · split_ifs with h
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS hn
      exact hn ((mem_filter.1 hS).2 h)
    · congr 1
      ext S
      simp only [mem_filter, mem_lineFam]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        refine ⟨⟨⟨fun x hx => ?_, h2⟩, h3⟩, h4⟩
        have := h1 x hx
        have : x ≠ n := fun h => h5 (h ▸ hx)
        omega
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨⟨⟨fun x hx => (h1 x hx).trans (Nat.lt_succ_self n), h2⟩, h3⟩, h4⟩,
          fun h => lt_irrefl _ (h1 n h)⟩
  · refine card_nbij' (fun S => S.erase n) (fun S => insert n S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_lineFam, not_not] at hS ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hS
      refine ⟨⟨⟨fun x hx => ?_, ?_⟩, fun i hi j hj => h3 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩,
        erase_subset_erase n h4⟩
      · have hx' := mem_erase.1 hx
        have := h1 x hx'.2
        have := h3 x hx'.2 n h5 (by omega)
        omega
      · rw [card_erase_of_mem h5, h2]; rfl
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_lineFam, not_not] at hS ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hS
      have hn : n ∉ S := fun h => by have := h1 n h; omega
      refine ⟨⟨⟨⟨fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩, mem_insert_self _ _⟩
      · rcases mem_insert.1 hx with rfl | hx
        · omega
        · have := h1 x hx; omega
      · rw [card_insert_of_notMem hn, h2]
      · intro i hi j hj hij
        rcases mem_insert.1 hi with hi' | hi' <;> rcases mem_insert.1 hj with hj' | hj'
        · omega
        · have := h1 j hj'; omega
        · have := h1 i hi'; omega
        · exact h3 i hi' j hj' hij
      · exact subset_insert_iff.2 h4
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, not_not] at hS
      exact insert_erase hS.2
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_lineFam] at hS
      exact erase_insert fun h => by have := hS.1.1.1 n h; omega

/-- A separated set needs space. -/
private lemma lineCnt_eq_zero (c n r : ℕ) (J : Finset ℕ) (h : n + c < r * (c + 1)) : lineCnt c n r J = 0 := by
  induction n using Nat.strong_induction_on generalizing r J with
  | _ n ih =>
    rcases r with _ | r
    · omega
    rcases n with _ | n
    · simp only [lineCnt, card_eq_zero, filter_eq_empty_iff, mem_lineFam]
      rintro S ⟨⟨h1, h2⟩, -⟩
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < S.card)
      exact absurd (h1 x hx) (by omega)
    · rw [lineCnt_succ, ih n (by omega) _ _ (by omega)]
      rw [Nat.succ_mul] at h
      rw [ih (n - c) (by omega) _ _ ?_]
      · simp
      · rcases r with _ | r
        · omega
        · rw [Nat.succ_mul] at h ⊢; omega

private lemma lineCnt_zero (c n : ℕ) : lineCnt c n 0 ∅ = 1 := by
  rw [lineCnt, card_eq_one]
  refine ⟨∅, ?_⟩
  ext S
  simp only [mem_filter, mem_lineFam, mem_singleton, card_eq_zero]
  constructor
  · exact fun h => h.1.1.2
  · rintro rfl; simp

/-- Gap compression: the number of separated sets on a line. -/
private lemma lineCnt_empty (c n r : ℕ) : lineCnt c n r ∅ = (n + c - r * c).choose r := by
  induction n using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases r with _ | r
    · simp [lineCnt_zero]
    by_cases h : n + c < (r + 1) * (c + 1)
    · rw [lineCnt_eq_zero _ _ _ _ h, Nat.choose_eq_zero_of_lt]
      rw [Nat.mul_succ] at h; omega
    rcases n with _ | n
    · exfalso; apply h; rw [Nat.succ_mul]; omega
    · rw [lineCnt_succ, ite_eq_right (by simp), erase_empty, ih n (by omega), ih (n - c) (by omega)]
      have e : (r + 1) * (c + 1) = r * c + r + c + 1 := by ring
      have e' : (r + 1) * c = r * c + c := by ring
      rw [e] at h
      rw [e', show n + 1 + c - (r * c + c) = (n - r * c) + 1 by omega, Nat.choose_succ_succ,
        show n + c - (r * c + c) = n - r * c by omega, add_comm]
      by_cases hr : r = 0
      · subst hr; simp
      · have : c ≤ r * c := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hr)
        rw [show n - c + c - r * c = n - r * c by omega]

/-- The number of separated sets on a line that contain `J`. -/
private lemma lineCnt_le (c n r : ℕ) (J : Finset ℕ) (hJ : J.card ≤ r) :
    lineCnt c n r J ≤ (n + c - r * c - J.card).choose (r - J.card) := by
  induction n using Nat.strong_induction_on generalizing r J with
  | _ n ih =>
    rcases hJ.eq_or_lt with hJ | hJ
    · rw [hJ, Nat.sub_self, Nat.choose_zero_right, lineCnt, card_le_one]
      intro S hS S' hS'
      simp only [mem_filter, mem_lineFam] at hS hS'
      rw [← eq_of_subset_of_card_le hS.2 (by omega), ← eq_of_subset_of_card_le hS'.2 (by omega)]
    rcases r with _ | r
    · omega
    by_cases h : n + c < (r + 1) * (c + 1)
    · rw [lineCnt_eq_zero _ _ _ _ h]; exact Nat.zero_le _
    have e : (r + 1) * (c + 1) = r * c + r + c + 1 := by ring
    have e' : (r + 1) * c = r * c + c := by ring
    rcases n with _ | n
    · omega
    rw [e] at h
    rw [lineCnt_succ]
    have hrc : r = 0 ∨ c ≤ r * c := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_mul_of_pos_left c h)
    split_ifs with hn
    · have hc := card_erase_of_mem hn
      have hp := card_pos.2 ⟨n, hn⟩
      rw [zero_add]
      refine (ih (n - c) (by omega) r (J.erase n) (by omega)).trans (le_of_eq ?_)
      rw [hc, e']
      congr 1 <;> omega
    · rw [erase_eq_of_notMem hn]
      refine (add_le_add (ih n (by omega) (r + 1) J hJ.le) (ih (n - c) (by omega) r J (by omega))).trans
        (le_of_eq ?_)
      rw [e', show n + 1 + c - (r * c + c) - J.card = (n - r * c - J.card) + 1 by omega,
        show r + 1 - J.card = (r - J.card) + 1 by omega, Nat.choose_succ_succ, add_comm,
        show n + c - (r * c + c) - J.card = n - r * c - J.card by omega]
      rcases hrc with rfl | hrc
      · have : J.card = 0 := by omega
        simp [this]
      · congr 2
        omega

/-- The position of `x` after `p` on the circle, shifted by `c + 1`. -/
private def cutPos {T : ℕ} (c : ℕ) (p x : Fin T) : ℕ :=
  (if (p : ℕ) ≤ x then (x : ℕ) - p else x + T - p) - (c + 1)

private lemma mem_circFam {T b K : ℕ} {S : Finset (Fin T)} :
    S ∈ circFam T b K ↔ S.card = K ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → b ≤ (j : ℕ) - i ∧ (j : ℕ) - i + b ≤ T := by
  simp [circFam]

/-- Two different members of a circular set. -/
private lemma circ_pair {T c K : ℕ} {S : Finset (Fin T)} (hS : S ∈ circFam T (c + 1) K) {x y : Fin T}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : (x : ℕ) ≠ y) :
    ((x : ℕ) + c < y ∧ y + c < x + T) ∨ ((y : ℕ) + c < x ∧ x + c < y + T) := by
  have h := (mem_circFam.1 hS).2
  rcases lt_or_gt_of_ne hxy with h' | h'
  · have := h x hx y hy h'; left; omega
  · have := h y hy x hx h'; right; omega

/-- Cut the circle at `p`: the circular sets that contain `p` are separated sets on a line. -/
private lemma card_circ_cut {T c r : ℕ} (hT : (r + 1) * (c + 1) ≤ T) (p : Fin T) {J : Finset (Fin T)} (hp : p ∈ J)
    (hJ : J = {p} ∨ ∃ S ∈ circFam T (c + 1) (r + 1), J ⊆ S) :
    ((circFam T (c + 1) (r + 1)).filter fun S => J ⊆ S).card
        = lineCnt c (T + 1 - 2 * (c + 1)) r ((J.erase p).image (cutPos c p))
      ∧ ((J.erase p).image (cutPos c p)).card = J.card - 1 := by
  classical
  have hpT := p.2
  have key : ∀ S ∈ circFam T (c + 1) (r + 1), p ∈ S → Set.InjOn (cutPos c p) (S.erase p : Finset (Fin T)) := by
    intro S hS hpS x hx y hy hxy
    have hx := mem_erase.1 (mem_coe.1 hx)
    have hy := mem_erase.1 (mem_coe.1 hy)
    have h1 := circ_pair hS hx.2 hpS (fun h => hx.1 (Fin.ext h))
    have h2 := circ_pair hS hy.2 hpS (fun h => hy.1 (Fin.ext h))
    have hxT := x.2
    have hyT := y.2
    apply Fin.ext
    unfold cutPos at hxy
    split_ifs at hxy <;> omega
  constructor
  · refine card_bij (fun S _ => (S.erase p).image (cutPos c p)) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS, hJS⟩ := mem_filter.1 hS
      have hpS := hJS hp
      refine mem_filter.2 ⟨mem_lineFam.2 ⟨⟨?_, ?_⟩, ?_⟩, image_subset_image (erase_subset_erase p hJS)⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have hx := mem_erase.1 hx
        have h1 := circ_pair hS hx.2 hpS (fun h => hx.1 (Fin.ext h))
        have hxT := x.2
        unfold cutPos
        split_ifs <;> omega
      · rw [card_image_of_injOn (key S hS hpS), card_erase_of_mem hpS, (mem_circFam.1 hS).1]; rfl
      · intro i hi j hj hij
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
        have hx := mem_erase.1 hx
        have hy := mem_erase.1 hy
        have h1 := circ_pair hS hx.2 hpS (fun h => hx.1 (Fin.ext h))
        have h2 := circ_pair hS hy.2 hpS (fun h => hy.1 (Fin.ext h))
        have h3 := circ_pair hS hx.2 hy.2 (fun h => by rw [Fin.ext h] at hij; exact lt_irrefl _ hij)
        have hxT := x.2
        have hyT := y.2
        unfold cutPos at hij ⊢
        split_ifs at hij ⊢ <;> omega
    · have aux : ∀ S ∈ circFam T (c + 1) (r + 1), J ⊆ S → ∀ S' ∈ circFam T (c + 1) (r + 1), J ⊆ S' →
          (S.erase p).image (cutPos c p) = (S'.erase p).image (cutPos c p) → S ⊆ S' := by
        intro S hS hJS S' hS' hJS' h x hx
        by_cases hxp : x = p
        · exact hxp ▸ hJS' hp
        have hm : cutPos c p x ∈ (S'.erase p).image (cutPos c p) :=
          h ▸ mem_image_of_mem _ (mem_erase.2 ⟨hxp, hx⟩)
        obtain ⟨y, hy, hxy⟩ := mem_image.1 hm
        have hy := mem_erase.1 hy
        have h1 := circ_pair hS hx (hJS hp) (fun h => hxp (Fin.ext h))
        have h2 := circ_pair hS' hy.2 (hJS' hp) (fun h => hy.1 (Fin.ext h))
        have hxT := x.2
        have hyT := y.2
        have : x = y := by
          apply Fin.ext
          unfold cutPos at hxy
          split_ifs at hxy <;> omega
        exact this ▸ hy.2
      intro S hS S' hS' h
      obtain ⟨hS, hJS⟩ := mem_filter.1 hS
      obtain ⟨hS', hJS'⟩ := mem_filter.1 hS'
      exact Subset.antisymm (aux S hS hJS S' hS' hJS' h) (aux S' hS' hJS' S hS hJS h.symm)
    · intro R hR
      obtain ⟨hR, hJR⟩ := mem_filter.1 hR
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_lineFam.1 hR
      -- the inverse map
      let g : ℕ → Fin T := fun y =>
        ⟨if (p : ℕ) + (c + 1) + y < T then p + (c + 1) + y else (p + (c + 1) + y - T) % T, by
          split_ifs with h
          · exact h
          · exact Nat.mod_lt _ (by omega)⟩
      have hg : ∀ y ∈ R, ((g y : ℕ) = p + (c + 1) + y ∧ p + (c + 1) + y < T) ∨
          ((g y : ℕ) + T = p + (c + 1) + y ∧ (g y : ℕ) + c < p) := by
        intro y hy
        have := h1 y hy
        by_cases h : (p : ℕ) + (c + 1) + y < T
        · left; exact ⟨by simp only [g, h, ite_true], h⟩
        · right
          have e : (g y : ℕ) = p + (c + 1) + y - T := by
            simp only [g, h, ite_false]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      have hcut : ∀ y ∈ R, cutPos c p (g y) = y := by
        intro y hy
        have := h1 y hy
        have := hg y hy
        unfold cutPos
        split_ifs <;> omega
      have hgp : ∀ y ∈ R, g y ≠ p := by
        intro y hy h
        have := h1 y hy
        have := hg y hy
        rw [h] at this
        omega
      have hpn : p ∉ R.image g := fun h => by
        obtain ⟨y, hy, h⟩ := mem_image.1 h
        exact hgp y hy h
      have hE : ((insert p (R.image g)).erase p).image (cutPos c p) = R := by
        rw [erase_insert hpn, image_image]
        ext z
        simp only [mem_image, Function.comp]
        constructor
        · rintro ⟨y, hy, rfl⟩; rwa [hcut y hy]
        · exact fun hz => ⟨z, hz, hcut z hz⟩
      have hginj : Set.InjOn g (R : Set ℕ) := fun x hx y hy h => by
        rw [← hcut x hx, ← hcut y hy, h]
      refine ⟨insert p (R.image g), mem_filter.2 ⟨mem_circFam.2 ⟨?_, ?_⟩, ?_⟩, hE⟩
      · rw [card_insert_of_notMem hpn, card_image_of_injOn hginj, h2]
      · intro i hi j hj hij
        have hij' : (i : ℕ) < j := hij
        rcases mem_insert.1 hi with hi | hi <;> rcases mem_insert.1 hj with hj | hj
        · rw [hi, hj] at hij; exact absurd hij (lt_irrefl _)
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
          subst hi
          have := hg y hy
          have := h1 y hy
          omega
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
          subst hj
          have := hg y hy
          have := h1 y hy
          omega
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
          have a1 := hg y hy
          have a2 := h1 y hy
          have a3 := hg z hz
          have a4 := h1 z hz
          have a5 := h3 y hy z hz
          have a6 := h3 z hz y hy
          have a7 : y ≠ z := fun h => by rw [h] at hij; exact lt_irrefl _ hij
          omega
      · intro x hx
        by_cases hxp : x = p
        · exact hxp ▸ mem_insert_self _ _
        refine mem_insert_of_mem (mem_image.2 ⟨cutPos c p x, hJR (mem_image_of_mem _ (mem_erase.2 ⟨hxp, hx⟩)), ?_⟩)
        have hm := hJR (mem_image_of_mem (cutPos c p) (mem_erase.2 ⟨hxp, hx⟩))
        have a1 := hg _ hm
        have a2 := h1 _ hm
        obtain ⟨S, hS, hJS⟩ := hJ.resolve_left
          (fun h => hxp (by rw [h] at hx; exact mem_singleton.1 hx))
        have a3 := circ_pair hS (hJS hx) (hJS hp) (fun h => hxp (Fin.ext h))
        have hxT := x.2
        apply Fin.ext
        generalize g (cutPos c p x) = w at *
        have := w.2
        unfold cutPos at a1 a2
        split_ifs at a1 a2 <;> omega
  · rcases hJ with rfl | ⟨S, hS, hJS⟩
    · simp
    rw [card_image_of_injOn ((key S hS (hJS hp)).mono (coe_subset.2 (erase_subset_erase p hJS))),
      card_erase_of_mem hp]

/-- `lineCnt` at the parameters of the cut. -/
private lemma cut_arith {T c r j : ℕ} (hT : (r + 1) * (c + 1) ≤ T) (hj : 1 ≤ j) (hjr : j ≤ r + 1) :
    (T + 1 - 2 * (c + 1) + c - r * c - (j - 1)).choose (r - (j - 1))
      = (T - (r + 1) * (c + 1 - 1) - j).choose (r + 1 - j) := by
  rcases r with _ | r
  · obtain rfl : j = 1 := by omega
    simp
  have e1 : (r + 1 + 1) * (c + 1) = r * c + 2 * c + r + 2 := by ring
  have e2 : (r + 1) * c = r * c + c := by ring
  have e3 : (r + 1 + 1) * (c + 1 - 1) = r * c + 2 * c := by rw [Nat.add_sub_cancel]; ring
  rw [e1] at hT
  rw [e2, e3]
  congr 1 <;> omega

/-- The number of circular sets that contain one step. -/
private lemma card_circFam_mem {T c r : ℕ} (hT : (r + 1) * (c + 1) ≤ T) (p : Fin T) :
    ((circFam T (c + 1) (r + 1)).filter fun S => p ∈ S).card
      = (T - (r + 1) * (c + 1 - 1) - 1).choose r := by
  have h := (card_circ_cut hT p (mem_singleton_self p) (Or.inl rfl)).1
  simp only [singleton_subset_iff, erase_singleton, image_empty, lineCnt_empty] at h
  rw [h]
  simpa using cut_arith (j := 1) hT le_rfl (by omega)

/-- Double counting of the pairs (member, element). -/
private lemma card_mul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Finset (Finset ι)} {K : ℕ}
    (hF : ∀ S ∈ F, S.card = K) : F.card * K = ∑ i : ι, (F.filter fun S => i ∈ S).card := by
  simp only [card_filter]
  rw [sum_comm, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [one_mul, ← hF S hS]
  simp

/-- The number of circular sets, with one marked step (known: Theorem 8 of arXiv 2610.12712). -/
theorem card_circFam_mul {T b K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hT : K * b ≤ T) :
    (circFam T b K).card * K = T * (T - K * (b - 1) - 1).choose (K - 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [card_mul_eq_sum fun S hS => (mem_circFam.1 hS).1, sum_congr rfl fun p _ => card_circFam_mem hT p]
  simp

/-- The number of circular sets that contain a nonempty set `J`. -/
theorem card_circFam_superset_le {T b K : ℕ} (hb : 1 ≤ b) (hT : K * b ≤ T) {J : Finset (Fin T)} (hJ : J.Nonempty)
    (hJK : J.card ≤ K) :
    ((circFam T b K).filter fun S => J ⊆ S).card ≤ (T - K * (b - 1) - J.card).choose (K - J.card) := by
  have hJ1 := hJ.card_pos
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (hJ1.trans_le hJK)
  obtain ⟨p, hp⟩ := hJ
  by_cases h : ∃ S ∈ circFam T (c + 1) (r + 1), J ⊆ S
  · obtain ⟨h1, h2⟩ := card_circ_cut hT p hp (Or.inr h)
    rw [h1, ← cut_arith hT hJ1 hJK, ← h2]
    exact lineCnt_le _ _ _ _ (by omega)
  · rw [filter_eq_empty_iff.2 fun S hS hJS => h ⟨S, hS, hJS⟩]
    exact Nat.zero_le _

/-! ### The nested family -/

/-- The class of `p` modulo `b` has `M` members. -/
private lemma card_class {b M : ℕ} (p : Fin (b * M)) :
    (univ.filter fun x : Fin (b * M) => (x : ℕ) % b = (p : ℕ) % b).card = M := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by have := p.2; simp [h] at this
  have h := Nat.count_modEq_card (b * M) hb (p : ℕ)
  rw [Nat.count_eq_card_filter_range, Nat.mul_div_cancel_left _ hb, Nat.mul_mod_right] at h
  rw [ite_eq_right (Nat.not_lt_zero _), add_zero] at h
  have h' : ((range (b * M)).filter fun y => y % b = (p : ℕ) % b).card = M := by
    refine Eq.trans ?_ h
    congr 1
  refine Eq.trans ?_ h'
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, h2, rfl⟩

/-- The nested sets that contain `J`: none, or all `K`-sets of one class that contain `J`. -/
private lemma card_nested_superset {b M K : ℕ} {J : Finset (Fin (b * M))} {p : Fin (b * M)} (hp : p ∈ J)
    (hJK : J.card ≤ K) :
    ((nestedFam (b * M) b K).filter fun S => J ⊆ S).card
      = if ∀ x ∈ J, (x : ℕ) % b = (p : ℕ) % b then (M - J.card).choose (K - J.card) else 0 := by
  classical
  split_ifs with h
  · have hJ : J ⊆ univ.filter fun x : Fin (b * M) => (x : ℕ) % b = (p : ℕ) % b :=
      fun x hx => mem_filter.2 ⟨mem_univ _, h x hx⟩
    have := card_class p
    generalize hA : (univ.filter fun x : Fin (b * M) => (x : ℕ) % b = (p : ℕ) % b) = A at *
    rw [show (nestedFam (b * M) b K).filter (fun S => J ⊆ S) = (powersetCard K A).filter (fun S => J ⊆ S) by
      ext S
      simp only [nestedFam, mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨fun x hx => hA ▸ mem_filter.2 ⟨mem_univ _, h2 x hx p (h3 hp)⟩, h1⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h2, fun i hi j hj => ?_⟩, h3⟩
        have hi := h1 hi
        have hj := h1 hj
        rw [← hA] at hi hj
        exact (mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm]
    rw [card_filter_powersetCard_subset J A K hJ hJK, this]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS hJS
    simp only [nestedFam, mem_filter] at hS
    exact h fun x hx => hS.2 x (hJS hx) p (hJS hp)

private lemma card_nestedFam_mul {b M K : ℕ} (hK : 1 ≤ K) :
    (nestedFam (b * M) b K).card * K = (b * M) * (M - 1).choose (K - 1) := by
  classical
  rw [card_mul_eq_sum fun S hS => (by simp [nestedFam] at hS; exact hS.1),
    sum_congr rfl fun p _ => (by
      have := card_nested_superset (K := K) (mem_singleton_self p) (by simpa using hK)
      simpa using this)]
  simp

/-! ### Comparison of two families -/

/-- Expansion of the pair sum over the subsets `J`. -/
private lemma pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (s : ℝ) :
    ∑ S ∈ F, ∑ S' ∈ F, (1 + s) ^ (S ∩ S').card
      = ∑ J : Finset ι, s ^ J.card * ((F.filter fun S => J ⊆ S).card : ℝ) ^ 2 := by
  have h : ∀ S S' : Finset ι, (1 + s) ^ (S ∩ S').card
      = ∑ J : Finset ι, s ^ J.card * ((if J ⊆ S then 1 else 0) * (if J ⊆ S' then 1 else 0)) := by
    intro S S'
    rw [← prod_const, prod_one_add, ← sum_filter_add_sum_filter_not univ (fun J => J ⊆ S ∩ S')]
    rw [sum_eq_zero (s := univ.filter fun J => ¬ J ⊆ S ∩ S'), add_zero]
    · refine sum_congr (by ext J; simp only [mem_powerset, mem_filter, mem_univ, true_and]) fun J hJ => ?_
      have hJ := subset_inter_iff.1 (mem_filter.1 hJ).2
      simp [hJ.1, hJ.2]
    · intro J hJ
      have hJ := (mem_filter.1 hJ).2
      rw [subset_inter_iff, not_and_or] at hJ
      rcases hJ with h | h <;> simp [h]
  simp only [h]
  rw [sum_congr rfl fun S _ => sum_comm, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  simp only [← mul_sum, ← sum_mul]
  rw [card_filter]
  push_cast
  ring

/-- The weighted number of pairs `J ⊆ S` depends only on the sizes. -/
private lemma weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Finset (Finset ι)} {K : ℕ}
    (hF : ∀ S ∈ F, S.card = K) (hF0 : F.Nonempty) (w : ℕ → ℝ) :
    ∑ J : Finset ι, w J.card * (((F.filter fun S => J ⊆ S).card : ℝ) / F.card)
      = ∑ m ∈ range (K + 1), K.choose m • w m := by
  have h0 : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF0.card_pos.ne'
  simp only [← mul_div_assoc]
  rw [← sum_div, div_eq_iff h0]
  simp only [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← hF S hS, ← sum_powerset_apply_card w]
  rw [show S.powerset = univ.filter fun J => J ⊆ S by ext; simp, sum_filter]
  refine sum_congr rfl fun J _ => ?_
  split_ifs <;> simp

private lemma pairMoment_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset (Finset ι)) (s : ℝ) :
    pairMoment F (1 + s)
      = ∑ J : Finset ι, s ^ J.card * (((F.filter fun S => J ⊆ S).card : ℝ) / F.card) ^ 2 := by
  rw [pairMoment, pair_sum, sum_div]
  exact sum_congr rfl fun J _ => by rw [div_pow, mul_div_assoc]

/-- If the probabilities `P(J ⊆ S)` of `G` are `0` or `c |J|`, the moment is a weighted sum. -/
private lemma pairMoment_flat {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : Finset (Finset ι)} {K : ℕ}
    (hF : ∀ S ∈ F, S.card = K) (hG : ∀ S ∈ G, S.card = K) (hF0 : F.Nonempty) (hG0 : G.Nonempty) (c : ℕ → ℝ)
    (hc : ∀ J : Finset ι, ((G.filter fun S => J ⊆ S).card : ℝ) / G.card = 0
      ∨ ((G.filter fun S => J ⊆ S).card : ℝ) / G.card = c J.card) (s : ℝ) :
    pairMoment G (1 + s)
      = ∑ J : Finset ι, s ^ J.card * c J.card * (((F.filter fun S => J ⊆ S).card : ℝ) / F.card) := by
  rw [weight_sum hF hF0 (fun j => s ^ j * c j), ← weight_sum hG hG0 (fun j => s ^ j * c j), pairMoment_eq]
  refine sum_congr rfl fun J _ => ?_
  rcases hc J with h | h
  · rw [h]; ring
  · rw [h]; ring

/-! ### The binomial inequality -/

private lemma choose_cross {a m k : ℕ} (hma : m ≤ a) (i : ℕ) :
    a.choose k * (m + i).choose (k + i) ≤ m.choose k * (a + i).choose (k + i) := by
  induction i with
  | zero => simp [mul_comm]
  | succ i ih =>
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (k + i))
    have h1 := Nat.add_one_mul_choose_eq (m + i) (k + i)
    have h2 := Nat.add_one_mul_choose_eq (a + i) (k + i)
    calc a.choose k * (m + (i + 1)).choose (k + (i + 1)) * (k + i + 1)
        = (m + i + 1) * (a.choose k * (m + i).choose (k + i)) := by
          rw [mul_assoc, ← add_assoc, ← add_assoc, ← h1]; ring
      _ ≤ (a + i + 1) * (m.choose k * (a + i).choose (k + i)) := Nat.mul_le_mul (by omega) ih
      _ = m.choose k * (a + (i + 1)).choose (k + (i + 1)) * (k + i + 1) := by
          rw [mul_assoc, ← add_assoc, ← add_assoc, ← h2]; ring

private lemma choose_cross_lt {a m k : ℕ} (hma : m < a) (hk : k ≤ m) (i : ℕ) :
    a.choose k * (m + (i + 1)).choose (k + (i + 1)) < m.choose k * (a + (i + 1)).choose (k + (i + 1)) := by
  refine Nat.lt_of_mul_lt_mul_right (a := k + i + 1) ?_
  have h1 := Nat.add_one_mul_choose_eq (m + i) (k + i)
  have h2 := Nat.add_one_mul_choose_eq (a + i) (k + i)
  have h3 : 0 < m.choose k * (a + i).choose (k + i) :=
    Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos (by omega))
  calc a.choose k * (m + (i + 1)).choose (k + (i + 1)) * (k + i + 1)
      = (m + i + 1) * (a.choose k * (m + i).choose (k + i)) := by
        rw [mul_assoc, ← add_assoc, ← add_assoc, ← h1]; ring
    _ ≤ (m + i + 1) * (m.choose k * (a + i).choose (k + i)) := Nat.mul_le_mul le_rfl (choose_cross hma.le i)
    _ < (a + i + 1) * (m.choose k * (a + i).choose (k + i)) := Nat.mul_lt_mul_of_pos_right (by omega) h3
    _ = m.choose k * (a + (i + 1)).choose (k + (i + 1)) * (k + i + 1) := by
        rw [mul_assoc, ← add_assoc, ← add_assoc, ← h2]; ring

/-! ### Circular against nested -/

/-- The common value of the nonzero probabilities `P(J ⊆ S)` of the nested sampler, `|J| = j`. -/
private noncomputable def nestedProb (b M K j : ℕ) : ℝ :=
  if j = 0 then 1 else if K < j then 0 else ((M - j).choose (K - j) : ℝ) / (nestedFam (b * M) b K).card

private lemma nested_card_pos {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) :
    0 < (nestedFam (b * M) b K).card := by
  refine Nat.pos_of_mul_pos_right (b := K) ?_
  rw [card_nestedFam_mul hK]
  exact Nat.mul_pos (Nat.mul_pos hb (by omega)) (Nat.choose_pos (by omega))

private lemma space_le {b M K : ℕ} (hb : 1 ≤ b) (hKM : K ≤ M) : M ≤ b * M - K * (b - 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have := Nat.mul_le_mul_right c hKM
  rw [Nat.add_sub_cancel, add_mul, one_mul, mul_comm c M]
  omega

private lemma space_lt {b M K : ℕ} (hb : 2 ≤ b) (hKM : K < M) : M < b * M - K * (b - 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
  have := Nat.mul_lt_mul_of_pos_right hKM (show 0 < c by omega)
  rw [Nat.add_sub_cancel, add_mul, one_mul, mul_comm c M]
  omega

private lemma circ_card_pos {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) :
    0 < (circFam (b * M) b K).card := by
  refine Nat.pos_of_mul_pos_right (b := K) ?_
  rw [card_circFam_mul hb hK (by rw [mul_comm]; exact Nat.mul_le_mul_left b hKM)]
  have := space_le hb hKM
  exact Nat.mul_pos (Nat.mul_pos hb (by omega)) (Nat.choose_pos (by omega))

private lemma nested_flat {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) (J : Finset (Fin (b * M))) :
    (((nestedFam (b * M) b K).filter fun S => J ⊆ S).card : ℝ) / (nestedFam (b * M) b K).card = 0
      ∨ (((nestedFam (b * M) b K).filter fun S => J ⊆ S).card : ℝ) / (nestedFam (b * M) b K).card
        = nestedProb b M K J.card := by
  have h0 : ((nestedFam (b * M) b K).card : ℝ) ≠ 0 := by exact_mod_cast (nested_card_pos hb hK hKM).ne'
  rcases J.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · right; simp [nestedProb, h0]
  by_cases hJK : J.card ≤ K
  · rw [card_nested_superset hp hJK]
    split_ifs
    · right
      rw [nestedProb, ite_eq_right (card_pos.2 ⟨p, hp⟩).ne', ite_eq_right (by omega)]
    · left; simp
  · left
    rw [filter_eq_empty_iff.2]
    · simp
    · intro S hS hJS
      simp only [nestedFam, mem_filter, mem_powersetCard] at hS
      have := card_le_card hJS
      omega

/-- The probability bound, from the binomial inequality. -/
private lemma circ_prob_le {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) (J : Finset (Fin (b * M))) :
    (((circFam (b * M) b K).filter fun S => J ⊆ S).card : ℝ) / (circFam (b * M) b K).card
        ≤ nestedProb b M K J.card
      ∧ (2 ≤ b → K < M → J.card = 2 → 2 ≤ K →
        (((circFam (b * M) b K).filter fun S => J ⊆ S).card : ℝ) / (circFam (b * M) b K).card
          < nestedProb b M K J.card) := by
  have hT : K * b ≤ b * M := by rw [mul_comm]; exact Nat.mul_le_mul_left b hKM
  have hn := nested_card_pos hb hK hKM
  have hc := circ_card_pos hb hK hKM
  have hnR : (0 : ℝ) < (nestedFam (b * M) b K).card := by exact_mod_cast hn
  have hcR : (0 : ℝ) < (circFam (b * M) b K).card := by exact_mod_cast hc
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [nestedProb, hcR.ne']
  have hj := hJ.card_pos
  by_cases hJK : J.card ≤ K
  swap
  · refine ⟨?_, fun _ _ h h' => absurd (h ▸ h') hJK⟩
    rw [nestedProb, ite_eq_right hj.ne', ite_eq_left (by omega), filter_eq_empty_iff.2]
    · simp
    · intro S hS hJS
      have := card_le_card hJS
      have := (mem_circFam.1 hS).1
      omega
  have hN := card_circFam_superset_le hb hT hJ hJK
  have h1 := card_circFam_mul hb hK hT
  have h2 := card_nestedFam_mul (b := b) (M := M) hK
  have hA := space_le hb hKM
  have hA' := fun h h' => space_lt (b := b) (M := M) (K := K) h h'
  have hTp : 0 < b * M := Nat.mul_pos hb (by omega)
  rw [nestedProb, ite_eq_right hj.ne', ite_eq_right (by omega), div_le_div_iff₀ hcR hnR,
    div_lt_div_iff₀ hcR hnR]
  generalize (b * M - K * (b - 1)) = A at *
  generalize J.card = j at *
  generalize ((circFam (b * M) b K).filter fun S => J ⊆ S).card = N at *
  generalize (circFam (b * M) b K).card = f at *
  generalize (nestedFam (b * M) b K).card = g at *
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e1 : A - (i + 1) + i = A - 1 := by omega
  have e2 : M - (i + 1) + i = M - 1 := by omega
  have e3 : K - (i + 1) + i = K - 1 := by omega
  have lift : ∀ x y : ℕ, x * g * K = b * M * (x * (M - 1).choose (K - 1)) ∧
      y * f * K = b * M * (y * (A - 1).choose (K - 1)) := by
    intro x y
    constructor
    · rw [mul_assoc, h2]; ring
    · rw [mul_assoc, h1]; ring
  constructor
  · have h := choose_cross (a := A - (i + 1)) (m := M - (i + 1)) (k := K - (i + 1)) (by omega) i
    rw [e1, e2, e3] at h
    have : N * g ≤ (M - (i + 1)).choose (K - (i + 1)) * f := by
      refine Nat.le_of_mul_le_mul_right ?_ hK
      rw [(lift _ 0).1, (lift 0 _).2]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hN).trans h)
    exact_mod_cast this
  · intro hb2 hKM2 hi hK2
    obtain rfl : i = 1 := by omega
    have hAM := hA' hb2 hKM2
    have h := choose_cross_lt (a := A - 2) (m := M - 2) (k := K - 2) (by omega) (by omega) 0
    rw [zero_add, show A - 2 + 1 = A - 1 by omega, show M - 2 + 1 = M - 1 by omega,
      show K - 2 + 1 = K - 1 by omega] at h
    have : N * g < (M - (1 + 1)).choose (K - (1 + 1)) * f := by
      refine Nat.lt_of_mul_lt_mul_right (a := K) ?_
      rw [(lift _ 0).1, (lift 0 _).2]
      exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_right _ hN).trans_lt h) hTp
    exact_mod_cast this

private lemma nestedFam_card {T b K : ℕ} : ∀ S ∈ nestedFam T b K, S.card = K := fun S hS => by
  simp only [nestedFam, mem_filter, mem_powersetCard] at hS
  exact hS.1.2

/-- **Circular minimum separation is at most the nested sampler** at the Rényi order 2, without correlated noise. -/
theorem pairMoment_circ_le_nested {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) {t : ℝ} (ht : 1 ≤ t) :
    pairMoment (circFam (b * M) b K) t ≤ pairMoment (nestedFam (b * M) b K) t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by ring⟩
  have hs : 0 ≤ s := by linarith
  rw [pairMoment_flat (F := circFam (b * M) b K) (fun S hS => (mem_circFam.1 hS).1) nestedFam_card
    (card_pos.1 (circ_card_pos hb hK hKM)) (card_pos.1 (nested_card_pos hb hK hKM)) (nestedProb b M K)
    (nested_flat hb hK hKM), pairMoment_eq]
  refine sum_le_sum fun J _ => ?_
  rw [mul_assoc, sq]
  have := (circ_prob_le hb hK hKM J).1
  gcongr

/-- The inequality is strict if `2 ≤ b`, `2 ≤ K < M` and the noise is finite. -/
theorem pairMoment_circ_lt_nested {b M K : ℕ} (hb : 2 ≤ b) (hK : 2 ≤ K) (hKM : K < M) {t : ℝ} (ht : 1 < t) :
    pairMoment (circFam (b * M) b K) t < pairMoment (nestedFam (b * M) b K) t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 1 + s := ⟨t - 1, by ring⟩
  have hs : 0 < s := by linarith
  have hb1 : 1 ≤ b := by omega
  have hK1 : 1 ≤ K := by omega
  have hc := circ_card_pos hb1 hK1 hKM.le
  rw [pairMoment_flat (F := circFam (b * M) b K) (fun S hS => (mem_circFam.1 hS).1) nestedFam_card
    (card_pos.1 hc) (card_pos.1 (nested_card_pos hb1 hK1 hKM.le)) (nestedProb b M K)
    (nested_flat hb1 hK1 hKM.le), pairMoment_eq]
  -- a pair inside a circular set gives a strict term
  obtain ⟨S, hS⟩ := card_pos.1 hc
  obtain ⟨J, hJS, hJ⟩ := exists_subset_card_eq (s := S) (n := 2) (by rw [(mem_circFam.1 hS).1]; exact hK)
  refine sum_lt_sum (fun J _ => ?_) ⟨J, mem_univ _, ?_⟩
  · rw [mul_assoc, sq]
    have := (circ_prob_le hb1 hK1 hKM.le J).1
    gcongr
  · rw [mul_assoc, sq]
    have h := (circ_prob_le hb1 hK1 hKM.le J).2 hb hKM hJ hK
    have hp : 0 < ((circFam (b * M) b K).filter fun S => J ⊆ S).card := card_pos.2 ⟨S, mem_filter.2 ⟨hS, hJS⟩⟩
    gcongr

/-- The same for the Gaussian mixtures: a Rényi bound of order 2 for the nested sampler is a bound for the circular sampler. -/
theorem renyiLE_two_circ_of_nested {b M K : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hKM : K ≤ M) (a : ℝ) {ε : ℝ}
    (h : RenyiLE 2 ε (samplerMix 1 (nestedFam (b * M) b K) a) (MeasureTheory.Measure.pi fun _ : Fin (b * M) => ProbabilityTheory.gaussianReal 0 1)) :
    RenyiLE 2 ε (samplerMix 1 (circFam (b * M) b K) a) (MeasureTheory.Measure.pi fun _ : Fin (b * M) => ProbabilityTheory.gaussianReal 0 1) := by
  rw [renyiLE_two_samplerMix_iff, gramMoment_one] at h ⊢
  exact (pairMoment_circ_le_nested hb hK hKM (Real.one_le_exp (sq_nonneg a))).trans h

end DPLean
