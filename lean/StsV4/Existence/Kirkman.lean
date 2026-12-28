module

public import StsV4.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Kirkman's theorem: Steiner triple systems exist for all admissible orders

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

`kirkman_existence`: if `n ≡ 1` or `3` modulo `6`, then there is a Steiner triple system on `n`
points. This is the existence input for Proposition 7.13 of *The Asymptotic Number of Steiner Triple
Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

A Steiner triple system is the same as an idempotent commutative operation `x ∘ y` ("the third
point") with `x ∘ (x ∘ y) = y`; see `IsThird` and `isSTS_thirdBlocks`. We write down this operation
for the two classical constructions.

* Bose, `n = 6 t + 3`: the points are `ZMod (2 t + 1) × ZMod 3`.
* Skolem, `n = 6 t + 1`: the points are `ZMod (2 t) × ZMod 3` and one point `∞`.
-/

@[expose] public section

namespace StsV4.Existence

open Finset

/-! ### Steiner triple systems from the operation "third point" -/

/-- An idempotent commutative operation with `x ∘ (x ∘ y) = y`. -/
structure IsThird {α : Type*} (s : α → α → α) : Prop where
  idem : ∀ x, s x x = x
  comm : ∀ x y, s x y = s y x
  invol : ∀ x y, s x (s x y) = y

section Third

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The blocks `{x, y, x ∘ y}` for `x ≠ y`. -/
def thirdBlocks (s : α → α → α) : Finset (Finset α) :=
  ((univ : Finset (α × α)).filter fun p => p.1 ≠ p.2).image fun p => {p.1, p.2, s p.1 p.2}

lemma mem_thirdBlocks {s : α → α → α} {b : Finset α} :
    b ∈ thirdBlocks s ↔ ∃ x y, x ≠ y ∧ b = {x, y, s x y} := by
  simp only [thirdBlocks, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨x, y, h, e⟩ => ⟨x, y, h, e.symm⟩, fun ⟨x, y, h, e⟩ => ⟨x, y, h, e.symm⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma IsThird.ne_left {s : α → α → α} (h : IsThird s) {x y : α} (hxy : x ≠ y) : x ≠ s x y := by
  intro e
  have h1 := h.invol x y
  rw [← e, h.idem] at h1
  exact hxy h1

omit [Fintype α] [DecidableEq α] in
lemma IsThird.ne_right {s : α → α → α} (h : IsThird s) {x y : α} (hxy : x ≠ y) : y ≠ s x y := by
  rw [h.comm]
  exact h.ne_left hxy.symm

/-- The blocks of an operation "third point" form a Steiner triple system. -/
theorem isSTS_thirdBlocks {s : α → α → α} (h : IsThird s) : IsSTS (thirdBlocks s) := by
  refine ⟨fun b hb => ?_, fun u v huv => ⟨{u, v, s u v}, ⟨?_, by simp, by simp⟩, ?_⟩⟩
  · obtain ⟨x, y, hxy, rfl⟩ := mem_thirdBlocks.1 hb
    exact card_triple hxy (h.ne_left hxy) (h.ne_right hxy)
  · exact mem_thirdBlocks.2 ⟨u, v, huv, rfl⟩
  · rintro b ⟨hb, hu, hv⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_thirdBlocks.1 hb
    have h1 : s x (s x y) = y := h.invol x y
    have h2 : s y (s x y) = x := by rw [h.comm x y]; exact h.invol y x
    have h3 : s (s x y) x = y := by rw [h.comm]; exact h1
    have h4 : s (s x y) y = x := by rw [h.comm]; exact h2
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · rfl
    · rw [h1]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · rw [h.comm]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · exact absurd rfl huv
    · rw [h2]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · rw [h3]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · rw [h4]; ext w; simp only [mem_insert, mem_singleton]; tauto
    · exact absurd rfl huv

/-- An operation "third point" on `n` points gives a Steiner triple system of order `n`. -/
theorem stsCount_pos_of_isThird {s : α → α → α} (h : IsThird s) :
    0 < stsCount (Fintype.card α) := by
  rw [← card_stsOn]
  exact Fintype.card_pos_iff.2 ⟨⟨thirdBlocks s, isSTS_thirdBlocks h⟩⟩

end Third

/-! ### Arithmetic of the three levels -/

lemma level_facts (i : ZMod 3) : i + 1 ≠ i ∧ i ≠ i + 1 ∧ i + 2 ≠ i ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧
    i + 2 ≠ i + 1 ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i ∧ i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 := by
  revert i; decide

lemma level_cases (i j : ZMod 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  revert i j; decide

/-! ### The Bose construction -/

section Bose

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The third point in the Bose construction. Here `π` is the inverse of `x ↦ x + x`. The blocks are
`{(x,0), (x,1), (x,2)}` and `{(x,i), (y,i), (π(x+y), i+1)}`. -/
def boseThird (π : G ≃ G) (p q : G × ZMod 3) : G × ZMod 3 :=
  if q.2 = p.2 then (if p.1 = q.1 then p else (π (p.1 + q.1), p.2 + 1))
  else if q.2 = p.2 + 1 then
    (if p.1 = q.1 then (p.1, p.2 + 2) else (π.symm q.1 - p.1, p.2))
  else (if p.1 = q.1 then (p.1, q.2 + 2) else (π.symm p.1 - q.1, q.2))

theorem isThird_bose (π : G ≃ G) (hπ : ∀ x, π (x + x) = x) : IsThird (boseThird π) := by
  have hs : ∀ x, π.symm x = x + x := fun x => by rw [Equiv.symm_apply_eq, hπ]
  have hinj : ∀ x y : G, x + x = y + y → x = y := fun x y h => by rw [← hπ x, h, hπ]
  have hpi : ∀ x y : G, π x = y ↔ x = y + y := fun x y => by
    rw [← hs, Equiv.eq_symm_apply]
  refine ⟨fun p => by simp [boseThird], ?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts i
    rcases level_cases i j with rfl | rfl | rfl
    · by_cases hxy : x = y
      · simp [boseThird, hxy]
      · simp [boseThird, hxy, Ne.symm hxy, add_comm x y]
    · by_cases hxy : x = y
      · simp [boseThird, *]
      · simp [boseThird, Ne.symm hxy, *]
    · by_cases hxy : x = y
      · simp [boseThird, *]
      · simp [boseThird, Ne.symm hxy, *]
  · rintro ⟨x, i⟩ ⟨y, j⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts i
    rcases level_cases i j with rfl | rfl | rfl
    · by_cases hxy : x = y
      · simp [boseThird, hxy]
      · have e1 : x ≠ π (x + y) := fun h => hxy (by
          have := (hpi _ _).1 h.symm
          exact (add_left_cancel this).symm)
        have e2 : π (x + y) + π (x + y) = x + y := by rw [← hs, Equiv.symm_apply_apply]
        simp [boseThird, *]
    · by_cases hxy : x = y
      · subst hxy
        simp [boseThird, *]
      · have e1 : x ≠ y + y - x := fun h => hxy (hinj _ _ (by
          rw [eq_sub_iff_add_eq] at h; exact h))
        simp [boseThird, hxy, e1, hs, h1, hπ]
    · by_cases hxy : x = y
      · subst hxy
        simp [boseThird, *]
      · have e1 : x ≠ x + x - y := fun h => hxy (by
          rw [eq_sub_iff_add_eq] at h
          exact (add_left_cancel h).symm)
        simp [boseThird, *]

end Bose

/-- Halving in a group of odd order `2 t + 1`. -/
noncomputable def half (t : ℕ) : ZMod (2 * t + 1) ≃ ZMod (2 * t + 1) where
  toFun x := (t + 1 : ℕ) * x
  invFun x := x + x
  left_inv x := by
    have h : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self _
    push_cast at h ⊢
    linear_combination x * h
  right_inv x := by
    have h : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self _
    push_cast at h ⊢
    linear_combination x * h

/-- **Bose:** Steiner triple systems of order `6 t + 3` exist. -/
theorem bose_existence (t : ℕ) : 0 < stsCount (6 * t + 3) := by
  have h := stsCount_pos_of_isThird (isThird_bose (half t) fun x => (half t).right_inv x)
  have hc : Fintype.card (ZMod (2 * t + 1) × ZMod 3) = 6 * t + 3 := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
  rwa [hc] at h

/-! ### The Skolem construction -/

section Skolem

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The third point in the Skolem construction. The points are `G × ZMod 3` and `∞ = none`. Half of
the elements of `G` are `low`; `c` is the element that exchanges the two halves. The blocks are
`{(x,0), (x,1), (x,2)}` for low `x`, `{∞, (x+c,i), (x,i+1)}` for low `x`, and
`{(x,i), (y,i), (π(x+y), i+1)}`. -/
def skolemThird (π : G ≃ G) (c : G) (low : G → Prop) [DecidablePred low] :
    Option (G × ZMod 3) → Option (G × ZMod 3) → Option (G × ZMod 3)
  | none, none => none
  | none, some p => some (p.1 + c, if low p.1 then p.2 + 2 else p.2 + 1)
  | some p, none => some (p.1 + c, if low p.1 then p.2 + 2 else p.2 + 1)
  | some p, some q =>
    if q.2 = p.2 then (if p.1 = q.1 then some p else some (π (p.1 + q.1), p.2 + 1))
    else if q.2 = p.2 + 1 then
      (if π.symm q.1 = p.1 + p.1 then (if low p.1 then some (p.1, p.2 + 2) else none)
        else some (π.symm q.1 - p.1, p.2))
    else
      (if π.symm p.1 = q.1 + q.1 then (if low q.1 then some (q.1, q.2 + 2) else none)
        else some (π.symm p.1 - q.1, q.2))

theorem isThird_skolem (π : G ≃ G) (c : G) (low : G → Prop) [DecidablePred low] (hc : c + c = 0)
    (hlow : ∀ x, low (x + c) ↔ ¬low x) (hπ : ∀ x, π (x + x) = if low x then x else x + c) :
    IsThird (skolemThird π c low) := by
  have hcc : ∀ x, x + c + c = x := fun x => by rw [add_assoc, hc, add_zero]
  have hdc : ∀ x, x + c + (x + c) = x + x := fun x => by
    rw [add_add_add_comm, hc, add_zero]
  have hsl : ∀ x, low x → π.symm x = x + x := fun x hx => by
    rw [Equiv.symm_apply_eq, hπ, ite_eq_left hx]
  have hsh : ∀ x, ¬low x → π.symm (x + c) = x + x := fun x hx => by
    rw [Equiv.symm_apply_eq, hπ, ite_eq_right hx]
  have hsl' : ∀ x, low x → π.symm x = x + c + (x + c) := fun x hx => by rw [hdc, hsl x hx]
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | p) <;> simp [skolemThird]
  · rintro (_ | ⟨x, i⟩) (_ | ⟨y, j⟩)
    · rfl
    · rfl
    · rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts i
      rcases level_cases i j with rfl | rfl | rfl
      · by_cases hxy : x = y
        · simp [skolemThird, hxy]
        · simp [skolemThird, hxy, Ne.symm hxy, add_comm x y]
      · simp [skolemThird, *]
      · simp [skolemThird, *]
  · rintro (_ | ⟨x, i⟩) (_ | ⟨y, j⟩)
    · rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts j
      by_cases hy : low y
      · have h11 : ¬low (y + c) := fun h => (hlow y).1 h hy
        simp [skolemThird, hy, h11, hcc, h8]
      · have h11 : low (y + c) := (hlow y).2 hy
        simp [skolemThird, hy, h11, hcc, h9]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts i
      by_cases hx : low x
      · have h11 : ¬low (x + c) := fun h => (hlow x).1 h hx
        have h12 : π.symm x = x + c + (x + c) := hsl' x hx
        simp [skolemThird, hx, h11, h3, h6, h12]
      · have h12 : π.symm (x + c) = x + x := hsh x hx
        simp [skolemThird, hx, h1, h12]
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := level_facts i
      rcases level_cases i j with rfl | rfl | rfl
      · by_cases hxy : x = y
        · simp [skolemThird, hxy]
        · have e1 : ¬x + y = x + x := fun h => hxy (add_left_cancel h).symm
          simp [skolemThird, hxy, e1, h1]
      · by_cases hxy : π.symm y = x + x
        · have hy : y = π (x + x) := by rw [← hxy, Equiv.apply_symm_apply]
          by_cases hx : low x
          · have e1 : y = x := by rw [hy, hπ, ite_eq_left hx]
            subst e1
            simp [skolemThird, hx, hxy, h1, h3, h6, h10]
          · have e1 : y = x + c := by rw [hy, hπ, ite_eq_right hx]
            simp [skolemThird, hx, h1, e1, hsh x hx]
        · have e1 : ¬x = π.symm y - x := fun h => hxy (by
            rw [eq_sub_iff_add_eq] at h; exact h.symm)
          simp [skolemThird, hxy, e1, h1]
      · by_cases hxy : π.symm x = y + y
        · have hx : x = π (y + y) := by rw [← hxy, Equiv.apply_symm_apply]
          by_cases hy : low y
          · have e1 : x = y := by rw [hx, hπ, ite_eq_left hy]
            subst e1
            simp [skolemThird, hy, hxy, h1, h3, h6, h10]
          · have e1 : x = y + c := by rw [hx, hπ, ite_eq_right hy]
            have e2 : low x := by rw [e1]; exact (hlow y).2 hy
            have e3 : x + c = y := by rw [e1, hcc]
            simp [skolemThird, hy, hxy, h3, h6, e2, e3]
        · have e1 : ¬π.symm x = π.symm x - y + (π.symm x - y) := fun h => hxy (by
            have h11 : π.symm x + (y + y) = π.symm x + π.symm x := by
              nth_rw 1 [h]; abel
            exact (add_left_cancel h11).symm)
          simp [skolemThird, hxy, e1, h3, h6]

end Skolem

/-- The renaming `2 k ↦ k`, `2 k + 1 ↦ t + k` of the elements of `ZMod (2 t)`. -/
def skolemMap (t : ℕ) (x : ZMod (2 * t)) : ZMod (2 * t) :=
  ((if x.val % 2 = 0 then x.val / 2 else t + x.val / 2 : ℕ) : ZMod (2 * t))

lemma skolemMap_val {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) :
    (skolemMap t x).val = if x.val % 2 = 0 then x.val / 2 else t + x.val / 2 := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have h := ZMod.val_lt x
  rw [skolemMap, ZMod.val_natCast, Nat.mod_eq_of_lt]
  split_ifs <;> omega

lemma skolemMap_bijective {t : ℕ} (ht : 0 < t) : Function.Bijective (skolemMap t) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  refine Finite.injective_iff_bijective.1 fun x y hxy => ?_
  have h := congrArg ZMod.val hxy
  rw [skolemMap_val ht, skolemMap_val ht] at h
  have h1 := ZMod.val_lt x
  have h2 := ZMod.val_lt y
  apply ZMod.val_injective
  split_ifs at h <;> omega

/-- **Skolem:** Steiner triple systems of order `6 t + 1` exist. -/
theorem skolem_existence (t : ℕ) : 0 < stsCount (6 * t + 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h : IsThird fun x _ : Unit => x := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa using stsCount_pos_of_isThird h
  have : NeZero (2 * t) := ⟨by omega⟩
  have hv : ((t : ℕ) : ZMod (2 * t)).val = t := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hadd : ∀ x : ZMod (2 * t), (x + (t : ℕ)).val = if x.val < t then x.val + t else x.val - t := by
    intro x
    have h1 := ZMod.val_lt x
    rw [ZMod.val_add, hv]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hdbl : ∀ x : ZMod (2 * t),
      (x + x).val = if x.val < t then 2 * x.val else 2 * x.val - 2 * t := by
    intro x
    have h1 := ZMod.val_lt x
    rw [ZMod.val_add]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h := stsCount_pos_of_isThird (isThird_skolem (G := ZMod (2 * t))
    (Equiv.ofBijective _ (skolemMap_bijective ht)) ((t : ℕ) : ZMod (2 * t)) (fun x => x.val < t)
    (by
      have h1 : ((2 * t : ℕ) : ZMod (2 * t)) = 0 := ZMod.natCast_self _
      rw [← h1]; push_cast; ring)
    (fun x => by
      have h1 := ZMod.val_lt x
      rw [hadd]
      split_ifs <;> omega)
    (fun x => by
      have h1 := ZMod.val_lt x
      rw [Equiv.ofBijective_apply]
      apply ZMod.val_injective
      rw [skolemMap_val ht, hdbl, apply_ite ZMod.val, hadd]
      split_ifs <;> omega))
  have hc : Fintype.card (Option (ZMod (2 * t) × ZMod 3)) = 6 * t + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, ZMod.card, ZMod.card]; ring
  rwa [hc] at h

/-! ### Kirkman's theorem -/

/-- **Kirkman's theorem:** there is a Steiner triple system of every order `n ≡ 1, 3 (mod 6)`. -/
theorem kirkman_existence : ∀ n, (n % 6 = 1 ∨ n % 6 = 3) → 0 < StsV4.stsCount n := by
  rintro n (h | h)
  · have h1 := skolem_existence (n / 6)
    rwa [show 6 * (n / 6) + 1 = n by omega] at h1
  · have h1 := bose_existence (n / 6)
    rwa [show 6 * (n / 6) + 3 = n by omega] at h1

/-- The exact spectrum: for `n ≥ 1` a Steiner triple system of order `n` exists if and only if
`n ≡ 1, 3 (mod 6)`. -/
theorem stsCount_pos_iff {n : ℕ} (hn : 0 < n) : 0 < stsCount n ↔ n % 6 = 1 ∨ n % 6 = 3 := by
  refine ⟨fun h => ?_, kirkman_existence n⟩
  obtain ⟨B⟩ := Fintype.card_pos_iff.1 h
  exact admissible_of_isSTS hn B

/-- There is exactly one Steiner triple system on one point (it has no blocks). -/
theorem stsCount_one : stsCount 1 = 1 := by
  refine le_antisymm ?_ (kirkman_existence 1 (by norm_num))
  refine Fintype.card_le_one_iff.2 fun A B => ?_
  have h : ∀ C : SteinerTripleSystem 1, C.1 = ∅ := fun C => by
    rw [← card_eq_zero, sts_card_blocks]
  exact Subtype.ext ((h A).trans (h B).symm)

/-- There is exactly one Steiner triple system on three points (it has one block). -/
theorem stsCount_three : stsCount 3 = 1 := by
  refine le_antisymm ?_ (kirkman_existence 3 (by norm_num))
  refine Fintype.card_le_one_iff.2 fun A B => ?_
  have h : ∀ C : SteinerTripleSystem 3, C.1 = {univ} := fun C => by
    have h1 : C.1.card = 1 := by rw [sts_card_blocks]
    obtain ⟨b, hb⟩ := card_eq_one.1 h1
    have h2 : b.card = 3 := C.2.1 b (by rw [hb]; exact mem_singleton_self b)
    rw [hb, (card_eq_iff_eq_univ b).1 (by rw [h2, Fintype.card_fin])]
  exact Subtype.ext ((h A).trans (h B).symm)

end StsV4.Existence
