module

public import StsV4.Defs

/-!
# The pattern lemma (Lemma 2.1)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Let `R` be a reserve of `H` points in a set of `n` points, `N = n - H`, `m = H (H - 1) / 2`, and let
`τ` be an injection from the pairs of `R` to the complement of `R`.

* `patternEquiv`: Steiner triple systems realizing `τ` correspond bijectively to pairs of a packing
  on the complement, at level `I` and with leave degrees `d^*`, and a reserve colouring of its leave.
* `QH_eq_sum_col`: equation (2.2), `Q_H = ∑_𝓟 col_τ(𝓛(𝓟))`.
* `QH_eq`: `Q_H` does not depend on `τ` (nor on the choice of `R`).
* `pattern_bounds`: equation (2.1), `(1 - ϱ) S_n ≤ (N)_m Q_H ≤ S_n`.
* `finite_ledger`: equation (2.6), the exact identity for `H = 3`.
-/

@[expose] public section

namespace StsV4

open Finset

variable {α : Type*} [DecidableEq α] {R : Finset α}

/-! ### Elementary facts on blocks and the reserve -/

/-- The inclusion of the complement of the reserve. -/
abbrev inc (R : Finset α) : Outside R ↪ α := Function.Embedding.subtype _

lemma mem_patternBlock {τ : ReservePattern R} {e : R.powersetCard 2} {x : α} :
    x ∈ patternBlock τ e ↔ x = τ e ∨ x ∈ e.1 := mem_insert

omit [DecidableEq α] in
lemma pair_subset (e : R.powersetCard 2) : e.1 ⊆ R := (mem_powersetCard.1 e.2).1

omit [DecidableEq α] in
lemma pair_card (e : R.powersetCard 2) : e.1.card = 2 := (mem_powersetCard.1 e.2).2

lemma mem_patternBlock_reserve {τ : ReservePattern R} {e : R.powersetCard 2} {x : α} (hx : x ∈ R) :
    x ∈ patternBlock τ e ↔ x ∈ e.1 := by
  rw [mem_patternBlock]
  exact ⟨fun h => h.resolve_left fun h' => (τ e).2 (h' ▸ hx), Or.inr⟩

lemma mem_patternBlock_outside {τ : ReservePattern R} {e : R.powersetCard 2} {v : Outside R} :
    (v : α) ∈ patternBlock τ e ↔ v = τ e := by
  rw [mem_patternBlock]
  exact ⟨fun h => Subtype.ext (h.resolve_right fun h' => v.2 (pair_subset e h')),
    fun h => Or.inl (congrArg _ h)⟩

lemma card_patternBlock (τ : ReservePattern R) (e : R.powersetCard 2) :
    (patternBlock τ e).card = 3 := by
  rw [patternBlock, card_insert_of_notMem (fun h => (τ e).2 (pair_subset e h)), pair_card]

/-- The pair `{r, s}` of two distinct points of the reserve. -/
def mkPair {r s : α} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) : R.powersetCard 2 :=
  ⟨{r, s}, mem_powersetCard.2 ⟨by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hr
    · rw [mem_singleton.1 hx]; exact hs, card_pair hrs⟩⟩

lemma eq_mkPair {r s : α} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) {e : R.powersetCard 2}
    (hre : r ∈ e.1) (hse : s ∈ e.1) : e = mkPair hr hs hrs := by
  apply Subtype.ext
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hre
    · rw [mem_singleton.1 hx]; exact hse
  · rw [pair_card, pair_card]

omit [DecidableEq α] in
lemma exists_mem_pair (e : R.powersetCard 2) : ∃ r, r ∈ e.1 :=
  card_pos.1 (by rw [pair_card]; norm_num)

omit [DecidableEq α] in
lemma reserve_ne (r : R) (v : Outside R) : (r : α) ≠ v := fun h => v.2 (h ▸ r.2)

lemma reserve_mem_link {r s : R} {v w : Outside R} :
    (r : α) ∈ ({(s : α), (v : α), (w : α)} : Finset α) ↔ r = s := by
  simp only [mem_insert, mem_singleton, reserve_ne r v, reserve_ne r w, or_false]
  exact Subtype.ext_iff.symm

lemma outside_mem_link {r : R} {u v w : Outside R} :
    (u : α) ∈ ({(r : α), (v : α), (w : α)} : Finset α) ↔ u = v ∨ u = w := by
  simp only [mem_insert, mem_singleton, (reserve_ne r u).symm, false_or, Subtype.ext_iff]

lemma link_comm (r v w : α) : ({r, v, w} : Finset α) = {r, w, v} := by
  rw [pair_comm v w]

/-! ### Taking a system apart -/

section Split

variable [Fintype α]

/-- The blocks of `B` inside the complement of the reserve. -/
def insidePart (R : Finset α) (B : Finset (Finset α)) : Finset (Finset (Outside R)) :=
  univ.filter fun b => b.map (inc R) ∈ B

lemma mem_insidePart {B : Finset (Finset α)} {b : Finset (Outside R)} :
    b ∈ insidePart R B ↔ b.map (inc R) ∈ B := by simp [insidePart]

omit [Fintype α] in
/-- The link of the reserve point `r`: the pairs `vw` outside the reserve with `{r, v, w} ∈ B`. -/
def linkGraph (R : Finset α) (B : Finset (Finset α)) (r : R) : SimpleGraph (Outside R) where
  Adj v w := v ≠ w ∧ ({(r : α), (v : α), (w : α)} : Finset α) ∈ B
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [link_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype α] in
lemma linkGraph_adj {B : Finset (Finset α)} {r : R} {v w : Outside R} :
    (linkGraph R B r).Adj v w ↔ v ≠ w ∧ ({(r : α), (v : α), (w : α)} : Finset α) ∈ B := Iff.rfl

/-- Every block of a system that realizes `τ` lies outside the reserve, or is prescribed by `τ`, or
meets the reserve in exactly one point. -/
lemma block_cases {τ : ReservePattern R} {B : Finset (Finset α)} (hB : IsPacking B)
    (hτ : Realizes τ B) {b : Finset α} (hb : b ∈ B) :
    (∃ p ∈ insidePart R B, p.map (inc R) = b) ∨ (∃ e, patternBlock τ e = b) ∨
      ∃ r v w, (linkGraph R B r).Adj v w ∧ ({(r : α), (v : α), (w : α)} : Finset α) = b := by
  by_cases h0 : ∀ x ∈ b, x ∉ R
  · left
    have hmap : (b.subtype (· ∉ R)).map (inc R) = b := subtype_map_of_mem h0
    exact ⟨b.subtype (· ∉ R), by rw [mem_insidePart, hmap]; exact hb, hmap⟩
  right
  push Not at h0
  obtain ⟨r, hrb, hrR⟩ := h0
  by_cases h1 : ∃ s ∈ b, s ≠ r ∧ s ∈ R
  · left
    obtain ⟨s, hsb, hsr, hsR⟩ := h1
    refine ⟨mkPair hrR hsR hsr.symm, hB.eq_of_mem (hτ _) hb hsr.symm ?_ ?_ hrb hsb⟩
    · rw [mem_patternBlock_reserve hrR]; exact mem_insert_self _ _
    · rw [mem_patternBlock_reserve hsR]; exact mem_insert_of_mem (mem_singleton_self _)
  · right
    push Not at h1
    obtain ⟨v, hvb, hvr⟩ := exists_mem_ne (by rw [hB.1 b hb]; norm_num : 1 < b.card) r
    obtain ⟨w, hwr, hwv, hbe⟩ := exists_third (hB.1 b hb) hvr.symm hrb hvb
    have hwb : w ∈ b := by rw [hbe]; simp
    refine ⟨⟨r, hrR⟩, ⟨v, h1 v hvb hvr⟩, ⟨w, h1 w hwb hwr⟩, ⟨?_, ?_⟩, hbe.symm⟩
    · exact fun h => hwv (Subtype.ext_iff.1 h).symm
    · rw [← hbe]; exact hb

lemma insidePart_isPacking {B : Finset (Finset α)} (hB : IsPacking B) :
    IsPacking (insidePart R B) := by
  refine ⟨fun b hb => ?_, fun u v huv b hb b' hb' hu hv hu' hv' => ?_⟩
  · have := hB.1 _ (mem_insidePart.1 hb)
    rwa [card_map] at this
  · exact map_injective _ (hB.eq_of_mem (mem_insidePart.1 hb) (mem_insidePart.1 hb')
      (fun h => huv (Subtype.ext h)) (mem_map_of_mem _ hu) (mem_map_of_mem _ hv)
      (mem_map_of_mem _ hu') (mem_map_of_mem _ hv'))

omit [Fintype α] [DecidableEq α] in
lemma reserve_notMem_map (r : R) (p : Finset (Outside R)) : (r : α) ∉ p.map (inc R) := by
  intro h
  obtain ⟨v, -, hv⟩ := mem_map.1 h
  exact reserve_ne r v hv.symm

omit [Fintype α] [DecidableEq α] in
lemma outside_mem_map {v : Outside R} {p : Finset (Outside R)} :
    (v : α) ∈ p.map (inc R) ↔ v ∈ p :=
  mem_map' (inc R)

/-- The links of the reserve points form a reserve colouring of the leave of the inner blocks. -/
theorem linkGraph_isReserveColouring {τ : ReservePattern R} {B : Finset (Finset α)}
    (hB : IsSTS B) (hτ : Realizes τ B) :
    IsReserveColouring τ (leaveGraph (insidePart R B)) (linkGraph R B) := by
  refine ⟨fun v w => ?_, fun r r' v w h h' => ?_, fun r v w h => ?_, fun r v hv => ?_⟩
  · constructor
    · rintro ⟨hvw, hno⟩
      obtain ⟨b, ⟨hb, hv, hw⟩, -⟩ := hB.2 v w (fun h => hvw (Subtype.ext h))
      rcases block_cases hB.isPacking hτ hb with ⟨p, hp, rfl⟩ | ⟨e, rfl⟩ | ⟨r, v', w', hadj, rfl⟩
      · exact absurd ⟨outside_mem_map.1 hv, outside_mem_map.1 hw⟩ (hno p hp)
      · rw [mem_patternBlock_outside] at hv hw
        exact absurd (hv.trans hw.symm) hvw
      · refine ⟨r, ?_⟩
        rw [outside_mem_link] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact absurd rfl hvw
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hvw
    · rintro ⟨r, hvw, hb⟩
      refine ⟨hvw, fun p hp hh => reserve_notMem_map r p ?_⟩
      rw [hB.isPacking.eq_of_mem (mem_insidePart.1 hp) hb (fun h => hvw (Subtype.ext h))
        (outside_mem_map.2 hh.1) (outside_mem_map.2 hh.2) (by simp) (by simp)]
      exact mem_insert_self _ _
  · have := hB.isPacking.eq_of_mem h.2 h'.2 (fun hh => h.1 (Subtype.ext hh))
      (by simp) (by simp) (by simp) (by simp)
    rw [← reserve_mem_link (v := v) (w := w), ← this]
    exact mem_insert_self _ _
  · rintro ⟨e, hre, hev⟩
    have := hB.isPacking.eq_of_mem h.2 (hτ e) (reserve_ne r v) (by simp) (by simp)
      ((mem_patternBlock_reserve r.2).2 hre) (mem_patternBlock_outside.2 hev.symm)
    have hw : (w : α) ∈ patternBlock τ e := by rw [← this]; simp
    exact h.1 (hev.symm.trans (mem_patternBlock_outside.1 hw).symm)
  · obtain ⟨b, ⟨hb, hrb, hvb⟩, -⟩ := hB.2 r v (reserve_ne r v)
    have key : ∃ w, (linkGraph R B r).Adj v w := by
      rcases block_cases hB.isPacking hτ hb with ⟨p, hp, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
      · exact absurd hrb (reserve_notMem_map r p)
      · exact absurd ⟨e, (mem_patternBlock_reserve r.2).1 hrb,
          (mem_patternBlock_outside.1 hvb).symm⟩ hv
      · rw [reserve_mem_link] at hrb
        rw [outside_mem_link] at hvb
        subst hrb
        rcases hvb with rfl | rfl
        · exact ⟨w', hadj⟩
        · exact ⟨v', hadj.symm⟩
    obtain ⟨w, hw⟩ := key
    refine ⟨w, hw, fun w' hw' => ?_⟩
    have := hB.isPacking.eq_of_mem hw'.2 hw.2 (reserve_ne r v) (by simp) (by simp) (by simp)
      (by simp)
    have hmem : (w' : α) ∈ ({(r : α), (v : α), (w : α)} : Finset α) := by rw [← this]; simp
    rw [outside_mem_link] at hmem
    exact hmem.resolve_left fun h => hw'.1 h.symm

end Split

/-! ### Degrees of a coloured graph -/

section Degrees

variable [Fintype α]

omit [Fintype α] in
open Classical in
/-- A point of `V` is missed by two colours if it is in the image of `τ`, and by none otherwise. -/
lemma card_palette_colours (τ : ReservePattern R) (v : Outside R) :
    (univ.filter fun r : R => v ∈ palette τ r).card = dStar τ v := by
  have h1 : (univ.filter fun r : R => v ∈ palette τ r).card +
      (univ.filter fun r : R => ¬v ∈ palette τ r).card = R.card := by
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
  unfold dStar
  split_ifs with hv
  · obtain ⟨e, rfl⟩ := hv
    have h2 : (univ.filter fun r : R => ¬τ e ∈ palette τ r).map
        (Function.Embedding.subtype _) = e.1 := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, palette, Set.mem_compl_iff, not_not,
        missed, Set.mem_ofPred_eq, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨r, ⟨e', hr, he'⟩, rfl⟩
        rwa [← τ.injective he']
      · intro hx
        exact ⟨⟨x, pair_subset e hx⟩, ⟨e, hx, rfl⟩, rfl⟩
    have h3 : (univ.filter fun r : R => ¬τ e ∈ palette τ r).card = 2 := by
      rw [← card_map (Function.Embedding.subtype _), h2, pair_card]
    omega
  · have h2 : (univ.filter fun r : R => ¬v ∈ palette τ r) = ∅ := by
      refine filter_eq_empty_iff.2 fun r _ => ?_
      rw [not_not]
      rintro ⟨e, -, he⟩
      exact hv ⟨e, he⟩
    rw [h2, card_empty] at h1
    omega

/-- A graph with a reserve colouring has the degree list `d^*`. -/
theorem IsReserveColouring.degree_eq {τ : ReservePattern R} {G : SimpleGraph (Outside R)}
    [DecidableRel G.Adj] {M : R → SimpleGraph (Outside R)} (h : IsReserveColouring τ G M)
    (v : Outside R) : G.degree v = dStar τ v := by
  classical
  rw [← card_palette_colours, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hex : ∀ r : R, v ∈ palette τ r → ∃ w, (M r).Adj v w := fun r hr => (h.perfect r v hr).exists
  refine card_bij (fun r hr => (hex r (mem_filter.1 hr).2).choose) ?_ ?_ ?_
  · intro r hr
    rw [SimpleGraph.mem_neighborFinset, h.union]
    exact ⟨r, (hex r (mem_filter.1 hr).2).choose_spec⟩
  · intro r hr r' hr' heq
    refine h.disjoint r r' v _ (hex r (mem_filter.1 hr).2).choose_spec ?_
    have := (hex r' (mem_filter.1 hr').2).choose_spec
    rwa [← heq] at this
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, h.union] at hw
    obtain ⟨r, hr⟩ := hw
    have hv := h.support r v w hr
    exact ⟨r, mem_filter.2 ⟨mem_univ _, hv⟩,
      (h.perfect r v hv).unique (hex r hv).choose_spec hr⟩

end Degrees

/-! ### Putting a system together -/

section Assemble

variable [Fintype α]

open Classical in
/-- The system built from a packing `P` outside the reserve, the pattern `τ`, and matchings
`M r`. -/
noncomputable def assemble (τ : ReservePattern R) (P : Finset (Finset (Outside R)))
    (M : R → SimpleGraph (Outside R)) : Finset (Finset α) :=
  univ.filter fun b => (∃ p ∈ P, p.map (inc R) = b) ∨ (∃ e, patternBlock τ e = b) ∨
    ∃ r v w, (M r).Adj v w ∧ ({(r : α), (v : α), (w : α)} : Finset α) = b

lemma mem_assemble {τ : ReservePattern R} {P : Finset (Finset (Outside R))}
    {M : R → SimpleGraph (Outside R)} {b : Finset α} :
    b ∈ assemble τ P M ↔ (∃ p ∈ P, p.map (inc R) = b) ∨ (∃ e, patternBlock τ e = b) ∨
      ∃ r v w, (M r).Adj v w ∧ ({(r : α), (v : α), (w : α)} : Finset α) = b := by
  simp [assemble]

lemma assemble_realizes (τ : ReservePattern R) (P : Finset (Finset (Outside R)))
    (M : R → SimpleGraph (Outside R)) : Realizes τ (assemble τ P M) :=
  fun e => mem_assemble.2 (Or.inr (Or.inl ⟨e, rfl⟩))

variable {τ : ReservePattern R} {P : Finset (Finset (Outside R))}
  {M : R → SimpleGraph (Outside R)}

/-- Pairs inside the reserve lie in exactly one assembled block. -/
lemma assemble_pair_reserve {r s : α} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) :
    ∃! b, b ∈ assemble τ P M ∧ r ∈ b ∧ s ∈ b := by
  refine ⟨patternBlock τ (mkPair hr hs hrs), ⟨assemble_realizes τ P M _, ?_, ?_⟩, ?_⟩
  · rw [mem_patternBlock_reserve hr]; exact mem_insert_self _ _
  · rw [mem_patternBlock_reserve hs]; exact mem_insert_of_mem (mem_singleton_self _)
  · rintro b ⟨hb, hrb, hsb⟩
    rcases mem_assemble.1 hb with ⟨p, -, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v, w, -, rfl⟩
    · exact absurd hrb (reserve_notMem_map ⟨r, hr⟩ p)
    · rw [mem_patternBlock_reserve hr] at hrb
      rw [mem_patternBlock_reserve hs] at hsb
      rw [eq_mkPair hr hs hrs hrb hsb]
    · have h1 := (reserve_mem_link (r := ⟨r, hr⟩) (s := r') (v := v) (w := w)).1 hrb
      have h2 := (reserve_mem_link (r := ⟨s, hs⟩) (s := r') (v := v) (w := w)).1 hsb
      exact absurd (Subtype.ext_iff.1 (h1.trans h2.symm)) hrs

/-- Pairs with exactly one point in the reserve lie in exactly one assembled block. -/
lemma assemble_pair_mixed (hM : IsReserveColouring τ (leaveGraph P) M) (r : R) (v : Outside R) :
    ∃! b, b ∈ assemble τ P M ∧ (r : α) ∈ b ∧ (v : α) ∈ b := by
  by_cases hv : v ∈ palette τ r
  · obtain ⟨w, hw, huniq⟩ := hM.perfect r v hv
    refine ⟨{(r : α), (v : α), (w : α)}, ⟨mem_assemble.2 (Or.inr (Or.inr ⟨r, v, w, hw, rfl⟩)),
      by simp, by simp⟩, ?_⟩
    rintro b ⟨hb, hrb, hvb⟩
    rcases mem_assemble.1 hb with ⟨p, -, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · exact absurd hrb (reserve_notMem_map r p)
    · exact absurd ⟨e, (mem_patternBlock_reserve r.2).1 hrb,
        (mem_patternBlock_outside.1 hvb).symm⟩ hv
    · rw [reserve_mem_link] at hrb
      rw [outside_mem_link] at hvb
      subst hrb
      rcases hvb with rfl | rfl
      · rw [huniq w' hadj]
      · rw [huniq v' hadj.symm, link_comm]
  · simp only [palette, Set.mem_compl_iff, not_not] at hv
    obtain ⟨e, hre, hev⟩ := hv
    refine ⟨patternBlock τ e, ⟨assemble_realizes τ P M e, (mem_patternBlock_reserve r.2).2 hre,
      mem_patternBlock_outside.2 hev.symm⟩, ?_⟩
    rintro b ⟨hb, hrb, hvb⟩
    rcases mem_assemble.1 hb with ⟨p, -, rfl⟩ | ⟨e', rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · exact absurd hrb (reserve_notMem_map r p)
    · rw [τ.injective (hev.trans (mem_patternBlock_outside.1 hvb))]
    · rw [reserve_mem_link] at hrb
      rw [outside_mem_link] at hvb
      subst hrb
      rcases hvb with rfl | rfl
      · exact absurd ⟨e, hre, hev⟩ (hM.support r v w' hadj)
      · exact absurd ⟨e, hre, hev⟩ (hM.support r v v' hadj.symm)

/-- Pairs outside the reserve lie in exactly one assembled block. -/
lemma assemble_pair_outside (hP : IsPacking P) (hM : IsReserveColouring τ (leaveGraph P) M)
    {v w : Outside R} (hvw : v ≠ w) :
    ∃! b, b ∈ assemble τ P M ∧ (v : α) ∈ b ∧ (w : α) ∈ b := by
  by_cases hc : (leaveGraph P).Adj v w
  · obtain ⟨r, hr⟩ := (hM.union v w).1 hc
    refine ⟨{(r : α), (v : α), (w : α)}, ⟨mem_assemble.2 (Or.inr (Or.inr ⟨r, v, w, hr, rfl⟩)),
      by simp, by simp⟩, ?_⟩
    rintro b ⟨hb, hvb, hwb⟩
    rcases mem_assemble.1 hb with ⟨p, hp, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · exact absurd ⟨outside_mem_map.1 hvb, outside_mem_map.1 hwb⟩ (hc.2 p hp)
    · rw [mem_patternBlock_outside] at hvb hwb
      exact absurd (hvb.trans hwb.symm) hvw
    · rw [outside_mem_link] at hvb hwb
      rcases hvb with rfl | rfl <;> rcases hwb with rfl | rfl
      · exact absurd rfl hvw
      · rw [hM.disjoint r r' _ _ hr hadj]
      · rw [hM.disjoint r r' _ _ hr hadj.symm, link_comm]
      · exact absurd rfl hvw
  · have hc' := hc
    rw [leaveGraph_adj] at hc'
    push Not at hc'
    obtain ⟨p, hp, hvp, hwp⟩ := hc' hvw
    refine ⟨p.map (inc R), ⟨mem_assemble.2 (Or.inl ⟨p, hp, rfl⟩), outside_mem_map.2 hvp,
      outside_mem_map.2 hwp⟩, ?_⟩
    rintro b ⟨hb, hvb, hwb⟩
    rcases mem_assemble.1 hb with ⟨p', hp', rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · rw [hP.eq_of_mem hp' hp hvw (outside_mem_map.1 hvb) (outside_mem_map.1 hwb) hvp hwp]
    · rw [mem_patternBlock_outside] at hvb hwb
      exact absurd (hvb.trans hwb.symm) hvw
    · refine absurd ((hM.union v w).2 ⟨r', ?_⟩) hc
      rw [outside_mem_link] at hvb hwb
      rcases hvb with rfl | rfl <;> rcases hwb with rfl | rfl
      · exact absurd rfl hvw
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hvw

/-- The assembled system is a Steiner triple system. -/
theorem assemble_isSTS (hP : IsPacking P) (hM : IsReserveColouring τ (leaveGraph P) M) :
    IsSTS (assemble τ P M) := by
  refine ⟨fun b hb => ?_, fun u v huv => ?_⟩
  · rcases mem_assemble.1 hb with ⟨p, hp, rfl⟩ | ⟨e, rfl⟩ | ⟨r, v, w, hadj, rfl⟩
    · rw [card_map, hP.1 p hp]
    · exact card_patternBlock τ e
    · exact card_triple (reserve_ne r v) (reserve_ne r w) fun h => hadj.ne (Subtype.ext h)
  · by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · exact assemble_pair_reserve hu hv huv
    · exact assemble_pair_mixed hM ⟨u, hu⟩ ⟨v, hv⟩
    · have := assemble_pair_mixed hM ⟨v, hv⟩ ⟨u, hu⟩
      simpa only [and_comm (a := v ∈ _)] using this
    · exact assemble_pair_outside hP hM (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
        fun h => huv (Subtype.ext_iff.1 h)

/-- Taking the assembled system apart returns the packing. -/
lemma insidePart_assemble : insidePart R (assemble τ P M) = P := by
  ext p
  rw [mem_insidePart, mem_assemble]
  constructor
  · rintro (⟨p', hp', h⟩ | ⟨e, h⟩ | ⟨r, v, w, -, h⟩)
    · rwa [← map_injective _ h]
    · obtain ⟨r, hr⟩ := exists_mem_pair e
      refine absurd ?_ (reserve_notMem_map ⟨r, pair_subset e hr⟩ p)
      rw [← h]
      exact mem_insert_of_mem hr
    · refine absurd ?_ (reserve_notMem_map r p)
      rw [← h]
      exact mem_insert_self _ _
  · exact fun hp => Or.inl ⟨p, hp, rfl⟩

/-- Taking the assembled system apart returns the matchings. -/
lemma linkGraph_assemble : linkGraph R (assemble τ P M) = M := by
  funext r
  ext v w
  rw [linkGraph_adj, mem_assemble]
  constructor
  · rintro ⟨hvw, ⟨p, -, h⟩ | ⟨e, h⟩ | ⟨r', v', w', hadj, h⟩⟩
    · refine absurd ?_ (reserve_notMem_map r p)
      rw [h]
      exact mem_insert_self _ _
    · have h1 : (v : α) ∈ patternBlock τ e := by rw [h]; simp
      have h2 : (w : α) ∈ patternBlock τ e := by rw [h]; simp
      rw [mem_patternBlock_outside] at h1 h2
      exact absurd (h1.trans h2.symm) hvw
    · have h0 : (r : α) ∈ ({(r' : α), (v' : α), (w' : α)} : Finset α) := by rw [h]; simp
      have h1 : (v : α) ∈ ({(r' : α), (v' : α), (w' : α)} : Finset α) := by rw [h]; simp
      have h2 : (w : α) ∈ ({(r' : α), (v' : α), (w' : α)} : Finset α) := by rw [h]; simp
      rw [reserve_mem_link] at h0
      rw [outside_mem_link] at h1 h2
      subst h0
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hvw
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hvw
  · exact fun h => ⟨h.ne, Or.inr (Or.inr ⟨r, v, w, h, rfl⟩)⟩

omit P M in
/-- A system that realizes `τ` is assembled from its parts. -/
lemma assemble_parts {B : Finset (Finset α)} (hB : IsPacking B) (hτ : Realizes τ B) :
    assemble τ (insidePart R B) (linkGraph R B) = B := by
  ext b
  rw [mem_assemble]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨e, rfl⟩ | ⟨r, v, w, hadj, rfl⟩)
    · exact mem_insidePart.1 hp
    · exact hτ e
    · exact hadj.2
  · exact block_cases hB hτ

omit P M in
lemma sigma_pinned_ext
    {x y : Σ P : PinnedPacking τ, ReserveColouring τ (leaveGraph P.1.1)}
    (h1 : x.1.1.1 = y.1.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨⟨P, hP⟩, hd⟩, ⟨M, hM⟩⟩
  rcases y with ⟨⟨⟨P', hP'⟩, hd'⟩, ⟨M', hM'⟩⟩
  simp only at h1 h2
  subst h1
  subst h2
  rfl

/-- The inner blocks of a system that realizes `τ` have leave degrees `d^*`. -/
lemma leaveDeg_insidePart {B : Finset (Finset α)} (hB : IsSTS B) (hτ : Realizes τ B)
    (v : Outside R) : leaveDeg (insidePart R B) v = dStar τ v :=
  (linkGraph_isReserveColouring hB hτ).degree_eq v

omit P M in
/-- **Pattern lemma, bijection.** Steiner triple systems that realize the reserve pattern `τ`
correspond to pairs of a packing outside the reserve, at the level `I` and with leave degrees
`d^*`, and a reserve colouring of its leave. -/
noncomputable def patternEquiv (τ : ReservePattern R) :
    PatternSTS τ ≃ Σ P : PinnedPacking τ, ReserveColouring τ (leaveGraph P.1.1) where
  toFun B :=
    ⟨⟨⟨insidePart R B.1, insidePart_isPacking B.2.1.isPacking,
      card_eq_level (insidePart_isPacking B.2.1.isPacking)
        (leaveDeg_insidePart B.2.1 B.2.2)⟩, leaveDeg_insidePart B.2.1 B.2.2⟩,
      ⟨linkGraph R B.1, linkGraph_isReserveColouring B.2.1 B.2.2⟩⟩
  invFun x := ⟨assemble τ x.1.1.1 x.2.1, assemble_isSTS x.1.1.2.1 x.2.2, assemble_realizes _ _ _⟩
  left_inv B := Subtype.ext (assemble_parts B.2.1.isPacking B.2.2)
  right_inv _ := sigma_pinned_ext insidePart_assemble linkGraph_assemble

omit P M in
/-- **Equation (2.2).** `Q_H` is the sum of `col_τ(𝓛(𝓟))` over the packings `𝓟` outside the reserve
whose leave has the degree list `d^*`. -/
theorem QH_eq_sum_col (τ : ReservePattern R) :
    QH τ = ∑ P : PinnedPacking τ, col τ (leaveGraph P.1.1) := by
  rw [QH, Fintype.card_congr (patternEquiv τ), Fintype.card_sigma]
  rfl

end Assemble

/-! ### Independence of the pattern -/

section Symmetry

variable [Fintype α]

omit [DecidableEq α] in
/-- Two embeddings of the same type into a finite type differ by a permutation. -/
lemma exists_perm_comp {X : Type*} (f g : X ↪ α) : ∃ σ : Equiv.Perm α, ∀ x, σ (f x) = g x := by
  classical
  let e : {a // a ∈ Set.range f} ≃ {a // a ∈ Set.range g} :=
    (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
  refine ⟨e.extendSubtype, fun x => ?_⟩
  rw [e.extendSubtype_apply_of_mem (f x) ⟨x, rfl⟩]
  change ((Equiv.ofInjective g g.injective) ((Equiv.ofInjective f f.injective).symm ⟨f x, _⟩) : α)
    = g x
  rw [Equiv.ofInjective_symm_apply]
  rfl

/-- The points of the reserve together with the values of the pattern. -/
def patternPoints (τ : ReservePattern R) : R ⊕ R.powersetCard 2 ↪ α where
  toFun := Sum.elim (fun r => r) (fun e => τ e)
  inj' := by
    rintro (r | e) (r' | e') h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd h (reserve_ne r _)
    · exact absurd h.symm (reserve_ne r' _)
    · exact congrArg _ (τ.injective (Subtype.ext h))

/-- **Independence of the pattern.** `Q_H` depends neither on the injection `τ` nor on the reserve,
but only on the numbers of points. -/
theorem QH_eq {R' : Finset α} (h : R.card = R'.card) (τ : ReservePattern R)
    (τ' : ReservePattern R') : QH τ = QH τ' := by
  classical
  have hcard : Fintype.card R = Fintype.card R' := by simpa using h
  let g : R ≃ R' := Fintype.equivOfCardEq hcard
  -- a permutation `γ` of the points that maps `R` onto `R'`
  obtain ⟨γ, hγ⟩ := exists_perm_comp (Function.Embedding.subtype (· ∈ R))
    (g.toEmbedding.trans (Function.Embedding.subtype (· ∈ R')))
  have hγ' : ∀ r : R, γ r = g r := hγ
  -- the induced bijection of pairs
  have hmem : ∀ e : R.powersetCard 2, e.1.map γ.toEmbedding ∈ R'.powersetCard 2 := by
    intro e
    refine mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_map, pair_card]⟩
    obtain ⟨r, hr, rfl⟩ := mem_map.1 hx
    have := hγ' ⟨r, pair_subset e hr⟩
    change γ r ∈ R'
    rw [this]
    exact (g _).2
  let φ : R.powersetCard 2 ↪ R'.powersetCard 2 :=
    ⟨fun e => ⟨e.1.map γ.toEmbedding, hmem e⟩, fun e e' hee =>
      Subtype.ext (map_injective _ (Subtype.ext_iff.1 hee))⟩
  have hφ : Function.Surjective φ := by
    refine ((Fintype.bijective_iff_injective_and_card φ).2 ⟨φ.injective, ?_⟩).2
    rw [Fintype.card_coe, Fintype.card_coe, card_powersetCard, card_powersetCard, h]
  -- a permutation `σ` that maps the pattern `τ` to the pattern `τ'`
  obtain ⟨σ, hσ⟩ := exists_perm_comp (patternPoints τ)
    ((g.toEmbedding.sumMap φ).trans (patternPoints τ'))
  have hσ1 : ∀ r : R, σ r = g r := fun r => hσ (Sum.inl r)
  have hσ2 : ∀ e, σ (τ e) = τ' (φ e) := fun e => hσ (Sum.inr e)
  have hblock : ∀ e, (patternBlock τ e).map σ.toEmbedding = patternBlock τ' (φ e) := by
    intro e
    rw [patternBlock, map_insert, patternBlock]
    congr 1
    · exact hσ2 e
    · change e.1.map σ.toEmbedding = e.1.map γ.toEmbedding
      ext x
      simp only [mem_map, Equiv.coe_toEmbedding]
      refine exists_congr fun r => and_congr_right fun hr => ?_
      rw [hσ1 ⟨r, pair_subset e hr⟩, hγ' ⟨r, pair_subset e hr⟩]
  refine Fintype.card_congr ((relabel σ).subtypeEquiv fun B => ?_)
  rw [isSTS_relabel_iff]
  refine and_congr_right fun _ => ⟨fun hB e' => ?_, fun hB e => ?_⟩
  · obtain ⟨e, rfl⟩ := hφ e'
    rw [← hblock, map_mem_relabel]
    exact hB e
  · have := hB (φ e)
    rwa [← hblock, map_mem_relabel] at this

end Symmetry

/-! ### Counting systems with prescribed blocks -/

section Counting

variable [Fintype α]

open Classical in
/-- The number of Steiner triple systems on `α` with the property `p`. -/
noncomputable def stsCard (p : Finset (Finset α) → Prop) : ℕ :=
  (univ.filter fun B : Finset (Finset α) => IsSTS B ∧ p B).card

omit [DecidableEq α] in
lemma stsCard_true : stsCard (fun _ : Finset (Finset α) => True) = stsCount (Fintype.card α) := by
  classical
  rw [← card_stsOn, Fintype.card_subtype, stsCard]
  simp

omit [DecidableEq α] in
lemma stsCard_mono {p q : Finset (Finset α) → Prop} (h : ∀ B, IsSTS B → p B → q B) :
    stsCard p ≤ stsCard q := by
  classical
  refine card_le_card fun B hB => ?_
  simp only [mem_filter, mem_univ, true_and] at hB ⊢
  exact ⟨hB.1, h B hB.1 hB.2⟩

omit [DecidableEq α] in
lemma stsCard_congr {p q : Finset (Finset α) → Prop} (h : ∀ B, IsSTS B → (p B ↔ q B)) :
    stsCard p = stsCard q :=
  le_antisymm (stsCard_mono fun B hB => (h B hB).1) (stsCard_mono fun B hB => (h B hB).2)

omit [DecidableEq α] in
lemma stsCard_add_not (p : Finset (Finset α) → Prop) :
    stsCard p + stsCard (fun B => ¬p B) = stsCount (Fintype.card α) := by
  classical
  rw [← stsCard_true]
  simp only [stsCard, ← filter_filter, filter_true]
  exact card_filter_add_card_filter_not _

omit [DecidableEq α] in
/-- Counting is invariant under relabelling. -/
lemma stsCard_relabel (σ : Equiv.Perm α) {p q : Finset (Finset α) → Prop}
    (h : ∀ B, p B ↔ q (relabel σ B)) : stsCard p = stsCard q := by
  classical
  refine card_equiv (relabel σ) fun B => ?_
  simp only [mem_filter, mem_univ, true_and, isSTS_relabel_iff, h B]

omit [DecidableEq α] in
/-- Double counting: exchange of the sum over a finite family with the count of systems. -/
lemma sum_stsCard {ι : Type*} (s : Finset ι) (p : ι → Finset (Finset α) → Prop)
    [∀ i B, Decidable (p i B)] [DecidablePred (IsSTS (α := α))] :
    ∑ i ∈ s, stsCard (p i) =
      ∑ B ∈ univ.filter (IsSTS (α := α)), (s.filter fun i => p i B).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s)
    (t := univ.filter (IsSTS (α := α))) p
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [← this]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_filter, stsCard]
  congr

omit [Fintype α] in
lemma third_unique {B : Finset (Finset α)} (hB : IsPacking B) {x y z z' : α}
    (h : ({x, y, z} : Finset α) ∈ B) (h' : ({x, y, z'} : Finset α) ∈ B) : z = z' := by
  obtain ⟨hxy, hxz, hyz⟩ := ne_of_card_triple (hB.1 _ h)
  have heq := hB.eq_of_mem h h' hxy (by simp) (by simp) (by simp) (by simp)
  have hz : z ∈ ({x, y, z'} : Finset α) := by rw [← heq]; simp
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd rfl hxz
  · exact absurd rfl hyz
  · rfl

omit [Fintype α] in
lemma exists_third_of_isSTS {B : Finset (Finset α)} (hB : IsSTS B) {x y : α} (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset α) ∈ B := by
  obtain ⟨b, ⟨hb, hx, hy⟩, -⟩ := hB.2 x y hxy
  obtain ⟨z, hzx, hzy, rfl⟩ := exists_third (hB.1 b hb) hxy hx hy
  exact ⟨z, hzx, hzy, hb⟩

/-- **A given triple is a block of a proportion `1 / (n - 2)` of all systems.** -/
theorem card_sts_with_block {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Fintype.card α - 2) * stsCard (fun B => ({x, y, z} : Finset α) ∈ B) =
      stsCount (Fintype.card α) := by
  classical
  have hsym : ∀ z' ∈ (univ \ {x, y} : Finset α),
      stsCard (fun B => ({x, y, z'} : Finset α) ∈ B) =
        stsCard (fun B => ({x, y, z} : Finset α) ∈ B) := by
    intro z' hz'
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz'
    refine stsCard_relabel (Equiv.swap z' z) fun B => ?_
    rw [← map_mem_relabel (Equiv.swap z' z)]
    simp only [map_insert, map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hz'.1) hxz,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hz'.2) hyz]
  have hsum := sum_stsCard (univ \ {x, y} : Finset α)
    (fun z' B => ({x, y, z'} : Finset α) ∈ B)
  rw [sum_congr rfl hsym, sum_const, card_sdiff_of_subset (subset_univ _), card_univ,
    card_pair hxy, smul_eq_mul] at hsum
  rw [hsum, ← stsCard_true]
  simp only [stsCard, and_true]
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_filter] at hB
  obtain ⟨w, hwx, hwy, hw⟩ := exists_third_of_isSTS hB.2 hxy
  rw [card_eq_one]
  refine ⟨w, ?_⟩
  ext w'
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
  constructor
  · exact fun h => third_unique hB.2.isPacking h.2 hw
  · rintro rfl
    exact ⟨⟨hwx, hwy⟩, hw⟩

/-- **Two given disjoint pairs have the same third point in a proportion `1 / (n - 2)` of all
systems.** -/
theorem card_sts_common_third {x y u v : α} (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) :
    (Fintype.card α - 2) *
        stsCard (fun B => ∃ z, ({x, y, z} : Finset α) ∈ B ∧ ({u, v, z} : Finset α) ∈ B) =
      stsCount (Fintype.card α) := by
  classical
  set E : α → Finset (Finset α) → Prop :=
    fun v' B => ∃ z, ({x, y, z} : Finset α) ∈ B ∧ ({u, v', z} : Finset α) ∈ B with hE
  have hsym : ∀ v' ∈ (univ \ {x, y, u} : Finset α), stsCard (E v') = stsCard (E v) := by
    intro v' hv'
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hv'
    have hx : Equiv.swap v' v x = x := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.1) hxv
    have hy : Equiv.swap v' v y = y := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.2.1) hyv
    have hu : Equiv.swap v' v u = u := Equiv.swap_apply_of_ne_of_ne (Ne.symm hv'.2.2) huv
    refine stsCard_relabel (Equiv.swap v' v) fun B => ?_
    have key : ∀ z, (({x, y, z} : Finset α) ∈ B ∧ ({u, v', z} : Finset α) ∈ B) ↔
        (({x, y, Equiv.swap v' v z} : Finset α) ∈ relabel (Equiv.swap v' v) B ∧
          ({u, v, Equiv.swap v' v z} : Finset α) ∈ relabel (Equiv.swap v' v) B) := by
      intro z
      rw [← map_mem_relabel (Equiv.swap v' v), ← map_mem_relabel (Equiv.swap v' v) (B := B)]
      simp only [map_insert, map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left, hx, hy,
        hu]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨_, (key z).1 hz⟩
    · rintro ⟨z, hz⟩
      refine ⟨Equiv.swap v' v z, (key _).2 ?_⟩
      rwa [Equiv.swap_apply_self]
  have hsum := sum_stsCard (univ \ {x, y, u} : Finset α) E
  rw [sum_congr rfl hsym, sum_const, card_sdiff_of_subset (subset_univ _), card_univ,
    card_triple hxy hxu hyu, smul_eq_mul] at hsum
  have hC := card_sts_with_block hxy hxu hyu
  have htot : (Fintype.card α - 3) * stsCard (E v) +
      stsCard (fun B => ({x, y, u} : Finset α) ∈ B) = stsCount (Fintype.card α) := by
    rw [hsum, ← stsCard_true]
    simp only [stsCard, and_true]
    rw [← filter_filter, card_filter, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun B hB => ?_
    rw [mem_filter] at hB
    have hP := hB.2.isPacking
    split_ifs with hxyu
    · rw [Nat.add_eq_right, card_eq_zero, filter_eq_empty_iff]
      rintro v' - ⟨z, hz, hz'⟩
      obtain rfl := third_unique hP hz hxyu
      exact (ne_of_card_triple (hP.1 _ hz')).2.1 rfl
    · obtain ⟨z, hzx, hzy, hz⟩ := exists_third_of_isSTS hB.2 hxy
      have hzu : u ≠ z := by
        rintro rfl
        exact hxyu hz
      obtain ⟨v₀, hv₀u, hv₀z, hv₀⟩ := exists_third_of_isSTS hB.2 hzu
      rw [add_zero, card_eq_one]
      refine ⟨v₀, ?_⟩
      ext v'
      simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, hE]
      constructor
      · rintro ⟨-, z', hz', hz''⟩
        obtain rfl := third_unique hP hz' hz
        rw [pair_comm] at hz''
        exact third_unique hP hz'' hv₀
      · rintro rfl
        have hno : ∀ t : α, t ∈ ({x, y, z} : Finset α) → t ≠ z → v' ≠ t := by
          rintro t ht htz rfl
          have := hP.eq_of_mem hz hv₀ htz ht (by simp) (by simp) (by simp)
          have hu : u ∈ ({x, y, z} : Finset α) := by rw [this]; simp
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with h | h | h
          · exact hxu h.symm
          · exact hyu h.symm
          · exact hzu h
        refine ⟨⟨hno x (by simp) hzx.symm, hno y (by simp) hzy.symm, hv₀u⟩, z, hz, ?_⟩
        rw [pair_comm]
        exact hv₀
  have h4 : 4 ≤ Fintype.card α := by
    have : ({x, y, u, v} : Finset α).card = 4 := by
      rw [card_insert_of_notMem (by simp [hxy, hxu, hxv]), card_triple hyu hyv huv]
    rw [← this]
    exact card_le_univ _
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 4 := ⟨Fintype.card α - 4, by omega⟩
  rw [hk] at hC htot ⊢
  have e1 : k + 4 - 2 = k + 2 := by omega
  have e2 : k + 4 - 3 = k + 1 := by omega
  rw [e1] at hC ⊢
  rw [e2] at htot
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) ?_
  change (k + 1) * _ = (k + 1) * _
  nlinarith

end Counting

/-! ### Systems that realize some pattern -/

section Good

/-- `B` realizes some reserve pattern on `R`. -/
def Good (R : Finset α) (B : Finset (Finset α)) : Prop := ∃ τ : ReservePattern R, Realizes τ B

/-- A packing realizes at most one pattern. -/
lemma Realizes.unique {B : Finset (Finset α)} (hB : IsPacking B) {τ τ' : ReservePattern R}
    (h : Realizes τ B) (h' : Realizes τ' B) : τ = τ' := by
  ext e : 1
  obtain ⟨r, s, hrs, he⟩ := card_eq_two.1 (pair_card e)
  have hr : r ∈ e.1 := by rw [he]; simp
  have hs : s ∈ e.1 := by rw [he]; simp
  have := hB.eq_of_mem (h e) (h' e) hrs (mem_insert_of_mem hr) (mem_insert_of_mem hs)
    (mem_insert_of_mem hr) (mem_insert_of_mem hs)
  exact mem_patternBlock_outside.1 (by rw [← this]; exact mem_insert_self _ _)

/-- A system that realizes a pattern has no block inside the reserve. -/
lemma Good.notMem {B : Finset (Finset α)} (hB : IsPacking B) (h : Good R B) {T : Finset α}
    (hT : T ∈ R.powersetCard 3) : T ∉ B := by
  obtain ⟨τ, hτ⟩ := h
  intro hTB
  obtain ⟨hTR, hT3⟩ := mem_powersetCard.1 hT
  obtain ⟨r, s, t, hrs, -, -, rfl⟩ := card_eq_three.1 hT3
  have hr : r ∈ R := hTR (by simp)
  have hs : s ∈ R := hTR (by simp)
  have := hB.eq_of_mem hTB (hτ (mkPair hr hs hrs)) hrs (by simp) (by simp)
    ((mem_patternBlock_reserve hr).2 (by simp [mkPair]))
    ((mem_patternBlock_reserve hs).2 (by simp [mkPair]))
  have hmem : (τ (mkPair hr hs hrs) : α) ∈ ({r, s, t} : Finset α) := by
    rw [this]; exact mem_insert_self _ _
  exact (τ (mkPair hr hs hrs)).2 (hTR hmem)

/-- The two ways to violate the pattern: a block inside the reserve, or two disjoint pairs of the
reserve with the same third point. -/
lemma good_or {B : Finset (Finset α)} (hB : IsSTS B) :
    Good R B ∨ (∃ T ∈ R.powersetCard 3, T ∈ B) ∨
      ∃ e ∈ R.powersetCard 2, ∃ e' ∈ R.powersetCard 2, Disjoint e e' ∧
        ∃ z, insert z e ∈ B ∧ insert z e' ∈ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hgood, hT, hD⟩ := hcon
  have hex : ∀ e : R.powersetCard 2, ∃ z : Outside R, insert (z : α) e.1 ∈ B := by
    intro e
    obtain ⟨r, s, hrs, he⟩ := card_eq_two.1 (pair_card e)
    obtain ⟨z, hzr, hzs, hz⟩ := exists_third_of_isSTS hB hrs
    have hz' : insert z e.1 = {r, s, z} := by
      rw [he]; ext x; simp only [mem_insert, mem_singleton]; tauto
    refine ⟨⟨z, fun hzR => hT _ (mem_powersetCard.2 ⟨?_, hB.1 _ hz⟩) hz⟩, by rw [hz']; exact hz⟩
    rw [← hz']
    exact insert_subset hzR (pair_subset e)
  choose f hf using hex
  refine hgood ⟨⟨f, fun e e' hee => ?_⟩, hf⟩
  have hne : ∀ e : R.powersetCard 2, (f e : α) ∉ e.1 := fun e h => (f e).2 (pair_subset e h)
  by_cases hd : Disjoint e.1 e'.1
  · exact absurd (by rw [hee]; exact hf e') (hD e.1 e.2 e'.1 e'.2 hd (f e) (hf e))
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨x, hx, hx'⟩ := hd
    have hfe' : insert (f e : α) e'.1 ∈ B := by rw [hee]; exact hf e'
    have := hB.isPacking.eq_of_mem (hf e) hfe' (u := x) (v := f e)
      (fun h => hne e (h ▸ hx)) (mem_insert_of_mem hx) (mem_insert_self _ _)
      (mem_insert_of_mem hx') (mem_insert_self _ _)
    apply Subtype.ext
    rw [← erase_insert (hne e), this, erase_insert (by rw [hee]; exact hne e')]

variable [Fintype α]

/-- Exactly `(N)_m Q_H` systems realize a pattern. -/
theorem stsCard_good (τ : ReservePattern R) :
    stsCard (Good R) =
      (Fintype.card α - R.card).descFactorial (R.card.choose 2) * QH τ := by
  classical
  have h1 : Fintype.card (Σ τ' : ReservePattern R, PatternSTS τ') =
      (Fintype.card α - R.card).descFactorial (R.card.choose 2) * QH τ := by
    have h0 : ∀ τ' : ReservePattern R, Fintype.card (PatternSTS τ') = QH τ :=
      fun τ' => QH_eq rfl τ' τ
    rw [Fintype.card_sigma, sum_congr rfl (fun τ' _ => h0 τ'), sum_const, card_univ,
      card_reservePattern, smul_eq_mul]
  rw [← h1, ← card_univ, stsCard]
  symm
  refine card_bij (fun x _ => x.2.1) ?_ ?_ ?_
  · rintro ⟨τ', B, hB, hτ'⟩ -
    exact mem_filter.2 ⟨mem_univ _, hB, τ', hτ'⟩
  · rintro ⟨τ₁, B, hB, hτ₁⟩ - ⟨τ₂, B₂, hB₂, hτ₂⟩ - h
    simp only at h
    subst h
    obtain rfl := hτ₁.unique hB.isPacking hτ₂
    rfl
  · intro B hB
    obtain ⟨-, hB, τ', hτ'⟩ := mem_filter.1 hB
    exact ⟨⟨τ', B, hB, hτ'⟩, mem_univ _, rfl⟩

/-- The upper bound in the pattern lemma, over the natural numbers. -/
theorem descFactorial_mul_QH_le (τ : ReservePattern R) :
    (Fintype.card α - R.card).descFactorial (R.card.choose 2) * QH τ ≤
      stsCount (Fintype.card α) := by
  rw [← stsCard_good, ← stsCard_true]
  exact stsCard_mono fun _ _ _ => trivial

end Good

/-! ### The probability of violating the pattern -/

section Bounds

variable [Fintype α]

/-- The error term `ϱ = (C(H,3) + 3 C(H,4)) / (n - 2)` of the pattern lemma. -/
def varrho (n H : ℕ) : ℚ := ((H.choose 3 : ℚ) + 3 * (H.choose 4 : ℚ)) / ((n : ℚ) - 2)

/-- Ordered pairs of disjoint pairs of the reserve. -/
def disjointPairs (R : Finset α) : Finset (Finset α × Finset α) :=
  (R.powersetCard 2 ×ˢ R.powersetCard 2).filter fun p => Disjoint p.1 p.2

omit [Fintype α] in
/-- There are `3 C(H,4)` unordered, hence `6 C(H,4)` ordered, pairs of disjoint pairs. -/
lemma card_disjointPairs (R : Finset α) : (disjointPairs R).card = 6 * R.card.choose 4 := by
  have h1 : (disjointPairs R).card = R.card.choose 2 * (R.card - 2).choose 2 := by
    rw [disjointPairs, card_filter, sum_product]
    rw [sum_congr rfl (g := fun _ => (R.card - 2).choose 2), sum_const, card_powersetCard,
      smul_eq_mul]
    intro e he
    obtain ⟨heR, he2⟩ := mem_powersetCard.1 he
    rw [← card_filter]
    have : (R.powersetCard 2).filter (fun e' => Disjoint e e') = (R \ e).powersetCard 2 := by
      ext e'
      simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := e)]
      tauto
    simp only [this, card_powersetCard, card_sdiff_of_subset heR, he2]
  rw [h1]
  have := Nat.choose_mul (n := R.card) (by norm_num : 2 ≤ 4)
  rw [show Nat.choose 4 2 = 6 by decide, show 4 - 2 = 2 by norm_num] at this
  omega

/-- The systems with a block inside the reserve. -/
lemma card_block_inside {T : Finset α} (hT : T.card = 3) :
    (stsCard fun B => T ∈ B : ℚ) = stsCount (Fintype.card α) / ((Fintype.card α : ℚ) - 2) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT
  have h3 : 3 ≤ Fintype.card α := by rw [← hT]; exact card_le_univ _
  have h := card_sts_with_block hxy hxz hyz
  have h' : ((Fintype.card α : ℚ) - 2) * (stsCard fun B => ({x, y, z} : Finset α) ∈ B : ℚ) =
      stsCount (Fintype.card α) := by
    rw [← h]; push_cast [Nat.cast_sub (by omega : 2 ≤ Fintype.card α)]; ring
  have h2 : ((Fintype.card α : ℚ) - 2) ≠ 0 := by
    have : (3 : ℚ) ≤ Fintype.card α := by exact_mod_cast h3
    linarith
  rw [eq_div_iff h2, mul_comm]
  exact h'

/-- The systems in which two given disjoint pairs have the same third point. -/
lemma card_common_third {e e' : Finset α} (he : e.card = 2) (he' : e'.card = 2)
    (hd : Disjoint e e') :
    (stsCard fun B => ∃ z, insert z e ∈ B ∧ insert z e' ∈ B : ℚ) =
      stsCount (Fintype.card α) / ((Fintype.card α : ℚ) - 2) := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 he'
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
    not_or] at hd
  obtain ⟨⟨hxu, hxv⟩, hyu, hyv⟩ := hd
  have h3 : 3 ≤ Fintype.card α := by
    rw [← card_triple hxy hxu hyu]; exact card_le_univ _
  have hrot : ∀ a b z : α, insert z ({a, b} : Finset α) = {a, b, z} := by
    intro a b z
    ext t; simp only [mem_insert, mem_singleton]; tauto
  have hrw : (stsCard fun B => ∃ z, insert z ({x, y} : Finset α) ∈ B ∧
      insert z ({u, v} : Finset α) ∈ B) =
      stsCard fun B => ∃ z, ({x, y, z} : Finset α) ∈ B ∧ ({u, v, z} : Finset α) ∈ B :=
    stsCard_congr fun B _ => exists_congr fun z => by rw [hrot x y z, hrot u v z]
  rw [hrw]
  have h := card_sts_common_third hxy hxu hxv hyu hyv huv
  set c := stsCard fun B => ∃ z, ({x, y, z} : Finset α) ∈ B ∧ ({u, v, z} : Finset α) ∈ B
  have h' : ((Fintype.card α : ℚ) - 2) * (c : ℚ) = stsCount (Fintype.card α) := by
    rw [← h]; push_cast [Nat.cast_sub (by omega : 2 ≤ Fintype.card α)]; ring
  have h2 : ((Fintype.card α : ℚ) - 2) ≠ 0 := by
    have : (3 : ℚ) ≤ Fintype.card α := by exact_mod_cast h3
    linarith
  rw [eq_div_iff h2, mul_comm]
  exact h'

omit [DecidableEq α] in
/-- Union bound for a family of events in which every violation is witnessed at least twice. -/
lemma two_mul_stsCard_le {ι : Type*} (s : Finset ι) (p : ι → Finset (Finset α) → Prop)
    (h : ∀ B, IsSTS B → (∃ i ∈ s, p i B) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p i B ∧ p j B) :
    2 * stsCard (fun B => ∃ i ∈ s, p i B) ≤ ∑ i ∈ s, stsCard (p i) := by
  classical
  have h1 : 2 * stsCard (fun B => ∃ i ∈ s, p i B) =
      ∑ B ∈ univ.filter (IsSTS (α := α)), if (∃ i ∈ s, p i B) then 2 else 0 := by
    rw [stsCard, ← filter_filter, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr!
  rw [h1, sum_stsCard]
  refine sum_le_sum fun B hB => ?_
  split_ifs with hp
  · obtain ⟨i, hi, j, hj, hij, hpi, hpj⟩ := h B (mem_filter.1 hB).2 hp
    exact one_lt_card.2 ⟨i, mem_filter.2 ⟨hi, hpi⟩, j, mem_filter.2 ⟨hj, hpj⟩, hij⟩
  · exact Nat.zero_le _

omit [DecidableEq α] in
/-- Union bound. -/
lemma stsCard_exists_le {ι : Type*} (s : Finset ι) (p : ι → Finset (Finset α) → Prop) :
    stsCard (fun B => ∃ i ∈ s, p i B) ≤ ∑ i ∈ s, stsCard (p i) := by
  classical
  refine le_trans (card_le_card fun B hB => ?_) card_biUnion_le
  simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hB ⊢
  obtain ⟨hB, i, hi, hp⟩ := hB
  exact ⟨i, hi, hB, hp⟩

/-- `e` and `e'` have the same third point in `B`. -/
def SameThird (p : Finset α × Finset α) (B : Finset (Finset α)) : Prop :=
  ∃ z, insert z p.1 ∈ B ∧ insert z p.2 ∈ B

/-- The systems with two disjoint pairs of the reserve that have the same third point. -/
lemma two_mul_stsCard_sameThird_le (R : Finset α) :
    2 * stsCard (fun B => ∃ p ∈ disjointPairs R, SameThird p B) ≤
      ∑ p ∈ disjointPairs R, stsCard (SameThird p) := by
  refine two_mul_stsCard_le _ _ fun B _ hB => ?_
  obtain ⟨⟨e, e'⟩, hp, z, hz, hz'⟩ := hB
  have hp' := hp
  simp only [disjointPairs, mem_filter, mem_product] at hp'
  obtain ⟨⟨he, he'⟩, hd⟩ := hp'
  refine ⟨(e, e'), hp, (e', e), ?_, fun h => ?_, ⟨z, hz, hz'⟩, ⟨z, hz', hz⟩⟩
  · simp only [disjointPairs, mem_filter, mem_product]
    exact ⟨⟨he', he⟩, hd.symm⟩
  · have hee : e = e' := (Prod.ext_iff.1 h).1
    subst hee
    rw [disjoint_self_iff_empty] at hd
    subst hd
    simp at he

/-- At most `ϱ S_n` systems realize no pattern. -/
theorem stsCard_not_good_le (R : Finset α) :
    (stsCard (fun B => ¬Good R B) : ℚ) ≤
      varrho (Fintype.card α) R.card * stsCount (Fintype.card α) := by
  classical
  set S : ℚ := (stsCount (Fintype.card α) : ℚ)
  set x : ℚ := S / ((Fintype.card α : ℚ) - 2) with hx
  -- blocks inside the reserve
  have h1 : (stsCard (fun B => ∃ T ∈ R.powersetCard 3, T ∈ B) : ℚ) ≤ R.card.choose 3 * x := by
    have hcast : (stsCard (fun B => ∃ T ∈ R.powersetCard 3, T ∈ B) : ℚ) ≤
        ∑ T ∈ R.powersetCard 3, (stsCard (fun B => T ∈ B) : ℚ) := by
      exact_mod_cast stsCard_exists_le (R.powersetCard 3) (fun T B => T ∈ B)
    refine hcast.trans (le_of_eq ?_)
    rw [sum_congr rfl fun T hT => card_block_inside (mem_powersetCard.1 hT).2, sum_const,
      card_powersetCard, nsmul_eq_mul]
  -- disjoint pairs with a common third point; every violation is counted twice
  have h2 : (2 : ℚ) * stsCard (fun B => ∃ p ∈ disjointPairs R, SameThird p B) ≤ 6 * R.card.choose 4 * x := by
    have hcast : (2 : ℚ) * stsCard (fun B => ∃ p ∈ disjointPairs R, SameThird p B) ≤ ∑ p ∈ disjointPairs R, (stsCard (SameThird p) : ℚ) := by
      exact_mod_cast two_mul_stsCard_sameThird_le R
    refine hcast.trans (le_of_eq ?_)
    rw [sum_congr rfl (g := fun _ => x), sum_const, card_disjointPairs, nsmul_eq_mul]
    · push_cast; ring
    · intro p hp
      simp only [disjointPairs, mem_filter, mem_product, mem_powersetCard] at hp
      exact card_common_third hp.1.1.2 hp.1.2.2 hp.2
  -- union bound
  have h3 : stsCard (fun B => ¬Good R B) ≤
      stsCard (fun B => ∃ T ∈ R.powersetCard 3, T ∈ B) + stsCard (fun B => ∃ p ∈ disjointPairs R, SameThird p B) := by
    refine le_trans (card_le_card fun B hB => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union] at hB ⊢
    obtain ⟨hB, hbad⟩ := hB
    rcases (good_or (R := R) hB).resolve_left hbad with h | ⟨e, he, e', he', hd, hz⟩
    · exact Or.inl ⟨hB, h⟩
    · refine Or.inr ⟨hB, (e, e'), ?_, hz⟩
      simp only [disjointPairs, mem_filter, mem_product]
      exact ⟨⟨he, he'⟩, hd⟩
  have h3' : (stsCard (fun B => ¬Good R B) : ℚ) ≤
      stsCard (fun B => ∃ T ∈ R.powersetCard 3, T ∈ B) + stsCard (fun B => ∃ p ∈ disjointPairs R, SameThird p B) := by exact_mod_cast h3
  have h4 : varrho (Fintype.card α) R.card * S = R.card.choose 3 * x + 3 * R.card.choose 4 * x := by
    rw [varrho, hx]; ring
  rw [h4]
  linarith

/-- **Pattern lemma, equation (2.1)**, over an arbitrary finite point set. -/
theorem pattern_bounds_general (τ : ReservePattern R) :
    (1 - varrho (Fintype.card α) R.card) * stsCount (Fintype.card α) ≤
        (((Fintype.card α - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ∧
      (((Fintype.card α - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ≤
        stsCount (Fintype.card α) := by
  have h1 : (stsCard (Good R) : ℚ) + stsCard (fun B => ¬Good R B) =
      stsCount (Fintype.card α) := by exact_mod_cast stsCard_add_not (Good R)
  have h2 := stsCard_not_good_le R
  have h3 : (stsCard (Good R) : ℚ) =
      (((Fintype.card α - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ := by
    exact_mod_cast stsCard_good τ
  refine ⟨?_, by exact_mod_cast descFactorial_mul_QH_le τ⟩
  rw [← h3]
  linarith

omit [Fintype α] in
/-- For `H = 3` the only way to violate the pattern is a block equal to the reserve. -/
lemma not_good_iff_of_card_eq_three (hR : R.card = 3) {B : Finset (Finset α)} (hB : IsSTS B) :
    ¬Good R B ↔ R ∈ B := by
  constructor
  · intro hbad
    rcases (good_or hB).resolve_left hbad with ⟨T, hT, hTB⟩ | ⟨e, he, e', he', hd, -⟩
    · obtain ⟨hTR, hT3⟩ := mem_powersetCard.1 hT
      rwa [← eq_of_subset_of_card_le hTR (by rw [hR, hT3])]
    · obtain ⟨heR, he2⟩ := mem_powersetCard.1 he
      obtain ⟨heR', he2'⟩ := mem_powersetCard.1 he'
      have := card_le_card (union_subset heR heR')
      rw [card_union_of_disjoint hd, he2, he2', hR] at this
      omega
  · exact fun hRB hgood => hgood.notMem hB.isPacking
      (mem_powersetCard.2 ⟨Subset.refl R, hR⟩) hRB

/-- **The exact identity for a reserve of three points**, over an arbitrary finite point set. -/
theorem finite_ledger_general (hR : R.card = 3) (τ : ReservePattern R) :
    ((Fintype.card α : ℚ) - 3) / ((Fintype.card α : ℚ) - 2) * stsCount (Fintype.card α) =
      (((Fintype.card α - 3).descFactorial 3 : ℕ) : ℚ) * QH τ := by
  have h1 : (stsCard (Good R) : ℚ) + stsCard (fun B => ¬Good R B) =
      stsCount (Fintype.card α) := by exact_mod_cast stsCard_add_not (Good R)
  have h2 : stsCard (fun B => ¬Good R B) = stsCard (fun B => R ∈ B) :=
    stsCard_congr fun B hB => not_good_iff_of_card_eq_three hR hB
  have h3 : (stsCard (Good R) : ℚ) =
      (((Fintype.card α - 3).descFactorial 3 : ℕ) : ℚ) * QH τ := by
    have := stsCard_good τ
    rw [hR, show Nat.choose 3 2 = 3 by decide] at this
    exact_mod_cast this
  rw [h2, card_block_inside hR] at h1
  have hn : (3 : ℚ) ≤ Fintype.card α := by
    have : R.card ≤ Fintype.card α := card_le_univ R
    rw [hR] at this
    exact_mod_cast this
  have hne : ((Fintype.card α : ℚ) - 2) ≠ 0 := by linarith
  rw [← h3, eq_sub_of_add_eq h1]
  field_simp
  ring

end Bounds

/-! ### The factorization -/

section Factorization

variable [Fintype α]

/-- `Q_H = a_I · ℙ_I(d = d^*) · 𝔼_I[col_τ(𝓛) | d = d^*]`, exactly. If no pinned packing exists, both
sides vanish. -/
theorem QH_factorization (τ : ReservePattern R) :
    (QH τ : ℚ) = aI R * pinProb τ * pinnedMeanCol τ := by
  rw [QH_eq_sum_col, pinProb, pinnedMeanCol]
  push_cast
  set s : ℚ := ∑ P : PinnedPacking τ, (col τ (leaveGraph P.1.1) : ℚ) with hs
  by_cases h0 : Fintype.card (PinnedPacking τ) = 0
  · have : IsEmpty (PinnedPacking τ) := Fintype.card_eq_zero_iff.1 h0
    rw [h0, hs, univ_eq_empty, sum_empty]
    simp
  · have h1 : (Fintype.card (PinnedPacking τ) : ℚ) ≠ 0 := by exact_mod_cast h0
    have h2 : (aI R : ℚ) ≠ 0 := by
      have : Fintype.card (PinnedPacking τ) ≤ aI R := Fintype.card_subtype_le _
      have h3 : 0 < aI R := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) this
      exact_mod_cast h3.ne'
    field_simp

/-- The number of packings at the level of the pattern lemma is `a_I(N)`. -/
theorem aI_eq (R : Finset α) :
    aI R = partialStsCount (Fintype.card α - R.card)
      (level (Fintype.card α - R.card) R.card) := by
  rw [aI, card_packingOn, card_outside]

end Factorization

/-! ### The statements for `Fin n` -/

section Fin

variable {n : ℕ} {R : Finset (Fin n)}

/-- **Lemma 2.1 (Pattern lemma), equation (2.1).** For every reserve `R ⊆ [n]` of `H` points and
every injection `τ` from its pairs to the complement,
`(1 - ϱ) S_n ≤ (N)_m Q_H ≤ S_n` with `ϱ = (C(H,3) + 3 C(H,4)) / (n - 2)`. The hypotheses `n ≥ 7`
and `n` admissible of the paper are not needed, and `m ≤ N` follows from the existence of `τ`. -/
theorem pattern_bounds (τ : ReservePattern R) :
    (1 - varrho n R.card) * stsCount n ≤
        (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ∧
      (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ≤ stsCount n := by
  simpa only [Fintype.card_fin] using pattern_bounds_general τ

/-- **Equation (2.6), first form.** `(n - 3) / (n - 2) · S_n = (N)_3 Q_3`, exactly. -/
theorem finite_ledger (hR : R.card = 3) (τ : ReservePattern R) :
    ((n : ℚ) - 3) / ((n : ℚ) - 2) * stsCount n =
      (((n - 3).descFactorial 3 : ℕ) : ℚ) * QH τ := by
  simpa only [Fintype.card_fin] using finite_ledger_general hR τ

/-- **Equation (2.6).**
`(n - 3) / (n - 2) · S_n = (N)_3 · a_I · ℙ_I(d = d^*) · 𝔼_I[col_τ(𝓛) | d = d^*]`, exactly. -/
theorem finite_ledger_factorized (hR : R.card = 3) (τ : ReservePattern R) :
    ((n : ℚ) - 3) / ((n : ℚ) - 2) * stsCount n =
      (((n - 3).descFactorial 3 : ℕ) : ℚ) * partialStsCount (n - 3) (level (n - 3) 3) *
        pinProb τ * pinnedMeanCol τ := by
  have h : aI R = partialStsCount (n - 3) (level (n - 3) 3) := by
    have := aI_eq R
    rwa [Fintype.card_fin, hR] at this
  rw [finite_ledger hR τ, QH_factorization, h]
  ring

end Fin

end StsV4
