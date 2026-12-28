module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Tactic

/-!
# Steiner triple systems, packings, leaves and reserve patterns

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Core definitions for the formalization of *The Asymptotic Number of Steiner Triple Systems*
(v5.0, Concept DOI 10.5281/zenodo.25651760), together with the finite combinatorics that every later module
uses. All definitions are made over an arbitrary finite point type `α`; the numbered objects of the
paper are the specializations to `Fin n`.

* `IsSTS`, `IsPacking`: the two block conditions; `SteinerTripleSystem n`, `PartialSTS N l`.
* `leaveGraph`, `leaveEdges`, `leaveDeg`: the leave `𝓛(𝓟)` of a packing.
* `ReservePattern R`: injections `τ` from the pairs of the reserve `R` to its complement.
* `palette τ r` (the set `U_r`), `dStar τ` (the list `d^*`), `col τ G` (the number `col_τ(G)`).
* `QH τ`: the number of systems that contain `e ∪ {τ e}` for every pair `e ⊆ R`.
-/

@[expose] public section

namespace StsV4

open Finset

variable {α β : Type*}

/-! ### Block systems -/

/-- A packing: a set of `3`-element blocks such that every pair of distinct points lies in at most
one block. -/
def IsPacking (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
    ∀ u v : α, u ≠ v → ∀ b ∈ B, ∀ b' ∈ B, u ∈ b → v ∈ b → u ∈ b' → v ∈ b' → b = b'

/-- A Steiner triple system: a set of `3`-element blocks such that every pair of distinct points
lies in exactly one block. -/
def IsSTS (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧ ∀ u v : α, u ≠ v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

/-- Steiner triple systems on the point set `α`. -/
abbrev STSOn (α : Type*) := {B : Finset (Finset α) // IsSTS B}

/-- Packings with exactly `l` blocks on the point set `α`. -/
abbrev PackingOn (α : Type*) (l : ℕ) := {B : Finset (Finset α) // IsPacking B ∧ B.card = l}

/-- Steiner triple systems on `Fin n`. -/
abbrev SteinerTripleSystem (n : ℕ) := STSOn (Fin n)

/-- Partial Steiner triple systems on `Fin N` with `l` blocks. -/
abbrev PartialSTS (N l : ℕ) := PackingOn (Fin N) l

noncomputable instance [Fintype α] : Fintype (STSOn α) := Fintype.ofFinite _

noncomputable instance [Fintype α] (l : ℕ) : Fintype (PackingOn α l) := Fintype.ofFinite _

/-- The number `S_n` of Steiner triple systems on `n` labelled points. -/
noncomputable def stsCount (n : ℕ) : ℕ := Fintype.card (SteinerTripleSystem n)

/-- The number `a_l(N)` of packings with `l` blocks on `N` labelled points. -/
noncomputable def partialStsCount (N l : ℕ) : ℕ := Fintype.card (PartialSTS N l)

lemma IsSTS.isPacking {B : Finset (Finset α)} (h : IsSTS B) : IsPacking B :=
  ⟨h.1, fun u v huv _ hb _ hb' hu hv hu' hv' =>
    (h.2 u v huv).unique ⟨hb, hu, hv⟩ ⟨hb', hu', hv'⟩⟩

/-- Two blocks of a packing with two common points are equal. -/
lemma IsPacking.eq_of_mem {B : Finset (Finset α)} (h : IsPacking B) {b b' : Finset α} (hb : b ∈ B)
    (hb' : b' ∈ B) {u v : α} (huv : u ≠ v) (hu : u ∈ b) (hv : v ∈ b) (hu' : u ∈ b')
    (hv' : v ∈ b') : b = b' :=
  h.2 u v huv b hb b' hb' hu hv hu' hv'

lemma exists_third [DecidableEq α] {b : Finset α} (hb : b.card = 3) {u v : α} (huv : u ≠ v)
    (hu : u ∈ b) (hv : v ∈ b) : ∃ w, w ≠ u ∧ w ≠ v ∧ b = {u, v, w} := by
  have h1 : ((b.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv⟩), card_erase_of_mem hu, hb]
  obtain ⟨w, hw⟩ := card_eq_one.1 h1
  have hwm : w ∈ (b.erase u).erase v := by rw [hw]; exact mem_singleton_self w
  simp only [mem_erase] at hwm
  refine ⟨w, hwm.2.1, hwm.1, ?_⟩
  rw [← hw, insert_erase (mem_erase.2 ⟨huv.symm, hv⟩), insert_erase hu]

lemma card_triple [DecidableEq α] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 :=
  card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩

lemma ne_of_card_triple [DecidableEq α] {x y z : α} (h : ({x, y, z} : Finset α).card = 3) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_two (a := x) (b := z)
    simp only [insert_eq_of_mem (mem_insert_self x {z})] at h
    omega
  · have := card_le_two (a := y) (b := x)
    rw [insert_eq_of_mem (by simp)] at h
    omega
  · have := card_le_two (a := x) (b := y)
    simp only [insert_eq_of_mem (mem_singleton_self y)] at h
    omega

/-! ### The leave -/

/-- The leave of a set of blocks: the graph of all pairs that are not covered by a block. -/
def leaveGraph (B : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∀ b ∈ B, ¬(u ∈ b ∧ v ∈ b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun b hb hh => h.2 b hb hh.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq α] (B : Finset (Finset α)) : DecidableRel (leaveGraph B).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma leaveGraph_adj {B : Finset (Finset α)} {u v : α} :
    (leaveGraph B).Adj u v ↔ u ≠ v ∧ ∀ b ∈ B, ¬(u ∈ b ∧ v ∈ b) := Iff.rfl

section Leave

variable [Fintype α] [DecidableEq α]

/-- The edges of the leave, as a finite set of unordered pairs. -/
def leaveEdges (B : Finset (Finset α)) : Finset (Sym2 α) := (leaveGraph B).edgeFinset

/-- The degree `d_v` of the point `v` in the leave. -/
def leaveDeg (B : Finset (Finset α)) (v : α) : ℕ := (leaveGraph B).degree v

/-- Every block through `v` covers two of the `|α| - 1` pairs at `v`. -/
theorem leaveDeg_add {B : Finset (Finset α)} (h : IsPacking B) (v : α) :
    leaveDeg B v + 2 * (B.filter (fun b => v ∈ b)).card = Fintype.card α - 1 := by
  have hdisj : Disjoint ((leaveGraph B).neighborFinset v)
      ((B.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨b, hb, hwb⟩ := mem_biUnion.1 hw'
    exact hw.2 b (mem_filter.1 hb).1 ⟨(mem_filter.1 hb).2, (mem_erase.1 hwb).2⟩
  have hunion : (leaveGraph B).neighborFinset v ∪
      (B.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v) = univ.erase v := by
    ext w
    simp only [mem_union, SimpleGraph.mem_neighborFinset, mem_biUnion, mem_filter, mem_erase,
      mem_univ, and_true, leaveGraph_adj]
    constructor
    · rintro (h1 | ⟨b, -, h1, -⟩)
      · exact h1.1.symm
      · exact h1
    · intro hwv
      by_cases hc : ∃ b ∈ B, v ∈ b ∧ w ∈ b
      · obtain ⟨b, hb, hv, hw⟩ := hc
        exact Or.inr ⟨b, ⟨hb, hv⟩, hwv, hw⟩
      · push Not at hc
        exact Or.inl ⟨hwv.symm, fun b hb hh => hc b hb hh.1 hh.2⟩
  have hbi : ((B.filter (fun b => v ∈ b)).biUnion (fun b => b.erase v)).card =
      2 * (B.filter (fun b => v ∈ b)).card := by
    rw [card_biUnion]
    · rw [sum_const_nat (m := 2), mul_comm]
      intro b hb
      rw [card_erase_of_mem (mem_filter.1 hb).2, h.1 b (mem_filter.1 hb).1]
    · intro b hb b' hb' hne
      refine Finset.disjoint_left.2 fun w hw hw' => ?_
      exact hne (h.eq_of_mem (mem_filter.1 hb).1 (mem_filter.1 hb').1 (mem_erase.1 hw).1
        (mem_erase.1 hw).2 (mem_filter.1 hb).2 (mem_erase.1 hw').2 (mem_filter.1 hb').2)
  have := card_union_of_disjoint hdisj
  rw [hunion, hbi, card_erase_of_mem (mem_univ v), card_univ,
    SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this.symm

/-- Summing over all points: the degrees of the leave and the blocks account for all ordered
pairs. -/
theorem sum_leaveDeg_add {B : Finset (Finset α)} (h : IsPacking B) :
    ∑ v, leaveDeg B v + 6 * B.card = Fintype.card α * (Fintype.card α - 1) := by
  have h1 : ∑ v : α, (B.filter (fun b => v ∈ b)).card = B.card * 3 := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset α)) (t := B)
      (fun (v : α) (b : Finset α) => v ∈ b)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, sum_const_nat (m := 3)]
    intro b hb
    rw [filter_mem_eq_inter, univ_inter, h.1 b hb]
  have h2 : ∑ v : α, (leaveDeg B v + 2 * (B.filter (fun b => v ∈ b)).card) =
      Fintype.card α * (Fintype.card α - 1) := by
    rw [sum_congr rfl (fun v _ => leaveDeg_add h v), sum_const, card_univ, smul_eq_mul]
  rw [sum_add_distrib, ← mul_sum, h1] at h2
  omega

/-- Edge count of the leave, in additive form. -/
theorem two_mul_card_leaveEdges_add {B : Finset (Finset α)} (h : IsPacking B) :
    2 * (leaveEdges B).card + 6 * B.card = Fintype.card α * (Fintype.card α - 1) := by
  rw [← sum_leaveDeg_add h]
  congr 1
  exact ((leaveGraph B).sum_degrees_eq_twice_card_edges).symm

/-- The leave of a packing with `l` blocks on `N` points has `N (N - 1) / 2 - 3 l` edges. -/
theorem card_leaveEdges {l : ℕ} (P : PackingOn α l) :
    (leaveEdges P.1).card = Fintype.card α * (Fintype.card α - 1) / 2 - 3 * l := by
  have := two_mul_card_leaveEdges_add P.2.1
  rw [P.2.2] at this
  omega

theorem partialSTS_card_leaveEdges {N l : ℕ} (P : PartialSTS N l) :
    (leaveEdges P.1).card = N * (N - 1) / 2 - 3 * l := by
  simpa using card_leaveEdges P

omit [Fintype α] [DecidableEq α] in
/-- A packing is a Steiner triple system if and only if its leave has no edges. -/
theorem isSTS_iff_leaveGraph_eq_bot {B : Finset (Finset α)} (h : IsPacking B) :
    IsSTS B ↔ leaveGraph B = ⊥ := by
  constructor
  · intro hs
    ext u v
    simp only [leaveGraph_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨huv, hno⟩
    obtain ⟨b, ⟨hb, hu, hv⟩, -⟩ := hs.2 u v huv
    exact hno b hb ⟨hu, hv⟩
  · intro hbot
    refine ⟨h.1, fun u v huv => ?_⟩
    have hn : ¬(leaveGraph B).Adj u v := by rw [hbot]; exact id
    rw [leaveGraph_adj] at hn
    push Not at hn
    obtain ⟨b, hb, hu, hv⟩ := hn huv
    exact ⟨b, ⟨hb, hu, hv⟩, fun b' hb' => h.eq_of_mem hb'.1 hb huv hb'.2.1 hb'.2.2 hu hv⟩

/-- Six times the number of blocks of a Steiner triple system on `n` points is `n (n - 1)`. -/
theorem IsSTS.six_mul_card {B : Finset (Finset α)} (h : IsSTS B) :
    6 * B.card = Fintype.card α * (Fintype.card α - 1) := by
  have h1 := two_mul_card_leaveEdges_add h.isPacking
  have h2 : (leaveEdges B).card = 0 := by
    rw [leaveEdges, card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
    exact (isSTS_iff_leaveGraph_eq_bot h.isPacking).1 h
  omega

/-- A Steiner triple system of order `n` has `n (n - 1) / 6` blocks. -/
theorem sts_card_blocks {n : ℕ} (B : SteinerTripleSystem n) : B.1.card = n * (n - 1) / 6 := by
  have := B.2.six_mul_card
  rw [Fintype.card_fin] at this
  omega

/-- Every point of a Steiner triple system lies in `(n - 1) / 2` blocks. -/
theorem IsSTS.two_mul_card_blocks_at {B : Finset (Finset α)} (h : IsSTS B) (v : α) :
    2 * (B.filter (fun b => v ∈ b)).card = Fintype.card α - 1 := by
  have h1 := leaveDeg_add h.isPacking v
  have h2 : leaveDeg B v = 0 := by
    rw [leaveDeg, ← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero,
      eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, (isSTS_iff_leaveGraph_eq_bot h.isPacking).1 h] at hw
    exact hw
  omega

/-- The easy half of Kirkman's theorem: the order of a Steiner triple system is `1` or `3`
modulo `6` (or the point set is empty). -/
theorem admissible_of_isSTS {n : ℕ} (hn : 0 < n) (B : SteinerTripleSystem n) :
    n % 6 = 1 ∨ n % 6 = 3 := by
  have h1 := B.2.six_mul_card
  have h2 := B.2.two_mul_card_blocks_at (⟨0, hn⟩ : Fin n)
  rw [Fintype.card_fin] at h1 h2
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨(n - 1) / 2, by omega⟩
  subst hk
  have h3 : 3 * B.1.card = (2 * k + 1) * k := by
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this] at h1
    nlinarith
  have h4 : k % 3 = 0 ∨ k % 3 = 1 := by
    have h5 : ((2 * k + 1) * k) % 3 = 0 := by omega
    have h6 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h6 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 2 k, h] at h5
      norm_num at h5
  omega

end Leave

/-! ### Relabelling the points -/

/-- The action of a bijection of point sets on sets of blocks. -/
def relabel (σ : α ≃ β) : Finset (Finset α) ≃ Finset (Finset β) := σ.finsetCongr.finsetCongr

lemma mem_relabel (σ : α ≃ β) {B : Finset (Finset α)} {b : Finset β} :
    b ∈ relabel σ B ↔ b.map σ.symm.toEmbedding ∈ B := by
  constructor
  · intro h
    simp only [relabel, Equiv.finsetCongr_apply, mem_map_equiv] at h
    exact h
  · intro h
    simp only [relabel, Equiv.finsetCongr_apply, mem_map_equiv]
    exact h

lemma map_mem_relabel (σ : α ≃ β) {B : Finset (Finset α)} {b : Finset α} :
    b.map σ.toEmbedding ∈ relabel σ B ↔ b ∈ B := by
  rw [mem_relabel, map_map]
  have : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl α := by
    ext x; simp
  rw [this, map_refl]

@[simp] lemma relabel_symm_apply (σ : α ≃ β) (B : Finset (Finset β)) :
    (relabel σ).symm B = relabel σ.symm B := rfl

@[simp] lemma card_relabel (σ : α ≃ β) (B : Finset (Finset α)) :
    (relabel σ B).card = B.card := by
  simp [relabel, Equiv.finsetCongr_apply]

lemma IsPacking.relabel {B : Finset (Finset α)} (h : IsPacking B) (σ : α ≃ β) :
    IsPacking (relabel σ B) := by
  refine ⟨fun b hb => ?_, fun u v huv b hb b' hb' hu hv hu' hv' => ?_⟩
  · have := h.1 _ ((mem_relabel σ).1 hb)
    rwa [card_map] at this
  · have key := h.eq_of_mem ((mem_relabel σ).1 hb) ((mem_relabel σ).1 hb')
      (u := σ.symm u) (v := σ.symm v) (fun hh => huv (σ.symm.injective hh))
      (mem_map_of_mem _ hu) (mem_map_of_mem _ hv) (mem_map_of_mem _ hu') (mem_map_of_mem _ hv')
    exact map_injective _ key

lemma IsSTS.relabel {B : Finset (Finset α)} (h : IsSTS B) (σ : α ≃ β) :
    IsSTS (relabel σ B) := by
  refine ⟨(h.isPacking.relabel σ).1, fun u v huv => ?_⟩
  obtain ⟨b, ⟨hb, hu, hv⟩, -⟩ := h.2 (σ.symm u) (σ.symm v) (fun hh => huv (σ.symm.injective hh))
  have hu' : u ∈ b.map σ.toEmbedding := by rw [mem_map_equiv]; exact hu
  have hv' : v ∈ b.map σ.toEmbedding := by rw [mem_map_equiv]; exact hv
  exact ⟨b.map σ.toEmbedding, ⟨(map_mem_relabel σ).2 hb, hu', hv'⟩, fun b' hb' =>
    (h.isPacking.relabel σ).eq_of_mem hb'.1 ((map_mem_relabel σ).2 hb) huv hb'.2.1 hb'.2.2 hu' hv'⟩

lemma isSTS_relabel_iff (σ : α ≃ β) {B : Finset (Finset α)} :
    IsSTS (relabel σ B) ↔ IsSTS B := by
  refine ⟨fun h => ?_, fun h => h.relabel σ⟩
  have := h.relabel σ.symm
  rwa [← relabel_symm_apply, Equiv.symm_apply_apply] at this

lemma isPacking_relabel_iff (σ : α ≃ β) {B : Finset (Finset α)} :
    IsPacking (relabel σ B) ↔ IsPacking B := by
  refine ⟨fun h => ?_, fun h => h.relabel σ⟩
  have := h.relabel σ.symm
  rwa [← relabel_symm_apply, Equiv.symm_apply_apply] at this

/-- Relabelling is a bijection between Steiner triple systems. -/
def stsRelabel (σ : α ≃ β) : STSOn α ≃ STSOn β :=
  (relabel σ).subtypeEquiv fun _ => (isSTS_relabel_iff σ).symm

/-- Relabelling is a bijection between packings with `l` blocks. -/
def packingRelabel (σ : α ≃ β) (l : ℕ) : PackingOn α l ≃ PackingOn β l :=
  (relabel σ).subtypeEquiv fun B => by rw [isPacking_relabel_iff, card_relabel]

lemma leaveGraph_relabel (σ : α ≃ β) (B : Finset (Finset α)) (u v : α) :
    (leaveGraph (relabel σ B)).Adj (σ u) (σ v) ↔ (leaveGraph B).Adj u v := by
  simp only [leaveGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  refine and_congr_right fun _ => ⟨fun h b hb hh => ?_, fun h b hb hh => ?_⟩
  · exact h _ ((map_mem_relabel σ).2 hb) ⟨mem_map_of_mem _ hh.1, mem_map_of_mem _ hh.2⟩
  · refine h _ ((mem_relabel σ).1 hb) ⟨?_, ?_⟩
    · simpa using hh.1
    · simpa using hh.2

/-- Relabelling is an isomorphism of leaves. -/
def leaveIso (σ : α ≃ β) (B : Finset (Finset α)) : leaveGraph B ≃g leaveGraph (relabel σ B) where
  toEquiv := σ
  map_rel_iff' := leaveGraph_relabel σ B _ _

section Counts

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma leaveDeg_relabel (σ : α ≃ β) (B : Finset (Finset α)) (v : α) :
    leaveDeg (relabel σ B) (σ v) = leaveDeg B v :=
  (leaveIso σ B).degree_eq v

omit [DecidableEq α] in
/-- The number of Steiner triple systems depends only on the number of points. -/
theorem card_stsOn : Fintype.card (STSOn α) = stsCount (Fintype.card α) :=
  Fintype.card_congr (stsRelabel (Fintype.equivFin α))

omit [DecidableEq α] in
/-- The number of packings with `l` blocks depends only on the number of points. -/
theorem card_packingOn (l : ℕ) :
    Fintype.card (PackingOn α l) = partialStsCount (Fintype.card α) l :=
  Fintype.card_congr (packingRelabel (Fintype.equivFin α) l)

end Counts

/-! ### Reserve patterns -/

/-- The complement `V` of the reserve `R`, as a type. -/
abbrev Outside (R : Finset α) := {v : α // v ∉ R}

/-- A reserve pattern: an injection `τ` from the pairs of points of `R` to `V`. -/
abbrev ReservePattern (R : Finset α) := (R.powersetCard 2) ↪ Outside R

section Reserve

variable [DecidableEq α] {R : Finset α}

/-- The block `e ∪ {τ e}` that the pattern prescribes for the pair `e`. -/
def patternBlock (τ : ReservePattern R) (e : R.powersetCard 2) : Finset α :=
  insert (τ e : α) (e : Finset α)

/-- `B` contains the block `e ∪ {τ e}` for every pair `e ⊆ R`. -/
def Realizes (τ : ReservePattern R) (B : Finset (Finset α)) : Prop :=
  ∀ e, patternBlock τ e ∈ B

/-- The set `D_r = {τ(r r') : r' ∈ R \ {r}}` of points that the colour `r` misses. -/
def missed (τ : ReservePattern R) (r : R) : Set (Outside R) := {v | ∃ e, (r : α) ∈ e.1 ∧ τ e = v}

/-- The palette `U_r = V \ D_r`. -/
def palette (τ : ReservePattern R) (r : R) : Set (Outside R) := (missed τ r)ᶜ

open Classical in
/-- The prescribed degree list `d^*`: `H - 2` on the image of `τ` and `H` elsewhere. -/
noncomputable def dStar (τ : ReservePattern R) (v : Outside R) : ℕ :=
  if v ∈ Set.range τ then R.card - 2 else R.card

/-- `M` is a family of pairwise edge-disjoint matchings with union `G`, and `M r` is a perfect
matching of the palette `U_r`: the union of the matchings is `G`; the matchings are pairwise
edge-disjoint; every edge of `M r` lies in the palette; every point of the palette is matched exactly
once by `M r`. (A plain conjunction, so that the copy in `PalomarChallenge` is definitionally
equal.) -/
def IsReserveColouring (τ : ReservePattern R) (G : SimpleGraph (Outside R))
    (M : R → SimpleGraph (Outside R)) : Prop :=
  (∀ v w, G.Adj v w ↔ ∃ r, (M r).Adj v w) ∧
  (∀ r r' v w, (M r).Adj v w → (M r').Adj v w → r = r') ∧
  (∀ r v w, (M r).Adj v w → v ∈ palette τ r) ∧
  (∀ r v, v ∈ palette τ r → ∃! w, (M r).Adj v w)

namespace IsReserveColouring

variable {τ : ReservePattern R} {G : SimpleGraph (Outside R)} {M : R → SimpleGraph (Outside R)}

omit [DecidableEq α] in
lemma union (h : IsReserveColouring τ G M) (v w) : G.Adj v w ↔ ∃ r, (M r).Adj v w := h.1 v w

omit [DecidableEq α] in
lemma disjoint (h : IsReserveColouring τ G M) (r r' v w) (h1 : (M r).Adj v w)
    (h2 : (M r').Adj v w) : r = r' := h.2.1 r r' v w h1 h2

omit [DecidableEq α] in
lemma support (h : IsReserveColouring τ G M) (r v w) (h1 : (M r).Adj v w) : v ∈ palette τ r :=
  h.2.2.1 r v w h1

omit [DecidableEq α] in
lemma perfect (h : IsReserveColouring τ G M) (r v) (h1 : v ∈ palette τ r) :
    ∃! w, (M r).Adj v w := h.2.2.2 r v h1

end IsReserveColouring

/-- The reserve colourings of `G` that are compatible with `τ`. -/
abbrev ReserveColouring (τ : ReservePattern R) (G : SimpleGraph (Outside R)) :=
  {M : R → SimpleGraph (Outside R) // IsReserveColouring τ G M}

/-- The Steiner triple systems that realize the pattern `τ`. -/
abbrev PatternSTS (τ : ReservePattern R) := {B : Finset (Finset α) // IsSTS B ∧ Realizes τ B}

/-- The level `I` of the packings in the pattern lemma: `6 I = N (N - 1) - D` with
`D = N H - H (H - 1)`. -/
def level (N H : ℕ) : ℕ := (N * (N - 1) - (N * H - H * (H - 1))) / 6

variable [Fintype α]

noncomputable instance (τ : ReservePattern R) (G : SimpleGraph (Outside R)) :
    Fintype (ReserveColouring τ G) := Fintype.ofFinite _

noncomputable instance (τ : ReservePattern R) : Fintype (PatternSTS τ) := Fintype.ofFinite _

/-- The number `col_τ(G)` of reserve colourings of `G`. -/
noncomputable def col (τ : ReservePattern R) (G : SimpleGraph (Outside R)) : ℕ :=
  Fintype.card (ReserveColouring τ G)

/-- The number `Q_H` of Steiner triple systems that realize the pattern `τ`. -/
noncomputable def QH (τ : ReservePattern R) : ℕ := Fintype.card (PatternSTS τ)

/-- The packings on `V` at the level `I` whose leave has the degree list `d^*`. -/
abbrev PinnedPacking (τ : ReservePattern R) :=
  {P : PackingOn (Outside R) (level (Fintype.card (Outside R)) R.card) //
    ∀ v, leaveDeg P.1 v = dStar τ v}

noncomputable instance (τ : ReservePattern R) : Fintype (PinnedPacking τ) := Fintype.ofFinite _

/-- The number `a_I` of packings on `V` at the level of the pattern lemma. -/
noncomputable def aI (R : Finset α) : ℕ :=
  Fintype.card (PackingOn (Outside R) (level (Fintype.card (Outside R)) R.card))

/-- The probability `ℙ_I(d = d^*)` for a uniform packing at the level `I`. -/
noncomputable def pinProb (τ : ReservePattern R) : ℚ :=
  (Fintype.card (PinnedPacking τ) : ℚ) / aI R

/-- The conditional mean `𝔼_I[col_τ(𝓛) | d = d^*]`. -/
noncomputable def pinnedMeanCol (τ : ReservePattern R) : ℚ :=
  (∑ P : PinnedPacking τ, (col τ (leaveGraph P.1.1) : ℚ)) / Fintype.card (PinnedPacking τ)

lemma card_outside (R : Finset α) : Fintype.card (Outside R) = Fintype.card α - R.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- There are `(N)_m` reserve patterns. -/
lemma card_reservePattern (R : Finset α) :
    Fintype.card (ReservePattern R) =
      (Fintype.card α - R.card).descFactorial (R.card.choose 2) := by
  rw [Fintype.card_embedding_eq, card_outside, Fintype.card_coe, card_powersetCard]

/-- The degree list `d^*` has sum `D = N H - 2 m = N H - H (H - 1)`. -/
lemma sum_dStar_add (τ : ReservePattern R) :
    ∑ v : Outside R, dStar τ v + R.card * (R.card - 1) = Fintype.card (Outside R) * R.card := by
  classical
  have h1 : ∀ v : Outside R, dStar τ v + (if v ∈ Set.range τ then 2 else 0) = R.card := by
    intro v
    unfold dStar
    split_ifs with hv
    · obtain ⟨e, -⟩ := hv
      have he := mem_powersetCard.1 e.2
      have := card_le_card he.1
      omega
    · rfl
  have h2 : ∑ v : Outside R, (if v ∈ Set.range τ then 2 else 0) = R.card * (R.card - 1) := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have h3 : (univ.filter (fun v => v ∈ Set.range τ)) = univ.map τ := by
      ext v; simp
    rw [h3, card_map, card_univ, Fintype.card_coe, card_powersetCard, Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
  rw [← h2, ← sum_add_distrib, sum_congr rfl (fun v _ => h1 v), sum_const, card_univ, smul_eq_mul]

/-- A packing whose leave has the degree list `d^*` has `I` blocks. -/
lemma card_eq_level {τ : ReservePattern R} {P : Finset (Finset (Outside R))} (h : IsPacking P)
    (hd : ∀ v, leaveDeg P v = dStar τ v) :
    P.card = level (Fintype.card (Outside R)) R.card := by
  have h1 : ∑ v : Outside R, dStar τ v + 6 * P.card =
      Fintype.card (Outside R) * (Fintype.card (Outside R) - 1) := by
    rw [← sum_leaveDeg_add h, sum_congr rfl (fun v _ => hd v)]
  have h2 : ∑ v : Outside R, dStar τ v + R.card * (R.card - 1) =
      Fintype.card (Outside R) * R.card := sum_dStar_add τ
  unfold level
  generalize Fintype.card (Outside R) * (Fintype.card (Outside R) - 1) = a at *
  generalize Fintype.card (Outside R) * R.card = b at *
  generalize R.card * (R.card - 1) = c at *
  omega

end Reserve

end StsV4
