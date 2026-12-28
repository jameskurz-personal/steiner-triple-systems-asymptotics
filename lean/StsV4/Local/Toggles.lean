module

public import StsV4.Local.Prescription

/-!
# Paired toggles

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemma 4.5 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760),
for an arbitrary forbidden graph `F`. Section 4 is the case `F = ⊥`; Section 7 uses it for general `F`.

**The exchange principle.** `SwapEquiv T T'` says that two prescriptions use the same pairs, have the
same numbers of blocks and free pairs, and the same degrees `f_v`. Then
* `swap_mem_host`, `swapEquiv`: replacing the blocks of `T` by those of `T'` is a bijection between the
  packings in `Ω(F, d)` that satisfy `T` and those that satisfy `T'`;
* `SwapEquiv.compatible_iff`, `SwapEquiv.mainTerm_eq`, `SwapEquiv.hatMainTerm_eq`,
  `SwapEquiv.weight_eq`, `SwapEquiv.prob_eq`: compatibility, `M`, `M̂`, `w` and `ℙ` agree;
* `freeLeave_swap_adj_iff`: the free leaves differ only in the prescribed free pairs of `T` and `T'`;
* `SwapEquiv.prob_approx`: the version for a subfamily that is only almost preserved (Section 7.4).

**Toggles.** `toggle x a b I` prescribes a toggle at `x` from `a` to `b` with the interior `I`, and
`toggle x b a I.rev` is the reversed toggle.
* `IsPath.halfSwap`: one toggle preserves all data except the degrees of `a` and `b`.
* `paired_toggles`: a toggle at `x` from `a` to `b` and one at `y` from `b` to `a` give a `SwapEquiv`.
* `edge_comparison`, `block_comparison`: the two comparisons of Section 4.4.
* `sum_forward_eq_sum_reverse`, `markedEquiv` (edge comparison) and
  `sum_block_forward_eq_sum_reverse`, `blockMarkedEquiv` (block comparison): forward and reverse
  marked configurations correspond bijectively.
* `paired_toggles_change`: two toggles change the status of at most `4 (m + 2)` pairs.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Local

open Finset Prescription

variable {V : Type*} [DecidableEq V]

/-! ### Unions, sizes and the counting criterion for compatibility -/

namespace Prescription

/-- `S` consists of triangles and proper pairs. -/
def Proper (S : Prescription V) : Prop := (∀ b ∈ S.blocks, b.card = 3) ∧ ∀ e ∈ S.free, ¬e.IsDiag

lemma blockPairs_union (S T : Prescription V) :
    (S ∪ T).blockPairs = S.blockPairs ∪ T.blockPairs := by
  simp only [blockPairs, blocks_union, union_biUnion]

lemma pairs_union (S T : Prescription V) : (S ∪ T).pairs = S.pairs ∪ T.pairs := by
  ext e
  simp only [mem_pairs, mem_union, blockPairs_union, free_union]
  tauto

lemma union_assoc' (S T U : Prescription V) : S ∪ T ∪ U = S ∪ (T ∪ U) := by
  ext <;> simp

lemma union_comm' (S T : Prescription V) : S ∪ T = T ∪ S := by
  ext <;> simp [or_comm]

lemma union_right_comm' (S T U : Prescription V) : S ∪ T ∪ U = S ∪ U ∪ T := by
  rw [union_assoc', union_comm' T U, union_assoc']

@[simp] lemma union_empty' (S : Prescription V) : S ∪ ∅ = S := by
  ext <;> simp

lemma size_union_le (S T : Prescription V) : (S ∪ T).size ≤ S.size + T.size := by
  have h1 := card_union_le S.blocks T.blocks
  have h2 := card_union_le S.free T.free
  simp only [size, blocks_union, free_union]
  omega

@[simp] lemma size_pair (e : Sym2 V) : (pair e).size = 1 := by simp [size]
@[simp] lemma size_block (b : Finset V) : (block b).size = 1 := by simp [size]
@[simp] lemma size_empty : (∅ : Prescription V).size = 0 := by simp [size]

lemma Proper.union {S T : Prescription V} (hS : S.Proper) (hT : T.Proper) : (S ∪ T).Proper :=
  ⟨fun b hb => (mem_union.1 hb).elim (hS.1 b) (hT.1 b),
    fun e he => (mem_union.1 he).elim (hS.2 e) (hT.2 e)⟩

lemma free_subset_pairs (S : Prescription V) : S.free ⊆ S.pairs := subset_union_left

lemma pairsOf_subset_pairs {S : Prescription V} {b : Finset V} (hb : b ∈ S.blocks) :
    pairsOf b ⊆ S.pairs :=
  (subset_biUnion_of_mem pairsOf hb).trans subset_union_right

/-- Degrees add up over disjoint sets of free pairs. -/
lemma fdeg_union {S T : Prescription V} (h : Disjoint S.free T.free) (v : V) :
    (S ∪ T).fdeg v = S.fdeg v + T.fdeg v := by
  rw [fdeg, free_union, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; rfl

/-- All pairs of a prescription within `X` have both points in `X`. -/
lemma Within.mem_of_mem_pairs {S : Prescription V} {X : Finset V} (h : S.Within X) {e : Sym2 V}
    (he : e ∈ S.pairs) {v : V} (hv : v ∈ e) : v ∈ X := by
  rcases mem_pairs.1 he with he | he
  · exact h.2 e he v hv
  · induction e with | _ u w =>
    obtain ⟨-, b, hb, hu, hw⟩ := mem_blockPairs.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact h.1 b hb _ hu
    · exact h.1 b hb _ hw

lemma Within.mono {S : Prescription V} {X Y : Finset V} (h : S.Within X) (hXY : X ⊆ Y) :
    S.Within Y := ⟨fun b hb v hv => hXY (h.1 b hb v hv), fun e he v hv => hXY (h.2 e he v hv)⟩

lemma Within.union {S T : Prescription V} {X : Finset V} (hS : S.Within X) (hT : T.Within X) :
    (S ∪ T).Within X :=
  ⟨fun b hb => (mem_union.1 hb).elim (hS.1 b) (hT.1 b),
    fun e he => (mem_union.1 he).elim (hS.2 e) (hT.2 e)⟩

lemma within_pair {X : Finset V} {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    (pair s(u, v)).Within X := by
  refine ⟨by simp, fun e he w hw => ?_⟩
  rw [free_pair, mem_singleton] at he
  subst he
  rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption

lemma within_block {X : Finset V} {u v w : V} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) :
    (block {u, v, w}).Within X := by
  refine ⟨fun b hb z hz => ?_, by simp⟩
  rw [blocks_block, mem_singleton] at hb
  subst hb
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

lemma within_empty (X : Finset V) : (∅ : Prescription V).Within X := ⟨by simp, by simp⟩

/-- The points of a prescription. -/
def points (S : Prescription V) : Finset V :=
  S.blocks.biUnion id ∪ S.free.biUnion Sym2.toFinset

lemma within_points (S : Prescription V) : S.Within S.points :=
  ⟨fun b hb _ hv => mem_union_left _ (mem_biUnion.2 ⟨b, hb, hv⟩),
    fun e he _ hv => mem_union_right _ (mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩)⟩

lemma card_points_le {S : Prescription V} (h : S.Proper) : S.points.card ≤ 3 * S.size := by
  have h1 : (S.blocks.biUnion id).card ≤ S.blocks.card * 3 :=
    card_biUnion_le_card_mul _ _ _ fun b hb => (h.1 b hb).le
  have h2 : (S.free.biUnion Sym2.toFinset).card ≤ S.free.card * 2 :=
    card_biUnion_le_card_mul _ _ _ fun e he => (Sym2.card_toFinset_of_not_isDiag e (h.2 e he)).le
  have h3 := card_union_le (S.blocks.biUnion id) (S.free.biUnion Sym2.toFinset)
  rw [points, size]
  omega

end Prescription

lemma pairsOf_triple {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    pairsOf {u, v, w} = {s(u, v), s(u, w), s(v, w)} := by
  ext e
  induction e with | _ y z =>
  simp only [mk_mem_pairsOf, mem_insert, mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl⟩, h⟩ <;> simp_all
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [huv, huw, hvw, huv.symm, huw.symm, hvw.symm]

lemma card_pairsOf {b : Finset V} (hb : b.card = 3) : (pairsOf b).card = 3 := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := card_eq_three.1 hb
  rw [pairsOf_triple huv huw hvw, card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, Sym2.eq_iff] <;> tauto

lemma Compatible.proper' {F : SimpleGraph V} {S : Prescription V} (h : Compatible F S) :
    S.Proper := ⟨h.packing.1, h.proper⟩

/-- In a set of triangles that is not a packing some pair is counted twice. -/
lemma card_biUnion_pairsOf_lt {B : Finset (Finset V)} (hB : ∀ b ∈ B, b.card = 3)
    (h : ¬IsPacking B) : (B.biUnion pairsOf).card < 3 * B.card := by
  have h1 : ∃ u v, u ≠ v ∧ ∃ b ∈ B, ∃ b' ∈ B, u ∈ b ∧ v ∈ b ∧ u ∈ b' ∧ v ∈ b' ∧ b ≠ b' := by
    by_contra hn
    push Not at hn
    exact h ⟨hB, fun u v huv b hb b' hb' h1 h2 h3 h4 => hn u v huv b hb b' hb' h1 h2 h3 h4⟩
  obtain ⟨u, v, huv, b, hb, b', hb', h1, h2, h3, h4, hne⟩ := h1
  have h5 : B.biUnion pairsOf ⊆ (B.erase b).biUnion pairsOf ∪ (pairsOf b).erase s(u, v) := by
    intro e he
    obtain ⟨c, hc, hec⟩ := mem_biUnion.1 he
    by_cases hcb : c = b
    · subst hcb
      by_cases heu : e = s(u, v)
      · exact mem_union_left _ (mem_biUnion.2 ⟨b', mem_erase.2 ⟨hne.symm, hb'⟩, by
          rw [heu]; exact mk_mem_pairsOf.2 ⟨⟨h3, h4⟩, huv⟩⟩)
      · exact mem_union_right _ (mem_erase.2 ⟨heu, hec⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨c, mem_erase.2 ⟨hcb, hc⟩, hec⟩)
  have h6 : ((B.erase b).biUnion pairsOf).card ≤ (B.erase b).card * 3 :=
    card_biUnion_le_card_mul _ _ _ fun c hc => (card_pairsOf (hB c (mem_of_mem_erase hc))).le
  have h7 : ((pairsOf b).erase s(u, v)).card = 2 := by
    rw [card_erase_of_mem (mk_mem_pairsOf.2 ⟨⟨h1, h2⟩, huv⟩), card_pairsOf (hB b hb)]
  have h8 := (card_le_card h5).trans (card_union_le _ _)
  have h9 := card_erase_add_one hb
  omega

/-- **Counting criterion.** A prescription of triangles and proper pairs is compatible if and only if
it uses `|E| + 3 |ℬ|` different pairs and none of them is in `F`. -/
theorem compatible_iff_card {F : SimpleGraph V} {S : Prescription V} (hS : S.Proper) :
    Compatible F S ↔ S.pairs.card = S.free.card + 3 * S.blocks.card ∧
      ∀ u v, s(u, v) ∈ S.pairs → ¬F.Adj u v := by
  constructor
  · intro h
    refine ⟨?_, h.avoids⟩
    rw [Prescription.pairs, card_union_of_disjoint h.disjoint, blockPairs, card_biUnion,
      sum_congr rfl fun b hb => card_pairsOf (hS.1 b hb), sum_const, smul_eq_mul, mul_comm]
    intro b hb b' hb' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e
    induction e with | _ u v =>
    intro h1 h2
    obtain ⟨⟨h3, h4⟩, huv⟩ := mk_mem_pairsOf.1 h1
    obtain ⟨⟨h5, h6⟩, -⟩ := mk_mem_pairsOf.1 h2
    exact hne (h.packing.2 u v huv b hb b' hb' h3 h4 h5 h6)
  · rintro ⟨h, hF⟩
    have h1 : S.blockPairs.card ≤ S.blocks.card * 3 :=
      card_biUnion_le_card_mul _ _ _ fun b hb => (card_pairsOf (hS.1 b hb)).le
    have h2 := card_union_add_card_inter S.free S.blockPairs
    have h3 : (S.free ∪ S.blockPairs).card = S.free.card + 3 * S.blocks.card := h
    refine ⟨?_, hS.2, ?_, hF⟩
    · by_contra hn
      have h4 : S.blockPairs.card < 3 * S.blocks.card := card_biUnion_pairsOf_lt hS.1 hn
      omega
    · rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
      omega

/-- Prescriptions that use disjoint sets of pairs have no block and no free pair in common. -/
lemma disjoint_of_pairs {S T : Prescription V} (h : Disjoint S.pairs T.pairs) (hT : T.Proper) :
    Disjoint S.blocks T.blocks ∧ Disjoint S.free T.free := by
  refine ⟨?_, h.mono S.free_subset_pairs T.free_subset_pairs⟩
  rw [Finset.disjoint_left]
  intro b hb hb'
  have h1 : 0 < (pairsOf b).card := by rw [card_pairsOf (hT.1 b hb')]; norm_num
  obtain ⟨e, he⟩ := card_pos.1 h1
  exact Finset.disjoint_left.1 h (pairsOf_subset_pairs hb he) (pairsOf_subset_pairs hb' he)

/-! ### The exchange principle -/

/-- `T` and `T'` use the same pairs, and they have the same numbers of blocks and free pairs and the
same degrees `f_v`. -/
structure SwapEquiv (T T' : Prescription V) : Prop where
  proper : T.Proper
  proper' : T'.Proper
  pairs_eq : T.pairs = T'.pairs
  blocks_eq : T.blocks.card = T'.blocks.card
  free_eq : T.free.card = T'.free.card
  fdeg_eq : ∀ v, T.fdeg v = T'.fdeg v

namespace SwapEquiv

variable {T T' : Prescription V}

lemma symm (h : SwapEquiv T T') : SwapEquiv T' T :=
  ⟨h.proper', h.proper, h.pairs_eq.symm, h.blocks_eq.symm, h.free_eq.symm, fun v => (h.fdeg_eq v).symm⟩

lemma size_eq (h : SwapEquiv T T') : T.size = T'.size := by
  rw [size, size, h.blocks_eq, h.free_eq]

/-- Compatibility with any forbidden graph is preserved. -/
theorem compatible_iff (h : SwapEquiv T T') (F : SimpleGraph V) :
    Compatible F T ↔ Compatible F T' := by
  rw [compatible_iff_card h.proper, compatible_iff_card h.proper', h.pairs_eq, h.blocks_eq, h.free_eq]

/-- Compatibility with a forbidden graph and a degree list is preserved. -/
theorem compatibleWith_iff (h : SwapEquiv T T') (F : SimpleGraph V) (d : V → ℕ) :
    CompatibleWith F d T ↔ CompatibleWith F d T' := by
  simp only [CompatibleWith, h.compatible_iff F, h.fdeg_eq]

lemma weight_eq [Fintype V] (h : SwapEquiv T T') (r : ℝ) : weight r T = weight r T' := by
  rw [weight, weight, h.blocks_eq, h.free_eq]

/-- `M(T) = M(T')`. -/
theorem mainTerm_eq [Fintype V] (h : SwapEquiv T T') (F : SimpleGraph V) (d : V → ℕ) :
    mainTerm F d T = mainTerm F d T' :=
  mainTerm_congr (h.compatible_iff F) h.blocks_eq h.free_eq h.fdeg_eq

/-- `M̂(T) = M̂(T')`. -/
theorem hatMainTerm_eq [Fintype V] (h : SwapEquiv T T') (d : V → ℕ) :
    hatMainTerm d T = hatMainTerm d T' :=
  hatMainTerm_congr (h.compatible_iff ⊥) h.blocks_eq h.free_eq h.fdeg_eq h.pairs_eq

end SwapEquiv

/-- The blocks of `T` are replaced by those of `T'`. -/
def swapBlocks (T T' : Prescription V) (P : Finset (Finset V)) : Finset (Finset V) :=
  (P \ T.blocks) ∪ T'.blocks

section Swap

variable [Fintype V] {F : SimpleGraph V} {P : Finset (Finset V)} {T T' : Prescription V}

/-- A block of `P` that is not prescribed by `T` contains no pair of `T`. -/
lemma Holds.notMem_pairs (h : Holds F P T) (hP : IsPacking P) {b : Finset V} (hb : b ∈ P)
    (hbT : b ∉ T.blocks) {u v : V} (hu : u ∈ b) (hv : v ∈ b) (huv : u ≠ v) : s(u, v) ∉ T.pairs := by
  intro he
  rcases mem_pairs.1 he with he | he
  · exact (h.2 _ he : (freeLeave F P).Adj u v).1.2 b hb ⟨hu, hv⟩
  · obtain ⟨-, b', hb', hu', hv'⟩ := mem_blockPairs.1 he
    exact hbT (hP.2 u v huv b hb b' (h.1 hb') hu hv hu' hv' ▸ hb')

lemma pairs_of_block (hE : SwapEquiv T T') {b : Finset V} (hb : b ∈ T'.blocks) {u v : V} (hu : u ∈ b)
    (hv : v ∈ b) (huv : u ≠ v) : s(u, v) ∈ T.pairs := by
  rw [hE.pairs_eq]
  exact mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨huv, b, hb, hu, hv⟩))

lemma isPacking_swap (hE : SwapEquiv T T') (hP : IsPacking P) (h : Holds F P T)
    (hc : Compatible F T') : IsPacking (swapBlocks T T' P) := by
  have hkey : ∀ b ∈ P \ T.blocks, ∀ b' ∈ T'.blocks, ∀ u v : V, u ≠ v → u ∈ b → v ∈ b → u ∈ b' →
      v ∈ b' → False := fun b hb b' hb' u v huv h1 h2 h3 h4 =>
    h.notMem_pairs hP (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2 h1 h2 huv (pairs_of_block hE hb' h3 h4 huv)
  refine ⟨fun b hb => (mem_union.1 hb).elim (fun hb => hP.1 b (mem_sdiff.1 hb).1)
    (hc.packing.1 b), fun u v huv b hb b' hb' h1 h2 h3 h4 => ?_⟩
  rcases mem_union.1 hb with hb | hb <;> rcases mem_union.1 hb' with hb' | hb'
  · exact hP.2 u v huv b (mem_sdiff.1 hb).1 b' (mem_sdiff.1 hb').1 h1 h2 h3 h4
  · exact (hkey b hb b' hb' u v huv h1 h2 h3 h4).elim
  · exact (hkey b' hb' b hb u v huv h3 h4 h1 h2).elim
  · exact hc.packing.2 u v huv b hb b' hb' h1 h2 h3 h4

/-- **The free leave after the exchange:** the free pairs of `T` disappear and those of `T'` appear. -/
theorem freeLeave_swap_adj_iff (hE : SwapEquiv T T') (hP : IsPacking P) (h : Holds F P T)
    (hc : Compatible F T') (u v : V) : (freeLeave F (swapBlocks T T' P)).Adj u v ↔
      ((freeLeave F P).Adj u v ∧ s(u, v) ∉ T.free) ∨ s(u, v) ∈ T'.free := by
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.irrefl, false_and, false_or, false_iff]
    exact fun h1 => hc.proper _ h1 (by simp)
  by_cases hp : s(u, v) ∈ T.pairs
  · have h1 : ¬((freeLeave F P).Adj u v ∧ s(u, v) ∉ T.free) := fun h2 => h2.2 (h.mem_free hp h2.1)
    simp only [h1, false_or]
    have hp' : s(u, v) ∈ T'.pairs := hE.pairs_eq ▸ hp
    constructor
    · intro h2
      rcases mem_pairs.1 hp' with h3 | h3
      · exact h3
      · obtain ⟨-, b, hb, hu, hv⟩ := mem_blockPairs.1 h3
        exact absurd ⟨hu, hv⟩ (h2.1.2 b (mem_union_right _ hb))
    · intro h2
      refine ⟨⟨huv, fun b hb hbuv => ?_⟩, hc.avoids u v hp'⟩
      rcases mem_union.1 hb with hb | hb
      · exact h.notMem_pairs hP (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2 hbuv.1 hbuv.2 huv hp
      · exact Finset.disjoint_left.1 hc.disjoint h2
          (mem_blockPairs.2 ⟨huv, b, hb, hbuv.1, hbuv.2⟩)
  · have h1 : s(u, v) ∉ T.free := fun h2 => hp (mem_pairs.2 (Or.inl h2))
    have h2 : s(u, v) ∉ T'.free := fun h2 => hp (hE.pairs_eq ▸ mem_pairs.2 (Or.inl h2))
    simp only [h1, h2, not_false_iff, and_true, or_false]
    have h3 : ∀ S : Prescription V, S.pairs = T.pairs → ∀ b ∈ S.blocks, ¬(u ∈ b ∧ v ∈ b) :=
      fun S hS b hb hbuv => hp (hS ▸ mem_pairs.2 (Or.inr
        (mem_blockPairs.2 ⟨huv, b, hb, hbuv.1, hbuv.2⟩)))
    constructor
    · rintro ⟨⟨-, h4⟩, h5⟩
      refine ⟨⟨huv, fun b hb => ?_⟩, h5⟩
      by_cases hbT : b ∈ T.blocks
      · exact h3 T rfl b hbT
      · exact h4 b (mem_union_left _ (mem_sdiff.2 ⟨hb, hbT⟩))
    · rintro ⟨⟨-, h4⟩, h5⟩
      refine ⟨⟨huv, fun b hb => ?_⟩, h5⟩
      rcases mem_union.1 hb with hb | hb
      · exact h4 b (mem_sdiff.1 hb).1
      · exact h3 T' hE.pairs_eq.symm b hb

lemma holds_swap (hE : SwapEquiv T T') (hP : IsPacking P) (h : Holds F P T)
    (hc : Compatible F T') : Holds F (swapBlocks T T' P) T' := by
  refine ⟨subset_union_right, fun e => ?_⟩
  induction e with | _ u v =>
  exact fun he => (freeLeave_swap_adj_iff hE hP h hc u v).2 (Or.inr he)

/-- Exchanging back gives the original packing. -/
lemma swapBlocks_swapBlocks (hE : SwapEquiv T T') (hP : IsPacking P) (h : Holds F P T) :
    swapBlocks T' T (swapBlocks T T' P) = P := by
  have h1 : Disjoint (P \ T.blocks) T'.blocks := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨u, v, w, huv, -, -, rfl⟩ := card_eq_three.1 (hE.proper'.1 b hb')
    exact h.notMem_pairs hP (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2 (by simp) (by simp) huv
      (pairs_of_block hE hb' (by simp) (by simp) huv)
  rw [swapBlocks, swapBlocks, union_sdiff_right, sdiff_eq_self_of_disjoint h1,
    sdiff_union_of_subset h.1]

section Degrees

variable {d : V → ℕ}

lemma freeDeg_swap (hE : SwapEquiv T T') (hP : IsPacking P) (h : Holds F P T)
    (hc : Compatible F T') (v : V) : freeDeg F (swapBlocks T T' P) v = freeDeg F P v := by
  classical
  have key : ∀ (Q : Finset (Finset V)) (U : Prescription V), Holds F Q U →
      freeDeg F Q v = ((univ.filter fun w => (freeLeave F Q).Adj v w).filter
        fun w => s(v, w) ∉ U.free).card + U.fdeg v := by
    intro Q U hU
    have h2 : (univ.filter fun w => s(v, w) ∈ U.free) =
        ((univ.filter fun w => (freeLeave F Q).Adj v w).filter fun w => s(v, w) ∈ U.free) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hw => ⟨hU.2 _ hw, hw⟩, fun hw => hw.2⟩
    rw [← card_filter_free, h2, add_comm, card_filter_add_card_filter_not]
    simp only [freeDeg]
  rw [key _ T' (holds_swap hE hP h hc), key P T h, hE.fdeg_eq]
  congr 2
  ext w
  simp only [mem_filter, mem_univ, true_and, freeLeave_swap_adj_iff hE hP h hc]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl ⟨h1, h2⟩, fun h3 => h2 (h.mem_free ?_ h1)⟩
    rw [hE.pairs_eq]; exact mem_pairs.2 (Or.inl h3)

/-- **The exchange maps `Ω(F, d)` to itself.** -/
theorem swap_mem_host (hE : SwapEquiv T T') (hP : P ∈ host F d) (h : Holds F P T) :
    swapBlocks T T' P ∈ host F d ∧ Holds F (swapBlocks T T' P) T' := by
  obtain ⟨h1, h2, h3⟩ := mem_host.1 hP
  have hc : Compatible F T' := (hE.compatible_iff F).1 (h.compatible h1 h2)
  refine ⟨mem_host.2 ⟨isPacking_swap hE h1 h hc, fun u v huv => ?_, fun v => ?_⟩,
    holds_swap hE h1 h hc⟩
  · have h4 := h2 huv
    refine ⟨h4.1, fun b hb hbuv => ?_⟩
    rcases mem_union.1 hb with hb | hb
    · exact h4.2 b (mem_sdiff.1 hb).1 hbuv
    · exact hc.avoids u v (mem_pairs.2 (Or.inr
        (mem_blockPairs.2 ⟨h4.1, b, hb, hbuv.1, hbuv.2⟩))) huv
  · rw [freeDeg_swap hE h1 h hc, h3]

/-- **The exchange bijection** between the packings in `Ω(F, d)` that satisfy `T` and those that
satisfy `T'`. -/
def swapEquiv (hE : SwapEquiv T T') (F : SimpleGraph V) (d : V → ℕ) :
    {P // P ∈ host F d ∧ Holds F P T} ≃ {P // P ∈ host F d ∧ Holds F P T'} where
  toFun P := ⟨swapBlocks T T' P.1, swap_mem_host hE P.2.1 P.2.2⟩
  invFun P := ⟨swapBlocks T' T P.1, swap_mem_host hE.symm P.2.1 P.2.2⟩
  left_inv P := Subtype.ext (swapBlocks_swapBlocks hE (mem_host.1 P.2.1).1 P.2.2)
  right_inv P := Subtype.ext (swapBlocks_swapBlocks hE.symm (mem_host.1 P.2.1).1 P.2.2)

open Classical in
lemma sum_ind_eq_card (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V))) (S : Prescription V) :
    ∑ P ∈ 𝒬, ind F P S = ((𝒬.filter fun P => Holds F P S).card : ℝ) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : Holds F P S
  · rw [ind_of_holds h]; simp [h]
  · rw [ind_of_not_holds h]; simp [h]

/-- One direction of the comparison, for a subfamily `𝒬'` that is mapped into `𝒬`. -/
lemma card_holds_le {𝒬 𝒬' : Finset (Finset (Finset V))} (hE : SwapEquiv T T') (h𝒬 : 𝒬 ⊆ host F d)
    (hsub : 𝒬' ⊆ 𝒬) (hmap : ∀ P ∈ 𝒬', Holds F P T → swapBlocks T T' P ∈ 𝒬) :
    ∑ P ∈ 𝒬, ind F P T ≤ ∑ P ∈ 𝒬, ind F P T' + ((𝒬.card : ℝ) - 𝒬'.card) := by
  classical
  rw [sum_ind_eq_card, sum_ind_eq_card]
  have h1 : (𝒬'.filter fun P => Holds F P T).card ≤ (𝒬.filter fun P => Holds F P T').card := by
    refine card_le_card_of_injOn (swapBlocks T T') (fun P hP => ?_) fun P hP P' hP' he => ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 hP
      exact mem_filter.2 ⟨hmap P h2 h3, (swap_mem_host hE (h𝒬 (hsub h2)) h3).2⟩
    · obtain ⟨h2, h3⟩ := mem_filter.1 hP
      obtain ⟨h4, h5⟩ := mem_filter.1 hP'
      rw [← swapBlocks_swapBlocks hE (mem_host.1 (h𝒬 (hsub h2))).1 h3, he,
        swapBlocks_swapBlocks hE (mem_host.1 (h𝒬 (hsub h4))).1 h5]
  have h2 : (𝒬.filter fun P => Holds F P T).card ≤
      (𝒬'.filter fun P => Holds F P T).card + (𝒬 \ 𝒬').card := by
    refine (card_le_card fun P hP => ?_).trans (card_union_le _ _)
    obtain ⟨h3, h4⟩ := mem_filter.1 hP
    by_cases h5 : P ∈ 𝒬'
    · exact mem_union_left _ (mem_filter.2 ⟨h5, h4⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨h3, h5⟩)
  have h3 := card_sdiff_add_card_eq_card hsub
  have h4 : (𝒬.filter fun P => Holds F P T).card + 𝒬'.card ≤
      (𝒬.filter fun P => Holds F P T').card + 𝒬.card := by omega
  have h5 : ((𝒬.filter fun P => Holds F P T).card : ℝ) + 𝒬'.card ≤
      (𝒬.filter fun P => Holds F P T').card + 𝒬.card := by exact_mod_cast h4
  linarith

/-- **`ℙ(T) = ℙ(T')`** for the uniform law on `Ω(F, d)`. -/
theorem SwapEquiv.prob_eq (hE : SwapEquiv T T') (F : SimpleGraph V) (d : V → ℕ) :
    prob F (host F d) T = prob F (host F d) T' := by
  have h1 := card_holds_le (F := F) (d := d) hE Subset.rfl Subset.rfl
    fun P hP h => (swap_mem_host hE hP h).1
  have h2 := card_holds_le (F := F) (d := d) hE.symm Subset.rfl Subset.rfl
    fun P hP h => (swap_mem_host hE.symm hP h).1
  have h3 : ∑ P ∈ host F d, ind F P T = ∑ P ∈ host F d, ind F P T' :=
    le_antisymm (by linarith) (by linarith)
  rw [prob, prob, h3]

/-- **The exchange in a subfamily that is almost preserved.** Let `𝒬' ⊆ 𝒬 ⊆ Ω(F, d)`, and suppose that
the exchange maps packings in `𝒬'` to packings in `𝒬`, in both directions. Then the probabilities of
`T` and `T'` for the uniform law on `𝒬` differ by at most the proportion of `𝒬 \ 𝒬'`. In Section 7.4
these are the packings whose free leave is in `𝒢_{1/2}(F)` and in `𝒢_1(F)`. -/
theorem SwapEquiv.prob_approx {𝒬 𝒬' : Finset (Finset (Finset V))} (hE : SwapEquiv T T')
    (h𝒬 : 𝒬 ⊆ host F d) (hsub : 𝒬' ⊆ 𝒬)
    (hmap : ∀ P ∈ 𝒬', Holds F P T → swapBlocks T T' P ∈ 𝒬)
    (hmap' : ∀ P ∈ 𝒬', Holds F P T' → swapBlocks T' T P ∈ 𝒬) :
    |prob F 𝒬 T - prob F 𝒬 T'| ≤ ((𝒬.card : ℝ) - 𝒬'.card) / 𝒬.card := by
  have h1 := card_holds_le hE h𝒬 hsub hmap
  have h2 := card_holds_le hE.symm h𝒬 hsub hmap'
  rw [prob, prob, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) 𝒬.card)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

end Degrees

end Swap

/-! ### Toggles

The interior of a toggle at `x` from `a` to `b` with `m + 1` free steps consists of the points
`p 0, q 0, p 1, q 1, …, q (m-1), p m` in this order. The free steps are `q (i-1) p i` with
`q (-1) = a`, and the links are `p i q i` with `q m = b`. So `p m` is the terminal mate of `b`. -/

/-- The interior points `(p, q)` of a toggle. -/
abbrev Interior (V : Type*) (m : ℕ) := (Fin (m + 1) → V) × (Fin m → V)

namespace Interior

variable {m : ℕ}

/-- The reversed interior. -/
def rev (I : Interior V m) : Interior V m := (fun k => I.1 k.rev, fun i => I.2 i.rev)

@[simp] lemma rev_rev (I : Interior V m) : I.rev.rev = I := by simp [rev]

/-- The points of an interior. -/
def points (I : Interior V m) : Finset V := univ.image I.1 ∪ univ.image I.2

lemma fst_mem_points (I : Interior V m) (k : Fin (m + 1)) : I.1 k ∈ I.points :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ k))

lemma snd_mem_points (I : Interior V m) (i : Fin m) : I.2 i ∈ I.points :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ i))

@[simp] lemma points_rev (I : Interior V m) : I.rev.points = I.points := by
  ext v
  simp only [points, rev, mem_union, mem_image, mem_univ, true_and]
  refine or_congr ⟨fun ⟨k, h⟩ => ⟨k.rev, h⟩, fun ⟨k, h⟩ => ⟨k.rev, by rwa [Fin.rev_rev]⟩⟩
    ⟨fun ⟨k, h⟩ => ⟨k.rev, h⟩, fun ⟨k, h⟩ => ⟨k.rev, by rwa [Fin.rev_rev]⟩⟩

lemma card_points_le (I : Interior V m) : I.points.card ≤ 2 * m + 1 := by
  have h1 : (univ.image I.1).card ≤ m + 1 := card_image_le.trans (by simp)
  have h2 : (univ.image I.2).card ≤ m := card_image_le.trans (by simp)
  have h3 := card_union_le (univ.image I.1) (univ.image I.2)
  rw [points]
  omega

/-- The points before the points `p k`: `a, q 0, …, q (m-1)`. -/
def pre (a : V) (I : Interior V m) : Fin (m + 1) → V := Fin.cons (α := fun _ => V) a I.2

/-- The points after the points `p k`: `q 0, …, q (m-1), b`. -/
def post (b : V) (I : Interior V m) : Fin (m + 1) → V := Fin.snoc (α := fun _ => V) I.2 b

@[simp] lemma pre_zero (a : V) (I : Interior V m) : I.pre a 0 = a := rfl
@[simp] lemma pre_succ (a : V) (I : Interior V m) (i : Fin m) : I.pre a i.succ = I.2 i := rfl
@[simp] lemma post_last (b : V) (I : Interior V m) : I.post b (Fin.last m) = b := by simp [post]
@[simp] lemma post_castSucc (b : V) (I : Interior V m) (i : Fin m) :
    I.post b i.castSucc = I.2 i := by simp [post]

lemma pre_rev (b : V) (I : Interior V m) (k : Fin (m + 1)) : I.rev.pre b k = I.post b k.rev := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  · rw [pre_succ, Fin.rev_succ, post_castSucc]; rfl

lemma post_rev (a : V) (I : Interior V m) (k : Fin (m + 1)) : I.rev.post a k = I.pre a k.rev := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp
  · rw [post_castSucc, Fin.rev_castSucc, pre_succ]; rfl

end Interior

open Interior

section Toggle

variable {m : ℕ} {x y a b : V} {I J : Interior V m}

/-- The prescription of a toggle at `x` from `a` to `b` with interior `I`: the pair `xa` and the
`m + 1` free steps, and the `m + 1` link blocks at `x`, the last of which contains `b`. -/
def toggle (x a b : V) (I : Interior V m) : Prescription V :=
  ⟨univ.image fun k => {x, I.1 k, I.post b k}, insert s(x, a) (univ.image fun k => s(I.pre a k, I.1 k))⟩

/-- The points of the toggle are distinct. -/
structure IsPath (x a b : V) (I : Interior V m) : Prop where
  hxa : x ≠ a
  hxb : x ≠ b
  hab : a ≠ b
  inj₁ : Function.Injective I.1
  inj₂ : Function.Injective I.2
  ne : ∀ k i, I.1 k ≠ I.2 i
  fst_ne : ∀ k, I.1 k ≠ x ∧ I.1 k ≠ a ∧ I.1 k ≠ b
  snd_ne : ∀ i, I.2 i ≠ x ∧ I.2 i ≠ a ∧ I.2 i ≠ b

namespace IsPath

lemma rev (h : IsPath x a b I) : IsPath x b a I.rev where
  hxa := h.hxb
  hxb := h.hxa
  hab := h.hab.symm
  inj₁ _ _ e := Fin.rev_injective (h.inj₁ e)
  inj₂ _ _ e := Fin.rev_injective (h.inj₂ e)
  ne k i := h.ne k.rev i.rev
  fst_ne k := ⟨(h.fst_ne k.rev).1, (h.fst_ne k.rev).2.2, (h.fst_ne k.rev).2.1⟩
  snd_ne i := ⟨(h.snd_ne i.rev).1, (h.snd_ne i.rev).2.2, (h.snd_ne i.rev).2.1⟩

lemma pre_ne (h : IsPath x a b I) (k l : Fin (m + 1)) : I.pre a k ≠ I.1 l := by
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (h.fst_ne l).2.1.symm
  · exact (h.ne l i).symm

lemma post_ne (h : IsPath x a b I) (k l : Fin (m + 1)) : I.post b k ≠ I.1 l := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [post_last]; exact (h.fst_ne l).2.2.symm
  · rw [post_castSucc]; exact (h.ne l i).symm

lemma post_ne_root (h : IsPath x a b I) (k : Fin (m + 1)) : I.post b k ≠ x := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [post_last]; exact h.hxb.symm
  · rw [post_castSucc]; exact (h.snd_ne i).1

lemma block_injective (h : IsPath x a b I) :
    Function.Injective fun k => ({x, I.1 k, I.post b k} : Finset V) := by
  intro k l hkl
  have h1 : I.1 k ∈ ({x, I.1 l, I.post b l} : Finset V) := by
    rw [← show ({x, I.1 k, I.post b k} : Finset V) = {x, I.1 l, I.post b l} from hkl]; simp
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact absurd h1 (h.fst_ne k).1
  · exact h.inj₁ h1
  · exact absurd h1.symm (h.post_ne l k)

lemma step_injective (h : IsPath x a b I) :
    Function.Injective fun k => s(I.pre a k, I.1 k) := by
  intro k l hkl
  rcases Sym2.eq_iff.1 hkl with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h.inj₁ h1
  · exact absurd h1 (h.pre_ne k l)

lemma root_notMem_steps (h : IsPath x a b I) :
    s(x, a) ∉ univ.image fun k => s(I.pre a k, I.1 k) := by
  intro h1
  obtain ⟨k, -, hk⟩ := mem_image.1 h1
  rcases Sym2.eq_iff.1 hk with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact (h.fst_ne k).2.1 h2
  · exact (h.fst_ne k).1 h2

lemma proper (h : IsPath x a b I) : (toggle x a b I).Proper := by
  constructor
  · intro B hB
    obtain ⟨k, -, rfl⟩ := mem_image.1 hB
    exact card_triple (h.fst_ne k).1.symm (h.post_ne_root k).symm (h.post_ne k k).symm
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · simpa using h.hxa
    · obtain ⟨k, -, rfl⟩ := mem_image.1 he
      simpa using h.pre_ne k k

lemma card_blocks (h : IsPath x a b I) : (toggle x a b I).blocks.card = m + 1 := by
  rw [toggle, card_image_of_injective _ h.block_injective, card_univ, Fintype.card_fin]

lemma card_free (h : IsPath x a b I) : (toggle x a b I).free.card = m + 2 := by
  rw [toggle, card_insert_of_notMem h.root_notMem_steps, card_image_of_injective _ h.step_injective,
    card_univ, Fintype.card_fin]

lemma ite_mem_pair {u v : V} (huv : u ≠ v) (w : V) :
    (if w ∈ s(u, v) then 1 else 0 : ℕ) = (if w = u then 1 else 0) + if w = v then 1 else 0 := by
  by_cases h1 : w = u
  · subst h1; simp [huv]
  · by_cases h2 : w = v
    · subst h2; simp [huv.symm]
    · simp [h1, h2]

/-- The degrees of the free pairs: `2` at `a`, `0` at `b`, and `1` at `x` and at the interior points. -/
lemma fdeg_eq (h : IsPath x a b I) (w : V) : (toggle x a b I).fdeg w =
    (if w = x then 1 else 0) + 2 * (if w = a then 1 else 0) +
      ((∑ k, if w = I.1 k then 1 else 0) + ∑ i, if w = I.2 i then 1 else 0) := by
  have h1 : (∑ k, if w = I.pre a k then 1 else 0) =
      (if w = a then 1 else 0) + ∑ i, if w = I.2 i then 1 else 0 := by
    rw [Fin.sum_univ_succ]; rfl
  rw [fdeg, card_filter, toggle, sum_insert h.root_notMem_steps,
    sum_image fun k _ l _ e => h.step_injective e, ite_mem_pair h.hxa,
    sum_congr rfl fun k _ => ite_mem_pair (h.pre_ne k k) w, sum_add_distrib, h1]
  ring

/-- The pairs of a toggle, in a form that is symmetric under reversal. -/
lemma mem_pairs_iff (h : IsPath x a b I) (e : Sym2 V) : e ∈ (toggle x a b I).pairs ↔
    e = s(x, a) ∨ e = s(x, b) ∨ (∃ i, e = s(x, I.2 i)) ∨ (∃ k, e = s(x, I.1 k)) ∨
      (∃ k, e = s(I.pre a k, I.1 k)) ∨ ∃ k, e = s(I.post b k, I.1 k) := by
  have h1 : (∃ k, e = s(x, I.post b k)) ↔ (∃ i, e = s(x, I.2 i)) ∨ e = s(x, b) := by
    rw [Fin.exists_fin_succ']
    simp only [post_castSucc, post_last]
  have h2 : e ∈ (toggle x a b I).blockPairs ↔
      ∃ k, e = s(x, I.1 k) ∨ e = s(x, I.post b k) ∨ e = s(I.post b k, I.1 k) := by
    simp only [blockPairs, toggle, mem_biUnion, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨B, ⟨k, rfl⟩, hB⟩
      rw [pairsOf_triple (h.fst_ne k).1.symm (h.post_ne_root k).symm (h.post_ne k k).symm] at hB
      simp only [mem_insert, mem_singleton] at hB
      exact ⟨k, by rwa [Sym2.eq_swap (a := I.post b k)]⟩
    · rintro ⟨k, hk⟩
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      rw [pairsOf_triple (h.fst_ne k).1.symm (h.post_ne_root k).symm (h.post_ne k k).symm]
      simp only [mem_insert, mem_singleton]
      rwa [Sym2.eq_swap (a := I.post b k)] at hk
  have h3 : e ∈ (toggle x a b I).free ↔ e = s(x, a) ∨ ∃ k, e = s(I.pre a k, I.1 k) := by
    simp only [toggle, mem_insert, mem_image, mem_univ, true_and]
    exact or_congr Iff.rfl (exists_congr fun k => eq_comm)
  rw [mem_pairs, h2, h3, exists_or, exists_or, h1]
  generalize (e = s(x, a)) = p1
  generalize (e = s(x, b)) = p2
  generalize (∃ i, e = s(x, I.2 i)) = p3
  generalize (∃ k, e = s(x, I.1 k)) = p4
  generalize (∃ k, e = s(I.pre a k, I.1 k)) = p5
  generalize (∃ k, e = s(I.post b k, I.1 k)) = p6
  constructor
  · rintro ((h | h) | h | (h | h) | h) <;> simp only [h, true_or, or_true]
  · rintro (h | h | h | h | h | h) <;> simp only [h, true_or, or_true]

end IsPath

/-- Half of an exchange: `W` and `W'` agree in all data, except that two units of the free degree move
from `a` to `b`. -/
structure HalfSwap (a b : V) (W W' : Prescription V) : Prop where
  proper : W.Proper
  proper' : W'.Proper
  pairs_eq : W.pairs = W'.pairs
  blocks_eq : W.blocks.card = W'.blocks.card
  free_eq : W.free.card = W'.free.card
  fdeg_eq : ∀ w, W.fdeg w + 2 * (if w = b then 1 else 0) = W'.fdeg w + 2 * if w = a then 1 else 0

/-- **One toggle** preserves the graph `Γ` and the numbers of blocks and free pairs. The degree of `a`
decreases by `2`, the degree of `b` increases by `2`. -/
theorem IsPath.halfSwap (h : IsPath x a b I) :
    HalfSwap a b (toggle x a b I) (toggle x b a I.rev) where
  proper := h.proper
  proper' := h.rev.proper
  blocks_eq := by rw [h.card_blocks, h.rev.card_blocks]
  free_eq := by rw [h.card_free, h.rev.card_free]
  pairs_eq := by
    have hr : ∀ {n : ℕ} (P : Fin n → Prop), (∃ k : Fin n, P k.rev) ↔ ∃ k, P k := fun P =>
      ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ⟨k.rev, by rwa [Fin.rev_rev]⟩⟩
    ext e
    rw [h.mem_pairs_iff, h.rev.mem_pairs_iff]
    simp only [pre_rev, post_rev]
    simp only [Interior.rev]
    rw [hr fun i => e = s(x, I.2 i), hr fun k => e = s(x, I.1 k),
      hr fun k => e = s(I.post b k, I.1 k), hr fun k => e = s(I.pre a k, I.1 k)]
    tauto
  fdeg_eq w := by
    rw [h.fdeg_eq, h.rev.fdeg_eq]
    have h1 : ∑ k : Fin (m + 1), (if w = I.rev.1 k then 1 else 0) =
        ∑ k, if w = I.1 k then 1 else 0 :=
      Equiv.sum_comp Fin.revPerm fun k => if w = I.1 k then 1 else 0
    have h2 : ∑ i : Fin m, (if w = I.rev.2 i then 1 else 0) = ∑ i, if w = I.2 i then 1 else 0 :=
      Equiv.sum_comp Fin.revPerm fun i => if w = I.2 i then 1 else 0
    rw [h1, h2]
    ring

/-- Two half exchanges in opposite directions, on disjoint sets of pairs, form an exchange. -/
theorem HalfSwap.swapEquiv {S W₁ W₁' W₂ W₂' : Prescription V} (h₁ : HalfSwap a b W₁ W₁')
    (h₂ : HalfSwap b a W₂ W₂') (hS : S.Proper) (hd₁ : Disjoint S.pairs W₁.pairs)
    (hd₂ : Disjoint (S ∪ W₁).pairs W₂.pairs) : SwapEquiv (S ∪ W₁ ∪ W₂) (S ∪ W₁' ∪ W₂') := by
  have hp : (S ∪ W₁).pairs = (S ∪ W₁').pairs := by rw [pairs_union, pairs_union, h₁.pairs_eq]
  obtain ⟨e1, e2⟩ := disjoint_of_pairs hd₁ h₁.proper
  obtain ⟨e3, e4⟩ := disjoint_of_pairs (h₁.pairs_eq ▸ hd₁) h₁.proper'
  obtain ⟨e5, e6⟩ := disjoint_of_pairs hd₂ h₂.proper
  obtain ⟨e7, e8⟩ := disjoint_of_pairs (by rw [← hp, ← h₂.pairs_eq]; exact hd₂) h₂.proper'
  refine ⟨(hS.union h₁.proper).union h₂.proper, (hS.union h₁.proper').union h₂.proper', ?_, ?_, ?_, ?_⟩
  · rw [pairs_union, hp, h₂.pairs_eq, ← pairs_union]
  · rw [blocks_union (S ∪ W₁), blocks_union (S ∪ W₁'), card_union_of_disjoint e5,
      card_union_of_disjoint e7,
      blocks_union, blocks_union, card_union_of_disjoint e1, card_union_of_disjoint e3,
      h₁.blocks_eq, h₂.blocks_eq]
  · rw [free_union (S ∪ W₁), free_union (S ∪ W₁'), card_union_of_disjoint e6,
      card_union_of_disjoint e8,
      free_union, free_union, card_union_of_disjoint e2, card_union_of_disjoint e4,
      h₁.free_eq, h₂.free_eq]
  · intro v
    rw [fdeg_union e6, fdeg_union e8, fdeg_union e2, fdeg_union e4]
    have h3 := h₁.fdeg_eq v
    have h4 := h₂.fdeg_eq v
    omega

/-- **Lemma 4.5 for one configuration.** A toggle at `x` from `a` to `b` together with a toggle at `y`
from `b` to `a`, on disjoint sets of pairs that are not used by the base `S`, is exchanged with the
two reversed toggles. -/
theorem paired_toggles {S : Prescription V} (hI : IsPath x a b I) (hJ : IsPath y b a J)
    (hS : S.Proper) (hd₁ : Disjoint S.pairs (toggle x a b I).pairs)
    (hd₂ : Disjoint (S ∪ toggle x a b I).pairs (toggle y b a J).pairs) :
    SwapEquiv (S ∪ toggle x a b I ∪ toggle y b a J)
      (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) :=
  hI.halfSwap.swapEquiv hJ.halfSwap hS hd₁ hd₂

/-- **Two toggles change a bounded number of free pairs:** outside a set of at most `4 (m + 2)` pairs
the free leave is the same before and after the exchange. -/
theorem paired_toggles_change [Fintype V] {F : SimpleGraph V} {P : Finset (Finset V)}
    {S : Prescription V} (hI : IsPath x a b I) (hJ : IsPath y b a J)
    (hE : SwapEquiv (S ∪ toggle x a b I ∪ toggle y b a J)
      (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev))
    (hP : IsPacking P) (hF : F ≤ leaveGraph P) (h : Holds F P (S ∪ toggle x a b I ∪ toggle y b a J)) :
    ∃ Z : Finset (Sym2 V), Z.card ≤ 4 * (m + 2) ∧ ∀ u v, s(u, v) ∉ Z →
      ((freeLeave F (swapBlocks (S ∪ toggle x a b I ∪ toggle y b a J)
        (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) P)).Adj u v ↔ (freeLeave F P).Adj u v) := by
  refine ⟨((toggle x a b I).free ∪ (toggle y b a J).free) ∪
    ((toggle x b a I.rev).free ∪ (toggle y a b J.rev).free), ?_, fun u v huv => ?_⟩
  · have h1 := card_union_le ((toggle x a b I).free ∪ (toggle y b a J).free)
      ((toggle x b a I.rev).free ∪ (toggle y a b J.rev).free)
    have h2 := card_union_le (toggle x a b I).free (toggle y b a J).free
    have h3 := card_union_le (toggle x b a I.rev).free (toggle y a b J.rev).free
    rw [hI.card_free, hJ.card_free] at h2
    rw [hI.rev.card_free, hJ.rev.card_free] at h3
    omega
  · have hc := (hE.compatible_iff F).1 (h.compatible hP hF)
    rw [freeLeave_swap_adj_iff hE hP h hc]
    simp only [mem_union, not_or] at huv
    simp only [free_union, mem_union, huv, or_false]
    by_cases hS : s(u, v) ∈ S.free
    · simp only [hS, or_true, true_iff]
      exact h.2 s(u, v) (mem_union_left _ (mem_union_left _ hS))
    · simp [hS]

/-! ### The two comparisons -/

section Comparisons

variable [Fintype V]

open Classical in
/-- The interiors of toggles with distinct points outside `X`. -/
noncomputable def interiors (X : Finset V) (m : ℕ) : Finset (Interior V m) :=
  univ.filter fun I => Function.Injective I.1 ∧ Function.Injective I.2 ∧ (∀ k i, I.1 k ≠ I.2 i) ∧
    (∀ k, I.1 k ∉ X) ∧ ∀ i, I.2 i ∉ X

lemma mem_interiors {X : Finset V} : I ∈ interiors X m ↔
    Function.Injective I.1 ∧ Function.Injective I.2 ∧ (∀ k i, I.1 k ≠ I.2 i) ∧
      (∀ k, I.1 k ∉ X) ∧ ∀ i, I.2 i ∉ X := by simp [interiors]

lemma rev_mem_interiors {X : Finset V} (h : I ∈ interiors X m) : I.rev ∈ interiors X m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_interiors.1 h
  exact mem_interiors.2 ⟨fun _ _ e => Fin.rev_injective (h1 e), fun _ _ e => Fin.rev_injective (h2 e),
    fun k i => h3 _ _, fun k => h4 _, fun i => h5 _⟩

/-- Sums over interiors are invariant under reversal. -/
lemma sum_interiors_rev {R : Type*} [AddCommMonoid R] (X : Finset V) (f : Interior V m → R) :
    ∑ I ∈ interiors X m, f I.rev = ∑ I ∈ interiors X m, f I :=
  sum_nbij' Interior.rev Interior.rev (fun _ h => rev_mem_interiors h) (fun _ h => rev_mem_interiors h)
    (fun I _ => I.rev_rev) (fun I _ => I.rev_rev) fun _ _ => rfl

lemma isPath_of_mem {X : Finset V} (hI : I ∈ interiors X m) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) : IsPath x a b I := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_interiors.1 hI
  exact ⟨hxa, hxb, hab, h1, h2, h3,
    fun k => ⟨fun h => h4 k (h ▸ hx), fun h => h4 k (h ▸ ha), fun h => h4 k (h ▸ hb)⟩,
    fun i => ⟨fun h => h5 i (h ▸ hx), fun h => h5 i (h ▸ ha), fun h => h5 i (h ▸ hb)⟩⟩

lemma toggle_within {X : Finset V} (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hI : I.points ⊆ X) :
    (toggle x a b I).Within X := by
  have h1 : ∀ k, I.pre a k ∈ X := fun k => by
    refine Fin.cases ha (fun i => hI (I.snd_mem_points i)) k
  have h2 : ∀ k, I.post b k ∈ X := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rwa [post_last]
    · rw [post_castSucc]; exact hI (I.snd_mem_points i)
  have h3 : ∀ k, I.1 k ∈ X := fun k => hI (I.fst_mem_points k)
  constructor
  · intro B hB v hv
    obtain ⟨k, -, rfl⟩ := mem_image.1 hB
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hx, h3 k, h2 k]
  · intro e he v hv
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [hx, ha]
    · obtain ⟨k, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [h1 k, h3 k]

/-- A set of pairs within `X` is disjoint from the pairs of a toggle at a root outside `X` whose
interior points `p k` are outside `X`. -/
lemma disjoint_toggle_of_root {S : Prescription V} {X : Finset V} (hS : S.Within X)
    (hJ : IsPath y b a J) (hy : y ∉ X) (hp : ∀ k, J.1 k ∉ X) :
    Disjoint S.pairs (toggle y b a J).pairs := by
  rw [Finset.disjoint_left]
  intro e he he'
  have h1 : ∀ v ∈ e, v ∈ X := fun v hv => hS.mem_of_mem_pairs he hv
  rcases (hJ.mem_pairs_iff e).1 he' with rfl | rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hy (h1 y (by simp))
  · exact hy (h1 y (by simp))
  · exact hy (h1 y (by simp))
  · exact hy (h1 y (by simp))
  · exact hp k (h1 _ (by simp))
  · exact hp k (h1 _ (by simp))

/-- **The edge comparison** (Lemma 4.5). The base `S` and the points `x, a, b` are within `X`, the pairs
`xa` and `xb` are not used by `S`, and the root `y` and all interior points are distinct and
outside `X`. -/
theorem edge_comparison {S : Prescription V} {X : Finset V} (hS : S.Proper) (hSX : S.Within X)
    (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs) (hy : y ∉ X)
    (hI : I ∈ interiors (insert y X) m) (hJ : J ∈ interiors (insert y X ∪ I.points) m) :
    SwapEquiv (S ∪ toggle x a b I ∪ toggle y b a J)
      (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) := by
  have hIp : IsPath x a b I := isPath_of_mem hI (mem_insert_of_mem hx) (mem_insert_of_mem ha)
    (mem_insert_of_mem hb) hxa hxb hab
  have hJp : IsPath y b a J := isPath_of_mem hJ (by simp) (by simp [hb]) (by simp [ha])
    (fun h => hy (h ▸ hb)) (fun h => hy (h ▸ ha)) hab.symm
  obtain ⟨-, -, -, hI4, hI5⟩ := mem_interiors.1 hI
  obtain ⟨-, -, -, hJ4, -⟩ := mem_interiors.1 hJ
  refine paired_toggles hIp hJp hS ?_ ?_
  · rw [Finset.disjoint_left]
    intro e he he'
    have h1 : ∀ v ∈ e, v ∈ insert y X := fun v hv => mem_insert_of_mem (hSX.mem_of_mem_pairs he hv)
    rcases (hIp.mem_pairs_iff e).1 he' with rfl | rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hpa he
    · exact hpb he
    · exact hI5 i (h1 _ (by simp))
    · exact hI4 k (h1 _ (by simp))
    · exact hI4 k (h1 _ (by simp))
    · exact hI4 k (h1 _ (by simp))
  · refine disjoint_toggle_of_root (X := X ∪ I.points) ?_ hJp ?_ fun k h => hJ4 k ?_
    · exact (hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
        (mem_union_left _ ha) (mem_union_left _ hb) subset_union_right)
    · rw [mem_union, not_or]
      refine ⟨hy, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · obtain ⟨k, -, hk⟩ := mem_image.1 h
        exact hI4 k (by rw [hk]; simp)
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact hI5 i (by rw [hi]; simp)
    · rcases mem_union.1 h with h | h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · exact mem_union_right _ h

/-- **Forward and reverse sums agree** (Lemma 4.5, edge comparison): for any function `f` that is
invariant under exchanges, such as `ℙ`, `M` and `M̂`. -/
theorem sum_forward_eq_sum_reverse {S : Prescription V} {X : Finset V} (hS : S.Proper)
    (hSX : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hxa : x ≠ a) (hxb : x ≠ b)
    (hab : a ≠ b) (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs) (f : Prescription V → ℝ)
    (hf : ∀ T T', SwapEquiv T T' → f T = f T') :
    ∑ y ∈ Xᶜ, ∑ I ∈ interiors (insert y X) m, ∑ J ∈ interiors (insert y X ∪ I.points) m,
        f (S ∪ toggle x a b I ∪ toggle y b a J) =
      ∑ y ∈ Xᶜ, ∑ I ∈ interiors (insert y X) m, ∑ J ∈ interiors (insert y X ∪ I.points) m,
        f (S ∪ toggle x b a I ∪ toggle y a b J) := by
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_interiors_rev]
  refine sum_congr rfl fun I hI => ?_
  rw [points_rev, ← sum_interiors_rev]
  refine sum_congr rfl fun J hJ => ?_
  have h := edge_comparison hS hSX hx hb ha hxb hxa hab.symm hpb hpa (mem_compl.1 hy) hI hJ
  exact (hf _ _ h).symm

/-- **Marked packings** (Lemma 4.5). The packings in `Ω(F, d)` with a marked forward configuration
correspond bijectively to those with a marked reverse configuration: exchange the blocks and reverse
the interiors. -/
def markedEquiv {S : Prescription V} {X : Finset V} (hS : S.Proper) (hSX : S.Within X)
    (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs) (F : SimpleGraph V) (d : V → ℕ) :
    {q : Finset (Finset V) × V × Interior V m × Interior V m //
      (q.2.1 ∉ X ∧ q.2.2.1 ∈ interiors (insert q.2.1 X) m ∧
        q.2.2.2 ∈ interiors (insert q.2.1 X ∪ q.2.2.1.points) m) ∧
      q.1 ∈ host F d ∧ Holds F q.1 (S ∪ toggle x a b q.2.2.1 ∪ toggle q.2.1 b a q.2.2.2)} ≃
    {q : Finset (Finset V) × V × Interior V m × Interior V m //
      (q.2.1 ∉ X ∧ q.2.2.1 ∈ interiors (insert q.2.1 X) m ∧
        q.2.2.2 ∈ interiors (insert q.2.1 X ∪ q.2.2.1.points) m) ∧
      q.1 ∈ host F d ∧ Holds F q.1 (S ∪ toggle x b a q.2.2.1 ∪ toggle q.2.1 a b q.2.2.2)} where
  toFun q := ⟨(swapBlocks (S ∪ toggle x a b q.1.2.2.1 ∪ toggle q.1.2.1 b a q.1.2.2.2)
      (S ∪ toggle x b a q.1.2.2.1.rev ∪ toggle q.1.2.1 a b q.1.2.2.2.rev) q.1.1,
      q.1.2.1, q.1.2.2.1.rev, q.1.2.2.2.rev),
    ⟨q.2.1.1, rev_mem_interiors q.2.1.2.1, by
      rw [points_rev]; exact rev_mem_interiors q.2.1.2.2⟩,
    swap_mem_host (edge_comparison hS hSX hx ha hb hxa hxb hab hpa hpb q.2.1.1 q.2.1.2.1 q.2.1.2.2)
      q.2.2.1 q.2.2.2⟩
  invFun q := ⟨(swapBlocks (S ∪ toggle x b a q.1.2.2.1 ∪ toggle q.1.2.1 a b q.1.2.2.2)
      (S ∪ toggle x a b q.1.2.2.1.rev ∪ toggle q.1.2.1 b a q.1.2.2.2.rev) q.1.1,
      q.1.2.1, q.1.2.2.1.rev, q.1.2.2.2.rev),
    ⟨q.2.1.1, rev_mem_interiors q.2.1.2.1, by
      rw [points_rev]; exact rev_mem_interiors q.2.1.2.2⟩,
    swap_mem_host (edge_comparison hS hSX hx hb ha hxb hxa hab.symm hpb hpa q.2.1.1 q.2.1.2.1
      q.2.1.2.2) q.2.2.1 q.2.2.2⟩
  left_inv q := by
    obtain ⟨⟨P, y, I, J⟩, ⟨h1, h2, h3⟩, h4, h5⟩ := q
    refine Subtype.ext ?_
    simp only [rev_rev]
    rw [swapBlocks_swapBlocks (edge_comparison hS hSX hx ha hb hxa hxb hab hpa hpb h1 h2 h3)
      (mem_host.1 h4).1 h5]
  right_inv q := by
    obtain ⟨⟨P, y, I, J⟩, ⟨h1, h2, h3⟩, h4, h5⟩ := q
    refine Subtype.ext ?_
    simp only [rev_rev]
    rw [swapBlocks_swapBlocks (edge_comparison hS hSX hx hb ha hxb hxa hab.symm hpb hpa h1 h2 h3)
      (mem_host.1 h4).1 h5]

/-- **The block comparison** (Lemma 4.5). Here the terminal mate `p m = c` of `b` at `x` is prescribed,
so `{x, b, c}` is a block of the forward configuration. The base `S` and the points `x, a, b, c` are
within `X`, no pair of `{x, b, c}` and not `xa` is used by `S`, and `y` and all other interior points
are distinct and outside `X`. -/
theorem block_comparison {S : Prescription V} {X : Finset V} {c : V} (hS : S.Proper)
    (hSX : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b)
    (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs) (hpc : s(x, c) ∉ S.pairs)
    (hbc : s(b, c) ∉ S.pairs) (hm : 0 < m) (hy : y ∉ X) (hI : IsPath x a b I)
    (hIc : I.1 (Fin.last m) = c) (hI1 : ∀ i : Fin m, I.1 i.castSucc ∉ insert y X)
    (hI2 : ∀ i, I.2 i ∉ insert y X) (hJ : J ∈ interiors (insert y X ∪ I.points) m) :
    SwapEquiv (S ∪ toggle x a b I ∪ toggle y b a J)
      (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) := by
  have hJp : IsPath y b a J := isPath_of_mem hJ (by simp) (by simp [hb]) (by simp [ha])
    (fun h => hy (h ▸ hb)) (fun h => hy (h ▸ ha)) hab.symm
  obtain ⟨-, -, -, hJ4, -⟩ := mem_interiors.1 hJ
  refine paired_toggles hI hJp hS ?_ ?_
  · rw [Finset.disjoint_left]
    intro e he he'
    have h1 : ∀ v ∈ e, v ∈ insert y X := fun v hv => mem_insert_of_mem (hSX.mem_of_mem_pairs he hv)
    rcases (hI.mem_pairs_iff e).1 he' with rfl | rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hpa he
    · exact hpb he
    · exact hI2 i (h1 _ (by simp))
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · exact hI1 i (h1 _ (by simp))
      · exact hpc (hIc ▸ he)
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · exact hI1 i (h1 _ (by simp))
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        refine hI2 (Fin.last n) (h1 _ ?_)
        rw [← Fin.succ_last, pre_succ]; simp
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · exact hI1 i (h1 _ (by simp))
      · rw [post_last, hIc] at he
        exact hbc he
  · refine disjoint_toggle_of_root (X := X ∪ I.points) ?_ hJp ?_ fun k h => hJ4 k ?_
    · exact (hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
        (mem_union_left _ ha) (mem_union_left _ hb) subset_union_right)
    · rw [mem_union, not_or]
      refine ⟨hy, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · obtain ⟨k, -, hk⟩ := mem_image.1 h
        rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
        · exact hI1 i (by rw [hk]; simp)
        · exact hy (by rw [← hk, hIc]; exact hc)
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact hI2 i (by rw [hi]; simp)
    · rcases mem_union.1 h with h | h
      · exact mem_union_left _ (mem_insert_of_mem h)
      · exact mem_union_right _ h

open Classical in
/-- The interiors in the block comparison: the terminal mate is the named point `c`, and all other
points are distinct and outside `X`. -/
noncomputable def blockInteriors (X : Finset V) (c : V) (m : ℕ) : Finset (Interior V m) :=
  univ.filter fun I => Function.Injective I.1 ∧ Function.Injective I.2 ∧ (∀ k i, I.1 k ≠ I.2 i) ∧
    I.1 (Fin.last m) = c ∧ (∀ i : Fin m, I.1 i.castSucc ∉ X) ∧ ∀ i, I.2 i ∉ X

/-- The assumptions of the block comparison on the base and the named points. -/
structure BlockBase (S : Prescription V) (X : Finset V) (x a b c : V) : Prop where
  proper : S.Proper
  within : S.Within X
  hx : x ∈ X
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hxa : x ≠ a
  hxb : x ≠ b
  hab : a ≠ b
  hcx : c ≠ x
  hca : c ≠ a
  hcb : c ≠ b
  hpa : s(x, a) ∉ S.pairs
  hpb : s(x, b) ∉ S.pairs
  hpc : s(x, c) ∉ S.pairs
  hbc : s(b, c) ∉ S.pairs

lemma BlockBase.swapEquiv {S : Prescription V} {X : Finset V} {c : V} (h : BlockBase S X x a b c)
    (hm : 0 < m) (hy : y ∉ X) (hI : I ∈ blockInteriors (insert y X) c m)
    (hJ : J ∈ interiors (insert y X ∪ I.points) m) :
    SwapEquiv (S ∪ toggle x a b I ∪ toggle y b a J)
      (S ∪ toggle x b a I.rev ∪ toggle y a b J.rev) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_filter.1 hI).2
  have h7 : ∀ v ∈ X, ∀ i : Fin m, I.1 i.castSucc ≠ v ∧ I.2 i ≠ v := fun v hv i =>
    ⟨fun e => h5 i (mem_insert_of_mem (e ▸ hv)), fun e => h6 i (mem_insert_of_mem (e ▸ hv))⟩
  have hP : IsPath x a b I := by
    refine ⟨h.hxa, h.hxb, h.hab, h1, h2, h3, fun k => ?_,
      fun i => ⟨(h7 x h.hx i).2, (h7 a h.ha i).2, (h7 b h.hb i).2⟩⟩
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · exact ⟨(h7 x h.hx i).1, (h7 a h.ha i).1, (h7 b h.hb i).1⟩
    · rw [h4]; exact ⟨h.hcx, h.hca, h.hcb⟩
  exact block_comparison h.proper h.within h.hx h.ha h.hb h.hc h.hab h.hpa h.hpb h.hpc h.hbc hm hy hP
    h4 h5 h6 hJ

/-- **Forward and reverse sums agree** (Lemma 4.5, block comparison), for any function `f` that is
invariant under exchanges. The reverse path at `x` is written as the reversal of a forward path. -/
theorem sum_block_forward_eq_sum_reverse {S : Prescription V} {X : Finset V} {c : V}
    (h : BlockBase S X x a b c) (hm : 0 < m) (f : Prescription V → ℝ)
    (hf : ∀ T T', SwapEquiv T T' → f T = f T') :
    ∑ y ∈ Xᶜ, ∑ I ∈ blockInteriors (insert y X) c m, ∑ J ∈ interiors (insert y X ∪ I.points) m,
        f (S ∪ toggle x a b I ∪ toggle y b a J) =
      ∑ y ∈ Xᶜ, ∑ I ∈ blockInteriors (insert y X) c m, ∑ J ∈ interiors (insert y X ∪ I.points) m,
        f (S ∪ toggle x b a I.rev ∪ toggle y a b J) := by
  refine sum_congr rfl fun y hy => sum_congr rfl fun I hI => ?_
  rw [← sum_interiors_rev _ fun J => f (S ∪ toggle x b a I.rev ∪ toggle y a b J)]
  exact sum_congr rfl fun J hJ => hf _ _ (h.swapEquiv hm (mem_compl.1 hy) hI hJ)

/-- **Marked packings** (Lemma 4.5, block comparison). -/
def blockMarkedEquiv {S : Prescription V} {X : Finset V} {c : V} (h : BlockBase S X x a b c)
    (hm : 0 < m) (F : SimpleGraph V) (d : V → ℕ) :
    {q : Finset (Finset V) × V × Interior V m × Interior V m //
      (q.2.1 ∉ X ∧ q.2.2.1 ∈ blockInteriors (insert q.2.1 X) c m ∧
        q.2.2.2 ∈ interiors (insert q.2.1 X ∪ q.2.2.1.points) m) ∧
      q.1 ∈ host F d ∧ Holds F q.1 (S ∪ toggle x a b q.2.2.1 ∪ toggle q.2.1 b a q.2.2.2)} ≃
    {q : Finset (Finset V) × V × Interior V m × Interior V m //
      (q.2.1 ∉ X ∧ q.2.2.1.rev ∈ blockInteriors (insert q.2.1 X) c m ∧
        q.2.2.2 ∈ interiors (insert q.2.1 X ∪ q.2.2.1.points) m) ∧
      q.1 ∈ host F d ∧ Holds F q.1 (S ∪ toggle x b a q.2.2.1 ∪ toggle q.2.1 a b q.2.2.2)} where
  toFun q := ⟨(swapBlocks (S ∪ toggle x a b q.1.2.2.1 ∪ toggle q.1.2.1 b a q.1.2.2.2)
      (S ∪ toggle x b a q.1.2.2.1.rev ∪ toggle q.1.2.1 a b q.1.2.2.2.rev) q.1.1,
      q.1.2.1, q.1.2.2.1.rev, q.1.2.2.2.rev),
    ⟨q.2.1.1, by rw [rev_rev]; exact q.2.1.2.1, by
      rw [points_rev]; exact rev_mem_interiors q.2.1.2.2⟩,
    swap_mem_host (h.swapEquiv hm q.2.1.1 q.2.1.2.1 q.2.1.2.2) q.2.2.1 q.2.2.2⟩
  invFun q := ⟨(swapBlocks (S ∪ toggle x b a q.1.2.2.1 ∪ toggle q.1.2.1 a b q.1.2.2.2)
      (S ∪ toggle x a b q.1.2.2.1.rev ∪ toggle q.1.2.1 b a q.1.2.2.2.rev) q.1.1,
      q.1.2.1, q.1.2.2.1.rev, q.1.2.2.2.rev),
    ⟨q.2.1.1, q.2.1.2.1, by rw [points_rev]; exact rev_mem_interiors q.2.1.2.2⟩,
    swap_mem_host (by
      have h1 := h.swapEquiv hm q.2.1.1 q.2.1.2.1 (J := q.1.2.2.2.rev) (by
        rw [points_rev]; exact rev_mem_interiors q.2.1.2.2)
      rw [rev_rev, rev_rev] at h1
      exact h1.symm) q.2.2.1 q.2.2.2⟩
  left_inv q := by
    obtain ⟨⟨P, y, I, J⟩, ⟨h1, h2, h3⟩, h4, h5⟩ := q
    refine Subtype.ext ?_
    simp only [rev_rev]
    rw [swapBlocks_swapBlocks (h.swapEquiv hm h1 h2 h3) (mem_host.1 h4).1 h5]
  right_inv q := by
    obtain ⟨⟨P, y, I, J⟩, ⟨h1, h2, h3⟩, h4, h5⟩ := q
    refine Subtype.ext ?_
    simp only [rev_rev]
    have h6 := h.swapEquiv hm h1 h2 (J := J.rev) (by rw [points_rev]; exact rev_mem_interiors h3)
    rw [rev_rev, rev_rev] at h6
    rw [swapBlocks_swapBlocks h6.symm (mem_host.1 h4).1 h5]

end Comparisons

end Toggle

end StsV4.Local

end
