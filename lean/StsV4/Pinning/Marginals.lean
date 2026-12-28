module

public import StsV4.Local.Iterate

/-!
# The marginal relations for `M̂`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemma 4.2 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760),
and the two instances of the contraction engine of `Local/Contraction` and `Local/Iterate`.

* `psi_union_pair`, `psi_union_block`: the exact increments of `Ψ` when a free pair or a block with a
  new point is added.
* `abs_psi_le`: `Ψ(𝒮) = O(h)`.
* `hat_marginal_free`, `hat_marginal_block`: **Lemma 4.2**, relations (4.6) and (4.7) for `M̂`, with
  the errors `O(h w(𝒮) h² / N²)` and `O(w(𝒮) h² / N²)`. No logarithmic factor is lost, and only
  `h ≥ 1` and `d_v ≤ K h` are used.
* `main_marginal_free`, `main_marginal_block`: the relations (7.8) and (7.9) for `M` with a forbidden
  graph `F`.
* `exists_poly_psi`, `cleanFactor_hatMainTerm`: `Ψ` is a polynomial of degree three in the indicators
  of detached free pairs, so `M̂` has the product structure at clean steps.
* `pinned_local_law`: Theorem 4.1 from the crude bound (Lemma 4.6) and the norm bound (Lemma 4.3).
* `host_local_law`: Proposition 7.4 from the crude bound, the norm bound and the smoothing estimate
  (Lemma 7.3).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Pinning

open Finset StsV4.Local StsV4.Local.Prescription

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ### Changes of graph statistics -/

section Graph

/-- The neighbours of `i` in the graph with the edge set `E`. -/
def nb (E : Finset (Sym2 V)) (i : V) : Finset V := univ.filter fun j => s(i, j) ∈ E

lemma mem_nb {E : Finset (Sym2 V)} {i j : V} : j ∈ nb E i ↔ s(i, j) ∈ E := by simp [nb]

lemma card_filter_mem (E : Finset (Sym2 V)) (i : V) : (E.filter fun e => i ∈ e).card = (nb E i).card := by
  symm
  refine card_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun e he => ?_
  · exact mem_filter.2 ⟨mem_nb.1 hj, Sym2.mem_mk_left i j⟩
  · exact Sym2.congr_right.1 h
  · obtain ⟨he, j, rfl⟩ := mem_filter.1 he
    exact ⟨j, mem_nb.2 he, rfl⟩

lemma gdeg_eq (S : Prescription V) (i : V) : S.gdeg i = (nb S.pairs i).card :=
  card_filter_mem S.pairs i

/-- The number of triangles of the graph with the edge set `E`. -/
def tri (E : Finset (Sym2 V)) : ℕ :=
  ((univ.powersetCard 3).filter fun T : Finset V => pairsOf T ⊆ E).card

lemma triangles_eq (S : Prescription V) : triangles S = tri S.pairs := rfl

/-- A new edge `ij` creates one triangle for each common neighbour of `i` and `j`. -/
lemma tri_insert {E : Finset (Sym2 V)} {i j : V} (hij : i ≠ j) (he : s(i, j) ∉ E) :
    tri (insert s(i, j) E) = tri E + (nb E i ∩ nb E j).card := by
  have hw : ∀ w ∈ nb E i ∩ nb E j, w ≠ i ∧ w ≠ j := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    rw [mem_nb] at h1 h2
    exact ⟨fun h => he (by rw [Sym2.eq_swap]; exact h ▸ h2), fun h => he (h ▸ h1)⟩
  have h1 : (univ.powersetCard 3).filter (fun T : Finset V => pairsOf T ⊆ insert s(i, j) E) =
      ((univ.powersetCard 3).filter fun T : Finset V => pairsOf T ⊆ E) ∪
        (nb E i ∩ nb E j).image fun w => {i, j, w} := by
    ext T
    simp only [mem_union, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hT, hsub⟩
      by_cases h2 : s(i, j) ∈ pairsOf T
      · right
        obtain ⟨⟨hi, hj⟩, -⟩ := mk_mem_pairsOf.1 h2
        obtain ⟨w, hwi, hwj, rfl⟩ := exists_third hT hij hi hj
        have h3 : s(i, w) ∈ insert s(i, j) E := hsub (mk_mem_pairsOf.2 ⟨⟨by simp, by simp⟩, hwi.symm⟩)
        have h4 : s(j, w) ∈ insert s(i, j) E := hsub (mk_mem_pairsOf.2 ⟨⟨by simp, by simp⟩, hwj.symm⟩)
        refine ⟨w, mem_inter.2 ⟨mem_nb.2 ((mem_insert.1 h3).resolve_left fun h => ?_),
          mem_nb.2 ((mem_insert.1 h4).resolve_left fun h => ?_)⟩, rfl⟩
        · exact hwj (Sym2.congr_right.1 h)
        · rw [Sym2.eq_swap (a := i)] at h
          exact hwi (Sym2.congr_right.1 h)
      · exact Or.inl ⟨hT, fun e he' => (mem_insert.1 (hsub he')).resolve_left fun h => h2 (h ▸ he')⟩
    · rintro (⟨hT, hsub⟩ | ⟨w, hwm, rfl⟩)
      · exact ⟨hT, hsub.trans (subset_insert _ _)⟩
      · obtain ⟨hwi, hwj⟩ := hw w hwm
        obtain ⟨h2, h3⟩ := mem_inter.1 hwm
        refine ⟨card_triple hij hwi.symm hwj.symm, ?_⟩
        rw [pairsOf_triple hij hwi.symm hwj.symm]
        intro e he'
        simp only [mem_insert, mem_singleton] at he'
        rcases he' with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_nb.1 h2)
        · exact mem_insert_of_mem (mem_nb.1 h3)
  have h2 : Disjoint ((univ.powersetCard 3).filter fun T : Finset V => pairsOf T ⊆ E)
      ((nb E i ∩ nb E j).image fun w => {i, j, w}) := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨w, -, rfl⟩ := mem_image.1 hT'
    exact he ((mem_filter.1 hT).2 (mk_mem_pairsOf.2 ⟨⟨by simp, by simp⟩, hij⟩))
  rw [tri, h1, card_union_of_disjoint h2, ← tri, card_image_of_injOn]
  intro w hwm w' _ hww
  obtain ⟨hwi, hwj⟩ := hw w hwm
  have h3 : w ∈ ({i, j, w'} : Finset V) := by
    rw [← show ({i, j, w} : Finset V) = {i, j, w'} from hww]; simp
  simpa [hwi, hwj] using h3

lemma edgeSum_insert {E : Finset (Sym2 V)} {i j : V} (he : s(i, j) ∉ E) (s : V → ℝ) :
    edgeSum s (insert s(i, j) E) = s i * s j + edgeSum s E := by
  rw [edgeSum, sum_insert he]; rfl

lemma edgeSum_congr {E : Finset (Sym2 V)} {s t : V → ℝ} (h : ∀ e ∈ E, ∀ v ∈ e, s v = t v) :
    edgeSum s E = edgeSum t E := by
  refine sum_congr rfl fun e he => ?_
  induction e with | _ u v =>
  show s u * s v = t u * t v
  rw [h _ he u (Sym2.mem_mk_left _ _), h _ he v (Sym2.mem_mk_right _ _)]

/-- Lowering `s i` by one lowers the sum over the edges by the sum over the neighbours of `i`. -/
lemma edgeSum_shift {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬e.IsDiag) (s : V → ℝ) (i : V) :
    edgeSum (fun v => s v - if v = i then 1 else 0) E = edgeSum s E - ∑ l ∈ nb E i, s l := by
  set t : V → ℝ := fun v => s v - if v = i then 1 else 0 with ht
  let L : (V → ℝ) → Sym2 V → ℝ := fun s e =>
    Sym2.lift ⟨fun u v => s u * s v, fun u v => mul_comm (s u) (s v)⟩ e
  have h1 : ∑ l ∈ nb E i, s l = ∑ e ∈ E.filter (fun e => i ∈ e), (L s e - L t e) := by
    refine sum_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ j' _ h => ?_) (fun e he => ?_)
      fun j hj => ?_
    · exact mem_filter.2 ⟨mem_nb.1 hj, Sym2.mem_mk_left i j⟩
    · exact Sym2.congr_right.1 h
    · obtain ⟨he, j, rfl⟩ := mem_filter.1 he
      exact ⟨j, mem_nb.2 he, rfl⟩
    · have hji : j ≠ i := fun h => hE _ (mem_nb.1 hj) (by simp [h])
      show s j = s i * s j - t i * t j
      simp only [ht, ite_true, hji, ite_false]
      ring
  have h2 : ∑ e ∈ E, (L s e - L t e) = ∑ e ∈ E.filter (fun e => i ∈ e), (L s e - L t e) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h3 : i ∈ e
    · simp only [h3, ite_true]
    · simp only [h3, ite_false]
      induction e with | _ u v =>
      have hu : u ≠ i := fun h => h3 (h ▸ Sym2.mem_mk_left _ _)
      have hv : v ≠ i := fun h => h3 (h ▸ Sym2.mem_mk_right _ _)
      show s u * s v - t u * t v = 0
      simp only [ht, hu, hv, ite_false]
      ring
  have h3 : edgeSum s E - edgeSum t E = ∑ e ∈ E, (L s e - L t e) := (sum_sub_distrib _ _).symm
  rw [h1, ← h2, ← h3]; ring

/-- A sum changes only by the changed terms. -/
lemma sum_change {F F' : V → ℝ} (Z : Finset V) (h : ∀ v ∉ Z, F' v = F v) :
    ∑ v, F' v = ∑ v, F v + ∑ v ∈ Z, (F' v - F v) := by
  have h1 : ∑ v ∈ Z, (F' v - F v) = ∑ v, (F' v - F v) :=
    sum_subset (subset_univ _) fun v _ hv => by rw [h v hv, sub_self]
  rw [h1, sum_sub_distrib]; ring

end Graph

/-! ### The increments of `Ψ` -/

section Increment

variable {d : V → ℕ} {S : Prescription V}

lemma notDiag_of_pairs (hS : Compatible ⊥ S) : ∀ e ∈ S.pairs, ¬e.IsDiag := by
  intro e he
  induction e with | _ u v =>
  rcases mem_pairs.1 he with h | h
  · exact hS.proper _ h
  · simpa using (mem_blockPairs.1 h).1

lemma notMem_pairs_of_fresh {j : V} (hj : j ∉ S.points) (v : V) : s(v, j) ∉ S.pairs := fun h =>
  hj (S.within_points.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))

lemma nb_fresh {j : V} (hj : j ∉ S.points) : nb S.pairs j = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_nb, Sym2.eq_swap] at hv
  exact notMem_pairs_of_fresh hj v hv

lemma fdeg_fresh {j : V} (hj : j ∉ S.points) : S.fdeg j = 0 := by
  rw [fdeg, card_eq_zero, filter_eq_empty_iff]
  exact fun e he h => hj (S.within_points.2 e he j h)

lemma pairs_union_pair (S : Prescription V) (e : Sym2 V) :
    (S ∪ pair e).pairs = insert e S.pairs := by
  rw [pairs_union, union_comm]
  have h : (pair e).pairs = {e} := by ext z; simp [mem_pairs, blockPairs]
  rw [h, ← insert_eq]

/-- The sum `W_i` of `s_l` over the neighbours of `i` in `Γ`. -/
noncomputable def nbSum (d : V → ℕ) (S : Prescription V) (i : V) : ℝ :=
  ∑ l ∈ nb S.pairs i, resid d S l

/-- `N` times the missing weight in the first marginal relation. -/
noncomputable def freeGap (d : V → ℕ) (S : Prescription V) (i : V) : ℝ :=
  1 + S.gdeg i + (2 * S.free.card + nbSum d S i + resid d S i) / meanDeg d

/-- **The increment of `Ψ` for one more free pair** `ij` with a new point `j`. It is affine in `s_j`,
and at `s_j = β` it is the number `freeGap`. -/
theorem psi_union_pair (hS : Compatible ⊥ S) (hh : meanDeg d ≠ 0) {i j : V} (hij : i ≠ j)
    (hj : j ∉ S.points) : psi d (S ∪ pair s(i, j)) = psi d S + freeGap d S i +
      (betaOf d + 1 - resid d S i) / meanDeg d * (resid d S j - betaOf d) := by
  have he : s(i, j) ∉ S.pairs := notMem_pairs_of_fresh hj i
  have hef : s(i, j) ∉ S.free := fun h => he (mem_pairs.2 (Or.inl h))
  have hnbj := nb_fresh hj
  have hgj : S.gdeg j = 0 := by rw [gdeg_eq, hnbj, card_empty]
  have h1 : (S ∪ pair s(i, j)).free.card = S.free.card + 1 := by
    rw [free_union, free_pair, card_union_of_disjoint (disjoint_singleton_right.2 hef),
      card_singleton]
  have h2 : (S ∪ pair s(i, j)).blocks.card = S.blocks.card := by simp
  have h3 : ∀ v, (S ∪ pair s(i, j)).fdeg v =
      S.fdeg v + ((if v = i then 1 else 0) + if v = j then 1 else 0) := by
    intro v
    rw [fdeg_union (by simpa using hef)]
    congr 1
    simp only [fdeg, free_pair, filter_singleton, Sym2.mem_iff]
    by_cases hvi : v = i
    · simp [hvi, hij]
    · by_cases hvj : v = j
      · subst hvj; simp [hij.symm]
      · simp [hvi, hvj]
  have h4 : ∀ v, (S ∪ pair s(i, j)).gdeg v =
      S.gdeg v + ((if v = i then 1 else 0) + if v = j then 1 else 0) := by
    intro v
    rw [gdeg, pairs_union_pair, filter_insert]
    by_cases hv : v ∈ s(i, j)
    · simp only [hv, ite_true]
      rw [card_insert_of_notMem fun h => he (mem_filter.1 h).1]
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · simp [gdeg, hij]
      · simp [gdeg, hij.symm]
    · simp only [hv, ite_false]
      rw [Sym2.mem_iff, not_or] at hv
      simp [gdeg, hv.1, hv.2]
  have h5 : ∀ v, resid d (S ∪ pair s(i, j)) v =
      resid d S v - ((if v = i then 1 else 0) + if v = j then 1 else 0) := by
    intro v
    rw [resid, resid, h3]
    push_cast
    ring
  have h6 : triangles (S ∪ pair s(i, j)) = triangles S := by
    rw [triangles_eq, triangles_eq, pairs_union_pair, tri_insert hij he, hnbj, inter_empty,
      card_empty, add_zero]
  have h7 : edgeSum (resid d (S ∪ pair s(i, j))) (S ∪ pair s(i, j)).pairs =
      (resid d S i - 1) * (resid d S j - 1) + (edgeSum (resid d S) S.pairs - nbSum d S i) := by
    rw [pairs_union_pair, edgeSum_insert he, h5, h5]
    congr 1
    · simp [hij, hij.symm]
    · rw [nbSum, ← edgeSum_shift (notDiag_of_pairs hS)]
      refine edgeSum_congr fun e he' v hv => ?_
      have hvj : v ≠ j := fun h => hj (S.within_points.mem_of_mem_pairs he' (h ▸ hv))
      rw [h5]; simp [hvj]
  have hZ : ∀ {F F' : V → ℝ}, (∀ v, v ≠ i → v ≠ j → F' v = F v) →
      ∑ v, F' v = ∑ v, F v + ((F' i - F i) + (F' j - F j)) := by
    intro F F' h
    rw [sum_change {i, j} fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact h v hv.1 hv.2, sum_pair hij]
  have h8 : ∑ v, resid d (S ∪ pair s(i, j)) v ^ 2 = ∑ v, resid d S v ^ 2 +
      (((resid d S i - 1) ^ 2 - resid d S i ^ 2) + ((resid d S j - 1) ^ 2 - resid d S j ^ 2)) := by
    rw [hZ (F := fun v => resid d S v ^ 2) fun v h h' => by simp [h5, h, h']]
    simp [h5, hij, hij.symm]
  have h9 : ∑ v, (((S ∪ pair s(i, j)).gdeg v).choose 2 : ℝ) =
      ∑ v, ((S.gdeg v).choose 2 : ℝ) + S.gdeg i := by
    rw [hZ (F := fun v => ((S.gdeg v).choose 2 : ℝ)) fun v h h' => by simp [h4, h, h']]
    simp only [h4, hij, hij.symm, ite_true, ite_false, hgj, Nat.cast_choose_two]
    push_cast
    ring
  have h10 : ∑ v, ((S ∪ pair s(i, j)).gdeg v : ℝ) * resid d (S ∪ pair s(i, j)) v =
      ∑ v, (S.gdeg v : ℝ) * resid d S v + (((S.gdeg i + 1) * (resid d S i - 1) -
        S.gdeg i * resid d S i) + (resid d S j - 1)) := by
    rw [hZ (F := fun v => (S.gdeg v : ℝ) * resid d S v) fun v h h' => by simp [h4, h5, h, h']]
    simp [h4, h5, hij, hij.symm, hgj]
  rw [psi, psi, h1, h2, h6, h7, h8, h9, h10, freeGap, gammaOf]
  push_cast
  field_simp
  ring

/-- The number of the points `l` that are missing in the second marginal relation. -/
def blockGap (S : Prescription V) (i j : V) : ℝ :=
  2 + S.gdeg i + S.gdeg j - (nb S.pairs i ∩ nb S.pairs j).card

/-- **The increment of `Ψ` for one more block** `ijl` with a new point `l`. -/
theorem psi_union_block (hh : meanDeg d ≠ 0) {i j l : V} (hij : i ≠ j)
    (hp : s(i, j) ∉ S.pairs) (hli : l ≠ i) (hlj : l ≠ j) (hl : l ∉ S.points) :
    psi d (S ∪ block {i, j, l}) = psi d S + blockGap S i j -
      (resid d S i + meanDeg d) * (resid d S j + meanDeg d) / meanDeg d -
      resid d S l * (1 + (resid d S i + resid d S j) / meanDeg d) := by
  have hnbl := nb_fresh hl
  have hgl : S.gdeg l = 0 := by rw [gdeg_eq, hnbl, card_empty]
  have hil := notMem_pairs_of_fresh hl i
  have hjl := notMem_pairs_of_fresh hl j
  have hne1 : s(i, l) ≠ s(i, j) := fun h => hlj (Sym2.congr_right.1 h)
  have hne2 : s(j, l) ≠ s(i, j) := fun h => hli (Sym2.congr_right.1 (h.trans Sym2.eq_swap))
  have hne3 : s(j, l) ≠ s(i, l) := fun h => hij (Sym2.congr_left.1 h).symm
  have hbl : ({i, j, l} : Finset V) ∉ S.blocks := fun h => hl (S.within_points.1 _ h _ (by simp))
  have hpairs : (S ∪ block {i, j, l}).pairs = insert s(j, l) (insert s(i, l) (insert s(i, j) S.pairs)) := by
    have h : (block {i, j, l}).pairs = {s(i, j), s(i, l), s(j, l)} := by
      rw [← pairsOf_triple hij hli.symm hlj.symm]
      ext z; simp [mem_pairs, blockPairs]
    rw [pairs_union, h]
    ext z
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have e2 : s(i, l) ∉ insert s(i, j) S.pairs := by simp only [mem_insert, not_or]; exact ⟨hne1, hil⟩
  have e3 : s(j, l) ∉ insert s(i, l) (insert s(i, j) S.pairs) := by
    simp only [mem_insert, not_or]; exact ⟨hne3, hne2, hjl⟩
  have h1 : (S ∪ block {i, j, l}).free = S.free := by simp
  have h2 : (S ∪ block {i, j, l}).blocks.card = S.blocks.card + 1 := by
    rw [blocks_union, blocks_block, card_union_of_disjoint (disjoint_singleton_right.2 hbl),
      card_singleton]
  have h5 : resid d (S ∪ block {i, j, l}) = resid d S := by
    funext v; simp only [resid, fdeg, h1]
  have h4 : ∀ v, (S ∪ block {i, j, l}).gdeg v =
      S.gdeg v + 2 * ((if v = i then 1 else 0) + (if v = j then 1 else 0) + if v = l then 1 else 0) := by
    intro v
    rw [gdeg, hpairs, card_filter, sum_insert e3, sum_insert e2, sum_insert hp, ← card_filter,
      IsPath.ite_mem_pair hlj.symm, IsPath.ite_mem_pair hli.symm, IsPath.ite_mem_pair hij]
    rw [gdeg]; ring
  have h6 : (triangles (S ∪ block {i, j, l}) : ℝ) =
      triangles S + (nb S.pairs i ∩ nb S.pairs j).card + 1 := by
    have h7 : nb (insert s(i, j) S.pairs) i ∩ nb (insert s(i, j) S.pairs) l = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      have hw2 := mem_nb.1 (mem_inter.1 hw).2
      rcases mem_insert.1 hw2 with h | h
      · have : l ∈ s(i, j) := h ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h
        · exact hli h
        · exact hlj h
      · rw [Sym2.eq_swap] at h
        exact notMem_pairs_of_fresh hl w h
    have h8 : nb (insert s(i, l) (insert s(i, j) S.pairs)) j ∩
        nb (insert s(i, l) (insert s(i, j) S.pairs)) l = {i} := by
      ext w
      simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h | h | h⟩
        · rw [Sym2.eq_swap (a := i)] at h
          exact Sym2.congr_right.1 h
        · have : l ∈ s(i, j) := h ▸ Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.1 this with h | h
          · exact absurd h hli
          · exact absurd h hlj
        · rw [Sym2.eq_swap] at h
          exact absurd h (notMem_pairs_of_fresh hl w)
      · rintro rfl
        exact ⟨Or.inr (Or.inl Sym2.eq_swap), Or.inl Sym2.eq_swap⟩
    rw [triangles_eq, hpairs, tri_insert hlj.symm e3, h8, tri_insert hli.symm e2, h7, tri_insert hij hp,
      triangles_eq, card_singleton, card_empty]
    push_cast; ring
  have h7 : edgeSum (resid d S) (S ∪ block {i, j, l}).pairs = edgeSum (resid d S) S.pairs +
      (resid d S i * resid d S j + resid d S i * resid d S l + resid d S j * resid d S l) := by
    rw [hpairs, edgeSum_insert e3, edgeSum_insert e2, edgeSum_insert hp]; ring
  have hZ : ∀ {F F' : V → ℝ}, (∀ v, v ≠ i → v ≠ j → v ≠ l → F' v = F v) →
      ∑ v, F' v = ∑ v, F v + ((F' i - F i) + ((F' j - F j) + (F' l - F l))) := by
    intro F F' h
    rw [sum_change {i, j, l} fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact h v hv.1 hv.2.1 hv.2.2, sum_insert (by simp [hij, hli.symm]), sum_pair hlj.symm]
  have h9 : ∑ v, (((S ∪ block {i, j, l}).gdeg v).choose 2 : ℝ) =
      ∑ v, ((S.gdeg v).choose 2 : ℝ) + (2 * S.gdeg i + 2 * S.gdeg j + 3) := by
    rw [hZ (F := fun v => ((S.gdeg v).choose 2 : ℝ)) fun v h h' h'' => by simp [h4, h, h', h'']]
    simp only [h4, hij, hij.symm, hli, hli.symm, hlj, hlj.symm, ite_true, ite_false, hgl,
      Nat.cast_choose_two]
    push_cast
    ring
  have h10 : ∑ v, ((S ∪ block {i, j, l}).gdeg v : ℝ) * resid d S v =
      ∑ v, (S.gdeg v : ℝ) * resid d S v + 2 * (resid d S i + resid d S j + resid d S l) := by
    rw [hZ (F := fun v => (S.gdeg v : ℝ) * resid d S v) fun v h h' h'' => by simp [h4, h, h', h'']]
    simp only [h4, hij, hij.symm, hli, hli.symm, hlj, hlj.symm, ite_true, ite_false, hgl]
    push_cast
    ring
  rw [psi, psi, h5, h1, h2, h6, h7, h9, h10, blockGap]
  push_cast
  field_simp
  ring

end Increment

/-! ### Bounds

All bounds are for compatible prescriptions of size at most `B`, for degrees `d_v ≤ K h` and `h ≥ 1`.
This is weaker than the window (4.1). -/

section Bounds

variable {d : V → ℕ} {S : Prescription V} {K : ℝ} {B : ℕ}

/-- The bound of `|s_v| / h`. -/
def cS (K : ℝ) (B : ℕ) : ℝ := K + B + 1

/-- The bound of `β / h` and of `|γ|`. -/
def cBeta (K : ℝ) : ℝ := (K + 1) ^ 2

/-- The bound of `|Ψ| / h`. -/
noncomputable def cPsi (K : ℝ) (B : ℕ) : ℝ :=
  cBeta K * (2 * B * (B + 2 * (K + 1))) + B + (B ^ 2 + B * cBeta K ^ 2) + 5 / 2 * B + 9 * B ^ 2 +
    27 * B ^ 3 + 3 * B * cS K B + 3 * B * cS K B ^ 2

lemma cS_nonneg (hK : 1 ≤ K) : 1 ≤ cS K B := by
  have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  unfold cS; linarith

lemma cBeta_nonneg (hK : 1 ≤ K) : 1 ≤ cBeta K := by unfold cBeta; nlinarith

lemma cPsi_nonneg (hK : 1 ≤ K) : 0 ≤ cPsi K B := by
  have := cS_nonneg (B := B) hK
  have := cBeta_nonneg hK
  unfold cPsi; positivity

lemma card_pos_of (hh : 1 ≤ meanDeg d) : (0 : ℝ) < Fintype.card V := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h | h
  · rw [meanDeg, ← h, div_zero] at hh; linarith
  · exact h

lemma degSum_eq (hh : 1 ≤ meanDeg d) : degSum d = Fintype.card V * meanDeg d := by
  have := card_pos_of hh
  rw [meanDeg]; field_simp

lemma sum_dev (hh : 1 ≤ meanDeg d) : ∑ v, ((d v : ℝ) - meanDeg d) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← degSum_eq hh, degSum, sub_self]

lemma degVar_eq (hh : 1 ≤ meanDeg d) : degVar d = betaOf d * degSum d := by
  have h1 := card_pos_of hh
  have h2 := degSum_eq hh
  have : degSum d ≠ 0 := by rw [h2]; positivity
  rw [betaOf]; field_simp

section Fix

variable (hh : 1 ≤ meanDeg d) (hK : 1 ≤ K) (hd : ∀ v, (d v : ℝ) ≤ K * meanDeg d)

include hh hK hd

lemma beta_bounds : 0 ≤ betaOf d ∧ betaOf d ≤ cBeta K * meanDeg d := by
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  have hD0 : 0 < degSum d := by rw [hD]; positivity
  have hV0 : 0 ≤ degVar d := sum_nonneg fun v _ => sq_nonneg _
  refine ⟨div_nonneg hV0 hD0.le, ?_⟩
  rw [betaOf, div_le_iff₀ hD0]
  have h1 : ∀ v ∈ (univ : Finset V), ((d v : ℝ) - meanDeg d) ^ 2 ≤ ((K + 1) * meanDeg d) ^ 2 := by
    intro v _
    have h2 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
    have h3 : 0 ≤ K * meanDeg d := by positivity
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ (K + 1) * meanDeg d), abs_le]
    constructor <;> nlinarith [hd v]
  refine (sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_univ, hD, cBeta]; ring

lemma gamma_bound : |gammaOf d| ≤ cBeta K := by
  obtain ⟨h1, h2⟩ := beta_bounds hh hK hd
  have hh0 : 0 < meanDeg d := by linarith
  have h3 : 0 ≤ betaOf d / (2 * meanDeg d) := by positivity
  have h4 : betaOf d / (2 * meanDeg d) ≤ cBeta K / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h5 := cBeta_nonneg hK
  rw [gammaOf, abs_le]
  constructor <;> linarith

variable (hB : S.size ≤ B)

include hB

omit hh hK hd in
lemma fdeg_le (v : V) : (S.fdeg v : ℝ) ≤ B := by
  have h1 : S.fdeg v ≤ S.free.card := card_filter_le _ _
  exact_mod_cast h1.trans ((Nat.le_add_left _ _).trans hB)

lemma abs_resid_le (v : V) : |resid d S v| ≤ cS K B * meanDeg d := by
  have h1 := fdeg_le hB v
  have h2 : (0 : ℝ) ≤ S.fdeg v := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
  have h4 : (B : ℝ) ≤ B * meanDeg d := le_mul_of_one_le_right (Nat.cast_nonneg _) hh
  have h5 : 0 ≤ K * meanDeg d := by positivity
  have h6 := hd v
  have h7 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  rw [resid, cS, abs_le]
  constructor <;> nlinarith

lemma abs_r_le (v : V) : |resid d S v + meanDeg d| ≤ cS K B * meanDeg d := by
  have h1 := fdeg_le hB v
  have h2 : (0 : ℝ) ≤ S.fdeg v := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
  have h4 : (B : ℝ) ≤ B * meanDeg d := le_mul_of_one_le_right (Nat.cast_nonneg _) hh
  have h5 : 0 ≤ K * meanDeg d := by positivity
  have h6 := hd v
  have h7 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  rw [resid, cS, abs_le]
  constructor <;> nlinarith

omit hh hK hd

lemma card_pairs_le (hS : Compatible ⊥ S) : S.pairs.card ≤ 3 * B := by
  rw [((compatible_iff_card hS.proper').1 hS).1]
  rw [size] at hB
  omega

lemma gdeg_le (hS : Compatible ⊥ S) (v : V) : (S.gdeg v : ℝ) ≤ 3 * B := by
  have h1 : S.gdeg v ≤ S.pairs.card := card_filter_le _ _
  exact_mod_cast h1.trans (card_pairs_le hB hS)

lemma sum_gdeg_le (hS : Compatible ⊥ S) : ∑ v, (S.gdeg v : ℝ) ≤ 6 * B := by
  have h1 : ∑ v, S.gdeg v = 2 * S.pairs.card :=
    sum_fdeg (S := ⟨∅, S.pairs⟩) (notDiag_of_pairs hS)
  have h2 := card_pairs_le hB hS
  have h3 : ∑ v, S.gdeg v ≤ 6 * B := by omega
  exact_mod_cast h3

lemma sum_fdeg_le (hS : Compatible ⊥ S) : ∑ v, (S.fdeg v : ℝ) ≤ 2 * B := by
  have h1 := sum_fdeg hS.proper
  rw [size] at hB
  exact_mod_cast (by omega : ∑ v, S.fdeg v ≤ 2 * B)

lemma points_le (hS : Compatible ⊥ S) : (S.points.card : ℝ) ≤ 3 * B := by
  have h1 := Prescription.card_points_le hS.proper'
  exact_mod_cast (by omega : S.points.card ≤ 3 * B)

lemma triangles_le (hS : Compatible ⊥ S) : (triangles S : ℝ) ≤ 27 * (B : ℝ) ^ 3 := by
  have h1 : (univ.powersetCard 3).filter (fun T : Finset V => pairsOf T ⊆ S.pairs) ⊆
      S.points.powersetCard 3 := by
    intro T hT
    obtain ⟨h2, h3⟩ := mem_filter.1 hT
    have h4 := (mem_powersetCard.1 h2).2
    refine mem_powersetCard.2 ⟨fun v hv => ?_, h4⟩
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < T.card) v
    exact S.within_points.mem_of_mem_pairs (h3 (mk_mem_pairsOf.2 ⟨⟨hv, hw⟩, hwv.symm⟩))
      (Sym2.mem_mk_left _ _)
  have h2 : triangles S ≤ S.points.card ^ 3 := by
    refine (card_le_card h1).trans ?_
    rw [card_powersetCard]
    exact Nat.choose_le_pow _ _
  have h3 := points_le hB hS
  calc (triangles S : ℝ) ≤ (S.points.card : ℝ) ^ 3 := by exact_mod_cast h2
    _ ≤ (3 * B) ^ 3 := by gcongr
    _ = _ := by ring

include hh hK hd

/-- **`Ψ(𝒮) = O(h)`.** -/
theorem abs_psi_le (hS : Compatible ⊥ S) : |psi d S| ≤ cPsi K B * meanDeg d := by
  set h := meanDeg d with hhdef
  have hh0 : 0 < h := by linarith
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hs := abs_resid_le hh hK hd hB
  have hcS := cS_nonneg (B := B) hK
  have hcB := cBeta_nonneg hK
  obtain ⟨hβ0, hβ⟩ := beta_bounds hh hK hd
  have hγ := gamma_bound hh hK hd
  have hnf : (S.free.card : ℝ) ≤ B := by
    rw [size] at hB; exact_mod_cast (by omega : S.free.card ≤ B)
  have hnb : (S.blocks.card : ℝ) ≤ B := by
    rw [size] at hB; exact_mod_cast (by omega : S.blocks.card ≤ B)
  have hnf0 : (0 : ℝ) ≤ S.free.card := Nat.cast_nonneg _
  have hnb0 : (0 : ℝ) ≤ S.blocks.card := Nat.cast_nonneg _
  -- a constant is at most the constant times `h`
  have up : ∀ {c : ℝ}, 0 ≤ c → c ≤ c * h := fun hc => le_mul_of_one_le_right hc hh
  have t1 : |gammaOf d * (∑ v, resid d S v ^ 2 - degVar d)| ≤
      cBeta K * (2 * B * (B + 2 * (K + 1))) * h := by
    have h1 : |∑ v, resid d S v ^ 2 - degVar d| ≤ 2 * B * ((B + 2 * (K + 1)) * h) := by
      rw [degVar, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ v ∈ (univ : Finset V), |resid d S v ^ 2 - ((d v : ℝ) - meanDeg d) ^ 2| ≤
          S.fdeg v * ((B + 2 * (K + 1)) * h) := by
        intro v _
        have e1 : resid d S v ^ 2 - ((d v : ℝ) - meanDeg d) ^ 2 =
            S.fdeg v * (S.fdeg v - 2 * ((d v : ℝ) - h)) := by rw [resid]; ring
        have h3 : (0 : ℝ) ≤ S.fdeg v := Nat.cast_nonneg _
        have h4 := fdeg_le hB v
        have h5 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
        have h6 := up hb
        have h7 : 0 ≤ K * h := by positivity
        have h8 := hd v
        rw [e1, abs_mul, abs_of_nonneg h3]
        refine mul_le_mul_of_nonneg_left ?_ h3
        rw [abs_le]
        constructor <;> nlinarith
      refine (sum_le_sum h2).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_fdeg_le hB hS) (by positivity)
    rw [abs_mul]
    calc _ ≤ cBeta K * (2 * B * ((B + 2 * (K + 1)) * h)) :=
          mul_le_mul hγ h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : |(S.free.card : ℝ) / 2| ≤ B * h := by
    rw [abs_of_nonneg (by positivity)]
    have := up hb
    linarith
  have t3 : |((S.free.card : ℝ) ^ 2 - S.free.card * betaOf d ^ 2) / h| ≤
      (B ^ 2 + B * cBeta K ^ 2) * h := by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have h1 : (S.free.card : ℝ) ^ 2 ≤ B ^ 2 := by gcongr
    have h2 : S.free.card * betaOf d ^ 2 ≤ B * (cBeta K * h) ^ 2 := by gcongr
    have h3 : (0 : ℝ) ≤ (S.free.card : ℝ) ^ 2 := by positivity
    have h4 : 0 ≤ S.free.card * betaOf d ^ 2 := by positivity
    have h5 : (1 : ℝ) ≤ h * h := by nlinarith
    have h6 : (B : ℝ) ^ 2 ≤ B ^ 2 * (h * h) := le_mul_of_one_le_right (by positivity) h5
    have h7 : 0 ≤ (B : ℝ) * (cBeta K * h) ^ 2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have t4 : |(3 / 2 - h) * S.blocks.card| ≤ 5 / 2 * B * h := by
    rw [abs_mul, abs_of_nonneg hnb0]
    have h1 : |3 / 2 - h| ≤ 5 / 2 * h := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 5 / 2 * h * B := by gcongr
      _ = _ := by ring
  have t5 : |(∑ v, ((S.gdeg v).choose 2 : ℝ)) / 2| ≤ 9 * B ^ 2 * h := by
    have h1 : ∑ v, ((S.gdeg v).choose 2 : ℝ) ≤ 18 * B ^ 2 := by
      have h2 : ∀ v ∈ (univ : Finset V), ((S.gdeg v).choose 2 : ℝ) ≤ S.gdeg v * (3 * B) := by
        intro v _
        have h3 := gdeg_le hB hS v
        have h4 : (0 : ℝ) ≤ S.gdeg v := Nat.cast_nonneg _
        rw [Nat.cast_choose_two]
        nlinarith
      refine (sum_le_sum h2).trans ?_
      rw [← sum_mul]
      calc _ ≤ 6 * (B : ℝ) * (3 * B) :=
            mul_le_mul_of_nonneg_right (sum_gdeg_le hB hS) (by positivity)
        _ = _ := by ring
    have h2 : 0 ≤ ∑ v, ((S.gdeg v).choose 2 : ℝ) := sum_nonneg fun v _ => Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity)]
    have := up (c := 9 * (B : ℝ) ^ 2) (by positivity)
    linarith
  have t6 : |(triangles S : ℝ)| ≤ 27 * B ^ 3 * h := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (triangles_le hB hS).trans (up (by positivity))
  have t7 : |(∑ v, (S.gdeg v : ℝ) * resid d S v) / 2| ≤ 3 * B * cS K B * h := by
    have h1 : |∑ v, (S.gdeg v : ℝ) * resid d S v| ≤ 6 * B * (cS K B * h) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∀ v ∈ (univ : Finset V), |(S.gdeg v : ℝ) * resid d S v| ≤
          S.gdeg v * (cS K B * h) := fun v _ => by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hs v) (Nat.cast_nonneg _)
      refine (sum_le_sum h2).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_gdeg_le hB hS) (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have t8 : |edgeSum (resid d S) S.pairs / h| ≤ 3 * B * cS K B ^ 2 * h := by
    have h1 : |edgeSum (resid d S) S.pairs| ≤ 3 * B * ((cS K B * h) * (cS K B * h)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
        ((cS K B * h) * (cS K B * h)) fun e _ => ?_).trans ?_)
      · induction e with | _ u v =>
        show |resid d S u * resid d S v| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hs u) (hs v) (abs_nonneg _) (by positivity)
      · rw [nsmul_eq_mul]
        have : (S.pairs.card : ℝ) ≤ 3 * B := by exact_mod_cast card_pairs_le hB hS
        gcongr
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    calc _ ≤ _ := h1
      _ = _ := by ring
  rw [psi, cPsi]
  rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2]

/-- `|W_i| = O(h)`. -/
lemma abs_nbSum_le (hS : Compatible ⊥ S) (i : V) :
    |nbSum d S i| ≤ 3 * B * cS K B * meanDeg d := by
  have hcS := cS_nonneg (B := B) hK
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (cS K B * meanDeg d)
    fun l _ => abs_resid_le hh hK hd hB l).trans ?_)
  rw [nsmul_eq_mul, ← gdeg_eq]
  have := gdeg_le hB hS i
  calc _ ≤ 3 * (B : ℝ) * (cS K B * meanDeg d) := by gcongr
    _ = _ := by ring

/-- The bound of `|freeGap|`. -/
def cGap (K : ℝ) (B : ℕ) : ℝ := 1 + 5 * B + 3 * B * cS K B + cS K B

lemma abs_freeGap_le (hS : Compatible ⊥ S) (i : V) : |freeGap d S i| ≤ cGap K B := by
  have hh0 : 0 < meanDeg d := by linarith
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hnf : (S.free.card : ℝ) ≤ B := by
    rw [size] at hB; exact_mod_cast (by omega : S.free.card ≤ B)
  have hnf0 : (0 : ℝ) ≤ S.free.card := Nat.cast_nonneg _
  have h1 : |(2 * S.free.card + nbSum d S i + resid d S i) / meanDeg d| ≤
      2 * B + 3 * B * cS K B + cS K B := by
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have h2 := abs_nbSum_le hh hK hd hB hS i
    have h3 := abs_resid_le hh hK hd hB i
    have h4 : (2 : ℝ) * B ≤ 2 * B * meanDeg d := le_mul_of_one_le_right (by positivity) hh
    rw [abs_le] at h2 h3 ⊢
    constructor <;> nlinarith
  have h2 := gdeg_le hB hS i
  have h3 : (0 : ℝ) ≤ S.gdeg i := Nat.cast_nonneg _
  rw [freeGap, cGap]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end Fix

end Bounds

/-! ### Lemma 4.2 -/

section Marginals

variable {d : V → ℕ} {S : Prescription V} {K : ℝ} {B : ℕ}

lemma compatible_union_pair (hS : Compatible ⊥ S) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs) :
    Compatible ⊥ (S ∪ pair s(i, j)) := by
  rw [compatible_iff_card (hS.proper'.union ⟨by simp, by simpa using hij⟩)]
  refine ⟨?_, fun u v _ h => h⟩
  rw [pairs_union_pair, card_insert_of_notMem hp, ((compatible_iff_card hS.proper').1 hS).1, free_union,
    free_pair, card_union_of_disjoint (disjoint_singleton_right.2 fun h => hp (mem_pairs.2 (Or.inl h))),
    card_singleton, blocks_union, blocks_pair, union_empty]
  ring

lemma compatible_union_block (hS : Compatible ⊥ S) {i j l : V} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (h1 : s(i, j) ∉ S.pairs) (h2 : s(i, l) ∉ S.pairs) (h3 : s(j, l) ∉ S.pairs) :
    Compatible ⊥ (S ∪ block {i, j, l}) := by
  have hb : (block {i, j, l}).Proper := ⟨by
    intro b hb
    rw [blocks_block, mem_singleton] at hb
    rw [hb, card_triple hij hil hjl], by simp⟩
  have hbp : (block {i, j, l}).pairs = {s(i, j), s(i, l), s(j, l)} := by
    rw [← pairsOf_triple hij hil hjl]
    ext z; simp [mem_pairs, blockPairs]
  have hd : Disjoint S.pairs (block {i, j, l}).pairs := by
    rw [hbp]
    simp [h1, h2, h3]
  obtain ⟨h4, -⟩ := disjoint_of_pairs hd hb
  rw [compatible_iff_card (hS.proper'.union hb)]
  refine ⟨?_, fun u v _ h => h⟩
  have h5 : (block {i, j, l}).pairs.card = 3 := by
    rw [hbp, ← pairsOf_triple hij hil hjl, card_pairsOf (card_triple hij hil hjl)]
  rw [pairs_union, card_union_of_disjoint hd, h5, ((compatible_iff_card hS.proper').1 hS).1, blocks_union,
    card_union_of_disjoint h4, free_union, free_block, union_empty, blocks_block, card_singleton]
  ring

lemma newNeighbours_compl (S : Prescription V) (i : V) :
    (newNeighbours S i)ᶜ = insert i (nb S.pairs i) := by
  ext j
  simp only [newNeighbours, mem_compl, mem_filter, mem_univ, true_and, mem_insert, mem_nb]
  tauto

lemma sum_newNeighbours (hS : Compatible ⊥ S) (i : V) (f : V → ℝ) :
    ∑ j ∈ newNeighbours S i, f j = ∑ j, f j - f i - ∑ j ∈ nb S.pairs i, f j := by
  have h1 := sum_add_sum_compl (newNeighbours S i) f
  have h2 : i ∉ nb S.pairs i := fun h => notDiag_of_pairs hS _ (mem_nb.1 h) (by simp)
  rw [newNeighbours_compl, sum_insert h2] at h1
  linarith

lemma newThirds_compl {i j : V} : (newThirds S i j)ᶜ = {i, j} ∪ (nb S.pairs i ∪ nb S.pairs j) := by
  ext l
  simp only [newThirds, mem_compl, mem_filter, mem_univ, true_and, mem_insert, mem_nb, mem_union,
    mem_singleton]
  tauto

lemma card_newThirds (hS : Compatible ⊥ S) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs) :
    ((newThirds S i j).card : ℝ) = Fintype.card V - blockGap S i j := by
  have h1 := card_add_card_compl (newThirds S i j)
  have h2 : Disjoint ({i, j} : Finset V) (nb S.pairs i ∪ nb S.pairs j) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv
    simp only [mem_union, mem_nb] at hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact notDiag_of_pairs hS _ h (by simp)
    · exact hp (by rwa [Sym2.eq_swap])
    · exact hp h
    · exact notDiag_of_pairs hS _ h (by simp)
  have h3 := card_union_add_card_inter (nb S.pairs i) (nb S.pairs j)
  rw [newThirds_compl, card_union_of_disjoint h2, card_pair hij] at h1
  rw [← gdeg_eq, ← gdeg_eq] at h3
  have h4 : ((newThirds S i j).card : ℝ) + (2 + (nb S.pairs i ∪ nb S.pairs j).card) =
      Fintype.card V := by exact_mod_cast h1
  have h5 : ((nb S.pairs i ∪ nb S.pairs j).card : ℝ) + (nb S.pairs i ∩ nb S.pairs j).card =
      S.gdeg i + S.gdeg j := by exact_mod_cast h3
  rw [blockGap]; linarith

/-- The constant of the first marginal relation. -/
noncomputable def margConst₁ (K : ℝ) (B : ℕ) : ℝ :=
  K ^ (2 * B) * cS K B * ((cPsi K B + cGap K B) * cGap K B +
    (cBeta K + 1 + cS K B) * (2 * B * (K + cS K B + cBeta K) +
      (1 + 3 * B) * (cS K B * (cS K B + cBeta K))) +
    3 * B * (cS K B * (2 * cPsi K B + cGap K B + (cBeta K + 1 + cS K B) * (cS K B + cBeta K))))

/-- The constant of the second marginal relation. -/
noncomputable def margConst₂ (K : ℝ) (B : ℕ) : ℝ :=
  K ^ (2 * B) * ((2 + 9 * B) * (cPsi K B + (2 + 9 * B) + cS K B ^ 2) +
    (1 + 2 * cS K B) * (2 * B + (2 + 6 * B) * cS K B) +
    3 * B * (2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 + cS K B * (1 + 2 * cS K B)) +
    cS K B ^ 2 * cPsi K B)

variable (hh : 1 ≤ meanDeg d) (hK : 1 ≤ K) (hd : ∀ v, (d v : ℝ) ≤ K * meanDeg d)

include hh hK hd

omit hK hd in
/-- The sum of the leading weights `r_j / D` in the first marginal relation. -/
lemma sum_weight_eq (hS : Compatible ⊥ S) (i : V) :
    ∑ j ∈ newNeighbours S i, (resid d S j + meanDeg d) / degSum d =
      1 - freeGap d S i / Fintype.card V := by
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  have hh0 : 0 < meanDeg d := by linarith
  have h1 : ∑ v, (resid d S v + meanDeg d) = degSum d - 2 * S.free.card := by
    have h2 : ∀ v, resid d S v + meanDeg d = (d v : ℝ) - S.fdeg v := fun v => by
      simp only [resid]; ring
    have h3 : ∑ v, (S.fdeg v : ℝ) = 2 * S.free.card := by exact_mod_cast sum_fdeg hS.proper
    simp only [h2]
    rw [sum_sub_distrib, h3, degSum]
  have h2 : ∑ j ∈ nb S.pairs i, (resid d S j + meanDeg d) =
      nbSum d S i + S.gdeg i * meanDeg d := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← gdeg_eq, nbSum]
  rw [← sum_div, sum_newNeighbours hS, h1, h2, freeGap, hD]
  field_simp
  ring

/-- `|∑_{j} (r_j / D) (s_j - β)| = O(h / N)`: the mean of `d_j - h` with the weights `d_j / D` is `β`. -/
lemma abs_weighted_dev_le (hS : Compatible ⊥ S) (hB : S.size ≤ B) (i : V) :
    |∑ j ∈ newNeighbours S i, (resid d S j + meanDeg d) / degSum d * (resid d S j - betaOf d)| ≤
      (2 * B * (K + cS K B + cBeta K) + (1 + 3 * B) * (cS K B * (cS K B + cBeta K))) *
        (meanDeg d / Fintype.card V) := by
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  set h := meanDeg d with hhdef
  have hh0 : 0 < h := by linarith
  have hD0 : 0 < degSum d := by rw [hD]; positivity
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hcB := cBeta_nonneg hK
  obtain ⟨hβ0, hβ⟩ := beta_bounds hh hK hd
  have hs := abs_resid_le hh hK hd hB
  have hr := abs_r_le hh hK hd hB
  -- one term
  have hterm : ∀ v, |(resid d S v + h) / degSum d * (resid d S v - betaOf d)| ≤
      cS K B * (cS K B + cBeta K) * (h / Fintype.card V) := by
    intro v
    rw [abs_mul, abs_div, abs_of_pos hD0, hD]
    have h1 : |resid d S v - betaOf d| ≤ (cS K B + cBeta K) * h := by
      have h2 := hs v
      rw [abs_le] at h2 ⊢
      constructor <;> nlinarith [h2.1, h2.2]
    calc _ ≤ cS K B * h / (Fintype.card V * h) * ((cS K B + cBeta K) * h) := by
          have := hr v
          gcongr
      _ = _ := by field_simp
  -- the sum over all points
  have hall : |∑ v, (resid d S v + h) / degSum d * (resid d S v - betaOf d)| ≤
      2 * B * (K + cS K B + cBeta K) * (h / Fintype.card V) := by
    have h1 : ∑ v, (resid d S v + h) * (resid d S v - betaOf d) =
        -∑ v, (S.fdeg v : ℝ) * (d v + resid d S v - betaOf d) := by
      have h2 : ∑ v, (d v : ℝ) * ((d v : ℝ) - h - betaOf d) = 0 := by
        have h3 : ∀ v, (d v : ℝ) * ((d v : ℝ) - h - betaOf d) =
            ((d v : ℝ) - h) ^ 2 + h * ((d v : ℝ) - h) - betaOf d * d v := fun v => by ring
        simp only [h3]
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_dev hh, ← degVar, ← degSum,
          degVar_eq hh]
        ring
      have h4 : ∀ v, (resid d S v + h) * (resid d S v - betaOf d) =
          (d v : ℝ) * ((d v : ℝ) - h - betaOf d) -
            (S.fdeg v : ℝ) * (d v + resid d S v - betaOf d) := fun v => by
        simp only [resid, ← hhdef]; ring
      simp only [h4]
      rw [sum_sub_distrib, h2, zero_sub]
    have h2 : |∑ v, (S.fdeg v : ℝ) * (d v + resid d S v - betaOf d)| ≤
        2 * B * ((K + cS K B + cBeta K) * h) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ v ∈ (univ : Finset V), |(S.fdeg v : ℝ) * (d v + resid d S v - betaOf d)| ≤
          S.fdeg v * ((K + cS K B + cBeta K) * h) := by
        intro v _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h4 := hs v
        have h5 := hd v
        have h6 : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
        have h7 : 0 ≤ K * h := by positivity
        rw [abs_le] at h4 ⊢
        constructor <;> nlinarith [h4.1, h4.2]
      refine (sum_le_sum h3).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_fdeg_le hB hS) (by positivity)
    have h3 : ∑ v, (resid d S v + h) / degSum d * (resid d S v - betaOf d) =
        (∑ v, (resid d S v + h) * (resid d S v - betaOf d)) / degSum d := by
      rw [sum_div]; exact sum_congr rfl fun v _ => by ring
    rw [h3, h1, neg_div, abs_neg, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, hD]
    calc _ ≤ 2 * (B : ℝ) * ((K + cS K B + cBeta K) * h) * h :=
          h2.trans (le_mul_of_one_le_right (by positivity) hh)
      _ = _ := by field_simp
  rw [sum_newNeighbours hS, sub_sub]
  refine (abs_sub _ _).trans ?_
  have hex : |(resid d S i + h) / degSum d * (resid d S i - betaOf d) +
      ∑ j ∈ nb S.pairs i, (resid d S j + h) / degSum d * (resid d S j - betaOf d)| ≤
      (1 + 3 * B) * (cS K B * (cS K B + cBeta K) * (h / Fintype.card V)) := by
    refine (abs_add_le _ _).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add (hterm i) ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      fun v _ => hterm v).trans ?_))
    rw [nsmul_eq_mul, ← gdeg_eq]
    exact mul_le_mul_of_nonneg_right (gdeg_le hB hS i) (by positivity)
  calc _ ≤ _ := add_le_add hall hex
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The first marginal relation for `M̂`** (4.6). For every `i`,
`∑_j M̂(𝒮 + ij) = r_i M̂(𝒮) + O(h w(𝒮) h² / N²)`. -/
theorem hat_marginal_free (hB : S.size + 1 ≤ B) (i : V) :
    |∑ j ∈ newNeighbours S i, hatMainTerm d (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * hatMainTerm d S| ≤
      margConst₁ K B * (meanDeg d * (weight (meanDeg d) S * (meanDeg d / Fintype.card V) ^ 2)) := by
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  have hh0' : 0 < meanDeg d := by linarith
  have hw := weight_nonneg hh0'.le S
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hcB := cBeta_nonneg hK
  have hcP := cPsi_nonneg (B := B) hK
  have hcG : 0 ≤ cGap K B := by unfold cGap; positivity
  have hK0 : 0 ≤ K := by linarith
  by_cases hS : Compatible ⊥ S
  swap
  · have h1 : ∀ j, hatMainTerm d (S ∪ pair s(i, j)) = 0 := fun j => by
      rw [hatMainTerm, mainTerm_of_not_compatible fun h => hS h.left, zero_mul]
    rw [sum_eq_zero fun j _ => h1 j, hatMainTerm, mainTerm_of_not_compatible hS, zero_mul, mul_zero,
      sub_zero, abs_zero]
    unfold margConst₁
    positivity
  have hB' : S.size ≤ B := by omega
  obtain ⟨hM0, hM⟩ := mainTerm_le (F := ⊥) hh0' hd hK S
  set h := meanDeg d with hhdef
  have hh0 : 0 < h := hh0'
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hD0 : 0 < degSum d := by rw [hD]; positivity
  set M := mainTerm ⊥ d S
  set Ψ := psi d S with hΨ
  set q := freeGap d S i with hq
  set β := betaOf d with hβdef
  set τ : ℝ := (β + 1 - resid d S i) / h with hτ
  set a : V → ℝ := fun j => (resid d S j + h) / degSum d with ha
  set Ψ' : V → ℝ := fun j => psi d (S ∪ pair s(i, j)) with hΨ'
  obtain ⟨hβ0, hβ⟩ := beta_bounds hh hK hd
  have hs := abs_resid_le hh hK hd hB'
  have hr := abs_r_le hh hK hd hB'
  -- each term
  have hterm : ∀ j ∈ newNeighbours S i, hatMainTerm d (S ∪ pair s(i, j)) =
      M * (resid d S i + h) * (a j * (1 + Ψ' j / N)) := by
    intro j hj
    obtain ⟨hji, hp⟩ := (mem_filter.1 hj).2
    rw [hatMainTerm, mainTerm_union_free (compatible_union_pair hS hji.symm hp)
      fun h => hp (mem_pairs.2 (Or.inl h))]
    simp only [resid, ha, ← hhdef]
    ring
  -- the leading weights
  have hsum : ∑ j ∈ newNeighbours S i, a j = 1 - q / N := sum_weight_eq hh hS i
  have hdev := abs_weighted_dev_le hh hK hd hS hB' i
  -- points of `S` have a bounded number and bounded increments
  set x : V → ℝ := fun j => Ψ' j - (Ψ + q + τ * (resid d S j - β)) with hx
  have hτb : |τ| ≤ cBeta K + 1 + cS K B := by
    rw [hτ, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have h1 := hs i
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]
  have hΨb := abs_psi_le hh hK hd hB' hS
  have hqb := abs_freeGap_le hh hK hd hB' hS i
  have hx0 : ∀ j ∈ newNeighbours S i, j ∉ S.points → x j = 0 := by
    intro j hj hjp
    have h1 := psi_union_pair hS hh0.ne' ((mem_filter.1 hj).2.1).symm hjp
    simp only [hx, hΨ']
    rw [h1]; ring
  have hxb : ∀ j ∈ newNeighbours S i, |a j * x j| ≤ cS K B * (2 * cPsi K B + cGap K B +
      (cBeta K + 1 + cS K B) * (cS K B + cBeta K)) * (h / N) := by
    intro j hj
    obtain ⟨hji, hp⟩ := (mem_filter.1 hj).2
    have h1 := abs_psi_le hh hK hd (B := B) ((size_union_le S (pair s(i, j))).trans (by simpa using hB))
      (compatible_union_pair hS hji.symm hp)
    have h2 : |τ * (resid d S j - β)| ≤ (cBeta K + 1 + cS K B) * ((cS K B + cBeta K) * h) := by
      rw [abs_mul]
      refine mul_le_mul hτb ?_ (abs_nonneg _) (by positivity)
      have h3 := hs j
      rw [abs_le] at h3 ⊢
      constructor <;> nlinarith [h3.1, h3.2]
    have h3 : cGap K B ≤ cGap K B * h := le_mul_of_one_le_right hcG hh
    have h4 : |x j| ≤ (2 * cPsi K B + cGap K B + (cBeta K + 1 + cS K B) * (cS K B + cBeta K)) * h := by
      simp only [hx]
      have h5 : |Ψ' j| ≤ cPsi K B * h := h1
      rw [abs_le] at h2 h5 hΨb hqb ⊢
      constructor <;> nlinarith [h2.1, h2.2, h5.1, h5.2, hΨb.1, hΨb.2, hqb.1, hqb.2]
    have h5 : |a j| ≤ cS K B / N := by
      simp only [ha]
      rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0, hD]
      calc _ ≤ _ := hr j
        _ = _ := by rw [← hhdef]; field_simp
    rw [abs_mul]
    calc _ ≤ cS K B / N * ((2 * cPsi K B + cGap K B +
          (cBeta K + 1 + cS K B) * (cS K B + cBeta K)) * h) :=
          mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hE : |∑ j ∈ newNeighbours S i, a j * x j| ≤ 3 * B * (cS K B * (2 * cPsi K B + cGap K B +
      (cBeta K + 1 + cS K B) * (cS K B + cBeta K)) * (h / N)) := by
    have h1 : ∑ j ∈ newNeighbours S i, a j * x j =
        ∑ j ∈ (newNeighbours S i).filter (fun j => j ∈ S.points), a j * x j := by
      rw [sum_filter]
      refine sum_congr rfl fun j hj => ?_
      by_cases hjp : j ∈ S.points
      · simp [hjp]
      · simp [hjp, hx0 j hj hjp]
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      fun j hj => hxb j (mem_filter.1 hj).1).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (points_le hB' hS)) (by positivity)
    exact_mod_cast card_le_card fun j hj => (mem_filter.1 hj).2
  -- the identity
  have hid : ∑ j ∈ newNeighbours S i, hatMainTerm d (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * hatMainTerm d S = M * (resid d S i + h) * (N⁻¹ *
        (-((Ψ + q) * q / N) + τ * ∑ j ∈ newNeighbours S i, a j * (resid d S j - β) +
          ∑ j ∈ newNeighbours S i, a j * x j)) := by
    have h1 : ∑ j ∈ newNeighbours S i, a j * (1 + Ψ' j / N) =
        (1 + (Ψ + q) / N) * ∑ j ∈ newNeighbours S i, a j +
          N⁻¹ * (τ * ∑ j ∈ newNeighbours S i, a j * (resid d S j - β) +
            ∑ j ∈ newNeighbours S i, a j * x j) := by
      rw [mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [hx]
      field_simp
      ring
    have h2 : (d i : ℝ) - S.fdeg i = resid d S i + h := by simp only [resid, ← hhdef]; ring
    have hhat : hatMainTerm d S = M * (1 + Ψ / N) := rfl
    rw [sum_congr rfl hterm, ← mul_sum, h1, hsum, h2, hhat]
    generalize ∑ j ∈ newNeighbours S i, a j * (resid d S j - β) = E₁
    generalize ∑ j ∈ newNeighbours S i, a j * x j = E₂
    field_simp
    ring
  rw [hid, abs_mul, abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg (inv_nonneg.2 hN.le)]
  set κ : ℝ := (cPsi K B + cGap K B) * cGap K B +
    (cBeta K + 1 + cS K B) * (2 * B * (K + cS K B + cBeta K) +
      (1 + 3 * B) * (cS K B * (cS K B + cBeta K))) +
    3 * B * (cS K B * (2 * cPsi K B + cGap K B + (cBeta K + 1 + cS K B) * (cS K B + cBeta K)))
    with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hbr : |-((Ψ + q) * q / N) + τ * ∑ j ∈ newNeighbours S i, a j * (resid d S j - β) +
      ∑ j ∈ newNeighbours S i, a j * x j| ≤ κ * (h / N) := by
    have h1 : |(Ψ + q) * q / N| ≤ (cPsi K B + cGap K B) * cGap K B * (h / N) := by
      rw [abs_div, abs_of_pos hN, abs_mul]
      have h2 : |Ψ + q| ≤ (cPsi K B + cGap K B) * h := by
        have h3 : cGap K B ≤ cGap K B * h := le_mul_of_one_le_right hcG hh
        refine (abs_add_le _ _).trans ?_
        rw [add_mul]
        exact add_le_add hΨb (hqb.trans h3)
      calc _ ≤ (cPsi K B + cGap K B) * h * cGap K B / N := by gcongr
        _ = _ := by ring
    have h2 : |τ * ∑ j ∈ newNeighbours S i, a j * (resid d S j - β)| ≤ (cBeta K + 1 + cS K B) *
        ((2 * B * (K + cS K B + cBeta K) + (1 + 3 * B) * (cS K B * (cS K B + cBeta K))) *
          (h / N)) := by
      rw [abs_mul]
      exact mul_le_mul hτb hdev (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    calc _ ≤ _ := add_le_add (add_le_add h1 h2) hE
      _ = _ := by rw [hκ]; ring
  calc _ ≤ K ^ (2 * S.size) * weight h S * (cS K B * h) * (N⁻¹ * (κ * (h / N))) := by
        have := hr i
        gcongr
    _ ≤ K ^ (2 * B) * weight h S * (cS K B * h) * (N⁻¹ * (κ * (h / N))) := by
        have h1 : 2 * S.size ≤ 2 * B := by omega
        gcongr
    _ = K ^ (2 * B) * cS K B * κ * (h * (weight h S * (1 * h / N ^ 2))) := by field_simp
    _ ≤ K ^ (2 * B) * cS K B * κ * (h * (weight h S * (h * h / N ^ 2))) := by gcongr
    _ = _ := by rw [margConst₁, hκ]; ring

set_option maxHeartbeats 1000000 in
/-- **The second marginal relation for `M̂`** (4.7). For every pair `ij` that is not used by `𝒮`,
`∑_l M̂(𝒮 + ijl) = M̂(𝒮) - M̂(𝒮 + ij) + O(w(𝒮) h² / N²)`. -/
theorem hat_marginal_block (hB : S.size + 1 ≤ B) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs) :
    |∑ l ∈ newThirds S i j, hatMainTerm d (S ∪ block {i, j, l}) -
      (hatMainTerm d S - hatMainTerm d (S ∪ pair s(i, j)))| ≤
      margConst₂ K B * (weight (meanDeg d) S * (meanDeg d / Fintype.card V) ^ 2) := by
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  have hh0' : 0 < meanDeg d := by linarith
  have hw := weight_nonneg hh0'.le S
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hcP := cPsi_nonneg (B := B) hK
  have hK0 : 0 ≤ K := by linarith
  by_cases hS : Compatible ⊥ S
  swap
  · have h1 : ∀ T, hatMainTerm d (S ∪ T) = 0 := fun T => by
      rw [hatMainTerm, mainTerm_of_not_compatible fun h => hS h.left, zero_mul]
    rw [sum_eq_zero fun l _ => h1 _, h1, hatMainTerm, mainTerm_of_not_compatible hS, zero_mul, sub_zero,
      sub_zero, abs_zero]
    unfold margConst₂
    positivity
  have hB' : S.size ≤ B := by omega
  obtain ⟨hM0, hM⟩ := mainTerm_le (F := ⊥) hh0' hd hK S
  set h := meanDeg d with hhdef
  have hh0 : 0 < h := hh0'
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set M := mainTerm ⊥ d S
  set Ψ := psi d S with hΨ
  set Ψ₁ := psi d (S ∪ pair s(i, j)) with hΨ₁
  set p := blockGap S i j with hpdef
  set t : ℝ := (resid d S i + h) * (resid d S j + h) / h with ht
  set τ : ℝ := 1 + (resid d S i + resid d S j) / h with hτ
  set Ψ' : V → ℝ := fun l => psi d (S ∪ block {i, j, l}) with hΨ'
  have hs := abs_resid_le hh hK hd hB'
  have hr := abs_r_le hh hK hd hB'
  have hcij := compatible_union_pair hS hij hp
  have hΨb := abs_psi_le hh hK hd hB' hS
  have hΨ₁b : |Ψ₁| ≤ cPsi K B * h := abs_psi_le hh hK hd (B := B)
    ((size_union_le S (pair s(i, j))).trans (by simpa using hB)) hcij
  have hpb : |p| ≤ 2 + 9 * B := by
    have h1 := gdeg_le hB' hS i
    have h2 := gdeg_le hB' hS j
    have h3 : ((nb S.pairs i ∩ nb S.pairs j).card : ℝ) ≤ S.gdeg i := by
      rw [gdeg_eq]; exact_mod_cast card_le_card inter_subset_left
    have h4 : (0 : ℝ) ≤ (nb S.pairs i ∩ nb S.pairs j).card := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ S.gdeg i := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ S.gdeg j := Nat.cast_nonneg _
    rw [hpdef, blockGap, abs_le]
    constructor <;> linarith
  have htb : |t| ≤ cS K B ^ 2 * h := by
    rw [ht, abs_div, abs_of_pos hh0, div_le_iff₀ hh0, abs_mul]
    calc _ ≤ cS K B * h * (cS K B * h) := mul_le_mul (hr i) (hr j) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hτb : |τ| ≤ 1 + 2 * cS K B := by
    have h1 : |(resid d S i + resid d S j) / h| ≤ 2 * cS K B := by
      rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      exact (abs_add_le _ _).trans (by linarith [hs i, hs j])
    rw [hτ]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hmem : ∀ l ∈ newThirds S i j, l ≠ i ∧ l ≠ j ∧ s(i, l) ∉ S.pairs ∧ s(j, l) ∉ S.pairs :=
    fun l hl => (mem_filter.1 hl).2
  have hcl : ∀ l ∈ newThirds S i j, Compatible ⊥ (S ∪ block {i, j, l}) := fun l hl => by
    obtain ⟨h1, h2, h3, h4⟩ := hmem l hl
    exact compatible_union_block hS hij h1.symm h2.symm hp h3 h4
  have hterm : ∀ l ∈ newThirds S i j, hatMainTerm d (S ∪ block {i, j, l}) =
      M * (N⁻¹ * (1 + Ψ' l / N)) := by
    intro l hl
    rw [hatMainTerm, mainTerm_union_block (hcl l hl) fun h => hp (mem_pairs.2 (Or.inr
      (mem_blockPairs.2 ⟨hij, _, h, by simp, by simp⟩)))]
    simp only [hΨ']
    ring
  have hij' : hatMainTerm d (S ∪ pair s(i, j)) = M * (t / N * (1 + Ψ₁ / N)) := by
    rw [show hatMainTerm d (S ∪ pair s(i, j)) = mainTerm ⊥ d (S ∪ pair s(i, j)) * (1 + Ψ₁ / N)
      from rfl, mainTerm_union_free hcij fun h => hp (mem_pairs.2 (Or.inl h)), hD, ht]
    change M * _ * _ = _
    simp only [resid, ← hhdef]
    field_simp
    ring
  -- the sum of the residuals
  have hE1 : |∑ l ∈ newThirds S i j, resid d S l| ≤ (2 * B + (2 + 6 * B) * cS K B) * h := by
    have h1 := sum_add_sum_compl (newThirds S i j) (resid d S)
    have h2 : ∑ v, resid d S v = -(2 * S.free.card) := by
      have h3 : ∀ v, resid d S v = ((d v : ℝ) - meanDeg d) - S.fdeg v := fun v => by
        simp only [resid]; ring
      have h4 : ∑ v, (S.fdeg v : ℝ) = 2 * S.free.card := by exact_mod_cast sum_fdeg hS.proper
      simp only [h3]
      rw [sum_sub_distrib, sum_dev hh, h4, zero_sub]
    have h3 : |∑ l ∈ (newThirds S i j)ᶜ, resid d S l| ≤ (2 + 6 * B) * (cS K B * h) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun l _ => hs l).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4 : ((newThirds S i j)ᶜ).card ≤ 2 + (S.gdeg i + S.gdeg j) := by
        rw [newThirds_compl, gdeg_eq, gdeg_eq]
        exact (card_union_le _ _).trans (Nat.add_le_add card_le_two (card_union_le _ _))
      have h5 : (((newThirds S i j)ᶜ).card : ℝ) ≤ 2 + (S.gdeg i + S.gdeg j) := by exact_mod_cast h4
      linarith [gdeg_le hB' hS i, gdeg_le hB' hS j]
    have h4 : (S.free.card : ℝ) ≤ B := by
      rw [size] at hB'; exact_mod_cast (by omega : S.free.card ≤ B)
    have h5 : (0 : ℝ) ≤ S.free.card := Nat.cast_nonneg _
    have h6 : (B : ℝ) ≤ B * h := le_mul_of_one_le_right hb hh
    have h7 : ∑ l ∈ newThirds S i j, resid d S l =
        -(2 * S.free.card) - ∑ l ∈ (newThirds S i j)ᶜ, resid d S l := by linarith
    rw [h7]
    rw [abs_le] at h3 ⊢
    constructor <;> nlinarith [h3.1, h3.2]
  -- the points of `S`
  set x : V → ℝ := fun l => Ψ' l - (Ψ + p - t - resid d S l * τ) with hx
  have hx0 : ∀ l ∈ newThirds S i j, l ∉ S.points → x l = 0 := by
    intro l hl hlp
    obtain ⟨h1, h2, -, -⟩ := hmem l hl
    simp only [hx, hΨ']
    rw [psi_union_block hh0.ne' hij hp h1 h2 hlp, sub_self]
  have hxb : ∀ l ∈ newThirds S i j, |x l| ≤ (2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 +
      cS K B * (1 + 2 * cS K B)) * h := by
    intro l hl
    have h1 : |Ψ' l| ≤ cPsi K B * h := abs_psi_le hh hK hd (B := B)
      ((size_union_le S (block {i, j, l})).trans (by simpa using hB)) (hcl l hl)
    have h2 : |resid d S l * τ| ≤ cS K B * h * (1 + 2 * cS K B) := by
      rw [abs_mul]
      exact mul_le_mul (hs l) hτb (abs_nonneg _) (by positivity)
    have h3 : (2 + 9 * (B : ℝ)) ≤ (2 + 9 * B) * h := le_mul_of_one_le_right (by positivity) hh
    simp only [hx]
    rw [abs_le] at h1 h2 hΨb hpb htb ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hΨb.1, hΨb.2, hpb.1, hpb.2, htb.1, htb.2]
  have hE2 : |∑ l ∈ newThirds S i j, x l| ≤ 3 * B * ((2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 +
      cS K B * (1 + 2 * cS K B)) * h) := by
    have h1 : ∑ l ∈ newThirds S i j, x l =
        ∑ l ∈ (newThirds S i j).filter (fun l => l ∈ S.points), x l := by
      rw [sum_filter]
      refine sum_congr rfl fun l hl => ?_
      by_cases hlp : l ∈ S.points
      · simp [hlp]
      · simp [hlp, hx0 l hl hlp]
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _
      fun l hl => hxb l (mem_filter.1 hl).1).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (points_le hB' hS)) (by positivity)
    exact_mod_cast card_le_card fun j hj => (mem_filter.1 hj).2
  -- the identity
  have hid : ∑ l ∈ newThirds S i j, hatMainTerm d (S ∪ block {i, j, l}) -
      (hatMainTerm d S - hatMainTerm d (S ∪ pair s(i, j))) = M * ((N ^ 2)⁻¹ *
        (-(p * (Ψ + p - t)) - τ * ∑ l ∈ newThirds S i j, resid d S l +
          ∑ l ∈ newThirds S i j, x l + t * Ψ₁)) := by
    have h1 : ∑ l ∈ newThirds S i j, N⁻¹ * (1 + Ψ' l / N) =
        (N⁻¹ * (1 + (Ψ + p - t) / N)) * (N - p) + (N ^ 2)⁻¹ *
          (-(τ * ∑ l ∈ newThirds S i j, resid d S l) + ∑ l ∈ newThirds S i j, x l) := by
      have h2 : ∀ l ∈ newThirds S i j, N⁻¹ * (1 + Ψ' l / N) = N⁻¹ * (1 + (Ψ + p - t) / N) +
          (-((N ^ 2)⁻¹ * τ) * resid d S l + (N ^ 2)⁻¹ * x l) := by
        intro l _
        simp only [hx]
        field_simp
        ring
      rw [sum_congr rfl h2, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← mul_sum, card_newThirds hS hij hp]
      ring
    have hhat : hatMainTerm d S = M * (1 + Ψ / N) := rfl
    rw [sum_congr rfl hterm, ← mul_sum, h1, hij', hhat]
    generalize ∑ l ∈ newThirds S i j, resid d S l = E₁
    generalize ∑ l ∈ newThirds S i j, x l = E₂
    field_simp
    ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hM0, abs_of_nonneg (by positivity : 0 ≤ (N ^ 2)⁻¹)]
  set κ : ℝ := (2 + 9 * B) * (cPsi K B + (2 + 9 * B) + cS K B ^ 2) +
    (1 + 2 * cS K B) * (2 * B + (2 + 6 * B) * cS K B) +
    3 * B * (2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 + cS K B * (1 + 2 * cS K B)) +
    cS K B ^ 2 * cPsi K B with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hbr : |-(p * (Ψ + p - t)) - τ * ∑ l ∈ newThirds S i j, resid d S l +
      ∑ l ∈ newThirds S i j, x l + t * Ψ₁| ≤ κ * h ^ 2 := by
    have hh2 : h ≤ h ^ 2 := by nlinarith
    have h1 : |p * (Ψ + p - t)| ≤ (2 + 9 * B) * (cPsi K B + (2 + 9 * B) + cS K B ^ 2) * h ^ 2 := by
      have h2 : |Ψ + p - t| ≤ (cPsi K B + (2 + 9 * B) + cS K B ^ 2) * h := by
        have h3 : (2 + 9 * (B : ℝ)) ≤ (2 + 9 * B) * h := le_mul_of_one_le_right (by positivity) hh
        rw [abs_le] at hΨb hpb htb ⊢
        constructor <;> nlinarith [hΨb.1, hΨb.2, hpb.1, hpb.2, htb.1, htb.2]
      rw [abs_mul]
      calc _ ≤ (2 + 9 * (B : ℝ)) * ((cPsi K B + (2 + 9 * B) + cS K B ^ 2) * h) :=
            mul_le_mul hpb h2 (abs_nonneg _) (by positivity)
        _ ≤ (2 + 9 * (B : ℝ)) * ((cPsi K B + (2 + 9 * B) + cS K B ^ 2) * h ^ 2) := by gcongr
        _ = _ := by ring
    have h2 : |τ * ∑ l ∈ newThirds S i j, resid d S l| ≤
        (1 + 2 * cS K B) * (2 * B + (2 + 6 * B) * cS K B) * h ^ 2 := by
      rw [abs_mul]
      calc _ ≤ (1 + 2 * cS K B) * ((2 * B + (2 + 6 * B) * cS K B) * h) :=
            mul_le_mul hτb hE1 (abs_nonneg _) (by positivity)
        _ ≤ (1 + 2 * cS K B) * ((2 * B + (2 + 6 * B) * cS K B) * h ^ 2) := by gcongr
        _ = _ := by ring
    have h3 : |∑ l ∈ newThirds S i j, x l| ≤ 3 * B * (2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 +
        cS K B * (1 + 2 * cS K B)) * h ^ 2 := by
      refine hE2.trans ?_
      calc _ = 3 * B * (2 * cPsi K B + (2 + 9 * B) + cS K B ^ 2 + cS K B * (1 + 2 * cS K B)) * h := by
            ring
        _ ≤ _ := by gcongr
    have h4 : |t * Ψ₁| ≤ cS K B ^ 2 * cPsi K B * h ^ 2 := by
      rw [abs_mul]
      calc _ ≤ cS K B ^ 2 * h * (cPsi K B * h) := mul_le_mul htb hΨ₁b (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hκ]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  calc _ ≤ K ^ (2 * S.size) * weight h S * ((N ^ 2)⁻¹ * (κ * h ^ 2)) := by gcongr
    _ ≤ K ^ (2 * B) * weight h S * ((N ^ 2)⁻¹ * (κ * h ^ 2)) := by
        have h1 : 2 * S.size ≤ 2 * B := by omega
        gcongr
    _ = _ := by rw [margConst₂, hκ]; ring

end Marginals

/-! ### The product structure of `M̂` at clean steps -/

section Clean

section Closure

variable {ι : Type*} [DecidableEq ι] {k l n : ℕ}

lemma poly_sum {κ : Type*} {s : Finset κ} {f : κ → Finset ι → ℝ} (h : ∀ i ∈ s, f i ∈ Poly ι k) :
    (fun R => ∑ i ∈ s, f i R) ∈ Poly ι k := by
  have h1 : (fun R => ∑ i ∈ s, f i R) = ∑ i ∈ s, f i := by funext R; rw [Finset.sum_apply]
  rw [h1]; exact Submodule.sum_mem _ h

lemma poly_add {p q : Finset ι → ℝ} (hp : p ∈ Poly ι k) (hq : q ∈ Poly ι k) :
    (fun R => p R + q R) ∈ Poly ι k := Submodule.add_mem _ hp hq

lemma poly_sub {p q : Finset ι → ℝ} (hp : p ∈ Poly ι k) (hq : q ∈ Poly ι k) :
    (fun R => p R - q R) ∈ Poly ι k := Submodule.sub_mem _ hp hq

lemma poly_mul {p q : Finset ι → ℝ} (hp : p ∈ Poly ι k) (hq : q ∈ Poly ι l) (h : k + l ≤ n) :
    (fun R => p R * q R) ∈ Poly ι n := Poly.mono h (mul_mem hp hq)

lemma poly_const_mul {p : Finset ι → ℝ} (r : ℝ) (hp : p ∈ Poly ι k) :
    (fun R => r * p R) ∈ Poly ι k := Submodule.smul_mem _ r hp

lemma poly_div {p : Finset ι → ℝ} (r : ℝ) (hp : p ∈ Poly ι k) :
    (fun R => p R / r) ∈ Poly ι k := by
  have h1 : (fun R => p R / r) = fun R => r⁻¹ * p R := by funext R; rw [div_eq_inv_mul]
  rw [h1]; exact poly_const_mul _ hp

/-- A sum over the elements of `R ⊆ E` is a sum over `E` with indicators. -/
lemma sum_indicator {E R : Finset ι} (hR : R ⊆ E) (f : ι → ℝ) :
    ∑ e ∈ R, f e = ∑ e ∈ E, mono {e} R * f e := by
  have h1 : ∀ e, mono {e} R * f e = if e ∈ R then f e else 0 := fun e => by
    simp [mono]
  simp only [h1]
  rw [← sum_filter]
  exact sum_congr (by ext e; simp only [mem_filter]; exact ⟨fun h => ⟨hR h, h⟩, fun h => h.2⟩)
    fun _ _ => rfl

end Closure

variable {d : V → ℕ}

lemma addFree_pairs {T : Prescription V} (R : Finset (Sym2 V)) :
    (T.addFree R).pairs = T.pairs ∪ R := by
  ext e
  have h : (T.addFree R).blockPairs = T.blockPairs := rfl
  simp only [mem_pairs, mem_union, h]
  simp only [Prescription.addFree, mem_union]
  tauto

/-- **`Ψ` is a polynomial of degree three** in the indicators of detached free pairs. -/
theorem exists_poly_psi {F : SimpleGraph V} {T : Prescription V} {E : Finset (Sym2 V)}
    (hE : Detached F T E) : ∃ q ∈ Poly (Sym2 V) 3, ∀ R ⊆ E, q R = psi d (T.addFree R) := by
  -- indicators
  have hx : ∀ e : Sym2 V, (mono {e} : Finset (Sym2 V) → ℝ) ∈ Poly (Sym2 V) 1 := fun e =>
    mono_mem (by simp)
  have c0 : ∀ (r : ℝ) (k : ℕ), (fun _ => r) ∈ Poly (Sym2 V) k := fun r k => const_mem r k
  have hdf : Disjoint T.free E := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e with | _ u v =>
    exact hE.isolated _ he' u (Sym2.mem_mk_left _ _) _ he (Sym2.mem_mk_left _ _)
  have hdp : Disjoint T.pairs E := by
    rw [Finset.disjoint_left]
    intro e he he'
    rcases mem_pairs.1 he with h | h
    · exact Finset.disjoint_left.1 hdf h he'
    · exact hE.notMem e he' h
  -- the statistics as polynomials
  let nf : Finset (Sym2 V) → ℝ := fun R => T.free.card + ∑ e ∈ E, mono {e} R * 1
  let sv : V → Finset (Sym2 V) → ℝ := fun v R =>
    resid d T v - ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
  let gv : V → Finset (Sym2 V) → ℝ := fun v R =>
    T.gdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
  let tr : Finset (Sym2 V) → ℝ := fun R =>
    ∑ W ∈ (univ : Finset V).powersetCard 3, mono (pairsOf W \ T.pairs) R
  let ed : Sym2 V → Finset (Sym2 V) → ℝ := fun e R =>
    Sym2.lift ⟨fun u v => sv u R * sv v R, fun u v => mul_comm _ _⟩ e
  let es : Finset (Sym2 V) → ℝ := fun R => ∑ e ∈ T.pairs, ed e R + ∑ e ∈ E, mono {e} R * ed e R
  have p1 : ∀ f : Sym2 V → ℝ, (fun R => ∑ e ∈ E, mono {e} R * f e) ∈ Poly (Sym2 V) 1 := fun f =>
    poly_sum fun e _ => poly_mul (hx e) (c0 _ 0) le_rfl
  have pnf : nf ∈ Poly (Sym2 V) 1 := poly_add (c0 _ _) (p1 _)
  have psv : ∀ v, sv v ∈ Poly (Sym2 V) 1 := fun v => poly_sub (c0 _ _) (p1 _)
  have pgv : ∀ v, gv v ∈ Poly (Sym2 V) 1 := fun v => poly_add (c0 _ _) (p1 _)
  have ptr : tr ∈ Poly (Sym2 V) 3 := poly_sum fun W hW => mono_mem
    ((card_le_card sdiff_subset).trans (card_pairsOf (mem_powersetCard.1 hW).2).le)
  have ped : ∀ e, ed e ∈ Poly (Sym2 V) 2 := fun e => by
    induction e with | _ u v =>
    exact poly_mul (psv u) (psv v) le_rfl
  have pes : es ∈ Poly (Sym2 V) 3 := poly_add (Poly.mono (by norm_num) (poly_sum fun e _ => ped e))
    (poly_sum fun e _ => poly_mul (hx e) (ped e) le_rfl)
  refine ⟨fun R => gammaOf d * (∑ v, sv v R * sv v R - degVar d) + nf R / 2 +
    (nf R * nf R - nf R * betaOf d ^ 2) / meanDeg d + (3 / 2 - meanDeg d) * T.blocks.card +
    (∑ v, gv v R * (gv v R - 1) / 2) / 2 - tr R - (∑ v, gv v R * sv v R) / 2 - es R / meanDeg d,
    ?_, fun R hR => ?_⟩
  · have h2 : ∀ {q : Finset (Sym2 V) → ℝ}, q ∈ Poly (Sym2 V) 2 → q ∈ Poly (Sym2 V) 3 :=
      fun h => Poly.mono (by norm_num) h
    have h1 : ∀ {q : Finset (Sym2 V) → ℝ}, q ∈ Poly (Sym2 V) 1 → q ∈ Poly (Sym2 V) 3 :=
      fun h => Poly.mono (by norm_num) h
    refine poly_sub (poly_sub (poly_sub (poly_add (poly_add (poly_add (poly_add ?_ ?_) ?_) ?_) ?_) ptr)
      ?_) (poly_div _ pes)
    · exact poly_const_mul _ (poly_sub (h2 (poly_sum fun v _ => poly_mul (psv v) (psv v) le_rfl))
        (c0 _ _))
    · exact poly_div _ (h1 pnf)
    · exact poly_div _ (poly_sub (h2 (poly_mul pnf pnf le_rfl))
        (poly_mul pnf (c0 (betaOf d ^ 2) 0) (by norm_num)))
    · exact c0 _ _
    · exact poly_div _ (h2 (poly_sum fun v _ => poly_div _ (poly_mul (pgv v)
        (poly_sub (pgv v) (c0 1 1)) le_rfl)))
    · exact poly_div _ (h2 (poly_sum fun v _ => poly_mul (pgv v) (psv v) le_rfl))
  · -- the statistics of `T + R`
    have hdR : Disjoint T.free R := hdf.mono_right hR
    have hdpR : Disjoint T.pairs R := hdp.mono_right hR
    have hind : ∀ v, ((R.filter fun e => v ∈ e).card : ℝ) =
        ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0) := fun v => by
      rw [← sum_indicator hR, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    have e1 : ((T.addFree R).free.card : ℝ) = nf R := by
      show ((T.free ∪ R).card : ℝ) = T.free.card + ∑ e ∈ E, mono {e} R * 1
      rw [card_union_of_disjoint hdR, ← sum_indicator hR]
      push_cast; simp
    have e2 : ∀ v, resid d (T.addFree R) v = sv v R := fun v => by
      have h1 : (T.addFree R).fdeg v = T.fdeg v + (R.filter fun e => v ∈ e).card := by
        show ((T.free ∪ R).filter fun e => v ∈ e).card = _
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdR)]; rfl
      show _ = resid d T v - ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
      rw [← hind, resid, resid, h1]
      push_cast; ring
    have e3 : ∀ v, ((T.addFree R).gdeg v : ℝ) = gv v R := fun v => by
      show ((T.addFree R).gdeg v : ℝ) = T.gdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
      rw [← hind, gdeg, addFree_pairs, filter_union,
        card_union_of_disjoint (disjoint_filter_filter hdpR), gdeg]
      push_cast; ring
    have e4 : (triangles (T.addFree R) : ℝ) = tr R := by
      show _ = ∑ W ∈ (univ : Finset V).powersetCard 3, mono (pairsOf W \ T.pairs) R
      rw [triangles, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun W _ => ?_
      have h1 : pairsOf W ⊆ (T.addFree R).pairs ↔ pairsOf W \ T.pairs ⊆ R := by
        rw [addFree_pairs]
        constructor
        · intro h e he
          obtain ⟨he1, he2⟩ := mem_sdiff.1 he
          exact (mem_union.1 (h he1)).resolve_left he2
        · intro h e he
          by_cases he2 : e ∈ T.pairs
          · exact mem_union_left _ he2
          · exact mem_union_right _ (h (mem_sdiff.2 ⟨he, he2⟩))
      by_cases h2 : pairsOf W ⊆ (T.addFree R).pairs
      · simp [mono, h2, h1.1 h2]
      · have h3 : ¬pairsOf W \ T.pairs ⊆ R := fun h => h2 (h1.2 h)
        simp only [mono, h2, h3, ite_false, Nat.cast_zero]
    have e5 : edgeSum (resid d (T.addFree R)) (T.addFree R).pairs = es R := by
      show _ = ∑ e ∈ T.pairs, ed e R + ∑ e ∈ E, mono {e} R * ed e R
      have h1 : resid d (T.addFree R) = fun v => sv v R := funext e2
      rw [← sum_indicator hR (fun e => ed e R), edgeSum, addFree_pairs, sum_union hdpR, h1]
    have e6 : (T.addFree R).blocks = T.blocks := rfl
    rw [psi, e1, e4, e5, e6]
    simp only [e2, e3, Nat.cast_choose_two, pow_two]

/-- The constant of `cleanFactor_hatMainTerm`. -/
noncomputable def cleanConst (C : ℝ) (B : ℕ) : ℝ :=
  C * (C + 2) + (C + 1) ^ (2 * B) * (1 + cPsi (C + 1) B)

/-- **`M̂` has the product structure at clean steps,** with the polynomial `1 + Ψ / N` of degree
three. -/
theorem cleanFactor_hatMainTerm {C θ : ℝ} (B : ℕ) (hh : 1 ≤ meanDeg d)
    (hhN : meanDeg d ≤ Fintype.card V) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C * θ * meanDeg d) :
    CleanFactor ⊥ (meanDeg d) (hatMainTerm d) B (cleanConst C B) θ where
  zero S hS := by rw [hatMainTerm, mainTerm_of_not_compatible hS, zero_mul]
  factor T E hT hE hB := by
    have hh0 : 0 < meanDeg d := by linarith
    have hN : (0 : ℝ) < Fintype.card V := card_pos_of hh
    have hw : 0 < weight (meanDeg d) T := by unfold weight; positivity
    have hC0 : 0 ≤ C := by linarith
    have hK : 1 ≤ C + 1 := by linarith
    have hcP := cPsi_nonneg (B := B) hK
    have hd' : ∀ v, (d v : ℝ) ≤ (C + 1) * meanDeg d := fun v => by
      have h1 := (abs_le.1 (hd v)).2
      have h2 : C * θ * meanDeg d ≤ C * 1 * meanDeg d := by gcongr
      linarith
    obtain ⟨q, hq, hqe⟩ := exists_poly_psi (d := d) hE
    refine ⟨fun e => (meanDeg d)⁻¹ * pairFactor d e, fun R => mainTerm ⊥ d T / weight (meanDeg d) T *
      (1 + q R / Fintype.card V), poly_const_mul _ (poly_add (const_mem _ _) (poly_div _ hq)),
      fun e _ => ?_, fun R hR => ?_, fun R hR => ?_⟩
    · refine (pair_factor_close hh0 hθ0 hθ1 hC0 hd hN e).trans ?_
      have : 0 ≤ (C + 1) ^ (2 * B) * (1 + cPsi (C + 1) B) * θ * (Fintype.card V : ℝ)⁻¹ := by
        positivity
      unfold cleanConst
      linarith
    · obtain ⟨h1, h2⟩ := mainTerm_le (F := ⊥) hh0 hd' hK T
      have h3 : mainTerm ⊥ d T / weight (meanDeg d) T ≤ (C + 1) ^ (2 * B) := by
        rw [div_le_iff₀ hw]
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
        exact pow_le_pow_right₀ hK (by omega)
      have h4 : |1 + q R / Fintype.card V| ≤ 1 + cPsi (C + 1) B := by
        rw [hqe R hR]
        have h5 := abs_psi_le hh hK hd' (B := B) (S := T.addFree R) (by
          have h6 : (T.addFree R).free.card ≤ T.free.card + R.card := card_union_le _ _
          have h7 := card_le_card hR
          have h8 : (T.addFree R).size = T.blocks.card + (T.addFree R).free.card := rfl
          rw [size] at hB
          omega) (hE.compatible hT hR)
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_div, abs_of_pos hN]
        refine add_le_add le_rfl ((div_le_iff₀ hN).2 (h5.trans ?_))
        gcongr
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (C + 1) ^ (2 * B) * (1 + cPsi (C + 1) B) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ C * (C + 2) := by positivity
          unfold cleanConst; linarith
    · rw [hatMainTerm, mainTerm_addFree hT hE R hR, prod_mul_distrib, prod_const,
        ← mul_assoc (meanDeg d ^ _), ← mul_pow, mul_inv_cancel₀ hh0.ne', one_pow, one_mul,
        ← hqe R hR]
      field_simp

end Clean

/-! ### The marginal relations for `M` with a forbidden graph (Section 7) -/

section Host

variable {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V} {K c ε : ℝ} {B : ℕ}

lemma compatible_bot (hS : Compatible F S) : Compatible ⊥ S :=
  ⟨hS.packing, hS.proper, hS.disjoint, fun _ _ _ h => h⟩

lemma compatible_pair_host (hS : Compatible F S) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs)
    (hF : ¬F.Adj i j) : Compatible F (S ∪ pair s(i, j)) := by
  have h := compatible_union_pair (compatible_bot hS) hij hp
  refine ⟨h.packing, h.proper, h.disjoint, fun u v huv => ?_⟩
  rw [pairs_union_pair] at huv
  rcases mem_insert.1 huv with h1 | h1
  · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hF
    · exact fun h => hF h.symm
  · exact hS.avoids u v h1

lemma compatible_block_host (hS : Compatible F S) {i j l : V} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (h1 : s(i, j) ∉ S.pairs) (h2 : s(i, l) ∉ S.pairs) (h3 : s(j, l) ∉ S.pairs)
    (hF1 : ¬F.Adj i j) (hF2 : ¬F.Adj i l) (hF3 : ¬F.Adj j l) :
    Compatible F (S ∪ block {i, j, l}) := by
  have h := compatible_union_block (compatible_bot hS) hij hil hjl h1 h2 h3
  refine ⟨h.packing, h.proper, h.disjoint, fun u v huv hadj => ?_⟩
  rw [pairs_union, mem_union] at huv
  rcases huv with h4 | h4
  · exact hS.avoids u v h4 hadj
  · have h5 : s(u, v) ∈ pairsOf {i, j, l} := by simpa [mem_pairs, blockPairs] using h4
    rw [pairsOf_triple hij hil hjl] at h5
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at h5
    rcases h5 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hF1 hadj, hF1 hadj.symm, hF2 hadj, hF2 hadj.symm, hF3 hadj, hF3 hadj.symm]

/-- The constant of the marginal relations for `M`. -/
noncomputable def hostMargConst (K c : ℝ) (B : ℕ) : ℝ :=
  K ^ (2 * B) * cS K B * (cGap K B + c * cS K B) + K ^ (2 * B) * (3 + 9 * B + 2 * c)

variable (hh : 1 ≤ meanDeg d) (hK : 1 ≤ K) (hd : ∀ v, (d v : ℝ) ≤ K * meanDeg d) (hc : 0 ≤ c)
  (hε : meanDeg d / Fintype.card V ≤ ε)
  (hF : ∀ v, (forbDeg F v : ℝ) ≤ c * ε * Fintype.card V)

include hh hK hd hc hε hF

/-- **The first marginal relation for `M`** (7.8), for any forbidden graph of maximum degree
`O(ε N)`. -/
theorem main_marginal_free (hB : S.size + 1 ≤ B) (i : V) :
    |∑ j ∈ newNeighbours S i, mainTerm F d (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * mainTerm F d S| ≤
      hostMargConst K c B * (meanDeg d * (weight (meanDeg d) S * ε)) := by
  classical
  have hN := card_pos_of hh
  have hD := degSum_eq hh
  have hh0 : 0 < meanDeg d := by linarith
  have hw := weight_nonneg hh0.le S
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hcG : 0 ≤ cGap K B := by unfold cGap; positivity
  have hK0 : 0 ≤ K := by linarith
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  by_cases hS : Compatible F S
  swap
  · have h1 : ∀ j, mainTerm F d (S ∪ pair s(i, j)) = 0 := fun j =>
      mainTerm_of_not_compatible fun h => hS h.left
    rw [sum_eq_zero fun j _ => h1 j, mainTerm_of_not_compatible hS, mul_zero, sub_zero, abs_zero]
    unfold hostMargConst
    positivity
  have hB' : S.size ≤ B := by omega
  have hS' := compatible_bot hS
  obtain ⟨hM0, hM⟩ := mainTerm_le (F := F) hh0 hd hK S
  have hr := abs_r_le hh hK hd hB'
  have hD0 : 0 < degSum d := by rw [hD]; positivity
  set a : V → ℝ := fun j => (resid d S j + meanDeg d) / degSum d with ha
  have hab : ∀ j, |a j| ≤ cS K B / Fintype.card V := by
    intro j
    simp only [ha]
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0, hD]
    calc _ ≤ _ := hr j
      _ = _ := by field_simp
  have hterm : ∀ j ∈ newNeighbours S i, mainTerm F d (S ∪ pair s(i, j)) =
      mainTerm F d S * (resid d S i + meanDeg d) * (a j - if F.Adj i j then a j else 0) := by
    intro j hj
    obtain ⟨hji, hp⟩ := (mem_filter.1 hj).2
    by_cases hij : F.Adj i j
    · rw [mainTerm_of_not_compatible fun h => h.avoids i j
        (mem_pairs.2 (Or.inl (mem_union_right _ (mem_singleton_self _)))) hij]
      simp [hij]
    · rw [mainTerm_union_free (compatible_pair_host hS hji.symm hp hij)
        fun h => hp (mem_pairs.2 (Or.inl h))]
      simp only [hij, ite_false, sub_zero, resid, ha]
      ring
  have hsum : ∑ j ∈ newNeighbours S i, a j = 1 - freeGap d S i / Fintype.card V :=
    sum_weight_eq hh hS' i
  have hbad : |∑ j ∈ newNeighbours S i, if F.Adj i j then a j else 0| ≤ c * cS K B * ε := by
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => hab j).trans ?_)
    rw [nsmul_eq_mul]
    have h1 : (((newNeighbours S i).filter fun j => F.Adj i j).card : ℝ) ≤
        c * ε * Fintype.card V := by
      refine le_trans ?_ (hF i)
      rw [forbDeg]
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    calc _ ≤ c * ε * Fintype.card V * (cS K B / Fintype.card V) := by gcongr
      _ = _ := by field_simp
  have hgap : |freeGap d S i / Fintype.card V| ≤ cGap K B * ε := by
    rw [abs_div, abs_of_pos hN]
    have h1 := abs_freeGap_le hh hK hd hB' hS' i
    calc _ ≤ cGap K B / Fintype.card V := by gcongr
      _ = cGap K B * (1 / Fintype.card V) := by ring
      _ ≤ cGap K B * (meanDeg d / Fintype.card V) := by gcongr
      _ ≤ _ := by gcongr
  have h2 : (d i : ℝ) - S.fdeg i = resid d S i + meanDeg d := by simp only [resid]; ring
  have hid : ∑ j ∈ newNeighbours S i, mainTerm F d (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * mainTerm F d S = mainTerm F d S * (resid d S i + meanDeg d) *
        (-(freeGap d S i / Fintype.card V) -
          ∑ j ∈ newNeighbours S i, if F.Adj i j then a j else 0) := by
    rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, hsum, h2]; ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hM0]
  have h3 : |-(freeGap d S i / Fintype.card V) -
      ∑ j ∈ newNeighbours S i, if F.Adj i j then a j else 0| ≤ (cGap K B + c * cS K B) * ε := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, add_mul]
    exact add_le_add hgap hbad
  calc _ ≤ K ^ (2 * S.size) * weight (meanDeg d) S * (cS K B * meanDeg d) *
        ((cGap K B + c * cS K B) * ε) := by
        have := hr i
        gcongr
    _ ≤ K ^ (2 * B) * weight (meanDeg d) S * (cS K B * meanDeg d) *
        ((cGap K B + c * cS K B) * ε) := by
        have h1 : 2 * S.size ≤ 2 * B := by omega
        gcongr
    _ = K ^ (2 * B) * cS K B * (cGap K B + c * cS K B) *
        (meanDeg d * (weight (meanDeg d) S * ε)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ K ^ (2 * B) * (3 + 9 * (B : ℝ) + 2 * c) := by positivity
        unfold hostMargConst; linarith

/-- **The second marginal relation for `M`** (7.9), for a pair `ij` that is neither used by `𝒮` nor in
`F`. -/
theorem main_marginal_block (hB : S.size + 1 ≤ B) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs)
    (hFij : ¬F.Adj i j) :
    |∑ l ∈ newThirds S i j, mainTerm F d (S ∪ block {i, j, l}) -
      (mainTerm F d S - mainTerm F d (S ∪ pair s(i, j)))| ≤
      hostMargConst K c B * (weight (meanDeg d) S * ε) := by
  classical
  have hN := card_pos_of hh
  have hh0 : 0 < meanDeg d := by linarith
  have hw := weight_nonneg hh0.le S
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hcS := cS_nonneg (B := B) hK
  have hcG : 0 ≤ cGap K B := by unfold cGap; positivity
  have hK0 : 0 ≤ K := by linarith
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  by_cases hS : Compatible F S
  swap
  · have h1 : ∀ T, mainTerm F d (S ∪ T) = 0 := fun T =>
      mainTerm_of_not_compatible fun h => hS h.left
    rw [sum_eq_zero fun l _ => h1 _, h1, mainTerm_of_not_compatible hS, sub_zero, sub_zero, abs_zero]
    unfold hostMargConst
    positivity
  have hB' : S.size ≤ B := by omega
  have hS' := compatible_bot hS
  obtain ⟨hM0, hM⟩ := mainTerm_le (F := F) hh0 hd hK S
  have hpow : K ^ (2 * S.size) ≤ K ^ (2 * B) := pow_le_pow_right₀ hK (by omega)
  have hMb : mainTerm F d S ≤ K ^ (2 * B) * weight (meanDeg d) S :=
    hM.trans (mul_le_mul_of_nonneg_right hpow hw)
  set bad := (newThirds S i j).filter fun l => F.Adj i l ∨ F.Adj j l with hbad
  have hterm : ∀ l ∈ newThirds S i j, mainTerm F d (S ∪ block {i, j, l}) =
      mainTerm F d S / Fintype.card V * (1 - if F.Adj i l ∨ F.Adj j l then 1 else 0) := by
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hl).2
    by_cases hl' : F.Adj i l ∨ F.Adj j l
    · have h5 : ¬Compatible F (S ∪ block {i, j, l}) := by
        intro h
        have h6 : ∀ u ∈ ({i, j, l} : Finset V), ∀ v ∈ ({i, j, l} : Finset V), ¬F.Adj u v :=
          fun u hu v hv hadj => h.avoids u v (mem_pairs.2 (Or.inr (mem_blockPairs.2
            ⟨hadj.ne, _, mem_union_right _ (mem_singleton_self _), hu, hv⟩))) hadj
        rcases hl' with h7 | h7
        · exact h6 i (by simp) l (by simp) h7
        · exact h6 j (by simp) l (by simp) h7
      rw [mainTerm_of_not_compatible h5]
      simp [hl']
    · have h5 := not_or.1 hl'
      rw [mainTerm_union_block (compatible_block_host hS hij h1.symm h2.symm hp h3 h4 hFij h5.1 h5.2)
        fun h => hp (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hij, _, h, by simp, by simp⟩)))]
      simp [hl']
  have hbadc : (bad.card : ℝ) ≤ 2 * c * ε * Fintype.card V := by
    have h1 : bad ⊆ (univ.filter fun l => F.Adj i l) ∪ univ.filter fun l => F.Adj j l := by
      intro l hl
      rcases (mem_filter.1 hl).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 : bad.card ≤ forbDeg F i + forbDeg F j := by
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      rw [forbDeg, forbDeg]
      convert h3
    have h3 : (bad.card : ℝ) ≤ forbDeg F i + forbDeg F j := by exact_mod_cast h2
    linarith [hF i, hF j]
  have hgap : |blockGap S i j| ≤ 2 + 9 * B := by
    have h1 := gdeg_le hB' hS' i
    have h2 := gdeg_le hB' hS' j
    have h3 : ((nb S.pairs i ∩ nb S.pairs j).card : ℝ) ≤ S.gdeg i := by
      rw [gdeg_eq]; exact_mod_cast card_le_card inter_subset_left
    have h4 : (0 : ℝ) ≤ (nb S.pairs i ∩ nb S.pairs j).card := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ S.gdeg i := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ S.gdeg j := Nat.cast_nonneg _
    rw [blockGap, abs_le]
    constructor <;> linarith
  have hid : ∑ l ∈ newThirds S i j, mainTerm F d (S ∪ block {i, j, l}) -
      (mainTerm F d S - mainTerm F d (S ∪ pair s(i, j))) =
      mainTerm F d S * (-((blockGap S i j + bad.card) / Fintype.card V)) +
        mainTerm F d (S ∪ pair s(i, j)) := by
    rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      card_newThirds hS' hij hp, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hbad]
    field_simp
    ring
  have hNε : 1 / (Fintype.card V : ℝ) ≤ ε :=
    (div_le_div_of_nonneg_right hh hN.le).trans hε
  have h1 : |(blockGap S i j + bad.card) / Fintype.card V| ≤ (2 + 9 * B + 2 * c) * ε := by
    rw [abs_div, abs_of_pos hN]
    have h2 : |blockGap S i j + bad.card| ≤ (2 + 9 * B) + 2 * c * ε * Fintype.card V := by
      refine (abs_add_le _ _).trans (add_le_add hgap ?_)
      rwa [abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ ((2 + 9 * B) + 2 * c * ε * Fintype.card V) / Fintype.card V := by gcongr
      _ = (2 + 9 * B) * (1 / Fintype.card V) + 2 * c * ε := by field_simp
      _ ≤ (2 + 9 * B) * ε + 2 * c * ε := by gcongr
      _ = _ := by ring
  have h2 : |mainTerm F d (S ∪ pair s(i, j))| ≤ K ^ (2 * B) * (weight (meanDeg d) S * ε) := by
    obtain ⟨h3, h4⟩ := mainTerm_le (F := F) hh0 hd hK (S ∪ pair s(i, j))
    have h5 : (S ∪ pair s(i, j)).size ≤ B := (size_union_le _ _).trans (by simpa using hB)
    rw [abs_of_nonneg h3]
    rw [weight_union_pair _ fun h => hp (mem_pairs.2 (Or.inl h))] at h4
    have h6 : K ^ (2 * (S ∪ pair s(i, j)).size) ≤ K ^ (2 * B) := pow_le_pow_right₀ hK (by omega)
    exact h4.trans (by gcongr)
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg hM0]
  calc _ ≤ K ^ (2 * B) * weight (meanDeg d) S * ((2 + 9 * B + 2 * c) * ε) +
        K ^ (2 * B) * (weight (meanDeg d) S * ε) := by gcongr
    _ = K ^ (2 * B) * (3 + 9 * B + 2 * c) * (weight (meanDeg d) S * ε) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 0 ≤ K ^ (2 * B) * cS K B * (cGap K B + c * cS K B) := by positivity
        unfold hostMargConst; linarith

end Host

/-! ### The two instances of the local law

The theorems below run the whole engine for both sections. What remains as a hypothesis is the input
that is proved elsewhere: the crude bound (Lemma 4.6), the norm bound for good packings (Lemmas 4.3
and 7.2) and, in Section 7, the smoothing estimate (Lemma 7.3). -/

section Instances

open scoped Matrix.Norms.L2Operator

lemma cleanFactor_mono {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C C' θ : ℝ}
    (hf : CleanFactor F h f B C θ) (hC : C ≤ C') (hθ : 0 ≤ θ) : CleanFactor F h f B C' θ where
  zero := hf.zero
  factor T E h1 h2 h3 := by
    obtain ⟨u, q, h4, h5, h6, h7⟩ := hf.factor T E h1 h2 h3
    have hN : 0 ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
    exact ⟨u, q, h4, fun e he => (h5 e he).trans (by gcongr), fun R hR => (h6 R hR).trans hC, h7⟩

/-- The input constant of `pinned_local_law`. -/
noncomputable def pinnedInput (c : ℝ) (B : ℕ) : ℝ :=
  c + cleanConst c B + margConst₁ (c + 1) (B + 1) + margConst₂ (c + 1) (B + 1)

/-- The constant of `pinned_local_law`. It depends only on `m`, `B`, `i` and `c`. -/
noncomputable def pinnedConst (m B i : ℕ) (c : ℝ) : ℝ :=
  (i + 1) * iterConst m (lawConst m (pinnedInput c (B + i * (4 * m + 10))) +
    2 * pinnedInput c (B + i * (4 * m + 10))) i B

/-- **Theorem 4.1 from its inputs.** Let `h` be the mean degree and `ε_* = h² / N²`. Suppose that all
degrees are `h (1 + O(θ))`, that the crude bound of Lemma 4.6 holds, and that all packings in `Ω(d)`
outside a negligible proportion `ν` satisfy `‖A / h - J / N‖ ≤ τ` (Lemma 4.3). If `m` and the number
`i` of iterations are large enough, namely `θ^{m-5}, N τ^m = O(ε_*)` and `η^i ≤ ε_*`, then
`ℙ_d(𝒮) = M̂(𝒮) + O(w(𝒮) h² / N²)`. -/
theorem pinned_local_law {d : V → ℕ} {m B i : ℕ} {c θ η τ ν : ℝ}
    {𝒢 : Finset (Finset (Finset V))} (hm : 2 ≤ m) (hc : 1 ≤ c) (hh : 1 ≤ meanDeg d)
    (hhN : meanDeg d ≤ Fintype.card V) (hθ0 : 0 ≤ θ) (hθη : θ ≤ η) (hη1 : η ≤ 1)
    (hθh : (meanDeg d)⁻¹ ≤ θ ^ 4) (hdens : meanDeg d / Fintype.card V ≤ η)
    (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ c * θ * meanDeg d)
    (hθε : θ ^ (m - 5) ≤ c * (meanDeg d / Fintype.card V) ^ 2)
    (hi : η ^ i ≤ (meanDeg d / Fintype.card V) ^ 2) (hne : (host ⊥ d).Nonempty)
    (hcrude : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) →
      prob ⊥ (host ⊥ d) S ≤ c * weight (meanDeg d) S)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτ : ∀ P ∈ host ⊥ d, P ∈ 𝒢 → ‖centredMatrix (meanDeg d) ⊥ P‖ ≤ τ)
    (hτε : Fintype.card V * τ ^ m ≤ c * (meanDeg d / Fintype.card V) ^ 2) (hν0 : 0 ≤ ν)
    (hν : ((host ⊥ d \ 𝒢).card : ℝ) ≤ ν * (host ⊥ d).card)
    (hνε : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) → (Fintype.card V : ℝ) ^ (2 * m + 1) *
      ν ≤ c * (weight (meanDeg d) S * (meanDeg d / Fintype.card V) ^ 2))
    {S : Prescription V} (hS : S.size ≤ B) :
    |prob ⊥ (host ⊥ d) S - hatMainTerm d S| ≤
      pinnedConst m B i c * (weight (meanDeg d) S * (meanDeg d / Fintype.card V) ^ 2) := by
  have hh0 : 0 < meanDeg d := by linarith
  have hN := card_pos_of hh
  have hc0 : 0 ≤ c := by linarith
  have hθ1 : θ ≤ 1 := hθη.trans hη1
  have hη0 : 0 ≤ η := hθ0.trans hθη
  set B₁ := B + i * (4 * m + 10) with hB₁
  set c' := pinnedInput c B₁ with hc'
  set ε : ℝ := (meanDeg d / Fintype.card V) ^ 2 with hε
  have hε0 : 0 ≤ ε := by positivity
  have hK : 1 ≤ c + 1 := by linarith
  have k1 := cS_nonneg (B := B₁ + 1) hK
  have k2 := cBeta_nonneg hK
  have k3 := cPsi_nonneg (B := B₁ + 1) hK
  have k3' := cPsi_nonneg (B := B₁) hK
  have k4 : 0 ≤ cGap (c + 1) (B₁ + 1) := by unfold cGap; positivity
  have k5 : 0 ≤ cleanConst c B₁ := by unfold cleanConst; positivity
  have k6 : 0 ≤ margConst₁ (c + 1) (B₁ + 1) := by unfold margConst₁; positivity
  have k7 : 0 ≤ margConst₂ (c + 1) (B₁ + 1) := by unfold margConst₂; positivity
  have l1 : c ≤ c' := by rw [hc', pinnedInput]; linarith
  have l0 : 0 ≤ c' := hc0.trans l1
  have l2 : cleanConst c B₁ ≤ c' := by rw [hc', pinnedInput]; linarith
  have l3 : margConst₁ (c + 1) (B₁ + 1) ≤ c' := by rw [hc', pinnedInput]; linarith
  have l4 : margConst₂ (c + 1) (B₁ + 1) ≤ c' := by rw [hc', pinnedInput]; linarith
  have hw : ∀ T : Prescription V, 0 ≤ weight (meanDeg d) T := fun T => weight_nonneg hh0.le T
  have hd' : ∀ v, (d v : ℝ) ≤ (c + 1) * meanDeg d := fun v => by
    have h1 := (abs_le.1 (hd v)).2
    have h2 : c * θ * meanDeg d ≤ c * 1 * meanDeg d := by gcongr
    linarith
  have hF0 : ∀ v : V, (forbDeg (⊥ : SimpleGraph V) v : ℝ) = 0 := fun v => by simp [forbDeg]
  have hMC := cleanFactor_mono (cleanFactor_hatMainTerm B₁ hh hhN hc hθ0 hθ1 hd) l2 hθ0
  have hcr : ∀ T : Prescription V, T.size ≤ B₁ → prob ⊥ (host ⊥ d) T ≤ c' * weight (meanDeg d) T :=
    fun T hT => (hcrude T hT).trans (mul_le_mul_of_nonneg_right l1 (hw T))
  have hηi : (meanDeg d)⁻¹ ≤ η := by
    refine hθh.trans (le_trans ?_ hθη)
    calc θ ^ 4 ≤ θ ^ 1 := pow_le_pow_of_le_one hθ0 hθ1 (by norm_num)
      _ = θ := pow_one θ
  have H := iterHyp_of_law (𝒢 := 𝒢) (τ := τ) (ν := ν) hm (hc.trans l1) hh hhN hηi hdens hη1 hε0 hθ0
    hθ1 hθh (hθε.trans (by gcongr)) (fun v => (hd v).trans (by gcongr))
    (fun v => by rw [hF0]; positivity) (fun v => by rw [hF0]; positivity) hMC (hatMainTerm_empty d)
    (fun T T' h => h.hatMainTerm_eq d)
    (fun T hT j => (hat_marginal_free hh hK hd' (Nat.succ_le_succ hT) j).trans
      (by have := hw T; gcongr))
    (fun T hT j l hjl hp _ => (hat_marginal_block hh hK hd' (Nat.succ_le_succ hT) hjl hp).trans
      (by have := hw T; gcongr))
    Subset.rfl hne hcr hτ0 hτ1 hτ (hτε.trans (by gcongr)) hν0 hν
    (fun T hT => (hνε T hT).trans (by have := hw T; gcongr))
    (fun T T' h _ => by
      rw [h.prob_eq, sub_self, abs_zero]
      have := hw T
      positivity)
  exact local_law_of_iterHyp (hc.trans l1) hMC hcr H hi hS

/-- The input constant of `host_local_law`. -/
noncomputable def hostInput (c : ℝ) (B : ℕ) : ℝ :=
  c + (c * (c + 2) + (c + 1) ^ (2 * B)) + hostMargConst (c + 1) c (B + 1)

/-- The constant of `host_local_law`. It depends only on `m`, `B`, `i` and `c`. -/
noncomputable def hostConst (m B i : ℕ) (c : ℝ) : ℝ :=
  (i + 1) * iterConst m (lawConst m (hostInput c (B + i * (4 * m + 10))) +
    2 * hostInput c (B + i * (4 * m + 10))) i B

/-- **Proposition 7.4 from its inputs.** Let `F` be a forbidden graph with maximum degree `O(ε N)`, and
let `𝒬' ⊆ 𝒬 ⊆ Ω(F, d)` be such that every packing in `Ω(F, d)` whose free leave differs from that of a
packing in `𝒬'` in a bounded number of pairs is in `𝒬`. (In the paper these are the packings with free
leave in `𝒢_{1/2}(F)` and `𝒢_1(F)`.) If the proportion of `𝒬 \ 𝒬'` is negligible (Lemma 7.3), the
crude bound holds for the uniform law on `𝒬`, and `‖A / h - J / N‖ ≤ τ` on `𝒬`, then this law satisfies
`ℙ(𝒮) = M(𝒮) + O(w(𝒮) ε)`. In Section 7 the error is `ε = O(k / N)`. -/
theorem host_local_law {F : SimpleGraph V} {d : V → ℕ} {m B i : ℕ} {c θ η ε τ : ℝ}
    {𝒬 𝒬' : Finset (Finset (Finset V))} (hm : 2 ≤ m) (hc : 1 ≤ c) (hh : 1 ≤ meanDeg d)
    (hhN : meanDeg d ≤ Fintype.card V) (hθ0 : 0 ≤ θ) (hθη : θ ≤ η) (hη1 : η ≤ 1)
    (hθh : (meanDeg d)⁻¹ ≤ θ ^ 4) (hdens : meanDeg d / Fintype.card V ≤ ε) (hεη : ε ≤ η)
    (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ c * θ * meanDeg d)
    (hF : ∀ v, (forbDeg F v : ℝ) ≤ c * ε * Fintype.card V)
    (hθε : θ ^ (m - 5) ≤ c * ε) (hi : η ^ i ≤ ε) (h𝒬 : 𝒬 ⊆ host F d) (hne : 𝒬.Nonempty)
    (hsub : 𝒬' ⊆ 𝒬)
    (hstable : ∀ P ∈ 𝒬', ∀ P' ∈ host F d, (∃ Z : Finset (Sym2 V),
      Z.card ≤ 2 * (B + i * (4 * m + 10)) ∧ ∀ u v, s(u, v) ∉ Z →
        ((freeLeave F P').Adj u v ↔ (freeLeave F P).Adj u v)) → P' ∈ 𝒬)
    (hsmooth : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) →
      ((𝒬.card : ℝ) - 𝒬'.card) / 𝒬.card ≤ c * (weight (meanDeg d) S * ε))
    (hcrude : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) →
      prob F 𝒬 S ≤ c * weight (meanDeg d) S)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : ∀ P ∈ 𝒬, ‖centredMatrix (meanDeg d) F P‖ ≤ τ)
    (hτε : Fintype.card V * τ ^ m ≤ c * ε) {S : Prescription V} (hS : S.size ≤ B) :
    |prob F 𝒬 S - mainTerm F d S| ≤ hostConst m B i c * (weight (meanDeg d) S * ε) := by
  have hh0 : 0 < meanDeg d := by linarith
  have hN := card_pos_of hh
  have hc0 : 0 ≤ c := by linarith
  have hθ1 : θ ≤ 1 := hθη.trans hη1
  have hη0 : 0 ≤ η := hθ0.trans hθη
  have hε0 : 0 ≤ ε := le_trans (by positivity) hdens
  set B₁ := B + i * (4 * m + 10) with hB₁
  set c' := hostInput c B₁ with hc'
  have hK : 1 ≤ c + 1 := by linarith
  have k1 := cS_nonneg (B := B₁ + 1) hK
  have k4 : 0 ≤ cGap (c + 1) (B₁ + 1) := by unfold cGap; positivity
  have k5 : 0 ≤ c * (c + 2) + (c + 1) ^ (2 * B₁) := by positivity
  have k6 : 0 ≤ hostMargConst (c + 1) c (B₁ + 1) := by unfold hostMargConst; positivity
  have l1 : c ≤ c' := by rw [hc', hostInput]; linarith
  have l0 : 0 ≤ c' := hc0.trans l1
  have l2 : c * (c + 2) + (c + 1) ^ (2 * B₁) ≤ c' := by rw [hc', hostInput]; linarith
  have l3 : hostMargConst (c + 1) c (B₁ + 1) ≤ c' := by rw [hc', hostInput]; linarith
  have hw : ∀ T : Prescription V, 0 ≤ weight (meanDeg d) T := fun T => weight_nonneg hh0.le T
  have hd' : ∀ v, (d v : ℝ) ≤ (c + 1) * meanDeg d := fun v => by
    have h1 := (abs_le.1 (hd v)).2
    have h2 : c * θ * meanDeg d ≤ c * 1 * meanDeg d := by gcongr
    linarith
  have hMC := cleanFactor_mono (cleanFactor_mainTerm F B₁ hh0 hc hθ0 hθ1 hd) l2 hθ0
  have hcr : ∀ T : Prescription V, T.size ≤ B₁ → prob F 𝒬 T ≤ c' * weight (meanDeg d) T :=
    fun T hT => (hcrude T hT).trans (mul_le_mul_of_nonneg_right l1 (hw T))
  have hηi : (meanDeg d)⁻¹ ≤ η := by
    refine hθh.trans (le_trans ?_ hθη)
    calc θ ^ 4 ≤ θ ^ 1 := pow_le_pow_of_le_one hθ0 hθ1 (by norm_num)
      _ = θ := pow_one θ
  -- exchanges map `𝒬'` to `𝒬`
  have hmap : ∀ T T' : Prescription V, SwapEquiv T T' → T.size ≤ B₁ → ∀ P ∈ 𝒬', Holds F P T →
      swapBlocks T T' P ∈ 𝒬 := by
    intro T T' hT hTB P hP hPT
    have hPh := h𝒬 (hsub hP)
    obtain ⟨h1, h2, -⟩ := mem_host.1 hPh
    refine hstable P hP _ (swap_mem_host hT hPh hPT).1 ⟨T.free ∪ T'.free, ?_, fun u v huv => ?_⟩
    · have h3 := card_union_le T.free T'.free
      rw [← hT.free_eq] at h3
      rw [size] at hTB
      omega
    · rw [mem_union, not_or] at huv
      rw [freeLeave_swap_adj_iff hT h1 hPT ((hT.compatible_iff F).1 (hPT.compatible h1 h2))]
      simp [huv.1, huv.2]
  have H := iterHyp_of_law (𝒢 := 𝒬) (τ := τ) (ν := 0) hm (hc.trans l1) hh hhN hηi (hdens.trans hεη)
    hη1 hε0 hθ0 hθ1 hθh (hθε.trans (by gcongr)) (fun v => (hd v).trans (by gcongr))
    (fun v => (hF v).trans (by gcongr)) (fun v => (hF v).trans (by gcongr)) hMC (mainTerm_empty F d)
    (fun T T' h => h.mainTerm_eq F d)
    (fun T hT j => (main_marginal_free hh hK hd' hc0 hdens hF (Nat.succ_le_succ hT) j).trans
      (by have := hw T; gcongr))
    (fun T hT j l hjl hp hFjl =>
      (main_marginal_block hh hK hd' hc0 hdens hF (Nat.succ_le_succ hT) hjl hp hFjl).trans
        (by have := hw T; gcongr))
    h𝒬 hne hcr hτ0 hτ1 (fun P hP _ => hτ P hP) (hτε.trans (by gcongr)) le_rfl (by simp)
    (fun T _ => by rw [mul_zero]; have := hw T; positivity)
    (fun T T' h hT => (h.prob_approx h𝒬 hsub (hmap T T' h hT)
      (hmap T' T h.symm (h.size_eq ▸ hT))).trans ((hsmooth T hT).trans
        (by have := hw T; gcongr)))
  exact local_law_of_iterHyp (hc.trans l1) hMC hcr H hi hS

end Instances

end StsV4.Pinning

end
