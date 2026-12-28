module

public import StsV4.Host.Law
public import StsV4.Host.Sampling
public import StsV4.Colour.Palette

/-!
# The deletion scheme

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemmas 7.9 and 7.10 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760), in the form of the record `DeletionScheme` of `Host/Law`.

* `Pat`: the patterns of admissible pairs. They are valid, and they occur in a packing.
* `pal`: the palettes of the group `R_i`; `lists`: the degree lists of `A', T_1, T_2, T_3`.
* `isData_iff`: the data of Lemma 7.9 in terms of tuples, leaves and `Palette.IsColouring`.
* `dataEquiv`: the bijection of Lemma 7.9, summed over the patterns, with the colourings split by groups.
* `missing_le_two`, `lists_close`: all degrees are `k + O(1)`.
* `deletionScheme`: **the scheme**, and `deletionScheme_samples`: **its samples are admissible and good**.
* `hostInputs`: `HostInputs` follows from the moments (Proposition 5.7) for this scheme alone.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host.DeletionBridge

open Finset StsV4.Local StsV4.Local.Prescription
open StsV4.Colour (Palette.Colouring Palette.IsColouring Palette.meanCol)

variable {V : Type} [Fintype V] [DecidableEq V]

instance {R : Finset V} : Finite (HPattern R) :=
  Finite.of_injective (fun p : HPattern R => (p.τ, p.nb)) fun p q h => by
    cases p; cases q; simpa using h

variable {k : ℕ} {F : SimpleGraph V} {d : V → ℕ} {f₀ d₀ : ℕ} {ρ : Seq3 k V}

/-! ### Positions -/

lemma ptAt_pos (r : pts ρ) : ptAt ρ (pos ρ r) = r := Subtype.ext (pos_spec ρ r)

lemma ptAt_grp (r : pts ρ) : ptAt ρ (grp ρ r, (pos ρ r).2) = r := ptAt_pos r

@[simp] lemma grp_ptAt (i : Fin 3) (j : Fin k) : grp ρ (ptAt ρ (i, j)) = i := by rw [grp, pos_ptAt]

lemma ptAt_injective : Function.Injective (ptAt ρ) := fun a b h => by
  rw [← pos_ptAt ρ a, h, pos_ptAt]

/-- The family of matchings, indexed by the points, that belongs to a family indexed by positions. -/
noncomputable def join {β : Type} (C : Fin 3 → Fin k → β) (r : pts ρ) : β := C (grp ρ r) (pos ρ r).2

@[simp] lemma join_ptAt {β : Type} (C : Fin 3 → Fin k → β) (i : Fin 3) (j : Fin k) :
    join C (ptAt ρ (i, j)) = C i j := by simp only [join, grp, pos_ptAt]

lemma join_split {β : Type} (M : pts ρ → β) : join (fun i j => M (ptAt ρ (i, j))) = M :=
  funext fun r => congrArg M (ptAt_grp r)

/-! ### Patterns, palettes and degree lists -/

/-- The patterns that occur: valid patterns of packings in `Ω(F, d)`. -/
abbrev Pat (F : SimpleGraph V) (d : V → ℕ) (f₀ d₀ : ℕ) (ρ : Seq3 k V) : Type :=
  {p : HPattern (pts ρ) // Valid F d f₀ d₀ p ∧ ∃ P ∈ host F d, HasPattern F P p}

open Classical in
/-- The palette of `u` for the group `R_i`: the positions `j` with `u ∈ U_r`, `r = ρ (i, j)`. -/
noncomputable def pal (F : SimpleGraph V) (ρ : Seq3 k V) (p : HPattern (pts ρ)) (i : Fin 3)
    (u : Outside (pts ρ)) : Finset (Fin k) := univ.filter fun j => u ∈ supp F p (ptAt ρ (i, j))

lemma mem_pal {p : HPattern (pts ρ)} {i : Fin 3} {u : Outside (pts ρ)} {j : Fin k} :
    j ∈ pal F ρ p i u ↔ u ∈ supp F p (ptAt ρ (i, j)) := by simp [pal]

/-- The number of the sets `A_r` that contain `u`. -/
noncomputable def lost (p : HPattern (pts ρ)) (u : Outside (pts ρ)) : ℕ :=
  (univ.filter fun r => u ∈ p.nb r).card

/-- The degree lists: `d'` for `A'` (index `none`), and the sizes of the palettes for `T_i`. -/
noncomputable def lists (F : SimpleGraph V) (d : V → ℕ) (ρ : Seq3 k V) (p : HPattern (pts ρ)) :
    Option (Fin 3) → Outside (pts ρ) → ℕ
  | none, u => d u - lost p u
  | some i, u => (pal F ρ p i u).card

open Classical in
lemma card_pal (p : HPattern (pts ρ)) (i : Fin 3) (u : Outside (pts ρ)) :
    (pal F ρ p i u).card = (univ.filter fun r => grp ρ r = i ∧ u ∈ supp F p r).card := by
  refine card_bij (fun j _ => ptAt ρ (i, j)) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun r hr => ?_
  · exact mem_filter.2 ⟨mem_univ _, grp_ptAt i j, mem_pal.1 hj⟩
  · exact congrArg Prod.snd (ptAt_injective h)
  · obtain ⟨-, rfl, h⟩ := mem_filter.1 hr
    exact ⟨(pos ρ r).2, mem_pal.2 (by rw [ptAt_grp]; exact h), ptAt_grp r⟩

/-- **The data of Lemma 7.9, split into the three groups:** a tuple of disjoint graphs with the degree
lists `lists`, a packing with the corresponding leave, and a palette colouring for each group. -/
theorem isData_iff {p : HPattern (pts ρ)} (hle : ∀ u : Outside (pts ρ), lost p u ≤ d u)
    {x : Option (Fin 3) → SimpleGraph (Outside (pts ρ))} {Q : Finset (Finset (Outside (pts ρ)))}
    {C : Fin 3 → Fin k → SimpleGraph (Outside (pts ρ))} :
    IsData F d p (grp ρ) (x none) (fun i => x (some i)) Q (join C) ↔
      Gap.IsTuple (restr (pts ρ) F) (lists F d ρ p) x ∧ IsPacking Q ∧
        leaveGraph Q = Gap.uni (restr (pts ρ) F) x ∧
        ∀ i, Palette.IsColouring (pal F ρ p i) (x (some i)) (C i) := by
  classical
  have hex : ∀ (i : Fin 3) (u v : Outside (pts ρ)),
      (∃ r, grp ρ r = i ∧ (join C r).Adj u v) ↔ ∃ j, (C i j).Adj u v := by
    intro i u v
    constructor
    · rintro ⟨r, rfl, h⟩; exact ⟨_, h⟩
    · rintro ⟨j, h⟩; exact ⟨ptAt ρ (i, j), grp_ptAt i j, by rw [join_ptAt]; exact h⟩
  constructor
  · intro H
    refine ⟨⟨?_, ?_, ?_⟩, H.packing, ?_, fun i => ⟨fun u v => ?_, fun j j' u v h h' => ?_,
      fun j u v h => ?_, fun j u h => ?_⟩⟩
    · rintro (_ | i) u
      · have h1 := H.deg_A u
        have h2 : (nbh (x none) u).card + lost p u = d u := by rw [← h1, lost]
        have h3 : Gap.deg (x none) u = (nbh (x none) u).card := rfl
        rw [h3, lists]; omega
      · exact (H.deg_T i u).trans (card_pal p i u).symm
    · rintro (_ | i) (_ | j) hij u v h h'
      · exact hij rfl
      · exact H.disj_AT j u v h h'
      · exact H.disj_AT i u v h' h
      · exact H.disj_TT i j u v (fun h => hij (congrArg some h)) h h'
    · rintro (_ | i) u v h
      · exact H.avoid_A u v h
      · exact H.avoid_T i u v h
    · ext u v
      have hu : (Gap.uni (restr (pts ρ) F) x).Adj u v ↔
          (restr (pts ρ) F).Adj u v ∨ (x none).Adj u v ∨ ∃ i, (x (some i)).Adj u v := by
        rw [uni_adj, Option.exists]
      rw [leaveGraph_adj, hu]
      by_cases huv : u = v
      · subst huv; simp
      · have h1 := H.covers u v huv
        constructor
        · rintro ⟨-, h2⟩
          by_contra h3
          obtain ⟨b, hb, h4⟩ := h1.2 h3
          exact h2 b hb h4
        · exact fun h2 => ⟨huv, fun b hb h4 => h1.1 ⟨b, hb, h4⟩ h2⟩
    · rw [H.col_union, hex]
    · have h1 := H.col_disj (ptAt ρ (i, j)) (ptAt ρ (i, j')) u v (by simp)
        (by rw [join_ptAt]; exact h) (by rw [join_ptAt]; exact h')
      exact congrArg Prod.snd (ptAt_injective h1)
    · exact mem_pal.2 (H.col_supp (ptAt ρ (i, j)) u v (by rw [join_ptAt]; exact h))
    · have h1 := H.col_perfect (ptAt ρ (i, j)) u (mem_pal.1 h)
      rwa [join_ptAt] at h1
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    refine ⟨h3 none, fun i => h3 (some i), fun i => h2 none (some i) (by simp),
      fun i j u v hij => h2 (some i) (some j) (fun h => hij (Option.some.inj h)) u v, fun u => ?_,
      fun i u => ?_, h4, fun u v huv => ?_, fun i u v => ?_, fun r r' u v hr h h' => ?_,
      fun r u v h => ?_, fun r u h => ?_⟩
    · have h7 := h1 none u
      have h8 : Gap.deg (x none) u = (nbh (x none) u).card := rfl
      rw [h8, lists] at h7
      have h9 := hle u
      rw [h7]
      change d u - lost p u + lost p u = d u
      omega
    · exact (h1 (some i) u).trans (card_pal p i u)
    · have h7 : (leaveGraph Q).Adj u v ↔
          (restr (pts ρ) F).Adj u v ∨ (x none).Adj u v ∨ ∃ i, (x (some i)).Adj u v := by
        rw [h5, uni_adj, Option.exists]
      rw [← h7, leaveGraph_adj]
      push Not
      exact ⟨fun h _ => h, fun h => h huv⟩
    · rw [(h6 i).1, hex]
    · have h7 := (h6 (grp ρ r)).2.1 (pos ρ r).2 (pos ρ r').2 u v h (by
        have h8 : join C r' = C (grp ρ r) (pos ρ r').2 := by rw [join, hr]
        rw [← h8]; exact h')
      rw [← ptAt_grp r, ← ptAt_grp r', ← hr, h7]
    · have h7 := mem_pal.1 ((h6 (grp ρ r)).2.2.1 (pos ρ r).2 u v h)
      rwa [ptAt_grp] at h7
    · exact (h6 (grp ρ r)).2.2.2 (pos ρ r).2 u (mem_pal.2 (by rw [ptAt_grp]; exact h))

/-- In a pattern that occurs, `u` has degree at least the number of the sets `A_r` that contain it. -/
lemma lost_le {p : HPattern (pts ρ)} (hp : ∃ P ∈ host F d, HasPattern F P p) (u : Outside (pts ρ)) :
    lost p u ≤ d u := by
  obtain ⟨P, hP, hp⟩ := hp
  have h := (isData_of_mem (grp ρ) hP hp).deg_A u
  rw [← h]
  exact (le_of_eq (by rw [lost])).trans (Nat.le_add_left _ _)

/-! ### The bijection -/

/-- Admissible and good pairs. -/
def Good (k : ℕ) (F : SimpleGraph V) (f₀ d₀ : ℕ) (P : Finset (Finset V)) (ρ : Seq3 k V) : Prop :=
  Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ

/-- The graphs `A', T_1, T_2, T_3` of a packing. -/
noncomputable def graphs (F : SimpleGraph V) (P : Finset (Finset V)) (ρ : Seq3 k V) :
    Option (Fin 3) → SimpleGraph (Outside (pts ρ))
  | none => restr (pts ρ) (freeLeave F P)
  | some i => sGraph P ρ i

lemma others_eq {P : Finset (Finset V)} (i : Fin 3) :
    others F P ρ i = allBut (restr (pts ρ) F) (graphs F P ρ) (some i) := by
  ext u v
  rw [allBut_adj]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (h | ⟨i', hi, h⟩)
    · exact ⟨none, by simp, h⟩
    · exact ⟨some i', fun h' => hi (Option.some.inj h'), h⟩
  · rintro ⟨_ | i', hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i', fun h' => hi (congrArg some h'), h⟩

lemma isData_graphs {P : Finset (Finset V)} (hP : P ∈ host F d) {p : HPattern (pts ρ)}
    (hp : HasPattern F P p) :
    IsData F d p (grp ρ) (graphs F P ρ none) (fun i => graphs F P ρ (some i)) (insidePart (pts ρ) P)
      (join fun i j => linkGraph (pts ρ) P (ptAt ρ (i, j))) := by
  rw [join_split]; exact isData_of_mem (grp ρ) hP hp

/-- The good data and colourings, for all patterns. -/
abbrev AllData (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (f₀ d₀ : ℕ) (ρ : Seq3 k V) : Type :=
  Σ π : Pat F d f₀ d₀ ρ, Σ z : GroupData k (restr (pts ρ) F) (lists F d ρ π.1),
    ∀ i, Palette.Colouring (pal F ρ π.1 i) (z.1.1 (some i))

lemma allData_ext {a b : AllData k F d f₀ d₀ ρ} (h1 : a.1.1 = b.1.1) (h2 : a.2.1.1 = b.2.1.1)
    (h3 : ∀ i j, (a.2.2 i).1 j = (b.2.2 i).1 j) : a = b := by
  obtain ⟨⟨p, hp⟩, ⟨z, hz⟩, C⟩ := a
  obtain ⟨⟨p', hp'⟩, ⟨z', hz'⟩, C'⟩ := b
  dsimp only at h1 h2
  subst h1; subst h2
  have h4 : C = C' := funext fun i => Subtype.ext (funext fun j => h3 i j)
  rw [h4]

/-- The data of a packing. -/
noncomputable def split (P : {P // P ∈ host F d ∧ Good k F f₀ d₀ P ρ}) : AllData k F d f₀ d₀ ρ :=
  have h0 := existsUnique_pattern P.2.1 P.2.2.1
  have hp : HasPattern F P.1 h0.choose := h0.choose_spec.1
  have hr : ∃ P ∈ host F d, HasPattern F P h0.choose := ⟨P.1, P.2.1, hp⟩
  have hD := (isData_iff (lost_le hr)).1 (isData_graphs P.2.1 hp)
  ⟨⟨h0.choose, (admissible_iff_valid P.2.1 hp).1 P.2.2.1, hr⟩,
    ⟨(graphs F P.1 ρ, insidePart (pts ρ) P.1), hD.1, hD.2.1, hD.2.2.1, by
      rintro (_ | i) hi
      · exact absurd rfl hi
      · have h1 := (P.2.2.2 i).tests
        rw [others_eq] at h1
        exact h1⟩,
    fun i => ⟨fun j => linkGraph (pts ρ) P.1 (ptAt ρ (i, j)), hD.2.2.2 i⟩⟩

/-- The packing of the data. -/
noncomputable def glueData (x : AllData k F d f₀ d₀ ρ) : Finset (Finset V) :=
  assemble x.1.1.τ x.2.1.1.2 (join fun i j => (x.2.2 i).1 j)

lemma isData_glue (x : AllData k F d f₀ d₀ ρ) :
    IsData F d x.1.1 (grp ρ) (x.2.1.1.1 none) (fun i => x.2.1.1.1 (some i)) x.2.1.1.2
      (join fun i j => (x.2.2 i).1 j) :=
  (isData_iff (lost_le x.1.2.2)).2 ⟨x.2.1.2.tuple, x.2.1.2.packing, x.2.1.2.leave, fun i => (x.2.2 i).2⟩

lemma glue_mem (x : AllData k F d f₀ d₀ ρ) : glueData x ∈ host F d :=
  (mem_of_isData x.1.2.1 (isData_glue x)).1

lemma glue_pattern (x : AllData k F d f₀ d₀ ρ) : HasPattern F (glueData x) x.1.1 :=
  (mem_of_isData x.1.2.1 (isData_glue x)).2.1

lemma graphs_glue (x : AllData k F d f₀ d₀ ρ) : graphs F (glueData x) ρ = x.2.1.1.1 := by
  funext j
  rcases j with _ | i
  · ext u v; exact ((mem_of_isData x.1.2.1 (isData_glue x)).2.2 u v).symm
  · have h : (fun i => x.2.1.1.1 (some i)) = groupGraph (grp ρ) (linkGraph (pts ρ) (glueData x)) := by
      rw [glueData, linkGraph_assemble]; exact (isData_glue x).T_eq
    exact (congrFun h i).symm

lemma glue_good (x : AllData k F d f₀ d₀ ρ) : Good k F f₀ d₀ (glueData x) ρ := by
  refine ⟨(admissible_iff_valid (glue_mem x) (glue_pattern x)).2 x.1.2.1, fun i => ?_⟩
  have h1 : sGraph (glueData x) ρ i = x.2.1.1.1 (some i) := congrFun (graphs_glue x) (some i)
  rw [others_eq, graphs_glue, h1]
  exact ⟨IsTuple.avoids x.2.1.2.tuple (some i), x.2.1.2.good (some i) (by simp [IsGroup])⟩

/-- **The bijection of Lemma 7.9, summed over the patterns.** The packings that are admissible and good
with `ρ` correspond to a pattern, good data `(A', T_1, T_2, T_3, 𝒫')` for the pattern, and a palette
colouring of each `T_i`. -/
noncomputable def dataEquiv (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (f₀ d₀ : ℕ) (ρ : Seq3 k V) :
    {P // P ∈ host F d ∧ Good k F f₀ d₀ P ρ} ≃ AllData k F d f₀ d₀ ρ where
  toFun := split
  invFun x := ⟨glueData x, glue_mem x, glue_good x⟩
  left_inv P := by
    have hp := (existsUnique_pattern P.2.1 P.2.2.1).choose_spec.1
    refine Subtype.ext ?_
    change assemble _ (insidePart (pts ρ) P.1)
      (join fun i j => linkGraph (pts ρ) P.1 (ptAt ρ (i, j))) = P.1
    rw [join_split]
    exact assemble_parts (mem_host.1 P.2.1).1 hp.real
  right_inv x := by
    refine allData_ext ?_ (Prod.ext (graphs_glue x) insidePart_assemble) fun i j => ?_
    · exact (existsUnique_pattern (glue_mem x) (glue_good x).1).unique
        (existsUnique_pattern (glue_mem x) (glue_good x).1).choose_spec.1 (glue_pattern x)
    · change linkGraph (pts ρ) (glueData x) (ptAt ρ (i, j)) = _
      rw [glueData, linkGraph_assemble, join_ptAt]

/-! ### The degrees -/

section Degrees

variable {p : HPattern (pts ρ)}

lemma lost_le_one (hv : Valid F d f₀ d₀ p) (u : Outside (pts ρ)) : lost p u ≤ 1 := by
  refine card_le_one.2 fun r hr s hs => ?_
  by_contra h
  exact hv.nb_nb r s h u (mem_filter.1 hr).2 (mem_filter.1 hs).2

open Classical in
/-- **A point misses at most two colours.** -/
theorem missing_le_two (hv : Valid F d f₀ d₀ p) (u : Outside (pts ρ)) :
    (univ.filter fun r => u ∉ supp F p r).card ≤ 2 := by
  have hcase : ∀ r, u ∉ supp F p r → F.Adj r u ∨ u ∈ p.nb r ∨ ∃ e, (r : V) ∈ e.1 ∧ p.τ e = u := by
    intro r hr
    by_contra h
    push Not at h
    exact hr ⟨h.1, h.2.1, fun ⟨e, h1, h2⟩ => h.2.2 e h1 h2⟩
  by_cases h1 : ∃ r : pts ρ, F.Adj r u
  · obtain ⟨r, hr⟩ := h1
    refine (card_le_card (t := {r}) fun s hs => mem_singleton.2 ?_).trans (by simp)
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e, -, h⟩
    · by_contra hne; exact hv.forb_forb s r hne u h hr
    · exact absurd h (hv.forb_nb r s u hr)
    · exact absurd (h ▸ hr) (hv.forb_third r e)
  by_cases h2 : ∃ r : pts ρ, u ∈ p.nb r
  · obtain ⟨r, hr⟩ := h2
    refine (card_le_card (t := {r}) fun s hs => mem_singleton.2 ?_).trans (by simp)
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e, -, h⟩
    · exact absurd ⟨s, h⟩ h1
    · by_contra hne; exact hv.nb_nb s r hne u h hr
    · exact absurd (h ▸ hr) (hv.nb_third r e)
  by_cases h3 : ∃ e, p.τ e = u
  · obtain ⟨e, he⟩ := h3
    rw [← pair_card e]
    refine card_le_card_of_injOn Subtype.val (fun s hs => ?_) fun s _ t _ h => Subtype.ext h
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e', h, h'⟩
    · exact absurd ⟨s, h⟩ h1
    · exact absurd ⟨s, h⟩ h2
    · rwa [p.τ.injective (h'.trans he.symm)] at h
  · refine le_of_eq_of_le (card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ => ?_)) (Nat.zero_le _)
    rw [not_not]
    by_contra h
    rcases hcase s h with h | h | ⟨e, -, h⟩
    exacts [h1 ⟨s, h⟩, h2 ⟨s, h⟩, h3 ⟨e, h⟩]

/-- Every palette has at least `k - 2` colours. -/
theorem le_card_pal (hv : Valid F d f₀ d₀ p) (i : Fin 3) (u : Outside (pts ρ)) :
    k - 2 ≤ (pal F ρ p i u).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    fun j => u ∈ supp F p (ptAt ρ (i, j))
  have h2 : (univ.filter fun j : Fin k => u ∉ supp F p (ptAt ρ (i, j))).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun j => ptAt ρ (i, j)) (fun j hj => ?_)
      fun j _ j' _ h => ?_) (missing_le_two hv u)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩)
    · exact congrArg Prod.snd (ptAt_injective h)
  have h3 : (pal F ρ p i u).card =
      (univ.filter fun j : Fin k => u ∈ supp F p (ptAt ρ (i, j))).card := by
    unfold pal; congr!
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-- **All degrees are `k + O(1)`.** -/
theorem lists_close {c : ℝ} (hS : Setting c k F d) (hv : Valid F d f₀ d₀ p) (j : Option (Fin 3))
    (u : Outside (pts ρ)) : |(lists F d ρ p j u : ℝ) - k| ≤ c + 2 := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hS.deg u)
  rcases j with _ | i
  · have h1 := abs_le.1 (hS.deg u)
    have h2 := lost_le_one hv u
    have h3 : (d u : ℝ) ≤ (d u - lost p u : ℕ) + 1 := by exact_mod_cast (by omega)
    have h4 : ((d u - lost p u : ℕ) : ℝ) ≤ d u := by exact_mod_cast Nat.sub_le _ _
    rw [lists, abs_le]
    constructor <;> linarith
  · have h1 := le_card_pal hv i u
    have h2 : (pal F ρ p i u).card ≤ k := (card_le_univ _).trans (by simp)
    have h3 : (k : ℝ) ≤ (pal F ρ p i u).card + 2 := by exact_mod_cast (by omega)
    have h4 : ((pal F ρ p i u).card : ℝ) ≤ k := by exact_mod_cast h2
    rw [lists, abs_le]
    constructor <;> linarith

end Degrees

/-! ### The scheme -/

open Classical in
/-- The normalization: the mean number of colourings over the palette class, if it is positive. -/
noncomputable def norm (F : SimpleGraph V) (ρ : Seq3 k V) (p : HPattern (pts ρ)) (i : Fin 3) : ℝ :=
  if 0 < Palette.meanCol (pal F ρ p i) then Palette.meanCol (pal F ρ p i) else 1

lemma norm_pos (p : HPattern (pts ρ)) (i : Fin 3) : 0 < norm F ρ p i := by
  unfold norm; split_ifs with h; exacts [h, one_pos]

lemma norm_eq {p : HPattern (pts ρ)} {i : Fin 3} (h : 0 < Palette.meanCol (pal F ρ p i)) :
    norm F ρ p i = Palette.meanCol (pal F ρ p i) := ite_eq_left h

variable {c : ℝ}

/-- **The record of Lemma 7.9** for the sequence `R`. -/
noncomputable def deletionAt (hS : Setting c k F d) (f₀ d₀ : ℕ) (R : Seq V k) :
    DeletionAt k (c + 2) F d R fun P => Good k F f₀ d₀ P R where
  Pat := Pat F d f₀ d₀ R
  finitePat := inferInstance
  D π := lists F d R π.1
  Col π i G := Palette.Colouring (pal F R π.1 i) G
  finiteCol _ _ _ := inferInstance
  norm π i := norm F R π.1 i
  norm_pos π i := norm_pos π.1 i
  equiv := dataEquiv k F d f₀ d₀ R
  leave _ := rfl
  deg π j v := lists_close hS π.2.1 j v

/-- **The deletion scheme of Section 7.7**, for the typical degrees `f₀, d₀`. There is no hypothesis
besides (7.1). -/
noncomputable def deletionScheme (hS : Setting c k F d) (f₀ d₀ : ℕ) : DeletionScheme k (c + 2) F d where
  good P R := Good k F f₀ d₀ P R
  deletion := deletionAt hS f₀ d₀

/-- **Lemma 7.10 for the scheme**, uniformly in `F`, `d` and the typical degrees. -/
theorem deletionScheme_samples {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) {η : ℝ}
    (hη : 0 < η) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) →
      ∀ (hS : Setting c k F d) (f₀ d₀ : ℕ) (X : Finset V), (X.card : ℝ) ≤ c * k ^ 2 →
      (∀ v ∉ X, forbDeg F v = f₀ ∧ d v = d₀) → (deletionScheme hS f₀ d₀).Samples η := by
  classical
  obtain ⟨N₀, h⟩ := lemma_7_10 hκ hκ1 hc η hη
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS f₀ d₀ X hX hXd P hP => ?_⟩
  have h1 : ((univ.filter fun v => forbDeg F v ≠ f₀ ∨ d v ≠ d₀).card : ℝ) ≤ c * (k : ℝ) ^ 2 := by
    refine (Nat.cast_le.2 (card_le_card fun v hv => ?_)).trans hX
    by_contra h2
    obtain ⟨h3, h4⟩ := hXd v h2
    rcases (mem_filter.1 hv).2 with h5 | h5
    exacts [h5 h3, h5 h4]
  have h2 := h hN k F d f₀ d₀ hR hS h1 P hP
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Seq3 k V)))
    fun ρ => Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ
  rw [card_univ] at h3
  have h4 : ((univ.filter fun ρ : Seq3 k V => Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ).card : ℝ) +
      (univ.filter fun ρ : Seq3 k V => ¬(Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ)).card =
      Fintype.card (Seq3 k V) := by exact_mod_cast h3
  have h5 : (1 - η) * Fintype.card (Seq3 k V) ≤
      ((univ.filter fun ρ : Seq3 k V => Admissible F f₀ d₀ P (pts ρ) ∧ GoodPair k F P ρ).card : ℝ) := by
    linarith
  refine h5.trans (le_of_eq ?_)
  congr!

/-! ### The inputs of Theorem 7.1 -/

/-- **What remains of `HostInputs`:** the conclusion of Proposition 5.7 for the scheme `deletionScheme`,
uniformly in `F`, `d` and the typical degrees. -/
def SchemeMoments (κ : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V],
    N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) →
      ∀ (hS : Setting c k F d) (f₀ d₀ : ℕ) (X : Finset V), (X.card : ℝ) ≤ c * k ^ 2 →
      (∀ v ∉ X, forbDeg F v = f₀ ∧ d v = d₀) → (deletionScheme hS f₀ d₀).Moments δ

/-- **`HostInputs` from the moments alone:** Lemmas 7.9 and 7.10 are supplied by the scheme. -/
theorem hostInputs {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hM : SchemeMoments κ) : HostInputs κ := by
  intro c hc
  refine ⟨c + 2, by linarith, fun η δ hη hδ => ?_⟩
  obtain ⟨N₁, h1⟩ := deletionScheme_samples hκ hκ1 hc hη
  obtain ⟨N₂, h2⟩ := hM c hc δ hδ
  refine ⟨max N₁ N₂, fun {V} _ _ hN k F d hR hS hnc _ => ?_⟩
  obtain ⟨f₀, d₀, X, hX, hXd⟩ := hnc
  exact ⟨deletionScheme hS f₀ d₀, h1 ((le_max_left _ _).trans hN) k F d hR hS f₀ d₀ X hX hXd,
    h2 ((le_max_right _ _).trans hN) k F d hR hS f₀ d₀ X hX hXd⟩

/-- **Theorem 7.1 from the moments alone.** -/
theorem hostLaw {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hM : SchemeMoments κ) : HostLaw κ :=
  theorem_7_1 hκ hκ1 (hostInputs hκ hκ1 hM)

end StsV4.Host.DeletionBridge

end
