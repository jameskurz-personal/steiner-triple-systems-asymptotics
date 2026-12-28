module

public import StsV4.Gap.Abstract
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic

/-!
# Irreducibility of the switching chain

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The irreducibility part of Proposition 5.8 of *The Asymptotic Number of Steiner Triple Systems*
(v5.0, Concept DOI 10.5281/zenodo.25651760).

* `Tuple F d`: the tuples of pairwise disjoint graphs with the degree lists `d i` that avoid `F`.
* `Switchable`, `IsSwitch`, `switchRate`: the switchings, each performed at rate one.
* `exists_far`, `exists_aux_edge`: the existence of auxiliary edges.
* `valid_conn`: a valid replacement is a composition of five switchings.
* `conn_of_good`: any two graphs of one class are connected. Instead of an induction over
  alternating closed trails with chords we use an induction on the number of blue edges, and the
  trails are given by the inductive predicate `Walk`.
* `exists_tuple`, `switch_reachable`, `irreducible_switchRate`: **Proposition 5.8**, nonemptiness and
  irreducibility, if every class has more than `40 D⁴` edges. Here `D` bounds the degrees of the union.
-/

@[expose] public section

namespace StsV4.Gap

open Finset

/-! ### Sets of edges -/

section Edges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of `E` at the point `v`. -/
def dg (E : Finset (Sym2 V)) (v : V) : ℕ := (E.filter fun e => v ∈ e).card

/-- `E` contains no loop. -/
def NoLoop (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬e.IsDiag

omit [Fintype V] [DecidableEq V] in
lemma NoLoop.ne {E : Finset (Sym2 V)} (h : NoLoop E) {a b : V} (hab : s(a, b) ∈ E) : a ≠ b :=
  fun h1 => h _ hab (Sym2.mk_isDiag_iff.2 h1)

omit [Fintype V] in
lemma dg_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) (v : V) : dg A v ≤ dg B v :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
lemma dg_union_le (A B : Finset (Sym2 V)) (v : V) : dg (A ∪ B) v ≤ dg A v + dg B v := by
  rw [dg, filter_union]; exact card_union_le _ _

omit [Fintype V] in
lemma dg_union {A B : Finset (Sym2 V)} (h : Disjoint A B) (v : V) :
    dg (A ∪ B) v = dg A v + dg B v := by
  rw [dg, filter_union]; exact card_union_of_disjoint (disjoint_filter_filter h)

omit [Fintype V] in
lemma dg_sdiff_add {A B : Finset (Sym2 V)} (h : B ⊆ A) (v : V) :
    dg (A \ B) v + dg B v = dg A v := by
  rw [← dg_union sdiff_disjoint, sdiff_union_of_subset h]

omit [Fintype V] in
@[simp] lemma dg_empty (v : V) : dg (∅ : Finset (Sym2 V)) v = 0 := by simp [dg]

omit [Fintype V] in
lemma dg_insert {E : Finset (Sym2 V)} {a b : V} (h : s(a, b) ∉ E) (hab : a ≠ b) (v : V) :
    dg (insert s(a, b) E) v = dg E v + (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  rw [dg, filter_insert]
  by_cases h1 : v = a
  · subst h1
    simp [hab, dg, card_insert_of_notMem, h]
  · by_cases h2 : v = b
    · subst h2
      simp [h1, dg, card_insert_of_notMem, h]
    · simp [h1, h2, dg]

omit [Fintype V] in
lemma dg_singleton {a b : V} (hab : a ≠ b) (v : V) :
    dg {s(a, b)} v = (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  have := dg_insert (E := ∅) (notMem_empty s(a, b)) hab v
  simpa using this

lemma card_mem_le (e : Sym2 V) : (univ.filter fun v => v ∈ e).card ≤ 2 := by
  induction e with
  | _ a b =>
    have : (univ.filter fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
    rw [this]; exact card_le_two

lemma sum_dg {E : Finset (Sym2 V)} (h : NoLoop E) : ∑ v, dg E v = 2 * E.card := by
  have h1 : ∀ e ∈ E, (univ.filter fun v => v ∈ e).card = 2 := by
    intro e he
    induction e with
    | _ a b =>
      have : (univ.filter fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
      rw [this, card_pair (h.ne he)]
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := E)
    (fun v e => v ∈ e)
  simp only [bipartiteAbove, bipartiteBelow] at h2
  simp only [dg]
  rw [h2, sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

lemma card_eq_of_dg {E E' : Finset (Sym2 V)} (h : NoLoop E) (h' : NoLoop E')
    (hd : ∀ v, dg E v = dg E' v) : E.card = E'.card := by
  have h1 := sum_dg h
  rw [sum_congr rfl fun v _ => hd v, sum_dg h'] at h1
  omega

lemma card_nbr_le (U : Finset (Sym2 V)) (p : V) : (univ.filter fun w => s(p, w) ∈ U).card ≤ dg U p := by
  refine card_le_card_of_injOn (fun w => s(p, w)) (fun w hw => ?_) (fun w _ w' _ h => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact ⟨hw, Sym2.mem_mk_left _ _⟩
  · exact Sym2.congr_right.1 h

/-- **Auxiliary edges.** If `E` has more than `|S| (D + 1) D` edges and `U ⊇ E` has maximum degree
`D`, then some edge `uv` of `E` is neither incident nor adjacent in `U` to a point of `S`. -/
lemma exists_far {E U : Finset (Sym2 V)} (hEU : E ⊆ U) {D : ℕ} (hD : ∀ v, dg U v ≤ D)
    (S : Finset V) (h : S.card * ((D + 1) * D) < E.card) :
    ∃ u v, s(u, v) ∈ E ∧ ∀ p ∈ S, p ≠ u ∧ p ≠ v ∧ s(p, u) ∉ U ∧ s(p, v) ∉ U := by
  set N := S.biUnion fun p => insert p (univ.filter fun w => s(p, w) ∈ U) with hN
  have hNc : N.card ≤ S.card * (D + 1) := card_biUnion_le_card_mul _ _ _ fun p _ =>
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_nbr_le U p).trans (hD p)))
  set X := N.biUnion fun w => E.filter fun e => w ∈ e with hX
  have hXc : X.card ≤ N.card * D :=
    card_biUnion_le_card_mul _ _ _ fun w _ => (dg_mono hEU w).trans (hD w)
  have h1 : X.card < E.card := by
    calc X.card ≤ S.card * (D + 1) * D := hXc.trans (Nat.mul_le_mul_right _ hNc)
      _ = S.card * ((D + 1) * D) := by ring
      _ < _ := h
  obtain ⟨e, he, heX⟩ := exists_mem_notMem_of_card_lt_card h1
  induction e with
  | _ u v =>
    have h2 : ∀ w ∈ N, w ∉ s(u, v) := fun w hw hwe =>
      heX (mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨he, hwe⟩⟩)
    refine ⟨u, v, he, fun p hp => ?_⟩
    have h3 : ∀ w, w = p ∨ s(p, w) ∈ U → w ∈ N := fun w hw =>
      mem_biUnion.2 ⟨p, hp, by simpa using hw⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact h2 _ (h3 _ (Or.inl rfl)) (Sym2.mem_mk_left _ _)
    · rintro rfl; exact h2 _ (h3 _ (Or.inl rfl)) (Sym2.mem_mk_right _ _)
    · intro h4; exact h2 _ (h3 _ (Or.inr h4)) (Sym2.mem_mk_left _ _)
    · intro h4; exact h2 _ (h3 _ (Or.inr h4)) (Sym2.mem_mk_right _ _)

/-! ### Replacements of two edges -/

/-- The replacement of the edges `ab, cd` by `ac, bd`. -/
def replE (E : Finset (Sym2 V)) (a b c d : V) : Finset (Sym2 V) :=
  (E \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)}

omit [Fintype V] in
lemma mem_replE {E : Finset (Sym2 V)} {a b c d : V} {e : Sym2 V} : e ∈ replE E a b c d ↔
    (e ∈ E ∧ e ≠ s(a, b) ∧ e ≠ s(c, d)) ∨ e = s(a, c) ∨ e = s(b, d) := by
  simp only [replE, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]

/-- The replacement of `ab, cd` by `ac, bd` gives a simple graph that avoids `O`. -/
structure Valid (O E : Finset (Sym2 V)) (a b c d : V) : Prop where
  ab : s(a, b) ∈ E
  cd : s(c, d) ∈ E
  hac : a ≠ c
  hbd : b ≠ d
  ac : s(a, c) ∉ E
  bd : s(b, d) ∉ E
  ac' : s(a, c) ∉ O
  bd' : s(b, d) ∉ O

/-- The four points `a, b, c, d` induce exactly the two edges `ab, cd` in the union `E ∪ O`. -/
structure Legal (O E : Finset (Sym2 V)) (a b c d : V) : Prop extends Valid O E a b c d where
  ad : s(a, d) ∉ E
  bc : s(b, c) ∉ E
  ad' : s(a, d) ∉ O
  bc' : s(b, c) ∉ O

/-- `E` is a simple graph with the degree list `d` that avoids `O`. -/
structure Good (O : Finset (Sym2 V)) (d : V → ℕ) (E : Finset (Sym2 V)) : Prop where
  loop : NoLoop E
  disj : Disjoint E O
  deg : ∀ v, dg E v = d v

/-- One switching in the class of `E`, where `O` is the union of the other graphs. -/
def Step (O E E' : Finset (Sym2 V)) : Prop :=
  ∃ a b c d, Legal O E a b c d ∧ E' = replE E a b c d

/-- Compositions of switchings. -/
abbrev Conn (O : Finset (Sym2 V)) : Finset (Sym2 V) → Finset (Sym2 V) → Prop :=
  Relation.ReflTransGen (Step O)

variable {O E E' : Finset (Sym2 V)} {d : V → ℕ} {D : ℕ}

omit [Fintype V] in
lemma Good.notMem (h : Good O d E) {e : Sym2 V} (he : e ∈ E) : e ∉ O := disjoint_left.1 h.disj he

omit [Fintype V] in
lemma Good.replE {a b c e : V} (h : Good O d E) (hv : Valid O E a b c e) :
    Good O d (replE E a b c e) := by
  have hab := h.loop.ne hv.ab
  have hce := h.loop.ne hv.cd
  have hbc : b ≠ c := fun h1 => hv.bd (h1 ▸ hv.cd)
  have hae : a ≠ e := fun h1 => hv.ac (by rw [h1, Sym2.eq_swap]; exact hv.cd)
  refine ⟨?_, ?_, fun v => ?_⟩
  · intro f hf
    rcases mem_replE.1 hf with h1 | rfl | rfl
    · exact h.loop f h1.1
    · simpa using hv.hac
    · simpa using hv.hbd
  · rw [disjoint_left]
    intro f hf
    rcases mem_replE.1 hf with h1 | rfl | rfl
    exacts [h.notMem h1.1, hv.ac', hv.bd']
  · have h1 : s(a, b) ∉ ({s(c, e)} : Finset (Sym2 V)) := by simp [hv.hac, hae]
    have h2 : s(a, c) ∉ ({s(b, e)} : Finset (Sym2 V)) := by simp [hab, hae]
    have h3 : ({s(a, b), s(c, e)} : Finset (Sym2 V)) ⊆ E := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      exacts [hv.ab, hv.cd]
    have h4 : Disjoint (E \ {s(a, b), s(c, e)}) ({s(a, c), s(b, e)} : Finset (Sym2 V)) := by
      rw [disjoint_left]
      intro f hf hf'
      simp only [mem_insert, mem_singleton] at hf'
      rcases hf' with rfl | rfl
      exacts [hv.ac (mem_sdiff.1 hf).1, hv.bd (mem_sdiff.1 hf).1]
    have h5 := dg_sdiff_add h3 v
    rw [Gap.replE, dg_union h4, dg_insert h2 hv.hac, dg_singleton hv.hbd, ← h.deg v]
    rw [dg_insert h1 hab, dg_singleton hce] at h5
    omega

omit [Fintype V] in
lemma Good.conn (h : Good O d E) (hc : Conn O E E') : Good O d E' := by
  induction hc with
  | refl => exact h
  | tail _ h1 ih =>
    obtain ⟨a, b, c, e, h2, rfl⟩ := h1
    exact ih.replE h2.toValid

omit [Fintype V] in
lemma Good.dg_le (h : Good O d E) (hD : ∀ v, d v + dg O v ≤ D) (v : V) : dg (E ∪ O) v ≤ D :=
  (dg_union_le _ _ v).trans (by rw [h.deg v]; exact hD v)

lemma Good.card_eq (h : Good O d E) (h' : Good O d E') : E.card = E'.card :=
  card_eq_of_dg h.loop h'.loop fun v => (h.deg v).trans (h'.deg v).symm

omit [Fintype V] [DecidableEq V] in
private lemma prop_five {A AB CE AC BE XY UV AX BY CU EV XU YV : Prop} (f1 : ¬AX) (f2 : ¬BY)
    (f3 : ¬CU) (f4 : ¬EV) (f5 : ¬XU) (f6 : ¬YV) (h1 : XY → A ∧ ¬AB ∧ ¬CE)
    (h2 : UV → A ∧ ¬AB ∧ ¬CE) :
    ((((((((((A ∧ ¬AB ∧ ¬XY) ∨ AX ∨ BY) ∧ ¬CE ∧ ¬UV) ∨ CU ∨ EV) ∧ ¬AX ∧ ¬CU) ∨ AC ∨ XU) ∧
      ¬BY ∧ ¬EV) ∨ BE ∨ YV) ∧ ¬XU ∧ ¬YV) ∨ XY ∨ UV) ↔ ((A ∧ ¬AB ∧ ¬CE) ∨ AC ∨ BE) := by
  simp only [f1, f2, f3, f4, f5, f6, not_false_eq_true, and_true, or_false]
  by_cases hA : A <;> by_cases h3 : XY <;> by_cases h4 : UV <;> by_cases h5 : AC <;>
    by_cases h6 : BE <;> simp_all

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
/-- **Every valid replacement is a composition of five switchings.** -/
lemma valid_conn (h : Good O d E) (hD : ∀ v, d v + dg O v ≤ D) (hr : 6 * ((D + 1) * D) < E.card)
    {a b c e : V} (hv : Valid O E a b c e) : Conn O E (replE E a b c e) := by
  have hU := h.dg_le hD
  obtain ⟨x, y, hxy, hx⟩ := exists_far (subset_union_left (s₂ := O)) hU {a, b, c, e} (by
    have h1 : ({a, b, c, e} : Finset V).card ≤ 4 := card_le_four
    have h2 := Nat.mul_le_mul_right ((D + 1) * D) h1
    omega)
  obtain ⟨u, v, huv, hu⟩ := exists_far (subset_union_left (s₂ := O)) hU {a, b, c, e, x, y} (by
    have h1 : ({a, b, c, e, x, y} : Finset V).card ≤ 6 := card_le_six
    have h2 := Nat.mul_le_mul_right ((D + 1) * D) h1
    omega)
  have hab := h.loop.ne hv.ab
  have hce := h.loop.ne hv.cd
  have hxy' := h.loop.ne hxy
  have huv' := h.loop.ne huv
  have hbc : b ≠ c := fun h1 => hv.bd (h1 ▸ hv.cd)
  have hae : a ≠ e := fun h1 => hv.ac (by rw [h1, Sym2.eq_swap]; exact hv.cd)
  have hac := hv.hac
  have hbe := hv.hbd
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_union, not_or] at hx hu
  obtain ⟨⟨ax, ay, ⟨axE, axO⟩, ayE, ayO⟩, ⟨bx, bY, ⟨bxE, bxO⟩, byE, byO⟩,
    ⟨cx, cy, ⟨cxE, cxO⟩, cyE, cyO⟩, ex, ey, ⟨exE, exO⟩, eyE, eyO⟩ := hx
  obtain ⟨⟨au, av, ⟨auE, auO⟩, avE, avO⟩, ⟨bu, bv, ⟨buE, buO⟩, bvE, bvO⟩,
    ⟨cu, cv, ⟨cuE, cuO⟩, cvE, cvO⟩, ⟨eu, ev, ⟨euE, euO⟩, evE, evO⟩,
    ⟨xu, xv, ⟨xuE, xuO⟩, xvE, xvO⟩, yu, yv, ⟨yuE, yuO⟩, yvE, yvO⟩ := hu
  have xyO := h.notMem hxy
  have uvO := h.notMem huv
  have s1 : ∀ {p q : V} {A : Finset (Sym2 V)}, s(p, q) ∉ A → s(q, p) ∉ A := fun {p q A} h1 => by
    rwa [Sym2.eq_swap]
  have l1 : Legal O E a b x y := ⟨⟨hv.ab, hxy, ax, bY, axE, byE, axO, byO⟩, ayE, bxE, ayO, bxO⟩
  have l2 : Legal O (replE E a b x y) c e u v := by
    refine ⟨⟨?_, ?_, cu, ev, ?_, ?_, cuO, evO⟩, ?_, ?_, cvO, euO⟩ <;>
      simp [mem_replE, Sym2.eq_iff, *, Ne.symm, hac.symm, hbc.symm, hbe.symm, hae.symm, xu.symm,
        yu.symm, xv.symm, yv.symm, au.symm, bu.symm, av.symm, bv.symm, hv.cd]
  have l3 : Legal O (replE (replE E a b x y) c e u v) a x c u := by
    refine ⟨⟨?_, ?_, hac, xu, ?_, ?_, hv.ac', xuO⟩, ?_, ?_, auO, s1 cxO⟩ <;>
      simp [mem_replE, Sym2.eq_iff, *, hac.symm, hbc.symm, hbe.symm, hae.symm, xu.symm,
        yu.symm, xv.symm, yv.symm, au.symm, bu.symm, av.symm, bv.symm, cu.symm, cv.symm, eu.symm,
        ev.symm, ax.symm, ay.symm, bx.symm, bY.symm, cx.symm, cy.symm, ex.symm, ey.symm, hv.ac,
        s1 cxE]
  have l4 : Legal O (replE (replE (replE E a b x y) c e u v) a x c u) b y e v := by
    refine ⟨⟨?_, ?_, hbe, yv, ?_, ?_, hv.bd', yvO⟩, ?_, ?_, bvO, s1 eyO⟩ <;>
      simp [mem_replE, Sym2.eq_iff, *, hac.symm, hbc.symm, hbe.symm, hae.symm, xu.symm, hab.symm,
        yu.symm, xv.symm, yv.symm, au.symm, bu.symm, av.symm, bv.symm, cu.symm, cv.symm, eu.symm,
        ev.symm, ax.symm, ay.symm, bx.symm, bY.symm, cx.symm, cy.symm, ex.symm, ey.symm, hv.bd,
        s1 eyE, hxy'.symm, huv'.symm, hce.symm]
  have l5 : Legal O (replE (replE (replE (replE E a b x y) c e u v) a x c u) b y e v) x u y v := by
    refine ⟨⟨?_, ?_, hxy', huv', ?_, ?_, xyO, uvO⟩, ?_, ?_, xvO, s1 yuO⟩ <;>
      simp [mem_replE, Sym2.eq_iff, *, hac.symm, hbc.symm, hbe.symm, hae.symm, xu.symm, hab.symm,
        yu.symm, xv.symm, yv.symm, au.symm, bu.symm, av.symm, bv.symm, cu.symm, cv.symm, eu.symm,
        ev.symm, ax.symm, ay.symm, bx.symm, bY.symm, cx.symm, cy.symm, ex.symm, ey.symm, hv.bd,
        s1 yuE, hxy'.symm, huv'.symm, hce.symm]
  have hfin : replE (replE (replE (replE (replE E a b x y) c e u v) a x c u) b y e v) x u y v =
      replE E a b c e := by
    ext f
    simp only [mem_replE]
    by_cases f1 : f = s(a, x)
    · subst f1; simp [axE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    by_cases f2 : f = s(b, y)
    · subst f2; simp [byE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    by_cases f3 : f = s(c, u)
    · subst f3; simp [cuE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    by_cases f4 : f = s(e, v)
    · subst f4; simp [evE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    by_cases f5 : f = s(x, u)
    · subst f5; simp [xuE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    by_cases f6 : f = s(y, v)
    · subst f6; simp [yvE, ax, bx, cx, ex, ay, bY, cy, ey, au, bu, cu, eu, av, bv, cv, ev, xu, xv,
        yu, yv, hab, hbc, hac, hae, hbe, hce, hxy', huv', ax.symm, bx.symm, cx.symm, ex.symm,
        ay.symm, bY.symm, cy.symm, ey.symm, au.symm, bu.symm, cu.symm, eu.symm, av.symm, bv.symm,
        cv.symm, ev.symm, xu.symm, xv.symm, yu.symm, yv.symm, hab.symm, hbc.symm, hac.symm,
        hae.symm, hbe.symm, hce.symm, hxy'.symm, huv'.symm]
    refine prop_five f1 f2 f3 f4 f5 f6 ?_ ?_
    · rintro rfl; exact ⟨hxy, by simp [ax.symm, bx.symm], by simp [cx.symm, ex.symm]⟩
    · rintro rfl; exact ⟨huv, by simp [au.symm, bu.symm], by simp [cu.symm, eu.symm]⟩
  rw [← hfin]
  exact ((((Relation.ReflTransGen.single ⟨_, _, _, _, l1, rfl⟩).tail ⟨_, _, _, _, l2, rfl⟩).tail
    ⟨_, _, _, _, l3, rfl⟩).tail ⟨_, _, _, _, l4, rfl⟩).tail ⟨_, _, _, _, l5, rfl⟩

/-! ### Alternating trails -/

/-- An alternating trail with the red edges `R` (from `E \ E'`) and the blue edges `B`
(from `E' \ E`) that starts at `p₀` with a red edge and ends at `p` with a red edge. -/
inductive Walk (E E' : Finset (Sym2 V)) (p₀ : V) :
    Finset (Sym2 V) → Finset (Sym2 V) → V → Prop
  | start {p : V} (h : s(p₀, p) ∈ E \ E') : Walk E E' p₀ {s(p₀, p)} ∅ p
  | step {R B : Finset (Sym2 V)} {p q p' : V} (h : Walk E E' p₀ R B p)
      (hb : s(p, q) ∈ (E' \ E) \ B) (hr : s(q, p') ∈ (E \ E') \ R) :
      Walk E E' p₀ (insert s(q, p') R) (insert s(p, q) B) p'

namespace Walk

variable {p₀ p : V} {R B : Finset (Sym2 V)}

omit [Fintype V] in
lemma sub (h : Walk E E' p₀ R B p) : R ⊆ E \ E' ∧ B ⊆ E' \ E := by
  induction h with
  | start h => exact ⟨singleton_subset_iff.2 h, empty_subset _⟩
  | step h hb hr ih =>
    exact ⟨insert_subset (mem_sdiff.1 hr).1 ih.1, insert_subset (mem_sdiff.1 hb).1 ih.2⟩

omit [Fintype V] in
lemma bal (h : Walk E E' p₀ R B p) (hE : NoLoop E) (hE' : NoLoop E') (z : V) :
    dg R z = dg B z + (if z = p₀ then 1 else 0) + if z = p then 1 else 0 := by
  induction h with
  | start h => rw [dg_singleton (hE.ne (mem_sdiff.1 h).1)]; simp
  | step h hb hr ih =>
    rw [mem_sdiff, mem_sdiff] at hb hr
    rw [dg_insert hr.2 (hE.ne hr.1.1), dg_insert hb.2 (hE'.ne hb.1.1), ih]
    omega

omit [Fintype V] in
lemma card (h : Walk E E' p₀ R B p) : R.card = B.card + 1 := by
  induction h with
  | start h => simp
  | step h hb hr ih =>
    rw [card_insert_of_notMem (mem_sdiff.1 hr).2, card_insert_of_notMem (mem_sdiff.1 hb).2, ih]

/-- The points of the trail are the end points of the red edges. -/
def On (R : Finset (Sym2 V)) (w : V) : Prop := ∃ e ∈ R, w ∈ e

omit [Fintype V] in
lemma on (h : Walk E E' p₀ R B p) : On R p₀ ∧ On R p ∧ ∀ e ∈ B, ∀ w ∈ e, On R w := by
  induction h with
  | start h => exact ⟨⟨_, mem_singleton_self _, by simp⟩, ⟨_, mem_singleton_self _, by simp⟩, by simp⟩
  | @step R B p q p' h hb hr ih =>
    have hm : ∀ {w}, On R w → On (insert s(q, p') R) w := fun ⟨e, he, hw⟩ =>
      ⟨e, mem_insert_of_mem he, hw⟩
    have hq : On (insert s(q, p') R) q := ⟨_, mem_insert_self _ _, by simp⟩
    refine ⟨hm ih.1, ⟨_, mem_insert_self _ _, by simp⟩, fun e he w hw => ?_⟩
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hw with rfl | rfl
      exacts [hm ih.2.1, hq]
    · exact hm (ih.2.2 e he w hw)

omit [Fintype V] in
lemma exists_edge {A C : Finset (Sym2 V)} (hC : C ⊆ A) {z : V} (h : dg C z < dg A z) :
    ∃ q, s(z, q) ∈ A \ C := by
  have h1 : 0 < dg (A \ C) z := by have := dg_sdiff_add hC z; omega
  obtain ⟨e, he⟩ := card_pos.1 h1
  obtain ⟨he, hz⟩ := mem_filter.1 he
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hz
  exact ⟨q, he⟩

omit [Fintype V] in
lemma dg_red_eq (hd : ∀ v, dg E v = dg E' v) (v : V) : dg (E \ E') v = dg (E' \ E) v := by
  have h1 := dg_sdiff_add (inter_subset_left (s₁ := E) (s₂ := E')) v
  have h2 := dg_sdiff_add (inter_subset_left (s₁ := E') (s₂ := E)) v
  rw [sdiff_inter_self_left] at h1 h2
  rw [inter_comm] at h2
  have := hd v
  omega

omit [Fintype V] in
/-- A trail can be continued. The blue edge either returns to `p₀`, or a red edge follows. -/
lemma next (h : Walk E E' p₀ R B p) (hE : NoLoop E) (hE' : NoLoop E')
    (hd : ∀ v, dg E v = dg E' v) :
    ∃ q, s(p, q) ∈ (E' \ E) \ B ∧ (q = p₀ ∨ ∃ p', s(q, p') ∈ (E \ E') \ R) := by
  have h1 := h.bal hE hE'
  have h2 := dg_red_eq hd
  obtain ⟨hR, hB⟩ := h.sub
  obtain ⟨q, hq⟩ := exists_edge hB (z := p) (by
    have h3 := dg_mono hR p
    have h4 := h1 p
    rw [h2] at h3
    simp only [ite_true] at h4
    omega)
  refine ⟨q, hq, or_iff_not_imp_left.2 fun hq0 => exists_edge hR ?_⟩
  obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
  have hpq : p ≠ q := hE'.ne (mem_sdiff.1 hq1).1
  have h3 := dg_mono (insert_subset hq1 hB) q
  rw [dg_insert hq2 hpq, ← h2] at h3
  have h4 := h1 q
  simp only [hq0, hpq.symm, ite_false, ite_true] at h3 h4
  omega

omit [Fintype V] in
/-- Every trail can be continued to a closed one. -/
lemma exists_close (hE : NoLoop E) (hE' : NoLoop E') (hd : ∀ v, dg E v = dg E' v) :
    ∀ (n : ℕ) {R B : Finset (Sym2 V)} {p : V}, Walk E E' p₀ R B p → (E \ E').card ≤ n + R.card →
      ∃ R B p, Walk E E' p₀ R B p ∧ s(p, p₀) ∈ (E' \ E) \ B := by
  intro n
  induction n with
  | zero =>
    intro R B p h hn
    obtain ⟨q, hq, rfl | ⟨p', hp'⟩⟩ := h.next hE hE' hd
    · exact ⟨R, B, p, h, hq⟩
    · have h1 := card_le_card (h.step hq hp').sub.1
      rw [card_insert_of_notMem (mem_sdiff.1 hp').2] at h1
      omega
  | succ n ih =>
    intro R B p h hn
    obtain ⟨q, hq, rfl | ⟨p', hp'⟩⟩ := h.next hE hE' hd
    · exact ⟨R, B, p, h, hq⟩
    · refine ih (h.step hq hp') ?_
      rw [card_insert_of_notMem (mem_sdiff.1 hp').2]
      omega

omit [Fintype V] in
/-- **A chord** gives a graph of the class strictly between `E` and `E'`. -/
lemma chord (h : Walk E E' p₀ R B p) (hE : Good O d E) (hE' : Good O d E') (hB : B.Nonempty)
    (hp : p₀ ≠ p) (h1 : s(p₀, p) ∉ E) (h2 : s(p₀, p) ∉ E') (h3 : s(p₀, p) ∉ O) :
    ∃ E₁, Good O d E₁ ∧ (E₁ \ E).card < (E' \ E).card ∧ (E' \ E₁).card < (E' \ E).card := by
  have hd : ∀ v, dg E v = dg E' v := fun v => (hE.deg v).trans (hE'.deg v).symm
  obtain ⟨hRs, hBs⟩ := h.sub
  have hRE : R ⊆ E := fun e he => (mem_sdiff.1 (hRs he)).1
  have hBE' : B ⊆ E' := fun e he => (mem_sdiff.1 (hBs he)).1
  have hBE : ∀ e ∈ B, e ∉ E := fun e he => (mem_sdiff.1 (hBs he)).2
  have hdis : Disjoint (E \ R) B := disjoint_left.2 fun e he heB => hBE e heB (mem_sdiff.1 he).1
  have hc : s(p₀, p) ∉ (E \ R) ∪ B := by
    rw [mem_union, not_or]
    exact ⟨fun h4 => h1 (mem_sdiff.1 h4).1, fun h4 => h2 (hBE' h4)⟩
  refine ⟨insert s(p₀, p) ((E \ R) ∪ B), ⟨?_, ?_, fun v => ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · simpa using hp
    · rcases mem_union.1 he with he | he
      exacts [hE.loop e (mem_sdiff.1 he).1, hE'.loop e (hBE' he)]
  · rw [disjoint_left]
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact h3
    · rcases mem_union.1 he with he | he
      exacts [hE.notMem (mem_sdiff.1 he).1, hE'.notMem (hBE' he)]
  · rw [dg_insert hc hp, dg_union hdis, ← hE.deg v]
    have h4 := dg_sdiff_add hRE v
    have h5 := h.bal hE.loop hE'.loop v
    omega
  · -- two further blue edges
    obtain ⟨q, hq, rfl | ⟨p', hp'⟩⟩ := h.next hE.loop hE'.loop hd
    · exact absurd (by rw [Sym2.eq_swap]; exact (mem_sdiff.1 (mem_sdiff.1 hq).1).1) h2
    have h4 := h.step hq hp'
    obtain ⟨q', hq', -⟩ := h4.next hE.loop hE'.loop hd
    have h5 := card_le_card (insert_subset (mem_sdiff.1 hq').1 h4.sub.2)
    rw [card_insert_of_notMem (mem_sdiff.1 hq').2, card_insert_of_notMem (mem_sdiff.1 hq).2] at h5
    have h6 : insert s(p₀, p) ((E \ R) ∪ B) \ E ⊆ insert s(p₀, p) B := by
      intro e he
      simp only [mem_sdiff, mem_insert, mem_union] at he ⊢
      tauto
    have h7 := (card_le_card h6).trans (card_insert_le _ _)
    omega
  · refine card_lt_card ⟨fun e he => ?_, fun h4 => ?_⟩
    · simp only [mem_sdiff, mem_insert, mem_union, not_or, not_and, not_not] at he ⊢
      refine ⟨he.1, fun heE => ?_⟩
      exact (mem_sdiff.1 (hRs (he.2.2.1 heE))).2 he.1
    · obtain ⟨e, he⟩ := hB
      have h5 := h4 (hBs he)
      simp only [mem_sdiff, mem_insert, mem_union, not_or] at h5
      exact h5.2.2.2 he

omit [Fintype V] [DecidableEq V] in
private lemma prop_open {U W' P Q A W T X B : Prop} (n3 : P → ¬A) (n4 : P → ¬B) (n5 : Q → ¬B)
    (n6 : U → ¬P) (n7 : U → ¬Q) : (U ∨ W' ∨ (A ∧ ¬W ∧ ¬Q ∧ ¬T) ∨ X ∨ B) ↔
      ((U ∨ P ∨ (A ∧ ¬W ∧ ¬T) ∨ B) ∧ ¬P ∧ ¬Q) ∨ X ∨ W' := by tauto

omit [Fintype V] [DecidableEq V] in
private lemma prop_closed {Z P A W T X B : Prop} (n1 : W → A) (n2 : W → ¬T) (n3 : P → ¬A)
    (n4 : P → ¬B) (n5 : Z → ¬A) (n6 : Z → ¬B) : ((A ∧ ¬T) ∨ X ∨ B) ↔
      ((Z ∨ P ∨ (A ∧ ¬W ∧ ¬T) ∨ B) ∧ ¬P ∧ ¬Z) ∨ X ∨ W := by tauto

/-- The graph with the open trail: `uv` and the red edges are deleted, and the blue edges and
`u p₀`, `v p` are inserted. -/
def opened (E R B : Finset (Sym2 V)) (u v p₀ p : V) : Finset (Sym2 V) :=
  insert s(u, p₀) (insert s(v, p) ((E \ insert s(u, v) R) ∪ B))

omit [Fintype V] in
lemma mem_opened {u v : V} {e : Sym2 V} : e ∈ opened E R B u v p₀ p ↔
    e = s(u, p₀) ∨ e = s(v, p) ∨ (e ∈ E ∧ e ≠ s(u, v) ∧ e ∉ R) ∨ e ∈ B := by
  simp [opened]

/-- The edge `uv` is far from the points of the trail. -/
def Far (O E R : Finset (Sym2 V)) (u v : V) : Prop := ∀ w, On R w →
  w ≠ u ∧ w ≠ v ∧ (s(w, u) ∉ E ∧ s(w, u) ∉ O) ∧ s(w, v) ∉ E ∧ s(w, v) ∉ O

/-- **The trail can be opened** with the help of one auxiliary edge `uv`. -/
lemma conn_opened (h : Walk E E' p₀ R B p) (hE : Good O d E) (hE' : Good O d E')
    (hD : ∀ v, d v + dg O v ≤ D) (hr : 6 * ((D + 1) * D) < E.card) {u v : V} (huv : s(u, v) ∈ E)
    (hf : Far O E R u v) : Conn O E (opened E R B u v p₀ p) := by
  have huv' := hE.loop.ne huv
  induction h with
  | @start p h =>
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    have hp := hE.loop.ne h1
    obtain ⟨a1, a2, ⟨a3, a4⟩, a5, a6⟩ := hf p₀ ⟨_, mem_singleton_self _, by simp⟩
    obtain ⟨b1, b2, ⟨b3, b4⟩, b5, b6⟩ := hf p ⟨_, mem_singleton_self _, by simp⟩
    have h3 : Valid O E u v p₀ p := by
      refine ⟨huv, h1, a1.symm, b2.symm, ?_, ?_, ?_, ?_⟩ <;> rwa [Sym2.eq_swap]
    have h4 := valid_conn hE hD hr h3
    have h5 : opened E {s(p₀, p)} ∅ u v p₀ p = replE E u v p₀ p := by
      ext e
      rw [mem_opened, mem_replE]
      simp only [mem_singleton, notMem_empty]
      tauto
    rwa [h5]
  | @step R B p q p' h hb hr' ih =>
    have hm : ∀ {w}, On R w → On (insert s(q, p') R) w := fun ⟨e, he, hw⟩ =>
      ⟨e, mem_insert_of_mem he, hw⟩
    have h0 := ih fun w hw => hf w (hm hw)
    refine h0.trans ?_
    obtain ⟨on0, on1, onB⟩ := h.on
    obtain ⟨⟨b1, b2⟩, b3⟩ := by simpa only [mem_sdiff] using hb
    obtain ⟨⟨r1, r2⟩, r3⟩ := by simpa only [mem_sdiff] using hr'
    obtain ⟨a1, a2, ⟨a3, a4⟩, a5, a6⟩ := hf p₀ (hm on0)
    obtain ⟨c1, c2, ⟨c3, c4⟩, c5, c6⟩ := hf p (hm on1)
    obtain ⟨d1, d2, ⟨d3, d4⟩, d5, d6⟩ := hf q ⟨_, mem_insert_self _ _, by simp⟩
    obtain ⟨e1, e2, ⟨e3, e4⟩, e5, e6⟩ := hf p' ⟨_, mem_insert_self _ _, by simp⟩
    have hvB : ∀ w, s(w, v) ∉ B := fun w hw =>
      (hf v (hm (onB _ hw v (by simp)))).2.1 rfl
    have hpq := hE'.loop.ne b1
    have hqp := hE.loop.ne r1
    have hpp : p' ≠ p := by
      rintro rfl
      exact b2 (by rw [Sym2.eq_swap]; exact r1)
    have hBE : s(q, p') ∉ B := fun h1 => (mem_sdiff.1 (h.sub.2 h1)).2 r1
    have h3 : Valid O (opened E R B u v p₀ p) p v q p' := by
      refine ⟨?_, ?_, hpq, e2.symm, ?_, ?_, hE'.notMem b1, ?_⟩
      · rw [mem_opened, Sym2.eq_swap]; simp
      · rw [mem_opened]
        refine Or.inr (Or.inr (Or.inl ⟨r1, ?_, r3⟩))
        simp [d1, d2]
      · rw [mem_opened]
        simp [c1, d1, c2, d2, b2, b3]
      · rw [mem_opened, Sym2.eq_swap]
        simp [e1, e2, e5, hvB, hpp, huv'.symm, Ne.symm a2]
      · rwa [Sym2.eq_swap]
    have h4 := valid_conn (hE.conn h0) hD (by rwa [← hE.card_eq (hE.conn h0)]) h3
    have h5 : opened E (insert s(q, p') R) (insert s(p, q) B) u v p₀ p' =
        replE (opened E R B u v p₀ p) p v q p' := by
      ext e
      rw [mem_opened, mem_replE, mem_opened]
      simp only [mem_insert, not_or]
      have n1 : s(u, p₀) ≠ s(p, v) := by simp [Ne.symm c1, huv']
      have n2 : s(u, p₀) ≠ s(q, p') := by simp [Ne.symm d1, Ne.symm e1]
      have n3 : e = s(p, v) → e ∉ E := fun h => h ▸ c5
      have n4 : e = s(p, v) → e ∉ B := fun h => h ▸ hvB p
      have n5 : e = s(q, p') → e ∉ B := fun h => h ▸ hBE
      have n6 : e = s(u, p₀) → e ≠ s(p, v) := fun h => h ▸ n1
      have n7 : e = s(u, p₀) → e ≠ s(q, p') := fun h => h ▸ n2
      have n8 : s(v, p) = s(p, v) := Sym2.eq_swap
      rw [n8]
      exact prop_open n3 n4 n5 n6 n7
    rwa [h5]

/-- **A closed alternating trail can be flipped** with the help of one auxiliary edge. -/
lemma conn_closed (h : Walk E E' p₀ R B p) (hcl : s(p, p₀) ∈ (E' \ E) \ B) (hE : Good O d E)
    (hE' : Good O d E') (hD : ∀ v, d v + dg O v ≤ D) (hr : 6 * ((D + 1) * D) < E.card) {u v : V}
    (huv : s(u, v) ∈ E) (hf : Far O E R u v) : Conn O E ((E \ R) ∪ insert s(p, p₀) B) := by
  have huv' := hE.loop.ne huv
  have h0 := h.conn_opened hE hE' hD hr huv hf
  refine h0.trans ?_
  obtain ⟨on0, on1, onB⟩ := h.on
  obtain ⟨⟨b1, b2⟩, b3⟩ := by simpa only [mem_sdiff] using hcl
  obtain ⟨a1, a2, ⟨a3, a4⟩, a5, a6⟩ := hf p₀ on0
  obtain ⟨c1, c2, ⟨c3, c4⟩, c5, c6⟩ := hf p on1
  have hvB : ∀ w, s(w, v) ∉ B := fun w hw => (hf v (onB _ hw v (by simp))).2.1 rfl
  have huB : ∀ w, s(w, u) ∉ B := fun w hw => (hf u (onB _ hw u (by simp))).1 rfl
  have hR : s(u, v) ∉ R := fun h1 => (hf u ⟨_, h1, by simp⟩).1 rfl
  have h3 : Valid O (opened E R B u v p₀ p) p v p₀ u := by
    refine ⟨?_, ?_, hE'.loop.ne b1, huv'.symm, ?_, ?_, hE'.notMem b1, ?_⟩
    · rw [mem_opened, Sym2.eq_swap]; simp
    · rw [mem_opened, Sym2.eq_swap]; simp
    · rw [mem_opened]
      simp [c1, c2, a1, a2, b2, b3]
    · rw [mem_opened]
      simp [huB, huv', huv'.symm, Ne.symm a1, Ne.symm a2, Ne.symm c1, Ne.symm c2]
    · rw [Sym2.eq_swap]; exact hE.notMem huv
  have h4 := valid_conn (hE.conn h0) hD (by rwa [← hE.card_eq (hE.conn h0)]) h3
  have h5 : (E \ R) ∪ insert s(p, p₀) B = replE (opened E R B u v p₀ p) p v p₀ u := by
    ext e
    rw [mem_replE, mem_opened]
    simp only [mem_union, mem_sdiff, mem_insert]
    have n1 : e = s(u, v) → e ∈ E := fun h => h ▸ huv
    have n2 : e = s(u, v) → e ∉ R := fun h => h ▸ hR
    have n3 : e = s(p, v) → e ∉ E := fun h => h ▸ c5
    have n4 : e = s(p, v) → e ∉ B := fun h => h ▸ hvB p
    have n5 : e = s(p₀, u) → e ∉ E := fun h => h ▸ a3
    have n6 : e = s(p₀, u) → e ∉ B := fun h => h ▸ huB p₀
    have n8 : s(v, p) = s(p, v) := Sym2.eq_swap
    have n9 : s(u, p₀) = s(p₀, u) := Sym2.eq_swap
    have n10 : s(v, u) = s(u, v) := Sym2.eq_swap
    rw [n8, n9, n10]
    exact prop_closed n1 n2 n3 n4 n5 n6
  rwa [h5]

/-- If there is no chord, the trail has at most `(2 D + 1) D` red edges. -/
lemma card_le (hE : Good O d E) (hE' : Good O d E') (hD : ∀ v, d v + dg O v ≤ D)
    (hno : ∀ R B p, Walk E E' p₀ R B p → B.Nonempty →
      p₀ = p ∨ s(p₀, p) ∈ E ∨ s(p₀, p) ∈ E' ∨ s(p₀, p) ∈ O)
    (h : Walk E E' p₀ R B p) : R.card ≤ (2 * D + 1) * D := by
  set A := insert p₀ (univ.filter fun w => s(p₀, w) ∈ (E ∪ O) ∪ E') with hA
  have hAc : A.card ≤ 2 * D + 1 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_nbr_le _ p₀).trans ?_))
    have h1 := dg_union_le (E ∪ O) E' p₀
    have h2 := hE.dg_le hD p₀
    have h3 := hE'.deg p₀
    have h4 := hD p₀
    omega
  have h1 : ∀ {R B p}, Walk E E' p₀ R B p → ∀ e ∈ R, ∃ w ∈ A, w ∈ e := by
    intro R B p h
    induction h with
    | start h => intro e he; rw [mem_singleton.1 he]; exact ⟨p₀, mem_insert_self _ _, by simp⟩
    | @step R B p q p' h hb hr ih =>
      intro e he
      rcases mem_insert.1 he with rfl | he
      · refine ⟨p', ?_, by simp⟩
        rcases hno _ _ _ (h.step hb hr) (insert_nonempty _ _) with h2 | h2 | h2 | h2
        · exact h2 ▸ mem_insert_self _ _
        all_goals exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, by simp [h2]⟩)
      · exact ih e he
  have h2 : R ⊆ A.biUnion fun w => E.filter fun e => w ∈ e := by
    intro e he
    obtain ⟨w, hw, hwe⟩ := h1 h e he
    exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨(mem_sdiff.1 (h.sub.1 he)).1, hwe⟩⟩
  refine (card_le_card h2).trans ((card_biUnion_le_card_mul _ _ D fun w _ => ?_).trans
    (Nat.mul_le_mul_right _ hAc))
  have h3 := hE.deg w
  have h4 := hD w
  change dg E w ≤ D
  omega

end Walk

open Walk in
/-- **One class.** Any two graphs of the class are connected by switchings. The proof is an induction
on the number of blue edges. -/
theorem conn_of_good (hD : ∀ v, d v + dg O v ≤ D) : ∀ (n : ℕ) {E E' : Finset (Sym2 V)},
    Good O d E → Good O d E' → 40 * D ^ 4 < E.card → (E' \ E).card ≤ n → Conn O E E' := by
  intro n
  induction n with
  | zero =>
    intro E E' hE hE' _ hn
    have h1 : E' ⊆ E := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 hn))
    rw [eq_of_subset_of_card_le h1 (hE.card_eq hE').le]
  | succ n ih =>
    intro E E' hE hE' hr hn
    have hd : ∀ v, dg E v = dg E' v := fun v => (hE.deg v).trans (hE'.deg v).symm
    by_cases hEE : E = E'
    · rw [hEE]
    have hD1 : 1 ≤ D := by
      obtain ⟨e, he⟩ := card_pos.1 (Nat.pos_of_ne_zero (by omega : E.card ≠ 0))
      induction e with
      | _ a b =>
        have h1 : 0 < dg E a := card_pos.2 ⟨_, mem_filter.2 ⟨he, by simp⟩⟩
        have h2 := hE.deg a
        have h3 := hD a
        omega
    have hD2 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD1 (by norm_num)
    have hD3 : D ^ 3 ≤ D ^ 4 := Nat.pow_le_pow_right hD1 (by norm_num)
    have hD4 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
    have hr6 : 6 * ((D + 1) * D) < E.card := by
      have h1 : 6 * ((D + 1) * D) = 6 * D ^ 2 + 6 * D := by ring
      omega
    obtain ⟨p₀, p₁, h01⟩ : ∃ p₀ p₁, s(p₀, p₁) ∈ E \ E' := by
      have h1 : (E \ E').Nonempty := by
        by_contra h1
        rw [not_nonempty_iff_eq_empty] at h1
        exact hEE (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 h1) (hE.card_eq hE').ge)
      obtain ⟨e, he⟩ := h1
      induction e with
      | _ a b => exact ⟨a, b, he⟩
    by_cases hno : ∀ R B p, Walk E E' p₀ R B p → B.Nonempty →
        p₀ = p ∨ s(p₀, p) ∈ E ∨ s(p₀, p) ∈ E' ∨ s(p₀, p) ∈ O
    · obtain ⟨R, B, p, hw, hcl⟩ := exists_close hE.loop hE'.loop hd (E \ E').card (Walk.start h01)
        (Nat.le_add_right _ _)
      have hRc := Walk.card_le hE hE' hD hno hw
      set S := R.biUnion fun e => univ.filter fun w => w ∈ e with hS
      have hSc : S.card ≤ R.card * 2 := card_biUnion_le_card_mul _ _ _ fun e _ => card_mem_le e
      obtain ⟨u, v, huv, hfar⟩ := exists_far (subset_union_left (s₂ := O)) (hE.dg_le hD) S (by
        have h1 : S.card * ((D + 1) * D) ≤ (2 * D + 1) * D * 2 * ((D + 1) * D) :=
          Nat.mul_le_mul_right _ (hSc.trans (Nat.mul_le_mul_right _ hRc))
        have h2 : (2 * D + 1) * D * 2 * ((D + 1) * D) = 4 * D ^ 4 + 6 * D ^ 3 + 2 * D ^ 2 := by ring
        omega)
      have hfar' : Far O E R u v := by
        rintro w ⟨e, he, hwe⟩
        have h1 := hfar w (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, hwe⟩⟩)
        simpa only [mem_union, not_or] using h1
      have h1 := hw.conn_closed hcl hE hE' hD hr6 huv hfar'
      have hG := hE.conn h1
      refine h1.trans (ih hG hE' (by rwa [← hE.card_eq hG]) ?_)
      have h2 : (E' \ ((E \ R) ∪ insert s(p, p₀) B)).card < (E' \ E).card := by
        refine card_lt_card ⟨fun e he => ?_, fun h4 => ?_⟩
        · simp only [mem_sdiff, mem_insert, mem_union, not_or, not_and, not_not] at he ⊢
          exact ⟨he.1, fun heE => (mem_sdiff.1 (hw.sub.1 (he.2.1 heE))).2 he.1⟩
        · have h5 := h4 (mem_sdiff.1 hcl).1
          simp at h5
      omega
    · push Not at hno
      obtain ⟨R, B, p, hw, hB, h1, h2, h3, h4⟩ := hno
      obtain ⟨E₁, hG, h5, h6⟩ := hw.chord hE hE' hB h1 h2 h3 h4
      exact (ih hE hG hr (by omega)).trans (ih hG hE' (by rwa [← hE.card_eq hG]) (by omega))

/-- **Removing forbidden edges.** A class with many edges contains a graph that avoids `H`. -/
lemma exists_avoiding (H : Finset (Sym2 V)) (hD : ∀ v, d v + dg H v ≤ D) :
    ∀ (n : ℕ) {E : Finset (Sym2 V)}, NoLoop E → (∀ v, dg E v = d v) →
      2 * ((D + 1) * D) < E.card → (E ∩ H).card ≤ n → ∃ E₁, Good H d E₁ := by
  intro n
  induction n with
  | zero =>
    intro E hE hd _ hn
    exact ⟨E, hE, disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (Nat.le_zero.1 hn)), hd⟩
  | succ n ih =>
    intro E hE hd hr hn
    rcases (E ∩ H).eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · exact ⟨E, hE, disjoint_iff_inter_eq_empty.2 h0, hd⟩
    induction e with
    | _ a b =>
      obtain ⟨habE, habH⟩ := mem_inter.1 he
      obtain ⟨c, e, hce, hf⟩ := exists_far (subset_union_left (s₂ := H)) (D := D)
        (fun v => (dg_union_le _ _ v).trans (by rw [hd v]; exact hD v)) {a, b}
        ((Nat.mul_le_mul_right _ card_le_two).trans_lt hr)
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_union, not_or] at hf
      obtain ⟨⟨a1, a2, ⟨a3, a4⟩, a5, a6⟩, b1, b2, ⟨b3, b4⟩, b5, b6⟩ := hf
      have hv : Valid ∅ E a b c e := ⟨habE, hce, a1, b2, a3, b5, notMem_empty _, notMem_empty _⟩
      have hG : Good ∅ d E := ⟨hE, disjoint_empty_right _, hd⟩
      have hG' := hG.replE hv
      refine ih hG'.loop hG'.deg (by rwa [← hG.card_eq hG']) ?_
      have h1 : (replE E a b c e ∩ H).card < (E ∩ H).card := by
        refine card_lt_card ⟨fun f hf => ?_, fun h4 => ?_⟩
        · obtain ⟨h2, h3⟩ := mem_inter.1 hf
          rcases mem_replE.1 h2 with h4 | rfl | rfl
          exacts [mem_inter.2 ⟨h4.1, h3⟩, absurd h3 a4, absurd h3 b6]
        · have h5 := (mem_inter.1 (h4 he)).1
          rcases mem_replE.1 h5 with h6 | h6 | h6
          · exact h6.2.1 rfl
          · exact a3 (h6 ▸ habE)
          · exact b5 (h6 ▸ habE)
      omega

end Edges

/-! ### Tuples of disjoint graphs -/

section Tuples

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

open Classical in
/-- The degree of `v` in `G`. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun w => G.Adj v w).card

/-- `x` is a tuple of pairwise disjoint graphs with the degree lists `d i` that avoid `F`. -/
def IsTuple (F : SimpleGraph V) (d : ι → V → ℕ) (x : ι → SimpleGraph V) : Prop :=
  (∀ i v, deg (x i) v = d i v) ∧ (∀ i j, i ≠ j → ∀ u v, (x i).Adj u v → ¬(x j).Adj u v) ∧
    ∀ i u v, (x i).Adj u v → ¬F.Adj u v

/-- The state space `𝒳` of Proposition 5.8. -/
abbrev Tuple (F : SimpleGraph V) (d : ι → V → ℕ) : Type _ := {x : ι → SimpleGraph V // IsTuple F d x}

noncomputable instance (F : SimpleGraph V) (d : ι → V → ℕ) : Fintype (Tuple F d) := Fintype.ofFinite _

/-- The union `G_1 + ⋯ + G_q + F`. -/
def uni (F : SimpleGraph V) (x : ι → SimpleGraph V) : SimpleGraph V where
  Adj u v := F.Adj u v ∨ ∃ i, (x i).Adj u v
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun ⟨_, h⟩ => h.ne rfl⟩

/-- The replacement of the edges `ab, cd` by `ac, bd`. -/
def repl (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj u v := (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, d)) ∨
    (u ≠ v ∧ (s(u, v) = s(a, c) ∨ s(u, v) = s(b, d)))
  symm := ⟨fun u v h => by rw [Sym2.eq_swap (a := v), G.adj_comm v u, ne_comm (a := v)]; exact h⟩
  loopless := ⟨fun u h => h.elim (fun h => h.1.ne rfl) fun h => h.1 rfl⟩

/-- The edges `ab, cd` belong to the same graph `G_i`, and their four end points are different and
induce exactly these two edges in the union. -/
structure Switchable (F : SimpleGraph V) (x : ι → SimpleGraph V) (i : ι) (a b c d : V) : Prop where
  ab : (x i).Adj a b
  cd : (x i).Adj c d
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  ac : ¬(uni F x).Adj a c
  ad : ¬(uni F x).Adj a d
  bc : ¬(uni F x).Adj b c
  bd : ¬(uni F x).Adj b d

/-- `y` arises from `x` by one switching. -/
def IsSwitch (F : SimpleGraph V) (x y : ι → SimpleGraph V) : Prop :=
  ∃ i a b c d, Switchable F x i a b c d ∧ y = Function.update x i (repl (x i) a b c d)

open Classical in
/-- The chain of Proposition 5.8 performs each possible switching at rate one. -/
noncomputable def switchRate (F : SimpleGraph V) (d : ι → V → ℕ) (x y : Tuple F d) : ℝ :=
  if IsSwitch F x.1 y.1 then 1 else 0

/-- The number of edges of a graph with the degree list `d`. -/
def edgeCount (d : V → ℕ) : ℕ := (∑ v, d v) / 2

open Classical in
/-- The set of edges. -/
noncomputable def eds (G : SimpleGraph V) : Finset (Sym2 V) := univ.filter fun e => e ∈ G.edgeSet

omit [DecidableEq V] in
@[simp] lemma mem_eds {G : SimpleGraph V} {a b : V} : s(a, b) ∈ eds G ↔ G.Adj a b := by simp [eds]

omit [DecidableEq V] in
lemma eds_inj {G H : SimpleGraph V} (h : eds G = eds H) : G = H := by
  ext u v; rw [← mem_eds, h, mem_eds]

omit [DecidableEq V] in
lemma noLoop_eds (G : SimpleGraph V) : NoLoop (eds G) := by
  intro e he
  induction e with
  | _ a b => simpa using (mem_eds.1 he).ne

lemma dg_eds (G : SimpleGraph V) (v : V) : dg (eds G) v = deg G v := by
  classical
  symm
  refine card_bij (fun w _ => s(v, w)) (fun w hw => ?_) (fun w _ w' _ h => Sym2.congr_right.1 h) ?_
  · simpa using hw
  · intro e he
    obtain ⟨he, hv⟩ := mem_filter.1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact ⟨w, by simpa using he, rfl⟩

lemma card_eds {G : SimpleGraph V} {d : V → ℕ} (h : ∀ v, deg G v = d v) :
    (eds G).card = edgeCount d := by
  have h1 := sum_dg (noLoop_eds G)
  rw [sum_congr rfl fun v _ => (dg_eds G v).trans (h v)] at h1
  rw [edgeCount, h1]; omega

/-- The graph with a given set of edges. -/
def ofE (E : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

omit [DecidableEq V] in
lemma eds_ofE {E : Finset (Sym2 V)} (h : NoLoop E) : eds (ofE E) = E := by
  ext e
  induction e with
  | _ a b =>
    rw [mem_eds, ofE, SimpleGraph.fromEdgeSet_adj, mem_coe]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h.ne h1⟩⟩

/-- **Auxiliary edges** (graph version). Let `G` be a subgraph of `U`, and let `U` have maximum degree
`D`. If `G` has more than `|S| (D + 1) D` edges, some edge `uv` of `G` is neither incident nor adjacent
in `U` to a point of `S`. -/
theorem exists_aux_edge {G U : SimpleGraph V} (hGU : ∀ u v, G.Adj u v → U.Adj u v) {D : ℕ}
    (hD : ∀ v, deg U v ≤ D) (S : Finset V) (h : S.card * ((D + 1) * D) < (eds G).card) :
    ∃ u v, G.Adj u v ∧ ∀ p ∈ S, p ≠ u ∧ p ≠ v ∧ ¬U.Adj p u ∧ ¬U.Adj p v := by
  have h1 : eds G ⊆ eds U := by
    intro e he
    induction e with
    | _ a b => exact mem_eds.2 (hGU _ _ (mem_eds.1 he))
  obtain ⟨u, v, h2, h3⟩ := exists_far h1 (fun v => (dg_eds U v).trans_le (hD v)) S h
  exact ⟨u, v, mem_eds.1 h2, fun p hp => by simpa only [mem_eds] using h3 p hp⟩

/-- The union of `F` and of all graphs of the tuple except `G_i`. -/
noncomputable def oth (F : SimpleGraph V) (x : ι → SimpleGraph V) (i : ι) : Finset (Sym2 V) :=
  eds F ∪ (univ.erase i).biUnion fun j => eds (x j)

lemma mem_oth {F : SimpleGraph V} {x : ι → SimpleGraph V} {i : ι} {a b : V} :
    s(a, b) ∈ oth F x i ↔ F.Adj a b ∨ ∃ j, j ≠ i ∧ (x j).Adj a b := by
  simp [oth]

variable {F : SimpleGraph V} {d : ι → V → ℕ} {D : ℕ}

omit [Fintype V] [Fintype ι] in
lemma dg_biUnion_le (s : Finset ι) (f : ι → Finset (Sym2 V)) (v : V) :
    dg (s.biUnion f) v ≤ ∑ i ∈ s, dg (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (dg_union_le _ _ v).trans (Nat.add_le_add_left ih _)

lemma IsTuple.good {x : ι → SimpleGraph V} (hx : IsTuple F d x) (i : ι) :
    Good (oth F x i) (d i) (eds (x i)) := by
  refine ⟨noLoop_eds _, disjoint_left.2 fun e he h => ?_, fun v => (dg_eds _ v).trans (hx.1 i v)⟩
  induction e with
  | _ a b =>
    rw [mem_eds] at he
    rcases mem_oth.1 h with h | ⟨j, hj, h⟩
    · exact hx.2.2 i a b he h
    · exact hx.2.1 i j hj.symm a b he h

lemma IsTuple.dg_oth {x : ι → SimpleGraph V} (hx : IsTuple F d x)
    (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (i : ι) (v : V) : d i v + dg (oth F x i) v ≤ D := by
  have h1 := dg_union_le (eds F) ((univ.erase i).biUnion fun j => eds (x j)) v
  have h2 := dg_biUnion_le (univ.erase i) (fun j => eds (x j)) v
  simp only [dg_eds, hx.1 _ v] at h1 h2
  have h3 := add_sum_erase univ (fun i => d i v) (mem_univ i)
  have h4 := hD v
  simp only [oth]
  omega

lemma oth_update (x : ι → SimpleGraph V) (i : ι) (G : SimpleGraph V) :
    oth F (Function.update x i G) i = oth F x i := by
  ext e
  induction e with
  | _ a b =>
    rw [mem_oth, mem_oth]
    refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
    rw [Function.update_of_ne hj]

lemma isTuple_update {x : ι → SimpleGraph V} (hx : IsTuple F d x) {i : ι} {G : SimpleGraph V}
    (hG : Good (oth F x i) (d i) (eds G)) : IsTuple F d (Function.update x i G) := by
  have h1 : ∀ {a b}, G.Adj a b → ¬F.Adj a b ∧ ∀ j, j ≠ i → ¬(x j).Adj a b := by
    intro a b hab
    have h2 := hG.notMem (mem_eds.2 hab)
    rw [mem_oth, not_or, not_exists] at h2
    exact ⟨h2.1, fun j hj h3 => h2.2 j ⟨hj, h3⟩⟩
  refine ⟨fun j v => ?_, fun j l hjl u v h => ?_, fun j u v h => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self, ← dg_eds, hG.deg]
    · rw [Function.update_of_ne hj, hx.1]
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at h
      rw [Function.update_of_ne hjl.symm]
      exact (h1 h).2 l hjl.symm
    · rw [Function.update_of_ne hj] at h
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        exact fun h2 => (h1 h2).2 j hj h
      · rw [Function.update_of_ne hl]
        exact hx.2.1 j l hjl u v h
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self] at h; exact (h1 h).1
    · rw [Function.update_of_ne hj] at h; exact hx.2.2 j u v h

lemma eds_repl {G : SimpleGraph V} {a b c e : V} (h1 : a ≠ c) (h2 : b ≠ e) :
    eds (repl G a b c e) = replE (eds G) a b c e := by
  ext f
  induction f with
  | _ u v =>
    rw [mem_eds, mem_replE, mem_eds]
    refine or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    rcases h with h | h <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> grind

lemma switchable_iff {x : ι → SimpleGraph V} {i : ι} {a b c e : V} :
    Switchable F x i a b c e ↔ Legal (oth F x i) (eds (x i)) a b c e := by
  have h0 : ∀ u v, ¬(uni F x).Adj u v ↔ s(u, v) ∉ eds (x i) ∧ s(u, v) ∉ oth F x i := by
    intro u v
    rw [mem_eds, mem_oth, ← not_or, not_iff_not]
    change (F.Adj u v ∨ ∃ i, (x i).Adj u v) ↔ _
    constructor
    · rintro (h | ⟨j, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hj : j = i
        · subst hj; exact Or.inl h
        · exact Or.inr (Or.inr ⟨j, hj, h⟩)
    · rintro (h | h | ⟨j, -, h⟩)
      exacts [Or.inr ⟨i, h⟩, Or.inl h, Or.inr ⟨j, h⟩]
  constructor
  · intro h
    have h1 := (h0 _ _).1 h.ac
    have h2 := (h0 _ _).1 h.ad
    have h3 := (h0 _ _).1 h.bc
    have h4 := (h0 _ _).1 h.bd
    exact ⟨⟨mem_eds.2 h.ab, mem_eds.2 h.cd, h.hac, h.hbd, h1.1, h4.1, h1.2, h4.2⟩, h2.1, h3.1, h2.2,
      h3.2⟩
  · intro h
    refine ⟨mem_eds.1 h.ab, mem_eds.1 h.cd, h.hac, ?_, ?_, h.hbd, (h0 _ _).2 ⟨h.ac, h.ac'⟩,
      (h0 _ _).2 ⟨h.ad, h.ad'⟩, (h0 _ _).2 ⟨h.bc, h.bc'⟩, (h0 _ _).2 ⟨h.bd, h.bd'⟩⟩
    · rintro rfl; exact h.ac (by rw [Sym2.eq_swap]; exact h.cd)
    · rintro rfl; exact h.bd h.cd

/-- A switching leads to another state. -/
lemma Switchable.isTuple {x : ι → SimpleGraph V} (hx : IsTuple F d x) {i : ι} {a b c e : V}
    (h : Switchable F x i a b c e) :
    IsTuple F d (Function.update x i (repl (x i) a b c e)) := by
  refine isTuple_update hx ?_
  rw [eds_repl h.hac h.hbd]
  exact (hx.good i).replE (switchable_iff.1 h).toValid

/-- The relation of two states that differ by a switching. -/
abbrev Sw (F : SimpleGraph V) (d : ι → V → ℕ) (x y : Tuple F d) : Prop := IsSwitch F x.1 y.1

lemma lift_conn (x : Tuple F d) (i : ι) {E : Finset (Sym2 V)}
    (h : Conn (oth F x.1 i) (eds (x.1 i)) E) : ∃ y : Tuple F d, eds (y.1 i) = E ∧
      (∀ j, j ≠ i → y.1 j = x.1 j) ∧ Relation.ReflTransGen (Sw F d) x y := by
  induction h with
  | refl => exact ⟨x, rfl, fun _ _ => rfl, .refl⟩
  | tail _ h1 ih =>
    obtain ⟨y, rfl, hy, hxy⟩ := ih
    obtain ⟨a, b, c, e, hl, rfl⟩ := h1
    have h2 : oth F y.1 i = oth F x.1 i := by
      ext f
      induction f with
      | _ u v =>
        rw [mem_oth, mem_oth]
        exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => by rw [hy j hj])
    rw [← h2] at hl
    have h3 := switchable_iff.2 hl
    refine ⟨⟨_, h3.isTuple y.2⟩, ?_, fun j hj => ?_, hxy.tail ⟨i, a, b, c, e, h3, rfl⟩⟩
    · simp only [Function.update_self]
      exact eds_repl h3.hac h3.hbd
    · simp only [Function.update_of_ne hj]
      exact hy j hj

/-- Two states that differ in one graph only are connected. -/
lemma reach_one (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (i : ι) (hr : 40 * D ^ 4 < edgeCount (d i))
    (x y : Tuple F d) (h : ∀ j, j ≠ i → y.1 j = x.1 j) : Relation.ReflTransGen (Sw F d) x y := by
  have h1 : oth F y.1 i = oth F x.1 i := by
    ext f
    induction f with
    | _ u v =>
      rw [mem_oth, mem_oth]
      exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => by rw [h j hj])
  have h2 := y.2.good i
  rw [h1] at h2
  obtain ⟨z, hz1, hz2, hz3⟩ := lift_conn x i (conn_of_good (x.2.dg_oth hD i) _ (x.2.good i) h2
    (by rwa [card_eds (x.2.1 i)]) le_rfl)
  have h3 : z = y := by
    refine Subtype.ext (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact eds_inj hz1
    · rw [hz2 j hj, h j hj]
  exact h3 ▸ hz3

/-- **Auxiliary states.** If every class is nonempty and has many edges, there is a tuple of pairwise
disjoint graphs that avoid `F` and a given set `K` of edges. -/
lemma exists_tuple_avoiding (K : Finset (Sym2 V)) (hFK : eds F ⊆ K)
    (hD : ∀ v, dg K v + 2 * ∑ i, d i v ≤ D) (hr : ∀ i, 2 * ((D + 1) * D) < edgeCount (d i))
    (hne : ∀ i, ∃ G : SimpleGraph V, ∀ v, deg G v = d i v) :
    ∃ z : Tuple F d, ∀ i, Disjoint (eds (z.1 i)) K := by
  have key : ∀ s : Finset ι, ∃ z : ι → Finset (Sym2 V), (∀ i ∈ s, Good K (d i) (z i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (z i) (z j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨z, h1, h2⟩ := ih
      obtain ⟨G, hG⟩ := hne i
      obtain ⟨E, hE⟩ := exists_avoiding (d := d i) (D := D) (K ∪ s.biUnion z) (fun v => by
        have h3 := dg_union_le K (s.biUnion z) v
        have h4 := dg_biUnion_le s z v
        rw [sum_congr rfl fun j hj => (h1 j hj).deg v] at h4
        have h5 : ∑ j ∈ s, d j v ≤ ∑ j, d j v := sum_le_sum_of_subset (subset_univ s)
        have h6 : d i v ≤ ∑ j, d j v := single_le_sum (f := fun j => d j v) (by simp) (mem_univ i)
        have h7 := hD v
        omega) _ (noLoop_eds G) (fun v => (dg_eds G v).trans (hG v))
        (by rw [card_eds hG]; exact hr i) le_rfl
      have hE1 := disjoint_union_right.1 hE.disj
      have hij : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
      refine ⟨Function.update z i E, fun j hj => ?_, fun j hj l hl hjl => ?_⟩
      · rcases mem_insert.1 hj with rfl | hj
        · rw [Function.update_self]; exact ⟨hE.loop, hE1.1, hE.deg⟩
        · rw [Function.update_of_ne (hij j hj)]; exact h1 j hj
      · have h3 : ∀ j ∈ s, Disjoint E (z j) := fun j hj =>
          hE1.2.mono_right (subset_biUnion_of_mem z hj)
        rcases mem_insert.1 hj with hj | hj <;> rcases mem_insert.1 hl with hl | hl
        · exact absurd (hj.trans hl.symm) hjl
        · rw [hj, Function.update_self, Function.update_of_ne (hij l hl)]; exact h3 l hl
        · rw [hl, Function.update_self, Function.update_of_ne (hij j hj)]; exact (h3 j hj).symm
        · rw [Function.update_of_ne (hij j hj), Function.update_of_ne (hij l hl)]
          exact h2 j hj l hl hjl
  obtain ⟨z, h1, h2⟩ := key univ
  have h3 : ∀ i, eds (ofE (z i)) = z i := fun i => eds_ofE (h1 i (mem_univ i)).loop
  refine ⟨⟨fun i => ofE (z i), fun i v => ?_, fun i j hij u v h h' => ?_, fun i u v h h' => ?_⟩,
    fun i => ?_⟩
  · rw [← dg_eds, h3, (h1 i (mem_univ i)).deg]
  · rw [← mem_eds, h3] at h h'
    exact disjoint_left.1 (h2 i (mem_univ i) j (mem_univ j) hij) h h'
  · rw [← mem_eds, h3] at h
    exact (h1 i (mem_univ i)).notMem h (hFK (mem_eds.2 h'))
  · rw [h3]; exact (h1 i (mem_univ i)).disj

lemma threshold {D n : ℕ} (hn : 40 * D ^ 4 < n) (hn2 : 0 < D ∨ 0 < n) :
    2 * ((4 * D + 1) * (4 * D)) < n := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp at hn2 ⊢; exact hn2
  · have hD2 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD (by norm_num)
    have hD4 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
    have h1 : 2 * ((4 * D + 1) * (4 * D)) = 32 * D ^ 2 + 8 * D := by ring
    omega

/-- **Proposition 5.8, nonemptiness.** If every class is nonempty and has more than `40 D⁴` edges, then
there are pairwise disjoint graphs of these classes that avoid `F`. -/
theorem exists_tuple (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (hr : ∀ i, 40 * D ^ 4 < edgeCount (d i))
    (hne : ∀ i, ∃ G : SimpleGraph V, ∀ v, deg G v = d i v) : Nonempty (Tuple F d) := by
  obtain ⟨z, -⟩ := exists_tuple_avoiding (D := 4 * D) (eds F) subset_rfl (fun v => by
    have h1 := hD v
    rw [dg_eds]; omega) (fun i => threshold (hr i) (Or.inr (by have := hr i; omega))) hne
  exact ⟨z⟩

/-- **Proposition 5.8, irreducibility.** Any two states are connected by switchings, if every class has
more than `40 D⁴` edges, where `D` bounds the degrees of the union of all graphs and of `F`. -/
theorem switch_reachable (hD : ∀ v, deg F v + ∑ i, d i v ≤ D)
    (hr : ∀ i, 40 * D ^ 4 < edgeCount (d i)) (x y : Tuple F d) :
    Relation.ReflTransGen (Sw F d) x y := by
  -- a third state that is disjoint from both
  obtain ⟨z, hz⟩ := exists_tuple_avoiding (F := F) (d := d) (D := 4 * D)
    ((eds F ∪ univ.biUnion fun j => eds (x.1 j)) ∪ univ.biUnion fun j => eds (y.1 j))
    (subset_union_left.trans subset_union_left) (fun v => by
      have h1 := hD v
      have h2 := dg_union_le (eds F ∪ univ.biUnion fun j => eds (x.1 j))
        (univ.biUnion fun j => eds (y.1 j)) v
      have h3 := dg_union_le (eds F) (univ.biUnion fun j => eds (x.1 j)) v
      have h4 := dg_biUnion_le univ (fun j => eds (x.1 j)) v
      have h5 := dg_biUnion_le univ (fun j => eds (y.1 j)) v
      simp only [dg_eds, x.2.1 _ v, y.2.1 _ v] at h2 h3 h4 h5
      omega) (fun i => threshold (hr i) (Or.inr (by have := hr i; omega))) fun i => ⟨x.1 i, x.2.1 i⟩
  have key : ∀ x : Tuple F d, (∀ i, Disjoint (eds (z.1 i)) (univ.biUnion fun j => eds (x.1 j))) →
      Relation.ReflTransGen (Sw F d) x z ∧ Relation.ReflTransGen (Sw F d) z x := by
    intro x hx
    have hzx : ∀ i j u v, (z.1 i).Adj u v → ¬(x.1 j).Adj u v := fun i j u v h1 h2 =>
      disjoint_left.1 (hx i) (mem_eds.2 h1) (mem_biUnion.2 ⟨j, mem_univ j, mem_eds.2 h2⟩)
    have h1 : ∀ s : Finset ι, IsTuple F d fun i => if i ∈ s then z.1 i else x.1 i := by
      intro s
      refine ⟨fun i v => ?_, fun i j hij u v => ?_, fun i u v => ?_⟩ <;> dsimp only
      · split_ifs
        exacts [z.2.1 i v, x.2.1 i v]
      · split_ifs
        exacts [z.2.2.1 i j hij u v, hzx i j u v, fun h2 h3 => hzx j i u v h3 h2, x.2.2.1 i j hij u v]
      · split_ifs
        exacts [z.2.2.2 i u v, x.2.2.2 i u v]
    have h2 : ∀ s : Finset ι, Relation.ReflTransGen (Sw F d) x ⟨_, h1 s⟩ ∧
        Relation.ReflTransGen (Sw F d) ⟨_, h1 s⟩ x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h3 : (⟨_, h1 ∅⟩ : Tuple F d) = x := Subtype.ext (funext fun i => by simp)
        rw [h3]; exact ⟨.refl, .refl⟩
      | insert i s hi ih =>
        have h4 : ∀ j, j ≠ i → (if j ∈ insert i s then z.1 j else x.1 j) =
            if j ∈ s then z.1 j else x.1 j := fun j hj => by simp [hj]
        exact ⟨ih.1.trans (reach_one hD i (hr i) _ _ h4),
          (reach_one hD i (hr i) _ _ fun j hj => (h4 j hj).symm).trans ih.2⟩
    have h3 : (⟨_, h1 univ⟩ : Tuple F d) = z := Subtype.ext (funext fun i => by simp)
    have h4 := h2 univ
    rwa [h3] at h4
  have h1 := key x fun i => (hz i).mono_right (subset_union_right.trans subset_union_left)
  have h2 := key y fun i => (hz i).mono_right subset_union_right
  exact h1.1.trans h2.2

/-- **Proposition 5.8, irreducibility**, in terms of the rates. -/
theorem irreducible_switchRate (hD : ∀ v, deg F v + ∑ i, d i v ≤ D)
    (hr : ∀ i, 40 * D ^ 4 < edgeCount (d i)) : Irreducible (switchRate F d) := by
  intro x y
  refine Relation.ReflTransGen.mono (fun a b h => ?_) x y (switch_reachable hD hr x y)
  rw [switchRate, ite_eq_left h]
  exact one_pos

end Tuples

end StsV4.Gap
