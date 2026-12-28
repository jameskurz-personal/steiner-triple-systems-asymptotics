module

public import StsV4.Host.Smoothing
public import StsV4.Prob.Finite

/-!
# The tests for random graphs

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 7.5 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

* `sw`, `switchMoves`: the switchings that replace two edges `ab, ce` by `ac, be`.
* `switch_rates`: their rates. The deviations in one row are controlled by the preservation of the
  degrees, and no stopping time is needed.
* `random_graph_scale`, `lemma_7_7`, `lemma_7_7_family`: **Lemma 7.7**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host
open Finset StsV4.Local

/-! ### Graph switchings -/

section Switch

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graphs with the degree list `d` that avoid `F`, as a type. -/
abbrev GraphState (F : SimpleGraph V) (d : V → ℕ) : Type :=
  {G : SimpleGraph V // (∀ v, (nbh G v).card = d v) ∧ ∀ u v, G.Adj u v → ¬F.Adj u v}

noncomputable instance (F : SimpleGraph V) (d : V → ℕ) : Fintype (GraphState F d) := Fintype.ofFinite _

/-- The replacement of the edges `ab, ce` by `ac, be`. -/
def sw (G : SimpleGraph V) (a b c e : V) : SimpleGraph V where
  Adj u v := (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, e)) ∨
    (u ≠ v ∧ (s(u, v) = s(a, c) ∨ s(u, v) = s(b, e)))
  symm := ⟨fun u v h => by rw [Sym2.eq_swap (a := v), G.adj_comm v u, ne_comm (a := v)]; exact h⟩
  loopless := ⟨fun u h => h.elim (fun h => h.1.ne rfl) fun h => h.1 rfl⟩

/-- The switching is possible: the result is a simple graph that avoids `F`. -/
structure CanSwitch (F G : SimpleGraph V) (a b c e : V) : Prop where
  ab : G.Adj a b
  ce : G.Adj c e
  hac : a ≠ c
  hbe : b ≠ e
  ac : ¬G.Adj a c
  be : ¬G.Adj b e
  Fac : ¬F.Adj a c
  Fbe : ¬F.Adj b e

variable {F G : SimpleGraph V} {d : V → ℕ} {a b c e : V}

namespace CanSwitch

variable (h : CanSwitch F G a b c e)
include h

lemma hae : a ≠ e := fun h1 => h.ac (by rw [h1]; exact h.ce.symm)
lemma hbc : b ≠ c := fun h1 => h.be (by rw [h1]; exact h.ce)

lemma swapSides : CanSwitch F G c e a b :=
  ⟨h.ce, h.ab, h.hac.symm, h.hbe.symm, fun h1 => h.ac h1.symm, fun h1 => h.be h1.symm,
    fun h1 => h.Fac h1.symm, fun h1 => h.Fbe h1.symm⟩

lemma flip : CanSwitch F G b a e c :=
  ⟨h.ab.symm, h.ce.symm, h.hbe, h.hac, h.be, h.ac, h.Fbe, h.Fac⟩

lemma p1 : s(a, b) ≠ s(c, e) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.hac h2.1)
  fun h2 => h.hae h2.1
lemma p2 : s(a, b) ≠ s(a, c) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.hbc h2.2)
  fun h2 => h.hac h2.1
lemma p3 : s(a, b) ≠ s(b, e) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.hbe h2.2)
  fun h2 => h.hae h2.1
lemma p4 : s(c, e) ≠ s(a, c) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.hac h2.1.symm)
  fun h2 => h.hae h2.2.symm
lemma p5 : s(c, e) ≠ s(b, e) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.hbc h2.1.symm)
  fun h2 => h.hbe h2.2.symm
lemma p6 : s(a, c) ≠ s(b, e) := fun h1 => (Sym2.eq_iff.1 h1).elim (fun h2 => h.ab.ne h2.1)
  fun h2 => h.hae h2.1

/-- The adjacency matrix after a switching. -/
lemma adj_sw (u v : V) : adj (sw G a b c e) u v = adj G u v +
    ((if s(u, v) = s(a, c) then 1 else 0) + if s(u, v) = s(b, e) then 1 else 0) -
    ((if s(u, v) = s(a, b) then 1 else 0) + if s(u, v) = s(c, e) then 1 else 0) := by
  have hG : ∀ {x y : V}, s(u, v) = s(x, y) → (G.Adj u v ↔ G.Adj x y) := fun {x y} h1 => by
    rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact G.adj_comm _ _
  by_cases h1 : s(u, v) = s(a, b)
  · have h2 : s(u, v) ≠ s(c, e) := h1 ▸ h.p1
    have h3 : s(u, v) ≠ s(a, c) := h1 ▸ h.p2
    have h4 : s(u, v) ≠ s(b, e) := h1 ▸ h.p3
    have h5 : ¬(sw G a b c e).Adj u v := by
      rintro (⟨-, h6, -⟩ | ⟨-, h6 | h6⟩)
      exacts [h6 h1, h3 h6, h4 h6]
    rw [adj_of_not h5, adj_of ((hG h1).2 h.ab), ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4]; ring
  by_cases h2 : s(u, v) = s(c, e)
  · have h3 : s(u, v) ≠ s(a, c) := h2 ▸ h.p4
    have h4 : s(u, v) ≠ s(b, e) := h2 ▸ h.p5
    have h5 : ¬(sw G a b c e).Adj u v := by
      rintro (⟨-, -, h6⟩ | ⟨-, h6 | h6⟩)
      exacts [h6 h2, h3 h6, h4 h6]
    rw [adj_of_not h5, adj_of ((hG h2).2 h.ce), ite_eq_right h1, ite_eq_left h2, ite_eq_right h3,
      ite_eq_right h4]; ring
  by_cases h3 : s(u, v) = s(a, c)
  · have h4 : s(u, v) ≠ s(b, e) := h3 ▸ h.p6
    have huv : u ≠ v := by
      rintro rfl
      rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      exacts [h.hac (h5.symm.trans h6), h.hac (h6.symm.trans h5)]
    have h5 : (sw G a b c e).Adj u v := Or.inr ⟨huv, Or.inl h3⟩
    rw [adj_of h5, adj_of_not fun h6 => h.ac ((hG h3).1 h6), ite_eq_right h1, ite_eq_right h2,
      ite_eq_left h3, ite_eq_right h4]; ring
  by_cases h4 : s(u, v) = s(b, e)
  · have huv : u ≠ v := by
      rintro rfl
      rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      exacts [h.hbe (h5.symm.trans h6), h.hbe (h6.symm.trans h5)]
    have h5 : (sw G a b c e).Adj u v := Or.inr ⟨huv, Or.inr h4⟩
    rw [adj_of h5, adj_of_not fun h6 => h.be ((hG h4).1 h6), ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, ite_eq_left h4]; ring
  · have h5 : (sw G a b c e).Adj u v ↔ G.Adj u v :=
      ⟨fun h6 => h6.elim (fun h7 => h7.1) fun h7 => absurd h7.2 (not_or.2 ⟨h3, h4⟩),
        fun h6 => Or.inl ⟨h6, h1, h2⟩⟩
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    by_cases h6 : G.Adj u v
    · rw [adj_of h6, adj_of (h5.2 h6)]; ring
    · rw [adj_of_not h6, adj_of_not fun h7 => h6 (h5.1 h7)]; ring

omit h in
lemma sum_ind_pair {x y : V} (hxy : x ≠ y) (u : V) :
    ∑ v, (if s(u, v) = s(x, y) then (1 : ℝ) else 0) = (if u = x then 1 else 0) + if u = y then 1 else 0 := by
  have h1 : ∀ v, (if s(u, v) = s(x, y) then (1 : ℝ) else 0) =
      (if v = y then (if u = x then 1 else 0) else 0) + if v = x then (if u = y then 1 else 0) else 0 := by
    intro v
    by_cases h : s(u, v) = s(x, y)
    · rw [ite_eq_left h]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hxy.symm]
      · simp [hxy]
    · rw [ite_eq_right h]
      rw [Sym2.eq_iff, not_or, not_and, not_and] at h
      by_cases h1 : u = x <;> by_cases h2 : u = y
      · exact absurd (h1.symm.trans h2) hxy
      · simp [h1, h.1 h1, hxy]
      · simp [h2, h.2 h2, hxy.symm]
      · simp [h1, h2]
  simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- A switching preserves the degrees. -/
lemma card_nbh (v : V) : (nbh (sw G a b c e) v).card = (nbh G v).card := by
  have h1 : ((nbh (sw G a b c e) v).card : ℝ) = (nbh G v).card := by
    rw [← sum_adj_univ, ← sum_adj_univ]
    simp only [h.adj_sw, sum_sub_distrib, sum_add_distrib]
    rw [sum_ind_pair h.hac, sum_ind_pair h.hbe, sum_ind_pair h.ab.ne, sum_ind_pair h.ce.ne]
    ring
  exact_mod_cast h1

lemma adj_iff (u v : V) : (sw G a b c e).Adj u v ↔
    (G.Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, e)) ∨ s(u, v) = s(a, c) ∨ s(u, v) = s(b, e) := by
  refine or_congr Iff.rfl ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩
  rintro rfl
  rcases h1 with h3 | h4
  · rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    exacts [h.hac (h5.symm.trans h6), h.hac (h6.symm.trans h5)]
  · rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    exacts [h.hbe (h5.symm.trans h6), h.hbe (h6.symm.trans h5)]

lemma adj_of_eq {H : SimpleGraph V} {u v x y : V} (h1 : s(u, v) = s(x, y)) :
    H.Adj u v ↔ H.Adj x y := by
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact H.adj_comm _ _

lemma avoids (hG : ∀ u v, G.Adj u v → ¬F.Adj u v) (u v : V) (h1 : (sw G a b c e).Adj u v) :
    ¬F.Adj u v := by
  rcases (h.adj_iff u v).1 h1 with h2 | h2 | h2
  · exact hG u v h2.1
  · rw [h.adj_of_eq h2]; exact h.Fac
  · rw [h.adj_of_eq h2]; exact h.Fbe

/-- The reversed switching. -/
lemma reverse (hG : ∀ u v, G.Adj u v → ¬F.Adj u v) : CanSwitch F (sw G a b c e) a c b e where
  ab := (h.adj_iff a c).2 (Or.inr (Or.inl rfl))
  ce := (h.adj_iff b e).2 (Or.inr (Or.inr rfl))
  hac := h.ab.ne
  hbe := h.ce.ne
  ac h1 := by
    rcases (h.adj_iff a b).1 h1 with h2 | h2 | h2
    exacts [h2.2.1 rfl, h.p2 h2, h.p3 h2]
  be h1 := by
    rcases (h.adj_iff c e).1 h1 with h2 | h2 | h2
    exacts [h2.2.2 rfl, h.p4 h2, h.p5 h2]
  Fac := hG a b h.ab
  Fbe := hG c e h.ce

lemma sw_sw (hG : ∀ u v, G.Adj u v → ¬F.Adj u v) : sw (sw G a b c e) a c b e = G := by
  ext u v
  rw [(h.reverse hG).adj_iff, h.adj_iff]
  constructor
  · rintro (⟨h1 | h1 | h1, h2, h3⟩ | h1 | h1)
    · exact h1.1
    · exact absurd h1 h2
    · exact absurd h1 h3
    · exact (h.adj_of_eq h1).2 h.ab
    · exact (h.adj_of_eq h1).2 h.ce
  · intro h1
    by_cases h2 : s(u, v) = s(a, b)
    · exact Or.inr (Or.inl h2)
    by_cases h3 : s(u, v) = s(c, e)
    · exact Or.inr (Or.inr h3)
    · exact Or.inl ⟨Or.inl ⟨h1, h2, h3⟩, fun h4 => h.ac ((h.adj_of_eq h4).1 h1),
        fun h4 => h.be ((h.adj_of_eq h4).1 h1)⟩

end CanSwitch

open Classical in
/-- **The moves of the graph switchings.** -/
noncomputable def switchMoves (F : SimpleGraph V) (d : V → ℕ) :
    Moves (GraphState F d) (V × V × V × V) where
  valid G ω := CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  act G ω := if h : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 then
    ⟨sw G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2, fun v => (h.card_nbh v).trans (G.2.1 v), h.avoids G.2.2⟩ else G
  inv ω := (ω.1, ω.2.2.1, ω.2.1, ω.2.2.2)
  inv_inj := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h.2.1 h.2.2.2))
  valid_inv G ω h := by
    rw [dite_eq_left h]
    exact h.reverse G.2.2
  act_inv G ω h := by
    simp only [dite_eq_left h, dite_eq_left (h.reverse G.2.2)]
    exact Subtype.ext (h.sw_sw G.2.2)

lemma switch_act (G : GraphState F d) {ω : V × V × V × V} (h : (switchMoves F d).valid G ω) :
    ((switchMoves F d).act G ω).1 = sw G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := by
  have h0 : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := h
  unfold switchMoves
  simp only [dite_eq_left h0]

end Switch

/-! ### The rates of the switchings -/

section SwitchRates

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}

open Classical in
/-- The indicator that a switching is possible. -/
noncomputable def can (F G : SimpleGraph V) (a b c e : V) : ℝ :=
  if CanSwitch F G a b c e then 1 else 0

lemma can_nonneg (G : SimpleGraph V) (a b c e : V) : 0 ≤ can F G a b c e := by
  unfold can; split_ifs <;> norm_num

lemma can_le (G : SimpleGraph V) (a b c e : V) : can F G a b c e ≤ adj G a b * adj G c e := by
  unfold can
  split_ifs with h
  · rw [adj_of h.ab, adj_of h.ce, mul_one]
  · exact mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _)

lemma can_swapSides (G : SimpleGraph V) (a b c e : V) : can F G a b c e = can F G c e a b := by
  unfold can
  by_cases h : CanSwitch F G a b c e
  · rw [ite_eq_left h, ite_eq_left h.swapSides]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.swapSides]

lemma can_flip (G : SimpleGraph V) (a b c e : V) : can F G a b c e = can F G b a e c := by
  unfold can
  by_cases h : CanSwitch F G a b c e
  · rw [ite_eq_left h, ite_eq_left h.flip]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.flip]

lemma sum_switch (G : GraphState F d) (f : V × V × V × V → ℝ)
    [DecidablePred ((switchMoves F d).valid G)] :
    ∑ ω with (switchMoves F d).valid G ω, f ω =
      ∑ a, ∑ b, ∑ c, ∑ e, can F G.1 a b c e * f (a, b, c, e) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
  have h : (switchMoves F d).valid G (a, b, c, e) ↔ CanSwitch F G.1 a b c e := Iff.rfl
  unfold can
  by_cases h1 : CanSwitch F G.1 a b c e
  · rw [ite_eq_left (h.2 h1), ite_eq_left h1, one_mul]
  · rw [ite_eq_right fun h2 => h1 (h.1 h2), ite_eq_right h1, zero_mul]

/-- The points that cannot be joined to `u`. -/
noncomputable def blocked (F G : SimpleGraph V) (u : V) : Finset V := {u} ∪ nbh G u ∪ nbh F u

lemma can_ge (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) (c e : V) :
    adj G c e - adj G c e * ((if c ∈ blocked F G a then 1 else 0) + if e ∈ blocked F G b then 1 else 0) ≤
      can F G a b c e := by
  by_cases hce : G.Adj c e
  · rw [adj_of hce, one_mul]
    by_cases h1 : c ∈ blocked F G a
    · rw [ite_eq_left h1]
      have := can_nonneg (F := F) G a b c e
      split_ifs <;> linarith
    by_cases h2 : e ∈ blocked F G b
    · rw [ite_eq_right h1, ite_eq_left h2]
      have := can_nonneg (F := F) G a b c e
      linarith
    · rw [ite_eq_right h1, ite_eq_right h2]
      simp only [blocked, mem_union, mem_singleton, mem_nbh, not_or] at h1 h2
      have h3 : CanSwitch F G a b c e := ⟨hab, hce, fun h => h1.1.1 h.symm, fun h => h2.1.1 h.symm,
        h1.1.2, h2.1.2, h1.2, h2.2⟩
      rw [can, ite_eq_left h3]; norm_num
  · rw [adj_of_not hce, zero_mul, sub_zero]; exact can_nonneg _ _ _ _ _

variable {k : ℕ} {κ : ℝ}

/-- The sum of the degrees. -/
lemma sum_deg (G : GraphState F d) : ∑ a, ∑ b, adj G.1 a b = degSum d := by
  unfold degSum
  exact sum_congr rfl fun a _ => by rw [sum_adj_univ, G.2.1]

/-- The number of switchings that remove a given edge. -/
lemma sum_can (hκ : 1 ≤ κ) (hk1 : κ ≤ k) (hS : Setting κ k F d) (G : GraphState F d) {a b : V}
    (hab : G.1.Adj a b) : degSum d - 4 * (3 + κ) * (k : ℝ) ^ 2 ≤ ∑ c, ∑ e, can F G.1 a b c e ∧
      ∑ c, ∑ e, can F G.1 a b c e ≤ degSum d := by
  have hd : ∀ v, ∑ w, adj G.1 v w ≤ 2 * k := fun v => by
    rw [sum_adj_univ, G.2.1]; linarith [(abs_le.1 (hS.deg v)).2]
  have hb : ∀ u, ((blocked F G.1 u).card : ℝ) ≤ (3 + κ) * k := by
    intro u
    have h1 : (blocked F G.1 u).card ≤ 1 + d u + forbDeg F u := by
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
      · rw [card_singleton, G.2.1]
      · rw [card_nbh_forb]
    have h2 : ((blocked F G.1 u).card : ℝ) ≤ 1 + d u + forbDeg F u := by exact_mod_cast h1
    linarith [(abs_le.1 (hS.deg u)).2, hS.forb u]
  constructor
  · have h1 : ∑ c, ∑ e, (adj G.1 c e - adj G.1 c e * ((if c ∈ blocked F G.1 a then 1 else 0) +
        if e ∈ blocked F G.1 b then 1 else 0)) ≤ ∑ c, ∑ e, can F G.1 a b c e :=
      sum_le_sum fun c _ => sum_le_sum fun e _ => can_ge G.1 hab c e
    refine le_trans ?_ h1
    simp only [sum_sub_distrib, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_deg]
    have h2 : ∑ c, ∑ e, (if c ∈ blocked F G.1 a then adj G.1 c e else 0) ≤ (3 + κ) * k * (2 * k) := by
      have h3 : ∀ c, ∑ e, (if c ∈ blocked F G.1 a then adj G.1 c e else 0) =
          if c ∈ blocked F G.1 a then ∑ e, adj G.1 c e else 0 := fun c => by split_ifs <;> simp
      simp only [h3]
      rw [sum_ite_mem, univ_inter]
      calc _ ≤ ∑ _c ∈ blocked F G.1 a, 2 * (k : ℝ) := sum_le_sum fun c _ => hd c
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr; exact hb a
    have h4 : ∑ c, ∑ e, (if e ∈ blocked F G.1 b then adj G.1 c e else 0) ≤ (3 + κ) * k * (2 * k) := by
      rw [sum_comm]
      have h3 : ∀ e, ∑ c, (if e ∈ blocked F G.1 b then adj G.1 c e else 0) =
          if e ∈ blocked F G.1 b then ∑ c, adj G.1 e c else 0 := fun e => by
        split_ifs
        · exact sum_congr rfl fun c _ => adj_symm _ _ _
        · simp
      simp only [h3]
      rw [sum_ite_mem, univ_inter]
      calc _ ≤ ∑ _c ∈ blocked F G.1 b, 2 * (k : ℝ) := sum_le_sum fun c _ => hd c
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr; exact hb b
    nlinarith
  · rw [← sum_deg G]
    refine sum_le_sum fun c _ => sum_le_sum fun e _ => (can_le _ _ _ _ _).trans ?_
    exact mul_le_of_le_one_left (adj_nonneg _ _ _) (adj_le_one _ _ _)

end SwitchRates

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local

section SwitchRates2

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {k : ℕ} {κ : ℝ}

lemma abs_le_of_le {x m : ℝ} (hm : 0 ≤ m) (h : x ≤ m) : |x| ≤ 2 * m - x := by
  rw [abs_le]; constructor <;> linarith

/-- The mean rate of the switchings. -/
noncomputable def switchRate (d : V → ℕ) : ℝ := 4 / degSum d

/-- **The rates of the switchings.** They hold for all graphs, without a stopping time. -/
theorem switch_rates (hκ : 1 ≤ κ) (hk1 : 5 * κ ≤ k) (hS : Setting κ k F d)
    (hkN : (k : ℝ) ≤ Fintype.card V) (hkN' : 8 * (3 + κ) * k ≤ Fintype.card V) :
    0 < degSum d ∧ degSum d ≤ 2 * k * Fintype.card V ∧ (k : ℝ) * Fintype.card V ≤ 2 * degSum d ∧
    Rates ((switchMoves F d).kernel (degSum d ^ 2)) (fun G => G.1) (fun _ => True) k (switchRate d)
      (11 * κ / k + 8 * (3 + κ) * k / Fintype.card V) 8 := by
  classical
  have hk : (0 : ℝ) < k := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hk1' : κ ≤ k := by linarith
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set D := degSum d with hD
  have hDlo : N * (k - κ) ≤ D := by
    have h1 : ∑ _v : V, ((k : ℝ) - κ) ≤ ∑ v, (d v : ℝ) :=
      sum_le_sum fun v _ => by linarith [(abs_le.1 (hS.deg v)).1]
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    exact h1
  have hDhi : D ≤ N * (k + κ) := by
    have h1 : ∑ v, (d v : ℝ) ≤ ∑ _v : V, ((k : ℝ) + κ) :=
      sum_le_sum fun v _ => by linarith [(abs_le.1 (hS.deg v)).2]
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    exact h1
  have hD2 : k * N ≤ 2 * D := by nlinarith
  have hD0 : 0 < D := by
    have : 0 < k * N := by positivity
    linarith
  refine ⟨hD0, by nlinarith, hD2, ?_⟩
  set q := D ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set lam := switchRate d with hlam
  have hlamD : lam = 4 / D := hlam
  have hlam0 : 0 < lam := by rw [hlamD]; positivity
  set ξ := 8 * (3 + κ) * k / N with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  have hξ1 : ξ ≤ 1 := by rwa [hξ, div_le_one hN]
  set μ := switchMoves F d with hμ
  -- no transition is suppressed
  have hlive : ∀ G, (μ.count G : ℝ) ≤ q := by
    intro G
    have h1 := sum_switch G fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h1
    have h2 : (μ.count G : ℝ) = ∑ a, ∑ b, ∑ c, ∑ e, can F G.1 a b c e := by rw [← h1, Moves.count]
    rw [h2]
    calc _ ≤ ∑ a, ∑ b, ∑ c, ∑ e, adj G.1 a b * adj G.1 c e :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun e _ =>
            can_le G.1 a b c e
      _ = _ := by simp only [← mul_sum, ← sum_mul, sum_deg]; rw [hq, sq]
  have hkern : ∀ (G : GraphState F d) (g : GraphState F d → ℝ), g G = 0 →
      ∑ y, μ.kernel q G y * g y = (∑ ω with μ.valid G ω, g (μ.act G ω)) / q :=
    fun G g hg => μ.sum_kernel G (hlive G) (fun ω _ => hlive _) g hg
  have hd2 : ∀ v, (d v : ℝ) ≤ k + κ := fun v => by linarith [(abs_le.1 (hS.deg v)).2]
  have hd1 : ∀ v, (k : ℝ) - κ ≤ d v := fun v => by linarith [(abs_le.1 (hS.deg v)).1]
  -- the deletion probabilities
  have hdel : ∀ (G : GraphState F d) (u v : V), G.1.Adj u v →
      lam - lam * ξ ≤ pdel (μ.kernel q) (fun G => G.1) G u v ∧
        pdel (μ.kernel q) (fun G => G.1) G u v ≤ lam := by
    intro G u v huv
    have e1 : pdel (μ.kernel q) (fun G => G.1) G u v =
        2 * ((∑ c, ∑ e, can F G.1 u v c e) + ∑ c, ∑ e, can F G.1 v u c e) / q := by
      rw [pdel, ite_eq_left huv, hkern G (fun y => 1 - adj y.1 u v) (by rw [adj_of huv, sub_self])]
      congr 1
      have e2 : ∑ ω with μ.valid G ω, (1 - adj (μ.act G ω).1 u v) = ∑ ω with μ.valid G ω,
          ((if s(ω.1, ω.2.1) = s(u, v) then (1 : ℝ) else 0) +
            if s(ω.2.2.1, ω.2.2.2) = s(u, v) then 1 else 0) := by
        refine sum_congr rfl fun ω hω => ?_
        have hω' := (mem_filter.1 hω).2
        have h0 : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := hω'
        rw [switch_act G hω', h0.adj_sw, adj_of huv]
        have h3 : s(u, v) ≠ s(ω.1, ω.2.2.1) := fun h => h0.ac ((h0.adj_of_eq h).1 huv)
        have h4 : s(u, v) ≠ s(ω.2.1, ω.2.2.2) := fun h => h0.be ((h0.adj_of_eq h).1 huv)
        rw [ite_eq_right h3, ite_eq_right h4]
        simp only [eq_comm (a := s(u, v))]
        ring
      rw [e2, sum_switch G fun ω => (if s(ω.1, ω.2.1) = s(u, v) then (1 : ℝ) else 0) +
            if s(ω.2.2.1, ω.2.2.2) = s(u, v) then 1 else 0]
      simp only [mul_add, sum_add_distrib]
      have e3 : ∑ a, ∑ b, ∑ c, ∑ e, can F G.1 a b c e * (if s(a, b) = s(u, v) then (1 : ℝ) else 0) =
          (∑ c, ∑ e, can F G.1 u v c e) + ∑ c, ∑ e, can F G.1 v u c e := by
        simp only [← sum_mul]
        exact sum_pair_eq huv.ne fun a b => ∑ c, ∑ e, can F G.1 a b c e
      have e4 : ∑ a, ∑ b, ∑ c, ∑ e, can F G.1 a b c e * (if s(c, e) = s(u, v) then (1 : ℝ) else 0) =
          ∑ a, ∑ b, ∑ c, ∑ e, can F G.1 a b c e * (if s(a, b) = s(u, v) then (1 : ℝ) else 0) := by
        have h1 : ∀ f : V → V → V → V → ℝ, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e =
            ∑ a, ∑ b, ∑ c, ∑ e, f c e a b := by
          intro f
          have h2 : ∀ g : V → V → V → V → ℝ, ∑ a, ∑ b, ∑ c, ∑ e, g a b c e =
              ∑ p : V × V, ∑ r : V × V, g p.1 p.2 r.1 r.2 := by
            intro g
            simp only [Fintype.sum_prod_type]
          rw [h2, h2 fun a b c e => f c e a b, sum_comm]
        rw [h1]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_congr rfl fun e _ => ?_
        rw [can_swapSides]
      rw [e4, e3]
      ring
    obtain ⟨a1, a2⟩ := sum_can hκ hk1' hS G huv
    obtain ⟨b1, b2⟩ := sum_can hκ hk1' hS G huv.symm
    rw [← hD] at a1 a2 b1 b2
    have e5 : lam = 4 * D / q := by rw [hlamD, hq]; field_simp
    rw [e1]
    constructor
    · have e6 : lam - lam * ξ = (4 * D - 4 * D * ξ) / q := by rw [e5]; ring
      rw [e6]
      refine div_le_div_of_nonneg_right ?_ hq0.le
      have h1 : 16 * (3 + κ) * (k : ℝ) ^ 2 ≤ 4 * D * ξ := by
        have h2 : 4 * D * ξ = 16 * (3 + κ) * k * (2 * D / N) := by rw [hξ]; ring
        have h3 : (k : ℝ) ≤ 2 * D / N := by rwa [le_div_iff₀ hN]
        rw [h2]
        calc 16 * (3 + κ) * (k : ℝ) ^ 2 = 16 * (3 + κ) * k * k := by ring
          _ ≤ _ := by gcongr
      linarith
    · rw [e5]
      exact div_le_div_of_nonneg_right (by linarith) hq0.le
  -- the addition probabilities
  have hadd : ∀ (G : GraphState F d) (u v : V),
      padd (μ.kernel q) (fun G => G.1) G u v ≤ lam * (k / N) + 5 * κ * lam / N := by
    intro G u v
    have hm : 0 ≤ lam * (k / N) + 5 * κ * lam / N := by positivity
    by_cases huv : G.1.Adj u v
    · rw [padd, ite_eq_left huv]; exact hm
    by_cases huv' : u = v
    · have h1 : padd (μ.kernel q) (fun G => G.1) G u v = 0 := by
        rw [padd, ite_eq_right huv]
        refine sum_eq_zero fun y _ => ?_
        rw [adj_of_not (by rw [huv']; exact SimpleGraph.irrefl _), mul_zero]
      rw [h1]; exact hm
    have e1 : padd (μ.kernel q) (fun G => G.1) G u v ≤ 4 * ((d u : ℝ) * d v) / q := by
      rw [padd, ite_eq_right huv, hkern G (fun y => adj y.1 u v) (adj_of_not huv)]
      refine div_le_div_of_nonneg_right ?_ hq0.le
      have e2 : ∑ ω with μ.valid G ω, adj (μ.act G ω).1 u v ≤ ∑ ω with μ.valid G ω,
          ((if s(ω.1, ω.2.2.1) = s(u, v) then (1 : ℝ) else 0) +
            if s(ω.2.1, ω.2.2.2) = s(u, v) then 1 else 0) := by
        refine sum_le_sum fun ω hω => ?_
        have hω' := (mem_filter.1 hω).2
        have h0 : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := hω'
        rw [switch_act G hω', h0.adj_sw, adj_of_not huv]
        simp only [eq_comm (a := s(u, v))]
        have h1 : 0 ≤ (if s(ω.1, ω.2.1) = s(u, v) then (1 : ℝ) else 0) +
            if s(ω.2.2.1, ω.2.2.2) = s(u, v) then 1 else 0 := by positivity
        linarith
      refine e2.trans ?_
      rw [sum_switch G fun ω => (if s(ω.1, ω.2.2.1) = s(u, v) then (1 : ℝ) else 0) +
            if s(ω.2.1, ω.2.2.2) = s(u, v) then 1 else 0]
      have hdeg : ∀ w, ∑ b, adj G.1 w b = d w := fun w => by rw [sum_adj_univ, G.2.1]
      have hdeg' : ∀ w, ∑ b, adj G.1 b w = d w := fun w => by
        rw [← hdeg w]; exact sum_congr rfl fun b _ => adj_symm _ _ _
      calc _ ≤ ∑ a, ∑ b, ∑ c, ∑ e, (adj G.1 a b * adj G.1 c e *
              (if s(a, c) = s(u, v) then (1 : ℝ) else 0) +
              adj G.1 a b * adj G.1 c e * (if s(b, e) = s(u, v) then 1 else 0)) := by
            refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
              sum_le_sum fun e _ => ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_right (can_le _ _ _ _ _) (by positivity)
        _ = ((d u : ℝ) * d v + d v * d u) + (d u * d v + d v * d u) := by
            simp only [sum_add_distrib]
            congr 1
            · rw [← sum_pair_eq huv' fun a c => (d a : ℝ) * d c]
              refine sum_congr rfl fun a _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun c _ => ?_
              simp only [← sum_mul, ← mul_sum, hdeg]
            · rw [← sum_pair_eq huv' fun a c => (d a : ℝ) * d c, sum_comm]
              refine sum_congr rfl fun b _ => ?_
              have h1 : ∀ a, ∑ c, ∑ e, adj G.1 a b * adj G.1 c e *
                  (if s(b, e) = s(u, v) then (1 : ℝ) else 0) =
                  adj G.1 a b * ∑ e, d e * (if s(b, e) = s(u, v) then (1 : ℝ) else 0) := by
                intro a
                rw [sum_comm, mul_sum]
                refine sum_congr rfl fun e _ => ?_
                rw [← sum_mul, ← mul_sum, hdeg', mul_assoc]
              simp only [h1]
              rw [← sum_mul, hdeg', mul_sum]
              exact sum_congr rfl fun e _ => by ring
        _ = _ := by ring
    refine e1.trans ?_
    have h1 : (d u : ℝ) * d v ≤ (k + κ) * (k + κ) :=
      mul_le_mul (hd2 u) (hd2 v) (Nat.cast_nonneg _) (by positivity)
    have h2 : 4 * ((d u : ℝ) * d v) / q = lam * ((d u : ℝ) * d v / D) := by
      rw [hlamD, hq]; field_simp
    have h3 : lam * (k / N) + 5 * κ * lam / N = lam * ((k + 5 * κ) / N) := by ring
    rw [h2, h3]
    refine mul_le_mul_of_nonneg_left ?_ hlam0.le
    rw [div_le_div_iff₀ hD0 hN]
    calc (d u : ℝ) * d v * N ≤ (k + κ) * (k + κ) * N := by gcongr
      _ ≤ (k + 5 * κ) * (N * (k - κ)) := by
          have : (k + κ) * (k + κ) ≤ (k + 5 * κ) * (k - κ) := by nlinarith
          nlinarith
      _ ≤ _ := by gcongr
  refine ⟨fun G u => ?_, fun G _ u v huv => ?_, fun G _ u v => ?_, fun G _ u => ?_,
    fun G _ y hy => ?_, fun G _ y hy u v z huv hu hv => ?_⟩
  · rw [G.2.1]; linarith [hd2 u]
  · obtain ⟨h1, h2⟩ := hdel G u v huv
    have h3 : 0 ≤ lam * (11 * κ / k) := by positivity
    have h4 : 0 ≤ lam * ξ := by positivity
    rw [mul_add, abs_le]
    constructor <;> linarith
  · refine (hadd G u v).trans ?_
    have h1 : 5 * κ * lam / N ≤ lam * (k / N) := by
      rw [show 5 * κ * lam / N = lam * (5 * κ / N) by ring]
      gcongr
    linarith
  · have hbal : ∑ v, padd (μ.kernel q) (fun G => G.1) G u v =
        ∑ v, pdel (μ.kernel q) (fun G => G.1) G u v := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      simp only [← sum_change]
      rw [sum_comm]
      refine sum_eq_zero fun y _ => ?_
      rw [← mul_sum, sum_sub_distrib, sum_adj_univ, sum_adj_univ, y.2.1, G.2.1, sub_self, mul_zero]
    have hlow : lam * (k - κ - ξ * k) ≤ ∑ v, pdel (μ.kernel q) (fun G => G.1) G u v := by
      have h1 : ∑ v, (lam - lam * ξ) * adj G.1 u v ≤
          ∑ v, pdel (μ.kernel q) (fun G => G.1) G u v := by
        refine sum_le_sum fun v _ => ?_
        by_cases huv : G.1.Adj u v
        · rw [adj_of huv, mul_one]; exact (hdel G u v huv).1
        · rw [adj_of_not huv, mul_zero, pdel, ite_eq_right huv]
      rw [← mul_sum, sum_adj_univ, G.2.1] at h1
      refine le_trans ?_ h1
      have h2 : (lam - lam * ξ) * (k - κ) ≤ (lam - lam * ξ) * d u :=
        mul_le_mul_of_nonneg_left (hd1 u) (by nlinarith)
      have h3 : 0 ≤ lam * ξ * κ := by positivity
      nlinarith
    have hm : 0 ≤ 5 * κ * lam / N := by positivity
    calc _ ≤ ∑ v, (2 * (5 * κ * lam / N) - (padd (μ.kernel q) (fun G => G.1) G u v - lam * (k / N))) :=
          sum_le_sum fun v _ => abs_le_of_le hm (by linarith [hadd G u v])
      _ = 10 * κ * lam + lam * k - ∑ v, padd (μ.kernel q) (fun G => G.1) G u v := by
          rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
            nsmul_eq_mul, ← hNd]
          field_simp
          ring
      _ ≤ 10 * κ * lam + lam * k - lam * (k - κ - ξ * k) := by rw [hbal]; linarith
      _ = _ := by field_simp; ring
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · simp
    · have h0 : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := hω
      rw [switch_act G hω]
      refine (change_card (E := {s(ω.1, ω.2.1), s(ω.2.2.1, ω.2.2.2), s(ω.1, ω.2.2.1),
        s(ω.2.1, ω.2.2.2)}) fun u v huv => ?_).trans ?_
      · simp only [mem_insert, mem_singleton, not_or] at huv
        rw [h0.adj_iff]
        simp [huv.1, huv.2.1, huv.2.2.1, huv.2.2.2]
      · have h1 := card_le_four (a := s(ω.1, ω.2.1)) (b := s(ω.2.2.1, ω.2.2.2))
          (c := s(ω.1, ω.2.2.1)) (d := s(ω.2.1, ω.2.2.2))
        have h2 : ((({s(ω.1, ω.2.1), s(ω.2.2.1, ω.2.2.2), s(ω.1, ω.2.2.1), s(ω.2.1, ω.2.2.2)} :
          Finset (Sym2 V))).card : ℝ) ≤ 4 := by exact_mod_cast h1
        push_cast
        linarith
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · exact Or.inl hu
    · have h0 : CanSwitch F G.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := hω
      rw [switch_act G hω, h0.adj_iff] at hu hv
      rcases hu with hu | hu
      · exact Or.inl hu.1
      rcases hv with hv | hv
      · exact Or.inr hv.1
      exfalso
      have key : ∀ {x y x' y' : V}, s(u, z) = s(x, y) → s(v, z) = s(x', y') → x ≠ x' → x ≠ y' →
          y ≠ x' → y ≠ y' → False := by
        intro x y x' y' h1 h2 h3 h4 h5 h6
        have h7 : z ∈ s(x, y) := by rw [← h1]; simp
        have h8 : z ∈ s(x', y') := by rw [← h2]; simp
        rcases Sym2.mem_iff.1 h7 with h7 | h7 <;> rcases Sym2.mem_iff.1 h8 with h8 | h8
        exacts [h3 (h7.symm.trans h8), h4 (h7.symm.trans h8), h5 (h7.symm.trans h8),
          h6 (h7.symm.trans h8)]
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact huv (Sym2.congr_left.1 (hu.trans hv.symm))
      · exact key hu hv h0.ab.ne h0.hae h0.hbc.symm h0.ce.ne
      · exact key hu hv h0.ab.ne.symm h0.hbc h0.hae.symm h0.ce.ne.symm
      · exact huv (Sym2.congr_left.1 (hu.trans hv.symm))

end SwitchRates2

/-! ### Lemma 7.7 -/

/-- Every graph passes the tests with the multiplier `N^2`. -/
lemma tests_trivial {V : Type} [Fintype V] [DecidableEq V] {ι : Type} (W : ι → Finset V)
    {R k : ℕ} {t : ℝ} (hs : Scale R t k (Fintype.card V)) (A : SimpleGraph V) :
    Tests k ((Fintype.card V : ℝ) ^ 2) W A := by
  have hN := hs.N_pos
  have hk := hs.k_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hs.k_le_N
  have hrow : ∀ S : Finset V, (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 * t ^ 14 := by
    intro S
    have h1 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    have h2 : (1 : ℝ) ≤ t ^ 14 := one_le_pow₀ hs.one_le
    have h3 : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := le_self_pow₀ hN1 (by norm_num)
    calc _ ≤ (Fintype.card V : ℝ) ^ 2 * 1 := by linarith
      _ ≤ _ := by gcongr
  refine ⟨fun S T => ?_, fun u v _ => ?_, fun u i => ?_⟩
  · rw [hs.rpow_rect]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [edgesIn]
    have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have hs2 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    have ht2 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
    have h3 : 1 ≤ √((S.card : ℝ) * T.card) := Real.one_le_sqrt.2 (by nlinarith)
    have h4 : (S.card : ℝ) * T.card ≤ (Fintype.card V : ℝ) ^ 2 := by rw [sq]; gcongr
    have h5 : 0 ≤ edgesIn A S T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg _ _ _
    have h6 : edgesIn A S T ≤ S.card * T.card := by
      calc _ ≤ ∑ _u ∈ S, ∑ _v ∈ T, (1 : ℝ) :=
            sum_le_sum fun _ _ => sum_le_sum fun _ _ => adj_le_one _ _ _
        _ = _ := by simp
    have h7 : (k : ℝ) / Fintype.card V * (S.card * T.card) ≤ S.card * T.card :=
      mul_le_of_le_one_left (by positivity) (by rw [div_le_one hN]; exact hs.k_le_N)
    have h8 : 0 ≤ (k : ℝ) / Fintype.card V * (S.card * T.card) := by positivity
    have h9 : (1 : ℝ) ≤ t ^ 18 := one_le_pow₀ hs.one_le
    calc _ ≤ (Fintype.card V : ℝ) ^ 2 * 1 * 1 := by rw [abs_le]; constructor <;> linarith
      _ ≤ _ := by gcongr
  · rw [hs.rpow_row]; exact hrow _
  · rw [hs.rpow_row]; exact hrow _

/-- **Lemma 7.7** in terms of `t = k^{1/20}`, with an arbitrary polynomial family of fixed sets of size
`O(k)` in the last test. -/
theorem random_graph_scale {a c w : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (R Q J : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ} {ι : Type} [Fintype ι] (W : ι → Finset V), Scale R t k (Fintype.card V) → T ≤ t →
      Setting c k F d → (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) ^ J →
      (∀ i, ((W i).card : ℝ) ≤ w * k) →
      Prob.Finite.uProb (fun G : GraphState F d => ¬Tests k a W G.1) ≤
        ((Fintype.card V : ℝ) ^ Q)⁻¹ := by
  classical
  obtain ⟨T, hT, h⟩ := smoothing_engine (w := w) ha (by linarith : 0 ≤ 11 * c + 8 * (3 + c))
    (M₀ := 8) (by norm_num) R Q (J + 5)
  refine ⟨max T (max (5 * c) (max (8 + 32 / a) (8 * (3 + c)))), hT.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d ι _ W hs hTt hS hι hW
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have hkN := hs.k_le_N
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  obtain ⟨hD0, hD1, hD2, hrates⟩ := switch_rates hc (g2.trans htk) hS hkN (by
    refine le_trans ?_ hs.k_mul_le
    rw [mul_comm (k : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    calc 8 * (3 + c) ≤ t ^ 1 := by rwa [pow_one]
      _ ≤ t ^ 80 := pow_le_pow_right₀ h1t (by norm_num))
  have hq : 0 < degSum d ^ 2 := by positivity
  have hK := (switchMoves F d).stoch hq
  have hl0 : 0 < switchRate d := by unfold switchRate; positivity
  have h32 : 0 ≤ 32 / a := by positivity
  have hl1 : switchRate d ≤ 1 := by
    unfold switchRate
    rw [div_le_one hD0]
    have : (8 : ℝ) * 1 ≤ k * Fintype.card V := by gcongr; linarith
    linarith
  have hrates' : Rates ((switchMoves F d).kernel (degSum d ^ 2)) (fun G => G.1) (fun _ => True) k
      (switchRate d) ((11 * c + 8 * (3 + c)) / t ^ 6) 8 := by
    have hle : 11 * c / k + 8 * (3 + c) * k / Fintype.card V ≤ (11 * c + 8 * (3 + c)) / t ^ 6 := by
      have h5 : (k : ℝ) / Fintype.card V ≤ 1 / t ^ 6 := by
        rw [div_le_div_iff₀ hN (by positivity), one_mul]
        refine le_trans ?_ hs.k_mul_le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
      have h6 : 1 / (k : ℝ) ≤ 1 / t ^ 6 := by
        rw [← hs.pow]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1t (by norm_num))
      have e1 : 11 * c / k + 8 * (3 + c) * k / Fintype.card V =
          11 * c * (1 / k) + 8 * (3 + c) * (k / Fintype.card V) := by ring
      have e2 : (11 * c + 8 * (3 + c)) / t ^ 6 = 11 * c * (1 / t ^ 6) + 8 * (3 + c) * (1 / t ^ 6) := by
        ring
      rw [e1, e2]
      gcongr
    exact ⟨hrates.deg, fun P hP u v huv => (hrates.del P hP u v huv).trans (by gcongr), hrates.add_pt,
      fun P hP u => (hrates.add_row P hP u).trans (by gcongr), hrates.jump, hrates.matching⟩
  obtain ⟨s, hs1, hs2⟩ := exists_steps (a' := (Fintype.card V : ℝ) ^ 2) hl0 hl1 ha (by positivity)
  have hsteps : (s : ℝ) + 1 ≤ (Fintype.card V : ℝ) ^ (J + 5) := by
    have h6 : 8 * (Fintype.card V : ℝ) ^ 2 / (a * switchRate d) ≤
        4 / a * (Fintype.card V : ℝ) ^ 4 := by
      have h7 : 8 * (Fintype.card V : ℝ) ^ 2 / (a * switchRate d) =
          2 / a * (Fintype.card V : ℝ) ^ 2 * degSum d := by unfold switchRate; field_simp; ring
      rw [h7]
      calc _ ≤ 2 / a * (Fintype.card V : ℝ) ^ 2 * (2 * Fintype.card V * Fintype.card V) := by
            gcongr
            exact hD1.trans (by gcongr)
        _ = _ := by ring
    have h8 : 4 / a ≤ 32 / a := by gcongr; norm_num
    have h9 : 4 / a + 2 ≤ Fintype.card V := by linarith
    have h10 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 4 := one_le_pow₀ hN1
    calc (s : ℝ) + 1 ≤ 4 / a * (Fintype.card V : ℝ) ^ 4 + 2 := by linarith
      _ ≤ (4 / a + 2) * (Fintype.card V : ℝ) ^ 4 := by linarith
      _ ≤ Fintype.card V * (Fintype.card V : ℝ) ^ 4 := by gcongr
      _ = (Fintype.card V : ℝ) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hN1 (by omega)
  have h1 : ∀ G : GraphState F d, iter ((switchMoves F d).kernel (degSum d ^ 2))
      (fun G => ¬Tests k a W G.1) s G ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ := fun G =>
    h (gr := fun G : GraphState F d => G.1) (L := fun _ => True) hs g1 hK hrates' hl0 hl1
      (hι.trans (pow_le_pow_right₀ hN1 (by omega))) hW s (by positivity) le_rfl
      (fun x hx => absurd trivial hx) hs1 hsteps G (tests_trivial W hs G.1)
  -- the uniform law is stationary
  rw [Prob.Finite.uProb, Prob.Finite.uExp]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc _ = ∑ G, iter ((switchMoves F d).kernel (degSum d ^ 2)) (fun G => ¬Tests k a W G.1) s G := by
        rw [sum_iter hK ((switchMoves F d).column hq)]
        refine sum_congr rfl fun G _ => ?_
        rw [iter]
    _ ≤ ∑ _G : GraphState F d, ((Fintype.card V : ℝ) ^ Q)⁻¹ := sum_le_sum fun G _ => h1 G
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

end StsV4.Host

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription

/-! ### The results in the range `k ≍ N^κ` -/

/-- **Lemma 7.7.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, and let `F` be a graph of maximum degree `O(k)` and
`d_i = k + O(1)`. For every fixed `a > 0` and every `K`, for `N ≥ N₀`, a uniform graph with the degrees
`d` that avoids `F` is in `𝒢_a(F)` outside probability `N^{-K}`. -/
theorem lemma_7_7 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      Prob.Finite.uProb (fun G : GraphState F d => ¬GoodGraph k a F G.1) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ := by
  obtain ⟨T, hT, h⟩ := random_graph_scale (w := c) ha hc (expo κ) K 1
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS => ?_⟩
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  have h1 := h (nbh F) hs hTt hS (by rw [pow_one])
    (fun v => by rw [card_nbh_forb]; exact hS.forb v)
  have h2 : (fun G : GraphState F d => ¬GoodGraph k a F G.1) =
      fun G : GraphState F d => ¬Tests k a (nbh F) G.1 := by
    funext G
    exact propext (not_congr ⟨fun h => h.tests, fun h => ⟨G.2.2, h⟩⟩)
  rw [h2]; exact h1

/-- **Lemma 7.7, second part:** the sets `F_j` in the last test may be replaced by any family of at most
`N^J` fixed sets of size `O(k)`. -/
theorem lemma_7_7_family {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a)
    (K J : ℕ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      ∀ {ι : Type} [Fintype ι] (W : ι → Finset V), Fintype.card ι ≤ Fintype.card V ^ J →
      (∀ i, ((W i).card : ℝ) ≤ c * k) →
      Prob.Finite.uProb (fun G : GraphState F d => ¬Tests k a W G.1) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ := by
  obtain ⟨T, hT, h⟩ := random_graph_scale (w := c) ha hc (expo κ) K J
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS ι _ W hι hW => ?_⟩
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  exact h W hs hTt hS (by exact_mod_cast hι) hW

end StsV4.Host

end
