module

public import StsV4.Host.Restricted
public import StsV4.Host.RandomGraph
public import StsV4.Gap.HighMoments

/-!
# Changing the forbidden graph

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The part of Section 7 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760) on switchings of the forbidden graph.

* `mem_host_edge`, `mem_host_two`: a packing in `Ω(F + ab + ce, d)` is a packing in `Ω(F, d⁺)` in which
  the pairs `ab` and `ce` are free.
* `tests_transfer`: a bounded number of changes in `F` and in the free leave.
* `two_pairs_law`: `Z_a(F + ab + ce, d) = (1 + O(k / N)) M(ab, ce) Z_{2a}(F, d⁺)`.
* `lemma_7_5`: **Lemma 7.5**, and `lemma_7_5_pos`, the positivity.
* `corollary_7_6`, `corollary_7_6_small`, `corollary_7_6_normalized`: **Corollary 7.6**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription

/-! ### One more forbidden pair -/

section Edge

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {P : Finset (Finset V)} {d : V → ℕ}
  {a b c e u v : V}

/-- The graph with the single edge `ab`. -/
abbrev one (a b : V) : SimpleGraph V := SimpleGraph.edge a b

lemma one_adj (hab : a ≠ b) : (one a b).Adj u v ↔ s(u, v) = s(a, b) := by
  rw [SimpleGraph.edge_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨Or.inl ⟨rfl, rfl⟩, hab⟩, ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩]

/-- The degree list `d` with `1` added at the points `a` and `b`. -/
def bump (d : V → ℕ) (a b : V) (v : V) : ℕ := d v + if v = a ∨ v = b then 1 else 0

lemma adj_iff_of_pair (G : SimpleGraph V) (h : s(u, v) = s(a, b)) : G.Adj u v ↔ G.Adj a b := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Iff.rfl, G.adj_comm _ _]

lemma freeLeave_edge (hab : a ≠ b) : (freeLeave (F ⊔ one a b) P).Adj u v ↔
    (freeLeave F P).Adj u v ∧ s(u, v) ≠ s(a, b) := by
  change (leaveGraph P).Adj u v ∧ ¬(F.Adj u v ∨ (one a b).Adj u v) ↔
    ((leaveGraph P).Adj u v ∧ ¬F.Adj u v) ∧ _
  rw [one_adj hab]; tauto

lemma freeDeg_edge (hab : a ≠ b) (h : (freeLeave F P).Adj a b) (v : V) :
    freeDeg F P v = bump (freeDeg (F ⊔ one a b) P) a b v := by
  classical
  have h1 : (univ.filter fun w => (freeLeave F P).Adj v w) =
      (univ.filter fun w => (freeLeave (F ⊔ one a b) P).Adj v w) ∪
        univ.filter fun w => s(v, w) = s(a, b) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, freeLeave_edge hab]
    constructor
    · intro h2; by_cases h3 : s(v, w) = s(a, b)
      exacts [Or.inr h3, Or.inl ⟨h2, h3⟩]
    · rintro (h2 | h2)
      exacts [h2.1, (adj_iff_of_pair _ h2).2 h]
  have h2 : Disjoint (univ.filter fun w => (freeLeave (F ⊔ one a b) P).Adj v w)
      (univ.filter fun w => s(v, w) = s(a, b)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact ((freeLeave_edge hab).1 (mem_filter.1 hw).2).2 (mem_filter.1 hw').2
  have h3 : (univ.filter fun w => s(v, w) = s(a, b)).card = if v = a ∨ v = b then 1 else 0 := by
    split_ifs with h4
    · rw [card_eq_one]
      rcases h4 with rfl | rfl
      · exact ⟨b, by ext w; rw [mem_filter, Sym2.congr_right, mem_singleton]; simp⟩
      · exact ⟨a, by
          ext w; rw [mem_filter, Sym2.eq_swap (a := a), Sym2.congr_right, mem_singleton]; simp⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ h5
      rcases Sym2.eq_iff.1 h5 with h6 | h6
      exacts [h4 (Or.inl h6.1), h4 (Or.inr h6.1)]
  have h4 : freeDeg F P v = _ := congrArg Finset.card h1
  rw [h4, card_union_of_disjoint h2, h3]
  rfl

/-- **One forbidden pair:** a packing in `Ω(F + ab, d)` is the same as a packing in `Ω(F, d⁺)` in which
the pair `ab` is free. -/
theorem mem_host_edge (hab : a ≠ b) (hF : ¬F.Adj a b) : P ∈ host (F ⊔ one a b) d ↔
    P ∈ host F (bump d a b) ∧ (freeLeave F P).Adj a b := by
  rw [mem_host, mem_host]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : (freeLeave F P).Adj a b := ⟨h2 (Or.inr ((one_adj hab).2 rfl)), hF⟩
    refine ⟨⟨h1, le_sup_left.trans h2, fun v => ?_⟩, h4⟩
    rw [freeDeg_edge hab h4 v, bump, h3, bump]
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, sup_le h2 fun u v huv => ?_, fun v => ?_⟩
    · exact (adj_iff_of_pair _ ((one_adj hab).1 huv)).2 h4.1
    · have h5 := (freeDeg_edge hab h4 v).symm.trans (h3 v)
      exact Nat.add_right_cancel h5

/-- The four points `a, b, c, e` are different, and `ab, ce` are not in `F`. -/
structure Fresh (F : SimpleGraph V) (a b c e : V) : Prop where
  hab : a ≠ b
  hce : c ≠ e
  hac : a ≠ c
  hae : a ≠ e
  hbc : b ≠ c
  hbe : b ≠ e
  ab : ¬F.Adj a b
  ce : ¬F.Adj c e

lemma Fresh.ne (h : Fresh F a b c e) : s(c, e) ≠ s(a, b) := fun h1 =>
  (Sym2.eq_iff.1 h1).elim (fun h2 => h.hac h2.1.symm) fun h2 => h.hbc h2.1.symm

/-- The graph `F + ab + ce`. -/
abbrev addTwo (F : SimpleGraph V) (a b c e : V) : SimpleGraph V := F ⊔ one a b ⊔ one c e

/-- The list `d⁺`: `1` is added at the four points. -/
abbrev bumpTwo (d : V → ℕ) (a b c e : V) : V → ℕ := bump (bump d c e) a b

/-- The prescription that `ab` and `ce` are free. -/
abbrev twoPairs (a b c e : V) : Prescription V := pair s(a, b) ∪ pair s(c, e)

lemma holds_twoPairs : Holds F P (twoPairs a b c e) ↔
    (freeLeave F P).Adj a b ∧ (freeLeave F P).Adj c e := by
  rw [holds_union, holds_pair, holds_pair]

/-- **Two forbidden pairs.** -/
theorem mem_host_two (h : Fresh F a b c e) : P ∈ host (addTwo F a b c e) d ↔
    P ∈ host F (bumpTwo d a b c e) ∧ Holds F P (twoPairs a b c e) := by
  have h1 : ¬(F ⊔ one a b).Adj c e := fun h1 => h1.elim h.ce fun h2 => h.ne ((one_adj h.hab).1 h2)
  rw [mem_host_edge h.hce h1, mem_host_edge h.hab h.ab, holds_twoPairs, freeLeave_edge h.hab]
  have := h.ne
  tauto

lemma addTwo_adj (h : Fresh F a b c e) :
    (addTwo F a b c e).Adj u v ↔ F.Adj u v ∨ s(u, v) = s(a, b) ∨ s(u, v) = s(c, e) := by
  change (F.Adj u v ∨ (one a b).Adj u v) ∨ (one c e).Adj u v ↔ _
  rw [one_adj h.hab, one_adj h.hce, or_assoc]

lemma freeLeave_two (h : Fresh F a b c e) : (freeLeave (addTwo F a b c e) P).Adj u v ↔
    (freeLeave F P).Adj u v ∧ s(u, v) ≠ s(a, b) ∧ s(u, v) ≠ s(c, e) := by
  rw [freeLeave_edge h.hce, freeLeave_edge h.hab, and_assoc]

lemma bumpTwo_apply (d : V → ℕ) (h : Fresh F a b c e) (v : V) : bumpTwo d a b c e v =
    d v + if v = a ∨ v = b ∨ v = c ∨ v = e then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := h
  unfold bumpTwo bump
  by_cases ha : v = a
  · subst ha; simp [h3, h4]
  by_cases hb : v = b
  · subst hb; simp [h5, h6]
  simp [ha, hb]

lemma bumpTwo_le (d : V → ℕ) (h : Fresh F a b c e) (v : V) :
    d v ≤ bumpTwo d a b c e v ∧ bumpTwo d a b c e v ≤ d v + 1 := by
  rw [bumpTwo_apply d h]; split_ifs <;> omega

lemma twoPairs_compatible (h : Fresh F a b c e) : Compatible F (twoPairs a b c e) := by
  have h1 : (twoPairs a b c e).blockPairs = ∅ := by simp [twoPairs, blockPairs]
  refine ⟨⟨by simp, by simp⟩, ?_, by rw [h1]; simp, fun u v huv => ?_⟩
  · intro f hf
    simp only [free_union, free_pair, mem_union, mem_singleton] at hf
    rcases hf with rfl | rfl
    exacts [by simpa using h.hab, by simpa using h.hce]
  · rw [mem_pairs, h1] at huv
    simp only [free_union, free_pair, mem_union, mem_singleton, notMem_empty, or_false] at huv
    rcases huv with h2 | h2
    exacts [fun h3 => h.ab ((adj_iff_of_pair _ h2).1 h3), fun h3 => h.ce ((adj_iff_of_pair _ h2).1 h3)]

lemma twoPairs_size : (twoPairs a b c e).size ≤ 2 := by
  have := card_union_le ({s(a, b)} : Finset (Sym2 V)) {s(c, e)}
  simpa [size] using this

/-- The main term is the same for the two ways to pair four points. -/
lemma mainTerm_twoPairs (h : Fresh F a b c e) (h' : Fresh F a c b e) (d : V → ℕ) :
    mainTerm F d (twoPairs a b c e) = mainTerm F d (twoPairs a c b e) := by
  have key : ∀ {a b c e : V}, Fresh F a b c e → (twoPairs a b c e).free.card = 2 := by
    intro a b c e h
    rw [free_union, free_pair, free_pair, card_union_of_disjoint, card_singleton, card_singleton]
    exact disjoint_singleton.2 h.ne.symm
  have key2 : ∀ {a b c e : V}, Fresh F a b c e → ∀ v, (twoPairs a b c e).fdeg v =
      if v = a ∨ v = b ∨ v = c ∨ v = e then 1 else 0 := by
    intro a b c e h v
    have h1 : (twoPairs a b c e).free = {s(a, b), s(c, e)} := rfl
    obtain ⟨h2, h3, h4, h5, h6, h7, -, -⟩ := id h
    rw [fdeg, h1, filter_insert, filter_singleton]
    simp only [Sym2.mem_iff]
    by_cases ha : v = a
    · subst ha; simp [h4, h5]
    by_cases hb : v = b
    · subst hb; simp [h6, h7]
    by_cases hc : v = c ∨ v = e
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]
  refine mainTerm_congr (iff_of_true (twoPairs_compatible h) (twoPairs_compatible h')) rfl
    ((key h).trans (key h').symm) fun v => ?_
  rw [key2 h, key2 h']
  congr 1
  apply propext; tauto

/-- The number of packings of a family that satisfy `𝒮`. -/
lemma card_holds (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V))) (S : Prescription V)
    [DecidablePred fun P => Holds F P S] :
    ((𝒬.filter fun P => Holds F P S).card : ℝ) = prob F 𝒬 S * 𝒬.card := by
  have h1 := sum_ind_eq_card F 𝒬 S
  rcases eq_or_ne (𝒬.card : ℝ) 0 with h0 | h0
  · have h2 : 𝒬 = ∅ := by rw [← card_eq_zero]; exact_mod_cast h0
    subst h2; simp
  · rw [prob, div_mul_cancel₀ _ h0, h1]
    congr!

/-- The size of `Ω(F + ab + ce, d)`. -/
lemma card_host_two (h : Fresh F a b c e) (d : V → ℕ) : ((host (addTwo F a b c e) d).card : ℝ) =
    prob F (host F (bumpTwo d a b c e)) (twoPairs a b c e) * (host F (bumpTwo d a b c e)).card := by
  classical
  rw [← card_holds]
  congr 2
  ext P
  rw [mem_host_two h, mem_filter]

end Edge

/-! ### A bounded number of changes in the tests -/

section Transfer

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The fixed sets in the last test may be changed in few points. -/
lemma Tests.change_fixed {ι : Type} {W W' : ι → Finset V} {k R : ℕ} {t a δ : ℝ} {m : ℕ}
    (hs : Scale R t k (Fintype.card V)) {A : SimpleGraph V} (h : Tests k a W A)
    (hW : ∀ i, (W' i \ W i).card ≤ m) (hm : (m : ℝ) ≤ δ * t ^ 14) : Tests k (a + δ) W' A := by
  have hδ0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have h1 : δ * t ^ 14 < 0 := mul_neg_of_neg_of_pos hn (pow_pos hs.pos _)
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have h0 := h.mono (show a ≤ a + δ by linarith)
  refine ⟨h0.rect, h0.rows, fun u i => ?_⟩
  have h1 := h.fixed u i
  rw [hs.rpow_row] at h1 ⊢
  have h2 : (nbh A u ∩ W' i).card ≤ (nbh A u ∩ W i).card + m := by
    refine le_trans (card_le_card (t := (nbh A u ∩ W i) ∪ (W' i \ W i)) fun x hx => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (hW i) _))
    obtain ⟨h3, h4⟩ := mem_inter.1 hx
    by_cases h5 : x ∈ W i
    exacts [mem_union_left _ (mem_inter.2 ⟨h3, h5⟩), mem_union_right _ (mem_sdiff.2 ⟨h4, h5⟩)]
  have h3 : ((nbh A u ∩ W' i).card : ℝ) ≤ (nbh A u ∩ W i).card + m := by exact_mod_cast h2
  linarith

/-- **A bounded number of changes** in the graph and in the forbidden graph. -/
lemma tests_transfer {k R : ℕ} {t a δ : ℝ} (hs : Scale R t k (Fintype.card V))
    {F F' A A' : SimpleGraph V} (h : Tests k a (nbh F) A) (E : Finset (Sym2 V))
    (hA : ∀ u v, s(u, v) ∉ E → (A'.Adj u v ↔ A.Adj u v))
    (hF : ∀ u v, s(u, v) ∉ E → F'.Adj u v → F.Adj u v) (hE : 4 * (E.card : ℝ) ≤ δ * t ^ 14) :
    Tests k (a + δ) (nbh F') A' := by
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have h1 := Tests.perturb hs h (change_card hA) (δ := δ / 2) (by linarith)
  have h2 := h1.change_fixed hs (W' := nbh F') (m := E.card) (δ := δ / 2) (fun i => ?_) (by linarith)
  · rwa [add_assoc, add_halves] at h2
  · refine card_le_card_of_injOn (fun w => s(i, w)) (fun w hw => ?_)
      fun w _ w' _ h3 => Sym2.congr_right.1 h3
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hw
    by_contra h5
    exact h4 (mem_nbh.2 (hF _ _ h5 (mem_nbh.1 h3)))

end Transfer

/-! ### Constants -/

lemma Range.mono {κ c c' : ℝ} {k N : ℕ} (h : Range κ c k N) (hc : c ≤ c') : Range κ c' k N :=
  ⟨h.lo.trans (by gcongr), h.hi.trans (by gcongr)⟩

lemma Setting.mono {V : Type} [Fintype V] {c c' : ℝ} {k : ℕ} {F : SimpleGraph V} {d : V → ℕ}
    (h : Setting c k F d) (hc : c ≤ c') : Setting c' k F d :=
  ⟨fun v => (h.forb v).trans (by gcongr), fun v => (h.deg v).trans hc⟩

/-- In the range `k ≍ N^κ` the number `k` is large, and `k / N`, `k³ / N` are small. -/
lemma Range.small {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (T C : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ k N : ℕ, N₀ ≤ N → Range κ c k N →
      T ≤ k ∧ 1 ≤ k ∧ C * ((k : ℝ) / N) ≤ ε ∧ C * ((k : ℝ) ^ 3 / N) ≤ ε := by
  obtain ⟨N₀, h⟩ := Range.scale hκ hκ1 hc (max T (max 1 (|C| / ε)))
  refine ⟨max N₀ 2, le_max_right _ _, fun k N hN hR => ?_⟩
  obtain ⟨hs, hT⟩ := h k N ((le_max_left _ _).trans hN) hR
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  simp only [max_le_iff] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  have h0 : 0 < t := hs.pos
  have hNp := hs.N_pos
  have htk : t ≤ k := by rw [← hs.pow]; exact le_self_pow₀ h2 (by norm_num)
  have h4 : |C| / t ≤ ε := by rwa [div_le_iff₀ h0, mul_comm, ← div_le_iff₀ hε]
  have key : ∀ y : ℝ, 0 ≤ y → y * t ≤ N → C * (y / N) ≤ ε := by
    intro y hy h5
    refine le_trans ?_ h4
    have h6 : y / N ≤ 1 / t := by rw [div_le_div_iff₀ hNp h0]; linarith
    calc C * (y / N) ≤ |C| * (y / N) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1 / t) := by gcongr
      _ = _ := by ring
  refine ⟨h1.trans htk, by exact_mod_cast h2.trans htk, key _ (Nat.cast_nonneg _) ?_,
    key _ (by positivity) ?_⟩
  · refine le_trans ?_ hs.lo
    rw [← hs.pow]
    calc t ^ 20 * t = t ^ 21 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)
  · refine le_trans ?_ hs.lo
    rw [← hs.pow]
    calc (t ^ 20) ^ 3 * t = t ^ 61 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)

lemma mainTerm_nonneg {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ)
    (S : Prescription V) : 0 ≤ mainTerm F d S := by
  by_cases h : Compatible F S
  · have h1 : 0 ≤ degSum d := sum_nonneg fun v _ => Nat.cast_nonneg _
    rw [mainTerm_of_compatible h]; positivity
  · rw [mainTerm_of_not_compatible h]

/-! ### Two prescribed free pairs -/

section Law

variable {κ c a : ℝ}

lemma setting_bumpTwo {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {F : SimpleGraph V}
    {d : V → ℕ} {p q r s : V} (hS : Setting c k F d) (h : Fresh F p q r s) :
    Setting (c + 1) k F (bumpTwo d p q r s) := by
  refine ⟨fun v => (hS.forb v).trans (by gcongr; linarith), fun v => ?_⟩
  obtain ⟨h1, h2⟩ := bumpTwo_le d h v
  have h1' : (d v : ℝ) ≤ bumpTwo d p q r s v := by exact_mod_cast h1
  have h2' : (bumpTwo d p q r s v : ℝ) ≤ d v + 1 := by exact_mod_cast h2
  have h3 := abs_le.1 (hS.deg v)
  rw [abs_le]; constructor <;> linarith

/-- **The law of two free pairs:** `Z_a(F + pq + rs, d) = (1 + O(k / N)) M(pq, rs) Z_{2a}(F, d⁺)`. -/
theorem two_pairs_law (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → Fresh F p q r s →
      |(Z k a (addTwo F p q r s) d : ℝ) -
          mainTerm F (bumpTwo d p q r s) (twoPairs p q r s) * Z k (2 * a) F (bumpTwo d p q r s)| ≤
        C * (k / Fintype.card V) *
          (mainTerm F (bumpTwo d p q r s) (twoPairs p q r s) * Z k (2 * a) F (bumpTwo d p q r s)) := by
  classical
  have hc1 : 1 ≤ c + 1 := by linarith
  obtain ⟨C₁, N₁, h1⟩ := proposition_7_4 hκ hκ1 hc1 (show 0 < 2 * a by positivity) 2
  obtain ⟨C₂, N₂, h2⟩ := proposition_7_4 hκ hκ1 hc1 (show 0 < a / 2 by positivity) 2
  obtain ⟨N₃, h3⟩ := lemma_7_3 hκ hκ1 hc1 (show 0 < a / 2 by positivity)
    (show 0 < 2 * a by positivity) 1
  obtain ⟨N₄, h4⟩ := Range.scale hκ hκ1 hc (16 / a)
  obtain ⟨N₅, hN₅, h5⟩ := Range.small hκ hκ1 hc 1 1 one_pos
  refine ⟨|C₁| + |C₂| + 1, max N₁ (max N₂ (max N₃ (max N₄ N₅))), by positivity, ?_⟩
  intro V _ _ hN k F d p q r s hR hS hf
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  obtain ⟨hs, hT⟩ := h4 k _ n4 hR
  obtain ⟨-, hk1, -, -⟩ := h5 k _ n5 hR
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hR' := hR.mono (show c ≤ c + 1 by linarith)
  have hS' := setting_bumpTwo hS hf
  set d' := bumpTwo d p q r s with hd'
  set S := twoPairs p q r s with hSdef
  set F' := addTwo F p q r s with hF'
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hNp : 0 < N := hs.N_pos
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN₅.trans n5
  set M := mainTerm F d' S with hM
  have hM0 : 0 ≤ M := mainTerm_nonneg _ _ _
  have ht14 : (16 : ℝ) ≤ a * ((k : ℝ) ^ (1 / 20 : ℝ)) ^ 14 := by
    rw [div_le_iff₀ ha] at hT
    calc (16 : ℝ) ≤ (k : ℝ) ^ (1 / 20 : ℝ) * a := hT
      _ ≤ ((k : ℝ) ^ (1 / 20 : ℝ)) ^ 14 * a := by
          gcongr; exact le_self_pow₀ hs.one_le (by norm_num)
      _ = _ := mul_comm _ _
  -- the two leaves differ in two pairs only
  set E : Finset (Sym2 V) := {s(p, q), s(r, s)} with hE
  have hEc : (E.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  have hAE : ∀ (P : Finset (Finset V)) u v, s(u, v) ∉ E →
      ((freeLeave F' P).Adj u v ↔ (freeLeave F P).Adj u v) := by
    intro P u v huv
    simp only [hE, mem_insert, mem_singleton, not_or] at huv
    rw [hF', freeLeave_two hf]
    simp [huv.1, huv.2]
  have hFE : ∀ u v, s(u, v) ∉ E → (F'.Adj u v ↔ F.Adj u v) := by
    intro u v huv
    simp only [hE, mem_insert, mem_singleton, not_or] at huv
    rw [hF', addTwo_adj hf]
    simp [huv.1, huv.2]
  -- the sandwich
  have hup : (Z k a F' d : ℝ) ≤ prob F (goodHost k (2 * a) F d') S * Z k (2 * a) F d' := by
    rw [Z, Z, ← card_holds]
    refine Nat.cast_le.2 (card_le_card fun P hP => ?_)
    obtain ⟨g1, g2⟩ := mem_goodHost.1 hP
    obtain ⟨g3, g4⟩ := (mem_host_two hf).1 g1
    refine mem_filter.2 ⟨mem_goodHost.2 ⟨g3, ?_⟩, g4⟩
    rw [two_mul]
    exact tests_transfer hs g2 E (fun u v h => (hAE P u v h).symm) (fun u v h => (hFE u v h).2)
      (by linarith)
  have hlow : prob F (goodHost k (a / 2) F d') S * Z k (a / 2) F d' ≤ Z k a F' d := by
    rw [Z, Z, ← card_holds]
    refine Nat.cast_le.2 (card_le_card fun P hP => ?_)
    obtain ⟨g1, g2⟩ := mem_filter.1 hP
    obtain ⟨g3, g4⟩ := mem_goodHost.1 g1
    refine mem_goodHost.2 ⟨(mem_host_two hf).2 ⟨g3, g2⟩, ?_⟩
    have := tests_transfer hs g4 E (hAE P) (fun u v h => (hFE u v h).1) (δ := a / 2)
      (by linarith)
    rwa [add_halves] at this
  have hmono : (Z k (a / 2) F d' : ℝ) ≤ Z k (2 * a) F d' :=
    Nat.cast_le.2 (card_le_card (goodHost_mono (by linarith) F d'))
  have hZ1 : (0 : ℝ) ≤ Z k a F' d := Nat.cast_nonneg _
  have hZh : (0 : ℝ) ≤ Z k (a / 2) F d' := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (Z k (2 * a) F d') with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero] at hup
    rw [h0, le_antisymm hup hZ1]; simp
  have h0' : (0 : ℝ) < Z k (2 * a) F d' := by exact_mod_cast h0
  have g3 := h3 n3 k F d' hR' hS'
  rw [pow_one] at g3
  have hNi : N⁻¹ ≤ k / N := by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) hk1'
  have hhalf : 0 < Z k (a / 2) F d' := by
    have g4 : N⁻¹ * (Z k (2 * a) F d' : ℝ) ≤ 2⁻¹ * Z k (2 * a) F d' := by gcongr
    have g5 : (0 : ℝ) < Z k (a / 2) F d' := by linarith
    exact_mod_cast g5
  have g1 := (abs_le.1 (h1 n1 k F d' hR' hS' h0 S twoPairs_size)).2
  have g2 := (abs_le.1 (h2 n2 k F d' hR' hS' hhalf S twoPairs_size)).1
  set x := (k : ℝ) / N with hx
  have hx0 : 0 ≤ x := by positivity
  set Z₂ : ℝ := (Z k (2 * a) F d' : ℝ) with hZ₂
  set Zh : ℝ := (Z k (a / 2) F d' : ℝ) with hZhd
  have a1 : C₁ * x * M ≤ |C₁| * x * M := by gcongr; exact le_abs_self _
  have a2 : C₂ * x * M ≤ |C₂| * x * M := by gcongr; exact le_abs_self _
  have b1 : prob F (goodHost k (2 * a) F d') S * Z₂ ≤ (M + |C₁| * x * M) * Z₂ := by
    gcongr; linarith
  have b2 : (M - |C₂| * x * M) * Zh ≤ prob F (goodHost k (a / 2) F d') S * Zh := by
    gcongr; linarith
  have b3 : |C₂| * x * M * Zh ≤ |C₂| * x * M * Z₂ := by gcongr
  have b4 : M * (Z₂ - Zh) ≤ M * (x * Z₂) := by
    gcongr; exact g3.trans (by gcongr)
  have b5 : 0 ≤ |C₁| * x * (M * Z₂) := by positivity
  have b6 : 0 ≤ |C₂| * x * (M * Z₂) := by positivity
  have b7 : 0 ≤ x * (M * Z₂) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end Law

/-! ### Lemma 7.5 -/

section Lemma75

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {p q r s : V}

/-- The graph `F₀ = F - pq - rs`. -/
def strip (F : SimpleGraph V) (p q r s : V) : SimpleGraph V := F.deleteEdges {s(p, q), s(r, s)}

lemma strip_adj {u v : V} : (strip F p q r s).Adj u v ↔
    F.Adj u v ∧ s(u, v) ≠ s(p, q) ∧ s(u, v) ≠ s(r, s) := by
  simp [strip, SimpleGraph.deleteEdges_adj]

/-- The setting of Lemma 7.5: `pq, rs ∈ F` and `pr, qs ∉ F`, for four different points. In terms of
`CanSwitch` this is a switching of `F` without further forbidden pairs. -/
abbrev Legal (F : SimpleGraph V) (p q r s : V) : Prop := CanSwitch ⊥ F p q r s

lemma Legal.of (h1 : F.Adj p q) (h2 : F.Adj r s) (h3 : p ≠ r) (h4 : q ≠ s) (h5 : ¬F.Adj p r)
    (h6 : ¬F.Adj q s) : Legal F p q r s := ⟨h1, h2, h3, h4, h5, h6, id, id⟩

lemma fresh_strip (h : Legal F p q r s) : Fresh (strip F p q r s) p q r s :=
  ⟨h.ab.ne, h.ce.ne, h.hac, h.hae, h.hbc, h.hbe, fun h1 => (strip_adj.1 h1).2.1 rfl,
    fun h1 => (strip_adj.1 h1).2.2 rfl⟩

lemma fresh_strip' (h : Legal F p q r s) : Fresh (strip F p q r s) p r q s :=
  ⟨h.hac, h.hbe, h.ab.ne, h.hae, h.hbc.symm, h.ce.ne, fun h1 => h.ac (strip_adj.1 h1).1,
    fun h1 => h.be (strip_adj.1 h1).1⟩

lemma addTwo_strip (h : Legal F p q r s) : addTwo (strip F p q r s) p q r s = F := by
  ext u v
  rw [addTwo_adj (fresh_strip h), strip_adj]
  constructor
  · rintro (h1 | h1 | h1)
    exacts [h1.1, (adj_iff_of_pair F h1).2 h.ab, (adj_iff_of_pair F h1).2 h.ce]
  · intro h1; tauto

lemma addTwo_strip' (h : Legal F p q r s) :
    addTwo (strip F p q r s) p r q s = sw F p q r s := by
  ext u v
  rw [addTwo_adj (fresh_strip' h), strip_adj]
  change _ ↔ (F.Adj u v ∧ s(u, v) ≠ s(p, q) ∧ s(u, v) ≠ s(r, s)) ∨
    (u ≠ v ∧ (s(u, v) = s(p, r) ∨ s(u, v) = s(q, s)))
  refine or_congr Iff.rfl ⟨fun h1 => ⟨?_, h1⟩, fun h1 => h1.2⟩
  rintro rfl
  rcases h1 with h1 | h1 <;> rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  exacts [h.hac (h2.symm.trans h3), h.hac (h3.symm.trans h2), h.hbe (h2.symm.trans h3),
    h.hbe (h3.symm.trans h2)]

lemma bumpTwo_comm (h : Legal F p q r s) (d : V → ℕ) : bumpTwo d p r q s = bumpTwo d p q r s := by
  funext v
  rw [bumpTwo_apply d (fresh_strip h), bumpTwo_apply d (fresh_strip' h)]
  congr 2
  apply propext; tauto

lemma forbDeg_mono {F G : SimpleGraph V} (h : F ≤ G) (v : V) : forbDeg F v ≤ forbDeg G v := by
  classical
  exact card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 hw).2⟩

lemma strip_le : strip F p q r s ≤ F := fun _ _ h => (strip_adj.1 h).1

lemma setting_strip {c : ℝ} {k : ℕ} {d : V → ℕ} (h : Setting c k F d) :
    Setting c k (strip F p q r s) d :=
  ⟨fun v => (Nat.cast_le.2 (forbDeg_mono strip_le v)).trans (h.forb v), h.deg⟩

/-- Two numbers close to the same number are close to each other. -/
lemma close_of_common {x y X e : ℝ} (hX : 0 ≤ X) (he : e ≤ 1 / 2) (h1 : |x - X| ≤ e * X)
    (h2 : |y - X| ≤ e * X) (he0 : 0 ≤ e) : |y - x| ≤ 2 * e * (y + x) := by
  rw [abs_le] at h1 h2
  have h3 : e * X ≤ 1 / 2 * X := by gcongr
  have h4 : X ≤ y + x := by linarith [h1.1, h2.1]
  have h5 : 2 * e * X ≤ 2 * e * (y + x) := by gcongr
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Lemma75

/-- **Lemma 7.5.** Let `0 < κ ≤ 1/200`, `k ≍ N^κ`, and let `F, d` satisfy (7.1). Let `F'` arise from `F` by
the replacement of the edges `pq, rs` by the pairs `pr, qs`, which are not in `F`. Then
`|Z_a(F', d) - Z_a(F, d)| ≤ C (k / N) (Z_a(F', d) + Z_a(F, d))`. The paper has `a = 1`. -/
theorem lemma_7_5 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → Legal F p q r s →
      |(Z k a (sw F p q r s) d : ℝ) - Z k a F d| ≤
        C * (k / Fintype.card V) * (Z k a (sw F p q r s) d + Z k a F d) := by
  obtain ⟨C, N₁, hC, h⟩ := two_pairs_law hκ hκ1 hc ha
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc 1 C (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨2 * C, max N₁ N₂, by positivity, fun {V} _ _ hN k F d p q r s hR hS hL => ?_⟩
  obtain ⟨-, -, h3, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  have g1 := h ((le_max_left _ _).trans hN) k _ d p q r s hR (setting_strip hS) (fresh_strip hL)
  have g2 := h ((le_max_left _ _).trans hN) k _ d p r q s hR (setting_strip hS) (fresh_strip' hL)
  rw [addTwo_strip hL] at g1
  rw [addTwo_strip' hL, bumpTwo_comm hL,
    ← mainTerm_twoPairs (fresh_strip hL) (fresh_strip' hL)] at g2
  have g3 := close_of_common (mul_nonneg (mainTerm_nonneg _ _ _) (Nat.cast_nonneg _)) h3 g1 g2
    (by positivity)
  rwa [← mul_assoc] at g3

/-- **Lemma 7.5, positivity:** a switching of `F` preserves `Z_a(F, d) > 0`. -/
theorem lemma_7_5_pos {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → Legal F p q r s → (0 < Z k a (sw F p q r s) d ↔ 0 < Z k a F d) := by
  obtain ⟨C, N₁, hC, h⟩ := lemma_7_5 hκ hκ1 hc ha
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc 1 C (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max N₁ N₂, fun {V} _ _ hN k F d p q r s hR hS hL => ?_⟩
  obtain ⟨-, -, h3, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  have g1 := h ((le_max_left _ _).trans hN) k F d p q r s hR hS hL
  have key : ∀ x y : ℕ, |(x : ℝ) - y| ≤ C * (k / Fintype.card V) * (x + y) → (x = 0 ↔ y = 0) := by
    intro x y hxy
    have h4 : |(x : ℝ) - y| ≤ 1 / 2 * (x + y) := hxy.trans (by gcongr)
    rw [abs_le] at h4
    constructor
    · rintro rfl
      have h5 : (y : ℝ) ≤ 0 := by push_cast at h4; linarith [h4.1]
      exact_mod_cast le_antisymm h5 (Nat.cast_nonneg _)
    · rintro rfl
      have h5 : (x : ℝ) ≤ 0 := by push_cast at h4; linarith [h4.2]
      exact_mod_cast le_antisymm h5 (Nat.cast_nonneg _)
  have h4 := key _ _ g1
  omega

/-! ### Corollary 7.6 -/

section Cor76

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {D : ι → V → ℕ}

lemma uni_adj {x : ι → SimpleGraph V} {u v : V} :
    (Gap.uni F x).Adj u v ↔ F.Adj u v ∨ ∃ i, (x i).Adj u v := Iff.rfl

/-- The degrees of the union. -/
lemma forbDeg_uni_le {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) (v : V) :
    forbDeg (Gap.uni F x) v ≤ forbDeg F v + ∑ i, D i v := by
  classical
  have h1 : (univ.filter fun w => (Gap.uni F x).Adj v w) ⊆
      (univ.filter fun w => F.Adj v w) ∪ univ.biUnion fun i => univ.filter fun w => (x i).Adj v w := by
    intro w hw
    rcases uni_adj.1 (mem_filter.1 hw).2 with h | ⟨i, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · unfold forbDeg; congr!
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← hx.1 i v, Gap.deg]

/-- A switching of one graph of the tuple is a switching of the union. -/
lemma uni_switch {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) {i : ι} {p q r s : V}
    (h : Gap.Switchable F x i p q r s) : Legal (Gap.uni F x) p q r s ∧
      Gap.uni F (Function.update x i (Gap.repl (x i) p q r s)) = sw (Gap.uni F x) p q r s := by
  refine ⟨Legal.of (Or.inr ⟨i, h.ab⟩) (Or.inr ⟨i, h.cd⟩) h.hac h.hbd h.ac h.bd, ?_⟩
  have h1 : ∀ {u v}, F.Adj u v ∨ (∃ j, j ≠ i ∧ (x j).Adj u v) →
      s(u, v) ≠ s(p, q) ∧ s(u, v) ≠ s(r, s) := by
    intro u v h2
    have h3 : ¬(x i).Adj u v := by
      intro h4
      rcases h2 with h2 | ⟨j, hj, h2⟩
      exacts [hx.2.2 i u v h4 h2, hx.2.1 j i hj u v h2 h4]
    exact ⟨fun h4 => h3 ((adj_iff_of_pair _ h4).2 h.ab), fun h4 => h3 ((adj_iff_of_pair _ h4).2 h.cd)⟩
  ext u v
  change (F.Adj u v ∨ ∃ j, (Function.update x i (Gap.repl (x i) p q r s) j).Adj u v) ↔
    ((F.Adj u v ∨ ∃ j, (x j).Adj u v) ∧ s(u, v) ≠ s(p, q) ∧ s(u, v) ≠ s(r, s)) ∨
      (u ≠ v ∧ (s(u, v) = s(p, r) ∨ s(u, v) = s(q, s)))
  constructor
  · rintro (h2 | ⟨j, h2⟩)
    · exact Or.inl ⟨Or.inl h2, h1 (Or.inl h2)⟩
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl ⟨Or.inr ⟨j, h2.1⟩, h2.2⟩, Or.inr h2]
      · rw [Function.update_of_ne hj] at h2
        exact Or.inl ⟨Or.inr ⟨j, h2⟩, h1 (Or.inr ⟨j, hj, h2⟩)⟩
  · rintro (⟨h2 | ⟨j, h2⟩, h3⟩ | h2)
    · exact Or.inl h2
    · by_cases hj : j = i
      · subst hj
        exact Or.inr ⟨j, by rw [Function.update_self]; exact Or.inl ⟨h2, h3⟩⟩
      · exact Or.inr ⟨j, by rw [Function.update_of_ne hj]; exact h2⟩
    · exact Or.inr ⟨i, by rw [Function.update_self]; exact Or.inr h2⟩

/-- The constant of (7.1) for the union of `Q` graphs. -/
noncomputable def uniConst (c : ℝ) (Q : ℕ) : ℝ := c + Q * (1 + c)

lemma le_uniConst {c : ℝ} (hc : 1 ≤ c) (Q : ℕ) : c ≤ uniConst c Q := by
  have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  unfold uniConst; nlinarith

/-- The union satisfies (7.1). -/
lemma forb_uni {c : ℝ} (hc : 1 ≤ c) {Q k : ℕ} (hQ : Fintype.card ι ≤ Q) (hk : 1 ≤ k)
    (hF : ∀ v, (forbDeg F v : ℝ) ≤ c * k) (hD : ∀ i v, |(D i v : ℝ) - k| ≤ c)
    {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) (v : V) :
    (forbDeg (Gap.uni F x) v : ℝ) ≤ uniConst c Q * k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (forbDeg (Gap.uni F x) v : ℝ) ≤ forbDeg F v + ∑ i, (D i v : ℝ) := by
    exact_mod_cast forbDeg_uni_le hx v
  have h2 : ∑ i, (D i v : ℝ) ≤ Q * ((1 + c) * k) := by
    calc ∑ i, (D i v : ℝ) ≤ ∑ _i : ι, (1 + c) * k := by
          refine sum_le_sum fun i _ => ?_
          have := (abs_le.1 (hD i v)).2
          nlinarith
      _ = Fintype.card ι * ((1 + c) * k) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have h3 := hF v
  unfold uniConst
  linarith

end Cor76

/-- The normalized moments, from `MomentBounds`. -/
lemma moments_normalized {X : Type} [Fintype X] {ψ : X → ℝ} {ε : ℝ} (h : Gap.MomentBounds ψ ε)
    {s : ℕ} (hs : s ∈ ({2, 4, 8} : Finset ℕ)) :
    1 ≤ Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) ∧
      Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) ≤ 1 + ε := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h3 s hs
  have h1 : Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) =
      Gap.mean (fun x => ψ x ^ s) / Gap.mean ψ ^ s := by
    rw [div_eq_inv_mul, ← Gap.mean_const_mul]
    congr 1
    funext x
    rw [div_pow, div_eq_inv_mul]
  rw [h1]
  exact ⟨(one_le_div (pow_pos h2 _)).2 h4, (div_le_iff₀ (pow_pos h2 _)).2 h5⟩

/-- **Corollary 7.6.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`. Consider at most `Q` disjoint graphs with
prescribed degrees `k + O(1)` that avoid a graph `F` of maximum degree `O(k)`, under the uniform law, and
let `𝖹 = Z_a(G_1 + ⋯ + G_q + F, d)`. If `𝖹` is not identically zero, then it is positive everywhere, and
`𝔼 𝖹^s = (1 + O(k³ / N)) (𝔼 𝖹)^s` for `s = 2, 4, 8`. -/
theorem corollary_7_6 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) (Q : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      (∃ x : Gap.Tuple F D, Z k a (Gap.uni F x.1) d ≠ 0) →
      Gap.MomentBounds (fun x : Gap.Tuple F D => (Z k a (Gap.uni F x.1) d : ℝ))
        (C * (k ^ 3 / Fintype.card V)) := by
  have hc' := le_uniConst hc Q
  obtain ⟨C, N₁, hC, h⟩ := lemma_7_5 hκ hκ1 (hc.trans hc') ha
  set A := ⌈c⌉₊ + 2 with hA
  have hAc : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hAr : (A : ℝ) = ⌈c⌉₊ + 2 := by rw [hA]; push_cast; ring
  have hKC := (Gap.momentConst_spec A Q hC 3).2.1
  set K := Gap.momentConst A Q C 3 with hK
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc (2 * c) K one_pos
  refine ⟨K, max N₁ N₂, by linarith, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd ⟨x₀, hx₀⟩
  obtain ⟨h3, h4, -, h5⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h4
  have hNp : (0 : ℝ) < Fintype.card V := by
    by_contra h0
    have h6 : (Fintype.card V : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    have h7 : Fintype.card V = 0 := by exact_mod_cast h6
    have h8 := hR.lo
    rw [h6, Real.zero_rpow hκ.ne'] at h8
    have h9 := hR.hi
    rw [h6, Real.zero_rpow hκ.ne', mul_zero] at h9
    linarith
  have hG : Gap.Range A Q k F D := by
    refine ⟨by omega, h4, hQ, fun i v => ?_, fun i v => ?_, fun v => ?_⟩
    · have h6 := (abs_le.1 (hD i v)).1
      have h7 : (k : ℝ) ≤ A * D i v := by
        have h8 : (k : ℝ) / 2 ≤ D i v := by linarith
        have h9 : (2 : ℝ) ≤ A := by rw [hAr]; linarith [(Nat.cast_nonneg ⌈c⌉₊ : (0 : ℝ) ≤ _)]
        nlinarith
      exact_mod_cast h7
    · have h6 := (abs_le.1 (hD i v)).2
      have h7 : (D i v : ℝ) ≤ A * k := by rw [hAr]; nlinarith
      exact_mod_cast h7
    · have h6 := hF v
      have h7 : (forbDeg F v : ℝ) ≤ A * k := by rw [hAr]; nlinarith
      have h8 : forbDeg F v ≤ A * k := by exact_mod_cast h7
      refine le_trans (le_of_eq ?_) h8
      unfold Gap.deg forbDeg; congr!
  refine Gap.moments_tuple hG hC ?_ (fun x => Nat.cast_nonneg _)
    ⟨x₀, by exact_mod_cast hx₀⟩ ?_
  · rw [← mul_div_assoc, div_le_one hNp] at h5; exact h5
  · rintro x y ⟨i, p, q, r, s, hsw, hy⟩
    obtain ⟨hL, he⟩ := uni_switch x.2 hsw
    have g1 := h ((le_max_left _ _).trans hN) k (Gap.uni F x.1) d p q r s (hR.mono hc')
      ⟨forb_uni hc hQ h4 hF hD x.2, fun v => (hd v).trans hc'⟩ hL
    rw [← he, ← hy] at g1
    rw [abs_sub_comm, add_comm]
    exact g1

/-- **Corollary 7.6 with `1 + o(1)`:** all errors are at most `ε` for `N ≥ N₀(ε)`. -/
theorem corollary_7_6_small {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a)
    (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      (∃ x : Gap.Tuple F D, Z k a (Gap.uni F x.1) d ≠ 0) →
      Gap.MomentBounds (fun x : Gap.Tuple F D => (Z k a (Gap.uni F x.1) d : ℝ)) ε := by
  obtain ⟨C, N₁, -, h⟩ := corollary_7_6 hκ hκ1 hc ha Q
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc 1 C hε
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd hne
  obtain ⟨-, -, -, h5⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  obtain ⟨g1, g2, g3⟩ := h ((le_max_left _ _).trans hN) hQ k F D d hR hF hD hd hne
  exact ⟨g1, g2, fun s hs => ⟨(g3 s hs).1, (g3 s hs).2.trans (by gcongr)⟩⟩

/-- **Corollary 7.6 in the form of the paper:** `𝖹 > 0` everywhere, and
`𝔼 (𝖹 / 𝔼 𝖹)^s = 1 + o(1)` for `s = 2, 4, 8`. -/
theorem corollary_7_6_normalized {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c)
    (ha : 0 < a) (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      (∃ x : Gap.Tuple F D, Z k a (Gap.uni F x.1) d ≠ 0) →
      let ψ := fun x : Gap.Tuple F D => (Z k a (Gap.uni F x.1) d : ℝ)
      (∀ x, 0 < ψ x) ∧ ∀ s ∈ ({2, 4, 8} : Finset ℕ),
        |Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) - 1| ≤ ε := by
  obtain ⟨N₀, h⟩ := corollary_7_6_small hκ hκ1 hc ha Q hε
  refine ⟨N₀, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd hne ψ
  have h1 := h hN hQ k F D d hR hF hD hd hne
  refine ⟨h1.1, fun s hs => ?_⟩
  obtain ⟨h2, h3⟩ := moments_normalized h1 hs
  rw [abs_le]; constructor <;> linarith

end StsV4.Host

end
