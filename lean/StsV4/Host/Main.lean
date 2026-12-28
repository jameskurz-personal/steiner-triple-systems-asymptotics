module

public import StsV4.Host.Law
public import StsV4.PatternLemma
public import StsV4.Existence.Kirkman

/-!
# The concentration of `W(T_1, T_2)`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proposition 7.13 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

* `host_switch`: the analogue of Lemma 7.5 for all of `Ω(F, d)`, from Theorem 7.1. It contains the step
  `W > 0 ⇒ Ω(F_0, d⁺) ≠ ∅`.
* `pairW`, `Groups`, `pairW_ratio`: the ratio (7.17) for every switching of a pair.
* `proposition_7_13`: **Proposition 7.13** for degree lists that are constant outside `O(k²)` points.
* `groupDeg`, `exists_pair`: the degree lists of the three groups of a reserve pattern, and `W > 0` for
  some pair, from Kirkman's theorem and the pattern lemma.
* `proposition_7_13_reserve`, `proposition_7_13_floor`: **Proposition 7.13** for reserve patterns.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription

/-! ### Switching the forbidden graph for all packings -/

section Strip

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {p q r s : V}

lemma forbDeg_strip {v : V} (h : v ∉ ({p, q, r, s} : Finset V)) :
    forbDeg (strip F p q r s) v = forbDeg F v := by
  classical
  simp only [mem_insert, mem_singleton, not_or] at h
  unfold forbDeg
  congr 1
  ext w
  rw [mem_filter, mem_filter, strip_adj]
  refine and_congr_right fun _ => ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun h2 => ?_, fun h2 => ?_⟩⟩
  · rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    exacts [h.1 h3, h.2.1 h3]
  · rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    exacts [h.2.2.1 h3, h.2.2.2 h3]

lemma nearConstant_strip {c : ℝ} {k : ℕ} {d : V → ℕ} (hk : 1 ≤ k) (h : NearConstant c k F d)
    (hL : Legal F p q r s) : NearConstant (c + 4) k (strip F p q r s) (bumpTwo d p q r s) := by
  obtain ⟨f₀, d₀, X, h1, h2⟩ := h
  refine ⟨f₀, d₀, X ∪ {p, q, r, s}, ?_, fun v hv => ?_⟩
  · have h3 : (X ∪ {p, q, r, s}).card ≤ X.card + 4 :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_le_four _)
    have h4 : ((X ∪ {p, q, r, s}).card : ℝ) ≤ X.card + 4 := by exact_mod_cast h3
    have h5 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
    linarith
  · rw [mem_union, not_or] at hv
    obtain ⟨h3, h4⟩ := h2 v hv.1
    refine ⟨(forbDeg_strip hv.2).trans h3, ?_⟩
    have h5 := hv.2
    simp only [mem_insert, mem_singleton, not_or] at h5
    rw [bumpTwo_apply d (fresh_strip hL), h4]
    simp [h5]

end Strip

/-- **The number of all packings under a switching of the forbidden graph.** If Theorem 7.1 holds, then
`| |Ω(F', d)| - |Ω(F, d)| | ≤ C (k / N) (|Ω(F', d)| + |Ω(F, d)|)` for every legal switching `F → F'`. If
`Ω(F_0, d⁺)` is empty, both counts vanish. -/
theorem host_switch {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hlaw : HostLaw κ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → NearConstant c k F d → Legal F p q r s →
      |((host (sw F p q r s) d).card : ℝ) - (host F d).card| ≤
        C * (k / Fintype.card V) * ((host (sw F p q r s) d).card + (host F d).card) := by
  obtain ⟨C, N₁, hC, h⟩ := hlaw (c + 4) (by linarith) 2
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc 1 C (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨2 * C, max N₁ N₂, by positivity, fun {V} _ _ hN k F d p q r s hR hS hnc hL => ?_⟩
  obtain ⟨-, hk1, h3, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  have e1 := card_host_two (fresh_strip hL) d
  have e2 := card_host_two (fresh_strip' hL) d
  rw [addTwo_strip hL] at e1
  rw [addTwo_strip' hL, bumpTwo_comm hL] at e2
  set F₀ := strip F p q r s with hF₀
  set d' := bumpTwo d p q r s with hd'
  rcases (host F₀ d').eq_empty_or_nonempty with h0 | hne
  · rw [e1, e2, h0]; simp
  have hS' : Setting (c + 4) k F₀ d' :=
    (setting_bumpTwo (setting_strip hS) (fresh_strip hL)).mono (by linarith)
  have hlaw' := h ((le_max_left _ _).trans hN) k F₀ d' (hR.mono (by linarith)) hS'
    (nearConstant_strip hk1 hnc hL) hne
  have g1 := hlaw' (twoPairs p q r s) twoPairs_size
  have g2 := hlaw' (twoPairs p r q s) twoPairs_size
  rw [← mainTerm_twoPairs (fresh_strip hL) (fresh_strip' hL)] at g2
  have hn : (0 : ℝ) ≤ (host F₀ d').card := Nat.cast_nonneg _
  have hM := mainTerm_nonneg F₀ d' (twoPairs p q r s)
  have key : ∀ x : ℝ, |x - mainTerm F₀ d' (twoPairs p q r s)| ≤
      C * (k / Fintype.card V) * mainTerm F₀ d' (twoPairs p q r s) →
      |x * (host F₀ d').card - mainTerm F₀ d' (twoPairs p q r s) * (host F₀ d').card| ≤
        C * (k / Fintype.card V) * (mainTerm F₀ d' (twoPairs p q r s) * (host F₀ d').card) := by
    intro x hx
    rw [← sub_mul, abs_mul, abs_of_nonneg hn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx hn
  have g3 := close_of_common (mul_nonneg hM hn) h3 (key _ g1) (key _ g2) (by positivity)
  rw [← e1, ← e2] at g3
  rwa [← mul_assoc] at g3

/-! ### The number `W(T_1, T_2)` -/

section Pairs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The number `W(T_1, T_2) = |Ω(T_1 + T_2, d^{(3)})|`.** -/
noncomputable def pairW (d₃ : V → ℕ) (T : SimpleGraph V × SimpleGraph V) : ℕ :=
  (host (T.1 ⊔ T.2) d₃).card

/-- The degree lists of the three groups are `k + O(1)`, and constant outside `O(k²)` points. -/
structure Groups (c : ℝ) (k : ℕ) (d : Fin 3 → V → ℕ) : Prop where
  deg : ∀ i v, |(d i v : ℝ) - k| ≤ c
  const : ∃ (e : Fin 3 → ℕ) (X : Finset V), (X.card : ℝ) ≤ c * k ^ 2 ∧ ∀ v ∉ X, ∀ i, d i v = e i

lemma uni_pair {d₁ d₂ : V → ℕ} (x : Gap.Tuple (⊥ : SimpleGraph V) ![d₁, d₂]) :
    Gap.uni ⊥ x.1 = (Gap.pairEquiv ⊥ d₁ d₂ x).1.1 ⊔ (Gap.pairEquiv ⊥ d₁ d₂ x).1.2 := by
  ext u v
  rw [uni_adj, Fin.exists_fin_two]
  change (False ∨ _) ↔ _
  rw [false_or]
  rfl

lemma forbDeg_pair {d₁ d₂ : V → ℕ} (T : Gap.PairClass (⊥ : SimpleGraph V) d₁ d₂) (v : V) :
    forbDeg (T.1.1 ⊔ T.1.2) v = d₁ v + d₂ v := by
  classical
  have h1 : (univ.filter fun w => (T.1.1 ⊔ T.1.2).Adj v w) =
      (univ.filter fun w => T.1.1.Adj v w) ∪ univ.filter fun w => T.1.2.Adj v w := by
    ext w; simp
  have h2 : Disjoint (univ.filter fun w => T.1.1.Adj v w) (univ.filter fun w => T.1.2.Adj v w) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact T.2.2.1 v w (mem_filter.1 hw).2 (mem_filter.1 hw').2
  have h3 : forbDeg (T.1.1 ⊔ T.1.2) v =
      ((univ.filter fun w => T.1.1.Adj v w) ∪ univ.filter fun w => T.1.2.Adj v w).card := by
    rw [← h1, forbDeg]; congr!
  rw [h3, card_union_of_disjoint h2, ← T.2.1.1 v, ← T.2.1.2 v]
  rfl

/-- The constant of (7.1) for `T_1 + T_2`. -/
lemma pair_setting {c : ℝ} (hc : 1 ≤ c) {k : ℕ} (hk : 1 ≤ k) {d : Fin 3 → V → ℕ} (h : Groups c k d)
    (T : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1)) :
    Setting (2 + 2 * c) k (T.1.1 ⊔ T.1.2) (d 2) ∧ NearConstant (2 + 2 * c) k (T.1.1 ⊔ T.1.2) (d 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨⟨fun v => ?_, fun v => (h.deg 2 v).trans (by linarith)⟩, ?_⟩
  · rw [forbDeg_pair T v]
    have h1 := (abs_le.1 (h.deg 0 v)).2
    have h2 := (abs_le.1 (h.deg 1 v)).2
    push_cast
    nlinarith
  · obtain ⟨e, X, h1, h2⟩ := h.const
    refine ⟨e 0 + e 1, e 2, X, h1.trans (by gcongr; linarith), fun v hv => ⟨?_, h2 v hv 2⟩⟩
    rw [forbDeg_pair T v, h2 v hv 0, h2 v hv 1]

end Pairs

/-- **The ratio (7.17):** `W(T_1', T_2') = (1 + O(k / N)) W(T_1, T_2)` for every switching of a pair of
disjoint graphs, in the symmetric form. -/
theorem pairW_ratio {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hlaw : HostLaw κ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (d : Fin 3 → V → ℕ), Range κ c k (Fintype.card V) → Groups c k d →
      ∀ T T' : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1), Gap.PairSwitch ⊥ T.1 T'.1 →
      |(pairW (d 2) T'.1 : ℝ) - pairW (d 2) T.1| ≤
        C * (k / Fintype.card V) * (pairW (d 2) T'.1 + pairW (d 2) T.1) := by
  obtain ⟨C, N₁, hC, h⟩ := host_switch hκ hκ1 hlaw (show 1 ≤ 2 + 2 * c by linarith)
  obtain ⟨N₂, -, h2⟩ := Range.small hκ hκ1 hc 1 1 one_pos
  refine ⟨C, max N₁ N₂, hC, fun {V} _ _ hN k d hR hG T T' hsw => ?_⟩
  obtain ⟨-, hk1, -, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  obtain ⟨x, rfl⟩ := (Gap.pairEquiv ⊥ (d 0) (d 1)).surjective T
  obtain ⟨y, rfl⟩ := (Gap.pairEquiv ⊥ (d 0) (d 1)).surjective T'
  obtain ⟨i, p, q, r, s, h3, h4⟩ := (Gap.pairSwitch_iff x y).1 hsw
  obtain ⟨hL, he⟩ := uni_switch x.2 h3
  obtain ⟨g1, g2⟩ := pair_setting hc hk1 hG (Gap.pairEquiv ⊥ (d 0) (d 1) x)
  unfold pairW
  rw [← uni_pair, ← uni_pair, h4, he]
  rw [← uni_pair] at g1 g2
  exact h ((le_max_left _ _).trans hN) k _ (d 2) p q r s (hR.mono (by linarith)) g1 g2 hL

/-- **Proposition 7.13.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, let the degree lists of the three groups be
`k + O(1)` and constant outside `O(k²)` points, and let `W(T_1, T_2) > 0` for some disjoint pair. Then
`W > 0` for all disjoint pairs, `W` changes by a factor `1 + O(k / N)` under every switching, and
`𝔼 (W / w)^4 = 1 + O(k³ / N)` for `w = 𝔼 W`. -/
theorem proposition_7_13 {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hlaw : HostLaw κ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (d : Fin 3 → V → ℕ), Range κ c k (Fintype.card V) → Groups c k d →
      (∃ T : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1), 0 < pairW (d 2) T.1) →
      let W := fun T : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1) => (pairW (d 2) T.1 : ℝ)
      (∀ T, 0 < W T) ∧ 0 < Gap.mean W ∧
        (∀ T T' : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1), Gap.PairSwitch ⊥ T.1 T'.1 →
          |W T' / W T - 1| ≤ C * (k / Fintype.card V)) ∧
        1 ≤ Gap.mean (fun T => (W T / Gap.mean W) ^ 4) ∧
        Gap.mean (fun T => (W T / Gap.mean W) ^ 4) ≤ 1 + C * (k ^ 3 / Fintype.card V) := by
  obtain ⟨C, N₁, hC, h⟩ := pairW_ratio hκ hκ1 hlaw hc
  set A := ⌈c⌉₊ + 2 with hA
  have hAc : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  have hAr : (A : ℝ) = ⌈c⌉₊ + 2 := by rw [hA]; push_cast; ring
  have hKC := (Gap.momentConst_spec A 2 (show 0 ≤ 4 * C by positivity) 3).2.1
  set K := Gap.momentConst A 2 (4 * C) 3 with hK
  obtain ⟨N₂, hN₂, h2⟩ := Range.small hκ hκ1 hc (2 * c) K one_pos
  obtain ⟨N₃, -, h3⟩ := Range.small hκ hκ1 hc 1 C (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨K, max N₁ (max N₂ N₃), by linarith, ?_⟩
  intro V _ _ hN k d hR hG hne W
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  obtain ⟨hck, hk1, -, hsm⟩ := h2 k _ n2 hR
  obtain ⟨-, -, hCs, -⟩ := h3 k _ n3 hR
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hNp : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have hW0 : ∀ T, 0 ≤ W T := fun T => Nat.cast_nonneg _
  have hlow : ∀ i v, k ≤ A * d i v := by
    intro i v
    have h6 := (abs_le.1 (hG.deg i v)).1
    have h7 : (k : ℝ) ≤ A * d i v := by
      have h8 : (k : ℝ) / 2 ≤ d i v := by linarith
      have h9 : (2 : ℝ) ≤ A := by rw [hAr]; linarith [(Nat.cast_nonneg ⌈c⌉₊ : (0 : ℝ) ≤ _)]
      nlinarith
    exact_mod_cast h7
  have hup : ∀ i v, d i v ≤ A * k := by
    intro i v
    have h6 := (abs_le.1 (hG.deg i v)).2
    have h7 : (d i v : ℝ) ≤ A * k := by rw [hAr]; nlinarith
    exact_mod_cast h7
  set x := C * ((k : ℝ) / Fintype.card V) with hx
  have hx0 : 0 ≤ x := by positivity
  have hratio : ∀ T T' : Gap.PairClass (⊥ : SimpleGraph V) (d 0) (d 1), Gap.PairSwitch ⊥ T.1 T'.1 →
      W T' ≤ (1 + 4 * x) * W T ∧ W T ≤ (1 + 4 * x) * W T' := by
    intro T T' hT
    have h4 := abs_le.1 (h n1 k d hR hG T T' hT)
    have h5 := hW0 T
    have h6 := hW0 T'
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b - a ≤ x * (b + a) → b ≤ (1 + 4 * x) * a := by
      intro a b ha hb hab
      have h7 : (1 - x) * b ≤ (1 + x) * a := by linarith
      have h8 : (1 + x) ≤ (1 - x) * (1 + 4 * x) := by nlinarith
      have h9 : (1 - x) * b ≤ (1 - x) * ((1 + 4 * x) * a) := by
        rw [← mul_assoc]; exact h7.trans (by gcongr)
      exact le_of_mul_le_mul_left h9 (by linarith)
    exact ⟨key _ _ h5 h6 h4.2, key _ _ h6 h5 (by linarith [h4.1])⟩
  have hmom := Gap.moments_pair (A := A) (by omega) hk1 (hlow 0) (hup 0) (hlow 1) (hup 1)
    (fun v => by
      have : Gap.deg (⊥ : SimpleGraph V) v = 0 := by simp [Gap.deg]
      rw [this]; exact Nat.zero_le _) (show 0 ≤ 4 * C by positivity)
    (by rw [← mul_div_assoc, div_le_one hNp] at hsm; exact hsm) hW0
    (by obtain ⟨T, hT⟩ := hne; exact ⟨T, Nat.cast_pos.2 hT⟩)
    (fun T T' hT => by
      have := hratio T T' hT
      rw [hx, ← mul_assoc] at this
      exact this)
  have hpos := hmom.1
  obtain ⟨h4, h5⟩ := moments_normalized hmom (s := 4) (by simp)
  refine ⟨hpos, hmom.2.1, fun T T' hT => ?_, h4, h5⟩
  obtain ⟨h6, h7⟩ := hratio T T' hT
  have h8 := hpos T
  have h9 := hpos T'
  have h10 : 4 * x ≤ K * (k / Fintype.card V) := by
    rw [hx, ← mul_assoc]; gcongr
  refine le_trans ?_ h10
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h8]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h8]
    linarith

/-! ### The three groups of a reserve pattern -/

section Reserve

variable {n k : ℕ} {R : Finset (Fin n)}

open Classical in
/-- The degree list `d^{(i)}`: the number of colours of the group `i` whose palette contains `v`. -/
noncomputable def groupDeg (s : (Fin 3 × Fin k) ≃ R) (τ : ReservePattern R) (i : Fin 3)
    (v : Outside R) : ℕ := (univ.filter fun j : Fin k => v ∈ palette τ (s (i, j))).card

variable (s : (Fin 3 × Fin k) ≃ R) (τ : ReservePattern R)

include s in
lemma card_reserve : R.card = 3 * k := by
  have := Fintype.card_congr s
  simpa using this.symm

lemma sum_groupDeg (v : Outside R) : ∑ i, groupDeg s τ i v = dStar τ v := by
  classical
  have h1 : (univ.filter fun r : R => v ∈ palette τ r).card =
      (univ.filter fun p : Fin 3 × Fin k => v ∈ palette τ (s p)).card := by
    symm
    refine card_bij (fun p _ => s p) (fun p hp => ?_) (fun p _ p' _ h => s.injective h) fun r hr => ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
    · refine ⟨s.symm r, mem_filter.2 ⟨mem_univ _, ?_⟩, s.apply_symm_apply r⟩
      rw [s.apply_symm_apply]; exact (mem_filter.1 hr).2
  rw [← card_palette_colours]
  refine Eq.trans ?_ ((h1.symm).trans (by congr!))
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [groupDeg, card_filter]

lemma groupDeg_le (i : Fin 3) (v : Outside R) : groupDeg s τ i v ≤ k := by
  classical
  exact (card_filter_le _ _).trans (by simp)

/-- The degree lists of the groups: `k - 2 ≤ d^{(i)} ≤ k`, and `d^{(i)} = k` outside the image of `τ`. -/
lemma groupDeg_bounds (i : Fin 3) (v : Outside R) :
    k ≤ groupDeg s τ i v + 2 ∧ (v ∉ Set.range τ → groupDeg s τ i v = k) := by
  have h1 := sum_groupDeg s τ v
  rw [Fin.sum_univ_three] at h1
  have h2 := groupDeg_le s τ 0 v
  have h3 := groupDeg_le s τ 1 v
  have h4 := groupDeg_le s τ 2 v
  have h5 := card_reserve s
  have h6 : R.card ≤ dStar τ v + 2 := by unfold dStar; split_ifs <;> omega
  have h7 : v ∉ Set.range τ → dStar τ v = R.card := fun h => by
    unfold dStar; rw [ite_eq_right h]
  constructor
  · fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · intro hv
    have := h7 hv
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- The degree lists satisfy the assumptions of Proposition 7.13. -/
lemma groups_reserve : Groups 9 k (groupDeg s τ) := by
  classical
  refine ⟨fun i v => ?_, fun _ => k, univ.map τ, ?_, fun v hv i => ?_⟩
  · have h1 : (groupDeg s τ i v : ℝ) ≤ k := by exact_mod_cast groupDeg_le s τ i v
    have h2 : (k : ℝ) ≤ groupDeg s τ i v + 2 := by exact_mod_cast (groupDeg_bounds s τ i v).1
    rw [abs_le]; constructor <;> linarith
  · have h1 : (univ.map τ).card ≤ 9 * k ^ 2 := by
      rw [card_map, card_univ, Fintype.card_coe, card_powersetCard, card_reserve s]
      exact (Nat.choose_le_pow (3 * k) 2).trans (le_of_eq (by ring))
    exact_mod_cast h1
  · refine (groupDeg_bounds s τ i v).2 fun ⟨e, he⟩ => hv ?_
    exact mem_map.2 ⟨e, mem_univ _, he⟩

/-- The union of the matchings of one group. -/
def groupUnion (M : R → SimpleGraph (Outside R)) (i : Fin 3) : SimpleGraph (Outside R) where
  Adj v w := ∃ j, (M (s (i, j))).Adj v w
  symm := ⟨fun _ _ ⟨j, h⟩ => ⟨j, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

lemma groupUnion_tuple {G : SimpleGraph (Outside R)} {M : R → SimpleGraph (Outside R)}
    (h : IsReserveColouring τ G M) :
    Gap.IsTuple ⊥ (groupDeg s τ) (groupUnion s M) ∧ G = Gap.uni ⊥ (groupUnion s M) := by
  classical
  refine ⟨⟨fun i v => ?_, fun i i' hii u v h1 h2 => ?_, fun _ _ _ _ h1 => h1⟩, ?_⟩
  · symm
    have hex : ∀ j : Fin k, v ∈ palette τ (s (i, j)) → ∃ w, (M (s (i, j))).Adj v w :=
      fun j hj => (h.perfect _ v hj).exists
    refine card_bij (fun j hj => (hex j (mem_filter.1 hj).2).choose) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.2 ⟨mem_univ _, j, (hex j (mem_filter.1 hj).2).choose_spec⟩
    · intro j hj j' hj' heq
      have h1 := (hex j (mem_filter.1 hj).2).choose_spec
      have h2 := (hex j' (mem_filter.1 hj').2).choose_spec
      rw [← heq] at h2
      exact congrArg Prod.snd (s.injective (h.disjoint _ _ v _ h1 h2))
    · intro w hw
      obtain ⟨j, hj⟩ := (mem_filter.1 hw).2
      have h1 := h.support _ v w hj
      refine ⟨j, mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩
      exact (h.perfect _ v h1).unique (hex j h1).choose_spec hj
  · obtain ⟨j, hj⟩ := h1
    obtain ⟨j', hj'⟩ := h2
    exact hii (congrArg Prod.fst (s.injective (h.disjoint _ _ u v hj hj')))
  · ext u v
    rw [h.union, uni_adj]
    constructor
    · rintro ⟨r, hr⟩
      refine Or.inr ⟨(s.symm r).1, (s.symm r).2, ?_⟩
      rw [Prod.mk.eta, s.apply_symm_apply]; exact hr
    · rintro (h1 | ⟨i, j, hj⟩)
      exacts [h1.elim, ⟨_, hj⟩]

/-- If some system realizes the pattern, then `W(T_1, T_2) > 0` for some disjoint pair. -/
theorem exists_pair (hQ : 0 < QH τ) : ∃ T : Gap.PairClass (⊥ : SimpleGraph (Outside R))
    (groupDeg s τ 0) (groupDeg s τ 1), 0 < pairW (groupDeg s τ 2) T.1 := by
  obtain ⟨B⟩ := Fintype.card_pos_iff.1 hQ
  obtain ⟨P, M⟩ := patternEquiv τ B
  obtain ⟨hx, hleave⟩ := groupUnion_tuple s τ M.2
  set x := groupUnion s M.1 with hxd
  have hoth : allBut ⊥ x 2 = x 0 ⊔ x 1 := by
    ext u v
    rw [allBut_adj]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact h.elim
      · fin_cases j
        exacts [Or.inl h, Or.inr h, absurd rfl hj]
    · rintro (h | h)
      exacts [Or.inr ⟨0, by decide, h⟩, Or.inr ⟨1, by decide, h⟩]
  refine ⟨⟨(x 0, x 1), ⟨hx.1 0, hx.1 1⟩, hx.2.1 0 1 (by decide), hx.2.2 0, hx.2.2 1⟩, ?_⟩
  refine card_pos.2 ⟨P.1.1, mem_host.2 ⟨P.1.2.1, ?_, fun v => ?_⟩⟩
  · rw [hleave]
    change x 0 ⊔ x 1 ≤ _
    rw [← hoth]
    exact fun u v h => (uni_split 2).2 (Or.inl h)
  · change freeDeg (x 0 ⊔ x 1) P.1.1 v = _
    rw [← hoth]
    exact freeDeg_others hx hleave 2 v

/-- `Q_H > 0`, from Kirkman's theorem and (2.1). -/
theorem QH_pos_of_kirkman (hn : n % 6 = 1 ∨ n % 6 = 3) (hr : varrho n R.card < 1) : 0 < QH τ := by
  have h1 : (0 : ℚ) < stsCount n := by exact_mod_cast Existence.kirkman_existence n hn
  have h2 := (mul_pos (sub_pos.2 hr) h1).trans_le (pattern_bounds τ).1
  have h3 : (0 : ℚ) < QH τ := pos_of_mul_pos_right h2 (Nat.cast_nonneg _)
  exact_mod_cast h3

end Reserve

/-- `ϱ < 1` in the range `k ≍ n^κ`. -/
lemma varrho_lt_one {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) :
    ∃ N₀ : ℕ, ∀ k n : ℕ, N₀ ≤ n → Range κ c k n → varrho n (3 * k) < 1 := by
  obtain ⟨N₀, h⟩ := Range.scale hκ hκ1 hc 400
  refine ⟨N₀, fun k n hn hR => ?_⟩
  obtain ⟨hs, hT⟩ := h k n hn hR
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  have h1 := hs.one_le
  have h2 : 324 * (k : ℝ) ^ 4 + 2 < n := by
    refine lt_of_lt_of_le ?_ hs.lo
    rw [← hs.pow]
    have h3 : (1 : ℝ) ≤ t ^ 80 := one_le_pow₀ h1
    calc 324 * (t ^ 20) ^ 4 + 2 = 324 * t ^ 80 + 2 := by ring
      _ < 400 * t ^ 80 := by linarith
      _ ≤ t * t ^ 80 := by gcongr
      _ = t ^ 81 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
  have h3 : 324 * k ^ 4 + 2 < n := by exact_mod_cast h2
  have h4 : (3 * k).choose 3 + 3 * (3 * k).choose 4 ≤ 324 * k ^ 4 := by
    have h5 := Nat.choose_le_pow (3 * k) 3
    have h6 := Nat.choose_le_pow (3 * k) 4
    have hk : 1 ≤ k := by exact_mod_cast hs.one_le_k
    have h7 : (3 * k) ^ 3 ≤ (3 * k) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h8 : (3 * k) ^ 4 = 81 * k ^ 4 := by ring
    omega
  have h5 : ((3 * k).choose 3 : ℚ) + 3 * ((3 * k).choose 4 : ℚ) ≤ 324 * (k : ℚ) ^ 4 := by
    exact_mod_cast h4
  have h6 : 324 * (k : ℚ) ^ 4 + 2 < n := by exact_mod_cast h3
  have h7 : (0 : ℚ) ≤ 324 * (k : ℚ) ^ 4 := by positivity
  rw [varrho, div_lt_one (by linarith)]
  linarith

/-- **Proposition 7.13 for reserve patterns.** Let `0 < κ ≤ 1/200`, let `n` be admissible, `k ≍ n^κ`,
`H = 3 k` and `N = n - H`. For every reserve `R` of `H` points in three groups and every reserve pattern
`τ`, the number `W(T_1, T_2)` is positive for all disjoint pairs, it changes by a factor `1 + O(k / N)`
under every switching, and `𝔼 (W / w)^4 = 1 + O(k³ / N)`. -/
theorem proposition_7_13_reserve {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hlaw : HostLaw κ)
    (hc : 1 ≤ c) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ k : ℕ, Range κ c k n → ∀ (R : Finset (Fin n)) (s : (Fin 3 × Fin k) ≃ R) (τ : ReservePattern R),
      let W := fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1) =>
        (pairW (groupDeg s τ 2) T.1 : ℝ)
      (∀ T, 0 < W T) ∧ 0 < Gap.mean W ∧
        (∀ T T' : Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1),
          Gap.PairSwitch ⊥ T.1 T'.1 → |W T' / W T - 1| ≤ C * (k / (n - 3 * k : ℕ))) ∧
        1 ≤ Gap.mean (fun T => (W T / Gap.mean W) ^ 4) ∧
        Gap.mean (fun T => (W T / Gap.mean W) ^ 4) ≤ 1 + C * (k ^ 3 / (n - 3 * k : ℕ)) := by
  obtain ⟨C, N₁, hC, h⟩ := proposition_7_13 hκ hκ1 hlaw (show 1 ≤ 2 * c + 9 by linarith)
  obtain ⟨N₂, h2⟩ := varrho_lt_one hκ hκ1 hc
  obtain ⟨N₃, hN₃, h3⟩ := Range.small hκ hκ1 hc 1 6 one_pos
  refine ⟨C, max (2 * N₁) (max N₂ N₃), hC, ?_⟩
  intro n hn hadm k hR R s τ
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  obtain ⟨-, hk1, hsm, -⟩ := h3 k n n3 hR
  have hnp : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h6k : 6 * k ≤ n := by
    rw [← mul_div_assoc, div_le_one hnp] at hsm
    exact_mod_cast hsm
  have hcard : Fintype.card (Outside R) = n - 3 * k := by
    rw [card_outside, Fintype.card_fin, card_reserve s]
  have hR' : Range κ (2 * c + 9) k (Fintype.card (Outside R)) := by
    rw [hcard]
    exact (hR.delete hκ (by linarith) (by linarith) (by omega) (by omega)).mono (by linarith)
  have hQ : 0 < QH τ := QH_pos_of_kirkman τ hadm (by rw [card_reserve s]; exact h2 k n n2 hR)
  have hG : Groups (2 * c + 9) k (groupDeg s τ) := by
    obtain ⟨h4, e, X, h5, h6⟩ := groups_reserve s τ
    exact ⟨fun i v => (h4 i v).trans (by linarith), e, X, h5.trans (by gcongr; linarith), h6⟩
  have := h (by rw [hcard]; omega) k (groupDeg s τ) hR' hG (exists_pair s τ hQ)
  rw [hcard] at this
  exact this

/-- **Proposition 7.13 as it is used in the proof of Theorem 1.1:** `k = ⌊n^κ⌋`, `H = 3 k`, `N = n - H`.
For every `ε > 0` and all admissible `n ≥ N₀(ε)`, `W > 0` and `|𝔼 (W / w)^4 - 1| ≤ ε`. -/
theorem proposition_7_13_floor {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hlaw : HostLaw κ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ (R : Finset (Fin n)) (s : (Fin 3 × Fin ⌊(n : ℝ) ^ κ⌋₊) ≃ R) (τ : ReservePattern R),
      let W := fun T : Gap.PairClass (⊥ : SimpleGraph (Outside R)) (groupDeg s τ 0) (groupDeg s τ 1) =>
        (pairW (groupDeg s τ 2) T.1 : ℝ)
      (∀ T, 0 < W T) ∧ 0 < Gap.mean W ∧ |Gap.mean (fun T => (W T / Gap.mean W) ^ 4) - 1| ≤ ε := by
  obtain ⟨C, N₁, hC, h⟩ := proposition_7_13_reserve hκ hκ1 hlaw (show (1 : ℝ) ≤ 2 by norm_num)
  obtain ⟨N₂, hN₂, h2⟩ := Range.small hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num) 1 (2 * C) hε
  obtain ⟨N₃, hN₃, h3⟩ := Range.small hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num) 1 6 one_pos
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn hadm
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  generalize hk : ⌊(n : ℝ) ^ κ⌋₊ = k
  intro R s τ W
  have hy : (1 : ℝ) ≤ (n : ℝ) ^ κ := Real.one_le_rpow hn1 hκ.le
  have hR : Range κ 2 k n := by
    have h4 : (k : ℝ) ≤ (n : ℝ) ^ κ := by rw [← hk]; exact Nat.floor_le (by linarith)
    have h5 : (n : ℝ) ^ κ < k + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
    have h6 : (1 : ℝ) ≤ k := by rw [← hk]; exact_mod_cast (Nat.one_le_floor_iff _).2 hy
    exact ⟨by linarith, by linarith⟩
  obtain ⟨g1, g2, -, g3, g4⟩ := h n n1 hadm k hR R s τ
  obtain ⟨-, -, -, h4⟩ := h2 k n n2 hR
  obtain ⟨-, -, h5, -⟩ := h3 k n n3 hR
  refine ⟨g1, g2, ?_⟩
  have hnp : (0 : ℝ) < n := by linarith
  have h6k : 6 * k ≤ n := by
    rw [← mul_div_assoc, div_le_one hnp] at h5
    exact_mod_cast h5
  have h6 : (n : ℝ) ≤ 2 * (n - 3 * k : ℕ) := by
    have : n ≤ 2 * (n - 3 * k) := by omega
    exact_mod_cast this
  have h7 : C * ((k : ℝ) ^ 3 / (n - 3 * k : ℕ)) ≤ ε := by
    refine le_trans ?_ h4
    have h8 : (0 : ℝ) < (n - 3 * k : ℕ) := by linarith
    have h9 : (k : ℝ) ^ 3 / (n - 3 * k : ℕ) ≤ 2 * ((k : ℝ) ^ 3 / n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ h8 hnp]
      have : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
      nlinarith
    calc _ ≤ C * (2 * ((k : ℝ) ^ 3 / n)) := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith

end StsV4.Host

end
