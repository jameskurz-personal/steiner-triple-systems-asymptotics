module

public import StsV4.Host.DeletionBridge
public import StsV4.Colour.Moments

/-!
# The palette classes of the reserve and of the deletion

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proposition 5.1 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760) for the palette classes that occur in Sections 2, 6 and 7.

* `Class.of_uniform`: the bound on the exceptional points in (P1) follows from (P2).
* `Bounds`: the conclusion of Proposition 5.1; `Normalized`: its form for `f = col / 𝔼 col`, which has the
  fields of `Colour.Disjoint.PaletteMoments`.
* `reserve_bounds`: a whole reserve of `H` points (Section 2), for `H = k` and `H = 3 k`.
* `groupPal`, `group_class`, `group_bounds`: the three groups `R_i` of a reserve of `3 k` points (Section 6).
* `reserve_range`, `group_range`, `deletion_range`: the same for all large `N` in the joint range `k ≍ N^κ`.
* `deletion_class`, `deletion_bounds`: the three groups of a deleted sequence (Section 7.7), for the record
  `DeletionBridge.deletionScheme`.
* `col_relabel`, `deletion_invariant`, `lists_const`: symmetry of `f_i`, and constant degrees, outside `O(k²)`
  points.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace StsV4.Colour.PaletteBridge

open Finset
open StsV4.Colour.Palette StsV4.Colour.Moments
open StsV4.Prob.Finite (uExp)

/-! ### Palette classes -/

section General

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I] {K : W → Finset I} {L C : ℕ}

/-- **(P1) and (P2) from the supports.** If all supports have the same even size `L ≥ |W| - C k` and every
point misses at most two colours, then at most `C k²` points are exceptional. -/
theorem Class.of_uniform (hdeg : ∀ v, Fintype.card I - 2 ≤ (K v).card)
    (hu : ∀ i, (support K i).card = L) (he : Even L) (hd : Fintype.card W ≤ L + C * Fintype.card I) :
    Class K L C := by
  classical
  refine ⟨hdeg, ?_, hu, he, hd⟩
  have h1 : exceptional K ⊆ univ.biUnion fun i => (support K i)ᶜ := by
    intro v hv
    have h2 : K v ≠ univ := by simpa [exceptional] using hv
    obtain ⟨i, hi⟩ : ∃ i, i ∉ K v := by
      by_contra h; push Not at h; exact h2 (eq_univ_iff_forall.2 h)
    exact mem_biUnion.2 ⟨i, mem_univ _, by simpa [support] using hi⟩
  calc (exceptional K).card ≤ (univ.biUnion fun i => (support K i)ᶜ).card := card_le_card h1
    _ ≤ ∑ i : I, ((support K i)ᶜ).card := card_biUnion_le
    _ ≤ ∑ _i : I, C * Fintype.card I := sum_le_sum fun i _ => by rw [card_compl, hu]; omega
    _ = C * Fintype.card I ^ 2 := by rw [sum_const, card_univ, smul_eq_mul]; ring

/-- **The conclusion of Proposition 5.1** for the palettes `K`, with explicit errors: the mean, and the
second moment `1 + 1/(6(k-1)) + O(k^{-2})`. -/
structure Bounds (K : W → Finset I) (L : ℕ) : Prop where
  pos : 0 < meanCol K
  mean : |meanCol K / mainMean K L - 1| ≤ 4 / ((Fintype.card I : ℝ) - 1) ^ 2
  second : |uExp (fun G : Graph K => (Palette.col K G.1 : ℝ) ^ 2) / meanCol K ^ 2 -
    (1 + 1 / (6 * ((Fintype.card I : ℝ) - 1)))| ≤ 7 / ((Fintype.card I : ℝ) - 1) ^ 2

theorem Class.bounds (hc : Class K L C) (hk : 152 ≤ Fintype.card I) (hC : C ≤ Fintype.card I)
    (hr : Fintype.card I ^ 100 ≤ Fintype.card W) : Bounds K L := by
  obtain ⟨h1, h2⟩ := palette_moments hc hk hC hr
  refine ⟨?_, h1, h2⟩
  have h3 : (152 : ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have h4 : 0 < mainMean K L := mul_pos (prefactor_pos K L) (Real.exp_pos _)
  have h5 : 4 / ((Fintype.card I : ℝ) - 1) ^ 2 < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  have h6 : 0 < meanCol K / mainMean K L := by linarith [(abs_le.1 h1).1]
  exact (div_pos_iff_of_pos_right h4).1 h6

/-- **The normalized number of colourings** `f = col / 𝔼 col` on a class with the palettes `K`: it is
nonnegative, has mean `1`, and its second moment is at most `1 + δ`. -/
structure Normalized {X : Type} [Fintype X] (f : X → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mean : uExp f = 1
  second : uExp (fun x => f x ^ 2) ≤ 1 + δ

lemma uExp_div {X : Type} [Fintype X] (f : X → ℝ) (a : ℝ) : uExp (fun x => f x / a) = uExp f / a := by
  unfold uExp; rw [← sum_div, div_right_comm]

lemma uExp_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    uExp (fun x => f (e x)) = uExp f := by
  unfold uExp; rw [Equiv.sum_comp, Fintype.card_congr e]

lemma error_le {k δ : ℝ} (hk : 152 ≤ k) (hδ : 0 < δ) (h : 1 + 2 / δ ≤ k) :
    1 / (6 * (k - 1)) + 7 / (k - 1) ^ 2 ≤ δ := by
  have h1 : 0 < k - 1 := by linarith
  have h2 : 2 / δ ≤ k - 1 := by linarith
  rw [div_le_iff₀ hδ] at h2
  have h3 : 7 / (k - 1) ^ 2 ≤ 1 / (k - 1) := by
    rw [div_le_div_iff₀ (by positivity) h1]; nlinarith
  have h4 : 1 / (6 * (k - 1)) ≤ 1 / (k - 1) := by gcongr; linarith
  have h5 : 1 / (k - 1) + 1 / (k - 1) ≤ δ := by
    rw [← add_div, div_le_iff₀ h1]; linarith
  linarith

theorem Bounds.normalized (h : Bounds K L) (hk : 152 ≤ Fintype.card I) {δ : ℝ} (hδ : 0 < δ)
    (hkδ : 1 + 2 / δ ≤ Fintype.card I) :
    Normalized (fun G : Graph K => (Palette.col K G.1 : ℝ) / meanCol K) δ := by
  refine ⟨fun G => div_nonneg (Nat.cast_nonneg _) h.pos.le, ?_, ?_⟩
  · rw [uExp_div]; exact div_self h.pos.ne'
  · simp only [div_pow]
    rw [uExp_div]
    have h1 := (abs_le.1 h.second).2
    have h2 := error_le (by exact_mod_cast hk) hδ hkδ
    linarith

/-- The palette class as the class of all graphs with given degrees, as in `Host/RandomGraph` and
`Colour/Disjoint`. -/
def stateEquiv [DecidableEq W] (K : W → Finset I) :
    Host.GraphState (⊥ : SimpleGraph W) (fun v => (K v).card) ≃ Graph K :=
  (Equiv.refl _).subtypeEquiv fun G => by
    have h (v) : Nat.card (G.neighborSet v) = (Host.nbh G v).card := by
      classical
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext; simp
    simp [h]

theorem Normalized.state [DecidableEq W] {f : SimpleGraph W → ℝ} {δ : ℝ}
    (h : Normalized (fun G : Graph K => f G.1) δ) :
    Normalized (fun G : Host.GraphState (⊥ : SimpleGraph W) (fun v => (K v).card) => f G.1) δ :=
  ⟨fun G => h.nonneg (stateEquiv K G), (uExp_equiv (stateEquiv K) _).trans h.mean,
    (uExp_equiv (stateEquiv K) fun G : Graph K => f G.1 ^ 2).le.trans h.second⟩

/-- **Symmetry.** A permutation of the points that preserves the palettes preserves `col`. -/
theorem col_relabel (σ : Equiv.Perm W) (hσ : ∀ v, K (σ v) = K v) (G : SimpleGraph W) :
    Palette.col K (G.comap σ.symm) = Palette.col K G := by
  symm
  let e : Equiv.Perm (SimpleGraph W) :=
    ⟨fun T => T.comap σ.symm, fun T => T.comap σ, fun T => by ext; simp, fun T => by ext; simp⟩
  have he : ∀ (T : SimpleGraph W) v w, (e T).Adj (σ v) (σ w) ↔ T.Adj v w := fun T v w => by simp [e]
  refine Nat.card_congr (((Equiv.refl I).arrowCongr e).subtypeEquiv fun M => ?_)
  change IsColouring K G M ↔ IsColouring K (e G) fun i => e (M i)
  unfold IsColouring
  refine and_congr (σ.forall_congr fun v => σ.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun i => forall_congr' fun j =>
      σ.forall_congr fun v => σ.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun i => σ.forall_congr fun v => σ.forall_congr fun w => ?_)
      (forall_congr' fun i => σ.forall_congr fun v => ?_)))
  · simp only [he]
  · simp only [he]
  · simp only [he, hσ]
  · rw [hσ]
    exact imp_congr_right fun _ => σ.existsUnique_congr fun w => (he _ v w).symm

/-- The support of a perfect matching has even size. -/
lemma even_of_perfect {S : Finset W} {G : SimpleGraph W} (h1 : ∀ u v, G.Adj u v → u ∈ S)
    (h2 : ∀ u ∈ S, ∃! v, G.Adj u v) : Even S.card := by
  classical
  have h3 : ∀ u, G.degree u = if u ∈ S then 1 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with h
    · obtain ⟨v, hv, hu⟩ := h2 u h
      exact card_eq_one.2 ⟨v, by ext w; simpa using ⟨fun hw => hu w hw, fun hw => hw ▸ hv⟩⟩
    · exact card_eq_zero.2 (eq_empty_of_forall_notMem fun w hw => h (h1 u w (by simpa using hw)))
  have h4 := G.sum_degrees_eq_twice_card_edges
  simp only [h3, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] at h4
  exact ⟨_, h4.trans (two_mul _)⟩

end General

/-! ### The range of the parameters -/

/-- In the range `k ≍ N^κ`, `κ ≤ 1/200`, the hypotheses of Proposition 5.1 hold for all large `N`, also after the
deletion of `3 k` points. -/
theorem range_large {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ k N : ℕ, N₀ ≤ N → Host.Range κ c k N → T ≤ k ∧ k ^ 100 ≤ N - 3 * k := by
  obtain ⟨N₁, h1⟩ := Host.Range.scale hκ hκ1 hc (max T 1)
  refine ⟨max N₁ ⌈16 * c ^ 200⌉₊, fun k N hN hR => ?_⟩
  obtain ⟨hs, hT⟩ := h1 k N ((le_max_left _ _).trans hN) hR
  have hNc : 16 * c ^ 200 ≤ N := Nat.ceil_le.1 ((le_max_right _ _).trans hN)
  have hc0 : (0 : ℝ) < c := by linarith
  have hc1 : (1 : ℝ) ≤ c ^ 200 := one_le_pow₀ hc
  have hNp : (1 : ℝ) ≤ N := by linarith
  have h1t := hs.one_le
  have htk : (k : ℝ) ^ (1 / 20 : ℝ) ≤ k := by
    conv_rhs => rw [← hs.pow]
    exact le_self_pow₀ h1t (by norm_num)
  refine ⟨(le_max_left _ _).trans (hT.trans htk), ?_⟩
  have hk1 : (1 : ℝ) ≤ k := h1t.trans htk
  -- `k^100 ≤ c^100 √N ≤ N / 4`
  have h2 : (k : ℝ) ^ 100 ≤ c ^ 100 * √N := by
    calc (k : ℝ) ^ 100 ≤ (c * (N : ℝ) ^ κ) ^ 100 := by gcongr; exact hR.hi
      _ = c ^ 100 * ((N : ℝ) ^ (κ * 100)) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ κ), ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ c ^ 100 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
          linarith
      _ = _ := by rw [Real.sqrt_eq_rpow]
  have h3 : 4 * c ^ 100 ≤ √N := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hNc); ring
  have h4 : 4 * (k : ℝ) ^ 100 ≤ N := by
    have h5 : √(N : ℝ) * √N = N := Real.mul_self_sqrt (by linarith)
    calc 4 * (k : ℝ) ^ 100 ≤ 4 * (c ^ 100 * √N) := by gcongr
      _ = (4 * c ^ 100) * √N := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h5
  have h5 : 4 * k ^ 100 ≤ N := by exact_mod_cast h4
  have h6 : k ≤ k ^ 100 := Nat.le_self_pow (by norm_num) k
  omega

/-! ### The reserve -/

section Reserve

variable {α : Type} [Fintype α] [DecidableEq α] {R : Finset α}

/-- The supports of a reserve pattern have even size, since `|V|` is odd. -/
lemma reserve_even (hn : Odd (Fintype.card α)) (hR : 0 < R.card) :
    Even (Fintype.card (Outside R) - (R.card - 1)) := by
  have h1 : Fintype.card (Outside R) + R.card = Fintype.card α := by
    have h2 := card_compl_add_card R
    rw [← h2, Fintype.card_subtype]
    congr 2; ext v; simp
  rcases Nat.le_total (R.card - 1) (Fintype.card (Outside R)) with h | h
  · obtain ⟨a, ha⟩ := hn
    rw [Nat.even_iff]; omega
  · rw [Nat.sub_eq_zero_of_le h]; exact Even.zero

/-- **Proposition 5.1 for a whole reserve** `R` of `H` points, with the palettes `{r : v ∈ U_r}`
(Section 2). It is used for `H = k` and for `H = 3 k`. -/
theorem reserve_bounds (τ : ReservePattern R) (hn : Odd (Fintype.card α)) (hR : 152 ≤ R.card)
    (hr : R.card ^ 100 ≤ Fintype.card (Outside R)) :
    Bounds (reserve τ) (Fintype.card (Outside R) - (R.card - 1)) :=
  Class.bounds (reserve_class τ (reserve_even hn (by omega))) (by rwa [Fintype.card_coe])
    (by rw [Fintype.card_coe]; omega) (by rwa [Fintype.card_coe])

/-- The same for `StsV4.col τ`, the number of colourings in Theorem 1.1. -/
theorem reserve_normalized (τ : ReservePattern R) (hn : Odd (Fintype.card α)) (hR : 152 ≤ R.card)
    (hr : R.card ^ 100 ≤ Fintype.card (Outside R)) {δ : ℝ} (hδ : 0 < δ) (hRδ : 1 + 2 / δ ≤ R.card) :
    Normalized (fun G : Graph (reserve τ) => (StsV4.col τ G.1 : ℝ) / (reserveMean τ : ℝ)) δ := by
  have h := (reserve_bounds τ hn hR hr).normalized (by rwa [Fintype.card_coe]) hδ
    (by rwa [Fintype.card_coe])
  rw [reserve_bridge]
  simpa only [reserve_col] using h

variable {k : ℕ}

open Classical in
/-- The palettes of the group `R_i` of a reserve of `3 k` points: the positions `j` with `v ∈ U_r`,
`r = s (i, j)`. (This is `K` of `Three/Exchangeable`.) -/
noncomputable def groupPal (s : (Fin 3 × Fin k) ≃ R) (τ : ReservePattern R) (i : Fin 3) (v : Outside R) :
    Finset (Fin k) := univ.filter fun j => v ∈ palette τ (s (i, j))

variable (s : (Fin 3 × Fin k) ≃ R) (τ : ReservePattern R)

lemma mem_groupPal {i : Fin 3} {v : Outside R} {j : Fin k} :
    j ∈ groupPal s τ i v ↔ v ∈ palette τ (s (i, j)) := by simp [groupPal]

/-- The colourings of `T_i` in terms of the supports `U_r`, as in `Three/Exchangeable`. -/
lemma groupPal_colouring {i : Fin 3} {G : SimpleGraph (Outside R)} {M : Fin k → SimpleGraph (Outside R)} :
    IsColouring (groupPal s τ i) G M ↔
      (∀ v w, G.Adj v w ↔ ∃ j, (M j).Adj v w) ∧
      (∀ j l v w, (M j).Adj v w → (M l).Adj v w → j = l) ∧
      (∀ j v w, (M j).Adj v w → v ∈ palette τ (s (i, j))) ∧
      ∀ j v, v ∈ palette τ (s (i, j)) → ∃! w, (M j).Adj v w := by
  simp only [IsColouring, mem_groupPal]

lemma card_reserve_eq (s : (Fin 3 × Fin k) ≃ R) : R.card = 3 * k := by
  have h := Fintype.card_congr s
  simpa using h.symm

/-- **(P1) and (P2) for the group `R_i`**, with `L = |V| - (3 k - 1)`, `V` the complement of the reserve. -/
theorem group_class (hn : Odd (Fintype.card α)) (hk : 0 < k) (i : Fin 3) :
    Class (groupPal s τ i) (Fintype.card (Outside R) - (3 * k - 1)) 3 := by
  classical
  have hR := card_reserve_eq s
  refine Class.of_uniform (fun v => ?_) (fun j => ?_) ?_ ?_
  · -- at most two colours are missing in the whole reserve
    have h1 : (univ.filter fun r : R => v ∉ palette τ r).card ≤ 2 := by
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset R)) fun r => v ∈ palette τ r
      have h3 := card_palette_colours τ v
      have h4 : R.card - 2 ≤ dStar τ v := by unfold dStar; split_ifs <;> omega
      rw [card_univ, Fintype.card_coe] at h2
      have h5 : (univ.filter fun r : R => v ∈ palette τ r).card = dStar τ v := by
        rw [← h3]
      omega
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      fun j => v ∈ palette τ (s (i, j))
    have h3 : (univ.filter fun j : Fin k => v ∉ palette τ (s (i, j))).card ≤ 2 := by
      refine le_trans (card_le_card_of_injOn (fun j => s (i, j)) (fun j hj => ?_)
        fun j _ j' _ h => ?_) h1
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩)
      · exact congrArg Prod.snd (s.injective h)
    have h4 : (groupPal s τ i v).card =
        (univ.filter fun j : Fin k => v ∈ palette τ (s (i, j))).card := by unfold groupPal; congr!
    rw [card_univ, Fintype.card_fin] at h2
    rw [Fintype.card_fin]; omega
  · rw [← hR, ← reserve_support τ (s (i, j))]
    congr 1
    ext v; simp [support, reserve, mem_groupPal]
  · rw [← hR]; exact reserve_even hn (by omega)
  · rw [Fintype.card_fin]; omega

/-- **Proposition 5.1 for the group `R_i`** of a reserve of `3 k` points (Section 6). -/
theorem group_bounds (hn : Odd (Fintype.card α)) (hk : 152 ≤ k)
    (hr : k ^ 100 ≤ Fintype.card (Outside R)) (i : Fin 3) :
    Bounds (groupPal s τ i) (Fintype.card (Outside R) - (3 * k - 1)) :=
  Class.bounds (group_class s τ hn (by omega) i) (by rwa [Fintype.card_fin])
    (by rw [Fintype.card_fin]; omega) (by rwa [Fintype.card_fin])

/-- The normalized number `f_i` of colourings of `T_i` (Section 6). -/
theorem group_normalized (hn : Odd (Fintype.card α)) (hk : 152 ≤ k)
    (hr : k ^ 100 ≤ Fintype.card (Outside R)) {δ : ℝ} (hδ : 0 < δ) (hkδ : 1 + 2 / δ ≤ k) (i : Fin 3) :
    Normalized (fun G : Graph (groupPal s τ i) =>
      (Palette.col (groupPal s τ i) G.1 : ℝ) / meanCol (groupPal s τ i)) δ :=
  (group_bounds s τ hn hk hr i).normalized (by rwa [Fintype.card_fin]) hδ (by rwa [Fintype.card_fin])

end Reserve

/-- **The reserve classes in the joint range** `k ≍ N^κ`, `κ ≤ 1/200`: for all large odd `N`, uniformly over the
reserves of `3 k` points, their groupings and their patterns, Proposition 5.1 holds for each group `R_i`. -/
theorem group_range {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α], N₀ ≤ Fintype.card α →
      Odd (Fintype.card α) → ∀ k : ℕ, Host.Range κ c k (Fintype.card α) → ∀ (R : Finset α) (s : (Fin 3 × Fin k) ≃ R)
        (τ : ReservePattern R) (i : Fin 3),
        Class (groupPal s τ i) (Fintype.card (Outside R) - (3 * k - 1)) 3 ∧
        Bounds (groupPal s τ i) (Fintype.card (Outside R) - (3 * k - 1)) ∧
        Normalized (fun G : Graph (groupPal s τ i) =>
          (Palette.col (groupPal s τ i) G.1 : ℝ) / meanCol (groupPal s τ i)) δ := by
  obtain ⟨N₀, h⟩ := range_large hκ hκ1 hc (max 152 (1 + 2 / δ))
  refine ⟨N₀, fun {α} _ _ hN hn k hR R s τ i => ?_⟩
  obtain ⟨h1, h2⟩ := h k _ hN hR
  rw [max_le_iff] at h1
  have hk : 152 ≤ k := by exact_mod_cast h1.1
  have h3 : Fintype.card (Outside R) + 3 * k = Fintype.card α := by
    have h4 := card_compl_add_card R
    rw [← card_reserve_eq s, ← h4, Fintype.card_subtype]
    congr 2; ext v; simp
  have hr : k ^ 100 ≤ Fintype.card (Outside R) := by omega
  exact ⟨group_class s τ hn (by omega) i, group_bounds s τ hn hk hr i,
    group_normalized s τ hn hk hr hδ h1.2 i⟩

/-- **A whole reserve in the joint range:** for all large odd `N`, uniformly over the reserves `R` of `H = k` or
`H = 3 k` points and their patterns, Proposition 5.1 holds for the palettes of `R`, and `col_τ / 𝔼 col_τ` has the
mean `1` and the second moment at most `1 + δ`. -/
theorem reserve_range {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α], N₀ ≤ Fintype.card α →
      Odd (Fintype.card α) → ∀ k : ℕ, Host.Range κ c k (Fintype.card α) → ∀ (R : Finset α), R.card = k ∨ R.card = 3 * k →
        ∀ τ : ReservePattern R,
        Class (reserve τ) (Fintype.card (Outside R) - (R.card - 1)) 1 ∧
        Bounds (reserve τ) (Fintype.card (Outside R) - (R.card - 1)) ∧
        Normalized (fun G : Graph (reserve τ) => (StsV4.col τ G.1 : ℝ) / (reserveMean τ : ℝ)) δ := by
  obtain ⟨N₀, h⟩ := range_large hκ hκ1 (show 1 ≤ 3 * c by linarith) (max 152 (1 + 2 / δ))
  refine ⟨N₀, fun {α} _ _ hN hn k hR R hRk τ => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ κ := by positivity
  have h0 : Host.Range κ (3 * c) R.card (Fintype.card α) := by
    have h1 := hR.lo
    have h2 := hR.hi
    have h3 : 0 ≤ c * k := by positivity
    have h4 : 0 ≤ c * (Fintype.card α : ℝ) ^ κ := by positivity
    rcases hRk with h5 | h5 <;> rw [h5] <;> constructor <;> push_cast <;> linarith
  obtain ⟨h1, h2⟩ := h R.card _ hN h0
  rw [max_le_iff] at h1
  have hk : 152 ≤ R.card := by exact_mod_cast h1.1
  have h3 : Fintype.card (Outside R) + R.card = Fintype.card α := by
    have h4 := card_compl_add_card R
    rw [← h4, Fintype.card_subtype]
    congr 2; ext v; simp
  have hr : R.card ^ 100 ≤ Fintype.card (Outside R) := by omega
  exact ⟨reserve_class τ (reserve_even hn (by omega)), reserve_bounds τ hn hk hr,
    reserve_normalized τ hn hk hr hδ h1.2⟩

/-! ### The deletion -/

section Deletion

open Host Host.DeletionBridge Local

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {F : SimpleGraph V} {d : V → ℕ} {f₀ d₀ : ℕ}
  {ρ : Seq3 k V}

lemma card_pts (ρ : Seq3 k V) : (pts ρ).card = 3 * k := by simp [pts]

lemma card_outside_pts (ρ : Seq3 k V) : Fintype.card (Outside (pts ρ)) + 3 * k = Fintype.card V := by
  have h := card_out ρ
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- The common size of the supports `U_r` of a pattern: `L' = N' - (3 k - 1) - (f₀ + d₀)`. -/
def suppSize (ρ : Seq3 k V) (f₀ d₀ : ℕ) : ℕ :=
  Fintype.card (Outside (pts ρ)) - (3 * k - 1) - (f₀ + d₀)

open Classical in
/-- All supports of a valid pattern have the same size. -/
theorem card_supp {p : HPattern (pts ρ)} (hv : Valid F d f₀ d₀ p) (r : pts ρ) :
    (univ.filter fun u => u ∈ supp F p r).card = suppSize ρ f₀ d₀ := by
  set A := univ.filter fun u : Outside (pts ρ) => F.Adj r u with hA
  have h1 : A.card = f₀ := by
    rw [← hv.forb_deg r, forbDeg, ← card_map (inc (pts ρ))]
    congr 1
    ext w
    simp only [hA, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hw
      by_cases hwR : w ∈ pts ρ
      · exact absurd hw (hv.forb_out r ⟨w, hwR⟩)
      · exact ⟨⟨w, hwR⟩, hw, rfl⟩
  have h2 : (A ∪ p.nb r).card = f₀ + d₀ := by
    rw [card_union_of_disjoint, h1, hv.card_nb]
    exact disjoint_left.2 fun u hu hu' => hv.forb_nb r r u (mem_filter.1 hu).2 hu'
  have h3 : A ∪ p.nb r ⊆ support (reserve p.τ) r := by
    intro u hu
    have h4 : u ∈ palette p.τ r := by
      rintro ⟨e, -, he⟩
      rcases mem_union.1 hu with h | h
      · exact hv.forb_third r e (he ▸ (mem_filter.1 h).2)
      · exact hv.nb_third r e (he ▸ h)
    simpa [support, reserve] using h4
  have h4 : (univ.filter fun u => u ∈ supp F p r) = support (reserve p.τ) r \ (A ∪ p.nb r) := by
    ext u
    have h5 : u ∈ supp F p r ↔ ¬F.Adj r u ∧ u ∉ p.nb r ∧ u ∈ palette p.τ r := Iff.rfl
    simp only [h5, support, reserve, hA, mem_filter, mem_univ, true_and, mem_sdiff, mem_union]
    tauto
  rw [h4, card_sdiff_of_subset h3, h2, reserve_support, card_pts, suppSize]

/-- The constant for the palette classes of the deletion. -/
noncomputable def delConst (c : ℝ) : ℕ := ⌈2 * c⌉₊ + 4

/-- **(P1) and (P2) for the groups of a deleted sequence** (Section 7.7), for every pattern that occurs. The
constant depends only on the constant in (7.1). -/
theorem deletion_class {c : ℝ} (hS : Setting c k F d) (hk : 0 < k) (π : Pat F d f₀ d₀ ρ) (i : Fin 3) :
    Class (pal F ρ π.1 i) (suppSize ρ f₀ d₀) (delConst c) := by
  classical
  obtain ⟨p, hv, P, hP, hp⟩ := π
  have hsupp : ∀ j, support (pal F ρ p i) j = univ.filter fun u => u ∈ supp F p (ptAt ρ (i, j)) := by
    intro j; ext u; simp [support, mem_pal]
  set r := ptAt ρ (i, ⟨0, hk⟩) with hr
  refine Class.of_uniform (fun u => ?_) (fun j => ?_) ?_ ?_
  · rw [Fintype.card_fin]; exact le_card_pal hv i u
  · rw [hsupp, ← card_supp hv (ptAt ρ (i, j))]
  · have h1 := isData_of_mem (grp ρ) hP hp
    rw [← card_supp hv r]
    exact even_of_perfect (G := linkGraph (pts ρ) P r)
      (fun u v h => mem_filter.2 ⟨mem_univ _, h1.col_supp r u v h⟩)
      fun u hu => h1.col_perfect r u (mem_filter.1 hu).2
  · have h1 := hS.forb r
    have h2 := (abs_le.1 (hS.deg r)).2
    rw [hv.forb_deg r] at h1
    rw [hv.deg r] at h2
    have hc : 0 ≤ c := (abs_nonneg _).trans (hS.deg r)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : ((f₀ + d₀ : ℕ) : ℝ) ≤ ((⌈2 * c⌉₊ + 1) * k : ℕ) := by
      push_cast
      have h4 := Nat.le_ceil (2 * c)
      have h5 : 2 * c * k ≤ ⌈2 * c⌉₊ * (k : ℝ) := by gcongr
      nlinarith
    have h4 : f₀ + d₀ ≤ (⌈2 * c⌉₊ + 1) * k := by exact_mod_cast h3
    have h5 : delConst c * k = (⌈2 * c⌉₊ + 1) * k + 3 * k := by unfold delConst; ring
    rw [Fintype.card_fin, suppSize, h5]
    omega

/-- **Proposition 5.1 for the groups of a deleted sequence.** -/
theorem deletion_bounds {c : ℝ} (hS : Setting c k F d) (hk : 152 ≤ k) (hC : delConst c ≤ k)
    (hr : k ^ 100 ≤ Fintype.card V - 3 * k) (π : Pat F d f₀ d₀ ρ) (i : Fin 3) :
    Bounds (pal F ρ π.1 i) (suppSize ρ f₀ d₀) := by
  have h := card_outside_pts ρ
  exact Class.bounds (deletion_class hS (by omega) π i) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)

/-! #### Symmetry -/

open Classical in
/-- The exceptional points of a pattern: those in a set `F_r` or `A_r`, the third points, and the points where
`d` is not typical. -/
noncomputable def excPts (F : SimpleGraph V) (d : V → ℕ) (d₀ : ℕ) (p : HPattern (pts ρ)) :
    Finset (Outside (pts ρ)) :=
  univ.filter fun u => d u ≠ d₀ ∨ ∃ r, u ∉ supp F p r

lemma pal_eq_univ {p : HPattern (pts ρ)} {u : Outside (pts ρ)} (hu : u ∉ excPts F d d₀ p) (i : Fin 3) :
    pal F ρ p i u = univ := by
  classical
  refine eq_univ_iff_forall.2 fun j => mem_pal.2 ?_
  by_contra h
  exact hu (mem_filter.2 ⟨mem_univ _, Or.inr ⟨_, h⟩⟩)

/-- **The degree lists are constant outside the exceptional points:** `d₀` for `A'` and `k` for `T_i`. -/
theorem lists_const {p : HPattern (pts ρ)} {u : Outside (pts ρ)} (hu : u ∉ excPts F d d₀ p) :
    lists F d ρ p none u = d₀ ∧ ∀ i, lists F d ρ p (some i) u = k := by
  classical
  have hu' : ¬(d u ≠ d₀ ∨ ∃ r, u ∉ supp F p r) := fun h => hu (mem_filter.2 ⟨mem_univ _, h⟩)
  push Not at hu'
  constructor
  · have h1 : lost p u = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hu'.2 r).2.1 h)
    rw [lists, h1, hu'.1, Nat.sub_zero]
  · intro i
    rw [lists, pal_eq_univ hu, card_univ, Fintype.card_fin]

/-- **There are `O(k²)` exceptional points.** -/
theorem card_excPts {c : ℝ} (hS : Setting c k F d) (hk : 0 < k) {X : Finset V}
    (hX : (X.card : ℝ) ≤ c * k ^ 2) (hXd : ∀ v ∉ X, d v = d₀) (π : Pat F d f₀ d₀ ρ) :
    (excPts F d d₀ π.1).card ≤ 4 * delConst c * k ^ 2 := by
  classical
  have h1 : excPts F d d₀ π.1 ⊆ (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X) ∪
      univ.biUnion fun i => exceptional (pal F ρ π.1 i) := by
    intro u hu
    rcases (mem_filter.1 hu).2 with h | ⟨r, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by by_contra h'; exact h (hXd _ h')⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨grp ρ r, mem_univ _, ?_⟩)
      have h2 : pal F ρ π.1 (grp ρ r) u ≠ univ := fun h3 => h (by
        have h4 := mem_pal.1 (h3 ▸ mem_univ (pos ρ r).2 : (pos ρ r).2 ∈ pal F ρ π.1 (grp ρ r) u)
        rwa [ptAt_grp] at h4)
      simpa [exceptional] using h2
  have h2 : (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X).card ≤ delConst c * k ^ 2 := by
    have h3 : (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X).card ≤ X.card :=
      card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.1 hu).2) fun u _ v _ h => Subtype.ext h
    have hc : 0 ≤ c := (abs_nonneg _).trans (hS.deg (ptAt ρ (0, ⟨0, hk⟩)))
    have h4 : c ≤ delConst c := by
      have h5 := Nat.le_ceil (2 * c)
      unfold delConst; push_cast; linarith
    have h5 : (X.card : ℝ) ≤ (delConst c * k ^ 2 : ℕ) := by
      push_cast; exact hX.trans (by gcongr)
    exact h3.trans (by exact_mod_cast h5)
  have h3 : (univ.biUnion fun i => exceptional (pal F ρ π.1 i)).card ≤ 3 * (delConst c * k ^ 2) := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => ?_).trans_eq (b := ∑ _i : Fin 3, delConst c * k ^ 2)
      (by simp))
    have h4 := (deletion_class hS hk π i).few
    rwa [Fintype.card_fin] at h4
  calc _ ≤ _ := card_le_card h1
    _ ≤ _ := card_union_le _ _
    _ ≤ delConst c * k ^ 2 + 3 * (delConst c * k ^ 2) := add_le_add h2 h3
    _ = _ := by ring

/-- **The functions `f_i` are symmetric** under the permutations that fix the exceptional points. -/
theorem deletion_invariant {c : ℝ} (hS : Setting c k F d) (R : Seq V k)
    (π : ((deletionScheme hS f₀ d₀).deletion R).Pat) (i : Fin 3) (σ : Equiv.Perm (Out R))
    (hσ : ∀ u ∈ excPts F d d₀ π.1, σ u = u) (G : SimpleGraph (Out R)) :
    ((deletionScheme hS f₀ d₀).deletion R).f π i (G.comap σ.symm) =
      ((deletionScheme hS f₀ d₀).deletion R).f π i G := by
  have h1 : ∀ u, pal F R π.1 i (σ u) = pal F R π.1 i u := by
    intro u
    by_cases hu : u ∈ excPts F d d₀ π.1
    · rw [hσ u hu]
    · have h2 : σ u ∉ excPts F d d₀ π.1 := fun h => hu (by
        have h3 := σ.injective (hσ _ h)
        rwa [h3] at h)
      rw [pal_eq_univ hu, pal_eq_univ h2]
  have h2 := col_relabel (K := pal F R π.1 i) σ h1 G
  exact congrArg (fun m : ℕ => (m : ℝ) / DeletionBridge.norm F R π.1 i) h2

end Deletion

open Host Host.DeletionBridge in
/-- **The classes of the deletion in the range of Section 7:** for all large `N`, uniformly in `F`, `d`, the
typical degrees, the sequence `R`, the pattern `π` and the group `i`, the palettes of `T_i` satisfy (P1) and (P2)
and the bounds of Proposition 5.1; the normalization of the scheme is the mean number of colourings; and the
function `f_i` of the scheme has the mean `1` and the second moment at most `1 + δ` over the class of all graphs
with the degree list `D π (some i)`. -/
theorem deletion_range {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) →
      ∀ (hS : Setting c k F d) (f₀ d₀ : ℕ) (R : Seq V k)
        (π : ((deletionScheme hS f₀ d₀).deletion R).Pat) (i : Fin 3),
        Class (pal F R π.1 i) (suppSize R f₀ d₀) (delConst c) ∧
        Bounds (pal F R π.1 i) (suppSize R f₀ d₀) ∧
        ((deletionScheme hS f₀ d₀).deletion R).norm π i = meanCol (pal F R π.1 i) ∧
        Normalized (fun G : GraphState (⊥ : SimpleGraph (Out R))
          (((deletionScheme hS f₀ d₀).deletion R).D π (some i)) =>
            ((deletionScheme hS f₀ d₀).deletion R).f π i G.1) δ := by
  obtain ⟨N₀, h⟩ := range_large hκ hκ1 hc (max (max 152 (1 + 2 / δ)) (delConst c))
  refine ⟨N₀, fun {V} _ _ hN k F d hR hS f₀ d₀ R π i => ?_⟩
  obtain ⟨h1, h2⟩ := h k _ hN hR
  simp only [max_le_iff] at h1
  obtain ⟨⟨h3, h4⟩, h5⟩ := h1
  have hk : 152 ≤ k := by exact_mod_cast h3
  have hC : delConst c ≤ k := by exact_mod_cast h5
  have hB := deletion_bounds hS hk hC h2 π i
  have hn : ((deletionScheme hS f₀ d₀).deletion R).norm π i = meanCol (pal F R π.1 i) := norm_eq hB.pos
  refine ⟨deletion_class hS (by omega) π i, hB, hn, ?_⟩
  have h6 := hB.normalized (by rwa [Fintype.card_fin]) hδ (by rwa [Fintype.card_fin])
  have h7 : ∀ G : SimpleGraph (Out R), ((deletionScheme hS f₀ d₀).deletion R).f π i G =
      (Palette.col (pal F R π.1 i) G : ℝ) / meanCol (pal F R π.1 i) := by
    intro G
    rw [DeletionAt.f, hn]; rfl
  simp only [h7]
  exact Normalized.state (K := pal F R π.1 i)
    (f := fun G => (Palette.col (pal F R π.1 i) G : ℝ) / meanCol (pal F R π.1 i)) h6

end StsV4.Colour.PaletteBridge

end
