module

public import StsV4.Gap.Switching
public import Mathlib.Tactic

/-!
# High moments of functions that are insensitive to switchings

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Corollary 5.9 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

* `pos_of_rel_gradient`, `normalized_moments`: the abstract form for a reversible chain.
* `exit_rate_le`: a state has at most `∑ r_i²` switchings.
* `corollary_5_9_explicit`, `corollary_5_9`: **Corollary 5.9** for tuples of disjoint graphs.
* `moments_tuple`, `moments_graph`, `moments_pair`: `𝔼 ψ^s = (1 + O(k³ / N)) (𝔼 ψ)^s` for
  `s = 2, 4, 8`, for tuples, for `𝒢(d, F)`, and for disjoint pairs `(T₁, T₂)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Gap

open Finset

/-! ### The abstract form -/

section Abstract

variable {X : Type*} [Fintype X] [Nonempty X] {w : X → X → ℝ}

omit [Fintype X] [Nonempty X] in
/-- **Positivity.** A function with small relative gradient that is positive at one state is positive
everywhere. -/
theorem pos_of_rel_gradient (hirr : Irreducible w) {θ : ℝ} (hθ : θ < 1) {ψ : X → ℝ}
    (h0 : ∀ x, 0 ≤ ψ x) (hψ : ∀ x y, 0 < w x y → |ψ x - ψ y| ≤ θ * (ψ x + ψ y)) {x₀ : X}
    (hx₀ : 0 < ψ x₀) (x : X) : 0 < ψ x := by
  induction hirr x₀ x with
  | refl => exact hx₀
  | @tail a b _ hab ih =>
    rcases (h0 b).lt_or_eq with h1 | h1
    · exact h1
    · have h2 := hψ a b hab
      rw [← h1, sub_zero, add_zero, abs_of_pos ih] at h2
      nlinarith

omit [Fintype X] [Nonempty X] in
/-- A change by at most the factor `1 + θ` in both directions is a small relative gradient. -/
lemma rel_gradient_of_factor {θ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : b ≤ (1 + θ) * a) (h2 : a ≤ (1 + θ) * b) : |a - b| ≤ θ * (a + b) := by
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hθ ha, mul_nonneg hθ hb]

/-- **Corollary 5.9, abstract form:** positivity and the normalized moments `1, 2, 4, 8, …`. -/
theorem normalized_moments {lam R θ : ℝ} (hlam : 0 < lam) (hw : IsRates w) (hirr : Irreducible w)
    (hgap : HasGap w lam) (hR0 : 0 ≤ R) (hR : ∀ x, ∑ y, w x y ≤ R) (hθ : θ < 1) {ψ : X → ℝ}
    (h0 : ∀ x, 0 ≤ ψ x) (hne : ∃ x, ψ x ≠ 0)
    (hψ : ∀ x y, 0 < w x y → |ψ x - ψ y| ≤ θ * (ψ x + ψ y)) (m : ℕ)
    (hq : 4 ^ m * (2 * θ ^ 2 * R / lam) ≤ 1) :
    (∀ x, 0 < ψ x) ∧ 0 < mean ψ ∧ 1 ≤ mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) ∧
      mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) ≤ 1 + 2 * (4 ^ m * (2 * θ ^ 2 * R / lam)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos := pos_of_rel_gradient hirr hθ h0 hψ ((h0 x₀).lt_of_ne' hx₀)
  have hM : 0 < mean ψ :=
    div_pos (sum_pos (fun x _ => hpos x) univ_nonempty) (by exact_mod_cast Fintype.card_pos)
  have h1 : mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) =
      mean (fun x => ψ x ^ 2 ^ m) / mean ψ ^ 2 ^ m := by
    rw [div_eq_inv_mul, ← mean_const_mul]
    congr 1
    funext x
    rw [div_pow, div_eq_inv_mul]
  refine ⟨hpos, hM, ?_, ?_⟩
  · rw [h1, one_le_div (pow_pos hM _)]
    exact pow_mean_le h0 m
  · rw [h1, div_le_iff₀ (pow_pos hM _)]
    exact moment_iterate_linear hlam hw hgap hR0 hR h0 hψ m hq

end Abstract

/-! ### The number of switchings -/

section Tuples

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ}

open scoped Classical in
/-- A state has at most `∑ r_i²` switchings, where `r_i` is the number of edges of `G_i`. -/
lemma exit_rate_le (x : Tuple F d) :
    ∑ y, switchRate F d x y ≤ ∑ i, (edgeCount (d i) : ℝ) ^ 2 := by
  have h1 := sum_rate x fun _ => 1
  simp only [mul_one] at h1
  rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ (by norm_num)]
  have h2 : (univ.filter fun t : Fin 4 → V => C4 x t) ⊆ univ.biUnion fun i =>
      univ.filter fun t : Fin 4 → V => (x.1 i).Adj (t 0) (t 1) ∧ (x.1 i).Adj (t 2) (t 3) := by
    intro t ht
    obtain ⟨-, -, i, hi⟩ := (mem_filter.1 ht).2
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, (hi i 0 1).2 ⟨rfl, rfl⟩,
      (hi i 2 3).2 ⟨rfl, rfl⟩⟩⟩
  have h3 : ∀ i, (univ.filter fun p : V × V => (x.1 i).Adj p.1 p.2).card = 2 * edgeCount (d i) := by
    intro i
    rw [← card_eds (x.2.1 i), ← sum_dg (noLoop_eds _), card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [dg_eds, deg, card_filter]
  have h4 : ∀ i, (univ.filter fun t : Fin 4 → V => (x.1 i).Adj (t 0) (t 1) ∧
      (x.1 i).Adj (t 2) (t 3)).card ≤ 4 * edgeCount (d i) ^ 2 := by
    intro i
    have h5 : (univ.filter fun t : Fin 4 → V => (x.1 i).Adj (t 0) (t 1) ∧
        (x.1 i).Adj (t 2) (t 3)).card ≤ ((univ.filter fun p : V × V => (x.1 i).Adj p.1 p.2) ×ˢ
          univ.filter fun p : V × V => (x.1 i).Adj p.1 p.2).card := by
      refine card_le_card_of_injOn (fun t => ((t 0, t 1), (t 2, t 3))) (fun t ht => ?_)
        fun t _ t' _ h => ?_
      · obtain ⟨a, b⟩ := (mem_filter.1 ht).2
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a⟩, mem_filter.2 ⟨mem_univ _, b⟩⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨a, b⟩, c, e⟩ := h
        funext p
        fin_cases p
        exacts [a, b, c, e]
    refine h5.trans (le_of_eq ?_)
    rw [card_product, h3]; ring
  have h5 := (card_le_card h2).trans (card_biUnion_le.trans (sum_le_sum fun i _ => h4 i))
  have h6 : ((univ.filter fun t : Fin 4 → V => C4 x t).card : ℝ) ≤
      ∑ i, 4 * (edgeCount (d i) : ℝ) ^ 2 := by exact_mod_cast h5
  rw [← mul_sum] at h6
  linarith

/-- `ψ` has relative gradient at most `θ` along the switchings, see (5.18). -/
def RelLipschitz (θ : ℝ) (ψ : Tuple F d → ℝ) : Prop :=
  ∀ x y, IsSwitch F x.1 y.1 → |ψ x - ψ y| ≤ θ * (ψ x + ψ y)

lemma isSwitch_of_pos {x y : Tuple F d} (h : 0 < switchRate F d x y) : IsSwitch F x.1 y.1 := by
  by_contra h1
  rw [switchRate, ite_eq_right h1] at h
  exact lt_irrefl _ h

/-- **Corollary 5.9, explicit form.** Let `D` bound the degrees of the union, and let every graph have
at least `r > 40 D⁴` edges. Let `ψ ≥ 0` be not identically zero, with relative gradient `θ < 1`, and
`q = 2 θ² ∑ r_i² / (2 r - 1 - 36 D²)`. Then `ψ > 0` everywhere, and if `4^m q ≤ 1`, then
`1 ≤ 𝔼 (ψ / 𝔼 ψ)^(2^m) ≤ 1 + 2 · 4^m q`. -/
theorem corollary_5_9_explicit {D : ℕ} (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {r : ℕ}
    (hr : ∀ i, r ≤ edgeCount (d i)) (hrD : 40 * D ^ 4 < r) {θ : ℝ} (hθ : θ < 1)
    {ψ : Tuple F d → ℝ} (h0 : ∀ x, 0 ≤ ψ x) (hne : ∃ x, ψ x ≠ 0) (hψ : RelLipschitz θ ψ) (m : ℕ)
    (hq : 4 ^ m * (2 * θ ^ 2 * (∑ i, (edgeCount (d i) : ℝ) ^ 2) / (2 * r - 1 - 36 * D ^ 2)) ≤ 1) :
    (∀ x, 0 < ψ x) ∧ 0 < mean ψ ∧ 1 ≤ mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) ∧
      mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) ≤ 1 + 2 * (4 ^ m *
        (2 * θ ^ 2 * (∑ i, (edgeCount (d i) : ℝ) ^ 2) / (2 * r - 1 - 36 * D ^ 2))) := by
  obtain ⟨x₀, _⟩ := id hne
  obtain ⟨h1, h2, h3⟩ := proposition_5_8 hD hr hrD fun i => ⟨x₀.1 i, x₀.2.1 i⟩
  exact normalized_moments (gap_pos hrD) isRates_switchRate h2 h3 (by positivity) exit_rate_le hθ h0
    hne (fun x y h => hψ x y (isSwitch_of_pos h)) m hq

/-- **Corollary 5.9** for fixed parameters, with the threshold `N ≥ K k³`. -/
lemma corollary_5_9_aux {A Q k : ℕ} (h : Range A Q k F d) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) {K : ℝ}
    (hK1 : (Range.K A Q : ℝ) ≤ K) (hK2 : C < K) (hK3 : 2 * (4 ^ j * (C ^ 2 * Q * A ^ 3)) ≤ K)
    (hN : K * k ^ 3 ≤ Fintype.card V) {ψ : Tuple F d → ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (hne : ∃ x, ψ x ≠ 0) (hψ : RelLipschitz (C * (k / Fintype.card V)) ψ) :
    (∀ x, 0 < ψ x) ∧ 0 < mean ψ ∧ 1 ≤ mean (fun x => (ψ x / mean ψ) ^ 2 ^ j) ∧
      mean (fun x => (ψ x / mean ψ) ^ 2 ^ j) ≤ 1 + K * (k ^ 3 / Fintype.card V) := by
  set N := Fintype.card V with hNdef
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast h.A1
  have hK0 : 0 < K := hC.trans_lt hK2
  have hk3 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ hk (by norm_num)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN' : Range.K A Q * k ^ 3 ≤ N := by
    have : (Range.K A Q : ℝ) * k ^ 3 ≤ N :=
      (mul_le_mul_of_nonneg_right hK1 (by positivity)).trans hN
    exact_mod_cast this
  obtain ⟨g1, g2⟩ := h.gap hN'
  have hθ : C * (k / N) < 1 := by
    rw [← mul_div_assoc, div_lt_one hNpos]
    calc C * k < K * k := mul_lt_mul_of_pos_right hK2 (by linarith)
      _ ≤ K * k ^ 3 := mul_le_mul_of_nonneg_left hk3 hK0.le
      _ ≤ N := hN
  set S : ℝ := ∑ i, (edgeCount (d i) : ℝ) ^ 2 with hS
  have hS1 : S ≤ Q * (N * (A * k) / 2) ^ 2 := by
    have h1 : ∀ i ∈ (univ : Finset ι), (edgeCount (d i) : ℝ) ^ 2 ≤ (N * (A * k) / 2) ^ 2 := by
      intro i _
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      have h2 : (2 * edgeCount (d i) : ℝ) ≤ N * (A * k) := by exact_mod_cast (h.edges i).2
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.classes) (sq_nonneg _)
  set L : ℝ := 2 * (N * k / (2 * A) : ℕ) - 1 - 36 * (Range.D A Q k : ℝ) ^ 2 with hL
  have hL0 : (0 : ℝ) < N * k / (2 * A) := by positivity
  have hq : 2 * (C * (k / N)) ^ 2 * S / L ≤ C ^ 2 * Q * A ^ 3 * (k ^ 3 / N) := by
    rw [div_le_iff₀ (hL0.trans_le g2)]
    calc 2 * (C * (k / N)) ^ 2 * S ≤ 2 * (C * (k / N)) ^ 2 * (Q * (N * (A * k) / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = C ^ 2 * Q * A ^ 3 * (k ^ 3 / N) * (N * k / (2 * A)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 (by positivity)
  have hx : 0 ≤ (k : ℝ) ^ 3 / N := by positivity
  have hq2 : 2 * (4 ^ j * (2 * (C * (k / N)) ^ 2 * S / L)) ≤ K * (k ^ 3 / N) := by
    calc _ ≤ 2 * (4 ^ j * (C ^ 2 * Q * A ^ 3 * (k ^ 3 / N))) := by
          refine mul_le_mul_of_nonneg_left ?_ two_pos.le
          exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * (4 ^ j * (C ^ 2 * Q * A ^ 3)) * (k ^ 3 / N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK3 hx
  have hKN : K * (k ^ 3 / N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hNpos]; exact hN
  obtain ⟨r1, r2, r3, r4⟩ := corollary_5_9_explicit h.deg_le (fun i => (h.edges i).1) g1 hθ h0 hne
    hψ j (by linarith)
  exact ⟨r1, r2, r3, r4.trans (by linarith)⟩

end Tuples

/-! ### Corollary 5.9 -/

universe u v

/-- The constant of Corollary 5.9. -/
noncomputable def momentConst (A Q : ℕ) (C : ℝ) (j : ℕ) : ℝ :=
  Range.K A Q + (C + 1) + 2 * (4 ^ j * (C ^ 2 * Q * A ^ 3))

lemma momentConst_spec (A Q : ℕ) {C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    (Range.K A Q : ℝ) ≤ momentConst A Q C j ∧ C < momentConst A Q C j ∧
      2 * (4 ^ j * (C ^ 2 * Q * A ^ 3)) ≤ momentConst A Q C j := by
  have h1 : (0 : ℝ) ≤ Range.K A Q := Nat.cast_nonneg _
  have h2 : 0 ≤ 2 * (4 ^ j * (C ^ 2 * Q * A ^ 3)) := by positivity
  unfold momentConst
  exact ⟨by linarith, by linarith, by linarith⟩

lemma momentConst_mono (A Q : ℕ) {C : ℝ} {i j : ℕ} (hij : i ≤ j) :
    momentConst A Q C i ≤ momentConst A Q C j := by
  have h1 : (4 : ℝ) ^ i ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have h2 : (0 : ℝ) ≤ C ^ 2 * Q * A ^ 3 := by positivity
  unfold momentConst
  nlinarith

/-- **Corollary 5.9.** For all `A, Q, C, j` there is a constant `K` such that the following holds for
all `N ≥ K k³`. Consider at most `Q` classes of graphs on `N` points with degrees between `k / A` and
`A k` and a forbidden graph of maximum degree at most `A k`. Let `ψ ≥ 0` be a function of the tuples of
disjoint graphs, not identically zero, with
`|ψ(x) - ψ(x')| ≤ C (k / N) (ψ(x) + ψ(x'))` for every switching. Then `ψ > 0` everywhere, and
`1 ≤ 𝔼 (ψ / 𝔼 ψ)^(2^j) ≤ 1 + K k³ / N`. -/
theorem corollary_5_9 (A Q : ℕ) (C : ℝ) (hC : 0 ≤ C) (j : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
      {F : SimpleGraph V} {d : ι → V → ℕ} {k : ℕ}, Range A Q k F d →
      K * k ^ 3 ≤ Fintype.card V → ∀ ψ : Tuple F d → ℝ, (∀ x, 0 ≤ ψ x) → (∃ x, ψ x ≠ 0) →
      RelLipschitz (C * (k / Fintype.card V)) ψ →
      (∀ x, 0 < ψ x) ∧ 1 ≤ mean (fun x => (ψ x / mean ψ) ^ 2 ^ j) ∧
        mean (fun x => (ψ x / mean ψ) ^ 2 ^ j) ≤ 1 + K * (k ^ 3 / Fintype.card V) := by
  obtain ⟨h1, h2, h3⟩ := momentConst_spec A Q hC j
  refine ⟨momentConst A Q C j, hC.trans_lt h2, ?_⟩
  intro V ι _ _ _ _ F d k h hN ψ h0 hne hψ
  obtain ⟨r1, -, r3, r4⟩ := corollary_5_9_aux h hC j h1 h2 h3 hN h0 hne hψ
  exact ⟨r1, r3, r4⟩

section Classes

variable {V : Type*} [Fintype V] [DecidableEq V] {F : SimpleGraph V}

/-- The conclusion for the moments of order 2, 4 and 8, with error `ε`. -/
def MomentBounds {X : Type*} [Fintype X] (ψ : X → ℝ) (ε : ℝ) : Prop :=
  (∀ x, 0 < ψ x) ∧ 0 < mean ψ ∧
    ∀ s ∈ ({2, 4, 8} : Finset ℕ), mean ψ ^ s ≤ mean (fun x => ψ x ^ s) ∧
      mean (fun x => ψ x ^ s) ≤ (1 + ε) * mean ψ ^ s

/-- **Corollary 5.9 for the moments of order 2, 4 and 8** of a function on tuples:
`𝔼 ψ^s = (1 + O(k³ / N)) (𝔼 ψ)^s`. -/
theorem moments_tuple {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → V → ℕ} {A Q k : ℕ}
    (h : Range A Q k F d) {C : ℝ} (hC : 0 ≤ C)
    (hN : momentConst A Q C 3 * k ^ 3 ≤ Fintype.card V) {ψ : Tuple F d → ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (hne : ∃ x, ψ x ≠ 0) (hψ : RelLipschitz (C * (k / Fintype.card V)) ψ) :
    MomentBounds ψ (momentConst A Q C 3 * (k ^ 3 / Fintype.card V)) := by
  have key : ∀ m ≤ 3, (∀ x, 0 < ψ x) ∧ 0 < mean ψ ∧ mean ψ ^ 2 ^ m ≤ mean (fun x => ψ x ^ 2 ^ m) ∧
      mean (fun x => ψ x ^ 2 ^ m) ≤
        (1 + momentConst A Q C 3 * (k ^ 3 / Fintype.card V)) * mean ψ ^ 2 ^ m := by
    intro m hm
    obtain ⟨a1, a2, -⟩ := momentConst_spec A Q hC 3
    obtain ⟨-, -, a3⟩ := momentConst_spec A Q hC m
    obtain ⟨r1, r2, r3, r4⟩ := corollary_5_9_aux h hC m a1 a2 (a3.trans (momentConst_mono A Q hm)) hN
      h0 hne hψ
    have h1 : mean (fun x => (ψ x / mean ψ) ^ 2 ^ m) =
        mean (fun x => ψ x ^ 2 ^ m) / mean ψ ^ 2 ^ m := by
      rw [div_eq_inv_mul, ← mean_const_mul]
      congr 1
      funext x
      rw [div_pow, div_eq_inv_mul]
    rw [h1] at r3 r4
    exact ⟨r1, r2, (one_le_div (pow_pos r2 _)).1 r3, (div_le_iff₀ (pow_pos r2 _)).1 r4⟩
  refine ⟨(key 0 (by norm_num)).1, (key 0 (by norm_num)).2.1, fun s hs => ?_⟩
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact (key 1 (by norm_num)).2.2
  · exact (key 2 (by norm_num)).2.2
  · exact (key 3 (by norm_num)).2.2

lemma MomentBounds.equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) {ψ : Y → ℝ} {ε : ℝ}
    (h : MomentBounds (fun x => ψ (e x)) ε) : MomentBounds ψ ε := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mean_equiv e ψ] at h2 h3
  refine ⟨fun y => by simpa using h1 (e.symm y), h2, fun s hs => ?_⟩
  have h4 := h3 s hs
  rwa [mean_equiv e fun y => ψ y ^ s] at h4

/-- **Corollary 5.9 for one graph.** Let `ψ ≥ 0` be a function on `𝒢(d, F)`, positive at one state, that
changes by at most the factor `1 + C k / N` under every switching. If `N ≥ K k³`, then `ψ` is positive
everywhere and `𝔼 ψ^s = (1 + O(k³ / N)) (𝔼 ψ)^s` for `s = 2, 4, 8`. -/
theorem moments_graph {d : V → ℕ} {A k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k) (hlow : ∀ v, k ≤ A * d v)
    (hup : ∀ v, d v ≤ A * k) (hF : ∀ v, deg F v ≤ A * k) {C : ℝ} (hC : 0 ≤ C)
    (hN : momentConst A 1 C 3 * k ^ 3 ≤ Fintype.card V) {ψ : GraphClass F d → ℝ}
    (h0 : ∀ G, 0 ≤ ψ G) (hne : ∃ G, 0 < ψ G) (hψ : ∀ G G' : GraphClass F d,
      GraphSwitch F G.1 G'.1 → ψ G' ≤ (1 + C * (k / Fintype.card V)) * ψ G ∧
        ψ G ≤ (1 + C * (k / Fintype.card V)) * ψ G') :
    MomentBounds ψ (momentConst A 1 C 3 * (k ^ 3 / Fintype.card V)) := by
  refine MomentBounds.equiv (graphEquiv F d) (moments_tuple ⟨hA, hk, by simp, fun _ => hlow,
    fun _ => hup, hF⟩ hC hN (fun x => h0 _) ?_ fun x y hxy => ?_)
  · obtain ⟨G, hG⟩ := hne
    exact ⟨(graphEquiv F d).symm G, by simpa using hG.ne'⟩
  · obtain ⟨h1, h2⟩ := hψ _ _ ((graphSwitch_iff x y).2 hxy)
    exact rel_gradient_of_factor (by positivity) (h0 _) (h0 _) h1 h2

/-- **Corollary 5.9 for disjoint pairs** `(T₁, T₂)` that avoid `F`, the form used in Section 7. -/
theorem moments_pair {d₁ d₂ : V → ℕ} {A k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hlow₁ : ∀ v, k ≤ A * d₁ v) (hup₁ : ∀ v, d₁ v ≤ A * k) (hlow₂ : ∀ v, k ≤ A * d₂ v)
    (hup₂ : ∀ v, d₂ v ≤ A * k) (hF : ∀ v, deg F v ≤ A * k) {C : ℝ} (hC : 0 ≤ C)
    (hN : momentConst A 2 C 3 * k ^ 3 ≤ Fintype.card V) {ψ : PairClass F d₁ d₂ → ℝ}
    (h0 : ∀ T, 0 ≤ ψ T) (hne : ∃ T, 0 < ψ T) (hψ : ∀ T T' : PairClass F d₁ d₂,
      PairSwitch F T.1 T'.1 → ψ T' ≤ (1 + C * (k / Fintype.card V)) * ψ T ∧
        ψ T ≤ (1 + C * (k / Fintype.card V)) * ψ T') :
    MomentBounds ψ (momentConst A 2 C 3 * (k ^ 3 / Fintype.card V)) := by
  refine MomentBounds.equiv (pairEquiv F d₁ d₂) (moments_tuple ⟨hA, hk, by simp, fun i => ?_,
    fun i => ?_, hF⟩ hC hN (fun x => h0 _) ?_ fun x y hxy => ?_)
  · fin_cases i
    exacts [hlow₁, hlow₂]
  · fin_cases i
    exacts [hup₁, hup₂]
  · obtain ⟨T, hT⟩ := hne
    exact ⟨(pairEquiv F d₁ d₂).symm T, by simpa using hT.ne'⟩
  · obtain ⟨h1, h2⟩ := hψ _ _ ((pairSwitch_iff x y).2 hxy)
    exact rel_gradient_of_factor (by positivity) (h0 _) (h0 _) h1 h2

end Classes

end StsV4.Gap
