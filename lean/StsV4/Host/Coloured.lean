module

public import StsV4.Host.Switch

/-!
# Coloured data at a fixed pattern

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemma 7.11 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

The graphs `A', T_1, T_2, T_3` are indexed by `Option (Fin 3)`, with `none` for the free leave `A'`.

* `IsGoodData`, `GoodData`: the data (i), (ii) of Lemma 7.9 that satisfy the condition (7.12).
* `fibre_le`, `le_fibre`: `Z_{1/4} ≤ W^*_l ≤ W_l`, the left one outside a rare event.
* `cond_uniform`: under the uniform law on tuples each graph is uniform, given the others.
* `density_bounds`: the moments (7.14) of the density `g_l`.
* `PairMoments`: the record of the moments of `f_i f_{i'}`, which are supplied by Proposition 5.7.
* `lemma_7_11_i`, `lemma_7_11_ii`: **Lemma 7.11**, by AM-GM and Young's inequality with a parameter.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription
open StsV4.Prob.Finite (uExp uProb)

/-! ### Elementary inequalities (item C of the blueprint) -/

section Elementary

/-- The power `y^{3/2}`. -/
noncomputable def pw (y : ℝ) : ℝ := √y ^ 3

lemma pw_nonneg (y : ℝ) : 0 ≤ pw y := by unfold pw; positivity

lemma young_pw (g : ℝ) {y : ℝ} (h : 0 ≤ y) : g * pw y ≤ 1 / 4 * g ^ 4 + 3 / 4 * y ^ 2 := by
  have e : √y ^ 4 = y ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h]
  rw [← e, pw]
  have h0 := Real.sqrt_nonneg y
  nlinarith only [mul_nonneg (sq_nonneg (g - √y))
    (add_nonneg (sq_nonneg (g + √y)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg √y)))]

/-- Young's inequality with a scaling parameter `t`. -/
lemma young_scaled {g y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    g * pw y ≤ t * (g ^ 8 + y ^ 2) + 1 / t ^ 7 := by
  have e := mul_le_mul_of_nonneg_left (young_pw (g / t) hy) ht.le
  have a : g * pw y ≤ g ^ 4 / (4 * t ^ 3) + 3 / 4 * t * y ^ 2 := by
    convert e using 1 <;> field_simp
  have b : g ^ 4 / (4 * t ^ 3) ≤ t * g ^ 8 + 1 / t ^ 7 := by
    field_simp
    nlinarith [sq_nonneg (t ^ 4 * g ^ 4 - 1), sq_nonneg (t ^ 4 * g ^ 4)]
  nlinarith [mul_nonneg ht.le (sq_nonneg y)]

lemma sqrt_cycle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √(a * b) * √(b * c) * √(c * a) = a * b * c := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul hc]
  calc _ = √a ^ 2 * √b ^ 2 * √c ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]

lemma amgm_pw {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ pw (a * b) + pw (b * c) + pw (c * a) := by
  rw [← sqrt_cycle ha hb hc, pw, pw, pw]
  have hx := Real.sqrt_nonneg (a * b)
  have hy := Real.sqrt_nonneg (b * c)
  have hz := Real.sqrt_nonneg (c * a)
  generalize √(a * b) = x at *
  generalize √(b * c) = y at *
  generalize √(c * a) = z at *
  have h : 0 ≤ x + y + z := by positivity
  nlinarith only [mul_nonneg h (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z)))
    (sq_nonneg (z - x)))]

lemma lower_cycle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 - a * b * c ≤ |a * b - 1| + |b * c - 1| + |c * a - 1| := by
  have hr : ∀ {x : ℝ}, 0 ≤ x → 1 - min 1 √x ≤ |x - 1| := by
    intro x hx
    rcases le_total 1 √x with h | h
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · rw [min_eq_right h]
      nlinarith [Real.sq_sqrt hx, neg_le_abs (x - 1), Real.sqrt_nonneg x]
  have h2 : ∀ x y : ℝ, x ≤ 1 → y ≤ 1 → 1 - x * y ≤ (1 - x) + (1 - y) := fun x y hx hy => by nlinarith
  have q : ∀ x : ℝ, min 1 √x ≤ 1 := fun x => min_le_left _ _
  have q0 : ∀ x : ℝ, 0 ≤ min 1 √x := fun x => le_min zero_le_one (Real.sqrt_nonneg _)
  have e : min 1 √(a * b) * min 1 √(b * c) ≤ 1 := by
    nlinarith [q (a * b), q (b * c), q0 (a * b), q0 (b * c)]
  rw [← sqrt_cycle ha hb hc]
  have h3 : min 1 √(a * b) * min 1 √(b * c) * min 1 √(c * a) ≤ √(a * b) * √(b * c) * √(c * a) := by
    have := q0 (a * b); have := q0 (b * c); have := q0 (c * a)
    gcongr <;> exact min_le_right _ _
  linarith [h2 _ _ e (q (c * a)), h2 _ _ (q (a * b)) (q (b * c)), hr (mul_nonneg ha hb),
    hr (mul_nonneg hb hc), hr (mul_nonneg hc ha)]

end Elementary

/-! ### The uniform mean -/

section Mean

variable {X : Type} [Fintype X]

lemma mean_eq (f : X → ℝ) : Gap.mean f = uExp f := rfl

lemma uExp_add (f g : X → ℝ) : uExp (fun x => f x + g x) = uExp f + uExp g := by
  simp only [uExp, sum_add_distrib, add_div]

lemma uExp_sub (f g : X → ℝ) : uExp (fun x => f x - g x) = uExp f - uExp g := by
  simp only [uExp, sum_sub_distrib, sub_div]

lemma uExp_mul (a : ℝ) (f : X → ℝ) : uExp (fun x => a * f x) = a * uExp f := by
  rw [uExp, ← mul_sum, uExp, mul_div_assoc]

lemma uExp_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ uExp f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma uProb_eq (P : X → Prop) [DecidablePred P] : uProb P = uExp fun x => if P x then (1 : ℝ) else 0 := by
  unfold uProb; congr!

lemma uProb_nonneg (P : X → Prop) : 0 ≤ uProb P := by
  classical
  rw [uProb_eq]; exact uExp_nonneg fun x => by split_ifs <;> norm_num

lemma uProb_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : uProb P ≤ uProb Q := by
  classical
  rw [uProb_eq, uProb_eq]
  refine Prob.Finite.mono fun x => ?_
  by_cases h1 : P x
  · simp [h1, h x h1]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

lemma uProb_exists_le {ι : Type} [Fintype ι] (E : ι → X → Prop) {p : ℝ} (h : ∀ i, uProb (E i) ≤ p) :
    uProb (fun x => ∃ i, E i x) ≤ Fintype.card ι * p := by
  classical
  have h1 : uProb (fun x => ∃ i, E i x) ≤ ∑ i, uProb (E i) := by
    simp only [uProb_eq, uExp]
    rw [← sum_div, sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    have h0 : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ if E i x then 1 else 0 := fun i _ => by
      split_ifs <;> norm_num
    split_ifs with h2
    · obtain ⟨i, hi⟩ := h2
      refine le_trans ?_ (single_le_sum h0 (mem_univ i))
      rw [ite_eq_left hi]
    · exact sum_nonneg h0
  refine h1.trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

end Mean

/-! ### The density -/

section Density

variable {X : Type} [Fintype X] [Nonempty X] {W W' : X → ℝ}

/-- **The moments of the density.** Let `0 ≤ W' ≤ W`, let `W` have the moments of Corollary 7.6, and let
`W' ≥ (1 - η) W` outside a rare event. Then `𝔼 W' = (1 + o(1)) 𝔼 W`, and `g = W' / 𝔼 W'` satisfies
`𝔼 g^4 = 1 + o(1)` and `𝔼 g^8 = O(1)`. -/
theorem density_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : Gap.MomentBounds W (ε / 32))
    (h0 : ∀ x, 0 ≤ W' x) (h1 : ∀ x, W' x ≤ W x) (B : X → Prop)
    (hB : ∀ x, ¬B x → (1 - ε / 64) * W x ≤ W' x) (hp : uProb B ≤ (ε / 128) ^ 2) :
    0 < uExp W' ∧ (1 - ε / 32) * uExp W ≤ uExp W' ∧ uExp (fun x => (W' x / uExp W') ^ 4) ≤ 1 + ε ∧
      uExp (fun x => (W' x / uExp W') ^ 8) ≤ 4 := by
  classical
  obtain ⟨hpos, hw, hmom⟩ := hW
  rw [mean_eq] at hw
  set w := uExp W with hwd
  have hW0 : ∀ x, 0 ≤ W x := fun x => (hpos x).le
  have hsq := (hmom 2 (by simp)).2
  rw [mean_eq, mean_eq, ← hwd] at hsq
  set s := ε / 128 with hs
  have hs0 : 0 < s := by positivity
  have hmean : (1 - ε / 32) * w ≤ uExp W' := by
    have key : ∀ x, (1 - ε / 64) * (W x - (s / (2 * w) * W x ^ 2 + w / (2 * s) *
        if B x then 1 else 0)) ≤ W' x := by
      intro x
      have hc : 0 ≤ 1 - ε / 64 := by linarith
      by_cases hx : B x
      · rw [ite_eq_left hx, mul_one]
        have h2 : W x ≤ s / (2 * w) * W x ^ 2 + w / (2 * s) := by
          have h3 : s / (2 * w) * W x ^ 2 + w / (2 * s) - W x = (s * W x - w) ^ 2 / (2 * w * s) := by
            field_simp; ring
          have h4 : 0 ≤ (s * W x - w) ^ 2 / (2 * w * s) := by positivity
          linarith
        exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)).trans (h0 x)
      · rw [ite_eq_right hx, mul_zero, add_zero]
        refine le_trans ?_ (hB x hx)
        have : 0 ≤ s / (2 * w) * W x ^ 2 := by positivity
        gcongr
        linarith
    have h2 := Prob.Finite.mono key
    rw [uExp_mul, uExp_sub, uExp_add, uExp_mul, uExp_mul, ← hwd, ← uProb_eq] at h2
    have h3 : s / (2 * w) * uExp (fun x => W x ^ 2) ≤ s * w := by
      calc _ ≤ s / (2 * w) * ((1 + ε / 32) * w ^ 2) := by gcongr
        _ = s * w * ((1 + ε / 32) / 2) := by field_simp
        _ ≤ s * w * 1 := by gcongr; linarith
        _ = _ := mul_one _
    have h4 : w / (2 * s) * uProb B ≤ s * w / 2 := by
      calc _ ≤ w / (2 * s) * s ^ 2 := by gcongr
        _ = _ := by field_simp
    refine le_trans ?_ h2
    have h5 : (1 - ε / 64) * (w - (s * w + s * w / 2)) ≤ (1 - ε / 64) * (w -
        (s / (2 * w) * uExp (fun x => W x ^ 2) + w / (2 * s) * uProb B)) := by
      gcongr
      linarith
    refine le_trans ?_ h5
    have h6 : (1 - ε / 64) * (w - (s * w + s * w / 2)) - (1 - ε / 32) * w =
        w * (ε / 64 - 3 / 2 * s + ε / 64 * (3 / 2 * s)) := by ring
    have h7 : 0 ≤ ε / 64 - 3 / 2 * s := by rw [hs]; linarith
    have h8 : 0 ≤ w * (ε / 64 - 3 / 2 * s + ε / 64 * (3 / 2 * s)) := by positivity
    linarith
  have hθ : 0 < 1 - ε / 32 := by linarith
  have hw' : 0 < uExp W' := lt_of_lt_of_le (by positivity) hmean
  have hpow : ∀ n ∈ ({2, 4, 8} : Finset ℕ), (1 - ε / 32) ^ n * uExp (fun x => (W' x / uExp W') ^ n) ≤
      1 + ε / 32 := by
    intro n hn
    have h2 := (hmom n hn).2
    rw [mean_eq, mean_eq, ← hwd] at h2
    rw [← uExp_mul]
    have h3 : ∀ x, (1 - ε / 32) ^ n * (W' x / uExp W') ^ n ≤ (w ^ n)⁻¹ * W x ^ n := by
      intro x
      rw [← mul_pow, ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg hθ.le (div_nonneg (h0 x) hw'.le)) ?_ n
      rw [← mul_div_assoc, div_le_iff₀ hw', inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hw]
      calc (1 - ε / 32) * W' x * w = W' x * ((1 - ε / 32) * w) := by ring
        _ ≤ W x * uExp W' := mul_le_mul (h1 x) hmean (by positivity) (hW0 x)
    refine (Prob.Finite.mono h3).trans ?_
    rw [uExp_mul, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h2
  refine ⟨hw', hmean, ?_, ?_⟩
  · have h2 := hpow 4 (by simp)
    have h3 : 1 - 4 * (ε / 32) ≤ (1 - ε / 32) ^ 4 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(ε / 32) by linarith) 4
      push_cast at this
      rw [← sub_eq_add_neg] at this
      linarith
    set m := uExp (fun x => (W' x / uExp W') ^ 4) with hm
    have hm0 : 0 ≤ m := uExp_nonneg fun x => by positivity
    have h4 : (1 - 4 * (ε / 32)) * m ≤ 1 + ε / 32 := (by gcongr : _ ≤ _).trans h2
    by_contra h5
    push Not at h5
    nlinarith
  · have h2 := hpow 8 (by simp)
    have h3 : 1 - 8 * (ε / 32) ≤ (1 - ε / 32) ^ 8 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(ε / 32) by linarith) 8
      push_cast at this
      rw [← sub_eq_add_neg] at this
      linarith
    set m := uExp (fun x => (W' x / uExp W') ^ 8) with hm
    have hm0 : 0 ≤ m := uExp_nonneg fun x => by positivity
    have h4 : 1 / 2 * m ≤ (1 - ε / 32) ^ 8 * m := by gcongr; linarith
    linarith

/-- `𝔼[g |y - 1|]` is small if `𝔼 g^4 ≤ 1 + t²` and `𝔼 y, 𝔼 y² = 1 + O(t²)`. -/
lemma loss_bound {g y : X → ℝ} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (h4 : uExp (fun x => g x ^ 4) ≤ 1 + t ^ 2) (hy1 : |uExp y - 1| ≤ t ^ 2)
    (hy2 : |uExp (fun x => y x ^ 2) - 1| ≤ t ^ 2) : uExp (fun x => g x * |y x - 1|) ≤ 3 * t := by
  have h2 : uExp (fun x => g x ^ 2) ≤ 1 + t ^ 2 := by
    have h := Prob.Finite.mono (f := fun x => 2 * g x ^ 2) (g := fun x => g x ^ 4 + 1)
      fun x => by nlinarith [sq_nonneg (g x ^ 2 - 1)]
    rw [uExp_mul, uExp_add, Prob.Finite.constant] at h
    linarith [sq_nonneg t]
  have h := Prob.Finite.mono (f := fun x => 2 * t * (g x * |y x - 1|))
    (g := fun x => t ^ 2 * g x ^ 2 + (y x ^ 2 - 2 * y x + 1)) fun x => by
      have l := sq_nonneg (t * g x - |y x - 1|)
      rw [sub_sq, sq_abs] at l
      linarith
  rw [uExp_mul, uExp_add, uExp_mul, uExp_add, uExp_sub, uExp_mul, Prob.Finite.constant] at h
  have a := (abs_le.1 hy1).1
  have b := (abs_le.1 hy2).2
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 * t by positivity)
  have e : t ^ 2 * uExp (fun x => g x ^ 2) ≤ t ^ 2 * 2 := by gcongr; nlinarith
  nlinarith only [h, a, b, e]

end Density

/-! ### One graph and the others -/

section Others

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {D : ι → V → ℕ}

/-- The indices different from `l`. -/
abbrev Rest (l : ι) : Type := {j : ι // j ≠ l}

/-- The restriction of a family to the indices different from `l`. -/
def cut {β : Type} (l : ι) (x : ι → β) : Rest l → β := fun j => x j.1

/-- The union of `F` and of all graphs of the tuple except the one with the index `l`. -/
abbrev allBut (F : SimpleGraph V) (x : ι → SimpleGraph V) (l : ι) : SimpleGraph V :=
  Gap.uni F (cut l x)

lemma allBut_adj {x : ι → SimpleGraph V} {l : ι} {u v : V} :
    (allBut F x l).Adj u v ↔ F.Adj u v ∨ ∃ j, j ≠ l ∧ (x j).Adj u v := by
  rw [uni_adj]
  exact or_congr Iff.rfl ⟨fun ⟨j, h⟩ => ⟨j.1, j.2, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩

lemma uni_split {x : ι → SimpleGraph V} (l : ι) {u v : V} :
    (Gap.uni F x).Adj u v ↔ (allBut F x l).Adj u v ∨ (x l).Adj u v := by
  rw [allBut_adj, uni_adj]
  constructor
  · rintro (h | ⟨j, h⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hj : j = l
      · subst hj; exact Or.inr h
      · exact Or.inl (Or.inr ⟨j, hj, h⟩)
  · rintro ((h | ⟨j, -, h⟩) | h)
    exacts [Or.inl h, Or.inr ⟨j, h⟩, Or.inr ⟨l, h⟩]

lemma IsTuple.cut {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) (l : ι) :
    Gap.IsTuple F (cut l D) (cut l x) :=
  ⟨fun i v => hx.1 i.1 v, fun i j hij => hx.2.1 i.1 j.1 fun h => hij (Subtype.ext h),
    fun i => hx.2.2 i.1⟩

lemma IsTuple.avoids {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) (l : ι) (u v : V)
    (h : (x l).Adj u v) : ¬(allBut F x l).Adj u v := by
  rw [allBut_adj]
  rintro (h1 | ⟨j, hj, h1⟩)
  exacts [hx.2.2 l u v h h1, hx.2.1 j l hj u v h1 h]

/-- Put the graph `G` at the place `l`. -/
def glue {β : Type} (l : ι) (G : β) (y : Rest l → β) : ι → β :=
  fun j => if h : j = l then G else y ⟨j, h⟩

@[simp] lemma glue_self {β : Type} (l : ι) (G : β) (y : Rest l → β) : glue l G y l = G := by
  simp [glue]

@[simp] lemma glue_rest {β : Type} (l : ι) (G : β) (y : Rest l → β) (j : Rest l) :
    glue l G y j.1 = y j := by simp [glue, j.2]

@[simp] lemma cut_glue {β : Type} (l : ι) (G : β) (y : Rest l → β) : cut l (glue l G y) = y :=
  funext fun j => glue_rest l G y j

lemma family_ext {β : Type} (l : ι) {x y : ι → β} (h1 : cut l x = cut l y) (h2 : x l = y l) :
    x = y := by
  funext j
  by_cases hj : j = l
  · subst hj; exact h2
  · exact congrFun h1 ⟨j, hj⟩

lemma glue_isTuple (l : ι) {G : SimpleGraph V} {y : Rest l → SimpleGraph V}
    (hy : Gap.IsTuple F (cut l D) y) (hG : ∀ v, Gap.deg G v = D l v)
    (hav : ∀ u v, G.Adj u v → ¬(Gap.uni F y).Adj u v) : Gap.IsTuple F D (glue l G y) := by
  refine ⟨fun i v => ?_, fun i j hij u v h1 h2 => ?_, fun i u v h1 h2 => ?_⟩
  · by_cases hi : i = l
    · subst hi; rw [glue_self, hG]
    · rw [glue_rest l G y ⟨i, hi⟩]; exact hy.1 ⟨i, hi⟩ v
  · by_cases hi : i = l
    · subst hi
      rw [glue_self] at h1
      rw [glue_rest i G y ⟨j, hij.symm⟩] at h2
      exact hav u v h1 (Or.inr ⟨_, h2⟩)
    · rw [glue_rest l G y ⟨i, hi⟩] at h1
      by_cases hj : j = l
      · subst hj
        rw [glue_self] at h2
        exact hav u v h2 (Or.inr ⟨_, h1⟩)
      · rw [glue_rest l G y ⟨j, hj⟩] at h2
        exact hy.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Subtype.val h)) u v h1 h2
  · by_cases hi : i = l
    · subst hi
      rw [glue_self] at h1
      exact hav u v h1 (Or.inl h2)
    · rw [glue_rest l G y ⟨i, hi⟩] at h1
      exact hy.2.2 ⟨i, hi⟩ u v h1 h2

lemma card_nbh_eq_deg (G : SimpleGraph V) (v : V) : (nbh G v).card = Gap.deg G v := rfl

/-- A tuple is given by the graph at `l` and the other graphs. -/
noncomputable def splitEquiv (F : SimpleGraph V) (D : ι → V → ℕ) (l : ι) : Gap.Tuple F D ≃
    Σ y : Gap.Tuple F (cut l D), GraphState (Gap.uni F y.1) (D l) where
  toFun x := ⟨⟨cut l x.1, IsTuple.cut x.2 l⟩, ⟨x.1 l, x.2.1 l, IsTuple.avoids x.2 l⟩⟩
  invFun p := ⟨glue l p.2.1 p.1.1, glue_isTuple l p.1.2 p.2.2.1 p.2.2.2⟩
  left_inv x := Subtype.ext (family_ext l (cut_glue _ _ _) (glue_self _ _ _))
  right_inv p := by
    have key : ∀ a b : Σ y : Gap.Tuple F (cut l D), GraphState (Gap.uni F y.1) (D l),
        a.1.1 = b.1.1 → a.2.1 = b.2.1 → a = b := by
      rintro ⟨⟨a, ha⟩, ⟨A, hA⟩⟩ ⟨⟨b, hb⟩, ⟨B, hB⟩⟩ h1 h2
      dsimp only at h1 h2
      subst h1; subst h2; rfl
    exact key _ _ (cut_glue _ _ _) (glue_self _ _ _)

/-- **Conditional uniformity:** under the uniform law on the tuples of disjoint graphs, the graph `G_l`
is uniform, given the others. -/
theorem cond_uniform (l : ι) (E : SimpleGraph V → SimpleGraph V → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ y : Gap.Tuple F (cut l D),
      uProb (fun G : GraphState (Gap.uni F y.1) (D l) => E G.1 (Gap.uni F y.1)) ≤ p) :
    uProb (fun x : Gap.Tuple F D => E (x.1 l) (allBut F x.1 l)) ≤ p := by
  classical
  have key : ∀ {Y : Type} [Fintype Y] (P : Y → Prop), uProb P ≤ p ↔
      ∑ y, (if P y then (1 : ℝ) else 0) ≤ p * Fintype.card Y := by
    intro Y _ P
    rw [uProb_eq, uExp]
    rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      simp [hp]
    · rw [div_le_iff₀ (by exact_mod_cast h0)]
  have h1 : ∑ x : Gap.Tuple F D, (if E (x.1 l) (allBut F x.1 l) then (1 : ℝ) else 0) =
      ∑ q : Σ y : Gap.Tuple F (cut l D), GraphState (Gap.uni F y.1) (D l),
        if E q.2.1 (Gap.uni F q.1.1) then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (splitEquiv F D l) _ _ fun x => rfl
  rw [key, h1, Fintype.sum_sigma, Fintype.card_congr (splitEquiv F D l), Fintype.card_sigma]
  push_cast
  rw [mul_sum]
  exact sum_le_sum fun y _ => (key _).1 (h y)

end Others

/-! ### The data -/

section GoodData

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {k : ℕ} {F : SimpleGraph V} {D : ι → V → ℕ} {T : ι → Prop}

/-- The data (i), (ii) of Lemma 7.9 with the condition (7.12): disjoint graphs `x_i` with the degree
lists `D_i` that avoid `F`, and a packing `P` that covers exactly the pairs outside `F` and these
graphs, such that every graph with an index in `T` passes the tests relative to all the others. -/
structure IsGoodData (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) (x : ι → SimpleGraph V)
    (P : Finset (Finset V)) : Prop where
  tuple : Gap.IsTuple F D x
  packing : IsPacking P
  leave : leaveGraph P = Gap.uni F x
  good : ∀ i, T i → Tests k 1 (nbh (allBut F x i)) (x i)

/-- The set `𝒟'` of Section 7.8. -/
abbrev GoodData (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) : Type :=
  {z : (ι → SimpleGraph V) × Finset (Finset V) // IsGoodData k F D T z.1 z.2}

noncomputable instance : Fintype (GoodData k F D T) := Fintype.ofFinite _

lemma freeLeave_others {x : ι → SimpleGraph V} {P : Finset (Finset V)} (hx : Gap.IsTuple F D x)
    (h : leaveGraph P = Gap.uni F x) (l : ι) : freeLeave (allBut F x l) P = x l := by
  ext u v
  change (leaveGraph P).Adj u v ∧ ¬(allBut F x l).Adj u v ↔ _
  rw [h, uni_split l]
  have := IsTuple.avoids hx l u v
  tauto

lemma freeDeg_others {x : ι → SimpleGraph V} {P : Finset (Finset V)} (hx : Gap.IsTuple F D x)
    (h : leaveGraph P = Gap.uni F x) (l : ι) (v : V) : freeDeg (allBut F x l) P v = D l v := by
  classical
  rw [← hx.1 l v, Gap.deg, freeDeg, freeLeave_others hx h l]

/-- The graphs with an index different from `l`. -/
def res (l : ι) (z : GoodData k F D T) : Gap.Tuple F (cut l D) := ⟨cut l z.1.1, IsTuple.cut z.2.tuple l⟩

open Classical in
/-- The number `W^*_l` of completions of the other graphs to data. -/
noncomputable def fibre (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) (l : ι)
    (y : Gap.Tuple F (cut l D)) : ℕ := (univ.filter fun z : GoodData k F D T => res l z = y).card

/-- `W^*_l ≤ W_l`: the free leave of the packing, relative to the other graphs, is the graph `T_l`. -/
lemma fibre_le {l : ι} (hl : T l) (y : Gap.Tuple F (cut l D)) :
    fibre k F D T l y ≤ Z k 1 (Gap.uni F y.1) (D l) := by
  classical
  refine card_le_card_of_injOn (fun z => z.1.2) (fun z hz => ?_) fun z hz z' hz' h => ?_
  · have h1 : cut l z.1.1 = y.1 := congrArg Subtype.val (mem_filter.1 hz).2
    obtain ⟨h2, h3, h4, h5⟩ := z.2
    refine mem_goodHost.2 ⟨mem_host.2 ⟨h3, ?_, fun v => ?_⟩, ?_⟩
    · rw [h4, ← h1]
      exact fun u v h => (uni_split l).2 (Or.inl h)
    · rw [← h1]; exact freeDeg_others h2 h4 l v
    · rw [← h1]
      change Tests k 1 (nbh (allBut F z.1.1 l)) (freeLeave (allBut F z.1.1 l) z.1.2)
      rw [freeLeave_others h2 h4 l]; exact h5 l hl
  · have h1 : cut l z.1.1 = cut l z'.1.1 :=
      congrArg Subtype.val ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)
    have h2 : z.1.2 = z'.1.2 := h
    have h3 : z.1.1 l = z'.1.1 l := by
      rw [← freeLeave_others z.2.tuple z.2.leave l, ← freeLeave_others z'.2.tuple z'.2.leave l, h2]
      change freeLeave (Gap.uni F (cut l z.1.1)) _ = freeLeave (Gap.uni F (cut l z'.1.1)) _
      rw [h1]
    exact Subtype.ext (Prod.ext (family_ext l h1 h3) h2)

/-- The event that the other graphs pass the tests with multiplier `1/4` among themselves. -/
def Quarter (k : ℕ) (F : SimpleGraph V) (T : ι → Prop) (l : ι) (y : Rest l → SimpleGraph V) : Prop :=
  ∀ i : Rest l, T i.1 → Tests k (1 / 4) (nbh (allBut F y i)) (y i)

/-- `Z_{1/4} ≤ W^*_l` if the other graphs pass the tests with multiplier `1/4` among themselves. -/
lemma le_fibre {l : ι} (y : Gap.Tuple F (cut l D)) (hy : Quarter k F T l y.1) :
    Z k (1 / 4) (Gap.uni F y.1) (D l) ≤ fibre k F D T l y := by
  classical
  refine (card_le_card (t := (univ.filter fun z : GoodData k F D T => res l z = y).image
    fun z => z.1.2) fun P hP => ?_).trans card_image_le
  obtain ⟨h1, h2⟩ := mem_goodHost.1 hP
  obtain ⟨h3, h4, h5⟩ := mem_host.1 h1
  set G := freeLeave (Gap.uni F y.1) P with hG
  have hx : Gap.IsTuple F D (glue l G y.1) :=
    glue_isTuple l y.2 (fun v => by rw [← h5 v]; rfl) fun u v h => h.2
  have hoth : allBut F (glue l G y.1) l = Gap.uni F y.1 := by rw [allBut, cut_glue]
  have hleave : leaveGraph P = Gap.uni F (glue l G y.1) := by
    ext u v
    rw [uni_split l, hoth, glue_self]
    change _ ↔ _ ∨ ((leaveGraph P).Adj u v ∧ ¬_)
    have := @h4 u v
    tauto
  refine mem_image.2 ⟨⟨(glue l G y.1, P), hx, h3, hleave, fun i hi => ?_⟩,
    mem_filter.2 ⟨mem_univ _, Subtype.ext (cut_glue _ _ _)⟩, rfl⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ (7 / 10 : ℝ) := by positivity
  change Tests k 1 (nbh (allBut F (glue l G y.1) i)) (glue l G y.1 i)
  by_cases hil : i = l
  · subst hil
    rw [glue_self, hoth]
    exact h2.mono (by norm_num)
  · have h6 := hy ⟨i, hil⟩ hi
    rw [glue_rest l G y.1 ⟨i, hil⟩]
    have h7 := h6.mono (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    refine ⟨h7.rect, h7.rows, fun u v => ?_⟩
    have h8 := h6.fixed u v
    have h9 := h2.fixed v u
    have h10 : nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F (glue l G y.1) i) v ⊆
        (nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F y.1 ⟨i, hil⟩) v) ∪ (nbh G v ∩ nbh (Gap.uni F y.1) u) := by
      intro w hw
      obtain ⟨h11, h12⟩ := mem_inter.1 hw
      rw [mem_nbh] at h11 h12
      rcases allBut_adj.1 h12 with h13 | ⟨j, hj, h13⟩
      · exact mem_union_left _ (mem_inter.2 ⟨mem_nbh.2 h11, mem_nbh.2 (allBut_adj.2 (Or.inl h13))⟩)
      · by_cases hjl : j = l
        · subst hjl
          rw [glue_self] at h13
          exact mem_union_right _ (mem_inter.2 ⟨mem_nbh.2 h13, mem_nbh.2 (Or.inr ⟨_, h11⟩)⟩)
        · rw [glue_rest l G y.1 ⟨j, hjl⟩] at h13
          exact mem_union_left _ (mem_inter.2 ⟨mem_nbh.2 h11, mem_nbh.2 (allBut_adj.2
            (Or.inr ⟨⟨j, hjl⟩, fun h => hj (congrArg Subtype.val h), h13⟩))⟩)
    have h11 : ((nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F (glue l G y.1) i) v).card : ℝ) ≤
        (nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F y.1 ⟨i, hil⟩) v).card +
          (nbh G v ∩ nbh (Gap.uni F y.1) u).card := by
      exact_mod_cast (card_le_card h10).trans (card_union_le _ _)
    linarith

/-- A sum over the data of a function of the graphs different from `T_l`. -/
lemma sum_data (l : ι) (φ : Gap.Tuple F (cut l D) → ℝ) :
    ∑ z : GoodData k F D T, φ (res l z) = ∑ y, (fibre k F D T l y : ℝ) * φ y := by
  classical
  rw [← sum_fiberwise (univ : Finset (GoodData k F D T)) (fun z => res l z) (fun z => φ (res l z))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun z hz => congrArg φ (mem_filter.1 hz).2, sum_const, nsmul_eq_mul]
  rfl

/-- **The density:** under the uniform law on `𝒟'` the graphs different from `T_l` have the density
`g_l = W^*_l / 𝔼 W^*_l`. -/
lemma density (l : ι) (hne : Nonempty (GoodData k F D T)) (φ : Gap.Tuple F (cut l D) → ℝ) :
    uExp (fun z : GoodData k F D T => φ (res l z)) =
      uExp fun y => (fibre k F D T l y : ℝ) / uExp (fun y => (fibre k F D T l y : ℝ)) * φ y := by
  have : Nonempty (Gap.Tuple F (cut l D)) := hne.map (res l)
  have h1 := sum_data (k := k) (T := T) l (fun _ : Gap.Tuple F (cut l D) => (1 : ℝ))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) < Fintype.card (GoodData k F D T) := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < Fintype.card (Gap.Tuple F (cut l D)) := by exact_mod_cast Fintype.card_pos
  have h4 := h2.ne'
  have h5 := h3.ne'
  rw [uExp, sum_data, uExp, uExp, ← h1, div_eq_div_iff h4 h5, sum_mul, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  field_simp

end GoodData

/-! ### Lemma 7.11 -/

section Lemma711

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The indices of the graphs `T_1, T_2, T_3`; the index `none` belongs to the free leave `A'`. -/
def IsGroup (j : Option (Fin 3)) : Prop := j ≠ none

/-- The set `𝒟'` for one free leave and three groups. -/
abbrev GroupData (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) : Type := GoodData k F D IsGroup

lemma some_ne (l : Fin 3) : (some (l + 1) : Option (Fin 3)) ≠ some l ∧
    (some (l + 2) : Option (Fin 3)) ≠ some l := by
  revert l; decide

/-- The index of the free leave, as an index different from `l`. -/
def freeIdx (l : Fin 3) : Rest (some l) := ⟨none, (Option.some_ne_none l).symm⟩

/-- The product `f_i f_{i'}` for the two groups `i, i'` different from `l`, as a function of the graphs
different from `T_l`. -/
def pairF (f : Fin 3 → SimpleGraph V → ℝ) (l : Fin 3) (y : Rest (some l) → SimpleGraph V) : ℝ :=
  f (l + 1) (y ⟨some (l + 1), (some_ne l).1⟩) * f (l + 2) (y ⟨some (l + 2), (some_ne l).2⟩)

/-- **The input from Proposition 5.7:** for each `l`, under the uniform law `ℚ_l` on the triples
`(A', T_i, T_{i'})` of disjoint graphs that avoid `F`, the first two moments of `f_i f_{i'}` are
`1 + O(δ)`. -/
structure PairMoments (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ)
    (f : Fin 3 → SimpleGraph V → ℝ) (δ : ℝ) : Prop where
  first : ∀ l, |uExp (fun y : Gap.Tuple F (cut (some l) D) => pairF f l y.1) - 1| ≤ δ
  second : ∀ l, |uExp (fun y : Gap.Tuple F (cut (some l) D) => pairF f l y.1 ^ 2) - 1| ≤ δ

lemma PairMoments.mono {F : SimpleGraph V} {D : Option (Fin 3) → V → ℕ}
    {f : Fin 3 → SimpleGraph V → ℝ} {δ δ' : ℝ} (h : PairMoments F D f δ) (hδ : δ ≤ δ') :
    PairMoments F D f δ' := ⟨fun l => (h.first l).trans hδ, fun l => (h.second l).trans hδ⟩

/-- The product `f_1 f_2 f_3` on the data. -/
def tripleF {k : ℕ} {F : SimpleGraph V} {D : Option (Fin 3) → V → ℕ} (f : Fin 3 → SimpleGraph V → ℝ)
    (z : GroupData k F D) : ℝ := f 0 (z.1.1 (some 0)) * f 1 (z.1.1 (some 1)) * f 2 (z.1.1 (some 2))

/-- The density `g_l` of Section 7.8. -/
noncomputable def dens (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (l : Fin 3)
    (y : Gap.Tuple F (cut (some l) D)) : ℝ :=
  (fibre k F D IsGroup (some l) y : ℝ) / uExp fun y => (fibre k F D IsGroup (some l) y : ℝ)

lemma dens_nonneg {k : ℕ} {F : SimpleGraph V} {D : Option (Fin 3) → V → ℕ} (l : Fin 3)
    (y : Gap.Tuple F (cut (some l) D)) : 0 ≤ dens k F D l y :=
  div_nonneg (Nat.cast_nonneg _) (uExp_nonneg fun _ => Nat.cast_nonneg _)

lemma card_rest_le {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι) :
    Fintype.card (Rest l) ≤ Fintype.card ι := Fintype.card_subtype_le _

end Lemma711

/-- The hypotheses on the parameters: `F` has maximum degree at most `c k`, and all degree lists are
`k + O(1)`. -/
structure Param {V ι : Type} [Fintype V] (c : ℝ) (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) :
    Prop where
  forb : ∀ v, (forbDeg F v : ℝ) ≤ c * k
  deg : ∀ i v, |(D i v : ℝ) - k| ≤ c

/-- The constant for the forbidden graphs in Section 7.8. -/
noncomputable def groupConst (c : ℝ) : ℝ := uniConst c 4

lemma le_groupConst {c : ℝ} (hc : 1 ≤ c) : c ≤ groupConst c := le_uniConst hc 4

/-- **(7.13)–(7.14):** for every `l` the density `g_l` satisfies `𝔼 g_l^4 ≤ 1 + ε` and `𝔼 g_l^8 ≤ 4`. -/
theorem group_density {κ c ε : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ), Range κ c k (Fintype.card V) →
      Param c k F D → Nonempty (GroupData k F D) → ∀ l : Fin 3,
      uExp (fun y => dens k F D l y ^ 4) ≤ 1 + ε ∧ uExp (fun y => dens k F D l y ^ 8) ≤ 4 := by
  classical
  have hc' := le_groupConst hc
  have hc1 : 1 ≤ groupConst c := hc.trans hc'
  obtain ⟨N₁, h1⟩ := corollary_7_6_small hκ hκ1 hc one_pos 4 (show 0 < ε / 32 by positivity)
  obtain ⟨N₂, h2⟩ := lemma_7_3 hκ hκ1 hc1 (show (0 : ℝ) < 1 / 4 by norm_num) one_pos 1
  obtain ⟨N₃, h3⟩ := lemma_7_7 hκ hκ1 hc1 (show (0 : ℝ) < 1 / 4 by norm_num) 1
  obtain ⟨N₄, -, h4⟩ := Range.small hκ hκ1 hc 1 (4 / (ε / 128) ^ 2 + 64 / ε) one_pos
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro V _ _ hN k F D hR hP hne l
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4⟩ := hN
  obtain ⟨-, hk1, hsmall, -⟩ := h4 k _ n4 hR
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard : Fintype.card (Option (Fin 3)) = 4 := by simp
  have hQ : Fintype.card (Rest (some l)) ≤ 4 := (card_rest_le _).trans hcard.le
  have : Nonempty (Gap.Tuple F (cut (some l) D)) := hne.map (res (some l))
  have hNp : (0 : ℝ) < Fintype.card V := by
    obtain ⟨z⟩ := hne
    have : Nonempty V := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have h5 : Fintype.card V = 0 := Fintype.card_eq_zero
      have h6 := hR.hi
      rw [h5, Nat.cast_zero, Real.zero_rpow hκ.ne', mul_zero] at h6
      linarith
    exact_mod_cast Fintype.card_pos
  have hNi : (4 / (ε / 128) ^ 2 + 64 / ε) * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
    refine le_trans ?_ hsmall
    rw [div_eq_mul_inv]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hk'
  have hi0 : 0 < (Fintype.card V : ℝ)⁻¹ := by positivity
  have hi1 : (Fintype.card V : ℝ)⁻¹ ≤ ε / 64 := by
    have h5 : 64 / ε * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ 4 / (ε / 128) ^ 2 * (Fintype.card V : ℝ)⁻¹ := by positivity
      linarith
    rw [div_mul_eq_mul_div, div_le_one hε] at h5
    linarith
  have hi2 : 4 * (Fintype.card V : ℝ)⁻¹ ≤ (ε / 128) ^ 2 := by
    have h5 : 4 / (ε / 128) ^ 2 * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ 64 / ε * (Fintype.card V : ℝ)⁻¹ := by positivity
      linarith
    rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at h5
  -- (7.1) for the unions
  have hun : ∀ y : Gap.Tuple F (cut (some l) D), Setting (groupConst c) k (Gap.uni F y.1) (D (some l)) :=
    fun y => ⟨forb_uni hc hQ hk1 hP.forb (fun i => hP.deg i.1) y.2, fun v => (hP.deg _ v).trans hc'⟩
  -- the moments of `W_l`
  have hW := h1 n1 hQ k F (cut (some l) D) (D (some l)) hR hP.forb (fun i => hP.deg i.1)
    (hP.deg (some l)) (by
      obtain ⟨z⟩ := hne
      refine ⟨res (some l) z, ?_⟩
      have h5 : 0 < fibre k F D IsGroup (some l) (res (some l) z) :=
        card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      exact (h5.trans_le (fibre_le (by simp [IsGroup]) _)).ne')
  -- the exceptional triples
  have hB : uProb (fun y : Gap.Tuple F (cut (some l) D) => ¬Quarter k F IsGroup (some l) y.1) ≤
      (ε / 128) ^ 2 := by
    have h5 : ∀ i : Rest (some l), uProb (fun y : Gap.Tuple F (cut (some l) D) =>
        ¬Tests k (1 / 4) (nbh (allBut F y.1 i)) (y.1 i)) ≤ (Fintype.card V : ℝ)⁻¹ := by
      intro i
      refine cond_uniform i (fun G H => ¬Tests k (1 / 4) (nbh H) G) hi0.le fun y => ?_
      have h6 := h3 n3 k (Gap.uni F y.1) (cut (some l) D i) (hR.mono hc')
        ⟨forb_uni hc ((card_rest_le _).trans hQ) hk1 hP.forb (fun j => hP.deg j.1.1) y.2,
          fun v => (hP.deg _ v).trans hc'⟩
      rw [pow_one] at h6
      exact (uProb_mono fun G hG h7 => hG h7.tests).trans h6
    refine (uProb_mono (Q := fun y : Gap.Tuple F (cut (some l) D) => ∃ i : Rest (some l),
      ¬Tests k (1 / 4) (nbh (allBut F y.1 i)) (y.1 i)) fun y hy => ?_).trans
        ((uProb_exists_le _ h5).trans ?_)
    · unfold Quarter at hy
      push Not at hy
      obtain ⟨i, -, hi⟩ := hy
      exact ⟨i, hi⟩
    · refine le_trans ?_ hi2
      gcongr
      exact_mod_cast hQ
  have hmain := density_bounds hε hε1 hW
    (W' := fun y => (fibre k F D IsGroup (some l) y : ℝ)) (fun y => Nat.cast_nonneg _)
    (fun y => Nat.cast_le.2 (fibre_le (by simp [IsGroup]) y)) _ (fun y hy => ?_) hB
  · exact hmain.2.2
  · rw [not_not] at hy
    refine le_trans ?_ (Nat.cast_le.2 (le_fibre y hy))
    have h5 := h2 n2 k (Gap.uni F y.1) (D (some l)) (hR.mono hc') (hun y)
    rw [pow_one] at h5
    have h6 : (Fintype.card V : ℝ)⁻¹ * (Z k 1 (Gap.uni F y.1) (D (some l)) : ℝ) ≤
        ε / 64 * Z k 1 (Gap.uni F y.1) (D (some l)) := by gcongr
    linarith

section Transfer711

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {F : SimpleGraph V}
  {D : Option (Fin 3) → V → ℕ} {f : Fin 3 → SimpleGraph V → ℝ}

/-- The mean of a function of the graphs different from `T_l`. -/
lemma uExp_group (l : Fin 3) (hne : Nonempty (GroupData k F D))
    (φ : Gap.Tuple F (cut (some l) D) → ℝ) :
    uExp (fun z : GroupData k F D => φ (res (some l) z)) = uExp fun y => dens k F D l y * φ y :=
  density (some l) hne φ

lemma pairF_res (l : Fin 3) (z : GroupData k F D) : pairF f l (res (some l) z).1 =
    f (l + 1) (z.1.1 (some (l + 1))) * f (l + 2) (z.1.1 (some (l + 2))) := rfl

/-- The three products in cyclic order. -/
lemma pairF_values (z : GroupData k F D) :
    pairF f 2 (res (some 2) z).1 = f 0 (z.1.1 (some 0)) * f 1 (z.1.1 (some 1)) ∧
    pairF f 0 (res (some 0) z).1 = f 1 (z.1.1 (some 1)) * f 2 (z.1.1 (some 2)) ∧
    pairF f 1 (res (some 1) z).1 = f 2 (z.1.1 (some 2)) * f 0 (z.1.1 (some 0)) := ⟨rfl, rfl, rfl⟩

lemma pairF_nonneg (hf : ∀ i G, 0 ≤ f i G) (l : Fin 3) (y : Rest (some l) → SimpleGraph V) :
    0 ≤ pairF f l y := mul_nonneg (hf _ _) (hf _ _)

lemma tripleF_nonneg (hf : ∀ i G, 0 ≤ f i G) (z : GroupData k F D) : 0 ≤ tripleF f z :=
  mul_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hf _ _)

/-- Item C of the blueprint, for an event `E` determined by the free leave. -/
lemma triple_upper (hne : Nonempty (GroupData k F D)) (hf : ∀ i G, 0 ≤ f i G)
    (E : SimpleGraph V → Prop) [DecidablePred E] {B : ℝ}
    (h : ∀ l : Fin 3, uExp (fun y : Gap.Tuple F (cut (some l) D) =>
      if E (y.1 (freeIdx l)) then dens k F D l y * pw (pairF f l y.1) else 0) ≤ B) :
    uExp (fun z : GroupData k F D => if E (z.1.1 none) then tripleF f z else 0) ≤ B := by
  have h1 : ∀ l : Fin 3, uExp (fun z : GroupData k F D =>
      if E (z.1.1 none) then pw (pairF f l (res (some l) z).1) else 0) ≤ B := by
    intro l
    have h2 := uExp_group l hne fun y =>
      if E (y.1 (freeIdx l)) then pw (pairF f l y.1) else 0
    simp only [mul_ite, mul_zero] at h2
    exact (le_of_eq h2).trans (h l)
  have h3 := Prob.Finite.mono
    (f := fun z : GroupData k F D => 3 * if E (z.1.1 none) then tripleF f z else 0)
    (g := fun z => ((if E (z.1.1 none) then pw (pairF f 2 (res (some 2) z).1) else 0) +
      if E (z.1.1 none) then pw (pairF f 0 (res (some 0) z).1) else 0) +
        if E (z.1.1 none) then pw (pairF f 1 (res (some 1) z).1) else 0) fun z => by
      split_ifs
      · obtain ⟨e1, e2, e3⟩ := pairF_values (f := f) z
        rw [e1, e2, e3]
        exact amgm_pw (hf _ _) (hf _ _) (hf _ _)
      · norm_num
  rw [uExp_mul, uExp_add, uExp_add] at h3
  linarith [h1 0, h1 1, h1 2]

end Transfer711

/-- **Lemma 7.11(i).** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`. If the moments of Proposition 5.7 hold with a
small error `δ` and good data exist, then `|𝔼_{𝒟'}[f_1 f_2 f_3] - 1| ≤ ε` for `N ≥ N₀`. -/
theorem lemma_7_11_i {κ c ε : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (f : Fin 3 → SimpleGraph V → ℝ),
      Range κ c k (Fintype.card V) → Param c k F D → (∀ i G, 0 ≤ f i G) → PairMoments F D f δ →
      Nonempty (GroupData k F D) → |uExp (fun z : GroupData k F D => tripleF f z) - 1| ≤ ε := by
  classical
  set t := min 1 (ε / 9) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : 9 * t ≤ ε := by linarith [min_le_right 1 (ε / 9)]
  obtain ⟨N₀, h⟩ := group_density hκ hκ1 hc (show 0 < t ^ 2 by positivity) (pow_le_one₀ ht0.le ht1)
  refine ⟨t ^ 2, N₀, by positivity, ?_⟩
  intro V _ _ hN k F D f hR hP hf hm hne
  have hden := h hN k F D hR hP hne
  have hY : ∀ l, Nonempty (Gap.Tuple F (cut (some l) D)) := fun l => hne.map (res (some l))
  have hup : uExp (fun z : GroupData k F D => tripleF f z) ≤ 1 + t ^ 2 := by
    have h1 := triple_upper (k := k) (D := D) (f := f) hne hf (fun _ => True) (B := 1 + t ^ 2)
      fun l => ?_
    · simpa using h1
    · simp only [ite_true]
      refine (Prob.Finite.mono fun y => young_pw (dens k F D l y) (pairF_nonneg hf l y.1)).trans ?_
      rw [uExp_add, uExp_mul, uExp_mul]
      linarith [(hden l).1, (abs_le.1 (hm.second l)).2]
  have hlow : 1 - uExp (fun z : GroupData k F D => tripleF f z) ≤ 9 * t := by
    have h1 : ∀ l : Fin 3, uExp (fun z : GroupData k F D =>
        |pairF f l (res (some l) z).1 - 1|) ≤ 3 * t := by
      intro l
      have := hY l
      rw [uExp_group l hne fun y => |pairF f l y.1 - 1|]
      exact loss_bound ht0 ht1 (hden l).1 (hm.first l) (hm.second l)
    have h2 := Prob.Finite.mono (f := fun z : GroupData k F D => 1 - tripleF f z)
      (g := fun z => (|pairF f 2 (res (some 2) z).1 - 1| + |pairF f 0 (res (some 0) z).1 - 1|) +
        |pairF f 1 (res (some 1) z).1 - 1|) fun z => by
      obtain ⟨e1, e2, e3⟩ := pairF_values (f := f) z
      rw [e1, e2, e3]
      exact lower_cycle (hf _ _) (hf _ _) (hf _ _)
    rw [uExp_sub, uExp_add, uExp_add, Prob.Finite.constant] at h2
    linarith [h1 0, h1 1, h1 2]
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma 7.11(ii).** Let `ℰ_0` be an event that is determined by the free leave `A'`. If its
probability is at most `N^{-8(K+1)}` for a uniform graph with the degrees `d'` that avoids `H`, for all
`H ⊇ F` of maximum degree `O(k)`, then `𝔼_{𝒟'}[1_{ℰ_0} f_1 f_2 f_3] ≤ N^{-K}`. The moments of
Proposition 5.7 are only needed up to a constant. -/
theorem lemma_7_11_ii {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (f : Fin 3 → SimpleGraph V → ℝ),
      Range κ c k (Fintype.card V) → Param c k F D → (∀ i G, 0 ≤ f i G) → PairMoments F D f 1 →
      Nonempty (GroupData k F D) → ∀ (E : SimpleGraph V → Prop) [DecidablePred E],
      (∀ H : SimpleGraph V, F ≤ H → (∀ v, (forbDeg H v : ℝ) ≤ groupConst c * k) →
        uProb (fun A : GraphState H (D none) => E A.1) ≤ ((Fintype.card V : ℝ) ^ (8 * (K + 1)))⁻¹) →
      uExp (fun z : GroupData k F D => if E (z.1.1 none) then tripleF f z else 0) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ := by
  classical
  obtain ⟨N₀, h⟩ := group_density hκ hκ1 hc one_pos le_rfl
  obtain ⟨N₁, -, h1⟩ := Range.small hκ hκ1 hc 1 1 one_pos
  refine ⟨max N₀ (max N₁ 7), ?_⟩
  intro V _ _ hN k F D f hR hP hf hm hne E _ hE
  simp only [max_le_iff] at hN
  obtain ⟨n0, n1, n2⟩ := hN
  obtain ⟨-, hk1, -, -⟩ := h1 k _ n1 hR
  have hden := h n0 k F D hR hP hne
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have hN7 : (7 : ℝ) ≤ N := by rw [hNd]; exact_mod_cast n2
  have hN0 : 0 < N := by linarith
  set t := (N ^ (K + 1))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  refine triple_upper hne hf E fun l => ?_
  have hYl : Nonempty (Gap.Tuple F (cut (some l) D)) := hne.map (res (some l))
  have hp : uProb (fun y : Gap.Tuple F (cut (some l) D) => E (y.1 (freeIdx l))) ≤ t ^ 8 := by
    have e : t ^ 8 = (N ^ (8 * (K + 1)))⁻¹ := by rw [ht, inv_pow, ← pow_mul, mul_comm]
    rw [e]
    refine cond_uniform (freeIdx l : Rest (some l)) (fun G _ => E G) (by positivity) fun y => ?_
    refine hE _ (fun u v huv => Or.inl huv) ?_
    exact forb_uni hc ((card_rest_le _).trans ((card_rest_le _).trans (by simp))) hk1 hP.forb
      (fun j => hP.deg j.1.1) y.2
  have h2 : ∀ y : Gap.Tuple F (cut (some l) D),
      (if E (y.1 (freeIdx l)) then dens k F D l y * pw (pairF f l y.1) else 0) ≤
        t * (dens k F D l y ^ 8 + pairF f l y.1 ^ 2) +
          1 / t ^ 7 * if E (y.1 (freeIdx l)) then (1 : ℝ) else 0 := by
    intro y
    split_ifs
    · rw [mul_one]; exact young_scaled (pairF_nonneg hf l y.1) ht0
    · rw [mul_zero, add_zero]; positivity
  refine (Prob.Finite.mono h2).trans ?_
  rw [uExp_add, uExp_mul, uExp_add, uExp_mul, ← uProb_eq]
  have h3 : 1 / t ^ 7 * uProb (fun y : Gap.Tuple F (cut (some l) D) => E (y.1 (freeIdx l))) ≤ t := by
    calc _ ≤ 1 / t ^ 7 * t ^ 8 := by gcongr
      _ = t := by field_simp
  have h4 : t * (uExp (fun y => dens k F D l y ^ 8) +
      uExp fun y : Gap.Tuple F (cut (some l) D) => pairF f l y.1 ^ 2) ≤ t * 6 := by
    gcongr
    linarith [(hden l).2, (abs_le.1 (hm.second l)).2]
  have h5 : 7 * t ≤ (N ^ K)⁻¹ := by
    rw [ht, pow_succ, mul_inv, ← mul_assoc, mul_comm (7 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one hN0]; exact hN7
  linarith

end StsV4.Host

end
