module

public import StsV4.Pinning.Concentration
public import StsV4.Host.Restricted

/-!
# The local law with prescribed degrees

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Sections 4.3 to 4.6 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

* `Sc`: the scale. All powers of `h` are powers of `t = h^{1/4}`, and `ρ` bounds the deviations of the
  degrees, the codegrees and the rectangles.
* `walk_count`, `chain_count`, `lemma_4_4`: **Lemma 4.4**, the number of open chains in a good packing.
* `counts`, `crude`, `lemma_4_6`: **Lemma 4.6**, the crude bound `ℙ_d(𝒮) = O(w(𝒮))`.
* `local_law_scale`, `theorem_4_1`: **Theorem 4.1**. All hypotheses of `Pinning.pinned_local_law` are
  discharged.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Pinning.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Host StsV4.Pinning.Concentration
open scoped Matrix.Norms.L2Operator

/-! ### The scale -/

/-- The scale of Section 4: `h = t^4`, `h^3 ≤ N ≤ t^R`, and `ρ = O(√(h log N))` is small compared with
`t^3 / log N`. -/
structure Sc (h t ρ : ℝ) (R N : ℕ) : Prop where
  one_le : 1 ≤ t
  pow : t ^ 4 = h
  lo : t ^ 12 ≤ (N : ℝ)
  hi : (N : ℝ) ≤ t ^ R
  rho : 1 ≤ ρ
  small : 32 * ρ * Real.log (2 * N) ≤ t ^ 3

namespace Sc

variable {h t ρ : ℝ} {R N : ℕ} (s : Sc h t ρ R N)
include s

lemma pos : 0 < t := lt_of_lt_of_le one_pos s.one_le
lemma h_pos : 0 < h := by rw [← s.pow]; exact pow_pos s.pos _
lemma one_le_h : 1 ≤ h := by rw [← s.pow]; exact one_le_pow₀ s.one_le
lemma N_pos : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos s.pos _) s.lo
lemma one_le_N : (1 : ℝ) ≤ N := (one_le_pow₀ s.one_le).trans s.lo
lemma log_half : 1 / 2 ≤ Real.log (2 * N) := by
  have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [s.one_le_N] : (2 : ℝ) ≤ 2 * N)
  linarith [Real.log_two_gt_d9]
lemma rho_le : ρ ≤ t ^ 3 := by nlinarith [s.small, s.log_half, s.rho]
lemma rho_le_h : ρ ≤ h := by
  rw [← s.pow]; exact s.rho_le.trans (pow_le_pow_right₀ s.one_le (by norm_num))
lemma h_mul_le : h * t ^ 8 ≤ N := by rw [← s.pow, ← pow_add]; exact s.lo
lemma h_le_N : h ≤ N :=
  (le_mul_of_one_le_right s.h_pos.le (one_le_pow₀ s.one_le)).trans s.h_mul_le

end Sc

/-- The bounds of Lemma 4.3 with one parameter `ρ`, together with the window (4.1). -/
structure Pk {V : Type} [Fintype V] [DecidableEq V] (h ρ : ℝ) (d : V → ℕ) (P : Finset (Finset V)) :
    Prop where
  mem : P ∈ host ⊥ d
  win : ∀ v, |(d v : ℝ) - h| ≤ ρ
  rect : ∀ S T : Finset V, |edgesIn (freeLeave ⊥ P) S T - h / Fintype.card V * (S.card * T.card)| ≤
    ρ * √(S.card * T.card)
  rows : ∀ u v, u ≠ v → ((nbh (freeLeave ⊥ P) u ∩ nbh (freeLeave ⊥ P) v).card : ℝ) ≤ ρ

/-! ### Rows and matched points -/

section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} {P : Finset (Finset V)} {x : V}
  {X : Finset V} {h ρ : ℝ}

lemma nbh_bot (x : V) : nbh (⊥ : SimpleGraph V) x = ∅ := by ext; simp

lemma row_matched (hP : Pk h ρ d P) (hx : x ∈ X) {u : V} (hu : u ≠ x) :
    |∑ v : matched P x X, freeMatrix ⊥ P u v - h| ≤ 2 * ρ + 2 * X.card := by
  set A := freeLeave ⊥ P with hA
  have h1 : ∑ v : matched P x X, freeMatrix ⊥ P u v = ((nbh A u ∩ matched P x X).card : ℝ) := by
    rw [sum_coe_sort (matched P x X) fun v => freeMatrix ⊥ P u v, ← sum_adj]
    exact sum_congr rfl fun v _ => freeMatrix_eq ⊥ P u v
  have h2 : (nbh A u).card = (nbh A u ∩ matched P x X).card + (nbh A u \ matched P x X).card :=
    (card_inter_add_card_sdiff _ _).symm
  have h3 : nbh A u \ matched P x X ⊆ X ∪ mates P x X ∪ (nbh A u ∩ nbh A x) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have h4 := compl_matched (F := ⊥) (mem_host.1 hP.mem).1 hx (mem_compl.2 hv2)
    rw [nbh_bot, union_empty] at h4
    simp only [mem_union, mem_inter] at h4 ⊢
    tauto
  have h4 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + X.card + ρ := by
    have h5 := (card_le_card h3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h6 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP.mem).1
    have h7 := hP.rows u x hu
    have h9 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + (mates P x X).card +
      (nbh A u ∩ nbh A x).card := by exact_mod_cast h5
    have h10 : ((mates P x X).card : ℝ) ≤ X.card := by exact_mod_cast h6
    linarith
  have h5 := hP.win u
  rw [← card_nbh_free hP.mem u, ← hA, h2] at h5
  push_cast at h5
  have h6 : (0 : ℝ) ≤ (nbh A u \ matched P x X).card := Nat.cast_nonneg _
  rw [h1, abs_le] at *
  constructor <;> linarith [h5.1, h5.2]

lemma card_matched (hP : Pk h ρ d P) (hx : x ∈ X) :
    (Fintype.card V : ℝ) - (matched P x X).card ≤ 2 * X.card + (h + ρ) := by
  have h1 := card_le_card (compl_matched (F := ⊥) (mem_host.1 hP.mem).1 hx)
  rw [nbh_bot, union_empty] at h1
  have h2 := h1.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_nbh_free hP.mem] at h2
  have h3 := card_add_card_compl (matched P x X)
  have h4 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP.mem).1
  have h6 := (abs_le.1 (hP.win x)).2
  have h7 : (Fintype.card V : ℝ) ≤ (matched P x X).card + (X.card + X.card + d x) := by
    exact_mod_cast (by omega : Fintype.card V ≤ (matched P x X).card + (X.card + X.card + d x))
  linarith

end Rows

/-! ### The number of open chains -/

section Count

variable {R B : ℕ}

/-- The constant of the row estimate. -/
def rowC (B : ℕ) : ℝ := 4 * B + 6

/-- **The number of long walks at a root.** -/
theorem walk_count {V : Type} [Fintype V] [DecidableEq V] {h t ρ : ℝ} {d : V → ℕ}
    {P : Finset (Finset V)} {x : V} {X : Finset V} (hs : Sc h t ρ R (Fintype.card V))
    (hTt : 2 * rowC B ≤ t) (hP : Pk h ρ d P) (hx : x ∈ X) (hXB : X.card ≤ B) (n : ℕ) (hn : R + 1 ≤ n + 1) :
    (∀ u v, u ≠ x → v ≠ x →
      |W (freeMatrix ⊥ P) (linkMatrix P x X) (n + 2) u v - h ^ (n + 3) / Fintype.card V| ≤
        (16 * 4 ^ (n + 1) + 7) * (rowC B / t) * (h ^ (n + 3) / Fintype.card V)) ∧
      ∀ u v, W (freeMatrix ⊥ P) (linkMatrix P x X) (n + 2) u v ≤
        2 / Fintype.card V * (4 * h) ^ (n + 3) := by
  set E := rowC B with hE
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hE1 : 1 ≤ E := by rw [hE, rowC]; linarith
  have h1t := hs.one_le
  have ht0 := hs.pos
  have hk := hs.h_pos
  have hN := hs.N_pos
  have hρ1 := hs.rho
  have hρ3 := hs.rho_le
  have hp := (mem_host.1 hP.mem).1
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set Y := matched P x X with hY
  set M := freeMatrix ⊥ P with hM
  set Q := linkMatrix P x X with hQ
  set η := E / t with hη
  have hXB' : (X.card : ℝ) ≤ B := by exact_mod_cast hXB
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one ht0]; linarith
  have hηk : η * h = E * t ^ 3 := by rw [hη, ← hs.pow]; field_simp
  have h3t : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ h1t
  -- the rows
  have hrow : ∀ u, u ≠ x → |∑ v : Y, M u v - h| ≤ η * h := by
    intro u hu
    refine (row_matched hP hx hu).trans ?_
    rw [hηk, hE, rowC]
    nlinarith
  -- the number of matched points
  have hmiss : N - Y.card ≤ E / 2 * h := by
    have h2 := card_matched hP hx
    have h3 := hs.one_le_h
    have h4 := hs.rho_le_h
    rw [hE, rowC]
    nlinarith
  have hYle : (Y.card : ℝ) ≤ N := by rw [hNd]; exact_mod_cast card_le_univ Y
  have hkN : h * t ^ 8 ≤ N := hs.h_mul_le
  have hpt : ∀ e : ℕ, 1 ≤ e → t ≤ t ^ e := fun e he => by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ e := pow_le_pow_right₀ h1t he
  have hEk : E * h ≤ N := by
    calc E * h ≤ t ^ 8 * h := by
          gcongr
          exact (by linarith : E ≤ t).trans (hpt 8 (by norm_num))
      _ ≤ N := by linarith
  have hYN : N / 2 ≤ Y.card := by linarith
  have hY0 : (0 : ℝ) < Y.card := by linarith
  have : Nonempty Y := by
    have : 0 < Y.card := by exact_mod_cast hY0
    exact (card_pos.1 this).to_subtype
  have hqs : |N / Y.card - 1| ≤ η := by
    rw [show N / Y.card - 1 = (N - Y.card) / Y.card by field_simp, abs_of_nonneg
      (div_nonneg (by linarith) hY0.le), div_le_iff₀ hY0]
    calc N - Y.card ≤ E / 2 * h := hmiss
      _ ≤ η * (N / 2) := by
          have h2 : h * t ≤ N :=
            (mul_le_mul_of_nonneg_left (hpt 8 (by norm_num)) hk.le).trans hkN
          have h3 : η * (N / 2) = E / 2 * (N / t) := by rw [hη]; ring
          rw [h3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [le_div_iff₀ ht0]
      _ ≤ η * Y.card := by gcongr
  obtain ⟨σ, hσ⟩ := exists_match (P := P) (x := x) (X := X) hp
  have hxY : ∀ u : Y, (u : V) ≠ x := fun u h => by
    obtain ⟨v, hv⟩ := mem_matched.1 u.2
    exact (link_ne_zero.1 hv).2.1 (h ▸ hx)
  have hMs : ∀ u v, M u v = M v u := fun u v => by
    rw [hM, freeMatrix_eq, freeMatrix_eq, adj_symm]
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => by rw [hM, freeMatrix_eq]; exact adj_nonneg _ _ _
  -- the normalized matrix on the matched points
  have hB : Good2 η (1 / t) (h⁻¹ • M.submatrix (↑) (↑) : Matrix Y Y ℝ) := by
    have hr : ∀ u : Y, |∑ v : Y, h⁻¹ * M u v - 1| ≤ η := by
      intro u
      rw [← mul_sum, show h⁻¹ * ∑ v : Y, M u v - 1 = h⁻¹ * (∑ v : Y, M u v - h) by
        field_simp, abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk, mul_comm h]
      exact hrow u (hxY u)
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hM0 _ _)
    · simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply] using hr i
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, hMs _ (j : V)]
      exact hr j
    · have hK : 0 < 2 * ρ / h := by positivity
      refine (norm_of_rect _ hK fun S T => ?_).trans ?_
      · have e1 : ∑ i ∈ S, ∑ j ∈ T, (h⁻¹ • M.submatrix (↑) (↑) - Kernel.Words.U :
            Matrix Y Y ℝ) i j =
            h⁻¹ * (edgesIn (freeLeave ⊥ P) (S.map (.subtype _)) (T.map (.subtype _)) -
              h / N * (S.card * T.card)) - (N - Y.card) / N / Y.card * (S.card * T.card) := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
            Kernel.Words.U, Matrix.of_apply, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
            edgesIn, sum_map, Function.Embedding.subtype_apply, hM, freeMatrix_eq, Fintype.card_coe]
          field_simp
          ring
        have e2 := hP.rect (S.map (.subtype _)) (T.map (.subtype _))
        rw [card_map, card_map] at e2
        have hST : (S.card : ℝ) * T.card ≤ Y.card * √((S.card : ℝ) * T.card) := by
          have f1 : (S.card : ℝ) ≤ Y.card := by exact_mod_cast (card_le_univ S).trans (by simp)
          have f2 : (T.card : ℝ) ≤ Y.card := by exact_mod_cast (card_le_univ T).trans (by simp)
          have f3 : √((S.card : ℝ) * T.card) ≤ Y.card := by
            refine Real.sqrt_le_iff.2 ⟨hY0.le, ?_⟩
            rw [sq]; gcongr
          calc (S.card : ℝ) * T.card = √((S.card : ℝ) * T.card) * √((S.card : ℝ) * T.card) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ _ := by gcongr
        set r := √((S.card : ℝ) * T.card) with hr'
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        rw [e1]
        have g1 : |h⁻¹ * (edgesIn (freeLeave ⊥ P) (S.map (.subtype _)) (T.map (.subtype _)) -
            h / N * (S.card * T.card))| ≤ ρ / h * r := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]
          refine e2.trans (le_of_eq ?_)
          field_simp
        have g2 : |(N - Y.card) / N / Y.card * ((S.card : ℝ) * T.card)| ≤ ρ / h * r := by
          have f1 : 0 ≤ (N - Y.card) / N / Y.card :=
            div_nonneg (div_nonneg (by linarith) hN.le) hY0.le
          rw [abs_of_nonneg (mul_nonneg f1 (by positivity))]
          calc _ ≤ (N - Y.card) / N / Y.card * (Y.card * r) := by gcongr
            _ = (N - Y.card) / N * r := by field_simp
            _ ≤ ρ / h * r := by
                refine mul_le_mul_of_nonneg_right ?_ hr0
                rw [div_le_div_iff₀ hN hk]
                calc (N - Y.card) * h ≤ E / 2 * h * h := by gcongr
                  _ ≤ t ^ 4 * h * h := by
                      gcongr
                      exact (by linarith : E / 2 ≤ t).trans (hpt 4 (by norm_num))
                  _ = h * t ^ 8 := by rw [← hs.pow]; ring
                  _ ≤ 1 * N := by rw [one_mul]; exact hkN
                  _ ≤ ρ * N := by gcongr
        calc _ ≤ ρ / h * r + ρ / h * r := (abs_sub _ _).trans (add_le_add g1 g2)
          _ = _ := by ring
      · rw [Fintype.card_coe]
        have f1 : Real.log (2 * Y.card) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        have f2 := hs.small
        have f3 := hs.log_half
        calc 8 * (2 * ρ / h) * Real.log (2 * Y.card) ≤ 8 * (2 * ρ / h) * Real.log (2 * N) := by
              gcongr
          _ = 16 * ρ * Real.log (2 * N) / h := by ring
          _ ≤ t ^ 3 / h := by
              refine div_le_div_of_nonneg_right ?_ hk.le
              have : 0 ≤ ρ * Real.log (2 * N) := by positivity
              linarith
          _ = 1 / t := by rw [← hs.pow]; field_simp
  -- the power of the norm
  have hpow : (1 / t) ^ (n + 1) ≤ η / Y.card := by
    rw [le_div_iff₀ hY0, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), hη, mul_div_assoc',
      le_div_iff₀ ht0]
    calc (Y.card : ℝ) * t ≤ t ^ R * t := by gcongr; exact hYle.trans hs.hi
      _ = t ^ (R + 1) := by rw [pow_succ]
      _ ≤ t ^ (n + 1) := pow_le_pow_right₀ h1t hn
      _ ≤ t ^ (n + 1) * E := le_mul_of_one_le_right (by positivity) hE1
  have hmain : ∀ u v, |W M Q (n + 2) u v -
      h ^ (n + 1) / Y.card * ((∑ z : Y, M u z) * ∑ w : Y, M w v)| ≤
      h ^ (n + 1) * (2 * 4 ^ (n + 1) * η / Y.card) * ((∑ z : Y, M u z) * ∑ w : Y, M w v) := by
    intro u v
    refine (W_long hM0 hσ hk hη1 hB n u v).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg (sum_nonneg fun _ _ => hM0 _ _) (sum_nonneg fun _ _ => hM0 _ _))
    refine (add_le_add le_rfl hpow).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hY0.le
    have : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hapx : ∀ u v, u ≠ x → v ≠ x → |W M Q (n + 2) u v - h ^ (n + 3) / N| ≤
      (16 * 4 ^ (n + 1) + 7) * η * (h ^ (n + 3) / N) := by
    intro u v hu hv
    have h2 := approx_aux (κ := h ^ (n + 1)) (δ := 2 * 4 ^ (n + 1) * η) hk hN hY0 (by positivity)
      hη0 hη1 (by positivity) (hrow u hu) (Rb := ∑ w : Y, M w v)
      (by simp only [hMs _ v]; exact hrow v hv) hqs (hmain u v)
    rw [show h ^ (n + 1) * h ^ 2 = h ^ (n + 3) by rw [← pow_add]] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  refine ⟨hapx, fun u v => ?_⟩
  have hx0 : ∀ z : Y, M x z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := mem_matched.1 z.2
    rw [hM, freeMatrix_eq]
    exact adj_of_not fun h => h.1.2 _ (link_ne_zero.1 hw).1 ⟨by simp, by simp⟩
  have hge : (0 : ℝ) ≤ 2 / N * (4 * h) ^ (n + 3) := by positivity
  by_cases huv : u ≠ x ∧ v ≠ x
  · have h2 := (abs_le.1 (hapx u v huv.1 huv.2)).2
    have h3 : (16 * 4 ^ (n + 1) + 7) * η ≤ 16 * 4 ^ (n + 1) + 7 :=
      mul_le_of_le_one_right (by positivity) hη1
    have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have h5 : 0 ≤ h ^ (n + 3) / N := by positivity
    calc W M Q (n + 2) u v ≤ (1 + (16 * 4 ^ (n + 1) + 7) * η) * (h ^ (n + 3) / N) := by
          linarith
      _ ≤ (2 * 4 ^ (n + 3)) * (h ^ (n + 3) / N) := by
          refine mul_le_mul_of_nonneg_right ?_ h5
          rw [show (4 : ℝ) ^ (n + 3) = 16 * 4 ^ (n + 1) by rw [pow_add 4 n 3, pow_add 4 n 1]; ring]
          linarith
      _ = _ := by rw [mul_pow]; ring
  · have h2 : (∑ z : Y, M u z) * ∑ w : Y, M w v = 0 := by
      by_cases hu : u = x
      · rw [hu, sum_eq_zero fun z _ => hx0 z, zero_mul]
      · have hv : v = x := by tauto
        rw [hv, sum_eq_zero (f := fun w : Y => M w x) fun z _ => by rw [hMs]; exact hx0 z, mul_zero]
    have h3 := hmain u v
    rw [h2, mul_zero, mul_zero, sub_zero, abs_nonpos_iff] at h3
    rw [h3]; exact hge

/-- The number of links from which on the chain counts are proved. -/
def minL (R : ℕ) : ℕ := 3 * (R + 2) + 2

/-- The constant of Lemma 4.4. -/
noncomputable def chainC (B m : ℕ) : ℝ := (16 * 4 ^ m + 7) * rowC B + 4 * m ^ 2 * 4 ^ m

lemma chainC_nonneg (B m : ℕ) : 0 ≤ chainC B m := by unfold chainC rowC; positivity

/-- **Lemma 4.4** in terms of `t = h^{1/4}`: the number of open chains with `m` links and `m + 1` free
steps at a root `x` with given ends is `(1 + O(1/t)) h^{m+1} / N`. -/
theorem chain_count {m : ℕ} (hm : minL R ≤ m) {V : Type} [Fintype V] [DecidableEq V] {h t ρ : ℝ}
    {d : V → ℕ} {P : Finset (Finset V)} {x : V} {X : Finset V} (hs : Sc h t ρ R (Fintype.card V))
    (hTt : 2 * rowC B ≤ t) (hP : Pk h ρ d P) (hx : x ∈ X) (hXB : X.card ≤ B) (u v : V) (hu : u ≠ x)
    (hv : v ≠ x) :
    |sumInj X (fun l : Links V m => ind ⊥ P (chain x u v l ∅)) - h ^ (m + 1) / Fintype.card V| ≤
      chainC B m / t * (h ^ (m + 1) / Fintype.card V) := by
  have hk := hs.h_pos
  have hN := hs.N_pos
  have ht0 := hs.pos
  have h1t := hs.one_le
  have H := walk_count (B := B) hs hTt hP hx hXB
  have hwalk : WalkHyp (freeMatrix ⊥ P) (linkMatrix P x X) (4 * h) :=
    walkHyp_free hP.mem x X fun w => by
      have := (abs_le.1 (hP.win w)).2
      linarith [hs.rho_le_h]
  have hrep := hwalk.rep_bound (L := R + 2) (e := 2 / Fintype.card V) (by positivity)
    (by linarith [hs.one_le_h]) (fun i hi u v => by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      exact (H n (by omega)).2 u v) (n := m) hm u v
  have hrep0 : 0 ≤ rep (freeMatrix ⊥ P) (linkMatrix P x X) m u v := by
    classical
    exact sum_nonneg fun l _ => by split_ifs; exacts [le_rfl, hwalk.ww0 u v l]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by unfold minL at hm; omega⟩
  have hmain := (H n (by unfold minL at hm; omega)).1 u v hu hv
  rw [sumInj_eq_W]
  set Λ := h ^ (n + 2 + 1) / Fintype.card V with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrep' : rep (freeMatrix ⊥ P) (linkMatrix P x X) (n + 2) u v ≤
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t * Λ := by
    refine hrep.trans ?_
    have h2 : 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (2 / Fintype.card V * (4 * h) ^ (n + 2)) =
        (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / h * Λ := by
      rw [hΛ, mul_pow, pow_succ h (n + 2)]; field_simp; ring
    rw [h2]
    gcongr
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ h1t (by norm_num)
  have h4 : (16 * 4 ^ (n + 1) + 7) * (rowC B / t) * Λ ≤ (16 * 4 ^ (n + 2) + 7) * rowC B / t * Λ := by
    have h5 : 0 ≤ rowC B := by unfold rowC; positivity
    have h6 : (16 * (4 : ℝ) ^ (n + 1) + 7) * (rowC B / t) * Λ =
        (16 * 4 ^ (n + 1) + 7) * rowC B / t * Λ := by ring
    have h7 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h6]
    gcongr
  have h6 : chainC B (n + 2) / t * Λ = (16 * 4 ^ (n + 2) + 7) * rowC B / t * Λ +
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t * Λ := by
    rw [chainC]; ring
  rw [h6]
  have h7 := abs_le.1 hmain
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2]

end Count

/-! ### The crude bound -/

section Crude

variable {R B : ℕ}

/-- The counts of toggles hold in all good packings. -/
theorem counts (b₀ : ℕ) {m : ℕ} (hm : minL R ≤ m) {V : Type} [Fintype V] [DecidableEq V] {h t ρ : ℝ}
    {d : V → ℕ} {P : Finset (Finset V)} (hs : Sc h t ρ R (Fintype.card V))
    (g1 : 2 * rowC b₀ ≤ t) (g2 : 2 * chainC b₀ m ≤ t) (g3 : 2 * chainC b₀ (m + 1) ≤ t)
    (hP : Pk h ρ d P) :
    Counts ⊥ P h m b₀ (h ^ (m + 1 + 1) / Fintype.card V) (h ^ (m + 1) / Fintype.card V) := by
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.h_pos
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have hρ := hs.rho_le
  have hρh := hs.rho_le_h
  have h3t : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ h1t
  unfold rowC at g1
  have e1 : chainC b₀ m / t ≤ 1 / 2 := by rw [div_le_iff₀ ht]; linarith
  have e2 : chainC b₀ (m + 1) / t ≤ 1 / 2 := by rw [div_le_iff₀ ht]; linarith
  have L0 : 0 ≤ h ^ (m + 1) / Fintype.card V := by positivity
  have L1 : 0 ≤ h ^ (m + 1 + 1) / Fintype.card V := by positivity
  have c1 := fun x X hx hX u v hu hv => abs_le.1 (chain_count (B := b₀) hm hs
    (by unfold rowC; exact g1) hP (x := x) (X := X) hx hX u v hu hv)
  have c2 := fun x X hx hX u v hu hv => abs_le.1 (chain_count (B := b₀) (m := m + 1)
    (Nat.le_succ_of_le hm) hs
    (by unfold rowC; exact g1) hP (x := x) (X := X) hx hX u v hu hv)
  have f1 := mul_le_mul_of_nonneg_right e1 L0
  have f2 := mul_le_mul_of_nonneg_right e2 L1
  refine ⟨(mem_host.1 hP.mem).1, L1, L0, fun u => ?_, fun x X hx hX u v hu hv => ?_,
    fun x X hx hX u v hu hv => ?_, fun x X hx hX u v hu hv => ?_, fun x X hx hX => ?_,
    fun x X hx hX u hu => ?_⟩
  · rw [sum_adj_univ, card_nbh_free hP.mem]; linarith [(abs_le.1 (hP.win u)).2]
  · have h3 := (c2 x X hx hX u v hu hv).2
    unfold chains
    linarith
  · have h3 := (c2 x X hx hX u v hu hv).1
    unfold chains
    linarith
  · have h3 := (c1 x X hx hX u v hu hv).2
    unfold chains
    linarith
  · have h3 := card_matched hP hx
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : 2 * (2 * b₀ + 2) * h ≤ Fintype.card V := by
      refine le_trans ?_ hs.h_mul_le
      rw [mul_comm h]
      refine mul_le_mul_of_nonneg_right ?_ hk.le
      calc 2 * (2 * (b₀ : ℝ) + 2) ≤ t ^ 1 := by rw [pow_one]; linarith
        _ ≤ t ^ 8 := pow_le_pow_right₀ h1t (by norm_num)
    have h5 : 2 * (X.card : ℝ) + (h + ρ) ≤ (2 * b₀ + 2) * h := by
      have := hs.one_le_h
      nlinarith
    linarith
  · have h3 := (abs_le.1 (row_matched hP hx hu)).1
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : ∑ v : matched P x X, freeMatrix ⊥ P u v =
        ((nbh (freeLeave ⊥ P) u ∩ matched P x X).card : ℝ) := by
      rw [sum_coe_sort (matched P x X) fun v => freeMatrix ⊥ P u v, ← sum_adj]
      exact sum_congr rfl fun v _ => freeMatrix_eq ⊥ P u v
    rw [h4] at h3
    have h5 : 2 * ρ + 2 * X.card ≤ h / 2 := by
      calc 2 * ρ + 2 * (X.card : ℝ) ≤ (2 + 2 * b₀) * t ^ 3 := by nlinarith
        _ ≤ t / 2 * t ^ 3 := by gcongr; linarith
        _ = h / 2 := by rw [← hs.pow]; ring
    linarith

open Classical in
/-- The packings of `Ω(∅, d)` that satisfy the bounds of Lemma 4.3 with the parameter `ρ`. -/
noncomputable def good {V : Type} [Fintype V] [DecidableEq V] (h ρ : ℝ) (d : V → ℕ) :
    Finset (Finset (Finset V)) := (host ⊥ d).filter fun P => Pk h ρ d P

/-- Restricting the uniform law to the good packings changes probabilities by the proportion `ν`. -/
lemma prob_good {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    {ν : ℝ} (hsub : 𝒬 ⊆ host ⊥ d) (hne : (host (⊥ : SimpleGraph V) d).Nonempty) (hν : ν ≤ 1 / 2)
    (hbad : ((host ⊥ d \ 𝒬).card : ℝ) ≤ ν * (host (⊥ : SimpleGraph V) d).card) :
    𝒬.Nonempty ∧ (∀ S, prob ⊥ (host ⊥ d) S ≤ prob ⊥ 𝒬 S + ν) ∧
      ∀ T T', SwapEquiv T T' → |prob ⊥ 𝒬 T - prob ⊥ 𝒬 T'| ≤ 2 * ν := by
  classical
  set Ω := host (⊥ : SimpleGraph V) d with hΩ
  have hΩ0 : (0 : ℝ) < Ω.card := by exact_mod_cast hne.card_pos
  have hcard : (𝒬.card : ℝ) + (Ω \ 𝒬).card = Ω.card := by
    rw [add_comm]; exact_mod_cast card_sdiff_add_card_eq_card hsub
  have h2 : (Ω.card : ℝ) ≤ 2 * 𝒬.card := by nlinarith
  have hQ0 : (0 : ℝ) < 𝒬.card := by linarith
  have hQle : (𝒬.card : ℝ) ≤ Ω.card := by exact_mod_cast card_le_card hsub
  have hsplit : ∀ S, ∑ P ∈ Ω, ind ⊥ P S = ∑ P ∈ Ω \ 𝒬, ind ⊥ P S + ∑ P ∈ 𝒬, ind ⊥ P S :=
    fun S => (sum_sdiff hsub).symm
  have hle1 : ∀ P S, ind (⊥ : SimpleGraph V) P S ≤ 1 := fun P S => by
    by_cases h : Holds ⊥ P S
    · rw [ind_of_holds h]
    · rw [ind_of_not_holds h]; norm_num
  have hb0 : ∀ S, 0 ≤ ∑ P ∈ Ω \ 𝒬, ind ⊥ P S := fun S => sum_nonneg fun _ _ => ind_nonneg _ _ _
  have hb1 : ∀ S, ∑ P ∈ Ω \ 𝒬, ind ⊥ P S ≤ (Ω \ 𝒬).card := fun S => by
    calc _ ≤ ∑ _P ∈ Ω \ 𝒬, (1 : ℝ) := sum_le_sum fun P _ => hle1 P S
      _ = _ := by simp
  refine ⟨card_pos.1 (by exact_mod_cast hQ0), fun S => ?_, fun T T' hT => ?_⟩
  · rw [prob, prob, hsplit, add_div, add_comm]
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => ind_nonneg _ _ _) hQ0 hQle
    · rw [div_le_iff₀ hΩ0]; exact (hb1 S).trans hbad
  · have h3 := hT.prob_eq ⊥ d
    rw [prob, prob, div_left_inj₀ hΩ0.ne', hsplit, hsplit] at h3
    rw [prob, prob, ← sub_div, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
    have h4 : |∑ P ∈ 𝒬, ind ⊥ P T - ∑ P ∈ 𝒬, ind ⊥ P T'| ≤ (Ω \ 𝒬).card := by
      rw [abs_le]; constructor <;> linarith [hb0 T, hb0 T', hb1 T, hb1 T']
    have hν0 : 0 ≤ ν := by
      by_contra h
      push Not at h
      nlinarith [Nat.cast_nonneg (α := ℝ) (Ω \ 𝒬).card]
    nlinarith

/-- **The crude bound** in terms of `t = h^{1/4}`. The number `Q` is the exponent of the exceptional
proportion. -/
theorem crude {m : ℕ} (hm : minL R ≤ m) {V : Type} [Fintype V] [DecidableEq V] {h t ρ ν : ℝ}
    {d : V → ℕ} (hs : Sc h t ρ R (Fintype.card V)) (hh : meanDeg d = h)
    (g1 : 2 * rowC (6 * B + 3 + 2 * m + 8) ≤ t) (g2 : 2 * chainC (6 * B + 3 + 2 * m + 8) m ≤ t)
    (g3 : 2 * chainC (6 * B + 3 + 2 * m + 8) (m + 1) ≤ t)
    (hne : (host (⊥ : SimpleGraph V) d).Nonempty)
    (hν : 2 * ν ≤ ((Fintype.card V : ℝ) ^ (4 * (m + 1) + 4 + 2 * B))⁻¹)
    (hbad : ((host ⊥ d \ good h ρ d).card : ℝ) ≤ ν * (host (⊥ : SimpleGraph V) d).card)
    {S : Prescription V} (hSB : S.size ≤ B) :
    prob ⊥ (host ⊥ d) S ≤ (1025 ^ (6 * B) + 1) * weight (meanDeg d) S := by
  classical
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hN1 := hs.one_le_N
  have hk := hs.h_pos
  have hk1 := hs.one_le_h
  set N := (Fintype.card V : ℝ) with hNd
  have hsub : good h ρ d ⊆ host ⊥ d := filter_subset _ _
  have hinv : (N ^ (4 * (m + 1) + 4 + 2 * B))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
  obtain ⟨q1, q2, q3⟩ := prob_good hsub hne (by linarith) hbad
  have hν0 : 0 ≤ ν := by
    have h1 : (0 : ℝ) < (host (⊥ : SimpleGraph V) d).card := by exact_mod_cast hne.card_pos
    by_contra hlt
    push Not at hlt
    nlinarith [Nat.cast_nonneg (α := ℝ) (host ⊥ d \ good h ρ d).card]
  set b₀ := 6 * B + 3 + 2 * m + 8 with hb₀
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hbig : 8 * (b₀ : ℝ) + 12 ≤ t := by unfold rowC at g1; linarith
  have hbb : 6 * (B : ℝ) + 11 ≤ b₀ := by rw [hb₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hth : t ≤ h := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ h1t (by norm_num)
  have hfam : Family ⊥ (good h ρ d) h (h ^ (m + 1 + 1) / N) (h ^ (m + 1) / N) (2 * ν) m b₀
      (2 * B + 2 * (2 * (m + 1) + 3)) := by
    refine ⟨q1, fun P hP => ?_, fun P hP => ?_, by linarith, fun T T' hE _ => q3 T T' hE⟩
    · obtain ⟨h1, h2, -⟩ := mem_host.1 (hsub hP); exact ⟨h1, h2⟩
    · exact counts b₀ hm hs g1 g2 g3 (mem_filter.1 hP).2
  have hΛ : 1 ≤ h ^ (m + 1 + 1) / N := by
    rw [one_le_div hN, ← hs.pow, ← pow_mul]
    refine hs.hi.trans (pow_le_pow_right₀ h1t ?_)
    unfold minL at hm; omega
  have hw := weight_nonneg (V := V) hk.le
  have h1 := crude_bound (h := h) hfam hN1 hk.le hk hs.h_le_N (by linarith) (by linarith) (B := B)
    (by linarith) (by linarith) hΛ (by rw [pow_succ h (m + 1)]; ring) le_rfl le_rfl (fun S hS' => by
      refine le_trans ?_ (weight_ge hN1 hk1 (2 * B) hS')
      calc N ^ (4 * (m + 1) + 4) * (2 * ν) ≤
            N ^ (4 * (m + 1) + 4) * (N ^ (4 * (m + 1) + 4 + 2 * B))⁻¹ := by gcongr
        _ = (N ^ (2 * B))⁻¹ := by rw [pow_add N (4 * (m + 1) + 4) (2 * B)]; field_simp)
    S.blocks.card S.free.card S rfl rfl (by rw [size] at hSB; omega)
  have h2 : (1025 : ℝ) ^ (3 * S.blocks.card + S.free.card) ≤ 1025 ^ (6 * B) :=
    pow_le_pow_right₀ (by norm_num) (by rw [size] at hSB; omega)
  have h3 : ν ≤ weight h S := by
    refine le_trans ?_ (weight_ge hN1 hk1 B hSB)
    refine (by linarith : ν ≤ 2 * ν).trans (hν.trans ?_)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  rw [hh]
  calc prob ⊥ (host ⊥ d) S ≤ prob ⊥ (good h ρ d) S + ν := q2 S
    _ ≤ 1025 ^ (6 * B) * weight h S + weight h S :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right h2 (hw S))) h3
    _ = _ := by ring

/-- The operator norm in good packings. -/
lemma norm_good {V : Type} [Fintype V] [DecidableEq V] {h t ρ : ℝ} {d : V → ℕ}
    {P : Finset (Finset V)} (hs : Sc h t ρ R (Fintype.card V)) (hP : Pk h ρ d P) :
    ‖centredMatrix h ⊥ P‖ ≤ 1 / t := by
  have hk := hs.h_pos
  have hρ := hs.rho
  have ht := hs.pos
  refine (norm_of_rect _ (by positivity : 0 < ρ / h) fun S T => ?_).trans ?_
  · have e1 : ∑ i ∈ S, ∑ j ∈ T, centredMatrix h ⊥ P i j =
        h⁻¹ * (edgesIn (freeLeave ⊥ P) S T - h / Fintype.card V * (S.card * T.card)) := by
      simp only [centredMatrix, freeMatrix_eq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        edgesIn]
      field_simp
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]
    refine (hP.rect S T).trans (le_of_eq ?_)
    field_simp
  · have f2 := hs.small
    have f3 := hs.log_half
    calc 8 * (ρ / h) * Real.log (2 * Fintype.card V) = 8 * ρ * Real.log (2 * Fintype.card V) / h := by
          ring
      _ ≤ t ^ 3 / h := by
          refine div_le_div_of_nonneg_right ?_ hk.le
          have : 0 ≤ ρ * Real.log (2 * Fintype.card V) := by positivity
          linarith
      _ = 1 / t := by rw [← hs.pow]; field_simp

/-- The exponent of the exceptional proportion that is needed for prescriptions of size `B`. -/
def expQ (R B : ℕ) : ℕ :=
  4 * (4 * R + 9) + 9 + 4 * (B + 2 * R * (4 * (4 * R + 9) + 10))

/-- **Theorem 4.1** in terms of `t = h^{1/4}`. -/
theorem local_law_scale (R B : ℕ) : ∃ T C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] {h t ρ : ℝ}
    {d : V → ℕ}, Sc h t ρ R (Fintype.card V) → T ≤ t → meanDeg d = h →
    (∀ v, |(d v : ℝ) - h| ≤ ρ) → (host (⊥ : SimpleGraph V) d).Nonempty →
    ((host ⊥ d \ good h ρ d).card : ℝ) ≤
      ((Fintype.card V : ℝ) ^ expQ R B)⁻¹ / 2 * (host (⊥ : SimpleGraph V) d).card →
    (∀ S : Prescription V, S.size ≤ B → prob ⊥ (host ⊥ d) S ≤ C * weight (meanDeg d) S) ∧
    ∀ S : Prescription V, S.size ≤ B → |prob ⊥ (host ⊥ d) S - hatMainTerm d S| ≤
      C * (weight (meanDeg d) S * (meanDeg d / Fintype.card V) ^ 2) := by
  classical
  set m := 4 * R + 9 with hm
  set i := 2 * R with hi
  set B₁ := B + i * (4 * m + 10) with hB₁
  set c : ℝ := 1025 ^ (6 * B₁) + 1 with hc
  have hpow1 : (1 : ℝ) ≤ 1025 ^ (6 * B₁) := one_le_pow₀ (by norm_num)
  have hc1 : 1 ≤ c := by linarith
  set b₀ := 6 * B₁ + 3 + 2 * m + 8 with hb₀
  refine ⟨max (2 * rowC b₀) (max (2 * chainC b₀ m) (2 * chainC b₀ (m + 1))),
    max c (pinnedConst m B i c), ?_⟩
  intro V _ _ h t ρ d hs hTt hh hwin hne hbad
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hN1 := hs.one_le_N
  have hk := hs.h_pos
  have hk1 := hs.one_le_h
  set N := (Fintype.card V : ℝ) with hNd
  have hQ : expQ R B = 4 * (m + 1) + 4 + 4 * B₁ + 1 := by rw [expQ, hB₁, hi, hm]; ring
  have hcr : ∀ S : Prescription V, S.size ≤ B₁ → prob ⊥ (host ⊥ d) S ≤ c * weight (meanDeg d) S := by
    intro S hS
    refine crude (B := B₁) (R := R) (m := m) (by unfold minL; omega) hs hh g1 g2 g3 hne ?_ hbad hS
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by rw [hQ]; omega))
  have hw : ∀ S : Prescription V, 0 ≤ weight (meanDeg d) S := fun S => by
    rw [hh]; exact weight_nonneg hk.le S
  refine ⟨fun S hS => (hcr S (hS.trans (Nat.le_add_right _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw S)), fun S hS => ?_⟩
  have ht1 : 1 / t ≤ 1 := by rw [div_le_one ht]; exact h1t
  have ht0 : 0 ≤ 1 / t := by positivity
  have hdens0 : 0 < h / N := by positivity
  have hdensN : 1 / N ≤ h / N := div_le_div_of_nonneg_right hk1 hN.le
  have hdens2 : 1 / N ^ 2 ≤ (h / N) ^ 2 := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hdensN 2
  have hinv : ∀ e, (1 / t) ^ e = (t ^ e)⁻¹ := fun e => by rw [one_div, inv_pow]
  have hpw : ∀ e, 2 * R ≤ e → (1 / t) ^ e ≤ (h / N) ^ 2 := by
    intro e he
    refine le_trans ?_ hdens2
    rw [hinv, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc N ^ 2 ≤ (t ^ R) ^ 2 := by gcongr; exact hs.hi
      _ = t ^ (2 * R) := by rw [← pow_mul, mul_comm]
      _ ≤ t ^ e := pow_le_pow_right₀ h1t he
  have hle : ∀ x : ℝ, 0 ≤ x → x ≤ c * x := fun x hx => le_mul_of_one_le_left hx hc1
  have hmain := pinned_local_law (d := d) (m := m) (B := B) (i := i) (c := c) (θ := 1 / t) (η := 1 / t)
    (τ := 1 / t) (ν := (N ^ expQ R B)⁻¹ / 2) (𝒢 := good h ρ d) (by omega) hc1 (by rw [hh]; exact hk1)
    (by rw [hh]; exact hs.h_le_N) ht0 le_rfl ht1
    (by rw [hh, hinv, hs.pow])
    (by
      rw [hh, div_le_div_iff₀ hN ht, one_mul]
      calc h * t ≤ h * t ^ 8 := by
            gcongr
            calc t = t ^ 1 := (pow_one t).symm
              _ ≤ t ^ 8 := pow_le_pow_right₀ h1t (by norm_num)
        _ ≤ N := hs.h_mul_le)
    (fun v => by
      rw [hh]
      refine (hwin v).trans (hs.rho_le.trans ?_)
      have : t ^ 3 = 1 / t * h := by rw [← hs.pow]; field_simp
      rw [this, mul_assoc]
      exact hle _ (by positivity))
    (by rw [hh]; exact (hpw _ (by omega)).trans (hle _ (by positivity)))
    (by rw [hh]; exact hpw _ le_rfl) hne hcr ht0 ht1
    (fun P _ hP => by rw [hh]; exact norm_good hs (mem_filter.1 hP).2)
    (by
      rw [hh]
      refine le_trans ?_ (hle _ (by positivity))
      refine le_trans ?_ hdens2
      rw [hinv, one_div, mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      calc N * N ^ 2 = N ^ 3 := by ring
        _ ≤ (t ^ R) ^ 3 := by gcongr; exact hs.hi
        _ = t ^ (3 * R) := by rw [← pow_mul, mul_comm]
        _ ≤ t ^ m := pow_le_pow_right₀ h1t (by omega))
    (by positivity) hbad
    (fun S hS' => by
      rw [hh]
      refine le_trans ?_ (hle _ (mul_nonneg (weight_nonneg hk.le S) (by positivity)))
      calc N ^ (2 * m + 1) * ((N ^ expQ R B)⁻¹ / 2) ≤ N ^ (2 * m + 1) * (N ^ (2 * m + 1 + B₁ + 2))⁻¹ := by
            gcongr
            refine (half_le_self (by positivity)).trans (inv_anti₀ (by positivity) ?_)
            exact pow_le_pow_right₀ hN1 (by rw [hQ]; omega)
        _ = (N ^ B₁)⁻¹ * (1 / N ^ 2) := by
            rw [pow_add N (2 * m + 1 + B₁) 2, pow_add N (2 * m + 1) B₁]; field_simp
        _ ≤ _ := mul_le_mul (weight_ge hN1 hk1 B₁ hS') hdens2 (by positivity)
            (weight_nonneg hk.le S)) hS
  exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (hw S) (by positivity)))

end Crude

/-! ### The results for `h ≍ N^κ` -/

section Final

variable {κ A₁ A₂ c : ℝ}

/-- The window (4.1) and the range `h ≍ N^κ`. -/
structure Win (κ A₁ A₂ c : ℝ) {N : ℕ} (d : Fin N → ℕ) : Prop where
  lo : A₁ * (N : ℝ) ^ κ ≤ meanDeg d
  hi : meanDeg d ≤ A₂ * (N : ℝ) ^ κ
  win : ∀ i, |(d i : ℝ) - meanDeg d| ≤ c * √(meanDeg d * Real.log N)

/-- The exponent `R` with `N ≤ t^R`. -/
noncomputable def expR (κ : ℝ) : ℕ := 4 * ⌈2 / κ⌉₊

/-- In the window the scale is as large as we like, and the exceptional proportion of Lemma 4.3 is
smaller than any power of `1 / N`. -/
theorem scale_of_win (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (T : ℝ)
    (Q : ℕ) : ∃ (C : ℝ) (N₀ : ℕ), 1 ≤ C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Win κ A₁ A₂ c d →
      Sc (meanDeg d) (meanDeg d ^ (1 / 4 : ℝ)) (C * √(meanDeg d * Real.log N)) (expR κ) N ∧
      T ≤ meanDeg d ^ (1 / 4 : ℝ) ∧
      (∀ i, |(d i : ℝ) - meanDeg d| ≤ C * √(meanDeg d * Real.log N)) ∧
      ((host ⊥ d \ good (meanDeg d) (C * √(meanDeg d * Real.log N)) d).card : ℝ) ≤
        ((N : ℝ) ^ Q)⁻¹ / 2 * (host (⊥ : SimpleGraph (Fin N)) d).card := by
  classical
  set C := L₁ * (4 * ((Q : ℝ) + 3) + 2 * c) with hC
  have hL1 := L₁_ge
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hC1 : 1 ≤ C := by nlinarith
  have hcC : c ≤ C := by nlinarith
  obtain ⟨N₁, hN₁⟩ := hyp_of_window h0 h1 hA₁ hA₂ hc
  set M := (64 * C) ^ 4 + |T| ^ 4 + 1 / A₁ + 1 with hM
  obtain ⟨N₂, hN₂⟩ := large h0 h1 hA₁ hA₂ M 8
  refine ⟨C, max N₁ (max N₂ 32), hC1, fun N hN d hW => ?_⟩
  have H := hN₁ N ((le_max_left _ _).trans hN) d _ hW.lo hW.hi hW.win
  obtain ⟨k1, k2, k3⟩ := hN₂ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) _ hW.lo hW.hi
  set h := meanDeg d with hh
  set L := Real.log N with hL
  have hN32 : (32 : ℝ) ≤ N := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1' := H.log1
  have hh1 := H.h1
  have hh0 : 0 < h := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; have : 0 < 1 / A₁ := by positivity
                         have : 0 ≤ (64 * C) ^ 4 := by positivity
                         have : 0 ≤ |T| ^ 4 := by positivity
                         linarith
  have hL6 : 1 ≤ L ^ 8 := one_le_pow₀ hL1'
  have hMh : M ≤ h := (le_mul_of_one_le_right (by linarith) hL6).trans k2
  set t := h ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hh0 _
  have ht4 : t ^ 4 = h := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
  have ht1 : 1 ≤ t := Real.one_le_rpow hh1 (by norm_num)
  have hrt : √h = t ^ 2 := by
    rw [Real.sqrt_eq_iff_eq_sq hh0.le (by positivity), ← ht4]; ring
  have hsL : √L ≤ L := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith
  have hs : Sc h t (C * √(h * L)) (expR κ) N := by
    refine ⟨ht1, ht4, ?_, ?_, ?_, ?_⟩
    · calc t ^ 12 = 1 * h ^ 3 * 1 := by rw [← ht4]; ring
        _ ≤ M * h ^ 3 * L ^ 8 := by gcongr
        _ ≤ N := k3
    · have e1 : (N : ℝ) ^ κ ≤ h ^ (2 : ℝ) := by
        have e2 : (N : ℝ) ^ κ ≤ 1 / A₁ * h := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hA₁]; linarith [hW.lo]
        have e3 : 1 / A₁ ≤ h := by
          refine le_trans ?_ hMh
          have : 0 ≤ (64 * C) ^ 4 := by positivity
          have : 0 ≤ |T| ^ 4 := by positivity
          rw [hM]; linarith
        rw [Real.rpow_two, sq]
        exact e2.trans (mul_le_mul_of_nonneg_right e3 hh0.le)
      calc (N : ℝ) = ((N : ℝ) ^ κ) ^ (1 / κ) := by
            rw [← Real.rpow_mul hN0.le, mul_one_div_cancel h0.ne', Real.rpow_one]
        _ ≤ (h ^ (2 : ℝ)) ^ (1 / κ) := Real.rpow_le_rpow (by positivity) e1 (by positivity)
        _ = h ^ (2 / κ) := by rw [← Real.rpow_mul hh0.le]; congr 1; ring
        _ ≤ h ^ ((⌈2 / κ⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 (Nat.le_ceil _)
        _ = t ^ expR κ := by rw [Real.rpow_natCast, expR, pow_mul, ht4]
    · have := H.log_le_sqrt
      nlinarith
    · have e1 : Real.log (2 * N) ≤ 2 * L := by
        rw [Real.log_mul (by norm_num) hN0.ne']; linarith [Real.log_two_lt_d9]
      have e2 : 64 * C * (L * L) ≤ t := by
        refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) ht0.le ?_
        rw [ht4]
        calc (64 * C * (L * L)) ^ 4 = (64 * C) ^ 4 * L ^ 8 := by ring
          _ ≤ M * L ^ 8 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : 0 < 1 / A₁ := by positivity
              have : 0 ≤ |T| ^ 4 := by positivity
              rw [hM]; linarith
          _ ≤ h := k2
      have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
      rw [Real.sqrt_mul hh0.le, hrt]
      calc 32 * (C * (t ^ 2 * √L)) * Real.log (2 * N) ≤ 32 * (C * (t ^ 2 * L)) * (2 * L) := by gcongr
        _ = 64 * C * (L * L) * t ^ 2 := by ring
        _ ≤ t * t ^ 2 := by gcongr
        _ = t ^ 3 := by ring
  refine ⟨hs, ?_, fun i => (hW.win i).trans (mul_le_mul_of_nonneg_right hcC (Real.sqrt_nonneg _)), ?_⟩
  · refine (le_abs_self T).trans (le_of_pow_le_pow_left₀ (n := 4) (by norm_num) ht0.le ?_)
    rw [ht4]
    refine le_trans ?_ hMh
    have : 0 < 1 / A₁ := by positivity
    have : 0 ≤ (64 * C) ^ 4 := by positivity
    rw [hM]; linarith
  · have hbad := host_bad (B := (Q : ℝ) + 3) (C := C) H (by linarith) le_rfl
    have hsub : host ⊥ d \ good h (C * √(h * L)) d ⊆
        (host ⊥ d).filter fun P => ¬PTests C h (freeLeave ⊥ P) := by
      intro P hP
      obtain ⟨p1, p2⟩ := mem_sdiff.1 hP
      refine mem_filter.2 ⟨p1, fun hT => p2 (mem_filter.2 ⟨p1, p1, fun i => (hW.win i).trans
        (mul_le_mul_of_nonneg_right hcC (Real.sqrt_nonneg _)), fun S T => ?_, fun u v huv => ?_⟩)⟩
      · refine (hT.rect S T).trans (le_of_eq ?_)
        rw [Fintype.card_fin, mul_assoc C, ← Real.sqrt_mul (by positivity)]
        congr 2; ring
      · have := hT.rows u v huv
        rwa [Fintype.card_fin] at this
    have hc0 : (0 : ℝ) ≤ (host (⊥ : SimpleGraph (Fin N)) d).card := Nat.cast_nonneg _
    calc _ ≤ (((host ⊥ d).filter fun P => ¬PTests C h (freeLeave ⊥ P)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ 16 * (host ⊥ d).card * Real.exp (-(((Q : ℝ) + 3 - 2) * L)) := by convert hbad
      _ = 16 * (N : ℝ)⁻¹ * ((N : ℝ) ^ Q)⁻¹ * (host ⊥ d).card := by
          rw [show -(((Q : ℝ) + 3 - 2) * L) = -(Q * L) + -L by ring, Real.exp_add, Real.exp_neg,
            Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN0]
          ring
      _ ≤ 1 / 2 * ((N : ℝ) ^ Q)⁻¹ * (host ⊥ d).card := by
          have : 16 * (N : ℝ)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hN0]; linarith
          gcongr
      _ = _ := by ring

/-- **Lemma 4.4.** Let `0 < κ < 1/3` and `h ≍ N^κ`, and let `d` be in the window (4.1). In a packing of
`Ω(∅, d)` that satisfies the bounds of Lemma 4.3, the number of open chains with `m` links and `m + 1`
free steps, at a root `x` with given ends and with a given forbidden set of at most `B` points, is
`(1 + O(h^{-1/4})) h^{m+1} / N`, for every fixed `m ≥ minL (expR κ)`. -/
theorem lemma_4_4 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (B : ℕ) {m : ℕ}
    (hm : minL (expR κ) ≤ m) (K : ℕ) : ∃ (C' C : ℝ) (N₀ : ℕ), 1 ≤ C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ,
      Win κ A₁ A₂ c d →
      ((host ⊥ d \ good (meanDeg d) (C * √(meanDeg d * Real.log N)) d).card : ℝ) ≤
        ((N : ℝ) ^ K)⁻¹ * (host (⊥ : SimpleGraph (Fin N)) d).card ∧
      ∀ P ∈ good (meanDeg d) (C * √(meanDeg d * Real.log N)) d, ∀ (x : Fin N) (X : Finset (Fin N)),
        x ∈ X → X.card ≤ B → ∀ u v, u ≠ x → v ≠ x →
          |((openChains ⊥ P m X x u v).card : ℝ) - meanDeg d ^ (m + 1) / N| ≤
            C' * (meanDeg d) ^ (-(1 / 4) : ℝ) * (meanDeg d ^ (m + 1) / N) := by
  classical
  obtain ⟨C, N₀, hC, H⟩ := scale_of_win h0 h1 hA₁ hA₂ hc (2 * rowC B) K
  refine ⟨chainC B m, C, N₀, hC, fun N hN d hW => ?_⟩
  obtain ⟨hs, hT, -, hbad⟩ := H N hN d hW
  refine ⟨hbad.trans (mul_le_mul_of_nonneg_right (half_le_self (by positivity)) (Nat.cast_nonneg _)),
    fun P hP x X hx hX u v hu hv => ?_⟩
  have hs' : Sc (meanDeg d) (meanDeg d ^ (1 / 4 : ℝ)) (C * √(meanDeg d * Real.log N)) (expR κ)
      (Fintype.card (Fin N)) := by rwa [Fintype.card_fin]
  have h2 := chain_count hm hs' hT (mem_filter.1 hP).2 hx hX u v hu hv
  rw [Fintype.card_fin] at h2
  rw [card_openChains, Real.rpow_neg hs.h_pos.le, ← div_eq_mul_inv]
  exact h2

/-- The crude bound and the local law, with one constant. -/
theorem law (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 1 ≤ C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Win κ A₁ A₂ c d →
      (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (∀ S : Prescription (Fin N), S.size ≤ B →
        prob ⊥ (host ⊥ d) S ≤ C * weight (meanDeg d) S) ∧
      ∀ S : Prescription (Fin N), S.size ≤ B → |prob ⊥ (host ⊥ d) S - hatMainTerm d S| ≤
        C * (weight (meanDeg d) S * (meanDeg d / N) ^ 2) := by
  obtain ⟨T, C, hTC⟩ := local_law_scale (expR κ) B
  obtain ⟨C', N₀, -, H⟩ := scale_of_win h0 h1 hA₁ hA₂ hc T (expQ (expR κ) B)
  refine ⟨max C 1, N₀, le_max_right _ _, fun N hN d hW hne => ?_⟩
  obtain ⟨hs, hT, hwin, hbad⟩ := H N hN d hW
  have h2 := hTC (V := Fin N) (d := d) (by rw [Fintype.card_fin]; exact hs) hT rfl hwin hne
    (by rw [Fintype.card_fin]; exact hbad)
  rw [Fintype.card_fin] at h2
  have hw : ∀ S : Prescription (Fin N), 0 ≤ weight (meanDeg d) S :=
    fun S => weight_nonneg hs.h_pos.le S
  exact ⟨fun S hS => (h2.1 S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw S)),
    fun S hS => (h2.2 S hS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (hw S) (sq_nonneg _)))⟩

/-- **Lemma 4.6 (the crude bound).** `ℙ_d(𝒮) = O(w(𝒮))` for all prescriptions of bounded size, uniformly
over all nonempty classes in the window (4.1). -/
theorem lemma_4_6 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Win κ A₁ A₂ c d →
      (host (⊥ : SimpleGraph (Fin N)) d).Nonempty → ∀ S : Prescription (Fin N), S.size ≤ B →
        prob ⊥ (host ⊥ d) S ≤ C * weight (meanDeg d) S := by
  obtain ⟨C, N₀, -, H⟩ := law h0 h1 hA₁ hA₂ hc B
  exact ⟨C, N₀, fun N hN d hW hne => (H N hN d hW hne).1⟩

/-- **Theorem 4.1 (local law with prescribed degrees).** Fix `0 < κ < 1/3`, the constants in `h ≍ N^κ`
and in the window (4.1), and a bound `B` for the size of the prescriptions. Uniformly over all nonempty
classes `Ω(d)` in the window and all prescriptions `𝒮` of size at most `B`,
`ℙ_d(𝒮) = M̂(𝒮) + O(w(𝒮) h² / N²)`. No hypothesis on the classes is left open. -/
theorem theorem_4_1 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hc : 1 ≤ c) (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Win κ A₁ A₂ c d →
      (host (⊥ : SimpleGraph (Fin N)) d).Nonempty → ∀ S : Prescription (Fin N), S.size ≤ B →
        |prob ⊥ (host ⊥ d) S - hatMainTerm d S| ≤
          C * (weight (meanDeg d) S * (meanDeg d / N) ^ 2) := by
  obtain ⟨C, N₀, -, H⟩ := law h0 h1 hA₁ hA₂ hc B
  exact ⟨C, N₀, fun N hN d hW hne => (H N hN d hW hne).2⟩

end Final

end StsV4.Pinning.LocalLaw

end
