module

public import StsV4.Kernel.Words
public import StsV4.PathFlips
public import StsV4.Local.Iterate

/-!
# The tests of Section 7 and the number of open chains

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 7.2 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

* `Tests`, `GoodGraph`, `goodHost`, `Z`: the tests (7.4), the class `𝒢_a(F)`, the packings in `Ω(F, d)`
  whose free leave is in `𝒢_a(F)`, and their number `Z_a(F, d)`.
* `norm_of_rect`, `norm_of_tests`: the operator norm on the tests, from `PathFlips.rectangles_to_norm`.
* `Good2.entry`: powers of a nearly uniform matrix, with separate errors for the row sums and for the
  operator norm. `Kernel/Words` has one parameter for both, which would lose the factor `k^{-3/10}`.
* `WalkHyp.rep_bound`: walks with a repeated point are fewer by a factor `O(1/k)`.
* `Scale`, `Range`, `Setting`: the range `k ≍ N^κ` and the assumptions (7.1).
* `chain_count_scale`, `lemma_7_2`: **Lemma 7.2**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

/-! ### The tests -/

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The neighbours of `u`. -/
noncomputable def nbh (A : SimpleGraph V) (u : V) : Finset V := univ.filter fun v => A.Adj u v

@[simp] lemma mem_nbh {A : SimpleGraph V} {u v : V} : v ∈ nbh A u ↔ A.Adj u v := by simp [nbh]

open Classical in
/-- The adjacency matrix. -/
noncomputable def adj (A : SimpleGraph V) (u v : V) : ℝ := if A.Adj u v then 1 else 0

lemma adj_of {A : SimpleGraph V} {u v : V} (h : A.Adj u v) : adj A u v = 1 := by simp [adj, h]

lemma adj_of_not {A : SimpleGraph V} {u v : V} (h : ¬A.Adj u v) : adj A u v = 0 := by simp [adj, h]

lemma adj_nonneg (A : SimpleGraph V) (u v : V) : 0 ≤ adj A u v := by
  unfold adj; split_ifs <;> norm_num

lemma adj_le_one (A : SimpleGraph V) (u v : V) : adj A u v ≤ 1 := by
  unfold adj; split_ifs <;> norm_num

lemma adj_symm (A : SimpleGraph V) (u v : V) : adj A u v = adj A v u := by
  by_cases h : A.Adj u v
  · rw [adj_of h, adj_of h.symm]
  · rw [adj_of_not h, adj_of_not fun h' => h h'.symm]

lemma sum_adj (A : SimpleGraph V) (u : V) (T : Finset V) :
    ∑ v ∈ T, adj A u v = ((nbh A u ∩ T).card : ℝ) := by
  classical
  simp only [adj]
  rw [sum_boole]
  congr 2
  ext v
  simp [and_comm]

/-- The number `A(S, T)` of pairs `(u, v) ∈ S × T` with `uv ∈ A`. -/
noncomputable def edgesIn (A : SimpleGraph V) (S T : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ T, adj A u v

/-- **The tests (7.4)** with the multiplier `a`, for a family `W` of fixed sets in place of the
neighbourhoods `F_j`. -/
structure Tests {ι : Type} (k : ℕ) (a : ℝ) (W : ι → Finset V) (A : SimpleGraph V) : Prop where
  /-- the rectangle test -/
  rect : ∀ S T : Finset V, |edgesIn A S T - k / Fintype.card V * (S.card * T.card)| ≤
    a * (k : ℝ) ^ (9 / 10 : ℝ) * √(S.card * T.card)
  /-- the intersections of two rows of `A` -/
  rows : ∀ u v, u ≠ v → ((nbh A u ∩ nbh A v).card : ℝ) ≤ a * (k : ℝ) ^ (7 / 10 : ℝ)
  /-- the intersections with the fixed sets -/
  fixed : ∀ u i, ((nbh A u ∩ W i).card : ℝ) ≤ a * (k : ℝ) ^ (7 / 10 : ℝ)

/-- **The class `𝒢_a(F)`** of (7.4). -/
structure GoodGraph (k : ℕ) (a : ℝ) (F A : SimpleGraph V) : Prop where
  disjoint : ∀ u v, A.Adj u v → ¬F.Adj u v
  tests : Tests k a (nbh F) A

lemma Tests.mono {ι : Type} {k : ℕ} {a b : ℝ} {W : ι → Finset V} {A : SimpleGraph V}
    (h : Tests k a W A) (hab : a ≤ b) : Tests k b W A where
  rect S T := (h.rect S T).trans (by gcongr)
  rows u v huv := (h.rows u v huv).trans (by gcongr)
  fixed u i := (h.fixed u i).trans (by gcongr)

lemma GoodGraph.mono {k : ℕ} {a b : ℝ} {F A : SimpleGraph V} (h : GoodGraph k a F A) (hab : a ≤ b) :
    GoodGraph k b F A := ⟨h.disjoint, h.tests.mono hab⟩

open Classical in
/-- The packings in `Ω(F, d)` whose free leave is in `𝒢_a(F)`. -/
noncomputable def goodHost (k : ℕ) (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) :
    Finset (Finset (Finset V)) :=
  (host F d).filter fun P => GoodGraph k a F (freeLeave F P)

lemma mem_goodHost {k : ℕ} {a : ℝ} {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} :
    P ∈ goodHost k a F d ↔ P ∈ host F d ∧ Tests k a (nbh F) (freeLeave F P) := by
  classical
  simp only [goodHost, mem_filter]
  exact and_congr_right fun _ => ⟨fun h => h.tests, fun h => ⟨fun _ _ h' => h'.2, h⟩⟩

lemma goodHost_subset {k : ℕ} {a : ℝ} {F : SimpleGraph V} {d : V → ℕ} :
    goodHost k a F d ⊆ host F d := fun _ hP => (mem_goodHost.1 hP).1

lemma goodHost_mono {k : ℕ} {a b : ℝ} (hab : a ≤ b) (F : SimpleGraph V) (d : V → ℕ) :
    goodHost k a F d ⊆ goodHost k b F d := fun P hP => by
  rw [mem_goodHost] at hP ⊢
  exact ⟨hP.1, hP.2.mono hab⟩

/-- **The number `Z_a(F, d)`** of packings in `Ω(F, d)` whose free leave passes the tests. -/
noncomputable def Z (k : ℕ) (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : ℕ := (goodHost k a F d).card

lemma freeMatrix_eq (F : SimpleGraph V) (P : Finset (Finset V)) (u v : V) :
    freeMatrix F P u v = adj (freeLeave F P) u v := by
  by_cases h : (freeLeave F P).Adj u v
  · rw [adj_of h, freeMatrix, ind_of_holds (holds_pair.2 h)]
  · rw [adj_of_not h, freeMatrix, ind_of_not_holds fun h' => h (holds_pair.1 h')]

lemma card_nbh_free {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} (hP : P ∈ host F d)
    (v : V) : (nbh (freeLeave F P) v).card = d v := by
  rw [← (mem_host.1 hP).2.2 v, nbh, freeDeg]

lemma card_nbh_forb (F : SimpleGraph V) (v : V) : (nbh F v).card = forbDeg F v := by
  rw [nbh, forbDeg]

end Defs

/-! ### The operator norm -/

section Norm

/-- **From rectangles to the operator norm** on an arbitrary finite index set (Lemma 3.2). -/
theorem norm_of_rect {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) {K : ℝ} (hK : 0 < K)
    (h : ∀ S T : Finset ι, |∑ i ∈ S, ∑ j ∈ T, M i j| ≤ K * √((S.card : ℝ) * T.card)) :
    ‖M‖ ≤ 8 * K * Real.log (2 * Fintype.card ι) := by
  have hl : 0 ≤ Real.log (2 * Fintype.card ι) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · simp [h0]
    · refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h0
      linarith
  refine Kernel.Words.op_of_unit (by positivity) fun a b ha hb => ?_
  let e := Fintype.equivFin ι
  have h1 := PathFlips.rectangles_to_norm (fun i j => M (e.symm i) (e.symm j)) hK (fun S T => by
    have h2 := h (S.map e.symm.toEmbedding) (T.map e.symm.toEmbedding)
    simpa only [sum_map, card_map, Equiv.coe_toEmbedding] using h2)
    (fun i => a (e.symm i)) (fun i => b (e.symm i))
    (by rw [← ha]; exact Equiv.sum_comp e.symm fun i => a i ^ 2)
    (by rw [← hb]; exact Equiv.sum_comp e.symm fun i => b i ^ 2)
  refine le_trans (le_of_eq ?_) h1
  rw [← Equiv.sum_comp e.symm fun i => ∑ j, a i * M i j * b j]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp e.symm fun j => a (e.symm i) * M (e.symm i) j * b j).symm

end Norm

/-! ### Powers of a nearly uniform matrix

The words of `Kernel/Words` use one parameter for the row sums and for the operator norm. Here the row
sums are more precise than the norm: the rows have the error `η = O(k^{-3/10})`, but the norm only
`θ = O(k^{-1/10} log N)`. -/

section Powers

open Kernel.Words

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {η θ : ℝ} {B : Matrix ι ι ℝ}

/-- Row and column errors `η` and operator error `θ`. -/
structure Good2 (η θ : ℝ) (B : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ B i j
  row : ∀ i, |(∑ j, B i j) - 1| ≤ η
  col : ∀ j, |(∑ i, B i j) - 1| ≤ η
  op : ‖B - U‖ ≤ θ

omit [Nonempty ι] in
lemma Good2.permute (h : Good2 η θ B) (σ : Equiv.Perm ι) : Good2 η θ (P σ * B) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · rw [perm_apply]; exact h.nonneg _ _
  · simp_rw [perm_apply]; exact h.row _
  · simp_rw [perm_apply]
    rw [Equiv.sum_comp σ fun i => B i j]
    exact h.col _
  · have e : P σ * (U : Matrix ι ι ℝ) = U := by ext; rw [perm_apply]; rfl
    rw [← show P σ * (B - U) = P σ * B - U by rw [Matrix.mul_sub, e]]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (perm_norm σ)).trans h.op)

lemma sum_U_col (j : ι) : ∑ i, (U : Matrix ι ι ℝ) i j = 1 := by simp [U, Fintype.card_ne_zero]

lemma Good2.eta_nonneg (h : Good2 η θ B) : 0 ≤ η :=
  (abs_nonneg _).trans (h.row (Classical.arbitrary ι))

lemma Good2.col_abs (h : Good2 η θ B) (hη : η ≤ 1) (j : ι) : ∑ i, |(B - U : Matrix ι ι ℝ) i j| ≤ 3 := by
  calc _ ≤ ∑ i, (B i j + (U : Matrix ι ι ℝ) i j) := by
        refine sum_le_sum fun i _ => ?_
        have h1 : 0 ≤ (U : Matrix ι ι ℝ) i j := by unfold U; simp
        rw [Matrix.sub_apply, abs_le]
        constructor <;> linarith [h.nonneg i j]
    _ ≤ 3 := by rw [sum_add_distrib, sum_U_col]; linarith [(abs_le.1 (h.col j)).2]

lemma Good2.res_col (h : Good2 η θ B) (hη : η ≤ 1) (n : ℕ) (j : ι) :
    |∑ i, ((B - U : Matrix ι ι ℝ) ^ (n + 1)) i j| ≤ 3 ^ (n + 1) * η := by
  have h0 := h.eta_nonneg
  induction n generalizing j with
  | zero =>
    simp only [zero_add, pow_one, Matrix.sub_apply, sum_sub_distrib, sum_U_col]
    linarith [h.col j]
  | succ n ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← sum_mul]
    calc _ ≤ ∑ k, (3 ^ (n + 1) * η) * |(B - U : Matrix ι ι ℝ) k j| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (ih k) (abs_nonneg _)
      _ ≤ (3 ^ (n + 1) * η) * 3 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (h.col_abs hη j) (by positivity)
      _ = _ := by ring

/-- The part of the power that contains at least one averaging step. -/
lemma Good2.correction (h : Good2 η θ B) (hη : η ≤ 1) (n : ℕ) (i j : ι) :
    |(B ^ (n + 1) - (B - U) ^ (n + 1) - U : Matrix ι ι ℝ) i j| ≤
      4 ^ (n + 1) * η / Fintype.card ι := by
  have h0 := h.eta_nonneg
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction n generalizing i j with
  | zero =>
    have : (B ^ (0 + 1) - (B - U) ^ (0 + 1) - U : Matrix ι ι ℝ) = 0 := by simp
    rw [this, Matrix.zero_apply, abs_zero]; positivity
  | succ n ih =>
    have d : (B ^ (n + 1 + 1) - (B - U) ^ (n + 1 + 1) - U : Matrix ι ι ℝ) =
        B * (B ^ (n + 1) - (B - U) ^ (n + 1) - U) + (B * U - U) + U * (B - U) ^ (n + 1) := by
      rw [pow_succ' B (n + 1), pow_succ' (B - U) (n + 1), Matrix.sub_mul B U, Matrix.mul_sub,
        Matrix.mul_sub]
      abel
    have h1 : |(B * (B ^ (n + 1) - (B - U) ^ (n + 1) - U) : Matrix ι ι ℝ) i j| ≤
        2 * (4 ^ (n + 1) * η / Fintype.card ι) := by
      rw [Matrix.mul_apply]
      calc _ ≤ ∑ k, B i k * (4 ^ (n + 1) * η / Fintype.card ι) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg (h.nonneg i k)]
            exact mul_le_mul_of_nonneg_left (ih k j) (h.nonneg i k)
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h.row i)).2]) (by positivity)
    have h2 : |(B * U - U : Matrix ι ι ℝ) i j| ≤ η / Fintype.card ι := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, U, Matrix.of_apply, ← sum_mul]
      rw [← sub_one_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹),
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (h.row i) (by positivity)
    have h3 : |(U * (B - U) ^ (n + 1) : Matrix ι ι ℝ) i j| ≤ 3 ^ (n + 1) * η / Fintype.card ι := by
      simp only [Matrix.mul_apply, U, Matrix.of_apply, ← mul_sum]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (h.res_col hη n j) (by positivity)
    rw [d, Matrix.add_apply, Matrix.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
    have a1 : (3 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := by gcongr; norm_num
    have a2 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    rw [← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    rw [pow_succ (4 : ℝ) (n + 1)]
    nlinarith [mul_le_mul_of_nonneg_right a1 h0, mul_le_mul_of_nonneg_right a2 h0]

/-- **The entries of a long power** are `(1 + O(η)) / s`. -/
theorem Good2.entry (h : Good2 η θ B) (hη : η ≤ 1) (n : ℕ) (i j : ι) :
    |(B ^ (n + 1)) i j - (Fintype.card ι : ℝ)⁻¹| ≤
      4 ^ (n + 1) * η / Fintype.card ι + θ ^ (n + 1) := by
  have h1 := h.correction hη n i j
  have h2 : |((B - U : Matrix ι ι ℝ) ^ (n + 1)) i j| ≤ θ ^ (n + 1) := by
    have h3 := Matrix.norm_apply_le_l2_opNorm ((B - U : Matrix ι ι ℝ) ^ (n + 1)) i j
    rw [Real.norm_eq_abs] at h3
    refine h3.trans ((norm_pow_le' _ (Nat.succ_pos n)).trans ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) h.op _
  simp only [Matrix.sub_apply, U, Matrix.of_apply] at h1 h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Powers

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

/-! ### Alternating walks -/

section Walks

variable {V : Type} [Fintype V] [DecidableEq V] {M Q : Matrix V V ℝ}

/-- The weight of a chain: the product over its free steps and its links. -/
noncomputable def ww (M Q : Matrix V V ℝ) {n : ℕ} (u b : V) (c : Links V n) : ℝ :=
  (∏ i, M (stepL u c i) (stepR b c i)) * ∏ i, Q (c i).1 (c i).2

/-- The matrix `M (Q M)^n` that counts the walks with `n` links. -/
noncomputable def W (M Q : Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ := M * (Q * M) ^ n

lemma sum_ww (n : ℕ) (u b : V) : ∑ c : Links V n, ww M Q u b c = W M Q n u b := by
  have h := chainSum_eq_matrix (m := n) Q (fun _ => M) u b
  rw [chainMatrix_const] at h
  exact h

lemma W_zero : W M Q 0 = M := by simp [W]

lemma W_succ (n : ℕ) : W M Q (n + 1) = (M * Q) * W M Q n := by
  simp only [W, pow_succ', Matrix.mul_assoc]

lemma ww_cons {n : ℕ} (u b p q : V) (c : Links V n) :
    ww M Q u b (Fin.cons (p, q) c : Links V (n + 1)) = M u p * Q p q * ww M Q q b c := by
  have h2 : ∏ i, Q ((Fin.cons (p, q) c : Links V (n + 1)) i).1
      ((Fin.cons (p, q) c : Links V (n + 1)) i).2 = Q p q * ∏ i, Q (c i).1 (c i).2 := by
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  rw [ww, h2, Fin.prod_univ_succ, ww]
  simp only [stepL_zero, stepR_cons_zero, stepL_cons_succ, stepR_cons_succ]
  ring

lemma sum_links_cons {n : ℕ} (f : Links V (n + 1) → ℝ) :
    ∑ c, f c = ∑ p, ∑ q, ∑ c : Links V n, f (Fin.cons (p, q) c) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => V × V).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rfl

/-- The properties of the two matrices that are used in the count of repeated points. -/
structure WalkHyp (M Q : Matrix V V ℝ) (D : ℝ) : Prop where
  M0 : ∀ u v, 0 ≤ M u v
  M1 : ∀ u v, M u v ≤ 1
  row : ∀ u, ∑ v, M u v ≤ D
  col : ∀ v, ∑ u, M u v ≤ D
  Q0 : ∀ u v, 0 ≤ Q u v
  Qrow : ∀ u, ∑ v, Q u v ≤ 1
  Qcol : ∀ v, ∑ u, Q u v ≤ 1
  Qsymm : ∀ u v, Q u v = Q v u
  Quniq : ∀ u v v', Q u v ≠ 0 → Q u v' ≠ 0 → v = v'
  Qirr : ∀ u, Q u u = 0

namespace WalkHyp

variable {D : ℝ} (H : WalkHyp M Q D)
include H

lemma D0 (u : V) : 0 ≤ D := (sum_nonneg fun v _ => H.M0 u v).trans (H.row u)

lemma ww0 {n : ℕ} (u b : V) (c : Links V n) : 0 ≤ ww M Q u b c :=
  mul_nonneg (prod_nonneg fun _ _ => H.M0 _ _) (prod_nonneg fun _ _ => H.Q0 _ _)

lemma MQ0 (u v : V) : 0 ≤ (M * Q) u v := by
  rw [Matrix.mul_apply]; exact sum_nonneg fun _ _ => mul_nonneg (H.M0 _ _) (H.Q0 _ _)

lemma MQrow (u : V) : ∑ v, (M * Q) u v ≤ D := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum]
  exact (sum_le_sum fun w _ => mul_le_of_le_one_right (H.M0 u w) (H.Qrow w)).trans (H.row u)

lemma MQcol (v : V) : ∑ u, (M * Q) u v ≤ D := by
  have hD := H.D0 v
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← sum_mul]
  calc _ ≤ ∑ w, D * Q w v := sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (H.col w) (H.Q0 _ _)
    _ ≤ D := by rw [← mul_sum]; exact mul_le_of_le_one_right hD (H.Qcol v)

lemma W0 (n : ℕ) (u v : V) : 0 ≤ W M Q n u v := by
  rw [← sum_ww]; exact sum_nonneg fun c _ => H.ww0 u v c

lemma W_le (n : ℕ) (u v : V) : W M Q n u v ≤ D ^ n := by
  have hD := H.D0 v
  induction n generalizing u with
  | zero => rw [W_zero, pow_zero]; exact H.M1 u v
  | succ n ih =>
    rw [W_succ, Matrix.mul_apply]
    calc _ ≤ ∑ w, (M * Q) u w * D ^ n :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (H.MQ0 u w)
      _ ≤ _ := by
          rw [← sum_mul, pow_succ']
          exact mul_le_mul_of_nonneg_right (H.MQrow u) (by positivity)

lemma W_row (n : ℕ) (u : V) : ∑ v, W M Q n u v ≤ D ^ (n + 1) := by
  have hD := H.D0 u
  induction n generalizing u with
  | zero => rw [W_zero, zero_add, pow_one]; exact H.row u
  | succ n ih =>
    simp only [W_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    calc _ ≤ ∑ w, (M * Q) u w * D ^ (n + 1) :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (H.MQ0 u w)
      _ ≤ _ := by
          rw [← sum_mul, pow_succ' D (n + 1)]
          exact mul_le_mul_of_nonneg_right (H.MQrow u) (by positivity)

lemma W_col (n : ℕ) (v : V) : ∑ u, W M Q n u v ≤ D ^ (n + 1) := by
  have hD := H.D0 v
  induction n with
  | zero => rw [W_zero, zero_add, pow_one]; exact H.col v
  | succ n ih =>
    simp only [W_succ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul]
    calc _ ≤ ∑ w, D * W M Q n w v :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (H.MQcol w) (H.W0 n w v)
      _ ≤ _ := by
          rw [← mul_sum, pow_succ' D (n + 1)]
          exact mul_le_mul_of_nonneg_left ih hD

lemma QW0 (n : ℕ) (u v : V) : 0 ≤ (Q * W M Q n) u v := by
  rw [Matrix.mul_apply]; exact sum_nonneg fun _ _ => mul_nonneg (H.Q0 _ _) (H.W0 _ _ _)

lemma QW_le {e : ℝ} (he : 0 ≤ e) (n : ℕ) (v : V) (h : ∀ u, W M Q n u v ≤ e) (u : V) :
    (Q * W M Q n) u v ≤ e := by
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ w, Q u w * e := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (H.Q0 u w)
    _ ≤ e := by rw [← sum_mul]; exact mul_le_of_le_one_left he (H.Qrow u)

lemma QW_col (n : ℕ) (v : V) : ∑ u, (Q * W M Q n) u v ≤ D ^ (n + 1) := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← sum_mul]
  exact (sum_le_sum fun w _ => mul_le_of_le_one_left (H.W0 n w v) (H.Qcol w)).trans (H.W_col n v)

end WalkHyp

open Classical in
/-- The weight of the walks whose `i`-th link starts at `z` for some `i`. -/
noncomputable def hit (M Q : Matrix V V ℝ) (z : V) (n : ℕ) (u b : V) : ℝ :=
  ∑ c : Links V n, if ∃ i, (c i).1 = z then ww M Q u b c else 0

open Classical in
/-- The weight of the walks with a repeated point. -/
noncomputable def rep (M Q : Matrix V V ℝ) (n : ℕ) (u b : V) : ℝ :=
  ∑ c : Links V n, if IsInj c then 0 else ww M Q u b c

namespace WalkHyp

variable {D : ℝ} (H : WalkHyp M Q D)
include H

lemma hit0 (z : V) (n : ℕ) (u b : V) : 0 ≤ hit M Q z n u b :=
  sum_nonneg fun c _ => by split_ifs; exacts [H.ww0 u b c, le_rfl]

lemma hit_le (z : V) (n : ℕ) (u b : V) :
    hit M Q z n u b ≤ ∑ i ∈ range n, W M Q i u z * (Q * W M Q (n - 1 - i)) z b := by
  classical
  induction n generalizing u with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit, sum_links_cons]
    have h1 : ∀ p q (c : Links V n), (if ∃ i, ((Fin.cons (p, q) c : Links V (n + 1)) i).1 = z then
        ww M Q u b (Fin.cons (p, q) c : Links V (n + 1)) else 0) ≤
        (if p = z then M u p * Q p q * ww M Q q b c else 0) +
          M u p * Q p q * (if ∃ i, (c i).1 = z then ww M Q q b c else 0) := by
      intro p q c
      have h0 : 0 ≤ M u p * Q p q := mul_nonneg (H.M0 _ _) (H.Q0 _ _)
      have h00 := H.ww0 q b c
      have h01 : 0 ≤ M u p * Q p q * ww M Q q b c := mul_nonneg h0 h00
      simp only [Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, ww_cons]
      by_cases hp : p = z <;> by_cases hc : ∃ i, (c i).1 = z <;> simp [hp, hc]
      rw [hp] at h01; exact h01
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun c _ => h1 p q c).trans ?_
    simp only [sum_add_distrib]
    have e1 : ∑ p, ∑ q, ∑ c : Links V n, (if p = z then M u p * Q p q * ww M Q q b c else 0) =
        W M Q 0 u z * (Q * W M Q n) z b := by
      rw [sum_eq_single z]
      · simp only [ite_true, ← mul_sum, sum_ww, W_zero, Matrix.mul_apply]
        rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (mem_univ z) h
    have e2 : ∑ p, ∑ q, ∑ c : Links V n,
        M u p * Q p q * (if ∃ i, (c i).1 = z then ww M Q q b c else 0) =
        ∑ q, (M * Q) u q * hit M Q z n q b := by
      simp only [← mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_apply, sum_mul]; rfl
    rw [e1, e2, sum_range_succ', add_comm]
    refine add_le_add ?_ (le_of_eq (by simp))
    calc _ ≤ ∑ q, (M * Q) u q * ∑ i ∈ range n, W M Q i q z * (Q * W M Q (n - 1 - i)) z b :=
          sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih q) (H.MQ0 u q)
      _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [W_succ, Matrix.mul_apply (M := M * Q) (N := W M Q i), sum_mul,
            show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
          exact sum_congr rfl fun q _ => by ring

lemma rep_le (n : ℕ) (u b : V) : rep M Q n u b ≤ ∑ i ∈ range n, ∑ p, ∑ q,
    W M Q i u p * Q p q * (hit M Q p (n - 1 - i) q b + hit M Q q (n - 1 - i) q b) := by
  classical
  induction n generalizing u with
  | zero =>
    have h : ∀ c : Links V 0, IsInj c := fun c p => p.1.elim0
    simp [rep, h]
  | succ n ih =>
    rw [rep, sum_links_cons]
    have h1 : ∀ p q (c : Links V n), (if IsInj (Fin.cons (p, q) c : Links V (n + 1)) then 0 else
        ww M Q u b (Fin.cons (p, q) c : Links V (n + 1))) ≤
        M u p * Q p q * (((if ∃ i, (c i).1 = p then ww M Q q b c else 0) +
          (if ∃ i, (c i).1 = q then ww M Q q b c else 0)) + if IsInj c then 0 else ww M Q q b c) := by
      intro p q c
      have h0 : 0 ≤ M u p * Q p q := mul_nonneg (H.M0 _ _) (H.Q0 _ _)
      have h00 := H.ww0 q b c
      have hs : ∀ P : Prop, [Decidable P] → 0 ≤ (if P then ww M Q q b c else 0) := fun P _ => by
        split_ifs; exacts [h00, le_rfl]
      have hs' : 0 ≤ (if IsInj c then 0 else ww M Q q b c) := by split_ifs; exacts [le_rfl, h00]
      rw [ww_cons]
      by_cases hi : IsInj (Fin.cons (p, q) c : Links V (n + 1))
      · rw [ite_eq_left hi]
        exact mul_nonneg h0 (add_nonneg (add_nonneg (hs _) (hs _)) hs')
      rw [ite_eq_right hi]
      by_cases hQ : Q p q = 0
      · rw [hQ, mul_zero, zero_mul, zero_mul]
      by_cases hw : ww M Q q b c = 0
      · rw [hw, mul_zero]
        simp
      refine mul_le_mul_of_nonneg_left ?_ h0
      have hQc : ∀ i, Q (c i).1 (c i).2 ≠ 0 := fun i h => hw (by
        rw [ww, prod_eq_zero (f := fun i => Q (c i).1 (c i).2) (mem_univ i) h, mul_zero])
      have key : (∃ i, (c i).1 = p) ∨ (∃ i, (c i).1 = q) ∨ ¬IsInj c := by
        by_contra hn
        push Not at hn
        obtain ⟨h2, h3, h4⟩ := hn
        refine hi (isInj_cons.2 ⟨fun e => hQ (by rw [e]; exact H.Qirr q), fun i => ⟨h2 i, fun e => ?_,
          h3 i, fun e => ?_⟩, h4⟩)
        · have h5 := hQc i
          rw [e, H.Qsymm] at h5
          exact h3 i (H.Quniq p _ _ h5 hQ)
        · have h5 := hQc i
          rw [e, H.Qsymm] at h5
          rw [H.Qsymm] at hQ
          exact h2 i (H.Quniq q _ _ h5 hQ)
      rcases key with h | h | h
      · have := hs (∃ i, (c i).1 = q)
        rw [ite_eq_left h]; linarith
      · have := hs (∃ i, (c i).1 = p)
        rw [ite_eq_left (c := ∃ i, (c i).1 = q) h]; linarith
      · have h5 := hs (∃ i, (c i).1 = p)
        have h6 := hs (∃ i, (c i).1 = q)
        rw [ite_eq_right h]; linarith
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun c _ => h1 p q c).trans ?_
    have e1 : ∀ p q, ∑ c : Links V n, M u p * Q p q *
        (((if ∃ i, (c i).1 = p then ww M Q q b c else 0) +
          (if ∃ i, (c i).1 = q then ww M Q q b c else 0)) + if IsInj c then 0 else ww M Q q b c) =
        M u p * Q p q * (hit M Q p n q b + hit M Q q n q b) + M u p * Q p q * rep M Q n q b := by
      intro p q
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, mul_add]; rfl
    simp only [e1, sum_add_distrib]
    have e2 : ∑ p, ∑ q, M u p * Q p q * rep M Q n q b = ∑ q, (M * Q) u q * rep M Q n q b := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [Matrix.mul_apply, sum_mul]
    rw [e2, sum_range_succ', add_comm]
    refine add_le_add ?_ (le_of_eq (by simp [W_zero]))
    calc _ ≤ ∑ q, (M * Q) u q * ∑ i ∈ range n, ∑ p, ∑ r,
          W M Q i q p * Q p r * (hit M Q p (n - 1 - i) r b + hit M Q r (n - 1 - i) r b) :=
          sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih q) (H.MQ0 u q)
      _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [W_succ, Matrix.mul_apply (M := M * Q) (N := W M Q i), sum_mul, sum_mul,
            show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
          exact sum_congr rfl fun q _ => by ring

/-- **Walks with a repeated point.** If all long walks have entries at most `E_i`, then the walks
with a repeated point are fewer by a factor `D`. -/
lemma rep_bound {L : ℕ} {e : ℝ} (he : 0 ≤ e) (hD1 : 1 ≤ D)
    (hE : ∀ i, L ≤ i → ∀ u v, W M Q i u v ≤ e * D ^ (i + 1)) {n : ℕ} (hn : 3 * L + 2 ≤ n) (u b : V) :
    rep M Q n u b ≤ 2 * n ^ 2 * (e * D ^ n) := by
  have hD : 0 ≤ D := H.D0 u
  have hG : ∀ l p, (Q * W M Q l) p b ≤ D ^ l := fun l p =>
    H.QW_le (by positivity) l b (fun u => H.W_le l u b) p
  have hGE : ∀ l, L ≤ l → ∀ p, (Q * W M Q l) p b ≤ e * D ^ (l + 1) := fun l hl p =>
    H.QW_le (by positivity) l b (fun u => hE l hl u b) p
  -- a triple sum with a weight `f p q` for the closed walk
  have tri : ∀ i i' l, i + i' + l + 2 = n → ∀ s : V → V → V,
      (∀ p q, s p q = p) ∨ (∀ p q, s p q = q) →
      ∑ p, ∑ q, W M Q i u p * Q p q * (W M Q i' q (s p q) * (Q * W M Q l) (s p q) b) ≤
        e * D ^ n := by
    intro i i' l hil s hs
    have hq : ∀ (f : ℝ), 0 ≤ f → ∑ p, ∑ q, W M Q i u p * Q p q * f ≤ D ^ (i + 1) * f := by
      intro f hf
      simp only [← sum_mul, ← mul_sum]
      refine mul_le_mul_of_nonneg_right ?_ hf
      exact (sum_le_sum fun p _ => mul_le_of_le_one_right (H.W0 i u p) (H.Qrow p)).trans (H.W_row i u)
    have hWQ : ∀ p q, 0 ≤ W M Q i u p * Q p q := fun p q => mul_nonneg (H.W0 _ _ _) (H.Q0 _ _)
    by_cases h1 : L ≤ i'
    · calc _ ≤ ∑ p, ∑ q, W M Q i u p * Q p q * (e * D ^ (i' + 1) * D ^ l) :=
            sum_le_sum fun p _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
              (mul_le_mul (hE i' h1 _ _) (hG l _) (H.QW0 _ _ _) (by positivity)) (hWQ p q)
        _ ≤ _ := hq _ (by positivity)
        _ = _ := by rw [← hil]; ring
    by_cases h2 : L ≤ l
    · calc _ ≤ ∑ p, ∑ q, W M Q i u p * Q p q * (D ^ i' * (e * D ^ (l + 1))) :=
            sum_le_sum fun p _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
              (mul_le_mul (H.W_le i' _ _) (hGE l h2 _) (H.QW0 _ _ _) (by positivity)) (hWQ p q)
        _ ≤ _ := hq _ (by positivity)
        _ = _ := by rw [← hil]; ring
    have h3 : L ≤ i := by omega
    have h4 : ∑ p, ∑ q, Q p q * (Q * W M Q l) (s p q) b ≤ D ^ (l + 1) := by
      rcases hs with hs | hs
      · simp only [hs, ← sum_mul]
        exact (sum_le_sum fun p _ => mul_le_of_le_one_left (H.QW0 l p b) (H.Qrow p)).trans
          (H.QW_col l b)
      · simp only [hs]
        rw [sum_comm]
        simp only [← sum_mul]
        exact (sum_le_sum fun p _ => mul_le_of_le_one_left (H.QW0 l p b) (H.Qcol p)).trans
          (H.QW_col l b)
    calc _ ≤ ∑ p, ∑ q, e * D ^ (i + 1) * D ^ i' * (Q p q * (Q * W M Q l) (s p q) b) := by
          refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
          have a1 := hE i h3 u p
          have a2 := H.W_le i' q (s p q)
          have a3 := H.QW0 l (s p q) b
          have a4 := H.Q0 p q
          have a5 := H.W0 i u p
          have a6 := H.W0 i' q (s p q)
          calc _ = (W M Q i u p * W M Q i' q (s p q)) * (Q p q * (Q * W M Q l) (s p q) b) := by ring
            _ ≤ _ := by gcongr
      _ = e * D ^ (i + 1) * D ^ i' * ∑ p, ∑ q, Q p q * (Q * W M Q l) (s p q) b := by
          simp only [mul_sum]
      _ ≤ e * D ^ (i + 1) * D ^ i' * D ^ (l + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [← hil]; ring
  have hW : ∀ i ∈ range n, ∀ s : V → V → V, ((∀ p q, s p q = p) ∨ (∀ p q, s p q = q)) →
      ∑ p, ∑ q, W M Q i u p * Q p q * hit M Q (s p q) (n - 1 - i) q b ≤ n * (e * D ^ n) := by
    intro i hi s hs
    calc _ ≤ ∑ p, ∑ q, W M Q i u p * Q p q * ∑ i' ∈ range (n - 1 - i),
          W M Q i' q (s p q) * (Q * W M Q (n - 1 - i - 1 - i')) (s p q) b :=
          sum_le_sum fun p _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (H.hit_le _ _ _ _)
            (mul_nonneg (H.W0 _ _ _) (H.Q0 _ _))
      _ = ∑ i' ∈ range (n - 1 - i), ∑ p, ∑ q, W M Q i u p * Q p q *
          (W M Q i' q (s p q) * (Q * W M Q (n - 1 - i - 1 - i')) (s p q) b) := by
          simp only [mul_sum]
          rw [sum_comm]
          simp only [sum_comm (s := range (n - 1 - i))]
          rw [sum_comm]
      _ ≤ ∑ _i' ∈ range (n - 1 - i), e * D ^ n :=
          sum_le_sum fun i' hi' => tri i i' _ (by
            have := mem_range.1 hi'; have := mem_range.1 hi; omega) s hs
      _ ≤ _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          gcongr
          omega
  calc _ ≤ _ := H.rep_le n u b
    _ ≤ ∑ _i ∈ range n, (n * (e * D ^ n) + n * (e * D ^ n)) := by
        refine sum_le_sum fun i hi => ?_
        simp only [mul_add, sum_add_distrib]
        exact add_le_add (hW i hi (fun p _ => p) (Or.inl fun _ _ => rfl))
          (hW i hi (fun _ q => q) (Or.inr fun _ _ => rfl))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end WalkHyp

/-! ### Long walks -/

section Long

open Kernel.Words

variable {Y : Finset V} {σ : Equiv.Perm Y}

/-- `Q` is the matrix of the permutation `σ` of `Y`. -/
def IsMatch (Q : Matrix V V ℝ) (Y : Finset V) (σ : Equiv.Perm Y) : Prop :=
  (∀ (u : Y) v, Q u v = if (σ u : V) = v then 1 else 0) ∧ ∀ u ∉ Y, ∀ v, Q u v = 0

lemma sum_match (hQ : IsMatch Q Y σ) (u : Y) (f : V → ℝ) : ∑ v, Q u v * f v = f (σ u) := by
  simp [hQ.1]

lemma sum_eq_sum_coe {f : V → ℝ} (h : ∀ u ∉ Y, f u = 0) : ∑ u, f u = ∑ u : Y, f u := by
  rw [← sum_subset (subset_univ Y) fun u _ hu => h u hu, sum_coe_sort]

lemma QW_eq (hQ : IsMatch Q Y σ) (n : ℕ) (u : Y) (b : V) : (Q * W M Q n) u b =
    ∑ w : Y, ((Kernel.Words.P σ * M.submatrix (↑) (↑) : Matrix Y Y ℝ) ^ n) u w * M (σ w) b := by
  induction n generalizing u with
  | zero =>
    rw [W_zero, Matrix.mul_apply, sum_match hQ]
    simp [Matrix.one_apply]
  | succ n ih =>
    have h1 : Q * W M Q (n + 1) = (Q * M) * (Q * W M Q n) := by
      rw [W_succ]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, sum_eq_sum_coe (Y := Y)]
    · simp only [ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [pow_succ', Matrix.mul_apply, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply, sum_match hQ, perm_apply, Matrix.submatrix_apply]
      ring
    · intro z hz
      rw [Matrix.mul_apply (M := Q) (N := W M Q n), sum_eq_zero fun v _ => by rw [hQ.2 z hz, zero_mul],
        mul_zero]

lemma W_eq (hQ : IsMatch Q Y σ) (n : ℕ) (a b : V) : W M Q (n + 1) a b =
    ∑ z : Y, ∑ w : Y, M a z *
      (((Kernel.Words.P σ * M.submatrix (↑) (↑) : Matrix Y Y ℝ) ^ n) z w * M (σ w) b) := by
  have h1 : W M Q (n + 1) = M * (Q * W M Q n) := by rw [W_succ, Matrix.mul_assoc]
  rw [h1, Matrix.mul_apply, sum_eq_sum_coe (Y := Y)]
  · simp only [QW_eq hQ, mul_sum]
  · intro z hz
    rw [Matrix.mul_apply (M := Q) (N := W M Q n), sum_eq_zero fun v _ => by rw [hQ.2 z hz, zero_mul],
      mul_zero]

/-- **The number of long walks**, in terms of the row sums at the two ends. -/
theorem W_long [Nonempty Y] (hM : ∀ u v, 0 ≤ M u v) (hQ : IsMatch Q Y σ) {κ η θ : ℝ} (hκ : 0 < κ)
    (hη : η ≤ 1) (hB : Good2 η θ (κ⁻¹ • M.submatrix (↑) (↑) : Matrix Y Y ℝ)) (n : ℕ) (a b : V) :
    |W M Q (n + 2) a b - κ ^ (n + 1) / Y.card * ((∑ z : Y, M a z) * ∑ w : Y, M w b)| ≤
      κ ^ (n + 1) * (4 ^ (n + 1) * η / Y.card + θ ^ (n + 1)) *
        ((∑ z : Y, M a z) * ∑ w : Y, M w b) := by
  set B : Matrix Y Y ℝ := κ⁻¹ • M.submatrix (↑) (↑) with hBdef
  have hMB : (Kernel.Words.P σ * M.submatrix (↑) (↑) : Matrix Y Y ℝ) =
      κ • (Kernel.Words.P σ * B) := by
    rw [hBdef, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have h1 := (hB.permute σ).entry hη n
  rw [Fintype.card_coe] at h1
  have h2 : ∑ w : Y, M w b = ∑ w : Y, M (σ w) b := (Equiv.sum_comp σ fun w => M w b).symm
  rw [W_eq hQ, h2, sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [hMB, smul_pow, Matrix.smul_apply, smul_eq_mul]
  have h3 : M a z * (κ ^ (n + 1) * ((Kernel.Words.P σ * B) ^ (n + 1)) z w * M (σ w) b) -
      κ ^ (n + 1) / Y.card * (M a z * M (σ w) b) =
      κ ^ (n + 1) * (((Kernel.Words.P σ * B) ^ (n + 1)) z w - (Y.card : ℝ)⁻¹) *
        (M a z * M (σ w) b) := by ring
  rw [h3, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ ^ (n + 1)),
    abs_of_nonneg (mul_nonneg (hM _ _) (hM _ _))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 z w) (by positivity))
    (mul_nonneg (hM _ _) (hM _ _))

end Long

end Walks

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

/-! ### The scale

All powers of `k` in Section 7 are integral powers of `t = k^{1/20}`. -/

/-- The scale: `k = t^{20}` and `t^{100} ≤ N ≤ t^{20 R}`. -/
structure Scale (R : ℕ) (t : ℝ) (k N : ℕ) : Prop where
  one_le : 1 ≤ t
  pow : t ^ 20 = (k : ℝ)
  lo : t ^ 100 ≤ (N : ℝ)
  hi : (N : ℝ) ≤ t ^ (20 * R)

namespace Scale

variable {R k N : ℕ} {t : ℝ} (h : Scale R t k N)
include h

lemma pos : 0 < t := lt_of_lt_of_le one_pos h.one_le

lemma rpow (p : ℕ) : (k : ℝ) ^ ((p : ℝ) / 20) = t ^ p := by
  have h0 := h.pos.le
  rw [← h.pow, ← Real.rpow_natCast t 20, ← Real.rpow_mul h0, ← Real.rpow_natCast t p]
  congr 1
  push_cast
  ring

lemma rpow_rect : (k : ℝ) ^ (9 / 10 : ℝ) = t ^ 18 := by
  rw [← h.rpow 18]; norm_num

lemma rpow_row : (k : ℝ) ^ (7 / 10 : ℝ) = t ^ 14 := by
  rw [← h.rpow 14]; norm_num

lemma N_pos : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos h.pos _) h.lo

lemma k_pos : (0 : ℝ) < k := by rw [← h.pow]; exact pow_pos h.pos _

lemma one_le_k : (1 : ℝ) ≤ k := by rw [← h.pow]; exact one_le_pow₀ h.one_le

/-- `k ≤ N / t^{80}`. -/
lemma k_mul_le : (k : ℝ) * t ^ 80 ≤ N := by
  rw [← h.pow, ← pow_add]; exact h.lo

lemma k_le_N : (k : ℝ) ≤ N :=
  (le_mul_of_one_le_right h.k_pos.le (one_le_pow₀ h.one_le)).trans h.k_mul_le

end Scale

/-- Logarithms of `N` are smaller than `t`. -/
lemma log_le_scale (Λ : ℝ) (R : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ (t : ℝ) (k N : ℕ), Scale R t k N → T ≤ t →
    Λ * Real.log (2 * N) ≤ t := by
  refine ⟨max 1 ((|Λ| * (1 + 40 * R)) ^ 2), le_max_left _ _, fun t k N h hT => ?_⟩
  have ht := h.pos
  have h1 : Real.log (2 * N) ≤ 1 + 20 * R * Real.log t := by
    rw [Real.log_mul (by norm_num) h.N_pos.ne']
    have h2 := Real.log_le_log h.N_pos h.hi
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_two_lt_d9]
  have h3 : Real.log t ≤ 2 * √t := by
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
    rw [Real.log_sqrt ht.le] at h4
    linarith
  have h5 : 1 ≤ √t := Real.one_le_sqrt.2 h.one_le
  have h6 : |Λ| * (1 + 40 * R) ≤ √t := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hT)
  have h7 : 0 ≤ Real.log (2 * N) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ N := h.one_le_k.trans h.k_le_N
    linarith
  calc Λ * Real.log (2 * N) ≤ |Λ| * Real.log (2 * N) := by
        gcongr; exact le_abs_self _
    _ ≤ |Λ| * ((1 + 40 * R) * √t) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 this]
    _ = (|Λ| * (1 + 40 * R)) * √t := by ring
    _ ≤ √t * √t := by gcongr
    _ = t := Real.mul_self_sqrt ht.le

/-- The assumptions (7.1): `F` has maximum degree `O(k)` and `d_i = k + O(1)`. -/
structure Setting {V : Type} [Fintype V] (c : ℝ) (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) : Prop where
  forb : ∀ v, (forbDeg F v : ℝ) ≤ c * k
  deg : ∀ v, |(d v : ℝ) - k| ≤ c

/-! ### The matching at a root -/

section Root

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {P : Finset (Finset V)} {x : V} {X : Finset V}

lemma link_ne_zero {u v : V} : linkMatrix P x X u v ≠ 0 ↔ {x, u, v} ∈ P ∧ u ∉ X ∧ v ∉ X := by
  unfold linkMatrix; split_ifs with h <;> simp [h]

lemma link_eq_one {u v : V} (h : linkMatrix P x X u v ≠ 0) : linkMatrix P x X u v = 1 := by
  rw [link_ne_zero] at h; simp [linkMatrix, h]

open Classical in
/-- The points outside `X` that are matched at the root `x` to points outside `X`. -/
noncomputable def matched (P : Finset (Finset V)) (x : V) (X : Finset V) : Finset V :=
  univ.filter fun u => ∃ v, linkMatrix P x X u v ≠ 0

lemma mem_matched {u : V} : u ∈ matched P x X ↔ ∃ v, linkMatrix P x X u v ≠ 0 := by simp [matched]

lemma exists_match (hP : IsPacking P) : ∃ σ : Equiv.Perm (matched P x X),
    IsMatch (linkMatrix P x X) (matched P x X) σ := by
  classical
  have h1 : ∀ u : matched P x X, ∃ v, linkMatrix P x X u v ≠ 0 := fun u => mem_matched.1 u.2
  choose f hf using h1
  have h2 : ∀ u, f u ∈ matched P x X := fun u =>
    mem_matched.2 ⟨u, by rw [linkMatrix_symm]; exact hf u⟩
  let g : matched P x X → matched P x X := fun u => ⟨f u, h2 u⟩
  have hg : Function.Involutive g := by
    intro u
    refine Subtype.ext (linkMatrix_unique hP (hf (g u)) ?_)
    rw [linkMatrix_symm]; exact hf u
  refine ⟨hg.toPerm, fun u v => ?_, fun u hu v => ?_⟩
  · change _ = if f u = v then 1 else 0
    split_ifs with h
    · rw [← h]; exact link_eq_one (hf u)
    · by_contra h3
      exact h (linkMatrix_unique hP (hf u) h3)
  · by_contra h3
    exact hu (mem_matched.2 ⟨v, h3⟩)

lemma sum_link_le_one (hP : IsPacking P) (u : V) : ∑ v, linkMatrix P x X u v ≤ 1 := by
  by_cases h : ∃ v, linkMatrix P x X u v ≠ 0
  · obtain ⟨v, hv⟩ := h
    rw [sum_eq_single v, link_eq_one hv]
    · intro w _ hw
      by_contra h2
      exact hw (linkMatrix_unique hP h2 hv)
    · exact fun h => absurd (mem_univ v) h
  · push Not at h
    simp [h]

lemma link_nonneg (u v : V) : 0 ≤ linkMatrix P x X u v := by
  unfold linkMatrix; split_ifs <;> norm_num

open Classical in
/-- The points that form a block with `x` and a point of `X`. -/
noncomputable def mates (P : Finset (Finset V)) (x : V) (X : Finset V) : Finset V :=
  X.biUnion fun v => univ.filter fun u => ({x, v, u} : Finset V) ∈ P

lemma mem_mates {u : V} : u ∈ mates P x X ↔ ∃ v ∈ X, ({x, v, u} : Finset V) ∈ P := by simp [mates]

lemma card_mates_le (hP : IsPacking P) : (mates P x X).card ≤ X.card := by
  classical
  refine (card_biUnion_le_card_mul _ _ 1 fun v _ => card_le_one.2 fun u hu w hw => ?_).trans
    (by rw [mul_one])
  have h1 := (mem_filter.1 hu).2
  have h2 := (mem_filter.1 hw).2
  exact linkMatrix_unique hP (x := x) (X := ∅) (u := v) (link_ne_zero.2 ⟨h1, by simp, by simp⟩)
    (link_ne_zero.2 ⟨h2, by simp, by simp⟩)

/-- Every pair `xu` is free, forbidden, or covered by a block. -/
lemma cases_pair (hP : IsPacking P) {x u : V} (hxu : x ≠ u) :
    (freeLeave F P).Adj x u ∨ F.Adj x u ∨ ∃ w, ({x, u, w} : Finset V) ∈ P := by
  by_cases h : (leaveGraph P).Adj x u
  · by_cases hF : F.Adj x u
    · exact Or.inr (Or.inl hF)
    · exact Or.inl ⟨h, hF⟩
  · rw [leaveGraph_adj] at h
    push Not at h
    obtain ⟨b, hb, h1, h2⟩ := h hxu
    obtain ⟨w, -, -, hw⟩ := exists_third (hP.1 b hb) hxu h1 h2
    exact Or.inr (Or.inr ⟨w, hw ▸ hb⟩)

lemma compl_matched (hP : IsPacking P) (hx : x ∈ X) : (matched P x X)ᶜ ⊆
    X ∪ mates P x X ∪ nbh (freeLeave F P) x ∪ nbh F x := by
  intro u hu
  rw [mem_compl, mem_matched] at hu
  simp only [mem_union, mem_nbh]
  by_cases huX : u ∈ X
  · exact Or.inl (Or.inl (Or.inl huX))
  rcases cases_pair (F := F) hP (x := x) (u := u) (fun h => huX (h ▸ hx)) with h | h | ⟨w, hw⟩
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · refine Or.inl (Or.inl (Or.inr (mem_mates.2 ⟨w, ?_, by rwa [pair_comm w u]⟩)))
    by_contra hwX
    exact hu ⟨w, link_ne_zero.2 ⟨hw, huX, hwX⟩⟩

variable {k : ℕ} {a t c : ℝ} {R : ℕ}

/-- The rows of the free leave have `k + O(k^{7/10})` points in the matched set. -/
lemma row_matched (hs : Scale R t k (Fintype.card V)) (hS : Setting c k F d) (hP : P ∈ host F d)
    (hT : Tests k a (nbh F) (freeLeave F P)) (hx : x ∈ X) {u : V} (hu : u ≠ x) :
    |∑ v : matched P x X, freeMatrix F P u v - k| ≤ c + 2 * X.card + 2 * a * t ^ 14 := by
  set A := freeLeave F P with hA
  have h1 : ∑ v : matched P x X, freeMatrix F P u v = ((nbh A u ∩ matched P x X).card : ℝ) := by
    rw [sum_coe_sort (matched P x X) fun v => freeMatrix F P u v, ← sum_adj]
    exact sum_congr rfl fun v _ => freeMatrix_eq F P u v
  have h2 : (nbh A u).card = (nbh A u ∩ matched P x X).card + (nbh A u \ matched P x X).card :=
    (card_inter_add_card_sdiff _ _).symm
  have h3 : nbh A u \ matched P x X ⊆
      X ∪ mates P x X ∪ (nbh A u ∩ nbh A x) ∪ (nbh A u ∩ nbh F x) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have h4 := compl_matched (F := F) (mem_host.1 hP).1 hx (mem_compl.2 hv2)
    simp only [mem_union, mem_inter] at h4 ⊢
    tauto
  have h4 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + X.card + a * t ^ 14 + a * t ^ 14 := by
    have h5 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have h6 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP).1
    have h7 := hT.rows u x hu
    have h8 := hT.fixed u x
    rw [hs.rpow_row] at h7 h8
    have h9 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + (mates P x X).card +
      (nbh A u ∩ nbh A x).card + (nbh A u ∩ nbh F x).card := by exact_mod_cast h5
    have h10 : ((mates P x X).card : ℝ) ≤ X.card := by exact_mod_cast h6
    linarith
  have h5 := hS.deg u
  rw [← card_nbh_free hP u, ← hA, h2] at h5
  push_cast at h5
  have h6 : (0 : ℝ) ≤ (nbh A u \ matched P x X).card := Nat.cast_nonneg _
  rw [h1, abs_le] at *
  constructor <;> linarith [h5.1, h5.2]

/-- All but `O(k)` points are matched. -/
lemma card_matched (hS : Setting c k F d) (hP : P ∈ host F d) (hx : x ∈ X) :
    (Fintype.card V : ℝ) - (matched P x X).card ≤ 2 * X.card + (k + c) + c * k := by
  have h1 := card_le_card (compl_matched (F := F) (mem_host.1 hP).1 hx)
  have h2 := h1.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [card_nbh_free hP, card_nbh_forb] at h2
  have h3 := card_add_card_compl (matched P x X)
  have h4 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP).1
  have h5 := hS.forb x
  have h6 := (abs_le.1 (hS.deg x)).2
  have h7 : (Fintype.card V : ℝ) ≤ (matched P x X).card + (X.card + X.card + d x + forbDeg F x) := by
    exact_mod_cast (by omega :
      Fintype.card V ≤ (matched P x X).card + (X.card + X.card + d x + forbDeg F x))
  linarith

lemma walkHyp_free (hP : P ∈ host F d) (x : V) (X : Finset V) {D : ℝ} (hD : ∀ v, (d v : ℝ) ≤ D) :
    WalkHyp (freeMatrix F P) (linkMatrix P x X) D := by
  have hp := (mem_host.1 hP).1
  have hr : ∀ u, ∑ v, freeMatrix F P u v ≤ D := fun u => by
    refine le_trans (le_of_eq ?_) (hD u)
    rw [← card_nbh_free hP u, ← inter_univ (nbh (freeLeave F P) u), ← sum_adj]
    exact sum_congr rfl fun v _ => freeMatrix_eq F P u v
  have hs : ∀ u v, freeMatrix F P u v = freeMatrix F P v u := fun u v => by
    rw [freeMatrix_eq, freeMatrix_eq, adj_symm]
  refine ⟨fun u v => ?_, fun u v => ?_, hr, fun v => ?_, link_nonneg, sum_link_le_one hp, fun v => ?_,
    linkMatrix_symm P x X, fun u v v' h h' => linkMatrix_unique hp h h', fun u => ?_⟩
  · rw [freeMatrix_eq]; exact adj_nonneg _ _ _
  · rw [freeMatrix_eq]; exact adj_le_one _ _ _
  · simp only [hs _ v]; exact hr v
  · simp only [linkMatrix_symm P x X _ v]; exact sum_link_le_one hp v
  · by_contra h
    exact (ne_of_card_triple (hp.1 _ (link_ne_zero.1 h).1)).2.2 rfl

lemma ww_eq (F : SimpleGraph V) (P : Finset (Finset V)) (x : V) (X : Finset V) {n : ℕ} (u b : V)
    (c : Links V n) [Decidable (Fresh X c)] : ww (freeMatrix F P) (linkMatrix P x X) u b c =
      if Fresh X c then ind F P (chain x u b c ∅) else 0 := by
  rw [ww]
  split_ifs with hc
  · rw [ind_chain, compl_empty, mul_comm]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases h : ({x, (c i).1, (c i).2} : Finset V) ∈ P <;>
      simp [linkMatrix, linkBlock, h, (hc i).1, (hc i).2]
  · have h1 : ∃ i, ¬((c i).1 ∉ X ∧ (c i).2 ∉ X) := by
      by_contra h2
      push Not at h2
      exact hc h2
    obtain ⟨i, hi⟩ := h1
    rw [prod_eq_zero (f := fun i => linkMatrix P x X (c i).1 (c i).2) (mem_univ i), mul_zero]
    simp only [linkMatrix, hi, and_false, ite_false]

/-- The number of open chains is the number of walks minus the number of walks with a repetition. -/
lemma sumInj_eq_W (F : SimpleGraph V) (P : Finset (Finset V)) (x : V) (X : Finset V) {n : ℕ}
    (u b : V) : sumInj X (fun c : Links V n => ind F P (chain x u b c ∅)) =
      W (freeMatrix F P) (linkMatrix P x X) n u b -
        rep (freeMatrix F P) (linkMatrix P x X) n u b := by
  classical
  rw [← sum_ww, rep, ← sum_sub_distrib, sumInj, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  rw [ww_eq]
  by_cases h1 : Fresh X c <;> by_cases h2 : IsInj c <;> simp [h1, h2]

end Root

/-! ### The number of open chains -/

section Count

lemma approx_aux {k N s η δ Ra Rb κ w : ℝ} (hk : 0 < k) (hN : 0 < N) (hs : 0 < s) (hκ : 0 ≤ κ)
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (hδ : 0 ≤ δ) (ha : |Ra - k| ≤ η * k) (hb : |Rb - k| ≤ η * k)
    (hq : |N / s - 1| ≤ η) (hw : |w - κ / s * (Ra * Rb)| ≤ κ * (δ / s) * (Ra * Rb)) :
    |w - κ * k ^ 2 / N| ≤ (8 * δ + 7 * η) * (κ * k ^ 2 / N) := by
  obtain ⟨ra, rfl⟩ : ∃ r, Ra = r * k := ⟨Ra / k, by field_simp⟩
  obtain ⟨rb, rfl⟩ : ∃ r, Rb = r * k := ⟨Rb / k, by field_simp⟩
  set q := N / s with hqd
  have e1 : ∀ r : ℝ, |r * k - k| ≤ η * k → |r - 1| ≤ η := fun r h => by
    rw [show r * k - k = (r - 1) * k by ring, abs_mul, abs_of_pos hk] at h
    exact le_of_mul_le_mul_right h hk
  have ha' := e1 ra ha
  have hb' := e1 rb hb
  have es : 1 / s = q / N := by rw [hqd]; field_simp
  have h1 : κ / s * (ra * k * (rb * k)) = κ * k ^ 2 / N * (q * ra * rb) := by
    rw [div_eq_mul_one_div κ s, es]; ring
  have h2 : κ * (δ / s) * (ra * k * (rb * k)) = κ * k ^ 2 / N * (δ * (q * ra * rb)) := by
    rw [div_eq_mul_one_div δ s, es]; ring
  rw [h1, h2] at hw
  set Z := κ * k ^ 2 / N with hZ
  have hZ0 : 0 ≤ Z := by positivity
  rw [abs_le] at ha' hb' hq
  have q0 : 0 ≤ q := by rw [hqd]; positivity
  have a0 : 0 ≤ ra := by linarith
  have b0 : 0 ≤ rb := by linarith
  have q2 : q ≤ 2 := by linarith
  have a2 : ra ≤ 2 := by linarith
  have b2 : rb ≤ 2 := by linarith
  have h3 : q * ra * rb ≤ 8 := by
    calc q * ra * rb ≤ 2 * 2 * 2 := by gcongr
      _ = 8 := by norm_num
  have h30 : 0 ≤ q * ra * rb := by positivity
  have h4 : |q * ra * rb - 1| ≤ 7 * η := by
    have e : q * ra * rb - 1 = (q - 1) * (ra * rb) + (ra - 1) * rb + (rb - 1) := by ring
    have f1 : |(q - 1) * (ra * rb)| ≤ η * 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ra * rb)]
      refine mul_le_mul (abs_le.2 hq) ?_ (by positivity) hη0
      calc ra * rb ≤ 2 * 2 := by gcongr
        _ = 4 := by norm_num
    have f2 : |(ra - 1) * rb| ≤ η * 2 := by
      rw [abs_mul, abs_of_nonneg b0]
      exact mul_le_mul (abs_le.2 ha') b2 b0 hη0
    have f3 : |rb - 1| ≤ η := abs_le.2 hb'
    rw [e]
    calc _ ≤ |(q - 1) * (ra * rb)| + |(ra - 1) * rb| + |rb - 1| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  calc |w - Z| = |(w - Z * (q * ra * rb)) + Z * (q * ra * rb - 1)| := by ring_nf
    _ ≤ Z * (δ * (q * ra * rb)) + Z * (7 * η) := by
        refine (abs_add_le _ _).trans (add_le_add hw ?_)
        rw [abs_mul, abs_of_nonneg hZ0]
        exact mul_le_mul_of_nonneg_left h4 hZ0
    _ ≤ Z * (δ * 8) + Z * (7 * η) := by gcongr
    _ = _ := by ring

variable {R B : ℕ} {a c : ℝ}

/-- The constant of the row estimate. -/
noncomputable def rowConst (a c : ℝ) (B : ℕ) : ℝ := 5 * c + 4 * B + 2 * a + 2

/-- **The number of long walks at a root.** -/
theorem walk_count (hc : 1 ≤ c) (ha : 0 < a) : ∃ T : ℝ, 1 ≤ T ∧ rowConst a c B ≤ T ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V} {d : V → ℕ}
      {P : Finset (Finset V)} {x : V} {X : Finset V}, Scale R t k (Fintype.card V) → T ≤ t →
      Setting c k F d → P ∈ host F d → Tests k a (nbh F) (freeLeave F P) → x ∈ X → X.card ≤ B →
      ∀ n, 20 * R + 6 ≤ n + 1 →
        (∀ u v, u ≠ x → v ≠ x →
          |W (freeMatrix F P) (linkMatrix P x X) (n + 2) u v - (k : ℝ) ^ (n + 3) / Fintype.card V| ≤
            (16 * 4 ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * ((k : ℝ) ^ (n + 3) / Fintype.card V)) ∧
        ∀ u v, W (freeMatrix F P) (linkMatrix P x X) (n + 2) u v ≤
          2 / Fintype.card V * (4 * k) ^ (n + 3) := by
  obtain ⟨T₁, hT₁, hlog⟩ := log_le_scale (16 * a) R
  set E := rowConst a c B with hE
  have hE1 : 1 ≤ E := by rw [hE, rowConst]; have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith
  refine ⟨max T₁ (max (2 * E) (2 * E / a)), hT₁.trans (le_max_left _ _),
    le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro V _ _ k t F d P x X hs hTt hS hP hT hx hXB n hn
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans hTt
  have ht2 : 2 * E ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hTt
  have ht3 : 2 * E / a ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hTt
  have hlog' := hlog t k _ hs ht1
  have h1t := hs.one_le
  have ht0 := hs.pos
  have hk := hs.k_pos
  have hN := hs.N_pos
  have hp := (mem_host.1 hP).1
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set Y := matched P x X with hY
  set M := freeMatrix F P with hM
  set Q := linkMatrix P x X with hQ
  set η := E / t ^ 6 with hη
  have hXB' : (X.card : ℝ) ≤ B := by exact_mod_cast hXB
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    calc E ≤ t := by linarith
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have hηk : η * k = E * t ^ 14 := by rw [hη, ← hs.pow]; field_simp
  -- the rows
  have hrow : ∀ u, u ≠ x → |∑ v : Y, M u v - k| ≤ η * k := by
    intro u hu
    refine (row_matched hs hS hP hT hx hu).trans ?_
    rw [hηk]
    have h2 : (1 : ℝ) ≤ t ^ 14 := one_le_pow₀ h1t
    have h3 : c + 2 * X.card ≤ (c + 2 * B) * t ^ 14 := by
      calc c + 2 * (X.card : ℝ) ≤ (c + 2 * B) * 1 := by linarith
        _ ≤ _ := by gcongr
    have h4 : 0 ≤ (4 * c + 2 * B + 2) * t ^ 14 := by positivity
    calc _ ≤ (c + 2 * B) * t ^ 14 + 2 * a * t ^ 14 := by linarith
      _ ≤ (c + 2 * B) * t ^ 14 + 2 * a * t ^ 14 + (4 * c + 2 * B + 2) * t ^ 14 := by linarith
      _ = E * t ^ 14 := by rw [hE, rowConst]; ring
  -- the number of matched points
  have hmiss : N - Y.card ≤ E / 2 * k := by
    have h2 := card_matched hS hP hx
    have h3 := hs.one_le_k
    have h4 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    rw [hE, rowConst]
    nlinarith
  have hYle : (Y.card : ℝ) ≤ N := by rw [hNd]; exact_mod_cast card_le_univ Y
  have hkN : (k : ℝ) * t ^ 80 ≤ N := hs.k_mul_le
  have hEk : E * k ≤ N := by
    calc E * k ≤ t ^ 80 * k := by
          gcongr
          calc E ≤ t := by linarith
            _ = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 80 := pow_le_pow_right₀ h1t (by norm_num)
      _ ≤ N := by linarith
  have hYN : N / 2 ≤ Y.card := by linarith
  have hY0 : (0 : ℝ) < Y.card := by linarith
  have : Nonempty Y := by
    have : 0 < Y.card := by exact_mod_cast hY0
    exact (card_pos.1 this).to_subtype
  have hqs : |N / Y.card - 1| ≤ η := by
    rw [show N / Y.card - 1 = (N - Y.card) / Y.card by field_simp, abs_of_nonneg
      (div_nonneg (by linarith) hY0.le), div_le_iff₀ hY0]
    calc N - Y.card ≤ E / 2 * k := hmiss
      _ ≤ η * (N / 2) := by
          have h2 : (k : ℝ) * t ^ 6 ≤ N := by
            refine le_trans ?_ hkN
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
          have h3 : η * (N / 2) = E / 2 * (N / t ^ 6) := by rw [hη]; ring
          rw [h3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [le_div_iff₀ (by positivity)]
      _ ≤ η * Y.card := by gcongr
  obtain ⟨σ, hσ⟩ := exists_match (P := P) (x := x) (X := X) hp
  have hxY : ∀ u : Y, (u : V) ≠ x := fun u h => by
    obtain ⟨v, hv⟩ := mem_matched.1 u.2
    exact (link_ne_zero.1 hv).2.1 (h ▸ hx)
  have hMs : ∀ u v, M u v = M v u := fun u v => by
    rw [hM, freeMatrix_eq, freeMatrix_eq, adj_symm]
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => by rw [hM, freeMatrix_eq]; exact adj_nonneg _ _ _
  -- the normalized matrix on the matched points
  have hB : Good2 η (1 / t) ((k : ℝ)⁻¹ • M.submatrix (↑) (↑) : Matrix Y Y ℝ) := by
    have hr : ∀ u : Y, |∑ v : Y, (k : ℝ)⁻¹ * M u v - 1| ≤ η := by
      intro u
      rw [← mul_sum, show (k : ℝ)⁻¹ * ∑ v : Y, M u v - 1 = (k : ℝ)⁻¹ * (∑ v : Y, M u v - k) by
        field_simp, abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk, mul_comm (k : ℝ)]
      exact hrow u (hxY u)
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hM0 _ _)
    · simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply] using hr i
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, hMs _ (j : V)]
      exact hr j
    · have hK : 0 < 2 * a / t ^ 2 := by positivity
      refine (norm_of_rect _ hK fun S T => ?_).trans ?_
      · have e1 : ∑ i ∈ S, ∑ j ∈ T, ((k : ℝ)⁻¹ • M.submatrix (↑) (↑) - Kernel.Words.U :
            Matrix Y Y ℝ) i j =
            (k : ℝ)⁻¹ * (edgesIn (freeLeave F P) (S.map (.subtype _)) (T.map (.subtype _)) -
              k / N * (S.card * T.card)) - (N - Y.card) / N / Y.card * (S.card * T.card) := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
            Kernel.Words.U, Matrix.of_apply, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
            edgesIn, sum_map, Function.Embedding.subtype_apply, hM, freeMatrix_eq, Fintype.card_coe]
          field_simp
          ring
        have e2 := hT.rect (S.map (.subtype _)) (T.map (.subtype _))
        rw [card_map, card_map, hs.rpow_rect] at e2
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
        have g1 : |(k : ℝ)⁻¹ * (edgesIn (freeLeave F P) (S.map (.subtype _)) (T.map (.subtype _)) -
            k / N * (S.card * T.card))| ≤ a / t ^ 2 * r := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]
          refine e2.trans (le_of_eq ?_)
          rw [← hs.pow]; field_simp
        have g2 : |(N - Y.card) / N / Y.card * ((S.card : ℝ) * T.card)| ≤ a / t ^ 2 * r := by
          have f1 : 0 ≤ (N - Y.card) / N / Y.card :=
            div_nonneg (div_nonneg (by linarith) hN.le) hY0.le
          rw [abs_of_nonneg (mul_nonneg f1 (by positivity))]
          calc _ ≤ (N - Y.card) / N / Y.card * (Y.card * r) := by gcongr
            _ = (N - Y.card) / N * r := by field_simp
            _ ≤ a / t ^ 2 * r := by
                refine mul_le_mul_of_nonneg_right ?_ hr0
                rw [div_le_div_iff₀ hN (by positivity)]
                rw [div_le_iff₀ ha] at ht3
                calc (N - Y.card) * t ^ 2 ≤ E / 2 * k * t ^ 2 := by gcongr
                  _ ≤ (t * a) * k * t ^ 2 := by gcongr; linarith
                  _ = a * (k * t ^ 3) := by ring
                  _ ≤ a * (k * t ^ 80) := by gcongr; norm_num
                  _ ≤ a * N := by gcongr
        calc _ ≤ a / t ^ 2 * r + a / t ^ 2 * r := (abs_sub _ _).trans (add_le_add g1 g2)
          _ = _ := by ring
      · rw [Fintype.card_coe]
        have f1 : Real.log (2 * Y.card) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        calc 8 * (2 * a / t ^ 2) * Real.log (2 * Y.card) ≤ 8 * (2 * a / t ^ 2) * Real.log (2 * N) := by
              gcongr
          _ = 16 * a * Real.log (2 * N) / t ^ 2 := by ring
          _ ≤ t / t ^ 2 := by gcongr
          _ = 1 / t := by field_simp
  -- the power of the norm
  have hpow : (1 / t) ^ (n + 1) ≤ η / Y.card := by
    rw [le_div_iff₀ hY0, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), hη, mul_div_assoc',
      le_div_iff₀ (by positivity)]
    calc (Y.card : ℝ) * t ^ 6 ≤ t ^ (20 * R) * t ^ 6 := by gcongr; exact hYle.trans hs.hi
      _ = t ^ (20 * R + 6) := by rw [pow_add]
      _ ≤ t ^ (n + 1) := pow_le_pow_right₀ h1t hn
      _ ≤ t ^ (n + 1) * E := le_mul_of_one_le_right (by positivity) hE1
  have hmain : ∀ u v, |W M Q (n + 2) u v -
      (k : ℝ) ^ (n + 1) / Y.card * ((∑ z : Y, M u z) * ∑ w : Y, M w v)| ≤
      (k : ℝ) ^ (n + 1) * (2 * 4 ^ (n + 1) * η / Y.card) * ((∑ z : Y, M u z) * ∑ w : Y, M w v) := by
    intro u v
    refine (W_long hM0 hσ hk hη1 hB n u v).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg (sum_nonneg fun _ _ => hM0 _ _) (sum_nonneg fun _ _ => hM0 _ _))
    refine (add_le_add le_rfl hpow).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hY0.le
    have : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hapx : ∀ u v, u ≠ x → v ≠ x → |W M Q (n + 2) u v - (k : ℝ) ^ (n + 3) / N| ≤
      (16 * 4 ^ (n + 1) + 7) * η * ((k : ℝ) ^ (n + 3) / N) := by
    intro u v hu hv
    have h2 := approx_aux (κ := (k : ℝ) ^ (n + 1)) (δ := 2 * 4 ^ (n + 1) * η) hk hN hY0 (by positivity)
      hη0 hη1 (by positivity) (hrow u hu) (Rb := ∑ w : Y, M w v)
      (by simp only [hMs _ v]; exact hrow v hv) hqs (hmain u v)
    rw [show (k : ℝ) ^ (n + 1) * (k : ℝ) ^ 2 = (k : ℝ) ^ (n + 3) by rw [← pow_add]] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  refine ⟨hapx, fun u v => ?_⟩
  have hx0 : ∀ z : Y, M x z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := mem_matched.1 z.2
    rw [hM, freeMatrix_eq]
    exact adj_of_not fun h => h.1.2 _ (link_ne_zero.1 hw).1 ⟨by simp, by simp⟩
  have hge : (0 : ℝ) ≤ 2 / N * (4 * k) ^ (n + 3) := by positivity
  by_cases huv : u ≠ x ∧ v ≠ x
  · have h2 := (abs_le.1 (hapx u v huv.1 huv.2)).2
    have h3 : (16 * 4 ^ (n + 1) + 7) * η ≤ 16 * 4 ^ (n + 1) + 7 :=
      mul_le_of_le_one_right (by positivity) hη1
    have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have h5 : 0 ≤ (k : ℝ) ^ (n + 3) / N := by positivity
    calc W M Q (n + 2) u v ≤ (1 + (16 * 4 ^ (n + 1) + 7) * η) * ((k : ℝ) ^ (n + 3) / N) := by
          linarith
      _ ≤ (2 * 4 ^ (n + 3)) * ((k : ℝ) ^ (n + 3) / N) := by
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
def minLinks (R : ℕ) : ℕ := 3 * (20 * R + 7) + 2

/-- The constant of Lemma 7.2. -/
noncomputable def chainErr (a c : ℝ) (B m : ℕ) : ℝ :=
  (16 * 4 ^ m + 7) * rowConst a c B + 4 * m ^ 2 * 4 ^ m

lemma chainErr_nonneg (hc : 1 ≤ c) (ha : 0 < a) (B m : ℕ) : 0 ≤ chainErr a c B m := by
  unfold chainErr rowConst; positivity

/-- **Lemma 7.2** in terms of `t = k^{1/20}`: the number of open chains with `m` links and `m + 1` free
steps at a root `x` with given ends is `(1 + O(t^{-6})) k^{m+1} / N`. -/
theorem chain_count_scale (hc : 1 ≤ c) (ha : 0 < a) {m : ℕ} (hm : minLinks R ≤ m) :
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {t : ℝ} {F : SimpleGraph V} {d : V → ℕ}
      {P : Finset (Finset V)} {x : V} {X : Finset V}, Scale R t k (Fintype.card V) → T ≤ t →
      Setting c k F d → P ∈ host F d → Tests k a (nbh F) (freeLeave F P) → x ∈ X → X.card ≤ B →
      ∀ u v, u ≠ x → v ≠ x →
        |sumInj X (fun l : Links V m => ind F P (chain x u v l ∅)) -
          (k : ℝ) ^ (m + 1) / Fintype.card V| ≤
          chainErr a c B m / t ^ 6 * ((k : ℝ) ^ (m + 1) / Fintype.card V) := by
  obtain ⟨T, hT1, hTE, hW⟩ := walk_count (R := R) (B := B) hc ha
  refine ⟨max T c, hT1.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d P x X hs hTt hS hP hT hx hXB u v hu hv
  have hTt' : T ≤ t := (le_max_left _ _).trans hTt
  have hct : c ≤ t := (le_max_right _ _).trans hTt
  have hk := hs.k_pos
  have hN := hs.N_pos
  have ht0 := hs.pos
  have h1t := hs.one_le
  have hck : c ≤ k := by
    rw [← hs.pow]
    calc c ≤ t ^ 1 := by rwa [pow_one]
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have H := hW hs hTt' hS hP hT hx hXB
  have hwalk : WalkHyp (freeMatrix F P) (linkMatrix P x X) (4 * k) := walkHyp_free hP x X fun w => by
    have := (abs_le.1 (hS.deg w)).2
    linarith
  have hrep := hwalk.rep_bound (L := 20 * R + 7) (e := 2 / Fintype.card V) (by positivity)
    (by linarith [hs.one_le_k]) (fun i hi u v => by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      exact (H n (by omega)).2 u v) (n := m) hm u v
  have hrep0 : 0 ≤ rep (freeMatrix F P) (linkMatrix P x X) m u v := by
    classical
    exact sum_nonneg fun l _ => by split_ifs; exacts [le_rfl, hwalk.ww0 u v l]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by unfold minLinks at hm; omega⟩
  have hmain := (H n (by unfold minLinks at hm; omega)).1 u v hu hv
  rw [sumInj_eq_W]
  set Λ := (k : ℝ) ^ (n + 2 + 1) / Fintype.card V with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrep' : rep (freeMatrix F P) (linkMatrix P x X) (n + 2) u v ≤
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t ^ 6 * Λ := by
    refine hrep.trans ?_
    have h2 : 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (2 / Fintype.card V * (4 * k) ^ (n + 2)) =
        (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / k * Λ := by
      rw [hΛ, mul_pow, pow_succ (k : ℝ) (n + 2)]; field_simp; ring
    rw [h2]
    gcongr
    rw [← hs.pow]
    exact pow_le_pow_right₀ h1t (by norm_num)
  have h4 : (16 * 4 ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * Λ ≤
      (16 * 4 ^ (n + 2) + 7) * rowConst a c B / t ^ 6 * Λ := by
    have h5 : 0 ≤ rowConst a c B := by unfold rowConst; positivity
    have h6 : (16 * (4 : ℝ) ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * Λ =
        (16 * 4 ^ (n + 1) + 7) * rowConst a c B / t ^ 6 * Λ := by ring
    have h7 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h6]
    gcongr
  have h6 : chainErr a c B (n + 2) / t ^ 6 * Λ = (16 * 4 ^ (n + 2) + 7) * rowConst a c B / t ^ 6 * Λ +
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t ^ 6 * Λ := by
    rw [chainErr]; ring
  rw [h6]
  have h7 := abs_le.1 hmain
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2]

end Count

end StsV4.Host

namespace StsV4.Host
open Finset StsV4.Local StsV4.Local.Prescription

/-! ### The range `k ≍ N^κ` -/

/-- The standing assumption of Section 7: `k ≍ N^κ`, with the constant `c`. -/
structure Range (κ c : ℝ) (k N : ℕ) : Prop where
  lo : (N : ℝ) ^ κ ≤ c * k
  hi : (k : ℝ) ≤ c * (N : ℝ) ^ κ

/-- The exponent `R` with `N ≤ k^R`. -/
noncomputable def expo (κ : ℝ) : ℕ := ⌈2 / κ⌉₊

lemma one_le_expo {κ : ℝ} (hκ : 0 < κ) : 1 ≤ expo κ := Nat.one_le_ceil_iff.2 (by positivity)

/-- For large `N` the scale `t = k^{1/20}` is as large as we like. -/
theorem Range.scale {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ k N : ℕ, N₀ ≤ N → Range κ c k N →
      Scale (expo κ) ((k : ℝ) ^ (1 / 20 : ℝ)) k N ∧ T ≤ (k : ℝ) ^ (1 / 20 : ℝ) := by
  set T' := max (max T 1) c with hT'
  have hT1 : 1 ≤ T' := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : 0 < T' := by linarith
  -- `N^κ` is large
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (htend.eventually_ge_atTop (c * T' ^ 20))
  refine ⟨max N₁ ⌈c ^ 10⌉₊, fun k N hN h => ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have hkT : T' ^ 20 ≤ k := by
    have := h1.trans h.lo
    exact le_of_mul_le_mul_left this (by linarith)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkT
  have hk1 : (1 : ℝ) ≤ k := (one_le_pow₀ hT1).trans hkT
  have hNc : c ^ 10 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ hc).trans hNc
  have hN0 : (0 : ℝ) < N := by linarith
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  have htk : t ^ 20 = k := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have ht0 : 0 < t := Real.rpow_pos_of_pos hk0 _
  have hTt : T' ≤ t := by
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) ht0.le ?_
    rw [htk]; exact hkT
  have hck : c ≤ k := by
    calc c ≤ T' := le_max_right _ _
      _ = T' ^ 1 := (pow_one _).symm
      _ ≤ T' ^ 20 := pow_le_pow_right₀ hT1 (by norm_num)
      _ ≤ k := hkT
  refine ⟨⟨hT1.trans hTt, htk, ?_, ?_⟩, ((le_max_left _ _).trans (le_max_left _ _)).trans hTt⟩
  · -- `k^5 ≤ N`
    have h2 : (k : ℝ) ^ 5 ≤ (c * (N : ℝ) ^ κ) ^ 5 := by gcongr; exact h.hi
    have h3 : ((N : ℝ) ^ κ) ^ 5 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    have h4 : c ^ 5 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]; exact hNc
    calc t ^ 100 = (k : ℝ) ^ 5 := by rw [← htk, ← pow_mul]
      _ ≤ c ^ 5 * ((N : ℝ) ^ κ) ^ 5 := by rw [← mul_pow]; exact h2
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = N := by rw [← Real.rpow_add hN0]; norm_num
  · -- `N ≤ k^R`
    have h2 : (N : ℝ) ^ κ ≤ (k : ℝ) ^ (2 : ℝ) := by
      refine h.lo.trans ?_
      rw [Real.rpow_two, sq]; gcongr
    have h3 : (N : ℝ) = ((N : ℝ) ^ κ) ^ (1 / κ) := by
      rw [← Real.rpow_mul hN0.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
    calc (N : ℝ) = ((N : ℝ) ^ κ) ^ (1 / κ) := h3
      _ ≤ ((k : ℝ) ^ (2 : ℝ)) ^ (1 / κ) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = (k : ℝ) ^ (2 / κ) := by rw [← Real.rpow_mul hk0.le]; congr 1; ring
      _ ≤ (k : ℝ) ^ ((expo κ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (Nat.le_ceil _)
      _ = t ^ (20 * expo κ) := by rw [Real.rpow_natCast, pow_mul, htk]

/-- `t^{-6} = k^{-3/10}`. -/
lemma Scale.inv_six {R k N : ℕ} {t : ℝ} (h : Scale R t k N) :
    (k : ℝ) ^ (-(3 / 10) : ℝ) = (t ^ 6)⁻¹ := by
  rw [Real.rpow_neg h.k_pos.le, ← h.rpow 6]; norm_num

open Classical in
/-- **The open chains** of Section 7.2 in the packing `P`, at the root `x` from `u` to `v`, with `m` links
in `𝖰_x` and `m + 1` free steps, whose interior points are distinct and avoid the excluded set `X`. -/
noncomputable def openChains {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (P : Finset (Finset V)) (m : ℕ) (X : Finset V) (x u v : V) : Finset (Links V m) :=
  univ.filter fun l => (Fresh X l ∧ IsInj l) ∧ Holds F P (chain x u v l ∅)

lemma card_openChains {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (P : Finset (Finset V)) (m : ℕ) (X : Finset V) (x u v : V) :
    ((openChains F P m X x u v).card : ℝ) =
      sumInj X fun l : Links V m => ind F P (chain x u v l ∅) := by
  classical
  rw [sumInj, openChains, ← filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : Holds F P (chain x u v l ∅)
  · rw [ind_of_holds h, ite_eq_left h, Nat.cast_one]
  · rw [ind_of_not_holds h, ite_eq_right h, Nat.cast_zero]

/-- **Lemma 7.2.** Let `0 < κ ≤ 1/200` and `k ≍ N^κ`, and assume (7.1). In a packing of `Ω(F, d)` whose
free leave is in `𝒢_a(F)`, the number of open chains with `m` links and `m + 1` free steps, at a root
`x` with given ends `u, v`, whose interior points avoid a set `X` of at most `B` points that contains
the root, is `(1 + O(k^{-3/10})) k^{m+1} / N`, for every fixed `m ≥ minLinks ⌈2/κ⌉`. -/
theorem lemma_7_2 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) (B : ℕ)
    {m : ℕ} (hm : minLinks (expo κ) ≤ m) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      ∀ P ∈ host F d, GoodGraph k a F (freeLeave F P) → ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ B →
      ∀ u v, u ≠ x → v ≠ x →
        |((openChains F P m X x u v).card : ℝ) - (k : ℝ) ^ (m + 1) / Fintype.card V| ≤
          C * (k : ℝ) ^ (-(3 / 10) : ℝ) * ((k : ℝ) ^ (m + 1) / Fintype.card V) := by
  obtain ⟨T, hT, h⟩ := chain_count_scale (R := expo κ) (B := B) hc ha hm
  obtain ⟨N₀, hN₀⟩ := Range.scale hκ hκ1 hc T
  refine ⟨chainErr a c B m, N₀, chainErr_nonneg hc ha B m, ?_⟩
  intro V _ _ hN k F d hR hS P hP hG x X hx hX u v hu hv
  obtain ⟨hs, hTt⟩ := hN₀ k _ hN hR
  rw [hs.inv_six, ← div_eq_mul_inv, card_openChains]
  exact h hs hTt hS hP hG.tests hx hX u v hu hv

/-- The lengths `j - 1` and `j` of the paper, `j = ⌈1000/κ⌉ + 100`, are admissible in Lemma 7.2: a chain
with `ℓ` free steps has `ℓ - 1` links. -/
theorem minLinks_le_paper {κ : ℝ} (hκ : 0 < κ) : minLinks (expo κ) ≤ ⌈1000 / κ⌉₊ + 100 - 2 := by
  have h1 : (expo κ : ℝ) < 2 / κ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 1000 / κ ≤ (⌈1000 / κ⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : 0 < 1 / κ := by positivity
  have h4 : 60 * (expo κ : ℝ) + 23 ≤ ⌈1000 / κ⌉₊ + 98 := by
    have e1 : 2 / κ = 2 * (1 / κ) := by ring
    have e2 : 1000 / κ = 1000 * (1 / κ) := by ring
    rw [e1] at h1
    rw [e2] at h2 ⊢
    linarith
  have h5 : 60 * expo κ + 23 ≤ ⌈1000 / κ⌉₊ + 98 := by exact_mod_cast h4
  unfold minLinks
  omega

open scoped Matrix.Norms.L2Operator in
/-- **The operator norm on the tests** (Lemma 3.2 for `𝒢_a(F)`): `‖A - (k/N) J‖ ≤ 8 a k^{9/10}
log (2N)`. -/
theorem norm_of_tests {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    {F A : SimpleGraph V} (h : GoodGraph k a F A) :
    ‖(Matrix.of fun u v => adj A u v - (k : ℝ) / Fintype.card V : Matrix V V ℝ)‖ ≤
      8 * (a * (k : ℝ) ^ (9 / 10 : ℝ)) * Real.log (2 * Fintype.card V) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine norm_of_rect _ (by positivity) fun S T => ?_
  have h1 := h.tests.rect S T
  simp only [Matrix.of_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e : (S.card : ℝ) * (T.card * (k / Fintype.card V)) =
      k / Fintype.card V * (S.card * T.card) := by ring
  rw [e]; exact h1

end StsV4.Host

end
