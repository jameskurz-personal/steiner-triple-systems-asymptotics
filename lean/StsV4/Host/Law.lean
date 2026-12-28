module

public import StsV4.Host.Coloured

/-!
# The local law for a fixed host

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Proposition 7.8 and Theorem 7.1 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

* `sum_position`, `sample_markov`: a uniformly random sequence of distinct points.
* `failed_test_survives`: a test that fails for a graph also fails, with half the multiplier, after the
  deletion of most sequences of `3k` points.
* `DeletionAt`, `DeletionScheme`: the record of Lemma 7.9. `DeletionScheme.Samples` is the conclusion of
  Lemma 7.10, and `DeletionScheme.Moments` that of Proposition 5.7. `HostInputs` asks for the three of
  them, uniformly.
* `joint_rare`: the estimate (7.16).
* `proposition_7_8`: **Proposition 7.8**; `theorem_7_1`: **Theorem 7.1**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Host

open Finset StsV4.Local StsV4.Local.Prescription
open StsV4.Prob.Finite (uExp uProb)

/-! ### Sampling points without replacement -/

section Sample

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- By symmetry each position of a random sequence of distinct points is uniform. -/
lemma sum_position (i : I) (w : V → ℝ) :
    (Fintype.card V : ℝ) * ∑ R : I ↪ V, w (R i) = Fintype.card (I ↪ V) * ∑ v, w v := by
  have h1 : ∀ σ : Equiv.Perm V, ∑ R : I ↪ V, w (σ (R i)) = ∑ R : I ↪ V, w (R i) := by
    intro σ
    exact Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl I) σ) _ _ fun R => by
      simp [Equiv.embeddingCongr]
  have h2 : ∀ v v' : V, (univ.filter fun R : I ↪ V => R i = v).card =
      (univ.filter fun R : I ↪ V => R i = v').card := by
    intro v v'
    refine card_bij (fun R _ => R.trans (Equiv.swap v v').toEmbedding) (fun R hR => ?_)
      (fun R _ R' _ h => ?_) fun R hR => ⟨R.trans (Equiv.swap v v').toEmbedding, ?_, ?_⟩
    · have := (mem_filter.1 hR).2
      exact mem_filter.2 ⟨mem_univ _, by simp [this]⟩
    · ext j
      have h3 := DFunLike.congr_fun h j
      simpa using h3
    · have := (mem_filter.1 hR).2
      exact mem_filter.2 ⟨mem_univ _, by simp [this]⟩
    · ext j; simp
  have h3 : ∑ R : I ↪ V, w (R i) = ∑ v, ((univ.filter fun R : I ↪ V => R i = v).card : ℝ) * w v := by
    rw [← sum_fiberwise (univ : Finset (I ↪ V)) (fun R => R i) (fun R => w (R i))]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl fun R hR => congrArg w (mem_filter.1 hR).2, sum_const, nsmul_eq_mul]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp
  have h4 : (Fintype.card (I ↪ V) : ℝ) =
      Fintype.card V * (univ.filter fun R : I ↪ V => R i = v₀).card := by
    have h5 := card_eq_sum_card_fiberwise (s := (univ : Finset (I ↪ V))) (t := (univ : Finset V))
      (f := fun R => R i) fun _ _ => mem_univ _
    rw [sum_congr rfl fun v _ => h2 v v₀, sum_const, card_univ, card_univ, smul_eq_mul] at h5
    exact_mod_cast h5
  rw [h3, h4, sum_congr rfl fun v _ => by rw [h2 v v₀], ← mul_sum]
  ring

/-- **Markov's inequality** for the sum of a nonnegative weight over the sampled points. -/
lemma sample_markov (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (x : ℝ) [DecidablePred fun R : I ↪ V =>
    x ≤ ∑ i, w (R i)] : (Fintype.card V : ℝ) * (x * (univ.filter fun R : I ↪ V => x ≤ ∑ i, w (R i)).card) ≤
      Fintype.card I * (∑ v, w v) * Fintype.card (I ↪ V) := by
  have h1 : x * (univ.filter fun R : I ↪ V => x ≤ ∑ i, w (R i)).card ≤ ∑ R : I ↪ V, ∑ i, w (R i) := by
    calc _ = ∑ _R ∈ univ.filter (fun R : I ↪ V => x ≤ ∑ i, w (R i)), x := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ R ∈ univ.filter (fun R : I ↪ V => x ≤ ∑ i, w (R i)), ∑ i, w (R i) :=
          sum_le_sum fun R hR => (mem_filter.1 hR).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun R _ _ =>
          sum_nonneg fun i _ => hw _
  calc _ ≤ (Fintype.card V : ℝ) * ∑ R : I ↪ V, ∑ i, w (R i) := by gcongr
    _ = ∑ i, (Fintype.card V : ℝ) * ∑ R : I ↪ V, w (R i) := by rw [sum_comm, mul_sum]
    _ = _ := by
        rw [sum_congr rfl fun i _ => sum_position i w, sum_const, card_univ, nsmul_eq_mul]; ring

end Sample

/-! ### Deleting points -/

section Delete

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The points that are not deleted. -/
abbrev Out (R : I ↪ V) : Type := Outside (univ.map R)

/-- The restriction of a graph to the remaining points. -/
def restrOut (R : I ↪ V) (G : SimpleGraph V) : SimpleGraph (Out R) := G.comap Subtype.val

@[simp] lemma restrOut_adj {R : I ↪ V} {G : SimpleGraph V} {u v : Out R} :
    (restrOut R G).Adj u v ↔ G.Adj u v := Iff.rfl

lemma card_out (R : I ↪ V) : Fintype.card (Out R) + Fintype.card I = Fintype.card V := by
  have h1 := card_compl_add_card (univ.map R)
  rw [card_map, card_univ] at h1
  rw [← h1, Fintype.card_subtype]
  congr 2
  ext v; simp

lemma forbDeg_restr (R : I ↪ V) (G : SimpleGraph V) (v : Out R) :
    forbDeg (restrOut R G) v ≤ forbDeg G v := by
  classical
  refine card_le_card_of_injOn Subtype.val (fun w hw => ?_) fun w _ w' _ h => Subtype.ext h
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩

/-- An intersection that avoids the deleted points is preserved. -/
lemma inter_restr (R : I ↪ V) (A B : SimpleGraph V) (u v : Out R)
    (h : ∀ i, R i ∉ nbh A u ∩ nbh B v) :
    (nbh A (u : V) ∩ nbh B (v : V)).card ≤ (nbh (restrOut R A) u ∩ nbh (restrOut R B) v).card := by
  classical
  have h1 : nbh A (u : V) ∩ nbh B (v : V) ⊆
      (nbh (restrOut R A) u ∩ nbh (restrOut R B) v).image Subtype.val := by
    intro w hw
    have h2 : w ∉ univ.map R := by
      intro h3
      obtain ⟨i, -, rfl⟩ := mem_map.1 h3
      exact h i hw
    obtain ⟨h3, h4⟩ := mem_inter.1 hw
    exact mem_image.2 ⟨⟨w, h2⟩, mem_inter.2
      ⟨mem_nbh.2 (restrOut_adj.2 (mem_nbh.1 h3)), mem_nbh.2 (restrOut_adj.2 (mem_nbh.1 h4))⟩, rfl⟩
  exact (card_le_card h1).trans card_image_le

/-- The part of a set outside the deleted points. -/
def keep (R : I ↪ V) (S : Finset V) : Finset (Out R) := S.subtype _

lemma sum_keep (R : I ↪ V) (S : Finset V) (g : V → ℝ) :
    ∑ u ∈ keep R S, g u = ∑ u ∈ S \ univ.map R, g u := by
  rw [keep, sum_subtype_eq_sum_filter, sdiff_eq_filter]

lemma card_keep (R : I ↪ V) (S : Finset V) : (keep R S).card = (S \ univ.map R).card := by
  have := sum_keep R S fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

lemma edgesIn_keep (R : I ↪ V) (A : SimpleGraph V) (S T : Finset V) :
    edgesIn (restrOut R A) (keep R S) (keep R T) =
      edgesIn A (S \ univ.map R) (T \ univ.map R) := by
  have h1 : ∀ u v : Out R, adj (restrOut R A) u v = adj A u v := by
    intro u v
    by_cases h : A.Adj u v
    · rw [adj_of h, adj_of (restrOut_adj.2 h)]
    · rw [adj_of_not h, adj_of_not fun h' => h (restrOut_adj.1 h')]
  unfold edgesIn
  rw [← sum_keep R S fun u => ∑ v ∈ T \ univ.map R, adj A u v]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_keep R T fun v => adj A u v]
  exact sum_congr rfl fun v _ => h1 u v

open Classical in
/-- The weight that controls the loss in a rectangle. -/
noncomputable def rectWeight (A : SimpleGraph V) (S T : Finset V) (x : V) : ℝ :=
  (if x ∈ S then ∑ v ∈ T, adj A x v else 0) + if x ∈ T then ∑ u ∈ S, adj A u x else 0

lemma rectWeight_nonneg (A : SimpleGraph V) (S T : Finset V) (x : V) : 0 ≤ rectWeight A S T x := by
  unfold rectWeight
  have h1 : 0 ≤ ∑ v ∈ T, adj A x v := sum_nonneg fun _ _ => adj_nonneg _ _ _
  have h2 : 0 ≤ ∑ u ∈ S, adj A u x := sum_nonneg fun _ _ => adj_nonneg _ _ _
  split_ifs <;> positivity

lemma sum_rectWeight (A : SimpleGraph V) (S T : Finset V) :
    ∑ x, rectWeight A S T x = 2 * edgesIn A S T := by
  classical
  simp only [rectWeight, sum_add_distrib, sum_ite_mem, univ_inter]
  rw [sum_comm (s := T)]
  unfold edgesIn; ring

/-- The number of pairs of a rectangle that are lost by the deletion. -/
lemma edges_loss (R : I ↪ V) (A : SimpleGraph V) (S T : Finset V) :
    0 ≤ edgesIn A S T - edgesIn A (S \ univ.map R) (T \ univ.map R) ∧
      edgesIn A S T - edgesIn A (S \ univ.map R) (T \ univ.map R) ≤ ∑ i, rectWeight A S T (R i) := by
  classical
  set X := univ.map R with hX
  have e1 : edgesIn A (S \ X) (T \ X) =
      ∑ u ∈ S, ∑ v ∈ T, if u ∉ X ∧ v ∉ X then adj A u v else 0 := by
    rw [edgesIn, sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ X
    · simp [hu]
    · rw [ite_eq_left hu, sdiff_eq_filter, sum_filter]
      exact sum_congr rfl fun v _ => by simp [hu]
  have e2 : ∑ i, rectWeight A S T (R i) =
      ∑ u ∈ S, ∑ v ∈ T, ((if u ∈ X then adj A u v else 0) + if v ∈ X then adj A u v else 0) := by
    have h1 : ∑ i, rectWeight A S T (R i) = ∑ x ∈ X, rectWeight A S T x := by rw [hX, sum_map]
    rw [h1]
    simp only [rectWeight, sum_add_distrib, sum_ite_mem]
    congr 1
    · rw [inter_comm, ← sum_ite_mem]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    · rw [sum_comm (s := S), inter_comm, ← sum_ite_mem]
  rw [e1, e2, edgesIn, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    have := adj_nonneg A u v
    split_ifs <;> linarith
  · refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have := adj_nonneg A u v
    split_ifs <;> first | linarith | (exfalso; tauto)

end Delete

/-! ### A failed test survives -/

section Survive

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

lemma edgesIn_le {A : SimpleGraph V} {m : ℝ} (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m) (S T : Finset V) :
    edgesIn A S T ≤ m * √((S.card : ℝ) * T.card) := by
  have h1 : edgesIn A S T ≤ m * S.card := by
    calc edgesIn A S T ≤ ∑ _u ∈ S, m := by
          refine sum_le_sum fun u _ => ?_
          rw [sum_adj]
          exact (Nat.cast_le.2 (card_le_card inter_subset_left)).trans (hA u)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have h2 : edgesIn A S T ≤ m * T.card := by
    calc edgesIn A S T = ∑ v ∈ T, ∑ u ∈ S, adj A v u := by
          rw [edgesIn, sum_comm]
          exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => adj_symm A u v
      _ ≤ ∑ _v ∈ T, m := by
          refine sum_le_sum fun u _ => ?_
          rw [sum_adj]
          exact (Nat.cast_le.2 (card_le_card inter_subset_left)).trans (hA u)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, -⟩
  · simp [edgesIn]
  have hm : 0 ≤ m := (Nat.cast_nonneg _).trans (hA u)
  rcases le_total (S.card : ℝ) T.card with h | h
  · refine h1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hm)
    rw [sq]; gcongr
  · refine h2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) hm)
    rw [sq]; gcongr

/-- If a weight has a small sum, then few sequences have a large weight. -/
lemma few_of_weight {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {x : ℝ} (hx : 0 < x)
    (hN : (0 : ℝ) < Fintype.card V) (h : 4 * (Fintype.card I * ∑ v, w v) ≤ Fintype.card V * x)
    (Q : (I ↪ V) → Prop) [DecidablePred Q] (hQ : ∀ R, Q R → x ≤ ∑ i, w (R i)) :
    ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card (I ↪ V) := by
  classical
  have h1 := sample_markov (I := I) w hw x
  have h2 : ((univ.filter Q).card : ℝ) ≤ (univ.filter fun R : I ↪ V => x ≤ ∑ i, w (R i)).card :=
    Nat.cast_le.2 (card_le_card fun R hR => mem_filter.2 ⟨mem_univ _, hQ R (mem_filter.1 hR).2⟩)
  refine h2.trans ?_
  set m : ℝ := ((univ.filter fun R : I ↪ V => x ≤ ∑ i, w (R i)).card : ℝ)
  have h3 : (Fintype.card V * x) * m ≤ (Fintype.card V * x) * (1 / 4 * Fintype.card (I ↪ V)) := by
    calc _ = (Fintype.card V : ℝ) * (x * m) := by ring
      _ ≤ _ := h1
      _ ≤ (Fintype.card V * x) / 4 * Fintype.card (I ↪ V) := by gcongr; linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The case of an intersection of two rows. -/
lemma inter_survives {A B : SimpleGraph V} {m b : ℝ} (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m)
    (hN : (0 : ℝ) < Fintype.card V) (hm : 4 * (Fintype.card I * (2 + m)) ≤ Fintype.card V)
    (u v : V) (huv : b < ((nbh A u ∩ nbh B v).card : ℝ)) (Q : (I ↪ V) → Prop) [DecidablePred Q]
    (hQ : ∀ R (hu : u ∉ univ.map R) (hv : v ∉ univ.map R), Q R →
      ((nbh (restrOut R A) ⟨u, hu⟩ ∩ nbh (restrOut R B) ⟨v, hv⟩).card : ℝ) ≤ b) :
    ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card (I ↪ V) := by
  classical
  set H := ({u, v} : Finset V) ∪ (nbh A u ∩ nbh B v) with hH
  have hHc : (H.card : ℝ) ≤ 2 + m := by
    have h1 : H.card ≤ 2 + (nbh A u).card :=
      (card_union_le _ _).trans (add_le_add card_le_two (card_le_card inter_subset_left))
    have h2 : (H.card : ℝ) ≤ 2 + (nbh A u).card := by exact_mod_cast h1
    linarith [hA u]
  refine few_of_weight (w := fun x => if x ∈ H then 1 else 0) (fun x => by split_ifs <;> norm_num)
    one_pos hN ?_ Q fun R hR => ?_
  · rw [sum_boole, filter_mem_eq_inter, univ_inter, mul_one]
    refine le_trans ?_ hm
    gcongr
  · by_contra h1
    push Not at h1
    have h2 : ∀ i, R i ∉ H := by
      intro i hi
      have h3 := single_le_sum (f := fun i => if R i ∈ H then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
      simp only [hi, ite_true] at h3
      linarith
    have key : ∀ x ∈ H, x ∉ univ.map R := by
      intro x hx h3
      obtain ⟨i, -, rfl⟩ := mem_map.1 h3
      exact h2 i hx
    have hu := key u (by simp [hH])
    have hv := key v (by simp [hH])
    have h3 := hQ R hu hv hR
    have h4 := inter_restr R A B ⟨u, hu⟩ ⟨v, hv⟩ fun i hi => h2 i (mem_union_right _ hi)
    have h5 : ((nbh A u ∩ nbh B v).card : ℝ) ≤ _ := Nat.cast_le.2 h4
    linarith

/-- The case of a rectangle. -/
lemma rect_survives {k : ℕ} {A : SimpleGraph V} {m b : ℝ} (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m)
    (hb : 0 < b) (hN : (0 : ℝ) < Fintype.card V)
    (hI : 2 * Fintype.card I ≤ Fintype.card V)
    (hm : 32 * (Fintype.card I * m) ≤ Fintype.card V * b)
    (hc : 16 * ((k : ℝ) * Fintype.card I) ≤ √(Fintype.card V) * b) (S T : Finset V)
    (hST : b * √((S.card : ℝ) * T.card) <
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)|)
    (Q : (I ↪ V) → Prop) [DecidablePred Q] (hQ : ∀ R, Q R →
      |edgesIn (restrOut R A) (keep R S) (keep R T) -
        k / Fintype.card (Out R) * ((keep R S).card * (keep R T).card)| ≤
          b / 2 * √(((keep R S).card : ℝ) * (keep R T).card)) :
    ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card (I ↪ V) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [edgesIn] at hST
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [edgesIn] at hST
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
  have hsN : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have htN : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set s : ℝ := (S.card : ℝ) with hs
  set t : ℝ := (T.card : ℝ) with ht
  set h : ℝ := (Fintype.card I : ℝ) with hh
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  set r := √(s * t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r * r = s * t := Real.mul_self_sqrt (by positivity)
  have hq0 : 0 < √N := Real.sqrt_pos.2 hN
  have hqq : √N * √N = N := Real.mul_self_sqrt hN.le
  have hsr : s ≤ √N * r := by
    rw [hr, ← Real.sqrt_mul hN.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc s ^ 2 = s * s * 1 := by ring
      _ ≤ N * s * t := by gcongr
      _ = _ := by ring
  have htr : t ≤ √N * r := by
    rw [hr, ← Real.sqrt_mul hN.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc t ^ 2 = t * 1 * t := by ring
      _ ≤ N * s * t := by gcongr
      _ = _ := by ring
  have hrN : r ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨hN.le, ?_⟩
    rw [sq]; gcongr
  refine few_of_weight (w := rectWeight A S T) (rectWeight_nonneg A S T)
    (x := b / 4 * r) (by positivity) hN ?_ Q fun R hR => ?_
  · rw [sum_rectWeight]
    have h1 := edgesIn_le hA S T
    calc 4 * (h * (2 * edgesIn A S T)) ≤ 4 * (h * (2 * (m * r))) := by gcongr
      _ = 32 * (h * m) * r / 4 := by ring
      _ ≤ N * b * r / 4 := by gcongr
      _ = _ := by ring
  · by_contra h1
    push Not at h1
    obtain ⟨h2, h3⟩ := edges_loss R A S T
    have h4 := hQ R hR
    rw [edgesIn_keep, card_keep, card_keep] at h4
    set X := univ.map R with hX
    have hXc : X.card = Fintype.card I := by rw [hX, card_map, card_univ]
    have hcardO : (Fintype.card (Out R) : ℝ) = N - h := by
      have : (Fintype.card (Out R) : ℝ) + h = N := by rw [hh, hNd]; exact_mod_cast card_out R
      linarith
    rw [hcardO] at h4
    set s₁ : ℝ := ((S \ X).card : ℝ) with hs₁
    set t₁ : ℝ := ((T \ X).card : ℝ) with ht₁
    have a1 : s₁ ≤ s := Nat.cast_le.2 (card_le_card sdiff_subset)
    have a2 : t₁ ≤ t := Nat.cast_le.2 (card_le_card sdiff_subset)
    have a3 : s ≤ s₁ + h := by
      have : S.card ≤ (S \ X).card + Fintype.card I := by
        rw [← hXc]; have := le_card_sdiff X S; omega
      rw [hs, hs₁, hh]; exact_mod_cast this
    have a4 : t ≤ t₁ + h := by
      have : T.card ≤ (T \ X).card + Fintype.card I := by
        rw [← hXc]; have := le_card_sdiff X T; omega
      rw [ht, ht₁, hh]; exact_mod_cast this
    have a5 : 0 ≤ s₁ := Nat.cast_nonneg _
    have a6 : 0 ≤ t₁ := Nat.cast_nonneg _
    have hI' : 2 * h ≤ N := by rw [hh, hNd]; exact_mod_cast hI
    have hNh : N / 2 ≤ N - h := by linarith
    have hNh0 : 0 < N - h := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    -- the change of the centring term
    have b1 : |k / N * (s * t) - k / (N - h) * (s₁ * t₁)| ≤ b / 4 * r := by
      have c1 : 0 ≤ s * t - s₁ * t₁ := sub_nonneg.2 (by gcongr)
      have c2 : s * t - s₁ * t₁ ≤ h * t + s * h := by nlinarith
      have c3 : k / (N - h) - k / N = k * h / (N * (N - h)) := by field_simp; ring
      have c4 : 0 ≤ k * h / (N * (N - h)) := by positivity
      have c5 : k * h / (N * (N - h)) * (s₁ * t₁) ≤ 2 * (k * h / N) * r := by
        have c5' : s₁ * t₁ ≤ N * r := by
          calc s₁ * t₁ ≤ s * t := by gcongr
            _ = r * r := hrr.symm
            _ ≤ N * r := by gcongr
        calc _ ≤ k * h / (N * (N / 2)) * (N * r) :=
              mul_le_mul (by gcongr) c5' (by positivity) (by positivity)
          _ = _ := by field_simp
      have c6 : k / N * (s * t - s₁ * t₁) ≤ 2 * (k * h / √N) * r := by
        calc _ ≤ k / N * (h * (√N * r) + (√N * r) * h) := by
              gcongr
              exact c2.trans (by gcongr)
          _ = 2 * (k * h / N * √N) * r := by ring
          _ = 2 * (k * h / √N) * r := by
              congr 2
              rw [div_mul_eq_mul_div, div_eq_div_iff hN.ne' hq0.ne', mul_assoc, hqq]
      have c7 : k * h / N ≤ k * h / √N := by
        have hN1 : 1 ≤ N := hs1.trans hsN
        have : √N ≤ N := by
          calc √N = √N * 1 := (mul_one _).symm
            _ ≤ √N * √N := by gcongr; exact Real.one_le_sqrt.2 hN1
            _ = N := hqq
        gcongr
      have c8 : k * h / √N ≤ b / 16 := by
        rw [div_le_iff₀ hq0]; linarith
      have e : k / N * (s * t) - k / (N - h) * (s₁ * t₁) =
          k / N * (s * t - s₁ * t₁) - k * h / (N * (N - h)) * (s₁ * t₁) := by rw [← c3]; ring
      have c9 : 0 ≤ k / N * (s * t - s₁ * t₁) := by positivity
      have c10 : 0 ≤ k * h / (N * (N - h)) * (s₁ * t₁) := by positivity
      have c11 : 2 * (k * h / √N) * r ≤ 2 * (b / 16) * r := by gcongr
      have c12 : 2 * (k * h / N) * r ≤ 2 * (b / 16) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c7.trans c8) two_pos.le) hr0.le
      have c13 : 0 ≤ b * r := by positivity
      rw [e, abs_le]
      constructor <;> linarith
    have b2 : b / 2 * √(s₁ * t₁) ≤ b / 2 * r :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) (by positivity)
    have b3 := abs_le.1 (h4.trans b2)
    have b4 := abs_le.1 b1
    refine absurd hST (not_lt.2 ?_)
    rw [abs_le]
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]

end Survive

/-- **A failed test survives the deletion.** Let `k ≍ N^κ`, and let `A` have degrees at most `2 k`. If a
test (7.4) with the multiplier `a` fails for `A`, then for all but a quarter of the sequences of `3 k`
points a test with the multiplier `a / 2` fails for the restriction of `A`. -/
theorem failed_test_survives {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F A : SimpleGraph V), Range κ c k (Fintype.card V) →
      (∀ v, ((nbh A v).card : ℝ) ≤ 2 * k) → ¬Tests k a (nbh F) A →
      ∀ Q : ((Fin 3 × Fin k) ↪ V) → Prop, [DecidablePred Q] →
      (∀ R, Q R → Tests k (a / 2) (nbh (restrOut R F)) (restrOut R A)) →
      ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card ((Fin 3 × Fin k) ↪ V) := by
  obtain ⟨N₀, h⟩ := Range.scale hκ hκ1 hc (max 192 (192 / a))
  refine ⟨N₀, ?_⟩
  intro V _ _ hN k F A hR hA hT Q _ hQ
  obtain ⟨hs, hT0⟩ := h k _ hN hR
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  simp only [max_le_iff] at hT0
  obtain ⟨g1, g2⟩ := hT0
  have hNp := hs.N_pos
  have hk1 := hs.one_le_k
  have h1t := hs.one_le
  have ht0 := hs.pos
  rw [div_le_iff₀ ha] at g2
  have hI : (Fintype.card (Fin 3 × Fin k) : ℝ) = 3 * k := by simp
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have htk : t ^ 20 = k := hs.pow
  have hkk : (k : ℝ) * k * t ^ 60 ≤ N := by
    refine le_trans (le_of_eq ?_) hs.lo
    rw [← htk]; ring
  have hkk1 : (k : ℝ) * k * t ≤ N := by
    refine le_trans ?_ hkk
    gcongr
    exact le_self_pow₀ h1t (by norm_num)
  have hsq : (k : ℝ) * k * t ≤ √N := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (le_of_eq ?_) (le_trans (pow_le_pow_right₀ h1t (show 82 ≤ 100 by norm_num)) hs.lo)
    rw [← htk]; ring
  have ha9 : a ≤ a * (k : ℝ) ^ (9 / 10 : ℝ) := by
    rw [hs.rpow_rect]; exact le_mul_of_one_le_right ha.le (one_le_pow₀ h1t)
  by_cases h1 : ∀ S T : Finset V, |edgesIn A S T - k / Fintype.card V * (S.card * T.card)| ≤
      a * (k : ℝ) ^ (9 / 10 : ℝ) * √(S.card * T.card)
  · by_cases h2 : ∀ u v, u ≠ v → ((nbh A u ∩ nbh A v).card : ℝ) ≤ a * (k : ℝ) ^ (7 / 10 : ℝ)
    · have h3 : ¬∀ u i, ((nbh A u ∩ nbh F i).card : ℝ) ≤ a * (k : ℝ) ^ (7 / 10 : ℝ) :=
        fun h3 => hT ⟨h1, h2, h3⟩
      push Not at h3
      obtain ⟨u, v, h4⟩ := h3
      refine inter_survives hA hNp ?_ u v h4 Q fun R hu hv hR' => ?_
      · rw [hI]; nlinarith
      · refine ((hQ R hR').fixed ⟨u, hu⟩ ⟨v, hv⟩).trans ?_
        gcongr; linarith
    · push Not at h2
      obtain ⟨u, v, huv, h4⟩ := h2
      refine inter_survives hA hNp ?_ u v h4 Q fun R hu hv hR' => ?_
      · rw [hI]; nlinarith
      · refine ((hQ R hR').rows ⟨u, hu⟩ ⟨v, hv⟩ fun h5 => huv (congrArg Subtype.val h5)).trans ?_
        gcongr; linarith
  · push Not at h1
    obtain ⟨S, T, h2⟩ := h1
    refine rect_survives (k := k) hA (by positivity) hNp ?_ ?_ ?_ S T h2 Q
      fun R hR' => ?_
    · have h3 : (2 : ℝ) * Fintype.card (Fin 3 × Fin k) ≤ N := by rw [hI]; nlinarith
      rw [hNd] at h3
      exact_mod_cast h3
    · rw [hI]
      calc 32 * (3 * (k : ℝ) * (2 * k)) = (k * k) * 192 := by ring
        _ ≤ (k * k) * (t * a) := by gcongr
        _ = (k * k * t) * a := by ring
        _ ≤ N * (a * (k : ℝ) ^ (9 / 10 : ℝ)) := by gcongr
    · rw [hI]
      calc 16 * ((k : ℝ) * (3 * k)) ≤ (k * k) * 192 := by nlinarith
        _ ≤ (k * k) * (t * a) := by gcongr
        _ = (k * k * t) * a := by ring
        _ ≤ √N * (a * (k : ℝ) ^ (9 / 10 : ℝ)) := by gcongr
    · refine ((hQ R hR').rect (keep R S) (keep R T)).trans (le_of_eq ?_)
      ring

/-! ### The interface to Lemmas 7.9 and 7.10 -/

/-- A sequence of `3 k` distinct points, in three groups of `k`. -/
abbrev Seq (V : Type) (k : ℕ) : Type := (Fin 3 × Fin k) ↪ V

/-- **The record of Lemma 7.9** for one sequence `R`. The packings in `Ω(F, d)` that are admissible and
good with `R` correspond bijectively to a pattern `π`, good data `(A', T_1, T_2, T_3, 𝒫')` on `V \ R`
with the degree lists `D π`, and a colouring of each `T_i`. Here `A'` is the restriction of the free
leave. -/
structure DeletionAt {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (c : ℝ) (F : SimpleGraph V)
    (d : V → ℕ) (R : Seq V k) (good : Finset (Finset V) → Prop) where
  /-- the patterns with the sequence `R` -/
  Pat : Type
  finitePat : Finite Pat
  /-- the degree lists of `A'` (index `none`) and of `T_i` (index `some i`) -/
  D : Pat → Option (Fin 3) → Out R → ℕ
  /-- the colourings of a graph `T_i` -/
  Col : Pat → Fin 3 → SimpleGraph (Out R) → Type
  finiteCol : ∀ π i G, Finite (Col π i G)
  /-- the normalization of the number of colourings -/
  norm : Pat → Fin 3 → ℝ
  norm_pos : ∀ π i, 0 < norm π i
  /-- the bijection -/
  equiv : {P // P ∈ host F d ∧ good P} ≃
    Σ π, Σ z : GroupData k (restrOut R F) (D π), ∀ i, Col π i (z.1.1 (some i))
  leave : ∀ P, (equiv P).2.1.1.1 none = restrOut R (freeLeave F P.1)
  deg : ∀ π j v, |(D π j v : ℝ) - k| ≤ c

/-- The normalized number `f_i` of colourings. -/
noncomputable def DeletionAt.f {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {c : ℝ}
    {F : SimpleGraph V} {d : V → ℕ} {R : Seq V k} {good : Finset (Finset V) → Prop}
    (S : DeletionAt k c F d R good) (π : S.Pat) (i : Fin 3) (G : SimpleGraph (Out R)) : ℝ :=
  Nat.card (S.Col π i G) / S.norm π i

/-- The records of Lemma 7.9 for all sequences `R`, for one notion of admissible and good pairs. -/
structure DeletionScheme {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (c : ℝ) (F : SimpleGraph V)
    (d : V → ℕ) where
  /-- `(𝒫, R)` is admissible and good -/
  good : Finset (Finset V) → Seq V k → Prop
  deletion : ∀ R, DeletionAt k c F d R fun P => good P R

namespace DeletionScheme

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {c : ℝ} {F : SimpleGraph V} {d : V → ℕ}

open Classical in
/-- **The conclusion of Lemma 7.10:** for every packing in `Ω(F, d)`, all but a proportion `η` of the
sequences are admissible and good. -/
def Samples (S : DeletionScheme k c F d) (η : ℝ) : Prop :=
  ∀ P ∈ host F d, (1 - η) * Fintype.card (Seq V k) ≤ ((univ.filter fun R => S.good P R).card : ℝ)

/-- **The conclusion of Proposition 5.7** for the classes that occur in the deletion, for all patterns
for which good data exist. -/
def Moments (S : DeletionScheme k c F d) (δ : ℝ) : Prop :=
  ∀ R (π : (S.deletion R).Pat), Nonempty (GroupData k (restrOut R F) ((S.deletion R).D π)) →
    PairMoments (restrOut R F) ((S.deletion R).D π) ((S.deletion R).f π) δ

end DeletionScheme

/-- The additional assumption of Theorem 7.1: `deg_F` and `d` are constant outside `O(k²)` points. -/
def NearConstant {V : Type} [Fintype V] (c : ℝ) (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) : Prop :=
  ∃ f₀ d₀ : ℕ, ∃ X : Finset V, (X.card : ℝ) ≤ c * k ^ 2 ∧ ∀ v ∉ X, forbDeg F v = f₀ ∧ d v = d₀

/-- **The inputs of the second stage of Section 7**, uniformly in `F` and `d`: Lemma 7.9 (the scheme),
Lemma 7.10 (`Samples`) and Proposition 5.7 (`Moments`). -/
def HostInputs (κ : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∃ c' : ℝ, 1 ≤ c' ∧ ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      NearConstant c k F d → (host F d).Nonempty →
      ∃ S : DeletionScheme k c' F d, S.Samples η ∧ S.Moments δ

/-! ### Returning to the original packing -/

/-- After the deletion of `3 k` points we are still in the range `k ≍ N^κ`. -/
lemma Range.delete {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc : 0 ≤ c) {k N N' : ℕ} (h : Range κ c k N)
    (h1 : N' ≤ N) (h2 : N ≤ 2 * N') : Range κ (2 * c) k N' := by
  have h1' : (N' : ℝ) ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) ≤ 2 * N' := by exact_mod_cast h2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  constructor
  · calc (N' : ℝ) ^ κ ≤ (N : ℝ) ^ κ := by gcongr
      _ ≤ c * k := h.lo
      _ ≤ _ := by nlinarith [mul_nonneg hc hk]
  · calc (k : ℝ) ≤ c * (N : ℝ) ^ κ := h.hi
      _ ≤ c * (2 * N' : ℝ) ^ κ := by gcongr
      _ = c * ((2 : ℝ) ^ κ * (N' : ℝ) ^ κ) := by rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ c * ((2 : ℝ) ^ (1 : ℝ) * (N' : ℝ) ^ κ) := by
          gcongr
          norm_num
      _ = _ := by rw [Real.rpow_one]; ring

section Joint

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {c : ℝ} {F : SimpleGraph V} {d : V → ℕ}
  {R : Seq V k} {good : Finset (Finset V) → Prop}

/-- The number of good packings with an event that is determined by `A'`, in terms of the data. -/
lemma card_deletion (S : DeletionAt k c F d R good) [Fintype S.Pat]
    (E : SimpleGraph (Out R) → Prop) [DecidablePred E]
    [DecidablePred fun P => good P ∧ E (restrOut R (freeLeave F P))] :
    (((host F d).filter fun P => good P ∧ E (restrOut R (freeLeave F P))).card : ℝ) =
      ∑ π, (∏ i, S.norm π i) * ∑ z : GroupData k (restrOut R F) (S.D π),
        if E (z.1.1 none) then tripleF (S.f π) z else 0 := by
  classical
  have hfc := S.finiteCol
  let _ : ∀ π i G, Fintype (S.Col π i G) := fun π i G => Fintype.ofFinite _
  have h1 : ((host F d).filter fun P => good P ∧ E (restrOut R (freeLeave F P))).card =
      ∑ P : {P // P ∈ host F d ∧ good P}, if E (restrOut R (freeLeave F P.1)) then 1 else 0 := by
    rw [← card_filter]
    symm
    refine card_bij (fun P _ => P.1) (fun P hP => ?_) (fun P _ P' _ h => Subtype.ext h) fun P hP => ?_
    · exact mem_filter.2 ⟨P.2.1, P.2.2, (mem_filter.1 hP).2⟩
    · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hP
      exact ⟨⟨P, h2, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
  have h2 : (∑ P : {P // P ∈ host F d ∧ good P}, if E (restrOut R (freeLeave F P.1)) then 1 else 0) =
      ∑ q : Σ π, Σ z : GroupData k (restrOut R F) (S.D π), ∀ i, S.Col π i (z.1.1 (some i)),
        if E (q.2.1.1.1 none) then 1 else 0 :=
    Fintype.sum_equiv S.equiv _ _ fun P => by rw [S.leave P]
  rw [h1, h2, Fintype.sum_sigma]
  push_cast
  refine sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change (∑ _y : (∀ i, S.Col π i (z.1.1 (some i))), if E (z.1.1 none) then (1 : ℝ) else 0) = _
  rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul]
  have h3 : ∀ i, (Fintype.card (S.Col π i (z.1.1 (some i))) : ℝ) =
      S.norm π i * S.f π i (z.1.1 (some i)) := by
    intro i
    rw [DeletionAt.f, mul_div_cancel₀ _ (S.norm_pos π i).ne', Nat.card_eq_fintype_card]
  split_ifs
  · rw [mul_one, Nat.cast_prod, prod_congr rfl fun i _ => h3 i, prod_mul_distrib, tripleF,
      Fin.prod_univ_three (f := fun i => S.f π i (z.1.1 (some i)))]
  · simp

end Joint

open Classical in
/-- **The estimate (7.16)** for one sequence `R`: among the packings that are admissible and good with
`R`, those for which the restriction of the free leave fails the tests with the multiplier `a` are
rare. -/
theorem joint_rare {κ c c' a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hc : 1 ≤ c) (hc' : 1 ≤ c')
    (ha : 0 < a) (K : ℕ) : ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) →
      Setting c k F d → ∀ S : DeletionScheme k c' F d, S.Moments δ → ∀ R : Seq V k,
      (((host F d).filter fun P => S.good P R ∧
          ¬Tests k a (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ * (host F d).card := by
  set e := 2 * c + c' with he
  have he1 : 1 ≤ e := by linarith
  have hge := le_groupConst he1
  obtain ⟨δ, N₁, hδ, h1⟩ := lemma_7_11_i hκ hκ1 he1 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N₂, h2⟩ := lemma_7_11_ii hκ hκ1 he1 (K + 1)
  obtain ⟨N₃, h3⟩ := lemma_7_7 hκ hκ1 (he1.trans hge) ha (8 * (K + 1 + 1))
  obtain ⟨N₄, hN₄, h4⟩ := Range.small hκ hκ1 hc 1 6 one_pos
  refine ⟨min δ 1, 2 * max N₁ (max N₂ (max N₃ (max N₄ (2 ^ (K + 1))))), lt_min hδ one_pos, ?_⟩
  intro V _ _ hN k F d hR hS S hM R
  obtain ⟨-, hk1, hsm, -⟩ := h4 k _ (by omega) hR
  have hNp : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have h6k : 6 * k ≤ Fintype.card V := by
    rw [← mul_div_assoc, div_le_one hNp] at hsm
    exact_mod_cast hsm
  have hout := card_out R
  have hI : Fintype.card (Fin 3 × Fin k) = 3 * k := by simp
  rw [hI] at hout
  have hhalf : Fintype.card V ≤ 2 * Fintype.card (Out R) := by omega
  have hle : Fintype.card (Out R) ≤ Fintype.card V := by omega
  set N' := Fintype.card (Out R) with hN'
  have n1 : N₁ ≤ N' := by omega
  have n2 : N₂ ≤ N' := by omega
  have n3 : N₃ ≤ N' := by omega
  have n5 : 2 ^ (K + 1) ≤ N' := by omega
  have hR' : Range κ e k N' := (hR.delete hκ (by linarith) (by linarith) hle hhalf).mono (by linarith)
  set S' := S.deletion R with hS'
  have hfp := S'.finitePat
  let _ : Fintype S'.Pat := Fintype.ofFinite _
  have hP : ∀ π, Param e k (restrOut R F) (S'.D π) := fun π =>
    ⟨fun v => ((Nat.cast_le.2 (forbDeg_restr R F v)).trans (hS.forb v)).trans (by gcongr; linarith),
      fun j v => (S'.deg π j v).trans (by linarith)⟩
  have hf : ∀ π i G, 0 ≤ S'.f π i G := fun π i G => by
    unfold DeletionAt.f
    exact div_nonneg (Nat.cast_nonneg _) (S'.norm_pos π i).le
  set E : SimpleGraph (Out R) → Prop := fun A => ¬Tests k a (nbh (restrOut R F)) A with hE
  have hN'0 : (0 : ℝ) < N' := by
    have : 0 < N' := by omega
    exact_mod_cast this
  -- the estimate for one pattern
  have key : ∀ π, (∏ i, S'.norm π i) * ∑ z : GroupData k (restrOut R F) (S'.D π),
      (if E (z.1.1 none) then tripleF (S'.f π) z else 0) ≤ 2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
        ((∏ i, S'.norm π i) * ∑ z : GroupData k (restrOut R F) (S'.D π),
          if (fun _ => True : SimpleGraph (Out R) → Prop) (z.1.1 none) then tripleF (S'.f π) z
            else 0) := by
    intro π
    have hn : 0 ≤ ∏ i, S'.norm π i := prod_nonneg fun i _ => (S'.norm_pos π i).le
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hn
    simp only [ite_true]
    rcases isEmpty_or_nonempty (GroupData k (restrOut R F) (S'.D π)) with h0 | h0
    · simp
    have hm := hM R π h0
    have g1 := (abs_le.1 (h1 n1 k _ _ (S'.f π) hR' (hP π) (hf π) (hm.mono (min_le_left _ _)) h0)).1
    have g2 := h2 n2 k _ _ (S'.f π) hR' (hP π) (hf π) (hm.mono (min_le_right _ _)) h0 E
      fun H hH1 hH2 => by
        refine (uProb_mono fun A hA h5 => hA ?_).trans (h3 n3 k H (S'.D π none) (hR'.mono hge)
          ⟨hH2, fun v => ((hP π).deg none v).trans hge⟩)
        refine ⟨h5.tests.rect, h5.tests.rows, fun u v => le_trans ?_ (h5.tests.fixed u v)⟩
        refine Nat.cast_le.2 (card_le_card (inter_subset_inter_left fun w hw => ?_))
        exact mem_nbh.2 (hH1 (mem_nbh.1 hw))
    have hc0 : (0 : ℝ) < Fintype.card (GroupData k (restrOut R F) (S'.D π)) := by
      exact_mod_cast Fintype.card_pos
    unfold uExp at g1 g2
    rw [div_le_iff₀ hc0] at g2
    have g3 : (1 : ℝ) / 2 * Fintype.card (GroupData k (restrOut R F) (S'.D π)) ≤
        ∑ z : GroupData k (restrOut R F) (S'.D π), tripleF (S'.f π) z := by
      rw [← le_div_iff₀ hc0]; linarith
    refine g2.trans ?_
    have g4 : 0 ≤ 2 * ((N' : ℝ) ^ (K + 1))⁻¹ := by positivity
    calc _ = 2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
          (1 / 2 * Fintype.card (GroupData k (restrOut R F) (S'.D π))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 g4
  have hsum : (((host F d).filter fun P => S.good P R ∧ E (restrOut R (freeLeave F P))).card : ℝ) ≤
      2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
        ((host F d).filter fun P => S.good P R ∧ (fun _ => True : SimpleGraph (Out R) → Prop)
          (restrOut R (freeLeave F P))).card := by
    rw [card_deletion S' E, card_deletion S' fun _ => True, mul_sum]
    exact sum_le_sum fun π _ => key π
  refine hsum.trans ?_
  have h6 : (((host F d).filter fun P => S.good P R ∧ (fun _ => True : SimpleGraph (Out R) → Prop)
      (restrOut R (freeLeave F P))).card : ℝ) ≤ (host F d).card := Nat.cast_le.2 (card_filter_le _ _)
  have h7 : 2 * ((N' : ℝ) ^ (K + 1))⁻¹ ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ := by
    have h8 : (Fintype.card V : ℝ) ≤ 2 * N' := by exact_mod_cast hhalf
    have h9 : (2 : ℝ) ^ (K + 1) ≤ N' := by exact_mod_cast n5
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card V : ℝ) ^ K ≤ 2 * (2 * N') ^ K := by gcongr
      _ = 2 ^ (K + 1) * (N' : ℝ) ^ K := by rw [mul_pow]; ring
      _ ≤ N' * (N' : ℝ) ^ K := by gcongr
      _ = _ := by ring
  gcongr

/-- **Proposition 7.8.** Let `F, d` be as in Theorem 7.1 and `Ω(F, d) ≠ ∅`. For every fixed `a > 0` and
every `K`, for `N ≥ N₀`, the free leave of all but a proportion `N^{-K}` of the packings in `Ω(F, d)` is
in `𝒢_a(F)`. -/
theorem proposition_7_8 {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hin : HostInputs κ) (hc : 1 ≤ c)
    (ha : 0 < a) (K : ℕ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      NearConstant c k F d →
      ((host F d).card : ℝ) - Z k a F d ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ * (host F d).card := by
  classical
  obtain ⟨c', hc', hin⟩ := hin c hc
  obtain ⟨δ, N₁, hδ, h1⟩ := joint_rare (a := a / 2) hκ hκ1 hc hc' (by positivity) (K + 1)
  obtain ⟨N₂, h2⟩ := hin (1 / 4) δ (by norm_num) hδ
  obtain ⟨N₃, h3⟩ := failed_test_survives hκ hκ1 hc ha
  obtain ⟨N₄, hN₄, h4⟩ := Range.small hκ hκ1 hc c 6 one_pos
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro V _ _ hN k F d hR hS hnc
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4⟩ := hN
  rcases (host F d).eq_empty_or_nonempty with h0 | hne
  · have h5 : Z k a F d = 0 := by
      rw [Z, card_eq_zero, ← subset_empty, ← h0]; exact goodHost_subset
    rw [h0, h5]; simp
  obtain ⟨S, hsamp, hmom⟩ := h2 n2 k F d hR hS hnc hne
  obtain ⟨hck, hk1, hsm, -⟩ := h4 k _ n4 hR
  have hN2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN₄.trans n4
  have hNp : (0 : ℝ) < Fintype.card V := by linarith
  set B := (host F d).filter fun P => ¬Tests k a (nbh F) (freeLeave F P) with hB
  have hBc : (B.card : ℝ) = (host F d).card - Z k a F d := by
    have h5 := card_filter_add_card_filter_not (s := host F d)
      (fun P => Tests k a (nbh F) (freeLeave F P))
    have h6 : Z k a F d = ((host F d).filter fun P => Tests k a (nbh F) (freeLeave F P)).card := by
      rw [Z]; congr 1
      ext P
      rw [mem_goodHost, mem_filter]
    rw [← h6] at h5
    have h7 : (Z k a F d : ℝ) + B.card = (host F d).card := by exact_mod_cast h5
    linarith
  rw [← hBc]
  set M : ℝ := (Fintype.card (Seq V k) : ℝ) with hM
  have hM0 : 0 < M := by
    have h5 : Nonempty (Seq V k) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [← mul_div_assoc, div_le_one hNp] at hsm
      have h6 : 6 * k ≤ Fintype.card V := by exact_mod_cast hsm
      have h7 : Fintype.card (Fin 3 × Fin k) = 3 * k := by simp
      omega
    rw [hM]; exact_mod_cast Fintype.card_pos
  -- every bad packing has many sequences
  have hlow : ∀ P ∈ B, 1 / 2 * M ≤ ((univ.filter fun R : Seq V k => S.good P R ∧
      ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) := by
    intro P hP
    obtain ⟨h5, h6⟩ := mem_filter.1 hP
    have h7 := hsamp P h5
    have h8 := h3 n3 k F (freeLeave F P) hR (fun v => by
      rw [card_nbh_free h5]
      linarith [(abs_le.1 (hS.deg v)).2]) h6
      (fun R => Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))) fun R h => h
    have h9 : (univ.filter fun R : Seq V k => S.good P R).card ≤
        (univ.filter fun R : Seq V k => S.good P R ∧
          ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card +
        (univ.filter fun R : Seq V k =>
          Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card := by
      refine (card_le_card fun R hR => ?_).trans (card_union_le _ _)
      have h10 := (mem_filter.1 hR).2
      by_cases h11 : Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))
      exacts [mem_union_right _ (mem_filter.2 ⟨mem_univ _, h11⟩),
        mem_union_left _ (mem_filter.2 ⟨mem_univ _, h10, h11⟩)]
    have h10 : ((univ.filter fun R : Seq V k => S.good P R).card : ℝ) ≤
        ((univ.filter fun R : Seq V k => S.good P R ∧
          ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) +
        ((univ.filter fun R : Seq V k =>
          Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) := by
      exact_mod_cast h9
    have h11 : (1 - 1 / 4) * M ≤ ((univ.filter fun R : Seq V k => S.good P R).card : ℝ) := by
      refine h7.trans (le_of_eq ?_)
      congr!
    linarith
  -- double counting
  have hdc : ∑ P ∈ B, ((univ.filter fun R : Seq V k => S.good P R ∧
      ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) ≤
      ∑ R : Seq V k, (((host F d).filter fun P => S.good P R ∧
        ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [sum_comm]
    refine sum_le_sum fun R _ => ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hup : ∑ R : Seq V k, (((host F d).filter fun P => S.good P R ∧
      ¬Tests k (a / 2) (nbh (restrOut R F)) (restrOut R (freeLeave F P))).card : ℝ) ≤
      M * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (host F d).card) := by
    refine (sum_le_sum fun R _ => (le_of_eq (by congr!)).trans
      (h1 n1 k F d hR hS S hmom R)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h5 : (B.card : ℝ) * (1 / 2 * M) ≤ M * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (host F d).card) := by
    refine le_trans (le_trans (le_of_eq ?_) (sum_le_sum hlow)) (hdc.trans hup)
    rw [sum_const, nsmul_eq_mul]
  have h6 : (B.card : ℝ) ≤ 2 * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (host F d).card) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 / 2 * M by positivity)
    linarith
  refine h6.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one hNp]; exact hN2

/-! ### Theorem 7.1 -/

/-- **The statement of Theorem 7.1** for a given exponent `κ`: if `deg_F` and `d` are constant outside
`O(k²)` points and `Ω(F, d) ≠ ∅`, then under the uniform law on `Ω(F, d)` every prescription of bounded
size satisfies `ℙ(𝒮) = (1 + O(k / N)) M(𝒮)`. For incompatible prescriptions both sides are `0`. -/
def HostLaw (κ : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∀ B : ℕ, ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      NearConstant c k F d → (host F d).Nonempty → ∀ S : Prescription V, S.size ≤ B →
        |prob F (host F d) S - mainTerm F d S| ≤ C * (k / Fintype.card V) * mainTerm F d S

/-- The laws on a family and on a large subfamily are close. -/
lemma prob_sub_le {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    {𝒬 𝒬' : Finset (Finset (Finset V))} (hsub : 𝒬' ⊆ 𝒬) (hne : 𝒬'.Nonempty) (S : Prescription V) :
    |prob F 𝒬 S - prob F 𝒬' S| ≤ ((𝒬.card : ℝ) - 𝒬'.card) / 𝒬.card := by
  classical
  have h1 : (0 : ℝ) < 𝒬'.card := by exact_mod_cast hne.card_pos
  have h2 : (𝒬'.card : ℝ) ≤ 𝒬.card := Nat.cast_le.2 (card_le_card hsub)
  have h3 : (0 : ℝ) < 𝒬.card := h1.trans_le h2
  have e1 := card_holds F 𝒬 S
  have e2 := card_holds F 𝒬' S
  set x : ℝ := ((𝒬'.filter fun P => Holds F P S).card : ℝ) with hx
  set y : ℝ := ((𝒬.filter fun P => Holds F P S).card : ℝ) with hy
  have h4 : x ≤ y := Nat.cast_le.2 (card_le_card (filter_subset_filter _ hsub))
  have h5 : y ≤ x + (𝒬.card - 𝒬'.card) := by
    have h6 : (𝒬.filter fun P => Holds F P S).card ≤
        (𝒬'.filter fun P => Holds F P S).card + (𝒬 \ 𝒬').card := by
      refine (card_le_card fun P hP => ?_).trans (card_union_le _ _)
      obtain ⟨h7, h8⟩ := mem_filter.1 hP
      by_cases h9 : P ∈ 𝒬'
      exacts [mem_union_left _ (mem_filter.2 ⟨h9, h8⟩), mem_union_right _ (mem_sdiff.2 ⟨h7, h9⟩)]
    have h7 : ((𝒬 \ 𝒬').card : ℝ) + 𝒬'.card = 𝒬.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    have h8 : y ≤ x + (𝒬 \ 𝒬').card := by rw [hx, hy]; exact_mod_cast h6
    linarith
  have h6 : x ≤ 𝒬'.card := Nat.cast_le.2 (card_filter_le _ _)
  have h7 : 0 ≤ x := Nat.cast_nonneg _
  set p := prob F 𝒬 S
  set q := prob F 𝒬' S
  set m : ℝ := (𝒬.card : ℝ)
  set n : ℝ := (𝒬'.card : ℝ)
  have hq0 : 0 ≤ q := prob_nonneg _ _ _
  have hq1 : q ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ h1
    rw [← e2, one_mul]; exact h6
  have h8 : (p - q) * m = y - x - q * (m - n) := by rw [e1, e2]; ring
  have h9 : 0 ≤ m - n := by linarith
  rw [le_div_iff₀ h3, ← abs_of_pos h3, ← abs_mul, abs_of_pos h3, h8, abs_le]
  constructor <;> nlinarith

/-- **Theorem 7.1** (fixed-host local law). Let `0 < κ ≤ 1/200` and `k ≍ N^κ`. Assume (7.1), and suppose
that `deg_F` and `d` are constant outside `O(k²)` points. If `Ω(F, d) ≠ ∅`, then under the uniform law on
all of `Ω(F, d)` every prescription of bounded size satisfies `ℙ(𝒮) = (1 + O(k / N)) M(𝒮)`. -/
theorem theorem_7_1 {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (hin : HostInputs κ) : HostLaw κ := by
  intro c hc B
  obtain ⟨C₁, N₁, h1⟩ := proposition_7_4 hκ hκ1 hc one_pos B
  obtain ⟨N₂, h2⟩ := proposition_7_8 hκ hκ1 hin hc one_pos (B + 1)
  obtain ⟨N₃, hN₃, h3⟩ := Range.small hκ hκ1 hc (4 * c + 2 * B + 2) 1 one_pos
  refine ⟨|C₁| + 4 ^ B, max N₁ (max N₂ N₃), by positivity, ?_⟩
  intro V _ _ hN k F d hR hS hnc hne S hSB
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  obtain ⟨hk, hk1, -, -⟩ := h3 k _ n3 hR
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hN2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN₃.trans n3
  have hNp : (0 : ℝ) < Fintype.card V := by linarith
  by_cases hcomp : Compatible F S
  swap
  · rw [prob_of_not_compatible (Subset.refl _) hcomp, mainTerm_of_not_compatible hcomp]; simp
  have hc0 : (0 : ℝ) < (host F d).card := by exact_mod_cast hne.card_pos
  have h4 := h2 n2 k F d hR hS hnc
  have hZ : 0 < Z k 1 F d := by
    have h5 : ((Fintype.card V : ℝ) ^ (B + 1))⁻¹ ≤ 2⁻¹ :=
      inv_anti₀ two_pos (hN2.trans (le_self_pow₀ (by linarith) (by omega)))
    have h6 : ((Fintype.card V : ℝ) ^ (B + 1))⁻¹ * (host F d).card ≤ 2⁻¹ * (host F d).card := by
      gcongr
    have h7 : (0 : ℝ) < Z k 1 F d := by linarith
    exact_mod_cast h7
  have h5 := h1 n1 k F d hR hS hZ S hSB
  have h6 := prob_sub_le F (goodHost_subset (k := k) (a := 1) (F := F) (d := d)) (card_pos.1 hZ) S
  have h7 : ((host F d).card - ((goodHost k 1 F d).card : ℝ)) / (host F d).card ≤
      ((Fintype.card V : ℝ) ^ (B + 1))⁻¹ := by
    rw [div_le_iff₀ hc0]; exact h4
  -- the main term is not too small
  have hmean := abs_le.1 (mean_close hNp hS)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hh1 : 1 ≤ meanDeg d := by linarith
  have h8 := weight_ge (h := meanDeg d) (by linarith) hh1 B hSB
  have h9 := mainTerm_ge (d := d) hcomp hSB hh1 fun v => by
    have := (abs_le.1 (hS.deg v)).1
    linarith
  have h10 : ((Fintype.card V : ℝ) ^ (B + 1))⁻¹ ≤ 4 ^ B * (k / Fintype.card V) * mainTerm F d S := by
    calc ((Fintype.card V : ℝ) ^ (B + 1))⁻¹ = ((Fintype.card V : ℝ) ^ B)⁻¹ * (1 / Fintype.card V) := by
          rw [pow_succ, mul_inv, one_div]
      _ ≤ (4 ^ B * mainTerm F d S) * (k / Fintype.card V) := by
          refine mul_le_mul (h8.trans h9) (by gcongr) (by positivity) ?_
          have := mainTerm_nonneg F d S
          positivity
      _ = _ := by ring
  have hM0 := mainTerm_nonneg F d S
  have h11 : C₁ * (k / Fintype.card V) * mainTerm F d S ≤
      |C₁| * (k / Fintype.card V) * mainTerm F d S := by
    gcongr; exact le_abs_self _
  calc |prob F (host F d) S - mainTerm F d S| ≤ |prob F (host F d) S - prob F (goodHost k 1 F d) S| +
        |prob F (goodHost k 1 F d) S - mainTerm F d S| := abs_sub_le _ _ _
    _ ≤ 4 ^ B * (k / Fintype.card V) * mainTerm F d S +
        |C₁| * (k / Fintype.card V) * mainTerm F d S :=
        add_le_add (h6.trans (h7.trans h10)) (h5.trans h11)
    _ = _ := by ring

end StsV4.Host

end
