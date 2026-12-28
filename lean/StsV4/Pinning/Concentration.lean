module

public import StsV4.Partial.Typical
public import StsV4.Pinning.Marginals
public import StsV4.Host.Tests

/-!
# Concentration with prescribed degrees

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Lemma 4.3 of *The Asymptotic Number of Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760).

* `cls d`: the packings with `l` blocks on `Fin N` whose leave has the degree list `d`.
* `sg_exchange`, `deg_exchange_left`, `deg_exchange_right`, `deg_exchange_out`: the effect of one path
  flip on the two rows and on the degrees.
* `compare`: the comparison (4.10) of the two kinds of ends of paths. One path of type `0`, or one of type
  `+` together with one of type `-`, is flipped.
* `row_compare`, `rect_mean`, `rect_tail`: rectangles.
* `co_compare`, `co_tail`: codegrees.
* `lemma_4_3`: **Lemma 4.3**.
-/

@[expose] public section
noncomputable section
namespace StsV4.Pinning.Concentration

open Finset PathFlips PathFlips.Tilt Partial.Typical Real
open scoped Classical

variable {N l : ℕ}

/-! ### One flip -/

section Flip

variable {y z : Fin N}

lemma A_ne (P : Level N l) {a w : Fin N} (h : a ≠ w) :
    A P a w = if covered P.val a w then 0 else 1 := by rw [A, dite_eq_left h, leave_pair]

lemma cov_exchange (hy : y ≠ z) (i : Fin N) (P : Level N l) {w : Fin N} (hw : outside y z w)
    (a : Fin N) : covered (exchange hy i P).val a w ↔
      covered P.val (if part P.val y z i w then Equiv.swap y z a else a) w :=
  status (part_closed P.val y z i) hw a

lemma part_exchange (hy : y ≠ z) (i : Fin N) (P : Level N l) (w j : Fin N) :
    part (exchange hy i P).val y z w j ↔ part P.val y z w j := by
  change part (pathFlip P.val y z i) y z w j ↔ _
  unfold part pathFlip
  rw [link_preserved]

lemma endpoint_exchange (hy : y ≠ z) (i : Fin N) (P : Level N l) (j : Fin N) :
    endpoint (exchange hy i P).val y z j ↔ endpoint P.val y z j := by
  unfold endpoint
  refine and_congr_right fun hj => ?_
  rw [cov_exchange hy i P hj, cov_exchange hy i P hj]
  by_cases h : part P.val y z i j
  · simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]; tauto
  · simp only [h, ite_false]

lemma ends_exchange (hy : y ≠ z) (i : Fin N) (P : Level N l) (w : Fin N) :
    ends (exchange hy i P).val y z w = ends P.val y z w := by
  ext j
  simp only [ends, mem_filter, mem_univ, true_and, part_exchange, endpoint_exchange]

/-- The difference of the rows `y` and `z` of the leave at an outside point. -/
def sg (y z w : Fin N) (P : Level N l) : ℝ := if outside y z w then A P y w - A P z w else 0

lemma mem_ends {P : Blocks N} {w j : Fin N} :
    j ∈ ends P y z w ↔ part P y z w j ∧ endpoint P y z j := by simp [ends]

lemma A_exchange_left (hy : y ≠ z) (i : Fin N) (P : Level N l) {w : Fin N} (hw : outside y z w) :
    A (exchange hy i P) y w = if w ∈ ends P.val y z i then A P z w else A P y w := by
  rw [A_ne _ hw.1.symm, A_ne _ hw.1.symm, A_ne _ hw.2.symm]
  simp only [cov_exchange hy i P hw]
  by_cases hp : part P.val y z i w
  · by_cases he : covered P.val y w ↔ covered P.val z w
    · simp [hp, he]
    · have m : w ∈ ends P.val y z i := mem_ends.2 ⟨hp, hw, he⟩
      simp [hp, m]
  · have m : w ∉ ends P.val y z i := fun h => hp (mem_ends.1 h).1
    simp [hp, m]

lemma A_exchange_right (hy : y ≠ z) (i : Fin N) (P : Level N l) {w : Fin N} (hw : outside y z w) :
    A (exchange hy i P) z w = if w ∈ ends P.val y z i then A P y w else A P z w := by
  rw [A_ne _ hw.2.symm, A_ne _ hw.1.symm, A_ne _ hw.2.symm]
  simp only [cov_exchange hy i P hw]
  by_cases hp : part P.val y z i w
  · by_cases he : covered P.val y w ↔ covered P.val z w
    · simp [hp, he]
    · have m : w ∈ ends P.val y z i := mem_ends.2 ⟨hp, hw, he⟩
      simp [hp, m]
  · have m : w ∉ ends P.val y z i := fun h => hp (mem_ends.1 h).1
    simp [hp, m]

lemma A_exchange_out (hy : y ≠ z) (i : Fin N) (P : Level N l) {v w : Fin N} (hv : outside y z v)
    (hw : outside y z w) : A (exchange hy i P) v w = A P v w := by
  by_cases h : v = w
  · simp [h]
  rw [A_ne _ h, A_ne _ h]
  simp only [cov_exchange hy i P hw, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2, ite_self]

lemma A_exchange_roots (hy : y ≠ z) (i : Fin N) (P : Level N l) :
    A (exchange hy i P) y z = A P y z := by
  rw [A_ne _ hy, A_ne _ hy]
  change (if covered (pathFlip P.val y z i) y z then _ else _) = _
  simp only [pathFlip, roots_fixed]

lemma sg_exchange (hy : y ≠ z) (i w : Fin N) (P : Level N l) :
    sg y z w (exchange hy i P) = if w ∈ ends P.val y z i then -sg y z w P else sg y z w P := by
  by_cases hw : outside y z w
  · simp only [sg, hw, ite_true, A_exchange_left hy i P hw, A_exchange_right hy i P hw]
    split_ifs <;> ring
  · simp [sg, hw]

lemma endpoint_iff_sg (P : Level N l) (w : Fin N) : endpoint P.val y z w ↔ sg y z w P ≠ 0 := by
  by_cases hw : outside y z w
  · simp only [endpoint, hw, true_and, sg, ite_true, A_ne P hw.1.symm, A_ne P hw.2.symm]
    by_cases h1 : covered P.val y w <;> by_cases h2 : covered P.val z w <;> simp [h1, h2]
  · simp [endpoint, hw, sg]

lemma sg_cases (y z : Fin N) (P : Level N l) (w : Fin N) :
    sg y z w P = 0 ∨ sg y z w P = 1 ∨ sg y z w P = -1 := by
  unfold sg
  split_ifs
  · rcases binary P y w with h | h <;> rcases binary P z w with h' | h' <;> simp [h, h']
  · exact Or.inl rfl

/-- The sum of `sg` over the two ends of the path of `w`. -/
def cg (y z w : Fin N) (P : Level N l) : ℝ := ∑ j ∈ ends P.val y z w, sg y z j P

lemma ends_congr {P : Blocks N} {w w' : Fin N} (h : part P y z w w') :
    ends P y z w' = ends P y z w := by
  unfold part at h
  ext j
  simp only [mem_ends, part, h]

lemma ends_disj {P : Blocks N} {w w' j : Fin N} (h : ¬part P y z w w') (hj : j ∈ ends P y z w') :
    j ∉ ends P y z w := by
  intro hj'
  have h1 := (mem_ends.1 hj).1
  have h2 := (mem_ends.1 hj').1
  unfold part at *
  exact h (h1.symm.trans h2)

lemma cg_exchange_same (hy : y ≠ z) (i w : Fin N) (P : Level N l) (h : part P.val y z i w) :
    cg y z w (exchange hy i P) = -cg y z w P := by
  rw [cg, cg, ends_exchange, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [sg_exchange, ite_eq_left (by rwa [ends_congr h] at hj)]

lemma cg_exchange_diff (hy : y ≠ z) (i w : Fin N) (P : Level N l) (h : ¬part P.val y z i w) :
    cg y z w (exchange hy i P) = cg y z w P := by
  rw [cg, cg, ends_exchange]
  refine sum_congr rfl fun j hj => ?_
  rw [sg_exchange, ite_eq_right (ends_disj h hj)]

lemma self_mem_ends {P : Level N l} {w : Fin N} (h : sg y z w P ≠ 0) : w ∈ ends P.val y z w :=
  mem_ends.2 ⟨rfl, (endpoint_iff_sg P w).2 h⟩

lemma card_ends (hy : y ≠ z) {P : Level N l} {w : Fin N} (h : sg y z w P ≠ 0) :
    (ends P.val y z w).card = 2 := two_ends P.2.1 hy w ((endpoint_iff_sg P w).2 h)

lemma cg_cases (hy : y ≠ z) {P : Level N l} {w : Fin N} (h : sg y z w P ≠ 0) :
    cg y z w P = 0 ∨ cg y z w P = 2 * sg y z w P := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (card_ends hy h)
  have hw := self_mem_ends h
  have h0 : ∀ j ∈ ends P.val y z w, sg y z j P ≠ 0 := fun j hj =>
    (endpoint_iff_sg P j).1 (mem_ends.1 hj).2
  rw [cg]
  rw [he] at hw h0 ⊢
  rw [sum_pair hab]
  have ha := h0 a (by simp)
  have hb := h0 b (by simp)
  rcases sg_cases y z P a with h1 | h1 | h1 <;> rcases sg_cases y z P b with h2 | h2 | h2 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false] at ha hb ⊢ <;>
    rcases mem_insert.1 hw with rfl | hw <;> try rw [mem_singleton] at hw; subst hw
  all_goals (simp only [h1, h2]; norm_num)

/-! The degrees after a flip. -/

lemma sg_root_left (P : Level N l) : sg y z y P = 0 := by simp [sg, outside]
lemma sg_root_right (P : Level N l) : sg y z z P = 0 := by simp [sg, outside]

lemma not_ends_left {P : Blocks N} {i : Fin N} : y ∉ ends P y z i := fun h =>
  (mem_ends.1 h).2.1.1 rfl
lemma not_ends_right {P : Blocks N} {i : Fin N} : z ∉ ends P y z i := fun h =>
  (mem_ends.1 h).2.1.2 rfl

lemma deg_exchange_left (hy : y ≠ z) (i : Fin N) (P : Level N l) :
    deg (exchange hy i P) y = deg P y - cg y z i P := by
  have h : ∀ j, A P y j - A (exchange hy i P) y j = if j ∈ ends P.val y z i then sg y z j P else 0 := by
    intro j
    by_cases hj : outside y z j
    · rw [A_exchange_left hy i P hj, sg, ite_eq_left hj]; split_ifs <;> ring
    · have h1 : j = y ∨ j = z := by unfold outside at hj; tauto
      rcases h1 with rfl | rfl
      · rw [ite_eq_right not_ends_left]; simp
      · rw [ite_eq_right not_ends_right, A_exchange_roots, sub_self]
  have h2 := sum_congr (s₁ := univ) rfl fun j _ => h j
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at h2
  unfold deg cg
  linarith

lemma deg_exchange_right (hy : y ≠ z) (i : Fin N) (P : Level N l) :
    deg (exchange hy i P) z = deg P z + cg y z i P := by
  have h : ∀ j, A (exchange hy i P) z j - A P z j = if j ∈ ends P.val y z i then sg y z j P else 0 := by
    intro j
    by_cases hj : outside y z j
    · rw [A_exchange_right hy i P hj, sg, ite_eq_left hj]; split_ifs <;> ring
    · have h1 : j = y ∨ j = z := by unfold outside at hj; tauto
      rcases h1 with rfl | rfl
      · rw [ite_eq_right not_ends_left, symm _ z j, symm _ z j, A_exchange_roots, sub_self]
      · rw [ite_eq_right not_ends_right]; simp
  have h2 := sum_congr (s₁ := univ) rfl fun j _ => h j
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at h2
  unfold deg cg
  linarith

lemma deg_exchange_out (hy : y ≠ z) (i : Fin N) (P : Level N l) {v : Fin N} (hv : outside y z v) :
    deg (exchange hy i P) v = deg P v := by
  unfold deg
  rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_add y z hy]
  · rw [symm _ v y, symm _ v z, symm _ v y, symm _ v z, A_exchange_left hy i P hv,
      A_exchange_right hy i P hv]
    split_ifs <;> ring
  · intro j hj
    rw [A_exchange_out hy i P hv hj, sub_self]

end Flip

/-! ### The comparison of the two kinds of ends -/

/-- The packings with `l` blocks whose leave has the degree list `d`. -/
def cls (l : ℕ) (d : Fin N → ℕ) : Finset (Level N l) := univ.filter fun P => ∀ i, deg P i = d i

lemma mem_cls {d : Fin N → ℕ} {P : Level N l} : P ∈ cls l d ↔ ∀ i, deg P i = d i := by simp [cls]

section Compare

variable {y z : Fin N} {d : Fin N → ℕ}

/-- The ends of paths of type `0` or `±` in the two rows; `e` is the sign of the row. -/
def mix (y z w : Fin N) (e : ℝ) (P : Level N l) : Prop := sg y z w P = e ∧ cg y z w P = 0
def pur (y z w : Fin N) (e : ℝ) (P : Level N l) : Prop := sg y z w P = e ∧ cg y z w P = 2 * e

/-- The indicator of a property. -/
def one (p : Prop) : ℝ := if p then 1 else 0

lemma one_nonneg (p : Prop) : 0 ≤ one p := by unfold one; split_ifs <;> norm_num
lemma one_of {p : Prop} (h : p) : one p = 1 := by simp [one, h]
lemma one_not {p : Prop} (h : ¬p) : one p = 0 := by simp [one, h]

lemma flip_cls (hy : y ≠ z) {P : Level N l} (hP : P ∈ cls l d) {i : Fin N} (h : cg y z i P = 0) :
    exchange hy i P ∈ cls l d := by
  rw [mem_cls] at hP ⊢
  intro v
  by_cases hv : outside y z v
  · rw [deg_exchange_out hy i P hv, hP]
  · have h1 : v = y ∨ v = z := by unfold outside at hv; tauto
    rcases h1 with rfl | rfl
    · rw [deg_exchange_left, h, sub_zero, hP]
    · rw [deg_exchange_right, h, add_zero, hP]

lemma flip_mix (hy : y ≠ z) {P : Level N l} {w : Fin N} {e : ℝ} (he : e ≠ 0) (h : mix y z w e P) :
    mix y z w (-e) (exchange hy w P) := by
  have h1 : w ∈ ends P.val y z w := self_mem_ends (by rw [h.1]; exact he)
  exact ⟨by rw [sg_exchange, ite_eq_left h1, h.1], by rw [cg_exchange_same hy w w P rfl, h.2, neg_zero]⟩

/-- Two paths of opposite pure types are different. -/
lemma pur_not_part {P : Level N l} {w w' : Fin N} {e : ℝ} (he : e ≠ 0) (h : pur y z w e P)
    (h' : pur y z w' (-e) P) : ¬part P.val y z w w' := by
  intro hp
  have h1 : cg y z w' P = cg y z w P := by unfold cg; rw [ends_congr hp]
  rw [h.2, h'.2] at h1
  exact he (by linarith)

lemma not_part_symm {P : Blocks N} {w w' : Fin N} (h : ¬part P y z w w') : ¬part P y z w' w :=
  fun h' => h (Eq.symm h')

lemma pur_flip (hy : y ≠ z) {P : Level N l} {w w' : Fin N} {e : ℝ} (he : e ≠ 0) (h : pur y z w e P)
    (h' : pur y z w' (-e) P) :
    pur y z w (-e) (exchange hy w P) ∧ pur y z w' (-e) (exchange hy w P) := by
  have h1 := pur_not_part he h h'
  have h2 : w ∈ ends P.val y z w := self_mem_ends (by rw [h.1]; exact he)
  refine ⟨⟨by rw [sg_exchange, ite_eq_left h2, h.1], by rw [cg_exchange_same hy w w P rfl, h.2]; ring⟩,
    ⟨?_, by rw [cg_exchange_diff hy w w' P h1, h'.2]⟩⟩
  rw [sg_exchange, ite_eq_right, h'.1]
  exact ends_disj h1 (self_mem_ends (by rw [h'.1]; exact neg_ne_zero.2 he))

lemma pur_flip_two (hy : y ≠ z) {P : Level N l} {w w' : Fin N} {e : ℝ} (he : e ≠ 0)
    (h : pur y z w e P) (h' : pur y z w' (-e) P) :
    pur y z w (-e) (exchange hy w' (exchange hy w P)) ∧
      pur y z w' e (exchange hy w' (exchange hy w P)) := by
  obtain ⟨h1, h2⟩ := pur_flip hy he h h'
  have h3 : ¬part (exchange hy w P).val y z w' w := by
    rw [part_exchange]; exact not_part_symm (pur_not_part he h h')
  have h4 : w' ∈ ends (exchange hy w P).val y z w' :=
    self_mem_ends (by rw [h2.1]; exact neg_ne_zero.2 he)
  refine ⟨⟨?_, by rw [cg_exchange_diff hy w' w _ h3, h1.2]⟩, ⟨?_, ?_⟩⟩
  · rw [sg_exchange, ite_eq_right, h1.1]
    exact ends_disj h3 (self_mem_ends (by rw [h1.1]; exact neg_ne_zero.2 he))
  · rw [sg_exchange, ite_eq_left h4, h2.1, neg_neg]
  · rw [cg_exchange_same hy w' w' _ rfl, h2.2]; ring

lemma flip_two_cls (hy : y ≠ z) {P : Level N l} (hP : P ∈ cls l d) {w w' : Fin N} {e : ℝ} (he : e ≠ 0)
    (h : pur y z w e P) (h' : pur y z w' (-e) P) :
    exchange hy w' (exchange hy w P) ∈ cls l d := by
  obtain ⟨h1, h2⟩ := pur_flip hy he h h'
  rw [mem_cls] at hP ⊢
  intro v
  by_cases hv : outside y z v
  · rw [deg_exchange_out hy w' _ hv, deg_exchange_out hy w P hv, hP]
  · have h3 : v = y ∨ v = z := by unfold outside at hv; tauto
    rcases h3 with rfl | rfl
    · rw [deg_exchange_left, deg_exchange_left, h2.2, h.2, hP]; ring
    · rw [deg_exchange_right, deg_exchange_right, h2.2, h.2, hP]; ring

/-- The number of ends of paths of type `+` or `-`. -/
def npur (y z : Fin N) (P : Level N l) : ℝ := ∑ w, one (sg y z w P ≠ 0 ∧ cg y z w P ≠ 0)

lemma npur_exchange (hy : y ≠ z) (i : Fin N) (P : Level N l) :
    npur y z (exchange hy i P) = npur y z P := by
  refine sum_congr rfl fun w _ => ?_
  have h1 : sg y z w (exchange hy i P) ≠ 0 ↔ sg y z w P ≠ 0 := by
    rw [sg_exchange]; split_ifs <;> simp
  have h2 : cg y z w (exchange hy i P) ≠ 0 ↔ cg y z w P ≠ 0 := by
    by_cases h : part P.val y z i w
    · rw [cg_exchange_same hy i w P h]; simp
    · rw [cg_exchange_diff hy i w P h]
  exact congrArg one (propext (and_congr h1 h2))

lemma sum_sg (P : Level N l) : ∑ w, sg y z w P = deg P y - deg P z := by
  unfold deg
  rw [← sum_sub_distrib]
  by_cases hy : y = z
  · subst hy; simp [sg]
  rw [← sub_eq_zero, ← sum_sub_distrib, Fintype.sum_eq_add y z hy]
  · rw [sg_root_left, sg_root_right, Partial.Typical.diag, Partial.Typical.diag, symm P z y]; ring
  · intro j hj
    rw [sg, ite_eq_left (show outside y z j from hj)]; ring

/-- The ends of paths of type `0` are balanced. -/
lemma sum_sg_mix (hy : y ≠ z) (P : Level N l) :
    ∑ w, one (cg y z w P = 0) * sg y z w P = 0 := by
  have h1 : ∑ w, ∑ j, (if sg y z w P ≠ 0 ∧ j ∈ ends P.val y z w then
      one (cg y z w P = 0) * sg y z j P else 0) = 0 := by
    refine sum_eq_zero fun w _ => ?_
    by_cases h : sg y z w P ≠ 0
    · simp only [h, true_and, ne_eq, not_false_eq_true]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      change one (cg y z w P = 0) * cg y z w P = 0
      by_cases h' : cg y z w P = 0
      · rw [h', mul_zero]
      · rw [one_not h', zero_mul]
    · simp [h]
  have h2 : ∑ w, ∑ j, (if sg y z w P ≠ 0 ∧ j ∈ ends P.val y z w then
      one (cg y z w P = 0) * sg y z j P else 0) = ∑ j, 2 * (one (cg y z j P = 0) * sg y z j P) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : sg y z j P = 0
    · simp [h]
    have h3 : ∀ w, (sg y z w P ≠ 0 ∧ j ∈ ends P.val y z w) ↔ w ∈ ends P.val y z j := by
      intro w
      rw [mem_ends, mem_ends, endpoint_iff_sg, endpoint_iff_sg]
      unfold part
      constructor
      · exact fun h' => ⟨h'.2.1.symm, h'.1⟩
      · exact fun h' => ⟨h'.2, h'.1.symm, h⟩
    simp only [h3]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have h4 : ∀ w ∈ ends P.val y z j, one (cg y z w P = 0) * sg y z j P =
        one (cg y z j P = 0) * sg y z j P := by
      intro w hw
      have h5 : cg y z w P = cg y z j P := by unfold cg; rw [ends_congr (mem_ends.1 hw).1]
      rw [h5]
    rw [sum_congr rfl h4, sum_const, card_ends hy h]
    simp
  rw [h1, ← mul_sum] at h2
  linarith

variable {W : Level N l → ℝ} {φ : Fin N → Level N l → ℝ} {κ : ℝ}

/-- **The comparison (4.10)**: the ends in the row of `y` against the ends in the row of `z`, for a weight
`W` that changes at most by the factor `κ` in each flip and for coefficients `φ` that are not changed by
the flips. -/
theorem compare (hy : y ≠ z) (hW : ∀ P, 0 ≤ W P) (hκ : 1 ≤ κ)
    (hWκ : ∀ i P, W P ≤ κ * W (exchange hy i P))
    (h0 : ∀ w P, 0 ≤ φ w P) (h1 : ∀ w P, φ w P ≤ 1)
    (hφ : ∀ i w P, outside y z w → φ w (exchange hy i P) = φ w P) :
    ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (sg y z w P = 1) ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (sg y z w P = -1) +
        |(d y : ℝ) - d z| * ∑ P ∈ cls l d, W P := by
  have hκ0 : 0 ≤ κ := by linarith
  have hout : ∀ {w : Fin N} {P : Level N l}, sg y z w P ≠ 0 → outside y z w := by
    intro w P h; by_contra h'; exact h (by simp [sg, h'])
  set δ := |(d y : ℝ) - d z| with hδ
  -- the splitting into types
  have split : ∀ (e : ℝ), e ≠ 0 → ∀ w (P : Level N l),
      one (sg y z w P = e) = one (mix y z w e P) + one (pur y z w e P) := by
    intro e he w P
    by_cases h : sg y z w P = e
    · rcases cg_cases hy (by rw [h]; exact he) with h2 | h2
      · have h3 : ¬pur y z w e P := fun h3 => he (by have := h3.2; rw [h2] at this; linarith)
        rw [one_of h, one_of (show mix y z w e P from ⟨h, h2⟩), one_not h3, add_zero]
      · rw [h] at h2
        have h3 : ¬mix y z w e P := fun h3 => he (by have := h3.2; rw [h2] at this; linarith)
        rw [one_of h, one_of (show pur y z w e P from ⟨h, h2⟩), one_not h3, zero_add]
    · rw [one_not h, one_not (fun h3 : mix y z w e P => h h3.1),
        one_not (fun h3 : pur y z w e P => h h3.1), add_zero]
  -- paths of type `0`
  have mixed : ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (mix y z w 1 P) ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (mix y z w (-1) P) := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (s := cls l d)]
    refine sum_le_sum fun w _ => ?_
    have h2 : ∀ F : Level N l → ℝ, ∑ P ∈ cls l d, F P = ∑ P, if P ∈ cls l d then F P else 0 := by
      intro F; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h2, h2, ← Equiv.sum_comp (exchange hy w) fun P => if P ∈ cls l d then
      κ ^ 2 * (W P * (φ w P * one (mix y z w (-1) P))) else 0]
    refine sum_le_sum fun P _ => ?_
    have hnn : 0 ≤ if exchange hy w P ∈ cls l d then κ ^ 2 * (W (exchange hy w P) *
        (φ w (exchange hy w P) * one (mix y z w (-1) (exchange hy w P)))) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (hW _) (mul_nonneg (h0 _ _) (one_nonneg _)))
      · exact le_rfl
    by_cases hP : P ∈ cls l d ∧ mix y z w 1 P
    · obtain ⟨hP, hm⟩ := hP
      have ho := hout (by rw [hm.1]; norm_num : sg y z w P ≠ 0)
      rw [ite_eq_left hP, ite_eq_left (flip_cls hy hP hm.2), one_of hm,
        one_of (flip_mix hy one_ne_zero hm), hφ w w P ho, mul_one]
      calc W P * φ w P ≤ (κ * W (exchange hy w P)) * φ w P :=
            mul_le_mul_of_nonneg_right (hWκ w P) (h0 _ _)
        _ ≤ (κ ^ 2 * W (exchange hy w P)) * φ w P := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hW _)) (h0 _ _)
            nlinarith
        _ = _ := by ring
    · refine le_trans (le_of_eq ?_) hnn
      by_cases hP' : P ∈ cls l d
      · rw [ite_eq_left hP', one_not fun h => hP ⟨hP', h⟩]; ring
      · rw [ite_eq_right hP']
  -- the numbers of ends of the pure types
  set M : Level N l → ℝ := fun P => (npur y z P + δ) / 2 with hM
  have counts : ∀ P ∈ cls l d, (∑ w, one (pur y z w 1 P) ≤ M P) ∧ (∑ w, one (pur y z w (-1) P) ≤ M P) ∧
      M P - ∑ w, one (pur y z w (-1) P) ≤ δ := by
    intro P hP
    have e1 : ∑ w, one (pur y z w 1 P) + ∑ w, one (pur y z w (-1) P) = npur y z P := by
      rw [npur, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      rcases sg_cases y z P w with h | h | h
      · rw [one_not (fun h3 : pur y z w 1 P => by have := h3.1; rw [h] at this; norm_num at this),
          one_not (fun h3 : pur y z w (-1) P => by have := h3.1; rw [h] at this; norm_num at this),
          one_not (fun h3 => h3.1 h), add_zero]
      · rw [one_not (fun h3 : pur y z w (-1) P => by have := h3.1; rw [h] at this; norm_num at this),
          add_zero]
        rcases cg_cases hy (by rw [h]; norm_num) with h2 | h2
        · rw [one_not (fun h3 : pur y z w 1 P => by have := h3.2; rw [h2] at this; norm_num at this),
            one_not (fun h3 => h3.2 h2)]
        · rw [h] at h2
          rw [one_of (show pur y z w 1 P from ⟨h, h2⟩), one_of ⟨by rw [h]; norm_num, by rw [h2]; norm_num⟩]
      · rw [one_not (fun h3 : pur y z w 1 P => by have := h3.1; rw [h] at this; norm_num at this),
          zero_add]
        rcases cg_cases hy (by rw [h]; norm_num) with h2 | h2
        · rw [one_not (fun h3 : pur y z w (-1) P => by have := h3.2; rw [h2] at this; norm_num at this),
            one_not (fun h3 => h3.2 h2)]
        · rw [h] at h2
          rw [one_of (show pur y z w (-1) P from ⟨h, h2⟩),
            one_of ⟨by rw [h]; norm_num, by rw [h2]; norm_num⟩]
    have e2 : ∑ w, one (pur y z w 1 P) - ∑ w, one (pur y z w (-1) P) = d y - d z := by
      rw [← mem_cls.1 hP y, ← mem_cls.1 hP z, ← sum_sg P, ← sub_zero (∑ w, sg y z w P),
        ← sum_sg_mix hy P, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      have k1 : one (sg y z w P = 1) - one (sg y z w P = -1) = sg y z w P := by
        rcases sg_cases y z P w with h | h | h <;> rw [h] <;> norm_num [one]
      have k2 : one (mix y z w 1 P) - one (mix y z w (-1) P) =
          one (cg y z w P = 0) * sg y z w P := by
        by_cases h2 : cg y z w P = 0
        · rw [one_of h2, one_mul]
          rcases sg_cases y z P w with h | h | h <;> norm_num [one, mix, h, h2]
        · rw [one_not h2, one_not fun h3 : mix y z w 1 P => h2 h3.2,
            one_not fun h3 : mix y z w (-1) P => h2 h3.2]; ring
      have k3 := split 1 one_ne_zero w P
      have k4 := split (-1) (by norm_num) w P
      linarith
    have e3 := abs_le.1 (le_of_eq hδ.symm)
    simp only [hM]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [e3.1, e3.2]
  have hMe : ∀ i P, M (exchange hy i P) = M P := fun i P => by simp only [hM, npur_exchange]
  have hM0 : ∀ P, 0 ≤ M P := fun P => by
    have : 0 ≤ npur y z P := sum_nonneg fun _ _ => one_nonneg _
    have : 0 ≤ δ := abs_nonneg _
    simp only [hM]; positivity
  -- the double sum over a path of type `+` and one of type `-`
  have pairs : ∑ P ∈ cls l d, W P * ∑ w, ∑ w', φ w P * one (pur y z w 1 P) *
        one (pur y z w' (-1) P) / M P ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * ∑ w, ∑ w', φ w P * one (pur y z w (-1) P) *
        one (pur y z w' 1 P) / M P := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (s := cls l d)]
    refine sum_le_sum fun w _ => ?_
    rw [sum_comm, sum_comm (s := cls l d)]
    refine sum_le_sum fun w' _ => ?_
    have h2 : ∀ F : Level N l → ℝ, ∑ P ∈ cls l d, F P = ∑ P, if P ∈ cls l d then F P else 0 := by
      intro F; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h2, h2, ← Equiv.sum_comp ((exchange hy w).trans (exchange hy w')) fun P => if P ∈ cls l d then
      κ ^ 2 * (W P * (φ w P * one (pur y z w (-1) P) * one (pur y z w' 1 P) / M P)) else 0]
    refine sum_le_sum fun P _ => ?_
    rw [Equiv.trans_apply]
    set Q := exchange hy w' (exchange hy w P) with hQ
    have hnn : 0 ≤ if Q ∈ cls l d then κ ^ 2 * (W Q *
        (φ w Q * one (pur y z w (-1) Q) * one (pur y z w' 1 Q) / M Q)) else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (hW _) (div_nonneg (mul_nonneg
          (mul_nonneg (h0 _ _) (one_nonneg _)) (one_nonneg _)) (hM0 _)))
      · exact le_rfl
    by_cases hP : P ∈ cls l d ∧ pur y z w 1 P ∧ pur y z w' (-1) P
    · obtain ⟨hP, hm, hm'⟩ := hP
      have ho := hout (by rw [hm.1]; norm_num : sg y z w P ≠ 0)
      obtain ⟨h3, h4⟩ := pur_flip_two hy one_ne_zero hm hm'
      have h5 : M Q = M P := by rw [hQ, hMe, hMe]
      have h6 : φ w Q = φ w P := by rw [hQ, hφ w' w _ ho, hφ w w _ ho]
      rw [ite_eq_left hP, ite_eq_left (flip_two_cls hy hP one_ne_zero hm hm'), one_of hm, one_of hm',
        one_of h3, one_of h4, h5, h6, mul_one, mul_one]
      have h7 : W P ≤ κ ^ 2 * W Q := by
        calc W P ≤ κ * W (exchange hy w P) := hWκ w P
          _ ≤ κ * (κ * W Q) := mul_le_mul_of_nonneg_left (hWκ w' _) hκ0
          _ = _ := by ring
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h7 (div_nonneg (h0 _ _) (hM0 _))
    · refine le_trans (le_of_eq ?_) hnn
      by_cases hP' : P ∈ cls l d
      · rw [ite_eq_left hP']
        by_cases hm : pur y z w 1 P
        · rw [one_not fun h : pur y z w' (-1) P => hP ⟨hP', hm, h⟩]; ring
        · rw [one_not hm]; ring
      · rw [ite_eq_right hP']
  have fac : ∀ (P : Level N l) (e e' : ℝ), ∑ w, ∑ w', φ w P * one (pur y z w e P) *
      one (pur y z w' e' P) / M P =
      (∑ w, φ w P * one (pur y z w e P)) * ((∑ w, one (pur y z w e' P)) / M P) := by
    intro P e e'
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_div, ← mul_sum]; ring
  have sle : ∀ (P : Level N l) (e : ℝ), ∑ w, φ w P * one (pur y z w e P) ≤ ∑ w, one (pur y z w e P) :=
    fun P e => sum_le_sum fun w _ => mul_le_of_le_one_left (one_nonneg _) (h1 _ _)
  have snn : ∀ (P : Level N l) (e : ℝ), 0 ≤ ∑ w, φ w P * one (pur y z w e P) :=
    fun P e => sum_nonneg fun w _ => mul_nonneg (h0 _ _) (one_nonneg _)
  have pure' : ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (pur y z w 1 P) ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (pur y z w (-1) P) + δ * ∑ P ∈ cls l d, W P := by
    have k1 : ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (pur y z w 1 P) ≤
        ∑ P ∈ cls l d, W P * ∑ w, ∑ w', φ w P * one (pur y z w 1 P) * one (pur y z w' (-1) P) / M P +
          δ * ∑ P ∈ cls l d, W P := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun P hP => ?_
      rw [fac, mul_comm δ, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hW P)
      obtain ⟨c1, c2, c3⟩ := counts P hP
      have c4 := (sle P 1).trans c1
      have c5 := snn P 1
      set x := ∑ w, φ w P * one (pur y z w 1 P)
      set b := ∑ w, one (pur y z w (-1) P)
      rcases (hM0 P).eq_or_lt with h | h
      · rw [← h] at c4 ⊢
        have : 0 ≤ δ := abs_nonneg _
        rw [div_zero, mul_zero]; linarith
      · have h2 : x - x * (b / M P) = x / M P * (M P - b) := by field_simp
        have h3 : x / M P * (M P - b) ≤ 1 * (M P - b) :=
          mul_le_mul_of_nonneg_right ((div_le_one h).2 c4) (by linarith)
        linarith
    have k2 : ∑ P ∈ cls l d, W P * ∑ w, ∑ w', φ w P * one (pur y z w (-1) P) *
        one (pur y z w' 1 P) / M P ≤ ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (pur y z w (-1) P) := by
      refine sum_le_sum fun P hP => mul_le_mul_of_nonneg_left ?_ (hW P)
      rw [fac]
      exact mul_le_of_le_one_right (snn P _) (div_le_one_of_le₀ (counts P hP).1 (hM0 P))
    exact k1.trans (add_le_add (pairs.trans (mul_le_mul_of_nonneg_left k2 (by positivity))) le_rfl)
  have join : ∀ e : ℝ, e ≠ 0 → ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (sg y z w P = e) =
      ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (mix y z w e P) +
        ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (pur y z w e P) := by
    intro e he
    rw [← sum_add_distrib]
    refine sum_congr rfl fun P _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [split e he, mul_add]
  rw [join 1 one_ne_zero, join (-1) (by norm_num)]
  linarith

end Compare

/-! ### Rows -/

section Rows

variable {d : Fin N → ℕ} {h u : ℝ}

lemma A_nonneg (P : Level N l) (i j : Fin N) : 0 ≤ A P i j := by
  rcases binary P i j with e | e <;> rw [e]; norm_num

lemma A_le_one (P : Level N l) (i j : Fin N) : A P i j ≤ 1 := by
  rcases binary P i j with e | e <;> rw [e]; norm_num

/-- **The comparison of two rows (4.11).** -/
theorem row_compare {y z : Fin N} {W : Level N l → ℝ} {φ : Fin N → Level N l → ℝ} {κ : ℝ}
    (hy : y ≠ z) (hW : ∀ P, 0 ≤ W P) (hκ : 1 ≤ κ) (hWκ : ∀ i P, W P ≤ κ * W (exchange hy i P))
    (h0 : ∀ w P, 0 ≤ φ w P) (h1 : ∀ w P, φ w P ≤ 1)
    (hφ : ∀ i w P, outside y z w → φ w (exchange hy i P) = φ w P) :
    ∑ P ∈ cls l d, W P * ∑ w, φ w P * A P y w ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * ∑ w, φ w P * A P z w +
        (|(d y : ℝ) - d z| + 1) * ∑ P ∈ cls l d, W P := by
  have h2 := compare (d := d) hy hW hκ hWκ h0 h1 hφ
  have a1 : ∀ P, ∑ w, φ w P * A P y w ≤ ∑ w, φ w P * one (sg y z w P = 1) +
      ∑ w, φ w P * (A P y w * A P z w) + 1 := by
    intro P
    have e1 : ∑ w, (if w = z then (1 : ℝ) else 0) = 1 := by simp
    refine le_trans (b := ∑ w, (φ w P * one (sg y z w P = 1) + φ w P * (A P y w * A P z w) +
      if w = z then (1 : ℝ) else 0)) (sum_le_sum fun w _ => ?_)
      (by rw [sum_add_distrib, sum_add_distrib, e1])
    have k0 := h0 w P
    have k1 := h1 w P
    have k2 := one_nonneg (sg y z w P = 1)
    by_cases hw : outside y z w
    · rw [ite_eq_right hw.2, add_zero]
      rcases binary P y w with e | e <;> rcases binary P z w with e' | e' <;>
        simp only [sg, hw, ite_true, e, e'] <;> norm_num [one]
    · have h3 : w = y ∨ w = z := by unfold outside at hw; tauto
      rcases h3 with rfl | rfl
      · rw [Partial.Typical.diag, ite_eq_right hy, mul_zero, zero_mul, mul_zero, add_zero, add_zero]
        exact mul_nonneg k0 k2
      · rw [Partial.Typical.diag, ite_eq_left rfl, mul_zero, mul_zero, add_zero]
        have := mul_le_mul k1 (A_le_one P y w) (A_nonneg P y w) zero_le_one
        linarith [mul_nonneg k0 k2]
  have a2 : ∀ P, ∑ w, φ w P * one (sg y z w P = -1) + ∑ w, φ w P * (A P y w * A P z w) ≤
      ∑ w, φ w P * A P z w := by
    intro P
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h0 w P)
    by_cases hw : outside y z w
    · rcases binary P y w with e | e <;> rcases binary P z w with e' | e' <;>
        simp only [sg, hw, ite_true, e, e'] <;> norm_num [one]
    · rw [one_not (by simp only [sg, hw, ite_false]; norm_num), zero_add]
      exact mul_le_of_le_one_left (A_nonneg _ _ _) (A_le_one _ _ _)
  have b1 : ∑ P ∈ cls l d, W P * ∑ w, φ w P * A P y w ≤
      ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (sg y z w P = 1) +
        ∑ P ∈ cls l d, W P * ∑ w, φ w P * (A P y w * A P z w) + ∑ P ∈ cls l d, W P := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have := mul_le_mul_of_nonneg_left (a1 P) (hW P)
    linarith
  have b2 : ∑ P ∈ cls l d, W P * ∑ w, φ w P * one (sg y z w P = -1) +
        ∑ P ∈ cls l d, W P * ∑ w, φ w P * (A P y w * A P z w) ≤
      ∑ P ∈ cls l d, W P * ∑ w, φ w P * A P z w := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have := mul_le_mul_of_nonneg_left (a2 P) (hW P)
    linarith
  have b3 : 0 ≤ ∑ P ∈ cls l d, W P * ∑ w, φ w P * (A P y w * A P z w) :=
    sum_nonneg fun P _ => mul_nonneg (hW P) (sum_nonneg fun w _ =>
      mul_nonneg (h0 w P) (mul_nonneg (A_nonneg _ _ _) (A_nonneg _ _ _)))
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have b4 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ κ ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right hκ2 b3]

/-- The tangent inequality: a bound for the mean of `X` under the tilted law at one parameter `t` bounds
the exponential moment at `t`. -/
lemma tangent {ι : Type} (s : Finset ι) (X : ι → ℝ) {t K : ℝ}
    (h : t * ∑ i ∈ s, exp (t * X i) * X i ≤ K * ∑ i ∈ s, exp (t * X i)) :
    ∑ i ∈ s, exp (t * X i) ≤ s.card * exp K := by
  have h1 : ∀ i ∈ s, (K + 1) * exp (t * X i) - t * (exp (t * X i) * X i) ≤ exp K := by
    intro i _
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K - t * X i)) (exp_pos (t * X i)).le
    rw [← exp_add, sub_add_cancel] at e
    linarith
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h2
  linarith

/-- Markov's inequality after the tilt. -/
lemma count_ge {ι : Type} (s : Finset ι) (X : ι → ℝ) {t K r : ℝ} (ht : 0 ≤ t)
    (h : t * ∑ i ∈ s, exp (t * X i) * X i ≤ K * ∑ i ∈ s, exp (t * X i)) :
    ((s.filter fun i => r ≤ X i).card : ℝ) ≤ s.card * exp (K - t * r) := by
  have h1 := tangent s X h
  have h2 : ((s.filter fun i => r ≤ X i).card : ℝ) * exp (t * r) ≤ ∑ i ∈ s, exp (t * X i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i _ _ => (exp_pos _).le)
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hi).2 ht)
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  exact h2.trans h1

/-- The number of uncovered pairs in `S × T`. -/
def edg (S T : Finset (Fin N)) (P : Level N l) : ℝ := ∑ i ∈ S, ∑ j ∈ T, A P i j

lemma edg_comm (S T : Finset (Fin N)) (P : Level N l) : edg S T P = edg T S P := by
  unfold edg
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => symm _ _ _

lemma edg_flip (S T : Finset (Fin N)) {y z : Fin N} (hy : y ≠ z) (i : Fin N) (P : Level N l) :
    |edg S T P - edg S T (exchange hy i P)| ≤ 8 := by
  have h1 : ∀ P : Level N l, edg S T P = 2 * stat leave (coeff S T) P := by
    intro P
    rw [stat, coeff_sum]
    unfold edg A
    ring
  have h2 := four_changes hy i P (coeff_bound S T)
  rw [h1, h1, ← mul_sub, abs_mul, abs_two]
  linarith

/-- The constant of the mean estimates. -/
def L₁ : ℝ := 16 * exp 16

lemma L₁_ge : 16 ≤ L₁ := by
  have : (1 : ℝ) ≤ exp 16 := Real.one_le_exp (by norm_num)
  unfold L₁; linarith

lemma exp_sub_one_le {t : ℝ} (ht : |t| ≤ 1) : exp (16 * |t|) - 1 ≤ L₁ * |t| := by
  have h0 := abs_nonneg t
  have h1 := Real.add_one_le_exp (-(16 * |t|))
  have h2 : exp (16 * |t|) ≤ exp 16 := exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (16 * |t|)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h3
  unfold L₁
  nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 16 * |t|)]

/-- **The mean of a rectangle count under the tilted law.** -/
theorem rect_mean (hN : 0 < N) (hd : ∀ i, |(d i : ℝ) - h| ≤ u) (hu : 1 ≤ u) (hh : 0 ≤ h)
    (S T : Finset (Fin N)) (m : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |∑ P ∈ cls l d, exp (t * (edg S T P - m)) * (edg S T P - h / N * (S.card * T.card))| ≤
      L₁ * (|t| * (h / N * (S.card * T.card)) + S.card * u) *
        ∑ P ∈ cls l d, exp (t * (edg S T P - m)) := by
  set W : Level N l → ℝ := fun P => exp (t * (edg S T P - m)) with hWdef
  set Z := ∑ P ∈ cls l d, W P with hZ
  have hW : ∀ P, 0 ≤ W P := fun P => (exp_pos _).le
  have hZ0 : 0 ≤ Z := sum_nonneg fun P _ => hW P
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 := abs_nonneg t
  set κ := exp (8 * |t|) with hκd
  have hκ : 1 ≤ κ := Real.one_le_exp (by positivity)
  have hκ2 : κ ^ 2 = exp (16 * |t|) := by rw [hκd, ← exp_natCast_mul]; congr 1; push_cast; ring
  have hκ1 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hκ16 : κ ^ 2 ≤ exp 16 := by rw [hκ2]; exact exp_le_exp.2 (by linarith)
  have hWκ : ∀ {y z : Fin N} (hy : y ≠ z) i P, W P ≤ κ * W (exchange hy i P) := by
    intro y z hy i P
    simp only [hWdef, hκd]
    rw [← exp_add, exp_le_exp]
    have h1 := edg_flip S T hy i P
    have h2 := (le_abs_self (t * (edg S T P - edg S T (exchange hy i P)))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h1 ht0))
    linarith
  -- the rows
  set R : Fin N → Level N l → ℝ := fun y P => ∑ w, one (w ∈ T) * A P y w with hR
  have hrow : ∀ y z, ∑ P ∈ cls l d, W P * R y P ≤
      κ ^ 2 * ∑ P ∈ cls l d, W P * R z P + (2 * u + 1) * Z := by
    intro y z
    by_cases hy : y = z
    · subst hy
      have h1 : 0 ≤ ∑ P ∈ cls l d, W P * R y P := sum_nonneg fun P _ => mul_nonneg (hW P)
        (sum_nonneg fun w _ => mul_nonneg (one_nonneg _) (A_nonneg _ _ _))
      nlinarith [mul_le_mul_of_nonneg_right hκ1 h1, mul_nonneg (by linarith : 0 ≤ 2 * u + 1) hZ0]
    · refine (row_compare (d := d) (φ := fun w _ => one (w ∈ T)) hy hW hκ (hWκ hy)
        (fun w _ => one_nonneg _)
        (fun w _ => by unfold one; split_ifs <;> norm_num) (fun _ _ _ _ => rfl)).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hZ0)
      have h1 := abs_sub_le (d y : ℝ) h (d z)
      have h2 := hd z
      rw [abs_sub_comm] at h2
      linarith [hd y]
  have hRT : ∀ y P, R y P = ∑ w ∈ T, A P y w := by
    intro y P
    simp only [hR, one, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  -- the sum over all rows
  have htot : ∑ z, ∑ P ∈ cls l d, W P * R z P = (∑ w ∈ T, (d w : ℝ)) * Z := by
    rw [sum_comm, hZ, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [← mul_sum, mul_comm]
    congr 1
    simp only [hRT]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mem_cls.1 hP w]
    exact sum_congr rfl fun z _ => symm _ _ _
  have hS : ∑ y ∈ S, ∑ P ∈ cls l d, W P * R y P = ∑ P ∈ cls l d, W P * edg S T P := by
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    rw [← mul_sum]
    simp only [hRT]
    rfl
  set s : ℝ := (S.card : ℝ)
  set t' : ℝ := (T.card : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have ht'0 : 0 ≤ t' := Nat.cast_nonneg _
  have ht'N : t' ≤ N := by
    have h1 : T.card ≤ N := by simpa using card_le_univ T
    show (T.card : ℝ) ≤ N
    exact_mod_cast h1
  have hT1 : ∑ w ∈ T, (d w : ℝ) ≤ t' * (h + u) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => by linarith [(abs_le.1 (hd w)).2]
  have hT2 : t' * (h - u) ≤ ∑ w ∈ T, (d w : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => by linarith [(abs_le.1 (hd w)).1]
  set X := ∑ P ∈ cls l d, W P * edg S T P with hX
  have hX0 : 0 ≤ X := sum_nonneg fun P _ => mul_nonneg (hW P)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => A_nonneg _ _ _)
  have up : N * X ≤ s * (κ ^ 2 * (t' * (h + u)) + N * (2 * u + 1)) * Z := by
    have h1 : ∀ y ∈ S, N * ∑ P ∈ cls l d, W P * R y P ≤
        (κ ^ 2 * (t' * (h + u)) + N * (2 * u + 1)) * Z := by
      intro y _
      have h2 := sum_le_sum (s := univ) fun z _ => hrow y z
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, ← mul_sum, htot,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT1 hZ0)
        (by positivity : 0 ≤ κ ^ 2)
      linarith
    have h2 := sum_le_sum h1
    rw [← mul_sum, hS, sum_const, nsmul_eq_mul] at h2
    linarith
  have lo : s * (t' * (h - u) - N * (2 * u + 1)) * Z ≤ κ ^ 2 * (N * X) := by
    have h1 : ∀ y ∈ S, (t' * (h - u) - N * (2 * u + 1)) * Z ≤
        κ ^ 2 * (N * ∑ P ∈ cls l d, W P * R y P) := by
      intro y _
      have h2 := sum_le_sum (s := univ) fun z _ => hrow z y
      rw [htot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_right hT2 hZ0
      linarith
    have h2 := sum_le_sum h1
    rw [← mul_sum, ← mul_sum, ← mul_sum, hS, sum_const, nsmul_eq_mul] at h2
    linarith
  have hsplit : ∑ P ∈ cls l d, W P * (edg S T P - h / N * (s * t')) = X - h / N * (s * t') * Z := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul]; ring
  rw [hsplit]
  set μ := h / N * (s * t') with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμN : N * μ = h * (s * t') := by rw [hμ]; field_simp
  have hE := exp_sub_one_le ht
  rw [← hκ2] at hE
  have hL : exp 16 + 3 ≤ L₁ := by
    have : (1 : ℝ) ≤ exp 16 := Real.one_le_exp (by norm_num)
    unfold L₁; linarith
  have hsu : 0 ≤ s * u := by positivity
  have k1 : κ ^ 2 * (t' * u) ≤ exp 16 * (N * u) := by gcongr
  rw [abs_le]
  constructor
  · -- lower bound
    have k2 : N * (μ * Z - s * (3 * u + 1) * Z) ≤ κ ^ 2 * (N * X) := by
      refine le_trans ?_ lo
      have e1 : N * (μ * Z - s * (3 * u + 1) * Z) = (h * (s * t') - s * (N * (3 * u + 1))) * Z := by
        rw [← hμN]; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      have : s * (t' * u) ≤ s * (N * u) := by gcongr
      linarith
    have k3 : μ * Z - s * (3 * u + 1) * Z ≤ κ ^ 2 * X := by
      refine le_of_mul_le_mul_left ?_ hN'
      linarith
    by_cases hc : X ≤ μ * Z
    · have k4 : (κ ^ 2 - 1) * X ≤ L₁ * |t| * (μ * Z) :=
        mul_le_mul hE hc hX0 (mul_nonneg (by linarith [L₁_ge]) ht0)
      have k5 : s * (3 * u + 1) * Z ≤ L₁ * (s * u) * Z := by
        refine mul_le_mul_of_nonneg_right ?_ hZ0
        have : s * 1 ≤ s * u := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right L₁_ge hsu]
      linarith
    · push Not at hc
      have : 0 ≤ L₁ * (|t| * μ + s * u) * Z :=
        mul_nonneg (mul_nonneg (by linarith [L₁_ge]) (by positivity)) hZ0
      linarith
  · -- upper bound
    have k2 : N * X ≤ N * ((κ ^ 2 * μ + s * (exp 16 * u + 2 * u + 1)) * Z) := by
      refine up.trans ?_
      have e1 : N * ((κ ^ 2 * μ + s * (exp 16 * u + 2 * u + 1)) * Z) =
          (κ ^ 2 * (h * (s * t')) + s * (exp 16 * (N * u) + N * (2 * u + 1))) * Z := by
        rw [← hμN]; ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      have := mul_le_mul_of_nonneg_left k1 hs0
      linarith
    have k3 := le_of_mul_le_mul_left k2 hN'
    have k4 : (κ ^ 2 - 1) * (μ * Z) ≤ L₁ * |t| * (μ * Z) :=
      mul_le_mul_of_nonneg_right hE (mul_nonneg hμ0 hZ0)
    have k5 : s * (exp 16 * u + 2 * u + 1) * Z ≤ L₁ * (s * u) * Z := by
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      have : s * 1 ≤ s * u := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right hL hsu]
    linarith

end Rows

/-! ### Tails -/

section Tails

variable {d : Fin N → ℕ} {h u c B C : ℝ}

lemma edg_nonneg (S T : Finset (Fin N)) (P : Level N l) : 0 ≤ edg S T P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => A_nonneg _ _ _

/-- The hypotheses of the tail bounds: the window (4.1) and the size of `h`. -/
structure Hyp (d : Fin N → ℕ) (h c : ℝ) : Prop where
  two : 2 ≤ N
  c1 : 1 ≤ c
  log1 : 1 ≤ log N
  logh : c ^ 2 * log N ≤ h
  cube : h ^ 2 ≤ N
  win : ∀ i, |(d i : ℝ) - h| ≤ c * √(h * log N)

namespace Hyp

variable (H : Hyp d h c)
include H

lemma log_le : log N ≤ h := by
  have := H.log1
  nlinarith [H.logh, one_le_pow₀ H.c1 (n := 2)]
lemma h1 : 1 ≤ h := H.log1.trans H.log_le
lemma log_le_sqrt : log N ≤ √(h * log N) := by
  have h1 := H.log1
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right H.log_le (by linarith)
lemma u1 : 1 ≤ c * √(h * log N) := by
  have h1 := H.log1.trans H.log_le_sqrt
  nlinarith [H.c1]
lemma uh : c * √(h * log N) ≤ h := by
  have h1 := H.log1
  have h2 := H.h1
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith [H.logh]
lemma deg_le (i : Fin N) : (d i : ℝ) ≤ 2 * h := by linarith [(abs_le.1 (H.win i)).2, H.uh]

/-- **One rectangle.** -/
lemma rect_tail (hB : 1 ≤ B) (hC : L₁ * (4 * B + 2 * c) ≤ C) (S T : Finset (Fin N))
    (hS : 1 ≤ S.card) (hST : S.card ≤ T.card) :
    (((cls l d).filter fun P => C * √(h * (S.card * T.card) * log N) <
      |edg S T P - h / N * (S.card * T.card)|).card : ℝ) ≤
      2 * (cls l d).card * exp (-(B * T.card * log N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by have := H.two; omega : 0 < N)
  have hh := H.h1
  have hL := H.log1
  have hc := H.c1
  have hu1 := H.u1
  have huh := H.uh
  set L := log N with hLd
  set u := c * √(h * L) with hu
  have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hst : (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
  have htN : (T.card : ℝ) ≤ N := by
    have h1 : T.card ≤ N := by simpa using card_le_univ T
    exact_mod_cast h1
  set s : ℝ := (S.card : ℝ) with hsd
  set t' : ℝ := (T.card : ℝ) with htd
  set μ := h / N * (s * t') with hμ
  have ht1 : 1 ≤ t' := hs.trans hst
  have hμ0 : 0 ≤ μ := by positivity
  have hμs : μ ≤ h * s := by
    rw [hμ, div_mul_eq_mul_div, div_le_iff₀ hN]
    calc h * (s * t') ≤ h * (s * N) := by gcongr
      _ = _ := by ring
  have hL1 := L₁_ge
  have hC1 : 64 * B ≤ C := by nlinarith
  have hC0 : 0 < C := by linarith
  set q := √(h * (s * t') * L) with hq
  have hq2 : q ^ 2 = h * (s * t') * L := sq_sqrt (by positivity)
  have hq0 : 0 < q := sqrt_pos.2 (by positivity)
  have hcls0 : (0 : ℝ) ≤ (cls l d).card := Nat.cast_nonneg _
  by_cases hr : 2 * h * s < C * q
  · have : ((cls l d).filter fun P => C * q < |edg S T P - μ|) = ∅ := by
      refine filter_eq_empty_iff.2 fun P hP h1 => ?_
      have h2 : edg S T P ≤ s * (2 * h) := by
        rw [hsd, ← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun i _ => le_trans ?_ (H.deg_le i)
        rw [← mem_cls.1 hP i]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => A_nonneg _ _ _
      have h3 := edg_nonneg S T P
      have h4 : |edg S T P - μ| ≤ 2 * h * s := by
        have : 0 ≤ h * s := by positivity
        rw [abs_le]; constructor <;> linarith
      linarith
    rw [this, card_empty, Nat.cast_zero]
    positivity
  push Not at hr
  -- the parameter of the tilt
  have k1 : C * t' * L ≤ 2 * q := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < h * s)
    calc h * s * (C * t' * L) = C * q ^ 2 := by rw [hq2]; ring
      _ = (C * q) * q := by ring
      _ ≤ (2 * h * s) * q := by gcongr
      _ = _ := by ring
  set τ := 2 * B * t' * L / (C * q) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    have k2 : C * (C * t' * L) ≤ C * (2 * q) := mul_le_mul_of_nonneg_left k1 hC0.le
    have k3 : 4 * B ≤ C * C := by nlinarith
    have k4 := mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ t' * L)
    linarith
  have hτr : τ * (C * q) = 2 * B * t' * L := by rw [hτ]; field_simp
  -- the exponent
  have e1 : τ ^ 2 * μ ≤ 4 * B ^ 2 / C * (t' * L) := by
    have : τ ^ 2 * (h * s) = 4 * B ^ 2 / C ^ 2 * (t' * L) := by
      rw [hτ, div_pow, mul_pow C, hq2]; field_simp; ring
    calc τ ^ 2 * μ ≤ τ ^ 2 * (h * s) := by gcongr
      _ = 4 * B ^ 2 / C ^ 2 * (t' * L) := this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine div_le_div_of_nonneg_left (by positivity) hC0 ?_
          nlinarith
  have e2 : τ * (s * u) ≤ 2 * B * c / C * (t' * L) := by
    have k2 : s * √(h * L) ≤ q := by
      rw [hq]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_sqrt (by positivity)]
      calc s ^ 2 * (h * L) = h * (s * s) * L := by ring
        _ ≤ _ := by gcongr
    calc τ * (s * u) = τ * c * (s * √(h * L)) := by rw [hu]; ring
      _ ≤ τ * c * q := by gcongr
      _ = _ := by rw [hτ]; field_simp
  set K := L₁ * (τ ^ 2 * μ + τ * (s * u)) with hK
  have hKB : K ≤ B * t' * L := by
    have k2 : 4 * B ^ 2 / C * (t' * L) + 2 * B * c / C * (t' * L) =
        (4 * B + 2 * c) / C * (B * t' * L) := by field_simp
    calc K ≤ L₁ * ((4 * B + 2 * c) / C * (B * t' * L)) := by
          rw [← k2]; exact mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by linarith)
      _ = L₁ * (4 * B + 2 * c) / C * (B * t' * L) := by ring
      _ ≤ 1 * (B * t' * L) := by
          refine mul_le_mul_of_nonneg_right ((div_le_one hC0).2 hC) (by positivity)
      _ = _ := one_mul _
  have hNn : 0 < N := by have := H.two; omega
  have hexp : exp (K - τ * (C * q)) ≤ exp (-(B * t' * L)) := by
    rw [hτr]; exact exp_le_exp.2 (by linarith)
  have up := count_ge (cls l d) (fun P => edg S T P - μ) (t := τ) (K := K) (r := C * q) hτ0 (by
    have h1 := rect_mean (l := l) hNn H.win hu1 (by linarith) S T μ
      (t := τ) (by rwa [abs_of_nonneg hτ0])
    rw [abs_of_nonneg hτ0] at h1
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hτ0
    refine h2.trans (le_of_eq ?_)
    rw [hK]; ring)
  have lo := count_ge (cls l d) (fun P => -(edg S T P - μ)) (t := τ) (K := K) (r := C * q) hτ0 (by
    have h1 := rect_mean (l := l) hNn H.win hu1 (by linarith) S T μ
      (t := -τ) (by rwa [abs_neg, abs_of_nonneg hτ0])
    rw [abs_neg, abs_of_nonneg hτ0] at h1
    have h2 := mul_le_mul_of_nonneg_left ((neg_abs_le _).trans' (neg_le_neg h1)) hτ0
    have h3 : ∀ P : Level N l, τ * -(edg S T P - μ) = -τ * (edg S T P - μ) := fun P => by ring
    simp only [h3, mul_neg, sum_neg_distrib] at h2 ⊢
    rw [hK]
    linarith)
  have hsub : ((cls l d).filter fun P => C * q < |edg S T P - μ|) ⊆
      ((cls l d).filter fun P => C * q ≤ edg S T P - μ) ∪
        ((cls l d).filter fun P => C * q ≤ -(edg S T P - μ)) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    rw [mem_union, mem_filter, mem_filter]
    rcases lt_abs.1 h2 with h3 | h3
    · exact Or.inl ⟨h1, h3.le⟩
    · exact Or.inr ⟨h1, h3.le⟩
  have h1 : (((cls l d).filter fun P => C * q < |edg S T P - μ|).card : ℝ) ≤
      ((cls l d).filter fun P => C * q ≤ edg S T P - μ).card +
        ((cls l d).filter fun P => C * q ≤ -(edg S T P - μ)).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h2 := mul_le_mul_of_nonneg_left hexp hcls0
  linarith

omit H in
/-- A union bound over pairs, for any decidability instances. -/
lemma card_exists_le {α ι ι' : Type} [Fintype ι] [Fintype ι'] (s : Finset α) (p : ι → ι' → α → Prop)
    {b : ι → ι' → ℝ} [inst : DecidablePred fun x => ∃ i j, p i j x] [∀ i j, DecidablePred (p i j)]
    (hb : ∀ i j, ((s.filter (p i j)).card : ℝ) ≤ b i j) :
    ((s.filter fun x => ∃ i j, p i j x).card : ℝ) ≤ ∑ i, ∑ j, b i j := by
  have h1 : (s.filter fun x => ∃ i j, p i j x) ⊆
      univ.biUnion fun i => univ.biUnion fun j => s.filter (p i j) := by
    intro x hx
    obtain ⟨h1, i, j, h2⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨h1, h2⟩⟩⟩
  have h2 := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  have h3 : ((s.filter fun x => ∃ i j, p i j x).card : ℝ) ≤
      ∑ i, ∑ j, ((s.filter (p i j)).card : ℝ) := by exact_mod_cast h2
  exact h3.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j)

/-- **All rectangles.** -/
lemma rect_all (hB : 2 ≤ B) (hC : L₁ * (4 * B + 2 * c) ≤ C) :
    (((cls l d).filter fun P => ∃ S T : Finset (Fin N), C * √(h * (S.card * T.card) * log N) <
      |edg S T P - h / N * (S.card * T.card)|).card : ℝ) ≤
      2 * (cls l d).card * exp (-((B - 2) * log N)) * (exp 1 * exp 1) := by
  have hL := H.log1
  have hcls0 : (0 : ℝ) ≤ (cls l d).card := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by nlinarith [L₁_ge, H.c1]
  have one : ∀ S T : Finset (Fin N), (((cls l d).filter fun P =>
      C * √(h * (S.card * T.card) * log N) < |edg S T P - h / N * (S.card * T.card)|).card : ℝ) ≤
      2 * (cls l d).card * exp (-((B - 2) * log N)) *
        (exp (-(S.card : ℝ) * log N) * exp (-(T.card : ℝ) * log N)) := by
    have key : ∀ S T : Finset (Fin N), 1 ≤ S.card → S.card ≤ T.card → (((cls l d).filter fun P =>
        C * √(h * (S.card * T.card) * log N) < |edg S T P - h / N * (S.card * T.card)|).card : ℝ) ≤
        2 * (cls l d).card * exp (-((B - 2) * log N)) *
          (exp (-(S.card : ℝ) * log N) * exp (-(T.card : ℝ) * log N)) := by
      intro S T h1 h2
      refine (H.rect_tail (by linarith) hC S T h1 h2).trans ?_
      rw [mul_assoc (2 * ((cls l d).card : ℝ)), ← exp_add, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      have h3 : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
      have h4 : (S.card : ℝ) ≤ T.card := by exact_mod_cast h2
      have h5 : (B - 2) + S.card + T.card ≤ B * T.card := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ log N)]
    intro S T
    by_cases h0 : S.card = 0 ∨ T.card = 0
    · have h1 : ∀ P : Level N l, edg S T P - h / N * (S.card * T.card) = 0 := by
        intro P
        rcases h0 with h0 | h0
        · rw [card_eq_zero.1 h0]; simp [edg]
        · rw [card_eq_zero.1 h0]; simp [edg]
      have h2 : ((cls l d).filter fun P => C * √(h * (S.card * T.card) * log N) <
          |edg S T P - h / N * (S.card * T.card)|) = ∅ := by
        refine filter_eq_empty_iff.2 fun P _ h3 => ?_
        rw [h1, abs_zero] at h3
        exact absurd h3 (not_lt.2 (by positivity))
      rw [h2, card_empty, Nat.cast_zero]
      positivity
    · push Not at h0
      rcases le_total S.card T.card with h1 | h1
      · exact key S T (Nat.one_le_iff_ne_zero.2 h0.1) h1
      · have h2 := key T S (Nat.one_le_iff_ne_zero.2 h0.2) h1
        rw [mul_comm (exp _) (exp _)] at h2
        simp only [edg_comm T S, mul_comm (T.card : ℝ) (S.card : ℝ)] at h2
        exact h2
  refine (card_exists_le (cls l d) (fun S T P => C * √(h * (S.card * T.card) * log N) <
    |edg S T P - h / N * (S.card * T.card)|) one).trans ?_
  calc _ = 2 * (cls l d).card * exp (-((B - 2) * log N)) *
        ((∑ S : Finset (Fin N), exp (-(S.card : ℝ) * log N)) *
          ∑ T : Finset (Fin N), exp (-(T.card : ℝ) * log N)) := by
        simp only [← mul_sum, ← sum_mul]
    _ ≤ _ := by
        have h1 := weighted_sets N H.two
        have h2 : 0 ≤ ∑ T : Finset (Fin N), exp (-(T.card : ℝ) * log N) :=
          sum_nonneg fun _ _ => (exp_pos _).le
        gcongr

/-! Codegrees. -/

omit H in
lemma co_flip {x y z : Fin N} (hy : y ≠ z) (hx : outside y z x) (i : Fin N) (P : Level N l) :
    |co P x y - co (exchange hy i P) x y| ≤ 8 := by
  unfold co
  rw [← sum_sub_distrib]
  have h1 : ∀ w, |A P x w * A P y w - A (exchange hy i P) x w * A (exchange hy i P) y w| ≤
      (if w ∈ ends P.val y z i then 1 else 0) + if w = z then (1 : ℝ) else 0 := by
    intro w
    by_cases hw : outside y z w
    · rw [A_exchange_out hy i P hx hw, A_exchange_left hy i P hw, ite_eq_right hw.2, add_zero]
      split_ifs
      · rcases binary P x w with e | e <;> rcases binary P y w with e' | e' <;>
          rcases binary P z w with e'' | e'' <;> rw [e, e', e''] <;> norm_num
      · rw [sub_self, abs_zero]
    · have h3 : w = y ∨ w = z := by unfold outside at hw; tauto
      rcases h3 with rfl | rfl
      · rw [Partial.Typical.diag, Partial.Typical.diag, mul_zero, mul_zero, sub_self, abs_zero]
        positivity
      · rw [ite_eq_left (c := w = w) rfl]
        have h4 : ∀ Q : Level N l, 0 ≤ A Q x w * A Q y w ∧ A Q x w * A Q y w ≤ 1 := fun Q =>
          ⟨mul_nonneg (A_nonneg _ _ _) (A_nonneg _ _ _),
            (mul_le_of_le_one_right (A_nonneg _ _ _) (A_le_one _ _ _)).trans (A_le_one _ _ _)⟩
        have h5 := h4 P
        have h6 := h4 (exchange hy i P)
        have h7 : (0 : ℝ) ≤ if w ∈ ends P.val y w i then 1 else 0 := by split_ifs <;> norm_num
        rw [abs_le]
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => h1 w).trans ?_)
  rw [sum_add_distrib, sum_ite_eq' univ z, ite_eq_left (mem_univ z), ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ((ends P.val y z i).card : ℝ) ≤ 2 := by exact_mod_cast ends_le P.property.1 hy i
  linarith

/-- **One codegree.** -/
lemma co_tail {x y : Fin N} (hxy : x ≠ y) (hB : 0 ≤ B) :
    (((cls l d).filter fun P => (L₁ * c + B) * √(h * log N) ≤ co P x y).card : ℝ) ≤
      (cls l d).card * exp (-(B * log N)) := by
  have hN2 := H.two
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hh := H.h1
  have hL := H.log1
  have hu1 := H.u1
  have huh := H.uh
  set u := c * √(h * log N) with hu
  set W : Level N l → ℝ := fun P => exp (1 * co P x y) with hWd
  have hW : ∀ P, 0 ≤ W P := fun P => (exp_pos _).le
  set Z := ∑ P ∈ cls l d, W P with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun P _ => hW P
  have hcomm : ∀ (P : Level N l) z, co P x z = ∑ w, A P x w * A P z w := fun P z => rfl
  have hrow : ∀ z ∈ univ.erase x, ∑ P ∈ cls l d, W P * co P x y ≤
      exp 16 * ∑ P ∈ cls l d, W P * co P x z + (2 * u + 1) * Z := by
    intro z hz
    have hzx : z ≠ x := (mem_erase.1 hz).1
    have he : (1 : ℝ) ≤ exp 16 := Real.one_le_exp (by norm_num)
    by_cases hy : y = z
    · subst hy
      have h1 : 0 ≤ ∑ P ∈ cls l d, W P * co P x y := sum_nonneg fun P _ =>
        mul_nonneg (hW P) (copos P x y)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * u + 1) hZ0]
    · have ho : outside y z x := ⟨hxy, hzx.symm⟩
      have h1 := row_compare (l := l) (d := d) (W := W) (φ := fun w P => A P x w) (κ := exp 8) hy hW
        (Real.one_le_exp (by norm_num)) (fun i P => by
          simp only [hWd]
          rw [← exp_add, exp_le_exp]
          linarith [(abs_le.1 (co_flip hy ho i P)).2])
        (fun w P => A_nonneg _ _ _) (fun w P => A_le_one _ _ _)
        (fun i w P hw => A_exchange_out hy i P ho hw)
      rw [show exp 8 ^ 2 = exp 16 by rw [← exp_natCast_mul]; norm_num] at h1
      refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hZ0))
      have h1 := abs_sub_le (d y : ℝ) h (d z)
      have h2 := H.win z
      rw [abs_sub_comm] at h2
      linarith [H.win y]
  have htot : ∀ P ∈ cls l d, ∑ z ∈ univ.erase x, co P x z ≤ 4 * h ^ 2 := by
    intro P hP
    rw [co_total]
    calc _ ≤ ∑ w, A P x w * (2 * h) := by
          refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (A_nonneg _ _ _)
          rw [mem_cls.1 hP w]; linarith [H.deg_le w]
      _ = deg P x * (2 * h) := by rw [← sum_mul]; rfl
      _ ≤ (2 * h) * (2 * h) := by
          rw [mem_cls.1 hP x]; exact mul_le_mul_of_nonneg_right (H.deg_le x) (by linarith)
      _ = _ := by ring
  have hcard : ((univ.erase x).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
  set X := ∑ P ∈ cls l d, W P * co P x y with hX
  have hmean : X ≤ L₁ * u * Z := by
    have h1 := sum_le_sum hrow
    rw [sum_const, nsmul_eq_mul, hcard, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard,
      sum_comm] at h1
    have h2 : ∑ P ∈ cls l d, ∑ z ∈ univ.erase x, W P * co P x z ≤ 4 * h ^ 2 * Z := by
      rw [hZ, mul_sum]
      refine sum_le_sum fun P hP => ?_
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (htot P hP) (hW P)
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos 16).le
    have h4 : h ^ 2 ≤ (N : ℝ) * u := H.cube.trans (le_mul_of_one_le_right (by linarith) hu1)
    have h5 : (N : ℝ) * u ≤ 2 * ((N - 1) * u) := by nlinarith
    have h6 : exp 16 * (4 * h ^ 2 * Z) ≤ exp 16 * (8 * ((N - 1) * u) * Z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hZ0) (exp_pos 16).le
    have h7 : ((N : ℝ) - 1) * X ≤ (N - 1) * ((8 * exp 16 * u + 2 * u + 1) * Z) := by linarith
    have h8 := le_of_mul_le_mul_left h7 (by linarith)
    refine h8.trans (mul_le_mul_of_nonneg_right ?_ hZ0)
    have h9 : (1 : ℝ) ≤ exp 16 := Real.one_le_exp (by norm_num)
    unfold L₁
    nlinarith [mul_le_mul_of_nonneg_right h9 (by linarith : 0 ≤ u)]
  refine (count_ge (cls l d) (fun P => co P x y) (t := 1) (K := L₁ * u)
    (r := (L₁ * c + B) * √(h * log N)) zero_le_one (by rw [one_mul]; exact hmean)).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left H.log_le_sqrt hB
  rw [hu]
  linarith

/-- The packings that satisfy the bounds of Lemma 4.3. -/
def GoodL (C h : ℝ) (P : Level N l) : Prop :=
  (∀ S T : Finset (Fin N), |edg S T P - h / N * (S.card * T.card)| ≤
    C * √(h * (S.card * T.card) * log N)) ∧ ∀ x y, x ≠ y → co P x y ≤ C * √(h * log N)

/-- **Lemma 4.3 with explicit constants**, in the class of the packings with `l` blocks. -/
theorem bad_count (hB : 2 ≤ B) (hC : L₁ * (4 * B + 2 * c) ≤ C) :
    (((cls l d).filter fun P => ¬GoodL C h P).card : ℝ) ≤
      16 * (cls l d).card * exp (-((B - 2) * log N)) := by
  have hNn : 0 < N := by have := H.two; omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hNn
  have hcls0 : (0 : ℝ) ≤ (cls l d).card := Nat.cast_nonneg _
  have hsub : ((cls l d).filter fun P => ¬GoodL C h P) ⊆
      ((cls l d).filter fun P => ∃ S T : Finset (Fin N), C * √(h * (S.card * T.card) * log N) <
        |edg S T P - h / N * (S.card * T.card)|) ∪
      ((cls l d).filter fun P => ∃ x y, x ≠ y ∧ (L₁ * c + B) * √(h * log N) ≤ co P x y) := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    rw [mem_union, mem_filter, mem_filter]
    by_contra h3
    push Not at h3
    refine h2 ⟨fun S T => ?_, fun x y hxy => ?_⟩
    · exact h3.1 h1 S T
    · refine (h3.2 h1 x y hxy).le.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
      nlinarith [L₁_ge, H.c1]
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := (Nat.cast_le (α := ℝ)).2 h1
  rw [Nat.cast_add] at h2
  have h3 := H.rect_all (l := l) hB hC
  have h4 : (((cls l d).filter fun P => ∃ x y, x ≠ y ∧
      (L₁ * c + B) * √(h * log N) ≤ co P x y).card : ℝ) ≤
      (cls l d).card * exp (-((B - 2) * log N)) := by
    have h5 : ∀ x y : Fin N, (((cls l d).filter fun P => x ≠ y ∧
        (L₁ * c + B) * √(h * log N) ≤ co P x y).card : ℝ) ≤ (cls l d).card * exp (-(B * log N)) := by
      intro x y
      by_cases hxy : x = y
      · simp only [hxy, ne_eq, not_true_eq_false, false_and, filter_false, card_empty, Nat.cast_zero]
        positivity
      · simp only [ne_eq, hxy, not_false_eq_true, true_and]
        exact H.co_tail hxy (by linarith)
    refine (card_exists_le (cls l d) (fun x y P => x ≠ y ∧
      (L₁ * c + B) * √(h * log N) ≤ co P x y) h5).trans (le_of_eq ?_)
    rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have h6 : (N : ℝ) * N * exp (-(B * log N)) = exp (-((B - 2) * log N)) := by
      rw [show -((B - 2) * log N) = log N + log N + -(B * log N) by ring, exp_add, exp_add, exp_log hN]
    rw [← h6]; ring
  have h7 : exp 1 * exp 1 ≤ 7.5 := by
    have h8 := Real.exp_one_lt_d9
    have h9 := (exp_pos 1).le
    nlinarith
  have h10 : 0 ≤ (cls l d).card * exp (-((B - 2) * log N)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h7 h10]

end Hyp

end Tails

/-! ### Transfer to `Ω(∅, d)` -/

section Transfer

open StsV4.Host StsV4.Local Hyp

/-- The bounds of Lemma 4.3 for a graph, in terms of rectangles and rows. -/
structure PTests {V : Type} [Fintype V] [DecidableEq V] (C h : ℝ) (G : SimpleGraph V) : Prop where
  rect : ∀ S T : Finset V, |edgesIn G S T - h / Fintype.card V * (S.card * T.card)| ≤
    C * √(h * (S.card * T.card) * log (Fintype.card V))
  rows : ∀ u v, u ≠ v → ((nbh G u ∩ nbh G v).card : ℝ) ≤ C * √(h * log (Fintype.card V))

variable {d : Fin N → ℕ} {h c B C : ℝ}

lemma A_eq_adj (P : Level N l) (i j : Fin N) : A P i j = adj (freeLeave ⊥ P.val) i j := by
  by_cases hij : i = j
  · subst hij; rw [Partial.Typical.diag, adj_of_not (SimpleGraph.irrefl _)]
  rw [A_ne P hij]
  have h1 : (freeLeave ⊥ P.val).Adj i j ↔ ¬covered P.val i j := by
    change ((leaveGraph P.val).Adj i j ∧ ¬(⊥ : SimpleGraph (Fin N)).Adj i j) ↔ _
    rw [leaveGraph_adj]
    simp [hij, covered]
  by_cases h2 : covered P.val i j
  · rw [ite_eq_left h2, adj_of_not fun h3 => h1.1 h3 h2]
  · rw [ite_eq_right h2, adj_of (h1.2 h2)]

lemma deg_eq_freeDeg (P : Level N l) (i : Fin N) : deg P i = freeDeg ⊥ P.val i := by
  unfold deg
  simp only [A_eq_adj]
  rw [sum_adj, inter_univ, nbh, freeDeg]

lemma mem_host_iff (P : Level N l) : P.val ∈ host ⊥ d ↔ P ∈ cls l d := by
  rw [mem_host, mem_cls]
  constructor
  · rintro ⟨-, -, h3⟩ i
    rw [deg_eq_freeDeg, h3]
  · intro h1
    refine ⟨(Interop.packing_iff _).2 P.2.1, bot_le, fun i => ?_⟩
    have := h1 i
    rw [deg_eq_freeDeg] at this
    exact_mod_cast this

lemma freeDeg_bot {P : Finset (Finset (Fin N))} (i : Fin N) :
    freeDeg ⊥ P i = leaveDeg P i := by
  rw [freeDeg, leaveDeg, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp [freeLeave]

/-- All packings in `Ω(∅, d)` have the same number of blocks. -/
lemma card_of_mem_host {P : Finset (Finset (Fin N))} (hP : P ∈ host ⊥ d) :
    ∑ i, d i + 6 * P.card = N * (N - 1) := by
  obtain ⟨h1, -, h3⟩ := mem_host.1 hP
  have h4 := sum_leaveDeg_add h1
  rw [Fintype.card_fin] at h4
  rw [← h4, sum_congr rfl fun i _ => by rw [← h3 i, freeDeg_bot]]

/-- `Ω(∅, d)` is the class of the packings with `l` blocks and the leave degrees `d`. -/
lemma exists_level {P₀ : Finset (Finset (Fin N))} (h0 : P₀ ∈ host ⊥ d)
    (p : Finset (Finset (Fin N)) → Prop) [DecidablePred p]
    [DecidablePred fun P : Level N P₀.card => p P.val] :
    ((host ⊥ d).filter p).card = ((cls P₀.card d).filter fun P => p P.val).card := by
  symm
  refine card_bij (fun P _ => P.val) (fun P hP => ?_) (fun P _ Q _ h => Subtype.ext h) fun P hP => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact mem_filter.2 ⟨(mem_host_iff P).2 h1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    have h3 : P.card = P₀.card := by
      have h4 := card_of_mem_host h1
      have h5 := card_of_mem_host h0
      omega
    let Q : Level N P₀.card := ⟨P, (Interop.packing_iff _).1 (mem_host.1 h1).1, h3⟩
    exact ⟨Q, mem_filter.2 ⟨(mem_host_iff Q).1 h1, h2⟩, rfl⟩

lemma ptests_of_good {P : Level N l} (hP : GoodL C h P) : PTests C h (freeLeave ⊥ P.val) := by
  refine ⟨fun S T => ?_, fun u v huv => ?_⟩
  · have h1 := hP.1 S T
    rw [Fintype.card_fin]
    simp only [edg, A_eq_adj] at h1
    exact h1
  · have h1 := hP.2 u v huv
    rw [Fintype.card_fin]
    refine le_trans (le_of_eq ?_) h1
    unfold co
    simp only [A_eq_adj]
    rw [← sum_adj, ← sum_filter_add_sum_filter_not univ fun w => w ∈ nbh (freeLeave ⊥ P.val) v]
    have e1 : ∑ w ∈ univ.filter (fun w => ¬w ∈ nbh (freeLeave ⊥ P.val) v),
        adj (freeLeave ⊥ P.val) u w * adj (freeLeave ⊥ P.val) v w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      rw [adj_of_not (A := freeLeave ⊥ P.val) (u := v) fun h2 => (mem_filter.1 hw).2 (mem_nbh.2 h2),
        mul_zero]
    rw [e1, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun w hw => ?_
    rw [adj_of (mem_nbh.1 hw), mul_one]

/-- **Lemma 4.3 with explicit constants**, in `Ω(∅, d)`. -/
theorem host_bad (H : Hyp d h c) (hB : 2 ≤ B) (hC : L₁ * (4 * B + 2 * c) ≤ C) :
    (((host ⊥ d).filter fun P => ¬PTests C h (freeLeave ⊥ P)).card : ℝ) ≤
      16 * (host ⊥ d).card * exp (-((B - 2) * log N)) := by
  rcases (host (⊥ : SimpleGraph (Fin N)) d).eq_empty_or_nonempty with h0 | ⟨P₀, h0⟩
  · rw [h0]; simp
  have h1 := H.bad_count (l := P₀.card) hB hC
  have h2 : (host ⊥ d).card = (cls P₀.card d).card := by
    have := exists_level h0 fun _ => True
    simpa using this
  rw [h2, exists_level h0 fun P => ¬PTests C h (freeLeave ⊥ P)]
  refine le_trans ?_ h1
  refine (Nat.cast_le (α := ℝ)).2 (card_le_card fun P hP => ?_)
  rw [mem_filter] at hP ⊢
  exact ⟨hP.1, fun h3 => hP.2 (ptests_of_good h3)⟩

/-- **Large `N`.** For `h ≍ N^κ` with `κ < 1/3` all powers of `log N` are smaller than `h` and than
`N / h³`. -/
lemma large {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (M : ℝ) (p : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℝ, A₁ * (N : ℝ) ^ κ ≤ h → h ≤ A₂ * (N : ℝ) ^ κ →
      M ≤ log N ∧ M * log N ^ p ≤ h ∧ M * h ^ 3 * log N ^ p ≤ N := by
  set M' := |M| + 1 with hM'
  have hM0 : 0 < M' := by positivity
  have hMM : M ≤ M' := (le_abs_self M).trans (by linarith)
  have small : ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in Filter.atTop,
      log N ^ p ≤ e * (N : ℝ) ^ r := by
    intro r hr e he
    have h2 := (isLittleO_log_rpow_rpow_atTop (p : ℝ) hr).bound he
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h2, Filter.eventually_ge_atTop 1] with N h3 h4
    have h5 : (1 : ℝ) ≤ N := by exact_mod_cast h4
    have h6 := Real.log_nonneg h5
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h3
    exact h3
  have e1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop M)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (((e1.and (small κ h0 (A₁ / M') (by positivity))).and
    (small (1 - 3 * κ) (by linarith) (1 / (M' * A₂ ^ 3)) (by positivity))).and
      (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN h hlo hhi => ?_⟩
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast k4
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := Real.log_nonneg hN1
  have hh0 : 0 ≤ h := le_trans (by positivity) hlo
  refine ⟨k1, ?_, ?_⟩
  · calc M * log N ^ p ≤ M' * (A₁ / M' * (N : ℝ) ^ κ) := by gcongr
      _ = A₁ * (N : ℝ) ^ κ := by field_simp
      _ ≤ h := hlo
  · calc M * h ^ 3 * log N ^ p ≤ M' * (A₂ * (N : ℝ) ^ κ) ^ 3 *
          (1 / (M' * A₂ ^ 3) * (N : ℝ) ^ (1 - 3 * κ)) := by gcongr
      _ = ((N : ℝ) ^ κ) ^ 3 * (N : ℝ) ^ (1 - 3 * κ) := by field_simp
      _ = N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
          have : κ * ((3 : ℕ) : ℝ) + (1 - 3 * κ) = 1 := by push_cast; ring
          rw [this, Real.rpow_one]

/-- The hypotheses `Hyp` hold in the window (4.1) for `h ≍ N^κ`. -/
lemma hyp_of_window {κ A₁ A₂ c : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hc : 1 ≤ c) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (d : Fin N → ℕ) (h : ℝ), A₁ * (N : ℝ) ^ κ ≤ h →
      h ≤ A₂ * (N : ℝ) ^ κ → (∀ i, |(d i : ℝ) - h| ≤ c * √(h * log N)) → Hyp d h c := by
  obtain ⟨N₀, hN₀⟩ := large h0 h1 hA₁ hA₂ (c ^ 2) 1
  refine ⟨max N₀ 2, fun N hN d h hlo hhi hd => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hN₀ N ((le_max_left _ _).trans hN) h hlo hhi
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hL : 1 ≤ log N := hc2.trans k1
  rw [pow_one] at k2 k3
  have hh : 1 ≤ h := by nlinarith
  refine ⟨(le_max_right _ _).trans hN, hc, hL, k2, ?_, hd⟩
  have h2 : h ^ 2 ≤ h ^ 3 := pow_le_pow_right₀ hh (by norm_num)
  have h3 : 1 * h ^ 3 * 1 ≤ c ^ 2 * h ^ 3 * log N := by gcongr
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **The operator norm** from the rectangles. -/
lemma norm_of_ptests {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hC : 0 < C) (hh : 0 < h)
    (hN : 1 < Fintype.card V) (hG : PTests C h G) :
    ‖(Matrix.of fun u v => adj G u v - h / Fintype.card V : Matrix V V ℝ)‖ ≤
      8 * (C * √(h * log (Fintype.card V))) * log (2 * Fintype.card V) := by
  have hN' : (1 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have hL := Real.log_pos hN'
  refine norm_of_rect _ (by positivity) fun S T => ?_
  have h1 := hG.rect S T
  simp only [Matrix.of_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e : (S.card : ℝ) * (T.card * (h / Fintype.card V)) =
      h / Fintype.card V * (S.card * T.card) := by ring
  rw [e]
  refine h1.trans (le_of_eq ?_)
  rw [mul_assoc C, ← sqrt_mul (by positivity)]
  congr 2; ring

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 4.3.** Fix `0 < κ < 1/3`, the constants `A₁, A₂` in `h ≍ N^κ` and the constant `c` of the window
(4.1). For every `K` there is `C` such that for all large `N` and all lists `d` in the window, outside a
proportion `N^{-K}` of the packings in `Ω(∅, d)`,
`‖A - (h/N) J‖ ≤ C √h (log N)^{3/2}` and `|N_A(x) ∩ N_A(y)| ≤ C √(h log N)` for all `x ≠ y`. -/
theorem lemma_4_3 {κ A₁ A₂ c : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hc : 1 ≤ c) (K : ℕ) : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ,
      A₁ * (N : ℝ) ^ κ ≤ meanDeg d → meanDeg d ≤ A₂ * (N : ℝ) ^ κ →
      (∀ i, |(d i : ℝ) - meanDeg d| ≤ c * √(meanDeg d * log N)) →
      (((host ⊥ d).filter fun P => ¬(
        ‖(Matrix.of fun u v => adj (freeLeave ⊥ P) u v - meanDeg d / N : Matrix (Fin N) (Fin N) ℝ)‖ ≤
            C * √(meanDeg d) * log N ^ (3 / 2 : ℝ) ∧
          ∀ x y, x ≠ y → ((nbh (freeLeave ⊥ P) x ∩ nbh (freeLeave ⊥ P) y).card : ℝ) ≤
            C * √(meanDeg d * log N))).card : ℝ) ≤ ((N : ℝ) ^ K)⁻¹ * (host ⊥ d).card := by
  obtain ⟨N₀, hN₀⟩ := hyp_of_window h0 h1 hA₁ hA₂ hc
  set C₀ := L₁ * (4 * ((K : ℝ) + 3) + 2 * c) with hC₀
  have hL1 := L₁_ge
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨16 * C₀, max N₀ 16, by positivity, fun N hN d hlo hhi hd => ?_⟩
  have H := hN₀ N ((le_max_left _ _).trans hN) d _ hlo hhi hd
  set h := meanDeg d with hh
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hh1 := H.h1
  have hL := H.log1
  have hbad := host_bad (B := (K : ℝ) + 3) H (by linarith) le_rfl
  have hexp : 16 * exp (-(((K : ℝ) + 3 - 2) * log N)) ≤ ((N : ℝ) ^ K)⁻¹ := by
    have e1 : exp (-(((K : ℝ) + 3 - 2) * log N)) = ((N : ℝ) ^ K)⁻¹ * (N : ℝ)⁻¹ := by
      rw [show -(((K : ℝ) + 3 - 2) * log N) = -(K * log N) + -log N by ring, exp_add, exp_neg, exp_neg,
        exp_natCast_mul, exp_log hN0]
    rw [e1]
    have e2 : (0 : ℝ) < ((N : ℝ) ^ K)⁻¹ := by positivity
    have e3 : 16 * (N : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hN0]; linarith
    nlinarith
  have hsub : ((host ⊥ d).filter fun P => ¬(
      ‖(Matrix.of fun u v => adj (freeLeave ⊥ P) u v - h / N : Matrix (Fin N) (Fin N) ℝ)‖ ≤
          16 * C₀ * √h * log N ^ (3 / 2 : ℝ) ∧
        ∀ x y, x ≠ y → ((nbh (freeLeave ⊥ P) x ∩ nbh (freeLeave ⊥ P) y).card : ℝ) ≤
          16 * C₀ * √(h * log N))) ⊆
      (host ⊥ d).filter fun P => ¬PTests C₀ h (freeLeave ⊥ P) := by
    intro P hP
    obtain ⟨k1, k2⟩ := mem_filter.1 hP
    refine mem_filter.2 ⟨k1, fun hT => k2 ⟨?_, fun x y hxy => ?_⟩⟩
    · have k3 := norm_of_ptests hC₀0 (by linarith) (by rw [Fintype.card_fin]; have := H.two; omega) hT
      rw [Fintype.card_fin] at k3
      refine k3.trans ?_
      have k4 : log (2 * N) ≤ 2 * log N := by
        rw [log_mul (by norm_num) hN0.ne']; linarith [Real.log_two_lt_d9]
      have k5 : √(h * log N) * log N = √h * log N ^ (3 / 2 : ℝ) := by
        rw [sqrt_mul (by linarith), mul_assoc, sqrt_eq_rpow (log N)]
        congr 1
        nth_rewrite 2 [← rpow_one (log N)]
        rw [← rpow_add (by linarith)]
        norm_num
      calc 8 * (C₀ * √(h * log N)) * log (2 * N) ≤ 8 * (C₀ * √(h * log N)) * (2 * log N) := by gcongr
        _ = 16 * C₀ * (√(h * log N) * log N) := by ring
        _ = _ := by rw [k5]; ring
    · have k3 := hT.rows x y hxy
      rw [Fintype.card_fin] at k3
      refine k3.trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have hc0 : (0 : ℝ) ≤ (host (⊥ : SimpleGraph (Fin N)) d).card := Nat.cast_nonneg _
  calc _ ≤ (((host ⊥ d).filter fun P => ¬PTests C₀ h (freeLeave ⊥ P)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ 16 * (host ⊥ d).card * exp (-(((K : ℝ) + 3 - 2) * log N)) := hbad
    _ = 16 * exp (-(((K : ℝ) + 3 - 2) * log N)) * (host ⊥ d).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp hc0

end Transfer

end StsV4.Pinning.Concentration
end
end
