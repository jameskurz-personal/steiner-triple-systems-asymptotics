module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-!
# The switching graph on the perfect matchings of `K₆`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The fibre computation in Proposition 5.8 of *The Asymptotic Number of Steiner Triple Systems*
(v5.0, Concept DOI 10.5281/zenodo.25651760), without representation theory. A clean triple of edges has six
end points; its fibre consists of the `15` perfect matchings of these points, and two of them are
joined by a switching if and only if they have exactly one edge in common.

* `mate i` is the `i`-th perfect matching, as an involution of `Fin 6`. The list is complete:
  `exists_mate`, `mate_injective`.
* `switchAdj_iff`: adjacency means that two edges `ab, cd` are replaced by `ac, bd`.
* `B_sq`: `B² = 3 I - 2 B + 3 J`.
* `square_gap`: `‖Lψ‖² ≥ 5 ⟨ψ, Lψ⟩`, and `poincare`: `5 ∑ (ψ - mean)² ≤ ⟨ψ, Lψ⟩`.
* `diagonal_terms`: `∑_x ∑_e (∂_e ψ)² = 3 ⟨ψ, Lψ⟩`, and `cross_terms`: the sum of all products
  `∂_e ψ ∂_{e'} ψ` with `e ≠ e'` is at least `2 ⟨ψ, Lψ⟩`. Here `∂_e` collects the two switchings that
  keep the edge `e` of the matching `x`.
-/

@[expose] public section

namespace StsV4.Gap.K6

open Finset Matrix

/-- The `15` perfect matchings of `Fin 6`: `mate i a` is the partner of `a` in the `i`-th one. -/
def mate : Fin 15 → Fin 6 → Fin 6 :=
  ![![1, 0, 3, 2, 5, 4], ![1, 0, 4, 5, 2, 3], ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 5, 4], ![2, 4, 0, 5, 1, 3], ![2, 5, 0, 4, 3, 1],
    ![3, 2, 1, 0, 5, 4], ![3, 4, 5, 0, 1, 2], ![3, 5, 4, 0, 2, 1],
    ![4, 2, 1, 5, 0, 3], ![4, 3, 5, 1, 0, 2], ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0], ![5, 3, 4, 1, 2, 0], ![5, 4, 3, 2, 1, 0]]

/-- `f` is a perfect matching of `Fin 6`, given by the map to the partner. -/
def IsMatching (f : Fin 6 → Fin 6) : Prop := ∀ a, f a ≠ a ∧ f (f a) = a

instance : DecidablePred IsMatching := fun f =>
  inferInstanceAs (Decidable (∀ a, f a ≠ a ∧ f (f a) = a))

lemma mate_isMatching : ∀ i, IsMatching (mate i) := by decide +kernel

lemma mate_injective : Function.Injective mate := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
/-- A backtracking search over the partners of `0, …, 5`. -/
lemma exists_mate_aux : ∀ a : Fin 6, a ≠ 0 → ∀ b : Fin 6, b ≠ 1 → (a = 1 ↔ b = 0) →
    ∀ c : Fin 6, c ≠ 2 → (a = 2 ↔ c = 0) → (b = 2 ↔ c = 1) →
    ∀ d : Fin 6, d ≠ 3 → (a = 3 ↔ d = 0) → (b = 3 ↔ d = 1) → (c = 3 ↔ d = 2) →
    ∀ e : Fin 6, e ≠ 4 → (a = 4 ↔ e = 0) → (b = 4 ↔ e = 1) → (c = 4 ↔ e = 2) → (d = 4 ↔ e = 3) →
    ∀ g : Fin 6, g ≠ 5 → (a = 5 ↔ g = 0) → (b = 5 ↔ g = 1) → (c = 5 ↔ g = 2) → (d = 5 ↔ g = 3) →
      (e = 5 ↔ g = 4) →
    ∃ i, mate i 0 = a ∧ mate i 1 = b ∧ mate i 2 = c ∧ mate i 3 = d ∧ mate i 4 = e ∧
      mate i 5 = g := by
  decide +kernel

/-- The list `mate` contains every perfect matching of `Fin 6`. -/
theorem exists_mate (f : Fin 6 → Fin 6) (hf : IsMatching f) : ∃ i, mate i = f := by
  have h : ∀ x y, f x = y ↔ f y = x := fun x y =>
    ⟨fun h => h ▸ (hf x).2, fun h => h ▸ (hf y).2⟩
  obtain ⟨i, h0, h1, h2, h3, h4, h5⟩ := exists_mate_aux (f 0) (hf 0).1 (f 1) (hf 1).1 (h 0 1)
    (f 2) (hf 2).1 (h 0 2) (h 1 2) (f 3) (hf 3).1 (h 0 3) (h 1 3) (h 2 3)
    (f 4) (hf 4).1 (h 0 4) (h 1 4) (h 2 4) (h 3 4)
    (f 5) (hf 5).1 (h 0 5) (h 1 5) (h 2 5) (h 3 5) (h 4 5)
  refine ⟨i, funext fun x => ?_⟩
  fin_cases x <;> assumption

/-- The perfect matchings of `Fin 6` are indexed by `Fin 15`. -/
theorem existsUnique_mate (f : Fin 6 → Fin 6) (hf : IsMatching f) : ∃! i, mate i = f := by
  obtain ⟨i, hi⟩ := exists_mate f hf
  exact ⟨i, hi, fun j hj => mate_injective (hj.trans hi.symm)⟩

/-- The edges of `K₆`, as pairs `a < b`. -/
def Edge : Type := {e : Fin 6 × Fin 6 // e.1 < e.2}

instance : DecidableEq Edge := inferInstanceAs (DecidableEq {e : Fin 6 × Fin 6 // e.1 < e.2})
instance : Fintype Edge := inferInstanceAs (Fintype {e : Fin 6 × Fin 6 // e.1 < e.2})

/-- The edge `e` belongs to the matching `i`. -/
def Has (i : Fin 15) (e : Edge) : Prop := mate i e.1.1 = e.1.2

instance (i : Fin 15) (e : Edge) : Decidable (Has i e) :=
  inferInstanceAs (Decidable (mate i e.1.1 = e.1.2))

lemma card_edges : Fintype.card Edge = 15 := by decide +kernel

lemma card_has : ∀ i, (univ.filter (Has i)).card = 3 := by decide +kernel

/-- Two matchings are joined by a switching if they have exactly one edge in common. -/
def SwitchAdj (i j : Fin 15) : Prop := (univ.filter fun e => Has i e ∧ Has j e).card = 1

instance (i j : Fin 15) : Decidable (SwitchAdj i j) :=
  inferInstanceAs (Decidable ((univ.filter fun e => Has i e ∧ Has j e).card = 1))

/-- `j` arises from `i` by a switching: four different points `a, b, c, d` with the edges `ab`, `cd`
in `i` are rematched to `ac`, `bd`, and the other two points keep their partners. -/
def IsSwitch (i j : Fin 15) : Prop :=
  ∃ a b c d : Fin 6, a ≠ c ∧ a ≠ d ∧ mate i a = b ∧ mate i c = d ∧ mate j a = c ∧ mate j b = d ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → mate j x = mate i x

lemma switchAdj_iff_aux : ∀ i j : Fin 15, SwitchAdj i j ↔ ∃ a c : Fin 6, mate j a = c ∧ a ≠ c ∧
    a ≠ mate i c ∧ mate j (mate i a) = mate i c ∧
    ∀ x, x ≠ a → x ≠ mate i a → x ≠ c → x ≠ mate i c → mate j x = mate i x := by
  decide +kernel

/-- Two matchings have exactly one common edge if and only if they differ by a switching. -/
theorem switchAdj_iff (i j : Fin 15) : SwitchAdj i j ↔ IsSwitch i j := by
  rw [switchAdj_iff_aux]
  constructor
  · rintro ⟨a, c, h1, h2, h3, h4, h5⟩
    exact ⟨a, mate i a, c, mate i c, h2, h3, rfl, rfl, h1, h4, h5⟩
  · rintro ⟨a, b, c, d, h1, h2, rfl, rfl, h3, h4, h5⟩
    exact ⟨a, c, h3, h1, h2, h4, h5⟩

/-- The adjacency matrix of the switching graph. -/
def B : Matrix (Fin 15) (Fin 15) ℤ := fun i j => if SwitchAdj i j then 1 else 0

/-- The matrix with all entries `1`. -/
def J : Matrix (Fin 15) (Fin 15) ℤ := fun _ _ => 1

lemma B_symm : Bᵀ = B := by decide +kernel

lemma B_row_sum : ∀ i, ∑ j, B i j = 6 := by decide +kernel

/-- **The square of the switching matrix.** So its eigenvalues are `6`, `1` and `-3`. -/
theorem B_sq : B * B = 3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - 2 • B + 3 • J := by decide +kernel

/-- The Laplacian `L = 6 I - B`. -/
def Lap : Matrix (Fin 15) (Fin 15) ℤ := fun i j => (if i = j then 6 else 0) - B i j

/-- `36` times the projection to the eigenspace of `B` with the eigenvalue `-3`. -/
def P : Matrix (Fin 15) (Fin 15) ℤ := fun i j => (if i = j then 9 else 0) - 9 * B i j + 3

/-- The Laplacian of the switchings that keep the edge `e`. -/
def LapE (e : Edge) : Matrix (Fin 15) (Fin 15) ℤ := fun i j =>
  if Has i e ∧ Has j e then (if i = j then 2 else -1) else 0

lemma Lap_symm : Lapᵀ = Lap := by decide +kernel
lemma P_symm : Pᵀ = P := by decide +kernel
lemma LapE_symm : ∀ e, (LapE e)ᵀ = LapE e := by decide +kernel
lemma P_sq : P * P = 36 • P := by decide +kernel
lemma Lap_sq : Lap * Lap = 5 • Lap + P := by decide +kernel
lemma Lap_eq : 9 • Lap = 45 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - 3 • J + P := by decide +kernel
lemma LapE_sq : ∀ e, LapE e * LapE e = 3 • LapE e := by decide +kernel
lemma sum_LapE (i j : Fin 15) : ∑ e, LapE e i j = Lap i j := by
  have h : ∀ p : Fin 15 × Fin 15, ∑ e, LapE e p.1 p.2 = Lap p.1 p.2 := by decide +kernel
  exact h (i, j)

/-! ### Real quadratic forms -/

/-- The operator of an integer matrix on real functions. -/
def op (A : Matrix (Fin 15) (Fin 15) ℤ) (ψ : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  ∑ j, (A i j : ℝ) * ψ j

/-- The quadratic form of an integer matrix. -/
def quad (A : Matrix (Fin 15) (Fin 15) ℤ) (ψ : Fin 15 → ℝ) : ℝ := ∑ i, ψ i * op A ψ i

lemma quad_eq (A : Matrix (Fin 15) (Fin 15) ℤ) (ψ : Fin 15 → ℝ) :
    quad A ψ = ∑ i, ∑ j, (A i j : ℝ) * (ψ i * ψ j) := by
  simp only [quad, op, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma sum_op_sq {A : Matrix (Fin 15) (Fin 15) ℤ} (hA : Aᵀ = A) (ψ : Fin 15 → ℝ) :
    ∑ i, op A ψ i ^ 2 = quad (A * A) ψ := by
  have h1 : ∀ i j, A i j = A j i := fun i j => by
    conv_lhs => rw [← hA]
    rfl
  have h2 : ∀ i, op A ψ i ^ 2 = ∑ j, ∑ k, (A j i : ℝ) * A i k * (ψ j * ψ k) := by
    intro i
    rw [sq, op, sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [h1 i j]; ring
  rw [sum_congr rfl fun i _ => h2 i, quad_eq, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun i _ => by push_cast; ring

lemma quad_add (A C : Matrix (Fin 15) (Fin 15) ℤ) (ψ : Fin 15 → ℝ) :
    quad (A + C) ψ = quad A ψ + quad C ψ := by
  simp only [quad_eq, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Matrix.add_apply]; push_cast; ring

lemma quad_nsmul (n : ℕ) (A : Matrix (Fin 15) (Fin 15) ℤ) (ψ : Fin 15 → ℝ) :
    quad (n • A) ψ = n * quad A ψ := by
  simp only [quad_eq, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring

lemma quad_P_nonneg (ψ : Fin 15 → ℝ) : 0 ≤ quad P ψ := by
  have h := sum_op_sq P_symm ψ
  rw [P_sq, quad_nsmul] at h
  have h1 : 0 ≤ ∑ i, op P ψ i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  push_cast at h
  linarith

/-- The Laplacian as a sum of differences over the switchings. -/
lemma op_Lap (ψ : Fin 15 → ℝ) (i : Fin 15) :
    op Lap ψ i = ∑ j, if SwitchAdj i j then ψ i - ψ j else 0 := by
  have h1 : ∀ j, (Lap i j : ℝ) * ψ j =
      (if i = j then 6 * ψ j else 0) - (if SwitchAdj i j then ψ j else 0) := by
    intro j
    simp only [Lap, B]
    split_ifs <;> push_cast <;> ring
  have h2 : ∑ j, (if SwitchAdj i j then ψ i else 0) = 6 * ψ i := by
    have h3 : ((∑ j, B i j : ℤ) : ℝ) = 6 := by rw [B_row_sum]; norm_num
    rw [← h3]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [B]
    split_ifs <;> simp
  rw [op, sum_congr rfl fun j _ => h1 j, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ i), ← h2,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

/-- `∂_e ψ (x)`: the sum of `ψ(x) - ψ(y)` over the two switchings `x → y` that keep the edge `e` of
the matching `x`, and zero if `e` is not an edge of `x`. -/
def partialE (e : Edge) (ψ : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  if Has i e then ∑ j, if SwitchAdj i j ∧ Has j e then ψ i - ψ j else 0 else 0

lemma adj_iff_of_has : ∀ e i j, Has i e → (SwitchAdj i j ∧ Has j e ↔ i ≠ j ∧ Has j e) := by
  decide +kernel

lemma card_keep : ∀ e i, Has i e →
    (univ.filter fun j => SwitchAdj i j ∧ Has j e).card = 2 := by decide +kernel

lemma partialE_eq (e : Edge) (ψ : Fin 15 → ℝ) (i : Fin 15) : partialE e ψ i = op (LapE e) ψ i := by
  by_cases hi : Has i e
  · have h2 : ∑ j, (if SwitchAdj i j ∧ Has j e then ψ i else 0) = 2 * ψ i := by
      rw [← sum_filter, sum_const, card_keep e i hi, nsmul_eq_mul]; norm_num
    have h3 : ∀ j, (LapE e i j : ℝ) * ψ j =
        (if i = j then 2 * ψ j else 0) - (if SwitchAdj i j ∧ Has j e then ψ j else 0) := by
      intro j
      have h4 := adj_iff_of_has e i j hi
      simp only [LapE, h4, hi, true_and]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · by_cases hj : Has j e <;> simp [hij, hj]
    rw [partialE, ite_eq_left hi, op, sum_congr rfl fun j _ => h3 j, sum_sub_distrib, sum_ite_eq,
      ite_eq_left (mem_univ i), ← h2, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  · rw [partialE, ite_eq_right hi, op]
    symm
    exact sum_eq_zero fun j _ => by simp [LapE, hi]

/-- `L ψ = ∑_e ∂_e ψ`: each switching of a matching keeps exactly one edge. -/
theorem sum_partialE (ψ : Fin 15 → ℝ) (i : Fin 15) : ∑ e, partialE e ψ i = op Lap ψ i := by
  simp only [partialE_eq, op]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_LapE i j, Int.cast_sum, sum_mul]

/-! ### The fibre inequalities -/

/-- The Dirichlet form of the fibre, `½ ∑_{x ~ y} (ψ(x) - ψ(y))²`. -/
noncomputable def fibreEnergy (ψ : Fin 15 → ℝ) : ℝ :=
  (∑ i, ∑ j, if SwitchAdj i j then (ψ i - ψ j) ^ 2 else 0) / 2

lemma switchAdj_symm : ∀ i j, SwitchAdj i j ↔ SwitchAdj j i := by decide +kernel

lemma fibreEnergy_eq (ψ : Fin 15 → ℝ) : fibreEnergy ψ = quad Lap ψ := by
  have h1 : quad Lap ψ = ∑ i, ∑ j, if SwitchAdj i j then ψ i * (ψ i - ψ j) else 0 := by
    rw [quad]
    refine sum_congr rfl fun i _ => ?_
    rw [op_Lap, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have h2 : quad Lap ψ = ∑ i, ∑ j, if SwitchAdj i j then ψ j * (ψ j - ψ i) else 0 := by
    rw [h1, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [switchAdj_symm j i]
  have h3 : 2 * quad Lap ψ = ∑ i, ∑ j, if SwitchAdj i j then (ψ i - ψ j) ^ 2 else 0 := by
    calc 2 * quad Lap ψ = quad Lap ψ + quad Lap ψ := by ring
      _ = _ := by
        nth_rw 1 [h1]
        rw [h2, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [fibreEnergy, ← h3]; ring

/-- **The square estimate on the fibre:** `‖L ψ‖² ≥ 5 𝓔(ψ)`. -/
theorem square_gap (ψ : Fin 15 → ℝ) :
    5 * fibreEnergy ψ ≤ ∑ i, (∑ e, partialE e ψ i) ^ 2 := by
  rw [sum_congr rfl fun i _ => by rw [sum_partialE], sum_op_sq Lap_symm, Lap_sq, quad_add,
    quad_nsmul, fibreEnergy_eq]
  have := quad_P_nonneg ψ
  push_cast
  linarith

/-- **The Poincaré inequality on the fibre**, with the sharp constant `5`. -/
theorem poincare (ψ : Fin 15 → ℝ) :
    5 * ∑ i, (ψ i - (∑ j, ψ j) / 15) ^ 2 ≤ fibreEnergy ψ := by
  have h1 : 9 * quad Lap ψ + 3 * (∑ j, ψ j) ^ 2 = 45 * ∑ i, ψ i ^ 2 + quad P ψ := by
    have h2 : 9 • Lap + 3 • J = 45 • (1 : Matrix (Fin 15) (Fin 15) ℤ) + P := by
      rw [Lap_eq]; abel
    have h3 := congrArg (fun A => quad A ψ) h2
    simp only [quad_add, quad_nsmul] at h3
    have h4 : quad J ψ = (∑ j, ψ j) ^ 2 := by
      rw [quad_eq, sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [J]
    have h5 : quad (1 : Matrix (Fin 15) (Fin 15) ℤ) ψ = ∑ i, ψ i ^ 2 := by
      rw [quad_eq]
      refine sum_congr rfl fun i _ => ?_
      simp only [Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
        zero_mul, sum_ite_eq, mem_univ, ite_true]
      ring
    rw [h4, h5] at h3
    push_cast at h3
    exact h3
  have h6 : ∑ i, (ψ i - (∑ j, ψ j) / 15) ^ 2 = ∑ i, ψ i ^ 2 - (∑ j, ψ j) ^ 2 / 15 := by
    set s := ∑ j, ψ j with hs
    have h7 : ∀ i, (ψ i - s / 15) ^ 2 = ψ i ^ 2 - 2 * s / 15 * ψ i + s ^ 2 / 225 := fun i => by ring
    rw [sum_congr rfl fun i _ => h7 i, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h8 := quad_P_nonneg ψ
  rw [h6, fibreEnergy_eq]
  linarith

/-- **Diagonal terms:** `∑_x ∑_e (∂_e ψ(x))² = 3 𝓔(ψ)`. -/
theorem diagonal_terms (ψ : Fin 15 → ℝ) :
    ∑ i, ∑ e, partialE e ψ i ^ 2 = 3 * fibreEnergy ψ := by
  rw [sum_comm]
  have h1 : ∀ e : Edge, ∑ i, partialE e ψ i ^ 2 = 3 * ∑ i, ψ i * partialE e ψ i := by
    intro e
    simp only [partialE_eq]
    rw [sum_op_sq (LapE_symm e), LapE_sq, quad_nsmul, quad]
    push_cast; ring
  rw [sum_congr rfl fun e _ => h1 e, ← mul_sum, sum_comm, fibreEnergy_eq, quad]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_partialE]

/-- **Cross terms** (the form used in Proposition 5.8): the products of the contributions of two
different pairs in a clean triple add up to at least twice the energy of the fibre. -/
theorem cross_terms (ψ : Fin 15 → ℝ) :
    2 * fibreEnergy ψ ≤
      ∑ i, ∑ e, ∑ e' ∈ univ.erase e, partialE e ψ i * partialE e' ψ i := by
  have h1 : ∀ i, ∑ e, ∑ e' ∈ univ.erase e, partialE e ψ i * partialE e' ψ i =
      (∑ e, partialE e ψ i) ^ 2 - ∑ e, partialE e ψ i ^ 2 := by
    intro i
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← add_sum_erase _ _ (mem_univ e)]
    ring
  rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, diagonal_terms]
  linarith [square_gap ψ]

/-- The three pairs of a clean triple: only the three edges of the matching contribute. -/
lemma partialE_eq_zero {e : Edge} {i : Fin 15} (h : ¬Has i e) (ψ : Fin 15 → ℝ) :
    partialE e ψ i = 0 := by rw [partialE, ite_eq_right h]

end StsV4.Gap.K6
