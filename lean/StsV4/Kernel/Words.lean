module

public import Mathlib

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Kernel.Words

open Finset Real Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := Matrix ι ι ℝ

def U : Mat ι := Matrix.of fun _ _ => (Fintype.card ι : ℝ)⁻¹

def P (σ : Equiv.Perm ι) : Mat ι := Matrix.of fun i j => if σ i = j then 1 else 0

lemma perm_apply (σ : Equiv.Perm ι) (A : Mat ι) (i j : ι) :
    (P σ * A) i j = A (σ i) j := by simp [Matrix.mul_apply,P]

lemma perm_norm (σ : Equiv.Perm ι) : ‖P σ‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ofLp_toEuclideanCLM]
  simp [mulVec, dotProduct, P, Equiv.sum_comp σ (fun i => x.ofLp i^2)]

variable [Nonempty ι]

omit [DecidableEq ι] in
lemma uniform_sq : (U : Mat ι) * U = U := by
  ext i j
  simp [U, Matrix.mul_apply, Fintype.card_ne_zero]

lemma uniform_norm : ‖(U : Mat ι)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (U : Mat ι)
  rw [show (U : Mat ι)ᴴ = U by ext; simp [U], uniform_sq] at h
  nlinarith

variable {η : ℝ} {A : Mat ι}

/-- Row and column errors and the Euclidean operator estimate on a single step. -/
structure Good (η : ℝ) (A : Mat ι) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  row : ∀ i, |(∑ j, A i j)-1| ≤ η
  col : ∀ j, |(∑ i, A i j)-1| ≤ η
  op : ‖A-U‖ ≤ η

omit [Nonempty ι] in
lemma Good.permute (h : Good η A) (σ : Equiv.Perm ι) : Good η (P σ * A) := by
  constructor
  · intro i j; rw [perm_apply]; exact h.nonneg ..
  · intro i; simp_rw [perm_apply]; exact h.row _
  · intro j
    simp_rw [perm_apply]
    rw [Equiv.sum_comp σ (fun i => A i j)]
    exact h.col _
  · have e : P σ * (U : Mat ι) = U := by ext; rw [perm_apply]; rfl
    rw [← show P σ * (A-U) = P σ * A - U by rw [Matrix.mul_sub,e]]
    exact (l2_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (perm_norm σ)).trans h.op)

lemma Good.col_abs (h : Good η A) (hu : η ≤ 1) (j : ι) :
    ∑ i, |(A-U : Mat ι) i j| ≤ 3 := by
  have e : ∑ i, (U : Mat ι) i j = 1 := by simp [U,Fintype.card_ne_zero]
  calc
    _ ≤ ∑ i, (A i j + U i j) := by
      apply sum_le_sum
      intro i _
      rw [Matrix.sub_apply]
      exact (abs_sub ..).trans (by rw [abs_of_nonneg (h.nonneg ..),
        abs_of_nonneg (show 0 ≤ (U : Mat ι) i j by unfold U; simp)])
    _ ≤ _ := by rw [sum_add_distrib,e]; linarith [(abs_le.mp (h.col j)).2]

def residual (w : List (Mat ι)) := (w.map (fun A => A-U)).prod

lemma residual_norm (w : List (Mat ι)) (hw : ∀ A ∈ w, Good η A) :
    ‖residual w‖ ≤ η^w.length := by
  induction w with
  | nil => simp [residual]
  | cons A w ih =>
    have h := (hw A (by simp)).op
    simp only [List.length_cons, pow_succ', residual, List.map_cons, List.prod_cons]
    apply (l2_opNorm_mul ..).trans
    exact mul_le_mul h (ih (fun B hB => hw B (by simp [hB]))) (norm_nonneg _)
      ((norm_nonneg _).trans h)

lemma residual_columns (hu : η ≤ 1) (w : List (Mat ι)) (hn : w ≠ [])
    (hw : ∀ A ∈ w, Good η A) (j : ι) :
    |∑ i, residual w i j| ≤ 3^w.length * η := by
  induction w using List.reverseRecOn generalizing j with
  | nil => contradiction
  | append_singleton w A ih =>
    have h := hw A (by simp)
    rcases w with _|⟨B,w⟩
    · have e : ∑ i, (U : Mat ι) i j = 1 := by simp [U,Fintype.card_ne_zero]
      simp only [List.nil_append, residual, List.map_singleton, List.prod_singleton,
        Matrix.sub_apply, sum_sub_distrib,e,List.length_singleton,pow_one]
      linarith [h.col j, abs_nonneg ((∑ i, A i j)-1)]
    · let v := B::w
      have e : residual (v ++ [A]) = residual v * (A-U) := by
        simp [residual]
      rw [e, List.length_append, List.length_singleton, pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [sum_comm]
      simp_rw [← sum_mul]
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ k, (3^v.length * η) * |(A-U : Mat ι) k j| := by
          apply sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (ih (by simp) (fun C hC => hw C (List.mem_append_left _ hC)) k) (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum]
          have : 0 ≤ η := (norm_nonneg _).trans h.op
          apply (mul_le_mul_of_nonneg_left (h.col_abs hu j)
            (show 0 ≤ 3^v.length * η by positivity)).trans
          exact le_of_eq (by change _ = 3^v.length * 3 * η; ring)

lemma average_right (h : Good η A) (i j : ι) :
    |(A*U-U : Mat ι) i j| ≤ η / Fintype.card ι := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, U, Matrix.of_apply, ← sum_mul]
  rw [← sub_one_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹),
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h.row i) (by positivity)

omit [Nonempty ι] in
lemma propagate (h : Good η A) (hu : η ≤ 1) {C : Mat ι} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i j, |C i j| ≤ r) (i j : ι) : |(A*C : Mat ι) i j| ≤ 2*r := by
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ k, A i k * r)
  · apply sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (h.nonneg ..)]
    exact mul_le_mul_of_nonneg_left (hc k j) (h.nonneg ..)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h.row i)).2]) hr

/-- Separate the word made entirely of errors from terms containing an averaging step. -/
lemma correction (hu : η ≤ 1) (w : List (Mat ι)) (hn : w ≠ [])
    (hw : ∀ A ∈ w, Good η A) (i j : ι) :
    |(w.prod - residual w - U : Mat ι) i j| ≤ 4^w.length * η / Fintype.card ι := by
  induction w generalizing i j with
  | nil => contradiction
  | cons A w ih =>
    have h := hw A (by simp)
    have he : 0 ≤ η := (norm_nonneg _).trans h.op
    have ht : ∀ B ∈ w, Good η B := fun B hB => hw B (List.mem_cons_of_mem _ hB)
    by_cases e : w = []
    · subst w
      simp [residual]
      positivity
    have d : (A::w).prod - residual (A::w) - U =
        A*(w.prod-residual w-U) + (A*U-U) + U*residual w := by
      rw [List.prod_cons, show residual (A::w) = (A-U)*residual w by simp [residual],
        Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
      abel
    have col : |(U*residual w : Mat ι) i j| ≤ 3^w.length * η / Fintype.card ι := by
      simp only [Matrix.mul_apply,U,Matrix.of_apply,← mul_sum]
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹),
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (residual_columns hu w e ht j) (by positivity)
    rw [d,Matrix.add_apply,Matrix.add_apply,List.length_cons,pow_succ]
    apply (abs_add_le ..).trans
    apply (add_le_add ((abs_add_le ..).trans (add_le_add
      (propagate h hu (by positivity : 0 ≤ 4^w.length * η / Fintype.card ι)
        (fun i j => ih e ht i j) i j) (average_right h i j))) col).trans
    have a : (3:ℝ)^w.length ≤ 4^w.length := by gcongr; norm_num
    have b : (1:ℝ) ≤ 4^w.length := one_le_pow₀ (by norm_num)
    rw [← mul_div_assoc, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right a he,mul_le_mul_of_nonneg_right b he]

theorem entry (hu : η ≤ 1) (w : List (Mat ι)) (hn : w ≠ [])
    (hw : ∀ A ∈ w, Good η A) (i j : ι) :
    |w.prod i j - (Fintype.card ι : ℝ)⁻¹| ≤
      4^w.length * η / Fintype.card ι + η^w.length := by
  have h := correction hu w hn hw i j
  simp only [Matrix.sub_apply,U,Matrix.of_apply] at h
  have r := (norm_apply_le_l2_opNorm (residual w) i j).trans (residual_norm w hw)
  rw [Real.norm_eq_abs] at r
  exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h,abs_le.mp r]))

theorem operator (w : List (Mat ι)) (hn : w ≠ []) (hw : ∀ A ∈ w, Good η A) :
    ‖w.prod-U‖ ≤ (1+η)^w.length-1 := by
  induction w with
  | nil => contradiction
  | cons A w ih =>
    have h := (hw A (by simp)).op
    have he : 0 ≤ η := (norm_nonneg _).trans h
    by_cases e : w = []
    · simpa [e] using h
    have ht := ih e (fun B hB => hw B (List.mem_cons_of_mem _ hB))
    have ha : ‖A‖ ≤ 1+η := by
      have a := norm_add_le (A-U) U
      rw [sub_add_cancel] at a
      linarith [uniform_norm (ι := ι)]
    rw [List.prod_cons,List.length_cons,pow_succ,
      show A*w.prod-U = A*(w.prod-U)+(A-U)*U by
        rw [Matrix.mul_sub,Matrix.sub_mul,uniform_sq]; abel]
    apply (norm_add_le ..).trans
    apply (add_le_add ((l2_opNorm_mul ..).trans (mul_le_mul ha ht (norm_nonneg _) (by positivity)))
      ((l2_opNorm_mul ..).trans (mul_le_mul h uniform_norm (norm_nonneg _) he))).trans
    exact le_of_eq (by ring)

omit [Nonempty ι] in
lemma bilinear_le (A : Mat ι) (a b : ι → ℝ) :
    |∑ i, ∑ j, a i * A i j * b j| ≤
      √(∑ i, a i^2) * (‖A‖ * √(∑ j, b j^2)) := by
  have e := l2_opNorm_mulVec A b
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs,sq_abs] at e
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |a i|) (fun i => |(A *ᵥ b) i|)
  simp only [sq_abs,← abs_mul] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sqrt_nonneg _))
  apply le_trans _ h
  simp_rw [mul_assoc,← mul_sum]
  exact abs_sum_le_sum_abs ..

theorem bilinear (w : List (Mat ι)) (hn : w ≠ []) (hw : ∀ A ∈ w, Good η A)
    (a b : ι → ℝ) :
    |∑ i, ∑ j, a i * (w.prod i j - (Fintype.card ι : ℝ)⁻¹) * b j| ≤
      √(∑ i, a i^2) * (((1+η)^w.length-1) * √(∑ j, b j^2)) := by
  have h := bilinear_le (w.prod-U) a b
  simp only [Matrix.sub_apply, U, Matrix.of_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (operator w hn hw) (sqrt_nonneg _)) (sqrt_nonneg _))

/-- Alternating words with arbitrary permutations, including fixed-point-free involutions. -/
def alternating (w : List (Equiv.Perm ι × Mat ι)) : List (Mat ι) :=
  w.map fun p => P p.1 * p.2

theorem mixing (hu : η ≤ 1) (w : List (Equiv.Perm ι × Mat ι)) (hn : w ≠ [])
    (hw : ∀ p ∈ w, Good η p.2)
    (hl : η^w.length ≤ η / Fintype.card ι) (i j : ι) :
    |(alternating w).prod i j - (Fintype.card ι : ℝ)⁻¹| ≤
      (4^w.length+1)*η / Fintype.card ι := by
  have hg : ∀ A ∈ alternating w, Good η A := by
    intro A hA
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hA
    exact (hw p hp).permute _
  apply (entry hu _ (by simp [alternating,hn]) hg i j).trans
  rw [alternating,List.length_map,add_mul,one_mul,add_div]
  exact add_le_add le_rfl hl

omit [Nonempty ι] in
lemma right_perm (A : Mat ι) (σ : Equiv.Perm ι) (i j : ι) :
    (A * P σ) i j = A i (σ.symm j) := by
  simp [Matrix.mul_apply, P, ← σ.eq_symm_apply]

omit [Nonempty ι] in
/-- Short-word bound from an entry cap, before mixing takes effect. -/
theorem short (w : List (Mat ι)) (hn : w ≠ []) (hw : ∀ A ∈ w, Good η A)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ A ∈ w, ∀ i j, |A i j| ≤ r) (i j : ι) :
    |w.prod i j| ≤ (1+η)^(w.length-1)*r := by
  induction w generalizing i with
  | nil => contradiction
  | cons A w ih =>
    have h := hw A (by simp)
    have he : 0 ≤ η := (norm_nonneg _).trans h.op
    by_cases e : w = []
    · subst w
      simpa using hc A (by simp) i j
    rw [List.prod_cons, Matrix.mul_apply, List.length_cons,Nat.add_sub_cancel]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ k, A i k * ((1+η)^(w.length-1)*r))
    · apply sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (h.nonneg ..)]
      exact mul_le_mul_of_nonneg_left (ih e (fun B hB => hw _ (List.mem_cons_of_mem _ hB))
        (fun B hB => hc _ (List.mem_cons_of_mem _ hB)) k) (h.nonneg ..)
    rw [← sum_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr
    apply (mul_le_mul_of_nonneg_right (show ∑ k, A i k ≤ 1+η by linarith [(abs_le.mp (h.row i)).2])
      (show 0 ≤ (1+η)^(w.length-1) by positivity)).trans
    rw [← pow_succ',Nat.sub_add_cancel (List.length_pos_iff.mpr e)]

omit [Nonempty ι] in
/-- Accept the unit-vector form supplied by the rectangle lemma. -/
theorem op_of_unit (he : 0 ≤ η)
    (h : ∀ a b : ι → ℝ, ∑ i, a i^2 = 1 → ∑ i, b i^2 = 1 →
      |∑ i, ∑ j, a i * A i j * b j| ≤ η) : ‖A‖ ≤ η := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let y := (toEuclideanCLM (𝕜 := ℝ) (n := ι) A) x
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]
    positivity
  have unit (z : EuclideanSpace ℝ ι) (hz : z ≠ 0) :
      ∑ i, (z.ofLp i / ‖z‖)^2 = 1 := by
    simp_rw [div_pow, ← sum_div]
    have ez := EuclideanSpace.norm_sq_eq z
    simp only [Real.norm_eq_abs,sq_abs] at ez
    rw [← ez,div_self (by positivity)]
  have h' := h _ _ (unit y hy) (unit x hx)
  have e (i : ι) : (∑ j, y.ofLp i / ‖y‖ * A i j * (x.ofLp j / ‖x‖)) =
      (y.ofLp i)^2 / (‖y‖*‖x‖) := by
    have e' : ∑ j, A i j * x.ofLp j = y.ofLp i := by
      unfold y
      rw [ofLp_toEuclideanCLM]
      rfl
    simp_rw [show ∀ j, y.ofLp i / ‖y‖ * A i j * (x.ofLp j / ‖x‖) =
      y.ofLp i * (A i j * x.ofLp j) / (‖y‖*‖x‖) by intro j; ring]
    rw [← sum_div,← mul_sum,e',sq]
  have ey := EuclideanSpace.norm_sq_eq y
  simp only [Real.norm_eq_abs,sq_abs] at ey
  simp_rw [e,← sum_div,← ey] at h'
  have d := (div_le_iff₀ (by positivity : 0 < ‖y‖*‖x‖)).mp ((le_abs_self _).trans h')
  change ‖y‖ ≤ _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  linarith

end StsV4.Kernel.Words
end
end
