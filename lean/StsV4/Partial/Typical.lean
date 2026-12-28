module

public import StsV4.Interop
public import StsV4.Prob.Finite
public import StsV4.Kernel.Words

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Typical

open Finset PathFlips Prob.Finite
open scoped Classical

variable {N l : ℕ}

open Real PathFlips.Tilt
open scoped Matrix.Norms.L2Operator

def h (N l : ℕ) := density N l * (N-1 : ℝ)
def A (P : Level N l) (i j : Fin N) : ℝ :=
  if hij : i ≠ j then leave (pair i j hij) P else 0
def deg (P : Level N l) (i : Fin N) := ∑ j, A P i j
def co (P : Level N l) (i j : Fin N) := ∑ w, A P i w * A P j w
def centered (P : Level N l) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => A P i j - if i = j then 0 else density N l

theorem degree_eq (P : PartialSTS N l) (i : Fin N) :
    deg (Interop.levelEquiv N l P) i = leaveDeg P.val i := Interop.degree_sum P i

@[simp] lemma diag (P : Level N l) (i : Fin N) : A P i i = 0 := by simp [A]
lemma symm (P : Level N l) (i j : Fin N) : A P i j = A P j i := by
  by_cases hij : i = j
  · rw [hij]
  simp [A,hij,Ne.symm hij,pair_symm i j hij]

lemma binary (P : Level N l) (i j : Fin N) : A P i j = 0 ∨ A P i j = 1 := by
  unfold A leave
  split_ifs <;> simp

def T1 (C : ℝ) (P : Level N l) := ∀ i, |deg P i - h N l| ≤ C * √(h N l * log N)
def T2 (C : ℝ) (P : Level N l) := ∀ i j, i ≠ j →
  |co P i j - h N l * density N l| ≤ C * (√(h N l * density N l * log N) +
    log N + density N l * √(h N l * log N))
def T3 (C : ℝ) (P : Level N l) := ‖centered P‖ ≤ C * √(h N l * log N) * log N
def Event (C : ℝ) (P : Level N l) := T1 C P ∧ T2 C P ∧ T3 C P

section Probability

variable {Ω ι : Type} [Fintype Ω]

lemma prob_mono {R S : Ω → Prop} (hR : ∀ x, R x → S x) : uProb R ≤ uProb S := by
  apply Prob.Finite.mono
  intro x
  split_ifs <;> first | norm_num; done | grind

lemma union_le (s : Finset ι) (R : ι → Ω → Prop) (b : ι → ℝ)
    (hb : ∀ i ∈ s, uProb (R i) ≤ b i) :
    uProb (fun x => ∃ i ∈ s, R i x) ≤ ∑ i ∈ s, b i := by
  refine le_trans ?_ (sum_le_sum hb)
  unfold uProb
  rw [← Prob.Finite.exp_sum]
  apply Prob.Finite.mono
  intro x
  dsimp
  split
  · rename_i hx
    obtain ⟨i,hi,hx⟩ := hx
    simpa [hx] using single_le_sum (f := fun j => if R j x then (1:ℝ) else 0)
      (by intros; split <;> norm_num) hi
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma union_two (R S : Ω → Prop) :
    uProb (fun x => R x ∨ S x) ≤ uProb R + uProb S := by
  unfold uProb uExp
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  dsimp
  split_ifs <;> first | norm_num; done | grind

/-- Each coordinate changes sign under its own measure preserving reflection.
The total weighted change controls the moment generating function. -/
theorem reflected_mgf [Fintype ι] (f : Ω → ℝ) (g : ι → Ω → ℝ)
    (σ : ι → Equiv.Perm Ω) (hs : ∀ x, ∑ i, g i x = f x)
    (hr : ∀ i x, g i (σ i x) = -g i x)
    (hi : ∀ i x, σ i (σ i x) = x)
    (hv : ∀ x, ∑ i, |g i x| * |f x - f (σ i x)| ≤ 4)
    [Nonempty Ω] (t : ℝ) : uExp (fun x => exp (t*f x)) ≤ exp (t^2*8/2) := by
  let W := fun x => exp (t*f x)
  let B := fun i x => t^2 * (|g i x| * |f x - f (σ i x)|) * W x
  have point (i : ι) (x : Ω) :
      t*g i x*W x + t*g i (σ i x)*W (σ i x) ≤ B i x + B i (σ i x) := by
    unfold B
    rw [hr,hi,abs_neg,abs_sub_comm (f (σ i x))]
    have aux (a b : ℝ) : exp a - exp b ≤ |a-b| * (exp a + exp b) := by
      have e := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
      rw [← exp_add,sub_add_cancel] at e
      have m := mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (exp_pos a).le
      linarith [mul_nonneg (abs_nonneg (a-b)) (exp_pos b).le]
    have e : |W x-W (σ i x)| ≤ |t| * |f x-f (σ i x)| * (W x+W (σ i x)) := by
      rw [← abs_mul,mul_sub]
      apply abs_sub_le_iff.mpr
      refine ⟨aux _ _,?_⟩
      rw [abs_sub_comm,add_comm (W x)]
      exact aux _ _
    calc
      _ = t*g i x*(W x-W (σ i x)) := by ring
      _ ≤ |t*g i x| * |W x-W (σ i x)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans
        rw [abs_mul,← sq_abs t]
        exact le_of_eq (by ring)
  have bound (i : ι) : ∑ x, t*g i x*W x ≤ ∑ x, B i x := by
    have b := sum_le_sum (s := univ) fun x _ => point i x
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (σ i) (fun x => t*g i x*W x),
      Equiv.sum_comp (σ i) (B i)] at b
    linarith
  have ht := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_comm,sum_comm (f := B)] at ht
  simp only [← sum_mul,← mul_sum,hs] at ht
  have ht' : ∑ x, t*f x*W x ≤ ∑ x, 4*t^2*W x := by
    apply ht.trans
    apply sum_le_sum
    intro x _
    unfold B
    rw [← sum_mul,← mul_sum,mul_comm 4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv x) (sq_nonneg _))
      (exp_pos _).le
  have tan (x : Ω) : W x + 4*t^2*W x - t*f x*W x ≤ exp (t^2*8/2) := by
    have e := mul_le_mul_of_nonneg_right (add_one_le_exp (t^2*8/2-t*f x)) (exp_pos (t*f x)).le
    rw [← exp_add,sub_add_cancel] at e
    unfold W
    linarith
  have b := sum_le_sum (s := univ) fun x _ => tan x
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  change (∑ x, W x) / (Fintype.card Ω : ℝ) ≤ _
  rw [div_le_iff₀ (by positivity),mul_comm]
  linarith

end Probability

section Codegree

variable {v y z : Fin N}

def diff (v y z w : Fin N) (P : Level N l) : ℝ :=
  if outside y z w then A P v w * (A P y w - A P z w) else 0
def D (v y z : Fin N) (P : Level N l) := ∑ w, diff v y z w P
def V (v y z : Fin N) (P : Level N l) := ∑ w, |diff v y z w P|

lemma diff_bound (v y z w : Fin N) (P : Level N l) :
    |diff v y z w P| ≤ 1 := by
  unfold diff
  split
  · rcases binary P v w with h|h <;> rcases binary P y w with a|a <;>
      rcases binary P z w with b|b <;> norm_num [h,a,b]
  simp

lemma reflect (hv : outside y z v) (hy : y ≠ z) (i w : Fin N) (P : Level N l) :
    diff v y z w (exchange hy i P) =
      if w ∈ ends P.val y z i then -diff v y z w P else diff v y z w P := by
  by_cases wo : outside y z w
  · have fix : A (exchange hy i P) v w = A P v w := by
      by_cases h : v = w
      · simp [h]
      simp only [A,dite_eq_left h,leave_pair]
      change (if covered (pathFlip P.val y z i) v w then _ else _) = _
      simp [pathFlip,status (part_closed ..) wo,Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
    simp only [diff,ite_eq_left wo,fix]
    have ay (a : Fin N) (ha : a ≠ w) :
        A (exchange hy i P) a w =
        if covered P.val (if part P.val y z i w then Equiv.swap y z a else a) w then 0 else 1 := by
      rw [A,dite_eq_left ha,leave_pair]
      change (if covered (pathFlip P.val y z i) a w then _ else _) = _
      rw [pathFlip,status (part_closed ..) wo]
    rw [ay y wo.1.symm,ay z wo.2.symm]
    rw [show A P y w = _ from (dite_eq_left wo.1.symm : A P y w = leave (pair y w wo.1.symm) P),
      show A P z w = _ from (dite_eq_left wo.2.symm : A P z w = leave (pair z w wo.2.symm) P),
      leave_pair,leave_pair]
    by_cases hp : part P.val y z i w
    · by_cases he : covered P.val y w ↔ covered P.val z w
      · simp [hp,he]
      have m : w ∈ ends P.val y z i := mem_filter.mpr ⟨mem_univ _,hp,wo,he⟩
      rw [ite_eq_left m,ite_eq_left hp,ite_eq_left hp,Equiv.swap_apply_left,Equiv.swap_apply_right]
      ring
    have m : w ∉ ends P.val y z i := fun hw => hp (mem_filter.mp hw).2.1
    rw [ite_eq_right m,ite_eq_right hp,ite_eq_right hp]
  simp [diff,wo]

lemma diff_tail [Nonempty (Level N l)] (hv : outside y z v) (hy : y ≠ z)
    {t : ℝ} (ht : 0 ≤ t) :
    uProb (fun P : Level N l => t ≤ |D v y z P / √(V v y z P + 1)|) ≤
      2 * exp (-(t^2)/16) := by
  let r := fun P : Level N l => √(V v y z P + 1)
  have vp (P : Level N l) : 0 ≤ V v y z P := sum_nonneg fun _ _ => abs_nonneg _
  have rp (P : Level N l) : 0 < r P := by unfold r; have := vp P; positivity
  have inv (i) (P : Level N l) : r (exchange hy i P) = r P := by
    unfold r V
    apply congrArg Real.sqrt
    congr 1
    apply sum_congr rfl
    intro w _
    rw [reflect hv hy]
    split <;> simp
  have changeD (i) (P : Level N l) : |D v y z P-D v y z (exchange hy i P)| ≤ 4 := by
    rw [D,D,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ w : Fin N, if w ∈ ends P.val y z i then (2:ℝ) else 0)
    · apply sum_le_sum
      intro w _
      rw [reflect hv hy]
      split
      · rw [sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [diff_bound v y z w P]
      simp
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hm : ((ends P.val y z i).card : ℝ) ≤ 2 := by exact_mod_cast ends_le P.property.1 hy i
    linarith
  have mg := reflected_mgf (fun P : Level N l => D v y z P / r P)
    (fun i P => diff v y z i P / r P) (fun i => exchange hy i)
    (fun P => by rw [← sum_div]; rfl) (by
      intro i P
      rw [inv,reflect hv hy]
      split
      · rw [neg_div]
      · rename_i hn
        have hz : diff v y z i P = 0 := by
          by_cases ho : outside y z i
          · have he : covered P.val y i ↔ covered P.val z i := by
              by_contra hc
              exact hn (mem_filter.mpr ⟨mem_univ _,rfl,ho,hc⟩)
            simp [diff,ho,A,ho.1.symm,ho.2.symm,leave_pair,he]
          simp [diff,ho]
        simp [hz]) (fun i P => Subtype.ext (involution ..)) (by
      intro P
      apply le_trans (b := ∑ i, |diff v y z i P| * 4 / r P ^ 2)
      · apply sum_le_sum
        intro i _
        rw [inv,← sub_div,abs_div,abs_div,abs_of_pos (rp _),div_mul_div_comm,← sq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (changeD i P) (abs_nonneg _)) (sq_nonneg _)
      rw [← sum_div,← sum_mul,div_le_iff₀ (sq_pos_of_pos (rp P))]
      unfold r
      rw [sq_sqrt (by have := vp P; positivity)]
      unfold V
      linarith)
  simpa only [show (2:ℝ)*8=16 by norm_num] using
    subgaussian (by norm_num : (0:ℝ)<8) ht mg

lemma compare_co (P : Level N l) (_hv : outside y z v) (hy : y ≠ z) {t : ℝ}
    (ht : 0 ≤ t) (hb : |D v y z P / √(V v y z P + 1)| ≤ t) :
    |co P v y - co P v z| ≤ t * √(co P v y + co P v z + 1) + 2 := by
  have vp : 0 ≤ V v y z P := sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by positivity)] at hb
  have hu : V v y z P ≤ co P v y + co P v z := by
    rw [V,co,co,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    unfold diff
    rcases binary P v w with a|a <;> rcases binary P y w with b|b <;>
      rcases binary P z w with c|c <;> split <;> norm_num [a,b,c]
  have he : |co P v y - co P v z - D v y z P| ≤ 2 := by
    rw [co,co,D,← sum_sub_distrib,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ w : Fin N, if w ∈ ({y,z} : Finset _) then (1:ℝ) else 0)
    · apply sum_le_sum
      intro w _
      by_cases ho : outside y z w
      · simp [diff,ho,ho.1,ho.2,mul_sub]
      have m : w ∈ ({y,z} : Finset _) := by simp [outside] at *; tauto
      rw [ite_eq_left m,diff,ite_eq_right ho]
      rcases binary P v w with a|a <;> rcases binary P y w with b|b <;>
        rcases binary P z w with c|c <;> norm_num [a,b,c]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    simp [hy]
  have hdist := abs_sub_le (co P v y - co P v z) (D v y z P) 0
  simp only [sub_zero] at hdist
  linarith [mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_left hu (1:ℝ))) ht]
end Codegree

lemma apos (P : Level N l) (i j : Fin N) : 0 ≤ A P i j := by
  rcases binary P i j with e|e <;> simp [e]

lemma copos (P : Level N l) (i j : Fin N) : 0 ≤ co P i j :=
  sum_nonneg fun _ _ => mul_nonneg (apos ..) (apos ..)

lemma co_total (P : Level N l) (i : Fin N) :
    ∑ j ∈ univ.erase i, co P i j = ∑ w, A P i w * (deg P w - 1) := by
  have self : co P i i = deg P i := by
    apply sum_congr rfl
    intro w _
    rcases binary P i w with e|e <;> simp [e]
  rw [sum_erase_eq_sub (mem_univ i),self]
  unfold co
  rw [sum_comm]
  simp_rw [← mul_sum,mul_sub,mul_one]
  rw [sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [deg]
  congr 1
  exact sum_congr rfl fun j _ => symm P j w

lemma co_average {P : Level N l} {C : ℝ} (_hp : 0 < density N l)
    (hc : 0 ≤ C) (hd : T1 C P) (small : C * √(h N l * log N) ≤ h N l)
    (i : Fin N) (_hn : 1 < (N:ℝ)) :
    |(∑ j ∈ univ.erase i, co P i j) - (N-1:ℝ)*(h N l * density N l)| ≤
      (N-1:ℝ)*(3 * density N l * (C * √(h N l * log N)) + 2 * density N l) := by
  let u := C * √(h N l * log N)
  have up : 0 ≤ u := by unfold u; positivity
  have d : |deg P i - h N l| ≤ u := hd i
  have h₀ : 0 ≤ h N l := up.trans small
  have a : |(∑ w, A P i w * (deg P w-1)) - deg P i * h N l| ≤ deg P i * (u+1) := by
    rw [deg,sum_mul,← sum_sub_distrib,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro w _
    rw [← mul_sub,abs_mul,abs_of_nonneg (apos ..)]
    apply mul_le_mul_of_nonneg_left _ (apos ..)
    have e : |deg P w - h N l| ≤ u := hd w
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp e])
  rw [co_total, show (N-1:ℝ)*(h N l * density N l) = h N l * h N l by unfold h; ring,
    show (N-1:ℝ)*(3*density N l*u+2*density N l) = 3*h N l*u+2*h N l by unfold h; ring]
  have b := abs_sub_le (∑ w, A P i w * (deg P w-1)) (deg P i * h N l) (h N l*h N l)
  rw [← sub_mul,abs_mul,abs_of_nonneg h₀] at b
  have dg : deg P i ≤ 2*h N l := by change u ≤ _ at small; linarith [abs_le.mp d]
  linarith [mul_le_mul_of_nonneg_right dg (show 0 ≤ u+1 by positivity),
    mul_le_mul_of_nonneg_right d h₀]

lemma range_estimate {a b μ E t : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hm : 0 ≤ μ)
    (he : 0 ≤ E) (ht : 0 ≤ t) (hlo : min a b ≤ μ + E)
    (hd : |a-b| ≤ t * √(a+b+1)+2) :
    |a-b| ≤ 4*t*√μ + 4*E + 2*t^2 + 6 := by
  let d := |a-b|
  have dp : 0 ≤ d := abs_nonneg _
  have hh : a+b+1 ≤ 4*μ+(2*E+d+1) := by
    unfold d
    rcases min_le_iff.mp hlo with hl|hl <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  have root : √(a+b+1) ≤ 2*√μ + √(2*E+d+1) := by
    apply (sqrt_le_sqrt hh).trans
    rw [show 4*μ = (2*√μ)^2 by rw [mul_pow,sq_sqrt hm]; ring]
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (by positivity : 0 ≤ 2*E+d+1)]
    linarith [show 0 ≤ 2*√μ*√(2*E+d+1) by positivity]
  have e := sq_nonneg (t-√(2*E+d+1))
  rw [sub_sq,sq_sqrt (by positivity : 0 ≤ 2*E+d+1)] at e
  change d ≤ _ at hd ⊢
  linarith [mul_le_mul_of_nonneg_left root ht,sq_nonneg t]

def Balanced (C : ℝ) (P : Level N l) := ∀ v y z, outside y z v → y ≠ z →
  |D v y z P / √(V v y z P + 1)| ≤ C * √(log N)

theorem codegrees {P : Level N l} {C : ℝ} (hp : 0 < density N l)
    (hc : 1 ≤ C) (hd : T1 C P) (small : C * √(h N l * log N) ≤ h N l)
    (hb : Balanced C P) (hn : 1 < (N:ℝ)) (hl : 1 ≤ log N) (pu : density N l ≤ 1) :
    T2 (32*C^2) P := by
  intro i j hij
  let p := density N l
  let μ := h N l * p
  let u := √(h N l * log N)
  let E := 3*p*(C*u)+2*p
  let t := C*√(log N)
  have cp : 0 < C := by linarith
  have hp' : 0 < p := hp
  have h₀ : 0 < h N l := by unfold h; exact mul_pos hp (sub_pos.mpr hn)
  have mp : 0 ≤ μ := by unfold μ; positivity
  have ep : 0 ≤ E := by unfold E u; positivity
  have tp : 0 ≤ t := by unfold t; positivity
  let S := (univ : Finset (Fin N)).erase i
  have mem : j ∈ S := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have sc : (S.card:ℝ) = (N:ℝ)-1 := by
    have n : 1 ≤ N := by exact_mod_cast hn.le
    simp [S,card_erase_of_mem,Nat.cast_sub n]
  obtain ⟨a,ha,lo⟩ := exists_min_image S (co P i) ⟨j,mem⟩
  obtain ⟨b,hb',hi⟩ := exists_max_image S (co P i) ⟨j,mem⟩
  have avg := co_average hp cp.le hd small i hn
  change |(∑ k ∈ S, co P i k) - (N-1:ℝ)*μ| ≤ (N-1:ℝ)*E at avg
  have al : co P i a ≤ μ+E := by
    have r := sum_le_sum lo
    rw [sum_const,nsmul_eq_mul,sc] at r
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith [abs_le.mp avg]
  have bu : μ-E ≤ co P i b := by
    have r := sum_le_sum hi
    rw [sum_const,nsmul_eq_mul,sc] at r
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith [abs_le.mp avg]
  have os : outside a b i := ⟨(mem_erase.mp ha).1.symm,(mem_erase.mp hb').1.symm⟩
  have ab : |co P i a-co P i b| ≤ t*√(co P i a+co P i b+1)+2 := by
    by_cases e : a = b
    · rw [e,sub_self,abs_zero]; positivity
    exact compare_co P os e tp (hb i a b os e)
  have d := range_estimate (copos P i a) (copos P i b) mp ep tp
    ((min_le_left ..).trans al) ab
  have hj : |co P i j - μ| ≤ 4*t*√μ + 5*E + 2*t^2 + 6 := by
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp d,lo j mem,hi j mem]
  apply hj.trans
  change _ ≤ 32*C^2*(√(μ*log N)+log N+p*u)
  have lp : 0 ≤ log N := by linarith
  rw [sqrt_mul mp]
  unfold t E
  rw [mul_pow,sq_sqrt lp]
  have c₂ : C ≤ C^2 := by nlinarith
  have pp : p ≤ 1 := pu
  have up : 0 ≤ u := sqrt_nonneg _
  linarith [mul_le_mul_of_nonneg_right c₂ (show 0 ≤ √μ*√(log N) by positivity),
    mul_le_mul_of_nonneg_right c₂ (show 0 ≤ p*u by positivity),
    show 1 ≤ C^2 * log N from one_le_mul_of_one_le_of_one_le (hc.trans c₂) hl,
    show 0 ≤ C^2*√μ*√(log N) by positivity,show 0 ≤ C^2*p*u by positivity]

def hit (i j : Fin N) (f : Pair N) : ℝ := if f.val = {i,j} then 1 else 0
def coeff (S T : Finset (Fin N)) (f : Pair N) :=
  (∑ i ∈ S, ∑ j ∈ T, hit i j f) / 2

lemma hit_sum (i j : Fin N) (g : Pair N → ℝ) :
    (∑ f, hit i j f * g f) = if hij : i ≠ j then g (pair i j hij) else 0 := by
  split
  · rename_i hij
    rw [sum_eq_single (pair i j hij)]
    · simp [hit,pair]
    · intro f _ he
      simp [hit,show f.val ≠ {i,j} from fun h => he (Subtype.ext h)]
    simp
  · rename_i hij
    obtain rfl := not_ne_iff.mp hij
    apply sum_eq_zero
    intro f _
    have he : f.val ≠ {i,i} := by
      intro hc
      have := f.property
      simp [hc] at this
    rw [hit,ite_eq_right he,zero_mul]

lemma coeff_sum (S T : Finset (Fin N)) (g : Pair N → ℝ) :
    (∑ f, coeff S T f * g f) =
    (∑ i ∈ S, ∑ j ∈ T, if hij : i ≠ j then g (pair i j hij) else 0)/2 := by
  simp only [coeff,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := T),hit_sum]

lemma coeff_pos (S T : Finset (Fin N)) (f : Pair N) : 0 ≤ coeff S T f := by
  unfold coeff hit
  positivity

lemma coeff_bound (S T : Finset (Fin N)) (f : Pair N) : |coeff S T f| ≤ 1 := by
  rw [abs_of_nonneg (coeff_pos ..),coeff,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  obtain ⟨a,b,hab,rfl⟩ := as_pair f
  apply le_trans (b := ∑ i ∈ S, ((if i=a then (1:ℝ) else 0)+(if i=b then 1 else 0)))
  · apply sum_le_sum
    intro i _
    apply le_trans (b := ∑ j ∈ T, ((if i=a then if j=b then (1:ℝ) else 0 else 0)+
      (if i=b then if j=a then 1 else 0 else 0)))
    · apply sum_le_sum
      intro j _
      unfold hit pair
      simp only
      split
      · rename_i e
        have am : a ∈ ({i,j} : Finset _) := e ▸ mem_insert_self ..
        have bm : b ∈ ({i,j} : Finset _) := e ▸ by simp
        simp only [mem_insert,mem_singleton] at am bm
        split_ifs <;> first | norm_num; done | grind
      split_ifs <;> norm_num
    rw [sum_add_distrib]
    split_ifs <;> simp <;> split_ifs <;> norm_num
  rw [sum_add_distrib]
  simp only [sum_ite_eq']
  split_ifs <;> norm_num

lemma coeff_scale (hp : 0 < density N l) (S T : Finset (Fin N)) :
    scale (density N l) (coeff S T) ≤ density N l * S.card * T.card := by
  unfold scale
  simp_rw [abs_of_nonneg (coeff_pos S T _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have a := coeff_sum S T (fun _ => 1)
  simp only [mul_one] at a
  rw [a]
  apply le_trans (b := (∑ _i ∈ S, ∑ _j ∈ T, (1:ℝ))/2)
  · gcongr
    split <;> norm_num
  simp
  nlinarith [show 0 ≤ (S.card:ℝ)*T.card by positivity]

lemma stat_eq [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (S T : Finset (Fin N)) (P : Level N l) :
    stat leave (coeff S T) P - uExp (stat (leave (l := l)) (coeff S T)) =
      (∑ i ∈ S, ∑ j ∈ T, centered P i j)/2 := by
  have : Nonempty (Pair N) := Fintype.card_pos_iff.mp (by rw [pair_count]; exact Nat.choose_pos hn)
  rw [uExp,mean (by intro i x; unfold leave; split <;> norm_num)
    (leave_count hn) (packing_exchange (coeff_bound S T)) hp.le,stat,center]
  have b := coeff_sum S T (fun _ => density N l)
  rw [← sum_mul,mul_comm] at b
  rw [b,coeff_sum,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j <;> simp [centered,A,e]

lemma linear_tail [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (S T : Finset (Fin N)) {u r : ℝ} (hu : 0 < u)
    (hr : 0 ≤ r) (h₁ : r ≤ rate*u) (h₂ : r*(density N l*S.card*T.card) ≤ rate*u^2) :
    uProb (fun P : Level N l => 2*u < |∑ i ∈ S, ∑ j ∈ T, centered P i j|) ≤ 2*exp (-r) := by
  have v : 0 ≤ scale (density N l) (coeff S T) := by unfold scale; positivity
  have incl : uProb (fun P : Level N l => 2*u < |∑ i ∈ S, ∑ j ∈ T, centered P i j|) ≤
      tail (stat (leave (l := l)) (coeff S T)) u := by
    unfold tail
    rw [← prob_card]
    apply prob_mono
    intro P hP
    change u ≤ |stat leave (coeff S T) P - uExp (stat (leave (l := l)) (coeff S T))|
    rw [stat_eq hn hp,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  apply incl.trans
  rcases v.eq_or_lt with e|e
  · rw [(concentration_zero hp e.symm).2 u hu.le,ite_eq_right hu.ne']
    positivity
  apply (concentration (coeff_bound S T) hp e hu.le).trans
  gcongr
  rw [neg_mul,neg_le_neg_iff, mul_min_of_nonneg _ _ rate_pos.le]
  refine le_min ?_ h₁
  rw [← mul_div_assoc,le_div_iff₀ e]
  exact (mul_le_mul_of_nonneg_left (coeff_scale hp S T) hr).trans h₂

def Rect (C : ℝ) (P : Level N l) := ∀ S T : Finset (Fin N),
  |∑ i ∈ S, ∑ j ∈ T, centered P i j| ≤ 2*C*√(h N l * log N)*√((S.card:ℝ)*T.card)

lemma rect_norm {C : ℝ} (P : Level N l) (hc : 1 ≤ C) (hh : 0 < h N l)
    (hl : 1 ≤ log N) (hn : 1 < (N:ℝ)) (hr : Rect C P) : T3 (32*C^2) P := by
  have cp : 0 < C := by linarith
  have lp : 0 < log N := by linarith
  have np : (0:ℝ) < N := by linarith
  apply Kernel.Words.op_of_unit (by positivity)
  intro a b ha hb
  apply (rectangles_to_norm _ (by positivity : 0 < 2*C*√(h N l * log N)) hr a b ha hb).trans
  rw [log_mul (by norm_num) np.ne']
  have ll : log 2 + log N ≤ 2 * log N := by linarith [log_two_lt_d9]
  apply (mul_le_mul_of_nonneg_left ll (by positivity : 0 ≤ 8*(2*C*√(h N l * log N)))).trans
  linarith [mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith)
    (show 0 ≤ √(h N l * log N)*log N by positivity)]

lemma row_sum (P : Level N l) (i : Fin N) (hn : 2 ≤ N) :
    ∑ j, centered P i j = deg P i - h N l := by
  simp only [centered,Matrix.of_apply,sum_sub_distrib,deg,h]
  congr 1
  have e (j : Fin N) : (if i=j then (0:ℝ) else density N l) =
      if j ≠ i then density N l else 0 := by by_cases hj : i=j <;> simp [hj,eq_comm]
  simp_rw [e]
  rw [← sum_filter,show (univ.filter fun j => j ≠ i) = univ.erase i by ext; simp]
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega),Nat.cast_one,mul_comm]

lemma rect_row {C : ℝ} {P : Level N l} (hp : 0 < density N l) (hd : T1 (2*C) P)
    (small : 2*C*√(h N l * log N) ≤ h N l) (hn : 2 ≤ N)
    (S T : Finset (Fin N)) :
    |∑ i ∈ S, ∑ j ∈ T, centered P i j| ≤ 4*h N l*S.card := by
  have n : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hh : density N l*N ≤ 2*h N l := by unfold h; nlinarith
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_comm (4*h N l),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ j : Fin N, (A P i j + density N l))
  · apply le_trans (b := ∑ j ∈ T, (A P i j + density N l))
    · apply sum_le_sum
      intro j _
      rw [centered,Matrix.of_apply]
      split <;> exact (abs_sub ..).trans (by simp [abs_of_nonneg (apos ..),abs_of_pos hp,hp.le])
    exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun j _ _ => add_nonneg (apos ..) hp.le
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change deg P i + _ ≤ _
  linarith [abs_le.mp (hd i)]

lemma weighted_sets (N : ℕ) (hn : 2 ≤ N) :
    ∑ S : Finset (Fin N), exp (-(S.card:ℝ)*log N) ≤ exp 1 := by
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e (S : Finset (Fin N)) : exp (-(S.card:ℝ)*log N) = ((N:ℝ)⁻¹)^S.card := by
    rw [neg_mul,exp_neg,exp_natCast_mul,exp_log np,inv_pow]
  simp_rw [e]
  have a := Finset.prod_one_add (f := fun _ : Fin N => (N:ℝ)⁻¹) univ
  simp only [prod_const,card_univ,Fintype.card_fin,powerset_univ] at a
  rw [← a]
  apply (pow_le_pow_left₀ (by positivity) (show 1+(N:ℝ)⁻¹ ≤ exp ((N:ℝ)⁻¹) by
    linarith [add_one_le_exp ((N:ℝ)⁻¹)]) N).trans
  rw [← exp_natCast_mul,mul_inv_cancel₀ np.ne']

lemma degree_tail [Nonempty (Level N l)] {B C : ℝ}
    (hn : 2 ≤ N) (hp : 0 < density N l) (hc : 1 ≤ C) (hb : 1 ≤ B)
    (hr : 4*B ≤ rate*C) (hl : 1 ≤ log N) (hd : log N ≤ h N l) :
    uProb (fun P : Level N l => ¬ T1 (2*C) P) ≤ N*(2*exp (-(B*log N))) := by
  have lp : 0 < log N := by linarith
  have hh : 0 < h N l := lp.trans_le hd
  have cp : 0 < C := by linarith
  have bp : 0 < B := by linarith
  let u := C*√(h N l*log N)
  have a : log N ≤ √(h N l * log N) := by
    rw [le_sqrt lp.le (by positivity),sq]
    gcongr
  have n : (2:ℝ) ≤ N := by exact_mod_cast hn
  have p : density N l*N ≤ 2*h N l := by unfold h; nlinarith
  have b (i : Fin N) := linear_tail hn hp {i} univ (u := u) (r := B*log N)
    (by unfold u; positivity) (by positivity) (by
      unfold u
      rw [← mul_assoc]
      exact mul_le_mul (by linarith) a lp.le (by linarith)) (by
      simp only [card_singleton,Nat.cast_one,mul_one,card_univ,Fintype.card_fin,u,
        mul_pow,sq_sqrt (by positivity : 0 ≤ h N l*log N)]
      have e : 2*B ≤ rate*C^2 := by
        linarith [mul_le_mul_of_nonneg_left (show C ≤ C^2 by nlinarith) rate_pos.le]
      linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ B*log N by positivity),
        mul_le_mul_of_nonneg_right e (show 0 ≤ h N l * log N by positivity)])
  have z := union_le univ (fun i (P : Level N l) =>
    2*u < |∑ k ∈ ({i} : Finset _), ∑ j, centered P k j|)
    (fun _ => 2*exp (-(B*log N))) (fun i _ => b i)
  simpa [T1,row_sum _ _ hn,u,mul_assoc,not_forall] using z

lemma balanced_tail [Nonempty (Level N l)] {B C : ℝ} (hc : 1 ≤ C)
    (hl : 1 ≤ log N) (ht : 16*B ≤ C^2) :
    uProb (fun P : Level N l => ¬ Balanced C P) ≤ (N:ℝ)^3*(2*exp (-(B*log N))) := by
  let R := fun i : Fin N × Fin N × Fin N => fun P : Level N l =>
    outside i.2.1 i.2.2 i.1 ∧ i.2.1 ≠ i.2.2 ∧
      C*√(log N) < |D i.1 i.2.1 i.2.2 P / √(V i.1 i.2.1 i.2.2 P+1)|
  have b (i) (_ : i ∈ univ) : uProb (R i) ≤ 2*exp (-(B*log N)) := by
    obtain ⟨v,y,z⟩ := i
    by_cases e : outside y z v ∧ y ≠ z
    · have cp : 0 < C := by linarith
      apply (prob_mono (fun P hP => le_of_lt hP.2.2) (R := R (v,y,z))).trans
      apply (diff_tail e.1 e.2 (by positivity : 0 ≤ C*√(log N))).trans
      gcongr
      rw [mul_pow,sq_sqrt (by linarith : 0 ≤ log N)]
      linarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ log N)]
    have emp : R (v,y,z) = fun _ => False := by funext; simp [R]; tauto
    rw [emp]
    simp [uProb,uExp]
    positivity
  have a := union_le univ R (fun _ => 2*exp (-(B*log N))) b
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at a
  push_cast at a
  rw [show (N:ℝ)^3 = N*(N*(N:ℝ)) by ring]
  apply le_trans _ a
  apply prob_mono
  intro P hP
  unfold Balanced at hP
  push Not at hP
  obtain ⟨v,y,z,hv,hy,hb⟩ := hP
  exact ⟨(v,y,z),mem_univ _,hv,hy,hb⟩

lemma rect_tail [Nonempty (Level N l)] {B C : ℝ} (hn : 2 ≤ N)
    (hp : 0 < density N l) (hc : 2 ≤ C) (hb : 1 ≤ B)
    (hr : 8*B ≤ rate*C) (hl : 1 ≤ log N) (hd : log N ≤ h N l)
    (small : 2*C*√(h N l * log N) ≤ h N l) :
    uProb (fun P : Level N l => T1 (2*C) P ∧ ¬ Rect C P) ≤
      2*exp (-(B*log N))*exp 1*exp 1 := by
  let w := fun S : Finset (Fin N) => exp (-(S.card:ℝ)*log N)
  let R := fun (S T : Finset (Fin N)) (P : Level N l) => T1 (2*C) P ∧
    2*C*√(h N l * log N)*√((S.card:ℝ)*T.card) < |∑ i ∈ S, ∑ j ∈ T, centered P i j|
  have cp : 0 < C := by linarith
  have bp : 0 < B := by linarith
  have lp : 0 < log N := by linarith
  have hh : 0 < h N l := by linarith
  have bound (S T : Finset (Fin N)) :
      uProb (R S T) ≤ 2*exp (-(B*log N))*w S*w T := by
    let s : ℝ := S.card
    let t : ℝ := T.card
    let L := log N
    let H := h N l
    let r := √(H*L)*√(s*t)
    have r0 : 0 ≤ r := by unfold r; positivity
    have s0 : 0 ≤ s := by unfold s; positivity
    have t0 : 0 ≤ t := by unfold t; positivity
    have e : r^2 = H*L*(s*t) := by
      unfold r
      rw [mul_pow,sq_sqrt (mul_nonneg hh.le lp.le),sq_sqrt (by positivity)]
    by_cases hx : ∃ P, R S T P
    · obtain ⟨P,hP,hx⟩ := hx
      have tr : (∑ i ∈ S, ∑ j ∈ T, centered P i j) =
          ∑ j ∈ T, ∑ i ∈ S, centered P j i := by
        refine (Finset.sum_comm (s := S) (t := T) (f := fun i j => centered P i j)).trans ?_
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
          rw [centered,Matrix.of_apply,Matrix.of_apply,symm P i j]
          by_cases ij : i=j
          · simp [ij]
          simp [ij,Ne.symm ij]
      have a : 2*C*r < 4*H*s := by
        unfold r
        rw [← mul_assoc]
        exact hx.trans_le (rect_row hp hP small hn S T)
      have b : 2*C*r < 4*H*t := by
        unfold r
        rw [← mul_assoc]
        rw [tr] at hx
        exact hx.trans_le (rect_row hp hP small hn T S)
      have hs : r < H*s := by nlinarith
      have ht : r < H*t := by nlinarith
      have sp : 0 < s := pos_of_mul_pos_right (r0.trans_lt hs) hh.le
      have tp : 0 < t := pos_of_mul_pos_right (r0.trans_lt ht) hh.le
      have rp : 0 < r := mul_pos (sqrt_pos.2 (mul_pos hh lp)) (sqrt_pos.2 (mul_pos sp tp))
      have sl : s*L ≤ r := by
        apply le_of_mul_le_mul_left _ rp
        linarith [mul_le_mul_of_nonneg_right ht.le (mul_nonneg sp.le lp.le)]
      have tl : t*L ≤ r := by
        apply le_of_mul_le_mul_left _ rp
        linarith [mul_le_mul_of_nonneg_right hs.le (mul_nonneg tp.le lp.le)]
      have s1 : 1 ≤ s := by
        unfold s at sp ⊢
        exact_mod_cast (show 1 ≤ S.card by exact_mod_cast sp)
      have ll : L ≤ r := by nlinarith [show 0 < L from lp]
      have sn : s ≤ N := by simpa [s] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ S)
      have tn : t ≤ N := by simpa [t] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ T)
      have n : (2:ℝ) ≤ N := by exact_mod_cast hn
      have ph : density N l * N ≤ 2*H := by unfold H h; nlinarith
      have ph' : (B+s+t)*density N l ≤ 6*B*H := by
        have eh : B+s+t ≤ 3*B*N := by nlinarith
        linarith [mul_le_mul_of_nonneg_right eh hp.le,mul_le_mul_of_nonneg_left ph bp.le]
      have er : 6*B ≤ rate*C^2 := by
        linarith [mul_le_mul_of_nonneg_left (show C ≤ C^2 by nlinarith) rate_pos.le]
      have er' : (B+s+t)*L ≤ rate*(C*r) := by
        linarith [mul_le_mul_of_nonneg_left ll bp.le,mul_le_mul_of_nonneg_right hr r0,
          show r ≤ B*r by nlinarith]
      have eq : 2*exp (-(B*log N))*w S*w T = 2*exp (-((B+s+t)*L)) := by
        unfold w L s t
        rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
        congr 2
        ring
      rw [eq]
      apply le_trans _ (linear_tail hn hp S T (u := C*r) (r := (B+s+t)*L)
        (by positivity) (mul_nonneg (by positivity) lp.le) er' (by
          rw [mul_pow,e]
          change (B+s+t)*L*(density N l*s*t) ≤ _
          linarith [mul_le_mul_of_nonneg_right ph' (mul_nonneg lp.le (mul_nonneg s0 t0)),
            mul_le_mul_of_nonneg_right er (mul_nonneg hh.le (mul_nonneg lp.le (mul_nonneg s0 t0)))]))
      exact prob_mono fun Q hQ => by simpa [r,H,L,s,t,mul_assoc] using hQ.2
    have emp : R S T = fun _ => False := by funext P; exact propext (iff_false_intro (fun h => hx ⟨P,h⟩))
    rw [emp]
    simp [uProb,uExp,w]
    positivity
  have total : ∑ S, w S ≤ exp 1 := weighted_sets N hn
  have outer (S) (_ : S ∈ univ) :
      uProb (fun P => ∃ T ∈ univ, R S T P) ≤ 2*exp (-(B*log N))*w S*exp 1 := by
    apply (union_le univ _ _ (fun T _ => bound S T)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left total (by unfold w; positivity)
  apply le_trans _ ((union_le univ _ _ outer).trans (by
    rw [← sum_mul,← mul_sum]
    gcongr))
  apply prob_mono
  rintro P ⟨d,hP⟩
  unfold Rect at hP
  push Not at hP
  obtain ⟨S,T,hST⟩ := hP
  exact ⟨S,mem_univ _,T,mem_univ _,d,hST⟩

open Filter

/-- Lemma 3.9, uniform in the level. The constant multiplying the tail is absolute. -/
theorem typical (κ K : ℝ) (hk : 0 < κ) (hK : 0 < K) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ l : ℕ, [Nonempty (Level N l)] →
      (N:ℝ)^κ ≤ h N l →
      uProb (fun P : Level N l => ¬ Event C P) ≤ (4+2*exp 1*exp 1)*(N:ℝ)^(-K) := by
  let B := K+3
  let C := 2 + 16*B + 8*B/rate
  have hb : 1 ≤ B := by unfold B; linarith
  have bp : 0 < B := by linarith
  have hrp := rate_pos
  have hc : 2 ≤ C := by unfold C; linarith [show 0 < 8*B/rate by positivity]
  have cp : 0 < C := by linarith
  have hr : 8*B ≤ rate*C := by
    unfold C
    rw [mul_add rate, mul_div_cancel₀ _ hrp.ne']
    nlinarith
  have ht : 16*B ≤ C^2 := by
    have : 16*B ≤ C := by unfold C; linarith [show 0 < 8*B/rate by positivity]
    nlinarith
  have ev := ((isLittleO_log_rpow_atTop hk).bound
    (show 0 < (4*C^2)⁻¹ by positivity))
  have ev := tendsto_natCast_atTop_atTop.eventually ev
  have ev' : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  obtain ⟨N₀,e⟩ := eventually_atTop.1 ((ev.and ev').and (eventually_ge_atTop 2))
  refine ⟨32*(2*C)^2,N₀,by positivity,?_⟩
  intro N hN l inst hd
  obtain ⟨⟨b,hl⟩,hn⟩ := e N hN
  have n : (1:ℝ) < N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have lp : 0 < log N := by linarith
  have hh : 0 < h N l := lt_of_lt_of_le (by positivity) hd
  have hp : 0 < density N l := pos_of_mul_pos_left hh (sub_pos.mpr n).le
  have pu : density N l ≤ 1 := by
    unfold density
    have : (0:ℝ) < N-1 := by linarith
    exact sub_le_self _ (by positivity)
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (rpow_pos_of_pos np κ)] at b
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at b
  have d : log N ≤ h N l := by
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4*C^2 by nlinarith) lp.le]
  have sm : 2*C*√(h N l * log N) ≤ h N l := by
    apply le_of_sq_le_sq _ hh.le
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (b.trans hd) hh.le]
  have c2 : 2*C ≤ 32*(2*C)^2 := by nlinarith
  have incl : uProb (fun P : Level N l => ¬ Event (32*(2*C)^2) P) ≤
      uProb (fun P : Level N l => ¬ T1 (2*C) P ∨ ¬ Balanced C P ∨ T1 (2*C) P ∧ ¬ Rect C P) := by
    apply prob_mono
    intro P hP
    by_contra! fail
    obtain ⟨a,b',r⟩ := fail
    exact hP ⟨fun i => (a i).trans (mul_le_mul_of_nonneg_right c2 (sqrt_nonneg _)),
      codegrees hp (by linarith : 1 ≤ 2*C) a sm
        (fun v y z hv hy => (b' v y z hv hy).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))) n hl pu,
      rect_norm P (by linarith : 1 ≤ 2*C) hh hl n (fun S T => (r a S T).trans (by gcongr; linarith))⟩
  apply incl.trans
  apply (union_two ..).trans
  apply (add_le_add (degree_tail hn hp (by linarith : 1 ≤ C) hb (by linarith) hl d)
    ((union_two ..).trans (add_le_add (balanced_tail (by linarith : 1 ≤ C) hl ht)
      (rect_tail hn hp hc hb hr hl d sm)))).trans
  have eq : (N:ℝ)^3*exp (-(B*log N)) = (N:ℝ)^(-K) := by
    rw [rpow_def_of_pos np,show (N:ℝ)^3 = exp (3*log N) by
      simpa [exp_log np] using (exp_natCast_mul 3 (log N)).symm,← exp_add]
    unfold B
    congr 1
    ring
  rw [← eq]
  have n3 : (N:ℝ) ≤ (N:ℝ)^3 := by nlinarith [show 1 ≤ (N:ℝ)^2 by nlinarith]
  linarith [mul_le_mul_of_nonneg_right n3 (exp_pos (-(B*log N))).le,
    mul_le_mul_of_nonneg_right (n.le.trans n3)
      (show 0 ≤ exp (-(B*log N))*exp 1*exp 1 by positivity)]

end StsV4.Partial.Typical
end
end
