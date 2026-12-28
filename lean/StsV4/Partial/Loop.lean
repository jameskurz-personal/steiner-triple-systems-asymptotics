module

public import StsV4.Interop
public import StsV4.Prob.Finite

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Loop

open Finset PathFlips Prob.Finite
open scoped Classical

variable {N l : ℕ}

abbrev Graph (N : ℕ) := Finset (Pair N)
def triangles (N : ℕ) := (univ : Finset (Fin N)).powersetCard 3
def edges (t : Finset (Fin N)) : Graph N := univ.filter fun f => f.val ⊆ t
def Free (P : Blocks N) (F : Graph N) := ∀ f ∈ F, ¬ ∃ t ∈ P, f.val ⊆ t
def theta (p : ℝ) (P : Level N l) (e : Pair N) := leave e P / p - 1
def mon (p : ℝ) (G : Graph N) (P : Level N l) := ∏ e ∈ G, theta p P e
def Phi (l : ℕ) (G : Graph N) := uExp (mon (density N l) G (l := l))
def prob (l : ℕ) (G : Graph N) := uProb fun P : Level N l => Free P.val G
def rho (l : ℕ) (G : Graph N) := prob l G / density N l ^ G.card
def q (N l : ℕ) := 1 - density N l
def omegaStep (N l : ℕ) := (density N l - density N (l+1)) / density N (l+1)

def summand (l : ℕ) (S : Graph N) (t : Finset (Fin N)) :=
  (-1 : ℝ)^((edges t ∩ S).card) * uExp fun P : Level N l =>
    (∏ e ∈ edges t, (1 + theta (density N l) P e)) *
      mon (density N (l+1)) (S \ edges t) P

def X (l : ℕ) (S : Graph N) := (∑ t ∈ triangles N, summand l S t) / (N.choose 3 : ℝ)
def Y (l : ℕ) (S : Graph N) (e : Pair N) :=
  (∑ t ∈ triangles N with e.val ⊆ t, summand l S t) / ((N : ℝ)-2)

lemma triangle_mem {t : Finset (Fin N)} : t ∈ triangles N ↔ t.card = 3 := by
  simp [triangles]

lemma edges_mem {t : Finset (Fin N)} {f : Pair N} : f ∈ edges t ↔ f.val ⊆ t := by
  simp [edges]

lemma insert_packing {P : Blocks N} (hP : Packing P) {t : Finset (Fin N)}
    (ht : t.card = 3) (hf : Free P (edges t)) : Packing (insert t P) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ht
    exact hP.1 _ ha
  intro a ha b hb x y hxy hx hy hx' hy'
  have bad (c) (hc : c ∈ P) (u : x ∈ t) (v : y ∈ t) (i : x ∈ c) (j : y ∈ c) : False :=
    hf (pair x y hxy) (edges_mem.mpr (by simp [pair,insert_subset_iff,u,v]))
      ⟨c,hc,by simp [pair,insert_subset_iff,i,j]⟩
  rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb₁
  · rfl
  · exact (bad _ hb₁ hx hy hx' hy').elim
  · exact (bad _ ha₁ hx' hy' hx hy).elim
  · exact hP.2 _ ha₁ _ hb₁ _ _ hxy hx hy hx' hy'

lemma erase_free {P : Blocks N} (hP : Packing P) (t : Finset (Fin N)) (ht : t ∈ P) :
    Free (P.erase t) (edges t) := by
  rintro f hf ⟨s,hs,hfs⟩
  obtain ⟨a,b,h,rfl⟩ := as_pair f
  rw [edges_mem] at hf
  simp [pair,insert_subset_iff] at hf hfs
  exact (mem_erase.mp hs).1 (hP.2 _ (mem_erase.mp hs).2 _ ht a b h hfs.1 hfs.2 hf.1 hf.2)

lemma not_mem_of_free {P : Blocks N} {t : Finset (Fin N)} (ht : t.card = 3)
    (hf : Free P (edges t)) : t ∉ P := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edges t).card by rw [edges,pairs_in _ ht]; decide)
  exact fun h => hf e he ⟨t,h,edges_mem.mp he⟩

def add (P : Level N l) (t : Finset (Fin N)) (ht : t.card = 3)
    (hf : Free P.val (edges t)) : Level N (l+1) :=
  ⟨insert t P.val,insert_packing P.property.1 ht hf,
    by rw [card_insert_of_notMem (not_mem_of_free ht hf), P.property.2]⟩

lemma product_leave (P : Level N l) (F : Graph N) :
    (∏ e ∈ F, (1 + theta (density N l) P e)) =
      if Free P.val F then (density N l)⁻¹ ^ F.card else 0 := by
  split
  · rename_i h
    rw [← prod_const]
    exact prod_congr rfl fun e he => by simp [theta,leave,h e he]
  · rename_i h
    unfold Free at h
    push Not at h
    obtain ⟨e,he,t,ht,hs⟩ := h
    exact prod_eq_zero he (by simp [theta,leave,show ∃ s ∈ P.val, e.val ⊆ s from ⟨t,ht,hs⟩])

lemma mon_add (P : Level N l) (t : Finset (Fin N)) (ht : t.card = 3)
    (hf : Free P.val (edges t)) (S : Graph N) (p : ℝ) :
    mon p S (add P t ht hf) = (-1 : ℝ) ^ (edges t ∩ S).card * mon p (S \ edges t) P := by
  unfold mon
  rw [← prod_inter_mul_prod_sdiff S (edges t),inter_comm,← prod_const]
  congr 1
  · apply prod_congr rfl
    intro e he
    have h : ∃ s ∈ (add P t ht hf).val, e.val ⊆ s :=
      ⟨t,mem_insert_self ..,edges_mem.mp (mem_inter.mp he).1⟩
    simp [theta,leave,h]
  · apply prod_congr rfl
    intro e he
    have h := mt edges_mem.mpr (mem_sdiff.mp he).2
    simp [theta,leave,add,h]

lemma transfer (l : ℕ) {t : Finset (Fin N)} (ht : t.card = 3) (S : Graph N) (p : ℝ) :
    (∑ P : Level N l with Free P.val (edges t),
      (-1 : ℝ) ^ (edges t ∩ S).card * mon p (S \ edges t) P) =
    ∑ Q : Level N (l+1) with t ∈ Q.val, mon p S Q := by
  refine sum_bij (fun P h => add P t ht (mem_filter.mp h).2)
    (fun P _ => mem_filter.mpr ⟨mem_univ _,mem_insert_self ..⟩) ?_ ?_
    (fun P h => (mon_add P t ht (mem_filter.mp h).2 S p).symm)
  · intro A ha B hb h
    have eq := congrArg (fun Q : Level N (l+1) => Q.val.erase t) h
    simp only [add,erase_insert (not_mem_of_free ht (mem_filter.mp ha).2),
      erase_insert (not_mem_of_free ht (mem_filter.mp hb).2)] at eq
    exact Subtype.ext eq
  · intro Q hQ
    have h := (mem_filter.mp hQ).2
    have hp := Q.property.1
    let P : Level N l := ⟨Q.val.erase t, ⟨fun a ha => hp.1 a (mem_of_mem_erase ha),
      fun a ha b hb => hp.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩,
      by rw [card_erase_of_mem h,Q.property.2,Nat.add_sub_cancel]⟩
    exact ⟨P,mem_filter.mpr ⟨mem_univ _,erase_free hp t h⟩,Subtype.ext (insert_erase h)⟩

def factor (N l : ℕ) := (density N l)⁻¹ ^ 3 / (Fintype.card (Level N l) : ℝ)

theorem summand_eq (l : ℕ) {t : Finset (Fin N)} (ht : t.card = 3) (S : Graph N) :
    summand l S t = factor N l *
      ∑ Q : Level N (l+1) with t ∈ Q.val, mon (density N (l+1)) S Q := by
  rw [← transfer l ht, summand, uExp, factor, mul_div_assoc', mul_sum, div_mul_eq_mul_div,
    mul_sum, sum_filter]
  apply congrArg (fun x : ℝ => x / Fintype.card (Level N l))
  apply sum_congr rfl
  intro P _
  rw [product_leave,show (edges t).card = 3 from pairs_in _ ht]
  split <;> ring

lemma sum_over (l : ℕ) (S : Graph N) (D : Blocks N) (hd : D ⊆ triangles N) :
    (∑ t ∈ D, summand l S t) = factor N l * ∑ Q : Level N (l+1),
      ((D ∩ Q.val).card : ℝ) * mon (density N (l+1)) S Q := by
  rw [sum_congr rfl (fun t ht => summand_eq l (triangle_mem.mp (hd ht)) S),
    ← mul_sum]
  simp only [sum_filter]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro Q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

lemma blocks_subset (P : Level N l) : P.val ⊆ triangles N :=
  fun t ht => triangle_mem.mpr (P.property.1.1 t ht)

lemma incident (P : Level N l) (e : Pair N) :
    (((triangles N).filter (fun t => e.val ⊆ t) ∩ P.val).card : ℝ) =
      1 - leave e P := by
  have eq : (triangles N).filter (fun t => e.val ⊆ t) ∩ P.val =
      P.val.filter (fun t => e.val ⊆ t) := by
    ext t
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨blocks_subset P h.1,h.2⟩,h.1⟩⟩
  rw [eq,leave]
  split
  · rename_i h
    obtain ⟨t,ht,het⟩ := h
    have he : P.val.filter (fun s => e.val ⊆ s) = {t} := by
      ext s
      rw [mem_filter,mem_singleton]
      refine ⟨fun ⟨hs,hes⟩ => ?_,by rintro rfl; exact ⟨ht,het⟩⟩
      obtain ⟨a,b,h,rfl⟩ := as_pair e
      simp [pair,insert_subset_iff] at het hes
      exact P.property.1.2 s hs t ht a b h hes.1 hes.2 het.1 het.2
    simp [he]
  · rename_i h
    rw [filter_eq_empty_iff.mpr (fun t ht he => h ⟨t,ht,he⟩)]
    simp

def ratio (N l : ℕ) := factor N l * (l+1 : ℝ) / (N.choose 3 : ℝ)

theorem X_eq (l : ℕ) (S : Graph N) :
    X l S = ratio N l * ∑ Q : Level N (l+1), mon (density N (l+1)) S Q := by
  rw [X,sum_over l S _ (Subset.refl _)]
  have c (P : Level N (l+1)) : (triangles N ∩ P.val).card = l+1 := by
    rw [inter_eq_right.mpr (blocks_subset P),P.property.2]
  simp_rw [c]
  rw [← mul_sum,ratio]
  push_cast
  ring

lemma choose_three (hn : 3 ≤ N) :
    (N.choose 3 : ℝ) = (N:ℝ)*(N-1)*(N-2)/6 := by
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose N 3)
  norm_num [Nat.descFactorial_succ,Nat.factorial,Nat.cast_sub (show 2 ≤ N by omega),
    Nat.cast_sub (show 1 ≤ N by omega)] at a
  linarith

lemma ratio_eq (hn : 3 ≤ N) (l : ℕ) :
    ratio N l = q N (l+1) * factor N l / ((N:ℝ)-2) := by
  have n : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hn₁ : (0:ℝ) < N - 1 := by linarith
  have hn₂ : (0:ℝ) < N - 2 := by linarith
  have hn₀ : (0:ℝ) < N := by linarith
  rw [ratio,choose_three hn,q,density]
  push_cast
  field_simp
  ring

theorem Y_eq (hn : 3 ≤ N) (l : ℕ) (S : Graph N) (e : Pair N) :
    q N (l+1) * Y l S e = ratio N l * ∑ Q : Level N (l+1),
      (1 - leave e Q) * mon (density N (l+1)) S Q := by
  rw [Y,sum_over l S _ (filter_subset _ _),ratio_eq hn]
  simp_rw [incident]
  ring

/-- The closed linear identity (3.3). Both averages have the same transfer factor. -/
theorem loop [Nonempty (Level N (l+1))] (hp : 0 < density N (l+1))
    (G : Graph N) (e : Pair N) (he : e ∉ G) :
    q N (l+1) * X l G - density N (l+1) * X l (insert e G) =
      q N (l+1) * Y l G e := by
  have hn : 3 ≤ N := by
    obtain ⟨Q⟩ := ‹Nonempty (Level N (l+1))›
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < Q.val.card by rw [Q.property.2]; omega)
    simpa [Q.property.1.1 t ht] using card_le_univ t
  rw [X_eq,X_eq,Y_eq hn,mul_left_comm (q ..),mul_left_comm (density ..),← mul_sub,
    mul_sum,mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro Q _
  rw [mon,mon,prod_insert he,theta,q]
  field_simp
  ring

lemma sum_theta (hn : 2 ≤ N) (P : Level N l) (hp : density N l ≠ 0) :
    ∑ e, theta (density N l) P e = 0 := by
  simp only [theta,sum_sub_distrib,← sum_div,leave_count hn,sum_const,card_univ,
        nsmul_eq_mul,mul_one,mul_div_cancel_right₀ _ hp,sub_self]

theorem rho_count (N l : ℕ) :
    (∑ t ∈ triangles N, rho l (edges t)) =
      factor N l * (l+1 : ℝ) * Fintype.card (Level N (l+1)) := by
  have h (t : Finset (Fin N)) (ht : t ∈ triangles N) : rho l (edges t) =
      summand l ∅ t := by
    simp only [rho,prob,uProb,uExp,summand,mon,sdiff_eq_empty_iff_subset.mpr (empty_subset _),
      inter_empty,card_empty,pow_zero,one_mul,prod_empty,mul_one,product_leave]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,inv_pow]
    ring
  rw [sum_congr rfl h,sum_over l ∅ _ (Subset.refl _)]
  have c (P : Level N (l+1)) : (triangles N ∩ P.val).card = l+1 := by
    rw [inter_eq_right.mpr (blocks_subset P),P.property.2]
  simp only [c,mon,prod_empty,mul_one,sum_const,card_univ,nsmul_eq_mul]
  push_cast
  ring

/-- The common mass of the transfer at consecutive levels. -/
def massRatio (N l : ℕ) := ratio N l * Fintype.card (Level N (l+1))

theorem X_correlation [Nonempty (Level N (l+1))] (G : Graph N) :
    X l G = massRatio N l * Phi (l+1) G := by
  rw [X_eq,massRatio,Phi,uExp,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem X_empty [Nonempty (Level N (l+1))] :
    X l (∅ : Graph N) = massRatio N l := by
  have e : Phi (l+1) (∅ : Graph N) = 1 := by
    unfold Phi
    have h : mon (l := l+1) (density N (l+1)) (∅ : Graph N) = fun _ => 1 := by
      funext P
      exact Finset.prod_empty
    rw [h,constant]
  rw [X_correlation,e,mul_one]

theorem Y_correlation [Nonempty (Level N (l+1))] (hp : 0 < density N (l+1))
    (G : Graph N) (e : Pair N) (he : e ∉ G) :
    q N (l+1) * Y l G e = massRatio N l *
      (q N (l+1)*Phi (l+1) G-density N (l+1)*Phi (l+1) (insert e G)) := by
  rw [← loop hp G e he,X_correlation,X_correlation]
  ring

end StsV4.Partial.Loop
end
end
