module

public import StsV4.Partial.PathCount
public import StsV4.Partial.Leading

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Rare

open Finset PathFlips Prob.Finite
open scoped Classical

variable {N l : ℕ}

open Loop PathCount Typical Real Filter
variable {j m : ℕ} {x a b : Fin N} {P : Level N l} {F : Graph N}

def safe (F : Graph N) (P : Level N l) (x a b : Fin N) (j : ℕ) :=
  selectedWalks P x a b j (fun γ => Free P.val F ∧ Disjoint F (supp x a γ))

lemma safe_mem {γ : Walk N j} :
    γ ∈ safe F P x a b j ↔ Valid P x a b γ ∧ Free P.val F ∧ Disjoint F (supp x a γ) := by
  simp [safe,selectedWalks,W]

def marked (F : Graph N) (l j : ℕ) (x a b : Fin N) :=
  (univ : Finset (Level N l)).sigma (fun P => safe F P x a b j)

lemma marked_mem {γ : Walk N j} :
    (⟨P,γ⟩ : Σ _ : Level N l, Walk N j) ∈ marked F l j x a b ↔
      Valid P x a b γ ∧ Free P.val F ∧ Disjoint F (supp x a γ) := by
  simp [marked,safe_mem]

def switch (s : Σ _ : Level N l, Walk N j) (h : s ∈ marked F l j x a b) :
    Σ _ : Level N l, Walk N j :=
  ⟨toggle (marked_mem.mp h).1,rev a s.2⟩

lemma switch_mem (s : Σ _ : Level N l, Walk N j) (h : s ∈ marked F l j x a b) :
    switch s h ∈ marked F l j x b a := by
  obtain ⟨P,γ⟩ := s
  obtain ⟨v,f,d⟩ := marked_mem.mp h
  apply marked_mem.mpr
  refine ⟨v.reverse,fun e he => ?_,?_⟩
  · rw [off_support v (disjoint_left.mp d he)]
    exact f e he
  rw [← v.2.1,supp_rev]
  exact d

lemma switch_back (s : Σ _ : Level N l, Walk N j) (h : s ∈ marked F l j x a b) :
    switch _ (switch_mem s h) = s := by
  obtain ⟨P,γ⟩ := s
  let v := (marked_mem.mp h).1
  change (⟨toggle v.reverse,rev b (rev a γ)⟩ : Σ _ : Level N l, Walk N j) = ⟨P,γ⟩
  rw [toggle_twice,← v.2.1,rev_rev]

theorem balance (l j : ℕ) (F : Graph N) (x a b : Fin N) :
    ∑ P : Level N l, ((safe F P x a b j).card:ℝ) =
    ∑ P : Level N l, ((safe F P x b a j).card:ℝ) := by
  have e : (marked F l j x a b).card = (marked F l j x b a).card :=
    card_bij' switch switch switch_mem switch_mem switch_back switch_back
  simp only [marked,card_sigma] at e
  exact_mod_cast e

def ind (F : Graph N) (P : Level N l) : ℝ := if Free P.val F then 1 else 0

lemma ind_pos (F : Graph N) (P : Level N l) : 0 ≤ ind F P := by
  unfold ind; split <;> norm_num

lemma insert_ind (F : Graph N) (P : Level N l) (ha : x ≠ a) :
    ind (insert (pair x a ha) F) P = ind F P * A P x a := by
  have free : Free P.val (insert (pair x a ha) F) ↔ ¬covered P.val x a ∧ Free P.val F := by
    simp [Free,covered,pair,insert_subset_iff]
  rw [ind,ind,free_A P ha]
  split_ifs <;> first | norm_num; done | tauto

lemma safe_empty (h : ¬Free P.val F ∨ covered P.val x a ∨ ¬covered P.val x b)
    (hj : 0 < j) : safe F P x a b j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro γ m
  obtain ⟨v,f,_⟩ := safe_mem.mp m
  have := v.endpoint hj
  tauto

lemma select_mem {R : Walk N j → Prop} {γ : Walk N j} :
    γ ∈ selectedWalks P x a b j R ↔ γ ∈ W P x a b j ∧ R γ := by
  simp [selectedWalks]

lemma safe_sub : safe F P x a b j ⊆ W P x a b j :=
  fun _ h => (select_mem.mp h).1

lemma overlap {δ : ℝ} (acc : Accurate P j δ) (ha : x ≠ a) (hb : x ≠ b)
    (hf : Free P.val F) (he : pair x a ha ∉ F) (hu : ¬covered P.val x a) (hv : covered P.val x b) :
    ((W P x a b j).card : ℝ) - (safe F P x a b j).card ≤ F.card * (δ*Λ N l j) := by
  obtain ⟨t,ht,hx,hb'⟩ := hv
  have cover : W P x a b j \ safe F P x a b j ⊆
      F.biUnion fun e => selectedWalks P x a b j (fun γ => e ∈ supp x a γ) := by
    intro γ h
    obtain ⟨hγ,d⟩ := mem_sdiff.mp h
    have ne : ¬Disjoint F (supp x a γ) := fun e => d (select_mem.mpr ⟨hγ,hf,e⟩)
    obtain ⟨e,m,n⟩ := not_disjoint_iff.mp ne
    exact mem_biUnion.mpr ⟨e,m,select_mem.mpr ⟨hγ,n⟩⟩
  have s : safe F P x a b j ⊆ W P x a b j := safe_sub
  rw [← Nat.cast_sub (card_le_card s),← card_sdiff_of_subset s]
  apply le_trans (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e m
  obtain ⟨z,_,_,eq⟩ := exists_third (P.property.1.1 _ ht) hb hx hb'
  subst t
  exact (acc x a b ha hb hu ⟨_,ht,hx,hb'⟩).2 z ht e
    (fun h => he ((show e = pair x a ha from Subtype.ext h) ▸ m))
    (fun h => hf e m ⟨_,ht,h⟩)

def flow (F : Graph N) (P : Level N l) (x a b : Fin N) (j : ℕ) : ℝ :=
  ((safe F P x a b j).card : ℝ) / Λ N l j

lemma flow_approx {δ : ℝ} (acc : Accurate P j δ) (ha : x ≠ a) (hb : x ≠ b)
    (he : pair x a ha ∉ F) (hj : 0 < j) (hl : 0 < Λ N l j) (hd : 0 ≤ δ) :
    |flow F P x a b j - ind F P*A P x a*(1-A P x b)| ≤
      (F.card+1:ℝ)*δ*(ind F P*A P x a) := by
  rw [free_A P ha,free_A P hb,flow,ind]
  by_cases h : ¬Free P.val F ∨ covered P.val x a ∨ ¬covered P.val x b
  · rw [safe_empty h hj]
    rcases h with h|h|h <;> simp [h]
    split_ifs <;> positivity
  push Not at h
  obtain ⟨hf,hu,hv⟩ := h
  have e := (acc _ _ _ ha hb hu hv).1
  have d := overlap acc ha hb hf he hu hv
  have s : ((safe F P x a b j).card:ℝ) ≤ (W P x a b j).card :=
    Nat.cast_le.mpr (card_le_card safe_sub)
  rw [ite_eq_left hf,ite_eq_right hu,ite_eq_left hv,sub_zero,mul_one,mul_one,mul_one,
    div_sub_one hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp e,show 0 ≤ (F.card:ℝ)*δ*Λ N l j by positivity]

lemma flow_max (F : Graph N) (P : Level N l) (x a b : Fin N) (j : ℕ) (hl : 0 < Λ N l j) :
    0 ≤ flow F P x a b j ∧ flow F P x a b j ≤ (N:ℝ)^(2*j)/Λ N l j := by
  refine ⟨by unfold flow; positivity,div_le_div_of_nonneg_right ?_ hl.le⟩
  have a := card_le_univ (safe F P x a b j)
  simpa [Walk,Fintype.card_fun,pow_mul,sq] using (Nat.cast_le (α := ℝ)).mpr a

def gap (F : Graph N) (P : Level N l) (x a b : Fin N) (j : ℕ) :=
  ind F P*(A P x a - A P x b) - (flow F P x a b j - flow F P x b a j)

lemma gap_bound {δ : ℝ} (acc : Accurate P j δ) (ha : x ≠ a) (hb : x ≠ b)
    (he : pair x a ha ∉ F) (he' : pair x b hb ∉ F) (hj : 0 < j)
    (hl : 0 < Λ N l j) (hd : 0 ≤ δ) :
    |gap F P x a b j| ≤ (F.card+1:ℝ)*δ*(ind F P*A P x a + ind F P*A P x b) := by
  unfold gap
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (flow_approx acc ha hb he hj hl hd),
    abs_le.mp (flow_approx acc hb ha he' hj hl hd)]

def skip (F : Graph N) (x : Fin N) := insert x (Leading.vertices F)
def flux (F : Graph N) (P : Level N l) (x a b : Fin N) (j : ℕ) :=
  if b ∈ skip F x then 0 else flow F P x a b j - flow F P x b a j

def residual (F : Graph N) (P : Level N l) (x a : Fin N) (j : ℕ) :=
  ind F P * (A P x a - density N l) - (∑ b, flux F P x a b j) / N

lemma residual_mean (ha : x ≠ a) (F : Graph N) (l j : ℕ) :
    uExp (fun P : Level N l => residual F P x a j) =
    prob l (insert (pair x a ha) F) - density N l*prob l F := by
  have z (b : Fin N) : (∑ P : Level N l, flux F P x a b j) = 0 := by
    by_cases e : b ∈ skip F x
    · simp [flux,e]
    simp only [flux,ite_eq_right e,flow,sum_sub_distrib,← sum_div,balance l j F x a b,sub_self]
  change _ = uExp (ind (insert (pair x a ha) F) (l := l)) - density N l*uExp (ind F (l := l))
  unfold residual uExp
  rw [sum_sub_distrib,← sum_div,sum_comm (s := univ) (t := univ) (f := fun P b => flux F P x a b j)]
  simp only [z,sum_const_zero,zero_div,sub_zero,insert_ind,mul_sub,sum_sub_distrib,← sum_mul]
  ring

lemma skip_size (F : Graph N) (x : Fin N) :
    ((skip F x).card:ℝ) ≤ 2*F.card+1 := by
  have c : (Leading.vertices F).card ≤ 2*F.card := by
    apply card_biUnion_le.trans
    simp [fun e : Pair N => e.property,mul_comm]
  exact_mod_cast (card_insert_le x (Leading.vertices F)).trans (Nat.add_le_add_right c _)

variable {t D : ℝ}

lemma residual_good (ha : x ≠ a) (he : pair x a ha ∉ F) (hj : 0 < j)
    (hl : 0 < Λ N l j) (hp : 0 < density N l) (hn : 0 < (N:ℝ))
    (ht : 0 < t) (tu : t ≤ 1) (hD : 0 ≤ D) (hF : F.card ≤ m)
    (sm : 1 ≤ t*(density N l*N))
    (deg_ok : |deg P x-density N l*N| ≤ 2*t*(density N l*N))
    (acc : Accurate P j (D*t)) :
    |residual F P x a j| ≤ (3*(m+1:ℝ)*D+2*m+3)*t *
      (ind F P*A P x a + density N l*ind F P) := by
  have d : (F.card:ℝ) ≤ m := by exact_mod_cast hF
  have im := ind_pos F P
  have ap := apos P x a
  let c := ((m:ℝ)+1)*(D*t)
  have cp : 0 ≤ c := by unfold c; positivity
  have point (b : Fin N) :
      |ind F P*(A P x a - A P x b) - flux F P x a b j| ≤
      c*(ind F P*A P x a + ind F P*A P x b) + (if b ∈ skip F x then ind F P else 0) := by
    by_cases e : b ∈ skip F x
    · rw [flux,ite_eq_left e,ite_eq_left e,sub_zero,abs_mul,abs_of_nonneg im]
      have h : |A P x a-A P x b| ≤ 1 := by
        rcases binary P x a with h|h <;> rcases binary P x b with g|g <;> norm_num [h,g]
      have bp := apos P x b
      linarith [mul_le_mul_of_nonneg_left h im,
        show 0 ≤ c*(ind F P*A P x a+ind F P*A P x b) by positivity]
    have hb : x ≠ b := fun g => e (g ▸ mem_insert_self ..)
    have off : pair x b hb ∉ F := fun g =>
      e (mem_insert_of_mem (mem_biUnion.mpr ⟨_,g,by simp [pair]⟩))
    rw [flux,ite_eq_right e,ite_eq_right e,add_zero]
    apply (gap_bound acc ha hb he off hj hl (by positivity)).trans
    have bp := apos P x b
    unfold c
    gcongr
  have sum := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := univ) fun b _ => point b)
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at sum
  have sk : (skip F x).card * ind F P ≤ (2*(m:ℝ)+1)*(t*(density N l*N))*ind F P := by
    apply mul_le_mul_of_nonneg_right _ im
    exact (skip_size F x).trans (by nlinarith)
  have dg : deg P x ≤ 3*(density N l*N) := by
    nlinarith [abs_le.mp deg_ok, mul_le_mul_of_nonneg_right tu (show 0 ≤ density N l*N by positivity)]
  have dev := mul_le_mul_of_nonneg_left deg_ok im
  have dh := mul_le_mul_of_nonneg_left dg (mul_nonneg cp im)
  apply le_of_mul_le_mul_right _ hn
  conv_lhs => rw [← abs_of_pos hn,← abs_mul]
  rw [residual,sub_mul,div_mul_cancel₀ _ hn.ne']
  unfold c at sum dh
  unfold deg at dev dh
  have extra : 0 ≤ ((m:ℝ)+1)*t*ind F P*A P x a*N := by positivity
  have extra' := mul_nonneg extra hD
  apply abs_le.mpr
  rw [← abs_of_nonneg im,← abs_mul,abs_of_nonneg im] at dev
  constructor <;> linarith [abs_le.mp sum,abs_le.mp dev,
    show 0 ≤ t*ind F P*A P x a*N by positivity]

lemma residual_bad (F : Graph N) (P : Level N l) (x a : Fin N)
    (hl : 0 < Λ N l j) (hn : 0 < (N:ℝ)) (hp : 0 < density N l) (pu : density N l ≤ 1) :
    |residual F P x a j| ≤ 1+((N:ℝ)^(2*j))/Λ N l j := by
  have b (z : Fin N) : |flux F P x a z j| ≤ (N:ℝ)^(2*j)/Λ N l j := by
    unfold flux
    split
    · rw [abs_zero]; positivity
    apply abs_le.mpr
    constructor <;> linarith [flow_max F P x a z j hl,flow_max F P x z a j hl]
  have s := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := univ) fun z _ => b z)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  unfold residual
  apply (abs_sub ..).trans
  apply add_le_add
  · unfold ind
    split
    · rw [one_mul]
      rcases binary P x a with e|e <;> rw [e] <;> exact abs_le.mpr (by constructor <;> linarith)
    norm_num
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm]
  exact s

def B (m : ℕ) (D : ℝ) := 3*(m+1:ℝ)*D+2*m+3
def tailCost (N l j : ℕ) := 1+((N:ℝ)^(2*j))/Λ N l j

lemma Regime_bounds {c : ℝ} {L : ℕ} (r : Regime N l c t L) :
    0 < (N:ℝ) ∧ density N l ≤ 1 ∧ 1 ≤ t*(density N l*N) ∧
    1 ≤ density N l*q N l*N ∧ (∀ j, (N:ℝ)⁻¹ ≤ Λ N l j) ∧
    ∀ P : Level N l, Event c P → ∀ x,
      |deg P x-density N l*N| ≤ 2*t*(density N l*N) := by
  have n : (0:ℝ) < N := by linarith [r.hn]
  have p := r.hp
  have h₀ : 0 < h N l := by linarith [r.lp,r.hl]
  have q' := r.hq
  have hq : density N l+q N l=1 := by unfold q; ring
  have pu : density N l ≤ 1 := by linarith
  have hN : h N l = density N l*N-density N l := by unfold h; ring
  have b : h N l*q N l ≤ density N l*N := by nlinarith
  have t' := r.ep
  have u : 32*PathCount.error N l c ≤ t*(density N l*N) :=
    r.small.trans (mul_le_mul_of_nonneg_left b t'.le)
  have e := r.unit.1
  have g : 1 ≤ density N l*q N l*N := by
    linarith [r.small,mul_le_mul_of_nonneg_right r.eu (mul_nonneg h₀.le q'.le),
      mul_le_mul_of_nonneg_right (show h N l ≤ density N l*N by linarith) q'.le]
  refine ⟨n,pu,by linarith,g,?_,?_⟩
  · intro j
    rw [Λ,← one_div]
    apply (div_le_div_of_nonneg_right (one_le_pow₀ g) n.le).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  intro P ev x
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ((ev.1 x).trans r.unit.2.1)]

lemma one_step {c : ℝ} {L : ℕ} (r : Regime N l c t L)
    (hj : 0 < j) (hd : 0 ≤ D) (acc : ∀ P : Level N l, Event c P → Accurate P j (D*t))
    (ha : x ≠ a) (he : pair x a ha ∉ F) (hF : F.card ≤ m) :
    |prob l (insert (pair x a ha) F)-density N l*prob l F| ≤
      B m D*t*(prob l (insert (pair x a ha) F)+density N l*prob l F) +
      tailCost N l j*uProb (fun P : Level N l => ¬Event c P) := by
  obtain ⟨hn,pu,sm,_,ll,ok⟩ := Regime_bounds r
  have hl : 0 < Λ N l j := lt_of_lt_of_le (by positivity) (ll j)
  have t' := r.ep
  let G := insert (pair x a ha) F
  let f := fun P : Level N l => ind G P+density N l*ind F P
  have b (P : Level N l) : |residual F P x a j| ≤ B m D*t*f P +
      tailCost N l j*(if ¬Event c P then 1 else 0) := by
    by_cases ev : Event c P
    · simp only [ev,not_true_eq_false,ite_false,mul_zero,add_zero,f,G,insert_ind]
      exact residual_good ha he hj hl r.hp hn t' r.eu hd hF sm (ok P ev x) (acc P ev)
    rw [ite_eq_left ev,mul_one]
    have pos := r.hp
    have u := ind_pos G P
    have v := ind_pos F P
    exact (residual_bad F P x a hl hn r.hp pu).trans (le_add_of_nonneg_left (by unfold B f; positivity))
  rw [← residual_mean ha F l j]
  have a' : uExp f = prob l G + density N l*prob l F := by
    change uExp f = uExp (ind G (l := l)) + density N l*uExp (ind F (l := l))
    simpa [f] using linear 1 (density N l) (ind (l := l) G) (ind (l := l) F)
  change _ ≤ B m D*t*(prob l G+density N l*prob l F)+_
  rw [← a']
  unfold uProb
  rw [← linear]
  unfold uExp
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card (Level N l))]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun P _ => by convert! b P using 1; congr!))
    (by positivity)

lemma noise {c : ℝ} {L : ℕ} (r : Regime N l c t L) (j m : ℕ)
    (bad : uProb (fun P : Level N l => ¬Event c P) ≤
      (4+2*exp 1*exp 1)*(N:ℝ)^(-((2*j+m+4:ℕ):ℝ)))
    (big : 2*(4+2*exp 1*exp 1) ≤ (N:ℝ)^2) {k : ℕ} (hk : k ≤ m) :
    tailCost N l j * uProb (fun P : Level N l => ¬Event c P) ≤ t*density N l^k := by
  obtain ⟨n,pu,sm,_,ll,_⟩ := Regime_bounds r
  have hl : 0 < Λ N l j := lt_of_lt_of_le (by positivity) (ll j)
  have lo := r.hn.le
  have p := r.hp
  have ep := r.ep
  have d : tailCost N l j ≤ 2*(N:ℝ)^(2*j+1) := by
    have u := div_le_div_of_nonneg_left (show 0 ≤ (N:ℝ)^(2*j) by positivity)
      (by positivity) (ll j)
    rw [div_inv_eq_mul,← pow_succ] at u
    unfold tailCost
    linarith [one_le_pow₀ (n := 2*j+1) lo]
  have e : (N:ℝ)⁻¹ ≤ density N l := by
    rw [inv_le_iff_one_le_mul₀ n]
    nlinarith [mul_le_mul_of_nonneg_right r.eu (mul_pos p n).le]
  have f : (N:ℝ)⁻¹ ≤ t := by
    rw [inv_le_iff_one_le_mul₀ n]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left n.le pu) ep.le]
  apply (mul_le_mul_of_nonneg_left bad (by unfold tailCost; positivity)).trans
  apply (mul_le_mul_of_nonneg_right d (by positivity)).trans
  apply le_trans _ (mul_le_mul f ((pow_le_pow_of_le_one (by positivity)
    (e.trans pu) hk).trans (pow_le_pow_left₀ (by positivity) e k)) (by positivity) ep.le)
  rw [Real.rpow_neg n.le,rpow_natCast,inv_pow]
  calc
    _ = (2*(4+2*exp 1*exp 1)/(N:ℝ)^2)*((N:ℝ)⁻¹*((N:ℝ)^m)⁻¹) := by
      rw [pow_add _ (2*j+m),pow_add _ (2*j) m,pow_succ]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr big)

lemma rho_step {c : ℝ} {L : ℕ} (r : Regime N l c t L)
    (hj : 0 < j) (hd : 0 ≤ D) (acc : ∀ P : Level N l, Event c P → Accurate P j (D*t))
    (tail : tailCost N l j*uProb (fun P : Level N l => ¬Event c P) ≤ t*density N l^m)
    {e : Pair N} (he : e ∉ F) (hF : F.card+1 ≤ m) :
    |rho l (insert e F)-rho l F| ≤ B m D*t*(rho l (insert e F)+rho l F)+t := by
  obtain ⟨x,a,ha,rfl⟩ := as_pair e
  have b := one_step r hj hd acc ha he (by omega : F.card ≤ m)
  have hp := r.hp
  have ep := r.ep
  have pu := (Regime_bounds r).2.1
  have u := tail.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le pu hF) ep.le)
  unfold rho
  rw [card_insert_of_notMem he]
  apply le_of_mul_le_mul_right _ (pow_pos hp (F.card+1))
  have eq : prob l F / density N l^F.card * density N l^(F.card+1) = density N l * prob l F := by
    rw [pow_succ]; field_simp
  conv_lhs => rw [← abs_of_pos (pow_pos hp (F.card+1)),← abs_mul,sub_mul,eq,abs_of_pos (pow_pos hp (F.card+1)),
    div_mul_cancel₀ _ (pow_pos hp _).ne']
  rw [add_mul,mul_assoc (B m D*t),add_mul,eq,div_mul_cancel₀ _ (pow_pos hp _).ne']
  exact b.trans (add_le_add le_rfl u)

lemma rho_empty [Nonempty (Level N l)] : rho l (∅ : Graph N) = 1 := by
  simp [rho,prob,uProb,Free,constant]

lemma iterate [Nonempty (Level N l)] {b : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (small : (m+1:ℝ)*(8*b+2)*t ≤ 1/2)
    (step : ∀ (G : Graph N) (e : Pair N), e ∉ G → G.card+1 ≤ m →
      |rho l (insert e G)-rho l G| ≤ b*t*(rho l (insert e G)+rho l G)+t)
    (F : Graph N) (h : F.card ≤ m) :
    |rho l F-1| ≤ (F.card:ℝ)*(8*b+2)*t := by
  induction F using Finset.induction_on with
  | empty => simp [rho_empty]
  | @insert e G he ih =>
    rw [card_insert_of_notMem he] at h ⊢
    push_cast
    have prev := ih (by omega)
    have gm : (G.card:ℝ) ≤ m := by exact_mod_cast (show G.card ≤ m by omega)
    have prev' : (G.card:ℝ)*(8*b+2)*t ≤ 1/2 :=
      le_trans (by gcongr; linarith) small
    have up : rho l G ≤ 2 := by linarith [abs_le.mp prev]
    have bt : b*t ≤ 1/2 := by
      linarith [show 0 ≤ (m:ℝ)*(8*b+2)*t by positivity,show 0 ≤ b*t by positivity]
    have s := step G e he h
    let U := |rho l (insert e G)-rho l G|
    have a : rho l (insert e G)+rho l G ≤ U+4 := by
      unfold U
      linarith [le_abs_self (rho l (insert e G)-rho l G)]
    have z : U ≤ (8*b+2)*t := by
      have nn : 0 ≤ U := abs_nonneg _
      change U ≤ _ at s
      linarith [mul_le_mul_of_nonneg_left a (show 0 ≤ b*t by positivity),
        mul_le_mul_of_nonneg_right bt nn]
    exact (abs_sub_le _ (rho l G) _).trans ((add_le_add z prev).trans (le_of_eq (by ring)))

def factorBound (m j : ℕ) : ℝ := (m+1:ℝ)*(8*B m (pathConstant j)+2)
lemma factor_pos (m j : ℕ) : 0 < factorBound m j := by
  unfold factorBound B pathConstant
  have := loss_pos (j-1)
  positivity

theorem rare_dense {κ : ℝ} (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ l, [Nonempty (Level N l)] → Dense N l κ →
      ∀ F : Graph N, F.card ≤ m →
        |rho l F-1| ≤ factorBound m (steps κ)*ε N κ ∧ |rho l F-1| ≤ 1/2 := by
  let j := steps κ
  let k := 2*j+m+4
  have k' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by unfold k; omega)
  obtain ⟨c,N₀,hc,hc'⟩ := typical (κ/2) k (by linarith) k'
  have t : Tendsto (fun N : ℕ => ε N κ) atTop (nhds 0) := by
    simp only [ε,neg_div]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < κ/4)).comp tendsto_natCast_atTop_atTop
  have v : ∀ᶠ N : ℕ in atTop, factorBound m j * ε N κ ≤ 1/2 :=
    ((tendsto_const_nhds.mul t).eventually (ge_mem_nhds (by simp)))
  have big := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(4+2*exp 1*exp 1)))
  have big' := ((tendsto_rpow_atTop (by linarith : 0 < κ/2)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_regime hk ku hc,eventually_ge_atTop N₀,v,big,big'] with
    N hN h₀ sm bg bg'
  intro l inst hd F hf
  have r := hN l hd
  have hn : (0:ℝ) < N := by linarith [r.hn]
  have pp : (N:ℝ)^(κ/2) ≤ h N l := by
    change 2 ≤ (N:ℝ)^(κ/2) at bg'
    have e : (N:ℝ)^κ = (N:ℝ)^(κ/2)*(N:ℝ)^(κ/2) := by
      rw [← rpow_add hn]; congr 1; ring
    nlinarith [hd.1]
  have tail := noise r j m (hc' N h₀ l pp) (by nlinarith [r.hn]) (le_refl m)
  have hj : 0 < j := Nat.mul_pos (by decide) r.ll
  have act (Q : Level N l) (ev : Event c Q) :
      Accurate Q j (pathConstant j*ε N κ) := by
    have e : j = (j-1)+1 := by omega
    rw [e]
    exact accurate r ev (by change j ≤ _; omega)
  have dc : 0 ≤ pathConstant j := by unfold pathConstant; have := loss_pos (j-1); positivity
  have h := iterate (l := l) (b := B m (pathConstant j)) (m := m)
    (by unfold B; positivity) r.ep sm (fun _ _ he h => rho_step r hj dc act tail he h) F hf
  have f : |rho l F-1| ≤ factorBound m j*ε N κ := by
    apply h.trans
    unfold factorBound
    have bp : 0 ≤ B m (pathConstant j) := by unfold B; positivity
    have := r.ep
    gcongr
    exact (Nat.cast_le.mpr hf).trans (by linarith)
  exact ⟨f,f.trans sm⟩

lemma prob_le_one (l : ℕ) (F : Graph N) [Nonempty (Level N l)] : prob l F ≤ 1 := by
  rw [prob,prob_card,div_le_one (by positivity)]
  exact_mod_cast card_le_univ _

lemma small_q (hn : 2 ≤ N) [Nonempty (Level N l)] (hp : 0 < density N l) (F : Graph N) :
    1-(F.card:ℝ)*q N l ≤ prob l F := by
  have h (f : Pair N) : uProb (fun P : Level N l => ∃ t ∈ P.val, f.val ⊆ t) = q N l := by
    let c : Pair N → ℝ := fun e => if e=f then 1 else 0
    have : Nonempty (Pair N) := ⟨f⟩
    have m := Tilt.mean (by intro i P; unfold leave; split <;> norm_num)
      (leave_count (l := l) hn) (packing_exchange (c := c) (by intro e; unfold c; split <;> simp)) hp.le
    simp [Tilt.stat,Tilt.center,c] at m
    have e (P : Level N l) :
        (if ∃ t ∈ P.val, f.val ⊆ t then (1:ℝ) else 0) = 1-leave f P := by
      unfold leave; split <;> norm_num
    have a : uProb (fun P : Level N l => ∃ t ∈ P.val, f.val ⊆ t) =
        uExp (fun P : Level N l => 1-leave f P) := by
      unfold uProb
      congr 1
      funext P
      convert! e P using 1
      congr!
    rw [a,uExp,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,m,
      div_self (by positivity : (Fintype.card (Level N l) : ℝ) ≠ 0),q]
  have b := union_le F _ (fun _ => q N l) (fun e _ => (h e).le)
  rw [sum_const,nsmul_eq_mul] at b
  have eq : (fun P : Level N l => ∃ e ∈ F, ∃ t ∈ P.val, e.val ⊆ t) =
      fun P => ¬ Free P.val F := by funext P; simp [Free]
  rw [eq] at b
  have s := union_two (fun P : Level N l => Free P.val F) (fun P => ¬ Free P.val F)
  have e : uProb (fun P : Level N l => Free P.val F ∨ ¬Free P.val F) = 1 := by
    unfold uProb
    convert constant (Ω := Level N l) 1 using 1
    congr 1
    funext P
    split <;> tauto
  unfold prob
  linarith

def count (N l : ℕ) : ℝ := Fintype.card (Level N l)
lemma challenge_count (N l : ℕ) :
    count N l = PalomarStsV4.partialStsCount N l := by
  rw [Interop.count,Nat.card_eq_fintype_card]
  rfl

lemma count_eq_sum [Nonempty (Level N l)] (hp : 0 < density N l) :
    (l+1:ℝ)*count N (l+1)/count N l = ∑ t ∈ triangles N, prob l (edges t) := by
  have e := rho_count N l
  have a (t) (ht : t ∈ triangles N) :
      rho l (edges t) = prob l (edges t)/density N l^3 := by
    rw [rho,edges,pairs_in _ (triangle_mem.mp ht)]
  rw [sum_congr rfl a,← sum_div,factor,inv_pow,← one_div] at e
  unfold count
  field_simp at e ⊢
  linarith

def High (N l : ℕ) (κ : ℝ) := (N:ℝ)^κ/2 ≤ h N l
def TypicalSize (N : ℕ) (κ : ℝ) (m : ℕ) : Prop :=
  4 ≤ N ∧ (2:ℝ) ≤ (N:ℝ)^κ ∧ (N:ℝ)^(-κ/8)/2 ≤ 1/6 ∧
  ∀ l, [Nonempty (Level N l)] → Dense N l κ →
    ∀ F : Graph N, F.card ≤ max m 3 → |rho l F - 1| ≤ 1/2

lemma eventual_size {κ : ℝ} (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, TypicalSize N κ m := by
  have a := ((tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  have b : Tendsto (fun N : ℕ => (N:ℝ)^(-κ/8)) atTop (nhds 0) := by
    simp only [neg_div]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < κ/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [a,b.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/3)),eventually_ge_atTop 4,
    rare_dense hk ku (max m 3)] with N ha hb hn hr
  exact ⟨hn,ha,by linarith,fun l _ h F hf => (hr l h F hf).2⟩

variable {κ : ℝ}

lemma TypicalSize.pos (s : TypicalSize N κ m) (hh : High N l κ) :
    0 < density N l ∧ density N l ≤ 1 ∧ 1 ≤ density N l * N := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast s.1
  have a : 1 ≤ density N l * ((N:ℝ)-1) := by
    change 1 ≤ h N l
    unfold High at hh
    linarith [s.2.1]
  have p := pos_of_mul_pos_left (by linarith : 0 < density N l*(N-1:ℝ)) (by linarith)
  exact ⟨p,by
    unfold density
    have h : (0:ℝ) < N-1 := by linarith
    have n : (0:ℝ) < N := by linarith
    exact sub_le_self _ (by positivity),by linarith⟩

lemma TypicalSize.mono (s : TypicalSize N κ m) (hh : High N l κ) {i : ℕ} (hi : i ≤ l) :
    High N i κ ∧ density N l ≤ density N i := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast s.1
  have n : (0:ℝ) < N := by linarith
  have h' : (0:ℝ) < N-1 := by linarith
  have e : density N l ≤ density N i := by unfold density; gcongr
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right e h'.le),e⟩

lemma TypicalSize.prob_bounds (s : TypicalSize N κ m) (hh : High N l κ)
    [Nonempty (Level N l)] (F : Graph N) (hf : F.card ≤ max m 3) :
    prob l F ≤ (2*density N l)^F.card ∧ (F.card = 3 → density N l^3/2 ≤ prob l F) := by
  obtain ⟨p,pu,_⟩ := s.pos hh
  by_cases d : (N:ℝ)^(-κ/8)/2 ≤ q N l
  · have a := abs_le.mp (s.2.2.2 l ⟨hh,d⟩ F hf)
    unfold rho at a
    constructor
    · by_cases h : F.card = 0
      · simpa [h] using prob_le_one l F
      have h' : (2:ℝ)^1 ≤ 2^F.card := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_pow,← div_le_iff₀ (by positivity)]
      linarith
    intro h
    rw [h] at a
    have e := (le_div_iff₀ (by positivity : 0 < density N l^3)).mp
      (show 1/2 ≤ prob l F / density N l^3 by linarith)
    linarith
  have q' : q N l ≤ 1/6 := by linarith [s.2.2.1]
  constructor
  · exact (prob_le_one l F).trans (one_le_pow₀ (by unfold q at q'; linarith))
  intro h
  have e := small_q (by have := s.1; omega : 2 ≤ N) p F
  rw [h] at e
  push_cast at e
  linarith [pow_le_one₀ p.le pu (n := 3)]

theorem consecutive (s : TypicalSize N κ m) (hh : High N l κ)
    [Nonempty (Level N l)] :
    (N.choose 3:ℝ)*density N l^3/2 ≤ (l+1:ℝ)*count N (l+1)/count N l ∧
    (l+1:ℝ)*count N (l+1)/count N l ≤ (N.choose 3:ℝ)*(2*density N l)^3 := by
  rw [count_eq_sum (s.pos hh).1]
  have b (t) (ht : t ∈ triangles N) :
      density N l^3/2 ≤ prob l (edges t) ∧ prob l (edges t) ≤ (2*density N l)^3 := by
    have e : (edges t).card = 3 := pairs_in _ (triangle_mem.mp ht)
    have h := s.prob_bounds hh (edges t) (by rw [e]; omega)
    rw [e] at h
    exact ⟨h.2 rfl,h.1⟩
  have c : (triangles N).card = N.choose 3 := by simp [triangles]
  constructor
  · rw [mul_div_assoc,← c,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun t ht => (b t ht).1
  rw [← c,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun t ht => (b t ht).2

lemma TypicalSize.nonempty (s : TypicalSize N κ m) (hh : High N l κ) : Nonempty (Level N l) := by
  induction l with
  | zero => exact ⟨⟨∅,by simp [Packing]⟩⟩
  | succ l ih =>
    have h := (s.mono hh (Nat.le_succ l)).1
    have := ih h
    have n : 3 ≤ N := by have := s.1; omega
    have p := (s.pos h).1
    have pos : 0 < (l+1:ℝ)*count N (l+1)/count N l :=
      lt_of_lt_of_le (by have := Nat.choose_pos n; positivity) (consecutive s h).1
    have a : 0 < count N (l+1) := by
      by_contra! h'
      have e : count N (l+1) = 0 := le_antisymm h' (by unfold count; positivity)
      rw [e,mul_zero,zero_div] at pos
      exact (lt_irrefl _ pos)
    exact Fintype.card_pos_iff.mp (by unfold count at a; exact_mod_cast a)

theorem rare {κ : ℝ} (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, High N l κ →
      Nonempty (Level N l) ∧ (∀ F : Graph N, F.card ≤ m → prob l F ≤ (2*density N l)^F.card) ∧
      (N.choose 3:ℝ)*density N l^3/2 ≤ (l+1:ℝ)*count N (l+1)/count N l ∧
      (l+1:ℝ)*count N (l+1)/count N l ≤ (N.choose 3:ℝ)*(2*density N l)^3 := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (eventual_size hk ku m)
  refine ⟨N₀,fun N hN l hh => ?_⟩
  have s := h N hN
  have ne := s.nonempty hh
  exact ⟨ne,fun F hf => (s.prob_bounds hh F (by omega)).1,consecutive s hh⟩

lemma inverse_ratio (s : TypicalSize N κ m) (hh : High N (l+1) κ) :
    count N l / count N (l+1) ≤ 4 / ((N:ℝ)*density N l^3) ∧
    density N l ≤ 3*density N (l+1) := by
  have a := (s.mono hh (Nat.le_succ l)).1
  have nl := s.nonempty a
  have nu := s.nonempty hh
  have p := (s.pos a).1
  have cl : 0 < count N l := by unfold count; positivity
  have cu : 0 < count N (l+1) := by unfold count; positivity
  have n : (4:ℝ) ≤ N := by exact_mod_cast s.1
  have nz : (0:ℝ) < N := by linarith
  have n' : (0:ℝ) < N-1 := by linarith
  have cap : (l+1:ℝ) ≤ (N:ℝ)*(N-1)/6 := by
    have h := (s.pos hh).1
    unfold density at h
    push_cast at h
    exact ((div_lt_one (by positivity)).mp (by linarith)).le
  have e := (consecutive s a).1
  rw [choose_three (by have := s.1; omega),le_div_iff₀ cl] at e
  constructor
  · rw [div_le_div_iff₀ cu (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (N:ℝ)*(N-1) by positivity)
    have k : (N:ℝ) ≤ 2*(N-2) := by linarith
    linarith [mul_le_mul_of_nonneg_right cap cu.le,
      mul_le_mul_of_nonneg_right k (show 0 ≤ (N:ℝ)*(N-1)*density N l^3*count N l by positivity)]
  have d : Leading.stepSize N ≤ 2/(N:ℝ) := by
    unfold Leading.stepSize
    rw [div_le_div_iff₀ (by positivity) nz]
    nlinarith
  have h : 1/(N:ℝ) ≤ density N (l+1) := (div_le_iff₀ nz).mpr (s.pos hh).2.2
  have g : 2/(N:ℝ) = 2*(1/N) := by ring
  linarith only [g,d,h,(Leading.densities N l).1]

def joint (l : ℕ) (S : Blocks N) (F : Graph N) :=
  uProb fun P : Level N l => S ⊆ P.val ∧ Free P.val F

lemma delete_bound {S : Blocks N} {t : Finset (Fin N)} (ht : t ∉ S)
    (cl : 0 < count N l) :
    joint (l+1) (insert t S) F ≤ count N l / count N (l+1) * joint l S (F ∪ edges t) := by
  let A := univ.filter fun P : Level N (l+1) => insert t S ⊆ P.val ∧ Free P.val F
  let B := univ.filter fun P : Level N l => S ⊆ P.val ∧ Free P.val (F ∪ edges t)
  have maps (Q : Level N (l+1)) (hq : Q ∈ A) : Q.val.erase t ∈ B.image Subtype.val := by
    obtain ⟨sub,hf⟩ := (mem_filter.mp hq).2
    have h := sub (mem_insert_self ..)
    have p := Q.property.1
    let P : Level N l := ⟨Q.val.erase t,⟨fun _ m => p.1 _ (mem_of_mem_erase m),
      fun _ m _ k => p.2 _ (mem_of_mem_erase m) _ (mem_of_mem_erase k)⟩,
      by rw [card_erase_of_mem h,Q.property.2,Nat.add_sub_cancel]⟩
    refine mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · intro u hu
      exact mem_erase.mpr ⟨fun e => ht (e ▸ hu),sub (mem_insert_of_mem hu)⟩
    intro e he
    rcases mem_union.mp he with h'|h'
    · exact fun ⟨u,hu,hm⟩ => hf _ h' ⟨u,mem_of_mem_erase hu,hm⟩
    exact erase_free p t h e h'
  have le : A.card ≤ B.card := by
    apply le_trans _ (card_image_le (f := Subtype.val))
    refine card_le_card_of_injOn (fun Q : Level N (l+1) => Q.val.erase t) (fun Q h => maps Q h) ?_
    intro U u V v e
    have a := congrArg (insert t) e
    have b : t ∈ U.val := (mem_filter.mp u).2.1 (mem_insert_self ..)
    have d : t ∈ V.val := (mem_filter.mp v).2.1 (mem_insert_self ..)
    exact Subtype.ext ((insert_erase b).symm.trans (a.trans (insert_erase d)))
  rw [joint,joint,prob_card,prob_card]
  have eq : count N l / count N (l+1) * ((B.card:ℝ) / count N l) =
      (B.card:ℝ) / count N (l+1) := by
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ cl.ne']
  apply le_trans (b := (B.card:ℝ) / count N (l+1))
  · convert! div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le)
      (by unfold count; positivity : 0 ≤ count N (l+1)) using 1
    unfold A count
    congr!
  convert! eq.ge using 1
  unfold B count
  congr!

def blockCost (m : ℕ) : ℝ := 32*3^m

lemma joint_estimate (s : TypicalSize N κ m) (hh : High N l κ)
    (S : Blocks N) (F : Graph N) (hm : F.card+3*S.card ≤ m) :
    joint l S F ≤ (blockCost m / N)^S.card * (2*density N l)^F.card := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := s.1; omega)
  induction S using Finset.induction_on generalizing l F with
  | empty =>
    have := s.nonempty hh
    simpa [joint,prob] using (s.prob_bounds hh F (by simp at hm; omega)).1
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht] at hm ⊢
    have p := (s.pos hh).1
    have bp : 0 < blockCost m := by unfold blockCost; positivity
    by_cases ex : ∃ Q : Level N l, insert t S ⊆ Q.val ∧ Free Q.val F
    · obtain ⟨Q,hq,hf⟩ := ex
      have h := hq (mem_insert_self ..)
      have a : 0 < l := by rw [← Q.property.2]; exact card_pos.mpr ⟨t,h⟩
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
      have d : Disjoint F (edges t) := disjoint_left.mpr fun e he m =>
        hf e he ⟨t,h,edges_mem.mp m⟩
      have k : (F ∪ edges t).card = F.card + 3 := by
        rw [card_union_of_disjoint d,edges,pairs_in t (Q.property.1.1 _ h)]
      have hl := (s.mono hh (Nat.le_succ l)).1
      have pp := (s.pos hl).1
      have := s.nonempty hl
      obtain ⟨r,sh⟩ := inverse_ratio s hh
      apply (delete_bound ht (by unfold count; positivity : 0 < count N l)).trans
      have b := ih hl (F ∪ edges t) (by omega)
      rw [k,pow_add] at b
      have jn : 0 ≤ joint l S (F ∪ edges t) := by rw [joint,prob_card]; positivity
      apply (mul_le_mul r b jn (by positivity)).trans
      have u : (2*density N l)^F.card ≤ 3^m*(2*density N (l+1))^F.card := by
        apply (pow_le_pow_left₀ (by positivity)
          (by linarith : 2*density N l ≤ 3*(2*density N (l+1))) F.card).trans
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      apply le_trans (b := 4/((N:ℝ)*density N l^3) * ((blockCost m/N)^S.card *
        ((3^m*(2*density N (l+1))^F.card)*(2*density N l)^3)))
      · gcongr
      rw [pow_succ _ S.card]
      apply le_of_eq
      unfold blockCost
      field_simp
      ring
    have e : (fun Q : Level N l => insert t S ⊆ Q.val ∧ Free Q.val F) = fun _ => False := by
      funext Q
      exact propext (iff_false_intro fun h => ex ⟨Q,h⟩)
    rw [joint,e]
    simp [uProb,uExp]
    positivity

/-- The joint bound includes incompatible or repeated-edge prescriptions. -/
theorem blocks_and_pairs (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ l, High N l κ →
      ∀ (S : Blocks N) (F : Graph N), F.card+3*S.card ≤ m →
        joint l S F ≤ (C/N)^S.card * (2*density N l)^F.card := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (eventual_size hk ku m)
  exact ⟨blockCost m,N₀,by unfold blockCost; positivity,fun N hN _ hh => joint_estimate (h N hN) hh⟩

theorem ratio_bound (s : TypicalSize N κ m) (hh : High N (l+1) κ) :
    count N l / count N (l+1) ≤ 4*q N (l+1)/((N:ℝ)*density N l^3) := by
  have a := (s.mono hh (Nat.le_succ l)).1
  have nl := s.nonempty a
  have nu := s.nonempty hh
  have p := (s.pos a).1
  have cl : 0 < count N l := by unfold count; positivity
  have cu : 0 < count N (l+1) := by unfold count; positivity
  have n : (4:ℝ) ≤ N := by exact_mod_cast s.1
  have nz : (0:ℝ) < N := by linarith
  have n' : (0:ℝ) < N-1 := by linarith
  have e := (consecutive s a).1
  rw [choose_three (by have := s.1; omega),le_div_iff₀ cl] at e
  rw [div_le_div_iff₀ cu (by positivity),show q N (l+1) = ((l+1:ℕ):ℝ) / ((N:ℝ)*(N-1)/6) by rw [q,density,sub_sub_cancel]]
  push_cast
  field_simp
  have k : (N:ℝ) ≤ 2*(N-2) := by linarith
  linarith [mul_le_mul_of_nonneg_right k
    (show 0 ≤ (N:ℝ)*(N-1)*density N l^3*count N l by positivity)]

/-- Lemma 3.11 on the dense range, with the nonemptiness conclusion included. -/
theorem rare_subgraphs (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ l, Dense N l κ →
      Nonempty (Level N l) ∧ ∀ F : Graph N, F.card ≤ m → |rho l F-1| ≤ C*ε N κ := by
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((rare_dense hk ku m).and (eventual_size hk ku m))
  refine ⟨_,N₀,factor_pos m (steps κ),fun N hN l d => ?_⟩
  have ne := (h N hN).2.nonempty (l := l) d.1
  exact ⟨ne,fun F hf => ((h N hN).1 l d F hf).1⟩

end StsV4.Partial.Rare
end
end
