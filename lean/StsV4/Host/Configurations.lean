module

public import StsV4.PatternLemma
public import StsV4.Existence.Kirkman
public import StsV4.Prob.Finite
public import StsV4.PalomarDefs

/-!
The Asymptotic Number of Steiner Triple Systems, v5.0.
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open scoped Classical

namespace StsV4.Host.Configurations
open Prob.Finite
abbrev Sys (n : ℕ) := Finset (Finset (Fin n))
abbrev orders := atTop ⊓ 𝓟 {n : ℕ | PalomarStsV4.Admissible n}

def plane : Sys 7 := {{0,1,3},{0,2,4},{1,2,5},{0,5,6},{1,4,6},{2,3,6},{3,4,5}}

lemma plane_sts : IsSTS plane := by
  have hp : IsPacking plane := by unfold IsPacking plane; decide +kernel
  refine ⟨hp.1,?_⟩
  have h : ∀ a b : Fin 7, a ≠ b → ∃ t ∈ plane, a ∈ t ∧ b ∈ t := by
    unfold plane; decide +kernel
  intro a b ne
  obtain ⟨t,ht,ha,hb⟩ := h a b ne
  exact ⟨t,⟨ht,ha,hb⟩,fun u hu => hp.eq_of_mem hu.1 ht ne hu.2.1 hu.2.2 ha hb⟩

lemma normalized {B : Sys 7} (h : IsSTS B)
    (h0 : {0,1,3} ∈ B) (h1 : {0,2,4} ∈ B) (h2 : {1,2,5} ∈ B) :
    plane = B := by
  have h3 : {0,5,6} ∈ B := by
    obtain ⟨w,wa,wb,hw⟩ := exists_third_of_isSTS h (by decide : (0:Fin 7) ≠ 5)
    fin_cases w
    · exact (wa rfl).elim
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (0:Fin 7) ≠ 1)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h1 (by decide : (0:Fin 7) ≠ 2)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (0:Fin 7) ≠ 3)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h1 (by decide : (0:Fin 7) ≠ 4)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact (wb rfl).elim
    · exact hw
  have h4 : {1,4,6} ∈ B := by
    obtain ⟨w,wa,wb,hw⟩ := exists_third_of_isSTS h (by decide : (1:Fin 7) ≠ 4)
    fin_cases w
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (1:Fin 7) ≠ 0)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact (wa rfl).elim
    · exact absurd (h.isPacking.eq_of_mem hw h1 (by decide : (4:Fin 7) ≠ 2)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (1:Fin 7) ≠ 3)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact (wb rfl).elim
    · exact absurd (h.isPacking.eq_of_mem hw h2 (by decide : (1:Fin 7) ≠ 5)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact hw
  have h5 : {2,3,6} ∈ B := by
    obtain ⟨w,wa,wb,hw⟩ := exists_third_of_isSTS h (by decide : (2:Fin 7) ≠ 3)
    fin_cases w
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (3:Fin 7) ≠ 0)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (3:Fin 7) ≠ 1)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact (wa rfl).elim
    · exact (wb rfl).elim
    · exact absurd (h.isPacking.eq_of_mem hw h1 (by decide : (2:Fin 7) ≠ 4)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h2 (by decide : (2:Fin 7) ≠ 5)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact hw
  have h6 : {3,4,5} ∈ B := by
    obtain ⟨w,wa,wb,hw⟩ := exists_third_of_isSTS h (by decide : (3:Fin 7) ≠ 4)
    fin_cases w
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (3:Fin 7) ≠ 0)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h0 (by decide : (3:Fin 7) ≠ 1)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (h.isPacking.eq_of_mem hw h1 (by decide : (4:Fin 7) ≠ 2)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact (wa rfl).elim
    · exact (wb rfl).elim
    · exact hw
    · exact absurd (h.isPacking.eq_of_mem hw h4 (by decide : (4:Fin 7) ≠ 6)
        (by decide) (by decide) (by decide) (by decide)) (by decide)
  apply eq_of_subset_of_card_le
  · intro t ht
    simp only [plane,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · have a := h.six_mul_card
    have b := plane_sts.six_mul_card
    omega

abbrev Perm := Equiv.Perm (Fin 7)
abbrev Iso (S : SteinerTripleSystem 7) := {σ : Perm // relabel σ plane = S.val}
variable (S : SteinerTripleSystem 7)

def line (a : Fin 7) (b : {b : Fin 7 // b ≠ a}) :=
  (S.property.2 a b.val b.property.symm).choose

lemma onLine (a : Fin 7) (b : {b : Fin 7 // b ≠ a}) :
    line S a b ∈ S.val ∧ a ∈ line S a b ∧ b.val ∈ line S a b :=
  (S.property.2 a b.val b.property.symm).choose_spec.1

abbrev Frame := Σ a : Fin 7, Σ b : {b : Fin 7 // b ≠ a}, Outside (line S a b)

lemma frame_card : Fintype.card (Frame S) = 168 := by
  have h (a : Fin 7) (b : {b : Fin 7 // b ≠ a}) :
      Fintype.card (Outside (line S a b)) = 4 := by
    rw [card_outside,Fintype.card_fin,S.property.1 _ (onLine S a b).1]
  simp [Frame,Fintype.card_sigma,h,Fintype.card_subtype_compl]

lemma base (σ : Iso S) : {σ.val 0,σ.val 1,σ.val 3} ∈ S.val ∧
    {σ.val 0,σ.val 2,σ.val 4} ∈ S.val ∧ {σ.val 1,σ.val 2,σ.val 5} ∈ S.val := by
  obtain ⟨σ,e⟩ := σ
  dsimp
  rw [← e]
  simp only [mem_relabel,map_insert,map_singleton,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  unfold plane
  decide

def frame (σ : Iso S) : Frame S :=
  ⟨σ.val 0,⟨σ.val 1,σ.val.injective.ne (by decide)⟩,σ.val 2,by
    have hb := onLine S (σ.val 0) ⟨σ.val 1,σ.val.injective.ne (by decide)⟩
    rw [S.property.isPacking.eq_of_mem hb.1 (base S σ).1
      (σ.val.injective.ne (by decide : (0:Fin 7) ≠ 1)) hb.2.1 hb.2.2 (by simp) (by simp)]
    simp⟩

lemma frame_inj : Function.Injective (frame S) := by
  intro σ ρ h
  have a : σ.val 0 = ρ.val 0 := congrArg (fun p => p.1) h
  have b : σ.val 1 = ρ.val 1 := congrArg (fun p => p.2.1.val) h
  have c : σ.val 2 = ρ.val 2 := congrArg (fun p => p.2.2.val) h
  obtain ⟨p,q,r⟩ := base S σ
  rw [a,b] at p
  rw [a,c] at q
  rw [b,c] at r
  have d := third_unique S.property.isPacking p (base S ρ).1
  have e := third_unique S.property.isPacking q (base S ρ).2.1
  have f := third_unique S.property.isPacking r (base S ρ).2.2
  have g : σ.val 6 = ρ.val 6 := by
    obtain ⟨x,hx⟩ := σ.val.surjective (ρ.val 6)
    fin_cases x <;> first | exact hx | simp_all
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> assumption


set_option maxHeartbeats 900000 in
lemma frame_surj : Function.Surjective (frame S) := by
  rintro ⟨a,⟨b,ba⟩,⟨c,hc⟩⟩
  obtain ⟨hl,ha,hb⟩ := onLine S a ⟨b,ba⟩
  obtain ⟨d,da,db,hd⟩ := exists_third (S.property.1 _ hl) ba.symm ha hb
  rw [hd] at hc hl
  simp only [mem_insert,mem_singleton,not_or] at hc
  obtain ⟨ca,cb,cd⟩ : c ≠ a ∧ c ≠ b ∧ c ≠ d := hc
  obtain ⟨e,ea,ec,he⟩ := exists_third_of_isSTS S.property ca.symm
  obtain ⟨f,fb,fc,hf⟩ := exists_third_of_isSTS S.property cb.symm
  have k := S.property.isPacking
  have eb : e ≠ b := by
    rintro rfl
    have eq := k.eq_of_mem he hl ba.symm (by simp) (by simp) (by simp) (by simp)
    have : c ∈ ({a,e,d} : Finset _) := by rw [← eq]; simp
    simp [ca,cb,cd] at this
  have ed : e ≠ d := by
    rintro rfl
    have eq := k.eq_of_mem he hl da.symm (by simp) (by simp) (by simp) (by simp)
    have : c ∈ ({a,b,e} : Finset _) := by rw [← eq]; simp
    simp [ca,cb,cd] at this
  have fa : f ≠ a := by
    rintro rfl
    have eq := k.eq_of_mem hf hl ba (by simp) (by simp) (by simp) (by simp)
    have : c ∈ ({f,b,d} : Finset _) := by rw [← eq]; simp
    simp [ca,cb,cd] at this
  have fd : f ≠ d := by
    rintro rfl
    have eq := k.eq_of_mem hf hl db.symm (by simp) (by simp) (by simp) (by simp)
    have : c ∈ ({a,b,f} : Finset _) := by rw [← eq]; simp
    simp [ca,cb,cd] at this
  have fe : f ≠ e := by
    rintro rfl
    have eq := k.eq_of_mem hf he fc (by simp) (by simp) (by simp) (by simp)
    have : b ∈ ({a,c,f} : Finset _) := by rw [← eq]; simp
    simp [ba,cb.symm,fb.symm] at this
  let u : Fin 6 ↪ Fin 7 := ⟨![a,b,c,d,e,f],by
    simp [Function.Injective,Fin.forall_fin_succ,ba,ca,cb,cd,da,db,ea,ec,eb,ed,fa,fb,fc,fd,fe,
      ba.symm,ca.symm,cb.symm,cd.symm,da.symm,db.symm,ea.symm,ec.symm,eb.symm,ed.symm,
      fa.symm,fb.symm,fc.symm,fd.symm,fe.symm]⟩
  obtain ⟨σ,hσ⟩ := exists_perm_comp (Fin.castLEEmb (by decide : 6 ≤ 7)) u
  have a0 : σ 0 = a := hσ 0
  have a1 : σ 1 = b := hσ 1
  have a2 : σ 2 = c := hσ 2
  have a3 : σ 3 = d := hσ 3
  have a4 : σ 4 = e := hσ 4
  have a5 : σ 5 = f := hσ 5
  have iso : relabel σ plane = S.val := by
    apply (relabel σ).eq_symm_apply.mp
    apply normalized (S.property.relabel σ.symm) <;>
      simp [mem_relabel,a0,a1,a2,a3,a4,a5,hl,he,hf]
  refine ⟨⟨σ,iso⟩,?_⟩
  subst a b c
  rfl

theorem iso_count : Fintype.card (Iso S) = 168 :=
  (Fintype.card_congr (Equiv.ofBijective _ ⟨frame_inj S,frame_surj S⟩)).trans (frame_card S)

theorem labelled_fano : stsCount 7 = 30 := by
  let f : Perm → SteinerTripleSystem 7 := fun σ => ⟨relabel σ plane,plane_sts.relabel σ⟩
  have h (s : SteinerTripleSystem 7) : Fintype.card {σ // f σ = s} = 168 := by
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (q := fun σ => relabel σ plane = s.val)
      (fun σ => Subtype.ext_iff))).trans (iso_count s)
  have t := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin] at t
  simp only [h,sum_const,card_univ,smul_eq_mul] at t
  norm_num [Nat.factorial] at t
  unfold stsCount
  omega

def aut {v : ℕ} (Q : Sys v) := Fintype.card {σ : Equiv.Perm (Fin v) // relabel σ Q = Q}

theorem aut_fano : aut plane = 168 := iso_count ⟨plane,plane_sts⟩


variable {v n j : ℕ}

def pts (P : Sys n) := P.biUnion id
lemma point {P : Sys n} {x : Fin n} : x ∈ pts P ↔ ∃ t ∈ P, x ∈ t := mem_biUnion

def copy (Q : Sys v) (e : Fin v ↪ Fin n) : Sys n :=
  Q.map ⟨fun t => t.map e,map_injective e⟩

lemma in_copy {Q : Sys v} {e : Fin v ↪ Fin n} {b : Finset (Fin n)} :
    b ∈ copy Q e ↔ ∃ t ∈ Q, t.map e = b := Finset.mem_map

@[simp] lemma size_copy (Q : Sys v) (e : Fin v ↪ Fin n) : (copy Q e).card = Q.card := card_map _

lemma pts_copy (Q : Sys v) (e : Fin v ↪ Fin n) : pts (copy Q e) = (pts Q).map e := by
  ext x
  simp only [point,in_copy,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨a,⟨t,ht,ha⟩,rfl⟩
  · rintro ⟨a,⟨t,ht,ha⟩,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,mem_map_of_mem _ ha⟩

lemma copy_packing {Q : Sys v} (h : IsPacking Q) (e : Fin v ↪ Fin n) : IsPacking (copy Q e) := by
  constructor
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := in_copy.mp hb
    rw [card_map,h.1 _ ht]
  intro x y xy b hb c hc xb yb xc yc
  obtain ⟨b,hb',rfl⟩ := in_copy.mp hb
  obtain ⟨c,hc',rfl⟩ := in_copy.mp hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp xb
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp yb
  rw [h.eq_of_mem hb' hc' (fun h => xy (congrArg e h)) hx hy
    (by simpa using xc : x ∈ c) (by simpa using yc : y ∈ c)]

lemma precomp (Q : Sys v) (e : Fin v ↪ Fin n) (σ : Equiv.Perm (Fin v)) :
    copy Q (σ.toEmbedding.trans e) = copy (relabel σ Q) e := by
  ext t
  simp only [in_copy]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(map_mem_relabel σ).mpr hu,Finset.map_map _ _ _⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(mem_relabel σ).mp hu,by rw [← Finset.map_map]; congr 1; ext; simp⟩

abbrev Models (Q : Sys v) (P : Sys n) := {e : Fin v ↪ Fin n // copy Q e = P}
abbrev Copies (Q : Sys v) (n : ℕ) := {P : Sys n // ∃ e : Fin v ↪ Fin n, copy Q e = P}

lemma models_card {Q : Sys v} (cov : pts Q = univ) {P : Sys n}
    (h : ∃ e : Fin v ↪ Fin n, copy Q e = P) :
    Fintype.card (Models Q P) = aut Q := by
  obtain ⟨e,rfl⟩ := h
  let f : {σ : Equiv.Perm (Fin v) // relabel σ Q = Q} → Models Q (copy Q e) :=
    fun σ => ⟨σ.val.toEmbedding.trans e,by rw [precomp,σ.property]⟩
  symm
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro σ ρ h
    exact Subtype.ext (Equiv.ext fun x => e.injective
      (congrArg (fun g => g.val x) h))
  · rintro ⟨g,hg⟩
    have eq := congrArg pts hg
    rw [pts_copy,pts_copy,cov] at eq
    have h (x : Fin v) : ∃ y, e y = g x := by
      have hx : g x ∈ univ.map e := eq ▸ mem_map_of_mem g (mem_univ x)
      exact (Finset.mem_map.mp hx).imp fun _ t => t.2
    choose d hd using h
    have inj : Function.Injective d := fun x y k => g.injective (by rw [← hd,← hd y,k])
    let σ := Equiv.ofBijective d (Finite.injective_iff_bijective.mp inj)
    have r : σ.toEmbedding.trans e = g := Function.Embedding.ext hd
    have p : relabel σ Q = Q := by
      have w := precomp Q e σ
      rw [r,hg] at w
      exact (map_injective (⟨fun t => t.map e,map_injective e⟩ :
        Finset (Fin v) ↪ Finset (Fin n))) w.symm
    exact ⟨⟨σ,p⟩,Subtype.ext r⟩

lemma copies_card {Q : Sys v} (cov : pts Q = univ) (n : ℕ) :
    Fintype.card (Copies Q n) * aut Q = n.descFactorial v := by
  let f : (Fin v ↪ Fin n) → Copies Q n := fun e => ⟨copy Q e,e,rfl⟩
  have h (P : Copies Q n) : Fintype.card {e // f e = P} = aut Q :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (q := fun e => copy Q e = P.val)
      (fun e => Subtype.ext_iff))).trans (models_card cov P.property)
  have t := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Fintype.card_sigma,h,sum_const,card_univ,smul_eq_mul,Fintype.card_embedding_eq,
    Fintype.card_fin] using t


def IsFanoSubsystem (P S : Sys n) : Prop :=
  P ⊆ S ∧ ∃ e : Fin 7 ↪ Fin n, copy plane e = P

abbrev Fano (n : ℕ) := Copies plane n
abbrev Tuple (n j : ℕ) := Fin j ↪ Fano n

lemma plane_cover : pts plane = univ := by unfold pts plane; decide +kernel
lemma plane_size : plane.card = 7 := by unfold plane; decide

def star (P : Sys n) (x : Fin n) := P.filter (x ∈ ·)

lemma stars (F : Fano n) {x : Fin n} (hx : x ∈ pts F.val) :
    (star F.val x).card = 3 ∧ pts (star F.val x) = pts F.val := by
  obtain ⟨P,e,rfl⟩ := F
  dsimp at *
  rw [pts_copy,plane_cover] at hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  have eq : star (copy plane e) (e a) = copy (star plane a) e := by
    simp [star,copy,filter_map]
  have c := plane_sts.two_mul_card_blocks_at a
  rw [Fintype.card_fin] at c
  have p : ∀ i : Fin 7, pts (star plane i) = pts plane := by
    unfold pts star plane; decide +kernel
  rw [eq,size_copy,pts_copy,pts_copy,p]
  exact ⟨by unfold star; omega,rfl⟩

lemma fano_size (F : Fano n) : F.val.card = 7 ∧ (pts F.val).card = 7 := by
  obtain ⟨_,e,rfl⟩ := F
  simp [pts_copy,plane_cover,plane_size]

lemma covers (F : Fano n) {x y} (hx : x ∈ pts F.val) (hy : y ∈ pts F.val) (ne : x ≠ y) :
    ∃ t ∈ F.val, x ∈ t ∧ y ∈ t := by
  obtain ⟨_,e,rfl⟩ := F
  simp only [pts_copy,plane_cover,Finset.mem_map] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  obtain ⟨t,⟨ht,ha,hb⟩,_⟩ := plane_sts.2 a b (fun h => ne (congrArg e h))
  exact ⟨_,in_copy.mpr ⟨_,ht,rfl⟩,mem_map_of_mem _ ha,mem_map_of_mem _ hb⟩

lemma unique_support {U : Sys n} (h : IsPacking U) {P Q : Fano n}
    (p : P.val ⊆ U) (q : Q.val ⊆ U) (e : pts P.val = pts Q.val) : P = Q := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [(fano_size P).1,(fano_size Q).1])
  intro t ht
  obtain ⟨x,y,z,xy,_,_,rfl⟩ := card_eq_three.mp (h.1 _ (p ht))
  obtain ⟨u,hu,hx,hy⟩ := covers Q (by rw [← e]; exact point.mpr ⟨_,ht,by simp⟩)
    (by rw [← e]; exact point.mpr ⟨_,ht,by simp⟩) xy
  rwa [h.eq_of_mem (p ht) (q hu) xy (by simp) (by simp) hx hy]

def blocks (T : Tuple n j) := univ.biUnion fun i => (T i).val
def Separate (T : Tuple n j) := Pairwise fun i k => Disjoint (pts (T i).val) (pts (T k).val)

lemma sub (T : Tuple n j) (i) : (T i).val ⊆ blocks T :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

lemma star_sub {U P : Sys n} (h : P ⊆ U) (x : Fin n) : star P x ⊆ star U x :=
  filter_subset_filter _ h

theorem shared_degree {T : Tuple n j} (h : IsPacking (blocks T)) {i k : Fin j} (ne : i ≠ k)
    {x : Fin n} (hi : x ∈ pts (T i).val) (hk : x ∈ pts (T k).val) :
    4 ≤ (star (blocks T) x).card := by
  by_contra! small
  have eq (l : Fin j) (hl : x ∈ pts (T l).val) : pts (T l).val = pts (star (blocks T) x) := by
    obtain ⟨c,e⟩ := stars (T l) hl
    rw [← e,eq_of_subset_of_card_le (star_sub (sub T l) x) (by omega)]
  exact ne (T.injective (unique_support h (sub T i) (sub T k) ((eq i hi).trans (eq k hk).symm)))

lemma incidences (U : Sys n) (h : IsPacking U) :
    ∑ x ∈ pts U, (star U x).card = 3*U.card := by
  simp only [star,card_filter]
  rw [sum_comm]
  have a (b : Finset (Fin n)) (hb : b ∈ U) : (pts U).filter (· ∈ b) = b := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => point.mpr ⟨_,hb,hx⟩)
  simp only [← card_filter]
  rw [sum_congr rfl (g := fun _ => 3) (fun t ht => by rw [a t ht,h.1 t ht])]
  simp [mul_comm]

theorem strict_overlap {T : Tuple n j} (h : IsPacking (blocks T)) (o : ¬ Separate T) :
    3*(blocks T).card > 3*(pts (blocks T)).card := by
  unfold Separate Pairwise at o
  simp only [disjoint_left] at o
  push Not at o
  obtain ⟨i,k,ne,x,hi,hk⟩ := o
  have hx : x ∈ pts (blocks T) := by
    obtain ⟨t,ht,xt⟩ := point.mp hi
    exact point.mpr ⟨_,sub T i ht,xt⟩
  rw [← incidences _ h,mul_comm 3,← smul_eq_mul,← sum_const]
  apply sum_lt_sum _ ⟨x,hx,shared_degree h ne hi hk⟩
  intro y hy
  obtain ⟨t,ht,yt⟩ := point.mp hy
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
  exact (stars (T l) (point.mpr ⟨_,hl,yt⟩)).1 ▸ card_le_card (star_sub (sub T l) y)


lemma sep_packing {T : Tuple n j} (d : Separate T) : IsPacking (blocks T) := by
  have hp (i) : IsPacking (T i).val := by
    obtain ⟨e,h⟩ := (T i).property
    rw [← h]
    exact copy_packing plane_sts.isPacking e
  constructor
  · intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    exact (hp i).1 b hi
  intro x y ne b hb c hc bx by' cx cy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hc
  by_cases h : i = k
  · subst k; exact (hp i).eq_of_mem hi hk ne bx by' cx cy
  exact (disjoint_left.mp (d h) (point.mpr ⟨_,hi,bx⟩) (point.mpr ⟨_,hk,cx⟩)).elim

lemma sep_size {T : Tuple n j} (d : Separate T) : (blocks T).card = j*7 := by
  unfold blocks
  rw [card_biUnion]
  · simp [(fano_size _).1]
  intro i _ k _ ne
  apply disjoint_left.mpr
  intro t hi hk
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by rw [(sep_packing d).1 _ (sub T i hi)]; decide)
  exact disjoint_left.mp (d ne) (point.mpr ⟨_,hi,hx⟩) (point.mpr ⟨_,hk,hx⟩)

abbrev Marked (n j : ℕ) := Σ T : {T : Tuple n j // Separate T},
  (i : Fin j) → Models plane (T.val i).val

def flatten (m : Marked n j) : Fin j × Fin 7 ↪ Fin n :=
  ⟨fun p => (m.2 p.1).val p.2,by
    rintro ⟨i,a⟩ ⟨k,b⟩ e
    change (m.2 i).val a = (m.2 k).val b at e
    have p (l : Fin j) (x) : (m.2 l).val x ∈ pts (m.1.val l).val := by
      generalize hm : m.2 l = y
      obtain ⟨y,hy⟩ := y
      dsimp
      rw [← hy,pts_copy,plane_cover]
      exact mem_map_of_mem _ (mem_univ _)
    by_cases h : i = k
    · subst k; rw [(m.2 i).val.injective e]
    exact (disjoint_left.mp (m.1.property h) (p i a) (e.symm ▸ p k b)).elim⟩

lemma flatten_bij : Function.Bijective (flatten (n := n) (j := j)) := by
  constructor
  · rintro ⟨⟨T,ht⟩,f⟩ ⟨⟨U,hu⟩,g⟩ h
    have e (i : Fin j) : (f i).val = (g i).val :=
      Function.Embedding.ext fun x => DFunLike.congr_fun h (i,x)
    have eq : T = U := by
      apply Function.Embedding.ext
      intro i
      exact Subtype.ext ((f i).property.symm.trans (by rw [e i]; exact (g i).property))
    subst U
    have : f = g := funext fun i => Subtype.ext (e i)
    subst g; rfl
  · intro e
    let f (i : Fin j) : Fin 7 ↪ Fin n :=
      ⟨fun x => e (i,x),fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩
    let P (i : Fin j) : Fano n := ⟨copy plane (f i),f i,rfl⟩
    have d : Pairwise fun i k => Disjoint (pts (P i).val) (pts (P k).val) := by
      intro i k ne
      simp only [P,pts_copy,plane_cover]
      apply disjoint_left.mpr
      intro x a b
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp a
      obtain ⟨v,_,h⟩ := Finset.mem_map.mp b
      exact ne (Prod.mk.inj (e.injective h.symm)).1
    have hp : Function.Injective P := by
      intro i k h
      by_contra ne
      have w := d ne
      dsimp only at w
      rw [h,disjoint_self] at w
      have := (fano_size (P k)).2
      simp [w] at this
    exact ⟨⟨⟨⟨P,hp⟩,d⟩,fun i => ⟨f i,rfl⟩⟩,rfl⟩

theorem disjoint_count (n j : ℕ) :
    (univ.filter (Separate (n := n) (j := j))).card * 168^j = n.descFactorial (j*7) := by
  have h := Fintype.card_congr (Equiv.ofBijective _ (flatten_bij (n := n) (j := j)))
  have hc (T : {T : Tuple n j // Separate T}) (i : Fin j) :
      Fintype.card (Models plane (T.val i).val) = 168 :=
    (models_card plane_cover (T.val i).property).trans aut_fano
  rw [Fintype.card_sigma,Fintype.card_embedding_eq] at h
  simpa only [Fintype.card_pi,hc,prod_const,card_univ,Fintype.card_fin,sum_const,smul_eq_mul,
    Fintype.card_prod,Fintype.card_subtype] using h

lemma blocks_bound (T : Tuple n j) : (blocks T).card ≤ j*7 := by
  apply card_biUnion_le.trans
  simp [(fano_size _).1]

lemma support_bound (T : Tuple n j) : (pts (blocks T)).card ≤ j*7 := by
  have h : pts (blocks T) ⊆ univ.biUnion (fun i => pts (T i).val) := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := point.mp hx
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨i,hi,point.mpr ⟨_,hb,xt⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  simp [(fano_size _).2]

def cap (j : ℕ) : ℕ := (2^(2^(j*7)))^j

lemma support_count (X : Finset (Fin n)) (h : X.card ≤ j*7) :
    (univ.filter fun T : Tuple n j => pts (blocks T) = X).card ≤ cap j := by
  let D := {T : Tuple n j // pts (blocks T) = X}
  let f : D → Fin j → ↥(X.powerset.powerset) := fun t i => ⟨(t.val i).val,by
    rw [mem_powerset]
    intro b hb
    rw [mem_powerset]
    intro x hx
    rw [← t.property]
    exact point.mpr ⟨_,sub t.val i hb,hx⟩⟩
  have hi : Function.Injective f := by
    intro a b e
    exact Subtype.ext (Function.Embedding.ext fun i =>
      Subtype.ext (congrArg (fun z : ↥(X.powerset.powerset) => z.val) (congrFun e i)))
  have c := Fintype.card_le_of_injective f hi
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_coe,card_powerset,card_powerset,
    Fintype.card_fin] at c
  exact c.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) h)) _)


/-! ## Uniform prescription probabilities and unlabelled copies -/

def prob (P : Sys n) := uProb (fun S : SteinerTripleSystem n => P ⊆ S.val)

def FixedLaw : Prop := ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in orders,
  ∀ P : Sys n, IsPacking P → P.card = b → |prob P * (n:ℝ)^b - 1| ≤ ε

lemma prob_pos (P : Sys n) : 0 ≤ prob P := by
  unfold prob
  rw [prob_card]
  positivity

lemma prob_zero {P : Sys n} (h : ¬IsPacking P) : prob P = 0 := by
  have t (S : SteinerTripleSystem n) : ¬ P ⊆ S.val := by
    intro hs
    exact h ⟨fun b hb => S.property.1 _ (hs hb),fun u v ne b hb c hc =>
      S.property.isPacking.2 _ _ ne _ (hs hb) _ (hs hc)⟩
  simp [prob,uProb,uExp,t]

lemma falling_limit (v : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial v:ℝ)/(n:ℝ)^v) orders (𝓝 1) := by
  induction v with
  | zero => simp [tendsto_const_nhds]
  | succ v ih =>
    have ht : Tendsto (fun n : ℕ => (n:ℝ)) orders atTop :=
      tendsto_natCast_atTop_atTop.mono_left inf_le_left
    have e := ((tendsto_const_nhds (x := (v:ℝ))).div_atTop ht).const_sub 1
    have g := e.mul ih
    rw [sub_zero,one_mul] at g
    apply g.congr'
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_gt_atTop v] with n hn _
    have : 0 < n := by omega
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn.le,pow_succ]
    field_simp

lemma prescription_sum (h : FixedLaw) (b v : ℕ)
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] (P : ∀ n, ι n → Sys n)
    (hp : ∀ n i, IsPacking (P n i)) (hc : ∀ n i, (P n i).card = b)
    {c : ℝ} (hcard : Tendsto (fun n => (Fintype.card (ι n):ℝ)/(n:ℝ)^v) orders (𝓝 c)) :
    Tendsto (fun n => (∑ i, prob (P n i)) * (n:ℝ)^b / (n:ℝ)^v) orders (𝓝 c) := by
  let f (n : ℕ) := (Fintype.card (ι n):ℝ)/(n:ℝ)^v
  suffices Tendsto (fun n => (∑ i, prob (P n i)) * (n:ℝ)^b / (n:ℝ)^v - f n)
      orders (𝓝 0) by
    simpa [f] using this.add hcard
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε / (|c|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h b δ hd,hcard.eventually (gt_mem_nhds (show c < |c|+1 by
    linarith [le_abs_self c]))] with n hq hn
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ (show δ*f n < ε from by
    unfold δ f
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hn he)
  unfold f
  rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ)^v by positivity),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have p := abs_sum_le_sum_abs (fun i => prob (P n i)*(n:ℝ)^b-1) univ
  have r := p.trans (sum_le_sum fun i _ => hq _ (hp n i) (hc n i))
  simpa only [sum_sub_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,
    mul_comm δ] using r

def countCopies (Q : Sys v) (S : SteinerTripleSystem n) :=
  (univ.filter fun P : Copies Q n => P.val ⊆ S.val).card

lemma count_mean (Q : Sys v) (n : ℕ) :
    uExp (fun S : SteinerTripleSystem n => (countCopies Q S:ℝ)) =
      ∑ P : Copies Q n, prob P.val := by
  simp only [countCopies,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    uExp,prob,uProb]
  rw [sum_comm,sum_div]
  congr! 6

/-- Mean divided by n^(v-b), with both powers natural even for dense configurations. -/
theorem thm_1_4_ii (h : FixedLaw) (Q : Sys v) (p : IsPacking Q) (cov : pts Q = univ) :
    Tendsto (fun n => uExp (fun S : SteinerTripleSystem n => (countCopies Q S:ℝ)) *
      (n:ℝ)^Q.card/(n:ℝ)^v) orders (𝓝 (1/(aut Q:ℝ))) := by
  have a : 0 < aut Q := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,by
    simp [relabel]⟩⟩
  simp_rw [count_mean]
  refine prescription_sum h Q.card v (ι := Copies Q) (fun _ i => i.val) ?_ ?_ ?_
  · rintro n ⟨_,e,rfl⟩; exact copy_packing p e
  · rintro n ⟨_,e,rfl⟩; exact size_copy _ _
  apply ((falling_limit v).div_const (aut Q:ℝ)).congr
  intro n
  rw [← copies_card cov, Nat.cast_mul]
  field_simp

def X₇ (S : SteinerTripleSystem n) := countCopies plane S

/-- The definition includes every embedded system of order seven. -/
theorem fano_iff {P B : Sys n} :
    IsFanoSubsystem P B ↔ P ⊆ B ∧
      ∃ S : SteinerTripleSystem 7, ∃ e : Fin 7 ↪ Fin n, copy S.val e = P := by
  constructor
  · rintro ⟨p,e,rfl⟩
    exact ⟨p,⟨plane,plane_sts⟩,e,rfl⟩
  · rintro ⟨p,S,e,rfl⟩
    obtain ⟨σ,hσ⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Iso S) by
      rw [iso_count]; decide)
    exact ⟨p,σ.toEmbedding.trans e,by rw [precomp,hσ]⟩

theorem X₇_eq (S : SteinerTripleSystem n) :
    X₇ S = (univ.filter fun P : Sys n => IsFanoSubsystem P S.val).card := by
  unfold X₇ countCopies
  refine card_bij (fun P _ => P.val) ?_ ?_ ?_
  · intro P hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,P.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro P hp
    obtain ⟨p,q⟩ := (mem_filter.mp hp).2
    exact ⟨⟨P,q⟩,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩

lemma tuple_card {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (j : ℕ) :
    (univ.filter fun T : Fin j ↪ α => ∀ i, P (T i)).card =
      (univ.filter P).card.descFactorial j := by
  let E : (Fin j ↪ {x // P x}) ≃ {T : Fin j ↪ α // ∀ i, P (T i)} :=
    { toFun := fun t => ⟨t.trans (Function.Embedding.subtype P),fun i => (t i).property⟩
      invFun := fun t => ⟨fun i => ⟨t.val i,t.property i⟩,fun i k h =>
        t.val.injective (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_subtype] using
    (Fintype.card_congr E).symm

def moment (n j : ℕ) := uExp (fun S : SteinerTripleSystem n => ((X₇ S).descFactorial j:ℝ))

lemma moment_sum (n j : ℕ) : moment n j = ∑ T : Tuple n j, prob (blocks T) := by
  have e (S : SteinerTripleSystem n) : (X₇ S).descFactorial j =
      (univ.filter fun T : Tuple n j => blocks T ⊆ S.val).card := by
    unfold X₇ countCopies
    refine (tuple_card (fun P : Fano n => P.val ⊆ S.val) j).symm.trans ?_
    apply congrArg Finset.card
    ext t
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro _
    exact ⟨fun h b hb => by
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
      exact h i hi,fun h i => (sub t i).trans h⟩
  simp only [moment,e,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    prob,uProb,uExp]
  rw [sum_comm,sum_div]
  congr! 6


def overlap (n j : ℕ) := ∑ T : Tuple n j with ¬Separate T, prob (blocks T)

lemma overlap_bound (h : FixedLaw) (j : ℕ) :
    ∀ᶠ n in orders, overlap n j ≤ ((j*7+1:ℕ):ℝ)*(cap j * (2/(n:ℝ))) := by
  have ev := (eventually_all_finset (range (j*7+1))).mpr
    (fun b _ => h b 1 zero_lt_one)
  filter_upwards [ev,(eventually_ge_atTop 1).filter_mono
    (show orders ≤ (atTop : Filter ℕ) from inf_le_left)] with n e hn
  have np : 0 < (n:ℝ) := by positivity
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  let ts := univ.filter fun T : Tuple n j => ¬Separate T
  have bnd (T : Tuple n j) (ht : T ∈ ts) :
      prob (blocks T) ≤ 2/(n:ℝ)^((pts (blocks T)).card+1) := by
    by_cases hp : IsPacking (blocks T)
    · have o := strict_overlap hp (mem_filter.mp ht).2
      have l := blocks_bound T
      have p := e _ (mem_range.mpr (Nat.lt_succ_of_le l)) _ hp rfl
      apply (le_div_iff₀ (by positivity)).mpr
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nn
        (show (pts (blocks T)).card+1 ≤ (blocks T).card by omega)) (prob_pos _))
      linarith [(abs_le.mp p).2]
    rw [prob_zero hp]
    positivity
  let f (T : Tuple n j) := (pts (blocks T)).card
  have m (T) (_ : T ∈ ts) : f T ∈ range (j*7+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (support_bound T))
  unfold overlap
  rw [← sum_fiberwise_of_maps_to m,← card_range (j*7+1),← nsmul_eq_mul,← sum_const,card_range]
  apply sum_le_sum
  intro v hv
  have hv' := Nat.le_of_lt_succ (mem_range.mp hv)
  let sel := ts.filter (fun T => f T = v)
  have b : sel.card ≤ n^v * cap j := by
    have cover : sel ⊆ (univ.powersetCard v).biUnion
        (fun X => univ.filter fun T : Tuple n j => pts (blocks T) = X) := by
      intro T ht
      exact mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ht).2⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => cap j) fun X hx => support_count X
      ((mem_powersetCard.mp hx).2.le.trans hv')).trans
    rw [sum_const,smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  have c : (sel.card:ℝ) ≤ (n:ℝ)^v * cap j := by exact_mod_cast b
  apply (sum_le_sum (g := fun _ => 2/(n:ℝ)^(v+1)) (fun T ht => by
    have hb := bnd T (mem_filter.mp ht).1
    have eq : (pts (blocks T)).card = v := (mem_filter.mp ht).2
    rwa [eq] at hb)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem factorial_moments (h : FixedLaw) (j : ℕ) :
    Tendsto (fun n => moment n j) orders (𝓝 ((1/168:ℝ)^j)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) orders atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have ov : Tendsto (fun n => overlap n j) orders (𝓝 0) := by
    have l := (((tendsto_const_nhds (x := (2:ℝ))).div_atTop ht).const_mul (cap j:ℝ)).const_mul
      ((j*7+1:ℕ):ℝ)
    simp only [mul_zero] at l
    exact squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => prob_pos _)
      (overlap_bound h j) l
  let I (n : ℕ) := {T : Tuple n j // Separate T}
  have c : Tendsto (fun n => (Fintype.card (I n):ℝ)/(n:ℝ)^(j*7)) orders
      (𝓝 ((1/168:ℝ)^j)) := by
    rw [div_pow,one_pow]
    apply ((falling_limit (j*7)).div_const ((168:ℝ)^j)).congr
    intro n
    rw [← disjoint_count]
    unfold I
    rw [Fintype.card_subtype]
    push_cast
    field_simp
  have d := prescription_sum h (j*7) (j*7) (ι := I) (fun _ T => blocks T.val)
    (fun _ T => sep_packing T.property) (fun _ T => sep_size T.property) c
  have l := d.add ov
  rw [add_zero] at l
  apply l.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 1] with n hn _
  rw [mul_div_cancel_right₀ _ (by positivity),moment_sum,overlap]
  unfold I
  rw [← sum_filter_add_sum_filter_not univ Separate (fun T : Tuple n j => prob (blocks T)),
    ← sum_subtype (univ.filter Separate) (by simp) (fun T : Tuple n j => prob (blocks T))]


/-! ## Point probabilities by finite sieve bounds -/

lemma desc_split (x k i : ℕ) :
    x.descFactorial (k+i) = x.descFactorial k * (x-k).descFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
    ring

def term (m : ℕ → ℝ) (k i : ℕ) := m (k+i) / (k.factorial * (i.factorial:ℝ))
def sieve (m : ℕ → ℝ) (k r : ℕ) := ∑ i ∈ range (r+1), (-1:ℝ)^i * term m k i

lemma term_count (x k i : ℕ) :
    term (fun j => (x.descFactorial j:ℝ)) k i = (x.choose k:ℝ)*(x-k).choose i := by
  rw [term,desc_split,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have a : 0 < (k.factorial:ℝ) := by positivity
  have b : 0 < (i.factorial:ℝ) := by positivity
  field_simp

lemma sieve_point (x k r : ℕ) :
    |(if x = k then (1:ℝ) else 0) - sieve (fun j => (x.descFactorial j:ℝ)) k r| ≤
      term (fun j => (x.descFactorial j:ℝ)) k r := by
  unfold sieve
  simp_rw [term_count]
  have eq : (∑ i ∈ range (r+1), (-1:ℝ)^i*((x.choose k:ℝ)*(x-k).choose i)) =
      (x.choose k:ℝ) * ∑ i ∈ range (r+1), (-1:ℝ)^i*(x-k).choose i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  rcases lt_trichotomy x k with h | rfl | h
  · simp [h.ne,Nat.choose_eq_zero_of_lt h]
  · rw [ite_eq_left rfl,Nat.sub_self,Nat.choose_self,Nat.cast_one,one_mul]
    rw [sum_eq_single 0] <;> simp
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show x-k ≠ 0 by omega)
    have a : (∑ i ∈ range (r+1), (-1:ℝ)^i*(d+1).choose i) = (-1:ℝ)^r*d.choose r := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := d) (m := r))
    rw [ite_eq_right h.ne',zero_sub,abs_neg,hd,a,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_succ d r) (by positivity)

lemma sieve_general {Ω : Type} [Fintype Ω] (X : Ω → ℕ) (k r : ℕ) :
    |uProb (fun S : Ω => X S = k) - sieve (fun j => uExp (fun s => ((X s).descFactorial j:ℝ))) k r| ≤
      term (fun j => uExp (fun s => ((X s).descFactorial j:ℝ))) k r := by
  let m (s : Ω) (j : ℕ) := ((X s).descFactorial j:ℝ)
  let g (s : Ω) := if X s = k then (1:ℝ) else 0
  have t (i) : term (fun j => uExp (fun s => ((X s).descFactorial j:ℝ))) k i = uExp (fun s => term (m s) k i) := by
    simp only [term,uExp,m,← sum_div]
    ring
  have z : sieve (fun j => uExp (fun s => ((X s).descFactorial j:ℝ))) k r = uExp (fun s => sieve (m s) k r) := by
    unfold sieve
    simp_rw [t,uExp]
    rw [sum_comm (s := (univ : Finset (Ω))),sum_div]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,mul_div_assoc]
  rw [z,t]
  have hg : uProb (fun s => X s = k) = uExp g := by
    unfold uProb g
    congr! 4
  rw [hg]
  simp only [uExp,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (show (0:ℝ) ≤ Fintype.card Ω by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  exact sieve_point (X s) k r

lemma sieve_mean (n k r : ℕ) :
    |uProb (fun S : SteinerTripleSystem n => X₇ S = k) - sieve (moment n) k r| ≤
      term (moment n) k r := by
  exact sieve_general X₇ k r

def rate : ℝ := 1/168
def masses (k : ℕ) := exp (-rate)*rate^k/k.factorial

lemma series (x : ℝ) : HasSum (fun i : ℕ => x^i/(i.factorial:ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma sieve_limit (k : ℕ) :
    Tendsto (sieve (fun j => rate^j) k) atTop (𝓝 (masses k)) ∧
    Tendsto (term (fun j => rate^j) k) atTop (𝓝 0) := by
  constructor
  · have l := ((series (-rate)).mul_left (rate^k/k.factorial)).tendsto_sum_nat
    rw [show rate^k/k.factorial*exp (-rate) = masses k by unfold masses; ring] at l
    apply (l.comp (tendsto_add_atTop_nat 1)).congr
    intro r
    simp only [Function.comp_apply,sieve,term]
    apply sum_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul rate,mul_pow,pow_add]
    ring
  · have l := (series rate).summable.tendsto_atTop_zero.const_mul (rate^k/k.factorial)
    rw [mul_zero] at l
    apply l.congr
    intro i
    rw [term,pow_add]; ring

theorem poisson_prob (h : FixedLaw) (k : ℕ) :
    Tendsto (fun n => uProb (fun S : SteinerTripleSystem n => X₇ S = k)) orders
      (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ)^k / k.factorial)) := by
  let L (i : ℕ) := rate ^ i
  have t (i) : Tendsto (fun n => term (moment n) k i) orders (𝓝 (term L k i)) :=
    (factorial_moments h (k+i)).div_const _
  have s (r) : Tendsto (fun n => sieve (moment n) k r) orders (𝓝 (sieve L k r)) :=
    tendsto_finsetSum _ fun i _ => (t i).const_mul _
  rw [show (-1:ℝ)/168 = -rate by unfold rate; ring]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have d : 0 < ε/4 := by positivity
  obtain ⟨r,a,b⟩ := ((Metric.tendsto_nhds.mp (sieve_limit k).1 _ d).and
    ((sieve_limit k).2.eventually (gt_mem_nhds d))).exists
  filter_upwards [Metric.tendsto_nhds.mp (s r) _ d,
    (t r).eventually (gt_mem_nhds (show term L k r < ε/2 by
      exact b.trans (by linarith)))] with n c u
  change dist _ (masses k) < ε
  change dist (sieve L k r) (masses k) < ε/4 at a
  rw [Real.dist_eq] at a c ⊢
  exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp (sieve_mean n k r)).1,
    (abs_le.mp (sieve_mean n k r)).2,(abs_lt.mp a).1,(abs_lt.mp a).2,
    (abs_lt.mp c).1,(abs_lt.mp c).2])


theorem poisson_positive (h : FixedLaw) :
    Tendsto (fun n => uProb (fun S : SteinerTripleSystem n => X₇ S ≥ 1)) orders
      (𝓝 (1-Real.exp (-1/168))) ∧ 0 < 1-Real.exp (-1/168) := by
  constructor
  · have t := (factorial_moments h 0).sub (poisson_prob h 0)
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one] at t
    apply t.congr
    intro n
    rw [moment,uProb,uProb,uExp,uExp,uExp,← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro s _
    by_cases e : X₇ s = 0
    · simp [e]
    simp [e,show X₇ s ≥ 1 by omega]
  · exact sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))


/-! ## Admitted patterns

Fix R outside X. Varying one point by transpositions fixing X gives the
conditional pattern estimate directly, even if no system contains Q. -/

variable {Q : Sys n} {X R : Finset (Fin n)}

def total (Q : Sys n) := stsCard (fun B => Q ⊆ B)
def fibre (Q : Sys n) (τ : ReservePattern R) := stsCard (fun B => Q ⊆ B ∧ Realizes τ B)
def admitted (R X : Finset (Fin n)) :=
  univ.filter fun τ : ReservePattern R => ∀ e, (τ e).val ∉ X

lemma fixes (σ : Equiv.Perm (Fin n)) (h : ∀ x ∈ pts Q, σ x = x) (B : Sys n) :
    Q ⊆ relabel σ B ↔ Q ⊆ B := by
  have w (t) (ht : t ∈ Q) : t.map σ.toEmbedding = t := by
    ext y
    rw [Finset.mem_map]
    exact ⟨fun ⟨x,hx,e⟩ => (show x = y from (h x (point.mpr ⟨_,ht,hx⟩)).symm.trans e) ▸ hx,
      fun hy => ⟨y,hy,h y (point.mpr ⟨_,ht,hy⟩)⟩⟩
  exact ⟨fun p t ht => (map_mem_relabel σ).mp (by rw [w t ht]; exact p ht),
    fun p t ht => by simpa only [w t ht] using (map_mem_relabel σ).mpr (p ht)⟩

lemma one_image (D : Finset (Fin n)) (q : pts Q ⊆ D) {u : Fin n} (hu : u ∉ D)
    (P : Fin n → Sys n → Prop)
    (equiv : ∀ σ : Equiv.Perm (Fin n), (∀ x ∈ D, σ x = x) →
      ∀ B, P u B ↔ P (σ u) (relabel σ B))
    (uniq : ∀ B, IsSTS B → ∀ x y, P x B → P y B → x = y) :
    (n-D.card) * stsCard (fun B => Q ⊆ B ∧ P u B) ≤ total Q := by
  have w (y) (hy : y ∈ Dᶜ) :
      stsCard (fun B => Q ⊆ B ∧ P y B) = stsCard (fun B => Q ⊆ B ∧ P u B) := by
    symm
    have m : ∀ x ∈ D, Equiv.swap u y x = x := fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; exact mem_compl.mp hy hx)
    apply stsCard_relabel (Equiv.swap u y)
    intro B
    rw [fixes _ (fun x hx => m x (q hx)),equiv _ m B,Equiv.swap_apply_left]
  have c : Dᶜ.card = n-D.card := by rw [card_compl,Fintype.card_fin]
  rw [← c,← smul_eq_mul,← sum_const,← sum_congr rfl w,sum_stsCard Dᶜ
    (fun i B => Q ⊆ B ∧ P i B)]
  unfold total stsCard
  rw [← filter_filter,card_filter]
  apply sum_le_sum
  intro B hB
  split
  · apply card_le_one.mpr
    intro x hx y hy
    exact uniq B (mem_filter.mp hB).2 x y (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2
  · simp_all only [false_and,filter_false,card_empty,le_refl]

def miss (R X : Finset (Fin n)) (B : Sys n) :=
  ¬ ∃ τ ∈ admitted R X, Realizes τ B

def hit (p : Finset (Fin n) × Fin n) (B : Sys n) := insert p.2 p.1 ∈ B

lemma counted {p : Sys n → Prop} {B : Sys n}
    (h : B ∈ (univ.filter fun U => IsSTS U ∧ p U)) : IsSTS B ∧ p B := (mem_filter.mp h).2

lemma hit_bound (q : pts Q ⊆ X) (d : Disjoint R X)
    {p : Finset (Fin n) × Fin n} (h : p ∈ R.powersetCard 2 ×ˢ (R ∪ X)) :
    (n-X.card-3)*stsCard (fun B => Q ⊆ B ∧ hit p B) ≤ total Q := by
  rcases p with ⟨t,z⟩
  obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_product.mp h).1
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp c
  by_cases hz : z = y
  · have e : stsCard (fun B => Q ⊆ B ∧ hit ({x,y},z) B) = 0 := by
      rw [stsCard,card_eq_zero,eq_empty_iff_forall_notMem]
      intro B hB
      obtain ⟨hs,_,hb⟩ := counted (p := fun B => Q ⊆ B ∧ hit ({x,y},z) B) hB
      change insert z ({x,y} : Finset _) ∈ B at hb
      rw [hz,insert_eq_of_mem (by simp : y ∈ ({x,y} : Finset _))] at hb
      have k := hs.1 _ hb
      simp [xy] at k
    rw [e,mul_zero]; omega
  let D := insert z (insert x X)
  have hy : y ∉ D := by
    simp [D,Ne.symm hz,xy.symm,disjoint_left.mp d (s (by simp : y ∈ ({x,y} : Finset _)))]
  have w := one_image (Q := Q) D (q.trans (by unfold D; grind)) hy
    (fun a B => ({z,x,a} : Finset _) ∈ B) (by
      intro σ m B
      have a := m z (by simp [D])
      have b := m x (by simp [D])
      simpa [a,b] using (map_mem_relabel (B := B) (b := {z,x,y}) σ).symm)
    (fun _ hb _ _ => third_unique hb.isPacking)
  apply le_trans _ w
  apply Nat.mul_le_mul_right
  unfold D
  have := card_insert_le z (insert x X)
  have := card_insert_le x X
  omega

lemma collision_bound (q : pts Q ⊆ X) (d : Disjoint R X)
    {p : Finset (Fin n) × Finset (Fin n)} (h : p ∈ disjointPairs R) :
    (n-X.card-3)*stsCard (fun B => Q ⊆ B ∧ SameThird p B) ≤ total Q := by
  rcases p with ⟨t,u⟩
  simp only [disjointPairs,mem_filter,mem_product,mem_powersetCard] at h
  obtain ⟨⟨⟨_,c⟩,⟨s,b⟩⟩,a⟩ := h
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp c
  obtain ⟨i,k,ik,rfl⟩ := card_eq_two.mp b
  let D := insert i (insert x (insert y X))
  have hk : k ∉ D := by
    have kn := disjoint_right.mp a (by simp : k ∈ ({i,k} : Finset _))
    simp only [mem_insert,mem_singleton,not_or] at kn
    simp [D,ik.symm,kn,disjoint_left.mp d (s (by simp : k ∈ ({i,k} : Finset _)))]
  have w := one_image (Q := Q) D (q.trans (by unfold D; grind)) hk
    (fun l B => SameThird ({x,y},{i,l}) B) (by
      intro σ m B
      have ax := m x (by simp [D])
      have ay := m y (by simp [D])
      have ai := m i (by simp [D])
      unfold SameThird
      rw [← σ.symm.exists_congr_right]
      simp [mem_relabel,σ.symm_apply_eq.mpr ax.symm,σ.symm_apply_eq.mpr ay.symm,
        σ.symm_apply_eq.mpr ai.symm]) (by
        rintro B hb l r ⟨z,hz,hl⟩ ⟨z',hz',hr⟩
        have rot (t : Fin n) : insert t ({x,y} : Finset _) = {x,y,t} := by
          ext; simp; tauto
        rw [rot] at hz hz'
        have := third_unique hb.isPacking hz hz'
        subst z'
        exact third_unique hb.isPacking hl hr)
  apply le_trans _ w
  apply Nat.mul_le_mul_right
  unfold D
  have := card_insert_le i (insert x (insert y X))
  have := card_insert_le x (insert y X)
  have := card_insert_le y X
  omega


def budget (R X : Finset (Fin n)) :=
  (R.powersetCard 2 ×ˢ (R ∪ X)).card + (disjointPairs R).card

lemma miss_bound (q : pts Q ⊆ X) (d : Disjoint R X) :
    (n-X.card-3)*stsCard (fun B => Q ⊆ B ∧ miss R X B) ≤ budget R X * total Q := by
  let A := R.powersetCard 2 ×ˢ (R ∪ X)
  let C := disjointPairs R
  let p := fun B => ∃ i ∈ A, Q ⊆ B ∧ hit i B
  let r := fun B => ∃ i ∈ C, Q ⊆ B ∧ SameThird i B
  have w : stsCard (fun B => Q ⊆ B ∧ miss R X B) ≤ stsCard p + stsCard r := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro B hB
    obtain ⟨s,b,m⟩ := counted (p := fun B => Q ⊆ B ∧ miss R X B) hB
    simp only [mem_union,mem_filter,mem_univ,true_and]
    rcases good_or (R := R) s with ⟨τ,hτ⟩|⟨t,ht,hb⟩|⟨e,he,f,hf,hd,hz⟩
    · have a : ¬∀ i, (τ i).val ∉ X := fun a =>
        m ⟨τ,mem_filter.mpr ⟨mem_univ _,a⟩,hτ⟩
      push Not at a
      obtain ⟨i,hi⟩ := a
      exact Or.inl ⟨s,⟨i.val,(τ i).val⟩,mem_product.mpr ⟨i.property,mem_union_right _ hi⟩,b,hτ i⟩
    · obtain ⟨subt,c⟩ := mem_powersetCard.mp ht
      obtain ⟨x,y,z,_,_,yz,rfl⟩ := card_eq_three.mp c
      exact Or.inl ⟨s,⟨{y,z},x⟩,mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨(subset_insert _ _).trans subt,by simp [yz]⟩,mem_union_left _ (subt (by simp))⟩,b,hb⟩
    · exact Or.inr ⟨s,(e,f),mem_filter.mpr ⟨mem_product.mpr ⟨he,hf⟩,hd⟩,b,hz⟩
  apply (Nat.mul_le_mul_left _ w).trans
  rw [budget,Nat.add_mul,Nat.mul_add]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_left _ (stsCard_exists_le A (fun i B => Q ⊆ B ∧ hit i B))).trans
    rw [mul_sum]
    exact (sum_le_sum fun _ hi => hit_bound q d hi).trans (by simp)
  · apply (Nat.mul_le_mul_left _ (stsCard_exists_le C (fun i B => Q ⊆ B ∧ SameThird i B))).trans
    rw [mul_sum]
    exact (sum_le_sum fun _ hi => collision_bound q d hi).trans (by simp)

lemma admitted_sum (Q : Sys n) (R X : Finset (Fin n)) :
    (∑ τ ∈ admitted R X, fibre Q τ) + stsCard (fun B => Q ⊆ B ∧ miss R X B) = total Q := by
  unfold fibre
  rw [sum_stsCard (admitted R X) (fun τ B => Q ⊆ B ∧ Realizes τ B)]
  unfold total stsCard
  rw [← filter_filter,← filter_filter,card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro B hb
  by_cases p : Q ⊆ B
  · simp only [p,true_and,ite_true]
    by_cases m : miss R X B
    · rw [ite_eq_left m,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun t ht =>
        m ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩))]
    rw [ite_eq_right m,add_zero]
    unfold miss at m
    obtain ⟨τ,hτ,r⟩ := not_not.mp m
    apply card_eq_one.mpr
    refine ⟨τ,?_⟩
    ext σ
    rw [mem_filter,mem_singleton]
    exact ⟨fun a => Realizes.unique (mem_filter.mp hb).2.isPacking a.2 r,
      by rintro rfl; exact ⟨hτ,r⟩⟩
  simp [p]


/-! ## Change of density on pairs of graphs -/

section Averages
variable {Ω : Type} [Fintype Ω]

lemma avg_mul (a : ℝ) (f : Ω → ℝ) :
    uExp (fun x => a*f x) = a*uExp f := by rw [uExp,uExp,← mul_sum,mul_div_assoc]
lemma avg_add (f g : Ω → ℝ) : uExp (fun x => f x+g x) = uExp f+uExp g := by
  rw [uExp,uExp,uExp,sum_add_distrib,add_div]
lemma avg_sub (f g : Ω → ℝ) : uExp (fun x => f x-g x) = uExp f-uExp g := by
  rw [uExp,uExp,uExp,sum_sub_distrib,sub_div]
lemma avg_div (f : Ω → ℝ) (a : ℝ) : uExp (fun x => f x/a) = uExp f/a := by
  rw [uExp,uExp,← sum_div]; ring

def fourthCap (t : ℝ) := ((1+t)/(1-4*t))^4*(1+t)

/-- The estimate on the exceptional event uses only a fourth moment,
via y ≤ t y^4 + 1/t. The tilted density has mean one. -/
theorem change_density [Nonempty Ω] (y z : Ω → ℝ) (bad : Ω → Prop) {t : ℝ}
    (ht : 0 < t) (hu : t < 1/8)
    (hy : ∀ x, 0 ≤ y x) (hz : ∀ x, 0 ≤ z x)
    (mean : uExp y = 1) (four : uExp (fun x => y x^4) ≤ 1+t)
    (rare : uProb bad ≤ t^2)
    (upper : ∀ x, z x ≤ (1+t)*y x)
    (lower : ∀ x, ¬bad x → (1-t)*y x ≤ z x) :
    |uExp z - 1| ≤ 4*t ∧ 0 < uExp z ∧
      (∀ x, z x/uExp z ≤ (1+t)/(1-4*t)*y x) ∧
      1 ≤ uExp (fun x => (z x/uExp z)^4) ∧
      uExp (fun x => (z x/uExp z)^4) ≤ fourthCap t := by
  let I (x) := if bad x then (1:ℝ) else 0
  have small : uExp I ≤ t^2 := rare
  have a := mono (f := fun x => (1-t)*y x - (t*y x^4 + (1/t)*I x)) (g := z) (by
    intro x
    have p := hy x
    unfold I
    split
    · have k : y x ≤ t*y x^4 + 1/t := by
        by_cases e : y x ≤ 1/t
        · exact e.trans (le_add_of_nonneg_left (by positivity))
        have w : 1 < y x*t := (div_lt_iff₀ ht).mp (lt_of_not_ge e)
        have o : 1 ≤ y x := by nlinarith
        have r := pow_le_pow_right₀ o (show 2 ≤ 4 by decide)
        nlinarith [mul_le_mul_of_nonneg_left r ht.le,mul_le_mul_of_nonneg_left w.le p,
          one_div_pos.mpr ht]
      linarith [hz x,mul_nonneg ht.le p]
    · rename_i h
      linarith [lower x h,mul_nonneg ht.le (show 0 ≤ y x^4 by positivity)])
  rw [avg_sub,avg_mul,mean,avg_add,avg_mul,avg_mul] at a
  have b := mono upper
  rw [avg_mul,mean] at b
  have c : 1/t*uExp I ≤ t := by
    apply (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 1/t)).trans
    exact le_of_eq (by field_simp)
  have l : 1-4*t ≤ uExp z := by
    nlinarith only [a,c,mul_le_mul_of_nonneg_left four ht.le,
      mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith) ht.le]
  have p : 0 < uExp z := by linarith
  have r (x) : z x/uExp z ≤ (1+t)/(1-4*t)*y x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by have := hy x; positivity) (upper x) (by linarith) l
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,p,r,?_,?_⟩
  · have w := mono (f := fun x => 4*(z x/uExp z)-3)
      (g := fun x => (z x/uExp z)^4) (fun x => by
        nlinarith [sq_nonneg (z x/uExp z-1),sq_nonneg ((z x/uExp z)^2-1)])
    rw [avg_sub,avg_mul,avg_div,div_self p.ne',constant] at w
    linarith
  · have w := mono (fun x => pow_le_pow_left₀ (div_nonneg (hz x) p.le) (r x) 4)
    simp only [mul_pow,avg_mul] at w
    exact w.trans (mul_le_mul_of_nonneg_left four (by positivity))

end Averages

def boundary (Q : Sys n) := Q.biUnion fun t => t.powersetCard 2
lemma boundary_card (p : IsPacking Q) : (boundary Q).card ≤ 3*Q.card := by
  apply card_biUnion_le.trans
  rw [sum_congr rfl (g := fun _ => 3) (fun b hb => by
    rw [card_powersetCard,p.1 b hb]; decide)]
  simp [mul_comm]

/-- Pair moments under the original uniform law, as in Proposition 5.7. -/
structure TupleMoments {Ω : Type} [Fintype Ω] (y : Ω → ℝ) (η : ℝ) : Prop where
  first : |uExp y - 1| ≤ η
  second : |uExp (fun x => y x^2) - 1| ≤ η

/- The inequalities of the three-colour reduction work on any restricted
slice with the indicated pair projection and cyclic symmetry. -/
namespace Bounds
def power (y : ℝ) := (√y)^3

theorem young (g : ℝ) {y : ℝ} (h : 0 ≤ y) :
    g * power y ≤ (1/4)*g^4 + (3/4)*y^2 := by
  have e : (√y)^4 = y^2 := by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt h]
  rw [← e,power]
  nlinarith only [mul_nonneg (sq_nonneg (g-√y))
    (add_nonneg (sq_nonneg (g+√y)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (√y))))]

lemma roots {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √(a*b)*√(b*c)*√(c*a) = a*b*c := by
  rw [sqrt_mul ha,sqrt_mul hb,sqrt_mul hc]
  calc
    _ = (√a)^2*(√b)^2*(√c)^2 := by ring
    _ = _ := by rw [sq_sqrt ha,sq_sqrt hb,sq_sqrt hc]

theorem amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*(a*b*c) ≤ power (a*b) + power (b*c) + power (c*a) := by
  rw [← roots ha hb hc,power,power,power]
  generalize hx : √(a*b) = x
  generalize hy : √(b*c) = y
  generalize hz : √(c*a) = z
  have h : 0 ≤ x+y+z := by rw [← hx,← hy,← hz]; positivity
  nlinarith only [mul_nonneg h (add_nonneg (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (y-z)))
    (sq_nonneg (z-x)))]

lemma root_loss {a : ℝ} (ha : 0 ≤ a) : 1 - min 1 (√a) ≤ |a-1| := by
  rcases le_total 1 (√a) with h|h
  · rw [min_eq_left h,sub_self]; exact abs_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_sqrt ha,neg_le_abs (a-1),sqrt_nonneg a]

theorem lower {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 - a*b*c ≤ |a*b-1| + |b*c-1| + |c*a-1| := by
  have h (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
      1 - x*y ≤ (1-x)+(1-y) := by nlinarith
  have q (x : ℝ) : min 1 (√x) ≤ 1 := min_le_left ..
  have e : min 1 (√(a*b)) * min 1 (√(b*c)) ≤ 1 :=
    (mul_le_mul (q _) (q _) (by positivity) (by norm_num)).trans_eq (one_mul _)
  rw [← roots ha hb hc]
  apply le_trans (b := 1-min 1 (√(a*b))*min 1 (√(b*c))*min 1 (√(c*a)))
  · gcongr <;> exact min_le_right ..
  linarith [h _ _ e (q (c*a)),h _ _ (q (a*b)) (q (b*c)),
    root_loss (mul_nonneg ha hb),root_loss (mul_nonneg hb hc),root_loss (mul_nonneg hc ha)]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {g y : Ω → ℝ} {t : ℝ}

lemma pair_loss (ht : 0 < t) (ht' : t ≤ 1)
    (h4 : uExp (fun x => g x ^ 4) ≤ 1+t^2) (hy : TupleMoments y (t^2)) :
    uExp (fun x => g x * |y x - 1|) ≤ 3*t := by
  have h2 : uExp (fun x => g x ^ 2) ≤ 1+t^2 := by
    have h := mono (f := fun x => 2 * g x^2) (g := fun x => g x^4 + 1)
      fun x => by nlinarith [sq_nonneg (g x^2-1)]
    rw [avg_mul,avg_add,constant] at h
    linarith [sq_nonneg t]
  have h := mono (f := fun x => 2*t*(g x * |y x-1|))
    (g := fun x => t^2*g x^2 + (y x^2 - 2*y x + 1))
    fun x => by
      have l := sq_nonneg (t*g x-|y x-1|)
      rw [sub_sq,sq_abs] at l
      linarith
  rw [avg_mul,avg_add,avg_mul,avg_add,avg_sub,avg_mul,constant] at h
  have a := (abs_le.mp hy.first).1
  have b := (abs_le.mp hy.second).2
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  nlinarith only [h,a,b,mul_le_mul_of_nonneg_left (h2.trans
    (show 1+t^2 ≤ 2 by nlinarith)) (sq_nonneg t)]


lemma triple_bound {D : Type} [Fintype D] [Nonempty D]
    (f : D → Fin 3 → ℝ) (hf : ∀ x i, 0 ≤ f x i) (yn : ∀ p, 0 ≤ y p)
    (rot : ∀ φ : ℝ → ℝ,
      uExp (fun x => φ (f x 1*f x 2)) = uExp (fun x => φ (f x 0*f x 1)) ∧
      uExp (fun x => φ (f x 2*f x 0)) = uExp (fun x => φ (f x 0*f x 1)))
    (proj : ∀ φ : ℝ → ℝ,
      uExp (fun x => φ (f x 0*f x 1)) = uExp (fun p => g p * φ (y p)))
    (ht : 0 < t) (ht' : t ≤ 1)
    (h4 : uExp (fun p => g p^4) ≤ 1+t^2) (hy : TupleMoments y (t^2)) :
    |uExp (fun x => f x 0*f x 1*f x 2)-1| ≤ 9*t := by
  have hl := mono fun x => lower (hf x 0) (hf x 1) (hf x 2)
  have hu := mono fun x => amgm (hf x 0) (hf x 1) (hf x 2)
  obtain ⟨a,b⟩ := rot (fun z => |z-1|)
  obtain ⟨d,e⟩ := rot power
  rw [avg_sub,constant,avg_add,avg_add,a,b,proj (fun z => |z-1|)] at hl
  rw [avg_mul,avg_add,avg_add,d,e,proj] at hu
  have hY := mono fun p => young (g p) (yn p)
  rw [avg_add,avg_mul,avg_mul] at hY
  rw [abs_le]
  constructor
  · linarith only [hl,pair_loss ht ht' h4 hy]
  · nlinarith only [hu,hY,h4,(abs_le.mp hy.second).2,ht,ht']

end Bounds

/-- The pair space and the space of decompositions are finite. The
permutation on decompositions rotates the colours and acts on points
only inside the image of the reserve injection. -/
structure Model {n : ℕ} {R : Finset (Fin n)} (τ : ReservePattern R) where
  Ω : Type
  Δ : Type
  [pairs : Fintype Ω]
  [tuples : Fintype Δ]
  [inh : Nonempty Ω]
  F : Ω → Sys n
  pair : Δ → Ω
  packing : Δ → Sys n
  f : Δ → Fin 3 → ℝ
  f_pos : ∀ d i, 0 ≤ f d i
  y : Ω → ℝ
  y_pos : ∀ x, 0 ≤ y x
  pair_value : ∀ d, y (pair d) = f d 0 * f d 1
  complete : Δ → Finset (Sys n)
  distinct : Pairwise fun d e => Disjoint (complete d) (complete e)
  all : ∀ B, (∃ d, B ∈ complete d) ↔ IsSTS B ∧ Realizes τ B
  inside : ∀ d B, B ∈ complete d → ∀ Q : Sys n, Disjoint R (pts Q) → (Q ⊆ packing d ↔ Q ⊆ B)
  scale : ℝ
  weight : ∀ d, ((complete d).card:ℝ)*Fintype.card Ω = scale*(f d 0*f d 1*f d 2)
  scale_pos : 0 < scale
  rot : Equiv.Perm Δ
  perm : Equiv.Perm (Fin n)
  support : ∀ x, (∀ e, (τ e).val ≠ x) → perm x = x
  action : ∀ d, packing (rot d) = relabel perm (packing d)
  cycle : ∀ d i, f (rot d) i = f d (i+1)
  blocked : ∀ d, Disjoint (F (pair d)) (boundary (packing d))
  pack : ∀ d, IsPacking (packing d)

attribute [instance] Model.pairs Model.tuples Model.inh

namespace Model
variable {τ : ReservePattern R} (M : Model τ)

def slice (Q : Sys n) := univ.filter fun d => Q ⊆ M.packing d
def W (Q : Sys n) (x : M.Ω) : ℝ := ((M.slice Q).filter fun d => M.pair d = x).card
def w (Q : Sys n) := uExp (M.W Q)
def g (Q : Sys n) (x) := M.W Q x / M.w Q
def triple (Q : Sys n) :=
  (∑ d ∈ M.slice Q, M.f d 0*M.f d 1*M.f d 2)/((M.slice Q).card:ℝ)
def bad (Q : Sys n) (x : M.Ω) := ¬ Disjoint (M.F x) (boundary Q)

lemma mean_eq (Q : Sys n) :
    M.w Q = ((M.slice Q).card:ℝ)/Fintype.card M.Ω := by
  have a := sum_fiberwise (M.slice Q) M.pair (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at a
  unfold w uExp W
  rw [a]

lemma zero_blocked (x : M.Ω) (h : M.bad Q x) : M.W Q x = 0 := by
  unfold W
  rw [card_eq_zero.mpr, Nat.cast_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hs,rfl⟩ := mem_filter.mp hd
  apply h
  exact (M.blocked d).mono_right (biUnion_subset_biUnion_of_subset_left _
    (mem_filter.mp hs).2)

def cyclic (Q : Sys n) : Prop :=
  ∀ φ : (Fin 3 → ℝ) → ℝ, ∑ d ∈ M.slice Q, φ (M.f d) =
    ∑ d ∈ M.slice Q, φ (fun i => M.f d (i+1))

theorem exchangeable (avoid : ∀ e, (τ e).val ∉ pts Q) : M.cyclic Q := by
  intro φ
  symm
  apply sum_equiv M.rot
  · intro d
    simp only [slice,mem_filter,mem_univ,true_and,M.action]
    exact (fixes _ (fun x hx => M.support x (by
      intro e eq; exact avoid e (eq.symm ▸ hx))) _).symm
  · intro d _
    simp_rw [show M.f (M.rot d) = fun i => M.f d (i+1) from funext (M.cycle d)]

/-- The block-prescription half, only on nonempty compatible hosts.
The two exceptional cases are treated separately below. -/
def HostLaw (Q : Sys n) (t : ℝ) : Prop :=
  ∀ x, 0 < M.W ∅ x → ¬M.bad Q x →
    |(n-R.card:ℕ)^Q.card * M.W Q x / M.W ∅ x - 1| ≤ t

def Fourth (t : ℝ) : Prop :=
  0 < M.w ∅ ∧ uExp (fun x => M.g ∅ x ^ 4) ≤ 1+t

/-- Count the completions after restriction to a packing slice. -/
theorem identity (Q : Sys n) (d : Disjoint R (pts Q)) :
    (fibre Q τ:ℝ) = M.scale * M.w Q * M.triple Q := by
  have eq : fibre Q τ = ∑ a ∈ M.slice Q, (M.complete a).card := by
    rw [← card_biUnion (t := M.complete) (fun _ _ _ _ ne => M.distinct ne)]
    unfold fibre stsCard
    apply congrArg Finset.card
    ext B
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,slice]
    constructor
    · rintro ⟨hs,hq,hr⟩
      obtain ⟨a,ha⟩ := (M.all B).mpr ⟨hs,hr⟩
      exact ⟨a,(M.inside a B ha Q d).mpr hq,ha⟩
    · rintro ⟨a,hq,ha⟩
      obtain ⟨hs,hr⟩ := (M.all B).mp ⟨a,ha⟩
      exact ⟨hs,(M.inside a B ha Q d).mp hq,hr⟩
  rw [eq,M.mean_eq,triple]
  by_cases e : (M.slice Q).card = 0
  · simp [card_eq_zero.mp e]
  have u : 0 < (Fintype.card M.Ω:ℝ) := by positivity
  have v : 0 < ((M.slice Q).card:ℝ) := by positivity
  rw [Nat.cast_sum]
  field_simp
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  linarith [M.weight a]

lemma projected (Q : Sys n) (φ : ℝ → ℝ) :
    uExp (fun d : ↥(M.slice Q) => φ (M.f d.val 0*M.f d.val 1)) =
      uExp (fun x => M.g Q x * φ (M.y x)) := by
  have e := sum_fiberwise (M.slice Q) M.pair (fun d => φ (M.y (M.pair d)))
  have w (x) : ∑ d ∈ (M.slice Q).filter (fun d => M.pair d = x), φ (M.y (M.pair d)) =
      M.W Q x * φ (M.y x) := by
    rw [sum_congr rfl (g := fun _ => φ (M.y x)) (fun d hd => by rw [(mem_filter.mp hd).2]),
      sum_const,nsmul_eq_mul,W]
  simp_rw [w] at e
  simp only [uExp,g,mean_eq,← M.pair_value,Fintype.card_coe,
    div_mul_eq_mul_div,← sum_div]
  rw [← sum_coe_sort (M.slice Q)] at e
  have u : 0 < (Fintype.card M.Ω:ℝ) := by positivity
  rw [e,div_div_eq_mul_div,div_right_comm _ ((M.slice Q).card:ℝ),mul_div_cancel_right₀ _ u.ne']

theorem estimate {Q : Sys n} {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2)
    (hy : TupleMoments M.y ((δ/9)^2)) (hw : 0 < M.w Q) (cy : M.cyclic Q)
    (h4 : uExp (fun x => M.g Q x^4) ≤ 1+(δ/9)^2) :
    |M.triple Q - 1| ≤ δ := by
  have a : Nonempty ↥(M.slice Q) := by
    apply nonempty_coe_sort.mpr
    by_contra h
    rw [M.mean_eq,not_nonempty_iff_eq_empty.mp h] at hw
    simp at hw
  let f (d : ↥(M.slice Q)) := M.f d.val
  have rot (φ : ℝ → ℝ) :
      uExp (fun x => φ (f x 1*f x 2)) = uExp (fun x => φ (f x 0*f x 1)) ∧
      uExp (fun x => φ (f x 2*f x 0)) = uExp (fun x => φ (f x 0*f x 1)) := by
    have b := cy (fun v => φ (v 0*v 1))
    have c := cy (fun v => φ (v 1*v 2))
    simp only [uExp,f]
    simp only [← sum_coe_sort (M.slice Q)] at b c
    exact ⟨congrArg (· / _) b.symm,congrArg (· / _) (b.trans c).symm⟩
  have r := Bounds.triple_bound f (fun d => M.f_pos d.val) M.y_pos rot
    (M.projected Q) (by positivity) (by linarith) h4 hy
  rw [show 9*(δ/9) = δ by ring] at r
  simpa only [uExp,f,← sum_coe_sort (M.slice Q),Fintype.card_coe,triple] using r

lemma nonneg (Q : Sys n) (x) : 0 ≤ M.W Q x := by unfold W; positivity
lemma subset (Q : Sys n) (x) : M.W Q x ≤ M.W ∅ x := by
  unfold W
  gcongr
  simp [slice]

lemma tilt {t : ℝ} (ht : 0 < t) (hu : t < 1/8)
    (h : M.HostLaw Q t) (p : M.Fourth t) (rare : uProb (M.bad Q) ≤ t^2) :
    |((n-R.card:ℕ):ℝ)^Q.card * M.w Q / M.w ∅ - 1| ≤ 4*t ∧ 0 < M.w Q ∧
      1 ≤ uExp (fun x => M.g Q x ^ 4) ∧ uExp (fun x => M.g Q x ^ 4) ≤ fourthCap t := by
  let a := ((n-R.card:ℕ):ℝ)^Q.card
  have w := p.1
  let z (x) := a * M.W Q x / M.w ∅
  have a0 : 0 ≤ a := by unfold a; positivity
  have bounds (x) : z x ≤ (1+t)*M.g ∅ x ∧ (¬M.bad Q x → (1-t)*M.g ∅ x ≤ z x) := by
    unfold z g
    by_cases b : M.bad Q x
    · rw [M.zero_blocked x b,mul_zero,zero_div]
      exact ⟨mul_nonneg (by positivity) (div_nonneg (M.nonneg _ _) w.le),fun e => (e b).elim⟩
    by_cases hx : 0 < M.W ∅ x
    · have l := abs_le.mp (h x hx b)
      rw [mul_div_assoc' ,mul_div_assoc']
      constructor
      · exact div_le_div_of_nonneg_right ((div_le_iff₀ hx).mp (by linarith)) w.le
      · intro _
        exact div_le_div_of_nonneg_right ((le_div_iff₀ hx).mp (by linarith)) w.le
    have r := le_antisymm (le_of_not_gt hx) (M.nonneg _ _)
    have s := le_antisymm ((M.subset Q x).trans r.le) (M.nonneg _ _)
    simp [r,s]
  have em : uExp (M.g ∅) = 1 := by unfold g; rw [avg_div]; exact div_self w.ne'
  have d := change_density (M.g ∅) z (M.bad Q) ht hu
    (fun x => div_nonneg (M.nonneg _ _) w.le)
    (fun x => div_nonneg (mul_nonneg a0 (M.nonneg _ _)) w.le)
    em p.2 rare (fun x => (bounds x).1) (fun x => (bounds x).2)
  have e : uExp z = a*M.w Q/M.w ∅ := by unfold z; rw [avg_div,avg_mul]; rfl
  have b := d.2.1
  rw [e,lt_div_iff₀ w,zero_mul] at b
  have ap := pos_of_mul_pos_left b (show 0 ≤ M.w Q by rw [mean_eq]; positivity)
  have wp := pos_of_mul_pos_right b a0
  have eq (x) : z x/uExp z = M.g Q x := by rw [e,g]; unfold z; field_simp
  simp_rw [eq] at d
  exact ⟨e ▸ d.1,wp,d.2.2.2⟩

end Model


/-- Symmetry outside the used points. A pool may be taken to be all pairs
on V outside the image of τ. Only its cardinality enters the bound. -/
structure Symmetry {τ : ReservePattern R} (M : Model τ) (Q : Sys n) (t : ℝ) where
  pool : Sys n
  contains : boundary Q ⊆ pool
  positive : 0 < pool.card
  uniform : ∀ a ∈ pool, ∀ b ∈ pool,
    uProb (fun x => a ∈ M.F x) = uProb (fun x => b ∈ M.F x)
  size : ∀ x, (M.F x).card ≤ (n-R.card)*(R.card/3)
  sparse : (3:ℝ)*Q.card*((n-R.card:ℕ):ℝ)*((R.card/3:ℕ):ℝ) ≤ t^2*pool.card

theorem rare_pairs {τ : ReservePattern R} {M : Model τ} {t : ℝ}
    (p : IsPacking Q) (s : Symmetry M Q t) :
    uProb (M.bad Q) ≤ t^2 := by
  let f (a : Finset (Fin n)) (x : M.Ω) : ℝ := if a ∈ M.F x then 1 else 0
  have e (A : Sys n) : ∑ a ∈ A, uExp (f a) =
      uExp (fun x => ((A.filter (· ∈ M.F x)).card:ℝ)) := by
    simp only [uExp,f,← sum_div,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
  let K : ℝ := ((n-R.card:ℕ):ℝ)*((R.card/3:ℕ):ℝ)
  have hk : 0 ≤ K := by unfold K; positivity
  have a (u) (hu : u ∈ boundary Q) : uExp (f u) ≤ K/s.pool.card := by
    have pos := s.positive
    rw [le_div_iff₀' (by positivity)]
    have eq : (s.pool.card:ℝ)*uExp (f u) = ∑ v ∈ s.pool, uExp (f v) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro v hv
      have l := s.uniform u (s.contains hu) v hv
      unfold uProb at l
      convert l using 1 <;> congr! 4
    rw [eq,e,← constant (Ω := M.Ω) K]
    apply mono
    intro x
    unfold K
    exact_mod_cast (card_le_card (show s.pool.filter (· ∈ M.F x) ⊆ M.F x from
      fun _ h => (mem_filter.mp h).2)).trans (s.size x)
  have b : uProb (M.bad Q) ≤ ∑ u ∈ boundary Q, uExp (f u) := by
    rw [e]
    apply mono
    intro x
    split
    · rename_i h
      obtain ⟨u,hu,hb⟩ := not_disjoint_iff.mp h
      exact_mod_cast card_pos.mpr ⟨u,mem_filter.mpr ⟨hb,hu⟩⟩
    · positivity
  apply (b.trans (sum_le_sum a)).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by have := s.positive; positivity)]
  apply (mul_le_mul_of_nonneg_right (show ((boundary Q).card:ℝ) ≤ 3*Q.card by
    exact_mod_cast boundary_card p) hk).trans
  unfold K
  rw [← mul_assoc]
  exact s.sparse

lemma product_control {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ a b c d : ℝ, |a-1| ≤ δ → |b-1| ≤ δ →
      |c-1| ≤ δ → |d-1| ≤ δ → |a*b*c/d-1| ≤ ε := by
  let f (z : ℝ × ℝ × ℝ × ℝ) := z.1*z.2.1*z.2.2.1/z.2.2.2
  have h : ContinuousAt f (1,1,1,1) := by unfold f; fun_prop (disch := norm_num)
  obtain ⟨r,hr,q⟩ := Metric.continuousAt_iff.mp h ε he
  refine ⟨min (r/2) (1/4),by positivity,by linarith [min_le_right (r/2) (1/4)],?_⟩
  intro a b c d l u w k
  have m : min (r/2) (1/4) < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have p := q (x := (a,b,c,d)) (by
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨l.trans_lt m,u.trans_lt m,w.trans_lt m,k.trans_lt m⟩)
  simpa [f,Real.dist_eq] using p.le

lemma density_control {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∃ t, 0 < t ∧ t < 1/8 ∧ t ≤ η ∧ 4*t ≤ δ ∧ fourthCap t ≤ 1+η := by
  have c : ContinuousAt fourthCap 0 := by unfold fourthCap; fun_prop (disch := norm_num)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp c η he
  let t := min (min (r/2) (1/16)) (min η (δ/4))
  have ht : 0 < t := by unfold t; positivity
  have a : t ≤ r/2 := (min_le_left _ _).trans (min_le_left _ _)
  have b : t ≤ 1/16 := (min_le_left _ _).trans (min_le_right _ _)
  have d : t ≤ min η (δ/4) := min_le_right _ _
  have p := h (x := t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact lt_of_le_of_lt a (half_lt_self hr))
  rw [Real.dist_eq,show fourthCap 0 = 1 by norm_num [fourthCap]] at p
  exact ⟨t,ht,by linarith,d.trans (min_le_left _ _),by linarith [d.trans (min_le_right _ _)],
    by linarith [(abs_lt.mp p).2]⟩

lemma fibre_control {τ : ReservePattern R} {ε δ t : ℝ} (M : Model τ)
    (prod : ∀ a b c d : ℝ, |a-1| ≤ δ → |b-1| ≤ δ →
      |c-1| ≤ δ → |d-1| ≤ δ → |a*b*c/d-1| ≤ ε)
    (hδ : 0 < δ) (hd : δ < 1/2) (ht : 0 < t) (hu : t < 1/8) (te : t ≤ (δ/9)^2) (td : 4*t ≤ δ)
    (cap' : fourthCap t ≤ 1+(δ/9)^2) (p : IsPacking Q) (avoid : τ ∈ admitted R (pts Q))
    (hn : R.card < n) (sc : |((n:ℝ)/((n-R.card:ℕ):ℝ))^Q.card-1| ≤ δ)
    (host : M.HostLaw Q t) (four : M.Fourth t) (sym : Symmetry M Q t)
    (d : Disjoint R (pts Q)) (hy : TupleMoments M.y ((δ/9)^2)) :
    |(fibre Q τ:ℝ)*(n:ℝ)^Q.card - fibre ∅ τ| ≤ ε*fibre ∅ τ := by
  obtain ⟨a,b,_,c⟩ := M.tilt ht hu host four (rare_pairs p sym)
  have e := M.estimate hδ hd hy b (M.exchangeable (mem_filter.mp avoid).2) (c.trans cap')
  have l := M.estimate hδ hd hy four.1 (M.exchangeable (by simp [pts]))
    (four.2.trans (by linarith))
  have ce := M.identity ∅ (by simp [pts])
  have cq := M.identity Q d
  have w := four.1
  have z := M.scale_pos
  have k : 0 < M.triple ∅ := by linarith [(abs_le.mp l).1]
  have j : 0 < (fibre ∅ τ:ℝ) := by rw [ce]; positivity
  have m := prod _ _ _ _ (a.trans td) sc e l
  have r : 0 < n-R.card := by omega
  have iden : (fibre Q τ:ℝ)*(n:ℝ)^Q.card/fibre ∅ τ =
      (((n-R.card:ℕ):ℝ)^Q.card * M.w Q / M.w ∅) *
        ((n:ℝ)/((n-R.card:ℕ):ℝ))^Q.card * M.triple Q/M.triple ∅ := by
    rw [ce,cq,div_pow]
    field_simp
  rw [← iden,div_sub_one j.ne',abs_div,abs_of_pos j,div_le_iff₀ j] at m
  exact m


def H (n : ℕ) := 3*⌊(n:ℝ)^(1/200:ℝ)⌋₊

lemma growth (k : ℕ) (hk : k ≤ 4) :
    Tendsto (fun n : ℕ => (H n:ℝ)^k/n) atTop (𝓝 0) := by
  have r : 0 < 1-(1/200:ℝ)*k := by
    have : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    linarith
  have t := (tendsto_const_nhds (x := (3:ℝ)^k)).div_atTop
    ((tendsto_rpow_atTop r).comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ t
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p : 0 < (n:ℝ) := by positivity
  have e : (H n:ℝ) ≤ 3*(n:ℝ)^(1/200:ℝ) := by
    unfold H
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  simp only [Function.comp_apply]
  rw [Real.rpow_sub p,Real.rpow_one,Real.rpow_mul_natCast p.le,div_div_eq_mul_div,← mul_pow]
  gcongr

lemma scales (b : ℕ) {δ ε t : ℝ} (hd : 0 < δ) (he : 0 < ε) (ht : 0 < t) :
    ∀ᶠ n in atTop, H n < n ∧ 3*b ≤ n-H n ∧
    |((n:ℝ)/((n-H n:ℕ):ℝ))^b-1| ≤ δ ∧
    (∀ R X : Finset (Fin n), R.card = H n → X.card ≤ 3*b →
      0 < n-X.card-3 ∧ (budget R X:ℝ) ≤ ε*((n-X.card-3:ℕ):ℝ)) ∧
    (∀ R : Finset (Fin n), R.card = H n → ∀ τ : ReservePattern R,
      let Y := (univ \ R) \ ((univ.map τ).map (inc R))
      0 < (Y.powersetCard 2).card ∧
      (3:ℝ)*b*((n-R.card:ℕ):ℝ)*((R.card/3:ℕ):ℝ) ≤ t^2*(Y.powersetCard 2).card) := by
  have a : Tendsto (fun n => (H n:ℝ)/n) atTop (𝓝 0) := by simpa using growth 1 (by decide)
  have c := (growth 2 (by decide))
  have d := ((growth 3 (by decide)).add (c.const_mul (3*(b:ℝ)))).add
    ((growth 4 (by decide)).const_mul 6)
  simp only [mul_zero,add_zero] at d
  have r := ((tendsto_const_nhds (x := (1:ℝ))).div (a.const_sub 1)
    (show (1:ℝ)-0 ≠ 0 by norm_num)).pow b
  simp only [sub_zero,div_one,one_pow] at r
  have u := a.const_mul (3*(b:ℝ))
  rw [mul_zero] at u
  filter_upwards [eventually_ge_atTop (6*b+12),a.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4)),c.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    d.eventually (gt_mem_nhds (half_pos he)),Metric.tendsto_nhds.mp r δ hd,
    u.eventually (gt_mem_nhds (by positivity : (0:ℝ) < t^2/16))] with n hn h1 h2 h3 h4 h5
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 4*H n < n := by
    exact_mod_cast (show 4*(H n:ℝ) < n by linarith [(div_lt_iff₀ p).mp h1])
  have hb : 4*(H n)^2 < n := by
    exact_mod_cast (show 4*(H n:ℝ)^2 < n by linarith [(div_lt_iff₀ p).mp h2])
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · rw [Real.dist_eq,Pi.div_apply,one_sub_div p.ne',div_div_eq_mul_div,one_mul] at h4
    rw [Nat.cast_sub (by omega)]
    exact h4.le
  · intro R X hr hx
    refine ⟨by omega,?_⟩
    have k : budget R X ≤ (H n)^2*(H n+3*b)+6*(H n)^4 := by
      rw [budget,card_product,card_disjointPairs,card_powersetCard,hr]
      have := card_union_le R X
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.choose_le_pow _ _) (by omega))
        (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))
    apply (Nat.cast_le.mpr k).trans
    push_cast
    have v : (n:ℝ)/2 ≤ ((n-X.card-3:ℕ):ℝ) := by
      rw [div_le_iff₀' (by norm_num)]
      exact_mod_cast (show n ≤ 2*(n-X.card-3) by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left v he.le)
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← add_div] at h3
    linarith [(div_lt_iff₀ p).mp h3]
  · intro R hr τ Y
    have m : n ≤ 2*Y.card := by
      have i := card_le_card_sdiff_add_card (s := univ \ R) (t := (univ.map τ).map (inc R))
      have l := card_le_card_sdiff_add_card (s := univ) (t := R)
      rw [card_map,card_map,card_univ,Fintype.card_coe,card_powersetCard,hr] at i
      rw [card_univ,Fintype.card_fin] at l
      have := Nat.choose_le_pow (H n) 2
      unfold Y
      omega
    have g : (n:ℝ)^2 ≤ 16*((Y.powersetCard 2).card:ℝ) := by
      have f : 2*Y.card.choose 2 = Y.card*(Y.card-1) := by
        rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rw [card_powersetCard]
      exact_mod_cast (show n^2 ≤ 16*Y.card.choose 2 by
        have ge : 2 ≤ Y.card := by omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ Y.card),
          show Y.card ≤ 2*(Y.card-1) by omega,
          Nat.mul_le_mul_left Y.card (show Y.card ≤ 2*(Y.card-1) by omega)])
    refine ⟨by exact_mod_cast (show (0:ℝ) < (Y.powersetCard 2).card by nlinarith),?_⟩
    apply le_trans (b := (3:ℝ)*b*n*H n)
    · rw [hr]
      have l := Nat.div_le_self (H n) 3
      gcongr; omega
    rw [← mul_div_assoc,div_lt_iff₀ p] at h5
    linarith [mul_le_mul_of_nonneg_right h5.le p.le,mul_le_mul_of_nonneg_left g (sq_nonneg t)]

lemma pts_bound (p : IsPacking Q) : (pts Q).card ≤ 3*Q.card := by
  apply card_biUnion_le.trans
  simp only [id_eq]
  rw [sum_congr (s₁ := Q) rfl (g := fun _ => 3) (f := fun b => b.card) (fun b hb => p.1 b hb)]
  simp [mul_comm]

lemma prob_eq (Q : Sys n) : prob Q = (total Q:ℝ)/total (∅ : Sys n) := by
  have e : total (∅ : Sys n) = stsCount n := by
    unfold total
    simpa using (stsCard_true (α := Fin n))
  rw [prob,prob_card,e,stsCount]
  congr 2
  unfold total stsCard
  refine card_bij (fun B _ => B.val) ?_ ?_ ?_
  · intro B h
    simp only [mem_filter,mem_univ,true_and] at h ⊢
    exact ⟨B.property,h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro B h
    have k := counted (p := fun B => Q ⊆ B) h
    refine ⟨⟨B,k.1⟩,?_,rfl⟩
    simp [k.2]


def sumF (R X : Finset (Fin n)) (Q : Sys n) : ℝ := ∑ τ ∈ admitted R X, (fibre Q τ:ℝ)

lemma pattern_estimate {r : ℝ} (p : pts Q ⊆ X) (d : Disjoint R X)
    (sz : 0 < n-X.card-3) (cost : (budget R X:ℝ) ≤ r*((n-X.card-3:ℕ):ℝ)) :
    (1-r)*total Q ≤ sumF R X Q ∧ sumF R X Q ≤ total Q := by
  let m := stsCard (fun B => Q ⊆ B ∧ miss R X B)
  have w : sumF R X Q + (m:ℝ) = total Q := by
    unfold sumF m
    exact_mod_cast admitted_sum Q R X
  have l : ((n-X.card-3:ℕ):ℝ)*m ≤ (budget R X:ℝ)*total Q := by exact_mod_cast miss_bound p d
  have k : (m:ℝ) ≤ r*total Q := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n-X.card-3:ℕ) by positivity)
    linarith [l.trans (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (total Q)))]
  exact ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) m]⟩

lemma pattern_ratio {r ε x y a b z : ℝ} (hr : 0 < r) (hu : r ≤ 1/8) (he : 8*r ≤ ε)
    (hy : 0 < y) (hz : 0 ≤ z) (p : (1-r)*x ≤ a ∧ a ≤ x)
    (q : (1-r)*y ≤ b ∧ b ≤ y) (e : |a*z-b| ≤ r*b) :
    |x/y*z-1| ≤ ε := by
  rw [div_mul_eq_mul_div,div_sub_one hy.ne',abs_div,abs_of_pos hy,div_le_iff₀ hy]
  apply le_trans _ (mul_le_mul_of_nonneg_right he hy.le)
  have l := (abs_le.mp e).1
  have u := (abs_le.mp e).2
  have s : (1-r)*(1-r)*y ≤ x*z := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left q.1 (by linarith)).trans
      (le_trans (by linarith : (1-r)*b ≤ a*z) (mul_le_mul_of_nonneg_right p.2 hz))
  have t : (1-r)*(x*z) ≤ (1+r)*y := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right p.1 hz).trans
      (le_trans (by linarith : a*z ≤ (1+r)*b) (mul_le_mul_of_nonneg_left q.2 (by positivity)))
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (sq_nonneg r) hy.le,mul_pos hr hy]
  · apply le_of_mul_le_mul_left _ (show 0 < 1-r by linarith)
    linarith [mul_le_mul_of_nonneg_right hu (mul_pos hr hy).le]

/-- Uniform inputs on the admitted tail. The incidence identities, symmetry
and rotation in this interface are finite data of the decomposition model.
The pair estimates are under the original law on Ω. -/
structure Inputs : Prop where
  estimates : ∀ b : ℕ, ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 < t →
    ∀ᶠ n in orders, ∀ Q : Sys n, IsPacking Q → Q.card = b →
    ∀ R : Finset (Fin n), R.card = H n → Disjoint R (pts Q) →
    ∀ τ ∈ admitted R (pts Q), ∃ M : Model τ,
      M.HostLaw Q t ∧ M.Fourth t ∧ TupleMoments M.y ((δ/9)^2) ∧
      (∀ x, (M.F x).card ≤ (n-R.card)*(R.card/3)) ∧
      let Y := (univ \ R) \ ((univ.map τ).map (inc R))
      ∀ a ∈ Y.powersetCard 2, ∀ c ∈ Y.powersetCard 2,
        uProb (fun x => a ∈ M.F x) = uProb (fun x => c ∈ M.F x)

theorem thm_1_4_i_of_host_law (h : Inputs) : FixedLaw := by
  intro b ε he
  let r := min ε 1 / 8
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hd,hd',prod⟩ := product_control hr
  have a := h.estimates b δ hd
  obtain ⟨t,ht,hu,te,td,cap'⟩ := density_control hd (show 0 < (δ/9)^2 by positivity)
  filter_upwards [a t ht,(scales b hd hr ht).filter_mono
    (show orders ≤ (atTop : Filter ℕ) from inf_le_left),
    (show ∀ᶠ n in orders, PalomarStsV4.Admissible n from
      eventually_inf_principal.mpr (Eventually.of_forall fun _ x => x))] with n model sc ad
  intro Q p c
  obtain ⟨hn,hb,ratio,cost,small⟩ := sc
  have hx := pts_bound p
  rw [c] at hx
  obtain ⟨R,subR,eq⟩ := exists_subset_card_eq
    (show H n ≤ (pts Q)ᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  have d : Disjoint R (pts Q) := disjoint_left.mpr (fun _ hx => mem_compl.mp (subR hx))
  obtain ⟨sz,bu⟩ := cost R (pts Q) eq hx
  have pos : 0 < (total (∅ : Sys n):ℝ) := by
    have e : total (∅ : Sys n) = stsCount n := by
      unfold total; simpa using (stsCard_true (α := Fin n))
    rw [e]
    exact_mod_cast Existence.kirkman_existence n ad
  rw [prob_eq,← c]
  apply pattern_ratio hr (by unfold r; linarith [min_le_right ε 1])
    (by unfold r; linarith [min_le_left ε 1]) pos (by positivity)
    (pattern_estimate (Subset.refl _) d sz bu)
    (pattern_estimate (Q := ∅) (by simp [pts]) d sz bu)
  unfold sumF
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro τ hv
  obtain ⟨M,law,four,hy,size,uniform⟩ := model Q p c R eq d τ hv
  obtain ⟨large,sparse⟩ := small R eq τ
  let Y := (univ \ R) \ ((univ.map τ).map (inc R))
  have s : boundary Q ⊆ Y.powersetCard 2 := by
    intro e he
    obtain ⟨u,hu,eu⟩ := mem_biUnion.mp he
    obtain ⟨sube,ce⟩ := mem_powersetCard.mp eu
    refine mem_powersetCard.mpr ⟨?_,ce⟩
    intro x xx
    have qx := point.mpr ⟨_,hu,sube xx⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp d qx⟩,?_⟩
    intro h
    obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv'
    exact (mem_filter.mp hv).2 i qx
  exact fibre_control M prod hd hd' ht hu te td cap' p hv (by omega) (by rwa [eq,c])
    law four ⟨Y.powersetCard 2,s,large,uniform,size,by rwa [c]⟩ d hy

#print axioms labelled_fano
#print axioms aut_fano
#print axioms fano_iff
#print axioms X₇_eq
#print axioms shared_degree
#print axioms strict_overlap
#print axioms disjoint_count
#print axioms change_density
#print axioms Model.exchangeable
#print axioms Model.identity
#print axioms Model.estimate
#print axioms Model.tilt
#print axioms thm_1_4_i_of_host_law
#print axioms thm_1_4_ii
#print axioms factorial_moments
#print axioms poisson_prob
#print axioms poisson_positive

end StsV4.Host.Configurations
end
end
