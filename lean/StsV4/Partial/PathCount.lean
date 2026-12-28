module

public import StsV4.Partial.Typical
public import StsV4.Partial.Loop
public import StsV4.Kernel.Words

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.PathCount

open Finset PathFlips Prob.Finite
open scoped Classical

variable {N l : ℕ}

open Loop Typical Real
open scoped Matrix.Norms.L2Operator

variable {j : ℕ} {x a b : Fin N}
abbrev Walk (N j : ℕ) := Fin j → Fin N × Fin N

def prev (a : Fin N) (γ : Walk N j) (i : Fin j) :=
  if hi : 0 < i.val then (γ ⟨i.val-1,by omega⟩).2 else a

def rev (a : Fin N) (γ : Walk N j) : Walk N j :=
  fun i => ((γ i.rev).1, prev a γ i.rev)

def finish (a : Fin N) (γ : Walk N j) :=
  if h : 0 < j then (γ ⟨j-1,by omega⟩).2 else a

def block (x : Fin N) (γ : Walk N j) (i : Fin j) : Finset (Fin N) :=
  {x,(γ i).1,(γ i).2}
def family (x : Fin N) (γ : Walk N j) := univ.image (block x γ)

def supp (x a : Fin N) (γ : Walk N j) :=
  (family x γ ∪ family x (rev a γ)).biUnion edges

def Simple (x a : Fin N) (γ : Walk N j) : Prop :=
  x ≠ a ∧ (∀ i, x ≠ (γ i).1 ∧ x ≠ (γ i).2 ∧ a ≠ (γ i).1 ∧ a ≠ (γ i).2 ∧
    (γ i).1 ≠ (γ i).2) ∧
  ∀ i k, i ≠ k → (γ i).1 ≠ (γ k).1 ∧ (γ i).1 ≠ (γ k).2 ∧ (γ i).2 ≠ (γ k).2

def Valid (P : Level N l) (x a b : Fin N) (γ : Walk N j) :=
  Simple x a γ ∧ finish a γ = b ∧ ¬covered P.val x a ∧ family x γ ⊆ P.val ∧
  ∀ i, ¬covered P.val (γ i).1 (prev a γ i)

def W (P : Level N l) (x a b : Fin N) (j : ℕ) :=
  univ.filter (Valid P x a b (j := j))

lemma prev_rev (a : Fin N) (γ : Walk N j) (i : Fin j) :
    prev (finish a γ) (rev a γ) i = (γ i.rev).2 := by
  rw [prev]
  split
  · rename_i hi
    let k : Fin j := ⟨i.val-1,by omega⟩
    have kp : 0 < k.rev.val := by simp [k,Fin.val_rev]; omega
    have e : (⟨k.rev.val-1,by omega⟩ : Fin j) = i.rev := by
      ext; simp [k,Fin.val_rev]; omega
    change prev a γ k.rev = _
    rw [prev,dite_eq_left kp,e]
  · rename_i hi
    have h : 0 < j := by omega
    rw [finish,dite_eq_left h]
    congr 2
    ext; simp [Fin.val_rev]; omega

@[simp] theorem rev_rev (a : Fin N) (γ : Walk N j) :
    rev (finish a γ) (rev a γ) = γ := by
  funext i
  change ((γ i.rev.rev).1,prev (finish a γ) (rev a γ) i.rev) = _
  rw [prev_rev,Fin.rev_rev,Prod.mk.eta]

@[simp] lemma finish_rev (a : Fin N) (γ : Walk N j) :
    finish (finish a γ) (rev a γ) = a := by
  by_cases hj : 0 < j
  · let i : Fin j := ⟨j-1,by omega⟩
    have he : i.rev.val = 0 := by simp [i,Fin.val_rev]; omega
    rw [finish,dite_eq_left hj]
    change prev a γ i.rev = _
    rw [prev,dite_eq_right (by omega)]
  simp [finish,hj]

@[simp] theorem supp_rev (x a : Fin N) (γ : Walk N j) :
    supp x (finish a γ) (rev a γ) = supp x a γ := by
  rw [supp,rev_rev,union_comm]
  rfl

lemma Simple.odd_even {γ : Walk N j} (s : Simple x a γ) (i k : Fin j) :
    (γ i).1 ≠ (γ k).2 := by
  by_cases e : i = k
  · subst k; exact (s.2.1 i).2.2.2.2
  exact (s.2.2 i k e).2.1

lemma Simple.odd_prev {γ : Walk N j} (s : Simple x a γ) (i k : Fin j) :
    (γ i).1 ≠ prev a γ k := by
  rw [prev]
  split
  · exact s.odd_even i _
  exact (s.2.1 i).2.2.1.symm

lemma Simple.reverse {γ : Walk N j} (s : Simple x a γ) :
    Simple x (finish a γ) (rev a γ) := by
  by_cases hj : 0 < j
  · let t : Fin j := ⟨j-1,by omega⟩
    have e : finish a γ = (γ t).2 := dite_eq_left hj
    rw [e]
    refine ⟨(s.2.1 t).2.1,?_,?_⟩
    · intro i
      change x ≠ (γ i.rev).1 ∧ x ≠ prev a γ i.rev ∧ (γ t).2 ≠ (γ i.rev).1 ∧
        (γ t).2 ≠ prev a γ i.rev ∧ (γ i.rev).1 ≠ prev a γ i.rev
      refine ⟨(s.2.1 _).1,?_,(s.odd_even _ _).symm,?_,s.odd_prev _ _⟩
      · rw [prev]; split
        · exact (s.2.1 _).2.1
        exact s.1
      rw [prev]; split
      · exact (s.2.2 t _ (by intro h; have := congrArg Fin.val h; simp [t] at this; omega)).2.2
      exact (s.2.1 _).2.2.2.1.symm
    · intro i k ne
      have h : i.rev ≠ k.rev := by intro e; apply ne; simpa using congrArg Fin.rev e
      refine ⟨(s.2.2 _ _ h).1,s.odd_prev _ _,?_⟩
      change prev a γ i.rev ≠ prev a γ k.rev
      rw [prev,prev]
      split_ifs
      · rename_i hi hk
        let p : Fin j := ⟨i.rev.val-1,by omega⟩
        let q : Fin j := ⟨k.rev.val-1,by omega⟩
        have neq : p ≠ q := by
          intro e
          have t : i.rev.val-1 = k.rev.val-1 := congrArg Fin.val e
          exact h (Fin.ext (by omega))
        exact (s.2.2 p q neq).2.2
      · exact (s.2.1 _).2.2.2.1.symm
      · exact (s.2.1 _).2.2.2.1
      · exact False.elim (h (by ext; omega))
  exact ⟨by simpa [finish,hj] using s.1,fun i => False.elim (by have := i.isLt; omega),fun i => False.elim (by have := i.isLt; omega)⟩

lemma Simple.inj {γ : Walk N j} (s : Simple x a γ) : Function.Injective (block x γ) := by
  intro i k he
  by_contra hk
  have hm : (γ i).1 ∈ block x γ k := he ▸ (show (γ i).1 ∈ block x γ i by simp [block])
  simp [block,(s.2.1 i).1.symm,(s.2.2 i k hk).1,s.odd_even i k] at hm

lemma Simple.card {γ : Walk N j} (s : Simple x a γ) : (family x γ).card = j := by
  rw [family,card_image_of_injective _ s.inj,card_univ,Fintype.card_fin]

lemma Simple.pack {γ : Walk N j} (s : Simple x a γ) : Packing (family x γ) := by
  constructor
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b,_,_,d⟩ := s.2.1 i
    exact card_triple a b d
  intro t ht u hu y z hyz hyt hzt hyu hzu
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  by_cases e : i = k
  · rw [e]
  have r := s.2.2 i k e
  have d := s.odd_even k i
  simp only [block,mem_insert,mem_singleton] at hyt hzt hyu hzu
  grind

lemma Simple.start {γ : Walk N j} (s : Simple x a γ) : ¬covered (family x γ) x a := by
  rintro ⟨t,ht,_,ha⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  simp [block,s.1.symm,(s.2.1 i).2.2.1,(s.2.1 i).2.2.2.1] at ha

lemma Simple.cross {γ : Walk N j} (s : Simple x a γ) (i : Fin j) :
    ¬covered (family x γ) (γ i).1 (prev a γ i) := by
  rintro ⟨t,ht,h1,h2⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  have e : i = k := by
    by_contra h
    simp [block,(s.2.1 i).1.symm,(s.2.2 i k h).1,s.odd_even i k] at h1
  subst k
  rw [prev] at h2
  split at h2
  · rename_i h
    let k : Fin j := ⟨i.val-1,by omega⟩
    have ne : k ≠ i := by intro e; have := congrArg Fin.val e; simp [k] at this; omega
    change (γ k).2 ∈ block x γ i at h2
    simp [block,(s.2.1 k).2.1.symm,(s.odd_even i k).symm,(s.2.2 k i ne).2.2] at h2
  simp [block,s.1.symm,(s.2.1 i).2.2.1,(s.2.1 i).2.2.2.1] at h2

lemma covered_union (R S : Blocks N) (u v : Fin N) :
    covered (R ∪ S) u v ↔ covered R u v ∨ covered S u v := by
  unfold covered
  simp only [mem_union]
  grind

lemma covered_symm (B : Blocks N) (u v : Fin N) : covered B u v ↔ covered B v u := by
  simp [covered,and_comm]

lemma no_common {R B : Blocks N} (h : Packing (R ∪ B)) (d : Disjoint R B)
    {u v : Fin N} (ne : u ≠ v) (hc : covered B u v) : ¬covered R u v := by
  obtain ⟨t,ht,a,b⟩ := hc
  rintro ⟨s,hs,c,e⟩
  have eq := h.2 s (mem_union_left _ hs) t (mem_union_right _ ht) u v ne c e a b
  exact disjoint_left.mp d hs (eq.symm ▸ ht)

lemma pack_union {R : Blocks N} {γ : Walk N j} (p : Packing R) (s : Simple x a γ)
    (h : ∀ i, ¬covered R x (γ i).1 ∧ ¬covered R x (γ i).2 ∧ ¬covered R (γ i).1 (γ i).2) :
    Packing (R ∪ family x γ) ∧ Disjoint R (family x γ) := by
  have cross (i : Fin j) {t} (ht : t ∈ R) (u v : Fin N) (ne : u ≠ v)
      (hu : u ∈ t) (hv : v ∈ t) (hu' : u ∈ block x γ i) (hv' : v ∈ block x γ i) : False := by
    obtain ⟨a,b,c⟩ := h i
    have h₁ : ¬(x ∈ t ∧ (γ i).1 ∈ t) := fun e => a ⟨t,ht,e⟩
    have h₂ : ¬(x ∈ t ∧ (γ i).2 ∈ t) := fun e => b ⟨t,ht,e⟩
    have h₃ : ¬((γ i).1 ∈ t ∧ (γ i).2 ∈ t) := fun e => c ⟨t,ht,e⟩
    simp only [block,mem_insert,mem_singleton] at hu' hv'
    grind
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rcases mem_union.mp ht with a|a
    · exact p.1 _ a
    exact s.pack.1 _ a
  · intro t ht u hu y z ne hy hz hy' hz'
    rcases mem_union.mp ht with r|r <;> rcases mem_union.mp hu with b|b
    · exact p.2 _ r _ b y z ne hy hz hy' hz'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact (cross i r y z ne hy hz hy' hz').elim
    · obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact (cross i b y z ne hy' hz' hy hz).elim
    exact s.pack.2 _ r _ b y z ne hy hz hy' hz'
  · apply disjoint_left.mpr
    intro t ht h'
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    exact (h i).1 ⟨_,ht,by simp [block]⟩

section Toggle
variable {P : Level N l} {γ : Walk N j}
def rest (P : Level N l) (x : Fin N) (γ : Walk N j) := P.val \ family x γ

lemma Valid.parts (v : Valid P x a b γ) : rest P x γ ∪ family x γ = P.val :=
  sdiff_union_of_subset v.2.2.2.1
lemma Valid.inBlock (v : Valid P x a b γ) (i : Fin j) : block x γ i ∈ P.val :=
  v.2.2.2.1 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
lemma Valid.clean (v : Valid P x a b γ) {u z : Fin N} (ne : u ≠ z) (i : Fin j)
    (hu : u ∈ block x γ i) (hz : z ∈ block x γ i) : ¬covered (rest P x γ) u z :=
  no_common (R := rest P x γ) (B := family x γ) (by rw [v.parts]; exact P.property.1)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h') ne
    ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hu,hz⟩

lemma Valid.repack (v : Valid P x a b γ) :
    Packing (rest P x γ ∪ family x (rev a γ)) ∧ Disjoint (rest P x γ) (family x (rev a γ)) := by
  have sub : rest P x γ ⊆ P.val := sdiff_subset
  have p : Packing (rest P x γ) :=
    ⟨fun _ h => P.property.1.1 _ (sub h),fun _ h _ k => P.property.1.2 _ (sub h) _ (sub k)⟩
  have noc {u z} (h : ¬covered P.val u z) : ¬covered (rest P x γ) u z :=
    fun ⟨_,ht,e⟩ => h ⟨_,sub ht,e⟩
  apply pack_union p v.1.reverse
  intro i
  refine ⟨v.clean (v.1.2.1 i.rev).1 i.rev (by simp [block]) (by simp [block,rev]),?_,
    noc (v.2.2.2.2 i.rev)⟩
  change ¬covered _ x (prev a γ i.rev)
  rw [prev]
  split
  · rename_i hi
    let k : Fin j := ⟨i.rev.val-1,by omega⟩
    exact v.clean (z := (γ k).2) (v.1.2.1 k).2.1 k (by simp [block]) (by simp [block])
  exact noc v.2.2.1

def toggle (v : Valid P x a b γ) : Level N l :=
  ⟨rest P x γ ∪ family x (rev a γ),v.repack.1,by
    rw [card_union_of_disjoint v.repack.2,v.1.reverse.card.trans v.1.card.symm,
      ← card_union_of_disjoint (show Disjoint (rest P x γ) (family x γ) from
        disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'),v.parts,P.property.2]⟩

theorem Valid.reverse (v : Valid P x a b γ) : Valid (toggle v) x b a (rev a γ) := by
  have e := v.2.1
  subst b
  refine ⟨v.1.reverse,finish_rev ..,?_,subset_union_right,?_⟩
  · change ¬covered (rest P x γ ∪ family x (rev a γ)) x (finish a γ)
    rw [covered_union,not_or]
    refine ⟨?_,v.1.reverse.start⟩
    rw [finish]
    split
    · rename_i hj
      let i : Fin j := ⟨j-1,by omega⟩
      exact v.clean (z := (γ i).2) (v.1.2.1 i).2.1 i (by simp [block]) (by simp [block])
    exact fun ⟨_,ht,h⟩ => v.2.2.1 ⟨_,(mem_sdiff.mp ht).1,h⟩
  intro i
  change ¬covered (rest P x γ ∪ family x (rev a γ)) _ _
  rw [covered_union,not_or]
  refine ⟨?_,v.1.reverse.cross i⟩
  rw [prev_rev]
  exact v.clean (v.1.odd_even _ _) i.rev (by simp [block,rev]) (by simp [block])

theorem toggle_twice (v : Valid P x a b γ) : toggle v.reverse = P := by
  apply Subtype.ext
  change rest (toggle v) x (rev a γ) ∪ family x (rev b (rev a γ)) = P.val
  rw [show rev b (rev a γ) = γ by rw [← v.2.1,rev_rev]]
  have e : rest (toggle v) x (rev a γ) = rest P x γ := by
    change (rest P x γ ∪ family x (rev a γ)) \ family x (rev a γ) = _
    rw [union_sdiff_right,sdiff_eq_self_of_disjoint v.repack.2]
  rw [e,v.parts]

theorem off_support (v : Valid P x a b γ) {e : Pair N} (h : e ∉ supp x a γ) :
    (∃ t ∈ (toggle v).val, e.val ⊆ t) ↔ ∃ t ∈ P.val, e.val ⊆ t := by
  constructor
  · rintro ⟨t,m,u⟩
    rcases mem_union.mp m with r|r
    · exact ⟨t,(mem_sdiff.mp r).1,u⟩
    exact (h (mem_biUnion.mpr ⟨t,mem_union_right _ r,edges_mem.mpr u⟩)).elim
  rintro ⟨t,m,u⟩
  exact ⟨t,mem_union_left _ (mem_sdiff.mpr ⟨m,fun r =>
    h (mem_biUnion.mpr ⟨t,mem_union_left _ r,edges_mem.mpr u⟩)⟩),u⟩

theorem Valid.endpoint (v : Valid P x a b γ) (hj : 0 < j) :
    ¬covered P.val x a ∧ covered P.val x b := by
  refine ⟨v.2.2.1,?_⟩
  let i : Fin j := ⟨j-1,by omega⟩
  have e : (γ i).2 = b := (dite_eq_left hj : finish a γ = _).symm.trans v.2.1
  exact ⟨_,v.inBlock i,by simp [block,e]⟩

theorem exchange_endpoints (v : Valid P x a b γ) (hj : 0 < j) :
    (¬covered P.val x a ∧ covered P.val x b) ∧
    (¬covered (toggle v).val x b ∧ covered (toggle v).val x a) :=
  ⟨v.endpoint hj,v.reverse.endpoint hj⟩

end Toggle
variable {P : Level N l}
abbrev site (P : Level N l) (x : Fin N) := {u : Fin N // x ≠ u ∧ covered P.val x u}
lemma mate_exists (u : site P x) : ∃ v : site P x, u ≠ v ∧
    ({x,u.val,v.val} : Finset _) ∈ P.val := by
  obtain ⟨d,t,ht,hx,hu⟩ := u.property
  obtain ⟨v,h₁,h₂,e⟩ := exists_third (P.property.1.1 _ ht) d hx hu
  subst t
  exact ⟨⟨v,h₁.symm,_,ht,by simp⟩,fun h => h₂ (congrArg Subtype.val h.symm),ht⟩

def mate (u : site P x) := Classical.choose (mate_exists u)

lemma mate_spec (u : site P x) :
    u ≠ mate u ∧ ({x,u.val,(mate u).val} : Finset _) ∈ P.val :=
  Classical.choose_spec (mate_exists u)

lemma mate_unique (u : site P x) {v : Fin N} (h : ({x,u.val,v} : Finset _) ∈ P.val) :
    (mate u).val = v := by
  have e := P.property.1.2 _ (mate_spec u).2 _ h x u.val u.property.1 (by simp)
    (by simp) (by simp) (by simp)
  have d := ne_of_card_triple (P.property.1.1 _ h)
  have m : v ∈ ({x,u.val,(mate u).val} : Finset _) := e.symm ▸ (by simp : v ∈ ({x,u.val,v} : Finset _))
  simpa [d.2.1.symm,d.2.2.symm,eq_comm (a := v)] using m

@[simp] lemma mate_mate (u : site P x) : mate (mate u) = u := by
  apply Subtype.ext
  apply mate_unique
  rw [Finset.pair_comm (mate u).val u.val]
  exact (mate_spec u).2

def swapMate (P : Level N l) (x : Fin N) : Equiv.Perm (site P x) :=
  Function.Involutive.toPerm mate mate_mate

def M (P : Level N l) (x : Fin N) : Kernel.Words.Mat (site P x) :=
  Matrix.of fun u v => A P u.val v.val / (density N l * Fintype.card (site P x))
def K (P : Level N l) (x : Fin N) :=
  Kernel.Words.P (swapMate P x) * M P x

def initial (P : Level N l) (x a : Fin N) (v : site P x) :=
  A P a v.val / (density N l * Fintype.card (site P x))
def Λ (N l j : ℕ) := (density N l * q N l * N)^j / (q N l * N)
def ε (N : ℕ) (κ : ℝ) := (N:ℝ)^(-κ/4)

end StsV4.Partial.PathCount
namespace StsV4.Partial.PathCount
open Finset PathFlips Prob.Finite Loop Typical Real
open scoped Classical Matrix.Norms.L2Operator
namespace Chain
open Matrix Kernel.Words
variable {I : Type} [Fintype I] [DecidableEq I] {n r k : ℕ}

def wt (α : I → ℝ) (B : Mat I) (v : Fin (n+1) → I) :=
  α (v 0) * ∏ i : Fin n, B (v i.castSucc) (v i.succ)
def flow (α : I → ℝ) (B : Mat I) (n : ℕ) := α ᵥ* B^n

lemma peel (α : I → ℝ) (B : Mat I) (n : ℕ) (g : (Fin (n+1) → I) → ℝ) (z : I) :
    (∑ v : Fin (n+2) → I, wt α B v * g (fun i => v i.castSucc) *
      (if v (Fin.last (n+1)) = z then (1:ℝ) else 0)) =
    ∑ v : Fin (n+1) → I, wt α B v * g v * B (v (Fin.last n)) z := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+2) => I)),Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have aux (a : I) : wt α B (n := n+1) (Fin.snoc v a) =
      wt α B v * B (v (Fin.last n)) a := by
    unfold wt
    rw [Fin.prod_univ_castSucc,← mul_assoc]
    simp only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
    have e : (Fin.snoc v a : Fin (n+2) → I) 0 = v 0 := by
      simpa only [Fin.castSucc_zero] using
        (Fin.snoc_castSucc (α := fun _ : Fin (n+2) => I) a v 0)
    rw [e]
    simp [← Fin.castSucc_succ]
  simp only [Fin.snocEquiv,Equiv.coe_fn_mk,aux,Fin.snoc_castSucc,Fin.snoc_last]
  simp [mul_ite]
  ring

def cut (h : r ≤ n) (v : Fin (n+1) → I) (i : Fin (r+1)) := v ⟨i.val,by omega⟩

lemma propagate (α : I → ℝ) (B : Mat I) (h : r ≤ n) (g : (Fin (r+1) → I) → ℝ) (z : I) :
    (∑ v : Fin (n+1) → I, wt α B v * g (cut h v) * (if v (Fin.last n) = z then 1 else 0)) =
    ∑ v : Fin (r+1) → I, wt α B v * g v * (B^(n-r)) (v (Fin.last r)) z := by
  induction n, h using Nat.le_induction generalizing z with
  | base =>
    simp only [Nat.sub_self,pow_zero,Matrix.one_apply]
    rfl
  | @succ n h ih =>
    refine (peel α B n (fun v => g (cut h v)) z).trans ?_
    rw [ Nat.succ_sub h,pow_succ]
    simp only [Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc,← sum_mul,← ih,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    simp [ite_mul,mul_ite]

lemma total (α : I → ℝ) (B : Mat I) (n : ℕ) (z : I) :
    (∑ v : Fin (n+1) → I, wt α B v * (if v (Fin.last n) = z then 1 else 0)) =
      flow α B n z := by
  have h := propagate α B (Nat.zero_le n) (fun _ => 1) z
  simp only [mul_one,Nat.sub_zero] at h
  rw [h,flow,vecMul,dotProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ ?_
  intro v
  simp [wt,Equiv.funUnique]

def posAt (h : r ≤ n) (v : Fin (n+1) → I) := v ⟨r,by omega⟩

lemma marked (α : I → ℝ) (B : Mat I) (h : r ≤ n) (u z : I) :
    (∑ v : Fin (n+1) → I, wt α B v * (if posAt h v = u then 1 else 0) *
      (if v (Fin.last n) = z then 1 else 0)) = flow α B r u * (B^(n-r)) u z := by
  refine (propagate α B h (fun v => if v (Fin.last r) = u then 1 else 0) z).trans ?_
  rw [← total,sum_mul]
  apply sum_congr rfl
  intro v _
  split <;> simp [*]

lemma twice (α : I → ℝ) (B : Mat I) (h : r ≤ k) (h' : k ≤ n) (u y z : I) :
    (∑ v : Fin (n+1) → I, wt α B v *
      ((if posAt (h.trans h') v = u then 1 else 0) * (if posAt h' v = y then 1 else 0)) *
      (if v (Fin.last n) = z then 1 else 0)) =
      flow α B r u * (B^(k-r)) u y * (B^(n-k)) y z := by
  refine (propagate α B h' (fun v => (if posAt h v = u then 1 else 0) *
    (if v (Fin.last k) = y then 1 else 0)) z).trans ?_
  rw [← marked α B h u y,sum_mul]
  apply sum_congr rfl
  intro v _
  split_ifs <;> simp [*]

variable {α : I → ℝ} {B : Mat I} {η d : ℝ} {L : ℕ}
def C (n : ℕ) : ℝ := 4^(n+2)

structure Window (α : I → ℝ) (B : Mat I) (η d : ℝ) (L : ℕ) : Prop where
  good : Good η B
  eta : η ≤ 1
  scale : 0 < d
  mass : |(∑ i, α i)-1| ≤ η
  init : ∀ i, 0 ≤ α i ∧ α i ≤ d⁻¹
  cap : ∀ i j, B i j ≤ d⁻¹
  mix : η^L ≤ η / Fintype.card I
  len : 0 < L

lemma Window.ep (w : Window α B η d L) : 0 ≤ η := (abs_nonneg _).trans w.mass
lemma Window.am (w : Window α B η d L) : ∑ i, α i ≤ 2 := by
  linarith [(abs_le.mp w.mass).2,w.eta]
lemma Window.wp (w : Window α B η d L) (v : Fin (n+1) → I) : 0 ≤ wt α B v :=
  mul_nonneg (w.init _).1 (prod_nonneg fun _ _ => w.good.nonneg ..)
lemma Window.bp (w : Window α B η d L) (n : ℕ) (a b : I) : 0 ≤ (B^n) a b :=
  Matrix.pow_apply_nonneg w.good.nonneg _ _ _
lemma Window.fp (w : Window α B η d L) (n : ℕ) (a : I) : 0 ≤ flow α B n a :=
  sum_nonneg fun _ _ => mul_nonneg (w.init _).1 (w.bp ..)

lemma Window.col (w : Window α B η d L) (n : ℕ) (z : I) :
    ∑ i, (B^n) i z ≤ 2^n := by
  induction n generalizing z with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← sum_mul]
    apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ih i) (w.good.nonneg i z)).trans
    rw [← mul_sum,pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_le.mp (w.good.col z),w.eta]) (by positivity)

lemma Window.fm (w : Window α B η d L) (n : ℕ) : ∑ i, flow α B n i ≤ 2^(n+1) := by
  induction n with
  | zero => simpa [flow] using w.am
  | succ n ih =>
    unfold flow
    rw [pow_succ,← Matrix.vecMul_vecMul]
    simp only [vecMul,dotProduct]
    rw [sum_comm]
    simp_rw [← mul_sum]
    change ∑ i, flow α B n i * ∑ j, B i j ≤ _
    apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (show (∑ j, B i j) ≤ 2 by linarith [abs_le.mp (w.good.row i),w.eta]) (w.fp n i)).trans
    rw [← sum_mul,pow_succ _ (n+1)]
    gcongr

lemma Window.short (w : Window α B η d L) (h : 0 < r) (hr : r ≤ n) (a b : I) :
    (B^r) a b ≤ C n * d⁻¹ := by
  have u := Kernel.Words.short (η := η) (List.replicate r B) (by simp [h.ne'])
    (fun _ ha => (List.mem_replicate.mp ha).2.symm ▸ w.good) (inv_nonneg.mpr w.scale.le) (by
      intro A ha
      have e := (List.mem_replicate.mp ha).2
      subst A
      exact fun i j => by rw [abs_of_nonneg (w.good.nonneg ..)]; exact w.cap i j) a b
  rw [List.prod_replicate,List.length_replicate] at u
  apply (le_abs_self _).trans (u.trans _)
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr w.scale.le)
  exact (pow_le_pow_left₀ (by linarith [w.ep]) (show 1+η ≤ 4 by linarith [w.eta]) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega : r-1 ≤ n+2))

lemma Window.fs (w : Window α B η d L) (hr : r ≤ n) (a : I) :
    flow α B r a ≤ C n * d⁻¹ := by
  unfold flow vecMul dotProduct
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w.init i).2 (w.bp ..)).trans
  rw [← mul_sum,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr w.scale.le)
  exact (w.col ..).trans ((pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤4) _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ n+2)))

variable [Nonempty I]
lemma Window.long (w : Window α B η d L) (h : L ≤ r) (hr : r ≤ n) (a b : I) :
    |(B^r) a b - (Fintype.card I : ℝ)⁻¹| ≤ (4^n+1)*η / Fintype.card I := by
  have ne : r ≠ 0 := (w.len.trans_le h).ne'
  have e := entry w.eta (List.replicate r B) (by simp [ne]) (fun _ ha => (List.mem_replicate.mp ha).2.symm ▸ w.good) a b
  rw [List.prod_replicate,List.length_replicate] at e
  apply e.trans
  rw [add_mul,one_mul,add_div]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hr) w.ep) (by positivity))
    ((pow_le_pow_of_le_one w.ep w.eta h).trans w.mix)

lemma Window.bl (w : Window α B η d L) (h : L ≤ r) (hr : r ≤ n) (a b : I) :
    (B^r) a b ≤ C n * (Fintype.card I : ℝ)⁻¹ := by
  have e := (abs_le.mp (w.long h hr a b)).2
  rw [div_eq_mul_inv] at e
  have p : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  unfold C
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w.eta (show 0 ≤ (4:ℝ)^n+1 by positivity))
      (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity),
    mul_le_mul_of_nonneg_right p (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity),
    show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity]

lemma Window.mixed (w : Window α B η d L) (h : L ≤ r) (hr : r ≤ n) (z : I) :
    |flow α B r z - (Fintype.card I : ℝ)⁻¹| ≤ C n*η*(Fintype.card I : ℝ)⁻¹ := by
  let s := (Fintype.card I : ℝ)⁻¹
  have sp : 0 ≤ s := by unfold s; positivity
  have ep := w.ep
  have e : |flow α B r z - (∑ i, α i)*s| ≤ 2*((4^n+1)*η*s) := by
    unfold flow vecMul dotProduct
    rw [sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (b := ∑ i, α i*((4^n+1)*η*s))
    · apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (w.init i).1]
      apply mul_le_mul_of_nonneg_left _ (w.init i).1
      simpa [div_eq_mul_inv,s] using w.long h hr i z
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right w.am (by positivity)
  have a := abs_sub_le (flow α B r z) ((∑ i,α i)*s) s
  rw [show (∑ i,α i)*s-s = ((∑ i,α i)-1)*s by ring,abs_mul,abs_of_nonneg sp] at a
  change _ ≤ C n*η*s
  unfold C
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_right w.mass sp,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := n))
      (show 0 ≤ η*s by positivity),show 0 ≤ η*s by positivity]

lemma Window.fl (w : Window α B η d L) (h : L ≤ r) (hr : r ≤ n) (z : I) :
    flow α B r z ≤ 2*C n*(Fintype.card I : ℝ)⁻¹ := by
  unfold flow vecMul dotProduct
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w.bl h hr i z) (w.init i).1).trans
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right w.am (by unfold C; positivity)

def cost (n : ℕ) := 2*C n^3
def measure (α : I → ℝ) (B : Mat I) (z : I) (v : Fin (n+1) → I) :=
  wt α B v * (if v (Fin.last n) = z then 1 else 0)
omit [Nonempty I] in
lemma Window.mp (w : Window α B η d L) (z : I) (v : Fin (n+1) → I) :
    0 ≤ measure α B z v := mul_nonneg (w.wp _) (by split <;> norm_num)

lemma Window.mark (w : Window α B η d L) (hn : 3*L ≤ n+1) (h : r < n) (u z : I) :
    (∑ v : Fin (n+1) → I with posAt h.le v = u, measure α B z v) ≤
      cost n*d⁻¹*(Fintype.card I : ℝ)⁻¹ := by
  let s := (Fintype.card I : ℝ)⁻¹
  have dp := inv_pos.mpr w.scale
  have sp : 0 ≤ s := by unfold s; positivity
  have c : 1 ≤ C n := one_le_pow₀ (by norm_num)
  rw [show (∑ v : Fin (n+1) → I with posAt h.le v = u, measure α B z v) =
      flow α B r u * (B^(n-r)) u z by
        rw [← marked α B h.le u z,sum_filter]
        exact sum_congr rfl fun v _ => by unfold measure; split_ifs <;> simp]
  have hh : flow α B r u * (B^(n-r)) u z ≤ 2*C n^2*d⁻¹*s := by
    by_cases e : L ≤ r
    · apply (mul_le_mul (w.fl e h.le u) (w.short (by omega : 0 < n-r) (by omega : n-r ≤ n) u z)
        (w.bp ..) (by unfold C; positivity)).trans
      exact le_of_eq (by unfold s; ring)
    apply (mul_le_mul (w.fs h.le u) (w.bl (by omega : L ≤ n-r) (by omega : n-r ≤ n) u z)
      (w.bp ..) (by unfold C; positivity)).trans
    change _ ≤ 2*C n^2*d⁻¹*(Fintype.card I : ℝ)⁻¹
    linarith [show 0 ≤ C n^2*d⁻¹*(Fintype.card I : ℝ)⁻¹ by positivity]
  apply hh.trans
  unfold cost s
  gcongr
  norm_num

lemma Window.repeat_bound (w : Window α B η d L) (hn : 3*L ≤ n+1)
    (h : r < k) (e : k ≤ n) (σ : Equiv.Perm I) (z : I) :
    (∑ v : Fin (n+1) → I with posAt e v = σ (posAt (h.le.trans e) v), measure α B z v) ≤
      cost n*d⁻¹*(Fintype.card I : ℝ)⁻¹ := by
  let s := (Fintype.card I : ℝ)⁻¹
  have dp := inv_pos.mpr w.scale
  have sp : 0 ≤ s := by unfold s; positivity
  have cp : 0 < C n := by unfold C; positivity
  have eq : (∑ v : Fin (n+1) → I with posAt e v = σ (posAt (h.le.trans e) v), measure α B z v) =
      ∑ u, flow α B r u * (B^(k-r)) u (σ u) * (B^(n-k)) (σ u) z := by
    simp_rw [← twice α B h.le e]
    rw [sum_comm,sum_filter]
    apply sum_congr rfl
    intro v _
    rw [sum_eq_single (posAt (h.le.trans e) v)]
    · unfold measure
      split_ifs <;> simp_all only [mul_one,mul_zero,not_true_eq_false]
    · intro u _ ne
      rw [ite_eq_right ne.symm,zero_mul,mul_zero,zero_mul]
    simp
  rw [eq]
  have rr : r ≤ n := by omega
  have kr : k-r ≤ n := by omega
  have nk : n-k ≤ n := by omega
  have c₁ : (2:ℝ)^(n-k) ≤ C n := by
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : n-k ≤ n+2))
  have c₂ : (2:ℝ)^(r+1) ≤ C n := by
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega : r+1 ≤ n+2))
  have shortB := w.short (by omega : 0 < k-r) kr
  by_cases hl : L ≤ n-k
  · apply (sum_le_sum fun u _ => mul_le_mul
      (mul_le_mul_of_nonneg_left (shortB u (σ u)) (w.fp r u))
      (w.bl hl nk (σ u) z) (w.bp ..) (mul_nonneg (w.fp ..) (by positivity))).trans
    rw [← sum_mul,← sum_mul]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((w.fm r).trans c₂) (by positivity : 0 ≤ C n*d⁻¹))
      (by positivity : 0 ≤ C n*(Fintype.card I : ℝ)⁻¹)).trans
    unfold cost
    linarith [show 0 ≤ C n^3*d⁻¹*(Fintype.card I : ℝ)⁻¹ by positivity]
  have bd (u : I) : flow α B r u * (B^(k-r)) u (σ u) ≤ 2*C n^2*d⁻¹*s := by
    by_cases hr : L ≤ r
    · apply (mul_le_mul (w.fl hr rr u) (shortB u (σ u)) (w.bp ..) (by positivity)).trans
      exact le_of_eq (by unfold s; ring)
    apply (mul_le_mul (w.fs rr u) (w.bl (by omega : L ≤ k-r) kr u (σ u))
      (w.bp ..) (by positivity)).trans
    unfold s
    linarith [show 0 ≤ C n^2*d⁻¹*(Fintype.card I : ℝ)⁻¹ by positivity]
  apply (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (bd u) (w.bp (n-k) (σ u) z)).trans
  rw [← mul_sum,Equiv.sum_comp σ (fun u => (B^(n-k)) u z)]
  apply (mul_le_mul_of_nonneg_left ((w.col _ _).trans c₁) (by positivity : 0 ≤ 2*C n^2*d⁻¹*s)).trans
  exact le_of_eq (by unfold cost s; ring)
end Chain

open Chain
variable {N l n : ℕ} {P : Level N l} {x a : Fin N}
def encode (v : Fin (n+1) → site P x) : Walk N (n+1) :=
  fun i => ((v i).val,(mate (v i)).val)

def size (P : Level N l) (x : Fin N) : ℝ := Fintype.card (site P x)
def scale (P : Level N l) (x : Fin N) := density N l * size P x

lemma encode_inj : Function.Injective (encode (P := P) (x := x) (n := n)) := by
  intro f g h
  funext i
  exact Subtype.ext (congrArg Prod.fst (congrFun h i))

lemma encode_family (v : Fin (n+1) → site P x) : family x (encode v) ⊆ P.val := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact (mate_spec _).2

lemma encode_all {γ : Walk N (n+1)} (h : family x γ ⊆ P.val) :
    ∃ v : Fin (n+1) → site P x, encode v = γ := by
  have b (i) := h (show block x γ i ∈ family x γ from mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  let v : Fin (n+1) → site P x := fun i =>
    ⟨(γ i).1,(ne_of_card_triple (P.property.1.1 _ (b i))).1,_,b i,by simp [block]⟩
  refine ⟨v,?_⟩
  funext i
  exact Prod.ext rfl (mate_unique (v i) (b i))

lemma encode_simple (ha : x ≠ a) (h : ¬covered P.val x a) (v : Fin (n+1) → site P x)
    (ne : ∀ i k, i < k → v k ≠ v i ∧ v k ≠ mate (v i)) : Simple x a (encode v) := by
  have off (u : site P x) : a ≠ u.val := by intro e; exact h (e.symm ▸ u.property.2)
  have diff (i k) (e : i ≠ k) : v i ≠ v k ∧ v i ≠ mate (v k) := by
    rcases lt_or_gt_of_ne e with d|d
    · exact ⟨(ne i k d).1.symm,fun he => (ne i k d).2 (by rw [he,mate_mate])⟩
    exact ne k i d
  refine ⟨ha,fun i => ⟨(v i).property.1,(mate (v i)).property.1,off _,off _,
    fun he => (mate_spec _).1 (Subtype.ext he)⟩,?_⟩
  intro i k e
  exact ⟨fun h => (diff i k e).1 (Subtype.ext h),fun h => (diff i k e).2 (Subtype.ext h),
    fun h => (diff i k e).1 ((swapMate P x).injective (Subtype.ext h))⟩

lemma free_A (P : Level N l) {u v : Fin N} (h : u ≠ v) :
    A P u v = if covered P.val u v then 0 else 1 := by rw [A,dite_eq_left h,leave_pair]

lemma measure_encode (_ha : x ≠ a) (_h : ¬covered P.val x a) (z : site P x)
    (v : Fin (n+1) → site P x) :
    measure (initial P x a) (K P x) z v =
      if finish a (encode v) = (mate z).val ∧
        (∀ i, ¬covered P.val (encode v i).1 (prev a (encode v) i)) ∧
        (∀ i, (encode v i).1 ≠ prev a (encode v) i)
      then (scale P x)⁻¹^(n+1) else 0 := by
  have endpt : finish a (encode v) = (mate z).val ↔ v (Fin.last n) = z := by
    rw [finish,dite_eq_left (by omega : 0 < n+1)]
    exact ⟨fun e => (swapMate P x).injective (Subtype.ext e),fun e =>
      congrArg (fun u : site P x => (mate u).val) e⟩
  let g := fun i : Fin (n+1) => A P (encode v i).1 (prev a (encode v) i)
  have eq : wt (initial P x a) (K P x) v = ∏ i, g i / scale P x := by
    rw [wt,Fin.prod_univ_succ]
    congr 1
    · simp [g,prev,encode,initial,scale,size,Typical.symm P a]
    apply prod_congr rfl
    intro i _
    rw [K,Kernel.Words.perm_apply,M,Matrix.of_apply]
    change A P (mate (v i.castSucc)).val (v i.succ).val / _ = _
    rw [Typical.symm]
    simp [g,encode,prev,scale,size]
    rfl
  rw [Chain.measure,eq]
  simp only [endpt]
  by_cases hz : v (Fin.last n) = z
  · rw [ite_eq_left hz,mul_one]
    simp only [hz,true_and]
    split
    · rename_i hp
      rw [show (scale P x)⁻¹^(n+1) = ∏ _ : Fin (n+1), (scale P x)⁻¹ by simp]
      apply prod_congr rfl
      intro i _
      simp [g,free_A P (hp.2 i),hp.1 i]
    · rename_i hp
      by_cases e : ∀ i, (encode v i).1 ≠ prev a (encode v) i
      · obtain ⟨i,hi⟩ := not_forall.mp (fun hh => hp ⟨hh,e⟩)
        apply prod_eq_zero (mem_univ i)
        simp [g,free_A P (e i),not_not.mp hi]
      push Not at e
      obtain ⟨i,hi⟩ := e
      exact prod_eq_zero (mem_univ i) (by simp [g,hi])
  simp [hz]

def selectedWalks (P : Level N l) (x a b : Fin N) (j : ℕ) (R : Walk N j → Prop) :=
  (W P x a b j).filter R

theorem count_eq (ha : x ≠ a) (h : ¬covered P.val x a) (z : site P x)
    (R : Walk N (n+1) → Prop) :
    ((selectedWalks P x a (mate z).val (n+1) R).card : ℝ)*(scale P x)⁻¹^(n+1) =
    ∑ v : Fin (n+1) → site P x with Simple x a (encode v) ∧ R (encode v),
      measure (initial P x a) (K P x) z v := by
  rw [← nsmul_eq_mul,← sum_const]
  let ok := fun v : Fin (n+1) → site P x => Valid P x a (mate z).val (encode v) ∧ R (encode v)
  symm
  apply Eq.trans (b := ∑ v : Fin (n+1) → site P x with ok v, (scale P x)⁻¹^(n+1))
  · rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro v _
    rw [measure_encode ha h]
    have aux (s : Simple x a (encode v)) : ∀ i, (encode v i).1 ≠ prev a (encode v) i :=
      fun i => s.odd_prev i i
    unfold ok Valid
    have := encode_family v
    split_ifs <;> grind
  refine sum_bij (fun v _ => encode v) ?_ (fun _ _ _ _ e => encode_inj e) ?_ (fun _ _ => rfl)
  · intro v hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩,(mem_filter.mp hv).2.2⟩
  · intro γ hγ
    obtain ⟨hw,r⟩ := mem_filter.mp hγ
    have hv := (mem_filter.mp hw).2
    obtain ⟨v,rfl⟩ := encode_all hv.2.2.2.1
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv,r⟩,rfl⟩

lemma union_mass {I J : Type} [Fintype I] [Fintype J] (μ : I → ℝ) (hp : ∀ i, 0 ≤ μ i)
    (s : Finset I) (R : J → I → Prop) (cover : ∀ i ∈ s, ∃ j, R j i)
    (c : ℝ) (bound : ∀ j, (∑ i with R j i, μ i) ≤ c) :
    (∑ i ∈ s, μ i) ≤ Fintype.card J * c := by
  have a := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [sum_const,card_univ,nsmul_eq_mul] at a
  apply le_trans _ a
  simp only [sum_filter]
  rw [sum_comm]
  apply le_trans (b := ∑ i ∈ s, ∑ j, if R j i then μ i else 0)
  · apply sum_le_sum
    intro i hi
    obtain ⟨j,hj⟩ := cover i hi
    simpa [hj] using single_le_sum (f := fun k => if R k i then μ i else 0)
      (fun k _ => by split; exact hp i; exact le_rfl) (mem_univ j)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    sum_nonneg fun _ _ => by split; exact hp i; exact le_rfl

variable {η : ℝ} {L : ℕ}

def loss (n : ℕ) := C n + (2*((n:ℝ)+1)^2+4*((n:ℝ)+1))*cost n

lemma cost_pos (n : ℕ) : 0 < cost n := by unfold cost C; positivity
lemma loss_pos (n : ℕ) : 0 < loss n := by unfold loss cost C; positivity

lemma path_estimate (ha : x ≠ a) (h : ¬covered P.val x a) (z : site P x)
    (w : Window (initial P x a) (K P x) η (scale P x) L)
    (hs : (scale P x)⁻¹ ≤ η) (hn : 3*L ≤ n+1) :
    |((W P x a (mate z).val (n+1)).card:ℝ)*(scale P x)⁻¹^(n+1) - (size P x)⁻¹| ≤
      loss n * η * (size P x)⁻¹ := by
  have : Nonempty (site P x) := ⟨z⟩
  let μ := fun v : Fin (n+1) → site P x => Chain.measure (initial P x a) (K P x) z v
  let R := fun c : Fin (n+1) × Fin (n+1) × Bool => fun v : Fin (n+1) → site P x =>
    c.1 < c.2.1 ∧ v c.2.1 = (if c.2.2 then swapMate P x else Equiv.refl _) (v c.1)
  let s := univ.filter fun v : Fin (n+1) → site P x => ¬Simple x a (encode v)
  have cover (v) (hv : v ∈ s) : ∃ c, R c v := by
    by_contra! hh
    apply (mem_filter.mp hv).2 (encode_simple ha h v ?_)
    intro i k hik
    exact ⟨fun he => hh (i,k,false) ⟨hik,he⟩,fun he => hh (i,k,true) ⟨hik,he⟩⟩
  have sp : 0 ≤ (size P x)⁻¹ := by unfold size; positivity
  have ep := w.ep
  have cp := cost_pos n
  have b (c) : (∑ v with R c v, μ v) ≤ cost n*η*(size P x)⁻¹ := by
    obtain ⟨i,k,b⟩ := c
    by_cases e : i < k
    · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs cp.le) sp)
      simpa! only [R,e,true_and,μ,posAt,Fin.eta,size] using
        w.repeat_bound hn (show i.val < k.val from e) (show k.val ≤ n by omega)
          (if b then swapMate P x else Equiv.refl _) z
    simp [R,e]
    positivity
  have u := union_mass μ (w.mp z) s R cover (cost n*η*(size P x)⁻¹) (by intro j; convert! b j using 1; congr!)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at u
  have nn : 0 ≤ ∑ v ∈ s, μ v := sum_nonneg fun _ _ => w.mp ..
  have eq := count_eq ha h z (fun _ : Walk N (n+1) => True)
  simp only [selectedWalks,filter_true,and_true] at eq
  rw [eq]
  have tot := sum_filter_add_sum_filter_not univ (fun v => Simple x a (encode v)) μ
  have t : (∑ v, μ v) = flow (initial P x a) (K P x) n z := total ..
  rw [t] at tot
  have m := w.mixed (show L ≤ n by omega) le_rfl z
  change |flow _ _ _ _ - (size P x)⁻¹| ≤ C n*η*(size P x)⁻¹ at m
  rw [← tot] at m
  change |(∑ v with Simple x a (encode v), μ v) + (∑ v ∈ s, μ v) - _| ≤ _ at m
  unfold loss
  change |(∑ v with Simple x a (encode v), μ v) - _| ≤ _
  have pos := mul_nonneg (mul_nonneg cp.le ep) sp
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp m,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos]

lemma support_hit (z : site P x) {e : Pair N} (e₁ : e.val ≠ {x,a})
    (e₂ : ¬e.val ⊆ {x,z.val,(mate z).val}) (hn : 0 < n)
    (v : Fin (n+1) → site P x) (hv : v (Fin.last n) = z)
    (hs : e ∈ supp x a (encode v)) :
    ∃ i : Fin (n+1), i.val < n ∧ ((v i).val ∈ e.val ∨ (mate (v i)).val ∈ e.val) := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := mem_biUnion.mp hs
  have sub := edges_mem.mp he
  rcases mem_union.mp ht with ho|ho
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    by_cases hi : i.val < n
    · have ss : e.val ⊆ {x} := by
        intro r hr
        have := sub hr
        have d := h i hi
        simp only [block,encode,mem_insert,mem_singleton] at this ⊢
        grind
      have := card_le_card ss
      simp [e.property] at this
    have il : i = Fin.last n := Fin.ext (by simp; omega)
    apply e₂
    simpa [block,encode,il,hv] using sub
  obtain ⟨i,_,rfl⟩ := mem_image.mp ho
  let k := i.rev
  change e.val ⊆ {x,(v k).val,prev a (encode v) k} at sub
  by_cases kp : 0 < k.val
  · let u : Fin (n+1) := ⟨k.val-1,by omega⟩
    have h₁ := h u (by simp [u]; omega)
    rw [prev,dite_eq_left kp] at sub
    change e.val ⊆ {x,(v k).val,(mate (v u)).val} at sub
    by_cases kl : k.val < n
    · have h₂ := h k kl
      have ss : e.val ⊆ {x} := by
        intro r hr
        have := sub hr
        simp only [mem_insert,mem_singleton] at this ⊢
        grind
      have := card_le_card ss
      simp [e.property] at this
    have il : k = Fin.last n := Fin.ext (by simp; omega)
    rw [il,hv] at sub
    apply e₂
    intro r hr
    have := sub hr
    simp only [mem_insert,mem_singleton] at this ⊢
    grind
  rw [prev,dite_eq_right kp] at sub
  have h₂ := h k (by omega)
  apply e₁
  apply eq_of_subset_of_card_le _ (by rw [e.property]; exact card_le_two)
  intro r hr
  have := sub hr
  simp only [mem_insert,mem_singleton] at this ⊢
  grind

lemma support_estimate (ha : x ≠ a) (h : ¬covered P.val x a) (z : site P x)
    (w : Window (initial P x a) (K P x) η (scale P x) L)
    (hs : (scale P x)⁻¹ ≤ η) (hn : 3*L ≤ n+1)
    (e : Pair N) (e₁ : e.val ≠ {x,a}) (e₂ : ¬e.val ⊆ {x,z.val,(mate z).val}) :
    ((selectedWalks P x a (mate z).val (n+1) (fun γ => e ∈ supp x a γ)).card : ℝ) *
      (scale P x)⁻¹^(n+1) ≤ loss n*η*(size P x)⁻¹ := by
  have : Nonempty (site P x) := ⟨z⟩
  rw [count_eq ha h z]
  let μ := fun v : Fin (n+1) → site P x => Chain.measure (initial P x a) (K P x) z v
  let R := fun c : Fin (n+1) × ↥e.val × Bool => fun v : Fin (n+1) → site P x =>
    c.1.val < n ∧ (if c.2.2 then mate (v c.1) else v c.1).val = c.2.1.val
  let s := univ.filter fun v : Fin (n+1) → site P x => Simple x a (encode v) ∧ e ∈ supp x a (encode v)
  let t := s.filter fun v => v (Fin.last n) = z
  have eq : ∑ v ∈ s, μ v = ∑ v ∈ t, μ v := by
    symm
    apply sum_subset (filter_subset ..)
    intro v hv h'
    have he : v (Fin.last n) ≠ z := fun r => h' (mem_filter.mpr ⟨hv,r⟩)
    simp [μ,Chain.measure,he]
  have cover (v) (hv : v ∈ t) : ∃ c, R c v := by
    obtain ⟨hs',he'⟩ := mem_filter.mp hv
    obtain ⟨i,hi,hv'⟩ := support_hit z e₁ e₂ (by have := w.len; omega) v he'
      (mem_filter.mp hs').2.2
    rcases hv' with hu|hu
    · exact ⟨(i,⟨_,hu⟩,false),hi,rfl⟩
    exact ⟨(i,⟨_,hu⟩,true),hi,rfl⟩
  have sp : 0 ≤ (size P x)⁻¹ := by unfold size; positivity
  have ep := w.ep
  have cp := cost_pos n
  have b (c) : (∑ v with R c v, μ v) ≤ cost n*η*(size P x)⁻¹ := by
    by_cases ex : ∃ v, R c v
    · obtain ⟨v,hi,he⟩ := ex
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs cp.le) sp)
      apply le_trans _ (w.mark hn hi (v c.1) z)
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => w.mp ..)
      intro u hu
      have h' := (mem_filter.mp hu).2.2.trans he.symm
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change u c.1 = v c.1
      split at h'
      · exact (swapMate P x).injective (Subtype.ext h')
      exact Subtype.ext h'
    rw [filter_eq_empty_iff.mpr (fun v _ h' => ex ⟨v,h'⟩),sum_empty]
    positivity
  apply le_trans (le_of_eq (show _ = ∑ v ∈ s, μ v by unfold s μ; congr!))
  rw [eq]
  apply (union_mass μ (w.mp z) t R cover (cost n*η*(size P x)⁻¹) (by intro j; convert! b j using 1; congr!)).trans
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,e.property,Fintype.card_bool]
  push_cast
  unfold loss
  linarith [show 0 ≤ C n*η*(size P x)⁻¹ by unfold C; positivity,
    show 0 ≤ ((n:ℝ)+1)^2*cost n*η*(size P x)⁻¹ by positivity]

open Kernel.Words

lemma site_sum (P : Level N l) (x : Fin N) (g : Fin N → ℝ) :
    ∑ u : site P x, g u.val = (∑ i, g i) - g x - ∑ i, g i*A P x i := by
  let S := univ.filter fun i => x ≠ i ∧ covered P.val x i
  rw [← sum_subtype S (by intro i; simp [S]) g]
  rw [show g x = ∑ i, if x=i then g i else 0 by simp,← sum_sub_distrib,← sum_sub_distrib]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : x=i
  · simp [e]
  rw [free_A P e]
  by_cases c : covered P.val x i <;> simp [e,c]

lemma site_size (P : Level N l) (x : Fin N) : size P x = (N:ℝ)-1-deg P x := by
  simpa [size,deg] using site_sum P x (fun _ => 1)

lemma site_rows (P : Level N l) (x a : Fin N) :
    ∑ u : site P x, A P a u.val = deg P a - A P a x - co P a x :=
  site_sum P x (A P a)

def extend (v : site P x → ℝ) (i : Fin N) :=
  if h : x ≠ i ∧ covered P.val x i then v ⟨i,h⟩ else 0

lemma extend_sum (v : site P x → ℝ) (g : Fin N → ℝ → ℝ) (hz : ∀ i, g i 0 = 0) :
    ∑ i, g i (extend v i) = ∑ u : site P x, g u.val (v u) := by
  let S := univ.filter fun i => x ≠ i ∧ covered P.val x i
  have e : (∑ i, g i (extend v i)) = ∑ i ∈ S, g i (extend v i) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ h
    have hi : ¬(x ≠ i ∧ covered P.val x i) := fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩)
    rw [extend,dite_eq_right hi,hz]
  rw [e,sum_subtype S (p := fun i => x ≠ i ∧ covered P.val x i) (by intro i; simp [S])]
  apply sum_congr rfl
  intro u _
  simp [extend,u.property]

lemma site_op (P : Level N l) (x : Fin N) (hp : 0 < density N l)
    (hd : 0 < scale P x) (ht : ‖centered P‖ + density N l ≤ η * scale P x)
    (he : 0 ≤ η) : ‖M P x - U‖ ≤ η := by
  apply op_of_unit he
  intro u v hu hv
  have e (a : site P x → ℝ) : ∑ i, extend a i ^ 2 = ∑ i, a i ^ 2 :=
    extend_sum a (fun _ z => z^2) (by simp)
  have a := bilinear_le (centered P) (extend u) (extend v)
  rw [e,e,hu,hv,Real.sqrt_one,one_mul,mul_one] at a
  have e' : (∑ i, ∑ j, extend u i * centered P i j * extend v j) =
      ∑ i : site P x, ∑ j : site P x, u i * centered P i.val j.val * v j := by
    rw [extend_sum u (fun i z => ∑ j, z * centered P i j * extend v j) (by simp)]
    exact sum_congr rfl fun i _ =>
      extend_sum v (fun j z => u i * centered P i.val j * z) (by simp)
  rw [e'] at a
  have cs : |∑ i, u i * v i| ≤ 1 := by
    apply (abs_sum_le_sum_abs ..).trans
    simp_rw [abs_mul]
    simpa [hu,hv] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |u i|) (fun i => |v i|)
  have hs : 0 < size P x := pos_of_mul_pos_right hd hp.le
  have eq (i j : site P x) :
      u i * (M P x - U : Mat (site P x)) i j * v j * scale P x =
        u i * centered P i.val j.val * v j - if i=j then density N l*(u i*v i) else 0 := by
    rw [Matrix.sub_apply,M,U,Matrix.of_apply,Matrix.of_apply,centered,Matrix.of_apply]
    unfold scale size at *
    by_cases h : i=j
    · subst j; simp; field_simp
    have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
    simp only [ite_eq_right h,ite_eq_right ne]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hd
  conv_lhs => rw [← abs_of_pos hd,← abs_mul,sum_mul]
  simp_rw [sum_mul,eq,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left cs hp.le]

def error (N l : ℕ) (c : ℝ) := (c+1)*√(h N l*log N)*log N

structure Regime (N l : ℕ) (c η : ℝ) (L : ℕ) : Prop where
  hn : 1 < (N:ℝ)
  lp : 1 ≤ log N
  hl : log N ≤ h N l
  hp : 0 < density N l
  hq : 0 < q N l
  cp : 0 < c
  ep : 0 < η
  eu : η ≤ 1
  ll : 0 < L
  mix : η^L ≤ η / N
  small : 32*error N l c ≤ η*(h N l*q N l)

variable {c : ℝ}
lemma Regime.unit (r : Regime N l c η L) :
    1 ≤ error N l c ∧ c*√(h N l * log N) ≤ error N l c ∧
    c*√(h N l * log N)*log N ≤ error N l c := by
  have b : 1 ≤ √(h N l*log N) :=
    Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le (r.lp.trans r.hl) r.lp)
  have cp := r.cp
  have ll := r.lp
  have a : 1 ≤ (c+1)*√(h N l*log N) := one_le_mul_of_one_le_of_one_le (by linarith) b
  unfold error
  exact ⟨one_le_mul_of_one_le_of_one_le a ll,by nlinarith [sqrt_nonneg (h N l*log N)],
    by nlinarith [show 0 ≤ √(h N l*log N)*log N from mul_nonneg (sqrt_nonneg _) (by linarith)]⟩

lemma Regime.data (r : Regime N l c η L) (ev : Event c P) (x : Fin N) :
    |size P x - q N l * N| ≤ η * (q N l * N) ∧
    16*error N l c ≤ η*scale P x ∧
    |scale P x - h N l*q N l| ≤ 2*error N l c := by
  obtain ⟨u,v,_⟩ := r.unit
  have p := r.hp
  have q' := r.hq
  have pq : density N l + q N l = 1 := by unfold q; ring
  have n := r.hn
  have e := r.ep
  have qu : q N l ≤ 1 := by linarith
  have d := (ev.1 x).trans v
  have eq : size P x - q N l*N = -(deg P x-h N l)-q N l := by
    rw [site_size]; unfold h q; ring
  have b : |size P x - q N l*N| ≤ 2*error N l c := by
    rw [eq]; apply abs_le.mpr; constructor <;> linarith [abs_le.mp d]
  have a : |scale P x - h N l*q N l| ≤ 2*error N l c := by
    rw [show scale P x - h N l*q N l = -density N l*(deg P x-h N l) by
      rw [scale,site_size]; unfold h q; ring,abs_mul,abs_neg,abs_of_pos p]
    apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith : density N l ≤ 1)).trans
    linarith
  have sm := r.small
  have eu := r.eu
  have hN : h N l ≤ N := by unfold h; nlinarith
  refine ⟨b.trans ?_,?_,a⟩
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN q'.le) e.le]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp a).1 e.le,
    mul_le_mul_of_nonneg_right eu (by linarith : 0 ≤ error N l c)]

lemma Regime.window (r : Regime N l c η L) (ev : Event c P) (ha : x ≠ a) :
    Window (initial P x a) (K P x) η (scale P x) L ∧ (scale P x)⁻¹ ≤ η := by
  obtain ⟨u,v,t⟩ := r.unit
  obtain ⟨_,sm,d⟩ := r.data ev x
  have cp := r.cp
  have ep := r.ep
  have hp := r.hp
  have dp : 0 < scale P x := pos_of_mul_pos_right (by linarith : 0 < η*scale P x) ep.le
  have pq : density N l+q N l = 1 := by unfold q; ring
  have pu : density N l ≤ 1 := by linarith [r.hq]
  have lp : 0 < log N := by linarith [r.lp]
  have hh : 0 < h N l := lp.trans_le r.hl
  have lu : log N ≤ √(h N l*log N) := by
    rw [le_sqrt lp.le (by positivity),sq]; exact mul_le_mul_of_nonneg_right r.hl lp.le
  have row (y : Fin N) (hy : x ≠ y) :
      |(∑ i : site P x, A P y i.val / scale P x)-1| ≤ η := by
    rw [← sum_div,div_sub_one dp.ne',abs_div,abs_of_pos dp,div_le_iff₀ dp,site_rows]
    have coe := ev.2.1 y x hy.symm
    have le : √(h N l * density N l * log N) ≤ √(h N l*log N) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh.le pu) lp.le)
    have co' : |co P y x - h N l*density N l| ≤ 3*error N l c := by
      apply coe.trans
      linarith [mul_le_mul_of_nonneg_left lu cp.le,mul_le_mul_of_nonneg_left le cp.le,
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sqrt_nonneg (h N l*log N)) pu) cp.le]
    have e : h N l*q N l = h N l - h N l*density N l := by unfold q; ring
    rw [e] at d
    apply abs_le.mpr
    rcases binary P y x with f|f <;> constructor <;>
      linarith [abs_le.mp d,abs_le.mp co',abs_le.mp ((ev.1 y).trans v)]
  have g : Good η (M P x) := by
    constructor
    · exact fun i j => div_nonneg (apos ..) dp.le
    · exact fun i => row _ i.property.1
    · intro i
      simp only [M,Matrix.of_apply]
      simp_rw [show ∀ j : site P x, A P j.val i.val = A P i.val j.val from fun _ => Typical.symm ..]
      exact row _ i.property.1
    exact site_op P x hp dp (by linarith [show ‖centered P‖ ≤ _ from ev.2.2]) ep.le
  have cap (y z : Fin N) : A P y z / scale P x ≤ (scale P x)⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by rcases binary P y z with e|e <;> simp [e]) dp.le
  have sz : 0 < size P x := pos_of_mul_pos_right dp hp.le
  have le : size P x ≤ N := by
    rw [site_size]
    linarith [show 0 ≤ deg P x from sum_nonneg fun _ _ => apos ..]
  exact ⟨⟨g.permute _,r.eu,dp,row a ha,fun i => ⟨div_nonneg (apos ..) dp.le,cap ..⟩,
    fun i j => by rw [K,Kernel.Words.perm_apply]; exact cap ..,
    r.mix.trans (div_le_div_of_nonneg_left ep.le sz le),r.ll⟩,
    by rw [inv_le_iff_one_le_mul₀ dp]; linarith⟩

def lengthBase (κ : ℝ) := ⌈12/κ⌉₊
def steps (κ : ℝ) := 3 * lengthBase κ
def Dense (N l : ℕ) (κ : ℝ) :=
  (N:ℝ)^κ/2 ≤ h N l ∧ (N:ℝ)^(-κ/8)/2 ≤ q N l

open Filter
theorem eventually_regime {κ : ℝ} (hk : 0 < κ) (ku : κ < 1) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ l, Dense N l κ → Regime N l c (ε N κ) (lengthBase κ) := by
  have pos : 0 < 128*(c+1) := by positivity
  have b := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by linarith : 0 < κ/16)).bound (inv_pos.mpr pos))
  have e := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hk).bound (by norm_num : (0:ℝ) < 1/2))
  have u : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [b,e,u,eventually_ge_atTop 2] with N hb he hl hn
  intro l hd
  have n : (1:ℝ) < N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have lp : 0 < log N := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (rpow_pos_of_pos np _)] at hb he
  have hh : log N ≤ h N l := by linarith [hd.1]
  have hp : 0 < density N l := pos_of_mul_pos_left (lp.trans_le hh) (sub_pos.mpr n).le
  have hq : 0 < q N l := lt_of_lt_of_le (by positivity) hd.2
  have ep : 0 < ε N κ := by unfold ε; positivity
  have lb : 12 ≤ (lengthBase κ:ℝ)*κ := (div_le_iff₀ hk).mp (Nat.le_ceil (12/κ))
  have ll : 0 < lengthBase κ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at lb
    norm_num at lb
  refine ⟨n,hl,hh,hp,hq,hc,ep,Real.rpow_le_one_of_one_le_of_nonpos n.le (by linarith),
    ll,?_,?_⟩
  · unfold ε
    rw [← Real.rpow_mul_natCast np.le,← Real.rpow_sub_one np.ne']
    apply Real.rpow_le_rpow_of_exponent_le n.le
    linarith
  have h₀ := lp.trans_le hh
  have sq : (N:ℝ)^(κ/2) ≤ 2*√(h N l) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast np.le,mul_pow,sq_sqrt h₀.le]
    norm_num
    linarith [hd.1]
  have small : 128*(c+1)*(log N)^2 ≤ (N:ℝ)^(κ/8) := by
    rw [show κ/8 = κ/16+κ/16 by ring,rpow_add np]
    rw [← div_eq_inv_mul,le_div_iff₀ pos] at hb
    have l' : log N ≤ (N:ℝ)^(κ/16) := by nlinarith
    linarith [mul_le_mul hb l' lp.le (by positivity)]
  have pow : (N:ℝ)^(κ/8) = ε N κ * ((N:ℝ)^(κ/2)*(N:ℝ)^(-κ/8)) := by
    unfold ε
    rw [← rpow_add np,← rpow_add np]
    congr 1
    ring
  have g := mul_le_mul_of_nonneg_left
    (mul_le_mul sq (show (N:ℝ)^(-κ/8) ≤ 2*q N l by linarith [hd.2])
      (by positivity) (by positivity)) ep.le
  have z : √(log N) ≤ log N := by rw [sqrt_le_iff]; exact ⟨lp.le,by nlinarith⟩
  have a : 32*(c+1)*√(log N)*log N ≤ ε N κ * (√(h N l)*q N l) := by
    linarith [mul_le_mul_of_nonneg_right z (show 0 ≤ 128*(c+1)*log N by positivity)]
  unfold error
  rw [Real.sqrt_mul h₀.le]
  have fin := mul_le_mul_of_nonneg_left a (sqrt_nonneg (h N l))
  convert fin using 1
  · ring
  rw [show √(h N l)*(ε N κ*(√(h N l)*q N l)) = ε N κ*((√(h N l))^2*q N l) by ring,
    sq_sqrt h₀.le]

lemma pow_close {s u : ℝ} (sp : 0 < s) (up : 0 < u) (ep : 0 < η) (eu : η ≤ 1)
    (hs : |s-u| ≤ η*u) (n : ℕ) :
    |s^n-u^n| ≤ 2^n*η*u^n ∧ s^n ≤ 2^n*u^n := by
  have su : s ≤ 2*u := by nlinarith [abs_le.mp hs]
  refine ⟨?_,by rw [← mul_pow]; gcongr⟩
  induction n with
  | zero => simp [ep.le]
  | succ n ih =>
    rw [pow_succ s,pow_succ u,pow_succ]
    have t := abs_sub_le (s^n*s) (s^n*u) (u^n*u)
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (pow_pos sp n),abs_of_pos up] at t
    have h : s^n ≤ 2^n*u^n := by rw [← mul_pow]; gcongr
    linarith [mul_le_mul h hs (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_right ih up.le]

lemma rescale {s u p A D : ℝ} (sp : 0 < s) (up : 0 < u) (pp : 0 < p)
    (ep : 0 < η) (eu : η ≤ 1) (hs : |s-u| ≤ η*u) (n : ℕ)
    (hA : |A*(p*s)⁻¹^(n+1)-s⁻¹| ≤ loss n*η*s⁻¹)
    (hD : D*(p*s)⁻¹^(n+1) ≤ loss n*η*s⁻¹) :
    |A-(p*u)^(n+1)/u| ≤ (loss n+1)*2^n*η*((p*u)^(n+1)/u) ∧
    D ≤ (loss n+1)*2^n*η*((p*u)^(n+1)/u) := by
  have lp := loss_pos n
  have a := mul_le_mul_of_nonneg_right hA (pow_pos (mul_pos pp sp) (n+1)).le
  have d := mul_le_mul_of_nonneg_right hD (pow_pos (mul_pos pp sp) (n+1)).le
  rw [← abs_of_pos (pow_pos (mul_pos pp sp) (n+1)),← abs_mul,abs_of_pos (pow_pos (mul_pos pp sp) (n+1))] at a
  have e (v : ℝ) : v*(p*s)⁻¹^(n+1)*(p*s)^(n+1) = v := by rw [inv_pow]; field_simp
  have e' : s⁻¹*(p*s)^(n+1) = p^(n+1)*s^n := by rw [mul_pow,pow_succ s]; field_simp
  rw [sub_mul,e,e',mul_assoc (loss n*η),e'] at a
  rw [e,mul_assoc (loss n*η),e'] at d
  rw [show (p*u)^(n+1)/u = p^(n+1)*u^n by rw [mul_pow,pow_succ u]; field_simp]
  obtain ⟨f,g⟩ := pow_close sp up ep eu hs n
  have t := abs_sub_le A (p^(n+1)*s^n) (p^(n+1)*u^n)
  rw [← mul_sub,abs_mul,abs_of_pos (pow_pos pp _)] at t
  constructor <;> linarith [mul_le_mul_of_nonneg_left f (pow_pos pp (n+1)).le,
    mul_le_mul_of_nonneg_left g (show 0 ≤ loss n*η*p^(n+1) by positivity),
    show 0 ≤ 2^n*η*p^(n+1)*u^n by positivity]

def Accurate (P : Level N l) (j : ℕ) (δ : ℝ) : Prop :=
  ∀ x a b, x ≠ a → x ≠ b → ¬covered P.val x a → covered P.val x b →
    |((W P x a b j).card:ℝ) - Λ N l j| ≤ δ * Λ N l j ∧
    ∀ z, ({x,b,z} : Finset _) ∈ P.val → ∀ e : Pair N,
      e.val ≠ {x,a} → ¬e.val ⊆ {x,b,z} →
      ((selectedWalks P x a b j (fun γ => e ∈ supp x a γ)).card:ℝ) ≤ δ * Λ N l j

def pathConstant (j : ℕ) := (loss (j-1)+1)*2^(j-1)

lemma accurate (r : Regime N l c η L) (ev : Event c P) (hn : 3*L ≤ n+1) :
    Accurate P (n+1) (pathConstant (n+1)*η) := by
  intro x a b ha hb h g
  let y : site P x := ⟨b,hb,g⟩
  let z := mate y
  have e : (mate z).val = b := by simp [z,y]
  obtain ⟨w,hs⟩ := r.window ev ha
  have hA := path_estimate ha h z w hs hn
  have sz : 0 < size P x := pos_of_mul_pos_right w.scale r.hp.le
  have np : (0:ℝ) < N := by linarith [r.hn]
  have u := mul_pos r.hq np
  rw [e] at hA
  have lam : Λ N l (n+1) = (density N l*(q N l*N))^(n+1)/(q N l*N) := by rw [Λ,mul_assoc]
  constructor
  · rw [lam]
    exact (rescale (D := 0) sz u r.hp r.ep r.eu (r.data ev x).1 n hA
      (by rw [zero_mul]; have := loss_pos n; have := r.ep; positivity)).1
  intro v hv f hf hn'
  have eq : z.val = v := mate_unique y hv
  have ne : ¬f.val ⊆ {x,z.val,(mate z).val} := by rw [e,eq,Finset.pair_comm v b]; exact hn'
  have s := support_estimate ha h z w hs hn f hf ne
  rw [e] at s
  rw [lam]
  exact (rescale sz u r.hp r.ep r.eu (r.data ev x).1 n hA s).2

/-- Both estimates in Lemma 3.10, with constants independent of the level and labels. -/
theorem path_count {κ : ℝ} (hk : 0 < κ) (ku : κ < 1) (hc : 0 < c) :
    ∃ (D : ℝ) (N₀ : ℕ), 0 < D ∧ ∀ N ≥ N₀, ∀ l, Dense N l κ →
      ∀ P : Level N l, Event c P → Accurate P (steps κ) (D*ε N κ) := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (eventually_regime hk ku hc)
  refine ⟨pathConstant (steps κ),N₀,by unfold pathConstant; have := loss_pos (steps κ-1); positivity,?_⟩
  intro N hN l hd P ev
  have r := h₀ N hN l hd
  have hj : steps κ = (steps κ-1)+1 := by unfold steps; have := r.ll; omega
  rw [hj]
  exact accurate r ev (by unfold steps; have := r.ll; omega)

end StsV4.Partial.PathCount
end
end
