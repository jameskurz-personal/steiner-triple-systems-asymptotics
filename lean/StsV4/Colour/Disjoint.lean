module

public import StsV4.Host.RandomGraph
public import StsV4.Colour.Palette

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, v5.0.
-/

@[expose] public section
noncomputable section
namespace StsV4.Colour.Disjoint
open Finset Prob.Finite
open scoped Classical

variable {X : Type} [Fintype X]

/-- Normalized form of the one-colour-class input from Proposition 5.1. -/
structure PaletteMoments (f : X → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mean : uExp f = 1
  second : uExp (fun x => f x ^ 2) ≤ 1 + δ

structure TupleMoments (y : X → ℝ) (δ : ℝ) : Prop where
  first : |uExp y - 1| ≤ δ
  second : |uExp (fun x => y x ^ 2) - 1| ≤ δ

lemma avg_add (f g : X → ℝ) :
    uExp (fun x => f x + g x) = uExp f + uExp g := by
  simp only [uExp,sum_add_distrib,add_div]

lemma avg_mul (a : ℝ) (f : X → ℝ) :
    uExp (fun x => a * f x) = a * uExp f := by
  rw [uExp,← mul_sum,uExp,mul_div_assoc]

lemma avg_sub (f g : X → ℝ) :
    uExp (fun x => f x - g x) = uExp f - uExp g := by
  simp only [uExp,sum_sub_distrib,sub_div]

lemma avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ uExp f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)



section Switching
abbrev Perm (X : Type) := Equiv.Perm X
abbrev Pool (X : Type) := Finset (Perm X)
variable {A B : SimpleGraph X} {S : Pool X} {H : Finset X} {d L : ℕ} {x v : X}

def flip (x y : X) (p : Perm X) := (Equiv.swap x y).trans p

omit [Fintype X] in
lemma flip_flip (x y : X) (p : Perm X) : flip x y (flip x y p) = p := by
  ext z
  simp [flip]

def OK (A B : SimpleGraph X) (p : Perm X) := ∀ x z, A.Adj x z → ¬ B.Adj (p x) (p z)

structure History (A B : SimpleGraph X) (S : Pool X) (H : Finset X) : Prop where
  good : ∀ p ∈ S, OK A B p
  stable : ∀ p ∈ S, ∀ x ∉ H, ∀ y ∉ H, OK A B (flip x y p) → flip x y p ∈ S

def atImage (S : Pool X) (x v : X) := S.filter fun p => p x = v

omit [Fintype X] in
lemma conditioned (h : History A B S H) (x v : X) :
    History A B (atImage S x v) (insert x H) := by
  refine ⟨fun p hp => h.good p (mem_filter.mp hp).1,?_⟩
  intro p hp a ha b hb ho
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  simp only [mem_insert,not_or] at ha hb
  exact mem_filter.mpr ⟨h.stable p hp a ha.2 b hb.2 ho,by
    simp [flip,Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1),hx]⟩

def conflict (A B : SimpleGraph X) (p : Perm X) (x y : X) :=
  ∃ z, A.Adj x z ∧ z ≠ y ∧ B.Adj (p y) (p z)

omit [Fintype X] in
lemma switch_ok {p : Perm X} {y : X} (h : OK A B p)
    (hx : ¬ conflict A B p x y) (hy : ¬ conflict A B p y x) : OK A B (flip x y p) := by
  intro a b hab
  simp only [flip,Equiv.trans_apply]
  by_cases ax : a = x
  · subst a
    rw [Equiv.swap_apply_left]
    by_cases by' : b = y
    · subst b
      rw [Equiv.swap_apply_right]
      exact fun e => h _ _ hab e.symm
    rw [Equiv.swap_apply_of_ne_of_ne hab.ne.symm by']
    exact fun e => hx ⟨_,hab,by',e⟩
  by_cases ay : a = y
  · subst a
    rw [Equiv.swap_apply_right]
    by_cases bx : b = x
    · subst b
      rw [Equiv.swap_apply_left]
      exact fun e => h _ _ hab e.symm
    rw [Equiv.swap_apply_of_ne_of_ne bx hab.ne.symm]
    exact fun e => hy ⟨_,hab,bx,e⟩
  rw [Equiv.swap_apply_of_ne_of_ne ax ay]
  by_cases bx : b = x
  · subst b
    rw [Equiv.swap_apply_left]
    exact fun e => hx ⟨_,hab.symm,ay,e.symm⟩
  by_cases by' : b = y
  · subst b
    rw [Equiv.swap_apply_right]
    exact fun e => hy ⟨_,hab.symm,ax,e.symm⟩
  rw [Equiv.swap_apply_of_ne_of_ne bx by']
  exact h _ _ hab

def Bounded (A : SimpleGraph X) (d : ℕ) : Prop := ∀ x, (A.neighborFinset x).card ≤ d

lemma unions {I J : Type} [DecidableEq J] {U : Finset I} {f : I → Finset J} {m : ℕ}
    (h : ∀ i ∈ U, (f i).card ≤ m) : (U.biUnion f).card ≤ U.card * m := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum h : ∑ i ∈ U, (f i).card ≤ ∑ _ ∈ U, m)

def danger (A B : SimpleGraph X) (p : Perm X) (x : X) :=
  (A.neighborFinset x).biUnion fun z => (B.neighborFinset (p z)).image p.symm

lemma danger_size (ha : Bounded A d) (hb : Bounded B d) (p : Perm X) (x : X) :
    (danger A B p x).card ≤ d*d :=
  (unions (f := fun z => (B.neighborFinset (p z)).image p.symm)
    (fun _ _ => card_image_le.trans (hb _))).trans (Nat.mul_le_mul_right d (ha x))

lemma danger_mem {p : Perm X} {y : X} (h : conflict A B p x y) : y ∈ danger A B p x := by
  obtain ⟨z,hz,_,e⟩ := h
  exact mem_biUnion.mpr ⟨z,(SimpleGraph.mem_neighborFinset _ _ _).mpr hz,
    mem_image.mpr ⟨p y,(SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm,p.symm_apply_apply _⟩⟩

lemma reverse_mem {p : Perm X} {y : X} (h : conflict A B p y x) :
    y ∈ (danger B A p.symm (p x)).image p.symm := by
  obtain ⟨z,hz,_,e⟩ := h
  refine mem_image.mpr ⟨p y,mem_biUnion.mpr ⟨p z,(SimpleGraph.mem_neighborFinset _ _ _).mpr e,
    mem_image.mpr ⟨y,(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_,rfl⟩⟩,p.symm_apply_apply _⟩
  rw [p.symm_apply_apply]
  exact hz.symm

/-- An unfixed point has at least L possible exchange partners, even after conditioning. -/
theorem upper (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hx : x ∉ H) (v : X) (hl : L+H.card+2*d*d ≤ Fintype.card X) :
    (atImage S x v).card * L ≤ S.card := by
  let bad (p : Perm X) := H ∪ danger A B p x ∪ (danger B A p.symm (p x)).image p.symm
  let T (p : Perm X) := univ \ bad p
  have size (p) : L ≤ (T p).card := by
    have a : (bad p).card ≤ H.card+d*d+d*d :=
      (card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add le_rfl (danger_size ha hb p x)))
        (card_image_le.trans (danger_size hb ha _ _)))
    rw [show T p = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    rw [mul_assoc] at hl
    omega
  calc
    _ ≤ ((atImage S x v).sigma T).card := by
      rw [card_sigma]
      simpa using sum_le_sum (s := atImage S x v) (fun p _ => size p)
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun a : Σ _ : Perm X, X => flip x a.2 a.1)
      · rintro ⟨p,y⟩ hp
        obtain ⟨a,b⟩ := mem_sigma.mp hp
        have c := (mem_filter.mp a).1
        have e := (mem_sdiff.mp b).2
        simp only [bad,mem_union,not_or] at e
        exact h.stable _ c _ hx _ e.1.1 (switch_ok (h.good _ c)
          (fun f => e.1.2 (danger_mem f)) (fun f => e.2 (reverse_mem f)))
      · rintro ⟨p,y⟩ hp ⟨q,z⟩ hq e
        change flip x y p = flip x z q at e
        have ep := (mem_filter.mp (mem_sigma.mp hp).1).2
        have eq := (mem_filter.mp (mem_sigma.mp hq).1).2
        have ey : flip x y p y = v := by simp [flip,ep]
        rw [e] at ey
        have ez : flip x z q z = v := by simp [flip,eq]
        have yz := (flip x z q).injective (ey.trans ez.symm)
        subst z
        have pq := congrArg (flip x y) e
        rw [flip_flip,flip_flip] at pq
        subst q
        rfl

lemma target_bound (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hx : x ∉ H) (T : Finset X) (hl : L+H.card+2*d*d ≤ Fintype.card X) :
    (S.filter fun p => p x ∈ T).card * L ≤ T.card * S.card := by
  rw [← sum_card_fiberwise_eq_card_filter S T (fun p => p x),sum_mul]
  simpa [atImage] using sum_le_sum (s := T) (fun v _ => upper ha hb h hx v hl)

omit [Fintype X] in
lemma union_bound {U : Pool X} {T : Finset X} {m : ℕ}
    (g : X → Pool X) (cover : ∀ p ∈ U, ∃ z ∈ T, p ∈ g z)
    (size : ∀ z ∈ T, (g z).card * L ≤ m) :
    U.card * L ≤ T.card * m := by
  have sub : U ⊆ T.biUnion g := fun p hp => mem_biUnion.mpr (cover p hp)
  apply (Nat.mul_le_mul_right L ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa using sum_le_sum size

lemma first_loss (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (free : ∀ z, A.Adj x z → z ∉ H) (v : X) (hl : L+H.card+2*d*d ≤ Fintype.card X) :
    (S.filter fun p => ∃ z, A.Adj x z ∧ B.Adj v (p z)).card * L ≤ d*d*S.card := by
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right (d*S.card) (ha x))
  apply union_bound (fun z => S.filter fun p => p z ∈ B.neighborFinset v)
  · intro p hp
    obtain ⟨hp,z,hz,hv⟩ := mem_filter.mp hp
    exact ⟨z,by rwa [SimpleGraph.mem_neighborFinset],mem_filter.mpr
      ⟨hp,by rwa [SimpleGraph.mem_neighborFinset]⟩⟩
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact (target_bound ha hb h (free z hz) _ hl).trans (Nat.mul_le_mul_right _ (hb _))

lemma second_loss (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hx : x ∉ H) (y : X) (hl : L+H.card+1+2*d*d ≤ Fintype.card X) :
    (S.filter fun p => conflict A B p y x).card * L ≤ d*d*S.card := by
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right (d*S.card) (ha y))
  apply union_bound (fun z => S.filter fun p => z ≠ x ∧ B.Adj (p x) (p z))
  · intro p hp
    obtain ⟨hp,z,hz,hv⟩ := mem_filter.mp hp
    exact ⟨z,by rwa [SimpleGraph.mem_neighborFinset],mem_filter.mpr ⟨hp,hv⟩⟩
  intro z _
  by_cases e : z = x
  · simp [e]
  let U := S.filter fun p => z ≠ x ∧ B.Adj (p x) (p z)
  have c (T : Pool X) : T.card = ∑ a, (atImage T z a).card :=
    card_eq_sum_card_fiberwise (s := T) (f := fun p : Perm X => p z) (fun _ _ => mem_univ _)
  change U.card * L ≤ _
  rw [c U,c S,sum_mul,mul_sum]
  apply sum_le_sum
  intro a _
  have sub : atImage U z a ⊆ (atImage S z a).filter fun p => p x ∈ B.neighborFinset a := by
    intro p hp
    have hv := (mem_filter.mp hp).2
    obtain ⟨hs,_,he⟩ := mem_filter.mp (mem_filter.mp hp).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hv⟩,?_⟩
    rw [SimpleGraph.mem_neighborFinset,← hv]
    exact he.symm
  apply (Nat.mul_le_mul_right _ (card_le_card sub)).trans
  apply (target_bound ha hb (conditioned h z a) (show x ∉ insert z H by simp [Ne.symm e,hx])
    _ (by have := card_insert_le z H; omega)).trans
  exact Nat.mul_le_mul_right _ (hb _)

/-- The two guards exclude prescribed domain points and already occupied images. -/
theorem lower (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hx : x ∉ H) (unused : ∀ p ∈ S, p.symm v ∉ H)
    (free : ∀ z, A.Adj x z → z ∉ H) (hl : L+H.card+2+2*d*d ≤ Fintype.card X) :
    S.card * L ≤ Fintype.card X * ((atImage S x v).card * L) + 2*d*d*S.card := by
  let bad (p : Perm X) := ∃ z, A.Adj x z ∧ B.Adj v (p z)
  let U := S.filter fun p => ¬bad p
  have c (T : Pool X) : T.card = ∑ y, (atImage T y v).card := by
    have e (y) : atImage T y v = T.filter fun p => p.symm v = y := by
      ext p
      simp only [atImage,mem_filter]
      rw [p.symm_apply_eq,eq_comm (a := v)]
    simp_rw [e]
    exact card_eq_sum_card_fiberwise (s := T) (f := fun p : Perm X => p.symm v) (fun _ _ => mem_univ _)
  have each (y : X) :
      (atImage U y v).card * L ≤ (atImage S x v).card * L + d*d*(atImage S y v).card := by
    by_cases ey : y = x
    · subst y
      exact le_add_right (Nat.mul_le_mul_right _ (card_le_card fun p hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
    let T := atImage U y v
    let b (p : Perm X) := conflict A B p y x
    have a : (T.filter b).card * L ≤ d*d*(atImage S y v).card := by
      apply le_trans _ (second_loss (L := L) ha hb (conditioned h y v)
        (show x ∉ insert y H by simp [Ne.symm ey,hx]) y (by have := card_insert_le y H; omega))
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro p hp
      obtain ⟨hp,hb'⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hu).1,hv⟩,hb'⟩
    have g : (T.filter fun p => ¬ b p).card ≤ (atImage S x v).card := by
      apply card_le_card_of_injOn (flip x y)
      · intro p hp
        obtain ⟨hp,hb'⟩ := mem_filter.mp hp
        obtain ⟨hu,hv⟩ := mem_filter.mp hp
        obtain ⟨hp,hn⟩ := mem_filter.mp hu
        have hy := unused p hp
        rw [← hv,p.symm_apply_apply] at hy
        refine mem_filter.mpr ⟨h.stable p hp x hx y hy (switch_ok (h.good p hp) ?_ hb'),
          by simp [flip,hv]⟩
        rintro ⟨z,hz,_,hh⟩
        exact hn ⟨z,hz,hv ▸ hh⟩
      · exact (Function.LeftInverse.injective (show Function.LeftInverse (flip x y) (flip x y)
          from flip_flip x y)).injOn
    have e := card_filter_add_card_filter_not (s := T) b
    change T.card * L ≤ _
    rw [← e,add_mul,add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ g) a
  have a := sum_le_sum (s := univ) (fun y _ => each y)
  rw [← sum_mul,← c U,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← c S] at a
  have b := first_loss ha hb h free v (L := L) (by omega)
  have e : (S.filter bad).card + U.card = S.card := card_filter_add_card_filter_not bad
  change (S.filter bad).card * L ≤ _ at b
  have ee := congrArg (· * L) e
  rw [add_mul] at ee
  rw [show 2*d*d*S.card = d*d*S.card+d*d*S.card by ring]
  omega

end Switching


section Avoid
variable {A B : SimpleGraph X} {S : Pool X} {H : Finset X} {d L M : ℕ}
  {x y v w : X}

def Fixes (H : Finset X) (p : Perm X) := ∀ x ∈ H, p x = x
def fixed (H : Finset X) : Pool X := univ.filter (Fixes H)

omit [Fintype X] in
lemma outside {p : Perm X} (hp : Fixes H p) (hx : x ∉ H) : p x ∉ H := by
  intro e
  exact hx ((p.injective (hp _ e)) ▸ e)

omit [Fintype X] in
lemma fresh {p : Perm X} (hp : Fixes H p) (hv : v ∉ H) : p.symm v ∉ H := by
  intro e
  have h := hp _ e
  rw [p.apply_symm_apply] at h
  exact hv (h.symm ▸ e)

lemma one_lower (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hx : x ∉ H) (unused : ∀ p ∈ S, p.symm v ∉ H)
    (free : ∀ z, A.Adj x z → z ∉ H) (hl : L+H.card+2+2*d*d ≤ Fintype.card X)
    (hm : Fintype.card X * L + 2*d*d*M ≤ L*M) (hn : 0 < Fintype.card X * L) :
    S.card ≤ (atImage S x v).card * M := by
  have a := lower ha hb h hx unused free hl
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [Nat.mul_le_mul_right M a,Nat.mul_le_mul_right S.card hm]

def arcs (B : SimpleGraph X) (H : Finset X) :=
  univ.filter fun q : X × X => B.Adj q.1 q.2 ∧ q.1 ∉ H ∧ q.2 ∉ H

def hit (S : Pool X) (B : SimpleGraph X) (x y : X) := S.filter fun p => B.Adj (p x) (p y)

lemma hit_sum (hs : ∀ p ∈ S, Fixes H p) (hx : x ∉ H) (hy : y ∉ H) (B : SimpleGraph X) :
    (hit S B x y).card = ∑ q ∈ arcs B H, (atImage (atImage S x q.1) y q.2).card := by
  rw [card_eq_sum_card_fiberwise (t := arcs B H) (f := fun p : Perm X => (p x,p y))
    (by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_univ _,he,outside (hs _ hp) hx,outside (hs _ hp) hy⟩)]
  refine sum_congr rfl fun q hq => congrArg Finset.card ?_
  obtain ⟨v,w⟩ := q
  have hb : B.Adj v w := (mem_filter.mp hq).2.1
  ext p
  simp only [hit,atImage,mem_filter,Prod.mk.injEq]
  exact ⟨fun ⟨⟨a,_⟩,b,c⟩ => ⟨⟨a,b⟩,c⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,by rwa [b,c]⟩,b,c⟩⟩

theorem hit_bounds (ha : Bounded A d) (hb : Bounded B d) (h : History A B S H)
    (hs : ∀ p ∈ S, Fixes H p) (free : ∀ a b, A.Adj a b → b ∉ H)
    (hx : x ∉ H) (hy : y ∉ H) (hne : x ≠ y) (he : ¬ A.Adj x y)
    (hl : L+H.card+3+2*d*d ≤ Fintype.card X)
    (hm : Fintype.card X * L + 2*d*d*M ≤ L*M) (hn : 0 < Fintype.card X * L) :
    (hit S B x y).card * L^2 ≤ (arcs B H).card * S.card ∧
      (arcs B H).card * S.card ≤ (hit S B x y).card * M^2 := by
  have both (q : X × X) (hq : q ∈ arcs B H) :
      (atImage (atImage S x q.1) y q.2).card * L^2 ≤ S.card ∧
        S.card ≤ (atImage (atImage S x q.1) y q.2).card * M^2 := by
    obtain ⟨had,hv,hw⟩ := (mem_filter.mp hq).2
    have hy' : y ∉ insert x H := by simp [hne.symm,hy]
    have hl' : L+(insert x H).card+2+2*d*d ≤ Fintype.card X := by
      have := card_insert_le x H
      omega
    rw [sq,sq,← mul_assoc,← mul_assoc]
    constructor
    · exact (Nat.mul_le_mul_right L (upper ha hb (conditioned h x _) hy' _
        (by omega))).trans (upper ha hb h hx _ (by omega))
    apply (one_lower ha hb h hx (v := q.1) (fun p hp => fresh (hs p hp) hv)
      (free x) (by omega) hm hn).trans
    apply Nat.mul_le_mul_right
    apply one_lower ha hb (conditioned h x q.1) hy' _ _ hl' hm hn
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      rw [mem_insert,not_or,p.symm_apply_eq,hp']
      exact ⟨had.ne.symm,fresh (hs _ hp) hw⟩
    · intro z hz
      exact fun hh => (mem_insert.mp hh).elim (fun e => he (e ▸ hz.symm)) (free _ _ hz)
  rw [hit_sum hs hx hy,sum_mul,sum_mul]
  constructor
  · simpa using sum_le_sum (fun q hq => (both q hq).1)
  · simpa using sum_le_sum (fun q hq => (both q hq).2)

def edgeGraph (E : Finset (X × X)) : SimpleGraph X where
  Adj a b := a ≠ b ∧ ((a,b) ∈ E ∨ (b,a) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def avoid (H : Finset X) (B : SimpleGraph X) (E : Finset (X × X)) :=
  (fixed H).filter fun p => ∀ e ∈ E, ¬ B.Adj (p e.1) (p e.2)

lemma hist (H : Finset X) (B : SimpleGraph X) (E : Finset (X × X))
    (hne : ∀ e ∈ E, e.1 ≠ e.2) : History (edgeGraph E) B (avoid H B E) H := by
  constructor
  · intro p hp a b h
    have g := (mem_filter.mp hp).2
    exact h.2.elim (fun he => g _ he) (fun he hh => g _ he hh.symm)
  · intro p hp a ha b hb h
    have g := (mem_filter.mp (mem_filter.mp hp).1).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun e he => h _ _
      ⟨hne e he,Or.inl he⟩⟩
    intro z hz
    simp [flip,Equiv.swap_apply_of_ne_of_ne (show z ≠ a by rintro rfl; contradiction)
      (show z ≠ b by rintro rfl; contradiction),g z hz]


open Real
lemma survival {s t r l m : ℝ} (hs : 0 ≤ s) (hl : r < l) (hr : 0 ≤ r)
    (hm : 0 < m) (a : t*l ≤ r*s) (b : r*s ≤ t*m) :
    s * exp (-(r/(l-r))) ≤ s-t ∧ s-t ≤ s * exp (-(r/m)) := by
  constructor
  · have lp : 0 < l := hr.trans_lt hl
    have hn : s * (1-r/l) ≤ s-t := by field_simp; linarith
    apply le_trans _ hn
    apply mul_le_mul_of_nonneg_left _ hs
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (1-r/l)]
    have hp : 0 < l-r := sub_pos.mpr hl
    calc
      _ = (r/(l-r)+1)*(1-r/l) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by field_simp; linarith)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hs)
    field_simp
    linarith

theorem sequential (ha : Bounded A d) (hb : Bounded B d)
    (E : Finset (X × X)) (hs : E ⊆ arcs A H) (ho : ∀ e ∈ E, e.swap ∉ E)
    (hl : L+H.card+3+2*d*d ≤ Fintype.card X)
    (hm : Fintype.card X * L + 2*d*d*M ≤ L*M) (hn : 0 < Fintype.card X * L)
    (hp : 0 < M) (hr : (arcs B H).card < L^2) :
    (fixed H).card * exp (-(E.card * ((arcs B H).card / ((L:ℝ)^2-(arcs B H).card)))) ≤
        (avoid H B E).card ∧
      ((avoid H B E).card:ℝ) ≤ (fixed H).card *
        exp (-(E.card * ((arcs B H).card / (M:ℝ)^2))) := by
  induction E using Finset.induction_on with
  | empty => simp [avoid]
  | @insert e E he ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨had,hx,hy⟩ := (mem_filter.mp (hs (mem_insert_self ..))).2
    have sub : E ⊆ arcs A H := (subset_insert ..).trans hs
    have step (a b) (h : (edgeGraph E).Adj a b) : A.Adj a b ∧ b ∉ H := by
      rcases h.2 with h|h
      · have g := (mem_filter.mp (sub h)).2
        exact ⟨g.1,g.2.2⟩
      · have g := (mem_filter.mp (sub h)).2
        exact ⟨g.1.symm,g.2.1⟩
    have da : Bounded (edgeGraph E) d := by
      intro a
      apply le_trans _ (ha a)
      apply card_le_card
      intro b h
      rw [SimpleGraph.mem_neighborFinset] at h ⊢
      exact (step a b h).1
    have ne : ¬ (edgeGraph E).Adj x y := fun h => h.2.elim he
      (fun h' => ho _ (mem_insert_self ..) (mem_insert_of_mem h'))
    let S := avoid H B E
    obtain ⟨a,b⟩ := hit_bounds da hb (hist H B E fun e h =>
      (mem_filter.mp (sub h)).2.1.ne) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
      (fun a b h => (step a b h).2) hx hy had.ne ne hl hm hn
    have e : avoid H B (insert (x,y) E) = S.filter fun p => ¬ B.Adj (p x) (p y) := by
      ext p
      simp only [avoid,S,mem_filter,forall_mem_insert]
      tauto
    have card : ((avoid H B (insert (x,y) E)).card:ℝ) = S.card - ((hit S B x y).card:ℝ) := by
      rw [e,eq_sub_iff_add_eq,add_comm]
      exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun p => B.Adj (p x) (p y)))
    obtain ⟨u,v⟩ := survival (s := (S.card:ℝ)) (t := (hit S B x y).card)
      (r := (arcs B H).card) (l := (L:ℝ)^2) (m := (M:ℝ)^2)
      (by positivity) (by exact_mod_cast hr) (by positivity) (by positivity)
      (by exact_mod_cast a) (by exact_mod_cast b)
    obtain ⟨i,j⟩ := ih sub fun e h g => ho e (mem_insert_of_mem h) (mem_insert_of_mem g)
    rw [card,card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,neg_add,exp_add,← mul_assoc,add_mul,one_mul,neg_add,exp_add,← mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right i (exp_pos _).le).trans u,
      v.trans (mul_le_mul_of_nonneg_right j (exp_pos _).le)⟩


def interior (H : Finset X) (A B : SimpleGraph X) :=
  (fixed H).filter fun p => ∀ x y, A.Adj x y → x ∉ H → y ∉ H → ¬ B.Adj (p x) (p y)

lemma bulk (ha : Bounded A d) (hb : Bounded B d)
    (hl : L+H.card+3+2*d*d ≤ Fintype.card X)
    (hm : Fintype.card X * L + 2*d*d*M ≤ L*M) (hn : 0 < Fintype.card X * L)
    (hp : 0 < M) (hr : (arcs B H).card < L^2) :
    (fixed H).card * exp (-((arcs A H).card / (2:ℝ) *
      ((arcs B H).card / ((L:ℝ)^2-(arcs B H).card)))) ≤ (interior H A B).card ∧
    ((interior H A B).card:ℝ) ≤ (fixed H).card *
      exp (-((arcs A H).card / (2:ℝ) * ((arcs B H).card / (M:ℝ)^2))) := by
  let idx := Fintype.equivFin X
  let E := (arcs A H).filter fun p => idx p.1 < idx p.2
  have rev (e : X × X) (h : e ∈ arcs A H) : e.swap ∈ arcs A H := by
    obtain ⟨a,b,c⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,a.symm,c,b⟩
  have card : (E.card:ℝ) = (arcs A H).card / 2 := by
    have e : ((arcs A H).filter fun p => ¬ idx p.1 < idx p.2).card = E.card := by
      refine card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro p hp
        obtain ⟨h,g⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨rev p h,lt_of_le_of_ne (le_of_not_gt g)
          (idx.injective.ne (mem_filter.mp h).2.1.ne.symm)⟩
      · intro p hp
        obtain ⟨h,g⟩ := mem_filter.mp hp
        exact ⟨p.swap,mem_filter.mpr ⟨rev p h,not_lt_of_ge g.le⟩,rfl⟩
    have a := card_filter_add_card_filter_not (s := arcs A H) (fun p => idx p.1 < idx p.2)
    rw [e] at a
    rw [eq_div_iff (by norm_num),mul_two]
    exact_mod_cast a
  have eq : avoid H B E = interior H A B := by
    ext p
    simp only [avoid,interior,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h x y had hx hy
      rcases (idx.injective.ne had.ne).lt_or_gt with a|a
      · exact h (x,y) (by simp [E,arcs,had,hx,hy,a])
      · exact fun b => h (y,x) (by simp [E,arcs,had.symm,hx,hy,a]) b.symm
    · intro h e he
      obtain ⟨a,b,c⟩ := (mem_filter.mp (mem_filter.mp he).1).2
      exact h _ _ a b c
  have g := sequential ha hb E (filter_subset ..) (fun _ h h' =>
    (mem_filter.mp h).2.not_gt (mem_filter.mp h').2) hl hm hn hp hr
  rwa [eq,card] at g

def clear (H : Finset X) (A B : SimpleGraph X) := (fixed H).filter (OK A B)
def probability (H : Finset X) (A B : SimpleGraph X) :=
  ((clear H A B).card:ℝ) / (fixed H).card

def Clean (A : SimpleGraph X) (H : Finset X) := ∀ x ∈ H, ∀ y ∈ H, ¬ A.Adj x y

lemma boundary (ha : Bounded A d) (hb : Bounded B d) (h : Clean A H)
    (hl : L+H.card+2*d*d ≤ Fintype.card X) :
    (interior H A B).card * L ≤ (clear H A B).card * L +
      H.card * (d*d) * (interior H A B).card := by
  let S := interior H A B
  let C : SimpleGraph X :=
    { Adj := fun x y => A.Adj x y ∧ x ∉ H ∧ y ∉ H
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have hc : Bounded C d := by
    intro x
    apply le_trans _ (ha x)
    apply card_le_card
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy.1
  have hist' : History C B S H := by
    refine ⟨fun p hp a b e => (mem_filter.mp hp).2 _ _ e.1 e.2.1 e.2.2,?_⟩
    intro p hp a ha' b hb' he
    have g := (mem_filter.mp (mem_filter.mp hp).1).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      fun x y xy hx hy => he _ _ ⟨xy,hx,hy⟩⟩
    intro z hz
    simp [flip,Equiv.swap_apply_of_ne_of_ne (show z ≠ a by rintro rfl; contradiction)
      (show z ≠ b by rintro rfl; contradiction),g z hz]
  let T (x : X) := S.filter fun p => ∃ z, A.Adj x z ∧ B.Adj x (p z)
  have e : (S.filter fun p => ¬ OK A B p).card * L ≤ H.card * (d*d*S.card) := by
    apply union_bound T
    · intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      obtain ⟨hf,hi⟩ := mem_filter.mp hp
      have g := (mem_filter.mp hf).2
      unfold OK at hn
      push Not at hn
      obtain ⟨x,y,hxy,he⟩ := hn
      by_cases hx : x ∈ H
      · rw [g x hx] at he
        exact ⟨x,hx,mem_filter.mpr ⟨hp,y,hxy,he⟩⟩
      have hy : y ∈ H := by by_contra hy; exact hi _ _ hxy hx hy he
      rw [g y hy] at he
      exact ⟨y,hy,mem_filter.mpr ⟨hp,x,hxy.symm,he.symm⟩⟩
    · intro x hx
      rw [mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right (d*S.card) (ha x))
      apply union_bound (fun z => S.filter fun p => p z ∈ B.neighborFinset x)
      · intro p hp
        obtain ⟨hp,z,hz,he⟩ := mem_filter.mp hp
        exact ⟨z,by rwa [SimpleGraph.mem_neighborFinset],mem_filter.mpr
          ⟨hp,by rwa [SimpleGraph.mem_neighborFinset]⟩⟩
      · intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        exact (target_bound hc hb hist' (show z ∉ H from fun he => h x hx z he hz)
          _ hl).trans (Nat.mul_le_mul_right _ (hb x))
  have sub : S.filter (OK A B) ⊆ clear H A B := fun p hp => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have a := Nat.add_le_add (Nat.mul_le_mul_right L (card_le_card sub)) e
  rw [← add_mul,card_filter_add_card_filter_not,← mul_assoc H.card] at a
  exact a


def edges (A : SimpleGraph X) := A.edgeFinset.card

lemma arcs_full (A : SimpleGraph X) : (arcs A ∅).card = 2 * edges A := by
  rw [edges,← A.sum_degrees_eq_twice_card_edges,
    card_eq_sum_card_fiberwise (s := arcs A ∅) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    simp [arcs] at hp
    rw [SimpleGraph.mem_neighborFinset,← hp.2]
    exact hp.1
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨(x,y),by simp [arcs,hy],rfl⟩

lemma arc_bounds (ha : Bounded A d) (H : Finset X) :
    (arcs A H).card ≤ 2*edges A ∧ 2*edges A ≤ Fintype.card X*d ∧
    2*edges A ≤ (arcs A H).card + 2*H.card*d := by
  have a : 2*edges A ≤ Fintype.card X*d := by
    rw [edges,← A.sum_degrees_eq_twice_card_edges]
    simpa using sum_le_sum (s := univ) (fun x _ => ha x)
  refine ⟨?_,a,?_⟩
  · rw [← arcs_full]
    apply card_le_card
    intro p hp
    simp [arcs] at hp ⊢
    exact hp.1
  let T := H.biUnion fun x => (A.neighborFinset x).image fun y => (x,y)
  have ht : T.card ≤ H.card*d := unions (U := H)
    (f := fun x => (A.neighborFinset x).image fun y => (x,y)) fun _ _ => card_image_le.trans (ha _)
  have sub : arcs A ∅ ⊆ arcs A H ∪ T ∪ T.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    have h : A.Adj x y := (mem_filter.mp hp).2.1
    by_cases hx : x ∈ H
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,mem_image.mpr ⟨y,by rwa [SimpleGraph.mem_neighborFinset],rfl⟩⟩))
    by_cases hy : y ∈ H
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_biUnion.mpr
        ⟨y,hy,mem_image.mpr ⟨x,by rw [SimpleGraph.mem_neighborFinset]; exact h.symm,rfl⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,hx,hy⟩))
  rw [← arcs_full]
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add le_rfl ht))
    (card_image_le.trans ht)).trans
  exact le_of_eq (by ring)

lemma exponents {a b u v N C D : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < C) (hd : 0 ≤ D) (hdc : D ≤ C)
    (hn : 8*C ≤ N) (ha : u ≤ a) (hb : v ≤ b) (ha' : a ≤ N*D) (hb' : b ≤ N*D)
    (ea : a ≤ u+2*C*D) (eb : b ≤ v+2*C*D) :
    a*b/(2*N^2) - 6*C*D^2/N ≤ u/2*(v/(N+2*C)^2) ∧
    u/2*(v/((N-C)^2-v)) ≤ a*b/(2*N^2) + 6*C*D^2/N := by
  have np : 0 < N := by linarith
  have ap := hu.trans ha
  have bp := hv.trans hb
  have ab : a*b ≤ N^2*D^2 := (mul_le_mul ha' hb' bp (by positivity)).trans_eq (by ring)
  have uv : u*v ≤ a*b := mul_le_mul ha hb hv ap
  have err : a*b-u*v ≤ 4*C*N*D^2 := by
    calc
      _ = (a-u)*b+u*(b-v) := by ring
      _ ≤ (2*C*D)*(N*D) + (N*D)*(2*C*D) := by
        gcongr <;> linarith
      _ = _ := by ring
  have lo : N^2/2 ≤ (N-C)^2-v := by nlinarith
  have lp : 0 < (N-C)^2-v := by nlinarith
  have up : (N+2*C)^2 - N^2 ≤ 5*C*N := by nlinarith
  have down : N^2 - ((N-C)^2-v) ≤ 3*C*N := by nlinarith
  constructor
  · have e : u*v*((N+2*C)^2-N^2) ≤ N^2*D^2*(5*C*N) :=
      mul_le_mul (uv.trans ab) up (by nlinarith) (by positivity)
    have f := mul_le_mul_of_nonneg_right err (sq_nonneg (N+2*C))
    have r := mul_le_mul_of_nonneg_left (show N^2 ≤ (N+2*C)^2 by nlinarith)
      (show 0 ≤ C*N*D^2 by positivity)
    field_simp
    linarith only [e,f,r,show 0 ≤ C*N^3*D^2 by positivity]
  · have e : a*b*(N^2-((N-C)^2-v)) ≤ N^2*D^2*(3*C*N) :=
      mul_le_mul ab down (by nlinarith) (by positivity)
    have r := mul_le_mul_of_nonneg_left lo (show 0 ≤ C*N*D^2 by positivity)
    field_simp
    linarith only [e,r,mul_le_mul_of_nonneg_right uv (sq_nonneg N),
      show 0 ≤ C*N^3*D^2 by positivity]


lemma assemble_probability {s t f r l m e z : ℝ}
    (hf : 0 < f) (hr : 0 ≤ r) (hre : r ≤ e) (he : e ≤ 1)
    (hl : z-e ≤ l) (hm : m ≤ z+e) (hs : f*exp (-m) ≤ s) (hu : s ≤ f*exp (-l))
    (ht : t ≤ s) (hc : s*(1-r) ≤ t) :
    t/f ≤ (1+2*e)*exp (-z) ∧ (1-2*e)*exp (-z) ≤ t/f := by
  have ep := hr.trans hre
  constructor
  · rw [div_le_iff₀ hf]
    have h := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le
      (show |e| ≤ 1 by rwa [abs_of_nonneg ep]))
    calc
      _ ≤ f * exp (e + -z) := (ht.trans hu).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hf.le)
      _ = exp e * (exp (-z)*f) := by rw [exp_add]; ring
      _ ≤ (1+2*e) * (exp (-z)*f) := by gcongr; nlinarith
      _ = _ := by ring
  · rw [le_div_iff₀ hf]
    have h : 1-2*e ≤ exp (-e)*(1-r) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith : 0 ≤ 1-r))
      nlinarith
    calc
      _ ≤ exp (-e)*(1-r)*exp (-z)*f := by gcongr
      _ = f*exp (-(z+e))*(1-r) := by rw [neg_add,exp_add]; ring
      _ ≤ f*exp (-m)*(1-r) := by gcongr; linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 1-r)).trans hc

def slack (h d : ℕ) := h+3+2*d*d+d
def error (N h d : ℕ) : ℝ := 12*(slack h d:ℝ)*d^2/N
def scale (N a b : ℕ) := exp (-(2*(a:ℝ)*b/N^2))

/-- Lemma 5.6 with a common degree cap d and h fixed vertices.
The relative error is at most 12 (h+3+2d²+d)d²/N. -/
theorem disjoint (ha : Bounded A d) (hb : Bounded B d)
    (hN : 8 * slack H.card d ≤ Fintype.card X)
    (he : error (Fintype.card X) H.card d ≤ 1) :
    let p := probability H A B
    let ε := error (Fintype.card X) H.card d
    let z := scale (Fintype.card X) (edges A) (edges B)
    p ≤ (1+ε)*z ∧ (Clean A H → (1-ε)*z ≤ p) := by
  let N := Fintype.card X
  let C := slack H.card d
  let L := N-C
  let M := N+2*C
  have hn : 8*C ≤ N := hN
  have hc : H.card+3+2*d*d+d = C := rfl
  have cp : 0 < C := by omega
  have np : 0 < N := by omega
  have lp : 0 < L := by unfold L; omega
  have mp : 0 < M := by unfold M; omega
  have ln : L+C = N := by unfold L; omega
  have hl : L+H.card+3+2*d*d ≤ N := by omega
  have hm : N*L + 2*d*d*M ≤ L*M := by
    have c1 : 2*d*d ≤ C := by omega
    have c2 : M ≤ 2*L := by unfold M; omega
    unfold M at *
    nlinarith only [Nat.mul_le_mul c1 c2]
  obtain ⟨a,b,c⟩ := arc_bounds ha H
  obtain ⟨a',b',c'⟩ := arc_bounds hb H
  have hr : (arcs B H).card < L^2 := by
    apply (a'.trans b').trans_lt
    change N*d < L^2
    have e : 2*d < L := by omega
    nlinarith [Nat.mul_le_mul_right d (show N ≤ 2*L by omega)]
  obtain ⟨j,k⟩ := bulk ha hb hl hm (Nat.mul_pos np lp) mp hr
  have hL : (L:ℝ) = (N:ℝ) - C := by rw [eq_sub_iff_add_eq]; exact_mod_cast ln
  have hM : (M:ℝ) = (N:ℝ) + 2*C := by unfold M; push_cast; rfl
  rw [hL] at j
  rw [hM] at k
  have dc : d ≤ C := by omega
  have hC : H.card ≤ C := by omega
  have e := exponents (N := N) (C := C) (D := d)
    (a := 2*(edges A:ℝ)) (b := 2*(edges B:ℝ))
    (u := (arcs A H).card) (v := (arcs B H).card)
    (by positivity) (by positivity) (by positivity) (by positivity) (by exact_mod_cast dc)
    (by exact_mod_cast hn) (by exact_mod_cast a) (by exact_mod_cast a')
    (by exact_mod_cast b) (by exact_mod_cast b')
    (by exact_mod_cast c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left 2 hC)) _))
    (by exact_mod_cast c'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left 2 hC)) _))
  have hf : (0:ℝ) < (fixed H).card := by
    exact_mod_cast card_pos.mpr (show (fixed H).Nonempty from
      ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩)
  have ee : error N H.card d = 2*(6*(C:ℝ)*d^2/N) := by unfold C error; ring
  have en : 6*(C:ℝ)*d^2/N ≤ 1 := by
    change error N H.card d ≤ 1 at he
    rw [ee] at he
    linarith
  have zz : scale N (edges A) (edges B) =
      exp (-(2*(edges A:ℝ)*(2*edges B)/(2*N^2))) := by unfold scale; congr 1; ring
  dsimp only
  change probability H A B ≤ (1+error N H.card d)*scale N (edges A) (edges B) ∧
    (Clean A H → (1-error N H.card d)*scale N (edges A) (edges B) ≤ probability H A B)
  rw [ee,zz]
  have sub : clear H A B ⊆ interior H A B := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,fun x y h _ _ => b x y h⟩
  have ht : ((clear H A B).card:ℝ) ≤ (interior H A B).card := by exact_mod_cast card_le_card sub
  constructor
  · apply (div_le_div_of_nonneg_right ht hf.le).trans
    exact (assemble_probability hf (r := 0) le_rfl (by positivity) en e.1 e.2 j k le_rfl
      (by simp)).1
  · intro h
    have r : (H.card:ℝ)*d^2/L ≤ 6*(C:ℝ)*d^2/N := by
      have hh : (H.card:ℝ) ≤ C := by exact_mod_cast hC
      have nn : (N:ℝ) ≤ 6*L := by exact_mod_cast (show N ≤ 6*L by omega)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hh nn (by positivity)
        (by positivity)) (sq_nonneg (d:ℝ))]
    have h' : ((interior H A B).card:ℝ)*L ≤ (clear H A B).card*(L:ℝ) +
        H.card*((d:ℝ)*d)*(interior H A B).card := by
      exact_mod_cast boundary ha hb h (L := L) (by omega)
    exact (assemble_probability hf (by positivity) r en e.1 e.2 j k ht
      (by field_simp; linarith)).2

end Avoid


section Classes
open Host Local
abbrev Class (d : X → ℕ) := GraphState ⊥ d

variable {d : X → ℕ} {H : Finset X} {K k : ℕ} {κ δ : ℝ}

def Change (G : Class d) (a b c e : X) (h : CanSwitch ⊥ G.val a b c e) : Class d :=
  ⟨sw G.val a b c e,fun v => (h.card_nbh v).trans (G.property.1 v),h.avoids G.property.2⟩

lemma balance (d : X → ℕ) (a b c e : X) :
    ∑ G : Class d, can ⊥ G.val a b c e = ∑ G : Class d, can ⊥ G.val a c b e := by
  let S (i j : X) := univ.filter fun G : Class d => CanSwitch ⊥ G.val a i j e
  have eq : (S b c).card = (S c b).card := by
    refine card_bij (fun G h => Change G a b c e (mem_filter.mp h).2) ?_ ?_ ?_
    · intro G h
      exact mem_filter.mpr ⟨mem_univ _,(show CanSwitch ⊥ G.val a b c e from
        (mem_filter.mp h).2).reverse G.property.2⟩
    · intro G h J j g
      have h1 : CanSwitch ⊥ G.val a b c e := (mem_filter.mp h).2
      have h2 : CanSwitch ⊥ J.val a b c e := (mem_filter.mp j).2
      apply Subtype.ext
      rw [← h1.sw_sw G.property.2,← h2.sw_sw J.property.2]
      exact congrArg (fun T : Class d => sw T.val a c b e) g
    · intro G h
      have h1 : CanSwitch ⊥ G.val a c b e := (mem_filter.mp h).2
      exact ⟨Change G _ _ _ _ h1,mem_filter.mpr ⟨mem_univ _,h1.reverse G.property.2⟩,
        Subtype.ext (h1.sw_sw G.property.2)⟩
  simpa [can,S] using congrArg (Nat.cast : ℕ → ℝ) eq

structure Regular (H : Finset X) (d : X → ℕ) (K k : ℕ) (κ δ : ℝ) : Prop where
  exists_graph : Nonempty (Class d)
  cap : ∀ v, d v ≤ K
  constant : ∀ x ∉ H, ∀ y ∉ H, d x = d y
  setting : Setting κ k ⊥ d
  one : 1 ≤ κ
  large : κ ≤ k
  positive : 0 < degSum d - 4*(3+κ)*(k:ℝ)^2
  small : (H.card:ℝ)^2*K^2 ≤ δ * (degSum d - 4*(3+κ)*(k:ℝ)^2)

lemma edge_rare (h : Regular H d K k κ δ) (x y : X) :
    uExp (fun G : Class d => adj G.val x y) * (degSum d - 4*(3+κ)*(k:ℝ)^2) ≤ (K:ℝ)^2 := by
  let L := degSum d - 4*(3+κ)*(k:ℝ)^2
  have low (G : Class d) : adj G.val x y * L ≤ ∑ z, ∑ w, can ⊥ G.val x y z w := by
    by_cases e : G.val.Adj x y
    · rw [adj_of e,one_mul]
      exact (sum_can h.one h.large h.setting G e).1
    · rw [adj_of_not e,zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => can_nonneg .. 
  have high (G : Class d) : ∑ z, ∑ w, can ⊥ G.val x z y w ≤ (K:ℝ)^2 := by
    apply le_trans (sum_le_sum fun z _ => sum_le_sum fun w _ => can_le G.val x z y w)
    simp only [← mul_sum,← sum_mul,sum_adj_univ,G.property.1,sq]
    exact_mod_cast Nat.mul_le_mul (h.cap x) (h.cap y)
  have e (a b : X) : ∑ G : Class d, ∑ z, ∑ w, can ⊥ G.val a b z w =
      ∑ z, ∑ w, ∑ G : Class d, can ⊥ G.val a b z w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have l := sum_le_sum (s := univ) fun G _ => low G
  rw [e] at l
  simp_rw [balance d x y] at l
  have hh := sum_le_sum (s := univ) fun G _ => high G
  rw [sum_comm] at hh
  have he : ∀ z, ∑ G : Class d, ∑ w, can ⊥ G.val x z y w =
      ∑ w, ∑ G : Class d, can ⊥ G.val x z y w := fun z => sum_comm
  simp_rw [he] at hh
  have le := l.trans hh
  have : Nonempty (Class d) := h.exists_graph
  rw [← sum_mul,sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Class d):ℝ)] at le
  rw [uExp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact le

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma clean_rare (h : Regular H d K k κ δ) :
    uExp (fun G : Class d => ind (¬ Clean G.val H)) ≤ δ := by
  have h1 := mono (f := fun G : Class d => ind (¬ Clean G.val H))
    (g := fun G => ∑ x ∈ H, ∑ y ∈ H, adj G.val x y) (fun G => by
      unfold ind
      split
      · rename_i hn
        unfold Clean at hn
        push Not at hn
        obtain ⟨x,hx,y,hy,e⟩ := hn
        rw [← adj_of e]
        exact (single_le_sum (f := fun y => adj G.val x y) (fun _ _ => adj_nonneg ..) hy).trans
          (single_le_sum (f := fun x => ∑ y ∈ H, adj G.val x y)
            (fun _ _ => sum_nonneg fun _ _ => adj_nonneg ..) hx)
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg ..)
  apply le_of_mul_le_mul_right _ h.positive
  apply (mul_le_mul_of_nonneg_right h1 h.positive.le).trans
  apply le_trans _ h.small
  rw [exp_sum]
  simp_rw [exp_sum,sum_mul]
  simpa only [sum_const,nsmul_eq_mul,sq,mul_assoc] using
    sum_le_sum (s := H) fun x _ => sum_le_sum (s := H) fun y _ => edge_rare h x y

end Classes


section Orbit
open Host Local
variable {d : X → ℕ} {H : Finset X} {K k : ℕ} {κ δ : ℝ}

lemma cap (h : Regular H d K k κ δ) (G : Class d) : Bounded G.val K := by
  intro x
  have e : G.val.neighborFinset x = nbh G.val x := by ext; simp
  rw [e,G.property.1]
  exact h.cap _

lemma size_eq (G : Class d) : edges G.val = (∑ x, d x)/2 := by
  have e (x) : G.val.degree x = d x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,← G.property.1]
    congr 1
    ext; simp
  have a := G.val.sum_degrees_eq_twice_card_edges
  simp_rw [e] at a
  rw [edges,a,Nat.mul_div_cancel_left _ (by decide)]

def rotate (h : Regular H d K k κ δ) (p : Perm X) (hp : Fixes H p) : Equiv.Perm (Class d) := by
  let u : Equiv.Perm (SimpleGraph X) :=
    ⟨fun T => T.comap p.symm,fun T => T.comap p,by intro T; ext; simp,by intro T; ext; simp⟩
  refine u.subtypeEquiv fun T => and_congr ?_ ?_
  · apply p.forall_congr
    intro x
    have hd : d x = d (p x) := by
      by_cases hx : x ∈ H
      · rw [hp x hx]
      exact h.constant _ hx _ (outside hp hx)
    have a : nbh (u T) (p x) = (nbh T x).map p.toEmbedding := by
      ext z
      obtain ⟨y,rfl⟩ := p.surjective z
      simp [u]
    rw [a,card_map,hd]
  · simp

def Invariant (H : Finset X) (ψ : Class d → ℝ) :=
  ∀ (G T : Class d) (p : Perm X), Fixes H p → T.val = G.val.comap p.symm → ψ G = ψ T

def compatible (A B : SimpleGraph X) := ∀ x y, A.Adj x y → ¬ B.Adj x y

lemma average (h : Regular H d K k κ δ) (B : SimpleGraph X)
    {ψ : Class d → ℝ} (hi : Invariant H ψ) :
    uExp (fun G => ind (compatible G.val B)*ψ G) =
    uExp (fun G => probability H G.val B * ψ G) := by
  have e (p) (hp : p ∈ fixed H) :
      ∑ G : Class d, ind (OK G.val B p)*ψ G =
        ∑ G : Class d, ind (compatible G.val B)*ψ G := by
    have f := (mem_filter.mp hp).2
    refine Fintype.sum_equiv (rotate h p f) _ _ fun G => ?_
    apply congrArg₂ (· * ·) _ (hi G _ p f rfl)
    apply congrArg ind
    apply propext
    refine p.forall_congr fun x => p.forall_congr fun y => ?_
    change (G.val.Adj x y → _) ↔ ((G.val.comap p.symm).Adj (p x) (p y) → _)
    simp
  have hf : (0:ℝ) < (fixed H).card := by
    exact_mod_cast card_pos.mpr (show (fixed H).Nonempty from
      ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩)
  unfold uExp
  congr 1
  have hh := sum_congr (s₂ := fixed H) rfl e
  rw [sum_comm,sum_const,nsmul_eq_mul] at hh
  have a (G : Class d) : ∑ p ∈ fixed H, ind (OK G.val B p)*ψ G =
      (fixed H).card * (probability H G.val B * ψ G) := by
    rw [← sum_mul,← mul_assoc,probability,mul_div_cancel₀ _ hf.ne']
    simp [ind,clear]
  simp_rw [a] at hh
  rw [← mul_sum] at hh
  exact (mul_left_cancel₀ hf.ne' hh).symm

structure Sparse (H : Finset X) (K : ℕ) (δ : ℝ) : Prop where
  enough : 8 * slack H.card K ≤ Fintype.card X
  tiny : error (Fintype.card X) H.card K ≤ δ
  small : δ ≤ 1/8
  nonneg : 0 ≤ δ

lemma comparison {D : ℕ} (h : Regular H d K k κ δ) (hK : K ≤ D) (sp : Sparse H D δ)
    {B : SimpleGraph X} (hb : Bounded B D) {ψ : Class d → ℝ} (hi : Invariant H ψ)
    (hψ : ∀ G, 0 ≤ ψ G) :
    0 < uExp (fun G : Class d => ind (compatible G.val B)) ∧
    uExp (fun G => ind (compatible G.val B)*ψ G) ≤ (1+6*δ)*uExp ψ *
      uExp (fun G : Class d => ind (compatible G.val B)) := by
  have : Nonempty (Class d) := h.exists_graph
  let z := scale (Fintype.card X) ((∑ x, d x)/2) (edges B)
  have zp : 0 < z := Real.exp_pos _
  have dp := sp.nonneg
  have ds := sp.small
  have bound (G : Class d) : probability H G.val B ≤ (1+δ)*z ∧
      (1-δ-ind (¬ Clean G.val H))*z ≤ probability H G.val B := by
    have a := disjoint (A := G.val) (fun x => (cap h G x).trans hK) hb sp.enough (sp.tiny.trans (by linarith))
    dsimp only at a
    rw [size_eq] at a
    refine ⟨a.1.trans (mul_le_mul_of_nonneg_right (by linarith [sp.tiny]) zp.le),?_⟩
    by_cases e : Clean G.val H
    · simp [ind,e]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith [sp.tiny]) zp.le) (a.2 e)
    · simp only [ind,ite_eq_left e]
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) zp.le).trans (by unfold probability; positivity)
  have lo : (1-2*δ)*z ≤ uExp (fun G : Class d => ind (compatible G.val B)) := by
    have e := average h B (ψ := fun _ => 1) (fun _ _ _ _ _ => rfl)
    simp only [mul_one] at e
    rw [e]
    apply le_trans _ (mono fun G => (bound G).2)
    simp_rw [mul_comm _ z]
    rw [avg_mul,avg_sub,constant]
    exact mul_le_mul_of_nonneg_left (by linarith [clean_rare h]) zp.le
  refine ⟨lt_of_lt_of_le (mul_pos (by linarith) zp) lo,?_⟩
  rw [average h B hi]
  have ep := avg_nonneg hψ
  apply (mono fun G => mul_le_mul_of_nonneg_right (bound G).1 (hψ G)).trans
  rw [avg_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (by positivity))
  calc
    _ = (1+δ)*(uExp ψ*z) := by ring
    _ ≤ ((1+6*δ)*(1-2*δ))*(uExp ψ*z) := by gcongr; nlinarith
    _ = _ := by ring

end Orbit


section Tuples
variable {I : Type} [Fintype I] {H : Finset X} {K k : ℕ} {κ δ : ℝ}
    {d : I → X → ℕ} {F : SimpleGraph X}

abbrev Product (d : I → X → ℕ) := ∀ i, Class (d i)

def Valid (F : SimpleGraph X) (J : Finset I) (x : Product d) :=
  (∀ i ∈ J, compatible (x i).val F) ∧
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → compatible (x i).val (x j).val

abbrev Tuples (d : I → X → ℕ) (F : SimpleGraph X) :=
  {x : Product d // Valid F univ x}

instance tuplesFinite (d : I → X → ℕ) (F : SimpleGraph X) : Fintype (Tuples d F) :=
  Fintype.ofFinite _

def block (F : SimpleGraph X) (x : Product d) (i : I) : SimpleGraph X where
  Adj a b := F.Adj a b ∨ ∃ j, j ≠ i ∧ (x j).val.Adj a b
  symm := ⟨fun _ _ h => h.elim (fun e => .inl e.symm)
    fun ⟨j,hj,e⟩ => .inr ⟨j,hj,e.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) fun ⟨_,_,e⟩ => e.ne rfl⟩

structure Setting (H : Finset X) (d : I → X → ℕ) (F : SimpleGraph X)
    (K k : ℕ) (κ δ : ℝ) : Prop where
  classes : ∀ i, Regular H (d i) K k κ δ
  fixed_cap : Bounded F K
  sparse : Sparse H (K+Fintype.card I*K) δ

lemma block_cap (h : Setting H d F K k κ δ) (x : Product d) (i : I) :
    Bounded (block F x i) (K+Fintype.card I*K) := by
  intro a
  let T (j : I) := (x j).val.neighborFinset a
  have sub : (block F x i).neighborFinset a ⊆ F.neighborFinset a ∪ univ.biUnion T := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    rcases hb with e|⟨j,_,e⟩
    · exact mem_union_left _ (by rwa [SimpleGraph.mem_neighborFinset])
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,by
        unfold T; rwa [SimpleGraph.mem_neighborFinset]⟩)
  have e := unions (U := univ) (f := T) (m := K) fun j _ => cap (h.classes j) _ a
  rw [card_univ] at e
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (h.fixed_cap _) e))

omit [Fintype I] in
lemma extend {i : I} {J : Finset I} {x : Product d} {y : Class (d i)}
    (hi : i ∉ J) (v : Valid F J x) (e : compatible y.val (block F x i)) :
    Valid F (insert i J) (Function.update x i y) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      exact fun a b h g => e a b h (.inl g)
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact v.1 _ hj
  · intro j hj l hl ne
    by_cases a : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact fun u w h g => e _ _ h (.inr ⟨_,ne.symm,g⟩)
    rw [Function.update_of_ne a]
    by_cases b : l = i
    · subst l
      rw [Function.update_self]
      exact fun u w h g => e _ _ g (.inr ⟨_,a,h⟩)
    rw [Function.update_of_ne b]
    exact v.2 _ ((mem_insert.mp hj).resolve_left a) _ ((mem_insert.mp hl).resolve_left b) ne

theorem tuples_exist (h : Setting H d F K k κ δ) : Nonempty (Tuples d F) := by
  suffices ∀ J : Finset I, ∃ x : Product d, Valid F J x by
    obtain ⟨x,hx⟩ := this univ
    exact ⟨x,hx⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨fun j => Classical.choice (h.classes j).exists_graph,by simp [Valid]⟩
  | @insert i J hi ih =>
    obtain ⟨x,hx⟩ := ih
    have a := (comparison (h.classes i) (Nat.le_add_right ..) h.sparse (block_cap h x i)
      (ψ := fun _ => 1) (fun _ _ _ _ _ => rfl) (fun _ => by norm_num)).1
    by_contra! bad
    have e (y : Class (d i)) : ¬ compatible y.val (block F x i) :=
      fun g => bad (Function.update x i y) (extend hi hx g)
    simp [ind,e,uExp] at a

lemma update_valid (i : I) (x : Product d) (y : Class (d i)) :
    Valid F univ (Function.update x i y) ↔
      Valid F (univ.erase i) x ∧ compatible y.val (block F x i) := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j hj
      simpa only [Function.update_of_ne (mem_erase.mp hj).1] using h.1 j (mem_univ _)
    · intro j hj l hl ne
      simpa only [Function.update_of_ne (mem_erase.mp hj).1,
        Function.update_of_ne (mem_erase.mp hl).1] using h.2 j (mem_univ _) l (mem_univ _) ne
    · intro a b e g
      rcases g with g|⟨j,hj,g⟩
      · have c := h.1 i (mem_univ _)
        rw [Function.update_self] at c
        exact c _ _ e g
      have c := h.2 i (mem_univ _) j (mem_univ _) hj.symm
      rw [Function.update_self,Function.update_of_ne hj] at c
      exact c _ _ e g
  · rintro ⟨v,e⟩
    simpa only [insert_erase (mem_univ i)] using extend (notMem_erase _ _) v e

lemma resample (i : I) (φ : Product d → ℝ) :
    uExp φ = uExp (fun x : Product d => uExp (fun y : Class (d i) =>
      φ (Function.update x i y))) := by
  by_cases ne : Nonempty (Class (d i))
  · let e : Product d × Class (d i) → Product d × Class (d i) :=
      fun p => (Function.update p.1 i p.2,p.1 i)
    have inv : Function.Involutive e := by
      intro p
      simp [e]
    have a := Equiv.sum_comp (inv.toPerm) (fun z => φ z.1)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at a
    unfold uExp
    rw [← sum_div]
    change (∑ x, ∑ y : Class (d i), φ (Function.update x i y)) = _ at a
    rw [a]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    field_simp
  · have : IsEmpty (Product d) := ⟨fun x => ne ⟨x i⟩⟩
    simp [uExp]

lemma restricted (φ : Product d → ℝ) :
    uExp (fun x => ind (Valid F univ x)*φ x) =
      (Fintype.card (Tuples d F):ℝ)/Fintype.card (Product d) *
        uExp (fun t : Tuples d F => φ t.val) := by
  have a : ∑ x : Product d, ind (Valid F univ x)*φ x =
      ∑ t : Tuples d F, φ t.val := by
    simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter]
    exact (sum_subtype _ (fun _ => by simp) _)
  rw [uExp,a,uExp]
  by_cases h : Nonempty (Tuples d F)
  · have : Nonempty (Product d) := h.map Subtype.val
    field_simp
  · have : IsEmpty (Tuples d F) := not_nonempty_iff.mp h
    simp

lemma avg_right {Y : Type} [Fintype Y] (φ : Y → ℝ) (a : ℝ) :
    uExp (fun y => φ y * a) = uExp φ * a := by rw [uExp,← sum_mul,uExp,div_mul_eq_mul_div]

theorem transfer (h : Setting H d F K k κ δ) (i : I)
    {ψ : Class (d i) → ℝ} (hi : Invariant H ψ) (hp : ∀ G, 0 ≤ ψ G)
    {φ : Product d → ℝ} (hf : ∀ x, 0 ≤ φ x)
    (hu : ∀ x y, φ (Function.update x i y) = φ x) :
    uExp (fun t : Tuples d F => ψ (t.val i) * φ t.val) ≤
      (1+6*δ)*uExp ψ*uExp (fun t : Tuples d F => φ t.val) := by
  have : Nonempty (Tuples d F) := tuples_exist h
  have : Nonempty (Product d) := Nonempty.map (fun x : Tuples d F => x.val) inferInstance
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card (Tuples d F):ℝ) /
    Fintype.card (Product d) by positivity)
  rw [mul_left_comm _ ((1+6*δ)*_),← restricted (F := F) (fun x => ψ (x i) * φ x),
    ← restricted (F := F) φ,resample i,resample i (fun x => ind (Valid F univ x)*φ x),← avg_mul]
  apply mono
  intro x
  simp_rw [update_valid,Function.update_self,hu]
  by_cases a : Valid F (univ.erase i) x
  · simp only [and_iff_right a,← mul_assoc]
    have q := (comparison (h.classes i) (Nat.le_add_right ..) h.sparse (block_cap h x i) hi hp).2
    have r := mul_le_mul_of_nonneg_right q (hf x)
    rw [avg_right,avg_right (fun y : Class (d i) => ind (compatible y.val (block F x i)))]
    exact le_trans r (le_of_eq (by ring))
  · simp [a,ind,uExp]

lemma single (h : Setting H d F K k κ δ) (i : I)
    {ψ : Class (d i) → ℝ} (hi : Invariant H ψ) (hp : ∀ G, 0 ≤ ψ G) :
    uExp (fun t : Tuples d F => ψ (t.val i)) ≤ (1+6*δ)*uExp ψ := by
  have : Nonempty (Tuples d F) := tuples_exist h
  simpa only [mul_one,constant] using transfer h i hi hp (φ := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ => rfl)

lemma centered {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → ℝ) :
    uExp (fun y => (f y-1)^2) = uExp (fun y => f y^2) - 2*uExp f + 1 := by
  simp_rw [sub_sq,one_pow,mul_one]
  rw [avg_add,avg_sub,avg_mul,constant]

lemma with_weight (h : Setting H d F K k κ δ) (i : I)
    {ψ : Class (d i) → ℝ} (hi : Invariant H ψ) (hp : PaletteMoments ψ δ)
    {φ : Product d → ℝ} (hf : ∀ x, 0 ≤ φ x)
    (hu : ∀ x y, φ (Function.update x i y) = φ x) :
    uExp (fun t : Tuples d F => (ψ (t.val i)-1)^2 * φ t.val) ≤
      2*δ*uExp (fun t : Tuples d F => φ t.val) := by
  have : Nonempty (Class (d i)) := (h.classes i).exists_graph
  apply (transfer h i (ψ := fun x => (ψ x-1)^2)
    (fun G T p e a => by dsimp only; rw [hi G T p e a]) (fun _ => sq_nonneg _) hf hu).trans
  apply mul_le_mul_of_nonneg_right _ (avg_nonneg fun t : Tuples d F => hf t.val)
  rw [centered,hp.mean]
  have dp := h.sparse.nonneg
  have ds := h.sparse.small
  apply le_trans (b := (1+6*δ)*δ)
  · exact mul_le_mul_of_nonneg_left (by linarith [hp.second]) (by positivity)
  nlinarith

theorem deviation (h : Setting H d F K k κ δ) (i : I)
    {ψ : Class (d i) → ℝ} (hi : Invariant H ψ) (hp : PaletteMoments ψ δ) :
    uExp (fun t : Tuples d F => (ψ (t.val i)-1)^2) ≤ 2*δ := by
  have : Nonempty (Tuples d F) := tuples_exist h
  simpa only [mul_one,constant] using with_weight h i hi hp (φ := fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ => rfl)

theorem in_probability (h : Setting H d F K k κ δ) (i : I)
    {ψ : Class (d i) → ℝ} (hi : Invariant H ψ) (hp : PaletteMoments ψ δ)
    {ε : ℝ} (he : 0 < ε) :
    uProb (fun t : Tuples d F => ε ≤ |ψ (t.val i)-1|) ≤ 2*δ/ε^2 := by
  have ht : 0 < ε^2 := by positivity
  apply le_trans _ (div_le_div_of_nonneg_right (deviation h i hi hp) ht.le)
  apply le_trans _ (markov (fun t : Tuples d F => sq_nonneg (ψ (t.val i)-1)) ht)
  apply mono
  intro t
  split
  · rename_i e
    have a := pow_le_pow_left₀ he.le e 2
    rw [sq_abs] at a
    rw [ite_eq_left a]
  · split <;> norm_num

lemma moments_of_deviation {Y : Type} [Fintype Y] [Nonempty Y] {f : Y → ℝ} {t : ℝ}
    (ht : 0 < t) (hs : t ≤ 1) (a : uExp (fun y => (f y-1)^2) ≤ 16*t^2) :
    TupleMoments f (36*t) := by
  have b := mono (f := fun y => 2*t*(f y-1))
    (g := fun y => (f y-1)^2 + t^2) (fun y => by nlinarith [sq_nonneg (f y-1-t)])
  have c := mono (f := fun y => 2*t*(1-f y))
    (g := fun y => (f y-1)^2 + t^2) (fun y => by nlinarith [sq_nonneg (f y-1+t)])
  rw [avg_mul,avg_sub,constant,avg_add,constant] at b c
  have h1 : uExp f - 1 ≤ 9*t := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith
  have h2 : 1 - uExp f ≤ 9*t := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith
  have nn := avg_nonneg fun y => sq_nonneg (f y-1)
  rw [centered] at a nn
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem proposition57 {t : ℝ} (ht : 0 < t) (h : Setting H d F K k κ (t^2))
    {i j : I} (hne : i ≠ j) {ψ : Class (d i) → ℝ} {χ : Class (d j) → ℝ}
    (hi : Invariant H ψ) (hp : PaletteMoments ψ (t^2))
    (hj : Invariant H χ) (hq : PaletteMoments χ (t^2)) :
    TupleMoments (fun a : Tuples d F => ψ (a.val i) * χ (a.val j)) (36*t) := by
  have : Nonempty (Tuples d F) := tuples_exist h
  have hs := h.sparse.small
  have e : uExp (fun a : Tuples d F => χ (a.val j)^2) ≤ 3 := by
    apply (single h j (ψ := fun x => χ x^2)
      (fun G T p e a => by dsimp only; rw [hj G T p e a]) (fun _ => sq_nonneg _)).trans
    apply le_trans (mul_le_mul_of_nonneg_left hq.second (by positivity : 0 ≤ 1+6*t^2))
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  have l := with_weight h i hi hp (φ := fun x => χ (x j)^2) (fun _ => sq_nonneg _)
    (fun _ _ => by rw [Function.update_of_ne hne.symm])
  apply moments_of_deviation ht (by nlinarith)
  apply le_trans (mono (g := fun a : Tuples d F =>
      2*((ψ (a.val i)-1)^2 * χ (a.val j)^2) + 2*(χ (a.val j)-1)^2)
    (fun a => by nlinarith only [sq_nonneg ((ψ (a.val i)-1)*χ (a.val j) - (χ (a.val j)-1))]))
  rw [avg_add,avg_mul,avg_mul]
  nlinarith only [l,deviation h j hj hq,mul_le_mul_of_nonneg_left e (sq_nonneg t)]

end Tuples


section LargeOrder

lemma sparse_by_size {H : Finset X} {d k : ℕ} {δ : ℝ} (hk : 10 ≤ k)
    (hn : k^100 ≤ Fintype.card X) (hh : H.card ≤ k^3) (hd : d ≤ k^3)
    (hδ : 1/(k:ℝ) ≤ δ) (he : δ ≤ 1/8) : Sparse H d δ := by
  have a : k^3 ≤ k^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : 100*k^13 ≤ Fintype.card X := by
    apply le_trans _ hn
    calc
      _ ≤ k^2*k^13 := Nat.mul_le_mul_right _ ((by decide : 100 ≤ 10^2).trans
        (Nat.pow_le_pow_left hk 2))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have l : slack H.card d ≤ 5*k^6 := by
    have p := Nat.mul_le_mul hd hd
    have q := Nat.pow_le_pow_left hk 6
    unfold slack
    nlinarith
  have l' : k^6 ≤ k^13 := Nat.pow_le_pow_right (by omega) (by decide)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have np : 0 < (Fintype.card X:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < k^100) hn
  refine ⟨by omega,?_,he,(by positivity : 0 ≤ 1/(k:ℝ)).trans hδ⟩
  apply le_trans _ hδ
  rw [error,div_le_div_iff₀ np kp,one_mul]
  calc
    _ ≤ 12*(5*(k:ℝ)^6)*((k:ℝ)^3)^2*k := by
      have e : (slack H.card d:ℝ) ≤ 5*(k:ℝ)^6 := by exact_mod_cast l
      have f : (d:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hd
      gcongr
    _ = 60*(k:ℝ)^13 := by ring
    _ ≤ _ := by exact_mod_cast (show 60*k^13 ≤ Fintype.card X by omega)

/-- Uniform version of Lemma 5.6. The larger envelope k³ covers any fixed constants
in the bounds on the degree and exceptional set once k is large enough. -/
theorem disjoint_uniform {A B : SimpleGraph X} {H : Finset X} {d k : ℕ}
    (ha : Bounded A d) (hb : Bounded B d) (hk : 10 ≤ k)
    (hn : k^100 ≤ Fintype.card X) (hh : H.card ≤ k^3) (hd : d ≤ k^3) :
    let z := scale (Fintype.card X) (edges A) (edges B)
    probability H A B ≤ (1+1/(k:ℝ))*z ∧
      (Clean A H → (1-1/(k:ℝ))*z ≤ probability H A B) := by
  have kp : (10:ℝ) ≤ k := by exact_mod_cast hk
  have h := sparse_by_size hk hn hh hd (δ := 1/(k:ℝ)) le_rfl
    (by rw [div_le_iff₀ (by linarith)]; linarith)
  have b := disjoint ha hb h.enough (h.tiny.trans (h.small.trans (by norm_num)))
  have p : 0 ≤ scale (Fintype.card X) (edges A) (edges B) := (Real.exp_pos _).le
  exact ⟨b.1.trans (mul_le_mul_of_nonneg_right (add_le_add_right h.tiny _) p),
    fun e => le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h.tiny _) p) (b.2 e)⟩

theorem setting_of_size {I : Type} [Fintype I] {d : I → X → ℕ} {H : Finset X}
    {F : SimpleGraph X} {k K : ℕ} {κ δ : ℝ} (hk : 10 ≤ k)
    (hn : k^100 ≤ Fintype.card X) (hh : H.card ≤ k^3)
    (hd : K+Fintype.card I*K ≤ k^3) (hκ : 1 ≤ κ) (hc : κ+2 ≤ k)
    (hδ : 1/(k:ℝ) ≤ δ) (he : δ ≤ 1/8) (hf : Bounded F K)
    (ne : ∀ i, Nonempty (Class (d i))) (cap' : ∀ i v, d i v ≤ K)
    (near : ∀ i v, |(d i v:ℝ)-k| ≤ κ)
    (flat : ∀ i, ∀ x ∉ H, ∀ y ∉ H, d i x = d i y) :
    Setting H d F K k κ δ := by
  have kp : (10:ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by linarith
  have np : 0 < (Fintype.card X:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < k^100) hn
  have e : (k:ℝ)^100 ≤ Fintype.card X := by exact_mod_cast hn
  refine ⟨fun i => ?_,hf,sparse_by_size hk hn hh hd hδ he⟩
  have lb : (Fintype.card X:ℝ)*2 ≤ Local.degSum (d i) := by
    have a (x) : (2:ℝ) ≤ d i x := by linarith [(abs_le.mp (near i x)).1]
    simpa only [Local.degSum,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => a x)
  have loss : 4*(3+κ)*(k:ℝ)^2 ≤ Fintype.card X := by
    calc
      _ ≤ 10*k*(k:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (k:ℝ)^4 := by nlinarith only [mul_le_mul_of_nonneg_right kp (show 0 ≤ (k:ℝ)^3 by positivity)]
      _ ≤ _ := (pow_le_pow_right₀ k1 (by decide : 4 ≤ 100)).trans e
  have low : (Fintype.card X:ℝ) ≤ Local.degSum (d i) - 4*(3+κ)*(k:ℝ)^2 := by linarith
  refine ⟨ne i,cap' i,flat i,⟨?_,near i⟩,hκ,by linarith,np.trans_le low,?_⟩
  · intro v
    simp [Local.forbDeg]
    exact mul_nonneg (by linarith) (by positivity)
  · apply le_trans _ (mul_le_mul hδ low np.le (by linarith [(by positivity : 0 ≤ 1/(k:ℝ))]))
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith)]
    have a : (H.card:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast hh
    have b : (K:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast (show K ≤ k^3 by omega)
    calc
      _ ≤ ((k:ℝ)^3)^2*((k:ℝ)^3)^2*k := by gcongr
      _ = (k:ℝ)^13 := by ring
      _ ≤ _ := (pow_le_pow_right₀ k1 (by decide : 13 ≤ 100)).trans e

end LargeOrder

section PaletteInput
variable {J : Type} [Fintype J] {d : X → ℕ} {H : Finset X} {P : X → Finset J}

def paletteValue (d : X → ℕ) (P : X → Finset J) (T : Class d) :=
  (Palette.col P T.val : ℝ) / Palette.meanCol P

theorem palette_invariant (h : Palette.exceptional P ⊆ H) :
    Invariant H (paletteValue d P) := by
  intro G T p hp e
  have pal (v : X) : P (p v) = P v := by
    have a (x : X) (hx : x ∉ H) : P x = univ := by
      by_contra ne
      exact hx (h (mem_filter.mpr ⟨mem_univ _,ne⟩))
    by_cases hv : v ∈ H
    · rw [hp _ hv]
    rw [a v hv,a _ (outside hp hv)]
  let u : Equiv.Perm (SimpleGraph X) :=
    ⟨fun T => T.comap p.symm,fun T => T.comap p,by intro T; ext; simp,by intro T; ext; simp⟩
  have adj (A : SimpleGraph X) (v w) : (u A).Adj (p v) (p w) ↔ A.Adj v w := by
    change A.Adj (p.symm _) (p.symm _) ↔ _
    simp
  unfold paletteValue
  rw [e]
  apply congrArg (fun z : ℕ => (z:ℝ)/Palette.meanCol P)
  apply Nat.card_congr
  refine ((Equiv.refl J).arrowCongr u).subtypeEquiv fun M => ?_
  change Palette.IsColouring P G.val M ↔ Palette.IsColouring P (u G.val) (fun j => u (M j))
  unfold Palette.IsColouring
  refine and_congr (p.forall_congr fun v => p.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun j => forall_congr' fun l =>
      p.forall_congr fun v => p.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun j => p.forall_congr fun v => p.forall_congr fun w => ?_)
      (forall_congr' fun j => p.forall_congr fun v => ?_)))
  · simp only [adj]
  · simp only [adj]
  · simp only [adj,pal]
  · rw [pal]
    exact imp_congr_right fun _ => p.existsUnique_congr fun w => (adj _ v w).symm

omit [Fintype J] in
theorem palette_input {δ : ℝ} (hd : ∀ v, d v = (P v).card)
    (hp : 0 < Palette.meanCol P) (hr : Palette.ratio P ≤ 1+δ) :
    PaletteMoments (paletteValue d P) δ := by
  let e : Class d ≃ Palette.Graph P :=
    (Equiv.refl _).subtypeEquiv fun T => by
      have a (v) : Host.nbh T v = T.neighborFinset v := by ext; simp
      simp only [Equiv.refl_apply,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
        a,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.bot_adj,not_false_eq_true,
        implies_true,and_true,hd]
  have avg (φ : Palette.Graph P → ℝ) : uExp (fun x => φ (e x)) = uExp φ := by
    rw [uExp,uExp,Equiv.sum_comp,Fintype.card_congr e]
  refine ⟨fun _ => div_nonneg (by positivity) hp.le,?_,?_⟩
  · rw [show uExp (paletteValue d P) = _ from
      avg (fun x => (Palette.col P x.val:ℝ)/Palette.meanCol P)]
    rw [uExp,← sum_div,div_right_comm]
    exact div_self hp.ne'
  · apply le_trans _ hr
    apply le_of_eq
    apply (avg (fun x => ((Palette.col P x.val:ℝ)/Palette.meanCol P)^2)).trans
    simp_rw [div_pow]
    rw [uExp,← sum_div,div_right_comm]
    rfl

end PaletteInput

end StsV4.Colour.Disjoint
end
end
