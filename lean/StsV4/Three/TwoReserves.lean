module

public import StsV4.Three.Reduction
public import StsV4.Colour.Palette

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, v5.0.
-/

@[expose] public section
noncomputable section
namespace StsV4.Three.TwoReserves
open Finset Prob.Finite
open scoped Classical

open Exchangeable Reduction

/-! A stage exposes one additional reserve point at a time. The last group S stays fixed.
For non-S vertices the number of holes within the complement equals the number into S. -/
variable {n : ℕ}
abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
variable {S R : Finset (Fin n)} {B C : Blocks n} {x y z : Fin n}

def holes (B : Blocks n) (x : Fin n) := (leaveGraph B).neighborFinset x
@[simp] lemma mem_holes : y ∈ holes B x ↔ (leaveGraph B).Adj x y :=
  SimpleGraph.mem_neighborFinset .. 

def Big (R b : Finset (Fin n)) : Prop := ∃ u ∈ b, u ∈ R ∧ ∃ v ∈ b, v ∈ R ∧ u ≠ v
def hit (R : Finset (Fin n)) (B : Blocks n) (x : Fin n) :=
  ∃ b ∈ B, Big R b ∧ x ∈ b

structure Nice (R : Finset (Fin n)) (B : Blocks n) : Prop where
  cover : ∀ u ∈ R, ∀ v ∈ R, ¬ (leaveGraph B).Adj u v
  thin : ∀ b ∈ B, ¬ b ⊆ R
  uniq : ∀ z ∉ R, ∀ b ∈ B, ∀ c ∈ B, Big R b → Big R c → z ∈ b → z ∈ c → b = c

structure Stage (S R : Finset (Fin n)) (B : Blocks n) : Prop where
  pack : IsPacking B
  nice : Nice R B
  special : ∀ b ∈ B, ∀ s ∈ S, s ∈ b → Big R b
  full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (leaveGraph B).Adj u v
  balance : ∀ v ∉ S, (holes B v).card = 2*(holes B v ∩ S).card

lemma big_pair (e : R.powersetCard 2) {b} (h : e.val ⊆ b) : Big R b := by
  obtain ⟨u,v,ne,he⟩ := card_eq_two.mp (pair_card e)
  have hu : u ∈ e.val := by simp [he]
  have hv : v ∈ e.val := by simp [he]
  exact ⟨u,h hu,pair_subset e hu,v,h hv,pair_subset e hv,ne⟩

lemma big_iff (e : R.powersetCard 2) {τ : ReservePattern R} :
    Big R (patternBlock τ e) := big_pair e (subset_insert ..)

lemma big_block {τ : ReservePattern R} (p : IsPacking B) (h : Realizes τ B)
    {b} (hb : b ∈ B) (g : Big R b) : ∃ e, b = patternBlock τ e := by
  obtain ⟨u,hu,ur,v,hv,vr,ne⟩ := g
  exact ⟨mkPair ur vr ne,p.eq_of_mem hb (h _) ne hu hv
    ((mem_patternBlock_reserve ur).mpr (mem_insert_self ..))
    ((mem_patternBlock_reserve vr).mpr (mem_insert_of_mem (mem_singleton_self _)))⟩

lemma nice_of_good (p : IsPacking B) (g : Good R B) : Nice R B := by
  refine ⟨?_,fun _ hb h => g.notMem p (mem_powersetCard.mpr ⟨h,p.1 _ hb⟩) hb,?_⟩
  · rintro u hu v hv h
    obtain ⟨τ,ht⟩ := g
    exact h.2 _ (ht (mkPair hu hv h.1)) ⟨(mem_patternBlock_reserve hu).mpr (mem_insert_self ..),
      (mem_patternBlock_reserve hv).mpr (mem_insert_of_mem (mem_singleton_self _))⟩
  · intro z hz b hb c hc gb gc zb zc
    obtain ⟨τ,ht⟩ := g
    obtain ⟨e,rfl⟩ := big_block p ht hb gb
    obtain ⟨f,rfl⟩ := big_block p ht hc gc
    have a := (mem_patternBlock_outside (v := ⟨z,hz⟩)).mp zb
    have d := (mem_patternBlock_outside (v := ⟨z,hz⟩)).mp zc
    rw [τ.injective (a.symm.trans d)]

lemma covered (p : IsPacking B) (ne : x ≠ y) (h : ¬ (leaveGraph B).Adj x y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ ({x,y,z} : Finset _) ∈ B := by
  rw [leaveGraph_adj] at h
  push Not at h
  obtain ⟨b,hb,hx,hy⟩ := h ne
  obtain ⟨z,a,c,rfl⟩ := exists_third (p.1 b hb) ne hx hy
  exact ⟨z,a,c,hb⟩

lemma good_of_nice (p : IsPacking B) (h : Nice R B) : Good R B := by
  have e (q : R.powersetCard 2) : ∃ z : Outside R, insert z.val q.val ∈ B := by
    obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp (pair_card q)
    have hu := pair_subset q (show u ∈ q.val by simp [eq])
    have hv := pair_subset q (show v ∈ q.val by simp [eq])
    obtain ⟨z,_,_,hb⟩ := covered p ne (h.cover _ hu _ hv)
    have hz : z ∉ R := fun g => h.thin _ hb (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl <;> assumption)
    refine ⟨⟨z,hz⟩,?_⟩
    rw [eq]
    rw [show insert (⟨z,hz⟩ : Outside R).val {u,v} = ({u,v,z} : Finset _) by ext; simp; tauto]
    exact hb
  choose t ht using e
  have inj : Function.Injective t := by
    intro a b g
    have eq := h.uniq _ (t a).property _ (ht a) _ (ht b)
      (big_pair a (subset_insert ..)) (big_pair b (subset_insert ..))
      (mem_insert_self ..) (by rw [g]; exact mem_insert_self ..)
    rw [g] at eq
    have e' := congrArg (fun U : Finset (Fin n) => U.erase (t b).val) eq
    apply Subtype.ext
    simpa only [erase_insert (show (t b).val ∉ a.val from fun u => (t b).property (pair_subset a u)),
      erase_insert (show (t b).val ∉ b.val from fun u => (t b).property (pair_subset b u))] using e'
  exact ⟨⟨t,inj⟩,ht⟩

lemma Stage.bound (h : Stage S R B) (v : Fin n) (hv : v ∉ S) :
    (holes B v).card ≤ 2*S.card := by
  rw [h.balance v hv]
  exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)

lemma Stage.at_root (h : Stage S R B) (hs : S ⊆ R) (hx : x ∉ R) (safe : ¬hit R B x) :
    S ⊆ holes B x ∧ (holes B x \ S).card = S.card := by
  have sub : S ⊆ holes B x := by
    intro s a
    rw [mem_holes]
    exact ⟨fun e => hx (e.symm ▸ hs a),fun b hb g =>
      safe ⟨b,hb,h.special b hb s a g.2,g.1⟩⟩
  have e := h.balance x (fun z => hx (hs z))
  rw [inter_eq_right.mpr sub] at e
  exact ⟨sub,by rw [card_sdiff_of_subset sub,e]; omega⟩

abbrev Label (S : Finset (Fin n)) (B : Blocks n) (x : Fin n) :=
  ↥S ≃ ↥(holes B x \ S : Finset _)

def star (l : Label S B x) : Blocks n :=
  univ.image fun s : S => ({x,s.val,(l s).val} : Finset _)

def drop (S : Finset (Fin n)) (C : Blocks n) (x : Fin n) :=
  C.filter fun b => x ∉ b ∨ Disjoint b S

lemma label_hole (l : Label S B x) (s : S) :
    (leaveGraph B).Adj x (l s).val ∧ (l s).val ∉ S :=
  ⟨mem_holes.mp (mem_sdiff.mp (l s).property).1,(mem_sdiff.mp (l s).property).2⟩

lemma label_ne (l : Label S B x) (s t : S) : s.val ≠ (l t).val :=
  fun e => (label_hole l t).2 (e ▸ s.property)

lemma mem_star {b} {l : Label S B x} :
    b ∈ star l ↔ ∃ s : S, b = {x,s.val,(l s).val} := by
  simp [star,eq_comm]

lemma star_drop (l : Label S B x) (h : ∀ b ∈ B, x ∈ b → Disjoint b S) :
    drop S (B ∪ star l) x = B := by
  ext b
  rw [drop,mem_filter,mem_union,mem_star]
  constructor
  · rintro ⟨a|⟨s,rfl⟩,g⟩
    · exact a
    exact False.elim (disjoint_left.mp (g.resolve_left (not_not.mpr (mem_insert_self ..)))
      (show s.val ∈ ({x,s.val,(l s).val} : Finset _) by simp) s.property)
  · exact fun hb => ⟨.inl hb,or_iff_not_imp_left.mpr fun g => h _ hb (not_not.mp g)⟩


lemma mono_hole (h : B ⊆ C) (e : (leaveGraph C).Adj x y) : (leaveGraph B).Adj x y :=
  ⟨e.1,fun b hb => e.2 b (h hb)⟩

lemma cover_pair {b} (h : b ∈ C) (a : x ∈ b) (d : y ∈ b) : ¬ (leaveGraph C).Adj x y :=
  fun e => e.2 _ h ⟨a,d⟩

lemma star_edge (l : Label S B x) (s : S) :
    ({x,s.val,(l s).val} : Finset _) ∈ B ∪ star l :=
  mem_union_right _ (mem_star.mpr ⟨s,rfl⟩)

lemma label_mem (l : Label S B x) (s : S) (hx : x ∉ S) (t : S) :
    t.val ∈ ({x,s.val,(l s).val} : Finset _) ↔ t = s := by
  simp only [mem_insert,mem_singleton,label_ne,or_false,
    show t.val ≠ x from fun e => hx (e ▸ t.property),false_or,Subtype.ext_iff]

lemma star_full (l : Label S B x) (v : Fin n) : ¬ (leaveGraph (B ∪ star l)).Adj x v := by
  intro e
  have a := mem_holes.mpr (mono_hole subset_union_left e)
  by_cases hv : v ∈ S
  · exact cover_pair (star_edge l ⟨v,hv⟩) (by simp) (by simp) e
  obtain ⟨s,hs⟩ := l.surjective ⟨v,mem_sdiff.mpr ⟨a,hv⟩⟩
  exact cover_pair (star_edge l s) (by simp) (by rw [hs]; simp) e

def Legal (l : Label S B x) : Prop :=
  ∀ s, (leaveGraph B).Adj x s.val ∧ (leaveGraph B).Adj s.val (l s).val

lemma star_pack (p : IsPacking B) (l : Label S B x) (ok : Legal l) :
    IsPacking (B ∪ star l) := by
  have away (s : S) (b) (hb : b ∈ B) (a c : Fin n) (ne : a ≠ c)
      (ha : a ∈ b) (hc : c ∈ b) (u : a ∈ ({x,s.val,(l s).val} : Finset _))
      (v : c ∈ ({x,s.val,(l s).val} : Finset _)) : False := by
    have e := (ok s).1.2 b hb
    have f := (ok s).2.2 b hb
    have g := (label_hole l s).1.2 b hb
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;> tauto
  refine ⟨?_,?_⟩
  · intro b hb
    rcases mem_union.mp hb with h|h
    · exact p.1 _ h
    obtain ⟨s,rfl⟩ := mem_star.mp h
    exact card_triple (ok s).1.ne (label_hole l s).1.ne (label_ne l s s)
  intro a c ne b hb b' hb' ha hc ha' hc'
  rcases mem_union.mp hb with h|h <;> rcases mem_union.mp hb' with g|g
  · exact p.eq_of_mem h g ne ha hc ha' hc'
  · obtain ⟨s,rfl⟩ := mem_star.mp g
    exact (away s _ h _ _ ne ha hc ha' hc').elim
  · obtain ⟨s,rfl⟩ := mem_star.mp h
    exact (away s _ g _ _ ne ha' hc' ha hc).elim
  · obtain ⟨s,rfl⟩ := mem_star.mp h
    obtain ⟨t,rfl⟩ := mem_star.mp g
    have same (u) (hu : u ≠ x) (hs : u ∈ ({x,s.val,(l s).val} : Finset _))
        (ht : u ∈ ({x,t.val,(l t).val} : Finset _)) : s = t := by
      simp only [mem_insert,mem_singleton,hu,false_or] at hs ht
      rcases hs with h|h <;> rcases ht with g|g
      · exact Subtype.ext (h.symm.trans g)
      · exact (label_ne l s t (h.symm.trans g)).elim
      · exact (label_ne l t s (g.symm.trans h)).elim
      · exact l.injective (Subtype.ext (h.symm.trans g))
    have st : s = t := by
      by_cases e : a = x
      · exact same c (fun h => ne (e.trans h.symm)) hc hc'
      exact same a e ha ha'
    rw [st]

lemma star_balance (l : Label S B x) (hx : x ∉ S) (ok : Legal l) (v : Fin n)
    (hv : v ∉ S) (vx : v ≠ x) :
    (holes B v).card = 2*(holes B v ∩ S).card ↔
    (holes (B ∪ star l) v).card = 2*(holes (B ∪ star l) v ∩ S).card := by
  let T := holes (B ∪ star l) v
  have ht : T ⊆ holes B v := fun _ h => mem_holes.mpr (mono_hole subset_union_left (mem_holes.mp h))
  have add (y) (hy : y ∈ holes B v)
      (e : ∀ s, (l s).val = v → y ≠ x ∧ y ≠ s.val) : y ∈ T := by
    have a := mem_holes.mp hy
    apply mem_holes.mpr
    refine ⟨a.1,fun b hb g => ?_⟩
    rcases mem_union.mp hb with h|h
    · exact a.2 b h g
    obtain ⟨s,rfl⟩ := mem_star.mp h
    have vs : v ≠ s.val := fun h => hv (h.symm ▸ s.property)
    have eq := g.1
    simp only [mem_insert,mem_singleton,vx,vs,false_or] at eq
    obtain ⟨r,t⟩ := e s eq.symm
    have a' : y ≠ (l s).val := fun h => a.ne (eq.trans h.symm)
    simpa [r,t,a'] using g.2
  by_cases h : ∃ s, (l s).val = v
  · obtain ⟨s,hs⟩ := h
    have a : x ∉ T := fun e => star_full l _ (mem_holes.mp e).symm
    have b : s.val ∉ T := fun e => cover_pair (star_edge l s) (by rw [← hs]; simp)
      (by simp) (mem_holes.mp e)
    have eq : holes B v = insert x (insert s.val T) := by
      apply Subset.antisymm
      · intro y hy
        by_cases ax : y = x
        · simp [ax]
        by_cases ay : y = s.val
        · simp [ay]
        refine mem_insert_of_mem (mem_insert_of_mem (add y hy fun t e => ⟨ax,?_⟩))
        rwa [l.injective (Subtype.ext (e.trans hs.symm))]
      · apply insert_subset
        · rw [mem_holes,← hs]
          exact (label_hole l s).1.symm
        apply insert_subset _ ht
        rw [mem_holes,← hs]
        exact (ok s).2.symm
    have e : holes B v ∩ S = insert s.val (T ∩ S) := by
      rw [eq]
      ext u
      simp only [mem_inter,mem_insert]
      by_cases a : u = x
      · subst u
        simp [hx,(ok s).1.ne]
      by_cases c : u = s.val
      · subst u; simp [s.property]
      simp [a,c]
    rw [e,eq,card_insert_of_notMem (by simp [a,(ok s).1.ne]),card_insert_of_notMem b,
      card_insert_of_notMem (by simp [b])]
    change _ ↔ T.card = 2*(T ∩ S).card
    omega
  · have e : holes B v = T := Subset.antisymm (fun y hy =>
      add y hy (fun s hs => (h ⟨s,hs⟩).elim)) ht
    rw [e]


structure Safe (S R : Finset (Fin n)) (B : Blocks n) (x : Fin n) : Prop where
  outside : x ∉ R
  fresh : ¬ hit R B x
  near : ∀ z ∉ R, hit R B z → ¬ (leaveGraph B).Adj x z
  third : ∀ z ∉ R, hit R B z → ∀ b ∈ B, x ∈ b → z ∈ b → ∀ r ∈ R, r ∉ b

lemma out_label (h : Stage S R B) (l : Label S B x) (s : S) :
    (l s).val ∉ insert x R := by
  obtain ⟨a,b⟩ := label_hole l s
  exact fun e => (mem_insert.mp e).elim a.ne.symm fun hz => h.full _ hz b _ a.symm

lemma legal_of_safe (h : Stage S R B) (hs : S ⊆ R) (g : Safe S R B x) (l : Label S B x) :
    Legal l := by
  intro s
  have e := (h.at_root hs g.outside g.fresh).1 s.property
  have hz := (label_hole l s).1
  exact ⟨mem_holes.mp e,label_ne l s s,fun b hb u =>
    g.near _ (fun a => out_label h l s (mem_insert_of_mem a))
      ⟨b,hb,h.special b hb _ s.property u.1,u.2⟩ hz⟩

lemma enlarge_big {b : Finset (Fin n)} (a : Big R b) : Big (insert x R) b := by
  obtain ⟨u,e,f,v,g,i,j⟩ := a
  exact ⟨u,e,mem_insert_of_mem f,v,g,mem_insert_of_mem i,j⟩

lemma old_big {b : Finset (Fin n)} (a : Big (insert x R) b) (e : x ∉ b) : Big R b := by
  obtain ⟨u,f,g,v,i,j,t⟩ := a
  exact ⟨u,f,(mem_insert.mp g).resolve_left (fun h => e (h ▸ f)),v,i,
    (mem_insert.mp j).resolve_left (fun h => e (h ▸ i)),t⟩

lemma new_nice (h : Stage S R B) (hs : S ⊆ R) (g : Safe S R B x) (l : Label S B x) :
    Nice (insert x R) (B ∪ star l) := by
  have p := star_pack h.pack l (legal_of_safe h hs g l)
  have old (b) (hb : b ∈ B ∪ star l) (hx : x ∉ b) : b ∈ B := by
    rcases mem_union.mp hb with a|a
    · exact a
    obtain ⟨s,rfl⟩ := mem_star.mp a
    exact (hx (mem_insert_self ..)).elim
  have fresh (z) (hz : z ∉ insert x R) (b) (hb : b ∈ B ∪ star l) (gb : Big (insert x R) b)
      (zb : z ∈ b) (xb : x ∈ b) : ¬ hit R B z := by
    intro a
    have zr : z ∉ R := fun e => hz (mem_insert_of_mem e)
    rcases mem_union.mp hb with o|o
    · obtain ⟨u,ub,ur,v,vb,vr,ne⟩ := gb
      have e := g.third z zr a _ o xb zb
      exact ne (((mem_insert.mp ur).resolve_right (fun w => e _ w ub)).trans
        ((mem_insert.mp vr).resolve_right (fun w => e _ w vb)).symm)
    obtain ⟨s,rfl⟩ := mem_star.mp o
    have e := (mem_insert.mp zb).resolve_left (fun w => hz (w.symm ▸ mem_insert_self ..))
    have eq := mem_singleton.mp ((mem_insert.mp e).resolve_left (fun w => zr (w.symm ▸ hs s.property)))
    exact g.near z zr a (eq.symm ▸ (label_hole l s).1)
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv e
    rcases mem_insert.mp hu with rfl|a
    · exact star_full l _ e
    rcases mem_insert.mp hv with rfl|b
    · exact star_full l _ e.symm
    exact h.nice.cover u a v b (mono_hole subset_union_left e)
  · intro b hb sub
    by_cases e : x ∈ b
    · rcases mem_union.mp hb with a|a
      · obtain ⟨u,ub,ux⟩ := exists_mem_ne (by rw [h.pack.1 b a]; norm_num : 1 < b.card) x
        obtain ⟨v,vx,vu,eq⟩ := exists_third (h.pack.1 b a) ux.symm e ub
        have vb : v ∈ b := by rw [eq]; simp
        exact g.fresh ⟨b,a,⟨u,ub,(mem_insert.mp (sub ub)).resolve_left ux,
          v,vb,(mem_insert.mp (sub vb)).resolve_left vx,vu.symm⟩,e⟩
      obtain ⟨s,rfl⟩ := mem_star.mp a
      exact out_label h l s (sub (by simp))
    exact h.nice.thin _ (old b hb e) fun _ w => (mem_insert.mp (sub w)).resolve_left
      fun eq => e (eq ▸ w)
  · intro z hz b hb c hc gb gc zb zc
    have zx : x ≠ z := by rintro rfl; exact hz (mem_insert_self ..)
    by_cases xb : x ∈ b <;> by_cases xc : x ∈ c
    · exact p.eq_of_mem hb hc zx xb zb xc zc
    · exact (fresh _ hz _ hb gb zb xb ⟨c,old c hc xc,old_big gc xc,zc⟩).elim
    · exact (fresh _ hz _ hc gc zc xc ⟨b,old b hb xb,old_big gb xb,zb⟩).elim
    exact h.nice.uniq z (fun w => hz (mem_insert_of_mem w)) _ (old b hb xb) _
      (old c hc xc) (old_big gb xb) (old_big gc xc) zb zc

theorem extend_stage (h : Stage S R B) (hs : S ⊆ R) (g : Safe S R B x) (l : Label S B x) :
    Stage S (insert x R) (B ∪ star l) := by
  have ok := legal_of_safe h hs g l
  have hx : x ∉ S := fun e => g.outside (hs e)
  refine ⟨star_pack h.pack l ok,new_nice h hs g l,?_,?_,?_⟩
  · intro b hb s a e
    rcases mem_union.mp hb with h'|h'
    · exact enlarge_big (h.special _ h' s a e)
    obtain ⟨t,rfl⟩ := mem_star.mp h'
    exact ⟨x,by simp,mem_insert_self ..,t.val,by simp,mem_insert_of_mem (hs t.property),(ok t).1.ne⟩
  · intro r hr a v
    rcases mem_insert.mp hr with rfl|e
    · exact star_full l _
    exact fun w => h.full r e a v (mono_hole subset_union_left w)
  · intro v hv
    by_cases e : v = x
    · subst v
      have emp : holes (B ∪ star l) x = ∅ := eq_empty_iff_forall_notMem.mpr
        fun y hy => star_full l _ (mem_holes.mp hy)
      simp [emp]
    exact (star_balance l hx ok v hv e).mp (h.balance v hv)


lemma removed_hole (p : IsPacking C) (h : B ⊆ C) {b} (hb : b ∈ C) (e : b ∉ B)
    (ne : x ≠ y) (a : x ∈ b) (c : y ∈ b) : (leaveGraph B).Adj x y :=
  ⟨ne,fun _ ht g => e ((p.eq_of_mem (h ht) hb ne g.1 g.2 a c) ▸ ht)⟩

lemma undo (h : Stage S (insert x R) C) (hs : S ⊆ R) (hx : x ∉ R) :
    ∃ l : Label S (drop S C x) x, Legal l ∧ C = drop S C x ∪ star l := by
  let B := drop S C x
  have xs : x ∉ S := fun e => hx (hs e)
  have sub : B ⊆ C := filter_subset ..
  have ex (s : S) : ∃ z : ↥(holes B x \ S : Finset _),
      ({x,s.val,z.val} : Finset _) ∈ C ∧ (leaveGraph B).Adj x s.val ∧
      (leaveGraph B).Adj s.val z.val := by
    have ne : x ≠ s.val := fun e => xs (e.symm ▸ s.property)
    obtain ⟨z,zx,zs,b⟩ := covered h.pack ne (h.full x (mem_insert_self ..) xs _)
    have out : z ∉ insert x R := by
      intro a
      exact h.nice.thin _ b (insert_subset (mem_insert_self ..)
        (insert_subset (mem_insert_of_mem (hs s.property)) (singleton_subset_iff.mpr a)))
    have bz : ({x,s.val,z} : Finset _) ∉ B := by
      intro a
      have d := (mem_filter.mp a).2.resolve_left (not_not.mpr (mem_insert_self ..))
      exact disjoint_left.mp d (show s.val ∈ ({x,s.val,z} : Finset _) by simp) s.property
    have e {a c : Fin n} := removed_hole (x := a) (y := c) h.pack sub b bz
    exact ⟨⟨z,mem_sdiff.mpr ⟨mem_holes.mpr (e zx.symm (by simp) (by simp)),
      fun a => out (mem_insert_of_mem (hs a))⟩⟩,b,e ne (by simp) (by simp),
      e zs.symm (by simp) (by simp)⟩
  choose f hf using ex
  have root {b} (c : b ∈ C) (a : x ∈ b) (d : ¬ Disjoint b S) :
      ∃ s : S, b = {x,s.val,(f s).val} := by
    obtain ⟨s,bm,sm⟩ := not_disjoint_iff.mp d
    exact ⟨⟨s,sm⟩,h.pack.eq_of_mem c (hf ⟨s,sm⟩).1 (show x ≠ s from fun e => xs (e.symm ▸ sm))
      a bm (by simp) (by simp)⟩
  have inj : Function.Injective f := by
    intro s t e
    have eq := h.pack.eq_of_mem (hf s).1 (hf t).1 (mem_holes.mp
      (mem_sdiff.mp (f s).property).1).ne (by simp) (by simp) (by simp) (by rw [e]; simp)
    have a : s.val ∈ ({x,t.val,(f t).val} : Finset _) := by rw [← eq]; simp
    exact Subtype.ext ((mem_insert.mp ((mem_insert.mp a).resolve_left
      (fun g => xs (g ▸ s.property)))).resolve_right fun g =>
        (mem_sdiff.mp (f t).property).2 ((mem_singleton.mp g) ▸ s.property))
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨a,d⟩ := mem_sdiff.mp z.property
    have e := mem_holes.mp a
    obtain ⟨v,_,_,hb⟩ := covered h.pack e.ne (h.full x (mem_insert_self ..) xs _)
    have u : ¬Disjoint ({x,z.val,v} : Finset _) S :=
      fun y => e.2 _ (mem_filter.mpr ⟨hb,Or.inr y⟩) ⟨by simp,by simp⟩
    obtain ⟨s,g⟩ := root hb (by simp) u
    have a' : z.val ∈ ({x,s.val,(f s).val} : Finset _) := by rw [← g]; simp
    exact ⟨s,Subtype.ext (mem_singleton.mp ((mem_insert.mp ((mem_insert.mp a').resolve_left
      e.ne.symm)).resolve_left (fun u => d (u.symm ▸ s.property)))).symm⟩
  let l : Label S B x := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨l,fun s => (hf s).2,Subset.antisymm ?_ (union_subset sub ?_)⟩
  · intro b hb
    rw [mem_union,mem_star]
    by_cases a : x ∉ b ∨ Disjoint b S
    · exact Or.inl (mem_filter.mpr ⟨hb,a⟩)
    push Not at a
    exact .inr (root hb a.1 a.2)
  · intro b hb
    obtain ⟨s,rfl⟩ := mem_star.mp hb
    exact (hf s).1

lemma retreat (h : Stage S (insert x R) C) (hs : S ⊆ R) (hx : x ∉ R) :
    Stage S R (drop S C x) := by
  let B := drop S C x
  have sub : B ⊆ C := filter_subset ..
  have xs : x ∉ S := fun e => hx (hs e)
  obtain ⟨l,ok,eq⟩ := undo h hs hx
  have keep (u v) (hu : u ∈ R) (uv : (leaveGraph B).Adj u v)
      (e : ¬ (leaveGraph C).Adj u v) : u ∈ S ∧ v ∉ R := by
    obtain ⟨z,_,_,hb⟩ := covered h.pack uv.ne e
    have b := hb
    rw [eq,mem_union] at b
    obtain ⟨s,g⟩ := mem_star.mp (b.resolve_left (fun a => uv.2 _ a ⟨by simp,by simp⟩))
    have out : (l s).val ∉ insert x R := by
      intro a
      rw [g] at hb
      exact h.nice.thin _ hb (insert_subset (mem_insert_self ..)
        (insert_subset (mem_insert_of_mem (hs s.property)) (singleton_subset_iff.mpr a)))
    have m : u ∈ ({x,s.val,(l s).val} : Finset _) := by rw [← g]; simp
    have us : u = s.val := (mem_insert.mp ((mem_insert.mp m).resolve_left
      (fun w => hx (w ▸ hu)))).resolve_right fun w =>
        out (mem_insert_of_mem ((mem_singleton.mp w) ▸ hu))
    have a : v ∈ ({x,s.val,(l s).val} : Finset _) := by rw [← g]; simp

    refine ⟨us.symm ▸ s.property,fun vv => ?_⟩
    have vl := mem_singleton.mp ((mem_insert.mp ((mem_insert.mp a).resolve_left
      (fun w => hx (w ▸ vv)))).resolve_left (fun w => uv.ne (us.trans w.symm)))
    exact out (mem_insert_of_mem (vl ▸ vv))
  have no (b) (hb : b ∈ B) (g : Big R b) : x ∉ b := by
    obtain ⟨u,ub,ur,v,vb,vr,ne⟩ := g
    intro a
    have t := (card_triple (show x ≠ u from fun e => hx (e.symm ▸ ur))
      (show x ≠ v from fun e => hx (e.symm ▸ vr)) ne)
    have e : ({x,u,v} : Finset _) = b := eq_of_subset_of_card_le
      (insert_subset a (insert_subset ub (singleton_subset_iff.mpr vb)))
      (by rw [t,h.pack.1 _ (sub hb)])
    apply h.nice.thin b (sub hb)
    rw [← e]
    exact insert_subset (mem_insert_self ..) (insert_subset (mem_insert_of_mem ur)
      (singleton_subset_iff.mpr (mem_insert_of_mem vr)))
  refine ⟨⟨fun _ hb => h.pack.1 _ (sub hb),fun u v ne b hb t ht =>
    h.pack.2 u v ne b (sub hb) t (sub ht)⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro u hu v hv e
    exact (keep u v hu e (h.nice.cover _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))).2 hv
  · exact fun b hb a => h.nice.thin _ (sub hb) (a.trans (subset_insert ..))
  · intro z hz b hb c hc gb gc zb zc
    exact h.nice.uniq z (by simp [hz,show z ≠ x from fun e => no b hb gb (e ▸ zb)])
      b (sub hb) c (sub hc) (enlarge_big gb) (enlarge_big gc) zb zc
  · intro b hb s a u
    exact old_big (h.special _ (sub hb) _ a u) ((mem_filter.mp hb).2.resolve_right
      fun g => disjoint_left.mp g u a)
  · exact fun u hu a v e => a (keep _ _ hu e (h.full _ (mem_insert_of_mem hu) a v)).1
  · intro v hv
    by_cases vx : v = x
    · subst v
      have a : S ⊆ holes B x := fun s hs' => mem_holes.mpr (ok ⟨s,hs'⟩).1
      have e := Fintype.card_congr l
      rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset a] at e
      rw [inter_eq_right.mpr a]
      change S.card = (holes B x).card - S.card at e
      have := card_le_card a
      change (holes B x).card = _
      omega
    apply (star_balance l xs ok v hv vx).mpr
    rw [← eq]
    exact h.balance v hv


def stages (S R : Finset (Fin n)) := univ.filter (Stage S R)

@[simp] lemma mem_stages : B ∈ stages S R ↔ Stage S R B := by simp [stages]

def fibre (S R : Finset (Fin n)) (x : Fin n) (B : Blocks n) :=
  (stages S (insert x R)).filter fun C => drop S C x = B

lemma fibre_small (hs : S ⊆ R) (hx : x ∉ R) (B : Blocks n) :
    (fibre S R x B).card ≤ S.card.factorial := by
  by_cases u : (fibre S R x B).Nonempty
  · obtain ⟨C,hc⟩ := u
    obtain ⟨a,rfl⟩ := mem_filter.mp hc
    obtain ⟨l,_⟩ := undo (mem_stages.mp a) hs hx
    let t := drop S C x
    let f (p : Equiv.Perm ↥S) := t ∪ star (p.trans l)
    have sub : fibre S R x t ⊆ univ.image f := by
      intro D hd
      obtain ⟨b,e⟩ := mem_filter.mp hd
      have g : ∃ m : Label S t x, D = t ∪ star m := by
        rw [← e]
        obtain ⟨m,_,em⟩ := undo (mem_stages.mp b) hs hx
        exact ⟨m,em⟩
      obtain ⟨m,em⟩ := g
      exact mem_image.mpr ⟨m.trans l.symm,mem_univ _,by
        have q : (m.trans l.symm).trans l = m := by ext; simp
        simp [f,em,q]⟩
    apply (card_le_card sub).trans
    simpa [Fintype.card_perm] using (card_image_le (s := univ) (f := f))
  · simp [not_nonempty_iff_eq_empty.mp u]

lemma fibre_exact (hs : S ⊆ R) (h : Stage S R B) (g : Safe S R B x) :
    S.card.factorial ≤ (fibre S R x B).card := by
  have a := h.at_root hs g.outside g.fresh
  let l : Label S B x := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,a.2])
  let f (p : Equiv.Perm ↥S) := B ∪ star (p.trans l)
  have ok (p) : f p ∈ fibre S R x B := by
    refine mem_filter.mpr ⟨mem_stages.mpr (extend_stage h hs g _),star_drop _ ?_⟩
    intro b hb xb
    exact disjoint_left.mpr fun s sb sm => g.fresh ⟨_,hb,h.special b hb s sm sb,xb⟩
  suffices (univ : Finset (Equiv.Perm ↥S)).card ≤ (fibre S R x B).card by
    simpa [Fintype.card_perm] using this
  apply card_le_card_of_injOn f (fun p _ => ok p)
  intro p _ q _ eq
  have hx : x ∉ S := fun e => g.outside (hs e)
  ext s : 1
  apply l.injective
  apply Subtype.ext
  have u := (mem_stages.mp (mem_filter.mp (ok q)).1).pack
  have bp := star_edge (p.trans l) s
  change _ ∈ f p at bp
  rw [eq] at bp
  have e := u.eq_of_mem bp (star_edge (q.trans l) s)
    (show x ≠ s.val from fun e => hx (e.symm ▸ s.property)) (by simp) (by simp) (by simp) (by simp)
  have mem : (l (p s)).val ∈ ({x,s.val,(l (q s)).val} : Finset _) := by
    change ((p.trans l) s).val ∈ ({x,s.val,((q.trans l) s).val} : Finset _)
    rw [← e]; simp
  exact mem_singleton.mp ((mem_insert.mp ((mem_insert.mp mem).resolve_left
    (label_hole l (p s)).1.ne.symm)).resolve_left (label_ne l s (p s)).symm)

lemma fibre_sum (hs : S ⊆ R) (hx : x ∉ R) :
    (stages S (insert x R)).card = ∑ B ∈ stages S R, (fibre S R x B).card :=
  card_eq_sum_card_fiberwise (f := fun C => drop S C x)
    (fun _ h => mem_stages.mpr (retreat (mem_stages.mp h) hs hx))

def cost (r : ℕ) := r.choose 2 * (1+2*r+r)

lemma many_safe (hs : S ⊆ R) (h : Stage S R B) :
    (Rᶜ : Finset _).card ≤ (Rᶜ.filter (Safe S R B)).card + cost R.card := by
  obtain ⟨τ,ht⟩ := good_of_nice h.pack h.nice
  let T (v : Outside R) (r : R) :=
    univ.filter fun x => x ≠ v.val ∧ x ≠ r.val ∧ ∃ b ∈ B, x ∈ b ∧ v.val ∈ b ∧ r.val ∈ b
  have small (v : Outside R) (r : R) : (T v r).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,xv,xr,b,hb,xb,vb,rb⟩ := mem_filter.mp hx
    obtain ⟨_,yv,yr,c,hc,yc,vc,rc⟩ := mem_filter.mp hy
    have eq := h.pack.eq_of_mem hb hc (reserve_ne r v) rb vb rc vc
    subst c
    have e : ({r.val,v.val,x} : Finset _) = b :=
      eq_of_subset_of_card_le (insert_subset rb (insert_subset vb (singleton_subset_iff.mpr xb)))
        (by rw [h.pack.1 b hb,card_triple (reserve_ne r v) xr.symm xv.symm])
    rw [← e] at yc
    exact (mem_singleton.mp ((mem_insert.mp ((mem_insert.mp yc).resolve_left yr)).resolve_left yv)).symm
  let D (e : R.powersetCard 2) :=
    {(τ e).val} ∪ holes B (τ e).val ∪ univ.biUnion (T (τ e))
  have bnd (e) : (D e).card ≤ 1+2*R.card+R.card := by
    have a := Colour.Disjoint.unions (U := univ) (f := T (τ e)) (m := 1)
      (fun r _ => small _ r)
    rw [card_univ,Fintype.card_coe,mul_one] at a
    apply (card_union_le ..).trans
    exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (by simp)
      ((h.bound _ (fun g => (τ e).property (hs g))).trans (Nat.mul_le_mul_left _ (card_le_card hs))))) a
  have u := Colour.Disjoint.unions (U := univ) (f := D)
    (m := 1+2*R.card+R.card) (fun e _ => bnd e)
  rw [card_univ,Fintype.card_coe,card_powersetCard] at u
  have tgt (z : Fin n) (hz : z ∉ R) (a : hit R B z) : ∃ e, z = (τ e).val := by
    obtain ⟨b,hb,gb,zb⟩ := a
    obtain ⟨e,rfl⟩ := big_block h.pack ht hb gb
    exact ⟨e,congrArg Subtype.val ((mem_patternBlock_outside (v := ⟨z,hz⟩)).mp zb)⟩
  have sub : Rᶜ ⊆ (Rᶜ.filter (Safe S R B)) ∪ univ.biUnion D := by
    intro x hx
    have a := mem_compl.mp hx
    by_cases bad : x ∈ univ.biUnion D
    · exact mem_union_right _ bad
    have out (e) : x ∉ D e := fun g => bad (mem_biUnion.mpr ⟨e,mem_univ _,g⟩)
    have ne (e) : x ≠ (τ e).val :=
      fun g => out e (mem_union_left _ (mem_union_left _ (mem_singleton.mpr g)))
    refine mem_union_left _ (mem_filter.mpr ⟨hx,a,?_,?_,?_⟩)
    · intro g
      obtain ⟨e,he⟩ := tgt _ a g
      exact ne e he
    · intro z hz g w
      obtain ⟨e,rfl⟩ := tgt _ hz g
      exact out e (mem_union_left _ (mem_union_right _ (mem_holes.mpr w.symm)))
    · intro z hz g b hb xb zb r hr rb
      obtain ⟨e,rfl⟩ := tgt _ hz g
      exact out e (mem_union_right _ (mem_biUnion.mpr ⟨⟨r,hr⟩,mem_univ _,
        mem_filter.mpr ⟨mem_univ _,ne e,fun w => a (w.symm ▸ hr),b,hb,xb,zb,rb⟩⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl u))


lemma stage_move {T : Finset (Fin n)} (p : Equiv.Perm (Fin n))
    (hr : ∀ z, p z ∈ T ↔ z ∈ R) (hs : ∀ z, p z ∈ S ↔ z ∈ S)
    (h : Stage S R B) : Stage S T (relabel p B) := by
  have big (b : Finset (Fin n)) : Big T (b.map p.toEmbedding) → Big R b := by
    rintro ⟨u,a,e,v,c,d,ne⟩
    obtain ⟨u,hu,rfl⟩ := mem_map.mp a
    obtain ⟨v,hv,rfl⟩ := mem_map.mp c
    exact ⟨u,hu,(hr u).mp e,v,hv,(hr v).mp d,fun g => ne (congrArg p g)⟩
  have lift (b : Finset (Fin n)) : Big R b → Big T (b.map p.toEmbedding) := by
    rintro ⟨u,a,e,v,c,d,ne⟩
    exact ⟨_,mem_map_of_mem _ a,(hr u).mpr e,_,mem_map_of_mem _ c,(hr v).mpr d,p.injective.ne ne⟩
  have inv (b : Finset (Fin n)) : ∃ a : Finset (Fin n), b = a.map p.toEmbedding :=
    ⟨p.finsetCongr.symm b,(p.finsetCongr.apply_symm_apply b).symm⟩
  have mem (x : Fin n) (a : Finset (Fin n)) : p x ∈ a.map p.toEmbedding ↔ x ∈ a := by
    simp
  refine ⟨h.pack.relabel p,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro u hu v hv
    obtain ⟨a,rfl⟩ := p.surjective u
    obtain ⟨b,rfl⟩ := p.surjective v
    rw [leaveGraph_relabel]
    exact h.nice.cover a ((hr a).mp hu) b ((hr b).mp hv)
  · intro b hb e
    obtain ⟨a,rfl⟩ := inv b
    exact h.nice.thin _ ((map_mem_relabel p).mp hb) fun z hz =>
      (hr z).mp (e ((mem z a).mpr hz))
  · intro z hz b hb c hc gb gc zb zc
    obtain ⟨x,rfl⟩ := p.surjective z
    obtain ⟨b,rfl⟩ := inv b
    obtain ⟨c,rfl⟩ := inv c
    rw [h.nice.uniq x (mt (hr x).mpr hz) _ ((map_mem_relabel p).mp hb)
      _ ((map_mem_relabel p).mp hc) (big b gb) (big c gc) ((mem x b).mp zb) ((mem x c).mp zc)]
  · intro b hb s a e
    obtain ⟨b,rfl⟩ := inv b
    obtain ⟨s,rfl⟩ := p.surjective s
    exact lift b (h.special _ ((map_mem_relabel p).mp hb) _ ((hs s).mp a) ((mem s b).mp e))
  · intro u hu e v
    obtain ⟨a,rfl⟩ := p.surjective u
    obtain ⟨b,rfl⟩ := p.surjective v
    rw [leaveGraph_relabel]
    exact h.full _ ((hr a).mp hu) (mt (hs a).mpr e) _
  · intro u hu
    obtain ⟨a,rfl⟩ := p.surjective u
    have e : holes (relabel p B) (p a) = (holes B a).map p.toEmbedding := by
      ext y
      obtain ⟨b,rfl⟩ := p.surjective y
      rw [mem,mem_holes,mem_holes,leaveGraph_relabel]
    have g : holes (relabel p B) (p a) ∩ S = (holes B a ∩ S).map p.toEmbedding := by
      ext y
      obtain ⟨b,rfl⟩ := p.surjective y
      rw [mem,mem_inter,e,mem,hs,mem_inter]
    rw [g,e,card_map,card_map,h.balance a (mt (hs a).mpr hu)]

lemma stage_eq (hs : S ⊆ R) (hx : x ∉ R) (hy : y ∉ R) :
    (stages S (insert x R)).card = (stages S (insert y R)).card := by
  have aux (a b : Fin n) (ha : a ∉ R) (hb : b ∉ R) :
      (stages S (insert a R)).card ≤ (stages S (insert b R)).card := by
    let p := Equiv.swap a b
    have e (z) (T : Finset (Fin n)) (sub : T ⊆ R) : p z ∈ T ↔ z ∈ T := by
      have at' : a ∉ T := fun e => ha (sub e)
      have bt : b ∉ T := fun e => hb (sub e)
      by_cases az : z = a
      · simp [p,az,at',bt]
      by_cases bz : z = b
      · simp [p,bz,at',bt]
      rw [show p z = z from Equiv.swap_apply_of_ne_of_ne az bz]
    have f (z) : p z ∈ insert b R ↔ z ∈ insert a R := by
      rw [mem_insert,mem_insert,e _ _ (Subset.refl R),show p z = b ↔ z = a by
        rw [← p.injective.eq_iff (a := z) (b := a),show p a = b by simp [p]]]
    exact card_le_card_of_injOn (relabel p) (fun _ h => mem_stages.mpr
      (stage_move p f (fun z => e z S hs) (mem_stages.mp h))) (relabel p).injective.injOn
  exact Nat.le_antisymm (aux _ _ hx hy) (aux _ _ hy hx)

lemma stage_step (hs : S ⊆ R) (hx : x ∉ R) :
    let a := (stages S R).card * S.card.factorial
    let b := (stages S (insert x R)).card
    b ≤ a ∧ (Rᶜ : Finset _).card * a ≤ Rᶜ.card*b + cost R.card * a := by
  dsimp only
  constructor
  · rw [fibre_sum hs hx]
    simpa using sum_le_sum (s := stages S R) fun B _ => fibre_small hs hx B
  have bound (B) (hb : B ∈ stages S R) :
      Rᶜ.card*S.card.factorial ≤ (∑ y ∈ Rᶜ, (fibre S R y B).card) + cost R.card*S.card.factorial := by
    have h := mem_stages.mp hb
    apply (Nat.mul_le_mul_right _ (many_safe hs h)).trans
    rw [add_mul]
    apply Nat.add_le_add_right
    have e := sum_le_sum (s := Rᶜ.filter (Safe S R B)) fun y hy =>
      fibre_exact hs h (mem_filter.mp hy).2
    rw [sum_const,smul_eq_mul] at e
    exact e.trans (sum_le_sum_of_subset (filter_subset ..))
  have a := sum_le_sum bound
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm,sum_const,smul_eq_mul] at a
  have e (y) (hy : y ∈ Rᶜ) : ∑ B ∈ stages S R, (fibre S R y B).card =
      (stages S (insert x R)).card := by
    rw [← fibre_sum hs (mem_compl.mp hy),stage_eq hs (mem_compl.mp hy) hx]
  rw [sum_congr rfl e,sum_const,smul_eq_mul] at a
  convert a using 1 <;> ring


section Assembly
variable {τ : ReservePattern R} {P : Finset (Finset (Outside R))}
    {M : R → G R} {T : G R}

/-- The deleted colours are precisely the ones in S. -/
structure Links (S : Finset (Fin n)) (τ : ReservePattern R)
    (P : Finset (Finset (Outside R))) (M : R → G R) : Prop where
  pack : IsPacking P
  avail : ∀ r v w, (M r).Adj v w → (leaveGraph P).Adj v w
  separate : ∀ r t v w, (M r).Adj v w → (M t).Adj v w → r = t
  support : ∀ r v w, (M r).Adj v w → r.val ∉ S ∧ v ∈ palette τ r
  perfect : ∀ r : R, r.val ∉ S → ∀ v, v ∈ palette τ r → ∃! w, (M r).Adj v w

def residual (R : Finset (Fin n)) (B : Blocks n) : G R := (leaveGraph B).comap (inc R)
def missing (S : Finset (Fin n)) (τ : ReservePattern R) (v : Outside R) :=
  univ.filter fun r : R => r.val ∈ S ∧ v ∈ palette τ r

def Rest (P : Finset (Finset (Outside R))) (M : R → G R) (T : G R) :=
  ∀ v w, T.Adj v w ↔ (leaveGraph P).Adj v w ∧ ¬∃ r, (M r).Adj v w

lemma rest (p : IsPacking B) (h : Realizes τ B) :
    Rest (insidePart R B) (linkGraph R B) (residual R B) := by
  intro v w
  change (leaveGraph B).Adj v.val w.val ↔ _
  constructor
  · intro e
    exact ⟨⟨fun g => e.1 (congrArg Subtype.val g),fun b hb g =>
      e.2 _ (mem_insidePart.mp hb) ⟨outside_mem_map.mpr g.1,outside_mem_map.mpr g.2⟩⟩,
      fun ⟨r,g⟩ => e.2 _ g.2 ⟨by simp,by simp⟩⟩
  · rintro ⟨a,d⟩
    refine ⟨fun g => a.1 (Subtype.ext g),fun b hb g => ?_⟩
    rcases block_cases p h hb with ⟨b,bm,rfl⟩|⟨e,rfl⟩|⟨r,i,j,t,rfl⟩
    · exact a.2 b bm ⟨outside_mem_map.mp g.1,outside_mem_map.mp g.2⟩
    · exact a.1 ((mem_patternBlock_outside.mp g.1).trans (mem_patternBlock_outside.mp g.2).symm)
    · apply d
      refine ⟨r,?_⟩
      rcases outside_mem_link.mp g.1 with rfl|rfl <;> rcases outside_mem_link.mp g.2 with rfl|rfl
      · exact (a.1 rfl).elim
      · exact t
      · exact t.symm
      · exact (a.1 rfl).elim

lemma link_no_big (r : R) (v w : Outside R) :
    ¬ Big R {r.val,v.val,w.val} := by
  rintro ⟨u,hu,ur,t,ht,tr,ne⟩
  have e := (reserve_mem_link (r := ⟨u,ur⟩) (s := r) (v := v) (w := w)).mp hu
  have f := (reserve_mem_link (r := ⟨t,tr⟩) (s := r) (v := v) (w := w)).mp ht
  exact ne (congrArg Subtype.val (e.trans f.symm))

lemma stage_links (h : Stage S R B) (a : Realizes τ B) :
    Links S τ (insidePart R B) (linkGraph R B) := by
  have p := h.pack
  refine ⟨insidePart_isPacking p,?_,?_,?_,?_⟩
  · rintro r v w ⟨ne,hb⟩
    refine ⟨ne,fun b hp e => reserve_notMem_map r b ?_⟩
    rw [p.eq_of_mem (mem_insidePart.mp hp) hb (fun g => ne (Subtype.ext g))
      (outside_mem_map.mpr e.1) (outside_mem_map.mpr e.2) (by simp) (by simp)]
    exact mem_insert_self ..
  · intro r t v w e f
    have g := p.eq_of_mem e.2 f.2 (fun g => e.1 (Subtype.ext g)) (by simp) (by simp)
      (by simp) (by simp)
    rw [← reserve_mem_link (v := v) (w := w),← g]
    exact mem_insert_self ..
  · intro r v w e
    refine ⟨fun g => link_no_big r v w (h.special _ e.2 _ g (by simp)),?_⟩
    rintro ⟨q,rq,eq⟩
    have b := p.eq_of_mem e.2 (a q) (reserve_ne r v) (by simp) (by simp)
      ((mem_patternBlock_reserve r.property).mpr rq) (mem_patternBlock_outside.mpr eq.symm)
    have wm : w.val ∈ patternBlock τ q := by rw [← b]; simp
    exact e.1 (eq.symm.trans (mem_patternBlock_outside.mp wm).symm)
  · intro r hr v hv
    obtain ⟨z,_,_,hz⟩ := covered p (reserve_ne r v) (h.full _ r.property hr _)
    have key : ∃ w, (linkGraph R B r).Adj v w := by
      have rv : r.val ∈ ({r.val,v.val,z} : Finset _) := by simp
      have vv : v.val ∈ ({r.val,v.val,z} : Finset _) := by simp
      generalize ({r.val,v.val,z} : Finset _) = b at hz rv vv
      rcases block_cases p a hz with ⟨b,_,rfl⟩|⟨e,rfl⟩|⟨t,i,j,g,rfl⟩
      · exact (reserve_notMem_map r b rv).elim
      · exact (hv ⟨e,(mem_patternBlock_reserve r.property).mp rv,
          (mem_patternBlock_outside.mp vv).symm⟩).elim
      rw [reserve_mem_link] at rv
      subst t
      rcases outside_mem_link.mp vv with rfl|rfl
      · exact ⟨_,g⟩
      · exact ⟨_,g.symm⟩
    obtain ⟨w,e⟩ := key
    refine ⟨w,e,fun y ey => ?_⟩
    have eq := p.eq_of_mem ey.2 e.2 (reserve_ne r v) (by simp) (by simp) (by simp) (by simp)
    have ym : y.val ∈ ({r.val,v.val,w.val} : Finset _) := by rw [← eq]; simp
    exact (outside_mem_link.mp ym).resolve_left ey.1.symm

lemma built_pack (h : Links S τ P M) : IsPacking (assemble τ P M) := by
  have outside (v w : Outside R) (ne : v ≠ w) (b) (hb : b ∈ assemble τ P M)
      (a : v.val ∈ b) (d : w.val ∈ b) :
      (∃ q ∈ P, v ∈ q ∧ w ∈ q ∧ b = q.map (inc R)) ∨
      ∃ r, (M r).Adj v w ∧ b = {r.val,v.val,w.val} := by
    rcases mem_assemble.mp hb with ⟨q,hq,rfl⟩|⟨e,rfl⟩|⟨r,i,j,t,rfl⟩
    · exact .inl ⟨_,hq,outside_mem_map.mp a,outside_mem_map.mp d,rfl⟩
    · exact (ne ((mem_patternBlock_outside.mp a).trans (mem_patternBlock_outside.mp d).symm)).elim
    right
    rcases outside_mem_link.mp a with rfl|rfl <;> rcases outside_mem_link.mp d with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨r,t,rfl⟩
    · exact ⟨r,t.symm,link_comm ..⟩
    · exact (ne rfl).elim
  have mixed (r : R) (v : Outside R) (b) (hb : b ∈ assemble τ P M)
      (a : r.val ∈ b) (d : v.val ∈ b) :
      (∃ e, r.val ∈ e.val ∧ τ e = v ∧ b = patternBlock τ e) ∨
      ∃ w, (M r).Adj v w ∧ b = {r.val,v.val,w.val} := by
    rcases mem_assemble.mp hb with ⟨q,_,rfl⟩|⟨e,rfl⟩|⟨t,i,j,g,rfl⟩
    · exact (reserve_notMem_map r q a).elim
    · exact .inl ⟨_,(mem_patternBlock_reserve r.property).mp a,
        (mem_patternBlock_outside.mp d).symm,rfl⟩
    rw [reserve_mem_link] at a
    subst t
    rcases outside_mem_link.mp d with rfl|rfl
    · exact .inr ⟨_,g,rfl⟩
    · exact .inr ⟨_,g.symm,link_comm ..⟩
  have unique (r : R) (v : Outside R) (b) (hb : b ∈ assemble τ P M)
      (c) (hc : c ∈ assemble τ P M) (a : r.val ∈ b) (d : v.val ∈ b)
      (f : r.val ∈ c) (g : v.val ∈ c) : b = c := by
    rcases mixed r v b hb a d with ⟨e,er,ev,rfl⟩|⟨i,hi,rfl⟩ <;>
      rcases mixed r v c hc f g with ⟨q,qr,qv,rfl⟩|⟨j,hj,rfl⟩
    · rw [τ.injective (ev.trans qv.symm)]
    · exact ((h.support _ _ _ hj).2 ⟨_,er,ev⟩).elim
    · exact ((h.support _ _ _ hi).2 ⟨_,qr,qv⟩).elim
    · obtain ⟨a,d⟩ := h.support _ _ _ hi
      rw [(h.perfect r a v d).unique hi hj]
  constructor
  · intro b hb
    rcases mem_assemble.mp hb with ⟨q,hq,rfl⟩|⟨e,rfl⟩|⟨r,v,w,t,rfl⟩
    · rw [card_map,h.pack.1 q hq]
    · exact card_patternBlock τ e
    exact card_triple (reserve_ne r v) (reserve_ne r w) fun e => t.ne (Subtype.ext e)
  intro u v ne b hb c hc a d f g
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · exact (assemble_pair_reserve hu hv ne).unique ⟨hb,a,d⟩ ⟨hc,f,g⟩
  · exact unique ⟨_,hu⟩ ⟨_,hv⟩ _ hb _ hc a d f g
  · exact unique ⟨_,hv⟩ ⟨_,hu⟩ _ hb _ hc d a g f
  · let i : Outside R := ⟨u,hu⟩
    let j : Outside R := ⟨v,hv⟩
    have e : i ≠ j := fun w => ne (congrArg Subtype.val w)
    rcases outside i j e _ hb a d with ⟨q,hq,iq,jq,rfl⟩|⟨r,hr,rfl⟩ <;>
      rcases outside i j e _ hc f g with ⟨t,ht,it,jt,rfl⟩|⟨s,hs,rfl⟩
    · rw [h.pack.eq_of_mem hq ht e iq jq it jt]
    · exact ((h.avail _ _ _ hs).2 q hq ⟨iq,jq⟩).elim
    · exact ((h.avail _ _ _ hr).2 t ht ⟨it,jt⟩).elim
    · rw [h.separate _ _ _ _ hr hs]


lemma missing_eq (hs : S ⊆ R) (a : Realizes τ B) (p : IsPacking B)
    (l : Links S τ (insidePart R B) (linkGraph R B)) (v : Outside R) :
    (holes B v.val ∩ S).card = (missing S τ v).card := by
  have e : (missing S τ v).map (Function.Embedding.subtype _) = holes B v.val ∩ S := by
    ext x
    rw [mem_map,mem_inter,mem_holes]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨_,rs,g⟩ := mem_filter.mp hr
      refine ⟨⟨(reserve_ne r v).symm,fun b hb h => ?_⟩,rs⟩
      rcases block_cases p a hb with ⟨b,_,rfl⟩|⟨q,rfl⟩|⟨t,i,j,u,rfl⟩
      · exact reserve_notMem_map r b h.2
      · exact g ⟨q,(mem_patternBlock_reserve r.property).mp h.2,(mem_patternBlock_outside.mp h.1).symm⟩
      · have eq : r = t := reserve_mem_link.mp h.2
        subst t
        exact (l.support _ _ _ u).1 rs
    · rintro ⟨h,hx⟩
      refine ⟨⟨x,hs hx⟩,mem_filter.mpr ⟨mem_univ _,hx,?_⟩,rfl⟩
      rintro ⟨q,rq,eq⟩
      exact h.2 _ (a q) ⟨mem_patternBlock_outside.mpr eq.symm,(mem_patternBlock_reserve (hs hx)).mpr rq⟩
  rw [← e,card_map]

lemma balance_iff (hs : S ⊆ R) (a : Realizes τ B) (p : IsPacking B)
    (l : Links S τ (insidePart R B) (linkGraph R B))
    (full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (leaveGraph B).Adj u v) (v : Outside R) :
    (holes B v.val).card = 2*(holes B v.val ∩ S).card ↔
      Nat.card ((residual R B).neighborSet v) = (missing S τ v).card := by
  have e : ((residual R B).neighborFinset v).map (inc R) = holes B v.val \ S := by
    ext x
    rw [mem_map,mem_sdiff,mem_holes]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨hw,fun g => w.property (hs g)⟩
    · rintro ⟨g,hx⟩
      have out : x ∉ R := fun h => full _ h hx _ g.symm
      exact ⟨⟨x,out⟩,by rw [SimpleGraph.mem_neighborFinset]; exact g,rfl⟩
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,← card_map (inc R),e,
    ← missing_eq hs a p l v]
  have := card_sdiff_add_card_inter (holes B v.val) S
  omega

lemma built_stage (hs : S ⊆ R) (h : Links S τ P M) (r : Rest P M T)
    (d : ∀ v, Nat.card (T.neighborSet v) = (missing S τ v).card) :
    Stage S R (assemble τ P M) := by
  let B := assemble τ P M
  have a : Realizes τ B := assemble_realizes τ P M 
  have p := built_pack h
  have full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (leaveGraph B).Adj u v := by
    intro u hu e v g
    by_cases hv : v ∈ R
    · exact (nice_of_good p ⟨τ,a⟩).cover _ hu _ hv g
    let t : R := ⟨u,hu⟩
    let w : Outside R := ⟨v,hv⟩
    have hw : w ∈ palette τ t := by
      rintro ⟨q,m,b⟩
      exact g.2 _ (a q) ⟨(mem_patternBlock_reserve hu).mpr m,mem_patternBlock_outside.mpr b.symm⟩
    obtain ⟨z,hz,_⟩ := h.perfect t e w hw
    exact g.2 _ (mem_assemble.mpr (.inr (.inr ⟨t,w,z,hz,rfl⟩))) ⟨by simp [t],by simp [w]⟩
  have l : Links S τ (insidePart R B) (linkGraph R B) := by
    unfold B
    rwa [insidePart_assemble,linkGraph_assemble]
  have eq : residual R B = T := by
    have g := rest p a
    rw [insidePart_assemble,linkGraph_assemble] at g
    ext v w
    exact (g v w).trans (r v w).symm
  refine ⟨p,nice_of_good p ⟨_,a⟩,?_,full,?_⟩
  · intro b hb s e g
    rcases mem_assemble.mp hb with ⟨b,_,rfl⟩|⟨q,rfl⟩|⟨t,i,j,u,rfl⟩
    · exact (reserve_notMem_map ⟨s,hs e⟩ b g).elim
    · exact big_iff _
    have st : (⟨s,hs e⟩ : R) = t := reserve_mem_link.mp g
    subst t
    exact ((h.support _ _ _ u).1 e).elim
  · intro v hv
    by_cases e : v ∈ R
    · have emp : holes B v = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ m => full _ e hv _ (mem_holes.mp m)
      change (holes B v).card = 2*(holes B v ∩ S).card
      simp [emp]
    apply (balance_iff hs a p l full ⟨v,e⟩).mpr
    rw [eq]
    exact d _

lemma residual_degree (hs : S ⊆ R) (h : Stage S R B) (a : Realizes τ B) (v : Outside R) :
    Nat.card ((residual R B).neighborSet v) = (missing S τ v).card :=
  (balance_iff hs a h.pack (stage_links h a) h.full v).mp
    (h.balance _ (fun g => v.property (hs g)))

lemma links_degree (l : Links S τ P M) (r : Rest P M T)
    (d : ∀ v, Nat.card (T.neighborSet v) = (missing S τ v).card) (v : Outside R) :
    leaveDeg P v = dStar τ v := by
  let U := univ.filter fun t : R => t.val ∉ S ∧ v ∈ palette τ t
  let V := (leaveGraph P).neighborFinset v
  let W := T.neighborFinset v
  have ht : W ⊆ V := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    exact ((r v z).mp hz).1
  have wt : W.card = (missing S τ v).card := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,W,
      SimpleGraph.card_neighborFinset_eq_degree] using d v
  have perf (t : R) (ht : t ∈ U) := l.perfect t (mem_filter.mp ht).2.1 v (mem_filter.mp ht).2.2
  have e : U.card = (V \ W).card := by
    refine card_bij (fun t ht => (perf t ht).exists.choose) ?_ ?_ ?_
    · intro t h
      have a := (perf t h).exists.choose_spec
      simp only [V,W,mem_sdiff,SimpleGraph.mem_neighborFinset]
      exact ⟨l.avail _ _ _ a,fun g => ((r _ _).mp g).2 ⟨t,a⟩⟩
    · intro t h u hu he
      exact l.separate _ _ _ _ (perf t h).exists.choose_spec
        (he.symm ▸ (perf u hu).exists.choose_spec)
    · intro w hw
      simp only [V,W,mem_sdiff,SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨t,a⟩ := not_not.mp (fun g => hw.2 ((r _ _).mpr ⟨hw.1,g⟩))
      have tm : t ∈ U := mem_filter.mpr ⟨mem_univ _,l.support _ _ _ a⟩
      exact ⟨t,tm,(perf t tm).unique (perf t tm).exists.choose_spec a⟩
  have a : (missing S τ v).card + U.card = dStar τ v := by
    rw [← card_palette_colours]
    simpa only [missing,U,filter_filter,and_comm] using
      card_filter_add_card_filter_not (s := univ.filter fun t : R => v ∈ palette τ t)
        (fun t => t.val ∈ S)
  have card : leaveDeg P v = V.card := (SimpleGraph.card_neighborFinset_eq_degree ..).symm
  rw [card_sdiff_of_subset ht] at e
  have := card_le_card ht
  omega
end Assembly


abbrev At (S : Finset (Fin n)) (τ : ReservePattern R) :=
  {B : Blocks n // Stage S R B ∧ Realizes τ B}
instance atFinite (S : Finset (Fin n)) (τ : ReservePattern R) : Fintype (At S τ) :=
  Fintype.ofFinite _

lemma stage_count (S R : Finset (Fin n)) :
    (stages S R).card = ∑ τ : ReservePattern R, Fintype.card (At S τ) := by
  rw [← Fintype.card_sigma,← Fintype.card_coe]
  let f : (Σ τ : ReservePattern R, At S τ) → ↥(stages S R) :=
    fun a => ⟨a.2.val,mem_stages.mpr a.2.property.1⟩
  symm
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨τ,⟨B,h,a⟩⟩ ⟨σ,⟨C,g,b⟩⟩ e
    have eq : B = C := congrArg Subtype.val e
    subst C
    have := Realizes.unique h.pack a b
    subst σ
    rfl
  · rintro ⟨B,h⟩
    have g := mem_stages.mp h
    obtain ⟨τ,a⟩ := good_of_nice g.pack g.nice
    exact ⟨⟨τ,⟨B,g,a⟩⟩,rfl⟩

lemma missing_all (τ : ReservePattern S) (v : Outside S) :
    (missing S τ v).card = dStar τ v := by
  rw [← card_palette_colours]
  simp [missing]

def small_map (τ : ReservePattern S) (P : PinnedPacking τ) : At S τ := by
  have l : Links S τ P.val.val (fun _ => ⊥) :=
    ⟨P.val.property.1,fun _ _ _ e => False.elim e,fun _ _ _ _ e => False.elim e,
      fun _ _ _ e => False.elim e,fun r e => (e r.property).elim⟩
  have r : Rest P.val.val (fun _ => ⊥) (leaveGraph P.val.val) := by simp [Rest]
  have d (v) : Nat.card ((leaveGraph P.val.val).neighborSet v) = (missing S τ v).card := by
    rw [missing_all,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
    exact P.property v
  exact ⟨_,built_stage (Subset.refl S) l r d,assemble_realizes _ _ _⟩

theorem small_count (τ : ReservePattern S) :
    Fintype.card (At S τ) = Fintype.card (PinnedPacking τ) := by
  symm
  apply Fintype.card_congr (Equiv.ofBijective (small_map τ) ?_)
  constructor
  · intro P Q e
    have a := congrArg (fun x : At S τ => insidePart S x.val) e
    simp only [small_map,insidePart_assemble] at a
    exact Subtype.ext (Subtype.ext a)
  · rintro ⟨B,h,a⟩
    have l := stage_links h a
    have e : linkGraph S B = fun _ => ⊥ := by
      funext r
      ext v w
      exact ⟨fun g => ((l.support _ _ _ g).1 r.property).elim,fun g => False.elim g⟩
    have d := links_degree l (rest h.pack a) (residual_degree (Subset.refl S) h a)
    refine ⟨⟨⟨_,l.pack,card_eq_level l.pack d⟩,d⟩,Subtype.ext ?_⟩
    have t := assemble_parts h.pack a
    rw [e] at t
    exact t

lemma pin_same (τ σ : ReservePattern S) :
    Fintype.card (PinnedPacking τ) = Fintype.card (PinnedPacking σ) := by
  obtain ⟨p,h⟩ := exists_perm_comp τ σ
  apply Fintype.card_congr
  refine (packingRelabel p _).subtypeEquiv fun P => p.forall_congr fun v => ?_
  have e : p v ∈ Set.range σ ↔ v ∈ Set.range τ := by
    constructor
    · rintro ⟨q,g⟩
      exact ⟨q,p.injective ((h q).trans g)⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q,(h q).symm⟩
  change leaveDeg P.val v = dStar τ v ↔ leaveDeg (relabel p P.val) (p v) = dStar σ (p v)
  simp only [leaveDeg_relabel,dStar,e]

lemma base_count (τ : ReservePattern S) :
    (stages S S).card = Fintype.card (ReservePattern S)*Fintype.card (PinnedPacking τ) := by
  rw [stage_count,sum_const_nat (m := Fintype.card (PinnedPacking τ)),card_univ]
  exact fun σ _ => (small_count σ).trans (pin_same σ τ)

section Large
variable {k : ℕ} (s : Split R k) (τ : ReservePattern R)

def last := univ.image fun j : Fin k => (s (2,j)).val

lemma last_sub : last s ⊆ R := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (s _).property

lemma last_card : (last s).card = k := by
  rw [last,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd
    (s.injective (Subtype.ext h))),card_univ,Fintype.card_fin]

@[simp] lemma in_last (i : Fin 3) (j : Fin k) : (s (i,j)).val ∈ last s ↔ i = 2 := by
  constructor
  · intro a
    obtain ⟨t,_,e⟩ := mem_image.mp a
    exact congrArg Prod.fst (s.injective (Subtype.ext e.symm))
  · rintro rfl
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma missing_last (v : Outside R) :
    (missing (last s) τ v).card = (K s τ 2 v).card := by
  symm
  refine card_bij (fun j _ => s (2,j)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(in_last s 2 j).mpr rfl,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ e => congrArg Prod.snd (s.injective e)
  · intro r hr
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    obtain ⟨_,a,b⟩ := mem_filter.mp hr
    rw [in_last] at a
    subst i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

abbrev PairPaint := Σ a : D s τ, Paint s τ 0 (a.val.2 0).val × Paint s τ 1 (a.val.2 1).val

def raw (a : PairPaint s τ) (i : Fin 3) : Fin k → G R :=
  if i = 0 then a.2.1.val else if i = 1 then a.2.2.val else fun _ => ⊥

def matching (a : PairPaint s τ) (r : R) :=
  raw s τ a (s.symm r).1 (s.symm r).2

lemma at_pair (a : PairPaint s τ) (i : Fin 3) (j : Fin k) :
    matching s τ a (s (i,j)) = raw s τ a i j := by
  unfold matching
  rw [s.symm_apply_apply]

lemma valid_raw (a : PairPaint s τ) (i : Fin 3) (hi : i ≠ 2) :
    Valid s τ i (a.1.val.2 i).val (raw s τ a i) := by
  fin_cases i
  · exact a.2.1.property
  · exact a.2.2.property
  exact (hi rfl).elim

lemma raw_edge (a : PairPaint s τ) {i j v w}
    (e : (matching s τ a (s (i,j))).Adj v w) :
    i ≠ 2 ∧ (a.1.val.2 i).val.Adj v w := by
  rw [at_pair] at e
  have hi : i ≠ 2 := by
    rintro rfl
    exact e
  exact ⟨hi,((valid_raw s τ a i hi).1 v w).mpr ⟨j,e⟩⟩

lemma pair_links (a : PairPaint s τ) :
    Links (last s) τ a.1.val.1.val (matching s τ a) := by
  refine ⟨a.1.val.1.property.1,?_,?_,?_,?_⟩
  · intro r v w e
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    exact (a.1.property.1 v w).mpr ⟨i,(raw_edge s τ a e).2⟩
  · intro r t v w e d
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨b,c⟩,rfl⟩ := s.surjective t
    obtain ⟨hi,g⟩ := raw_edge s τ a e
    have eq := a.1.property.2 i b v w g (raw_edge s τ a d).2
    subst b
    rw [at_pair] at e d
    rw [(valid_raw s τ a i hi).2.1 j c v w e d]
  · intro r v w e
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    have hi := (raw_edge s τ a e).1
    rw [at_pair] at e
    exact ⟨mt (in_last ..).mp hi,(valid_raw s τ a i hi).2.2.1 j v w e⟩
  · intro r hr
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [in_last] at hr
    rw [at_pair]
    exact (valid_raw s τ a i hr).2.2.2 j

def large_map (a : PairPaint s τ) : At (last s) τ := by
  have r : Rest a.1.val.1.val (matching s τ a) (a.1.val.2 2).val := by
    intro v w
    rw [remainder]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨u,t⟩ ⟨r,g⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      obtain ⟨hi,e⟩ := raw_edge s τ a g
      fin_cases i
      · exact u e
      · exact t e
      · exact hi rfl
    · intro g
      have aux (i) (hi : i ≠ (2 : Fin 3)) : ¬ (a.1.val.2 i).val.Adj v w := by
        intro e
        obtain ⟨j,hj⟩ := ((valid_raw s τ a i hi).1 v w).mp e
        exact g ⟨s (i,j),by rwa [at_pair]⟩
      exact ⟨aux 0 (by decide),aux 1 (by decide)⟩
  exact ⟨_,built_stage (last_sub s) (pair_links s τ a) r
    (fun v => ((a.1.val.2 2).property v).trans (missing_last s τ v).symm),assemble_realizes _ _ _⟩

lemma matching_inj {a b : PairPaint s τ} (e : a.1.val.1.val = b.1.val.1.val)
    (g : matching s τ a = matching s τ b) : a = b := by
  have eq (i) : raw s τ a i = raw s τ b i := by
    funext j
    rw [← at_pair,← at_pair,g]
  have first : a.2.1.val = b.2.1.val := eq 0
  have second : a.2.2.val = b.2.2.val := eq 1
  have edge (i) (hi : i ≠ (2 : Fin 3)) : a.1.val.2 i = b.1.val.2 i := by
    apply Subtype.ext
    ext v w
    rw [(valid_raw s τ a i hi).1,(valid_raw s τ b i hi).1,eq i]
  have E : a.1 = b.1 := by
    refine Subtype.ext (Prod.ext (Subtype.ext e) ?_)
    funext i
    by_cases h : i = 2
    · subst i
      apply Subtype.ext
      ext v w
      rw [remainder,remainder,e,edge 0 (by decide),edge 1 (by decide)]
    exact edge _ h
  rcases a with ⟨u,y⟩
  rcases b with ⟨v,z⟩
  change u = v at E
  subst v
  exact congrArg (Sigma.mk u) (Prod.ext (Subtype.ext first) (Subtype.ext second))

lemma large_inj : Function.Injective (large_map s τ) := by
  intro a b e
  have p := congrArg (fun t : At (last s) τ => insidePart R t.val) e
  have m := congrArg (fun t : At (last s) τ => linkGraph R t.val) e
  simp only [large_map,insidePart_assemble,linkGraph_assemble] at p m
  exact matching_inj s τ p m

lemma large_sur : Function.Surjective (large_map s τ) := by
  rintro ⟨B,h,a⟩
  have l := stage_links h a
  have r := rest h.pack a
  have d := residual_degree (last_sub s) h a
  have deg := links_degree l r d
  let M := linkGraph R B
  let P : Pack R := ⟨insidePart R B,l.pack,card_eq_level l.pack deg⟩
  have val (i : Fin 3) (hi : i ≠ 2) :
      Valid s τ i (groupGraph s M i) (fun j => M (s (i,j))) :=
    ⟨fun _ _ => Iff.rfl,fun _ _ _ _ u v => congrArg Prod.snd
      (s.injective (l.separate _ _ _ _ u v)),fun _ _ _ g => (l.support _ _ _ g).2,
      fun _ => l.perfect _ (mt (in_last ..).mp hi)⟩
  let T : ∀ i, Graph s τ i := fun i => if e : i = 2 then
    ⟨residual R B,fun v => (d v).trans (by rw [e,missing_last])⟩
    else ⟨_,valid_degree s τ (val i e)⟩
  have em (v w) (g : ∃ t, (M t).Adj v w) :
      (T 0).val.Adj v w ∨ (T 1).val.Adj v w := by
    obtain ⟨t,u⟩ := g
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective t
    have hi := (l.support _ _ _ u).1
    rw [in_last] at hi
    fin_cases i
    · exact .inl ⟨j,u⟩
    · exact .inr ⟨j,u⟩
    · exact (hi rfl).elim
  have part : Partition s τ P T := by
    constructor
    · intro v w
      constructor
      · intro u
        by_cases e : ∃ t, (M t).Adj v w
        · exact (em _ _ e).elim (fun g => ⟨0,g⟩) (fun g => ⟨1,g⟩)
        exact ⟨2,(r v w).mpr ⟨u,e⟩⟩
      · rintro ⟨i,g⟩
        fin_cases i
        · obtain ⟨j,gm⟩ := g
          exact l.avail _ _ _ gm
        · obtain ⟨j,gm⟩ := g
          exact l.avail _ _ _ gm
        · exact ((r v w).mp g).1
    · intro i j v w u g
      by_cases hi : i = 2 <;> by_cases hj : j = 2
      · exact hi.trans hj.symm
      · subst i
        rw [show (T j).val = groupGraph s M j by simp [T,hj]] at g
        obtain ⟨b,c⟩ := g
        exact (((r v w).mp u).2 ⟨_,c⟩).elim
      · subst j
        rw [show (T i).val = groupGraph s M i by simp [T,hi]] at u
        obtain ⟨b,c⟩ := u
        exact (((r v w).mp g).2 ⟨_,c⟩).elim
      · rw [show (T i).val = groupGraph s M i by simp [T,hi]] at u
        rw [show (T j).val = groupGraph s M j by simp [T,hj]] at g
        obtain ⟨b,c⟩ := u
        obtain ⟨t,e⟩ := g
        exact congrArg Prod.fst (s.injective (l.separate _ _ _ _ c e))
  let q : PairPaint s τ :=
    ⟨⟨(P,T),part⟩,⟨_,val 0 (by decide)⟩,⟨_,val 1 (by decide)⟩⟩
  have eq : matching s τ q = M := by
    funext t
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective t
    rw [at_pair]
    fin_cases i
    · rfl
    · rfl
    · ext v w
      change False ↔ (M (s (2,j))).Adj v w
      exact ⟨False.elim,fun u => (l.support _ _ _ u).1 ((in_last ..).mpr rfl)⟩
  refine ⟨q,Subtype.ext ?_⟩
  change assemble τ (insidePart R B) (matching s τ q) = B
  rw [eq]
  exact assemble_parts h.pack a

theorem large_count : (Fintype.card (At (last s) τ):ℝ) = pairSum s τ := by
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr
    (Equiv.ofBijective (large_map s τ) ⟨large_inj s τ,large_sur s τ⟩),Nat.card_sigma]
  simp only [Nat.card_prod,Nat.cast_sum,Nat.cast_mul]
  change (∑ x : D s τ, count s τ 0 (pair s τ x).val.1.val *
    count s τ 1 (pair s τ x).val.2.val) = _
  rw [fiber_sum s τ (fun p => count s τ 0 p.val.1.val * count s τ 1 p.val.2.val),pairSum]
  exact sum_congr rfl fun _ _ => mul_comm ..

end Large


open Real

section Means
variable (τ : ReservePattern R)
def lost (S : Finset (Fin n)) (τ : ReservePattern R) (v : Outside R) :=
  S.filter fun u => ∃ e, u ∈ e.val ∧ τ e = v

lemma lost_plus (hs : S ⊆ R) (v : Outside R) :
    (missing S τ v).card + (lost S τ v).card = S.card := by
  let U := S.filter fun u => ¬∃ e, u ∈ e.val ∧ τ e = v
  have a : (missing S τ v).map (Function.Embedding.subtype _) = U := by
    ext x
    simp only [mem_map,missing,mem_filter,mem_univ,true_and,U,palette,Set.mem_compl_iff,
      missed,Set.mem_ofPred_eq,Function.Embedding.subtype_apply]
    exact ⟨fun ⟨r,g,e⟩ => e ▸ g,fun g => ⟨⟨x,hs g.1⟩,g,rfl⟩⟩
  rw [← card_map (Function.Embedding.subtype _),a,add_comm]
  exact card_filter_add_card_filter_not _

lemma lost_at (S : Finset (Fin n)) (q : R.powersetCard 2) :
    lost S τ (τ q) = S ∩ q.val := by
  ext x
  simp only [lost,mem_filter,mem_inter,τ.injective.eq_iff,exists_eq_right]

lemma lost_le (S : Finset (Fin n)) (v : Outside R) : (lost S τ v).card ≤ 2 := by
  by_cases e : v ∈ Set.range τ
  · obtain ⟨q,rfl⟩ := e
    rw [lost_at]
    exact (card_le_card inter_subset_right).trans_eq (pair_card q)
  have h : lost S τ v = ∅ := by
    exact filter_eq_empty_iff.mpr fun _ _ ⟨q,_,a⟩ => e ⟨q,a⟩
  simp [h]

lemma lost_twice (hs : S ⊆ R) :
    (univ.filter fun v => (lost S τ v).card = 2).card = S.card.choose 2 := by
  let f : S.powersetCard 2 → R.powersetCard 2 := fun e =>
    ⟨e.val,mem_powersetCard.mpr ⟨(pair_subset e).trans hs,pair_card e⟩⟩
  have a : (univ.filter fun v => (lost S τ v).card = 2) =
      univ.image (fun e => τ (f e)) := by
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,g⟩
      obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (lost S τ v).card by omega)
      obtain ⟨q,_,rfl⟩ := (mem_filter.mp hu).2
      rw [lost_at] at g
      have a : S ∩ q.val = q.val := eq_of_subset_of_card_le inter_subset_right
        (by rw [g,pair_card])
      exact ⟨⟨q.val,mem_powersetCard.mpr ⟨inter_eq_right.mp a,pair_card q⟩⟩,mem_univ _,rfl⟩
    · rintro ⟨e,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      rw [lost_at,inter_eq_right.mpr (show (f e).val ⊆ S from pair_subset e),pair_card]
  have inj : Function.Injective (fun e => τ (f e)) := fun _ _ e =>
    Subtype.ext (congrArg (fun q : R.powersetCard 2 => q.val) (τ.injective e))
  rw [a,card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_powersetCard]

lemma lost_sum (hs : S ⊆ R) :
    ∑ v, (lost S τ v).card = S.card*(R.card-1) := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Outside R))) (t := S)
    (fun v r => ∃ e, r ∈ e.val ∧ τ e = v)
  unfold bipartiteAbove bipartiteBelow at e
  unfold lost
  rw [e]
  apply sum_const_nat
  intro r hr
  let f : ∀ y ∈ R.erase r, R.powersetCard 2 := fun y hy =>
    mkPair (hs hr) (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  symm
  rw [← card_erase_of_mem (hs hr)]
  refine card_bij (fun y hy => τ (f y hy)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,_,mem_insert_self ..,rfl⟩
  · intro y hy z hz e
    have a := τ.injective e
    have m : y ∈ (f z hz).val := a ▸ (show y ∈ (f y hy).val by simp [f,mkPair])
    exact mem_singleton.mp ((mem_insert.mp m).resolve_left (mem_erase.mp hy).1)
  · intro v hv
    obtain ⟨q,hq,rfl⟩ := (mem_filter.mp hv).2
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (by rw [pair_card]; norm_num : 1 < q.val.card) r
    exact ⟨y,mem_erase.mpr ⟨ne,pair_subset q hy⟩,congrArg τ
      (eq_mkPair (hs hr) (pair_subset q hy) ne.symm hq hy).symm⟩

def fac (k : ℕ) := log k.factorial
def dbl (L : ℕ) := log (L-1).doubleFactorial

lemma fac_step (k : ℕ) : fac (k+1) = fac k + log (k+1:ℕ) := by
  unfold fac
  rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity)
    (by exact_mod_cast (Nat.factorial_pos _).ne'),add_comm]

lemma fac_loss {k a b : ℕ} (hk : 2 ≤ k) (hab : a+b=k) (hb : b ≤ 2) :
    fac a = fac k - b*log k +
      (if b = 2 then (1:ℝ) else 0)*(log k-log (k-1:ℕ)) := by
  subst k
  interval_cases b
  · simp
  · rw [fac_step]
    push_cast
    norm_num
  · rw [show a+2 = a+1+1 by omega,fac_step,fac_step,Nat.add_sub_cancel]
    norm_num
    ring

lemma sum_factorials (hs : S ⊆ R) (hk : 2 ≤ S.card) :
    ∑ v, fac (missing S τ v).card =
      ((n:ℝ)-R.card)*fac S.card - S.card*((R.card:ℝ)-1)*log S.card +
        (S.card.choose 2:ℝ)*(log S.card-log (S.card-1:ℕ)) := by
  have r : 1 ≤ R.card := by have := card_le_card hs; omega
  have rn : R.card ≤ n := by simpa using card_le_univ R
  rw [sum_congr rfl (fun v _ => fac_loss hk (lost_plus τ hs v) (lost_le τ S v)),
    sum_add_distrib,sum_sub_distrib,sum_const,card_univ,card_outside,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul,← sum_mul,← Nat.cast_sum,lost_sum τ hs,sum_boole,lost_twice τ hs,
    Nat.cast_sub rn,Nat.cast_mul,Nat.cast_sub r,Nat.cast_one]
end Means


lemma dbl_step (n : ℕ) (hn : 0 < n) : dbl (n+2) = dbl n + log ((n:ℝ)+1) := by
  unfold dbl
  rw [show n+2-1 = n-1+2 by omega,Nat.doubleFactorial_add_two,
    show n-1+2 = n+1 by omega,Nat.cast_mul,log_mul (by positivity)
    (by exact_mod_cast (Nat.doubleFactorial_pos _).ne'),add_comm]
  push_cast
  rfl

lemma dbl_change {n : ℕ} (hn : 0 < n) (r : ℕ) :
    0 ≤ dbl (n+2*r) - dbl n - r*log n ∧
    dbl (n+2*r) - dbl n - r*log n ≤ 2*(r:ℝ)^2/n := by
  have np : (0:ℝ) < n := by positivity
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show n+2*(r+1) = n+2*r+2 by omega,dbl_step _ (by omega)]
    push_cast
    have a : log n ≤ log ((n:ℝ)+2*r+1) := log_le_log np (by linarith)
    have b := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+2*r+1)/n by positivity)
    rw [log_div (by positivity) np.ne'] at b
    constructor
    · linarith [ih.1]
    calc
      _ ≤ 2*(r:ℝ)^2/n + (((n:ℝ)+2*r+1)/n - 1) := by linarith [ih.2]
      _ ≤ _ := by field_simp; linarith

lemma dbl_cancel {L k : ℕ} (hl : 0 < L) (hk : 0 < k) :
    |(k:ℝ)*(dbl (L+4*k)-dbl L) - (dbl (k*(L+4*k))-dbl (k*L)) +
      2*(k:ℝ)^2*log k| ≤ 8*(k:ℝ)^3/L := by
  obtain ⟨a,b⟩ := dbl_change hl (2*k)
  obtain ⟨c,d⟩ := dbl_change (Nat.mul_pos hk hl) (2*k^2)
  rw [show L+4*k = L+2*(2*k) by ring,show k*(L+2*(2*k)) = k*L+2*(2*k^2) by ring]
  push_cast at a b c d
  rw [log_mul (by positivity) (by positivity)] at c d
  have e : 2*(2*(k:ℝ)^2)^2/(k*L) = 8*(k:ℝ)^3/L := by field_simp; ring
  have f : (k:ℝ)*(2*(2*(k:ℝ))^2/L) = 8*(k:ℝ)^3/L := by ring
  rw [abs_le]
  constructor
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) a,d,e]
  · linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k),c,f]

def spanSize (n h : ℕ) := n+1-2*h
def logPalette (S : Finset (Fin n)) (τ : ReservePattern R) :=
  let L := spanSize n R.card
  (∑ v, fac (missing S τ v).card) + S.card*dbl L - dbl (S.card*L) + ((S.card:ℝ)-1)/4

theorem logPalette_change (hs : S ⊆ R) (hk : 2 ≤ S.card) (hr : R.card = 3*S.card)
    (hl : 0 < spanSize n R.card) (τ : ReservePattern R) (u : ReservePattern S) :
    |logPalette S u - logPalette S τ - ((2:ℝ)*S.card)*fac S.card| ≤
      8*(S.card:ℝ)^3/spanSize n R.card := by
  have e : spanSize n S.card = spanSize n R.card + 4*S.card := by
    unfold spanSize at *
    omega
  unfold logPalette
  dsimp only
  rw [sum_factorials u (Subset.refl _ ) hk,sum_factorials τ hs hk,e]
  have q : (R.card:ℝ) = 3*S.card := by exact_mod_cast hr
  have t := dbl_cancel hl (show 0 < S.card by omega)
  rw [q]
  convert t using 2
  ring

def pinnedGraphs (τ : ReservePattern R) :=
  univ.filter fun G : SimpleGraph (Outside R) => ∀ v, G.degree v = dStar τ v

def randomMean (τ : ReservePattern R) : ℚ :=
  (∑ G ∈ pinnedGraphs τ, (col τ G:ℚ)) / (pinnedGraphs τ).card

def U (τ : ReservePattern R) : ℚ :=
  (((Fintype.card (Fin n) - R.card).descFactorial (R.card.choose 2) : ℕ):ℚ) *
    aI R * pinProb τ * randomMean τ

/-- Proposition 5.1 first moment, in logarithmic form on the two actual classes. -/
structure PaletteMean {k : ℕ} (s : Split R k) (u : ReservePattern (last s)) (δ : ℝ) : Prop where
  small_pos : 0 < (randomMean u:ℝ)
  small : |log (randomMean u:ℝ) - logPalette (last s) u| ≤ δ
  large_pos : ∀ τ : ReservePattern R, 0 < c s τ 2
  large : ∀ τ : ReservePattern R, |log (c s τ 2) - logPalette (last s) τ| ≤ δ

lemma log_U (u : ReservePattern S) (hp : 0 < QH u) (hc : 0 < (randomMean u:ℝ)) :
    0 < (stages S S).card ∧ 0 < (U u:ℝ) ∧
    log (U u:ℝ) = log (randomMean u:ℝ) + log (stages S S).card := by
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hp
  have pn : Nonempty (PinnedPacking u) := ⟨(patternEquiv u b).1⟩
  have tn : Nonempty (ReservePattern S) := ⟨u⟩
  have sp : 0 < (stages S S).card := by rw [base_count u]; positivity
  have ap : 0 < aI S := lt_of_lt_of_le (Fintype.card_pos (α := PinnedPacking u))
    (Fintype.card_subtype_le _)
  have e : (U u:ℝ) = (randomMean u:ℝ) * (stages S S).card := by
    rw [U,pinProb,base_count u,card_reservePattern]
    push_cast
    field_simp
  rw [e,log_mul hc.ne' (by positivity)]
  exact ⟨sp,by positivity,rfl⟩


lemma log_bound {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hs : t ≤ 1/2)
    (h : |b-a| ≤ t*a) : 0 < b ∧ |log b - log a| ≤ 2*t := by
  obtain ⟨e,f⟩ := abs_le.mp h
  have hb : 0 < b := by nlinarith
  have l := log_le_sub_one_of_pos (div_pos ha hb)
  have u := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at l
  rw [log_div hb.ne' ha.ne'] at u
  have h1 : a/b ≤ 1+2*t := by
    rw [div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left (show a/2 ≤ b by nlinarith) ht]
  have h2 : b/a ≤ 1+t := (div_le_iff₀ ha).mpr (by linarith)
  rw [abs_le]
  exact ⟨hb,by constructor <;> linarith⟩

lemma sum_compare {I : Type} [Fintype I] {f g : I → ℝ} {t : ℝ}
    (a : 0 < ∑ i, g i) (h : ∀ i, exp (-t)*g i ≤ f i ∧ f i ≤ exp t*g i) :
    0 < ∑ i, f i ∧ |log (∑ i, f i) - log (∑ i, g i)| ≤ t := by
  have l := sum_le_sum (s := univ) fun i _ => (h i).1
  have u := sum_le_sum (s := univ) fun i _ => (h i).2
  rw [← mul_sum] at l u
  have b := (mul_pos (exp_pos _) a).trans_le l
  have le := log_le_log (mul_pos (exp_pos _) a) l
  have ue := log_le_log b u
  rw [log_mul (exp_pos _).ne' a.ne',log_exp] at le ue
  exact ⟨b,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma compare_exp {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |log b - log a| ≤ t) :
    exp (-t)*a ≤ b ∧ b ≤ exp t*a := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have l' := exp_le_exp.mpr (show -t+log a ≤ log b by linarith)
  have u' := exp_le_exp.mpr (show log b ≤ t+log a by linarith)
  rw [exp_add,exp_log ha,exp_log hb] at l' u'
  exact ⟨l',u'⟩

lemma cost_mono {a b : ℕ} (h : a ≤ b) : cost a ≤ cost b :=
  Nat.mul_le_mul (Nat.choose_le_choose 2 h) (by omega)

def rootRate (n r : ℕ) : ℝ := (cost r:ℝ) / ((n:ℝ)-r)

lemma packing_change (hs : S ⊆ R) (hn : R.card < n)
    (he : rootRate n R.card ≤ 1/2) (hp : 0 < (stages S S).card) :
    0 < (stages S R).card ∧
    |log (stages S R).card - log (stages S S).card -
      ((R.card:ℝ)-S.card)*fac S.card| ≤ 2*((R.card:ℝ)-S.card)*rootRate n R.card := by
  let e := rootRate n R.card
  have nn : (R.card:ℝ) < n := by exact_mod_cast hn
  have dn := sub_pos.mpr nn
  have dp : 0 ≤ e := div_nonneg (by positivity) dn.le
  suffices ∀ T : Finset (Fin n), S ⊆ T → T ⊆ R → 0 < (stages S T).card ∧
      |log (stages S T).card - log (stages S S).card -
        ((T.card:ℝ)-S.card)*fac S.card| ≤ 2*((T.card:ℝ)-S.card)*e from
    this R hs (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro st tr
    by_cases eq : T = S
    · subst T; simp [hp]
    have u : (T \ S).Nonempty := sdiff_nonempty.mpr (fun a => eq (Subset.antisymm a st))
    obtain ⟨x,hx⟩ := u
    obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
    let J := T.erase x
    have sj : S ⊆ J := subset_erase.mpr ⟨st,xs⟩
    have jt : J ⊂ T := erase_ssubset xt
    have jr := jt.1.trans tr
    obtain ⟨p,g⟩ := ih J jt sj jr
    have eqt : insert x J = T := insert_erase xt
    have size : T.card = J.card + 1 := by rw [← eqt,card_insert_of_notMem (notMem_erase _ _)]
    have step := stage_step sj (show x ∉ J from notMem_erase _ _)
    rw [eqt] at step
    let a := ((stages S J).card:ℝ)*S.card.factorial
    let b := ((stages S T).card:ℝ)
    have ap : 0 < a := mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos _)
    have c : b ≤ a := by unfold a b; exact_mod_cast step.1
    have d : (Jᶜ.card:ℝ)*a ≤ Jᶜ.card*b + cost J.card*a := by
      unfold a b
      exact_mod_cast step.2
    have rr := card_le_card jr
    have lo : (n:ℝ)-R.card ≤ Jᶜ.card := by
      rw [card_compl,Fintype.card_fin,Nat.cast_sub (by omega)]
      gcongr
    have bound : |b-a| ≤ e*a := by
      rw [abs_of_nonpos (sub_nonpos.mpr c),neg_sub]
      unfold e rootRate
      rw [div_mul_eq_mul_div,le_div_iff₀ dn]
      calc
        _ ≤ (a-b)*Jᶜ.card := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr c)
        _ ≤ cost J.card*a := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cost_mono rr) ap.le
    obtain ⟨bp,be⟩ := log_bound ap dp he bound
    have loga : log a = log (stages S J).card + fac S.card :=
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos _).ne')
    rw [loga] at be
    refine ⟨by unfold b at bp; exact_mod_cast bp,?_⟩
    rw [size,Nat.cast_add,Nat.cast_one,abs_le]
    obtain ⟨g₁,g₂⟩ := abs_le.mp g
    obtain ⟨b₁,b₂⟩ := abs_le.mp be
    unfold b at b₁ b₂
    constructor <;> linarith


lemma at_le (hs : S ⊆ R) (τ u : ReservePattern R) :
    Fintype.card (At S τ) ≤ Fintype.card (At S u) := by
  obtain ⟨p,hp⟩ := exists_perm_comp (patternPoints τ) (patternPoints u)
  have f (x) (hx : x ∈ R) : p x = x := hp (.inl ⟨x,hx⟩)
  have g (e) : p (τ e).val = (u e).val := hp (.inr e)
  have m (T) (ht : T ⊆ R) (x) : p x ∈ T ↔ x ∈ T := by
    constructor
    · intro a
      exact (p.injective (f (p x) (ht a))) ▸ a
    · intro a
      rwa [f x (ht a)]
  have a (b : At S τ) : Realizes u (relabel p b.val) := by
    intro e
    have t : e.val.map p.toEmbedding = e.val := by
      ext x
      rw [mem_map]
      exact ⟨fun ⟨v,hv,eq⟩ => (show x = v from eq.symm.trans (f _ (pair_subset e hv))).symm ▸ hv,
        fun hx => ⟨x,hx,f _ (pair_subset e hx)⟩⟩
    have e' := (map_mem_relabel p).mpr (b.property.2 e)
    rw [patternBlock,map_insert,t,Equiv.toEmbedding_apply,g] at e'
    exact e'
  exact Fintype.card_le_of_injective
    (fun b : At S τ => (⟨relabel p b.val,stage_move p (m R (Subset.refl _)) (m S hs)
      b.property.1,a b⟩ : At S u))
    (fun _ _ e => Subtype.ext ((relabel p).injective (congrArg Subtype.val e)))

variable {k : ℕ} (s : Split R k)

include s in
lemma split_card : R.card = 3*k := by
  have a := Fintype.card_congr s
  simpa using a.symm

lemma large_total (τ : ReservePattern R) :
    ((stages (last s) R).card:ℝ) = Fintype.card (ReservePattern R) * pairSum s τ := by
  rw [stage_count,← large_count]
  have e (u : ReservePattern R) (_ : u ∈ univ) :
      Fintype.card (At (last s) u) = Fintype.card (At (last s) τ) :=
    Nat.le_antisymm (at_le (last_sub s) _ _) (at_le (last_sub s) _ _)
  rw [sum_congr rfl e,sum_const,card_univ,smul_eq_mul,Nat.cast_mul]

def reserveError (n k : ℕ) (δ : ℝ) :=
  2*δ + 8*(k:ℝ)^3/spanSize n (3*k) + 4*k*rootRate n (3*k)

theorem comparison_fixed {δ : ℝ} {u : ReservePattern (last s)}
    (h : PaletteMean s u δ) (hp : 0 < QH u) (hk : 2 ≤ k)
    (hn : 6*k < n) (he : rootRate n (3*k) ≤ 1/2) (τ : ReservePattern R) :
    let a := (Fintype.card (ReservePattern R):ℝ) * (c s τ 0 * pairSum s τ)
    0 < (U u:ℝ) ∧ 0 < a ∧ |log a - log (U u:ℝ)| ≤ reserveError n k δ := by
  obtain ⟨sp,up,eu⟩ := log_U u hp h.small_pos
  have r := split_card s
  have l := last_card s
  have hl : 0 < spanSize n R.card := by unfold spanSize; omega
  obtain ⟨zp,ep⟩ := packing_change (last_sub s) (by omega) (by rwa [r]) sp
  have d := logPalette_change (last_sub s) (by omega) (by omega) hl τ u
  have c0 : c s τ 0 = c s τ 2 := (c_eq s τ 2).symm
  have z : (Fintype.card (ReservePattern R):ℝ)*(c s τ 0 * pairSum s τ) =
      c s τ 2 * (stages (last s) R).card := by rw [c0,large_total s τ]; ring
  dsimp only
  rw [z,log_mul (h.large_pos τ).ne' (by positivity),eu]
  refine ⟨up,mul_pos (h.large_pos τ) (by positivity),?_⟩
  rw [l,r,Nat.cast_mul,Nat.cast_ofNat] at ep
  rw [l,r] at d
  obtain ⟨a,b⟩ := abs_le.mp ep
  obtain ⟨c,d'⟩ := abs_le.mp d
  obtain ⟨e,f⟩ := abs_le.mp h.small
  obtain ⟨g,j⟩ := abs_le.mp (h.large τ)
  unfold reserveError
  rw [abs_le]
  constructor <;> linarith

def combined := ∑ τ : ReservePattern R, c s τ 0 * pairSum s τ

/-- Proposition 6.3. The finite log error is uniform in the full pattern. -/
theorem proposition63 {δ : ℝ} {u : ReservePattern (last s)}
    (h : PaletteMean s u δ) (hp : 0 < QH u) (hk : 2 ≤ k)
    (hn : 6*k < n) (he : rootRate n (3*k) ≤ 1/2) (τ : ReservePattern R) :
    0 < combined s ∧ |log (combined s) - log (U u:ℝ)| ≤ reserveError n k δ := by
  have : Nonempty (ReservePattern R) := ⟨τ⟩
  have a := (comparison_fixed s h hp hk hn he τ).1
  let m := (Fintype.card (ReservePattern R):ℝ)
  have mp : 0 < m := by unfold m; positivity
  have e : (∑ _ : ReservePattern R, (U u:ℝ)/m) = (U u:ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ mp.ne'
  rw [← e] 
  apply sum_compare (by rw [e]; exact a)
  intro t
  obtain ⟨ap,bp,d⟩ := comparison_fixed s h hp hk hn he t
  obtain ⟨l,r⟩ := compare_exp ap bp d
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ mp,mul_comm _ m]
    exact l
  · rw [← mul_div_assoc,le_div_iff₀ mp,mul_comm _ m]
    exact r


section PairInput
open Colour.Disjoint
variable (τ : ReservePattern R)

lemma outside_degree (v : Outside R) (hv : v ∉ exceptional τ) (b : Bool) :
    deg s τ b v = k := by
  have e : K s τ (index b) v = univ := by
    apply eq_univ_of_forall
    intro j
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨e,_,eq⟩
    exact hv (mem_map.mpr ⟨e,mem_univ _,eq⟩)
  rw [deg,e,card_univ,Fintype.card_fin]

lemma degree_range (v : Outside R) (b : Bool) : deg s τ b v ≤ k ∧ k ≤ deg s τ b v + 2 := by
  have a := card_le_univ (K s τ (index b) v)
  rw [Fintype.card_fin] at a
  refine ⟨a,?_⟩
  by_cases h : v ∈ exceptional τ
  · obtain ⟨e,_,rfl⟩ := mem_map.mp h
    let U := (K s τ (index b) (τ e))ᶜ
    have sub : U.image (fun j => (s (index b,j)).val) ⊆ e.val := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have m : τ e ∈ missed τ (s (index b,j)) := by
        by_contra hn
        exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hn⟩)
      obtain ⟨q,a,d⟩ := m
      rwa [τ.injective d] at a
    have g := card_le_card sub
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd
      (s.injective (Subtype.ext h))),pair_card] at g
    unfold U at g
    rw [card_compl,Fintype.card_fin] at g
    unfold deg
    omega
  rw [outside_degree s τ v h]
  omega

/-- Only scalar size tests remain after specialization of the tuple law. -/
structure PairRange (n k : ℕ) (δ : ℝ) : Prop where
  low : 2 ≤ k
  order : 8 * slack ((3*k).choose 2) (3*k) ≤ n - 3*k
  error_le : error (n-3*k) ((3*k).choose 2) (3*k) ≤ δ
  nonneg : 0 ≤ δ
  small : δ ≤ 1/8
  room : 0 < ((n-3*k:ℕ):ℝ)*(k-2:ℝ) - 20*(k:ℝ)^2
  rare : (((3*k).choose 2:ℕ):ℝ)^2*k^2 ≤
    δ * (((n-3*k:ℕ):ℝ)*(k-2:ℝ) - 20*(k:ℝ)^2)

theorem pair_setting [Nonempty (D s τ)] {δ : ℝ} (h : PairRange n k δ) :
    Setting (exceptional τ) (deg s τ) ⊥ k k 2 δ := by
  have card : (exceptional τ).card = (3*k).choose 2 := by
    rw [exceptional,card_map,card_univ,Fintype.card_coe,card_powersetCard,split_card s]
  have num : Fintype.card (Outside R) = n-3*k := by rw [card_outside,Fintype.card_fin,split_card s]
  refine ⟨fun b => ?_,?_,?_⟩
  · have lb : ((n-3*k:ℕ):ℝ)*(k-2:ℝ) ≤ Local.degSum (deg s τ b) := by
      have a : ∀ v, (k:ℝ)-2 ≤ deg s τ b v := by
        intro v
        rw [sub_le_iff_le_add]
        exact_mod_cast (degree_range s τ v b).2
      simpa only [sum_const,card_univ,num,nsmul_eq_mul,Local.degSum] using
        (sum_le_sum (s := univ) fun v _ => a v)
    have ub : ((n-3*k:ℕ):ℝ)*(k-2:ℝ) - 20*(k:ℝ)^2 ≤
        Local.degSum (deg s τ b) - 4*(3+2)*(k:ℝ)^2 := by linarith
    have e := (tupleEquiv s τ).symm (pair s τ (Classical.choice inferInstance))
    refine ⟨⟨e.val b⟩,fun v => (degree_range s τ v b).1,
      fun x hx y hy => (outside_degree s τ x hx b).trans (outside_degree s τ y hy b).symm,
      ⟨?_,?_⟩,by norm_num,by exact_mod_cast h.low,h.room.trans_le ub,?_⟩
    · intro v
      simp [Local.forbDeg]
    · intro v
      obtain ⟨a,c⟩ := degree_range s τ v b
      have e : (deg s τ b v:ℝ) ≤ k := by exact_mod_cast a
      have f : (k:ℝ) ≤ deg s τ b v + 2 := by exact_mod_cast c
      rw [abs_le]
      constructor <;> linarith
    · rw [card]
      exact h.rare.trans (mul_le_mul_of_nonneg_left ub h.nonneg)
  · intro v
    simp
  · rw [Fintype.card_bool,show k+2*k = 3*k by omega]
    exact ⟨by rw [card,num]; exact h.order,by rw [card,num]; exact h.error_le,h.small,h.nonneg⟩

end PairInput


lemma pattern_log (τ : ReservePattern R) (ha : n%6 = 1 ∨ n%6 = 3)
    {ρ : ℝ} (hr : (varrho n R.card:ℝ) ≤ ρ) (he : ρ ≤ 1/2) :
    0 < QH τ ∧ |log (stsCount n) - log (QH τ) - log (Fintype.card (ReservePattern R))| ≤ 2*ρ := by
  have hn : (0:ℝ) < stsCount n := by exact_mod_cast Existence.kirkman_existence n ha
  have : Nonempty (ReservePattern R) := ⟨τ⟩
  have eq : Fintype.card (ReservePattern R) = (n-R.card).descFactorial (R.card.choose 2) := by
    rw [card_reservePattern,Fintype.card_fin]
  obtain ⟨a,b⟩ := pattern_bounds τ
  rw [← eq] at a b
  let q := (Fintype.card (ReservePattern R):ℝ)*QH τ
  have l : (1-(varrho n R.card:ℝ))*stsCount n ≤ q := by unfold q; exact_mod_cast a
  have u : q ≤ stsCount n := by unfold q; exact_mod_cast b
  have e := mul_le_mul_of_nonneg_right hr hn.le
  have hp : 0 < QH τ := QH_pos τ ha (by
    have a : (varrho n R.card:ℝ) < 1 := by linarith
    exact_mod_cast a)
  have d : 0 ≤ ρ := by
    apply nonneg_of_mul_nonneg_left _ hn
    linarith
  have g := (log_bound (b := q) hn d he (by rw [abs_le]; constructor <;> linarith [mul_nonneg d hn.le])).2
  unfold q at g
  rw [log_mul (by positivity) (by positivity)] at g
  refine ⟨hp,?_⟩
  rw [abs_le] at g ⊢
  constructor <;> linarith

lemma reduction_log (τ : ReservePattern R) [Nonempty (D s τ)]
    (hq : 0 < QH τ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/18)
    (h4 : uExp (fun p => g s τ p ^ 4) ≤ 1+t^2)
    (hy : Colour.Disjoint.TupleMoments (Reduction.y s τ) (t^2)) :
    0 < c s τ 0 * pairSum s τ ∧
      |log (QH τ) - log (c s τ 0 * pairSum s τ)| ≤ 24*t := by
  have : Nonempty (Q s τ) := Nonempty.map (pair s τ) inferInstance
  have hc := c_pos s τ hq 0
  have hw := w_pos s τ
  let A := c s τ 0 ^ 3 * Fintype.card (Q s τ) * w s τ
  have ap : 0 < A := by unfold A; positivity
  have helper {b r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (a : |b/A-1| ≤ r) :
      0 < b ∧ |log b - log A| ≤ 2*r := by
    apply log_bound ap hr hr'
    rwa [div_sub_one ap.ne',abs_div,abs_of_pos ap,div_le_iff₀ ap] at a
  obtain ⟨a,b⟩ := proposition62 s τ hq ht (by linarith) h4 hy
  obtain ⟨_,l⟩ := helper (by positivity) (by linarith) a
  obtain ⟨p,d⟩ := helper (by positivity) (by linarith) b
  refine ⟨p,?_⟩
  rw [abs_le] at l d ⊢
  constructor <;> linarith

def totalError (n k : ℕ) (ρ t δ : ℝ) := 2*ρ + 24*t + reserveError n k δ

/-- Corollary 6.4 before the ledger. The host and palette errors may be taken
arbitrarily small in the joint range, with no uniformity assumption over patterns. -/
theorem corollary64 (τ : ReservePattern R) (u : ReservePattern (last s))
    {t δ ρ : ℝ} (ht : 0 < t) (ht' : t ≤ 1/18) (ha : n%6 = 1 ∨ n%6 = 3)
    (hr : (varrho n R.card:ℝ) ≤ ρ) (he : ρ ≤ 1/2) (hu : varrho n (last s).card < 1)
    (hn : 6*k < n) (hc : rootRate n (3*k) ≤ 1/2) (hm : PaletteMean s u δ)
    (hs : PairRange n k ((t^2/36)^2))
    (h₁ : Colour.Disjoint.PaletteMoments (f s τ 0) ((t^2/36)^2))
    (h₂ : Colour.Disjoint.PaletteMoments (f s τ 1) ((t^2/36)^2))
    (h4 : uExp (fun p => g s τ p ^ 4) ≤ 1+t^2) :
    0 < (U u:ℝ) ∧ |log (stsCount n) - log (U u:ℝ)| ≤ totalError n k ρ t δ := by
  obtain ⟨hq,pat⟩ := pattern_log τ ha hr he
  have : Nonempty (D s τ) := Fintype.card_pos_iff.mp (d_pos s τ ha (by
    have e : (varrho n R.card:ℝ) < 1 := by linarith
    exact_mod_cast e))
  have pairM := tuple_bridge s τ (by positivity : 0 < t^2/36) (pair_setting s τ hs) h₁ h₂
  rw [show 36*(t^2/36) = t^2 by ring] at pairM
  obtain ⟨cp,a⟩ := reduction_log s τ hq ht ht' h4 pairM
  obtain ⟨up,_,b⟩ := comparison_fixed s hm (QH_pos u ha hu) hs.low hn hc τ
  have : Nonempty (ReservePattern R) := ⟨τ⟩
  rw [log_mul (by positivity) cp.ne'] at b
  refine ⟨up,?_⟩
  unfold totalError
  rw [abs_le] at pat a b ⊢
  constructor <;> linarith

theorem ledger_log {u : ReservePattern S} {L ε η : ℝ}
    (h : |log (stsCount n) - log (U u:ℝ)| ≤ ε)
    (ledger : |log (U u:ℝ) - L| ≤ η) :
    |log (stsCount n) - L| ≤ ε+η :=
  (abs_sub_le _ _ _).trans (add_le_add h ledger)

theorem ledger_ratio {u : ReservePattern S} {τ : ReservePattern R} {L ε η θ : ℝ}
    (ha : n%6 = 1 ∨ n%6 = 3)
    (h : |log (stsCount n) - log (U u:ℝ)| ≤ ε)
    (small : |log (U u:ℝ) - L| ≤ η)
    (big : 0 < (U τ:ℝ) ∧ |log (U τ:ℝ) - L| ≤ θ)
    (room : ε+η+θ ≤ 1) :
    |(stsCount n:ℝ)/(U τ:ℝ)-1| ≤ 2*(ε+η+θ) := by
  have p : (0:ℝ) < stsCount n := by exact_mod_cast Existence.kirkman_existence n ha
  have e := ledger_log h small
  have b := big.2
  have l : |log ((stsCount n:ℝ)/(U τ:ℝ))| ≤ ε+η+θ := by
    rw [log_div p.ne' big.1.ne',abs_le]
    rw [abs_le] at e b
    constructor <;> linarith
  have g := Real.abs_exp_sub_one_sub_id_le (l.trans room)
  rw [exp_log (div_pos p big.1)] at g
  have a := abs_sub_le (stsCount n/(U τ:ℝ)-1) (log (stsCount n/(U τ:ℝ))) 0
  rw [sub_zero,sub_zero] at a
  have le := l.trans room
  nlinarith [abs_nonneg (log (stsCount n/(U τ:ℝ))),sq_abs (log (stsCount n/(U τ:ℝ)))]


section Adapter
open Colour

/-- The single input supplied by Colour.Moments.palette_moments at merge time. -/
structure Proposition51 : Prop where
  bounds : ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {P : V → Finset I} {L C : ℕ}, Palette.Class P L C → 152 ≤ Fintype.card I →
    C ≤ Fintype.card I → (Fintype.card I)^100 ≤ Fintype.card V →
    |Palette.meanCol P / (Palette.prefactor P L * exp (((Fintype.card I:ℝ)-1)/4)) - 1|
      ≤ 4/((Fintype.card I:ℝ)-1)^2 ∧
    |Palette.ratio P - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2

lemma count_eq (τ : ReservePattern R) (i : Fin 3) (T : G R) :
    count s τ i T = (Palette.col (K s τ i) T:ℝ) := by
  unfold count Palette.col
  apply congrArg Nat.cast
  apply Nat.card_congr
  refine (Equiv.refl _).subtypeEquiv fun M => ?_
  simp [Valid,Palette.IsColouring,K]

lemma mean_eq (τ : ReservePattern R) (i : Fin 3) :
    c s τ i = Palette.meanCol (K s τ i) := by
  unfold c
  simp_rw [count_eq]
  rfl

lemma reserve_eq (u : ReservePattern S) :
    (randomMean u:ℝ) = Palette.meanCol (Palette.reserve u) := by
  let e : ↥(pinnedGraphs u) ≃ Palette.Graph (Palette.reserve u) :=
    (Equiv.refl _).subtypeEquiv (by
      intro G
      rw [pinnedGraphs,mem_filter,and_iff_right (mem_univ _)]
      exact forall_congr' fun v => by
        simp only [Equiv.refl_apply,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
          Palette.reserve_degree])
  have h : (pinnedGraphs u).card = Fintype.card (Palette.Graph (Palette.reserve u)) :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  rw [randomMean,Palette.meanCol,uExp]
  push_cast
  rw [h,← sum_coe_sort]
  congr 1
  exact Fintype.sum_equiv e _ _ fun g => by rw [Palette.reserve_col]; rfl

lemma span_eq (hh : 0 < R.card) (hn : 2*R.card ≤ n) :
    Fintype.card (Outside R) - (R.card-1) = spanSize n R.card := by
  rw [card_outside,Fintype.card_fin,spanSize]
  omega

lemma palette_class (τ : ReservePattern R) (i : Fin 3) (hk : 2 ≤ k) (hn : 6*k < n)
    (he : Even (spanSize n (3*k))) :
    Palette.Class (K s τ i) (spanSize n R.card) 9 := by
  have r := split_card s
  have size (v : Outside R) : k-2 ≤ (K s τ i v).card := by
    have e := K_perm s τ (Equiv.swap i 0) i
    have a : K s τ 0 (σ s τ (Equiv.swap i 0) v) = K s τ i v := by
      ext j
      simpa only [K,mem_filter,mem_univ,true_and,Equiv.swap_apply_left] using e j v
    rw [← a]
    exact Nat.sub_le_iff_le_add.mpr ((degree_range s τ (σ s τ (Equiv.swap i 0) v) false).2.trans_eq (by
      unfold deg index
      simp [add_comm]))
  refine ⟨by simpa using size,?_,?_,by rwa [r],?_⟩
  · have sub : Palette.exceptional (K s τ i) ⊆ exceptional τ := by
      intro v hv
      by_contra h
      apply (mem_filter.mp hv).2
      apply eq_univ_of_forall
      intro j
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rintro ⟨e,_,eq⟩
      exact h (mem_map.mpr ⟨_,mem_univ _,eq⟩)
    apply (card_le_card sub).trans
    rw [exceptional,card_map,card_univ,Fintype.card_coe,card_powersetCard,r,Fintype.card_fin,
      Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left _ (Nat.sub_le (3*k) 1)).trans_eq (by ring))
  · intro j
    have e : Palette.support (K s τ i) j = Palette.support (Palette.reserve τ) (s (i,j)) := by
      ext; simp [Palette.support,K,Palette.reserve]
    rw [e,Palette.reserve_support,span_eq (by omega) (by omega)]
  · rw [card_outside,Fintype.card_fin,Fintype.card_fin,spanSize]
    omega

def meanErr (k : ℕ) := 8/((k:ℝ)-1)^2
def secondErr (k : ℕ) := 1/(6*((k:ℝ)-1)) + 7/((k:ℝ)-1)^2

lemma log_mean {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {P : V → Finset I} {L C : ℕ} (h : Proposition51) (a : Palette.Class P L C)
    (hk : 152 ≤ Fintype.card I) (hc : C ≤ Fintype.card I)
    (hn : (Fintype.card I)^100 ≤ Fintype.card V) :
    0 < Palette.meanCol P ∧
    |log (Palette.meanCol P) - ((∑ v, fac (P v).card) + Fintype.card I*dbl L -
      dbl (Fintype.card I*L) + ((Fintype.card I:ℝ)-1)/4)| ≤ meanErr (Fintype.card I) := by
  let m := Palette.prefactor P L * exp (((Fintype.card I:ℝ)-1)/4)
  have ap (v) : (0:ℝ) < (P v).card.factorial := by exact_mod_cast Nat.factorial_pos _
  have bp : (0:ℝ) < (L-1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have fp : (0:ℝ) < (Palette.D P-1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have aa : (0:ℝ) < ∏ v, ((P v).card.factorial:ℝ) := prod_pos fun _ _ => ap _
  have e : m = (∏ v, ((P v).card.factorial:ℝ)) * ((L-1).doubleFactorial:ℝ)^Fintype.card I /
      ((Palette.D P-1).doubleFactorial:ℝ)*exp (((Fintype.card I:ℝ)-1)/4) := by
    simp [m,Palette.prefactor,Palette.A,Palette.B,Palette.F]
  have mp : 0 < m := by rw [e]; positivity
  have eq : log m = (∑ v, fac (P v).card) + Fintype.card I*dbl L -
      dbl (Fintype.card I*L) + ((Fintype.card I:ℝ)-1)/4 := by
    rw [e,log_mul (by positivity) (by positivity),log_exp,
      log_div (by positivity) fp.ne',log_mul aa.ne' (by positivity),log_pow,
      log_prod (fun v _ => (ap v).ne'),Palette.total a]
    rfl
  have rate : 4/((Fintype.card I:ℝ)-1)^2 ≤ 1/2 := by
    have t : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have l := (h.bounds a hk hc hn).1
  change |Palette.meanCol P/m-1| ≤ _ at l
  rw [div_sub_one mp.ne',abs_div,abs_of_pos mp,div_le_iff₀ mp] at l
  have d := log_bound mp (by positivity) rate l
  rw [eq,show 2*(4/((Fintype.card I:ℝ)-1)^2) = meanErr (Fintype.card I) by
    unfold meanErr; ring] at d
  exact d

theorem paletteMean_of_bounds (h : Proposition51) (u : ReservePattern (last s))
    (hk : 152 ≤ k) (hn : 6*k < n) (hr : k^100 ≤ n-3*k) (ha : n%6 = 1 ∨ n%6 = 3) :
    PaletteMean s u (meanErr k) := by
  have l := last_card s
  have r := split_card s
  have he : Even (spanSize n (3*k)) := by rw [Nat.even_iff]; unfold spanSize; omega
  have e : Fintype.card (Outside (last s)) - ((last s).card-1) = spanSize n (last s).card :=
    span_eq (by omega) (by omega)
  have a := Palette.reserve_class u (by rw [e,Nat.even_iff]; unfold spanSize; omega)
  have b := log_mean h a (by rw [Fintype.card_coe]; omega)
    (by rw [Fintype.card_coe]; omega) (by rw [card_outside,Fintype.card_fin,Fintype.card_coe,l]; omega)
  rw [← reserve_eq,e,Fintype.card_coe,l] at b
  have big (τ : ReservePattern R) :
      0 < c s τ 2 ∧ |log (c s τ 2)-logPalette (last s) τ| ≤ meanErr k := by
    rw [mean_eq]
    have p := palette_class s τ 2 (by omega) hn he
    have g := log_mean h p (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
      (by rwa [Fintype.card_fin,card_outside,Fintype.card_fin,r])
    simpa only [Fintype.card_fin,logPalette,missing_last,l] using g
  refine ⟨b.1,?_,fun τ => (big τ).1,fun τ => (big τ).2⟩
  simpa only [Palette.reserve_degree,logPalette,missing_all,l] using b.2

theorem paletteMoments_of_bounds (h : Proposition51) (τ : ReservePattern R) (i : Fin 3)
    (hk : 152 ≤ k) (hn : 6*k < n) (hr : k^100 ≤ n-3*k) (ha : n%6 = 1 ∨ n%6 = 3)
    {δ : ℝ} (hd : secondErr k ≤ δ) :
    Disjoint.PaletteMoments (f s τ i) δ := by
  have he : Even (spanSize n (3*k)) := by rw [Nat.even_iff]; unfold spanSize; omega
  have p := palette_class s τ i (by omega) hn he
  have l : 152 ≤ Fintype.card (Fin k) := by rwa [Fintype.card_fin]
  have r : 9 ≤ Fintype.card (Fin k) := by omega
  have a : Fintype.card (Fin k)^100 ≤ Fintype.card (Outside R) := by
    rwa [Fintype.card_fin,card_outside,Fintype.card_fin,split_card s]
  have cp := (log_mean h p l r a).1
  rw [← mean_eq] at cp
  refine ⟨fun x => div_nonneg (by unfold count; positivity) cp.le,?_,?_⟩
  · unfold f
    rw [uExp,← sum_div,div_right_comm]
    exact div_self cp.ne'
  · have eq : uExp (fun x => f s τ i x ^ 2) = Palette.ratio (K s τ i) := by
      unfold f
      simp_rw [div_pow,count_eq]
      rw [uExp,← sum_div,div_right_comm,mean_eq]
      rfl
    rw [eq]
    have b := (abs_le.mp (h.bounds p l r a).2).2
    rw [Fintype.card_fin] at b
    unfold secondErr at hd
    linarith

end Adapter


section Growth
open Colour.Disjoint

lemma room_of_range (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k) :
    100000*k^7 ≤ n-3*k ∧ 6*k < n := by
  have e : 100000*k^7 ≤ n-3*k := by
    calc
      _ ≤ k^3*k^7 := Nat.mul_le_mul_right _ ((by decide : 100000 ≤ 152^3).trans
        (Nat.pow_le_pow_left hk 3))
      _ ≤ k^100 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hn
  have a : k ≤ k^7 := Nat.le_self_pow (by decide) _
  exact ⟨e,by omega⟩

lemma pair_range_large (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k)
    {δ : ℝ} (hd : 1/(k:ℝ) ≤ δ) (ht : δ ≤ 1/8) : PairRange n k δ := by
  obtain ⟨e,_⟩ := room_of_range hk hn
  let N := n-3*k
  have b := Nat.choose_le_pow (3*k) 2
  have a : slack ((3*k).choose 2) (3*k) ≤ 33*k^2 := by unfold slack; nlinarith
  have a7 : k^2 ≤ k^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have kp : (152:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have P : (100000:ℝ)*k^7 ≤ N := by exact_mod_cast e
  have np : (0:ℝ) < N := lt_of_lt_of_le (by positivity) P
  have a' : (k:ℝ)^2 ≤ k^7 := by exact_mod_cast a7
  have low : (N:ℝ) ≤ (N:ℝ)*(k-2) - 20*(k:ℝ)^2 := by
    nlinarith only [P,a',mul_le_mul_of_nonneg_left kp np.le,np]
  refine ⟨by omega,by omega,?_,(by positivity : 0 ≤ 1/(k:ℝ)).trans hd,ht,np.trans_le low,?_⟩
  · apply le_trans _ hd
    unfold error
    rw [div_le_div_iff₀ np hp,one_mul]
    push_cast
    have t : (slack ((3*k).choose 2) (3*k):ℝ) ≤ 33*(k:ℝ)^2 := by exact_mod_cast a
    calc
      _ ≤ 12*(33*(k:ℝ)^2)*(3*k:ℝ)^2*k := by gcongr
      _ = 3564*(k:ℝ)^5 := by ring
      _ ≤ 100000*(k:ℝ)^7 := by gcongr <;> linarith
      _ ≤ _ := P
  · apply le_trans _ (mul_le_mul hd low np.le ((by positivity : 0 ≤ 1/(k:ℝ)).trans hd))
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
    have b' : (((3*k).choose 2):ℝ) ≤ (3*(k:ℝ))^2 := by exact_mod_cast b
    calc
      _ ≤ ((3*(k:ℝ))^2)^2*k^2*k := by gcongr
      _ = 81*(k:ℝ)^7 := by ring
      _ ≤ 100000*(k:ℝ)^7 := by gcongr; norm_num
      _ ≤ _ := P

lemma rate_large (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k) :
    (varrho n (3*k):ℝ) ≤ 1/(k:ℝ) ∧ rootRate n (3*k) ≤ 1/(k:ℝ)^2 ∧
    8*(k:ℝ)^3/spanSize n (3*k) ≤ 1/(k:ℝ) := by
  obtain ⟨e,f⟩ := room_of_range hk hn
  have kp : (152:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have h1 : (1:ℝ) ≤ k := by linarith
  have N : 100000*(k:ℝ)^7 ≤ (n:ℝ)-3*k := by
    have q : 100000*(k:ℝ)^7 ≤ ((n-3*k:ℕ):ℝ) := by exact_mod_cast e
    rw [Nat.cast_sub (by omega)] at q
    push_cast at q
    exact q
  have dn : 0 < (n:ℝ)-3*k := lt_of_lt_of_le (by positivity) N
  have a : (k:ℝ)^4 ≤ k^7 := pow_le_pow_right₀ h1 (by decide)
  have b : (k:ℝ)^5 ≤ k^7 := pow_le_pow_right₀ h1 (by decide)
  constructor
  · unfold varrho
    push_cast
    rw [div_le_div_iff₀ (by linarith) hp,one_mul]
    have q (i) : (((3*k).choose i):ℝ) ≤ (3*(k:ℝ))^i := by
      exact_mod_cast Nat.choose_le_pow (3*k) i
    calc
      _ ≤ ((3*(k:ℝ))^3+3*(3*k:ℝ)^4)*k := by gcongr <;> apply q
      _ = 27*(k:ℝ)^4+243*(k:ℝ)^5 := by ring
      _ ≤ _ := by linarith [show (0:ℝ) ≤ (k:ℝ)^7 by positivity]
  constructor
  · unfold rootRate
    push_cast
    rw [div_le_div_iff₀ dn (by positivity),one_mul]
    have q : cost (3*k) ≤ 90*k^3 := by
      unfold cost
      apply le_trans (Nat.mul_le_mul (Nat.choose_le_pow _ _) (show 1+2*(3*k)+3*k ≤ 10*k by omega))
      exact le_of_eq (by ring)
    calc
      _ ≤ 90*(k:ℝ)^3*k^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast q) (sq_nonneg _)
      _ = 90*(k:ℝ)^5 := by ring
      _ ≤ _ := by linarith [show (0:ℝ) ≤ (k:ℝ)^7 by positivity]
  · have hL : 0 < spanSize n (3*k) := by unfold spanSize; omega
    rw [div_le_div_iff₀ (by positivity) hp,one_mul]
    unfold spanSize
    rw [Nat.cast_sub (by omega)]
    push_cast
    have l : (k:ℝ) ≤ k^7 := by exact_mod_cast Nat.le_self_pow (by decide : 7 ≠ 0) k
    linarith

lemma colour_rate (hk : 152 ≤ k) : secondErr k ≤ 10/(k:ℝ) ∧ meanErr k ≤ 10/(k:ℝ) := by
  have a : (152:ℝ) ≤ k := by exact_mod_cast hk
  have b : (0:ℝ) < k := by linarith
  have d : 0 < (k:ℝ)-1 := by linarith
  unfold secondErr meanErr
  constructor <;> field_simp <;> nlinarith

end Growth


section Uniform

def smaller (hs : S ⊆ R) (τ : ReservePattern R) : ReservePattern S :=
  let i : S.powersetCard 2 ↪ R.powersetCard 2 :=
    ⟨fun e => ⟨e.val,mem_powersetCard.mpr ⟨(pair_subset e).trans hs,pair_card e⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (fun e : R.powersetCard 2 => e.val) h)⟩
  let j : Outside R ↪ Outside S :=
    ⟨fun v => ⟨v.val,fun h => v.property (hs h)⟩,fun _ _ h => Subtype.ext (congrArg (fun v : Outside S => v.val) h)⟩
  (i.trans τ).trans j

theorem count_rate (h : Proposition51) (τ : ReservePattern R) (u : ReservePattern (last s))
    (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k) (ha : n%6 = 1 ∨ n%6 = 3)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/18) (hs : 10/(k:ℝ) ≤ (t^2/36)^2)
    (h4 : uExp (fun p => g s τ p ^ 4) ≤ 1+t^2) :
    0 < (U u:ℝ) ∧ |log (stsCount n) - log (U u:ℝ)| ≤ 51*t := by
  have kp : (152:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < k := by linarith
  have p := (room_of_range hk hn).2
  have tr : 0 ≤ t^2/36 := by positivity
  have rate : (t^2/36)^2 ≤ t := by nlinarith [show t^2/36 ≤ t by nlinarith]
  have hi : 1/(k:ℝ) ≤ (t^2/36)^2 := (div_le_div_of_nonneg_right (by norm_num) pos.le).trans hs
  have pr := pair_range_large hk hn hi (by linarith)
  have r := split_card s
  obtain ⟨a,b,c⟩ := rate_large hk hn
  have he : rootRate n (3*k) ≤ 1/2 := b.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  have hr : varrho n (last s).card < 1 := by
    have m : varrho n (last s).card ≤ varrho n (3*k) := by
      unfold varrho
      have l : (last s).card ≤ 3*k := by rw [last_card]; omega
      have np : (2:ℚ) < n := by exact_mod_cast (show 2 < n by omega)
      gcongr
    have e : (varrho n (3*k):ℝ) < 1 := by linarith
    exact m.trans_lt (by exact_mod_cast e)
  have q := paletteMoments_of_bounds s h τ
  have r' := (colour_rate hk).1.trans hs
  obtain ⟨up,err⟩ := corollary64 s τ u ht ht' ha (ρ := 1/(k:ℝ))
    (by rwa [r]) (by linarith) hr p he (paletteMean_of_bounds s h u hk p hn ha) pr
    (q 0 hk p hn ha r') (q 1 hk p hn ha r') h4
  have w : 4*(k:ℝ)*rootRate n (3*k) ≤ 4*(1/(k:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*(k:ℝ))).trans
    field_simp
    exact le_rfl
  have col : meanErr k ≤ 10*(1/(k:ℝ)) := (colour_rate hk).2.trans_eq (by ring)
  refine ⟨up,err.trans ?_⟩
  unfold totalError reserveError
  linarith

/-- Uniform epsilon form. Nothing about the host is used beyond its normalized fourth moment. -/
theorem uniform_reduction (h : Proposition51) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^100 ≤ n-3*k →
      (n%6 = 1 ∨ n%6 = 3) → ∀ {R : Finset (Fin n)} (s : Split R k)
      (τ : ReservePattern R) (u : ReservePattern (last s)),
      uExp (fun p => g s τ p ^ 4) ≤ 1+η →
      0 < (U u:ℝ) ∧ |log (stsCount n) - log (U u:ℝ)| ≤ ε := by
  let t := min (1/18) (ε/51)
  have tp : 0 < t := by unfold t; positivity
  have hp : 0 < (t^2/36)^2 := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (10/(t^2/36)^2)
  refine ⟨t^2,by positivity,max 152 m,?_⟩
  intro k hk n hn ha R s τ u h4
  have e : 10/(k:ℝ) ≤ (t^2/36)^2 := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < k by omega)),mul_comm]
    exact (div_lt_iff₀ hp).mp (hm.trans_le (by exact_mod_cast (show m ≤ k by omega))) |>.le
  obtain ⟨a,b⟩ := count_rate s h τ u (by omega) hn ha tp (min_le_left ..) e h4
  exact ⟨a,b.trans (by linarith [show t ≤ ε/51 from min_le_right ..])⟩

/-- The log form in the paper and the relative comparison with the larger reserve.
Both instances of the ledger are evaluated on the actual graph means. -/
theorem with_ledger (h : Proposition51) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^100 ≤ n-3*k →
      (n%6 = 1 ∨ n%6 = 3) → ∀ {R : Finset (Fin n)} (s : Split R k)
      (τ : ReservePattern R) (u : ReservePattern (last s)) (L : ℝ),
      uExp (fun p => g s τ p ^ 4) ≤ 1+η →
      |log (U u:ℝ) - L| ≤ ε/6 →
      (0 < (U τ:ℝ) ∧ |log (U τ:ℝ) - L| ≤ ε/6) →
      |log (stsCount n) - L| ≤ ε ∧ |(stsCount n:ℝ)/(U τ:ℝ)-1| ≤ ε := by
  obtain ⟨η,hη,m,hm⟩ := uniform_reduction h (show 0 < ε/6 by positivity)
  refine ⟨η,hη,m,?_⟩
  intro k hk n hn ha R s τ u L h4 l r
  have g := (hm k hk n hn ha s τ u h4).2
  exact ⟨(ledger_log g l).trans (by linarith),
    (ledger_ratio ha g l r (by linarith)).trans (by linarith)⟩
end Uniform

end StsV4.Three.TwoReserves
end
end
