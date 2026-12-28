module

public import StsV4.PatternLemma
public import StsV4.Prob.Finite
public import StsV4.Gauss.Moments

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Colour.Palette
open Finset Real
open scoped Classical

open Prob.Finite

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]

def support (K : V → Finset I) (i : I) := univ.filter fun v => i ∈ K v
def exceptional (K : V → Finset I) := univ.filter fun v => K v ≠ univ

/-- The parameter C is fixed before varying the order and the palettes. -/
structure Class (K : V → Finset I) (L C : ℕ) : Prop where
  degree : ∀ v, Fintype.card I - 2 ≤ (K v).card
  few : (exceptional K).card ≤ C * Fintype.card I ^ 2
  uniform : ∀ i, (support K i).card = L
  even : Even L
  deficit : Fintype.card V ≤ L + C * Fintype.card I

abbrev On (N k L C : ℕ) := {K : Fin N → Finset (Fin k) // Class K L C}
abbrev Graph (K : V → Finset I) :=
  {G : SimpleGraph V // ∀ v, Nat.card (G.neighborSet v) = (K v).card}

def IsColouring (K : V → Finset I) (G : SimpleGraph V) (M : I → SimpleGraph V) : Prop :=
  (∀ v w, G.Adj v w ↔ ∃ i, (M i).Adj v w) ∧
  (∀ i j v w, (M i).Adj v w → (M j).Adj v w → i = j) ∧
  (∀ i v w, (M i).Adj v w → i ∈ K v) ∧
  (∀ i v, i ∈ K v → ∃! w, (M i).Adj v w)

abbrev Colouring (K : V → Finset I) (G : SimpleGraph V) :=
  {M // IsColouring K G M}

def col (K : V → Finset I) (G : SimpleGraph V) := Nat.card (Colouring K G)

instance (K : V → Finset I) : Fintype (Graph K) := Fintype.ofFinite _

def D (K : V → Finset I) := ∑ v, (K v).card
def A (K : V → Finset I) := ∏ v, (K v).card.factorial
def B (k L : ℕ) := (L-1).doubleFactorial ^ k
def F (K : V → Finset I) := (D K - 1).doubleFactorial

theorem total {K : V → Finset I} {L C : ℕ} (h : Class K L C) :
    D K = Fintype.card I * L := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := (univ : Finset I)) (fun v i => i ∈ K v)
  have u := h.uniform
  unfold support at u
  simpa [D,bipartiteAbove,bipartiteBelow,u] using e

section Reserve
variable {α : Type} [Fintype α] [DecidableEq α] {R : Finset α}

def reserve (τ : ReservePattern R) (v : Outside R) :=
  univ.filter fun r : R => v ∈ palette τ r

omit [Fintype α] in
theorem reserve_degree (τ : ReservePattern R) (v : Outside R) :
    (reserve τ v).card = dStar τ v := card_palette_colours τ v

omit [DecidableEq α] in
theorem reserve_col (τ : ReservePattern R) (G : SimpleGraph (Outside R)) :
    col (reserve τ) G = StsV4.col τ G := by
  rw [StsV4.col, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro M
  simp [IsColouring, reserve, IsReserveColouring]

theorem reserve_support (τ : ReservePattern R) (r : R) :
    (support (reserve τ) r).card = Fintype.card (Outside R) - (R.card-1) := by
  let T := univ.filter fun v => v ∈ missed τ r
  have hT : T.card = (R.erase r.val).card := by
    symm
    let e : ∀ x ∈ R.erase r.val, R.powersetCard 2 := fun x hx =>
      mkPair r.property (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    refine card_bij (fun x hx => τ (e x hx)) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,e x hx,mem_insert_self ..,rfl⟩
    · intro x hx y hy h
      have he := τ.injective h
      have hx' : x ∈ (e y hy).val := he ▸ (show x ∈ (e x hx).val by simp [e,mkPair])
      exact mem_singleton.mp ((mem_insert.mp hx').resolve_left (mem_erase.mp hx).1)
    · intro v hv
      obtain ⟨p,hp,rfl⟩ := (mem_filter.mp hv).2
      obtain ⟨x,hx⟩ := card_eq_one.mp (show (p.val.erase r.val).card = 1 by
        rw [card_erase_of_mem hp,pair_card])
      have xm : x ∈ p.val.erase r.val := by simp [hx]
      have hx' := mem_erase.mp xm
      exact ⟨x,mem_erase.mpr ⟨hx'.1,pair_subset p hx'.2⟩,congrArg τ
        (eq_mkPair r.property (pair_subset p hx'.2) hx'.1.symm hp hx'.2).symm⟩
  have eq : support (reserve τ) r = Tᶜ := by ext; simp [support,reserve,palette,T]
  rw [eq,card_compl,hT,card_erase_of_mem r.property]

theorem reserve_class (τ : ReservePattern R)
    (he : Even (Fintype.card (Outside R) - (R.card-1))) :
    Class (reserve τ) (Fintype.card (Outside R) - (R.card-1)) 1 := by
  refine ⟨fun v => ?_, ?_, reserve_support τ, he, ?_⟩
  · rw [reserve_degree,Fintype.card_coe]
    unfold dStar
    split <;> omega
  · have sub : exceptional (reserve τ) ⊆ univ.map τ := by
      intro v hv
      by_contra hn
      apply (mem_filter.mp hv).2
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [reserve_degree,dStar,ite_eq_right (fun ⟨p,hp⟩ => hn (mem_map.mpr ⟨p,mem_univ _,hp⟩)),
        card_univ,Fintype.card_coe]
    apply (card_le_card sub).trans
    rw [card_map,card_univ,Fintype.card_coe,card_powersetCard,Fintype.card_coe,
      Nat.choose_two_right,one_mul,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · rw [one_mul,Fintype.card_coe]
    omega
end Reserve

/-- Pair the ports of a graph by reversing its directed edges. -/
abbrev Stub (K : V → Finset I) := Σ v, ↥(K v)
abbrev Ports (K : V → Finset I) (G : SimpleGraph V) :=
  ∀ v, ↥(K v) ≃ ↥(G.neighborSet v)

variable {K : V → Finset I} {G : SimpleGraph V}

def reversePort (E : Ports K G) (x : Stub K) : Stub K :=
  let w := E x.1 x.2
  ⟨w.val,(E w.val).symm ⟨x.1,(show G.Adj x.1 w.val from w.property).symm⟩⟩

def portMatching (E : Ports K G) : Matching (Stub K) :=
  ⟨reversePort E, by
    constructor
    · rintro ⟨v,i⟩
      let w := E v i
      have e (y : G.neighborSet w.val) :
          reversePort E ⟨w.val,(E w.val).symm y⟩ =
            ⟨y.val,(E y.val).symm ⟨w.val,(show G.Adj w.val y.val from y.property).symm⟩⟩ := by
        exact congrArg (fun z : G.neighborSet w.val =>
          (⟨z.val,(E z.val).symm ⟨w.val,(show G.Adj w.val z.val from z.property).symm⟩⟩ : Stub K))
          ((E w.val).apply_symm_apply y)
      change reversePort E ⟨w.val,(E w.val).symm _⟩ = _
      rw [e]
      exact congrArg (Sigma.mk v) ((E v).symm_apply_apply i)
    · rintro ⟨v,i⟩ h
      exact (show G.Adj v (E v i).val from (E v i).property).ne
        (congrArg Sigma.fst h).symm⟩

/-- Event of simplicity, expressed by local bijectivity onto the neighbours. -/
def Simple (m : Matching (Stub K)) : Prop := ∃ g : Graph K, ∃ E : Ports K g.val,
  portMatching E = m

def diagram (p : Σ g : Graph K, Ports K g.val) : Matching (Stub K) := portMatching p.2

omit [Fintype V] [Fintype I] [DecidableEq I] in
lemma port_adj (E : Ports K G) (v w : V) :
    G.Adj v w ↔ ∃ i : K v, ((portMatching E).val ⟨v,i⟩).fst = w := by
  constructor
  · intro h
    exact ⟨(E v).symm ⟨w,h⟩,by simp [portMatching,reversePort]⟩
  · rintro ⟨i,rfl⟩
    exact (E v i).property

omit [Fintype V] [Fintype I] [DecidableEq I] in
lemma diagram_injective : Function.Injective (diagram (K := K)) := by
  rintro ⟨g,E⟩ ⟨g',E'⟩ h
  change portMatching E = portMatching E' at h
  have e : g = g' := by
    apply Subtype.ext
    ext v w
    rw [port_adj E,port_adj E',h]
  subst g'
  have ee : E = E' := by
    funext v
    ext i
    exact congrArg (fun m : Matching (Stub K) => (m.val ⟨v,i⟩).1) h
  rw [ee]

omit [DecidableEq I] in
theorem ports_card (g : Graph K) : Nat.card (Ports K g.val) = A K := by
  rw [Nat.card_pi]
  refine prod_congr rfl fun v _ => ?_
  let e := Fintype.equivOfCardEq (α := ↥(g.val.neighborSet v)) (β := ↥(K v))
    (by rw [← Nat.card_eq_fintype_card,g.property,Fintype.card_coe])
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e),Nat.card_perm,
    Nat.card_eq_fintype_card,Fintype.card_coe]

def label (x : Stub K) : I := x.2.val
def Preserves {X Y : Type} (f : X → Y) (m : Matching X) :=
  ∀ x, f (m.val x) = f x
abbrev Proper (K : V → Finset I) (G : SimpleGraph V) :=
  {E : Ports K G // Preserves label (portMatching E)}

section PortColours
omit [Fintype V] [Fintype I] [DecidableEq I]

def edge (E : Ports K G) (c : I) (v w : V) :=
  ∃ i : K v, i.val = c ∧ (E v i).val = w

lemma edge_symm (E : Proper K G) {c : I} {v w : V} (h : edge E.val c v w) :
    edge E.val c w v := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨((portMatching E.val).val ⟨v,i⟩).2,E.property ⟨v,i⟩,
    congrArg Subtype.val ((E.val _).apply_symm_apply _)⟩

def toColour (E : Proper K G) : Colouring K G :=
  ⟨fun c => { Adj := edge E.val c
              symm := ⟨fun _ _ => edge_symm E⟩
              loopless := ⟨fun v ⟨i,_,h⟩ =>
                (show G.Adj v (E.val v i).val from (E.val v i).property).ne h.symm⟩ }, by
    refine ⟨fun v w => ?_,?_,?_,?_⟩
    · rw [port_adj E.val]
      exact ⟨fun ⟨i,hi⟩ => ⟨_,i,rfl,hi⟩, fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩⟩
    · rintro _ _ v w ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
      exact congrArg Subtype.val ((E.val v).injective (Subtype.ext (hi.trans hj.symm)))
    · rintro _ v _ ⟨i,rfl,_⟩
      exact i.property
    · intro c v hc
      refine ⟨_,⟨⟨c,hc⟩,rfl,rfl⟩,?_⟩
      rintro _ ⟨⟨_,hi⟩,rfl,rfl⟩
      rfl⟩

def ofColour (M : Colouring K G) : Proper K G := by
  have h (v : V) (i : K v) := M.property.2.2.2 i.val v i.property
  let f (v : V) (i : K v) : G.neighborSet v :=
    ⟨(h v i).choose,(M.property.1 _ _).mpr ⟨i.val,(h v i).choose_spec.1⟩⟩
  let E : Ports K G := fun v => Equiv.ofBijective (f v) (by
    constructor
    · intro i j e
      have he : (h v i).choose = (h v j).choose := congrArg Subtype.val e
      exact Subtype.ext (M.property.2.1 _ _ _ _ (h v i).choose_spec.1
        (he.symm ▸ (h v j).choose_spec.1))
    · rintro ⟨w,hw⟩
      obtain ⟨i,hi⟩ := (M.property.1 _ _).mp hw
      let j : K v := ⟨i,M.property.2.2.1 i v w hi⟩
      exact ⟨j,Subtype.ext ((h v j).unique (h v j).choose_spec.1 hi)⟩)
  refine ⟨E,?_⟩
  rintro ⟨v,i⟩
  let w := E v i
  let v' : G.neighborSet w.val := ⟨v,(show G.Adj v w.val from w.property).symm⟩
  let j := (E w.val).symm v'
  have he : (h w.val j).choose = v := congrArg Subtype.val ((E w.val).apply_symm_apply v')
  have hj : (M.val j.val).Adj w.val v := by
    exact (congrArg ((M.val j.val).Adj w.val) he).mp (h w.val j).choose_spec.1
  exact M.property.2.1 j.val i.val w.val v hj (h v i).choose_spec.1.symm

theorem colour_equiv (K : V → Finset I) (G : SimpleGraph V) :
    Function.Bijective (toColour (K := K) (G := G)) := by
  constructor
  · intro E E' he
    apply Subtype.ext
    funext v
    ext i
    have h : ((toColour E).val i.val).Adj v (E.val v i).val := ⟨i,rfl,rfl⟩
    rw [he] at h
    obtain ⟨j,hj,hw⟩ := h
    rw [show j = i from Subtype.ext hj] at hw
    exact hw.symm
  · intro M
    refine ⟨ofColour M,Subtype.ext ?_⟩
    funext c
    ext v w
    constructor
    · rintro ⟨i,rfl,rfl⟩
      exact (M.property.2.2.2 i.val v i.property).choose_spec.1
    · intro h
      have hc := M.property.2.2.1 c v w h
      have hx := M.property.2.2.2 c v hc
      exact ⟨⟨c,hc⟩,rfl,hx.unique hx.choose_spec.1 h⟩

end PortColours

abbrev Recolour (K : V → Finset I) := ∀ v, Equiv.Perm (K v)
def dual (σ : Recolour K) (x : Stub K) := ((σ x.1 x.2).val,label x)
def reindex (σ : Recolour K) (E : Ports K G) : Ports K G :=
  fun v => (σ v).symm.trans (E v)

omit [Fintype V] [Fintype I] [DecidableEq I] in
lemma dual_iff (σ : Recolour K) (E : Ports K G) :
    Preserves (dual σ) (portMatching E) ↔
    Preserves label (portMatching E) ∧ Preserves label (portMatching (reindex σ E)) := by
  have e (v : V) (i : K v) :
      label ((portMatching (reindex σ E)).val ⟨v,σ v i⟩) =
      (dual σ ((portMatching E).val ⟨v,i⟩)).1 := by
    let f (y : G.neighborSet v) := (σ y.val ((E y.val).symm
      ⟨v,(show G.Adj v y.val from y.property).symm⟩)).val
    exact congrArg f (congrArg (E v) ((σ v).symm_apply_apply i))
  constructor
  · intro h
    refine ⟨fun x => congrArg Prod.snd (h x),?_⟩
    rintro ⟨v,j⟩
    obtain ⟨i,rfl⟩ := (σ v).surjective j
    exact (e v i).trans (congrArg Prod.fst (h ⟨v,i⟩))
  · rintro ⟨h,h'⟩ ⟨v,i⟩
    exact Prod.ext ((e v i).symm.trans (h' ⟨v,σ v i⟩)) (h ⟨v,i⟩)

abbrev Good (K : V → Finset I) := {m : Matching (Stub K) // Simple m}
abbrev Single (K : V → Finset I) := {m : Matching (Stub K) // Preserves label m}
abbrev Double (K : V → Finset I) := Σ σ : Recolour K,
  {m : Matching (Stub K) // Preserves (dual σ) m}
abbrev GoodOne (K : V → Finset I) := {m : Single K // Simple m.val}
abbrev GoodTwo (K : V → Finset I) := {z : Double K // Simple z.2.val}

def P₀ (K : V → Finset I) := (Nat.card (Good K) : ℝ) / Nat.card (Matching (Stub K))
def P₁ (K : V → Finset I) := (Nat.card (GoodOne K) : ℝ) / Nat.card (Single K)
def P₂ (K : V → Finset I) := (Nat.card (GoodTwo K) : ℝ) / Nat.card (Double K)
def Z₂ (K : V → Finset I) := Nat.card (Double K)

section Bijections
omit [Fintype V] [Fintype I] [DecidableEq I]

def goodEquiv (K : V → Finset I) : (Σ g : Graph K, Ports K g.val) ≃ Good K :=
  Equiv.ofBijective (fun p => ⟨diagram p,p.1,p.2,rfl⟩)
    ⟨fun _ _ h => diagram_injective (congrArg Subtype.val h),
      fun ⟨_,g,E,h⟩ => ⟨⟨g,E⟩,Subtype.ext h⟩⟩

def oneEquiv (K : V → Finset I) : (Σ g : Graph K, Proper K g.val) ≃ GoodOne K :=
  Equiv.ofBijective (fun ⟨g,E⟩ => ⟨⟨portMatching E.val,E.property⟩,g,E.val,rfl⟩) (by
    constructor
    · rintro ⟨g,⟨E,h⟩⟩ ⟨g',⟨E',h'⟩⟩ he
      have e : (⟨g,E⟩ : Σ g : Graph K, Ports K g.val) = ⟨g',E'⟩ :=
        diagram_injective (congrArg (fun x : GoodOne K => x.val.val) he)
      cases e
      rfl
    · rintro ⟨⟨m,hm⟩,g,E,he⟩
      change portMatching E = m at he
      subst m
      exact ⟨⟨g,E,hm⟩,rfl⟩)

def change (E H : Ports K G) : Recolour K := fun v => (E v).trans (H v).symm

lemma reindex_change (E H : Ports K G) : reindex (change E H) E = H := by
  funext v
  ext i
  simp [reindex,change]

lemma change_reindex (σ : Recolour K) (E : Ports K G) : change E (reindex σ E) = σ := by
  funext v
  ext i
  simp [reindex,change]

def encode (p : Σ g : Graph K, Proper K g.val × Proper K g.val) : GoodTwo K :=
  let E := p.2.1
  let H := p.2.2
  ⟨⟨change E.val H.val,portMatching E.val,
    (dual_iff _ _).mpr ⟨E.property,by rw [reindex_change]; exact H.property⟩⟩,p.1,E.val,rfl⟩

def twoEquiv (K : V → Finset I) :
    (Σ g : Graph K, Proper K g.val × Proper K g.val) ≃ GoodTwo K :=
  Equiv.ofBijective encode (by
    constructor
    · rintro ⟨g,⟨E,h⟩,⟨H,t⟩⟩ ⟨g',⟨E',h'⟩,⟨H',t'⟩⟩ he
      have e : (⟨g,E⟩ : Σ g : Graph K, Ports K g.val) = ⟨g',E'⟩ :=
        diagram_injective (congrArg (fun x : GoodTwo K => x.val.2.val) he)
      have ec : change E H = change E' H' := congrArg (fun x : GoodTwo K => x.val.1) he
      cases e
      have eh : H = H' := by rw [← reindex_change E H,ec,reindex_change]
      subst H'
      rfl
    · rintro ⟨⟨σ,m,hm⟩,g,E,he⟩
      change portMatching E = m at he
      subst m
      have e := (dual_iff σ E).mp hm
      refine ⟨⟨g,⟨E,e.1⟩,⟨reindex σ E,e.2⟩⟩,Subtype.ext ?_⟩
      apply Sigma.ext (change_reindex σ E)
      have aux (a b : Recolour K) (ha : Preserves (dual a) (portMatching E))
          (hb : Preserves (dual b) (portMatching E)) (h : a = b) :
          HEq (⟨portMatching E,ha⟩ : {m // Preserves (dual a) m})
            (⟨portMatching E,hb⟩ : {m // Preserves (dual b) m}) := by subst b; rfl
      exact aux _ _ _ _ (change_reindex σ E))

end Bijections

omit [DecidableEq I] in
theorem good_card (K : V → Finset I) :
    Nat.card (Good K) = Fintype.card (Graph K) * A K := by
  rw [← Nat.card_congr (goodEquiv K),Nat.card_sigma]
  rw [sum_congr rfl (fun g _ => ports_card g),sum_const,card_univ,smul_eq_mul]

omit [DecidableEq I] in
theorem one_card (K : V → Finset I) :
    Nat.card (GoodOne K) = ∑ g : Graph K, col K g.val := by
  rw [← Nat.card_congr (oneEquiv K),Nat.card_sigma]
  exact sum_congr rfl fun g _ => Nat.card_congr (Equiv.ofBijective _ (colour_equiv K g.val))

omit [DecidableEq I] in
theorem two_card (K : V → Finset I) :
    Nat.card (GoodTwo K) = ∑ g : Graph K, col K g.val ^ 2 := by
  rw [← Nat.card_congr (twoEquiv K),Nat.card_sigma]
  refine sum_congr rfl fun g _ => ?_
  rw [Nat.card_prod,Nat.card_congr (Equiv.ofBijective _ (colour_equiv K g.val)),sq]
  rfl

section MatchingCount
variable {X Y : Type}

abbrev Rest (a b : X) := {x : X // x ≠ a ∧ x ≠ b}
abbrev Fixed (a b : X) := {m : Matching X // m.val a = b}

def restrict (a b : X) (m : Fixed a b) : Matching (Rest a b) := by
  have h (x : Rest a b) : m.val.val x.val ≠ a ∧ m.val.val x.val ≠ b := by
    constructor
    · intro e
      exact x.property.2 ((m.val.property.1 _).symm.trans ((congrArg m.val.val e).trans m.property))
    · exact fun e => x.property.1 (m.val.property.1.injective (e.trans m.property.symm))
  exact ⟨fun x => ⟨_,h x⟩,fun _ => Subtype.ext (m.val.property.1 _),
    fun x e => m.val.property.2 _ (congrArg Subtype.val e)⟩

theorem restrict_bijective (a b : X) (hn : b ≠ a) : Function.Bijective (restrict a b) := by
  constructor
  · intro m n e
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases ha : x = a
    · rw [ha,m.property,n.property]
    by_cases hb : x = b
    · have aux (p : Fixed a b) : p.val.val b = a :=
        (congrArg p.val.val p.property.symm).trans (p.val.property.1 _)
      rw [hb,aux,aux]
    exact congrArg (fun p : Matching (Rest a b) => (p.val ⟨x,ha,hb⟩).val) e
  · intro p
    let f (x : X) := if ha : x = a then b else if hb : x = b then a else
      (p.val ⟨x,ha,hb⟩).val
    have fr (x : Rest a b) : f x.val = (p.val x).val := by simp [f,x.property.1,x.property.2]
    have hf : Function.Involutive f ∧ ∀ x, f x ≠ x := by
      constructor
      · intro x
        by_cases ha : x = a
        · simp [ha,f,hn]
        by_cases hb : x = b
        · simp [hb,f,hn]
        let y : Rest a b := ⟨x,ha,hb⟩
        change f (f y.val) = y.val
        rw [fr,fr,p.property.1]
      · intro x
        by_cases ha : x = a
        · simp [ha,f,hn]
        by_cases hb : x = b
        · simp [hb,f,hn,hn.symm]
        let y : Rest a b := ⟨x,ha,hb⟩
        exact fun h => p.property.2 y (Subtype.ext ((fr y).symm.trans h))
    refine ⟨⟨⟨f,hf⟩,by simp [f]⟩,?_⟩
    exact Subtype.ext (funext fun x => Subtype.ext (fr x))

/-- An empty support has one matching, and odd supports have none. -/
theorem matching_count (X : Type) [Fintype X] :
    (Nat.card (Matching X) : ℝ) = Gauss.Moments.pairs (Fintype.card X) := by
  generalize hn : Fintype.card X = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    rcases n with _|n
    · let : IsEmpty X := Fintype.card_eq_zero_iff.mp hn
      let : Nonempty (Matching X) := ⟨⟨id,fun _ => rfl,fun x => isEmptyElim x⟩⟩
      rw [Nat.card_unique]; norm_num [Gauss.Moments.pairs]
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
    let f : Matching X → {b // b ≠ a} := fun m => ⟨m.val a,m.property.2 a⟩
    have h (b : {b // b ≠ a}) :
        (Nat.card {m // f m = b} : ℝ) = Gauss.Moments.pairs (n-1) := by
      have e : {m // f m = b} ≃ Fixed a b.val :=
        Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subtype.ext_iff)
      rw [Nat.card_congr e,Nat.card_congr (Equiv.ofBijective _ (restrict_bijective a b.val b.property))]
      apply ih _ (by omega)
      have eq : Rest a b.val ≃ ↥(({a,b.val} : Finset X)ᶜ) :=
        Equiv.subtypeEquiv (Equiv.refl _) (by simp)
      rw [Fintype.card_congr eq,Fintype.card_coe,card_compl,card_pair b.property.symm,hn]
      omega
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum,
      sum_congr rfl (fun b _ => h b),sum_const,card_univ,nsmul_eq_mul]
    have e : Fintype.card {b // b ≠ a} = n := by
      rw [Fintype.card_subtype_compl (fun b => b = a),hn]
      simp
    rw [e]
    rcases n with _|_|n
    · norm_num [Gauss.Moments.pairs]
    · norm_num [Gauss.Moments.pairs]
    have he : Even (n+1+1+1) ↔ Even (n+1) := by
      rw [show n+1+1+1 = (n+1)+2 by omega,Nat.even_add,iff_true_intro even_two,iff_true]
    simp only [Gauss.Moments.pairs,Nat.add_sub_cancel,he,Nat.doubleFactorial_add_two]
    split <;> push_cast <;> ring

end MatchingCount

section Fibres
variable {X Y : Type}

def separate (f : X → Y) (p : {m : Matching X // Preserves f m}) (y : Y) :
    Matching {x // f x = y} :=
  ⟨fun x => ⟨p.val.val x.val,(p.property _).trans x.property⟩,
    fun _ => Subtype.ext (p.val.property.1 _),
    fun _ h => p.val.property.2 _ (congrArg Subtype.val h)⟩

theorem separate_bijective (f : X → Y) : Function.Bijective (separate f) := by
  constructor
  · intro m n h
    exact Subtype.ext (Subtype.ext (funext fun x =>
      congrArg (fun p : Matching {z // f z = f x} => (p.val ⟨x,rfl⟩).val) (congrFun h (f x))))
  · intro p
    let g (x : X) := ((p (f x)).val ⟨x,rfl⟩).val
    have ge (y : Y) (x : {x // f x = y}) : g x.val = ((p y).val x).val := by
      rcases x with ⟨x,rfl⟩
      rfl
    have hg : Function.Involutive g ∧ ∀ x, g x ≠ x := by
      constructor
      · intro x
        exact (ge (f x) ((p (f x)).val ⟨x,rfl⟩)).trans
          (congrArg Subtype.val ((p (f x)).property.1 _))
      · exact fun x h => (p (f x)).property.2 ⟨x,rfl⟩ (Subtype.ext h)
    exact ⟨⟨⟨g,hg⟩,fun x => ((p (f x)).val ⟨x,rfl⟩).property⟩,
      funext fun y => Subtype.ext (funext fun x => Subtype.ext (ge y x))⟩

theorem separate_count [Fintype X] [Fintype Y] (f : X → Y) :
    (Nat.card {m : Matching X // Preserves f m} : ℝ) =
      ∏ y, Gauss.Moments.pairs (Nat.card {x // f x = y}) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (separate_bijective f)),Nat.card_pi,Nat.cast_prod]
  exact prod_congr rfl fun _ _ => by rw [Nat.card_eq_fintype_card (α := {x // f x = _}),matching_count]

end Fibres

omit [Fintype I] in
theorem label_size (K : V → Finset I) (i : I) :
    Fintype.card {x : Stub K // label x = i} = (support K i).card := by
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  exact { toFun := fun ⟨⟨v,j⟩,h⟩ => ⟨v,mem_filter.mpr ⟨mem_univ _,
            (show j.val = i from h) ▸ j.property⟩⟩
          invFun := fun v => ⟨⟨v.val,i,(mem_filter.mp v.property).2⟩,rfl⟩
          left_inv := by rintro ⟨⟨v,⟨j,hj⟩⟩,h⟩; change j = i at h; subst j; rfl
          right_inv := fun _ => rfl }

theorem single_count {L C : ℕ} (h : Class K L C) :
    (Nat.card (Single K) : ℝ) = B (Fintype.card I) L := by
  rw [separate_count]
  have e (y : I) : Fintype.card {x : Stub K // label x = y} = L :=
    (label_size K y).trans (h.uniform y)
  trans ∏ _y : I, Gauss.Moments.pairs L
  · apply prod_congr rfl
    intro y _
    apply congrArg Gauss.Moments.pairs
    rw [Nat.card_eq_fintype_card,e]
  simp [Gauss.Moments.pairs,h.even,B]

theorem stub_count {L C : ℕ} (h : Class K L C) :
    (Nat.card (Matching (Stub K)) : ℝ) = F K := by
  have e : Fintype.card (Stub K) = D K := by simp [Stub,Fintype.card_sigma,D]
  rw [matching_count,e,Gauss.Moments.pairs,ite_eq_left (by rw [total h]; exact h.even.mul_left _)]
  rfl

def meanCol (K : V → Finset I) := uExp (fun g : Graph K => (col K g.val : ℝ))
def second (K : V → Finset I) := uExp (fun g : Graph K => (col K g.val : ℝ)^2)
def ratio (K : V → Finset I) := second K / meanCol K ^ 2
def raw (K : V → Finset I) (L : ℕ) :=
  (F K : ℝ) * Z₂ K / (A K * (B (Fintype.card I) L : ℝ)^2)
def prefactor (K : V → Finset I) (L : ℕ) :=
  (A K : ℝ) * B (Fintype.card I) L / F K

omit [DecidableEq I] in
theorem double_count (K : V → Finset I) :
    (Z₂ K : ℝ) * P₂ K = (Nat.card (GoodTwo K) : ℝ) := by
  unfold Z₂ P₂
  by_cases h : Nonempty (Double K)
  · exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.card_pos (α := Double K)).ne')
  · let : IsEmpty (Double K) := not_nonempty_iff.mp h
    simp [GoodTwo]

theorem probabilities {L C : ℕ} (h : Class K L C) :
    P₀ K = (Fintype.card (Graph K) : ℝ) * A K / F K ∧
    P₁ K = (Nat.card (GoodOne K) : ℝ) / B (Fintype.card I) L := by
  rw [P₀,P₁,stub_count h,single_count h,good_card,Nat.cast_mul]
  exact ⟨rfl,rfl⟩

/-- (5.3), with the empty uniform sum interpreted using real division. -/
theorem moments_exact {L C : ℕ} (h : Class K L C) :
    meanCol K = prefactor K L * (P₁ K / P₀ K) ∧
    ratio K = raw K L * (P₀ K * P₂ K / P₁ K ^ 2) := by
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  have hb : (0:ℝ) < B (Fintype.card I) L := by
    exact_mod_cast (show 0 < B (Fintype.card I) L from pow_pos (Nat.doubleFactorial_pos _) _)
  have hf : (0:ℝ) < F K := by exact_mod_cast Nat.doubleFactorial_pos _
  have e : meanCol K = (Nat.card (GoodOne K) : ℝ) / Fintype.card (Graph K) := by
    simp only [meanCol,uExp,one_card,Nat.cast_sum]
  have e' : second K = (Z₂ K : ℝ)*P₂ K / Fintype.card (Graph K) := by
    simp only [second,uExp,double_count,two_card,Nat.cast_sum,Nat.cast_pow]
  rw [ratio,e,e',prefactor,raw,(probabilities h).1,(probabilities h).2]
  by_cases hg : (Fintype.card (Graph K) : ℝ) = 0
  · simp [hg]
  by_cases hn : (Nat.card (GoodOne K) : ℝ) = 0
  · rw [hn]; simp
  constructor <;> field_simp

end StsV4.Colour.Palette
end
end
