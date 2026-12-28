module

public import StsV4.PatternLemma
public import StsV4.Existence.Kirkman
public import StsV4.Prob.Finite

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, v5.0.
-/

@[expose] public section
noncomputable section
namespace StsV4.Three.Exchangeable
open Finset Prob.Finite
open scoped Classical

variable {n k : ℕ} {R : Finset (Fin n)}
abbrev Split (R : Finset (Fin n)) (k : ℕ) := (Fin 3 × Fin k) ≃ R
abbrev G (R : Finset (Fin n)) := SimpleGraph (Outside R)
abbrev Pack (R : Finset (Fin n)) :=
  PackingOn (Outside R) (level (Fintype.card (Outside R)) R.card)

theorem split_exists (h : R.card = 3*k) : Nonempty (Split R k) :=
  ⟨Fintype.equivOfCardEq (by simp [h])⟩

variable (s : Split R k) (τ : ReservePattern R)

def K (i : Fin 3) (v : Outside R) :=
  univ.filter fun j : Fin k => v ∈ palette τ (s (i,j))

abbrev Graph (i : Fin 3) := {T : G R // ∀ v, Nat.card (T.neighborSet v) = (K s τ i v).card}

def Valid (i : Fin 3) (T : G R) (M : Fin k → G R) : Prop :=
  (∀ v w, T.Adj v w ↔ ∃ j, (M j).Adj v w) ∧
  (∀ j l v w, (M j).Adj v w → (M l).Adj v w → j = l) ∧
  (∀ j v w, (M j).Adj v w → v ∈ palette τ (s (i,j))) ∧
  (∀ j v, v ∈ palette τ (s (i,j)) → ∃! w, (M j).Adj v w)

abbrev Paint (i : Fin 3) (T : G R) := {M // Valid s τ i T M}
def count (i : Fin 3) (T : G R) : ℝ := Nat.card (Paint s τ i T)
instance graphFinite (i : Fin 3) : Fintype (Graph s τ i) := Fintype.ofFinite _
def c (i : Fin 3) := uExp fun T : Graph s τ i => count s τ i T.val
def f (i : Fin 3) (T : Graph s τ i) := count s τ i T.val / c s τ i

def Partition (P : Pack R) (T : ∀ i, Graph s τ i) : Prop :=
  (∀ v w, (leaveGraph P.val).Adj v w ↔ ∃ i, (T i).val.Adj v w) ∧
  (∀ i j v w, (T i).val.Adj v w → (T j).val.Adj v w → i = j)

abbrev D := {x : Pack R × (∀ i, Graph s τ i) // Partition s τ x.1 x.2}
abbrev Q := {p : Graph s τ 0 × Graph s τ 1 //
  ∀ v w, ¬(p.1.val.Adj v w ∧ p.2.val.Adj v w)}
instance dFinite : Fintype (D s τ) := Fintype.ofFinite _
instance qFinite : Fintype (Q s τ) := Fintype.ofFinite _

def pair (x : D s τ) : Q s τ :=
  ⟨(x.val.2 0,x.val.2 1),fun v w h => absurd (x.property.2 0 1 v w h.1 h.2) (by decide)⟩

def W (p : Q s τ) : ℝ := Fintype.card {x : D s τ // pair s τ x = p}
def w := uExp (W s τ)
def F (x : D s τ) (i : Fin 3) := f s τ i (x.val.2 i)

theorem remainder (x : D s τ) (v z : Outside R) :
    (x.val.2 2).val.Adj v z ↔ (leaveGraph x.val.1.val).Adj v z ∧
      ¬(x.val.2 0).val.Adj v z ∧ ¬(x.val.2 1).val.Adj v z := by
  rw [x.property.1]
  constructor
  · intro h
    exact ⟨⟨2,h⟩,fun a => absurd (x.property.2 2 0 v z h a) (by decide),
      fun a => absurd (x.property.2 2 1 v z h a) (by decide)⟩
  · rintro ⟨⟨i,h⟩,a,b⟩
    fin_cases i
    · exact (a h).elim
    · exact (b h).elim
    · exact h

theorem fiber_injective (p : Q s τ) :
    Function.Injective (fun x : {x : D s τ // pair s τ x = p} => x.val.val.1) := by
  intro x y h
  dsimp only at h
  have e := x.property.trans y.property.symm
  have a := congrArg (fun t : Q s τ => t.val.1) e
  have b := congrArg (fun t : Q s τ => t.val.2) e
  change x.val.val.2 0 = y.val.val.2 0 at a
  change x.val.val.2 1 = y.val.val.2 1 at b
  refine Subtype.ext (Subtype.ext (Prod.ext h ?_))
  funext i
  fin_cases i
  · exact a
  · exact b
  · apply Subtype.ext
    ext v z
    change (x.val.val.2 2).val.Adj v z ↔ (y.val.val.2 2).val.Adj v z
    rw [remainder, remainder,a,b,h]

theorem fiber_sum (φ : Q s τ → ℝ) :
    ∑ x : D s τ, φ (pair s τ x) = ∑ p, W s τ p * φ p := by
  rw [← Fintype.sum_fiberwise (pair s τ) (fun x => φ (pair s τ x))]
  apply sum_congr rfl
  intro p _
  rw [sum_congr rfl (g := fun _ => φ p) (fun x _ => congrArg φ x.property)]
  simp [W]

theorem card_eq [Nonempty (D s τ)] :
    (Fintype.card (D s τ) : ℝ) = Fintype.card (Q s τ) * w s τ := by
  have : Nonempty (Q s τ) := Nonempty.map (pair s τ) inferInstance
  have h := fiber_sum s τ (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [h,w,uExp,mul_div_cancel₀ _ (by positivity : (Fintype.card (Q s τ):ℝ) ≠ 0)]

theorem w_pos [Nonempty (D s τ)] : 0 < w s τ := by
  have h : (0:ℝ) < Fintype.card (D s τ) := by positivity
  rw [card_eq] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem density [Nonempty (D s τ)] (φ : Q s τ → ℝ) :
    uExp (fun x => φ (pair s τ x)) = uExp (fun p => W s τ p / w s τ * φ p) := by
  unfold uExp
  rw [fiber_sum,card_eq]
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  ring

theorem valid_degree {i : Fin 3} {T : G R} {M : Fin k → G R} (h : Valid s τ i T M)
    (v : Outside R) : Nat.card (T.neighborSet v) = (K s τ i v).card := by
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hex (j : Fin k) (hj : j ∈ K s τ i v) :=
    (h.2.2.2 j v (mem_filter.mp hj).2).exists
  refine card_bij (fun j hj => (hex j hj).choose) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset,h.1]
    exact ⟨j,(hex j hj).choose_spec⟩
  · intro j hj l hl e
    exact h.2.1 j l v _ (hex j hj).choose_spec (e.symm ▸ (hex l hl).choose_spec)
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset,h.1] at hz
    obtain ⟨j,hj⟩ := hz
    have a := h.2.2.1 j v z hj
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩,(h.2.2.2 j v a).unique
      (hex j (mem_filter.mpr ⟨mem_univ _,a⟩)).choose_spec hj⟩

abbrev Full := Σ P : PinnedPacking τ, ReserveColouring τ (leaveGraph P.val.val)
abbrev Decorated := Σ x : D s τ, ∀ i, Paint s τ i (x.val.2 i).val

def groupGraph (M : R → G R) (i : Fin 3) : G R where
  Adj v z := ∃ j, (M (s (i,j))).Adj v z
  symm := ⟨fun _ _ ⟨j,h⟩ => ⟨j,h.symm⟩⟩
  loopless := ⟨fun _ ⟨_,h⟩ => h.ne rfl⟩

def splitFull (a : Full τ) : Decorated s τ := by
  let M := a.2.val
  have h := a.2.property
  have hg (i) : Valid s τ i (groupGraph s M i) (fun j => M (s (i,j))) :=
    ⟨fun _ _ => Iff.rfl,fun _ _ _ _ b d => congrArg Prod.snd (s.injective
      (h.disjoint _ _ _ _ b d)),fun _ => h.support _,fun _ => h.perfect _⟩
  let T (i) : Graph s τ i := ⟨_,valid_degree s τ (hg i)⟩
  refine ⟨⟨(a.1.val,T),?_,?_⟩,fun i => ⟨_,hg i⟩⟩
  · intro v z
    rw [h.union]
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      exact ⟨i,j,hr⟩
    · rintro ⟨i,j,hj⟩
      exact ⟨_,hj⟩
  · rintro i l v z ⟨j,hj⟩ ⟨t,ht⟩
    exact congrArg Prod.fst (s.injective (h.disjoint _ _ _ _ hj ht))

def joinM (a : Decorated s τ) (r : R) := (a.2 (s.symm r).1).val (s.symm r).2

@[simp] lemma join_apply (a : Decorated s τ) (i : Fin 3) (j : Fin k) :
    joinM s τ a (s (i,j)) = (a.2 i).val j := by unfold joinM; rw [s.symm_apply_apply]

def joinFull (a : Decorated s τ) : Full τ := by
  have h : IsReserveColouring τ (leaveGraph a.1.val.1.val) (joinM s τ a) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v z
      rw [a.1.property.1]
      constructor
      · rintro ⟨i,b⟩
        obtain ⟨j,hj⟩ := ((a.2 i).property.1 v z).mp b
        exact ⟨s (i,j),by simpa using hj⟩
      · rintro ⟨r,b⟩
        obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
        rw [join_apply] at b
        exact ⟨i,((a.2 i).property.1 v z).mpr ⟨j,b⟩⟩
    · intro r t v z
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      obtain ⟨⟨l,m⟩,rfl⟩ := s.surjective t
      rw [join_apply,join_apply]
      intro b d
      have e := a.1.property.2 i l v z (((a.2 i).property.1 v z).mpr ⟨j,b⟩)
        (((a.2 l).property.1 v z).mpr ⟨m,d⟩)
      subst l
      rw [(a.2 i).property.2.1 j m v z b d]
    · intro r
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      rw [join_apply]
      exact (a.2 i).property.2.2.1 j
    · intro r
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      rw [join_apply]
      exact (a.2 i).property.2.2.2 j
  exact ⟨⟨a.1.val.1,h.degree_eq⟩,⟨_,h⟩⟩

lemma decorated_ext {a b : Decorated s τ} (hp : a.1.val.1 = b.1.val.1)
    (hm : ∀ i, (a.2 i).val = (b.2 i).val) : a = b := by
  have e : a.1 = b.1 := by
    refine Subtype.ext (Prod.ext hp ?_)
    funext i
    apply Subtype.ext
    ext v z
    rw [(a.2 i).property.1,(b.2 i).property.1,hm i]
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  change x = y at e
  subst y
  exact congrArg (Sigma.mk x) (funext fun i => Subtype.ext (hm i))

def grouping : Full τ ≃ Decorated s τ where
  toFun := splitFull s τ
  invFun := joinFull s τ
  left_inv a := by
    refine sigma_pinned_ext ?_ ?_
    · rfl
    funext r
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    exact join_apply s τ (splitFull s τ a) i j
  right_inv a := by
    refine decorated_ext s τ ?_ ?_
    · rfl
    intro i
    funext j
    exact join_apply s τ a i j

theorem QH_count :
    (QH τ : ℝ) = ∑ x : D s τ, ∏ i, count s τ i (x.val.2 i).val := by
  rw [QH,← Nat.card_eq_fintype_card,Nat.card_congr ((patternEquiv τ).trans (grouping s τ)),
    Nat.card_sigma]
  simp only [Nat.card_pi,Nat.cast_sum,Nat.cast_prod,count]

theorem QH_pos (ha : n % 6 = 1 ∨ n % 6 = 3) (hr : varrho n R.card < 1) : 0 < QH τ := by
  have h : (0:ℚ) < stsCount n := by exact_mod_cast Existence.kirkman_existence n ha
  have e := (mul_pos (sub_pos.mpr hr) h).trans_le (pattern_bounds τ).1
  exact_mod_cast pos_of_mul_pos_right e (by positivity)

theorem d_pos (ha : n % 6 = 1 ∨ n % 6 = 3) (hr : varrho n R.card < 1) :
    0 < Fintype.card (D s τ) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (QH_pos τ ha hr)
  exact Fintype.card_pos_iff.mpr ⟨(grouping s τ (patternEquiv τ x)).1⟩


/-- Extend a permutation along an injection, fixing the complement pointwise. -/
def liftPerm {A B : Type} (t : A ↪ B) (p : Equiv.Perm A) : Equiv.Perm B :=
  p.extendDomain (Equiv.ofInjective t t.injective)

theorem lift_image {A B : Type} (t : A ↪ B) (p : Equiv.Perm A) (a : A) :
    liftPerm t p (t a) = t (p a) :=
  p.extendDomain_apply_image (Equiv.ofInjective t t.injective) a

theorem lift_fix {A B : Type} (t : A ↪ B) (p : Equiv.Perm A) {b : B} (h : b ∉ Set.range t) :
    liftPerm t p b = b :=
  p.extendDomain_apply_not_subtype (Equiv.ofInjective t t.injective) h

def onPairs (p : Equiv.Perm R) : Equiv.Perm (R.powersetCard 2 : Finset _) := by
  let u := Equiv.Perm.ofSubtype p
  have hm (e : R.powersetCard 2) : e.val.map u.toEmbedding ∈ R.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_,by rw [card_map,pair_card]⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    change u x ∈ R
    rw [show u x = (p ⟨x,pair_subset e hx⟩).val from
      Equiv.Perm.ofSubtype_apply_of_mem p (pair_subset e hx)]
    exact (p _).property
  let g : R.powersetCard 2 → R.powersetCard 2 := fun e => ⟨_,hm e⟩
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp
    fun _ _ h => Subtype.ext (map_injective _ (congrArg Subtype.val h)))

theorem pair_mem (p : Equiv.Perm R) (e : R.powersetCard 2) (r : R) :
    (p r).val ∈ (onPairs p e).val ↔ r.val ∈ e.val := by
  change (p r).val ∈ e.val.map (Equiv.Perm.ofSubtype p).toEmbedding ↔ _
  have a : (Equiv.Perm.ofSubtype p) r.val = (p r).val :=
    Equiv.Perm.ofSubtype_apply_of_mem p r.property
  rw [← a,mem_map_equiv,Equiv.symm_apply_apply]

def points (p : Equiv.Perm R) := liftPerm τ (onPairs p)

theorem points_fix (p : Equiv.Perm R) {v : Outside R} (h : v ∉ Set.range τ) :
    points τ p v = v := lift_fix τ _ h

theorem palette_perm (p : Equiv.Perm R) (r : R) (v : Outside R) :
    points τ p v ∈ palette τ (p r) ↔ v ∈ palette τ r := by
  apply not_congr
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨d,rfl⟩ := (onPairs p).surjective e
    exact ⟨d,(pair_mem p d r).mp he,(points τ p).injective ((lift_image τ _ d).trans hv)⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨_,(pair_mem p e r).mpr he,(lift_image τ _ e).symm⟩

variable (π : Equiv.Perm (Fin 3))
def rotate : Equiv.Perm R := s.symm.trans ((π.prodCongr (Equiv.refl _)).trans s)
def σ := points τ (rotate s π)

theorem K_perm (i : Fin 3) (j : Fin k) (v : Outside R) :
    σ s τ π v ∈ palette τ (s (π i,j)) ↔ v ∈ palette τ (s (i,j)) := by
  have a : rotate s π (s (i,j)) = s (π i,j) := by simp [rotate]
  rw [← a]
  exact palette_perm τ _ _ _

def move {V : Type} (p : Equiv.Perm V) : Equiv.Perm (SimpleGraph V) where
  toFun T := T.comap p.symm
  invFun T := T.comap p
  left_inv T := by ext; simp
  right_inv T := by ext; simp

@[simp] theorem move_adj {V : Type} (p : Equiv.Perm V) (T : SimpleGraph V) (v z : V) :
    (move p T).Adj (p v) (p z) ↔ T.Adj v z := by
  change T.Adj (p.symm _) (p.symm _) ↔ _
  simp

def moveGraph (i : Fin 3) : Graph s τ i ≃ Graph s τ (π i) :=
  (move (σ s τ π)).subtypeEquiv fun T => by
    apply (σ s τ π).forall_congr
    intro x
    -- Both degree lists transform with the palettes.
    have eq (v) : K s τ (π i) (σ s τ π v) = K s τ i v := by
      ext j
      simp only [K,mem_filter,K_perm]
    let e : T ≃g move (σ s τ π) T := ⟨σ s τ π,move_adj _ T _ _⟩
    have hd (v) : Nat.card ((move (σ s τ π) T).neighborSet (σ s τ π v)) =
        Nat.card (T.neighborSet v) := by
      simp only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
      exact e.degree_eq v
    rw [eq,hd]

def movePaint (i : Fin 3) (T : G R) :
    Paint s τ i T ≃ Paint s τ (π i) (move (σ s τ π) T) :=
  ((Equiv.refl (Fin k)).arrowCongr (move (σ s τ π))).subtypeEquiv fun M => by
    let u := σ s τ π
    have ex (P : Outside R → Prop) : (∃! w, P w) ↔ ∃! w, P (u w) := by
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨z,rfl⟩ := u.surjective x
        exact ⟨z,hx,fun w hw => u.injective (h _ hw)⟩
      · rintro ⟨x,hx,h⟩
        refine ⟨_,hx,fun w hw => ?_⟩
        obtain ⟨z,rfl⟩ := u.surjective w
        rw [h z hw]
    change Valid _ _ _ _ _ ↔ Valid _ _ _ _ (fun j => move u (M j))
    unfold Valid
    apply and_congr
    · apply u.forall_congr
      intro v
      apply u.forall_congr
      intro z
      simp only [u,move_adj]
    apply and_congr
    · refine forall_congr' fun j => forall_congr' fun l => ?_
      apply u.forall_congr
      intro v
      apply u.forall_congr
      intro z
      simp only [u,move_adj]
    apply and_congr
    · refine forall_congr' fun j => ?_
      apply u.forall_congr
      intro v
      apply u.forall_congr
      intro z
      simp only [u,move_adj,K_perm]
    · refine forall_congr' fun j => ?_
      apply u.forall_congr
      intro v
      rw [ex (fun w => (move u (M j)).Adj (u v) w)]
      simp only [u,K_perm,move_adj]


theorem count_move (i : Fin 3) (T : Graph s τ i) :
    count s τ i T.val = count s τ (π i) (moveGraph s τ π i T).val := by
  unfold count
  exact congrArg Nat.cast (Nat.card_congr (movePaint s τ π i T.val))

theorem c_move (i : Fin 3) : c s τ i = c s τ (π i) := by
  unfold c uExp
  rw [Fintype.card_congr (moveGraph s τ π i)]
  exact congrArg (fun z : ℝ => z / _) (Fintype.sum_equiv (moveGraph s τ π i) _ _
    (fun T => count_move s τ π i T))

theorem c_eq (i : Fin 3) : c s τ i = c s τ 0 := by
  simpa using c_move s τ (Equiv.swap i 0) i

def turn : Equiv.Perm (∀ i, Graph s τ i) :=
  Equiv.piCongr π (moveGraph s τ π)

lemma turn_adj (T : ∀ i, Graph s τ i) (i : Fin 3) (v z : Outside R) :
    (turn s τ π T (π i)).val.Adj (σ s τ π v) (σ s τ π z) ↔ (T i).val.Adj v z := by
  rw [turn,Equiv.piCongr_apply_apply]
  exact move_adj _ _ _ _

def shuffle : Equiv.Perm (D s τ) :=
  ((packingRelabel (σ s τ π) _).prodCongr (turn s τ π)).subtypeEquiv fun x => by
    change Partition s τ x.1 x.2 ↔
      Partition s τ (packingRelabel (σ s τ π) _ x.1) (turn s τ π x.2)
    unfold Partition
    apply and_congr
    · refine (σ s τ π).forall_congr fun v => (σ s τ π).forall_congr fun z => ?_
      apply iff_congr
      · exact (leaveGraph_relabel _ _ _ _).symm
      · exact π.exists_congr fun i => (turn_adj s τ π _ i v z).symm
    · refine π.forall_congr fun i => π.forall_congr fun j =>
        (σ s τ π).forall_congr fun v => (σ s τ π).forall_congr fun z => ?_
      rw [turn_adj,turn_adj,π.injective.eq_iff]

theorem F_move (x : D s τ) (i : Fin 3) :
    F s τ (shuffle s τ π x) (π i) = F s τ x i := by
  change f s τ (π i) (turn s τ π x.val.2 (π i)) = _
  rw [turn,Equiv.piCongr_apply_apply,f,← count_move,← c_move]
  rfl

theorem exchangeable (φ : (Fin 3 → ℝ) → ℝ) :
    uExp (fun x => φ (fun i => F s τ x (π i))) = uExp (fun x => φ (F s τ x)) := by
  unfold uExp
  congr 1
  symm
  exact Fintype.sum_equiv (shuffle s τ π) _ _ fun x =>
    congrArg φ (funext fun i => (F_move s τ π x i).symm)

theorem c_pos (hq : 0 < QH τ) (i : Fin 3) : 0 < c s τ i := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hq
  let b := grouping s τ (patternEquiv τ a)
  let T := b.1.val.2 i
  have : Nonempty (Graph s τ i) := ⟨T⟩
  apply div_pos _ (by positivity : (0:ℝ) < Fintype.card (Graph s τ i))
  apply sum_pos' (fun _ _ => by unfold count; positivity)
  exact ⟨T,mem_univ _,by
    unfold count
    exact_mod_cast (Nat.card_pos_iff.mpr ⟨⟨b.2 i⟩,inferInstance⟩)⟩

theorem F_nonneg (x : D s τ) (i : Fin 3) : 0 ≤ F s τ x i := by
  unfold F f c count uExp
  positivity

theorem QH_identity [Nonempty (D s τ)] (hq : 0 < QH τ) :
    (QH τ : ℝ) = c s τ 0 ^ 3 * Fintype.card (D s τ) *
      uExp (fun x => F s τ x 0 * F s τ x 1 * F s τ x 2) := by
  have hc := c_pos s τ hq 0
  have hd : (0:ℝ) < Fintype.card (D s τ) := by positivity
  rw [QH_count s τ,uExp,mul_assoc,mul_div_cancel₀ _ hd.ne',mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fin.prod_univ_three]
  simp only [F,f,c_eq s τ 1,c_eq s τ 2]
  field_simp


/-- The uncovered pairs remaining after removal of the prescribed pair of graphs. -/
def leftover (p : Q s τ) (P : Pack R) : G R where
  Adj v z := (leaveGraph P.val).Adj v z ∧ ¬ p.val.1.val.Adj v z ∧ ¬ p.val.2.val.Adj v z
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun a => h.2.1 a.symm,fun a => h.2.2 a.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def eligible (p : Q s τ) (P : Pack R) : Prop :=
  (∀ v z, p.val.1.val.Adj v z ∨ p.val.2.val.Adj v z → (leaveGraph P.val).Adj v z) ∧
  ∀ v, Nat.card ((leftover s τ p P).neighborSet v) = (K s τ 2 v).card

theorem W_packings (p : Q s τ) :
    W s τ p = ((univ.filter (eligible s τ p)).card:ℝ) := by
  rw [W,← Fintype.card_subtype]
  apply congrArg Nat.cast
  apply Fintype.card_congr
  have bound (x : {x : D s τ // pair s τ x = p}) : eligible s τ p x.val.val.1 := by
    obtain ⟨x,rfl⟩ := x
    change eligible s τ (pair s τ x) x.val.1
    constructor
    · intro v z h
      rw [x.property.1]
      exact h.elim (fun a => ⟨0,a⟩) (fun a => ⟨1,a⟩)
    have e : leftover s τ (pair s τ x) x.val.1 = (x.val.2 2).val := by
      ext v z
      exact (remainder s τ x v z).symm
    rw [e]
    exact (x.val.2 2).property
  let lift (x : {x : D s τ // pair s τ x = p}) : {P : Pack R // eligible s τ p P} :=
    ⟨_,bound x⟩
  apply Equiv.ofBijective lift
  refine ⟨fun _ _ e => fiber_injective s τ p (congrArg Subtype.val e),?_⟩
  rintro ⟨P,h,d⟩
  let T : ∀ i, Graph s τ i :=
    fun i => match i with
    | 0 => p.val.1
    | 1 => p.val.2
    | 2 => ⟨leftover s τ p P,d⟩
  have a : Partition s τ P T := by
    constructor
    · intro v z
      constructor
      · intro g
        by_cases a : p.val.1.val.Adj v z
        · exact ⟨0,a⟩
        by_cases b : p.val.2.val.Adj v z
        · exact ⟨1,b⟩
        exact ⟨2,g,a,b⟩
      · rintro ⟨i,g⟩
        fin_cases i
        · exact h _ _ (.inl g)
        · exact h _ _ (.inr g)
        · exact g.1
    · intro i j v z u w
      fin_cases i <;> fin_cases j
      · rfl
      · exact (p.property _ _ ⟨u,w⟩).elim
      · exact (w.2.1 u).elim
      · exact (p.property _ _ ⟨w,u⟩).elim
      · rfl
      · exact (w.2.2 u).elim
      · exact (u.2.1 w).elim
      · exact (u.2.2 w).elim
      · rfl
  exact ⟨⟨⟨(P,T),a⟩,rfl⟩,rfl⟩

end StsV4.Three.Exchangeable
end
end
