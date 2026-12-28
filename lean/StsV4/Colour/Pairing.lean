module

public import StsV4.Colour.Palette

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Colour.Pairing
open Finset Real
open scoped Classical

open Prob.Finite
variable {X : Type} [Fintype X] [DecidableEq X]

/-- A list of forbidden individual pairs and unordered parallel two-edge events.
Empty blocks allow the case with no two-edge events. -/
structure Ban (X : Type) (d b : ℕ) where
  forbid : X → Finset X
  block : X → Finset X
  clash : X → X → X → X → Prop
  deg : ∀ x, (forbid x).card ≤ d
  size : ∀ x, (block x).card ≤ b
  loops : ∀ x, block x ⊆ forbid x
  fsymm : ∀ {x y}, x ∈ forbid y → y ∈ forbid x
  bsymm : ∀ {x y}, x ∈ block y → y ∈ block x
  flip : ∀ {x y u v}, clash x y u v → clash y x u v
  exchange : ∀ {x y u v}, clash x y u v → clash u v x y
  parallel : ∀ {x y u v}, clash x y u v →
    (u ∈ block x ∧ v ∈ block y) ∨ (v ∈ block x ∧ u ∈ block y)
  distinct : ∀ {x y}, ¬clash x y x y

variable {d b : ℕ} (D : Ban X d b)

def Allowed (m : Matching X) := (∀ x, m.val x ∉ D.forbid x) ∧
  ∀ x u, ¬D.clash x (m.val x) u (m.val u)

def pool := univ.filter (Allowed D)

def linked (m : Matching X) (x : X) :=
  (D.block x).biUnion fun u => D.block (m.val u)

omit [Fintype X] in
lemma linked_size (m : Matching X) (x : X) : (linked D m x).card ≤ b^2 := by
  rw [sq]
  exact (card_biUnion_le_card_mul _ _ b (fun _ _ => D.size _)).trans
    (Nat.mul_le_mul_right _ (D.size _))

omit [Fintype X] [DecidableEq X] in
lemma flip_right {x y u v} (h : D.clash x y u v) : D.clash x y v u :=
  D.exchange (D.flip (D.exchange h))

omit [Fintype X] in
lemma of_clash (m : Matching X) {x y u} (h : D.clash x y u (m.val u)) :
    y ∈ linked D m x := by
  rcases D.parallel h with h|h
  · exact mem_biUnion.mpr ⟨u,h.1,D.bsymm h.2⟩
  · exact mem_biUnion.mpr ⟨m.val u,h.1,by rw [m.property.1]; exact D.bsymm h.2⟩

omit [Fintype X] in
lemma switch_edges {m : Matching X} {x y a c : X} (h : m.val x = y) (g : m.val a = c)
    (ax : a ≠ x) (_ay : a ≠ y) (i : X) :
    let n := switch y a m
    n.val i = m.val i ∨ (i = x ∧ n.val i = a) ∨ (i = a ∧ n.val i = x) ∨
      (i = y ∧ n.val i = c) ∨ (i = c ∧ n.val i = y) := by
  have hy : m.val y = x := by rw [← h,m.property.1]
  have hc : m.val c = a := by rw [← g,m.property.1]
  have xy : x ≠ y := by rw [← h]; exact (m.property.2 _).symm
  have ca : c ≠ a := by rw [← g]; exact m.property.2 _
  have cy : c ≠ y := by rw [← g,← h]; exact m.property.1.injective.ne ax
  by_cases ix : i = x
  · exact .inr (.inl ⟨ix,by simp [switch,ix,Equiv.swap_apply_of_ne_of_ne xy (Ne.symm ax),h]⟩)
  by_cases ia : i = a
  · exact .inr (.inr (.inl ⟨ia,by simp [switch,ia,hy,Equiv.swap_apply_of_ne_of_ne xy (Ne.symm ax)]⟩))
  by_cases iy : i = y
  · exact .inr (.inr (.inr (.inl ⟨iy,by simp [switch,iy,g,Equiv.swap_apply_of_ne_of_ne cy ca]⟩)))
  by_cases ic : i = c
  · exact .inr (.inr (.inr (.inr ⟨ic,by simp [switch,ic,Equiv.swap_apply_of_ne_of_ne cy ca,hc]⟩)))
  exact .inl (unchanged m iy ia (fun e => ix (m.property.1.injective (e.trans h.symm)))
    (fun e => ic (m.property.1.injective (e.trans hc.symm))))

omit [Fintype X] in
lemma rewire {m : Matching X} {x y a c : X} (hm : Allowed D m)
    (h : m.val x = y) (g : m.val a = c) (ax : a ≠ x) (ay : a ≠ y)
    (fx : a ∉ D.forbid x) (fy : c ∉ D.forbid y)
    (cx : ∀ u, ¬D.clash x a u (m.val u)) (cy : ∀ u, ¬D.clash y c u (m.val u))
    (cc : ¬D.clash x a y c) : Allowed D (switch y a m) := by
  let n := switch y a m
  have reduce (P : X → X → Prop) (rev : ∀ i j, P i j → P j i)
      (old : ∀ i, P i (m.val i)) (left : P x a) (right : P y c) (i : X) : P i (n.val i) := by
    rcases switch_edges h g ax ay i with e|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · rw [show n.val i = _ from e]; exact old i
    all_goals change P i ((switch y a m).val i); rw [f,e]
    · exact left
    · exact rev _ _ left
    · exact right
    · exact rev _ _ right
  refine ⟨reduce (fun i j => j ∉ D.forbid i) (fun _ _ h e => h (D.fsymm e)) hm.1 fx fy,?_⟩
  have clear (u v : X) (ho : ∀ i, ¬D.clash u v i (m.val i))
      (l : ¬D.clash u v x a) (r : ¬D.clash u v y c) :=
    reduce (fun i j => ¬D.clash u v i j) (fun _ _ h e => h (flip_right D e)) ho l r
  exact reduce (fun i j => ∀ u, ¬D.clash i j u (n.val u))
    (fun _ _ h u e => h u (D.flip e))
    (fun i => clear _ _ (hm.2 i) (fun e => cx i (D.exchange e)) (fun e => cy i (D.exchange e)))
    (clear _ _ cx D.distinct cc) (clear _ _ cy (fun e => cc (D.exchange e)) D.distinct)

/-- A history is specified by the set of endpoints whose mates must remain fixed. -/
structure History (S : Finset (Matching X)) (H : Finset X) : Prop where
  ok : ∀ m ∈ S, Allowed D m
  stable : ∀ m ∈ S, ∀ y ∉ H, ∀ a ∉ H, Allowed D (switch y a m) → switch y a m ∈ S

variable {S : Finset (Matching X)} {H : Finset X} {x y : X}

omit [Fintype X] in
lemma child (h : History D S H) (x y : X) : History D (fiber S x y) (insert x (insert y H)) := by
  refine ⟨fun m hm => h.ok m (mem_filter.mp hm).1,?_⟩
  intro m hm u hu v hv ha
  obtain ⟨hm,hxy⟩ := mem_filter.mp hm
  simp only [mem_insert,not_or] at hu hv
  exact mem_filter.mpr ⟨h.stable m hm u hu.2.2 v hv.2.2 ha,
    (unchanged m (Ne.symm hu.1) (Ne.symm hv.1) (hxy ▸ (Ne.symm hu.2.1)) (hxy ▸ (Ne.symm hv.2.1))).trans hxy⟩

def cost (d b : ℕ) := 2 + 2*d + 2*b^2 + b

def exclude (m : Matching X) (H : Finset X) (x y : X) :=
  ({x,y} : Finset X) ∪ H ∪ D.forbid x ∪ linked D m x ∪ D.block y ∪
    (D.forbid y ∪ linked D m y).image m.val

omit [Fintype X] in
lemma exclude_size (m : Matching X) (H : Finset X) (x y : X) :
    (exclude D m H x y).card ≤ cost d b + H.card := by
  unfold exclude
  have aux {s t : Finset X} {u v : ℕ} (hs : s.card ≤ u) (ht : t.card ≤ v) :
      (s ∪ t).card ≤ u + v := (card_union_le _ _).trans (Nat.add_le_add hs ht)
  apply (aux (aux (aux (aux (aux card_le_two le_rfl) (D.deg x)) (linked_size D m x))
    (D.size y)) (card_image_le.trans (aux (D.deg y) (linked_size D m y)))).trans
  unfold cost
  omega

omit [Fintype X] in
lemma forward (h : History D S H) (hy : y ∉ H) (m : Matching X)
    (hm : m ∈ fiber S x y) (a : X) (ha : a ∉ exclude D m H x y) :
    switch y a m ∈ S ∧ (switch y a m).val x = a := by
  obtain ⟨hm,e⟩ := mem_filter.mp hm
  simp only [exclude,mem_union,mem_insert,mem_singleton,not_or] at ha
  obtain ⟨⟨⟨⟨⟨⟨ax,ay⟩,ah⟩,fx⟩,lx⟩,by'⟩,n⟩ := ha
  have hc : m.val a ∉ D.forbid y ∪ linked D m y :=
    fun hh => n (mem_image.mpr ⟨m.val a,hh,m.property.1 _⟩)
  have xy : x ≠ y := by rw [← e]; exact (m.property.2 _).symm
  refine ⟨h.stable m hm y hy a ah (rewire D (h.ok _ hm) e rfl ax ay fx
    (fun he => hc (mem_union.mpr (.inl he))) (fun _ he => lx (of_clash D m he))
    (fun _ he => hc (mem_union.mpr (.inr (of_clash D m he)))) ?_),?_⟩
  · intro he
    rcases D.parallel he with g|g
    · exact (h.ok m hm).1 x (e.symm ▸ D.loops _ g.1)
    · exact by' (D.bsymm g.2)
  · simp [switch,Equiv.swap_apply_of_ne_of_ne xy (Ne.symm ax),e]

theorem upper (h : History D S H) (hy : y ∉ H) :
    (fiber S x y).card * (Fintype.card X - (cost d b + H.card)) ≤ S.card := by
  let T := fun m => univ \ exclude D m H x y
  calc
    _ ≤ ((fiber S x y).sigma T).card := by
      rw [card_sigma]
      apply le_trans (le_of_eq (by rw [sum_const,smul_eq_mul] :
        (fiber S x y).card * (Fintype.card X - (cost d b + H.card)) =
          ∑ _ ∈ fiber S x y, (Fintype.card X - (cost d b + H.card))))
      refine sum_le_sum fun m _ => ?_
      unfold T
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      exact Nat.sub_le_sub_left (exclude_size D m H x y) _
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p : Σ _ : Matching X, X => switch y p.2 p.1)
      · rintro ⟨m,a⟩ hp
        obtain ⟨hm,ha⟩ := mem_sigma.mp hp
        exact (forward D h hy m hm a (mem_sdiff.mp ha).2).1
      · rintro ⟨m,a⟩ hp ⟨n,c⟩ hq he
        obtain ⟨hm,ha⟩ := mem_sigma.mp hp
        obtain ⟨hn,hc⟩ := mem_sigma.mp hq
        change switch y a m = switch y c n at he
        have e := (forward D h hy m hm a (mem_sdiff.mp ha).2).2
        rw [he,(forward D h hy n hn c (mem_sdiff.mp hc).2).2] at e
        subst c
        have em := congrArg (switch y a) he
        rw [switch_twice,switch_twice] at em
        subst n
        rfl

def slack (d b : ℕ) := cost d b + 4

lemma targets (h : History D S H) (hx : x ∉ H) (hh : H.card ≤ 4) (T : Finset X) :
    (S.filter fun m => m.val x ∈ T).card * (Fintype.card X - slack d b) ≤ T.card * S.card := by
  rw [← sum_card_fiberwise_eq_card_filter S T (fun m => m.val x),sum_mul]
  apply le_trans _ (le_of_eq (show ∑ _ ∈ T, S.card = T.card * S.card by simp))
  refine sum_le_sum fun y _ => ?_
  have e : (S.filter fun m => m.val x = y) = fiber S y x := by
    ext m
    simp only [fiber,mem_filter]
    exact and_congr_right fun _ => ⟨fun he => by rw [← he,m.property.1],
      fun he => by rw [← he,m.property.1]⟩
  rw [e]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.add_le_add_left hh _) _))
    (upper D h hx)

def near (S : Finset (Matching X)) (x u : X) :=
  S.filter fun m => m.val u ≠ x ∧ m.val x ∈ D.block (m.val u)

lemma near_bound (h : History D S H) (hx : x ∉ H) (hh : H.card ≤ 2) (u : X) (hu : u ≠ x) :
    (near D S x u).card * (Fintype.card X - slack d b) ≤ b * S.card := by
  have e (R : Finset (Matching X)) : ∑ v, (fiber R u v).card = R.card := by
    simpa [fiber] using sum_card_fiberwise_eq_card_filter R univ (fun m => m.val u)
  rw [← e (near D S x u),← e S,sum_mul,mul_sum]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v = x
  · subst v
    have he : fiber (near D S x u) u x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hm,e'⟩ := mem_filter.mp hm
      exact (mem_filter.mp hm).2.1 e'
    simp [he]
  have sub : fiber (near D S x u) u v ⊆
      (fiber S u v).filter fun m => m.val x ∈ D.block v := by
    intro m hm
    obtain ⟨hm,e'⟩ := mem_filter.mp hm
    obtain ⟨hm,_,h'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,e'⟩,e' ▸ h'⟩
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    ((targets D (child D h u v) (x := x) (by simp [hu.symm,Ne.symm hv,hx])
      (by have := card_insert_le u (insert v H); have := card_insert_le v H; omega)
      (D.block v)).trans (Nat.mul_le_mul_right _ (D.size v)))

def danger (S : Finset (Matching X)) (a y : X) :=
  (S.filter fun m => m.val y ∈ D.forbid a) ∪
    ((D.block a).erase y).biUnion (near D S y)

lemma danger_bound (h : History D S H) (hy : y ∉ H) (hh : H.card ≤ 2) (a : X) :
    (danger D S a y).card * (Fintype.card X - slack d b) ≤ (d+b^2) * S.card := by
  unfold danger
  apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
  rw [add_mul,add_mul]
  apply Nat.add_le_add
  · exact (targets D h hy (by omega) _).trans (Nat.mul_le_mul_right _ (D.deg _))
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_sum (fun u hu => near_bound D h hy hh u (mem_erase.mp hu).1)).trans
  rw [sum_const,smul_eq_mul,← mul_assoc,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((card_le_card (erase_subset _ _)).trans (D.size a)))

lemma safe {m : Matching X} {a : X} (hm : m ∈ S) (ha : a ∉ D.block y)
    (h : m ∉ danger D S a y) :
    m.val y ∉ D.forbid a ∧ ∀ u, ¬D.clash a (m.val y) u (m.val u) := by
  have f : m.val y ∉ D.forbid a := fun e => h (mem_union_left _ (mem_filter.mpr ⟨hm,e⟩))
  have aux (u : X) (hu : u ∈ D.block a) (hv : m.val y ∈ D.block (m.val u)) : False := by
    have uy : u ≠ y := by rintro rfl; exact ha (D.bsymm hu)
    have muy : m.val u ≠ y := by
      intro e
      rw [e] at hv
      exact f (by rw [← e,m.property.1]; exact D.loops _ hu)
    exact h (mem_union_right _ (mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨uy,hu⟩,
      mem_filter.mpr ⟨hm,muy,hv⟩⟩))
  refine ⟨f,fun u he => ?_⟩
  rcases D.parallel he with g|g
  · exact aux u g.1 (D.bsymm g.2)
  · exact aux (m.val u) g.1 (by rw [m.property.1]; exact D.bsymm g.2)

def failures (S : Finset (Matching X)) (x y : X) :=
  ((D.block x).biUnion fun u => S.filter fun m => m.val u ∈ D.block y) ∪
    (S.filter fun m => m.val x ∈ D.block y) ∪
    ((univ.erase y).biUnion fun a => danger D (fiber S x a) a y)

lemma failures_bound (h : History D S ∅) (ex : x ≠ y) :
    (failures D S x y).card * (Fintype.card X - slack d b) ≤
      (b^2+b+(d+b^2)) * S.card := by
  unfold failures
  apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
  rw [add_mul,add_mul]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_right _ (card_union_le _ _)).trans
    rw [add_mul,add_mul]
    apply Nat.add_le_add
    · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul]
      apply (sum_le_sum (fun u _ => targets D h (x := u) (by simp) (by simp) (D.block y))).trans
      rw [sum_const,smul_eq_mul,← mul_assoc,sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (D.size _) (D.size _))
    exact (targets D h (x := x) (by simp) (by simp) _).trans (Nat.mul_le_mul_right _ (D.size y))
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  have ht (a : X) (ha : a ∈ univ.erase y) :
      (danger D (fiber S x a) a y).card * (Fintype.card X - slack d b) ≤
        (d+b^2) * (fiber S x a).card := by
    exact danger_bound D (child D h x a) (by simp [ex.symm,(mem_erase.mp ha).1.symm])
      (by simpa using card_le_two (a := x) (b := a)) a
  apply (sum_le_sum ht).trans
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le ..

lemma lower (h : History D S ∅) (ex : x ≠ y) (f : y ∉ D.forbid x) :
    S.card ≤ (fiber S x y).card * Fintype.card X + (failures D S x y).card := by
  let T := S \ failures D S x y
  have e : S.card ≤ T.card + (failures D S x y).card := by
    have := card_sdiff_add_card_inter S (failures D S x y)
    exact this.ge.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  apply e.trans
  apply Nat.add_le_add_right
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (fun m : Matching X => (switch (m.val x) y m,m.val x))
  · intro m hm
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨?_,?_⟩,mem_univ _⟩
    · by_cases hy : m.val x = y
      · simpa [hy,switch] using hm
      have ha : m.val x ∉ D.block y :=
        fun g => hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,g⟩)))
      have hs := safe D (S := fiber S x (m.val x)) (mem_filter.mpr ⟨hm,rfl⟩) ha
        (fun g => hn (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hy,mem_univ _⟩,g⟩)))
      apply h.stable m hm _ (by simp) _ (by simp)
      apply rewire D (h.ok _ hm) rfl rfl ex.symm (Ne.symm hy) f hs.1 _ hs.2
      · intro g
        rcases D.parallel g with a|a
        · exact (h.ok _ hm).1 x (D.loops _ a.1)
        · exact ha a.2
      · intro u g
        apply hn
        apply mem_union_left
        apply mem_union_left
        rcases D.parallel g with a|a
        · exact mem_biUnion.mpr ⟨u,a.1,mem_filter.mpr ⟨hm,a.2⟩⟩
        · exact mem_biUnion.mpr ⟨m.val u,a.1,mem_filter.mpr ⟨hm,by rw [m.property.1]; exact a.2⟩⟩
    · simp [switch,Equiv.swap_apply_of_ne_of_ne (m.property.2 x).symm ex]
  · intro m _ n _ he
    have h₁ : switch (m.val x) y m = switch (n.val x) y n := congrArg Prod.fst he
    have h₂ : m.val x = n.val x := congrArg Prod.snd he
    rw [h₂] at h₁
    exact (Function.Involutive.injective (switch_twice (n.val x) y)) h₁

def chance (S : Finset (Matching X)) (x y : X) :=
  ((fiber S x y).card : ℝ) / S.card

/-- Lemma 5.5 with an explicit error, valid also with a partially forbidden list. -/
theorem pairing (h : History D S ∅) (hs : S.Nonempty)
    (ex : x ≠ y) (hf : y ∉ D.forbid x) (hk : 2 * slack d b ≤ Fintype.card X) :
    |(Fintype.card X : ℝ) * chance S x y - 1| ≤ 2 * slack d b / (Fintype.card X : ℝ) := by
  have hx : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hu := upper D (x := x) h (y := y) (by simp)
  rw [card_empty,add_zero] at hu
  have he := failures_bound D h ex
  have hl := lower D h ex hf
  have sc : cost d b ≤ slack d b := by unfold slack; omega
  have bc : b^2+b+(d+b^2) ≤ slack d b := by unfold slack cost; omega
  have u : ((fiber S x y).card : ℝ) * (Fintype.card X - (slack d b:ℝ)) ≤ S.card := by
    rw [← Nat.cast_sub (by omega : slack d b ≤ Fintype.card X)]
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left sc _)).trans hu
  have l : (S.card : ℝ) ≤ (fiber S x y).card * (Fintype.card X : ℝ) +
      (failures D S x y).card := by exact_mod_cast hl
  have g : ((failures D S x y).card : ℝ) * (Fintype.card X - (slack d b:ℝ)) ≤
      (slack d b : ℝ) * S.card := by
    rw [← Nat.cast_sub (by omega : slack d b ≤ Fintype.card X)]
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ bc)
  have ks : 2 * (slack d b : ℝ) ≤ Fintype.card X := by exact_mod_cast hk
  have kp : (0:ℝ) < Fintype.card X := by
    exact_mod_cast (show 0 < Fintype.card X by unfold slack at hk; omega)
  have uh : ((fiber S x y).card : ℝ) * Fintype.card X ≤ 2*S.card := by
    nlinarith [mul_le_mul_of_nonneg_left ks (Nat.cast_nonneg (α := ℝ) (fiber S x y).card)]
  unfold chance
  rw [abs_le]
  constructor
  · rw [← neg_div,← mul_div_assoc,div_sub_one hx.ne',div_le_div_iff₀ kp hx]
    linarith only [mul_le_mul_of_nonneg_right l kp.le,g,
      mul_le_mul_of_nonneg_left ks (Nat.cast_nonneg (α := ℝ) (failures D S x y).card)]
  · rw [← mul_div_assoc,div_sub_one hx.ne',div_le_div_iff₀ hx kp]
    linarith only [mul_le_mul_of_nonneg_right u kp.le,
      mul_le_mul_of_nonneg_right uh (Nat.cast_nonneg (α := ℝ) (slack d b))]

theorem pairing_pool (hs : (pool D).Nonempty) (ex : x ≠ y) (hf : y ∉ D.forbid x)
    (hk : 2 * slack d b ≤ Fintype.card X) :
    |(Fintype.card X : ℝ) * chance (pool D) x y - 1| ≤ 2 * slack d b / (Fintype.card X : ℝ) :=
  pairing D ⟨fun _ hm => (mem_filter.mp hm).2,fun _ _ _ _ _ _ ha => mem_filter.mpr
    ⟨mem_univ _,ha⟩⟩ hs ex hf hk

lemma log_avoidance {p k δ : ℝ} (hk : 4 ≤ k) (hp : 0 ≤ p)
    (he : |k*p-1| ≤ δ) (hd : δ ≤ 1) :
    p < 1 ∧ |log (1-p) + 1/k| ≤ 8/k^2 + δ/k := by
  have k0 : 0 < k := by linarith
  have kp : p ≤ 2/k := (le_div_iff₀ k0).mpr (by linarith [(abs_le.mp he).2])
  have hp' : p ≤ 1/2 := kp.trans ((div_le_iff₀ k0).mpr (by linarith))
  have h := Real.abs_log_sub_add_sum_range_le
    (show |p| < 1 by rw [abs_of_nonneg hp]; linarith) 1
  norm_num [abs_of_nonneg hp] at h
  have h1 : p^2/(1-p) ≤ 8/k^2 := by
    calc
      _ ≤ (2/k)^2 / (1/2) := by gcongr; linarith
      _ = _ := by ring
  have h2 : |1/k-p| ≤ δ/k := by
    rw [show 1/k-p = -(k*p-1)/k by field_simp; ring,abs_div,abs_neg,abs_of_pos k0]
    gcongr
  refine ⟨by linarith,?_⟩
  rw [show log (1-p)+1/k = (p+log (1-p)) + (1/k-p) by ring]
  exact (abs_add_le ..).trans (add_le_add (h.trans h1) h2)

def nbr (E : Finset (X × X)) (x : X) := univ.filter fun y => (x,y) ∈ E ∨ (y,x) ∈ E

def individual (E : Finset (X × X)) (hd : ∀ x, (nbr E x).card ≤ d) : Ban X d 0 where
  forbid := nbr E
  block := fun _ => ∅
  clash := fun _ _ _ _ => False
  deg := hd
  size := by simp
  loops := by simp
  fsymm := fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
  bsymm := by simp
  flip := id
  exchange := id
  parallel := False.elim
  distinct := id

def avoid (E : Finset (X × X)) :=
  (univ : Finset (Matching X)).filter fun m => ∀ p ∈ E, m.val p.1 ≠ p.2

lemma pool_individual (E : Finset (X × X)) (hd : ∀ x, (nbr E x).card ≤ d) :
    pool (individual E hd) = avoid E := by
  ext m
  rw [pool,avoid,mem_filter,mem_filter,and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
  simp only [Allowed,individual,nbr,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,_⟩ ⟨x,y⟩ hxy he
    exact h x (.inl (by exact (show m.val x = y from he).symm ▸ hxy))
  · intro h
    refine ⟨fun x g => ?_,by simp⟩
    rcases g with g|g
    · exact h (x,m.val x) g rfl
    · exact h (m.val x,x) g (m.property.1 _)

omit [DecidableEq X] in
lemma matching_exists (he : Even (Fintype.card X)) : Nonempty (Matching X) := by
  have h := Palette.matching_count X
  rw [Gauss.Moments.pairs,ite_eq_left he] at h
  have hp : 0 < Nat.card (Matching X) := by
    exact_mod_cast (show (0:ℝ) < Nat.card (Matching X) by
      rw [h]; exact_mod_cast Nat.doubleFactorial_pos _)
  exact Nat.card_pos_iff.mp hp |>.1

def logCost (k d : ℕ) : ℝ := (8 + 2 * (slack d 0 : ℝ))/(k : ℝ)^2

/-- Sequential avoidance. E lists each unordered pair once in either orientation. -/
theorem sequential (he : Even (Fintype.card X)) (hk : 2 * slack d 0 ≤ Fintype.card X)
    (E : Finset (X × X)) (ho : ∀ p ∈ E, p.swap ∉ E) (hd : ∀ x, (nbr E x).card ≤ d) :
    (avoid E).Nonempty ∧
      |log ((avoid E).card / (Fintype.card (Matching X) : ℝ)) +
        E.card / (Fintype.card X : ℝ)| ≤ E.card * logCost (Fintype.card X) d := by
  let : Nonempty (Matching X) := matching_exists he
  have hk' : (4:ℝ) ≤ Fintype.card X := by
    exact_mod_cast (show 4 ≤ Fintype.card X by unfold slack cost at hk; omega)
  have kp : (0:ℝ) < Fintype.card X := by linarith
  induction E using Finset.induction_on with
  | empty =>
    have hh : avoid (∅ : Finset (X × X)) = univ := by ext; simp [avoid]
    simp [hh,Fintype.card_ne_zero]
  | @insert p E hp ih =>
    obtain ⟨x,y⟩ := p
    have ho' : (y,x) ∉ insert (x,y) E := ho _ (mem_insert_self ..)
    have ex : x ≠ y := by rintro rfl; exact ho' (mem_insert_self ..)
    have hd' (u) : (nbr E u).card ≤ d := by
      apply le_trans _ (hd u)
      apply card_le_card
      intro v hv
      simp [nbr] at hv ⊢
      tauto
    obtain ⟨hs,hl⟩ := ih (fun p h h' => ho _ (mem_insert_of_mem h) (mem_insert_of_mem h')) hd'
    have hf : y ∉ (individual E hd').forbid x := by
      change y ∉ nbr E x
      simp [nbr,hp,show (y,x) ∉ E from fun h => ho' (mem_insert_of_mem h)]
    have hc := pairing_pool (individual E hd') (by rwa [pool_individual]) ex hf hk
    rw [pool_individual] at hc
    have hdlt : 2*(slack d 0 : ℝ)/Fintype.card X ≤ 1 :=
      (div_le_iff₀ kp).mpr (by rw [one_mul]; exact_mod_cast hk)
    obtain ⟨hp',hb⟩ := log_avoidance hk' (by unfold chance; positivity) hc hdlt
    have eq : avoid (insert (x,y) E) = (avoid E).filter fun m => m.val x ≠ y := by
      ext; simp [avoid,and_comm]
    let A := avoid E
    have count : (fiber A x y).card + (avoid (insert (x,y) E)).card = A.card := by
      rw [eq]
      exact card_filter_add_card_filter_not _
    have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hs
    have e : 1 - chance A x y = ((avoid (insert (x,y) E)).card : ℝ)/A.card := by
      rw [chance,one_sub_div ap.ne']
      congr 1
      exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast count.symm)
    have ht : (0:ℝ) < (avoid (insert (x,y) E)).card := by
      have ht : 0 < 1 - chance A x y := sub_pos.mpr hp'
      rw [e] at ht
      exact (div_pos_iff_of_pos_right ap).mp ht
    refine ⟨card_pos.mp (by exact_mod_cast ht),?_⟩
    have hi : ((avoid (insert (x,y) E)).card : ℝ) / Fintype.card (Matching X) =
        (A.card / (Fintype.card (Matching X) : ℝ)) * (1-chance A x y) := by
      rw [e]; field_simp
    rw [hi,log_mul (by positivity) (sub_pos.mpr hp').ne',card_insert_of_notMem hp]
    push_cast
    rw [add_div,add_mul,one_mul,add_add_add_comm]
    apply (abs_add_le ..).trans
    apply add_le_add hl
    exact hb.trans_eq (by unfold logCost; ring)

theorem overlap_tail (W : Finset X) (he : Even (Fintype.card X)) (hk : 1 < Fintype.card X)
    {t : ℝ} (ht : 0 ≤ t) :
    uProb (fun m => t ≤ |inside W m - (W.card.choose 2 : ℝ) / ((Fintype.card X:ℝ)-1)|) ≤
      2*exp (-(t^2)/(4*Fintype.card X)) := by
  let : Nonempty (Matching X) := matching_exists he
  obtain ⟨l,hl⟩ := he
  have e : Fintype.card X = 2*l := by omega
  apply (inside_azuma W e (by omega) ht).trans_eq
  rw [show 4*(Fintype.card X:ℝ) = 2*(4*l) by rw [e]; push_cast; ring]

/-! ### Independent matchings
We expose collision events instead of whole matchings. Conditional on all other
coordinates, the remaining matching only has individual forbidden pairs. -/

section Independent
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {W : I → Finset V}
abbrev Family (W : I → Finset V) := ∀ i, Matching ↥(W i)

def Has (m : Family W) (i : I) (x y : V) :=
  ∃ u : W i, u.val = x ∧ ((m i).val u).val = y

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma reverse_has {m : Family W} {i : I} {x y : V} (h : Has m i x y) : Has m i y x := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨(m i).val u,rfl,congrArg Subtype.val ((m i).property.1 u)⟩

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma has_iff (m : Family W) (i : I) (x y : W i) :
    Has m i x.val y.val ↔ (m i).val x = y := by
  refine ⟨fun ⟨u,e,h⟩ => ?_,fun h => ⟨x,rfl,congrArg Subtype.val h⟩⟩
  have he : u = x := Subtype.ext e
  subst u
  exact Subtype.ext h

structure Collisions (I V : Type) where
  ban : I → I → V → V → Prop
  sym : ∀ {i j x y}, ban i j x y → ban j i x y
  rev : ∀ {i j x y}, ban i j x y → ban i j y x
  diff : ∀ {i j x y}, ban i j x y → i ≠ j

variable (R : Collisions I V)

def Clear (m : Family W) := ∀ i j x y, R.ban i j x y → Has m i x y → ¬ Has m j x y
def blocked (m : Family W) (i : I) (x y : V) :=
  ∃ j, R.ban i j x y ∧ Has m j x y

def bans (m : Family W) (i : I) : Ban ↥(W i) (Fintype.card I) 0 where
  forbid := fun u => univ.filter fun v => blocked R m i u.val v.val
  block := fun _ => ∅
  clash := fun _ _ _ _ => False
  deg := by
    intro u
    let s (j : I) := (univ : Finset ↥(W i)).filter fun v => Has m j u.val v.val
    have h (j) : (s j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,hx,ex⟩ := (mem_filter.mp ha).2
      obtain ⟨y,hy,ey⟩ := (mem_filter.mp hb).2
      have e : x = y := Subtype.ext (hx.trans hy.symm)
      subst y
      exact Subtype.ext (ex.symm.trans ey)
    apply le_trans _ (show (univ.biUnion s).card ≤ Fintype.card I by
      simpa using card_biUnion_le_card_mul univ s 1 (fun j _ => h j))
    apply card_le_card
    intro v hv
    obtain ⟨j,_,g⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  size := by simp
  loops := by simp
  fsymm := by
    intro x y h
    obtain ⟨j,hj,g⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,j,R.rev hj,reverse_has g⟩
  bsymm := by simp
  flip := id
  exchange := id
  parallel := False.elim
  distinct := id

def OutsideEvent (i : I) (P : Family W → Prop) :=
  ∀ m n, (∀ j, j ≠ i → m j = n j) → P m → P n

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma blocked_outside (i : I) (x y : V) :
    OutsideEvent i (fun m : Family W => blocked R m i x y) := by
  rintro m n e ⟨j,hj,u,hx,hy⟩
  exact ⟨j,hj,u,hx,by rw [← e j (R.diff hj).symm]; exact hy⟩

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma has_outside {i j : I} (h : j ≠ i) (x y : V) :
    OutsideEvent i (fun m : Family W => Has m j x y) := by
  rintro m n e ⟨u,hx,hy⟩
  exact ⟨u,hx,by rw [← e j h]; exact hy⟩

def others (m : Family W) (i : I) :=
  ∀ l j x y, l ≠ i → j ≠ i → R.ban l j x y → Has m l x y → ¬Has m j x y

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] in
lemma others_outside (i : I) : OutsideEvent i (fun m : Family W => others R m i) := by
  intro m n e h l j x y hl hj hb h₁ h₂
  exact h l j x y hl hj hb (has_outside hl x y n m (fun z hz => (e z hz).symm) h₁)
    (has_outside hj x y n m (fun z hz => (e z hz).symm) h₂)

omit [Fintype V] [DecidableEq I] in
lemma clear_split (m n : Family W) (i : I) (e : ∀ j, j ≠ i → m j = n j) :
    Clear R m ↔ others R n i ∧ m i ∈ pool (bans R n i) := by
  rw [pool,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · intro h
    refine ⟨others_outside R i m n e (fun l j x y _ _ => h l j x y),?_,by simp [bans]⟩
    intro u hu
    obtain ⟨j,hj,h'⟩ := (mem_filter.mp hu).2
    exact h i j _ _ hj ⟨u,rfl,rfl⟩
      (has_outside (R.diff hj).symm _ _ n m (fun z hz => (e z hz).symm) h')
  · rintro ⟨ho,ha⟩
    have aux (j x y) (hb : R.ban i j x y) (hi : Has m i x y) (hj : Has m j x y) : False := by
      obtain ⟨u,rfl,rfl⟩ := hi
      exact ha.1 u (mem_filter.mpr ⟨mem_univ _,j,hb,has_outside (R.diff hb).symm _ _ m n e hj⟩)
    intro l j x y hb h₁ h₂
    by_cases hl : l = i
    · subst l; exact aux _ _ _ hb h₁ h₂
    by_cases hj : j = i
    · subst j; exact aux _ _ _ (R.sym hb) h₂ h₁
    exact others_outside R i n m (fun z hz => (e z hz).symm) ho l j x y hl hj hb h₁ h₂

def weight (P : Family W → Prop) : ℝ := ∑ m, if Clear R m ∧ P m then (1:ℝ) else 0

abbrev Other (W : I → Finset V) (i : I) := ∀ j : {j // j ≠ i}, Matching ↥(W j.val)

def join (i : I) (r : Other W i) (m : Matching ↥(W i)) : Family W :=
  (Equiv.piSplitAt i (fun j => Matching ↥(W j))).symm (m,r)

omit [Fintype V] [Fintype I] [DecidableEq V] in
lemma join_at (i : I) (r : Other W i) (m : Matching ↥(W i)) : join i r m i = m := by
  simp [join,Equiv.piSplitAt_symm_apply]

omit [Fintype V] [Fintype I] [DecidableEq V] in
lemma join_else (i : I) (r : Other W i) (m n : Matching ↥(W i)) (j) (hj : j ≠ i) :
    join i r m j = join i r n j := by simp [join,Equiv.piSplitAt_symm_apply,hj]

def parts (i : I) (r : Other W i) (P : Family W → Prop) :=
  univ.filter fun m => Clear R (join i r m) ∧ P (join i r m)

omit [Fintype V] in
lemma decompose (i : I) (P : Family W → Prop) :
    weight R P = ∑ r : Other W i, ((parts R i r P).card : ℝ) := by
  unfold weight
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun j => Matching ↥(W j))).symm,
    Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun r _ => sum_boole _ _

variable {i : I} {P : Family W → Prop}

omit [Fintype V] in
lemma parts_pool (hp : OutsideEvent i P) (r : Other W i) {m : Matching ↥(W i)}
    (hm : m ∈ parts R i r P) :
    parts R i r P = pool (bans R (join i r m) i) := by
  obtain ⟨hc,hp'⟩ := (mem_filter.mp hm).2
  have ho := ((clear_split R _ _ i (join_else i r m m)).mp hc).1
  ext n
  have hn := hp _ _ (join_else i r m n) hp'
  rw [parts,mem_filter,and_iff_right (mem_univ _),and_iff_left hn,
    clear_split R _ _ i (join_else i r n m),and_iff_right ho,join_at]

omit [Fintype V] [Fintype I] in
lemma parts_hit (r : Other W i) (P : Family W → Prop) (x y : W i) :
    parts R i r (fun m => P m ∧ Has m i x.val y.val) = fiber (parts R i r P) x y := by
  ext m
  simp only [parts,fiber,mem_filter,has_iff,join_at,and_assoc,mem_univ,true_and]

omit [Fintype V] in
lemma single_slice (hp : OutsideEvent i P) (r : Other W i) (x y : W i) (hne : x ≠ y)
    {ε : ℝ} (he : 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W i).card)
    (hs : 2*slack (Fintype.card I) 0 ≤ (W i).card) :
    let a := ((parts R i r P).card : ℝ)
    let t := ((parts R i r (fun m => P m ∧ Has m i x.val y.val)).card : ℝ)
    let l := ((parts R i r (fun m => P m ∧ blocked R m i x.val y.val)).card : ℝ)
    (W i).card * t ≤ (1+ε)*a ∧ (1-ε)*a ≤ (W i).card*t + l := by
  dsimp only
  rw [parts_hit]
  have hpos : (0:ℝ) < (W i).card := by
    exact_mod_cast (show 0 < (W i).card by unfold slack cost at hs; omega)
  have ep : 0 ≤ ε := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) he) hpos
  rcases (parts R i r P).eq_empty_or_nonempty with h|⟨m,hm⟩
  · simp [h,fiber]
  let D := bans R (join i r m) i
  have h := parts_pool R hp r hm
  have ht : m ∈ pool D := h ▸ hm
  rw [h]
  by_cases hf : y ∈ D.forbid x
  · have e : fiber (pool D) x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn,g⟩ := mem_filter.mp hn
      exact (mem_filter.mp hn).2.1 x (g ▸ hf)
    have hb : blocked R (join i r m) i x.val y.val := (mem_filter.mp hf).2
    have eb : parts R i r (fun n => P n ∧ blocked R n i x.val y.val) = pool D := by
      rw [← show parts R i r P = pool D from h]
      ext n
      simp only [parts,mem_filter,and_iff_left (blocked_outside R i _ _ _ _ (join_else i r m n) hb)]
    change (W i).card * ((fiber (pool D) x y).card : ℝ) ≤ _ ∧ _
    rw [eb,e]
    simp only [card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact ⟨by positivity,by nlinarith [mul_nonneg ep (Nat.cast_nonneg (α := ℝ) (pool D).card)]⟩
  have b := pairing_pool D ⟨m,ht⟩ hne hf (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe,chance,← mul_div_assoc] at b
  have hb := b.trans ((div_le_iff₀ hpos).mpr he)
  have hq : (0:ℝ) < (pool D).card := by exact_mod_cast card_pos.mpr ⟨m,ht⟩
  rw [div_sub_one hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq,abs_le] at hb
  constructor
  · linarith
  · exact le_trans (by linarith : (1-ε)*(pool D).card ≤ (W i).card *
      ((fiber (pool D) x y).card : ℝ)) (le_add_of_nonneg_right (by positivity))

omit [Fintype V] in
lemma single_weight (hp : OutsideEvent i P) (x y : W i) (hne : x ≠ y)
    {ε : ℝ} (he : 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W i).card)
    (hs : 2*slack (Fintype.card I) 0 ≤ (W i).card) :
    let t := weight R (fun m => P m ∧ Has m i x.val y.val)
    let l := weight R (fun m => P m ∧ blocked R m i x.val y.val)
    (W i).card * t ≤ (1+ε)*weight R P ∧ (1-ε)*weight R P ≤ (W i).card*t + l := by
  dsimp only
  simp only [decompose R i,mul_sum,← sum_add_distrib]
  exact ⟨sum_le_sum (fun r _ => (single_slice R hp r x y hne he hs).1),
    sum_le_sum (fun r _ => (single_slice R hp r x y hne he hs).2)⟩

omit [Fintype V] in
lemma weight_pos (P : Family W → Prop) : 0 ≤ weight R P := by
  exact sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype V] in
lemma weight_false (h : ∀ m, ¬P m) : weight R P = 0 := by simp [weight,h]

omit [Fintype V] in
lemma blocked_weight {ε : ℝ} (he : ∀ j, 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W j).card)
    (hs : ∀ j, 2*slack (Fintype.card I) 0 ≤ (W j).card)
    (ep : ε ∈ Set.Icc (0:ℝ) 1) (x y : V) (ne : x ≠ y)
    (hp : ∀ j, R.ban i j x y → OutsideEvent j P) :
    weight R (fun m => P m ∧ blocked R m i x y) ≤ ε * weight R P := by
  let f (j : I) (m : Family W) := P m ∧ R.ban i j x y ∧ Has m j x y
  have h : weight R (fun m => P m ∧ blocked R m i x y) ≤ ∑ j, weight R (f j) := by
    unfold weight
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_le_sum
    intro m _
    split
    · rename_i a
      obtain ⟨hc,hp',j,hj,hh⟩ := a
      refine le_trans ?_ (single_le_sum ?_ (mem_univ j))
      · rw [ite_eq_left (show Clear R m ∧ f j m from ⟨hc,hp',hj,hh⟩)]
      · intro l _
        split <;> norm_num
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  apply h.trans
  have cp : 0 < (Fintype.card I:ℝ) := by
    let : Nonempty I := ⟨i⟩
    positivity
  rw [← mul_le_mul_iff_right₀ cp,mul_sum]
  have g (j : I) : Fintype.card I * weight R (f j) ≤ ε * weight R P := by
    by_cases hn : ∃ m, f j m
    · obtain ⟨m,_,hj,u,hu,eu⟩ := hn
      let a : W j := ⟨x,hu ▸ u.property⟩
      let b : W j := ⟨y,eu ▸ ((m j).val u).property⟩
      have e : f j = fun m => P m ∧ Has m j a.val b.val := by ext; simp [f,hj,a,b]
      rw [e]
      have t := (single_weight R (hp j hj) a b (fun h => ne (congrArg Subtype.val h))
        (he j) (hs j)).1
      have p := weight_pos R P
      have q := weight_pos R (fun m => P m ∧ Has m j a.val b.val)
      have sc : 2 * (Fintype.card I:ℝ) ≤ ε * (W j).card := by
        apply le_trans _ (he j)
        exact_mod_cast Nat.mul_le_mul_left 2 (show Fintype.card I ≤ slack (Fintype.card I) 0 by
          unfold slack cost; omega)
      linarith only [mul_le_mul_of_nonneg_left t ep.1,mul_le_mul_of_nonneg_right sc q,
        mul_le_mul_of_nonneg_right ep.2 (mul_nonneg ep.1 p)]
    · rw [weight_false R (not_exists.mp hn),mul_zero]
      exact mul_nonneg ep.1 (weight_pos R P)
  exact (sum_le_sum (fun j _ => g j)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

omit [Fintype V] in
theorem single_collision {ε : ℝ}
    (he : ∀ j, 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W j).card)
    (hs : ∀ j, 2*slack (Fintype.card I) 0 ≤ (W j).card)
    (ep : ε ∈ Set.Icc (0:ℝ) 1)
    (x y : W i) (hne : x ≠ y) (hp : OutsideEvent i P)
    (hj : ∀ j, R.ban i j x.val y.val → OutsideEvent j P) :
    let a := (W i).card * weight R (fun m => P m ∧ Has m i x.val y.val)
    (1-2*ε)*weight R P ≤ a ∧ a ≤ (1+ε)*weight R P := by
  have e := single_weight R hp x y hne (he i) (hs i)
  have b := blocked_weight R he hs ep x.val y.val (fun h => hne (Subtype.ext h)) hj
  exact ⟨by linarith [e.2],e.1⟩

def massAll (W : I → Finset V) := weight R (fun _ : Family W => True)

omit [Fintype V] in
theorem double_collision {ε : ℝ}
    (he : ∀ j, 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W j).card)
    (hs : ∀ j, 2*slack (Fintype.card I) 0 ≤ (W j).card)
    (ep : ε ∈ Set.Icc (0:ℝ) (1/2)) {j : I} (hij : i ≠ j)
    {x y : V} (hx : x ∈ W i ∩ W j) (hy : y ∈ W i ∩ W j)
    (hne : x ≠ y) (hb : ¬R.ban i j x y) :
    |((W i).card : ℝ)*(W j).card * weight R (fun m : Family W => Has m i x y ∧ Has m j x y) -
      massAll R W| ≤ 4*ε*massAll R W := by
  have ep' : ε ∈ Set.Icc (0:ℝ) 1 := ⟨ep.1,by linarith [ep.2]⟩
  let u : W i := ⟨x,(mem_inter.mp hx).1⟩
  let v : W i := ⟨y,(mem_inter.mp hy).1⟩
  let a : W j := ⟨x,(mem_inter.mp hx).2⟩
  let b : W j := ⟨y,(mem_inter.mp hy).2⟩
  have e := single_collision R he hs ep' u v (fun h => hne (congrArg Subtype.val h))
    (P := fun _ => True) (by intro _ _ _ _; trivial) (by intro _ _ _ _ _ _; trivial)
  simp only [true_and,u,v] at e
  have t := single_collision R he hs ep' a b (fun h => hne (congrArg Subtype.val h))
    (has_outside hij x y) (fun l hl => has_outside (fun eq => by subst l; exact hb (R.sym hl)) x y)
  simp only [a,b] at t
  have hw : 0 ≤ massAll R W := weight_pos R _
  have en := ep.1
  have lo := mul_le_mul_of_nonneg_left e.1 (show 0 ≤ 1-2*ε by linarith [ep.2])
  have hi := mul_le_mul_of_nonneg_left e.2 (show 0 ≤ 1+ε by linarith)
  have ll := mul_le_mul_of_nonneg_left t.1 (Nat.cast_nonneg (α := ℝ) (W i).card)
  have uu := mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg (α := ℝ) (W i).card)
  have g := mul_nonneg (sq_nonneg ε) hw
  have f := mul_le_mul_of_nonneg_right ep'.2 (mul_nonneg en hw)
  unfold massAll at *
  rw [abs_le]
  constructor <;> linarith

end Independent

section Lists

variable {I V : Type} [Fintype I] [LinearOrder I] [LinearOrder V] {W : I → Finset V}
abbrev Event (I V : Type) := Σ _ : I × I, V × V

def ordered {T : Type} [LinearOrder T] (s : Finset T) :=
  (s ×ˢ s).filter fun p => p.1 < p.2

def events (W : I → Finset V) : Finset (Event I V) :=
  (ordered univ).sigma fun p => ordered (W p.1 ∩ W p.2)

def restrictions (E : Finset (Event I V)) : Collisions I V where
  ban := fun i j x y => i ≠ j ∧ (⟨(min i j,max i j),(min x y,max x y)⟩ : Event I V) ∈ E
  sym := by intro i j x y h; rw [min_comm j,max_comm j]; exact ⟨h.1.symm,h.2⟩
  rev := by intro i j x y h; rw [min_comm y,max_comm y]; exact h
  diff := fun h => h.1

def jointHit (m : Family W) (e : Event I V) :=
  Has m e.1.1 e.2.1 e.2.2 ∧ Has m e.1.2 e.2.1 e.2.2

omit [Fintype I] in
lemma joint_order (m : Family W) (i j : I) (x y : V) :
    jointHit m ⟨(min i j,max i j),(min x y,max x y)⟩ ↔ Has m i x y ∧ Has m j x y := by
  have a (l : I) : Has m l (min x y) (max x y) ↔ Has m l x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h]
    exact ⟨reverse_has,reverse_has⟩
  simp only [jointHit,a]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,and_comm]

lemma clear_iff {E : Finset (Event I V)} (hE : E ⊆ events W) (m : Family W) :
    Clear (restrictions E) m ↔ ∀ e ∈ E, ¬jointHit m e := by
  constructor
  · rintro h ⟨⟨i,j⟩,x,y⟩ he ⟨hi,hj⟩
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp (hE he)
    have h₃ : i < j := (mem_filter.mp h₁).2
    have h₄ : x < y := (mem_filter.mp h₂).2
    exact h i j x y ⟨h₃.ne,by rwa [min_eq_left h₃.le,max_eq_right h₃.le,
      min_eq_left h₄.le,max_eq_right h₄.le]⟩ hi hj
  · intro h i j x y hb hi hj
    exact h _ hb.2 ((joint_order ..).mpr ⟨hi,hj⟩)

def count (W : I → Finset V) (E : Finset (Event I V)) := massAll (restrictions E) W

lemma count_insert {E : Finset (Event I V)} {e : Event I V}
    (hs : insert e E ⊆ events W) :
    count W (insert e E) = count W E -
      weight (restrictions E) (fun m : Family W => jointHit m e) := by
  unfold count massAll weight
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  have he : Clear (restrictions (insert e E)) m ↔ ¬jointHit m e ∧ Clear (restrictions E) m := by
    rw [clear_iff hs,clear_iff ((subset_insert ..).trans hs),forall_mem_insert]
  split_ifs <;> first | norm_num; done | tauto

lemma count_empty (W : I → Finset V) : count W ∅ = Fintype.card (Family W) := by
  unfold count massAll weight
  simp [clear_iff (empty_subset (events W))]

def pairRate (W : I → Finset V) (e : Event I V) :=
  1/((W e.1.1).card * ((W e.1.2).card : ℝ))

lemma step_cost {a t n ε : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hn : 4 ≤ n)
    (hε : 8 ≤ ε*n) (ep : 4*ε ≤ 1) (h : |n*t-a| ≤ 4*ε*a) :
    0 < a-t ∧ |log (a-t) - log a + 1/n| ≤ 5*ε*(1/n) := by
  have hp : 0 < n := by linarith
  have he : |n*(t/a)-1| ≤ 4*ε := by
    rw [← mul_div_assoc,div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
    exact h
  obtain ⟨h₁,h₂⟩ := log_avoidance hn (div_nonneg ht ha.le) he ep
  have pa := sub_pos.mpr ((div_lt_one ha).mp h₁)
  rw [one_sub_div ha.ne',Real.log_div pa.ne' ha.ne'] at h₂
  refine ⟨pa,h₂.trans ?_⟩
  field_simp
  linarith

theorem list_cost {ε : ℝ}
    (he : ∀ j, 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W j).card)
    (hs : ∀ j, 2*slack (Fintype.card I) 0 ≤ (W j).card)
    (ep : ε ∈ Set.Icc (0:ℝ) (1/4)) (hv : ∀ j, Even (W j).card)
    (E : Finset (Event I V)) (hE : E ⊆ events W) :
    0 < count W E ∧
      |log (count W E) - log (Fintype.card (Family W)) + ∑ e ∈ E, pairRate W e| ≤
        5*ε*∑ e ∈ E, pairRate W e := by
  induction E using Finset.induction_on with
  | empty =>
    have hn (j) : Nonempty (Matching ↥(W j)) :=
      matching_exists (by rw [Fintype.card_coe]; exact hv _)
    let : Nonempty (Family W) := ⟨fun i => Classical.choice (hn i)⟩
    rw [count_empty]
    exact ⟨by positivity,by simp⟩
  | @insert e E h ih =>
    obtain ⟨⟨i,j⟩,x,y⟩ := e
    obtain ⟨hc,hc'⟩ := ih ((subset_insert ..).trans hE)
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp (hE (mem_insert_self ..))
    have hij : i < j := (mem_filter.mp h₁).2
    have hxy : x < y := (mem_filter.mp h₂).2
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h₂).1
    have nb : ¬(restrictions E).ban i j x y := by
      intro g
      apply h
      simpa only [min_eq_left hij.le,max_eq_right hij.le,min_eq_left hxy.le,max_eq_right hxy.le]
        using g.2
    have ht := double_collision (restrictions E) he hs ⟨ep.1,by linarith [ep.2]⟩
      hij.ne hx hy hxy.ne nb
    have hsize (l) : (4:ℝ) ≤ (W l).card := by
      exact_mod_cast (show 4 ≤ (W l).card by specialize hs l; unfold slack cost at hs; omega)
    have hn : (4:ℝ) ≤ (W i).card * ((W j).card : ℝ) := by
      nlinarith [hsize i,hsize j]
    have hh : (8:ℝ) ≤ ε * ((W i).card * ((W j).card : ℝ)) := by
      rw [← mul_assoc]
      have hp : (8:ℝ) ≤ ε * (W i).card := by
        apply le_trans _ (he i)
        exact_mod_cast (show 8 ≤ 2*slack (Fintype.card I) 0 by unfold slack cost; omega)
      nlinarith [hsize j]
    have hl := step_cost hc (weight_pos _ _) hn hh (by linarith [ep.2]) ht
    rw [count_insert hE,sum_insert h,mul_add]
    refine ⟨hl.1,?_⟩
    have identity (a b c r s : ℝ) : a-b+(r+s) = (a-c+r)+(c-b+s) := by ring
    rw [identity _ _ (log (count W E))]
    exact (abs_add_le ..).trans (add_le_add hl.2 hc')

def intensity (W : I → Finset V) : ℝ :=
  ∑ p ∈ ordered (univ : Finset I), ((W p.1 ∩ W p.2).card.choose 2 : ℝ) /
    ((W p.1).card * ((W p.2).card : ℝ))

lemma sum_rate (W : I → Finset V) : ∑ e ∈ events W, pairRate W e = intensity W := by
  rw [events,sum_sigma,intensity]
  apply sum_congr rfl
  intro p _
  simp only [pairRate,sum_const,nsmul_eq_mul,ordered,card_product_filter_lt]
  ring

def DisjointFamily (m : Family W) :=
  ∀ i j x y, i ≠ j → Has m i x y → ¬ Has m j x y

theorem all_clear (m : Family W) : Clear (restrictions (events W)) m ↔ DisjointFamily m := by
  have aux {i j x y} (ne : i ≠ j) (a : Has m i x y) (b : Has m j x y) :
      (restrictions (events W)).ban i j x y := by
    have prop (l : I) (h : Has m l x y) : x ∈ W l ∧ y ∈ W l ∧ x ≠ y := by
      obtain ⟨u,rfl,rfl⟩ := h
      exact ⟨u.property,((m l).val u).property,fun h => (m l).property.2 _
        (Subtype.ext h.symm)⟩
    obtain ⟨hx,hy,hxy⟩ := prop i a
    obtain ⟨hx',hy',_⟩ := prop j b
    have h : W (min i j) ∩ W (max i j) = W i ∩ W j := by
      rcases le_total i j with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,inter_comm]
    have l {T : Type} [LinearOrder T] (u v : T) (e : u ≠ v) :
        min u v < max u v := by grind
    refine ⟨ne,mem_sigma.mpr ⟨mem_filter.mpr ⟨by simp,l i j ne⟩,
      mem_filter.mpr ⟨?_,l x y hxy⟩⟩⟩
    change (min x y,max x y) ∈ (W (min i j) ∩ W (max i j)) ×ˢ _
    rw [h]
    rcases le_total x y with h|h
    · simp [min_eq_left h,max_eq_right h,hx,hx',hy,hy']
    · simp [min_eq_right h,max_eq_left h,hx,hx',hy,hy']
  exact ⟨fun h i j x y e a b => h i j x y (aux e a b) a b,
    fun h i j x y e => h i j x y e.1⟩

def probability (W : I → Finset V) := uProb (fun m : Family W => DisjointFamily m)

lemma probability_eq (W : I → Finset V) :
    probability W = count W (events W) / Fintype.card (Family W) := by
  unfold probability uProb uExp count massAll weight
  simp only [all_clear,and_true]

/-- (5.14). With minimum support size n, ε can be taken to be (12+4s)/n,
where s is the number of supports. -/
theorem independent {ε : ℝ}
    (he : ∀ j, 2 * (slack (Fintype.card I) 0 : ℝ) ≤ ε * (W j).card)
    (ep : ε ∈ Set.Icc (0:ℝ) (1/4)) (hv : ∀ j, Even (W j).card) :
    0 < probability W ∧ |log (probability W) + intensity W| ≤ 5*ε*intensity W := by
  have hs (j) : 2*slack (Fintype.card I) 0 ≤ (W j).card := by
    have h := (he j).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [ep.2]))
    exact_mod_cast h
  obtain ⟨h,h'⟩ := list_cost he hs ep hv (events W) (Subset.rfl)
  have hn (j) : Nonempty (Matching ↥(W j)) :=
    matching_exists (by rw [Fintype.card_coe]; exact hv _)
  let : Nonempty (Family W) := ⟨fun i => Classical.choice (hn i)⟩
  rw [sum_rate] at h'
  rw [probability_eq,Real.log_div h.ne' (by positivity)]
  exact ⟨by positivity,h'⟩

/-- Quantitative form of (5.14). The switching argument also works without a
bound on the number of supports through a point. -/
theorem independent_range {n k : ℝ} (hk : 10 ≤ k) (hn : k^100 ≤ n)
    (hc : (Fintype.card I:ℝ) ≤ k^2) (hw : ∀ j, n/(2*k) ≤ (W j).card)
    (he : ∀ j, Even (W j).card) :
    0 < probability W ∧ |log (probability W) + intensity W| ≤ 40*k^7/n ∧
    40*k^7/n ≤ 40*k^5*n^(-(3:ℝ)/10) := by
  have kp : 0 < k := by linarith
  have kp' : 1 ≤ k := by linarith
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hp (i) : (0:ℝ) < (W i).card := lt_of_lt_of_le (by positivity) (hw i)
  have b : 128*k^3 ≤ n := by
    apply le_trans _ hn
    rw [show (100:ℕ) = 97+3 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [pow_le_pow_right₀ kp' (show 3 ≤ 97 by decide),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hk 3]
  let ε := 32*k^3/n
  have ep : ε ∈ Set.Icc (0:ℝ) (1/4) := by
    unfold ε
    refine ⟨by positivity,?_⟩
    field_simp
    linarith
  have a (i) : 2*(slack (Fintype.card I) 0:ℝ) ≤ ε*(W i).card := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hw i) ep.1)
    rw [show ε*(n/(2*k)) = 16*k^2 by unfold ε; field_simp; ring]
    unfold slack cost
    push_cast
    nlinarith
  obtain ⟨p,q⟩ := independent a ep he
  have g : intensity W ≤ k^4/4 := by
    unfold intensity
    calc
      _ ≤ ∑ _ ∈ ordered (univ : Finset I), (1:ℝ)/2 := by
        apply sum_le_sum
        rintro ⟨i,j⟩ _
        have u : ((W i ∩ W j).card:ℝ) ≤ (W i).card := by exact_mod_cast card_le_card inter_subset_left
        have v : ((W i ∩ W j).card:ℝ) ≤ (W j).card := by exact_mod_cast card_le_card inter_subset_right
        dsimp only
        rw [Nat.cast_choose_two,div_le_iff₀ (mul_pos (hp i) (hp j))]
        nlinarith [mul_le_mul u v (Nat.cast_nonneg _) (hp i).le,Nat.cast_nonneg (α := ℝ) (W i ∩ W j).card]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,ordered,card_product_filter_lt,card_univ,Nat.cast_choose_two]
        nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  refine ⟨p,q.trans ((mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) ep.1)).trans_eq ?_),?_⟩
  · unfold ε
    ring
  · have h1 : 1 ≤ n := (one_le_pow₀ kp').trans hn
    have t : k^2 ≤ n^((7:ℝ)/10) := by
      apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity)
      rw [← rpow_mul_natCast np.le,show (7:ℝ)/10*↑(10:ℕ) = ↑(7:ℕ) by norm_num,rpow_natCast,
        ← pow_mul]
      exact ((pow_le_pow_right₀ kp' (by decide : 2*10 ≤ 100)).trans hn).trans
        (le_self_pow₀ h1 (by decide))
    rw [div_le_iff₀ np,mul_assoc,← Real.rpow_add_one np.ne',
      show -(3:ℝ)/10+1 = 7/10 by norm_num]
    nlinarith only [mul_le_mul_of_nonneg_left t (pow_nonneg kp.le 5)]

end Lists

section Transport
open Palette
variable {I V J : Type} {K : V → Finset I}

def LocallyInjective (f : Stub K → J) := ∀ v : V, Function.Injective (fun i : K v => f ⟨v,i⟩)
def NoRepeat (m : Matching (Stub K)) :=
  ∀ x y, x.1 = y.1 → (m.val x).1 = (m.val y).1 → x = y

lemma simple_iff (m : Matching (Stub K)) : Simple m ↔ NoRepeat m := by
  constructor
  · rintro ⟨g,E,rfl⟩ ⟨v,i⟩ ⟨w,j⟩ he h
    change v = w at he
    subst w
    exact congrArg (Sigma.mk v) ((E v).injective (Subtype.ext h))
  · intro h
    let G : SimpleGraph V := {
      Adj := fun v w => ∃ x : Stub K, x.1 = v ∧ (m.val x).1 = w
      symm := ⟨by
        rintro _ _ ⟨x,rfl,rfl⟩
        exact ⟨m.val x,rfl,congrArg Sigma.fst (m.property.1 _)⟩⟩
      loopless := ⟨by
        rintro _ ⟨x,rfl,e⟩
        exact m.property.2 x (h _ _ e ((congrArg Sigma.fst (m.property.1 _)).trans e.symm))⟩ }
    let E : Ports K G := fun v => Equiv.ofBijective
      (fun i => ⟨(m.val ⟨v,i⟩).1,⟨v,i⟩,rfl,rfl⟩) (by
        constructor
        · intro i j e
          have he := h ⟨v,i⟩ ⟨v,j⟩ rfl (congrArg Subtype.val e)
          exact eq_of_heq (Sigma.mk.inj he).2
        · rintro ⟨_,⟨w,i⟩,he,rfl⟩
          change w = v at he
          subst w
          exact ⟨i,rfl⟩)
    have deg (v) : Nat.card (G.neighborSet v) = (K v).card := by
      rw [Nat.card_congr (E v).symm,Nat.card_eq_fintype_card,Fintype.card_coe]
    refine ⟨⟨G,deg⟩,E,Subtype.ext (funext fun x => ?_)⟩
    let w := m.val x
    have h' : (E w.1 w.2).val = x.1 := congrArg Sigma.fst (m.property.1 x)
    change (⟨w.1,(E w.1).symm _⟩ : Stub K) = w
    exact congrArg (Sigma.mk w.1) ((E w.1).symm_apply_eq.mpr (Subtype.ext h'.symm))

def transport {A B : Type} (e : A ≃ B) (m : Matching A) : Matching B :=
  ⟨fun b => e (m.val (e.symm b)),fun b => by simp [m.property.1 _],
    fun b h => m.property.2 (e.symm b) (by simpa using congrArg e.symm h)⟩

def transportEquiv {A B : Type} (e : A ≃ B) : Matching A ≃ Matching B where
  toFun := transport e
  invFun := transport e.symm
  left_inv := by intro m; ext; simp [transport]
  right_inv := by intro m; ext; simp [transport]

variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def covered (f : Stub K → J) (j : J) :=
  univ.filter fun v => ∃ i : K v, f ⟨v,i⟩ = j

def byVertex {f : Stub K → J} (hf : LocallyInjective f) (j : J) :
    {x // f x = j} ≃ ↥(covered f j) :=
  Equiv.ofBijective (fun x => ⟨x.val.1,mem_filter.mpr ⟨mem_univ _,x.val.2,x.property⟩⟩) (by
    constructor
    · rintro ⟨⟨v,i⟩,hi⟩ ⟨⟨w,k⟩,hk⟩ he
      have e : v = w := congrArg Subtype.val he
      subst w
      have h : i = k := hf v (hi.trans hk.symm)
      subst k
      rfl
    · rintro ⟨v,hv⟩
      obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
      exact ⟨⟨⟨v,i⟩,hi⟩,rfl⟩)

def familyEquiv {f : Stub K → J} (hf : LocallyInjective f) :
    {m : Matching (Stub K) // Preserves f m} ≃ Family (covered f) :=
  (Equiv.ofBijective (separate f) (separate_bijective f)).trans
    (Equiv.piCongrRight fun j => transportEquiv (byVertex hf j))

variable {f : Stub K → J}

omit [DecidableEq V] [Fintype J] in
lemma family_has (hf : LocallyInjective f) (m : {m : Matching (Stub K) // Preserves f m})
    (j : J) (v w : V) :
    Has (familyEquiv hf m) j v w ↔
      ∃ x : Stub K, f x = j ∧ x.1 = v ∧ (m.val.val x).1 = w := by
  have e (u : covered f j) :
      (((familyEquiv hf m) j).val u).val = (m.val.val ((byVertex hf j).symm u).val).1 := rfl
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨_,((byVertex hf j).symm u).property,
      congrArg Subtype.val ((byVertex hf j).apply_symm_apply _),(e u).symm⟩
  · rintro ⟨x,rfl,rfl,rfl⟩
    refine ⟨byVertex hf (f x) ⟨x,rfl⟩,rfl,?_⟩
    rw [e,Equiv.symm_apply_apply]

omit [DecidableEq V] [Fintype J] in
lemma family_simple (hf : LocallyInjective f)
    (m : {m : Matching (Stub K) // Preserves f m}) :
    Simple m.val ↔ DisjointFamily (familyEquiv hf m) := by
  rw [simple_iff]
  constructor
  · intro h i j v w ne a b
    obtain ⟨x,rfl,rfl,rfl⟩ := (family_has hf m _ _ _).mp a
    obtain ⟨y,rfl,hv,hw⟩ := (family_has hf m _ _ _).mp b
    exact ne (congrArg f (h y x hv hw).symm)
  · rintro h ⟨v,i⟩ ⟨w,j⟩ hv hw
    change v = w at hv
    subst w
    by_cases ne : f ⟨v,i⟩ = f ⟨v,j⟩
    · exact congrArg (Sigma.mk v) (hf v ne)
    exact False.elim (h _ _ v (m.val.val ⟨v,j⟩).1 ne
      ((family_has hf m _ _ _).mpr ⟨⟨v,i⟩,rfl,rfl,hw⟩)
      ((family_has hf m _ _ _).mpr ⟨⟨v,j⟩,rfl,rfl,rfl⟩))

end Transport

section Probabilities
open Palette
variable {I V J : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]
  {K : V → Finset I}

lemma prob_as_card {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    uProb P = (Nat.card {x // P x} : ℝ) / Nat.card Ω := by
  rw [prob_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem probability_transport {f : Stub K → J} (hf : LocallyInjective f) :
    (Nat.card {m : {m : Matching (Stub K) // Preserves f m} // Simple m.val} : ℝ) /
      Nat.card {m : Matching (Stub K) // Preserves f m} = probability (covered f) := by
  rw [← prob_as_card (fun m : {m : Matching (Stub K) // Preserves f m} => Simple m.val)]
  rw [probability,uProb,uProb,uExp,uExp,Fintype.card_congr (familyEquiv hf)]
  congr 1
  apply Fintype.sum_equiv (familyEquiv hf)
  intro m
  simp only [family_simple hf]

theorem probability_one (K : V → Finset J) :
    P₁ K = probability (support K) := by
  have e : covered (label (K := K)) = support K := by
    funext i
    ext v
    rw [covered,support,mem_filter,mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun ⟨j,hj⟩ => (show j.val = i from hj) ▸ j.property,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  have h : LocallyInjective (label (K := K)) := fun _ _ _ => Subtype.ext
  have p := probability_transport h
  exact p.trans (congrArg probability e)

theorem p₁_independent {K : V → Finset J} {C L : ℕ} (hc : Class K L C)
    (hs : 8*slack (Fintype.card J) 0 ≤ L) :
    0 < P₁ K ∧ |log (P₁ K) + intensity (support K)| ≤
      5*(2*(slack (Fintype.card J) 0 : ℝ)/L)*intensity (support K) := by
  rw [probability_one]
  have hp : (0:ℝ) < L := by
    exact_mod_cast (show 0 < L by unfold slack cost at hs; omega)
  apply independent
  · intro j
    rw [hc.uniform,div_mul_cancel₀ _ hp.ne']
  · refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hp]
    linarith [show 8*(slack (Fintype.card J) 0 : ℝ) ≤ L by exact_mod_cast hs]
  · intro j
    rw [hc.uniform]
    exact hc.even

lemma support_intensity {K : V → Finset J} {C L : ℕ} (hc : Class K L C) (hp : 0 < L) :
    let k := (Fintype.card J : ℝ)
    intensity (support K) ≤ k*(k-1)/4 ∧
    k*(k-1)/4 - intensity (support K) ≤
      ((Fintype.card J).choose 2 : ℝ) * (((C:ℝ)*k+1)/L) := by
  let k := (Fintype.card J : ℝ)
  let s := ordered (univ : Finset J)
  have cs : (s.card:ℝ) = (Fintype.card J).choose 2 := by rw [show s.card = _ from
    card_product_filter_lt (s := (univ : Finset J)),card_univ]
  have sum : ∑ _ ∈ s, (1:ℝ)/2 = k*(k-1)/4 := by
    rw [sum_const,nsmul_eq_mul,cs,Nat.cast_choose_two]
    unfold k
    ring
  have hl : (0:ℝ) < L := by positivity
  have pair (i j : J) :
      let r := ((support K i ∩ support K j).card.choose 2 : ℝ) / ((L:ℝ)*L)
      r ≤ 1/2 ∧ 1/2-r ≤ ((C:ℝ)*k+1)/L := by
    let t := (support K i ∩ support K j).card
    have le : t ≤ L := (card_le_card inter_subset_left).trans_eq (hc.uniform i)
    have hh : L ≤ t + C * Fintype.card J := by
      have hi := card_union_add_card_inter (support K i) (support K j)
      rw [hc.uniform,hc.uniform] at hi
      have hu := card_le_univ (support K i ∪ support K j)
      have hd := hc.deficit
      unfold t
      omega
    have a : (t:ℝ) ≤ L := by exact_mod_cast le
    have b : (L:ℝ) ≤ t+C*k := by unfold k; exact_mod_cast hh
    have c := Nat.cast_nonneg (α := ℝ) t
    dsimp only
    rw [Nat.cast_choose_two]
    change (t:ℝ)*(t-1)/2 / _ ≤ _ ∧ 1/2 - (t:ℝ)*(t-1)/2 / _ ≤ _
    constructor <;> field_simp
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right b hl.le,sq_nonneg ((L:ℝ)-t)]
  dsimp only
  unfold intensity
  simp_rw [hc.uniform]
  rw [← show ∑ _ ∈ s, (1:ℝ)/2 = Fintype.card J*((Fintype.card J:ℝ)-1)/4 from sum]
  refine ⟨sum_le_sum (fun i _ => (pair i.1 i.2).1),?_⟩
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun i _ => (pair i.1 i.2).2)).trans_eq
  rw [sum_const,nsmul_eq_mul,← cs]

theorem p₁_estimate {K : V → Finset J} {C L : ℕ} (hc : Class K L C)
    (hs : 8*slack (Fintype.card J) 0 ≤ L) :
    let k := (Fintype.card J:ℝ)
    0 < P₁ K ∧ |log (P₁ K) + k*(k-1)/4| ≤
      5*(2*(slack (Fintype.card J) 0 : ℝ)/L)*(k*(k-1)/4)
        + ((Fintype.card J).choose 2 : ℝ) * (((C:ℝ)*k+1)/L) := by
  obtain ⟨hp,ht⟩ := p₁_independent hc hs
  obtain ⟨a,b⟩ := support_intensity hc (by unfold slack cost at hs; omega)
  refine ⟨hp,?_⟩
  have e := ht.trans (mul_le_mul_of_nonneg_left a (by positivity))
  obtain ⟨el,eu⟩ := abs_le.mp e
  rw [abs_le]
  constructor <;> linarith

end Probabilities

section TwoPairs
open Palette

def after (x y : X) : Ban (Rest x y) (d+2*b) b where
  forbid := fun u => univ.filter fun v => v.val ∈ D.forbid u.val ∨ D.clash u.val v.val x y
  block := fun u => univ.filter fun v => v.val ∈ D.block u.val
  clash := fun a c u v => D.clash a.val c.val u.val v.val
  deg := by
    intro u
    apply le_trans (b := (D.forbid u.val ∪ (D.block x ∪ D.block y)).card)
    · apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro v hv
      rcases (mem_filter.mp hv).2 with h|h
      · exact mem_union_left _ h
      apply mem_union_right
      rcases D.parallel (D.exchange h) with g|g
      · exact mem_union_right _ g.2
      · exact mem_union_left _ g.1
    · apply (card_union_le _ _).trans
      rw [two_mul]
      exact Nat.add_le_add (D.deg _) ((card_union_le _ _).trans (Nat.add_le_add (D.size x) (D.size y)))
  size := by
    intro u
    apply le_trans _ (D.size u.val)
    exact card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      Subtype.val_injective.injOn
  loops := fun _ _ hv => mem_filter.mpr ⟨mem_univ _,Or.inl (D.loops _ (mem_filter.mp hv).2)⟩
  fsymm := fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.imp
    (fun g => D.fsymm g) (fun g => D.flip g)⟩
  bsymm := fun h => mem_filter.mpr ⟨mem_univ _,D.bsymm (mem_filter.mp h).2⟩
  flip := fun h => D.flip h
  exchange := fun h => D.exchange h
  distinct := D.distinct
  parallel := by
    intro a c u v h
    simp only [mem_filter,mem_univ,true_and]
    exact D.parallel h

lemma allowed_after {x y : X} (f : y ∉ D.forbid x) (m : Fixed x y) :
    Allowed D m.val ↔ Allowed (after D x y) (Palette.restrict x y m) := by
  have e := m.property
  have g : m.val.val y = x := (congrArg m.val.val e.symm).trans (m.val.property.1 _)
  constructor
  · intro h
    refine ⟨?_,fun a c => h.2 a.val c.val⟩
    intro u hu
    rcases (mem_filter.mp hu).2 with hu|hu
    · exact h.1 u.val hu
    · exact h.2 u.val x (by rw [e]; exact hu)
  · intro h
    have t (u : Rest x y) :
        m.val.val u.val ∉ D.forbid u.val ∧ ¬D.clash u.val (m.val.val u.val) x y := by
      have a := h.1 u
      rw [after,mem_filter,and_iff_right (mem_univ _),not_or] at a
      exact a
    have clear (u : X) : ¬D.clash u (m.val.val u) x y := by
      by_cases hx : u = x
      · rw [hx,e]; exact D.distinct
      by_cases hy : u = y
      · rw [hy,g]; exact fun a => D.distinct (D.flip a)
      exact (t ⟨u,hx,hy⟩).2
    constructor
    · intro u
      by_cases hx : u = x
      · rwa [hx,e]
      by_cases hy : u = y
      · rw [hy,g]; exact fun a => f (D.fsymm a)
      exact (t ⟨u,hx,hy⟩).1
    · intro u v
      by_cases ux : u = x
      · rw [ux,e]; exact fun a => clear v (D.exchange a)
      by_cases uy : u = y
      · rw [uy,g]; exact fun a => clear v (D.exchange (D.flip a))
      by_cases vx : v = x
      · rw [vx,e]; exact clear u
      by_cases vy : v = y
      · rw [vy,g]; exact fun a => clear u (flip_right D a)
      exact h.2 ⟨u,ux,uy⟩ ⟨v,vx,vy⟩

def conditioned {x y : X} (hne : y ≠ x) (f : y ∉ D.forbid x) :
    ↥(fiber (pool D) x y) ≃ ↥(pool (after D x y)) :=
  let e : ↥(fiber (pool D) x y) ≃ {m : Fixed x y // Allowed D m.val} := {
    toFun := fun p => ⟨⟨p.val,(mem_filter.mp p.property).2⟩,
      (mem_filter.mp (mem_filter.mp p.property).1).2⟩
    invFun := fun p => ⟨p.val.val,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,p.property⟩,p.val.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  e.trans ((Equiv.ofBijective _ (restrict_bijective x y hne)).subtypeEquiv (fun m => by
    rw [pool,mem_filter,and_iff_right (mem_univ _)]
    exact allowed_after D f m))

lemma after_count {x y : X} (hne : y ≠ x) (f : y ∉ D.forbid x) (u v : Rest x y) :
    (fiber (fiber (pool D) x y) u.val v.val).card =
      (fiber (pool (after D x y)) u v).card := by
  let e := conditioned D hne f
  have h (m : ↥(fiber (pool D) x y)) :
      m.val.val u.val = v.val ↔ (e m).val.val u = v := by
    exact ⟨fun g => Subtype.ext g,fun g => congrArg Subtype.val g⟩
  have sub {Y : Type} [DecidableEq Y] (A : Finset (Matching Y)) (a c : Y) :
      (fiber A a c).card = Fintype.card {m : A // m.val.val a = c} := by
    rw [Fintype.card_subtype,univ_eq_attach,
      filter_attach (fun m : Matching Y => m.val a = c),card_map,card_attach]
    rfl
  rw [sub,sub]
  exact Fintype.card_congr (e.subtypeEquiv h)

lemma after_chance {x y : X} (hne : y ≠ x) (f : y ∉ D.forbid x) (u v : Rest x y) :
    chance (fiber (pool D) x y) u.val v.val = chance (pool (after D x y)) u v := by
  have he := Fintype.card_congr (conditioned D hne f)
  simp only [Fintype.card_coe] at he
  rw [chance,chance,after_count D hne f,he]

def allowance (d b : ℕ) := 32*(slack (d+2*b) b + 1)

lemma product_cost {p q k s : ℝ} (hs : 0 ≤ s) (hk : 32*(s+1) ≤ k)
    (h : |k*p-1| ≤ 2*s/k) (g : |(k-2)*q-1| ≤ 2*s/(k-2)) :
    |k^2*(p*q)-1| ≤ 32*(s+1)/k := by
  have hp : 0 < k := by linarith
  have hl : 0 < k-2 := by linarith
  have u : |k*p| ≤ 2 := by
    have e := h.trans (show 2*s/k ≤ 1 by rw [div_le_iff₀ hp]; linarith)
    linarith [abs_sub_abs_le_abs_sub (k*p) 1,abs_one (α := ℝ)]
  have v : |q| ≤ 4/k := by
    have e := g.trans (show 2*s/(k-2) ≤ 1 by rw [div_le_iff₀ hl]; linarith)
    have a := abs_sub_abs_le_abs_sub ((k-2)*q) 1
    rw [abs_mul,abs_one,abs_of_pos hl] at a
    rw [le_div_iff₀ hp]
    nlinarith [abs_nonneg q]
  have w : |k*q-1| ≤ (4*s+8)/k := by
    rw [show k*q-1 = ((k-2)*q-1)+2*q by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have e : 2*s/(k-2) ≤ 4*s/k := by field_simp; nlinarith
    apply (add_le_add (g.trans e) (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))).trans
    exact le_of_eq (by ring)
  rw [show k^2*(p*q)-1 = k*p*(k*q-1)+(k*p-1) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul u w (abs_nonneg _) (by norm_num)) h).trans
  field_simp
  linarith

theorem two_pairs {x y : X} (hne : y ≠ x) (f : y ∉ D.forbid x) (u v : Rest x y)
    (ne : u ≠ v) (f' : v.val ∉ D.forbid u.val) (hc : ¬D.clash u.val v.val x y)
    (hs : (pool D).Nonempty) (hk : allowance d b ≤ Fintype.card X) :
    |(Fintype.card X:ℝ)^2 *
      (((fiber (fiber (pool D) x y) u.val v.val).card:ℝ)/(pool D).card) - 1| ≤
        (allowance d b:ℝ)/Fintype.card X := by
  let k := Fintype.card X
  let s := slack (d+2*b) b
  have h : 32*(s+1) ≤ k := hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h' : 32*((s:ℝ)+1) ≤ k := by exact_mod_cast h
  have sc : slack d b ≤ s := by unfold s slack cost; omega
  have g := pairing_pool D hs hne.symm f (by change 2*slack d b ≤ k; omega)
  have gp : |(k:ℝ)*chance (pool D) x y-1| ≤ 2*(s:ℝ)/k := by
    apply g.trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 sc) hk'.le
  have hn : (fiber (pool D) x y).Nonempty := by
    by_contra hn
    have e := not_nonempty_iff_eq_empty.mp hn
    rw [chance,e,card_empty,Nat.cast_zero,zero_div,mul_zero,zero_sub,abs_neg,abs_one,
      le_div_iff₀ hk'] at gp
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hn' : (pool (after D x y)).Nonempty := by
    have e := Fintype.card_congr (conditioned D hne f)
    simp only [Fintype.card_coe] at e
    exact card_pos.mp (e ▸ card_pos.mpr hn)
  have he : Fintype.card (Rest x y) = k - 2 := by
    have eq : Rest x y ≃ ↥(({x,y} : Finset X)ᶜ) :=
      Equiv.subtypeEquiv (Equiv.refl _) (by simp)
    rw [Fintype.card_congr eq,Fintype.card_coe,card_compl,card_pair hne.symm]
  have hu : v ∉ (after D x y).forbid u := by
    exact fun e => ((mem_filter.mp e).2).elim f' hc
  have t := pairing_pool (after D x y) hn' ne hu (by rw [he]; change 2*s ≤ _; omega)
  rw [he,Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat,← after_chance D hne f] at t
  have hh := product_cost (Nat.cast_nonneg s) h' gp t
  have e : chance (pool D) x y * chance (fiber (pool D) x y) u.val v.val =
      ((fiber (fiber (pool D) x y) u.val v.val).card:ℝ)/(pool D).card := by
    unfold chance
    have hp : (0:ℝ) < (fiber (pool D) x y).card := by exact_mod_cast card_pos.mpr hn
    rw [div_mul_div_comm,mul_comm, mul_div_mul_right _ _ hp.ne']
  rw [e] at hh
  simpa only [allowance,s,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hh

end TwoPairs

section Bins
open Palette
variable {U V : Type} [Fintype U] [LinearOrder U] [Fintype V] [LinearOrder V]
  (p : U → V)

def bin (v : V) := univ.filter fun u => p u = v
def loops := univ.biUnion fun v => ordered (bin p v)

omit [Fintype V] [LinearOrder U] in
lemma bin_mem (v : V) (x : U) : x ∈ bin p v ↔ p x = v := by simp [bin]

lemma loops_mem (x y : U) : (x,y) ∈ loops p ↔ p x = p y ∧ x < y := by
  simp [loops,ordered,bin,eq_comm]

def loopSum := ∑ v, (bin p v).card.choose 2

lemma loops_card : (loops p).card = loopSum p := by
  rw [loops,card_biUnion]
  · exact sum_congr rfl fun _ _ => card_product_filter_lt
  intro v _ w _ ne
  apply disjoint_left.mpr
  intro a hv hw
  have h := (bin_mem p v _).mp (mem_product.mp (mem_filter.mp hv).1).1
  exact ne (h.symm.trans ((bin_mem p w _).mp (mem_product.mp (mem_filter.mp hw).1).1))

abbrev ChoicePair (U V : Type) := Σ _ : V × V, (U × U) × (U × U)
def choices : Finset (ChoicePair U V) :=
  (ordered univ).sigma fun a => ordered (bin p a.1) ×ˢ (bin p a.2).offDiag

def encodePair (e : ChoicePair U V) : Sym2 (Sym2 U) :=
  s(s(e.2.1.1,e.2.2.1),s(e.2.1.2,e.2.2.2))

def doubles := (choices p).image encodePair

lemma choice_iff (i j : V) (x u y v : U) :
    (⟨(i,j),(x,u),y,v⟩ : ChoicePair U V) ∈ choices p ↔
      i < j ∧ p x = i ∧ p u = i ∧ x < u ∧ p y = j ∧ p v = j ∧ y ≠ v := by
  simp [choices,ordered,bin,and_assoc]

lemma double_mem (x y u v : U) :
    s(s(x,y),s(u,v)) ∈ doubles p ↔ p x ≠ p y ∧ x ≠ u ∧ y ≠ v ∧ p x = p u ∧ p y = p v ∨
      p x ≠ p y ∧ x ≠ v ∧ y ≠ u ∧ p x = p v ∧ p y = p u := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,j⟩,⟨a,c⟩,z,t⟩,he,hc⟩ := mem_image.mp h
    rw [choice_iff] at he
    simp only [encodePair,Sym2.eq_iff] at hc
    grind
  · have aux (a z c t : U) (lt : p a < p z) (e : a ≠ c) (g : z ≠ t)
        (h : p a = p c) (k : p z = p t) : s(s(a,z),s(c,t)) ∈ doubles p := by
      rcases e.lt_or_gt with l|l
      · exact mem_image.mpr ⟨⟨(p a,p z),(a,c),z,t⟩,(choice_iff ..).mpr
          ⟨lt,rfl,h.symm,l,rfl,k.symm,g⟩,rfl⟩
      · exact mem_image.mpr ⟨⟨(p a,p z),(c,a),t,z⟩,(choice_iff ..).mpr
          ⟨lt,h.symm,rfl,l,k.symm,rfl,g.symm⟩,Sym2.eq_swap⟩
    rintro (⟨ne,e,g,h,k⟩|⟨ne,e,g,h,k⟩)
    · rcases ne.lt_or_gt with l|l
      · exact aux _ _ _ _ l e g h k
      · rw [Sym2.eq_swap (a := x),Sym2.eq_swap (a := u)]
        exact aux _ _ _ _ l g e k h
    · rcases ne.lt_or_gt with l|l
      · rw [Sym2.eq_swap (a := u)]
        exact aux _ _ _ _ l e g h k
      · rw [Sym2.eq_swap (a := x)]
        exact aux _ _ _ _ l g e k h

lemma doubles_card : (doubles p).card = ∑ a ∈ ordered (univ : Finset V),
    (bin p a.1).card.choose 2 * ((bin p a.2).card * ((bin p a.2).card - 1)) := by
  have inj : Set.InjOn encodePair (choices p : Set (ChoicePair U V)) := by
    rintro ⟨⟨i,j⟩,⟨x,u⟩,y,v⟩ ha ⟨⟨l,k⟩,⟨a,c⟩,z,t⟩ hb he
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := (choice_iff p ..).mp ha
    obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩ := (choice_iff p ..).mp hb
    simp only [encodePair,Sym2.eq_iff] at he
    grind
  rw [doubles,card_image_of_injOn inj,choices,card_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [card_product,ordered,card_product_filter_lt,offDiag_card,Nat.mul_sub_one]

variable {p} {k : ℕ} {E : Finset (Sym2 (Sym2 U))}

def binBan (hd : ∀ v, (bin p v).card ≤ k) (hE : E ⊆ doubles p) : Ban U k k where
  forbid := fun x => bin p (p x)
  block := fun x => bin p (p x)
  clash := fun x y u v => s(s(x,y),s(u,v)) ∈ E
  deg := fun _ => hd _
  size := fun _ => hd _
  loops := fun _ => Subset.rfl
  fsymm := by simp [bin_mem,eq_comm]
  bsymm := by simp [bin_mem,eq_comm]
  flip := by intro x y u v h; rwa [Sym2.eq_swap (a := y)]
  exchange := by intro x y u v h; rwa [Sym2.eq_swap (a := s(u,v))]
  parallel := by
    intro x y u v h
    have e := (double_mem p ..).mp (hE h)
    simp only [bin_mem]
    grind
  distinct := by
    intro x y h
    have g := (double_mem p ..).mp (hE h)
    grind

omit [LinearOrder U] [Fintype U] [Fintype V] [LinearOrder V] in
lemma matching_eq {m : Matching U} {x y u : U} (h : s(x,y) = s(u,m.val u)) :
    m.val x = y := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,e⟩|⟨e,rfl⟩
  · exact e.symm
  · rw [e,m.property.1]

def distinctBins (p : U → V) (m : Matching U) :=
  ∀ x u, p x = p u → p (m.val x) = p (m.val u) → x = u

lemma bin_simple (hd : ∀ v, (bin p v).card ≤ k) (m : Matching U) :
    m ∈ pool (binBan hd (Subset.rfl : doubles p ⊆ doubles p)) ↔ distinctBins p m := by
  rw [pool,mem_filter,and_iff_right (mem_univ _)]
  simp only [Allowed,binBan,bin_mem,double_mem]
  constructor
  · rintro ⟨a,b⟩ x u h g
    by_contra ne
    exact b x u (.inl ⟨Ne.symm (a x),ne,m.property.1.injective.ne ne,h,g⟩)
  · intro h
    have n (x) : p (m.val x) ≠ p x := fun e =>
      m.property.2 x (h _ _ e (by rw [m.property.1,e]))
    refine ⟨n,fun x u g => ?_⟩
    rcases g with g|g
    · exact g.2.1 (h _ _ g.2.2.2.1 g.2.2.2.2)
    · exact g.2.1 (h _ _ g.2.2.2.1 (by rw [m.property.1]; exact g.2.2.2.2))

def binPool (p : U → V) (E : Finset (Sym2 (Sym2 U))) :=
  (univ : Finset (Matching U)).filter fun m =>
    (∀ x, p (m.val x) ≠ p x) ∧ ∀ x u, s(s(x,m.val x),s(u,m.val u)) ∉ E

lemma bin_pool (hd : ∀ v, (bin p v).card ≤ k) (hE : E ⊆ doubles p) :
    binPool p E = pool (binBan hd hE) := by
  ext m
  rw [binPool,pool,mem_filter,mem_filter]
  simp only [Allowed,binBan,bin_mem]

omit [Fintype V] in
lemma bin_insert (E : Finset (Sym2 (Sym2 U))) (x y u v : U) :
    binPool p (insert s(s(x,y),s(u,v)) E) =
      (binPool p E).filter fun m => ¬(m.val x = y ∧ m.val u = v) := by
  ext m
  simp only [binPool,mem_filter,mem_univ,true_and,mem_insert,not_or]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨⟨h,fun a c => (g a c).2⟩,?_⟩
    rintro ⟨rfl,rfl⟩
    exact (g x u).1 rfl
  · rintro ⟨⟨h,g⟩,ne⟩
    refine ⟨h,fun a c => ⟨?_,g a c⟩⟩
    intro e
    rcases Sym2.eq_iff.mp e.symm with ⟨f,t⟩|⟨f,t⟩
    · exact ne ⟨matching_eq f,matching_eq t⟩
    · exact ne ⟨matching_eq f,matching_eq t⟩

lemma bin_empty (p : U → V) : binPool p ∅ = avoid (loops p) := by
  ext m
  simp only [binPool,avoid,mem_filter,mem_univ,true_and,notMem_empty,not_false_eq_true,
    implies_true,and_true]
  constructor
  · rintro h ⟨x,y⟩ he
    have e := ((loops_mem p x y).mp he).1
    exact fun g => h x ((congrArg p g).trans e.symm)
  · intro h x g
    rcases (m.property.2 x).lt_or_gt with l|l
    · exact h (m.val x,x) ((loops_mem p ..).mpr ⟨g,l⟩) (m.property.1 x)
    · exact h (x,m.val x) ((loops_mem p ..).mpr ⟨g.symm,l⟩) rfl

def binError (k n : ℕ) := (8 + (allowance k k : ℝ))/(n:ℝ)^2 / n

lemma bin_step (hd : ∀ v, (bin p v).card ≤ k) (hk : allowance k k ≤ Fintype.card U)
    {e : Sym2 (Sym2 U)} (hE : insert e E ⊆ doubles p) (he : e ∉ E)
    (h : (binPool p E).Nonempty) :
    (binPool p (insert e E)).Nonempty ∧
      |log ((binPool p (insert e E)).card:ℝ) - log ((binPool p E).card:ℝ) +
        1/(Fintype.card U:ℝ)^2| ≤ binError k (Fintype.card U) := by
  have g := hE (mem_insert_self ..)
  obtain ⟨⟨⟨i,j⟩,⟨x,u⟩,y,v⟩,hc,rfl⟩ := mem_image.mp g
  obtain ⟨ij,px,pu,xu,py,pv,yv⟩ := (choice_iff ..).mp hc
  simp only [encodePair] at *
  let a : Rest x y := ⟨u,xu.ne.symm,fun hu => ij.ne (pu.symm.trans ((congrArg p hu).trans py))⟩
  let c : Rest x y := ⟨v,fun hv => ij.ne (px.symm.trans ((congrArg p hv.symm).trans pv)),yv.symm⟩
  have sub := (subset_insert s(s(x,y),s(u,v)) E).trans hE
  let D := binBan hd sub
  have e₀ : binPool p E = pool D := bin_pool hd sub
  have hxy : y ≠ x := by grind
  have f : y ∉ D.forbid x := by simp [D,binBan,bin_mem,px,py,ij.ne.symm]
  have f' : c.val ∉ D.forbid a.val := by simp [D,binBan,bin_mem,a,c,pu,pv,ij.ne.symm]
  have ne : a ≠ c := by
    intro e
    have eu : u = v := congrArg Subtype.val e
    grind
  have nc : ¬D.clash a.val c.val x y := fun g =>
    he ((Sym2.eq_swap (a := s(u,v)) (b := s(x,y))) ▸
      (show s(s(u,v),s(x,y)) ∈ E from g))
  have t := two_pairs D hxy f a c ne f' nc (e₀ ▸ h) hk
  let S := binPool p E
  let z := ((S.filter fun m => m.val x = y ∧ m.val u = v).card : ℝ)
  have ez : ((fiber (fiber (pool D) x y) a.val c.val).card : ℝ) = z := by
    simp only [← e₀,fiber,filter_filter,z,S,a,c]
  rw [ez,← e₀] at t
  have hs : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  have hn : (4:ℝ) ≤ Fintype.card U := by
    exact_mod_cast (show 4 ≤ Fintype.card U by unfold allowance at hk; omega)
  have hp : (0:ℝ) < Fintype.card U := by linarith
  obtain ⟨hl,hu⟩ := log_avoidance (by nlinarith : (4:ℝ) ≤ (Fintype.card U:ℝ)^2)
    (div_nonneg (show 0 ≤ z by unfold z; positivity) hs.le) t
    ((div_le_one hp).mpr (by exact_mod_cast hk))
  rw [bin_insert]
  have e : (((S.filter fun m => ¬(m.val x = y ∧ m.val u = v)).card : ℝ)) = S.card-z := by
    rw [eq_sub_iff_add_eq,add_comm]
    unfold z
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun m => m.val x = y ∧ m.val u = v)
  have hpos := sub_pos.mpr ((div_lt_one hs).mp hl)
  refine ⟨card_pos.mp ?_,?_⟩
  · exact_mod_cast (e.symm ▸ hpos : (0:ℝ) < (S.filter fun m => ¬(m.val x = y ∧ m.val u = v)).card)
  rw [e]
  rw [one_sub_div hs.ne',Real.log_div hpos.ne' hs.ne'] at hu
  apply hu.trans
  unfold binError
  field_simp
  nlinarith

theorem bin_log (hd : ∀ v, (bin p v).card ≤ k) (hk : allowance k k ≤ Fintype.card U)
    (hv : Even (Fintype.card U)) (hE : E ⊆ doubles p) :
    (binPool p E).Nonempty ∧
      |log ((binPool p E).card / (Fintype.card (Matching U):ℝ)) +
        (loopSum p:ℝ)/Fintype.card U + E.card/(Fintype.card U:ℝ)^2| ≤
        loopSum p * logCost (Fintype.card U) k + E.card * binError k (Fintype.card U) := by
  induction E using Finset.induction_on with
  | empty =>
    have h : ∀ z ∈ loops p, z.swap ∉ loops p := by
      rintro ⟨x,y⟩ he
      exact fun g => ((loops_mem p x y).mp he).2.not_gt ((loops_mem p y x).mp g).2
    have g (x) : (nbr (loops p) x).card ≤ k := by
      apply le_trans _ (hd (p x))
      apply card_le_card
      intro y hy
      simp only [nbr,mem_filter,loops_mem] at hy
      rw [bin_mem]
      exact hy.2.elim (fun t => t.1.symm) (fun t => t.1)
    have u : 2*slack k 0 ≤ Fintype.card U := by
      unfold allowance slack cost at *
      omega
    simpa only [bin_empty,loops_card,card_empty,Nat.cast_zero,zero_div,zero_mul,add_zero] using
      sequential hv u (loops p) h g
  | @insert e E he ih =>
    obtain ⟨h,hl⟩ := ih ((subset_insert ..).trans hE)
    obtain ⟨g,ht⟩ := bin_step hd hk hE he h
    let : Nonempty (Matching U) := matching_exists hv
    have a : (0:ℝ) < (binPool p E).card := by exact_mod_cast card_pos.mpr h
    have c : (0:ℝ) < (binPool p (insert e E)).card := by exact_mod_cast card_pos.mpr g
    rw [Real.log_div a.ne' (by positivity)] at hl
    refine ⟨g,?_⟩
    rw [Real.log_div c.ne' (by positivity),card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,
      add_div,add_mul,one_mul]
    rw [← add_assoc (_ * logCost _ _)]
    convert (abs_add_le ..).trans (add_le_add hl ht) using 1
    congr 1
    ring

lemma double_total (p : U → V) :
    ((doubles p).card:ℝ) = (loopSum p:ℝ)^2 - ∑ v, ((bin p v).card.choose 2:ℝ)^2 := by
  let f (v : V) := ((bin p v).card.choose 2:ℝ)
  have a : (∑ z ∈ ordered (univ : Finset V), f z.1*f z.2) =
      ∑ i, ∑ j, if i < j then f i*f j else 0 := by
    rw [ordered,sum_filter,sum_product]
  have h (i j : V) :
      (if i < j then f i*f j else 0) + (if j < i then f j*f i else 0) =
        f i*f j - if i=j then f i^2 else 0 := by
    rcases lt_trichotomy i j with e|e|e
    · simp [e,e.not_gt,e.ne]
    · simp [e,sq]
    · simp [e,e.not_gt,e.ne.symm,mul_comm]
  rw [doubles_card,Nat.cast_sum,loopSum,Nat.cast_sum]
  have e (z : V × V) : ((bin p z.1).card.choose 2:ℝ) *
      ↑((bin p z.2).card * ((bin p z.2).card-1)) = f z.1*f z.2 + f z.1*f z.2 := by
    have u (n : ℕ) : n*(n-1) = n.choose 2 * 2 := by
      rw [Nat.choose_two_right,Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    rw [u,Nat.cast_mul,Nat.cast_ofNat]
    unfold f
    ring
  simp only [Nat.cast_mul] at e ⊢
  rw [sum_congr rfl (fun z _ => e z),sum_add_distrib,a]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,h,sum_sub_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,sq,f]

def binProb (p : U → V) :=
  (Nat.card {m : Matching U // distinctBins p m} : ℝ) / Nat.card (Matching U)

theorem bin_probability (hd : ∀ v, (bin p v).card ≤ k) (hk : allowance k k ≤ Fintype.card U)
    (hv : Even (Fintype.card U)) :
    0 < binProb p ∧
      |log (binProb p) + (loopSum p:ℝ)/Fintype.card U +
        (doubles p).card/(Fintype.card U:ℝ)^2| ≤
        loopSum p * logCost (Fintype.card U) k + (doubles p).card * binError k (Fintype.card U) := by
  obtain ⟨ne,hb⟩ := bin_log hd hk hv (Subset.rfl : doubles p ⊆ doubles p)
  have e : Nat.card {m : Matching U // distinctBins p m} = (binPool p (doubles p)).card := by
    rw [bin_pool hd (Subset.rfl : doubles p ⊆ doubles p),← Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun m => (bin_simple hd m).symm)
  let : Nonempty (Matching U) := matching_exists hv
  rw [binProb,e,Nat.card_eq_fintype_card]
  exact ⟨div_pos (by exact_mod_cast card_pos.mpr ne) (by positivity),hb⟩

end Bins

section Zero
open Palette
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I}

def loopCount (K : V → Finset I) : ℝ := ∑ v, ((K v).card.choose 2:ℝ)
def doubleCount (K : V → Finset I) : ℝ :=
  loopCount K ^ 2 - ∑ v, ((K v).card.choose 2:ℝ)^2

omit [DecidableEq I] [Fintype I] in
lemma bin_size (K : V → Finset I) [LinearOrder V] (v : V) :
    (bin (fun x : Stub K => x.1) v).card = (K v).card := by
  symm
  rw [← Fintype.card_coe,← card_univ]
  apply card_bij (fun i _ => ⟨v,i⟩)
  · exact fun i _ => (bin_mem ..).mpr rfl
  · exact fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨w,i⟩ hw
    have e : w = v := (bin_mem ..).mp hw
    subst w
    exact ⟨i,mem_univ _,rfl⟩

theorem p₀_bin {C L : ℕ} (h : Class K L C)
    (hs : allowance (Fintype.card I) (Fintype.card I) ≤ Palette.D K) :
    0 < P₀ K ∧
    |log (P₀ K) + loopCount K / Palette.D K + doubleCount K / (Palette.D K:ℝ)^2| ≤
      loopCount K * logCost (Palette.D K) (Fintype.card I) +
        doubleCount K * binError (Fintype.card I) (Palette.D K) := by
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let : LinearOrder (Stub K) := LinearOrder.lift' _ (Fintype.equivFin (Stub K)).injective
  let p : Stub K → V := Sigma.fst
  have hn : Fintype.card (Stub K) = Palette.D K := by simp [Stub,Fintype.card_sigma,D]
  have hv : Even (Fintype.card (Stub K)) := by rw [hn,total h]; exact h.even.mul_left _
  have hd (v : V) : (bin p v).card ≤ Fintype.card I :=
    (bin_size K v).trans_le (card_le_univ _)
  have hb := bin_probability hd (by rwa [hn]) hv
  have ep : P₀ K = binProb p := by
    unfold P₀ binProb
    exact congrArg (fun n : ℕ => (n:ℝ)/Nat.card (Matching (Stub K)))
      (Nat.card_congr ((Equiv.refl _).subtypeEquiv fun m => simple_iff m))
  have l : (loopSum p:ℝ) = loopCount K := by simp [loopSum,loopCount,p,bin_size]
  have g : ((doubles p).card:ℝ) = doubleCount K := by
    rw [double_total,l,doubleCount]
    simp [p,bin_size]
  rwa [hn,l,g,← ep] at hb

lemma zero_algebra {k n c t q x e : ℝ}
    (hk : 1 ≤ k) (hn : 0 < n) (ht : 0 ≤ t)
    (a : 0 ≤ (k-1)/2 - t/n) (b : (k-1)/2 - t/n ≤ c*k^3/(2*n))
    (g : 0 ≤ t^2-q) (u : t^2-q ≤ k^2*t)
    (h : |x+t/n+q/n^2| ≤ e) :
    |x+(k^2-1)/4| ≤ e + c*k^4/(2*n) + k^3/n := by
  have ht' := div_nonneg ht hn.le
  have h₁ := mul_nonneg a (show 0 ≤ (k-1)/2 + t/n by linarith)
  have h₂ := (mul_le_mul_of_nonneg_left
    (show (k-1)/2+t/n+1 ≤ k by linarith) a).trans
    (mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ k))
  have h₃ : 0 ≤ (t/n)^2-q/n^2 := by rw [div_pow,← sub_div]; positivity
  have h₄ : (t/n)^2-q/n^2 ≤ k^3/n := by
    rw [div_pow,← sub_div]
    have b' : t ≤ k*n := (div_le_iff₀ hn).mp (by linarith)
    field_simp
    linarith [mul_le_mul_of_nonneg_left b' (sq_nonneg k)]
  rw [show c*k^4/(2*n) = c*k^3/(2*n)*k by ring]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> linarith

lemma degree_deficit {C L : ℕ} (hc : Class K L C) :
    let k := (Fintype.card I:ℝ)
    0 ≤ (k-1)/2 * Palette.D K - loopCount K ∧
    (k-1)/2 * Palette.D K - loopCount K ≤ C*k^3/2 := by
  let k := (Fintype.card I:ℝ)
  let d (v : V) := ((K v).card:ℝ)
  have hv (v : V) : d v ≤ k := by unfold d k; exact_mod_cast card_le_univ (K v)
  have h0 (v : V) : 0 ≤ d v := Nat.cast_nonneg _
  have h1 : (Palette.D K:ℝ) = ∑ v, d v := by simp [Palette.D,d]
  have e : (k-1)/2 * Palette.D K - loopCount K = ∑ v, d v*(k-d v)/2 := by
    rw [loopCount,h1,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.cast_choose_two]
    unfold d
    ring
  dsimp only
  rw [e]
  refine ⟨sum_nonneg (fun v _ => div_nonneg (mul_nonneg (h0 v) (sub_nonneg.mpr (hv v)))
    (by norm_num)),?_⟩
  apply (sum_le_sum (s := univ) (fun v _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hv v) (sub_nonneg.mpr (hv v)))
    (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← h1,total hc,Nat.cast_mul]
  have g : (Fintype.card V:ℝ) ≤ L + C*k := by unfold k; exact_mod_cast hc.deficit
  unfold k at *
  linarith [mul_le_mul_of_nonneg_right g (sq_nonneg (Fintype.card I:ℝ))]

omit [DecidableEq I] in
lemma diagonal_cost (K : V → Finset I) :
    0 ≤ loopCount K ^ 2-doubleCount K ∧
    loopCount K ^ 2-doubleCount K ≤ (Fintype.card I:ℝ)^2*loopCount K := by
  rw [doubleCount,sub_sub_cancel]
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  rw [loopCount,mul_sum]
  apply sum_le_sum
  intro v _
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Nat.cast_choose_two]
  have h : ((K v).card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ _
  nlinarith [Nat.cast_nonneg (α := ℝ) (K v).card]

def zeroError (C k n : ℕ) (t q : ℝ) :=
  t * logCost n k + q * binError k n + C*(k:ℝ)^4/(2*n) + (k:ℝ)^3/n

theorem p₀_estimate {C L : ℕ} (hc : Class K L C)
    (hk : 1 ≤ Fintype.card I)
    (hs : allowance (Fintype.card I) (Fintype.card I) ≤ Palette.D K) :
    0 < P₀ K ∧ |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤
      zeroError C (Fintype.card I) (Palette.D K) (loopCount K) (doubleCount K) := by
  obtain ⟨a,b⟩ := p₀_bin hc hs
  have hn : (0:ℝ) < Palette.D K := by
    exact_mod_cast (show 0 < Palette.D K by unfold allowance at hs; omega)
  obtain ⟨g,h⟩ := degree_deficit hc
  refine ⟨a,zero_algebra (t := loopCount K) (by exact_mod_cast hk) hn
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) ?_ ?_ (diagonal_cost K).1 (diagonal_cost K).2 b⟩
  · rw [sub_nonneg,div_le_iff₀ hn]; linarith
  · field_simp
    linarith

end Zero

end StsV4.Colour.Pairing
end
end
