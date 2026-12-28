module

public import StsV4.Three.Exchangeable
public import StsV4.Colour.Disjoint

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, v5.0.
-/

@[expose] public section
noncomputable section
namespace StsV4.Three.Reduction
open Finset Prob.Finite
open scoped Classical

open Real Exchangeable Colour.Disjoint
variable {X : Type} [Fintype X]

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

theorem weighted_young (g : ℝ) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t)
    (P : Prop) :
    (if P then g * power y else 0) ≤ t * (g^8+y^2) + (1/t^7)*(if P then 1 else 0) := by
  split
  · have e := mul_le_mul_of_nonneg_left (young (g/t) hy) ht.le
    have a : g * power y ≤ g^4/(4*t^3) + 3/4*t*y^2 := by
      convert e using 1 <;> field_simp
    have b : g^4/(4*t^3) ≤ t*g^8 + 1/t^7 := by
      field_simp
      nlinarith [sq_nonneg (t^4*g^4-1),sq_nonneg (t^4*g^4)]
    linarith [mul_nonneg ht.le (sq_nonneg y)]
  · simp only [mul_zero,add_zero]
    positivity

theorem event_bound (g y : X → ℝ) (E : X → Prop) (hy : ∀ x, 0 ≤ y x)
    {t : ℝ} (ht : 0 < t) :
    uExp (fun x => if E x then g x * power (y x) else 0) ≤
      t * (uExp (fun x => g x ^ 8) + uExp (fun x => y x ^ 2)) + (1/t^7)*uProb E := by
  apply (mono fun x => weighted_young (g x) (hy x) ht (E x)).trans
  rw [avg_add,avg_mul,avg_add,avg_mul,uProb]

def rare (a : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, a N ≤ C / (N:ℝ)^K

theorem negligible_transfer {a p : ℕ → ℝ} {B : ℝ} {n₀ : ℕ}
    (hp : rare p) (h : ∀ N ≥ n₀, ∀ t : ℝ, 0 < t → a N ≤ t * B + (1/t^7)*p N) :
    rare a := by
  intro K
  obtain ⟨C,m,hm⟩ := hp (K*8)
  refine ⟨B+C,max 1 (max m n₀),fun N hN => ?_⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (h N (by omega) (1/(N:ℝ)^K) (by positivity)).trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm N (by omega)) (by positivity)))
  rw [pow_mul]
  field_simp
  exact le_rfl

/-- Pair marginals may be different in Lemma 7.11(ii). -/
theorem weighted_event (a b c : X → ℝ) (E : X → Prop)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    {B : ℝ}
    (h₁ : uExp (fun x => if E x then power (a x*b x) else 0) ≤ B)
    (h₂ : uExp (fun x => if E x then power (b x*c x) else 0) ≤ B)
    (h₃ : uExp (fun x => if E x then power (c x*a x) else 0) ≤ B) :
    uExp (fun x => if E x then a x*b x*c x else 0) ≤ B := by
  have h := mono (f := fun x => 3*(if E x then a x*b x*c x else 0))
    (g := fun x => (if E x then power (a x*b x) else 0) +
      (if E x then power (b x*c x) else 0) + (if E x then power (c x*a x) else 0))
    (fun x => by split; exact amgm (ha x) (hb x) (hc x); norm_num)
  rw [avg_mul,avg_add,avg_add] at h
  linarith


/-- A uniform bound conditional on every value of the prescribed graphs passes to
the joint law. Empty fibres have both sums zero. -/
lemma conditional_bound {Y : Type} [Fintype Y] [Nonempty X] (proj : X → Y)
    (E : X → Prop) {p : ℝ} (h : ∀ y, uProb (fun x : {x // proj x = y} => E x.val) ≤ p) :
    uProb E ≤ p := by
  rw [← constant (Ω := X) p]
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ Fintype.card X)
  rw [← Fintype.sum_fiberwise proj,← Fintype.sum_fiberwise proj (fun _ => p)]
  apply sum_le_sum
  intro y _
  by_cases e : Nonempty {x // proj x = y}
  · have a := h y
    rw [uProb,uExp,div_le_iff₀ (by positivity)] at a
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact a
  have : IsEmpty {x // proj x = y} := not_nonempty_iff.mp e
  simp

/-- Data from one of the three pair projections in Lemma 7.11.
Only the projected moment and event bounds enter the transfer. -/
def Projected (a b : X → ℝ) (E : X → Prop) (B p : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (g y : Y → ℝ) (U : Y → Prop),
    (∀ z, 0 ≤ y z) ∧
    uExp (fun z => g z ^ 8) + uExp (fun z => y z ^ 2) ≤ B ∧
    uProb U ≤ p ∧
    uExp (fun x => if E x then power (a x*b x) else 0) =
      uExp (fun z => if U z then g z*power (y z) else 0)

lemma Projected.bound {a b : X → ℝ} {E : X → Prop} {B p t : ℝ}
    (h : Projected a b E B p) (ht : 0 < t) :
    uExp (fun x => if E x then power (a x*b x) else 0) ≤ t*B + 1/t^7*p := by
  obtain ⟨Y,inst,g,y,U,hy,hm,hp,eq⟩ := h
  rw [eq]
  exact (event_bound g y U hy ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left hm ht.le) (mul_le_mul_of_nonneg_left hp (by positivity)))

theorem lemma711ii {Y : ℕ → Type} [∀ i, Fintype (Y i)]
    (a b c : ∀ i, Y i → ℝ) (E : ∀ i, Y i → Prop)
    {p : ℕ → ℝ} {B : ℝ} {N₀ : ℕ} (hp : rare p)
    (h : ∀ N ≥ N₀,
      (∀ z, 0 ≤ a N z) ∧ (∀ z, 0 ≤ b N z) ∧ (∀ z, 0 ≤ c N z) ∧
      Projected (a N) (b N) (E N) B (p N) ∧ Projected (b N) (c N) (E N) B (p N) ∧
      Projected (c N) (a N) (E N) B (p N)) :
    rare (fun N => uExp (fun z => if E N z then a N z*b N z*c N z else 0)) := by
  apply negligible_transfer (n₀ := N₀) (B := B) hp
  intro N hN t ht
  obtain ⟨u,v,w,l,m,r⟩ := h N hN
  exact weighted_event (a N) (b N) (c N) (E N) u v w (l.bound ht) (m.bound ht) (r.bound ht)

section Moment
variable [Nonempty X] {g y : X → ℝ} {t : ℝ}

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

theorem pair_weight (ht : 0 < t) (ht' : t ≤ 1) (hn : ∀ x, 0 ≤ g x)
    (hg : uExp g = 1) (h4 : uExp (fun x => g x ^ 4) ≤ 1+t^2)
    (hy : TupleMoments y (t^2)) : |uExp (fun x => g x * y x) - 1| ≤ 3*t := by
  have h := pair_loss ht ht' h4 hy
  have a := mono (f := fun x => g x*y x-g x) (g := fun x => g x*|y x-1|)
    fun x => by simpa only [mul_sub,mul_one] using
      mul_le_mul_of_nonneg_left (le_abs_self (y x-1)) (hn x)
  have b := mono (f := fun x => g x-g x*y x) (g := fun x => g x*|y x-1|)
    fun x => by simpa only [neg_sub,mul_sub,mul_one] using
      mul_le_mul_of_nonneg_left (neg_le_abs (y x-1)) (hn x)
  rw [avg_sub,hg] at a b
  rw [abs_le]
  constructor <;> linarith

end Moment


variable {n k : ℕ} {R : Finset (Fin n)} (s : Split R k) (τ : ReservePattern R)

def y (p : Q s τ) := f s τ 0 p.val.1 * f s τ 1 p.val.2
def g (p : Q s τ) := W s τ p / w s τ
def triple := uExp (fun x => F s τ x 0 * F s τ x 1 * F s τ x 2)
def pairSum := ∑ p : Q s τ, count s τ 0 p.val.1.val * count s τ 1 p.val.2.val * W s τ p

lemma cyclic (φ : ℝ → ℝ) :
    uExp (fun x => φ (F s τ x 1 * F s τ x 2)) =
      uExp (fun x => φ (F s τ x 0 * F s τ x 1)) ∧
    uExp (fun x => φ (F s τ x 2 * F s τ x 0)) =
      uExp (fun x => φ (F s τ x 0 * F s τ x 1)) := by
  let p : Equiv.Perm (Fin 3) := Equiv.addRight 1
  let q : Equiv.Perm (Fin 3) := Equiv.addRight 2
  exact ⟨exchangeable s τ p (fun v => φ (v 0*v 1)),
    exchangeable s τ q (fun v => φ (v 0*v 1))⟩

variable [Nonempty (D s τ)]

lemma g_mean : uExp (g s τ) = 1 := by
  unfold g
  simpa only [constant,mul_one] using (density s τ (fun _ => 1)).symm

lemma projected (φ : ℝ → ℝ) :
    uExp (fun x => φ (F s τ x 0 * F s τ x 1)) =
      uExp (fun p => g s τ p * φ (y s τ p)) :=
  density s τ (fun p => φ (y s τ p))

theorem reduction {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h4 : uExp (fun p => g s τ p ^ 4) ≤ 1+t^2)
    (hy : TupleMoments (y s τ) (t^2)) :
    |triple s τ - 1| ≤ 9*t ∧ |uExp (fun p => g s τ p * y s τ p) - 1| ≤ 3*t := by
  have : Nonempty (Q s τ) := Nonempty.map (pair s τ) inferInstance
  have hg (p) : 0 ≤ g s τ p := div_nonneg (by unfold W; positivity) (w_pos s τ).le
  refine ⟨?_,pair_weight ht ht' hg (g_mean s τ) h4 hy⟩
  have h (x) := F_nonneg s τ x
  have hl := mono fun x => lower (h x 0) (h x 1) (h x 2)
  have hu := mono fun x => amgm (h x 0) (h x 1) (h x 2)
  obtain ⟨a,b⟩ := cyclic s τ (fun z => |z-1|)
  obtain ⟨d,e⟩ := cyclic s τ power
  rw [avg_sub,constant,avg_add,avg_add,a,b,projected s τ (fun z => |z-1|)] at hl
  rw [avg_mul,avg_add,avg_add,d,e,projected] at hu
  have yn (p : Q s τ) : 0 ≤ y s τ p := by
    unfold y f c count uExp
    positivity
  have hY := mono fun p => young (g s τ p) (yn p)
  rw [avg_add,avg_mul,avg_mul] at hY
  unfold triple
  rw [abs_le]
  constructor
  · linarith only [hl,pair_loss ht ht' h4 hy]
  · nlinarith only [hu,hY,h4,(abs_le.mp hy.second).2,ht,ht']

theorem pair_identity (hq : 0 < QH τ) :
    c s τ 0 * pairSum s τ = c s τ 0 ^ 3 * Fintype.card (D s τ) *
      uExp (fun p => g s τ p * y s τ p) := by
  have : Nonempty (Q s τ) := Nonempty.map (pair s τ) inferInstance
  have hc := c_pos s τ hq 0
  have hw := w_pos s τ
  have hp : (0:ℝ) < Fintype.card (Q s τ) := by positivity
  rw [card_eq,pairSum,uExp,← mul_div_assoc,mul_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro p _
  rw [g,y,f,f,c_eq s τ 1]
  field_simp

/-- Both comparisons in (6.3), with a common positive reference scale. -/
theorem proposition62 (hq : 0 < QH τ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h4 : uExp (fun p => g s τ p ^ 4) ≤ 1+t^2)
    (hy : TupleMoments (y s τ) (t^2)) :
    let A := c s τ 0 ^ 3 * Fintype.card (Q s τ) * w s τ
    |(QH τ:ℝ)/A - 1| ≤ 9*t ∧ |c s τ 0 * pairSum s τ / A - 1| ≤ 3*t := by
  have hc := c_pos s τ hq 0
  have hd : (0:ℝ) < Fintype.card (D s τ) := by positivity
  dsimp only
  rw [mul_assoc,← card_eq,QH_identity s τ hq,pair_identity s τ hq,
    mul_div_cancel_left₀ _ (by positivity),mul_div_cancel_left₀ _ (by positivity)]
  exact reduction s τ ht ht' h4 hy


section TupleBridge
omit [Nonempty (D s τ)]

def index (b : Bool) : Fin 3 := if b then 1 else 0
def deg (b : Bool) (v : Outside R) := (K s τ (index b) v).card
def exceptional := univ.map τ

def graphEquiv (b : Bool) : Class (deg s τ b) ≃ Graph s τ (index b) :=
  (Equiv.refl _).subtypeEquiv fun T => by
    have a (v) : Host.nbh T v = T.neighborFinset v := by ext; simp
    simp only [Equiv.refl_apply,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
      a,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.bot_adj,not_false_eq_true,
      implies_true,and_true,deg]

def coord (b : Bool) (T : Class (deg s τ b)) := f s τ (index b) (graphEquiv s τ b T)

def tupleMap (x : Tuples (deg s τ) ⊥) : Q s τ :=
  ⟨(graphEquiv s τ false (x.val false),graphEquiv s τ true (x.val true)),fun _ _ g =>
    x.property.2 false (mem_univ _) true (mem_univ _) (by decide) _ _ g.1 g.2⟩

def tupleEquiv : Tuples (deg s τ) ⊥ ≃ Q s τ := by
  apply Equiv.ofBijective (tupleMap s τ)
  constructor
  · intro x y e
    apply Subtype.ext
    funext b
    cases b
    · exact (graphEquiv s τ false).injective (congrArg (fun p : Q s τ => p.val.1) e)
    · exact (graphEquiv s τ true).injective (congrArg (fun p : Q s τ => p.val.2) e)
  · intro p
    let x : Product (deg s τ) := fun b => match b with
      | false => (graphEquiv s τ false).symm p.val.1
      | true => (graphEquiv s τ true).symm p.val.2
    have hx : Colour.Disjoint.Valid ⊥ univ x := by
      refine ⟨fun _ _ _ _ _ e => e,?_⟩
      intro i _ j _ ne v w a b
      cases i <;> cases j
      · exact ne rfl
      · exact p.property v w ⟨a,b⟩
      · exact p.property v w ⟨b,a⟩
      · exact ne rfl
    exact ⟨⟨x,hx⟩,Subtype.ext (Prod.ext ((graphEquiv s τ false).apply_symm_apply _)
      ((graphEquiv s τ true).apply_symm_apply _))⟩

lemma avg_equiv {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y ≃ Z) (φ : Z → ℝ) :
    uExp (fun a => φ (e a)) = uExp φ := by
  rw [uExp,uExp,Equiv.sum_comp,Fintype.card_congr e]

lemma fixed_colour (i : Fin 3) (T : G R) (p : Equiv.Perm (Outside R))
    (h : Fixes (exceptional τ) p) : count s τ i T = count s τ i (T.comap p.symm) := by
  have pal (r : R) (v : Outside R) : p v ∈ palette τ r ↔ v ∈ palette τ r := by
    have eq (e) : p (τ e) = τ e := h _ (mem_map.mpr ⟨e,mem_univ _,rfl⟩)
    apply not_congr
    exact ⟨fun ⟨e,a,g⟩ => ⟨e,a,p.injective ((eq e).trans g)⟩,
      fun ⟨e,a,g⟩ => ⟨e,a,(eq e).symm.trans (congrArg p g)⟩⟩
  change count s τ i T = count s τ i (move p T)
  unfold count
  apply congrArg Nat.cast
  apply Nat.card_congr
  refine ((Equiv.refl (Fin k)).arrowCongr (move p)).subtypeEquiv fun M => ?_
  change Exchangeable.Valid _ _ _ _ _ ↔ Exchangeable.Valid _ _ _ _ (fun j => move p (M j))
  unfold Exchangeable.Valid
  refine and_congr (p.forall_congr fun v => p.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun j => forall_congr' fun l =>
      p.forall_congr fun v => p.forall_congr fun w => ?_)
    (and_congr (forall_congr' fun j => p.forall_congr fun v => p.forall_congr fun w => ?_)
      (forall_congr' fun j => p.forall_congr fun v => ?_)))
  · simp only [move_adj]
  · simp only [move_adj]
  · simp only [move_adj,pal]
  · rw [pal]
    exact imp_congr_right fun _ => p.existsUnique_congr fun w => (move_adj p _ v w).symm

lemma coord_inv (b : Bool) : Invariant (exceptional τ) (coord s τ b) := by
  intro T U p h e
  change count s τ _ T.val / _ = count s τ _ U.val / _
  rw [e,fixed_colour s τ _ T.val p h]

lemma coord_moment (b : Bool) {δ : ℝ} (h : PaletteMoments (f s τ (index b)) δ) :
    PaletteMoments (coord s τ b) δ :=
  ⟨fun _ => h.nonneg _,(avg_equiv (graphEquiv s τ b) _).trans h.mean,
   (avg_equiv (graphEquiv s τ b) (fun a => f s τ (index b) a ^ 2)).le.trans h.second⟩

theorem tuple_bridge {t : ℝ} (ht : 0 < t)
    (h : Setting (exceptional τ) (deg s τ) ⊥ k k 2 (t^2))
    (a : PaletteMoments (f s τ 0) (t^2)) (b : PaletteMoments (f s τ 1) (t^2)) :
    TupleMoments (y s τ) (36*t) := by
  have q := proposition57 ht h (show false ≠ true by decide)
    (coord_inv s τ false) (coord_moment s τ false a)
    (coord_inv s τ true) (coord_moment s τ true b)
  constructor
  · rw [← avg_equiv (tupleEquiv s τ)]
    exact q.first
  · rw [← avg_equiv (tupleEquiv s τ)]
    exact q.second

end TupleBridge

end StsV4.Three.Reduction
end
end
