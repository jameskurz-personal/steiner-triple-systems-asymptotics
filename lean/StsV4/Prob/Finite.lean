module

public import Mathlib

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Prob.Finite

open Finset Real
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def uExp (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω

def uProb (P : Ω → Prop) := uExp fun x => if P x then 1 else 0

def uVar (f : Ω → ℝ) := uExp fun x => (f x-uExp f)^2

theorem prob_card (P : Ω → Prop) :
    uProb P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [uProb,uExp]

theorem linear (a b : ℝ) (f g : Ω → ℝ) :
    uExp (fun x => a*f x+b*g x) = a*uExp f+b*uExp g := by
  simp only [uExp, sum_add_distrib, ← mul_sum]
  ring

theorem constant [Nonempty Ω] (r : ℝ) : uExp (fun _ : Ω => r) = r := by
  simp [uExp, Fintype.card_ne_zero]

theorem variance [Nonempty Ω] (f : Ω → ℝ) :
    uVar f = uExp (fun x => f x^2) - uExp f ^ 2 := by
  have h (x : Ω) : (f x-uExp f)^2 = 1*(1*f x^2 + (-2*uExp f)*f x) + 1*uExp f^2 := by ring
  unfold uVar
  simp_rw [h]
  rw [linear, linear, constant]
  ring

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : uExp f ≤ uExp g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem markov {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    uProb (fun x => t ≤ f x) ≤ uExp f / t := by
  rw [le_div_iff₀ ht]
  unfold uProb uExp
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  dsimp
  split <;> simp [*]

theorem chernoff (f : Ω → ℝ) (t : ℝ) {θ : ℝ} (ht : 0 ≤ θ) :
    uProb (fun x => t ≤ f x) ≤ uExp (fun x => exp (θ*f x)) / exp (θ*t) := by
  apply le_trans _ (markov (fun x => (exp_pos (θ*f x)).le) (exp_pos (θ*t)))
  apply mono
  intro x
  dsimp
  split
  · rw [ite_eq_left (exp_le_exp.mpr (by gcongr))]
  split <;> norm_num

theorem subgaussian {f : Ω → ℝ} {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (h : ∀ θ : ℝ, uExp (fun x => exp (θ*f x)) ≤ exp (θ^2*v/2)) :
    uProb (fun x => t ≤ |f x|) ≤ 2 * exp (-(t^2)/(2*v)) := by
  have upper (g : Ω → ℝ)
      (hg : uExp (fun x => exp (t/v*g x)) ≤ exp ((t/v)^2*v/2)) :
      uProb (fun x => t ≤ g x) ≤ exp (-(t^2)/(2*v)) := by
    apply (chernoff g _ (div_nonneg ht hv.le)).trans
    apply (div_le_div_of_nonneg_right hg (exp_pos _).le).trans
    rw [← exp_sub]
    apply le_of_eq
    congr 1
    field_simp
    ring
  have a := upper f (h _)
  have b := upper (fun x => -f x) (by simpa using h (-(t/v)))
  rw [two_mul]
  apply le_trans _ (add_le_add a b)
  unfold uProb uExp
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  dsimp
  simp only [le_abs]
  split_ifs <;> first | norm_num; done | tauto

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signs (a : ι → ℝ) (ω : ι → Bool) := ∑ i, if ω i then a i else -a i

theorem signs_mgf (a : ι → ℝ) (θ : ℝ) :
    uExp (fun ω => exp (θ*signs a ω)) ≤ exp (θ^2*(∑ i, a i^2)/2) := by
  let w (i : ι) (b : Bool) := exp (θ*(if b then a i else -a i))
  have e (ω : ι → Bool) : exp (θ*signs a ω) = ∏ i, w i (ω i) := by
    rw [signs, mul_sum, exp_sum]
  unfold uExp
  simp_rw [e]
  rw [← Fintype.prod_sum w, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [show (2:ℝ)^Fintype.card ι = ∏ _i : ι, (2:ℝ) by simp,
    ← prod_div_distrib, mul_sum, sum_div, exp_sum]
  apply prod_le_prod₀ (fun i _ => by unfold w; rw [Fintype.sum_bool]; positivity)
  intro i _
  simpa [w, Fintype.sum_bool, cosh_eq, mul_pow] using cosh_le_exp_half_sq (θ*a i)

theorem hoeffding (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (ha : 0 < ∑ i, a i^2) :
    uProb (fun ω => t ≤ |signs a ω|) ≤ 2 * exp (-(t^2)/(2*∑ i, a i^2)) :=
  subgaussian ha ht (signs_mgf a)

/-- A perfect matching is a fixed-point-free involution. -/
abbrev Matching (ι : Type) :=
  {m : ι → ι // Function.Involutive m ∧ ∀ i, m i ≠ i}

def switch (b c : ι) (m : Matching ι) : Matching ι :=
  ⟨fun i => Equiv.swap b c (m.val (Equiv.swap b c i)), by
    constructor
    · intro i
      simp [m.property.1 _]
    · intro i h
      apply m.property.2 (Equiv.swap b c i)
      simpa using congrArg (Equiv.swap b c) h⟩

omit [Fintype ι] in
lemma switch_twice (b c : ι) (m : Matching ι) : switch b c (switch b c m) = m := by
  ext i
  simp [switch]

omit [Fintype ι] in
/-- Only the two incident edges can change. -/
theorem unchanged {b c i : ι} (m : Matching ι) (hb : i ≠ b) (hc : i ≠ c)
    (hb' : m.val i ≠ b) (hc' : m.val i ≠ c) : (switch b c m).val i = m.val i := by
  simp [switch, Equiv.swap_apply_of_ne_of_ne, hb, hc, hb', hc']

/-- A node of the exposure tree. The complement of R is already paired. -/
structure Node (S : Finset (Matching ι)) (R : Finset ι) : Prop where
  fixed : ∀ m ∈ S, ∀ p ∈ S, ∀ i ∉ R, m.val i = p.val i
  free : ∀ m ∈ S, ∀ i ∈ R, m.val i ∈ R
  closed : ∀ b ∈ R, ∀ c ∈ R, ∀ m ∈ S, switch b c m ∈ S

def fiber (S : Finset (Matching ι)) (a b : ι) := S.filter (fun m => m.val a = b)

variable {S : Finset (Matching ι)} {R : Finset ι} {a b c : ι}

omit [Fintype ι] in
lemma Node.child (H : Node S R) :
    Node (fiber S a b) ((R.erase a).erase b) := by
  constructor
  · intro m hm p hp i hi
    obtain ⟨hm,em⟩ := mem_filter.mp hm
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    by_cases ia : i = a
    · rw [ia,em,ep]
    by_cases ib : i = b
    · rw [ib, ← em, m.property.1, em, ← ep, p.property.1]
    exact H.fixed m hm p hp i (by simpa [ia,ib] using hi)
  · intro m hm i hi
    obtain ⟨hm,em⟩ := mem_filter.mp hm
    simp only [mem_erase] at hi ⊢
    refine ⟨fun h => hi.2.1 (m.property.1.injective (h.trans em.symm)), ?_,
      H.free m hm i hi.2.2⟩
    intro h
    apply hi.1
    rw [← em, ← h, m.property.1]
  · intro u hu v hv m hm
    obtain ⟨hm,em⟩ := mem_filter.mp hm
    simp only [mem_erase] at hu hv
    exact mem_filter.mpr ⟨H.closed u hu.2.2 v hv.2.2 m hm,
      (unchanged m hu.2.1.symm hv.2.1.symm (em ▸ hu.1.symm) (em ▸ hv.1.symm)).trans em⟩

def mean (S : Finset (Matching ι)) (f : Matching ι → ℝ) := (∑ m ∈ S, f m) / S.card

omit [Fintype ι] [DecidableEq ι] in
lemma mean_mul (S : Finset (Matching ι)) (f : Matching ι → ℝ) :
    (S.card : ℝ)*mean S f = ∑ m ∈ S, f m := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp
  exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne')

/-- Conditional expectation after disclosing the partner of a has the old mean. -/
theorem doob (S : Finset (Matching ι)) (a : ι) (f : Matching ι → ℝ) :
    ∑ b, ((fiber S a b).card : ℝ)*mean (fiber S a b) f = S.card*mean S f := by
  simp_rw [mean_mul]
  exact sum_fiberwise S (fun m => m.val a) f

def LipschitzSwitch (f : Matching ι → ℝ) : Prop :=
  ∀ b c m, |f m - f (switch b c m)| ≤ 2

variable {f : Matching ι → ℝ}

omit [Fintype ι] in
lemma coupling (H : Node S R) (ha : a ∈ R) (hf : LipschitzSwitch f)
    (hb : (fiber S a b).Nonempty) (hc : (fiber S a c).Nonempty) :
    |mean (fiber S a b) f - mean (fiber S a c) f| ≤ 2 := by
  obtain ⟨m,hm,em⟩ := show ∃ m ∈ S, m.val a = b from by obtain ⟨x,hx⟩ := hb; exact ⟨x,mem_filter.mp hx⟩
  obtain ⟨p,hp,ep⟩ := show ∃ p ∈ S, p.val a = c from by obtain ⟨x,hx⟩ := hc; exact ⟨x,mem_filter.mp hx⟩
  have br : b ∈ R := em ▸ H.free m hm a ha
  have cr : c ∈ R := ep ▸ H.free p hp a ha
  have ab : a ≠ b := by rw [← em]; exact (m.property.2 _).symm
  have ac : a ≠ c := by rw [← ep]; exact (p.property.2 _).symm
  have e := Equiv.swap_apply_of_ne_of_ne ab ac
  have toC (x) (h : x ∈ fiber S a b) : switch b c x ∈ fiber S a c := by
    obtain ⟨h,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨H.closed b br c cr x h, by simp [switch,e,hx]⟩
  have toB (x) (h : x ∈ fiber S a c) : switch b c x ∈ fiber S a b := by
    obtain ⟨h,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨H.closed b br c cr x h, by simp [switch,e,hx]⟩
  have eq (g : Matching ι → ℝ) :
      ∑ x ∈ fiber S a b, g (switch b c x) = ∑ x ∈ fiber S a c, g x :=
    sum_nbij' _ _ toC toB (fun _ _ => switch_twice ..) (fun _ _ => switch_twice ..)
      (fun _ _ => rfl)
  have ce : (fiber S a b).card = (fiber S a c).card := by simpa using eq (fun _ => 1)
  have pos : (0:ℝ) < (fiber S a b).card := by exact_mod_cast card_pos.mpr hb
  unfold mean
  rw [← eq f, ← ce, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa [mul_comm] using sum_le_card_nsmul (fiber S a b)
    (fun x => |f x-f (switch b c x)|) 2 (fun x _ => hf b c x)

theorem doob_bound (H : Node S R) (ha : a ∈ R) (hf : LipschitzSwitch f)
    (hb : (fiber S a b).Nonempty) : |mean (fiber S a b) f - mean S f| ≤ 2 := by
  have hs := hb.mono (filter_subset _ _)
  have pos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  let r := mean (fiber S a b) f
  rw [← mul_le_mul_iff_right₀ pos, ← abs_of_pos pos, ← abs_mul]
  rw [abs_of_pos pos, mul_sub, mean_mul, ← sum_fiberwise S (fun m => m.val a) f]
  have e (z : ℝ) : (S.card:ℝ)*z = ∑ c, ((fiber S a c).card:ℝ)*z := by
    simpa [fiber] using (sum_fiberwise S (fun m => m.val a) (fun _ => z)).symm
  rw [e, e, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro c _
  change |((fiber S a c).card:ℝ)*r - ∑ m ∈ fiber S a c, f m| ≤ _
  rcases (fiber S a c).eq_empty_or_nonempty with h|h
  · simp [h]
  rw [← mean_mul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (coupling H ha hf hb h) (by positivity)

def slope (θ : ℝ) := (exp (2*θ)-exp (-(2*θ)))/4

lemma chord (θ : ℝ) {x : ℝ} (hx : |x| ≤ 2) :
    exp (θ*x) ≤ exp (2*θ^2) + slope θ*x := by
  obtain ⟨l,u⟩ := abs_le.mp hx
  have h := convexOn_exp.2 (Set.mem_univ (2*θ)) (Set.mem_univ (-(2*θ)))
    (show 0 ≤ (2+x)/4 by linarith) (show 0 ≤ (2-x)/4 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (2+x)/4*(2*θ)+(2-x)/4 * -(2*θ) = θ*x by ring] at h
  have e := cosh_le_exp_half_sq (2*θ)
  rw [cosh_eq, show (2*θ)^2/2 = 2*θ^2 by ring] at e
  unfold slope
  linarith

/-- The exponential Doob estimate, conditional on any previously exposed edges. -/
theorem exposure (hf : LipschitzSwitch f) (θ : ℝ) (k : ℕ)
    (H : Node S R) (hk : R.card = 2*k) :
    ∑ m ∈ S, exp (θ*f m) ≤ S.card * exp (θ*mean S f + k*(2*θ^2)) := by
  induction k generalizing S R with
  | zero =>
    have hr : R = ∅ := card_eq_zero.mp (by omega)
    rcases S.eq_empty_or_nonempty with rfl|⟨m,hm⟩
    · simp
    have he : S = {m} := eq_singleton_iff_unique_mem.mpr ⟨hm,fun p hp =>
      Subtype.ext (funext fun i => H.fixed p hp m hm i (by simp [hr]))⟩
    simp [he,mean]
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
    let L := exp (θ*mean S f + k*(2*θ^2))
    let G (m : Matching ι) := L * (exp (2*θ^2) + slope θ*(f m-mean S f))
    have step (b : ι) :
        ∑ m ∈ fiber S a b, exp (θ*f m) ≤ ∑ m ∈ fiber S a b, G m := by
      let T := fiber S a b
      rcases (fiber S a b).eq_empty_or_nonempty with h|h
      · simp [h]
      have hd := doob_bound H ha hf h
      obtain ⟨m,hm⟩ := h
      obtain ⟨hm,em⟩ := mem_filter.mp hm
      have br : b ∈ R.erase a := em ▸ mem_erase.mpr ⟨m.property.2 _,H.free m hm a ha⟩
      have sz : ((R.erase a).erase b).card = 2*k := by
        rw [card_erase_of_mem br,card_erase_of_mem ha]
        omega
      apply (ih (H.child (a := a) (b := b)) sz).trans
      have e : exp (θ*mean T f + k*(2*θ^2)) = L * exp (θ*(mean T f-mean S f)) := by
        unfold L
        rw [← exp_add]
        ring_nf
      rw [e]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (chord θ hd) (show 0 ≤ L by unfold L; positivity))
          (show 0 ≤ (T.card : ℝ) by positivity)).trans
      change _ ≤ ∑ m ∈ T, L * (exp (2*θ^2) + slope θ*(f m-mean S f))
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mean_mul _ f]
      simp only [sum_const, nsmul_eq_mul, T]
      exact le_of_eq (by ring)
    have e := sum_le_sum (s := univ) (fun b _ => step b)
    unfold fiber at e
    rw [sum_fiberwise, sum_fiberwise] at e
    apply e.trans
    unfold G L
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mean_mul _ f]
    simp only [sum_const, nsmul_eq_mul, sub_self, mul_zero, add_zero, Nat.cast_succ]
    rw [show θ*mean S f + (k+1:ℝ)*(2*θ^2) = θ*mean S f + k*(2*θ^2)+2*θ^2 by ring,
      exp_add (θ*mean S f + k*(2*θ^2))]
    exact le_of_eq (by ring)

theorem matching_azuma [Nonempty (Matching ι)] (hf : LipschitzSwitch f) {k : ℕ}
    (hk : Fintype.card ι = 2*k) (hp : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    uProb (fun m => t ≤ |f m - uExp f|) ≤ 2*exp (-(t^2)/(2*(4*k))) := by
  apply subgaussian (f := fun m => f m-uExp f) (by positivity) ht
  intro θ
  have h : Node (univ : Finset (Matching ι)) univ :=
    ⟨by simp, by simp, by simp⟩
  have e := exposure hf θ k h (by rwa [card_univ])
  rw [card_univ, show mean univ f = uExp f by simp [mean,uExp]] at e
  have hc : (0:ℝ) < Fintype.card (Matching ι) := by positivity
  simp only [uExp, mul_sub, exp_sub, ← sum_div]
  rw [div_le_iff₀ hc, div_le_iff₀ (exp_pos _)]
  apply e.trans
  rw [exp_add, show θ^2*(4*k)/2 = (k:ℝ)*(2*θ^2) by ring]
  unfold uExp
  exact le_of_eq (by ring)

/-- The number of matched edges with both endpoints in W. -/
def inside (W : Finset ι) (m : Matching ι) : ℝ :=
  (∑ i ∈ W, if m.val i ∈ W then (1:ℝ) else 0) / 2

omit [Fintype ι] in
theorem inside_switch (W : Finset ι) : LipschitzSwitch (inside W) := by
  intro b c m
  let T : Finset ι := {b,c,m.val b,m.val c}
  have hT : T.card ≤ 4 := by
    unfold T
    apply le_trans (card_insert_le ..)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le ..)
    exact Nat.succ_le_succ (card_le_two)
  let g (i : ι) := (if m.val i ∈ W then (1:ℝ) else 0) -
    (if (switch b c m).val i ∈ W then 1 else 0)
  have e : ∑ i ∈ W ∩ T, g i = ∑ i ∈ W, g i := by
    apply sum_subset inter_subset_left
    intro i hi h
    simp [hi,T] at h
    have neq (j : ι) (hj : i ≠ m.val j) : m.val i ≠ j := by
      intro eq
      exact hj (by rw [← eq,m.property.1])
    unfold g
    rw [unchanged m h.1 h.2.1 (neq _ h.2.2.1) (neq _ h.2.2.2),sub_self]
  unfold inside
  rw [← sub_div,abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2),← sum_sub_distrib,← e]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => by unfold g; split_ifs <;> norm_num)).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card (inter_subset_right (s₁ := W) (s₂ := T))).trans hT

theorem exp_sum {α : Type} (S : Finset α) (g : α → Ω → ℝ) :
    uExp (fun x => ∑ i ∈ S, g i x) = ∑ i ∈ S, uExp (g i) := by
  unfold uExp
  rw [sum_comm,sum_div]

/-- Uniform partner law via the same two-edge switch as in the exposure proof. -/
theorem partner [Nonempty (Matching ι)] (hab : a ≠ b) (hn : 1 < Fintype.card ι) :
    uExp (fun m : Matching ι => if m.val a = b then (1:ℝ) else 0) =
      1/((Fintype.card ι : ℝ)-1) := by
  let g (j : ι) (m : Matching ι) := if m.val a = j then (1:ℝ) else 0
  have e (j : ι) (hj : j ∈ univ.erase a) : uExp (g j) = uExp (g b) := by
    have haj := (mem_erase.mp hj).1.symm
    unfold uExp
    congr 1
    apply sum_nbij' (switch j b) (switch j b) (by simp) (by simp)
      (fun _ _ => switch_twice ..) (fun _ _ => switch_twice ..)
    intro m _
    have eq : (switch j b m).val a = b ↔ m.val a = j := by
      change Equiv.swap j b (m.val (Equiv.swap j b a)) = b ↔ _
      rw [Equiv.swap_apply_of_ne_of_ne haj hab, ← (Equiv.swap j b).eq_symm_apply]
      simp
    simp [g,eq]
  have d : (fun m : Matching ι => ∑ j ∈ univ.erase a, g j m) = fun _ => (1:ℝ) := by
    ext m
    simp [g,m.property.2 a]
  have h := exp_sum (univ.erase a) g
  rw [d,constant,sum_congr rfl e, sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Nat.cast_sub hn.le,Nat.cast_one,mul_comm] at h
  exact (eq_div_iff (by exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hn)) : (Fintype.card ι:ℝ)-1 ≠ 0)).mpr h.symm

theorem inside_mean [Nonempty (Matching ι)] (W : Finset ι) (hn : 1 < Fintype.card ι) :
    uExp (inside W) = (W.card.choose 2 : ℝ) / ((Fintype.card ι:ℝ)-1) := by
  let g (i : ι) (m : Matching ι) := if m.val i ∈ W then (1:ℝ) else 0
  have row (i : ι) (hi : i ∈ W) :
      uExp (g i) = ((W.card:ℝ)-1) * (1 / ((Fintype.card ι:ℝ)-1)) := by
    have e : g i = fun m => ∑ j ∈ W.erase i, if m.val i = j then (1:ℝ) else 0 := by
      ext m
      simp [g,m.property.2 i]
    rw [e,exp_sum]
    rw [sum_congr rfl (fun j hj => partner (mem_erase.mp hj).1.symm hn),
      sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
  have e : uExp (inside W) = uExp (fun m => ∑ i ∈ W, g i m) / 2 := by
    unfold uExp inside g
    rw [← sum_div]
    ring
  rw [e,exp_sum,sum_congr rfl row,sum_const,nsmul_eq_mul]
  rw [Nat.cast_choose_two]
  ring

theorem inside_azuma [Nonempty (Matching ι)] (W : Finset ι) {k : ℕ}
    (hk : Fintype.card ι = 2*k) (hp : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    uProb (fun m => t ≤ |inside W m - (W.card.choose 2 : ℝ) / ((Fintype.card ι:ℝ)-1)|) ≤
      2*exp (-(t^2)/(2*(4*k))) := by
  rw [← inside_mean W (by omega)]
  exact matching_azuma (inside_switch W) hk hp ht

end StsV4.Prob.Finite
end
end
