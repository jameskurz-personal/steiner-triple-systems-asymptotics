module

public import StsV4.Colour.Integral
public import StsV4.Colour.Pairing

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Colour.Cells
open Finset Real
open scoped Classical

open Palette Integral Prob.Finite
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I}

abbrev Test (I : Type) := (I × I) × (I × I)

def freq (k : ℕ) (t : Test I) : ℝ :=
  if t.1 = t.2 then 1/k else
  if t.1.1 = t.2.1 ∨ t.1.2 = t.2.2 then 0 else 1/((k:ℝ)*(k-1))

def occurs (K : V → Finset I) (v : V) (s : Equiv.Perm (K v)) (a : I × I) :=
  ∃ i : K v, ((s i).val,i.val) = a

def centered (K : V → Finset I) (t : Test I) : Statistic K :=
  fun v s => (if occurs K v s t.1 ∧ occurs K v s t.2 then 1 else 0) - freq (Fintype.card I) t

def dev (σ : Recolour K) (t : Test I) : ℝ :=
  ((cell σ t.1 ∩ cell σ t.2).card : ℝ) - Fintype.card V * freq (Fintype.card I) t

def Regular (σ : Recolour K) (w : ℝ) := ∀ t, |dev σ t| ≤ w

theorem centered_eq (σ : Recolour K) (t : Test I) :
    ∑ v, centered K t v (σ v) = dev σ t := by
  have e : (cell σ t.1 ∩ cell σ t.2) =
      univ.filter fun v => occurs K v (σ v) t.1 ∧ occurs K v (σ v) t.2 := by
    ext v
    simp only [mem_inter,mem_cell,mem_filter,mem_univ,true_and]
    rfl
  rw [dev,e]
  simp [centered,sum_sub_distrib]

omit [Fintype I] in
theorem incompatible (σ : Recolour K) {a b : I × I} (ne : a ≠ b)
    (h : a.1 = b.1 ∨ a.2 = b.2) : cell σ a ∩ cell σ b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨ha,hb⟩ := mem_inter.mp hv
  obtain ⟨i,rfl⟩ := (mem_cell σ _ _).mp ha
  obtain ⟨j,rfl⟩ := (mem_cell σ _ _).mp hb
  have e : i = j := h.elim (fun g => (σ v).injective (Subtype.ext g)) (fun g => Subtype.ext g)
  subst j
  exact ne rfl

theorem sizes {σ : Recolour K} {w : ℝ} (h : Regular σ w) (a : I × I) :
    |((cell σ a).card : ℝ) - Fintype.card V / (Fintype.card I : ℝ)| ≤ w := by
  simpa [dev,freq,div_eq_mul_inv] using h (a,a)

theorem intersection {σ : Recolour K} {w : ℝ} (h : Regular σ w)
    {a b : I × I} (e₁ : a.1 ≠ b.1) (e₂ : a.2 ≠ b.2) :
    |((cell σ a ∩ cell σ b).card : ℝ) -
      Fintype.card V / ((Fintype.card I : ℝ)*(Fintype.card I-1))| ≤ w := by
  have ne : a ≠ b := fun e => e₁ (congrArg Prod.fst e)
  simpa [dev,freq,ne,e₁,e₂,div_eq_mul_inv] using h (a,b)

section Bounds
variable {Ω J : Type} [Fintype Ω] [Fintype J]

theorem union_tail (f : Ω → J → ℝ) (w : ℝ) {z : ℝ} (hz : 0 ≤ z) (B : ℝ)
    (hp : ∀ i, uExp (fun p => exp (z*f p i)) ≤ exp B)
    (hn : ∀ i, uExp (fun p => exp (-z*f p i)) ≤ exp B) :
    uProb (fun p => ¬∀ i, |f p i| ≤ w) ≤ 2*Fintype.card J*exp (B-z*w) := by
  let g (i : J) (p : Ω) := (if w ≤ f p i then (1:ℝ) else 0) +
    (if w ≤ -f p i then 1 else 0)
  have ge (i p) : 0 ≤ g i p := by unfold g; split_ifs <;> norm_num
  have e (i : J) : uExp (g i) ≤ 2 * exp (B-z*w) := by
    have h := chernoff (fun p => f p i) w hz
    have h' := chernoff (fun p => -f p i) w hz
    have t := (h.trans (div_le_div_of_nonneg_right (hp i) (exp_pos _).le))
    have n : uExp (fun p => exp (z*(-f p i))) ≤ exp B := by simpa using hn i
    have t' := h'.trans (div_le_div_of_nonneg_right n (exp_pos _).le)
    rw [two_mul,Real.exp_sub]
    convert add_le_add t t' using 1
    simp only [uProb,uExp,g,sum_add_distrib,add_div]
  apply le_trans (b := uExp (fun p => ∑ i, g i p))
  · apply mono
    intro p
    dsimp
    split
    · rename_i h
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply le_trans _ (single_le_sum (f := fun j => g j p) (fun j _ => ge j p) (mem_univ i))
      unfold g
      rcases lt_abs.mp hi with hi|hi
      · rw [ite_eq_left hi.le]; split <;> norm_num
      · rw [ite_eq_left hi.le]; split <;> norm_num
    · exact sum_nonneg fun i _ => ge i p
  rw [Prob.Finite.exp_sum]
  apply (sum_le_sum (s := univ) (fun i _ => e i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Bounds

/-- Concentration reduced to two upper bounds on the tilted Gaussian integrals. -/
theorem cell_tail (K : V → Finset I) (B w : ℝ) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ t : Test I, ∀ u ∈ ({z,-z} : Set ℝ),
      tiltedIntegral (centered K t) u / ((Z₂ K:ℝ)/A K) ≤ exp B) :
    uProb (fun p : Double K => ¬ Regular p.1 w) ≤
      2*(Fintype.card I:ℝ)^4*exp (B-z*w) := by
  have e (t : Test I) (u : ℝ) (hu : u ∈ ({z,-z} : Set ℝ)) :
      uExp (fun p : Double K => exp (u*dev p.1 t)) ≤ exp B := by
    simpa only [← mgf_identity,centered_eq] using h t u hu
  apply (union_tail (fun p : Double K => dev p.1) w hz B
    (fun t => e t z (by simp)) (fun t => e t (-z) (by simp))).trans_eq
  simp [Test,Fintype.card_prod]
  ring

abbrev Fibre (σ : Recolour K) := {m : Matching (Stub K) // Preserves (dual σ) m}
def cond (σ : Recolour K) := uProb (fun m : Fibre σ => Simple m.val)

omit [Fintype I] in
theorem simple_mix (K : V → Finset I) : P₂ K = uExp (fun p : Double K => cond p.1) := by
  have e (σ : Recolour K) :
      ∑ _ : Fibre σ, cond σ = ∑ m : Fibre σ, if Simple m.val then (1:ℝ) else 0 := by
    by_cases h : Nonempty (Fibre σ)
    · rw [sum_const,card_univ,nsmul_eq_mul,cond,uProb,uExp,mul_div_cancel₀]
      positivity
    · let : IsEmpty (Fibre σ) := not_nonempty_iff.mp h
      simp
  have h : P₂ K = uProb (fun p : Double K => Simple p.2.val) := by
    rw [P₂,prob_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [h,uProb,uExp,uExp,Fintype.sum_sigma,Fintype.sum_sigma]
  congr 1
  exact sum_congr rfl fun σ _ => (e σ).symm

theorem double_nonempty {C L : ℕ} (hc : Class K L C) : Nonempty (Double K) := by
  have h := single_count hc
  have p : 0 < Nat.card (Single K) := by
    exact_mod_cast (show (0:ℝ) < Nat.card (Single K) by
      rw [h]
      exact_mod_cast (show 0 < B (Fintype.card I) L from pow_pos (Nat.doubleFactorial_pos _) _))
  obtain ⟨m,hm⟩ := Nat.card_pos_iff.mp p |>.1
  exact ⟨fun _ => Equiv.refl _,m,fun x => Prod.ext (hm x) (hm x)⟩

omit [Fintype I] in
lemma cond_bounds (σ : Recolour K) : 0 ≤ cond σ ∧ cond σ ≤ 1 := by
  rw [cond,prob_card]
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card (Fibre σ)) with h|h
  · simp [h]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (card_filter_le ..).trans_eq card_univ

theorem exceptional_cost {C L : ℕ} (hc : Class K L C) {w δ t : ℝ}
    (hd : 0 ≤ δ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ σ : Recolour K, Nonempty (Fibre σ) → Regular σ w → |cond σ-t| ≤ δ) :
    |P₂ K-t| ≤ δ + uProb (fun p : Double K => ¬Regular p.1 w) := by
  let : Nonempty (Double K) := double_nonempty hc
  let f (p : Double K) := cond p.1 - t
  let g (p : Double K) := δ + if ¬Regular p.1 w then 1 else 0
  have e (p : Double K) : |f p| ≤ g p := by
    unfold f g
    split
    · obtain ⟨hl,hu⟩ := cond_bounds p.1
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
    · rename_i h
      rw [add_zero]
      exact hs _ ⟨p.2⟩ (not_not.mp h)
  have a : uExp f = P₂ K-t := by
    rw [simple_mix]
    conv_rhs => rhs; rw [← constant (Ω := Double K) t]
    simp only [uExp,f,sum_sub_distrib,sub_div]
  have b : uExp g = δ + uProb (fun p : Double K => ¬Regular p.1 w) := by
    conv_rhs => lhs; rw [← constant (Ω := Double K) δ]
    simp only [uExp,g,uProb,sum_add_distrib,add_div]
    congr!
  rw [← a,← b,abs_le]
  have r := mono (f := fun p => -g p) (g := f) (fun p => (abs_le.mp (e p)).1)
  simp only [uExp,sum_neg_distrib,neg_div] at r
  exact ⟨r,mono fun p => (abs_le.mp (e p)).2⟩

def width (N : ℕ) := (N:ℝ)^((9:ℝ)/10)
def tiltSize (N : ℕ) := (N:ℝ)^(-(1:ℝ)/5)
def rate (N : ℕ) := (N:ℝ)^((7:ℝ)/10)

theorem cell_deviation (K : V → Finset I) {B : ℝ}
    (h : ∀ t : Test I, ∀ u ∈ ({tiltSize (Fintype.card V),-tiltSize (Fintype.card V)} : Set ℝ),
      tiltedIntegral (centered K t) u / ((Z₂ K:ℝ)/A K) ≤ exp B)
    (hsize : 2*(Fintype.card I:ℝ)^4 * exp B ≤ exp (rate (Fintype.card V)/2)) :
    uProb (fun p : Double K => ¬ Regular p.1 (width (Fintype.card V))) ≤
      exp (-rate (Fintype.card V)/2) := by
  by_cases hv : 0 < Fintype.card V
  · have e : tiltSize (Fintype.card V) * width (Fintype.card V) = rate (Fintype.card V) := by
      rw [tiltSize,width,rate,← Real.rpow_add (by positivity)]
      norm_num
    apply (cell_tail K B _ (by unfold tiltSize; positivity) h).trans
    rw [e,Real.exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),← Real.exp_add,
      show ∀ r : ℝ, -r/2+r = r/2 by intro; ring]
    exact hsize
  have hz : Fintype.card V = 0 := by omega
  let : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
  have hr (σ : Recolour K) : Regular σ (width (Fintype.card V)) := by
    intro t
    simp [dev,width,show ∀ a : I × I, cell σ a = ∅ from fun a =>
      eq_empty_iff_forall_notMem.mpr (fun v => isEmptyElim v)]
  simp only [uProb,uExp,hr,not_true,ite_false,sum_const_zero,zero_div]
  exact (exp_pos _).le

theorem p₂_bound {C L : ℕ} (hc : Class K L C) {δ w η : ℝ} (hd : 0 ≤ δ)
    (tail : uProb (fun p : Double K => ¬ Regular p.1 w) ≤ η)
    (simple : ∀ σ : Recolour K, Nonempty (Fibre σ) → Regular σ w →
      |cond σ - exp (-((Fintype.card I:ℝ)^2)/4)| ≤ δ * exp (-((Fintype.card I:ℝ)^2)/4)) :
    |P₂ K * exp ((Fintype.card I:ℝ)^2/4) - 1| ≤ δ + η * exp ((Fintype.card I:ℝ)^2/4) := by
  let x := (Fintype.card I:ℝ)^2/4
  have hx : 0 ≤ x := by unfold x; positivity
  have h := exceptional_cost hc (w := w) (t := exp (-x)) (δ := δ * exp (-x)) (by positivity)
    ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
    (by simp only [x,neg_div] at simple ⊢; exact simple)
  have e := mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl tail)) (exp_pos x).le
  rw [← abs_of_pos (exp_pos x),← abs_mul,abs_of_pos (exp_pos x),sub_mul,add_mul,
    mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at e
  exact e

open Pairing

lemma frac_bound {r s a c w : ℝ} (ha : 0 < a) (hw : w ≤ a/2) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hs : |s-a| ≤ w) (hr : |r-a*c| ≤ w) :
    |r/s-c| ≤ 4*w/a := by
  have sp : a/2 ≤ s := by linarith [(abs_le.mp hs).1]
  have hp : 0 < s := by linarith
  rw [show r/s-c = (r-c*s)/s by field_simp,abs_div,abs_of_pos hp]
  calc
    _ ≤ (2*w)/(a/2) := by
      refine div_le_div₀ (by linarith [abs_nonneg (s-a)]) ?_ (by positivity) sp
      obtain ⟨h₁,h₂⟩ := abs_le.mp hs
      have h₃ := mul_le_mul_of_nonneg_right h₂ hc.1
      have h₄ := mul_le_mul_of_nonneg_right h₁ hc.1
      have h₅ := mul_le_of_le_one_right ((abs_nonneg _).trans hs) hc.2
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
    _ = _ := by ring

lemma pair_bound {r s t a c w : ℝ} (ha : 0 < a) (hw : w ≤ a/2) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hs : |s-a| ≤ w) (ht : |t-a| ≤ w) (hr : |r-a*c| ≤ w)
    (hr₀ : 0 ≤ r) (hrs : r ≤ s) :
    |r*(r-1)/2/(s*t)-c^2/2| ≤ 6*(w+1)/a := by
  have sp : 0 < s := by linarith [(abs_le.mp hs).1]
  have tp : 0 < t := by linarith [(abs_le.mp ht).1]
  have rle : |r/s| ≤ 1 := by rw [abs_of_nonneg (by positivity),div_le_iff₀ sp,one_mul]; exact hrs
  have g := frac_bound ha hw hc hs hr
  have b := frac_bound ha hw hc ht hr
  have h : |(r-1)/t-c| ≤ 4*w/a + 2/a := by
    rw [show (r-1)/t-c = (r/t-c) - 1/t by ring]
    apply (abs_sub ..).trans
    rw [abs_of_pos (by positivity : 0 < 1/t)]
    exact add_le_add b ((div_le_div_iff₀ tp ha).mpr (by linarith [(abs_le.mp ht).1]))
  rw [show r*(r-1)/2/(s*t)-c^2/2 = (r/s*((r-1)/t-c)+c*(r/s-c))/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hc.1]
  apply (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) rle).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) hc.2).trans g)).trans
  field_simp
  linarith [abs_nonneg (s-a)]

lemma ordered_sum {J : Type} [Fintype J] [LinearOrder J] (g : J → J → ℝ)
    (h : ∀ i j, g i j = g j i) (d : ∀ i, g i i = 0) :
    2 * (∑ p ∈ ordered univ, g p.1 p.2) = ∑ i, ∑ j, g i j := by
  rw [two_mul]
  unfold ordered
  simp only [sum_filter,sum_product]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with e|e|e
  · simp [e,e.not_gt]
  · simp [e,d]
  · simp [e,e.not_gt,h j i]

def expected (a b : I × I) : ℝ :=
  if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then (1/((Fintype.card I:ℝ)-1))^2/2 else 0

theorem expected_sum [LinearOrder (I × I)] (hk : 2 ≤ Fintype.card I) :
    ∑ p ∈ ordered (univ : Finset ((I × I))), expected p.1 p.2 = (Fintype.card I:ℝ)^2/4 := by
  have hl : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have e (a : I × I) : ∑ b, expected a b = 1/2 := by
    have q : (univ.filter fun b : I × I => a.1 ≠ b.1 ∧ a.2 ≠ b.2) =
        (univ.erase a.1) ×ˢ (univ.erase a.2) := by ext; simp [ne_comm]
    unfold expected
    rw [← sum_filter,q,sum_const,nsmul_eq_mul,card_product,card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_univ _),card_univ,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    have hp : (Fintype.card I:ℝ)-1 ≠ 0 := by linarith
    field_simp
  have t := ordered_sum (expected (I := I)) (fun i j => by simp [expected,ne_comm])
    (fun i => by simp [expected])
  rw [sum_congr rfl (fun a _ => e a),sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul] at t
  linarith

set_option maxHeartbeats 500000 in
theorem intensity_cells [LinearOrder V] [LinearOrder (I × I)] {σ : Recolour K} {w : ℝ}
    (h : Regular σ w) (hk : 2 ≤ Fintype.card I)
    (ha : 0 < (Fintype.card V:ℝ)/Fintype.card I)
    (hw : w ≤ ((Fintype.card V:ℝ)/Fintype.card I)/2) :
    |intensity (cell σ) - (Fintype.card I : ℝ)^2/4| ≤
      ((Fintype.card (I × I)).choose 2 : ℝ) *
        (6*(w+1)/((Fintype.card V:ℝ)/Fintype.card I)) := by
  let k := (Fintype.card I : ℝ)
  have h₂ : 2 ≤ k := by unfold k; exact_mod_cast hk
  let c := 1/(k-1)
  have hc : c ∈ Set.Icc (0:ℝ) 1 := by
    have hp : 0 < k-1 := by linarith
    exact ⟨by unfold c; positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  rw [intensity,← expected_sum hk,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← card_univ,← card_product_filter_lt,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨a,b⟩ hab
  have e : a < b := (mem_filter.mp hab).2
  dsimp only
  by_cases h' : a.1 ≠ b.1 ∧ a.2 ≠ b.2
  · rw [expected,ite_eq_left h',Nat.cast_choose_two]
    exact pair_bound ha hw hc (sizes h a) (sizes h b)
      (by rw [show (Fintype.card V:ℝ)/Fintype.card I*c =
            Fintype.card V / ((Fintype.card I:ℝ)*(Fintype.card I-1)) by unfold c k; rw [← div_div]; ring]
          convert intersection h h'.1 h'.2 using 1
          congr!)
      (Nat.cast_nonneg _) (by exact_mod_cast card_le_card inter_subset_left)
  · have hn : a.1 = b.1 ∨ a.2 = b.2 := by tauto
    have h0 := (abs_nonneg _).trans (sizes h a)
    have hi : cell σ a ∩ cell σ b = ∅ := by
      convert incompatible σ e.ne hn using 1
      congr!
    rw [expected,ite_eq_right h',hi]
    simp only [card_empty,Nat.choose_eq_zero_of_lt (by decide : 0 < 2),Nat.cast_zero,zero_div,
      sub_zero,abs_zero]
    positivity

omit [Fintype V] [Fintype I] [DecidableEq I] in
lemma dual_inj (σ : Recolour K) : LocallyInjective (dual σ) := by
  intro v i j h
  exact Subtype.ext (congrArg Prod.snd h)

omit [Fintype I] in
lemma cond_card (σ : Recolour K) :
    cond σ = (Nat.card {m : Fibre σ // Simple m.val} : ℝ) / Nat.card (Fibre σ) :=
  prob_as_card _

section Conditional
variable [LinearOrder V] [LinearOrder (I × I)]

omit [Fintype I] [LinearOrder V] [LinearOrder (I × I)] in
lemma covered_cell (σ : Recolour K) : covered (dual σ) = cell σ := by
  funext p
  ext v
  rw [mem_cell,covered,mem_filter,and_iff_right (mem_univ _)]

lemma cond_eq (σ : Recolour K) : cond σ = probability (cell σ) := by
  rw [cond_card]
  apply (probability_transport (dual_inj σ)).trans
  apply congrArg probability
  convert covered_cell σ using 1
  congr!

omit [Fintype I] [LinearOrder V] [LinearOrder (I × I)] in
lemma even_cells (σ : Recolour K) (hn : Nonempty (Fibre σ)) (p : I × I) :
    Even (cell σ p).card := by
  rw [← covered_cell σ,← Fintype.card_coe]
  let : Nonempty (Matching ↥(covered (dual σ) p)) :=
    ⟨familyEquiv (dual_inj σ) (Classical.choice hn) p⟩
  by_contra h
  have e := matching_count ↥(covered (dual σ) p)
  rw [Gauss.Moments.pairs,ite_eq_right h] at e
  exact (show (0:ℝ) < Nat.card (Matching ↥(covered (dual σ) p)) by
    exact_mod_cast Nat.card_pos).ne' e

def cellError (k : ℕ) (a w : ℝ) :=
  ((k*k).choose 2 : ℝ) * (6*(w+1)/a)
def conditionalError (k : ℕ) (a w ε : ℝ) :=
  5*ε*((k:ℝ)^2/4+cellError k a w) + cellError k a w

omit [LinearOrder V] [LinearOrder (I × I)] in
theorem conditional_estimate {σ : Recolour K} {w ε : ℝ}
    (hn : Nonempty (Fibre σ)) (h : Regular σ w) (hk : 2 ≤ Fintype.card I)
    (ha : 0 < (Fintype.card V:ℝ)/Fintype.card I)
    (hw : w ≤ ((Fintype.card V:ℝ)/Fintype.card I)/2)
    (he : 4*(slack (Fintype.card (I × I)) 0 : ℝ) ≤ ε*((Fintype.card V:ℝ)/Fintype.card I))
    (ep : ε ∈ Set.Icc (0:ℝ) (1/4)) :
    0 < cond σ ∧ |log (cond σ)+(Fintype.card I:ℝ)^2/4| ≤
      conditionalError (Fintype.card I) ((Fintype.card V:ℝ)/Fintype.card I) w ε := by
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let : LinearOrder (I × I) := LinearOrder.lift' _ (Fintype.equivFin (I × I)).injective
  have m (p : I × I) : 2*(slack (Fintype.card (I × I)) 0 : ℝ) ≤ ε*(cell σ p).card := by
    have e := (abs_le.mp (sizes h p)).1
    linarith [mul_le_mul_of_nonneg_left e ep.1,mul_le_mul_of_nonneg_left hw ep.1]
  obtain ⟨a,b⟩ := independent m ep (even_cells σ hn)
  have c := intensity_cells h hk ha hw
  rw [Fintype.card_prod] at c
  rw [cond_eq]
  refine ⟨a,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp c
  have g := mul_le_mul_of_nonneg_left u (show 0 ≤ 5*ε from mul_nonneg (by norm_num) ep.1)
  unfold conditionalError cellError
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2]

end Conditional

lemma relative_error {x y δ : ℝ} (hx : 0 < x) (hd : δ ≤ 1)
    (h : |log x + y| ≤ δ) : |x-exp (-y)| ≤ 2*δ * exp (-y) := by
  have e := abs_sub_abs_le_abs_sub (exp (log x+y)-1) (log x+y)
  have g := Real.abs_exp_sub_one_sub_id_le (h.trans hd)
  have b : |exp (log x+y)-1| ≤ 2*δ := by
    nlinarith [sq_abs (log x+y),abs_nonneg (log x+y)]
  rw [show x-exp (-y) = (exp (log x+y)-1)*exp (-y) by
    rw [sub_mul,← exp_add,add_neg_cancel_right,exp_log hx,one_mul],
    abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right b (exp_pos _).le

theorem simplicity_two {C L : ℕ}
    (hc : Class K L C) {w ε η δ : ℝ} (hk : 2 ≤ Fintype.card I)
    (ha : 0 < (Fintype.card V:ℝ)/Fintype.card I)
    (hw : w ≤ ((Fintype.card V:ℝ)/Fintype.card I)/2)
    (he : 4*(slack (Fintype.card (I × I)) 0 : ℝ) ≤ ε*((Fintype.card V:ℝ)/Fintype.card I))
    (ep : ε ∈ Set.Icc (0:ℝ) (1/4))
    (hδ : conditionalError (Fintype.card I) ((Fintype.card V:ℝ)/Fintype.card I) w ε ≤ δ)
    (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (tail : uProb (fun p : Double K => ¬ Regular p.1 w) ≤ η) :
    |P₂ K * exp ((Fintype.card I:ℝ)^2/4) - 1| ≤ 2*δ + η * exp ((Fintype.card I:ℝ)^2/4) := by
  apply p₂_bound hc (mul_nonneg (by norm_num) hd.1) tail
  intro σ hn hr
  obtain ⟨p,q⟩ := conditional_estimate hn hr hk ha hw he ep
  rw [neg_div]
  exact relative_error p hd.2 (q.trans hδ)

section Centering

omit [Fintype V] in
lemma freq_range (hk : 2 ≤ Fintype.card I) (t : Test I) :
    freq (Fintype.card I) t ∈ Set.Icc (0:ℝ) 1 := by
  have h : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hp : 1 ≤ (Fintype.card I:ℝ) * (Fintype.card I-1) := by nlinarith
  unfold freq
  split_ifs
  · exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

omit [Fintype V] in
lemma centered_abs (hk : 2 ≤ Fintype.card I) (t : Test I) (v : V)
    (σ : Equiv.Perm (K v)) : |centered K t v σ| ≤ 1 := by
  obtain ⟨h,g⟩ := freq_range hk t
  rw [abs_le,centered]
  split <;> constructor <;> linarith

open Gauss.Permanent in
omit [Fintype V] in
theorem centered_mean (hk : 2 ≤ Fintype.card I) (t : Test I) (v : V) (hv : K v = univ) :
    uExp (centered K t v) = 0 := by
  let e : I → ↥(K v) := fun i => ⟨i,by simp [hv]⟩
  have ie : Function.Injective e := fun _ _ h => congrArg Subtype.val h
  have hcard : Fintype.card ↥(K v) = Fintype.card I := by rw [Fintype.card_coe,hv,card_univ]
  have hit (σ : Equiv.Perm (K v)) (a : I × I) :
      occurs K v σ a ↔ σ (e a.2) = e a.1 := by
    constructor
    · rintro ⟨i,hi⟩
      have he : i = e a.2 := Subtype.ext (congrArg Prod.snd hi)
      rw [← he]
      exact Subtype.ext (congrArg Prod.fst hi)
    · intro h
      exact ⟨e a.2,Prod.ext (congrArg Subtype.val h) rfl⟩
  let g (σ : Equiv.Perm (K v)) := if σ (e t.1.2) = e t.1.1 ∧ σ (e t.2.2) = e t.2.1
    then (1:ℝ) else 0
  have h : uExp g = freq (Fintype.card I) t := by
    by_cases ne : t.1 = t.2
    · have q := marginal (e t.2.2) (fun r => if r = e t.2.1 then (1:ℝ) else 0)
      simpa [freq,g,ne,hcard] using q
    by_cases ex : t.1.1 = t.2.1 ∨ t.1.2 = t.2.2
    · have eq : g = fun _ => 0 := by
        funext σ
        apply ite_eq_right
        rintro ⟨a,b⟩
        apply ne
        rcases ex with h|h
        · exact Prod.ext h (ie (σ.injective (a.trans ((congrArg e h).trans b.symm))))
        · exact Prod.ext (ie (a.symm.trans ((congrArg σ (congrArg e h)).trans b))) h
      simp [freq,ne,ex,eq,constant]
    have a := (not_or.mp ex).1
    have b := (not_or.mp ex).2
    have q := joint (e t.1.2) (e t.2.2)
      (fun r => if r = e t.1.1 then (1:ℝ) else 0)
      (fun r => if r = e t.2.1 then (1:ℝ) else 0) (fun he => b (ie he))
    have hne : e t.2.1 ≠ e t.1.1 := fun he => a (ie he.symm)
    have ge : g = fun σ => (if σ (e t.1.2) = e t.1.1 then (1:ℝ) else 0) *
        (if σ (e t.2.2) = e t.2.1 then 1 else 0) := by
      funext σ; simp [g,ite_and]; split_ifs <;> rfl
    rw [← ge] at q
    simp [hne,hcard] at q
    have k : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
    rw [freq,ite_eq_right ne,ite_eq_right ex]
    apply mul_left_cancel₀ (by linarith : (Fintype.card I:ℝ)-1 ≠ 0)
    rw [q]
    have hp : (0:ℝ) < Fintype.card I - (1:ℝ) := by linarith
    field_simp
  have eq : centered K t v = fun σ => g σ - freq (Fintype.card I) t := by
    ext σ
    simp only [centered,g,hit]
  rw [eq]
  have sub (a b : Equiv.Perm (K v) → ℝ) : uExp (fun σ => a σ - b σ) = uExp a - uExp b := by
    rw [uExp,uExp,uExp,sum_sub_distrib,sub_div]
  rw [sub,h,constant,sub_self]

end Centering

lemma proportion_le_one {Ω : Type} [Finite Ω] (p : Ω → Prop) :
    (Nat.card {x // p x} : ℝ) / Nat.card Ω ≤ 1 := by
  by_cases h : Nat.card Ω = 0
  · simp [h]
  have hp : (0:ℝ) < Nat.card Ω := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ hp,one_mul]
  exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The second moment inequality supplies a lower bound without local integration. -/
theorem raw_lower {C L : ℕ} (hc : Class K L C) (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K) :
    P₁ K ^ 2 ≤ raw K L := by
  have hp : 0 < meanCol K := by
    rw [(moments_exact hc).1]
    have ha : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
    have hb : 0 < B (Fintype.card I) L := pow_pos (Nat.doubleFactorial_pos _) _
    have hf : 0 < F K := Nat.doubleFactorial_pos _
    unfold prefactor
    positivity
  have hn : Nonempty (Graph K) := by
    by_contra h
    let : IsEmpty (Graph K) := not_nonempty_iff.mp h
    simp [meanCol,uExp] at hp
  have e : 1 ≤ ratio K := by
    rw [ratio,le_div_iff₀ (by positivity),one_mul]
    have h := Prob.Finite.variance (fun g : Graph K => (Palette.col K g.val:ℝ))
    rw [← sub_nonneg,meanCol,second,← h,uVar,uExp]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [(moments_exact hc).2,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos h₁),one_mul] at e
  have a : P₀ K ≤ 1 := proportion_le_one (Simple (K := K))
  have b : P₂ K ≤ 1 := proportion_le_one (fun p : Double K => Simple p.2.val)
  have r : 0 ≤ raw K L := by unfold raw; positivity
  exact e.trans (mul_le_of_le_one_right r
    ((mul_le_of_le_one_right h₀.le b).trans a))

theorem normalizer_lower {C L : ℕ} (hc : Class K L C) (hk : 2 ≤ Fintype.card I)
    (hl : 0 < L) (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K)
    (hlog : -((Fintype.card I:ℝ)^2) ≤ log (P₁ K)) :
    exp (saddle (Fintype.card I) L (D K) - 4*(Fintype.card I:ℝ)^2) ≤ (Z₂ K:ℝ) / A K := by
  have ha : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
  have hb : 0 < B (Fintype.card I) L := pow_pos (Nat.doubleFactorial_pos _) _
  have hf : 0 < F K := Nat.doubleFactorial_pos _
  have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨double_nonempty hc,inferInstance⟩
  have hr : 0 < raw K L := by unfold raw; positivity
  have k : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have l : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hd : (1:ℝ) ≤ D K := by rw [total hc,Nat.cast_mul]; nlinarith
  have e := log_le_log (sq_pos_of_pos h₁) (raw_lower hc h₀ h₁)
  rw [log_pow,raw,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow] at e
  push_cast at e
  have t := (abs_le.mp (stirling_cancel hc (by omega) hl)).2
  have g : correction (Fintype.card I) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg (by norm_num))
  have u : 1/(D K:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have w : 2*(Fintype.card I:ℝ)*(1/(L:ℝ)) ≤ 2*(Fintype.card I:ℝ) :=
    mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_div (by positivity) (by positivity)]
  nlinarith

theorem cell_exponential {C L : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K)
    (hlog : -((Fintype.card I:ℝ)^2) ≤ log (P₁ K))
    {z : ℝ} (hz : |z| ≤ 1/(8*(Fintype.card I:ℝ)^11)) (t : Test I) :
    let k := (Fintype.card I:ℝ)
    tiltedIntegral (centered K t) z / ((Z₂ K:ℝ)/A K) ≤
      exp (k^2 * log ((Fintype.card V:ℝ)+1) + 5*k^2 +
        (Fintype.card V*(17*k^3*z^2)+3*C*k^2)) := by
  have lo := normalizer_lower hc (by omega) hl h₀ h₁ hlog
  have hi := tilted_upper hc hk hl hz (f := centered K t) (centered_abs (by omega) t)
    (fun v hv => centered_mean (by omega) t v hv)
  apply (div_le_div₀ (exp_pos _).le hi (exp_pos _) lo).trans_eq
  rw [← Real.exp_sub]
  congr 1
  ring

def root (N : ℕ) := (N:ℝ)^((1:ℝ)/10)

lemma root_id (N : ℕ) : root N ^ 10 = N := by
  rw [root,← rpow_mul_natCast (by positivity)]
  norm_num

lemma width_id (N : ℕ) : width N = root N ^ 9 := by
  rw [width,root,← rpow_mul_natCast (by positivity)]
  norm_num

lemma tilt_id (N : ℕ) : tiltSize N = 1/root N ^ 2 := by
  rw [tiltSize,root,← rpow_mul_natCast (by positivity),one_div,← Real.rpow_neg (by positivity)]
  norm_num

lemma rate_id (N : ℕ) : rate N = root N ^ 7 := by
  rw [rate,root,← rpow_mul_natCast (by positivity)]
  norm_num

lemma root_range {k N : ℕ} (hr : k^100 ≤ N) : (k:ℝ)^10 ≤ root N := by
  apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by unfold root; positivity)
  rw [root_id,← pow_mul]
  exact_mod_cast hr

lemma root_log {u : ℝ} (hu : 1 ≤ u) : log (u^10+1) ≤ 11*u := by
  have hp : 0 < u := by linarith
  have g : u^10+1 ≤ 2*u^10 := by linarith [one_le_pow₀ hu (n := 10)]
  apply (log_le_log (by positivity) g).trans
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma root_scales {k u : ℝ} (hk : 152 ≤ k) (hu : k^10 ≤ u) :
    k ≤ u ∧ 1 ≤ u ∧ 100*k^7 ≤ u ∧ 1/u^2 ≤ 1/(8*k^11) := by
  have hp : 0 < k := by linarith
  have h₁ : k ≤ u := (le_self_pow₀ (by linarith : 1 ≤ k) (by decide : (10:ℕ) ≠ 0)).trans hu
  have hg : 1 ≤ u := by linarith
  have h₃ : 100 ≤ k^3 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ k) (by decide : (3:ℕ) ≠ 0)]
  refine ⟨h₁,hg,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hp.le 7)) (by rw [← pow_add]; exact hu)
  · apply one_div_le_one_div_of_le (by positivity)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hu 2)
    rw [← pow_mul,show 10*2 = 9+11 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith [le_self_pow₀ (by linarith : 1 ≤ k) (by decide : (9:ℕ) ≠ 0)]) (by positivity)

lemma root_mgf {k u c : ℝ} (hk : 152 ≤ k) (hu : k^10 ≤ u) (hc : c ≤ k) :
    2*k^4 * exp (k^2*log (u^10+1)+5*k^2+(u^10*(17*k^3*(1/u^2)^2)+3*c*k^2)) ≤
      exp (u^7/2) := by
  obtain ⟨ku,u1,hu',_⟩ := root_scales hk hu
  have kp : 0 < k := by linarith
  have up : 0 < u := by linarith
  have k1 : 1 ≤ k := by linarith
  have pow (a : ℕ) (h : a ≤ 7) : k^a ≤ k^7 := pow_le_pow_right₀ k1 h
  have h1 : 2*k^4 ≤ exp (u^7/4) := by
    apply le_trans _ (add_one_le_exp _)
    linarith [pow 4 (by decide),le_self_pow₀ u1 (by decide : (7:ℕ) ≠ 0)]
  have h2 : k^2*log (u^10+1)+5*k^2+(u^10*(17*k^3*(1/u^2)^2)+3*c*k^2) ≤ u^7/4 := by
    rw [show u^10*(17*k^3*(1/u^2)^2) = 17*k^3*u^6 by field_simp]
    have h₀ : k^2 ≤ k^3*u^6 := by
      rw [show k^3*u^6 = k^2*(k*u^6) by ring]
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le k1 (one_le_pow₀ u1))
    have h₁ : k^2*log (u^10+1) ≤ 11*k^3*u^6 := by
      apply (mul_le_mul_of_nonneg_left (root_log u1) (sq_nonneg k)).trans
      have g := mul_le_mul_of_nonneg_left (le_self_pow₀ u1 (by decide : (6:ℕ) ≠ 0))
        (sq_nonneg k)
      linarith [mul_le_mul_of_nonneg_right (show k^2 ≤ k^3 from
        pow_le_pow_right₀ k1 (by decide)) (pow_nonneg up.le 6)]
    have h₃ : 3*c*k^2 ≤ 3*k^3*u^6 := by
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg k),
        le_mul_of_one_le_right (show 0 ≤ k^3 by positivity) (one_le_pow₀ u1 (n := 6))]
    have h₄ : 144*k^3 ≤ u := by
      have g : (144:ℝ) ≤ k^7 := by linarith [le_self_pow₀ k1 (by decide : (7:ℕ) ≠ 0)]
      exact (mul_le_mul_of_nonneg_right g (pow_nonneg kp.le 3)).trans (by rw [← pow_add]; exact hu)
    linarith [mul_le_mul_of_nonneg_right h₄ (pow_nonneg up.le 6)]
  apply (mul_le_mul h1 (exp_le_exp.mpr h2) (exp_pos _).le (exp_pos _).le).trans_eq
  rw [← exp_add]; congr 1; ring

/-- Lemma 5.4. All single cells and all intersections simultaneously. -/
theorem cell_concentration {C L : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K) (hlog : -((Fintype.card I:ℝ)^2) ≤ log (P₁ K)) :
    uProb (fun p : Double K => ¬Regular p.1 (width (Fintype.card V))) ≤
      exp (-rate (Fintype.card V)/2) := by
  let n := Fintype.card V
  let k := (Fintype.card I:ℝ)
  have kt : 152 ≤ k := by unfold k; exact_mod_cast hk
  have ht := (root_scales kt (root_range hr)).2.2.2
  have z : 0 ≤ tiltSize n := by unfold tiltSize; positivity
  apply cell_deviation K (B := k^2*log ((n:ℝ)+1)+5*k^2+((n:ℝ)*(17*k^3*tiltSize n^2)+3*C*k^2))
  · intro t u hu
    have e : |u| = tiltSize n := by
      rcases hu with e|e
      · rw [show u = tiltSize n from e,abs_of_nonneg z]
      · rw [show u = -tiltSize n from e,abs_neg,abs_of_nonneg z]
    have e' : u^2 = tiltSize n^2 := by rw [← sq_abs,e]
    have q := cell_exponential hc hk hl h₀ h₁ hlog (z := u) (by rw [e,tilt_id]; exact ht) t
    rw [e'] at q
    exact q
  · have g := root_mgf kt (root_range hr) (show (C:ℝ) ≤ k by unfold k; exact_mod_cast hC)
    rw [root_id] at g
    rw [rate_id,tilt_id]
    exact g

lemma cell_scales {n : ℕ} {u : ℝ} (hk : (152:ℝ) ≤ n) (hu : (n:ℝ)^10 ≤ u) :
    let k := (n:ℝ)
    let a := u^10/k
    u^9 ≤ a/2 ∧ 4*(slack (n*n) 0 : ℝ) ≤ 1/k^6*a ∧
      conditionalError n a (u^9) (1/k^6) ≤ 1/(8*k^2) ∧
      exp (-(u^7)/2) * exp (k^2/4) ≤ 1/(8*k^2) := by
  let k := (n:ℝ)
  obtain ⟨ku,u1,hu',_⟩ := root_scales hk hu
  have kp : 0 < k := by unfold k; linarith
  have up : 0 < u := by linarith
  have k1 : 1 ≤ k := by unfold k; linarith
  change 100*k^7 ≤ u at hu'
  have kg : 100*k^2 ≤ u := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ k1 (by decide : 2 ≤ 7)) (by norm_num : (0:ℝ) ≤ 100)).trans hu'
  have h : 152 ≤ k := hk
  have hc : cellError n (u^10/k) (u^9) ≤ 1/(16*k^2) := by
    unfold cellError
    rw [Nat.cast_choose_two,Nat.cast_mul]
    change (k*k*(k*k-1)/2) * (6*(u^9+1)/(u^10/k)) ≤ _
    have g : k*k*(k*k-1)/2 ≤ k^4/2 := by nlinarith [sq_nonneg k]
    apply (mul_le_mul g (show 6*(u^9+1)/(u^10/k) ≤ 6*(u^9+u^9)/(u^10/k) by
      gcongr; exact one_le_pow₀ u1) (by positivity) (by positivity)).trans
    field_simp
    nlinarith [pow_nonneg kp.le 7]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · change u^9 ≤ u^10/k/2
    field_simp
    nlinarith
  · unfold slack cost
    push_cast
    change 4*(2+2*(k*k)+0+0+4) ≤ 1/k^6*(u^10/k)
    have m : k^2 ≤ u^9 := (pow_le_pow_left₀ kp.le ku 2).trans (pow_le_pow_right₀ u1 (by decide))
    have l := mul_le_mul hu' m (sq_nonneg k) up.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ k^2 from one_le_pow₀ k1)
      (pow_nonneg kp.le 7)]
  · change conditionalError n (u^10/k) (u^9) (1/k^6) ≤ 1/(8*k^2)
    have hl : 1/(16*k^2) ≤ k^2/4 := by
      field_simp
      linarith [le_self_pow₀ k1 (by decide : (4:ℕ) ≠ 0)]
    unfold conditionalError
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hc.trans hl)) (by positivity)) hc)
    change 5*(1/k^6)*(k^2/4+k^2/4)+1/(16*k^2) ≤ _
    field_simp
    nlinarith
  · rw [← exp_add,show -(u^7)/2 + (n:ℝ)^2/4 = -(u^7/2-k^2/4) by unfold k; ring,exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by positivity)]
    apply le_trans _ (add_one_le_exp _)
    change 8*k^2 ≤ u^7/2 - k^2/4+1
    linarith [le_self_pow₀ u1 (by decide : (7:ℕ) ≠ 0),sq_nonneg k]

lemma log_relative {x t k : ℝ} (hk : 2 ≤ k)
    (h : |x*exp t-1| ≤ 1/(2*k^2)) :
    0 < x ∧ |log x+t| ≤ 1/(k-1)^2 := by
  have kp : 0 < k := by linarith
  have kp' : 0 < k-1 := by linarith
  let y := x*exp t
  have ht : 1/(2*k^2) ≤ 1/2 := by field_simp; nlinarith
  have hy : 1/2 ≤ y := by unfold y; linarith [(abs_le.mp h).1]
  have hp : 0 < y := by linarith
  have hx : 0 < x := pos_of_mul_pos_left hp (exp_pos _).le
  refine ⟨hx,?_⟩
  have e : log x+t = log y := by unfold y; rw [log_mul hx.ne' (exp_pos t).ne',log_exp]
  rw [e]
  apply le_trans _ (show 1/k^2 ≤ 1/(k-1)^2 by gcongr; linarith)
  change |y-1| ≤ _ at h
  rw [abs_le]
  have l := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at l
  have u := log_le_sub_one_of_pos hp
  have hh : 1/(2*k^2) = (1/k^2)/2 := by ring
  rw [hh] at h
  have g : y⁻¹-1 ≤ 1/k^2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul]
    linarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_left hy (show 0 ≤ 1/k^2 by positivity)]
  constructor <;> linarith [(abs_le.mp h).2,show 0 ≤ 1/k^2 by positivity]

theorem p₂_estimate {C L : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K) (hlog : -((Fintype.card I:ℝ)^2) ≤ log (P₁ K)) :
    0 < P₂ K ∧ |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  let k := (Fintype.card I:ℝ)
  have h : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have kt : 152 ≤ k := h
  have kp : 0 < k := by linarith
  have tail := cell_concentration hc hk hl hC hr h₀ h₁ hlog
  obtain ⟨a,b,c,d⟩ := cell_scales h (root_range hr)
  rw [root_id,← width_id] at a
  rw [root_id,← Fintype.card_prod] at b
  rw [root_id,← width_id] at c
  rw [← rate_id] at d
  have hv : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hr
  have g := simplicity_two hc (by omega) (by positivity) a b
    ⟨by positivity,by field_simp; linarith [le_self_pow₀ (by linarith : (1:ℝ) ≤ k) (by decide : (6:ℕ) ≠ 0)]⟩ c ⟨by positivity,by field_simp; nlinarith⟩ tail
  apply log_relative (by linarith)
  apply g.trans
  apply (add_le_add le_rfl d).trans
  field_simp
  norm_num

end StsV4.Colour.Cells
end
end
