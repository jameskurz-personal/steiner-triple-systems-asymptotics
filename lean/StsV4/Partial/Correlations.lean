module

public import StsV4.Partial.ManyPaths

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Correlations

open Finset PathFlips Prob.Finite Loop Typical PathCount Filter
open scoped Classical

variable {N l j m : ℕ} {κ : ℝ}

open Leading Rare
open PathFlips.Tilt in
theorem mean_leave [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (e : Pair N) : uExp (leave (l := l) e) = density N l := by
  have : Nonempty (Pair N) := ⟨e⟩
  let c (i : Pair N) : ℝ := if i = e then 1 else 0
  have hc (i) : |c i| ≤ 1 := by unfold c; split <;> norm_num
  have eq := mean (by intro i x; unfold leave; split <;> norm_num)
    (leave_count hn (l := l)) (packing_exchange hc) hp.le
  simpa [stat,center,c,uExp] using eq

lemma empty_phi [Nonempty (Level N l)] : Phi l (∅ : Graph N) = 1 := by
  unfold Phi mon
  simpa using (constant (Ω := Level N l) 1)

lemma single_phi [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (e : Pair N) : Phi l {e} = 0 := by
  have h := linear (density N l)⁻¹ (-1) (leave (l := l) e) (fun _ => 1)
  rw [mean_leave hn hp,constant,inv_mul_cancel₀ hp.ne'] at h
  unfold Phi mon
  simpa [theta,div_eq_mul_inv,mul_comm,sub_eq_add_neg] using h

def Large (N l : ℕ) (κ : ℝ) := (N:ℝ)^κ ≤ h N l

theorem prepare (hk : 0 < κ) (ku : κ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
      4 ≤ N ∧ Nonempty (Level N l) ∧ Nonempty (Level N (l+1)) ∧
      0 < density N (l+1) ∧ 0 ≤ q N l ∧ q N l ≤ 1 ∧
      |omegaStep N l| * N ≤ 12 ∧ |ν N| * N ≤ 12 := by
  filter_upwards [eventual_size hk ku 0,eventually_ge_atTop 6] with N s hn
  intro l hh
  have n : (6:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have nm : 0 < (N:ℝ)-1 := by linarith
  have nd : 0 < (N:ℝ)-2 := by linarith
  have hh' : High N (l+1) κ := by
    have e : h N (l+1) = h N l - 6/N := by
      unfold h
      rw [(densities N l).1,stepSize]
      field_simp
    unfold High
    rw [e]
    unfold Large at hh
    linarith [s.2.1,(div_le_one np).mpr n]
  have a := (s.mono hh' (Nat.le_succ _)).1
  obtain ⟨p,u,_⟩ := s.pos a
  have v := (s.pos hh').1
  refine ⟨s.1,s.nonempty a,s.nonempty hh',v,by unfold q; linarith,by unfold q; linarith,?_,?_⟩
  · have e : density N l - density N (l+1) = stepSize N := by linarith [(densities N l).1]
    have w : 1 ≤ density N (l+1)*((N:ℝ)-1) := by
      change 1 ≤ h N (l+1)
      unfold High at hh'
      linarith [s.2.1]
    rw [omegaStep,e,stepSize,abs_of_pos (by positivity)]
    field_simp
    linarith
  rw [ν,abs_of_pos (by positivity)]
  field_simp
  linarith

def budget (m : ℕ) : ℝ := 16 + 2^(2*m+3) + 2*m

lemma scalar_bound {r : ℚ} (hr : Scalar m r) : |(r:ℝ)| ≤ budget m := by
  have a : (0:ℝ) ≤ 2^(2*m+3) := by positivity
  have b := Nat.cast_nonneg (α := ℝ) m
  unfold budget
  rcases hr with rfl|rfl|⟨d,_,rfl⟩|⟨v,d,hv,hd,rfl⟩|⟨d,_,rfl⟩
  · norm_num; linarith
  · norm_num; linarith
  · push_cast
    rw [abs_of_pos (by positivity)]
    have := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ d+1 by simp)
    linarith
  · push_cast
    have c : (v:ℝ) ≤ 2*m := by exact_mod_cast hv
    have u : (d:ℝ) ≤ 3 := by exact_mod_cast hd
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) v]
  · simp only [Rat.cast_pow,Rat.cast_neg,Rat.cast_one,abs_pow,abs_neg,abs_one,one_pow]
    linarith

variable {k i H : ℕ} {x C : ℝ}

lemma rem_bound {b : Bool} (n : (1:ℝ) ≤ N)
    (q₀ : 0 ≤ q N l) (q₁ : q N l ≤ 1) (om : |omegaStep N l| * N ≤ 12)
    (nu : |ν N| * N ≤ 12) (hc : 0 ≤ C)
    (atoms : ∀ (G : Graph N), G.card ≤ m+3 → ∀ d : ℕ,
      m+1 ≤ G.card ∨ (1 ≤ d ∧ m ≤ G.card+3*d) →
      |Phi l G| * (N:ℝ)^(k-d) ≤ C)
    (r : Rem N l m b i j H x) :
    |x| * (N:ℝ)^(k-(i+j)) ≤ budget m^H*C := by
  have bb : 12 ≤ budget m := by
    unfold budget
    linarith [show (0:ℝ) ≤ 2^(2*m+3) by positivity, Nat.cast_nonneg (α := ℝ) m]
  have bp : 1 ≤ budget m := by linarith
  have bp' : 0 ≤ budget m := by linarith
  have inc {a c : ℕ} (h : a ≤ c) : budget m^a*C ≤ budget m^c*C :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bp h) hc
  have times {y z : ℝ} {d u : ℕ} (hy : |y| ≤ budget m)
      (hz : |z| * (N:ℝ)^d ≤ budget m^u*C) :
      |y*z| * (N:ℝ)^d ≤ budget m^(u+1)*C := by
    rw [abs_mul,mul_assoc,pow_succ',mul_assoc]
    exact mul_le_mul hy hz (by positivity) bp'
  have pay {y z : ℝ} {d u : ℕ} (hy : |y| * N ≤ 12)
      (hz : |z| * (N:ℝ)^(k-(d+1)) ≤ budget m^u*C) :
      |y*z| * (N:ℝ)^(k-d) ≤ budget m^(u+1)*C := by
    rw [abs_mul,pow_succ',mul_assoc (budget m)]
    apply le_trans _ (mul_le_mul (hy.trans bb) hz (by positivity) bp')
    rw [show |y| * N * (|z| * (N:ℝ)^(k-(d+1))) = |y| * |z| * (N:ℝ)^(k-(d+1)+1) by
      rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n (by omega)) (by positivity)
  induction r with
  | zero => rw [abs_zero,zero_mul]; positivity
  | atom G cap grade =>
    exact (atoms G cap _ (by omega)).trans (le_mul_of_one_le_left hc (one_le_pow₀ bp))
  | pad _ h ih => exact ih.trans (inc h)
  | @add i j a d x y _ _ ih ig =>
    apply (mul_le_mul_of_nonneg_right (abs_add_le x y) (by positivity : 0 ≤ (N:ℝ)^(k-(i+j)))).trans
    rw [add_mul,pow_succ',mul_assoc]
    refine (add_le_add (ih.trans (inc (le_max_left a d))) (ig.trans (inc (le_max_right a d)))).trans ?_
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | @sum i j a α s f cap _ ih =>
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ (N:ℝ)^(k-(i+j)))).trans
    rw [sum_mul,pow_succ',mul_assoc]
    apply (sum_le_sum ih).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (s.card:ℝ) ≤ 2^(2*m+3) := by exact_mod_cast cap
    unfold budget
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | neg _ ih => rw [abs_neg]; exact ih.trans (inc (Nat.le_succ _))
  | rat r h _ ih => exact times (scalar_bound h) ih
  | timesQ _ ih => exact times (by rw [abs_of_nonneg q₀]; linarith) ih
  | @om i j _ _ _ ih =>
    rw [show i+1+j = i+j+1 by omega] at ih
    exact pay om ih
  | nu _ ih => exact pay nu ih
  | div1 _ _ ih =>
    rw [div_eq_inv_mul]
    exact times (by rw [abs_of_pos (by positivity)]; exact (inv_le_one_of_one_le₀ (by linarith)).trans bp) ih
  | div2 _ _ ih =>
    rw [div_eq_inv_mul]
    exact times (by rw [abs_of_pos (by positivity)]; exact (inv_le_one_of_one_le₀ (by linarith)).trans bp) ih

def Bound (κ : ℝ) (m k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
    ∀ G : Graph N, G.card = m → |Phi l G| * (N:ℝ)^k ≤ C

lemma uniformize (a : ℕ → ℕ) (ha : ∀ r, Bound κ r (a r)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
      ∀ G : Graph N, G.card ≤ M → |Phi l G| * (N:ℝ)^(a G.card) ≤ C := by
  induction M with
  | zero =>
    obtain ⟨C,hc,h⟩ := ha 0
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with N hN
    intro l hl G hG
    rw [show G.card = 0 by omega]
    exact hN l hl G (by omega)
  | succ M ih =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨D,hd,g⟩ := ha (M+1)
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [h,g] with N hN gN
    intro l hl G hG
    by_cases u : G.card ≤ M
    · exact (hN l hl G u).trans (by linarith)
    have eq : G.card = M+1 := by omega
    rw [eq]
    exact (gN l hl G eq).trans (by linarith)

open ManyPaths

lemma crude [Nonempty (Level N l)] (s : TypicalSize N κ m) (hl : High N l κ)
    (G : Graph N) (hg : G.card = m) : |Phi l G| ≤ 2^m * 2^m := by
  have e (P : Level N l) : mon (density N l) G P =
      ∑ F ∈ G.powerset, hat P F * (-1:ℝ)^(G \ F).card := by
    unfold mon hat
    simpa only [add_assoc,add_comm (1:ℝ),neg_add_cancel,add_zero,prod_const] using
      (prod_add (s := G) (fun e => 1+theta (density N l) P e) (fun _ => (-1 : ℝ)))
  rw [Phi,show mon (density N l) G (l := l) = _ from funext e,exp_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← hg]
  have cp : (G.powerset.card:ℝ) = 2^G.card := by simp
  nth_rw 1 [← cp]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro F hF
  have c := card_le_card (mem_powerset.mp hF)
  have a : uExp (fun P : Level N l => hat P F * (-1:ℝ)^(G \ F).card) =
      rho l F * (-1:ℝ)^(G \ F).card := by
    rw [← hat_mean,uExp,uExp,← sum_mul]
    ring
  rw [a,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,rho]
  have hp := (s.pos hl).1
  have z : 0 ≤ prob l F := by rw [prob,prob_card]; positivity
  rw [abs_of_nonneg (by positivity)]
  have b := (s.prob_bounds hl F (by omega)).1
  rw [mul_pow,← div_le_iff₀ (by positivity)] at b
  exact b.trans (pow_le_pow_right₀ (by norm_num) c)

theorem bound_zero (hk : 0 < κ) (ku : κ < 1) (m : ℕ) : Bound κ m 0 := by
  refine ⟨2^m * 2^m,by positivity,?_⟩
  filter_upwards [eventual_size hk ku m] with N s
  intro l hl G hg
  have hi : High N l κ := (half_le_self (by positivity : 0 ≤ (N:ℝ)^κ)).trans hl
  have := s.nonempty hi
  simpa using crude s hi G hg

def β (m : ℕ) := (m+2)/3

lemma promote (hk : 0 < κ) (ku : κ < 1) (hm : k+1 ≤ β m)
    (low : ∀ r, Bound κ r (min k (β r)))
    (high : ∀ r, m < r → Bound κ r (k+1)) :
    Bound κ m (k+1) := by
  let a (r : ℕ) := if m < r then k+1 else min k (β r)
  have h (r) : Bound κ r (a r) := by
    unfold a
    split
    · exact high _ (by assumption)
    exact low _
  obtain ⟨C,hc,hC⟩ := uniformize a h (m+3)
  have bp : 0 ≤ budget m := by unfold budget; positivity
  refine ⟨budget m^(4*m+72)*C,by positivity,?_⟩
  filter_upwards [hC,prepare hk ku,eventually_ge_atTop (2*m+1)] with N c s n
  intro l hl G hg
  obtain ⟨n₀,ne,ne',p,q₀,q₁,o,u⟩ := s l hl
  have n' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold β at hm
  by_cases h1 : m = 1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp (hg.trans h1)
    rw [single_phi (by omega) (positive (by omega) p),abs_zero,zero_mul]
    positivity
  have inv := inversion_graph p G hg (by omega) n
  refine rem_bound (k := k+1) n' q₀ q₁ o u hc ?_ inv
  intro F cf d g
  have e : k+1-d ≤ a F.card := by
    unfold a β
    split <;> omega
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n' e) (abs_nonneg _)).trans (c l hl F cf)

/-- Only the tail of Proposition 3.8 is needed at each fixed order. -/
def Tail (κ : ℝ) := ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, Bound κ m k

theorem bootstrap (hk : 0 < κ) (ku : κ < 1) (tail : Tail κ) (k m : ℕ) :
    Bound κ m (min k (β m)) := by
  induction k generalizing m with
  | zero => simpa using bound_zero hk ku m
  | succ k ih =>
    obtain ⟨M,hM⟩ := tail (k+1)
    suffices ∀ d r : ℕ, M ≤ r+d → Bound κ r (min (k+1) (β r)) from
      this M m (by omega)
    intro d
    induction d with
    | zero =>
      intro r hr
      by_cases h : k+1 ≤ β r
      · rw [min_eq_left h]
        exact hM r (by omega)
      rw [show min (k+1) (β r) = min k (β r) by omega]
      exact ih r
    | succ d step =>
      intro r hr
      by_cases h : k+1 ≤ β r
      · rw [min_eq_left h]
        apply promote hk ku h ih
        intro t ht
        have e : k+1 ≤ β t := by unfold β at *; omega
        simpa only [min_eq_left e] using step t (by omega)
      rw [show min (k+1) (β r) = min k (β r) by omega]
      exact ih r

theorem size_of_tail (hk : 0 < κ) (ku : κ < 1) (tail : Tail κ) (m : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Large N l κ →
      ∀ G : Graph N, G.card = m → |Phi l G| ≤ C/(N:ℝ)^β m := by
  obtain ⟨C,_,h⟩ := bootstrap hk ku tail (β m) m
  obtain ⟨N₀,e⟩ := eventually_atTop.mp h
  refine ⟨C,max N₀ 1,fun N hn l hl G hg => ?_⟩
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [le_div_iff₀ (by positivity)]
  simpa using e N (by omega) l hl G hg

def Covered (P : Level N l) (G : Graph N) := ∀ e ∈ G, ∃ t ∈ P.val, e.val ⊆ t

def allCovered (l : ℕ) (G : Graph N) := uProb fun P : Level N l => Covered P G

lemma erase_cover (G : Graph N) (t : Finset (Fin N)) (cl : 0 < Rare.count N l) :
    uProb (fun P : Level N (l+1) => t ∈ P.val ∧ Covered P G) ≤
      Rare.count N l / Rare.count N (l+1) * allCovered l (G \ edges t) := by
  let A := univ.filter fun P : Level N (l+1) => t ∈ P.val ∧ Covered P G
  let B := univ.filter fun P : Level N l => Covered P (G \ edges t)
  have maps (Q : Level N (l+1)) (hq : Q ∈ A) : Q.val.erase t ∈ B.image Subtype.val := by
    obtain ⟨h,hf⟩ := (mem_filter.mp hq).2
    have p := Q.property.1
    let P : Level N l := ⟨Q.val.erase t,⟨fun _ m => p.1 _ (mem_of_mem_erase m),
      fun _ m _ k => p.2 _ (mem_of_mem_erase m) _ (mem_of_mem_erase k)⟩,
      by rw [card_erase_of_mem h,Q.property.2,Nat.add_sub_cancel]⟩
    refine mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro e he
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp he
    obtain ⟨u,hu,hu'⟩ := hf e a
    exact ⟨u,mem_erase.mpr ⟨by rintro rfl; exact b (edges_mem.mpr hu'),hu⟩,hu'⟩
  have le : A.card ≤ B.card := by
    apply le_trans _ (card_image_le (f := Subtype.val))
    refine card_le_card_of_injOn (fun Q : Level N (l+1) => Q.val.erase t) (fun Q h => maps Q h) ?_
    intro U u V v e
    have a := congrArg (insert t) e
    exact Subtype.ext ((insert_erase (mem_filter.mp u).2.1).symm.trans
      (a.trans (insert_erase (mem_filter.mp v).2.1)))
  rw [allCovered,prob_card,prob_card]
  have eq : Rare.count N l / Rare.count N (l+1) * ((B.card:ℝ) / Rare.count N l) =
      (B.card:ℝ) / Rare.count N (l+1) := by
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ cl.ne']
  apply le_trans (b := (B.card:ℝ) / Rare.count N (l+1))
  · convert! div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le)
      (by unfold Rare.count; positivity : 0 ≤ Rare.count N (l+1)) using 1
    unfold A Rare.count
    congr!
  convert! eq.ge using 1

lemma covered_bound {s : ℝ} (hs : 0 < s) (su : s ≤ 1)
    (size : TypicalSize N κ m) (hl : High N l κ) (hu : q N l ≤ s^3)
    (lo : 1/2 ≤ density N l) (G : Graph N) :
    allCovered l G ≤ 32^G.card*s^G.card := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := size.1; omega)
  induction l generalizing G with
  | zero =>
    have ne := size.nonempty hl
    rcases G.eq_empty_or_nonempty with e|⟨f,hf⟩
    · subst G
      simp [allCovered,Covered,uProb,constant]
    have e (P : Level N 0) : ¬Covered P G := by
      intro h
      obtain ⟨t,ht,_⟩ := h f hf
      rw [card_eq_zero.mp P.property.2] at ht
      contradiction
    simp [allCovered,uProb,e,uExp]
    positivity
  | succ l ih =>
    have ne := size.nonempty hl
    rcases G.eq_empty_or_nonempty with e|⟨f,hf⟩
    · subst G
      simp [allCovered,Covered,uProb,constant]
    obtain ⟨hl',pl⟩ := size.mono hl (Nat.le_succ l)
    have ne' := size.nonempty hl'
    have lp : 0 < Rare.count N l := by unfold Rare.count; positivity
    let T := (triangles N).filter fun t => f.val ⊆ t
    have a (P : Level N (l+1)) (h : Covered P G) : ∃ t ∈ T, t ∈ P.val ∧ Covered P G := by
      obtain ⟨t,ht,m⟩ := h f hf
      exact ⟨t,mem_filter.mpr ⟨blocks_subset P ht,m⟩,ht,h⟩
    have b (t) (ht : t ∈ T) :
        uProb (fun P : Level N (l+1) => t ∈ P.val ∧ Covered P G) ≤
          (32^G.card*s^G.card)/N := by
      have sub : (G \ edges t).card < G.card :=
        card_lt_card ⟨sdiff_subset,fun h =>
          (Finset.mem_sdiff.mp (h hf)).2 (edges_mem.mpr (mem_filter.mp ht).2)⟩
      have rem : G.card ≤ 3+(G \ edges t).card := by
        have u := card_sdiff_add_card_inter G (edges t)
        have v := card_le_card (inter_subset_right (s₁ := G) (s₂ := edges t))
        rw [show (edges t).card = 3 from pairs_in _ (triangle_mem.mp (mem_filter.mp ht).1)] at v
        omega
      have ip := ih hl' (by unfold Loop.q at *; linarith) (lo.trans pl) (G \ edges t)
      have rp : Rare.count N l/Rare.count N (l+1) ≤ 32*s^3/N := by
        apply (Rare.ratio_bound size hl).trans
        have h₀ : 0 < density N l := by linarith
        rw [div_le_div_iff₀ (by positivity) np]
        have pc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (lo.trans pl) 3
        apply le_trans (b := 4*s^3*N)
        · gcongr
        nlinarith [mul_le_mul_of_nonneg_left pc (show 0 ≤ s^3*(N:ℝ) by positivity)]
      have p : 0 ≤ allCovered l (G \ edges t) := by rw [allCovered,prob_card]; positivity
      apply (erase_cover G t lp).trans
      apply (mul_le_mul rp ip p (by positivity)).trans
      rw [div_mul_eq_mul_div,mul_mul_mul_comm,← pow_add,← pow_succ']
      exact div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) sub)
        (pow_le_pow_of_le_one hs.le su rem) (by positivity) (by positivity)) np.le
    apply (prob_mono a).trans
    apply (Typical.union_le T (fun t P => t ∈ P.val ∧ Covered P G) _ b).trans
    rw [sum_const,nsmul_eq_mul,show T.card = N-2 from through f]
    have z : ((N-2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
    apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 32^G.card*s^G.card/N)).trans
    rw [mul_div_cancel₀ _ np.ne']

lemma sparse_phi {s : ℝ} (hs : 0 < s) (su : s ≤ 1)
    (size : TypicalSize N κ m) (hl : High N l κ) (hu : q N l ≤ s^3)
    (lo : 1/2 ≤ density N l) (G : Graph N) :
    |Phi l G| ≤ 64^G.card*s^G.card := by
  have hp := (size.pos hl).1
  have hq : 0 ≤ q N l := sub_nonneg.mpr (size.pos hl).2.1
  let X (P : Level N l) (e : Pair N) : ℝ := if ∃ t ∈ P.val, e.val ⊆ t then 1 else 0
  have b (P : Level N l) (e : Pair N) :
      |theta (density N l) P e| ≤ X P e + 32*s := by
    unfold theta leave X
    split
    · rw [zero_div,zero_sub,abs_neg,abs_one]; linarith
    unfold Loop.q at hq
    rw [zero_add,div_sub_one hp.ne',abs_div,abs_of_nonneg hq,abs_of_pos hp,div_le_iff₀ hp]
    change q N l ≤ _
    nlinarith [hu.trans (pow_le_of_le_one hs.le su (by decide))]
  have prod (P : Level N l) (F : Graph N) :
      (∏ e ∈ F, X P e) = if Covered P F then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun e he => ite_eq_left (h e he)
    rename_i h
    unfold Covered at h
    push Not at h
    obtain ⟨e,he,nh⟩ := h
    exact prod_eq_zero he (ite_eq_right (by simpa using nh))
  have le (P : Level N l) : |mon (density N l) G P| ≤
      ∑ F ∈ G.powerset, (if Covered P F then (1:ℝ) else 0)*(32*s)^(G \ F).card := by
    rw [mon,abs_prod]
    apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun e _ => b P e)).trans
    rw [prod_add]
    simp only [prod,prod_const,le_refl]
  have a : |Phi l G| ≤ uExp (fun P : Level N l => |mon (density N l) G P|) := by
    rw [Phi,uExp,uExp,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  apply (a.trans (Prob.Finite.mono le)).trans
  rw [Prob.Finite.exp_sum]
  apply le_trans (b := ∑ _ ∈ G.powerset, (32*s)^G.card)
  · apply sum_le_sum
    intro F hF
    have e := covered_bound hs su size hl hu lo F
    rw [← mul_pow] at e
    have u := mul_le_mul_of_nonneg_right e (show 0 ≤ (32*s)^(G \ F).card by positivity)
    rw [← pow_add,add_comm F.card,card_sdiff_of_subset (mem_powerset.mp hF),
      Nat.sub_add_cancel (card_le_card (mem_powerset.mp hF))] at u
    unfold allCovered uProb uExp at u
    rw [uExp,← sum_mul,mul_div_right_comm]
    convert u using 1
    congr!
    exact card_sdiff_of_subset (mem_powerset.mp hF)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,← mul_pow]
  exact le_of_eq (by ring)

section Pools
variable {t D : ℝ} {good : Level N l → Prop}
variable {ι : Type} [Fintype ι] {Ω : Type} [Fintype Ω] {s : ℝ}

lemma mean_comm (f : ι → Ω → ℝ) :
    uExp (fun i => uExp (f i)) = uExp (fun P => uExp (fun i => f i P)) := by
  simp only [uExp,← sum_div]
  rw [sum_comm,div_right_comm]

lemma abs_mean {f : Ω → ℝ} : |uExp f| ≤ uExp (fun P => |f P|) := by
  rw [uExp,uExp,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

lemma abs_const [Nonempty Ω] {f : Ω → ℝ} {a : ℝ} (h : ∀ P, |f P| ≤ a) : |uExp f| ≤ a :=
  abs_mean.trans ((Prob.Finite.mono h).trans (constant a).le)

lemma mean_prod [DecidableEq ι] (f : ι → Fin k → ℝ) :
    (∏ i, uExp (f i)) = uExp (fun z : ι → Fin k => ∏ i, f i (z i)) := by
  simp only [uExp,prod_div_distrib,Fintype.prod_sum (κ := fun _ => Fin k),prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]

lemma mean_prod_sub [DecidableEq ι] [NeZero k] (f : ι → Fin k → ℝ) (I : Finset ι) :
    (∏ i ∈ I, uExp (f i)) = uExp (fun z : ι → Fin k => ∏ i ∈ I, f i (z i)) := by
  let g (i : ι) (a : Fin k) := if i ∈ I then f i a else 1
  have e (i) : uExp (g i) = if i ∈ I then uExp (f i) else 1 := by
    by_cases h : i ∈ I
    · simp [show g i = f i from funext fun a => ite_eq_left h,h]
    simp [show g i = fun _ => 1 from funext fun a => ite_eq_right h,h,constant]
  have a := mean_prod g
  simp_rw [e] at a
  simpa only [g,← prod_filter,filter_mem_eq_inter,univ_inter] using a

def Apart (i : ι → Slot N) := ∀ a b, a ≠ b → ∀ u v, (i a).edge u ≠ (i b).edge v

omit [Fintype ι] in
lemma Apart.inj {i : ι → Slot N} (d : Apart i) : Function.Injective i :=
  fun a b h => by_contra fun ne => d a b ne false false (by rw [h])

omit [Fintype ι] in
lemma Apart.sep {i : ι → Slot N} (d : Apart i) (I : Finset ι) : Separate ∅ (I.image i) := by
  intro x hx u
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  refine ⟨notMem_empty _,?_⟩
  intro y hy ne v
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact d a b (by rintro rfl; contradiction) u v

lemma extra (r : Control N l j m κ t D good)
    (I J : Finset (Slot N)) (F : Graph N)
    (h : Separate F (I ∪ J)) (dis : Disjoint I J) (hf : F.card+I.card+J.card ≤ m) :
    |uExp (fun P : Level N l => hat P F * (∏ i ∈ I, i.delta P) *
      ∏ i ∈ J, theta (density N l) P (i.edge true))| ≤
      2^J.card * manyCost m j D * Real.sqrt t^I.card := by
  induction J using Finset.induction_on generalizing F with
  | empty =>
    rw [union_empty] at h
    simpa using many_finite r h (by simp at hf; omega)
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi] at hf ⊢
    rw [union_insert] at h
    obtain ⟨ni,d'⟩ := disjoint_insert_right.mp dis
    have n : i ∉ I ∪ J := by simp [ni,hi]
    have b := ih _ (h.take n true) d' (by have := card_insert_le (i.edge true) F; omega)
    have a := ih _ (h.sub (subset_insert ..)) d' (by omega)
    let f (S : Graph N) (P : Level N l) := hat P S * (∏ i ∈ I, i.delta P) *
      ∏ i ∈ J, theta (density N l) P (i.edge true)
    have e (P : Level N l) : hat P F * (∏ i ∈ I, i.delta P) *
        (∏ i ∈ insert i J, theta (density N l) P (i.edge true)) =
        f (insert (i.edge true) F) P + (-1)*f F P := by
      unfold f
      rw [prod_insert hi,hat,hat,prod_insert (h _ (mem_insert_self ..) true).1]
      ring
    simp_rw [e]
    rw [Leading.exp_lin,pow_succ]
    change |uExp (f F)| ≤ _ at a
    change |uExp (f (insert (i.edge true) F))| ≤ _ at b
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp a,abs_le.mp b]

variable [DecidableEq ι]

def Z (w : ι → Fin k → Slot N) (i : ι) (P : Level N l) :=
  uExp fun z => theta (density N l) P ((w i z).edge true)
def Yavg (w : ι → Fin k → Slot N) (i : ι) (P : Level N l) :=
  uExp fun z => (w i z).delta P

lemma many_extra [NeZero k] (r : Control N l j m κ t D good) (w : ι → Fin k → Slot N)
    (d : ∀ z : ι → Fin k, Apart fun i => w i (z i)) (c : Fintype.card ι = m)
    (I : Finset ι) :
    |uExp (fun P : Level N l => (∏ i ∈ I, Yavg w i P) * ∏ i ∈ univ \ I, Z w i P)| ≤
      2^(univ \ I).card * manyCost m j D * Real.sqrt t^I.card := by
  let f (P : Level N l) (i : ι) (a : Fin k) := if i ∈ I then (w i a).delta P
    else theta (density N l) P ((w i a).edge true)
  have e (P : Level N l) : (∏ i ∈ I, Yavg w i P) * (∏ i ∈ univ \ I, Z w i P) =
      uExp (fun z : ι → Fin k => ∏ i, f P i (z i)) := by
    rw [← mean_prod (f P),← prod_mul_prod_compl I]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [f,hi,Yavg]
    exact prod_congr rfl fun i hi => by simp [f,(Finset.mem_sdiff.mp hi).2,Z]
  simp_rw [e]
  rw [mean_comm]
  apply abs_const
  intro z
  let v (i) := w i (z i)
  have inj : Function.Injective v := (d z).inj
  have sep : Separate ∅ (I.image v ∪ (univ \ I).image v) := by
    rw [← image_union]
    exact (d z).sep _
  have di : Disjoint (I.image v) ((univ \ I).image v) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,h⟩ := mem_image.mp hy
    exact (Finset.mem_sdiff.mp ha).2 ((inj h).symm ▸ hi)
  have h := extra r _ _ _ sep di (by
    rw [card_empty,card_image_of_injective _ inj,card_image_of_injective _ inj,
      card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_le_univ I
    omega)
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj] at h
  apply le_trans _ h
  apply le_of_eq
  congr 2
  funext P
  rw [prod_image inj.injOn,prod_image inj.injOn,show hat P ∅ = 1 by simp [hat],one_mul,
    ← prod_mul_prod_compl I]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [f,hi,v]
  exact prod_congr rfl fun i hi => by simp [f,(mem_compl.mp hi),v]

variable [NeZero k] {w : ι → Fin k → Slot N}

omit [Fintype ι] [DecidableEq ι] in
lemma y_bound (r : Control N l j m κ t D good) (P : Level N l) (i : ι) :
    |Yavg w i P| ≤ N ∧ |Z w i P| ≤ N := by
  have pi : (density N l)⁻¹ ≤ N := by
    rw [inv_le_iff_one_le_mul₀ r.pp,mul_comm]
    exact (r.size.pos r.high).2.2
  have pn := r.pp
  have n := r.big
  constructor
  · apply abs_const
    intro z
    unfold Slot.delta
    rw [abs_div,abs_of_pos pn]
    apply le_trans _ pi
    rw [← one_div]
    apply div_le_div_of_nonneg_right _ pn.le
    rcases binary P (w i z).root ((w i z).tip false) with a|a <;>
      rcases binary P (w i z).root ((w i z).tip true) with b|b <;> norm_num [a,b]
  apply abs_const
  intro z
  rw [theta,leave]
  split
  · rw [zero_div,zero_sub,abs_neg,abs_one]; linarith
  rw [one_div]
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr pn]

lemma y_mean (r : Control N l j m κ t D good)
    (d : ∀ z : ι → Fin k, Apart fun i => w i (z i)) (c : Fintype.card ι = m)
    (I : Finset ι) :
    uExp (fun P : Level N l => |∏ i ∈ I, Yavg w i P|) ≤ 2^m * 2^m := by
  let f (P : Level N l) (i : ι) (z : Fin k) := (w i z).env P
  have h (P : Level N l) : |∏ i ∈ I, Yavg w i P| ≤ uExp (fun z : ι → Fin k =>
      ∏ i ∈ I, f P i (z i)) := by
    rw [← mean_prod_sub (f P),abs_prod]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    apply abs_mean.trans
    apply Prob.Finite.mono
    intro z
    unfold f Slot.delta Slot.env
    rw [abs_div,abs_of_pos r.pp]
    apply div_le_div_of_nonneg_right _ r.pp.le
    exact (abs_sub ..).trans (by rw [abs_of_nonneg (apos ..),abs_of_nonneg (apos ..)])
  apply (Prob.Finite.mono h).trans
  rw [mean_comm]
  apply le_trans _ (constant (Ω := ι → Fin k) _).le
  apply Prob.Finite.mono
  intro z
  have h := env_mean r ((d z).sep I) (by
    rw [card_image_of_injective _ (d z).inj,card_empty,zero_add,← c]
    exact card_le_univ _)
  simp only [card_image_of_injective _ (d z).inj,prod_image (d z).inj.injOn,
    show ∀ P : Level N l, hat P ∅ = 1 by simp [hat],one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    ((card_le_univ I).trans c.le)) (by positivity))

def Failed (w : ι → Fin k → Slot N) (s : ℝ) (P : Level N l) :=
  ∃ i, s < |Z w i P|

lemma z_mean (r : Control N l j m κ t D good)
    (d : ∀ z : ι → Fin k, Apart fun i => w i (z i)) (c : Fintype.card ι = m)
    (I : Finset ι) (sp : 0 < s) (_su : s ≤ 1)
    (tail : (N:ℝ)^m * uProb (Failed (l := l) w s) ≤ (2*m:ℝ)*s^m) :
    |uExp (fun P : Level N l => (∏ i ∈ I, Yavg w i P) * ∏ i ∈ univ \ I, Z w i P)| ≤
      (2^m*2^m)*s^(univ \ I).card + (2*m:ℝ)*s^m := by
  let J := univ \ I
  have sum : I.card+J.card=m := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.add_sub_of_le (card_le_univ I),c]
  let f (P : Level N l) := ∏ i ∈ I, Yavg w i P
  let g (P : Level N l) := ∏ i ∈ J, Z w i P
  have b (P : Level N l) : |f P*g P| ≤ s^J.card* |f P| +
      (N:ℝ)^m*(if Failed w s P then 1 else 0) := by
    rw [abs_mul]
    by_cases h : Failed w s P
    · rw [ite_eq_left h,mul_one,← sum,pow_add]
      apply le_add_of_nonneg_of_le (by positivity)
      unfold f g
      rw [abs_prod,abs_prod,← prod_const,← prod_const]
      exact mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
        (y_bound (w := w) r P i).1)) (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
        (y_bound (w := w) r P i).2)) (by positivity) (by positivity)
    rw [ite_eq_right h,mul_zero,add_zero,mul_comm]
    unfold Failed at h
    push Not at h
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold g
    rw [abs_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i)
  apply (abs_mean.trans (Prob.Finite.mono b)).trans
  rw [linear,mul_comm (s^J.card)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (y_mean r d c I) (by positivity)
  unfold uProb at tail
  convert tail using 1

def denseCost (m j : ℕ) (D : ℝ) :=
  2^m * (2^m*manyCost m j D + (2^m*2^m+2*m:ℝ))

lemma split_bound (r : Control N l j m κ t D good)
    (d : ∀ z : ι → Fin k, Apart fun i => w i (z i)) (c : Fintype.card ι = m)
    (sp : 0 < s) (su : s ≤ 1) (ss : Real.sqrt t = s^2)
    (tail : (N:ℝ)^m * uProb (Failed (l := l) w (s^2)) ≤ (2*m:ℝ)*(s^2)^m) :
    |uExp (fun P : Level N l => ∏ i, (Yavg w i P + Z w i P))| ≤
      denseCost m j D * s^m := by
  have dp := r.dp
  have cp : 0 ≤ manyCost m j D := by
    unfold manyCost Control.errCost price blockFactor
    positivity
  simp_rw [prod_add,Prob.Finite.exp_sum]
  apply (abs_sum_le_sum_abs ..).trans
  rw [denseCost,mul_assoc,← show (((univ : Finset ι).powerset.card):ℝ) = 2^m by
    rw [card_powerset,card_univ,c,Nat.cast_pow,Nat.cast_ofNat],← nsmul_eq_mul,← sum_const]
  simp only [card_powerset,card_univ,c,Nat.cast_pow,Nat.cast_ofNat]
  apply sum_le_sum
  intro I _
  have e : (univ \ I).card = m - I.card := by rw [card_sdiff_of_subset (subset_univ _),card_univ,c]
  by_cases hI : m ≤ 2*I.card
  · have h := many_extra r w d c I
    rw [ss,← pow_mul] at h
    apply h.trans
    apply mul_le_mul _ (pow_le_pow_of_le_one sp.le su (by omega)) (by positivity) (by positivity)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) cp) (by positivity)
  have h := z_mean r d c I (pow_pos sp 2) (pow_le_one₀ sp.le su) tail
  rw [← pow_mul,← pow_mul] at h
  apply h.trans
  rw [add_mul,add_mul (2^m*2^m:ℝ)]
  apply le_add_of_nonneg_of_le (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one sp.le su (by omega))
    (by positivity)) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one sp.le su (by omega))
      (by positivity))
end Pools

structure Pools (G : Graph N) (k : ℕ) where
  w : G → Fin k → Slot N
  edge : ∀ i z, (w i z).edge false = i.val
  apart : ∀ z : G → Fin k, Apart fun i => w i (z i)
  row : ∀ i, ∃ x, (∀ z, (w i z).root = x) ∧ Function.Injective (fun z => (w i z).tip true)

lemma build_pools (G : Graph N) (hg : G.card = m) (hn : 4*m+4 ≤ N) :
    ∃ k : ℕ, 0 < k ∧ N ≤ (4*m+4)*k ∧ Nonempty (Pools G k) := by
  let k := N/(2*m+2)
  have kp : 0 < k := Nat.div_pos (by omega) (by omega)
  have cap : (2*m+2)*k ≤ N := Nat.mul_div_le N _
  have rem : N < (2*m+2)*(k+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*m+2)).mp (Nat.lt_succ_self _)
  have size : N ≤ (4*m+4)*k := by nlinarith
  let V := univ \ vertices G
  have c : Fintype.card (↥G × Fin k) ≤ Fintype.card V := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe,hg]
    unfold V
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have a := vertex_count G
    have b : 2*(m*k) ≤ N := by nlinarith
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  have repr (i : G) : ∃ x a, ∃ h : x ≠ a, i.val = pair x a h := as_pair _
  choose x a hx eq using repr
  have old (i : G) (u) (hu : u ∈ i.val.val) : u ∈ vertices G :=
    mem_biUnion.mpr ⟨i.val,i.property,hu⟩
  have root (i) : x i ∈ vertices G := old i _ (by rw [eq]; simp [pair])
  let b (i : G) (z : Fin k) := (f (i,z)).val
  have fresh (i z) : b i z ∉ vertices G := (Finset.mem_sdiff.mp (f (i,z)).property).2
  have hb (i z) : x i ≠ b i z := fun h => fresh i z (h ▸ root i)
  let w (i : G) (z : Fin k) : Slot N :=
    ⟨x i,fun t => if t then b i z else a i,by intro t; cases t; exact hx i; exact hb i z⟩
  have e (i z) : (w i z).edge false = i.val := (eq i).symm
  have ne (i j : G) (z) : (w i z).edge true ≠ j.val := by
    intro h
    exact fresh i z (old j _ (by rw [← h]; simp [Slot.edge,pair,w]))
  have inj {i j z z'} (h : b i z = b j z') : (i,z) = (j,z') := f.injective (Subtype.ext h)
  refine ⟨k,kp,size,⟨w,e,?_,fun i => ⟨x i,fun _ => rfl,
    fun _ _ h => congrArg Prod.snd (inj (i := i) (j := i) h)⟩⟩⟩
  intro z i j nij u v
  cases u <;> cases v
  · rw [e,e]
    exact fun h => nij (Subtype.ext h)
  · rw [e]; exact (ne j i _).symm
  · rw [e]; exact ne i j _
  intro h
  have a' : b i (z i) ∈ ((w j (z j)).edge true).val := by
    rw [← h]
    simp [w,Slot.edge,pair]
  have nb : b i (z i) ≠ x j := fun g => fresh i _ (g.symm ▸ root j)
  simp [w,Slot.edge,pair,nb] at a'
  exact nij (congrArg Prod.fst (inj a'))

lemma pool_identity [NeZero k] {G : Graph N} (w : Pools G k) (P : Level N l) :
    mon (density N l) G P = ∏ i : G, (Yavg w.w i P + Z w.w i P) := by
  rw [mon,← prod_attach]
  apply prod_congr rfl
  intro i _
  rw [← one_mul (Yavg w.w i P),← one_mul (Z w.w i P),Yavg,Z,← linear]
  rw [← constant (Ω := Fin k) (theta (density N l) P i.val)]
  congr 1
  funext z
  rw [← w.edge i z]
  simp [Slot.delta,A,Slot.ne,theta,Slot.edge,sub_div]
 
open Real PathFlips.Tilt

lemma center_edge (P : Level N l) (hp : 0 < density N l) (i : Slot N) :
    centered P i.root (i.tip true) = density N l * theta (density N l) P (i.edge true) := by
  simp only [centered,Matrix.of_apply,A,dite_eq_left (i.ne true),ite_eq_right (i.ne true),
    Slot.edge,theta]
  field_simp

lemma pool_tail [Nonempty (Level N l)] [NeZero k] {G : Graph N} (w : Pools G k)
    (hn : 2 ≤ N) (hp : 0 < density N l)
    {s r : ℝ} (sp : 0 < s) (su : s ≤ 1) (rp : 0 ≤ r)
    (hr : 4*r ≤ rate*s^2*(density N l*k)) :
    uProb (Failed (l := l) w.w s) ≤ G.card * (2*exp (-r)) := by
  have z (i : G) (_ : i ∈ univ) : uProb (fun P : Level N l => s < |Z w.w i P|) ≤
      2*exp (-r) := by
    obtain ⟨x,e,a⟩ := w.row i
    let v (z : Fin k) := (w.w i z).tip true
    let T := univ.image v
    have c : T.card = k := by rw [show T = univ.image v from rfl,card_image_of_injective _ a,
      card_univ,Fintype.card_fin]
    let d := density N l*k
    have kp : 0 < k := NeZero.pos _
    have dp : 0 < d := by unfold d; positivity
    have u : 0 < s*d/2 := by positivity
    have p := rate_pos
    have b : r ≤ rate*(s*d/2) := by
      change 4*r ≤ rate*s^2*d at hr
      nlinarith [mul_le_mul_of_nonneg_right (show s^2 ≤ s by nlinarith) (mul_pos p dp).le]
    have b' : r*(density N l*({x}:Finset _).card*T.card) ≤ rate*(s*d/2)^2 := by
      rw [card_singleton,c,Nat.cast_one,mul_one]
      change r*d ≤ _
      change 4*r ≤ rate*s^2*d at hr
      nlinarith [mul_le_mul_of_nonneg_right hr dp.le]
    apply le_trans _ (linear_tail hn hp {x} T u rp b b')
    apply prob_mono
    intro P h
    rw [sum_singleton]
    have g (z) : centered P x (v z) =
        density N l * theta (density N l) P ((w.w i z).edge true) := by
      simpa only [e] using center_edge P hp (w.w i z)
    have eq : (∑ y ∈ T, centered P x y) = d * Z w.w i P := by
      unfold T
      rw [sum_image a.injOn]
      rw [sum_congr rfl (fun z _ => g z)]
      rw [← mul_sum,Z,uExp,Fintype.card_fin]
      unfold d
      field_simp
    rw [eq,abs_mul,abs_of_pos dp]
    linarith [mul_lt_mul_of_pos_left h dp]
  have u := Typical.union_le univ (fun i P => s < |Z w.w i P|) (fun _ => 2*exp (-r)) z
  simp only [mem_univ,true_and,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at u
  exact u

def decay (κ : ℝ) := κ / (64*((steps κ:ℝ)+1))

lemma decay_range (hk : 0 < κ) : 0 < decay κ ∧ decay κ ≤ κ/64 := by
  unfold decay
  exact ⟨by positivity,div_le_div_of_nonneg_left hk.le (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) (steps κ)])⟩

lemma power_scale (np : (0:ℝ) < N) (κ : ℝ) :
    √(charge N (steps κ) κ) = ((N:ℝ)^(-decay κ))^2 := by
  rw [charge,ε,sqrt_eq_rpow,← Real.rpow_mul np.le,← Real.rpow_mul np.le,
    ← Real.rpow_mul_natCast np.le]
  congr 1
  unfold decay
  push_cast
  field_simp
  ring

lemma log_small (hk : 0 < κ) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, 4*((2*m:ℝ)*log N)*(4*m+4:ℝ) ≤ rate*(N:ℝ)^(κ/2) := by
  let A := 4*(2*m:ℝ)*(4*m+4)
  have rp := rate_pos
  have an : 0 ≤ A := by unfold A; positivity
  have small := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by linarith : 0 < κ/2)).bound
      (show 0 < rate/(A+1) by positivity))
  filter_upwards [small,eventually_ge_atTop 1] with N h n
  have hn : (1:ℝ) ≤ N := by exact_mod_cast n
  have hl := log_nonneg hn
  simp only [norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  unfold A at h
  linarith

lemma pool_noise {s : ℝ} (hn : (1:ℝ) ≤ N) (sn : (N:ℝ)⁻¹ ≤ s^2)
    {p : ℝ} (h : p ≤ (m:ℝ)*(2*exp (-(2*m*log N)))) :
    (N:ℝ)^m*p ≤ 2*m*(s^2)^m := by
  have np : 0 < (N:ℝ) := by linarith
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^m)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sn m)
    (by positivity : 0 ≤ (2:ℝ)*m))
  rw [show -(2*(m:ℝ)*log N) = -log ((N:ℝ)^(2*m)) by rw [log_pow]; push_cast; ring,
    exp_neg,exp_log (by positivity),inv_pow,mul_comm (2:ℕ) m,pow_mul]
  exact le_of_eq (by field_simp)

theorem apriori (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
      ∀ G : Graph N, G.card = m → |Phi l G| ≤ C*(N:ℝ)^(-(decay κ*m)) := by
  let j := steps κ
  let D := pathConstant j
  let C := denseCost m j D
  obtain ⟨cp,cu⟩ := decay_range hk
  refine ⟨64^m+|C|,by positivity,?_⟩
  filter_upwards [control_eventually hk ku m,eventual_size hk ku m,
    eventually_ge_atTop (4*m+4),log_small hk m] with N ev sz hn small
  intro l hl G hg
  have n : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have np : (0:ℝ) < N := by linarith
  let s := (N:ℝ)^(-decay κ)
  have sp : 0 < s := by unfold s; positivity
  have su : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos n (by linarith)
  have hh : High N l κ := (half_le_self (by positivity : 0 ≤ (N:ℝ)^κ)).trans hl
  have p := (sz.pos hh).1
  have ne := sz.nonempty hh
  rw [← neg_mul,Real.rpow_mul_natCast np.le]
  by_cases big : (N:ℝ)^(-κ/8)/2 ≤ q N l
  case neg =>
    have u : q N l ≤ s^3 := by
      apply (le_of_not_ge big).trans
      apply (half_le_self (by positivity : 0 ≤ (N:ℝ)^(-κ/8))).trans
      unfold s
      rw [← Real.rpow_mul_natCast np.le]
      apply Real.rpow_le_rpow_of_exponent_le n
      push_cast
      linarith
    have lo : 1/2 ≤ density N l := by
      unfold Loop.q at big
      linarith [sz.2.2.1]
    have z := sparse_phi sp su sz hh u lo G
    rw [hg] at z
    exact z.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))
  obtain ⟨_,r⟩ := ev l ⟨hh,big⟩
  obtain ⟨k,kp,ks,⟨w⟩⟩ := build_pools G hg hn
  have : NeZero k := ⟨kp.ne'⟩
  have g : 4*((2*m:ℝ)*log N) ≤ rate*(s^2)^2*(density N l*k) := by
    have x : (N:ℝ) ≤ (4*m+4:ℝ)*k := by exact_mod_cast ks
    have h₁ : (N:ℝ)^κ ≤ density N l * ((4*m+4:ℝ)*k) := hl.trans
      (mul_le_mul_of_nonneg_left (by linarith) p.le)
    have h₂ : (N:ℝ)^(κ/2) ≤ (s^2)^2*(N:ℝ)^κ := by
      unfold s
      rw [← pow_mul,← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
      apply Real.rpow_le_rpow_of_exponent_le n
      push_cast
      linarith
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*(m:ℝ)+4)
    apply small.trans
    have rp := rate_pos
    apply (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) rp.le).trans
    exact le_of_eq (by ring)
  have u := pool_tail w (by omega) p (pow_pos sp 2) (pow_le_one₀ sp.le su)
    (mul_nonneg (by positivity) (log_nonneg n)) g
  rw [hg] at u
  have sn : (N:ℝ)⁻¹ ≤ s^2 := by
    unfold s
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast np.le]
    apply Real.rpow_le_rpow_of_exponent_le n
    push_cast
    linarith
  rw [Phi,show mon (density N l) G (l := l) = _ from funext (pool_identity w)]
  have b := split_bound r w.apart (by rw [Fintype.card_coe,hg]) sp su (power_scale np κ)
    (pool_noise n sn u)
  exact b.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))) (by positivity))

/-- Proposition 3.8 with a single exponent independent of graph size. -/
theorem proposition_3_8 (hk : 0 < κ) (ku : κ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l,
      Large N l κ → ∀ G : Graph N, G.card = m →
        |Phi l G| ≤ C*(N:ℝ)^(-(c*m)) := by
  refine ⟨decay κ,(decay_range hk).1,fun m => ?_⟩
  obtain ⟨C,_,h⟩ := apriori hk ku m
  exact ⟨C,eventually_atTop.mp h⟩

theorem large_graphs (hk : 0 < κ) (ku : κ < 1) : Tail κ := by
  intro k
  have p := (decay_range hk).1
  obtain ⟨M,hM⟩ := exists_nat_gt (k/decay κ)
  refine ⟨M,fun m hm => ?_⟩
  have u : (k:ℝ) ≤ decay κ*m := by
    rw [mul_comm,← div_le_iff₀ p]
    exact hM.le.trans (Nat.cast_le.mpr hm)
  obtain ⟨C,hc,h⟩ := apriori hk ku m
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N hN hn
  intro l hl G hg
  have n : (1:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  apply (mul_le_mul_of_nonneg_right (hN l hl G hg) (by positivity : 0 ≤ (N:ℝ)^k)).trans
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add np]
  exact mul_le_of_le_one_right hc (Real.rpow_le_one_of_one_le_of_nonpos n (by linarith))

/-- Size assertion of Theorem 3.4, uniformly over graphs of the given size. -/
theorem correlation_size (hk : 0 < κ) (ku : κ < 1) (m : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, (N:ℝ)^κ ≤ h N l →
      ∀ G : Graph N, G.card = m → |Phi l G| ≤ C/(N:ℝ)^((m+2)/3:ℕ) :=
  size_of_tail hk ku (large_graphs hk ku) m

end StsV4.Partial.Correlations
end
end
