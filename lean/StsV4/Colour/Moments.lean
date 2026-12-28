module

public import StsV4.Colour.Cells

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Colour.Moments
open Finset Real
open scoped Classical

open Palette

def logMain (k : ℝ) := (k-1)^2/2 * log ((k-1)/(k-2))

theorem determinant_expansion {k : ℝ} (hk : 3 ≤ k) :
    |logMain k - ((k-1)/2 + 1/4 + 1/(6*(k-1)))| ≤ 1/(k-1)^2 := by
  let m := k-1
  have hm : 2 ≤ m := by unfold m; linarith
  have hp : 0 < m := by linarith
  have he : |1/m| ≤ 1/2 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hp]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le (show |1/m| < 1 by linarith) 3
  rw [abs_of_pos (by positivity : 0 < 1/m)] at h
  have l : log ((k-1)/(k-2)) = -log (1-1/m) := by
    rw [← Real.log_inv]
    congr 1
    change m / (k-2) = _
    rw [one_sub_div hp.ne',inv_div]
    congr 1
    unfold m
    ring
  have e : logMain k - ((k-1)/2+1/4+1/(6*(k-1))) =
      -(m^2/2) * ((∑ i ∈ range 3, (1/m)^(i+1)/((i:ℝ)+1))+log (1-1/m)) := by
    rw [logMain,l]
    change m^2/2 * _ - (m/2+1/4+1/(6*m)) = _
    simp only [sum_range_succ,sum_range_zero]
    push_cast
    field_simp
    ring
  rw [e,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < m^2/2)]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ m^2/2)).trans
  change m^2/2*((1/m)^4/(1-1/m)) ≤ 1/m^2
  have ht : 1/2 ≤ 1-1/m := by linarith [le_abs_self (1/m)]
  calc
    _ ≤ m^2/2*((1/m)^4/(1/2)) := by gcongr
    _ = _ := by field_simp

theorem exponential_error {x y ε : ℝ} (h : |x-y| ≤ ε) (hx : |x| ≤ 1) :
    |exp x - (1+y)| ≤ ε + x^2 := by
  have e := Real.abs_exp_sub_one_sub_id_le hx
  rw [show exp x - (1+y) = x-y+(exp x-1-x) by ring]
  exact (abs_add_le ..).trans (add_le_add h e)

theorem log_ratio_error {k a p q r : ℝ} (hk : 3 ≤ k)
    (ha : |a - logMain k| ≤ 1/(k-1)^2)
    (hp : |p + (k^2-1)/4| ≤ 1/(k-1)^2)
    (hq : |q + k*(k-1)/4| ≤ 1/(k-1)^2)
    (hr : |r + k^2/4| ≤ 1/(k-1)^2) :
    |a+p+r-2*q-1/(6*(k-1))| ≤ 6/(k-1)^2 := by
  obtain ⟨d₁,d₂⟩ := abs_le.mp (determinant_expansion hk)
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨p₁,p₂⟩ := abs_le.mp hp
  obtain ⟨q₁,q₂⟩ := abs_le.mp hq
  obtain ⟨r₁,r₂⟩ := abs_le.mp hr
  rw [abs_le, show 6/(k-1)^2 = 6*(1/(k-1)^2) by ring]
  constructor <;> linarith

theorem ratio_error {k x : ℝ} (hk : 10 ≤ k)
    (hx : |x-1/(6*(k-1))| ≤ 6/(k-1)^2) :
    |exp x - (1+1/(6*(k-1)))| ≤ 7/(k-1)^2 := by
  have hp : 0 < k-1 := by linarith
  have h : |x| ≤ 1/(k-1) := by
    have he := abs_sub_abs_le_abs_sub x (1/(6*(k-1)))
    rw [abs_of_pos (by positivity : 0 < 1/(6*(k-1)))] at he
    apply le_trans (b := 6/(k-1)^2+1/(6*(k-1))) (by linarith)
    field_simp
    linarith
  apply (exponential_error hx (h.trans (by field_simp; linarith))).trans
  have he := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs,div_pow,one_pow] at he
  exact (add_le_add le_rfl he).trans_eq (by ring)

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
  {K : V → Finset I} {L C : ℕ}

def mainMean (K : V → Finset I) (L : ℕ) :=
  prefactor K L * exp (((Fintype.card I:ℝ)-1)/4)

omit [DecidableEq I] in
lemma prefactor_pos (K : V → Finset I) (L : ℕ) : 0 < prefactor K L := by
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  have hb : (0:ℝ) < B (Fintype.card I) L := by
    exact_mod_cast (show 0 < B (Fintype.card I) L from pow_pos (Nat.doubleFactorial_pos _) _)
  have hf : (0:ℝ) < F K := by exact_mod_cast Nat.doubleFactorial_pos _
  unfold prefactor
  positivity

theorem mean_error (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K)
    (hp : |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hq : |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |meanCol K / mainMean K L - 1| ≤ 4/((Fintype.card I:ℝ)-1)^2 := by
  let k := (Fintype.card I:ℝ)
  have h : 10 ≤ k := by unfold k; exact_mod_cast hk
  have hk' : 0 < k-1 := by linarith
  let x := log (P₁ K) - log (P₀ K) - (k-1)/4
  have he : meanCol K / mainMean K L = exp x := by
    unfold x
    rw [(moments_exact hc).1,mainMean,Real.exp_sub,Real.exp_sub,Real.exp_log h₁,
      Real.exp_log h₀,mul_div_mul_left _ _ (prefactor_pos K L).ne']
  have hx : |x| ≤ 2/(k-1)^2 := by
    rw [show 2/(k-1)^2 = 2*(1/(k-1)^2) by ring]
    unfold x k
    obtain ⟨a,b⟩ := abs_le.mp hp
    obtain ⟨c,d⟩ := abs_le.mp hq
    rw [abs_le]
    constructor <;> linarith
  have hu : |x| ≤ 1 := hx.trans (by field_simp; nlinarith)
  rw [he]
  have e := Real.abs_exp_sub_one_sub_id_le hu
  have g : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
  have f := abs_sub_abs_le_abs_sub (exp x-1) x
  change _ ≤ 4/(k-1)^2
  rw [show 4/(k-1)^2 = 2*(2/(k-1)^2) by ring]
  linarith

theorem second_error (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K) (h₂ : 0 < P₂ K)
    (ha : |log (raw K L) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hp : |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hq : |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hr : |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 := by
  have h : (10:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hraw : 0 < raw K L := by
    have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨Cells.double_nonempty hc,inferInstance⟩
    have hf : 0 < F K := Nat.doubleFactorial_pos _
    have ha' : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
    have hb : 0 < B (Fintype.card I) L := pow_pos (Nat.doubleFactorial_pos _) _
    unfold raw
    positivity
  have e := ratio_error h (log_ratio_error (by linarith) ha hp hq hr)
  rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hraw,Real.exp_log h₀,Real.exp_log h₂,
    two_mul,Real.exp_add,Real.exp_log h₁,← sq] at e
  rw [(moments_exact hc).2,← mul_div_assoc,← mul_assoc]
  exact e

open Pairing

lemma compare_errors {k c l : ℝ} (hk : 10 ≤ k) (hc : 0 ≤ c)
    (hl : (1000+c)*k^5 ≤ l) :
    k*(k*l) * ((8+2*(2+2*k+0+0+4))/(k*l)^2) +
        (k*(k*l))^2 * ((8+32*(2+2*(k+2*k)+2*k^2+k+4+1))/(k*l)^2/(k*l)) +
        c*k^4/(2*(k*l))+k^3/(k*l) ≤ 1/(k-1)^2 ∧
    5*(2*(2+2*k+0+0+4)/l)*(k*(k-1)/4) + k*(k-1)/2*((c*k+1)/l) ≤
      1/(k-1)^2 := by
  have hp : 0 < k := by linarith
  have hq : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hs : 0 < k-1 := by linarith
  have hr : 1/k^2 ≤ 1/(k-1)^2 := by gcongr; linarith
  constructor <;> apply le_trans _ hr <;> field_simp
  all_goals
    obtain ⟨x,hx,e⟩ := exists_nonneg_add_of_le hk
    subst k
    obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hl
    rw [← sub_nonneg]
    ring_nf
    positivity

lemma large_support {k c L : ℕ} (hk : 10 ≤ k) (hL : (1000+c)*k^5 ≤ L) :
    8*slack k 0 ≤ L ∧ allowance k k ≤ k*L := by
  have h0 : 1000*k^2 ≤ L :=
    (Nat.mul_le_mul (by omega : 1000 ≤ 1000+c) (Nat.pow_le_pow_right (by omega) (by decide))).trans hL
  have h : k ≤ k^2 := by nlinarith
  have he : L ≤ k*L := Nat.le_mul_of_pos_left L (by omega)
  unfold allowance slack cost
  omega

theorem simplicity_zero_one {C : ℕ} (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (hL : (1000+C)*(Fintype.card I)^5 ≤ L) :
    0 < P₀ K ∧ 0 < P₁ K ∧
    |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 ∧
    |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨h₁,h₀⟩ := large_support hk hL
  obtain ⟨a,ha⟩ := p₀_estimate hc (by omega) (by rwa [total hc])
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  have h' : @Class V I _ _ (fun x y => LinearOrder.toDecidableEq x y) K L C := by
    convert hc using 1
  obtain ⟨b,hb⟩ := p₁_estimate h' h₁
  have kt : (10:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  obtain ⟨z,o⟩ := compare_errors kt (Nat.cast_nonneg (α := ℝ) C) (l := (L:ℝ))
    (by exact_mod_cast hL)
  refine ⟨a,b,ha.trans ?_,hb.trans ?_⟩
  · have tle : loopCount K ≤ (Fintype.card I:ℝ) * Palette.D K := by
      have hd := Nat.cast_nonneg (α := ℝ) (Palette.D K)
      nlinarith [(degree_deficit hc).1]
    have tq : doubleCount K ≤ ((Fintype.card I:ℝ)*Palette.D K)^2 :=
      (sub_nonneg.mp (diagonal_cost K).1).trans (pow_le_pow_left₀
        (show 0 ≤ loopCount K from sum_nonneg fun _ _ => Nat.cast_nonneg _) tle 2)
    unfold zeroError
    apply le_trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right tle (by unfold logCost; positivity))
      (mul_le_mul_of_nonneg_right tq (by unfold binError; positivity))) le_rfl) le_rfl)
    simp only [total hc,Nat.cast_mul,binError,logCost,allowance,slack,cost]
    push_cast
    exact z
  · rw [Nat.cast_choose_two]
    unfold slack cost
    push_cast
    exact o

theorem support_range {C : ℕ} (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    (1000+C)*(Fintype.card I)^5 ≤ L := by
  let k := Fintype.card I
  have hk' : 10 ≤ k := hk
  have h : 1000+C+k ≤ k^4 := by
    have a : C ≤ k := hc'
    have b : 10^3 ≤ k^3 := by gcongr
    nlinarith [Nat.mul_le_mul_left k b]
  have g : (1000+C)*k^5+C*k ≤ k^100 := by
    calc
      _ ≤ (1000+C+k)*k^5 := by
        rw [add_mul (1000+C) k]
        exact Nat.add_le_add_left (Nat.mul_le_mul hc'
          (Nat.le_self_pow (by decide : 5 ≠ 0) _)) _
      _ ≤ k^4*k^5 := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  exact Nat.le_of_add_le_add_right (g.trans (hr.trans hc.deficit))

/-- The mean in Proposition 5.1. Fixed C is absorbed by the threshold on k. -/
theorem palette_mean {C : ℕ} (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    |meanCol K / mainMean K L - 1| ≤ 4/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨a,b,p,q⟩ := simplicity_zero_one hc hk (support_range hc hk hc' hr)
  exact mean_error hc hk a b p q

section Reserve
variable {α : Type} [Fintype α] [DecidableEq α] {R : Finset α}

def reserveGraphs (τ : ReservePattern R) : Finset (SimpleGraph (Outside R)) :=
  univ.filter fun G => ∀ v, G.degree v = dStar τ v

def reserveMean (τ : ReservePattern R) : ℚ :=
  (∑ G ∈ reserveGraphs τ, (StsV4.col τ G : ℚ)) / (reserveGraphs τ).card

theorem reserve_bridge (τ : ReservePattern R) :
    (reserveMean τ:ℝ) = meanCol (reserve τ) := by
  let e : ↥(reserveGraphs τ) ≃ Graph (reserve τ) :=
    (Equiv.refl _).subtypeEquiv (by
      intro G
      rw [reserveGraphs,mem_filter,and_iff_right (mem_univ _)]
      exact forall_congr' fun v => by
        simp only [Equiv.refl_apply,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
          reserve_degree])
  have h : (reserveGraphs τ).card = Fintype.card (Graph (reserve τ)) :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  rw [reserveMean,meanCol,Prob.Finite.uExp]
  push_cast
  rw [h,← sum_coe_sort]
  congr 1
  exact Fintype.sum_equiv e _ _ fun g => by rw [reserve_col]; rfl

/-- (2.7), on the degree class of the actual reserve pattern. -/
theorem reserve_mean (τ : ReservePattern R) (hk : 10 ≤ R.card)
    (hr : R.card^100 ≤ Fintype.card (Outside R))
    (he : Even (Fintype.card (Outside R) - (R.card-1))) :
    let L := Fintype.card (Outside R) - (R.card-1)
    |(reserveMean τ:ℝ) /
      (((∏ v, (dStar τ v).factorial : ℕ):ℝ) * (B R.card L:ℝ) /
        ((R.card*L-1).doubleFactorial:ℝ) * exp (((R.card:ℝ)-1)/4)) - 1| ≤
          4/((R.card:ℝ)-1)^2 := by
  have h := reserve_class τ he
  have a := palette_mean h (by rwa [Fintype.card_coe]) (by rw [Fintype.card_coe]; omega)
    (by rwa [Fintype.card_coe])
  rw [← reserve_bridge] at a
  simpa only [mainMean,prefactor,F,A,total h,Fintype.card_coe,reserve_degree] using a

end Reserve

theorem ratio_of_integral_and_cells {C : ℕ} (hc : Class K L C) (hk : 10 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    (ha : |log (raw K L) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (h₂ : 0 < P₂ K)
    (hp : |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨a,b,p,q⟩ := simplicity_zero_one hc hk (support_range hc hk hc' hr)
  exact second_error hc hk a b h₂ ha p q hp

/-- Lemma 5.4 and the simplicity estimate under the double-colouring law. -/
theorem cells_and_simplicity {C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    Prob.Finite.uProb (fun p : Double K => ¬Cells.Regular p.1 (Cells.width (Fintype.card V))) ≤
      exp (-Cells.rate (Fintype.card V)/2) ∧
    0 < P₂ K ∧ |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  have hL := support_range hc (by omega) hc' hr
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨a,b,_,q⟩ := simplicity_zero_one hc (by omega) hL
  have kt : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have u : 1/((Fintype.card I:ℝ)-1)^2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith
  have hlog : -((Fintype.card I:ℝ)^2) ≤ log (P₁ K) := by nlinarith [(abs_le.mp q).1]
  exact ⟨Cells.cell_concentration hc hk hl hc' hr a b hlog,
    Cells.p₂_estimate hc hk hl hc' hr a b hlog⟩

theorem ratio_of_raw {C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    (ha : |log (raw K L) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨_,p,q⟩ := cells_and_simplicity hc hk hc' hr
  exact ratio_of_integral_and_cells hc (by omega) hc' hr ha p q

open Integral

lemma log_leading {k : ℕ} (hk : 3 ≤ k) (l d : ℕ) :
    log (leading k l d) = saddle k l d + logMain k - correction k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have a : 0 < (k:ℝ)-1 := by linarith
  have b : 0 < (k:ℝ)-2 := by linarith
  rw [leading,determinant,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_inv,log_sqrt (by positivity),log_sqrt (by positivity),
    correction,logMain,Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring

lemma error_budget {k l : ℝ} (hk : 10 ≤ k) (hl : 1000*k^5 ≤ l) :
    1/(2*k-1)^2 + (1/(k*l) + 2*k*(1/l)) ≤ 1/(k-1)^2 := by
  have hp : 0 < k := by linarith
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have kp : 0 < k-1 := by linarith
  have mp : 0 < 2*k-1 := by linarith
  field_simp
  obtain ⟨x,hx,e⟩ := exists_nonneg_add_of_le hk
  subst k
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hl
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- Cancellation of the saddle, signed multiplicity and double-factorial constants. -/
theorem raw_estimate (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    |log (raw K L) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  let k := Fintype.card I
  let M := leading k L (Palette.D K)
  have h : (152:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by unfold k; omega
  have hL := support_range hc (by omega) hc' hr
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have mp : 0 < M := mul_pos (lt_of_lt_of_le (by norm_num) (det_ge (by unfold k; omega))) (exp_pos _)
  have q : |(Z₂ K:ℝ)/A K * exp (-log M) - 1| ≤ 1/(2*(2*(k:ℝ))^2) := by
    rw [exp_neg,exp_log mp,← div_eq_mul_inv,div_sub_one mp.ne',abs_div,abs_of_pos mp,
      div_le_iff₀ mp,show 2*(2*(k:ℝ))^2 = 8*(k:ℝ)^2 by ring]
    exact laplace hc hk hc' hr
  obtain ⟨_,g⟩ := Cells.log_relative (by linarith) q
  have ha : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
  have hb : 0 < B (Fintype.card I) L := pow_pos (Nat.doubleFactorial_pos _) _
  have hf : 0 < F K := Nat.doubleFactorial_pos _
  have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨Cells.double_nonempty hc,inferInstance⟩
  have t := stirling_cancel hc (by omega) hl
  have e := error_budget (by linarith : (10:ℝ) ≤ k) (l := (L:ℝ)) (by
    exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_right (k^5) (Nat.le_add_right 1000 C)) hL))
  unfold M at g
  rw [log_leading (by unfold k; omega),log_div (by positivity) (by positivity)] at g
  dsimp only at t
  rw [show ((Palette.D K):ℝ) = k*(L:ℝ) by rw [total hc,Nat.cast_mul]] at t
  rw [raw,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  apply le_trans _ e
  unfold k at *
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp t).1,(abs_le.mp t).2]

/-- Proposition 5.1 in a uniform finite form. -/
theorem palette_moments (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    |meanCol K / mainMean K L - 1| ≤ 4/((Fintype.card I:ℝ)-1)^2 ∧
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 :=
  ⟨palette_mean hc (by omega) hc' hr,ratio_of_raw hc hk hc' hr (raw_estimate hc hk hc' hr)⟩

open Filter Topology

/-- The two uniform little-o statements for varying orders, colour counts and palettes. -/
theorem palette_limits {α : Type} {f : Filter α} {n k l : α → ℕ}
    (P : ∀ i, Fin (n i) → Finset (Fin (k i))) (hk : Tendsto k f atTop)
    (hP : ∀ᶠ i in f, Class (P i) (l i) C ∧ k i ^ 100 ≤ n i) :
    Tendsto (fun i => meanCol (P i) / mainMean (P i) (l i)) f (𝓝 1) ∧
    Tendsto (fun i => ratio (P i)) f (𝓝 1) := by
  have h : Tendsto (fun i => (k i:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hk
  have hm : Tendsto (fun i => (k i:ℝ)-1) f atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [h.eventually (eventually_ge_atTop (x+1))] with i hi
    linarith
  have hs : Tendsto (fun i => ((k i:ℝ)-1)^2) f atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hm.eventually (eventually_ge_atTop x),
      hm.eventually (eventually_ge_atTop 1)] with i hi ha
    nlinarith
  have ev : ∀ᶠ i in f, |meanCol (P i) / mainMean (P i) (l i) - 1| ≤ 4/((k i:ℝ)-1)^2 ∧
      |ratio (P i) - (1+1/(6*((k i:ℝ)-1)))| ≤ 7/((k i:ℝ)-1)^2 := by
    filter_upwards [hP,hk.eventually (eventually_ge_atTop 152),
      hk.eventually (eventually_ge_atTop C)] with i hi a b
    simpa only [Fintype.card_fin] using
      palette_moments hi.1 (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
        (by simpa only [Fintype.card_fin] using hi.2)
  have m : Tendsto (fun i => (4:ℝ)/((k i:ℝ)-1)^2) f (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have t : Tendsto (fun i => (7:ℝ)/((k i:ℝ)-1)^2) f (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have c : Tendsto (fun i => (1:ℝ)/(6*((k i:ℝ)-1))) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hm.const_mul_atTop (by norm_num))
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [ev] with i hi
    rw [Real.dist_eq]
    exact hi.1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have tc := t.add c
    rw [zero_add] at tc
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tc
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [ev,hm.eventually (eventually_ge_atTop 0)] with i hi hp
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(abs_le.mp hi.2).1,(abs_le.mp hi.2).2,
      show 0 ≤ (1:ℝ)/(6*((k i:ℝ)-1)) by positivity]

end StsV4.Colour.Moments
end
end
