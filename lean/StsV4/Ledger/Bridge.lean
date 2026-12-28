module

public import StsV4.AsymptoticLedger
public import StsV4.Partial.Theorem12
public import StsV4.Colour.Moments
public import StsV4.Interop

/-!
The Asymptotic Number of Steiner Triple Systems, v5.0.
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
open scoped Classical

namespace StsV4.Ledger.Bridge
open PalomarStsV4 (Admissible UH degreeProb pinP₀ IsPinnedList partialFormula
  mainStsFormula mainStsLog randomMeanCol)

def PinningLog : Prop :=
  ∀ {κ A₁ A₂ : ℝ}, 0 < κ → κ < 1 / 3 → 0 < A₁ → 0 < A₂ →
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          0 < degreeProb N (PalomarStsV4.level N H) δ ∧
            |log (degreeProb N (PalomarStsV4.level N H) δ / pinP₀ N (N * H - 2 * H.choose 2) δ) -
              ((H : ℝ) + 1) / 4| ≤ ε

lemma log_eq (n : ℕ) : mainStsLog n = mainLog n := by
  unfold mainStsLog mainLog
  rw [log_div (by norm_num) (by norm_num)]
  ring

lemma formula (n : ℕ) (hn : 0 < n) : mainStsFormula n = exp (mainStsLog n) := by
  rw [log_eq]
  exact main_eq (by positivity)

variable (s : Input)

lemma index (h : 2 ≤ s.H) :
    s.m = s.H.choose 2 ∧ 2*s.k + s.H = s.N+1 ∧ 2*s.r + 2*s.m = s.N*s.H ∧
    6*s.I + 2*s.r = s.N*(s.N-1) ∧ s.H*(2*s.k) = 2*s.r := by
  have a := s.hm
  have b := s.hr
  have c := s.hi
  have d := s.hk
  have hn : 1 ≤ s.N := by exact_mod_cast (show (1:ℝ) ≤ s.N by linarith [s.hn])
  unfold degreeSum pairs at b
  unfold pairs at a
  unfold level at c
  have em : 2*s.m = s.H*(s.H-1) := by
    have e : (2:ℝ)*s.m = s.H*((s.H:ℝ)-1) := by linarith
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ s.H)] at e
    exact_mod_cast e
  refine ⟨by rw [Nat.choose_two_right, ← em]; omega, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (2:ℝ)*s.k+s.H = s.N+1 by linarith)
  · exact_mod_cast (show (2:ℝ)*s.r+2*s.m = (s.N:ℝ)*s.H by linarith)
  · have e : (6:ℝ)*s.I+2*s.r = s.N*((s.N:ℝ)-1) := by linarith
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn] at e
    exact_mod_cast e
  · exact_mod_cast (show (s.H:ℝ)*(2*s.k) = 2*s.r by
      linarith [congrArg (fun x : ℝ => s.H*x) d])

lemma bulk : (s.I:ℝ) < s.B := by linarith [s.posZ,s.eqB]

lemma partial_eq : partialFormula s.N s.I = exp s.logA := by
  have hb := s.posB
  have hi := bulk s
  have hn := s.hn
  have hz := s.posZ
  have hq : (s.I:ℝ)/s.B < 1 := (div_lt_one hb).mpr hi
  have ht : (s.N.choose 3:ℝ) = s.B*((s.N:ℝ)-2) := by
    rw [Partial.Loop.choose_three (by exact_mod_cast hn),Input.B]
    ring
  have hf : fallLog s.z s.I = log (Gamma (s.B+1)) - log (Gamma (s.B-s.I+1)) := by
    rw [← Analysis.Telescoping.log_falling _ hi, ← sum_range_reflect (fun i => log (s.B-i))]
    apply sum_congr rfl
    intro i h
    rw [Nat.cast_sub (by have := mem_range.mp h; omega),Nat.cast_sub
      (by have := mem_range.mp h; omega),Nat.cast_one]
    congr 1
    linarith [s.eqB]
  have hp := Gamma_pos_of_pos (show 0 < s.B+1 by positivity)
  have hm := Gamma_pos_of_pos (show 0 < s.B-s.I+1 by linarith)
  have ht' : 0 < s.B*((s.N:ℝ)-2) := mul_pos hb (by linarith)
  have hi' : (0:ℝ) < s.I.factorial := by positivity
  unfold partialFormula
  change 1 / (s.I.factorial:ℝ) * (s.N.choose 3:ℝ)^s.I *
    (Gamma (s.B+1) / (Gamma (s.B-s.I+1)*s.B^s.I))^3 *
    exp (((s.N:ℝ)+1)*PalomarStsV4.fFun (s.I/s.B)+PalomarStsV4.gFun (s.I/s.B)) = _
  rw [Interop.f_eq,Interop.g_eq (by positivity) hq,ht]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_exp,log_mul (by positivity) (by positivity), log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div one_ne_zero hi'.ne',log_one,log_pow,log_pow, log_div hp.ne' (by positivity),
    log_mul hm.ne' (by positivity),log_pow,Input.logA,hf]
  push_cast
  ring

variable {n : ℕ} {R : Finset (Fin n)} (τ : ReservePattern R)
lemma pin_eq {N : ℕ} (h : Fintype.card (Outside R) = N) (e : Outside R ≃ Fin N) :
    (pinProb τ:ℝ) = degreeProb N (StsV4.level N R.card) (dStar τ ∘ e.symm) := by
  let i := StsV4.level (Fintype.card (Outside R)) R.card
  let E := packingRelabel e i
  let G := E.subtypeEquiv (p := fun P => ∀ v, leaveDeg P.val v = dStar τ v)
    (q := fun P => ∀ v, leaveDeg P.val v = dStar τ (e.symm v)) (by
      intro P
      rw [← e.forall_congr_right]
      simp only [Equiv.symm_apply_apply]
      exact forall_congr' fun v => by rw [← leaveDeg_relabel e P.val v]; rfl)
  have hc : aI R = PalomarStsV4.partialStsCount N i := Fintype.card_congr E
  have hg := Nat.card_congr G
  rw [Nat.card_eq_fintype_card (α := PinnedPacking τ)] at hg
  rw [pinProb]
  push_cast
  rw [hc,hg]
  have hi : StsV4.level N R.card = i := by unfold i; rw [h]
  rw [hi]
  rfl


lemma star_count (hH : 2 ≤ R.card) {N : ℕ} (e : Outside R ≃ Fin N) :
    (univ.filter fun v => dStar τ (e.symm v) = R.card-2).card = R.card.choose 2 := by
  have he : (univ.filter fun v => dStar τ (e.symm v) = R.card-2) =
      univ.map (τ.trans e.toEmbedding) := by
    ext v
    rw [Finset.mem_filter]
    simp only [mem_univ,true_and,dStar,Finset.mem_map,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply,← Equiv.eq_symm_apply]
    split <;> simp_all [Set.mem_range,show R.card ≠ R.card-2 by omega]
  rw [he,card_map,card_univ,Fintype.card_coe,card_powersetCard]

lemma degrees_eq (hH : R.card = s.H) (hh : 2 ≤ s.H) (e : Outside R ≃ Fin s.N) :
    ((∏ v, (dStar τ v).factorial : ℕ):ℝ) = exp s.degrees := by
  have ha := star_count τ (by omega) e
  rw [hH,← (index s hh).1] at ha
  have hb := Fintype.prod_equiv e (fun v => (dStar τ v).factorial)
    (fun v => (dStar τ (e.symm v)).factorial) (by simp)
  rw [hb,← prod_filter_mul_prod_filter_not (s := univ)
    (fun v => dStar τ (e.symm v) = s.H-2)]
  have hc := card_filter_add_card_filter_not (s := univ) (fun v => dStar τ (e.symm v) = s.H-2)
  rw [ha,card_univ,Fintype.card_fin] at hc
  have hm : s.m ≤ s.N := by omega
  rw [prod_congr rfl (g := fun _ => (s.H-2).factorial)
      (fun v hv => congrArg _ (mem_filter.mp hv).2),
    prod_congr (s₁ := univ.filter fun v => ¬dStar τ (e.symm v) = s.H-2) rfl
      (g := fun _ => s.H.factorial) (by
        intro v hv
        have hn := (mem_filter.mp hv).2
        unfold dStar at hn ⊢
        split_ifs at * <;> simp_all),
    prod_const,prod_const,ha,show (univ.filter fun v => ¬dStar τ (e.symm v) = s.H-2).card =
      s.N-s.m by omega]
  push_cast
  rw [Input.degrees,← Nat.cast_sub hm,exp_add,exp_natCast_mul,exp_natCast_mul,
    exp_log (by positivity),exp_log (by positivity),mul_comm]

lemma pin_model (hH : R.card = s.H) (hh : 2 ≤ s.H) (e : Outside R ≃ Fin s.N) :
    pinP₀ s.N (s.N*s.H-2*s.H.choose 2) (dStar τ ∘ e.symm) = exp s.logP₀ := by
  have ⟨hm,_,hr,_⟩ := index s hh
  have hn : 1 ≤ s.N := by exact_mod_cast (show (1:ℝ) ≤ s.N by linarith [s.hn])
  have := s.posN
  rw [pinP₀,← hm,← hr,Nat.add_sub_cancel,
    Fintype.prod_equiv e.symm _ (fun v => ((dStar τ v).factorial:ℝ)) (by intro; rfl),
    ← Nat.cast_prod,degrees_eq s τ hH hh e,Input.logP₀,
    ← Nat.cast_one (R := ℝ),← Nat.cast_sub hn, exp_sub,exp_sub,exp_add,exp_natCast_mul,
    exp_log (by norm_num),exp_log (by positivity),
    show 2*(s.r:ℝ) = ((2*s.r : ℕ):ℝ) by push_cast; rfl,exp_natCast_mul,exp_log (by positivity),
    div_div]

lemma colour (hN : Fintype.card (Outside R) = s.N) (hH : R.card = s.H)
    (hh : 10 ≤ s.H) (hs : s.H^100 ≤ s.N) :
    |(randomMeanCol τ:ℝ) / exp s.logCol - 1| ≤ 4/((s.H:ℝ)-1)^2 := by
  have ⟨_,hk,_,_,hd⟩ := index s (by omega)
  have hl : Fintype.card (Outside R) - (R.card-1) = 2*s.k := by omega
  have h := Colour.Moments.reserve_mean τ (by omega) (by rwa [hN,hH])
    (by rw [hl]; exact even_two_mul _)
  dsimp only at h
  let e := Fintype.equivFinOfCardEq hN
  rw [hl,hH,hd,degrees_eq s τ hH (by omega) e,Colour.Palette.B,Nat.cast_pow] at h
  rw [Input.logCol,exp_add,exp_sub,exp_add,exp_natCast_mul,exp_log (by positivity),
    exp_log (by positivity)]
  exact h


lemma level_eq (hh : 2 ≤ s.H) : StsV4.level s.N s.H = s.I := by
  obtain ⟨hm,_,hr,hi,_⟩ := index s hh
  have e : 2*s.m = s.H*(s.H-1) := by
    rw [hm,Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  unfold StsV4.level
  omega

lemma pinned (hH : R.card = s.H) (hh : 2 ≤ s.H) (e : Outside R ≃ Fin s.N) :
    IsPinnedList s.N s.H (dStar τ ∘ e.symm) := by
  obtain ⟨hm,hk,hr,hi,_⟩ := index s hh
  have := s.hk'
  refine ⟨hh,by omega,by omega,fun v => ?_,?_,by omega⟩
  · simp only [Function.comp_apply,dStar,hH]
    split <;> simp
  · simpa only [Function.comp_apply,hH] using star_count τ (by omega) e

lemma dense (h : 4*s.H ≤ s.N) : (s.H:ℝ)/2 ≤ s.N*(1-s.I/s.B) := by
  have hb := s.posB
  have hh := s.hh
  have hn := s.hn
  have hu : 4*(s.H:ℝ) ≤ s.N := by exact_mod_cast h
  rw [show 1-(s.I:ℝ)/s.B = (s.B-s.I)/s.B by field_simp,
    ← mul_div_assoc,le_div_iff₀ hb]
  rw [Input.B,s.hi,level]
  nlinarith [mul_nonneg (mul_nonneg s.posN.le hh.le) (show 0 ≤ (s.N:ℝ)-2*s.H+3 by linarith)]

variable {a A D : ℝ}

lemma growth (ha : 0 < a) (hu : a < 1/100) (hA : 0 < A) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, A*(n:ℝ)^a ≤ H → (H:ℝ) ≤ D*(n:ℝ)^a →
      10 ≤ H ∧ 4*H ≤ n-H ∧ H^100 ≤ n-H ∧
      A*((n-H:ℕ):ℝ)^a ≤ H ∧ (H:ℝ) ≤ (D*2^a)*((n-H:ℕ):ℝ)^a ∧
      ((n-H:ℕ):ℝ)^(a/2) ≤ (H:ℝ)/2 := by
  have r {x : ℝ} (hx : 0 < x) : Tendsto (fun n : ℕ => (n:ℝ)^x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,(r ha).eventually (eventually_ge_atTop (10/A)),
    (r (show 0 < 1-a*100 by linarith)).eventually (eventually_ge_atTop (2*D^100)),
    (r (show 0 < a/2 by linarith)).eventually (eventually_ge_atTop (2/A))] with n hn h k l
  intro H lo up
  have hn' : 0 < (n:ℝ) := by positivity
  have ht : 10 ≤ H := by
    have : (10:ℝ) ≤ H := by linarith [(div_le_iff₀ hA).mp h]
    exact_mod_cast this
  have hp : 2*H^100 ≤ n := by
    have e : (2:ℝ)*H^100 ≤ n := calc
      _ ≤ 2*(D*(n:ℝ)^a)^100 := by gcongr
      _ = 2*D^100 * (n:ℝ)^(a*100) := by
        rw [mul_pow,mul_assoc,← Real.rpow_mul_natCast hn'.le a 100]; norm_num
      _ ≤ (n:ℝ)^(1-a*100) * (n:ℝ)^(a*100) := by gcongr
      _ = n := by rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_one]
    exact_mod_cast e
  have hp' : 4*H ≤ H^100 := by
    calc
      _ ≤ H^2 := by nlinarith
      _ ≤ H^100 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : ((n-H:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n H
  refine ⟨ht,by omega,by omega,le_trans ?_ lo,up.trans ?_,?_⟩
  · gcongr
  · rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
    have : (n:ℝ) ≤ 2*((n-H:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-H) by omega)
    gcongr
  · calc
      _ ≤ (n:ℝ)^(a/2) := by gcongr
      _ ≤ (A*(n:ℝ)^a)/2 := by
        have w := mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp l)
          (Real.rpow_pos_of_pos hn' (a/2)).le
        rw [mul_right_comm,← Real.rpow_add hn',add_halves] at w
        linarith
      _ ≤ _ := by gcongr


structure Data (a A D : ℝ) where
  n : ℕ
  R : Finset (Fin n)
  τ : ReservePattern R
  i : Input
  hn : n = i.N+i.H
  hr : R.card = i.H
  hh : 10 ≤ i.H
  hs : i.H^100 ≤ i.N
  ht : 4*i.H ≤ i.N
  lo : A*(i.N:ℝ)^a ≤ i.H
  up : (i.H:ℝ) ≤ (D*2^a)*(i.N:ℝ)^a
  den : (i.N:ℝ)^(a/2) ≤ (i.H:ℝ)/2

namespace Data
variable (x : Data a A D)

lemma card : Fintype.card (Outside x.R) = x.i.N := by
  rw [card_outside,Fintype.card_fin,x.hr,x.hn,Nat.add_sub_cancel]

def E := Fintype.equivFinOfCardEq x.card
def p := (pinProb x.τ:ℝ)
def u := (UH x.τ:ℝ)
def c := (randomMeanCol x.τ:ℝ) / exp x.i.logCol
def y := log ((aI x.R:ℝ) / exp x.i.logA)
def z := log (x.p / exp x.i.logP₀) - ((x.i.H:ℝ)+1)/4

lemma pin (hp : PinningLog) (ha : 0 < a) (hu : a < 1/100) (hA : 0 < A) (hD : 0 < D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ M, ∀ d : Data a A D, M ≤ d.i.N → 0 < d.p ∧ |d.z| ≤ ε := by
  obtain ⟨M,h⟩ := hp ha (by linarith) hA (show 0 < D*2^a by positivity) ε he
  refine ⟨M,fun d hd => ?_⟩
  have hh := d.hh
  have t := h _ hd _ d.lo d.up _ (pinned d.i d.τ d.hr (by omega) d.E)
  rw [pin_model d.i d.τ d.hr (by omega) d.E] at t
  unfold z p
  rw [pin_eq _ d.card d.E,d.hr]
  exact t

lemma count (ha : 0 < a) (hu : a < 1/100) (A D : ℝ) :
    ∃ C : ℝ, ∃ M, ∀ d : Data a A D, M ≤ d.i.N →
      0 < (aI d.R:ℝ) ∧ |d.y| ≤ C * log d.i.N / d.i.N := by
  obtain ⟨C,M,h⟩ := Partial.Theorem12.main_thm_1_2_count
    (show 0 < a/2 by linarith) (by linarith)
  refine ⟨C,M,fun d hd => ?_⟩
  obtain ⟨θ,b,e⟩ := h _ hd _ (bulk d.i) (d.den.trans (dense d.i d.ht))
  have hi : aI d.R = PalomarStsV4.partialStsCount d.i.N d.i.I := by
    rw [aI_eq,Fintype.card_fin,d.hr,d.hn,Nat.add_sub_cancel,level_eq d.i
      (by have := d.hh; omega)]
    rfl
  unfold y
  rw [hi,e,partial_eq, mul_div_cancel_left₀ _ (exp_pos _).ne',log_exp]
  exact ⟨by positivity,b⟩

lemma combine (hp : 0 < x.p) (ha : 0 < (aI x.R:ℝ)) :
    x.i.fourTerms * exp (((x.i.H:ℝ)+1)/4) / mainTerm ((x.i.N:ℝ)+x.i.H) *
      exp x.y * exp x.z * x.c = x.u / exp (mainStsLog x.n) := by
  have hn := x.i.posN
  have hh := x.i.hh
  have e : x.n - x.R.card = x.i.N := by rw [x.hr,x.hn,Nat.add_sub_cancel]
  have m := (index x.i (by have := x.hh; omega)).1
  rw [main_eq (by positivity),log_eq,show (x.n:ℝ) = x.i.N+(x.i.H:ℝ) by exact_mod_cast x.hn,
    y,z,exp_sub,exp_log (by positivity),exp_log (by positivity),c,u,UH,Fintype.card_fin,e,x.hr,
    ← m,Input.fourTerms,p]
  push_cast
  rw [show PalomarStsV4.aI x.R = aI x.R from rfl,
    show PalomarStsV4.pinProb x.τ = pinProb x.τ from rfl]
  field_simp

theorem limit (hp : PinningLog) (ha : 0 < a) (hu : a < 1/100) (hA : 0 < A) (hD : 0 < D)
    (d : ℕ → Data a A D) (hn : Tendsto (fun t => (d t).n) atTop atTop) :
    Tendsto (fun t => (d t).u / exp (mainStsLog (d t).n)) atTop (𝓝 1) := by
  have hN : Tendsto (fun t => (d t).i.N) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (2*b))] with t ht
    have := (d t).ht
    have := (d t).hn
    omega
  have hR : Tendsto (fun t => ((d t).i.N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hH : Tendsto (fun t => ((d t).i.H:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ ((tendsto_rpow_atTop (show 0 < a/2 by linarith)).comp hR)
    intro t
    exact (d t).den.trans (half_le_self (by positivity))
  have hw : Tendsto (fun t => ((d t).i.H:ℝ)^4/(d t).i.N) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun t => ?_) hH.inv_tendsto_atTop
    have hh := (d t).hh
    have hn := (d t).i.posN
    have hy := (d t).i.hh
    simp only [Pi.inv_apply]
    rw [div_le_iff₀ hn,← div_eq_inv_mul,le_div_iff₀ hy,← pow_succ]
    exact_mod_cast (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 100)).trans (d t).hs
  have hc : Tendsto (fun t => (d t).c) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hv := (tendsto_const_nhds (x := (4:ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_atTop_add_const_right _ (-1) hH))
    exact squeeze_zero (fun _ => dist_nonneg) (fun t => by
      rw [Real.dist_eq]; exact colour _ _ (d t).card (d t).hr (d t).hh (d t).hs) hv
  obtain ⟨C,M,h⟩ := count ha hu A D
  have hy : Tendsto (fun t => (d t).y) atTop (𝓝 0) := by
    have hl := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hR).const_mul C
    simp only [Function.comp_def,Real.rpow_one,mul_zero,← mul_div_assoc] at hl
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ((hN.eventually
      (eventually_ge_atTop M)).mono fun t ht => (h _ ht).2) hl
  have hz : Tendsto (fun t => (d t).z) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨L,hl⟩ := pin hp ha hu hA hD (half_pos he)
    filter_upwards [hN.eventually (eventually_ge_atTop L)] with t ht
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (hl _ ht).2 (half_lt_self he)
  have g := (((corrected_ledger (s := fun t => (d t).i) hH hw).mul hy.rexp).mul hz.rexp).mul hc
  simp only [exp_zero,mul_one] at g
  apply g.congr'
  obtain ⟨L,hl⟩ := pin hp ha hu hA hD zero_lt_one
  filter_upwards [hN.eventually (eventually_ge_atTop M),hN.eventually (eventually_ge_atTop L)]
    with t hm hl'
  exact (d t).combine (hl _ hl').1 (h _ hm).1

end Data


theorem prop_2_2_of_thm13 (hp : PinningLog) {a A₁ A₂ : ℝ}
    (h0 : 0 < a) (h1 : a < 1 / 100) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ R : Finset (Fin n),
      A₁ * (n : ℝ) ^ a ≤ R.card → (R.card : ℝ) ≤ A₂ * (n : ℝ) ^ a → ∀ τ : ReservePattern R,
        0 < UH τ ∧ |Real.log (UH τ : ℝ) - mainStsLog n| ≤ ε := by
  intro ε he
  by_contra! bad
  obtain ⟨M,hm⟩ := eventually_atTop.1 (growth h0 h1 hA₁ hA₂)
  have aux (t : ℕ) : ∃ d : Data a A₁ A₂, t ≤ d.n ∧
      ¬(0 < d.u ∧ |log d.u-mainStsLog d.n| ≤ ε) := by
    obtain ⟨n,hn,had,R,lo,up,τ,h⟩ := bad (max M t)
    obtain ⟨hh,ht,hs,l,u,de⟩ := hm n (by omega) _ lo up
    have en : n-R.card+R.card = n := by omega
    obtain ⟨i,hi,hj⟩ := admissible_indices (n-R.card) R.card (by omega) ht (by rwa [en])
    refine ⟨⟨n,R,τ,i,by rw [hi,hj,en],hj.symm,by rwa [hj],by rwa [hi,hj],
      by rwa [hi,hj],by rwa [hi,hj],by rwa [hi,hj],by rwa [hi,hj]⟩,by dsimp; omega,?_⟩
    change ¬ (0 < (UH τ:ℝ) ∧ _)
    exact fun ⟨p,q⟩ => (h (by exact_mod_cast p)).not_ge q
  choose d hd using aux
  have l := Data.limit hp h0 h1 hA₁ hA₂ d (tendsto_atTop_mono (fun t => (hd t).1) tendsto_id)
  have r := l.log one_ne_zero
  rw [log_one] at r
  obtain ⟨t,ht,hr⟩ := ((l.eventually (lt_mem_nhds zero_lt_one)).and
    (Metric.tendsto_nhds.mp r ε he)).exists
  have p := (lt_div_iff₀ (exp_pos _)).mp ht
  rw [zero_mul] at p
  rw [Real.dist_eq,sub_zero,log_div p.ne' (exp_pos _).ne',log_exp] at hr
  exact (hd t).2 ⟨p,hr.le⟩


abbrev orders := atTop ⊓ 𝓟 {n : ℕ | Admissible n}

def Proposition22 : Prop :=
  ∀ {a A₁ A₂ : ℝ}, 0 < a → a < 1/100 → 0 < A₁ → 0 < A₂ →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ R : Finset (Fin n),
      A₁ * (n : ℝ) ^ a ≤ R.card → (R.card : ℝ) ≤ A₂ * (n : ℝ) ^ a → ∀ τ : ReservePattern R,
        0 < UH τ ∧ |log (UH τ : ℝ) - mainStsLog n| ≤ ε

def calR := (pinnedMeanCol τ:ℝ) / (randomMeanCol τ:ℝ)

/-- A single sequence of patterns on the admissible tail suffices. -/
def Transfer : Prop :=
  ∃ a A D : ℝ, 0 < a ∧ a < 1/100 ∧ 0 < A ∧ 0 < D ∧
    ∃ r : ℕ → ℝ, Tendsto r orders (𝓝 1) ∧
      ∀ᶠ n in orders, ∃ R : Finset (Fin n), A*(n:ℝ)^a ≤ R.card ∧
        (R.card:ℝ) ≤ D*(n:ℝ)^a ∧ ∃ τ : ReservePattern R, calR τ = r n

lemma finite_bounds (h : 0 < UH τ) :
    (1-(StsV4.varrho n R.card:ℝ)) * stsCount n ≤ calR τ * (UH τ:ℝ) ∧
      calR τ * (UH τ:ℝ) ≤ stsCount n := by
  have hz : randomMeanCol τ ≠ 0 := by
    intro e
    rw [UH,e,mul_zero] at h
    exact lt_irrefl _ h
  have e : calR τ * (UH τ:ℝ) =
      ((((n-R.card).descFactorial (R.card.choose 2) : ℕ):ℝ) * (QH τ:ℝ)) := by
    rw [calR,UH,Fintype.card_fin,← Rat.cast_natCast (α := ℝ) (QH τ),QH_factorization,
      show PalomarStsV4.aI R = aI R from rfl,show PalomarStsV4.pinProb τ = pinProb τ from rfl]
    push_cast
    have : (randomMeanCol τ:ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp
  rw [e]
  exact_mod_cast pattern_bounds τ

lemma rho_bound (hn : 4 ≤ n) (h : 1 ≤ R.card) (_hd : 0 < D)
    (hu : (R.card:ℝ) ≤ D*(n:ℝ)^a) :
    (StsV4.varrho n R.card:ℝ) ≤ 8*D^4/(n:ℝ)^(1-a*4) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have c : (R.card.choose 3:ℝ) ≤ (R.card:ℝ)^4 := by
    exact_mod_cast (Nat.choose_le_pow R.card 3).trans (Nat.pow_le_pow_right h (by decide : 3 ≤ 4))
  have d : (R.card.choose 4:ℝ) ≤ (R.card:ℝ)^4 := by exact_mod_cast Nat.choose_le_pow _ _
  have er : (n:ℝ)^(a*4) = ((n:ℝ)^a)^4 := by
    simpa using Real.rpow_mul_natCast hn0.le a 4
  unfold StsV4.varrho
  push_cast
  rw [Real.rpow_sub hn0,Real.rpow_one,er,div_div_eq_mul_div]
  calc
    _ ≤ (4*(R.card:ℝ)^4)/((n:ℝ)/2) := by gcongr <;> linarith
    _ = 8*(R.card:ℝ)^4/n := by ring
    _ ≤ 8*(D*(n:ℝ)^a)^4/n := by gcongr
    _ = _ := by ring

theorem main_thm_1_1_of_transfer (h : Proposition22) (transfer : Transfer) :
    Tendsto (fun n : ℕ => Real.log (PalomarStsV4.stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) ∧
    Tendsto (fun n : ℕ => (PalomarStsV4.stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) := by
  obtain ⟨a,A,D,ha,hu,hA,hD,r,hr,t⟩ := transfer
  let f (n : ℕ) := (stsCount n:ℝ)/mainStsFormula n
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) orders atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  let w (n : ℕ) := 8*D^4/(n:ℝ)^(1-a*4)
  have hw : Tendsto w orders (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp ht)
  have hb : Tendsto (fun n => 1-w n) orders (𝓝 1) := by simpa using hw.const_sub 1
  have hf : Tendsto f orders (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have cont : ContinuousAt (fun z : ℝ => exp z) 0 := continuous_exp.continuousAt
    obtain ⟨δ,hδ,e⟩ := Metric.continuousAt_iff.mp cont (ε/4) (by positivity)
    obtain ⟨M,hm⟩ := h ha hu hA hD (δ/2) (by positivity)
    have l := hr.mul_const (1-ε/4)
    have u := (hr.mul_const (1+ε/4)).div hb one_ne_zero
    have ev : ∀ᶠ n in orders, 4 ≤ n ∧ M ≤ n ∧ Admissible n ∧
        ∀ H : ℕ, A*(n:ℝ)^a ≤ H → (H:ℝ) ≤ D*(n:ℝ)^a → 10 ≤ H := by
      apply eventually_inf_principal.mpr
      filter_upwards [growth ha hu hA hD,eventually_ge_atTop 4,eventually_ge_atTop M]
        with n g b c
      exact fun hn => ⟨b,c,hn,fun H lo up => (g H lo up).1⟩
    filter_upwards [t,ev,hr.eventually (lt_mem_nhds zero_lt_one),
      hb.eventually (lt_mem_nhds zero_lt_one),
      l.eventually (lt_mem_nhds (show 1-ε < 1*(1-ε/4) by linarith)),
      u.eventually (gt_mem_nhds (show 1*(1+ε/4)/1 < 1+ε by linarith))] with n p v rp wp bl bu
    obtain ⟨R,lo,up,τ,eq⟩ := p
    obtain ⟨hn,m,ad,g⟩ := v
    obtain ⟨pos,err⟩ := hm n m ad R lo up τ
    have pos' : 0 < (UH τ:ℝ) := by exact_mod_cast pos
    have q := e (x := log (UH τ:ℝ)-mainStsLog n) (by
      rw [Real.dist_eq,sub_zero]; linarith)
    rw [exp_zero,Real.dist_eq,exp_sub,exp_log pos',abs_lt] at q
    obtain ⟨b,c⟩ := finite_bounds τ pos
    rw [eq] at b c
    have a' := rho_bound (R := R) hn (by have := g _ lo up; omega) hD up
    have k : (1-w n) * stsCount n ≤ r n * (UH τ:ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left a' 1) (by positivity)) b
    unfold f
    rw [Real.dist_eq,abs_lt,formula n (by omega)]
    constructor
    · have j := (mul_le_mul_of_nonneg_left (show 1-ε/4 ≤ (UH τ:ℝ)/exp (mainStsLog n)
        by linarith) rp.le)
      rw [← mul_div_assoc] at j
      linarith [j.trans (div_le_div_of_nonneg_right c (exp_pos (mainStsLog n)).le)]
    · have j := mul_le_mul_of_nonneg_left (show (UH τ:ℝ)/exp (mainStsLog n) ≤ 1+ε/4
        by linarith) rp.le
      rw [← mul_div_assoc] at j
      have jj := (div_le_div_of_nonneg_right k (exp_pos (mainStsLog n)).le).trans j
      rw [mul_div_assoc] at jj
      change r n * (1+ε/4)/(1-w n) < 1+ε at bu
      linarith [(le_div_iff₀' wp).mpr jj]
  refine ⟨?_,hf⟩
  have hl := hf.log one_ne_zero
  rw [log_one] at hl
  apply hl.congr'
  filter_upwards [hf.eventually (lt_mem_nhds zero_lt_one),
    (eventually_ge_atTop 1).filter_mono (show orders ≤ (atTop : Filter ℕ) from inf_le_left)]
    with n p hn
  unfold f at *
  rw [formula n hn] at p ⊢
  have q := (lt_div_iff₀ (exp_pos _)).mp p
  rw [zero_mul] at q
  rw [log_div q.ne' (exp_pos _).ne',log_exp]
  rfl

theorem main_thm_1_1_log_of_transfer (h : Proposition22) (transfer : Transfer) :
    Tendsto (fun n : ℕ => Real.log (PalomarStsV4.stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) :=
  (main_thm_1_1_of_transfer h transfer).1

theorem main_thm_1_1_ratio_of_transfer (h : Proposition22) (transfer : Transfer) :
    Tendsto (fun n : ℕ => (PalomarStsV4.stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) :=
  (main_thm_1_1_of_transfer h transfer).2

theorem count_of_pinning_and_transfer (pin : PinningLog) (transfer : Transfer) :
    Tendsto (fun n : ℕ => Real.log (PalomarStsV4.stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) ∧
    Tendsto (fun n : ℕ => (PalomarStsV4.stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) :=
  main_thm_1_1_of_transfer (fun {_ _ _} => prop_2_2_of_thm13 pin) transfer

#print axioms main_thm_1_1_log_of_transfer
#print axioms main_thm_1_1_ratio_of_transfer
#print axioms count_of_pinning_and_transfer
#print axioms prop_2_2_of_thm13
#print axioms main_thm_1_1_of_transfer

end StsV4.Ledger.Bridge
end
end
