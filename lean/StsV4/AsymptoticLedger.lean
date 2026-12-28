module

public import Mathlib
public import StsV4.SecondOrderSystem

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
open Filter Topology Real Finset

namespace StsV4.Ledger
open Stirling

theorem even_double (D : ℕ) (he : Even D) :
    D.doubleFactorial = 2^(D/2) * (D/2).factorial := by
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact Nat.doubleFactorial_two_mul _

theorem double_cancel (D : ℕ) (hd : 0 < D) :
    D.factorial / (D-1).doubleFactorial = D.doubleFactorial := by
  cases D with
  | zero => omega
  | succ k =>
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.succ_sub_one,
      Nat.mul_div_cancel _ (Nat.doubleFactorial_pos _)]

def remainder (n : ℕ) : ℝ :=
  log n.factorial - ((n:ℝ)*(log n - 1) + log (2*π*n)/2)

theorem log_stirling (n : ℕ) (hn : 0 < n) :
    0 ≤ remainder n ∧ remainder n ≤ 1/(12*n) := by
  have eq : remainder n = log (stirlingSeq n) - log (√π) := by
    rw [remainder, log_stirlingSeq_formula, log_div (by positivity) (by positivity),
      log_exp, log_sqrt Real.pi_pos.le, log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity),
      log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (π:ℝ) ≠ 0),
      log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    ring
  rw [eq]
  refine ⟨sub_nonneg.mpr (log_le_log (by positivity) (sqrt_pi_le_stirlingSeq hn.ne')), ?_⟩
  have lim := (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)).log
    (by positivity : √π ≠ 0)
  apply le_of_tendsto (tendsto_const_nhds.sub lim)
  filter_upwards with k
  change log (stirlingSeq n) - log (stirlingSeq (k+n)) ≤ _
  let a (i : ℕ) := log (stirlingSeq (i+n))
  let b (i : ℕ) : ℝ := 1/(12*(i+n))
  have h (i : ℕ) (_ : i ∈ range k) : a i - a (i+1) ≤ b i - b (i+1) := by
    dsimp [a,b]
    rw [Nat.add_right_comm i 1 n]
    apply (log_stirlingSeq_sdiff_le _).trans
    push_cast
    have : 0 < (i:ℝ)+n := by positivity
    field_simp
    nlinarith
  have hs := sum_le_sum h
  rw [sum_range_sub', sum_range_sub'] at hs
  simpa [a,b] using hs.trans (sub_le_self (b 0) (show 0 ≤ b k by unfold b; positivity))

theorem log_even (k : ℕ) (hk : 0 < k) :
    log (Nat.doubleFactorial (2*k)) =
      (k:ℝ)*(log (2*k)-1) + log (π*(2*k))/2 + remainder k := by
  rw [Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity), log_pow, remainder,
    show π*(2*(k:ℝ)) = 2*π*k by ring, log_mul (by norm_num) (by positivity : (k:ℝ) ≠ 0)]
  ring

theorem log_odd (k : ℕ) (hk : 0 < k) :
    log (Nat.doubleFactorial (2*k-1)) =
      (k:ℝ)*(log (2*k)-1) + log 2/2 + remainder (2*k) - remainder k := by
  have e : (2*k).factorial = (2*k).doubleFactorial * (2*k-1).doubleFactorial := by
    generalize ha : 2*k = a
    cases a with
    | zero => omega
    | succ i => exact Nat.factorial_eq_mul_doubleFactorial i
  have h := congrArg (fun n : ℕ => log (n:ℝ)) e
  have h₁ := Nat.doubleFactorial_pos (2*k)
  have h₂ := Nat.doubleFactorial_pos (2*k-1)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_even k hk] at h
  rw [show remainder (2*k) = log (2*k).factorial -
      ((↑(2*k : ℕ):ℝ)*(log (↑(2*k : ℕ):ℝ)-1) + log (2*π*↑(2*k : ℕ))/2) from rfl]
  rw [h, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (2:ℝ) π, log_mul (by norm_num)
    (by positivity : π*(2*(k:ℝ)) ≠ 0)]
  ring

/-- The leading depletion term in the injection count cannot be dropped
uniformly in the range H³/N → 0. -/
theorem injection_bounds (N m : ℕ) (hN : 0 < N) (hm : 2*m ≤ N) :
    let loss := (m:ℝ)*log N - log (N.descFactorial m)
    (m:ℝ)*(m-1)/(2*N) ≤ loss ∧ loss ≤ (m:ℝ)*(m-1)/N := by
  dsimp
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have hp : 0 < N.descFactorial m := Nat.descFactorial_pos.mpr (by omega)
    have hx : (m:ℝ) < N := by exact_mod_cast (show m < N by omega)
    have hy : 2*(m:ℝ) ≤ N := by exact_mod_cast (show 2*m ≤ N by omega)
    have hn : 0 < (N:ℝ) := by positivity
    have hz := sub_pos.mpr hx
    have l := Real.log_le_sub_one_of_pos (div_pos hz hn)
    have u := Real.log_le_sub_one_of_pos (div_pos hn hz)
    rw [log_div hz.ne' hn.ne'] at l
    rw [log_div hn.ne' hz.ne'] at u
    have up : (N:ℝ)/(N-m)-1 ≤ 2*m/N := by
      rw [sub_le_iff_le_add]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) m)]
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega),
      log_mul hz.ne' (by positivity), Nat.cast_succ]
    constructor
    · have eq : ((N:ℝ)-m)/N - 1 = -(m:ℝ)/N := by field_simp; ring
      rw [eq] at l
      field_simp at lo l ⊢
      linarith
    · have step := u.trans up
      field_simp at hi step ⊢
      linarith

def level (N H : ℝ) := (N^2-N-N*H+H^2-H)/6
def pairs (H : ℝ) := H*(H-1)/2
def degreeSum (N H : ℝ) := N*H-2*pairs H

/-- Seven terms of the packing expansion. The last three variables
represent log 2, log 3 and log π. -/
def packing (N H l e a b r : ℝ) :=
  level N H*l - N/3 + H/3 +
  ((N*H-H^2+H)/6-H^2/12) - 2*level N H +
  (degreeSum N H/2*(l-e)+H*(H-2)/2) +
  (-l-(r-b)/2) + ((N+1)*(5/12-a/2)-H/12) +
  (-(e-l)/2+a-11/72)

def pinColour (N H l e a r : ℝ) :=
  (N-1+H/2)*a + (N*H/2-pairs H)*e - N*H + (r+l+e)/2 + (H-1)/4

def target (N H l a : ℝ) :=
  ((N+H)*(N+H-1)/6)*l + N*H/6 + H^2/4 - H/6 -
    ((N+H)*(N+H-1))/3 + (1/12+a/2)*(N+H)

theorem packing_expansion (N H l e a b r : ℝ) :
    packing N H l e a b r =
      N^2/6*(l-2) + N*((H/3-1/6)*l-H/2*e+H/2+5/12-a/2) +
      pairs H*(e-2/3*l)-H^2/12-H/4-(a+r+l+e)/2+a+b/2+19/72 := by
  unfold packing level degreeSum pairs
  ring

theorem cancellation (N H l e a b r : ℝ) :
    pairs H*l + packing N H l e a b r + pinColour N H l e a r + (H+1)/4 =
      target N H l a + 19/72 + (b-a)/2 := by
  unfold packing level degreeSum pairs pinColour target
  unfold pairs
  ring

theorem constant_factor : exp (19/72 + (log 3 - log 2)/2) =
    √(3/2) * exp (19/72) := by
  rw [exp_add, ← log_div (by norm_num) (by norm_num), ← log_sqrt (by norm_num),
    exp_log (by positivity), mul_comm]


/-! Put x = H/N, y = 1/H. The entire quadratic-scale residual is a
linear combination of six logarithms plus a rational function. -/
open SecondOrder

def R (x y : ℝ) := 1-x*y
def J (x y : ℝ) := 1-x+x*y
def d (x y : ℝ) := x*J x y
def i₀ (x y : ℝ) := R x y-d x y
def j₀ (x y : ℝ) := (1+x)*(1+x-x*y)
def prob (x y : ℝ) := d x y/R x y

def body (x y a b c e h k : ℝ) :=
  i₀ x y/6*(a-b+c) + d x y/2*(e+c) - j₀ x y/6*h -
  2*x^2*y/3+x^2+x*y/3 + x*y*(-prob x y/3-(prob x y)^2/12+x/12-(k-c)/2)

def core (x y : ℝ) := body x y (log (1-2*x*y)) (log (i₀ x y)) (log (R x y))
    (log (J x y)) (log (1+x)) (log (R x y - d x y/2))

def quad (x a b : ℝ) := x*a + x^2*(b-a^2/2)
def remLog (x a b : ℝ) := log (1+x*a+x^2*b) - quad x a b
def cubic (x y : ℝ) :=
  -x*y^3/6+x*y^2/3-5*x*y/12+x/4+y^3/3-y^2/6-2*y/3+1/2+
  y^2/2-3*y/16+y*((1-2*y)/(3*R x y)-(J x y)^2/(12*R x y^2))

set_option maxHeartbeats 1600000 in
theorem core_identity (x y : ℝ) (hr : R x y ≠ 0) :
    core x y =
    x^3*cubic x y +
    i₀ x y/6*(remLog x (-2*y) 0-remLog x (-y-1) (1-y)+remLog x (-y) 0) +
    d x y/2*(remLog x (y-1) 0+remLog x (-y) 0) -
    j₀ x y/6*remLog x 1 0 -
    x*y/2*(remLog x (-y-1/2) ((1-y)/2)-remLog x (-y) 0) := by
  have ep : prob x y = x-x^2*((1-2*y)/R x y) := by
    unfold prob d J
    field_simp
    unfold R
    ring
  have eq : -(prob x y)/3-(prob x y)^2/12+x/12 =
      -x/4+x^2*((1-2*y)/(3*R x y)-(J x y)^2/(12*R x y^2)) := by
    nth_rw 1 [ep]
    unfold prob d
    field_simp
    ring
  unfold core body remLog
  rw [eq, show 1+x*(-2*y)+x^2*0 = 1-2*x*y by ring,
      show 1+x*(-y-1)+x^2*(1-y) = i₀ x y by unfold i₀ d J R; ring,
      show 1+x*(-y)+x^2*0 = R x y by unfold R; ring,
      show 1+x*(y-1)+x^2*0 = J x y by unfold J; ring,
      show 1+x*1+x^2*0 = 1+x by ring,
      show 1+x*(-y-1/2)+x^2*((1-y)/2) = R x y-d x y/2 by unfold d J R; ring]
  unfold cubic quad i₀ d j₀ J R
  ring

variable {α : Type} {F : Filter α} {x y W : α → ℝ}

lemma log_small (hx : Tendsto x F (𝓝 0)) (hw : Tendsto (fun t => W t*x t^3) F (𝓝 0))
    {a b : α → ℝ} {A B : ℝ} (ha : Tendsto a F (𝓝 A)) (hb : Tendsto b F (𝓝 B)) :
    Tendsto (fun t => W t*remLog (x t) (a t) (b t)) F (𝓝 0) := by
  let z := fun t => a t+x t*b t
  have hz : Tendsto z F (𝓝 A) := by simpa [z] using ha.add (hx.mul hb)
  have hxz : Tendsto (fun t => -(x t*z t)) F (𝓝 0) := by simpa using (hx.mul hz).neg
  have h₁ : Tendsto (fun t => W t * (log (1+x t*z t) -
      (x t*z t - (x t*z t)^2/2))) F (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun t =>
      |W t*x t^3| * |z t|^3 / (1 - |-(x t*z t)|)) F (𝓝 0) by
        simpa [Pi.div_def] using (hw.abs.mul (hz.abs.pow 3)).div
          (tendsto_const_nhds (x := (1:ℝ)) |>.sub hxz.abs) (by norm_num))
    filter_upwards [hxz.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht
    have h := Real.abs_log_sub_add_sum_range_le ht 2
    simp only [sum_range_succ,sum_range_zero] at h
    norm_num at h
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,mul_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    convert h using 1 <;> simp [abs_mul,mul_pow]
    ring_nf
  have h₂ := hw.mul (((ha.mul hb).neg).sub ((hx.mul (hb.pow 2)).div_const 2))
  have h := h₁.add h₂
  simp only [zero_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards with t
  unfold remLog quad z
  ring_nf


theorem core_limit (hx : Tendsto x F (𝓝 0)) (hy : Tendsto y F (𝓝 0))
    (hw : Tendsto (fun t => W t*x t^3) F (𝓝 0)) :
    Tendsto (fun t => W t*core (x t) (y t)) F (𝓝 0) := by
  have hp := hx.prodMk_nhds hy
  have cont (f : ℝ → ℝ → ℝ) (h : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (0,0)) :
      Tendsto (fun t => f (x t) (y t)) F (𝓝 (f 0 0)) := h.tendsto.comp hp
  have r := cont R (by unfold R; fun_prop)
  have i := cont i₀ (by unfold i₀ d J R; fun_prop)
  have j := cont j₀ (by unfold j₀; fun_prop)
  have hd := cont d (by unfold d J; fun_prop)
  have hc := cont cubic (by unfold cubic J R; fun_prop (disch := norm_num))
  have z := tendsto_const_nhds (f := F) (x := (0:ℝ))
  have o := tendsto_const_nhds (f := F) (x := (1:ℝ))
  have a := log_small hx hw (hy.const_mul (-2)) z
  have b := log_small hx hw (hy.neg.sub o) (o.sub hy)
  have c := log_small hx hw hy.neg z
  have e := log_small hx hw (hy.sub o) z
  have h := log_small hx hw o z
  have k := log_small hx hw (hy.neg.sub (o.div_const 2)) ((o.sub hy).div_const 2)
  have res := ((((hw.mul hc).add ((i.div_const 6).mul ((a.sub b).add c))).add
    ((hd.div_const 2).mul (e.add c))).sub ((j.div_const 6).mul h)).sub
    (((hx.mul hy).div_const 2).mul (k.sub c))
  simp only [zero_mul,mul_zero,zero_add,sub_zero] at res
  refine res.congr' ?_
  filter_upwards [r.eventually_ne (by norm_num [R] : R 0 0 ≠ 0)] with t ht
  rw [core_identity _ _ ht]
  ring


def small (x y : ℝ) :=
  (log (R x y) - log (i₀ x y))/2 + f (1-prob x y) - (5/12-log 2/2) +
    regular (1-prob x y) - (log 2-11/72)

lemma small_zero : small 0 0 = 0 := by
  norm_num [small,f,regular,prob,i₀,R,d,J]
  ring

lemma small_cont : ContinuousAt (fun p : ℝ × ℝ => small p.1 p.2) (0,0) := by
  unfold small f regular prob i₀ R d J
  fun_prop (disch := norm_num)

def packLog (N H x y : ℝ) :=
  level N H*(log N + log (1-2*x*y) - (log (i₀ x y)-log (R x y))-2) -
  degreeSum N H/2*(log H-log N+log (J x y)-log (R x y)) -
  (log π-log 3+2*log N+log (i₀ x y))/2 -
  (log H-log N+log (J x y)-log (R x y))/2 +
  (N+1)*f (1-prob x y) + regular (1-prob x y)

def colourLog (N H x y : ℝ) :=
  (N-1+H/2)*log 2 + degreeSum N H/2*log H + degreeSum N H*log (J x y) -
  degreeSum N H + (log π+log N+log H+log (J x y))/2 + (H-1)/4

def mainLog (n : ℝ) :=
  n*(n-1)/6*(log n-2) + (1/12+log 2/2)*n + 19/72 + (log 3-log 2)/2

lemma f_log {x y : ℝ} (hr : R x y ≠ 0) (hb : R x y - d x y/2 ≠ 0) :
    f (1-prob x y) = (5/12-log 2/2) - prob x y/3 - (prob x y)^2/12 -
      (log (R x y-d x y/2)-log (R x y))/2 := by
  have e : 1+(1-prob x y) = 2*((R x y-d x y/2)/R x y) := by
    unfold prob
    field_simp
    ring
  rw [f,e,log_mul (by norm_num) (div_ne_zero hb hr),log_div hb hr]
  ring

set_option maxHeartbeats 2000000 in
theorem scaled_identity (N H : ℝ) (hn : 0 < N) (hh : 0 < H)
    (hr : R (H/N) (1/H) ≠ 0) (hb : R (H/N) (1/H)-d (H/N) (1/H)/2 ≠ 0) :
    let x := H/N
    let y := 1/H
    pairs H*log N + packLog N H x y + colourLog N H x y + (H+1)/4 - mainLog (N+H) =
      N^2*core x y + small x y := by
  intro x y
  have hlog : log (N+H) = log N + log (1+x) := by
    rw [← log_mul hn.ne' (by unfold x; positivity),show N*(1+x) = N+H by
      unfold x; field_simp]
  unfold packLog colourLog mainLog small core body
  rw [hlog,f_log hr hb]
  unfold level degreeSum pairs
  generalize log (i₀ x y) = a
  generalize log (J x y) = b
  generalize log (R x y) = c
  generalize log (R x y-d x y/2) = k
  generalize log (1-2*x*y) = e
  generalize log (1+x) = h
  generalize prob x y = p
  unfold i₀ j₀ d R J
  unfold x y
  field_simp
  ring

theorem analytic_ledger {n h : α → ℝ}
    (hn : ∀ᶠ t in F, 0 < n t) (hh : ∀ᶠ t in F, 0 < h t)
    (hx : Tendsto (fun t => h t/n t) F (𝓝 0))
    (hy : Tendsto (fun t => 1/h t) F (𝓝 0))
    (hw : Tendsto (fun t => h t^3/n t) F (𝓝 0)) :
    Tendsto (fun t => pairs (h t)*log (n t) + packLog (n t) (h t) (h t/n t) (1/h t) +
      colourLog (n t) (h t) (h t/n t) (1/h t) + (h t+1)/4 - mainLog (n t+h t)) F (𝓝 0) := by
  have hw' : Tendsto (fun t => (n t)^2*(h t/n t)^3) F (𝓝 0) := by
    refine hw.congr' ?_
    filter_upwards [hn] with t ht
    field_simp
  have hp := hx.prodMk_nhds hy
  have a := (core_limit hx hy hw').add (small_cont.tendsto.comp hp)
  simp only [Function.comp_def,small_zero,zero_add] at a
  have hr : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), R p.1 p.2 ≠ 0 ∧ R p.1 p.2-d p.1 p.2/2 ≠ 0 := by
    have hc : Continuous (fun p : ℝ × ℝ => R p.1 p.2) := by unfold R; fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => R p.1 p.2-d p.1 p.2/2) := by unfold R d J; fun_prop
    exact (hc.continuousAt.eventually_ne (by norm_num [R])).and
      (hd.continuousAt.eventually_ne (by norm_num [R,d,J]))
  refine a.congr' ?_
  filter_upwards [hn,hh,hp.eventually hr] with t ht ht' he
  exact (scaled_identity _ _ ht ht' he.1 he.2).symm


/-- log of the falling product from z+k down to z+1, including nonintegral z. -/
def fallLog (z : ℝ) (k : ℕ) := ∑ i ∈ range k, log (z+i+1)
def stir (x : ℝ) := (x+1/2)*log x-x
def ratioError (z : ℝ) (k : ℕ) := stir (z+k)-stir z-fallLog z k

lemma stir_step {x : ℝ} (hx : 0 < x) :
    0 ≤ stir (x+1)-stir x-log (x+1) ∧
    stir (x+1)-stir x-log (x+1) ≤ 1/(4*x)-1/(4*(x+1)) := by
  let w := 1/(2*x+1)
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : w < 1 := by unfold w; rw [div_lt_iff₀ (by positivity)]; linarith
  have e : (1+w)/(1-w) = (x+1)/x := by
    unfold w
    field_simp
    ring
  have a := sum_range_le_log_div hw hw' 1
  have b := log_div_le_sum_range_add hw hw' 0
  rw [e,log_div (by positivity) hx.ne'] at a b
  norm_num at a b
  have r : w/(1-w^2) = (2*x+1)/(4*x*(x+1)) := by
    unfold w
    have h : 0 < (2*x+1)^2-1 := by nlinarith
    field_simp
    ring
  rw [r] at b
  unfold w at a
  field_simp at a b
  unfold stir
  constructor
  · linarith
  · field_simp
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*x+1 by positivity)]

theorem ratio_bound {z : ℝ} (hz : 0 < z) (k : ℕ) :
    0 ≤ ratioError z k ∧ ratioError z k ≤ 1/(4*z) := by
  have h : 0 ≤ ratioError z k ∧ ratioError z k ≤ 1/(4*z)-1/(4*(z+k)) := by
    induction k with
    | zero => simp [ratioError,fallLog]
    | succ k ih =>
      have e : ratioError z (k+1) =
          ratioError z k + (stir (z+k+1)-stir (z+k)-log (z+k+1)) := by
        simp only [ratioError,fallLog,sum_range_succ,Nat.cast_succ,← add_assoc]
        ring
      rw [e,Nat.cast_succ,← add_assoc z]
      obtain ⟨a,b⟩ := stir_step (show 0 < z+k by positivity)
      exact ⟨add_nonneg ih.1 a, by linarith [ih.2]⟩
  exact ⟨h.1,h.2.trans (sub_le_self _ (by positivity))⟩


/-- Natural indices for the four explicit terms. L = 2k and D = 2r.
These equations also cover every admissible order in the stated range. -/
structure Input where
  N : ℕ
  H : ℕ
  m : ℕ
  I : ℕ
  k : ℕ
  r : ℕ
  hn : 2 < (N:ℝ)
  hh : 0 < (H:ℝ)
  hm : (m:ℝ) = pairs H
  hi : (I:ℝ) = level N H
  hk : 2*(k:ℝ) = (N:ℝ)-H+1
  hr : 2*(r:ℝ) = degreeSum N H
  hi' : 0 < I
  hk' : 0 < k
  hr' : 0 < r

namespace Input
variable (a : Input)

def B := (a.N:ℝ)*(a.N-1)/6
def z := (a.r:ℝ)/3
def X := (a.H:ℝ)/a.N
def Y := 1/(a.H:ℝ)

def logA :=
  (a.I:ℝ)*log (a.B*((a.N:ℝ)-2)) - log a.I.factorial +
  3*(fallLog a.z a.I - (a.I:ℝ)*log a.B) +
  ((a.N:ℝ)+1)*f (a.I/a.B) + g (a.I/a.B)

def degrees := ((a.N:ℝ)-a.m)*log a.H.factorial + a.m*log (a.H-2).factorial

def logP₀ := ((a.N:ℝ)-1)*log 2 + log (2*a.r).factorial - 2*(a.r:ℝ)*log a.N - a.degrees

def logCol := a.degrees + a.H*log (2*a.k-1).doubleFactorial -
  log (2*a.r-1).doubleFactorial + ((a.H:ℝ)-1)/4

def fourTerms := (a.N.descFactorial a.m:ℝ) * exp a.logA * exp a.logP₀ * exp a.logCol

lemma posN : 0 < (a.N:ℝ) := by linarith [a.hn]
lemma posZ : 0 < a.z := by have := a.hr'; unfold z; positivity
lemma posB : 0 < a.B := by
  unfold B
  have hn := a.posN
  have : 0 < (a.N:ℝ)-1 := by linarith [a.hn]
  positivity

lemma eqB : a.z + a.I = a.B := by
  unfold z B
  have h := a.hr
  unfold degreeSum pairs at h
  rw [a.hi,level]
  linarith

lemma eqJ : J a.X a.Y = 2*a.k/(a.N:ℝ) := by
  have := a.posN
  have := a.hh
  unfold J X Y
  rw [a.hk]
  field_simp

lemma eqR : R a.X a.Y = 6*a.B/(a.N:ℝ)^2 := by
  have := a.posN
  have := a.hh
  unfold R X Y B
  field_simp

lemma eqI : i₀ a.X a.Y = 6*a.I/(a.N:ℝ)^2 := by
  have := a.posN
  have := a.hh
  unfold i₀ d X Y R J
  rw [a.hi,level]
  field_simp
  ring

lemma eqQ : a.I/a.B = 1-prob a.X a.Y := by
  have := a.posN
  have := a.posB
  have h : R a.X a.Y ≠ 0 := by rw [a.eqR]; positivity
  rw [prob,← div_self h,← sub_div]
  change _ = i₀ a.X a.Y / R a.X a.Y
  rw [a.eqI,a.eqR]
  field_simp

lemma pack_formula :
    a.logA = packLog a.N a.H a.X a.Y - remainder a.I - 3*ratioError a.z a.I := by
  have hn := a.posN
  have hh := a.hh
  have hi := a.hi'
  have hk := a.hk'
  have hr := a.hr'
  have hb := a.posB
  have hz := a.posZ
  have h2 := sub_pos.mpr a.hn
  have hq : 1-(a.I:ℝ)/a.B = a.z/a.B := by
    field_simp
    linarith [a.eqB]
  have l1 : log (1-2*a.X*a.Y) = log ((a.N:ℝ)-2)-log a.N := by
    rw [← log_div h2.ne' hn.ne']
    congr 1
    unfold X Y
    field_simp
  have lp : log a.H-log a.N+log (J a.X a.Y)-log (R a.X a.Y) = log a.z-log a.B := by
    have e : a.z = a.H*(2*(a.k:ℝ))/6 := by
      have h := a.hr
      unfold degreeSum pairs at h
      rw [z,a.hk]
      linarith
    rw [a.eqJ,a.eqR,e, log_div (by positivity) hn.ne',log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_pow,
      log_mul (by norm_num : (6:ℝ) ≠ 0) hb.ne',log_mul hh.ne' (by positivity)]
    ring
  unfold logA packLog g remainder ratioError stir
  rw [hq,a.eqQ,lp,l1,a.eqB,a.eqR,a.eqI,← a.hi,← a.hr,
    log_mul hb.ne' h2.ne', log_div hz.ne' hb.ne',
    log_div (by positivity : 6*(a.I:ℝ) ≠ 0) (by positivity),
    log_div (by positivity : 6*a.B ≠ 0) (by positivity),log_pow,
    log_mul (by norm_num : (6:ℝ) ≠ 0) (by positivity : (a.I:ℝ) ≠ 0),
    log_mul (by norm_num : (6:ℝ) ≠ 0) hb.ne',
    log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : π ≠ 0),
    show log 6 = log 2 + log 3 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
  rw [← a.eqB,z]
  ring

lemma colour_formula :
    a.logP₀ + a.logCol = colourLog a.N a.H a.X a.Y + remainder a.r +
      a.H*(remainder (2*a.k)-remainder a.k) := by
  have hn := a.posN
  have hh := a.hh
  have hk := a.hk'
  have hr := a.hr'
  have h : (a.r:ℝ) = a.H*a.k := by
    have e := a.hr
    unfold degreeSum pairs at e
    nlinarith [congrArg (fun t : ℝ => a.H*t) a.hk]
  have e : log (2*a.r).factorial =
      log (2*a.r).doubleFactorial + log (2*a.r-1).doubleFactorial := by
    have e : (2*a.r).factorial = (2*a.r).doubleFactorial * (2*a.r-1).doubleFactorial := by
      generalize hi : 2*a.r = i
      cases i with
      | zero => omega
      | succ i => exact Nat.factorial_eq_mul_doubleFactorial i
    rw [e,Nat.cast_mul,log_mul (by exact_mod_cast (Nat.doubleFactorial_pos _).ne')
      (by exact_mod_cast (Nat.doubleFactorial_pos _).ne')]
  unfold logP₀ logCol colourLog
  rw [e,log_even _ hr,log_odd _ hk,a.eqJ,← a.hr,log_div (by positivity) hn.ne',
    log_mul (by positivity : π ≠ 0) (by positivity),h,
    show 2*((a.H:ℝ)*a.k) = a.H*(2*(a.k:ℝ)) by ring,log_mul hh.ne' (by positivity)]
  ring

end Input


def mainTerm (n : ℝ) := √(3/2)*exp (19/72) *
    (n/exp 2) ^ (n*(n-1)/6) * exp ((1/12+log 2/2)*n)

lemma main_eq {n : ℝ} (hn : 0 < n) : mainTerm n = exp (mainLog n) := by
  unfold mainTerm mainLog
  rw [← constant_factor, Real.rpow_def_of_pos (by positivity), log_div hn.ne' (by positivity),
    log_exp, ← exp_add,← exp_add]
  congr 1
  ring

namespace Input
variable (a : Input)

def err := -remainder a.I - 3*ratioError a.z a.I + remainder a.r +
    a.H*(remainder (2*a.k)-remainder a.k)

def residual := pairs a.H*log a.N + a.logA + (a.logP₀+a.logCol) + ((a.H:ℝ)+1)/4 -
    mainLog ((a.N:ℝ)+a.H)

def injRatio := (a.N.descFactorial a.m:ℝ)/(a.N:ℝ)^a.m

lemma inj_le : a.injRatio ≤ 1 := by
  have hn := a.posN
  rw [injRatio,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.descFactorial_le_pow a.N a.m

lemma factorization :
    a.fourTerms * exp (((a.H:ℝ)+1)/4) / mainTerm ((a.N:ℝ)+a.H) =
    a.injRatio * exp a.residual := by
  have hn := a.posN
  rw [main_eq (by positivity),residual,← a.hm,exp_sub,exp_add,exp_add,exp_add,exp_add,
    exp_natCast_mul,exp_log hn,injRatio,fourTerms]
  field_simp

lemma err_le (hx : a.X ≤ 1/4) : |a.err| ≤ 20*a.X := by
  have hn := a.posN
  have hh := a.hh
  have hh' : (1:ℝ) ≤ a.H := by exact_mod_cast (show 0 < a.H by exact_mod_cast hh)
  have hn' : (3:ℝ) ≤ a.N := by exact_mod_cast (show 2 < a.N by exact_mod_cast a.hn)
  unfold X at hx ⊢
  rw [div_le_iff₀ hn] at hx
  have hi : (a.N:ℝ) ≤ 6*a.I := by
    rw [a.hi,level]
    nlinarith [mul_le_mul_of_nonneg_left hx hn.le]
  have hk : (a.N:ℝ) ≤ 4*a.k := by linarith [a.hk]
  have hr : (a.N:ℝ) ≤ 4*a.r := by
    have he := a.hr
    unfold degreeSum pairs at he
    nlinarith [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (a.N:ℝ)-a.H+1 by linarith)]
  have h1 := log_stirling _ a.hi'
  have h2 := log_stirling _ a.hr'
  have h3 := log_stirling _ a.hk'
  have h4 := log_stirling (2*a.k) (by have := a.hk'; omega)
  have h5 := ratio_bound a.posZ a.I
  have hip := a.hi'
  have hkp := a.hk'
  have hrp := a.hr'
  have f₁ : remainder a.I ≤ 1/a.N := h1.2.trans (by gcongr; linarith)
  have f₂ : remainder a.r ≤ 1/a.N := h2.2.trans (by gcongr; linarith)
  have f₃ : remainder a.k ≤ 1/a.N := h3.2.trans (by gcongr; linarith)
  have f₄ : remainder (2*a.k) ≤ 1/a.N := h4.2.trans (by push_cast; gcongr; linarith)
  have f₅ : ratioError a.z a.I ≤ 3/a.N := h5.2.trans (by unfold z; field_simp; linarith)
  have fm : 1/(a.N:ℝ) ≤ a.H/a.N := by gcongr
  have fs : (a.H:ℝ) * (1/a.N) = a.H/a.N := by ring
  have h₃ := mul_le_mul_of_nonneg_left f₃ hh.le
  have h₄ := mul_le_mul_of_nonneg_left f₄ hh.le
  rw [fs] at h₃ h₄
  unfold err
  rw [abs_le]
  constructor <;> linarith [h1.1,h2.1,h5.1,mul_nonneg hh.le h3.1,mul_nonneg hh.le h4.1,
    show (3:ℝ)/a.N = 3*(1/a.N) by ring]

end Input

variable {s : α → Input}

lemma xy_limits (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    Tendsto (fun t => (s t).X) F (𝓝 0) ∧ Tendsto (fun t => (s t).Y) F (𝓝 0) := by
  have hy : Tendsto (fun t => (s t).Y) F (𝓝 0) := by
    simpa [Input.Y,Pi.inv_def] using hh.inv_tendsto_atTop
  refine ⟨?_,hy⟩
  have hx := hw.mul (hy.pow 2)
  rw [zero_mul] at hx
  refine hx.congr' ?_
  filter_upwards with t
  have := (s t).hh
  have := (s t).posN
  unfold Input.X Input.Y
  field_simp

theorem residual_limit (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    Tendsto (fun t => (s t).residual) F (𝓝 0) := by
  obtain ⟨hx,hy⟩ := xy_limits hh hw
  have he : Tendsto (fun t => (s t).err) F (𝓝 0) := by
    have h := hx.const_mul 20
    rw [mul_zero] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht
    rw [Real.norm_eq_abs]
    exact (s t).err_le ht.le
  have hc := analytic_ledger (n := fun t => ((s t).N:ℝ)) (h := fun t => ((s t).H:ℝ))
    (Eventually.of_forall fun t => (s t).posN) (Eventually.of_forall fun t => (s t).hh) hx hy hw
  have h := hc.add he
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards with t
  rw [Input.residual,Input.pack_formula,Input.colour_formula,Input.err,Input.X,Input.Y]
  ring

/-- In the larger H³/N regime the depletion factor must be retained. -/
theorem retained_injections (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    ∃ ε : α → ℝ, Tendsto ε F (𝓝 0) ∧ ∀ t,
      (s t).fourTerms * exp ((((s t).H:ℝ)+1)/4) / mainTerm (((s t).N:ℝ)+(s t).H) =
        (s t).injRatio * (1+ε t) := by
  refine ⟨fun t => exp (s t).residual - 1,?_,fun t => ?_⟩
  · simpa using (residual_limit hh hw).rexp.sub_const 1
  · rw [Input.factorization]
    ring

/-- Without the pinning correction the ratio actually converges to zero. -/
theorem uncorrected_limit (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    Tendsto (fun t => (s t).fourTerms / mainTerm (((s t).N:ℝ)+(s t).H)) F (𝓝 0) := by
  have ht : Tendsto (fun t => (((s t).H:ℝ)+1)/4) F atTop :=
    (tendsto_atTop_add_const_right _ _ hh).atTop_div_const (by norm_num)
  have h := (residual_limit hh hw).rexp.div_atTop (Real.tendsto_exp_atTop.comp ht)
  apply squeeze_zero (fun t => ?_) (fun t => ?_) h
  · rw [main_eq (by have := (s t).posN; positivity)]
    unfold Input.fourTerms
    positivity
  · have e := (s t).factorization
    rw [mul_div_right_comm] at e
    exact (le_div_iff₀ (exp_pos _)).mpr
      (e.le.trans (mul_le_of_le_one_left (exp_pos _).le (s t).inj_le))


lemma Input.inj_lower (a : Input) (hw : (a.H:ℝ)^4/a.N ≤ 1) :
    1-(a.H:ℝ)^4/a.N ≤ a.injRatio := by
  have hn := a.posN
  have hh := a.hh
  have hh' : (1:ℝ) ≤ a.H := by exact_mod_cast (show 0 < a.H by exact_mod_cast hh)
  have h₁ : 2*(a.m:ℝ) ≤ (a.H:ℝ)^2 := by rw [a.hm,pairs]; nlinarith
  have h₂ : (a.H:ℝ)^2 ≤ (a.H:ℝ)^4 := pow_le_pow_right₀ hh' (by decide)
  rw [div_le_iff₀ hn,one_mul] at hw
  have hm : 2*a.m ≤ a.N := by exact_mod_cast h₁.trans (h₂.trans hw)
  have hN : 0 < a.N := by exact_mod_cast hn
  have hm' : (a.m:ℝ)*(a.m-1) ≤ (a.H:ℝ)^4 := by
    have ha := Nat.cast_nonneg (α := ℝ) a.m
    nlinarith [pow_le_pow_left₀ ha (show (a.m:ℝ) ≤ (a.H:ℝ)^2 by linarith) 2]
  have h := (injection_bounds a.N a.m hN hm).2.trans (div_le_div_of_nonneg_right hm' hn.le)
  have hd : 0 < a.N.descFactorial a.m := Nat.descFactorial_pos.mpr (by omega)
  have he := Real.add_one_le_exp (log (a.N.descFactorial a.m) - a.m*log a.N)
  rw [exp_sub,exp_log (by positivity),exp_natCast_mul,exp_log hn] at he
  unfold injRatio
  linarith

/-- The corrected ledger throughout the paper's range, and more generally
whenever H⁴/N → 0. The exponential factor here is the additional pinning
factor in the equation immediately following the definition of P₀. -/
theorem corrected_ledger (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^4/(s t).N) F (𝓝 0)) :
    Tendsto (fun t => (s t).fourTerms * exp ((((s t).H:ℝ)+1)/4) /
      mainTerm (((s t).N:ℝ)+(s t).H)) F (𝓝 1) := by
  have h3 : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0) := by
    have h := hw.mul hh.inv_tendsto_atTop
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards with t
    have := (s t).hh
    have := (s t).posN
    simp only [Pi.inv_apply]
    field_simp
  have hi : Tendsto (fun t => (s t).injRatio) F (𝓝 1) := by
    have h := hw.const_sub 1
    rw [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      ((hw.eventually (gt_mem_nhds zero_lt_one)).mono fun t ht => (s t).inj_lower ht.le)
      (Eventually.of_forall fun t => (s t).inj_le)
  simp_rw [Input.factorization]
  simpa using hi.mul (residual_limit hh h3).rexp


/-- Existence of all integer indices from admissibility. The size
conditions hold eventually in both ranges considered above. -/
theorem admissible_indices (N H : ℕ) (hH : 0 < H) (hN : 4*H ≤ N)
    (hadm : (N+H)%6 = 1 ∨ (N+H)%6 = 3) :
    ∃ a : Input, a.N = N ∧ a.H = H := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 6*t = (N+H)*(N+H-1) := by
    let j := (N+H)/6
    rcases hadm with h | h
    · have e : N+H = 6*j+1 := by unfold j; omega
      exact ⟨(6*j+1)*j,by rw [e,Nat.add_sub_cancel]; ring⟩
    · have e : N+H = 6*j+3 := by unfold j; omega
      refine ⟨(2*j+1)*(3*j+1),?_⟩
      rw [e,show 6*j+3-1 = 6*j+2 by omega]
      ring
  let k := (N-H+1)/2
  have ek : 2*k+H = N+1 := by unfold k; omega
  have hk : 0 < k := by omega
  let m := H.choose 2
  have em : 2*m = H*(H-1) := by
    unfold m
    rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self H).two_dvd]
  have hkR : 2*(k:ℝ) = (N:ℝ)-H+1 := by
    have h : 2*(k:ℝ)+H = (N:ℝ)+1 := by exact_mod_cast ek
    linarith
  have hmR : (m:ℝ) = pairs H := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) em
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at h
    norm_num at h
    unfold pairs
    linarith
  have htR : 6*(t:ℝ) = ((N:ℝ)+H)*(N+H-1) := by
    have h := congrArg (fun u : ℕ => (u:ℝ)) ht
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add] at h
    norm_num at h
    exact h
  have hiR : (t:ℝ)-(m+H*k) = level N H := by
    rw [hmR,pairs,level]
    linarith [congrArg (fun x : ℝ => H*x) hkR]
  have hI : m+H*k < t := by
    have ha : 4*(H:ℝ) ≤ N := by exact_mod_cast hN
    have hb : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hc : 0 < level N H := by
      unfold level
      nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) from by positivity)
        (show 0 ≤ (N:ℝ)-4*H by linarith)]
    have hd : (m:ℝ)+H*k < t := by linarith
    exact_mod_cast hd
  refine ⟨⟨N,H,m,t-(m+H*k),k,H*k,by exact_mod_cast (show 2 < N by omega),
    by positivity,hmR,?_,hkR,?_,by omega,hk,by positivity⟩,rfl,rfl⟩
  · rw [Nat.cast_sub hI.le,Nat.cast_add,Nat.cast_mul,hiR]
  · rw [Nat.cast_mul,degreeSum,pairs]
    linarith [congrArg (fun x : ℝ => H*x) hkR]


/-- Uniform third-order control near the origin, by rescaling any
hypothetical unbounded sequence of normalized remainders. -/
lemma core_bound : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x y : ℝ,
    |x| < δ → |y| < δ → |core x y| ≤ C*|x|^3 := by
  by_contra! h
  have h' (n : ℕ) := h (n+1) (1/(n+1)) (by positivity) (by positivity)
  choose x y hx hy hz using h'
  have lim : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ax : Tendsto x atTop (𝓝 0) := squeeze_zero_norm
    (fun n => by rw [Real.norm_eq_abs]; exact (hx n).le) lim
  have ay : Tendsto y atTop (𝓝 0) := squeeze_zero_norm
    (fun n => by rw [Real.norm_eq_abs]; exact (hy n).le) lim
  have hp (n : ℕ) : 0 < |core (x n) (y n)| := lt_of_le_of_lt (by positivity) (hz n)
  have hw : Tendsto (fun n => (core (x n) (y n))⁻¹ * x n^3) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ lim
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,← div_eq_inv_mul]
    rw [div_le_div_iff₀ (hp n) (by positivity)]
    linarith [hz n]
  have e : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) :=
    (core_limit ax ay hw).congr' (Eventually.of_forall fun n =>
      inv_mul_cancel₀ (abs_pos.mp (hp n)))
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)

def errorScale (a : Input) := (a.H:ℝ)^3/a.N + a.Y

open Asymptotics

/-- Quantitative estimate for the factors other than the injections,
uniform even when the injections have non-negligible depletion. -/
theorem residual_rate (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    (fun t => (s t).residual) =O[F] (fun t => errorScale (s t)) := by
  obtain ⟨hx,hy⟩ := xy_limits hh hw
  obtain ⟨C,δ,hc,hd,hb⟩ := core_bound
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => small p.1 p.2) (0,0) := by
    unfold small f regular prob i₀ R d J
    fun_prop (disch := norm_num)
  obtain ⟨K,hK⟩ := isBigO_iff.mp (hf.isBigO_sub.comp_tendsto (hx.prodMk_nhds hy))
  apply isBigO_iff.mpr
  refine ⟨C+|K|+20,?_⟩
  filter_upwards [hK,hx.abs.eventually (gt_mem_nhds (by simpa using hd : |(0:ℝ)| < δ)),
    hy.abs.eventually (gt_mem_nhds (by simpa using hd : |(0:ℝ)| < δ)),
    hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t h h₁ h₂ h₃
  let a := s t
  have hn := a.posN
  have hh' := a.hh
  have hx' : 0 < a.X := by unfold Input.X; positivity
  have hy' : 0 < a.Y := by unfold Input.Y; positivity
  have hi := a.hi'
  have hB := a.posB
  have hr : R a.X a.Y ≠ 0 := by rw [a.eqR]; positivity
  have hd' : 0 < i₀ a.X a.Y := by rw [a.eqI]; positivity
  have hb' : R a.X a.Y-d a.X a.Y/2 ≠ 0 := by
    have hR : 0 < R a.X a.Y := by rw [a.eqR]; positivity
    unfold i₀ at hd'
    linarith
  have e : a.residual = (a.N:ℝ)^2 * core a.X a.Y + small a.X a.Y + a.err := by
    have h0 : pairs a.H*log a.N + packLog a.N a.H a.X a.Y +
        colourLog a.N a.H a.X a.Y + ((a.H:ℝ)+1)/4 - mainLog ((a.N:ℝ)+a.H) =
        (a.N:ℝ)^2 * core a.X a.Y + small a.X a.Y := scaled_identity _ _ hn hh' hr hb'
    rw [← h0,Input.residual,a.pack_formula,a.colour_formula,Input.err]
    ring
  have hn' : a.X ≤ (a.H:ℝ)^3/a.N := by
    unfold Input.X
    apply div_le_div_of_nonneg_right _ hn.le
    exact le_self_pow₀ (by exact_mod_cast (show 0 < a.H by exact_mod_cast hh')) (by decide)
  have xle : a.X ≤ errorScale a := hn'.trans (le_add_of_nonneg_right hy'.le)
  have yle : a.Y ≤ errorScale a := le_add_of_nonneg_left (hx'.le.trans hn')
  change ‖small a.X a.Y - small 0 0‖ ≤ K * ‖(a.X,a.Y) - ((0,0) : ℝ × ℝ)‖ at h
  rw [small_zero,sub_zero,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx',abs_of_pos hy'] at h
  have hsm := h.trans (mul_le_mul (le_abs_self K) (max_le xle yle)
    (le_max_of_le_left hx'.le) (abs_nonneg K))
  have hco : |(a.N:ℝ)^2 * core a.X a.Y| ≤ C*errorScale a := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (hb a.X a.Y h₁ h₂) (sq_nonneg _)).trans
    rw [abs_of_pos hx',show (a.N:ℝ)^2*(C*a.X^3) = C*((a.H:ℝ)^3/a.N) by
      unfold Input.X; field_simp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy'.le) hc.le
  change ‖a.residual‖ ≤ _ * ‖errorScale a‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hy'.trans_le yle),e]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (a.err_le h₃.le)).trans
  linarith


theorem retained_rate (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0)) :
    ∃ ε : α → ℝ, ε =O[F] (fun t => errorScale (s t)) ∧ ∀ t,
      (s t).fourTerms * exp ((((s t).H:ℝ)+1)/4) / mainTerm (((s t).N:ℝ)+(s t).H) =
        (s t).injRatio * (1+ε t) := by
  refine ⟨fun t => exp (s t).residual - 1,?_,fun t => ?_⟩
  · obtain ⟨C,h⟩ := isBigO_iff.mp (residual_rate hh hw)
    refine isBigO_iff.mpr ⟨2*C,?_⟩
    filter_upwards [h,(residual_limit hh hw).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with t ht ht'
    rw [Real.norm_eq_abs,mul_assoc]
    rw [Real.norm_eq_abs] at ht
    exact (Real.abs_exp_sub_one_le ht'.le).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  · rw [Input.factorization]
    ring

/-- In the paper's power range H⁵ ≤ N eventually, so the injection
loss is absorbed by 1/H. This gives the quantitative corrected ledger. -/
theorem corrected_rate (hh : Tendsto (fun t => ((s t).H:ℝ)) F atTop)
    (hw : Tendsto (fun t => ((s t).H:ℝ)^3/(s t).N) F (𝓝 0))
    (h5 : ∀ᶠ t in F, ((s t).H:ℝ)^5 ≤ (s t).N) :
    (fun t => (s t).fourTerms * exp ((((s t).H:ℝ)+1)/4) /
      mainTerm (((s t).N:ℝ)+(s t).H) - 1) =O[F] (fun t => errorScale (s t)) := by
  obtain ⟨ε,he,h⟩ := retained_rate hh hw
  obtain ⟨C,hc⟩ := isBigO_iff.mp he
  refine isBigO_iff.mpr ⟨C+1,?_⟩
  filter_upwards [hc,h5] with t ht ht'
  rw [h t]
  let a := s t
  have hn := a.posN
  have hp := a.hh
  have ho : (1:ℝ) ≤ a.H := by exact_mod_cast (show 0 < a.H by exact_mod_cast hp)
  have hI : 0 ≤ a.injRatio := by unfold Input.injRatio; positivity
  have hl : (a.H:ℝ)^4/a.N ≤ a.Y := by
    rw [Input.Y,div_le_div_iff₀ hn hp,one_mul,← pow_succ]
    exact ht'
  have hy : a.Y ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact ho)
  have hu := a.inj_lower (hl.trans hy)
  have hu' : |a.injRatio - 1| ≤ ‖errorScale a‖ := by
    rw [abs_of_nonpos (sub_nonpos.mpr a.inj_le),Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    unfold errorScale
    linarith [show 0 ≤ (a.H:ℝ)^3/a.N by positivity]
  change ‖a.injRatio*(1+ε t)-1‖ ≤ (C+1)*‖errorScale a‖
  rw [Real.norm_eq_abs,show a.injRatio*(1+ε t)-1 =
    a.injRatio*ε t + (a.injRatio-1) by ring,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hu')
  rw [abs_mul,abs_of_nonneg hI]
  rw [Real.norm_eq_abs] at ht
  exact (mul_le_of_le_one_left (abs_nonneg _) a.inj_le).trans ht

end StsV4.Ledger
end
end
