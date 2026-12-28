module

public import StsV4.Gauss.Permanent
public import StsV4.Colour.Palette
public import StsV4.AsymptoticLedger

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Colour.Integral
open Finset Real
open scoped Classical

open Palette Gauss.Moments MeasureTheory ProbabilityTheory

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I}

def cell (σ : Recolour K) (p : I × I) : Finset V :=
  univ.filter fun v => ∃ i : K v, dual σ ⟨v,i⟩ = p

omit [Fintype I] in
lemma mem_cell (σ : Recolour K) (p : I × I) (v : V) :
    v ∈ cell σ p ↔ ∃ i : K v, dual σ ⟨v,i⟩ = p := by simp [cell]

omit [Fintype I] in
lemma cell_size (σ : Recolour K) (p : I × I) :
    Nat.card {x : Stub K // dual σ x = p} = (cell σ p).card := by
  let f : {x : Stub K // dual σ x = p} → ↥(cell σ p) :=
    fun x => ⟨x.val.1,(mem_cell σ p _).mpr ⟨x.val.2,x.property⟩⟩
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨⟨v,i⟩,hi⟩ ⟨⟨w,j⟩,hj⟩ he
      have hv : v = w := congrArg Subtype.val he
      subst w
      have e : i = j := Subtype.ext (congrArg Prod.snd (hi.trans hj.symm))
      subst j
      rfl
    · intro x
      obtain ⟨i,hi⟩ := (mem_cell σ p _).mp x.property
      exact ⟨⟨⟨x.val,i⟩,hi⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f h),Nat.card_eq_fintype_card,Fintype.card_coe]

omit [Fintype I] in
lemma incidence_card (σ : Recolour K) (p : I × I) :
    (∑ v, incidence (K v) (σ v) p) = (cell σ p).card := by
  have e (v : V) : incidence (K v) (σ v) p = if v ∈ cell σ p then 1 else 0 := by
    change (∑ i : K v, if dual σ ⟨v,i⟩ = p then 1 else 0) = _
    split
    · rename_i h
      obtain ⟨i,hi⟩ := (mem_cell σ p v).mp h
      rw [sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        exact ite_eq_right fun he => hj (Subtype.ext (congrArg Prod.snd (he.trans hi.symm)))
      · simp
    · rename_i h
      exact sum_eq_zero fun i _ => ite_eq_right fun hi => h ((mem_cell σ p v).mpr ⟨i,hi⟩)
  simp [e]

theorem double_cells (K : V → Finset I) :
    (Z₂ K : ℝ) = ∑ σ : Recolour K, ∏ p, pairs (cell σ p).card := by
  rw [Z₂,Double,Nat.card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro σ _
  rw [separate_count]
  simp_rw [cell_size]

/-- (5.4) for the very same numerator as the probability P₂ in (5.3). -/
theorem gaussian_identity (K : V → Finset I) :
    (∫ X : I × I → ℝ, ∏ v, Gauss.Moments.phi (K v) X
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = (Z₂ K : ℝ) / A K := by
  rw [Gauss.Moments.palette,double_cells,A,Nat.cast_prod]
  simp_rw [incidence_card]

section Gaussian

variable {ι : Type} [Fintype ι]

def Q (a : ι → ℝ) (z : ι → ℝ) := ∑ i, a i * z i ^ 2
def density (a : ι → ℝ) (z : ι → ℝ) := exp (-(Q a z)/2)
def sqNorm (z : ι → ℝ) := ∑ i, z i^2

lemma density_product (a z : ι → ℝ) :
    density a z = ∏ i, exp (-(a i/2) * z i^2) := by
  rw [density,Q,← exp_sum,← sum_neg_distrib,sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem gaussian_eval (a : ι → ℝ) :
    (∫ z, density a z) = ∏ i, √(π / (a i/2)) := by
  simp_rw [density_product]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => exp (-(a i/2)*x^2))]
  simp_rw [integral_gaussian]

lemma density_integrable {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Integrable (density a) := by
  have h : density a = fun z => ∏ i, exp (-(a i/2)*z i^2) := funext (density_product a)
  rw [h]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => exp (-(a i/2)*x^2))
    (fun i => integrable_exp_neg_mul_sq (half_pos (ha i)))

theorem gaussian_normalized {a : ι → ℝ} (_ha : ∀ i, 0 < a i) :
    (∫ z, density a z) / (√(2*π))^Fintype.card ι = ∏ i, (√(a i))⁻¹ := by
  rw [gaussian_eval,div_eq_iff (by positivity)]
  conv_rhs => rw [show (√(2*π))^Fintype.card ι = ∏ _ : ι, √(2*π) by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show π / (a i/2) = 2*π / a i by ring,Real.sqrt_div (by positivity),div_eq_inv_mul]

theorem coercive {a : ι → ℝ} (ha : ∀ i, 1/2 ≤ a i) (z : ι → ℝ) :
    sqNorm z / 2 ≤ Q a z := by
  rw [sqNorm,sum_div]
  apply sum_le_sum
  intro i _
  linarith [mul_le_mul_of_nonneg_right (ha i) (sq_nonneg (z i))]

/-- Exponential truncation from comparison with the density of doubled variance. -/
theorem gaussian_tail {a : ι → ℝ} (ha : ∀ i, 1/2 ≤ a i) (R : ℝ) :
    (∫ z in {z | R^2 < sqNorm z}, density a z) ≤
      exp (-(R^2)/8) * (√2)^Fintype.card ι * ∫ z, density a z := by
  let b := fun i => a i / 2
  have hb (i) : 0 < b i := by unfold b; linarith [ha i]
  have hQ (z) : Q b z = Q a z / 2 := by
    rw [Q,Q,sum_div]
    exact sum_congr rfl fun i _ => by unfold b; ring
  have e : (∫ z, density b z) = (√2)^Fintype.card ι * ∫ z, density a z := by
    rw [gaussian_eval,gaussian_eval,show (√2)^Fintype.card ι = ∏ _ : ι, √2 by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold b
    congr 1
    ring
  rw [mul_assoc,← e,← integral_const_mul]
  have hi := (density_integrable hb).const_mul (exp (-(R^2)/8))
  apply le_trans _ (setIntegral_le_integral (s := {z | R^2 < sqNorm z}) hi
    (by filter_upwards with z; unfold density; positivity))
  apply integral_mono_of_nonneg (by filter_upwards with z; exact (exp_pos _).le) hi.integrableOn
  filter_upwards [ae_restrict_mem (show MeasurableSet {z : ι → ℝ | R^2 < sqNorm z} from
    measurableSet_lt measurable_const (by unfold sqNorm; fun_prop))] with z hz
  change R^2 < sqNorm z at hz
  change density a z ≤ exp _ * density b z
  rw [density,density,← exp_add,exp_le_exp,hQ]
  linarith [coercive ha z]

end Gaussian

def eigen (k : ℕ) := ((k : ℝ)-2)/(k-1)

theorem eigen_lower {k : ℕ} (hk : 3 ≤ k) : 1/2 ≤ eigen k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  rw [eigen,le_div_iff₀ (by linarith)]
  linarith

abbrev Axes (k : ℕ) := Fin ((k-1)^2) ⊕ Fin (2*k-1)
def spectrum (k : ℕ) : Axes k → ℝ := Sum.elim (fun _ => eigen k) (fun _ => 2)
def R₀ (N k L : ℕ) : ℝ := √((L:ℝ)/k) * (N:ℝ)^(-(2:ℝ)/5)

lemma axes_card {k : ℕ} (hk : 3 ≤ k) : Fintype.card (Axes k) = k^2 := by
  simp only [Axes,Fintype.card_sum,Fintype.card_fin]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3+m-1 = 2+m by omega,show 2*(3+m)-1 = 5+2*m by omega]
  ring

lemma spectrum_le {k : ℕ} (hk : 3 ≤ k) (i : Axes k) : 1/2 ≤ spectrum k i := by
  cases i
  · exact eigen_lower hk
  · norm_num [spectrum]

theorem laplace_gaussian {k : ℕ} (hk : 3 ≤ k) :
    (∫ z, density (spectrum k) z) / (√(2*π))^(k^2) =
      (√(((k:ℝ)-1)/(k-2)))^((k-1)^2) * (√2)⁻¹^(2*k-1) := by
  rw [← axes_card hk,gaussian_normalized (fun i => lt_of_lt_of_le (by norm_num) (spectrum_le hk i))]
  simp [Axes,Fintype.prod_sum_type,spectrum,eigen,← Real.sqrt_inv]

theorem truncation (N L : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (∫ z in {z | R₀ N k L ^ 2 < sqNorm z}, density (spectrum k) z) ≤
      exp (-(R₀ N k L ^ 2)/8) * (√2)^(k^2) * ∫ z, density (spectrum k) z := by
  rw [← axes_card hk]
  exact gaussian_tail (spectrum_le hk) _

abbrev Statistic (K : V → Finset I) := ∀ v, Equiv.Perm (K v) → ℝ

def tilt (f : Statistic K) (z : ℝ) (X : I × I → ℝ) (v : V) :=
  ∑ σ : Equiv.Perm (K v), (exp (z*f v σ) / (K v).card.factorial) *
    ∏ p, X p ^ incidence (K v) σ p

def tiltedIntegral (f : Statistic K) (z : ℝ) :=
  ∫ X : I × I → ℝ, ∏ v, tilt f z X v ∂Measure.pi (fun _ => gaussianReal 0 1)

/-- Weighted analogue of (5.4). The marginal on permutations is size-biased
by the product of the numbers of matchings of the cells. -/
theorem tilted_identity (f : Statistic K) (z : ℝ) :
    tiltedIntegral f z * A K = ∑ p : Double K, exp (z * ∑ v, f v (p.1 v)) := by
  unfold tiltedIntegral tilt
  rw [Gauss.Moments.expansion (T := fun v => Equiv.Perm (K v))
    (fun v σ => exp (z*f v σ) / (K v).card.factorial)
    (fun v => incidence (K v)),sum_mul,Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  let T := {m : Prob.Finite.Matching (Stub K) // Preserves (dual σ) m}
  have e : (Fintype.card T : ℝ) = ∏ p, pairs (cell σ p).card := by
    rw [← Nat.card_eq_fintype_card]
    exact (separate_count (dual σ)).trans (prod_congr rfl fun p _ => by rw [cell_size])
  have hp : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  simp only [prod_div_distrib,← Real.exp_sum,← mul_sum,incidence_card,sum_const,
    card_univ,nsmul_eq_mul]
  rw [← e]
  have ea : (∏ v, ((K v).card.factorial : ℝ)) = A K := by simp [A]
  rw [ea]
  field_simp
  congr!

theorem mgf_identity (f : Statistic K) (z : ℝ) :
    Prob.Finite.uExp (fun p : Double K => exp (z * ∑ v, f v (p.1 v))) =
      tiltedIntegral f z / ((Z₂ K:ℝ)/A K) := by
  rw [Prob.Finite.uExp,← tilted_identity,Z₂,Nat.card_eq_fintype_card]
  rw [div_div_eq_mul_div]

def saddle (k L D : ℕ) := (D:ℝ)/2 * (log L-log k-1)
def correction (k : ℕ) := (1/2-(k:ℝ))*log 2

theorem odd_stirling {n : ℕ} (he : Even n) (hp : 0 < n) :
    |log ((n-1).doubleFactorial:ℝ) - ((n:ℝ)/2*(log n-1)+log 2/2)| ≤ 1/n := by
  obtain ⟨l,e⟩ := he
  rw [← two_mul] at e
  subst n
  have hl : 0 < l := by omega
  obtain ⟨h₁,h₂⟩ := Ledger.log_stirling l hl
  obtain ⟨h₃,h₄⟩ := Ledger.log_stirling _ hp
  rw [Ledger.log_odd _ hl]
  push_cast at *
  rw [abs_le]
  constructor
  · have g : 1/(12*(l:ℝ)) ≤ 1/(2*l) := by gcongr; nlinarith
    linarith
  · have g : 1/(12*(2*(l:ℝ))) ≤ 1/(2*l) := by gcongr <;> nlinarith
    linarith

def scale (k L : ℕ) := √((L:ℝ)/k)

lemma log_scale {k L : ℕ} (hk : 0 < k) (hl : 0 < L) :
    log (scale k L) = (log L-log k)/2 := by
  rw [scale,log_sqrt (by positivity),log_div (by positivity) (by positivity)]

theorem stirling_cancel {C L : ℕ} (h : Class K L C) (hk : 0 < Fintype.card I) (hl : 0 < L) :
    let k := Fintype.card I
    |log (F K) + saddle k L (D K) - 2*log (B k L) - correction k| ≤
      1/(D K : ℝ) + 2*k*(1/(L:ℝ)) := by
  let k := Fintype.card I
  have hd : 0 < D K := by rw [total h]; positivity
  have ha := odd_stirling (n := D K) (by rw [total h]; exact h.even.mul_left _) hd
  have hb := odd_stirling h.even hl
  dsimp only
  rw [F,B,Nat.cast_pow,Real.log_pow,saddle,correction,total h,Nat.cast_mul]
  rw [total h,Nat.cast_mul,log_mul (by positivity : (Fintype.card I:ℝ) ≠ 0)
    (by positivity : (L:ℝ) ≠ 0)] at ha
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,d⟩ := abs_le.mp hb
  have h₁ := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  have h₂ := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [abs_le]
  constructor <;> linarith

theorem pairs_bound (m : ℕ) :
    pairs m ≤ exp 1 * exp (-((m:ℝ)/2)) * (√(m:ℝ))^m := by
  by_cases hm : m = 0
  · simp [hm,pairs]
  by_cases he : Even m
  · have h := (abs_le.mp (odd_stirling he (Nat.pos_of_ne_zero hm))).2
    rw [pairs,ite_eq_left he]
    have hp : (0:ℝ) < (m-1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
    apply (Real.log_le_log_iff hp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_exp,log_pow,log_sqrt (by positivity)]
    have ht := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have hu : (2:ℝ) ≤ m := by
      exact_mod_cast (show 2 ≤ m by obtain ⟨a,ha⟩ := he; omega)
    have hv : 1/(m:ℝ) ≤ 1/2 := by gcongr
    linarith
  rw [pairs,ite_eq_right he]
  positivity

theorem cell_sum (σ : Recolour K) : ∑ p, (cell σ p).card = D K := by
  have h (p) : (cell σ p).card = (univ.filter fun x : Stub K => dual σ x = p).card := by
    rw [← cell_size,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [Stub,Fintype.card_sigma,D]

def grid (k L : ℕ) (d : I × I → ℕ) := fun p => √(d p : ℝ) / scale k L

theorem cells_bound (σ : Recolour K) {L : ℕ} (hk : 0 < Fintype.card I) (hl : 0 < L) :
    let k := Fintype.card I
    let d := fun p => (cell σ p).card
    ∏ p, pairs (d p) ≤ exp ((k:ℝ)^2 + saddle k L (D K)) * ∏ p, grid k L d p ^ d p := by
  let k := Fintype.card I
  let d := fun p => (cell σ p).card
  have hp : 0 < scale k L := by unfold scale k; positivity
  have e (p) : √(d p : ℝ) = scale k L * grid k L d p :=
    (mul_div_cancel₀ _ hp.ne').symm
  have hd : ∑ p, d p = D K := cell_sum σ
  dsimp only
  apply le_trans (prod_le_prod₀ (fun p _ => by unfold pairs; split <;> positivity)
    (fun p _ => pairs_bound (d p)))
  simp_rw [e,mul_pow]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,
    ← exp_sum,prod_pow_eq_pow_sum,hd,sum_neg_distrib,← sum_div,← Nat.cast_sum,hd,
    ← Real.exp_natCast_mul]
  have ht : scale k L ^ D K = exp ((D K:ℝ)*log (scale k L)) := by
    rw [Real.exp_natCast_mul,Real.exp_log hp]
  rw [ht,log_scale hk hl,← exp_add,← mul_assoc,← exp_add]
  apply le_of_eq
  congr 2
  rw [saddle,Nat.cast_mul]
  ring

def profile (σ : Recolour K) : I × I → Fin (Fintype.card V + 1) :=
  fun p => ⟨(cell σ p).card,Nat.lt_succ_of_le (card_le_univ _)⟩

def monomial (f : Statistic K) (z : ℝ) (X : I × I → ℝ) (σ : Recolour K) :=
  exp (z * ∑ v, f v (σ v)) * ∏ p, X p ^ (cell σ p).card

theorem mono_sum (f : Statistic K) (z : ℝ) (X : I × I → ℝ) :
    (∑ σ : Recolour K, monomial f z X σ) = (∏ v, tilt f z X v) * A K := by
  unfold tilt
  rw [Fintype.prod_sum,sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  have hp : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  rw [prod_mul_distrib,prod_div_distrib,← exp_sum,← mul_sum,
    prod_comm (s := univ) (t := univ) (f := fun v p => X p ^ incidence (K v) (σ v) p)]
  simp_rw [prod_pow_eq_pow_sum,incidence_card]
  have ea : (∏ v, ((K v).card.factorial : ℝ)) = A K := by simp [A]
  rw [ea,monomial]
  field_simp

theorem grid_energy {C L : ℕ} (hc : Class K L C) (σ : Recolour K)
    (hk : 0 < Fintype.card I) (hl : 0 < L) :
    let X := grid (Fintype.card I) L (fun p => (cell σ p).card)
    Gauss.Permanent.energy (Function.curry X) = (Fintype.card I:ℝ)^2 := by
  have h : ∑ p, (cell σ p).card = Fintype.card I*L := (cell_sum σ).trans (total hc)
  have e (p) : (grid (Fintype.card I) L (fun q => (cell σ q).card) p)^2 =
      (cell σ p).card / ((L:ℝ)/Fintype.card I) := by
    rw [grid,scale,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp only [Gauss.Permanent.energy,Function.curry_apply,e,← sum_div,← Nat.cast_sum,
    ← Fintype.sum_prod_type (fun p => (cell σ p).card),h,Nat.cast_mul]
  field_simp

theorem discrete_majorant {C L : ℕ} (hc : Class K L C)
    (hk : 0 < Fintype.card I) (hl : 0 < L) (f : Statistic K) (z b : ℝ)
    (hh : ∀ X : I × I → ℝ, 0 ≤ X →
      Gauss.Permanent.energy (Function.curry X) = (Fintype.card I:ℝ)^2 →
      ∏ v, tilt f z X v ≤ exp b) :
    tiltedIntegral f z ≤
      exp ((Fintype.card I:ℝ)^2 * log ((Fintype.card V:ℝ)+1) + (Fintype.card I:ℝ)^2 +
        saddle (Fintype.card I) L (D K) + b) := by
  let k := Fintype.card I
  let c := exp ((k:ℝ)^2 + saddle k L (D K))
  let w (σ : Recolour K) := exp (z*∑ v, f v (σ v)) * ∏ p, pairs (cell σ p).card
  have h : tiltedIntegral f z * A K = ∑ σ : Recolour K, w σ := by
    rw [tilted_identity,Fintype.sum_sigma]
    refine sum_congr rfl fun σ _ => ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm]
    unfold w
    congr 1
    rw [← Nat.card_eq_fintype_card,separate_count]
    simp_rw [cell_size]
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  let T := I × I → Fin (Fintype.card V + 1)
  have bound (d : T) : ∑ σ : Recolour K with profile σ = d, w σ ≤ c*(exp b*A K) := by
    by_cases hd : ∃ σ : Recolour K, profile σ = d
    · obtain ⟨τ,rfl⟩ := hd
      let X := grid k L (fun p => (cell τ p).card)
      have hx : 0 ≤ X := fun p => div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
      have point (σ : Recolour K) (hs : profile σ = profile τ) : w σ ≤ c*monomial f z X σ := by
        have e : (fun p => (cell σ p).card) = fun p => (cell τ p).card :=
          funext fun p => congrArg Fin.val (congrFun hs p)
        have q := cells_bound σ hk hl
        dsimp only at q
        rw [e] at q
        unfold w monomial X
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left q (exp_pos _).le
      apply (sum_le_sum (fun σ hs => point σ (mem_filter.mp hs).2)).trans
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply le_trans _ (show ∑ σ, monomial f z X σ ≤ exp b*A K by
        rw [mono_sum]; exact mul_le_mul_of_nonneg_right
          (hh X hx (grid_energy hc τ hk hl)) ha.le)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun σ _ _ => mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => pow_nonneg (hx _) _))
    · simp only [not_exists] at hd
      rw [filter_eq_empty_iff.mpr (fun σ _ => hd σ),sum_empty]
      unfold c
      positivity
  rw [← mul_le_mul_iff_left₀ ha,h,← sum_fiberwise univ (profile (K := K)) w]
  apply (sum_le_sum (fun d _ => bound d)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have e : ((Fintype.card V:ℝ)+1)^(k*k) = exp ((k:ℝ)^2*log (Fintype.card V+1)) := by
    rw [sq,← Nat.cast_mul (α := ℝ) k k,exp_natCast_mul,exp_log (by positivity)]
  rw [e]
  unfold c k
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

open Gauss.Permanent

def submat (X : I × I → ℝ) (S : Finset I) : Mat S :=
  fun i j => X (i.val,j.val)

omit [Fintype V] in
lemma tilt_eq (f : Statistic K) (z : ℝ) (X : I × I → ℝ) (v : V) :
    tilt f z X v = tilted (submat X (K v)) z (f v) := by
  rw [tilt,tilted,Prob.Finite.uExp,Fintype.card_perm,Fintype.card_coe,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  unfold incidence
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm (s := univ) (t := univ)]
  simp [term,submat,div_mul_eq_mul_div]

omit [DecidableEq I] in
lemma submat_full (X : I × I → ℝ) :
    energy (submat X univ) = energy (Function.curry X) := by
  unfold energy submat
  rw [sum_congr rfl (fun i _ => sum_coe_sort univ (fun j => X (i.val,j)^2))]
  exact sum_coe_sort univ (fun i => ∑ j, X (i,j)^2)

lemma tilted_minor (S : Finset I) (f : Equiv.Perm S → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) {z : ℝ} (hz : |z| ≤ 1)
    {X : I × I → ℝ} (hn : 0 ≤ X) (he : energy (Function.curry X) = (Fintype.card I:ℝ)^2)
    (hS : 0 < S.card) (hd : Fintype.card I ≤ S.card+2) :
    tilted (submat X S) z f ≤ exp 3 := by
  have h (σ) : exp (z*f σ)*term (submat X S) σ ≤ exp 1*term (submat X S) σ := by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ term (submat X S) σ from
      prod_nonneg fun _ _ => hn _)
    apply exp_le_exp.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans hz
  apply (Prob.Finite.mono h).trans
  rw [avg_mul,← phi_exp,show (3:ℝ) = 1+2 by norm_num,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (le_abs_self _).trans
  have e := minor_bound (Function.curry X) S hS hd he
  rw [Gauss.Permanent.phi,Fintype.card_coe]
  exact e

theorem tilted_upper {L C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) {z : ℝ} (hz : |z| ≤ 1/(8*(Fintype.card I:ℝ)^11))
    {f : Statistic K} (hf : ∀ v σ, |f v σ| ≤ 1)
    (hm : ∀ v, K v = univ → Prob.Finite.uExp (f v) = 0) :
    let k := (Fintype.card I:ℝ)
    tiltedIntegral f z ≤ exp (k^2 * log ((Fintype.card V:ℝ)+1) + k^2 +
      saddle (Fintype.card I) L (D K) + (Fintype.card V*(17*k^3*z^2)+3*C*k^2)) := by
  have k1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hz' : |z| ≤ 1 := by
    apply hz.trans
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ k1 (n := 11)]
  apply discrete_majorant hc (by omega) hl
  intro X hn he
  let b := 17*(Fintype.card I:ℝ)^3*z^2
  have bp : 0 ≤ b := by unfold b; positivity
  let a := fun v => b + if K v ≠ univ then 3 else 0
  have e (v) : tilt f z X v ≤ exp (a v) := by
    rw [tilt_eq]
    by_cases h : K v = univ
    · have s : Fintype.card ↥(K v) = Fintype.card I := by rw [Fintype.card_coe,h,card_univ]
      have h₁ := tilt_bound (ι := ↥(K v)) (B := submat X (K v)) (by omega)
        (fun _ _ => hn _) (by rw [s,h,submat_full,he]) (by rwa [s]) (hf v) (hm v h)
      simpa [a,b,h,s] using h₁
    · have u := hc.degree v
      apply (tilted_minor (K v) (f v) (hf v) hz' hn he (by omega) (by omega)).trans
      rw [Real.exp_le_exp]
      simp [a,h,bp]
  apply (prod_le_prod₀ (fun v _ => ?_) (fun v _ => e v)).trans
  · rw [← Real.exp_sum,Real.exp_le_exp]
    unfold a
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    have h : ((exceptional K).card : ℝ) ≤ C*(Fintype.card I:ℝ)^2 := by exact_mod_cast hc.few
    unfold exceptional at h
    unfold b
    linarith
  · unfold tilt
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => pow_nonneg (hn _) _)

section Rotation

/-- A linear involution preserves product Lebesgue measure. -/
lemma involution_volume {ι : Type} [Fintype ι] (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hf : Function.Involutive f) : MeasurePreserving f volume volume ∧ MeasurableEmbedding f := by
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := { f with invFun := f, left_inv := hf, right_inv := hf }
  have m : MeasurableEmbedding f := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  refine ⟨⟨m.measurable,?_⟩,m⟩
  have h : f.comp f = LinearMap.id := LinearMap.ext hf
  have d : LinearMap.det f ^ 2 = 1 := by
    rw [sq,← LinearMap.det_comp,h,LinearMap.det_id]
  have a : |LinearMap.det f| = 1 := by nlinarith [sq_abs (LinearMap.det f),abs_nonneg (LinearMap.det f)]
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by intro h0; rw [h0,abs_zero] at a; norm_num at a),
    abs_inv,a,inv_one,ENNReal.ofReal_one,one_smul]

def normal (a : I) (r : ℝ) (i : I) := 1 + if i = a then r else 0

def reflect (a : I) (r : ℝ) : (I → ℝ) →ₗ[ℝ] I → ℝ where
  toFun x i := x i - normal a r i * ((∑ j, normal a r j*x j)/(r^2+r))
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,
      mul_left_comm (normal a r _) c,← mul_sum]
    ring

lemma normal_dot (a : I) (r : ℝ) (x : I → ℝ) :
    ∑ i, normal a r i*x i = ∑ i, x i + r*x a := by
  simp [normal,add_mul,ite_mul,sum_add_distrib]

lemma normal_sq (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) :
    ∑ i, normal a r i*normal a r i = 2*(r^2+r) := by
  rw [normal_dot]
  simp [normal,sum_add_distrib]
  nlinarith

lemma reflect_twice (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) :
    Function.Involutive (reflect a r) := by
  intro x
  have e : ∑ i, normal a r i * reflect a r x i = -∑ i, normal a r i*x i := by
    simp only [reflect,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,sum_sub_distrib,
      ← mul_assoc,← sum_mul,normal_sq a hr]
    field_simp
    ring
  funext i
  change reflect a r x i - normal a r i * ((∑ j, normal a r j * reflect a r x j)/(r^2+r)) = _
  rw [e]
  simp [reflect]
  ring

lemma reflect_norm (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) (x : I → ℝ) :
    ∑ i, reflect a r x i ^ 2 = ∑ i, x i ^ 2 := by
  let t := (∑ j, normal a r j*x j)/(r^2+r)
  have e (i : I) : reflect a r x i ^ 2 =
      x i ^ 2 - normal a r i*x i*(2*t) + normal a r i*normal a r i*t^2 := by
    simp only [t,reflect,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,normal_sq a hr]
  unfold t
  field_simp
  ring

lemma reflect_sum (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) (x : I → ℝ) :
    ∑ i, reflect a r x i = -r*x a := by
  simp only [reflect,LinearMap.coe_mk,AddHom.coe_mk,sum_sub_distrib,← sum_mul,normal_dot]
  have h : ∑ i, normal a r i = r^2+r := by simp [normal,sum_add_distrib,hr]
  rw [h,mul_div_cancel₀ _ (by positivity)]
  ring

def rotate (a : I) (r : ℝ) : (I × I → ℝ) →ₗ[ℝ] I × I → ℝ where
  toFun X p := reflect a r (fun j => X (p.1,j)) p.2
  map_add' X Y := by
    ext p
    exact congrFun (map_add (reflect a r) (fun j => X (p.1,j)) (fun j => Y (p.1,j))) p.2
  map_smul' c X := by
    ext p
    exact congrFun (map_smul (reflect a r) c (fun j => X (p.1,j))) p.2

def swapAxes : (I × I → ℝ) →ₗ[ℝ] I × I → ℝ where
  toFun X p := X p.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def changeAxes (a : I) (r : ℝ) := (rotate a r).comp (swapAxes.comp (rotate a r))

lemma change_twice (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) :
    Function.Involutive (changeAxes a r) := by
  have h (X : I × I → ℝ) : rotate a r (rotate a r X) = X :=
    funext fun p => congrFun (reflect_twice a hr hp (fun j => X (p.1,j))) p.2
  intro X
  simp only [changeAxes,LinearMap.comp_apply,h]
  exact h X

omit [DecidableEq I] in
lemma energy_sq (X : I × I → ℝ) : energy (Function.curry X) = sqNorm X := by
  rw [sqNorm,Fintype.sum_prod_type]
  rfl

lemma change_norm (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) (X : I × I → ℝ) :
    sqNorm (changeAxes a r X) = sqNorm X := by
  have h (Y : I × I → ℝ) : sqNorm (rotate a r Y) = sqNorm Y := by
    rw [sqNorm,sqNorm,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => reflect_norm a hr hp (fun j => Y (i,j))
  have g (Y : I × I → ℝ) : sqNorm (swapAxes Y) = sqNorm Y := by
    rw [sqNorm,sqNorm,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    rfl
  simp only [changeAxes,LinearMap.comp_apply,h,g]

end Rotation

lemma change_spread (a : I) {r : ℝ} (hr : r^2 = Fintype.card I) (hp : 0 < r) (X : I × I → ℝ) :
    spread (Function.curry (changeAxes a r X)) =
      sqNorm X - ((∑ j, X (a,j)^2) + ∑ i, X (i,a)^2) + X (a,a)^2 := by
  let Y := Function.curry (changeAxes a r X)
  have row (i : I) : ∑ j, Y i j = -r * reflect a r (fun t => X (a,t)) i :=
    reflect_sum a hr hp (fun l => reflect a r (fun t => X (l,t)) i)
  have col (j : I) : ∑ i, Y i j = -r * reflect a r (fun t => X (t,a)) j := by
    change ∑ i, reflect a r (fun l => reflect a r (fun t => X (l,t)) i) j = _
    rw [← Finset.sum_apply j univ (fun i => reflect a r (fun l => reflect a r (fun t => X (l,t)) i)),← map_sum]
    have h : (∑ i, fun l => reflect a r (fun t => X (l,t)) i) =
        (-r) • (fun t => X (t,a)) := by
      ext l
      rw [Finset.sum_apply]
      exact reflect_sum a hr hp (fun t => X (l,t))
    rw [h,map_smul]
    rfl
  have e : energy Y = sqNorm X := (energy_sq _).trans (change_norm a hr hp X)
  have m : mass Y = r^2 * X (a,a) := by
    simp only [mass,row,← mul_sum,reflect_sum a hr hp]
    ring
  have b : rows Y = r^2 * ∑ j, X (a,j)^2 := by
    simp only [rows,row,mul_pow,neg_sq,← mul_sum,reflect_norm a hr hp]
  have c : rows (tr Y) = r^2 * ∑ i, X (i,a)^2 := by
    simp only [rows,tr,col,mul_pow,neg_sq,← mul_sum,reflect_norm a hr hp]
  change spread Y = _
  rw [spread,e,b,c,m,← hr]
  field_simp

def weights (a : I) (p : I × I) : ℝ :=
  if p.1 = a ∨ p.2 = a then 2 else eigen (Fintype.card I)

theorem hessian_diagonal (a : I) (hk : 3 ≤ Fintype.card I) {r : ℝ}
    (hr : r^2 = Fintype.card I) (hp : 0 < r) (X : I × I → ℝ) :
    quadratic (Function.curry (changeAxes a r X)) = Q (weights a) X := by
  let c := (Fintype.card I:ℝ)/(Fintype.card I-1)
  have e : eigen (Fintype.card I) = 2-c := by
    have h : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
    rw [eigen]
    unfold c
    have : (Fintype.card I:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h (i j : I) : weights a (i,j)*X (i,j)^2 =
      2*X (i,j)^2 - c*(X (i,j)^2 -
        ((if i = a then X (i,j)^2 else 0) + (if j = a then X (i,j)^2 else 0)) +
        (if i = a then (if j = a then X (i,j)^2 else 0) else 0)) := by
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [weights,hi,hj,e]
    ring
  rw [quadratic,change_spread a hr hp,energy_sq,change_norm a hr hp,Q,Fintype.sum_prod_type]
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,
    Fintype.sum_ite_eq',sqNorm,Fintype.sum_prod_type]
  simp [c]

def determinant (k : ℕ) := (√(((k:ℝ)-1)/(k-2)))^((k-1)^2) * (√2)⁻¹^(2*k-1)

lemma weights_le (a : I) (hk : 3 ≤ Fintype.card I) (p : I × I) : 1/2 ≤ weights a p := by
  unfold weights
  split
  · norm_num
  exact eigen_lower hk

lemma weights_prod (a : I) (hk : 3 ≤ Fintype.card I) :
    ∏ p, (√(weights a p))⁻¹ = determinant (Fintype.card I) := by
  let x := (√(eigen (Fintype.card I)))⁻¹
  let y := (√2:ℝ)⁻¹
  let k := Fintype.card I
  have h (i : I) (hi : i ∈ univ.erase a) :
      ∏ j, (√(weights a (i,j)))⁻¹ = x^(k-1)*y := by
    rw [← prod_erase_mul _ _ (mem_univ a)]
    have g : ∏ j ∈ univ.erase a, (√(weights a (i,j)))⁻¹ = ∏ _ ∈ univ.erase a, x :=
      prod_congr rfl fun j hj => by simp [weights,(mem_erase.mp hi).1,(mem_erase.mp hj).1,x]
    rw [g]
    simp [weights,card_erase_of_mem,k,y]
  rw [Fintype.prod_prod_type,← prod_erase_mul _ _ (mem_univ a),prod_congr rfl h]
  have eq : ∏ j, (√(weights a (a,j)))⁻¹ = y^k := by simp [weights,y,k]
  rw [eq,prod_const,card_erase_of_mem (mem_univ a),card_univ,mul_pow,← pow_mul,mul_assoc,← pow_add]
  change x^((k-1)*(k-1)) * y^(k-1+k) = _
  have kt : 3 ≤ k := hk
  rw [← sq,show k-1+k = 2*k-1 by omega]
  simp only [x,y,determinant,eigen,← Real.sqrt_inv,inv_div,k]

def model (X : I × I → ℝ) := exp (-(quadratic (Function.curry X))/2)

omit [DecidableEq I] in
theorem model_integral (hk : 3 ≤ Fintype.card I) :
    (∫ X : I × I → ℝ, model X) / (√(2*π))^(Fintype.card I^2) =
      determinant (Fintype.card I) ∧
    ∀ R : ℝ, (∫ X in {X : I × I → ℝ | R^2 < sqNorm X}, model X) ≤
      exp (-(R^2)/8) * (√2)^(Fintype.card I^2) * ∫ X : I × I → ℝ, model X := by
  have ht : 0 < Fintype.card I := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp ht
  let r := √(Fintype.card I:ℝ)
  have hr : r^2 = Fintype.card I := sq_sqrt (by positivity)
  have hp : 0 < r := by unfold r; positivity
  obtain ⟨p,q⟩ := involution_volume _ (change_twice a hr hp)
  have e : (fun X => model (changeAxes a r X)) = density (weights a) := by
    ext X
    rw [model,hessian_diagonal a hk hr hp,density]
  have card : Fintype.card (I × I) = Fintype.card I ^ 2 := by simp [sq]
  rw [← p.integral_comp q model,e,← card]
  constructor
  · rw [gaussian_normalized (fun i => lt_of_lt_of_le (by norm_num) (weights_le a hk i)),
      weights_prod a hk]
  intro R
  rw [← p.setIntegral_preimage_emb q model,e]
  have h : (changeAxes a r) ⁻¹' {X | R^2 < sqNorm X} = {X | R^2 < sqNorm X} := by
    ext X
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,change_norm a hr hp]
  rw [h]
  exact gaussian_tail (weights_le a hk) R

def integrand (K : V → Finset I) (X : I × I → ℝ) :=
  (∏ v, Gauss.Moments.phi (K v) X) * exp (-sqNorm X/2)

/-- Lebesgue form of (5.4), including absolute integrability. -/
theorem lebesgue_identity (K : V → Finset I) :
    Integrable (integrand K) ∧
    (∫ X, integrand K X) / (√(2*π))^(Fintype.card I^2) = (Z₂ K : ℝ) / A K := by
  let f := fun (σ : Recolour K) (p : I × I) (x : ℝ) => x^(cell σ p).card * bell x
  have id : integrand K = fun X => ∑ σ : Recolour K, (A K:ℝ)⁻¹ * ∏ p, f σ p (X p) := by
    funext X
    have e : exp (-sqNorm X/2) = ∏ p, bell (X p) := by
      unfold bell
      rw [← Real.exp_sum,← mul_sum,sqNorm]
      congr 1
      ring 
    rw [integrand,e]
    simp_rw [phi_terms]
    rw [Fintype.prod_sum,sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_mul_distrib,prod_comm (s := univ) (t := univ)]
    simp only [prod_pow_eq_pow_sum,incidence_card,prod_inv_distrib,A,Nat.cast_prod,f,prod_mul_distrib,
      mul_assoc]
  have hi (σ : Recolour K) (_ : σ ∈ univ) :
      Integrable (fun X : I × I → ℝ => (A K:ℝ)⁻¹ * ∏ p, f σ p (X p)) :=
    (Integrable.fintype_prod (f := f σ) (fun _ => weighted _)).const_mul _
  rw [id]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,double_cells,sum_div,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (f σ)]
  have h (p : I × I) : pairs (cell σ p).card =
      (√(2*π))⁻¹ * ∫ x, f σ p x := by rw [← Gauss.Moments.moment,moment_density]
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,← sq,inv_pow]
  ring

omit [Fintype I] in
lemma mask_phi (S : Finset I) (X : I × I → ℝ) :
    Gauss.Moments.phi S X = Gauss.Permanent.phi (submat X S) := by
  rw [Gauss.Permanent.phi,Fintype.card_coe]
  rfl

lemma full_phi (X : I × I → ℝ) :
    Gauss.Moments.phi univ X = Gauss.Permanent.phi (Function.curry X) := by
  let e : ↥(univ : Finset I) ≃ I := ⟨Subtype.val, fun i => ⟨i,mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [mask_phi,Gauss.Permanent.phi,Gauss.Permanent.phi,Fintype.card_coe,card_univ]
  congr 1
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  apply Fintype.prod_equiv e
  intro i
  simp only [Equiv.permCongr_apply,e.symm_apply_apply]
  rfl

def near (X : I × I → ℝ) := fun p => 1 + X p

lemma minor_log (S : Finset I) (X : I × I → ℝ)
    (hs : (Fintype.card I:ℝ)*√(sqNorm X) ≤ 1/4) :
    0 < Gauss.Moments.phi S (near X) ∧
    |log (Gauss.Moments.phi S (near X))| ≤ 4*((Fintype.card I:ℝ)*√(sqNorm X)) := by
  let U := submat (near X) S
  have h : radiusSq U ≤ sqNorm X := by
    simp only [radiusSq,U,submat,near,add_sub_cancel_left]
    rw [sum_congr rfl (fun i _ => Finset.sum_coe_sort S (fun j => X (i.val,j) ^ 2))]
    rw [Finset.sum_coe_sort S (fun i => ∑ j ∈ S, X (i,j)^2),sqNorm,Fintype.sum_prod_type]
    exact (sum_le_sum (fun i _ => sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (X (i,j))))).trans
      (sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  let t := (Fintype.card I:ℝ)*√(sqNorm X)
  have ht : t ≤ 1/4 := hs
  have b : (Fintype.card S:ℝ)*√(radiusSq U) ≤ t := by
    rw [Fintype.card_coe]
    unfold t
    gcongr
    exact card_le_univ _
  let x := Gauss.Moments.phi S (near X)
  have y : |x-1| ≤ 2*t := by
    have g := avg_abs (f := fun σ => term U σ - 1) (t := 2*t) fun σ =>
      (term_close σ (b.trans (by linarith))).trans (by gcongr)
    have d : Prob.Finite.uExp (fun σ => term U σ - 1) = x - 1 := by
      unfold x
      rw [mask_phi,phi_exp]
      have h1 := Prob.Finite.constant (Ω := Equiv.Perm S) 1
      unfold Prob.Finite.uExp at *
      rw [sum_sub_distrib,sub_div,h1]
    rwa [d] at g
  have l : 1/2 ≤ x := by linarith [(abs_le.mp y).1]
  have p : 0 < x := by linarith
  have u := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at u
  have z : x⁻¹-1 ≤ 4*t := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ p]
    nlinarith [(abs_le.mp y).1,abs_nonneg (x-1)]
  refine ⟨p,abs_le.mpr ?_⟩
  change -(4*t) ≤ log x ∧ log x ≤ 4*t
  constructor <;> linarith [log_le_sub_one_of_pos p,(abs_le.mp y).2,abs_nonneg (x-1)]

def localCost (k L C : ℕ) (t : ℝ) :=
  12*C*(k:ℝ)^2*t + 19*L*t^3

lemma palette_log {C L : ℕ} (hc : Class K L C) (hk : 2 ≤ Fintype.card I)
    (X : I × I → ℝ) (hs : (Fintype.card I:ℝ)*√(sqNorm X) ≤ 1/4) :
    let k := (Fintype.card I:ℝ)
    let U := Function.curry X
    |(∑ v, log (Gauss.Moments.phi (K v) (near X))) -
      L * (mass U/k + (spread U/(k-1)-energy U/k)/2)| ≤
      localCost (Fintype.card I) L C (k*√(sqNorm X)) := by
  let k := (Fintype.card I:ℝ)
  let U := Function.curry X
  let t := k * √(sqNorm X)
  let g := fun S => log (Gauss.Moments.phi S (near X))
  have tp : 0 ≤ t := by unfold t k; positivity
  have h (S) : |g S| ≤ 4*t := (minor_log S X hs).2
  have e : |(∑ v, g (K v)) - Fintype.card V * g univ| ≤ C*k^2 * (8*t) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ v, if K v ≠ univ then 8*t else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases b : K v = univ
        · simp [b]
        rw [ite_eq_left b]
        linarith [abs_sub (g (K v)) (g univ),h (K v),h univ]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by unfold k; exact_mod_cast hc.few) (by positivity)
  have kp : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hp : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hp
  have hl : L ≤ Fintype.card V := by rw [← hc.uniform i]; exact card_le_univ _
  have d : |(Fintype.card V:ℝ)*g univ - L*g univ| ≤ C*k^2 * (4*t) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))]
    apply mul_le_mul _ (h univ) (abs_nonneg _) (by positivity)
    have hd : (Fintype.card V:ℝ) ≤ L+C*k := by unfold k; exact_mod_cast hc.deficit
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ k^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) C)]
  have p := (local_expansion U hk (by rw [energy_sq]; exact hs)).2
  have id : g univ = log (Gauss.Permanent.phi (shift U)) := by
    unfold g
    rw [full_phi]
    rfl
  rw [← id,energy_sq] at p
  have f := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) L)
  have hh (z : ℝ) : (L:ℝ)*|z| = |(L:ℝ)*z| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
  rw [hh] at f
  dsimp only
  rw [energy_sq]
  simp only [g,t,k,U] at *
  unfold localCost
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp d).1,(abs_le.mp d).2,
    (abs_le.mp f).1,(abs_le.mp f).2]

lemma scale_integrand (K : V → Finset I) (s : ℝ) (X : I × I → ℝ) :
    integrand K (s • X) = s^(D K) * (∏ v, Gauss.Moments.phi (K v) X) *
      exp (-(s^2*sqNorm X)/2) := by
  have h (S : Finset I) : Gauss.Moments.phi S (s • X) =
      s^S.card * Gauss.Moments.phi S X := by
    rw [mask_phi,mask_phi,← Fintype.card_coe,← scale_phi]
    rfl
  have e : sqNorm (s • X) = s^2*sqNorm X := by simp [sqNorm,mul_pow,mul_sum]
  simp only [integrand,h,e,prod_mul_distrib,prod_pow_eq_pow_sum,D]

omit [DecidableEq I] in
lemma scale_quadratic (s : ℝ) (X : I × I → ℝ) :
    quadratic (Function.curry (s • X)) = s^2*quadratic (Function.curry X) := by
  simp only [quadratic,spread,energy,mass,rows,tr,Function.curry_apply,Pi.smul_apply,
    smul_eq_mul,mul_pow,← mul_sum,div_pow]
  ring

omit [DecidableEq I] in
lemma near_norm (X : I × I → ℝ) :
    sqNorm (near X) = (Fintype.card I:ℝ)^2 + 2*mass (Function.curry X) + sqNorm X := by
  simp only [sqNorm,near,Fintype.sum_prod_type,add_sq,sum_add_distrib,one_pow,Fintype.card_prod,Nat.cast_mul,
    sum_const,nsmul_eq_mul,card_univ,mass,Function.curry_apply,← mul_sum]
  ring

/-- Taylor estimate including all the deficient palettes and the Gaussian density. -/
theorem local_log {C L : ℕ} (hc : Class K L C) (hk : 2 ≤ Fintype.card I) (hl : 0 < L)
    (X : I × I → ℝ) (hs : (Fintype.card I:ℝ)*√(sqNorm X) ≤ 1/4) :
    let k := Fintype.card I
    let s := scale k L
    0 < integrand K (s • near X) ∧
    |log (integrand K (s • near X)) - saddle k L (D K) - log (model (s • X))| ≤
      localCost k L C (k*√(sqNorm X)) := by
  have hp : 0 < Fintype.card I := by omega
  have kp : (0:ℝ) < Fintype.card I := by positivity
  have sp : 0 < scale (Fintype.card I) L := by unfold scale; positivity
  have mp (v) (_ : v ∈ univ) := (minor_log (K v) X hs).1
  have pp := prod_pos mp
  dsimp only
  rw [scale_integrand]
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) pp.ne',
    log_pow,log_scale hp hl,Real.log_prod (fun v hv => (mp v hv).ne'),log_exp,
    model,log_exp,scale_quadratic,near_norm,saddle,total hc,Nat.cast_mul,
    scale,sq_sqrt (by positivity)]
  refine le_trans (le_of_eq (congrArg abs ?_)) (palette_log hc hk X hs)
  rw [quadratic,energy_sq]
  field_simp
  ring

abbrev Signs (I : Type) := {S : Mat I // SignMatrix S}

def flipAxes (S : Signs I) : (I × I → ℝ) →ₗ[ℝ] (I × I → ℝ) where
  toFun X p := S.val p.1 p.2 * X p
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

omit [Fintype I] [DecidableEq I] in
lemma sign_abs (S : Signs I) (p : I × I) : |S.val p.1 p.2| = 1 := by
  obtain ⟨s,t,hs,ht,e⟩ := S.property
  simp [e,abs_mul,hs,ht]

omit [Fintype I] [DecidableEq I] in
lemma flip_twice (S : Signs I) : Function.Involutive (flipAxes S) := by
  intro X
  ext p
  change S.val p.1 p.2 * (S.val p.1 p.2 * X p) = _
  rw [← mul_assoc,← sq,← sq_abs,sign_abs,one_pow,one_mul]

omit [DecidableEq I] in
lemma flip_norm (S : Signs I) (X : I × I → ℝ) : sqNorm (flipAxes S X) = sqNorm X := by
  refine sum_congr rfl fun p _ => ?_
  change (S.val p.1 p.2 * X p)^2 = _
  rw [mul_pow,← sq_abs,sign_abs,one_pow,one_mul]

lemma sign_support {L C : ℕ} (hc : Class K L C) (s : I → ℝ) (hs : ∀ i, |s i| = 1) :
    ∏ v, ∏ i : K v, s i.val = 1 := by
  have e (v) : ∏ i : K v, s i.val = ∏ i, if i ∈ K v then s i else 1 := by
    rw [prod_coe_sort,← prod_filter]
    simp
  simp_rw [e]
  rw [prod_comm]
  refine prod_eq_one fun i _ => ?_
  rw [← prod_filter,prod_const]
  change s i ^ (support K i).card = _
  rw [hc.uniform,← hc.even.pow_abs,hs,one_pow]

/-- Even support sizes make the contributions of all the signed saddles identical. -/
theorem flip_integrand {L C : ℕ} (hc : Class K L C) (S : Signs I) (X : I × I → ℝ) :
    integrand K (flipAxes S X) = integrand K X := by
  obtain ⟨s,t,hs,ht,e⟩ := S.property
  have h (T : Finset I) : Gauss.Moments.phi T (flipAxes S X) =
      ((∏ i : T, s i.val) * ∏ i : T, t i.val) * Gauss.Moments.phi T X := by
    rw [mask_phi,mask_phi,Gauss.Permanent.phi,Gauss.Permanent.phi,← mul_div_assoc,
      perm,perm,mul_sum]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    simp only [term,submat,flipAxes,LinearMap.coe_mk,AddHom.coe_mk,e,prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun i => s i.val)]
  rw [integrand,integrand,flip_norm]
  simp only [h,prod_mul_distrib,sign_support hc s hs,sign_support hc t ht,one_mul]

def disk (R : ℝ) : Set (I × I → ℝ) := {X | sqNorm X ≤ R^2}

def around (S : Signs I) (s R : ℝ) : Set (I × I → ℝ) :=
  {X | (flipAxes S X - (fun _ => s)) ∈ disk R}

omit [DecidableEq I] in
lemma around_measurable (S : Signs I) (s R : ℝ) : MeasurableSet (around S s R) := by
  change MeasurableSet {X | sqNorm (flipAxes S X - fun _ => s) ≤ R^2}
  apply measurableSet_le _ measurable_const
  simp only [sqNorm,Pi.sub_apply,flipAxes,LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop

omit [DecidableEq I] in
lemma around_disjoint {s R : ℝ} (hr : 0 ≤ R) (hs : R < s) :
    Pairwise (Function.onFun Disjoint (fun S : Signs I => around S s R)) := by
  intro S T ne
  apply Set.disjoint_left.mpr
  intro X h g
  have b (U : Signs I) (hu : X ∈ around U s R) (i j : I) : 0 < U.val i j * X (i,j) := by
    let Y := flipAxes U X - (fun _ => s)
    have l : (Y (i,j))^2 ≤ R^2 :=
      (single_le_sum (f := fun p => Y p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (i,j))).trans hu
    change (U.val i j * X (i,j)-s)^2 ≤ _ at l
    nlinarith
  apply ne
  apply Subtype.ext
  ext i j
  have a : |S.val i j| = 1 := sign_abs S (i,j)
  have c : |T.val i j| = 1 := sign_abs T (i,j)
  have z := mul_pos (b S h i j) (b T g i j)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show S.val i j ^ 2 = T.val i j ^ 2 by rw [← sq_abs,a,← sq_abs (T.val i j),c]) with u|u
  · exact u
  rw [u,neg_mul] at z
  nlinarith [sq_nonneg (T.val i j * X (i,j))]

def region (I : Type) [Fintype I] (s R : ℝ) := ⋃ S : Signs I, around S s R

omit [DecidableEq I] in
lemma signs_finite (a : I) : Finite (Signs I) :=
  Nat.card_pos_iff.mp (by rw [show Nat.card (Signs I) = _ from sign_count a]; positivity) |>.2

omit [DecidableEq I] in
lemma region_measurable (a : I) (s R : ℝ) : MeasurableSet (region I s R) := by
  let _ := signs_finite a
  exact MeasurableSet.iUnion fun S => around_measurable S s R

theorem region_integral {C L : ℕ} (hc : Class K L C) (a : I) {s R : ℝ}
    (hr : 0 ≤ R) (hs : R < s) :
    (∫ X in region I s R, integrand K X) =
    2^(2*Fintype.card I-1) * ∫ X in disk R, integrand K (X + fun _ => s) := by
  let _ := signs_finite a
  let _ := Fintype.ofFinite (Signs I)
  have h (S : Signs I) : (∫ X in around S s R, integrand K X) =
      ∫ X in disk R, integrand K (X + fun _ => s) := by
    obtain ⟨p,q⟩ := involution_volume _ (flip_twice S)
    let u : I × I → ℝ := fun _ => s
    have g := p.comp (measurePreserving_add_right volume u)
    have m := q.comp (MeasurableEquiv.addRight u).measurableEmbedding
    have b : (flipAxes S ∘ (fun x => x+u)) ⁻¹' (around S s R) = disk R := by
      ext X
      change flipAxes S (flipAxes S (X+u)) - u ∈ disk R ↔ _
      rw [flip_twice S (X+u),add_sub_cancel_right]
    rw [← g.setIntegral_preimage_emb m (integrand K),b]
    simp only [Function.comp_apply,flip_integrand hc,u]
  rw [region,integral_iUnion_fintype (fun S => around_measurable S s R) (around_disjoint hr hs)
    (fun _ => (lebesgue_identity K).1.integrableOn)]
  have c : Fintype.card (Signs I) = 2^(2*Fintype.card I-1) :=
    Nat.card_eq_fintype_card.symm.trans (sign_count a)
  simp [h,c]

lemma angular {L C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    {X : I × I → ℝ} (he : sqNorm X = (Fintype.card I:ℝ)^2)
    {z : ℝ} (hz : z ≤ (1/(Fintype.card I:ℝ)^5)^2)
    (hd : ∀ s t : I → ℝ, (∀ i, |s i| = 1) → (∀ i, |t i| = 1) →
      z ≤ distanceSq (Function.curry X) s t) :
    |∏ v, Gauss.Moments.phi (K v) X| ≤
      exp (3*C*(Fintype.card I:ℝ)^2 - Fintype.card V * (z/(8*Fintype.card I))) := by
  let k := (Fintype.card I:ℝ)
  have kp : 152 ≤ k := by unfold k; exact_mod_cast hk
  have kp' : 0 < k := by linarith
  have b : z/(8*k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    apply hz.trans
    change (1/k^5)^2 ≤ _
    have l : 1/k^5 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (by linarith : 1 ≤ k) (n := 5)]
    nlinarith [show 0 < 1/k^5 by positivity]
  have h : energy (Function.curry X) = k^2 := (energy_sq _).trans he
  let a := fun v => (if K v ≠ univ then 3 else 0) - z/(8*k)
  have e (v) : |Gauss.Moments.phi (K v) X| ≤ exp (a v) := by
    by_cases hv : K v = univ
    · have u := real_gap hk h z hd
      rw [min_eq_left hz,neg_div] at u
      simpa only [a,hv,ne_eq,not_true_eq_false,ite_false,zero_sub,full_phi,k] using u
    · have p := hc.degree v
      apply (minor_bound (Function.curry X) (K v) (by omega) (by omega) h).trans
      rw [exp_le_exp]
      unfold a
      rw [ite_eq_left hv]
      linarith
  rw [Finset.abs_prod]
  apply (prod_le_prod₀ (fun v _ => abs_nonneg _) (fun v _ => e v)).trans
  rw [← Real.exp_sum,Real.exp_le_exp]
  unfold a
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
  have f : ((exceptional K).card:ℝ) ≤ C*(Fintype.card I:ℝ)^2 := by exact_mod_cast hc.few
  unfold exceptional at f
  unfold k
  linarith

omit [DecidableEq I] in
lemma far_angle {s r R d : ℝ} (_hs : 0 < s) (hR : 4*s^2*d*(Fintype.card I:ℝ)^2 = R^2)
    (hd : 0 ≤ d) (hr : (r-1)^2 ≤ d) (hk : (1:ℝ) ≤ Fintype.card I)
    {X : I × I → ℝ} (he : sqNorm X = (Fintype.card I:ℝ)^2)
    (hf : (s*r) • X ∉ region I s R) (u v : I → ℝ)
    (hu : ∀ i, |u i| = 1) (hv : ∀ i, |v i| = 1) :
    d ≤ distanceSq (Function.curry X) u v := by
  let S : Signs I := ⟨fun i j => u i*v j,u,v,hu,hv,rfl⟩
  by_contra! hn
  apply hf
  apply Set.mem_iUnion.mpr
  refine ⟨S,?_⟩
  change sqNorm (flipAxes S ((s*r) • X) - (fun _ => s)) ≤ R^2
  have a : sqNorm (flipAxes S ((s*r) • X) - (fun _ => s)) ≤
      ∑ p : I × I, 2*s^2*((r-1)^2*X p^2 + (X p-u p.1*v p.2)^2) := by
    refine sum_le_sum fun p _ => ?_
    change (u p.1*v p.2 * (s*r*X p) - s)^2 ≤ _
    have h : (u p.1*v p.2)^2 = 1 := by rw [← sq_abs,abs_mul,hu,hv]; norm_num
    have e : (u p.1*v p.2 * (s*r*X p) - s)^2 = s^2*(r*X p-u p.1*v p.2)^2 := by
      rw [sub_sq,sub_sq,mul_pow (u p.1*v p.2),h]
      ring
    rw [e]
    nlinarith only [mul_nonneg (sq_nonneg s) (sq_nonneg ((r-1)*X p-(X p-u p.1*v p.2)))]
  apply a.trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,← hR]
  have g : ∑ p : I × I, (X p-u p.1*v p.2)^2 = distanceSq (Function.curry X) u v := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [g,show ∑ p, X p^2 = _ from he]
  have b := mul_le_mul_of_nonneg_right hr (sq_nonneg (Fintype.card I:ℝ))
  have c : d ≤ d*(Fintype.card I:ℝ)^2 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr (one_le_pow₀ hk (n := 2)))]
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add b (hn.le.trans c)) (sq_nonneg s)]

lemma radial {r D n k d z : ℝ} (hr : 0 < r) (hD : 1 ≤ D) (hn : 0 ≤ n)
    (h : n ≤ D) (hk : 1 ≤ k) (hd : 0 ≤ d)
    (hz : z = d ∨ z = 0 ∧ d ≤ (r-1)^2) :
    D*log r - D*r^2/2 - n*(z/(8*k)) ≤ -D/2 - n*(d/(8*k)) + 1 - r^2/8 := by
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) (by linarith : 0 ≤ D)
  have b : r^2/8 ≤ D*(r-1)^2/4 + 1 := by
    nlinarith only [sq_nonneg (r-2),mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg (r-1))]
  rcases hz with rfl|⟨rfl,c⟩
  · linarith [mul_nonneg (show 0 ≤ D by linarith) (sq_nonneg (r-1))]
  have e : d/(8*k) ≤ (r-1)^2/4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (r-1))]
  rw [zero_div,mul_zero]
  linarith [mul_le_mul_of_nonneg_left e hn,mul_le_mul_of_nonneg_right h
    (show 0 ≤ (r-1)^2/4 by positivity)]

def loss (n k C : ℕ) (d : ℝ) :=
  3*C*(k:ℝ)^2 + 1 - n*(d/(8*k))

lemma outside_point {L C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (hn : Fintype.card V ≤ D K) {d R : ℝ}
    (hd : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (hR : 4*scale (Fintype.card I) L^2*d*(Fintype.card I:ℝ)^2 = R^2)
    {Y : I × I → ℝ} (hy : Y ∉ region I (scale (Fintype.card I) L) R) :
    |integrand K Y| ≤
      exp (saddle (Fintype.card I) L (D K) + loss (Fintype.card V) (Fintype.card I) C d) *
      density (fun _ => 1/(4*(D K:ℝ))) Y := by
  let k := Fintype.card I
  let s := scale k L
  have kp : 0 < k := by unfold k; omega
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have sp : 0 < s := by unfold s scale; positivity
  have dp : 0 < D K := by rw [total hc]; positivity
  have hD : (1:ℝ) ≤ D K := by exact_mod_cast dp
  have y0 : 0 ≤ sqNorm Y := sum_nonneg fun _ _ => sq_nonneg _
  rcases y0.eq_or_lt with hy0|hy0
  · have he : Y = 0 := by
      ext p
      have e : Y p ^ 2 ≤ 0 :=
        (single_le_sum (f := fun p => Y p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)).trans_eq hy0.symm
      change Y p = 0
      nlinarith
    have h := scale_integrand K 0 Y
    rw [zero_smul,zero_pow dp.ne',zero_mul,zero_mul,← he] at h
    rw [h,abs_zero]
    unfold density
    positivity
  let r := √(sqNorm Y) / (s*k)
  have rp : 0 < r := by unfold r; positivity
  let X := (s*r)⁻¹ • Y
  have hY : (s*r) • X = Y := smul_inv_smul₀ (by positivity) _
  have he : sqNorm X = (k:ℝ)^2 := by
    have t : sqNorm X = ((s*r)⁻¹)^2*sqNorm Y := by simp [X,sqNorm,mul_pow,mul_sum]
    rw [t]
    unfold r
    rw [inv_pow,mul_pow,div_pow,sq_sqrt y0]
    field_simp
  obtain ⟨z,hz,ha⟩ : ∃ z : ℝ, (z = d ∨ z = 0 ∧ d ≤ (r-1)^2) ∧
      |∏ v, Gauss.Moments.phi (K v) X| ≤
      exp (3*C*(k:ℝ)^2 - Fintype.card V * (z/(8*k))) := by
    rcases le_total ((r-1)^2) d with h|h
    · refine ⟨d,Or.inl rfl,angular hc hk he hd.2 ?_⟩
      exact far_angle sp hR hd.1 h k1 he (by rwa [hY])
    · refine ⟨0,Or.inr ⟨rfl,h⟩,angular hc hk he (by positivity) ?_⟩
      exact fun _ _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hr := radial rp hD (Nat.cast_nonneg (Fintype.card V)) (by exact_mod_cast hn) k1 hd.1 hz
  have e : (s*r)^2*(k:ℝ)^2 = (D K:ℝ)*r^2 := by
    rw [mul_pow,show s^2 = (L:ℝ)/k by unfold s scale; rw [sq_sqrt (by positivity)],
      total hc,Nat.cast_mul]
    change _ = (k:ℝ)*L*r^2
    field_simp
  have u : sqNorm Y = (D K:ℝ)*r^2 := by
    calc
      _ = sqNorm ((s*r) • X) := by rw [hY]
      _ = (s*r)^2*sqNorm X := by simp [sqNorm,mul_pow,mul_sum]
      _ = _ := by rw [he,e]
  have v : density (fun _ => 1/(4*(D K:ℝ))) Y = exp (-(r^2)/8) := by
    rw [density,Q,← mul_sum,show ∑ i, Y i^2 = _ from u]
    congr 1
    field_simp
    ring
  have w : (s*r)^(D K) = exp ((D K:ℝ)*(log s + log r)) := by
    rw [← Real.log_mul sp.ne' rp.ne',Real.exp_natCast_mul,exp_log (by positivity)]
  rw [v,← hY,scale_integrand,he,e,w,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp,show log s = _ from log_scale kp hl,saddle,loss]
  unfold k at *
  linarith

theorem outside_integral {L C : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (hn : Fintype.card V ≤ D K) {d R : ℝ}
    (hd : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (hR : 4*scale (Fintype.card I) L^2*d*(Fintype.card I:ℝ)^2 = R^2) :
    let k := Fintype.card I
    |∫ X in (region I (scale k L) R)ᶜ, integrand K X| ≤
      exp (saddle k L (D K) + loss (Fintype.card V) k C d) *
        (√(4*(D K:ℝ)))^(k^2) * (√(2*π))^(k^2) := by
  let k := Fintype.card I
  let W := exp (saddle k L (D K) + loss (Fintype.card V) k C d)
  let a := fun _ : I × I => 1/(4*(D K:ℝ))
  have dp : 0 < D K := by rw [total hc]; positivity
  have ap (p) : 0 < a p := by unfold a; positivity
  have hi := (density_integrable ap).const_mul W
  have e : (∫ X, W * density a X) =
      W*(√(4*(D K:ℝ)))^(k^2)*(√(2*π))^(k^2) := by
    rw [integral_const_mul,mul_assoc]
    have h := gaussian_normalized ap
    rw [div_eq_iff (by positivity)] at h
    rw [h]
    simp [a,← Real.sqrt_inv,k,sq]
  have kp : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp kp
  dsimp only
  rw [← e]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ (setIntegral_le_integral (s := (region I (scale k L) R)ᶜ)
    hi (by filter_upwards with x; unfold W density; positivity))
  apply integral_mono_of_nonneg (by filter_upwards with x; exact abs_nonneg _) hi.integrableOn
  filter_upwards [ae_restrict_mem (region_measurable i (scale k L) R).compl] with x hx
  exact outside_point hc hk hl hn hd hR hx

lemma local_relative {x y δ : ℝ} (hx : 0 < x) (hd : δ ≤ 1)
    (h : |log x-y| ≤ δ) : |x-exp y| ≤ 2*δ * exp y := by
  have e := abs_sub_abs_le_abs_sub (exp (log x-y)-1) (log x-y)
  have g := Real.abs_exp_sub_one_sub_id_le (h.trans hd)
  have b : |exp (log x-y)-1| ≤ 2*δ := by
    nlinarith [sq_abs (log x-y),abs_nonneg (log x-y)]
  rw [show x-exp y = (exp (log x-y)-1)*exp y by
    rw [sub_mul,← exp_add,sub_add_cancel,exp_log hx,one_mul],
    abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right b (exp_pos _).le

lemma local_point {C L : ℕ} (hc : Class K L C) (hk : 3 ≤ Fintype.card I) (hl : 0 < L)
    {w δ : ℝ} (hw : 0 ≤ w) (hs : (Fintype.card I:ℝ)*w ≤ 1/4)
    (hd : δ ≤ 1) (hcst : localCost (Fintype.card I) L C (Fintype.card I*w) ≤ δ)
    {X : I × I → ℝ} (hx : X ∈ disk (scale (Fintype.card I) L * w)) :
    let k := Fintype.card I
    |integrand K (X + fun _ => scale k L) - exp (saddle k L (D K))*model X| ≤
      2*δ * exp (saddle k L (D K))*model X := by
  let k := Fintype.card I
  let s := scale k L
  let U := s⁻¹ • X
  have kp : 0 < k := by unfold k; omega
  have sp : 0 < s := by unfold s scale; positivity
  have y : s • U = X := smul_inv_smul₀ sp.ne' _
  have b : √(sqNorm U) ≤ w := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hw,?_⟩
    have z : sqNorm U = (s⁻¹)^2 * sqNorm X := by simp [U,sqNorm,mul_pow,mul_sum]
    rw [z,inv_pow,inv_mul_le_iff₀ (by positivity),← mul_pow]
    exact hx
  have a := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)
  obtain ⟨p,g⟩ := local_log hc (by omega) hl U (a.trans hs)
  have q : s • near U = X + (fun _ => s) := by
    ext i
    have h : s*U i = X i := congrFun y i
    simp [near,mul_add,h,add_comm]
  change 0 < integrand K (s • near U) at p
  dsimp only at g ⊢
  rw [q] at p
  have u : |log (integrand K (X + fun _ => s)) - (saddle k L (D K)+log (model X))| ≤ δ := by
    rw [← sub_sub,← q]
    change |log (integrand K (s • near U)) - saddle k L (D K) - log (model X)| ≤ _
    rw [show model X = model (s • U) by rw [y]]
    apply g.trans
    apply le_trans _ hcst
    unfold localCost
    gcongr
  have t := local_relative p hd u
  rw [exp_add,exp_log (show 0 < model X from exp_pos _),← mul_assoc] at t
  exact t

lemma det_ge {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ 2^(2*k-1)*determinant k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have p : 1 ≤ √(((k:ℝ)-1)/(k-2)) := by
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ (by linarith)]
    linarith
  have a : 1 ≤ (2:ℝ)*(√2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [determinant,mul_left_comm,← mul_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ p) (one_le_pow₀ a)

omit [DecidableEq I] in
lemma model_integrable (hk : 3 ≤ Fintype.card I) :
    Integrable (model (I := I)) := by
  by_contra h
  have g := (model_integral hk).1
  rw [integral_undef h,zero_div] at g
  have a := det_ge hk
  rw [← g,mul_zero] at a
  norm_num at a

theorem local_integral {C L : ℕ} (hc : Class K L C) (hk : 3 ≤ Fintype.card I) (hl : 0 < L)
    {w δ : ℝ} (hw : 0 ≤ w) (hs : (Fintype.card I:ℝ)*w ≤ 1/4)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hcst : localCost (Fintype.card I) L C (Fintype.card I*w) ≤ δ)
    (ht : exp (-((scale (Fintype.card I) L*w)^2)/8) * (√2)^(Fintype.card I^2) ≤ δ) :
    let k := Fintype.card I
    let s := scale k L
    let A := exp (saddle k L (D K))
    |(∫ X in disk (s*w), integrand K (X + fun _ => s)) - A * ∫ X : I × I → ℝ, model X|
      ≤ 3*δ*A * ∫ X : I × I → ℝ, model X := by
  let k := Fintype.card I
  let s := scale k L
  let A := exp (saddle k L (D K))
  let T : Set (I × I → ℝ) := disk (s*w)
  have tm : MeasurableSet T := measurableSet_le (by unfold sqNorm; fun_prop) measurable_const
  have dp := hd.1
  have ap : 0 < A := exp_pos _
  have ip := model_integrable hk
  have hn : 0 ≤ ∫ X : I × I → ℝ, model X := integral_nonneg fun _ => (exp_pos _).le
  have l : |(∫ X in T, integrand K (X + fun _ => s)) - A * ∫ X in T, model X| ≤
      2*δ*A * ∫ X : I × I → ℝ, model X := by
    rw [← integral_const_mul,← integral_sub
      (((lebesgue_identity K).1.comp_add_right _).integrableOn) ((ip.const_mul _).integrableOn),
      ← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    apply le_trans _ (setIntegral_le_integral (s := T) (ip.const_mul (2*δ*A))
      (by filter_upwards with x; unfold model; positivity))
    apply integral_mono_of_nonneg (by filter_upwards with x; exact abs_nonneg _)
      (ip.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem tm] with X hx
    exact local_point hc hk hl hw hs hd.2 hcst hx
  have h : Tᶜ = {X | (s*w)^2 < sqNorm X} := by ext X; simp [T,disk]
  have g := ((model_integral hk).2 (s*w)).trans (mul_le_mul_of_nonneg_right ht hn)
  rw [← h,setIntegral_compl tm ip] at g
  have b := mul_le_mul_of_nonneg_left g ap.le
  have e := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := T) ip
    (by filter_upwards with X; exact (exp_pos _).le)) ap.le
  change |(∫ X in T, integrand K (X + fun _ => s)) - A * ∫ X : I × I → ℝ, model X| ≤
    3*δ*A * ∫ X : I × I → ℝ, model X
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2,
    mul_nonneg (mul_nonneg dp ap.le) hn]

def leading (k L D : ℕ) :=
  2^(2*k-1) * determinant k * exp (saddle k L D)

theorem laplace_bound {C L : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < L) (hn : Fintype.card V ≤ D K) {w d δ : ℝ} (hw : 0 ≤ w)
    (hs : (Fintype.card I:ℝ)*w ≤ 1/4) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (hcst : localCost (Fintype.card I) L C (Fintype.card I*w) ≤ δ)
    (ht : exp (-((scale (Fintype.card I) L*w)^2)/8) * (√2)^(Fintype.card I^2) ≤ δ)
    (hgap : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (heq : 4*d*(Fintype.card I:ℝ)^2 = w^2)
    (hfar : exp (loss (Fintype.card V) (Fintype.card I) C d) *
      (√(4*(D K:ℝ)))^(Fintype.card I^2) ≤ δ) :
    let M := leading (Fintype.card I) L (D K)
    |(Z₂ K:ℝ)/A K - M| ≤ 4*δ*M := by
  let k := Fintype.card I
  let s := scale k L
  let R := s*w
  let J := exp (saddle k L (D K))
  let H := (√(2*π))^(k^2)
  let M := leading k L (D K)
  let T := region I s R
  have kp : 152 ≤ k := hk
  have kr : (152:ℝ) ≤ k := by exact_mod_cast kp
  have sp : 0 < s := by unfold s scale; positivity
  have hp : 0 < H := by unfold H; positivity
  have jp : 0 < J := exp_pos _
  have dp := hd.1
  have hM : J ≤ M := le_mul_of_one_le_left jp.le (det_ge (by omega))
  have hR : 4*s^2*d*(k:ℝ)^2 = R^2 := by
    unfold R
    rw [mul_pow,← heq]
    ring
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hT : MeasurableSet T := region_measurable i s R
  have f : |∫ X in Tᶜ, integrand K X| ≤ δ*M*H := by
    apply (outside_integral hc hk hl hn hgap hR).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [exp_add,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hfar jp.le).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hM dp
  have hG : (∫ X : I × I → ℝ, model X) = determinant k * H :=
    (div_eq_iff hp.ne').mp (model_integral (by omega : 3 ≤ Fintype.card I)).1
  have g : |(∫ X in T, integrand K X) - M*H| ≤ 3*δ*M*H := by
    have lt : R < s := mul_lt_of_lt_one_right sp (by
      change (k:ℝ)*w ≤ 1/4 at hs
      nlinarith)
    rw [show T = region I s R from rfl,region_integral hc i (by unfold R; positivity) lt]
    have b := local_integral hc (by omega) hl hw hs hd hcst ht
    dsimp only at b
    rw [hG] at b
    have a := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^(2*k-1) by positivity)
    rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^(2*k-1) by positivity)] at a
    rw [← abs_mul,mul_sub,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(2*k-1))] at a
    unfold M leading
    change |2^(2*k-1)*(∫ X in disk R, integrand K (X + fun _ => s)) - _| ≤ _
    simp only [R,s,k] at a ⊢
    refine le_trans (le_of_eq (congrArg abs ?_)) (a.trans_eq ?_) <;> ring
  have e : (∫ X in T, integrand K X) + (∫ X in Tᶜ, integrand K X) =
      (Z₂ K:ℝ) / A K * H := by
    rw [integral_add_compl hT (lebesgue_identity K).1]
    exact (div_eq_iff hp.ne').mp (lebesgue_identity K).2
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,← e]
  change |(∫ X in T, integrand K X) + (∫ X in Tᶜ, integrand K X) - M*H| ≤ 4*δ*M*H
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp f).1,(abs_le.mp f).2]

/-- Scalar estimates with u = N^(1/10). -/
lemma laplace_scales {k u c l : ℝ} (hk : 152 ≤ k) (hu : k^10 ≤ u)
    (_hc : 0 ≤ c) (hc' : c ≤ k) (hl : u^10 ≤ k*l) (hl' : l ≤ u^10)
    (hlp : 0 < l) :
    let w := 1/u^4
    let d := w^2/(4*k^2)
    let δ := 1/(32*k^2)
    k*w ≤ 1/4 ∧ δ ∈ Set.Icc (0:ℝ) 1 ∧
    12*c*k^2*(k*w) + 19*l*(k*w)^3 ≤ δ ∧
    -(l/k*w^2)/8 + k^2 * log (√2) ≤ -u ∧
    d ≤ (1/k^5)^2 ∧
    3*c*k^2 + 1 - u^10*(d/(8*k)) + k^2*log (√(4*(k*l))) ≤ -u ∧
    exp (-u) ≤ δ := by
  have kp : 0 < k := by linarith
  have k1 : 1 ≤ k := by linarith
  have ku : k ≤ u := (le_self_pow₀ k1 (by decide : (10:ℕ) ≠ 0)).trans hu
  have u1 : 1 ≤ u := by linarith
  have up : 0 < u := by linarith
  have big (i : ℕ) (hi : i ≤ 6) : 10000*k^i ≤ u := by
    have t : 10000 ≤ k^4 := by
      nlinarith [pow_le_pow_right₀ k1 (show 2 ≤ 4 by decide)]
    calc
      _ ≤ k^4*k^i := by gcongr
      _ ≤ _ := by rw [← pow_add]; exact (pow_le_pow_right₀ k1 (by omega : 4+i ≤ 10)).trans hu
  have a := big 2 (by decide)
  have b := big 5 (by decide)
  have g := big 6 (by decide)
  have m : k^2 ≤ k^2*u := le_mul_of_one_le_right (by positivity) u1
  have p : u ≤ k^2*u := le_mul_of_one_le_left up.le (one_le_pow₀ k1)
  have j : 1 ≤ k^2 := one_le_pow₀ k1
  have ll : log (√(4*(k*l))) ≤ 8*u := by
    rw [log_sqrt (by positivity),log_mul (by positivity) (by positivity),
      log_mul kp.ne' hlp.ne']
    have t := log_le_log hlp hl'
    rw [log_pow] at t
    push_cast at t
    linarith [log_le_sub_one_of_pos kp,log_le_sub_one_of_pos up,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  dsimp only
  refine ⟨?_,⟨by positivity,?_⟩,?_,?_,?_,?_,?_⟩
  · field_simp
    nlinarith [le_self_pow₀ u1 (by decide : (4:ℕ) ≠ 0)]
  · field_simp
    nlinarith
  · calc
      _ ≤ 12*k*k^2*(k*(1/u^4)) + 19*u^10*(k*(1/u^4))^3 := by gcongr
      _ = 12*k^4/u^4 + 19*k^3/u^2 := by field_simp
      _ ≤ 12*k^4/u + 19*k^4/u := by
        gcongr <;> norm_num1
        all_goals nlinarith [le_self_pow₀ u1 (by decide : (4:ℕ) ≠ 0),pow_le_pow_right₀ k1 (by decide : 3 ≤ 4)]
      _ ≤ _ := by field_simp; nlinarith [pow_nonneg kp.le 6]
  · have x : 2*u ≤ l/k*(1/u^4)^2 / 8 := by
      field_simp
      have t := mul_le_mul_of_nonneg_right a (pow_nonneg up.le 9)
      apply (mul_le_mul_iff_right₀ kp).mp
      nlinarith only [hl,t,mul_nonneg (sq_nonneg k) (pow_nonneg up.le 9)]
    have h : log (√2) ≤ 1 := by
      rw [log_sqrt (by norm_num)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg k)]
  · have t : k^5 ≤ u^4 :=
      (show k^5 ≤ u by linarith [pow_nonneg kp.le 5]).trans (le_self_pow₀ u1 (by decide))
    exact (div_le_self (by positivity) (by nlinarith : 1 ≤ 4*k^2)).trans
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) t) _)
  · have x : 20*k^2*u ≤ u^10*((((1/u^4)^2)/(4*k^2))/(8*k)) := by
      field_simp
      nlinarith [pow_nonneg kp.le 5]
    have y := mul_le_mul_of_nonneg_right (hc'.trans ku) (sq_nonneg k)
    linarith [mul_le_mul_of_nonneg_left ll (sq_nonneg k)]
  · rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.add_one_le_exp u]

def window (N : ℕ) := (N:ℝ)^(-(2:ℝ)/5)

lemma window_eq (N : ℕ) : window N = 1/((N:ℝ)^((1:ℝ)/10))^4 := by
  rw [window,← rpow_mul_natCast (by positivity),one_div,← Real.rpow_neg (by positivity)]
  norm_num

lemma radius_eq (N k L : ℕ) : R₀ N k L = scale k L * window N := rfl

/-- Lemma 5.3, with a relative error at most 1/(8k²). -/
theorem laplace {C L : ℕ} (hc : Class K L C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let M := leading (Fintype.card I) L (D K)
    |(Z₂ K:ℝ)/A K - M| ≤ 1/(8*(Fintype.card I:ℝ)^2)*M := by
  let u := (Fintype.card V:ℝ)^((1:ℝ)/10)
  have h : u^10 = Fintype.card V := by
    unfold u
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hu : (Fintype.card I:ℝ)^10 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by unfold u; positivity)
    rw [h,← pow_mul]
    exact_mod_cast hr
  have hn : Fintype.card V ≤ D K := by
    calc
      _ = ∑ _ : V, 1 := by simp
      _ ≤ _ := sum_le_sum fun v _ => by have := hc.degree v; omega
  have kp : 0 < Fintype.card I := by omega
  have np : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hr
  have hl : 0 < L := by
    have v := hn
    rw [total hc] at v
    exact Nat.pos_of_ne_zero fun g => by rw [g,mul_zero] at v; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp kp
  have m : L ≤ Fintype.card V := by rw [← hc.uniform i]; exact card_le_univ _
  have kr : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have a : u^10 ≤ (Fintype.card I:ℝ)*L := by
    rw [h]
    rw [total hc] at hn
    exact_mod_cast hn
  have b : (L:ℝ) ≤ u^10 := by rw [h]; exact_mod_cast m
  obtain ⟨hs,hd,hcst,ht,hgap,hfar,he⟩ := laplace_scales kr hu
    (Nat.cast_nonneg (α := ℝ) C) (by exact_mod_cast hC) a b (by positivity)
  let w := window (Fintype.card V)
  let d := w^2/(4*(Fintype.card I:ℝ)^2)
  have hw : w = 1/u^4 := window_eq _
  rw [← hw] at hs hcst ht hgap hfar
  have eq : 4*d*(Fintype.card I:ℝ)^2 = w^2 := by unfold d; field_simp
  dsimp only
  rw [show 1/(8*(Fintype.card I:ℝ)^2) = 4*(1/(32*(Fintype.card I:ℝ)^2)) by ring]
  apply laplace_bound hc hk hl hn (show 0 ≤ w by rw [hw]; unfold u; positivity)
    hs hd hcst _ ⟨by positivity,hgap⟩ eq
  · apply le_trans _ he
    rw [loss,total hc,Nat.cast_mul,← h]
    rw [← Real.exp_log (show 0 < (√(4*((Fintype.card I:ℝ)*L)))^(Fintype.card I^2) by positivity),
      ← exp_add,log_pow,Nat.cast_pow,exp_le_exp]
    exact hfar
  · apply le_trans _ he
    rw [mul_pow,scale,sq_sqrt (by positivity),
      ← Real.exp_log (show 0 < (√2)^(Fintype.card I^2) by positivity),
      ← exp_add,log_pow,Nat.cast_pow,exp_le_exp]
    exact ht

end StsV4.Colour.Integral
end
end
