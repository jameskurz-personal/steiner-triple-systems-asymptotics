module

public import StsV4.SecondOrderSystem

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Analysis.Telescoping

open Real Finset SecondOrder

theorem falling {B : ℝ} (I : ℕ) (h : I < B) :
    ∏ l ∈ range I, (B - l) = Gamma (B+1) / Gamma (B-I+1) := by
  induction I with
  | zero => simp [ne_of_gt (Gamma_pos_of_pos (show 0 < B+1 by push_cast at h; linarith))]
  | succ i ih =>
    push_cast at h ⊢
    rw [prod_range_succ, ih (by linarith), Gamma_add_one (show B-i ≠ 0 by linarith),
      show B-(i+1)+1 = B-i by ring]
    field_simp [show B-i ≠ 0 by linarith]

theorem log_falling {B : ℝ} (I : ℕ) (h : I < B) :
    ∑ l ∈ range I, log (B-l) = log (Gamma (B+1)) - log (Gamma (B-I+1)) := by
  rw [← log_prod, falling I h, log_div]
  · exact (Gamma_pos_of_pos (by linarith [(Nat.cast_nonneg (α := ℝ) I)])).ne'
  · exact (Gamma_pos_of_pos (by linarith)).ne'
  · intro i hi
    exact (sub_pos.mpr (lt_trans (by exact_mod_cast mem_range.mp hi) h)).ne'

theorem normalized {B : ℝ} (I : ℕ) (h : I < B) :
    ∏ l ∈ range I, (1 - l/B) = Gamma (B+1) / (Gamma (B-I+1) * B^I) := by
  have hb : 0 < B := lt_of_le_of_lt (by positivity) h
  simp_rw [show ∀ l : ℕ, 1-l/B = (B-l)/B by intro l; field_simp]
  rw [prod_div_distrib, falling I h, prod_const, card_range, div_div]

/-- A variation bound works on each whole cell, including its endpoints. -/
def Variation (c H : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → |c y - c x| ≤ H y - H x

theorem quadrature {c F H : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Ico 0 1)) (h0 : F 0 = 0)
    (hd : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt F (c x / 6) x)
    (hv : Variation c H) {B : ℝ} {I : ℕ} (hi : I < B)
    (t : ℕ → ℝ) (ht : ∀ i ∈ range I, t i ∈ Set.Icc (i/B) ((i+1:ℝ)/B)) :
    |(∑ i ∈ range I, c (t i) / B) - 6 * F (I/B)| ≤ (H (I/B) - H 0)/B := by
  have hb : 0 < B := lt_of_le_of_lt (by positivity) hi
  let q (i : ℕ) := (i : ℝ) / B
  have cell (i : ℕ) (h : i ∈ range I) :
      |c (t i)/B - (6 * F (q (i+1)) - 6 * F (q i))| ≤
        H (q (i+1))/B - H (q i)/B := by
    have a : 0 ≤ q i := by unfold q; positivity
    have b : q (i+1) < 1 := (div_lt_one hb).mpr
      (lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp h)) hi)
    have ab : q i < q (i+1) := by unfold q; gcongr; omega
    obtain ⟨x, ⟨hx,hy⟩, he⟩ := exists_hasDerivAt_eq_slope F (fun x => c x/6) ab
      (hc.mono fun _ h => ⟨a.trans h.1, h.2.trans_lt b⟩)
      (fun _ h => hd _ (a.trans_lt h.1) (h.2.trans b))
    rw [eq_div_iff (sub_pos.mpr ab).ne', show q (i+1)-q i = 1/B by
      unfold q; push_cast; ring] at he
    have ht' : t i ∈ Set.Icc (q i) (q (i+1)) := by simpa [q] using ht i h
    have v (z : ℝ) (hz : z ∈ Set.Icc (q i) (q (i+1))) :=
      And.intro (abs_le.mp (hv _ _ a hz.1 (hz.2.trans_lt b)))
        (abs_le.mp (hv _ _ (a.trans hz.1) hz.2 b))
    have e : |c (t i)-c x| ≤ H (q (i+1))-H (q i) := by
      rcases le_total x (t i) with hxt|hxt
      · have := hv _ _ (a.trans hx.le) hxt (ht'.2.trans_lt b)
        linarith [v x ⟨hx.le,hy.le⟩, v _ ht']
      · rw [abs_sub_comm]
        have := hv _ _ (a.trans ht'.1) hxt (hy.trans b)
        linarith [v x ⟨hx.le,hy.le⟩, v _ ht']
    rw [show 6*F (q (i+1))-6*F (q i) = c x/B by rw [← mul_sub, ← he]; ring,
      ← sub_div, ← sub_div, abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right e hb.le
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum cell)
  rw [sum_sub_distrib, sum_range_sub (fun i => 6 * F (q i)),
    sum_range_sub (fun i => H (q i)/B)] at h
  simpa [q, h0, sub_div] using h

lemma smooth_variation {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ Variation u (fun x => C*x) := by
  obtain ⟨K,h⟩ := hu.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨K, K.coe_nonneg, fun x y hx hxy hy => ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_sub] using
    h.dist_le_mul y ⟨hx.trans hxy, hy.le⟩ x ⟨hx, hxy.trans hy.le⟩

lemma pole_variation {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ Variation (fun x => u x/(1-x)) (fun x => C/(1-x)) := by
  obtain ⟨L,hL,vl⟩ := smooth_variation hu
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  have hk := (norm_nonneg _).trans (hK 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨L+K, by positivity, fun x y hx hxy hy => ?_⟩
  have a : 0 < 1-x := by linarith
  have b : 0 < 1-y := by linarith
  have d : 0 ≤ y-x := by linarith
  have e := mul_le_mul_of_nonneg_right (vl x y hx hxy hy) a.le
  have k := mul_le_mul_of_nonneg_right (hK x ⟨hx,by linarith⟩) d
  rw [Real.norm_eq_abs] at k
  dsimp at e ⊢
  rw [div_sub_div _ _ b.ne' a.ne', div_sub_div _ _ b.ne' a.ne',
    abs_div, abs_of_pos (mul_pos b a), div_le_div_iff_of_pos_right (mul_pos b a)]
  rw [show u y*(1-x) - (1-y)*u x = (u y-u x)*(1-x)+u x*(y-x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos a, abs_of_nonneg d]
  linarith [mul_nonneg (mul_nonneg hL d) hx]

theorem c₁_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (I : ℕ), I < B →
    ∀ t : ℕ → ℝ, (∀ i ∈ range I, t i ∈ Set.Icc (i/B) ((i+1:ℝ)/B)) →
    |(∑ i ∈ range I, c₁ (t i) / B) - 6*f (I/B)| ≤ C/B := by
  obtain ⟨C,hC,hv⟩ := smooth_variation (u := c₁) (by
    unfold c₁
    fun_prop (disch := intros x hx; linarith [hx.1]))
  refine ⟨C,hC,fun B I hi t ht => ?_⟩
  have hb : 0 < B := lt_of_le_of_lt (by positivity) hi
  apply (quadrature (F := f) (by unfold f; fun_prop (disch := intros x hx; linarith [hx.1]))
    (by simp [f]) (fun _ h _ => deriv_f h) hv hi t ht).trans
  simp only [mul_zero, sub_zero]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC ((div_lt_one hb).mpr hi).le) hb.le

theorem c₂_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (I : ℕ), I < B →
    ∀ t : ℕ → ℝ, (∀ i ∈ range I, t i ∈ Set.Icc (i/B) ((i+1:ℝ)/B)) →
    |(∑ i ∈ range I, c₂ (t i) / B) - 6*g (I/B)| ≤ C/(B-I) := by
  let u (q : ℝ) := -q*(2*q^7+11*q^6+q^5-33*q^4+17*q^3+94*q^2+64*q+36)/(2*(1+q)^4)
  obtain ⟨C,hC,hv⟩ := pole_variation (u := u) (by
    unfold u
    fun_prop (disch := intros x hx; have := hx.1; positivity))
  have ec : (fun x => u x/(1-x)) = c₂ := by
    ext x
    unfold u c₂
    rw [div_div]
    ring
  rw [ec] at hv
  refine ⟨C,hC,fun B I hi t ht => ?_⟩
  have hb : 0 < B := lt_of_le_of_lt (by positivity) hi
  have cg : ContinuousOn g (Set.Ico 0 1) := by
    intro x hx
    have := hx.1
    have a : 0 < 1-x := by linarith [hx.2]
    apply ContinuousAt.continuousWithinAt
    unfold g regular
    fun_prop (disch := positivity)
  apply (quadrature cg (by norm_num [g,regular]) (fun _ => deriv_g) hv hi t ht).trans
  simp only [sub_zero, div_one]
  apply (div_le_div_of_nonneg_right (sub_le_self _ hC) hb.le).trans
  rw [div_div, sub_mul, one_mul, div_mul_cancel₀ _ hb.ne']

theorem left_tags {B : ℝ} (hb : 0 < B) (I : ℕ) :
    ∀ i ∈ range I, (i:ℝ)/B ∈ Set.Icc (i/B) ((i+1:ℝ)/B) :=
  fun i _ => ⟨le_rfl, by gcongr; linarith⟩

theorem midpoint_tags {B : ℝ} (hb : 0 < B) (I : ℕ) :
    ∀ i ∈ range I, ((i:ℝ)+1/2)/B ∈ Set.Icc (i/B) ((i+1:ℝ)/B) :=
  fun i _ => by constructor <;> gcongr <;> linarith

/-- All factors outside the exponential of the partial-count formula. -/
theorem prefactor {B : ℝ} (I : ℕ) (h : I < B) (T : ℝ) :
    ∏ i ∈ range I, (T * (1 - i/B)^3 / (i+1:ℝ)) =
      1 / (I.factorial : ℝ) * T^I * (Gamma (B+1) / (Gamma (B-I+1)*B^I))^3 := by
  have e : ∏ i ∈ range I, (i+1:ℝ) = I.factorial := by
    clear h
    induction I with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [prod_div_distrib,prod_mul_distrib,prod_const,card_range,e,
    prod_pow,normalized I h]
  ring

/-- Summing the remaining inverse leave densities incurs only a logarithm. -/
theorem harmonic_error {B : ℝ} (I : ℕ) (hi : I < B) :
    ∑ i ∈ range I, 1/(B-i) ≤ log B - log (B-I) := by
  have h (i : ℕ) (h : i ∈ range I) :
      1/(B-i) ≤ -log (B-↑(i+1 : ℕ)) - -log (B-i) := by
    have e : (↑(i+1 : ℕ) : ℝ) < B :=
      lt_of_le_of_lt (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp h)) hi
    push_cast at e ⊢
    have a : 0 < B-i := by linarith
    have b : 0 < B-(i+1:ℝ) := by linarith
    have d := one_sub_inv_le_log_of_pos (div_pos a b)
    rw [log_div a.ne' b.ne',inv_div] at d
    rw [show 1/(B-i) = 1-(B-(i+1:ℝ))/(B-i) by field_simp; ring]
    linarith
  apply (sum_le_sum h).trans
  rw [sum_range_sub (fun i => -log (B-i))]
  simp only [Nat.cast_zero,sub_zero]
  exact le_of_eq (by ring)

theorem log_error {B : ℝ} (I : ℕ) (hi : 1 ≤ B-I) :
    (∑ i ∈ range I, 1/(B-i)) / B ≤ log B / B := by
  have h : (I:ℝ) < B := by linarith
  exact div_le_div_of_nonneg_right
    ((harmonic_error I h).trans (sub_le_self _ (log_nonneg hi)))
    (le_trans (by positivity) h.le)

lemma regular_smooth : ContDiffOn ℝ 1 regular (Set.Icc 0 1) := by
  unfold regular
  fun_prop (disch := intros x hx; have := hx.1; positivity)

/-- Quantitative form of the endpoint expansion in (1.5). -/
theorem endpoint_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 ≤ q → q < 1 →
    |g q - log (1-q) - (log 2 - 11/72)| ≤ K*(1-q) := by
  obtain ⟨K,h⟩ := regular_smooth.exists_lipschitzOnWith one_ne_zero
    (convex_Icc ..) isCompact_Icc
  refine ⟨K,K.coe_nonneg,fun q hq hu => ?_⟩
  have he : regular 1 = log 2 - 11/72 := by norm_num [regular]; ring
  rw [g,add_sub_cancel_right,← he,abs_sub_comm]
  simpa only [Real.dist_eq,abs_of_pos (sub_pos.mpr hu)] using
    h.dist_le_mul 1 ⟨zero_le_one,le_rfl⟩ q ⟨hq,hu.le⟩

lemma bounded_fg : ∃ D : ℝ, 0 ≤ D ∧ ∀ B Q : ℝ, 0 ≤ Q → Q < 1 → 1 ≤ B →
    1/B ≤ 1-Q → |f Q| ≤ D ∧ |g Q| ≤ D + log B := by
  have cf : ContinuousOn f (Set.Icc 0 1) := by
    unfold f
    fun_prop (disch := intros x hx; linarith [hx.1])
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn regular_smooth.continuousOn
  refine ⟨|a|+|b|,by positivity,fun B Q hq hu hB hv => ?_⟩
  have e := ha Q ⟨hq,hu.le⟩
  have d := hb Q ⟨hq,hu.le⟩
  rw [Real.norm_eq_abs] at e d
  constructor
  · linarith [le_abs_self a,abs_nonneg b]
  rw [g]
  apply (abs_add_le ..).trans
  have l := log_le_log (by positivity : 0 < 1/B) hv
  rw [one_div,log_inv] at l
  rw [abs_of_nonpos (log_nonpos (by linarith : 0 ≤ 1-Q) (by linarith))]
  linarith [le_abs_self b,abs_nonneg a]

/-- Rescale both quadrature estimates by the powers of ν in the ratio theorem. -/
theorem ratio_sums :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N B : ℝ, 4 ≤ N → B = N*(N-1)/6 → ∀ I : ℕ, 1 ≤ B-I →
      |(∑ i ∈ range I, (c₁ (i/B)/(N-2) + c₂ (i/B)/(N-2)^2)) -
        ((N+1)*f (I/B) + g (I/B))| ≤ C*((1+log B)/N + 1/(B-I)) := by
  obtain ⟨a,ha,h₁⟩ := c₁_sum
  obtain ⟨b,hb,h₂⟩ := c₂_sum
  obtain ⟨d,hd,hfg⟩ := bounded_fg
  refine ⟨2*a + b + 16*d + 12,by positivity,fun N B hn he I hi => ?_⟩
  have hN : 0 < N := by linarith
  have hm : 0 < N-2 := by linarith
  have hu : 1 ≤ B := by linarith [(Nat.cast_nonneg (α := ℝ) I)]
  have hB : 0 < B := by linarith
  have hg : 0 < B-I := by linarith
  have hl := log_nonneg hu
  have lt : (I:ℝ) < B := by linarith
  let q := (I:ℝ)/B
  obtain ⟨hf,hg'⟩ := hfg B q (by unfold q; positivity) ((div_lt_one hB).mpr lt) hu
    (by unfold q; rw [le_sub_iff_add_le,← add_div,div_le_one hB]; linarith)
  let x := ∑ i ∈ range I, c₁ (i/B) / B
  let y := ∑ i ∈ range I, c₂ (i/B) / B
  have hx : |x - 6*f q| ≤ a/B := h₁ B I lt _ (left_tags hB I)
  have hy : |y - 6*g q| ≤ b/(B-I) := h₂ B I lt _ (left_tags hB I)
  have e₁ : |B/(N-2)*(x-6*f q)| ≤ 2*a/N := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < B/(N-2))]
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B/(N-2))).trans
    field_simp
    nlinarith
  have e₂ : |B/(N-2)^2*(y-6*g q)| ≤ b/(B-I) := by
    have h : B/(N-2)^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    rw [abs_mul,abs_of_pos (by positivity : 0 < B/(N-2)^2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans hy
  have e₃ : |2/(N-2)*f q| ≤ 4*d/N := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2/(N-2))]
    apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2/(N-2))).trans
    field_simp
    nlinarith
  have e₄ : |(3*N-4)/(N-2)^2*g q| ≤ 12/N*(d+log B) := by
    have h : 0 < 3*N-4 := by linarith
    rw [abs_mul,abs_of_pos (by positivity : 0 < (3*N-4)/(N-2)^2)]
    apply mul_le_mul _ hg' (abs_nonneg _) (by positivity)
    field_simp
    nlinarith [sq_nonneg (N-4)]
  have eq : (∑ i ∈ range I, (c₁ (i/B)/(N-2) + c₂ (i/B)/(N-2)^2)) -
        ((N+1)*f q + g q) =
        B/(N-2)*(x-6*f q) + B/(N-2)^2*(y-6*g q) + 2/(N-2)*f q +
        (3*N-4)/(N-2)^2*g q := by
    unfold x y
    rw [sum_add_distrib,← sum_div,← sum_div,← sum_div,← sum_div]
    field_simp
    rw [he]
    ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add e₁ e₂)) e₃)) e₄).trans
  have e : 2*a/N + b/(B-I) + 4*d/N + 12/N*(d+log B) =
      (2*a+16*d+12*log B)/N + b/(B-I) := by ring
  rw [e,mul_add,← mul_div_assoc,← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hN.le
    nlinarith [mul_nonneg ha hl,mul_nonneg hb hl,mul_nonneg hd hl]
  · apply div_le_div_of_nonneg_right _ hg.le
    linarith

end StsV4.Analysis.Telescoping
end
end
