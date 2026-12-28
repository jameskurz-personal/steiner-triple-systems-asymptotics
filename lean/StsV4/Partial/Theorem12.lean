module

public import StsV4.Partial.Expansion
public import StsV4.Analysis.Telescoping

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Theorem12

open Finset PathFlips Prob.Finite Loop Typical PathCount Filter
open scoped Classical

variable {N l j m : ℕ} {κ : ℝ}

open Correlations Expansion Leading Real
open StsV4.Analysis.Telescoping
open PalomarStsV4 (blockBound)

def Ratio (κ₀ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (l : ℝ) < blockBound N →
    ∀ q p h : ℝ, q = l / blockBound N → p = 1 - q → h = p * ((N : ℝ) - 1) → (N : ℝ) ^ κ₀ ≤ h →
      ∃ θ : ℝ, |θ| ≤ C / ((N : ℝ) ^ 2 * h) ∧
        ((l : ℝ) + 1) * PalomarStsV4.partialStsCount N (l + 1) /
            (PalomarStsV4.partialStsCount N l * (N.choose 3 : ℝ) * p ^ 3) =
          Real.exp (PalomarStsV4.c₁ q / ((N : ℝ) - 2) + PalomarStsV4.c₂ q / ((N : ℝ) - 2) ^ 2 + θ)

theorem ratio_of_estimates (hk : 0 < κ) (ku : κ < 1) (input : TriangleEstimates κ) :
    Ratio κ := by
  obtain ⟨C,hc,ev⟩ := input
  obtain ⟨D,hd,hD⟩ := second_bound
  have big : ∀ᶠ N : ℕ in atTop, 2*(4+4*C+4*D) ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N₀,u⟩ := eventually_atTop.mp (ev.and ((prepare hk ku).and big))
  refine ⟨4*C+(4*C+4*D)*(8+4*C+4*D)+2*(4+4*C+4*D)^3,N₀,?_⟩
  rintro N hn l _ q' p H rfl rfl rfl hl
  change Large N l κ at hl
  have eq : (l:ℝ)/blockBound N = q N l := by rw [Loop.q,Interop.density_eq,sub_sub_cancel]
  obtain ⟨n,ne,_,p',q₀,_,_,_⟩ := (u N hn).2.1 l hl
  have n' : (4:ℝ) ≤ N := by exact_mod_cast n
  have hp := positive (by omega) p'
  have q₁ : q N l < 1 := by unfold Loop.q; linarith
  have hh : 1 ≤ h N l := (Real.one_le_rpow (by linarith : (1:ℝ) ≤ N) hk.le).trans hl
  have ht : (triangles N).Nonempty := card_pos.mp (by
    rw [triangles,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by omega))
  obtain ⟨T,ht⟩ := ht
  have t := triangle_mem.mp ht
  obtain ⟨hw,hT⟩ := (u N hn).1 l hl T t
  rw [eq,show 1-q N l=density N l by simp [Loop.q],Interop.c₁_eq,Interop.c₂_eq,triangle_ratio l t]
  apply expansion_to_exp (C := 4*C) (by positivity) hd n' hh
    (by simp [Loop.q,Typical.h]) q₀ q₁ (u N hn).2.2 (hD _ q₀ q₁)
  have ec : (edges T).card = 3 := pairs_in _ t
  obtain ⟨a,b,c,ab,ac,bc,he⟩ := card_eq_three.mp ec
  rw [he] at hw hT ⊢
  rw [rho_three (by omega) hp ab ac bc, mul_div_assoc]
  have r := hw a (by simp) b (by simp) ab
  have s := hw a (by simp) c (by simp) ac
  have v := hw b (by simp) c (by simp) bc
  unfold ν at r s v hT
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp r,abs_le.mp s,abs_le.mp v,abs_le.mp hT]

lemma initial (N : ℕ) : (PalomarStsV4.partialStsCount N 0 : ℝ) = 1 := by
  let a : Level N 0 := ⟨∅,by simp [Packing]⟩
  have h : ∀ b : Level N 0, b = a := fun b => Subtype.ext (card_eq_zero.mp b.property.2)
  rw [← Rare.challenge_count,Rare.count,Fintype.card_eq_one_iff.mpr ⟨a,h⟩,Nat.cast_one]

lemma product_count (N I : ℕ) (hI : (I:ℝ) < blockBound N) (e : ℕ → ℝ)
    (steps : ∀ i ∈ range I, (PalomarStsV4.partialStsCount N (i+1):ℝ) =
      PalomarStsV4.partialStsCount N i * (((N.choose 3:ℝ) * (1-i/blockBound N)^3 / (i+1:ℝ)) *
        exp (e i))) :
    (PalomarStsV4.partialStsCount N I:ℝ) =
      1/(I.factorial:ℝ) * (N.choose 3:ℝ)^I * (Gamma (blockBound N+1) /
        (Gamma (blockBound N-I+1)*blockBound N^I))^3 * exp (∑ i ∈ range I, e i) := by
  rw [← prefactor I hI,exp_sum,← prod_mul_distrib]
  clear hI
  induction I with
  | zero => simp [initial]
  | succ I ih =>
    rw [prod_range_succ,steps I (by simp),ih (fun i hi => steps i (mem_range.mpr
      (Nat.lt_succ_of_lt (mem_range.mp hi))))]

def mainTerm (B n : ℝ) (i : ℕ) := SecondOrder.c₁ (i/B)/(n-2) + SecondOrder.c₂ (i/B)/(n-2)^2

lemma sum_errors {n B C : ℝ} {I : ℕ} (hc : 0 ≤ C) (hn : 4 ≤ n) (hl : 1 ≤ log n)
    (hb : B = n*(n-1)/6) (hi : n ≤ B-I) (e : ℕ → ℝ)
    (err : ∀ i ∈ range I, |e i| ≤ C/(n^2*((1-i/B)*(n-1)))) :
    |∑ i ∈ range I, e i| ≤ C*log n/n := by
  have np : 0 < n := by linarith
  have bp : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) I]
  have g : log B ≤ 2*log n := by
    rw [← show log (n^2) = 2*log n by rw [log_pow]; norm_num]
    exact log_le_log bp (by nlinarith)
  have b (i) (h : i ∈ range I) : |e i| ≤ C/(6*n)*(1/(B-i)) := by
    apply (err i h).trans
    rw [show n^2*((1-i/B)*(n-1)) = 6*n*(B-i) by
      field_simp
      rw [hb]
      ring]
    rw [div_mul_div_comm,mul_one]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum b).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left
    ((harmonic_error I (by linarith : (I:ℝ) < B)).trans
      (sub_le_self _ (log_nonneg (by linarith : 1 ≤ B-I)))) (by positivity : 0 ≤ C/(6*n))).trans
  field_simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

lemma combine_errors {n B C D : ℝ} {I : ℕ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hn : 4 ≤ n) (hl : 1 ≤ log n) (hb : B = n*(n-1)/6) (hi : n ≤ B-I)
    (e : ℕ → ℝ) (err : ∀ i ∈ range I, |e i| ≤ C/(n^2*((1-i/B)*(n-1))))
    (riemann : |(∑ i ∈ range I, mainTerm B n i) -
        ((n+1)*SecondOrder.f (I/B) + SecondOrder.g (I/B))| ≤ D*((1+log B)/n+1/(B-I))) :
    |(∑ i ∈ range I, (mainTerm B n i+e i)) -
        ((n+1)*SecondOrder.f (I/B) + SecondOrder.g (I/B))| ≤ (4*D+C)*log n/n := by
  have np : 0 < n := by linarith
  have bp : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) I]
  have g : log B ≤ 2*log n := by
    rw [← show log (n^2) = 2*log n by rw [log_pow]; norm_num]
    exact log_le_log bp (by nlinarith)
  rw [sum_add_distrib,add_sub_right_comm,add_mul (4*D) C,add_div]
  apply (abs_add_le ..).trans
  apply add_le_add _ (sum_errors hc hn hl hb hi e err)
  apply riemann.trans
  rw [mul_comm 4 D,mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  apply (add_le_add le_rfl (div_le_div_of_nonneg_left zero_le_one np hi)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) np.le

theorem count_of_ratio {κ₀ : ℝ} (h0 : 0 < κ₀) (input : Ratio (κ₀/2)) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (PalomarStsV4.partialStsCount N I : ℝ) = PalomarStsV4.partialFormula N I * Real.exp θ := by
  obtain ⟨C,N₀,step⟩ := input
  obtain ⟨D,hd,quad⟩ := ratio_sums
  have big : ∀ᶠ N : ℕ in atTop, 4 ≤ (N:ℝ)^(κ₀/2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < κ₀/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hl : ∀ᶠ N : ℕ in atTop, 1 ≤ log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨4*D+|C|,eventually_atTop.mp ?_⟩
  filter_upwards [big,hl,eventually_ge_atTop N₀,eventually_ge_atTop 4] with N hg hlog hn hn'
  intro I hi hh
  let B := blockBound N
  have n : (4:ℝ) ≤ N := by exact_mod_cast hn'
  have np : 0 < (N:ℝ) := by linarith
  have bp : 0 < B := lt_of_le_of_lt (Nat.cast_nonneg I) hi
  have be : B = (N:ℝ)*(N-1)/6 := rfl
  have sq : (N:ℝ)^κ₀ = (N:ℝ)^(κ₀/2)*(N:ℝ)^(κ₀/2) := by rw [← rpow_add np]; congr 1; ring
  have aux (i : ℕ) (h : i ≤ I) : (N:ℝ)^(κ₀/2) ≤ (1-i/B)*((N:ℝ)-1) := by
    have p : (1-I/B) ≤ 1-i/B := by gcongr
    have pos := sub_pos.mpr ((div_lt_one bp).mpr hi)
    change (N:ℝ)^κ₀ ≤ (N:ℝ)*(1-I/B) at hh
    nlinarith [mul_le_mul_of_nonneg_right p (show 0 ≤ (N:ℝ)-1 by linarith),
      mul_nonneg pos.le (show 0 ≤ (N:ℝ)-2 by linarith)]
  have gap : (N:ℝ) ≤ B-I := by
    have a : 16 ≤ (N:ℝ)*(1-I/B) := by nlinarith
    have e : B-I = (N:ℝ)*(1-I/B)*((N:ℝ)-1)/6 := by
      field_simp
      rw [be]
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (N:ℝ)-1 by linarith)]
  have one (i : ℕ) (h : i ∈ range I) :
      ∃ t : ℝ, |t| ≤ |C|/((N:ℝ)^2*((1-i/B)*(N-1))) ∧
        (PalomarStsV4.partialStsCount N (i+1):ℝ) = PalomarStsV4.partialStsCount N i *
          (((N.choose 3:ℝ)*(1-i/B)^3/(i+1:ℝ))*exp (mainTerm B N i+t)) := by
    have ii := (mem_range.mp h).le
    have u := aux i ii
    obtain ⟨t,ht,eq⟩ := step N hn i (lt_of_le_of_lt (by exact_mod_cast ii) hi)
      _ _ _ rfl rfl rfl u
    have p : 0 < (1-i/B)*((N:ℝ)-1) := by linarith
    refine ⟨t,ht.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)),?_⟩
    rw [Interop.c₁_eq,Interop.c₂_eq] at eq
    have d : (PalomarStsV4.partialStsCount N i:ℝ)*(N.choose 3:ℝ)*(1-i/B)^3 ≠ 0 := by
      intro z
      rw [show blockBound N = B from rfl,z,div_zero] at eq
      exact (exp_pos _).ne eq
    have v := (div_eq_iff d).mp eq
    unfold mainTerm
    rw [div_mul_eq_mul_div,← mul_div_assoc,eq_div_iff (by positivity)]
    convert v using 1 <;> ring
  choose! e he using one
  let L := ((N:ℝ)+1)*SecondOrder.f (I/B)+SecondOrder.g (I/B)
  let S := ∑ i ∈ range I, (mainTerm B N i + e i)
  refine ⟨S-L,combine_errors (abs_nonneg C) hd n hlog be gap e (fun i h => (he i h).1)
    (quad N B n be I (by linarith)),?_⟩
  rw [product_count N I hi (fun i => mainTerm B N i + e i) (fun i h => (he i h).2),
    PalomarStsV4.partialFormula,Interop.f_eq,Interop.g_eq (by change 0 ≤ (I:ℝ)/B; positivity)
      ((div_lt_one bp).mpr hi),mul_assoc _ (exp _) (exp _),← exp_add]
  change _ * exp S = _ * exp (L+(S-L))
  rw [add_sub_cancel]

theorem count_of_estimates {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1)
    (input : TriangleEstimates (κ₀/2)) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (PalomarStsV4.partialStsCount N I : ℝ) = PalomarStsV4.partialFormula N I * Real.exp θ :=
  count_of_ratio h0 (ratio_of_estimates (by linarith) (by linarith) input)

variable {v a b : Fin N}

lemma centered_pair (P : Level N l) (hp : 0 < density N l) (ha : v ≠ a) :
    centered P v a = density N l * theta (density N l) P (pair v a ha) := by
  simp only [centered,Matrix.of_apply,A,dite_eq_left ha,ite_eq_right ha,theta]
  field_simp

lemma mean_degree [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l) (v : Fin N) :
    uExp (fun P : Level N l => deg P v) = h N l := by
  unfold deg
  rw [Prob.Finite.exp_sum,← sum_erase_add _ _ (mem_univ v)]
  have e (a) (ha : a ∈ univ.erase v) :
      uExp (fun P : Level N l => A P v a) = density N l := by
    have h := (mem_erase.mp ha).1.symm
    simpa [A,h] using mean_leave hn hp (pair v a h)
  rw [sum_congr rfl e,sum_const,card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  simp [h,mul_comm,constant]

def cov (l : ℕ) (v a b : Fin N) :=
  uExp (fun P : Level N l => centered P v a * centered P v b)

lemma diagonal_cov [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (ha : v ≠ a) : cov l v a a = density N l * q N l := by
  have m := mean_leave hn hp (pair v a ha)
  have e (P : Level N l) : centered P v a * centered P v a =
      (1-2*density N l)*leave (pair v a ha) P + density N l^2*(1:ℝ) := by
    simp only [centered,Matrix.of_apply,A,dite_eq_left ha,ite_eq_right ha,leave]
    split <;> ring
  unfold cov
  simp_rw [e]
  rw [linear,m,constant,Loop.q]
  ring

lemma pair_cov (hp : 0 < density N l) (ha : v ≠ a) (hb : v ≠ b) (ab : a ≠ b) :
    cov l v a b = density N l^2 * Phi l {pair v a ha,pair v b hb} := by
  unfold cov Phi uExp
  rw [← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro P _
  simp only [centered_pair P hp ha,centered_pair P hp hb,mon,
    prod_insert (show pair v a ha ∉ {pair v b hb} by simp [(pair_diff ha hb ab).1]),prod_singleton]
  ring

/-- Exact diagonal and ordered off-diagonal decomposition on the actual level. -/
theorem variance_identity [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    (v : Fin N) :
    uVar (fun P : Level N l => deg P v) = h N l*q N l +
      ∑ a ∈ univ.erase v, ∑ b ∈ (univ.erase v).erase a, cov l v a b := by
  let U := univ.erase v
  have row (P : Level N l) : (deg P v - h N l)^2 =
      ∑ a ∈ U, ∑ b ∈ U, centered P v a * centered P v b := by
    have e : deg P v - h N l = ∑ a ∈ U, centered P v a := by
      rw [← Typical.row_sum P v hn,← sum_erase_add _ _ (mem_univ v)]
      simp [U,centered]
    rw [e,sq,sum_mul]
    simp_rw [mul_sum]
  rw [uVar,mean_degree hn hp]
  simp_rw [row,Prob.Finite.exp_sum]
  have r (a) (ha : a ∈ U) : (∑ b ∈ U, cov l v a b) =
      density N l*q N l + ∑ b ∈ U.erase a, cov l v a b := by
    rw [← sum_erase_add _ _ ha,diagonal_cov hn hp (mem_erase.mp ha).1.symm,add_comm]
  change (∑ a ∈ U, ∑ b ∈ U, cov l v a b) = _
  rw [sum_congr rfl r,sum_add_distrib,sum_const,nsmul_eq_mul]
  have c : (U.card:ℝ) = N-1 := by
    unfold U
    rw [card_erase_of_mem (mem_univ v),card_univ,
      Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  rw [c,h]
  unfold U
  ring

lemma variance_error [Nonempty (Level N l)] (hn : 3 ≤ N) (hp : 0 < density N l)
    (v : Fin N) {D : ℝ} (hw : ∀ a b : Fin N, v ≠ a → v ≠ b → a ≠ b →
      |cov l v a b - density N l^2*(q N l/(1+q N l)*ν N)| ≤ D/(N:ℝ)^2)
    (hd : 0 ≤ D) :
    |uVar (fun P : Level N l => deg P v) - 2*h N l*q N l/(1+q N l)| ≤ D := by
  let U := univ.erase v
  let c := density N l^2*(q N l/(1+q N l)*ν N)
  have np : (3:ℝ) ≤ N := by exact_mod_cast hn
  have n : 0 < (N:ℝ) := by linarith
  have nm : 0 < (N:ℝ)-2 := by linarith
  have size : (U.card:ℝ) = N-1 := by
    unfold U
    rw [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  have total (x : ℝ) : (∑ a ∈ U, ∑ _ ∈ U.erase a, x) = (N-1:ℝ)*((N:ℝ)-2)*x := by
    have u (a) (ha : a ∈ U) : (∑ _ ∈ U.erase a, x) = ((N:ℝ)-2)*x := by
      have up : 1 ≤ U.card := card_pos.mpr ⟨_,ha⟩
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha,Nat.cast_sub up,size,Nat.cast_one]
      ring
    rw [sum_congr rfl u,sum_const,nsmul_eq_mul,size,mul_assoc]
  have main : h N l*q N l + (∑ a ∈ U, ∑ _ ∈ U.erase a, c) = 2*h N l*q N l/(1+q N l) := by
    have hq : 0 ≤ q N l := by
      rw [Loop.q,density,sub_sub_cancel]
      have u : 0 < (N:ℝ)-1 := by linarith
      positivity
    rw [total]
    unfold c ν h
    field_simp
    unfold Loop.q
    ring
  rw [variance_identity (by omega) hp,← main,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ a ∈ U, ∑ _ ∈ U.erase a, D/(N:ℝ)^2)
  · apply sum_le_sum
    intro a ha
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro b hb
    exact hw a b (mem_erase.mp ha).1.symm (mem_erase.mp (mem_of_mem_erase hb)).1.symm
      (mem_erase.mp hb).1.symm
  rw [total,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ D]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hd

lemma wedge_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 ≤ q → q < 1 →
    |SecondOrder.value q 11| * (1-q) ≤ D := by
  let f (q : ℝ) := 2*q*(q^4-2*q^3-7*q^2-5*q-3)/(1+q)^4
  have cf : ContDiffOn ℝ 1 f (Set.Icc 0 1) := by
    unfold f
    fun_prop (disch := intros x hx; have := hx.1; positivity)
  obtain ⟨d,u⟩ := isCompact_Icc.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|d|,abs_nonneg _,fun q h ht => ?_⟩
  have hp := sub_pos.mpr ht
  have eq : SecondOrder.value q 11*(1-q) = f q := by
    simp only [SecondOrder.value,f]
    field_simp
  rw [← abs_of_pos hp,← abs_mul,eq,← norm_eq_abs]
  exact (u q ⟨h,ht.le⟩).trans (le_abs_self _)

/-- Corollary 3.13 given the wedge estimate in the second-order expansion. -/
theorem variance_of_estimates (hk : 0 < κ) (ku : κ < 1) (input : TriangleEstimates κ) :
    ∃ K : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Large N l κ → ∀ v : Fin N,
      |uVar (fun P : Level N l => deg P v) - 2*h N l*q N l/(1+q N l)| ≤ K := by
  obtain ⟨C,hc,ev⟩ := input
  obtain ⟨D,hd,bd⟩ := wedge_bound
  refine ⟨C+4*D,eventually_atTop.mp ?_⟩
  filter_upwards [ev,prepare hk ku] with N inp s
  intro l hl v
  obtain ⟨n,ne,_,p',q₀,_,_,_⟩ := s l hl
  have hp := positive (by omega) p'
  have pu : density N l ≤ 1 := by unfold Loop.q at q₀; linarith
  have nr : (4:ℝ) ≤ N := by exact_mod_cast n
  have np : 0 < (N:ℝ) := by linarith
  have nm : 0 < (N:ℝ)-2 := by linarith
  have hh : 1 ≤ h N l := (Real.one_le_rpow (by linarith : (1:ℝ) ≤ N) hk.le).trans hl
  have H : 0 < h N l := by linarith
  have hD := bd (q N l) q₀ (by unfold Loop.q; linarith)
  rw [show 1-q N l = density N l by simp [Loop.q]] at hD
  apply variance_error (by omega) hp v _ (by positivity)
  intro a b ha hb ab
  have w := (inp l hl (tri v a b) (card_triple ha hb ab)).1
  rw [tri_edges ha hb ab] at w
  have r := w _ (mem_insert_self ..) (pair v b hb) (by simp) (pair_diff ha hb ab).1
  rw [pair_cov hp ha hb ab,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),add_div]
  have d : density N l^2 * |SecondOrder.value (q N l) 11| ≤ D := by
    rw [sq,mul_assoc,mul_comm (density N l) (|_|)]
    exact (mul_le_of_le_one_left (by positivity) pu).trans hD
  unfold wedge at r
  rw [show Phi l {pair v a ha,pair v b hb}-q N l/(1+q N l)*ν N =
    Phi l {pair v a ha,pair v b hb} -
      (q N l/(1+q N l)*ν N + SecondOrder.value (q N l) 11*ν N^2) +
        SecondOrder.value (q N l) 11*ν N^2 by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg _)).trans
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp.le pu)).trans
    exact r.trans (div_le_div_of_nonneg_left hc (by positivity) (le_mul_of_one_le_right (by positivity) hh))
  rw [abs_mul,abs_of_nonneg (sq_nonneg (ν N)),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right d (sq_nonneg _)).trans
  rw [ν,inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4 D,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((N:ℝ)-4)]) hd

/-- Theorem 1.2 (i), in the challenge interface. -/
theorem main_thm_1_2_ratio {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (l : ℝ) < blockBound N →
      ∀ q p h : ℝ, q = l / blockBound N → p = 1 - q → h = p * ((N : ℝ) - 1) → (N : ℝ) ^ κ₀ ≤ h →
        ∃ θ : ℝ, |θ| ≤ C / ((N : ℝ) ^ 2 * h) ∧
          ((l : ℝ) + 1) * PalomarStsV4.partialStsCount N (l + 1) /
              (PalomarStsV4.partialStsCount N l * (N.choose 3 : ℝ) * p ^ 3) =
            Real.exp (PalomarStsV4.c₁ q / ((N : ℝ) - 2) + PalomarStsV4.c₂ q / ((N : ℝ) - 2) ^ 2 + θ) :=
  ratio_of_estimates h0 h1 (triangle_estimates h0 h1)

/-- Logarithmic form of the one-step estimate. -/
theorem log_ratio {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (l : ℝ) < blockBound N →
      ∀ q p h : ℝ, q = l / blockBound N → p = 1 - q → h = p * ((N : ℝ) - 1) → (N : ℝ) ^ κ₀ ≤ h →
        ∃ θ : ℝ, |θ| ≤ C / ((N : ℝ) ^ 2 * h) ∧
          Real.log (((l : ℝ) + 1) * PalomarStsV4.partialStsCount N (l + 1) /
              (PalomarStsV4.partialStsCount N l * (N.choose 3 : ℝ) * p ^ 3)) =
            (PalomarStsV4.c₁ q / ((N : ℝ) - 2) + PalomarStsV4.c₂ q / ((N : ℝ) - 2) ^ 2 + θ) := by
  obtain ⟨C,N₀,r⟩ := main_thm_1_2_ratio h0 h1
  refine ⟨C,N₀,?_⟩
  intro N hn l hl q p h hq hp hh hd
  obtain ⟨θ,t,e⟩ := r N hn l hl q p h hq hp hh hd
  exact ⟨θ,t,by rw [e,Real.log_exp]⟩

/-- Theorem 1.2 (ii), in the challenge interface. -/
theorem main_thm_1_2_count {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (PalomarStsV4.partialStsCount N I : ℝ) = PalomarStsV4.partialFormula N I * Real.exp θ :=
  count_of_estimates h0 h1 (triangle_estimates (by linarith) (by linarith))

/-- Corollary 3.13, uniformly in the vertex and level. -/
theorem corollary_3_13 (hk : 0 < κ) (ku : κ < 1) :
    ∃ K : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Large N l κ → ∀ v : Fin N,
      |uVar (fun P : Level N l => deg P v) - 2*h N l*q N l/(1+q N l)| ≤ K :=
  variance_of_estimates hk ku (triangle_estimates hk ku)

#print axioms ManyPaths.many_paths
#print axioms Correlations.proposition_3_8
#print axioms Correlations.correlation_size
#print axioms Expansion.Encoding.system_for_graph
#print axioms Expansion.expansion
#print axioms Expansion.split_expansion
#print axioms Expansion.triangle_estimates
#print axioms main_thm_1_2_ratio
#print axioms log_ratio
#print axioms main_thm_1_2_count
#print axioms corollary_3_13
end StsV4.Partial.Theorem12
end
end
