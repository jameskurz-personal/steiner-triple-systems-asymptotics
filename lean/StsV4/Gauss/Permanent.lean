module

public import StsV4.Gauss.Moments
public import StsV4.Prob.Finite

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Steiner Triple Systems, §5.
-/

@[expose] public section

noncomputable section
namespace StsV4.Gauss.Permanent
open Finset Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := ι → ι → ℝ
def mass (B : Mat ι) := ∑ i, ∑ j, B i j
def energy (B : Mat ι) := ∑ i, ∑ j, B i j ^ 2
def radiusSq (B : Mat ι) := ∑ i, ∑ j, (B i j - 1) ^ 2
def term (B : Mat ι) (σ : Equiv.Perm ι) := ∏ j, B (σ j) j
def perm (B : Mat ι) := ∑ σ, term B σ
def phi (B : Mat ι) := perm B / (Fintype.card ι).factorial

omit [Fintype ι] [DecidableEq ι] in
def mix (s x y : ℝ) := √((1-s)*x^2+s*y^2)

lemma mix_sq {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    mix s x y ^ 2 = (1-s)*x^2+s*y^2 :=
  sq_sqrt (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _))
    (mul_nonneg hs.1 (sq_nonneg _)))

lemma mix_ge {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    (1-s)*x+s*y ≤ mix s x y := by
  have h := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (x-y))
  nlinarith [mix_sq hs x y, show 0 ≤ mix s x y from sqrt_nonneg _]

lemma mix_gt {s x y : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hxy : x ≠ y) :
    (1-s)*x+s*y < mix s x y := by
  have h := mul_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  nlinarith [mix_sq (Set.Ioo_subset_Icc_self hs) x y, show 0 ≤ mix s x y from sqrt_nonneg _]

lemma mix_prod {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (a b c d : ℝ) :
    (1-s)*(a*c)+s*(b*d) ≤ mix s a b * mix s c d := by
  have h : ((1-s)*(a*c)+s*(b*d))^2 ≤ (mix s a b * mix s c d)^2 := by
    rw [mul_pow, mix_sq hs, mix_sq hs]
    nlinarith only [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (a*d-b*c))]
  exact le_of_sq_le_sq h (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

def smooth (B : Mat ι) (a b : ι) (s : ℝ) : Mat ι :=
  fun i j => mix s (B i j) (B i (Equiv.swap a b j))

omit [Fintype ι] in
lemma smooth_zero {B : Mat ι} (hB : 0 ≤ B) (a b : ι) : smooth B a b 0 = B := by
  funext i j
  simp [smooth,mix,Real.sqrt_sq (show 0 ≤ B i j from hB i j)]

theorem smooth_energy (B : Mat ι) (a b : ι) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    energy (smooth B a b s) = energy B := by
  apply sum_congr rfl
  intro i _
  simp only [smooth, mix_sq hs, sum_add_distrib, ← mul_sum,
    Equiv.sum_comp (Equiv.swap a b) (fun j => B i j ^ 2)]
  ring

theorem smooth_mass (B : Mat ι) {i a b : ι} (hne : B i a ≠ B i b) {s : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) : mass B < mass (smooth B a b s) := by
  let f := fun u j => (1-s)*B u j+s*B u (Equiv.swap a b j)
  have e (u : ι) : ∑ j, B u j = ∑ j, f u j := by
    simp only [f,sum_add_distrib, ← mul_sum, Equiv.sum_comp (Equiv.swap a b) (B u)]
    ring
  have h (u j : ι) : f u j ≤ smooth B a b s u j := mix_ge (Set.Ioo_subset_Icc_self hs) _ _
  unfold mass
  rw [sum_congr rfl (fun u _ => e u)]
  refine sum_lt_sum (fun u _ => sum_le_sum fun j _ => h u j)
    ⟨i,mem_univ _,sum_lt_sum (fun j _ => h i j) ⟨a,mem_univ _,?_⟩⟩
  simpa [f,smooth] using mix_gt hs hne

lemma factor_two (f : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    (∏ j, f j) = (∏ j ∈ (univ.erase a).erase b, f j) * (f a * f b) := by
  rw [mul_comm (f a), ← mul_assoc, prod_erase_mul _ _ (by simp [hab.symm]),
    prod_erase_mul _ _ (mem_univ _)]

lemma smooth_term {B : Mat ι} (hB : 0 ≤ B) {a b : ι} (hab : a ≠ b)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (σ : Equiv.Perm ι) :
    (1-s)*term B σ + s*term B (σ * Equiv.swap a b) ≤ term (smooth B a b s) σ := by
  let T := (univ.erase a).erase b
  let c := ∏ j ∈ T, B (σ j) j
  have e (j) (hj : j ∈ T) : Equiv.swap a b j = j :=
    Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
  have e₁ : (∏ j ∈ T, B ((σ * Equiv.swap a b) j) j) = c :=
    prod_congr rfl fun j hj => by simp [e j hj]
  have e₂ : (∏ j ∈ T, smooth B a b s (σ j) j) = c := by
    refine prod_congr rfl fun j hj => ?_
    unfold smooth mix
    rw [e j hj, show ∀ x : ℝ, (1-s)*x^2+s*x^2 = x^2 by intro x; ring,
      Real.sqrt_sq (hB _ _)]
  unfold term
  rw [factor_two _ hab, factor_two (fun j => B ((σ * Equiv.swap a b) j) j) hab,
    factor_two (fun j => smooth B a b s (σ j) j) hab, e₁, e₂]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,smooth]
  have hc : 0 ≤ c := prod_nonneg fun j _ => hB _ _
  convert mul_le_mul_of_nonneg_left
    (mix_prod hs (B (σ a) a) (B (σ a) b) (B (σ b) b) (B (σ b) a)) hc using 1
  unfold c T
  ring

theorem smooth_perm {B : Mat ι} (hB : 0 ≤ B) {a b : ι} (hab : a ≠ b)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : perm B ≤ perm (smooth B a b s) := by
  have h := sum_le_sum (s := univ) (fun σ _ => smooth_term hB hab hs σ)
  have e : ∑ σ, term B (σ * Equiv.swap a b) = ∑ σ, term B σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) (term B)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e] at h
  unfold perm
  linarith

omit [DecidableEq ι] in
lemma radius_identity (B : Mat ι) :
    radiusSq B = energy B - 2*mass B + (Fintype.card ι : ℝ)^2 := by
  simp only [radiusSq,energy,mass,sub_sq, mul_one, one_pow, sum_add_distrib,
    sum_sub_distrib, ← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring

def shell (ι : Type) [Fintype ι] (r : ℝ) : Set (Mat ι) :=
  {B | 0 ≤ B ∧ energy B = (Fintype.card ι : ℝ)^2 ∧ r ≤ radiusSq B}

omit [DecidableEq ι] in
theorem shell_compact (r : ℝ) : IsCompact (shell ι r) := by
  have closed : IsClosed (shell ι r) := by
    exact isClosed_Ici.inter ((isClosed_eq
      (show Continuous (energy (ι := ι)) by unfold energy; fun_prop) continuous_const).inter
      (isClosed_le continuous_const (show Continuous (radiusSq (ι := ι)) by
        unfold radiusSq; fun_prop)))
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (0 : Mat ι)) (b := fun _ _ => (Fintype.card ι : ℝ))) closed
  intro B h
  refine ⟨h.1,fun i j => le_of_sq_le_sq ?_ (Nat.cast_nonneg _)⟩
  rw [← h.2.1]
  exact (single_le_sum (f := fun l => B i l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun u => ∑ l, B u l ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

def Optimal (B : Mat ι) (r : ℝ) : Prop := B ∈ shell ι r ∧
  ∀ C ∈ shell ι r, perm B ≤ perm C → mass C ≤ mass B

lemma optimal_columns {B : Mat ι} {r : ℝ} (h : Optimal B r) (hr : r < radiusSq B)
    (i a b : ι) : B i a = B i b := by
  by_contra ne
  have hab : a ≠ b := by rintro rfl; contradiction
  have hc : Continuous (fun s => radiusSq (smooth B a b s)) := by
    unfold radiusSq smooth mix
    fun_prop
  have e : r < radiusSq (smooth B a b 0) := by rwa [smooth_zero h.1.1]
  have hnear := (hc.continuousAt (x := 0)).eventually (lt_mem_nhds e)
  obtain ⟨s,hs,ht⟩ := (Filter.Eventually.and (hnear.filter_mono nhdsWithin_le_nhds)
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have hu := Set.Ioo_subset_Icc_self ht
  exact (smooth_mass B ne ht).not_ge (h.2 _ ⟨fun _ _ => sqrt_nonneg _,
    (smooth_energy _ _ _ hu).trans h.1.2.1,le_of_lt hs⟩ (smooth_perm h.1.1 hab hu))

def tr (B : Mat ι) : Mat ι := fun i j => B j i

lemma perm_tr (B : Mat ι) : perm (tr B) = perm B :=
  Matrix.permanent_transpose (Matrix.of B)

omit [DecidableEq ι] in
lemma shell_tr {B : Mat ι} {r : ℝ} (h : B ∈ shell ι r) : tr B ∈ shell ι r :=
  ⟨fun i j => h.1 j i, (sum_comm.trans h.2.1), h.2.2.trans_eq sum_comm⟩

theorem optimal_boundary {B : Mat ι} {r : ℝ} (h : Optimal B r) (hr : r < radiusSq B) :
    B = fun _ _ => 1 := by
  have ht : Optimal (tr B) r := by
    refine ⟨shell_tr h.1, fun C hC hp => ?_⟩
    rw [perm_tr] at hp
    exact le_trans (le_of_eq (show mass C = mass (tr C) from sum_comm))
      ((h.2 _ (shell_tr hC) (hp.trans_eq (perm_tr C).symm)).trans_eq sum_comm)
  have ht' : r < radiusSq (tr B) := hr.trans_eq sum_comm
  funext i j
  have e : ∀ u v, B u v = B i j := fun u v =>
    (optimal_columns h hr u v j).trans (optimal_columns ht ht' j u i)
  have he := h.1.2.1
  unfold energy at he
  rw [sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => congrArg (· ^ 2) (e u v)))] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at he
  have hp : (0:ℝ) < Fintype.card ι := by
    let : Nonempty ι := ⟨i⟩
    positivity
  have he' : B i j ^ 2 = 1 :=
    mul_left_cancel₀ (show (Fintype.card ι : ℝ)*Fintype.card ι ≠ 0 by positivity)
      (by rw [he]; ring)
  nlinarith [show 0 ≤ B i j from h.1.1 i j]

/-- Item B. The second extremum selects the closest maximizer. -/
theorem shell_max {r : ℝ} {B : Mat ι} (hB : B ∈ shell ι r) :
    ∃ C ∈ shell ι r, IsMaxOn perm (shell ι r) C ∧
      (radiusSq C = r ∨ C = fun _ _ => 1) := by
  have hc := shell_compact (ι := ι) r
  have hp : Continuous (perm (ι := ι)) := by unfold perm term; fun_prop
  obtain ⟨M,hM,hm⟩ := hc.exists_isMaxOn ⟨B,hB⟩ hp.continuousOn
  have hc' := hc.inter_right (isClosed_le (continuous_const (y := perm M)) hp)
  obtain ⟨C,⟨hC,h⟩,hmass⟩ := hc'.exists_isMaxOn ⟨M,hM,le_rfl⟩
    (show Continuous (mass (ι := ι)) by unfold mass; fun_prop).continuousOn
  change perm M ≤ perm C at h
  refine ⟨C,hC,fun X hX => (hm hX).trans h,?_⟩
  rcases hC.2.2.eq_or_lt with he|hl
  · exact Or.inl he.symm
  exact Or.inr (optimal_boundary ⟨hC,fun X hX hx => hmass ⟨hX,h.trans hx⟩⟩ hl)

theorem global_max {B : Mat ι} (hb : 0 ≤ B) (he : energy B = (Fintype.card ι : ℝ)^2) :
    phi B ≤ 1 := by
  have hB : B ∈ shell ι (-1) := ⟨hb,he,le_trans (by norm_num : (-1:ℝ) ≤ 0)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)⟩
  obtain ⟨C,_,hm,h⟩ := shell_max hB
  have e := hm hB
  have hn : 0 ≤ radiusSq C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [h.resolve_left (by linarith)] at e
  unfold phi
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [perm,term,Fintype.card_perm] using e

/-- Reduction to the inner sphere for every positive squared radius. -/
theorem outside_bound {r c : ℝ} (hr : 0 < r)
    (local_bound : ∀ C ∈ shell ι r, radiusSq C = r → phi C ≤ c)
    {B : Mat ι} (hB : B ∈ shell ι r) : phi B ≤ c := by
  obtain ⟨C,hC,hm,h⟩ := shell_max hB
  have e : radiusSq C = r := h.resolve_right (by
    intro he
    have hh := hC.2.2
    simp [he,radiusSq] at hh
    exact hr.not_ge hh)
  exact (div_le_div_of_nonneg_right (hm hB) (by positivity)).trans (local_bound C hC e)

open Prob.Finite

def score (B : Mat ι) (σ : Equiv.Perm ι) := ∑ i, B (σ i) i
def collision (B : Mat ι) (σ : Equiv.Perm ι) := ∑ i, B (σ i) i ^ 2
def rows (B : Mat ι) := ∑ i, (∑ j, B i j) ^ 2
def spread (B : Mat ι) := energy B - (rows B + rows (tr B)) / Fintype.card ι +
  (mass B / Fintype.card ι)^2

lemma avg_mul (c : ℝ) (f : Equiv.Perm ι → ℝ) :
    uExp (fun σ => c * f σ) = c * uExp f := by
  rw [uExp,uExp,← mul_sum,mul_div_assoc]

lemma resample (j : ι) (f : Equiv.Perm ι → ℝ) :
    uExp (fun σ => ∑ l, f (σ * Equiv.swap j l)) = Fintype.card ι * uExp f := by
  rw [Prob.Finite.exp_sum]
  have e (l : ι) : uExp (fun σ => f (σ * Equiv.swap j l)) = uExp f := by
    unfold uExp
    exact congrArg (· / (Fintype.card (Equiv.Perm ι) : ℝ))
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap j l)) f)
  simp [e]

lemma marginal (j : ι) (f : ι → ℝ) :
    uExp (fun σ : Equiv.Perm ι => f (σ j)) = (∑ i, f i) / Fintype.card ι := by
  let : Nonempty ι := ⟨j⟩
  have h := resample j (fun σ => f (σ j))
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left] at h
  have e (σ : Equiv.Perm ι) : ∑ l, f (σ l) = ∑ l, f l := Equiv.sum_comp σ f
  simp_rw [e,constant] at h
  exact (eq_div_iff (by positivity : (Fintype.card ι : ℝ) ≠ 0)).mpr (by rw [mul_comm,h])

theorem score_mean (B : Mat ι) : uExp (score B) = mass B / Fintype.card ι := by
  unfold score mass
  rw [Prob.Finite.exp_sum,sum_comm (f := B),sum_div]
  exact sum_congr rfl fun i _ => marginal i (fun j => B j i)

theorem collision_mean (B : Mat ι) : uExp (collision B) = energy B / Fintype.card ι := by
  unfold collision energy
  rw [Prob.Finite.exp_sum,sum_comm (f := fun i j => B i j ^ 2),sum_div]
  exact sum_congr rfl fun i _ => marginal i (fun j => B j i ^ 2)

lemma joint (i j : ι) (f g : ι → ℝ) (hij : i ≠ j) :
    ((Fintype.card ι:ℝ)-1) * uExp (fun σ : Equiv.Perm ι => f (σ i)*g (σ j)) =
      ((∑ r, f r)*(∑ r, g r) - ∑ r, f r * g r) / Fintype.card ι := by
  have e (σ : Equiv.Perm ι) :
      (∑ l, f ((σ * Equiv.swap j l) i)*g ((σ * Equiv.swap j l) j)) =
      (∑ r, g r)*f (σ i) - f (σ i)*g (σ i) + f (σ j)*g (σ i) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have he : ∑ l ∈ univ.erase i, f ((σ * Equiv.swap j l) i)*g ((σ * Equiv.swap j l) j) =
        ∑ l ∈ univ.erase i, f (σ i)*g (σ l) := by
      apply sum_congr rfl
      intro l hl
      simp [Equiv.swap_apply_of_ne_of_ne hij (mem_erase.mp hl).1.symm]
    rw [he,← mul_sum,sum_erase_eq_sub (mem_univ i)]
    simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    rw [Equiv.sum_comp σ g]
    ring
  have h := resample j (fun σ => f (σ i)*g (σ j))
  have sw : uExp (fun σ : Equiv.Perm ι => f (σ j)*g (σ i)) =
      uExp (fun σ : Equiv.Perm ι => f (σ i)*g (σ j)) := by
    unfold uExp
    congr 1
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))
      (fun σ : Equiv.Perm ι => f (σ i)*g (σ j))
  have sub (a b : Equiv.Perm ι → ℝ) : uExp (fun σ => a σ - b σ) = uExp a - uExp b := by
    rw [uExp,uExp,uExp,sum_sub_distrib,sub_div]
  have add (a b : Equiv.Perm ι → ℝ) : uExp (fun σ => a σ + b σ) = uExp a + uExp b := by
    rw [uExp,uExp,uExp,sum_add_distrib,add_div]
  simp_rw [e] at h
  rw [add,sub,avg_mul,sw,marginal i f,marginal i (fun r => f r*g r)] at h
  rw [sub_mul,one_mul,← h]
  ring

lemma full_joint (B : Mat ι) (i j : ι) :
    ((Fintype.card ι:ℝ)-1) * uExp (fun σ : Equiv.Perm ι => B (σ i) i * B (σ j) j) =
      ((∑ r, B r i)*(∑ r, B r j) - ∑ r, B r i * B r j) / Fintype.card ι +
      if i = j then (∑ r, B r i ^ 2) - (∑ r, B r i)^2 / Fintype.card ι else 0 := by
  split
  · subst j
    let : Nonempty ι := ⟨i⟩
    rw [marginal i (fun r => B r i * B r i)]
    simp_rw [← sq]
    field_simp
    ring
  · rename_i ne
    rw [add_zero]
    exact joint i j (fun r => B r i) (fun r => B r j) ne

theorem score_second (B : Mat ι) :
    ((Fintype.card ι:ℝ)-1) * uExp (fun σ => score B σ ^ 2) =
      (mass B ^ 2 - rows B) / Fintype.card ι + (energy B - rows (tr B) / Fintype.card ι) := by
  have e (σ) : score B σ ^ 2 = ∑ i, ∑ j, B (σ i) i * B (σ j) j := by
    simp [score,sq,mul_sum,sum_mul]
    exact sum_comm
  have u : (∑ i, ∑ j, (∑ r, B r i)*(∑ r, B r j)) = mass B ^ 2 := by
    simp only [← mul_sum,← sum_mul]
    rw [mass,sum_comm (f := B),sq]
  have v : (∑ i, ∑ j, ∑ r, B r i * B r j) = rows B := by
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun j r => B r _ * B r j)]
    rw [sum_comm]
    simp only [← mul_sum,← sum_mul,rows,sq]
  simp_rw [e,Prob.Finite.exp_sum,mul_sum,full_joint,sum_add_distrib,← sum_div]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_sub_distrib,← sum_div,u,v]
  rw [energy,sum_comm (f := fun i j => B i j ^ 2)]
  rfl

theorem variance_exact (B : Mat ι) (hk : 2 ≤ Fintype.card ι) :
    uVar (score B) = spread B / (Fintype.card ι - (1:ℝ)) := by
  have h : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [variance,score_mean,eq_div_iff (by linarith),mul_comm,mul_sub,score_second,spread]
  field_simp
  ring

omit [DecidableEq ι] in
lemma spread_bound (B : Mat ι) : spread B ≤ energy B := by
  let k := (Fintype.card ι : ℝ)
  have h : mass B ^ 2 ≤ k * rows B := by
    simpa [k,mass,rows] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ∑ j, B i j)
  have hn : 0 ≤ rows (tr B) := sum_nonneg fun _ _ => sq_nonneg _
  unfold spread
  change energy B - (rows B + rows (tr B)) / k + (mass B / k)^2 ≤ _
  rcases (show 0 ≤ k from Nat.cast_nonneg _).eq_or_lt with e|e
  · simp [← e]
  field_simp
  nlinarith

def quadratic (B : Mat ι) :=
  2*energy B - (Fintype.card ι : ℝ)/(Fintype.card ι-1)*spread B

omit [DecidableEq ι] in
theorem hessian_bound (B : Mat ι) (hk : 3 ≤ Fintype.card ι) :
    ((Fintype.card ι:ℝ)-2)/(Fintype.card ι-1)*energy B ≤ quadratic B := by
  have h : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hp : 0 < (Fintype.card ι:ℝ)-1 := by linarith
  unfold quadratic
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (spread_bound B) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

omit [DecidableEq ι] in
theorem hessian_strict (B : Mat ι) (hk : 3 ≤ Fintype.card ι) (hn : B ≠ 0) :
    -quadratic B < 0 := by
  have h : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  have he : 0 < energy B := sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩⟩
  exact neg_neg_of_pos ((mul_pos (div_pos (by linarith) (by linarith)) he).trans_le
    (hessian_bound B hk))

omit [Fintype ι] [DecidableEq ι] in
lemma product_taylor (f : ι → ℝ) (s : Finset ι) (hs : ∑ i ∈ s, |f i| ≤ 1/2) :
    let t := ∑ i ∈ s, |f i|
    let y := (∏ i ∈ s, (1+f i)) - 1
    let l := ∑ i ∈ s, f i
    |y-l| ≤ t^2 ∧ |y-l-(l^2-∑ i ∈ s, f i^2)/2| ≤ t^3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    obtain ⟨h1,h2⟩ := ih (by linarith [abs_nonneg (f a)])
    simp only [sum_insert ha,prod_insert ha]
    let t := ∑ i ∈ s, |f i|
    let y := (∏ i ∈ s, (1+f i)) - 1
    let l := ∑ i ∈ s, f i
    let q := ∑ i ∈ s, f i^2
    have t0 : 0 ≤ t := sum_nonneg fun _ _ => abs_nonneg _
    have lt : |l| ≤ t := abs_sum_le_sum_abs ..
    have yt : |y| ≤ 2*t := by
      change |y-l| ≤ t^2 at h1
      have ht : t ≤ 1/2 := by linarith [abs_nonneg (f a)]
      nlinarith [abs_sub_abs_le_abs_sub y l]
    constructor
    · rw [show (1+f a)*(∏ i ∈ s, (1+f i))-1-(f a+∑ i ∈ s, f i) =
        (y-l)+f a*y by unfold y l; ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact (add_le_add h1 (mul_le_mul_of_nonneg_left yt (abs_nonneg _))).trans
        (by change t^2+|f a| *(2*t) ≤ (|f a|+t)^2; nlinarith [sq_nonneg |f a|])
    · rw [show (1+f a)*(∏ i ∈ s, (1+f i))-1-(f a+∑ i ∈ s, f i)-
        ((f a+∑ i ∈ s, f i)^2-(f a^2+∑ i ∈ s, f i^2))/2 =
        (y-l-(l^2-q)/2)+f a*(y-l) by unfold y l q; ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      apply (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))).trans
      change t^3+|f a| *t^2 ≤ (|f a|+t)^3
      nlinarith only [mul_nonneg (abs_nonneg (f a)) (sq_nonneg t),
        mul_nonneg (sq_nonneg |f a|) t0, pow_nonneg (abs_nonneg (f a)) 3]

lemma avg_abs {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {t : ℝ}
    (h : ∀ i, |f i| ≤ t) : |uExp f| ≤ t := by
  rw [abs_le]
  have a := mono (f := fun _ => -t) (g := f) (fun i => (abs_le.mp (h i)).1)
  have b := mono (f := f) (g := fun _ => t) (fun i => (abs_le.mp (h i)).2)
  rw [constant] at a b
  exact ⟨a,b⟩

def shift (B : Mat ι) : Mat ι := fun i j => 1+B i j

lemma phi_exp (B : Mat ι) : phi B = uExp (term B) := by
  rw [phi,uExp,Fintype.card_perm]
  rfl

theorem phi_taylor (B : Mat ι) {t : ℝ} (ht : t ≤ 1/2)
    (h : ∀ σ : Equiv.Perm ι, ∑ i, |B (σ i) i| ≤ t) :
    |uExp (score B)| ≤ t ∧ |phi (shift B)-1-uExp (score B)| ≤ t^2 ∧
    |phi (shift B)-1-uExp (score B)-
      (uExp (fun σ => score B σ ^ 2)-uExp (collision B))/2| ≤ t^3 := by
  have e (σ : Equiv.Perm ι) := product_taylor (fun i => B (σ i) i) univ ((h σ).trans ht)
  have sub (a b : Equiv.Perm ι → ℝ) : uExp (fun σ => a σ - b σ) = uExp a - uExp b := by
    rw [uExp,uExp,uExp,sum_sub_distrib,sub_div]
  have div (a : Equiv.Perm ι → ℝ) : uExp (fun σ => a σ / 2) = uExp a / 2 := by
    rw [uExp,uExp,← sum_div]; ring
  rw [phi_exp]
  have u : (1:ℝ) = uExp (fun _ : Equiv.Perm ι => (1:ℝ)) := (constant _).symm
  refine ⟨avg_abs (fun σ => (abs_sum_le_sum_abs ..).trans (h σ)),?_,?_⟩
  · rw [u,← sub,← sub]
    exact avg_abs fun σ => (e σ).1.trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => abs_nonneg _) (h σ) _)
  · rw [u,← sub,← sub,← sub,← div,← sub]
    exact avg_abs fun σ => (e σ).2.trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => abs_nonneg _) (h σ) _)

lemma log_taylor {p m q t : ℝ} (ht : t ≤ 1/4) (hm : |m| ≤ t)
    (h₁ : |p-1-m| ≤ t^2) (h₂ : |p-1-m-q| ≤ t^3) :
    0 < p ∧ |log p - m - (q-m^2/2)| ≤ 19*t^3 := by
  let y := p-1
  have h0 := (abs_nonneg m).trans hm
  have hy : |y| ≤ 2*t := by
    change |y-m| ≤ t^2 at h₁
    nlinarith [abs_sub_abs_le_abs_sub y m]
  have hy' : |y| ≤ 1/2 := by linarith
  have he := Real.abs_log_sub_add_sum_range_le (show |(-y)| < 1 by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ,abs_neg] at he
  have hb : |y|^3 / (1-|y|) ≤ 16*t^3 := by
    have hd : 0 < 1-|y| := by linarith
    calc
      _ ≤ (2*t)^3/(1/2) := by gcongr; linarith
      _ = _ := by ring
  have hsq : |y^2-m^2| ≤ 3*t^3 := by
    rw [sq_sub_sq,abs_mul,mul_comm |y+m|]
    calc
      _ ≤ t^2*(3*t) := mul_le_mul h₁ ((abs_add_le ..).trans (by linarith))
        (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hp : 1 + y = p := by unfold y; ring
  rw [hp] at he
  refine ⟨by linarith [(abs_le.mp hy').1],?_⟩
  change |y-m-q| ≤ t^3 at h₂
  rw [abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp (he.trans hb)
  obtain ⟨a,b⟩ := abs_le.mp h₂
  obtain ⟨c,d⟩ := abs_le.mp hsq
  constructor <;> linarith [pow_nonneg h0 3]

omit [DecidableEq ι] in
lemma entry_bound (B : Mat ι) (i j : ι) : |B i j| ≤ √(energy B) := by
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  exact (single_le_sum (f := fun l => B i l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun u => ∑ l, B u l ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem local_expansion (B : Mat ι) (hk : 2 ≤ Fintype.card ι)
    (ht : Fintype.card ι * √(energy B) ≤ 1/4) :
    0 < phi (shift B) ∧
    |log (phi (shift B)) - mass B / Fintype.card ι -
      (spread B / (Fintype.card ι - (1:ℝ)) - energy B / Fintype.card ι)/2| ≤
        19 * (Fintype.card ι * √(energy B)) ^ 3 := by
  have h (σ : Equiv.Perm ι) : ∑ i, |B (σ i) i| ≤ Fintype.card ι * √(energy B) := by
    simpa using sum_le_card_nsmul univ (fun i => |B (σ i) i|) (√(energy B))
      (fun i _ => entry_bound B _ _)
  obtain ⟨h₁,h₂,h₃⟩ := phi_taylor B (ht.trans (by norm_num)) h
  have hl := log_taylor ht h₁ h₂ h₃
  rw [← score_mean,← variance_exact B hk,variance,← collision_mean]
  convert hl using 5
  ring

theorem sphere_local {B : Mat ι} (hk : 152 ≤ Fintype.card ι)
    (he : energy (shift B) = (Fintype.card ι : ℝ)^2)
    (hr : √(energy B) ≤ 1/(Fintype.card ι : ℝ)^5) :
    phi (shift B) ≤ exp (-(energy B)/(8*Fintype.card ι)) := by
  let k := (Fintype.card ι : ℝ)
  have h : 152 ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by linarith
  have en : 0 ≤ energy B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hn : radiusSq (shift B) = energy B := by simp [radiusSq,shift,energy]
  have hm : mass (shift B) = k^2 + mass B := by
    simp [mass,shift,sum_add_distrib,k,sq]
  have mb : mass B = -(energy B)/2 := by
    rw [radius_identity,he,hm] at hn
    change _ = k^2 at he
    unfold k at hn
    linarith
  have he₁ : k * √(energy B) ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left hr kp.le).trans
    change k * (1/k^5) ≤ _
    field_simp
    nlinarith [show 152^4 ≤ k^4 by gcongr]
  obtain ⟨hp,hp'⟩ := local_expansion B (by omega) he₁
  have hrem : 19 * (k * √(energy B))^3 ≤ energy B / (8*k) := by
    rw [mul_pow,pow_succ (√(energy B)),sq_sqrt en]
    calc
      _ ≤ 19*(k^3*(energy B*(1/k^5))) := by gcongr
      _ = energy B / (k* k) * 19 := by field_simp
      _ ≤ _ := by field_simp; nlinarith
  have hu := (abs_le.mp hp').2.trans hrem
  rw [mb] at hu
  have hb : spread B / (k-1) ≤ 3 * energy B / (2*k) := by
    have h1 : 0 < k-1 := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (spread_bound B) kp.le]
  rw [← log_le_iff_le_exp hp]
  change log _ ≤ -(energy B)/(8*k)
  change log _ - -(energy B)/2/k - (spread B/(k-1)-energy B/k)/2 ≤ energy B/(8*k) at hu
  have hk1 : 0 < k-1 := by linarith
  field_simp at hu hb ⊢
  apply le_of_mul_le_mul_right _ hk1
  linarith only [hu,hb]

theorem positive_gap {B : Mat ι} (hk : 152 ≤ Fintype.card ι) (hn : 0 ≤ B)
    (he : energy B = (Fintype.card ι : ℝ)^2) :
    phi B ≤ exp (-min (radiusSq B) ((1/(Fintype.card ι : ℝ)^5)^2) / (8*Fintype.card ι)) := by
  let r := ((1/(Fintype.card ι : ℝ)^5)^2)
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have loc (C : Mat ι) (hc : energy C = (Fintype.card ι : ℝ)^2) (h : radiusSq C ≤ r) :
      phi C ≤ exp (-(radiusSq C)/(8*Fintype.card ι)) := by
    let U : Mat ι := fun i j => C i j - 1
    have e : shift U = C := by ext; simp [shift,U]
    have h' : energy U = radiusSq C := rfl
    have a := sphere_local (B := U) hk (by rwa [e])
      (by rw [h']; exact (sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity)))
    rwa [h',e] at a
  rcases le_total (radiusSq B) r with h|h
  · rw [min_eq_left h]
    exact loc B he h
  · rw [min_eq_right h]
    exact outside_bound (r := r) (by unfold r; positivity) (fun C hc h' => by
      simpa only [h'] using loc C hc.2.1 h'.le) ⟨hn,he,h⟩

def absolute (B : Mat ι) : Mat ι := fun i j => |B i j|

lemma abs_perm (B : Mat ι) : |phi B| ≤ phi (absolute B) := by
  rw [phi,phi,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι).factorial)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  simp [perm,term,absolute,Finset.abs_prod]

theorem absolute_gap {B : Mat ι} (hk : 152 ≤ Fintype.card ι)
    (he : energy B = (Fintype.card ι : ℝ)^2) :
    |phi B| ≤ exp (-min (radiusSq (absolute B)) ((1/(Fintype.card ι : ℝ)^5)^2) /
      (8*Fintype.card ι)) :=
  (abs_perm B).trans (positive_gap hk (fun _ _ => abs_nonneg _) (by simpa [energy,absolute] using he))

lemma swap_negative {B : Mat ι} {i j : ι} (ne : i ≠ j) (σ : Equiv.Perm ι)
    (h : (B (σ i) i*B (σ j) j)*(B (σ j) i*B (σ i) j) < 0) :
    term B σ * term B (σ * Equiv.swap i j) ≤ 0 := by
  have e : (∏ l ∈ (univ.erase i).erase j, B ((σ * Equiv.swap i j) l) l) =
      ∏ l ∈ (univ.erase i).erase j, B (σ l) l := by
    refine prod_congr rfl fun l hl => ?_
    simp [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hl).2).1
      (mem_erase.mp hl).1]
  unfold term
  rw [factor_two _ ne,factor_two (fun l => B ((σ * Equiv.swap i j) l) l) ne,e]
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h.le

lemma conflict_gap {B : Mat ι} {i j u v : ι} (ne : i ≠ j) (uv : u ≠ v)
    (h : (B u i*B v j)*(B v i*B u j) < 0)
    (hb : ∀ σ, 1/2 ≤ |term B σ|) (hk : 2 ≤ Fintype.card ι) :
    |phi B| ≤ phi (absolute B) - 1 / (2 * Fintype.card ι * ((Fintype.card ι:ℝ)-1)) := by
  let k := (Fintype.card ι:ℝ)
  have h2 : 2 ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by linarith
  have kp' : 0 < k-1 := by linarith
  let f := fun r => if r = u then (1:ℝ) else 0
  let g := fun r => if r = v then (1:ℝ) else 0
  have hj := joint i j f g ne
  have zero : ∑ r, f r*g r = 0 := by simp [f,g,uv.symm]
  rw [zero,show ∑ r, f r = 1 by simp [f],show ∑ r, g r = 1 by simp [g]] at hj
  let a := if 0 ≤ phi B then (1:ℝ) else -1
  let loss (σ : Equiv.Perm ι) := |term B σ| - a*term B σ
  have pos (σ) : 0 ≤ loss σ := by
    unfold loss a
    split <;> linarith [le_abs_self (term B σ),neg_le_abs (term B σ)]
  have point (σ : Equiv.Perm ι) : f (σ i)*g (σ j) ≤ loss σ + loss (σ * Equiv.swap i j) := by
    by_cases hi : σ i = u
    · by_cases hj' : σ j = v
      · have e := swap_negative (B := B) ne σ (by rwa [hi,hj'])
        simp only [f,g,hi,hj',ite_true,one_mul]
        have hn := hb σ
        have hn' := hb (σ * Equiv.swap i j)
        unfold loss a
        rcases mul_nonpos_iff.mp e with ⟨hx,hy⟩|⟨hx,hy⟩
        · simp only [abs_of_nonneg hx,abs_of_nonpos hy] at hn hn' ⊢
          split <;> linarith
        · simp only [abs_of_nonpos hx,abs_of_nonneg hy] at hn hn' ⊢
          split <;> linarith
      · simp [g,hj',add_nonneg (pos σ) (pos _)]
    · simp [f,hi,add_nonneg (pos σ) (pos _)]
  have he : uExp (fun σ => loss σ + loss (σ * Equiv.swap i j)) = 2*uExp loss := by
    have ee : (∑ σ, loss (σ * Equiv.swap i j)) = ∑ σ, loss σ :=
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) loss
    rw [uExp,uExp,sum_add_distrib,ee,two_mul,add_div]
  have hh := (mono point).trans_eq he
  have el : uExp loss = phi (absolute B) - |phi B| := by
    have ea : |phi B| = a*phi B := by
      unfold a
      split
      · rename_i h'; rw [abs_of_nonneg h',one_mul]
      · rename_i h'; rw [abs_of_neg (lt_of_not_ge h'),neg_one_mul]
    rw [ea,phi_exp,phi_exp,← avg_mul]
    simp only [uExp,loss,sum_sub_distrib,sub_div,term,Finset.abs_prod,absolute]
  rw [el] at hh
  change (k-1)*_ = _ / k at hj
  change |phi B| ≤ phi (absolute B) - 1/(2*k*(k-1))
  field_simp at hj ⊢
  nlinarith only [hj,mul_le_mul_of_nonneg_left hh (mul_pos kp kp').le]

def polarity (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

lemma polarity_abs (x : ℝ) : |polarity x| = 1 := by unfold polarity; split <;> simp
lemma polarity_eq (x : ℝ) : polarity x * x = |x| := by
  unfold polarity
  split
  · rename_i h; rw [one_mul,abs_of_nonneg h]
  · rename_i h; rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

lemma coherent {x y z w : ℝ} (h : 0 ≤ (x*y)*(z*w)) (hy : y ≠ 0)
    (hz : z ≠ 0) (hw : w ≠ 0) : polarity w * (polarity z * polarity y) * x = |x| := by
  apply mul_right_cancel₀ (show |y| *|z| *|w| ≠ 0 by positivity)
  conv_rhs =>
    rw [← mul_assoc,← mul_assoc,← abs_mul,← abs_mul,← abs_mul,
      abs_of_nonneg (by rw [mul_assoc (x*y)]; exact h)]
  rw [← polarity_eq y,← polarity_eq z,← polarity_eq w]
  have sqp (a : ℝ) : polarity a ^ 2 = 1 := by unfold polarity; split <;> norm_num
  ring_nf
  simp [sqp]

def distanceSq (B : Mat ι) (s t : ι → ℝ) := ∑ i, ∑ j, (B i j - s i * t j)^2

/-- Any lower bound r on squared distance to all row and column sign matrices suffices. -/
theorem real_gap {B : Mat ι} (hk : 152 ≤ Fintype.card ι)
    (he : energy B = (Fintype.card ι : ℝ)^2) (r : ℝ)
    (hd : ∀ s t : ι → ℝ, (∀ i, |s i| = 1) → (∀ i, |t i| = 1) → r ≤ distanceSq B s t) :
    |phi B| ≤ exp (-min r ((1/(Fintype.card ι : ℝ)^5)^2) / (8*Fintype.card ι)) := by
  let k := (Fintype.card ι:ℝ)
  have h : 152 ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by linarith
  have kp' : 0 < k-1 := by linarith
  let δ := 1/k^5
  have d0 : 0 < δ := by unfold δ; positivity
  have dk : k*δ ≤ 1/2 := by
    unfold δ
    field_simp
    linarith [show 152^4 ≤ k^4 by gcongr]
  have d1 : δ < 1 := by nlinarith
  have aux (l : min r (δ^2) ≤ min (radiusSq (absolute B)) (δ^2)) :
      |phi B| ≤ exp (-min r (δ^2)/(8*k)) := by
    apply (absolute_gap hk he).trans
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg l) (by positivity))
  by_cases far : δ^2 ≤ radiusSq (absolute B)
  · exact aux (by rw [min_eq_right far]; exact min_le_right ..)
  have low (i j : ι) : 1-δ ≤ |B i j| := by
    have e := entry_bound (fun i j => |B i j|-1) i j
    change |(|B i j|-1)| ≤ √(radiusSq (absolute B)) at e
    have e' := (sqrt_le_sqrt (le_of_not_ge far)).trans_eq (Real.sqrt_sq d0.le)
    linarith [(abs_le.mp (e.trans e')).1]
  have nz (i j) : B i j ≠ 0 := abs_pos.mp (by linarith [low i j])
  by_cases bad : ∃ i j u v, (B u i*B v j)*(B v i*B u j) < 0
  · obtain ⟨i,j,u,v,hn⟩ := bad
    have ne : i ≠ j := by rintro rfl; nlinarith [sq_nonneg (B u i*B v i)]
    have uv : u ≠ v := by rintro rfl; nlinarith [sq_nonneg (B u i*B u j)]
    have hb (σ) : 1/2 ≤ |term B σ| := by
      rw [term,Finset.abs_prod]
      apply le_trans _ (prod_le_prod₀ (s := univ) (f := fun _ => 1-δ)
        (fun _ _ => by linarith) (fun j _ => low (σ j) j))
      rw [prod_const,card_univ,sub_eq_add_neg]
      apply le_trans _ (one_add_mul_le_pow (by linarith) _)
      change 1/2 ≤ 1+k*(-δ)
      linarith
    have hm := global_max (B := absolute B) (fun _ _ => abs_nonneg _)
      (by simpa [energy,absolute] using he)
    apply (conflict_gap ne uv hn hb (by omega)).trans
    apply le_trans _ (Real.add_one_le_exp _)
    have kl : δ^2*(k-1) ≤ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right dk d0.le]
    change phi _ - 1/(2*k*(k-1)) ≤ -min r (δ^2)/(8*k)+1
    have e : min r (δ^2)/(8*k) ≤ 1/(2*k*(k-1)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right r (δ^2)) kp'.le]
    rw [neg_div]
    linarith
  push Not at bad
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  let s := fun i => polarity (B i a)
  let t := fun j => polarity (B a j) * polarity (B a a)
  have hs (i) : |s i| = 1 := polarity_abs _
  have ht (j) : |t j| = 1 := by simp [t,abs_mul,polarity_abs]
  have eq : distanceSq B s t = radiusSq (absolute B) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hprod : s i * t j * B i j = |B i j| :=
      coherent (bad j a i a) (nz _ _) (nz _ _) (nz _ _)
    have hsq : (s i*t j)^2 = 1 := by rw [← sq_abs,abs_mul,hs,ht]; norm_num
    unfold absolute
    nlinarith [sq_abs (B i j)]
  exact aux (min_le_min ((hd s t hs ht).trans_eq eq) le_rfl)

def SignMatrix (B : Mat ι) : Prop := ∃ s t : ι → ℝ,
  (∀ i, |s i| = 1) ∧ (∀ i, |t i| = 1) ∧ B = fun i j => s i*t j

def bit (b : Bool) : ℝ := if b then 1 else -1

lemma bit_abs (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]
lemma bit_of_abs (x : ℝ) (h : |x| = 1) : bit (decide (0 ≤ x)) = x := by
  rcases le_total 0 x with g|g
  · rw [abs_of_nonneg g] at h
    rw [h]; norm_num [bit]
  · rw [abs_of_nonpos g] at h
    rw [show x = -1 by linarith]; norm_num [bit]

def signsAt (a : ι) (x : ({i // i ≠ a} → Bool) × (ι → Bool)) :
    {B : Mat ι // SignMatrix B} :=
  let s := fun i => if h : i = a then 1 else bit (x.1 ⟨i,h⟩)
  let t := fun j => bit (x.2 j)
  ⟨fun i j => s i*t j,s,t,fun i => by unfold s; split <;> simp [bit_abs],fun _ => bit_abs _,rfl⟩

theorem sign_count (a : ι) :
    Nat.card {B : Mat ι // SignMatrix B} = 2^(2*Fintype.card ι-1) := by
  have inj : Function.Injective bit := by
    intro x y
    cases x <;> cases y <;> norm_num [bit]
  have h : Function.Bijective (signsAt a) := by
    constructor
    · rintro ⟨f,g⟩ ⟨u,v⟩ e
      have he := congrArg Subtype.val e
      have eg : g = v := by
        funext j
        apply inj
        simpa [signsAt] using congrFun (congrFun he a) j
      subst v
      congr 1
      funext i
      apply inj
      apply mul_right_cancel₀ (show bit (g a) ≠ 0 by cases h' : g a <;> norm_num [bit])
      simpa [signsAt,i.property] using congrFun (congrFun he i.val) a
    · rintro ⟨_,s,t,hs,ht,rfl⟩
      refine ⟨(fun i => decide (0 ≤ s i.val*s a),fun j => decide (0 ≤ s a*t j)),?_⟩
      apply Subtype.ext
      funext i j
      simp only [signsAt,bit_of_abs _ (show |s a*t j| = 1 by rw [abs_mul,hs,ht,one_mul])]
      split
      · rename_i hi
        rw [hi,one_mul]
      · rw [bit_of_abs _ (by rw [abs_mul,hs,hs,one_mul])]
        have e : s a ^ 2 = 1 := by rw [← sq_abs,hs,one_pow]
        linear_combination s i*t j * e
  rw [← Nat.card_congr (Equiv.ofBijective _ h),Nat.card_prod,Nat.card_fun,Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_bool,← pow_add,Fintype.card_subtype_compl (fun i => i = a)]
  have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨a⟩)
  simp only [Fintype.card_unique]
  congr 1
  omega

lemma scale_phi (B : Mat ι) (a : ℝ) :
    phi (fun i j => a * B i j) = a ^ Fintype.card ι * phi B := by
  simp only [phi,perm,term,prod_mul_distrib,prod_const,card_univ,← mul_sum,mul_div_assoc]

theorem global_scaled (B : Mat ι) (hc : 0 < Fintype.card ι) :
    |phi B| ≤ (√(energy B)/Fintype.card ι)^(Fintype.card ι) := by
  have hk : (0:ℝ) < Fintype.card ι := by exact_mod_cast hc
  have hn : 0 ≤ energy B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h|h
  · have hz : B = fun _ _ => 0 := by
      ext i j
      exact abs_nonpos_iff.mp ((entry_bound B i j).trans_eq (by rw [← h,sqrt_zero]))
    let : Nonempty ι := Fintype.card_pos_iff.mp hc
    rw [← h,hz]
    simp [phi,perm,term,hc.ne']
  let a := (Fintype.card ι : ℝ) / √(energy B)
  have ap : 0 < a := by unfold a; positivity
  have e : energy (fun i j => a*absolute B i j) = (Fintype.card ι : ℝ)^2 := by
    simp only [energy,mul_pow,absolute,sq_abs,← mul_sum]
    change a^2 * energy B = _
    unfold a
    rw [div_pow,sq_sqrt hn]
    field_simp
  have g := global_max (fun i j => mul_nonneg ap.le (abs_nonneg _)) e
  rw [scale_phi] at g
  apply (abs_perm B).trans
  rw [← inv_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact g

theorem minor_bound (B : Mat ι) (K : Finset ι) (hK : 0 < K.card)
    (hd : Fintype.card ι ≤ K.card + 2) (he : energy B = (Fintype.card ι:ℝ)^2) :
    |Gauss.Moments.phi K (fun p => B p.1 p.2)| ≤ exp 2 := by
  let U : Mat K := fun i j => B i.val j.val
  have e : energy U ≤ energy B := by
    unfold energy U
    rw [sum_congr rfl (fun i _ => Finset.sum_coe_sort K (fun j => B i.val j ^ 2))]
    rw [Finset.sum_coe_sort K (fun i => ∑ j ∈ K, B i j^2)]
    exact (sum_le_sum (fun i _ => sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (B i j)))).trans
      (sum_le_univ_sum_of_nonneg (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  have ep : (0:ℝ) < K.card := by exact_mod_cast hK
  have hp : (Fintype.card ι:ℝ) ≤ K.card + 2 := by exact_mod_cast hd
  have hb := global_scaled U (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe] at hb
  change |perm U / (K.card.factorial : ℝ)| ≤ _
  unfold phi at hb
  rw [Fintype.card_coe] at hb
  apply hb.trans
  have u : √(energy U) ≤ Fintype.card ι :=
    (sqrt_le_sqrt (e.trans_eq he)).trans_eq (Real.sqrt_sq (by positivity))
  have hu : √(energy U)/K.card ≤ exp (2/(K.card:ℝ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  apply (pow_le_pow_left₀ (by positivity) hu _).trans_eq
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

def tilted (B : Mat ι) (z : ℝ) (f : Equiv.Perm ι → ℝ) :=
  uExp fun σ => exp (z*f σ)*term B σ

omit [DecidableEq ι] in
lemma term_close {B : Mat ι} (σ : Equiv.Perm ι)
    (hs : (Fintype.card ι:ℝ)*√(radiusSq B) ≤ 1/2) :
    |term B σ - 1| ≤ 2*((Fintype.card ι:ℝ)*√(radiusSq B)) := by
  let t := (Fintype.card ι:ℝ)*√(radiusSq B)
  let f := fun i => B (σ i) i - 1
  have h : ∑ i, |f i| ≤ t := by
    have g (i : ι) : |f i| ≤ √(radiusSq B) :=
      entry_bound (fun i j => B i j - 1) (σ i) i
    simpa only [card_univ,nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun i => |f i|) (√(radiusSq B)) (fun i _ => g i)
  have l := (product_taylor f univ (h.trans hs)).1
  have e (i) : 1+f i = B (σ i) i := by unfold f; ring
  simp_rw [e] at l
  have hu := abs_sub_abs_le_abs_sub (term B σ-1) (∑ i, f i)
  change |term B σ-1-∑ i, f i| ≤ _ at l
  have hn : 0 ≤ ∑ i, |f i| := sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [abs_sum_le_sum_abs f univ,h.trans hs]

lemma tilt_first {B : Mat ι} (hb : 0 ≤ B)
    (hs : (Fintype.card ι:ℝ)*√(radiusSq B) ≤ 1/2)
    {z : ℝ} (hz : |z| ≤ 1) {f : Equiv.Perm ι → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hm : uExp f = 0) :
    tilted B z f ≤ (1+z^2)*phi B + |z| * (2*((Fintype.card ι:ℝ)*√(radiusSq B))) := by
  let c := |z| * (2*((Fintype.card ι:ℝ)*√(radiusSq B)))
  have pt (σ) : exp (z*f σ)*term B σ ≤
      (1+z^2)*term B σ + z*f σ + c := by
    have h : |z*f σ| ≤ |z| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf σ)
    have g := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hz))).2
    have l : (z*f σ)^2 ≤ z^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have a : 0 ≤ term B σ := prod_nonneg fun _ _ => hb _ _
    have b : |z*f σ*(term B σ - 1)| ≤ c := by
      rw [abs_mul]
      exact mul_le_mul h (term_close σ hs) (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_le.mp b).2,mul_le_mul_of_nonneg_right (g.trans l) a]
  apply (mono pt).trans_eq
  rw [phi_exp]
  have e (a : Equiv.Perm ι → ℝ) : uExp (fun σ => a σ+c) = uExp a+c := by
    conv_rhs => rhs; rw [← constant (Ω := Equiv.Perm ι) c]
    simp only [uExp,sum_add_distrib,add_div]
  rw [e,linear,hm,mul_zero,add_zero]

lemma small_gap {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp x)
    (show 0 ≤ 1-x/2 by linarith)]

theorem tilt_bound {B : Mat ι} (hk : 152 ≤ Fintype.card ι) (hb : 0 ≤ B)
    (he : energy B = (Fintype.card ι:ℝ)^2) {z : ℝ}
    (hz : |z| ≤ 1/(8*(Fintype.card ι:ℝ)^11))
    {f : Equiv.Perm ι → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (hm : uExp f = 0) :
    tilted B z f ≤ exp (17*(Fintype.card ι:ℝ)^3*z^2) := by
  let k := (Fintype.card ι:ℝ)
  have h : 152 ≤ k := by unfold k; exact_mod_cast hk
  have hp : 0 < k := by linarith
  have h1 : 1 ≤ k := by linarith
  have hz' : |z| ≤ 1 := by
    apply hz.trans
    change 1/(8*k^11) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ h1 (n := 11)]
  have g := positive_gap hk hb he
  let r := (1/k^5)^2
  have rn : 0 ≤ radiusSq B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases le_total r (radiusSq B) with hh|hh
  · rw [min_eq_right hh] at g
    have t (σ) : exp (z*f σ)*term B σ ≤ exp |z| * term B σ := by
      apply mul_le_mul_of_nonneg_right _ (show 0 ≤ term B σ from prod_nonneg fun _ _ => hb _ _)
      apply exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf σ))
    apply (mono t).trans
    rw [avg_mul,← phi_exp]
    apply (mul_le_mul_of_nonneg_left g (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    have e : -r/(8*k) = -(1/(8*k^11)) := by unfold r; field_simp
    change |z| + -r/(8*k) ≤ 17*k^3*z^2
    rw [e]
    exact le_trans (by linarith : |z| + -(1/(8*k^11)) ≤ 0) (by positivity)
  rw [min_eq_left hh,neg_div] at g
  have sm : k*√(radiusSq B) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq
      (show 0 ≤ 1/k^5 by positivity))) hp.le).trans
    field_simp
    linarith [show 152^4 ≤ k^4 by gcongr]
  have sg : radiusSq B/(8*k) ≤ 1 := by
    have r' : r ≤ 1 := pow_le_one₀ (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h1) |>.trans (by norm_num))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hφ := g.trans (small_gap (by positivity) sg)
  apply (tilt_first hb sm hz' hf hm).trans
  apply le_trans _ (add_one_le_exp _)
  have e : |z| * (2*(k*√(radiusSq B))) ≤ radiusSq B/(8*k)/2 + 16*k^3*z^2 := by
    field_simp
    have u := sq_nonneg (√(radiusSq B) - 16*k^2*|z|)
    rw [sub_sq,sq_sqrt rn,mul_pow,sq_abs] at u
    linarith
  have a := global_max hb he
  change phi B ≤ 1-radiusSq B/(8*k)/2 at hφ
  change (1+z^2)*phi B + |z| * (2*(k*√(radiusSq B))) ≤ 17*k^3*z^2+1
  linarith [mul_le_mul_of_nonneg_left a (sq_nonneg z),
    mul_le_mul_of_nonneg_right (one_le_pow₀ h1 (n := 3)) (sq_nonneg z)]

theorem maximum_iff {B : Mat ι} (hk : 152 ≤ Fintype.card ι) (hn : 0 ≤ B)
    (he : energy B = (Fintype.card ι:ℝ)^2) :
    phi B = 1 ↔ B = fun _ _ => 1 := by
  constructor
  · intro h
    have g := positive_gap hk hn he
    have hp : 0 < Fintype.card ι := by omega
    rw [h] at g
    have b := exp_le_exp.mp (exp_zero.le.trans g)
    rw [le_div_iff₀ (by positivity),zero_mul] at b
    have r : radiusSq B ≤ 0 := by
      by_contra! l
      have e : 0 < min (radiusSq B) ((1/(Fintype.card ι:ℝ)^5)^2) := lt_min l (by positivity)
      linarith
    ext i j
    have a : (B i j-1)^2 ≤ 0 :=
      (single_le_sum (f := fun t => (B i t-1)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
        ((single_le_sum (f := fun p => ∑ t, (B p t-1)^2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans r)
    nlinarith
  · rintro rfl
    simp [phi,perm,term,Fintype.card_perm,(Nat.factorial_pos _).ne']

end StsV4.Gauss.Permanent
end
end
