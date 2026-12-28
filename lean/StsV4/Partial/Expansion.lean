module

public import StsV4.Partial.Correlations
public import StsV4.SecondOrderSystem

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Expansion

open Finset PathFlips Prob.Finite Loop Typical PathCount Filter
open scoped Classical

variable {N l j m : ℕ} {κ : ℝ}

open Leading Correlations SecondOrder Real
open PalomarStsV4 (blockBound partialStsCount)

theorem triangle_ratio (l : ℕ) {T : Finset (Fin N)} (ht : T.card = 3) :
    ((l:ℝ)+1) * PalomarStsV4.partialStsCount N (l+1) /
      (PalomarStsV4.partialStsCount N l * (N.choose 3:ℝ) * density N l ^ 3) = rho l (edges T) := by
  have same (U) (hu : U ∈ triangles N) : rho l (edges U) = rho l (edges T) := by
    have eq (V : Finset (Fin N)) : rho l (edges V) = summand l ∅ V := by
      simp only [rho,prob,uProb,uExp,summand,mon,sdiff_eq_empty_iff_subset.mpr (empty_subset _),
        inter_empty,card_empty,pow_zero,one_mul,prod_empty,mul_one,product_leave]
      simp only [← sum_filter,sum_const,nsmul_eq_mul,inv_pow]
      ring
    obtain ⟨σ,_,e⟩ := profile_perm ∅ T U (by simp) (ht.trans (triangle_mem.mp hu).symm)
    rw [eq,eq,summand_eq _ (triangle_mem.mp hu),summand_eq _ ht,← e,
      sum_filter,sum_filter,← Equiv.sum_comp (perm σ (l+1))]
    have a (Q : Level N (l+1)) : T.map σ.toEmbedding ∈ (perm σ (l+1) Q).val ↔
        T ∈ Q.val := map_mem_relabel σ
    simp only [a,mon,prod_empty]
  have r := rho_count N l
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul,show (triangles N).card = N.choose 3 by
    simp [triangles],factor] at r
  have hn : 3 ≤ N := by simpa [ht] using card_le_univ T
  have ne : (N.choose 3:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [← Rare.challenge_count,← Rare.challenge_count,Rare.count,Rare.count]
  apply mul_left_cancel₀ ne
  rw [r,inv_pow]
  field_simp

theorem rho_three [Nonempty (Level N l)] (hn : 2 ≤ N) (hp : 0 < density N l)
    {a b c : Pair N} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    rho l {a,b,c} = 1 + Phi l {a,b} + Phi l {a,c} + Phi l {b,c} + Phi l {a,b,c} := by
  have e : rho l {a,b,c} = Phi l (∅ : Loop.Graph N) + Phi l {a} + Phi l {b} +
      Phi l {c} + Phi l {a,b} + Phi l {a,c} + Phi l {b,c} + Phi l {a,b,c} := by
    rw [← ManyPaths.hat_mean]
    unfold Phi uExp
    simp only [← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro P _
    simp [ManyPaths.hat,mon,ab,ac,bc]
    ring
  rw [e,empty_phi,single_phi hn hp,single_phi hn hp,single_phi hn hp]
  ring

def wedge (q v : ℝ) := q/(1+q)*v + value q 11*v^2
def triangle (q v : ℝ) := -q*v + value q 12*v^2

/-- The two true correlation estimates needed from the downward induction. -/
def TriangleEstimates (κ : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
    ∀ T : Finset (Fin N), T.card = 3 →
      (∀ e ∈ edges T, ∀ f ∈ edges T, e ≠ f →
        |Phi l {e,f} - wedge (Loop.q N l) (ν N)| ≤ C / ((N:ℝ)^2*h N l)) ∧
      |Phi l (edges T) - triangle (Loop.q N l) (ν N)| ≤ C / ((N:ℝ)^2*h N l)

lemma coefficients_closed {q : ℝ} (h : 0 ≤ q) (u : q < 1) :
    3*(q/(1+q))-q = c₁ q ∧ 3*value q 11 + value q 12 - (c₁ q)^2/2 = c₂ q := by
  rcases h.eq_or_lt with e|p
  · subst q
    norm_num [value,c₁,c₂]
  exact coefficients p u

lemma second_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 ≤ q → q < 1 →
    |3*value q 11 + value q 12| * (1-q) ≤ D := by
  let f (q : ℝ) := 3*(2*q*(q^4-2*q^3-7*q^2-5*q-3)/(1+q)^4) +
    q^3*(q^2+5*q-5)/(1+q)^2*(1-q)
  have cf : ContDiffOn ℝ 1 f (Set.Icc 0 1) := by
    unfold f
    fun_prop (disch := intros x hx; have := hx.1; positivity)
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|a|,abs_nonneg _,fun q h u => ?_⟩
  have p : 0 < 1-q := by linarith
  have eq : (3*value q 11 + value q 12)*(1-q) = f q := by
    simp only [value,f]
    field_simp
  rw [← abs_of_pos p,← abs_mul,eq,← Real.norm_eq_abs]
  exact (ha q ⟨h,u.le⟩).trans (le_abs_self _)

lemma taylor {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1+x) - (x - x^2/2)| ≤ 2*|x|^3 := by
  have a := abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ] at a
  rw [show log (1+x) - (x - x^2/2) = -x+x^2/2+log (1+x) by ring]
  apply a.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |x|^3)]

lemma scaled_log {n H C D x a b : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hn : 4 ≤ n) (hh : 1 ≤ H) (hu : H ≤ n) (big : 2*(4+C+D) ≤ n)
    (ha : |a| ≤ 4/n) (hb : |b| ≤ D/(n*H))
    (he : |x - (a+b)| ≤ C/(n^2*H)) :
    ∃ θ : ℝ, |θ| ≤ (C + (C+D)*(8+C+D) + 2*(4+C+D)^3)/(n^2*H) ∧
      1+x = exp (a + (b-a^2/2) + θ) := by
  have np : 0 < n := by linarith
  have hp : 0 < H := by linarith
  have d : |x-a| ≤ (C+D)/(n*H) := by
    rw [add_div]
    apply le_trans _ (add_le_add (le_trans he (div_le_div_of_nonneg_left hc
      (by positivity : 0 < n*H) (by gcongr; nlinarith : n*H ≤ n^2*H))) hb)
    simpa only [show x-(a+b)+b=x-a by ring] using abs_add_le (x-(a+b)) b
  have s : |x| ≤ (4+C+D)/n := by
    have h' := d.trans (div_le_div_of_nonneg_left (by positivity) np
      (le_mul_of_one_le_right np.le hh))
    have h'' := (abs_add_le (x-a) a).trans (add_le_add h' ha)
    rw [sub_add_cancel,← add_div] at h''
    convert h'' using 2
    ring
  have t := s.trans (show (4+C+D)/n ≤ 1/2 by rw [div_le_div_iff₀ np (by norm_num)]; linarith)
  have g : |x^2-a^2| ≤ (C+D)*(8+C+D)/(n^2*H) := by
    have p : |x+a| ≤ (8+C+D)/n := by
      apply (abs_add_le ..).trans
      rw [show 8+C+D = 4+C+D+4 by ring,add_div]
      exact add_le_add s ha
    rw [sq_sub_sq,abs_mul,mul_comm (|x+a|)]
    apply (mul_le_mul d p (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have r : |log (1+x)-(x-x^2/2)| ≤ 2*(4+C+D)^3/(n^2*H) := by
    apply (taylor t).trans
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) s 3) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [div_pow,← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ n 2]
    gcongr
  refine ⟨log (1+x)-(a+(b-a^2/2)),?_,?_⟩
  · rw [add_div,add_div]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp r,abs_le.mp he,abs_le.mp g,abs_nonneg (x^2-a^2)]
  rw [add_sub_cancel,exp_log (by linarith [abs_le.mp t] : 0 < 1+x)]

lemma expansion_to_exp {n H q x C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hn : 4 ≤ n) (hh : 1 ≤ H) (eq : H = (1-q)*(n-1))
    (h0 : 0 ≤ q) (h1 : q < 1) (big : 2*(4+C+4*D) ≤ n)
    (hD : |3*value q 11+value q 12| * (1-q) ≤ D)
    (err : |x-(1+3*wedge q (n-2)⁻¹+triangle q (n-2)⁻¹)| ≤ C/(n^2*H)) :
    ∃ θ : ℝ, |θ| ≤ (C + (C+4*D)*(8+C+4*D) + 2*(4+C+4*D)^3)/(n^2*H) ∧
      x = exp (c₁ q/(n-2) + c₂ q/(n-2)^2 + θ) := by
  have np : 0 < n := by linarith
  have nm : 0 < n-2 := by linarith
  have hp : 0 < H := by linarith
  have hu : H ≤ n := by nlinarith
  have a : |c₁ q/(n-2)| ≤ 4/n := by
    have u : 0 ≤ 2-q := by linarith
    rw [c₁,abs_of_nonneg (by positivity),div_le_div_iff₀ nm np]
    have h : q*(2-q)/(1+q) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have b : |(3*value q 11+value q 12)/(n-2)^2| ≤ 4*D/(n*H) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < (n-2)^2),div_le_div_iff₀ (by positivity) (by positivity),eq]
    calc
      _ = |3*value q 11+value q 12| * (1-q) * (n*(n-1)) := by ring
      _ ≤ D * (4*(n-2)^2) := mul_le_mul hD (by nlinarith [sq_nonneg (n-4)])
        (mul_nonneg np.le (by linarith)) hd
      _ = _ := by ring
  obtain ⟨f,g⟩ := coefficients_closed h0 h1
  have e : |x-1 - (c₁ q/(n-2)+(3*value q 11+value q 12)/(n-2)^2)| ≤ C/(n^2*H) := by
    rw [← f]
    unfold wedge triangle at err
    convert err using 2
    simp only [div_eq_mul_inv, inv_pow]
    ring
  obtain ⟨θ,hθ,t⟩ := scaled_log hc (by positivity) hn hh hu big a b e
  rw [add_sub_cancel] at t
  refine ⟨θ,hθ,?_⟩
  rw [← g,show (3*value q 11+value q 12-c₁ q^2/2)/(n-2)^2 =
    (3*value q 11+value q 12)/(n-2)^2 - (c₁ q/(n-2))^2/2 by rw [div_pow]; ring]
  exact t

namespace Encoding

abbrev ESet := Loop.Graph
open SecondOrder

def ends (e : Pair N) : Fin N × Fin N := ((as_pair e).choose,(as_pair e).choose_spec.choose)
lemma ends_spec (e : Pair N) : ∃ h : (ends e).1 ≠ (ends e).2,
    e = pair (ends e).1 (ends e).2 h := (as_pair e).choose_spec.choose_spec

def label (f : Fin N ↪ ℕ) (e : Pair N) := edge (f (ends e).1) (f (ends e).2)

lemma edge_eq {a b c d : ℕ} :
    edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [edge,Prod.mk.injEq]
  omega

lemma pair_label (f : Fin N ↪ ℕ) {x y : Fin N} (h : x ≠ y) :
    label f (pair x y h) = edge (f x) (f y) := by
  obtain ⟨_,a⟩ := ends_spec (pair x y h)
  rw [label]
  have m := congrArg Subtype.val a
  simp only [pair] at m
  have hx := Finset.ext_iff.mp m x
  have hy := Finset.ext_iff.mp m y
  simp at hx hy
  rw [edge_eq]
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> first | exact .inl ⟨congrArg f hx.symm,congrArg f hy.symm⟩ | exact .inr ⟨congrArg f hy.symm,congrArg f hx.symm⟩ | exact (h (hx.trans hy.symm)).elim

lemma label_inj (f : Fin N ↪ ℕ) : Function.Injective (label f) := by
  intro i k h
  obtain ⟨x,y,a,rfl⟩ := as_pair i
  obtain ⟨u,v,b,rfl⟩ := as_pair k
  rw [pair_label,pair_label,edge_eq] at h
  simp only [EmbeddingLike.apply_eq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact pair_symm _ _ _

lemma label_lt (f : Fin N ↪ ℕ) (e : Pair N) : (label f e).1 < (label f e).2 := by
  obtain ⟨x,y,a,rfl⟩ := as_pair e
  rw [pair_label]
  have := f.injective.ne a
  simp only [edge]
  omega

def standard (N : ℕ) : Fin N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def Codes (f : Fin N ↪ ℕ) (S : ESet N) (g : SecondOrder.Graph) :=
  g.Nodup ∧ S.image (label f) = g.toFinset

lemma Codes.len {f : Fin N ↪ ℕ} {S : ESet N} {g : SecondOrder.Graph}
    (h : Codes f S g) : g.length = S.card := by
  rw [← List.toFinset_card_of_nodup h.1,← h.2,card_image_of_injective _ (label_inj f)]

lemma Codes.mem {f : Fin N ↪ ℕ} {S : ESet N} {g : SecondOrder.Graph}
    (h : Codes f S g) (e : Pair N) : label f e ∈ g ↔ e ∈ S := by
  rw [← List.mem_toFinset,← h.2,mem_image]
  exact ⟨fun ⟨a,ha,h⟩ => (label_inj f h) ▸ ha,fun h => ⟨e,h,rfl⟩⟩

lemma Codes.add {f : Fin N ↪ ℕ} {S : ESet N} {g : SecondOrder.Graph}
    (h : Codes f S g) {e : Pair N} (he : e ∉ S) :
    Codes f (insert e S) (label f e :: g) :=
  ⟨List.nodup_cons.mpr ⟨mt (h.mem e).mp he,h.1⟩,by rw [image_insert,h.2,List.toFinset_cons]⟩

lemma Codes.erase {f : Fin N ↪ ℕ} {S : ESet N} {g : SecondOrder.Graph}
    (h : Codes f S g) (e : Pair N) :
    Codes f (S.erase e) (g.erase (label f e)) := by
  refine ⟨h.1.erase _,?_⟩
  ext u
  rw [List.mem_toFinset,h.1.mem_erase_iff,← List.mem_toFinset,← h.2]
  simp only [mem_image,mem_erase]
  constructor
  · rintro ⟨i,⟨ne,hi⟩,rfl⟩
    exact ⟨(label_inj f).ne ne,i,hi,rfl⟩
  rintro ⟨ne,i,hi,rfl⟩
  exact ⟨i,⟨fun e => ne (congrArg _ e),hi⟩,rfl⟩

lemma vertex_mem {g : SecondOrder.Graph} {u : ℕ} :
    u ∈ SecondOrder.vertices g ↔ ∃ e ∈ g, u = e.1 ∨ u = e.2 := by
  simp [SecondOrder.vertices]

lemma label_end (f : Fin N ↪ ℕ) (e : Pair N) (u : ℕ) :
    (u = (label f e).1 ∨ u = (label f e).2) ↔ ∃ a ∈ e.val, f a = u := by
  obtain ⟨x,y,a,rfl⟩ := as_pair e
  rw [pair_label]
  simp [edge,pair]
  omega

lemma Codes.verts {f : Fin N ↪ ℕ} {S : ESet N} {g : SecondOrder.Graph}
    (h : Codes f S g) : (Leading.vertices S).image f = (SecondOrder.vertices g).toFinset := by
  ext u
  rw [List.mem_toFinset,vertex_mem]
  constructor
  · intro hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨e,he,ha⟩ := mem_biUnion.mp ha
    exact ⟨_,(h.mem e).mpr he,(label_end f e _).mpr ⟨a,ha,rfl⟩⟩
  rintro ⟨v,hv,e⟩
  rw [← List.mem_toFinset,← h.2] at hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨a,ha,rfl⟩ := (label_end f i _).mp e
  exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨i,hi,ha⟩,rfl⟩

variable {S : ESet N} {f u : Fin N ↪ ℕ} {g g' : SecondOrder.Graph}

lemma relabel {σ : Equiv.Perm ℕ} (a : ∀ x, σ (f x) = u x) (e : Pair N) :
    SecondOrder.act σ (label f e) = label u e := by
  obtain ⟨x,y,h,rfl⟩ := as_pair e
  rw [pair_label,pair_label,act_edge,a,a]

lemma edges_perm (h : Codes f S g) (h' : Codes u S g') (σ : Equiv.Perm ℕ)
    (a : ∀ x, σ (f x) = u x) : (g.map (SecondOrder.act σ)).Perm g' := by
  have eq : ((g.map (SecondOrder.act σ)).toFinset) = g'.toFinset := by
    rw [List.toFinset_map,← h.2,← h'.2,image_image]
    exact image_congr fun e _ => relabel a e
  have nd : (g.map (SecondOrder.act σ)).Nodup := by
    refine h.1.map_on ?_
    intro x hx y hy e
    rw [← List.mem_toFinset,← h.2] at hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    rw [relabel a,relabel a] at e
    rw [label_inj u e]
  rw [List.perm_ext_iff_of_nodup nd h'.1]
  intro e
  rw [← List.mem_toFinset,eq,List.mem_toFinset]

lemma verts_nodup (g : SecondOrder.Graph) : (SecondOrder.vertices g).Nodup :=
  List.nodup_eraseDups

lemma verts_perm (h : Codes f S g) (h' : Codes u S g') (σ : Equiv.Perm ℕ)
    (a : ∀ x, σ (f x) = u x) :
    ((SecondOrder.vertices g).map σ).Perm (SecondOrder.vertices g') := by
  rw [List.perm_ext_iff_of_nodup ((verts_nodup _).map σ.injective) (verts_nodup _)]
  intro e
  rw [← List.mem_toFinset,List.toFinset_map,← h.verts,← List.mem_toFinset,← h'.verts,
    image_image,show (σ ∘ f) = ⇑u from funext a]

lemma degree_perm {σ : Equiv.Perm ℕ} (p : (g.map (SecondOrder.act σ)).Perm g') (x : ℕ) :
    SecondOrder.deg g' (σ x) = SecondOrder.deg g x := by
  let d (v : ℕ) (e : Edge) := v == e.1 || v == e.2
  have h : d (σ x) ∘ SecondOrder.act σ = d x := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,d,SecondOrder.act,edge,Bool.or_eq_true,beq_iff_eq]
    rw [show (σ x = min (σ e.1) (σ e.2) ∨ σ x = max (σ e.1) (σ e.2)) ↔
        σ x = σ e.1 ∨ σ x = σ e.2 by omega]
    simp
  change (g'.filter (d (σ x))).length = _
  rw [← (p.filter _).length_eq,List.filter_map,h,List.length_map]
  rfl

lemma tri_perm {σ : Equiv.Perm ℕ} (p : (g.map (SecondOrder.act σ)).Perm g')
    (v : ((SecondOrder.vertices g).map σ).Perm (SecondOrder.vertices g'))
    (h : Codes f S g) :
    hasTriangle g' = hasTriangle g := by
  have act_mem (x y : ℕ) : edge (σ x) (σ y) ∈ g' ↔ edge x y ∈ g := by
    rw [← p.mem_iff,List.mem_map]
    refine ⟨?_,fun m => ⟨_,m,act_edge σ _ _⟩⟩
    rintro ⟨e,he,a⟩
    have ord : e.1 < e.2 := by
      rw [← List.mem_toFinset,← h.2] at he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact label_lt _ _
    have b := congrArg (SecondOrder.act σ.symm) a
    unfold SecondOrder.act at b
    change SecondOrder.act σ.symm (edge (σ e.1) (σ e.2)) =
      SecondOrder.act σ.symm (edge (σ x) (σ y)) at b
    simp only [act_edge,Equiv.symm_apply_apply,ordered_edge ord] at b
    exact b ▸ he
  apply Bool.eq_iff_iff.mpr
  simp only [hasTriangle,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  simp only [← p.mem_iff,← v.mem_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,_,⟨z,hz,rfl⟩,u,w⟩
    refine ⟨e,he,z,hz,?_⟩
    rw [← act_mem,← act_mem]
    have a := p.mem_iff.mp (List.mem_map.mpr u)
    have b := p.mem_iff.mp (List.mem_map.mpr w)
    unfold SecondOrder.act edge at a b
    rcases le_total (σ e.1) (σ e.2) with l|l
    · rw [min_eq_left l] at a; rw [max_eq_right l] at b; exact ⟨a,b⟩
    rw [min_eq_right l] at a; rw [max_eq_left l] at b; exact ⟨b,a⟩
  rintro ⟨e,he,z,hz,u,w⟩
  refine ⟨_,⟨e,he,rfl⟩,_,⟨z,hz,rfl⟩,?_⟩
  simp only [← List.mem_map,p.mem_iff]
  replace u := (act_mem ..).mpr u
  replace w := (act_mem ..).mpr w
  unfold SecondOrder.act edge
  rcases le_total (σ e.1) (σ e.2) with l|l
  · rw [min_eq_left l,max_eq_right l]; exact ⟨u,w⟩
  rw [min_eq_right l,max_eq_left l]; exact ⟨w,u⟩

def hist (g : SecondOrder.Graph) :=
  ((SecondOrder.vertices g).map fun x => 16^SecondOrder.deg g x).sum
def products (g : SecondOrder.Graph) :=
  (g.map fun e => SecondOrder.deg g e.1 * SecondOrder.deg g e.2).sum

theorem index_unique (h : Codes f S g) (h' : Codes u S g') :
    index g' = index g := by
  obtain ⟨σ,a⟩ := Equiv.Perm.exists_extending_pair f u f.injective u.injective
  have p := edges_perm h h' σ a
  have v := verts_perm h h' σ a
  have b : hist g' = hist g := by
    unfold hist
    rw [← (v.map _).sum_eq,List.map_map]
    simp only [Function.comp_def,degree_perm p]
  have d : products g' = products g := by
    unfold products
    rw [← (p.map _).sum_eq,List.map_map]
    congr 2
    funext e
    simp only [Function.comp_def,SecondOrder.act,edge]
    rcases le_total (σ e.1) (σ e.2) with l|l
    · rw [min_eq_left l,max_eq_right l,degree_perm p,degree_perm p]
    rw [min_eq_right l,max_eq_left l,degree_perm p,degree_perm p,mul_comm]
  unfold hist at b
  unfold products at d
  unfold index
  simp only [h.len,h'.len,b,d,tri_perm p v h]

def code (S : ESet N) := (S.image (label (standard N))).toList
def idx (S : ESet N) := index (code S)
lemma encoded (S : ESet N) : Codes (standard N) S (code S) :=
  ⟨nodup_toList _,by simp [code]⟩
lemma Codes.idx_eq (h : Codes f S g) : idx S = index g := index_unique h (encoded S)

lemma represents (hs : 2 ≤ S.card) (hc : S.card ≤ 6) :
    ∃ g ∈ representatives, ∃ f : Fin N ↪ ℕ, Codes f S g := by
  let H := S.image (label (standard N))
  have e : H.card = S.card := card_image_of_injective _ (label_inj _)
  have w (a) (ha : a ∈ H) : a.1 < a.2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact label_lt _ _
  obtain ⟨g,h,σ,p,_⟩ := full_system (by norm_num : (0:ℝ)<1/2) (by norm_num)
    H w (by omega) (by omega)
  let f := (standard N).trans σ.toEmbedding
  refine ⟨g,h,f,(size_info (g := g) (by simp [types,h])).1,?_⟩
  unfold H at p
  rw [image_image] at p
  rw [← p]
  exact image_congr fun i _ => (Encoding.relabel (f := standard N) (u := f) (σ := σ) (fun _ => rfl) i).symm

/-- Every actual labelled graph in the inversion range has the checked row
for every distinguished edge, and its coefficient index is independent of the code. -/
theorem system_for_graph {q : ℝ} (hq : 0 < q) (hu : q < 1)
    (hs : 2 ≤ S.card) (hc : S.card ≤ 6) :
    ∃ g ∈ representatives, ∃ f : Fin N ↪ ℕ, Codes f S g ∧ idx S = index g ∧
      ∀ e ∈ S, satisfies q (value q) (row g (label f e)) := by
  obtain ⟨g,hg,f,h⟩ := represents hs hc
  exact ⟨g,hg,f,h,h.idx_eq,fun e he => second_order_system hq hu g hg _ ((h.mem e).mpr he)⟩

end Encoding

open Encoding

/-- Uniform scales used in the two passes through the triangular equations. -/
structure Scales (N l : ℕ) (A : ℝ) : Prop where
  big : 100 ≤ N
  one : 1 ≤ A
  ne : Nonempty (Level N l)
  next : Nonempty (Level N (l+1))
  pp : 0 < density N (l+1)
  pu : density N l ≤ 1
  vp : 0 < ν N
  vu : ν N ≤ 1
  vp' : ν N ≤ density N (l+1)
  op : 0 ≤ omegaStep N l
  ou : omegaStep N l ≤ 1
  ov : omegaStep N l ≤ A*ν N
  first : ∀ S : ESet N, 1 ≤ S.card → S.card ≤ 9 → |Phi l S| ≤ A*ν N
  second : ∀ S : ESet N, 4 ≤ S.card → S.card ≤ 9 → |Phi l S| ≤ A*ν N^2
  third : ∀ S : ESet N, 7 ≤ S.card → S.card ≤ 9 → |Phi l S| ≤ A*ν N^3

variable {A : ℝ} {G S F : ESet N}

namespace Scales
variable (s : Scales N l A)
include s

lemma n : 3 ≤ N := by have := s.big; omega
lemma ap : 0 < A := zero_lt_one.trans_le s.one
lemma hp : 0 < density N l := positive s.n s.pp
lemma q0 : 0 ≤ Loop.q N l := sub_nonneg.mpr s.pu
lemma q1 : Loop.q N l < 1 := sub_lt_self _ s.hp
lemma step : 0 < stepSize N := by
  have r : (100:ℝ) ≤ N := by exact_mod_cast s.big
  have a : (0:ℝ) < N := by linarith
  have b : (0:ℝ) < N-1 := by linarith
  unfold stepSize
  positivity

lemma step_le : stepSize N ≤ 6*ν N^2 := by
  rw [← Leading.clear s.n]
  exact le_mul_of_one_le_left s.step.le (by
    unfold den
    have := s.vp
    nlinarith)

omit s in
lemma omega_eq : omegaStep N l = stepSize N/density N (l+1) := by
  rw [omegaStep,(densities N l).1,sub_sub_cancel]

lemma mixed_size (hd : Disjoint S F) (hs : 1 ≤ S.card+F.card) (hc : S.card+F.card ≤ 9) :
    |mixed l S F| ≤ 4^S.card*(A*ν N) := by
  have := s.ne
  have ap := s.ap
  have vp := s.vp
  induction S using Finset.induction_on generalizing F with
  | empty =>
    rw [mixed_empty,card_empty,pow_zero,one_mul]
    simp only [card_empty,zero_add] at hs hc
    exact s.first _ hs hc
  | @insert e S he ih =>
    obtain ⟨ef,d⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem he] at hc ⊢
    by_cases small : S.card+F.card = 0
    · obtain rfl := card_eq_zero.mp (show S.card = 0 by omega)
      obtain rfl := card_eq_zero.mp (show F.card = 0 by omega)
      rw [mix_step s.n s.pp he ef,mixed_empty,mixed_empty,insert_empty_eq,single_phi (by have := s.n; omega)
        s.hp,empty_phi,add_zero,mul_one,zero_add,abs_of_nonneg s.op,card_empty]
      norm_num
      linarith [s.ov,mul_pos ap vp]
    have a := ih (F := insert e F) (disjoint_insert_right.mpr ⟨he,d⟩)
      (by rw [card_insert_of_notMem ef]; omega) (by rw [card_insert_of_notMem ef]; omega)
    have b := ih d (by omega) (by omega)
    rw [mix_step s.n s.pp he ef,pow_succ]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg s.op]
    apply (add_le_add a (mul_le_of_le_one_left (abs_nonneg _) s.ou)).trans
    linarith [abs_add_le (mixed l S F) (mixed l S (insert e F)),abs_nonneg (mixed l S F)]

lemma mixed_small (hd : Disjoint S F) (hs : 1 ≤ S.card+F.card) (hc : S.card+F.card ≤ 9) :
    |mixed l S F| ≤ 4^9*(A*ν N) :=
  (s.mixed_size hd hs hc).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_pos s.ap s.vp).le)

lemma mixed_error (hd : Disjoint S F) (hs : 2 ≤ S.card+F.card) (hc : S.card+F.card ≤ 9) :
    |mixed l S F-Phi l (S ∪ F)| ≤ S.card*(2*4^9)*(A*ν N*omegaStep N l) := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [mixed_empty]
  | @insert e S he ih =>
    obtain ⟨ef,d⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem he] at hs hc ⊢
    have d' : Disjoint S (insert e F) := disjoint_insert_right.mpr ⟨he,d⟩
    have k : 2 ≤ S.card+(insert e F).card := by rw [card_insert_of_notMem ef]; omega
    have v : S.card+(insert e F).card ≤ 9 := by rw [card_insert_of_notMem ef]; omega
    have a := ih d' k v
    have b := (abs_add_le ..).trans (add_le_add (s.mixed_small d (by omega) (by omega))
      (s.mixed_small d' (by omega) v))
    rw [mix_step s.n s.pp he ef,insert_union,← union_insert,add_sub_right_comm]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg s.op]
    push_cast
    apply (add_le_add a (mul_le_mul_of_nonneg_left b s.op)).trans
    exact le_of_eq (by ring)

lemma mixed_sharp (hd : Disjoint S F) (hs : 2 ≤ S.card+F.card) (hc : S.card+F.card ≤ 9) :
    |mixed l S F-Phi l (S ∪ F)| ≤ 5000000*A*(ν N*omegaStep N l) := by
  apply (s.mixed_error hd hs hc).trans
  have c : (S.card:ℝ) ≤ 9 := by exact_mod_cast (show S.card ≤ 9 by omega)
  have ap := s.ap
  have vp := s.vp
  have op := s.op
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c
    (by norm_num : (0:ℝ) ≤ 2*4^9)) (by positivity : 0 ≤ A*ν N*omegaStep N l)).trans
  linarith [show 0 ≤ A*ν N*omegaStep N l by positivity]

lemma mixed_second (hd : Disjoint S F) (hs : 4 ≤ S.card+F.card) (hc : S.card+F.card ≤ 9) :
    |mixed l S F| ≤ (5000000*A*A + A)*ν N^2 := by
  have b := s.mixed_sharp hd (by omega) hc
  have g := s.second (S ∪ F) (by rw [card_union_of_disjoint hd]; omega)
    (by rw [card_union_of_disjoint hd]; omega)
  have u := mul_le_mul_of_nonneg_left s.ov
    (show 0 ≤ 5000000*A*ν N by have := s.vp; have := s.ap; positivity)
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp b,abs_le.mp g]
end Scales

lemma sum_bound {α : Type} {T : Finset α} {f : α → ℝ} {b : ℝ} {n : ℕ}
    (h : ∀ i ∈ T, |f i| ≤ b) (c : T.card ≤ n) (p : 0 ≤ b) :
    |∑ i ∈ T, f i| ≤ n*b := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) p

def scale (N l : ℕ) := ν N^2 + omegaStep N l
def xcost (A : ℝ) := 1000000000 * (A*A+A+1)

namespace Scales

variable (s : Scales N l A) {T : Finset (Fin N)}
include s

lemma sp : 0 < scale N l := add_pos_of_pos_of_nonneg (pow_pos s.vp 2) s.op

lemma unit : ν N * omegaStep N l ≤ ν N*scale N l ∧ ν N^3 ≤ ν N*scale N l := by
  have p := s.vp
  unfold scale
  constructor <;> nlinarith [mul_nonneg p.le s.op,pow_pos p 3]

lemma repeat_bound (hs : 2 ≤ S.card) (hc : S.card ≤ 6) {e : Pair N} (he : e ∈ S) :
    |ν N^2*mixed l S {e}| ≤ 2000000*A*(ν N*scale N l) := by
  let B := S.erase e
  have fb : e ∉ B := notMem_erase _ _
  have c : B.card = S.card-1 := card_erase_of_mem he
  have h : stepSize N * mixed l S {e} = omegaStep N l *
      (Loop.q N l*mixed l B ∅ + ((Loop.q N l*mixed l B {e}+Loop.q N l*mixed l B {e})-mixed l B {e}) +
      stepSize N*mixed l B {e}) := by
    rw [show S = insert e B from (insert_erase he).symm]
    unfold mixed uExp
    simp only [← mul_div_assoc,← add_div,← sub_div,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib,mon,prod_insert fb,prod_empty,prod_singleton,mul_one]
    congr 1
    apply sum_congr rfl
    intro P _
    have ec := cancellation s.n s.pp P e
    unfold Loop.q at ec ⊢
    linear_combination (∏ a ∈ B, theta (density N (l+1)) P a) * ec
  have a := s.mixed_small (disjoint_empty_right B) (by rw [card_empty]; omega) (by rw [card_empty]; omega)
  have b := s.mixed_small (show Disjoint B {e} by simp [fb]) (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
  have ap := s.ap
  have p := s.vp
  have o := s.op
  have u : stepSize N ≤ 1 := by linarith [(densities N l).1,s.pu,s.pp]
  have y {x z : ℝ} (z₀ : 0 ≤ z) (z₁ : z ≤ 1) (hx : |x| ≤ 4^9*(A*ν N)) :
      |z*x| ≤ 4^9*(A*ν N) := by
    rw [abs_mul,abs_of_nonneg z₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) z₁).trans hx
  have d : ν N^2 ≤ stepSize N := by
    have v := s.vu
    have l : den N ≤ 6 := by unfold den; nlinarith
    linarith [mul_le_mul_of_nonneg_right l s.step.le,Leading.clear s.n]
  rw [abs_mul,abs_of_pos (pow_pos p 2)]
  apply (mul_le_mul_of_nonneg_right d (abs_nonneg _)).trans
  rw [← abs_of_pos s.step,← abs_mul,h,abs_mul,abs_of_nonneg o]
  apply le_trans (b := omegaStep N l * (2000000*(A*ν N)))
  · apply mul_le_mul_of_nonneg_left _ o
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (y s.q0 s.q1.le a),
      abs_le.mp (y s.q0 s.q1.le b),abs_le.mp b,abs_le.mp (y s.step.le u b),mul_pos ap p]
  linarith [mul_le_mul_of_nonneg_left s.unit.1 ap.le]

lemma shifted_coarse (hd : Disjoint S F) (hc : S.card+F.card ≤ 9) :
    |mixed l S F| ≤ 4^9*A := by
  by_cases small : S.card+F.card = 0
  · have := s.ne
    rw [card_eq_zero.mp (show S.card = 0 by omega),card_eq_zero.mp (show F.card = 0 by omega),
      mixed_empty,empty_phi,abs_one]
    linarith [s.one]
  apply (s.mixed_small hd (by omega) hc).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right s.ap.le s.vu) (by norm_num)

lemma sum_weight (hc : S.card ≤ 6) (ht : T.card = 3)
    (k : ℕ) (hk : 2 ≤ k) (drop : 3 ≤ k ∨ 1 ≤ (S \ edges T).card) :
    |ν N^k*summand l S T| ≤ 8*4^9*A*(ν N*scale N l) := by
  have ap := s.ap
  have p := s.vp
  have a : (edges T).card = 3 := pairs_in _ ht
  have b := card_le_card (sdiff_subset (s := S) (t := edges T))
  rw [expand,mul_left_comm,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,mul_sum]
  apply le_trans (b := (↑(8:ℕ):ℝ) * (4^9*A*(ν N*scale N l)))
  · apply sum_bound _ (by rw [card_powerset,a]; decide) (by have h := s.sp; positivity)
    intro F hF
    have f := mem_powerset.mp hF
    have d : Disjoint (S \ edges T) F :=
      disjoint_left.mpr fun _ u v => (Finset.mem_sdiff.mp u).2 (f v)
    have c := card_le_card f
    rw [abs_mul,abs_of_pos (pow_pos p _)]
    rcases drop with g|g
    · apply (mul_le_mul (pow_le_pow_of_le_one p.le s.vu g)
        (s.shifted_coarse d (by omega)) (abs_nonneg _) (by positivity)).trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left s.unit.2 (by positivity)
    apply (mul_le_mul (pow_le_pow_of_le_one p.le s.vu hk)
      (s.mixed_small d (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans
    linarith [mul_le_mul_of_nonneg_left s.unit.2 ap.le]
  push_cast
  exact le_of_eq (by ring)

lemma disjoint_corr (hc : S.card ≤ 6) (hs : 2 ≤ S.card)
    (ht : T.card = 3) (hd : Disjoint S (edges T)) :
    |corr l S T| ≤ 8*(5000000*A*A + A)*ν N^2 := by
  have a : (edges T).card = 3 := pairs_in _ ht
  have p := s.ap
  rw [disjoint_expand l hd]
  apply le_trans (b := (↑(8:ℕ):ℝ)*((5000000*A*A + A)*ν N^2))
  · apply sum_bound _ ((card_filter_le ..).trans (by rw [card_powerset,a]; decide)) (by positivity)
    intro F hF
    obtain ⟨u,v⟩ := mem_filter.mp hF
    have c := card_le_card (mem_powerset.mp u)
    exact s.mixed_second (hd.mono_right (mem_powerset.mp u)) (by omega) (by omega)
  push_cast
  exact le_of_eq (by ring)
end Scales

lemma two_vertices (G : ESet N) (T : Finset (Fin N))
    (h : ¬ Disjoint G (edges T)) : 2 ≤ (T ∩ Leading.vertices G).card := by
  obtain ⟨e,a,b⟩ := not_disjoint_iff.mp h
  rw [← e.property]
  exact card_le_card (subset_inter (edges_mem.mp b) (fun _ h => mem_biUnion.mpr ⟨_,a,h⟩))

lemma loss_two (G : ESet N) (T : Finset (Fin N)) (hs : 2 ≤ G.card) :
    3 ≤ (T ∩ Leading.vertices G).card ∨ 1 ≤ (G \ edges T).card := by
  by_cases h : G \ edges T = ∅
  · have u := sdiff_eq_empty_iff_subset.mp h
    obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp hs
    have g : ¬f.val ⊆ e.val := fun a => ne (Subtype.ext
      (eq_of_subset_of_card_le a (by rw [e.property,f.property])).symm)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp g
    left
    have v : ∀ i ∈ G, i.val ⊆ T ∩ Leading.vertices G := fun i hi =>
      subset_inter (edges_mem.mp (u hi)) (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
    have := card_le_card (insert_subset (v f hf hx) (v e he))
    rwa [card_insert_of_notMem hx',e.property] at this
  exact Or.inr (card_pos.mpr (ne_empty_iff_nonempty.mp h))

namespace Scales
variable (s : Scales N l A) {T U : Finset (Fin N)}
include s

lemma shared_corr (hc : S.card ≤ 6) (hs : 2 ≤ S.card) (ht : T.card = 3)
    (hit : 1 ≤ (T ∩ Leading.vertices S).card) :
    |ν N^(T ∩ Leading.vertices S).card * corr l S T| ≤
      (50000000*A*A+20000000*A)*(ν N*scale N l) := by
  let k := (T ∩ Leading.vertices S).card
  have p := s.vp
  have a := s.ap
  have b := s.sp
  have z : 0 ≤ A*A*(ν N*scale N l) := by positivity
  have w : 0 ≤ A*(ν N*scale N l) := by positivity
  by_cases hd : Disjoint S (edges T)
  · rw [abs_mul,abs_of_pos (pow_pos p _)]
    apply (mul_le_mul (pow_le_of_le_one p.le s.vu (by omega : (T ∩ Leading.vertices S).card ≠ 0))
      (s.disjoint_corr hc hs ht hd) (abs_nonneg _) p.le).trans
    linarith [mul_le_mul_of_nonneg_left s.unit.2 a.le,
      mul_le_mul_of_nonneg_left s.unit.2 (mul_pos a a).le]
  have hk : 2 ≤ k := two_vertices _ _ hd
  have base {F : ESet N} (d : Disjoint S F) (c : F.card ≤ 1) :
      |ν N^k*mixed l S F| ≤ 4^9*A*(ν N*scale N l) := by
    rw [abs_mul,abs_of_pos (pow_pos p k)]
    apply (mul_le_mul (pow_le_pow_of_le_one p.le s.vu hk) (s.mixed_small d
      (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans
    linarith [mul_le_mul_of_nonneg_left s.unit.2 a.le]
  have lin (e) (_ : e ∈ edges T) : |ν N^k*mixed l S {e}| ≤ 2000000*A*(ν N*scale N l) := by
    by_cases he : e ∈ S
    · have v := s.repeat_bound hs hc he
      rw [abs_mul,abs_of_pos (pow_pos p k)]
      rw [abs_mul,abs_of_pos (pow_pos p 2)] at v
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le s.vu hk)
        (abs_nonneg _)).trans v
    exact (base (F := {e}) (by simp [he]) (by simp)).trans (by linarith)
  have sum := sum_bound lin (show (edges T).card ≤ 3 from
    (show (edges T).card = 3 from pairs_in _ ht).le) (by positivity)
  have x := s.sum_weight hc ht k hk (loss_two _ _ hs)
  have y := base (disjoint_empty_right _) (by simp)
  change |ν N^k * corr l S T| ≤ _
  rw [corr,mul_sub,mul_sub,mul_sum]
  norm_num at sum
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp sum,abs_le.mp x,abs_le.mp y,w,z]

lemma profile_estimate (hc : S.card ≤ 6) (hs : 2 ≤ S.card)
    (hu : U.card = 3) (du : Disjoint U (Leading.vertices S))
    (ht : T.card = 3) :
    |ν N^(T ∩ Leading.vertices S).card * (corr l S T - corr l S U)| ≤
      xcost A * (ν N*scale N l) := by
  have p := s.vp
  have a := s.ap
  have b := s.sp
  by_cases h : (T ∩ Leading.vertices S).card = 0
  · obtain ⟨σ,f,e⟩ := profile_perm (Leading.vertices S) T U
      ((card_eq_zero.mp h).trans (disjoint_iff_inter_eq_empty.mp du).symm) (ht.trans hu.symm)
    have c := corr_fix f ht l
    rw [e] at c
    rw [c,sub_self,mul_zero,abs_zero]
    unfold xcost
    positivity
  have ds : Disjoint S (edges U) := by
    by_contra g
    have o := two_vertices _ _ g
    simp [disjoint_iff_inter_eq_empty.mp du] at o
  rw [mul_sub]
  apply (abs_sub ..).trans
  apply (add_le_add (s.shared_corr hc hs ht (by omega)) (le_refl _)).trans
  rw [abs_mul,abs_of_pos (pow_pos p _)]
  apply (add_le_add le_rfl (mul_le_mul (pow_le_of_le_one p.le s.vu h)
    (s.disjoint_corr hc hs hu ds) (abs_nonneg _) p.le)).trans
  unfold xcost
  linarith only [mul_le_mul_of_nonneg_left s.unit.2 a.le,
    mul_le_mul_of_nonneg_left s.unit.2 (mul_pos a a).le,
    show 0 ≤ A*A*(ν N*scale N l) by positivity,
    show 0 ≤ A*(ν N*scale N l) by positivity,mul_pos p b]

lemma profile_weight (V W : Finset (Fin N)) (sub : W ⊆ V) (hc : W.card ≤ 3) :
    ((((triangles N).filter fun T => T ∩ V = W).card:ℝ) / (N.choose 3:ℝ)) ≤
      48 * ν N ^ W.card := by
  have n : (100:ℝ) ≤ N := by exact_mod_cast s.big
  have a : (0:ℝ) < N := by linarith
  have b : (0:ℝ) < N-1 := by linarith
  have c : (0:ℝ) < N-2 := by linarith
  have p := s.vp
  have t : (0:ℝ) < N.choose 3 := by exact_mod_cast Nat.choose_pos s.n
  have h : (N:ℝ)^(3-W.card) * ν N^(3-W.card) ≤ 8 := by
    rw [← mul_pow]
    have v : (N:ℝ)*ν N ≤ 2 := by unfold ν; field_simp; linarith
    apply (pow_le_pow_left₀ (by positivity) v _).trans
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 3-W.card ≤ 3)).trans (by norm_num)
  have g : 1/(N.choose 3:ℝ) ≤ 6*ν N^3 := by
    rw [choose_three s.n,ν]
    field_simp
    nlinarith
  rw [profile_card V W sub hc,div_eq_mul_one_div]
  have d : (((N-V.card).choose (3-W.card)):ℝ) ≤ (N:ℝ)^(3-W.card) := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (Nat.sub_le N V.card) (3-W.card))
  apply (mul_le_mul d g (by positivity) (by positivity)).trans
  rw [show ν N ^ 3 = ν N^(3-W.card) * ν N^W.card by rw [← pow_add,Nat.sub_add_cancel hc]]
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg p.le W.card)]
end Scales

namespace Scales
variable (s : Scales N l A) {U : Finset (Fin N)}
include s

lemma average_error (hc : S.card ≤ 6) (hs : 2 ≤ S.card)
    (hu : U.card = 3) (du : Disjoint U (Leading.vertices S)) :
    |X l S - mixed l S ∅ - corr l S U| ≤ 4096*(48*xcost A*(ν N*scale N l)) := by
  let V := Leading.vertices S
  let Q := (N.choose 3:ℝ)
  let f (T) := corr l S T - corr l S U
  have a : 0 < Q := by unfold Q; exact_mod_cast Nat.choose_pos s.n
  have ap := s.ap
  have vp := s.vp
  have sp := s.sp
  have eq : X l S - mixed l S ∅ - corr l S U = (∑ T ∈ triangles N, f T) / Q := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [corr,sum_sub_distrib,sum_const,nsmul_eq_mul,linear_zero s.n s.pp,
      show (triangles N).card = N.choose 3 by simp [triangles]]
    unfold X
    change _ / Q - _ - _ = _ / Q
    unfold Q at a ⊢
    simp only [sub_div,mul_div_cancel_left₀ _ a.ne',sub_zero]
  rw [eq,← sum_fiberwise_of_maps_to (g := fun T => T ∩ V) (t := V.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right),sum_div]
  have cap : V.powerset.card ≤ 4096 := by
    rw [card_powerset]
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show V.card ≤ 12 from
      (vertex_count S).trans (by omega))).trans (by decide)
  have xp : 0 ≤ xcost A := by unfold xcost; positivity
  suffices h : ∀ W ∈ V.powerset,
      |(∑ T ∈ triangles N with T ∩ V = W, f T)/Q| ≤ 48*xcost A*(ν N*scale N l) by
    simpa only [Nat.cast_ofNat] using sum_bound h cap (by positivity)
  intro W hW
  let R := (triangles N).filter fun T => T ∩ V = W
  rcases R.eq_empty_or_nonempty with e|⟨T,hT⟩
  · change |(∑ T ∈ R, f T)/Q| ≤ _
    rw [e,sum_empty,zero_div,abs_zero]
    positivity
  obtain ⟨a',b⟩ := mem_filter.mp hT
  have c := triangle_mem.mp a'
  have h' : W.card ≤ 3 := by rw [← b,← c]; exact card_le_card inter_subset_left
  have same (t) (ht : t ∈ R) : f t = f T := by
    obtain ⟨m,e⟩ := mem_filter.mp ht
    obtain ⟨σ,f',hσ⟩ := profile_perm V T t (b.trans e.symm) (c.trans (triangle_mem.mp m).symm)
    unfold f
    rw [← hσ,corr_fix f' c]
  change |(∑ t ∈ R, f t)/Q| ≤ _
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul,mul_div_right_comm,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (R.card:ℝ)/Q)]
  have est : |ν N^W.card * f T| ≤ xcost A*(ν N*scale N l) := by
    rw [← b]
    exact s.profile_estimate hc hs hu du c
  rw [abs_mul,abs_of_pos (pow_pos vp _)] at est
  apply (mul_le_mul_of_nonneg_right (s.profile_weight V W (mem_powerset.mp hW) h')
    (abs_nonneg _)).trans
  rw [mul_assoc,mul_assoc (48:ℝ) (xcost A)]
  exact mul_le_mul_of_nonneg_left est (by norm_num)

/-- The X average agrees with the fresh quadratic and cubic correlations.
The singleton case is handled exactly by X_correlation. -/
lemma x_approx (hc : S.card ≤ 6) (hs : 2 ≤ S.card)
    (hu : U.card = 3) (du : Disjoint U (Leading.vertices S)) :
    |X l S - Phi l S -
      (∑ F ∈ (edges U).powerset with 2 ≤ F.card, Phi l (S ∪ F))| ≤
        (4096*48*xcost A+45000000*A)*(ν N*scale N l) := by
  have a := s.average_error hc hs hu du
  have ds : Disjoint S (edges U) := by
    by_contra g
    have o := two_vertices _ _ g
    simp [disjoint_iff_inter_eq_empty.mp du] at o
  rw [disjoint_expand l ds] at a
  have b := s.mixed_sharp (disjoint_empty_right S) (by rw [card_empty]; omega) (by rw [card_empty]; omega)
  rw [union_empty] at b
  have c : (edges U).card = 3 := pairs_in _ hu
  let R := (edges U).powerset.filter fun F => 2 ≤ F.card
  have cap : R.card ≤ 8 := (card_filter_le ..).trans (by rw [card_powerset,c]; decide)
  have e (F) (hF : F ∈ R) : |mixed l S F-Phi l (S ∪ F)| ≤ 5000000*A*(ν N*omegaStep N l) := by
    have u := mem_powerset.mp (mem_filter.mp hF).1
    have := card_le_card u
    exact s.mixed_sharp (ds.mono_right u) (by omega) (by omega)
  have ap := s.ap
  have vp := s.vp
  have op := s.op
  have f := sum_bound e cap (by positivity)
  rw [sum_sub_distrib] at f
  norm_num only [Nat.cast_ofNat] at f
  unfold R at f
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp f,abs_le.mp b,abs_le.mp a,
    mul_le_mul_of_nonneg_left s.unit.1 ap.le]

lemma x_single {e : Pair N} : X l {e} = 0 := by
  have := s.next
  rw [X_correlation,single_phi (by have := s.n; omega) s.pp,mul_zero]
end Scales

def key (G : ESet N) : ℤ × ℤ :=
  if (Leading.vertices G).card != 3 then (0,0) else
  if G.card == 2 then (1,0) else (0,1)

def eval (q : ℝ) (z : ℤ × ℤ) := (z.1:ℝ)*(q/(1+q))+(z.2:ℝ)*(-q)
def alpha (q : ℝ) (G : ESet N) := eval q (key G)
def zeroth (G : ESet N) : ℝ := if G = ∅ then 1 else 0
def approx₁ (l : ℕ) (G : ESet N) := zeroth G + alpha (Loop.q N l) G*ν N
def approx₂ (l : ℕ) (G : ESet N) := approx₁ l G + value (Loop.q N l) (idx G)*ν N^2
def error (l : ℕ) (G : ESet N) := Phi l G - approx₂ l G

def src (G : ESet N) (T : Finset (Fin N)) : ℝ :=
  if G ⊆ edges T then (-1:ℝ)^G.card else 0

def change₁ (q : ℝ) (G : ESet N) (T : Finset (Fin N)) :=
  (-1:ℝ)^(edges T ∩ G).card *
    ∑ F ∈ (edges T).powerset, alpha q ((G \ edges T) ∪ F)

def old (G : ESet N) (u v : Fin N) := (univ \ {u,v}) ∩ Leading.vertices G

def changeSum (q : ℝ) (G : ESet N) (u v w : Fin N) :=
  ∑ x ∈ old G u v, (change₁ q G (tri u v x) - change₁ q G (tri u v w))

def source (G : ESet N) (u v : Fin N) :=
  ∑ x ∈ old G u v, src G (tri u v x)

variable {u v w : Fin N} {τ : ℝ}

lemma y_split (hn : 3 ≤ N) (l : ℕ) (G : ESet N)
    (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) (hw : w ∉ Leading.vertices G) :
    Y l G (pair u v a) =
      (∑ x ∈ old G u v, ν N*(summand l G (tri u v x) - summand l G (tri u v w))) +
        summand l G (tri u v w) := by
  let U := univ \ ({u,v} : Finset _)
  let f := fun x => summand l G (tri u v x)
  have sc : (U.card:ℝ) = (N:ℝ)-2 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair a,
      Nat.cast_sub (by omega)]
    norm_num
  have n : (3:ℝ) ≤ N := by exact_mod_cast hn
  have nz : (N:ℝ)-2 ≠ 0 := by linarith
  have eq : Y l G (pair u v a) - main l G a b c =
      (∑ x ∈ U ∩ Leading.vertices G, ν N*(f x - f w)) + (f w - main l G a b c) := by
    have e : (∑ x ∈ U ∩ Leading.vertices G, ν N*(f x-f w)) = ∑ x ∈ U, ν N*(f x-f w) := by
      apply sum_subset inter_subset_left
      intro x hx ho
      have xg : x ∉ Leading.vertices G := fun h => ho (mem_inter.mpr ⟨hx,h⟩)
      simp [U] at hx
      let σ := Equiv.swap x w
      have ht : (tri u v x).map σ.toEmbedding = tri u v w := by
        simp [tri,σ,Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.1) b,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2) c]
      have heq : f x = f w := by
        unfold f
        rw [← ht,summand_eq _ (show (tri u v x).card = 3 from card_triple a (Ne.symm hx.1) (Ne.symm hx.2)),
          summand_eq _ (by rw [card_map]; exact card_triple a (Ne.symm hx.1) (Ne.symm hx.2)),
          sum_filter,sum_filter,← Equiv.sum_comp (perm σ (l+1)) (fun P : Level N (l+1) =>
            if (tri u v x).map σ.toEmbedding ∈ P.val then mon (density N (l+1)) G P else 0)]
        congr 1
        apply sum_congr rfl
        intro P _
        have fix (r) (hr : r ∈ Leading.vertices G) : σ r = r :=
          Equiv.swap_apply_of_ne_of_ne (fun e => xg (e ▸ hr)) (fun e => hw (e ▸ hr))
        have mm : (tri u v x).map σ.toEmbedding ∈ (perm σ (l+1) P).val ↔
            tri u v x ∈ P.val := map_mem_relabel σ
        simp only [mm,mon_fix fix]
      rw [heq,sub_self,mul_zero]
    rw [e,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sc,Y_sum l G a,ν]
    unfold f U
    field_simp
    ring
  unfold old
  unfold U f at eq
  linear_combination eq

def Early (N l : ℕ) (A τ : ℝ) :=
  ∀ G : ESet N, G.card ≤ 9 → |Phi l G - approx₁ l G| ≤ A*τ

lemma source_eq (G : ESet N) (T : Finset (Fin N)) :
    (-1:ℝ)^(edges T ∩ G).card * (∑ F ∈ (edges T).powerset, zeroth ((G \ edges T) ∪ F)) =
      src G T := by
  rw [sum_eq_single ∅]
  · by_cases a : G ⊆ edges T
    · simp [src,zeroth,a,sdiff_eq_empty_iff_subset.mpr a]
    simp [src,zeroth,a,sdiff_eq_empty_iff_subset]
  · intro F _ ne
    simp [zeroth,ne]
  simp

lemma sum_first (l : ℕ) (G : ESet N) (T : Finset (Fin N)) :
    (-1:ℝ)^(edges T ∩ G).card * (∑ F ∈ (edges T).powerset, approx₁ l ((G \ edges T) ∪ F)) =
      src G T + change₁ (Loop.q N l) G T*ν N := by
  simp only [approx₁,sum_add_distrib,← sum_mul,mul_add,source_eq,change₁,mul_assoc]

namespace Scales
variable (s : Scales N l A)
include s

lemma mixed_single {e : Pair N} : mixed l {e} ∅ = omegaStep N l := by
  have := s.ne
  rw [← insert_empty_eq,mix_step s.n s.pp (notMem_empty e) (notMem_empty e),
    mixed_empty,mixed_empty,insert_empty_eq,single_phi (by have := s.n; omega) s.hp,
    empty_phi]
  ring

lemma coarse_shift (hd : Disjoint S F) (hc : S.card+F.card ≤ 9) :
    |mixed l S F - Phi l (S ∪ F)| ≤ (5000000*A)*omegaStep N l := by
  have ap := s.ap
  have op := s.op
  by_cases h : 2 ≤ S.card+F.card
  · exact (s.mixed_sharp hd h hc).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left op s.vu) (by positivity))
  rcases S.eq_empty_or_nonempty with e|e
  · rw [e,mixed_empty,empty_union,sub_self,abs_zero]
    positivity
  have c := card_pos.mpr e
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have := s.ne
  rw [card_singleton] at h
  rw [card_eq_zero.mp (show F.card = 0 by omega),union_empty,s.mixed_single,
    single_phi (by have := s.n; omega) s.hp,sub_zero,abs_of_nonneg op]
  exact le_mul_of_one_le_left op (by linarith [s.one])

lemma special (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hc : G.card ≤ 6) {T : Finset (Fin N)} (ht : T.card = 3) :
    |summand l G T - (src G T + change₁ (Loop.q N l) G T*ν N)| ≤
      40000008*A*τ := by
  rw [← sum_first,expand,← mul_sub,← sum_sub_distrib,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have a := s.ap
  have p := s.sp.trans_le lo
  have o : omegaStep N l ≤ τ := (le_add_of_nonneg_left (sq_nonneg _)).trans lo
  have e : (edges T).card = 3 := pairs_in _ ht
  apply le_trans (b := (↑(8:ℕ):ℝ)*(5000001*A*τ))
  · apply sum_bound _ (by rw [card_powerset,e]; decide) (by positivity)
    intro F hF
    have f := mem_powerset.mp hF
    have c := card_le_card f
    have r := card_le_card (sdiff_subset (s := G) (t := edges T))
    have d : Disjoint (G \ edges T) F :=
      disjoint_left.mpr fun _ u v => (Finset.mem_sdiff.mp u).2 (f v)
    have h := s.coarse_shift d (by omega)
    have k := early ((G \ edges T) ∪ F) (by rw [card_union_of_disjoint d]; omega)
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h,abs_le.mp k,mul_le_mul_of_nonneg_left o a.le]
  push_cast
  exact le_of_eq (by ring)

def singletonTerm (G : ESet N) (o : ℝ) : ℝ := if G.card = 1 then o else 0

lemma fresh_sum (hc : G.card ≤ 6) (hg : 1 ≤ G.card) {T : Finset (Fin N)} (ht : T.card = 3)
    (hd : Disjoint G (edges T)) :
    |summand l G T - ((∑ F ∈ (edges T).powerset, Phi l (G ∪ F)) +
      singletonTerm G (omegaStep N l))| ≤ 40000000*A*(ν N*scale N l) := by
  have e : (edges T).card = 3 := pairs_in _ ht
  have ad : (∑ F ∈ (edges T).powerset, (if F = ∅ then singletonTerm G (omegaStep N l) else 0)) =
      singletonTerm G (omegaStep N l) := by simp
  rw [expand,disjoint_iff_inter_eq_empty.mp hd.symm,card_empty,pow_zero,one_mul,
    sdiff_eq_self_of_disjoint hd,← ad,← sum_add_distrib,← sum_sub_distrib]
  have p := s.vp
  have a := s.ap
  have o := s.op
  apply le_trans (b := (↑(8:ℕ):ℝ)*(5000000*A*(ν N*omegaStep N l)))
  · apply sum_bound _ (by rw [card_powerset,e]; decide) (by positivity)
    intro F hF
    have f := mem_powerset.mp hF
    have c := card_le_card f
    by_cases h : 2 ≤ G.card+F.card
    · have z : (if F = ∅ then singletonTerm G (omegaStep N l) else 0) = 0 := by
        split
        · subst F
          rw [card_empty] at h
          simp [singletonTerm,show G.card ≠ 1 by omega]
        rfl
      rw [z,add_zero]
      exact s.mixed_sharp (hd.mono_right f) h (by omega)
    have := s.ne
    have z : G.card = 1 := by omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp z
    rw [card_eq_zero.mp (show F.card = 0 by omega),s.mixed_single,union_empty,
      single_phi (by have := s.n; omega) s.hp]
    simp [singletonTerm]
    positivity
  push_cast
  linarith [mul_le_mul_of_nonneg_left s.unit.1 a.le]
end Scales

def freshPart (l : ℕ) (G : ESet N) (u v w : Fin N) :=
  ∑ F ∈ (edges (tri u v w)).powerset, Phi l (G ∪ F)

lemma Scales.y_approx (s : Scales N l A) (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ Leading.vertices G) :
    |Y l G (pair u v a) - (freshPart l G u v w + Scales.singletonTerm G (omegaStep N l) +
      source G u v*ν N + changeSum (Loop.q N l) G u v w*ν N^2)| ≤
        1000000000*A*(ν N*τ) := by
  have hd : Disjoint G (edges (tri u v w)) := by
    rw [tri_edges a b c]
    simp [he,fresh hw b,fresh hw c]
  have zero : src G (tri u v w) = 0 := by
    apply ite_eq_right
    intro sub
    obtain ⟨e,m⟩ := card_pos.mp hg
    exact disjoint_left.mp hd m (sub m)
  have ht : (tri u v w).card = 3 := card_triple a b c
  have f := s.fresh_sum (by omega : G.card ≤ 6) hg ht hd
  have y := s.special lo early (by omega : G.card ≤ 6) ht
  rw [zero,zero_add] at y
  have p := s.vp
  have ap := s.ap
  have tp := s.sp.trans_le lo
  let g (x) := ν N*(summand l G (tri u v x)-summand l G (tri u v w)) -
      (src G (tri u v x)*ν N +
      (change₁ (Loop.q N l) G (tri u v x)-change₁ (Loop.q N l) G (tri u v w))*ν N^2)
  have e (x) (hx : x ∈ old G u v) : |g x| ≤ 80000016*A*(ν N*τ) := by
    have m := (mem_inter.mp hx).1
    simp at m
    have x' := s.special lo early (by omega : G.card ≤ 6)
      (show (tri u v x).card = 3 from card_triple a (Ne.symm m.1) (Ne.symm m.2))
    have j := abs_le.mp x'
    have k := abs_le.mp y
    unfold g
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_left j.1 p.le,
      mul_le_mul_of_nonneg_left j.2 p.le,mul_le_mul_of_nonneg_left k.1 p.le,
      mul_le_mul_of_nonneg_left k.2 p.le]
  have cap : (old G u v).card ≤ 10 :=
    (card_le_card inter_subset_right).trans ((vertex_count G).trans (by omega))
  have d := sum_bound e cap (by positivity)
  unfold g at d
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul] at d
  norm_num only [Nat.cast_ofNat] at d
  rw [y_split s.n l G a b c hw]
  unfold source changeSum freshPart
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp d,abs_le.mp f,
    mul_le_mul_of_nonneg_left lo (mul_pos ap p).le,show 0 ≤ A*ν N*τ by positivity]

lemma enumerate {α : Type} [DecidableEq α] {a b c : α}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : Finset α → ℝ) :
    (∑ T ∈ ({a,b,c} : Finset α).powerset, f T) =
      f ∅ + f {a}+f {b}+f {c}+f {a,b}+f {a,c}+f {b,c}+f {a,b,c} := by
  rw [sum_powerset_insert (by simp [ab,ac]),sum_powerset_insert (by simp [bc]),
    sum_powerset_insert (by simp [bc])]
  simp only [← insert_empty_eq, sum_powerset_insert (notMem_empty c),powerset_empty,sum_insert (notMem_empty _),sum_empty,add_zero]
  ring

namespace Encoding

variable {f : Fin N ↪ ℕ} {g : SecondOrder.Graph}

lemma Codes.fix (h : Codes f G g) (σ : Equiv.Perm ℕ)
    (hs : ∀ x ∈ Leading.vertices G, σ (f x) = f x) :
    Codes (f.trans σ.toEmbedding) G g := by
  refine ⟨h.1,?_⟩
  rw [← h.2]
  apply image_congr
  intro i hi
  obtain ⟨x,y,e,rfl⟩ := as_pair i
  have a := hs x (mem_biUnion.mpr ⟨_,hi,by simp [pair]⟩)
  have b := hs y (mem_biUnion.mpr ⟨_,hi,by simp [pair]⟩)
  simp [pair_label,a,b]

lemma Codes.extend (h : Codes f G g) (L : Finset ℕ)
    (cap : (Leading.vertices G).card + L.card ≤ N) :
    ∃ u : Fin N ↪ ℕ, Codes u G g ∧ ∀ a ∈ L, ∃ x, u x = a := by
  induction L using Finset.induction_on with
  | empty => exact ⟨f,h,by simp⟩
  | @insert a L hn ih =>
    rw [card_insert_of_notMem hn] at cap
    obtain ⟨u,hg,v⟩ := ih (by omega)
    by_cases p : ∃ x, u x = a
    · exact ⟨u,hg,fun b hb => (mem_insert.mp hb).elim (fun e => e.symm ▸ p) (v b)⟩
    push Not at p
    let T := (Leading.vertices G).image u ∪ L
    have c : T.card < (univ.image u).card := by
      rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin]
      have b := card_union_le ((Leading.vertices G).image u) L
      rw [card_image_of_injective _ u.injective] at b
      unfold T
      omega
    obtain ⟨b,hb,nb⟩ := exists_mem_notMem_of_card_lt_card c
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    let σ := Equiv.swap (u x) a
    have fix (y) (hy : u y ∈ T) : σ (u y) = u y :=
      Equiv.swap_apply_of_ne_of_ne (fun e => nb (e ▸ hy)) (p y)
    refine ⟨_,hg.fix σ (fun y hy => fix y (mem_union_left _ (mem_image_of_mem _ hy))),?_⟩
    intro b m
    rcases mem_insert.mp m with rfl|b'
    · exact ⟨x,Equiv.swap_apply_left ..⟩
    obtain ⟨y,rfl⟩ := v b b'
    exact ⟨y,fix _ (mem_union_right _ b')⟩

lemma Codes.low (h : Codes f G g) (hg : g ∈ representatives) {i : Fin N}
    (hi : i ∈ Leading.vertices G) : f i < 12 := by
  have hx : f i ∈ (SecondOrder.vertices g).toFinset := h.verts ▸ mem_image_of_mem f hi
  obtain ⟨e,he,a⟩ := vertex_mem.mp (List.mem_toFinset.mp hx)
  have := (size_info (g := g) (by simp [types,hg])).2 e he
  omega

lemma Codes.key_eq (h : Codes f G g) : key G = SecondOrder.first g := by
  have c := congrArg Finset.card h.verts
  rw [card_image_of_injective _ f.injective,List.toFinset_card_of_nodup (verts_nodup _)] at c
  rw [key,SecondOrder.first,c,h.len]

lemma Codes.add_pair (h : Codes f G g) (a : u ≠ v) (he : pair u v a ∉ G) :
    Codes f (insert (pair u v a) G) (edge (f u) (f v) :: g) := by
  simpa only [pair_label] using h.add he

lemma Codes.ordered (h : Codes f G g) {e : Edge} (he : e ∈ g) : e.1 < e.2 := by
  rw [← List.mem_toFinset,← h.2] at he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact label_lt f i

def cut (g : SecondOrder.Graph) (a b c : Edge) :=
  g.filter fun e => e != a && e != b && e != c

lemma Codes.remove (h : Codes f G g) (i j k : Pair N) :
    Codes f (G \ {i,j,k}) (cut g (label f i) (label f j) (label f k)) := by
  refine ⟨h.1.filter _,?_⟩
  ext e
  rw [List.mem_toFinset,cut,List.mem_filter,← List.mem_toFinset,← h.2]
  simp only [Bool.and_eq_true,bne_iff_ne,mem_image,Finset.mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,⟨hx,ne⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,⟨(label_inj f).ne (by tauto),(label_inj f).ne (by tauto)⟩,
      (label_inj f).ne (by tauto)⟩
  rintro ⟨⟨x,hx,rfl⟩,⟨a,b⟩,c⟩
  exact ⟨x,⟨hx,by grind⟩,rfl⟩

lemma old_map (h : Codes f G g) (u v : Fin N) :
    (old G u v).image f =
      ((SecondOrder.vertices g).filter fun x => x != f u && x != f v).toFinset := by
  ext e
  rw [List.mem_toFinset,List.mem_filter,← List.mem_toFinset,← h.verts]
  simp only [old,Bool.and_eq_true,bne_iff_ne,mem_image,mem_inter,Finset.mem_sdiff,mem_univ,
    mem_insert,mem_singleton,true_and]
  constructor
  · rintro ⟨x,⟨ne,hx⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,f.injective.ne (by tauto),f.injective.ne (by tauto)⟩
  rintro ⟨⟨x,hx,rfl⟩,a,b⟩
  exact ⟨x,⟨by grind,hx⟩,rfl⟩

lemma key_zero (hc : 3 < G.card) : key G = (0,0) := by
  have n : (Leading.vertices G).card ≠ 3 := by
    intro h
    have sub : G ⊆ edges (Leading.vertices G) := fun i hi =>
      edges_mem.mpr (fun _ u => mem_biUnion.mpr ⟨_,hi,u⟩)
    have b := card_le_card sub
    rw [show (edges (Leading.vertices G)).card = 3 from pairs_in _ h] at b
    omega
  simp [key,n]

lemma eval_add (q : ℝ) (a b : ℤ × ℤ) : eval q (a+b) = eval q a + eval q b := by
  simp [eval]; ring
lemma eval_neg (q : ℝ) (a : ℤ × ℤ) : eval q (-a) = -eval q a := by
  simp [eval]; ring
lemma eval_sub (q : ℝ) (a b : ℤ × ℤ) : eval q (a-b) = eval q a - eval q b := by
  rw [sub_eq_add_neg,eval_add,eval_neg,sub_eq_add_neg]

lemma eval_sum {α : Type} [DecidableEq α] (q : ℝ) (L : List α) (nd : L.Nodup)
    (f : α → ℤ × ℤ) :
    eval q (L.map f).sum = ∑ i ∈ L.toFinset, eval q (f i) := by
  induction L with
  | nil => simp [eval]
  | cons a L ih =>
    simp only [List.nodup_cons] at nd
    rw [List.toFinset_cons,sum_insert (by simpa using nd.1),List.map_cons,List.sum_cons,
      eval_add,ih nd.2]

lemma sign (k : ℕ) (x : ℤ × ℤ) (q : ℝ) :
    (-1:ℝ)^k*eval q x = eval q (if k%2 = 0 then x else -x) := by
  rw [show (-1:ℝ)^k = (-1:ℝ)^(k%2) by
    nth_rw 1 [← Nat.mod_add_div k 2]
    simp [pow_add,pow_mul]]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with a|a <;> simp [a,eval_neg]
end Encoding

namespace Encoding
variable {f : Fin N ↪ ℕ} {g : SecondOrder.Graph}

def dsum (g : SecondOrder.Graph) (x y : ℕ) :=
  (((SecondOrder.vertices g).filter fun u => u != x && u != y).map fun u =>
    delta g x y u - delta g x y 70).sum

def isrc (g : SecondOrder.Graph) (x y z : ℕ) : ℤ :=
  if (cut g (edge x y) (edge x z) (edge y z)).length = 0 then (-1)^g.length else 0

def isum (g : SecondOrder.Graph) (x y : ℕ) :=
  (((SecondOrder.vertices g).filter fun u => u != x && u != y).map (isrc g x y)).sum

def W₀ : SecondOrder.Graph := [(71,72),(72,73)]
def T₀ : SecondOrder.Graph := (71,73)::W₀

def test (h : SecondOrder.Graph) (e : Edge) :=
  let g := h.erase e
  let a := (e.1,70)
  let b := (e.2,70)
  let j := SecondOrder.first h
  let k := SecondOrder.first (a::g) + SecondOrder.first (b::g)
  let t := isum g e.1 e.2
  j.1-j.2+t == 0 && -j.2+k.1-k.2+t == 0 && k.2 == 0 &&
    [a::h,b::h,a::b::g,a::b::h,W₀++g,T₀++g,W₀++h,T₀++h].all
      (fun s => SecondOrder.first s == (0,0)) &&
    (g.length != 1 || (index (W₀++g) == 0 && index (T₀++g) == 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
lemma checked : representatives.all (fun h => h.all (test h)) = true := by decide +kernel

lemma change_eq (h : Codes f G g) (q : ℝ) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    change₁ q G (tri u v w) = eval q (delta g (f u) (f v) (f w)) := by
  let i := pair u v a
  let j := pair u w b
  let k := pair v w c
  let R := G \ {i,j,k}
  let r := cut g (label f i) (label f j) (label f k)
  have hr : Codes f R r := h.remove i j k
  obtain ⟨ij,ik,jk⟩ := pair_diff a b c
  have hi : i ∉ R := by simp [R]
  have hj : j ∉ R := by simp [R]
  have hk : k ∉ R := by simp [R]
  have e : (edges (tri u v w) ∩ G).card = g.length-r.length := by
    rw [h.len,hr.len,tri_edges a b c,inter_comm]
    have := card_sdiff_add_card_inter G ({i,j,k} : ESet N)
    change (G ∩ {i,j,k}).card = G.card - (G \ {i,j,k}).card
    omega
  rw [change₁,e,tri_edges a b c,enumerate ij ik jk]
  change (-1:ℝ)^(g.length-r.length) * (alpha q (R ∪ ∅) + alpha q (R ∪ {i}) +
    alpha q (R ∪ {j}) + alpha q (R ∪ {k}) + alpha q (R ∪ {i,j}) +
    alpha q (R ∪ {i,k}) + alpha q (R ∪ {j,k}) + alpha q (R ∪ {i,j,k})) = _
  change i ≠ j at ij
  change i ≠ k at ik
  change j ≠ k at jk
  simp only [alpha,← insert_empty_eq,union_insert,union_empty]
  by_cases d : r.length > 3
  · have z (F : ESet N) (sub : R ⊆ F) : key F = (0,0) :=
      key_zero ((hr.len ▸ d : 3 < R.card).trans_le (card_le_card sub))
    have p : (g.filter fun e => e != edge (f u) (f v) && e != edge (f u) (f w) &&
        e != edge (f v) (f w)).length > 3 := by
      simpa only [r,cut,i,j,k,pair_label] using d
    simp only [z R Subset.rfl,z _ (subset_insert _ R),
      z _ ((subset_insert _ R).trans (subset_insert _ _)),
      z _ (((subset_insert _ R).trans (subset_insert _ _)).trans (subset_insert _ _))]
    simp [delta,p,eval]
  have p : ¬(g.filter fun e => e != edge (f u) (f v) && e != edge (f u) (f w) &&
      e != edge (f v) (f w)).length > 3 := by
    simpa only [r,cut,i,j,k,pair_label] using d
  rw [hr.key_eq,(hr.add hi).key_eq,(hr.add hj).key_eq,(hr.add hk).key_eq,
    ((hr.add hj).add (e := i) (by simp [ij,hi])).key_eq,
    ((hr.add hk).add (e := i) (by simp [ik,hi])).key_eq,
    ((hr.add hk).add (e := j) (by simp [jk,hj])).key_eq,
    (((hr.add hk).add (e := j) (by simp [jk,hj])).add (e := i) (by simp [ij,ik,hi])).key_eq]
  simp only [← eval_add,sign,r,cut,i,j,k,pair_label,delta,p,↓reduceIte,beq_iff_eq]

lemma change_total (h : Codes f G g) (q : ℝ) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (fw : f w = 70) : changeSum q G u v w = eval q (dsum g (f u) (f v)) := by
  rw [dsum,eval_sum _ _ ((verts_nodup g).filter _),← old_map h,sum_image f.injective.injOn]
  apply sum_congr rfl
  intro x hx
  simp [old] at hx
  rw [change_eq h q a (Ne.symm hx.1.1) (Ne.symm hx.1.2),change_eq h q a b c,fw,eval_sub]

lemma src_total (h : Codes f G g) (a : u ≠ v) :
    source G u v = (isum g (f u) (f v) : ℝ) := by
  have aux (L : List ℕ) (nd : L.Nodup) (p : ℕ → ℤ) :
      ((L.map p).sum : ℝ) = ∑ i ∈ L.toFinset, (p i : ℝ) := by
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.nodup_cons] at nd
      rw [List.toFinset_cons,sum_insert (by simpa using nd.1),List.map_cons,List.sum_cons,
        Int.cast_add,ih nd.2]
  rw [isum,aux _ ((verts_nodup g).filter _),← old_map h,sum_image f.injective.injOn]
  apply sum_congr rfl
  intro x hx
  simp [old] at hx
  have b := (Ne.symm hx.1.1)
  have c := (Ne.symm hx.1.2)
  have d := (h.remove (pair u v a) (pair u x b) (pair v x c)).len
  simp only [pair_label] at d
  simp [src,isrc,tri_edges a b c,d,h.len,sdiff_eq_empty_iff_subset]
end Encoding


variable {B : ℝ} {f : Fin N ↪ ℕ} {g : SecondOrder.Graph}

def High (N l m : ℕ) (B τ : ℝ) :=
  ∀ S : ESet N, m < S.card → S.card ≤ 9 → |error l S| ≤ B*(ν N*τ)

lemma High.get (H : High N l m B τ) (hs : m < S.card) (hc : S.card ≤ 9)
    (h : Codes f S g) (k : SecondOrder.first g = (0,0)) :
    |Phi l S - phi₂ (Loop.q N l) g * ν N^2| ≤ B*(ν N*τ) := by
  have ne : S ≠ ∅ := card_pos.mp (by omega) |>.ne_empty
  simpa [error,approx₂,approx₁,zeroth,ne,alpha,h.key_eq,k,eval,h.idx_eq,phi₂] using H S hs hc

def Xval (q : ℝ) (g : SecondOrder.Graph) := 3*phi₂ q (W₀++g)+phi₂ q (T₀++g)

structure Labels (f : Fin N ↪ ℕ) (G : ESet N) (g : SecondOrder.Graph) : Prop where
  codeG : Codes f G g
  lo : ∀ x ∈ Leading.vertices G, f x < 12
  avail : ∀ i ∈ ({71,72,73} : Finset ℕ), ∃ x, f x = i

lemma Labels.extra (lab : Labels f G g) (H : High N l m B τ)
    (hs : m ≤ G.card+1) (hc : G.card ≤ 6)
    (k : SecondOrder.first (W₀++g) = (0,0)) (t : SecondOrder.first (T₀++g) = (0,0)) :
    ∃ U : Finset (Fin N), U.card = 3 ∧ Disjoint U (Leading.vertices G) ∧
      |(∑ F ∈ (edges U).powerset with 2 ≤ F.card, Phi l (G ∪ F)) -
        Xval (Loop.q N l) g*ν N^2| ≤ 4*B*(ν N*τ) := by
  obtain ⟨x,hx⟩ := lab.avail 71 (by decide)
  obtain ⟨y,hy⟩ := lab.avail 72 (by decide)
  obtain ⟨z,hz⟩ := lab.avail 73 (by decide)
  have a : x ≠ y := fun e => by subst y; omega
  have b : x ≠ z := fun e => by subst z; omega
  have c : y ≠ z := fun e => by subst z; omega
  have fr (i) (h : 70 < f i) : i ∉ Leading.vertices G := fun m => by have := lab.lo i m; omega
  have fy := fr y (by omega)
  have fz := fr z (by omega)
  refine ⟨tri x y z,card_triple a b c,by simp [tri,fr x (by omega),fy,fz],?_⟩
  let i := pair x y a
  let j := pair x z b
  let r := pair y z c
  obtain ⟨ij,ir,jr⟩ := pair_diff a b c
  change i ≠ j at ij
  change i ≠ r at ir
  change j ≠ r at jr
  have ni : i ∉ G := fresh fy a
  have nj : j ∉ G := fresh fz b
  have nr : r ∉ G := fresh fz c
  have d : Codes f (insert i (insert r G)) (W₀++g) := by
    simpa only [i,r,pair_label,hx,hy,hz,W₀,List.cons_append,List.nil_append,
      show edge 71 72 = (71,72) from rfl, show edge 72 73 = (72,73) from rfl] using
      (lab.codeG.add nr).add (e := i) (by simp [ir,ni])
  have dt : Codes f (insert j (insert i (insert r G))) (T₀++g) := by
    simpa only [j,pair_label,hx,hz,T₀,List.cons_append,show edge 71 73 = (71,73) from rfl]
      using d.add (e := j) (by simp [ij.symm,jr,nj])
  have swap (a b : ℕ) (ha : 70 ≤ a) (hb : 70 ≤ b) :
      Codes (f.trans (Equiv.swap a b).toEmbedding) G g := by
    apply lab.codeG.fix
    intro w hw
    have := lab.lo _ hw
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e : Codes (f.trans (Equiv.swap 71 72).toEmbedding) (insert i (insert j G)) (W₀++g) := by
    have h := ((swap 71 72 (by decide) (by decide)).add nj).add (e := i) (by simp [ij,ni])
    simp only [i,j,pair_label,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hx,hy,hz] at h
    exact h
  have o : Codes (f.trans (Equiv.swap 72 73).toEmbedding) (insert j (insert r G)) (W₀++g) := by
    have h := ((swap 72 73 (by decide) (by decide)).add nr).add (e := j) (by simp [jr,nj])
    simp only [j,r,pair_label,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,hx,hy,hz] at h
    exact h
  have ci : (insert i (insert j G)).card = G.card+2 := by simp [ij,ni,nj]
  have cj : (insert i (insert r G)).card = G.card+2 := by simp [ir,ni,nr]
  have cr : (insert j (insert r G)).card = G.card+2 := by simp [jr,nj,nr]
  have ct : (insert j (insert i (insert r G))).card = G.card+3 := by
    rw [card_insert_of_notMem (by simp [ij.symm,jr,nj]),cj]
  have er := H.get (by omega) (by omega) e k
  have dr := H.get (by omega) (by omega) d k
  have o' := H.get (by omega) (by omega) o k
  have dt' := H.get (by omega) (by omega) dt t
  rw [tri_edges a b c,sum_filter,enumerate ij ir jr]
  simp only [card_empty,card_singleton,card_pair ij,card_pair ir,card_pair jr,card_triple ij ir jr,
    show ¬2 ≤ 0 by decide,show ¬2 ≤ 1 by decide,le_refl,show 2 ≤ 3 by decide,↓reduceIte]
  simp only [← insert_empty_eq,union_insert,union_empty]
  rw [insert_comm i j (insert r G)]
  unfold Xval
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp er,abs_le.mp dr,abs_le.mp o',abs_le.mp dt']


def xerr (A B : ℝ) := 4096*48*xcost A+45000000*A+4*B
def yerr (A B : ℝ) := 1000000000*A+4*B+(A+5)
def cost (A B : ℝ) := 4*xerr A B+yerr A B+6000000000*A

namespace Scales
variable (s : Scales N l A)
include s

lemma x_eval (lab : Labels f G g) (H : High N l m B τ) (bp : 0 ≤ B) (lo : scale N l ≤ τ)
    (hs : m ≤ G.card+1) (ha : 1 ≤ G.card) (hc : G.card ≤ 6)
    (k : SecondOrder.first (W₀++g) = (0,0)) (t : SecondOrder.first (T₀++g) = (0,0))
    (sg : g.length = 1 → index (W₀++g) = 0 ∧ index (T₀++g) = 0) :
    |X l G-Phi l G-Xval (Loop.q N l) g*ν N^2| ≤ xerr A B*(ν N*τ) ∧
    |X l G| ≤ 100000000*A*ν N + xerr A B*(ν N*τ) := by
  have ap := s.ap
  have vp := s.vp
  have tp := s.sp.trans_le lo
  have p : 0 ≤ xerr A B*(ν N*τ) := by unfold xerr xcost; positivity
  by_cases u : G.card = 1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp u
    have := s.ne
    obtain ⟨d,b⟩ := sg (lab.codeG.len.trans u)
    rw [s.x_single,single_phi (by have := s.n; omega) s.hp,Xval,phi₂,phi₂,d,b]
    norm_num [value]
    exact ⟨p,by positivity⟩
  obtain ⟨U,hU,du,w⟩ := lab.extra H hs hc k t
  have a := s.x_approx hc (by omega) hU du
  have c : 0 ≤ 4096*48*xcost A+45000000*A := by unfold xcost; positivity
  have d := a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo vp.le) c)
  have y : |∑ F ∈ (edges U).powerset with 2 ≤ F.card, Phi l (G ∪ F)| ≤
      (↑(8:ℕ):ℝ)*(A*ν N) := by
    apply sum_bound _ ((card_filter_le ..).trans (by rw [card_powerset,show (edges U).card = 3 from pairs_in _ hU]; decide))
      (by positivity)
    intro F h
    have := (card_le_card (mem_powerset.mp (mem_filter.mp h).1)).trans_eq (pairs_in _ hU)
    apply s.first
    · exact ha.trans (card_le_card subset_union_left)
    exact (card_union_le ..).trans (by omega)
  push_cast at y
  unfold xerr
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [abs_le.mp d,abs_le.mp w,abs_le.mp y,abs_le.mp (s.first G ha (by omega)),
      mul_pos ap vp,show 0 ≤ B*(ν N*τ) by positivity]

lemma y_small (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ Leading.vertices G) :
    |Y l G (pair u v a)| ≤ 100000000*A*ν N := by
  have ap := s.ap
  have vp := s.vp
  have all (T : Finset (Fin N)) (ht : T.card = 3) :
      |summand l G T| ≤ 8*(4^9*A) := by
    rw [expand,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have e : (edges T).card = 3 := pairs_in _ ht
    apply le_trans (b := (↑(8:ℕ):ℝ)*(4^9*A)) _ (by norm_num)
    apply sum_bound _ (by rw [card_powerset,e]; decide) (by positivity)
    intro F hF
    have f := mem_powerset.mp hF
    have := card_le_card f
    have := card_le_card (sdiff_subset (s := G) (t := edges T))
    exact s.shifted_coarse (disjoint_left.mpr fun _ u v => (Finset.mem_sdiff.mp u).2 (f v)) (by omega)
  have ht : (tri u v w).card = 3 := card_triple a b c
  have hd : Disjoint G (edges (tri u v w)) := by
    rw [tri_edges a b c]
    simp [he,fresh hw b,fresh hw c]
  have z : |summand l G (tri u v w)| ≤ (↑(8:ℕ):ℝ)*(4^9*(A*ν N)) := by
    rw [expand,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sdiff_eq_self_of_disjoint hd]
    have e : (edges (tri u v w)).card = 3 := pairs_in _ ht
    apply sum_bound _ (by rw [card_powerset,e]; decide) (by positivity)
    intro F hF
    have f := mem_powerset.mp hF
    have := card_le_card f
    exact s.mixed_small (hd.mono_right f) (by omega) (by omega)
  have cap : (old G u v).card ≤ 10 :=
    (card_le_card inter_subset_right).trans ((vertex_count G).trans (by omega))
  have d (x) (hx : x ∈ old G u v) :
      |ν N*(summand l G (tri u v x)-summand l G (tri u v w))| ≤ ν N*(16*(4^9*A)) := by
    simp [old] at hx
    rw [abs_mul,abs_of_pos vp]
    apply mul_le_mul_of_nonneg_left _ vp.le
    apply (abs_sub ..).trans
    have t : (tri u v x).card = 3 := card_triple a (Ne.symm hx.1.1) (Ne.symm hx.1.2)
    linarith only [all _ t,all _ ht]
  have r := sum_bound d cap (by positivity)
  push_cast at r z
  rw [y_split s.n l G a b c hw]
  apply (abs_add_le ..).trans
  linarith only [r,z,mul_pos ap vp]

lemma singleton (lo : scale N l ≤ τ) :
    |singletonTerm G (omegaStep N l) -
      (6*(↑(if G.card = 1 then 1 else 0 : ℕ):ℝ)/(1-Loop.q N l))*ν N^2| ≤
      (A+5)*(ν N*τ) := by
  have ap := s.ap
  have vp := s.vp
  have tp := s.sp.trans_le lo
  by_cases k : G.card = 1
  · simp only [singletonTerm,k,↓reduceIte,Nat.cast_one,mul_one,Loop.q,sub_sub_cancel]
    have h := s.hp
    have j := s.pp
    have op := s.op
    have u := s.vu
    have a : |1-den N| ≤ 5*ν N := by
      unfold den
      apply abs_le.mpr
      constructor <;> nlinarith
    have e : 6/density N l*ν N^2 = den N*stepSize N/density N l := by
      rw [Leading.clear s.n]; ring
    have p : omegaStep N l*density N (l+1) = stepSize N := by
      rw [omega_eq,div_mul_cancel₀ _ j.ne']
    have r : stepSize N/density N l ≤ omegaStep N l :=
      (div_le_iff₀ h).mpr (p.ge.trans (mul_le_mul_of_nonneg_left (by linarith [(densities N l).1,s.step]) op))
    have r0 := div_nonneg s.step.le h.le
    have b : omegaStep N l - 6/density N l*ν N^2 =
        (omegaStep N l+(1-den N))*(stepSize N/density N l) := by
      rw [e]
      field_simp
      linear_combination p - omegaStep N l * (densities N l).1
    rw [b,abs_mul,abs_of_nonneg r0]
    apply (mul_le_mul ((abs_add_le ..).trans (add_le_add ((abs_of_nonneg op).le.trans s.ov) a))
      (r.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans lo)) r0 (by positivity)).trans
    exact le_of_eq (by ring)
  simp only [singletonTerm,k,↓reduceIte,Nat.cast_zero,mul_zero,zero_div,zero_mul,sub_zero,abs_zero]
  positivity
end Scales


lemma bounded_mul {x y C : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (e : |y| ≤ C) :
    |x*y| ≤ C := by
  rw [abs_mul,abs_of_nonneg a]
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans e

lemma Scales.combine (s : Scales N l A) (lo : scale N l ≤ τ)
    {x z y g h i j r t d k : ℝ}
    (loopEq : Loop.q N (l+1)*x - density N (l+1)*z = Loop.q N (l+1)*y)
    (gEq : |x-g-r*ν N^2| ≤ xerr A B*(ν N*τ) ∧
      |x| ≤ 100000000*A*ν N+xerr A B*(ν N*τ))
    (hEq : |z-h-t*ν N^2| ≤ xerr A B*(ν N*τ) ∧
      |z| ≤ 100000000*A*ν N+xerr A B*(ν N*τ))
    (yEq : |y-(g+h+i+j+k*ν N+d*ν N^2)| ≤ yerr A B*(ν N*τ))
    (ys : |y| ≤ 100000000*A*ν N) :
    |h+Loop.q N l*i+Loop.q N l*j -
      (-Loop.q N l*k*ν N+(Loop.q N l*(r-d)-(1-Loop.q N l)*t)*ν N^2)| ≤
        cost A B*(ν N*τ) := by
  have e : Loop.q N l*x-(1-Loop.q N l)*z-Loop.q N l*y =
      stepSize N*y-stepSize N*x-stepSize N*z := by
    rw [(densities N l).1,(densities N l).2] at loopEq
    unfold Loop.q at loopEq ⊢
    linear_combination loopEq
  have u : stepSize N ≤ 1 := by linarith [(densities N l).1,s.pu,s.pp]
  have ap := s.ap
  have vp := s.vp
  have r0 := mul_le_mul_of_nonneg_left (s.unit.2.trans (mul_le_mul_of_nonneg_left lo vp.le)) ap.le
  have r1 := mul_le_mul_of_nonneg_right s.step_le (mul_pos ap vp).le
  have shift (b : ℝ) (bp : 0 ≤ b) {a} (ha : |a| ≤ 100000000*A*ν N+b) :
      |stepSize N*a| ≤ 600000000*A*(ν N*τ)+b := by
    rw [abs_mul,abs_of_pos s.step]
    have p := mul_le_mul_of_nonneg_left ha s.step.le
    linarith only [r0,r1,p,mul_le_of_le_one_left bp u]
  have xp : 0 ≤ xerr A B*(ν N*τ) := (abs_nonneg _).trans gEq.1
  have gx := bounded_mul s.q0 s.q1.le gEq.1
  have hz := bounded_mul (sub_nonneg.mpr s.q1.le) (sub_le_self 1 s.q0) hEq.1
  have yy := bounded_mul s.q0 s.q1.le yEq
  have sy := shift 0 le_rfl (show |y| ≤ 100000000*A*ν N+0 by simpa using ys)
  have sx := shift _ xp gEq.2
  have sz := shift _ xp hEq.2
  unfold cost
  apply abs_le.mpr
  constructor <;> linarith only [e,abs_le.mp gx,abs_le.mp hz,abs_le.mp yy,
    abs_le.mp sy,abs_le.mp sx,abs_le.mp sz,show 0 ≤ A*(ν N*τ) from
      mul_nonneg ap.le (mul_pos vp (s.sp.trans_le lo)).le]

lemma law₁ {q : ℝ} (hq : 0 ≤ q) (j k : ℤ × ℤ) (t : ℤ)
    (e : j.1-j.2+t = 0) (a : -j.2+k.1-k.2+t = 0) (b : k.2 = 0) :
    eval q j + q*eval q k = -q*t := by
  have e' : (j.1:ℝ)-j.2+t = 0 := by exact_mod_cast e
  have a' : -(j.2:ℝ)+k.1-k.2+t = 0 := by exact_mod_cast a
  have b' : (k.2:ℝ) = 0 := by exact_mod_cast b
  unfold eval
  field_simp
  linear_combination q*e' + q^2*a' - q^3*b'

lemma law₂ {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (h : SecondOrder.Graph) (hh : h ∈ representatives) (e : Edge) (he : e ∈ h) :
    satisfies q (value q) (row h e) := by
  rcases hq.eq_or_lt with a|b
  · subst q
    have z (n : ℕ) : value 0 n = 0 := by unfold value; split <;> norm_num
    simp [satisfies,row,z]
  exact second_order_system b hu _ hh _ he


def Yval (q : ℝ) (g h : SecondOrder.Graph) (x y : ℕ) :=
  6*(↑(if g.length = 1 then 1 else 0 : ℕ):ℝ)/(1-q) + eval q (dsum g x y) +
    phi₂ q ((x,70)::h) + phi₂ q ((y,70)::h) +
    phi₂ q ((x,70)::(y,70)::g) + phi₂ q ((x,70)::(y,70)::h)

set_option maxHeartbeats 1000000 in
lemma Scales.y_eval (s : Scales N l A) (H : High N l (G.card+1) B τ)
    (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ Leading.vertices G) {h : SecondOrder.Graph}
    (cg : Codes f G g) (ch : Codes f (insert (pair u v a) G) h) (fw : f w = 70)
    (li : label f (pair u w b) = (f u,70)) (lj : label f (pair v w c) = (f v,70))
    (k₁ : SecondOrder.first ((f u,70)::h) = (0,0))
    (k₂ : SecondOrder.first ((f v,70)::h) = (0,0))
    (k₃ : SecondOrder.first ((f u,70)::(f v,70)::g) = (0,0))
    (k₄ : SecondOrder.first ((f u,70)::(f v,70)::h) = (0,0)) :
    |Y l G (pair u v a) - (main l G a b c +
      (isum g (f u) (f v) : ℝ)*ν N + Yval (Loop.q N l) g h (f u) (f v)*ν N^2)| ≤
        yerr A B*(ν N*τ) := by
  obtain ⟨ei,ej,ij⟩ := pair_diff a b c
  have ni := fresh hw b
  have nj := fresh hw c
  have ci := ch.add (e := pair u w b) (by simp [ei.symm,ni])
  have cj := ch.add (e := pair v w c) (by simp [ej.symm,nj])
  have cij := (cg.add nj).add (e := pair u w b) (by simp [ij,ni])
  have ct := cj.add (e := pair u w b) (by simp [ij,ei.symm,ni])
  rw [li] at ci
  rw [lj] at cj
  rw [li,lj] at cij ct
  have i := H.get (by simp [ei.symm,ni,he]) (by simp [ei.symm,ni,he]; omega) ci k₁
  have j := H.get (by simp [ej.symm,nj,he]) (by simp [ej.symm,nj,he]; omega) cj k₂
  have d := H.get (by simp [ij,ni,nj]) (by simp [ij,ni,nj]; omega) cij k₃
  have t := H.get (by simp [ij,ei.symm,ej.symm,ni,nj,he])
    (by simp [ij,ei.symm,ej.symm,ni,nj,he]; omega) ct k₄
  have r := s.y_approx lo early hg hc a b c he hw
  rw [src_total cg a,change_total cg _ a b c fw,freshPart,tri_edges a b c,enumerate ei ej ij] at r
  simp only [← insert_empty_eq,union_insert,union_empty] at r
  rw [insert_comm (pair u v a) (pair u w b) G,insert_comm (pair u v a) (pair v w c) G,
    insert_comm (pair u v a) (pair u w b) (insert _ G),
    insert_comm (pair u v a) (pair v w c) G] at r
  unfold main Yval yerr
  rw [cg.len]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp i,abs_le.mp j,abs_le.mp d,abs_le.mp t,
    abs_le.mp r,abs_le.mp (s.singleton (G := G) lo)]

def Residual (l : ℕ) (G : ESet N) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :=
  error l (insert (pair u v a) G) + Loop.q N l*error l (insert (pair u w b) G) +
    Loop.q N l*error l (insert (pair v w c) G)

set_option maxHeartbeats 1600000 in
lemma Scales.ordered_row (s : Scales N l A) (H : High N l (G.card+1) B τ) (bp : 0 ≤ B)
    (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ Leading.vertices G) {h : SecondOrder.Graph}
    (hh : h ∈ representatives) (lab : Labels f (insert (pair u v a) G) h)
    (fw : f w = 70) (lt : f u < f v) :
    |Residual l G a b c| ≤ cost A B*(ν N*τ) := by
  let g := h.erase (f u,f v)
  have le' : label f (pair u v a) = (f u,f v) := by
    rw [pair_label,edge,min_eq_left lt.le,max_eq_right lt.le]
  have ch := lab.codeG
  have cg : Codes f G g := by
    have d := ch.erase (pair u v a)
    rwa [le',erase_insert he] at d
  have sub : Leading.vertices G ⊆ Leading.vertices (insert (pair u v a) G) :=
    biUnion_subset_biUnion_of_subset_left _ (subset_insert ..)
  have lg : Labels f G g := ⟨cg,fun x hx => lab.lo x (sub hx),lab.avail⟩
  have m := (ch.mem _).mpr (mem_insert_self (pair u v a) G)
  rw [le'] at m
  have fv : f v < 12 := lab.lo v (mem_biUnion.mpr ⟨_,mem_insert_self _ _,by simp [pair]⟩)
  have li : label f (pair u w b) = (f u,70) := by
    rw [pair_label,fw,edge,min_eq_left (by omega),max_eq_right (by omega)]
  have lj : label f (pair v w c) = (f v,70) := by
    rw [pair_label,fw,edge,min_eq_left (by omega),max_eq_right (by omega)]
  have ck := List.all_eq_true.mp (List.all_eq_true.mp checked h hh) _ m
  simp only [test,List.all_cons,List.all_nil,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,and_true] at ck
  obtain ⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,k₁,k₂,k₃,k₄,k₅,k₆,k₇,k₈⟩,sg⟩ := ck
  have x := s.x_eval lg H bp lo le_rfl hg (by omega) k₅ k₆ (fun e => sg.resolve_left (not_not.mpr e))
  have z := s.x_eval lab H bp lo (by rw [card_insert_of_notMem he]; omega)
    (by rw [card_insert_of_notMem he]; omega) (by rw [card_insert_of_notMem he]; omega)
    k₇ k₈ (by rw [ch.len,card_insert_of_notMem he]; omega)
  have y := s.y_eval H lo early hg hc a b c he hw cg ch fw li lj k₁ k₂ k₃ k₄
  unfold main at y
  have := s.next
  have r := s.combine lo (loop s.pp G _ he) x z y (s.y_small hg hc a b c he hw)
  have p := law₁ s.q0 (SecondOrder.first h)
    (SecondOrder.first ((f u,70)::g)+SecondOrder.first ((f v,70)::g)) (isum g (f u) (f v)) e₁ e₂ e₃
  rw [eval_add] at p
  have t : phi₂ (Loop.q N l) h + Loop.q N l*phi₂ (Loop.q N l) ((f u,70)::g) +
      Loop.q N l*phi₂ (Loop.q N l) ((f v,70)::g) =
      Loop.q N l*(Xval (Loop.q N l) g-Yval (Loop.q N l) g h (f u) (f v))-
      (1-Loop.q N l)*Xval (Loop.q N l) h := by
    unfold Yval eval
    have z := law₂ s.q0 s.q1 h hh _ m
    unfold satisfies row at z
    simp only [beq_iff_eq] at z
    unfold Xval phi₂ T₀ W₀
    unfold g dsum
    linarith only [z]
  have ci := cg.add (fresh hw b)
  have cj := cg.add (fresh hw c)
  rw [li] at ci
  rw [lj] at cj
  refine le_trans (le_of_eq (congrArg abs ?_)) r
  simp only [Residual,error,approx₂,approx₁,zeroth,(insert_nonempty _ _).ne_empty,↓reduceIte,alpha,
    ch.key_eq,ci.key_eq,cj.key_eq,ch.idx_eq,ci.idx_eq,cj.idx_eq]
  unfold phi₂ at t
  linear_combination -ν N*p - (ν N)^2*t


lemma Scales.any_row (s : Scales N l A) (H : High N l (G.card+1) B τ) (bp : 0 ≤ B)
    (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (a : u ≠ v) (he : pair u v a ∉ G) :
    ∃ (w : Fin N) (b : u ≠ w) (c : v ≠ w), w ∉ Leading.vertices G ∧
      |Residual l G a b c| ≤ cost A B*(ν N*τ) := by
  let S := insert (pair u v a) G
  have cs : S.card = G.card+1 := card_insert_of_notMem he
  obtain ⟨h,hh,f,hf⟩ := represents (S := S) (by omega) (by omega)
  have cap : (Leading.vertices S).card + ({70,71,72,73} : Finset ℕ).card ≤ N := by
    rw [show ({70,71,72,73} : Finset ℕ).card = 4 by decide]
    have := vertex_count S
    have := s.big
    omega
  obtain ⟨r,hr,p⟩ := hf.extend _ cap
  obtain ⟨w,fw⟩ := p 70 (by decide)
  have hw : w ∉ Leading.vertices S := fun m => by have := hr.low hh m; omega
  have b : u ≠ w := fun e => hw (mem_biUnion.mpr ⟨_,mem_insert_self _ _,by simp [pair,e]⟩)
  have c : v ≠ w := fun e => hw (mem_biUnion.mpr ⟨_,mem_insert_self _ _,by simp [pair,e]⟩)
  have nw : w ∉ Leading.vertices G :=
    fun m => hw (biUnion_subset_biUnion_of_subset_left _ (subset_insert ..) m)
  have lab : Labels r S h :=
    ⟨hr,fun _ => hr.low hh,fun i hi => p i (mem_insert_of_mem hi)⟩
  refine ⟨w,b,c,nw,?_⟩
  rcases lt_or_gt_of_ne (r.injective.ne a) with lt|lt
  · exact s.ordered_row H bp lo early hg hc a b c he nw hh lab fw lt
  have d := pair_symm u v a
  have e := s.ordered_row H bp lo early hg hc a.symm c b (d ▸ he) nw hh
    (show Labels r (insert (pair v u a.symm) G) h by rw [← d]; exact lab) fw lt
  unfold Residual at e ⊢
  rw [← d,add_right_comm] at e
  exact e

lemma error_move (l : ℕ) (a : u ≠ v) (b : u ≠ w)
    (hv : v ∉ Leading.vertices G) (hw : w ∉ Leading.vertices G) :
    error l (insert (pair u w b) G) = error l (insert (pair u v a) G) := by
  let f := standard N
  let σ := Equiv.swap (f v) (f w)
  have d := (encoded G).fix σ (by
    intro x hx
    exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne (fun e => hv (e ▸ hx)))
      (f.injective.ne (fun e => hw (e ▸ hx))))
  have r := d.add (fresh hw b)
  have t := (encoded G).add (fresh hv a)
  have eq : label ((standard N).trans σ.toEmbedding) (pair u w b) =
      label (standard N) (pair u v a) := by
    rw [pair_label,pair_label]
    change edge (σ (f u)) (σ (f w)) = edge (f u) (f v)
    unfold σ
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (f.injective.ne a) (f.injective.ne b)]
  rw [eq] at r
  simp only [error,change_end l a b hv hw,approx₂,approx₁,zeroth,(insert_nonempty _ _).ne_empty,
    alpha,t.key_eq,r.key_eq,t.idx_eq,r.idx_eq]

lemma Scales.invert (s : Scales N l A) (H : High N l (G.card+1) B τ) (bp : 0 ≤ B)
    (lo : scale N l ≤ τ) (early : Early N l A τ)
    (hg : 1 ≤ G.card) (hc : G.card ≤ 5) (e : Pair N) (he : e ∉ G) :
    |error l (insert e G)| ≤ 5*cost A B*(ν N*τ) := by
  let D := cost A B*(ν N*τ)
  have both {u v : Fin N} (a : u ≠ v) (hu : u ∉ Leading.vertices G)
      (hv : v ∉ Leading.vertices G) : |error l (insert (pair u v a) G)| ≤ D := by
    obtain ⟨w,b,c,hw,d⟩ := s.any_row H bp lo early hg hc a (fresh hv a)
    unfold Residual at d
    rw [error_move l a b hv hw,error_move l a.symm c hu hw,← pair_symm u v a,
      show ∀ x : ℝ, x+Loop.q N l*x+Loop.q N l*x = (1+2*Loop.q N l)*x by intro; ring,
      abs_mul] at d
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by
      linarith [s.q0,le_abs_self (1+2*Loop.q N l)] : 1 ≤ |1+2*Loop.q N l|)) d
  have one {u v : Fin N} (a : u ≠ v) (hv : v ∉ Leading.vertices G) :
      |error l (insert (pair u v a) G)| ≤ 2*D := by
    obtain ⟨w,b,c,hw,d⟩ := s.any_row H bp lo early hg hc a (fresh hv a)
    unfold Residual at d
    rw [error_move l a b hv hw,← one_add_mul] at d
    have r := bounded_mul s.q0 s.q1.le (both c hv hw)
    have k := abs_sub ((1+Loop.q N l)*error l (insert (pair u v a) G)+
      Loop.q N l*error l (insert (pair v w c) G)) (Loop.q N l*error l (insert (pair v w c) G))
    rw [add_sub_cancel_right,abs_mul] at k
    have m := le_mul_of_one_le_left (abs_nonneg (error l (insert (pair u v a) G)))
      (by linarith [s.q0,le_abs_self (1+Loop.q N l)] : 1 ≤ |1+Loop.q N l|)
    change _ ≤ D at d
    linarith only [m,k,d,r]
  obtain ⟨u,v,a,rfl⟩ := as_pair e
  obtain ⟨w,b,c,hw,d⟩ := s.any_row H bp lo early hg hc a he
  have x := bounded_mul s.q0 s.q1.le (one b hw)
  have y := bounded_mul s.q0 s.q1.le (one c hw)
  unfold Residual at d
  unfold D at x y
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp d,abs_le.mp x,abs_le.mp y]


def budget (A : ℝ) : ℕ → ℝ
  | 0 => A
  | i+1 => budget A i + 5*cost A (budget A i)

lemma budget_pos (ap : 0 < A) (i : ℕ) : 0 ≤ budget A i := by
  induction i with
  | zero => exact ap.le
  | succ i ih =>
    rw [budget]
    unfold cost xerr yerr xcost
    positivity

lemma Scales.descend (s : Scales N l A) (lo : scale N l ≤ τ) (early : Early N l A τ)
    (i : ℕ) (hi : i ≤ 5) : High N l (6-i) (budget A i) τ := by
  have vp := s.vp
  have ap := s.ap
  have tp := s.sp.trans_le lo
  induction i with
  | zero =>
    intro G hg hc
    have z : idx G = 0 := by
      simp [idx,index,(encoded G).len,show G.card > 6 by omega]
    have ne : G ≠ ∅ := (card_pos.mp (by omega : 0 < G.card)).ne_empty
    simp only [error,approx₂,approx₁,zeroth,ne,↓reduceIte,alpha,key_zero (by omega : 3 < G.card),
      eval,z,value,Int.cast_zero,zero_mul,add_zero,sub_zero,budget]
    exact (s.third G (by omega) hc).trans (mul_le_mul_of_nonneg_left
      (s.unit.2.trans (mul_le_mul_of_nonneg_left lo vp.le)) ap.le)
  | succ i ih =>
    specialize ih (by omega)
    have bp := budget_pos ap i
    have cp : 0 ≤ cost A (budget A i) := by unfold cost xerr yerr xcost; positivity
    intro G hg hc
    rw [budget]
    by_cases large : 6-i < G.card
    · exact (ih G large hc).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by omega)
    have t := card_erase_of_mem he
    rw [show 6-i = (G.erase e).card+1 by omega] at ih
    have a := s.invert ih bp lo early (by omega) (by omega) e (notMem_erase _ _)
    rw [insert_erase he] at a
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma small_code (G : ESet N) (hc : G.card ≤ 6) :
    ∃ g ∈ types, ∃ f, Codes f G g := by
  let H := G.image (label (standard N))
  have e : H.card = G.card := card_image_of_injective _ (label_inj _)
  have o (a) (ha : a ∈ H) : a.1 < a.2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact label_lt _ _
  obtain ⟨g,h,σ,p⟩ := exhaustive H o (by omega)
  let f := (standard N).trans σ.toEmbedding
  refine ⟨g,h,f,(size_info h).1,?_⟩
  unfold H at p
  rw [image_image] at p
  rw [← p]
  exact image_congr fun i _ => (Encoding.relabel (f := standard N) (u := f) (σ := σ) (fun _ => rfl) i).symm

set_option maxRecDepth 4096 in
lemma pattern_check : types.all (fun g =>
    (g.length > 1 || index g == 0) &&
    ((SecondOrder.vertices g).length != 3 ||
      (index g == (if g.length == 2 then 11 else 12)))) = true := by decide +kernel

lemma small_index (hc : G.card ≤ 6) :
    (G.card ≤ 1 → idx G = 0) ∧ ((Leading.vertices G).card = 3 →
      idx G = if G.card = 2 then 11 else 12) := by
  obtain ⟨g,hg,f,h⟩ := small_code G hc
  have c := congrArg Finset.card h.verts
  rw [card_image_of_injective _ f.injective,List.toFinset_card_of_nodup (verts_nodup _)] at c
  have p := List.all_eq_true.mp pattern_check g hg
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,h.len,← c] at p
  rw [h.idx_eq]
  constructor
  · intro a
    exact p.1.resolve_left (by omega)
  intro a
  exact p.2.resolve_left (not_not.mpr a)

lemma Scales.first_pass (s : Scales N l A) : Early N l A ((A+1)*ν N) := by
  have vp := s.vp
  have ap := s.ap
  intro G hc
  have u : |alpha (Loop.q N l) G| ≤ 1 := by
    have hp := s.q0
    have hu := s.q1
    have a : |Loop.q N l/(1+Loop.q N l)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold alpha key
    split_ifs <;> simp [eval,a,abs_of_nonneg hp,hu.le]
  rcases G.eq_empty_or_nonempty with rfl|p
  · have := s.ne
    simp [approx₁,zeroth,alpha,eval,key,Leading.vertices,empty_phi]
    positivity
  simp only [approx₁,zeroth,p.ne_empty,↓reduceIte,zero_add]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos vp]
  have := s.one
  nlinarith [s.first G (card_pos.mpr p) hc,mul_le_mul_of_nonneg_right u vp.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith) vp.le]


set_option maxHeartbeats 1200000 in
lemma value_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∀ n, |value q n| *(1-q) ≤ D := by
  let reg (n : ℕ) (q : ℝ) :=
    if n = 10 then -2*q*(3-q)/(1+q)
    else if n = 11 then 2*q*(q^4-2*q^3-7*q^2-5*q-3)/(1+q)^4
    else value q n*(1-q)
  have cf (n : ℕ) (hn : n ≤ 12) : ContDiffOn ℝ 1 (reg n) (Set.Icc 0 1) := by
    interval_cases n <;> norm_num [reg,value] <;>
      fun_prop (disch := intros x hx; have := hx.1; positivity)
  have all (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ q : ℝ, 0 ≤ q → q < 1 → |value q n| *(1-q) ≤ D := by
    by_cases a : n ≤ 12
    · obtain ⟨d,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (cf n a).continuousOn
      refine ⟨|d|,abs_nonneg _,fun q h u => ?_⟩
      have p : 0 < 1-q := by linarith
      have e : value q n*(1-q) = reg n q := by
        unfold reg
        split_ifs with r t
        · subst n; simp only [value]; field_simp
        · subst n; simp only [value]; field_simp
        rfl
      rw [← abs_of_pos p,← abs_mul,e,← Real.norm_eq_abs]
      exact (hd q ⟨h,u.le⟩).trans (le_abs_self _)
    refine ⟨0,le_rfl,fun q _ _ => ?_⟩
    have e : value q n = 0 := by unfold value; split <;> first | rfl | omega
    simp [e]
  choose d hd p using all
  refine ⟨∑ i ∈ range 13, d i,sum_nonneg (fun i _ => hd i),fun q h u n => ?_⟩
  by_cases a : n ≤ 12
  · exact (p n q h u).trans (single_le_sum (f := d) (fun i _ => hd i) (mem_range.mpr (by omega)))
  have e : value q n = 0 := by unfold value; split <;> first | rfl | omega
  rw [e,abs_zero,zero_mul]
  exact sum_nonneg (fun i _ => hd i)

lemma Scales.second_pass (s : Scales N l A) {D : ℝ} (hd : 0 ≤ D)
    (bd : ∀ n, |value (Loop.q N l) n| *(1-Loop.q N l) ≤ D) :
    Early N l A ((1+D+budget A 5*(A+1))*scale N l) := by
  have ap := s.ap
  have vp := s.vp
  have bp := budget_pos ap 5
  have sp := s.sp
  have le : scale N l ≤ (A+1)*ν N := by unfold scale; nlinarith [s.vu,s.ov]
  have u : ν N^2 ≤ scale N l := le_add_of_nonneg_right s.op
  have o : scale N l ≤ (1+D+budget A 5*(A+1))*scale N l :=
    le_mul_of_one_le_left sp.le (by nlinarith [mul_nonneg bp ap.le])
  have r : ν N^2 ≤ density N l*scale N l := by
    have p := s.pp
    have eq : density N (l+1)*omegaStep N l = stepSize N := by
      rw [Scales.omega_eq,mul_div_cancel₀ _ p.ne']
    have d : den N ≤ 6 := by unfold den; nlinarith [s.vu]
    have k := mul_le_mul_of_nonneg_right d s.step.le
    rw [Leading.clear s.n] at k
    refine le_trans (b := density N (l+1)*omegaStep N l) (by linarith) ?_
    exact mul_le_mul (by linarith [(densities N l).1,s.step])
      (le_add_of_nonneg_left (sq_nonneg _)) s.op s.hp.le
  intro G hc
  by_cases t : G.card ≤ 1
  · have := s.ne
    have ne : (Leading.vertices G).card ≠ 3 := by have := vertex_count G; omega
    rcases G.eq_empty_or_nonempty with rfl|m
    · simp [approx₁,zeroth,alpha,key,eval,ne,empty_phi]
      positivity
    obtain ⟨e,rfl⟩ := card_eq_one.mp (le_antisymm t (card_pos.mpr m))
    simp [single_phi (by have := s.n; omega) s.hp,approx₁,zeroth,alpha,key,eval,ne]
    positivity
  have co := bd (idx G)
  rw [Loop.q,sub_sub_cancel] at co
  have d : |value (Loop.q N l) (idx G)*ν N^2| ≤ D*scale N l := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (ν N))]
    apply (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right co sp.le
  have k := s.descend le s.first_pass 5 (by decide) G (by omega) hc
  unfold error approx₂ at k
  apply le_trans _ (le_mul_of_one_le_left (by positivity) s.one)
  have y := mul_le_mul_of_nonneg_left u (show 0 ≤ budget A 5*(A+1) by positivity)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp k,abs_le.mp d,y,sp]


lemma scales_eventually (hk : 0 < κ) (ku : κ < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ → Scales N l A := by
  obtain ⟨C,hc,e⟩ := uniformize (fun r => min 3 (β r))
    (bootstrap hk ku (large_graphs hk ku) 3) 9
  have big : ∀ᶠ N : ℕ in atTop, 100 ≤ (N:ℝ)^κ :=
    ((tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨C+12,by linarith,?_⟩
  filter_upwards [prepare hk ku,e,big,eventually_ge_atTop 100] with N p r k hn
  intro l hl
  obtain ⟨_,ne,nx,pp,q0,_,o,_⟩ := p l hl
  have n : (100:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have nm : (0:ℝ) < N-1 := by linarith
  have nd : (0:ℝ) < N-2 := by linarith
  have vp : 0 < ν N := by unfold ν; positivity
  have vn : 1 ≤ ν N*N := by rw [ν]; field_simp; linarith
  have vu : ν N ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have op : 0 ≤ omegaStep N l := by rw [Scales.omega_eq,stepSize]; positivity
  rw [abs_of_nonneg op] at o
  have ou : omegaStep N l ≤ 1 := by nlinarith
  have ov : omegaStep N l ≤ (C+12)*ν N := by
    apply le_of_mul_le_mul_right _ np
    rw [mul_assoc]
    nlinarith
  have high : 100 ≤ h N l := k.trans hl
  have shift : density N (l+1)*((N:ℝ)-1) = h N l-6/N := by
    rw [(densities N l).1,stepSize,h]
    field_simp
  have vx : ν N ≤ density N (l+1) := by
    apply le_of_mul_le_mul_right _ nm
    rw [shift]
    have v : ν N*((N:ℝ)-1) ≤ 2 := by rw [ν]; field_simp; linarith
    linarith [(div_le_one np).mpr (show (6:ℝ) ≤ N by linarith)]
  have bound (G : ESet N) (a : G.card ≤ 9) (i : ℕ) (u : i ≤ min 3 (β G.card)) :
      |Phi l G| ≤ (C+12)*ν N^i := by
    have b : |Phi l G| * (N:ℝ)^i ≤ C := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ N) u) (abs_nonneg _)).trans (r l hl G a)
    apply le_of_mul_le_mul_right _ (pow_pos np i)
    rw [mul_assoc,← mul_pow]
    exact (b.trans (by linarith : C ≤ C+12)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ vn))
  refine ⟨hn,by linarith,ne,nx,pp,sub_nonneg.mp q0,vp,vu,vx,op,ou,ov,?_,?_,?_⟩
  · intro G a b
    simpa using bound G b 1 (by unfold β; omega)
  · intro G a b
    exact bound G b 2 (by unfold β; omega)
  intro G a b
  exact bound G b 3 (by unfold β; omega)

lemma Scales.convert_scale (s : Scales N l A) :
    ν N*scale N l * ((N:ℝ)^2*h N l) ≤ 32 := by
  have n : (100:ℝ) ≤ N := by exact_mod_cast s.big
  have np : (0:ℝ) < N := by linarith
  have nm : (0:ℝ) < N-1 := by linarith
  have nd : (0:ℝ) < N-2 := by linarith
  have vp := s.vp
  have hp := s.hp
  have op := s.op
  have nx := s.pp
  have hu : h N l ≤ N := by unfold h; nlinarith [s.pu]
  have hn : 0 < h N l := mul_pos hp nm
  have vn : ν N*N ≤ 2 := by rw [ν]; field_simp; linarith
  have vh := (mul_le_mul_of_nonneg_left hu vp.le).trans vn
  have oe : omegaStep N l * (N:ℝ)*h N l = 6*(1+omegaStep N l) := by
    have a := (densities N l).1
    rw [stepSize] at a
    rw [Scales.omega_eq,stepSize,h]
    field_simp at a ⊢
    linarith
  have oh : omegaStep N l*N*h N l ≤ 12 := by linarith [s.ou]
  have c := mul_le_mul (pow_le_pow_left₀ (by positivity) vn 2) vh (by positivity) (by norm_num)
  have d := mul_le_mul vn oh (by positivity) (by norm_num)
  unfold scale
  linarith only [c,d]


/-- The two passes through the loop give the uniform second-order expansion (3.12).
The zeroth term allows the statement to include the empty graph. -/
theorem expansion (hk : 0 < κ) (ku : κ < 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ l, Large N l κ →
      ∀ G : ESet N, G.card ≤ M →
        |Phi l G - approx₂ l G| ≤ C*(ν N^3 + omegaStep N l*ν N) := by
  obtain ⟨A,ha,ea⟩ := scales_eventually hk ku
  obtain ⟨D,hd,bd⟩ := value_bound
  obtain ⟨R,hr,r⟩ := uniformize (fun i => min 3 (β i))
    (bootstrap hk ku (large_graphs hk ku) 3) M
  have ap : 0 < A := by linarith
  have bp := budget_pos ap 5
  let K := 1+D+budget A 5*(A+1)
  have k : 1 ≤ K := by unfold K; nlinarith [mul_nonneg bp ap.le]
  have kp : 0 < K := by linarith
  refine ⟨R+budget A 5*K,by positivity,?_⟩
  filter_upwards [ea,r] with N b c
  intro l hl G hc
  have s := b l hl
  have vp := s.vp
  have sp := s.sp
  rw [show ν N^3 + omegaStep N l*ν N = ν N*scale N l by unfold scale; ring]
  by_cases big : 6 < G.card
  · have p := c l hl G hc
    rw [show min 3 (β G.card) = 3 by unfold β; omega] at p
    have z : idx G = 0 := by simp [idx,index,(encoded G).len,big]
    have ne : G ≠ ∅ := (card_pos.mp (by omega : 0 < G.card)).ne_empty
    simp only [approx₂,approx₁,zeroth,ne,↓reduceIte,alpha,key_zero (by omega : 3 < G.card),
      eval,z,value,Int.cast_zero,zero_mul,add_zero,sub_zero]
    have n : (100:ℝ) ≤ N := by exact_mod_cast s.big
    have nd : (0:ℝ) < N-2 := by linarith
    have np : (0:ℝ) < N := by linarith
    have vn : 1 ≤ ν N*N := by rw [ν]; field_simp; linarith
    apply le_trans (b := R*ν N^3)
    · apply le_of_mul_le_mul_right _ (pow_pos np 3)
      rw [mul_assoc,← mul_pow]
      exact p.trans (le_mul_of_one_le_right hr (one_le_pow₀ vn))
    exact mul_le_mul (by nlinarith [mul_nonneg bp kp.le]) s.unit.2 (by positivity) (by positivity)
  by_cases small : G.card ≤ 1
  · have ne : (Leading.vertices G).card ≠ 3 := by have := vertex_count G; omega
    have d := (small_index (by omega : G.card ≤ 6)).1 small
    have := s.ne
    rcases G.eq_empty_or_nonempty with rfl|m
    · simp [approx₂,approx₁,zeroth,alpha,key,eval,ne,d,value,empty_phi]
      positivity
    obtain ⟨e,rfl⟩ := card_eq_one.mp (le_antisymm small (card_pos.mpr m))
    simp [single_phi (by have := s.n; omega) s.hp,approx₂,approx₁,zeroth,alpha,key,eval,ne,d,value]
    positivity
  have lo : scale N l ≤ K*scale N l := le_mul_of_one_le_left sp.le k
  have p := s.descend lo (s.second_pass hd (bd _ s.q0 s.q1)) 5 (by decide) G (by omega) (by omega)
  exact p.trans (by linarith only [show 0 ≤ R*(ν N*scale N l) by positivity])

lemma on_triangle {T : Finset (Fin N)} (ht : T.card = 3) (sub : G ⊆ edges T)
    (hg : 2 ≤ G.card) : (Leading.vertices G).card = 3 := by
  have v : Leading.vertices G ⊆ T := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact edges_mem.mp (sub hi) hx
  apply le_antisymm ((card_le_card v).trans_eq ht)
  by_contra! bad
  have eq (i : Pair N) (hi : i ∈ G) : i.val = Leading.vertices G := by
    apply eq_of_subset_of_card_le (fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩)
    rw [i.property]
    exact Nat.le_of_lt_succ bad
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by omega)
  have s : G ⊆ {e} := fun i hi => mem_singleton.mpr (Subtype.ext ((eq i hi).trans (eq e he).symm))
  have := card_le_card s
  rw [card_singleton] at this
  omega

theorem triangle_estimates (hk : 0 < κ) (ku : κ < 1) : TriangleEstimates κ := by
  obtain ⟨C,hc,e⟩ := expansion hk ku 3
  obtain ⟨A,_,d⟩ := scales_eventually hk ku
  refine ⟨C*32,by positivity,?_⟩
  filter_upwards [e,d] with N r a
  intro l hl T ht
  have s := a l hl
  have n : (100:ℝ) ≤ N := by exact_mod_cast s.big
  have np : (0:ℝ) < N := by linarith
  have hp : 0 < h N l := mul_pos s.hp (by linarith)
  have b (G : ESet N) (sub : G ⊆ edges T) (hg : 2 ≤ G.card) :
      |Phi l G - approx₂ l G| ≤ C*32/((N:ℝ)^2*h N l) := by
    have cap : (edges T).card = 3 := pairs_in _ ht
    apply (r l hl G ((card_le_card sub).trans_eq cap)).trans
    rw [le_div_iff₀ (by positivity),mul_assoc,
      show ν N^3 + omegaStep N l*ν N = ν N*scale N l by unfold scale; ring]
    exact mul_le_mul_of_nonneg_left s.convert_scale hc
  constructor
  · intro i hi j hj ij
    have sub : ({i,j} : ESet N) ⊆ edges T := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have c := card_pair ij
    have v := on_triangle ht sub c.ge
    have z := (small_index (by omega : ({i,j} : ESet N).card ≤ 6)).2 v
    simpa [approx₂,approx₁,zeroth,alpha,key,eval,z,c,v,wedge] using b _ sub c.ge
  have c : (edges T).card = 3 := pairs_in _ ht
  have v := on_triangle ht (G := edges T) Subset.rfl (by omega)
  have z := (small_index (by omega : (edges T).card ≤ 6)).2 v
  have ne : edges T ≠ ∅ := (card_pos.mp (by omega : 0 < (edges T).card)).ne_empty
  simpa [approx₂,approx₁,zeroth,ne,alpha,key,eval,z,c,v,triangle] using b (edges T) Subset.rfl (by omega)


/-- The two singular entries in Table 2, with the pole removed. -/
def omegaCoeff (q : ℝ) (n : ℕ) :=
  if n = 10 then -2*q*(3-q)/(6*(1+q))
  else if n = 11 then 2*q*(q^4-2*q^3-7*q^2-5*q-3)/(6*(1+q)^4)
  else 0

def squareCoeff (q : ℝ) (n : ℕ) :=
  if n = 10 ∨ n = 11 then 0 else value q n

def splitCandidate (l : ℕ) (G : ESet N) :=
  approx₁ l G + squareCoeff (Loop.q N l) (idx G)*ν N^2 +
    omegaCoeff (Loop.q N l) (idx G)*omegaStep N l

lemma split_identity {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) (n : ℕ) :
    value q n = squareCoeff q n + omegaCoeff q n*(6/(1-q)) := by
  have p : 0 < 1-q := by linarith
  by_cases a : n = 10
  · subst n; norm_num [squareCoeff,omegaCoeff,value]; field_simp
  by_cases b : n = 11
  · subst n; norm_num [squareCoeff,omegaCoeff,value]; field_simp
  simp [squareCoeff,omegaCoeff,a,b]

lemma Scales.split_estimate (s : Scales N l A) {D : ℝ} (hd : 0 ≤ D)
    (bd : ∀ n, |value (Loop.q N l) n| * (1-Loop.q N l) ≤ D) (G : ESet N) :
    |approx₂ l G - splitCandidate l G| ≤ D*(A+5)*(ν N*scale N l) := by
  have p : 0 < 1-Loop.q N l := sub_pos.mpr s.q1
  have coeff (n) : |omegaCoeff (Loop.q N l) n| ≤ D := by
    by_cases a : n = 10 ∨ n = 11
    · have b := bd n
      rw [split_identity s.q0 s.q1 n,squareCoeff,show (if n = 10 ∨ n = 11 then (0:ℝ) else value (Loop.q N l) n) = 0 by simp [a],zero_add,abs_mul,
        abs_of_pos (show 0 < 6/(1-Loop.q N l) by positivity),mul_assoc,div_mul_cancel₀ _ p.ne'] at b
      linarith [abs_nonneg (omegaCoeff (Loop.q N l) n)]
    simp [omegaCoeff,not_or.mp a |>.1,not_or.mp a |>.2,hd]
  have n := s.big
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => by have := congrArg Fin.val e; simp [i,j] at this
  have t := s.singleton (G := {pair i j ne}) (τ := scale N l) le_rfl
  simp only [Scales.singletonTerm,card_singleton,↓reduceIte,Nat.cast_one,mul_one] at t
  rw [approx₂,splitCandidate,split_identity s.q0 s.q1]
  have d := mul_le_mul (coeff (idx G)) t (abs_nonneg _) hd
  rw [← abs_mul,← mul_assoc] at d
  convert d using 1
  rw [← abs_neg (omegaCoeff _ _ * _)]
  congr 1
  ring

/-- Item D with separate coefficients for the density shift and the square of ν. -/
theorem split_expansion (hk : 0 < κ) (ku : κ < 1) (M : ℕ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l, Large N l κ →
      ∀ G : ESet N, G.card ≤ M →
        |Phi l G - splitCandidate l G| ≤ C*(ν N^3 + omegaStep N l*ν N) := by
  obtain ⟨C,_,r⟩ := expansion hk ku M
  obtain ⟨A,_,b⟩ := scales_eventually hk ku
  obtain ⟨D,hd,bd⟩ := value_bound
  refine ⟨C+D*(A+5),eventually_atTop.mp ?_⟩
  filter_upwards [r,b] with N c d
  intro l hl G hc
  have s := d l hl
  have a := s.split_estimate hd (bd _ s.q0 s.q1) G
  rw [show ν N*scale N l = ν N^3 + omegaStep N l*ν N by unfold scale; ring] at a
  rw [add_mul]
  exact (abs_sub_le _ (approx₂ l G) _).trans (add_le_add (c l hl G hc) a)

end StsV4.Partial.Expansion
end
end
