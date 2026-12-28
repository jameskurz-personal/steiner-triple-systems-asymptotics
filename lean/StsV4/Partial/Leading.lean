module

public import StsV4.Partial.Loop

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section
noncomputable section
namespace StsV4.Partial.Leading

open Finset PathFlips Prob.Finite
open scoped Classical

variable {N l : ℕ}

open Loop

def ν (N : ℕ) : ℝ := ((N:ℝ)-2)⁻¹
def den (N : ℕ) := (1+ν N)*(1+2*ν N)
def stepSize (N : ℕ) := 6/((N:ℝ)*(N-1))

lemma densities (N l : ℕ) :
    density N (l+1) = density N l - stepSize N ∧ q N (l+1) = q N l + stepSize N := by
  unfold q density stepSize
  push_cast
  rw [add_div,div_div_eq_mul_div,div_div_eq_mul_div]
  constructor <;> ring

lemma clear (hn : 3 ≤ N) : den N * stepSize N = 6 * ν N ^ 2 := by
  have n : (3:ℝ) ≤ N := by exact_mod_cast hn
  have a : (0:ℝ) < N := by linarith
  have b : (0:ℝ) < N-1 := by linarith
  have c : (0:ℝ) < N-2 := by linarith
  unfold den stepSize ν
  field_simp
  ring

lemma positive (hn : 3 ≤ N) (hp : 0 < density N (l+1)) : 0 < density N l := by
  have n : (3:ℝ) ≤ N := by exact_mod_cast hn
  have a : (0:ℝ) < N := by linarith
  have b : (0:ℝ) < N-1 := by linarith
  linarith [(densities N l).1,show 0 < stepSize N by unfold stepSize; positivity]

lemma shift (hn : 3 ≤ N) (hp : 0 < density N (l+1)) (P : Level N l) (f : Pair N) :
    theta (density N (l+1)) P f = theta (density N l) P f +
      omegaStep N l * (1+theta (density N l) P f) := by
  have := positive hn hp
  unfold theta omegaStep
  field_simp
  ring

lemma square (P : Level N l) (f : Pair N) (hp : 0 < density N l) :
    theta (density N l) P f ^ 2 = q N l / density N l +
      (1/density N l-2)*theta (density N l) P f := by
  unfold theta q leave
  split <;> field_simp <;> ring

theorem cancellation (hn : 3 ≤ N) (hp : 0 < density N (l+1)) (P : Level N l) (f : Pair N) :
    stepSize N * theta (density N l) P f * theta (density N (l+1)) P f =
      omegaStep N l * q N l +
      (omegaStep N l * (1-2*density N l) + stepSize N * omegaStep N l) *
        theta (density N l) P f := by
  have hp' := positive hn hp
  have hs : stepSize N = density N l - density N (l+1) := by linarith [(densities N l).1]
  rw [hs]
  unfold theta q omegaStep leave
  split <;> field_simp <;> ring

/-- Only finitely many rational scalars occur at a fixed order. -/
def Scalar (m : ℕ) (a : ℚ) : Prop :=
  a = 6 ∨ a = 1/6 ∨ (∃ d : ℕ, d ≤ 3 ∧ a = (d+1:ℚ)⁻¹) ∨
    (∃ v d : ℕ, v ≤ 2*m ∧ d ≤ 3 ∧ a = 2-v-d) ∨ (∃ d : ℕ, d ≤ 3 ∧ a = (-1)^d)

/-- The indices i,j record factors of ω and ν already supplied outside a term.
The third natural index bounds expression depth. Each sum has bounded arity,
so this bounds the number of monomials and their coefficients at fixed m.
Only inversion can introduce the two rational functions of q. -/
inductive Rem (N l m : ℕ) (inv : Bool) : ℕ → ℕ → ℕ → ℝ → Prop
  | zero {i j h} : Rem N l m inv i j h 0
  | atom {i j h} (G : Graph N) (cap : G.card ≤ m+3) (grade : m+1 ≤ G.card ∨
      (1 ≤ i+j ∧ m ≤ G.card+2*i+3*j)) : Rem N l m inv i j h (Phi l G)
  | pad {i j h k x} : Rem N l m inv i j h x → h ≤ k → Rem N l m inv i j k x
  | add {i j h k x y} : Rem N l m inv i j h x → Rem N l m inv i j k y →
      Rem N l m inv i j (max h k+1) (x+y)
  | sum {i j h} {α : Type} {s : Finset α} {f : α → ℝ} (cap : s.card ≤ 2^(2*m+3)) :
      (∀ a ∈ s, Rem N l m inv i j h (f a)) → Rem N l m inv i j (h+1) (∑ a ∈ s, f a)
  | neg {i j h x} : Rem N l m inv i j h x → Rem N l m inv i j (h+1) (-x)
  | rat {i j h x} (r : ℚ) : Scalar m r → Rem N l m inv i j h x →
      Rem N l m inv i j (h+1) ((r:ℝ)*x)
  | timesQ {i j h x} : Rem N l m inv i j h x → Rem N l m inv i j (h+1) (q N l*x)
  | om {i j h x} : Rem N l m inv (i+1) j h x → Rem N l m inv i j (h+1) (omegaStep N l*x)
  | nu {i j h x} : Rem N l m inv i (j+1) h x → Rem N l m inv i j (h+1) (ν N*x)
  | div1 {i j h x} : inv = true → Rem N l m inv i j h x → Rem N l m inv i j (h+1) (x/(1+q N l))
  | div2 {i j h x} : inv = true → Rem N l m inv i j h x → Rem N l m inv i j (h+1) (x/(1+2*q N l))

variable {m i j H : ℕ} {b : Bool} {x y : ℝ}
abbrev R (N l m : ℕ) := Rem N l m false

lemma Rem.resize {k : ℕ} (a : Rem N l m b i j H x) (le : H ≤ k) (eq : y = x) :
    Rem N l m b i j k y := eq.symm ▸ a.pad le

lemma Rem.sub {k : ℕ} (a : Rem N l m b i j H x) (c : Rem N l m b i j k y) :
    Rem N l m b i j (max H (k+1)+1) (x-y) := by rw [sub_eq_add_neg]; exact a.add c.neg

lemma Rem.lift (a : Rem N l m b i j H x) {k r : ℕ} (hk : i ≤ k) (hr : j ≤ r) :
    Rem N l m b k r H x := by
  induction a generalizing k r with
  | zero => exact .zero
  | atom G c h => exact .atom G c (by omega)
  | pad _ le h => exact (h hk hr).pad le
  | sum c _ h => exact .sum c (fun a ha => h a ha hk hr)
  | add _ _ ha hb => exact .add (ha hk hr) (hb hk hr)
  | neg _ h => exact .neg (h hk hr)
  | rat c e _ h => exact .rat c e (h hk hr)
  | timesQ _ h => exact .timesQ (h hk hr)
  | om _ h => exact .om (h (by omega) hr)
  | nu _ h => exact .nu (h hk (by omega))
  | div1 e _ h => exact .div1 e (h hk hr)
  | div2 e _ h => exact .div2 e (h hk hr)

lemma Rem.allow (a : Rem N l m b i j H x) : Rem N l m true i j H x := by
  induction a with
  | zero => exact .zero
  | atom G c h => exact .atom G c h
  | pad _ le h => exact h.pad le
  | sum c _ h => exact .sum c h
  | add _ _ ha hb => exact .add ha hb
  | neg _ h => exact .neg h
  | rat c e _ h => exact .rat c e h
  | timesQ _ h => exact .timesQ h
  | om _ h => exact .om h
  | nu _ h => exact .nu h
  | div1 _ _ h => exact .div1 rfl h
  | div2 _ _ h => exact .div2 rfl h

lemma Rem.mulν (a : Rem N l m b i j H x) : Rem N l m b i j (H+1) (ν N*x) :=
  .nu (a.lift le_rfl (Nat.le_succ _))
lemma Rem.den (a : Rem N l m b i j H x) : Rem N l m b i j (H+5) (Leading.den N*x) := by
  rw [Leading.den,show (1+ν N)*(1+2*ν N)*x = x+ν N*x+
    ((ν N*x+ν N*x)+(ν N*(ν N*x)+ν N*(ν N*x))) by ring]
  exact ((a.add a.mulν).add ((a.mulν.add a.mulν).add (a.mulν.mulν.add a.mulν.mulν))).pad (by omega)

def mixed (l : ℕ) (S F : Graph N) :=
  uExp fun P : Level N l => mon (density N (l+1)) S P * mon (density N l) F P

lemma exp_lin {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} {c : ℝ} :
    uExp (fun P => f P + c*g P) = uExp f + c*uExp g := by
  simpa using linear 1 c f g

lemma mix_step (hn : 3 ≤ N) (hp : 0 < density N (l+1)) {S F : Graph N}
    {f : Pair N} (hs : f ∉ S) (hf : f ∉ F) :
    mixed l (insert f S) F = mixed l S (insert f F) +
      omegaStep N l * (mixed l S F + mixed l S (insert f F)) := by
  unfold mixed uExp
  rw [← add_div,← mul_div_assoc,← add_div,← sum_add_distrib,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro P _
  simp only [mon,prod_insert hs,prod_insert hf,shift hn hp]
  ring

lemma mixed_empty (l : ℕ) (F : Graph N) : mixed l ∅ F = Phi l F := by
  unfold mixed Phi
  congr 1
  funext P
  rw [show mon (density N (l+1)) ∅ P = 1 by simp [mon],one_mul]

lemma mixed_bound (hn : 3 ≤ N) (hp : 0 < density N (l+1)) {S F : Graph N}
    (hd : Disjoint S F) (cap : S.card+F.card ≤ m+3) (hg : m+1 ≤ S.card+F.card ∨
      (1 ≤ i+j ∧ m ≤ S.card+F.card+2*i+3*j)) :
    R N l m i j (4*S.card) (mixed l S F) := by
  induction S using Finset.induction_on generalizing F i j with
  | empty =>
    rw [mixed_empty]
    simp only [card_empty] at cap hg
    exact .atom F (by omega) (by omega)
  | @insert f S hs ih =>
    obtain ⟨hf,hdis⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hs] at hg cap ⊢
    rw [mix_step hn hp hs hf]
    have a := ih (F := insert f F) (i := i) (j := j)
      (disjoint_insert_right.mpr ⟨hs,hdis⟩) (by rw [card_insert_of_notMem hf]; omega)
      (by rw [card_insert_of_notMem hf]; omega)
    have b := ih (i := i+1) (j := j) hdis (by omega) (by omega)
    exact (a.add (Rem.om (b.add (a.lift (Nat.le_succ _) le_rfl)))).pad (by omega)

lemma mixed_diff (hn : 3 ≤ N) (hp : 0 < density N (l+1)) {S F : Graph N}
    (hd : Disjoint S F) (cap : S.card+F.card ≤ m+3) (hg : m ≤ S.card+F.card+1) :
    R N l m 0 0 (4*S.card) (mixed l S F - Phi l (S ∪ F)) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    rw [mixed_empty,empty_union,sub_self]
    exact .zero
  | @insert f S hs ih =>
    obtain ⟨hf,hdis⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hs] at hg cap ⊢
    have h' : Disjoint S (insert f F) := disjoint_insert_right.mpr ⟨hs,hdis⟩
    have a := ih h' (by rw [card_insert_of_notMem hf]; omega) (by rw [card_insert_of_notMem hf]; omega)
    rw [mix_step hn hp hs hf,insert_union,← union_insert,add_sub_right_comm]
    have b := mixed_bound (m := m) (i := 1) (j := 0) hn hp hdis (by omega) (by omega)
    have c := mixed_bound (m := m) (i := 1) (j := 0) hn hp h'
      (by rw [card_insert_of_notMem hf]; omega) (by rw [card_insert_of_notMem hf]; omega)
    exact (a.add (Rem.om (b.add c))).pad (by omega)

def vertices (S : Graph N) := S.biUnion Subtype.val
def act (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Pair N) :=
  σ.finsetCongr.subtypeEquiv fun _ => by simp

def perm (σ : Equiv.Perm (Fin N)) (l : ℕ) : Equiv.Perm (Level N l) :=
  (Interop.levelEquiv N l).symm.trans ((packingRelabel σ l).trans (Interop.levelEquiv N l))

lemma equiv_theta (σ : Equiv.Perm (Fin N)) (p : ℝ) (P : Level N l) (f : Pair N) :
    theta p (perm σ l P) (act σ f) = theta p P f := by
  have e : (∃ t ∈ relabel σ P.val, f.val.map σ.toEmbedding ⊆ t) ↔
      ∃ t ∈ P.val, f.val ⊆ t := by
    constructor
    · rintro ⟨t,ht,h⟩
      refine ⟨_,(mem_relabel σ).mp ht,fun a ha => ?_⟩
      simpa using mem_map_of_mem σ.symm.toEmbedding (h (mem_map_of_mem σ.toEmbedding ha))
    · rintro ⟨t,ht,h⟩
      exact ⟨_,(map_mem_relabel σ).mpr ht,map_subset_map.mpr h⟩
  unfold theta leave
  change (if ∃ t ∈ relabel σ P.val, f.val.map σ.toEmbedding ⊆ t then (0:ℝ) else 1) / p - 1 = _
  simp only [e]

lemma mon_fix {σ : Equiv.Perm (Fin N)} {S : Graph N}
    (fix : ∀ a ∈ vertices S, σ a = a) (p : ℝ) (P : Level N l) :
    mon p S (perm σ l P) = mon p S P := by
  apply prod_congr rfl
  intro f hf
  have e : act σ f = f := by
    apply Subtype.ext
    change f.val.map σ.toEmbedding = f.val
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    change σ x ∈ f.val
    rw [fix x (mem_biUnion.mpr ⟨f,hf,hx⟩)]
    exact hx
  simpa only [e] using equiv_theta σ p P f

lemma phi_move {σ : Equiv.Perm (Fin N)} {G : Graph N} {e : Pair N} (l : ℕ)
    (fix : ∀ a ∈ vertices G, σ a = a) (he : e ∉ G) (hf : act σ e ∉ G) :
    Phi l (insert (act σ e) G) = Phi l (insert e G) := by
  unfold Phi uExp
  rw [← Equiv.sum_comp (perm σ l)]
  congr 1
  apply sum_congr rfl
  intro P _
  rw [mon,prod_insert hf,mon,prod_insert he,equiv_theta]
  exact congrArg (_ * ·) (mon_fix fix _ P)

def corr (l : ℕ) (S : Graph N) (t : Finset (Fin N)) :=
  summand l S t - mixed l S ∅ - ∑ f ∈ edges t, mixed l S {f}

lemma corr_fix {σ : Equiv.Perm (Fin N)} {S : Graph N} {t : Finset (Fin N)}
    (fix : ∀ a ∈ vertices S, σ a = a) (ht : t.card = 3) (l : ℕ) :
    corr l S (t.map σ.toEmbedding) = corr l S t := by
  have eq : summand l S (t.map σ.toEmbedding) = summand l S t := by
    rw [summand_eq _ (by rw [card_map,ht]),summand_eq _ ht,sum_filter,sum_filter,
      ← Equiv.sum_comp (perm σ (l+1))]
    congr 1
    apply sum_congr rfl
    intro Q _
    have a : t.map σ.toEmbedding ∈ (perm σ (l+1) Q).val ↔ t ∈ Q.val := map_mem_relabel σ
    simp only [a,mon_fix fix]
  rw [corr,corr,eq]
  congr 1
  symm
  refine sum_bij (fun f _ => act σ f)
    (fun f hf => edges_mem.mpr (map_subset_map.mpr (edges_mem.mp hf)))
    (fun _ _ _ _ h => (act σ).injective h) ?_ ?_
  · intro f hf
    refine ⟨(act σ).symm f,edges_mem.mpr ?_,Equiv.apply_symm_apply ..⟩
    apply (map_subset_map (f := σ.toEmbedding)).mp
    change (act σ ((act σ).symm f)).val ⊆ _
    rw [Equiv.apply_symm_apply]
    exact edges_mem.mp hf
  · intro f _
    unfold mixed uExp
    symm
    rw [← Equiv.sum_comp (perm σ l)]
    congr 1
    apply sum_congr rfl
    intro P _
    rw [mon_fix fix]
    simp only [mon,prod_singleton,equiv_theta]

lemma profile_perm (V t u : Finset (Fin N)) (he : t ∩ V = u ∩ V) (hc : t.card = u.card) :
    ∃ σ : Equiv.Perm (Fin N), (∀ a ∈ V, σ a = a) ∧ t.map σ.toEmbedding = u := by
  have c : (t \ V).card = (u \ V).card := by
    have a := card_sdiff_add_card_inter t V
    rw [he] at a
    have := card_sdiff_add_card_inter u V
    omega
  let e : ↥(t \ V) ≃ ↥(u \ V) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,c])
  let f : (↥V ⊕ ↥(t \ V)) → Fin N := Sum.elim Subtype.val Subtype.val
  let g : (↥V ⊕ ↥(t \ V)) → Fin N := Sum.elim Subtype.val (fun a => (e a).val)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) <;> simp [f] <;>
      grind [Subtype.ext]
  have inj' : Function.Injective g := by
    rintro (a|a) (b|b)
    · exact fun h => congrArg Sum.inl (Subtype.ext h)
    · intro h
      exact False.elim ((mem_sdiff.mp (e b).property).2 (show (e b).val ∈ V from
        (show a.val = (e b).val from h) ▸ a.property))
    · intro h
      exact False.elim ((mem_sdiff.mp (e a).property).2 (show (e a).val ∈ V from
        (show b.val = (e a).val from h.symm) ▸ b.property))
    · exact fun h => congrArg Sum.inr (e.injective (Subtype.ext h))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g inj inj'
  have fix (a) (ha : a ∈ V) : σ a = a := hσ (.inl ⟨a,ha⟩)
  refine ⟨σ,fix,eq_of_subset_of_card_le ?_ (by rw [card_map,hc])⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  change σ b ∈ u
  by_cases bh : b ∈ V
  · rw [fix b bh]
    exact (mem_inter.mp (he ▸ (show b ∈ t ∩ V from mem_inter.mpr ⟨hb,bh⟩) : b ∈ u ∩ V)).1
  let r : ↥(t \ V) := ⟨b,mem_sdiff.mpr ⟨hb,bh⟩⟩
  rw [show σ b = (e r).val from hσ (.inr r)]
  exact (mem_sdiff.mp (e r).property).1

lemma profile_card (V W : Finset (Fin N)) (hw : W ⊆ V) (kw : W.card ≤ 3) :
    ((triangles N).filter fun t => t ∩ V = W).card = (N-V.card).choose (3-W.card) := by
  have c : (univ \ V).card = N-V.card := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [← c,← card_powersetCard]
  refine card_bij (fun t _ => t \ V) ?_ ?_ ?_
  · intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    rw [mem_powersetCard,← b,← triangle_mem.mp a]
    exact ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),by
      have := card_sdiff_add_card_inter t V; omega⟩
  · intro t ht u hu h
    have a := (mem_filter.mp ht).2
    have b := (mem_filter.mp hu).2
    exact Finset.ext fun x => by
      have e := Finset.ext_iff.mp h x
      have i := Finset.ext_iff.mp (a.trans b.symm) x
      simp only [mem_inter,mem_sdiff] at *
      tauto
  · intro s hs
    obtain ⟨a,b⟩ := mem_powersetCard.mp hs
    have d (x) (h : x ∈ s) := (mem_sdiff.mp (a h)).2
    have ds : Disjoint s W := disjoint_left.mpr fun x hx hx' => d x hx (hw hx')
    refine ⟨s ∪ W,mem_filter.mpr ⟨triangle_mem.mpr (by rw [card_union_of_disjoint ds,b]; omega),
      ?_⟩,?_⟩ <;> ext x <;> simp only [mem_inter,mem_sdiff,mem_union] <;> grind

lemma vertex_count (S : Graph N) : (vertices S).card ≤ 2*S.card := by
  apply card_biUnion_le.trans
  simp [fun e : Pair N => e.property,mul_comm]

lemma power_cap (m : ℕ) : 8 ≤ 2^(2*m+3) :=
  pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : 3 ≤ 2*m+3)

lemma binomial (hn : 3 ≤ N) {d v : ℕ} (hv : v+d ≤ N) (vc : v ≤ 2*m) (dc : d ≤ 3) (a : R N l m i j H x) :
    R N l m i j (H+4*d) (ν N ^ d * ((N-v).choose d : ℝ) * x) := by
  induction d with
  | zero => simpa using a
  | succ d ih =>
    have z := ih (by omega) (by omega)
    have n : (3:ℝ) ≤ N := by exact_mod_cast hn
    have nz : (N:ℝ)-2 ≠ 0 := by linarith
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (N-v) d)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show d ≤ N-v by omega),
      Nat.cast_sub (by omega : v ≤ N)] at e
    push_cast at e
    have r := Rem.rat ((d+1:ℚ)⁻¹) (Or.inr (Or.inr (Or.inl ⟨d,by omega,rfl⟩)))
      (z.add (Rem.rat (2-v-d:ℚ) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v,d,vc,by omega,rfl⟩)))) z.mulν))
    refine r.resize (by omega) ?_
    push_cast
    have hν : ν N * ((N:ℝ)-2) = 1 := inv_mul_cancel₀ nz
    rw [pow_succ]
    field_simp
    linear_combination (ν N ^ d * ν N * x) * e +
      (ν N ^ d * ((N-v).choose d : ℝ) * x) * hν

lemma average (hn : 3 ≤ N) (S : Graph N) (sc : S.card ≤ m) (f : Finset (Fin N) → ℝ)
    (fix : ∀ σ : Equiv.Perm (Fin N), (∀ a ∈ vertices S, σ a = a) →
      ∀ t : Finset (Fin N), t.card = 3 → f (t.map σ.toEmbedding) = f t)
    (ok : ∀ t : Finset (Fin N), t.card = 3 → R N l m 0 0 H (ν N^(t ∩ vertices S).card * f t)) :
    R N l m 0 0 (H+13+1) (den N * ((∑ t ∈ triangles N, f t) / (N.choose 3 : ℝ))) := by
  let V := vertices S
  have n : (3:ℝ) ≤ N := by exact_mod_cast hn
  have a : (0:ℝ) < N := by linarith
  have b : (0:ℝ) < N-1 := by linarith
  have c : (0:ℝ) < N-2 := by linarith
  have eq : den N / (N.choose 3 : ℝ) = 6*ν N^3 := by
    rw [choose_three hn]
    unfold den ν
    field_simp
    ring
  rw [show den N * ((∑ t ∈ triangles N, f t) / (N.choose 3 : ℝ)) =
    den N / (N.choose 3 : ℝ) * ∑ t ∈ triangles N, f t by ring,eq,
    ← sum_fiberwise_of_maps_to (g := fun t => t ∩ V) (t := V.powerset)
      (fun _ _ => mem_powerset.mpr inter_subset_right),mul_sum]
  have vl : V.card ≤ 2*m := (vertex_count S).trans (by omega)
  apply Rem.sum (by rw [card_powerset]; exact pow_le_pow_right₀ (by decide) (by omega))
  intro W hw
  let A := (triangles N).filter fun t => t ∩ V = W
  rcases A.eq_empty_or_nonempty with h|⟨t,ht⟩
  · change R N l m 0 0 (H+13) (_ * ∑ u ∈ A, f u)
    rw [h,sum_empty,mul_zero]
    exact .zero
  obtain ⟨ht',he⟩ := mem_filter.mp ht
  have ct := triangle_mem.mp ht'
  have same (u) (hu : u ∈ A) : f u = f t := by
    obtain ⟨m',e⟩ := mem_filter.mp hu
    obtain ⟨σ,hs,hσ⟩ := profile_perm V t u (he.trans e.symm) (ct.trans (triangle_mem.mp m').symm)
    rw [← hσ,fix σ hs t ct]
  have k : W.card ≤ 3 := by rw [← he,← ct]; exact card_le_card inter_subset_left
  have hsub : t \ V ⊆ univ \ V := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have cv := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at cv
  have cl := card_sdiff_add_card_inter t V
  rw [he] at cl
  have nv : V.card ≤ N := by simpa using card_le_univ V
  have base : R N l m 0 0 H (ν N ^ W.card * f t) := by
    have p := ok t ct
    rw [← he]
    exact p
  change R N l m 0 0 (H+13) (_ * ∑ u ∈ A, f u)
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul,show A.card = _ from
    profile_card V W (mem_powerset.mp hw) k]
  have p := Rem.rat 6 (Or.inl rfl) (binomial hn (v := V.card) (d := 3-W.card) (by omega) vl (by omega) base)
  refine p.resize (by omega) ?_
  push_cast
  rw [show ν N ^ 3 = ν N ^ (3-W.card)*ν N ^ W.card by rw [← pow_add,Nat.sub_add_cancel k]]
  ring

lemma expand (l : ℕ) (S : Graph N) (t : Finset (Fin N)) :
    summand l S t = (-1:ℝ)^((edges t ∩ S).card) *
      ∑ F ∈ (edges t).powerset, mixed l (S \ edges t) F := by
  rw [summand]
  congr 1
  unfold mixed
  rw [← Prob.Finite.exp_sum]
  congr 1
  funext P
  rw [prod_one_add,mul_comm,mul_sum]
  rfl

lemma disjoint_expand (l : ℕ) {S : Graph N} {t : Finset (Fin N)}
    (hd : Disjoint S (edges t)) :
    corr l S t = ∑ F ∈ (edges t).powerset with 2 ≤ F.card, mixed l S F := by
  let E := edges t
  rw [corr,expand,disjoint_iff_inter_eq_empty.mp hd.symm,card_empty,pow_zero,one_mul,
    sdiff_eq_self_of_disjoint hd]
  have a : (E.powerset.filter fun F => F.card < 2) = insert ∅ (E.image singleton) := by
    ext F
    simp only [mem_filter,mem_powerset,mem_insert,mem_image]
    constructor
    · rintro ⟨h,c⟩
      rcases (show F.card = 0 ∨ F.card = 1 by omega) with e|e
      · exact .inl (card_eq_zero.mp e)
      obtain ⟨f,rfl⟩ := card_eq_one.mp e
      exact .inr ⟨f,h (mem_singleton_self _),rfl⟩
    rintro (rfl|⟨f,hf,rfl⟩) <;> simp [*]
  have eq := sum_filter_add_sum_filter_not E.powerset (fun F => 2 ≤ F.card) (mixed l S)
  simp only [not_le,a,sum_insert (by simp : (∅ : Graph N) ∉ E.image singleton),
    sum_image (by exact fun _ _ _ _ e => singleton_injective e : Set.InjOn singleton (E : Set (Pair N)))] at eq
  change (∑ F ∈ E.powerset, mixed l S F) - _ - (∑ f ∈ E, mixed l S {f}) = _
  rw [← eq]
  ring

lemma through (e : Pair N) :
    ((triangles N).filter fun t => e.val ⊆ t).card = N-2 := by
  have he : ∀ t, e.val ⊆ t ↔ t ∩ e.val = e.val := fun _ => inter_eq_right.symm
  simp_rw [he]
  rw [profile_card _ _ (Subset.refl _) (by rw [e.property]; decide),e.property]
  simp

lemma linear_zero (hn : 3 ≤ N) (hp : 0 < density N (l+1)) (S : Graph N) :
    (∑ t ∈ triangles N, ∑ f ∈ edges t, mixed l S {f}) = 0 := by
  simp only [edges,sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter,sum_const,through,nsmul_eq_mul,← mul_sum]
  suffices a : (∑ f : Pair N, mixed l S {f}) = 0 by rw [a,mul_zero]
  unfold mixed
  rw [← Prob.Finite.exp_sum]
  simp only [mon,prod_singleton,← mul_sum,sum_theta (by omega : 2 ≤ N) _ (positive hn hp).ne',
    mul_zero,uExp,sum_const_zero,zero_div]

lemma repeated (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {S : Graph N} (hs : m ≤ S.card + 1) (sc : S.card ≤ m) {f : Pair N} (hf : f ∈ S) :
    R N l m 0 0 (4*m+13) (ν N^2*mixed l S {f}) := by
  let B := S.erase f
  have fb : f ∉ B := notMem_erase _ _
  have hb : m ≤ B.card+2 := by unfold B; rw [card_erase_of_mem hf]; omega
  have cap : B.card ≤ m := (card_le_card (erase_subset _ _)).trans sc
  have p : R N l m 1 0 (4*B.card) (mixed l B ∅) := mixed_bound hn hp (disjoint_empty_right _) (by simp; omega) (by omega)
  have u : R N l m 1 0 (4*B.card) (mixed l B {f}) := mixed_bound hn hp
    (by simp [fb]) (by simp; omega) (by omega)

  have e : stepSize N * mixed l S {f} = omegaStep N l *
      (q N l*mixed l B ∅ + ((q N l*mixed l B {f}+q N l*mixed l B {f})-mixed l B {f}) +
      stepSize N*mixed l B {f}) := by
    have s : S = insert f B := (insert_erase hf).symm
    rw [s]
    unfold mixed uExp
    simp only [← mul_div_assoc,← add_div,← sub_div,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib,mon,prod_insert fb,prod_empty,prod_singleton,mul_one]
    congr 1
    apply sum_congr rfl
    intro P _
    have ec := cancellation hn hp P f
    unfold q at ec ⊢
    linear_combination (∏ a ∈ B, theta (density N (l+1)) P a) * ec
  have d := ((p.timesQ.add ((u.timesQ.add u.timesQ).sub u)).den).add
    (show R N l m 1 0 (4*B.card+3) (6*ν N^2*mixed l B {f}) by
      convert Rem.rat 6 (Or.inl rfl) u.mulν.mulν using 1
      push_cast
      ring)
  have z := Rem.rat (1/6) (Or.inr (Or.inl rfl)) (Rem.om (i := 0) d)
  refine z.resize (by omega) ?_
  push_cast
  linear_combination den N / 6 * e - (mixed l S {f} - omegaStep N l*mixed l B {f}) / 6 * clear hn

lemma Rem.paid {k : ℕ} (a : R N l m 0 k H x) : R N l m 0 0 (H+k) (ν N^k*x) := by
  induction k generalizing H x with
  | zero => simpa using a
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    exact (ih (Rem.nu a)).pad (by omega)

lemma expanded_bound (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    (S : Graph N) (t : Finset (Fin N)) (sc : S.card ≤ m) (ht : t.card = 3)
    (hj : 1 ≤ j) (hs : m ≤ (S \ edges t).card+3*j) :
    R N l m 0 j (4*m+2) (summand l S t) := by
  rw [expand]
  have ec : (edges t).card = 3 := pairs_in _ ht
  have cap := (card_le_card (sdiff_subset (s := S) (t := edges t))).trans sc
  have a : R N l m 0 j (4*m+1) (∑ F ∈ (edges t).powerset, mixed l (S \ edges t) F) := by
    apply Rem.sum (by rw [card_powerset,ec]; exact power_cap m)
    intro F hF
    have c := card_le_card (mem_powerset.mp hF)
    exact (mixed_bound (m := m) (i := 0) (j := j) hn hp (disjoint_left.mpr
      fun _ a b => (mem_sdiff.mp a).2 (mem_powerset.mp hF b)) (by omega) (by omega)).pad (by omega)
  have le : (edges t ∩ S).card ≤ 3 := ec ▸ card_le_card inter_subset_left
  simpa using Rem.rat ((-1:ℚ)^(edges t ∩ S).card)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,le,rfl⟩)))) a

lemma high_terms (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {S : Graph N} (hs : m ≤ S.card+1) (sc : S.card ≤ m)
    {t : Finset (Fin N)} (ht : t.card = 3) (hd : Disjoint S (edges t)) :
    R N l m 0 0 (4*S.card+1) (corr l S t) := by
  have ec : (edges t).card = 3 := pairs_in _ ht
  rw [disjoint_expand l hd]
  apply Rem.sum
  · apply (card_filter_le ..).trans
    rw [card_powerset,ec]
    exact power_cap m
  intro F hF
  obtain ⟨a,b⟩ := mem_filter.mp hF
  have := card_le_card (mem_powerset.mp a)
  exact mixed_bound hn hp (hd.mono_right (mem_powerset.mp a)) (by omega) (by omega)

lemma corr_bound (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {S : Graph N} (hs : m ≤ S.card+1) (sc : S.card ≤ m) (t : Finset (Fin N)) (ht : t.card = 3) :
    R N l m 0 0 (4*m+22) (ν N^(t ∩ vertices S).card * corr l S t) := by
  let k := (t ∩ vertices S).card
  have kc : k ≤ 3 := (card_le_card inter_subset_left).trans ht.le
  by_cases hd : Disjoint S (edges t)
  · exact (Rem.paid ((high_terms hn hp hs sc ht hd).lift le_rfl (Nat.zero_le k))).pad (by omega)
  obtain ⟨f,hf,hf'⟩ := not_disjoint_iff.mp hd
  have hk : 2 ≤ k := by
    rw [← f.property]
    exact card_le_card (subset_inter (edges_mem.mp hf')
      (fun _ ha => mem_biUnion.mpr ⟨f,hf,ha⟩))
  have ct : (edges t).card = 3 := pairs_in _ ht
  have s := card_sdiff_add_card_inter S (edges t)
  have le := card_le_card (inter_subset_right (s₁ := S) (s₂ := edges t))
  rw [corr,mul_sub,mul_sub,mul_sum]
  have p := Rem.paid (expanded_bound (m := m) (j := k) hn hp S t sc ht (by omega) (by omega))
  have u := Rem.paid (mixed_bound (m := m) (i := 0) (j := k) hn hp (disjoint_empty_right S)
    (by simp; omega) (by omega))
  have linear : R N l m 0 0 (4*m+18+1) (∑ e ∈ edges t, ν N^k*mixed l S {e}) := by
    apply Rem.sum (by rw [ct]; have := power_cap m; omega)
    intro e _
    by_cases he : e ∈ S
    · have a := repeated hn hp hs sc he
      have c := Rem.paid (a.lift le_rfl (Nat.zero_le (k-2)))
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk] at c
      exact c.pad (by omega)
    have dis : Disjoint S {e} := by simp [he]
    exact (Rem.paid (mixed_bound (m := m) (i := 0) (j := k) hn hp dis
      (by simp; omega) (by omega))).pad (by omega)
  exact ((p.sub u).sub linear).pad (by omega)

theorem X_expansion (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {S : Graph N} (hs : m ≤ S.card+1) (sc : S.card ≤ m) :
    R N l m 0 0 (4*m+40) (den N * (X l S - Phi l S)) := by
  have a := average hn S sc (corr l S) (fun _ fix _ ht => corr_fix fix ht l)
    (corr_bound hn hp hs sc)
  have c : (N.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have b := mixed_diff (m := m) hn hp (disjoint_empty_right S) (by simp; omega) (by simpa using hs)
  rw [union_empty] at b
  unfold corr at a
  rw [sum_sub_distrib,sum_sub_distrib,linear_zero hn hp,sub_zero,sum_const,nsmul_eq_mul,
    show (triangles N).card = N.choose 3 by simp [triangles],sub_div,mul_div_cancel_left₀ _ c] at a
  refine (a.add b.den).resize (by omega) ?_
  unfold X
  ring

variable {u v w : Fin N}

def tri (u v w : Fin N) : Finset (Fin N) := {u,v,w}

lemma pair_diff (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    pair u v a ≠ pair u w b ∧ pair u v a ≠ pair v w c ∧ pair u w b ≠ pair v w c := by
  have d : ∀ e f : Pair N, e = f → ∀ x, x ∈ e.val ↔ x ∈ f.val := by
    rintro e _ rfl x; rfl
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simpa [pair,a.symm,c] using d _ _ h v
  · simpa [pair,a,b] using d _ _ h u
  · simpa [pair,a,b] using d _ _ h u

lemma tri_edges (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :
    edges (tri u v w) = {pair u v a,pair u w b,pair v w c} := by
  symm
  obtain ⟨ab,ac,bc⟩ := pair_diff a b c
  apply eq_of_subset_of_card_le _ (by rw [edges,tri,pairs_in _ (card_triple a b c),
    card_triple ab ac bc])
  intro e he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp [edges_mem,pair,tri,insert_subset_iff]

lemma fresh {G : Graph N} (hw : w ∉ vertices G) (b : u ≠ w) : pair u w b ∉ G :=
  fun he => hw (mem_biUnion.mpr ⟨_,he,by simp [pair]⟩)

def main (l : ℕ) (G : Graph N) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w) :=
  Phi l G + Phi l (insert (pair u v a) G) + Phi l (insert (pair u w b) G) +
  Phi l (insert (pair v w c) G)

lemma fresh_expansion (hn : 3 ≤ N) (hp : 0 < density N (l+1)) {G : Graph N}
    (hg : G.card+1 = m) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ vertices G) :
    R N l m 0 0 (4*m+8) (summand l G (tri u v w) - main l G a b c) := by
  have f := fresh hw b
  have g := fresh hw c
  have hd : Disjoint G (edges (tri u v w)) := by
    rw [tri_edges a b c]
    simp [he,f,g]
  have high := high_terms hn hp hg.ge (by omega) (show (tri u v w).card = 3 from card_triple a b c) hd
  have one (e : Pair N) (h : e ∉ G) :
      R N l m 0 0 (4*G.card) (mixed l G {e}-Phi l (insert e G)) := by
    simpa using mixed_diff (m := m) hn hp (S := G) (F := {e}) (by simp [h]) (by simp; omega) (by omega)
  have z := mixed_diff (m := m) hn hp (disjoint_empty_right G) (by simp; omega) (by omega)
  rw [union_empty] at z
  obtain ⟨ab,ac,bc⟩ := pair_diff a b c
  unfold corr at high
  rw [tri_edges a b c,sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton] at high
  refine ((((high.add z).add (one _ he)).add (one _ f)).add (one _ g)).resize (by omega) ?_
  unfold main
  ring

lemma Y_sum (l : ℕ) (G : Graph N) (a : u ≠ v) :
    Y l G (pair u v a) =
    (∑ x ∈ univ \ ({u,v} : Finset _), summand l G (tri u v x))/((N:ℝ)-2) := by
  rw [Y]
  congr 1
  symm
  refine sum_bij (fun x _ => tri u v x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp at hx
    exact mem_filter.mpr ⟨triangle_mem.mpr (card_triple a (Ne.symm hx.1) (Ne.symm hx.2)),
      by simp [pair,tri,insert_subset_iff]⟩
  · intro x hx y hy e
    have h : x ∈ tri u v y := e ▸ (show x ∈ tri u v x by simp [tri])
    simp [tri] at h hx hy
    tauto
  · intro t ht
    obtain ⟨h,k⟩ := mem_filter.mp ht
    simp [pair,insert_subset_iff] at k
    obtain ⟨x,hx,hy,rfl⟩ := exists_third (triangle_mem.mp h) a k.1 k.2
    exact ⟨x,by simp [hx,hy],rfl⟩

theorem Y_expansion (hn : 3 ≤ N) (hp : 0 < density N (l+1)) {G : Graph N}
    (hg : G.card+1 = m) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ vertices G) :
    R N l m 0 0 (4*m+9) (Y l G (pair u v a) - main l G a b c) := by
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
      (∑ x ∈ U ∩ vertices G, ν N*(f x - f w)) + (f w - main l G a b c) := by
    have e : (∑ x ∈ U ∩ vertices G, ν N*(f x-f w)) = ∑ x ∈ U, ν N*(f x-f w) := by
      apply sum_subset inter_subset_left
      intro x hx ho
      have xg : x ∉ vertices G := fun h => ho (mem_inter.mpr ⟨hx,h⟩)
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
        have fix (r) (hr : r ∈ vertices G) : σ r = r :=
          Equiv.swap_apply_of_ne_of_ne (fun e => xg (e ▸ hr)) (fun e => hw (e ▸ hr))
        have mm : (tri u v x).map σ.toEmbedding ∈ (perm σ (l+1) P).val ↔
            tri u v x ∈ P.val := map_mem_relabel σ
        simp only [mm,mon_fix fix]
      rw [heq,sub_self,mul_zero]
    rw [e,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sc,Y_sum l G a,ν]
    unfold f U
    field_simp
    ring
  have val (x) (hx : x ∈ U) : R N l m 0 1 (4*m+2) (f x) := by
    simp [U] at hx
    apply expanded_bound hn hp G (tri u v x) (by omega) (card_triple a (Ne.symm hx.1) (Ne.symm hx.2)) (by decide)
    have sd := card_sdiff_add_card_inter G (edges (tri u v x))
    rw [tri_edges a (Ne.symm hx.1) (Ne.symm hx.2)] at sd ⊢
    have hh : (G ∩ {pair u v a,pair u x (Ne.symm hx.1),pair v x (Ne.symm hx.2)}).card ≤ 2 := by
      apply le_trans (card_le_card (t := {pair u x (Ne.symm hx.1),pair v x (Ne.symm hx.2)}) ?_) card_le_two
      intro z hz
      simp only [mem_inter,mem_insert,mem_singleton] at hz ⊢
      grind
    omega
  rw [eq]
  have vs : (U ∩ vertices G).card ≤ 2^(2*m+3) := by
    apply (card_le_card inter_subset_right).trans
    apply (vertex_count G).trans
    have := Nat.lt_two_pow_self (n := 2*m+3)
    omega
  have s : R N l m 0 0 (4*m+5+1) (∑ x ∈ U ∩ vertices G, ν N*(f x-f w)) := by
    apply Rem.sum vs
    intro x hx
    exact (Rem.nu (j := 0) ((val x (mem_inter.mp hx).1).sub
      (val w (by simp [U,b.symm,c.symm])))).pad (by omega)
  exact (s.add (fresh_expansion hn hp hg a b c he hw)).pad (by omega)

lemma Rem.q_next (hn : 3 ≤ N) (a : R N l m 0 0 H x) :
    R N l m 0 0 (H+7) (Leading.den N*q N (l+1)*x) := by
  rw [(densities N l).2,mul_add,clear hn,add_mul,mul_assoc]
  have p : R N l m 0 0 (H+3) (6*ν N^2*x) := by
    convert Rem.rat 6 (Or.inl rfl) a.mulν.mulν using 1
    push_cast
    ring
  exact (a.timesQ.den.add p).pad (by omega)

lemma Rem.p_next (hn : 3 ≤ N) (a : R N l m 0 0 H x) :
    R N l m 0 0 (H+9) (Leading.den N*density N (l+1)*x) := by
  refine (a.den.sub (Rem.q_next hn a)).resize (by omega) ?_
  unfold q
  ring

lemma lower (a : R N l m 0 1 H x) : R N l m 0 0 (H+12) ((1-den N^2)*x) := by
  have r := Rem.nu (j := 0) a
  have d : R N l m 0 0 (H+5) ((den N-1)*x) := by
    refine (((r.add r).add r).add (r.mulν.add r.mulν)).resize (by omega) ?_
    unfold den
    ring
  refine (d.add d.den).neg.resize (by omega) ?_
  ring

/-- Lemma 3.6. The right side uses the graded finite-sum rules before inversion. -/
theorem leading [Nonempty (Level N (l+1))] (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {G : Graph N} (hg : G.card+1 = m) (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (he : pair u v a ∉ G) (hw : w ∉ vertices G) :
    R N l m 0 0 (4*m+60) (Phi l (insert (pair u v a) G) +
      q N l * Phi l (insert (pair u w b) G) + q N l * Phi l (insert (pair v w c) G)) := by
  have r := Rem.q_next hn (X_expansion (m := m) hn hp (S := G) (by omega) (by omega))
  have s := Rem.p_next hn (X_expansion (m := m) hn hp (S := insert (pair u v a) G)
    (by rw [card_insert_of_notMem he]; omega) (by rw [card_insert_of_notMem he]; omega))
  have z := Rem.q_next hn (Y_expansion hn hp hg a b c he hw).den
  have f (e : Pair N) (h : e ∉ G) : R N l m 0 1 0 (Phi l (insert e G)) :=
    .atom _ (by rw [card_insert_of_notMem h]; omega) (by rw [card_insert_of_notMem h]; omega)
  have y := f _ (fresh hw b)
  have t := f _ (fresh hw c)
  have d := lower (((f _ he).add y.timesQ).add t.timesQ)
  have p := Rem.rat 6 (Or.inl rfl) (Rem.nu (j := 0) (y.add t)).mulν.den
  refine ((((r.sub s).sub z).sub p).add d).resize (by omega) ?_
  push_cast
  unfold main
  have hloop := loop hp G _ he
  have dq := (densities N l).2
  have sp : density N (l+1)+q N (l+1) = 1 := by unfold q; ring
  linear_combination -den N^2 * hloop - den N^2 * Phi l (insert (pair u v a) G) * sp -
    den N^2 * (Phi l (insert (pair u w b) G)+Phi l (insert (pair v w c) G)) * dq -
    den N * (Phi l (insert (pair u w b) G)+Phi l (insert (pair v w c) G)) * clear hn

lemma change_end {G : Graph N} (l : ℕ) (a : u ≠ v) (b : u ≠ w)
    (hv : v ∉ vertices G) (hw : w ∉ vertices G) :
    Phi l (insert (pair u w b) G) = Phi l (insert (pair u v a) G) := by
  let σ := Equiv.swap v w
  have fix (x) (hx : x ∈ vertices G) : σ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => hv (e ▸ hx)) (fun e => hw (e ▸ hx))
  have e : act σ (pair u v a) = pair u w b := by
    apply Subtype.ext
    change ({u,v} : Finset _).map σ.toEmbedding = {u,w}
    simp [σ,Equiv.swap_apply_of_ne_of_ne a b]
  rw [← e]
  exact phi_move l fix (fresh hv a) (e.symm ▸ fresh hw b)

lemma third {V : Finset (Fin N)} (h : V.card+3 ≤ N) (u v : Fin N) :
    ∃ w, u ≠ w ∧ v ≠ w ∧ w ∉ V := by
  have c : (insert u (insert v V)).card < (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_insert_le u (insert v V)
    have := card_insert_le v V
    omega
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card c
  simp only [mem_insert,not_or] at hw
  exact ⟨w,Ne.symm hw.1,Ne.symm hw.2.1,hw.2.2⟩

/-- Lemma 3.7. Three free labels suffice for all diagonal reductions. -/
theorem inversion [Nonempty (Level N (l+1))] (hn : 3 ≤ N) (hp : 0 < density N (l+1))
    {G : Graph N} (hg : G.card+1 = m) (room : (vertices G).card+3 ≤ N)
    (e : Pair N) (he : e ∉ G) :
    Rem N l m true 0 0 (4*m+72) (Phi l (insert e G)) := by
  have q0 : 0 ≤ q N l := by
    have n : (3:ℝ) ≤ N := by exact_mod_cast hn
    have a : (0:ℝ) < N := by linarith
    have b : (0:ℝ) < N-1 := by linarith
    unfold q density
    rw [sub_sub_cancel]
    positivity
  have both {u v : Fin N} (a : u ≠ v) (hu : u ∉ vertices G) (hv : v ∉ vertices G) :
      Rem N l m true 0 0 (4*m+61) (Phi l (insert (pair u v a) G)) := by
    obtain ⟨w,b,c,hw⟩ := third room u v
    have r := (leading hn hp hg a b c (fresh hv a) hw).allow
    rw [change_end l a b hv hw,change_end l a.symm c hu hw,← pair_symm u v a] at r
    convert Rem.div2 rfl r using 1
    field_simp
    ring
  have one {u v : Fin N} (a : u ≠ v) (hv : v ∉ vertices G) :
      Rem N l m true 0 0 (4*m+65) (Phi l (insert (pair u v a) G)) := by
    obtain ⟨w,b,c,hw⟩ := third room u v
    have r := (leading hn hp hg a b c (fresh hv a) hw).allow
    rw [change_end l a b hv hw] at r
    refine (Rem.div1 rfl (r.sub (both c hv hw).timesQ)).resize (by omega) ?_
    field_simp
    ring
  obtain ⟨u,v,a,rfl⟩ := as_pair e
  obtain ⟨w,b,c,hw⟩ := third room u v
  have r := (leading hn hp hg a b c he hw).allow
  refine ((r.sub (one c hw).timesQ).sub (one b hw).timesQ).resize (by omega) ?_
  ring

/-- A statement for arbitrary graphs with a sufficient numerical bound on N. -/
theorem inversion_graph [Nonempty (Level N (l+1))] (hp : 0 < density N (l+1))
    (S : Graph N) (hs : S.card = m) (hm : 2 ≤ m) (hn : 2*m+1 ≤ N) :
    Rem N l m true 0 0 (4*m+72) (Phi l S) := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < S.card by omega)
  have a : (S.erase e).card+1 = m := by rw [card_erase_of_mem he]; omega
  have v := vertex_count (S.erase e)
  have u := inversion (by omega : 3 ≤ N) hp a (by omega) e (notMem_erase e S)
  rwa [insert_erase he] at u

end StsV4.Partial.Leading
end
end
