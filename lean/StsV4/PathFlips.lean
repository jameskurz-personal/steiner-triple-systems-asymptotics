module

public import Mathlib

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
open Filter Topology Real Finset

namespace StsV4.PathFlips

variable {N : ℕ}

/-! A discrete layer argument. Peel off the smallest absolute entry at
each step. The square of the entry in layer k costs at most 4 K²/k. -/
theorem layer_bound (y : Fin N → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hy : ∀ S : Finset (Fin N), |∑ i ∈ S, y i| ≤ K * √(S.card : ℝ))
    (S : Finset (Fin N)) :
    ∑ i ∈ S, (y i)^2 ≤ (2*K)^2 * (harmonic S.card : ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => |y j|) hn
    have aux (T : Finset (Fin N)) (ht : T ⊆ S) :
        |∑ j ∈ T, y j| ≤ K * √(S.card : ℝ) :=
      (hy T).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast card_le_card ht)) hk)
    have h : (S.card : ℝ) * |y i| ≤ 2*K*√(S.card : ℝ) := by
      calc
        _ = ∑ _j ∈ S, |y i| := by simp
        _ ≤ ∑ j ∈ S, |y j| := sum_le_sum hmin
        _ = (∑ j ∈ S with 0 ≤ y j, y j) - ∑ j ∈ S with ¬0 ≤ y j, y j := by
          rw [← sum_filter_add_sum_filter_not S (fun j => 0 ≤ y j) (fun j => |y j|)]
          congr 1
          · exact sum_congr rfl fun j hj => abs_of_nonneg (mem_filter.mp hj).2
          · rw [← sum_neg_distrib]
            exact sum_congr rfl fun j hj => abs_of_neg (lt_of_not_ge (mem_filter.mp hj).2)
        _ ≤ _ := by
          have hp := (abs_le.mp (aux _ (filter_subset (fun j => 0 ≤ y j) S))).2
          have hm := (abs_le.mp (aux _ (filter_subset (fun j => ¬0 ≤ y j) S))).1
          linarith
    have hc : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
    have hs := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hc.le] at hs
    have hi' : (y i)^2 ≤ (2*K)^2 * (S.card : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc]
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [hs]
    have hh : (harmonic S.card : ℝ) =
        (harmonic (S.erase i).card : ℝ) + (S.card : ℝ)⁻¹ := by
      have he := card_erase_add_one hi
      simpa only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, he]
        using congrArg (fun x : ℚ => (x : ℝ)) (harmonic_succ (S.erase i).card)
    rw [← sum_erase_add _ _ hi, hh, mul_add]
    exact add_le_add (ih _ (erase_ssubset hi)) hi'

theorem weighted_bound (y a : Fin N → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hy : ∀ S : Finset (Fin N), |∑ i ∈ S, y i| ≤ K * √(S.card : ℝ))
    (ha : ∑ i, (a i)^2 = 1) :
    |∑ i, a i * y i| ≤ 2*K*√(harmonic N : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq univ a y
  rw [ha,one_mul] at h
  have hl := layer_bound y hk hy univ
  rw [card_univ,Fintype.card_fin] at hl
  have hn : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  exact h.trans hl

/-- Lemma 3.3. Symmetry is unnecessary. -/
theorem rectangles_to_norm (X : Fin N → Fin N → ℝ) {K : ℝ} (hk : 0 < K)
    (hr : ∀ S T : Finset (Fin N),
      |∑ i ∈ S, ∑ j ∈ T, X i j| ≤ K * √((S.card : ℝ)*T.card))
    (a b : Fin N → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ j, (b j)^2 = 1) :
    |∑ i, ∑ j, a i * X i j * b j| ≤ 8*K*log (2*N) := by
  have hn : 0 < N := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at ha
  have hp : 0 ≤ (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    positivity
  have h (S : Finset (Fin N)) :
      |∑ i ∈ S, ∑ j, b j * X i j| ≤ (2*K*√(harmonic N : ℝ)) * √(S.card : ℝ) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have aux (T : Finset (Fin N)) :
        |∑ j ∈ T, ∑ i ∈ S, X i j| ≤ K*√(S.card : ℝ)*√(T.card : ℝ) := by
      rw [sum_comm, mul_assoc, ← Real.sqrt_mul (by positivity)]
      exact hr S T
    apply (weighted_bound _ b (by positivity) aux hb).trans
    exact le_of_eq (by ring)
  have hw := weighted_bound _ a (by positivity) h ha
  simp_rw [mul_sum, show ∀ i j, a i * (b j * X i j) = a i * X i j * b j from
    fun i j => by ring] at hw
  apply hw.trans
  rw [show 2*(2*K*√(harmonic N : ℝ))*√(harmonic N : ℝ) = 4*K*(√(harmonic N : ℝ))^2 by ring,
      Real.sq_sqrt hp, Real.log_mul (by norm_num) (by positivity)]
  have hl : 1 / 2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hl' := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn)
  nlinarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hk.le]


open scoped Classical
open SimpleGraph

abbrev Blocks (N : ℕ) := Finset (Finset (Fin N))

def Packing (P : Blocks N) : Prop :=
  (∀ t ∈ P, t.card = 3) ∧ ∀ t ∈ P, ∀ s ∈ P, ∀ x u, x ≠ u →
    x ∈ t → u ∈ t → x ∈ s → u ∈ s → t = s

variable {P : Blocks N} {y z u v : Fin N}

def covered (P : Blocks N) (x u : Fin N) := ∃ t ∈ P, x ∈ t ∧ u ∈ t

def outside (y z u : Fin N) := u ≠ y ∧ u ≠ z

def link (P : Blocks N) (y z : Fin N) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ outside y z u ∧ outside y z v ∧
    ∃ t ∈ P, u ∈ t ∧ v ∈ t ∧ (y ∈ t ∨ z ∈ t)
  symm := by
    constructor
    rintro u v ⟨h,a,b,t,ht,hu,hv,hr⟩
    exact ⟨h.symm,b,a,t,ht,hv,hu,hr⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Closed (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :=
  ∀ ⦃u v⦄, (link P y z).Adj u v → C u → C v

def active (y z : Fin N) (C : Fin N → Prop) (t : Finset (Fin N)) :=
  ∃ u ∈ t, outside y z u ∧ C u

def move (y z : Fin N) (C : Fin N → Prop) (t : Finset (Fin N)) :=
  if active y z C t then t.image (Equiv.swap y z) else t

def flip (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :=
  P.image (move y z C)

variable {C : Fin N → Prop}

lemma move_mem (x : Fin N) (t : Finset (Fin N)) :
    x ∈ move y z C t ↔ (if active y z C t then Equiv.swap y z x else x) ∈ t := by
  unfold move
  split
  · rw [mem_image]
    exact ⟨by rintro ⟨i,h,rfl⟩; simpa, fun h => ⟨_,h,Equiv.swap_apply_self ..⟩⟩
  · rfl

lemma move_out (hu : outside y z u) (t : Finset (Fin N)) :
    u ∈ move y z C t ↔ u ∈ t := by
  simp [move_mem, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]

lemma move_twice (y z : Fin N) (C : Fin N → Prop) (t : Finset (Fin N)) :
    move y z C (move y z C t) = t := by
  have e : active y z C (move y z C t) ↔ active y z C t := by
    constructor
    · rintro ⟨i,hi,ho,hc⟩
      exact ⟨i,(move_out ho t).mp hi,ho,hc⟩
    · rintro ⟨i,hi,ho,hc⟩
      exact ⟨i,(move_out ho t).mpr hi,ho,hc⟩
  ext x
  simp only [move_mem,e]
  split <;> simp

theorem flip_twice (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :
    flip (flip P y z C) y z C = P := by
  simp [flip, image_image, Function.comp_def, move_twice]

theorem level_preserved (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :
    (flip P y z C).card = P.card :=
  card_image_of_injective _ (Function.LeftInverse.injective (move_twice y z C))

lemma move_roots (t : Finset (Fin N)) :
    (y ∈ move y z C t ∨ z ∈ move y z C t) ↔ y ∈ t ∨ z ∈ t := by
  by_cases h : active y z C t <;> simp [move_mem,h,or_comm]

theorem link_preserved (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :
    link (flip P y z C) y z = link P y z := by
  ext i j
  change (i ≠ j ∧ outside y z i ∧ outside y z j ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  refine and_congr_right fun _ => and_congr_right fun hi => and_congr_right fun hj => ?_
  simp only [flip, exists_mem_image, move_out hi, move_out hj, move_roots]

/-- All blocks through an outside vertex see the same root permutation
whenever the permutation can affect their membership. -/
lemma local_move (hc : Closed P y z C) (hu : outside y z u) {t : Finset (Fin N)}
    (ht : t ∈ P) (hut : u ∈ t) (x : Fin N) :
    x ∈ move y z C t ↔ (if C u then Equiv.swap y z x else x) ∈ t := by
  rw [move_mem]
  by_cases hr : y ∈ t ∨ z ∈ t
  · have e : active y z C t ↔ C u := by
      refine ⟨?_, fun h => ⟨u,hut,hu,h⟩⟩
      rintro ⟨v,hv,ho,ha⟩
      rcases eq_or_ne v u with rfl | h
      · exact ha
      exact hc (u := v) (v := u) ⟨h,ho,hu,t,ht,hv,hut,hr⟩ ha
    simp only [e]
  · push Not at hr
    by_cases h : x = y
    · simp [h,hr.1,hr.2, apply_ite]
    by_cases h' : x = z
    · simp [h',hr.1,hr.2, apply_ite]
    simp [Equiv.swap_apply_of_ne_of_ne h h']

theorem status (hc : Closed P y z C) (hu : outside y z u) (x : Fin N) :
    covered (flip P y z C) x u ↔
      covered P (if C u then Equiv.swap y z x else x) u := by
  simp only [covered,flip,exists_mem_image,move_out hu]
  exact exists_congr fun t => and_congr_right fun ht =>
    and_congr_left fun hut => local_move hc hu ht hut x

lemma root_pair (t : Finset (Fin N)) :
    (y ∈ move y z C t ∧ z ∈ move y z C t) ↔ y ∈ t ∧ z ∈ t := by
  by_cases h : active y z C t <;> simp [move_mem,h,and_comm]

theorem roots_fixed (P : Blocks N) (y z : Fin N) (C : Fin N → Prop) :
    covered (flip P y z C) y z ↔ covered P y z := by
  simp only [covered,flip,exists_mem_image,root_pair]

theorem packing_preserved (hp : Packing P) (hc : Closed P y z C) :
    Packing (flip P y z C) := by
  constructor
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    unfold move
    split
    · rw [card_image_of_injective _ (Equiv.injective _),hp.1 _ ht]
    exact hp.1 _ ht
  intro a ha b hb x i hx hxa hia hxb hib
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  apply congrArg
  have aux (j k : Fin N) (hj : outside y z j) (hne : k ≠ j)
      (jt : j ∈ move y z C t) (js : j ∈ move y z C s)
      (kt : k ∈ move y z C t) (ks : k ∈ move y z C s) : t = s := by
    have a' := (move_out hj _).mp jt
    have b' := (move_out hj _).mp js
    apply hp.2 _ ht _ hs _ j _ ((local_move hc hj ht a' k).mp kt) a'
      ((local_move hc hj hs b' k).mp ks) b'
    split
    · exact (Equiv.swap y z).injective.ne hne |>.trans_eq (Equiv.swap_apply_of_ne_of_ne hj.1 hj.2)
    exact hne
  by_cases hi : outside y z i
  · exact aux i x hi hx hia hib hxa hxb
  by_cases ho : outside y z x
  · exact aux x i ho hx.symm hxa hxb hia hib
  have rt := (root_pair (C := C) (y := y) (z := z) t).mp (by unfold outside at *; grind)
  have rs := (root_pair (C := C) (y := y) (z := z) s).mp (by unfold outside at *; grind)
  exact hp.2 _ ht _ hs y z (by unfold outside at *; grind) rt.1 rt.2 rs.1 rs.2


/-- The two colours of the link. -/
def spokes (P : Blocks N) (y z u : Fin N) : Finset (Fin N) :=
  univ.filter fun v => u ≠ v ∧ outside y z u ∧ outside y z v ∧
    ∃ t ∈ P, u ∈ t ∧ v ∈ t ∧ y ∈ t

lemma mem_spokes : v ∈ spokes P y z u ↔ u ≠ v ∧ outside y z u ∧ outside y z v ∧
    ∃ t ∈ P, u ∈ t ∧ v ∈ t ∧ y ∈ t := by simp [spokes]

lemma is_matching (hp : Packing P) : (spokes P y z u).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ua,⟨uy,uz⟩,⟨ay,az⟩,t,ht,ut,at',yt⟩ := mem_spokes.mp ha
  obtain ⟨ub,_,⟨by',bz⟩,s,hs,us,bs,ys⟩ := mem_spokes.mp hb
  obtain rfl := hp.2 _ ht _ hs u y uy ut yt us ys
  obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp (hp.1 _ ht)
  subst t
  simp only [mem_insert,mem_singleton] at ut at' yt bs
  grind

lemma disjoint_colours (hp : Packing P) (hyz : y ≠ z) :
    Disjoint (spokes P y z u) (spokes P z y u) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨uv,⟨uy,uz⟩,⟨vy,vz⟩,t,ht,ut,vt,yt⟩ := mem_spokes.mp hv
  obtain ⟨_,_,_,s,hs,us,vs,zs⟩ := mem_spokes.mp hw
  obtain rfl := hp.2 _ ht _ hs u v uv ut vt us vs
  obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp (hp.1 _ ht)
  subst t
  simp only [mem_insert,mem_singleton] at ut vt yt zs
  grind

lemma neighbors (P : Blocks N) (y z u : Fin N) :
    (link P y z).neighborFinset u = spokes P y z u ∪ spokes P z y u := by
  ext v
  rw [mem_neighborFinset,mem_union,mem_spokes,mem_spokes]
  simp only [link, outside]
  grind

lemma spoke_iff (hp : Packing P) (hyz : y ≠ z) (hu : outside y z u) :
    (spokes P y z u).Nonempty ↔ covered P y u ∧ ¬ ∃ t ∈ P, u ∈ t ∧ y ∈ t ∧ z ∈ t := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨uv,⟨uy,uz⟩,⟨vy,vz⟩,t,ht,ut,vt,yt⟩ := mem_spokes.mp hv
    refine ⟨⟨t,ht,yt,ut⟩,?_⟩
    rintro ⟨s,hs,us,ys,zs⟩
    obtain rfl := hp.2 _ ht _ hs u y uy ut yt us ys
    obtain ⟨i,j,k,_,_,_,e⟩ := card_eq_three.mp (hp.1 _ ht)
    subst t
    simp only [mem_insert,mem_singleton] at ut vt yt zs
    grind
  · rintro ⟨⟨t,ht,yt,ut⟩,h⟩
    have hz : z ∉ t := fun hz => h ⟨t,ht,ut,yt,hz⟩
    obtain ⟨v,hv⟩ := card_eq_one.mp (show ((t.erase y).erase u).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu.1,ut⟩),card_erase_of_mem yt,hp.1 _ ht])
    have hv' : v ∈ (t.erase y).erase u := by simp [hv]
    simp only [mem_erase] at hv'
    exact ⟨v,mem_spokes.mpr ⟨hv'.1.symm,hu,⟨hv'.2.1,by grind⟩,t,ht,ut,hv'.2.2,yt⟩⟩

lemma degree_formula (hp : Packing P) (hyz : y ≠ z) (u : Fin N) :
    (link P y z).degree u = (spokes P y z u).card + (spokes P z y u).card := by
  rw [← card_neighborFinset_eq_degree,neighbors,card_union_of_disjoint (disjoint_colours hp hyz)]

theorem degree_bound (hp : Packing P) (hyz : y ≠ z) (u : Fin N) :
    (link P y z).degree u ≤ 2 := by
  rw [degree_formula hp hyz]
  exact Nat.add_le_add (is_matching hp) (is_matching hp)

def endpoint (P : Blocks N) (y z u : Fin N) :=
  outside y z u ∧ ¬(covered P y u ↔ covered P z u)

theorem endpoint_iff (hp : Packing P) (hyz : y ≠ z) (u : Fin N) :
    endpoint P y z u ↔ (link P y z).degree u = 1 := by
  rw [degree_formula hp hyz]
  have a := is_matching (u := u) (y := y) (z := z) hp
  have b := is_matching (u := u) (y := z) (z := y) hp
  by_cases ho : outside y z u
  · have h := spoke_iff hp hyz ho
    have h' := spoke_iff hp hyz.symm (show outside z y u from ⟨ho.2,ho.1⟩)
    rw [← card_pos] at h h'
    have e : (∃ t ∈ P, u ∈ t ∧ z ∈ t ∧ y ∈ t) ↔ ∃ t ∈ P, u ∈ t ∧ y ∈ t ∧ z ∈ t := by
      simp [and_comm]
    rw [e] at h'
    unfold endpoint covered at *
    grind
  · have ha : spokes P y z u = ∅ := by ext; simp [mem_spokes,ho]
    have hb : spokes P z y u = ∅ := by
      have : ¬outside z y u := fun h => ho ⟨h.2,h.1⟩
      ext; simp [mem_spokes,this]
    simp [endpoint,ho,ha,hb]


lemma component_degree (G : SimpleGraph (Fin N)) (D : G.ConnectedComponent) (i : D) :
    D.toSimpleGraph.degree i = G.degree i.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    exact (mem_neighborFinset _ _ _).mpr ((D.toSimpleGraph_adj i.property j.property).mp
      ((mem_neighborFinset _ _ _).mp hj))
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro j hj
    have hm := D.mem_supp_of_adj_mem_supp i.property ((mem_neighborFinset _ _ _).mp hj)
    exact ⟨⟨j,hm⟩,(mem_neighborFinset _ _ _).mpr ((D.toSimpleGraph_adj i.property hm).mpr
      ((mem_neighborFinset _ _ _).mp hj)),rfl⟩

/-- A nontrivial component is either 2-regular or has exactly two ends. -/
theorem component_cases (hp : Packing P) (hyz : y ≠ z)
    (D : (link P y z).ConnectedComponent) [Nontrivial D] :
    (∀ i : D, (link P y z).degree i.val = 2) ∨
    (univ.filter fun i : D => endpoint P y z i.val).card = 2 := by
  let G := D.toSimpleGraph
  have hc : G.Connected := D.connected_toSimpleGraph
  have a (i : D) : 0 < G.degree i := hc.preconnected.degree_pos_of_nontrivial i
  have b (i : D) : G.degree i ≤ 2 := by
    rw [show G = D.toSimpleGraph by rfl, component_degree]
    exact degree_bound hp hyz _
  have e (i : D) : G.degree i + (if endpoint P y z i.val then 1 else 0) = 2 := by
    rw [endpoint_iff hp hyz, ← component_degree _ D i]
    change G.degree i + (@ite ℕ (G.degree i = 1) (Classical.propDecidable _) 1 0) = 2
    specialize a i
    specialize b i
    split <;> omega
  have s := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges, ← sum_filter,
    sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,card_univ] at s
  have k := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at k
  by_cases hr : (univ.filter fun i : D => endpoint P y z i.val).card = 2
  · exact .inr hr
  left
  intro i
  have hi : ¬endpoint P y z i.val := by
    intro h
    have hpos := card_pos.mpr (show (univ.filter fun j : D => endpoint P y z j.val).Nonempty
      from ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩)
    omega
  simpa [hi,G,component_degree] using e i

def part (P : Blocks N) (y z w i : Fin N) :=
  (link P y z).connectedComponentMk i = (link P y z).connectedComponentMk w

lemma part_closed (P : Blocks N) (y z w : Fin N) : Closed P y z (part P y z w) :=
  fun _ _ h hi => (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hi

def pathFlip (P : Blocks N) (y z w : Fin N) := flip P y z (part P y z w)

theorem involution (P : Blocks N) (y z w : Fin N) :
    pathFlip (pathFlip P y z w) y z w = P := by
  have eq : part (pathFlip P y z w) y z w = part P y z w := by
    unfold part pathFlip
    rw [link_preserved]
  rw [pathFlip,eq]
  exact flip_twice ..

theorem two_ends (hp : Packing P) (hyz : y ≠ z) (w : Fin N) (hw : endpoint P y z w) :
    (univ.filter fun i => part P y z w i ∧ endpoint P y z i).card = 2 := by
  let D := (link P y z).connectedComponentMk w
  have hw' := (endpoint_iff hp hyz w).mp hw
  have hpos : 0 < (link P y z).degree w := by omega
  rw [← card_neighborFinset_eq_degree] at hpos
  obtain ⟨v,hv⟩ := card_pos.mp hpos
  have adj := (mem_neighborFinset _ _ _).mp hv
  have hmem : w ∈ D.supp := rfl
  let _ : Nontrivial D :=
    ⟨⟨⟨w,hmem⟩,⟨v,D.mem_supp_of_adj_mem_supp hmem adj⟩,fun h => adj.ne (congrArg Subtype.val h)⟩⟩
  rcases component_cases hp hyz D with h | h
  · have := h ⟨w,hmem⟩
    simp [hw'] at this
  rw [← h]
  symm
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,i.property,(mem_filter.mp hi).2⟩
  · intro i hi
    obtain ⟨_,hm,he⟩ := mem_filter.mp hi
    exact ⟨⟨i,hm⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩


def paths (P : Blocks N) (y z : Fin N) :=
  (univ.filter (endpoint P y z)).image (link P y z).connectedComponentMk

def selected (P : Blocks N) (y z : Fin N) (B : ↥(paths P y z) → Bool) (u : Fin N) :=
  ∃ h : (link P y z).connectedComponentMk u ∈ paths P y z,
    B ⟨(link P y z).connectedComponentMk u,h⟩ = true

lemma selected_closed (B : ↥(paths P y z) → Bool) : Closed P y z (selected P y z B) := by
  intro i j hij
  unfold selected
  rw [ConnectedComponent.connectedComponentMk_eq_of_adj hij]
  exact id

def orient (P : Blocks N) (y z : Fin N) (B : ↥(paths P y z) → Bool) :=
  flip P y z (selected P y z B)

theorem orientation_injective (P : Blocks N) (y z : Fin N) :
    Function.Injective (orient P y z) := by
  intro A B hab
  funext d
  obtain ⟨d,hd⟩ := d
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  obtain ⟨ho,he⟩ := (mem_filter.mp hw).2
  have h : covered (orient P y z A) y w ↔ covered (orient P y z B) y w := by rw [hab]
  unfold orient at h
  rw [status (selected_closed A) ho, status (selected_closed B) ho] at h
  have s (b : ↥(paths P y z) → Bool) :
      selected P y z b w ↔ b ⟨_,hd⟩ = true :=
    ⟨fun ⟨_,hh⟩ => hh, fun hh => ⟨hd,hh⟩⟩
  rw [s A,s B] at h
  cases a : A ⟨_,hd⟩ <;> cases b : B ⟨_,hd⟩ <;> simp_all

/-- Keeping all other data fixed, independent choices of path orientations
produce exactly 2^k different packings of the original size. -/
theorem orientations (hp : Packing P) (y z : Fin N) :
    (univ.image (orient P y z)).card = 2^(paths P y z).card ∧
    ∀ Q ∈ univ.image (orient P y z), Packing Q ∧ Q.card = P.card ∧ link Q y z = link P y z := by
  constructor
  · rw [card_image_of_injective _ (orientation_injective P y z)]
    simp
  intro Q h
  obtain ⟨B,_,rfl⟩ := mem_image.mp h
  exact ⟨packing_preserved hp (selected_closed B),level_preserved ..,link_preserved ..⟩


namespace Tilt

variable {Ω I : Type} [Fintype Ω] [Fintype I]

def stat (A : I → Ω → ℝ) (c : I → ℝ) (x : Ω) := ∑ i, c i * A i x

def mass (A : I → Ω → ℝ) (W : Ω → ℝ) (i : I) := ∑ x, W x * A i x

def L : ℝ := 8 * exp 8
theorem L_pos : 0 < L := by unfold L; positivity

def Exchange (A : I → Ω → ℝ) (Y : Ω → ℝ) :=
  ∀ i j, ∃ σ : Equiv.Perm Ω, ∀ x, A i x = A j (σ x) ∧ |Y x - Y (σ x)| ≤ 8

variable {A : I → Ω → ℝ} {p : ℝ} {c : I → ℝ}

lemma compare (ha : ∀ i x, 0 ≤ A i x) (he : Exchange A (stat A c))
    (t m : ℝ) (i j : I) :
    let W := fun x => exp (t*(stat A c x - m))
    mass A W i ≤ exp (8*|t|) * mass A W j := by
  intro W
  obtain ⟨σ,hσ⟩ := he i j
  unfold mass
  rw [← Equiv.sum_comp σ (fun x => W x * A j x), mul_sum]
  apply sum_le_sum
  intro x _
  rw [(hσ x).1,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (ha _ _)
  unfold W
  rw [← exp_add,exp_le_exp]
  have h := (le_abs_self (t*(stat A c x - stat A c (σ x)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hσ x).2 (abs_nonneg t)))
  linarith

lemma marginals [Nonempty I] (ha : ∀ i x, 0 ≤ A i x)
    (hs : ∀ x, ∑ i, A i x = (Fintype.card I:ℝ)*p)
    (he : Exchange A (stat A c)) (hp : 0 ≤ p)
    (t m : ℝ) (ht : |t| ≤ 1) (i : I) :
    let W := fun x => exp (t*(stat A c x - m))
    |mass A W i - p*(∑ x, W x)| ≤ L*|t| * (p*(∑ x, W x)) := by
  intro W
  let M := p*(∑ x, W x)
  let E := exp (8*|t|)
  have hm : 0 ≤ M := by unfold M W; positivity
  have he1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hL : E - 1 ≤ L*|t| := by
    have h := Real.add_one_le_exp (-(8*|t|))
    rw [Real.exp_neg] at h
    rw [← one_div, le_div_iff₀ (exp_pos _)] at h
    have h'' := Real.exp_le_exp.mpr (show 8*|t| ≤ 8 by linarith)
    unfold E L
    nlinarith [mul_le_mul_of_nonneg_right h'' (abs_nonneg t)]
  have hsum : ∑ j, mass A W j = (Fintype.card I:ℝ)*M := by
    unfold mass M
    rw [sum_comm]
    simp_rw [← mul_sum,hs]
    rw [← sum_mul]
    ring
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  have h₁ : mass A W i ≤ E*M := by
    apply le_of_mul_le_mul_left _ hn
    have r := sum_le_sum (s := univ) (fun j _ => compare ha he t m i j)
    change ∑ _j : I, mass A W i ≤ ∑ j, E * mass A W j at r
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,hsum] at r
    linarith
  have h₂ : M ≤ E*mass A W i := by
    apply le_of_mul_le_mul_left _ hn
    have r := sum_le_sum (s := univ) (fun j _ => compare ha he t m j i)
    change ∑ j, mass A W j ≤ ∑ _j : I, E * mass A W i at r
    rw [sum_const,card_univ,nsmul_eq_mul,hsum] at r
    exact r
  change |mass A W i - M| ≤ L*|t| * M
  have aux := mul_le_mul_of_nonneg_right hL hm
  rw [abs_le]
  constructor
  · by_cases h : mass A W i ≤ M
    · nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he1)]
    nlinarith [mul_nonneg (mul_nonneg L_pos.le (abs_nonneg t)) hm]
  · linarith

def center (p : ℝ) (c : I → ℝ) := p * ∑ i, c i
def scale (p : ℝ) (c : I → ℝ) := p * ∑ i, |c i|

lemma tilt_bound [Nonempty I] (ha : ∀ i x, 0 ≤ A i x)
    (hs : ∀ x, ∑ i, A i x = (Fintype.card I:ℝ)*p)
    (he : Exchange A (stat A c)) (hp : 0 ≤ p) (t : ℝ) (ht : |t| ≤ 1) :
    let W := fun x => exp (t*(stat A c x - center p c))
    |∑ x, W x * (stat A c x - center p c)| ≤ L*|t| * scale p c*(∑ x, W x) := by
  intro W
  have e : (∑ x, W x * (stat A c x - center p c)) =
      ∑ i, c i * (mass A W i - p*(∑ x, W x)) := by
    unfold stat center mass
    simp_rw [mul_sub,sum_sub_distrib]
    congr 1
    · simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro x _
      ring
    · rw [← sum_mul,← sum_mul]
      ring
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (marginals ha hs he hp t (center p c) ht i)
      (abs_nonneg (c i))))).trans
  unfold scale
  rw [← sum_mul]
  exact le_of_eq (by ring)

theorem mean [Nonempty Ω] [Nonempty I] (ha : ∀ i x, 0 ≤ A i x)
    (hs : ∀ x, ∑ i, A i x = (Fintype.card I:ℝ)*p)
    (he : Exchange A (stat A c)) (hp : 0 ≤ p) :
    (∑ x, stat A c x)/(Fintype.card Ω : ℝ) = center p c := by
  have h := tilt_bound ha hs he hp 0 (by norm_num)
  simp [sum_sub_distrib] at h
  rw [div_eq_iff (by positivity),mul_comm]
  exact sub_eq_zero.mp h

/-- The tangent inequality at K bounds the exponential moment without
differentiating a partition function. -/
theorem mgf [Nonempty I] (ha : ∀ i x, 0 ≤ A i x)
    (hs : ∀ x, ∑ i, A i x = (Fintype.card I:ℝ)*p)
    (he : Exchange A (stat A c)) (hp : 0 ≤ p) (t : ℝ) (ht : |t| ≤ 1) :
    ∑ x, exp (t*(stat A c x - center p c)) ≤
      (Fintype.card Ω:ℝ) * exp (L*t^2*scale p c) := by
  let Z := fun x => stat A c x - center p c
  let W := fun x => exp (t*Z x)
  let K := L*t^2*scale p c
  have aux (x : Ω) (_ : x ∈ univ) :
      (K+1)*W x - t*(W x*Z x) ≤ exp K := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (K - t*Z x)) (exp_pos (t*Z x)).le
    rw [← exp_add,sub_add_cancel] at e
    unfold W
    linarith
  have h := sum_le_sum aux
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  have a : |∑ x, W x * Z x| ≤ L*|t| * scale p c*(∑ x, W x) := tilt_bound ha hs he hp t ht
  have b := (le_abs_self (t*∑ x, W x * Z x)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left a (abs_nonneg t)))
  rw [show |t| * (L*|t| * scale p c*(∑ x, W x)) = K*(∑ x,W x) by
    unfold K
    rw [← sq_abs t]
    ring] at b
  change ∑ x, W x ≤ (Fintype.card Ω:ℝ)*exp K
  linarith

def tail (Y : Ω → ℝ) (u : ℝ) :=
  ((univ.filter fun x => u ≤ |Y x - (∑ z, Y z)/(Fintype.card Ω:ℝ)|).card:ℝ) /
    (Fintype.card Ω:ℝ)

def rate := 1/(4*L)
theorem rate_pos : 0 < rate := by unfold rate L; positivity

theorem bernstein [Nonempty Ω] [Nonempty I] (ha : ∀ i x, 0 ≤ A i x)
    (hs : ∀ x, ∑ i, A i x = (Fintype.card I:ℝ)*p)
    (he : Exchange A (stat A c)) (hp : 0 ≤ p) (hv : 0 < scale p c)
    {u : ℝ} (hu : 0 ≤ u) :
    tail (stat A c) u ≤ 2 * exp (-rate * min (u^2/scale p c) u) := by
  let v := scale p c
  let t := min (u/v) 1 / (2*L)
  have hl := L_pos
  have ht : 0 ≤ t := by unfold t v; positivity
  have ht' : t ≤ 1 := by
    have h : 1 ≤ exp 8 := Real.one_le_exp (by norm_num)
    rw [show t = _ from rfl,div_le_iff₀ (by positivity : 0 < 2*L)]
    unfold L
    linarith [min_le_right (u/v) 1]
  have htv : 2*L*t*v ≤ u := by
    have eq : 2*L*t = min (u/v) 1 := by unfold t; field_simp
    rw [eq]
    exact (le_div_iff₀ hv).mp (min_le_left _ _)
  have htu : t*u/2 = rate*min (u^2/v) u := by
    unfold t rate
    rw [div_mul_eq_mul_div, (show Monotone (fun x : ℝ => x*u) from fun _ _ h => mul_le_mul_of_nonneg_right h hu).map_min,one_mul,
      div_mul_eq_mul_div,← sq]
    ring
  have hex : L*t^2*v ≤ -rate * min (u^2/v) u + t*u := by
    linarith [mul_le_mul_of_nonneg_left htv ht]
  let Z := fun x => stat A c x - center p c
  let S := univ.filter fun x => u ≤ |Z x|
  let F := fun x => exp (t*Z x) + exp (-t*Z x)
  have hmark : (S.card:ℝ)*exp (t*u) ≤ ∑ x, F x := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (s := S) (g := F) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; unfold F; positivity))
    intro x hx
    have h := (mem_filter.mp hx).2
    unfold F
    rcases le_total 0 (Z x) with h' | h'
    · rw [abs_of_nonneg h'] at h
      exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)) (exp_pos _).le
    rw [abs_of_nonpos h'] at h
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left h ht]))
  have a := mgf ha hs he hp t (by rw [abs_of_nonneg ht]; exact ht')
  have b := mgf ha hs he hp (-t) (by rw [abs_neg,abs_of_nonneg ht]; exact ht')
  rw [neg_sq] at b
  have hsum : (∑ x, F x) ≤ 2*((Fintype.card Ω:ℝ)*exp (L*t^2*v)) := by
    unfold F Z v
    rw [sum_add_distrib,two_mul]
    exact add_le_add a b
  unfold tail
  rw [mean ha hs he hp]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Ω)).mpr
  apply le_of_mul_le_mul_right _ (exp_pos (t*u))
  apply hmark.trans
  apply hsum.trans
  rw [show 2 * exp (-rate * min (u^2/scale p c) u) * (Fintype.card Ω:ℝ) * exp (t*u)
      = 2*((Fintype.card Ω:ℝ)*(exp (-rate * min (u^2/v) u)*exp (t*u))) by unfold v; ring,
      ← exp_add]
  gcongr

theorem zero_scale [Nonempty Ω] (A : I → Ω → ℝ) (hp : 0 < p) (hv : scale p c = 0) :
    (∀ x, stat A c x = 0) ∧ ∀ u : ℝ, 0 ≤ u →
      tail (stat A c) u = if u = 0 then 1 else 0 := by
  have h := (mul_eq_zero.mp hv).resolve_left hp.ne'
  have h0 : ∀ i, c i = 0 := fun i => abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (c j))).mp h i (mem_univ _))
  have hY : ∀ x, stat A c x = 0 := by simp [stat,h0]
  refine ⟨hY,fun u hu => ?_⟩
  by_cases h : u = 0
  · simp [tail,hY,h,Fintype.card_ne_zero]
  · simp [tail,hY,h,not_le.mpr (lt_of_le_of_ne hu (Ne.symm h))]

end Tilt


abbrev Level (N l : ℕ) := {P : Blocks N // Packing P ∧ P.card = l}
abbrev Pair (N : ℕ) := {s : Finset (Fin N) // s.card = 2}

variable {l : ℕ}

def pair (i j : Fin N) (h : i ≠ j) : Pair N := ⟨{i,j},by simp [h]⟩

def leave (i : Pair N) (P : Level N l) : ℝ :=
  if ∃ t ∈ P.val, i.val ⊆ t then 0 else 1

lemma leave_pair (i j : Fin N) (h : i ≠ j) (P : Level N l) :
    leave (pair i j h) P = if covered P.val i j then 0 else 1 := by
  simp [leave,pair,covered,Finset.insert_subset_iff]
  congr 1

lemma pair_symm (i j : Fin N) (h : i ≠ j) :
    pair i j h = pair j i h.symm := Subtype.ext (by simp [pair,Finset.pair_comm])

lemma as_pair (a : Pair N) : ∃ i j, ∃ h : i ≠ j, a = pair i j h := by
  obtain ⟨i,j,h,e⟩ := card_eq_two.mp a.property
  exact ⟨i,j,h,Subtype.ext e⟩

def density (N l : ℕ) : ℝ := 1 - l / ((N:ℝ)*(N-1)/6)

lemma pair_count : Fintype.card (Pair N) = N.choose 2 := by
  have h : Fintype.card (Pair N) = (univ.powersetCard 2 : Finset (Finset (Fin N))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext
    simp
  rw [h,card_powersetCard,card_univ,Fintype.card_fin]

lemma pairs_in (t : Finset (Fin N)) (ht : t.card = 3) :
    (univ.filter fun i : Pair N => i.val ⊆ t).card = 3 := by
  have h : (univ.filter fun i : Pair N => i.val ⊆ t).card = (t.powersetCard 2).card := by
    refine card_bij (fun i _ => i.val) (fun i hi =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hi).2,i.property⟩)
      (fun _ _ _ _ e => Subtype.ext e) ?_
    intro s hs
    obtain ⟨a,b⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
  rw [h,card_powersetCard,ht]
  decide

lemma leave_count (hn : 2 ≤ N) (P : Level N l) :
    ∑ i, leave i P = (Fintype.card (Pair N):ℝ) * density N l := by
  have e (i : Pair N) : leave i P =
      1 - ∑ t ∈ P.val, if i.val ⊆ t then (1:ℝ) else 0 := by
    unfold leave
    split
    · rename_i h
      obtain ⟨t,ht,hi⟩ := h
      rw [sum_eq_single_of_mem t ht, ite_eq_left hi,sub_self]
      intro s hs hst
      rw [ite_eq_right]
      intro his
      obtain ⟨a,b,h,rfl⟩ := as_pair i
      simp [pair,Finset.insert_subset_iff] at hi his
      exact hst (P.property.1.2 _ hs _ ht a b h his.1 his.2 hi.1 hi.2)
    · rename_i h
      rw [sum_eq_zero (fun t ht => ite_eq_right (fun hi => h ⟨t,ht,hi⟩)),sub_zero]
  have s (t : Finset (Fin N)) (ht : t ∈ P.val) :
      (∑ i : Pair N, if i.val ⊆ t then (1:ℝ) else 0) = 3 := by
    rw [← sum_filter,sum_const,pairs_in t (P.property.1.1 _ ht)]
    norm_num
  simp_rw [e]
  rw [sum_sub_distrib,sum_comm (s := univ) (t := P.val),sum_congr rfl s,
    sum_const,sum_const,card_univ,P.property.2,pair_count,Nat.choose_two_right,density]
  have e' : ((N*(N-1)/2 : ℕ):ℝ) = (N:ℝ)*(N-1)/2 := by
    rw [Nat.cast_div (by exact Nat.even_mul_pred_self N |>.two_dvd) (by norm_num),
      Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
  rw [nsmul_eq_mul,nsmul_eq_mul,e']
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  have : 0 < (N:ℝ)-1 := by linarith
  field_simp
  ring

def step (_hyz : y ≠ z) (w : Fin N) (P : Level N l) : Level N l :=
  ⟨pathFlip P.val y z w, packing_preserved P.property.1 (part_closed ..),
    (level_preserved ..).trans P.property.2⟩

def exchange (hyz : y ≠ z) (w : Fin N) : Equiv.Perm (Level N l) :=
  Function.Involutive.toPerm (step hyz w) (fun _ => Subtype.ext (involution ..))

lemma at_root (hyz : y ≠ z) (w : Fin N) (ho : outside y z w) (P : Level N l) :
    leave (pair y w ho.1.symm) P = leave (pair z w ho.2.symm) (exchange hyz w P) := by
  rw [leave_pair,leave_pair]
  change _ = if covered (pathFlip P.val y z w) z w then _ else _
  simp [pathFlip,status (part_closed P.val y z w) ho, show part P.val y z w w from rfl]


def ends (P : Blocks N) (y z w : Fin N) :=
  univ.filter fun i => part P y z w i ∧ endpoint P y z i

lemma ends_le (hp : Packing P) (hyz : y ≠ z) (w : Fin N) :
    (ends P y z w).card ≤ 2 := by
  rcases (ends P y z w).eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  obtain ⟨_,h,e⟩ := mem_filter.mp hi
  unfold ends part
  unfold part at h
  rw [← h]
  exact (two_ends hp hyz i e).le

def affected (P : Blocks N) (y z w : Fin N) : Blocks N :=
  (ends P y z w).biUnion fun i => {{y,i},{z,i}}

lemma affected_card (hp : Packing P) (hyz : y ≠ z) (w : Fin N) :
    (affected P y z w).card ≤ 4 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun _ _ => Finset.card_le_two)).trans
  rw [sum_const,smul_eq_mul]
  have := ends_le hp hyz w
  omega

lemma unchanged (hyz : y ≠ z) (w : Fin N) (P : Level N l) (a : Pair N)
    (h : a.val ∉ affected P.val y z w) : leave a P = leave a (exchange hyz w P) := by
  have aux (x i : Fin N) (hne : x ≠ i) (ho : outside y z i)
      (ha : a = pair x i hne) :
      leave a P = leave a (exchange hyz w P) := by
    subst a
    rw [leave_pair,leave_pair]
    change _ = if covered (pathFlip P.val y z w) x i then _ else _
    unfold pathFlip
    rw [status (part_closed ..) ho]
    by_cases hi : part P.val y z w i
    · rw [ite_eq_left hi]
      by_cases hr : x = y ∨ x = z
      · have he : covered P.val y i ↔ covered P.val z i := by
          by_contra hn
          apply h
          refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,ho,hn⟩,?_⟩
          rcases hr with rfl | rfl <;> simp [pair]
        rcases hr with rfl | rfl <;> simp [he]
      push Not at hr
      rw [Equiv.swap_apply_of_ne_of_ne hr.1 hr.2]
    · rw [ite_eq_right hi]
  obtain ⟨x,i,hxi,ha⟩ := as_pair a
  by_cases ho : outside y z i
  · exact aux x i hxi ho ha
  by_cases hx : outside y z x
  · exact aux i x hxi.symm hx (ha.trans (pair_symm ..))
  have he : a = pair y z hyz := by
    rw [ha]
    apply Subtype.ext
    ext
    simp [pair]
    unfold outside at *
    grind
  rw [he,leave_pair,leave_pair]
  change _ = if covered (pathFlip P.val y z w) y z then _ else _
  simp [pathFlip,roots_fixed]

lemma four_changes (hyz : y ≠ z) (w : Fin N) (P : Level N l)
    {c : Pair N → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    |Tilt.stat leave c P - Tilt.stat leave c (exchange hyz w P)| ≤ 4 := by
  let S := univ.filter fun i : Pair N => i.val ∈ affected P.val y z w
  have hs : S.card ≤ 4 := by
    apply le_trans _ (affected_card P.property.1 hyz w)
    exact card_le_card_of_injOn Subtype.val
      (fun i hi => (mem_filter.mp hi).2) Subtype.val_injective.injOn
  let F := fun i => c i * leave i P - c i * leave i (exchange hyz w P)
  have he : ∑ i, F i = ∑ i ∈ S, F i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h : i.val ∉ affected P.val y z w := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold F
    rw [unchanged hyz w P i h,sub_self]
  unfold Tilt.stat
  rw [← sum_sub_distrib,he]
  apply (abs_sum_le_sum_abs _ _).trans
  have b (i : Pair N) (_ : i ∈ S) : |F i| ≤ 1 := by
    unfold F leave
    split <;> split <;> simp [hc]
  apply (sum_le_sum b).trans
  simpa using (show (S.card:ℝ) ≤ 4 by exact_mod_cast hs)

open StsV4.PathFlips.Tilt

theorem packing_exchange {c : Pair N → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    Exchange (leave (N := N) (l := l)) (stat leave c) := by
  let near (a b : Pair N) := ∃ σ : Equiv.Perm (Level N l),
    ∀ P, leave a P = leave b (σ P) ∧ |stat leave c P - stat leave c (σ P)| ≤ 4
  have shared (i j k : Fin N) (hi : i ≠ k) (hj : j ≠ k) :
      near (pair i k hi) (pair j k hj) := by
    rcases eq_or_ne i j with rfl | h
    · exact ⟨Equiv.refl _,fun _ => by simp⟩
    exact ⟨exchange h k,fun P => ⟨at_root h k ⟨hi.symm,hj.symm⟩ P,four_changes h k P hc⟩⟩
  intro a b
  obtain ⟨i,j,h,rfl⟩ := as_pair a
  obtain ⟨k,m,g,rfl⟩ := as_pair b
  have mid : ∃ d, near (pair i j h) d ∧ near d (pair k m g) := by
    rcases eq_or_ne j m with rfl | hj
    · exact ⟨_, shared i k j h g, shared k k j g g⟩
    refine ⟨pair j m hj,?_,shared j k m hj g⟩
    rw [pair_symm j m hj]
    exact shared _ _ _ _ _
  obtain ⟨d,⟨σ,f⟩,τ,g'⟩ := mid
  refine ⟨σ.trans τ,fun P => ⟨(f P).1.trans (g' (σ P)).1,?_⟩⟩
  exact (abs_sub_le _ (stat leave c (σ P)) _).trans
    ((add_le_add (f P).2 (g' (σ P)).2).trans (by norm_num))

/-- Lemma 3.2 with c = 1/(32 exp 8). -/
theorem concentration [Nonempty (Level N l)] {c : Pair N → ℝ}
    (hc : ∀ i, |c i| ≤ 1) (hp : 0 < density N l) (hv : 0 < scale (density N l) c)
    {u : ℝ} (hu : 0 ≤ u) :
    tail (stat (leave (l := l)) c) u ≤ 2 * exp (-rate * min (u^2/scale (density N l) c) u) := by
  have hn : 2 ≤ N := by
    by_contra! h
    have he : Fintype.card (Pair N) = 0 := by rw [pair_count,Nat.choose_eq_zero_of_lt h]
    let _ := Fintype.card_eq_zero_iff.mp he
    simp [scale] at hv
  have hn' : Nonempty (Pair N) := Fintype.card_pos_iff.mp (by rw [pair_count]; exact Nat.choose_pos hn)
  exact bernstein (by intro i x; unfold leave; split <;> norm_num)
    (leave_count hn) (packing_exchange hc) hp.le hv hu

theorem concentration_zero [Nonempty (Level N l)] {c : Pair N → ℝ}
    (hp : 0 < density N l) (hv : scale (density N l) c = 0) :
    (∀ P : Level N l, stat leave c P = 0) ∧ ∀ u : ℝ, 0 ≤ u →
      tail (stat (leave (l := l)) c) u = if u = 0 then 1 else 0 :=
  zero_scale leave hp hv


/-- The orientation cube is in bijection with its family of packings.
The coordinates are components, so both ends always receive the same bit. -/
def orientationEquiv (P : Blocks N) (y z : Fin N) :
    (↥(paths P y z) → Bool) ≃ ↥(Set.range (orient P y z)) :=
  Equiv.ofInjective _ (orientation_injective P y z)

theorem endpoint_swap (P : Blocks N) (y z w i : Fin N)
    (hi : i ∈ ends P y z w) :
    (covered (pathFlip P y z w) y i ↔ covered P z i) ∧
    (covered (pathFlip P y z w) z i ↔ covered P y i) ∧
    ¬(covered P y i ↔ covered P z i) := by
  obtain ⟨_,hm,ho,he⟩ := mem_filter.mp hi
  unfold pathFlip
  rw [status (part_closed ..) ho,status (part_closed ..) ho]
  simp [hm,he]

end StsV4.PathFlips
end
end
