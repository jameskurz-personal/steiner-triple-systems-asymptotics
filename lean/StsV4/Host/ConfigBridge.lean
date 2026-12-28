module

public import StsV4.Host.SchemeBridge
public import StsV4.Host.Configurations

/-!
# The inputs of Theorem 1.4

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The proof of Theorem 1.4 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760) in `Host/Configurations` starts from the record `Inputs`. This module supplies it.

* `outer`: the blocks of a packing outside the reserve, as blocks on `[n]`; `edgeSets`: the pairs of a graph.
* `completions`: the systems that belong to a decomposition `(𝒫, T_1, T_2, T_3)`.
* `model`: the finite model of `Host/Configurations`, from `Three/Exchangeable`.
* `model_hostLaw`: **equation (7.18)**, the block-prescription half of Theorem 7.1.
* `inputs`: the record `Inputs`, without hypotheses.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace StsV4.Host.ConfigBridge

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Three
open StsV4.Prob.Finite (uExp uProb)
open scoped Classical

/-! ### Blocks and pairs outside the reserve -/

section Outer

variable {n : ℕ} {R : Finset (Fin n)}

/-- The blocks outside the reserve, as blocks on `[n]`. -/
def outer (P : Finset (Finset (Outside R))) : Configurations.Sys n :=
  P.map ⟨fun b => b.map (inc R), map_injective _⟩

lemma mem_outer {P : Finset (Finset (Outside R))} {b : Finset (Fin n)} :
    b ∈ outer P ↔ ∃ p ∈ P, p.map (inc R) = b := by
  simp only [outer, Finset.mem_map, Function.Embedding.coeFn_mk]

lemma outer_subset {P P' : Finset (Finset (Outside R))} : outer P ⊆ outer P' ↔ P ⊆ P' :=
  map_subset_map

lemma outer_insidePart {Q : Configurations.Sys n} (h : Disjoint R (Configurations.pts Q)) :
    outer (insidePart R Q) = Q := by
  ext b
  rw [mem_outer]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact mem_insidePart.1 hp
  · intro hb
    have h1 : ∀ x ∈ b, x ∉ R := fun x hx hR =>
      disjoint_left.1 h hR (Configurations.point.2 ⟨b, hb, hx⟩)
    have h2 : (b.subtype (· ∉ R)).map (inc R) = b := subtype_map_of_mem h1
    exact ⟨_, by rw [mem_insidePart, h2]; exact hb, h2⟩

lemma outer_packing {P : Finset (Finset (Outside R))} (h : IsPacking P) : IsPacking (outer P) := by
  refine ⟨fun b hb => ?_, fun u v huv b hb b' hb' hu hv hu' hv' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_outer.1 hb
    rw [card_map]; exact h.1 p hp
  · obtain ⟨p, hp, rfl⟩ := mem_outer.1 hb
    obtain ⟨p', hp', rfl⟩ := mem_outer.1 hb'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv
    rw [h.eq_of_mem hp hp' (fun h => huv (congrArg _ h)) hx hy ((mem_map' _).1 hu')
      ((mem_map' _).1 hv')]

/-- Extension of a permutation of the points outside the reserve by the identity. -/
def extend (σ : Equiv.Perm (Outside R)) : Equiv.Perm (Fin n) := Exchangeable.liftPerm (inc R) σ

lemma extend_apply (σ : Equiv.Perm (Outside R)) (v : Outside R) : extend σ (v : Fin n) = σ v :=
  Exchangeable.lift_image (inc R) σ v

lemma extend_fix (σ : Equiv.Perm (Outside R)) {x : Fin n} (hx : x ∈ R) : extend σ x = x :=
  Exchangeable.lift_fix (inc R) σ (by rintro ⟨v, rfl⟩; exact v.2 hx)

lemma map_extend (σ : Equiv.Perm (Outside R)) (b : Finset (Outside R)) :
    (b.map (inc R)).map (extend σ).toEmbedding = (b.map σ.toEmbedding).map (inc R) := by
  rw [map_map, map_map]
  congr 1
  ext v
  exact congrArg Fin.val (extend_apply σ v)

lemma outer_relabel (σ : Equiv.Perm (Outside R)) (P : Finset (Finset (Outside R))) :
    outer (relabel σ P) = relabel (extend σ) (outer P) := by
  ext b
  constructor
  · intro hb
    obtain ⟨p, hp, rfl⟩ := mem_outer.1 hb
    have h1 : (p.map σ.symm.toEmbedding).map σ.toEmbedding = p := by ext x; simp
    rw [← h1, ← map_extend, map_mem_relabel]
    exact mem_outer.2 ⟨_, (mem_relabel σ).1 hp, rfl⟩
  · intro hb
    obtain ⟨p, hp, h⟩ := mem_outer.1 ((mem_relabel _).1 hb)
    have h1 : (b.map (extend σ).symm.toEmbedding).map (extend σ).toEmbedding = b := by ext x; simp
    rw [← h1, ← h, map_extend]
    exact mem_outer.2 ⟨_, (map_mem_relabel σ).2 hp, rfl⟩

/-- The pairs of a graph on the points outside the reserve, as sets of two points of `[n]`. -/
def edgeSets (G : SimpleGraph (Outside R)) : Configurations.Sys n :=
  univ.filter fun e => ∃ v w : Outside R, G.Adj v w ∧ e = {(v : Fin n), (w : Fin n)}

lemma exists_of_mem_edgeSets {G : SimpleGraph (Outside R)} {e : Finset (Fin n)} (h : e ∈ edgeSets G) :
    ∃ v w : Outside R, G.Adj v w ∧ e = {(v : Fin n), (w : Fin n)} := (mem_filter.1 h).2

lemma mem_edgeSets {G : SimpleGraph (Outside R)} {v w : Outside R} :
    ({(v : Fin n), (w : Fin n)} : Finset (Fin n)) ∈ edgeSets G ↔ G.Adj v w := by
  simp only [edgeSets, mem_filter, mem_univ, true_and]
  refine ⟨?_, fun h => ⟨v, w, h, rfl⟩⟩
  rintro ⟨x, y, h, he⟩
  have h1 : (x : Fin n) ∈ ({(v : Fin n), (w : Fin n)} : Finset (Fin n)) := by rw [he]; simp
  have h2 : (y : Fin n) ∈ ({(v : Fin n), (w : Fin n)} : Finset (Fin n)) := by rw [he]; simp
  simp only [mem_insert, mem_singleton, Subtype.coe_inj] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (h.ne rfl).elim
  · exact h
  · exact h.symm
  · exact (h.ne rfl).elim

/-- A graph with all degrees at most `2 k` has at most `|V| k` pairs. -/
lemma card_edgeSets {G : SimpleGraph (Outside R)} {k : ℕ} (h : ∀ v, (nbh G v).card ≤ 2 * k) :
    (edgeSets G).card ≤ Fintype.card (Outside R) * k := by
  let φ : Sym2 (Outside R) → Finset (Fin n) := fun e => univ.filter fun x => ∃ v ∈ e, (v : Fin n) = x
  have h1 : edgeSets G ⊆ G.edgeFinset.image φ := by
    intro e he
    obtain ⟨v, w, hvw, rfl⟩ := (mem_filter.1 he).2
    refine mem_image.2 ⟨s(v, w), by simpa using hvw, ?_⟩
    ext x
    simp only [φ, mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      exacts [⟨v, Or.inl rfl, rfl⟩, ⟨w, Or.inr rfl, rfl⟩]
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, G.degree v ≤ Fintype.card (Outside R) * (2 * k) := by
    refine (sum_le_card_nsmul univ _ (2 * k) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SchemeBridge.neighbour_card]
    exact h v
  have h4 : 2 * G.edgeFinset.card ≤ 2 * (Fintype.card (Outside R) * k) := by
    calc _ = ∑ v, G.degree v := h2.symm
      _ ≤ _ := h3
      _ = _ := by ring
  exact ((card_le_card h1).trans card_image_le).trans (by omega)

end Outer

/-! ### The model -/

section Model

variable {n k : ℕ} {R : Finset (Fin n)} (s : Exchangeable.Split R k) (τ : ReservePattern R)

/-- The pattern lemma together with the split of the colours into three groups. -/
def parts : PatternSTS τ ≃ Exchangeable.Decorated s τ := (patternEquiv τ).trans (Exchangeable.grouping s τ)

lemma parts_packing (B : PatternSTS τ) : (parts s τ B).1.1.1.1 = insidePart R B.1 := rfl

/-- The systems that belong to the decomposition `d`. -/
def completions (d : Exchangeable.D s τ) : Finset (Configurations.Sys n) :=
  univ.filter fun B => ∃ h : IsSTS B ∧ Realizes τ B, (parts s τ ⟨B, h⟩).1 = d

lemma mem_completions {d : Exchangeable.D s τ} {B : Configurations.Sys n} :
    B ∈ completions s τ d ↔ ∃ h : IsSTS B ∧ Realizes τ B, (parts s τ ⟨B, h⟩).1 = d := by
  simp only [completions, mem_filter, mem_univ, true_and]

lemma card_completions (d : Exchangeable.D s τ) :
    ((completions s τ d).card : ℝ) = ∏ i, Exchangeable.count s τ i (d.1.2 i).1 := by
  have h1 : Fintype.card (∀ i, Exchangeable.Paint s τ i (d.1.2 i).1) = (completions s τ d).card := by
    rw [← card_univ]
    refine card_bij (fun m _ => ((parts s τ).symm ⟨d, m⟩).1) (fun m _ => ?_) (fun m _ m' _ h => ?_) ?_
    · refine (mem_completions s τ).2 ⟨((parts s τ).symm ⟨d, m⟩).2, ?_⟩
      exact congrArg Sigma.fst ((parts s τ).apply_symm_apply ⟨d, m⟩)
    · exact sigma_mk_injective ((parts s τ).symm.injective (Subtype.ext h))
    · intro B hB
      obtain ⟨h, hd⟩ := (mem_completions s τ).1 hB
      subst hd
      exact ⟨(parts s τ ⟨B, h⟩).2, mem_univ _,
        congrArg Subtype.val ((parts s τ).symm_apply_apply ⟨B, h⟩)⟩
  rw [← h1, ← Nat.card_eq_fintype_card, Nat.card_pi]
  push_cast
  rfl

/-- The rotation of the three groups. -/
def turn3 : Equiv.Perm (Fin 3) := Equiv.addRight 2

lemma turn3_succ (i : Fin 3) : turn3 (i + 1) = i := by revert i; decide

lemma union_degree (x : Exchangeable.Q s τ) (v : Outside R) :
    (nbh (x.1.1.1 ⊔ x.1.2.1) v).card ≤ 2 * k := by
  have h1 := forbDeg_pair (SchemeBridge.pairsEquiv s τ x) v
  rw [SchemeBridge.forbDeg_eq] at h1
  have h2 : (nbh (x.1.1.1 ⊔ x.1.2.1) v).card = groupDeg s τ 0 v + groupDeg s τ 1 v := h1
  have h3 := groupDeg_le s τ 0 v
  have h4 := groupDeg_le s τ 1 v
  omega

/-- **The finite model of `Host/Configurations`**, for a pattern that some system realizes. -/
def model (hq : 0 < QH τ) (hne : Nonempty (Exchangeable.Q s τ)) : Configurations.Model τ where
  Ω := Exchangeable.Q s τ
  Δ := Exchangeable.D s τ
  pairs := Exchangeable.qFinite s τ
  tuples := Exchangeable.dFinite s τ
  inh := hne
  F x := edgeSets (x.1.1.1 ⊔ x.1.2.1)
  pair := Exchangeable.pair s τ
  packing d := outer d.1.1.1
  f := Exchangeable.F s τ
  f_pos := Exchangeable.F_nonneg s τ
  y := Reduction.y s τ
  y_pos x := by
    unfold Reduction.y Exchangeable.f Exchangeable.c Exchangeable.count uExp
    positivity
  pair_value _ := rfl
  complete := completions s τ
  distinct d e hde := disjoint_left.2 fun B hd he => by
    obtain ⟨h, rfl⟩ := (mem_completions s τ).1 hd
    obtain ⟨_, h'⟩ := (mem_completions s τ).1 he
    exact hde h'
  all B := by
    constructor
    · rintro ⟨d, hd⟩; exact ((mem_completions s τ).1 hd).1
    · exact fun h => ⟨_, (mem_completions s τ).2 ⟨h, rfl⟩⟩
  inside d B hB Q hQ := by
    obtain ⟨h, rfl⟩ := (mem_completions s τ).1 hB
    rw [parts_packing]
    constructor
    · intro h1 b hb
      obtain ⟨p, hp, rfl⟩ := mem_outer.1 (h1 hb)
      exact mem_insidePart.1 hp
    · intro h1
      rw [← outer_insidePart hQ, outer_subset]
      exact fun p hp => mem_insidePart.2 (h1 (mem_insidePart.1 hp))
  scale := Exchangeable.c s τ 0 ^ 3 * Fintype.card (Exchangeable.Q s τ)
  weight d := by
    have hc := (Exchangeable.c_pos s τ hq 0).ne'
    rw [card_completions, Fin.prod_univ_three]
    simp only [Exchangeable.F, Exchangeable.f, Exchangeable.c_eq s τ 1, Exchangeable.c_eq s τ 2]
    field_simp
  scale_pos := by
    have hc := Exchangeable.c_pos s τ hq 0
    positivity
  rot := Exchangeable.shuffle s τ turn3
  perm := extend (Exchangeable.σ s τ turn3)
  support x hx := by
    by_cases hR : x ∈ R
    · exact extend_fix _ hR
    · refine (extend_apply _ ⟨x, hR⟩).trans (congrArg Subtype.val (Exchangeable.points_fix τ _ ?_))
      rintro ⟨e, he⟩
      exact hx e (congrArg Subtype.val he)
  action d := outer_relabel _ d.1.1.1
  cycle d i := by
    have h := Exchangeable.F_move s τ turn3 d (i + 1)
    rwa [turn3_succ] at h
  blocked d := disjoint_left.2 fun e he hb => by
    obtain ⟨v, w, hvw, rfl⟩ := exists_of_mem_edgeSets he
    obtain ⟨t, ht, het⟩ := mem_biUnion.1 hb
    obtain ⟨p, hp, rfl⟩ := mem_outer.1 ht
    have h1 := (mem_powersetCard.1 het).1
    have hv : v ∈ p := (mem_map' (inc R)).1 (h1 (mem_insert_self _ _))
    have hw : w ∈ p := (mem_map' (inc R)).1 (h1 (mem_insert_of_mem (mem_singleton_self _)))
    have h2 : (leaveGraph d.1.1.1).Adj v w := (d.2.1 v w).2 (hvw.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
    exact h2.2 p hp ⟨hv, hw⟩
  pack d := outer_packing d.1.1.2.1

variable {s τ} {hq : 0 < QH τ} {hne : Nonempty (Exchangeable.Q s τ)}

/-- The number of elements does not depend on the decision procedure. -/
lemma card_filter_eq {A : Type} {S : Finset A} {p q : A → Prop} {i : DecidablePred p} {j : DecidablePred q}
    (h : ∀ a, p a ↔ q a) : (@Finset.filter A p i S).card = (@Finset.filter A q j S).card :=
  congrArg Finset.card (Finset.ext fun a => by rw [mem_filter, mem_filter, h a])

lemma model_W_empty (x : Exchangeable.Q s τ) :
    (model s τ hq hne).W ∅ x = Exchangeable.W s τ x := by
  unfold Configurations.Model.W Configurations.Model.slice Exchangeable.W
  rw [Fintype.card_subtype]
  simp only [empty_subset, filter_true]
  exact congrArg Nat.cast (card_filter_eq fun _ => Iff.rfl)

lemma model_w_empty : (model s τ hq hne).w ∅ = Exchangeable.w s τ := by
  unfold Configurations.Model.w Exchangeable.w
  exact congrArg uExp (funext model_W_empty)

/-- The packings of the decompositions over a pair `x` are the packings of the host class. -/
lemma image_fibre (x : Exchangeable.Q s τ) :
    (univ.filter fun d => Exchangeable.pair s τ d = x).image (fun d => d.1.1.1) =
      host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2) := by
  have hinj : Set.InjOn (fun d : Exchangeable.D s τ => d.1.1.1)
      (univ.filter fun d => Exchangeable.pair s τ d = x : Finset (Exchangeable.D s τ)) := by
    intro d hd e he h
    have h1 := Exchangeable.fiber_injective s τ x (a₁ := ⟨d, (mem_filter.1 (mem_coe.1 hd)).2⟩)
      (a₂ := ⟨e, (mem_filter.1 (mem_coe.1 he)).2⟩) (Subtype.ext h)
    exact congrArg Subtype.val h1
  refine eq_of_subset_of_card_le (fun P hP => ?_) ?_
  · obtain ⟨d, hd, rfl⟩ := mem_image.1 hP
    obtain rfl := (mem_filter.1 hd).2
    refine (SchemeBridge.eligible_iff s τ _ d.1.1).1 ⟨fun v w h => ?_, fun v => ?_⟩
    · exact (d.2.1 v w).2 (h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩)
    · have h1 : Exchangeable.leftover s τ (Exchangeable.pair s τ d) d.1.1 = (d.1.2 2).1 := by
        ext v w; exact (Exchangeable.remainder s τ d v w).symm
      rw [h1]; exact (d.1.2 2).2 v
  · rw [card_image_of_injOn hinj]
    have h1 := SchemeBridge.W_eq_pairW s τ x
    unfold Exchangeable.W pairW at h1
    rw [Fintype.card_subtype] at h1
    exact (Nat.cast_injective h1).ge

lemma model_W (x : Exchangeable.Q s τ) {Q : Configurations.Sys n}
    (hQ : Disjoint R (Configurations.pts Q)) :
    (model s τ hq hne).W Q x = (((host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2)).filter fun P =>
      Holds (x.1.1.1 ⊔ x.1.2.1) P ⟨insidePart R Q, ∅⟩).card : ℝ) := by
  have hsub : ∀ P : Finset (Finset (Outside R)), Q ⊆ outer P ↔ insidePart R Q ⊆ P := by
    intro P
    conv_lhs => rw [← outer_insidePart hQ]
    exact outer_subset
  rw [← image_fibre x]
  unfold Configurations.Model.W Configurations.Model.slice
  congr 1
  refine card_bij (fun (d : Exchangeable.D s τ) _ => d.1.1.1) (fun d hd => ?_) (fun d hd e he h => ?_)
    fun P hP => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hd
    exact mem_filter.2 ⟨mem_image.2 ⟨d, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩,
      (hsub _).1 (mem_filter.1 h1).2, by simp⟩
  · exact congrArg Subtype.val (Exchangeable.fiber_injective s τ x
      (a₁ := ⟨d, (mem_filter.1 hd).2⟩) (a₂ := ⟨e, (mem_filter.1 he).2⟩) (Subtype.ext h))
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨d, hd, rfl⟩ := mem_image.1 h1
    exact ⟨d, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (hsub _).2 h2.1⟩, (mem_filter.1 hd).2⟩, rfl⟩

lemma insidePart_card {Q : Configurations.Sys n} (hQ : Disjoint R (Configurations.pts Q)) :
    (insidePart R Q).card = Q.card := by
  conv_rhs => rw [← outer_insidePart hQ]
  rw [outer, card_map]

/-- The prescription of the blocks `𝒬` is compatible with `T_1 + T_2` unless the graph meets `∂𝒬`. -/
lemma compatible_of_not_bad {Q : Configurations.Sys n} (hp : IsPacking Q) {x : Exchangeable.Q s τ}
    (h : ¬(model s τ hq hne).bad Q x) :
    Compatible (x.1.1.1 ⊔ x.1.2.1) (⟨insidePart R Q, ∅⟩ : Prescription (Outside R)) := by
  refine ⟨insidePart_isPacking hp, by simp, by simp, fun u v huv hadj => h fun hd => ?_⟩
  rcases mem_pairs.1 huv with h1 | h1
  · exact absurd h1 (notMem_empty _)
  obtain ⟨hne', b, hb, hu, hv⟩ := mem_blockPairs.1 h1
  refine disjoint_left.1 hd (mem_edgeSets.2 hadj) (mem_biUnion.2 ⟨_, mem_insidePart.1 hb, ?_⟩)
  refine mem_powersetCard.2 ⟨?_, card_pair fun h => hne' (Subtype.ext h)⟩
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · exact mem_map_of_mem (inc R) hu
  · rw [mem_singleton.1 hy]; exact mem_map_of_mem (inc R) hv

/-- For prescribed blocks the main term is `N^{-b}`. -/
lemma mainTerm_blocks {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
    {B : Finset (Finset V)} (h : Compatible F (⟨B, ∅⟩ : Prescription V)) :
    mainTerm F d ⟨B, ∅⟩ = ((Fintype.card V : ℝ)⁻¹) ^ B.card := by
  rw [mainTerm_of_compatible h]
  simp [fdeg]

/-! #### Symmetry -/

/-- A permutation that fixes the image of `τ` acts on the graphs of each group. -/
def actGraph (q : Equiv.Perm (Outside R)) (hq' : ∀ e, q (τ e) = τ e) (i : Fin 3) :
    Exchangeable.Graph s τ i ≃ Exchangeable.Graph s τ i :=
  (Exchangeable.move q).subtypeEquiv fun T => by
    refine q.forall_congr fun v => ?_
    have h1 : Exchangeable.K s τ i (q v) = Exchangeable.K s τ i v := by
      ext j
      simp only [Exchangeable.K, mem_filter, mem_univ, true_and]
      refine not_congr ⟨fun ⟨e, h, h'⟩ => ⟨e, h, q.injective ((hq' e).trans h')⟩,
        fun ⟨e, h, h'⟩ => ⟨e, h, (hq' e).symm.trans (congrArg q h')⟩⟩
    let e : T ≃g Exchangeable.move q T := ⟨q, Exchangeable.move_adj q T _ _⟩
    have h2 : Nat.card ((Exchangeable.move q T).neighborSet (q v)) = Nat.card (T.neighborSet v) := by
      simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      exact e.degree_eq v
    rw [h1, h2]

/-- The action on the disjoint pairs. -/
def actPair (q : Equiv.Perm (Outside R)) (hq' : ∀ e, q (τ e) = τ e) :
    Exchangeable.Q s τ ≃ Exchangeable.Q s τ :=
  ((actGraph q hq' 0).prodCongr (actGraph q hq' 1)).subtypeEquiv fun p => by
    refine q.forall_congr fun v => q.forall_congr fun w => ?_
    exact not_congr (and_congr (Exchangeable.move_adj q _ v w).symm (Exchangeable.move_adj q _ v w).symm)

lemma actPair_adj (q : Equiv.Perm (Outside R)) (hq' : ∀ e, q (τ e) = τ e) (x : Exchangeable.Q s τ)
    (v w : Outside R) : ((actPair q hq' x).1.1.1 ⊔ (actPair q hq' x).1.2.1).Adj (q v) (q w) ↔
      (x.1.1.1 ⊔ x.1.2.1).Adj v w :=
  or_congr (Exchangeable.move_adj q _ v w) (Exchangeable.move_adj q _ v w)

/-- Two pairs of points outside the reserve and the image of `τ` are exchanged by a permutation that fixes the
image of `τ`. -/
lemma exists_perm {v w v' w' : Outside R} (h : v ≠ w) (h' : v' ≠ w') (hv : v ∉ Set.range τ)
    (hw : w ∉ Set.range τ) (hv' : v' ∉ Set.range τ) (hw' : w' ∉ Set.range τ) :
    ∃ q : Equiv.Perm (Outside R), (∀ e, q (τ e) = τ e) ∧ q v = v' ∧ q w = w' := by
  set u := Equiv.swap v v' w with hu
  have hu1 : u ≠ v' := fun h1 => h ((Equiv.swap v v').injective (by
    rw [Equiv.swap_apply_left, ← hu, h1]))
  have hu2 : u ∉ Set.range τ := by
    rw [hu, Equiv.swap_apply_def]; split_ifs <;> assumption
  refine ⟨(Equiv.swap v v').trans (Equiv.swap u w'), fun e => ?_, ?_, ?_⟩
  · have he : ∀ y ∉ Set.range τ, τ e ≠ y := fun y hy h1 => hy ⟨e, h1⟩
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (he _ hv) (he _ hv'),
      Equiv.swap_apply_of_ne_of_ne (he _ hu2) (he _ hw')]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu1.symm h']
  · rw [Equiv.trans_apply, ← hu, Equiv.swap_apply_left]

lemma exists_points {a : Finset (Fin n)}
    (ha : a ∈ ((univ \ R) \ ((univ.map τ).map (inc R))).powersetCard 2) :
    ∃ v w : Outside R, v ≠ w ∧ v ∉ Set.range τ ∧ w ∉ Set.range τ ∧ a = {(v : Fin n), (w : Fin n)} := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 ha
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  have key : ∀ z ∈ ({x, y} : Finset (Fin n)), ∃ hz : z ∉ R, (⟨z, hz⟩ : Outside R) ∉ Set.range τ := by
    intro z hz
    obtain ⟨h3, h4⟩ := mem_sdiff.1 (h1 hz)
    refine ⟨(mem_sdiff.1 h3).2, ?_⟩
    rintro ⟨e, he⟩
    exact h4 (mem_map.2 ⟨τ e, mem_map_of_mem _ (mem_univ _), congrArg Subtype.val he⟩)
  obtain ⟨hx, hx'⟩ := key x (by simp)
  obtain ⟨hy, hy'⟩ := key y (by simp)
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h), hx', hy', rfl⟩

/-- Under the uniform law on the pairs, all pairs of points outside the reserve and the image of `τ` are covered
with the same probability. -/
lemma model_uniform {a c : Finset (Fin n)}
    (ha : a ∈ ((univ \ R) \ ((univ.map τ).map (inc R))).powersetCard 2)
    (hc : c ∈ ((univ \ R) \ ((univ.map τ).map (inc R))).powersetCard 2) :
    uProb (fun x : Exchangeable.Q s τ => a ∈ edgeSets (x.1.1.1 ⊔ x.1.2.1)) =
      uProb (fun x : Exchangeable.Q s τ => c ∈ edgeSets (x.1.1.1 ⊔ x.1.2.1)) := by
  obtain ⟨v, w, h1, h2, h3, rfl⟩ := exists_points ha
  obtain ⟨v', w', h1', h2', h3', rfl⟩ := exists_points hc
  obtain ⟨q, hq', rfl, rfl⟩ := exists_perm h1 h1' h2 h3 h2' h3'
  symm
  unfold uProb
  rw [← Colour.PaletteBridge.uExp_equiv (actPair (s := s) q hq')]
  refine congrArg uExp (funext fun x => ?_)
  simp only [mem_edgeSets, actPair_adj]

lemma model_size (x : Exchangeable.Q s τ) :
    (edgeSets (x.1.1.1 ⊔ x.1.2.1)).card ≤ (n - R.card) * (R.card / 3) := by
  have h1 := card_edgeSets (union_degree s τ x)
  rw [card_outside, Fintype.card_fin] at h1
  have h2 : R.card / 3 = k := by rw [card_reserve s]; omega
  rwa [h2]

end Model

/-! ### The estimates -/

/-- `k = ⌊n^κ⌋` is in the range `k ≍ n^κ`. -/
lemma floor_range {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) : Range κ 2 ⌊(n : ℝ) ^ κ⌋₊ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : (1 : ℝ) ≤ (n : ℝ) ^ κ := Real.one_le_rpow hn1 hκ.le
  have h4 := Nat.floor_le (show 0 ≤ (n : ℝ) ^ κ by linarith)
  have h5 := Nat.lt_floor_add_one ((n : ℝ) ^ κ)
  have h6 : (1 : ℝ) ≤ ⌊(n : ℝ) ^ κ⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 hy
  exact ⟨by linarith, by linarith⟩

/-- **Equation (7.18):** `W^𝒬(T_1, T_2) = (1 + O(k / N)) N^{-b} W(T_1, T_2)` unless `T_1 + T_2` meets `∂𝒬`,
uniformly over the reserves, the patterns, the systems `𝒬` and the pairs. -/
theorem model_hostLaw {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) (b : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (R : Finset (Fin n)) (s : Exchangeable.Split R ⌊(n : ℝ) ^ κ⌋₊)
      (τ : ReservePattern R) (hq : 0 < QH τ) (hne : Nonempty (Exchangeable.Q s τ))
      (Q : Configurations.Sys n), IsPacking Q → Q.card = b → Disjoint R (Configurations.pts Q) →
        (model s τ hq hne).HostLaw Q t := by
  obtain ⟨C, N₁, hC, h⟩ := SchemeBridge.theorem_7_1_unconditional hκ hκ1 (2 + 2 * 13) (by norm_num) b
  obtain ⟨N₂, hN₂, h2⟩ := Range.small hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num) 1 (2 * C) ht
  obtain ⟨N₃, hN₃, h3⟩ := Range.small hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num) 1 6 one_pos
  refine ⟨max (2 * N₁) (max N₂ N₃), fun n hn R s τ hq hne Q hp hb hQ => ?_⟩
  intro (x : Exchangeable.Q s τ) hx hbad
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have hn1 : 1 ≤ n := by omega
  have hR := floor_range hκ hn1
  generalize ⌊(n : ℝ) ^ κ⌋₊ = k at s hR
  obtain ⟨-, hk1, h4, -⟩ := h2 k n n2 hR
  obtain ⟨-, -, h5, -⟩ := h3 k n n3 hR
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have h6k : 6 * k ≤ n := by
    rw [← mul_div_assoc, div_le_one hnp] at h5
    exact_mod_cast h5
  have hcard : Fintype.card (Outside R) = n - 3 * k := by
    rw [card_outside, Fintype.card_fin, card_reserve s]
  have hcard' : n - R.card = Fintype.card (Outside R) := by rw [card_outside, Fintype.card_fin]
  have hR' : Range κ (2 + 2 * 13) k (Fintype.card (Outside R)) := by
    rw [hcard]
    exact (hR.delete hκ (by linarith) (by norm_num) (by omega) (by omega)).mono (by norm_num)
  have hG : Groups 13 k (groupDeg s τ) := by
    obtain ⟨h4, e, X, h5, h6⟩ := groups_reserve s τ
    exact ⟨fun i v => (h4 i v).trans (by norm_num), e, X, h5.trans (by gcongr; norm_num), h6⟩
  obtain ⟨g1, g2⟩ := pair_setting (by norm_num) hk1 hG (SchemeBridge.pairsEquiv s τ x)
  rw [model_W_empty, SchemeBridge.W_eq_pairW] at hx ⊢
  have hhost : (host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2)).Nonempty := card_pos.1 (by exact_mod_cast hx)
  have hcomp := compatible_of_not_bad hp hbad
  have hlaw := h (by rw [hcard]; omega) k _ _ hR' g1 g2 hhost ⟨insidePart R Q, ∅⟩
    (by simp only [Prescription.size, card_empty, add_zero, insidePart_card hQ, hb, le_refl])
  have hmain := mainTerm_blocks (d := groupDeg s τ 2) hcomp
  rw [insidePart_card hQ] at hmain
  set N : ℝ := (Fintype.card (Outside R) : ℝ) with hN
  have hNp : 0 < N := by
    have : 0 < Fintype.card (Outside R) := by rw [hcard]; omega
    rw [hN]; exact_mod_cast this
  have hW := card_holds (x.1.1.1 ⊔ x.1.2.1) (host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2))
    ⟨insidePart R Q, ∅⟩
  rw [← model_W (hq := hq) (hne := hne) x hQ] at hW
  have hx' : (pairW (groupDeg s τ 2) (SchemeBridge.pairsEquiv s τ x).1 : ℝ) ≠ 0 := hx.ne'
  have hx2 : (pairW (groupDeg s τ 2) (SchemeBridge.pairsEquiv s τ x).1 : ℝ) =
      (host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2)).card := rfl
  rw [hx2] at hx' ⊢
  rw [hW, hcard', ← hN, ← mul_assoc, mul_div_cancel_right₀ _ hx']
  set p := prob (x.1.1.1 ⊔ x.1.2.1) (host (x.1.1.1 ⊔ x.1.2.1) (groupDeg s τ 2)) ⟨insidePart R Q, ∅⟩
    with hp'
  have hlaw' : |p - (N⁻¹) ^ Q.card| ≤ C * (k / N) * (N⁻¹) ^ Q.card := by rw [← hmain]; exact hlaw
  have hNb : 0 < N ^ Q.card := by positivity
  have e1 : N ^ Q.card * (N⁻¹) ^ Q.card = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hNp.ne', one_pow]
  have e2 : N ^ Q.card * p - 1 = N ^ Q.card * (p - (N⁻¹) ^ Q.card) := by rw [mul_sub, e1]
  rw [e2, abs_mul, abs_of_pos hNb]
  have hNn : (n : ℝ) ≤ 2 * N := by
    rw [hN, hcard]
    exact_mod_cast (by omega : n ≤ 2 * (n - 3 * k))
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc N ^ Q.card * |p - (N⁻¹) ^ Q.card| ≤ N ^ Q.card * (C * (k / N) * (N⁻¹) ^ Q.card) := by gcongr
    _ = C * (k / N) * (N ^ Q.card * (N⁻¹) ^ Q.card) := by ring
    _ = C * (k / N) := by rw [e1, mul_one]
    _ ≤ C * (2 * (k / n)) := by
        gcongr
        rw [← mul_div_assoc, div_le_div_iff₀ hNp hnp]
        nlinarith
    _ = 2 * C * (k / n) := by ring
    _ ≤ t := h4

/-- **The pair moments** `𝔼 (f_1 f_2)^s = 1 + O(η)`, `s = 1, 2`, from Propositions 5.1 and 5.7, uniformly over the
reserves and the patterns. -/
theorem pair_moments {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 200) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (n % 6 = 1 ∨ n % 6 = 3) →
      ∀ (R : Finset (Fin n)) (s : Exchangeable.Split R ⌊(n : ℝ) ^ κ⌋₊) (τ : ReservePattern R),
        0 < QH τ ∧ Nonempty (Exchangeable.D s τ) ∧
          Colour.Disjoint.TupleMoments (Reduction.y s τ) η := by
  set u : ℝ := min (η / 36) (1 / 3) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 3 := min_le_right _ _
  have huη : 36 * u ≤ η := by linarith [min_le_left (η / 36) (1 / 3 : ℝ)]
  obtain ⟨N₁, h1⟩ := Colour.PaletteBridge.range_large hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num)
    (max 152 (10 / u ^ 2))
  obtain ⟨N₂, h2⟩ := varrho_lt_one hκ hκ1 (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨max (max N₁ N₂) 1, fun n hn hadm R s τ => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have hR := floor_range hκ n3
  generalize ⌊(n : ℝ) ^ κ⌋₊ = k at s hR
  obtain ⟨g1, g2⟩ := h1 k n n1 hR
  rw [max_le_iff] at g1
  have hk : 152 ≤ k := by exact_mod_cast g1.1
  have hk0 : (0 : ℝ) < k := by linarith [g1.1]
  have hr : varrho n R.card < 1 := by rw [card_reserve s]; exact h2 k n n2 hR
  have hrate : 10 / (k : ℝ) ≤ u ^ 2 := by
    have := g1.2
    rw [div_le_iff₀ (by positivity)] at this ⊢
    linarith
  have hrate' : 1 / (k : ℝ) ≤ u ^ 2 := le_trans (by gcongr; norm_num) hrate
  have hD : Nonempty (Exchangeable.D s τ) := Fintype.card_pos_iff.1 (Exchangeable.d_pos s τ hadm hr)
  have hset := TwoReserves.pair_setting s τ
    (TwoReserves.pair_range_large hk g2 hrate' (by nlinarith : u ^ 2 ≤ 1 / 8))
  have h51 : TwoReserves.Proposition51 := ⟨fun hc hk hC hr => Colour.Moments.palette_moments hc hk hC hr⟩
  have hpal := fun i => TwoReserves.paletteMoments_of_bounds s h51 τ i hk
    (TwoReserves.room_of_range hk g2).2 g2 hadm ((TwoReserves.colour_rate hk).1.trans hrate)
  have hmom := Reduction.tuple_bridge s τ hu0 hset (hpal 0) (hpal 1)
  exact ⟨Exchangeable.QH_pos τ hadm hr, hD, hmom.first.trans huη, hmom.second.trans huη⟩

/-- **The record `Inputs` of `Host/Configurations`**, without hypotheses. -/
theorem inputs : Configurations.Inputs := by
  refine ⟨fun b δ hδ t ht => ?_⟩
  have hκ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨N₁, h1⟩ := model_hostLaw hκ le_rfl b ht
  obtain ⟨N₂, h2⟩ := SchemeBridge.fourth_moment hκ le_rfl ht
  obtain ⟨N₃, h3⟩ := pair_moments hκ le_rfl (show 0 < (δ / 9) ^ 2 by positivity)
  refine Filter.eventually_inf_principal.2 ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₁ (max N₂ N₃))] with n hn hadm
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  intro Q hp hb R hR hQ τ _
  obtain ⟨s⟩ := Exchangeable.split_exists (R := R) (k := ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊) hR
  obtain ⟨hq, hD, hy⟩ := h3 n n3 hadm R s τ
  have hne : Nonempty (Exchangeable.Q s τ) := hD.map (Exchangeable.pair s τ)
  obtain ⟨-, hw, h4⟩ := h2 n n2 hadm R s τ
  refine ⟨model s τ hq hne, h1 n n1 R s τ hq hne Q hp hb hQ, ⟨?_, ?_⟩, ⟨hy.first, hy.second⟩,
    model_size, fun a ha c hc => model_uniform ha hc⟩
  · rw [model_w_empty]; exact hw
  · refine le_of_eq_of_le (congrArg uExp (funext fun (x : Exchangeable.Q s τ) => ?_)) h4
    unfold Configurations.Model.g Reduction.g
    rw [model_w_empty, model_W_empty]

end StsV4.Host.ConfigBridge

end

end
