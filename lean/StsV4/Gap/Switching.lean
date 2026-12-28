module

public import StsV4.Gap.Irreducible
public import StsV4.Gap.K6
public import Mathlib.Tactic

/-!
# The spectral gap of the switching chain

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The inequality of Proposition 5.8 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760), and its combination with the irreducibility from `Gap/Irreducible`.

* `tw`, `act`, `sum_twist`: a switching permutes four points, for the edges between them only. The
  same operation on six points gives the fibre of a clean triple.
* `sum_rate`: a sum over switchings is a quarter of a sum over labelled ones.
* `sum_dl_sq`: the diagonal terms are `3 𝓔(ψ)`.
* `clean_terms`: the clean cross terms, by the inequality `K6.cross_terms` for the 15 matchings.
* `nonclean_terms`, `disjoint_terms`: the other triples, and the pairs without common edge.
* `square_estimate`: `‖L ψ‖² ≥ (2 r - 1 - 36 D²) 𝓔(ψ)`.
* `proposition_5_8`, `proposition_5_8_scale`: **Proposition 5.8** for tuples of disjoint graphs;
  `proposition_5_8_graph` for `𝒢(d, F)`, and `proposition_5_8_pair` for disjoint pairs `(T₁, T₂)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Gap

open Finset

/-! ### Twisting a graph on a few points -/

section Twist

variable {V ι κ : Type*}

lemma perm_inv (π : Equiv.Perm κ) (p : κ) : π⁻¹ (π p) = p := π.symm_apply_apply p
lemma perm_app (π : Equiv.Perm κ) (p : κ) : π (π⁻¹ p) = p := π.apply_symm_apply p

/-- `u` and `v` belong to the points `t`. -/
def In (t : κ → V) (u v : V) : Prop := (∃ p, t p = u) ∧ ∃ q, t q = v

/-- The points `t p` are permuted by `π`, for the edges between these points only. -/
def tw (t : κ → V) (π : Equiv.Perm κ) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((∃ p q, u = t p ∧ v = t q ∧ G.Adj (t (π p)) (t (π q))) ∨
    (¬In t u v ∧ G.Adj u v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun ⟨p, q, h1, h2, h3⟩ => ⟨q, p, h2, h1, h3.symm⟩)
    fun h1 => ⟨fun h2 => h1.1 ⟨h2.2, h2.1⟩, h1.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {t : κ → V} {G H : SimpleGraph V}

lemma tw_in (ht : Function.Injective t) (π : Equiv.Perm κ) (G : SimpleGraph V) (p q : κ) :
    (tw t π G).Adj (t p) (t q) ↔ G.Adj (t (π p)) (t (π q)) := by
  constructor
  · rintro ⟨h0, ⟨p', q', h1, h2, h3⟩ | ⟨h1, -⟩⟩
    · rwa [ht h1, ht h2]
    · exact absurd ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ h1
  · intro h
    refine ⟨fun h1 => ?_, Or.inl ⟨p, q, rfl, rfl, h⟩⟩
    rw [ht h1] at h
    exact h.ne rfl

lemma tw_out (π : Equiv.Perm κ) (G : SimpleGraph V) {u v : V} (h : ¬In t u v) :
    (tw t π G).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨h0, ⟨p', q', h1, h2, h3⟩ | ⟨-, h1⟩⟩
    · exact absurd ⟨⟨p', h1.symm⟩, ⟨q', h2.symm⟩⟩ h
    · exact h1
  · exact fun h1 => ⟨h1.ne, Or.inr ⟨h, h1⟩⟩

lemma ext_in (t : κ → V) (h1 : ∀ p q, G.Adj (t p) (t q) ↔ H.Adj (t p) (t q))
    (h2 : ∀ u v, ¬In t u v → (G.Adj u v ↔ H.Adj u v)) : G = H := by
  ext u v
  by_cases h : In t u v
  · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
    exact h1 p q
  · exact h2 u v h

lemma in_comp (t : κ → V) (ρ : Equiv.Perm κ) (u v : V) : In (t ∘ ρ) u v ↔ In t u v := by
  have h : ∀ w, (∃ p, (t ∘ ρ) p = w) ↔ ∃ p, t p = w := fun w =>
    ⟨fun ⟨p, h⟩ => ⟨ρ p, h⟩, fun ⟨p, h⟩ => ⟨ρ⁻¹ p, by simp [h]⟩⟩
  exact and_congr (h u) (h v)

lemma tw_tw (ht : Function.Injective t) (π σ : Equiv.Perm κ) (G : SimpleGraph V) :
    tw (t ∘ ⇑π⁻¹) σ (tw t π G) = tw t (σ * π) G := by
  have ht' : Function.Injective (t ∘ ⇑π⁻¹) := ht.comp (Equiv.injective _)
  refine ext_in t (fun p q => ?_) fun u v h => ?_
  · have h1 := tw_in ht' σ (tw t π G) (π p) (π q)
    simp only [Function.comp_apply, perm_inv] at h1
    rw [h1, tw_in ht, tw_in ht]
    simp
  · rw [tw_out σ _ (by rwa [in_comp]), tw_out π _ h, tw_out _ _ h]

lemma tw_comp (ht : Function.Injective t) (ρ σ : Equiv.Perm κ) (G : SimpleGraph V) :
    tw (t ∘ ρ) σ G = tw t (ρ * σ * ρ⁻¹) G := by
  refine ext_in t (fun p q => ?_) fun u v h => ?_
  · have h1 := tw_in (ht.comp ρ.injective) σ G (ρ⁻¹ p) (ρ⁻¹ q)
    simp only [Function.comp_apply, perm_app] at h1
    rw [h1, tw_in ht]
    simp
  · rw [tw_out σ _ (by rwa [in_comp]), tw_out _ _ h]

lemma tw_one (ht : Function.Injective t) (G : SimpleGraph V) : tw t 1 G = G :=
  ext_in t (fun p q => by rw [tw_in ht]; rfl) fun _ _ h => tw_out _ _ h

/-- The twist of all graphs of a tuple. -/
def twx (t : κ → V) (π : Equiv.Perm κ) (x : ι → SimpleGraph V) : ι → SimpleGraph V :=
  fun j => tw t π (x j)

/-- The points `t` are different and induce in the union exactly the matching `μ`, and its edges
belong to the same graph. -/
def Clean (μ : κ → κ) (F : SimpleGraph V) (x : ι → SimpleGraph V) (t : κ → V) : Prop :=
  Function.Injective t ∧ (∀ p q, ¬F.Adj (t p) (t q)) ∧
    ∃ i, ∀ j p q, (x j).Adj (t p) (t q) ↔ j = i ∧ q = μ p

/-- Two permutations lead to the same matching. -/
def Same (μ : κ → κ) (π π' : Equiv.Perm κ) : Prop := ∀ p q, π q = μ (π p) ↔ π' q = μ (π' p)

instance [Fintype κ] [DecidableEq κ] (μ : κ → κ) (π π' : Equiv.Perm κ) : Decidable (Same μ π π') :=
  inferInstanceAs (Decidable (∀ p q, π q = μ (π p) ↔ π' q = μ (π' p)))

variable {μ : κ → κ} {F : SimpleGraph V} {x : ι → SimpleGraph V}

lemma twx_same (h : Clean μ F x t) {π π' : Equiv.Perm κ} (hs : Same μ π π') :
    twx t π x = twx t π' x := by
  obtain ⟨ht, -, i, hi⟩ := h
  refine funext fun j => ext_in t (fun p q => ?_) fun u v h => ?_
  · rw [twx, twx, tw_in ht, tw_in ht, hi, hi, hs p q]
  · rw [twx, twx, tw_out _ _ h, tw_out _ _ h]

lemma Clean.twist (h : Clean μ F x t) (π : Equiv.Perm κ) : Clean μ F (twx t π x) (t ∘ ⇑π⁻¹) := by
  obtain ⟨ht, hF, i, hi⟩ := h
  refine ⟨ht.comp (Equiv.injective _), fun p q => hF _ _, i, fun j p q => ?_⟩
  simp only [twx, Function.comp_apply]
  rw [tw_in ht, perm_app, perm_app, hi]

lemma Clean.comp (h : Clean μ F x t) {ρ : Equiv.Perm κ} (hρ : ∀ p, ρ (μ p) = μ (ρ p)) :
    Clean μ F x (t ∘ ρ) := by
  obtain ⟨ht, hF, i, hi⟩ := h
  refine ⟨ht.comp ρ.injective, fun p q => hF _ _, i, fun j p q => ?_⟩
  simp only [Function.comp_apply]
  rw [hi, ← hρ, ρ.injective.eq_iff]

lemma clean_comp_iff {ρ : Equiv.Perm κ} (hρ : ∀ p, ρ (μ p) = μ (ρ p)) :
    Clean μ F x (t ∘ ρ) ↔ Clean μ F x t := by
  refine ⟨fun h => ?_, fun h => h.comp hρ⟩
  have h1 := h.comp (ρ := ρ⁻¹) fun p => by
    apply ρ.injective
    rw [perm_app, hρ, perm_app]
  have h2 : (t ∘ ⇑ρ) ∘ ⇑ρ⁻¹ = t := by funext p; simp
  rwa [h2] at h1

/-- At most one common point. -/
def Few {κ' : Type*} (t : κ → V) (t' : κ' → V) : Prop :=
  ∀ p q p' q', t p = t' p' → t q = t' q' → p = q

lemma few_comp {κ' : Type*} {t' : κ' → V} (ρ : Equiv.Perm κ) : Few (t ∘ ρ) t' ↔ Few t t' := by
  constructor
  · intro h p q p' q' h1 h2
    have := h (ρ⁻¹ p) (ρ⁻¹ q) p' q' (by simpa using h1) (by simpa using h2)
    simpa using this
  · intro h p q p' q' h1 h2
    exact ρ.injective (h _ _ p' q' h1 h2)

lemma Few.symm {t t' : κ → V} (h : Few t t') (ht : Function.Injective t') : Few t' t :=
  fun p q p' q' h1 h2 => ht (by rw [h1, h2, h p' q' p q h1.symm h2.symm])

lemma few_adj {t t' : κ → V} (h : Few t t') (π : Equiv.Perm κ) (G : SimpleGraph V) (p q : κ) :
    (tw t π G).Adj (t' p) (t' q) ↔ G.Adj (t' p) (t' q) := by
  by_cases h1 : In t (t' p) (t' q)
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h1
    have h2 : t' p = t' q := by rw [← ha, ← hb, h a b p q ha hb]
    rw [h2]
    exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  · exact tw_out _ _ h1

lemma clean_few_iff {t t' : κ → V} (h : Few t t') (π : Equiv.Perm κ) :
    Clean μ F (twx t π x) t' ↔ Clean μ F x t' := by
  simp only [Clean, twx, few_adj h]

lemma tw_comm {t t' : κ → V} (h : Few t t') (ht : Function.Injective t)
    (ht' : Function.Injective t') (π π' : Equiv.Perm κ) (G : SimpleGraph V) :
    tw t' π' (tw t π G) = tw t π (tw t' π' G) := by
  refine ext_in t (fun p q => ?_) fun u v h1 => ?_
  · rw [tw_in ht, few_adj (h.symm ht'), few_adj (h.symm ht'), tw_in ht]
  · rw [tw_out π _ h1]
    by_cases h2 : In t' u v
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h2
      rw [tw_in ht', tw_in ht', few_adj h]
    · rw [tw_out _ _ h2, tw_out _ _ h2, tw_out _ _ h1]

end Twist

/-! ### The action on the states -/

section Act

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {F : SimpleGraph V} {d : ι → V → ℕ} {μ : κ → κ} {t : κ → V}

omit [DecidableEq κ] in
open scoped Classical in
lemma deg_split (ht : Function.Injective t) (G : SimpleGraph V) (p : κ) :
    deg G (t p) = (univ.filter fun q => G.Adj (t p) (t q)).card +
      (univ.filter fun w => (¬∃ q, t q = w) ∧ G.Adj (t p) w).card := by
  have h1 : (univ.filter fun q => G.Adj (t p) (t q)).card =
      (univ.filter fun w => (∃ q, t q = w) ∧ G.Adj (t p) w).card := by
    refine card_bij (fun q _ => t q) (fun q hq => ?_) (fun q _ q' _ h => ht h) fun w hw => ?_
    · simp only [mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨⟨q, rfl⟩, hq⟩
    · simp only [mem_filter, mem_univ, true_and] at hw
      obtain ⟨⟨q, rfl⟩, h2⟩ := hw
      exact ⟨q, by simpa using h2, rfl⟩
  rw [h1, ← card_union_of_disjoint, deg]
  · congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  · rw [disjoint_left]
    intro w h2 h3
    exact (mem_filter.1 h3).2.1 (mem_filter.1 h2).2.1

omit [DecidableEq κ] in
open scoped Classical in
lemma deg_tw (ht : Function.Injective t) (π : Equiv.Perm κ) (G : SimpleGraph V) {c : ℕ}
    (hc : ∀ p, (univ.filter fun q => G.Adj (t p) (t q)).card = c) (v : V) :
    deg (tw t π G) v = deg G v := by
  by_cases hv : ∃ p, t p = v
  · obtain ⟨p, rfl⟩ := hv
    rw [deg_split ht, deg_split ht, hc p]
    congr 1
    · rw [← hc (π p)]
      refine card_bij (fun q _ => π q) (fun q hq => ?_) (fun q _ q' _ h => π.injective h)
        fun q hq => ⟨π⁻¹ q, ?_, by simp⟩
      · simpa [tw_in ht] using hq
      · simpa [tw_in ht] using hq
    · congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun h => tw_out _ _ fun h1 => h h1.2
  · rw [deg, deg]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact tw_out _ _ fun h1 => hv h1.1

omit [Fintype ι] [DecidableEq κ] in
/-- A twist of a state at a clean set of points is a state. -/
lemma Clean.isTuple {x : ι → SimpleGraph V} (h : Clean μ F x t) (hx : IsTuple F d x)
    (π : Equiv.Perm κ) : IsTuple F d (twx t π x) := by
  classical
  obtain ⟨ht, hF, i, hi⟩ := h
  refine ⟨fun j v => ?_, fun j l hjl u v => ?_, fun j u v => ?_⟩
  · rw [← hx.1 j v, twx]
    refine deg_tw ht π (x j) (c := if j = i then 1 else 0) (fun p => ?_) v
    split_ifs with hj
    · have h1 : (univ.filter fun q => (x j).Adj (t p) (t q)) = {μ p} := by
        ext q; simp [hi, hj]
      rw [h1, card_singleton]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro q _
      rw [hi]
      exact fun h => hj h.1
  · by_cases h : In t u v
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
      rw [twx, twx, tw_in ht, tw_in ht]
      exact hx.2.1 j l hjl _ _
    · rw [twx, twx, tw_out _ _ h, tw_out _ _ h]
      exact hx.2.1 j l hjl _ _
  · by_cases h : In t u v
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
      exact fun _ => hF p q
    · rw [twx, tw_out _ _ h]
      exact hx.2.2 j _ _

open scoped Classical in
/-- The twist as a map of the state space. -/
noncomputable def act (t : κ → V) (π : Equiv.Perm κ) (x : Tuple F d) : Tuple F d :=
  if h : IsTuple F d (twx t π x.1) then ⟨_, h⟩ else x

omit [Fintype ι] [DecidableEq κ] in
lemma act_val {x : Tuple F d} (h : Clean μ F x.1 t) (π : Equiv.Perm κ) :
    (act t π x).1 = twx t π x.1 := by rw [act, dite_eq_left (h.isTuple x.2 π)]

omit [Fintype ι] [DecidableEq κ] in
lemma Clean.act {x : Tuple F d} (h : Clean μ F x.1 t) (π : Equiv.Perm κ) :
    Clean μ F (act t π x).1 (t ∘ ⇑π⁻¹) := by rw [act_val h]; exact h.twist π

omit [Fintype ι] [DecidableEq κ] in
lemma act_act {x : Tuple F d} (h : Clean μ F x.1 t) (π σ : Equiv.Perm κ) :
    Gap.act (t ∘ ⇑π⁻¹) σ (Gap.act t π x) = Gap.act t (σ * π) x := by
  refine Subtype.ext ?_
  rw [act_val (h.act π), act_val h, act_val h]
  exact funext fun j => tw_tw h.1 π σ _

omit [Fintype ι] [DecidableEq κ] in
lemma act_same {x : Tuple F d} (h : Clean μ F x.1 t) {π π' : Equiv.Perm κ} (hs : Same μ π π') :
    Gap.act t π x = Gap.act t π' x := by
  refine Subtype.ext ?_
  rw [act_val h, act_val h, twx_same h hs]

omit [Fintype ι] [DecidableEq κ] in
lemma act_one {x : Tuple F d} (h : Clean μ F x.1 t) : Gap.act t 1 x = x := by
  refine Subtype.ext ?_
  rw [act_val h]
  exact funext fun j => tw_one h.1 _

omit [Fintype ι] [DecidableEq κ] in
lemma act_comp {x : Tuple F d} (h : Clean μ F x.1 t) {ρ : Equiv.Perm κ}
    (hρ : ∀ p, ρ (μ p) = μ (ρ p)) (σ : Equiv.Perm κ) :
    Gap.act (t ∘ ρ) σ x = Gap.act t (ρ * σ * ρ⁻¹) x := by
  refine Subtype.ext ?_
  rw [act_val (h.comp hρ), act_val h]
  exact funext fun j => tw_comp h.1 ρ σ _

open scoped Classical in
/-- **Change of variables.** The map `(x, t) ↦ (act t π x, t ∘ π⁻¹)` permutes the clean pairs. -/
lemma sum_twist (μ : κ → κ) (π : Equiv.Perm κ) (g : Tuple F d → (κ → V) → ℝ) :
    (∑ x : Tuple F d, ∑ t : κ → V, if Clean μ F x.1 t then g (Gap.act t π x) (t ∘ ⇑π⁻¹) else 0) =
      ∑ x : Tuple F d, ∑ t : κ → V, if Clean μ F x.1 t then g x t else 0 := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← sum_filter, ← sum_filter]
  have key : ∀ (π : Equiv.Perm κ) (y : Tuple F d × (κ → V)), Clean μ F y.1.1 y.2 →
      (Gap.act (y.2 ∘ ⇑π⁻¹) π⁻¹ (Gap.act y.2 π y.1), (y.2 ∘ ⇑π⁻¹) ∘ ⇑(π⁻¹)⁻¹) = y := by
    intro π y h
    refine Prod.ext ?_ ?_
    · change Gap.act (y.2 ∘ ⇑π⁻¹) π⁻¹ (Gap.act y.2 π y.1) = y.1
      rw [act_act h, inv_mul_cancel, act_one h]
    · funext p; simp
  refine sum_nbij' (fun y => (Gap.act y.2 π y.1, y.2 ∘ ⇑π⁻¹))
    (fun y => (Gap.act y.2 π⁻¹ y.1, y.2 ∘ ⇑(π⁻¹)⁻¹)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.act π
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.act π⁻¹
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact key π y hy
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    have := key π⁻¹ y hy
    simpa only [inv_inv] using this
  · intro y hy; rfl

end Act

/-! ### The six neighbours in the fibre of `K₆` -/

namespace K6

/-- `ρ_j` maps the edges of the matching `mate j` to `01`, `23`, `45`. -/
def rhoF : Fin 15 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 5, 3], ![0, 2, 1, 3, 4, 5],
    ![0, 2, 1, 4, 3, 5], ![0, 2, 1, 4, 5, 3], ![0, 2, 3, 1, 4, 5], ![0, 2, 4, 1, 3, 5],
    ![0, 2, 4, 1, 5, 3], ![0, 2, 3, 4, 1, 5], ![0, 2, 4, 3, 1, 5], ![0, 2, 4, 5, 1, 3],
    ![0, 2, 3, 4, 5, 1], ![0, 2, 4, 3, 5, 1], ![0, 2, 4, 5, 3, 1]]

/-- The inverse of `ρ_j`. -/
def rhoG : Fin 15 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 5, 3, 4], ![0, 2, 1, 3, 4, 5],
    ![0, 2, 1, 4, 3, 5], ![0, 2, 1, 5, 3, 4], ![0, 3, 1, 2, 4, 5], ![0, 3, 1, 4, 2, 5],
    ![0, 3, 1, 5, 2, 4], ![0, 4, 1, 2, 3, 5], ![0, 4, 1, 3, 2, 5], ![0, 4, 1, 5, 2, 3],
    ![0, 5, 1, 2, 3, 4], ![0, 5, 1, 3, 2, 4], ![0, 5, 1, 4, 2, 3]]

/-- The `k`-th of the six neighbours of the matching `j`. -/
def nb : Fin 6 → Fin 15 → Fin 15 :=
  ![![3, 4, 5, 0, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 0],
    ![6, 9, 12, 6, 9, 12, 3, 10, 13, 4, 7, 14, 5, 8, 11],
    ![11, 8, 7, 10, 7, 8, 9, 4, 5, 6, 3, 5, 6, 3, 4],
    ![14, 13, 10, 13, 14, 11, 12, 14, 11, 12, 13, 8, 9, 10, 7],
    ![1, 0, 0, 4, 3, 3, 7, 6, 6, 10, 9, 9, 13, 12, 12],
    ![2, 2, 1, 5, 5, 4, 8, 8, 7, 11, 11, 10, 14, 14, 13]]

lemma rho_left : ∀ j, Function.LeftInverse (rhoG j) (rhoF j) := by decide +kernel
lemma rho_right : ∀ j, Function.RightInverse (rhoG j) (rhoF j) := by decide +kernel

/-- `ρ_j` as a permutation. -/
def rho (j : Fin 15) : Equiv.Perm (Fin 6) := ⟨rhoF j, rhoG j, rho_left j, rho_right j⟩

/-- The six switchings of the matching `01, 23, 45`. -/
def sw6 : Fin 6 → Equiv.Perm (Fin 6) := ![Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 1 4,
  Equiv.swap 1 5, Equiv.swap 3 4, Equiv.swap 3 5]

lemma same_nb : ∀ k j, Same (mate 0) (sw6 k * rho j) (rho (nb k j)) := by decide +kernel

/-- The `l`-th edge of the matching `mate j`. -/
def ed (l : Fin 3) (j : Fin 15) : Edge :=
  let a := rhoG j (![4, 2, 0] l)
  let b := rhoG j (![5, 3, 1] l)
  if h : a < b then ⟨(a, b), h⟩ else ⟨(0, 1), by decide⟩

lemma ed_filter : ∀ j, univ.filter (Has j) = {ed 0 j, ed 1 j, ed 2 j} := by decide +kernel

lemma ed_ne : ∀ j, ed 0 j ≠ ed 1 j ∧ ed 0 j ≠ ed 2 j ∧ ed 1 j ≠ ed 2 j := by decide +kernel

lemma ed_nb : ∀ j, ∀ l : Fin 3, Has j (ed l j) ∧
    (univ.filter fun m => SwitchAdj j m ∧ Has m (ed l j)) =
      {nb (![0, 2, 4] l) j, nb (![1, 3, 5] l) j} ∧
    nb (![0, 2, 4] l) j ≠ nb (![1, 3, 5] l) j := by decide +kernel

lemma nb_filter : ∀ j, univ.filter (SwitchAdj j) = univ.image fun k => nb k j := by decide +kernel

lemma nb_inj : ∀ j k k', nb k j = nb k' j → k = k' := by decide +kernel

lemma partialE_ed (g : Fin 15 → ℝ) (j : Fin 15) (l : Fin 3) : partialE (ed l j) g j =
    (g j - g (nb (![0, 2, 4] l) j)) + (g j - g (nb (![1, 3, 5] l) j)) := by
  obtain ⟨h1, h2, h3⟩ := ed_nb j l
  rw [partialE, ite_eq_left h1, ← sum_filter, h2, sum_pair h3]

lemma sum_partialE_ed (g : Fin 15 → ℝ) (j : Fin 15) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ e, f (partialE e g j) =
      f (partialE (ed 0 j) g j) + f (partialE (ed 1 j) g j) + f (partialE (ed 2 j) g j) := by
  obtain ⟨h1, h2, h3⟩ := ed_ne j
  have h4 : ∑ e, f (partialE e g j) = ∑ e ∈ univ.filter (Has j), f (partialE e g j) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rfl
    · rw [partialE_eq_zero h, hf]
  rw [h4, ed_filter, sum_insert (by simp [h1, h2]), sum_pair h3, add_assoc]

/-- **The fibre inequality** in terms of the six neighbours. -/
lemma fibre (g : Fin 15 → ℝ) :
    ∑ j, ∑ k, (g j - g (nb k j)) ^ 2 ≤
      ∑ j, 2 * (((g j - g (nb 0 j)) + (g j - g (nb 1 j))) * ((g j - g (nb 2 j)) + (g j - g (nb 3 j))) +
        ((g j - g (nb 0 j)) + (g j - g (nb 1 j))) * ((g j - g (nb 4 j)) + (g j - g (nb 5 j))) +
        ((g j - g (nb 2 j)) + (g j - g (nb 3 j))) * ((g j - g (nb 4 j)) + (g j - g (nb 5 j)))) := by
  have h1 : 2 * fibreEnergy g = ∑ j, ∑ k, (g j - g (nb k j)) ^ 2 := by
    rw [fibreEnergy, mul_div_cancel₀ _ two_ne_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, nb_filter, sum_image fun k _ k' _ h => nb_inj j k k' h]
  rw [← h1]
  refine (cross_terms g).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  have h2 : ∑ e, ∑ e' ∈ univ.erase e, partialE e g j * partialE e' g j =
      (∑ e, partialE e g j) ^ 2 - ∑ e, partialE e g j ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← add_sum_erase _ _ (mem_univ e)]
    ring
  rw [h2, sum_partialE_ed g j (fun a => a) rfl, sum_partialE_ed g j (fun a => a ^ 2) (by norm_num),
    partialE_ed, partialE_ed, partialE_ed]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end K6

/-! ### Sums over pairs of edges -/

section Sums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A sum over ordered pairs is twice the sum over unordered pairs. -/
lemma sum_pairs {f : Sym2 V → ℝ} (hf : ∀ a, f s(a, a) = 0) :
    ∑ a, ∑ b, f s(a, b) = 2 * ∑ e, f e := by
  have h1 : ∑ a, ∑ b, f s(a, b) = ∑ p : V × V, f s(p.1, p.2) :=
    (Fintype.sum_prod_type (f := fun p : V × V => f s(p.1, p.2))).symm
  rw [h1, ← sum_fiberwise (s := univ) (g := fun p : V × V => s(p.1, p.2)), mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h2 : ∀ p ∈ univ.filter (fun p : V × V => s(p.1, p.2) = e), f s(p.1, p.2) = f e :=
    fun p hp => by rw [(mem_filter.1 hp).2]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
  induction e with
  | _ a b =>
    by_cases hab : a = b
    · subst hab; rw [hf]; ring
    · have h3 : univ.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp
      rw [h3, card_pair (by simp [hab])]
      norm_num

omit [DecidableEq V] in
lemma sum_fin4 (h : (Fin 4 → V) → ℝ) : ∑ t, h t = ∑ a, ∑ b, ∑ c, ∑ e, h ![a, b, c, e] := by
  let φ : (Fin 4 → V) ≃ V × V × V × V :=
    ⟨fun t => (t 0, t 1, t 2, t 3), fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
      fun t => by funext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← φ.symm.sum_comp h]
  simp only [Fintype.sum_prod_type]
  rfl

omit [DecidableEq V] in
lemma sum_fin6 (h : (Fin 6 → V) → ℝ) :
    ∑ t, h t = ∑ a, ∑ b, ∑ c, ∑ e, ∑ u, ∑ v, h ![a, b, c, e, u, v] := by
  let φ : (Fin 6 → V) ≃ V × V × V × V × V × V :=
    ⟨fun t => (t 0, t 1, t 2, t 3, t 4, t 5),
      fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2],
      fun t => by funext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← φ.symm.sum_comp h]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sum_four {H : Sym2 V → Sym2 V → ℝ} (h1 : ∀ a f, H s(a, a) f = 0) (h2 : ∀ e a, H e s(a, a) = 0) :
    ∑ t : Fin 4 → V, H s(t 0, t 1) s(t 2, t 3) = 4 * ∑ e, ∑ f, H e f := by
  rw [sum_fin4]
  have h3 : ∀ a b, ∑ c, ∑ e, H s(a, b) s(c, e) = 2 * ∑ f, H s(a, b) f := fun a b => sum_pairs (h2 _)
  change ∑ a, ∑ b, ∑ c, ∑ e, H s(a, b) s(c, e) = _
  simp only [h3]
  rw [sum_pairs (f := fun e => 2 * ∑ f, H e f) (fun a => by simp [h1]), ← mul_sum]
  ring

lemma sum_six {H : Sym2 V → Sym2 V → Sym2 V → ℝ} (h1 : ∀ a f g, H s(a, a) f g = 0)
    (h2 : ∀ e a g, H e s(a, a) g = 0) (h3 : ∀ e f a, H e f s(a, a) = 0) :
    ∑ t : Fin 6 → V, H s(t 0, t 1) s(t 2, t 3) s(t 4, t 5) = 8 * ∑ e, ∑ f, ∑ g, H e f g := by
  rw [sum_fin6]
  have h4 : ∀ a b c e, ∑ u, ∑ v, H s(a, b) s(c, e) s(u, v) = 2 * ∑ g, H s(a, b) s(c, e) g :=
    fun a b c e => sum_pairs (h3 _ _)
  have h5 : ∀ a b, ∑ c, ∑ e, 2 * ∑ g, H s(a, b) s(c, e) g = 2 * ∑ f, 2 * ∑ g, H s(a, b) f g :=
    fun a b => sum_pairs (f := fun f => 2 * ∑ g, H s(a, b) f g) fun a => by simp [h2]
  change ∑ a, ∑ b, ∑ c, ∑ e, ∑ u, ∑ v, H s(a, b) s(c, e) s(u, v) = _
  simp only [h4, h5]
  rw [sum_pairs (f := fun e => 2 * ∑ f, 2 * ∑ g, H e f g) (fun a => by simp [h1])]
  simp only [← mul_sum]
  ring

/-- **Expansion of the square.** The products are grouped by the number of common edges. -/
lemma square_split {E : Type*} [Fintype E] [DecidableEq E] {p : E → E → ℝ}
    (h0 : ∀ e, p e e = 0) (hs : ∀ e f, p e f = p f e) :
    (∑ e, ∑ f, p e f) ^ 2 = 2 * ∑ e, ∑ f, p e f ^ 2 +
      4 * (∑ e, ∑ f, ∑ g, if f ≠ g then p e f * p e g else 0) +
      ∑ e, ∑ f, ∑ g, ∑ h, if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then p e f * p g h else 0 := by
  have h1 : ∀ e f g h, p e f * p g h =
      (if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then p e f * p g h else 0) +
      (if e = g then (if f = h then p e f * p e f else 0) else 0) +
      (if e = h then (if f = g then p e f * p e f else 0) else 0) +
      (if e = g then (if f ≠ h then p e f * p e h else 0) else 0) +
      (if e = h then (if f ≠ g then p e f * p e g else 0) else 0) +
      (if f = g then (if e ≠ h then p f e * p f h else 0) else 0) +
      (if f = h then (if e ≠ g then p f e * p f g else 0) else 0) := by
    intro e f g h
    by_cases hef : e = f
    · subst hef
      simp only [h0, zero_mul, ite_self, add_zero]
    by_cases hgh : g = h
    · subst hgh
      by_cases h2 : e = g <;> by_cases h3 : f = g <;> simp_all
    by_cases h2 : e = g
    · subst h2
      by_cases h3 : f = h
      · subst h3; simp [hef, Ne.symm hef]
      · simp [h3, hgh, Ne.symm hef]
    by_cases h3 : e = h
    · subst h3
      by_cases h4 : f = g
      · subst h4; simp [hef, Ne.symm hef, hs f e]
      · simp [h2, h4, Ne.symm hef, hs g e]
    by_cases h4 : f = g
    · subst h4; simp [h3, hef, hgh, hs e f]
    by_cases h5 : f = h
    · subst h5; simp [h2, h3, h4, hs e f, hs g f]
    · simp [h2, h3, h4, h5]
  have h2 : (∑ e, ∑ f, p e f) ^ 2 = ∑ e, ∑ f, ∑ g, ∑ h, p e f * p g h := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [sum_mul_sum]
    exact sum_comm
  rw [h2, sum_congr rfl fun e _ => sum_congr rfl fun f _ => sum_congr rfl fun g _ =>
    sum_congr rfl fun h _ => h1 e f g h]
  simp only [sum_add_distrib]
  have a1 : ∑ e, ∑ f, ∑ g, ∑ h, (if e = g then (if f = h then p e f * p e f else 0) else 0) =
      ∑ e, ∑ f, p e f ^ 2 := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [sum_comm]; simp [sq]
  have a2 : ∑ e, ∑ f, ∑ g, ∑ h, (if e = h then (if f = g then p e f * p e f else 0) else 0) =
      ∑ e, ∑ f, p e f ^ 2 := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    simp [sq]
  have a3 : ∑ e, ∑ f, ∑ g, ∑ h, (if e = g then (if f ≠ h then p e f * p e h else 0) else 0) =
      ∑ e, ∑ f, ∑ g, if f ≠ g then p e f * p e g else 0 := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun h _ => by rw [sum_ite_eq, ite_eq_left (mem_univ e)]
  have a4 : ∑ e, ∑ f, ∑ g, ∑ h, (if e = h then (if f ≠ g then p e f * p e g else 0) else 0) =
      ∑ e, ∑ f, ∑ g, if f ≠ g then p e f * p e g else 0 := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ e)]
  have a5 : ∑ e, ∑ f, ∑ g, ∑ h, (if f = g then (if e ≠ h then p f e * p f h else 0) else 0) =
      ∑ e, ∑ f, ∑ g, if f ≠ g then p e f * p e g else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun h _ => by rw [sum_ite_eq, ite_eq_left (mem_univ f)]
  have a6 : ∑ e, ∑ f, ∑ g, ∑ h, (if f = h then (if e ≠ g then p f e * p f g else 0) else 0) =
      ∑ e, ∑ f, ∑ g, if f ≠ g then p e f * p e g else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ f)]
  rw [a1, a2, a3, a4, a5, a6]
  ring

end Sums

/-! ### The switchings as twists -/

section Moves

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ}

open scoped Classical

/-- The matching `01, 23`. -/
def mu4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]
/-- The matching `02, 13`. -/
def nu4 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
/-- The permutation that leads from `01, 23` to `02, 13`. -/
def s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
/-- The permutation that leads from `01, 23` to `03, 12`. -/
def s13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3

/-- The pair of edges `t₀t₁, t₂t₃` can be switched. -/
abbrev C4 (x : Tuple F d) (t : Fin 4 → V) : Prop := Clean mu4 F x.1 t
/-- The triple of edges `t₀t₁, t₂t₃, t₄t₅` is clean. -/
abbrev C6 (x : Tuple F d) (t : Fin 6 → V) : Prop := Clean (K6.mate 0) F x.1 t

omit [Fintype V] [Fintype ι] in
lemma update_eq {x : ι → SimpleGraph V} {t : Fin 4 → V} (ht : Function.Injective t) {i : ι}
    (hi : ∀ j p q, (x j).Adj (t p) (t q) ↔ j = i ∧ q = mu4 p) :
    Function.update x i (repl (x i) (t 0) (t 1) (t 2) (t 3)) = twx t s12 x := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, twx]
    refine ext_in t (fun p q => ?_) fun u v h => ?_
    · have hs : ∀ a b, s(t p, t q) = s(t a, t b) ↔ s(p, q) = s(a, b) := by
        intro a b; simp only [Sym2.eq_iff, ht.eq_iff]
      rw [tw_in ht, hi]
      change ((x j).Adj (t p) (t q) ∧ s(t p, t q) ≠ s(t 0, t 1) ∧ s(t p, t q) ≠ s(t 2, t 3)) ∨
        (t p ≠ t q ∧ (s(t p, t q) = s(t 0, t 2) ∨ s(t p, t q) = s(t 1, t 3))) ↔ _
      rw [hi, ne_eq, ne_eq, hs, hs, hs, hs, ht.ne_iff]
      have key : ∀ p q : Fin 4, (q = mu4 p ∧ ¬s(p, q) = s(0, 1) ∧ ¬s(p, q) = s(2, 3)) ∨
          (p ≠ q ∧ (s(p, q) = s(0, 2) ∨ s(p, q) = s(1, 3))) ↔ s12 q = mu4 (s12 p) := by decide
      simpa only [true_and] using key p q
    · have hs : ∀ a b, s(u, v) ≠ s(t a, t b) := by
        intro a b h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact h ⟨⟨_, h2.symm⟩, ⟨_, h3.symm⟩⟩
        · exact h ⟨⟨_, h2.symm⟩, ⟨_, h3.symm⟩⟩
      rw [tw_out _ _ h]
      change ((x j).Adj u v ∧ s(u, v) ≠ s(t 0, t 1) ∧ s(u, v) ≠ s(t 2, t 3)) ∨
        (u ≠ v ∧ (s(u, v) = s(t 0, t 2) ∨ s(u, v) = s(t 1, t 3))) ↔ _
      simp [hs]
  · rw [Function.update_of_ne hj, twx]
    refine ext_in t (fun p q => ?_) fun u v h => (tw_out _ _ h).symm
    rw [tw_in ht, hi, hi]
    simp [hj]

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma not_uni {x : ι → SimpleGraph V} {u v : V} :
    ¬(uni F x).Adj u v ↔ ¬F.Adj u v ∧ ∀ j, ¬(x j).Adj u v := by
  change ¬(F.Adj u v ∨ ∃ j, (x j).Adj u v) ↔ _
  rw [not_or, not_exists]

omit [Fintype ι] [DecidableEq V] [DecidableEq ι] in
lemma IsTuple.color {x : ι → SimpleGraph V} (hx : IsTuple F d x) {i : ι} {u v : V}
    (h : (x i).Adj u v) (j : ι) : (x j).Adj u v ↔ j = i :=
  ⟨fun h1 => by_contra fun h2 => hx.2.1 j i h2 u v h1 h, fun h1 => h1 ▸ h⟩

omit [Fintype ι] in
/-- The switchings of the paper are the twists of the clean pairs of edges. -/
lemma isSwitch_iff (x y : Tuple F d) :
    IsSwitch F x.1 y.1 ↔ ∃ t, C4 x t ∧ act t s12 x = y := by
  constructor
  · rintro ⟨i, a, b, c, e, h, hy⟩
    have hab := h.ab.ne
    have hce := h.cd.ne
    have ab := x.2.color h.ab
    have ba := x.2.color h.ab.symm
    have ce := x.2.color h.cd
    have ec := x.2.color h.cd.symm
    have ac := not_uni.1 h.ac
    have ae := not_uni.1 h.ad
    have bc := not_uni.1 h.bc
    have be := not_uni.1 h.bd
    have ca := not_uni.1 fun h1 => h.ac h1.symm
    have ea := not_uni.1 fun h1 => h.ad h1.symm
    have cb := not_uni.1 fun h1 => h.bc h1.symm
    have eb := not_uni.1 fun h1 => h.bd h1.symm
    have h1 : Function.Injective ![a, b, c, e] := by
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp [hab, hab.symm, hce, hce.symm, h.hac, h.hac.symm, h.had, h.had.symm, h.hbc, h.hbc.symm,
          h.hbd, h.hbd.symm]
    have h2 : ∀ j p q, (x.1 j).Adj (![a, b, c, e] p) (![a, b, c, e] q) ↔ j = i ∧ q = mu4 p := by
      intro j p q
      fin_cases p <;> fin_cases q <;>
        simp [mu4, ab, ba, ce, ec, ac.2, ae.2, bc.2, be.2, ca.2, ea.2, cb.2, eb.2]
    have h3 : C4 x ![a, b, c, e] := by
      refine ⟨h1, fun p q => ?_, i, h2⟩
      have f1 := x.2.2.2 i a b h.ab
      have f2 := x.2.2.2 i c e h.cd
      fin_cases p <;> fin_cases q <;>
        simp [f1, f2, F.adj_comm b a, F.adj_comm e c, ac.1, ae.1, bc.1, be.1, ca.1, ea.1, cb.1, eb.1]
    refine ⟨_, h3, Subtype.ext ?_⟩
    rw [act_val h3, hy, ← update_eq h1 h2]
    rfl
  · rintro ⟨t, h, rfl⟩
    have h0 := h
    obtain ⟨ht, hF, i, hi⟩ := h
    have hn : ∀ p q, q ≠ mu4 p → ¬(uni F x.1).Adj (t p) (t q) := fun p q hpq =>
      not_uni.2 ⟨hF p q, fun j h1 => hpq ((hi j p q).1 h1).2⟩
    refine ⟨i, t 0, t 1, t 2, t 3, ⟨(hi i 0 1).2 ⟨rfl, rfl⟩, (hi i 2 3).2 ⟨rfl, rfl⟩,
      ht.ne (by decide), ht.ne (by decide), ht.ne (by decide), ht.ne (by decide),
      hn _ _ (by decide), hn _ _ (by decide), hn _ _ (by decide), hn _ _ (by decide)⟩, ?_⟩
    rw [act_val h0, update_eq ht hi]

omit [Fintype ι] [DecidableEq ι] in
lemma removed_iff {x : Tuple F d} {t : Fin 4 → V} (h : C4 x t) {u v : V} :
    (∃ j, (x.1 j).Adj u v ∧ ¬((act t s12 x).1 j).Adj u v) ↔ ∃ p, u = t p ∧ v = t (mu4 p) := by
  rw [act_val h]
  obtain ⟨ht, hF, i, hi⟩ := h
  constructor
  · rintro ⟨j, h1, h2⟩
    by_cases h3 : In t u v
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h3
      exact ⟨p, rfl, by rw [((hi _ _ _).1 h1).2]⟩
    · exact absurd ((tw_out _ _ h3).2 h1) h2
  · rintro ⟨p, rfl, rfl⟩
    refine ⟨i, (hi _ _ _).2 ⟨rfl, rfl⟩, ?_⟩
    rw [twx, tw_in ht, hi]
    have key : ∀ p, ¬s12 (mu4 p) = mu4 (s12 p) := by decide
    exact fun h1 => key p h1.2

omit [Fintype ι] [DecidableEq ι] in
lemma added_iff {x : Tuple F d} {t : Fin 4 → V} (h : C4 x t) {u v : V} :
    (∃ j, ¬(x.1 j).Adj u v ∧ ((act t s12 x).1 j).Adj u v) ↔ ∃ p, u = t p ∧ v = t (nu4 p) := by
  rw [act_val h]
  obtain ⟨ht, hF, i, hi⟩ := h
  constructor
  · rintro ⟨j, h1, h2⟩
    by_cases h3 : In t u v
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h3
      rw [twx, tw_in ht, hi] at h2
      have h4 : ∀ p q, s12 q = mu4 (s12 p) → q = nu4 p := by decide
      exact ⟨p, rfl, by rw [h4 p q h2.2]⟩
    · exact absurd ((tw_out _ _ h3).1 h2) h1
  · rintro ⟨p, rfl, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · rw [hi]
      have key : ∀ p, ¬nu4 p = mu4 p := by decide
      exact fun h1 => key p h1.2
    · rw [twx, tw_in ht, hi]
      have key : ∀ p, s12 (nu4 p) = mu4 (s12 p) := by decide
      exact ⟨rfl, key p⟩

/-- The four labellings of one switching. -/
def klein : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

lemma card_klein : klein.card = 4 := by decide +kernel

lemma klein_mu : ∀ ρ ∈ klein, (∀ p, ρ (mu4 p) = mu4 (ρ p)) ∧ Same mu4 (ρ * s12 * ρ⁻¹) s12 := by
  decide +kernel

lemma mem_klein : ∀ f : Fin 4 → Fin 4, (∀ p, f (mu4 p) = mu4 (f p)) → (∀ p, f (nu4 p) = nu4 (f p)) →
    ∃ ρ ∈ klein, ∀ p, f p = ρ p := by decide +kernel

/-- Every switching has exactly four labellings. -/
lemma card_labels {x : Tuple F d} {t₀ : Fin 4 → V} (h₀ : C4 x t₀) :
    (univ.filter fun t => C4 x t ∧ act t s12 x = act t₀ s12 x).card = 4 := by
  have h1 : (univ.filter fun t => C4 x t ∧ act t s12 x = act t₀ s12 x) =
      klein.image fun ρ : Equiv.Perm (Fin 4) => t₀ ∘ ⇑ρ := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h, he⟩
      have a1 : ∀ p, ∃ p', t p = t₀ p' ∧ t (mu4 p) = t₀ (mu4 p') := fun p =>
        (removed_iff h₀).1 (he ▸ (removed_iff h).2 ⟨p, rfl, rfl⟩)
      have a2 : ∀ p, ∃ p', t p = t₀ p' ∧ t (nu4 p) = t₀ (nu4 p') := fun p =>
        (added_iff h₀).1 (he ▸ (added_iff h).2 ⟨p, rfl, rfl⟩)
      choose f f1 f2 using a1
      choose g g1 g2 using a2
      have hfg : ∀ p, g p = f p := fun p => h₀.1 ((g1 p).symm.trans (f1 p))
      obtain ⟨ρ, hρ, hf⟩ := mem_klein f
        (fun p => h₀.1 ((f1 (mu4 p)).symm.trans (f2 p)))
        (fun p => h₀.1 ((f1 (nu4 p)).symm.trans ((g2 p).trans (by rw [hfg]))))
      exact ⟨ρ, hρ, funext fun p => by rw [Function.comp_apply, ← hf, f1]⟩
    · rintro ⟨ρ, hρ, rfl⟩
      obtain ⟨h2, h3⟩ := klein_mu ρ hρ
      exact ⟨h₀.comp h2, by rw [act_comp h₀ h2, act_same h₀ h3]⟩
  rw [h1, card_image_of_injective _ fun ρ ρ' h => ?_, card_klein]
  exact Equiv.ext fun p => h₀.1 (congrFun h p)

/-- A sum over the switchings of `x` is a quarter of the sum over the labelled ones. -/
lemma sum_rate (x : Tuple F d) (g : Tuple F d → ℝ) : ∑ y, switchRate F d x y * g y =
    (∑ t : Fin 4 → V, if C4 x t then g (act t s12 x) else 0) / 4 := by
  have h1 : ∀ t : Fin 4 → V, (if C4 x t then g (act t s12 x) else 0) =
      ∑ y, if C4 x t ∧ act t s12 x = y then g y else 0 := by
    intro t
    by_cases h : C4 x t <;> simp [h]
  rw [sum_congr rfl fun t _ => h1 t, sum_comm, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, switchRate]
  by_cases h : IsSwitch F x.1 y.1
  · obtain ⟨t₀, h2, rfl⟩ := (isSwitch_iff x y).1 h
    rw [ite_eq_left h, card_labels h2, one_mul]
    norm_num
  · rw [ite_eq_right h]
    have h2 : (univ.filter fun t => C4 x t ∧ act t s12 x = y) = ∅ :=
      filter_eq_empty_iff.2 fun t _ h3 => h ((isSwitch_iff x y).2 ⟨t, h3⟩)
    rw [h2]; simp

/-- The rates are symmetric. -/
lemma isRates_switchRate : IsRates (switchRate F d) := by
  have h1 : ∀ x y : Tuple F d, IsSwitch F x.1 y.1 → IsSwitch F y.1 x.1 := by
    intro x y h
    obtain ⟨t, h2, rfl⟩ := (isSwitch_iff x y).1 h
    refine (isSwitch_iff _ _).2 ⟨t ∘ ⇑s12⁻¹, h2.act s12, ?_⟩
    rw [act_act h2, show s12 * s12 = 1 from by decide, act_one h2]
  intro x y
  refine ⟨by rw [switchRate]; split_ifs <;> norm_num, ?_⟩
  rw [switchRate, switchRate]
  simp only [show IsSwitch F x.1 y.1 ↔ IsSwitch F y.1 x.1 from ⟨h1 x y, h1 y x⟩]

variable (ψ : Tuple F d → ℝ)

/-- The difference of `ψ` along one labelled switching. -/
noncomputable def d4 (x : Tuple F d) (t : Fin 4 → V) : ℝ :=
  if C4 x t then ψ x - ψ (act t s12 x) else 0

/-- `∂_Π ψ`: the sum of the two differences for the pair `Π = {t₀t₁, t₂t₃}`. -/
noncomputable def dl (x : Tuple F d) (t : Fin 4 → V) : ℝ :=
  if C4 x t then (ψ x - ψ (act t s12 x)) + (ψ x - ψ (act t s13 x)) else 0

/-- The sum of the squares of the two differences. -/
noncomputable def ep (x : Tuple F d) (t : Fin 4 → V) : ℝ :=
  if C4 x t then (ψ x - ψ (act t s12 x)) ^ 2 + (ψ x - ψ (act t s13 x)) ^ 2 else 0

lemma gen_eq (x : Tuple F d) : gen (switchRate F d) ψ x = (∑ t, d4 ψ x t) / 4 :=
  sum_rate x fun y => ψ x - ψ y

lemma energy_eq_sum : energy (switchRate F d) ψ = (∑ x, ∑ t, d4 ψ x t ^ 2) / 8 := by
  rw [energy, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_div, sum_rate x fun y => (ψ x - ψ y) ^ 2]
  have h1 : ∀ t, d4 ψ x t ^ 2 = if C4 x t then (ψ x - ψ (act t s12 x)) ^ 2 else 0 := by
    intro t; rw [d4]; split_ifs <;> simp
  rw [sum_congr rfl fun t _ => h1 t]
  ring

omit [DecidableEq V] in
lemma sum_comp_perm {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Equiv.Perm κ)
    (f : (κ → V) → ℝ) : ∑ t, f (t ∘ ⇑ρ) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl V)) _ _ fun _ => rfl

variable {ψ} {x : Tuple F d}

/-- The relabellings of a pair of edges. -/
def Sym4 (ρ : Equiv.Perm (Fin 4)) : Prop := (∀ p, ρ (mu4 p) = mu4 (ρ p)) ∧
  ((Same mu4 (ρ * s12 * ρ⁻¹) s12 ∧ Same mu4 (ρ * s13 * ρ⁻¹) s13) ∨
    (Same mu4 (ρ * s12 * ρ⁻¹) s13 ∧ Same mu4 (ρ * s13 * ρ⁻¹) s12))

instance (ρ : Equiv.Perm (Fin 4)) : Decidable (Sym4 ρ) :=
  inferInstanceAs (Decidable ((∀ p, ρ (mu4 p) = mu4 (ρ p)) ∧
  ((Same mu4 (ρ * s12 * ρ⁻¹) s12 ∧ Same mu4 (ρ * s13 * ρ⁻¹) s13) ∨
    (Same mu4 (ρ * s12 * ρ⁻¹) s13 ∧ Same mu4 (ρ * s13 * ρ⁻¹) s12))))

omit [Fintype ι] [DecidableEq ι] in
lemma dl_comp {ρ : Equiv.Perm (Fin 4)} (hρ : Sym4 ρ) (t : Fin 4 → V) :
    dl ψ x (t ∘ ⇑ρ) = dl ψ x t ∧ ep ψ x (t ∘ ⇑ρ) = ep ψ x t := by
  by_cases h : C4 x t
  · have h1 := h.comp hρ.1
    simp only [dl, ep, C4, ite_eq_left h, ite_eq_left h1, act_comp h hρ.1]
    rcases hρ.2 with h2 | h2
    · rw [act_same h h2.1, act_same h h2.2]; exact ⟨rfl, rfl⟩
    · rw [act_same h h2.1, act_same h h2.2]; constructor <;> ring
  · have h1 : ¬C4 x (t ∘ ⇑ρ) := fun h2 => h ((clean_comp_iff hρ.1).1 h2)
    simp only [dl, ep, ite_eq_right h, ite_eq_right h1, and_self]

omit [Fintype ι] [DecidableEq ι] in
lemma dl_eq (t : Fin 4 → V) : dl ψ x t = d4 ψ x t + d4 ψ x (t ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ∧
    ep ψ x t = d4 ψ x t ^ 2 + d4 ψ x (t ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 2 := by
  have h0 : ∀ p, (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) (mu4 p) = mu4 ((Equiv.swap 2 3 : _) p) := by
    decide
  by_cases h : C4 x t
  · have h1 := h.comp h0
    have h2 : Same mu4 (Equiv.swap 2 3 * s12 * (Equiv.swap 2 3)⁻¹) s13 := by decide
    simp only [dl, ep, d4, C4, ite_eq_left h, ite_eq_left h1, act_comp h h0, act_same h h2, and_self]
  · have h1 : ¬C4 x (t ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := fun h2 =>
      h ((clean_comp_iff h0).1 h2)
    simp only [dl, ep, d4, ite_eq_right h, ite_eq_right h1]
    norm_num

lemma sum_dl : ∑ t, dl ψ x t = 2 * ∑ t, d4 ψ x t := by
  rw [sum_congr rfl fun t _ => (dl_eq t).1, sum_add_distrib, sum_comp_perm _ fun t => d4 ψ x t]
  ring

lemma sum_ep : ∑ t, ep ψ x t = 2 * ∑ t, d4 ψ x t ^ 2 := by
  rw [sum_congr rfl fun t _ => (dl_eq t).2, sum_add_distrib,
    sum_comp_perm _ fun t => d4 ψ x t ^ 2]
  ring

/-- **Diagonal terms.** The three matchings on four points form a triangle. -/
lemma sum_dl_sq (ψ : Tuple F d → ℝ) :
    ∑ x, ∑ t, dl ψ x t ^ 2 = 3 / 2 * ∑ x, ∑ t, ep ψ x t := by
  let g : Tuple F d → (Fin 4 → V) → ℝ := fun x t =>
    ((ψ x - ψ (act t s12 x)) + (ψ x - ψ (act t s13 x))) ^ 2 -
      3 / 2 * ((ψ x - ψ (act t s12 x)) ^ 2 + (ψ x - ψ (act t s13 x)) ^ 2)
  have h1 : ∑ x : Tuple F d, ∑ t : Fin 4 → V, (if C4 x t then g x t else 0) = 0 := by
    have h2 := sum_twist (F := F) (d := d) mu4 s12 g
    have h3 := sum_twist (F := F) (d := d) mu4 s13 g
    have h4 : (∑ x : Tuple F d, ∑ t : Fin 4 → V, if C4 x t then g x t else 0) +
        (∑ x : Tuple F d, ∑ t : Fin 4 → V,
          if C4 x t then g (act t s12 x) (t ∘ ⇑s12⁻¹) else 0) +
        (∑ x : Tuple F d, ∑ t : Fin 4 → V,
          if C4 x t then g (act t s13 x) (t ∘ ⇑s13⁻¹) else 0) = 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun x _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun t _ => ?_
      by_cases h : C4 x t
      · simp only [ite_eq_left h, g, act_act h]
        rw [show s12 * s12 = 1 from by decide, show s13 * s13 = 1 from by decide, act_one h,
          act_same h (show Same mu4 (s13 * s12) s13 from by decide),
          act_same h (show Same mu4 (s12 * s13) s12 from by decide)]
        ring
      · simp only [ite_eq_right h, add_zero]
    rw [h2, h3] at h4
    linarith
  have h2 : ∀ x : Tuple F d, ∀ t : Fin 4 → V, (if C4 x t then g x t else 0) =
      dl ψ x t ^ 2 - 3 / 2 * ep ψ x t := by
    intro x t
    rw [dl, ep]
    split_ifs
    · rfl
    · norm_num
  simp only [h2, sum_sub_distrib, ← mul_sum] at h1
  linarith

end Moves

/-! ### Clean triples of edges -/

section Triples

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ} {ψ : Tuple F d → ℝ} {x : Tuple F d}

open scoped Classical

/-- The difference of `ψ` along the `k`-th switching of a clean triple. -/
noncomputable def dif (ψ : Tuple F d → ℝ) (x : Tuple F d) (t : Fin 6 → V) (k : Fin 6) : ℝ :=
  ψ x - ψ (act t (K6.sw6 k) x)

/-- The products of the contributions of two different pairs of a triple. -/
def crossOf (b : Fin 6 → ℝ) : ℝ := 2 * ((b 0 + b 1) * (b 2 + b 3) + (b 0 + b 1) * (b 4 + b 5) +
  (b 2 + b 3) * (b 4 + b 5))

/-- **Clean triples.** The fibre inequality of `Gap/K6`, summed over all states and clean triples. -/
lemma sum_clean (ψ : Tuple F d → ℝ) :
    0 ≤ ∑ x : Tuple F d, ∑ t : Fin 6 → V,
      if C6 x t then crossOf (dif ψ x t) - ∑ k, dif ψ x t k ^ 2 else 0 := by
  let g : Tuple F d → (Fin 6 → V) → ℝ := fun x t => crossOf (dif ψ x t) - ∑ k, dif ψ x t k ^ 2
  have h1 : ∑ j : Fin 15, ∑ x : Tuple F d, ∑ t : Fin 6 → V,
      (if C6 x t then g (act t (K6.rho j) x) (t ∘ ⇑(K6.rho j)⁻¹) else 0) =
      15 * ∑ x : Tuple F d, ∑ t : Fin 6 → V, if C6 x t then g x t else 0 := by
    rw [sum_congr rfl fun j _ => sum_twist (F := F) (d := d) (K6.mate 0) (K6.rho j) g]
    simp
  have h2 : 0 ≤ ∑ j : Fin 15, ∑ x : Tuple F d, ∑ t : Fin 6 → V,
      (if C6 x t then g (act t (K6.rho j) x) (t ∘ ⇑(K6.rho j)⁻¹) else 0) := by
    rw [sum_comm]
    refine sum_nonneg fun x _ => ?_
    rw [sum_comm]
    refine sum_nonneg fun t _ => ?_
    by_cases h : C6 x t
    · simp only [ite_eq_left h, g, crossOf, dif, act_act h]
      simp only [fun k j => act_same h (K6.same_nb k j)]
      have h3 := K6.fibre fun j => ψ (act t (K6.rho j) x)
      rw [sum_sub_distrib]
      exact sub_nonneg.2 h3
    · simp only [ite_eq_right h, sum_const_zero, le_refl]
  rw [h1] at h2
  change 0 ≤ ∑ x : Tuple F d, ∑ t : Fin 6 → V, if C6 x t then g x t else 0
  linarith

/-- A pair of edges of a clean triple can be switched, and the result is the same. -/
lemma sub_clean {t : Fin 6 → V} (h : C6 x t) (η : Fin 4 → Fin 6) (hη : Function.Injective η)
    (hμ : ∀ p, K6.mate 0 (η p) = η (mu4 p)) : C4 x (t ∘ η) := by
  obtain ⟨ht, hF, i, hi⟩ := h
  refine ⟨ht.comp hη, fun p q => hF _ _, i, fun j p q => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hi, hμ, hη.eq_iff]

lemma sub_act {t : Fin 6 → V} (h : C6 x t) (η : Fin 4 → Fin 6) (hη : Function.Injective η)
    (hμ : ∀ p, K6.mate 0 (η p) = η (mu4 p)) {π : Equiv.Perm (Fin 4)} {π' : Equiv.Perm (Fin 6)}
    (hπ : ∀ p, π' (η p) = η (π p)) (ho : ∀ p q, ¬((∃ a, η a = p) ∧ ∃ b, η b = q) →
      (q = K6.mate 0 p ↔ π' q = K6.mate 0 (π' p))) :
    act (t ∘ η) π x = act t π' x := by
  have h4 := sub_clean h η hη hμ
  refine Subtype.ext ?_
  rw [act_val h4, act_val h]
  obtain ⟨ht, hF, i, hi⟩ := h
  refine funext fun j => ext_in t (fun p q => ?_) fun u v h1 => ?_
  · rw [twx, twx, tw_in ht]
    by_cases h2 : (∃ a, η a = p) ∧ ∃ b, η b = q
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h2
      have h3 := tw_in h4.1 π (x.1 j) a b
      simp only [Function.comp_apply] at h3
      rw [h3, hπ, hπ]
    · have h3 : ¬In (t ∘ η) (t p) (t q) := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => h2 ⟨⟨a, ht ha⟩, ⟨b, ht hb⟩⟩
      rw [tw_out _ _ h3, hi, hi, ho p q h2]
  · have h3 : ¬In (t ∘ η) u v := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => h1 ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
    rw [twx, twx, tw_out _ _ h3, tw_out _ _ h1]

lemma sub_dl {t : Fin 6 → V} (h : C6 x t) (η : Fin 4 → Fin 6) (hη : Function.Injective η)
    (hμ : ∀ p, K6.mate 0 (η p) = η (mu4 p)) {k k' : Fin 6}
    (hπ : ∀ p, K6.sw6 k (η p) = η (s12 p)) (ho : ∀ p q, ¬((∃ a, η a = p) ∧ ∃ b, η b = q) →
      (q = K6.mate 0 p ↔ K6.sw6 k q = K6.mate 0 (K6.sw6 k p)))
    (hπ' : ∀ p, K6.sw6 k' (η p) = η (s13 p)) (ho' : ∀ p q, ¬((∃ a, η a = p) ∧ ∃ b, η b = q) →
      (q = K6.mate 0 p ↔ K6.sw6 k' q = K6.mate 0 (K6.sw6 k' p))) :
    dl ψ x (t ∘ η) = dif ψ x t k + dif ψ x t k' ∧
      ep ψ x (t ∘ η) = dif ψ x t k ^ 2 + dif ψ x t k' ^ 2 := by
  have h4 := sub_clean h η hη hμ
  simp only [dl, ep, C4, ite_eq_left h4, dif, sub_act h η hη hμ hπ ho, sub_act h η hη hμ hπ' ho',
    and_self]

lemma sub_dl_01 {t : Fin 6 → V} (h : C6 x t) :
    dl ψ x ![t 0, t 1, t 2, t 3] = dif ψ x t 0 + dif ψ x t 1 ∧
      ep ψ x ![t 0, t 1, t 2, t 3] = dif ψ x t 0 ^ 2 + dif ψ x t 1 ^ 2 := by
  have h1 : ![t 0, t 1, t 2, t 3] = t ∘ ![0, 1, 2, 3] := by
    funext p; fin_cases p <;> rfl
  rw [h1]
  exact sub_dl h ![0, 1, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma sub_dl_02 {t : Fin 6 → V} (h : C6 x t) :
    dl ψ x ![t 0, t 1, t 4, t 5] = dif ψ x t 2 + dif ψ x t 3 ∧
      ep ψ x ![t 0, t 1, t 4, t 5] = dif ψ x t 2 ^ 2 + dif ψ x t 3 ^ 2 := by
  have h1 : ![t 0, t 1, t 4, t 5] = t ∘ ![0, 1, 4, 5] := by
    funext p; fin_cases p <;> rfl
  rw [h1]
  exact sub_dl h ![0, 1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma sub_dl_12 {t : Fin 6 → V} (h : C6 x t) :
    dl ψ x ![t 2, t 3, t 4, t 5] = dif ψ x t 4 + dif ψ x t 5 ∧
      ep ψ x ![t 2, t 3, t 4, t 5] = dif ψ x t 4 ^ 2 + dif ψ x t 5 ^ 2 := by
  have h1 : ![t 2, t 3, t 4, t 5] = t ∘ ![2, 3, 4, 5] := by
    funext p; fin_cases p <;> rfl
  rw [h1]
  exact sub_dl h ![2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Functions of unordered edges -/

/-- A function of four points as a function of two edges. -/
noncomputable def lift4 {α : Type*} (h : (Fin 4 → V) → α) (e f : Sym2 V) : α :=
  h ![(Quot.out e).1, (Quot.out e).2, (Quot.out f).1, (Quot.out f).2]

/-- A function of six points as a function of three edges. -/
noncomputable def lift6 {α : Type*} (h : (Fin 6 → V) → α) (e f g : Sym2 V) : α :=
  h ![(Quot.out e).1, (Quot.out e).2, (Quot.out f).1, (Quot.out f).2, (Quot.out g).1, (Quot.out g).2]

lemma out_eq (a b : V) : ((Quot.out s(a, b)).1 = a ∧ (Quot.out s(a, b)).2 = b) ∨
    ((Quot.out s(a, b)).1 = b ∧ (Quot.out s(a, b)).2 = a) :=
  Sym2.eq_iff.1 (Quot.out_eq s(a, b))

lemma lift4_mk {α : Type*} {h : (Fin 4 → V) → α} (h1 : ∀ a b c e, h ![b, a, c, e] = h ![a, b, c, e])
    (h2 : ∀ a b c e, h ![a, b, e, c] = h ![a, b, c, e]) (a b c e : V) :
    lift4 h s(a, b) s(c, e) = h ![a, b, c, e] := by
  rw [lift4]
  rcases out_eq a b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases out_eq c e with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rw [e1, e2, e3, e4]
  · rw [h2]
  · rw [h1]
  · rw [h1, h2]

lemma lift6_mk {α : Type*} {h : (Fin 6 → V) → α}
    (h1 : ∀ a b c e u v, h ![b, a, c, e, u, v] = h ![a, b, c, e, u, v])
    (h2 : ∀ a b c e u v, h ![a, b, e, c, u, v] = h ![a, b, c, e, u, v])
    (h3 : ∀ a b c e u v, h ![a, b, c, e, v, u] = h ![a, b, c, e, u, v]) (a b c e u v : V) :
    lift6 h s(a, b) s(c, e) s(u, v) = h ![a, b, c, e, u, v] := by
  rw [lift6]
  rcases out_eq a b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases out_eq c e with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
    rcases out_eq u v with ⟨e5, e6⟩ | ⟨e5, e6⟩ <;> rw [e1, e2, e3, e4, e5, e6] <;>
    simp only [h1, h2, h3]

/-- `∂_Π ψ` as a function of the two edges of `Π`. -/
noncomputable def D2 (ψ : Tuple F d → ℝ) (x : Tuple F d) : Sym2 V → Sym2 V → ℝ := lift4 (dl ψ x)
/-- The sum of the squares as a function of the two edges. -/
noncomputable def E2 (ψ : Tuple F d → ℝ) (x : Tuple F d) : Sym2 V → Sym2 V → ℝ := lift4 (ep ψ x)
/-- The two edges can be switched. -/
def L2 (x : Tuple F d) : Sym2 V → Sym2 V → Prop := lift4 (C4 x)
/-- The three edges are a clean triple. -/
def L3 (x : Tuple F d) : Sym2 V → Sym2 V → Sym2 V → Prop := lift6 (C6 x)

lemma vec_01 (a b c e : V) : ![b, a, c, e] = ![a, b, c, e] ∘ ⇑(Equiv.swap 0 1 : Equiv.Perm (Fin 4)) := by
  funext p; fin_cases p <;> rfl
lemma vec_23 (a b c e : V) : ![a, b, e, c] = ![a, b, c, e] ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
  funext p; fin_cases p <;> rfl
lemma vec_02 (a b c e : V) : ![c, e, a, b] =
    ![a, b, c, e] ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) := by
  funext p; fin_cases p <;> rfl

lemma sym_01 : Sym4 (Equiv.swap 0 1) := by decide
lemma sym_23 : Sym4 (Equiv.swap 2 3) := by decide
lemma sym_02 : Sym4 (Equiv.swap 0 2 * Equiv.swap 1 3) := by decide

lemma D2_mk (a b c e : V) : D2 ψ x s(a, b) s(c, e) = dl ψ x ![a, b, c, e] :=
  lift4_mk (fun a b c e => by rw [vec_01]; exact (dl_comp sym_01 _).1)
    (fun a b c e => by rw [vec_23]; exact (dl_comp sym_23 _).1) a b c e

lemma E2_mk (a b c e : V) : E2 ψ x s(a, b) s(c, e) = ep ψ x ![a, b, c, e] :=
  lift4_mk (fun a b c e => by rw [vec_01]; exact (dl_comp sym_01 _).2)
    (fun a b c e => by rw [vec_23]; exact (dl_comp sym_23 _).2) a b c e

lemma L2_mk (a b c e : V) : L2 x s(a, b) s(c, e) ↔ C4 x ![a, b, c, e] :=
  iff_of_eq (lift4_mk (fun a b c e => by rw [vec_01]; exact propext (clean_comp_iff sym_01.1))
    (fun a b c e => by rw [vec_23]; exact propext (clean_comp_iff sym_23.1)) a b c e)

lemma D2_symm (e f : Sym2 V) : D2 ψ x e f = D2 ψ x f e := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e => rw [D2_mk, D2_mk, vec_02]; exact (dl_comp sym_02 _).1

lemma E2_symm (e f : Sym2 V) : E2 ψ x e f = E2 ψ x f e := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e => rw [E2_mk, E2_mk, vec_02]; exact (dl_comp sym_02 _).2

lemma D2_of_not {e f : Sym2 V} (h : ¬L2 x e f) : D2 ψ x e f = 0 := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e => rw [D2_mk, dl, ite_eq_right fun h1 => h ((L2_mk _ _ _ _).2 h1)]

lemma E2_nonneg (e f : Sym2 V) : 0 ≤ E2 ψ x e f := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e => rw [E2_mk, ep]; split_ifs <;> positivity

lemma E2_of_not {e f : Sym2 V} (h : ¬L2 x e f) : E2 ψ x e f = 0 := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e => rw [E2_mk, ep, ite_eq_right fun h1 => h ((L2_mk _ _ _ _).2 h1)]

lemma not_L2_left (a : V) (f : Sym2 V) : ¬L2 x s(a, a) f := by
  induction f with
  | _ c e => rw [L2_mk]; exact fun h => absurd (h.1 (a₁ := (0 : Fin 4)) (a₂ := 1) rfl) (by decide)

lemma not_L2_right (e : Sym2 V) (a : V) : ¬L2 x e s(a, a) := by
  induction e with
  | _ c e => rw [L2_mk]; exact fun h => absurd (h.1 (a₁ := (2 : Fin 4)) (a₂ := 3) rfl) (by decide)

lemma not_L2_self (e : Sym2 V) : ¬L2 x e e := by
  induction e with
  | _ a b => rw [L2_mk]; exact fun h => absurd (h.1 (a₁ := (0 : Fin 4)) (a₂ := 2) rfl) (by decide)

lemma sum_D2 : ∑ t, dl ψ x t = 4 * ∑ e, ∑ f, D2 ψ x e f := by
  rw [← sum_four (H := D2 ψ x) (fun a f => D2_of_not (not_L2_left a f))
    fun e a => D2_of_not (not_L2_right e a)]
  refine sum_congr rfl fun t _ => ?_
  rw [D2_mk]; congr 1; funext p; fin_cases p <;> rfl

lemma sum_D2_sq : ∑ t, dl ψ x t ^ 2 = 4 * ∑ e, ∑ f, D2 ψ x e f ^ 2 := by
  rw [← sum_four (H := fun e f => D2 ψ x e f ^ 2)
    (fun a f => by rw [D2_of_not (not_L2_left a f)]; norm_num)
    fun e a => by rw [D2_of_not (not_L2_right e a)]; norm_num]
  refine sum_congr rfl fun t _ => ?_
  rw [D2_mk]; congr 2; funext p; fin_cases p <;> rfl

lemma sum_E2 : ∑ t, ep ψ x t = 4 * ∑ e, ∑ f, E2 ψ x e f := by
  rw [← sum_four (H := E2 ψ x) (fun a f => E2_of_not (not_L2_left a f))
    fun e a => E2_of_not (not_L2_right e a)]
  refine sum_congr rfl fun t _ => ?_
  rw [E2_mk]; congr 1; funext p; fin_cases p <;> rfl

lemma C6_vec (ρ : Equiv.Perm (Fin 6)) (hρ : ∀ p, ρ (K6.mate 0 p) = K6.mate 0 (ρ p))
    {t t' : Fin 6 → V} (h : ∀ p, t' p = t (ρ p)) : C6 x t' ↔ C6 x t := by
  have h1 : t' = t ∘ ⇑ρ := funext h
  rw [h1]; exact clean_comp_iff hρ

lemma L3_mk (a b c e u v : V) : L3 x s(a, b) s(c, e) s(u, v) ↔ C6 x ![a, b, c, e, u, v] := by
  refine iff_of_eq (lift6_mk (fun a b c e u v => propext ?_) (fun a b c e u v => propext ?_)
    (fun a b c e u v => propext ?_) a b c e u v)
  · exact C6_vec (Equiv.swap 0 1) (by decide) fun p => by fin_cases p <;> rfl
  · exact C6_vec (Equiv.swap 2 3) (by decide) fun p => by fin_cases p <;> rfl
  · exact C6_vec (Equiv.swap 4 5) (by decide) fun p => by fin_cases p <;> rfl

lemma L3_swap (e f g : Sym2 V) : (L3 x f e g ↔ L3 x e f g) ∧ (L3 x e g f ↔ L3 x e f g) := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e =>
      induction g with
      | _ u v =>
        simp only [L3_mk]
        constructor
        · exact C6_vec (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) fun p => by fin_cases p <;> rfl
        · exact C6_vec (Equiv.swap 2 4 * Equiv.swap 3 5) (by decide) fun p => by fin_cases p <;> rfl

/-- The relation of symmetric functions of three edges. -/
lemma sum_sym3 {E : Type*} [Fintype E] {P : E → E → E → Prop}
    (hP : ∀ e f g, (P f e g ↔ P e f g) ∧ (P e g f ↔ P e f g)) (K : E → E → E → ℝ) :
    (∑ e, ∑ f, ∑ g, if P e f g then K f e g else 0) = (∑ e, ∑ f, ∑ g, if P e f g then K e f g else 0) ∧
    (∑ e, ∑ f, ∑ g, if P e f g then K g e f else 0) =
      ∑ e, ∑ f, ∑ g, if P e f g then K e f g else 0 := by
  have h1 : ∀ K : E → E → E → ℝ, (∑ e, ∑ f, ∑ g, if P e f g then K f e g else 0) =
      ∑ e, ∑ f, ∑ g, if P e f g then K e f g else 0 := by
    intro K
    rw [sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
    simp only [(hP f e g).1]
  refine ⟨h1 K, ?_⟩
  rw [← h1 K]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  simp only [(hP e f g).2]

/-- **The clean cross terms** are at least twice the energy of the fibres. -/
lemma clean_terms (ψ : Tuple F d → ℝ) :
    1 / 2 * ∑ x : Tuple F d, ∑ e, ∑ f, ∑ g, (if L3 x e f g then E2 ψ x e f else 0) ≤
      ∑ x : Tuple F d, ∑ e, ∑ f, ∑ g, if L3 x e f g then D2 ψ x e f * D2 ψ x e g else 0 := by
  have h1 := sum_clean ψ
  have h2 : ∀ x : Tuple F d, (∑ t : Fin 6 → V,
      if C6 x t then crossOf (dif ψ x t) - ∑ k, dif ψ x t k ^ 2 else 0) =
      8 * ∑ e, ∑ f, ∑ g, if L3 x e f g then
        2 * (D2 ψ x e f * D2 ψ x e g + D2 ψ x e f * D2 ψ x f g + D2 ψ x e g * D2 ψ x f g) -
          (E2 ψ x e f + E2 ψ x e g + E2 ψ x f g) else 0 := by
    intro x
    have h0 : ∀ e f g, (L3 x e f g → (¬L2 x e e)) := fun e f g _ => not_L2_self e
    have hd : ∀ {e f g : Sym2 V}, L3 x e f g → ¬e.IsDiag ∧ ¬f.IsDiag ∧ ¬g.IsDiag := by
      intro e f g
      induction e with
      | _ a b =>
        induction f with
        | _ c e =>
          induction g with
          | _ u v =>
            rw [L3_mk]
            intro h
            simp only [Sym2.mk_isDiag_iff]
            exact ⟨h.1.ne (show (0 : Fin 6) ≠ 1 by decide), h.1.ne (show (2 : Fin 6) ≠ 3 by decide),
              h.1.ne (show (4 : Fin 6) ≠ 5 by decide)⟩
    have hdd : ∀ a : V, (s(a, a) : Sym2 V).IsDiag := fun a => Sym2.mk_isDiag_iff.2 rfl
    rw [← sum_six (H := fun e f g => if L3 x e f g then
        2 * (D2 ψ x e f * D2 ψ x e g + D2 ψ x e f * D2 ψ x f g + D2 ψ x e g * D2 ψ x f g) -
          (E2 ψ x e f + E2 ψ x e g + E2 ψ x f g) else 0)
      (fun a f g => ite_eq_right fun h => (hd h).1 (hdd a))
      (fun e a g => ite_eq_right fun h => (hd h).2.1 (hdd a))
      (fun e f a => ite_eq_right fun h => (hd h).2.2 (hdd a))]
    refine sum_congr rfl fun t _ => ?_
    have ht : ![t 0, t 1, t 2, t 3, t 4, t 5] = t := by funext p; fin_cases p <;> rfl
    simp only [L3_mk, ht, D2_mk, E2_mk]
    by_cases h : C6 x t
    · rw [ite_eq_left h, ite_eq_left h, (sub_dl_01 h).1, (sub_dl_01 h).2, (sub_dl_02 h).1,
        (sub_dl_02 h).2, (sub_dl_12 h).1, (sub_dl_12 h).2, crossOf]
      simp only [Fin.sum_univ_six]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  have h3 : ∀ x : Tuple F d, (∑ e, ∑ f, ∑ g, if L3 x e f g then
        2 * (D2 ψ x e f * D2 ψ x e g + D2 ψ x e f * D2 ψ x f g + D2 ψ x e g * D2 ψ x f g) -
          (E2 ψ x e f + E2 ψ x e g + E2 ψ x f g) else 0) =
      6 * (∑ e, ∑ f, ∑ g, if L3 x e f g then D2 ψ x e f * D2 ψ x e g else 0) -
        3 * ∑ e, ∑ f, ∑ g, if L3 x e f g then E2 ψ x e f else 0 := by
    intro x
    have a1 := sum_sym3 (P := L3 x) L3_swap fun e f g => D2 ψ x e f * D2 ψ x e g
    have a2 := sum_sym3 (P := L3 x) L3_swap fun e f g => E2 ψ x e f
    have a3 := sum_sym3 (P := L3 x) L3_swap fun e f g => E2 ψ x f g
    have h4 : ∀ e f g, (if L3 x e f g then
        2 * (D2 ψ x e f * D2 ψ x e g + D2 ψ x e f * D2 ψ x f g + D2 ψ x e g * D2 ψ x f g) -
          (E2 ψ x e f + E2 ψ x e g + E2 ψ x f g) else 0) =
        2 * ((if L3 x e f g then D2 ψ x e f * D2 ψ x e g else 0) +
          (if L3 x e f g then D2 ψ x f e * D2 ψ x f g else 0) +
          (if L3 x e f g then D2 ψ x g e * D2 ψ x g f else 0)) -
          ((if L3 x e f g then E2 ψ x e f else 0) + (if L3 x e f g then E2 ψ x g e else 0) +
            (if L3 x e f g then E2 ψ x f g else 0)) := by
      intro e f g
      rw [D2_symm f e, D2_symm g e, D2_symm g f, E2_symm g e]
      split_ifs <;> ring
    simp only [h4, sum_sub_distrib, ← mul_sum, sum_add_distrib]
    rw [a1.1, a1.2, a2.2, ← a3.2, ← a2.1]
    ring
  simp only [h2, h3, ← mul_sum, sum_sub_distrib] at h1
  linarith

end Triples

/-! ### Pairs without common edge -/

section Disjoint

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ} {x : Tuple F d} {D : ℕ}

open scoped Classical

lemma few_comp_right {t t' : Fin 4 → V} (ρ : Equiv.Perm (Fin 4)) : Few t (t' ∘ ⇑ρ) ↔ Few t t' := by
  constructor
  · intro h p q p' q' h1 h2
    exact h p q (ρ⁻¹ p') (ρ⁻¹ q') (by simpa [perm_app] using h1) (by simpa [perm_app] using h2)
  · intro h p q p' q' h1 h2
    exact h p q (ρ p') (ρ q') h1 h2

/-- Two switchings whose supports have at most one common point do not affect each other. -/
lemma C4_act_iff {t t' : Fin 4 → V} (h : C4 x t) (hf : Few t t') : C4 (act t s12 x) t' ↔ C4 x t' := by
  change Clean mu4 F (act t s12 x).1 t' ↔ _
  rw [act_val h]
  exact clean_few_iff hf s12

lemma act_comm {t t' : Fin 4 → V} (h : C4 x t) (h' : C4 x t') (hf : Few t t') :
    act t' s12 (act t s12 x) = act t s12 (act t' s12 x) := by
  refine Subtype.ext ?_
  rw [act_val ((C4_act_iff h hf).2 h'), act_val ((C4_act_iff h' (hf.symm h'.1)).2 h), act_val h,
    act_val h']
  exact funext fun j => tw_comm hf h.1 h'.1 s12 s12 _

lemma s12_sq : s12 * s12 = 1 := by decide

/-- **Commuting switchings.** The sum over the four corners of a square is a square. -/
lemma comm_nonneg (ψ : Tuple F d → ℝ) : 0 ≤ ∑ x : Tuple F d, ∑ t : Fin 4 → V, ∑ t' : Fin 4 → V,
    if Few t t' then d4 ψ x t * d4 ψ x t' else 0 := by
  set S := ∑ x : Tuple F d, ∑ t : Fin 4 → V, ∑ t' : Fin 4 → V,
    if Few t t' then d4 ψ x t * d4 ψ x t' else 0 with hS
  -- first change of variables
  let G : (Fin 4 → V) → Tuple F d → (Fin 4 → V) → ℝ := fun t' x t =>
    if Few t t' then (ψ x - ψ (act t s12 x)) * d4 ψ x t' else 0
  have h1 : S = ∑ t', ∑ x, ∑ t, if C4 x t then G t' x t else 0 := by
    rw [hS, sum_comm (s := (univ : Finset (Fin 4 → V)))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t' _ => sum_congr rfl fun t _ => ?_
    simp only [G, d4]
    by_cases h : C4 x t <;> simp [h]
  -- second change of variables
  let H : (Fin 4 → V) → Tuple F d → (Fin 4 → V) → ℝ := fun t x t' =>
    if C4 x t ∧ Few t t' then (ψ x - ψ (act t s12 x)) *
      ((ψ x - ψ (act t' s12 x)) - (ψ (act t s12 x) - ψ (act t' s12 (act t s12 x)))) else 0
  have h2 : 2 * S = ∑ t, ∑ x, ∑ t', if C4 x t' then H t x t' else 0 := by
    have h3 : S = ∑ t', ∑ x, ∑ t, if C4 x t then G t' (act t s12 x) (t ∘ ⇑s12⁻¹) else 0 := by
      rw [h1]
      exact sum_congr rfl fun t' _ => (sum_twist (F := F) (d := d) mu4 s12 (G t')).symm
    have h4 : 2 * S = ∑ t', ∑ x, ∑ t, ((if C4 x t then G t' x t else 0) +
        if C4 x t then G t' (act t s12 x) (t ∘ ⇑s12⁻¹) else 0) := by
      simp only [sum_add_distrib]
      rw [← h1, ← h3]; ring
    rw [h4, sum_comm]
    rw [sum_comm (s := (univ : Finset (Fin 4 → V)))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    by_cases h : C4 x t
    · by_cases hf : Few t t'
      · have hf' : Few (t ∘ ⇑s12⁻¹) t' := (few_comp _).2 hf
        simp only [G, H, ite_eq_left hf, ite_eq_left hf', act_act h, s12_sq, act_one h,
          d4, C4_act_iff h hf, h, hf, and_self, ite_true]
        split_ifs <;> ring
      · have hf' : ¬Few (t ∘ ⇑s12⁻¹) t' := fun h5 => hf ((few_comp _).1 h5)
        simp only [G, H, hf, hf', and_false, ite_false, ite_self, add_zero]
    · simp [H, h]
  have h3 : 4 * S = ∑ t, ∑ x, ∑ t', ((if C4 x t' then H t x t' else 0) +
      if C4 x t' then H t (act t' s12 x) (t' ∘ ⇑s12⁻¹) else 0) := by
    simp only [sum_add_distrib]
    rw [← h2, sum_congr rfl fun t _ => sum_twist (F := F) (d := d) mu4 s12 (H t), ← h2]
    ring
  have h4 : 0 ≤ 4 * S := by
    rw [h3]
    refine sum_nonneg fun t _ => sum_nonneg fun x _ => sum_nonneg fun t' _ => ?_
    by_cases h' : C4 x t'
    · by_cases hf : Few t t'
      · have hf' : Few t (t' ∘ ⇑s12⁻¹) := (few_comp_right _).2 hf
        have h5 := C4_act_iff h' (hf.symm h'.1)
        by_cases h : C4 x t
        · have h6 : act (t' ∘ ⇑s12⁻¹) s12 (act t s12 (act t' s12 x)) = act t s12 x := by
            rw [← act_comm h h' hf, act_act ((C4_act_iff h hf).2 h'), s12_sq,
              act_one ((C4_act_iff h hf).2 h')]
          simp only [H, ite_eq_left h', h5.2 h, h, hf, hf', and_self, ite_true, h6, act_act h',
            s12_sq, act_one h', act_comm h h' hf]
          have h7 : ∀ a b c e : ℝ, (a - b) * ((a - c) - (b - e)) + (c - e) * ((c - a) - (e - b)) =
            (a - b - c + e) ^ 2 := fun a b c e => by ring
          rw [h7]
          exact sq_nonneg _
        · have h6 : ¬C4 (act t' s12 x) t := fun h7 => h (h5.1 h7)
          simp [H, h, h6]
      · have hf' : ¬Few t (t' ∘ ⇑s12⁻¹) := fun h5 => hf ((few_comp_right _).1 h5)
        simp only [H, hf, hf', and_false, ite_false, ite_self, add_zero, le_refl]
    · simp [h']
  linarith

/-- The union has maximum degree at most `D`. -/
lemma deg_uni_le (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (x : Tuple F d) (v : V) :
    (univ.filter fun w => (uni F x.1).Adj v w).card ≤ D := by
  refine le_trans ?_ (hD v)
  have h1 : (univ.filter fun w => (uni F x.1).Adj v w) ⊆
      (univ.filter fun w => F.Adj v w) ∪ univ.biUnion fun i => univ.filter fun w => (x.1 i).Adj v w := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hw ⊢
    exact hw
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  exact (x.2.1 i v).le

/-- The two pairs have no common edge. -/
def Dj (t t' : Fin 4 → V) : Prop := s(t 0, t 1) ≠ s(t' 0, t' 1) ∧ s(t 0, t 1) ≠ s(t' 2, t' 3) ∧
  s(t 2, t 3) ≠ s(t' 0, t' 1) ∧ s(t 2, t 3) ≠ s(t' 2, t' 3)

lemma Dj.edge {t t' : Fin 4 → V} (h : Dj t t') (p p' : Fin 4) (h1 : t p = t' p')
    (h2 : t (mu4 p) = t' (mu4 p')) : False := by
  obtain ⟨a, b, c, e⟩ := h
  simp only [ne_eq, Sym2.eq_iff, not_or, not_and] at a b c e
  fin_cases p <;> fin_cases p' <;> simp [mu4] at h1 h2 <;> simp_all

lemma Dj.symm {t t' : Fin 4 → V} (h : Dj t t') : Dj t' t :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

lemma few_dj {t t' : Fin 4 → V} (h : Few t t') : Dj t t' := by
  have key : ∀ p q p' q', p ≠ q → s(t p, t q) ≠ s(t' p', t' q') := by
    intro p q p' q' hpq h1
    rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    exacts [hpq (h _ _ _ _ h2 h3), hpq (h _ _ _ _ h2 h3)]
  exact ⟨key _ _ _ _ (by decide), key _ _ _ _ (by decide), key _ _ _ _ (by decide),
    key _ _ _ _ (by decide)⟩

/-- The positions of two common points. -/
def pos : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  univ.filter fun i => i.2.1 ≠ i.1 ∧ i.2.1 ≠ mu4 i.1 ∧ i.2.2.1 < 2 ∧ 2 ≤ i.2.2.2

lemma card_pos' : pos.card = 32 := by decide +kernel

/-- **Pairs with two common points.** For a given switching there are at most `8 D²` partners, that is
`32 D²` labelled ones. -/
lemma card_partners (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {t : Fin 4 → V} (h : C4 x t) :
    (univ.filter fun t' : Fin 4 → V => C4 x t' ∧ Dj t t' ∧ ¬Few t t').card ≤ 32 * D ^ 2 := by
  let A : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Finset (Fin 4 → V) := fun i => univ.filter fun t' =>
    t' i.2.2.1 = t i.1 ∧ t' i.2.2.2 = t i.2.1 ∧ (uni F x.1).Adj (t i.1) (t' (mu4 i.2.2.1)) ∧
      (uni F x.1).Adj (t i.2.1) (t' (mu4 i.2.2.2))
  have h1 : (univ.filter fun t' : Fin 4 → V => C4 x t' ∧ Dj t t' ∧ ¬Few t t') ⊆ pos.biUnion A := by
    intro t' ht'
    obtain ⟨h', hdj, hf⟩ := (mem_filter.1 ht').2
    simp only [Few, not_forall] at hf
    obtain ⟨p, q, p', q', e1, e2, hpq⟩ := hf
    obtain ⟨ht, hF, i, hi⟩ := h
    obtain ⟨ht0, hF', i', hi'⟩ := h'
    have n1 : q ≠ mu4 p := by
      rintro rfl
      have h2 := (hi i p _).2 ⟨rfl, rfl⟩
      rw [e1, e2, hi'] at h2
      exact hdj.edge p p' e1 (by rw [e2, h2.2])
    have n2 : q' ≠ mu4 p' := by
      rintro rfl
      have h2 := (hi' i' p' _).2 ⟨rfl, rfl⟩
      rw [← e1, ← e2, hi] at h2
      exact n1 h2.2
    have n3 : q' ≠ p' := by
      rintro rfl
      exact hpq (ht (e1.trans e2.symm))
    have adj' : ∀ r, (uni F x.1).Adj (t' r) (t' (mu4 r)) := fun r =>
      Or.inr ⟨i', (hi' i' r _).2 ⟨rfl, rfl⟩⟩
    have k1 : ∀ p' q' : Fin 4, q' ≠ p' → q' ≠ mu4 p' → (p' < 2 ∧ 2 ≤ q') ∨ (q' < 2 ∧ 2 ≤ p') := by
      decide
    have k2 : ∀ p q : Fin 4, q ≠ mu4 p → p ≠ mu4 q := by decide
    rcases k1 p' q' n3 n2 with h3 | h3
    · refine mem_biUnion.2 ⟨(p, q, p', q'), mem_filter.2 ⟨mem_univ _, Ne.symm hpq, n1, h3⟩,
        mem_filter.2 ⟨mem_univ _, e1.symm, e2.symm, ?_, ?_⟩⟩
      · exact e1 ▸ adj' p'
      · exact e2 ▸ adj' q'
    · refine mem_biUnion.2 ⟨(q, p, q', p'), mem_filter.2 ⟨mem_univ _, hpq, k2 _ _ n1, h3⟩,
        mem_filter.2 ⟨mem_univ _, e2.symm, e1.symm, ?_, ?_⟩⟩
      · exact e2 ▸ adj' q'
      · exact e1 ▸ adj' p'
  have h2 : ∀ i ∈ pos, (A i).card ≤ D ^ 2 := by
    rintro ⟨p, q, p', q'⟩ hi
    obtain ⟨-, -, h3, h4⟩ := (mem_filter.1 hi).2
    simp only at h3 h4
    have k : ∀ p' q' : Fin 4, p' < 2 → 2 ≤ q' → ∀ r, r = p' ∨ r = q' ∨ r = mu4 p' ∨ r = mu4 q' := by
      decide
    have h5 : (A (p, q, p', q')).card ≤ ((univ.filter fun w => (uni F x.1).Adj (t p) w) ×ˢ
        (univ.filter fun w => (uni F x.1).Adj (t q) w)).card := by
      refine card_le_card_of_injOn (fun t' => (t' (mu4 p'), t' (mu4 q'))) (fun t' ht' => ?_) ?_
      · obtain ⟨-, -, a, b⟩ := (mem_filter.1 ht').2
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a⟩, mem_filter.2 ⟨mem_univ _, b⟩⟩
      · intro t₁ h₁ t₂ h₂ he
        obtain ⟨a1, b1, -, -⟩ := (mem_filter.1 h₁).2
        obtain ⟨a2, b2, -, -⟩ := (mem_filter.1 h₂).2
        obtain ⟨c1, c2⟩ := Prod.mk.inj he
        simp only at a1 a2 b1 b2
        funext r
        rcases k p' q' h3 h4 r with rfl | rfl | rfl | rfl
        exacts [a1.trans a2.symm, b1.trans b2.symm, c1, c2]
    refine h5.trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul (deg_uni_le hD x _) (deg_uni_le hD x _)
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ h2).trans ?_)
  rw [card_pos']

/-- The products for pairs with at least two common points. -/
lemma far_terms (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (ψ : Tuple F d → ℝ) (x : Tuple F d) :
    -(32 * D ^ 2 * ∑ t, d4 ψ x t ^ 2) ≤ ∑ t, ∑ t', if Dj t t' ∧ ¬Few t t' then
      d4 ψ x t * d4 ψ x t' else 0 := by
  let Q : (Fin 4 → V) → (Fin 4 → V) → Prop := fun t t' => C4 x t ∧ C4 x t' ∧ Dj t t' ∧ ¬Few t t'
  have hQ : ∀ t t', Q t t' ↔ Q t' t := by
    have h1 : ∀ t t', Q t t' → Q t' t := fun t t' h =>
      ⟨h.2.1, h.1, h.2.2.1.symm, fun h2 => h.2.2.2 (h2.symm h.1.1)⟩
    exact fun t t' => ⟨h1 t t', h1 t' t⟩
  have h1 : ∀ t t', -(1 / 2) * ((if Q t t' then d4 ψ x t ^ 2 else 0) +
      (if Q t t' then d4 ψ x t' ^ 2 else 0)) ≤
      if Dj t t' ∧ ¬Few t t' then d4 ψ x t * d4 ψ x t' else 0 := by
    intro t t'
    by_cases h : C4 x t
    · by_cases h' : C4 x t'
      · have h2 : Q t t' ↔ Dj t t' ∧ ¬Few t t' := ⟨fun h3 => h3.2.2, fun h3 => ⟨h, h', h3⟩⟩
        simp only [h2]
        split_ifs
        · nlinarith [sq_nonneg (d4 ψ x t + d4 ψ x t')]
        · norm_num
      · have h2 : d4 ψ x t' = 0 := by rw [d4, ite_eq_right h']
        have h3 : ¬Q t t' := fun h3 => h' h3.2.1
        simp [h2, h3]
    · have h2 : d4 ψ x t = 0 := by rw [d4, ite_eq_right h]
      have h3 : ¬Q t t' := fun h3 => h h3.1
      simp [h2, h3]
  have h2 : ∑ t, ∑ t', (if Q t t' then d4 ψ x t' ^ 2 else 0) =
      ∑ t, ∑ t', if Q t t' then d4 ψ x t ^ 2 else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun t' _ => by simp only [hQ t' t]
  have h3 : ∑ t, ∑ t', (if Q t t' then d4 ψ x t ^ 2 else 0) ≤ 32 * D ^ 2 * ∑ t, d4 ψ x t ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases h : C4 x t
    · have h4 := card_partners hD h
      have h5 : (univ.filter fun t' => Q t t') =
          univ.filter fun t' : Fin 4 → V => C4 x t' ∧ Dj t t' ∧ ¬Few t t' := by
        ext t'; simp [Q, h]
      rw [h5]
      exact_mod_cast h4
    · have h5 : (univ.filter fun t' => Q t t') = ∅ :=
        filter_eq_empty_iff.2 fun t' _ h6 => h h6.1
      rw [h5]; simp only [card_empty, Nat.cast_zero]; positivity
  have h4 := sum_le_sum fun t (_ : t ∈ univ) => sum_le_sum fun t' (_ : t' ∈ univ) => h1 t t'
  simp only [← mul_sum, sum_add_distrib] at h4
  rw [h2] at h4
  linarith

/-- **Pairs without common edge** contribute at least `-64 D²` times the energy. -/
lemma disjoint_terms (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (ψ : Tuple F d → ℝ) :
    -(8 * D ^ 2 * ∑ x : Tuple F d, ∑ t, d4 ψ x t ^ 2) ≤ ∑ x : Tuple F d, ∑ e, ∑ f, ∑ g, ∑ h,
      if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then D2 ψ x e f * D2 ψ x g h else 0 := by
  have h1 : ∀ x : Tuple F d, 4 * (∑ e, ∑ f, ∑ g, ∑ h,
      if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then D2 ψ x e f * D2 ψ x g h else 0) =
      ∑ t, ∑ t', if Dj t t' then d4 ψ x t * d4 ψ x t' else 0 := by
    intro x
    have a1 := sum_four (V := V) (H := fun e f => ∑ g, ∑ h,
      if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then D2 ψ x e f * D2 ψ x g h else 0)
      (fun a f => by simp [D2_of_not (not_L2_left a f)])
      (fun e a => by simp [D2_of_not (not_L2_right e a)])
    have a2 : ∀ t : Fin 4 → V, (∑ g, ∑ h, if s(t 0, t 1) ≠ g ∧ s(t 0, t 1) ≠ h ∧ s(t 2, t 3) ≠ g ∧
        s(t 2, t 3) ≠ h then D2 ψ x s(t 0, t 1) s(t 2, t 3) * D2 ψ x g h else 0) =
        (∑ t', if Dj t t' then dl ψ x t * dl ψ x t' else 0) / 4 := by
      intro t
      have b1 := sum_four (V := V) (H := fun g h => if s(t 0, t 1) ≠ g ∧ s(t 0, t 1) ≠ h ∧
        s(t 2, t 3) ≠ g ∧ s(t 2, t 3) ≠ h then D2 ψ x s(t 0, t 1) s(t 2, t 3) * D2 ψ x g h else 0)
        (fun a f => by simp [D2_of_not (not_L2_left a f)])
        (fun e a => by simp [D2_of_not (not_L2_right e a)])
      rw [eq_div_iff (by norm_num : (4 : ℝ) ≠ 0), mul_comm, ← b1]
      refine sum_congr rfl fun t' _ => ?_
      have b2 : ∀ t : Fin 4 → V, D2 ψ x s(t 0, t 1) s(t 2, t 3) = dl ψ x t := by
        intro t; rw [D2_mk]; congr 1; funext p; fin_cases p <;> rfl
      simp only [b2]
      exact if_congr Iff.rfl rfl rfl
    simp only [a2] at a1
    rw [← sum_div] at a1
    -- both switchings of a pair have the same edges
    have a3 : ∀ t t' : Fin 4 → V, (Dj (t ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4))) t' ↔ Dj t t') := by
      intro t t'
      have c1 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
      have c2 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      have c3 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
      have c4 : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
      simp only [Dj, Function.comp_apply, c1, c2, c3, c4, Sym2.eq_swap (a := t 3)]
    have a3' : ∀ t t' : Fin 4 → V, (Dj t (t' ∘ ⇑(Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ↔ Dj t t') :=
      fun t t' => ⟨fun h => ((a3 t' t).1 h.symm).symm, fun h => ((a3 t' t).2 h.symm).symm⟩
    have a4 : ∀ t, ∑ t', (if Dj t t' then dl ψ x t * dl ψ x t' else 0) =
        2 * ∑ t', if Dj t t' then dl ψ x t * d4 ψ x t' else 0 := by
      intro t
      have c := sum_comp_perm (Equiv.swap 2 3) fun t' => if Dj t t' then dl ψ x t * d4 ψ x t' else 0
      simp only [a3'] at c
      rw [two_mul]
      nth_rw 2 [← c]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t' _ => ?_
      rw [(dl_eq t').1]
      split_ifs <;> ring
    have a5 : ∀ t', ∑ t, (if Dj t t' then dl ψ x t * d4 ψ x t' else 0) =
        2 * ∑ t, if Dj t t' then d4 ψ x t * d4 ψ x t' else 0 := by
      intro t'
      have c := sum_comp_perm (Equiv.swap 2 3) fun t => if Dj t t' then d4 ψ x t * d4 ψ x t' else 0
      simp only [a3] at c
      rw [two_mul]
      nth_rw 2 [← c]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [(dl_eq t).1]
      split_ifs <;> ring
    rw [sum_congr rfl fun t _ => a4 t, ← mul_sum, sum_comm, sum_congr rfl fun t' _ => a5 t',
      ← mul_sum, sum_comm] at a1
    linarith
  have h2 : ∀ x : Tuple F d, (∑ t, ∑ t', if Dj t t' then d4 ψ x t * d4 ψ x t' else 0) =
      (∑ t, ∑ t', if Few t t' then d4 ψ x t * d4 ψ x t' else 0) +
        ∑ t, ∑ t', if Dj t t' ∧ ¬Few t t' then d4 ψ x t * d4 ψ x t' else 0 := by
    intro x
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t' _ => ?_
    by_cases h3 : Few t t'
    · simp [h3, few_dj h3]
    · simp [h3]
  have h3 := comm_nonneg ψ
  have h4 := sum_le_sum fun x (_ : x ∈ univ) => far_terms hD ψ x
  have h5 : 4 * (∑ x : Tuple F d, ∑ e, ∑ f, ∑ g, ∑ h,
      if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then D2 ψ x e f * D2 ψ x g h else 0) =
      (∑ x : Tuple F d, ∑ t, ∑ t', if Few t t' then d4 ψ x t * d4 ψ x t' else 0) +
        ∑ x : Tuple F d, ∑ t, ∑ t', if Dj t t' ∧ ¬Few t t' then d4 ψ x t * d4 ψ x t' else 0 := by
    rw [mul_sum, sum_congr rfl fun x _ => (h1 x).trans (h2 x), sum_add_distrib]
  rw [sum_neg_distrib, ← mul_sum] at h4
  linarith

end Disjoint

/-! ### Pairs with one common edge -/

section Square

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ} {x : Tuple F d} {D : ℕ}

open scoped Classical

lemma L2_mem {e f : Sym2 V} (h : L2 x e f) : ∃ i, e ∈ eds (x.1 i) ∧ f ∈ eds (x.1 i) := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e =>
      obtain ⟨-, -, i, hi⟩ := (L2_mk _ _ _ _).1 h
      exact ⟨i, mem_eds.2 ((hi i 0 1).2 ⟨rfl, rfl⟩), mem_eds.2 ((hi i 2 3).2 ⟨rfl, rfl⟩)⟩

lemma color_unique {e : Sym2 V} {i j : ι} (h : e ∈ eds (x.1 i)) (h' : e ∈ eds (x.1 j)) : j = i := by
  induction e with
  | _ a b => exact (x.2.color (mem_eds.1 h) j).1 (mem_eds.1 h')

lemma L3_ne {e f g : Sym2 V} (h : L3 x e f g) : e ≠ f ∧ e ≠ g ∧ f ≠ g := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e =>
      induction g with
      | _ u v =>
        have h1 := ((L3_mk _ _ _ _ _ _).1 h).1
        have n1 : a ≠ c := h1.ne (show (0 : Fin 6) ≠ 2 by decide)
        have n2 : a ≠ e := h1.ne (show (0 : Fin 6) ≠ 3 by decide)
        have n3 : a ≠ u := h1.ne (show (0 : Fin 6) ≠ 4 by decide)
        have n4 : a ≠ v := h1.ne (show (0 : Fin 6) ≠ 5 by decide)
        have n5 : c ≠ u := h1.ne (show (2 : Fin 6) ≠ 4 by decide)
        have n6 : c ≠ v := h1.ne (show (2 : Fin 6) ≠ 5 by decide)
        simp [n1, n2, n3, n4, n5, n6]

/-- A pair that can be switched and a third edge far away form a clean triple. -/
lemma clean_of_far {t : Fin 4 → V} (ht : Function.Injective t) (hF : ∀ p q, ¬F.Adj (t p) (t q))
    {i : ι} (hi : ∀ j p q, (x.1 j).Adj (t p) (t q) ↔ j = i ∧ q = mu4 p) {u v : V}
    (huv : (x.1 i).Adj u v) (hu : ∀ p, ¬(uni F x.1).Adj (t p) u) (hv : ∀ p, ¬(uni F x.1).Adj (t p) v) :
    C6 x ![t 0, t 1, t 2, t 3, u, v] := by
  have mm : ∀ p, mu4 (mu4 p) = p := by decide
  have nu : ∀ p, t p ≠ u := by
    rintro p rfl
    refine hu (mu4 p) (Or.inr ⟨i, (hi i _ _).2 ⟨rfl, (mm p).symm⟩⟩)
  have nv : ∀ p, t p ≠ v := by
    rintro p rfl
    refine hv (mu4 p) (Or.inr ⟨i, (hi i _ _).2 ⟨rfl, (mm p).symm⟩⟩)
  have hu' := fun p => not_uni.1 (hu p)
  have hv' := fun p => not_uni.1 (hv p)
  have hu2 := fun p => not_uni.1 fun h => hu p h.symm
  have hv2 := fun p => not_uni.1 fun h => hv p h.symm
  have uv := x.2.color huv
  have vu := x.2.color huv.symm
  have fuv := x.2.2.2 i u v huv
  have fvu : ¬F.Adj v u := fun h => fuv h.symm
  have key : ∀ p : Fin 6, (∃ q : Fin 4, ![t 0, t 1, t 2, t 3, u, v] p = t q ∧
      p = Fin.castAdd 2 q) ∨ p = 4 ∨ p = 5 := by
    intro p
    fin_cases p
    exacts [Or.inl ⟨0, rfl, rfl⟩, Or.inl ⟨1, rfl, rfl⟩, Or.inl ⟨2, rfl, rfl⟩, Or.inl ⟨3, rfl, rfl⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have e4 : ![t 0, t 1, t 2, t 3, u, v] 4 = u := rfl
  have e5 : ![t 0, t 1, t 2, t 3, u, v] 5 = v := rfl
  have m1 : ∀ p q : Fin 4, Fin.castAdd 2 q = K6.mate 0 (Fin.castAdd 2 p) ↔ q = mu4 p := by decide
  have m2 : ∀ p : Fin 4, (4 : Fin 6) ≠ K6.mate 0 (Fin.castAdd 2 p) ∧
      (5 : Fin 6) ≠ K6.mate 0 (Fin.castAdd 2 p) ∧ Fin.castAdd 2 p ≠ K6.mate 0 4 ∧
      Fin.castAdd 2 p ≠ K6.mate 0 5 := by decide
  have m3 : (5 : Fin 6) = K6.mate 0 4 ∧ (4 : Fin 6) = K6.mate 0 5 ∧ (4 : Fin 6) ≠ K6.mate 0 4 ∧
      (5 : Fin 6) ≠ K6.mate 0 5 := by decide
  refine ⟨fun p q hpq => ?_, fun p q => ?_, i, fun j p q => ?_⟩
  · rcases key p with ⟨a, h1, h2⟩ | rfl | rfl <;> rcases key q with ⟨b, h3, h4⟩ | rfl | rfl
    · rw [h1, h3] at hpq; rw [h2, h4, ht hpq]
    · rw [h1, e4] at hpq; exact absurd hpq (nu a)
    · rw [h1, e5] at hpq; exact absurd hpq (nv a)
    · rw [h3, e4] at hpq; exact absurd hpq.symm (nu b)
    · rfl
    · rw [e4, e5] at hpq; exact absurd hpq huv.ne
    · rw [h3, e5] at hpq; exact absurd hpq.symm (nv b)
    · rw [e4, e5] at hpq; exact absurd hpq.symm huv.ne
    · rfl
  · rcases key p with ⟨a, h1, h2⟩ | rfl | rfl <;> rcases key q with ⟨b, h3, h4⟩ | rfl | rfl
    · rw [h1, h3]; exact hF a b
    · rw [h1, e4]; exact (hu' a).1
    · rw [h1, e5]; exact (hv' a).1
    · rw [h3, e4]; exact (hu2 b).1
    · exact F.irrefl
    · rw [e4, e5]; exact fuv
    · rw [h3, e5]; exact (hv2 b).1
    · rw [e4, e5]; exact fvu
    · exact F.irrefl
  · rcases key p with ⟨a, h1, h2⟩ | rfl | rfl <;> rcases key q with ⟨b, h3, h4⟩ | rfl | rfl
    · rw [h1, h3, hi, h2, h4, m1]
    · rw [h1, h2, e4]; exact iff_of_false ((hu' a).2 j) fun h => (m2 a).1 h.2
    · rw [h1, h2, e5]; exact iff_of_false ((hv' a).2 j) fun h => (m2 a).2.1 h.2
    · rw [h3, h4, e4]; exact iff_of_false ((hu2 b).2 j) fun h => (m2 b).2.2.1 h.2
    · exact iff_of_false (SimpleGraph.irrefl _) fun h => m3.2.2.1 h.2
    · rw [e4, e5, uv]; exact ⟨fun h => ⟨h, m3.1⟩, fun h => h.1⟩
    · rw [h3, h4, e5]; exact iff_of_false ((hv2 b).2 j) fun h => (m2 b).2.2.2 h.2
    · rw [e4, e5, vu]; exact ⟨fun h => ⟨h, m3.2.1⟩, fun h => h.1⟩
    · exact iff_of_false (SimpleGraph.irrefl _) fun h => m3.2.2.2 h.2

/-- **Triples that are not clean.** At most `4 D²` edges meet the neighbourhoods of four points. -/
lemma exists_bad (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {e f : Sym2 V} (h : L2 x e f) :
    ∃ i, e ∈ eds (x.1 i) ∧ ∃ B : Finset (Sym2 V), B.card ≤ 4 * D ^ 2 ∧
      ∀ g ∈ eds (x.1 i), g ∉ B → L3 x e f g := by
  induction e with
  | _ a b =>
    induction f with
    | _ c e =>
      have h0 := (L2_mk _ _ _ _).1 h
      set t := ![a, b, c, e] with htdef
      obtain ⟨ht, hF, i, hi⟩ := h0
      refine ⟨i, mem_eds.2 ((hi i 0 1).2 ⟨rfl, rfl⟩), (univ : Finset (Fin 4)).biUnion fun p =>
        (univ.filter fun w => (uni F x.1).Adj (t p) w).biUnion fun w =>
          (eds (x.1 i)).filter fun g => w ∈ g, ?_, ?_⟩
      · refine (card_biUnion_le_card_mul _ _ (D ^ 2) fun p _ => ?_).trans (by simp)
        refine (card_biUnion_le_card_mul _ _ D fun w _ => ?_).trans ?_
        · have h1 := dg_eds (x.1 i) w
          rw [x.2.1 i w] at h1
          have h2 : d i w ≤ ∑ j, d j w := single_le_sum (f := fun j => d j w) (by simp) (mem_univ i)
          have h3 := hD w
          change dg (eds (x.1 i)) w ≤ D
          omega
        · rw [sq]; exact Nat.mul_le_mul_right _ (deg_uni_le hD x _)
      · intro g hg hgB
        induction g with
        | _ u v =>
          have h1 : ∀ p w, w ∈ s(u, v) → ¬(uni F x.1).Adj (t p) w := fun p w hw h2 =>
            hgB (mem_biUnion.2 ⟨p, mem_univ _, mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, h2⟩,
              mem_filter.2 ⟨hg, hw⟩⟩⟩)
          rw [L3_mk]
          exact clean_of_far ht hF hi (mem_eds.1 hg) (fun p => h1 p u (by simp)) fun p =>
            h1 p v (by simp)

/-- The triples of different edges of one graph that are not clean. -/
def Nn (x : Tuple F d) (e f g : Sym2 V) : Prop := (e ≠ f ∧ e ≠ g ∧ f ≠ g) ∧
  (∃ i, e ∈ eds (x.1 i) ∧ f ∈ eds (x.1 i) ∧ g ∈ eds (x.1 i)) ∧ ¬L3 x e f g

lemma Nn_swap (e f g : Sym2 V) : (Nn x f e g ↔ Nn x e f g) ∧ (Nn x e g f ↔ Nn x e f g) := by
  simp only [Nn, (L3_swap e f g).1, (L3_swap e f g).2]
  constructor
  · refine and_congr ?_ (and_congr (exists_congr fun i => ?_) Iff.rfl)
    · rw [ne_comm (a := f)]; tauto
    · tauto
  · refine and_congr ?_ (and_congr (exists_congr fun i => ?_) Iff.rfl)
    · rw [ne_comm (a := g)]; tauto
    · tauto

lemma triple_split (ψ : Tuple F d → ℝ) (e f g : Sym2 V) :
    (if f ≠ g then D2 ψ x e f * D2 ψ x e g else 0) =
      (if L3 x e f g then D2 ψ x e f * D2 ψ x e g else 0) +
        if Nn x e f g then D2 ψ x e f * D2 ψ x e g else 0 := by
  by_cases h1 : L2 x e f
  · by_cases h2 : L2 x e g
    · by_cases h3 : f = g
      · have h4 : ¬L3 x e f g := fun h => (L3_ne h).2.2 h3
        have h5 : ¬Nn x e f g := fun h => h.1.2.2 h3
        subst h3
        simp [h4, h5]
      · by_cases h4 : L3 x e f g
        · have h5 : ¬Nn x e f g := fun h => h.2.2 h4
          simp [h3, h4, h5]
        · have h5 : Nn x e f g := by
            obtain ⟨i, a1, a2⟩ := L2_mem h1
            obtain ⟨j, b1, b2⟩ := L2_mem h2
            obtain rfl := color_unique a1 b1
            refine ⟨⟨?_, ?_, h3⟩, ⟨_, a1, a2, b2⟩, h4⟩
            · rintro rfl; exact not_L2_self _ h1
            · rintro rfl; exact not_L2_self _ h2
          simp [h3, h4, h5]
    · simp [D2_of_not h2]
  · simp [D2_of_not h1]

/-- The cross terms of the triples that are not clean. -/
lemma nonclean_terms (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) (ψ : Tuple F d → ℝ) (x : Tuple F d) :
    -(2 * D ^ 2 * ∑ e, ∑ f, D2 ψ x e f ^ 2) ≤
      ∑ e, ∑ f, ∑ g, if Nn x e f g then D2 ψ x e f * D2 ψ x e g else 0 := by
  have a1 := sum_sym3 (P := Nn x) Nn_swap fun e f g => D2 ψ x e f * D2 ψ x e g
  have a2 := sum_sym3 (P := Nn x) Nn_swap fun e f g => D2 ψ x e f ^ 2
  have a3 := sum_sym3 (P := Nn x) Nn_swap fun e f g => D2 ψ x f g ^ 2
  have h1 : ∀ e f g, -(1 / 2) * ((if Nn x e f g then D2 ψ x e f ^ 2 else 0) +
      (if Nn x e f g then D2 ψ x g e ^ 2 else 0) + (if Nn x e f g then D2 ψ x f g ^ 2 else 0)) ≤
      (if Nn x e f g then D2 ψ x e f * D2 ψ x e g else 0) +
        (if Nn x e f g then D2 ψ x f e * D2 ψ x f g else 0) +
        (if Nn x e f g then D2 ψ x g e * D2 ψ x g f else 0) := by
    intro e f g
    rw [D2_symm f e, D2_symm g e, D2_symm g f]
    split_ifs
    · nlinarith [sq_nonneg (D2 ψ x e f + D2 ψ x e g + D2 ψ x f g)]
    · norm_num
  have h2 := sum_le_sum fun e (_ : e ∈ univ) => sum_le_sum fun f (_ : f ∈ univ) =>
    sum_le_sum fun g (_ : g ∈ univ) => h1 e f g
  simp only [← mul_sum, sum_add_distrib] at h2
  rw [a1.1, a1.2, a2.2, ← a3.2, ← a2.1] at h2
  have h3 : ∑ e, ∑ f, ∑ g, (if Nn x e f g then D2 ψ x e f ^ 2 else 0) ≤
      4 * D ^ 2 * ∑ e, ∑ f, D2 ψ x e f ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases h : L2 x e f
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨i, hi, B, hB, hB'⟩ := exists_bad hD h
      have h4 : (univ.filter fun g => Nn x e f g) ⊆ B := by
        intro g hg
        obtain ⟨-, ⟨j, b1, -, b3⟩, h5⟩ := (mem_filter.1 hg).2
        obtain rfl := color_unique hi b1
        by_contra h6
        exact h5 (hB' g b3 h6)
      exact_mod_cast (card_le_card h4).trans hB
    · rw [D2_of_not h]; norm_num
  linarith

/-- The number of clean triples that contain a given pair. -/
lemma clean_count (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {r : ℕ} (hr : ∀ i, r ≤ edgeCount (d i))
    (ψ : Tuple F d → ℝ) (x : Tuple F d) : ((r : ℝ) - 4 * D ^ 2) * ∑ e, ∑ f, E2 ψ x e f ≤
      ∑ e, ∑ f, ∑ g, if L3 x e f g then E2 ψ x e f else 0 := by
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : L2 x e f
  · refine mul_le_mul_of_nonneg_right ?_ (E2_nonneg _ _)
    obtain ⟨i, hi, B, hB, hB'⟩ := exists_bad hD h
    have h4 : eds (x.1 i) ⊆ (univ.filter fun g => L3 x e f g) ∪ B := by
      intro g hg
      by_cases h5 : g ∈ B
      · exact mem_union_right _ h5
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hB' g hg h5⟩)
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    rw [card_eds (x.2.1 i)] at h5
    have h6 : r ≤ (univ.filter fun g => L3 x e f g).card + 4 * D ^ 2 := by
      have := hr i; omega
    have h7 : (r : ℝ) ≤ (univ.filter fun g => L3 x e f g).card + 4 * D ^ 2 := by exact_mod_cast h6
    linarith
  · rw [E2_of_not h]; norm_num

/-! ### Proposition 5.8 -/

/-- **The square estimate of Proposition 5.8** (counting measure):
`‖L ψ‖² ≥ (2 r - 1 - 36 D²) 𝓔(ψ)`. Here every graph has at least `r` edges, and `D` bounds the degrees
of the union. No assumption on the size is needed. -/
theorem square_estimate (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {r : ℕ} (hr : ∀ i, r ≤ edgeCount (d i))
    (ψ : Tuple F d → ℝ) : (2 * r - 1 - 36 * D ^ 2 : ℝ) * energy (switchRate F d) ψ ≤
      ∑ x, gen (switchRate F d) ψ x ^ 2 := by
  set E := energy (switchRate F d) ψ with hE
  have hE0 : 0 ≤ E := isRates_switchRate.energy_nonneg ψ
  have e1 : ∑ x : Tuple F d, ∑ t, d4 ψ x t ^ 2 = 8 * E := by rw [hE, energy_eq_sum]; ring
  have e2 : ∑ x : Tuple F d, ∑ e, ∑ f, E2 ψ x e f = 4 * E := by
    have h1 : ∀ x : Tuple F d, ∑ e, ∑ f, E2 ψ x e f = 1 / 2 * ∑ t, d4 ψ x t ^ 2 := by
      intro x
      have h2 := sum_E2 (ψ := ψ) (x := x)
      rw [sum_ep] at h2
      linarith
    rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, e1]; ring
  have e3 : ∑ x : Tuple F d, ∑ e, ∑ f, D2 ψ x e f ^ 2 = 6 * E := by
    have h1 := sum_dl_sq ψ
    simp only [sum_D2_sq, sum_E2, ← mul_sum] at h1
    rw [e2] at h1
    linarith
  have h1 : ∀ x : Tuple F d, gen (switchRate F d) ψ x ^ 2 =
      1 / 2 * (∑ e, ∑ f, D2 ψ x e f ^ 2) +
      ((∑ e, ∑ f, ∑ g, if L3 x e f g then D2 ψ x e f * D2 ψ x e g else 0) +
        ∑ e, ∑ f, ∑ g, if Nn x e f g then D2 ψ x e f * D2 ψ x e g else 0) +
      1 / 4 * ∑ e, ∑ f, ∑ g, ∑ h,
        if e ≠ g ∧ e ≠ h ∧ f ≠ g ∧ f ≠ h then D2 ψ x e f * D2 ψ x g h else 0 := by
    intro x
    have h2 : gen (switchRate F d) ψ x = 1 / 2 * ∑ e, ∑ f, D2 ψ x e f := by
      have h3 := sum_D2 (ψ := ψ) (x := x)
      rw [sum_dl] at h3
      rw [gen_eq]; linarith
    have h4 := square_split (p := D2 ψ x) (fun e => D2_of_not (not_L2_self e)) D2_symm
    simp only [triple_split ψ, sum_add_distrib] at h4
    rw [h2, mul_pow, h4]
    ring
  rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← mul_sum, e3]
  have h2 := clean_terms ψ
  have h3 := sum_le_sum fun x (_ : x ∈ univ) => clean_count hD hr ψ x
  have h4 := sum_le_sum fun x (_ : x ∈ univ) => nonclean_terms hD ψ x
  have h5 := disjoint_terms hD ψ
  rw [← mul_sum, e2] at h3
  rw [sum_neg_distrib, ← mul_sum, e3] at h4
  rw [e1] at h5
  nlinarith

/-- **Proposition 5.8, the square estimate** for the uniform law: `‖L ψ‖² ≥ (2 r - 1 - 36 D²) 𝓔(ψ)`. -/
theorem square_estimate_mean (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {r : ℕ}
    (hr : ∀ i, r ≤ edgeCount (d i)) (ψ : Tuple F d → ℝ) :
    (2 * r - 1 - 36 * D ^ 2 : ℝ) * dirichlet (switchRate F d) ψ ≤
      mean fun x => gen (switchRate F d) ψ x ^ 2 := by
  rw [dirichlet, mean, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (square_estimate hD hr ψ) (Nat.cast_nonneg _)

lemma gap_pos {D r : ℕ} (h : 40 * D ^ 4 < r) : (0 : ℝ) < 2 * r - 1 - 36 * D ^ 2 := by
  have h1 : 1 + 36 * D ^ 2 < 2 * r := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp at h ⊢; omega
    · have hD2 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD (by norm_num)
      omega
  have h2 : (1 + 36 * D ^ 2 : ℝ) < 2 * r := by exact_mod_cast h1
  linarith

/-- **Proposition 5.8.** Let the classes be nonempty with degree lists `d i`, let `D` bound the degrees
of the union of all graphs and of `F`, and let every graph have at least `r > 40 D⁴` edges. Then the
switching chain on the tuples of disjoint graphs that avoid `F` has a state, is irreducible, and
`(2 r - 1 - 36 D²) Var ψ ≤ 𝓔(ψ)` for all `ψ`. -/
theorem proposition_5_8 (hD : ∀ v, deg F v + ∑ i, d i v ≤ D) {r : ℕ}
    (hr : ∀ i, r ≤ edgeCount (d i)) (hrD : 40 * D ^ 4 < r)
    (hne : ∀ i, ∃ G : SimpleGraph V, ∀ v, deg G v = d i v) :
    Nonempty (Tuple F d) ∧ Irreducible (switchRate F d) ∧
      HasGap (switchRate F d) (2 * r - 1 - 36 * D ^ 2) := by
  have hr' : ∀ i, 40 * D ^ 4 < edgeCount (d i) := fun i => hrD.trans_le (hr i)
  have h1 := exists_tuple hD hr' hne
  have h2 := irreducible_switchRate hD hr'
  exact ⟨h1, h2, hasGap_of_square (gap_pos hrD) isRates_switchRate h2 (square_estimate_mean hD hr)⟩

end Square

/-! ### The scale `k³ = O(N)` -/

section Scale

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {d : ι → V → ℕ}

/-- The setting of Section 5.6: at most `Q` classes, all degrees between `k / A` and `A k`, and a
forbidden graph of maximum degree at most `A k`. This contains the case of degrees `k + O(1)`. -/
structure Range (A Q k : ℕ) (F : SimpleGraph V) (d : ι → V → ℕ) : Prop where
  A1 : 1 ≤ A
  k1 : 1 ≤ k
  classes : Fintype.card ι ≤ Q
  low : ∀ i v, k ≤ A * d i v
  up : ∀ i v, d i v ≤ A * k
  forb : ∀ v, deg F v ≤ A * k

/-- The bound for the degrees of the union. -/
def Range.D (A Q k : ℕ) : ℕ := A * (Q + 1) * k

lemma Range.deg_le {A Q k : ℕ} (h : Range A Q k F d) (v : V) :
    deg F v + ∑ i, d i v ≤ Range.D A Q k := by
  have h1 : ∑ i, d i v ≤ Fintype.card ι * (A * k) := by
    refine (sum_le_sum fun i _ => h.up i v).trans ?_
    simp
  have h2 : Fintype.card ι * (A * k) ≤ Q * (A * k) := Nat.mul_le_mul_right _ h.classes
  have h3 := h.forb v
  have h4 : Range.D A Q k = Q * (A * k) + A * k := by unfold Range.D; ring
  omega

lemma Range.edges {A Q k : ℕ} (h : Range A Q k F d) (i : ι) :
    Fintype.card V * k / (2 * A) ≤ edgeCount (d i) ∧
      2 * edgeCount (d i) ≤ Fintype.card V * (A * k) := by
  have h1 : Fintype.card V * k ≤ A * ∑ v, d i v := by
    rw [mul_sum]
    calc Fintype.card V * k = ∑ _v : V, k := by simp
      _ ≤ _ := sum_le_sum fun v _ => h.low i v
  have h2 : ∑ v, d i v ≤ Fintype.card V * (A * k) := by
    refine (sum_le_sum fun v _ => h.up i v).trans ?_
    simp
  constructor
  · rw [edgeCount, Nat.le_div_iff_mul_le two_pos, mul_comm]
    have h3 : 2 * A * (Fintype.card V * k / (2 * A)) ≤ Fintype.card V * k := Nat.mul_div_le _ _
    have h4 : A * (2 * (Fintype.card V * k / (2 * A))) ≤ A * ∑ v, d i v := by
      calc _ = 2 * A * (Fintype.card V * k / (2 * A)) := by ring
        _ ≤ _ := h3.trans h1
    exact Nat.le_of_mul_le_mul_left h4 h.A1
  · have : edgeCount (d i) * 2 ≤ ∑ v, d i v := Nat.div_mul_le_self _ _
    omega

/-- The threshold for `N / k³`. -/
def Range.K (A Q : ℕ) : ℕ := 160 * A * (A * (Q + 1)) ^ 4

/-- The number of edges and the gap in this scale. -/
lemma Range.gap {A Q k : ℕ} (h : Range A Q k F d) (hN : Range.K A Q * k ^ 3 ≤ Fintype.card V) :
    40 * Range.D A Q k ^ 4 < Fintype.card V * k / (2 * A) ∧
      (Fintype.card V * k : ℝ) / (2 * A) ≤
        2 * (Fintype.card V * k / (2 * A) : ℕ) - 1 - 36 * (Range.D A Q k : ℝ) ^ 2 := by
  set N := Fintype.card V
  set r := N * k / (2 * A) with hr
  set D := Range.D A Q k with hD
  have hA := h.A1
  have hD1 : 1 ≤ D := by
    have : 0 < A * (Q + 1) * k := by have := h.k1; positivity
    exact this
  have h1 : 160 * A * D ^ 4 ≤ N * k := by
    calc 160 * A * D ^ 4 = Range.K A Q * k ^ 3 * k := by rw [hD, Range.D, Range.K]; ring
      _ ≤ N * k := Nat.mul_le_mul_right _ hN
  have h2 : 80 * D ^ 4 ≤ r := by
    rw [hr, Nat.le_div_iff_mul_le (by positivity)]
    calc 80 * D ^ 4 * (2 * A) = 160 * A * D ^ 4 := by ring
      _ ≤ _ := h1
  have h3 : 1 ≤ D ^ 4 := Nat.one_le_pow _ _ hD1
  have h4 : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right hD1 (by norm_num)
  refine ⟨by omega, ?_⟩
  have h5 : N * k < 2 * A * (r + 1) := by
    have := Nat.lt_mul_div_succ (N * k) (show 0 < 2 * A by positivity)
    simpa [hr] using this
  have h6 : (N * k : ℝ) < 2 * A * (r + 1) := by exact_mod_cast h5
  have hA' : (0 : ℝ) < 2 * A := by positivity
  have h7 : (N * k : ℝ) / (2 * A) < r + 1 := by rw [div_lt_iff₀ hA']; linarith
  have h8 : 2 + 36 * D ^ 2 ≤ r := by omega
  have h9 : (2 + 36 * D ^ 2 : ℝ) ≤ r := by exact_mod_cast h8
  linarith

/-- **Proposition 5.8 in the scale of the paper.** If `N ≥ K k³` with an explicit constant `K` that
depends only on `A` and `Q`, then the state space is nonempty, the chain is irreducible, and
`(N k / (2 A)) Var ψ ≤ 𝓔(ψ)`. The assumption holds in particular for large `N` if `k³ = o(N)`, and
therefore also if `k⁴ = o(N)`. -/
theorem proposition_5_8_scale {A Q k : ℕ} (h : Range A Q k F d)
    (hN : Range.K A Q * k ^ 3 ≤ Fintype.card V)
    (hne : ∀ i, ∃ G : SimpleGraph V, ∀ v, deg G v = d i v) :
    Nonempty (Tuple F d) ∧ Irreducible (switchRate F d) ∧
      HasGap (switchRate F d) (Fintype.card V * k / (2 * A)) := by
  obtain ⟨h1, h2⟩ := h.gap hN
  obtain ⟨h3, h4, h5⟩ := proposition_5_8 h.deg_le (fun i => (h.edges i).1) h1 hne
  refine ⟨h3, h4, fun ψ => le_trans ?_ (h5 ψ)⟩
  exact mul_le_mul_of_nonneg_right h2 (mean_nonneg fun _ => sq_nonneg _)

end Scale

/-! ### One graph and pairs of graphs -/

section Classes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The points `a, b, c, e` are different and induce exactly the edges `ab, ce` in the union of `O`
and `G`, and these edges belong to `G`. -/
structure SwitchIn (O G : SimpleGraph V) (a b c e : V) : Prop where
  ab : G.Adj a b
  ce : G.Adj c e
  hac : a ≠ c
  hae : a ≠ e
  hbc : b ≠ c
  hbe : b ≠ e
  ac : ¬(O ⊔ G).Adj a c
  ae : ¬(O ⊔ G).Adj a e
  bc : ¬(O ⊔ G).Adj b c
  be : ¬(O ⊔ G).Adj b e

/-- `𝒢(d, F)`: the simple graphs with the degree list `d` that avoid `F`. -/
abbrev GraphClass (F : SimpleGraph V) (d : V → ℕ) : Type _ :=
  {G : SimpleGraph V // (∀ v, deg G v = d v) ∧ ∀ u v, G.Adj u v → ¬F.Adj u v}

noncomputable instance (F : SimpleGraph V) (d : V → ℕ) : Fintype (GraphClass F d) :=
  Fintype.ofFinite _

/-- The switchings in `𝒢(d, F)`. -/
def GraphSwitch (F G G' : SimpleGraph V) : Prop :=
  ∃ a b c e, SwitchIn F G a b c e ∧ G' = repl G a b c e

open Classical in
/-- The switching chain on `𝒢(d, F)`. -/
noncomputable def graphRate (F : SimpleGraph V) (d : V → ℕ) (G G' : GraphClass F d) : ℝ :=
  if GraphSwitch F G.1 G'.1 then 1 else 0

/-- The disjoint pairs `(T₁, T₂)` with the degree lists `d₁, d₂` that avoid `F`. -/
abbrev PairClass (F : SimpleGraph V) (d₁ d₂ : V → ℕ) : Type _ :=
  {T : SimpleGraph V × SimpleGraph V // ((∀ v, deg T.1 v = d₁ v) ∧ ∀ v, deg T.2 v = d₂ v) ∧
    (∀ u v, T.1.Adj u v → ¬T.2.Adj u v) ∧
    (∀ u v, T.1.Adj u v → ¬F.Adj u v) ∧ ∀ u v, T.2.Adj u v → ¬F.Adj u v}

noncomputable instance (F : SimpleGraph V) (d₁ d₂ : V → ℕ) : Fintype (PairClass F d₁ d₂) :=
  Fintype.ofFinite _

/-- The switchings of a pair: one of the two graphs is switched. -/
def PairSwitch (F : SimpleGraph V) (T T' : SimpleGraph V × SimpleGraph V) : Prop :=
  (∃ a b c e, SwitchIn (F ⊔ T.2) T.1 a b c e ∧ T' = (repl T.1 a b c e, T.2)) ∨
    ∃ a b c e, SwitchIn (F ⊔ T.1) T.2 a b c e ∧ T' = (T.1, repl T.2 a b c e)

open Classical in
/-- The switching chain on the disjoint pairs. -/
noncomputable def pairRate (F : SimpleGraph V) (d₁ d₂ : V → ℕ) (T T' : PairClass F d₁ d₂) : ℝ :=
  if PairSwitch F T.1 T'.1 then 1 else 0

lemma switchable_iff_switchIn {ι : Type*} [DecidableEq ι] {F O : SimpleGraph V}
    {x : ι → SimpleGraph V} {i : ι} (h : uni F x = O ⊔ x i) (a b c e : V) :
    Switchable F x i a b c e ↔ SwitchIn O (x i) a b c e := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [h] at h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [← h] at h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

variable {F : SimpleGraph V}

/-- A graph as a tuple of length one. -/
def graphEquiv (F : SimpleGraph V) (d : V → ℕ) : Tuple F (fun _ : Unit => d) ≃ GraphClass F d where
  toFun x := ⟨x.1 (), x.2.1 (), x.2.2.2 ()⟩
  invFun G := ⟨fun _ => G.1, fun _ => G.2.1, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ => G.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pair as a tuple of length two. -/
def pairEquiv (F : SimpleGraph V) (d₁ d₂ : V → ℕ) : Tuple F ![d₁, d₂] ≃ PairClass F d₁ d₂ where
  toFun x := ⟨(x.1 0, x.1 1), ⟨x.2.1 0, x.2.1 1⟩, x.2.2.1 0 1 (by decide), x.2.2.2 0, x.2.2.2 1⟩
  invFun T := ⟨![T.1.1, T.1.2], by
    refine ⟨fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · fin_cases i
      exacts [T.2.1.1, T.2.1.2]
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl h, T.2.2.1, fun u v h1 h2 => T.2.2.1 u v h2 h1, absurd rfl h]
    · fin_cases i
      exacts [T.2.2.2.1, T.2.2.2.2]⟩
  left_inv x := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv _ := rfl

lemma graphSwitch_iff {d : V → ℕ} (x y : Tuple F (fun _ : Unit => d)) :
    GraphSwitch F (graphEquiv F d x).1 (graphEquiv F d y).1 ↔ IsSwitch F x.1 y.1 := by
  have h1 : uni F x.1 = F ⊔ x.1 () := by
    ext u v
    exact or_congr Iff.rfl ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  constructor
  · rintro ⟨a, b, c, e, h, hy⟩
    refine ⟨(), a, b, c, e, (switchable_iff_switchIn h1 _ _ _ _).2 h, funext fun j => ?_⟩
    rw [Function.update_self]; exact hy
  · rintro ⟨i, a, b, c, e, h, hy⟩
    refine ⟨a, b, c, e, (switchable_iff_switchIn h1 _ _ _ _).1 h, ?_⟩
    change y.1 () = _
    rw [hy, Function.update_self]
    rfl

lemma pairSwitch_iff {d₁ d₂ : V → ℕ} (x y : Tuple F ![d₁, d₂]) :
    PairSwitch F (pairEquiv F d₁ d₂ x).1 (pairEquiv F d₁ d₂ y).1 ↔ IsSwitch F x.1 y.1 := by
  have h0 : uni F x.1 = (F ⊔ x.1 1) ⊔ x.1 0 := by
    ext u v
    simp only [uni, SimpleGraph.sup_adj, Fin.exists_fin_two]
    tauto
  have h1 : uni F x.1 = (F ⊔ x.1 0) ⊔ x.1 1 := by
    ext u v
    simp only [uni, SimpleGraph.sup_adj, Fin.exists_fin_two]
    tauto
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · rintro (⟨a, b, c, e, h, hy⟩ | ⟨a, b, c, e, h, hy⟩)
    · obtain ⟨hy1, hy2⟩ := Prod.mk.inj hy
      refine ⟨0, a, b, c, e, (switchable_iff_switchIn h0 _ _ _ _).2 h,
        funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · refine hy1.trans ?_
        rw [Function.update_self]; rfl
      · exact hy2.trans (Function.update_of_ne n01.symm _ _).symm
    · obtain ⟨hy1, hy2⟩ := Prod.mk.inj hy
      refine ⟨1, a, b, c, e, (switchable_iff_switchIn h1 _ _ _ _).2 h,
        funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
      · exact hy1.trans (Function.update_of_ne n01 _ _).symm
      · refine hy2.trans ?_
        rw [Function.update_self]; rfl
  · rintro ⟨i, a, b, c, e, h, hy⟩
    have e0 : y.1 0 = _ := congrFun hy 0
    have e1 : y.1 1 = _ := congrFun hy 1
    fin_cases i
    · refine Or.inl ⟨a, b, c, e, (switchable_iff_switchIn h0 _ _ _ _).1 h, Prod.ext ?_ ?_⟩
      · exact e0.trans (Function.update_self _ _ _)
      · exact e1.trans (Function.update_of_ne n01.symm _ _)
    · refine Or.inr ⟨a, b, c, e, (switchable_iff_switchIn h1 _ _ _ _).1 h, Prod.ext ?_ ?_⟩
      · exact e0.trans (Function.update_of_ne n01 _ _)
      · exact e1.trans (Function.update_self _ _ _)

/-! ### Transport along bijections -/

section Transport

variable {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) {w : X → X → ℝ} {w' : Y → Y → ℝ}

include e in
lemma mean_equiv (ψ : Y → ℝ) : mean (fun x => ψ (e x)) = mean ψ := by
  rw [mean, mean, e.sum_comp ψ, Fintype.card_congr e]

lemma hasGap_equiv (hw : ∀ x y, w' (e x) (e y) = w x y) {lam : ℝ} (h : HasGap w lam) :
    HasGap w' lam := by
  intro ψ
  have h1 := h fun x => ψ (e x)
  have h2 : variance (fun x => ψ (e x)) = variance ψ := by
    rw [variance, mean_equiv e ψ]
    exact mean_equiv e fun y => (ψ y - mean ψ) ^ 2
  have h3 : dirichlet w (fun x => ψ (e x)) = dirichlet w' ψ := by
    rw [dirichlet, dirichlet, energy, energy, Fintype.card_congr e,
      ← e.sum_comp fun x => ∑ y, w' x y * (ψ x - ψ y) ^ 2 / 2]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp fun y => w' (e x) y * (ψ (e x) - ψ y) ^ 2 / 2]
    exact sum_congr rfl fun y _ => by rw [hw]
  rwa [h2, h3] at h1

omit [Fintype X] [Fintype Y] in
lemma irreducible_equiv (hw : ∀ x y, w' (e x) (e y) = w x y) (h : Irreducible w) :
    Irreducible w' := by
  intro x y
  have h1 : Relation.ReflTransGen (fun a b => 0 < w' a b) (e (e.symm x)) (e (e.symm y)) :=
    Relation.ReflTransGen.lift (p := fun a b => 0 < w' a b) e
    (fun a b (h2 : 0 < w a b) => by change 0 < w' (e a) (e b); rwa [hw]) _ _
    (h (e.symm x) (e.symm y))
  rwa [e.apply_symm_apply, e.apply_symm_apply] at h1

end Transport

lemma graphRate_eq {d : V → ℕ} (x y : Tuple F (fun _ : Unit => d)) :
    graphRate F d (graphEquiv F d x) (graphEquiv F d y) = switchRate F _ x y := by
  by_cases h : IsSwitch F x.1 y.1
  · rw [graphRate, switchRate, ite_eq_left h, ite_eq_left ((graphSwitch_iff x y).2 h)]
  · rw [graphRate, switchRate, ite_eq_right h, ite_eq_right fun h1 => h ((graphSwitch_iff x y).1 h1)]

lemma pairRate_eq {d₁ d₂ : V → ℕ} (x y : Tuple F ![d₁, d₂]) :
    pairRate F d₁ d₂ (pairEquiv F d₁ d₂ x) (pairEquiv F d₁ d₂ y) = switchRate F _ x y := by
  by_cases h : IsSwitch F x.1 y.1
  · rw [pairRate, switchRate, ite_eq_left h, ite_eq_left ((pairSwitch_iff x y).2 h)]
  · rw [pairRate, switchRate, ite_eq_right h, ite_eq_right fun h1 => h ((pairSwitch_iff x y).1 h1)]

/-- **Proposition 5.8 for one graph:** the switching chain on `𝒢(d, F)`. -/
theorem proposition_5_8_graph {d : V → ℕ} {D r : ℕ} (hD : ∀ v, deg F v + d v ≤ D)
    (hr : r ≤ edgeCount d) (hrD : 40 * D ^ 4 < r) (hne : ∃ G : SimpleGraph V, ∀ v, deg G v = d v) :
    Nonempty (GraphClass F d) ∧ Irreducible (graphRate F d) ∧
      HasGap (graphRate F d) (2 * r - 1 - 36 * D ^ 2) := by
  obtain ⟨⟨x⟩, h2, h3⟩ := proposition_5_8 (F := F) (d := fun _ : Unit => d) (D := D) (by simpa using hD)
    (fun _ => hr) hrD fun _ => hne
  exact ⟨⟨graphEquiv F d x⟩, irreducible_equiv _ graphRate_eq h2, hasGap_equiv _ graphRate_eq h3⟩

/-- **Proposition 5.8 for disjoint pairs** `(T₁, T₂)` that avoid `F`, as used in Section 7. -/
theorem proposition_5_8_pair {d₁ d₂ : V → ℕ} {D r : ℕ} (hD : ∀ v, deg F v + (d₁ v + d₂ v) ≤ D)
    (hr₁ : r ≤ edgeCount d₁) (hr₂ : r ≤ edgeCount d₂) (hrD : 40 * D ^ 4 < r)
    (hne₁ : ∃ G : SimpleGraph V, ∀ v, deg G v = d₁ v)
    (hne₂ : ∃ G : SimpleGraph V, ∀ v, deg G v = d₂ v) :
    Nonempty (PairClass F d₁ d₂) ∧ Irreducible (pairRate F d₁ d₂) ∧
      HasGap (pairRate F d₁ d₂) (2 * r - 1 - 36 * D ^ 2) := by
  obtain ⟨⟨x⟩, h2, h3⟩ := proposition_5_8 (F := F) (d := ![d₁, d₂]) (D := D)
    (by simpa [Fin.sum_univ_two] using hD) (fun i => by fin_cases i; exacts [hr₁, hr₂]) hrD
    fun i => by fin_cases i; exacts [hne₁, hne₂]
  exact ⟨⟨pairEquiv F d₁ d₂ x⟩, irreducible_equiv _ pairRate_eq h2, hasGap_equiv _ pairRate_eq h3⟩

end Classes

end StsV4.Gap
