module

public import StsV4.Local.Contraction

/-!
# The contraction iteration

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The end of the proofs of Theorem 4.1 and Proposition 7.4 of *The Asymptotic Number of Steiner Triple
Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760), equations (4.15)-(4.19), for any approximate law. All
constants are explicit functions of `m`, `C`, `B` and the number of iterations.

* `path_contract`: the normalized sum over the toggles at `x` from `a` to `b` contracts to the free
  pair `xa`.
* `second_toggle`, `swap_sum`: the sum over the second toggle, and the exchange of forward and reverse
  configurations. `IterHyp.swap` allows a smoothing error, which is zero in Section 4.
* `edge_compare`, `free_step`: `𝔡(𝒮 + xa) = (h/N) 𝔡(𝒮) + O(w (h/N) (η δ + ε))`.
* `block_compare`, `block_step`: `𝔡(𝒮 + xbc) = 𝔡(𝒮) / N + O(w N⁻¹ (η δ + ε))`.
* `one_step`: the improvement of `|𝔡(𝒮)| ≤ C w(𝒮) δ` to `O(w(𝒮) (η δ + ε))`.
* `iterate`, `local_law`: the iteration `δ ↦ η δ + ε` and the conclusion `|𝔡(𝒮)| = O(w(𝒮) ε)`.
* `iterHyp_of_law`, `local_law_of_iterHyp`: the interface for Sections 4 and 7.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Local

open Finset Prescription Interior

variable {V : Type*} [DecidableEq V]

/-! ### Toggles as chains -/

section Paths

variable {m : ℕ}

/-- A toggle without its first free pair `xa`: the free steps and the link blocks. -/
def pathPre (x a b : V) (I : Interior V m) : Prescription V :=
  ⟨univ.image fun k => {x, I.1 k, I.post b k}, univ.image fun k => s(I.pre a k, I.1 k)⟩

lemma toggle_eq (x a b : V) (I : Interior V m) :
    toggle x a b I = pair s(x, a) ∪ pathPre x a b I := by
  ext z
  · simp [toggle, pathPre]
  · simp [toggle, pathPre]

/-- The interior of a toggle, from the open chain to the terminal mate `u` of `b`. -/
def ofLinks (c : Links V m) (u : V) : Interior V m := (stepR u c, fun i => (c i).2)

/-- A path is an open chain to the terminal mate `u` of `b`, together with the terminal block. -/
lemma pathPre_ofLinks (x a b u : V) (c : Links V m) :
    pathPre x a b (ofLinks c u) = block {x, b, u} ∪ chain x a u c ∅ := by
  ext z
  · simp only [pathPre, chain, blocks_union, blocks_block, mem_union, mem_singleton, mem_image,
      mem_univ, true_and, Fin.exists_fin_succ', post_last, post_castSucc]
    have h1 : ∀ i : Fin m, (ofLinks c u).1 i.castSucc = (c i).1 := fun i => stepR_castSucc u c i
    have h2 : (ofLinks c u).1 (Fin.last m) = u := stepR_last u c
    simp only [h1, h2, linkBlock]
    rw [pair_comm u b, or_comm, eq_comm (a := z)]
    rfl
  · simp only [pathPre, chain, free_union, free_block, empty_union, compl_empty]
    rfl

lemma isInj_iff {c : Links V m} : IsInj c ↔ Function.Injective (fun i => (c i).1) ∧
    Function.Injective (fun i => (c i).2) ∧ ∀ i j, (c i).1 ≠ (c j).2 := by
  refine ⟨fun h => ⟨fun i j e => h.fst_eq e, fun i j e => h.snd_eq e, h.fst_ne_snd⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ ⟨i, s⟩ ⟨j, t⟩ e
  cases s <;> cases t
  · rw [h1 (show (c i).1 = (c j).1 from e)]
  · exact absurd e (h3 i j)
  · exact absurd e.symm (h3 j i)
  · rw [h2 (show (c i).2 = (c j).2 from e)]

variable [Fintype V]

lemma ofLinks_mem {X : Finset V} {c : Links V m} {u : V} (hu : u ∉ X) (hc : Fresh (insert u X) c)
    (hi : IsInj c) : ofLinks c u ∈ interiors X m := by
  obtain ⟨h1, h2, h3⟩ := isInj_iff.1 hi
  have hc1 : ∀ i, (c i).1 ≠ u ∧ (c i).1 ∉ X := fun i => by simpa [not_or] using (hc i).1
  have hc2 : ∀ i, (c i).2 ≠ u ∧ (c i).2 ∉ X := fun i => by simpa [not_or] using (hc i).2
  refine mem_interiors.2 ⟨fun k l e => ?_, h2, fun k i e => ?_, fun k hk => ?_, fun i => (hc2 i).2⟩
  · have e' : stepR u c k = stepR u c l := e
    rcases stepR_cases u c k with ⟨hk, e1⟩ | ⟨i, hk, e1⟩ <;>
      rcases stepR_cases u c l with ⟨hl, e2⟩ | ⟨j, hl, e2⟩
    · rw [hk, hl]
    · exact absurd (e2.symm.trans (e'.symm.trans e1)) (hc1 j).1
    · exact absurd (e1.symm.trans (e'.trans e2)) (hc1 i).1
    · rw [hk, hl, h1 (e1.symm.trans (e'.trans e2))]
  · have e' : stepR u c k = (c i).2 := e
    rcases stepR_cases u c k with ⟨-, e1⟩ | ⟨j, -, e1⟩
    · exact (hc2 i).1 (e'.symm.trans e1)
    · exact h3 j i (e1.symm.trans e')
  · have hk' : stepR u c k ∈ X := hk
    rcases stepR_cases u c k with ⟨-, e1⟩ | ⟨j, -, e1⟩
    · exact hu (e1 ▸ hk')
    · exact (hc1 j).2 (e1 ▸ hk')

/-- **Sums over interiors** are sums over the terminal mate and over the open chain. -/
lemma sum_interiors_eq (X : Finset V) (f : Interior V m → ℝ) :
    ∑ I ∈ interiors X m, f I = ∑ u ∈ Xᶜ, sumInj (insert u X) fun c => f (ofLinks c u) := by
  classical
  simp only [sumInj]
  rw [sum_sigma']
  symm
  refine sum_nbij' (fun p => ofLinks p.2 p.1)
    (fun I => ⟨I.1 (Fin.last m), fun i => (I.1 i.castSucc, I.2 i)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨u, c⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    obtain ⟨-, h3, h4⟩ := mem_filter.1 h2
    exact ofLinks_mem (mem_compl.1 h1) h3 h4
  · intro I hI
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_interiors.1 hI
    refine mem_sigma.2 ⟨mem_compl.2 (h4 _), mem_filter.2 ⟨mem_univ _, fun i => ⟨?_, ?_⟩, ?_⟩⟩
    · rw [mem_insert, not_or]
      exact ⟨fun e => absurd (h1 e) (Fin.castSucc_lt_last i).ne, h4 _⟩
    · rw [mem_insert, not_or]
      exact ⟨fun e => h3 _ _ e.symm, h5 _⟩
    · exact isInj_iff.2 ⟨fun i j e => Fin.castSucc_injective _ (h1 e), h2, fun i j => h3 _ _⟩
  · rintro ⟨u, c⟩ -
    refine Sigma.ext (stepR_last u c) (heq_of_eq (funext fun i => ?_))
    exact Prod.ext (stepR_castSucc u c i) rfl
  · intro I _
    refine Prod.ext (funext fun k => ?_) rfl
    refine Fin.lastCases ?_ (fun i => ?_) k
    · exact stepR_last _ _
    · exact stepR_castSucc _ _ i

/-- The interior that starts with the points `c, z`. -/
def consInterior (c z : V) (I : Interior V m) : Interior V (m + 1) :=
  (Fin.cons (α := fun _ => V) c I.1, Fin.cons (α := fun _ => V) z I.2)

/-- In the block comparison the reverse path starts with the free step `bc` and the link `cz`. -/
lemma toggle_consInterior (x a b c z : V) (I : Interior V m) :
    toggle x b a (consInterior c z I) =
      pair s(x, b) ∪ pair s(b, c) ∪ block {x, c, z} ∪ pathPre x z a I := by
  have h1 : ∀ i : Fin m, (consInterior c z I).post a i.castSucc.succ = I.2 i := fun i => by
    rw [Fin.succ_castSucc, post_castSucc]; rfl
  have h2 : ∀ k : Fin (m + 1), (consInterior c z I).post a k.succ = I.post a k := fun k => by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [Fin.succ_last, post_last, post_last]
    · rw [h1, post_castSucc]
  have h3 : (consInterior c z I).post a 0 = z := by
    rw [← Fin.castSucc_zero, post_castSucc]; rfl
  have h4 : ∀ k : Fin (m + 1), (consInterior c z I).pre b k.succ = I.pre z k := fun k => by
    rw [pre_succ]
    refine Fin.cases rfl (fun i => rfl) k
  have h5 : ∀ k : Fin (m + 1), (consInterior c z I).1 k.succ = I.1 k := fun k => rfl
  have h6 : (consInterior c z I).1 0 = c := rfl
  ext w
  · simp only [toggle, pathPre, blocks_union, blocks_pair, blocks_block, empty_union, mem_union,
      mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ (n := m + 1), h2, h3, h5, h6,
      eq_comm (a := w)]
  · simp only [toggle, pathPre, free_union, free_pair, free_block, union_empty, mem_union, mem_insert,
      mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ (n := m + 1), h4, h5, h6,
      pre_zero, or_assoc, eq_comm (b := w)]

/-- **Reindexing in the block comparison.** The open chains `c` to the fixed terminal mate `u`
correspond to the pairs of a point `z` and an interior, and the reversed toggle is
`consInterior u z I`. -/
lemma sumInj_reverse (X : Finset V) (u : V) (f : Interior V (m + 1) → ℝ) :
    sumInj X (fun c : Links V (m + 1) => f (ofLinks c u).rev) =
      ∑ z ∈ Xᶜ, ∑ I ∈ interiors (insert z X) m, f (consInterior u z I) := by
  classical
  rw [sumInj, sum_sigma']
  symm
  refine sum_nbij' (fun p => fun i => (p.2.1 i.rev, (Fin.cons (α := fun _ => V) p.1 p.2.2) i.rev))
    (fun c => ⟨(c (Fin.last m)).2, (fun k => (c k.rev).1, fun i => (c i.succ.rev).2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, I⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    obtain ⟨h3, h4, h5, h6, h7⟩ := mem_interiors.1 h2
    have h1' : z ∉ X := mem_compl.1 h1
    have h6' : ∀ k, I.1 k ≠ z ∧ I.1 k ∉ X := fun k => by simpa [not_or] using h6 k
    have h7' : ∀ i, I.2 i ≠ z ∧ I.2 i ∉ X := fun k => by simpa [not_or] using h7 k
    have hq : ∀ k : Fin (m + 1), (Fin.cons (α := fun _ => V) z I.2 : Fin (m + 1) → V) k ∉ X :=
      fun k => Fin.cases h1' (fun i => (h7' i).2) k
    refine mem_filter.2 ⟨mem_univ _, fun i => ⟨(h6' _).2, hq i.rev⟩, isInj_iff.2 ⟨?_, ?_, ?_⟩⟩
    · exact fun i j e => Fin.rev_injective (h3 e)
    · have h8 : Function.Injective (Fin.cons (α := fun _ => V) z I.2 : Fin (m + 1) → V) := by
        refine Fin.cons_injective_iff.2 ⟨?_, h4⟩
        rintro ⟨i, hi⟩
        exact (h7' i).1 hi
      exact fun i j e => Fin.rev_injective (h8 e)
    · intro i j
      have h8 : ∀ k : Fin (m + 1), I.1 i.rev ≠ (Fin.cons (α := fun _ => V) z I.2 : Fin (m + 1) → V) k :=
        fun k => Fin.cases (h6' _).1 (fun l => h5 _ l) k
      exact h8 j.rev
  · intro c hc
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    obtain ⟨h3, h4, h5⟩ := isInj_iff.1 h2
    refine mem_sigma.2 ⟨mem_compl.2 (h1 _).2, mem_interiors.2 ⟨fun k l e => Fin.rev_injective (h3 e),
      fun k l e => Fin.succ_injective _ (Fin.rev_injective (h4 e)), fun k i => h5 _ _, fun k => ?_,
      fun i => ?_⟩⟩
    · rw [mem_insert, not_or]; exact ⟨h5 _ _, (h1 _).1⟩
    · rw [mem_insert, not_or]
      refine ⟨fun e => ?_, (h1 _).2⟩
      have h6 := h4 e
      rw [← Fin.rev_zero, Fin.rev_inj] at h6
      exact absurd h6 (Fin.succ_ne_zero i)
  · rintro ⟨z, I⟩ -
    refine Sigma.ext ?_ (heq_of_eq (Prod.ext (funext fun k => ?_) (funext fun i => ?_)))
    · simp
    · simp
    · simp
  · intro c _
    funext i
    refine Prod.ext (by simp) ?_
    have h : ∀ k : Fin (m + 1), (Fin.cons (α := fun _ => V) (c (Fin.last m)).2
        (fun i : Fin m => (c i.succ.rev).2) : Fin (m + 1) → V) k = (c k.rev).2 := fun k => by
      refine Fin.cases ?_ (fun j => ?_) k <;> simp
    exact (h i.rev).trans (by rw [Fin.rev_rev])
  · rintro ⟨z, I⟩ -
    congr 1
    refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
    · refine Fin.cases ?_ (fun j => ?_) k
      · simp [consInterior, Interior.rev, ofLinks]
      · simp only [consInterior, Interior.rev, ofLinks, Fin.cons_succ]
        rw [Fin.rev_succ, stepR_castSucc]
        simp
    · simp [consInterior, Interior.rev, ofLinks]

end Paths

/-! ### One toggle contracts to one free pair -/

section Estimates

variable [Fintype V] {A : ApproxLaw V} {d : V → ℕ} {m B : ℕ} {C η ε δ : ℝ}

lemma contrConst_nonneg {n : ℕ} {C κ : ℝ} {B : ℕ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    0 ≤ contrConst n C κ B := by
  have := chainConst_nonneg n
  unfold contrConst peelConst
  positivity

/-- The constant of `path_contract`. -/
def pathConst (n : ℕ) (C κ : ℝ) (B : ℕ) : ℝ := contrConst n C κ B + C * (κ + 2)

lemma pathConst_nonneg {n : ℕ} {C κ : ℝ} {B : ℕ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    0 ≤ pathConst n C κ B := by
  have := contrConst_nonneg (n := n) (B := B) hC hκ
  unfold pathConst
  positivity

section Calculus

variable (H : ContractionHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)

include H hD hδ

open Classical in
/-- **One toggle.** The normalized sum over all paths at `x` from `a` to `b` with fresh interior is
`𝔡(𝒮)`, by the contraction along the open chain and the second marginal relation for the terminal
link. If `xb` is forbidden, then the sum is zero. -/
theorem path_contract {n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hmn : m ≤ n + 1) {S : Prescription V}
    {Y : Finset V} {x a b : V} {κ : ℝ} (hB : S.size + 2 * n + 3 ≤ B) (hS : S.Within Y) (hx : x ∈ Y)
    (ha : a ∈ Y) (hb : b ∈ Y) (hxa : x ≠ a) (hxb : x ≠ b) (hp : s(x, b) ∉ S.pairs)
    (hκ : (Y.card : ℝ) + 1 + 2 * n ≤ κ) :
    |(Fintype.card V : ℝ) / A.h ^ (n + 1) *
        ∑ I ∈ interiors Y n, A.defect (S ∪ pathPre x a b I) -
      (if A.F.Adj x b then 0 else A.defect S)| ≤
      pathConst n C κ B * (weight A.h S * (η * δ + ε)) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have hκ0 : 0 ≤ κ := by
    have h1 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hcc := contrConst_nonneg (n := n) (B := B) hC hκ0
  rw [sum_interiors_eq]
  simp only [pathPre_ofLinks, ← union_assoc']
  by_cases hF : A.F.Adj x b
  · simp only [hF, ite_true, sub_zero]
    have h1 : ∀ u ∈ Yᶜ, sumInj (insert u Y)
        (fun c : Links V n => A.defect (S ∪ block {x, b, u} ∪ chain x a u c ∅)) = 0 := fun u _ => by
      refine sum_eq_zero fun c _ => H.defect_zero _ fun hc => ?_
      refine hc.avoids x b (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hxb, {x, b, u}, ?_, by simp,
        by simp⟩))) hF
      exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rw [sum_eq_zero h1, mul_zero, abs_zero]
    have := pathConst_nonneg (n := n) (B := B) hC hκ0
    positivity
  · simp only [hF, ite_false]
    have hnb : ∀ u, ({x, b, u} : Finset V) ∉ S.blocks := fun u h =>
      hp (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hxb, _, h, by simp, by simp⟩)))
    have h1 : ∀ u ∈ Yᶜ, |(Fintype.card V : ℝ) / A.h ^ (n + 1) * sumInj (insert u Y)
        (fun c : Links V n => A.defect (S ∪ block {x, b, u} ∪ chain x a u c ∅)) -
        A.defect (S ∪ block {x, b, u})| ≤
        contrConst n C κ B * (weight A.h S * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε)) := by
      intro u hu
      have huY := mem_compl.1 hu
      have h2 := contraction H hD hδ hn hnm hmn (S := S ∪ block {x, b, u}) (X := insert u Y) (x := x)
        (a := a) (b := u) (κ := κ) ?_ ?_ (mem_insert_of_mem hx) (mem_insert_of_mem ha)
        (mem_insert_self _ _) hxa (fun h => huY (h ▸ hx)) (fun h => huY (h ▸ ha)) ?_
      · rwa [weight_union_block _ (hnb u)] at h2
      · have := size_union_le S (block {x, b, u})
        rw [size_block] at this
        omega
      · exact (hS.mono (subset_insert _ _)).union (within_block (mem_insert_of_mem hx)
          (mem_insert_of_mem hb) (mem_insert_self _ _))
      · have h3 : ((insert u Y).card : ℝ) ≤ Y.card + 1 := by exact_mod_cast card_insert_le _ _
        linarith
    have h2 := sum_block_fresh H hD hδ (κ := κ) (by omega) hS hx hb hxb hp hF (by
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith)
    have h3 : (Fintype.card V : ℝ) / A.h ^ (n + 1) * ∑ u ∈ Yᶜ, sumInj (insert u Y)
        (fun c : Links V n => A.defect (S ∪ block {x, b, u} ∪ chain x a u c ∅)) - A.defect S =
        ∑ u ∈ Yᶜ, ((Fintype.card V : ℝ) / A.h ^ (n + 1) * sumInj (insert u Y)
          (fun c : Links V n => A.defect (S ∪ block {x, b, u} ∪ chain x a u c ∅)) -
          A.defect (S ∪ block {x, b, u})) +
        (∑ u ∈ Yᶜ, A.defect (S ∪ block {x, b, u}) - A.defect S) := by
      rw [sum_sub_distrib, ← mul_sum]; ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [pathConst, add_mul]
    refine add_le_add ?_ h2
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul]
    have h4 : ((Yᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    calc _ ≤ (Fintype.card V : ℝ) *
          (contrConst n C κ B * (weight A.h S * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε))) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by field_simp

/-- The constant of `second_toggle`. -/
def outerConst (m : ℕ) (C κ c₁ : ℝ) (B : ℕ) : ℝ :=
  pathConst m C κ B + c₁ + C * C + C * (κ + C + B + 1)

/-- **The second toggle.** Let `T i`, `i ∈ s y`, be the prescriptions of the base with the first
toggle, and suppose that their normalized sum with the free pair `yb` contracts to
`r 𝔡(S' + yb)`. Then the sum over `y` and over the toggles at `y` from `b` to `a` contracts to
`r h 𝔡(S')`. -/
theorem second_toggle {ι : Type*} (T : ι → Prescription V) (s : V → Finset ι) (Z : ι → Finset V)
    {S' : Prescription V} {Y : Finset V} {a b : V} {r g κ c₁ : ℝ} (hm : 0 < m)
    (hB : S'.size + 2 ≤ B) (hS' : S'.Within Y) (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b) (hr : 0 ≤ r)
    (hc₁ : 0 ≤ c₁) (hT : ∀ y ∈ Yᶜ, ∀ i ∈ s y, (T i).size + 2 * m + 4 ≤ B ∧ (T i).Within (Z i) ∧
      Y ⊆ Z i ∧ y ∉ Z i ∧ ((Z i).card : ℝ) + 2 + 2 * m ≤ κ ∧ weight A.h (T i) = g)
    (hκ : (Y.card : ℝ) ≤ κ)
    (hcount : ∀ y ∈ Yᶜ, (Fintype.card V : ℝ) / A.h ^ (m + 1) * ((s y).card * g) ≤
      r * weight A.h S')
    (hfirst : ∀ y ∈ Yᶜ, |(Fintype.card V : ℝ) / A.h ^ (m + 1) *
        ∑ i ∈ s y, A.defect (T i ∪ pair s(y, b)) - r * A.defect (S' ∪ pair s(y, b))| ≤
      c₁ * (r * (weight A.h S' * (A.h / Fintype.card V) * (η * δ + ε)))) :
    |(Fintype.card V : ℝ) / A.h ^ (m + 1) * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
        ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m, A.defect (T i ∪ toggle y b a J)) -
      r * (A.h * A.defect S')| ≤
      outerConst m C κ c₁ B * (r * (A.h * (weight A.h S' * (η * δ + ε)))) := by
  classical
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S'
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H hδ
  have hN := H.card_pos
  have hη := H.eta_nonneg
  have hκ0 : 0 ≤ κ := (Nat.cast_nonneg _).trans hκ
  have hpc := pathConst_nonneg (n := m) (B := B) hC hκ0
  set Q : ℝ := (Fintype.card V : ℝ) / A.h ^ (m + 1) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set ρ : ℝ := A.h / Fintype.card V with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set e : ℝ := η * δ + ε with he
  -- the toggles at one point `y`
  have key : ∀ y ∈ Yᶜ, |Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
      A.defect (T i ∪ toggle y b a J)) - r * A.defect (S' ∪ pair s(y, b))| ≤
      (pathConst m C κ B + c₁) * (r * (weight A.h S' * ρ * e)) +
        if A.F.Adj a y then r * (C * (weight A.h S' * ρ * δ)) else 0 := by
    intro y hy
    have hyY := mem_compl.1 hy
    have hyb : y ≠ b := fun h => hyY (h ▸ hb)
    have hya : y ≠ a := fun h => hyY (h ▸ ha)
    have h1 : ∀ i ∈ s y, |Q * ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T i ∪ toggle y b a J) -
        (if A.F.Adj y a then 0 else A.defect (T i ∪ pair s(y, b)))| ≤
        pathConst m C κ B * (g * ρ * e) := by
      intro i hi
      obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hT y hy i hi
      have h8 : ∀ v, s(y, v) ∉ (T i).pairs := fun v hv =>
        h5 (h3.mem_of_mem_pairs hv (Sym2.mem_mk_left _ _))
      have h9 := path_contract H hD hδ hm le_rfl (Nat.le_succ m) (S := T i ∪ pair s(y, b))
        (Y := insert y (Z i)) (x := y) (a := b) (b := a) (κ := κ) ?_ ?_ (mem_insert_self _ _)
        (mem_insert_of_mem (h4 hb)) (mem_insert_of_mem (h4 ha)) hyb hya ?_ ?_
      · rw [weight_union_pair _ fun h => h8 b (mem_pairs.2 (Or.inl h)), h7] at h9
        simpa only [toggle_eq, ← union_assoc'] using h9
      · have := size_union_le (T i) (pair s(y, b))
        rw [size_pair] at this
        omega
      · exact (h3.mono (subset_insert _ _)).union (within_pair (mem_insert_self _ _)
          (mem_insert_of_mem (h4 hb)))
      · rw [pairs_union, mem_union, not_or]
        refine ⟨h8 a, fun h => ?_⟩
        have h10 : s(y, a) = s(y, b) := by simpa [mem_pairs, blockPairs] using h
        exact hab (Sym2.congr_right.1 h10)
      · have h10 : ((insert y (Z i)).card : ℝ) ≤ (Z i).card + 1 := by
          exact_mod_cast card_insert_le _ _
        linarith
    have h2 : |Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T i ∪ toggle y b a J)) -
        (if A.F.Adj y a then 0 else Q * ∑ i ∈ s y, A.defect (T i ∪ pair s(y, b)))| ≤
        pathConst m C κ B * (r * (weight A.h S' * ρ * e)) := by
      have h3 : Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
          A.defect (T i ∪ toggle y b a J)) -
          (if A.F.Adj y a then 0 else Q * ∑ i ∈ s y, A.defect (T i ∪ pair s(y, b))) =
          Q * ∑ i ∈ s y, (Q * ∑ J ∈ interiors (insert y (Z i)) m, A.defect (T i ∪ toggle y b a J) -
            (if A.F.Adj y a then 0 else A.defect (T i ∪ pair s(y, b)))) := by
        rw [sum_sub_distrib, ← mul_sum]
        split_ifs
        · simp
        · ring
      rw [h3, abs_mul, abs_of_nonneg hQ0]
      calc _ ≤ Q * ((s y).card * (pathConst m C κ B * (g * ρ * e))) := by
            refine mul_le_mul_of_nonneg_left ?_ hQ0
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_))
            rw [nsmul_eq_mul]
        _ = pathConst m C κ B * ((Q * ((s y).card * g)) * (ρ * e)) := by ring
        _ ≤ pathConst m C κ B * ((r * weight A.h S') * (ρ * e)) := by
            have := hcount y hy
            gcongr
        _ = _ := by ring
    have h3 := hfirst y hy
    by_cases hF : A.F.Adj y a
    · have hF' : A.F.Adj a y := hF.symm
      simp only [hF, hF', ite_true, sub_zero] at h2 ⊢
      have h4 : |r * A.defect (S' ∪ pair s(y, b))| ≤ r * (C * (weight A.h S' * ρ * δ)) := by
        rw [abs_mul, abs_of_nonneg hr]
        refine mul_le_mul_of_nonneg_left ?_ hr
        have h5 := hD (S' ∪ pair s(y, b)) ((size_union_le _ _).trans (by simp; omega))
        rwa [weight_union_pair _ fun h => hyY (hS'.2 _ h _ (Sym2.mem_mk_left _ _))] at h5
      have h5 : 0 ≤ c₁ * (r * (weight A.h S' * ρ * e)) := (abs_nonneg _).trans h3
      refine (abs_sub _ _).trans ?_
      linarith
    · have hF' : ¬A.F.Adj a y := fun h => hF h.symm
      simp only [hF, hF', ite_false, add_zero] at h2 ⊢
      have h4 := abs_add_le (Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T i ∪ toggle y b a J)) - Q * ∑ i ∈ s y, A.defect (T i ∪ pair s(y, b)))
        (Q * ∑ i ∈ s y, A.defect (T i ∪ pair s(y, b)) - r * A.defect (S' ∪ pair s(y, b)))
      rw [sub_add_sub_cancel] at h4
      linarith
  -- the sum over `y`
  have h1 : |∑ y ∈ Yᶜ, (Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
      A.defect (T i ∪ toggle y b a J)) - r * A.defect (S' ∪ pair s(y, b)))| ≤
      (pathConst m C κ B + c₁ + C * C) * (r * (A.h * (weight A.h S' * e))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : ((Yᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    have h3 : ((Yᶜ.filter fun y => A.F.Adj a y).card : ℝ) ≤ C * η * Fintype.card V := by
      refine le_trans ?_ (H.forb_le a)
      rw [forbDeg]
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    have h6 : (Fintype.card V : ℝ) * ρ = A.h := by rw [hρ]; field_simp
    have h7 : 0 ≤ (pathConst m C κ B + c₁) * (r * (weight A.h S' * ρ * e)) := by positivity
    calc _ ≤ Fintype.card V * ((pathConst m C κ B + c₁) * (r * (weight A.h S' * ρ * e))) +
          C * η * Fintype.card V * (r * (C * (weight A.h S' * ρ * δ))) :=
          add_le_add (mul_le_mul_of_nonneg_right h2 h7)
            (mul_le_mul_of_nonneg_right h3 (by positivity))
      _ = (pathConst m C κ B + c₁) * (r * ((Fintype.card V * ρ) * (weight A.h S' * e))) +
          C * C * (r * ((Fintype.card V * ρ) * (weight A.h S' * (η * δ)))) := by ring
      _ ≤ (pathConst m C κ B + c₁) * (r * (A.h * (weight A.h S' * e))) +
          C * C * (r * (A.h * (weight A.h S' * e))) := by rw [h6]; gcongr
      _ = _ := by ring
  have h2 := sum_free_fresh H hD hδ (κ := κ) (by omega) hS' hb hκ
  have h3 : Q * (Q * ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
      A.defect (T i ∪ toggle y b a J)) - r * (A.h * A.defect S') =
      ∑ y ∈ Yᶜ, (Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T i ∪ toggle y b a J)) - r * A.defect (S' ∪ pair s(y, b))) +
      r * (∑ y ∈ Yᶜ, A.defect (S' ∪ pair s(b, y)) - A.h * A.defect S') := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [Sym2.eq_swap (a := b)]
    ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  have h4 : |r * (∑ y ∈ Yᶜ, A.defect (S' ∪ pair s(b, y)) - A.h * A.defect S')| ≤
      C * (κ + C + B + 1) * (r * (A.h * (weight A.h S' * e))) := by
    rw [abs_mul, abs_of_nonneg hr]
    calc _ ≤ r * _ := mul_le_mul_of_nonneg_left h2 hr
      _ = _ := by ring
  calc _ ≤ _ := add_le_add h1 h4
    _ = _ := by rw [outerConst]; ring

end Calculus

/-! ### Weights of configurations -/

section Weights

/-- The pairs of a toggle are new if its interior is fresh, except that the terminal mate may be a
named point whose pairs with `x` and `b` are not used. -/
lemma disjoint_toggle {S : Prescription V} {X : Finset V} {x a b : V} {I : Interior V m}
    (hS : S.Within X) (hI : IsPath x a b I) (h1 : ∀ i : Fin m, I.1 i.castSucc ∉ X)
    (h2 : ∀ i, I.2 i ∉ X) (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs)
    (hl : I.1 (Fin.last m) ∉ X ∨
      (0 < m ∧ s(x, I.1 (Fin.last m)) ∉ S.pairs ∧ s(b, I.1 (Fin.last m)) ∉ S.pairs)) :
    Disjoint S.pairs (toggle x a b I).pairs := by
  rw [Finset.disjoint_left]
  intro e he he'
  have h3 : ∀ v ∈ e, v ∈ X := fun v hv => hS.mem_of_mem_pairs he hv
  rcases (hI.mem_pairs_iff e).1 he' with rfl | rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hpa he
  · exact hpb he
  · exact h2 i (h3 _ (by simp))
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · exact h1 i (h3 _ (by simp))
    · rcases hl with hl | ⟨-, hl, -⟩
      · exact hl (h3 _ (by simp))
      · exact hl he
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · exact h1 i (h3 _ (by simp))
    · rcases hl with hl | ⟨hm, -, -⟩
      · exact hl (h3 _ (by simp))
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        refine h2 (Fin.last n) (h3 _ ?_)
        rw [← Fin.succ_last, pre_succ]; simp
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · exact h1 i (h3 _ (by simp))
    · rcases hl with hl | ⟨-, -, hl⟩
      · exact hl (h3 _ (by simp))
      · rw [post_last] at he
        exact hl he

/-- A toggle adds `m + 2` free pairs and `m + 1` blocks. -/
lemma weight_union_toggle (h : ℝ) {S : Prescription V} {x a b : V} {I : Interior V m}
    (hd : Disjoint S.pairs (toggle x a b I).pairs) (hI : IsPath x a b I) :
    weight h (S ∪ toggle x a b I) = weight h S *
      ((h / Fintype.card V) ^ (m + 2) * ((Fintype.card V : ℝ)⁻¹) ^ (m + 1)) := by
  obtain ⟨h1, h2⟩ := disjoint_of_pairs hd hI.proper
  rw [weight_union h1 h2]
  congr 1
  rw [weight, hI.card_free, hI.card_blocks]

lemma size_toggle_le (x a b : V) (I : Interior V m) : (toggle x a b I).size ≤ 2 * m + 3 := by
  have h1 : (toggle x a b I).blocks.card ≤ m + 1 := card_image_le.trans (by simp)
  have h2 : (toggle x a b I).free.card ≤ m + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
  rw [size]; omega

lemma card_interiors_le (X : Finset V) :
    ((interiors X m).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * m + 1) := by
  have h1 : (interiors X m).card ≤ Fintype.card V ^ (2 * m + 1) := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_add]
    congr 1; ring
  exact_mod_cast h1

/-- The normalization of one toggle. -/
lemma toggle_normalization {N h : ℝ} (hN : N ≠ 0) (hh : h ≠ 0) (m : ℕ) :
    N / h ^ (m + 1) * (N ^ (2 * m + 1) * ((h / N) ^ (m + 2) * N⁻¹ ^ (m + 1))) = h / N := by
  rw [div_pow, inv_pow, show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ h (m + 1),
    pow_succ N (m + 1), pow_succ N m]
  field_simp
  ring

end Weights

/-! ### The hypotheses of the iteration -/

/-- **The hypotheses of the iteration.** In addition to `ContractionHyp` we need that exchanges change
the defect by at most `C w ε`. For the uniform law on `Ω(F, d)` the change is zero
(`SwapEquiv.prob_eq`); for the packings that pass the tests of Section 7 it is negligible
(`SwapEquiv.prob_approx`). -/
structure IterHyp (A : ApproxLaw V) (d : V → ℕ) (m B : ℕ) (C η ε : ℝ) : Prop
    extends ContractionHyp A d m B C η ε where
  two_le : 2 ≤ m
  defect_empty : A.defect ∅ = 0
  swap : ∀ T T', SwapEquiv T T' → T.size ≤ B →
    |A.defect T - A.defect T'| ≤ C * (weight A.h T * ε)

lemma IterHyp.mono (H : IterHyp A d m B C η ε) {C' : ℝ} (hC : C ≤ C') :
    IterHyp A d m B C' η ε where
  toContractionHyp := H.toContractionHyp.mono hC
  two_le := H.two_le
  defect_empty := H.defect_empty
  swap T T' h1 h2 := (H.swap T T' h1 h2).trans (by
    have := weight_nonneg (zero_le_one.trans H.one_le_h) T
    have := H.eps_nonneg
    gcongr)

section Step

variable (H : IterHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)

include H

/-- **Forward and reverse sums of the defect** agree up to `O(r h w(S') ε)` after normalization. -/
theorem swap_sum {ι : Type*} (T T' : ι → Prescription V) (s : V → Finset ι) (Z : ι → Finset V)
    {S' : Prescription V} {Y : Finset V} {a b : V} {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hT : ∀ y ∈ Yᶜ, ∀ i ∈ s y, ∀ J ∈ interiors (insert y (Z i)) m,
      SwapEquiv (T i ∪ toggle y b a J) (T' i ∪ toggle y a b J.rev) ∧
        (T i ∪ toggle y b a J).size ≤ B ∧ weight A.h (T i ∪ toggle y b a J) =
          g * ((A.h / Fintype.card V) ^ (m + 2) * ((Fintype.card V : ℝ)⁻¹) ^ (m + 1)))
    (hcount : ∀ y ∈ Yᶜ, (Fintype.card V : ℝ) / A.h ^ (m + 1) * ((s y).card * g) ≤
      r * weight A.h S') :
    |(Fintype.card V : ℝ) / A.h ^ (m + 1) * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
        ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m, A.defect (T i ∪ toggle y b a J)) -
      (Fintype.card V : ℝ) / A.h ^ (m + 1) * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
        ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
          A.defect (T' i ∪ toggle y a b J))| ≤ C * (r * (A.h * (weight A.h S' * ε))) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S'
  have hC := zero_le_one.trans H.one_le_C
  have hN := H.card_pos
  have hε := H.eps_nonneg
  set Q : ℝ := (Fintype.card V : ℝ) / A.h ^ (m + 1) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set g₁ : ℝ := (A.h / Fintype.card V) ^ (m + 2) * ((Fintype.card V : ℝ)⁻¹) ^ (m + 1) with hg₁
  have hg₁0 : 0 ≤ g₁ := by positivity
  have hnorm : Q * ((Fintype.card V : ℝ) ^ (2 * m + 1) * g₁) = A.h / Fintype.card V :=
    toggle_normalization hN.ne' hh0.ne' m
  have h1 : ∀ y ∈ Yᶜ, |Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
      (A.defect (T i ∪ toggle y b a J) - A.defect (T' i ∪ toggle y a b J.rev)))| ≤
      C * (r * (weight A.h S' * (A.h / Fintype.card V) * ε)) := by
    intro y hy
    have h2 : ∀ i ∈ s y, |∑ J ∈ interiors (insert y (Z i)) m,
        (A.defect (T i ∪ toggle y b a J) - A.defect (T' i ∪ toggle y a b J.rev))| ≤
        (Fintype.card V : ℝ) ^ (2 * m + 1) * (C * (g * g₁ * ε)) := by
      intro i hi
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * (g * g₁ * ε))
        fun J hJ => ?_).trans ?_)
      · obtain ⟨h3, h4, h5⟩ := hT y hy i hi J hJ
        have h6 := H.swap _ _ h3 h4
        rwa [h5] at h6
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_interiors_le _) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg hQ0]
    calc _ ≤ Q * (Q * ((s y).card * ((Fintype.card V : ℝ) ^ (2 * m + 1) * (C * (g * g₁ * ε))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ0) hQ0
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_))
          rw [nsmul_eq_mul]
      _ = C * ((Q * ((s y).card * g)) * (Q * ((Fintype.card V : ℝ) ^ (2 * m + 1) * g₁)) * ε) := by
          ring
      _ ≤ C * ((r * weight A.h S') * (A.h / Fintype.card V) * ε) := by
          rw [hnorm]
          have := hcount y hy
          gcongr
      _ = _ := by ring
  have h2 : Q * (Q * ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T i ∪ toggle y b a J)) -
      Q * (Q * ∑ y ∈ Yᶜ, ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        A.defect (T' i ∪ toggle y a b J)) =
      ∑ y ∈ Yᶜ, Q * (Q * ∑ i ∈ s y, ∑ J ∈ interiors (insert y (Z i)) m,
        (A.defect (T i ∪ toggle y b a J) - A.defect (T' i ∪ toggle y a b J.rev))) := by
    have h3 : ∀ y i, ∑ J ∈ interiors (insert y (Z i)) m, A.defect (T' i ∪ toggle y a b J) =
        ∑ J ∈ interiors (insert y (Z i)) m, A.defect (T' i ∪ toggle y a b J.rev) := fun y i =>
      (sum_interiors_rev _ fun J => A.defect (T' i ∪ toggle y a b J)).symm
    simp only [h3, sum_sub_distrib]
    simp only [← mul_sum, sum_sub_distrib]
    ring
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [nsmul_eq_mul]
  have h3 : ((Yᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  calc _ ≤ (Fintype.card V : ℝ) * (C * (r * (weight A.h S' * (A.h / Fintype.card V) * ε))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by field_simp

include hD hδ

/-- The constant of the edge comparison. -/
def edgeConst (m : ℕ) (C κ : ℝ) (B : ℕ) : ℝ := 2 * outerConst m C κ (pathConst m C κ B) B + C

/-- **The edge comparison** (4.15), (4.16): for two points `a, b` that are not joined to `x` by the base
or by `F` the defects of `𝒮 + xa` and `𝒮 + xb` agree up to `O(w (h/N) (η δ + ε))`. -/
theorem edge_compare {S : Prescription V} {X : Finset V} {x a b : V} {κ : ℝ} (hS : S.Proper)
    (hB : S.size + 4 * m + 8 ≤ B) (hSX : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (hpa : s(x, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs)
    (hFa : ¬A.F.Adj x a) (hFb : ¬A.F.Adj x b) (hκ : (X.card : ℝ) + 4 * m + 4 ≤ κ) :
    |A.defect (S ∪ pair s(x, a)) - A.defect (S ∪ pair s(x, b))| ≤
      edgeConst m C κ B * (weight A.h S * (A.h / Fintype.card V) * (η * δ + ε)) := by
  have H' := H.toContractionHyp
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H' hδ
  have hN := H.card_pos
  have hm : 0 < m := by have := H.two_le; omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  have hpc := pathConst_nonneg (n := m) (B := B) hC hκ0
  set g₁ : ℝ := (A.h / Fintype.card V) ^ (m + 2) * ((Fintype.card V : ℝ)⁻¹) ^ (m + 1) with hg₁
  have hg₁0 : 0 ≤ g₁ := by positivity
  -- data of one configuration
  have hdata : ∀ {a b : V}, a ∈ X → b ∈ X → x ≠ a → x ≠ b → a ≠ b → s(x, a) ∉ S.pairs →
      s(x, b) ∉ S.pairs → ∀ y ∈ Xᶜ, ∀ I ∈ interiors (insert y X) m,
      IsPath x a b I ∧ Disjoint S.pairs (toggle x a b I).pairs ∧
      (S ∪ toggle x a b I).Within (X ∪ I.points) ∧ y ∉ X ∪ I.points ∧
      weight A.h (S ∪ toggle x a b I) = weight A.h S * g₁ := by
    intro a b ha hb hxa hxb hab hpa hpb y hy I hI
    have hIp : IsPath x a b I := isPath_of_mem hI (mem_insert_of_mem hx) (mem_insert_of_mem ha)
      (mem_insert_of_mem hb) hxa hxb hab
    obtain ⟨-, -, -, hI4, hI5⟩ := mem_interiors.1 hI
    have hI4' : ∀ k, I.1 k ≠ y ∧ I.1 k ∉ X := fun k => by simpa [not_or] using hI4 k
    have hI5' : ∀ k, I.2 k ≠ y ∧ I.2 k ∉ X := fun k => by simpa [not_or] using hI5 k
    have hd := disjoint_toggle hSX hIp (fun i => (hI4' _).2) (fun i => (hI5' i).2) hpa hpb
      (Or.inl (hI4' _).2)
    refine ⟨hIp, hd, (hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
      (mem_union_left _ ha) (mem_union_left _ hb) subset_union_right), ?_,
      weight_union_toggle _ hd hIp⟩
    rw [mem_union, not_or]
    refine ⟨mem_compl.1 hy, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · obtain ⟨k, -, hk⟩ := mem_image.1 h
      exact (hI4' k).1 hk
    · obtain ⟨i, -, hi⟩ := mem_image.1 h
      exact (hI5' i).1 hi
  have hZcard : ∀ I : Interior V m, ((X ∪ I.points).card : ℝ) + 2 + 2 * m ≤ κ := by
    intro I
    have h1 : (X ∪ I.points).card ≤ X.card + (2 * m + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add_left I.card_points_le _)
    have h2 : ((X ∪ I.points).card : ℝ) ≤ X.card + (2 * m + 1) := by exact_mod_cast h1
    linarith
  have hcount : ∀ {e : Sym2 V}, e ∉ S.free → ∀ y ∈ Xᶜ, (Fintype.card V : ℝ) / A.h ^ (m + 1) *
      ((interiors (insert y X) m).card * (weight A.h S * g₁)) ≤
      1 * weight A.h (S ∪ pair e) := by
    intro e he y _
    rw [weight_union_pair _ he, one_mul]
    calc _ ≤ (Fintype.card V : ℝ) / A.h ^ (m + 1) *
          ((Fintype.card V : ℝ) ^ (2 * m + 1) * (weight A.h S * g₁)) := by
          have := card_interiors_le (m := m) (insert y X)
          gcongr
      _ = weight A.h S * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
          ((Fintype.card V : ℝ) ^ (2 * m + 1) * g₁)) := by ring
      _ = _ := by rw [hg₁, toggle_normalization hN.ne' hh0.ne']
  -- the contraction of the two toggles
  have hside : ∀ {a b : V}, a ∈ X → b ∈ X → x ≠ a → x ≠ b → a ≠ b → s(x, a) ∉ S.pairs →
      s(x, b) ∉ S.pairs → ¬A.F.Adj x b →
      |(Fintype.card V : ℝ) / A.h ^ (m + 1) * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
        ∑ y ∈ Xᶜ, ∑ I ∈ interiors (insert y X) m, ∑ J ∈ interiors (insert y (X ∪ I.points)) m,
          A.defect (S ∪ toggle x a b I ∪ toggle y b a J)) -
        1 * (A.h * A.defect (S ∪ pair s(x, a)))| ≤ outerConst m C κ (pathConst m C κ B) B *
          (1 * (A.h * (weight A.h (S ∪ pair s(x, a)) * (η * δ + ε)))) := by
    intro a b ha hb hxa hxb hab hpa hpb hFb
    have hpaf : s(x, a) ∉ S.free := fun h => hpa (mem_pairs.2 (Or.inl h))
    refine second_toggle H' hD hδ (fun I => S ∪ toggle x a b I) (fun y => interiors (insert y X) m)
      (fun I => X ∪ I.points) (g := weight A.h S * g₁) (κ := κ) hm ?_ (hSX.union (within_pair hx ha))
      ha hb hab zero_le_one hpc ?_ (by linarith) (hcount hpaf) ?_
    · have := size_union_le S (pair s(x, a))
      rw [size_pair] at this
      omega
    · intro y hy I hI
      obtain ⟨-, -, h3, h4, h5⟩ := hdata ha hb hxa hxb hab hpa hpb y hy I hI
      refine ⟨?_, h3, subset_union_left, h4, hZcard I, h5⟩
      have h1 := size_union_le S (toggle x a b I)
      have h2 := size_toggle_le x a b I
      omega
    · intro y hy
      have hyX := mem_compl.1 hy
      have h1 := path_contract H' hD hδ hm le_rfl (Nat.le_succ m)
        (S := S ∪ pair s(x, a) ∪ pair s(y, b)) (Y := insert y X) (x := x) (a := a) (b := b) (κ := κ)
        ?_ ?_ (mem_insert_of_mem hx) (mem_insert_of_mem ha) (mem_insert_of_mem hb) hxa hxb ?_ ?_
      · simp only [hFb, ite_false] at h1
        rw [weight_union_pair] at h1
        · have h2 : ∀ I : Interior V m, S ∪ toggle x a b I ∪ pair s(y, b) =
              S ∪ pair s(x, a) ∪ pair s(y, b) ∪ pathPre x a b I := fun I => by
            rw [toggle_eq, ← union_assoc', union_right_comm']
          simp only [h2, one_mul]
          exact h1
        · intro h
          exact hyX ((hSX.union (within_pair hx ha)).2 _ h _ (Sym2.mem_mk_left _ _))
      · have h1 := size_union_le (S ∪ pair s(x, a)) (pair s(y, b))
        have h2 := size_union_le S (pair s(x, a))
        rw [size_pair] at h1 h2
        omega
      · exact ((hSX.union (within_pair hx ha)).mono (subset_insert _ _)).union
          (within_pair (mem_insert_self _ _) (mem_insert_of_mem hb))
      · rw [pairs_union, pairs_union, mem_union, mem_union, not_or, not_or]
        refine ⟨⟨hpb, fun h => ?_⟩, fun h => ?_⟩
        · have h3 : s(x, b) = s(x, a) := by simpa [mem_pairs, blockPairs] using h
          exact hab (Sym2.congr_right.1 h3).symm
        · have h3 : s(x, b) = s(y, b) := by simpa [mem_pairs, blockPairs] using h
          exact hyX (Sym2.congr_left.1 h3 ▸ hx)
      · have h1 : ((insert y X).card : ℝ) ≤ X.card + 1 := by exact_mod_cast card_insert_le _ _
        linarith
  have h1 := hside ha hb hxa hxb hab hpa hpb hFb
  have h2 := hside hb ha hxb hxa hab.symm hpb hpa hFa
  -- the exchange
  have h3 := swap_sum H (fun I : Interior V m => S ∪ toggle x a b I)
    (fun I : Interior V m => S ∪ toggle x b a I.rev) (fun y => interiors (insert y X) m)
    (fun I => X ∪ I.points) (S' := S ∪ pair s(x, a)) (Y := X) (a := a) (b := b) (r := 1)
    (g := weight A.h S * g₁) zero_le_one (by positivity) (fun y hy I hI J hJ => by
      obtain ⟨-, -, h3, h4, h5⟩ := hdata ha hb hxa hxb hab hpa hpb y hy I hI
      have hJ' : J ∈ interiors (insert y X ∪ I.points) m := by rwa [insert_union]
      have hJp : IsPath y b a J := isPath_of_mem hJ (mem_insert_self _ _)
        (by simp [hb]) (by simp [ha]) (fun h => mem_compl.1 hy (h ▸ hb))
        (fun h => mem_compl.1 hy (h ▸ ha)) hab.symm
      refine ⟨edge_comparison hS hSX hx ha hb hxa hxb hab hpa hpb (mem_compl.1 hy) hI hJ', ?_, ?_⟩
      · have h6 := size_union_le (S ∪ toggle x a b I) (toggle y b a J)
        have h7 := size_union_le S (toggle x a b I)
        have h8 := size_toggle_le x a b I
        have h9 := size_toggle_le y b a J
        omega
      · rw [weight_union_toggle _ (disjoint_toggle_of_root h3 hJp h4 fun k h => ?_) hJp, h5]
        exact (mem_interiors.1 hJ).2.2.2.1 k (mem_insert_of_mem h))
    (hcount fun h => hpa (mem_pairs.2 (Or.inl h)))
  have h4 : ∀ y, ∑ I ∈ interiors (insert y X) m, ∑ J ∈ interiors (insert y (X ∪ I.points)) m,
      A.defect (S ∪ toggle x b a I.rev ∪ toggle y a b J) =
      ∑ I ∈ interiors (insert y X) m, ∑ J ∈ interiors (insert y (X ∪ I.points)) m,
        A.defect (S ∪ toggle x b a I ∪ toggle y a b J) := fun y => by
    rw [← sum_interiors_rev _ fun I => ∑ J ∈ interiors (insert y (X ∪ I.points)) m,
        A.defect (S ∪ toggle x b a I ∪ toggle y a b J)]
    simp only [points_rev]
  simp only [h4] at h3
  rw [weight_union_pair _ fun h => hpa (mem_pairs.2 (Or.inl h))] at h1 h3
  rw [weight_union_pair _ fun h => hpb (mem_pairs.2 (Or.inl h))] at h2
  set U := weight A.h S * (A.h / Fintype.card V) with hU
  have hU0 : 0 ≤ U := by positivity
  have h5 : C * (1 * (A.h * (U * ε))) ≤ C * (A.h * (U * (η * δ + ε))) := by rw [one_mul]; gcongr
  have h6 : A.h * |A.defect (S ∪ pair s(x, a)) - A.defect (S ∪ pair s(x, b))| ≤
      A.h * (edgeConst m C κ B * (U * (η * δ + ε))) := by
    rw [← abs_of_nonneg hh0.le, ← abs_mul, abs_of_nonneg hh0.le, edgeConst]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5]
  exact le_of_mul_le_mul_left h6 hh0

/-- The constant of one free pair. -/
def freeStepConst (m : ℕ) (C κ : ℝ) (B : ℕ) : ℝ :=
  edgeConst m C κ B + C * C + κ * C + C * (κ + C + B + 1)

/-- **One free pair** (4.17): `𝔡(𝒮 + xa) = (h/N) 𝔡(𝒮) + O(w (h/N) (η δ + ε))`. -/
theorem free_step {S : Prescription V} {x a : V} {κ : ℝ} (hS : S.Proper)
    (hB : S.size + 4 * m + 8 ≤ B) (hxa : x ≠ a) (hpa : s(x, a) ∉ S.pairs) (hFa : ¬A.F.Adj x a)
    (hκ : 3 * (B : ℝ) + 4 * m + 8 ≤ κ) :
    |A.defect (S ∪ pair s(x, a)) - A.h / Fintype.card V * A.defect S| ≤
      freeStepConst m C κ B * (weight A.h S * (A.h / Fintype.card V) * (η * δ + ε)) := by
  classical
  have H' := H.toContractionHyp
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H' hδ
  have hN := H.card_pos
  have hη := H.eta_nonneg
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  set e : ℝ := η * δ + ε with he
  set ρ : ℝ := A.h / Fintype.card V with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hNρ : (Fintype.card V : ℝ) * ρ = A.h := by rw [hρ]; field_simp
  set Y := insert x (insert a S.points) with hY
  have hxY : x ∈ Y := mem_insert_self _ _
  have haY : a ∈ Y := mem_insert_of_mem (mem_insert_self _ _)
  have hSY : S.Within Y := S.within_points.mono
    ((subset_insert _ _).trans (subset_insert _ _))
  have hYc : (Y.card : ℝ) ≤ 3 * B + 2 := by
    have h1 : Y.card ≤ _ := card_insert_le x (insert a S.points)
    have h2 := card_insert_le a S.points
    have h3 := card_points_le hS
    exact_mod_cast (by omega : Y.card ≤ 3 * B + 2)
  have hpaf : s(x, a) ∉ S.free := fun h => hpa (mem_pairs.2 (Or.inl h))
  have hDa : |A.defect (S ∪ pair s(x, a))| ≤ C * (weight A.h S * ρ * δ) := by
    have h1 := hD (S ∪ pair s(x, a)) ((size_union_le _ _).trans (by simp; omega))
    rwa [weight_union_pair _ hpaf] at h1
  have key : ∀ b ∈ Yᶜ, |A.defect (S ∪ pair s(x, a)) - A.defect (S ∪ pair s(x, b))| ≤
      edgeConst m C κ B * (weight A.h S * ρ * e) +
        if A.F.Adj x b then C * (weight A.h S * ρ * δ) else 0 := by
    intro b hb
    have hbY := mem_compl.1 hb
    have hec : 0 ≤ edgeConst m C κ B := by
      have := pathConst_nonneg (n := m) (B := B) hC hκ0
      unfold edgeConst outerConst
      positivity
    by_cases hF : A.F.Adj x b
    · have h1 : A.defect (S ∪ pair s(x, b)) = 0 := H.defect_zero _ fun hc =>
        hc.avoids x b (mem_pairs.2 (Or.inl (mem_union_right _ (mem_singleton_self _)))) hF
      rw [h1, sub_zero]
      simp only [hF, ite_true]
      have : 0 ≤ edgeConst m C κ B * (weight A.h S * ρ * e) := by positivity
      linarith
    · simp only [hF, ite_false, add_zero]
      refine edge_compare H hD hδ hS hB (X := insert b Y) (hSY.mono (subset_insert _ _))
        (mem_insert_of_mem hxY) (mem_insert_of_mem haY) (mem_insert_self _ _) hxa
        (fun h => hbY (h ▸ hxY)) (fun h => hbY (h ▸ haY)) hpa
        (fun h => hbY (hSY.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))) hFa hF ?_
      have h1 : ((insert b Y).card : ℝ) ≤ Y.card + 1 := by exact_mod_cast card_insert_le _ _
      linarith
  have h1 : |∑ b ∈ Yᶜ, (A.defect (S ∪ pair s(x, a)) - A.defect (S ∪ pair s(x, b)))| ≤
      (edgeConst m C κ B + C * C) * (A.h * (weight A.h S * e)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : ((Yᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    have h3 : ((Yᶜ.filter fun b => A.F.Adj x b).card : ℝ) ≤ C * η * Fintype.card V := by
      refine le_trans ?_ (H.forb_le x)
      rw [forbDeg]
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
    have hec : 0 ≤ edgeConst m C κ B := by
      have := pathConst_nonneg (n := m) (B := B) hC hκ0
      unfold edgeConst outerConst
      positivity
    calc _ ≤ Fintype.card V * (edgeConst m C κ B * (weight A.h S * ρ * e)) +
          C * η * Fintype.card V * (C * (weight A.h S * ρ * δ)) := by gcongr
      _ = edgeConst m C κ B * ((Fintype.card V * ρ) * (weight A.h S * e)) +
          C * C * ((Fintype.card V * ρ) * (weight A.h S * (η * δ))) := by ring
      _ ≤ edgeConst m C κ B * (A.h * (weight A.h S * e)) +
          C * C * (A.h * (weight A.h S * e)) := by rw [hNρ]; gcongr
      _ = _ := by ring
  have h2 := sum_free_fresh H' hD hδ (κ := κ) (by omega) hSY hxY (by linarith)
  have h3 : |(Y.card : ℝ) * A.defect (S ∪ pair s(x, a))| ≤ κ * C * (A.h * (weight A.h S * e)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h4 : ρ * δ ≤ A.h * e := by
      calc ρ * δ ≤ η * δ := mul_le_mul_of_nonneg_right H.dens_le hδ
        _ ≤ e := he1
        _ ≤ A.h * e := le_mul_of_one_le_left he0 H.one_le_h
    have h5 : (Y.card : ℝ) ≤ κ := by linarith
    calc _ ≤ κ * (C * (weight A.h S * ρ * δ)) := by gcongr
      _ = κ * C * (weight A.h S * (ρ * δ)) := by ring
      _ ≤ κ * C * (weight A.h S * (A.h * e)) := by gcongr
      _ = _ := by ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ Y)] at h1
  have h4 : |(Fintype.card V : ℝ) * A.defect (S ∪ pair s(x, a)) - A.h * A.defect S| ≤
      freeStepConst m C κ B * (A.h * (weight A.h S * e)) := by
    rw [freeStepConst]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h5 : A.defect (S ∪ pair s(x, a)) - ρ * A.defect S = (Fintype.card V : ℝ)⁻¹ *
      ((Fintype.card V : ℝ) * A.defect (S ∪ pair s(x, a)) - A.h * A.defect S) := by
    rw [hρ]; field_simp
  rw [h5, abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le)]
  calc _ ≤ (Fintype.card V : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hN.le)
    _ = _ := by rw [hρ]; ring

end Step

/-! ### The block comparison -/

lemma card_links_filter_le (p : Links V m → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 * m) := by
  have h1 : (univ.filter p).card ≤ Fintype.card V ^ (2 * m) := by
    refine (card_le_univ _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul]
  exact_mod_cast h1

/-- The normalization of a toggle with prescribed terminal mate. -/
lemma toggle_normalization' {N h : ℝ} (hN : N ≠ 0) (hh : h ≠ 0) (m : ℕ) :
    N / h ^ (m + 1) * (N ^ (2 * m) * ((h / N) ^ (m + 2) * N⁻¹ ^ (m + 1))) = h / N * N⁻¹ := by
  have h1 := toggle_normalization hN hh m
  rw [pow_succ N (2 * m)] at h1
  have h2 : N * N⁻¹ = 1 := mul_inv_cancel₀ hN
  linear_combination N⁻¹ * h1 - (N / h ^ (m + 1) * (N ^ (2 * m) * ((h / N) ^ (m + 2) *
    N⁻¹ ^ (m + 1)))) * h2

lemma pathPre_consInterior_sum (S : Prescription V) (x a b c z : V) (I : Interior V m) (e : Sym2 V) :
    S ∪ toggle x b a (consInterior c z I) ∪ pair e =
      S ∪ pair s(x, b) ∪ pair s(b, c) ∪ pair e ∪ block {x, c, z} ∪ pathPre x z a I := by
  rw [toggle_consInterior]
  simp only [← union_assoc']
  rw [union_right_comm' _ (pathPre x z a I), union_right_comm' _ (block {x, c, z})]

section BlockStep

variable (H : IterHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)

include H hD hδ

/-- The constant of the block comparison. -/
def blockCmpConst (m : ℕ) (C κ : ℝ) (B : ℕ) : ℝ :=
  outerConst m C κ (contrConst m C κ B) B +
    outerConst m C κ (pathConst (m - 1) C κ B + C * (κ + 2)) B + C

/-- **The block comparison** (4.18): if `{x, b, c}` is a new block and `a` is a fresh point, then
`h 𝔡(𝒮 + xa + xbc) = 𝔡(𝒮 + xb + bc) + O(w (h/N)² (η δ + ε))`. -/
theorem block_compare {S : Prescription V} {X : Finset V} {x a b c : V} {κ : ℝ} (hS : S.Proper)
    (hB : S.size + 4 * m + 10 ≤ B) (hSX : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (haS : ∀ v, s(v, a) ∉ S.pairs) (hpb : s(x, b) ∉ S.pairs) (hpc : s(x, c) ∉ S.pairs)
    (hpbc : s(b, c) ∉ S.pairs) (hFa : ¬A.F.Adj x a) (hFc : ¬A.F.Adj x c)
    (hκ : (X.card : ℝ) + 4 * m + 6 ≤ κ) :
    |A.h * A.defect (S ∪ pair s(x, a) ∪ block {x, b, c}) -
        A.defect (S ∪ pair s(x, b) ∪ pair s(b, c))| ≤ blockCmpConst m C κ B *
      (weight A.h S * (A.h / Fintype.card V) * (A.h / Fintype.card V) * (η * δ + ε)) := by
  classical
  have H' := H.toContractionHyp
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H' hδ
  have hN := H.card_pos
  have hm2 := H.two_le
  have hm : 0 < m := by omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  have hpa : s(x, a) ∉ S.pairs := haS x
  set ρ : ℝ := A.h / Fintype.card V with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set g₁ : ℝ := ρ ^ (m + 2) * ((Fintype.card V : ℝ)⁻¹) ^ (m + 1) with hg₁
  have hg₁0 : 0 ≤ g₁ := by positivity
  -- the index set: open chains at `x` from `a` to `c`
  set s : V → Finset (Links V m) := fun y =>
    univ.filter fun c' => Fresh (insert y X) c' ∧ IsInj c' with hs
  have hsum : ∀ (y : V) (f : Links V m → ℝ), ∑ i ∈ s y, f i = sumInj (insert y X) f :=
    fun y f => rfl
  have hdata : ∀ y ∈ Xᶜ, ∀ c' ∈ s y, IsPath x a b (ofLinks c' c) ∧
      (∀ i : Fin m, (ofLinks c' c).1 i.castSucc ∉ insert y X) ∧
      (∀ i, (ofLinks c' c).2 i ∉ insert y X) ∧
      Disjoint S.pairs (toggle x a b (ofLinks c' c)).pairs ∧ y ∉ X ∪ (ofLinks c' c).points := by
    intro y hy c' hc'
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc'
    obtain ⟨h3, h4, h5⟩ := isInj_iff.1 h2
    have e1 : ∀ i : Fin m, (ofLinks c' c).1 i.castSucc = (c' i).1 := fun i => stepR_castSucc c c' i
    have e2 : (ofLinks c' c).1 (Fin.last m) = c := stepR_last c c'
    have e3 : ∀ i, (ofLinks c' c).2 i = (c' i).2 := fun i => rfl
    have hX1 : ∀ i, (c' i).1 ∉ X := fun i h => (h1 i).1 (mem_insert_of_mem h)
    have hX2 : ∀ i, (c' i).2 ∉ X := fun i h => (h1 i).2 (mem_insert_of_mem h)
    have hP : IsPath x a b (ofLinks c' c) := by
      refine ⟨hxa, hxb, hab, fun k l => ?_, h4, fun k i => ?_, fun k => ?_, fun i =>
        ⟨fun h => hX2 i ((e3 i).symm.trans h ▸ hx), fun h => hX2 i ((e3 i).symm.trans h ▸ ha),
          fun h => hX2 i ((e3 i).symm.trans h ▸ hb)⟩⟩
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last l with ⟨j, rfl⟩ | rfl
        · rw [e1, e1]; exact fun h => by rw [h3 h]
        · rw [e1, e2]; exact fun h => absurd (h ▸ hc) (hX1 i)
        · rw [e1, e2]; exact fun h => absurd (h ▸ hc) (hX1 j)
        · exact fun _ => rfl
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · rw [e1]; exact h5 j i
        · rw [e2]; exact fun h => hX2 i (h.trans (e3 i) ▸ hc)
      · rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · rw [e1]
          exact ⟨fun h => hX1 j (h ▸ hx), fun h => hX1 j (h ▸ ha), fun h => hX1 j (h ▸ hb)⟩
        · rw [e2]; exact ⟨hxc.symm, hac.symm, hbc.symm⟩
    refine ⟨hP, fun i => by rw [e1]; exact (h1 i).1, fun i => (h1 i).2, ?_, ?_⟩
    · refine disjoint_toggle hSX hP (fun i => by rw [e1]; exact hX1 i) hX2 hpa hpb (Or.inr ⟨hm, ?_⟩)
      rw [e2]; exact ⟨hpc, hpbc⟩
    · have hyX := mem_compl.1 hy
      rw [mem_union, not_or]
      refine ⟨hyX, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · obtain ⟨k, -, hk⟩ := mem_image.1 h
        rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
        · rw [e1] at hk; exact (h1 j).1 (by rw [hk]; simp)
        · rw [e2] at hk; exact hyX (hk ▸ hc)
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        have hi' : (c' i).2 = y := hi
        exact (h1 i).2 (by rw [hi']; simp)
  have hZcard : ∀ I : Interior V m, ((X ∪ I.points).card : ℝ) + 2 + 2 * m ≤ κ := by
    intro I
    have h1 : (X ∪ I.points).card ≤ X.card + (2 * m + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add_left I.card_points_le _)
    have h2 : ((X ∪ I.points).card : ℝ) ≤ X.card + (2 * m + 1) := by exact_mod_cast h1
    linarith
  have hcount : ∀ y ∈ Xᶜ, (Fintype.card V : ℝ) / A.h ^ (m + 1) *
      ((s y).card * (weight A.h S * g₁)) ≤ weight A.h S * (ρ * (Fintype.card V : ℝ)⁻¹) := by
    intro y _
    calc _ ≤ (Fintype.card V : ℝ) / A.h ^ (m + 1) *
          ((Fintype.card V : ℝ) ^ (2 * m) * (weight A.h S * g₁)) := by
          have := card_links_filter_le (V := V) (m := m) fun c' => Fresh (insert y X) c' ∧ IsInj c'
          gcongr
      _ = weight A.h S * ((Fintype.card V : ℝ) / A.h ^ (m + 1) *
          ((Fintype.card V : ℝ) ^ (2 * m) * g₁)) := by ring
      _ = _ := by rw [hg₁, hρ, toggle_normalization' hN.ne' hh0.ne']
  -- weights of the two reduced prescriptions
  have hnf : ∀ {T : Prescription V} {u v : V}, T.Within X → u ∉ X → s(u, v) ∉ T.free :=
    fun hT hu h => hu (hT.2 _ h _ (Sym2.mem_mk_left _ _))
  have hSa : (S ∪ pair s(x, a)).Within X := hSX.union (within_pair hx ha)
  have hS1 : (S ∪ pair s(x, a) ∪ block {x, b, c}).Within X := hSa.union (within_block hx hb hc)
  have hS2 : (S ∪ pair s(x, b) ∪ pair s(b, c)).Within X :=
    (hSX.union (within_pair hx hb)).union (within_pair hb hc)
  have hblS : ({x, b, c} : Finset V) ∉ S.blocks := fun h =>
    hpb (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hxb, _, h, by simp, by simp⟩)))
  have hw1 : weight A.h (S ∪ pair s(x, a) ∪ block {x, b, c}) =
      weight A.h S * ρ * (Fintype.card V : ℝ)⁻¹ := by
    rw [weight_union_block _ (by simpa using hblS),
      weight_union_pair _ fun h => hpa (mem_pairs.2 (Or.inl h))]
  have hxbbc : s(b, c) ≠ s(x, b) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hxb h1.symm
    · exact hxc h1.symm
  have hw2 : weight A.h (S ∪ pair s(x, b) ∪ pair s(b, c)) = weight A.h S * ρ * ρ := by
    rw [weight_union_pair, weight_union_pair _ fun h => hpb (mem_pairs.2 (Or.inl h))]
    rw [free_union, mem_union, not_or]
    exact ⟨fun h => hpbc (mem_pairs.2 (Or.inl h)), by simpa using hxbbc⟩
  have hs1 : (S ∪ pair s(x, a) ∪ block {x, b, c}).size ≤ S.size + 2 := by
    have h1 := size_union_le (S ∪ pair s(x, a)) (block {x, b, c})
    have h2 := size_union_le S (pair s(x, a))
    rw [size_block] at h1; rw [size_pair] at h2; omega
  have hs2 : (S ∪ pair s(x, b) ∪ pair s(b, c)).size ≤ S.size + 2 := by
    have h1 := size_union_le (S ∪ pair s(x, b)) (pair s(b, c))
    have h2 := size_union_le S (pair s(x, b))
    rw [size_pair] at h1 h2; omega
  have hcy : ∀ y : V, ((insert y X).card : ℝ) ≤ X.card + 1 := fun y => by
    exact_mod_cast card_insert_le _ _
  -- the forward configurations
  have h1 := second_toggle H' hD hδ (fun c' => S ∪ toggle x a b (ofLinks c' c)) s
    (fun c' => X ∪ (ofLinks c' c).points) (S' := S ∪ pair s(x, a) ∪ block {x, b, c}) (Y := X)
    (a := a) (b := b) (r := 1) (g := weight A.h S * g₁) (κ := κ) (c₁ := contrConst m C κ B) hm
    (by omega) hS1 ha hb hab zero_le_one (contrConst_nonneg hC hκ0) (by
      intro y hy c' hc'
      obtain ⟨h2, -, -, h3, h4⟩ := hdata y hy c' hc'
      refine ⟨?_, (hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
        (mem_union_left _ ha) (mem_union_left _ hb) subset_union_right), subset_union_left, h4,
        hZcard _, weight_union_toggle _ h3 h2⟩
      have h5 := size_union_le S (toggle x a b (ofLinks c' c))
      have h6 := size_toggle_le x a b (ofLinks c' c)
      omega) (by linarith)
    (fun y hy => (hcount y hy).trans (le_of_eq (by rw [hw1]; ring))) (by
      intro y hy
      have hyX := mem_compl.1 hy
      have h2 := contraction H' hD hδ hm le_rfl (Nat.le_succ m)
        (S := S ∪ pair s(x, a) ∪ block {x, b, c} ∪ pair s(y, b)) (X := insert y X) (x := x) (a := a)
        (b := c) (κ := κ) ?_ ?_ (mem_insert_of_mem hx) (mem_insert_of_mem ha) (mem_insert_of_mem hc)
        hxa hxc hac (by have := hcy y; linarith)
      · rw [weight_union_pair _ (hnf hS1 hyX)] at h2
        have h3 : ∀ c' : Links V m, S ∪ toggle x a b (ofLinks c' c) ∪ pair s(y, b) =
            S ∪ pair s(x, a) ∪ block {x, b, c} ∪ pair s(y, b) ∪ chain x a c c' ∅ := fun c' => by
          rw [toggle_eq, pathPre_ofLinks]
          simp only [← union_assoc']
          rw [union_right_comm' _ (chain x a c c' ∅)]
        simp only [h3, one_mul, hsum]
        exact h2
      · have := size_union_le (S ∪ pair s(x, a) ∪ block {x, b, c}) (pair s(y, b))
        rw [size_pair] at this
        omega
      · exact (hS1.mono (subset_insert _ _)).union (within_pair (mem_insert_self _ _)
          (mem_insert_of_mem hb)))
  -- the reverse configurations
  have h2 := second_toggle H' hD hδ (fun c' => S ∪ toggle x b a (ofLinks c' c).rev) s
    (fun c' => X ∪ (ofLinks c' c).points) (S' := S ∪ pair s(x, b) ∪ pair s(b, c)) (Y := X)
    (a := b) (b := a) (r := A.h⁻¹) (g := weight A.h S * g₁) (κ := κ)
    (c₁ := pathConst (m - 1) C κ B + C * (κ + 2)) hm
    (by omega) hS2 hb ha hab.symm (by positivity) (by
      have := pathConst_nonneg (n := m - 1) (B := B) hC hκ0
      positivity) (by
      intro y hy c' hc'
      obtain ⟨h2, -, -, h3, h4⟩ := hdata y hy c' hc'
      refine ⟨?_, (hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
        (mem_union_left _ hb) (mem_union_left _ ha) (by rw [points_rev]; exact subset_union_right)),
        subset_union_left, h4, hZcard _, weight_union_toggle _ ?_ h2.rev⟩
      · have h5 := size_union_le S (toggle x b a (ofLinks c' c).rev)
        have h6 := size_toggle_le x b a (ofLinks c' c).rev
        omega
      · rw [← h2.halfSwap.pairs_eq]; exact h3) (by linarith)
    (fun y hy => (hcount y hy).trans (le_of_eq (by rw [hw2, hρ]; field_simp))) (by
      intro y hy
      have hyX := mem_compl.1 hy
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hn : 0 < n := by omega
      rw [hsum, sumInj_reverse (insert y X) c
        (fun I => A.defect (S ∪ toggle x b a I ∪ pair s(y, a)))]
      simp only [pathPre_consInterior_sum, Nat.add_sub_cancel]
      set S₂ := S ∪ pair s(x, b) ∪ pair s(b, c) ∪ pair s(y, a) with hS₂
      have hS₂w : weight A.h S₂ = weight A.h S * ρ * ρ * ρ := by
        rw [hS₂, weight_union_pair _ (hnf hS2 hyX), hw2]
      have hS₂X : S₂.Within (insert y X) := (hS2.mono (subset_insert _ _)).union
        (within_pair (mem_insert_self _ _) (mem_insert_of_mem ha))
      have hS₂s : S₂.size ≤ S.size + 3 := by
        have := size_union_le (S ∪ pair s(x, b) ∪ pair s(b, c)) (pair s(y, a))
        rw [size_pair] at this
        rw [hS₂]; omega
      -- pairs that are not used by `S₂`
      have hpS₂ : ∀ v, s(x, v) ∉ S.pairs → s(x, v) ≠ s(x, b) → s(x, v) ≠ s(b, c) →
          s(x, v) ∉ S₂.pairs := by
        intro v e1 e2 e3
        have hbp : ∀ {e e' : Sym2 V}, e ∈ (pair e').pairs → e = e' := fun h => by
          simpa [mem_pairs, blockPairs] using h
        rw [hS₂, pairs_union, pairs_union, pairs_union]
        simp only [mem_union, not_or]
        refine ⟨⟨⟨e1, fun h => e2 (hbp h)⟩, fun h => e3 (hbp h)⟩, fun h => ?_⟩
        rcases Sym2.eq_iff.1 (hbp h) with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hyX (h3 ▸ hx)
        · exact hxa h3
      have hxcS₂ : s(x, c) ∉ S₂.pairs := by
        refine hpS₂ c hpc (fun h => hbc (Sym2.congr_right.1 h).symm) fun h => ?_
        rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hxb h3
        · exact hxc h3
      have hxaS₂ : s(x, a) ∉ S₂.pairs := by
        refine hpS₂ a hpa (fun h => hab (Sym2.congr_right.1 h)) fun h => ?_
        rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact hxb h3
        · exact hxc h3
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      push_cast at hκ
      have hz : ∀ z ∈ (insert y X)ᶜ, |(Fintype.card V : ℝ) / A.h ^ (n + 1) *
          ∑ I ∈ interiors (insert z (insert y X)) n,
            A.defect (S₂ ∪ block {x, c, z} ∪ pathPre x z a I) - A.defect (S₂ ∪ block {x, c, z})| ≤
          pathConst n C κ B * (weight A.h S₂ * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε)) := by
        intro z hz
        have hzX : z ≠ y ∧ z ∉ X := by simpa [not_or] using mem_compl.1 hz
        have h3 := path_contract H' hD hδ hn (Nat.le_succ n) le_rfl
          (S := S₂ ∪ block {x, c, z}) (Y := insert z (insert y X)) (x := x) (a := z) (b := a)
          (κ := κ) ?_ ?_ (by simp [hx]) (mem_insert_self _ _) (by simp [ha])
          (fun h => hzX.2 (h ▸ hx)) hxa ?_ ?_
        · simp only [hFa, ite_false] at h3
          rwa [weight_union_block _ fun h => hxcS₂ (mem_pairs.2 (Or.inr
            (mem_blockPairs.2 ⟨hxc, _, h, by simp, by simp⟩)))] at h3
        · have := size_union_le S₂ (block {x, c, z})
          rw [size_block] at this
          omega
        · exact (hS₂X.mono (subset_insert _ _)).union (within_block (by simp [hx]) (by simp [hc])
            (mem_insert_self _ _))
        · rw [pairs_union, mem_union, not_or]
          refine ⟨hxaS₂, fun h => ?_⟩
          have h4 : a ∈ ({x, c, z} : Finset V) := by
            rcases mem_pairs.1 h with h | h
            · simp at h
            · obtain ⟨-, D, hD, -, h5⟩ := mem_blockPairs.1 h
              rw [blocks_block, mem_singleton] at hD
              exact hD ▸ h5
          simp only [mem_insert, mem_singleton] at h4
          rcases h4 with h4 | h4 | h4
          · exact hxa h4.symm
          · exact hac h4
          · exact hzX.2 (h4 ▸ ha)
        · have h4 : ((insert z (insert y X)).card : ℝ) ≤ X.card + 2 := by
            have h5 := card_insert_le z (insert y X)
            have h6 := card_insert_le y X
            exact_mod_cast (by omega : (insert z (insert y X)).card ≤ X.card + 2)
          linarith
      have h3 := sum_block_fresh H' hD hδ (S := S₂) (Y := insert y X) (κ := κ) (by omega) hS₂X
        (mem_insert_of_mem hx) (mem_insert_of_mem hc) hxc hxcS₂ hFc
        (by have := hcy y; linarith)
      have h4 : (Fintype.card V : ℝ) / A.h ^ (n + 1 + 1) * ∑ z ∈ (insert y X)ᶜ,
          ∑ I ∈ interiors (insert z (insert y X)) n,
            A.defect (S₂ ∪ block {x, c, z} ∪ pathPre x z a I) - A.h⁻¹ * A.defect S₂ =
          A.h⁻¹ * (∑ z ∈ (insert y X)ᶜ, ((Fintype.card V : ℝ) / A.h ^ (n + 1) *
            ∑ I ∈ interiors (insert z (insert y X)) n,
              A.defect (S₂ ∪ block {x, c, z} ∪ pathPre x z a I) - A.defect (S₂ ∪ block {x, c, z})) +
            (∑ z ∈ (insert y X)ᶜ, A.defect (S₂ ∪ block {x, c, z}) - A.defect S₂)) := by
        rw [sum_sub_distrib, ← mul_sum, pow_succ A.h (n + 1)]
        field_simp
        ring
      rw [h4, abs_mul, abs_of_nonneg (inv_nonneg.2 hh0.le), hw2]
      have h5 : |∑ z ∈ (insert y X)ᶜ, ((Fintype.card V : ℝ) / A.h ^ (n + 1) *
            ∑ I ∈ interiors (insert z (insert y X)) n,
              A.defect (S₂ ∪ block {x, c, z} ∪ pathPre x z a I) - A.defect (S₂ ∪ block {x, c, z}))| ≤
          pathConst n C κ B * (weight A.h S₂ * (η * δ + ε)) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hz).trans ?_)
        rw [nsmul_eq_mul]
        have h6 : (((insert y X)ᶜ).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
        have h7 := pathConst_nonneg (n := n) (B := B) hC hκ0
        have h8 := weight_nonneg hh0.le S₂
        calc _ ≤ (Fintype.card V : ℝ) * (pathConst n C κ B *
              (weight A.h S₂ * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε))) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = _ := by field_simp
      calc _ ≤ A.h⁻¹ * (pathConst n C κ B * (weight A.h S₂ * (η * δ + ε)) +
            C * (κ + 2) * (weight A.h S₂ * (η * δ + ε))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h5 h3))
              (inv_nonneg.2 hh0.le)
        _ = _ := by rw [hS₂w]; ring)
  -- the exchange
  have h3 := swap_sum H (fun c' => S ∪ toggle x a b (ofLinks c' c))
    (fun c' => S ∪ toggle x b a (ofLinks c' c).rev) s (fun c' => X ∪ (ofLinks c' c).points)
    (S' := S ∪ pair s(x, a) ∪ block {x, b, c}) (Y := X) (a := a) (b := b) (r := 1)
    (g := weight A.h S * g₁) zero_le_one (by positivity) (fun y hy c' hc' J hJ => by
      obtain ⟨h3, h4, h5, h6, h7⟩ := hdata y hy c' hc'
      have hJ' : J ∈ interiors (insert y X ∪ (ofLinks c' c).points) m := by rwa [insert_union]
      have hJp : IsPath y b a J := isPath_of_mem hJ (mem_insert_self _ _)
        (by simp [hb]) (by simp [ha]) (fun h => mem_compl.1 hy (h ▸ hb))
        (fun h => mem_compl.1 hy (h ▸ ha)) hab.symm
      refine ⟨block_comparison hS hSX hx ha hb hc hab hpa hpb hpc hpbc hm (mem_compl.1 hy) h3
        (stepR_last c c') h4 h5 hJ', ?_, ?_⟩
      · have h8 := size_union_le (S ∪ toggle x a b (ofLinks c' c)) (toggle y b a J)
        have h9 := size_union_le S (toggle x a b (ofLinks c' c))
        have h10 := size_toggle_le x a b (ofLinks c' c)
        have h11 := size_toggle_le y b a J
        omega
      · rw [weight_union_toggle _ (disjoint_toggle_of_root
          ((hSX.mono subset_union_left).union (toggle_within (mem_union_left _ hx)
            (mem_union_left _ ha) (mem_union_left _ hb) subset_union_right)) hJp h7 fun k h => ?_)
          hJp, weight_union_toggle _ h6 h3]
        exact (mem_interiors.1 hJ).2.2.2.1 k (mem_insert_of_mem h))
    (fun y hy => (hcount y hy).trans (le_of_eq (by rw [hw1]; ring)))
  rw [hw1] at h1 h3
  rw [hw2] at h2
  set U := weight A.h S * ρ * ρ with hU
  have hU0 : 0 ≤ U := by positivity
  have e1 : A.h * (weight A.h S * ρ * (Fintype.card V : ℝ)⁻¹) = U := by
    rw [hU, hρ]; field_simp
  have f1 : ∀ t : ℝ, 1 * (A.h * (weight A.h S * ρ * (Fintype.card V : ℝ)⁻¹ * t)) = U * t := fun t => by
    rw [← e1]; ring
  have f2 : ∀ t : ℝ, A.h⁻¹ * (A.h * (U * t)) = U * t := fun t => by field_simp
  have f3 : A.h⁻¹ * (A.h * A.defect (S ∪ pair s(x, b) ∪ pair s(b, c))) =
      A.defect (S ∪ pair s(x, b) ∪ pair s(b, c)) := by field_simp
  rw [f1] at h1 h3
  rw [f2, f3] at h2
  rw [one_mul] at h1
  have h5 : C * (U * ε) ≤ C * (U * (η * δ + ε)) := by gcongr
  rw [blockCmpConst]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5]

end BlockStep

/-! ### One block and the improvement of the defect bound -/

section Improve

variable (H : IterHyp A d m B C η ε) (hD : A.BoundedDefect B C δ) (hδ : 0 ≤ δ)

/-- The number of excluded points that occur in the proof. -/
def sizeConst (m B : ℕ) : ℝ := 3 * (B : ℝ) + 4 * m + 10

/-- The constant of one block. -/
def blockStepConst (m : ℕ) (C : ℝ) (B : ℕ) : ℝ :=
  blockCmpConst m C (sizeConst m B) B + 3 * freeStepConst m C (sizeConst m B) B +
    2 * C * (sizeConst m B + C)

lemma sizeConst_nonneg (m B : ℕ) : 0 ≤ sizeConst m B := by unfold sizeConst; positivity

lemma freeStepConst_nonneg (hC : 0 ≤ C) : 0 ≤ freeStepConst m C (sizeConst m B) B := by
  have h1 := sizeConst_nonneg m B
  have := pathConst_nonneg (n := m) (B := B) hC h1
  unfold freeStepConst edgeConst outerConst
  positivity

lemma blockStepConst_nonneg (hC : 0 ≤ C) : 0 ≤ blockStepConst m C B := by
  have h1 := sizeConst_nonneg m B
  have := pathConst_nonneg (n := m) (B := B) hC h1
  have := pathConst_nonneg (n := m - 1) (B := B) hC h1
  have := contrConst_nonneg (n := m) (B := B) hC h1
  have := freeStepConst_nonneg (m := m) (B := B) hC
  unfold blockStepConst blockCmpConst outerConst
  positivity

include H hD hδ

/-- **One block** (4.19): `𝔡(𝒮 + xbc) = 𝔡(𝒮) / N + O(w N⁻¹ (η δ + ε))`. -/
theorem block_step {S : Prescription V} {b₀ : Finset V} (hB : S.size + 4 * m + 10 ≤ B)
    (hcomp : Compatible A.F (S ∪ block b₀)) (hnew : b₀ ∉ S.blocks) :
    |A.defect (S ∪ block b₀) - (Fintype.card V : ℝ)⁻¹ * A.defect S| ≤
      blockStepConst m C B * (weight A.h S * (Fintype.card V : ℝ)⁻¹ * (η * δ + ε)) := by
  classical
  have H' := H.toContractionHyp
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hw := weight_nonneg hh0.le S
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H' hδ
  have hN := H.card_pos
  have hη := H.eta_nonneg
  have hκ0 := sizeConst_nonneg m B
  have hf0 := freeStepConst_nonneg (m := m) (B := B) hC
  set κ := sizeConst m B with hκ
  have hS : S.Proper := hcomp.left.proper'
  have hb₀ : b₀ ∈ (S ∪ block b₀).blocks := mem_union_right _ (mem_singleton_self _)
  obtain ⟨x, b, c, hxb, hxc, hbc, rfl⟩ := card_eq_three.1 (hcomp.packing.1 _ hb₀)
  -- the pairs of the block are new and not in `F`
  have hnp : ∀ u v : V, u ≠ v → u ∈ ({x, b, c} : Finset V) → v ∈ ({x, b, c} : Finset V) →
      s(u, v) ∉ S.pairs ∧ ¬A.F.Adj u v := by
    intro u v huv hu hv
    have h1 : s(u, v) ∈ (S ∪ block {x, b, c}).blockPairs :=
      mem_blockPairs.2 ⟨huv, _, hb₀, hu, hv⟩
    refine ⟨fun h => ?_, hcomp.avoids u v (mem_pairs.2 (Or.inr h1))⟩
    rcases mem_pairs.1 h with h | h
    · exact Finset.disjoint_left.1 hcomp.disjoint (mem_union_left _ h) h1
    · obtain ⟨-, D, hD', h2, h3⟩ := mem_blockPairs.1 h
      have h4 := hcomp.packing.2 u v huv D (mem_union_left _ hD') _ hb₀ h2 h3 hu hv
      exact hnew (h4 ▸ hD')
  obtain ⟨hpb, hFb⟩ := hnp x b hxb (by simp) (by simp)
  obtain ⟨hpc, hFc⟩ := hnp x c hxc (by simp) (by simp)
  obtain ⟨hpbc, hFbc⟩ := hnp b c hbc (by simp) (by simp)
  set e : ℝ := η * δ + ε with he
  set Ni : ℝ := (Fintype.card V : ℝ)⁻¹ with hNi
  have hNi0 : 0 ≤ Ni := inv_nonneg.2 hN.le
  have hwb : weight A.h (S ∪ block {x, b, c}) = weight A.h S * Ni := weight_union_block _ hnew
  set Y := insert x (insert b (insert c S.points)) with hY
  have hYc : (Y.card : ℝ) ≤ 3 * S.size + 3 := by
    have h1 : Y.card ≤ _ := card_insert_le x (insert b (insert c S.points))
    have h2 := card_insert_le b (insert c S.points)
    have h3 := card_insert_le c S.points
    have h4 := card_points_le hS
    exact_mod_cast (by omega : Y.card ≤ 3 * S.size + 3)
  have hsB : (S.size : ℝ) + 4 * m + 10 ≤ B := by exact_mod_cast hB
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ S.size := Nat.cast_nonneg _
  have hSY : S.Within Y := S.within_points.mono
    ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
  by_cases hex : ∃ a, a ∉ Y ∧ ¬A.F.Adj x a
  · obtain ⟨a, haY, hFa⟩ := hex
    have hxY : x ∈ Y := by simp [hY]
    have hbY : b ∈ Y := by simp [hY]
    have hcY : c ∈ Y := by simp [hY]
    have hxa : x ≠ a := fun h => haY (h ▸ hxY)
    have hab : a ≠ b := fun h => haY (h ▸ hbY)
    have hac : a ≠ c := fun h => haY (h ▸ hcY)
    have haS : ∀ v, s(v, a) ∉ S.pairs := fun v h =>
      haY (hSY.mem_of_mem_pairs h (Sym2.mem_mk_right _ _))
    set ρ : ℝ := A.h / Fintype.card V with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have h1 := block_compare H hD hδ hS (X := insert a Y) (x := x) (a := a) (b := b) (c := c)
      (κ := κ) hB (hSY.mono (subset_insert _ _)) (mem_insert_of_mem hxY) (mem_insert_self _ _)
      (mem_insert_of_mem hbY) (mem_insert_of_mem hcY) hxa hxb hxc hbc hab hac haS hpb hpc hpbc hFa
      hFc (by
        have h2 : ((insert a Y).card : ℝ) ≤ Y.card + 1 := by exact_mod_cast card_insert_le _ _
        rw [hκ, sizeConst]; linarith)
    have hκ' : 3 * (B : ℝ) + 4 * m + 8 ≤ κ := by rw [hκ, sizeConst]; linarith
    have h2 := free_step H hD hδ (S := S ∪ block {x, b, c}) (x := x) (a := a) (κ := κ) hcomp.proper'
      (by
        have := size_union_le S (block {x, b, c})
        rw [size_block] at this
        omega) hxa (by
        rw [pairs_union, mem_union, not_or]
        refine ⟨haS x, fun h => ?_⟩
        rcases mem_pairs.1 h with h | h
        · simp at h
        · obtain ⟨-, D, hD', -, h5⟩ := mem_blockPairs.1 h
          rw [blocks_block, mem_singleton] at hD'
          have h6 : a ∈ ({x, b, c} : Finset V) := hD' ▸ h5
          simp only [mem_insert, mem_singleton] at h6
          rcases h6 with h6 | h6 | h6
          · exact hxa h6.symm
          · exact hab h6
          · exact hac h6) hFa hκ'
    have h3 := free_step H hD hδ (x := x) (a := b) (κ := κ) hS (by omega) hxb hpb hFb hκ'
    have h4 := free_step H hD hδ (S := S ∪ pair s(x, b)) (x := b) (a := c) (κ := κ)
      (hS.union ⟨by simp, by simpa using hxb⟩) (by
        have := size_union_le S (pair s(x, b))
        rw [size_pair] at this
        omega) hbc (by
        rw [pairs_union, mem_union, not_or]
        refine ⟨hpbc, fun h => ?_⟩
        have h5 : s(b, c) = s(x, b) := by simpa [mem_pairs, blockPairs] using h
        rcases Sym2.eq_iff.1 h5 with ⟨h6, -⟩ | ⟨-, h6⟩
        · exact hxb h6.symm
        · exact hxc h6.symm) hFbc hκ'
    rw [union_right_comm' S (block {x, b, c}), hwb] at h2
    rw [weight_union_pair _ fun h => hpb (mem_pairs.2 (Or.inl h))] at h4
    set f := freeStepConst m C κ B with hf
    set U := weight A.h S * ρ * ρ with hU
    have hU0 : 0 ≤ U := by positivity
    have hNh : A.h * Ni = ρ := by rw [hρ, hNi, div_eq_mul_inv]
    -- multiply the first estimate by `h` and the third by `ρ`
    have g2 : |A.h * A.defect (S ∪ pair s(x, a) ∪ block {x, b, c}) -
        A.h * ρ * A.defect (S ∪ block {x, b, c})| ≤ f * (U * e) := by
      have h5 := mul_le_mul_of_nonneg_left h2 hh0.le
      rw [← abs_of_pos hh0, ← abs_mul, abs_of_pos hh0] at h5
      calc _ = _ := by congr 1; ring
        _ ≤ _ := h5
        _ = f * (weight A.h S * (A.h * Ni) * ρ * e) := by ring
        _ = _ := by rw [hNh]
    have g3 : |ρ * A.defect (S ∪ pair s(x, b)) - ρ * ρ * A.defect S| ≤ f * (U * e) := by
      have h5 := mul_le_mul_of_nonneg_left h3 hρ0
      rw [← abs_of_nonneg hρ0, ← abs_mul, abs_of_nonneg hρ0] at h5
      calc _ = _ := by congr 1; ring
        _ ≤ _ := h5
        _ = _ := by rw [hU]; ring
    have g5 : |A.h * ρ * A.defect (S ∪ block {x, b, c}) - ρ * ρ * A.defect S| ≤
        (blockCmpConst m C κ B + 3 * f) * (U * e) := by
      rw [abs_le] at h1 g2 g3 h4 ⊢
      constructor <;> nlinarith [h1.1, h1.2, g2.1, g2.2, g3.1, g3.2, h4.1, h4.2]
    have hρp : 0 < ρ := by positivity
    have g6 : A.defect (S ∪ block {x, b, c}) - Ni * A.defect S = (A.h * ρ)⁻¹ *
        (A.h * ρ * A.defect (S ∪ block {x, b, c}) - ρ * ρ * A.defect S) := by
      rw [← hNh, hNi]; field_simp
    have g7 : (A.h * ρ)⁻¹ * U = weight A.h S * Ni := by
      rw [hU, ← hNh, hNi]; field_simp
    rw [g6, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (A.h * ρ)⁻¹ * ((blockCmpConst m C κ B + 3 * f) * (U * e)) :=
          mul_le_mul_of_nonneg_left g5 (by positivity)
      _ = (blockCmpConst m C κ B + 3 * f) * ((A.h * ρ)⁻¹ * U * e) := by ring
      _ = (blockCmpConst m C κ B + 3 * f) * (weight A.h S * Ni * e) := by rw [g7]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [blockStepConst]
          have : 0 ≤ 2 * C * (sizeConst m B + C) := by positivity
          linarith
  · -- every point is excluded, so `η` is bounded below and the bound is trivial
    push Not at hex
    have h1 : (univ : Finset V) ⊆ Y ∪ univ.filter fun v => A.F.Adj x v := by
      intro v _
      by_cases hv : v ∈ Y
      · exact mem_union_left _ hv
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hex v hv⟩)
    have h2 : (Fintype.card V : ℝ) ≤ Y.card + C * η * Fintype.card V := by
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      have h4 : (Fintype.card V : ℝ) ≤ Y.card + (univ.filter fun v => A.F.Adj x v).card := by
        exact_mod_cast h3
      refine h4.trans (add_le_add le_rfl ?_)
      have h5 := H.forb_le x
      rw [forbDeg] at h5
      convert h5
    have hηN : Ni ≤ η := inv_card_le H' hδ
    have h3 : 1 ≤ (κ + C) * η := by
      have h4 : (Y.card : ℝ) ≤ κ := by rw [hκ, sizeConst]; linarith
      have h5 : 1 ≤ Y.card * Ni + C * η := by
        have h6 := mul_le_mul_of_nonneg_right h2 hNi0
        have h7 : (Fintype.card V : ℝ) * Ni = 1 := mul_inv_cancel₀ hN.ne'
        calc (1 : ℝ) = Fintype.card V * Ni := h7.symm
          _ ≤ _ := h6
          _ = Y.card * Ni + C * η * (Fintype.card V * Ni) := by ring
          _ = _ := by rw [h7, mul_one]
      have h6 : (Y.card : ℝ) * Ni ≤ κ * η := by gcongr
      linarith
    have h4 : δ ≤ (κ + C) * e := by
      calc δ = 1 * δ := (one_mul _).symm
        _ ≤ (κ + C) * η * δ := mul_le_mul_of_nonneg_right h3 hδ
        _ = (κ + C) * (η * δ) := by ring
        _ ≤ _ := by gcongr
    have h5 := hD (S ∪ block {x, b, c}) ((size_union_le _ _).trans (by simp; omega))
    have h6 := hD S (by omega)
    rw [hwb] at h5
    have h7 : |Ni * A.defect S| ≤ C * (weight A.h S * Ni * δ) := by
      rw [abs_mul, abs_of_nonneg hNi0]
      calc _ ≤ Ni * _ := mul_le_mul_of_nonneg_left h6 hNi0
        _ = _ := by ring
    have hbc0 : 0 ≤ blockCmpConst m C κ B + 3 * freeStepConst m C κ B := by
      have := pathConst_nonneg (n := m) (B := B) hC hκ0
      have := pathConst_nonneg (n := m - 1) (B := B) hC hκ0
      have := contrConst_nonneg (n := m) (B := B) hC hκ0
      unfold blockCmpConst outerConst
      positivity
    calc _ ≤ C * (weight A.h S * Ni * δ) + C * (weight A.h S * Ni * δ) :=
          (abs_sub _ _).trans (add_le_add h5 h7)
      _ = 2 * C * (weight A.h S * Ni) * δ := by ring
      _ ≤ 2 * C * (weight A.h S * Ni) * ((κ + C) * e) := by gcongr
      _ = 2 * C * (κ + C) * (weight A.h S * Ni * e) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [blockStepConst]
          linarith

/-- The constant of one improvement step, per element of the prescription. -/
def stepConst (m : ℕ) (C : ℝ) (B : ℕ) : ℝ :=
  freeStepConst m C (sizeConst m B) B + blockStepConst m C B

/-- The induction on the size of the prescription, starting from `𝔡(∅) = 0`. -/
theorem defect_le_size : ∀ (k : ℕ) (T : Prescription V), T.size = k → Compatible A.F T →
    k + 4 * m + 10 ≤ B → |A.defect T| ≤ k * stepConst m C B * (weight A.h T * (η * δ + ε)) := by
  have H' := H.toContractionHyp
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H' hδ
  have hN := H.card_pos
  have hf := freeStepConst_nonneg (m := m) (B := B) hC
  have hb := blockStepConst_nonneg (m := m) (B := B) hC
  have hκ' : 3 * (B : ℝ) + 4 * m + 8 ≤ sizeConst m B := by rw [sizeConst]; linarith
  intro k
  induction k with
  | zero =>
    intro T hT _ _
    have h1 : T = ∅ := by
      rw [size, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero] at hT
      exact Prescription.ext hT.1 hT.2
    rw [h1, H.defect_empty, abs_zero]
    simp
  | succ k ih =>
    intro T hT hcomp hB
    -- one element is removed; `r` is its weight
    have key : ∀ (S : Prescription V) (r c : ℝ), S.size = k → Compatible A.F S → 0 ≤ r →
        c ≤ stepConst m C B → weight A.h T = weight A.h S * r →
        |A.defect T - r * A.defect S| ≤ c * (weight A.h S * r * (η * δ + ε)) →
        |A.defect T| ≤ ((k + 1 : ℕ) : ℝ) * stepConst m C B * (weight A.h T * (η * δ + ε)) := by
      intro S r c hSk hSc hr hc hwT h1
      have hw := weight_nonneg hh0.le S
      have h2 := ih S hSk hSc (by omega)
      have h3 : |r * A.defect S| ≤ k * stepConst m C B * (weight A.h S * r * (η * δ + ε)) := by
        rw [abs_mul, abs_of_nonneg hr]
        calc _ ≤ r * _ := mul_le_mul_of_nonneg_left h2 hr
          _ = _ := by ring
      have h4 : c * (weight A.h S * r * (η * δ + ε)) ≤
          stepConst m C B * (weight A.h S * r * (η * δ + ε)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      have h5 := abs_add_le (A.defect T - r * A.defect S) (r * A.defect S)
      rw [sub_add_cancel] at h5
      rw [hwT]
      push_cast
      linarith
    rcases T.free.eq_empty_or_nonempty with hfe | ⟨e, he⟩
    · have h1 : T.blocks.Nonempty := by
        rw [← card_pos]
        rw [size, hfe, card_empty] at hT
        omega
      obtain ⟨b₀, hb₀⟩ := h1
      set S : Prescription V := ⟨T.blocks.erase b₀, T.free⟩ with hS
      have hTS : T = S ∪ block b₀ := by
        refine Prescription.ext ?_ ?_
        · rw [blocks_union, blocks_block, union_comm, ← insert_eq, hS, insert_erase hb₀]
        · simp [hS]
      have hnew : b₀ ∉ S.blocks := notMem_erase _ _
      have hSc : Compatible A.F S := hcomp.mono (erase_subset _ _) (Subset.refl _)
      have hSk : S.size = k := by
        have h2 := card_erase_add_one hb₀
        rw [size] at hT
        rw [hS, size]
        simp only
        omega
      refine key S (Fintype.card V : ℝ)⁻¹ (blockStepConst m C B) hSk hSc (inv_nonneg.2 hN.le)
        (by rw [stepConst]; linarith) (by rw [hTS]; exact weight_union_block _ hnew) ?_
      have h3 := block_step H hD hδ (S := S) (b₀ := b₀) (by omega) (hTS ▸ hcomp) hnew
      rwa [← hTS] at h3
    · set S : Prescription V := ⟨T.blocks, T.free.erase e⟩ with hS
      have hTS : T = S ∪ pair e := by
        refine Prescription.ext ?_ ?_
        · simp [hS]
        · rw [free_union, free_pair, union_comm, ← insert_eq, hS, insert_erase he]
      have hSc : Compatible A.F S := hcomp.mono (Subset.refl _) (erase_subset _ _)
      have hSk : S.size = k := by
        have h2 := card_erase_add_one he
        rw [size] at hT
        rw [hS, size]
        simp only
        omega
      have hnf : e ∉ S.free := notMem_erase _ _
      have hnp : e ∉ S.pairs := by
        rw [mem_pairs, not_or]
        exact ⟨hnf, fun h => Finset.disjoint_left.1 hcomp.disjoint he h⟩
      refine key S (A.h / Fintype.card V) (freeStepConst m C (sizeConst m B) B) hSk hSc
        (by positivity) (by rw [stepConst]; linarith)
        (by rw [hTS]; exact weight_union_pair _ hnf) ?_
      have hed := hcomp.proper e he
      have hea := hcomp.avoids
      clear_value S
      induction e with | _ x a =>
      have h3 := free_step H hD hδ (S := S) (x := x) (a := a) hSc.proper' (by omega)
        (by simpa using hed) hnp (hea x a (mem_pairs.2 (Or.inl he))) hκ'
      rwa [← hTS] at h3

/-- **The one-step improvement** (4.15)–(4.19): the bound `|𝔡(𝒮)| ≤ C w(𝒮) δ` for prescriptions of
size at most `B` implies the bound with `η δ + ε` in place of `δ` for prescriptions of size at most
`B' ≤ B - (4 m + 10)`. -/
theorem one_step {B' : ℕ} (hB : B' + (4 * m + 10) ≤ B) :
    A.BoundedDefect B' (B * stepConst m C B) (η * δ + ε) := by
  have hh0 : 0 < A.h := zero_lt_one.trans_le H.one_le_h
  have hC := zero_le_one.trans H.one_le_C
  obtain ⟨he1, he0, he2⟩ := eta_mul_le H.toContractionHyp hδ
  have hst : 0 ≤ stepConst m C B := by
    have hf := freeStepConst_nonneg (m := m) (B := B) hC
    have hb := blockStepConst_nonneg (m := m) (B := B) hC
    rw [stepConst]; linarith
  intro S hS
  have hw := weight_nonneg hh0.le S
  by_cases hc : Compatible A.F S
  · refine (defect_le_size H hD hδ S.size S rfl hc (by omega)).trans ?_
    have h1 : (S.size : ℝ) ≤ B := by exact_mod_cast (by omega : S.size ≤ B)
    gcongr
  · rw [H.defect_zero S hc, abs_zero]
    positivity

end Improve

/-! ### The iteration -/

/-- The hypotheses for prescriptions of size at most `B` imply those for smaller sizes. -/
lemma IterHyp.mono_size (H : IterHyp A d m B C η ε) {B' : ℕ} (hB : B' ≤ B) :
    IterHyp A d m B' C η ε :=
  { H with
    marg_free := fun S hS => H.marg_free S (hS.trans hB)
    marg_block := fun S hS => H.marg_block S (hS.trans hB)
    centred_P := fun n h0 h1 h2 S X x a b h3 => H.centred_P n h0 h1 h2 S X x a b (h3.trans hB)
    centred_M := fun n h0 h1 h2 S X x a b h3 => H.centred_M n h0 h1 h2 S X x a b (h3.trans hB)
    swap := fun T T' h1 h2 => H.swap T T' h1 (h2.trans hB) }

/-- The constant after `i` improvement steps, for prescriptions of size at most `B`. -/
def iterConst (m : ℕ) (C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => C
  | i + 1, B => iterConst m C i (B + (4 * m + 10)) + ((B + (4 * m + 10) : ℕ) : ℝ) *
      stepConst m (iterConst m C i (B + (4 * m + 10))) (B + (4 * m + 10))

lemma stepConst_nonneg (hC : 0 ≤ C) : 0 ≤ stepConst m C B := by
  have hf := freeStepConst_nonneg (m := m) (B := B) hC
  have hb := blockStepConst_nonneg (m := m) (B := B) hC
  rw [stepConst]; linarith

lemma le_iterConst (hC : 0 ≤ C) : ∀ i B, C ≤ iterConst m C i B
  | 0, _ => le_rfl
  | i + 1, B => by
    have h1 := le_iterConst hC i (B + (4 * m + 10))
    have h2 := stepConst_nonneg (m := m) (B := B + (4 * m + 10)) (hC.trans h1)
    rw [iterConst]
    have : (0 : ℝ) ≤ ((B + (4 * m + 10) : ℕ) : ℝ) *
      stepConst m (iterConst m C i (B + (4 * m + 10))) (B + (4 * m + 10)) := by positivity
    linarith

/-- **The contraction iteration** `δ ↦ η δ + ε`: after `i` steps the defect of all prescriptions of
size at most `B` is `O(w (η^i δ + i ε))`. The constant depends only on `m`, `C`, `i` and `B`. -/
theorem iterate (hδ : 0 ≤ δ) : ∀ (i B : ℕ), IterHyp A d m (B + i * (4 * m + 10)) C η ε →
    A.BoundedDefect (B + i * (4 * m + 10)) C δ →
    A.BoundedDefect B (iterConst m C i B) (η ^ i * δ + i * ε)
  | 0, B, _, hD => by simpa [iterConst] using hD
  | i + 1, B, H, hD => by
    have hsz : B + (i + 1) * (4 * m + 10) = B + (4 * m + 10) + i * (4 * m + 10) := by ring
    rw [hsz] at H hD
    have hC := zero_le_one.trans H.one_le_C
    have hη := H.eta_nonneg
    have hε := H.eps_nonneg
    have hh : 0 ≤ A.h := zero_le_one.trans H.one_le_h
    have h1 := iterate hδ i (B + (4 * m + 10)) H hD
    have hle := le_iterConst (m := m) hC i (B + (4 * m + 10))
    have H1 := (H.mono_size (Nat.le_add_right (B + (4 * m + 10)) _)).mono hle
    have hδi : 0 ≤ η ^ i * δ + i * ε := by positivity
    have h2 := one_step H1 h1 hδi le_rfl
    have hst := stepConst_nonneg (m := m) (B := B + (4 * m + 10)) (hC.trans hle)
    intro S hS
    have hw := weight_nonneg hh S
    have h3 : η * (η ^ i * δ + i * ε) + ε ≤ η ^ (i + 1) * δ + ((i + 1 : ℕ) : ℝ) * ε := by
      have h4 : η * (i * ε) ≤ 1 * (i * ε) :=
        mul_le_mul_of_nonneg_right H.eta_le_one (by positivity)
      push_cast
      rw [pow_succ']
      nlinarith
    have hcle : ((B + (4 * m + 10) : ℕ) : ℝ) *
        stepConst m (iterConst m C i (B + (4 * m + 10))) (B + (4 * m + 10)) ≤
        iterConst m C (i + 1) B := by
      rw [iterConst]; linarith [hC.trans hle]
    have hc0 : 0 ≤ iterConst m C (i + 1) B := hC.trans (le_iterConst hC _ _)
    have h0 : 0 ≤ η * (η ^ i * δ + i * ε) + ε := by positivity
    calc _ ≤ _ := h2 S hS
      _ ≤ iterConst m C (i + 1) B * (weight A.h S * (η * (η ^ i * δ + i * ε) + ε)) :=
          mul_le_mul_of_nonneg_right hcle (by positivity)
      _ ≤ _ := by gcongr

/-- **The local law** (the end of the proofs of Theorem 4.1 and Proposition 7.4). Under the hypotheses
of the iteration, if the defect bound holds with `δ = 1` (the crude bound) and `η^i ≤ ε`, then
`|ℙ(𝒮) - M(𝒮)| = O(w(𝒮) ε)` for all prescriptions of size at most `B`. -/
theorem local_law {i : ℕ} (H : IterHyp A d m (B + i * (4 * m + 10)) C η ε)
    (hD : A.BoundedDefect (B + i * (4 * m + 10)) C 1) (hi : η ^ i ≤ ε) {S : Prescription V}
    (hS : S.size ≤ B) :
    |A.P S - A.M S| ≤ (i + 1) * iterConst m C i B * (weight A.h S * ε) := by
  have hC := zero_le_one.trans H.one_le_C
  have hw := weight_nonneg (zero_le_one.trans H.one_le_h) S
  have h1 := iterate zero_le_one i B H hD S hS
  have h2 := hC.trans (le_iterConst (m := m) hC i B)
  rw [ApproxLaw.defect, mul_one] at h1
  calc _ ≤ _ := h1
    _ ≤ iterConst m C i B * (weight A.h S * (ε + i * ε)) := by gcongr
    _ = _ := by ring

end Estimates

/-! ### Verification of the hypotheses

The next theorem reduces `IterHyp` to the analytic inputs that differ between Sections 4 and 7. -/

section Interface

variable [Fintype V]

open scoped Matrix.Norms.L2Operator

/-- The constant of `iterHyp_of_law`. -/
def lawConst (m : ℕ) (c : ℝ) : ℝ := c + (c * c + c) + mainConst m c + mainConst (m - 1) c

lemma mainConst_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) : 0 ≤ mainConst n c := by
  have := chainConst_nonneg n
  unfold mainConst
  positivity

/-- **The interface.** Let `M` be a main term for the uniform law on a nonempty family `𝒬 ⊆ Ω(F, d)`.
Suppose that
* `M` has the product structure at clean steps, satisfies the marginal relations up to `O(w ε)`, is
  invariant under exchanges, and `M(∅) = 1`;
* the degrees are `h (1 + O(η))`, and the degrees of `F` are `O(η N)` and `O(ε N)`;
* the crude bound `ℙ(𝒮) = O(w(𝒮))` holds;
* all packings in `𝒬` outside a proportion `ν` satisfy `‖A / h - J / N‖ ≤ τ`, where `N τ^m = O(ε)`
  and `N^{2m+1} ν` is negligible;
* exchanges change `ℙ` by a negligible amount.

Then the hypotheses of the iteration hold. -/
theorem iterHyp_of_law {F : SimpleGraph V} {d : V → ℕ} {M : Prescription V → ℝ} {m B : ℕ}
    {h c θ η ε τ ν : ℝ} {𝒬 𝒢 : Finset (Finset (Finset V))} (hm : 2 ≤ m) (hc : 1 ≤ c) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) (hη : h⁻¹ ≤ η) (hdens : h / Fintype.card V ≤ η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθh : h⁻¹ ≤ θ ^ 4) (hθε : θ ^ (m - 5) ≤ c * ε)
    (hdeg : ∀ v, |(d v : ℝ) - h| ≤ c * η * h)
    (hFη : ∀ v, (forbDeg F v : ℝ) ≤ c * η * Fintype.card V)
    (hFε : ∀ v, (forbDeg F v : ℝ) ≤ c * ε * Fintype.card V)
    (hM : CleanFactor F h M B c θ) (hM0 : M ∅ = 1) (hMs : ∀ T T', SwapEquiv T T' → M T = M T')
    (hM1 : ∀ S : Prescription V, S.size ≤ B → ∀ i, |∑ j ∈ newNeighbours S i, M (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * M S| ≤ c * (h * (weight h S * ε)))
    (hM2 : ∀ S : Prescription V, S.size ≤ B → ∀ i j, i ≠ j → s(i, j) ∉ S.pairs → ¬F.Adj i j →
      |∑ l ∈ newThirds S i j, M (S ∪ block {i, j, l}) - (M S - M (S ∪ pair s(i, j)))| ≤
        c * (weight h S * ε))
    (h𝒬 : 𝒬 ⊆ host F d) (hne : 𝒬.Nonempty)
    (hcrude : ∀ S : Prescription V, S.size ≤ B → prob F 𝒬 S ≤ c * weight h S)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : ∀ P ∈ 𝒬, P ∈ 𝒢 → ‖centredMatrix h F P‖ ≤ τ)
    (hτε : Fintype.card V * τ ^ m ≤ c * ε) (hν0 : 0 ≤ ν)
    (hν : ((𝒬 \ 𝒢).card : ℝ) ≤ ν * 𝒬.card)
    (hνε : ∀ S : Prescription V, S.size ≤ B →
      (Fintype.card V : ℝ) ^ (2 * m + 1) * ν ≤ c * (weight h S * ε))
    (hswap : ∀ T T' : Prescription V, SwapEquiv T T' → T.size ≤ B →
      |prob F 𝒬 T - prob F 𝒬 T'| ≤ c * (weight h T * ε)) :
    IterHyp (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V) d m B (lawConst m c) η ε := by
  have hh0 : 0 < h := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hη0 : 0 ≤ η := (inv_nonneg.2 hh0.le).trans hη
  have hmc := mainConst_nonneg (n := m) hc0
  have hmc' := mainConst_nonneg (n := m - 1) hc0
  have hle : c ≤ lawConst m c := by
    have : 0 ≤ c * c + c := by positivity
    unfold lawConst; linarith
  have hw : ∀ S : Prescription V, 0 ≤ weight h S := fun S => weight_nonneg hh0.le S
  have hdef : ∀ S, (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S = prob F 𝒬 S - M S := fun S => rfl
  refine ⟨⟨hc.trans hle, hh, hhN, hη, hdens, hη1, hε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm, ?_, ?_⟩
  · exact fun v => (hdeg v).trans (by gcongr)
  · exact fun v => (hFη v).trans (by gcongr)
  · intro S hS
    rw [hdef, prob_of_not_compatible h𝒬 hS, hM.zero S hS, sub_zero]
  · intro S hS i
    have h1 := hM1 S hS i
    have h2 := prob_marginal_free h𝒬 S i
    have h3 : ∑ j ∈ newNeighbours S i, (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ pair s(i, j)) -
        ((d i : ℝ) - S.fdeg i) * (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S =
        -(∑ j ∈ newNeighbours S i, M (S ∪ pair s(i, j)) - ((d i : ℝ) - S.fdeg i) * M S) := by
      simp only [hdef]
      rw [sum_sub_distrib, h2]; ring
    rw [h3, abs_neg]
    have := hw S
    exact h1.trans (by gcongr)
  · intro S hS i j hij hp hF
    have h1 := hM2 S hS i j hij hp hF
    have h2 := prob_marginal_block h𝒬 S hij hp hF
    have h3 : ∑ l ∈ newThirds S i j,
          (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ block {i, j, l}) -
        ((⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S -
          (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ pair s(i, j))) =
        -(∑ l ∈ newThirds S i j, M (S ∪ block {i, j, l}) - (M S - M (S ∪ pair s(i, j)))) := by
      simp only [hdef]
      rw [sum_sub_distrib, h2]; ring
    rw [h3, abs_neg]
    have := hw S
    exact h1.trans (by gcongr)
  · intro n hn hnm hmn S X x a b hB _ _ _ _ _ _ _
    have hSB : S.size ≤ B := by omega
    have h1 := centred_prob_bound (n := n) h𝒬 hne hh hhN hτ0 hτ hν S X x a b
    have h2 : (Fintype.card V : ℝ) * τ ^ (n + 1) ≤ c * ε :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0 hτ1 hmn) hN.le).trans hτε
    have h3 : (Fintype.card V : ℝ) ^ (2 * n + 1) * ν ≤ c * (weight h S * ε) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by omega)) hν0).trans (hνε S hSB)
    have h4 := hcrude S hSB
    have h5 := hw S
    calc _ ≤ _ := h1
      _ ≤ c * ε * (c * weight h S) + c * (weight h S * ε) :=
          add_le_add (mul_le_mul h2 h4 (prob_nonneg _ _ _) (by positivity)) h3
      _ = (c * c + c) * (weight h S * ε) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lawConst; linarith
  · intro n hn hnm hmn S X x a b hB hS hx ha hb _ _ hab
    have h1 := centred_main_bound (m := n) hM hc hθ0 hθ1 hh hhN hθh hε
      ((pow_le_pow_of_le_one hθ0 hθ1 (by omega)).trans hθε) hFε hn hB hS hx ha hb hab
    have h5 := hw S
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h6 : 0 ≤ c * c + c := by positivity
    rcases Nat.lt_or_ge n m with h7 | h7
    · obtain rfl : n = m - 1 := by omega
      unfold lawConst; linarith
    · obtain rfl : n = m := by omega
      unfold lawConst; linarith
  · rw [hdef, prob_empty hne, hM0, sub_self]
  · intro T T' hT hTB
    rw [hdef, hdef, hMs T T' hT, sub_sub_sub_cancel_right]
    have := hw T
    exact (hswap T T' hT hTB).trans (by gcongr)

/-- **The conclusion of the interface.** Under the hypotheses of `iterHyp_of_law` for prescriptions of
size at most `B + i (4 m + 10)`, and if `η^i ≤ ε`, the probabilities are `M(𝒮) + O(w(𝒮) ε)` for all
prescriptions of size at most `B`. -/
theorem local_law_of_iterHyp {F : SimpleGraph V} {d : V → ℕ} {M : Prescription V → ℝ} {m B i : ℕ}
    {h c θ η ε : ℝ} {𝒬 : Finset (Finset (Finset V))} (hc : 1 ≤ c)
    (hM : CleanFactor F h M (B + i * (4 * m + 10)) c θ)
    (hcrude : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) → prob F 𝒬 S ≤ c * weight h S)
    (H : IterHyp (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V) d m (B + i * (4 * m + 10)) (lawConst m c) η ε)
    (hi : η ^ i ≤ ε) {S : Prescription V} (hS : S.size ≤ B) :
    |prob F 𝒬 S - M S| ≤
      (i + 1) * iterConst m (lawConst m c + 2 * c) i B * (weight h S * ε) := by
  have hc0 : 0 ≤ c := by linarith
  have hh : 0 ≤ h := zero_le_one.trans H.one_le_h
  have h1 : (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).BoundedDefect (B + i * (4 * m + 10)) (c + c) 1 :=
    ApproxLaw.boundedDefect_of_crude
      (fun T hT => by rw [abs_of_nonneg (prob_nonneg _ _ _)]; exact hcrude T hT)
      (hM.dominated hh).bound
  have h2 : 0 ≤ lawConst m c := zero_le_one.trans H.one_le_C
  exact local_law (H.mono (by linarith)) (h1.mono (by linarith) hh zero_le_one) hi hS

end Interface

end StsV4.Local

end
