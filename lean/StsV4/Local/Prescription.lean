module

public import StsV4.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

/-!
# Prescriptions, approximate laws and chain sums

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The engine shared by Sections 4 and 7 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760). Everything here is exact; all estimates are left to `Local/Toggles` and
`Local/Contraction`. Section 4 is the case `F = ⊥`.

**Prescriptions and laws.**
* `Prescription`, `Compatible F S`, `CompatibleWith F d S`, `weight h S`.
* `mainTerm F d S` is `M(𝒮)` of (4.4) and (7.2); `hatMainTerm d S` is `M̂(𝒮)` of (4.4).
* `host F d` is the class `Ω(F, d)`; `prob F 𝒬 S` is the probability of `𝒮` for the uniform law on a
  family `𝒬` of packings (all of `Ω(F, d)`, or the part that passes the tests of Section 7).
* `prob_marginal_free`, `prob_marginal_block`: the exact marginal relations of Lemma 4.2.
* `mainTerm_union_free`, `mainTerm_union_block`: the factor of one more pair or block in `M`.

**Chains.** An open chain with `ℓ = m + 1` free steps has `m` links `c i = (u_{2i+1}, u_{2i+2})`.
* `sumInj_eq`: sums over injective chains are unrestricted sums minus sums with repetitions, and
  `sumInj_centred_defect` is the decomposition at the end of the proof of Proposition 4.7.
* `chainSum_eq_matrix`: an unrestricted sum is an entry of a matrix product.
* `word_empty_eq`: the inclusion-exclusion over dummy steps.
* `sumUnr_centred_prob`: the unrestricted centred sum of the exact probabilities is the mean of an
  entry of `T Q T Q ⋯ Q T`, `T = A / h - J / N`.
* `exists_repeat`, `card_links_add_one_le`, `card_seqs_links_le`, `repeat_exponent`: the
  combinatorics of repeated points behind (4.14).
* `compatible_union_chain`, `weight_union_chain`: injective chains with fresh interior.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Local

open Finset

/-! ### Prescriptions -/

/-- A prescription: a set of triangles that have to be blocks and a set of pairs that have to be
free. -/
@[ext] structure Prescription (V : Type*) where
  /-- the prescribed blocks -/
  blocks : Finset (Finset V)
  /-- the prescribed free pairs -/
  free : Finset (Sym2 V)

variable {V : Type*} [DecidableEq V]

/-- The pairs of different points of `b`. -/
def pairsOf (b : Finset V) : Finset (Sym2 V) := b.sym2.filter fun e => ¬e.IsDiag

@[simp] lemma mk_mem_pairsOf {b : Finset V} {u v : V} :
    s(u, v) ∈ pairsOf b ↔ (u ∈ b ∧ v ∈ b) ∧ u ≠ v := by
  simp [pairsOf]

namespace Prescription

/-- The number of prescribed blocks and free pairs. -/
def size (S : Prescription V) : ℕ := S.blocks.card + S.free.card

/-- The pairs covered by the prescribed blocks. -/
def blockPairs (S : Prescription V) : Finset (Sym2 V) := S.blocks.biUnion pairsOf

/-- The edges of the graph `Γ` of all pairs that are used by `S`. -/
def pairs (S : Prescription V) : Finset (Sym2 V) := S.free ∪ S.blockPairs

/-- The degree `f_v` of `v` in the graph of the prescribed free pairs. -/
def fdeg (S : Prescription V) (v : V) : ℕ := (S.free.filter fun e => v ∈ e).card

/-- The degree `g_v` of `v` in `Γ`. -/
def gdeg (S : Prescription V) (v : V) : ℕ := (S.pairs.filter fun e => v ∈ e).card

/-- The empty prescription. -/
instance : EmptyCollection (Prescription V) := ⟨⟨∅, ∅⟩⟩

/-- Joint prescription; an event that occurs in both parts is counted once. -/
instance : Union (Prescription V) := ⟨fun S T => ⟨S.blocks ∪ T.blocks, S.free ∪ T.free⟩⟩

/-- The prescription of one free pair. -/
def pair (e : Sym2 V) : Prescription V := ⟨∅, {e}⟩

/-- The prescription of one block. -/
def block (b : Finset V) : Prescription V := ⟨{b}, ∅⟩

@[simp] lemma blocks_empty : (∅ : Prescription V).blocks = ∅ := rfl
@[simp] lemma free_empty : (∅ : Prescription V).free = ∅ := rfl
@[simp] lemma blocks_union (S T : Prescription V) : (S ∪ T).blocks = S.blocks ∪ T.blocks := rfl
@[simp] lemma free_union (S T : Prescription V) : (S ∪ T).free = S.free ∪ T.free := rfl
@[simp] lemma blocks_pair (e : Sym2 V) : (pair e).blocks = ∅ := rfl
@[simp] lemma free_pair (e : Sym2 V) : (pair e).free = {e} := rfl
@[simp] lemma blocks_block (b : Finset V) : (block b).blocks = {b} := rfl
@[simp] lemma free_block (b : Finset V) : (block b).free = ∅ := rfl

lemma mem_blockPairs {S : Prescription V} {u v : V} :
    s(u, v) ∈ S.blockPairs ↔ u ≠ v ∧ ∃ b ∈ S.blocks, u ∈ b ∧ v ∈ b := by
  simp only [blockPairs, mem_biUnion, mk_mem_pairsOf]
  exact ⟨fun ⟨b, hb, h, hne⟩ => ⟨hne, b, hb, h⟩, fun ⟨hne, b, hb, h⟩ => ⟨b, hb, h, hne⟩⟩

lemma mem_pairs {S : Prescription V} {e : Sym2 V} :
    e ∈ S.pairs ↔ e ∈ S.free ∨ e ∈ S.blockPairs := mem_union

/-- All points of `S` belong to the set `X`. -/
def Within (S : Prescription V) (X : Finset V) : Prop :=
  (∀ b ∈ S.blocks, ∀ v ∈ b, v ∈ X) ∧ ∀ e ∈ S.free, ∀ v ∈ e, v ∈ X

end Prescription

open Prescription

/-- `S` is compatible with the forbidden graph `F`: it consists of triangles and proper pairs, no
pair is used twice, and no pair of `F` is used. -/
structure Compatible (F : SimpleGraph V) (S : Prescription V) : Prop where
  packing : IsPacking S.blocks
  proper : ∀ e ∈ S.free, ¬e.IsDiag
  disjoint : Disjoint S.free S.blockPairs
  avoids : ∀ u v, s(u, v) ∈ S.pairs → ¬F.Adj u v

/-- `S` is compatible with the forbidden graph `F` and the degree list `d`. -/
def CompatibleWith (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) : Prop :=
  Compatible F S ∧ ∀ v, S.fdeg v ≤ d v

lemma compatible_empty (F : SimpleGraph V) : Compatible F (∅ : Prescription V) where
  packing := ⟨by simp, by simp⟩
  proper := by simp
  disjoint := by simp
  avoids u v h := by simp [mem_pairs, mem_blockPairs] at h

lemma Compatible.mono {F : SimpleGraph V} {S T : Prescription V} (h : Compatible F T)
    (hb : S.blocks ⊆ T.blocks) (hf : S.free ⊆ T.free) : Compatible F S := by
  have h1 : S.blockPairs ⊆ T.blockPairs := biUnion_subset_biUnion_of_subset_left _ hb
  exact ⟨⟨fun b h' => h.packing.1 b (hb h'), fun u v huv b h1 b' h2 =>
    h.packing.2 u v huv b (hb h1) b' (hb h2)⟩, fun e he => h.proper e (hf he),
    h.disjoint.mono hf h1, fun u v huv => h.avoids u v (union_subset_union hf h1 huv)⟩

lemma Compatible.left {F : SimpleGraph V} {S T : Prescription V} (h : Compatible F (S ∪ T)) :
    Compatible F S := h.mono subset_union_left subset_union_left

lemma Compatible.right {F : SimpleGraph V} {S T : Prescription V} (h : Compatible F (S ∪ T)) :
    Compatible F T := h.mono subset_union_right subset_union_right

/-! ### Weights and main terms -/

section Laws

variable [Fintype V]

/-- The weight `w(𝒮) = (h / N)^{|E|} N^{-|ℬ|}`. -/
noncomputable def weight (h : ℝ) (S : Prescription V) : ℝ :=
  (h / Fintype.card V) ^ S.free.card * ((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card

@[simp] lemma weight_empty (h : ℝ) : weight h (∅ : Prescription V) = 1 := by simp [weight]

lemma weight_nonneg {h : ℝ} (hh : 0 ≤ h) (S : Prescription V) : 0 ≤ weight h S := by
  unfold weight; positivity

lemma weight_union {h : ℝ} {S T : Prescription V} (hb : Disjoint S.blocks T.blocks)
    (hf : Disjoint S.free T.free) : weight h (S ∪ T) = weight h S * weight h T := by
  simp only [weight, blocks_union, free_union, card_union_of_disjoint hb, card_union_of_disjoint hf,
    pow_add]
  ring

/-- The sum `D = ∑ d_v` of the degree list. -/
def degSum (d : V → ℕ) : ℝ := ∑ v, (d v : ℝ)

open Classical in
/-- The main term `M(𝒮) = N^{-|ℬ|} D^{-|E|} ∏_v (d_v)_{f_v}` for compatible `𝒮`, and `0` otherwise. -/
noncomputable def mainTerm (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) : ℝ :=
  if Compatible F S then
    ((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card * ((degSum d)⁻¹) ^ S.free.card *
      ∏ v, ((d v).descFactorial (S.fdeg v) : ℝ)
  else 0

lemma mainTerm_of_compatible {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V}
    (h : Compatible F S) : mainTerm F d S =
      ((Fintype.card V : ℝ)⁻¹) ^ S.blocks.card * ((degSum d)⁻¹) ^ S.free.card *
        ∏ v, ((d v).descFactorial (S.fdeg v) : ℝ) := by
  simp only [mainTerm, h, ite_eq_left]

lemma mainTerm_of_not_compatible {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V}
    (h : ¬Compatible F S) : mainTerm F d S = 0 := by
  simp only [mainTerm, h, ite_eq_right, not_false_iff]

@[simp] lemma mainTerm_empty (F : SimpleGraph V) (d : V → ℕ) :
    mainTerm F d (∅ : Prescription V) = 1 := by
  rw [mainTerm_of_compatible (compatible_empty F)]
  simp [fdeg]

/-- `M` vanishes unless `𝒮` is compatible with `F` and `d`. -/
lemma mainTerm_eq_zero {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V}
    (h : ¬CompatibleWith F d S) : mainTerm F d S = 0 := by
  by_cases h1 : Compatible F S
  · have h2 : ∃ v, d v < S.fdeg v := by
      by_contra h3
      push Not at h3
      exact h ⟨h1, h3⟩
    obtain ⟨v, hv⟩ := h2
    rw [mainTerm_of_compatible h1, prod_eq_zero (mem_univ v), mul_zero]
    exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 hv
  · exact mainTerm_of_not_compatible h1

/-! The second-order correction of Section 4. -/

/-- The mean degree `h = D / N`. -/
noncomputable def meanDeg (d : V → ℕ) : ℝ := degSum d / Fintype.card V

/-- `𝖵 = ∑ (d_v - h)²`. -/
noncomputable def degVar (d : V → ℕ) : ℝ := ∑ v, ((d v : ℝ) - meanDeg d) ^ 2

/-- `β = 𝖵 / D`. -/
noncomputable def betaOf (d : V → ℕ) : ℝ := degVar d / degSum d

/-- `γ = -1/4 - β / (2 h)`. -/
noncomputable def gammaOf (d : V → ℕ) : ℝ := -1 / 4 - betaOf d / (2 * meanDeg d)

/-- `s_v = d_v - f_v - h`. -/
noncomputable def resid (d : V → ℕ) (S : Prescription V) (v : V) : ℝ :=
  (d v : ℝ) - S.fdeg v - meanDeg d

/-- The number `#K₃(Γ)` of triangles of `Γ`. -/
def triangles (S : Prescription V) : ℕ :=
  ((univ.powersetCard 3).filter fun T : Finset V => pairsOf T ⊆ S.pairs).card

/-- The sum of `s_u s_v` over the edges `uv` of `Γ`. -/
noncomputable def edgeSum (s : V → ℝ) (E : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E, Sym2.lift ⟨fun u v => s u * s v, fun u v => mul_comm (s u) (s v)⟩ e

/-- The correction `Ψ(𝒮)` of (4.4). -/
noncomputable def psi (d : V → ℕ) (S : Prescription V) : ℝ :=
  gammaOf d * (∑ v, resid d S v ^ 2 - degVar d) + S.free.card / 2 +
    ((S.free.card : ℝ) ^ 2 - S.free.card * betaOf d ^ 2) / meanDeg d +
    (3 / 2 - meanDeg d) * S.blocks.card + (∑ v, ((S.gdeg v).choose 2 : ℝ)) / 2 - triangles S -
    (∑ v, (S.gdeg v : ℝ) * resid d S v) / 2 - edgeSum (resid d S) S.pairs / meanDeg d

/-- The refined main term `M̂(𝒮) = M(𝒮) (1 + Ψ(𝒮) / N)` of Section 4. -/
noncomputable def hatMainTerm (d : V → ℕ) (S : Prescription V) : ℝ :=
  mainTerm ⊥ d S * (1 + psi d S / Fintype.card V)

lemma pairs_empty : (∅ : Prescription V).pairs = ∅ := by
  simp [Prescription.pairs, Prescription.blockPairs]

@[simp] lemma psi_empty (d : V → ℕ) : psi d (∅ : Prescription V) = 0 := by
  have h1 : triangles (∅ : Prescription V) = 0 := by
    rw [triangles, card_eq_zero, filter_eq_empty_iff]
    intro T hT h
    obtain ⟨u, v, w, huv, -, -, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hT).2
    have h2 : s(u, v) ∈ pairsOf {u, v, w} := by simp [huv]
    have h3 := h h2
    rw [pairs_empty] at h3
    exact absurd h3 (notMem_empty _)
  simp [psi, h1, pairs_empty, Prescription.gdeg, edgeSum, resid, Prescription.fdeg, degVar]

@[simp] lemma hatMainTerm_empty (d : V → ℕ) : hatMainTerm d (∅ : Prescription V) = 1 := by
  simp [hatMainTerm]

/-- `M` depends only on the numbers of blocks and pairs, the degrees `f_v` and compatibility. This
is what a pair of toggles preserves (Lemma 4.5). -/
lemma mainTerm_congr {F : SimpleGraph V} {d : V → ℕ} {S T : Prescription V}
    (hc : Compatible F S ↔ Compatible F T) (hb : S.blocks.card = T.blocks.card)
    (hf : S.free.card = T.free.card) (hd : ∀ v, S.fdeg v = T.fdeg v) :
    mainTerm F d S = mainTerm F d T := by
  by_cases h : Compatible F S
  · rw [mainTerm_of_compatible h, mainTerm_of_compatible (hc.1 h), hb, hf]
    simp only [hd]
  · rw [mainTerm_of_not_compatible h, mainTerm_of_not_compatible fun h' => h (hc.2 h')]

/-- `M̂` depends only on `Γ`, the degrees `f_v`, the numbers of blocks and pairs, and
compatibility. -/
lemma hatMainTerm_congr {d : V → ℕ} {S T : Prescription V}
    (hc : Compatible ⊥ S ↔ Compatible ⊥ T) (hb : S.blocks.card = T.blocks.card)
    (hf : S.free.card = T.free.card) (hd : ∀ v, S.fdeg v = T.fdeg v) (hp : S.pairs = T.pairs) :
    hatMainTerm d S = hatMainTerm d T := by
  have h1 : resid d S = resid d T := by funext v; simp only [resid, hd]
  have h2 : ∀ v, S.gdeg v = T.gdeg v := fun v => by simp only [Prescription.gdeg, hp]
  have h3 : triangles S = triangles T := by simp only [triangles, hp]
  simp only [hatMainTerm, mainTerm_congr hc hb hf hd, psi, h1, h2, h3, hb, hf, hp]

/-- One more block multiplies `M` by `1 / N`. -/
lemma mainTerm_union_block {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V} {b : Finset V}
    (h : Compatible F (S ∪ block b)) (hb : b ∉ S.blocks) :
    mainTerm F d (S ∪ block b) = mainTerm F d S / Fintype.card V := by
  have h1 : (S ∪ block b).free = S.free := by simp
  have h2 : (S ∪ block b).blocks.card = S.blocks.card + 1 := by
    rw [blocks_union, blocks_block, card_union_of_disjoint (disjoint_singleton_right.2 hb),
      card_singleton]
  have h3 : ∀ v, (S ∪ block b).fdeg v = S.fdeg v := fun v => by simp only [fdeg, h1]
  rw [mainTerm_of_compatible h, mainTerm_of_compatible h.left, h1, h2, pow_succ]
  simp only [h3]
  ring

lemma cast_descFactorial_succ (n k : ℕ) :
    (n.descFactorial (k + 1) : ℝ) = ((n : ℝ) - k) * n.descFactorial k := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt k n with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

/-- One more free pair `uv` multiplies `M` by `r_u r_v / D`, where `r = d - f`. -/
lemma mainTerm_union_free {F : SimpleGraph V} {d : V → ℕ} {S : Prescription V} {u v : V}
    (h : Compatible F (S ∪ pair s(u, v))) (he : s(u, v) ∉ S.free) :
    mainTerm F d (S ∪ pair s(u, v)) =
      mainTerm F d S * (((d u : ℝ) - S.fdeg u) * ((d v : ℝ) - S.fdeg v) / degSum d) := by
  have huv : u ≠ v := fun h1 => h.proper s(u, v) (by simp) (by simp [h1])
  have h1 : (S ∪ pair s(u, v)).free.card = S.free.card + 1 := by
    rw [free_union, free_pair, card_union_of_disjoint (disjoint_singleton_right.2 he),
      card_singleton]
  have h2 : (S ∪ pair s(u, v)).blocks = S.blocks := by simp
  have h3 : ∀ w, ((d w).descFactorial ((S ∪ pair s(u, v)).fdeg w) : ℝ) =
      (if w = u then (d w : ℝ) - S.fdeg w else 1) * (if w = v then (d w : ℝ) - S.fdeg w else 1) *
        (d w).descFactorial (S.fdeg w) := by
    intro w
    have h4 : (S ∪ pair s(u, v)).fdeg w =
        S.fdeg w + if w = u ∨ w = v then 1 else 0 := by
      simp only [fdeg, free_union, free_pair, filter_union, filter_singleton, Sym2.mem_iff]
      split_ifs with h5
      · rw [card_union_of_disjoint (disjoint_singleton_right.2 fun h6 => he (mem_filter.1 h6).1),
          card_singleton]
      · simp
    rw [h4]
    by_cases hu : w = u
    · have hv : w ≠ v := fun h5 => huv (hu.symm.trans h5)
      simp only [hu, true_or, ite_true, cast_descFactorial_succ, huv, ite_false, mul_one]
    · by_cases hv : w = v
      · simp only [hv, or_true, ite_true, cast_descFactorial_succ, huv.symm, ite_false, one_mul]
      · simp only [hu, hv, or_false, ite_false, add_zero, one_mul]
  rw [mainTerm_of_compatible h, mainTerm_of_compatible h.left, h1, h2, prod_congr rfl fun w _ => h3 w,
    prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ u, prod_ite_eq' univ v]
  simp only [mem_univ, ite_true, pow_succ]
  ring

/-! ### The exact law -/

/-- The free leave of a packing: the pairs outside `F` that are not covered. -/
def freeLeave (F : SimpleGraph V) (P : Finset (Finset V)) : SimpleGraph V where
  Adj u v := (leaveGraph P).Adj u v ∧ ¬F.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
/-- The degree of `v` in the free leave. -/
noncomputable def freeDeg (F : SimpleGraph V) (P : Finset (Finset V)) (v : V) : ℕ :=
  (univ.filter fun w => (freeLeave F P).Adj v w).card

open Classical in
/-- The class `Ω(F, d)`: packings that use no pair of `F` and whose free leave has the degree
list `d`. -/
noncomputable def host (F : SimpleGraph V) (d : V → ℕ) : Finset (Finset (Finset V)) :=
  univ.filter fun P => IsPacking P ∧ F ≤ leaveGraph P ∧ ∀ v, freeDeg F P v = d v

lemma mem_host {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} :
    P ∈ host F d ↔ IsPacking P ∧ F ≤ leaveGraph P ∧ ∀ v, freeDeg F P v = d v := by
  simp [host]

/-- The packing `P` satisfies the prescription `S`. -/
def Holds (F : SimpleGraph V) (P : Finset (Finset V)) (S : Prescription V) : Prop :=
  S.blocks ⊆ P ∧ ∀ e ∈ S.free, e ∈ (freeLeave F P).edgeSet

open Classical in
/-- The indicator of the event that `P` satisfies `S`. -/
noncomputable def ind (F : SimpleGraph V) (P : Finset (Finset V)) (S : Prescription V) : ℝ :=
  if Holds F P S then 1 else 0

/-- The probability of `S` for the uniform law on the family `𝒬` of packings. -/
noncomputable def prob (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V)))
    (S : Prescription V) : ℝ := (∑ P ∈ 𝒬, ind F P S) / 𝒬.card

lemma ind_of_holds {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (h : Holds F P S) : ind F P S = 1 := by simp only [ind, h, ite_true]

lemma ind_of_not_holds {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (h : ¬Holds F P S) : ind F P S = 0 := by simp only [ind, h, ite_false]

lemma holds_union {F : SimpleGraph V} {P : Finset (Finset V)} {S T : Prescription V} :
    Holds F P (S ∪ T) ↔ Holds F P S ∧ Holds F P T := by
  simp only [Holds, blocks_union, free_union, union_subset_iff, mem_union, or_imp, forall_and]
  tauto

lemma ind_union (F : SimpleGraph V) (P : Finset (Finset V)) (S T : Prescription V) :
    ind F P (S ∪ T) = ind F P S * ind F P T := by
  by_cases h1 : Holds F P S
  · by_cases h2 : Holds F P T
    · rw [ind_of_holds h1, ind_of_holds h2, ind_of_holds (holds_union.2 ⟨h1, h2⟩), one_mul]
    · rw [ind_of_not_holds h2, ind_of_not_holds fun h => h2 (holds_union.1 h).2, mul_zero]
  · rw [ind_of_not_holds h1, ind_of_not_holds fun h => h1 (holds_union.1 h).1, zero_mul]

lemma holds_pair {F : SimpleGraph V} {P : Finset (Finset V)} {u v : V} :
    Holds F P (pair s(u, v)) ↔ (freeLeave F P).Adj u v := by simp [Holds]

lemma holds_block {F : SimpleGraph V} {P : Finset (Finset V)} {b : Finset V} :
    Holds F P (block b) ↔ b ∈ P := by simp [Holds]

/-- A prescription that holds in a packing avoiding `F` is compatible. -/
lemma Holds.compatible {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (h : Holds F P S) (hP : IsPacking P) (hF : F ≤ leaveGraph P) : Compatible F S where
  packing := ⟨fun b hb => hP.1 b (h.1 hb), fun u v huv b hb b' hb' =>
    hP.2 u v huv b (h.1 hb) b' (h.1 hb')⟩
  proper e he := (freeLeave F P).not_isDiag_of_mem_edgeSet (h.2 e he)
  disjoint := by
    rw [Finset.disjoint_left]
    intro e
    induction e with | _ u v =>
    intro he hb
    obtain ⟨-, b, hb, hu, hv⟩ := mem_blockPairs.1 hb
    exact (h.2 _ he : (freeLeave F P).Adj u v).1.2 b (h.1 hb) ⟨hu, hv⟩
  avoids u v huv hadj := by
    rcases mem_pairs.1 huv with he | hb
    · exact (h.2 _ he : (freeLeave F P).Adj u v).2 hadj
    · obtain ⟨-, b, hb, hu, hv⟩ := mem_blockPairs.1 hb
      exact (hF hadj).2 b (h.1 hb) ⟨hu, hv⟩

/-- Incompatible prescriptions have probability zero. -/
lemma prob_of_not_compatible {F : SimpleGraph V} {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    (h𝒬 : 𝒬 ⊆ host F d) {S : Prescription V} (h : ¬Compatible F S) : prob F 𝒬 S = 0 := by
  rw [prob, sum_eq_zero, zero_div]
  intro P hP
  have h1 := mem_host.1 (h𝒬 hP)
  exact ind_of_not_holds fun h2 => h (h2.compatible h1.1 h1.2.1)

lemma ind_nonneg (F : SimpleGraph V) (P : Finset (Finset V)) (S : Prescription V) :
    0 ≤ ind F P S := by
  by_cases h : Holds F P S
  · rw [ind_of_holds h]; exact zero_le_one
  · rw [ind_of_not_holds h]

lemma prob_nonneg (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V))) (S : Prescription V) :
    0 ≤ prob F 𝒬 S := div_nonneg (sum_nonneg fun P _ => ind_nonneg F P S) (Nat.cast_nonneg _)

lemma prob_empty {F : SimpleGraph V} {𝒬 : Finset (Finset (Finset V))} (h : 𝒬.Nonempty) :
    prob F 𝒬 (∅ : Prescription V) = 1 := by
  have h1 : ∀ P ∈ 𝒬, ind F P (∅ : Prescription V) = 1 := fun P _ =>
    ind_of_holds ⟨by simp, by simp⟩
  rw [prob, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, div_self]
  exact_mod_cast h.card_pos.ne'

/-! ### The exact marginal relations -/

/-- A pair used by `S` that is free in a packing satisfying `S` is one of the prescribed free
pairs. -/
lemma Holds.mem_free {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (h : Holds F P S) {u v : V} (huv : s(u, v) ∈ S.pairs) (hadj : (freeLeave F P).Adj u v) :
    s(u, v) ∈ S.free := by
  rcases mem_pairs.1 huv with he | hb
  · exact he
  · obtain ⟨-, b, hb, hu, hv⟩ := mem_blockPairs.1 hb
    exact absurd ⟨hu, hv⟩ (hadj.1.2 b (h.1 hb))

/-- `f_i` counts the points `j` with `ij` prescribed to be free. -/
lemma card_filter_free (S : Prescription V) (i : V) :
    (univ.filter fun j => s(i, j) ∈ S.free).card = S.fdeg i := by
  refine card_bij (fun j _ => s(i, j)) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun e he => ?_
  · exact mem_filter.2 ⟨(mem_filter.1 hj).2, Sym2.mem_mk_left i j⟩
  · exact Sym2.congr_right.1 h
  · obtain ⟨he, j, rfl⟩ := mem_filter.1 he
    exact ⟨j, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩

/-- The points `j` for which the pair `ij` is not used by `S`. -/
def newNeighbours (S : Prescription V) (i : V) : Finset V :=
  univ.filter fun j => j ≠ i ∧ s(i, j) ∉ S.pairs

/-- The points `l` for which neither `il` nor `jl` is used by `S`. -/
def newThirds (S : Prescription V) (i j : V) : Finset V :=
  univ.filter fun l => l ≠ i ∧ l ≠ j ∧ s(i, l) ∉ S.pairs ∧ s(j, l) ∉ S.pairs

lemma sum_ind_pair {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (h : Holds F P S) (i : V) :
    ∑ j ∈ newNeighbours S i, ind F P (pair s(i, j)) = (freeDeg F P i : ℝ) - S.fdeg i := by
  classical
  have h1 : ∑ j ∈ newNeighbours S i, ind F P (pair s(i, j)) =
      ((newNeighbours S i).filter fun j => (freeLeave F P).Adj i j).card := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (freeLeave F P).Adj i j
    · rw [ind_of_holds (holds_pair.2 hj)]; simp [hj]
    · rw [ind_of_not_holds fun h => hj (holds_pair.1 h)]; simp [hj]
  have h2 : (univ.filter fun j => (freeLeave F P).Adj i j) =
      ((newNeighbours S i).filter fun j => (freeLeave F P).Adj i j) ∪
        univ.filter fun j => s(i, j) ∈ S.free := by
    ext j
    simp only [newNeighbours, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hj
      by_cases hp : s(i, j) ∈ S.pairs
      · exact Or.inr (h.mem_free hp hj)
      · exact Or.inl ⟨⟨hj.ne', hp⟩, hj⟩
    · rintro (hj | hj)
      · exact hj.2
      · exact h.2 _ hj
  have h3 : Disjoint ((newNeighbours S i).filter fun j => (freeLeave F P).Adj i j)
      (univ.filter fun j => s(i, j) ∈ S.free) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact (mem_filter.1 (mem_filter.1 hj).1).2.2 (mem_pairs.2 (Or.inl (mem_filter.1 hj').2))
  have h4 : freeDeg F P i =
      ((newNeighbours S i).filter fun j => (freeLeave F P).Adj i j).card + S.fdeg i := by
    rw [← card_filter_free, ← card_union_of_disjoint h3, ← h2, freeDeg]
  rw [h1, h4]; push_cast; ring

/-- **First marginal relation** (exact form): `∑_j ℙ(𝒮 + ij) = r_i ℙ(𝒮)` with `r_i = d_i - f_i`. -/
theorem prob_marginal_free {F : SimpleGraph V} {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    (h𝒬 : 𝒬 ⊆ host F d) (S : Prescription V) (i : V) :
    ∑ j ∈ newNeighbours S i, prob F 𝒬 (S ∪ pair s(i, j)) =
      ((d i : ℝ) - S.fdeg i) * prob F 𝒬 S := by
  simp only [prob]
  rw [← sum_div, sum_comm, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun P hP => ?_
  simp only [ind_union, ← mul_sum]
  by_cases h : Holds F P S
  · rw [sum_ind_pair h, (mem_host.1 (h𝒬 hP)).2.2 i]; ring
  · rw [ind_of_not_holds h]; ring

lemma sum_ind_block {F : SimpleGraph V} {P : Finset (Finset V)} {S : Prescription V}
    (hP : IsPacking P) (h : Holds F P S) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs)
    (hF : ¬F.Adj i j) :
    ∑ l ∈ newThirds S i j, ind F P (block {i, j, l}) = 1 - ind F P (pair s(i, j)) := by
  by_cases hadj : (leaveGraph P).Adj i j
  · rw [ind_of_holds (holds_pair.2 ⟨hadj, hF⟩), sub_self]
    exact sum_eq_zero fun l _ => ind_of_not_holds fun h1 =>
      hadj.2 _ (holds_block.1 h1) ⟨by simp, by simp⟩
  · rw [ind_of_not_holds fun h1 => hadj (holds_pair.1 h1).1, sub_zero]
    rw [leaveGraph_adj] at hadj
    push Not at hadj
    obtain ⟨b, hb, hi, hj⟩ := hadj hij
    obtain ⟨w, hwi, hwj, hbw⟩ := exists_third (hP.1 b hb) hij hi hj
    have hw : w ∈ b := by rw [hbw]; simp
    have key : ∀ u v : V, u ∈ b → v ∈ b → u ≠ v → s(u, v) ∉ S.pairs := by
      intro u v hu hv huv hmem
      rcases mem_pairs.1 hmem with he | he
      · exact (h.2 _ he : (freeLeave F P).Adj u v).1.2 b hb ⟨hu, hv⟩
      · obtain ⟨-, b', hb', hu', hv'⟩ := mem_blockPairs.1 he
        have h2 := hP.eq_of_mem (h.1 hb') hb huv hu' hv' hu hv
        exact hp (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hij, b', hb', by rwa [h2], by rwa [h2]⟩)))
    rw [sum_eq_single w]
    · exact ind_of_holds (holds_block.2 (hbw ▸ hb))
    · intro l hl hlw
      refine ind_of_not_holds fun h1 => hlw ?_
      have h2 := hP.eq_of_mem (holds_block.1 h1) hb hij (by simp) (by simp) hi hj
      have h3 : l ∈ b := by rw [← h2]; simp
      have h4 := (mem_filter.1 hl).2
      rw [hbw] at h3
      simp only [mem_insert, mem_singleton] at h3
      rcases h3 with h3 | h3 | h3
      · exact absurd h3 h4.1
      · exact absurd h3 h4.2.1
      · exact h3
    · intro hn
      exact absurd (mem_filter.2 ⟨mem_univ w, hwi, hwj, key i w hi hw hwi.symm,
        key j w hj hw hwj.symm⟩) hn

/-- **Second marginal relation** (exact form): if the pair `ij` is neither used by `𝒮` nor in `F`,
then `∑_l ℙ(𝒮 + ijl) = ℙ(𝒮) - ℙ(𝒮 + ij)`. -/
theorem prob_marginal_block {F : SimpleGraph V} {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    (h𝒬 : 𝒬 ⊆ host F d) (S : Prescription V) {i j : V} (hij : i ≠ j) (hp : s(i, j) ∉ S.pairs)
    (hF : ¬F.Adj i j) :
    ∑ l ∈ newThirds S i j, prob F 𝒬 (S ∪ block {i, j, l}) =
      prob F 𝒬 S - prob F 𝒬 (S ∪ pair s(i, j)) := by
  simp only [prob]
  rw [← sum_div, sum_comm, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun P hP => ?_
  simp only [ind_union, ← mul_sum]
  by_cases h : Holds F P S
  · rw [sum_ind_block (mem_host.1 (h𝒬 hP)).1 h hij hp hF]; ring
  · rw [ind_of_not_holds h]; ring

/-! ### Approximate laws -/

/-- An approximate law: exact probabilities `P`, a main term `M`, and the normalization `h` of the
weights. -/
structure ApproxLaw (V : Type*) where
  /-- the forbidden graph, `⊥` in Section 4 -/
  F : SimpleGraph V
  /-- the mean degree of the free leave -/
  h : ℝ
  /-- the exact probabilities -/
  P : Prescription V → ℝ
  /-- the main term -/
  M : Prescription V → ℝ

/-- The law of Section 4 with the refined main term `M̂`. -/
noncomputable def pinnedLaw (d : V → ℕ) (𝒬 : Finset (Finset (Finset V))) : ApproxLaw V :=
  ⟨⊥, meanDeg d, prob ⊥ 𝒬, hatMainTerm d⟩

/-- The law of Section 7 with the main term `M`. -/
noncomputable def hostLaw (F : SimpleGraph V) (d : V → ℕ) (𝒬 : Finset (Finset (Finset V))) :
    ApproxLaw V := ⟨F, meanDeg d, prob F 𝒬, mainTerm F d⟩

/-- The defect `𝔡(𝒮) = ℙ(𝒮) - M(𝒮)`. -/
def ApproxLaw.defect (A : ApproxLaw V) (S : Prescription V) : ℝ := A.P S - A.M S

/-- The hypothesis (4.12): `|𝔡(𝒮)| ≤ C(|𝒮|) w(𝒮) δ` for all `𝒮`. -/
def ApproxLaw.DefectBound (A : ApproxLaw V) (C : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ S, |A.defect S| ≤ C S.size * weight A.h S * δ

lemma hostLaw_defect_empty {F : SimpleGraph V} {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    (h : 𝒬.Nonempty) : (hostLaw F d 𝒬).defect ∅ = 0 := by
  simp [ApproxLaw.defect, hostLaw, prob_empty h]

lemma pinnedLaw_defect_empty {d : V → ℕ} {𝒬 : Finset (Finset (Finset V))}
    (h : 𝒬.Nonempty) : (pinnedLaw d 𝒬).defect ∅ = 0 := by
  simp [ApproxLaw.defect, pinnedLaw, prob_empty h]

end Laws

/-! ### Chains

A chain of length `ℓ = m + 1` at the root `x` from `a` to `b` has the links `c 0, …, c (m-1)`. The
sequence of its points is `a, (c 0).1, (c 0).2, (c 1).1, …, (c (m-1)).2, b`. The free steps join `a`
to `(c 0).1`, then `(c i).2` to `(c (i+1)).1`, and finally `(c (m-1)).2` to `b`. -/

/-- The interior points of a chain, arranged in `m` links. -/
abbrev Links (V : Type*) (m : ℕ) := Fin m → V × V

section Chains

variable {m : ℕ}

/-- The left end points of the free steps. -/
def stepL (a : V) (c : Links V m) : Fin (m + 1) → V := Fin.cons (α := fun _ => V) a fun i => (c i).2

/-- The right end points of the free steps. -/
def stepR (b : V) (c : Links V m) : Fin (m + 1) → V := Fin.snoc (α := fun _ => V) (fun i => (c i).1) b

@[simp] lemma stepL_zero (a : V) (c : Links V m) : stepL a c 0 = a := rfl
@[simp] lemma stepL_succ (a : V) (c : Links V m) (i : Fin m) : stepL a c i.succ = (c i).2 := rfl
@[simp] lemma stepR_last (b : V) (c : Links V m) : stepR b c (Fin.last m) = b := by simp [stepR]
@[simp] lemma stepR_castSucc (b : V) (c : Links V m) (i : Fin m) :
    stepR b c i.castSucc = (c i).1 := by simp [stepR]

lemma stepL_cons_succ (a : V) (p : V × V) (c : Links V m) (i : Fin (m + 1)) :
    stepL a (Fin.cons p c : Links V (m + 1)) i.succ = stepL p.2 c i := by
  refine Fin.cases rfl (fun j => ?_) i
  simp

lemma stepR_cons_zero (b : V) (p : V × V) (c : Links V m) :
    stepR b (Fin.cons p c : Links V (m + 1)) 0 = p.1 := by
  have h := stepR_castSucc b (Fin.cons p c : Links V (m + 1)) 0
  simpa using h

lemma stepR_cons_succ (b : V) (p : V × V) (c : Links V m) (i : Fin (m + 1)) :
    stepR b (Fin.cons p c : Links V (m + 1)) i.succ = stepR b c i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, stepR_last, stepR_last]
  · rw [Fin.succ_castSucc, stepR_castSucc, stepR_castSucc, Fin.cons_succ]

/-- The `i`-th free step, as a pair. -/
def step (a b : V) (c : Links V m) (i : Fin (m + 1)) : Sym2 V := s(stepL a c i, stepR b c i)

/-- The `i`-th link, as a pair. -/
def link (c : Links V m) (i : Fin m) : Sym2 V := s((c i).1, (c i).2)

/-- The block at the root `x` that belongs to the `i`-th link. -/
def linkBlock (x : V) (c : Links V m) (i : Fin m) : Finset V := {x, (c i).1, (c i).2}

/-- The prescription of a chain with the set `K` of dummy steps: all link blocks, and the free steps
outside `K`. An event that occurs several times is prescribed once. -/
def chain (x a b : V) (c : Links V m) (K : Finset (Fin (m + 1))) : Prescription V :=
  ⟨univ.image (linkBlock x c), Kᶜ.image (step a b c)⟩

/-- The sequence of the interior points. -/
def point (c : Links V m) (p : Fin m × Bool) : V := bif p.2 then (c p.1).2 else (c p.1).1

/-- The interior points are different from each other. -/
def IsInj (c : Links V m) : Prop := Function.Injective (point c)

/-- The interior points avoid the forbidden set `X`. -/
def Fresh (X : Finset V) (c : Links V m) : Prop := ∀ i, (c i).1 ∉ X ∧ (c i).2 ∉ X

/-! #### Reversal -/

/-- The reversed chain. -/
def revLinks (c : Links V m) : Links V m := fun i => (c i.rev).swap

lemma stepL_rev (b : V) (c : Links V m) (i : Fin (m + 1)) :
    stepL b (revLinks c) i = stepR b c i.rev := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [stepL_succ, Fin.rev_succ, stepR_castSucc]; rfl

lemma stepR_rev (a : V) (c : Links V m) (i : Fin (m + 1)) :
    stepR a (revLinks c) i = stepL a c i.rev := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [stepR_castSucc, Fin.rev_castSucc, stepL_succ]; rfl

/-- The reversed chain from `b` to `a` is the same prescription. -/
theorem chain_rev (x a b : V) (c : Links V m) (K : Finset (Fin (m + 1))) :
    chain x b a (revLinks c) (K.image Fin.rev) = chain x a b c K := by
  have h1 : ∀ i, step b a (revLinks c) i = step a b c i.rev := fun i => by
    rw [step, step, stepL_rev, stepR_rev, Sym2.eq_swap]
  have h2 : ∀ i, linkBlock x (revLinks c) i = linkBlock x c i.rev := fun i => by
    simp only [linkBlock, revLinks, Prod.fst_swap, Prod.snd_swap, pair_comm]
  unfold chain
  congr 1
  · ext B
    simp only [mem_image, mem_univ, true_and, h2]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by rwa [Fin.rev_rev]⟩⟩
  · ext e
    simp only [mem_image, mem_compl, h1, not_exists, not_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.rev, fun h => hi _ h (Fin.rev_rev i), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i.rev, fun j hj hji => hi ?_, by rw [Fin.rev_rev]⟩
      rwa [← Fin.rev_injective hji]

/-! #### Unrestricted and injective sums -/

section Sums

variable [Fintype V]

open Classical in
/-- The unrestricted sum: over all sequences of interior points outside `X`. -/
noncomputable def sumUnr (X : Finset V) (f : Links V m → ℝ) : ℝ := ∑ c with Fresh X c, f c

open Classical in
/-- The sum over the sequences of distinct interior points outside `X`. -/
noncomputable def sumInj (X : Finset V) (f : Links V m → ℝ) : ℝ :=
  ∑ c with Fresh X c ∧ IsInj c, f c

open Classical in
/-- The sum over the sequences of interior points outside `X` with at least one repetition. -/
noncomputable def sumRep (X : Finset V) (f : Links V m → ℝ) : ℝ :=
  ∑ c with Fresh X c ∧ ¬IsInj c, f c

lemma sumInj_add_sumRep (X : Finset V) (f : Links V m → ℝ) :
    sumInj X f + sumRep X f = sumUnr X f := by
  classical
  simp only [sumInj, sumRep, sumUnr, ← filter_filter]
  exact sum_filter_add_sum_filter_not _ _ _

/-- `Σ_inj = Σ_unr - Σ_rep`. -/
theorem sumInj_eq (X : Finset V) (f : Links V m → ℝ) :
    sumInj X f = sumUnr X f - sumRep X f := by rw [← sumInj_add_sumRep]; ring

lemma sumInj_add (X : Finset V) (f g : Links V m → ℝ) :
    sumInj X (fun c => f c + g c) = sumInj X f + sumInj X g := sum_add_distrib

lemma sumInj_const_mul (X : Finset V) (r : ℝ) (f : Links V m → ℝ) :
    sumInj X (fun c => r * f c) = r * sumInj X f := (mul_sum _ _ _).symm

lemma sumInj_sum {ι : Type*} (X : Finset V) (s : Finset ι) (f : ι → Links V m → ℝ) :
    sumInj X (fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, sumInj X (f i) := sum_comm

lemma sumUnr_sub (X : Finset V) (f g : Links V m → ℝ) :
    sumUnr X (fun c => f c - g c) = sumUnr X f - sumUnr X g := sum_sub_distrib _ _

/-! #### Unrestricted sums as matrix products -/

/-- The matrix product `T₀ Q T₁ Q ⋯ Q T_m`. -/
def chainMatrix (Q : Matrix V V ℝ) : ∀ m : ℕ, (Fin (m + 1) → Matrix V V ℝ) → Matrix V V ℝ
  | 0, T => T 0
  | m + 1, T => T 0 * (Q * chainMatrix Q m fun i => T i.succ)

/-- For equal factors the product is `T (Q T)^m`. -/
lemma chainMatrix_const (Q T : Matrix V V ℝ) (m : ℕ) :
    chainMatrix Q m (fun _ => T) = T * (Q * T) ^ m := by
  induction m with
  | zero => simp [chainMatrix]
  | succ m ih => rw [chainMatrix, ih, pow_succ', Matrix.mul_assoc Q T]

/-- **Unrestricted chain sums are entries of matrix products.** -/
theorem chainSum_eq_matrix (Q : Matrix V V ℝ) (T : Fin (m + 1) → Matrix V V ℝ) (a b : V) :
    ∑ c : Links V m, (∏ i, T i (stepL a c i) (stepR b c i)) * ∏ i, Q (c i).1 (c i).2 =
      chainMatrix Q m T a b := by
  induction m generalizing a with
  | zero =>
    have h : ∀ c : Links V 0, stepR b c 0 = b := fun c => stepR_last b c
    simp [chainMatrix, h]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => V × V).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, chainMatrix, Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← ih, mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have h1 : (Fin.consEquiv fun _ : Fin (m + 1) => V × V) ((u, v), c) =
        (Fin.cons (u, v) c : Links V (m + 1)) := rfl
    have h2 : ∏ i, Q ((Fin.cons (u, v) c : Links V (m + 1)) i).1
        ((Fin.cons (u, v) c : Links V (m + 1)) i).2 = Q u v * ∏ i, Q (c i).1 (c i).2 := by
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [h1, h2, Fin.prod_univ_succ]
    simp only [stepL_zero, stepR_cons_zero, stepL_cons_succ, stepR_cons_succ]
    ring

/-! #### Dummy steps -/

/-- `∏ (α_i - g) = ∑_K (-1)^{|K|} g^{|K|} ∏_{i ∉ K} α_i`. -/
lemma prod_sub_const (α : Fin (m + 1) → ℝ) (g : ℝ) :
    ∏ i, (α i - g) = ∑ K : Finset (Fin (m + 1)), (-1) ^ K.card * (g ^ K.card * ∏ i ∈ Kᶜ, α i) := by
  rw [prod_sub, powerset_univ]
  refine sum_congr rfl fun K _ => ?_
  rw [prod_const, compl_eq_univ_sdiff]; ring

/-- The signs of the words with at least one dummy step add up to one. -/
lemma sum_word_signs :
    ∑ K ∈ (univ : Finset (Finset (Fin (m + 1)))).erase ∅, (-1 : ℝ) ^ (K.card + 1) = 1 := by
  have h1 : ∑ K : Finset (Fin (m + 1)), (-1 : ℝ) ^ K.card = 0 := by
    have h := sum_powerset_neg_one_pow_card_of_nonempty (univ_nonempty (α := Fin (m + 1)))
    rw [powerset_univ] at h
    exact_mod_cast h
  rw [← add_sum_erase _ _ (mem_univ ∅)] at h1
  simp only [card_empty, pow_zero] at h1
  simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib]
  linarith

/-- The word with the set `K` of dummy steps: a dummy step has the factor `1 / N`, a real step
prescribes a free pair and has the factor `1 / h`. -/
noncomputable def word (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (x a b : V)
    (c : Links V m) (K : Finset (Fin (m + 1))) : ℝ :=
  ((Fintype.card V : ℝ)⁻¹) ^ K.card * (h⁻¹) ^ (m + 1 - K.card) * f (S ∪ chain x a b c K)

/-- The centred product: every step has the factor `A_e / h - 1 / N`. -/
noncomputable def centred (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (x a b : V)
    (c : Links V m) : ℝ :=
  ∑ K : Finset (Fin (m + 1)), (-1) ^ K.card * word h f S x a b c K

/-- **Inclusion-exclusion over the dummy steps.** The word without dummy steps is the centred product
plus the signed sum of the words with at least one dummy step. -/
theorem word_empty_eq (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (x a b : V)
    (c : Links V m) :
    word h f S x a b c ∅ = centred h f S x a b c +
      ∑ K ∈ (univ : Finset (Finset (Fin (m + 1)))).erase ∅,
        (-1) ^ (K.card + 1) * word h f S x a b c K := by
  rw [centred, ← add_sum_erase _ _ (mem_univ ∅)]
  simp only [card_empty, pow_zero, one_mul, pow_succ, mul_neg, mul_one, neg_mul, sum_neg_distrib]
  ring

/-- **Reduction of the contraction to two claims** (Propositions 4.7 and 7.4). The error of the full
word is the centred sum plus the signed errors of the words with a dummy step. -/
theorem contraction_reduction (h : ℝ) (f : Prescription V → ℝ) (S : Prescription V) (X : Finset V)
    (x a b : V) (D : ℝ) :
    Fintype.card V * sumInj X (fun c : Links V m => word h f S x a b c ∅) - D =
      Fintype.card V * sumInj X (fun c : Links V m => centred h f S x a b c) +
      ∑ K ∈ (univ : Finset (Finset (Fin (m + 1)))).erase ∅, (-1) ^ (K.card + 1) *
        (Fintype.card V * sumInj X (fun c : Links V m => word h f S x a b c K) - D) := by
  simp only [word_empty_eq, sumInj_add, sumInj_sum, sumInj_const_mul, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_word_signs, mul_add, mul_sum]
  have h1 : ∀ K : Finset (Fin (m + 1)),
      (Fintype.card V : ℝ) * ((-1) ^ (K.card + 1) *
        sumInj X fun c : Links V m => word h f S x a b c K) =
      (-1) ^ (K.card + 1) * (Fintype.card V * sumInj X fun c : Links V m => word h f S x a b c K) :=
    fun K => by ring
  simp only [h1]
  ring

lemma centred_sub (h : ℝ) (f g : Prescription V → ℝ) (S : Prescription V) (x a b : V)
    (c : Links V m) :
    centred h (fun T => f T - g T) S x a b c = centred h f S x a b c - centred h g S x a b c := by
  simp only [centred, word, ← sum_sub_distrib]
  exact sum_congr rfl fun K _ => by ring

/-- **The decomposition at the end of the proof of Proposition 4.7:**
`Σ_inj(𝔡) = Σ_unr(ℙ) - Σ_unr(M) - Σ_rep(𝔡)` for the centred sums of any approximate law. -/
theorem sumInj_centred_defect (A : ApproxLaw V) (S : Prescription V) (X : Finset V) (x a b : V) :
    sumInj X (fun c : Links V m => centred A.h A.defect S x a b c) =
      sumUnr X (fun c : Links V m => centred A.h A.P S x a b c) -
        sumUnr X (fun c : Links V m => centred A.h A.M S x a b c) -
        sumRep X (fun c : Links V m => centred A.h A.defect S x a b c) := by
  rw [sumInj_eq, ← sumUnr_sub]
  congr 2
  funext c
  exact centred_sub A.h A.P A.M S x a b c

/-! #### The exact probabilities -/

/-- The adjacency matrix of the free leave. -/
noncomputable def freeMatrix (F : SimpleGraph V) (P : Finset (Finset V)) : Matrix V V ℝ :=
  fun u v => ind F P (pair s(u, v))

/-- The matrix of the matching `𝖰_x`, restricted to the points outside `X`. -/
def linkMatrix (P : Finset (Finset V)) (x : V) (X : Finset V) : Matrix V V ℝ :=
  fun u v => if {x, u, v} ∈ P ∧ u ∉ X ∧ v ∉ X then 1 else 0

/-- `T = A / h - J / N`. -/
noncomputable def centredMatrix (h : ℝ) (F : SimpleGraph V) (P : Finset (Finset V)) :
    Matrix V V ℝ := fun u v => h⁻¹ * freeMatrix F P u v - (Fintype.card V : ℝ)⁻¹

lemma linkMatrix_symm (P : Finset (Finset V)) (x : V) (X : Finset V) (u v : V) :
    linkMatrix P x X u v = linkMatrix P x X v u := by
  have h : ({x, u, v} : Finset V) = {x, v, u} := by rw [pair_comm u v]
  simp only [linkMatrix, h, and_comm (a := u ∉ X)]

/-- Every row of the link matrix has at most one entry `1`. -/
lemma linkMatrix_unique {P : Finset (Finset V)} (hP : IsPacking P) {x : V} {X : Finset V}
    {u v v' : V} (h : linkMatrix P x X u v ≠ 0) (h' : linkMatrix P x X u v' ≠ 0) : v = v' := by
  have h1 : ({x, u, v} : Finset V) ∈ P := by
    by_contra hn; exact h (by simp [linkMatrix, hn])
  have h2 : ({x, u, v'} : Finset V) ∈ P := by
    by_contra hn; exact h' (by simp [linkMatrix, hn])
  obtain ⟨hxu, hxv, huv⟩ := ne_of_card_triple (hP.1 _ h1)
  have h3 := hP.eq_of_mem h1 h2 hxu (by simp) (by simp) (by simp) (by simp)
  have h4 : v ∈ ({x, u, v'} : Finset V) := by rw [← h3]; simp
  simp only [mem_insert, mem_singleton] at h4
  rcases h4 with h4 | h4 | h4
  · exact absurd h4.symm hxv
  · exact absurd h4.symm huv
  · exact h4

lemma holds_chain {F : SimpleGraph V} {P : Finset (Finset V)} {x a b : V} {c : Links V m}
    {K : Finset (Fin (m + 1))} : Holds F P (chain x a b c K) ↔
      (∀ i, linkBlock x c i ∈ P) ∧ ∀ i ∈ Kᶜ, (freeLeave F P).Adj (stepL a c i) (stepR b c i) := by
  simp only [Holds, chain, image_subset_iff, mem_univ, true_implies, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- The indicator of a chain is the product of the indicators of its links and real steps. -/
lemma ind_chain (F : SimpleGraph V) (P : Finset (Finset V)) (x a b : V) (c : Links V m)
    (K : Finset (Fin (m + 1))) : ind F P (chain x a b c K) =
      (∏ i, if linkBlock x c i ∈ P then (1 : ℝ) else 0) *
        ∏ i ∈ Kᶜ, freeMatrix F P (stepL a c i) (stepR b c i) := by
  by_cases h : Holds F P (chain x a b c K)
  · rw [ind_of_holds h]
    obtain ⟨h1, h2⟩ := holds_chain.1 h
    have h3 : ∀ i ∈ Kᶜ, freeMatrix F P (stepL a c i) (stepR b c i) = 1 := fun i hi =>
      ind_of_holds (holds_pair.2 (h2 i hi))
    rw [prod_eq_one h3, prod_eq_one fun i _ => by simp [h1 i], one_mul]
  · rw [ind_of_not_holds h]
    by_cases h1 : ∀ i, linkBlock x c i ∈ P
    · have h2 : ∃ i ∈ Kᶜ, ¬(freeLeave F P).Adj (stepL a c i) (stepR b c i) := by
        by_contra h3
        push Not at h3
        exact h (holds_chain.2 ⟨h1, h3⟩)
      obtain ⟨i, hi, h3⟩ := h2
      have h5 : freeMatrix F P (stepL a c i) (stepR b c i) = 0 :=
        ind_of_not_holds fun h4 => h3 (holds_pair.1 h4)
      rw [prod_eq_zero hi h5, mul_zero]
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

/-- For one packing, the centred sum over the dummy sets is a product over the steps. -/
lemma centred_ind (h : ℝ) (F : SimpleGraph V) (P : Finset (Finset V)) (S : Prescription V)
    (x a b : V) (c : Links V m) : centred h (ind F P) S x a b c =
      ind F P S * ((∏ i, centredMatrix h F P (stepL a c i) (stepR b c i)) *
        ∏ i, if linkBlock x c i ∈ P then (1 : ℝ) else 0) := by
  simp only [centredMatrix]
  rw [prod_sub_const, sum_mul, mul_sum, centred]
  refine sum_congr rfl fun K _ => ?_
  rw [word, ind_union, ind_chain, prod_mul_distrib, prod_const, card_compl, Fintype.card_fin]
  ring

lemma sumUnr_mul_links (P : Finset (Finset V)) (x : V) (X : Finset V) (g : Links V m → ℝ) :
    sumUnr X (fun c => g c * ∏ i, if linkBlock x c i ∈ P then (1 : ℝ) else 0) =
      ∑ c : Links V m, g c * ∏ i, linkMatrix P x X (c i).1 (c i).2 := by
  classical
  rw [sumUnr, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : Fresh X c
  · simp only [hc, ite_true]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases h : ({x, (c i).1, (c i).2} : Finset V) ∈ P <;>
      simp [linkMatrix, linkBlock, h, (hc i).1, (hc i).2]
  · simp only [hc, ite_false]
    have h1 : ∃ i, ¬((c i).1 ∉ X ∧ (c i).2 ∉ X) := by
      by_contra h2
      push Not at h2
      exact hc h2
    obtain ⟨i, hi⟩ := h1
    rw [prod_eq_zero (mem_univ i), mul_zero]
    simp only [linkMatrix, hi, and_false, ite_false]

lemma sumUnr_centred_ind (h : ℝ) (F : SimpleGraph V) (P : Finset (Finset V)) (S : Prescription V)
    (X : Finset V) (x a b : V) :
    sumUnr X (fun c : Links V m => centred h (ind F P) S x a b c) = ind F P S *
      (centredMatrix h F P * (linkMatrix P x X * centredMatrix h F P) ^ m) a b := by
  simp only [centred_ind]
  rw [← chainMatrix_const, ← chainSum_eq_matrix, ← sumUnr_mul_links, sumUnr, ← mul_sum]
  rfl

/-- **The centred unrestricted sum of the exact probabilities** is the mean, over the packings that
satisfy the base `𝒮`, of the entry `(a, b)` of `T Q T Q ⋯ Q T`. -/
theorem sumUnr_centred_prob (h : ℝ) (F : SimpleGraph V) (𝒬 : Finset (Finset (Finset V)))
    (S : Prescription V) (X : Finset V) (x a b : V) :
    sumUnr X (fun c : Links V m => centred h (prob F 𝒬) S x a b c) =
      (∑ P ∈ 𝒬, ind F P S *
        (centredMatrix h F P * (linkMatrix P x X * centredMatrix h F P) ^ m) a b) / 𝒬.card := by
  have h1 : ∀ c : Links V m, centred h (prob F 𝒬) S x a b c =
      (∑ P ∈ 𝒬, centred h (ind F P) S x a b c) / 𝒬.card := by
    intro c
    simp only [centred, word, prob]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun K _ => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
  simp only [h1, ← sumUnr_centred_ind]
  simp only [sumUnr]
  rw [← sum_div, sum_comm]

/-- **The number of chains in a packing.** The number of open chains with distinct interior points is
the entry `(a, b)` of `A Q A ⋯ Q A` minus the number of sequences with a repetition. -/
theorem sumInj_ind_chain (F : SimpleGraph V) (P : Finset (Finset V)) (X : Finset V) (x a b : V) :
    sumInj X (fun c : Links V m => ind F P (chain x a b c ∅)) =
      (freeMatrix F P * (linkMatrix P x X * freeMatrix F P) ^ m) a b -
        sumRep X (fun c : Links V m => ind F P (chain x a b c ∅)) := by
  rw [sumInj_eq, ← chainMatrix_const, ← chainSum_eq_matrix, ← sumUnr_mul_links]
  congr 2
  funext c
  rw [ind_chain, compl_empty, mul_comm]

end Sums

/-! #### Sequences with repeated points -/

/-- Two links that share a point are the same pair, because two different blocks through `x` have only
`x` in common. -/
lemma link_eq_of_share {x : V} {c : Links V m} (hP : IsPacking (univ.image (linkBlock x c)))
    {i j : Fin m} {u : V} (hi : u ∈ link c i) (hj : u ∈ link c j) : link c i = link c j := by
  have hmem : ∀ i, linkBlock x c i ∈ univ.image (linkBlock x c) := fun i =>
    mem_image_of_mem _ (mem_univ i)
  obtain ⟨h1, h2, h3⟩ := ne_of_card_triple (hP.1 _ (hmem i))
  obtain ⟨h4, h5, h6⟩ := ne_of_card_triple (hP.1 _ (hmem j))
  have hu : x ≠ u := by
    rcases Sym2.mem_iff.1 hi with rfl | rfl
    · exact h1
    · exact h2
  have hi' : u ∈ linkBlock x c i := by
    simp only [linkBlock, mem_insert, mem_singleton]; exact Or.inr (Sym2.mem_iff.1 hi)
  have hj' : u ∈ linkBlock x c j := by
    simp only [linkBlock, mem_insert, mem_singleton]; exact Or.inr (Sym2.mem_iff.1 hj)
  have h7 := hP.eq_of_mem (hmem i) (hmem j) hu (by simp [linkBlock]) hi' (by simp [linkBlock]) hj'
  have h8 : (c i).1 ∈ linkBlock x c j := by rw [← h7]; simp [linkBlock]
  have h9 : (c i).2 ∈ linkBlock x c j := by rw [← h7]; simp [linkBlock]
  simp only [linkBlock, mem_insert, mem_singleton, h1.symm, h2.symm, false_or] at h8 h9
  rw [link, link, Sym2.eq_iff]
  rcases h8 with h8 | h8 <;> rcases h9 with h9 | h9
  · exact absurd (h8.trans h9.symm) h3
  · exact Or.inl ⟨h8, h9⟩
  · exact Or.inr ⟨h8, h9⟩
  · exact absurd (h8.trans h9.symm) h3

lemma point_mem_link (c : Links V m) (p : Fin m × Bool) : point c p ∈ link c p.1 := by
  obtain ⟨i, s⟩ := p
  cases s <;> simp [point, link]

/-- **If a point occurs twice, then a whole link occurs twice**, in the same or in the reversed
orientation. -/
theorem exists_repeat {x : V} {c : Links V m} (hP : IsPacking (univ.image (linkBlock x c)))
    (hc : ¬IsInj c) : ∃ i j, i < j ∧ (c j = c i ∨ c j = (c i).swap) := by
  have key : ∀ i j, link c i = link c j → c j = c i ∨ c j = (c i).swap := fun i j h =>
    Sym2.mk_eq_mk_iff.1 h.symm
  simp only [IsInj, Function.Injective, not_forall] at hc
  obtain ⟨⟨i, s⟩, ⟨j, t⟩, hst, hne⟩ := hc
  have hl : link c i = link c j := by
    refine link_eq_of_share hP (point_mem_link c (i, s)) ?_
    rw [hst]; exact point_mem_link c (j, t)
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, j, h, key i j hl⟩
  · subst h
    exfalso
    obtain ⟨-, -, h3⟩ := ne_of_card_triple (hP.1 _ (mem_image_of_mem _ (mem_univ i)))
    cases s <;> cases t <;> simp [point] at hst hne
    · exact h3 hst
    · exact h3 hst.symm
  · exact ⟨j, i, h, key j i hl.symm⟩

/-- The number `r` of different link pairs. -/
def numLinks (c : Links V m) : ℕ := (univ.image (link c)).card

lemma numLinks_le (c : Links V m) : numLinks c ≤ m := card_image_le.trans (by simp)

lemma IsInj.link_injective {c : Links V m} (hc : IsInj c) : Function.Injective (link c) := by
  intro i j h
  have h1 : (c i).1 ∈ link c j := by rw [← h]; simp [link]
  rcases Sym2.mem_iff.1 h1 with h2 | h2
  · exact congrArg Prod.fst (hc (a₁ := (i, false)) (a₂ := (j, false)) h2)
  · exact congrArg Prod.fst (hc (a₁ := (i, false)) (a₂ := (j, true)) h2)

/-- The interior points are distinct if and only if all links are different. -/
lemma numLinks_eq_iff {x : V} {c : Links V m} (hP : IsPacking (univ.image (linkBlock x c))) :
    numLinks c = m ↔ IsInj c := by
  have h1 : numLinks c = m ↔ Function.Injective (link c) := by
    have h2 := card_image_iff (s := (univ : Finset (Fin m))) (f := link c)
    rw [card_univ, Fintype.card_fin, coe_univ, Set.injOn_univ] at h2
    exact h2
  rw [h1]
  refine ⟨fun h => ?_, fun h => h.link_injective⟩
  by_contra hc
  obtain ⟨i, j, hij, h2⟩ := exists_repeat hP hc
  exact hij.ne (h (Sym2.mk_eq_mk_iff.2 h2).symm)

/-- A walk visits at most one point more than it uses edges. -/
lemma card_image_walk {W : Type*} [DecidableEq W] : ∀ (n : ℕ) (w : Fin (n + 1) → W),
    (univ.image w).card ≤ (univ.image fun i : Fin n => s(w i.castSucc, w i.succ)).card + 1
  | 0, w => by simp
  | n + 1, w => by
    have ih := card_image_walk n fun i => w i.castSucc
    set A := univ.image fun i : Fin (n + 1) => w i.castSucc with hA
    set E := univ.image fun i : Fin n => s(w i.castSucc.castSucc, w i.succ.castSucc) with hE
    have h1 : univ.image w = insert (w (Fin.last (n + 1))) A := by
      ext y
      simp only [hA, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    have h2 : (univ.image fun i : Fin (n + 1) => s(w i.castSucc, w i.succ)) =
        insert s(w (Fin.last n).castSucc, w (Fin.last (n + 1))) E := by
      ext y
      simp only [hE, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inl ?_) (fun j => Or.inr ⟨j, ?_⟩) i
        · rw [Fin.succ_last]
        · rw [Fin.succ_castSucc]
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last n, by rw [Fin.succ_last]⟩
        · exact ⟨j.castSucc, by rw [Fin.succ_castSucc]⟩
    rw [h1, h2]
    by_cases h3 : w (Fin.last (n + 1)) ∈ A
    · rw [insert_eq_of_mem h3]
      exact ih.trans (Nat.add_le_add_right (card_le_card (subset_insert _ _)) 1)
    · have h4 : s(w (Fin.last n).castSucc, w (Fin.last (n + 1))) ∉ E := by
        intro h5
        obtain ⟨i, -, hi⟩ := mem_image.1 h5
        have h6 : w (Fin.last (n + 1)) ∈ s(w i.castSucc.castSucc, w i.succ.castSucc) := by
          rw [hi]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.1 h6 with h7 | h7
        · exact h3 (h7 ▸ mem_image_of_mem (fun i : Fin (n + 1) => w i.castSucc) (mem_univ _))
        · exact h3 (h7 ▸ mem_image_of_mem (fun i : Fin (n + 1) => w i.castSucc) (mem_univ _))
      rw [card_insert_of_notMem h3, card_insert_of_notMem h4]
      omega

/-- The number `t` of different real steps. -/
def numReal (a b : V) (c : Links V m) (K : Finset (Fin (m + 1))) : ℕ :=
  (Kᶜ.image (step a b c)).card

lemma numReal_add_card_le (a b : V) (c : Links V m) (K : Finset (Fin (m + 1))) :
    numReal a b c K + K.card ≤ m + 1 := by
  have h1 : numReal a b c K ≤ Kᶜ.card := card_image_le
  have h2 := card_add_card_compl K
  rw [Fintype.card_fin] at h2
  omega

/-- **Contracting the links:** `t + k' ≥ r + 1`. The steps connect the `r + 2` classes given by the
ends and the different links, so at least `r + 1` of them are different. -/
theorem card_links_add_one_le {x a b : V} {X : Finset V} {c : Links V m}
    (hP : IsPacking (univ.image (linkBlock x c))) (hc : Fresh X c) (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≠ b) (K : Finset (Fin (m + 1))) : numLinks c + 1 ≤ numReal a b c K + K.card := by
  classical
  let κ : V → Sym2 V := fun v => if h : ∃ i, v ∈ link c i then link c h.choose else s(v, v)
  have hκ : ∀ i v, v ∈ link c i → κ v = link c i := by
    intro i v hv
    have h : ∃ i, v ∈ link c i := ⟨i, hv⟩
    have h1 : κ v = link c h.choose := dite_eq_left h
    rw [h1]
    exact link_eq_of_share hP h.choose_spec hv
  have hX : ∀ v ∈ X, ∀ i, v ∉ link c i := by
    intro v hv i h
    rcases Sym2.mem_iff.1 h with rfl | rfl
    · exact (hc i).1 hv
    · exact (hc i).2 hv
  have hκX : ∀ v ∈ X, κ v = s(v, v) := fun v hv =>
    dite_eq_right fun ⟨i, hi⟩ => hX v hv i hi
  let w : Fin (m + 2) → Sym2 V := Fin.cons (α := fun _ => Sym2 V) s(a, a)
    (Fin.snoc (α := fun _ => Sym2 V) (link c) s(b, b))
  have w0 : w 0 = s(a, a) := rfl
  have wl : w (Fin.last m).succ = s(b, b) := by simp [w]
  have wm : ∀ j : Fin m, w j.castSucc.succ = link c j := fun j => by simp [w]
  have hL : ∀ i : Fin (m + 1), w i.castSucc = κ (stepL a c i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, w0, stepL_zero, hκX a ha]
    · rw [← Fin.succ_castSucc, wm, stepL_succ, hκ j _ (Sym2.mem_mk_right _ _)]
  have hR : ∀ i : Fin (m + 1), w i.succ = κ (stepR b c i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [wl, stepR_last, hκX b hb]
    · rw [wm, stepR_castSucc, hκ j _ (Sym2.mem_mk_left _ _)]
  have h1 : numLinks c + 2 ≤ (univ.image w).card := by
    have h2 : s(b, b) ∉ univ.image (link c) := by
      intro h
      obtain ⟨i, -, hi⟩ := mem_image.1 h
      exact hX b hb i (by rw [hi]; exact Sym2.mem_mk_left _ _)
    have h3 : s(a, a) ∉ insert s(b, b) (univ.image (link c)) := by
      intro h
      rcases mem_insert.1 h with h | h
      · have : a ∈ s(b, b) := by rw [← h]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h <;> exact hab h
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact hX a ha i (by rw [hi]; exact Sym2.mem_mk_left _ _)
    have h4 : (insert s(a, a) (insert s(b, b) (univ.image (link c)))).card = numLinks c + 2 := by
      rw [card_insert_of_notMem h3, card_insert_of_notMem h2, numLinks]
    rw [← h4]
    refine card_le_card fun e he => ?_
    rcases mem_insert.1 he with rfl | he
    · exact mem_image.2 ⟨0, mem_univ _, w0⟩
    · rcases mem_insert.1 he with rfl | he
      · exact mem_image.2 ⟨_, mem_univ _, wl⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 he
        exact mem_image.2 ⟨_, mem_univ _, wm j⟩
  have h2 := card_image_walk (m + 1) w
  have h3 : (univ.image fun i : Fin (m + 1) => s(w i.castSucc, w i.succ)).card ≤
      numReal a b c K + K.card := by
    have h4 : (univ.image fun i : Fin (m + 1) => s(w i.castSucc, w i.succ)) ⊆
        (Kᶜ.image (step a b c)).image (Sym2.map κ) ∪
          K.image fun i : Fin (m + 1) => s(w i.castSucc, w i.succ) := by
      intro e he
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      by_cases hi : i ∈ K
      · exact mem_union_right _ (mem_image_of_mem (fun i : Fin (m + 1) =>
          s(w i.castSucc, w i.succ)) hi)
      · refine mem_union_left _ (mem_image.2 ⟨step a b c i,
          mem_image_of_mem _ (mem_compl.2 hi), ?_⟩)
        rw [step, Sym2.map_mk, hL, hR]
    refine (card_le_card h4).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add card_image_le card_image_le
  omega

/-- The exponents in (4.14): with `ϰ = m - r` and `z = ℓ - t - k'` we have `0 ≤ z ≤ ϰ`. -/
theorem repeat_exponents {x a b : V} {X : Finset V} {c : Links V m}
    (hP : IsPacking (univ.image (linkBlock x c))) (hc : Fresh X c) (ha : a ∈ X) (hb : b ∈ X)
    (hab : a ≠ b) (K : Finset (Fin (m + 1))) :
    ∃ z ϰ, numReal a b c K + K.card + z = m + 1 ∧ numLinks c + ϰ = m ∧ z ≤ ϰ := by
  have h1 := card_links_add_one_le hP hc ha hb hab K
  have h2 := numReal_add_card_le a b c K
  have h3 := numLinks_le c
  exact ⟨m + 1 - (numReal a b c K + K.card), m - numLinks c, by omega, by omega, by omega⟩

/-- **The number of sequences with `r` different links** is at most `(2 r)^m N^{2 r}`. -/
theorem card_seqs_links_le [Fintype V] (r : ℕ) :
    (univ.filter fun c : Links V m => numLinks c = r).card ≤
      (2 * r) ^ m * Fintype.card V ^ (2 * r) := by
  classical
  let Φ : (Fin r → V × V) × (Fin m → Fin r × Bool) → Links V m := fun p i =>
    bif (p.2 i).2 then (p.1 (p.2 i).1).swap else p.1 (p.2 i).1
  have h1 : (univ.filter fun c : Links V m => numLinks c = r) ⊆ univ.image Φ := by
    intro c hc
    have hr : (univ.image (link c)).card = r := (mem_filter.1 hc).2
    let e := (univ.image (link c)).equivFinOfCardEq hr
    have hrep : ∀ s : univ.image (link c), ∃ i, link c i = s := fun s => by
      obtain ⟨i, -, hi⟩ := mem_image.1 s.2
      exact ⟨i, hi⟩
    choose rep hrep using hrep
    let k : Fin m → Fin r := fun i => e ⟨link c i, mem_image_of_mem _ (mem_univ i)⟩
    let f : Fin r → V × V := fun k => c (rep (e.symm k))
    have hf : ∀ i, c i = f (k i) ∨ c i = (f (k i)).swap := by
      intro i
      refine Sym2.mk_eq_mk_iff.1 ?_
      have h2 := hrep (e.symm (k i))
      simp only [k, Equiv.symm_apply_apply] at h2
      simp only [f, k, Equiv.symm_apply_apply]
      exact h2.symm
    refine mem_image.2 ⟨(f, fun i => (k i, decide (c i ≠ f (k i)))), mem_univ _, ?_⟩
    funext i
    by_cases h2 : c i = f (k i)
    · simp [Φ, ← h2]
    · simp only [Φ, ne_eq, h2, not_false_iff, decide_true, Bool.cond_true]
      exact ((hf i).resolve_left h2).symm
  refine (card_le_card h1).trans (card_image_le.trans (le_of_eq ?_))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← sq, ← pow_mul, mul_comm r 2, mul_comm]

/-- **The bookkeeping of (4.14).** With `r` different links, `t` different real steps, `k` dummy
steps, `ϰ = ℓ - 1 - r` and `z = ℓ - t - k`, the number `N^{2r}` of sequences, the weights
`N^{-r} (h/N)^t`, the factors `N^{-k} h^{-(ℓ-k)}` and the normalization `N` multiply to
`N^{-(ϰ-z)} h^{-z}`. -/
theorem repeat_exponent {N h : ℝ} (hN : N ≠ 0) (hh : h ≠ 0) {r t k z ϰ : ℕ}
    (h1 : t + k + z = m + 1) (h2 : r + ϰ = m) (h3 : z ≤ ϰ) :
    N * N ^ (2 * r) * ((h / N) ^ t * N⁻¹ ^ r) * (N⁻¹ ^ k * h⁻¹ ^ (m + 1 - k)) =
      N⁻¹ ^ (ϰ - z) * h⁻¹ ^ z := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h3
  have h4 : m + 1 - k = t + z := by omega
  have h5 : N ^ t * N ^ k = N * N ^ r * N ^ e := by
    rw [← pow_add, show t + k = 1 + r + e by omega, pow_add, pow_add, pow_one]
  rw [h4, Nat.add_sub_cancel_left, div_pow, inv_pow, inv_pow, inv_pow, inv_pow, inv_pow, pow_add h,
    two_mul, pow_add N]
  field_simp
  linear_combination -h5

/-- The normalization of Proposition 4.7: `(N / h^ℓ) N^{2ℓ-2} (h/N)^ℓ N^{-(ℓ-1)} = 1`. -/
theorem chain_normalization {N h : ℝ} (hN : N ≠ 0) (hh : h ≠ 0) :
    N * h⁻¹ ^ (m + 1) * N ^ (2 * m) * ((h / N) ^ (m + 1) * N⁻¹ ^ m) = 1 := by
  rw [div_pow, inv_pow, inv_pow, two_mul, pow_add N m m, pow_succ N m]
  field_simp

/-! #### Injective chains with a fresh interior -/

lemma IsInj.fst_eq {c : Links V m} (hc : IsInj c) {i j : Fin m} (h : (c i).1 = (c j).1) : i = j :=
  congrArg Prod.fst (hc (a₁ := (i, false)) (a₂ := (j, false)) h)

lemma IsInj.snd_eq {c : Links V m} (hc : IsInj c) {i j : Fin m} (h : (c i).2 = (c j).2) : i = j :=
  congrArg Prod.fst (hc (a₁ := (i, true)) (a₂ := (j, true)) h)

lemma IsInj.fst_ne_snd {c : Links V m} (hc : IsInj c) (i j : Fin m) : (c i).1 ≠ (c j).2 := fun h =>
  Bool.false_ne_true (congrArg Prod.snd (hc (a₁ := (i, false)) (a₂ := (j, true)) h))

lemma stepL_cases (a : V) (c : Links V m) (i : Fin (m + 1)) :
    (i = 0 ∧ stepL a c i = a) ∨ ∃ j, i = Fin.succ j ∧ stepL a c i = (c j).2 := by
  refine Fin.cases (Or.inl ⟨rfl, rfl⟩) (fun j => Or.inr ⟨j, rfl, rfl⟩) i

lemma stepR_cases (b : V) (c : Links V m) (i : Fin (m + 1)) :
    (i = Fin.last m ∧ stepR b c i = b) ∨ ∃ j, i = Fin.castSucc j ∧ stepR b c i = (c j).1 := by
  refine Fin.lastCases (Or.inl ⟨rfl, stepR_last b c⟩)
    (fun j => Or.inr ⟨j, rfl, stepR_castSucc b c j⟩) i

section Injective

variable {X : Finset V} {x a b : V} {c : Links V m}

/-- The first point of a link lies only on the step that enters the link. -/
lemma fst_mem_step (hc : IsInj c) (hX : Fresh X c) (ha : a ∈ X) (hb : b ∈ X) {i : Fin m}
    {j : Fin (m + 1)} (h : (c i).1 ∈ step a b c j) : j = i.castSucc := by
  rcases Sym2.mem_iff.1 h with h | h
  · rcases stepL_cases a c j with ⟨-, h1⟩ | ⟨k, -, h1⟩
    · exact absurd (by rw [h, h1]; exact ha) (hX i).1
    · exact absurd (h.trans h1) (hc.fst_ne_snd i k)
  · rcases stepR_cases b c j with ⟨-, h1⟩ | ⟨k, hk, h1⟩
    · exact absurd (by rw [h, h1]; exact hb) (hX i).1
    · rw [hk, hc.fst_eq (h.trans h1)]

lemma step_injective (hc : IsInj c) (hX : Fresh X c) (ha : a ∈ X) (hb : b ∈ X) :
    Function.Injective (step a b c) := by
  have key : ∀ i j, step a b c i = step a b c j → ∀ k, i = Fin.castSucc k → j = i := by
    rintro i j h k rfl
    refine fst_mem_step hc hX ha hb ?_
    rw [← h, step, stepR_castSucc]
    exact Sym2.mem_mk_right _ _
  intro i j h
  rcases stepR_cases b c i with ⟨hi, -⟩ | ⟨k, hk, -⟩
  · rcases stepR_cases b c j with ⟨hj, -⟩ | ⟨k, hk, -⟩
    · rw [hi, hj]
    · exact key j i h.symm k hk
  · exact (key i j h k hk).symm

lemma linkBlock_injective (hc : IsInj c) (hX : Fresh X c) (hx : x ∈ X) :
    Function.Injective (linkBlock x c) := by
  intro i j h
  have h1 : (c i).1 ∈ linkBlock x c j := by rw [← h]; simp [linkBlock]
  simp only [linkBlock, mem_insert, mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact absurd (h1 ▸ hx) (hX i).1
  · exact hc.fst_eq h1
  · exact absurd h1 (hc.fst_ne_snd i j)

/-- Every step of a chain with at least one link contains an interior point. -/
lemma exists_fresh_mem_step (hm : 0 < m) (hX : Fresh X c) (i : Fin (m + 1)) :
    ∃ v ∈ step a b c i, v ∉ X := by
  rcases stepR_cases b c i with ⟨hi, -⟩ | ⟨k, -, hk⟩
  · rcases stepL_cases a c i with ⟨h0, -⟩ | ⟨k, -, hk⟩
    · rw [h0] at hi
      have := congrArg Fin.val hi
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    · exact ⟨_, Sym2.mem_mk_left _ _, by rw [hk]; exact (hX k).2⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, by rw [hk]; exact (hX k).1⟩

/-- **The weight of an injective chain.** For distinct interior points outside `X ⊇ 𝒮` the chain adds
`ℓ - 1` new blocks and `ℓ - |K|` new free pairs to `𝒮`. -/
theorem weight_union_chain [Fintype V] (h : ℝ) {S : Prescription V} (hm : 0 < m) (hS : S.Within X)
    (hc : IsInj c) (hX : Fresh X c) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X)
    (K : Finset (Fin (m + 1))) : weight h (S ∪ chain x a b c K) =
      weight h S * ((h / Fintype.card V) ^ (m + 1 - K.card) * ((Fintype.card V : ℝ)⁻¹) ^ m) := by
  rw [weight_union]
  · congr 1
    simp only [weight, chain]
    rw [card_image_of_injective _ (step_injective hc hX ha hb),
      card_image_of_injective _ (linkBlock_injective hc hX hx), card_compl, card_univ,
      Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB'
    exact (hX i).1 (hS.1 _ hB _ (by simp [linkBlock]))
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, -, rfl⟩ := mem_image.1 he'
    obtain ⟨v, hv, hv'⟩ := exists_fresh_mem_step (a := a) (b := b) hm hX i
    exact hv' (hS.2 _ he v hv)

/-- **Compatibility of an injective chain.** Let the interior points be distinct and outside
`X ⊇ 𝒮 ∪ {x, a, b}`, and let `x ≠ a, b`. If `𝒮` is compatible with `F`, then `𝒮` with the chain is
compatible with `F` as soon as the pairs of the links and the real steps are not in `F`. -/
theorem compatible_union_chain {F : SimpleGraph V} {S : Prescription V} (hm : 0 < m)
    (hS : S.Within X) (hcomp : Compatible F S) (hc : IsInj c) (hX : Fresh X c) (hx : x ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) {K : Finset (Fin (m + 1))}
    (hF1 : ∀ i, ∀ u ∈ linkBlock x c i, ∀ v ∈ linkBlock x c i, ¬F.Adj u v)
    (hF2 : ∀ i ∉ K, ¬F.Adj (stepL a c i) (stepR b c i)) : Compatible F (S ∪ chain x a b c K) := by
  have hx1 : ∀ i, x ≠ (c i).1 := fun i h => (hX i).1 (h ▸ hx)
  have hx2 : ∀ i, x ≠ (c i).2 := fun i h => (hX i).2 (h ▸ hx)
  -- a point of a link block that lies in `X` is the root
  have hroot : ∀ i, ∀ u ∈ linkBlock x c i, u ∈ X → u = x := by
    intro i u hu huX
    simp only [linkBlock, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact absurd huX (hX i).1
    · exact absurd huX (hX i).2
  -- a common point of two link blocks other than the root determines the link
  have hshare : ∀ i j, ∀ u ∈ linkBlock x c i, u ∈ linkBlock x c j → u ≠ x → i = j := by
    intro i j u hu hu' hux
    simp only [linkBlock, mem_insert, mem_singleton, hux, false_or] at hu hu'
    rcases hu with rfl | rfl <;> rcases hu' with h | h
    · exact hc.fst_eq h
    · exact absurd h (hc.fst_ne_snd i j)
    · exact absurd h.symm (hc.fst_ne_snd j i)
    · exact hc.snd_eq h
  have hlinks : ∀ B ∈ (chain x a b c K).blocks, ∃ i, B = linkBlock x c i := by
    intro B hB
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    exact ⟨i, rfl⟩
  have hLx : ∀ i, stepL a c i ≠ x := by
    intro i
    rcases stepL_cases a c i with ⟨-, h⟩ | ⟨j, -, h⟩
    · rw [h]; exact hxa.symm
    · rw [h]; exact (hx2 j).symm
  have hRx : ∀ i, stepR b c i ≠ x := by
    intro i
    rcases stepR_cases b c i with ⟨-, h⟩ | ⟨j, -, h⟩
    · rw [h]; exact hxb.symm
    · rw [h]; exact (hx1 j).symm
  have hLR : ∀ i, stepL a c i ≠ stepR b c i := by
    intro i h
    rcases stepL_cases a c i with ⟨h0, h1⟩ | ⟨j, -, h1⟩ <;>
      rcases stepR_cases b c i with ⟨h2, h3⟩ | ⟨k, -, h3⟩
    · rw [h0] at h2
      have := congrArg Fin.val h2
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    · exact (hX k).1 (by rw [← h3, ← h, h1]; exact ha)
    · exact (hX j).2 (by rw [← h1, h, h3]; exact hb)
    · exact hc.fst_ne_snd k j (by rw [← h3, ← h, h1])
  -- a step is not contained in a link block
  have hsl : ∀ i j, stepL a c i ∈ linkBlock x c j → stepR b c i ∈ linkBlock x c j → False := by
    intro i j h1 h2
    rcases stepL_cases a c i with ⟨-, h3⟩ | ⟨k, hk, h3⟩
    · exact hLx i (hroot j _ h1 (by rw [h3]; exact ha))
    rcases stepR_cases b c i with ⟨-, h4⟩ | ⟨l, hl, h4⟩
    · exact hRx i (hroot j _ h2 (by rw [h4]; exact hb))
    have e1 : k = j := hshare k j _ (by rw [h3]; simp [linkBlock]) h1 (hLx i)
    have e2 : l = j := hshare l j _ (by rw [h4]; simp [linkBlock]) h2 (hRx i)
    rw [hk, e1, e2] at hl
    have := congrArg Fin.val hl
    simp at this
  have hstep : ∀ e ∈ (chain x a b c K).free, ∃ i ∉ K, e = step a b c i := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    exact ⟨i, mem_compl.1 hi, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_union.1 hB with hB | hB
    · exact hcomp.packing.1 B hB
    · obtain ⟨i, rfl⟩ := hlinks B hB
      exact card_triple (hx1 i) (hx2 i) (hc.fst_ne_snd i i)
  · intro u v huv B hB B' hB' hu hv hu' hv'
    rcases mem_union.1 hB with hB | hB <;> rcases mem_union.1 hB' with hB' | hB'
    · exact hcomp.packing.2 u v huv B hB B' hB' hu hv hu' hv'
    · obtain ⟨i, rfl⟩ := hlinks B' hB'
      exact absurd ((hroot i u hu' (hS.1 B hB u hu)).trans (hroot i v hv' (hS.1 B hB v hv)).symm) huv
    · obtain ⟨i, rfl⟩ := hlinks B hB
      exact absurd ((hroot i u hu (hS.1 B' hB' u hu')).trans
        (hroot i v hv (hS.1 B' hB' v hv')).symm) huv
    · obtain ⟨i, rfl⟩ := hlinks B hB
      obtain ⟨j, rfl⟩ := hlinks B' hB'
      by_cases hux : u = x
      · rw [hshare i j v hv hv' fun h => huv (hux.trans h.symm)]
      · rw [hshare i j u hu hu' hux]
  · intro e he
    rcases mem_union.1 he with he | he
    · exact hcomp.proper e he
    · obtain ⟨i, -, rfl⟩ := hstep e he
      simpa [step] using hLR i
  · rw [Finset.disjoint_left]
    intro e
    induction e with | _ u v =>
    intro he hb'
    obtain ⟨huv, B, hB, hu, hv⟩ := mem_blockPairs.1 hb'
    rcases mem_union.1 he with he | he <;> rcases mem_union.1 hB with hB | hB
    · exact Finset.disjoint_left.1 hcomp.disjoint he (mem_blockPairs.2 ⟨huv, B, hB, hu, hv⟩)
    · obtain ⟨i, rfl⟩ := hlinks B hB
      exact huv ((hroot i u hu (hS.2 _ he u (Sym2.mem_mk_left _ _))).trans
        (hroot i v hv (hS.2 _ he v (Sym2.mem_mk_right _ _))).symm)
    · obtain ⟨i, -, hi⟩ := hstep _ he
      obtain ⟨w, hw, hw'⟩ := exists_fresh_mem_step (a := a) (b := b) hm hX i
      rw [← hi] at hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hw' (hS.1 B hB _ hu)
      · exact hw' (hS.1 B hB _ hv)
    · obtain ⟨i, -, hi⟩ := hstep _ he
      obtain ⟨j, rfl⟩ := hlinks B hB
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsl i j hu hv
      · exact hsl i j hv hu
  · intro u v huv
    rcases mem_pairs.1 huv with he | hb'
    · rcases mem_union.1 he with he | he
      · exact hcomp.avoids u v (mem_pairs.2 (Or.inl he))
      · obtain ⟨i, hi, h⟩ := hstep _ he
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hF2 i hi
        · exact fun h => hF2 i hi h.symm
    · obtain ⟨hne, B, hB, hu, hv⟩ := mem_blockPairs.1 hb'
      rcases mem_union.1 hB with hB | hB
      · exact hcomp.avoids u v (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨hne, B, hB, hu, hv⟩)))
      · obtain ⟨i, rfl⟩ := hlinks B hB
        exact hF1 i u hu v hv

end Injective

end Chains

end StsV4.Local
