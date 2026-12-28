module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The Asymptotic Number of Steiner Triple Systems — Palomar Challenge

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Standalone Mathlib-only challenge specification for the main results of *The Asymptotic Number of
Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760):

* Theorem 1.1, the asymptotic number of Steiner triple systems (`main_thm_1_1`,
  `main_thm_1_1_log`);
* Theorem 1.2, partial Steiner triple systems (`main_thm_1_2_ratio`, `main_thm_1_2_count`);
* Theorem 1.3, pinning the degrees of the leave (`main_thm_1_3`, `main_thm_1_3_log`);
* Lemma 2.1, the reserve pattern factorization, with the exact identity for `H = 3`
  (`lemma_2_1_independent`, `lemma_2_1_bounds`, `lemma_2_1_sum`, `lemma_2_1_finite_ledger`);
* Proposition 2.2, the asymptotic ledger (`prop_2_2`).

Every `sorry` in this file is an intentional challenge placeholder. Uniform asymptotic statements
are written with explicit quantifiers: a bound `X = Y (1 + o(1))` that is uniform over a class reads
`∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ (members of the class), |X / Y - 1| ≤ ε`.
-/

@[expose] public section

namespace PalomarStsV4

open Filter Topology

/-! ### Block systems and leaves -/

section Blocks

variable {α : Type*}

/-- A packing: a set of `3`-element blocks such that every pair of distinct points lies in at most
one block. -/
def IsPacking (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
    ∀ u v : α, u ≠ v → ∀ b ∈ B, ∀ b' ∈ B, u ∈ b → v ∈ b → u ∈ b' → v ∈ b' → b = b'

/-- A Steiner triple system: a set of `3`-element blocks such that every pair of distinct points
lies in exactly one block. -/
def IsSTS (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧ ∀ u v : α, u ≠ v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

/-- Packings with exactly `l` blocks on the point set `α`. -/
abbrev PackingOn (α : Type*) (l : ℕ) := {B : Finset (Finset α) // IsPacking B ∧ B.card = l}

noncomputable instance [Fintype α] (l : ℕ) : Fintype (PackingOn α l) := Fintype.ofFinite _

/-- The leave of a set of blocks: the graph of all pairs that are not covered by a block. -/
def leaveGraph (B : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∀ b ∈ B, ¬(u ∈ b ∧ v ∈ b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun b hb hh => h.2 b hb hh.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq α] (B : Finset (Finset α)) : DecidableRel (leaveGraph B).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The edges of the leave. -/
def leaveEdges [Fintype α] [DecidableEq α] (B : Finset (Finset α)) : Finset (Sym2 α) :=
  (leaveGraph B).edgeFinset

/-- The degree `d_v` of the point `v` in the leave. -/
def leaveDeg [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (v : α) : ℕ :=
  (leaveGraph B).degree v

end Blocks

/-- Steiner triple systems on `Fin n`. -/
abbrev SteinerTripleSystem (n : ℕ) := {B : Finset (Finset (Fin n)) // IsSTS B}

/-- Partial Steiner triple systems on `Fin N` with `l` blocks. -/
abbrev PartialSTS (N l : ℕ) := PackingOn (Fin N) l

noncomputable instance (n : ℕ) : Fintype (SteinerTripleSystem n) := Fintype.ofFinite _

/-- The number `S_n` of Steiner triple systems on `n` labelled points. -/
noncomputable def stsCount (n : ℕ) : ℕ := Fintype.card (SteinerTripleSystem n)

/-- The number `a_l(N)` of packings with `l` blocks on `N` labelled points. -/
noncomputable def partialStsCount (N l : ℕ) : ℕ := Fintype.card (PartialSTS N l)

/-- The probability `ℙ_l(d = δ)` that the leave of a uniform packing with `l` blocks on `N` points
has the degree list `δ`. -/
noncomputable def degreeProb (N l : ℕ) (δ : Fin N → ℕ) : ℝ :=
  (Nat.card {P : PartialSTS N l // ∀ v, leaveDeg P.1 v = δ v} : ℝ) / partialStsCount N l

/-! ### Explicit functions -/

/-- The orders `n ≡ 1, 3 (mod 6)`. -/
def Admissible (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 3

/-- The main term of Theorem 1.1,
`√(3/2) e^{19/72} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
noncomputable def mainStsFormula (n : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (19 / 72) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) *
      Real.exp ((1 / 12 + Real.log 2 / 2) * n)

/-- `L_n + c n + C₀` with `L_n = n (n - 1) / 6 · (log n - 2)`, `c = 1/12 + log 2 / 2` and
`C₀ = 19/72 + log (3/2) / 2`. -/
noncomputable def mainStsLog (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) / 6 * (Real.log n - 2) + (1 / 12 + Real.log 2 / 2) * n +
    (19 / 72 + Real.log (3 / 2) / 2)

/-- `B_N = N (N - 1) / 6`. -/
noncomputable def blockBound (N : ℕ) : ℝ := (N : ℝ) * ((N : ℝ) - 1) / 6

/-- The coefficient `c₁(q)` of equation (1.3). -/
noncomputable def c₁ (q : ℝ) : ℝ := q * (2 - q) / (1 + q)

/-- The coefficient `c₂(q)` of equation (1.3). -/
noncomputable def c₂ (q : ℝ) : ℝ :=
  -(q * (2 * q ^ 7 + 11 * q ^ 6 + q ^ 5 - 33 * q ^ 4 + 17 * q ^ 3 + 94 * q ^ 2 + 64 * q + 36)) /
    (2 * (1 - q) * (1 + q) ^ 4)

/-- The function `f(Q)` of equation (1.4). -/
noncomputable def fFun (Q : ℝ) : ℝ := (Q - Real.log (1 + Q)) / 2 - Q ^ 2 / 12

/-- The function `g(Q)` of equation (1.4). -/
noncomputable def gFun (Q : ℝ) : ℝ :=
  1 / 6 * (Q ^ 4 / 4 + 5 * Q ^ 3 / 6 - 9 * Q ^ 2 / 2 + 15 * Q / 2 +
    27 / 2 * (1 / (1 + Q) - 1) - 2 * (1 / (1 + Q) ^ 3 - 1)) + Real.log (1 - Q ^ 2)

/-- The main term of Theorem 1.2 (ii), without the error in the exponent. -/
noncomputable def partialFormula (N I : ℕ) : ℝ :=
  1 / (I.factorial : ℝ) * (N.choose 3 : ℝ) ^ I *
    (Real.Gamma (blockBound N + 1) /
      (Real.Gamma (blockBound N - I + 1) * blockBound N ^ I)) ^ 3 *
    Real.exp (((N : ℝ) + 1) * fFun (I / blockBound N) + gFun (I / blockBound N))

/-- The main term of Theorem 1.3, equation (1.8). -/
noncomputable def pinFormula (N H : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * N * H) / 2 *
    (2 * Real.exp (-(H : ℝ)) * (H : ℝ) ^ H / (H.factorial : ℝ)) ^ N *
      (1 - 1 / (H : ℝ)) ^ (H.choose 2) * Real.exp (((H : ℝ) + 1) / 4)

/-- `P₀ = 2^{N - 1} D! / (N^D ∏_v δ_v!)` of equation (1.9). -/
noncomputable def pinP₀ (N D : ℕ) (δ : Fin N → ℕ) : ℝ :=
  2 ^ (N - 1) * (D.factorial : ℝ) / ((N : ℝ) ^ D * ∏ v, ((δ v).factorial : ℝ))

/-- The hypotheses on the degree list in Theorem 1.3: `m = H (H - 1) / 2` entries are `H - 2`, all
others are `H`, `H ≡ N - 1 (mod 2)`, and `D = N H - 2 m` satisfies `D ≡ N (N - 1) (mod 6)`. -/
def IsPinnedList (N H : ℕ) (δ : Fin N → ℕ) : Prop :=
  2 ≤ H ∧ H < N ∧ H % 2 = (N - 1) % 2 ∧ (∀ v, δ v = H - 2 ∨ δ v = H) ∧
    (Finset.univ.filter fun v => δ v = H - 2).card = H.choose 2 ∧
    (N * H - 2 * H.choose 2) % 6 = N * (N - 1) % 6

/-- The level `I = (N (N - 1) - D) / 6` with `D = N H - H (H - 1)`. -/
def level (N H : ℕ) : ℕ := (N * (N - 1) - (N * H - H * (H - 1))) / 6

/-! ### Reserve patterns -/

section Reserve

variable {α : Type*}

/-- The complement `V` of the reserve `R`, as a type. -/
abbrev Outside (R : Finset α) := {v : α // v ∉ R}

/-- A reserve pattern: an injection `τ` from the pairs of points of `R` to `V`. -/
abbrev ReservePattern (R : Finset α) := (R.powersetCard 2) ↪ Outside R

variable [DecidableEq α] {R : Finset α}

/-- The block `e ∪ {τ e}` that the pattern prescribes for the pair `e`. -/
def patternBlock (τ : ReservePattern R) (e : R.powersetCard 2) : Finset α :=
  insert (τ e : α) (e : Finset α)

/-- `B` contains the block `e ∪ {τ e}` for every pair `e ⊆ R`. -/
def Realizes (τ : ReservePattern R) (B : Finset (Finset α)) : Prop :=
  ∀ e, patternBlock τ e ∈ B

/-- The set `D_r = {τ(r r') : r' ∈ R \ {r}}` of points that the colour `r` misses. -/
def missed (τ : ReservePattern R) (r : R) : Set (Outside R) := {v | ∃ e, (r : α) ∈ e.1 ∧ τ e = v}

/-- The palette `U_r = V \ D_r`. -/
def palette (τ : ReservePattern R) (r : R) : Set (Outside R) := (missed τ r)ᶜ

open Classical in
/-- The prescribed degree list `d^*`: `H - 2` on the image of `τ` and `H` elsewhere. -/
noncomputable def dStar (τ : ReservePattern R) (v : Outside R) : ℕ :=
  if v ∈ Set.range τ then R.card - 2 else R.card

/-- `M` is a family of pairwise edge-disjoint matchings with union `G`, and `M r` is a perfect
matching of the palette `U_r`: the union of the matchings is `G`; the matchings are pairwise
edge-disjoint; every edge of `M r` lies in the palette; every point of the palette is matched exactly
once by `M r`. -/
def IsReserveColouring (τ : ReservePattern R) (G : SimpleGraph (Outside R))
    (M : R → SimpleGraph (Outside R)) : Prop :=
  (∀ v w, G.Adj v w ↔ ∃ r, (M r).Adj v w) ∧
  (∀ r r' v w, (M r).Adj v w → (M r').Adj v w → r = r') ∧
  (∀ r v w, (M r).Adj v w → v ∈ palette τ r) ∧
  (∀ r v, v ∈ palette τ r → ∃! w, (M r).Adj v w)

/-- The reserve colourings of `G` that are compatible with `τ`. -/
abbrev ReserveColouring (τ : ReservePattern R) (G : SimpleGraph (Outside R)) :=
  {M : R → SimpleGraph (Outside R) // IsReserveColouring τ G M}

/-- The Steiner triple systems that realize the pattern `τ`. -/
abbrev PatternSTS (τ : ReservePattern R) := {B : Finset (Finset α) // IsSTS B ∧ Realizes τ B}

variable [Fintype α]

noncomputable instance (τ : ReservePattern R) (G : SimpleGraph (Outside R)) :
    Fintype (ReserveColouring τ G) := Fintype.ofFinite _

noncomputable instance (τ : ReservePattern R) : Fintype (PatternSTS τ) := Fintype.ofFinite _

/-- The number `col_τ(G)` of reserve colourings of `G`. -/
noncomputable def col (τ : ReservePattern R) (G : SimpleGraph (Outside R)) : ℕ :=
  Fintype.card (ReserveColouring τ G)

/-- The number `Q_H` of Steiner triple systems that realize the pattern `τ`. -/
noncomputable def QH (τ : ReservePattern R) : ℕ := Fintype.card (PatternSTS τ)

/-- The packings on `V` at the level `I` whose leave has the degree list `d^*`. -/
abbrev PinnedPacking (τ : ReservePattern R) :=
  {P : PackingOn (Outside R) (level (Fintype.card (Outside R)) R.card) //
    ∀ v, leaveDeg P.1 v = dStar τ v}

noncomputable instance (τ : ReservePattern R) : Fintype (PinnedPacking τ) := Fintype.ofFinite _

/-- The number `a_I` of packings on `V` at the level of the pattern lemma. -/
noncomputable def aI (R : Finset α) : ℕ :=
  Fintype.card (PackingOn (Outside R) (level (Fintype.card (Outside R)) R.card))

/-- The probability `ℙ_I(d = d^*)` for a uniform packing at the level `I`. -/
noncomputable def pinProb (τ : ReservePattern R) : ℚ :=
  (Fintype.card (PinnedPacking τ) : ℚ) / aI R

/-- The conditional mean `𝔼_I[col_τ(𝓛) | d = d^*]`. -/
noncomputable def pinnedMeanCol (τ : ReservePattern R) : ℚ :=
  (∑ P : PinnedPacking τ, (col τ (leaveGraph P.1.1) : ℚ)) / Fintype.card (PinnedPacking τ)

open Classical in
/-- The graphs on `V` with the degree list `d^*`. -/
noncomputable def pinnedGraphs (τ : ReservePattern R) : Finset (SimpleGraph (Outside R)) :=
  Finset.univ.filter fun G => ∀ v, G.degree v = dStar τ v

/-- The mean `𝔼_𝔾[col_τ]` over uniformly random graphs on `V` with the degree list `d^*`. -/
noncomputable def randomMeanCol (τ : ReservePattern R) : ℚ :=
  (∑ G ∈ pinnedGraphs τ, (col τ G : ℚ)) / (pinnedGraphs τ).card

/-- `U_H = (N)_m · a_I · ℙ_I(d = d^*) · 𝔼_𝔾[col_τ]` of equation (2.5), with the actual values of the
four factors (not their asymptotic main terms). -/
noncomputable def UH (τ : ReservePattern R) : ℚ :=
  (((Fintype.card α - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * aI R * pinProb τ *
    randomMeanCol τ

end Reserve

/-- The error term `ϱ = (C(H,3) + 3 C(H,4)) / (n - 2)` of the pattern lemma. -/
def varrho (n H : ℕ) : ℚ := ((H.choose 3 : ℚ) + 3 * (H.choose 4 : ℚ)) / ((n : ℚ) - 2)

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1.** As `n → ∞` through admissible orders,
`S_n = (1 + o(1)) √(3/2) e^{19/72} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
theorem main_thm_1_1 :
    Tendsto (fun n : ℕ => (stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) := by sorry

/-- **Theorem 1.1**, logarithmic form: `log S_n = L_n + c n + C₀ + o(1)`. -/
theorem main_thm_1_1_log :
    Tendsto (fun n : ℕ => Real.log (stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) := by sorry

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2 (i).** Uniformly over all levels `0 ≤ l < B_N` with
`h = (1 - l / B_N) (N - 1) ≥ N^{κ₀}`,
`(l + 1) a_{l+1} / (a_l C(N,3) p³) = exp(c₁(q) / (N - 2) + c₂(q) / (N - 2)² + O(1 / (N² h)))`. -/
theorem main_thm_1_2_ratio {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (l : ℝ) < blockBound N →
      ∀ q p h : ℝ, q = l / blockBound N → p = 1 - q → h = p * ((N : ℝ) - 1) → (N : ℝ) ^ κ₀ ≤ h →
        ∃ θ : ℝ, |θ| ≤ C / ((N : ℝ) ^ 2 * h) ∧
          ((l : ℝ) + 1) * partialStsCount N (l + 1) /
              (partialStsCount N l * (N.choose 3 : ℝ) * p ^ 3) =
            Real.exp (c₁ q / ((N : ℝ) - 2) + c₂ q / ((N : ℝ) - 2) ^ 2 + θ) := by sorry

/-- **Theorem 1.2 (ii).** Uniformly over all `0 ≤ I < B_N` with `N (1 - I / B_N) ≥ N^{κ₀}`, the
number `a_I` equals its main term up to a factor `exp(O(log N / N))`. -/
theorem main_thm_1_2_count {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (partialStsCount N I : ℝ) = partialFormula N I * Real.exp θ := by sorry

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3.** Fix `0 < κ < 1/3` and let `H ≍ N^κ`. Then
`ℙ_I(d = d^*) = (1 + o(1)) √(2πNH) / 2 · (2 e^{-H} H^H / H!)^N (1 - 1/H)^m e^{(H + 1) / 4}`. -/
theorem main_thm_1_3 {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          |degreeProb N (level N H) δ / pinFormula N H - 1| ≤ ε := by sorry

/-- **Theorem 1.3**, comparison with the parity-conditioned multinomial model:
`log (ℙ_I(d = d^*) / P₀) = (H + 1) / 4 + o(1)`. -/
theorem main_thm_1_3_log {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          0 < degreeProb N (level N H) δ ∧
            |Real.log (degreeProb N (level N H) δ / pinP₀ N (N * H - 2 * H.choose 2) δ) -
              ((H : ℝ) + 1) / 4| ≤ ε := by sorry

/-! ### Lemma 2.1 and the exact identity for `H = 3` -/

section PatternLemma

variable {n : ℕ} {R : Finset (Fin n)}

/-- **Lemma 2.1**, independence: `Q_H` does not depend on the injection `τ` (nor on the choice of the
reserve of `H` points). -/
theorem lemma_2_1_independent {R' : Finset (Fin n)} (h : R.card = R'.card) (τ : ReservePattern R)
    (τ' : ReservePattern R') : QH τ = QH τ' := by sorry

/-- **Lemma 2.1, equation (2.1).** `(1 - ϱ) S_n ≤ (N)_m Q_H ≤ S_n`. The hypotheses `n ≥ 7` and `n`
admissible of the paper are not needed, and `m ≤ N` follows from the existence of `τ`. -/
theorem lemma_2_1_bounds (τ : ReservePattern R) :
    (1 - varrho n R.card) * stsCount n ≤
        (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ∧
      (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ≤ stsCount n := by sorry

/-- **Lemma 2.1, equation (2.2).** `Q_H = ∑_𝓟 col_τ(𝓛(𝓟))`, where `𝓟` runs over the packings on `V`
whose leave has the degree list `d^*`. -/
theorem lemma_2_1_sum (τ : ReservePattern R) :
    QH τ = ∑ P : PinnedPacking τ, col τ (leaveGraph P.1.1) := by sorry

/-- **Equation (2.6).** For a reserve of three points,
`(n - 3) / (n - 2) · S_n = (N)_3 · a_I · ℙ_I(d = d^*) · 𝔼_I[col_τ(𝓛) | d = d^*]`, exactly. -/
theorem lemma_2_1_finite_ledger (hR : R.card = 3) (τ : ReservePattern R) :
    ((n : ℚ) - 3) / ((n : ℚ) - 2) * stsCount n =
      (((n - 3).descFactorial 3 : ℕ) : ℚ) * partialStsCount (n - 3) (level (n - 3) 3) *
        pinProb τ * pinnedMeanCol τ := by sorry

end PatternLemma

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2 (the ledger).** Fix `0 < a < 1/100`. If `n → ∞` is admissible and `H ≍ n^a`,
then `log U_H = L_n + c n + C₀ + o(1)`. -/
theorem prop_2_2 {a A₁ A₂ : ℝ} (h0 : 0 < a) (h1 : a < 1 / 100) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ R : Finset (Fin n),
      A₁ * (n : ℝ) ^ a ≤ R.card → (R.card : ℝ) ≤ A₂ * (n : ℝ) ^ a → ∀ τ : ReservePattern R,
        0 < UH τ ∧ |Real.log (UH τ : ℝ) - mainStsLog n| ≤ ε := by sorry

end PalomarStsV4
