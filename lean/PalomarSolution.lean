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
public import StsV4

/-!
# The Asymptotic Number of Steiner Triple Systems — Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The 11 statements of `PalomarChallenge` for *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760), with the same names and the same statements. Each proof is a term that forwards to
the library `StsV4`:

* Theorem 1.1 (`main_thm_1_1`, `main_thm_1_1_log`), Theorem 1.2 (`main_thm_1_2_ratio`, `main_thm_1_2_count`),
  Theorem 1.3 (`main_thm_1_3`, `main_thm_1_3_log`);
* Lemma 2.1 (`lemma_2_1_independent`, `lemma_2_1_bounds`, `lemma_2_1_sum`, `lemma_2_1_finite_ledger`);
* Proposition 2.2 (`prop_2_2`).

`PalomarChallenge` is not among the modules behind this file. The definitions come from `StsV4.PalomarDefs`, a
copy of the definitions of the challenge; `scripts/KernelComparator.lean` compares the two copies and the 11
statements in the kernel terms.
-/

@[expose] public section

namespace PalomarStsV4

open Filter Topology

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1.** As `n → ∞` through admissible orders,
`S_n = (1 + o(1)) √(3/2) e^{19/72} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
theorem main_thm_1_1 :
    Tendsto (fun n : ℕ => (stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) :=
  StsV4.Main.main_thm_1_1

/-- **Theorem 1.1**, logarithmic form: `log S_n = L_n + c n + C₀ + o(1)`. -/
theorem main_thm_1_1_log :
    Tendsto (fun n : ℕ => Real.log (stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) :=
  StsV4.Main.main_thm_1_1_log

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
            Real.exp (c₁ q / ((N : ℝ) - 2) + c₂ q / ((N : ℝ) - 2) ^ 2 + θ) :=
  StsV4.Main.main_thm_1_2_ratio h0 h1

/-- **Theorem 1.2 (ii).** Uniformly over all `0 ≤ I < B_N` with `N (1 - I / B_N) ≥ N^{κ₀}`, the
number `a_I` equals its main term up to a factor `exp(O(log N / N))`. -/
theorem main_thm_1_2_count {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (partialStsCount N I : ℝ) = partialFormula N I * Real.exp θ :=
  StsV4.Main.main_thm_1_2_count h0 h1

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3.** Fix `0 < κ < 1/3` and let `H ≍ N^κ`. Then
`ℙ_I(d = d^*) = (1 + o(1)) √(2πNH) / 2 · (2 e^{-H} H^H / H!)^N (1 - 1/H)^m e^{(H + 1) / 4}`. -/
theorem main_thm_1_3 {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          |degreeProb N (level N H) δ / pinFormula N H - 1| ≤ ε :=
  StsV4.Main.main_thm_1_3 h0 h1 hA₁ hA₂

/-- **Theorem 1.3**, comparison with the parity-conditioned multinomial model:
`log (ℙ_I(d = d^*) / P₀) = (H + 1) / 4 + o(1)`. -/
theorem main_thm_1_3_log {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          0 < degreeProb N (level N H) δ ∧
            |Real.log (degreeProb N (level N H) δ / pinP₀ N (N * H - 2 * H.choose 2) δ) -
              ((H : ℝ) + 1) / 4| ≤ ε :=
  StsV4.Main.main_thm_1_3_log h0 h1 hA₁ hA₂

/-! ### Lemma 2.1 and the exact identity for `H = 3` -/

section PatternLemma

variable {n : ℕ} {R : Finset (Fin n)}

/-- **Lemma 2.1**, independence: `Q_H` does not depend on the injection `τ` (nor on the choice of the
reserve of `H` points). -/
theorem lemma_2_1_independent {R' : Finset (Fin n)} (h : R.card = R'.card) (τ : ReservePattern R)
    (τ' : ReservePattern R') : QH τ = QH τ' :=
  StsV4.QH_eq h τ τ'

/-- **Lemma 2.1, equation (2.1).** `(1 - ϱ) S_n ≤ (N)_m Q_H ≤ S_n`. The hypotheses `n ≥ 7` and `n`
admissible of the paper are not needed, and `m ≤ N` follows from the existence of `τ`. -/
theorem lemma_2_1_bounds (τ : ReservePattern R) :
    (1 - varrho n R.card) * stsCount n ≤
        (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ∧
      (((n - R.card).descFactorial (R.card.choose 2) : ℕ) : ℚ) * QH τ ≤ stsCount n :=
  StsV4.pattern_bounds τ

/-- **Lemma 2.1, equation (2.2).** `Q_H = ∑_𝓟 col_τ(𝓛(𝓟))`, where `𝓟` runs over the packings on `V`
whose leave has the degree list `d^*`. -/
theorem lemma_2_1_sum (τ : ReservePattern R) :
    QH τ = ∑ P : PinnedPacking τ, col τ (leaveGraph P.1.1) :=
  StsV4.QH_eq_sum_col τ

/-- **Equation (2.6).** For a reserve of three points,
`(n - 3) / (n - 2) · S_n = (N)_3 · a_I · ℙ_I(d = d^*) · 𝔼_I[col_τ(𝓛) | d = d^*]`, exactly. -/
theorem lemma_2_1_finite_ledger (hR : R.card = 3) (τ : ReservePattern R) :
    ((n : ℚ) - 3) / ((n : ℚ) - 2) * stsCount n =
      (((n - 3).descFactorial 3 : ℕ) : ℚ) * partialStsCount (n - 3) (level (n - 3) 3) *
        pinProb τ * pinnedMeanCol τ :=
  StsV4.finite_ledger_factorized hR τ

end PatternLemma

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2 (the ledger).** Fix `0 < a < 1/100`. If `n → ∞` is admissible and `H ≍ n^a`,
then `log U_H = L_n + c n + C₀ + o(1)`. -/
theorem prop_2_2 {a A₁ A₂ : ℝ} (h0 : 0 < a) (h1 : a < 1 / 100) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ R : Finset (Fin n),
      A₁ * (n : ℝ) ^ a ≤ R.card → (R.card : ℝ) ≤ A₂ * (n : ℝ) ^ a → ∀ τ : ReservePattern R,
        0 < UH τ ∧ |Real.log (UH τ : ℝ) - mainStsLog n| ≤ ε :=
  StsV4.Main.prop_2_2 h0 h1 hA₁ hA₂

end PalomarStsV4

end
