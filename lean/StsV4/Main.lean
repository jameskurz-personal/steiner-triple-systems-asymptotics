module

public import StsV4.Ledger.Bridge
public import StsV4.Pinning.Theorem13
public import StsV4.Host.ConfigBridge

/-!
# The main theorems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The main results of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760), without hypotheses.

* `prop_2_2`: **Proposition 2.2**, the ledger.
* `main_thm_1_1_log`, `main_thm_1_1`: **Theorem 1.1**, the asymptotic number of Steiner triple systems.
* `main_thm_1_2_ratio`, `main_thm_1_2_count`: **Theorem 1.2**; `main_thm_1_3`, `main_thm_1_3_log`: **Theorem 1.3**.
* `theorem_1_4_i`, `theorem_1_4_ii`, `theorem_1_4_iii_factorial_moments`, `theorem_1_4_iii_poisson_prob`,
  `theorem_1_4_iii_poisson_positive`: **Theorem 1.4**, fixed configurations and Fano subsystems.
* `proposition_5_1`, `proposition_6_2`, `proposition_6_3`, `corollary_6_4`: the results of Sections 5 and 6 in the
  range that is used.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace StsV4.Main

open Finset Filter Topology Real StsV4.Three
open PalomarStsV4 (Admissible UH mainStsLog mainStsFormula blockBound partialFormula IsPinnedList degreeProb
  pinFormula pinP₀)
open StsV4.Prob.Finite (uExp uProb)
open StsV4.Host.Configurations (Sys orders)

/-! ### Theorems 1.2 and 1.3 -/

/-- **Theorem 1.2 (i).** -/
theorem main_thm_1_2_ratio {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (l : ℝ) < blockBound N →
      ∀ q p h : ℝ, q = l / blockBound N → p = 1 - q → h = p * ((N : ℝ) - 1) → (N : ℝ) ^ κ₀ ≤ h →
        ∃ θ : ℝ, |θ| ≤ C / ((N : ℝ) ^ 2 * h) ∧
          ((l : ℝ) + 1) * PalomarStsV4.partialStsCount N (l + 1) /
              (PalomarStsV4.partialStsCount N l * (N.choose 3 : ℝ) * p ^ 3) =
            Real.exp (PalomarStsV4.c₁ q / ((N : ℝ) - 2) + PalomarStsV4.c₂ q / ((N : ℝ) - 2) ^ 2 + θ) :=
  Partial.Theorem12.main_thm_1_2_ratio h0 h1

/-- **Theorem 1.2 (ii).** -/
theorem main_thm_1_2_count {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (PalomarStsV4.partialStsCount N I : ℝ) = partialFormula N I * Real.exp θ :=
  Partial.Theorem12.main_thm_1_2_count h0 h1

/-- **Theorem 1.3.** -/
theorem main_thm_1_3 {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          |degreeProb N (PalomarStsV4.level N H) δ / pinFormula N H - 1| ≤ ε :=
  Pinning.Theorem13.theorem_1_3 h0 h1 hA₁ hA₂

/-- **Theorem 1.3**, comparison with the parity-conditioned multinomial model. -/
theorem main_thm_1_3_log {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          0 < degreeProb N (PalomarStsV4.level N H) δ ∧
            |Real.log (degreeProb N (PalomarStsV4.level N H) δ / pinP₀ N (N * H - 2 * H.choose 2) δ) -
              ((H : ℝ) + 1) / 4| ≤ ε :=
  Pinning.Theorem13.theorem_1_3_log h0 h1 hA₁ hA₂

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2 (the ledger).** Fix `0 < a < 1/100`. If `n → ∞` is admissible and `H ≍ n^a`, then
`log U_H = L_n + c n + C₀ + o(1)`. -/
theorem prop_2_2 {a A₁ A₂ : ℝ} (h0 : 0 < a) (h1 : a < 1 / 100) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n → ∀ R : Finset (Fin n),
      A₁ * (n : ℝ) ^ a ≤ R.card → (R.card : ℝ) ≤ A₂ * (n : ℝ) ^ a → ∀ τ : ReservePattern R,
        0 < UH τ ∧ |Real.log (UH τ : ℝ) - mainStsLog n| ≤ ε :=
  Ledger.Bridge.prop_2_2_of_thm13
    (fun {_ _ _} h0 h1 hA₁ hA₂ => Pinning.Theorem13.theorem_1_3_log h0 h1 hA₁ hA₂) h0 h1 hA₁ hA₂

/-! ### Theorem 1.1 -/

/-- **Proposition 5.1**, as the input of Section 6. -/
theorem proposition_5_1 : TwoReserves.Proposition51 :=
  ⟨fun hc hk hC hr => Colour.Moments.palette_moments hc hk hC hr⟩

/-- The two definitions of `U_H` agree. -/
lemma U_eq {n : ℕ} {R : Finset (Fin n)} (τ : ReservePattern R) : (TwoReserves.U τ : ℚ) = UH τ := by
  have h1 : TwoReserves.randomMean τ = PalomarStsV4.randomMeanCol τ := by
    unfold TwoReserves.randomMean PalomarStsV4.randomMeanCol
    have h2 : TwoReserves.pinnedGraphs τ = PalomarStsV4.pinnedGraphs τ := by
      ext G
      unfold TwoReserves.pinnedGraphs PalomarStsV4.pinnedGraphs
      rw [mem_filter, mem_filter]
      refine and_congr_right fun _ => forall_congr' fun v => ?_
      exact Eq.congr (by congr!) rfl
    rw [h2]
    rfl
  unfold TwoReserves.U UH
  rw [h1]
  rfl

/-- A reserve of `H` points has a pattern if there are enough other points. -/
lemma exists_pattern {n : ℕ} {R : Finset (Fin n)} (h : R.card.choose 2 ≤ n - R.card) :
    Nonempty (ReservePattern R) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_coe, card_powersetCard, card_outside, Fintype.card_fin]

/-- **Theorem 1.1 with an error bound:** for every `ε > 0` and all large admissible `n`,
`|log S_n - (L_n + c n + C₀)| ≤ ε`. -/
theorem log_count {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n →
    |Real.log (stsCount n) - mainStsLog n| ≤ ε := by
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := by positivity
  have hκ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨η, hη, k₀, hred⟩ := TwoReserves.with_ledger proposition_5_1 hδ0 (min_le_right _ _)
  obtain ⟨N₁, h1⟩ := Host.SchemeBridge.fourth_moment hκ le_rfl hη
  obtain ⟨N₂, h2⟩ := prop_2_2 (a := 1 / 200) (A₁ := 1 / 2) (A₂ := 3) hκ (by norm_num) (by norm_num)
    (by norm_num) (δ / 6) (by positivity)
  obtain ⟨N₃, h3⟩ := Colour.PaletteBridge.range_large hκ le_rfl (show (1 : ℝ) ≤ 2 by norm_num)
    (max 152 k₀)
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn hadm => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
  have hR := Host.ConfigBridge.floor_range hκ n4
  have hfl := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ) by positivity)
  have h1' := h1 n n1 hadm
  generalize ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊ = k at hR hfl h1'
  obtain ⟨g1, g2⟩ := h3 k n n3 hR
  rw [max_le_iff] at g1
  have hk : 152 ≤ k := by exact_mod_cast g1.1
  have hk0 : k₀ ≤ k := by exact_mod_cast g1.2
  obtain ⟨g3, g4⟩ := TwoReserves.room_of_range hk g2
  -- a reserve of `3 k` points, its groups and a pattern
  obtain ⟨R, -, hRc⟩ := exists_subset_card_eq (show 3 * k ≤ (univ : Finset (Fin n)).card by
    rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Exchangeable.split_exists hRc
  obtain ⟨τ⟩ := exists_pattern (R := R) (by
    rw [hRc]
    refine (Nat.choose_le_pow (3 * k) 2).trans (le_trans ?_ g3)
    calc (3 * k) ^ 2 = 9 * k ^ 2 := by ring
      _ ≤ 100000 * k ^ 7 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num)))
  set u := TwoReserves.smaller (TwoReserves.last_sub s) τ with hu
  have hlast := TwoReserves.last_card s
  have hlo := hR.lo
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have b1 := h2 n n2 hadm (TwoReserves.last s) (by rw [hlast]; linarith) (by rw [hlast]; linarith) u
  have b2 := h2 n n2 hadm R (by rw [hRc]; push_cast; linarith) (by rw [hRc]; push_cast; linarith) τ
  rw [← U_eq] at b1 b2
  have h4 := hred k hk0 n g2 hadm s τ u (mainStsLog n) (h1' R s τ).2.2 b1.2
    ⟨by exact_mod_cast b2.1, b2.2⟩
  exact h4.1.trans (min_le_left _ _)

/-- **Theorem 1.1**, logarithmic form: `log S_n = L_n + c n + C₀ + o(1)`. -/
theorem main_thm_1_1_log :
    Tendsto (fun n : ℕ => Real.log (PalomarStsV4.stsCount n) - mainStsLog n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n₀, h⟩ := log_count (half_pos hε)
  refine eventually_inf_principal.2 ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn hadm
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (h n hn hadm) (half_lt_self hε)

/-- **Theorem 1.1.** As `n → ∞` through admissible orders,
`S_n = (1 + o(1)) √(3/2) e^{19/72} (n / e²)^{n (n - 1) / 6} exp((1/12 + log 2 / 2) n)`. -/
theorem main_thm_1_1 :
    Tendsto (fun n : ℕ => (PalomarStsV4.stsCount n : ℝ) / mainStsFormula n)
      (atTop ⊓ 𝓟 {n | Admissible n}) (𝓝 1) := by
  have h := main_thm_1_1_log.rexp
  rw [Real.exp_zero] at h
  refine h.congr' (eventually_inf_principal.2 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn hadm
  have hS : (0 : ℝ) < PalomarStsV4.stsCount n := by exact_mod_cast Existence.kirkman_existence n hadm
  rw [Real.exp_sub, Real.exp_log hS, Ledger.Bridge.formula n hn]

/-! ### Sections 6 and 7 in the range that is used -/

/-- **Proposition 6.2** without hypotheses: for `k = ⌊n^{1/200}⌋`, `H = 3 k` and all large admissible `n`, uniformly
over the reserves, their groupings and their patterns, `Q_H` and `c₀ 𝔼 (f_1 f_2 W)` agree with the common reference
scale `c₀³ |𝒬| w` up to the factor `1 + O(t)`. -/
theorem proposition_6_2 {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n →
    ∀ (R : Finset (Fin n)) (s : Exchangeable.Split R ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊) (τ : ReservePattern R),
      let A := Exchangeable.c s τ 0 ^ 3 * Fintype.card (Exchangeable.Q s τ) * Exchangeable.w s τ
      |(QH τ : ℝ) / A - 1| ≤ 9 * t ∧ |Exchangeable.c s τ 0 * Reduction.pairSum s τ / A - 1| ≤ 3 * t := by
  have hκ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨N₁, h1⟩ := Host.SchemeBridge.fourth_moment hκ le_rfl (show 0 < t ^ 2 by positivity)
  obtain ⟨N₂, h2⟩ := Host.ConfigBridge.pair_moments hκ le_rfl (show 0 < t ^ 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn hadm R s τ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hq, hD, hy⟩ := h2 n hn.2 hadm R s τ
  exact Reduction.proposition62 s τ hq ht ht' (h1 n hn.1 hadm R s τ).2.2 hy

/-- **Proposition 6.3** without hypotheses: for `k = ⌊n^{1/200}⌋`, `H = 3 k` and all large admissible `n`, the
logarithm of the sum of `c₀ 𝔼 (f_1 f_2 W)` over all patterns of a reserve of `3 k` points agrees with `log U_k` of
the last group up to `ε`. -/
theorem proposition_6_3 {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n →
    ∀ (R : Finset (Fin n)) (s : Exchangeable.Split R ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊) (_ : ReservePattern R)
      (u : ReservePattern (TwoReserves.last s)),
      0 < TwoReserves.combined s ∧
        |Real.log (TwoReserves.combined s) - Real.log (UH u : ℝ)| ≤ ε := by
  have hκ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨N₁, h1⟩ := Colour.PaletteBridge.range_large hκ le_rfl (show (1 : ℝ) ≤ 2 by norm_num)
    (max 152 (25 / ε))
  refine ⟨max N₁ 1, fun n hn hadm R s τ u => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have hR := Host.ConfigBridge.floor_range hκ hn.2
  generalize ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊ = k at s hR
  obtain ⟨g1, g2⟩ := h1 k n hn.1 hR
  rw [max_le_iff] at g1
  have hk : 152 ≤ k := by exact_mod_cast g1.1
  have hk0 : (0 : ℝ) < k := by linarith [g1.1]
  have h6 := (TwoReserves.room_of_range hk g2).2
  obtain ⟨r1, r2, r3⟩ := TwoReserves.rate_large hk g2
  have hrε : 25 / (k : ℝ) ≤ ε := by
    have := g1.2
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hk0]; linarith
  have hroot : TwoReserves.rootRate n (3 * k) ≤ 1 / 2 := r2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [g1.1])
  have hvar : varrho n (TwoReserves.last s).card < 1 := by
    have h2 : varrho n (TwoReserves.last s).card ≤ varrho n (3 * k) := by
      unfold varrho
      have h3 : (TwoReserves.last s).card ≤ 3 * k := by rw [TwoReserves.last_card]; omega
      have h4 : (2 : ℚ) < n := by exact_mod_cast (show 2 < n by omega)
      gcongr
    have h5 : (varrho n (3 * k) : ℝ) < 1 := r1.trans_lt (by
      rw [div_lt_one hk0]; linarith [g1.1])
    exact h2.trans_lt (by exact_mod_cast h5)
  have hmean := TwoReserves.paletteMean_of_bounds s proposition_5_1 u hk h6 g2 hadm
  obtain ⟨h7, h8⟩ := TwoReserves.proposition63 s hmean (Exchangeable.QH_pos u hadm hvar) (by omega) h6 hroot τ
  rw [U_eq] at h8
  refine ⟨h7, h8.trans (le_trans ?_ hrε)⟩
  have h9 := (TwoReserves.colour_rate hk).2
  have h10 : 4 * (k : ℝ) * TwoReserves.rootRate n (3 * k) ≤ 4 / k := by
    calc _ ≤ 4 * (k : ℝ) * (1 / (k : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  unfold TwoReserves.reserveError
  calc _ ≤ 2 * (10 / (k : ℝ)) + 1 / k + 4 / k := by gcongr
    _ = 25 / k := by ring

/-- **Corollary 6.4** without hypotheses: `log S_n = log U_k + o(1)` for `k = ⌊n^{1/200}⌋`, uniformly over the
patterns of the reserve of `k` points. -/
theorem corollary_6_4 {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Admissible n →
    ∀ (R : Finset (Fin n)) (s : Exchangeable.Split R ⌊(n : ℝ) ^ (1 / 200 : ℝ)⌋₊) (_ : ReservePattern R)
      (u : ReservePattern (TwoReserves.last s)),
      0 < UH u ∧ |Real.log (stsCount n) - Real.log (UH u : ℝ)| ≤ ε := by
  have hκ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨η, hη, k₀, hred⟩ := TwoReserves.uniform_reduction proposition_5_1 hε
  obtain ⟨N₁, h1⟩ := Host.SchemeBridge.fourth_moment hκ le_rfl hη
  obtain ⟨N₂, h2⟩ := Colour.PaletteBridge.range_large hκ le_rfl (show (1 : ℝ) ≤ 2 by norm_num) k₀
  refine ⟨max N₁ (max N₂ 1), fun n hn hadm R s τ u => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨g1, g2⟩ := h2 _ n hn.2.1 (Host.ConfigBridge.floor_range hκ hn.2.2)
  obtain ⟨h3, h4⟩ := hred _ (by exact_mod_cast g1) n g2 hadm s τ u (h1 n hn.1 hadm R s τ).2.2
  rw [U_eq] at h3 h4
  exact ⟨by exact_mod_cast h3, h4⟩

/-! ### Theorem 1.4 -/

/-- **Theorem 1.4 (i).** For every fixed `b`, uniformly over all partial systems `𝒬` on `[n]` with `b` blocks,
`ℙ(𝒬 ⊆ 𝐒) = (1 + o(1)) n^{-b}`. -/
theorem theorem_1_4_i (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop ⊓ 𝓟 {n : ℕ | Admissible n}, ∀ Q : Finset (Finset (Fin n)), IsPacking Q → Q.card = b →
      |uProb (fun S : SteinerTripleSystem n => Q ⊆ S.1) * (n : ℝ) ^ b - 1| ≤ ε :=
  Host.Configurations.thm_1_4_i_of_host_law Host.ConfigBridge.inputs b ε hε

/-- **Theorem 1.4 (ii).** For a fixed partial system `𝒬` with `v` points, all covered, and `b` blocks, the mean number
of copies of `𝒬` in `𝐒` is `(1 / aut 𝒬 + o(1)) n^{v - b}`. -/
theorem theorem_1_4_ii {v : ℕ} (Q : Sys v) (hQ : IsPacking Q)
    (hcov : Host.Configurations.pts Q = univ) :
    Tendsto (fun n => uExp (fun S : SteinerTripleSystem n => (Host.Configurations.countCopies Q S : ℝ)) *
      (n : ℝ) ^ Q.card / (n : ℝ) ^ v) (atTop ⊓ 𝓟 {n : ℕ | Admissible n})
      (𝓝 (1 / (Host.Configurations.aut Q : ℝ))) :=
  Host.Configurations.thm_1_4_ii (Host.Configurations.thm_1_4_i_of_host_law Host.ConfigBridge.inputs) Q hQ hcov

/-- **Theorem 1.4 (iii), factorial moments.** Every factorial moment of the number `X₇` of Fano subsystems tends to
the one of the Poisson law with mean `1/168`. -/
theorem theorem_1_4_iii_factorial_moments (j : ℕ) :
    Tendsto (fun n => uExp (fun S : SteinerTripleSystem n =>
      ((Host.Configurations.X₇ S).descFactorial j : ℝ))) (atTop ⊓ 𝓟 {n : ℕ | Admissible n})
      (𝓝 ((1 / 168 : ℝ) ^ j)) :=
  Host.Configurations.factorial_moments
    (Host.Configurations.thm_1_4_i_of_host_law Host.ConfigBridge.inputs) j

/-- **Theorem 1.4 (iii).** The number `X₇` of Fano subsystems converges in distribution to the Poisson law with mean
`1/168`: `ℙ(X₇ = k) → e^{-1/168} (1/168)^k / k!`. -/
theorem theorem_1_4_iii_poisson_prob (k : ℕ) :
    Tendsto (fun n => uProb (fun S : SteinerTripleSystem n => Host.Configurations.X₇ S = k))
      (atTop ⊓ 𝓟 {n : ℕ | Admissible n})
      (𝓝 (Real.exp (-1 / 168) * (1 / 168 : ℝ) ^ k / k.factorial)) :=
  Host.Configurations.poisson_prob
    (Host.Configurations.thm_1_4_i_of_host_law Host.ConfigBridge.inputs) k

/-- The limiting probability of a Fano subsystem is `1 - e^{-1/168} > 0`. -/
theorem theorem_1_4_iii_poisson_positive :
    Tendsto (fun n => uProb (fun S : SteinerTripleSystem n => Host.Configurations.X₇ S ≥ 1))
      (atTop ⊓ 𝓟 {n : ℕ | Admissible n}) (𝓝 (1 - Real.exp (-1 / 168))) ∧
      0 < 1 - Real.exp (-1 / 168) :=
  Host.Configurations.poisson_positive
    (Host.Configurations.thm_1_4_i_of_host_law Host.ConfigBridge.inputs)

end StsV4.Main

end

end
