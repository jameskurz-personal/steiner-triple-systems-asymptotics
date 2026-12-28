module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-!
# The parity-restricted multinomial sum

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

An elementary replacement for the local limit theorem of Lemma 4.9 in *The Asymptotic Number of
Steiner Triple Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760). No Fourier analysis is used.

* `parity_multinomial`: the exact identity
  `∑_{∑ d = D, d_i ≡ ε} D! / ∏ d_i! = 2^{-N} ∑_j (-1)^{ε j} C(N, j) (N - 2 j)^D`.
* `paritySum_sub_le`: if `D ≡ ε N` modulo `2`, the sum differs from `2 N^D / 2^N` by a relative
  error of at most `(1 + e^{-2D/N})^N - 1`, without any condition on `D`.
* `parity_multinomial_asymptotic`: if moreover `N log N ≤ 2 D`, the relative error is at most
  `2 N e^{-2D/N}`. The hypothesis `N ≤ D` alone would not suffice for an error of this form.
* `paritySum_eq_zero`: the sum is empty if `D ≢ ε N` modulo `2`.
-/

@[expose] public section

namespace StsV4.Pinning

open Finset Nat

/-- The lists `d : Fin N → ℕ` with sum `D` in which every entry has the parity `ε`. -/
def parityLists (N D ε : ℕ) : Finset (Fin N → ℕ) :=
  (piAntidiag (univ : Finset (Fin N)) D).filter fun d => ∀ i, d i % 2 = ε

lemma mem_parityLists {N D ε : ℕ} {d : Fin N → ℕ} :
    d ∈ parityLists N D ε ↔ ∑ i, d i = D ∧ ∀ i, d i % 2 = ε := by
  simp [parityLists]

/-- The parity-restricted multinomial sum `∑_d D! / ∏ d_i!`. -/
noncomputable def paritySum (N D ε : ℕ) : ℝ :=
  ∑ d ∈ parityLists N D ε, (D ! : ℝ) / ∏ i, ((d i)! : ℝ)

/-- The multinomial theorem at a vector of signs. -/
lemma signed_pow (N D : ℕ) (S : Finset (Fin N)) :
    ((N : ℝ) - 2 * S.card) ^ D = ∑ d ∈ piAntidiag (univ : Finset (Fin N)) D,
      (multinomial univ d : ℝ) * ∏ i, (if i ∈ S then (-1 : ℝ) else 1) ^ d i := by
  rw [← sum_pow_eq_sum_piAntidiag]
  congr 1
  have h : ∀ i : Fin N, (if i ∈ S then (-1 : ℝ) else 1) = 1 - 2 * (if i ∈ S then 1 else 0) := by
    intro i; split_ifs <;> norm_num
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum]
  simp

/-- Averaging over all sign vectors selects the lists of parity `ε`. -/
lemma sum_signs {N : ℕ} (ε : ℕ) (hε : ε < 2) (d : Fin N → ℕ) :
    ∑ S ∈ (univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ (ε * S.card) *
      ∏ i, (if i ∈ S then (-1 : ℝ) else 1) ^ d i = if ∀ i, d i % 2 = ε then 2 ^ N else 0 := by
  have h1 : ∀ S ∈ (univ : Finset (Fin N)).powerset, (-1 : ℝ) ^ (ε * S.card) *
      ∏ i, (if i ∈ S then (-1 : ℝ) else 1) ^ d i = ∏ i ∈ S, (-1 : ℝ) ^ (ε + d i) := by
    intro S _
    have h2 : ∏ i, (if i ∈ S then (-1 : ℝ) else 1) ^ d i = ∏ i ∈ S, (-1 : ℝ) ^ d i := by
      rw [← prod_subset (subset_univ S)]
      · exact prod_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    rw [h2, prod_congr rfl fun i _ => pow_add (-1 : ℝ) ε (d i), prod_mul_distrib, prod_const,
      pow_mul]
  rw [sum_congr rfl h1, ← prod_one_add]
  split_ifs with h
  · have h3 : ∀ i ∈ (univ : Finset (Fin N)), (1 + (-1 : ℝ) ^ (ε + d i)) = 2 := by
      intro i _
      have h4 : Even (ε + d i) := by rw [Nat.even_iff]; have := h i; omega
      rw [h4.neg_one_pow]; norm_num
    rw [prod_congr rfl h3]; simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine prod_eq_zero (mem_univ i) ?_
    have h4 : Odd (ε + d i) := by rw [Nat.odd_iff]; omega
    rw [h4.neg_one_pow]; norm_num

/-- **The parity multinomial identity** (exact, for every `N` and `D`). -/
theorem paritySum_eq (N D ε : ℕ) (hε : ε < 2) :
    paritySum N D ε = (1 / 2 ^ N) *
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ (ε * j) * (N.choose j : ℝ) * ((N : ℝ) - 2 * j) ^ D := by
  have h1 : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ (ε * j) * (N.choose j : ℝ) * ((N : ℝ) - 2 * j) ^ D =
      ∑ S ∈ (univ : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ (ε * S.card) * ((N : ℝ) - 2 * S.card) ^ D := by
    rw [sum_powerset_apply_card (fun j => (-1 : ℝ) ^ (ε * j) * ((N : ℝ) - 2 * j) ^ D), Finset.card_univ,
      Fintype.card_fin]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring
  have h2 : ∑ S ∈ (univ : Finset (Fin N)).powerset,
        (-1 : ℝ) ^ (ε * S.card) * ((N : ℝ) - 2 * S.card) ^ D =
      ∑ d ∈ piAntidiag (univ : Finset (Fin N)) D,
        (multinomial univ d : ℝ) * if ∀ i, d i % 2 = ε then 2 ^ N else 0 := by
    rw [sum_congr rfl fun S _ => by rw [signed_pow, mul_sum], sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_signs ε hε d, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have h3 : ∀ d ∈ parityLists N D ε,
      (D ! : ℝ) / ∏ i, ((d i)! : ℝ) = (multinomial univ d : ℝ) := by
    intro d hd
    have h4 := multinomial_spec (univ : Finset (Fin N)) d
    rw [(mem_parityLists.1 hd).1] at h4
    have h5 : (∏ i, ((d i)! : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (Nat.factorial_pos (d i)).ne'
    rw [div_eq_iff h5, ← h4]
    push_cast; ring
  rw [h1, h2, paritySum, sum_congr rfl h3, parityLists, sum_filter, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  split_ifs
  · field_simp
  · simp

/-- **The parity multinomial identity**, with the sum written out. -/
theorem parity_multinomial (N D ε : ℕ) (hε : ε < 2) :
    ∑ d ∈ (piAntidiag (univ : Finset (Fin N)) D).filter (fun d => ∀ i, d i % 2 = ε),
      (D ! : ℝ) / (∏ i, ((d i)! : ℝ)) = (1 / 2 ^ N) *
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ (ε * j) * (N.choose j : ℝ) * ((N : ℝ) - 2 * j) ^ D :=
  paritySum_eq N D ε hε

/-- The parity sum over lists with entries in `Fin (D + 1)`. This is the interface form of the
blueprint. -/
theorem parity_multinomial_fin (N D ε : ℕ) (hε : ε < 2) :
    (∑ d ∈ (univ : Finset (Fin N → Fin (D + 1))).filter
        (fun d => ∑ i, (d i : ℕ) = D ∧ ∀ i, (d i : ℕ) % 2 = ε),
        (D ! : ℝ) / ∏ i, ((d i : ℕ)! : ℝ)) =
      (∑ j ∈ range (N + 1), (-1 : ℝ) ^ (ε * j) * N.choose j * ((N : ℝ) - 2 * j) ^ D) / 2 ^ N := by
  rw [div_eq_inv_mul, ← one_div, ← paritySum_eq N D ε hε, paritySum]
  refine sum_bij (fun d _ i => (d i : ℕ)) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_parityLists.2 (mem_filter.1 hd).2
  · intro d _ d' _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro d hd
    have h := mem_parityLists.1 hd
    refine ⟨fun i => ⟨d i, ?_⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    have := single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro d _; rfl

/-! ### The two main terms and the tail -/

lemma abs_pow_le (N D j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) :
    |(N : ℝ) - 2 * j| ^ D ≤ (N : ℝ) ^ D *
      (Real.exp (-2 * D / N) ^ j + Real.exp (-2 * D / N) ^ (N - j)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ i : ℕ, 0 ≤ (N : ℝ) - 2 * i →
      ((N : ℝ) - 2 * i) ^ D ≤ (N : ℝ) ^ D * Real.exp (-2 * D / N) ^ i := by
    intro i hi
    have h1 : (N : ℝ) - 2 * i ≤ N * Real.exp (-2 * i / N) := by
      have h2 := Real.add_one_le_exp (-2 * (i : ℝ) / N)
      calc (N : ℝ) - 2 * i = N * (-2 * (i : ℝ) / N + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hN'.le
    calc ((N : ℝ) - 2 * i) ^ D ≤ (N * Real.exp (-2 * i / N)) ^ D := pow_le_pow_left₀ hi h1 D
      _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        congr 2; ring
  have hc : ((N - j : ℕ) : ℝ) = N - j := by push_cast [hj]; ring
  have hp : (0 : ℝ) < (N : ℝ) ^ D := pow_pos hN' D
  have e1 : 0 < Real.exp (-2 * (D : ℝ) / N) ^ j := pow_pos (Real.exp_pos _) _
  have e2 : 0 < Real.exp (-2 * (D : ℝ) / N) ^ (N - j) := pow_pos (Real.exp_pos _) _
  rcases le_total 0 ((N : ℝ) - 2 * j) with h | h
  · rw [abs_of_nonneg h]
    refine (key j h).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · have h1 : |(N : ℝ) - 2 * j| = (N : ℝ) - 2 * (N - j : ℕ) := by
      rw [abs_of_nonpos h, hc]; ring
    rw [h1]
    refine (key (N - j) (by rw [hc]; linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-- Separation of the terms `j = 0` and `j = N`. There is no condition on the size of `D`. -/
theorem paritySum_sub_le (N D ε : ℕ) (hN : 1 ≤ N) (hε : ε < 2) (hD : D % 2 = (ε * N) % 2) :
    |paritySum N D ε - 2 * (N : ℝ) ^ D / 2 ^ N| ≤
      2 * (N : ℝ) ^ D / 2 ^ N * ((1 + Real.exp (-2 * D / N)) ^ N - 1) := by
  set x := Real.exp (-2 * (D : ℝ) / N) with hx
  have hx0 : 0 < x := Real.exp_pos _
  set T : ℕ → ℝ := fun j => (-1 : ℝ) ^ (ε * j) * (N.choose j : ℝ) * ((N : ℝ) - 2 * j) ^ D with hT
  have hT0 : T 0 = (N : ℝ) ^ D := by simp [hT]
  have hTN : T N = (N : ℝ) ^ D := by
    have h1 : (N : ℝ) - 2 * N = -1 * N := by ring
    have h2 : Even (ε * N + D) := by rw [Nat.even_iff]; omega
    simp only [hT, choose_self, Nat.cast_one, mul_one]
    rw [h1, mul_pow, ← mul_assoc, ← pow_add, h2.neg_one_pow, one_mul]
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ j ∈ range (N + 1), f j = f 0 + f N + ∑ j ∈ Ico 1 N, f j := by
    intro f
    rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    ring
  have htail : |∑ j ∈ Ico 1 N, T j| ≤ (N : ℝ) ^ D * (2 * ((1 + x) ^ N - 1)) := by
    have hp : (0 : ℝ) ≤ (N : ℝ) ^ D := by positivity
    have h1 : ∀ j ∈ Ico 1 N, |T j| ≤
        (N : ℝ) ^ D * ((N.choose j : ℝ) * x ^ j + (N.choose j : ℝ) * x ^ (N - j)) := by
      intro j hj
      have := abs_pow_le N D j hN (mem_Ico.1 hj).2.le
      rw [hT]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      calc (N.choose j : ℝ) * |(N : ℝ) - 2 * j| ^ D
          ≤ N.choose j * ((N : ℝ) ^ D * (x ^ j + x ^ (N - j))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have h2 : (1 + x) ^ N = ∑ j ∈ range (N + 1), (N.choose j : ℝ) * x ^ j := by
      rw [add_comm, add_pow]
      exact sum_congr rfl fun j _ => by rw [one_pow]; ring
    have h3 : (1 + x) ^ N = ∑ j ∈ range (N + 1), (N.choose j : ℝ) * x ^ (N - j) := by
      rw [add_pow]
      exact sum_congr rfl fun j _ => by rw [one_pow]; ring
    rw [hsplit] at h2 h3
    simp only [choose_zero_right, choose_self, Nat.cast_one, pow_zero, Nat.sub_zero, Nat.sub_self,
      one_mul] at h2 h3
    have h4 : 0 < x ^ N := pow_pos hx0 N
    linarith
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [paritySum_eq N D ε hε, hsplit T, hT0, hTN]
  have h5 : 1 / 2 ^ N * ((N : ℝ) ^ D + (N : ℝ) ^ D + ∑ j ∈ Ico 1 N, T j) - 2 * (N : ℝ) ^ D / 2 ^ N =
      (∑ j ∈ Ico 1 N, T j) / 2 ^ N := by field_simp; ring
  rw [h5, abs_div, abs_of_pos h2N]
  calc _ ≤ (N : ℝ) ^ D * (2 * ((1 + x) ^ N - 1)) / 2 ^ N := by gcongr
    _ = _ := by ring

/-- `(1 + x) ^ N - 1 ≤ 2 N x` as soon as `N x ≤ 1`. -/
lemma one_add_pow_sub_one_le {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : N * x ≤ 1) :
    (1 + x) ^ N - 1 ≤ 2 * (N * x) := by
  have h0 : 0 ≤ N * x := by positivity
  have h1 : (1 + x) ^ N ≤ Real.exp (N * x) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
  have h2 := Real.abs_exp_sub_one_le (x := N * x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (N * x) - 1)]

/-- **Sharp asymptotics of the parity sum.** If `N log N ≤ 2 D` and `D ≡ ε N` modulo `2`, then
`∑_d D! / ∏ d_i! = (2 N^D / 2^N) (1 + θ)` with `|θ| ≤ 2 N e^{-2D/N}`. -/
theorem parity_multinomial_asymptotic (N D ε : ℕ) (hN : 1 ≤ N) (hε : ε < 2)
    (hD : D % 2 = (ε * N) % 2) (hlog : N * Real.log N ≤ 2 * D) :
    |paritySum N D ε - 2 * (N : ℝ) ^ D / 2 ^ N| ≤
      2 * (N : ℝ) ^ D / 2 ^ N * (2 * (N * Real.exp (-2 * D / N))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (paritySum_sub_le N D ε hN hε hD).trans ?_
  refine mul_le_mul_of_nonneg_left (one_add_pow_sub_one_le (Real.exp_pos _).le ?_) (by positivity)
  have h1 : Real.log N + -2 * D / N ≤ 0 := by
    have : Real.log N ≤ 2 * D / N := by rw [le_div_iff₀ hN']; linarith
    have h2 : -2 * (D : ℝ) / N = -(2 * D / N) := by ring
    linarith
  calc (N : ℝ) * Real.exp (-2 * D / N) = Real.exp (Real.log N + -2 * D / N) := by
        rw [Real.exp_add, Real.exp_log hN']
    _ ≤ 1 := Real.exp_le_one_iff.2 h1

/-- The same statement with an explicit factor `1 + θ`, under the hypothesis `N log N ≤ D`. -/
theorem parity_multinomial_factor (N D ε : ℕ) (hN : 1 ≤ N) (hε : ε < 2)
    (hD : D % 2 = (ε * N) % 2) (hlog : N * Real.log N ≤ D) :
    ∃ θ : ℝ, |θ| ≤ 2 * (N * Real.exp (-2 * D / N)) ∧
      ∑ d ∈ (piAntidiag (univ : Finset (Fin N)) D).filter (fun d => ∀ i, d i % 2 = ε),
        (D ! : ℝ) / (∏ i, ((d i)! : ℝ)) = 2 * (N : ℝ) ^ D / 2 ^ N * (1 + θ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hA : (0 : ℝ) < 2 * (N : ℝ) ^ D / 2 ^ N := by positivity
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have h := parity_multinomial_asymptotic N D ε hN hε hD (by linarith)
  refine ⟨(paritySum N D ε - 2 * (N : ℝ) ^ D / 2 ^ N) / (2 * (N : ℝ) ^ D / 2 ^ N), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hA, div_le_iff₀ hA]
    linarith
  · change paritySum N D ε = _
    rw [mul_add, mul_div_cancel₀ _ hA.ne']
    ring

/-- For the wrong parity of `D` there are no lists at all. -/
theorem paritySum_eq_zero (N D ε : ℕ) (hD : D % 2 ≠ (ε * N) % 2) : paritySum N D ε = 0 := by
  refine sum_eq_zero fun d hd => absurd ?_ hD
  obtain ⟨h1, h2⟩ := mem_parityLists.1 hd
  rw [← h1, sum_nat_mod, sum_congr rfl fun i _ => h2 i]
  simp [mul_comm]

end StsV4.Pinning
