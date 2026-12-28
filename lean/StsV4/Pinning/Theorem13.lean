module

public import StsV4.Pinning.Ratio
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Pinning the degrees of the leave

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 4.8 and the proof of Theorem 1.3 of *The Asymptotic Number of Steiner Triple Systems* (v5.0,
Concept DOI 10.5281/zenodo.25651760).

The normalizing sum is computed from the exact identity of `Pinning/ParityMultinomial`, so no Fourier
analysis is needed. Tails are bounded by a comparison with products of parity-conditioned Poisson
weights with the mean `h = D / N`.

* `pw`, `G`: the Poisson weights of one parity and their sum; `hasSum_pw`, `hasSum_pw_sq`.
* `transfer`, `transfer_le`: a sum over lists with `∑ d_i = D` is at most a product of one-variable sums.
* `tail_window`, `tail_var`: the two exceptional sets in the proof of Lemma 4.10.
* `lemma_4_9`: **Lemma 4.9**; `lemma_4_10`: **Lemma 4.10**.
* `theorem_1_3_log`, `theorem_1_3`: **Theorem 1.3**, with the statements of `PalomarChallenge`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace StsV4.Pinning.Theorem13

open Finset StsV4.Local StsV4.Pinning.Ratio
open scoped Nat

/-! ### Poisson weights of one parity -/

section Weights

variable {x h : ℝ} {ε : ℕ}

lemma hs0 (x : ℝ) : HasSum (fun j : ℕ => x ^ j / (j ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

lemma hs1 (x : ℝ) : HasSum (fun j : ℕ => (j : ℝ) * (x ^ j / (j ! : ℝ))) (x * Real.exp x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine ((hs0 x).mul_left x).congr_fun fun j => ?_
  rw [Nat.factorial_succ]; push_cast
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma hs2 (x : ℝ) :
    HasSum (fun j : ℕ => (j : ℝ) * (j - 1) * (x ^ j / (j ! : ℝ))) (x ^ 2 * Real.exp x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  rw [show x ^ 2 * Real.exp x = x * (x * Real.exp x) by ring]
  refine ((hs1 x).mul_left x).congr_fun fun j => ?_
  rw [Nat.factorial_succ]; push_cast
  have : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The Poisson weight `h^j / j!` on the numbers of parity `ε`. -/
noncomputable def pw (h : ℝ) (ε j : ℕ) : ℝ := if j % 2 = ε then h ^ j / (j ! : ℝ) else 0

/-- The sum of the weights, `(e^h + (-1)^ε e^{-h}) / 2`. -/
noncomputable def G (h : ℝ) (ε : ℕ) : ℝ := (Real.exp h + (-1) ^ ε * Real.exp (-h)) / 2

lemma pw_eq (hε : ε < 2) (h : ℝ) (j : ℕ) :
    pw h ε j = (h ^ j / (j ! : ℝ) + (-1) ^ ε * ((-h) ^ j / (j ! : ℝ))) / 2 := by
  have h1 : (-1 : ℝ) ^ ε * ((-h) ^ j / (j ! : ℝ)) = (-1) ^ (ε + j) * (h ^ j / (j ! : ℝ)) := by
    rw [neg_pow h, pow_add]; ring
  rw [h1, pw]
  split_ifs with h2
  · rw [Even.neg_one_pow (by rw [Nat.even_iff]; omega)]; ring
  · rw [Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)]; ring

lemma pw_nonneg (hh : 0 ≤ h) (ε j : ℕ) : 0 ≤ pw h ε j := by
  unfold pw; split_ifs <;> positivity

lemma pw_le (hh : 0 ≤ h) (ε j : ℕ) : pw h ε j ≤ h ^ j / (j ! : ℝ) := by
  unfold pw; split_ifs
  · exact le_rfl
  · positivity

lemma hasSum_pw (hε : ε < 2) (h : ℝ) : HasSum (pw h ε) (G h ε) := by
  have h1 := ((hs0 h).add ((hs0 (-h)).mul_left ((-1) ^ ε))).div_const 2
  exact h1.congr_fun fun j => pw_eq hε h j

/-- The second moment about `h`. -/
lemma hasSum_pw_sq (hε : ε < 2) (h : ℝ) : HasSum (fun j => pw h ε j * ((j : ℝ) - h) ^ 2)
    ((h * Real.exp h + (-1) ^ ε * ((4 * h ^ 2 - h) * Real.exp (-h))) / 2) := by
  have key : ∀ x : ℝ, HasSum (fun j : ℕ => x ^ j / (j ! : ℝ) * ((j : ℝ) - h) ^ 2)
      ((x ^ 2 + (1 - 2 * h) * x + h ^ 2) * Real.exp x) := by
    intro x
    have h1 := ((hs2 x).add ((hs1 x).mul_left (1 - 2 * h))).add ((hs0 x).mul_left (h ^ 2))
    rw [show (x ^ 2 + (1 - 2 * h) * x + h ^ 2) * Real.exp x =
      x ^ 2 * Real.exp x + (1 - 2 * h) * (x * Real.exp x) + h ^ 2 * Real.exp x by ring]
    exact h1.congr_fun fun j => by ring
  have h1 := ((key h).add ((key (-h)).mul_left ((-1) ^ ε))).div_const 2
  have e : (h * Real.exp h + (-1) ^ ε * ((4 * h ^ 2 - h) * Real.exp (-h))) / 2 =
      ((h ^ 2 + (1 - 2 * h) * h + h ^ 2) * Real.exp h +
        (-1) ^ ε * (((-h) ^ 2 + (1 - 2 * h) * -h + h ^ 2) * Real.exp (-h))) / 2 := by ring
  rw [e]
  exact h1.congr_fun fun j => by rw [pw_eq hε]; ring

lemma abs_sign (ε : ℕ) : |(-1 : ℝ) ^ ε| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]

lemma exp_neg_le (hh : 1 ≤ h) : Real.exp (-h) ≤ Real.exp h / 2 := by
  have h1 := Real.add_one_le_exp (2 * h)
  have h2 : Real.exp h = Real.exp (2 * h) * Real.exp (-h) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.exp_pos (-h)
  rw [h2]; nlinarith

lemma G_ge (hh : 1 ≤ h) (ε : ℕ) : Real.exp h / 4 ≤ G h ε := by
  have h1 := exp_neg_le hh
  have h2 : |(-1 : ℝ) ^ ε * Real.exp (-h)| ≤ Real.exp (-h) := by
    rw [abs_mul, abs_sign, one_mul, abs_of_pos (Real.exp_pos _)]
  unfold G
  linarith [(abs_le.1 h2).1]

lemma G_pos (hh : 1 ≤ h) (ε : ℕ) : 0 < G h ε :=
  lt_of_lt_of_le (by have := Real.exp_pos h; positivity) (G_ge hh ε)

lemma G_le (h : ℝ) (ε : ℕ) : G h ε ≤ Real.exp h / 2 * Real.exp (Real.exp (-(2 * h))) := by
  have h2 : |(-1 : ℝ) ^ ε * Real.exp (-h)| ≤ Real.exp (-h) := by
    rw [abs_mul, abs_sign, one_mul, abs_of_pos (Real.exp_pos _)]
  have h3 := Real.add_one_le_exp (Real.exp (-(2 * h)))
  have h4 : Real.exp (-h) = Real.exp h * Real.exp (-(2 * h)) := by rw [← Real.exp_add]; congr 1; ring
  have h5 := Real.exp_pos h
  calc G h ε ≤ (Real.exp h + Real.exp (-h)) / 2 := by unfold G; linarith [(abs_le.1 h2).2]
    _ = Real.exp h / 2 * (Real.exp (-(2 * h)) + 1) := by rw [h4]; ring
    _ ≤ _ := by gcongr

/-- The exponential moment. -/
lemma sum_exp_le (hh : 0 ≤ h) (s : Finset ℕ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    ∑ j ∈ s, pw h ε j * Real.exp (θ * (j - h)) ≤ Real.exp (h + h * θ ^ 2) := by
  have h1 : ∀ j : ℕ, h ^ j / (j ! : ℝ) * Real.exp (θ * (j - h)) =
      Real.exp (-(θ * h)) * ((h * Real.exp θ) ^ j / (j ! : ℝ)) := by
    intro j
    rw [mul_pow, ← Real.exp_natCast_mul, show θ * ((j : ℝ) - h) = j * θ + -(θ * h) by ring, Real.exp_add]
    ring
  have h2 := (hs0 (h * Real.exp θ)).mul_left (Real.exp (-(θ * h)))
  calc _ ≤ ∑ j ∈ s, Real.exp (-(θ * h)) * ((h * Real.exp θ) ^ j / (j ! : ℝ)) := by
        refine sum_le_sum fun j _ => ?_
        rw [← h1]
        exact mul_le_mul_of_nonneg_right (pw_le hh ε j) (Real.exp_pos _).le
    _ ≤ Real.exp (-(θ * h)) * Real.exp (h * Real.exp θ) :=
        sum_le_hasSum s (fun j _ => by have := Real.exp_pos θ; positivity) h2
    _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h3 := Real.abs_exp_sub_one_sub_id_le hθ
        have h4 := (abs_le.1 h3).2
        nlinarith

/-- **The tail of the Poisson weights.** -/
lemma tail_one (hh : 0 ≤ h) (s : Finset ℕ) {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) :
    ∑ j ∈ s, pw h ε j * (if |(j : ℝ) - h| ≤ r then 0 else 1) ≤
      2 * Real.exp (h + h * θ ^ 2 - θ * r) := by
  have h1 := sum_exp_le (ε := ε) hh s (θ := θ) (by rwa [abs_of_nonneg hθ0])
  have h2 := sum_exp_le (ε := ε) hh s (θ := -θ) (by rwa [abs_neg, abs_of_nonneg hθ0])
  rw [neg_sq] at h2
  have h3 : ∀ j ∈ s, pw h ε j * (if |(j : ℝ) - h| ≤ r then 0 else 1) ≤ Real.exp (-(θ * r)) *
      (pw h ε j * Real.exp (θ * (j - h)) + pw h ε j * Real.exp (-θ * (j - h))) := by
    intro j _
    have h0 := pw_nonneg hh ε j
    split_ifs with h4
    · rw [mul_zero]; positivity
    · push Not at h4
      rw [← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      rcases lt_abs.1 h4 with h5 | h5
      · have : 1 ≤ Real.exp (-(θ * r) + θ * (j - h)) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(θ * r) + -θ * (j - h))]
      · have : 1 ≤ Real.exp (-(θ * r) + -θ * (j - h)) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(θ * r) + θ * (j - h))]
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum, sum_add_distrib, sub_eq_add_neg (h + h * θ ^ 2), Real.exp_add (h + h * θ ^ 2)]
  have := Real.exp_pos (-(θ * r))
  nlinarith

/-- The truncated square `Z(j) = (j - h)² 1_{|j - h| ≤ r}`. -/
noncomputable def Zt (h r : ℝ) (j : ℕ) : ℝ := if |(j : ℝ) - h| ≤ r then ((j : ℝ) - h) ^ 2 else 0

lemma Zt_nonneg (h r : ℝ) (j : ℕ) : 0 ≤ Zt h r j := by unfold Zt; split_ifs <;> positivity

lemma Zt_le (h : ℝ) {r : ℝ} (j : ℕ) : Zt h r j ≤ r ^ 2 := by
  unfold Zt; split_ifs with h1
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  · positivity

/-- **The mean of `Z`** is `h` up to a small error. -/
lemma mean_Zt (hε : ε < 2) (hh : 1 ≤ h) {θ r κ₀ : ℝ} (hθ0 : 0 < θ) (hθ : 2 * θ ≤ 1)
    (hκ : 8 * h ^ 2 * Real.exp (-(2 * h)) + 16 / θ ^ 2 * Real.exp (4 * h * θ ^ 2 - θ * r) ≤ κ₀) :
    ∃ M, HasSum (fun j => pw h ε j * Zt h r j) M ∧ |M - h * G h ε| ≤ κ₀ * G h ε := by
  have hh0 : 0 ≤ h := by linarith
  have h1 := hasSum_pw_sq hε h
  have hs : Summable fun j => pw h ε j * Zt h r j := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pw_nonneg hh0 _ _) (Zt_nonneg _ _ _))
      (fun j => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hh0 _ _)) h1.summable
    unfold Zt; split_ifs
    · exact le_rfl
    · positivity
  obtain ⟨M, hM⟩ := hs
  refine ⟨M, hM, ?_⟩
  set S := (h * Real.exp h + (-1) ^ ε * ((4 * h ^ 2 - h) * Real.exp (-h))) / 2 with hS
  have hG := G_ge hh ε
  have hGp := G_pos hh ε
  have hdiff := h1.sub hM
  -- the omitted part
  have d0 : 0 ≤ S - M := HasSum.nonneg (fun j => by
    rw [← mul_sub]
    refine mul_nonneg (pw_nonneg hh0 _ _) ?_
    unfold Zt; split_ifs
    · rw [sub_self]
    · rw [sub_zero]; positivity) hdiff
  have d1 : S - M ≤ 4 / θ ^ 2 * Real.exp (h + 4 * h * θ ^ 2 - θ * r) := by
    refine hasSum_le_of_sum_le hdiff fun s => ?_
    have e1 := sum_exp_le (ε := ε) hh0 s (θ := 2 * θ) (by rwa [abs_of_pos (by positivity)])
    have e2 := sum_exp_le (ε := ε) hh0 s (θ := -(2 * θ)) (by rwa [abs_neg, abs_of_pos (by positivity)])
    rw [neg_sq] at e2
    have e3 : ∀ j ∈ s, pw h ε j * ((j : ℝ) - h) ^ 2 - pw h ε j * Zt h r j ≤
        2 / θ ^ 2 * Real.exp (-(θ * r)) * (pw h ε j * Real.exp (2 * θ * (j - h)) +
          pw h ε j * Real.exp (-(2 * θ) * (j - h))) := by
      intro j _
      have p0 := pw_nonneg hh0 ε j
      rw [← mul_sub, ← mul_add, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ p0
      unfold Zt
      split_ifs with h4
      · rw [sub_self]; positivity
      · push Not at h4
        rw [sub_zero]
        set y := |(j : ℝ) - h| with hy
        have hy0 : 0 ≤ y := abs_nonneg _
        have f1 : ((j : ℝ) - h) ^ 2 ≤ 2 / θ ^ 2 * Real.exp (θ * y) := by
          have f2 := Real.quadratic_le_exp_of_nonneg (x := θ * y) (by positivity)
          have f3 : θ ^ 2 * y ^ 2 / 2 ≤ Real.exp (θ * y) := by nlinarith [mul_nonneg hθ0.le hy0]
          rw [← sq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have f4 : Real.exp (θ * y) ≤ Real.exp (-(θ * r)) * Real.exp (2 * θ * y) := by
          rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
        have f5 : Real.exp (2 * θ * y) ≤ Real.exp (2 * θ * (j - h)) + Real.exp (-(2 * θ) * (j - h)) := by
          rcases abs_cases ((j : ℝ) - h) with ⟨g, -⟩ | ⟨g, -⟩
          · rw [hy, g]; linarith [Real.exp_pos (-(2 * θ) * ((j : ℝ) - h))]
          · rw [hy, g, show 2 * θ * -((j : ℝ) - h) = -(2 * θ) * (j - h) by ring]
            linarith [Real.exp_pos (2 * θ * ((j : ℝ) - h))]
        calc _ ≤ 2 / θ ^ 2 * Real.exp (θ * y) := f1
          _ ≤ 2 / θ ^ 2 * (Real.exp (-(θ * r)) * (Real.exp (2 * θ * (j - h)) +
              Real.exp (-(2 * θ) * (j - h)))) := by
              refine mul_le_mul_of_nonneg_left (f4.trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left f5 (Real.exp_pos _).le
          _ = _ := by ring
    refine (sum_le_sum e3).trans ?_
    rw [← mul_sum, sum_add_distrib]
    have e4 : Real.exp (h + 4 * h * θ ^ 2 - θ * r) =
        Real.exp (h + h * (2 * θ) ^ 2) * Real.exp (-(θ * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e4]
    have e5 : 0 ≤ 2 / θ ^ 2 * Real.exp (-(θ * r)) := by positivity
    calc _ ≤ 2 / θ ^ 2 * Real.exp (-(θ * r)) *
          (Real.exp (h + h * (2 * θ) ^ 2) + Real.exp (h + h * (2 * θ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) e5
      _ = _ := by ring
  -- the second moment
  have d2 : |S - h * G h ε| ≤ 2 * h ^ 2 * Real.exp (-h) := by
    have e : S - h * G h ε = (-1) ^ ε * ((2 * h ^ 2 - h) * Real.exp (-h)) := by rw [hS, G]; ring
    rw [e, abs_mul, abs_sign, one_mul, abs_of_nonneg (mul_nonneg (by nlinarith) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have c1 : 2 * h ^ 2 * Real.exp (-h) ≤ 8 * h ^ 2 * Real.exp (-(2 * h)) * G h ε := by
    have e : Real.exp (-h) = Real.exp (-(2 * h)) * Real.exp h := by rw [← Real.exp_add]; congr 1; ring
    rw [e]
    calc 2 * h ^ 2 * (Real.exp (-(2 * h)) * Real.exp h) =
          8 * h ^ 2 * Real.exp (-(2 * h)) * (Real.exp h / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have c2 : 4 / θ ^ 2 * Real.exp (h + 4 * h * θ ^ 2 - θ * r) ≤
      16 / θ ^ 2 * Real.exp (4 * h * θ ^ 2 - θ * r) * G h ε := by
    rw [show h + 4 * h * θ ^ 2 - θ * r = (4 * h * θ ^ 2 - θ * r) + h by ring, Real.exp_add]
    calc 4 / θ ^ 2 * (Real.exp (4 * h * θ ^ 2 - θ * r) * Real.exp h) =
          16 / θ ^ 2 * Real.exp (4 * h * θ ^ 2 - θ * r) * (Real.exp h / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have c3 := mul_le_mul_of_nonneg_right hκ hGp.le
  have c4 := abs_le.1 d2
  rw [abs_le]
  constructor <;> linarith [c4.1, c4.2]

/-- **The exponential moment of `Z - h`.** -/
lemma mgf_Zt (hε : ε < 2) (hh : 1 ≤ h) {r κ₀ M B σ : ℝ} (hM : HasSum (fun j => pw h ε j * Zt h r j) M)
    (hM' : |M - h * G h ε| ≤ κ₀ * G h ε) (hB : ∀ j, |Zt h r j - h| ≤ B) (hσ : |σ| * B ≤ 1)
    (s : Finset ℕ) : ∑ j ∈ s, pw h ε j * Real.exp (σ * (Zt h r j - h)) ≤
      G h ε * Real.exp (|σ| * κ₀ + σ ^ 2 * B ^ 2) := by
  have hh0 : 0 ≤ h := by linarith
  have hGp := G_pos hh ε
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : HasSum (fun j => pw h ε j * (1 + σ ^ 2 * B ^ 2) + σ * (pw h ε j * Zt h r j - h * pw h ε j))
      (G h ε * (1 + σ ^ 2 * B ^ 2) + σ * (M - h * G h ε)) :=
    ((hasSum_pw hε h).mul_right _).add ((hM.sub ((hasSum_pw hε h).mul_left h)).mul_left σ)
  have h2 : ∀ j, pw h ε j * Real.exp (σ * (Zt h r j - h)) ≤
      pw h ε j * (1 + σ ^ 2 * B ^ 2) + σ * (pw h ε j * Zt h r j - h * pw h ε j) := by
    intro j
    have p0 := pw_nonneg hh0 ε j
    set y := σ * (Zt h r j - h) with hy
    have hy1 : |y| ≤ |σ| * B := by
      rw [hy, abs_mul]; exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hy1.trans hσ))).2
    have h4 : y ^ 2 ≤ σ ^ 2 * B ^ 2 := by
      rw [← sq_abs, ← sq_abs σ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
    calc _ ≤ pw h ε j * (1 + σ ^ 2 * B ^ 2 + y) := mul_le_mul_of_nonneg_left (by linarith) p0
      _ = _ := by rw [hy]; ring
  refine (sum_le_sum fun j _ => h2 j).trans ((sum_le_hasSum s (fun j _ => ?_) h1).trans ?_)
  · exact (mul_nonneg (pw_nonneg hh0 _ _) (Real.exp_pos _).le).trans (h2 j)
  · have h3 : σ * (M - h * G h ε) ≤ |σ| * (κ₀ * G h ε) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hM' (abs_nonneg _)
    have h4 := Real.add_one_le_exp (|σ| * κ₀ + σ ^ 2 * B ^ 2)
    calc _ ≤ G h ε * (|σ| * κ₀ + σ ^ 2 * B ^ 2 + 1) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hGp.le

end Weights

/-! ### Comparison with a product -/

section Transfer

variable {N D ε : ℕ} {h : ℝ}

/-- The weight `∏ 1 / d_i!` of a list. -/
noncomputable def wt (d : Fin N → ℕ) : ℝ := ∏ i, ((d i)! : ℝ)⁻¹

lemma wt_pos (d : Fin N → ℕ) : 0 < wt d := prod_pos fun i _ => by positivity

/-- The sum of the weights over all lists with the sum `D` and the parity `ε`. -/
noncomputable def Zs (N D ε : ℕ) : ℝ := ∑ d ∈ parityLists N D ε, wt d

lemma Zs_eq (N D ε : ℕ) : Zs N D ε = paritySum N D ε / (D ! : ℝ) := by
  have : (D ! : ℝ) ≠ 0 := by positivity
  rw [Zs, paritySum, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [wt, prod_inv_distrib]; field_simp

/-- **Transfer to a product.** -/
lemma transfer (hh : 0 ≤ h) (g : Fin N → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    h ^ D * ∑ d ∈ parityLists N D ε, wt d * ∏ i, g i (d i) ≤
      ∏ i, ∑ j ∈ range (D + 1), pw h ε j * g i j := by
  rw [prod_univ_sum, mul_sum]
  have h1 : ∀ d ∈ parityLists N D ε, h ^ D * (wt d * ∏ i, g i (d i)) = ∏ i, pw h ε (d i) * g i (d i) := by
    intro d hd
    obtain ⟨h2, h3⟩ := mem_parityLists.1 hd
    rw [prod_mul_distrib, ← mul_assoc]
    congr 1
    rw [wt, ← h2, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [pw, ite_eq_left (h3 i), div_eq_mul_inv]
  rw [sum_congr rfl h1]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ =>
    prod_nonneg fun i _ => mul_nonneg (pw_nonneg hh _ _) (hg _ _)
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have h2 := (mem_parityLists.1 hd).1
  have h3 : d i ≤ ∑ i, d i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

/-- The product of the sums `G` is at most `12 N²` times the sum over the lists. -/
structure Scale (N D ε : ℕ) (h : ℝ) : Prop where
  eps : ε < 2
  h1 : 1 ≤ h
  poly : G h ε ^ N ≤ 12 * (N : ℝ) ^ 2 * (h ^ D * Zs N D ε)

/-- **Transfer to a product, normalized.** -/
lemma transfer_le (H : Scale N D ε h) (g : Fin N → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j) (q : Fin N → ℝ)
    (hq : ∀ i, ∑ j ∈ range (D + 1), pw h ε j * g i j ≤ G h ε * q i) :
    ∑ d ∈ parityLists N D ε, wt d * ∏ i, g i (d i) ≤ 12 * (N : ℝ) ^ 2 * (∏ i, q i) * Zs N D ε := by
  have hh0 : 0 < h := by linarith [H.h1]
  have hG := G_pos H.h1 ε
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    have h1 : 0 ≤ G h ε * q i := (sum_nonneg fun j _ =>
      mul_nonneg (pw_nonneg hh0.le _ _) (hg i j)).trans (hq i)
    exact nonneg_of_mul_nonneg_right h1 hG
  have h1 := transfer (D := D) (ε := ε) hh0.le g hg
  have h2 : ∏ i, ∑ j ∈ range (D + 1), pw h ε j * g i j ≤ G h ε ^ N * ∏ i, q i := by
    calc _ ≤ ∏ i, G h ε * q i := prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (pw_nonneg hh0.le _ _) (hg i j)) fun i _ => hq i
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  refine le_of_mul_le_mul_left (h1.trans (h2.trans ?_)) (pow_pos hh0 D)
  calc _ ≤ 12 * (N : ℝ) ^ 2 * (h ^ D * Zs N D ε) * ∏ i, q i :=
        mul_le_mul_of_nonneg_right H.poly (prod_nonneg fun i _ => hq0 i)
    _ = _ := by ring

open Classical in
/-- **The lists outside the window.** -/
theorem tail_window (H : Scale N D ε h) {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) :
    ∑ d ∈ (parityLists N D ε).filter (fun d => ¬∀ i, |(d i : ℝ) - h| ≤ r), wt d ≤
      96 * (N : ℝ) ^ 3 * Real.exp (h * θ ^ 2 - θ * r) * Zs N D ε := by
  have hh0 : 0 ≤ h := by linarith [H.h1]
  have hG := G_pos H.h1 ε
  set b := 8 * Real.exp (h * θ ^ 2 - θ * r) with hb
  have h1 : ∀ i₀ : Fin N, ∑ d ∈ parityLists N D ε, wt d *
      ∏ i, (if i = i₀ then (if |(d i : ℝ) - h| ≤ r then 0 else 1) else 1) ≤
      12 * (N : ℝ) ^ 2 * b * Zs N D ε := by
    intro i₀
    have h2 := transfer_le H (fun i j => if i = i₀ then (if |(j : ℝ) - h| ≤ r then 0 else 1) else 1)
      (fun i j => by split_ifs <;> norm_num) (fun i => if i = i₀ then b else 1) (fun i => by
        by_cases hi : i = i₀
        · simp only [hi, ite_true]
          refine (tail_one hh0 _ hθ0 hθ).trans ?_
          rw [show h + h * θ ^ 2 - θ * r = h + (h * θ ^ 2 - θ * r) by ring, Real.exp_add]
          have := G_ge H.h1 ε
          have := Real.exp_pos (h * θ ^ 2 - θ * r)
          rw [hb]; nlinarith
        · simp only [hi, ite_false, mul_one]
          exact sum_le_hasSum _ (fun j _ => pw_nonneg hh0 _ _) (hasSum_pw H.eps h))
    rwa [prod_ite_eq' univ i₀, ite_eq_left (mem_univ _)] at h2
  calc _ ≤ ∑ d ∈ parityLists N D ε, ∑ i₀ : Fin N, wt d *
        ∏ i, (if i = i₀ then (if |(d i : ℝ) - h| ≤ r then 0 else 1) else 1) := by
        rw [sum_filter]
        refine sum_le_sum fun d _ => ?_
        have hnn : ∀ i₀ : Fin N, 0 ≤ wt d *
            ∏ i, (if i = i₀ then (if |(d i : ℝ) - h| ≤ r then (0 : ℝ) else 1) else 1) := fun i₀ =>
          mul_nonneg (wt_pos d).le (prod_nonneg fun i _ => by split_ifs <;> norm_num)
        by_cases h3 : ∀ i, |(d i : ℝ) - h| ≤ r
        · rw [ite_eq_right (not_not.2 h3)]
          exact sum_nonneg fun i _ => hnn i
        · rw [ite_eq_left h3]
          push Not at h3
          obtain ⟨i₀, h3⟩ := h3
          refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => hnn i) (mem_univ i₀))
          rw [prod_ite_eq' univ i₀, ite_eq_left (mem_univ _), ite_eq_right (not_le.2 h3), mul_one]
    _ = ∑ i₀ : Fin N, ∑ d ∈ parityLists N D ε, wt d *
        ∏ i, (if i = i₀ then (if |(d i : ℝ) - h| ≤ r then 0 else 1) else 1) := sum_comm
    _ ≤ ∑ _i₀ : Fin N, 12 * (N : ℝ) ^ 2 * b * Zs N D ε := sum_le_sum fun i₀ _ => h1 i₀
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hb]; ring

open Classical in
/-- **The lists in the window whose variance is not close to `h`.** -/
theorem tail_var (H : Scale N D ε h) {r B δ M : ℝ} (hδ : 0 < δ)
    (hM : HasSum (fun j => pw h ε j * Zt h r j) M) (hM' : |M - h * G h ε| ≤ δ / 4 * G h ε)
    (hB : ∀ j, |Zt h r j - h| ≤ B) (hBδ : δ ≤ 2 * B) :
    ∑ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d ≤
      24 * (N : ℝ) ^ 2 * Real.exp (-(N * δ ^ 2 / (8 * B ^ 2))) * Zs N D ε := by
  have hB0 : 0 < B := by linarith
  set s := δ / (2 * B ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hsB : s * B ≤ 1 := by
    rw [hs, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have one : ∀ σ : ℝ, |σ| = s → ∑ d ∈ parityLists N D ε, wt d *
      ∏ i, Real.exp (σ * (Zt h r (d i) - h)) ≤
      12 * (N : ℝ) ^ 2 * Real.exp (N * (s * (δ / 4) + s ^ 2 * B ^ 2)) * Zs N D ε := by
    intro σ hσ
    have h2 := transfer_le H (fun _ j => Real.exp (σ * (Zt h r j - h))) (fun _ _ => (Real.exp_pos _).le)
      (fun _ => Real.exp (|σ| * (δ / 4) + σ ^ 2 * B ^ 2))
      (fun _ => mgf_Zt H.eps H.h1 hM hM' hB (by rwa [hσ]) _)
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul, ← sq_abs σ, hσ] at h2
    exact h2
  have key : ∀ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d ≤ Real.exp (-(s * (N * δ))) *
        (wt d * ∏ i, Real.exp (s * (Zt h r (d i) - h)) +
          wt d * ∏ i, Real.exp (-s * (Zt h r (d i) - h))) := by
    intro d hd
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hd
    have h4 : ∑ i, (Zt h r (d i) - h) = ∑ i, ((d i : ℝ) - h) ^ 2 - N * h := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      exact sum_congr rfl fun i _ => by rw [Zt, ite_eq_left (h2 i)]
    rw [← Real.exp_sum, ← Real.exp_sum, ← mul_sum, ← mul_sum, h4, ← mul_add, mul_left_comm]
    refine le_mul_of_one_le_right (wt_pos d).le ?_
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    set y := ∑ i, ((d i : ℝ) - h) ^ 2 - N * h
    rcases lt_abs.1 h3 with h5 | h5
    · have : 1 ≤ Real.exp (-(s * (N * δ)) + s * y) := Real.one_le_exp (by nlinarith)
      linarith [Real.exp_pos (-(s * (N * δ)) + -s * y)]
    · have : 1 ≤ Real.exp (-(s * (N * δ)) + -s * y) := Real.one_le_exp (by nlinarith)
      linarith [Real.exp_pos (-(s * (N * δ)) + s * y)]
  have hnn : ∀ σ : ℝ, ∀ d : Fin N → ℕ, 0 ≤ wt d * ∏ i, Real.exp (σ * (Zt h r (d i) - h)) := fun σ d =>
    mul_nonneg (wt_pos d).le (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have up : ∀ σ : ℝ, |σ| = s → ∑ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d * ∏ i, Real.exp (σ * (Zt h r (d i) - h)) ≤
      12 * (N : ℝ) ^ 2 * Real.exp (N * (s * (δ / 4) + s ^ 2 * B ^ 2)) * Zs N D ε := fun σ hσ =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => hnn σ d).trans (one σ hσ)
  have e : Real.exp (-(N * δ ^ 2 / (8 * B ^ 2))) =
      Real.exp (-(s * (N * δ))) * Real.exp (N * (s * (δ / 4) + s ^ 2 * B ^ 2)) := by
    rw [← Real.exp_add]; congr 1; rw [hs]; field_simp; ring
  rw [e]
  calc _ ≤ Real.exp (-(s * (N * δ))) *
        (12 * (N : ℝ) ^ 2 * Real.exp (N * (s * (δ / 4) + s ^ 2 * B ^ 2)) * Zs N D ε +
          12 * (N : ℝ) ^ 2 * Real.exp (N * (s * (δ / 4) + s ^ 2 * B ^ 2)) * Zs N D ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (up s (abs_of_pos hs0))
          (up (-s) (by rw [abs_neg, abs_of_pos hs0]))) (Real.exp_pos _).le
    _ = _ := by ring

end Transfer

/-! ### The normalizing sum -/

section Asymptotics

open StsV4.Partial (Typical.h)
open StsV4.Pinning.Concentration (large)

/-- Stirling's formula with an explicit quantifier. -/
lemma stirling {η : ℝ} (hη : 0 < η) : ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D ≥ D₀,
    |(D ! : ℝ) / (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) - 1| ≤ η := by
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_ge_atTop 1] with D hD
    have : (0 : ℝ) < D := by exact_mod_cast hD
    have := Real.pi_pos
    have := Real.exp_pos 1
    positivity)).1 Stirling.factorial_isEquivalent_stirling
  obtain ⟨D₀, h2⟩ := Metric.tendsto_atTop.1 h1 η hη
  refine ⟨max D₀ 1, le_max_right _ _, fun D hD => ?_⟩
  have h3 := h2 D ((le_max_left _ _).trans hD)
  rw [Real.dist_eq] at h3
  exact h3.le

variable {κ A₁ A₂ : ℝ}

/-- **The sum of the weights over all lists.** -/
lemma Zs_asymp {N D ε : ℕ} (hN : 1 ≤ N) (hε : ε < 2) (hD : D % 2 = (ε * N) % 2) {h η : ℝ}
    (hDh : (D : ℝ) = N * h) (hlog : Real.log N ≤ h) (hη : 2 * (N * Real.exp (-(2 * h))) ≤ η) :
    |Zs N D ε / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) - 1| ≤ η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := parity_multinomial_asymptotic N D ε hN hε hD (by
    rw [hDh]
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    nlinarith)
  have h2 : -2 * (D : ℝ) / N = -(2 * h) := by rw [hDh]; field_simp
  rw [h2] at h1
  have hF : (0 : ℝ) < D ! := by positivity
  have hA : (0 : ℝ) < 2 * (N : ℝ) ^ D / 2 ^ N := by positivity
  have h3 : Zs N D ε / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) - 1 =
      (paritySum N D ε - 2 * (N : ℝ) ^ D / 2 ^ N) / (2 * (N : ℝ) ^ D / 2 ^ N) := by
    rw [Zs_eq]; field_simp
  rw [h3, abs_div, abs_of_pos hA, div_le_iff₀ hA]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hη hA.le

/-- The product comparison loses only a power of `N`. -/
lemma scale_of {N D ε : ℕ} (hN : 1 ≤ N) (hε : ε < 2) (hD : D % 2 = (ε * N) % 2) {h : ℝ}
    (hDh : (D : ℝ) = N * h) (hh : 1 ≤ h) (hlog : Real.log N ≤ h) (hhN : h ≤ N)
    (hexp : 2 * (N * Real.exp (-(2 * h))) ≤ 1 / 2)
    (hst : |(D ! : ℝ) / (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) - 1| ≤ 1) : Scale N D ε h := by
  refine ⟨hε, hh, ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh0 : 0 < h := by linarith
  have hD0 : (0 : ℝ) < D := by rw [hDh]; positivity
  have hF : (0 : ℝ) < D ! := by positivity
  -- the lower bound of the sum
  have h1 := Zs_asymp hN hε hD hDh hlog hexp
  have hA : (0 : ℝ) < 2 * (N : ℝ) ^ D / (2 ^ N * D !) := by positivity
  have h2 : (N : ℝ) ^ D / (2 ^ N * D !) ≤ Zs N D ε := by
    have h3 := (abs_le.1 h1).1
    have h4 : 1 / 2 ≤ Zs N D ε / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) := by linarith
    rw [le_div_iff₀ hA] at h4
    refine le_trans (le_of_eq ?_) h4
    ring
  -- the upper bound of the product
  have h3 : G h ε ^ N ≤ 2 * (Real.exp D / 2 ^ N) := by
    calc G h ε ^ N ≤ (Real.exp h / 2 * Real.exp (Real.exp (-(2 * h)))) ^ N :=
          pow_le_pow_left₀ (G_pos hh ε).le (G_le h ε) N
      _ = Real.exp D / 2 ^ N * Real.exp (N * Real.exp (-(2 * h))) := by
          rw [mul_pow, div_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hDh]
      _ ≤ Real.exp D / 2 ^ N * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h4 : Real.exp (N * Real.exp (-(2 * h))) ≤ Real.exp (1 / 4) :=
            Real.exp_le_exp.2 (by linarith)
          have h5 := Real.abs_exp_sub_one_le (x := 1 / 4) (by rw [abs_of_pos] <;> norm_num)
          have h6 := (abs_le.1 h5).2
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h6
          linarith
      _ = _ := by ring
  -- Stirling
  have hπ := Real.pi_pos
  have hSp : 0 < √(2 * D * Real.pi) * (D / Real.exp 1) ^ D := by
    have := Real.exp_pos 1; positivity
  have h4 : (D ! : ℝ) ≤ 2 * (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) := by
    have h5 := (abs_le.1 hst).2
    have h6 : (D ! : ℝ) / (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) ≤ 2 := by linarith
    rwa [div_le_iff₀ hSp] at h6
  have h5 : √(2 * D * Real.pi) ≤ 3 * (N : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h6 : (D : ℝ) ≤ N ^ 2 := by rw [hDh, sq]; gcongr
    have h7 : (N : ℝ) ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    have h8 := Real.pi_lt_four
    nlinarith
  have h6 : (D ! : ℝ) * Real.exp D ≤ 6 * (N : ℝ) ^ 2 * (D : ℝ) ^ D := by
    have h7 : (D / Real.exp 1 : ℝ) ^ D * Real.exp D = (D : ℝ) ^ D := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one]; field_simp
    calc (D ! : ℝ) * Real.exp D ≤ 2 * (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) * Real.exp D := by
          gcongr
      _ = 2 * √(2 * D * Real.pi) * (D : ℝ) ^ D := by rw [← h7]; ring
      _ ≤ 2 * (3 * (N : ℝ) ^ 2) * (D : ℝ) ^ D := by gcongr
      _ = _ := by ring
  refine h3.trans ?_
  have h7 : h ^ D * ((N : ℝ) ^ D / (2 ^ N * D !)) = (D : ℝ) ^ D / (2 ^ N * D !) := by
    rw [hDh, mul_pow]; ring
  calc 2 * (Real.exp D / 2 ^ N) = 2 * (D ! * Real.exp D) / (2 ^ N * D !) := by field_simp
    _ ≤ 2 * (6 * (N : ℝ) ^ 2 * (D : ℝ) ^ D) / (2 ^ N * D !) := by gcongr
    _ = 12 * (N : ℝ) ^ 2 * (h ^ D * ((N : ℝ) ^ D / (2 ^ N * D !))) := by rw [h7]; ring
    _ ≤ _ := by gcongr

/-- The size of `𝖴` when the variance is close to `h`. -/
lemma U_close {n h V δ : ℝ} (hn : 0 < n) (hh : 1 ≤ h) (hδ1 : δ ≤ 1)
    (hV : |V - n * h| ≤ n * δ) :
    |V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2) - (h + 1) / 4| ≤ δ := by
  have hh0 : 0 < h := by linarith
  set v := V / n with hv
  have hVv : V = v * n := by rw [hv]; field_simp
  have h1 : |v - h| ≤ δ := by
    have : V - n * h = n * (v - h) := by rw [hVv]; ring
    rw [this, abs_mul, abs_of_pos hn] at hV
    exact le_of_mul_le_mul_left hV hn
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  obtain ⟨y, hy⟩ : ∃ y, v = h * (1 + y) := ⟨v / h - 1, by field_simp; ring⟩
  have h2 : |y| ≤ δ := by
    have : v - h = h * y := by rw [hy]; ring
    rw [this, abs_mul, abs_of_pos hh0] at h1
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left (abs_nonneg _) hh
  have e : V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2) - (h + 1) / 4 = ((v - h) + (2 * y + y ^ 2)) / 4 := by
    have e1 : V ^ 2 / (4 * n ^ 2 * h ^ 2) = (1 + y) ^ 2 / 4 := by rw [hVv, hy]; field_simp
    have e2 : V / (4 * n) = v / 4 := by rw [hVv]; field_simp
    rw [e1, e2]; ring
  rw [e]
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  have h5 : y ^ 2 ≤ δ := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg y]

lemma exp_le_inv_pow {n L a : ℝ} (hexpL : Real.exp (-L) = n⁻¹) (e : ℕ) (ha : a ≤ -(e * L)) :
    Real.exp a ≤ n⁻¹ ^ e := by
  rw [← hexpL, ← Real.exp_natCast_mul, Real.exp_le_exp]; linarith

/-- The size of the first exceptional set. -/
lemma num0 {n h L c δ θ r : ℝ} (hL1 : 1 ≤ L) (hc : 6 ≤ c) (hn : 0 < n) (hexpL : Real.exp (-L) = n⁻¹)
    (hhθ : h * θ ^ 2 = L) (hθr : θ * r = c * L) (hn1 : 1 ≤ n) (hinv : 96 * n⁻¹ ≤ δ) :
    96 * n ^ 3 * Real.exp (h * θ ^ 2 - θ * r) ≤ δ := by
  have e1 : Real.exp (h * θ ^ 2 - θ * r) ≤ n⁻¹ ^ 5 := by
    refine exp_le_inv_pow hexpL 5 ?_
    rw [hhθ, hθr]; push_cast; nlinarith
  calc _ ≤ 96 * n ^ 3 * n⁻¹ ^ 5 := by gcongr
    _ = 96 * (n⁻¹ * n⁻¹) := by field_simp
    _ ≤ 96 * (n⁻¹ * 1) := by gcongr; exact inv_le_one_of_one_le₀ hn1
    _ ≤ δ := by linarith

/-- The size of the error of the mean. -/
lemma num1 {n h L c δ θ r : ℝ} (hL1 : 1 ≤ L) (hc : 6 ≤ c) (hθ0 : 0 < θ) (hn : 0 < n)
    (hexpL : Real.exp (-L) = n⁻¹) (hhθ : h * θ ^ 2 = L) (hθr : θ * r = c * L) (hLh : L ≤ h)
    (hh2 : h ^ 2 ≤ n) (hhn : h ≤ n) (hinv : 24 * n⁻¹ ≤ δ / 4) :
    8 * h ^ 2 * Real.exp (-(2 * h)) + 16 / θ ^ 2 * Real.exp (4 * h * θ ^ 2 - θ * r) ≤ δ / 4 := by
  have e0 : Real.exp (-(2 * h)) ≤ n⁻¹ ^ 2 := exp_le_inv_pow hexpL 2 (by push_cast; linarith)
  have e1 : 8 * h ^ 2 * Real.exp (-(2 * h)) ≤ 8 * n⁻¹ := by
    calc _ ≤ 8 * n * n⁻¹ ^ 2 := by gcongr
      _ = _ := by field_simp
  have e2 : Real.exp (4 * h * θ ^ 2 - θ * r) ≤ n⁻¹ ^ 2 := by
    refine exp_le_inv_pow hexpL 2 ?_
    rw [show 4 * h * θ ^ 2 = 4 * (h * θ ^ 2) by ring, hhθ, hθr]; push_cast; nlinarith
  have e3 : 16 / θ ^ 2 ≤ 16 * n := by
    rw [div_le_iff₀ (by positivity)]
    have : h * θ ^ 2 ≤ n * θ ^ 2 := by gcongr
    linarith
  have e4 : 16 / θ ^ 2 * Real.exp (4 * h * θ ^ 2 - θ * r) ≤ 16 * n⁻¹ := by
    calc _ ≤ 16 * n * n⁻¹ ^ 2 := by gcongr
      _ = _ := by field_simp
  linarith

/-- The size of the second exceptional set. -/
lemma num2 {n h L c δ : ℝ} (hh1 : 1 ≤ h) (hL1 : 1 ≤ L) (hδ0 : 0 < δ) (hc : 0 < c) (hn : 0 < n)
    (hexpL : Real.exp (-L) = n⁻¹) (hinv : 24 * n⁻¹ ≤ δ) (hk : 64 * c ^ 4 / δ ^ 2 * h ^ 3 * L ^ 3 ≤ n) :
    24 * n ^ 2 * Real.exp (-(n * δ ^ 2 / (8 * (c ^ 2 * (h * L)) ^ 2))) ≤
      δ * Real.exp (-(h + 1) / 4) := by
  have hh0 : 0 < h := by linarith
  have hL0 : 0 < L := by linarith
  have e1 : 8 * (h * L) ≤ n * δ ^ 2 / (8 * (c ^ 2 * (h * L)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc 8 * (h * L) * (8 * (c ^ 2 * (h * L)) ^ 2) = 64 * c ^ 4 / δ ^ 2 * h ^ 3 * L ^ 3 * δ ^ 2 := by
          field_simp; norm_num
      _ ≤ n * δ ^ 2 := by gcongr
  have e2 : 0 ≤ (h - 1) * (L - 1) := mul_nonneg (by linarith) (by linarith)
  have e3 : Real.exp (-(n * δ ^ 2 / (8 * (c ^ 2 * (h * L)) ^ 2))) ≤
      n⁻¹ ^ 3 * Real.exp (-(h + 1) / 4) := by
    rw [← hexpL, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith
  calc _ ≤ 24 * n ^ 2 * (n⁻¹ ^ 3 * Real.exp (-(h + 1) / 4)) :=
        mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = 24 * n⁻¹ * Real.exp (-(h + 1) / 4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le

open Classical in
/-- The conclusion of Lemma 4.10 from the bounds of the two exceptional sets. -/
lemma combine {N l : ℕ} {c h r δ η : ℝ} (hN2 : 2 ≤ N) (h6 : 6 * l ≤ N * (N - 1)) (hh : Typical.h N l = h)
    (hr : c * √(h * Real.log N) = r) (hh1 : 1 ≤ h) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hδη : δ ≤ η / 8)
    {D ε : ℕ} (hD : D = N * (N - 1) - 6 * l) (hε : ε = (N - 1) % 2) (hZ : 0 < Zs N D ε)
    (t1' : ∑ d ∈ (parityLists N D ε).filter (fun d => ¬∀ i, |(d i : ℝ) - h| ≤ r), wt d ≤ δ * Zs N D ε)
    (t2' : ∑ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d ≤ δ * Real.exp (-(h + 1) / 4) * Zs N D ε) :
    |(∑ d ∈ lists N l c, Real.exp (-U d) * wt d) / Zs N D ε / Real.exp (-(h + 1) / 4) - 1| ≤ η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlists : lists N l c = (parityLists N D ε).filter fun d => ∀ i, |(d i : ℝ) - h| ≤ r := by
    unfold lists; rw [hh, hr, hD, hε]
  set Z := Zs N D ε with hZd
  set A := Real.exp (-(h + 1) / 4) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the good lists
  set 𝒢 := (parityLists N D ε).filter fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
    ¬N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h| with h𝒢
  set ℬ := (parityLists N D ε).filter fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
    N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h| with hℬ
  have split1 : ∀ f : (Fin N → ℕ) → ℝ, ∑ d ∈ lists N l c, f d = ∑ d ∈ ℬ, f d + ∑ d ∈ 𝒢, f d := by
    intro f
    rw [hlists, ← sum_filter_add_sum_filter_not _ fun d : Fin N → ℕ =>
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|, filter_filter, filter_filter]
  have split2 : Z = ∑ d ∈ lists N l c, wt d +
      ∑ d ∈ (parityLists N D ε).filter (fun d => ¬∀ i, |(d i : ℝ) - h| ≤ r), wt d := by
    rw [hZd, Zs, hlists, sum_filter_add_sum_filter_not]
  have hU : ∀ d ∈ 𝒢, |U d - (h + 1) / 4| ≤ δ := by
    intro d hd
    obtain ⟨p1, p2, p3⟩ := mem_filter.1 hd
    have hdl : d ∈ lists N l c := by rw [hlists]; exact mem_filter.2 ⟨p1, p2⟩
    have hm := (mean_of_lists hN2 h6 hdl).2.trans hh
    push Not at p3
    have := U_close (V := degVar d) (δ := δ) hN0 hh1 (by linarith) (by unfold degVar; rw [hm]; exact p3)
    rw [U, hm]; exact this
  have hUnn : ∀ d : Fin N → ℕ, 0 ≤ U d := fun d => by
    have : 0 ≤ degVar d := sum_nonneg fun _ _ => sq_nonneg _
    unfold U; positivity
  have hwn : ∀ s : Finset (Fin N → ℕ), 0 ≤ ∑ d ∈ s, wt d := fun s => sum_nonneg fun d _ => (wt_pos d).le
  have up : ∑ d ∈ lists N l c, Real.exp (-U d) * wt d ≤ (δ + Real.exp δ) * A * Z := by
    rw [split1]
    have e1 : ∑ d ∈ ℬ, Real.exp (-U d) * wt d ≤ δ * A * Z :=
      (sum_le_sum fun d _ => mul_le_of_le_one_left (wt_pos d).le
        (Real.exp_le_one_iff.2 (by linarith [hUnn d]))).trans t2'
    have e2 : ∑ d ∈ 𝒢, Real.exp (-U d) * wt d ≤ Real.exp δ * A * Z := by
      calc _ ≤ ∑ d ∈ 𝒢, Real.exp δ * A * wt d := by
            refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (wt_pos d).le
            rw [hA, ← Real.exp_add, Real.exp_le_exp]
            linarith [(abs_le.1 (hU d hd)).1]
        _ = Real.exp δ * A * ∑ d ∈ 𝒢, wt d := by rw [mul_sum]
        _ ≤ Real.exp δ * A * Z := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => (wt_pos d).le
    linarith
  have lo : Real.exp (-δ) * (1 - 2 * δ) * A * Z ≤ ∑ d ∈ lists N l c, Real.exp (-U d) * wt d := by
    rw [split1]
    have e0 : 0 ≤ ∑ d ∈ ℬ, Real.exp (-U d) * wt d :=
      sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (wt_pos d).le
    have e1 : (1 - 2 * δ) * Z ≤ ∑ d ∈ 𝒢, wt d := by
      have e2 := split1 fun d => wt d
      have e3 : δ * A * Z ≤ δ * Z := by
        have : δ * A ≤ δ * 1 := by gcongr
        nlinarith
      linarith
    have e2 : Real.exp (-δ) * A * ∑ d ∈ 𝒢, wt d ≤ ∑ d ∈ 𝒢, Real.exp (-U d) * wt d := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (wt_pos d).le
      rw [hA, ← Real.exp_add, Real.exp_le_exp]
      linarith [(abs_le.1 (hU d hd)).2]
    have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ Real.exp (-δ) * A)
    linarith
  -- the conclusion
  have f1 := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos hδ0]; linarith)
  rw [abs_of_pos hδ0] at f1
  have f2 := Real.add_one_le_exp (-δ)
  rw [div_div, abs_le]
  constructor
  · have : 1 - η ≤ (∑ d ∈ lists N l c, Real.exp (-U d) * wt d) / (Z * A) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ lo
      have e1 : 1 - η ≤ Real.exp (-δ) * (1 - 2 * δ) := by
        have : (1 - δ) * (1 - 2 * δ) ≤ Real.exp (-δ) * (1 - 2 * δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      calc (1 - η) * (Z * A) ≤ Real.exp (-δ) * (1 - 2 * δ) * (Z * A) := by gcongr
        _ = _ := by ring
    linarith
  · have : (∑ d ∈ lists N l c, Real.exp (-U d) * wt d) / (Z * A) ≤ 1 + η := by
      rw [div_le_iff₀ (by positivity)]
      refine up.trans ?_
      calc (δ + Real.exp δ) * A * Z = (δ + Real.exp δ) * (Z * A) := by ring
        _ ≤ (1 + η) * (Z * A) :=
            mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 f1).2]) (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.10.** Let `X_1, …, X_N` be independent Poisson variables, conditioned to have the parity of
`N - 1`. Their law conditioned on `∑ X_i = D` gives every list the weight `∏ 1/d_i! / Zs`, for any mean. If
the constant `c` of the window is at least `6`, then
`𝔼[1_𝒲 e^{-𝖴(X)} | ∑ X_i = D] = (1 + o(1)) e^{-(h+1)/4}`, `h = D / N`. -/
theorem lemma_4_10 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) {c : ℝ} (hc : 6 ≤ c) :
    ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, A₁ * (N : ℝ) ^ κ ≤ Typical.h N l →
      Typical.h N l ≤ A₂ * (N : ℝ) ^ κ →
        0 < Zs N (N * (N - 1) - 6 * l) ((N - 1) % 2) ∧
        |(∑ d ∈ lists N l c, Real.exp (-U d) * wt d) / Zs N (N * (N - 1) - 6 * l) ((N - 1) % 2) /
          Real.exp (-(Typical.h N l + 1) / 4) - 1| ≤ η := by
  classical
  intro η hη
  obtain ⟨D₀, -, hst⟩ := stirling one_pos
  set δ := min (η / 8) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδη : δ ≤ η / 8 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := large h0 h1 hA₁ hA₂ (64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2) 3
  refine ⟨max N₁ (max (D₀ + 2) ⌈1000 / δ⌉₊), fun N hN l hlo hhi => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := hN
  obtain ⟨k1, k2, k3⟩ := hN₁ N g1 _ hlo hhi
  have hNδ : 1000 ≤ δ * N := by
    have := (Nat.le_ceil (1000 / δ)).trans (by exact_mod_cast g3 : ((⌈1000 / δ⌉₊ : ℕ) : ℝ) ≤ N)
    rwa [div_le_iff₀' hδ0] at this
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1000 : (1000 : ℝ) ≤ N := by nlinarith
  have hc2 : (36 : ℝ) ≤ c ^ 2 := by nlinarith
  have hMpos : 0 < 64 * c ^ 4 / δ ^ 2 := by positivity
  set h := Typical.h N l with hh
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by linarith
  have hL3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hcL : 16 * c ^ 2 * L ≤ h := by
    refine le_trans ?_ k2
    have : 0 < L := by linarith
    calc 16 * c ^ 2 * L ≤ (64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2) * L := by gcongr; linarith
      _ ≤ _ := by gcongr
  have hLh : 576 * L ≤ h := by nlinarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hh3 : h ^ 3 ≤ N := by
    refine le_trans ?_ k3
    have e1 : 1 ≤ 64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2 := by linarith
    have e2 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    calc h ^ 3 = 1 * h ^ 3 * 1 := by ring
      _ ≤ _ := by gcongr
  have hh2 : h ^ 2 ≤ N := (pow_le_pow_right₀ hh1 (by norm_num)).trans hh3
  have hhN : h ≤ N := by nlinarith
  have h6 := six_le hN2 hh0
  set D := N * (N - 1) - 6 * l with hD
  set ε := (N - 1) % 2 with hε
  have hDh : (D : ℝ) = N * h := (mul_h hN2 h6).symm
  have hε2 : ε < 2 := Nat.mod_lt _ (by norm_num)
  have hpar : D % 2 = (ε * N) % 2 := by
    have e1 : (N * (N - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self N)
    have e2 : (ε * N) % 2 = 0 := by
      rw [hε, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]; exact e1
    omega
  have hexpL : Real.exp (-L) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]
  have hexp2 : Real.exp (-(2 * h)) ≤ (N : ℝ)⁻¹ ^ 2 := by
    rw [← hexpL, ← Real.exp_natCast_mul, Real.exp_le_exp]; push_cast; linarith
  have hexp3 : N * Real.exp (-(2 * h)) ≤ (N : ℝ)⁻¹ := by
    calc _ ≤ N * (N : ℝ)⁻¹ ^ 2 := by gcongr
      _ = _ := by field_simp
  have hNinv : (N : ℝ)⁻¹ ≤ δ / 1000 := by
    rw [inv_le_comm₀ hN0 (by positivity), inv_div, div_le_iff₀' hδ0]; exact hNδ
  have hDN : D₀ ≤ D := by
    have e1 : (D₀ : ℝ) ≤ D := by
      have : (D₀ : ℝ) ≤ N := by exact_mod_cast (by omega : D₀ ≤ N)
      rw [hDh]; nlinarith
    exact_mod_cast e1
  have hsc : Scale N D ε h := scale_of (by omega) hε2 hpar hDh hh1 (by linarith) hhN
    (by linarith) (hst D hDN)
  have hZ : 0 < Zs N D ε := by
    have h2 := hsc.poly
    have h3 : 0 < G h ε ^ N := pow_pos (G_pos hh1 ε) N
    by_contra h4
    push Not at h4
    have : 12 * (N : ℝ) ^ 2 * (h ^ D * Zs N D ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4)
    linarith
  refine ⟨hZ, ?_⟩
  -- the parameters
  set r := c * √(h * L) with hr
  set θ := √(L / h) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = L / h := Real.sq_sqrt (by positivity)
  have hhθ : h * θ ^ 2 = L := by rw [hθ2]; field_simp
  have hθr : θ * r = c * L := by
    have e1 : √(L / h) * √(h * L) = L := by
      rw [← Real.sqrt_mul (by positivity), show L / h * (h * L) = L ^ 2 by field_simp,
        Real.sqrt_sq (by linarith)]
    rw [hr, hθ]
    calc _ = c * (√(L / h) * √(h * L)) := by ring
      _ = _ := by rw [e1]
  have hθ1 : 2 * θ ≤ 1 := by
    have : θ ≤ 1 / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hh0]; linarith
    linarith
  have hr2 : r ^ 2 = c ^ 2 * (h * L) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  -- the mean of the truncated square
  obtain ⟨M, hM, hM'⟩ := mean_Zt (κ₀ := δ / 4) (r := r) hε2 hh1 hθ0 hθ1
    (num1 hL1 hc hθ0 hN0 hexpL hhθ hθr (by linarith) hh2 hhN (by linarith))
  have hcL1 : 1 ≤ c ^ 2 * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hB : ∀ j, |Zt h r j - h| ≤ c ^ 2 * (h * L) := by
    intro j
    have e1 := Zt_nonneg h r j
    have e2 := Zt_le h (r := r) j
    rw [hr2] at e2
    have e3 : h ≤ c ^ 2 * (h * L) := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hB1 : 1 ≤ c ^ 2 * (h * L) := by nlinarith
  -- the exceptional sets
  have t1 := tail_window hsc (r := r) hθ0.le (by linarith)
  have t2 := tail_var hsc (r := r) hδ0 hM hM' hB (by linarith)
  set Z := Zs N D ε with hZd
  set A := Real.exp (-(h + 1) / 4) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have t1' : ∑ d ∈ (parityLists N D ε).filter (fun d => ¬∀ i, |(d i : ℝ) - h| ≤ r), wt d ≤ δ * Z := by
    refine t1.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    exact num0 hL1 hc hN0 hexpL hhθ hθr (by linarith) (by linarith)
  have t2' : ∑ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d ≤ δ * A * Z := by
    refine t2.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    refine num2 hh1 hL1 hδ0 (by linarith) hN0 hexpL (by linarith) ?_
    refine le_trans ?_ k3
    have e1 : 64 * c ^ 4 / δ ^ 2 ≤ 64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 (by positivity)) (by positivity)
  exact combine hN2 h6 hh.symm hr.symm hh1 hδ0 hδ1 hδη hD hε hZ t1' t2'

end Asymptotics

/-! ### Lemma 4.9 and Theorem 1.3 -/

section Final

open StsV4.Partial (Typical.h)
open StsV4.Pinning.Concentration (large)
open PalomarStsV4 (IsPinnedList degreeProb pinP₀ pinFormula)

variable {κ A₁ A₂ : ℝ}

/-- For large `N` and `H ≍ N^κ`, `κ < 1/3`: `H³ / N` and `N e^{-H}` are small. -/
lemma facts (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ, A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
      (1 : ℝ) ≤ N ∧ (10 : ℝ) ≤ H ∧ (H : ℝ) ^ 3 ≤ ζ * N ∧ 100 * (H : ℝ) ^ 3 ≤ N ∧
        10 * Real.log N ≤ H ∧ N * Real.exp (-(H : ℝ)) ≤ ζ := by
  obtain ⟨N₀, h2⟩ := large h0 h1 hA₁ hA₂ (1 / ζ + 100) 1
  refine ⟨max N₀ 1, fun N hN H hlo hhi => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h2 N ((le_max_left _ _).trans hN) H hlo hhi
  rw [pow_one] at k2 k3
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hz : 0 < 1 / ζ := by positivity
  set L := Real.log N with hL
  have hL1 : 100 ≤ L := by linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have e1 : (1 / ζ + 100) * (H : ℝ) ^ 3 ≤ N := by
    refine le_trans ?_ k3
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have e2 : 100 * L ≤ H := by nlinarith
  have hH3 : 0 ≤ (H : ℝ) ^ 3 := by positivity
  refine ⟨hN1, by linarith, ?_, by nlinarith, by linarith, ?_⟩
  · have e3 : 1 / ζ * (H : ℝ) ^ 3 ≤ N := by nlinarith
    rwa [one_div, inv_mul_le_iff₀ hζ] at e3
  · have e3 : Real.exp (-(H : ℝ)) ≤ (N : ℝ)⁻¹ ^ 2 := by
      refine exp_le_inv_pow (L := L) (by rw [hL, Real.exp_neg, Real.exp_log hN0]) 2 ?_
      push_cast; linarith
    have e4 : L ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
    have e5 : (N : ℝ)⁻¹ ≤ ζ := by
      rw [inv_le_comm₀ hN0 hζ, ← one_div]; linarith
    calc _ ≤ N * (N : ℝ)⁻¹ ^ 2 := by gcongr
      _ = (N : ℝ)⁻¹ := by field_simp
      _ ≤ ζ := e5

lemma two_choose (H : ℕ) : 2 * H.choose 2 = H * (H - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self H).two_dvd

/-- `D = N H - 2 m` as a real number. -/
lemma cast_D {N H : ℕ} (hH : 1 ≤ H) (hHN : H ≤ N) :
    ((N * H - 2 * H.choose 2 : ℕ) : ℝ) = N * H - H * (H - 1) ∧ 2 * H.choose 2 ≤ N * H := by
  have h1 : 2 * H.choose 2 ≤ N * H := by
    rw [two_choose, mul_comm N]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, h1⟩
  rw [Nat.cast_sub h1, two_choose]
  push_cast [Nat.cast_sub hH]
  ring

set_option maxHeartbeats 1000000 in
/-- **Stirling's formula at `D = N H - H (H - 1)`**: `D! / N^D = (1 + o(1)) √(2πNH) e^{-NH} H^D`. -/
theorem stir (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : ∀ η > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ H : ℕ, A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
      |((N * H - 2 * H.choose 2)! : ℝ) / ((N : ℝ) ^ (N * H - 2 * H.choose 2) *
        (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ (N * H - 2 * H.choose 2))) - 1| ≤
        η := by
  intro η hη
  set η' := min (η / 8) 1 with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'2 : η' ≤ η / 8 := min_le_left _ _
  obtain ⟨D₀, -, hst⟩ := stirling hη'0
  obtain ⟨N₁, hN₁⟩ := facts h0 h1 hA₁ hA₂ (ζ := η' / 4) (by positivity)
  refine ⟨max N₁ D₀, fun N hN H hlo hhi => ?_⟩
  obtain ⟨hN1, hH10, hH3, hH3', -, -⟩ := hN₁ N ((le_max_left _ _).trans hN) H hlo hhi
  have hN0 : (0 : ℝ) < N := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hHH : (H : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith [sq_nonneg ((H : ℝ))]
  have hHN : (H : ℝ) ≤ N := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (by linarith : (1 : ℝ) ≤ H)
  obtain ⟨hDc, -⟩ := cast_D hH1 (by exact_mod_cast hHN : H ≤ N)
  set D := N * H - 2 * H.choose 2 with hD
  -- `D = N H (1 - y)`
  set y := ((H : ℝ) - 1) / N with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hN0.le
  have hyH : y * N = H - 1 := by rw [hy]; field_simp
  have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ hN0]; linarith
  have hDy : (D : ℝ) = N * H * (1 - y) := by
    rw [hDc]; linear_combination (H : ℝ) * hyH
  have h1y : 0 < 1 - y := by linarith
  have hD0 : (0 : ℝ) < D := by rw [hDy]; positivity
  have hDN : D₀ ≤ D := by
    have e1 : (N : ℝ) ≤ D := by
      rw [hDy]
      have : 1 ≤ (H : ℝ) * (1 - y) := by nlinarith
      nlinarith
    have e2 : N ≤ D := by exact_mod_cast e1
    exact ((le_max_right _ _).trans hN).trans e2
  have hs := hst D hDN
  -- the quotient of the two forms
  set ℓ := Real.log (1 - y) with hℓ
  set w := ℓ / 2 + D * ℓ + N * H * y with hw
  have hπ := Real.pi_pos
  have hS : √(2 * D * Real.pi) * (D / Real.exp 1) ^ D =
      Real.exp w * ((N : ℝ) ^ D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D)) := by
    have e1 : √(2 * D * Real.pi) = √(2 * Real.pi * N * H) * Real.exp (ℓ / 2) := by
      rw [show Real.exp (ℓ / 2) = √(1 - y) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1y, ← hℓ]; congr 1; ring,
        ← Real.sqrt_mul (by positivity), hDy]
      congr 1; ring
    have e2 : (D / Real.exp 1 : ℝ) ^ D = (N : ℝ) ^ D * (H : ℝ) ^ D * Real.exp (D * ℓ) * Real.exp (-D) := by
      have e3 : Real.exp (D * ℓ) = (1 - y) ^ D := by
        rw [Real.exp_natCast_mul, hℓ, Real.exp_log h1y]
      have e4 : Real.exp (-(D : ℝ)) = (Real.exp 1 ^ D)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one]
      rw [div_pow, e3, e4, ← mul_pow, ← mul_pow, ← hDy, div_eq_mul_inv]
    have e5 : Real.exp w = Real.exp (ℓ / 2) * Real.exp (D * ℓ) * Real.exp (-D) *
        Real.exp (N * H) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [hw, hDy]; ring
    have e6 : Real.exp (N * H) * Real.exp (-(N * H : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [e1, e2, e5]
    calc _ = √(2 * Real.pi * N * H) * Real.exp (ℓ / 2) * ((N : ℝ) ^ D * (H : ℝ) ^ D * Real.exp (D * ℓ) *
          Real.exp (-D)) * 1 := (mul_one _).symm
      _ = _ := by rw [← e6]; ring
  have hℓ1 : ℓ ≤ -y := by
    have := Real.log_le_sub_one_of_pos h1y
    linarith
  have hℓ2 : -y - y ^ 2 * 2 ≤ ℓ := by
    have h2 := log_approx (z := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
    rw [← sub_eq_add_neg] at h2
    have := (abs_le.1 h2).1
    rw [neg_sq] at this
    linarith
  have hNy2 : N * H * y ^ 2 ≤ (H : ℝ) ^ 3 / N := by
    rw [le_div_iff₀ hN0]
    have : N * H * y ^ 2 * N = H * (y * N) ^ 2 := by ring
    rw [this, hyH]
    have : ((H : ℝ) - 1) ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
    calc (H : ℝ) * ((H : ℝ) - 1) ^ 2 ≤ H * (H : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hyH3 : y ≤ (H : ℝ) ^ 3 / N := by rw [hy]; gcongr; linarith
  have hζ : (H : ℝ) ^ 3 / N ≤ η' / 4 := by rw [div_le_iff₀ hN0]; exact hH3
  have hNH0 : (0 : ℝ) < N * H := by positivity
  have hw1 : |w| ≤ η' := by
    have u1 : w ≤ N * H * y ^ 2 := by
      have : (D : ℝ) * ℓ ≤ D * -y := mul_le_mul_of_nonneg_left hℓ1 hD0.le
      rw [hw]; rw [hDy] at this ⊢; nlinarith
    have u2 : -y - 2 * (N * H * y ^ 2) ≤ w := by
      have : (D : ℝ) * (-y - y ^ 2 * 2) ≤ D * ℓ := mul_le_mul_of_nonneg_left hℓ2 hD0.le
      have e1 : y ^ 2 ≤ y / 2 := by nlinarith
      have e2 : 0 ≤ N * H * y ^ 2 * (1 + 2 * y) := by positivity
      rw [hw]; rw [hDy] at this ⊢
      have e3 : N * H * (1 - y) * (-y - y ^ 2 * 2) =
          -(N * H * y) - N * H * y ^ 2 + 2 * (N * H * y ^ 2) * y := by ring
      nlinarith [mul_nonneg (mul_nonneg hNH0.le (sq_nonneg y)) hy0]
    rw [abs_le]
    constructor <;> linarith
  have hexp := Real.abs_exp_sub_one_le (hw1.trans hη'1)
  have hx : 0 < (N : ℝ) ^ D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D) := by
    positivity
  set x := (N : ℝ) ^ D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D)
  have hEpos := Real.exp_pos w
  set e := (D ! : ℝ) / (√(2 * D * Real.pi) * (D / Real.exp 1) ^ D) - 1 with he
  have hfin : (D ! : ℝ) / x = Real.exp w * (1 + e) := by
    rw [he, hS]; field_simp; ring
  rw [hfin]
  have hE3 : Real.exp w ≤ 3 := by
    have := (abs_le.1 hexp).2
    linarith
  calc |Real.exp w * (1 + e) - 1| = |(Real.exp w - 1) + Real.exp w * e| := by ring_nf
    _ ≤ |Real.exp w - 1| + |Real.exp w * e| := abs_add_le _ _
    _ ≤ 2 * |w| + 3 * η' := by
        refine add_le_add hexp ?_
        rw [abs_mul, abs_of_pos hEpos]
        exact mul_le_mul hE3 hs (abs_nonneg _) (by norm_num)
    _ ≤ η := by linarith

/-- The Poisson law with mean `H`, conditioned to have the parity of `H`. -/
noncomputable def poissonMass (H j : ℕ) : ℝ := pw H (H % 2) j / G H (H % 2)

/-- The probability that `N` independent variables with this law have the sum `D`. -/
noncomputable def sumProb (N H D : ℕ) : ℝ :=
  ∑ d ∈ piAntidiag (univ : Finset (Fin N)) D, ∏ i, poissonMass H (d i)

/-- `poissonMass` is a probability distribution. -/
lemma hasSum_poissonMass {H : ℕ} (hH : 1 ≤ H) : HasSum (poissonMass H) 1 := by
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h2 := (hasSum_pw (Nat.mod_lt H (by norm_num : 0 < 2)) (H : ℝ)).div_const (G H (H % 2))
  rwa [div_self (G_pos h1 _).ne'] at h2

lemma sumProb_eq (N H D : ℕ) :
    sumProb N H D = (H : ℝ) ^ D * Zs N D (H % 2) / G H (H % 2) ^ N := by
  rw [sumProb, Zs, parityLists, sum_filter, mul_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = D := by simpa using hd
  simp only [poissonMass]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  by_cases h2 : ∀ i, d i % 2 = H % 2
  · rw [ite_eq_left h2, wt, ← h1, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [pw, ite_eq_left (h2 i), div_eq_mul_inv]
  · rw [ite_eq_right h2, mul_zero]
    push Not at h2
    obtain ⟨i, hi⟩ := h2
    exact prod_eq_zero (mem_univ i) (by rw [pw, ite_eq_right hi])

/-- The sum of the weights over all lists for `D = N H - H (H - 1)`. -/
lemma Zs_H (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : ∀ η > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ H : ℕ, A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ → H % 2 = (N - 1) % 2 →
      |Zs N (N * H - 2 * H.choose 2) (H % 2) /
        (2 * (N : ℝ) ^ (N * H - 2 * H.choose 2) / (2 ^ N * (N * H - 2 * H.choose 2)!)) - 1| ≤ η := by
  intro η hη
  obtain ⟨N₁, hN₁⟩ := facts h0 h1 hA₁ hA₂ (ζ := η / 2) (by positivity)
  refine ⟨max N₁ 1, fun N hN H hlo hhi hpar => ?_⟩
  obtain ⟨hN1, hH10, hH3, hH3', hlog, hexp⟩ := hN₁ N ((le_max_left _ _).trans hN) H hlo hhi
  have hNn : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hH1 : 1 ≤ H := by exact_mod_cast (by linarith : (1 : ℝ) ≤ H)
  have hHH : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHH' : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
  obtain ⟨hDc, hle⟩ := cast_D hH1 (by exact_mod_cast (by linarith : (H : ℝ) ≤ N) : H ≤ N)
  have hx : (H : ℝ) * (H - 1) / N ≤ H / 2 := by
    rw [div_le_iff₀ hN0]; nlinarith
  have hlogN := Real.log_nonneg hN1
  refine Zs_asymp (h := H - H * (H - 1) / N) hNn (Nat.mod_lt _ (by norm_num)) ?_ ?_ (by linarith) ?_
  · have e1 : (2 * H.choose 2) % 2 = 0 := Nat.mul_mod_right _ _
    have e2 : (N * H) % 2 = 0 := by
      have e3 : (N * (N - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self N)
      rw [Nat.mul_mod, hpar, ← Nat.mul_mod, e3]
    have e4 : (H % 2 * N) % 2 = 0 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm, e2]
    omega
  · rw [hDc]; field_simp
  · have e1 : Real.exp (-(2 * ((H : ℝ) - H * (H - 1) / N))) ≤ Real.exp (-(H : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : N * Real.exp (-(2 * ((H : ℝ) - H * (H - 1) / N))) ≤ N * Real.exp (-(H : ℝ)) :=
      mul_le_mul_of_nonneg_left e1 hN0.le
    linarith

lemma quot_bound {a b ζ : ℝ} (hζ : ζ ≤ 1 / 4) (ha : |a - 1| ≤ ζ) (hb : |b - 1| ≤ ζ) :
    |a / b - 1| ≤ 4 * ζ := by
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  have hb0 : 0 < b := by linarith
  have e : a / b - 1 = (a - b) / b := by field_simp
  rw [e, abs_div, abs_of_pos hb0, div_le_iff₀ hb0, abs_le]
  constructor <;> nlinarith

/-- **Lemma 4.9.** Let `X_1, …, X_N` be independent Poisson variables with mean `H`, conditioned to have the
parity of `H`, and let `D = N H - H (H - 1)`. Then `ℙ(∑ X_i = D) = (1 + o(1)) 2 / √(2πNH)`. The proof uses the
exact identity for the sum of the multinomial coefficients with entries of one parity. -/
theorem lemma_4_9 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) : ∀ η > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ H : ℕ, A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ → H % 2 = (N - 1) % 2 →
      |sumProb N H (N * H - 2 * H.choose 2) / (2 / √(2 * Real.pi * N * H)) - 1| ≤ η := by
  intro η hη
  set ζ := min (η / 16) (1 / 16) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ ≤ 1 / 16 := min_le_right _ _
  have hζη : ζ ≤ η / 16 := min_le_left _ _
  obtain ⟨N₁, a1⟩ := Zs_H h0 h1 hA₁ hA₂ ζ hζ0
  obtain ⟨N₂, a2⟩ := stir h0 h1 hA₁ hA₂ ζ hζ0
  obtain ⟨N₃, a3⟩ := facts h0 h1 hA₁ hA₂ (ζ := ζ / 8) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun N hN H hlo hhi hpar => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := hN
  have b1 := a1 N g1 H hlo hhi hpar
  have b2 := a2 N g2 H hlo hhi
  obtain ⟨hN1, hH10, -, -, -, hexp⟩ := a3 N g3 H hlo hhi
  have hN0 : (0 : ℝ) < N := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  set D := N * H - 2 * H.choose 2
  set ε := H % 2
  have hπ := Real.pi_pos
  have hG := G_pos (h := H) (by linarith) ε
  -- the normalization of the Poisson weights
  set z := (-1 : ℝ) ^ ε * Real.exp (-(2 * H : ℝ)) with hz
  have hGz : G H ε = Real.exp H / 2 * (1 + z) := by
    have : Real.exp (-(H : ℝ)) = Real.exp H * Real.exp (-(2 * H : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [G, this, hz]; ring
  have hz1 : |z| ≤ Real.exp (-(H : ℝ)) := by
    rw [hz, abs_mul, abs_sign, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]; linarith
  have hNz : N * |z| ≤ ζ / 8 := (mul_le_mul_of_nonneg_left hz1 hN0.le).trans hexp
  have hz2 : |z| ≤ ζ / 8 := (le_mul_of_one_le_left (abs_nonneg _) hN1).trans hNz
  have hz3 : |z| ≤ 1 / 2 := by linarith
  have h1z : 0 < 1 + z := by linarith [(abs_le.1 hz3).1]
  have b3 : |(1 + z) ^ N - 1| ≤ ζ := by
    have e1 : (1 + z) ^ N = Real.exp (N * Real.log (1 + z)) := by
      rw [Real.exp_natCast_mul, Real.exp_log h1z]
    have e2 : |Real.log (1 + z)| ≤ 2 * |z| := by
      have e3 := log_approx hz3
      have e4 := abs_sub_abs_le_abs_sub (Real.log (1 + z)) z
      have e5 : 2 * z ^ 2 ≤ |z| := by rw [← sq_abs]; nlinarith [abs_nonneg z]
      linarith
    have e3 : |N * Real.log (1 + z)| ≤ ζ / 4 := by
      rw [abs_mul, abs_of_pos hN0]
      have := mul_le_mul_of_nonneg_left e2 hN0.le
      linarith
    rw [e1]
    have e4 := Real.abs_exp_sub_one_le (e3.trans (by linarith : ζ / 4 ≤ 1))
    linarith
  -- the quotient
  set s := (D ! : ℝ) / ((N : ℝ) ^ D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D)) with hs
  set a := Zs N D ε / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) with ha
  have hF : (0 : ℝ) < D ! := by positivity
  have key : sumProb N H D / (2 / √(2 * Real.pi * N * H)) = a / (s * (1 + z) ^ N) := by
    have e1 : √(2 * Real.pi * N * H) ≠ 0 := by positivity
    have e2 : Real.exp (-(N * H : ℝ)) = (Real.exp H ^ N)⁻¹ := by
      rw [Real.exp_neg, Real.exp_natCast_mul]
    rw [sumProb_eq, hGz, mul_pow, div_pow, ha, hs, e2]
    have e3 : (1 + z) ^ N ≠ 0 := by positivity
    field_simp
    rfl
  rw [key]
  have b4 : |s * (1 + z) ^ N - 1| ≤ 3 * ζ := by
    have e1 : s * (1 + z) ^ N - 1 = (s - 1) * (1 + z) ^ N + ((1 + z) ^ N - 1) := by ring
    have e2 : |(1 + z) ^ N| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; linarith [(abs_le.1 b3).2]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul b2 e2 (abs_nonneg _) hζ0.le
    linarith
  have := quot_bound (ζ := 3 * ζ) (by linarith) (b1.trans (by linarith)) b4
  linarith

/-- The facts about the pinned list that are used in the proof of Theorem 1.3. -/
lemma pinned {N H : ℕ} {δ : Fin N → ℕ} (hδ : IsPinnedList N H δ) (hN : (H : ℝ) ^ 3 ≤ N) (hH : (10 : ℝ) ≤ H) :
    2 ≤ N ∧ N * (N - 1) - 6 * PalomarStsV4.level N H = N * H - 2 * H.choose 2 ∧ 6 * PalomarStsV4.level N H ≤ N * (N - 1) ∧
      Typical.h N (PalomarStsV4.level N H) = H - H * (H - 1) / N ∧
      (∑ i, δ i = N * H - 2 * H.choose 2) ∧ (∀ i, δ i % 2 = (N - 1) % 2) ∧
      (∏ i, ((δ i)! : ℝ)) * ((H : ℝ) * (H - 1)) ^ H.choose 2 = (H ! : ℝ) ^ N ∧
      ∑ i, ((δ i : ℝ) - (H - H * (H - 1) / N)) ^ 2 ≤ 3 * (H : ℝ) ^ 2 := by
  obtain ⟨h2, hHN, hpar, hval, hcard, hmod⟩ := hδ
  have hHR : (1 : ℝ) ≤ H := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hDc, hle⟩ := cast_D (by omega : 1 ≤ H) hHN.le
  have hc2 := two_choose H
  have hDle : N * H - 2 * H.choose 2 ≤ N * (N - 1) := by
    refine (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have hlev : 6 * PalomarStsV4.level N H = N * (N - 1) - (N * H - 2 * H.choose 2) := by
    unfold PalomarStsV4.level
    rw [← hc2]
    generalize N * (N - 1) = a at *
    generalize N * H = b at *
    generalize H.choose 2 = m at *
    omega
  have hD : N * (N - 1) - 6 * PalomarStsV4.level N H = N * H - 2 * H.choose 2 := by omega
  have h6 : 6 * PalomarStsV4.level N H ≤ N * (N - 1) := by omega
  have hsum : ∑ i, δ i = N * H - 2 * H.choose 2 := by
    have e1 : ∀ i, δ i + (if δ i = H - 2 then 2 else 0) = H := fun i => by
      rcases hval i with h | h <;> split_ifs <;> omega
    have e2 := sum_congr (s₁ := (univ : Finset (Fin N))) rfl fun i _ => e1 i
    rw [sum_add_distrib, ← sum_filter, sum_const, hcard, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul] at e2
    omega
  have hne : H - 2 ≠ H := by omega
  have hsub : ((H - 2 : ℕ) : ℝ) = H - 2 := by rw [Nat.cast_sub h2]; norm_num
  refine ⟨hN2, hD, h6, ?_, hsum, fun i => ?_, ?_, ?_⟩
  · have e1 := mul_h hN2 h6
    rw [hD, hDc] at e1
    field_simp
    linarith
  · rcases hval i with h | h <;> omega
  · have e1 : ∀ i, ((δ i)! : ℝ) * (if δ i = H - 2 then (H : ℝ) * (H - 1) else 1) = (H ! : ℝ) := by
      intro i
      rcases hval i with h | h
      · rw [ite_eq_left h, h]
        have e2 : H ! = H * ((H - 1) * (H - 2)!) := by
          rw [show H - 2 = H - 1 - 1 by omega, Nat.mul_factorial_pred (by omega),
            Nat.mul_factorial_pred (by omega)]
        have e3 : ((H - 1 : ℕ) : ℝ) = H - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [e2]; push_cast; rw [e3]; ring
      · rw [ite_eq_right (by omega), h, mul_one]
    have e2 := prod_congr (s₁ := (univ : Finset (Fin N))) rfl fun i _ => e1 i
    rw [prod_mul_distrib, ← prod_filter, prod_const, hcard, prod_const, card_univ, Fintype.card_fin] at e2
    exact e2
  · set x := (H : ℝ) * (H - 1) / N with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hH0.le (by linarith)) hN0.le
    have e1 : ∀ i, ((δ i : ℝ) - (H - x)) ^ 2 ≤ x ^ 2 + if δ i = H - 2 then 4 else 0 := by
      intro i
      rcases hval i with h | h
      · rw [ite_eq_left h, h, hsub]; nlinarith
      · rw [ite_eq_right (by omega), h, add_zero]; exact le_of_eq (by ring)
    refine (sum_le_sum fun i _ => e1 i).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_filter, sum_const, hcard,
      nsmul_eq_mul, nsmul_eq_mul]
    have e2 : (H.choose 2 : ℝ) * 2 = H * (H - 1) := by
      have : ((2 * H.choose 2 : ℕ) : ℝ) = ((H * (H - 1) : ℕ) : ℝ) := by rw [hc2]
      push_cast [Nat.cast_sub (by omega : 1 ≤ H)] at this
      linarith
    have e3 : N * x ^ 2 ≤ (H : ℝ) ^ 2 := by
      have e4 : N * x ^ 2 = ((H : ℝ) * (H - 1)) ^ 2 / N := by rw [hx]; field_simp
      rw [e4, div_le_iff₀ hN0]
      have e5 : ((H : ℝ) * (H - 1)) ^ 2 ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
        rw [mul_pow]; gcongr; nlinarith
      have e6 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := pow_le_pow_right₀ hHR (by norm_num)
      calc _ ≤ (H : ℝ) ^ 2 * (H : ℝ) ^ 2 := e5
        _ ≤ (H : ℝ) ^ 2 * N := by gcongr; linarith
    nlinarith

lemma log_near {a η : ℝ} (hη : η ≤ 1 / 2) (ha : |a - 1| ≤ η) : 0 < a ∧ |Real.log a| ≤ 2 * η := by
  have h1 := log_approx (ha.trans hη)
  rw [add_sub_cancel] at h1
  have h2 := abs_sub_abs_le_abs_sub (Real.log a) (a - 1)
  have h3 : 2 * (a - 1) ^ 2 ≤ |a - 1| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (a - 1)]
  exact ⟨by linarith [(abs_le.1 ha).1], by linarith⟩

/-- **Theorem 1.3, comparison with the parity-conditioned multinomial model.** Fix `0 < κ < 1/3` and let
`H ≍ N^κ`. Then `log (ℙ_I(d = d^*) / P₀) = (H + 1) / 4 + o(1)`, and `ℙ_I(d = d^*) > 0`. -/
theorem theorem_1_3_log (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          0 < degreeProb N (PalomarStsV4.level N H) δ ∧
            |Real.log (degreeProb N (PalomarStsV4.level N H) δ / pinP₀ N (N * H - 2 * H.choose 2) δ) -
              ((H : ℝ) + 1) / 4| ≤ ε := by
  intro ε hε
  set η := min (ε / 8) (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hA₁' : 0 < A₁ / 2 := by positivity
  obtain ⟨c₀, -, hnorm⟩ := normalized h0 h1 hA₁' hA₂
  set c := max c₀ 6 with hc
  obtain ⟨N₁, a1⟩ := hnorm c (le_max_left _ _) η hη0
  obtain ⟨N₂, a2⟩ := lemma_4_10 h0 h1 hA₁' hA₂ (le_max_right c₀ 6) η hη0
  obtain ⟨N₃, a3⟩ := Zs_H h0 h1 hA₁ hA₂ η hη0
  obtain ⟨N₄, a4⟩ := facts h0 h1 hA₁ hA₂ (ζ := η / 10) (by positivity)
  obtain ⟨N₅, a5⟩ := large h0 h1 hA₁' hA₂ 9 1
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun N hN H hlo hhi δ hδ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3, g4, g5⟩ := hN
  obtain ⟨hN1, hH10, hH3, hH3', -, -⟩ := a4 N g4 H hlo hhi
  have hN0 : (0 : ℝ) < N := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hH30 : 0 ≤ (H : ℝ) ^ 3 := by positivity
  obtain ⟨hN2, hD, h6, hh, hsum, hpar, hfac, hV⟩ := pinned hδ (by linarith) hH10
  set l := PalomarStsV4.level N H with hl
  set D := N * H - 2 * H.choose 2 with hDd
  have hmod : H % 2 = (N - 1) % 2 := hδ.2.2.1
  have hH23 : (H : ℝ) ^ 2 * 10 ≤ (H : ℝ) ^ 3 := by nlinarith [sq_nonneg (H : ℝ)]
  set x := (H : ℝ) * (H - 1) / N with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hH0.le (by linarith)) hN0.le
  have hx1 : x ≤ (H : ℝ) ^ 2 / N := by rw [hx]; gcongr; nlinarith
  have hx2 : (H : ℝ) ^ 2 / N ≤ η / 100 := by rw [div_le_iff₀ hN0]; linarith
  have hx3 : x ≤ 1 := by linarith
  have hhlo : A₁ / 2 * (N : ℝ) ^ κ ≤ Typical.h N l := by rw [hh]; linarith
  have hhhi : Typical.h N l ≤ A₂ * (N : ℝ) ^ κ := by rw [hh]; linarith
  -- the list is in the window
  have hmem : δ ∈ lists N l c := by
    refine mem_lists.2 ⟨⟨by rw [hsum, hD], hpar⟩, fun i => ?_⟩
    obtain ⟨k1, k2, -⟩ := a5 N g5 _ hhlo hhhi
    have hc6 : 6 ≤ c := le_max_right _ _
    have e1 : 3 ≤ √(Typical.h N l * Real.log N) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [pow_one] at k2
      nlinarith
    have e2 : |(δ i : ℝ) - Typical.h N l| ≤ 3 := by
      have hsub : ((H - 2 : ℕ) : ℝ) = H - 2 := by rw [Nat.cast_sub hδ.1]; norm_num
      rw [hh]
      rcases hδ.2.2.2.1 i with h | h
      · rw [h, hsub, abs_le]; constructor <;> linarith
      · rw [h, abs_le]; constructor <;> linarith
    nlinarith
  obtain ⟨hP, b1⟩ := a1 N g1 l hhlo hhhi δ hmem
  obtain ⟨hZ, b2⟩ := a2 N g2 l hhlo hhhi
  rw [hD, ← hmod] at hZ b2
  have b3 := a3 N g3 H hlo hhi hmod
  refine ⟨hP, ?_⟩
  -- the list has a small `𝖴`
  have hUδ : 0 ≤ U δ ∧ U δ ≤ η := by
    have hm := (mean_of_lists hN2 h6 hmem).2
    have e1 : degVar δ ≤ 3 * (H : ℝ) ^ 2 := by unfold degVar; rw [hm, hh]; exact hV
    have e2 : 0 ≤ degVar δ := sum_nonneg fun _ _ => sq_nonneg _
    have e3 : (H : ℝ) / 2 ≤ Typical.h N l := by rw [hh]; linarith
    have e30 : 0 < Typical.h N l := by linarith
    rw [U, hm]
    refine ⟨by positivity, ?_⟩
    have e4 : degVar δ / (4 * N) ≤ (H : ℝ) ^ 2 / N := by
      rw [div_le_div_iff₀ (by positivity) hN0]; nlinarith
    have e5 : degVar δ ^ 2 / (4 * N ^ 2 * Typical.h N l ^ 2) ≤ 9 * ((H : ℝ) ^ 2 / N) := by
      have e6 : degVar δ ^ 2 ≤ (3 * (H : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ e2 e1 2
      have e7 : ((H : ℝ) / 2) ^ 2 ≤ Typical.h N l ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
      calc _ ≤ (3 * (H : ℝ) ^ 2) ^ 2 / (4 * N ^ 2 * ((H : ℝ) / 2) ^ 2) := by gcongr
        _ = 9 * ((H : ℝ) ^ 2 / N) * (1 / N) := by field_simp; ring
        _ ≤ 9 * ((H : ℝ) ^ 2 / N) * 1 := by
            gcongr; rw [div_le_one hN0]; exact hN1
        _ = _ := mul_one _
    linarith
  set T := ∑ d ∈ lists N l c, Real.exp (-U d) * wt d with hT
  have hTU : ∑ d ∈ lists N l c, Ups d = T := sum_congr rfl fun d _ => rfl
  rw [hTU] at b1
  set P := degreeProb N l δ with hPd
  set A := Real.exp (-(Typical.h N l + 1) / 4) with hA
  have hA0 : 0 < A := Real.exp_pos _
  obtain ⟨p1, q1⟩ := log_near hη1 b1
  obtain ⟨p2, q2⟩ := log_near hη1 b2
  obtain ⟨p3, q3⟩ := log_near hη1 b3
  set α₁ := P * (T / Ups δ) with hα₁
  set α₂ := T / Zs N D (H % 2) / A with hα₂
  set α₃ := Zs N D (H % 2) / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) with hα₃
  have hUps := Ups_pos δ
  have hT0 : 0 < T := by
    have e1 : T = α₂ * A * Zs N D (H % 2) := by rw [hα₂]; field_simp
    rw [e1]; positivity
  have hF : (0 : ℝ) < D ! := by positivity
  have hprod : (0 : ℝ) < ∏ i, ((δ i)! : ℝ) := prod_pos fun i _ => by positivity
  have key : P / pinP₀ N D δ = α₁ / (α₂ * α₃) * (Real.exp (-U δ) / A) := by
    have e1 : Ups δ = Real.exp (-U δ) * (∏ i, ((δ i)! : ℝ))⁻¹ := by rw [Ups, prod_inv_distrib]
    have e2 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    have e3 : P = α₁ * Ups δ / T := by rw [hα₁]; field_simp
    have e4 : T = α₂ * A * Zs N D (H % 2) := by rw [hα₂]; field_simp
    have e5 : Zs N D (H % 2) = α₃ * (2 * (N : ℝ) ^ D / (2 ^ N * D !)) := by rw [hα₃]; field_simp
    rw [e3, e4, e5, e1, pinP₀, e2]
    have := p2.ne'
    have := p3.ne'
    field_simp
  rw [key, Real.log_mul (by positivity) (by positivity), Real.log_div p1.ne' (by positivity),
    Real.log_mul p2.ne' p3.ne', Real.log_div (Real.exp_pos _).ne' hA0.ne', Real.log_exp, hA, Real.log_exp, hh]
  have r1 := abs_le.1 q1
  have r2 := abs_le.1 q2
  have r3 := abs_le.1 q3
  rw [abs_le]
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, hUδ.1, hUδ.2]

/-- **Theorem 1.3.** Fix `0 < κ < 1/3` and let `H ≍ N^κ`. Then
`ℙ_I(d = d^*) = (1 + o(1)) √(2πNH) / 2 · (2 e^{-H} H^H / H!)^N (1 - 1/H)^m e^{(H + 1) / 4}`. -/
theorem theorem_1_3 (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, IsPinnedList N H δ →
          |degreeProb N (PalomarStsV4.level N H) δ / pinFormula N H - 1| ≤ ε := by
  intro ε hε
  set η := min (ε / 5) 1 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε / 5 := min_le_left _ _
  obtain ⟨N₁, a1⟩ := theorem_1_3_log h0 h1 hA₁ hA₂ η hη0
  obtain ⟨N₂, a2⟩ := stir h0 h1 hA₁ hA₂ η hη0
  obtain ⟨N₃, a3⟩ := facts h0 h1 hA₁ hA₂ (ζ := 1) one_pos
  refine ⟨max N₁ (max N₂ N₃), fun N hN H hlo hhi δ hδ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := hN
  obtain ⟨hP, b1⟩ := a1 N g1 H hlo hhi δ hδ
  have b2 := a2 N g2 H hlo hhi
  obtain ⟨hN1, hH10, hH3, -, -, -⟩ := a3 N g3 H hlo hhi
  have hN0 : (0 : ℝ) < N := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hH1 : (0 : ℝ) < H - 1 := by linarith
  obtain ⟨-, -, -, -, -, -, hfac, -⟩ := pinned hδ (by linarith) hH10
  have hDm : N * H = (N * H - 2 * H.choose 2) + 2 * H.choose 2 :=
    (Nat.sub_add_cancel (cast_D (by have := hδ.1; omega) hδ.2.1.le).2).symm
  set D := N * H - 2 * H.choose 2 with hD
  set m := H.choose 2 with hm
  set P := degreeProb N (PalomarStsV4.level N H) δ with hPd
  have hprod : (0 : ℝ) < ∏ i, ((δ i)! : ℝ) := prod_pos fun i _ => by positivity
  have hF : (0 : ℝ) < D ! := by positivity
  have hP₀ : 0 < pinP₀ N D δ := by unfold PalomarStsV4.pinP₀; positivity
  set E := Real.exp (((H : ℝ) + 1) / 4) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hπ := Real.pi_pos
  set R := √(2 * Real.pi * N * H) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  set s := (D ! : ℝ) / ((N : ℝ) ^ D * (R * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D)) with hs
  -- the closed form in terms of `P₀`
  have hpin : pinP₀ N D δ * E = s * pinFormula N H := by
    have e1 : (1 - 1 / (H : ℝ)) ^ m = ((H : ℝ) * (H - 1)) ^ m / (H : ℝ) ^ (2 * m) := by
      rw [pow_mul, ← div_pow]; congr 1; field_simp
    have e2 : (2 * Real.exp (-(H : ℝ)) * (H : ℝ) ^ H / (H ! : ℝ)) ^ N =
        2 ^ N * Real.exp (-(N * H : ℝ)) * ((H : ℝ) ^ D * (H : ℝ) ^ (2 * m)) / (H ! : ℝ) ^ N := by
      rw [div_pow, mul_pow, mul_pow, ← pow_add, ← hDm, ← pow_mul, mul_comm H N, ← Real.exp_natCast_mul]
      congr 3; ring_nf
    have e3 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      have : 1 ≤ N := by have := hδ.2.1; omega
      rw [← pow_succ']; congr 1; omega
    have e4 : (0 : ℝ) < ((H : ℝ) * (H - 1)) ^ m := by positivity
    rw [pinP₀, pinFormula, ← hm, e1, e2, e3, ← hfac, hs, ← hR, ← hE]
    field_simp
  have hs1 : 0 < s := by positivity
  have hpin0 : 0 < pinFormula N H := by
    have : 0 < s * pinFormula N H := by rw [← hpin]; positivity
    exact pos_of_mul_pos_right this hs1.le
  -- the quotient
  set z := Real.log (P / pinP₀ N D δ) - ((H : ℝ) + 1) / 4 with hz
  have hPz : P / pinP₀ N D δ = E * Real.exp z := by
    rw [hE, ← Real.exp_add, hz, add_sub_cancel, Real.exp_log (by positivity)]
  have hfin : P / pinFormula N H = s * Real.exp z := by
    rw [div_eq_iff hpin0.ne']
    rw [div_eq_iff hP₀.ne'] at hPz
    calc P = E * Real.exp z * pinP₀ N D δ := hPz
      _ = (pinP₀ N D δ * E) * Real.exp z := by ring
      _ = _ := by rw [hpin]; ring
  rw [hfin]
  have hexp := Real.abs_exp_sub_one_le (b1.trans hη1)
  have hE3 : Real.exp z ≤ 3 := by linarith [(abs_le.1 hexp).2, b1]
  have e : s * Real.exp z - 1 = (s - 1) * Real.exp z + (Real.exp z - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos z)]
  have := mul_le_mul b2 hE3 (Real.exp_pos z).le hη0.le
  linarith

/-! The statements of `PalomarChallenge` close by forwarding. -/

example {κ A₁ A₂ : ℝ} (h0 : 0 < κ) (h1 : κ < 1 / 3) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ,
      A₁ * (N : ℝ) ^ κ ≤ H → (H : ℝ) ≤ A₂ * (N : ℝ) ^ κ →
        ∀ δ : Fin N → ℕ, PalomarStsV4.IsPinnedList N H δ →
          |PalomarStsV4.degreeProb N (PalomarStsV4.level N H) δ / PalomarStsV4.pinFormula N H - 1| ≤ ε :=
  theorem_1_3 h0 h1 hA₁ hA₂

end Final

end StsV4.Pinning.Theorem13

end
