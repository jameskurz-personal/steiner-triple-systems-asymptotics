module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-!
# Spectral gap from a square estimate, and iterated Poincaré inequalities

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The abstract part of Proposition 5.8 and Corollary 5.9 of *The Asymptotic Number of Steiner Triple
Systems* (v5.0, Concept DOI 10.5281/zenodo.25651760). A chain on a finite set `X` is given by symmetric
nonnegative rates `w`; it is reversible with respect to the uniform law.

* `gap_from_square`: if `λ 𝓔(ψ) ≤ ‖L ψ‖²` for all `ψ` and the chain is irreducible, then
  `λ Var ψ ≤ 𝓔(ψ)` for all `ψ`. No eigenvalues are used: a function of mean zero is `L g`, and
  `0 ≤ 𝓔(ψ - λ g)`.
* `moment_iterate`: the pattern of Corollary 5.9, the Poincaré inequality applied to
  `ψ, ψ², ψ⁴, …` for a function with small relative gradient.
* `central_moment_le`: `𝔼 (ψ - 𝔼 ψ)^(2^(m+1)) ≤ (4^(m+1) Γ / λ)^(2^m)` if
  `∑_y w(x,y) (ψ(x) - ψ(y))² ≤ Γ` for all `x`.
-/

@[expose] public section

namespace StsV4.Gap

open Finset

variable {X : Type*} [Fintype X]

/-- The generator `L ψ (x) = ∑_y w(x,y) (ψ(x) - ψ(y))`. -/
def gen (w : X → X → ℝ) (ψ : X → ℝ) (x : X) : ℝ := ∑ y, w x y * (ψ x - ψ y)

/-- The Dirichlet form `𝓔(ψ) = ½ ∑_{x,y} w(x,y) (ψ(x) - ψ(y))²` for the counting measure. -/
noncomputable def energy (w : X → X → ℝ) (ψ : X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * (ψ x - ψ y) ^ 2 / 2

/-- The mean for the uniform law. -/
noncomputable def mean (ψ : X → ℝ) : ℝ := (∑ x, ψ x) / Fintype.card X

/-- The variance for the uniform law. -/
noncomputable def variance (ψ : X → ℝ) : ℝ := mean fun x => (ψ x - mean ψ) ^ 2

/-- The Dirichlet form for the uniform law. -/
noncomputable def dirichlet (w : X → X → ℝ) (ψ : X → ℝ) : ℝ := energy w ψ / Fintype.card X

/-- Symmetric nonnegative rates. -/
def IsRates (w : X → X → ℝ) : Prop := ∀ x y, 0 ≤ w x y ∧ w x y = w y x

/-- Any two states are connected by transitions of positive rate. -/
def Irreducible (w : X → X → ℝ) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y

/-- The Poincaré inequality with constant `lam`, for the uniform law. -/
def HasGap (w : X → X → ℝ) (lam : ℝ) : Prop :=
  ∀ ψ : X → ℝ, lam * variance ψ ≤ dirichlet w ψ

/-! ### Reversibility -/

lemma IsRates.sum_swap {w : X → X → ℝ} (hw : IsRates w) (f : X → X → ℝ) :
    ∑ x, ∑ y, w x y * f x y = ∑ x, ∑ y, w x y * f y x := by
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [(hw y x).2]

/-- `⟨φ, L ψ⟩ = ½ ∑ w (φ(x) - φ(y)) (ψ(x) - ψ(y))`. -/
lemma IsRates.inner_gen {w : X → X → ℝ} (hw : IsRates w) (φ ψ : X → ℝ) :
    ∑ x, φ x * gen w ψ x = ∑ x, ∑ y, w x y * ((φ x - φ y) * (ψ x - ψ y)) / 2 := by
  have h1 : ∑ x, φ x * gen w ψ x = ∑ x, ∑ y, w x y * (φ x * (ψ x - ψ y)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [gen, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h2 := hw.sum_swap fun x y => φ x * (ψ x - ψ y)
  have h3 : ∑ x, ∑ y, w x y * ((φ x - φ y) * (ψ x - ψ y)) / 2 =
      (∑ x, ∑ y, w x y * (φ x * (ψ x - ψ y)) + ∑ x, ∑ y, w x y * (φ y * (ψ y - ψ x))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun y _ => by ring
  rw [h3, ← h2, h1]; ring

lemma IsRates.energy_eq {w : X → X → ℝ} (hw : IsRates w) (ψ : X → ℝ) :
    energy w ψ = ∑ x, ψ x * gen w ψ x := by
  rw [hw.inner_gen, energy]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma IsRates.inner_comm {w : X → X → ℝ} (hw : IsRates w) (φ ψ : X → ℝ) :
    ∑ x, φ x * gen w ψ x = ∑ x, ψ x * gen w φ x := by
  rw [hw.inner_gen, hw.inner_gen]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma IsRates.energy_nonneg {w : X → X → ℝ} (hw : IsRates w) (ψ : X → ℝ) : 0 ≤ energy w ψ :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by have := (hw x y).1; positivity

lemma IsRates.sum_gen {w : X → X → ℝ} (hw : IsRates w) (ψ : X → ℝ) : ∑ x, gen w ψ x = 0 := by
  have := hw.inner_gen (fun _ => 1) ψ
  simpa using this

/-- The generator as a linear map. -/
def genₗ (w : X → X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := gen w
  map_add' φ ψ := by
    funext x
    simp only [gen, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  map_smul' c ψ := by
    funext x
    simp only [gen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun y _ => by ring

/-- A function of energy zero is constant on an irreducible chain. -/
lemma eq_of_energy_eq_zero {w : X → X → ℝ} (hw : IsRates w) (hirr : Irreducible w) {ψ : X → ℝ}
    (h : energy w ψ = 0) (x y : X) : ψ x = ψ y := by
  have hnn : ∀ x y, 0 ≤ w x y * (ψ x - ψ y) ^ 2 / 2 := fun x y => by
    have := (hw x y).1; positivity
  have h1 : ∀ x y, w x y * (ψ x - ψ y) ^ 2 / 2 = 0 := fun x y =>
    (sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).1
      ((sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hnn x y).1 h x (mem_univ x))
      y (mem_univ y)
  induction hirr x y with
  | refl => rfl
  | tail _ hab ih =>
    rename_i a b _
    rw [ih]
    have h2 := h1 a b
    have h3 : (ψ a - ψ b) ^ 2 = 0 := by
      rcases mul_eq_zero.1 (by linarith : w a b * (ψ a - ψ b) ^ 2 = 0) with h4 | h4
      · exact absurd h4 hab.ne'
      · exact h4
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-- On an irreducible chain every function with sum zero is in the range of the generator. -/
lemma exists_gen_eq [Nonempty X] {w : X → X → ℝ} (hw : IsRates w) (hirr : Irreducible w)
    {ψ : X → ℝ} (h0 : ∑ x, ψ x = 0) : ∃ g : X → ℝ, gen w g = ψ := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let S : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun g _ => ∑ y, g y
      map_add' := fun f g => by funext x; simp [sum_add_distrib]
      map_smul' := fun c g => by funext x; simp [mul_sum] }
  let T : (X → ℝ) →ₗ[ℝ] (X → ℝ) := genₗ w + S
  have hT : ∀ g x, T g x = gen w g x + ∑ y, g y := fun g x => rfl
  have hsum : ∀ g, ∑ x, T g x = Fintype.card X * ∑ y, g y := by
    intro g
    simp only [hT, sum_add_distrib, hw.sum_gen g, sum_const, card_univ, nsmul_eq_mul, zero_add]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h1 : ∑ y, g y = 0 := by
      have h2 := hsum g
      rw [hg] at h2
      simp only [Pi.zero_apply, sum_const_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hc
    have h3 : gen w g = 0 := by
      funext x
      have h4 := hT g x
      rw [hg, h1, add_zero] at h4
      exact h4.symm
    have h5 : energy w g = 0 := by rw [hw.energy_eq, h3]; simp
    funext x
    have h6 : ∑ y, g y = Fintype.card X * g x := by
      rw [sum_congr rfl fun y _ => eq_of_energy_eq_zero hw hirr h5 y x]
      simp
    rw [h1] at h6
    exact (mul_eq_zero.1 h6.symm).resolve_left hc
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective (f := T)).1 hinj ψ
  have h1 : ∑ y, g y = 0 := by
    have h2 := hsum g
    rw [hg, h0] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hc
  refine ⟨g, ?_⟩
  funext x
  rw [← hg, hT, h1, add_zero]

/-! ### The gap -/

lemma energy_sub_const (w : X → X → ℝ) (ψ : X → ℝ) (c : ℝ) :
    energy w (fun x => ψ x - c) = energy w ψ :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma gen_sub_smul (w : X → X → ℝ) (ψ g : X → ℝ) (t : ℝ) (x : X) :
    gen w (fun x => ψ x - t * g x) x = gen w ψ x - t * gen w g x := by
  simp only [gen, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- **Spectral gap from the square estimate** (counting measure). -/
theorem gap_from_square [Nonempty X] (w : X → X → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hw : IsRates w) (hirr : Irreducible w)
    (hsq : ∀ ψ : X → ℝ, lam * energy w ψ ≤ ∑ x, gen w ψ x ^ 2) (ψ : X → ℝ) :
    lam * ∑ x, (ψ x - mean ψ) ^ 2 ≤ energy w ψ := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set φ : X → ℝ := fun x => ψ x - mean ψ with hφ
  have h0 : ∑ x, φ x = 0 := by
    simp only [hφ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean]
    field_simp; ring
  obtain ⟨g, hg⟩ := exists_gen_eq hw hirr h0
  have h1 : 0 ≤ energy w (fun x => φ x - lam * g x) := hw.energy_nonneg _
  have h2 : energy w (fun x => φ x - lam * g x) =
      energy w φ - 2 * lam * ∑ x, φ x ^ 2 + lam ^ 2 * energy w g := by
    have e1 : ∑ x, g x * gen w φ x = ∑ x, φ x ^ 2 := by
      rw [hw.inner_comm, hg]
      exact sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, φ x * gen w g x = ∑ x, φ x ^ 2 := by
      rw [hg]
      exact sum_congr rfl fun x _ => by ring
    rw [hw.energy_eq, hw.energy_eq φ, hw.energy_eq g]
    have e3 : ∀ x ∈ (univ : Finset X), (φ x - lam * g x) * gen w (fun x => φ x - lam * g x) x =
        φ x * gen w φ x - lam * (φ x * gen w g x) - lam * (g x * gen w φ x) +
          lam ^ 2 * (g x * gen w g x) := by
      intro x _
      rw [gen_sub_smul]; ring
    rw [sum_congr rfl e3, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, e1, e2]
    ring
  have h3 := hsq g
  rw [hg] at h3
  have h4 : energy w φ = energy w ψ := energy_sub_const w ψ _
  have h5 : lam * (lam * energy w g) ≤ lam * ∑ x, φ x ^ 2 := mul_le_mul_of_nonneg_left h3 hlam.le
  change lam * ∑ x, φ x ^ 2 ≤ energy w ψ
  rw [h2, h4] at h1
  nlinarith

/-- **Spectral gap from the square estimate** (uniform law): `λ Var ψ ≤ 𝓔(ψ)`. -/
theorem hasGap_of_square [Nonempty X] {w : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hw : IsRates w) (hirr : Irreducible w)
    (hsq : ∀ ψ : X → ℝ, lam * dirichlet w ψ ≤ mean fun x => gen w ψ x ^ 2) : HasGap w lam := by
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hsq' : ∀ ψ : X → ℝ, lam * energy w ψ ≤ ∑ x, gen w ψ x ^ 2 := by
    intro ψ
    have h := hsq ψ
    rw [dirichlet, mean, ← mul_div_assoc] at h
    exact (div_le_div_iff_of_pos_right hc).1 h
  intro ψ
  have h := gap_from_square w lam hlam hw hirr hsq' ψ
  rw [variance, dirichlet, mean, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hc).2 h

/-- The interface form of the blueprint, with all definitions unfolded. -/
theorem gapFromSquare (X : Type*) [Fintype X] [Nonempty X] (w : X → X → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hw : ∀ x y, 0 ≤ w x y ∧ w x y = w y x)
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (hsq : ∀ ψ : X → ℝ, lam * (∑ x, ∑ y, w x y * (ψ x - ψ y) ^ 2 / 2) ≤
      ∑ x, (∑ y, w x y * (ψ x - ψ y)) ^ 2) (ψ : X → ℝ) :
    lam * ∑ x, (ψ x - (∑ y, ψ y) / Fintype.card X) ^ 2 ≤
      ∑ x, ∑ y, w x y * (ψ x - ψ y) ^ 2 / 2 :=
  gap_from_square w lam hlam hw hirr hsq ψ

/-! ### Moments -/

lemma mean_mono {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : mean φ ≤ mean ψ :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma mean_nonneg {φ : X → ℝ} (h : ∀ x, 0 ≤ φ x) : 0 ≤ mean φ :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma mean_const_mul (c : ℝ) (φ : X → ℝ) : mean (fun x => c * φ x) = c * mean φ := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

lemma mean_add (φ ψ : X → ℝ) : mean (fun x => φ x + ψ x) = mean φ + mean ψ := by
  rw [mean, mean, mean, sum_add_distrib, add_div]

lemma mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma mean_sub_mean [Nonempty X] (ψ : X → ℝ) : mean (fun x => ψ x - mean ψ) = 0 := by
  have h := mean_add ψ (fun _ => -mean ψ)
  rw [mean_const] at h
  simpa [sub_eq_add_neg] using h

lemma variance_eq [Nonempty X] (ψ : X → ℝ) :
    variance ψ = mean (fun x => ψ x ^ 2) - mean ψ ^ 2 := by
  have h1 : (fun x => (ψ x - mean ψ) ^ 2) =
      fun x => (ψ x ^ 2 + (-2 * mean ψ) * ψ x) + mean ψ ^ 2 := by
    funext x; ring
  rw [variance, h1, mean_add, mean_add, mean_const_mul, mean_const]
  ring

/-- `(𝔼 ψ)² ≤ 𝔼 ψ²`. -/
lemma sq_mean_le [Nonempty X] (ψ : X → ℝ) : mean ψ ^ 2 ≤ mean fun x => ψ x ^ 2 := by
  have h := variance_eq ψ
  have h1 : 0 ≤ variance ψ := mean_nonneg fun x => sq_nonneg _
  linarith

/-- The lower bound of Corollary 5.9 (Jensen's inequality along `ψ, ψ², ψ⁴, …`). -/
theorem pow_mean_le [Nonempty X] {ψ : X → ℝ} (h0 : ∀ x, 0 ≤ ψ x) (m : ℕ) :
    mean ψ ^ 2 ^ m ≤ mean fun x => ψ x ^ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := sq_mean_le fun x => ψ x ^ 2 ^ m
    simp only [← pow_mul, ← pow_succ] at h1
    refine le_trans ?_ h1
    rw [pow_succ, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (mean_nonneg h0) _) ih 2

/-- The relative gradient of the powers `ψ^(2^m)` grows at most by the factor `2^m`. -/
lemma rel_gradient_pow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ θ * (a + b)) (m : ℕ) :
    |a ^ 2 ^ m - b ^ 2 ^ m| ≤ 2 ^ m * θ * (a ^ 2 ^ m + b ^ 2 ^ m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    set u := a ^ 2 ^ m with hu
    set v := b ^ 2 ^ m with hv
    have hu0 : 0 ≤ u := pow_nonneg ha _
    have hv0 : 0 ≤ v := pow_nonneg hb _
    have e1 : a ^ 2 ^ (m + 1) = u ^ 2 := by rw [hu, ← pow_mul, pow_succ]
    have e2 : b ^ 2 ^ (m + 1) = v ^ 2 := by rw [hv, ← pow_mul, pow_succ]
    rw [e1, e2, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hu0 hv0), pow_succ]
    rcases eq_or_lt_of_le (add_nonneg hu0 hv0) with h0 | h0
    · have hu1 : u = 0 := by linarith
      have hv1 : v = 0 := by linarith
      rw [hu1, hv1]; simp
    · have h1 : 0 ≤ 2 ^ m * θ := by
        by_contra hneg
        push Not at hneg
        have := abs_nonneg (u - v)
        nlinarith
      calc (u + v) * |u - v| ≤ (u + v) * (2 ^ m * θ * (u + v)) :=
            mul_le_mul_of_nonneg_left ih h0.le
        _ = 2 ^ m * θ * (u + v) ^ 2 := by ring
        _ ≤ 2 ^ m * θ * (2 * (u ^ 2 + v ^ 2)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - v)]) h1
        _ = _ := by ring

/-- The energy of a function with relative gradient `θ`, if the exit rates are at most `R`. -/
lemma energy_le_of_rel_gradient {w : X → X → ℝ} (hw : IsRates w) {R θ : ℝ}
    (hR : ∀ x, ∑ y, w x y ≤ R) {φ : X → ℝ}
    (h : ∀ x y, 0 < w x y → |φ x - φ y| ≤ θ * (φ x + φ y)) :
    energy w φ ≤ 2 * θ ^ 2 * R * ∑ x, φ x ^ 2 := by
  have h1 : ∀ x y, w x y * (φ x - φ y) ^ 2 / 2 ≤ w x y * (θ ^ 2 * φ x ^ 2) +
      w x y * (θ ^ 2 * φ y ^ 2) := by
    intro x y
    rcases eq_or_lt_of_le (hw x y).1 with h0 | h0
    · simp [← h0]
    · have h2 : (φ x - φ y) ^ 2 ≤ (θ * (φ x + φ y)) ^ 2 := by
        rw [← sq_abs (φ x - φ y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h x y h0) 2
      have h3 : (θ * (φ x + φ y)) ^ 2 ≤ 2 * (θ ^ 2 * φ x ^ 2 + θ ^ 2 * φ y ^ 2) := by
        nlinarith [sq_nonneg (θ * (φ x - φ y))]
      nlinarith
  calc energy w φ ≤ ∑ x, ∑ y, (w x y * (θ ^ 2 * φ x ^ 2) + w x y * (θ ^ 2 * φ y ^ 2)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = 2 * ∑ x, ∑ y, w x y * (θ ^ 2 * φ x ^ 2) := by
        simp only [sum_add_distrib]
        rw [hw.sum_swap fun x y => θ ^ 2 * φ y ^ 2]
        ring
    _ = 2 * ∑ x, (∑ y, w x y) * (θ ^ 2 * φ x ^ 2) := by simp only [sum_mul]
    _ ≤ 2 * ∑ x, R * (θ ^ 2 * φ x ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) two_pos.le
        exact mul_le_mul_of_nonneg_right (hR x) (by positivity)
    _ = _ := by simp only [mul_sum]; exact sum_congr rfl fun x _ => by ring

/-- **Iterated Poincaré inequality** (the pattern of Corollary 5.9). Suppose that the chain has the
gap `λ`, exit rates at most `R`, and that `|ψ(x) - ψ(y)| ≤ θ (ψ(x) + ψ(y))` along transitions. Put
`q = 2 θ² R / λ`. If `4^m q ≤ 1`, then `𝔼 ψ^(2^m) ≤ exp(4^m q) (𝔼 ψ)^(2^m)`. -/
theorem moment_iterate [Nonempty X] {w : X → X → ℝ} {lam R θ : ℝ} (hlam : 0 < lam)
    (hw : IsRates w) (hgap : HasGap w lam) (hR0 : 0 ≤ R) (hR : ∀ x, ∑ y, w x y ≤ R)
    {ψ : X → ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (hψ : ∀ x y, 0 < w x y → |ψ x - ψ y| ≤ θ * (ψ x + ψ y)) (m : ℕ)
    (hq : 4 ^ m * (2 * θ ^ 2 * R / lam) ≤ 1) :
    mean (fun x => ψ x ^ 2 ^ m) ≤
      Real.exp (4 ^ m * (2 * θ ^ 2 * R / lam)) * mean ψ ^ 2 ^ m := by
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  set q := 2 * θ ^ 2 * R / lam with hqdef
  have hq0 : 0 ≤ q := by positivity
  induction m with
  | zero =>
    have h1 : 1 ≤ Real.exp q := Real.one_le_exp hq0
    have h2 := mean_nonneg h0
    simp only [pow_zero, one_mul, pow_one]
    nlinarith
  | succ m ih =>
    set u := (4 : ℝ) ^ m * q with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : 4 * u ≤ 1 := by rw [hu]; rw [pow_succ] at hq; linarith
    have ih' := ih (by linarith)
    set φ : X → ℝ := fun x => ψ x ^ 2 ^ m with hφ
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => pow_nonneg (h0 x) _
    have hE : energy w φ ≤ 2 * (2 ^ m * θ) ^ 2 * R * ∑ x, φ x ^ 2 :=
      energy_le_of_rel_gradient hw hR fun x y hxy =>
        rel_gradient_pow (h0 x) (h0 y) (hψ x y hxy) m
    have h1 : variance φ ≤ u * mean fun x => φ x ^ 2 := by
      have h2 := hgap φ
      have h3 : dirichlet w φ ≤ lam * (u * mean fun x => φ x ^ 2) := by
        rw [dirichlet, div_le_iff₀ hc]
        refine hE.trans (le_of_eq ?_)
        have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hu, hqdef, h4, mean]
        field_simp
      exact le_of_mul_le_mul_left (h2.trans h3) hlam
    rw [variance_eq] at h1
    have h5 : (fun x => ψ x ^ 2 ^ (m + 1)) = fun x => φ x ^ 2 := by
      funext x
      change ψ x ^ 2 ^ (m + 1) = (ψ x ^ 2 ^ m) ^ 2
      rw [← pow_mul, ← pow_succ]
    rw [h5]
    set B := mean fun x => φ x ^ 2 with hB
    have hB0 : 0 ≤ B := mean_nonneg fun x => sq_nonneg _
    have h6 : (1 - u) * B ≤ mean φ ^ 2 := by linarith
    have h7 : 1 ≤ Real.exp (2 * u) * (1 - u) := by
      have := Real.add_one_le_exp (2 * u)
      nlinarith
    have h8 : B ≤ Real.exp (2 * u) * mean φ ^ 2 := by
      calc B ≤ Real.exp (2 * u) * (1 - u) * B := le_mul_of_one_le_left hB0 h7
        _ = Real.exp (2 * u) * ((1 - u) * B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    have h9 : mean φ ^ 2 ≤ (Real.exp u * mean ψ ^ 2 ^ m) ^ 2 :=
      pow_le_pow_left₀ (mean_nonneg hφ0) ih' 2
    calc B ≤ Real.exp (2 * u) * (Real.exp u * mean ψ ^ 2 ^ m) ^ 2 :=
          h8.trans (mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le)
      _ = _ := by
        rw [mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add, ← pow_mul, ← pow_succ]
        congr 2
        rw [hu, pow_succ]; push_cast; ring

/-- Corollary 5.9 with a linear error: `𝔼 ψ^(2^m) ≤ (1 + 2 · 4^m q) (𝔼 ψ)^(2^m)`. -/
theorem moment_iterate_linear [Nonempty X] {w : X → X → ℝ} {lam R θ : ℝ} (hlam : 0 < lam)
    (hw : IsRates w) (hgap : HasGap w lam) (hR0 : 0 ≤ R) (hR : ∀ x, ∑ y, w x y ≤ R)
    {ψ : X → ℝ} (h0 : ∀ x, 0 ≤ ψ x)
    (hψ : ∀ x y, 0 < w x y → |ψ x - ψ y| ≤ θ * (ψ x + ψ y)) (m : ℕ)
    (hq : 4 ^ m * (2 * θ ^ 2 * R / lam) ≤ 1) :
    mean (fun x => ψ x ^ 2 ^ m) ≤
      (1 + 2 * (4 ^ m * (2 * θ ^ 2 * R / lam))) * mean ψ ^ 2 ^ m := by
  refine (moment_iterate hlam hw hgap hR0 hR h0 hψ m hq).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mean_nonneg h0) _)
  set u := (4 : ℝ) ^ m * (2 * θ ^ 2 * R / lam)
  have hu0 : 0 ≤ u := by positivity
  have h := Real.abs_exp_sub_one_le (x := u) (by rwa [abs_of_nonneg hu0])
  rw [abs_of_nonneg hu0] at h
  linarith [le_abs_self (Real.exp u - 1)]

/-! ### Central moments under a uniform gradient bound -/

/-- `(a^s - b^s)² ≤ s² (a - b)² (a^(2s-2) + b^(2s-2))` for `s = 2^m`. -/
lemma sq_pow_sub_le (a b : ℝ) (m : ℕ) :
    (a ^ 2 ^ m - b ^ 2 ^ m) ^ 2 ≤
      4 ^ m * (a - b) ^ 2 * ((a ^ 2) ^ (2 ^ m - 1) + (b ^ 2) ^ (2 ^ m - 1)) := by
  induction m with
  | zero => simp only [pow_zero, pow_one, one_mul, Nat.sub_self]; nlinarith [sq_nonneg (a - b)]
  | succ m ih =>
    obtain ⟨s, hs⟩ : ∃ s, 2 ^ m = s + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
    have hs2 : 2 ^ (m + 1) = 2 * s + 2 := by rw [pow_succ, hs]; ring
    rw [hs] at ih
    rw [hs2]
    simp only [Nat.add_sub_cancel] at ih
    have e0 : 2 * s + 2 - 1 = 2 * s + 1 := by omega
    rw [e0]
    set x := a ^ 2 with hx
    set y := b ^ 2 with hy
    have hx0 : 0 ≤ x := sq_nonneg a
    have hy0 : 0 ≤ y := sq_nonneg b
    have e1 : (a ^ (2 * s + 2) - b ^ (2 * s + 2)) ^ 2 =
        (a ^ (s + 1) - b ^ (s + 1)) ^ 2 * (a ^ (s + 1) + b ^ (s + 1)) ^ 2 := by ring
    have e2 : (a ^ (s + 1) + b ^ (s + 1)) ^ 2 ≤ 2 * (x ^ (s + 1) + y ^ (s + 1)) := by
      have h1 : x ^ (s + 1) = (a ^ (s + 1)) ^ 2 := by rw [hx, ← pow_mul, ← pow_mul, mul_comm]
      have h2 : y ^ (s + 1) = (b ^ (s + 1)) ^ 2 := by rw [hy, ← pow_mul, ← pow_mul, mul_comm]
      rw [h1, h2]
      nlinarith [sq_nonneg (a ^ (s + 1) - b ^ (s + 1))]
    have e3 : (x ^ s + y ^ s) * (x ^ (s + 1) + y ^ (s + 1)) ≤
        2 * (x ^ (2 * s + 1) + y ^ (2 * s + 1)) := by
      have h1 : 0 ≤ (x ^ s - y ^ s) * (x ^ (s + 1) - y ^ (s + 1)) := by
        rcases le_total x y with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.2 (pow_le_pow_left₀ hx0 h _)) (sub_nonpos.2 (pow_le_pow_left₀ hx0 h _))
        · exact mul_nonneg
            (sub_nonneg.2 (pow_le_pow_left₀ hy0 h _)) (sub_nonneg.2 (pow_le_pow_left₀ hy0 h _))
      have h2 : x ^ (2 * s + 1) = x ^ s * x ^ (s + 1) := by ring
      have h3 : y ^ (2 * s + 1) = y ^ s * y ^ (s + 1) := by ring
      rw [h2, h3]
      nlinarith
    have hK : 0 ≤ (4 : ℝ) ^ m * (a - b) ^ 2 := by positivity
    calc (a ^ (2 * s + 2) - b ^ (2 * s + 2)) ^ 2
        = (a ^ (s + 1) - b ^ (s + 1)) ^ 2 * (a ^ (s + 1) + b ^ (s + 1)) ^ 2 := e1
      _ ≤ (4 ^ m * (a - b) ^ 2 * (x ^ s + y ^ s)) * (2 * (x ^ (s + 1) + y ^ (s + 1))) :=
          mul_le_mul ih e2 (sq_nonneg _) (by positivity)
      _ = 4 ^ m * (a - b) ^ 2 * (2 * ((x ^ s + y ^ s) * (x ^ (s + 1) + y ^ (s + 1)))) := by ring
      _ ≤ 4 ^ m * (a - b) ^ 2 * (2 * (2 * (x ^ (2 * s + 1) + y ^ (2 * s + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by rw [pow_succ]; ring

/-- The energy of `φ^s`, `s = 2^m`, in terms of the uniform bound `Γ` for the squared gradient. -/
lemma energy_pow_le {w : X → X → ℝ} (hw : IsRates w) {Γ : ℝ} {φ : X → ℝ}
    (hΓ : ∀ x, ∑ y, w x y * (φ x - φ y) ^ 2 ≤ Γ) (m : ℕ) :
    energy w (fun x => φ x ^ 2 ^ m) ≤ 4 ^ m * Γ * ∑ x, (φ x ^ 2) ^ (2 ^ m - 1) := by
  set s := 2 ^ m - 1
  set c : ℝ := 4 ^ m / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ x y, w x y * (φ x ^ 2 ^ m - φ y ^ 2 ^ m) ^ 2 / 2 ≤
      w x y * (c * ((φ x - φ y) ^ 2 * (φ x ^ 2) ^ s)) +
        w x y * (c * ((φ x - φ y) ^ 2 * (φ y ^ 2) ^ s)) := by
    intro x y
    have h2 := mul_le_mul_of_nonneg_left (sq_pow_sub_le (φ x) (φ y) m) (hw x y).1
    calc _ ≤ w x y * (4 ^ m * (φ x - φ y) ^ 2 * ((φ x ^ 2) ^ s + (φ y ^ 2) ^ s)) / 2 := by
          linarith
      _ = _ := by rw [hc]; ring
  calc energy w (fun x => φ x ^ 2 ^ m)
      ≤ ∑ x, ∑ y, (w x y * (c * ((φ x - φ y) ^ 2 * (φ x ^ 2) ^ s)) +
          w x y * (c * ((φ x - φ y) ^ 2 * (φ y ^ 2) ^ s))) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = 2 * ∑ x, ∑ y, w x y * (c * ((φ x - φ y) ^ 2 * (φ x ^ 2) ^ s)) := by
        simp only [sum_add_distrib]
        have h3 := hw.sum_swap fun x y => c * ((φ x - φ y) ^ 2 * (φ y ^ 2) ^ s)
        have h4 : ∀ x y, (φ y - φ x) ^ 2 = (φ x - φ y) ^ 2 := fun x y => by ring
        simp only [h4] at h3
        rw [h3]; ring
    _ = 2 * ∑ x, c * (φ x ^ 2) ^ s * ∑ y, w x y * (φ x - φ y) ^ 2 := by
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ 2 * ∑ x, c * (φ x ^ 2) ^ s * Γ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) two_pos.le
        exact mul_le_mul_of_nonneg_left (hΓ x) (by positivity)
    _ = _ := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by rw [hc]; ring

/-- The elementary form of Young's inequality that closes the recursion. -/
lemma young_pow {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (s : ℕ) :
    2 * (B * t ^ s) ≤ t ^ (s + 1) + (2 * B) ^ (s + 1) := by
  have h1 : 0 ≤ (2 * B) ^ (s + 1) := by positivity
  have h2 : 0 ≤ t ^ (s + 1) := by positivity
  rcases le_total (2 * B) t with h | h
  · have h3 : 2 * B * t ^ s ≤ t * t ^ s := mul_le_mul_of_nonneg_right h (by positivity)
    have h4 : t * t ^ s = t ^ (s + 1) := by ring
    linarith
  · have h3 : 2 * B * t ^ s ≤ 2 * B * (2 * B) ^ s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h s) (by positivity)
    have h4 : 2 * B * (2 * B) ^ s = (2 * B) ^ (s + 1) := by ring
    linarith

/-- One step of the recursion for the even moments of a function. -/
lemma moment_step [Nonempty X] {w : X → X → ℝ} {lam Γ : ℝ} (hlam : 0 < lam) (hw : IsRates w)
    (hgap : HasGap w lam) (hΓ0 : 0 ≤ Γ) {φ : X → ℝ}
    (hΓ : ∀ x, ∑ y, w x y * (φ x - φ y) ^ 2 ≤ Γ) (m : ℕ) :
    mean (fun x => φ x ^ 2 ^ (m + 1)) ≤
      2 * mean (fun x => φ x ^ 2 ^ m) ^ 2 + (2 * (4 ^ m * (Γ / lam))) ^ 2 ^ m := by
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ m = s + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
  set B : ℝ := 4 ^ m * (Γ / lam) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 := hgap fun x => φ x ^ 2 ^ m
  have h2 : dirichlet w (fun x => φ x ^ 2 ^ m) ≤ lam * (B * mean fun x => (φ x ^ 2) ^ s) := by
    rw [dirichlet, div_le_iff₀ hc]
    refine (energy_pow_le hw hΓ m).trans (le_of_eq ?_)
    rw [hs, Nat.add_sub_cancel, hB, mean]
    field_simp
  have h3 := le_of_mul_le_mul_left (h1.trans h2) hlam
  rw [variance_eq, ← mean_const_mul] at h3
  have e1 : (fun x => (φ x ^ 2 ^ m) ^ 2) = fun x => φ x ^ 2 ^ (m + 1) := by
    funext x; rw [← pow_mul, ← pow_succ]
  have e2 : ∀ x, φ x ^ 2 ^ (m + 1) = (φ x ^ 2) ^ (s + 1) := by
    intro x; rw [← hs, ← pow_mul, pow_succ, mul_comm]
  rw [e1] at h3
  have h4 : 2 * mean (fun x => B * (φ x ^ 2) ^ s) ≤
      mean (fun x => φ x ^ 2 ^ (m + 1)) + (2 * B) ^ 2 ^ m := by
    rw [← mean_const_mul, ← mean_const (X := X) ((2 * B) ^ 2 ^ m), ← mean_add]
    refine mean_mono fun x => ?_
    rw [e2 x, hs]
    exact young_pow hB0 (sq_nonneg _) s
  linarith

/-- **Central moments.** Suppose that the chain has the gap `λ` and that
`∑_y w(x,y) (ψ(x) - ψ(y))² ≤ Γ` for all `x`. Then
`𝔼 (ψ - 𝔼 ψ)^(2^(m+1)) ≤ (4^(m+1) Γ / λ)^(2^m)` for all `m`. -/
theorem central_moment_le [Nonempty X] {w : X → X → ℝ} {lam Γ : ℝ} (hlam : 0 < lam)
    (hw : IsRates w) (hgap : HasGap w lam) (hΓ0 : 0 ≤ Γ) {ψ : X → ℝ}
    (hΓ : ∀ x, ∑ y, w x y * (ψ x - ψ y) ^ 2 ≤ Γ) (m : ℕ) :
    mean (fun x => (ψ x - mean ψ) ^ 2 ^ (m + 1)) ≤ (4 ^ (m + 1) * (Γ / lam)) ^ 2 ^ m := by
  set φ : X → ℝ := fun x => ψ x - mean ψ with hφ
  have hΓ' : ∀ x, ∑ y, w x y * (φ x - φ y) ^ 2 ≤ Γ := by
    intro x
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (hΓ x)
    simp only [hφ]; ring
  have hA : 0 ≤ Γ / lam := by positivity
  induction m with
  | zero =>
    have h := moment_step hlam hw hgap hΓ0 hΓ' 0
    have h1 : mean φ = 0 := mean_sub_mean ψ
    simp only [pow_zero, pow_one, one_mul, h1] at h
    simp only [zero_add, pow_one, pow_zero]
    refine h.trans ?_
    nlinarith
  | succ m ih =>
    refine (moment_step hlam hw hgap hΓ0 hΓ' (m + 1)).trans ?_
    set K : ℝ := 4 ^ (m + 1) * (Γ / lam) with hK
    have hK0 : 0 ≤ K := by positivity
    have h1 : mean (fun x => φ x ^ 2 ^ (m + 1)) ^ 2 ≤ K ^ 2 ^ (m + 1) := by
      have h2 : 0 ≤ mean fun x => φ x ^ 2 ^ (m + 1) :=
        mean_nonneg fun x => (Nat.even_pow.2 ⟨even_two, by omega⟩).pow_nonneg _
      calc _ ≤ (K ^ 2 ^ m) ^ 2 := pow_le_pow_left₀ h2 ih 2
        _ = _ := by rw [← pow_mul, ← pow_succ]
    have h3 : (4 : ℝ) ^ (m + 1 + 1) * (Γ / lam) = 4 * K := by rw [hK, pow_succ]; ring
    rw [h3, mul_pow 2 K, mul_pow 4 K]
    have h4 : (2 : ℝ) + 2 ^ 2 ^ (m + 1) ≤ 4 ^ 2 ^ (m + 1) := by
      have h5 : (2 : ℝ) ≤ 2 ^ 2 ^ (m + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
      have h6 : (4 : ℝ) ^ 2 ^ (m + 1) = 2 ^ 2 ^ (m + 1) * 2 ^ 2 ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      rw [h6]
      nlinarith
    have h7 : 0 ≤ K ^ 2 ^ (m + 1) := by positivity
    nlinarith

/-- **Central moments under a uniform gradient bound.** If `|ψ(x) - ψ(y)| ≤ G` along transitions
and all exit rates are at most `R`, then
`𝔼 (ψ - 𝔼 ψ)^(2^(m+1)) ≤ (4^(m+1) R G² / λ)^(2^m)`. -/
theorem central_moment_le_of_gradient [Nonempty X] {w : X → X → ℝ} {lam R G : ℝ} (hlam : 0 < lam)
    (hw : IsRates w) (hgap : HasGap w lam) (hR0 : 0 ≤ R) (hR : ∀ x, ∑ y, w x y ≤ R) {ψ : X → ℝ}
    (hG : ∀ x y, 0 < w x y → |ψ x - ψ y| ≤ G) (m : ℕ) :
    mean (fun x => (ψ x - mean ψ) ^ 2 ^ (m + 1)) ≤
      (4 ^ (m + 1) * (R * G ^ 2 / lam)) ^ 2 ^ m := by
  refine central_moment_le hlam hw hgap (by positivity) (fun x => ?_) m
  calc ∑ y, w x y * (ψ x - ψ y) ^ 2 ≤ ∑ y, w x y * G ^ 2 := by
        refine sum_le_sum fun y _ => ?_
        rcases eq_or_lt_of_le (hw x y).1 with h0 | h0
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left ?_ h0.le
          rw [← sq_abs (ψ x - ψ y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hG x y h0) 2
    _ = (∑ y, w x y) * G ^ 2 := by rw [sum_mul]
    _ ≤ R * G ^ 2 := mul_le_mul_of_nonneg_right (hR x) (sq_nonneg G)

end StsV4.Gap
