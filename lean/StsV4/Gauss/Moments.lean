module

public import Mathlib

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Gauss.Moments

open MeasureTheory ProbabilityTheory Real Finset

def pairs (s : ℕ) : ℝ := if Even s then (s - 1).doubleFactorial else 0

def bell (x : ℝ) := exp (-(1/2 : ℝ)*x^2)

lemma weighted (n : ℕ) : Integrable (fun x : ℝ => x^n * bell x) := by
  simpa [bell] using integrable_rpow_mul_exp_neg_mul_sq
    (show (0:ℝ) < 1/2 by norm_num) (show (-1:ℝ) < n by linarith [(Nat.cast_nonneg (α := ℝ) n)])

lemma recurrence (n : ℕ) :
    (∫ x : ℝ, x^(n+2) * bell x) = (n+1 : ℝ) * ∫ x : ℝ, x^n * bell x := by
  have h : (fun x : ℝ => x^(n+1)) * (fun x => -x * bell x) =
      -(fun x => x^(n+2) * bell x) := by
    ext x
    simp only [Pi.mul_apply, Pi.neg_apply, pow_succ]
    ring
  have h' : (fun x : ℝ => (n+1 : ℝ)*x^n) * bell =
      (fun x => (n+1 : ℝ) * (x^n * bell x)) := by ext; simp [mul_assoc]
  have a := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x^(n+1)) (v := bell)
    (u' := fun x => (n+1 : ℝ)*x^n) (v' := fun x => -x * bell x)
    (fun x _ => by simpa using hasDerivAt_pow (n+1) x)
    (fun x _ => by
      unfold bell
      convert ((hasDerivAt_pow 2 x).const_mul (-(1/2:ℝ))).exp using 1
      push_cast
      ring)
    (by rw [h]; exact (weighted _).neg)
    (by rw [h']; exact (weighted _).const_mul _) (weighted _)
  simp_rw [show ∀ x : ℝ, x^(n+1)*(-x*bell x) = -(x^(n+2)*bell x) by
    intro x; simp only [pow_succ]; ring, integral_neg, mul_assoc, integral_const_mul] at a
  exact neg_injective a

lemma moment_density (s : ℕ) :
    (∫ x : ℝ, x^s ∂gaussianReal 0 1) =
      (√(2 * π))⁻¹ * (∫ x : ℝ, x^s * bell x) := by
  rw [integral_gaussianReal_eq_integral_smul (by simp), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [gaussianPDFReal, bell]
  ring_nf

theorem moment (s : ℕ) : (∫ x : ℝ, x^s ∂gaussianReal 0 1) = pairs s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [pairs]
  | one => simp [pairs, integral_id_gaussianReal]
  | more n ih _ =>
    rw [moment_density, recurrence, mul_left_comm, ← moment_density, ih]
    rcases n with _ | n
    · norm_num [pairs]
    simp only [pairs, Nat.even_add, even_two, iff_true, Nat.add_sub_cancel, show n+1+2-1 = n+2 by omega,
      Nat.doubleFactorial_add_two]
    split <;> push_cast <;> ring

lemma power_integrable (n : ℕ) : Integrable (fun x : ℝ => x^n) (gaussianReal 0 1) := by
  by_cases h : n = 0
  · simp [h]
  have m : MemLp (id : ℝ → ℝ) (n : ENNReal) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) n)
  exact (m.integrable_norm_pow h).mono' (by fun_prop)
    (by filter_upwards with x; simp [norm_pow])

variable {ι V : Type} [Fintype ι] [Fintype V]

/-- Independent coordinates, including empty cells. -/
theorem pairing (d : ι → ℕ) :
    (∫ X : ι → ℝ, ∏ i, X i ^ d i ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ∏ i, pairs (d i) := by
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ d i)]
  simp_rw [moment]

/-- Each local polynomial can have its own finite set of terms (e.g. palette permutations).
The exponent of a cell is the sum of its incidences in the selected terms. -/
theorem expansion [DecidableEq V] {T : V → Type} [∀ v, Fintype (T v)]
    (a : ∀ v, T v → ℝ) (d : ∀ v, T v → ι → ℕ) :
    (∫ X : ι → ℝ, ∏ v, ∑ t : T v, a v t * ∏ i, X i ^ d v t i
      ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ∑ σ : ∀ v, T v, (∏ v, a v (σ v)) * ∏ i, pairs (∑ v, d v (σ v) i) := by
  have term (X : ι → ℝ) (σ : ∀ v, T v) :
      (∏ v, a v (σ v) * ∏ i, X i ^ d v (σ v) i) =
        (∏ v, a v (σ v)) * ∏ i, X i ^ (∑ v, d v (σ v) i) := by
    rw [prod_mul_distrib, prod_comm (s := univ) (t := univ)]
    simp_rw [prod_pow_eq_pow_sum]
  simp_rw [Fintype.prod_sum, term]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, pairing]
  · intro σ _
    exact (Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ (∑ v, d v (σ v) i))
      (fun _ => power_integrable _)).const_mul _

variable [DecidableEq ι]

/-- Normalized principal permanent. -/
def phi (K : Finset ι) (X : ι × ι → ℝ) : ℝ :=
  (Matrix.of (fun i j : K => X (i.val,j.val))).permanent / K.card.factorial

/-- Multiplicity of a matrix coordinate in a local permutation monomial. -/
def incidence (K : Finset ι) (σ : Equiv.Perm K) (p : ι × ι) : ℕ :=
  ∑ i : K, if ((σ i).val,i.val) = p then 1 else 0

lemma phi_terms (K : Finset ι) (X : ι × ι → ℝ) :
    phi K X = ∑ σ : Equiv.Perm K,
      (K.card.factorial : ℝ)⁻¹ * ∏ p, X p ^ incidence K σ p := by
  unfold phi Matrix.permanent
  rw [sum_div]
  apply sum_congr rfl
  intro σ _
  unfold incidence
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm (s := univ) (t := univ)]
  simp [div_eq_inv_mul]

/-- The permanent side of (5.4), with the pairing count written cell by cell. -/
theorem palette [DecidableEq V] (K : V → Finset ι) :
    (∫ X : ι × ι → ℝ, ∏ v, phi (K v) X ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      (∑ σ : ∀ v, Equiv.Perm (K v), ∏ p, pairs (∑ v, incidence (K v) (σ v) p)) /
        ∏ v, ((K v).card.factorial : ℝ) := by
  simp_rw [phi_terms]
  rw [expansion (T := fun v => Equiv.Perm (K v)) (fun v _ => ((K v).card.factorial : ℝ)⁻¹)
    (fun v => incidence (K v)), sum_div]
  simp_rw [prod_inv_distrib, div_eq_inv_mul]

end StsV4.Gauss.Moments
end
end
