module

public import Mathlib

/-!
Author: James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace StsV4.Prob.Freedman

open Real Finset Filter

lemma remainder (x : ℝ) :
    HasSum (fun n : ℕ => x^(n+2) / (n+2).factorial) (exp x - 1 - x) := by
  have h := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp x)
  rw [Real.exp_eq_exp_ℝ, sub_sub]
  simpa [sum_range_succ] using h

lemma compare {f g : ℕ → ℝ} {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (h : ∀ i, f i ≤ g i) : a ≤ b :=
  le_of_tendsto_of_tendsto' hf.tendsto_sum_nat hg.tendsto_sum_nat
    (fun _ => sum_le_sum (fun i _ => h i))

lemma term {θ z M : ℝ} (ht : 0 ≤ θ) (hz : |z| ≤ M) (n : ℕ) :
    (θ*z)^(n+2) / (n+2).factorial ≤
      z^2 * θ^2 * (θ*M)^n / (n+2).factorial := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_add, mul_pow θ z 2, mul_comm (θ^2), mul_comm ((θ*z)^n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_abs_self _).trans (by rw [abs_pow,abs_mul,abs_of_nonneg ht]; gcongr)

lemma bennett_scalar {θ z : ℝ} (ht : 0 ≤ θ) (hz : |z| ≤ 1) :
    exp (θ*z) ≤ 1 + θ*z + (exp θ - 1 - θ)*z^2 := by
  have h := compare (remainder (θ*z)) ((remainder θ).mul_left (z^2)) (by
    intro n
    apply (term ht hz n).trans
    rw [mul_one,pow_add]
    exact le_of_eq (by ring))
  linarith

lemma factorial_lower (n : ℕ) : 2 * (3:ℝ)^n ≤ (n+2).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, ← mul_assoc, mul_comm _ (3:ℝ)]
    push_cast
    gcongr
    linarith [(Nat.cast_nonneg (α := ℝ) n)]

def rate (θ M : ℝ) := θ^2 / (2*(1-θ*M/3))

lemma bernstein_scalar {θ z M : ℝ} (ht : 0 ≤ θ) (hm : 0 ≤ M)
    (hu : θ*M < 3) (hz : |z| ≤ M) :
    exp (θ*z) ≤ 1 + θ*z + rate θ M*z^2 := by
  have g := hasSum_geometric_of_lt_one (r := θ*M/3) (by positivity) (by linarith)
  have h := compare (remainder (θ*z)) (g.mul_left (z^2*θ^2/2)) (by
    intro n
    apply (term ht hz n).trans
    rw [div_pow, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_lower n))
  unfold rate
  rw [div_eq_mul_inv (θ^2), mul_inv_rev]
  linarith

variable {X : Type} [Fintype X]

lemma mgf {p z : X → ℝ} (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (hd : ∑ y, p y * z y ≤ 0) {θ r : ℝ} (ht : 0 ≤ θ)
    (h : ∀ y, exp (θ*z y) ≤ 1 + θ*z y + r*z y^2) :
    ∑ y, p y * exp (θ*z y) ≤ exp (r * ∑ y, p y*z y^2) := by
  apply (sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (h y) (hp y))).trans
  simp_rw [mul_add, mul_one, mul_left_comm (p _) θ, mul_left_comm (p _) r,
    sum_add_distrib, ← mul_sum, hs]
  linarith [mul_nonpos_of_nonneg_of_nonpos ht hd,
    add_one_le_exp (r * ∑ y, p y*z y^2)]

/-- The normalized one-step estimate, with nonpositive conditional drift. -/
theorem bennett_step (K Z : X → X → ℝ) (V : ℝ)
    (hp : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1)
    (hd : ∀ x, ∑ y, K x y * Z x y ≤ 0) (hb : ∀ x y, |Z x y| ≤ 1)
    (hv : ∀ x, ∑ y, K x y * Z x y^2 ≤ V) (θ : ℝ) (ht : 0 ≤ θ) (x : X) :
    ∑ y, K x y * exp (θ*Z x y) ≤ exp ((exp θ-1-θ)*V) := by
  apply (mgf (hp x) (hs x) (hd x) ht (fun y => bennett_scalar ht (hb x y))).trans
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hv x) (by linarith [add_one_le_exp θ]))

/-- Index transitions by remaining time. The state may include the entire past. -/
structure Chain (X : Type) [Fintype X] (M : ℝ) where
  K : ℕ → X → X → ℝ
  Z : ℕ → X → X → ℝ
  nonneg : ∀ n x y, 0 ≤ K n x y
  mass : ∀ n x, ∑ y, K n x y = 1
  drift : ∀ n x, ∑ y, K n x y * Z n x y ≤ 0
  bound : ∀ n x y, |Z n x y| ≤ M

variable {M : ℝ} (A : Chain X M)

def variation (n : ℕ) (x : X) := ∑ y, A.K n x y * A.Z n x y ^ 2

/-- Probability of ever crossing the target with cumulative predictable variation
within budget, up to and including the stopping time. -/
def crossing (stop : ℕ → X → Prop) [∀ n, DecidablePred (stop n)] :
    ℕ → X → ℝ → ℝ → ℝ
  | 0, _, t, v => if t ≤ 0 ∧ 0 ≤ v then 1 else 0
  | n+1, x, t, v =>
    if t ≤ 0 ∧ 0 ≤ v then 1 else if stop (n+1) x then 0 else
      ∑ y, A.K n x y * crossing stop n y (t-A.Z n x y) (v-variation A n x)

variable (stop : ℕ → X → Prop) [∀ n, DecidablePred (stop n)]

theorem crossing_exp (hm : 0 ≤ M) {θ : ℝ} (ht : 0 ≤ θ) (hu : θ*M < 3)
    (n : ℕ) (x : X) (t v : ℝ) :
    crossing A stop n x t v ≤ exp (rate θ M * v - θ*t) := by
  have hr : 0 ≤ rate θ M := div_nonneg (sq_nonneg _) (by linarith)
  have hit (t v : ℝ) (h : t ≤ 0 ∧ 0 ≤ v) : 1 ≤ exp (rate θ M * v - θ*t) :=
    one_le_exp_iff.mpr (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht h.1).trans
      (mul_nonneg hr h.2)))
  induction n generalizing x t v with
  | zero => rw [crossing]; split; exact hit _ _ ‹_›; exact (exp_pos _).le
  | succ n ih =>
    rw [crossing]
    split
    · exact hit _ _ ‹_›
    split
    · exact (exp_pos _).le
    have h := mgf (A.nonneg n x) (A.mass n x) (A.drift n x) ht
      (fun y => bernstein_scalar ht hm hu (A.bound n x y))
    let c := rate θ M * (v-variation A n x) - θ*t
    calc
      _ ≤ ∑ y, A.K n x y * exp (rate θ M * (v-variation A n x) - θ*(t-A.Z n x y)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _ _) (A.nonneg n x y)
      _ = (∑ y, A.K n x y * exp (θ*A.Z n x y)) * exp c := by
        rw [sum_mul]
        apply sum_congr rfl
        intro y _
        rw [mul_assoc, ← exp_add]
        unfold c
        ring_nf
      _ ≤ exp (rate θ M * variation A n x) * exp c :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = _ := by rw [← exp_add]; unfold c; ring_nf

/-- Maximal Freedman inequality with Bernstein's constant 1/3. -/
theorem freedman (hm : 0 ≤ M) (n : ℕ) (x : X) {t V : ℝ} (ht : 0 ≤ t) (hv : 0 < V) :
    crossing A stop n x t V ≤ exp (-(t^2)/(2*(V+M*t/3))) := by
  have d : 0 < V+M*t/3 := by positivity
  have hu : t/(V+M*t/3)*M < 3 := by rw [div_mul_eq_mul_div, div_lt_iff₀ d]; linarith
  apply (crossing_exp A stop hm (by positivity) hu n x t V).trans
  apply le_of_eq
  congr 1
  unfold rate
  have h : 0 < 1-t/(V+M*t/3)*M/3 := by linarith
  field_simp
  ring

/-- A pathwise budget, required only on transitions of positive mass. -/
def Budget : ℕ → X → ℝ → Prop
  | 0, _, v => 0 ≤ v
  | n+1, x, v => 0 ≤ v ∧ (¬stop (n+1) x → ∀ y, 0 < A.K n x y →
      Budget n y (v-variation A n x))

/-- Run the stopped sum, starting at s, and test an event on its terminal value. -/
def terminal (p : ℝ → Prop) [DecidablePred p] : ℕ → X → ℝ → ℝ
  | 0, _, s => if p s then 1 else 0
  | n+1, x, s => if stop (n+1) x then (if p s then 1 else 0)
    else ∑ y, A.K n x y * terminal p n y (s + A.Z n x y)

theorem terminal_le_one (p : ℝ → Prop) [DecidablePred p] (n : ℕ) (x : X) (s : ℝ) :
    terminal A stop p n x s ≤ 1 := by
  induction n generalizing x s with
  | zero => rw [terminal]; split <;> norm_num
  | succ n ih =>
    rw [terminal]
    split
    · split <;> norm_num
    apply le_trans _ (A.mass n x).le
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (A.nonneg n x y) (ih _ _)

theorem terminal_le_crossing {n : ℕ} {x : X} {v : ℝ} (hb : Budget A stop n x v)
    (t s : ℝ) :
    terminal A stop (fun z => t ≤ z) n x s ≤ crossing A stop n x (t-s) v := by
  induction n generalizing x v s with
  | zero =>
    rw [Budget] at hb
    simp [terminal,crossing,hb]
  | succ n ih =>
    rw [Budget] at hb
    rw [crossing]
    split
    · exact terminal_le_one ..
    rename_i miss
    rw [terminal]
    split
    · have : ¬t ≤ s := fun h => miss ⟨sub_nonpos.mpr h,hb.1⟩
      simp [this]
    rename_i live
    apply sum_le_sum
    intro y _
    rcases (A.nonneg n x y).eq_or_lt with h|h
    · simp [← h]
    rw [show t-s-A.Z n x y = t-(s+A.Z n x y) by ring]
    exact mul_le_mul_of_nonneg_left (ih (hb.2 live y h) _) h.le

theorem stopped (hm : 0 ≤ M) {n : ℕ} {x : X} {t V : ℝ} (ht : 0 ≤ t) (hv : 0 < V)
    (hb : Budget A stop n x V) :
    terminal A stop (fun z => t ≤ z) n x 0 ≤ exp (-(t^2)/(2*(V+M*t/3))) := by
  apply (terminal_le_crossing A stop hb t 0).trans
  rw [sub_zero]
  exact freedman A stop hm n x ht hv

def reflected (hz : ∀ n x, ∑ y, A.K n x y * A.Z n x y = 0) : Chain X M where
  K := A.K
  Z n x y := -A.Z n x y
  nonneg := A.nonneg
  mass := A.mass
  drift n x := by simp [sum_neg_distrib,hz]
  bound n x y := by simpa using A.bound n x y

omit [∀ n, DecidablePred (stop n)] in
theorem reflect_budget (hz : ∀ n x, ∑ y, A.K n x y * A.Z n x y = 0)
    {n : ℕ} {x : X} {v : ℝ} (hb : Budget A stop n x v) :
    Budget (reflected A hz) stop n x v := by
  induction n generalizing x v with
  | zero => exact hb
  | succ n ih =>
    rw [Budget] at hb ⊢
    refine ⟨hb.1, fun live y hy => ?_⟩
    simpa [variation,reflected] using ih (hb.2 live y hy)

theorem two_tails (hz : ∀ n x, ∑ y, A.K n x y * A.Z n x y = 0)
    (n : ℕ) (x : X) (t s : ℝ) :
    terminal A stop (fun z => t ≤ |z|) n x s ≤
      terminal A stop (fun z => t ≤ z) n x s +
      terminal (reflected A hz) stop (fun z => t ≤ z) n x (-s) := by
  have h (s : ℝ) : (if t ≤ |s| then (1:ℝ) else 0) ≤
      (if t ≤ s then 1 else 0) + (if t ≤ -s then 1 else 0) := by
    simp only [le_abs]
    split_ifs <;> first | norm_num; done | tauto
  induction n generalizing s x with
  | zero => exact h s
  | succ n ih =>
    rw [terminal,terminal,terminal]
    split
    · exact h s
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    change _ ≤ A.K n x y * _ + A.K n x y *
      terminal (reflected A hz) stop _ n y (-s + -A.Z n x y)
    rw [← mul_add,← neg_add]
    exact mul_le_mul_of_nonneg_left (ih _ _) (A.nonneg ..)

/-- The two-sided stopped martingale bound for the noise in §7. -/
theorem stopped_abs (hz : ∀ n x, ∑ y, A.K n x y * A.Z n x y = 0)
    (hm : 0 ≤ M) {n : ℕ} {x : X} {t V : ℝ} (ht : 0 ≤ t) (hv : 0 < V)
    (hb : Budget A stop n x V) :
    terminal A stop (fun z => t ≤ |z|) n x 0 ≤ 2*exp (-(t^2)/(2*(V+M*t/3))) := by
  apply (two_tails A stop hz n x t 0).trans
  rw [neg_zero,two_mul]
  exact add_le_add (stopped A stop hm ht hv hb)
    (stopped _ stop hm ht hv (reflect_budget A stop hz hb))

end StsV4.Prob.Freedman
end
end
